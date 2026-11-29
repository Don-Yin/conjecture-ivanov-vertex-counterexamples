"""Recount the two examples from the halfspaces (Python 3, no packages).

Use --qhull to compare every vertex with a second enumeration by `qhalf Fp`.
The coordinates below are before translating the interior all-ones point to zero.
"""
import argparse
import itertools
import json
import subprocess
from fractions import Fraction


def triangle(i):
    return i * (i + 1) // 2


def affine_rank(points, upper):
    """Exact elimination on point differences. All points lie on the given hyperplane."""
    origin, *rest = points
    pivots = {}
    for p in rest:
        v = [Fraction(x - o) for x, o in zip(p, origin, strict=True)]
        for j in sorted(pivots):
            if v[j]:
                v = [x - v[j] * y for x, y in zip(v, pivots[j], strict=True)]
        j = next((i for i, x in enumerate(v) if x), None)
        if j is not None:
            pivots[j] = [x / v[j] for x in v]
            if len(pivots) == upper:
                break
    return len(pivots)


def check(d, with_qhull):
    k = d - 2
    caps = [triangle(k) + triangle(i - 1) for i in range(1, k + 1)]
    lines = [(-1, 0, 0), (0, -1, 0), *((i, 1, c) for i, c in enumerate(caps, 1))]
    base = set()
    for (a, b, c), (u, v, w) in itertools.combinations(lines, 2):
        det = a * v - b * u
        if det:
            x, y = Fraction(c*v-b*w, det), Fraction(a*w-c*u, det)
            if all(i*x+j*y <= m for i, j, m in lines):
                base.add((x, y))
    vertices = set()
    for t, u in base:
        assert t.denominator == u.denominator == 1
        t, u = int(t), int(u)
        widths = [c - i*t - u for i, c in enumerate(caps, 1)]
        assert min(widths) >= 0
        for endpoints in itertools.product(*[(0, w) if w else (0,) for w in widths]):
            vertices.add((t, u, *endpoints))
    rows = [tuple(-int(i == j) for j in range(d)) + (0,) for i in range(d)]
    rows += [(i, 1, *(int(i == j) for j in range(1, k+1)), -c) for i, c in enumerate(caps, 1)]
    faces = [[] for _ in rows]
    for p in sorted(vertices):
        for f, row in zip(faces, rows, strict=True):
            slack = -row[-1] - sum(x*y for x, y in zip(row[:-1], p, strict=True))
            assert slack >= 0
            if slack == 0:
                f.append(p)
    assert len({tuple(f) for f in faces}) == len(rows)
    ranks = [affine_rank(f, d-1) for f in faces]
    assert all(r == d-1 for r in ranks)
    assert len(vertices) == (d+5) * 2**(d-4)
    if with_qhull:
        assert all(sum(row) < 0 for row in rows)  # All-ones interior point, including offset.
        inp = [f'{d} 1', ' '.join(['1']*d), f'{d+1} {len(rows)}', *(' '.join(map(str,r)) for r in rows)]
        out = subprocess.run(['qhalf', 'Fp'], input='\n'.join(inp)+'\n', text=True, capture_output=True, check=True).stdout.splitlines()
        assert int(out[0]) == d and int(out[1]) == len(vertices) == len(out)-2
        points = [tuple(map(float, line.split())) for line in out[2:]]
        assert all(len(p) == d and max(abs(x-round(x)) for x in p) < 1e-8 for p in points)
        assert {tuple(map(round, p)) for p in points} == vertices
    return {'dimension': d, 'base_corners': len(base), 'vertices': len(vertices), 'cube_vertices': 2**d,
            'distinct_row_facets': len(faces), 'affine_dimension_of_each_facet': d-1}


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O: assertions perform the checks.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--qhull', action='store_true')
    args = parser.parse_args()
    print(json.dumps([check(d, args.qhull) for d in (11, 12)], indent=2))
