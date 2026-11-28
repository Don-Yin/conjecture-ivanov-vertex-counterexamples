import IvanovVertices.StaircaseCorners
import IvanovVertices.StaircaseUpper

/-! Counterexample to Ivanov, arXiv:2607.08944v1, §1.4, Conjecture 6 (vertex counts).
This does not address the illumination theorem.  No classification or external solver. -/
namespace IvanovVertices.Staircase
open Set
open scoped BigOperators

def triangle (n : ℕ) : ℕ := n*(n+1)/2

def slope (k : ℕ) (i : Fin k) : ℤ := i.val + 1

def ceiling (k : ℕ) (i : Fin k) : ℤ := (triangle k : ℤ) + triangle i.val

/-- First the origin, then `(j,T(k)-T(j))`, for `0 ≤ j ≤ k`. -/
def basePoint (k : ℕ) (a : Fin (k+2)) : Base := if a.val = 0 then (0,0) else
  ((a.val-1 : ℕ), (triangle k : ℤ) - triangle (a.val-1))

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private def score (k : ℕ) := ∑ a, 2 ^ (Finset.univ.filter (fun i => 0 < width (slope k) (ceiling k) (basePoint k a) i)).card

private theorem exactSample (n : ℕ) (i : Fin (n+3)) (M N : ℕ)
    (hs : ∀ j, 1 ≤ slope (n+3) j) (hb : ∀ j, slope (n+3) j + 2 < ceiling (n+3) j)
    (hM : ∀ j, ceiling (n+3) j ≤ (M : ℤ)) (hp : ∀ a, BaseOK (slope (n+3)) (ceiling (n+3)) (basePoint (n+3) a))
    (inj : ∀ a b, basePoint (n+3) a = basePoint (n+3) b → a = b)
    (lo : score (n+3) = N) (hi : (n+10)*2^(n+1) = N) :
    Primitive (normal (slope (n+3))) (offset (slope (n+3)) (ceiling (n+3))) ∧
    ((poly (slope (n+3)) (ceiling (n+3))).extremePoints ℝ).encard = N := by
  refine ⟨staircasePrimitive i M hs hb hM, le_antisymm ?_ ?_⟩
  · simpa [hi] using staircase_upper n (slope _) (ceiling _)
  · have H := table_lower _ _ _ hp inj; change (score (n+3) : ℕ∞) ≤ _ at H; simpa [lo] using H

/-- Twenty halfspaces; an eleven-dimensional primitive noncube meets the cube count. -/
theorem elevenWitness : Primitive (normal (slope 9)) (offset (slope 9) (ceiling 9)) ∧
    ((poly (slope 9) (ceiling 9)).extremePoints ℝ).encard = 2048 ∧
    ¬ ∃ f : Space 11 ≃ᵃ[ℝ] Space 11, poly (slope 9) (ceiling 9) = f '' Icc (0 : Space 11) 1 := by
  obtain ⟨hp,hv⟩ := exactSample 6 0 90 2048 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
  exact ⟨hp,hv,notCube 0 (by decide) (by decide) (by decide) (interior_subset hp.1)⟩

/-- A real 12-space, 22-halfspace primitive body with exactly 4352 distinct real extreme points. -/
theorem twelveWitness : Primitive (normal (slope 10)) (offset (slope 10) (ceiling 10)) ∧
    ((poly (slope 10) (ceiling 10)).extremePoints ℝ).encard = 4352 :=
  exactSample 7 0 100 4352 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl

/-- The weak, unrestricted vertex bound is false, even with the origin in the interior. -/
theorem not_vertex_bound : ¬ (∀ (d : ℕ), 4 ≤ d → ∀ (ι : Type) [Fintype ι]
    (a : ι → Space d →ₗ[ℝ] ℝ) (b : ι → ℝ), Primitive a b →
      ((cut a b).extremePoints ℝ).encard ≤ (2 : ℕ∞)^d) := by
  intro H
  have lim := H 12 (by decide) (Row 10) (normal (slope 10)) (offset (slope 10) (ceiling 10)) twelveWitness.1
  exact (by decide : ¬ (4352:ℕ∞) ≤ 2^12) (twelveWitness.2 ▸ lim)

#print axioms planeBaseBound
#print axioms elevenWitness
#print axioms twelveWitness
#print axioms not_vertex_bound

end IvanovVertices.Staircase
