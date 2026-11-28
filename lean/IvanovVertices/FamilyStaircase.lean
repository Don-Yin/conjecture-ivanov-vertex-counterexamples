import IvanovVertices.IvanovCounterexample

/-! Exact counts for the integer staircase in every dimension `d ≥ 5`.
We certify the widths and the independent tight rows of each base corner symbolically.
The planar upper bound then gives equality. No statement about a least dimension of
failure among *all* primitive bodies is needed. -/
namespace IvanovVertices.Staircase
open Set
open scoped BigOperators

/-- The non-origin base corners, in order of increasing first coordinate. -/
def chainPoint (k j : ℕ) : Base := (j, (triangle k : ℤ) - triangle j)

private theorem twice_triangle (n : ℕ) : 2 * (triangle n : ℤ) = (n : ℤ) * (n+1) := by
  unfold triangle
  exact_mod_cast Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)

private theorem triangle_mono : Monotone triangle := fun _ _ h =>
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))

private theorem triangle_gt (k : ℕ) (hk : 3 ≤ k) : (k : ℤ) + 2 < triangle k := by
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  nlinarith [twice_triangle k, sq_nonneg ((k : ℤ) - 3)]

/-- Row `i : Fin k` has slope `i.val + 1`. Twice its width is a product of
consecutive integers; in particular a width vanishes only at an adjacent joint. -/
theorem twice_chain_width (k j : ℕ) (i : Fin k) :
    2 * width (slope k) (ceiling k) (chainPoint k j) i =
    ((i.val : ℤ) - j) * ((i.val : ℤ) + 1 - j) := by
  unfold width ceiling slope chainPoint
  dsimp only
  linear_combination twice_triangle i.val + twice_triangle j

private theorem chain_width_nonneg (k j : ℕ) (i : Fin k) :
    0 ≤ width (slope k) (ceiling k) (chainPoint k j) i := by
  have hp : 0 ≤ ((i.val : ℤ) - j) * ((i.val : ℤ) + 1 - j) := by
    by_cases h : i.val < j
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  rw [← twice_chain_width] at hp
  omega

private theorem chain_width_zero_iff (k j : ℕ) (i : Fin k) :
    width (slope k) (ceiling k) (chainPoint k j) i = 0 ↔ i.val = j ∨ i.val+1 = j := by
  have hd := twice_chain_width k j i
  constructor
  · intro h
    rw [h, mul_zero, eq_comm, mul_eq_zero] at hd
    omega
  · rintro (h|h)
    · have he : (i.val : ℤ) - j = 0 := by omega
      rw [he, zero_mul] at hd
      omega
    · have he : (i.val : ℤ) + 1 - j = 0 := by omega
      rw [he, mul_zero] at hd
      omega

private theorem chain_width_pos_iff (k j : ℕ) (i : Fin k) :
    0 < width (slope k) (ceiling k) (chainPoint k j) i ↔ i.val ≠ j ∧ i.val+1 ≠ j := by
  have := chain_width_zero_iff k j i
  have := chain_width_nonneg k j i
  omega

private theorem tight_of_width_zero {k : ℕ} {s b : Fin k → ℤ} {p : Base} (i : Fin k)
    (h : width s b p i = 0) : tight s b p (.inr i) := by
  simp only [tight, ab, rhs, one_mul]
  unfold width at h
  omega

private theorem origin_width_pos {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    0 < width (slope k) (ceiling k) (0,0) i := by
  simp only [width, ceiling, mul_zero, sub_zero]
  have := triangle_gt k hk
  omega

private theorem origin_ok {k : ℕ} (hk : 3 ≤ k) : BaseOK (slope k) (ceiling k) (0,0) := by
  refine ⟨le_rfl, le_rfl, fun i => (origin_width_pos hk i).le, .inl 0, .inl 1, ?_, ?_, ?_⟩ <;>
    norm_num [tight, ab, rhs, det]

private theorem chain_ok {k : ℕ} (hk : 0 < k) (j : ℕ) (hj : j ≤ k) :
    BaseOK (slope k) (ceiling k) (chainPoint k j) := by
  refine ⟨by simp [chainPoint], sub_nonneg.mpr (by exact_mod_cast triangle_mono hj),
    chain_width_nonneg k j, ?_⟩
  by_cases hj0 : j = 0
  · subst j
    let i : Fin k := ⟨0, hk⟩
    refine ⟨.inl 0, .inr i, by simp [tight, ab, rhs, chainPoint], ?_, by simp [det, ab]⟩
    exact tight_of_width_zero i ((chain_width_zero_iff _ _ _).2 (Or.inl rfl))
  let prev : Fin k := ⟨j-1, by omega⟩
  have hprev : tight (slope k) (ceiling k) (chainPoint k j) (.inr prev) := by
    apply tight_of_width_zero
    exact (chain_width_zero_iff _ _ _).2 (Or.inr (by dsimp [prev]; omega))
  by_cases hend : j = k
  · refine ⟨.inl 1, .inr prev, by simp [tight, ab, rhs, chainPoint, hend], hprev, ?_⟩
    simp [det, ab, slope]; omega
  · let curr : Fin k := ⟨j, by omega⟩
    refine ⟨.inr prev, .inr curr, hprev, ?_, ?_⟩
    · exact tight_of_width_zero curr ((chain_width_zero_iff _ _ _).2 (Or.inl rfl))
    · simp [det, ab, slope, curr, prev]
      omega

@[simp] private theorem basePoint_zero (k : ℕ) : basePoint k 0 = (0,0) := rfl

@[simp] private theorem basePoint_succ (k : ℕ) (j : Fin (k+1)) :
    basePoint k j.succ = chainPoint k j.val := by simp [basePoint, chainPoint]

private theorem basePoint_ok {k : ℕ} (hk : 3 ≤ k) (a : Fin (k+2)) :
    BaseOK (slope k) (ceiling k) (basePoint k a) := by
  cases a using Fin.cases with
  | zero => simpa using origin_ok hk
  | succ j => simpa using chain_ok (by omega : 0 < k) j.val (by omega)

private theorem chain_ne_origin {k : ℕ} (hk : 3 ≤ k) (j : ℕ) : chainPoint k j ≠ (0,0) := by
  intro h
  have ht : (j : ℤ) = 0 := congrArg Prod.fst h
  have hu : (triangle k : ℤ) - triangle j = 0 := congrArg Prod.snd h
  have hj : j = 0 := by omega
  rw [hj, show triangle 0 = 0 from rfl] at hu
  have := triangle_gt k hk
  omega

private theorem basePoint_injective {k : ℕ} (hk : 3 ≤ k) : Function.Injective (basePoint k) := by
  intro a b
  cases a using Fin.cases <;> cases b using Fin.cases
  · exact fun _ => rfl
  · rename_i l
    exact fun h => False.elim (chain_ne_origin hk l (by simpa using h.symm))
  · rename_i j
    exact fun h => False.elim (chain_ne_origin hk j (by simpa using h))
  · rename_i j l
    intro h
    simp only [basePoint_succ] at h
    have ht : (j.val : ℤ) = l.val := congrArg Prod.fst h
    exact congrArg Fin.succ (Fin.ext (by exact_mod_cast ht))

private def freeCount (k : ℕ) (p : Base) :=
  (Finset.univ.filter (fun i => 0 < width (slope k) (ceiling k) p i)).card

private theorem count_origin {k : ℕ} (hk : 3 ≤ k) : freeCount k (0,0) = k := by
  simp [freeCount, origin_width_pos hk]

private theorem count_start {k : ℕ} (hk : 0 < k) : freeCount k (chainPoint k 0) = k-1 := by
  let z : Fin k := ⟨0,hk⟩
  have H : Finset.univ.filter (fun i => 0 < width (slope k) (ceiling k) (chainPoint k 0) i) =
      ({z} : Finset (Fin k))ᶜ := by
    ext i
    simp [chain_width_pos_iff, Fin.ext_iff, z]
  simp [freeCount, H, Finset.card_compl]

private theorem count_end {k : ℕ} (hk : 0 < k) : freeCount k (chainPoint k k) = k-1 := by
  let z : Fin k := ⟨k-1,by omega⟩
  have H : Finset.univ.filter (fun i => 0 < width (slope k) (ceiling k) (chainPoint k k) i) =
      ({z} : Finset (Fin k))ᶜ := by
    ext i
    simp [chain_width_pos_iff, Fin.ext_iff, z]
    omega
  simp [freeCount, H, Finset.card_compl]

private theorem count_joint {k j : ℕ} (h0 : 0 < j) (hk : j < k) :
    freeCount k (chainPoint k j) = k-2 := by
  let prev : Fin k := ⟨j-1,by omega⟩
  let curr : Fin k := ⟨j,hk⟩
  have ne : prev ≠ curr := by simp [prev, curr, Fin.ext_iff]; omega
  have H : Finset.univ.filter (fun i => 0 < width (slope k) (ceiling k) (chainPoint k j) i) =
      ({prev, curr} : Finset (Fin k))ᶜ := by
    ext i
    simp [chain_width_pos_iff, Fin.ext_iff, prev, curr]
    omega
  simp [freeCount, H, Finset.card_compl, ne]; omega

/-- Sum the endpoint choices over the origin, two ends, and the `n+2` interior joints. -/
private theorem corner_sum (n : ℕ) :
    ∑ a, 2 ^ freeCount (n+3) (basePoint (n+3) a) = (n+10) * 2^(n+1) := by
  rw [Fin.sum_univ_succ]
  simp only [basePoint_zero, basePoint_succ, count_origin (by omega : 3 ≤ n+3)]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, count_end (by omega : 0 < n+3)]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, count_start (by omega : 0 < n+3)]
  have mid (i : Fin (n+2)) : freeCount (n+3) (chainPoint (n+3) (i.val+1)) = n+1 :=
    count_joint (by omega) (by omega)
  simp only [mid, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change 2^(n+3) + (2^(n+2) + (n+2) * 2^(n+1) + 2^(n+2)) = (n+10)*2^(n+1)
  simp only [pow_succ]
  ring

/-- Attainment of the planar upper bound, in `Fin (2+(n+3)) → ℝ` with exactly the
halfspaces of `IvanovCounterexample`. This proof is uniform in `n`, not an enumeration
of particular dimensions. The translated origin lies in the interior and deleting any
one row leaves an unbounded set, by `staircasePrimitive`. -/
theorem familyExact (n : ℕ) :
    Primitive (normal (slope (n+3))) (offset (slope (n+3)) (ceiling (n+3))) ∧
    ((poly (slope (n+3)) (ceiling (n+3))).extremePoints ℝ).encard =
      (((n+10)*2^(n+1) : ℕ) : ℕ∞) := by
  let k := n+3
  have hk : 3 ≤ k := by dsimp [k]; omega
  constructor
  · change Primitive (normal (slope k)) (offset (slope k) (ceiling k))
    apply staircasePrimitive (k := k) ⟨0, by omega⟩ (2 * triangle k)
    · intro i; simp [slope]
    · intro i; have := triangle_gt k hk
      simp only [slope, ceiling]; omega
    · intro i
      have h : triangle i.val ≤ triangle k := triangle_mono i.isLt.le
      simp only [ceiling]; omega
  · refine le_antisymm (staircase_upper n _ _) ?_
    have lo := table_lower (slope k) (ceiling k) (basePoint k) (basePoint_ok hk)
      (fun _ _ h => basePoint_injective hk h)
    change ((∑ a, 2 ^ freeCount (n+3) (basePoint (n+3) a) : ℕ) : ℕ∞) ≤ _ at lo
    rwa [corner_sum] at lo

/-- In particular the equality case at dimension eleven and every other family member
are noncubes. The test uses the real halfspaces, not a presumed facet count. -/
theorem familyNotCube (n : ℕ) : ¬ ∃ f : X (n+3) ≃ᵃ[ℝ] X (n+3),
    poly (slope (n+3)) (ceiling (n+3)) = f '' Icc (0 : X (n+3)) 1 := by
  apply notCube (i := (0 : Fin (n+3))) (s := slope (n+3)) (b := ceiling (n+3))
  · simp [slope]
  · unfold ceiling; positivity
  · intro j; simp [ceiling, show triangle 0 = 0 from rfl]
  · exact interior_subset (familyExact n).1.1

/-- A literal witness in `Space d` for **each** `d ≥ 12`, with `2*d-2` rows. Its
count is `(d+5) * 2^(d-4)`; division-free comparison with the cube is strict. -/
theorem everyDimension_counterexample (d : ℕ) (hd : 12 ≤ d) :
    ∃ (a : Row (d-2) → Space d →ₗ[ℝ] ℝ) (b : Row (d-2) → ℝ),
      Fintype.card (Row (d-2)) = 2*d-2 ∧ Primitive a b ∧
      ((cut a b).extremePoints ℝ).encard = (((d+5) * 2^(d-4) : ℕ) : ℕ∞) ∧
      (2 : ℕ∞)^d < ((cut a b).extremePoints ℝ).encard := by
  obtain ⟨n, rfl⟩ : ∃ n, d = 2+(n+3) := ⟨d-5, by omega⟩
  rw [show 2+(n+3)-2 = n+3 by omega]
  refine ⟨normal (slope (n+3)), offset (slope (n+3)) (ceiling (n+3)), ?_,
    (familyExact n).1, ?_, ?_⟩
  · simp only [Row, Coord, Fintype.card_sum, Fintype.card_fin]; omega
  · rw [(familyExact n).2, show 2+(n+3)+5 = n+10 by omega, show 2+(n+3)-4 = n+1 by omega]
  · rw [(familyExact n).2]
    have h : 2^(2+(n+3)) < (n+10)*2^(n+1) := by
      rw [show 2+(n+3) = 4+(n+1) by omega, pow_add]
      exact Nat.mul_lt_mul_of_pos_right (by change 16 < n+10; omega) (by positivity)
    exact_mod_cast h

#print axioms familyExact
#print axioms familyNotCube
#print axioms everyDimension_counterexample

end IvanovVertices.Staircase
