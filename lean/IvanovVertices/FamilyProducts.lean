import IvanovVertices.FamilyStaircase

/-! Products of explicit primitive halfspace systems. Repeating the 33-dimensional
staircase `m` times gives an exact ratio `(19/8)^m` to the cube count in dimension
`33*m`. This is a lower bound on the maximum, not an asymptotic upper bound. -/
namespace IvanovVertices.Staircase
open Set
open scoped BigOperators

/-- Split the ordinary `m*d` real coordinates into `m` blocks of `d`. -/
def blockCoords (m d : ℕ) : Space (m*d) ≃ₗ[ℝ] (Fin m → Space d) where
  toFun x i j := x (finProdFinEquiv (i,j))
  invFun y q := y (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
  left_inv x := by funext q; exact congrArg x (finProdFinEquiv.apply_symm_apply q)
  right_inv y := by funext i j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {d : ℕ} {ι : Type} (m : ℕ) (a : ι → Space d →ₗ[ℝ] ℝ) (b : ι → ℝ)

/-- A row acts on its own block, with zero coefficients on all other blocks. -/
def repeatedNormal (q : Fin m × ι) : Space (m*d) →ₗ[ℝ] ℝ :=
  (a q.2).comp ((LinearMap.proj q.1).comp (blockCoords m d).toLinearMap)

def repeatedOffset (q : Fin m × ι) : ℝ := b q.2

private theorem cut_repeated : cut (repeatedNormal m a) (repeatedOffset m b) =
    blockCoords m d ⁻¹' (univ.pi fun _ => cut a b) := by
  ext x
  exact ⟨fun h i _ j => h (i,j), fun h ⟨i,j⟩ => h i (mem_univ i) j⟩

/-- Repeating a primitive presentation preserves origin interior, boundedness, and
unboundedness after deletion of *any* single row. For the latter, the other blocks
can stay at zero while the affected block ranges over its row-deleted intersection. -/
theorem repeatedPrimitive [Fintype ι] (hp : Primitive a b) :
    Primitive (repeatedNormal m a) (repeatedOffset m b) := by
  let e := blockCoords m d
  let S : Set (Fin m → Space d) := univ.pi fun _ => cut a b
  have eq : cut (repeatedNormal m a) (repeatedOffset m b) = e ⁻¹' S := cut_repeated m a b
  have h0 : (0 : Space d) ∈ cut a b := interior_subset hp.1
  refine ⟨?_, ?_, ?_⟩
  · rw [eq]
    apply preimage_interior_subset_interior_preimage e.toContinuousLinearEquiv.continuous
    change e 0 ∈ interior (univ.pi fun _ => cut a b)
    rw [map_zero, interior_pi_set finite_univ]
    exact fun _ _ => hp.1
  · have hb : Bornology.IsBounded S := Bornology.IsBounded.pi (fun _ => hp.2.1)
    have H := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.lipschitz.isBounded_image hb
    rw [eq]
    exact H.subset (fun x hx => ⟨e x, hx, e.symm_apply_apply x⟩)
  · intro r H
    let proj := ((LinearMap.proj r.1).comp e.toLinearMap).toContinuousLinearMap
    apply hp.2.2 r.2
    apply (proj.lipschitz.isBounded_image H).subset
    intro z hz
    let y : Fin m → Space d := Function.update 0 r.1 z
    refine ⟨e.symm y, ?_, ?_⟩
    · intro q hq
      change a q.2 (e (e.symm y) q.1) ≤ b q.2
      rw [e.apply_symm_apply]
      by_cases hi : q.1 = r.1
      · simpa [y, hi] using hz q.2 (fun hj => hq (Prod.ext hi hj))
      · simpa [y, Function.update_of_ne hi] using h0 q.2
    · change e (e.symm y) r.1 = z
      simp [y]

/-- The exact count is multiplicative even before assuming primitivity. Linear
coordinate splitting preserves extreme points; `extremePoints_pi` handles the product. -/
theorem repeatedVertices :
    ((cut (repeatedNormal m a) (repeatedOffset m b)).extremePoints ℝ).encard =
    ((cut a b).extremePoints ℝ).encard ^ m := by
  let e := blockCoords m d
  rw [← e.injective.encard_image, image_extremePoints, cut_repeated, e.surjective.image_preimage]
  simp [extremePoints_pi]

/-- The 33-dimensional block has 31 intervals, hence 64 rows, and `19*2^30`
extreme points. These abbreviations specify every real row in every dimension `33*m`. -/
noncomputable abbrev power33Normal (m : ℕ) := repeatedNormal m (normal (slope 31))
noncomputable abbrev power33Offset (m : ℕ) := repeatedOffset m (offset (slope 31) (ceiling 31))

abbrev power33Body (m : ℕ) : Set (Space (m*33)) := cut (power33Normal m) (power33Offset m)

/-- Exact vertex and row counts for all positive powers (the empty power also works). -/
theorem power33Exact (m : ℕ) :
    Primitive (power33Normal m) (power33Offset m) ∧ Fintype.card (Fin m × Row 31) = m*64 ∧
    ((power33Body m).extremePoints ℝ).encard = (((19*2^30 : ℕ) : ℕ∞)^m) := by
  obtain ⟨hp,hv⟩ := familyExact 28
  refine ⟨repeatedPrimitive m _ _ hp, ?_, ?_⟩
  · simp [Row, Coord, Fintype.card_prod, Fintype.card_sum]
  · rw [power33Body, repeatedVertices]
    exact congrArg (· ^ m) hv

/-- Division-free exact exponential ratio plus an exponential lower bound.
Writing `V` for the vertex count, this says `V / 2^(33*m) = (19/8)^m` and,
in particular, `V ≥ 2^m * 2^(33*m)`. -/
theorem power33Exponential (m : ℕ) :
    (8 : ℕ∞)^m * ((power33Body m).extremePoints ℝ).encard = 19^m * 2^(m*33) ∧
    (2 : ℕ∞)^m * 2^(m*33) ≤ ((power33Body m).extremePoints ℝ).encard := by
  rw [(power33Exact m).2.2, Nat.mul_comm m 33, pow_mul]
  constructor
  · exact_mod_cast (show 8^m * (19*2^30 : ℕ)^m = 19^m * (2^33)^m by rw [← mul_pow, ← mul_pow]; rfl)
  · exact_mod_cast (show 2^m * (2^33)^m ≤ (19*2^30 : ℕ)^m by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by decide) m)

#print axioms repeatedPrimitive
#print axioms repeatedVertices
#print axioms power33Exact
#print axioms power33Exponential
end IvanovVertices.Staircase
