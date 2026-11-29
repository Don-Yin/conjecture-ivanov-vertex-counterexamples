import IvanovVertices.FacetGeometry
import IvanovVertices.FamilyProducts

/-! The facet dictionary applied to the explicit bodies. A staircase with `k` intervals has
`2k+2` facets: one where each coordinate vanishes and one where each cap is attained. Each
example is a primitive polytope in the sense of `IsPrimitivePolytope`, so the counterexamples
can be stated without any list of rows. -/
namespace IvanovVertices.Staircase
open Set

section Faces
variable {k : ℕ} {s b : Fin k → ℤ}

/-- The part of the staircase on which an untranslated coordinate vanishes. -/
def lowerFace (s b : Fin k → ℤ) (j : Coord k) : Set (X k) :=
  {x | x ∈ poly s b ∧ (x+1) (index j) = 0}

/-- The part of the staircase on which cap `i` is attained. -/
def upperFace (s b : Fin k → ℤ) (i : Fin k) : Set (X k) :=
  {x | x ∈ poly s b ∧
    (s i : ℝ)*(x+1) (index tId) + (x+1) (index uId) + (x+1) (index (.inr i)) = (b i : ℝ)}

theorem rowFace_inl (j : Coord k) : rowFace (normal s) (offset s b) (.inl j) = lowerFace s b j := by
  ext x
  have h : normal s (.inl j) x = offset s b (.inl j) ↔ (x+1) (index j) = 0 := by
    rw [offset, eq_sub_iff_add_eq, ← map_add]
    exact neg_eq_zero
  exact and_congr_right fun _ => h

theorem rowFace_inr (i : Fin k) : rowFace (normal s) (offset s b) (.inr i) = upperFace s b i := by
  ext x
  have h : normal s (.inr i) x = offset s b (.inr i) ↔
      (s i : ℝ)*(x+1) (index tId) + (x+1) (index uId) + (x+1) (index (.inr i)) = (b i : ℝ) := by
    rw [offset, eq_sub_iff_add_eq, ← map_add]
    exact Iff.rfl
  exact and_congr_right fun _ => h

private theorem card_row (k : ℕ) : Fintype.card (Row k) = 2*k+2 := by
  simp only [Row, Coord, Fintype.card_sum, Fintype.card_fin]; omega

/-- The facets of a primitive staircase: `k+2` lower faces and `k` upper faces, no others. -/
theorem staircase_isFacet_iff (h : Primitive (normal s) (offset s b)) {F : Set (X k)} :
    IsFacet (poly s b) F ↔
      (∃ j : Coord k, F = lowerFace s b j) ∨ ∃ i : Fin k, F = upperFace s b i := by
  rw [h.isFacet_iff]
  constructor
  · rintro ⟨j | i, rfl⟩
    · exact .inl ⟨j, rowFace_inl j⟩
    · exact .inr ⟨i, rowFace_inr i⟩
  · rintro (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨.inl j, (rowFace_inl j).symm⟩
    · exact ⟨.inr i, (rowFace_inr i).symm⟩

theorem staircase_facets (h : Primitive (normal s) (offset s b)) :
    {F : Set (X k) | IsFacet (poly s b) F}.encard = ((2*k+2 : ℕ) : ℕ∞) := by
  rw [h.encard_facets, card_row]

end Faces

/-! ### Dimension twelve -/

/-- The facets of the twelve-dimensional body are twelve lower and ten upper faces. -/
theorem twelve_isFacet_iff {F : Set (X 10)} : IsFacet (poly (slope 10) (ceiling 10)) F ↔
    (∃ j : Coord 10, F = lowerFace (slope 10) (ceiling 10) j) ∨
      ∃ i : Fin 10, F = upperFace (slope 10) (ceiling 10) i :=
  staircase_isFacet_iff twelveWitness.1

/-- The 22 rows of the twelve-dimensional system in bijection with the facets of its body. -/
noncomputable def twelveFacetEquiv :
    Row 10 ≃ {F : Set (X 10) // IsFacet (poly (slope 10) (ceiling 10)) F} :=
  twelveWitness.1.facetEquiv

/-- The twelve-dimensional body has exactly 22 facets. -/
theorem twelve_facets :
    {F : Set (X 10) | IsFacet (poly (slope 10) (ceiling 10)) F}.encard = 22 := by
  rw [twelveWitness.1.encard_facets]; rfl

/-- Its spill through the facet of a row is the intersection of the other 21 rows. -/
theorem twelve_spill (r : Row 10) :
    spill (poly (slope 10) (ceiling 10))
        {rowFace (normal (slope 10)) (offset (slope 10) (ceiling 10)) r} =
      {x | ∀ q, q ≠ r → normal (slope 10) q x ≤ offset (slope 10) (ceiling 10) q} :=
  twelveWitness.1.spill_rowFace r

theorem twelve_isPrimitivePolytope : IsPrimitivePolytope (poly (slope 10) (ceiling 10)) :=
  twelveWitness.1.isPrimitivePolytope

/-- A primitive polytope in real 12-space with 22 facets and 4352 extreme points. -/
theorem twelve_intrinsic : ∃ P : Set (Space 12), IsPrimitivePolytope P ∧
    {F : Set (Space 12) | IsFacet P F}.encard = 22 ∧ (P.extremePoints ℝ).encard = 4352 :=
  ⟨poly (slope 10) (ceiling 10), twelve_isPrimitivePolytope, twelve_facets, twelveWitness.2⟩

/-- The vertex bound fails for primitive polytopes, with no list of rows in the statement. -/
theorem not_vertex_bound_intrinsic : ¬ ∀ d : ℕ, 4 ≤ d → ∀ P : Set (Space d),
    IsPrimitivePolytope P → (P.extremePoints ℝ).encard ≤ (2 : ℕ∞)^d :=
  fun H => not_vertex_bound (vertex_bound_iff.mp H)

/-- The exposed points of the twelve-dimensional body also number 4352. -/
theorem twelve_exposedPoints :
    ((poly (slope 10) (ceiling 10)).exposedPoints ℝ).encard = 4352 := by
  rw [exposedPoints_cut]; exact twelveWitness.2

/-- So do its vertices in the sense of Ivanov: the points that are the whole intersection of
the body with a supporting hyperplane. -/
theorem twelve_hyperplaneVertices :
    {x : X 10 | IsHyperplaneFace (poly (slope 10) (ceiling 10)) {x}}.encard = 4352 := by
  have hn : (poly (slope 10) (ceiling 10)).Nontrivial :=
    (one_lt_encard_iff_nontrivial.mp (by rw [twelveWitness.2]; norm_num)).mono
      extremePoints_subset
  rw [setOf_isHyperplaneFace_singleton hn]; exact twelveWitness.2

/-- The vertex bound fails with vertices counted as exposed points. -/
theorem not_vertex_bound_exposed : ¬ ∀ d : ℕ, 4 ≤ d → ∀ P : Set (Space d),
    IsPrimitivePolytope P → (P.exposedPoints ℝ).encard ≤ (2 : ℕ∞)^d := fun H =>
  not_vertex_bound_intrinsic fun d hd P hP => hP.exposedPoints_eq ▸ H d hd P hP

/-! ### Dimension eleven -/

theorem eleven_facets :
    {F : Set (X 9) | IsFacet (poly (slope 9) (ceiling 9)) F}.encard = 20 := by
  rw [elevenWitness.1.encard_facets]; rfl

/-- A primitive polytope in real 11-space with 20 facets and the vertex count of the cube
that is not an affine cube. -/
theorem eleven_intrinsic : ∃ P : Set (Space 11), IsPrimitivePolytope P ∧
    {F : Set (Space 11) | IsFacet P F}.encard = 20 ∧ (P.extremePoints ℝ).encard = 2048 ∧
    ¬ ∃ f : Space 11 ≃ᵃ[ℝ] Space 11, P = f '' Icc (0 : Space 11) 1 :=
  ⟨poly (slope 9) (ceiling 9), elevenWitness.1.isPrimitivePolytope, eleven_facets,
    elevenWitness.2.1, elevenWitness.2.2⟩

theorem eleven_exposedPoints :
    ((poly (slope 9) (ceiling 9)).exposedPoints ℝ).encard = 2048 := by
  rw [exposedPoints_cut]; exact elevenWitness.2.1

/-! ### The family and its products -/

theorem family_isPrimitivePolytope (n : ℕ) :
    IsPrimitivePolytope (poly (slope (n+3)) (ceiling (n+3))) :=
  (familyExact n).1.isPrimitivePolytope

theorem family_isFacet_iff (n : ℕ) {F : Set (X (n+3))} :
    IsFacet (poly (slope (n+3)) (ceiling (n+3))) F ↔
      (∃ j : Coord (n+3), F = lowerFace (slope (n+3)) (ceiling (n+3)) j) ∨
        ∃ i : Fin (n+3), F = upperFace (slope (n+3)) (ceiling (n+3)) i :=
  staircase_isFacet_iff (familyExact n).1

/-- The staircase with `k = n+3` intervals, of dimension `k+2`, has `2k+2` facets. -/
theorem family_facets (n : ℕ) :
    {F : Set (X (n+3)) | IsFacet (poly (slope (n+3)) (ceiling (n+3))) F}.encard =
      ((2*(n+3)+2 : ℕ) : ℕ∞) :=
  staircase_facets (familyExact n).1

theorem family_exposedPoints (n : ℕ) :
    ((poly (slope (n+3)) (ceiling (n+3))).exposedPoints ℝ).encard =
      (((n+10)*2^(n+1) : ℕ) : ℕ∞) := by
  rw [exposedPoints_cut]; exact (familyExact n).2

/-- For each `d ≥ 12` a primitive polytope in `Space d` with `2*d-2` facets and more than
`2^d` extreme points. -/
theorem everyDimension_intrinsic (d : ℕ) (hd : 12 ≤ d) :
    ∃ P : Set (Space d), IsPrimitivePolytope P ∧
      {F : Set (Space d) | IsFacet P F}.encard = ((2*d-2 : ℕ) : ℕ∞) ∧
      (P.extremePoints ℝ).encard = (((d+5) * 2^(d-4) : ℕ) : ℕ∞) ∧
      (2 : ℕ∞)^d < (P.extremePoints ℝ).encard := by
  obtain ⟨a, b, hcard, hp, hv, hlt⟩ := everyDimension_counterexample d hd
  exact ⟨cut a b, hp.isPrimitivePolytope, by rw [hp.encard_facets, hcard], hv, hlt⟩

/-- A product of `m` copies of a primitive system has `m` times as many facets. -/
theorem repeated_facets {d : ℕ} {ι : Type} [Fintype ι] (m : ℕ) (a : ι → Space d →ₗ[ℝ] ℝ)
    (b : ι → ℝ) (hp : Primitive a b) :
    {F : Set (Space (m*d)) | IsFacet (cut (repeatedNormal m a) (repeatedOffset m b)) F}.encard =
      ((m * Fintype.card ι : ℕ) : ℕ∞) := by
  rw [(repeatedPrimitive m a b hp).encard_facets, Fintype.card_prod, Fintype.card_fin]

theorem power33_isPrimitivePolytope (m : ℕ) : IsPrimitivePolytope (power33Body m) :=
  (power33Exact m).1.isPrimitivePolytope

theorem power33_facets (m : ℕ) :
    {F : Set (Space (m*33)) | IsFacet (power33Body m) F}.encard = ((m*64 : ℕ) : ℕ∞) := by
  rw [(power33Exact m).1.encard_facets, (power33Exact m).2.1]

/-! ### A repeated row -/

/-- The facet count belongs to the set, not to the list of rows. The segment `[-1,1]`, written
with its upper bound twice, has three rows and two facets: `encard_facets` needs irredundancy. -/
theorem repeatedRow_facets : ∃ (a : Fin 3 → Space 1 →ₗ[ℝ] ℝ) (b : Fin 3 → ℝ),
    {F : Set (Space 1) | IsFacet (cut a b) F}.encard = 2 := by
  let p : Space 1 →ₗ[ℝ] ℝ := LinearMap.proj 0
  have hcut : cut ![p, p, -p] (fun _ => 1) = cut ![p, -p] (fun _ => 1) := by
    ext x
    simp [cut, Fin.forall_fin_succ]
  have hs : StrictlyFeasible ![p, -p] (fun _ => (1 : ℝ)) :=
    ⟨0, by simp⟩
  have hi : Irredundant ![p, -p] (fun _ => (1 : ℝ)) := by
    rw [Irredundant, Fin.forall_fin_two]
    exact ⟨⟨fun _ => 2, by norm_num [Fin.forall_fin_two, p], by simp [p]⟩,
      ⟨fun _ => -2, by norm_num [Fin.forall_fin_two, p], by simp [p]⟩⟩
  exact ⟨_, _, by rw [hcut, encard_facets hs hi]; rfl⟩

#print axioms repeatedRow_facets
#print axioms staircase_isFacet_iff
#print axioms twelve_isFacet_iff
#print axioms twelveFacetEquiv
#print axioms twelve_facets
#print axioms twelve_spill
#print axioms twelve_isPrimitivePolytope
#print axioms twelve_intrinsic
#print axioms not_vertex_bound_intrinsic
#print axioms twelve_exposedPoints
#print axioms twelve_hyperplaneVertices
#print axioms not_vertex_bound_exposed
#print axioms eleven_intrinsic
#print axioms family_isFacet_iff
#print axioms family_facets
#print axioms everyDimension_intrinsic
#print axioms repeated_facets
#print axioms power33_facets

end IvanovVertices.Staircase
