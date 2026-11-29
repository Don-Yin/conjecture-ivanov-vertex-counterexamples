import IvanovVertices.FacetGeometry
import IvanovVertices.PolytopeDictionary

/-! Dimensions of faces, in the vocabulary of `FacetGeometry`. In a strictly feasible system
without redundant rows each row face spans the hyperplane of its row, so every facet has
codimension one. Conversely a proper face of codimension one is a facet, so the facets are
exactly the proper faces of that dimension. The affine span of a facet is the boundary of
the supporting halfspace along it, so naming the hyperplane of a facet by its affine hull,
as Ivanov does, or by its supporting halfspace gives the same hyperplane. A face in the
sense of Ivanov, the intersection with a supporting hyperplane, is a proper face, so the
facets are also exactly his faces of codimension one. The proper faces of dimension zero are
the singletons of the extreme points. The twelve-dimensional body has 22 faces of dimension
eleven and 4352 of dimension zero. -/
namespace IvanovVertices.Staircase
open Set

section Vertices
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- Unless the set is itself that point, a singleton is a proper face exactly at an extreme
point. -/
theorem isProperFace_singleton {x : E} (hP : P ≠ {x}) :
    IsProperFace P {x} ↔ x ∈ P.extremePoints ℝ :=
  ⟨fun h => isExtreme_singleton.mp h.isExtreme, fun h =>
    ⟨singleton_nonempty x, fun e => hP e.symm, convex_singleton x, isExtreme_singleton.mpr h⟩⟩

/-- In a set with more than one point, the points that are proper faces on their own are the
extreme points. -/
theorem setOf_isProperFace_singleton (hP : ¬ P.Subsingleton) :
    {x | IsProperFace P {x}} = P.extremePoints ℝ :=
  Set.ext fun _ => isProperFace_singleton fun e => hP (e ▸ subsingleton_singleton)

/-- A face in the sense of Ivanov is an extreme subset: an inequality that is tight strictly
inside a segment of the set is tight at both ends. -/
theorem IsHyperplaneFace.isExtreme {F : Set E} (h : IsHyperplaneFace P F) :
    IsExtreme ℝ P F := by
  obtain ⟨-, f, c, -, hle, rfl⟩ := h
  refine ⟨fun x hx => hx.1, fun x hx y hy z hz hzxy => ⟨hx, ?_⟩⟩
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hzxy
  have hz2 : u * f x + v * f y = c := by simpa using hz.2
  by_contra hne
  have h1 := mul_lt_mul_of_pos_left (lt_of_le_of_ne (hle x hx) hne) hu
  have h2 := mul_le_mul_of_nonneg_left (hle y hy) hv.le
  have h3 : u * c + v * c = c := by rw [← add_mul, huv, one_mul]
  linarith

/-- A face in the sense of Ivanov of a convex set is convex. -/
theorem IsHyperplaneFace.convex {F : Set E} (h : IsHyperplaneFace P F) (hP : Convex ℝ P) :
    Convex ℝ F := by
  obtain ⟨-, f, c, -, -, rfl⟩ := h
  exact hP.inter (convex_hyperplane f.isLinear c)

/-- A face in the sense of Ivanov of a convex set is a proper face, unless it is the whole
set. -/
theorem IsHyperplaneFace.isProperFace {F : Set E} (h : IsHyperplaneFace P F)
    (hP : Convex ℝ P) (hne : F ≠ P) : IsProperFace P F :=
  ⟨(show F.Nonempty ∧ _ from h).1, hne, h.convex hP, h.isExtreme⟩

end Vertices

section Dimension
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Set E}

/-- In a set with more than one point, the proper faces of dimension zero are the singletons
of the extreme points. -/
theorem setOf_isProperFace_finrank_eq_zero (hP : ¬ P.Subsingleton) :
    {F : Set E | IsProperFace P F ∧ Module.finrank ℝ (vectorSpan ℝ F) = 0} =
      singleton '' P.extremePoints ℝ := by
  rw [← setOf_isExtreme_finrank_eq_zero]
  ext F
  constructor
  · rintro ⟨hF, hdim⟩
    exact ⟨hF.isExtreme, hF.nonempty, hdim⟩
  · rintro ⟨hF, hne, hdim⟩
    have hsub : F.Subsingleton :=
      (vectorSpan_eq_bot_iff_subsingleton ℝ).mp (Submodule.finrank_eq_zero.mp hdim)
    exact ⟨⟨hne, fun e => hP (e ▸ hsub), hsub.convex, hF⟩, hdim⟩

end Dimension

section Rows
variable {d : ℕ} {ι : Type} {a : ι → Space d →ₗ[ℝ] ℝ} {b : ι → ℝ}

/-- In a strictly feasible system with no redundant row, each row face spans the hyperplane
of its row. -/
theorem coe_affineSpan_rowFace [Finite ι] (hs : StrictlyFeasible a b) (hi : Irredundant a b)
    (i : ι) : (affineSpan ℝ (rowFace a b i) : Set (Space d)) = {y | a i y = b i} := by
  obtain ⟨z, -, hz, hlt⟩ := exists_tight_only hs hi i
  exact coe_affineSpan_tight_of_tight_only hz hlt

private theorem row_ne_zero (hs : StrictlyFeasible a b) (hi : Irredundant a b) (i : ι) :
    a i ≠ 0 := by
  obtain ⟨z, -, hz, -⟩ := exists_tight_only hs hi i
  obtain ⟨x, hx⟩ := hs
  intro e
  have h := hx i
  rw [e, LinearMap.zero_apply] at h hz
  exact h.ne hz

/-- In such a system every row face has codimension one. -/
theorem finrank_rowFace [Finite ι] (hs : StrictlyFeasible a b) (hi : Irredundant a b) (i : ι) :
    Module.finrank ℝ (vectorSpan ℝ (rowFace a b i)) + 1 = d := by
  obtain ⟨z, -, hz, hlt⟩ := exists_tight_only hs hi i
  exact finrank_tight_of_tight_only hz hlt (row_ne_zero hs hi i)

/-- Every facet of such a body has codimension one. The notion of facet names no row. -/
theorem finrank_facet [Finite ι] (hs : StrictlyFeasible a b) (hi : Irredundant a b)
    {F : Set (Space d)} (hF : IsFacet (cut a b) F) :
    Module.finrank ℝ (vectorSpan ℝ F) + 1 = d := by
  obtain ⟨i, rfl⟩ := (isFacet_iff_rowFace hs hi).mp hF
  exact finrank_rowFace hs hi i

/-- Conversely a proper face of codimension one is a facet: it lies in a row face of the
same dimension, and dimension separates faces. -/
theorem isFacet_of_finrank [Finite ι] (hs : StrictlyFeasible a b) (hi : Irredundant a b)
    {F : Set (Space d)} (hF : IsProperFace (cut a b) F)
    (hdim : Module.finrank ℝ (vectorSpan ℝ F) + 1 = d) : IsFacet (cut a b) F := by
  obtain ⟨i, hsub⟩ := hF.subset_rowFace
  have hle : Module.finrank ℝ (vectorSpan ℝ (rowFace a b i)) ≤
      Module.finrank ℝ (vectorSpan ℝ F) :=
    (Nat.add_right_cancel ((finrank_rowFace hs hi i).trans hdim.symm)).le
  have he : F = rowFace a b i :=
    eq_of_isExtreme_of_finrank_le hF.isExtreme hF.convex hF.nonempty hsub (fun _ hx => hx.1) hle
  exact he ▸ rowFace_isFacet hs hi i

/-- The facets are exactly the proper faces of codimension one. -/
theorem isFacet_iff_finrank [Finite ι] (hs : StrictlyFeasible a b) (hi : Irredundant a b)
    {F : Set (Space d)} : IsFacet (cut a b) F ↔
      IsProperFace (cut a b) F ∧ Module.finrank ℝ (vectorSpan ℝ F) + 1 = d :=
  ⟨fun h => ⟨h.1, finrank_facet hs hi h⟩, fun h => isFacet_of_finrank hs hi h.1 h.2⟩

/-- The boundary of a closed halfspace is its hyperplane. -/
theorem frontier_halfspace {f : Space d →ₗ[ℝ] ℝ} (hf : f ≠ 0) (c : ℝ) :
    frontier {x | f x ≤ c} = {x | f x = c} := by
  have h := (LinearMap.isOpenMap_of_finiteDimensional f
    (LinearMap.surjective hf)).preimage_frontier_eq_frontier_preimage
      f.continuous_of_finiteDimensional (Iic c)
  rw [frontier_Iic] at h
  exact h.symm

/-- The hyperplane of a facet: the boundary of a supporting halfspace along a facet is the
affine span of that facet. -/
theorem facet_frontier [Finite ι] (hs : StrictlyFeasible a b) (hi : Irredundant a b)
    {F H : Set (Space d)} (hF : IsFacet (cut a b) F)
    (hH : IsSupportingHalfspace (cut a b) F H) :
    frontier H = (affineSpan ℝ F : Set (Space d)) := by
  obtain ⟨i, rfl⟩ := (isFacet_iff_rowFace hs hi).mp hF
  rw [(isSupportingHalfspace_rowFace_iff hs hi i).mp hH, coe_affineSpan_rowFace hs hi i]
  exact frontier_halfspace (row_ne_zero hs hi i) (b i)

/-- The supporting halfspaces along a facet are the closed halfspaces that contain the body
and are bounded by the affine span of the facet. -/
theorem supportingHalfspace_iff_affineSpan [Finite ι] (hs : StrictlyFeasible a b)
    (hi : Irredundant a b) {F H : Set (Space d)} (hF : IsFacet (cut a b) F) :
    IsSupportingHalfspace (cut a b) F H ↔
      ∃ (f : Space d →ₗ[ℝ] ℝ) (c : ℝ), H = {x | f x ≤ c} ∧ cut a b ⊆ H ∧
        (affineSpan ℝ F : Set (Space d)) = {x | f x = c} := by
  constructor
  · intro hH
    have hfr := facet_frontier hs hi hF hH
    obtain ⟨f, c, hf, rfl, hP, -⟩ := hH
    exact ⟨f, c, rfl, hP, by rw [← hfr, frontier_halfspace hf c]⟩
  · rintro ⟨f, c, rfl, hP, hspan⟩
    refine ⟨f, c, ?_, rfl, hP, fun x hx => ?_⟩
    · rintro rfl
      obtain ⟨i, rfl⟩ := (isFacet_iff_rowFace hs hi).mp hF
      obtain ⟨z, hzc, hz, -⟩ := exists_tight_only hs hi i
      have hzmem : z ∈ (affineSpan ℝ (rowFace a b i) : Set (Space d)) :=
        subset_affineSpan ℝ _ ⟨hzc, hz⟩
      rw [hspan] at hzmem
      have hc : (0 : ℝ) = c := hzmem
      obtain ⟨x, hx⟩ := hs
      have hxmem : x ∈ (affineSpan ℝ (rowFace a b i) : Set (Space d)) := by
        rw [hspan]
        exact hc
      rw [coe_affineSpan_rowFace ⟨x, hx⟩ hi i] at hxmem
      exact (hx i).ne hxmem
    · have h : x ∈ (affineSpan ℝ F : Set (Space d)) := subset_affineSpan ℝ F hx
      rw [hspan] at h
      exact h

/-- Each row face of a primitive system spans the hyperplane of its row. -/
theorem Primitive.coe_affineSpan_rowFace [Fintype ι] (h : Primitive a b) (i : ι) :
    (affineSpan ℝ (rowFace a b i) : Set (Space d)) = {y | a i y = b i} :=
  Staircase.coe_affineSpan_rowFace h.strictlyFeasible h.irredundant i

/-- Each row face of a primitive system has codimension one. -/
theorem Primitive.finrank_rowFace [Fintype ι] (h : Primitive a b) (i : ι) :
    Module.finrank ℝ (vectorSpan ℝ (rowFace a b i)) + 1 = d :=
  Staircase.finrank_rowFace h.strictlyFeasible h.irredundant i

/-- Each facet of a primitive body has codimension one. -/
theorem Primitive.finrank_facet [Fintype ι] (h : Primitive a b) {F : Set (Space d)}
    (hF : IsFacet (cut a b) F) : Module.finrank ℝ (vectorSpan ℝ F) + 1 = d :=
  Staircase.finrank_facet h.strictlyFeasible h.irredundant hF

/-- The facets of a primitive body are exactly its proper faces of codimension one. -/
theorem Primitive.isFacet_iff_finrank [Fintype ι] (h : Primitive a b) {F : Set (Space d)} :
    IsFacet (cut a b) F ↔
      IsProperFace (cut a b) F ∧ Module.finrank ℝ (vectorSpan ℝ F) + 1 = d :=
  Staircase.isFacet_iff_finrank h.strictlyFeasible h.irredundant

/-- A primitive body has as many proper faces of codimension one as rows. -/
theorem Primitive.encard_codim_one [Fintype ι] (h : Primitive a b) :
    {F : Set (Space d) | IsProperFace (cut a b) F ∧
      Module.finrank ℝ (vectorSpan ℝ F) + 1 = d}.encard = Fintype.card ι := by
  have he : {F : Set (Space d) | IsProperFace (cut a b) F ∧
      Module.finrank ℝ (vectorSpan ℝ F) + 1 = d} = {F | IsFacet (cut a b) F} :=
    Set.ext fun _ => h.isFacet_iff_finrank.symm
  rw [he]
  exact h.encard_facets

/-- The facets of a primitive body are exactly its faces in the sense of Ivanov that have
codimension one. Such a face is not the whole body, which is full-dimensional. -/
theorem Primitive.facet_iff_face [Fintype ι] (h : Primitive a b) {F : Set (Space d)} :
    IsFacet (cut a b) F ↔
      IsHyperplaneFace (cut a b) F ∧ Module.finrank ℝ (vectorSpan ℝ F) + 1 = d := by
  constructor
  · intro hF
    exact ⟨isHyperplaneFace_of_isFacet h.strictlyFeasible h.irredundant hF, h.finrank_facet hF⟩
  · rintro ⟨hF, hdim⟩
    refine h.isFacet_iff_finrank.mpr ⟨hF.isProperFace convex_cut fun e => ?_, hdim⟩
    rw [e, h.finrank_cut] at hdim
    exact Nat.succ_ne_self d hdim

/-- Along a facet of a primitive body, the boundary of the supporting halfspace is the affine
span of the facet. -/
theorem Primitive.facet_frontier [Fintype ι] (h : Primitive a b) {F H : Set (Space d)}
    (hF : IsFacet (cut a b) F) (hH : IsSupportingHalfspace (cut a b) F H) :
    frontier H = (affineSpan ℝ F : Set (Space d)) :=
  Staircase.facet_frontier h.strictlyFeasible h.irredundant hF hH

end Rows

section Intrinsic
variable {d : ℕ} {P : Set (Space d)}

/-- A primitive polytope is full-dimensional. -/
theorem IsPrimitivePolytope.affineSpan_top (hP : IsPrimitivePolytope P) :
    affineSpan ℝ P = ⊤ := by
  obtain ⟨ι, _, a, b, h, rfl⟩ := isPrimitivePolytope_iff.mp hP
  exact h.affineSpan_cut

/-- A primitive polytope with `N` extreme points is the convex hull of `N` points. -/
theorem IsPrimitivePolytope.exists_hull (hP : IsPrimitivePolytope P) {N : ℕ}
    (hN : (P.extremePoints ℝ).encard = N) :
    ∃ V : Finset (Space d), V.card = N ∧ (V : Set (Space d)) = P.extremePoints ℝ ∧
      convexHull ℝ (V : Set (Space d)) = P := by
  obtain ⟨ι, _, a, b, rfl⟩ := hP.polyhedral
  exact exists_finset_convexHull_eq_cut hP.isBounded hN

/-- Every facet of a primitive polytope has codimension one. -/
theorem IsPrimitivePolytope.finrank_facet (hP : IsPrimitivePolytope P) {F : Set (Space d)}
    (hF : IsFacet P F) : Module.finrank ℝ (vectorSpan ℝ F) + 1 = d := by
  obtain ⟨ι, _, a, b, h, rfl⟩ := isPrimitivePolytope_iff.mp hP
  exact h.finrank_facet hF

/-- The facets of a primitive polytope are exactly its proper faces of codimension one. -/
theorem IsPrimitivePolytope.facet_iff_dim (hP : IsPrimitivePolytope P) {F : Set (Space d)} :
    IsFacet P F ↔ IsProperFace P F ∧ Module.finrank ℝ (vectorSpan ℝ F) + 1 = d := by
  obtain ⟨ι, _, a, b, h, rfl⟩ := isPrimitivePolytope_iff.mp hP
  exact h.isFacet_iff_finrank

/-- The facets of a primitive polytope are exactly its faces in the sense of Ivanov that have
codimension one. -/
theorem IsPrimitivePolytope.facet_iff_face (hP : IsPrimitivePolytope P) {F : Set (Space d)} :
    IsFacet P F ↔ IsHyperplaneFace P F ∧ Module.finrank ℝ (vectorSpan ℝ F) + 1 = d := by
  obtain ⟨ι, _, a, b, h, rfl⟩ := isPrimitivePolytope_iff.mp hP
  exact h.facet_iff_face

/-- In a primitive polytope the affine span of a facet is the boundary of the supporting
halfspace along it. -/
theorem IsPrimitivePolytope.facet_frontier (hP : IsPrimitivePolytope P) {F H : Set (Space d)}
    (hF : IsFacet P F) (hH : IsSupportingHalfspace P F H) :
    frontier H = (affineSpan ℝ F : Set (Space d)) := by
  obtain ⟨ι, _, a, b, h, rfl⟩ := isPrimitivePolytope_iff.mp hP
  exact h.facet_frontier hF hH

/-- In a primitive polytope the supporting halfspaces along a facet are the closed halfspaces
that contain the polytope and are bounded by the affine span of the facet. -/
theorem IsPrimitivePolytope.supporting_iff (hP : IsPrimitivePolytope P) {F H : Set (Space d)}
    (hF : IsFacet P F) : IsSupportingHalfspace P F H ↔
      ∃ (f : Space d →ₗ[ℝ] ℝ) (c : ℝ), H = {x | f x ≤ c} ∧ P ⊆ H ∧
        (affineSpan ℝ F : Set (Space d)) = {x | f x = c} := by
  obtain ⟨ι, _, a, b, h, rfl⟩ := isPrimitivePolytope_iff.mp hP
  exact supportingHalfspace_iff_affineSpan h.strictlyFeasible h.irredundant hF

end Intrinsic

section Twelve

private theorem twelve_not_subsingleton : ¬ (poly (slope 10) (ceiling 10)).Subsingleton := by
  intro hsub
  have h := encard_le_one_iff_subsingleton.mpr (hsub.anti (extremePoints_subset (𝕜 := ℝ)))
  rw [twelveWitness.2] at h
  exact absurd h (by decide)

/-- Exactly 4352 points of the twelve-dimensional body are proper faces on their own. -/
theorem twelve_singleton_faces :
    {x : X 10 | IsProperFace (poly (slope 10) (ceiling 10)) {x}}.encard = 4352 := by
  rw [setOf_isProperFace_singleton twelve_not_subsingleton]
  exact twelveWitness.2

/-- The twelve-dimensional body has exactly 4352 proper faces of dimension zero. -/
theorem twelve_zero_dimensional_faces :
    {F : Set (X 10) | IsProperFace (poly (slope 10) (ceiling 10)) F ∧
      Module.finrank ℝ (vectorSpan ℝ F) = 0}.encard = 4352 := by
  rw [setOf_isProperFace_finrank_eq_zero twelve_not_subsingleton,
    singleton_injective.encard_image]
  exact twelveWitness.2

/-- Each of the 22 row faces spans the hyperplane of its row. -/
theorem twelve_affineSpan_rowFace (r : Row 10) :
    (affineSpan ℝ (rowFace (normal (slope 10)) (offset (slope 10) (ceiling 10)) r) :
      Set (X 10)) = {y | normal (slope 10) r y = offset (slope 10) (ceiling 10) r} :=
  twelveWitness.1.coe_affineSpan_rowFace r

/-- Each of the 22 row faces has dimension eleven. -/
theorem twelve_finrank_rowFace (r : Row 10) :
    Module.finrank ℝ
      (vectorSpan ℝ (rowFace (normal (slope 10)) (offset (slope 10) (ceiling 10)) r)) = 11 := by
  have h := twelveWitness.1.finrank_rowFace r
  omega

/-- Each facet of the twelve-dimensional body has dimension eleven. -/
theorem twelve_finrank_facet {F : Set (X 10)} (hF : IsFacet (poly (slope 10) (ceiling 10)) F) :
    Module.finrank ℝ (vectorSpan ℝ F) = 11 := by
  have h := twelveWitness.1.finrank_facet hF
  omega

/-- The facets of the twelve-dimensional body are its proper faces of dimension eleven. -/
theorem twelve_isFacet_iff_finrank {F : Set (X 10)} :
    IsFacet (poly (slope 10) (ceiling 10)) F ↔
      IsProperFace (poly (slope 10) (ceiling 10)) F ∧
        Module.finrank ℝ (vectorSpan ℝ F) = 11 := by
  rw [twelveWitness.1.isFacet_iff_finrank]
  exact and_congr_right fun _ => by omega

/-- The twelve-dimensional body has exactly 22 proper faces of dimension eleven. -/
theorem twelve_eleven_dimensional_faces :
    {F : Set (X 10) | IsProperFace (poly (slope 10) (ceiling 10)) F ∧
      Module.finrank ℝ (vectorSpan ℝ F) = 11}.encard = 22 := by
  have he : {F : Set (X 10) | IsProperFace (poly (slope 10) (ceiling 10)) F ∧
      Module.finrank ℝ (vectorSpan ℝ F) = 11} =
      {F | IsFacet (poly (slope 10) (ceiling 10)) F} :=
    Set.ext fun _ => twelve_isFacet_iff_finrank.symm
  rw [he, twelveWitness.1.encard_facets]
  rfl

/-- The facets of the twelve-dimensional body are its faces in the sense of Ivanov of
dimension eleven. -/
theorem twelve_facet_iff_face {F : Set (X 10)} :
    IsFacet (poly (slope 10) (ceiling 10)) F ↔
      IsHyperplaneFace (poly (slope 10) (ceiling 10)) F ∧
        Module.finrank ℝ (vectorSpan ℝ F) = 11 := by
  rw [twelveWitness.1.facet_iff_face]
  exact and_congr_right fun _ => by omega

/-- The twelve-dimensional body has exactly 22 faces in the sense of Ivanov of dimension
eleven. -/
theorem twelve_hyperplane_facets :
    {F : Set (X 10) | IsHyperplaneFace (poly (slope 10) (ceiling 10)) F ∧
      Module.finrank ℝ (vectorSpan ℝ F) = 11}.encard = 22 := by
  have he : {F : Set (X 10) | IsHyperplaneFace (poly (slope 10) (ceiling 10)) F ∧
      Module.finrank ℝ (vectorSpan ℝ F) = 11} =
      {F | IsFacet (poly (slope 10) (ceiling 10)) F} :=
    Set.ext fun _ => twelve_facet_iff_face.symm
  rw [he, twelveWitness.1.encard_facets]
  rfl

/-- Along each facet of the twelve-dimensional body, the boundary of the supporting halfspace
is the affine span of the facet. -/
theorem twelve_facet_frontier {F H : Set (X 10)}
    (hF : IsFacet (poly (slope 10) (ceiling 10)) F)
    (hH : IsSupportingHalfspace (poly (slope 10) (ceiling 10)) F H) :
    frontier H = (affineSpan ℝ F : Set (X 10)) :=
  twelveWitness.1.facet_frontier hF hH

/-- The twelve-dimensional counterexample as a polytope, with no list of rows in the
statement. It is a primitive polytope in real 12-space and the convex hull of 4352 points.
These points are its singleton faces, and also its vertices in the sense of Ivanov. It spans
the whole space. It has exactly 22 facets; they are its proper faces of dimension eleven,
also its faces of dimension eleven in the sense of Ivanov, and the affine span of each one
bounds the supporting halfspace along it. -/
theorem twelve_dictionary : ∃ P : Set (Space 12), IsPrimitivePolytope P ∧
    (∃ V : Finset (Space 12), V.card = 4352 ∧ convexHull ℝ (V : Set (Space 12)) = P ∧
      (V : Set (Space 12)) = {x | IsExtreme ℝ P {x}} ∧
      (V : Set (Space 12)) = {x | IsHyperplaneFace P {x}}) ∧
    affineSpan ℝ P = ⊤ ∧
    {F : Set (Space 12) | IsFacet P F}.encard = 22 ∧
    (∀ F : Set (Space 12),
      IsFacet P F ↔ IsProperFace P F ∧ Module.finrank ℝ (vectorSpan ℝ F) = 11) ∧
    (∀ F : Set (Space 12),
      IsFacet P F ↔ IsHyperplaneFace P F ∧ Module.finrank ℝ (vectorSpan ℝ F) = 11) ∧
    ∀ F H : Set (Space 12), IsFacet P F → IsSupportingHalfspace P F H →
      frontier H = (affineSpan ℝ F : Set (Space 12)) := by
  obtain ⟨V, hc, hV, hull⟩ := twelve_polytope
  have hn : (poly (slope 10) (ceiling 10)).Nontrivial :=
    not_subsingleton_iff.mp twelve_not_subsingleton
  have hfac : {F : Set (X 10) | IsFacet (poly (slope 10) (ceiling 10)) F}.encard = 22 := by
    rw [twelveWitness.1.encard_facets]
    rfl
  exact ⟨poly (slope 10) (ceiling 10), twelveWitness.1.isPrimitivePolytope,
    ⟨V, hc, hull, hV.trans (setOf_isExtreme_singleton _).symm,
      hV.trans (setOf_isHyperplaneFace_singleton hn).symm⟩,
    twelve_affineSpan, hfac, fun _ => twelve_isFacet_iff_finrank,
    fun _ => twelve_facet_iff_face, fun _ _ hF hH => twelve_facet_frontier hF hH⟩

end Twelve

#print axioms setOf_isProperFace_singleton
#print axioms setOf_isProperFace_finrank_eq_zero
#print axioms coe_affineSpan_rowFace
#print axioms finrank_rowFace
#print axioms isFacet_iff_finrank
#print axioms facet_frontier
#print axioms supportingHalfspace_iff_affineSpan
#print axioms Primitive.finrank_facet
#print axioms Primitive.isFacet_iff_finrank
#print axioms Primitive.encard_codim_one
#print axioms IsPrimitivePolytope.affineSpan_top
#print axioms IsPrimitivePolytope.exists_hull
#print axioms IsPrimitivePolytope.facet_iff_dim
#print axioms IsPrimitivePolytope.facet_iff_face
#print axioms IsPrimitivePolytope.facet_frontier
#print axioms IsPrimitivePolytope.supporting_iff
#print axioms twelve_singleton_faces
#print axioms twelve_zero_dimensional_faces
#print axioms twelve_affineSpan_rowFace
#print axioms twelve_finrank_rowFace
#print axioms twelve_finrank_facet
#print axioms twelve_isFacet_iff_finrank
#print axioms twelve_eleven_dimensional_faces
#print axioms twelve_facet_iff_face
#print axioms twelve_hyperplane_facets
#print axioms twelve_facet_frontier
#print axioms twelve_dictionary

end IvanovVertices.Staircase
