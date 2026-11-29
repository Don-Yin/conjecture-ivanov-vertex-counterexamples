import IvanovVertices.IvanovCounterexample

/-! The polytope behind a halfspace system. A bounded intersection of halfspaces with finitely
many extreme points is their convex hull: Krein–Milman gives the closure of that hull, and the
hull of finitely many points is already closed. The vertices are named without any row. They
are the points whose singleton is an extreme subset, and they lie in every generating set.
A row that is the only tight row at some point has a face spanning the whole hyperplane of
that row, and a face is determined by its affine span. The twelve-dimensional body is thus a
full-dimensional polytope with exactly 4352 vertices. Only the witness of
`IvanovCounterexample` is used. -/
namespace IvanovVertices.Staircase
open Set Filter Topology

section Hull
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Krein–Milman without the closure: a compact convex set with finitely many extreme points
is their convex hull, because the convex hull of finitely many points is already closed. -/
theorem convexHull_extremePoints_of_finite {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K)
    (hf : (K.extremePoints ℝ).Finite) : convexHull ℝ (K.extremePoints ℝ) = K := by
  have h := closure_convexHull_extremePoints hK hc
  rwa [(hf.isClosed_convexHull ℝ).closure_eq] at h

end Hull

section Vertices
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The points whose singleton is an extreme subset are the extreme points. Neither side
mentions a halfspace. -/
theorem setOf_isExtreme_singleton (P : Set E) :
    {x | IsExtreme ℝ P {x}} = P.extremePoints ℝ :=
  Set.ext fun _ => isExtreme_singleton

end Vertices

section Faces
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P F G : Set E}

/-- The nonempty extreme subsets of dimension zero are the singletons of the extreme points. -/
theorem setOf_isExtreme_finrank_eq_zero (P : Set E) :
    {F : Set E | IsExtreme ℝ P F ∧ F.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ F) = 0} =
      singleton '' P.extremePoints ℝ := by
  ext F
  constructor
  · rintro ⟨hF, hne, hdim⟩
    obtain ⟨x, rfl⟩ := exists_eq_singleton_iff_nonempty_subsingleton.mpr
      ⟨hne, (vectorSpan_eq_bot_iff_subsingleton ℝ).mp (Submodule.finrank_eq_zero.mp hdim)⟩
    exact ⟨x, isExtreme_singleton.mp hF, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨isExtreme_singleton.mpr hx, singleton_nonempty x, by simp⟩

/-- A convex extreme subset is cut out by its affine span: a point `q` of the set that lies
in the affine span of the subset belongs to the subset. A short step from a relative interior
point `m` of the subset away from `q` stays in the subset, so `m` is strictly between `q` and
a point of the subset. -/
theorem inter_affineSpan_subset (hF : IsExtreme ℝ P F) (hc : Convex ℝ F) :
    P ∩ (affineSpan ℝ F : Set E) ⊆ F := by
  rintro q ⟨hqP, hqF⟩
  obtain ⟨x, hx⟩ := ((affineSpan_nonempty ℝ).mp ⟨q, hqF⟩).intrinsicInterior hc
  obtain ⟨m, hm, rfl⟩ := mem_intrinsicInterior.mp hx
  let g : ℝ → affineSpan ℝ F := fun ε =>
    ⟨ε • ((m : E) - q) + m, (affineSpan ℝ F).smul_vsub_vadd_mem ε m.2 hqF m.2⟩
  have hg : Continuous g := Continuous.subtype_mk (by fun_prop) _
  have hg0 : g 0 = m := Subtype.ext (by simp [g])
  have hev : ∀ᶠ ε : ℝ in 𝓝 0, g ε ∈ interior ((↑) ⁻¹' F : Set (affineSpan ℝ F)) :=
    hg.continuousAt.eventually_mem (by rw [hg0]; exact isOpen_interior.mem_nhds hm)
  obtain ⟨ε, hε, hpos⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Ioi 0))).exists
  have hpos : (0 : ℝ) < ε := hpos
  have hp : g ε ∈ ((↑) ⁻¹' F : Set (affineSpan ℝ F)) := interior_subset hε
  have hmF : m ∈ ((↑) ⁻¹' F : Set (affineSpan ℝ F)) := interior_subset hm
  have hb : (1 + ε)⁻¹ * ε + (1 + ε)⁻¹ = 1 := by
    field_simp
    ring
  refine hF.left_mem_of_mem_openSegment hqP (hF.subset hp) hmF
    ⟨(1 + ε)⁻¹ * ε, (1 + ε)⁻¹, by positivity, by positivity, hb, ?_⟩
  calc ((1 + ε)⁻¹ * ε) • q + (1 + ε)⁻¹ • (ε • ((m : E) - q) + m)
      = ((1 + ε)⁻¹ * ε + (1 + ε)⁻¹) • (m : E) := by module
    _ = m := by rw [hb, one_smul]

/-- Dimension separates faces: a nonempty convex extreme subset that lies in a part of the
set of no larger dimension is that part. -/
theorem eq_of_isExtreme_of_finrank_le (hF : IsExtreme ℝ P F) (hc : Convex ℝ F)
    (hne : F.Nonempty) (hFG : F ⊆ G) (hGP : G ⊆ P)
    (hdim : Module.finrank ℝ (vectorSpan ℝ G) ≤ Module.finrank ℝ (vectorSpan ℝ F)) :
    F = G := by
  have hdir : vectorSpan ℝ F = vectorSpan ℝ G :=
    Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ hFG) hdim
  have hspan : affineSpan ℝ F = affineSpan ℝ G :=
    AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
      (by rw [direction_affineSpan, direction_affineSpan, hdir])
      ((affineSpan_nonempty ℝ).mpr hne) (affineSpan_mono ℝ hFG)
  exact hFG.antisymm fun x hx =>
    inter_affineSpan_subset hF hc ⟨hGP hx, hspan ▸ subset_affineSpan ℝ G hx⟩

end Faces

section Systems
variable {d : ℕ} {ι : Type} {a : ι → Space d →ₗ[ℝ] ℝ} {b : ι → ℝ}

private theorem cut_eq_iInter : cut a b = ⋂ i, {x | a i x ≤ b i} := by
  ext x; simp [cut]

/-- A halfspace intersection is closed, for any number of rows. -/
theorem cut_isClosed : IsClosed (cut a b) := by
  rw [cut_eq_iInter]
  exact isClosed_iInter fun i =>
    isClosed_le (a i).continuous_of_finiteDimensional continuous_const

/-- A halfspace intersection is convex, for any number of rows. -/
theorem convex_cut : Convex ℝ (cut a b) := by
  rw [cut_eq_iInter]
  exact convex_iInter fun i => convex_halfSpace_le (a i).isLinear (b i)

/-- A bounded halfspace intersection is compact, for any number of rows. -/
theorem cut_isCompact (hb : Bornology.IsBounded (cut a b)) : IsCompact (cut a b) :=
  Metric.isCompact_of_isClosed_isBounded cut_isClosed hb

/-- Relabelling the rows does not change the body. -/
theorem cut_comp_equiv {κ : Type} (e : κ ≃ ι) :
    cut (fun j => a (e j)) (fun j => b (e j)) = cut a b :=
  Set.ext fun _ => ⟨fun h i => by simpa using h (e.symm i), fun h j => h (e j)⟩

/-- A bounded halfspace intersection with exactly `N` extreme points is the convex hull of
a set of `N` points, namely of those extreme points. -/
theorem exists_finset_convexHull_eq_cut (hb : Bornology.IsBounded (cut a b)) {N : ℕ}
    (hN : ((cut a b).extremePoints ℝ).encard = N) :
    ∃ V : Finset (Space d), V.card = N ∧ (V : Set (Space d)) = (cut a b).extremePoints ℝ ∧
      convexHull ℝ (V : Set (Space d)) = cut a b := by
  have hf : ((cut a b).extremePoints ℝ).Finite := finite_of_encard_eq_coe hN
  refine ⟨hf.toFinset, ?_, hf.coe_toFinset, ?_⟩
  · have h := hf.encard_eq_coe_toFinset_card
    rw [hN] at h
    exact_mod_cast h.symm
  · rw [hf.coe_toFinset]
    exact convexHull_extremePoints_of_finite (cut_isCompact hb) convex_cut hf

/-- From a point of the body, a short step stays in the body when no row that is tight at
the point increases along it. -/
private theorem exists_step [Finite ι] {x v : Space d} (hx : x ∈ cut a b)
    (hv : ∀ i, a i x = b i → a i v ≤ 0) : ∃ ε : ℝ, 0 < ε ∧ x + ε • v ∈ cut a b := by
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, a i x + ε * a i v ≤ b i := by
    rw [eventually_all]
    intro i
    by_cases hi : a i x = b i
    · filter_upwards [eventually_mem_nhdsWithin] with ε hε
      have hε : (0 : ℝ) < ε := hε
      linarith [mul_nonpos_of_nonneg_of_nonpos hε.le (hv i hi)]
    · have hc : ContinuousAt (fun ε : ℝ => a i x + ε * a i v) 0 := by fun_prop
      have hlt : ∀ᶠ ε : ℝ in 𝓝 0, a i x + ε * a i v < b i :=
        hc.eventually_lt continuousAt_const (by simpa using lt_of_le_of_ne (hx i) hi)
      exact (hlt.filter_mono nhdsWithin_le_nhds).mono fun ε h => h.le
  obtain ⟨ε, hε, hpos⟩ := (hev.and eventually_mem_nhdsWithin).exists
  exact ⟨ε, hpos, fun i => by simpa using hε i⟩

/-- Let row `i` be the only tight row at some point `z` of the body. Then the part of the
body on which row `i` is tight spans the whole hyperplane of that row: any point `y` of the
hyperplane is on the line through `z` and a short step from `z` towards `y`, and that step
stays in the body. -/
theorem affineSpan_tight_of_tight_only [Finite ι] {i : ι} {z : Space d} (hz : a i z = b i)
    (hlt : ∀ j, j ≠ i → a j z < b j) :
    affineSpan ℝ {x | x ∈ cut a b ∧ a i x = b i} =
      AffineSubspace.mk' z (LinearMap.ker (a i)) := by
  have hzc : z ∈ cut a b := fun j => by
    by_cases hj : j = i
    · rw [hj]; exact hz.le
    · exact (hlt j hj).le
  refine le_antisymm (affineSpan_le_of_subset_coe fun y hy => ?_) fun y hy => ?_
  · show y - z ∈ LinearMap.ker (a i)
    rw [LinearMap.mem_ker, map_sub, hy.2, hz, sub_self]
  · have hyz : a i (y - z) = 0 := by
      have h : y - z ∈ LinearMap.ker (a i) := hy
      rwa [LinearMap.mem_ker] at h
    obtain ⟨ε, hpos, hw⟩ := exists_step hzc (v := y - z) fun j hj => by
      by_cases hji : j = i
      · rw [hji, hyz]
      · exact absurd hj (hlt j hji).ne
    have hwi : a i (z + ε • (y - z)) = b i := by
      rw [map_add, map_smul, hyz, smul_zero, add_zero, hz]
    have key := (affineSpan ℝ {x | x ∈ cut a b ∧ a i x = b i}).smul_vsub_vadd_mem ε⁻¹
      (subset_affineSpan ℝ _ ⟨hw, hwi⟩) (subset_affineSpan ℝ _ ⟨hzc, hz⟩)
      (subset_affineSpan ℝ _ ⟨hzc, hz⟩)
    have e : ε⁻¹ • (z + ε • (y - z) - z) + z = y := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul, sub_add_cancel]
    exact e ▸ key

/-- The same span as a set: the hyperplane on which the row is tight. -/
theorem coe_affineSpan_tight_of_tight_only [Finite ι] {i : ι} {z : Space d}
    (hz : a i z = b i) (hlt : ∀ j, j ≠ i → a j z < b j) :
    (affineSpan ℝ {x | x ∈ cut a b ∧ a i x = b i} : Set (Space d)) = {y | a i y = b i} := by
  rw [affineSpan_tight_of_tight_only hz hlt]
  ext y
  show y - z ∈ LinearMap.ker (a i) ↔ a i y = b i
  rw [LinearMap.mem_ker, map_sub, hz, sub_eq_zero]

/-- The directions of such a face are the kernel of its row. -/
theorem vectorSpan_tight_of_tight_only [Finite ι] {i : ι} {z : Space d} (hz : a i z = b i)
    (hlt : ∀ j, j ≠ i → a j z < b j) :
    vectorSpan ℝ {x | x ∈ cut a b ∧ a i x = b i} = LinearMap.ker (a i) := by
  rw [← direction_affineSpan, affineSpan_tight_of_tight_only hz hlt,
    AffineSubspace.direction_mk']

/-- Such a face has codimension one, unless its row is the zero functional. -/
theorem finrank_tight_of_tight_only [Finite ι] {i : ι} {z : Space d} (hz : a i z = b i)
    (hlt : ∀ j, j ≠ i → a j z < b j) (ha : a i ≠ 0) :
    Module.finrank ℝ (vectorSpan ℝ {x | x ∈ cut a b ∧ a i x = b i}) + 1 = d := by
  rw [vectorSpan_tight_of_tight_only hz hlt, Module.Dual.finrank_ker_add_one_of_ne_zero ha,
    Module.finrank_fin_fun]

/-- A primitive body is full-dimensional: it spans the whole space. -/
theorem Primitive.affineSpan_cut [Fintype ι] (h : Primitive a b) :
    affineSpan ℝ (cut a b) = ⊤ :=
  convex_cut.interior_nonempty_iff_affineSpan_eq_top.mp ⟨0, h.1⟩

/-- Its dimension is the dimension of the space. -/
theorem Primitive.finrank_cut [Fintype ι] (h : Primitive a b) :
    Module.finrank ℝ (vectorSpan ℝ (cut a b)) = d := by
  rw [← direction_affineSpan, h.affineSpan_cut, AffineSubspace.direction_top, finrank_top,
    Module.finrank_fin_fun]

/-- The polytope behind a primitive system with `N` extreme points. -/
theorem Primitive.exists_finset_convexHull [Fintype ι] (h : Primitive a b) {N : ℕ}
    (hN : ((cut a b).extremePoints ℝ).encard = N) :
    ∃ V : Finset (Space d), V.card = N ∧ (V : Set (Space d)) = (cut a b).extremePoints ℝ ∧
      convexHull ℝ (V : Set (Space d)) = cut a b :=
  exists_finset_convexHull_eq_cut h.2.1 hN

end Systems

section Twelve

/-- The twelve-dimensional body is compact. -/
theorem twelve_isCompact : IsCompact (poly (slope 10) (ceiling 10)) :=
  cut_isCompact twelveWitness.1.2.1

/-- The twelve-dimensional body has finitely many extreme points. -/
theorem twelve_finite_extremePoints :
    ((poly (slope 10) (ceiling 10)).extremePoints ℝ).Finite :=
  finite_of_encard_eq_coe (k := 4352) (by exact_mod_cast twelveWitness.2)

/-- The twelve-dimensional body is the convex hull of its extreme points. -/
theorem twelve_convexHull :
    convexHull ℝ ((poly (slope 10) (ceiling 10)).extremePoints ℝ) =
      poly (slope 10) (ceiling 10) :=
  convexHull_extremePoints_of_finite twelve_isCompact convex_cut twelve_finite_extremePoints

/-- The twelve-dimensional body is a polytope: the convex hull of a set of exactly 4352
points, which are its extreme points. -/
theorem twelve_polytope : ∃ V : Finset (X 10), V.card = 4352 ∧
    (V : Set (X 10)) = (poly (slope 10) (ceiling 10)).extremePoints ℝ ∧
    convexHull ℝ (V : Set (X 10)) = poly (slope 10) (ceiling 10) :=
  twelveWitness.1.exists_finset_convexHull (by exact_mod_cast twelveWitness.2)

/-- No smaller set generates it: every set with this convex hull contains all 4352 extreme
points. -/
theorem twelve_generators {S : Set (X 10)}
    (h : convexHull ℝ S = poly (slope 10) (ceiling 10)) :
    (poly (slope 10) (ceiling 10)).extremePoints ℝ ⊆ S ∧ 4352 ≤ S.encard := by
  have hsub : (poly (slope 10) (ceiling 10)).extremePoints ℝ ⊆ S := by
    rw [← h]
    exact extremePoints_convexHull_subset
  exact ⟨hsub, twelveWitness.2 ▸ encard_le_encard hsub⟩

/-- A generating set of 4352 points is the set of extreme points. -/
theorem twelve_minimal_generators {V : Finset (X 10)}
    (h : convexHull ℝ (V : Set (X 10)) = poly (slope 10) (ceiling 10)) (hc : V.card = 4352) :
    (V : Set (X 10)) = (poly (slope 10) (ceiling 10)).extremePoints ℝ := by
  refine (twelve_finite_extremePoints.eq_of_subset_of_encard_le (twelve_generators h).1 ?_).symm
  rw [encard_coe_eq_coe_finsetCard, hc, twelveWitness.2]
  exact_mod_cast le_rfl

/-- Exactly 4352 points of the twelve-dimensional body are extreme subsets on their own. The
statement names the body only as a set. -/
theorem twelve_vertices :
    {x : X 10 | IsExtreme ℝ (poly (slope 10) (ceiling 10)) {x}}.encard = 4352 := by
  rw [setOf_isExtreme_singleton]
  exact twelveWitness.2

/-- The count belongs to the set and not to its 22 rows: any family of halfspaces, over any
index type, with the same intersection has the same 4352 singleton faces. -/
theorem twelve_vertices_of_cut_eq {κ : Type} (a' : κ → X 10 →ₗ[ℝ] ℝ) (b' : κ → ℝ)
    (h : cut a' b' = poly (slope 10) (ceiling 10)) :
    {x : X 10 | IsExtreme ℝ (cut a' b') {x}}.encard = 4352 := by
  rw [h]
  exact twelve_vertices

/-- In particular the 22 rows may be relabelled by any bijection. -/
theorem twelve_vertices_relabel {κ : Type} (e : κ ≃ Row 10) :
    {x : X 10 | IsExtreme ℝ (cut (fun j => normal (slope 10) (e j))
      (fun j => offset (slope 10) (ceiling 10) (e j))) {x}}.encard = 4352 :=
  twelve_vertices_of_cut_eq _ _ (cut_comp_equiv e)

/-- The twelve-dimensional body has exactly 4352 nonempty extreme subsets of dimension zero. -/
theorem twelve_zero_dim_extreme_subsets :
    {F : Set (X 10) | IsExtreme ℝ (poly (slope 10) (ceiling 10)) F ∧ F.Nonempty ∧
      Module.finrank ℝ (vectorSpan ℝ F) = 0}.encard = 4352 := by
  rw [setOf_isExtreme_finrank_eq_zero, singleton_injective.encard_image]
  exact twelveWitness.2

/-- The twelve-dimensional body is full-dimensional. -/
theorem twelve_affineSpan : affineSpan ℝ (poly (slope 10) (ceiling 10)) = ⊤ :=
  twelveWitness.1.affineSpan_cut

/-- Its dimension is twelve. -/
theorem twelve_finrank :
    Module.finrank ℝ (vectorSpan ℝ (poly (slope 10) (ceiling 10))) = 12 :=
  twelveWitness.1.finrank_cut

/-- Its 4352 vertices alone span the whole space. -/
theorem twelve_affineSpan_vertices :
    affineSpan ℝ ((poly (slope 10) (ceiling 10)).extremePoints ℝ) = ⊤ := by
  rw [← affineSpan_convexHull, twelve_convexHull]
  exact twelve_affineSpan

end Twelve

#print axioms convexHull_extremePoints_of_finite
#print axioms setOf_isExtreme_finrank_eq_zero
#print axioms inter_affineSpan_subset
#print axioms eq_of_isExtreme_of_finrank_le
#print axioms cut_comp_equiv
#print axioms exists_finset_convexHull_eq_cut
#print axioms affineSpan_tight_of_tight_only
#print axioms coe_affineSpan_tight_of_tight_only
#print axioms finrank_tight_of_tight_only
#print axioms Primitive.affineSpan_cut
#print axioms Primitive.finrank_cut
#print axioms Primitive.exists_finset_convexHull
#print axioms twelve_convexHull
#print axioms twelve_polytope
#print axioms twelve_generators
#print axioms twelve_minimal_generators
#print axioms twelve_vertices
#print axioms twelve_vertices_of_cut_eq
#print axioms twelve_vertices_relabel
#print axioms twelve_zero_dim_extreme_subsets
#print axioms twelve_affineSpan
#print axioms twelve_finrank
#print axioms twelve_affineSpan_vertices

end IvanovVertices.Staircase
