import IvanovVertices.StaircaseGeometry

/-! Facets, supporting halfspaces and spills, defined from a set alone.

`IsFacet P F` mentions only `P`: a facet is a proper face (nonempty, convex, extreme, other
than `P`) that lies in no other proper face. `spill P T` intersects the closed halfspaces
that contain `P` and have a facet outside `T` in their boundary. In these terms
`IsPrimitivePolytope` states the definition of Ivanov, arXiv:2607.08944v1, §1.1 and §1.3,
with the origin in the interior as in his Remark 3. He names the hyperplane of a facet by its
affine hull; here it is the boundary of the supporting halfspace, which is unique.

For a strictly feasible system in which no row follows from the others, the facets of the
intersection are exactly the row faces, one for each row. A row face has one supporting
halfspace, that of its row, so removing facets removes rows. Hence `Primitive` says that the
list of rows is irredundant and its intersection is a primitive polytope.

Ivanov's faces are intersections with supporting hyperplanes: `IsHyperplaneFace`. Row faces
are such faces, and the extreme points of a finite intersection of halfspaces are exactly its
exposed points. Affine spans, dimensions and convex hulls are not treated here. -/
namespace IvanovVertices.Staircase
open Set Filter Topology

section Intrinsic
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A proper face of `P`: a nonempty convex extreme subset other than `P` itself. -/
structure IsProperFace (P F : Set E) : Prop where
  nonempty : F.Nonempty
  ne_self : F ≠ P
  convex : Convex ℝ F
  isExtreme : IsExtreme ℝ P F

/-- A facet of `P`: a proper face contained in no other proper face. No halfspace, normal
vector, dimension or index type enters this definition. -/
def IsFacet (P F : Set E) : Prop :=
  IsProperFace P F ∧ ∀ G, IsProperFace P G → F ⊆ G → G = F

/-- The same notion in Mathlib's order vocabulary. -/
theorem isFacet_iff_maximal {P F : Set E} : IsFacet P F ↔ Maximal (IsProperFace P) F :=
  ⟨fun h => ⟨h.1, fun G hG hFG => (h.2 G hG hFG).le⟩,
    fun h => ⟨h.1, fun _ hG hFG => (h.2 hG hFG).antisymm hFG⟩⟩

/-- `H` is a closed halfspace `{x | f x ≤ c}` that contains `P` and whose bounding hyperplane
`{x | f x = c}` contains `F`. The functional and the constant are arbitrary. -/
def IsSupportingHalfspace (P F H : Set E) : Prop :=
  ∃ (f : E →ₗ[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧ H = {x | f x ≤ c} ∧ P ⊆ H ∧ ∀ x ∈ F, f x = c

/-- The spill of `P` through a family `T` of its facets: the intersection of the supporting
halfspaces of `P` along all its facets outside `T`. -/
def spill (P : Set E) (T : Set (Set E)) : Set E :=
  {x | ∀ G, IsFacet P G → G ∉ T → ∀ H, IsSupportingHalfspace P G H → x ∈ H}

theorem subset_spill (P : Set E) (T : Set (Set E)) : P ⊆ spill P T := by
  rintro x hx G - - H ⟨f, c, -, rfl, hPH, -⟩
  exact hPH hx

/-- Removing more facets gives a larger spill. -/
theorem spill_mono {P : Set E} {T T' : Set (Set E)} (h : T ⊆ T') : spill P T ⊆ spill P T' :=
  fun _ hx G hG hGT H hH => hx G hG (fun hGT' => hGT (h hGT')) H hH

/-- A face in the sense of Ivanov, §1.1: the nonempty intersection of `P` with the bounding
hyperplane `{x | f x = c}` of a closed halfspace that contains `P`. -/
def IsHyperplaneFace (P F : Set E) : Prop :=
  F.Nonempty ∧ ∃ (f : E →ₗ[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧ (∀ x ∈ P, f x ≤ c) ∧
    F = {x | x ∈ P ∧ f x = c}

end Intrinsic

section Polytope
variable {d : ℕ}

/-- A primitive polytope in the sense of Ivanov, as a property of the set: an intersection
of finitely many closed halfspaces that has the origin in its interior, is bounded, and all
of whose spills are unbounded. The spills are taken through the facets of the set; the
halfspaces in `polyhedral` may be redundant and are not used for them. -/
structure IsPrimitivePolytope (P : Set (Space d)) : Prop where
  polyhedral : ∃ (ι : Type) (_ : Finite ι) (a : ι → Space d →ₗ[ℝ] ℝ) (b : ι → ℝ), P = cut a b
  zero_mem_interior : (0 : Space d) ∈ interior P
  isBounded : Bornology.IsBounded P
  spill_unbounded : ∀ T : Set (Set (Space d)), (∃ F ∈ T, IsFacet P F) →
    ¬ Bornology.IsBounded (spill P T)

/-- Every spill is unbounded as soon as the spill through each single facet is. -/
theorem forall_spill_unbounded_iff {P : Set (Space d)} :
    (∀ T : Set (Set (Space d)), (∃ F ∈ T, IsFacet P F) → ¬ Bornology.IsBounded (spill P T)) ↔
      ∀ F, IsFacet P F → ¬ Bornology.IsBounded (spill P {F}) :=
  ⟨fun h F hF => h {F} ⟨F, rfl, hF⟩, fun h _ ⟨F, hFT, hF⟩ hb =>
    h F hF (hb.subset (spill_mono (singleton_subset_iff.mpr hFT)))⟩

end Polytope

section Rows
variable {d : ℕ} {ι : Type} {a : ι → Space d →ₗ[ℝ] ℝ} {b : ι → ℝ}

/-- The part of the intersection on which row `i` holds with equality. -/
def rowFace (a : ι → Space d →ₗ[ℝ] ℝ) (b : ι → ℝ) (i : ι) : Set (Space d) :=
  {x | x ∈ cut a b ∧ a i x = b i}

/-- Some point satisfies every row strictly. -/
def StrictlyFeasible (a : ι → Space d →ₗ[ℝ] ℝ) (b : ι → ℝ) : Prop :=
  ∃ x : Space d, ∀ i, a i x < b i

/-- No row follows from the others: each row fails somewhere on the intersection of the rest. -/
def Irredundant (a : ι → Space d →ₗ[ℝ] ℝ) (b : ι → ℝ) : Prop :=
  ∀ i, ∃ y : Space d, (∀ j, j ≠ i → a j y ≤ b j) ∧ b i < a i y

private theorem combo_le (f : Space d →ₗ[ℝ] ℝ) {c u v : ℝ} {x y : Space d} (hu : 0 ≤ u)
    (hv : 0 ≤ v) (huv : u + v = 1) (hx : f x ≤ c) (hy : f y ≤ c) : f (u • x + v • y) ≤ c := by
  calc f (u • x + v • y) = u * f x + v * f y := by simp
    _ ≤ u * c + v * c :=
      add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
    _ = c := by rw [← add_mul, huv, one_mul]

private theorem combo_lt (f : Space d →ₗ[ℝ] ℝ) {c u v : ℝ} {x y : Space d} (hu : 0 < u)
    (hv : 0 ≤ v) (huv : u + v = 1) (hx : f x < c) (hy : f y ≤ c) : f (u • x + v • y) < c := by
  calc f (u • x + v • y) = u * f x + v * f y := by simp
    _ < u * c + v * c :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
    _ = c := by rw [← add_mul, huv, one_mul]

private theorem cut_convex : Convex ℝ (cut a b) :=
  fun _ hx _ hy _ _ hu hv huv i => combo_le (a i) hu hv huv (hx i) (hy i)

theorem rowFace_convex (i : ι) : Convex ℝ (rowFace a b i) := by
  intro x hx y hy u v hu hv huv
  refine ⟨cut_convex hx.1 hy.1 hu hv huv, ?_⟩
  calc a i (u • x + v • y) = u * a i x + v * a i y := by simp
    _ = b i := by rw [hx.2, hy.2, ← add_mul, huv, one_mul]

/-- An inequality that is tight inside a segment of the body is tight at its ends. -/
theorem rowFace_isExtreme (i : ι) : IsExtreme ℝ (cut a b) (rowFace a b i) := by
  refine ⟨fun x hx => hx.1, fun x hx y hy z hz hzxy => ⟨hx, ?_⟩⟩
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hzxy
  by_contra hne
  exact (combo_lt (a i) hu hv.le huv (lt_of_le_of_ne (hx i) hne) (hy i)).ne hz.2

/-- From a point of the body one can take a short step in any direction that increases no
row that is tight there. -/
private theorem exists_step_mem [Finite ι] {z : Space d} (hz : z ∈ cut a b) (v : Space d)
    (hv : ∀ j, a j z = b j → a j v ≤ 0) : ∃ ε : ℝ, 0 < ε ∧ z + ε • v ∈ cut a b := by
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ j, a j z + ε * a j v ≤ b j := by
    rw [eventually_all]
    intro j
    rcases (hz j).eq_or_lt with h | h
    · refine eventually_nhdsWithin_of_forall fun ε hε => ?_
      have hε : 0 < ε := hε
      linarith [mul_nonpos_of_nonneg_of_nonpos hε.le (hv j h)]
    · have hc : ContinuousAt (fun ε : ℝ => a j z + ε * a j v) 0 := by fun_prop
      exact ((hc.eventually_lt continuousAt_const (by simpa using h)).filter_mono
        nhdsWithin_le_nhds).mono fun _ h => h.le
  obtain ⟨ε, hε, hpos⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨ε, hpos, fun j => by simpa using hε j⟩

/-- A point lies strictly between any other point and a step beyond itself away from it. -/
private theorem mem_openSegment_step {q m : Space d} {ε : ℝ} (hε : 0 < ε) :
    m ∈ openSegment ℝ q (m + ε • (m - q)) := by
  refine ⟨ε / (1 + ε), 1 / (1 + ε), by positivity, by positivity, by field_simp; ring, ?_⟩
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

/-- An extreme subset containing a point at which every row is strict is the whole body:
from such a point one can move a little further away from any other point of the body. -/
theorem eq_cut_of_strict_mem [Finite ι] {F : Set (Space d)} (hF : IsExtreme ℝ (cut a b) F)
    {m : Space d} (hm : m ∈ F) (hs : ∀ i, a i m < b i) : F = cut a b := by
  refine hF.subset.antisymm fun q hq => ?_
  obtain ⟨ε, hpos, hp⟩ := exists_step_mem (hF.subset hm) (m - q)
    fun j hj => absurd hj (hs j).ne
  exact hF.left_mem_of_mem_openSegment hq hp hm (mem_openSegment_step hpos)

/-- Midpoints collect strict rows: a convex part of the body on which each row is strict
somewhere contains a point at which all rows are strict. -/
theorem exists_strict_mem [Finite ι] {F : Set (Space d)} (hne : F.Nonempty) (hc : Convex ℝ F)
    (hsub : F ⊆ cut a b) (h : ∀ i, ∃ x ∈ F, a i x < b i) : ∃ m ∈ F, ∀ i, a i m < b i := by
  classical
  cases nonempty_fintype ι
  suffices H : ∀ S : Finset ι, ∃ m ∈ F, ∀ i ∈ S, a i m < b i by
    obtain ⟨m, hm, hlt⟩ := H Finset.univ
    exact ⟨m, hm, fun i => hlt i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => obtain ⟨m, hm⟩ := hne; exact ⟨m, hm, by simp⟩
  | insert i S _ ih =>
    obtain ⟨m, hm, hlt⟩ := ih
    obtain ⟨x, hx, hxi⟩ := h i
    have half : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    refine ⟨(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • m,
      hc hx hm (by norm_num) (by norm_num) half, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hjS
    · exact combo_lt (a j) (by norm_num) (by norm_num) half hxi (hsub hm j)
    · rw [add_comm]
      exact combo_lt (a j) (by norm_num) (by norm_num) half (hlt j hjS) (hsub hx j)

/-- Every proper face lies in a row face. Nothing is assumed about the rows. -/
theorem IsProperFace.subset_rowFace [Finite ι] {F : Set (Space d)}
    (hF : IsProperFace (cut a b) F) : ∃ i, F ⊆ rowFace a b i := by
  by_contra! hcon
  have h : ∀ i, ∃ x ∈ F, a i x < b i := fun i => by
    obtain ⟨x, hx, hxn⟩ := not_subset.mp (hcon i)
    have hxc := hF.isExtreme.subset hx
    exact ⟨x, hx, lt_of_le_of_ne (hxc i) fun he => hxn ⟨hxc, he⟩⟩
  obtain ⟨m, hm, hs⟩ := exists_strict_mem hF.nonempty hF.convex hF.isExtreme.subset h
  exact hF.ne_self (eq_cut_of_strict_mem hF.isExtreme hm hs)

/-- Each row has a point of the body at which it is the only tight row. -/
theorem exists_tight_only (hs : StrictlyFeasible a b) (hi : Irredundant a b) (i : ι) :
    ∃ z ∈ cut a b, a i z = b i ∧ ∀ j, j ≠ i → a j z < b j := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy, hyi⟩ := hi i
  have hgap : 0 < a i y - a i x := by linarith [hx i]
  let t := (b i - a i x) / (a i y - a i x)
  have ht0 : 0 < t := div_pos (by linarith [hx i]) hgap
  have ht1 : t < 1 := (div_lt_one hgap).mpr (by linarith)
  have tight : a i ((1 - t) • x + t • y) = b i := by
    have h : a i ((1 - t) • x + t • y) = a i x + t * (a i y - a i x) := by simp; ring
    rw [h, div_mul_cancel₀ _ hgap.ne']; ring
  have slack (j : ι) (hj : j ≠ i) : a j ((1 - t) • x + t • y) < b j :=
    combo_lt (a j) (by linarith) ht0.le (by ring) (hx j) (hy j hj)
  refine ⟨_, fun j => ?_, tight, slack⟩
  by_cases hj : j = i
  · rw [hj]; exact tight.le
  · exact (slack j hj).le

theorem rowFace_isProperFace (hs : StrictlyFeasible a b) (hi : Irredundant a b) (i : ι) :
    IsProperFace (cut a b) (rowFace a b i) := by
  obtain ⟨z, hz, hzi, -⟩ := exists_tight_only hs hi i
  obtain ⟨x, hx⟩ := hs
  refine ⟨⟨z, hz, hzi⟩, fun h => ?_, rowFace_convex i, rowFace_isExtreme i⟩
  have hxc : x ∈ cut a b := fun j => (hx j).le
  rw [← h] at hxc
  exact (hx i).ne hxc.2

theorem rowFace_isFacet [Finite ι] (hs : StrictlyFeasible a b) (hi : Irredundant a b) (i : ι) :
    IsFacet (cut a b) (rowFace a b i) := by
  refine ⟨rowFace_isProperFace hs hi i, fun G hG hsub => ?_⟩
  obtain ⟨j, hj⟩ := hG.subset_rowFace
  obtain ⟨z, hz, hzi, hlt⟩ := exists_tight_only hs hi i
  have hji : j = i := by
    by_contra hne
    exact (hlt j hne).ne (hj (hsub ⟨hz, hzi⟩)).2
  exact (hji ▸ hj).antisymm hsub

/-- The facet dictionary: the facets of the body are exactly its row faces. -/
theorem isFacet_iff_rowFace [Finite ι] (hs : StrictlyFeasible a b) (hi : Irredundant a b)
    {F : Set (Space d)} : IsFacet (cut a b) F ↔ ∃ i, F = rowFace a b i := by
  constructor
  · intro hF
    obtain ⟨i, hsub⟩ := hF.1.subset_rowFace
    exact ⟨i, (hF.2 _ (rowFace_isProperFace hs hi i) hsub).symm⟩
  · rintro ⟨i, rfl⟩
    exact rowFace_isFacet hs hi i

/-- Different rows have different faces. -/
theorem rowFace_injective (hs : StrictlyFeasible a b) (hi : Irredundant a b) :
    Function.Injective (rowFace a b) := by
  intro i j hij
  obtain ⟨z, hz, hzi, hlt⟩ := exists_tight_only hs hi i
  by_contra hne
  have hzj : z ∈ rowFace a b j := hij ▸ ⟨hz, hzi⟩
  exact (hlt j (Ne.symm hne)).ne hzj.2

/-- Rows and facets in bijection. -/
noncomputable def facetEquiv [Finite ι] (hs : StrictlyFeasible a b) (hi : Irredundant a b) :
    ι ≃ {F : Set (Space d) // IsFacet (cut a b) F} :=
  Equiv.ofBijective (fun i => ⟨rowFace a b i, rowFace_isFacet hs hi i⟩)
    ⟨fun _ _ h => rowFace_injective hs hi (congrArg Subtype.val h),
      fun ⟨_, hF⟩ => by
        obtain ⟨i, rfl⟩ := (isFacet_iff_rowFace hs hi).mp hF
        exact ⟨i, rfl⟩⟩

@[simp] theorem facetEquiv_apply [Finite ι] (hs : StrictlyFeasible a b) (hi : Irredundant a b)
    (i : ι) : (facetEquiv hs hi i : Set (Space d)) = rowFace a b i := rfl

/-- The number of facets is the number of rows. -/
theorem encard_facets [Fintype ι] (hs : StrictlyFeasible a b) (hi : Irredundant a b) :
    {F : Set (Space d) | IsFacet (cut a b) F}.encard = Fintype.card ι := by
  have h : {F : Set (Space d) | IsFacet (cut a b) F} = range (rowFace a b) := by
    ext F
    exact (isFacet_iff_rowFace hs hi).trans
      ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  rw [h, ← image_univ, (rowFace_injective hs hi).injOn.encard_image, encard_univ,
    ENat.card_eq_coe_fintype_card]

/-- Along a row face the body has one supporting halfspace, that of the row. Near a point
at which only this row is tight the body is cut out by this row alone, which forces the
functional of any such halfspace to be a positive multiple of the row. -/
theorem isSupportingHalfspace_rowFace_iff [Finite ι] (hs : StrictlyFeasible a b)
    (hi : Irredundant a b) (i : ι) {H : Set (Space d)} :
    IsSupportingHalfspace (cut a b) (rowFace a b i) H ↔ H = {x | a i x ≤ b i} := by
  obtain ⟨z, hz, hzi, hlt⟩ := exists_tight_only hs hi i
  obtain ⟨x, hx⟩ := hs
  obtain ⟨w, hw⟩ : ∃ w : Space d, a i w < 0 := ⟨x - z, by rw [map_sub]; linarith [hx i]⟩
  constructor
  · rintro ⟨f, c, hf, rfl, hPH, hF⟩
    have hfz : f z = c := hF z ⟨hz, hzi⟩
    have step (v : Space d) (hv : a i v ≤ 0) : f v ≤ 0 := by
      obtain ⟨ε, hε, hmem⟩ := exists_step_mem hz v fun j hj => by
        by_cases hji : j = i
        · exact hji ▸ hv
        · exact absurd hj (hlt j hji).ne
      have h : f z + ε * f v ≤ c := by simpa using hPH hmem
      by_contra hpos
      rw [not_le] at hpos
      linarith [mul_pos hε hpos]
    have ker (v : Space d) (hv : a i v = 0) : f v = 0 :=
      le_antisymm (step v hv.le) (by simpa using step (-v) (by simp [hv]))
    have key (v : Space d) : f v = f w / a i w * a i v := by
      have h0 : a i (v - (a i v / a i w) • w) = 0 := by
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw.ne, sub_self]
      have h1 := ker _ h0
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h1
      rw [h1]; ring
    have hlam : 0 < f w / a i w := by
      rcases (div_nonneg_of_nonpos (step w hw.le) hw.le).eq_or_lt with h | h
      · exact absurd (LinearMap.ext fun v => by rw [key v, ← h, zero_mul]; rfl) hf
      · exact h
    ext y
    change f y ≤ c ↔ a i y ≤ b i
    rw [← hfz, key y, key z, hzi]
    exact ⟨fun h => le_of_mul_le_mul_left h hlam, fun h => mul_le_mul_of_nonneg_left h hlam.le⟩
  · rintro rfl
    exact ⟨a i, b i, fun h0 => by simp [h0] at hw, rfl, fun y hy => hy i, fun y hy => hy.2⟩

/-- Every facet has exactly one supporting halfspace. -/
theorem existsUnique_supportingHalfspace [Finite ι] (hs : StrictlyFeasible a b)
    (hi : Irredundant a b) {F : Set (Space d)} (hF : IsFacet (cut a b) F) :
    ∃! H, IsSupportingHalfspace (cut a b) F H := by
  obtain ⟨i, rfl⟩ := (isFacet_iff_rowFace hs hi).mp hF
  exact ⟨_, (isSupportingHalfspace_rowFace_iff hs hi i).mpr rfl,
    fun H hH => (isSupportingHalfspace_rowFace_iff hs hi i).mp hH⟩

/-- Removing facets is removing rows: a spill keeps the rows whose faces were not removed. -/
theorem spill_cut [Finite ι] (hs : StrictlyFeasible a b) (hi : Irredundant a b)
    (T : Set (Set (Space d))) :
    spill (cut a b) T = {x | ∀ j, rowFace a b j ∉ T → a j x ≤ b j} := by
  ext x
  constructor
  · intro hx j hj
    exact hx _ (rowFace_isFacet hs hi j) hj _
      ((isSupportingHalfspace_rowFace_iff hs hi j).mpr rfl)
  · intro hx G hG hGT H hH
    obtain ⟨j, rfl⟩ := (isFacet_iff_rowFace hs hi).mp hG
    rw [(isSupportingHalfspace_rowFace_iff hs hi j).mp hH]
    exact hx j hGT

/-- The body is the intersection of the supporting halfspaces along its facets. -/
theorem spill_empty [Finite ι] (hs : StrictlyFeasible a b) (hi : Irredundant a b) :
    spill (cut a b) ∅ = cut a b := by
  rw [spill_cut hs hi]
  ext x
  exact ⟨fun h j => h j (notMem_empty _), fun h j _ => h j⟩

/-- The spill through one row face is the intersection of the other rows. -/
theorem spill_rowFace [Finite ι] (hs : StrictlyFeasible a b) (hi : Irredundant a b) (i : ι) :
    spill (cut a b) {rowFace a b i} = {x | ∀ j, j ≠ i → a j x ≤ b j} := by
  rw [spill_cut hs hi]
  ext x
  change (∀ j, rowFace a b j ∉ ({rowFace a b i} : Set (Set (Space d))) → a j x ≤ b j) ↔
    ∀ j, j ≠ i → a j x ≤ b j
  refine forall_congr' fun j => imp_congr_left ?_
  rw [mem_singleton_iff, (rowFace_injective hs hi).eq_iff]

/-- The spill through the faces of a set of rows is the intersection of the other rows. -/
theorem spill_image_rowFace [Finite ι] (hs : StrictlyFeasible a b) (hi : Irredundant a b)
    (S : Set ι) : spill (cut a b) (rowFace a b '' S) = {x | ∀ j, j ∉ S → a j x ≤ b j} := by
  rw [spill_cut hs hi]
  ext x
  change (∀ j, rowFace a b j ∉ rowFace a b '' S → a j x ≤ b j) ↔ ∀ j, j ∉ S → a j x ≤ b j
  refine forall_congr' fun j => imp_congr_left ?_
  rw [(rowFace_injective hs hi).mem_set_image]

/-- A row face is a face in the sense of Ivanov: the body meets the hyperplane of its row. -/
theorem rowFace_isHyperplaneFace (hs : StrictlyFeasible a b) (hi : Irredundant a b) (i : ι) :
    IsHyperplaneFace (cut a b) (rowFace a b i) := by
  obtain ⟨z, hz, hzi, -⟩ := exists_tight_only hs hi i
  obtain ⟨x, hx⟩ := hs
  refine ⟨⟨z, hz, hzi⟩, a i, b i, fun h0 => ?_, fun y hy => hy i, rfl⟩
  have h := hx i
  rw [← hzi] at h
  simp [h0] at h

/-- Every facet is a face in the sense of Ivanov. -/
theorem isHyperplaneFace_of_isFacet [Finite ι] (hs : StrictlyFeasible a b)
    (hi : Irredundant a b) {F : Set (Space d)} (hF : IsFacet (cut a b) F) :
    IsHyperplaneFace (cut a b) F := by
  obtain ⟨i, rfl⟩ := (isFacet_iff_rowFace hs hi).mp hF
  exact rowFace_isHyperplaneFace hs hi i

/-- An extreme point of the body is singled out by one linear functional, the sum of the rows
that are tight there. A point of the body at which the sum is as large keeps those rows
tight, so a short step from the extreme point away from it stays in the body. -/
theorem exists_exposing_functional [Finite ι] {x : Space d}
    (hx : x ∈ (cut a b).extremePoints ℝ) :
    ∃ f : Space d →ₗ[ℝ] ℝ, ∀ y ∈ cut a b, f y ≤ f x ∧ (f x ≤ f y → y = x) := by
  classical
  cases nonempty_fintype ι
  let I : Finset ι := Finset.univ.filter fun i => a i x = b i
  have hI (i : ι) : i ∈ I ↔ a i x = b i := by simp [I]
  refine ⟨∑ i ∈ I, a i, fun y hy => ?_⟩
  have hle : ∀ i ∈ I, a i y ≤ a i x := fun i hi => (hy i).trans_eq ((hI i).mp hi).symm
  simp only [LinearMap.sum_apply]
  refine ⟨Finset.sum_le_sum hle, fun hge => ?_⟩
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (le_antisymm (Finset.sum_le_sum hle) hge)
  obtain ⟨ε, hε, hmem⟩ := exists_step_mem hx.1 (x - y) fun j hj => by
    rw [map_sub, heq j ((hI j).mpr hj), sub_self]
  exact hx.2 hy hmem (mem_openSegment_step hε)

/-- For a finite intersection of halfspaces the exposed points are the extreme points. -/
theorem exposedPoints_cut [Finite ι] :
    (cut a b).exposedPoints ℝ = (cut a b).extremePoints ℝ := by
  refine Subset.antisymm exposedPoints_subset_extremePoints fun x hx => ?_
  obtain ⟨f, hf⟩ := exists_exposing_functional hx
  exact ⟨hx.1, f.toContinuousLinearMap, fun y hy => by simpa using hf y hy⟩

theorem isExposed_singleton_iff [Finite ι] {x : Space d} :
    IsExposed ℝ (cut a b) {x} ↔ x ∈ (cut a b).extremePoints ℝ := by
  rw [← mem_exposedPoints_iff_exposed_singleton, exposedPoints_cut]

/-- In a body with more than one point, a point is a face in the sense of Ivanov, the whole
intersection of the body with a supporting hyperplane, exactly when it is extreme. -/
theorem isHyperplaneFace_singleton_iff [Finite ι] (hn : (cut a b).Nontrivial) {x : Space d} :
    IsHyperplaneFace (cut a b) {x} ↔ x ∈ (cut a b).extremePoints ℝ := by
  constructor
  · rintro ⟨-, f, c, -, hle, hF⟩
    have hx : x ∈ cut a b ∧ f x = c := by
      have h : x ∈ ({x} : Set (Space d)) := rfl
      rwa [hF] at h
    refine exposedPoints_subset_extremePoints ⟨hx.1, f.toContinuousLinearMap, fun y hy => ?_⟩
    simp only [LinearMap.coe_toContinuousLinearMap']
    refine ⟨(hle y hy).trans_eq hx.2.symm, fun h => ?_⟩
    have hy' : y ∈ ({x} : Set (Space d)) := by
      rw [hF]
      exact ⟨hy, le_antisymm (hle y hy) (hx.2.symm.trans_le h)⟩
    exact hy'
  · intro hx
    obtain ⟨f, hf⟩ := exists_exposing_functional hx
    refine ⟨singleton_nonempty x, f, f x, fun h0 => ?_, fun y hy => (hf y hy).1, ?_⟩
    · obtain ⟨y, hy, hyx⟩ := hn.exists_ne x
      exact hyx ((hf y hy).2 (by simp [h0]))
    · ext y
      constructor
      · rintro rfl
        exact ⟨hx.1, rfl⟩
      · rintro ⟨hy, hfy⟩
        exact (hf y hy).2 hfy.ge

/-- The vertices in the sense of Ivanov are the extreme points. -/
theorem setOf_isHyperplaneFace_singleton [Finite ι] (hn : (cut a b).Nontrivial) :
    {x : Space d | IsHyperplaneFace (cut a b) {x}} = (cut a b).extremePoints ℝ :=
  Set.ext fun _ => isHyperplaneFace_singleton_iff hn

/-- An interior point of the body satisfies strictly every row that fails somewhere. -/
theorem lt_of_mem_interior {x₀ : Space d} (h0 : x₀ ∈ interior (cut a b)) {i : ι} {y : Space d}
    (hy : b i < a i y) : a i x₀ < b i := by
  have hc : ContinuousAt (fun ε : ℝ => x₀ + ε • (y - x₀)) 0 := by fun_prop
  have hev : ∀ᶠ ε : ℝ in 𝓝 0, x₀ + ε • (y - x₀) ∈ cut a b :=
    hc.eventually_mem (by simpa using mem_interior_iff_mem_nhds.mp h0)
  obtain ⟨ε, hε, hpos⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  have hpos : 0 < ε := hpos
  have h1 : a i x₀ + ε * (a i y - a i x₀) ≤ b i := by simpa using hε i
  have h2 : a i x₀ ≤ b i := interior_subset h0 i
  by_contra hcon
  rw [not_lt] at hcon
  linarith [mul_pos hpos (show 0 < a i y - a i x₀ by linarith)]

/-- An irredundant system with an interior point is strictly feasible. -/
theorem Irredundant.strictlyFeasible (hi : Irredundant a b) {x₀ : Space d}
    (h0 : x₀ ∈ interior (cut a b)) : StrictlyFeasible a b :=
  ⟨x₀, fun i => by
    obtain ⟨y, -, hy⟩ := hi i
    exact lt_of_mem_interior h0 hy⟩

/-- Rows can be discarded, without changing the intersection, until none follows from the
others. -/
theorem exists_irredundant_subsystem [Finite ι] (a : ι → Space d →ₗ[ℝ] ℝ) (b : ι → ℝ) :
    ∃ S : Set ι, cut (fun i : S => a i) (fun i : S => b i) = cut a b ∧
      Irredundant (fun i : S => a i) (fun i : S => b i) := by
  obtain ⟨S, hS, hmin⟩ := exists_minimal_of_wellFoundedLT
    (fun S : Set ι => {x : Space d | ∀ i ∈ S, a i x ≤ b i} = cut a b)
    ⟨univ, by ext x; exact ⟨fun h i => h i (mem_univ i), fun h i _ => h i⟩⟩
  have hS : {x : Space d | ∀ i ∈ S, a i x ≤ b i} = cut a b := hS
  have hcut : cut (fun i : S => a i) (fun i : S => b i) = cut a b := by
    rw [← hS]; ext x; exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.2⟩
  refine ⟨S, hcut, fun ⟨i, hiS⟩ => ?_⟩
  by_contra! hcon
  have hQ : {x : Space d | ∀ j ∈ S \ {i}, a j x ≤ b j} = cut a b := by
    refine Subset.antisymm (fun y hy => ?_) (fun y hy j _ => hy j)
    rw [← hS]
    intro j hj
    by_cases hji : j = i
    · rw [hji]
      exact hcon y fun ⟨l, hl⟩ hne =>
        hy l ⟨hl, fun h => hne (Subtype.ext (mem_singleton_iff.mp h))⟩
    · exact hy j ⟨hj, hji⟩
  exact (hmin hQ sdiff_subset hiS).2 rfl

end Rows

section Primitive
variable {d : ℕ} {ι : Type} [Fintype ι] {a : ι → Space d →ₗ[ℝ] ℝ} {b : ι → ℝ}

/-- A row whose deletion makes the body unbounded does not follow from the others. -/
theorem Primitive.irredundant (h : Primitive a b) : Irredundant a b := by
  intro i
  by_contra! hcon
  refine h.2.2 i (h.2.1.subset fun y hy j => ?_)
  by_cases hj : j = i
  · rw [hj]; exact hcon y hy
  · exact hy j hj

theorem Primitive.strictlyFeasible (h : Primitive a b) : StrictlyFeasible a b :=
  h.irredundant.strictlyFeasible h.1

/-- The origin of a primitive system satisfies every row strictly. -/
theorem Primitive.pos (h : Primitive a b) (i : ι) : 0 < b i := by
  obtain ⟨y, -, hy⟩ := h.irredundant i
  simpa using lt_of_mem_interior h.1 hy

/-- For a primitive system the facets are exactly the row faces. -/
theorem Primitive.isFacet_iff (h : Primitive a b) {F : Set (Space d)} :
    IsFacet (cut a b) F ↔ ∃ i, F = rowFace a b i :=
  isFacet_iff_rowFace h.strictlyFeasible h.irredundant

/-- The rows of a primitive system are in bijection with the facets of its body. -/
noncomputable def Primitive.facetEquiv (h : Primitive a b) :
    ι ≃ {F : Set (Space d) // IsFacet (cut a b) F} :=
  Staircase.facetEquiv h.strictlyFeasible h.irredundant

/-- A primitive system has as many facets as rows. -/
theorem Primitive.encard_facets (h : Primitive a b) :
    {F : Set (Space d) | IsFacet (cut a b) F}.encard = Fintype.card ι :=
  Staircase.encard_facets h.strictlyFeasible h.irredundant

/-- Deleting the facet of row `i`, by its supporting halfspace, is deleting row `i`. -/
theorem Primitive.spill_rowFace (h : Primitive a b) (i : ι) :
    spill (cut a b) {rowFace a b i} = {x | ∀ j, j ≠ i → a j x ≤ b j} :=
  Staircase.spill_rowFace h.strictlyFeasible h.irredundant i

/-- The body of a primitive system is a primitive polytope. -/
theorem Primitive.isPrimitivePolytope (h : Primitive a b) : IsPrimitivePolytope (cut a b) where
  polyhedral := ⟨ι, inferInstance, a, b, rfl⟩
  zero_mem_interior := h.1
  isBounded := h.2.1
  spill_unbounded := forall_spill_unbounded_iff.mpr fun F hF hb => by
    obtain ⟨i, rfl⟩ := h.isFacet_iff.mp hF
    rw [h.spill_rowFace i] at hb
    exact h.2.2 i hb

/-- `Primitive` is Ivanov's property of the intersection together with irredundancy of the
list of rows. A repeated row is the typical redundancy. -/
theorem primitive_iff : Primitive a b ↔ Irredundant a b ∧ IsPrimitivePolytope (cut a b) := by
  refine ⟨fun h => ⟨h.irredundant, h.isPrimitivePolytope⟩, fun ⟨hi, hP⟩ =>
    ⟨hP.zero_mem_interior, hP.isBounded, fun i hb => ?_⟩⟩
  have hs := hi.strictlyFeasible hP.zero_mem_interior
  refine hP.spill_unbounded {rowFace a b i} ⟨_, rfl, rowFace_isFacet hs hi i⟩ ?_
  rw [Staircase.spill_rowFace hs hi i]
  exact hb

end Primitive

section Dictionary
variable {d : ℕ}

/-- The primitive polytopes are the bodies of the primitive systems. -/
theorem isPrimitivePolytope_iff {P : Set (Space d)} : IsPrimitivePolytope P ↔
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → Space d →ₗ[ℝ] ℝ) (b : ι → ℝ),
      Primitive a b ∧ P = cut a b := by
  constructor
  · intro hP
    obtain ⟨ι, _, a, b, rfl⟩ := hP.polyhedral
    obtain ⟨S, hcut, hirr⟩ := exists_irredundant_subsystem a b
    have : Fintype S := Fintype.ofFinite S
    exact ⟨S, inferInstance, _, _, primitive_iff.mpr ⟨hirr, by rw [hcut]; exact hP⟩, hcut.symm⟩
  · rintro ⟨ι, _, a, b, h, rfl⟩
    exact h.isPrimitivePolytope

/-- A vertex bound for all primitive systems is the same statement as the bound for all
primitive polytopes. The right-hand side is the hypothesis refuted by `not_vertex_bound`. -/
theorem vertex_bound_iff :
    (∀ d : ℕ, 4 ≤ d → ∀ P : Set (Space d), IsPrimitivePolytope P →
      (P.extremePoints ℝ).encard ≤ (2 : ℕ∞)^d) ↔
    ∀ (d : ℕ), 4 ≤ d → ∀ (ι : Type) [Fintype ι] (a : ι → Space d →ₗ[ℝ] ℝ) (b : ι → ℝ),
      Primitive a b → ((cut a b).extremePoints ℝ).encard ≤ (2 : ℕ∞)^d := by
  constructor
  · intro H d hd ι _ a b h
    exact H d hd _ h.isPrimitivePolytope
  · intro H d hd P hP
    obtain ⟨ι, _, a, b, h, rfl⟩ := isPrimitivePolytope_iff.mp hP
    exact H d hd ι a b h

/-- In a primitive polytope the exposed points are the extreme points. -/
theorem IsPrimitivePolytope.exposedPoints_eq {P : Set (Space d)} (hP : IsPrimitivePolytope P) :
    P.exposedPoints ℝ = P.extremePoints ℝ := by
  obtain ⟨ι, _, a, b, rfl⟩ := hP.polyhedral
  exact exposedPoints_cut

end Dictionary

#print axioms isFacet_iff_rowFace
#print axioms facetEquiv
#print axioms encard_facets
#print axioms isSupportingHalfspace_rowFace_iff
#print axioms existsUnique_supportingHalfspace
#print axioms spill_cut
#print axioms spill_rowFace
#print axioms exposedPoints_cut
#print axioms isHyperplaneFace_singleton_iff
#print axioms exists_irredundant_subsystem
#print axioms Primitive.isFacet_iff
#print axioms Primitive.encard_facets
#print axioms Primitive.isPrimitivePolytope
#print axioms primitive_iff
#print axioms isPrimitivePolytope_iff
#print axioms vertex_bound_iff

end IvanovVertices.Staircase
