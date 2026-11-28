import IvanovVertices.Basic

/-! The module `Primitive6D.LineIncidence` of the six-dimensional package
conjecture-ivanov-vertex-bounds-6d v1.0.0 (doi:10.5281/zenodo.24627133, Apache-2.0),
unchanged apart from the namespace and the import. -/
namespace IvanovVertices
open Set Function Module Filter
open scoped Topology

/-- Extreme points restrict to affine slices, even when the slice is not a face. -/
theorem pullExtreme {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ᵃ[ℝ] W) (hi : Injective f) {S : Set V} {T : Set W} (hm : MapsTo f S T)
    {x : V} (hx : x ∈ S) (he : f x ∈ T.extremePoints ℝ) : x ∈ S.extremePoints ℝ := by
  refine ⟨hx, fun a ha b hb hs => hi (he.2 (hm ha) (hm hb) ?_)⟩
  rw [← image_openSegment ℝ f]; exact ⟨x,hs,rfl⟩

private theorem endpoints (S : Set ℝ) : (S.extremePoints ℝ).encard ≤ 2 := by
  classical
  have dich {x} (h : x ∈ S.extremePoints ℝ) : IsLeast S x ∨ IsGreatest S x := by
    by_contra! hn
    have ha : ∃ a ∈ S, a < x := by by_contra! hh; exact hn.1 ⟨h.1,hh⟩
    have hb : ∃ b ∈ S, x < b := by by_contra! hh; exact hn.2 ⟨h.1,hh⟩
    obtain ⟨a,ha,hl⟩ := ha; obtain ⟨b,hb,hr⟩ := hb
    exact hl.ne (h.2 ha hb (Ioo_subset_openSegment ⟨hl,hr⟩))
  let c : ℝ → Bool := fun x => decide (IsLeast S x)
  have hi : InjOn c (S.extremePoints ℝ) := by
    intro x hx y hy he
    by_cases h : IsLeast S x
    · have h' : IsLeast S y := by simpa [c,h] using he.symm
      exact h.unique h'
    · have h' : ¬ IsLeast S y := by simpa [c,h] using he.symm
      exact ((dich hx).resolve_left h).unique ((dich hy).resolve_left h')
  calc _ ≤ (univ : Set Bool).encard := encard_le_encard_of_injOn (f := c) (mapsTo_univ _ _) hi
       _ = 2 := by rw [encard_univ, ENat.card_eq_coe_fintype_card]; decide

abbrev Wall (r : ℕ) := Vect r →ᵃ[ℝ] ℝ

def region {r : ℕ} {ι : Type} (w : ι → Wall r) : Set (Vect r) := {z | ∀ i, 0 ≤ w i z}

/-- No nonzero direction is killed by every active constraint at an extreme point. -/
private theorem pinned {r : ℕ} {ι : Type} [Fintype ι] (w : ι → Wall r) {z} (hz : z ∈ (region w).extremePoints ℝ)
    {d : Vect r} (hdir : ∀ i, w i z = 0 → (w i).linear d = 0) : d = 0 := by
  classical
  by_contra hd
  let f : ℝ →ᵃ[ℝ] Vect r := ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight d).toAffineMap + AffineMap.const ℝ ℝ z
  have val (t : ℝ) : f t = t • d + z := rfl
  have hi : Injective f := by
    intro a b he; rw [val,val] at he; exact smul_left_injective ℝ hd (add_right_cancel he)
  have hf : f 0 = z := by simp [val]
  have h0 : (0:ℝ) ∈ (f ⁻¹' region w).extremePoints ℝ := pullExtreme f hi (fun _ h => h)
    (show f 0 ∈ region w by simpa [hf] using hz.1) (hf ▸ hz)
  have near (i : ι) : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ w i (f t) := by
    have form (t : ℝ) : w i (f t) = t * (w i).linear d + w i z := by
      change w i (t • d +ᵥ z) = _; rw [AffineMap.map_vadd,map_smul,vadd_eq_add,smul_eq_mul]
    by_cases h : w i z = 0
    · exact .of_forall fun t => by simp [form,hdir i h,h]
    · have hpos : 0 < w i z := (hz.1 i).lt_of_ne (Ne.symm h)
      have hc : Continuous (fun t : ℝ => t * (w i).linear d + w i z) := by fun_prop
      exact ((isOpen_lt continuous_const hc).eventually_mem (x := (0:ℝ)) (by simpa using hpos)).mono
        fun t ht => by rw [form]; exact le_of_lt ht
  exact (Set.disjoint_left.mp (disjoint_interior_extremePoints (f ⁻¹' region w)))
    (mem_interior_iff_mem_nhds.mpr ((Filter.eventually_all).mpr near)) h0

variable {r : ℕ} {ι : Type} [Fintype ι]

def normal (w : ι → Wall r) (i : ι) := (w i).linear

def directions (w : ι → Wall r) (s : Set ι) := (Submodule.span ℝ (normal w '' s)).dualCoannihilator

omit [Fintype ι] in
private theorem mem_directions {w : ι → Wall r} {s : Set ι} {d : Vect r} :
    d ∈ directions w s ↔ ∀ i ∈ s, (w i).linear d = 0 := by
  change d ∈ ((Submodule.span ℝ (normal w '' s)).dualCoannihilator : Set (Vect r)) ↔ _
  rw [Submodule.coe_dualCoannihilator_span]; simp [normal]

private theorem rank_sum (w : ι → Wall r) (s : Finset ι) (hi : LinearIndepOn ℝ (normal w) ↑s) :
    s.card + finrank ℝ (directions w s) = r := by
  have H := Subspace.finrank_add_finrank_dualCoannihilator_eq (Submodule.span ℝ (normal w '' (s : Set ι)))
  have hspan : finrank ℝ (Submodule.span ℝ (normal w '' (s : Set ι))) = s.card := by
    rw [Set.image_eq_range]; simpa using finrank_span_eq_card hi
  rw [hspan,finrank_fin_fun] at H; exact H

/-- Select a basis of active normals, without requiring the region or its vertex to be simple. -/
theorem activeBasis (w : ι → Wall r) {z} (hz : z ∈ (region w).extremePoints ℝ) :
    ∃ s : Finset ι, s.card = r ∧ (∀ i ∈ s, w i z = 0) ∧ LinearIndepOn ℝ (normal w) s := by
  classical
  let t := {i | w i z = 0}
  have he : LinearIndepOn ℝ (normal w) ∅ := linearIndepOn_empty ..
  let s := he.extend (empty_subset t)
  have hi : LinearIndepOn ℝ (normal w) s := he.linearIndepOn_extend _
  have hker : directions w t = ⊥ := by
    apply le_antisymm _ bot_le
    intro d hd; exact pinned w hz (mem_directions.mp hd)
  have hs : directions w s = ⊥ := by simpa [directions,s,he.span_image_extend_eq_span_image] using hker
  refine ⟨s.toFinset,?_,fun i hi => he.extend_subset (empty_subset t) (by simpa using hi),by simpa using hi⟩
  have H := rank_sum w s.toFinset (by simpa using hi)
  rw [Set.coe_toFinset,hs,finrank_bot,add_zero] at H; exact H

/-- The difference of two common zeros of the selected affine constraints is a common kernel direction. -/
private theorem zeros_sub {w : ι → Wall r} {s : Finset ι} {x y : Vect r}
    (hx : ∀ i ∈ s, w i x = 0) (hy : ∀ i ∈ s, w i y = 0) : x-y ∈ directions w s := by
  refine mem_directions.mpr fun i hi => ?_
  change (w i).linear (x -ᵥ y) = 0
  rw [AffineMap.linearMap_vsub, vsub_eq_sub, hx i hi,hy i hi,sub_self]

def incident (w : ι → Wall r) (s : Finset ι) := {x ∈ (region w).extremePoints ℝ | ∀ i ∈ s, w i x = 0}

theorem pointCap (w : ι → Wall r) (s : Finset ι) (hi : LinearIndepOn ℝ (normal w) s) (hc : s.card = r) :
    (incident w s).encard ≤ 1 := by
  apply encard_le_one_iff.mpr
  intro x y hx hy
  have h : finrank ℝ (directions w s) = 0 := by have := rank_sum w s hi; omega
  have hd := zeros_sub hx.2 hy.2
  rw [Submodule.finrank_eq_zero.mp h] at hd; exact sub_eq_zero.mp hd

/-- A line contains at most two extreme points, including for unbounded or degenerate regions. -/
theorem lineCap (w : ι → Wall r) (s : Finset ι) (hi : LinearIndepOn ℝ (normal w) s) (hc : s.card+1 = r) :
    (incident w s).encard ≤ 2 := by
  classical
  by_cases h : (incident w s).Nonempty
  · obtain ⟨u,hu⟩ := h
    let e : ℝ ≃ₗ[ℝ] directions w s := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_self]; have := rank_sum w s hi; omega)
    let f : ℝ →ᵃ[ℝ] Vect r := ((directions w s).subtype.comp e.toLinearMap).toAffineMap + AffineMap.const ℝ ℝ u
    have fval (t : ℝ) : f t = (e t : Vect r) + u := rfl
    have hf : Injective f := by
      intro x y h; rw [fval,fval] at h; exact e.injective (Subtype.ext (add_right_cancel h))
    have sub : incident w s ⊆ f '' (f ⁻¹' region w).extremePoints ℝ := by
      rintro z ⟨hz,h₀⟩
      have hd := zeros_sub h₀ hu.2
      let t := e.symm ⟨z-u,hd⟩
      have ht : f t = z := by rw [fval]; simp [t]
      refine ⟨t,pullExtreme f hf (S := f ⁻¹' region w) (T := region w) (fun _ h => h) ?_ (ht ▸ hz),ht⟩
      change f t ∈ region w; simpa [ht] using hz.1
    exact (encard_le_encard sub).trans ((encard_image_le _ _).trans (endpoints _))
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

end IvanovVertices
