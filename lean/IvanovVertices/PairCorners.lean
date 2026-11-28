import IvanovVertices.LineIncidence

/-! The module `Primitive6D.PairCorners` of the six-dimensional package
conjecture-ivanov-vertex-bounds-6d v1.0.0 (doi:10.5281/zenodo.24627133, Apache-2.0),
unchanged apart from the namespace and the import. -/
namespace IvanovVertices
open Set Function Module

abbrev Labels (k r : ℕ) := Fin r ⊕ Fin k

def walls {k r : ℕ} (w : Fin k → Wall r) : Labels k r → Wall r :=
  Sum.elim (fun j => (LinearMap.proj j).toAffineMap) w

private theorem mem_region {k r : ℕ} {w : Fin k → Wall r} {z} :
    z ∈ region (walls w) ↔ (∀ j, 0 ≤ z j) ∧ ∀ i, 0 ≤ w i z :=
  ⟨fun h => ⟨fun j => h (.inl j),fun i => h (.inr i)⟩,fun ⟨hl,hr⟩ j => by cases j with | inl i => exact hl i | inr i => exact hr i⟩

def pairCorner {k r : ℕ} (w : Fin k → Wall r) (s : Fin k → Bool) : Vect r →ᵃ[ℝ] PairParam k r :=
  (AffineMap.id ℝ _).prod (AffineMap.pi fun i => if s i then w i else 0)

/-- Extreme points are interval corners over base vertices. Each fixed choice of endpoints
is affine in the base, so a non-extreme base point cannot lift to an extreme point. -/
theorem pairExtreme {k r : ℕ} {w : Fin k → Wall r} {z : Vect r} {x : Vect k}
    (h : (z,x) ∈ (pairBody w).extremePoints ℝ) :
    z ∈ (region (walls w)).extremePoints ℝ ∧ ∃ s, pairCorner w s z = (z,x) := by
  classical
  let S := univ.pi fun i : Fin k => Icc (0:ℝ) (w i z)
  let f : Vect k →ᵃ[ℝ] PairParam k r := (AffineMap.const ℝ _ z).prod (AffineMap.id ℝ _)
  have hz := h.1.1
  have hx := h.1.2
  have he : x ∈ S.extremePoints ℝ := pullExtreme f (S := S) (T := pairBody w) (fun _ _ h => congrArg Prod.snd h)
    (fun _ hy => ⟨hz,mem_univ_pi.mp hy⟩) (mem_univ_pi.mpr hx) h
  change x ∈ (univ.pi fun i : Fin k => Icc (0:ℝ) (w i z)).extremePoints ℝ at he
  rw [extremePoints_pi,mem_univ_pi] at he
  have ends (i : Fin k) : x i = 0 ∨ x i = w i z := by
    have H := he i; rw [extremePoints_Icc ((hx i).1.trans (hx i).2)] at H; exact H
  let s (i : Fin k) := decide (x i ≠ 0)
  have hc : pairCorner w s z = (z,x) := by
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases h0 : x i = 0
    · simp [pairCorner,s,h0]
    · simpa [pairCorner,s,h0] using ((ends i).resolve_left h0).symm
  refine ⟨pullExtreme (pairCorner w s) (fun _ _ h => congrArg Prod.fst h) ?_ (mem_region.mpr ⟨hz,fun i => (hx i).1.trans (hx i).2⟩) (hc ▸ h),s,hc⟩
  intro y hy; obtain ⟨hl,hr⟩ := mem_region.mp hy
  refine ⟨hl,fun i => ?_⟩
  cases hsi : s i <;> simp [pairCorner,hsi,hr i,Icc]

end IvanovVertices
