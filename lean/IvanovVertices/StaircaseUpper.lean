import IvanovVertices.StaircaseGeometry
import IvanovVertices.PlaneBound

/-! The same polygon inequality proving the six-dimensional bound also gives an upper
bound for the explicit high-dimensional examples. Translation is built into the map. -/
namespace IvanovVertices.Staircase
open Set Function

/-- Put the unshifted first two coordinates in the base and the rest in the interval fibre. -/
theorem staircase_upper (n : ℕ) (s b : Fin (n+3) → ℤ) :
    ((poly s b).extremePoints ℝ).encard ≤ (((n+10)*2^(n+1) : ℕ) : ℕ∞) := by
  let k := n+3
  let coord (j : Coord k) : X k →ᵃ[ℝ] ℝ := (proj j).toAffineMap + AffineMap.const ℝ _ 1
  let f : X k →ᵃ[ℝ] PairParam k 2 := (AffineMap.pi fun j => coord (.inl j)).prod
    (AffineMap.pi fun i => coord (.inr i))
  let g (p : PairParam k 2) : X k := fun j => Sum.elim p.1 p.2 (index.symm j) - 1
  have linv : LeftInverse g f := by
    intro x; funext i; obtain ⟨a,rfl⟩ := index.surjective i; cases a <;> simp [g,f,coord,proj]
  have rinv : RightInverse g f := by
    intro p; apply Prod.ext <;> funext i <;> simp [f,g,coord,proj]
  let e := AffineEquiv.ofBijective (φ := f) ⟨linv.injective,rinv.surjective⟩
  let w (i : Fin k) : Wall 2 := AffineMap.const ℝ _ (b i : ℝ) -
    ((s i : ℝ) • (LinearMap.proj (0 : Fin 2) : Vect 2 →ₗ[ℝ] ℝ) + LinearMap.proj 1).toAffineMap
  have iffP (x : X k) : x ∈ poly s b ↔ e x ∈ pairBody w := by
    rw [feasible_iff]
    constructor
    · rintro ⟨lo,hi⟩
      refine ⟨fun j => lo (.inl j),fun i => ⟨lo (.inr i), ?_⟩⟩
      change (x+1) (index (.inr i)) ≤ (b i : ℝ) - ((s i : ℝ)*(x+1) (index tId)+(x+1) (index uId))
      linarith only [hi i]
    · rintro ⟨base,box⟩
      refine ⟨fun j => ?_,fun i => ?_⟩
      · cases j with | inl j => exact base j | inr i => exact (box i).1
      · have H : (x+1) (index (.inr i)) ≤ (b i : ℝ) - ((s i : ℝ)*(x+1) (index tId)+(x+1) (index uId)) := (box i).2
        linarith
  have hm : MapsTo e ((poly s b).extremePoints ℝ) ((pairBody w).extremePoints ℝ) := by
    intro x hx
    apply pullExtreme e.symm.toAffineMap e.symm.injective (fun y hy => (iffP (e.symm y)).2 (by simpa using hy)) ((iffP x).1 hx.1)
    simpa using hx
  exact (encard_le_encard_of_injOn hm e.injective.injOn).trans (planeBaseBound n w)

/-- The projection of the lowest corner lacks an opposite corner: the greatest feasible
`u` consumes the first upper row, so it cannot coexist with a strictly positive `t`. -/
theorem notCube {k : ℕ} {s b : Fin k → ℤ} (i : Fin k) (hs : s i = 1) (hb : 0 ≤ b i)
    (hm : ∀ j, b i ≤ b j) (h0 : (0 : X k) ∈ poly s b) :
    ¬ ∃ f : X k ≃ᵃ[ℝ] X k, poly s b = f '' Icc (0 : X k) 1 := by
  rintro ⟨f,he⟩
  let r := f 1 + f 0
  have mirror {x : X k} (hx : x ∈ poly s b) : r-x ∈ poly s b := by
    rw [he] at hx ⊢; obtain ⟨z,hz,rfl⟩ := hx
    refine ⟨1-z,⟨sub_nonneg.mpr hz.2,sub_le_self _ hz.1⟩,?_⟩
    have H := f.toAffineMap.map_vadd (0 : X k) (1 -ᵥ z)
    rw [AffineMap.linearMap_vsub] at H; simpa [r,vsub_eq_sub,vadd_eq_add,sub_add_eq_add_sub] using H
  let u : X k := Pi.single (index uId) (b i : ℝ)
  have v0 : (-1:X k) ∈ poly s b := by
    apply (feasible_iff _).mpr; simp; intro j; exact_mod_cast hb.trans (hm j)
  have vu : u-1 ∈ poly s b := by
    apply (feasible_iff _).mpr; simp only [sub_add_cancel]
    constructor
    · intro j; simp [u,Pi.single_apply]; split <;> first | exact_mod_cast hb | rfl
    · intro j; simpa [u,tId,uId] using hm j
  have ht := ((feasible_iff _).mp (mirror h0)).1 tId
  have hu := ((feasible_iff _).mp (mirror vu)).1 uId
  obtain ⟨lo,hi⟩ := (feasible_iff _).mp (mirror v0)
  have H := hi i; have h := lo (.inr i)
  simp [u,hs] at H h ht hu; linarith

end IvanovVertices.Staircase
