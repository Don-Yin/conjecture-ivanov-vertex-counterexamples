import Mathlib

/-! A family of actual finite halfspace intersections. Coordinates in `Fin (2+k)` are
`t,u,x₁,…,xₖ`. We translate the all-ones strictly feasible point to the origin. -/
namespace IvanovVertices.Staircase
open Set Function

abbrev Space (d : ℕ) := Fin d → ℝ
abbrev Coord (k : ℕ) := Fin 2 ⊕ Fin k
abbrev Row (k : ℕ) := Coord k ⊕ Fin k
abbrev X (k : ℕ) := Space (2+k)

def index {k : ℕ} : Coord k ≃ Fin (2+k) := finSumFinEquiv
abbrev tId {k : ℕ} : Coord k := .inl 0
abbrev uId {k : ℕ} : Coord k := .inl 1

/-- A statement entirely in terms of finitely many real linear inequalities. -/
def cut {d : ℕ} {ι : Type} (a : ι → Space d →ₗ[ℝ] ℝ) (b : ι → ℝ) : Set (Space d) :=
  {x | ∀ i, a i x ≤ b i}

def Primitive {d : ℕ} {ι : Type} [Fintype ι] (a : ι → Space d →ₗ[ℝ] ℝ) (b : ι → ℝ) : Prop :=
  (0 : Space d) ∈ interior (cut a b) ∧ Bornology.IsBounded (cut a b) ∧
    ∀ i, ¬ Bornology.IsBounded {x | ∀ j, j ≠ i → a j x ≤ b j}

abbrev proj {k : ℕ} (j : Coord k) : X k →ₗ[ℝ] ℝ := LinearMap.proj (index j)

noncomputable def normal {k : ℕ} (s : Fin k → ℤ) : Row k → X k →ₗ[ℝ] ℝ
  | .inl j => -proj j
  | .inr i => (s i : ℝ) • proj (tId : Coord k) + proj uId + proj (.inr i)

def cap {k : ℕ} (b : Fin k → ℤ) : Row k → ℝ
  | .inl _ => 0
  | .inr i => b i

noncomputable def offset {k : ℕ} (s b : Fin k → ℤ) (r : Row k) := cap b r - normal s r 1

abbrev poly {k : ℕ} (s b : Fin k → ℤ) := cut (normal s) (offset s b)

variable {k : ℕ} {s b : Fin k → ℤ}

/-- Untranslated coordinates are exactly `x+1`; the translation changes no normals. -/
theorem feasible_iff (x : X k) : x ∈ poly s b ↔
    (∀ j : Coord k, 0 ≤ (x+1) (index j)) ∧ ∀ i, (s i : ℝ)*(x+1) (index tId) +
      (x+1) (index uId) + (x+1) (index (.inr i)) ≤ (b i : ℝ) := by
  have eq (r : Row k) : normal s r x ≤ offset s b r ↔ normal s r (x+1) ≤ cap b r := by
    rw [map_add, offset, le_sub_iff_add_le]
  constructor
  · intro h
    exact ⟨fun j => neg_nonpos.mp ((eq (.inl j)).mp (h _)),fun i => (eq (.inr i)).mp (h _)⟩
  · rintro ⟨hn,hu⟩ (j|i)
    · exact (eq _).mpr (neg_nonpos.mpr (hn j))
    · exact (eq _).mpr (hu i)

/-- A signed coordinate escape after deleting one row witnesses genuine unboundedness. -/
private theorem escapes {d : ℕ} {ι : Type} {a : ι → Space d →ₗ[ℝ] ℝ} {c : ι → ℝ} (i : ι)
    (hc : ∀ j, 0 ≤ c j) (v : Space d) (q : Fin d) (hq : |v q| = 1)
    (hv : ∀ j, j ≠ i → a j v ≤ 0) : ¬ Bornology.IsBounded {x | ∀ j, j ≠ i → a j x ≤ c j} := by
  intro H; obtain ⟨C,hC⟩ := H.exists_norm_le
  let T := |C|+1
  have ht : 0 ≤ T := by dsimp [T]; positivity
  have mem : T • v ∈ {x | ∀ j, j ≠ i → a j x ≤ c j} := by
    intro j h; rw [map_smul,smul_eq_mul]; exact (mul_nonpos_of_nonneg_of_nonpos ht (hv j h)).trans (hc j)
  have bad := (norm_le_pi_norm (T • v) q).trans (hC _ mem)
  change ‖T * v q‖ ≤ C at bad
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ht,hq,mul_one] at bad
  dsimp [T] at bad; linarith [le_abs_self C]

/-- Positive slopes, an interior all-ones point, and one finite cap per interval suffice.
The remaining intersection after any deletion contains a signed coordinate ray. -/
theorem staircasePrimitive (i₀ : Fin k) (M : ℤ) (hs : ∀ i, 1 ≤ s i)
    (hb : ∀ i, s i + 2 < b i) (hM : ∀ i, b i ≤ M) : Primitive (normal s) (offset s b) := by
  have pos : ∀ r, 0 < offset s b r := by
    rintro (j|i)
    · simp [offset, cap, normal, proj]
    · change 0 < (b i : ℝ) - ((s i : ℝ)*1+1+1)
      have H : (s i : ℝ) + 2 < b i := by exact_mod_cast hb i
      linarith
  have hi : (0 : X k) ∈ interior (poly s b) := by
    let U := {x : X k | ∀ r, normal s r x < offset s b r}
    have hopen : IsOpen U := by
      change IsOpen {x : X k | ∀ r, _}; rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun r => isOpen_lt (normal s r).continuous_of_finiteDimensional continuous_const
    exact hopen.subset_interior_iff.mpr (fun _ h r => (h r).le) (by intro r; simpa using pos r)
  refine ⟨hi, ?_, ?_⟩
  · apply (isCompact_Icc (a := (-1:X k)) (b := fun _ => (M:ℝ))).isBounded.subset
    intro x hx
    obtain ⟨hl,hu⟩ := (feasible_iff x).mp hx
    have hbnd (i : Fin k) : (x+1) (index tId) ≤ M ∧ (x+1) (index uId) ≤ M ∧
        (x+1) (index (.inr i)) ≤ M := by
      have h := (hu i).trans (show (b i : ℝ) ≤ M by exact_mod_cast hM i)
      have ht := hl tId; have hu' := hl uId; have hx' := hl (.inr i)
      have m := le_mul_of_one_le_left ht (show (1:ℝ) ≤ s i by exact_mod_cast hs i)
      exact ⟨by linarith,by linarith,by linarith⟩
    constructor
    · intro j; obtain ⟨j,rfl⟩ := index.surjective j
      have h := hl j; change 0 ≤ x (index j) + 1 at h; change -1 ≤ _; linarith
    · intro j; obtain ⟨j,rfl⟩ := index.surjective j
      suffices H : (x+1) (index j) ≤ M by change x (index j) + 1 ≤ _ at H; change x (index j) ≤ _; linarith
      rcases j with j|i
      · fin_cases j
        · exact (hbnd i₀).1
        · exact (hbnd i₀).2.1
      · exact (hbnd i).2.2
  · rintro (j|i)
    · let v : X k := -Pi.single (index j) 1
      apply escapes (.inl j) (fun r => (pos r).le) v (index j) (by simp [v])
      have neg (l : Coord k) : v (index l) ≤ 0 := by simp [v,Pi.single_apply]; split <;> norm_num
      rintro (l|i) h
      · have ne : l ≠ j := fun a => h (congrArg Sum.inl a)
        simp [normal,proj,v,ne]
      · change (s i : ℝ)*v (index tId) + v (index uId) + v (index (.inr i)) ≤ 0
        exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast (show 0 ≤ s i by linarith [hs i])) (neg _)) (neg _)) (neg _)
    · let v : X k := Pi.single (index (.inr i)) 1
      apply escapes (.inr i) (fun r => (pos r).le) v (index (.inr i)) (by simp [v])
      rintro (l|j) h
      · change -(v (index l)) ≤ 0; simp [v,Pi.single_apply]; split <;> norm_num
      · have ne : j ≠ i := fun a => h (congrArg Sum.inr a)
        simp [normal,proj,v,ne,tId,uId]

end IvanovVertices.Staircase
