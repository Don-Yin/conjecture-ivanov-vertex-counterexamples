import IvanovVertices.StaircaseGeometry

/-! A two-by-two integer determinant pins the base of a whole box of real vertices.
We count free endpoint bits, not individual points or high-dimensional determinants. -/
namespace IvanovVertices.Staircase
open Set Function
open scoped BigOperators

abbrev Base := ℤ × ℤ

def width {k : ℕ} (s b : Fin k → ℤ) (p : Base) (i : Fin k) := b i - s i * p.1 - p.2

def ab {k : ℕ} (s : Fin k → ℤ) : Coord k → Base
  | .inl j => if j = 0 then (-1,0) else (0,-1)
  | .inr i => (s i,1)

def rhs {k : ℕ} (b : Fin k → ℤ) : Coord k → ℤ
  | .inl _ => 0
  | .inr i => b i

def tight {k : ℕ} (s b : Fin k → ℤ) (p : Base) (j : Coord k) : Prop :=
  (ab s j).1*p.1 + (ab s j).2*p.2 = rhs b j

def det (a b : Base) := a.1*b.2 - a.2*b.1

def BaseOK {k : ℕ} (s b : Fin k → ℤ) (p : Base) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2 ∧ (∀ i, 0 ≤ width s b p i) ∧
  ∃ j l : Coord k, tight s b p j ∧ tight s b p l ∧ det (ab s j) (ab s l) ≠ 0

instance {k : ℕ} (s b : Fin k → ℤ) (p : Base) : Decidable (BaseOK s b p) := by
  unfold BaseOK tight; infer_instance

private noncomputable def baseForm {k : ℕ} (s : Fin k → ℤ) (j : Coord k) : X k →ₗ[ℝ] ℝ :=
  ((ab s j).1 : ℝ) • proj (tId : Coord k) + ((ab s j).2 : ℝ) • proj uId

private theorem base_valid {k : ℕ} {s b : Fin k → ℤ} {x : X k} (hx : x ∈ poly s b) (j : Coord k) :
    baseForm s j (x+1) ≤ (rhs b j : ℝ) := by
  obtain ⟨hl,hu⟩ := (feasible_iff x).mp hx
  rcases j with j|i
  · fin_cases j
    · simp [baseForm,ab,rhs,proj]; have H := hl tId; change 0 ≤ x (index tId)+1 at H; linarith
    · simp [baseForm,ab,rhs,proj]; have H := hl uId; change 0 ≤ x (index uId)+1 at H; linarith
  · change (s i : ℝ) * (x+1) (index tId) + ((1:ℤ):ℝ) * (x+1) (index uId) ≤ (b i : ℝ)
    rw [Int.cast_one,one_mul]; linarith only [hu i,hl (.inr i)]

private theorem pin {d : ℕ} {x y p : Space d} {u v c : ℝ} (hu : 0 < u) (hv : 0 < v) (hs : u+v=1)
    (he : u • x + v • y = p) (f : Space d →ₗ[ℝ] ℝ) (hx : f (x+1) ≤ c) (hy : f (y+1) ≤ c)
    (hp : f (p+1) = c) : f (x+1) = c := by
  have rel : u * f (x+1) + v * f (y+1) = c := by
    rw [map_add,map_add,← hp,map_add,← he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    linear_combination f 1 * hs
  apply hx.antisymm; by_contra! hlt
  linarith only [rel,mul_lt_mul_of_pos_left hlt hu,mul_le_mul_of_nonneg_left hy hv.le,
    congrArg (fun a : ℝ => a*c) hs]

private def raw {k : ℕ} (p : Base) (f : Fin k → ℤ) : Coord k → ℤ
  | .inl j => if j = 0 then p.1 else p.2
  | .inr i => f i

private noncomputable def lift {k : ℕ} (p : Base) (f : Fin k → ℤ) : X k :=
  fun j => (raw p f (index.symm j) : ℝ) - 1

@[simp] private theorem lift_coord {k : ℕ} (p : Base) (f : Fin k → ℤ) (j : Coord k) :
    lift p f (index j) = (raw p f j : ℝ) - 1 := by simp [lift]

private theorem lift_val {k : ℕ} (p : Base) (f : Fin k → ℤ) (j : Coord k) :
    (lift p f + 1) (index j) = (raw p f j : ℝ) := by simp [lift]

/-- Both active base equations are inherited in any open segment through the proposed point;
they pin its first two coordinates. One lower or upper equation pins each other coordinate. -/
private theorem corner_extreme {k : ℕ} {s b : Fin k → ℤ} {p : Base} (hp : BaseOK s b p)
    (z : Fin k → ℤ) (hz : ∀ i, z i = 0 ∨ z i = width s b p i) :
    lift p z ∈ (poly s b).extremePoints ℝ := by
  obtain ⟨ht,hu,hw,j,l,hj,hl,hd⟩ := hp
  have lo (i) : 0 ≤ z i := (hz i).elim (fun h => h ▸ le_rfl) (fun h => h ▸ hw i)
  have hi (i) : s i * p.1 + p.2 + z i ≤ b i := by
    have h := hw i; rcases hz i with h'|h' <;> unfold width at * <;> omega
  have mem : lift p z ∈ poly s b := by
    apply (feasible_iff _).mpr
    refine ⟨?_,fun i => ?_⟩
    · rintro (a|i)
      · fin_cases a <;> simp [raw,ht,hu]
      · simpa [raw] using lo i
    · simp [raw,tId,uId]; exact_mod_cast hi i
  refine ⟨mem,fun x hx y hy ⟨u,v,hup,hvp,hs,he⟩ => ?_⟩
  have rows (q : Row k) {c : ℝ} (hc : c = cap b q) (hq : normal s q (lift p z + 1) = c) :
      normal s q (x+1) = c := by
    apply pin hup hvp hs he _ _ _ hq <;> rw [hc,map_add,← le_sub_iff_add_le]
    · exact hx q
    · exact hy q
  let tx := (x+1) (index tId); let ux := (x+1) (index uId)
  have eqn (a : Coord k) (ha : tight s b p a) :
      ((ab s a).1 : ℝ)*(tx-p.1) + ((ab s a).2 : ℝ)*(ux-p.2) = 0 := by
    have H : ((ab s a).1 : ℝ)*p.1 + ((ab s a).2 : ℝ)*p.2 = rhs b a := by exact_mod_cast ha
    have hr : baseForm s a (lift p z + 1) = (rhs b a : ℝ) := by
      change ((ab s a).1 : ℝ)*_ + ((ab s a).2 : ℝ)*_ = _
      simpa [raw,tId,uId] using (H : _)
    have hh := pin hup hvp hs he _ (base_valid hx a) (base_valid hy a) hr
    change ((ab s a).1 : ℝ)*tx + ((ab s a).2 : ℝ)*ux = _ at hh
    linear_combination hh - H
  have H₁ := eqn j hj; have H₂ := eqn l hl
  have hdet : ((ab s j).1 : ℝ)*(ab s l).2 - ((ab s j).2 : ℝ)*(ab s l).1 ≠ 0 := by exact_mod_cast hd
  have hT : tx = p.1 := sub_eq_zero.mp ((mul_eq_zero.mp (show
      (((ab s j).1 : ℝ)*(ab s l).2 - ((ab s j).2 : ℝ)*(ab s l).1)*(tx-p.1) = 0 by
      linear_combination (ab s l).2 * H₁ - (ab s j).2 * H₂)).resolve_left hdet)
  have hU : ux = p.2 := sub_eq_zero.mp ((mul_eq_zero.mp (show
      (((ab s j).1 : ℝ)*(ab s l).2 - ((ab s j).2 : ℝ)*(ab s l).1)*(ux-p.2) = 0 by
      linear_combination (ab s j).1 * H₂ - (ab s l).1 * H₁)).resolve_left hdet)
  apply add_right_cancel (b := (1:X k)); funext a; obtain ⟨a,rfl⟩ := index.surjective a
  rw [lift_val]; rcases a with a|i
  · fin_cases a
    · exact hT
    · exact hU
  · change (x+1) (index (.inr i)) = (z i : ℝ)
    rcases hz i with h|h
    · have H := rows (.inl (.inr i)) rfl (by change -((lift p z + 1) _) = 0; simp [raw,h])
      change -((x+1) (index (.inr i))) = 0 at H; rw [h]; push_cast; linarith
    · have H' : (s i : ℝ)*p.1 + p.2 + z i = b i := by exact_mod_cast (show s i*p.1 + p.2 + z i = b i by rw [h,width]; ring)
      have H := rows (.inr i) rfl (by change (s i : ℝ)*_+_+_ = (b i : ℝ); simpa [raw,tId,uId] using H')
      change (s i : ℝ)*tx + ux + (x+1) (index (.inr i)) = b i at H
      rw [hT,hU] at H; linarith

/-- No exhaustiveness of the input table is assumed for a lower bound. Only distinct
feasible base points with independent tight equations enter this count. -/
theorem table_lower {k n : ℕ} (s b : Fin k → ℤ) (p : Fin n → Base)
    (hp : ∀ a, BaseOK s b (p a)) (distinct : ∀ a b, p a = p b → a = b) :
    ((∑ a, 2 ^ (Finset.univ.filter (fun i => 0 < width s b (p a) i)).card : ℕ) : ℕ∞)
      ≤ ((poly s b).extremePoints ℝ).encard := by
  classical
  let Free (a : Fin n) := {i : Fin k // 0 < width s b (p a) i}
  let Code := Σ a, Free a → Bool
  let z (a : Fin n) (f : Free a → Bool) (i : Fin k) :=
    if h : 0 < width s b (p a) i then (if f ⟨i,h⟩ then width s b (p a) i else 0) else 0
  let encode (c : Code) := lift (p c.1) (z c.1 c.2)
  have inP (c : Code) : encode c ∈ (poly s b).extremePoints ℝ := by
    apply corner_extreme (hp c.1); intro i; dsimp [z]
    split
    · split <;> simp
    · exact Or.inl rfl
  have inj : Injective encode := by
    rintro ⟨a,f⟩ ⟨b',g⟩ h
    have vals (j : Coord k) := congrArg (fun x : X k => (x+1) (index j)) h
    have hbase : p a = p b' := by
      apply Prod.ext
      · have h := vals tId; simpa [encode,raw,tId] using h
      · have h := vals uId; simpa [encode,raw,uId] using h
    obtain rfl := distinct _ _ hbase
    suffices f = g by subst g; rfl
    funext i; have H := vals (.inr i.val); have pos := i.property
    have hbits : (if f i then (width s b (p a) i : ℝ) else 0) = (if g i then (width s b (p a) i : ℝ) else 0) := by
      simpa [encode,raw,z,pos] using H
    have hpos : (0:ℝ) < width s b (p a) i := by exact_mod_cast pos
    cases hf : f i <;> cases hg : g i <;> simp_all
  have hsub : range encode ⊆ (poly s b).extremePoints ℝ := by rintro _ ⟨c,rfl⟩; exact inP c
  have cnt : (range encode).encard = (Fintype.card Code : ℕ) := by
    rw [encard,ENat.card_eq_coe_fintype_card,← Fintype.card_congr (Equiv.ofInjective encode inj)]
  have H := encard_le_encard hsub; rw [cnt] at H
  simpa [Code,Free,Fintype.card_sigma,Fintype.card_fun,Fintype.card_subtype] using H

end IvanovVertices.Staircase
