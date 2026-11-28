import IvanovVertices.IncidenceBudget

/-! The polygon count without case enumeration over diagrams or powersets. For `k ≥ 3`
intervals above a nonnegative planar base it gives the upper bound `(k+7) * 2^(k-2)`. -/
namespace IvanovVertices
open scoped BigOperators

private def axisPair (k : ℕ) : Finset (Labels k 2) := {Sum.inl 0,Sum.inl 1}
private def lineWeight {k : ℕ} (q : ℕ) : Labels k 2 → ℕ := Sum.elim (fun _ => 3*q) (fun _ => q)

/-- Each line receives its charge at most twice; the intersection of the axes at most once. -/
private def planeWeight {k : ℕ} (q : ℕ) (s : Finset (Labels k 2)) :=
  (∑ i : Labels k 2, if s = {i} then lineWeight q i else 0) + (if s = axisPair k then 2*q else 0)

private theorem restriction {k : ℕ} (q : ℕ) (b : Finset (Labels k 2)) :
    (∑ s : Finset (Labels k 2), if s ⊆ b then planeWeight q s else 0) =
      (∑ i ∈ b, lineWeight q i) + (if axisPair k ⊆ b then 2*q else 0) := by
  classical
  have eqn (s : Finset (Labels k 2)) : (if s ⊆ b then planeWeight q s else 0) =
      (∑ i : Labels k 2, if s = {i} then (if i ∈ b then lineWeight q i else 0) else 0) +
      (if s = axisPair k then (if axisPair k ⊆ b then 2*q else 0) else 0) := by
    by_cases h : s ⊆ b
    · simp only [if_pos h,planeWeight]; congr 1
      · apply Finset.sum_congr rfl; intro i _; split_ifs with e e'
        all_goals first | rfl | exact False.elim (e' (h (e ▸ Finset.mem_singleton_self _)))
      · split_ifs with e e' <;> simp_all
    · simp only [if_neg h]; symm; apply Nat.add_eq_zero_iff.mpr; constructor
      · apply Finset.sum_eq_zero; intro i _; split_ifs with e e' <;> simp_all
      · split_ifs with e e' <;> simp_all
  simp_rw [eqn]; rw [Finset.sum_add_distrib,Finset.sum_comm]
  simp

private def planeBudget (n : ℕ) : IncidenceBudget (n+3) 2 ((n+10)*2^(n+1)) where
  weight := planeWeight (2^n)
  cover b hb := by
    classical
    rw [restriction]
    obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hb
    rcases x with a|i <;> rcases y with b|j
    · have ne : a ≠ b := fun e => hxy (congrArg Sum.inl e)
      fin_cases a <;> fin_cases b <;> simp_all [Labels,axisPair,lineWeight,Finset.insert_subset_iff,pow_succ] <;> omega
    · simp [Labels,axisPair,lineWeight,Finset.filter_ne',pow_succ]
      omega
    · simp [Labels,axisPair,lineWeight,Finset.filter_ne',pow_succ]
      omega
    · have ne : i ≠ j := fun e => hxy (congrArg Sum.inr e)
      have filter : (Finset.univ.filter (fun a : Fin (n+3) => a ≠ i ∧ a ≠ j)) =
          ((Finset.univ.erase i).erase j) := by ext a; simp [and_comm]
      simp [axisPair,lineWeight,ne,filter,Finset.card_erase_of_mem,Ne.symm ne,pow_succ]; omega
  support s hs := by
    by_cases h : s = axisPair (n+3)
    · simp [h,axisPair]
    · right; by_contra! hc; apply hs
      have no (i : Labels (n+3) 2) : s ≠ {i} := fun e => hc (by simp [e])
      simp [planeWeight,no,h]
  total := by
    classical
    let k := n+3; let q := 2^n
    have eqn (s : Finset (Labels k 2)) : planeWeight q s * (if s.card = 2 then 1 else 2) =
        (∑ i : Labels k 2, if s = {i} then lineWeight q i * 2 else 0) +
        (if s = axisPair k then 2*q else 0) := by
      rw [planeWeight,add_mul,Finset.sum_mul]; congr 1
      · apply Finset.sum_congr rfl; intro i _; by_cases e : s = {i} <;> simp [e]
      · by_cases e : s = axisPair k
        · subst s; simp [axisPair]
        · simp [e]
    change (∑ s : Finset (Labels k 2), planeWeight q s * (if s.card = 2 then 1 else 2)) ≤ _
    simp_rw [eqn]; rw [Finset.sum_add_distrib,Finset.sum_comm]
    simp [Labels,Fintype.sum_sum_type,lineWeight,k,q,pow_succ]; ring_nf; omega

/-- Applies to degeneracies, redundant walls and even empty regions. No search over
polygons or finite collection of incidence patterns occurs in the proof. -/
theorem planeBaseBound (n : ℕ) (w : Fin (n+3) → Wall 2) :
    ((pairBody w).extremePoints ℝ).encard ≤ (((n+10)*2^(n+1) : ℕ) : ℕ∞) :=
  budgetBound (planeBudget n) w

end IvanovVertices
