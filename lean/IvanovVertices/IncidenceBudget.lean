import IvanovVertices.PairCorners

/-! `IncidenceBudget` and `budgetBound` from the module `Primitive6D.IncidenceBudget` of the
six-dimensional package
conjecture-ivanov-vertex-bounds-6d v1.0.0 (doi:10.5281/zenodo.24627133, Apache-2.0),
unchanged apart from the namespace and the import. The other two lemmas of that module,
`vertexCount_congr` and `facetBudget`, are omitted. -/
namespace IvanovVertices
open Set Function Module
open scoped BigOperators

/-- A finite accounting certificate. A codimension-one-short subset of a basis locates a
line (capacity two); a full basis locates a point (capacity one). No other subset is charged. -/
structure IncidenceBudget (k r limit : ℕ) where
  weight : Finset (Labels k r) → ℕ
  cover : ∀ b : Finset (Labels k r), b.card = r →
    2 ^ (Finset.univ.filter (fun i : Fin k => Sum.inr i ∉ b)).card ≤
      ∑ s : Finset (Labels k r), if s ⊆ b then weight s else 0
  support : ∀ s, weight s ≠ 0 → s.card = r ∨ s.card+1 = r
  total : (∑ s, weight s * (if s.card = r then 1 else 2)) ≤ limit

/-- Double-count the charged incidences using the selected active basis at each base vertex.
The corner code forgets the high/low bit for every width forced to zero in that basis. -/
theorem budgetBound {k r limit : ℕ} (c : IncidenceBudget k r limit) (w : Fin k → Wall r) :
    ((pairBody w).extremePoints ℝ).encard ≤ limit := by
  classical
  let W := walls w
  let V := (region W).extremePoints ℝ
  choose B hcard hz hi using fun z : V => activeBasis W z.property
  have inj : Injective B := by
    intro x y h
    apply Subtype.ext
    apply encard_le_one_iff.mp (pointCap W (B x) (hi x) (hcard x)) _ _ ⟨x.property,hz x⟩
    exact ⟨y.property,h ▸ hz y⟩
  let : Finite V := Finite.of_injective B inj
  let : Fintype V := Fintype.ofFinite V
  let Free (z : V) := {i : Fin k // Sum.inr i ∉ B z}
  let Code := Σ z : V, Free z → Bool
  let code (t : Code) := pairCorner w (fun i => if h : Sum.inr i ∈ B t.1 then false else t.2 ⟨i,h⟩) t.1.val
  have sub : (pairBody w).extremePoints ℝ ⊆ range code := by
    rintro ⟨z,x⟩ h
    obtain ⟨hv,s,hs⟩ := pairExtreme h
    let v : V := ⟨z,hv⟩
    refine ⟨⟨v,fun i => s i.val⟩, ?_⟩
    rw [← hs]
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases hb : Sum.inr i ∈ B v
    · have hzero : w i z = 0 := hz v (.inr i) hb
      cases hsi : s i <;> simp [code, pairCorner,hb,hsi,v,hzero] at *
    · simp [code,pairCorner,hb,v] at *
  let hit (s : Finset (Labels k r)) := Finset.univ.filter (fun z : V => s ⊆ B z)
  have cap (s : Finset (Labels k r)) : c.weight s * (hit s).card ≤ c.weight s * (if s.card = r then 1 else 2) := by
    by_cases hwt : c.weight s = 0
    · simp [hwt]
    by_cases hn : (hit s).Nonempty
    · obtain ⟨v,hv⟩ := hn
      have hs : s ⊆ B v := (Finset.mem_filter.mp hv).2
      have hind : LinearIndepOn ℝ (normal W) (s : Set _) := (hi v).mono hs
      let n := if s.card = r then 1 else 2
      have bound : (incident W s).encard ≤ (n : ℕ) := by
        rcases c.support s hwt with h|h
        · simpa [n,h] using pointCap W s hind h
        · have hne : s.card ≠ r := by omega
          simpa [n,hne] using lineCap W s hind h
      let : Fintype (incident W s) := (finite_of_encard_le_coe bound).fintype
      let f (z : hit s) : incident W s := ⟨z.val.val,z.val.property, fun i hi => hz z.val i ((Finset.mem_filter.mp z.property).2 hi)⟩
      have hinj : Injective f := by
        intro x y h
        have he : x.val.val = y.val.val := congrArg (fun z : incident W s => z.val) h
        exact Subtype.ext (Subtype.ext he)
      have hh := Fintype.card_le_of_injective f hinj
      rw [encard, ENat.card_eq_coe_fintype_card] at bound
      have hh' : Fintype.card (incident W s) ≤ n := by exact_mod_cast bound
      exact Nat.mul_le_mul_left _ (by simpa [n] using hh.trans hh')
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  have count : Fintype.card Code ≤ limit := by
    change Fintype.card (Σ z : V, Free z → Bool) ≤ _
    rw [Fintype.card_sigma]
    calc _ ≤ ∑ z : V, ∑ s, if s ⊆ B z then c.weight s else 0 := by
           refine Finset.sum_le_sum fun z _ => ?_
           simpa [Free,Fintype.card_fun,Fintype.card_subtype] using c.cover (B z) (hcard z)
         _ = ∑ s, c.weight s * (hit s).card := by
           rw [Finset.sum_comm]; congr 1; ext s
           rw [← Finset.sum_filter]; simp [hit,mul_comm]
         _ ≤ _ := (Finset.sum_le_sum fun s _ => cap s).trans c.total
  calc ((pairBody w).extremePoints ℝ).encard ≤ (range code).encard := encard_le_encard sub
       _ ≤ (Fintype.card Code : ℕ) := by
         rw [encard, ENat.card_eq_coe_fintype_card]; exact_mod_cast Fintype.card_range_le code
       _ ≤ _ := by exact_mod_cast count

end IvanovVertices
