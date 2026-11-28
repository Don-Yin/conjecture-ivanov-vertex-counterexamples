import Mathlib

/-! Carrier types for the incidence argument. `Vect` is the definition in the module
`Primitive6D.Reduction`, and `PairParam` and `pairBody` are those in `Primitive6D.PairCoordinates`,
of the six-dimensional package
conjecture-ivanov-vertex-bounds-6d v1.0.0 (doi:10.5281/zenodo.24627133, Apache-2.0).
Only the namespace differs. -/
namespace IvanovVertices
open Set

abbrev Vect (k : ℕ) := Fin k → ℝ

abbrev PairParam (k r : ℕ) := Vect r × Vect k

def pairBody {k r : ℕ} (w : Fin k → Vect r →ᵃ[ℝ] ℝ) : Set (PairParam k r) :=
  {p | (∀ j, 0 ≤ p.1 j) ∧ ∀ i, p.2 i ∈ Icc 0 (w i p.1)}

end IvanovVertices
