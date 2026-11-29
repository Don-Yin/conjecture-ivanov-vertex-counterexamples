import IvanovVertices.Basic
import IvanovVertices.LineIncidence
import IvanovVertices.PairCorners
import IvanovVertices.IncidenceBudget
import IvanovVertices.PlaneBound
import IvanovVertices.StaircaseGeometry
import IvanovVertices.StaircaseCorners
import IvanovVertices.StaircaseUpper
import IvanovVertices.IvanovCounterexample
import IvanovVertices.FamilyStaircase
import IvanovVertices.FamilyProducts
import IvanovVertices.FacetExamples
import IvanovVertices.PolytopeFacets

/-! Root of the library. It imports every module, adds no declaration, and reports the
axioms behind each result. The witnesses are explicit halfspace systems; nothing here
bounds the vertex count of all primitive polytopes of a given dimension. -/
namespace IvanovVertices.Staircase

-- Dimension eleven: a primitive noncube with exactly `2^11` extreme points.
#print axioms elevenWitness
-- Dimension twelve, and the negation of the unrestricted bound.
#print axioms twelveWitness
#print axioms not_vertex_bound
-- The whole family: exact counts, the noncube test, and every dimension `d ≥ 12`.
#print axioms familyExact
#print axioms familyNotCube
#print axioms everyDimension_counterexample
-- Products of 33-dimensional blocks.
#print axioms repeatedPrimitive
#print axioms repeatedVertices
#print axioms power33Exact
#print axioms power33Exponential
-- Supporting steps.
#print axioms staircasePrimitive
#print axioms table_lower
#print axioms staircase_upper
#print axioms notCube
#print axioms planeBaseBound
#print axioms budgetBound
#print axioms pairExtreme
#print axioms activeBasis
#print axioms pointCap
#print axioms lineCap

-- Geometric statements independent of a chosen list of inequalities.
#print axioms primitive_iff
#print axioms isFacet_iff_rowFace
#print axioms exposedPoints_cut
#print axioms twelve_polytope
#print axioms twelve_hyperplaneVertices
#print axioms twelve_finrank_facet
#print axioms supportingHalfspace_iff_affineSpan
#print axioms twelve_dictionary
#print axioms everyDimension_intrinsic
#print axioms repeatedRow_facets

end IvanovVertices.Staircase
