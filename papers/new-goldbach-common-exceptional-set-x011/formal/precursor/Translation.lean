import CheckStages
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitAssemblyCount
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkKlBudget
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkPayoff

namespace NinthRoot
open AdjacentPair

theorem translation : Long.Translation :=
  Long.translation_of_geometric (Long.geometric_of_saving Projective.Stage.saving)

theorem from_grh_and_witness (h : PrimitiveDirichletLZerosOnLine)
    (hW : Shares.Witness) : Result := preliminary h translation hW

end NinthRoot
#print axioms AdjacentPair.Projective.Stage.saving
#print axioms NinthRoot.translation
#print axioms NinthRoot.from_grh_and_witness
