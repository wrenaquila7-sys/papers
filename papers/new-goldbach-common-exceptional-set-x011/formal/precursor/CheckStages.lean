import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.OrdClose
import AllFailures
import PrefixOfGRH

#print axioms AdjacentPair.Ord.arithmetic_O2
#print axioms AdjacentPair.Ord.arithmetic_O5
#print axioms AdjacentPair.Ord.ordinary_of_twist
#print axioms AdjacentPair.Ord.dyadic_box_bound_le
#print axioms FrontierTwist.primitive_twisted_vonMangoldt_bound

namespace NinthRoot
open AdjacentPair

theorem preliminary (h : PrimitiveDirichletLZerosOnLine) (hL : Long.Translation)
    (hW : Shares.Witness) : Result := by
  obtain ⟨_, hk, ht⟩ := prefix_of_grh h
  exact from_ordinary (Ord.ordinary_of_twist hk ht hL hW)

end NinthRoot
#print axioms NinthRoot.preliminary
