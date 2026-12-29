import Final
import Erasure.Remarks
import Erasure.Steps

/-! The theorems, the refuted controls, the statements outside the proof of the theorems, and the axioms they use. -/
open ErasureStatement

#check (RandomErasures.verifiedMain : RandomErasures.main)
#check (RandomErasures.verifiedPredictions : RandomErasures.mainPredictions)
#check (RandomErasures.verifiedConjecture : RandomErasures.conjecture)
#check (RandomErasures.verifiedCorollary : RandomErasures.corollary)
#check (RandomErasures.verifiedFlips : RandomErasures.corollaryFlips)
#check (RandomErasures.not_withoutBalance : ¬ RandomErasures.withoutBalance)
#check (balanced_family : balancedFamily (1 / 40000))
#check (balanced_mean : balancedMean (1 / 40000))
#check (refined_NICD : refinedNICD (1 / 40000))
#check (odd_family : oddFamily (1 / 5000))
#check (odd_mean : oddMean (1 / 5000))
#check (halfspaces : halfspaceBound (1 - 1 / 2500))
#check @not_unbalancedMean
#check not_oddMean_large
#check @RandomErasures.le_value
#check @RandomErasures.best_right
#check @RandomErasures.value_const
#check @RandomErasures.const_large
#check @RandomErasures.supremum
#check @RandomErasures.value_dictator
#check @RandomErasures.dictator_half
#check @RandomErasures.dictator_large
#print axioms RandomErasures.verifiedMain
#print axioms RandomErasures.verifiedPredictions
#print axioms RandomErasures.verifiedConjecture
#print axioms RandomErasures.verifiedCorollary
#print axioms RandomErasures.verifiedFlips
#print axioms RandomErasures.not_withoutBalance
#print axioms balanced_family
#print axioms balanced_mean
#print axioms refined_NICD
#print axioms odd_family
#print axioms odd_mean
#print axioms halfspaces
#print axioms not_unbalancedMean
#print axioms not_oddMean_large
#print axioms RandomErasures.le_value
#print axioms RandomErasures.best_right
#print axioms RandomErasures.value_const
#print axioms RandomErasures.const_large
#print axioms RandomErasures.supremum
#print axioms RandomErasures.value_dictator
#print axioms RandomErasures.dictator_half
#print axioms RandomErasures.dictator_large
#print axioms Halfspace.Erasure.G_series
#print axioms Halfspace.Erasure.EI_dev_eq
#print axioms Halfspace.Erasure.prob_zero
#print axioms Halfspace.Erasure.prob_small
#print axioms Halfspace.Erasure.Setup.identity_eq
#print axioms Halfspace.Erasure.Scalar.scalarProduct_strong
#print axioms Halfspace.Noise.SteinTest.third_le
