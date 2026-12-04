import Statement
import MobiusStatement
import HadamardObstruction
import ChainPSD
import RepeatedChains
import Assembly
import MobiusEndpoint
import MobiusMultiplicative
import Conclusions
import FullStandalone

#check MO516934.walshSign_unit
#print axioms MO516934.walshSign_unit
#check MO516934.abs_walsh
#print axioms MO516934.abs_walsh
#check MO516934.noCompletion
#print axioms MO516934.noCompletion
#check MO516934.chainPSD_of_band
#print axioms MO516934.chainPSD_of_band
#check MO516934.coefficient_one
#print axioms MO516934.coefficient_one
#check MO516934.coefficient_abs
#print axioms MO516934.coefficient_abs
#check MO516934.coefficient_support
#print axioms MO516934.coefficient_support
#check MO516934.coefficient_chainPSD
#print axioms MO516934.coefficient_chainPSD
#check MO516934.coefficient_noExtension
#print axioms MO516934.coefficient_noExtension
#check MO516934.chainSufficiencyFalse
#print axioms MO516934.chainSufficiencyFalse
#check MO516934.chainPSD_with_repetitions
#print axioms MO516934.chainPSD_with_repetitions
#check MO516934.fullCounterexample
#print axioms MO516934.fullCounterexample
#check MO516934.valuationMoment_psd
#print axioms MO516934.valuationMoment_psd
#check MO516934.valuationMoment_psd_iff
#print axioms MO516934.valuationMoment_psd_iff
#check MO516934.exponentMoment_psd
#print axioms MO516934.exponentMoment_psd
#check MO516934.exponentMoment_restrict
#print axioms MO516934.exponentMoment_restrict
#check MO516934.hasRealMobiusExtension_iff
#print axioms MO516934.hasRealMobiusExtension_iff
#check main
#print axioms main
#check MO516934.mobiusThreshold
#print axioms MO516934.mobiusThreshold
#check MO516934.resolvedConclusions
#print axioms MO516934.resolvedConclusions

example : MO516934.FullChainSufficiencyFalse := MO516934.fullCounterexample
example : MO516934Statement.FullSourceConclusions := MO516934.resolvedConclusions
example : MO516934Statement.FullSourceConclusions := main
