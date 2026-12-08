module
prelude
public import HeaderFixed
public import WitegPruneRow5849
public import WitegPruneRow7873
@[expose] public section
namespace WitegHeaderCases
open WitegPruneArithmetic
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem fixed_5849 : WitegPruneRow5849.cfg.baseTail.eqv (runtimeFixedPrice WitegPruneRow5849.cfg) = true ∧
    (runtimeConfig WitegPruneRow5849.cfg).valid = true := by decide +kernel

theorem fixed_7873 : WitegPruneRow7873.cfg.baseTail.eqv (runtimeFixedPrice WitegPruneRow7873.cfg) = true ∧
    (runtimeConfig WitegPruneRow7873.cfg).valid = true := by decide +kernel

#print axioms fixed_5849
#print axioms fixed_7873
end WitegHeaderCases
