"""Check the recovery induction with the original register semantics and path-cost identities at integer weights."""
from pathlib import Path
import sys
d=Path(sys.argv[1])
logical=(d/'LogicalInt.lean').read_text()
context='prelude\nimport MachineAdapter\nimport BlockBudget\nimport Init.Data.List.Nat.Perm\nimport Init.RCases\nimport Init.ByCases\nimport Init.TacticsExtra\n'
context+='namespace OMA.S_mo_515627\n'+logical[logical.index('def pathCost '):logical.index('def Route.endsAt')]+'end OMA.S_mo_515627\n'
context+=logical[logical.index('namespace OMA.TspRecovery',logical.index('end OMA.TspRecovery')):logical.index('private theorem cost_cons_head')]+'end OMA.TspRecovery\n'
swap=Path('turn2/tsp-recovery/stock-source/SwapErase.lean').read_text()
context+=swap[swap.index('namespace OMA.TspRecovery'):]
for n in ('AbstractTrace','RoundChoice','Backward'):
    s=(d/(n+'.lean')).read_text()
    context+=s[s.index('namespace OMA.TspRecovery'):]
(d/'CompactBackward.lean').write_text(context)
