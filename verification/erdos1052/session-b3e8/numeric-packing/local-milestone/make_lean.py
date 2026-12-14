#!/usr/bin/env python3
"""Emit literal equality obligations; execution and kernel replay are separate."""
import json
from pathlib import Path

root = Path(__file__).resolve().parent
plan = json.loads((root/'plan-512.json').read_text())
header = ('import Init\n\n/-! Exact natural-number certificate representation.\n'
          'Session sess-20261214-0606-b3e8. Original certificates retain their authorship.\n'
          'The decoder uses only natural-number arithmetic and structural recursion. -/\n\n'
          'set_option autoImplicit false\nset_option maxRecDepth 100000\n'
          'set_option maxHeartbeats 0\n\nnamespace E1052H3B3e8.NumericPacking\n\n')
source = header+plan['helper']+'\nend E1052H3B3e8.NumericPacking\n'
(root/'NumericPackingB3e8.lean').write_text(source)
contracts = ('import NumericPackingB3e8\n\n/-! All 922 independently literal certificate identities. -/\n\n'
             'set_option autoImplicit false\nset_option maxRecDepth 100000\n'
             'set_option maxHeartbeats 0\n\nnamespace E1052H3B3e8.NumericPacking.Contracts\n'
             'open E1052H3B3e8.NumericPacking\n\n')
for i, row in enumerate(plan['rows']):
    contracts += f'theorem original_{i:03d} : {row["chosen"]} = {row["original"]} := by rfl\n'
contracts += '\n'+''.join(f'#print axioms original_{i:03d}\n' for i in range(len(plan['rows'])))
contracts += '\nend E1052H3B3e8.NumericPacking.Contracts\n'
(root/'NumericPackingContractsB3e8.lean').write_text(contracts)
print(json.dumps({'helper_bytes':len(source.encode()),'contract_bytes':len(contracts.encode()),
                  'literal_contracts':len(plan['rows']),'Lean_verdict':'not yet run'}))
