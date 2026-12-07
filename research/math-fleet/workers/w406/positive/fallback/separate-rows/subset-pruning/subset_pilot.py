"""Check the new subset scanner on one original priced state and one original terminal."""
import json
from pathlib import Path
import sys
root=Path(sys.argv[1])
s=(root/'Subset61.lean').read_text()
pilot=(root/'PricePilotStructural.lean').read_text()
imports=pilot[:pilot.index('open Finset\n')]
s=imports+s[s.index('open Finset\n'):]
records=json.loads((root/'joint-table.json').read_text())['rows']
start=s.index('private def recordPage0')
end=s.index('private def decode (i',start)
s=s[:start]+'private def record (i : Nat) : Nat := if i=0 then '+records[0]+' else if i=1 then '+records[6]+' else 0\n'+s[end:]
s=s[:s.index('private def c2 :=')]+'''private theorem rows2 : ∀ i<2, ok i :=
  row (row beginRows c0.down) c1.down

'''+s[s.index('private abbrev attained'):s.index('private theorem n0 :')].replace('rows2926','rows2').replace('i<2926','i<2').rsplit('set_option maxRecDepth 131072 in',1)[0]+'''#print axioms covered_scan
#print axioms specials_ok
#print axioms prices_ok
#print axioms edges_ok
#print axioms allRows
end
end MathFleet.W406.Outer61Rows
'''
(root/'SubsetPilot.lean').write_text(s)
