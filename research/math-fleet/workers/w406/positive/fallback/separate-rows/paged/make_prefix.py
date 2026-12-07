"""Build a closed original seven-row witness with the entire on-chain lookup table present."""
from pathlib import Path
import sys
p=Path(sys.argv[1])
s=(p/'Paged61.lean').read_text()
imports=['Mathlib.Algebra.Order.BigOperators.Ring.Finset','Mathlib.Data.Nat.Prime.Basic',
         'Mathlib.Data.Finset.Prod','Mathlib.Data.Finset.Powerset','Mathlib.Data.Fintype.Fin',
         'Mathlib.Data.Rat.Cast.Order']
s='module\n'+'\n'.join('public import '+x for x in imports)+'\npublic section\n'+s[s.index('open Finset\n'):]
up=s[:s.index("private def c7 :=")]
for i in range(1,8):
    up += f"private theorem sampleRows{i} : ∀ i<{i}, ok i := row " + ("beginRows" if i==1 else f"sampleRows{i-1}") + f" c{i-1}.down\n"
region=s[s.index('private abbrev attained'):s.index('private theorem n0 :')]
region=region[:region.rfind('set_option maxRecDepth 131072 in')]
assert 'rows2926' in region
up+=region.replace('rows2926','sampleRows7').replace('i<2926','i<7')
for n,idx in enumerate([0,1,2]):
    start=s.index(f'private theorem n{[0,1,3][n]} :')
    end=s.index('\n\n',start)
    up+='\n'+s[start:end].replace('allRows','allRows')+'\n'
up+='''
#print axioms n0
#print axioms n1
#print axioms n3
end
end MathFleet.W406.Outer61Rows
'''
(p/'OriginalRoots.lean').write_text(up)
