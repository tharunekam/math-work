"""Prove shared state routing while sieve arguments remain symbolic."""
from pathlib import Path
import json,re
p=Path(__file__).resolve().parent
info=json.loads((p/'ScalarQuick.json').read_text());ng=len(info['groups'])
ns='W844MiddleSlice4_1.ScalarRows';hdr='module\npublic import ScalarRows\n\n@[expose] public section\nnamespace '+ns+'\nopen ScalarBlockChain W844Large4\n'
vs=' '.join(f'v{i}' for i in range(ng));args='\n'.join(f'    (h{i} : Gate S A {i} v{i})' for i in range(ng));total='0'
for i in reversed(range(ng)):total=f'v{i} + ({total})'
plan='['+','.join(f'(p{i},v{i})' for i in range(ng))+']'
ps='⟨'+', '.join('h'+str(i) for i in range(ng))+', trivial⟩'
decl=f'''set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem rowTotals (S A : Nat) ({vs} : Int)
{args} : raw S A = {total} := by
  exact collect 30110134441897 31110 A S PLm NLm (origin S) {plan} {ps}
'''
(p/'SymbolicScalarRouting.lean').write_text(hdr+decl+'end '+ns+'\n#print axioms '+ns+'.rowTotals\n')
for j,row in enumerate(info['rows']):
 S,A,values,total=row['S'],row['A'],row['values'],row['sum']
 hyps='\n'.join(f'    (h{i} : Gate {S} {A} {i} ({v}))' for i,v in enumerate(values))
 rhs=' '.join(f'({v})' for v in values)
 hs=' '.join(f'h{i}' for i in range(ng))
 file=f'ScalarCompactGlue{j}'
 (p/(file+'.lean')).write_text(hdr.replace('public import ScalarRows','public import SymbolicScalarRouting')+f'theorem fromScalar{j}\n{hyps} : raw {S} {A} = ({total} : Int) :=\n  rowTotals {S} {A} {rhs} {hs}\nend '+ns+'\n#print axioms '+ns+f'.fromScalar{j}\n')
