"""Verify integral basis change against exact Mordell-Weil group image strings in Brave output."""
from pathlib import Path
import json
import sympy as sp
D=Path(__file__).resolve().parents[1]/'magma-brave'
s=(D/'jacobian-full-basis.txt').read_text()
assert 'FLAGS true true' in s and 'DECOMPOSITION [ 0, 0, 0, 0 ]' in s and 'INDEX 1' in s and 'Magma V2.30-1' in s
from re import findall
rows=findall(r'(?m)^  - generic: (A\.[^\n]+)$',s);assert len(rows)==4
a=sp.symbols('a1:5')
def cv(t):
 for i in range(1,5):t=t.replace('A.'+str(i),'a'+str(i))
 return [int(sp.sympify(t.rstrip(',')).coeff(z))for z in a]
M=sp.Matrix(list(map(cv,rows)));assert abs(M.det())==1 and M.inv()*M==sp.eye(4)
print(json.dumps(dict(full_group_free_rank=4,torsion_order=1,group_proved=True,controls_as_rows=[[int(x)for x in r]for r in M.tolist()],determinant=int(M.det()),index=1,arch_height_index_multiplier=1),indent=2))
