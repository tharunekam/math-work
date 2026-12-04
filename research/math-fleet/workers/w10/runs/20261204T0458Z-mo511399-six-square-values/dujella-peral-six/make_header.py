from specialization import *
from pathlib import Path
import json
def matrix(a):return '{'+','.join(matrix(v) if isinstance(v,list) else str(v) for v in a)+'}'
def coeffs(p):return [int(p.nth(i))for i in range(5)]
allpolys=[coeffs(p) for p in rs]+[coeffs(integer(x))for ch in charts for x in ch]
r=json.loads((D/'specialization.json').read_text())
bounds=[[x['P_plus_Q_bound'] for x in c['branches']] for c in r['rows']]
assert max(sum(map(abs,row)) for row in allpolys)*max(map(max,bounds))**4<2**126
(D/'polys.hpp').write_text('const long polys[11][5]='+matrix(allpolys)+';\nconst int bounds[16][3]='+matrix(bounds)+';\n')
