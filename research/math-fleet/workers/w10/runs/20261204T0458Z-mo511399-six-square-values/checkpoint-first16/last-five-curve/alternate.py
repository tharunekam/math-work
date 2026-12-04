"""Verify one triple with every choice of the singled-out linear factor."""
import json,sys
from pathlib import Path
from math import isqrt
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'elliptic-search'))
from cf_hybrid import scan
A=[1,119191,1183924204]
expected=[9932,18704,39729,189881,222743219182025507229956]
for i in (1,0):
 a,b=[X for j,X in enumerate(A) if j!=i];c=A[i]
 r=scan(a,b,c,expected,120);assert r['all_positive']==expected,r
 out=root/f'alternate-singled-{c}.json';out.write_text(json.dumps(r,separators=(',',':'))+'\n')
 print('pair',a,b,'singled',c,'classes',r['num_k'],'locally excluded',r['local_excluded'],'Pell pairs',sum(d[2] for d in r['classes']),'solutions',r['all_positive'],flush=True)
