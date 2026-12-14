"""Build one exact rational full-alpha D0 leaf near a balanced pentagon.

This is a conditional polynomial certificate, not the full donor theorem.
"""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
import sys,json,time
from pathlib import Path
import numpy as np
from fractions import Fraction as F

SRC=Path('/workspace/scratch/e2a002fcc624/d0-audit/search.py')
sys.path.insert(0,str(SRC.parent))
sys.argv=[str(SRC),'--mask','16383','--heavy','0,1,2,3,4,5,6,7','--alpha','2/5','--output','unused.json']
source=SRC.read_text().split('out = tree_search(args.alpha')[0]
ns={}
exec(compile(source,str(SRC),'exec'),ns)
cycle=[0,3,6,10,11]
outside=np.array([int(i not in cycle) for i in range(14)])
e=ns['Engine'](F(2,5))
e.add(-outside,-F(1,10))
eye=np.eye(14,dtype=int)
lo=[e.opt(row) for row in eye]
hi=[e.opt(-row) for row in eye]
xs=np.array([v[1] for v in lo+hi])
t=ns['rlt'](e,xs,1000)
print('numeric_bound',None if t is None else t[0],flush=True)
start=time.perf_counter()
cert=ns['exact_rlt'](e,t)
print('exact_result',cert is not None,'seconds',time.perf_counter()-start,flush=True)
if cert is not None:
    packet=dict(kind='conditional-rlt-leaf',alpha='2/5',mask=16383,heavy=list(range(8)),orientation=[],cycle=cycle,
      extra_region={'row':(-outside).tolist(),'lower_bound':'-1/10'},certificate=cert,
      counts=dict(products=len(cert[0]),halves=len(cert[1])))
    out=Path(__file__).with_name('d0-c5-corner-exact.json')
    out.write_text(json.dumps(packet,separators=(',',':'))+'\n')
    print('saved',out,'products',len(cert[0]),'halves',len(cert[1]),flush=True)
