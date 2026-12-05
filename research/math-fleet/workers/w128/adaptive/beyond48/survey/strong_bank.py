"""Try the complementary 44+46 partition using all checked widths at most 32."""
from pathlib import Path
from collections import Counter
import argparse,gzip,json,sys,time
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parents[1]))
import bench
from warm import Solver
bounds=dict(json.loads((D.parents[2]/'smallbank/verified31.json').read_text())['rows'])
bounds[32]=18
def strong(n,typ):
    return {i:v for i,v in bounds.items() if i<n and (i==4 or bounds.get(i-1)==v or (i in (26,29,32))) and i>=4}
bench.bounds=strong
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('n',type=int);p.add_argument('b',type=int);p.add_argument('--limit',type=int,default=24000);p.add_argument('--plus45',action='store_true');a=p.parse_args()
    if a.plus45:bounds[45]=24
    if a.plus45:
        original=bench.bounds
        bench.bounds=lambda n,t:original(n,t)|({45:24} if n>45 else {})
    s=Solver(a.n,a.b,'strong',a.limit);start=time.monotonic()
    try:t=s.visit(0,0)
    except TimeoutError:t=None
    name=f'strong-{a.n}-{a.b}'+('-with45' if a.plus45 else '')
    out={'n':a.n,'bound':a.b,'premises':bench.bounds(a.n,'strong'),'checked_tree_numerically':t is not None,'stats':s.stats,'seconds':time.monotonic()-start}
    print(out,flush=True)
    (D/(name+'.json')).write_text(json.dumps(out,indent=2)+'\n')
    if t is not None:(D/(name+'.tree.json.gz')).write_bytes(gzip.compress(json.dumps(t,separators=(',',':')).encode(),mtime=0))
