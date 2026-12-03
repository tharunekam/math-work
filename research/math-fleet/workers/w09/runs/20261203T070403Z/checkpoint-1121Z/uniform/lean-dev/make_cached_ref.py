"""Generate independent reference-degree checks with the verified linear scan."""
from pathlib import Path
from sys import argv,path
root=Path(__file__).resolve().parent.parent
path.insert(0,str(root))
from top_boxes import ref,F
g,d0,d1=map(int,argv[1:4]); N=229
lo=F(114,229);hi=F(3551,3893)
us=ref(g,lo,N);vs=ref(g,2-2*hi-F(2,N),N)
def ar(x):return '#['+','.join(map(str,x))+']'
prefix=f'c{g}_{d0}_{d1}'
out=['import CachedGrid','','namespace MO121687.InfiniteGrid','open MO121687.TopBox','set_option maxHeartbeats 0','set_option maxRecDepth 10000000',
     f'def {prefix}U : Array ℕ := {ar(us)}',f'def {prefix}V : Array ℕ := {ar(vs)}',
     f'theorem {prefix}U_edges : RefOK 229 229 114 {g} (weight {prefix}U) := by decide +kernel',
     f'theorem {prefix}V_edges : RefOK 229 3893 650 {g} (weight {prefix}V) := by decide +kernel']
for d in range(d0,d1+1):
    out.append(f'theorem {prefix}_d{d} : certGap {g} {d} 0 0 {g+1} {g+1} {prefix}U {prefix}V = true := by decide +kernel')
out.append('end MO121687.InfiniteGrid')
(root/f'Infinite{g}D{d0}To{d1}.lean').write_text('\n'.join(out)+'\n')
