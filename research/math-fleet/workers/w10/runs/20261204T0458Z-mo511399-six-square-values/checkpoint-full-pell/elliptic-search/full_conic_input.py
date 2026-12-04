from pathlib import Path
import sys
from full_conic_pilot import Prime,classes
p=int(sys.argv[1]);x=Prime(p);keys=list(x.facs.keys());L=list(classes())
def line(v):
 n=v.degree()+1
 return ' '.join(map(str,[n]+[int(v.get((i,),0)) for i in range(n)]))
ls=[f'{p} {x.nonsquare}',line(x.D),line(x.Nv),line(x.Nc),str(len(keys))]+[line(x.facs[t]) for t in keys]+[str(len(L))]
ls+=[' '.join(str(sum(1<<keys.index(s) for s in t)) for t in l) for l in L]
Path(__file__).with_name(f'full-conic-input-{p}.txt').write_text('\n'.join(ls)+'\n')
