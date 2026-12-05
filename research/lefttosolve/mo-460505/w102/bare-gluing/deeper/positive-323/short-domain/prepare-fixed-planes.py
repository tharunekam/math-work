"""List the nine-point cosets inside compulsory native vector planes and all translated full Bose planes."""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import argparse,sys
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;sp=spec_from_file_location('g',H/'verify-nonvector-fragments.py');g=module_from_spec(sp);sp.loader.exec_module(g)
def main():
 p=argparse.ArgumentParser();p.add_argument('--output',required=True,type=Path);a=p.parse_args();D=g.relations.geometry(g.load(H/'direct-census.json')['sample_record'])
 base={}
 for x,t in D.items():
  if not t:continue
  U=tuple(sorted({g.add(i,j) for i in (0,x,g.neg[x]) for j in (0,t,g.neg[t])}));g.check(len(U)==9,'bad vector support')
  base.setdefault(U,(x,t))
 groups=[]
 for U,(x,t) in sorted(base.items()):
  seen=set()
  for s in range(2187):
   if s in seen:continue
   points=sorted(g.add(s,v) for v in U);seen.update(points);groups.append([x,t,s,points])
 P=sorted(g.direct([0,1,3],D));g.check(len(P)==27,'invalid full Bose plane');seen=set()
 for s in range(2187):
  pts=tuple(sorted(g.add(s,v)for v in P))
  if pts not in seen:groups.append([-1,-1,s,pts]);seen.add(pts)
 with a.output.open('w') as f:
  f.write(str(len(groups))+'\n')
  for x,t,s,pts in groups:f.write(' '.join(map(str,[x,t,s,len(pts),*pts]))+'\n')
 print('fixed geometric supports',len(groups)-len(seen),'complete planes',len(seen))
if __name__=='__main__':main()
