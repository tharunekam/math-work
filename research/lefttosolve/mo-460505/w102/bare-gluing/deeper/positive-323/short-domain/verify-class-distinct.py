"""Validate every individual candidate class excluded by intersection with a fixed geometry plane."""
from array import array
from importlib.util import spec_from_file_location,module_from_spec
from hashlib import sha256
from pathlib import Path
import argparse,sys
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent
sp=spec_from_file_location('period',H/'verify-class-periods.py');p=module_from_spec(sp);sp.loader.exec_module(p)
g=p.g;N=2187
def main():
 parser=argparse.ArgumentParser(description=__doc__)
 for name in ('groups','initial','subsets','steps','expected'):parser.add_argument('--'+name,type=Path,required=True)
 a=parser.parse_args();raw=a.groups.read_bytes();g.check(sha256(raw).hexdigest()=='ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93','unverified groups')
 K=array('I');K.frombytes(raw)
 if sys.byteorder!='little':K.byteswap()
 state=bytearray(a.initial.read_bytes());D,ns,nonlinear=p.geometry()
 full=g.direct([0,1,3],D);g.check(len(full)==27,'invalid full Bose plane')
 lines=a.subsets.read_text().splitlines();sheets=[]
 for line in lines[1:]:
  u,t,s,count,*xs=map(int,line.split())
  if u<0:target={g.add(x,s) for x in full}
  else:
   g.check(D[u]==t and t!=0,'wrong defining Steiner line')
   target={g.add(s,g.add(i,j)) for i in (0,u,g.neg[u]) for j in (0,t,g.neg[t])}
  g.check(len(xs)==count==len(target) and set(xs)==target,'wrong known subplane coset')
  sheets.append((u,target))
 g.check(len(sheets)==int(lines[0])==9477,'invalid subset archive')
 steps=a.steps.read_text().splitlines();rows={}
 for line in steps:
  c,f,s,k,*T=map(int,line.split());g.check(f!=2 and state[c]==0 and k==len(set(T))==len(T) and k in (3,4),'invalid class record')
  if f not in rows:rows[f]={x for x in range(N) if state[K[f*N+x]]==1}
  F=rows[f];u,Y=sheets[s]
  if u<0:g.check(bool(F-Y),'whole Bose plane not distinguished')
  else:g.check(g.rank_lower_bound(sorted(F)),'nonvector premise failed')
  g.check(set(T)<=Y and all(x in F or K[f*N+x]==c for x in T) and any(K[f*N+x]==c for x in T),'candidate does not require the common points')
  g.check(k==4 or nonlinear(T),'three common points might be a line')
  state[c]=2
 out=bytes(state[v] for v in K);g.check(out==a.expected.read_bytes(),'wrong incidence table');print('Verified',len(steps),'conditional distinct-plane obstructions,',out.count(2),'outside cells. SHA256',sha256(out).hexdigest())
if __name__=='__main__':main()
