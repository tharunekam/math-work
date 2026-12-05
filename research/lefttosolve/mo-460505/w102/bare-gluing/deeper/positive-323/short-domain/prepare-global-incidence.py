"""Build positive and negative input witnesses for the symmetric bare incidence calculation."""
import argparse
from base64 import b64decode
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
import sys
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent
sp=spec_from_file_location('kernel',H/'pencil-closure.py');c=module_from_spec(sp);sp.loader.exec_module(c)
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--input',type=Path,required=True);a=p.parse_args()
 R,D,ns,prior,P,A,Q,B=c.roots();ns.add(443)
 with a.input.open('w') as fp:
  def put(*xs):fp.write(' '.join(map(str,xs))+'\n')
  put(len(R),len(P),len(D));put(*(v for k in sorted(D) for v in (k,D[k])))
  for p in P:
   C=p['nontrivial_components'];put(*p['line'],len(C))
   for group in C:put(len(group),*group)
  for idx,(_,F,_) in enumerate(R):
   E=c.root_forbidden(F,ns,D,Q,B)
   put(len(F),*F);put(len(E),*sorted(E));put(len(A[idx]),*(v for entry in A[idx] for v in entry))
 print('serialized',len(R),'rooted fragments',len(P),'pencils',a.input.stat().st_size,'bytes')
if __name__=='__main__':main()
