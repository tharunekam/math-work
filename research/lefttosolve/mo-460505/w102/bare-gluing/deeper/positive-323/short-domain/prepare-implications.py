"""Export complete native triple and nonshort affine triple families used for bare plane implications."""
from importlib.util import spec_from_file_location,module_from_spec
from itertools import combinations
from pathlib import Path
import argparse,sys
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
sp=spec_from_file_location('geometry',here/'verify-nonvector-fragments.py');g=module_from_spec(sp);sp.loader.exec_module(g)
def main():
 p=argparse.ArgumentParser();p.add_argument('--output',type=Path,required=True);a=p.parse_args()
 D=g.relations.geometry(g.load(here/'direct-census.json')['sample_record']);ns=set(g.load(here/'nonvector-forbidden-sums.json')['nonshort_inputs_including_native_arms'])|{443,326,1058}
 lines=set()
 for x in range(2187):
  for d,t in D.items():
   y=g.add(x,d);z=g.sub(t,g.add(x,y));lines.add(tuple(sorted([x,y,z])))
 affine=set()
 for d in ns:
  for x in range(2187):affine.add(tuple(sorted([x,g.add(x,d),g.sub(x,d)])))
 if lines&affine:raise ValueError('known nonshort affine triple also a native line')
 with a.output.open('w') as f:
  f.write(f'{len(lines)} {len(affine)}\n')
  for family in (lines,affine):
   for triple in sorted(family):f.write(' '.join(map(str,triple))+'\n')
 print('pinning',len(lines),'Steiner lines and',len(affine),'noncollinear affine triples from',len(ns),'known nonshort directions')
if __name__=='__main__':main()
