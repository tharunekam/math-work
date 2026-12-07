"""Recover all six intrinsic-copy polynomials from the word presentations and compare raw bit-graph counts."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from sympy import Rational, Symbol, expand, factor, factorial, prod
from verify_partial_exterior_words import base_obstructions, graph
from verify_original_circular_domains import induces_isomorphism
from verify_original_circular_spectrum import groetzsch_rows
from verify_all_index_exterior import rows

BASE=Path(__file__).resolve().parent
def encoded(w,e):
 return [sum(1<<v for v in n)for n in graph(w,e)]
def induced(g,domain):
 s=[v for v in range(len(g))if domain>>v&1]
 return [sum(1<<k for k,w in enumerate(s)if w in g[v])for v in s]
def run():
 models=[induced(rows(2),m)for m in (2037,2041)]+[encoded((0,2,1,0,2,1,0),85),
   encoded((0,2,1,0,2,1),117),groetzsch_rows(),encoded((0,2,1,0,2),127)]
 coeff=Counter()
 for ordinary in (False,True):
  for word,e in base_obstructions(ordinary):
   G=encoded(word,e);mask=(1<<len(G))-1
   match=[k for k,H in enumerate(models) if len(H)==len(G) and induces_isomorphism(G,mask,H,mask) is not None]
   assert len(match)==1
   k=len(word);mandatory=sum(b<=a for a,b in zip(word,word[1:]))+int(word[-1]==2)
   coeff[match[0],k,k-1-mandatory]+=1
 x=Symbol('i')
 polynomials=[
  x*(x-1)*(x+1)*(3*x+20)/12,
  x*(x-1)*(3*x**3+8*x**2+63*x-2)/60,
  x*(x-4)*(x-3)*(x-2)*(x-1)*(x+1)*(3*x-1)/2520,
  x*(x-3)*(x-2)**2*(x-1)*(x+1)/120,
  x*(x-1)*(x+1)*(3*x+2)/12,
  x*(x-3)*(x-2)*(x-1)*(x+1)/20]
 direct=json.loads((BASE/'partial-obstructions-direct-replay.json').read_bytes())
 for j,p in enumerate(polynomials):
  raw=sum(m*prod(x+h-u for u in range(k))/factorial(k) for (c,k,h),m in coeff.items() if c==j)
  assert expand(raw-p)==0
  for row in direct['checks']:assert int(p.subs(x,row['index']))==row['induced_copies'][j]
 return dict(model_order=direct['order_of_models'],polynomials=[str(p)for p in polynomials],
             coefficient_rows=[list(key)+[v]for key,v in sorted(coeff.items())],
             physical_replay_sha256=sha256((BASE/'partial-obstructions-direct-replay.json').read_bytes()).hexdigest(),
             compared_all_masks=sum(row['all_supports']for row in direct['checks']),
             direct_physical_subsets=sum(row['physical_subsets_tested']for row in direct['checks']),
             exact_physical_graph_comparisons=sum(row['exact_induced_comparisons']for row in direct['checks']))
if __name__=='__main__': print(json.dumps(run(),indent=2))
