"""Exact replay of all available independent-subset LP dual covers.
Uses the published lower-order Turan numbers as explicit mathematical
premises and ordinary Python integer arithmetic. No LP solver is loaded."""
import itertools,json,hashlib,sys
from pathlib import Path
ex=[0,0,0,1,3,7,14,23,36,54,75,102,136,174,220,275,335,405,486]
def replay(i,doc,base):
 assert doc['old_mask']==str(base)
 n=18; D=doc['denominator']; assert isinstance(D,int) and D>0
 vertices=range(n);pairs=list(itertools.combinations(vertices,2))
 ts=[sum(1<<v for v in t) for j,t in enumerate(itertools.combinations(vertices,3)) if base>>j&1]
 assert len(ts)==486
 cost=0;rowCount=0;coverage=[0]*len(pairs)
 for s,u in doc['subset_weights']:
  assert 0<=s<1<<n and 2<=s.bit_count()<=17
  assert isinstance(u,int) and u>=0
  old=sum(t&s==t for t in ts)
  cost+=u*(ex[s.bit_count()+1]-old)
  for k,(a,b) in enumerate(pairs):
   if (s>>a)&(s>>b)&1:coverage[k]+=u
  rowCount+=1
 units=doc['pair_unit_weights'];assert len(units)==153 and all(isinstance(x,int) and x>=0 for x in units)
 cost+=sum(units)
 assert all(z+x>=D for z,x in zip(coverage,units))
 assert doc['upper_numerator']==cost
 return {'row':i,'integer_upper':cost//D,'numerator':cost,'denominator':D,'subset_rows':rowCount}
if __name__=='__main__':
 src=Path('order19-matching.json')
 seeds=json.loads(src.read_text())['rows']
 result=[];certs=[]
 for i in map(int,sys.argv[1:]):
  f=Path(f'e19-subset-{i}.json'); doc=json.loads(f.read_text().removesuffix(r'\n'))
  result.append(replay(i,doc,int(seeds[i]['old_mask'])));certs.append(doc)
 print(json.dumps({'independent_results':result,'certificates':certs},separators=(',',':')))
