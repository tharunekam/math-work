"""Certify the four inner endpoint-color subcases of the canonical asymmetric W386 H2."""
from pathlib import Path
from itertools import product
from hashlib import sha256
from collections import defaultdict
import json,gzip,sys
Q=Path(__file__).resolve().parent;OUT=Q/'h2-endpoints';OUT.mkdir(exist_ok=True)
from lex import CERT
from central_search import formula,SPLIT,exact_source
from geometric_cnf import instance
import lex_certify as cert

def scenario(key):
 signs=tuple(c=='T' for c in key[-2:]);assert len(signs)==2 and key.startswith('H2-') and key[-2:]==''.join('T' if t else 'F' for t in signs)
 original,vs,previous,_=formula(SPLIT,2)
 pts=((0,1,2),(13,14,15));units=original+tuple((*p,s) for p,s in zip(pts,signs))
 variables,rows=instance(units);assert variables==vs and rows[:-2]==previous
 raw=('p cnf %d %d\n'%(len(variables),len(rows))+''.join(' '.join(map(str,c))+' 0\n' for _,c in rows)).encode()
 return units,variables,rows,raw

def best():
 record=json.loads((CERT/'inner-signs.json').read_text());pairs=defaultdict(dict)
 for r in record:
  if r['case']==2 and r['exit']==20:pairs[tuple(r['triple']),tuple(r['mirror'])][tuple(r['signs'])]=r['conflicts']
 signs=set(product((False,True),repeat=2));good={p:d for p,d in pairs.items() if set(d)==signs}
 x=min(good,key=lambda p:(max(good[p].values()),sum(good[p].values())))
 assert x==((0,1,2),(13,14,15));return x,good[x]

def main(key):
 pts,prior=best();u,vs,r,d=scenario(key);cert.Q=OUT;cert.build=lambda m:(scenario(m)[3],2)
 cert.certify(key);path=OUT/(key+'-cert.json');rec=json.loads(path.read_text());rec['canonical_parent']=SPLIT;rec['registered_node']='Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2';rec['units']=u;rec['endpoint_signs']=u[-2][-1],u[-1][-1];rec['screen_conflicts']=prior[tuple(rec['endpoint_signs'])];rec['original_region_under_registered_parent']=True;rec['used_extra']=None;rec['used_endpoint_unit_ids']=[]
 base=len(r)
 with gzip.open(OUT/(key+'.lrat.gz'),'rt') as f:
  for line in f:
   a=list(map(int,line.split()));sep=a.index(0);rec['used_endpoint_unit_ids']+= [j for j in a[sep+1:-1] if j in (base-1,base)]
 rec['used_endpoint_unit_ids']=sorted(set(rec['used_endpoint_unit_ids']));rec.pop('used_extra');path.write_text(json.dumps(rec,indent=2)+'\n')
if __name__=='__main__':main(sys.argv[1])

