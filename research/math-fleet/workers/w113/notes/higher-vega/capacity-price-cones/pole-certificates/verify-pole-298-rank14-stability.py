from pathlib import Path
from fractions import Fraction as F
import gzip
import json
import sys
import numpy as np

source,certs=map(Path,sys.argv[1:])
graph=json.loads((source/'original.json').read_bytes())
V=np.array(graph['V'],dtype=np.int64)
A=np.array([[mask>>j&1 for j in range(16)] for mask in graph['G']],dtype=np.int64)
packet=json.loads(gzip.decompress((certs/'pole-298-final49-equality.json.gz').read_bytes()))
root={'ids':packet['root']['rays'],'policies':packet['root']['policies']}
mins=[]
for region in [root]+packet['refinements']:
    w=V[region['ids']]; W=w.sum(1); R=np.zeros((len(w),len(w)),dtype=np.int64)
    for policy in region['policies']:
        h=np.array(policy,dtype=np.int64)
        assert np.all(h>=0) and np.all(h<=2*w) and np.array_equal(h.sum(1),W)
        term=4*np.outer(W,W)-25*h@A@h.T
        assert np.min(term)>=0
        R+=term
    L=len(region['policies'])
    mins.append(min(F(int(R[i,j])*(1 if i==j else 2),200*L*int(W[i])*int(W[j]))
                    for i,j in zip(*np.nonzero(R>0))))
assert mins[0]==F(1,15000) and min(mins[1:])==F(1,1200)
g=F(3,10**23); t=F(7,10**10);u=F(1,405)
assert 15000*g<t*t and 1200*(g+7*t)<u*u
assert 14*(t+u)+g<F(4,115)==F(1,5)-F(19,115)
print(json.dumps(dict(coefficient_minima=[str(q)for q in mins],rank=14,
                      ambient_TV=str(g),balanced_to_thick_TV='4/115'),indent=2))
