"""Independent exact enumeration of finite root interval membership and MLR."""
from pathlib import Path
from math import comb
from hashlib import sha256
from collections import Counter
import json
def bc(n,k):return comb(n,k) if 0<=k<=n else 0
def main():
    p=Path(__file__).resolve().parents[1]/'root'/'finite_top'
    files=sorted(p.glob('boxes-g*.jsonl'))
    boxes=[json.loads(l) for f in files for l in f.read_text().splitlines()]
    covered=set(); tested=0
    for box in boxes:
        lo=box['n_lo'];hi=box['n_hi'];g=box['g'];k=box['k'];b=2*k-2
        u_lo=[bc(lo-k,u)*bc(k,g-u) for u in range(g+1)]
        v_hi=[bc(b,v)*bc(hi-b,g-v) for v in range(g+1)]
        for n in range(lo,hi+1):
            key=n,g,n-k
            assert key not in covered
            covered.add(key)
            for ref,act in [(u_lo,[bc(n-k,u)*bc(k,g-u) for u in range(g+1)]),(v_hi,[bc(b,v)*bc(n-b,g-v) for v in range(g+1)])]:
                assert all(a==0 or r>0 for a,r in zip(act,ref))
                inds=[i for i,v in enumerate(ref) if v]
                assert all(act[i]*ref[j]<=act[j]*ref[i] for i,j in zip(inds,inds[1:]))
                tested+=1
    necessary={(n,g,s) for n in range(40,229) for g in range(2,min(39,n)+1) for s in range(n) if (2*n-2-2*s)//n==0 and 34*(s-1)<31*(n-1)}
    assert covered==necessary
    print(json.dumps(dict(boxes=len(boxes),triples=len(covered),exact_marginal_likelihood_test_vectors=tested,box_hashes={f.name:sha256(f.read_bytes()).hexdigest() for f in files}),indent=2))
if __name__=='__main__':main()
