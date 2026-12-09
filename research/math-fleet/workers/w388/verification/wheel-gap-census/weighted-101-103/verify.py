"""Check every branch and integer leaf without the numerical optimizer."""
from itertools import product
from math import isqrt
from pathlib import Path
import hashlib,json,sys
HERE=Path(__file__).resolve().parent
def verify(p):
    case=json.loads((HERE/"lower.json").read_text())[str(p)]
    primes=[n for n in range(3,p+1) if all(n%d for d in range(2,isqrt(n)+1))]
    assert primes==case["odd_primes"]
    labels=case["labels"]; width=case["width"]
    assert [q for q,r in labels]==[2]+primes
    assert all(0<=r<q for q,r in labels)
    assert [i for i in range(width+2) if all(i%q!=r for q,r in labels)]==[0,width+1]
    raw=(HERE/f"weights-{p}.json").read_bytes();cert=json.loads(raw)
    stats={"roots":0,"internal":0,"leaves":0,"maxDepth":0,"coefficientSlots":0,"nonzero":0}
    margins=[]
    def walk(node,sites,allowed,d):
        if isinstance(node,list):
            assert len(node)==len(sites) and all(type(x) is int and x>=0 for x in node)
            cap=0
            for q,opts in allowed.items():
                w=[0]*q
                for j,x in zip(sites,node):w[j%q]+=x
                cap+=max((w[r] for r in opts),default=0)
            margin=sum(node)-cap
            assert margin>0
            margins.append(margin)
            stats["leaves"]+=1;stats["maxDepth"]=max(stats["maxDepth"],d)
            stats["coefficientSlots"]+=len(node);stats["nonzero"]+=sum(x!=0 for x in node)
            return
        assert set(node)=={"p","r","on","off"}
        q,r=node["p"],node["r"];assert q in allowed and r in allowed[q]
        stats["internal"]+=1
        walk(node["on"],[j for j in sites if j%q!=r],{a:v for a,v in allowed.items() if a!=q},d+1)
        rest=dict(allowed);rest[q]=rest[q]-{r};walk(node["off"],sites,rest,d+1)
    keys=set()
    for small in product(range(3),range(5),range(7)):
        key="".join(map(str,small));keys.add(key)
        sites=[j for j in range(1,(width+1)//2+1) if all(j%q!=r for q,r in zip(primes,small))]
        walk(cert[key],sites,{q:set(range(q)) for q in primes[3:]},0);stats["roots"]+=1
    assert keys==set(cert)
    stats.update(sha256=hashlib.sha256(raw).hexdigest(),cutoff=p,width=width,firstImpossible=width+1,minMargin=min(margins),maxMargin=max(margins))
    (HERE/f"verified-{p}.json").write_text(json.dumps(stats,indent=2)+"\n");print("W388_EXACT_FINITE_CUTOFF",json.dumps(stats),flush=True)
if __name__=="__main__": verify(int(sys.argv[1]))
