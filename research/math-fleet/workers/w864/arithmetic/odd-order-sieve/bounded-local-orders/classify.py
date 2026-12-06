"""Enumerate every subset at a fixed bound on the local orders, then replay full moduli."""
from itertools import combinations
from math import gcd, isqrt, prod, lcm
from pathlib import Path
import argparse, json, subprocess

def eligible(top,path):
    tables={}
    for name in ["inverse-700","inverse-700-completion"]:
        tables.update(json.loads((path.parent.parent/name/"components.json").read_text()))
    values=[]
    for e in range(1,top+1):
        if gcd(e,6)>1:continue
        for p in map(int,tables[str(e)]):
            if p%24==1 and e%p:
                assert pow(3,e,p)==1 and all(pow(3,j,p)!=1 for j in range(1,e) if e%j==0)
                values.append((e,p))
    assert len({p for _,p in values})==len(values)
    return values

def enumerate_all(rows,top,solver):
    data=f"{len(rows)} {top}\n"+"".join(f"{e} {q}\n" for e,q in rows)
    output=subprocess.run([solver],input=data,text=True,capture_output=True,check=True)
    masks=list(map(int,output.stdout.split()))
    assert len(set(masks))==len(masks)
    result=[]
    for mask in masks:
        chosen=[(e,q) for j,(e,q) in enumerate(rows) if (mask>>j)&1]
        N=2*prod(q for e,q in chosen)
        assert (N-1)%lcm(*(e for e,q in chosen))==0 and pow(3,N-1,N)==1
        k=isqrt(isqrt(N-1))
        result.append((N,k,k**4==N-1))
    return sorted(result)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("bound",type=int); parser.add_argument("solver");parser.add_argument("--alternate",action="store_true")
    a=parser.parse_args(); here=Path(__file__).resolve().parent
    rows=eligible(a.bound,here)
    # Alternating the order of primes changes every meet-in-the-middle partition.
    if a.alternate:rows.sort(key=lambda r:(r[0]//20,-(r[1]%1009),r[0]),reverse=True)
    else:rows.sort(reverse=True)
    result=enumerate_all(rows,a.bound,a.solver)
    print(json.dumps({"maxLocalOrder":a.bound,"eligiblePrimes":len(rows),"allSubsets":str(2**len(rows)),"passingModuli":[str(v) for v,k,b in result],"floorFourthRoots":[str(k) for v,k,b in result],"fourthPowerWitnesses":[str(k) for v,k,b in result if b],"originalRootVerdict":None},indent=2))

if __name__=="__main__":main()
