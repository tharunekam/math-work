"""Validate every archived small prime divisor against the exact quotient."""
import argparse, json
from pathlib import Path
from math import gcd
from sympy import isprime


def verify(path):
    lines=path.read_text().splitlines()
    header=dict((k,int(v)) for k,v in (s.split("=") for s in lines[0].split()))
    summary=dict((k,int(v)) for k,v in (s.split("=") for s in lines[-1].split()))
    f,c,d,start,period,tmax,pmax=[header[k] for k in ["F","C","d","L0","period","tmax","sieve"]]
    assert f==d+10 and pow(10,period,d)==1
    assert (10*c*pow(10,start,d)+1)%d==0
    covered=0;survivors=[]
    for i,row in enumerate(lines[1:-1]):
        t,p=map(int,row.split())
        assert i==t and t<=tmax
        if not p:
            survivors.append(t)
            continue
        assert p<=pmax and gcd(p,d)==1 and isprime(p)
        length=start+t*period
        assert (10*c*pow(10,length,d*p)+1)%(d*p)==0
        assert length>len(str(d*p)) and pow(10,length,d*p)<d*p
        covered+=1
    assert tmax+1==len(lines)-2 and covered==summary['covered'] and len(survivors)==summary['survivors']
    return {"prefix":f,"covered":covered,"unresolved":len(survivors),"earliest_unresolved_t":survivors[:12],
            "maximum_t":tmax,"maximum_trial_factor":pmax}
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("files",nargs="+",type=Path)
    args=ap.parse_args();print(json.dumps([verify(p) for p in args.files],sort_keys=True))
