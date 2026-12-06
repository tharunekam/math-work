"""Replay a minimum-degree sparse-half certificate using only rational arithmetic."""
import argparse
import json
from fractions import Fraction as F
from math import lcm
from pathlib import Path
from vega_degree_vertices import degree_vertices


def original_rows(i):
    c=3*i-1
    rows=[0]*(c+8)
    def join(a,b):
        rows[a]|=1<<b;rows[b]|=1<<a
    for v in range(c):
        for gap in range(i,2*i):join(v,(v+gap)%c)
        join(v,c+v//i);join(v,c+3+v//i)
    for j in range(6):
        join(c+j,c+(j+1)%6);join(c+j,c+6+(j%2))
    join(c+6,c+7)
    return rows


def maximum_control(rows,vs,W,mixture):
    dens=[lcm(*(v.denominator for v in w)) for w in W]
    cap=[[int(2*d*x) for x in w] for w,d in zip(W,dens)]
    n=len(vs)
    adj=[[u for u,a in enumerate(vs) if (rows[b]>>a)&1] for b in vs]
    nums=[[0]*len(W) for w in W]
    for num,order in mixture:
        assert isinstance(num,int) and num>0 and sorted(order)==list(range(n))
        ys=[]
        for d,c in zip(dens,cap):
            y=[0]*n
            remaining=d
            for j in order:
                y[j]=min(c[j],remaining);remaining-=y[j]
            assert remaining==0 and sum(y)==d
            ys.append(y)
        for j,y in enumerate(ys):
            degrees=[sum(y[v] for v in neighbors) for neighbors in adj]
            for l in range(j+1):nums[j][l]+=num*sum(a*b for a,b in zip(degrees,ys[l]))
    N=sum(n for n,_ in mixture)
    return max(F(nums[j][l],8*N*dens[j]*dens[l]) for j in range(len(W)) for l in range(j+1))


def replay(packet):
    t=F(packet["threshold"])
    cases={(c["index"],tuple(c["missing"])):c["mixture"] for c in packet["cases"]}
    seen=set();out=[]
    first=packet.get("first_index",3)
    last=packet.get("last_index")
    assert isinstance(first,int) and first>=2
    assert (last is None and t>F(1,3)) or (isinstance(last,int) and last>=first)
    i=first
    while F(9*i-8,3*(9*i-8)-1)>=t and (last is None or i<=last):
        rows=original_rows(i);n=len(rows)
        for mu in range(2):
            for nu in range(2):
                r=9*i-6-mu-nu;threshold_max=F(r,3*r-1)
                if threshold_max<t:continue
                deleted=tuple(sorted(([n-1] if mu else [])+([2*i-1] if nu else [])))
                vs=[v for v in range(n) if v not in deleted]
                w,actual=degree_vertices(rows,vs,t)
                assert actual==threshold_max and w
                key=i,deleted
                bound=maximum_control(rows,vs,w,cases[key])
                assert bound<=F(1,50),(key,bound)
                seen.add(key)
                out.append({"index":i,"deleted":list(deleted),"vertices":len(w),
                    "mixed_tests":len(w)*(len(w)+1)//2,"orders":len(cases[key]),
                    "max_unordered_control":str(bound)})
        i+=1
    assert seen==set(cases)
    return {"threshold":str(t),**({"first_uniformly_excluded_index":i} if last is None else {"first_index":first,"last_index":last}),
        "total_mixed_tests":sum(x["mixed_tests"] for x in out),"positive_variants":out}

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet",type=Path)
    args=parser.parse_args()
    print(json.dumps(replay(json.loads(args.packet.read_bytes())),sort_keys=True))

if __name__=="__main__":main()
