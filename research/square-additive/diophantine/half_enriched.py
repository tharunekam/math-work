"""Add known nonbranch quintic points to the exact two-descent coordinate search."""
import argparse,itertools,json,math,time
from collections import Counter,defaultdict
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from half_classes import canonical,half,square,torsion,registry,vectors

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--base',type=Path,required=True);ap.add_argument('--extra',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);o=ap.parse_args();start=time.monotonic()
    b=json.loads(o.base.read_bytes());pts=defaultdict(set)
    for i,t,score in json.loads(o.extra.read_bytes())['extra_points']:pts[i].add(F(t))
    G=registry([o.base.parent/n for n,h in b['sources']]);T=b['torsion_subsets'];counts=Counter();rank=Counter();increase=Counter();live=[];per=sha256();more=[]
    for i,Q in pts.items():
        g=G[i];C=[x*x for x in g['roots']];r=sorted(g['known']);Q=sorted(Q);A=[half(z,C)[2] for z in r];D0=vectors(A)
        assert all(all(z+c for c in C) and square(canonical(math.prod(z+c for c in C))) for z in Q)
        D1=vectors([tuple(canonical(z+c) for c in C) for z in Q]);ts=torsion(C);U=[tuple(math.prod(ts[j][k] for j in subset) for k in range(5)) for subset in T];elig=[]
        for a,d in enumerate(D0):
            for j,u in enumerate(U):
                combo=tuple(m*n for m,n in zip(d,u))
                for bb,e in enumerate(D1):
                    if all(square(v*w) for v,w in zip(combo,e)):elig.append([a,bb,j])
        branch=sum(-z in C for z in r);rank0=4-branch;h=len(elig);assert h and h&(h-1)==0
        rank1=4+len(Q)-(h.bit_length()-1);assert rank1>=rank0
        rank[rank1]+=1;increase[rank1-rank0]+=1;counts['parity_torsion_cosets']+=256*len(D1);counts['allowable']+=len(elig);counts['half_odd']+=sum(bool(a) for a,bb,j in elig);counts['extra_odd']+=sum(bool(bb) for a,bb,j in elig)
        if rank1>rank0:more.append([i,rank0,rank1])
        per.update((json.dumps([i,list(map(str,Q)),elig],separators=(',',':'))+'\n').encode());live.append([i,list(map(str,Q)),elig])
    result=dict(base_sha256=sha256(o.base.read_bytes()).hexdigest(),extra_sha256=sha256(o.extra.read_bytes()).hexdigest(),charts=len(pts),extra_points=sum(map(len,pts.values())),counts=counts,new_rank_lower_bounds=rank,rank_increments=increase,improved=more,per_chart_sha256=per.hexdigest(),cases=live,seconds=time.monotonic()-start)
    o.out.write_text(json.dumps(result,separators=(',',':'))+'\n');print({k:v for k,v in result.items() if k not in ('cases','improved')},flush=True)
if __name__=='__main__':main()
