"""Prove one-pass fixed-point survival by exhibiting two supported neighbors per slot."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import lcm
from port_filter import Q,M,fixed,fronts,valid
import sys,json,time
@lru_cache(None)
def neutral_relations(ds):
    w=lcm(*ds);terms={k:w//k for k in ds};groups=defaultdict(list);rel=set()
    def add(seq):
        if len(set(map(abs,seq)))==len(seq):
            seq=sorted(seq,key=abs)
            rel.add(tuple(seq if seq[0]>0 else [-x for x in seq]))
    for a,b in combinations(ds,2):
        for eps in [-1,1]:
            vs=(a,eps*b);v=terms[a]+eps*terms[b];groups[v].append(vs);groups[-v].append(tuple(-x for x in vs))
    for a in ds:
        for p in groups[-terms[a]]:add((a,*p))
    for key,pairs in list(groups.items()):
        if key>0:
            for xs in pairs:
                for ys in groups[-key]:add((*xs,*ys))
    for a,b,c in combinations(ds,3):
        for eb,ec in product([-1,1],repeat=2):
            v=terms[a]+eb*terms[b]+ec*terms[c]
            for p in groups[-v]:add((a,eb*b,ec*c,*p))
    return sorted(rel,key=lambda x:(len(x),x))
def certify(C,s,z):
    slots,front=fronts(C);M0=fixed(s)
    desired={('s',2):('e',0),('s',4):('e',1),('s',10):('e',10),('s',11):('e',11),('s',12):('e',4),('s',13):('e',12)}
    graph=front|dict(M0)|{z:('e',0)};assert valid(graph,desired)
    assert s%2==z%2==C%2 and z in slots[0]-set(dict(M0)) and all((not isinstance(a,int) or a in slots[0]) and (not isinstance(b,int) or b in slots[1]) for a,b in M0)
    os=slots[0]-set(dict(M0))-{z};ins=slots[1]-{v for u,v in M0}
    out={a:set() for a in os};inc={b:set() for b in ins};proof=[]
    roof=max(os|ins)
    dd={0:neutral_relations(tuple(range(1,51))),1:neutral_relations(tuple(range(1,101,2)))}
    for length in (3,4,5):
        for S in range(1,2*roof,1):
            fac=1 if S%2 else 2
            for rel in dd[S%2]:
                if len(rel)!=length:continue
                if fac*abs(rel[-1])>min(S,2*roof-S):continue
                for sign in (1,-1):
                    es=[((S-sign*fac*d)//2,(S+sign*fac*d)//2) for d in rel]
                    if not all(a in os and b in ins for a,b in es):continue
                    if not any((len(out[a])<2 and b not in out[a]) or (len(inc[b])<2 and a not in inc[b]) for a,b in es):continue
                    if not valid(graph|dict(es),desired):continue
                    proof.append(es)
                    for a,b in es:out[a].add(b);inc[b].add(a)
        missing=[['out',a,len(bs)] for a,bs in out.items() if len(bs)<2]+[['in',b,len(aa)] for b,aa in inc.items() if len(aa)<2]
        if not missing:return proof,missing
    return proof,missing
if __name__=='__main__':
    for C in range(int(sys.argv[1]),int(sys.argv[2])+1):
        for s,z in [(C%2,C%2),(C%2+2,C%2),(C%2+4,C%2),(C%2+8,C%2),(C%2+10,C%2+2)]:
            t=time.monotonic();proof,missing=certify(C,s,z)
            if not missing:
                print(json.dumps(dict(C=C,s=s,z=z,rows=proof)),flush=True);break
        else:print(json.dumps(dict(C=C,inconclusive=missing)),flush=True)
