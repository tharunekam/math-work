"""Independent mask-first exhaustion of the Q3-base strict Hall product class.

The C++ enumerator quotients the first horizontal layer; this verifier
instead quotients the tau-negative subset and retains every ordered pair
of layer graphs. It evaluates D by the degree identity and tests all 256
folded directional site subsets directly, without the layer factorization.
"""
from itertools import combinations, permutations
from pathlib import Path
from hashlib import sha256
import json
import platform
import numpy as np


edges=[(v,v^(1<<i)) for v in range(8) for i in range(3) if not v & (1<<i)]
E={e:1<<k for k,e in enumerate(edges)}
def edge(x,y):return E[tuple(sorted((x,y)))]
faces=[sum(edge(a,b) for a,b in ((v,v^1<<i),(v,v^1<<j),(v^1<<i,v^1<<i^1<<j),(v^1<<j,v^1<<i^1<<j)))
       for i,j in combinations(range(3),2) for v in range(8) if not v&((1<<i)|(1<<j))]
layers=[a for a in range(4096) if all(a&f!=f for f in faces)]
degrees={a:[sum(bool(a&edge(x,x^1<<i)) for i in range(3)) for x in range(8)] for a in layers}
defect={a:6-2*a.bit_count()+sum(t*(t-1)//2 for t in degrees[a]) for a in layers}
lam=(2,4,8,16,32,64)


def cube_orbit(c):
    out=set()
    for p in permutations(range(3)):
        for x in range(8):
            mask=0
            for z in range(8):
                if c>>z&1:
                    w=x
                    for t in range(3):w^=((z>>t)&1)<<p[t]
                    mask|=1<<w
            out.add(mask)
    return out


def folded_certificate(A,B,C,l):
    for i in range(3):
        xs=[x for x in range(8) if not x&(1<<i)]
        pairs=[];w=[];current=0
        for side,layer in enumerate((A,B)):
            for ix,x in enumerate(xs):
                y=x^1<<i; t=4*side+ix
                here=bool(layer&edge(x,y))
                current|=int(here)<<t
                w.append(degrees[layer][x]+degrees[layer][y]+1-2*here+
                         l*(1-((C>>x)&1)-((C>>y)&1)))
                if side==0 and bool(C>>x&1)==bool(C>>y&1):pairs.append((t,4+ix))
                for j in range(3):
                    u=x^1<<j
                    if j!=i and x<u and layer&edge(x,u) and layer&edge(y,y^1<<j):
                        pairs.append((t,4*side+xs.index(u)))
        cscore=(current.bit_count(),-sum(w[t] for t in range(8) if current>>t&1))
        assert all(not (current>>u&1 and current>>v&1) for u,v in pairs)
        for take in range(256):
            if any(take>>u&1 and take>>v&1 for u,v in pairs):continue
            vscore=(take.bit_count(),-sum(w[t] for t in range(8) if take>>t&1))
            if vscore>cscore:
                return (i,'cardinality' if vscore[0]>cscore[0] else 'energy')
    return None


def main():
    vals=np.array(layers,dtype=np.int32)
    ds=np.array([defect[a] for a in layers],dtype=np.int32)
    pc=np.array([a.bit_count() for a in range(4096)],dtype=np.int32)
    taus={c for c in range(256) if c.bit_count()<4}
    representatives=[]
    while taus:
        c=min(taus);o=cube_orbit(c);taus-=o;representatives.append((c,len(o)))
    stats={'tested':0,'strict_hall':0,'positive_some_lambda':0,'surviving':0}
    lamstats={l:{'positive':0,'surviving':0} for l in lam}
    cert_types={'cardinality':0,'energy':0};raw_candidates=0
    for c,orbit in representatives:
        inside_c=sum(1<<i for i,(x,y) in enumerate(edges) if c>>x&1 and c>>y&1)
        inside_s=sum(1<<i for i,(x,y) in enumerate(edges) if not (c>>x&1 or c>>y&1))
        cross=4095^(inside_c|inside_s)
        good=np.zeros(4096,dtype=bool)
        L=cross
        while True:
            hood=[0]*8
            for e,(x,y) in enumerate(edges):
                if L>>e&1:hood[x]|=1<<y;hood[y]|=1<<x
            strict=True;sub=c
            while sub:
                U=0
                for x in range(8):
                    if sub>>x&1:U|=hood[x]
                if U.bit_count()<=sub.bit_count():strict=False;break
                sub=(sub-1)&c
            good[L]=strict
            if L==0:break
            L=(L-1)&cross
        for A in layers:
            compat=good[A&vals]
            stats['tested']+=orbit*len(layers)
            stats['strict_hall']+=orbit*int(compat.sum())
            Z=4095^(A|vals);slope=pc[Z&inside_c]-pc[Z&inside_s]
            base=ds+defect[A]
            cand=np.flatnonzero(compat & ((base+2*slope>0)|(base+64*slope>0)))
            for j in cand:
                B=layers[j];stats['positive_some_lambda']+=orbit;raw_candidates+=1
                survived=False
                for l in lam:
                    if int(base[j])+l*int(slope[j])<=0:continue
                    lamstats[l]['positive']+=orbit
                    cert=folded_certificate(A,B,c,l)
                    if cert is None:survived=True;lamstats[l]['surviving']+=orbit
                    else:cert_types[cert[1]]+=orbit
                stats['surviving']+=orbit*survived
    assert len(layers)==2902 and stats['tested']==2902**2*93
    assert stats['surviving']==0
    print(json.dumps({'status':'PASS','exit_status':0,'python':platform.python_version(),
        'numpy':np.__version__,'source_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
        'command':'python3 w33-research/geodesics/verify_folded_horizontal_q3.py',
        'tau_orbit_count':len(representatives),'tau_orbit_size_sum':sum(s for _,s in representatives),
        'positive_candidate_triples_after_tau_symmetry_only':raw_candidates,
        'full_ordered_triple_counts':stats,'full_ordered_lambda_counts':lamstats,
        'first_legal_improving_alternative_types':cert_types},indent=2))


if __name__=='__main__':main()
