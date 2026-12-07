"""Second implementation of the H-section checks using projective spans and coordinate ownership."""
import itertools,json,zlib,base64
from pathlib import Path
from functools import lru_cache
ROOT=Path(__file__).resolve().parent;C=tuple(json.loads((ROOT/'golay-support.json').read_bytes())['projective_ray_numbers']);M=set(C[:3]);L=set(C[3:])
V=[tuple((i//3**j)%3 for j in range(6)) for i in range(729)];en=lambda v:sum(x*3**i for i,x in enumerate(v));neg=lambda x:en((-j)%3 for j in V[x]);N=[neg(x) for x in range(729)];R=lambda x:min(x,N[x])
@lru_cache(maxsize=50000)
def line(a,b):return frozenset({a,b,R(en((x+y)%3 for x,y in zip(V[a],V[b]))),R(en((x-y)%3 for x,y in zip(V[a],V[b])))})
@lru_cache(maxsize=40000)
def flat(a,b,c):return frozenset().union(*(line(u,c)for u in line(a,b)))

def count(xs):
    P=set(C+tuple(xs));pairs=list(itertools.combinations(sorted(P),2));linepoint={}
    for pair in pairs:
        l=line(*pair)
        if len(P&l)!=2:return 0
        linepoint[pair]=l
    # Three cap points span a unique thirteen-point plane. Any four-point intersection is the only possible full internal host on it.
    quads={}
    for a,b,c in itertools.combinations(sorted(P),3):
        f=flat(a,b,c);s=frozenset(P&f);assert 3<=len(s)<=4
        if len(s)==4:quads[s]=f
    maxpairs=[p for p in pairs if set(p)&M];n=0
    compulsory=[q for q in quads if len(q&M)>=2];k=len(xs)-1-len(compulsory)
    if k<0:return 0
    for other in itertools.combinations([q for q in quads if q not in compulsory],k):
        blocks=[*compulsory,*other];owners=[(q,quads[q]) for q in blocks]
        for pair in maxpairs:
            if not any(set(pair)<=q for q in blocks):owners.append((frozenset(pair),linepoint[pair]))
        if any(len(a&b)>1 or not (A&B)<=(a&b) for (a,A),(b,B) in itertools.combinations(owners,2)):continue
        if any(sum(x in marks for marks,_ in owners)> (12 if x in M else 3 if x in L else 9) for x in P):continue
        n+=1
    return n

def main():
    source=json.loads((ROOT/'small-section-results.json').read_bytes());stats={}
    for t in range(1,4):
        expected={tuple(a):n for a,m,n in source[str(t)]['surviving_orbits']};ar=json.loads((ROOT/f'section-orbits-{t}.json').read_bytes());labeled=0
        for a,m in ar:
            n=count(a);assert n==expected.get(tuple(a),0),(a,n,expected.get(tuple(a)));labeled+=m*n
        assert labeled==source[str(t)]['labeled_point_and_host_systems'];stats[t]={'original_subset_orbits':len(ar),'labeled_verified_boards':labeled};print(t,stats[t],flush=True)
    (ROOT/'independent-section-counts.json').write_text(json.dumps(stats,indent=2)+'\n')
if __name__=='__main__':main()
