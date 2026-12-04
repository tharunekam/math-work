from pathlib import Path
import sys,json
from itertools import permutations
from collections import Counter
S=Path(__file__).resolve().parent.parent/'ratio2-strict-global';sys.path.insert(0,str(S));from frobenius import ACT,actions,cycle_type,pivots,combine

def main():
    basis=list(pivots(actions['P45']).values());unseen={combine(k,basis) for k in range(1,(1<<16))};typed=[(m,cycle_type(g)) for g,(_,m,_) in zip(permutations(range(6)),ACT,strict=True)]; results=[]
    classes=Counter(c for _,c in typed); tr=(1,1,1,1,2);fv=(1,5);assert classes[tr]==15 and classes[fv]==144
    while unseen:
        v=min(unseen);sup=[j for j in range(45) if v>>j&1];orb=set();stab=Counter()
        for m,c in typed:
            im=sum(1<<m[j] for j in sup);orb.add(im)
            if im==v:stab[c]+=1
        assert orb<=unseen;unseen-=orb;n=len(orb)
        assert n*sum(stab.values())==720
        f2=n*stab[tr]//15;f5=n*stab[fv]//144
        assert f2*15==n*stab[tr] and f5*144==n*stab[fv]
        w509=(n-f2)//2;w5=n-f5;assert 2*w509==n-f2
        z3=[n*stab[g]//classes[g] for g in [(1,1,1,3),(3,3)]]
        assert all(n*stab[g]%classes[g]==0 for g in [(1,1,1,3),(3,3)])
        w2=2*(n-max(z3))//3;assert 3*w2==2*(n-max(z3))
        results.append((n,f2,f5,w509,w5,w2,pow(509,w509)*pow(5,w5)*pow(2,w2)))
    field36=137866897975685460138806651501894805722581286784099942400000000000000000000000000000000000000
    field45=2**64*5**50*509**18
    assert len(results)==127 and sum(q[0] for q in results)==65535
    h=Counter(q[0] for q in results);assert h[36]==1 and h[45]==1 and not [n for n in h if n<60 and n not in [36,45]]
    higher=[q for q in results if q[0]>=60];b=min(higher,key=lambda t:t[-1]);assert b[-1]>field45>field36
    print(json.dumps({'orbits':len(results),'distinct_weights':dict(sorted(h.items())),'minimum_for_degree_at_least_60':[str(t) for t in b], 'minimum_degree36_conductor':str(field36),'degree45_conductor':str(field45),'small_orbits':[[*t[:-1],str(t[-1])] for t in sorted(results)[:2]]},indent=2))
if __name__=='__main__':main()
