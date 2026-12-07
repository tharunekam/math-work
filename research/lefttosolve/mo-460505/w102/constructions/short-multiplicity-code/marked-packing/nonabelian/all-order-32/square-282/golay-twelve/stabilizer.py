"""Compute the projective stabilizer action of the three maximal points on the 220 candidate rays."""
from collections import deque
import itertools,json
from pathlib import Path
import numpy as np
from marked_orbit import inverse,ray
ROOT=Path(__file__).resolve().parent

def closure(initial,steps):
    seen={initial};q=deque([initial]);
    while q:
        old=q.popleft()
        for step in steps:
            new=tuple(step[i] for i in old)
            if new not in seen:seen.add(new);q.append(new)
    return seen

def main():
    data=json.loads((ROOT/'three-maxima-orbit.json').read_bytes());indices=tuple(range(12));gs=[tuple(p) for p in data['induced_permutations']];mats=list(map(np.array,data['matrices_mod_3']));whole=closure(indices,gs);stab={p for p in whole if set(p[:3])=={0,1,2}}
    print('group,stabilizer',len(whole),len(stab));assert len(whole)==95040 and len(stab)==432
    dim=6;one=np.eye(dim,dtype=int);start=(0,1,2);reps={start:one};q=deque([start]);sgs={}
    while q:
        t=q.popleft();r=reps[t]
        for perm,m in zip(gs,mats):
            target=tuple(sorted(perm[i] for i in t));w=m@r%3
            if target not in reps:reps[target]=w;q.append(target)
            else:
                h=inverse(reps[target])@w%3
                if next(x for x in h.flat if x)!=1:h=(-h)%3
                sgs[h.tobytes()]=h
    given=json.loads((ROOT/'golay-support.json').read_bytes());v=list(map(int,given['triple_partitions']));v.sort();vec=lambda n:np.array([(n//3**i)%3 for i in range(6)]);allrays=[ray(vec(n)) for n in v];look={x:i for i,x in enumerate(allrays)};pt=np.array(allrays).T
    orig=np.array(given['projective_ray_vectors']).T;omap={ray(x):i for i,x in enumerate(orig.T)}
    known={indices};generators=[];steps=[]
    for h in sgs.values():
        g=tuple(omap[ray(x)] for x in (h@orig%3).T)
        if g not in known:
            generators.append(h.tolist());steps.append(g);known=closure(indices,steps)
    assert known==stab
    acts=[tuple(look[ray(x)] for x in (np.array(h)@pt%3).T) for h in generators]
    grp=closure(tuple(range(len(v))),acts);assert len(grp)==432
    ident=((0,1,2),(1,0,2));
    out={'size':432,'candidate_rays':v,'stabilizer_matrices':generators,'candidate_generators':acts};(ROOT/'three-maxima-stabilizer.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    for t in range(1,4):
        seen=set();summary=[]
        for subset in itertools.combinations(range(len(v)),t):
            key=sum(i*256**j for j,i in enumerate(subset));
            if key in seen:continue
            orbit={tuple(sorted(g[i] for i in subset)) for g in grp}
            seen.update(sum(i*256**j for j,i in enumerate(x)) for x in orbit)
            summary.append([[v[i] for i in subset],len(orbit)])
        assert len(seen)==sum(n for _,n in summary)
        (ROOT/f'section-orbits-{t}.json').write_text(json.dumps(summary,separators=(',',':'))+'\n');print(t,len(summary),len(seen),flush=True)

if __name__=='__main__': main()
