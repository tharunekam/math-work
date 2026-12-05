"""Classify PSL(2,11)-invariant Steiner 2-(66,6,1) designs on projective duads."""
from collections import Counter,defaultdict
from itertools import combinations, product
import json
from pathlib import Path

q=11
duads=list(combinations(range(q+1),2))
duad_id={u:i for i,u in enumerate(duads)}
def mobius(a,b,c,d,x):
    s,t=(a,c) if x==q else (a*x+b,c*x+d)
    return s*pow(t,-1,q)%q if t%q else q

def cycles(g):
    unseen=set(range(len(g)));result=[]
    while unseen:
        x=min(unseen);s=[]
        while x in unseen:
            unseen.remove(x);s.append(x);x=g[x]
        result.append(tuple(sorted(s)))
    return result
def permute(g,row):
    return tuple(sorted(g[x] for x in row))
def invariant_subsets(cyc,k=6):
    if not k:yield ();return
    for i,c in enumerate(cyc):
        if len(c)>k:continue
        for tail in invariant_subsets(cyc[i+1:],k-len(c)):
            yield tuple(sorted(c+tail))
def subgroups(group,p):
    # The sorted tuple of cycles represents the orbit partition of a prime
    # subgroup. Conjugate all elements directly to avoid assuming that this
    # partition determines the subgroup.
    identity=tuple(range(len(group[0])))
    elements={g for g in group if g!=identity and all(len(c) in (1,p) for c in cycles(g))}
    inv={}
    for x in group:
        r=[0]*len(x)
        for i,j in enumerate(x):r[j]=i
        inv[x]=r
    reps=[]
    while elements:
        rep=min(elements);reps.append(rep)
        power=rep
        for t in range(1,p):
            for k in group:
                v=inv[k]
                conjugated=tuple(k[power[v[i]]] for i in range(len(k)))
                elements.discard(conjugated)
            power=tuple(rep[j] for j in power)
    return reps
def main():
    small=sorted({tuple(mobius(a,b,c,d,x) for x in range(12))
             for a,b,c,d in product(range(q),repeat=4) if (a*d-b*c)%q==1})
    assert len(small)==660
    def induced(g):
        return tuple(duad_id[permute(g,d)] for d in duads)
    group=[induced(g) for g in small]
    unseen=set(combinations(range(66),2));pair_class={}
    while unseen:
        orb={permute(g,min(unseen)) for g in group}
        key=min(orb)
        for pair in orb:pair_class[pair]=key
        unseen.difference_update(orb)
    pair_counts=Counter(pair_class.values())
    seeds=set();types=[]
    for p in [3,5,11]:
        reps=subgroups(small,p)
        counts=[]
        for g in reps:
            raw=set(invariant_subsets(cycles(induced(g))))
            seeds.update(raw);counts.append(len(raw))
        types.append(dict(prime=p,subgroup_conjugacy_classes=len(reps),invariant_sixsets=counts))
    orbitkeys=set();orbits=[];sizes=Counter()
    for row in sorted(seeds):
        orb={permute(g,row) for g in group};key=min(orb)
        if key in orbitkeys:continue
        orbitkeys.add(key);sizes[len(orb)]+=1
        if len(orb)>143:continue
        present=Counter(pair for block in orb for pair in combinations(block,2))
        if max(present.values())>1:continue
        hist=Counter(pair_class[p] for p in present)
        assert all(hist[k]==pair_counts[k] for k in hist)
        orbits.append((key,set(hist),orb))
    covers=[];tests=0
    def search(missing,chosen):
        nonlocal tests
        tests+=1
        if not missing:
            blocks=sorted(set.union(*(orbits[i][2] for i in chosen)))
            assert len(blocks)==143
            assert Counter(p for b in blocks for p in combinations(b,2))==Counter(combinations(range(66),2))
            dst=Path('duad-design-'+str(len(covers)+1)+'.json')
            dst.write_text(json.dumps(blocks)+'\n')
            covers.append(dict(starters=[orbits[i][0] for i in chosen],path=dst.name))
            return
        k=min(missing,key=lambda k:sum(k in cls and cls<=missing for _,cls,_ in orbits))
        for i,(row,cls,orb) in enumerate(orbits):
            if k in cls and cls<=missing:search(missing-cls,chosen+[i])
    search(set(pair_counts),[])
    print(json.dumps(dict(group_order=len(group),pair_orbit_sizes=sorted(pair_counts.values()),
          subgroup_inventory=types,sixset_orbit_size_histogram=sizes,
          admissible_block_orbits=[dict(seed=r,size=len(orb),covered_pairs=sorted(c)) for r,c,orb in orbits],
          search_nodes=tests,designs=covers)))
if __name__=='__main__':main()
