"""Independent support, saturation and locked-incidence sieve for the three even axes."""
from collections import defaultdict, Counter
from itertools import combinations, permutations, product
from pathlib import Path
import json
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form
from incidence import records, physical_locks, normalized
BASE=((2,0,0),(0,2,0),(0,0,2))
EXT=tuple(v for v in product(range(-3,4),repeat=3) if sum(map(abs,v))==3 and normalized(v)[1]>0)
V=BASE+EXT
IX={v:i for i,v in enumerate(V)}
def det(a,b,c):
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))
def scope(m):
    return list(range(3))+[3+i for i in range(19) if m>>i&1]
def signs_perm(mask):
    out=[]
    for perm in permutations(range(3)):
        for sf in product((-1,1),repeat=2):
            ss=(1,*sf)
            transformed=[normalized([v[perm[i]]*ss[i] for i in range(3)])[0] for v in V[3:] if mask>> (IX[v]-3)&1]
            out.append(sum(1<<(IX[v]-3) for v in transformed))
    return set(out)
def rank_sieve(corpus):
    forbidden={sum(1<<i for i in abc) for abc in combinations(range(19),3) if abs(det(*(EXT[i] for i in abc)))==1}
    # Upward boolean closure of the small forbidden subsets.
    fail=bytearray(1<<19)
    for f in forbidden:fail[f]=1
    for i in range(19):
        stride=1<<i
        for i0 in range(0,len(fail),2*stride):
            for a in range(i0,i0+stride):
                if fail[a]:fail[a+stride]=1
    parity=defaultdict(int)
    for i,x in enumerate(EXT):parity[tuple(k%2 for k in x)]|=1<<i
    assert len(parity)==4  # e1,e2,e3,e1+e2+e3. Any three form a binary basis.
    acceptable={m for m,v in enumerate(fail) if not v and sum(bool(m&a) for a in parity.values())>=3}
    reps=[];rem=set(acceptable)
    for m in sorted(acceptable):
        if m in rem:
            reps.append(m)
            orb=signs_perm(m)
            assert orb.issubset(acceptable)
            rem.difference_update(orb)
    C=Counter(supports=len(fail),no_unit=fail.count(0),primitive=len(acceptable),orbits=len(reps))
    survivors={}
    for m in reps:
        ids=scope(m)
        rs={r for required,rr in corpus.items() if (required&m)==required for r in rr}
        if len(rs)<len(ids)-3:continue
        C['enough_relations']+=1
        mat=Matrix([[r[i] for i in ids] for r in rs])
        # Full Smith calculation on all the original type coordinates; no projected saturation test.
        smith=smith_normal_form(mat,domain=ZZ)
        ds=[abs(int(z)) for z in smith.diagonal() if z]
        if len(ds)==len(ids)-3:
            C['full_rational_relation_rank']+=1
            if all(z==1 for z in ds):
                C['saturated_relation_lattice']+=1
                survivors[m]=ids
    return dict(C),survivors
def run():
    corpse=defaultdict(set); decorated=set(); orients=Counter()
    for vals in product((0,1,-1,2,-2,3,-3),repeat=6):
        fs=records(vals)
        if fs is None:continue
        mask=0;r=[0]*len(V);ordinary=[];repeats=[]
        for bs,occ,g,s,t in fs:
            v=tuple(sum(sign for _,k,sign in occ if k==j) for j in (1,2,3))
            if len(occ)==2:ordinary.append((occ[0][0],occ[1][0],any(v)))
            if len(occ)==3 and len(g)<=2:repeats.append(((s,t),tuple(k for k,_ in g[t])))
            if not any(v):continue
            n,sg=normalized(v)
            if n not in IX:break
            i=IX[n]; r[i]+=sg*bs
            if i>=3:mask|=1<<(i-3)
        else:
            if not any(r):continue
            rn=normalized(r)[0];corpse[mask].add(rn)
            decorated.add((mask,rn,tuple(ordinary),tuple(repeats)))
    cnt,surv=rank_sieve(corpse)
    details={}
    for m,ids in sorted(surv.items()):
        sel=[V[i] for i in ids]
        locked={(2,3),(3,2)}
        if m==106566:locked={(2,3),(1,2),(3,1)}
        locked|={(i,i) for i in (2,3) if any(x[i-1]==3 for x in sel)}
        rr=set()
        for req,r,o,ps in decorated:
            if req&m!=req:continue
            pairs=[pair for arc,pair in ps if arc in locked]
            if physical_locks(pairs,o):rr.add(normalized([r[i] for i in ids])[0])
        mat=Matrix(list(rr))
        details[str(m)]={'rank':mat.rank(),'required':len(ids)-3,'relation_count':len(rr)}
        if m==6591:
            p2=sel.index((0,3,0))
            sparse=[[(sel[i],k) for i,k in enumerate(r) if k] for r in rr if r[p2]]
            assert len(sparse)==2 and all(len(r)==4 for r in sparse)
            details[str(m)]['P2_relations']=sorted(sparse)
    return {'counts':cnt,'locked_supports':details}
if __name__=='__main__':print(json.dumps(run(),indent=2))
