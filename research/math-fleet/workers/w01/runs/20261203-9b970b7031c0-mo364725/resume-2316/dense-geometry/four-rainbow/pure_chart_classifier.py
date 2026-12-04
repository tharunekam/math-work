"""Reproduce the four-label pure-coordinate/nonincident-rainbow incidence sieve."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations,permutations,product
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess

FACES=((3,4,5),(1,2,5),(0,2,4),(0,1,3))
W=(1,0,0,0)
RAINBOW=(0,1,1,1)


def norm(v):
    sign=next((1 if x>0 else -1 for x in v if x),1)
    return tuple(sign*x for x in v),sign


def projection(v):
    return v[1]-v[3],v[2]-v[3]


@lru_cache(None)
def det(columns):
    if not columns:return 1
    return sum((-1)**i*c[0]*det(tuple(w[1:] for j,w in enumerate(columns) if j!=i))
               for i,c in enumerate(columns) if c[0])


def possible_face(q):
    live=[x for x in (q[0],-q[1],q[2]) if x]
    groups=Counter(abs(x) for x in live)
    if len(live)==1 or (len(live)==2 and len(groups)>1):return
    if len(live)==3:
        if len(groups)==3 and 1 in groups:return
        if len(groups)==2:
            t,s=sorted(groups,key=lambda j:-groups[j])
            if t==1:return
            if s!=1 and len({x>0 for x in live if abs(x)==t})>1:return
        if len(groups)==1 and len({x>0 for x in live})>1:return
    return tuple(sum((1 if x>0 else -1) for x in live if abs(x)==j) for j in range(1,5))


def compatible_groups(edge):
    parent=list(range(6))
    def root(i):
        while parent[i]!=i:i=parent[i]
        return i
    ordinary=[]
    for face in FACES:
        live=[(k,(-1)**j*edge[k]) for j,k in enumerate(face) if edge[k]]
        if len(live)==2:
            (a,x),(b,y)=live
            ordinary.append((a,b,(x>0)==(y>0)))
        if len(live)!=3:continue
        groups=defaultdict(list)
        for k,x in live:groups[abs(x)].append(k)
        if len(groups)==1:
            repeated=next(iter(groups.values()))
        elif len(groups)==2:
            t,s=sorted(groups,key=lambda j:-len(groups[j]))
            if s==1:continue
            repeated=groups[t]
        else:continue
        for k in repeated[1:]:parent[root(k)]=root(repeated[0])
    pairs=[(tuple(sorted((root(a),root(b)))),bad) for a,b,bad in ordinary]
    if any(a==b and bad for (a,b),bad in pairs):return False
    return not any(p==q and (h or k) for (p,h),(q,k) in combinations(pairs,2))


def catalog():
    faces={q:v for q in product(range(-4,5),repeat=3) if (v:=possible_face(q)) is not None}
    types=[sorted({norm(proj(v))[0] for v in faces.values() if any(proj(v))})
           for proj in (projection,lambda v:v)]
    indices=[{v:i for i,v in enumerate(ts)} for ts in types]
    lookup={}
    for q,v in faces.items():
        values=[]
        for index,w in zip(indices,(projection(v),v)):
            u,s=norm(w)
            values.append(s*(index[u]+1) if any(u) else 0)
        lookup[q]=values
    relations=[defaultdict(set),defaultdict(set)]
    counts=Counter()
    for edge in product(range(-4,5),repeat=6):
        a,b,c,d,e,f=edge
        fs=(lookup.get((d,e,f)),lookup.get((b,c,f)),lookup.get((a,c,e)),lookup.get((a,b,d)))
        if None in fs:continue
        counts['admissible_faces']+=1
        if not compatible_groups(edge):continue
        counts['balanced_cluster_conditions']+=1
        for i,ts in enumerate(types):
            row=[0]*len(ts);mask=0
            for j,vals in enumerate(fs):
                val=vals[i]
                if val:
                    k=abs(val)-1;row[k]+=(-1)**j*(1 if val>0 else -1);mask|=1<<k
            if any(row):relations[i][norm(row)[0]].add(mask)
    return types,relations,counts


def indices_of(mask):
    while mask:
        bit=mask&-mask
        yield bit.bit_length()-1
        mask-=bit


def parity(r):
    return sum((v%2)<<i for i,v in enumerate(r))


def binary_rank(rows):
    pivots={}
    for r in rows:
        while r and r.bit_length() in pivots:r^=pivots[r.bit_length()]
        if r:pivots[r.bit_length()]=r
    return len(pivots)


def projective_sieve(ts,rels):
    ds=[(i,j,abs(det((u,v)))) for i,u in enumerate(ts) for j,v in enumerate(ts[:i])]
    primitive_no_unit=0
    survivors=[]
    for m in range(1<<len(ts)):
        minors=[d for i,j,d in ds if m>>i&1 and m>>j&1]
        if 1 in minors or gcd(*minors)!=1:continue
        primitive_no_unit+=1
        rows=[parity(r) for r,ms in rels.items() if any(not(k&~m) for k in ms)]
        if binary_rank(rows)==m.bit_count()-2:survivors.append(m)

    ix={v:i for i,v in enumerate(ts)}
    maps=[]
    for p in permutations(range(3)):
        def permute_root(v):
            q=(v[0],v[1],0)
            return norm((q[p[0]]-q[p[2]],q[p[1]]-q[p[2]]))[0]
        maps.append([ix[permute_root(v)] for v in ts])
    canonical={min(sum(1<<tr[i] for i in indices_of(m)) for tr in maps) for m in survivors}
    return primitive_no_unit,survivors,sorted(canonical)


def lift_masks(ts,us,rels,reps):
    ui={u:i for i,u in enumerate(us)}
    fixed=(1<<ui[W]) | (1<<ui[RAINBOW])
    fiber={v:sum(1<<i for i,u in enumerate(us) if norm(projection(u))[0]==v) for v in ts}
    zero=sum(1<<i for i,u in enumerate(us) if not any(projection(u)))
    optional=zero & ~fixed
    forbidden=[sum(1<<i for i in ids) for ids in combinations(range(len(us)),4)
               if abs(det(tuple(us[i] for i in ids)))==1]
    inp=[f'{len(us)} {fixed} {optional} {len(forbidden)} {len(rels)} {len(reps)}',
         ' '.join(map(str,forbidden))]
    for r,masks in rels.items():inp.append(' '.join(map(str,[parity(r),len(masks),*sorted(masks)])))
    for m in reps:
        groups=[fiber[ts[i]] for i in indices_of(m)]
        inp.append(' '.join(map(str,[len(groups),*groups])))
    source=Path(__file__).resolve().with_name('pure_chart_lifts.cpp')
    with TemporaryDirectory() as tmp:
        binary=str(Path(tmp)/'lift')
        subprocess.run(['g++','-O2','-std=c++17',str(source),'-o',binary],check=True)
        proc=subprocess.run([binary],input='\n'.join(inp)+'\n',text=True,capture_output=True,check=True)
    top,*data=proc.stdout.splitlines()
    count,free,n=map(int,top.split()); masks=list(map(int,data));assert n==len(masks)
    return masks,(count,free,n),forbidden


def canonical_original(masks,us):
    index={v:i for i,v in enumerate(us)}
    transforms=[]
    for p in permutations((1,2,3)):
        for a,t,u in product((-1,1),repeat=3):
            transforms.append([index[norm((a*v[0],v[p[0]],t*v[p[1]],u*v[p[2]]))[0]] for v in us])
    return sorted({min(sum(1<<tr[i] for i in indices_of(m))for tr in transforms)for m in masks})


def verify_geometric_elimination(m,us,rels):
    S={us[i]for i in indices_of(m)}
    gains=[v for v in S if not v[0] and sum(bool(x) for x in v)==2 and sum(map(abs,v))==3]
    pair=sorted({q for v in gains for q in range(1,4)if v[q]})
    assert len(pair)==2 and len(gains)==4
    k=next(q for q in range(1,4) if q not in pair)
    assert all(v[k]!=3 for v in S)
    rain=[v for v in S if all(v[q] for q in (1,2,3))]
    rows=[];removed=Counter()
    for r,masks in rels.items():
        if not any(not(f&~m) for f in masks):continue
        nonzero=[(v,c) for v,c in zip(us,r) if c]
        monos=[v for v,c in nonzero if not v[0] and max(map(abs,v))==3]
        if len(rain)==4 and monos:
            gs=[v for v,c in nonzero if v in gains];rs=[v for v,c in nonzero if v in rain]
            assert len(nonzero)==4 and all(abs(c)==1 for v,c in nonzero)
            assert len(monos)==len(gs)==1 and len(rs)==2 and abs(gs[0][monos[0].index(3)])==1
            removed['monochrome']+=1
            continue
        exchange=False
        for focus,other in (pair,pair[::-1]):
            def exterior(other,sign):
                return tuple(1 if q==0 else 2*sign if q==other else 0 for q in range(4))
            if not all(exterior(other,s) in S for s in (-1,1)):continue
            if len(nonzero)==4 and all(abs(c)==1 and abs(v[focus])==2
                                      and sum(bool(x) for x in v)==2 for v,c in nonzero):
                if {next(q for q,x in enumerate(v)if abs(x)==1) for v,c in nonzero}=={0,other}:
                    exchange=True
        if exchange:
            removed['exchange']+=1
            continue
        rows.append(parity(r))
    rank=binary_rank(rows)
    assert rank<m.bit_count()-4,(m,rank)
    return dict(mask=m,reciprocal_labels=pair,removed=dict(removed),
                residual_binary_rank=rank,required_rank=m.bit_count()-4)


def nine_type_cut():
    ts=((0,1,-2),(0,1,2),(0,2,-1),(0,2,1),(1,-1,-1),(1,-1,1),(1,1,-1),(1,1,1),(0,3,0))
    tetra=((1,5,6),(0,4,7))
    opts=[range(min(0,t[1]),max(0,t[1])+1)for t in ts];opts[-1]=(1,2)
    co={}
    for c in combinations(range(9),4):
        v=[ts[i]for i in c]
        co[c]=tuple((-1)**(j+3)*det(tuple(v[:j]+v[j+1:]))for j in range(4))
    hist=[Counter(),Counter()]
    for d in product(*opts):
        for i,(g,n,p) in enumerate(tetra):
            if -d[n]==d[p] or d[-1]!=d[g]-d[n]+d[p]:continue
            count=sum(abs(sum(d[j]*a for j,a in zip(c,coeff)))==1 for c,coeff in co.items())
            assert count;hist[i][count]+=1
    return dict(types=ts,tetrahedra=tetra,unit_minor_histograms=[dict(sorted(h.items()))for h in hist])


def run():
    (ts,us),(pr,ur),counts=catalog()
    candidates,projected,reps=projective_sieve(ts,pr)
    masks,lift_counts,forbid=lift_masks(ts,us,ur,reps)
    orbits=canonical_original(masks,us)
    cert=[verify_geometric_elimination(m,us,ur) for m in orbits]
    def serialize(R):
        return [dict(relation=r,face_masks=sorted(ms))for r,ms in sorted(R.items())]
    return dict(coordinates=['a','i','j','k'],physical_assignments=9**6,local_counts=counts,
                projected_types=ts,projected_relations=serialize(pr),
                projected_primitive_no_unit=candidates,projected_binary_rank_candidate_masks=projected,
                projected_orbit_representatives=reps,original_types=us,original_relations=serialize(ur),
                forbidden_original_unit_masks=forbid,lift_counts=lift_counts,
                original_binary_rank_survivors=sorted(masks),geometric_orbit_certificates=cert,
                nine_type_monochrome_cut=nine_type_cut())


if __name__=='__main__':
    print(json.dumps(run(),separators=(',',':')))
