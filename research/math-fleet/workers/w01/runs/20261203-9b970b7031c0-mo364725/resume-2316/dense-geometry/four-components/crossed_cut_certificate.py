"""Exact single-terminal tables and double-terminal cochain for crossed exterior arms."""
from collections import Counter,defaultdict
from itertools import combinations,product
import json
from terminal_cochain_certificate import det,normalize,FACES


def terminal_tables():
    rows=[]
    for isolated in range(4):
        x,y,z,w=(int(k==isolated) for k in range(4))
        for h in range(2):
            regional=[(0,1,2,x+y),(0,1,-2,-z-w),(1,0,2,x+z),(1,0,-2,-y-w),
                      (0,2,1,h),(0,-2,1,h)]
            for s in (-1,1):
                c=regional + [(1,2*s,0,0),(0,0,0,1)]
                units=[(idx,det(tuple(c[i] for i in idx))) for idx in combinations(range(len(c)),4)]
                good=any(abs(v)==1 for idx,v in units)
                assert good or (h==0 and isolated in ((0,3) if s==1 else (1,2)))
                rows.append(dict(kind='single_cross',isolated=isolated,h=h,cross=s,unit=good))
            for u in (-1,0,1):
                cols=[(a,0,p,j,d) for a,p,j,d in regional]
                cols.extend([(0,1,2,0,0),(0,1,-2,0,0),(1,0,0,0,u),(0,0,0,0,1)])
                good=any(abs(det(tuple(c)))==1 for c in combinations(cols,5))
                assert good or (h==0 and u==(-1 if isolated in (0,2) else 1))
                rows.append(dict(kind='one_pure_source',isolated=isolated,h=h,u=u,unit=good))
    return rows


LABEL=((0,0,0,0,0,0),(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,1,0,0,0),
       (0,0,0,1,0,0),(0,0,0,1,1,0),(0,0,0,1,0,1))
BASE=((0,0,1,2,1,0),(0,0,1,-2,0,-1),(1,0,0,2,1,0),(1,0,0,-2,0,-1),
      (0,0,2,1,0,0),(0,0,2,-1,0,0),(0,1,2,0,0,0),(0,1,-2,0,0,0),
      (1,0,2,0,0,0),(0,0,0,0,1,0),(0,0,0,0,0,1))
ZERO=(0,)*6


def face(q):
    live=[x for x in (q[0],-q[1],q[2]) if x]
    mult=Counter(min(4,abs(x)) for x in live)
    if len(live)==1 or len(mult)>2 or (len(live)==2 and len(mult)>1):
        return
    if len(live)==3:
        if len(mult)==1 and next(iter(mult)) in (3,4):return
        if len(mult)==2:
            t,s=sorted(mult,key=lambda a:-mult[a])
            if s in (3,4) and (t not in (3,4) or len({x>0 for x in live if min(4,abs(x))==t})>1):
                return
    v=tuple(sum((1 if x>0 else -1)*LABEL[abs(x)][i] for x in live) for i in range(6))
    return normalize(v)


def local_clusters(edge):
    parent=list(range(6))
    def root(i):
        while parent[i]!=i:i=parent[i]
        return i
    ordinary=[]
    in_U=[]
    for fi in FACES:
        terms=[(k,(-1)**l*edge[k])for l,k in enumerate(fi)if edge[k]]
        if len(terms)==2:
            (u,x),(v,y)=terms
            ordinary.append((u,v,(x>0)==(y>0)))
            if min(4,abs(x))==min(4,abs(y))==4 and abs(x)!=abs(y):
                in_U.extend((u,v))
        if len(terms)!=3:continue
        groups=defaultdict(list)
        for k,x in terms:groups[min(4,abs(x))].append((k,x))
        if len(groups)==1:
            label=next(iter(groups))
            if label==2:continue
            rep=groups[label]
        else:
            t,s=sorted(groups,key=lambda i:-len(groups[i]))
            # Rootless internal arcs, permanently noncanceling crossed arms, and a→b.
            if s not in (3,4) and (s,t) not in ((1,3),(2,4),(1,2)):continue
            rep=groups[t]
        if len({x>0 for k,x in rep})!=1:return False
        for k,x in rep[1:]:parent[root(k)]=root(rep[0][0])
    for k in in_U[1:]:parent[root(k)]=root(in_U[0])
    pairs=[(tuple(sorted((root(a),root(b)))),bad) for a,b,bad in ordinary]
    if any(a==b and bad for (a,b),bad in pairs):return False
    return not any(p==q and (h or k) for (p,h),(q,k) in combinations(pairs,2))


def cochain(v):
    a,b,p,j,left,right=v
    if (a,b,p,j)==(0,0,0,2) and (left or right):return 1
    if (a==1 or p==1) and abs(j)==2:return j//2
    return 0


def run():
    proc={q:face(q) for q in product(range(-6,7),repeat=3)}
    all_types={r[0] for r in proc.values() if r}
    fifth=list(combinations(BASE,5))
    typ=sorted(v for v in all_types if v!=ZERO and all(abs(det(c+(v,)))!=1 for c in fifth))
    ids={v:i for i,v in enumerate(typ)}
    lut={}
    for q,r in proc.items():
        if not r:continue
        v,s=r
        if v==ZERO:lut[q]=0
        elif v in ids:lut[q]=s*(1+ids[v])
    counts=Counter()
    R=defaultdict(set)
    for ab,ac,ad,bc,bd,cd in product(range(-6,7),repeat=6):
        f0=lut.get((bc,bd,cd))
        if f0 is None:continue
        f1=lut.get((ac,ad,cd))
        if f1 is None:continue
        f2=lut.get((ab,ad,bd))
        if f2 is None:continue
        f3=lut.get((ab,ac,bc))
        if f3 is None:continue
        counts['all_faces_allowed']+=1
        if not local_clusters((ab,ac,ad,bc,bd,cd)):continue
        counts['passing_clusters']+=1
        r=[0]*len(typ);m=0
        for f in (f0,-f1,f2,-f3):
            if f:
                i=abs(f)-1;r[i]+=1 if f>0 else -1;m|=1<<i
        if any(r):
            counts['nonzero_relation_assignments']+=1
            R[normalize(r)[0]].add(m)
    central=normalize(tuple(2 if v==(0,0,0,2,0,0) else 1 if v==(1,0,0,-2,0,0)
                            else -1 if v==(1,0,0,2,0,0) else 0 for v in typ))[0]
    bad=[]
    for r in R:
        assert all(sum(n*v[i] for n,v in zip(r,typ))==0 for i in range(6))
        if sum(n*cochain(v)for n,v in zip(r,typ)):
            if r!=central:
                supp={v[3] for n,v in zip(r,typ) if n and v[1]==1 and abs(v[3])==2}
                assert supp=={-2,2}
            bad.append(r)
    assert len(bad)==3 and central in bad
    independent=(BASE[4],BASE[5],BASE[6],BASE[8],BASE[9],BASE[10])
    assert det(independent)!=0 and all(cochain(v)==0 for v in independent) and cochain(BASE[0])==1
    return dict(terminal_minor_tables=terminal_tables(),physical_assignments=13**6,
                coordinates=['a','b','p','j','left','right'],base=BASE,types=typ,counts=counts,
                functional=list(map(cochain,typ)), nonzero_syndromes=sorted(bad), central_relation=central,
                independent_zero_types=independent,independent_determinant=det(independent),
                relation_and_face_mask_cache=[dict(relation=r,face_masks=sorted(ms))for r,ms in sorted(R.items())])


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
