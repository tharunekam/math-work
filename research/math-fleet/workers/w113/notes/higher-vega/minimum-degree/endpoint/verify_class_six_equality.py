"""Classify equality in the independently registered class-six 1/54 certificate."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Q
from itertools import permutations
from pathlib import Path
from hashlib import sha256
import json
from verify_class_six_sharp import read, exact_center, SOURCE

HERE = Path(__file__).resolve().parent
SCALE = 5184
DEN = 72
TARGET = 2*SCALE*SCALE//54
assert TARGET*54 == 2*SCALE*SCALE
CAP_SHA = "5cd8f67e0f7fec94d665168589c3a69ba55006b829b5736ae731083f8b6f204a"

def exact(n,d):
    v,r=divmod(n,d)
    assert r==0
    return v

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def adjacency(types):
    return tuple(tuple(i for i,t in enumerate(types) if not (t&x)) for x in types)

def near(x,neigh):
    return tuple(sum(x[i] for i in row) for row in neigh)

def physical(cell,b):
    assert len(b)==len(cell["vertices"]) and min(b)>=0 and sum(b)==DEN
    w=tuple(sum(Q(t,DEN)*Q(v[i])*SCALE for t,v in zip(b,cell["vertices"])) for i in range(len(cell["types"])))
    return tuple(exact(q.numerator,q.denominator) for q in w)

def selector(w, row):
    mask,p=row
    n=len(w)
    assert 0<=mask<1<<n and (-1<=p<n) and (p<0 or not(mask>>p&1))
    x=[v if mask>>i&1 else 0 for i,v in enumerate(w)]
    residual=SCALE//2-sum(x)
    if p<0:
        assert residual==0
    else:
        assert 0<=residual<=w[p]
        x[p]=residual
    assert sum(x)==SCALE//2 and all(0<=v<=u for v,u in zip(x,w))
    return x

def extract(cell, packet):
    m=len(cell["vertices"])
    neigh=adjacency(cell["types"])
    orders=packet["orders"]
    all_faces=set()
    assert sorted(tuple(t[0]) for t in packet["simplices"])==list(permutations(range(m)))
    @lru_cache(None)
    def vectors(b,k):
        w=physical(cell,b)
        left=SCALE//2
        x=[0]*len(w)
        assert sorted(orders[k])==list(range(len(w)))
        for i in orders[k]:
            x[i]=min(w[i],left)
            left-=x[i]
        assert left==0
        return x,near(x,neigh)
    @lru_cache(None)
    def cross(b,c,k):
        return dot(vectors(b,k)[0],vectors(c,k)[1])
    def visit(B,node):
        if "edge" in node:
            i,j=node["edge"]
            t=Q(node.get("right_weight","1/2"))
            h=t.numerator
            d=t.denominator
            assert 0<h<d
            q=tuple(exact((d-h)*a+h*z,d) for a,z in zip(B[i],B[j]))
            for k,child in zip((i,j),node["children"]):
                new=B.copy()
                new[k]=q
                visit(new,child)
            return
        mix=node["mixture"]
        tot=sum(p for p,_ in mix)
        assert tot and all(p>0 for p,_ in mix)
        M=[[sum(p*cross(b,c,k) for p,k in mix) for c in B] for b in B]
        assert all(x<=tot*TARGET for row in M for x in row)
        for mask in range(1,1<<m):
            ix=[i for i in range(m) if mask>>i&1]
            if all(M[i][j]==tot*TARGET for i in ix for j in ix):
                assert len(ix)<=2
                all_faces.add(tuple(sorted(B[i] for i in ix)))
    for perm,node in packet["simplices"]:
        B=[tuple(exact(DEN,r) if j in perm[:r] else 0 for j in range(m)) for r in range(1,m+1)]
        visit(B,node)
    return all_faces

def segment_id(mask,b):
    if mask not in (108,147):
        return None
    if b[0]==b[1]==24 and b[2]+b[3]==24:
        return "first"
    if b[2]==b[3]==24 and b[0]+b[1]==24:
        return "last"
    return None

def profile(cell):
    """Check every pivot policy on the entire first equality segment of support 108."""
    n=len(cell["types"])
    ends=[physical(cell,b) for b in [(24,24,24,0),(24,24,0,24)]]
    a=[exact(18*k,SCALE) for k in ends[0]]
    b=[exact(18*k,SCALE)-x for k,x in zip(ends[1],a)]
    assert sum(a)==18 and sum(b)==0 and all(x>=0 and x+y>=0 for x,y in zip(a,b))
    rows=[sum(1<<i for i in v) for v in adjacency(cell["types"])]
    assert all(sum(a[i] for i in range(n) if r>>i&1)==6 and sum(b[i] for i in range(n) if r>>i&1)==0 for r in rows)
    N=1<<n
    A,B,C0,C1,C2=([0]*N for _ in range(5))
    for h in range(1,N):
        lb=h&-h
        j=lb.bit_length()-1
        rest=h-lb
        neighbors=rest&rows[j]
        A[h],B[h]=A[rest]+a[j],B[rest]+b[j]
        C0[h]=C0[rest]+a[j]*A[neighbors]
        C1[h]=C1[rest]+a[j]*B[neighbors]+b[j]*A[neighbors]
        C2[h]=C2[rest]+b[j]*B[neighbors]
    @lru_cache(None)
    def interval(r0,r1,s0,s1):
        lo,hi=Q(0),Q(1)
        for v,k in ((r0,r1),(s0,s1)):
            if k>0: lo=max(lo,Q(-v,k))
            elif k<0: hi=min(hi,Q(-v,k))
            elif v<0: return None
        return (lo,hi) if lo<=hi else None
    groups=Counter()
    for h in range(N):
        r0,r1=9-A[h],-B[h]
        for p in range(n):
            if h>>p&1: continue
            d=interval(r0,r1,a[p]-r0,b[p]-r1)
            if d is None: continue
            k=h&rows[p]
            g=(C0[h]+r0*A[k]-6,C1[h]+r0*B[k]+r1*A[k],C2[h]+r1*B[k])
            groups[d,g]+=1
    for ((lo,hi),(c0,c1,c2)),multiplicity in groups.items():
        tests=[lo,hi]
        if c2>0:
            at=Q(-c1,2*c2)
            if lo<at<hi: tests.append(at)
        assert multiplicity>0 and all(c0+t*(c1+t*c2)>=0 for t in tests)
    assert sum(groups.values())==228392 and len(groups)==1214
    return dict(physical_types=cell["types"],constant=a,linear=b,scale=18,
                feasible_pivot_policies=sum(groups.values()),distinct_interval_polynomials=len(groups),
                minimum_edges_under_scaling=6,regular_degree_under_scaling=6)

def check_class_and_all_edges(cell,packet):
    types=cell["types"];neigh=adjacency(types);n=len(types)
    rows=[sum(1<<i for i in nb) for nb in neigh]
    assert len(set(rows))==n
    assert all(not(r & rows[j]) for i,r in enumerate(rows) for j in neigh[i])
    assert all((r>>j&1) or (r&s) for r in rows for j,s in enumerate(rows))
    from verify_class_six_sharp import SLOT_ROWS
    assert set(SLOT_ROWS).issubset(types)
    assert all(sum((r>>types.index(s))&1 for s in SLOT_ROWS)==4 for r in rows)
    d3=[0,1,4,8,13,15]
    assert all(sum((r>>j)&1 for j in d3)<=2 for r in rows)
    b0=(24,24,24,0);b1=(24,24,0,24);bm=(24,24,12,12)
    w0,wm,w1=[physical(cell,b) for b in (b0,bm,b1)]
    iso=packet["parameter_reversal"]
    assert sorted(iso)==list(range(n))
    for i,j in enumerate(iso):
        assert (w0[i],w1[i])==(w1[j],w0[j])
        assert all(bool(types[i]&types[k])==bool(types[j]&types[iso[k]]) for k in range(n))
    U=[set() for _ in range(3)]
    halves=packet["all_edge_minimizers"]
    assert len(set(map(tuple,halves)))==len(halves)==24
    for h in halves:
        X=[selector(w,h) for w in (w0,wm,w1)]
        assert all(x+y==2*z for x,y,z in zip(X[0],X[2],X[1]))
        for k,x in enumerate(X):
            assert dot(x,near(x,neigh))==TARGET
            U[k].update((i,j) for i in range(n) if x[i]>0 for j in neigh[i] if j>i and x[j]>0)
    for edges,w in zip(U,(w0,wm,w1)):
        assert edges=={(i,j) for i in range(n) if w[i]>0 for j in neigh[i] if j>i and w[j]>0}
    return dict(distinct_neighborhoods=len(set(rows)),regular_interior=True,D3_obstruction=d3,
                affine_halves=len(halves),all_edges_covered_at_endpoints_and_interior=list(map(len,U)),
                parameter_reflection="t->1-t")

def main():
    cells,ch=read(HERE/"landmark-six-clipped.json")
    upper,uh=read(HERE/"class-six-sharp.json")
    eq,eh=read(HERE/"class-six-equality.json")
    assert ch==SOURCE and uh==CAP_SHA and eq["coordinate_denominator"]==DEN
    cells={c["mask"]:c for c in cells}
    faces={x["mask"]:extract(cells[x["mask"]],x) for x in upper["cells"]}
    vset={(m,f[0]) for m,ff in faces.items() for f in ff if len(f)==1}
    eset={(m,f) for m,ff in faces.items() for f in ff if len(f)==2}
    gotv={(x["mask"],tuple(x["b"])) for x in eq["vertices"]}
    gote={(x["mask"],tuple(sorted(map(tuple,x["f"])))) for x in eq["edges"]}
    assert gotv==vset and len(eq["vertices"])==len(vset)==80
    assert gote==eset and len(eq["edges"])==len(eset)==38
    base=cells[3]
    reference=exact_center(base)
    rw=physical(base,(24,24,24));rt=base["types"]
    constants=profile(cells[108])
    coverage=check_class_and_all_edges(cells[108],eq)
    static=Counter()
    pos=Counter()
    positive_singletons=[]
    names={}
    for x in eq["segment_isomorphisms"]:
        m,side=x["m"],x["l"]
        assert not x["rev"]
        ends=[tuple(v*24 for v in w) for w in x["S"]]
        assert all(segment_id(m,b)==side for b in ends)
        assert {min(b) for b in ends}=={0} and ends[0]!=ends[1]
        names[m,side]=ends
        iso=x["v"];target=cells[m];orig=cells[108];n=len(iso)
        assert sorted(iso)==list(range(n))
        for old,new in zip(((24,24,24,0),(24,24,0,24)),ends):
            w=physical(orig,old);u=physical(target,new)
            for i,j in enumerate(iso):
                assert w[i]==u[j] and all(bool(orig["types"][i]&orig["types"][k])==bool(target["types"][j]&target["types"][iso[k]]) for k in range(n))
    assert set(names)=={(m,k) for m in (108,147) for k in ("first","last")}
    for x in eq["vertices"]:
        m=x["mask"];c=cells[m];b=x["b"];w=physical(c,b);neigh=adjacency(c["types"])
        h=selector(w,x["half"]);energy=dot(h,near(h,neigh))
        if x["kind"]=="strict":
            assert energy<TARGET
        else:
            assert x["kind"]=="equality" and energy==TARGET
            if "center_isomorphism" in x:
                active=[i for i,u in enumerate(w) if u>0]
                iso=x["center_isomorphism"]
                assert sorted(iso)==list(range(len(active))) and len(iso)==len(rt)
                for i,k in enumerate(iso):
                    j=active[k]
                    assert rw[i]==w[j]
                    assert all(bool(rt[i]&rt[l])==bool(c["types"][j]&c["types"][active[iso[l]]]) for l in range(len(rt)))
            else:
                assert segment_id(m,b) is not None
            if min(w)>0 and segment_id(m,b) is None:
                positive_singletons.append((m,b))
        static[x["kind"]]+=1
    for x in eq["edges"]:
        m=x["mask"];c=cells[m];f=x["f"]
        if x["kind"]=="strict":
            x0,x1=[selector(physical(c,b),r) for b,r in zip(f,x["halves"])]
            y0,y1=[near(z,adjacency(c["types"])) for z in (x0,x1)]
            v=[dot(x0,y0),dot(x0,y1),dot(x1,y1)]
            assert max(v)<=TARGET and min(v)<TARGET
        else:
            assert x["kind"]=="equality" and segment_id(m,f[0]) is not None and segment_id(m,f[0])==segment_id(m,f[1])
        pos[x["kind"]]+=1
    assert sorted(m for m,_ in positive_singletons)==[3,12,96,144]
    print(json.dumps(dict(base_blob_sha256=ch,upper_packet_sha256=uh,equality_packet_sha256=eh,
              checker_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
              extracted_tight_vertices=len(vset),extracted_tight_edges=len(eset),
              point_decisions=static,edge_decisions=pos,positive_isolated_occurrences=positive_singletons,
              full_segment_count=len(names),finite_edge_coverage=coverage,representative_segment_lower=constants,center_minimum=reference["minimum"]),
              sort_keys=True,separators=(",",":")))

if __name__=="__main__":
    main()
