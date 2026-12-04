"""Exact, bounded two-isogeny transport and integer rebasing for two marked cubic curves."""
import json, math, sys, itertools, hashlib
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
D=Path(__file__).resolve().parent
I=D.parent/'independent-route'
sys.path.insert(0,str(I))
from cremona_generators import add,visit
from gcd_cliques import gcd
from cremona_generators import scaled
import csv,gzip
from sympy import factorint

def square(x):
    if x<0:return None
    n,d=math.isqrt(x.numerator),math.isqrt(x.denominator)
    return F(n,d) if n*n==x.numerator and d*d==x.denominator else None

def size(x):return max(x.numerator.bit_length(),x.denominator.bit_length())
def digest(xs):return hashlib.sha256(('\n'.join(map(str,sorted(xs)))+'\n').encode()).hexdigest()
def bc(rs):return -sum(rs),sum(x*y for x,y in itertools.combinations(rs,2))
def orbit(p,rs):
    B,C=bc(rs)
    return set(add(p,t,B,C) for t in [None,*[(r,F(0)) for r in rs]])

def pool(seeds,rs,radius,cap):
    B,C=bc(rs);two=[None,*[(r,F(0)) for r in rs]]
    return visit(seeds,radius,B,C,[None],two,cap)

def signed_pool(xs,rs):
    for x in xs:
        y=square(math.prod(x-r for r in rs))
        assert y is not None
        yield x,y

def target_direct(rs,offset=8192,qmax=16):
    ntested=0;found=[]
    for q in range(1,qmax+1):
        origins=[int(r)*q*q for r in rs]
        windows=[]
        for r in origins:
            low=max(0,r-offset);high=r+offset
            if windows and low<=windows[-1][1]+1:windows[-1]=(windows[-1][0],max(high,windows[-1][1]))
            else:windows.append((low,high))
        for lo,hi in windows:
            for p in range(lo,hi+1):
                if math.gcd(p,q)!=1:continue
                val=math.prod(p-r for r in origins)
                if val<=0:continue
                ntested+=1;w=math.isqrt(val)
                if w*w==val:found.append((F(p,q*q),F(w,q**3)))
    return ntested,found

def rubinstein(roots):
    B,C=bc(roots); inv=16*(B*B-3*C)
    discriminant=16*math.prod((x-y)**2 for x,y in itertools.combinations(roots,2))
    j=inv**3/discriminant
    counts={};matches=[]
    for path in sorted(I.glob('rubinstein-*.tsv.gz')):
        n=0
        with gzip.open(path,'rt') as f:
            for row in csv.DictReader(f,delimiter='\t'):
                A,b,c,d,e=json.loads(row['a_invs']);b2=A*A+4*b;b4=A*c+2*d;b6=c*c+4*e
                b8=(b2*b6-b4*b4)//4
                delta=-b2*b2*b8-8*b4**3-27*b6*b6+9*b2*b4*b6
                if (b2*b2-24*b4)**3==j*delta:matches.append(row['a_invs'])
                n+=1
        counts[path.name]=n
    return dict(j=str(j),rows=counts,same_j=matches)

def classify(points,roots,fresh,minimum):
    """Complete affine rebasing of eligible marked sets; finite cap recorded explicitly."""
    result=[]
    for sign in (1,-1):
        rs=sorted(sign*r for r in roots);low,mid,high=rs;spread=high-low
        vals=sorted((sign*x-low,x in fresh) for x in points if sign*x>high)
        # Each new model must use at least one explicitly new marker. Place fresh markers
        # first so that each eligible clique is counted once under its first marker.
        vals.sort(key=lambda z:not z[1]);xs=[v for v,new in vals]
        neighbors=[set() for _ in vals]
        for j,v in enumerate(xs):
            for i in range(j):
                u=xs[i]
                if math.gcd(u.numerator,v.numerator)*math.gcd(u.denominator,v.denominator)*spread.denominator>spread.numerator*u.denominator*v.denominator:neighbors[i].add(j)
        seen=set();caps=[];models={};nc=0
        def walk(depth,front,g):
            nonlocal nc
            if depth==minimum:
                nc+=1
                if g in seen:return
                seen.add(g);total=int(g/spread)
                if total>1000000:caps.append(str(g));return
                for k in range(1,total+1):
                    q=low+g/k
                    if q<=high:continue
                    ds=[q-r for r in rs]
                    delta=F(math.lcm(*(d.numerator for d in ds)),math.gcd(*(d.denominator for d in ds)))
                    abc=tuple(sorted(int(delta/d) for d in ds))
                    assert len(set(abc))==3 and all(delta/d==int(delta/d) for d in ds)
                    hits=[];newhits=[]
                    for v,new in vals:
                        h=(low+v-q)/delta
                        if h<=0 or h.denominator!=1:continue
                        x=h.numerator;val=math.prod(a*x+1 for a in abc)
                        if math.isqrt(val)**2==val:
                            hits.append(x)
                            if new:newhits.append(x)
                    if len(hits)>=minimum and newhits:models[abc]=sorted(hits)
                return
            if len(front)<minimum-depth:return
            for i in front:
                gg=gcd(g,xs[i])
                if gg>spread:walk(depth+1,front&neighbors[i],gg)
        for i,(_,new) in enumerate(vals):
            if new:walk(1,neighbors[i],xs[i])
        result.append(dict(sign=sign,points=len(xs),fresh=sum(n for v,n in vals),edges=sum(map(len,neighbors)),cliques=nc,gcds=len(seen),capped=caps,models=[dict(abc=key,xs=v) for key,v in sorted(models.items())]))
    return result

def run(inp):
    abc=inp['source'];C=math.prod(abc);src=sorted(F(-a*b) for a,b in itertools.combinations(abc,2))
    e=src[-1];a,b=[e-s for s in src[:-1]];A=a+b;B=a*b
    rs=list(map(F,inp['target_roots']));co=bc(rs)
    def image(P):
        if P is None or P[0]==e:return None
        X,Y=P;u=X-e;v=u+A+B/u;w=Y*(1-B/u**2)
        assert v==(Y/u)**2 and w*w==math.prod(v-r for r in rs)
        return v,w
    source=[]
    for row in inp['images']:
        x=row['source_x'];y=math.isqrt(math.prod(a*x+1 for a in abc))
        p=F(C*x),F(C*y);source.append(p)
        assert image(p)==(F(row['image_x']),F(row['image_y']))
    imseed=dict((image(p)[0],image(p)) for p in source);sources=pool(source,src,3,240)
    projected={image(p)[0] for p in signed_pool(sources,src) if p[0]!=e}
    explicit=pool(list(imseed.values()),rs,3,288)
    clipped_source_images=0
    for p in signed_pool(projected,rs):
        oo={z[0] for z in orbit(p,rs) if z}
        if min(map(size,oo))<=288:
            assert oo<=explicit
        else:clipped_source_images+=1
    tested,direct=target_direct(rs)
    direct_new=[p for p in direct if p[0] not in explicit]
    def key(p):return size(p[0]),p[0]
    # Choose small direct generators stratified by new orbits, then test membership in
    # a modest generated ball to avoid wasting coordinates on evident dependencies.
    selected=[];known=explicit
    for p in sorted(direct_new,key=key):
        if p[0] in known:continue
        selected.append(p);known=pool([*imseed.values(),*selected],rs,3,288)
        if len(selected)==3:break
    points=known|explicit
    for p in direct:points.update(z[0] for z in orbit(p,rs) if z)
    # Exact rare halving test, first on small generator representatives and their
    # translates. Every candidate half is verified by doubling.
    halves={}
    for p in [*direct,*imseed.values()]:
        for z in orbit(p,rs):
            if z is None:continue
            a,b,c=[square(z[0]-r) for r in rs]
            if None in (a,b,c):continue
            for e1,e2,e3 in itertools.product([-1,1],repeat=3):
                asgn,bsgn,csgn=e1*a,e2*b,e3*c
                if asgn*bsgn*csgn!=-z[1]:continue
                xx=z[0]+asgn*bsgn+asgn*csgn+bsgn*csgn;yy=square(math.prod(xx-r for r in rs))
                if yy is None:continue
                for y in [yy,-yy]:
                    pp=(xx,y)
                    if add(pp,pp,*co)==z:halves[xx]=pp
    for p in halves.values():points.update(z[0] for z in orbit(p,rs) if z)
    # Additional finite layer around the selected directly found seeds. This is
    # an extension on the quotient, independent of the bounded source traversal.
    for pp in sorted(halves.values(),key=key):
        if pp[0] not in known and len(selected)<4:
            selected.append(pp);known=pool([*imseed.values(),*selected],rs,3,288);points|=known
    outside=abc[0]==1
    deliberate={'enabled':False}
    if not outside:
        # Generate and retain ONLY genuinely new points from two independent marked
        # generators. The second case is inside the earlier conductor range.
        basis=[next(p for p in direct if p[0]==v) for v in [49,169]]
        raw=pool(basis,rs,9,300)
        multiples=[scaled(p,10,*co) for p in basis]
        raw.update(z[0] for p in multiples for z in orbit(p,rs) if z)
        newer=set()
        for p in signed_pool(raw,rs):
            oo={z[0] for z in orbit(p,rs) if z}
            h=min(size(4*(x-2153)) for x in oo)
            if 240<h<=288:newer|=oo
        points|=newer
        deliberate={'enabled':True,'source':'directly found X=49 and 169','L1_radius':9,'extra_multiples':[10,10],
            'new_orbit_bit_interval':[241,288],'new_points':len(newer),'new_points_sha256':digest(newer)}
    high=set()
    # Global minimal second model is X_min=X-2153, Y_min=Y, hence old search used 4*X_min.
    # Only mark a point fresh if its WHOLE orbit lies above the 240-bit old-curve cap.
    orbits=set()
    for p in signed_pool(points,rs):
        oo=frozenset(z[0] for z in orbit(p,rs) if z);assert oo<=points
        if oo in orbits:continue
        orbits.add(oo)
        if outside or all(size(4*(z-2153))>240 for z in oo):high|=oo
    tag='case-1' if outside else 'case-2'
    compact=''.join(f'{x.numerator}\t{x.denominator}\t{int(x in high)}\n' for x in sorted(points))
    (D/(tag+'-marks.tsv.gz')).write_bytes(gzip.compress(compact.encode(),mtime=0))
    odd=set(factorint(math.prod(int(y-x) for x,y in itertools.combinations(rs,2))))-{2}
    return dict(source=abc,source_abc_roots=list(map(str,src)),target=list(map(str,rs)),rubinstein=rubinstein(rs),
        odd_multiplicative_primes=sorted(odd),odd_conductor=math.prod(odd),
        source_input_points=len(source),distinct_input_image_x=len(imseed),source_l1_radius=3,source_orbit_cap=240,
        source_abscissae=len(sources),source_including_infinity=len(sources)+1,distinct_transported_finite_x=len(projected),
        transported_image_including_infinity=len(projected)+1,first_target_ball_with_torsion=len(explicit),source_images_above_target_cap=clipped_source_images,
        target_direct_search=dict(qmax=16,offset=8192,eligible_candidates=tested,solutions=len(direct),new_over_source_plus_full_torsion=len(direct_new),direct_points=[[str(x),str(y)] for x,y in direct]),
        selected_points=[[str(x),str(y)] for x,y in selected],verified_half_abscissae=len(halves),final_pool=len(points),target_orbit_bitcap=288,target_l1_radius=3,
        finite_pool_sha256=digest(points),qualifying_new=len(high),fresh_sha256=digest(high),target_orbits=len(orbits),
        deliberate_new_coverage=deliberate,thresholds={str(n):classify(points,rs,high,n) for n in [6,4]})
if __name__=='__main__':
    cases=json.loads((D.parent/'next-families-independent/isogeny-seeds.json').read_text())
    for i,case in enumerate(cases):
        out=run(case)
        (D/f'case-{i+1}.json').write_text(json.dumps(out,indent=2)+'\n')
        print(i+1,out['source_abscissae'],out['distinct_transported_finite_x'],out['first_target_ball_with_torsion'],out['final_pool'],out['qualifying_new'],out['thresholds'],flush=True)
