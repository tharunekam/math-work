"""Screen bounded rational multipliers, enlarge their Pythagorean intersections on an elliptic curve, and seek orbit four-cycles."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import hashlib,json,math,subprocess,time
from asymmetric_report import certificate
from catalog_external_seeds import normalize
from exotic_d1 import root,h
from exotic_elliptic import plus
from transpose_search import rational_square

def expand(m,data,limit,terms,mult,nbasis):
    initial=set(data);initial.update(1/(m*t) for t in tuple(initial))
    # Reciprocal partners differ by rational two-torsion on this curve.
    reps=sorted({min(t,1/(m*t)) for t in initial},key=lambda z:(h(z),z))[:nbasis]
    r2=m*m;c2=1+r2
    points=[]
    for t in reps:
        X=1/(t*t);Y=root(X)*root(X+1)*root(X+r2)
        assert Y*Y==X*(X+1)*(X+r2)
        points.append((X,Y))
    vals=set(initial);seen=set()
    def accept(q):
        if q is None:return
        x,y=q
        if x<=0 or h(x)>limit or x in seen:return
        seen.add(x);assert y*y==x*(x+1)*(x+r2) and all(rational_square(z) for z in [x,x+1,x+r2])
        t=1/root(x);assert rational_square(1+t*t) and rational_square(1+(m*t)**2)
        vals.update([t,1/(m*t)])
    for i,P in enumerate(points):
        T=None
        for _ in range(mult):T=plus(T,P,c2,r2);accept(T)
        for j in range(i+1,len(points)):
            Q=points[j]
            for sign in [1,-1]:
                S=plus(P,(Q[0],sign*Q[1]),c2,r2);accept(S)
                if terms==3:
                    for R in points[j+1:]:
                        for e in [1,-1]:accept(plus(S,(R[0],e*R[1]),c2,r2))
    return sorted(vals),len(reps)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ['engine','collision','out']:p.add_argument('--'+n,type=Path,required=True)
    for n in ['multiplier-height','parameter-height','min-points','terms','multiples','basis','bits']:p.add_argument('--'+n,type=int,required=True)
    o=p.parse_args();ms=sorted({F(n,d) for n in range(2,o.multiplier_height+1) for d in range(1,n) if math.gcd(n,d)==1})
    encoded=''.join(f'{i} {m.numerator} {m.denominator}\n' for i,m in enumerate(ms)).encode()
    start=time.monotonic();run=subprocess.run([o.engine.resolve(),str(o.parameter_height)],input=encoded,capture_output=True,check=True)
    data=defaultdict(set);blocks=[]
    for line in run.stdout.decode().splitlines():
        tag,*ff=line.split();nums=list(map(int,ff))
        if tag=='block':blocks.append(nums);continue
        i,n,d=nums;t=F(n,d);assert rational_square(1+t*t) and rational_square(1+(ms[i]*t)**2)
        data[i].add(t)
    gtime=time.monotonic()-start;start=time.monotonic();families=[];witnesses=[];near=[]
    rp=Path(str(o.out)+'.raw')
    with rp.open('wb') as f:
        solver=subprocess.Popen([o.collision.resolve()],stdin=subprocess.PIPE,stdout=f)
        assert solver.stdin
        for i,ts in sorted(data.items()):
            m=ms[i];original=ts|{1/(m*t) for t in ts}
            if len(original)<o.min_points:continue
            values,nb=expand(m,original,o.bits,o.terms,o.multiples,o.basis)
            family=' '.join(map(str,[i,m,len(values),*values]))+'\n'
            solver.stdin.write(family.encode())
            families.append(dict(index=i,multiplier=str(m),source_points=len(ts),full_initial=len(original),basis=nb,
                                 enlarged=len(values),points_sha256=hashlib.sha256(family.encode()).hexdigest()))
        solver.stdin.close()
        if solver.wait():raise RuntimeError('product graph')
    ftime=time.monotonic()-start;groups={v['index']:v for v in families}
    for row in rp.read_text().splitlines():
        kind,*ff=row.split();i=int(ff[0])
        if kind=='group':
            n,q,c,e=map(int,ff[1:]);assert n==groups[i]['enlarged'];groups[i].update(product_pairs=q,hash_ties=c,equalities=e);continue
        z,x,w,t=map(F,ff[1:]);C=z
        L=sorted({z,1/z,x,1/x});R=sorted({w,1/w,t,1/t})
        assert all(rational_square(v/C) for v in L+R) and all(rational_square(1+v*y) for v in L for y in R)
        rr=[F(0),*[C/v for v in L]];cc=[F(0),*[C*v for v in R]]
        if kind=='five':
            fs=certificate(rr,cc);witnesses.append(fs);print('FIVE',json.dumps(fs),flush=True)
        else:near.append(normalize(cc,rr,dict(source='Pythagorean multiplier orbit',index=i,multiplier=str(ms[i]))))
    out=dict(multiplier_height=o.multiplier_height,parameter_height=o.parameter_height,min_points=o.min_points,terms=o.terms,
             multiples=o.multiples,basis_limit=o.basis,height_bits=o.bits,initial_multipliers=len(ms),generation_seconds=gtime,
             elliptic_and_collision_seconds=ftime,blocks=blocks,initial_sha256=hashlib.sha256(run.stdout).hexdigest(),
             families=families,near=len(near),witnesses=witnesses)
    Path(str(o.out)+'.json').write_text(json.dumps(out,indent=2)+'\n')
    Path(str(o.out)+'.seeds.json').write_text(json.dumps(near,indent=2)+'\n')
    print('multipliers',len(ms),'enlarged',len(families),'values',sum(r['enlarged'] for r in families),
          'product pairs',sum(r['product_pairs'] for r in families),'near',len(near),'five',len(witnesses))
if __name__=='__main__':main()
