"""Eliminate an unrestricted fifth column by imposing cubic interpolation and tangency at one marked row."""
import argparse,gzip,itertools,json,math,time
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from asymmetric_campaign_registry import add
from asymmetric_report import certificate
from complete_four_by_four import align,put,rational_roots
from genus_two_intersections import sqrtq
from marked_census import read_census
from transpose_search import Registry,rational_square

def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):r[i+j]+=x*y
    return r

def lin(a,b,r):
    return [(a[i] if i<len(a) else 0)+r*(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]

def eliminant(rad):
    den=math.lcm(*(v.denominator for a in rad for v in a))
    A=[[int(v*den) for v in a] for a in rad];common=math.gcd(*(v for a in A for v in a));A=[[u//common for u in a] for a in A]
    H=lin(lin(A[0],A[1],1),lin(A[2],A[3],1),-1);p=mul(A[0],A[1]);q=mul(A[2],A[3])
    s=lin(mul(H,H),lin(p,q,1),-4);out=lin(mul(s,s),mul(p,q),-64)
    while out and not out[-1]:out.pop()
    assert out;gcd=math.gcd(*out)*(1 if out[-1]>0 else -1)
    return [v//gcd for v in out]

def params(rs,cs):
    norm=[math.prod(t+c for c in cs) for t in rs];den=[math.prod(t-s for j,s in enumerate(rs) if i!=j) for i,t in enumerate(rs)]
    for anchor,t in enumerate(rs):
        if not norm[anchor]:continue
        dl=[sum(1/(t-u) for j,u in enumerate(rs) if j!=anchor) if i==anchor else math.prod(t-u for j,u in enumerate(rs) if j not in (i,anchor))/den[i] for i in range(4)]
        v=dl[anchor]-sum(1/(t+c) for c in cs)/2
        rad=[]
        for j,s in enumerate(rs):
            if j==anchor:arr=mul([v*t-F(1,2),v],[v*t-F(1,2),v]);coeff=norm[j]
            else:arr=mul([t,F(1)],[s,F(1)]);coeff=norm[j]*dl[j]**2
            rad.append([coeff*w for w in arr])
        yield anchor,eliminant(rad),dl,den

def complete(rs,cs,C,k,dl,den):
    labels=[*cs,C];a=rs[k];Y=[math.prod(sqrtq(t+c) for c in labels) for t in rs]
    nz=[i for i,y in enumerate(Y) if y];out=set();drop=0
    if k not in nz:return out,drop
    df=sum(math.prod(a+l for h,l in enumerate(labels) if h!=j) for j in range(5))
    for sig in itertools.product([1,-1],repeat=len(nz)-1):
        signs=dict(zip(nz,(1,*sig)));ys=[y*signs.get(i,0) for i,y in enumerate(Y)]
        if 2*ys[k]*sum(u*b for u,b in zip(ys,dl))!=df:continue
        v=[y/D for y,D in zip(ys,den)];g3=sum(v);g2=sum((t-sum(rs))*b for t,b in zip(rs,v))
        if not g3:drop+=1;continue
        w=(1-2*g3*g2)/(g3*g3)-sum(rs)-a
        ok=all(rational_square(w+c) for c in labels)
        if C not in cs:assert ok
        out.add((w,ok))
    return out,drop

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for s in ['census','out']:ap.add_argument('--'+s,type=Path,required=True)
    ap.add_argument('--previous',type=Path,nargs='+',required=True);ap.add_argument('--cores',type=Path,nargs='*',default=[]);ap.add_argument('--only-cores',action='store_true');o=ap.parse_args()
    since=time.monotonic();gs,_=read_census(o.census);reg=Registry()
    for g in gs:reg.add(g['roots'],g['known'],{},1)
    for f in o.previous:
        for z in json.loads(f.read_bytes()):add(reg,z,{})
    work={};covered=set()
    for g in reg.grids:
        rr=sorted(g['known']);cols=[F(v*v) for v in g['roots']]
        for j,cc in enumerate(itertools.combinations(cols,4)):
            for d,(u,v) in enumerate(((rr,cc),(cc,rr))):
                key=align(u,v)
                if o.only_cores:covered.add(key)
                else:work.setdefault(key,('marked',g['id'],j,d))
    for f in o.cores:
        with gzip.open(f,'rb') as r:
            for i,line in enumerate(r):
                u,v=(list(map(F,x)) for x in json.loads(line))
                for d,(aa,bb) in enumerate(((u,v),(v,u))):
                    key=align(aa,bb)
                    if key not in covered:work.setdefault(key,(f.name,i,d))
    counts=Counter();rootcases=[];fresh=[];ww=[];sha=sha256();prime_counts=Counter()
    for (rs,cs),origin in work.items():
        counts['oriented_cores']+=1
        for k,pol,dl,den in params(rs,cs):
            roots,pr=rational_roots(pol);prime_counts[pr]+=1;counts['tangencies']+=1;counts['rational_roots']+=len(roots)
            sha.update((json.dumps([origin,k,list(map(str,pol)),pr,list(map(str,roots))],separators=(',',':'))+'\n').encode())
            cand=[]
            for C in roots:
                if not all(rational_square(C+t) for t in rs):continue
                counts['square_columns']+=1;sol,drop=complete(rs,cs,C,k,dl,den);counts['degree_drops']+=drop
                for w,ok in sol:
                    cand.append((str(C),str(w),ok));counts['signed_tangents']+=1;dc=C not in cs;dw=w not in rs
                    counts['new_column_'+str(dc)+'_new_row_'+str(dw)]+=1
                    meta=dict(source='tangent cubic completion',origin=origin,anchor=k,solved_column=str(C),residual_row=str(w))
                    if dc and dw and ok:
                        cert=certificate([*rs,w],[*cs,C]);ww.append(cert);print('FIVE',cert,flush=True)
                        Path(str(o.out)+'.fifth.json').write_text(json.dumps(ww)+'\n')
                    if dc:put(reg,rs,[*cs,C],meta,fresh)
                    if dw and all(rational_square(w+c) for c in cs):put(reg,cs,[*rs,w],meta,fresh)
            if roots:rootcases.append([origin,list(map(str,rs)),list(map(str,cs)),k,list(map(str,pol)),list(map(str,roots)),cand])
        if counts['oriented_cores']%10000==0:print('oriented cores',counts['oriented_cores'],'rational roots',counts['rational_roots'],'fresh',len(fresh),flush=True)
    src=[o.census,*o.previous,*o.cores]
    st=dict(inputs=[[f.name,sha256(f.read_bytes()).hexdigest()] for f in src],counts=counts,prime_obstructions=prime_counts,complete_digest=sha.hexdigest(),
            rational_cases=rootcases,new_charts=len(fresh),witnesses=ww+reg.witnesses,seconds=time.monotonic()-since)
    Path(str(o.out)+'.json').write_text(json.dumps(st,separators=(',',':'))+'\n');Path(str(o.out)+'.seeds.json').write_text(json.dumps(fresh,separators=(',',':'))+'\n')
    print(dict(counts),'fresh',len(fresh),'five',len(st['witnesses']),flush=True)
if __name__=='__main__':main()
