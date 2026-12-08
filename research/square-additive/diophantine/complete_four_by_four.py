"""Solve the signed quadratic-interpolation condition for an unrestricted rational fifth column of a 4x4."""
import argparse,itertools,json,math,time
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from sympy import Poly,ZZ,Symbol
from asymmetric_campaign_registry import add
from asymmetric_report import certificate
from catalog_external_seeds import normalize
from genus_two_intersections import multiply,sqrtq
from marked_census import read_census
from transpose_search import Registry,rational_square

X=Symbol('x')
PRIMES=tuple(p for p in range(3,190) if all(p%d for d in range(2,math.isqrt(p)+1)))
def align(rs,cs):
    rs=sorted(rs);cs=sorted(cs);a=rs[0]
    unit=next(z+a for z in cs if z+a>0)
    assert rational_square(unit)
    return tuple((r-a)/unit for r in rs),tuple((c+a)/unit for c in cs)

def addpoly(a,b,s=1):
    return [(a[i] if i<len(a) else 0)+s*(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]

def poly(rs,cs):
    A=[]
    for i,t in enumerate(rs):
        den=math.prod(t-s for j,s in enumerate(rs) if i!=j)
        a=math.prod(t+c for c in cs)/(den*den);A.append([a*t,a])
    pq=multiply(A[0],A[1]);uv=multiply(A[2],A[3]);H=addpoly(addpoly(A[0],A[1]),addpoly(A[2],A[3]),-1)
    inner=addpoly(multiply(H,H),addpoly(pq,uv),-4)
    out=addpoly(multiply(inner,inner),multiply(pq,uv),-64)
    while out and not out[-1]:out.pop()
    assert out
    den=math.lcm(*(a.denominator for a in out));v=[int(a*den) for a in out];d=math.gcd(*v)
    return tuple(x//(d if v[-1]>0 else -d) for x in v)

def rational_roots(v):
    if len(v)==1:return [],-1
    if len(v)==2:return [F(-v[0],v[1])],0
    for p in PRIMES:
        if v[-1]%p==0:continue
        a=[c%p for c in reversed(v)]
        for x in range(p):
            h=0
            for c in a:h=(h*x+c)%p
            if not h:break
        else:return [],p
    roots=Poly.from_list(list(reversed(v)),gens=X,domain=ZZ).ground_roots()
    rr=sorted(F(int(z.p),int(z.q)) for z in roots)
    assert all(sum(x*r**j for j,x in enumerate(v))==0 for r in rr)
    return rr,0

def signed_candidates(rs,cs,C):
    labels=[*cs,C];yy=[math.prod(sqrtq(t+c) for c in labels) for t in rs]
    den=[math.prod(t-s for j,s in enumerate(rs) if i!=j) for i,t in enumerate(rs)]
    nonzero=[i for i,y in enumerate(yy) if y];result=set()
    for z in itertools.product((1,-1),repeat=len(nonzero)-1):
        signs=dict(zip(nonzero,(1,*z)));parts=[signs.get(i,0)*y/v for i,(y,v) in enumerate(zip(yy,den))]
        if sum(parts):continue
        g2=sum(a*t for a,t in zip(parts,rs));w=g2*g2-sum(labels)-sum(rs)
        result.add(w)
    return result

def search_one(rs,cs):
    v=poly(rs,cs);roots,p=rational_roots(v);candidates=[]
    for C in roots:
        if not all(rational_square(C+t) for t in rs):continue
        ww=signed_candidates(rs,cs,C)
        assert ww
        for w in ww:
            ok=all(rational_square(w+c) for c in [*cs,C])
            if C not in cs:assert ok
            candidates.append((C,w,ok))
    return v,roots,p,candidates

def put(reg,rs,cs,meta,new):
    z=normalize(cs,rs,meta);before=len(reg.grids);k=add(reg,z,meta)
    if before==k:new.append(z)
    return k

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for n in ['census','out']:ap.add_argument('--'+n,type=Path,required=True)
    ap.add_argument('--previous',nargs='+',type=Path,required=True);ap.add_argument('--extra-cores',type=Path);ap.add_argument('--only-cores',action='store_true');opt=ap.parse_args();start=time.monotonic();gs,_=read_census(opt.census);reg=Registry()
    for g in gs:reg.add(g['roots'],g['known'],{},1)
    for f in opt.previous:
        for row in json.loads(f.read_bytes()):add(reg,row,{})
    initial=len(reg.grids);work={};already=set()
    for g in list(reg.grids):
        rs=sorted(g['known']);cc=[F(x*x) for x in g['roots']]
        for omit in range(5):
            cols=[x for j,x in enumerate(cc) if j!=omit]
            for d,(a,b) in enumerate(((rs,cols),(cols,rs))):
                key=align(a,b);tag=('marked',g['id'],omit,d)
                if opt.only_cores:already.add(key)
                else:work.setdefault(key,tag)
    if opt.extra_cores:
        import gzip
        for i,line in enumerate(gzip.decompress(opt.extra_cores.read_bytes()).splitlines()):
            a,b=json.loads(line);a=list(map(F,a));b=list(map(F,b));assert all(rational_square(x+y) for x in a for y in b)
            for d,(rr,cc) in enumerate(((a,b),(b,a))):
                key=align(rr,cc)
                if key not in already:work.setdefault(key,('extra',i,d))
    counts=Counter();fresh=[];ww=[];audit=[];content=sha256();moduli=Counter();rational_cases=[]
    for (rs,cs),origin in work.items():
        v,rr,p,cc=search_one(rs,cs);counts['oriented_cores']+=1;counts['degree_'+str(len(v)-1)]+=1
        counts['rational_column_roots']+=len(rr);counts['cols_with_square_roots']+=len({x for x,y,ok in cc})
        counts['signed_candidates']+=len(cc);moduli[p]+=1
        content.update((json.dumps([list(map(str,rs)),list(map(str,cs)),list(map(str,v)),p,list(map(str,rr))],separators=(',',':'))+'\n').encode())
        if rr:rational_cases.append([origin,list(map(str,rs)),list(map(str,cs)),list(map(str,v)),list(map(str,rr)),[[str(C),str(w),ok] for C,w,ok in cc]])
        for C,w,ok in cc:
            dc=C not in cs;dw=w not in rs;counts['new_col_'+str(dc)+'_new_row_'+str(dw)]+=1
            meta=dict(source='signed quadratics on four by four',origin=origin,column=str(C),residual=str(w))
            if dc and dw and ok:
                cert=certificate([*rs,w],[*cs,C]);ww.append(cert);print('FIVE',json.dumps(cert),flush=True)
                Path(str(opt.out)+'.fifth.json').write_text(json.dumps(ww)+'\n')
            if dc:put(reg,rs,[*cs,C],meta,fresh)
            if dw and all(rational_square(w+c) for c in cs):put(reg,cs,[*rs,w],meta,fresh)
        if counts['oriented_cores']%25000==0:print('cores',counts['oriented_cores'],'roots',counts['rational_column_roots'],'new shapes',len(fresh),flush=True)
    sr=[opt.census,*opt.previous]+([opt.extra_cores] if opt.extra_cores else [])
    st=dict(sources=[[f.name,sha256(f.read_bytes()).hexdigest()] for f in sr],initial=initial,counts=counts,prime_obstructions=dict(moduli),core_and_root_sha256=content.hexdigest(),rational_cases=rational_cases,
        new_charts=len(fresh),witnesses=ww+reg.witnesses,seconds=time.monotonic()-start)
    Path(str(opt.out)+'.json').write_text(json.dumps(st,separators=(',',':'))+'\n');Path(str(opt.out)+'.seeds.json').write_text(json.dumps(fresh,separators=(',',':'))+'\n')
    print(dict(counts),'new',len(fresh),'five',len(st['witnesses']),flush=True)
if __name__=='__main__':main()
