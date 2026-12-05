"""Exact five-mark signed-ordinate pencils and their complete bounded first-root search."""
from collections import Counter
from fractions import Fraction as Q
from functools import reduce
from hashlib import sha256
from itertools import product
from math import gcd,isqrt,lcm,prod
from pathlib import Path
import argparse,json,sys

HERE=Path(__file__).resolve().parent
def mul(p,q):
    out=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):out[i+j]+=a*b
    return out
def evaluate(p,x):
    r=0
    for a in reversed(p):r=r*x+a
    return r
def isqrtq(q):
    if q<0:return None
    n,k=isqrt(q.numerator),isqrt(q.denominator)
    return Q(n,k) if n*n==q.numerator and k*k==q.denominator else None
def make_form(xs,ys,abc,index):
    weights=[];lagrange=[]
    for i,x in enumerate(xs):
        q=prod(x-z for j,z in enumerate(xs) if j!=i)
        weights.append(Q(1,q))
        lagrange.append(reduce(mul,([-z,1] for j,z in enumerate(xs) if j!=i),[1]))
    d0=sum(y*w for y,w in zip(ys,weights));d1=sum(x*y*w for x,y,w in zip(xs,ys,weights))
    assert d0 or d1  # otherwise ordinates would interpolate to degree at most two
    h=[d1,-d0]
    values=[evaluate(h,x)*y for x,y in zip(xs,ys)]
    H=[sum(v*w*L[k] for v,w,L in zip(values,weights,lagrange)) for k in range(5)]
    assert H.pop()==0
    v=h+H;scale=lcm(*(u.denominator for u in v));vv=[int(u*scale) for u in v]
    D=reduce(gcd,vv);vv=[n//D for n in vv]
    if next(n for n in vv if n)<0:vv=[-n for n in vv]
    h,H=vv[:2],vv[2:];assert all(evaluate(H,x)==y*evaluate(h,x) for x,y in zip(xs,ys))
    F=reduce(mul,([1,a] for a in abc),[1]);q=mul(H,H)
    for i,l in enumerate(mul(F,mul(h,h))):q[i]-=l
    lin=[q[5]+q[6]*sum(xs),q[6]]
    assert mul(reduce(mul,([-x,1] for x in xs),[1]),lin)==q
    return dict(index=index,abc=abc,xs=xs,ys=ys,h=h,H=H,discriminant_quotient=lin)
def reconstruct(f,s,a):
    abc=f['abc'];h,H=f['h'],f['H'];F=reduce(mul,([1,b] for b in abc),[1])
    h2=mul(h,h)+[0];C=[a0+2*s*a1+s*s*a2 for a0,a1,a2 in zip(F,H,h2)]
    assert evaluate(C,-Q(1,a))==0
    K=isqrtq(C[0])
    if not K:return 'origin_failure',None
    v=[x/C[0] for x in C]
    if any(x.denominator!=1 for x in v):return 'nonintegral_symmetric_coefficients',None
    S,P,L=map(int,v[1:]);t=S-a
    if L%a or t<=0 or L<=0:return 'remaining_sum_or_product',None
    p=L//a;delta=t*t-4*p
    if delta<0 or (d:=isqrt(delta))**2!=delta or (t+d)%2:return 'remaining_roots_unsplit',None
    b,c=(t-d)//2,(t+d)//2
    if min(a,b,c)<=0 or len({a,b,c})!=3:return 'nonpositive_or_repeated',None
    out=sorted((a,b,c));assert v==reduce(mul,([1,z] for z in out),[1])
    ys=[]
    for x,y in zip(f['xs'],f['ys']):
        yy=abs((y+s*evaluate(h,x))/K)
        assert yy.denominator==1 and yy>0 and prod(1+b*x for b in out)==yy.numerator**2
        ys.append(yy.numerator)
    return 'valid',dict(abc=out,ordinates=ys)
def run(bound,dest):
    src=HERE.parent/'published/table.json';rows=json.loads(src.read_bytes())
    orig={tuple(r['abc']) for r in rows};forms=[];counts=Counter();results={};valid_records=[];params=[]
    for i,r in enumerate(rows):
        xs,y0=zip(*r['marks']);abc=r['abc'];assert all(y*y==prod(1+a*x for a in abc) for x,y in zip(xs,y0))
        F=reduce(mul,([1,a] for a in abc),[1])
        for mask in range(16):
            ys=[y*((-1)**((mask>>(j-1))&1) if j else 1) for j,y in enumerate(y0)]
            f=make_form(xs,ys,abc,[i,mask]);forms.append(f);h0,h1=f['h'];b0,b1,b2,b3=f['H']
            variants=Counter()
            for a in range(1,bound+1):
                h=a*h0-h1;H=((a*b0-b1)*a+b2)*a-b3
                Z=(a-abc[0])*(a-abc[1])*(a-abc[2])
                B=a*h*h;D=H*H-B*Z;variants['roots_tested']+=1
                if B==0:
                    if H==0:
                        assert Z!=0;continue
                    ss={-Q(Z,2*H)}
                else:
                    if D<0 or (t:=isqrt(D))**2!=D:continue
                    ss={Q(-H+t,B),Q(-H-t,B)}
                for s in sorted(ss):
                    variants['rational_parameters']+=1
                    kind,model=reconstruct(f,s,a);variants[kind]+=1
                    if s:params.append(dict(form=f['index'],a=a,s=str(s),result=kind))
                    if model:
                        token=tuple(model['abc'])
                        # A source triple may be reconstructed in many signed charts or slopes.
                        results.setdefault(token,{})[tuple(xs)]=model['ordinates']
                        if s:valid_records.append(dict(form=f['index'],a=a,s=str(s),model=model))
                        else:
                            assert token==tuple(abc);assert model['ordinates']==list(y0)
            f['counts']=dict(variants);counts+=variants
    new=[list(k) for k in results if k not in orig]
    models=[dict(abc=k,reference=k in orig,mark_sets=[list(zip(a,b)) for a,b in marks.items()]) for k,marks in sorted(results.items())]
    summary=dict(slope_bound=bound,published_sha256=sha256(src.read_bytes()).hexdigest(),forms=len(forms),counts=counts,models=models,new_models=new,valid_nonzero_parameters=valid_records)
    (dest/'forms.jsonl').write_text(''.join(json.dumps(f,separators=(',',':'))+'\n' for f in forms))
    (dest/'nonzero.jsonl').write_text(''.join(json.dumps(f,separators=(',',':'))+'\n' for f in params))
    (dest/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    if new:
        sys.path.insert(0,str(HERE.parent/'signature/prerequisites'));from follow import search
        with (dest/'pell.jsonl').open('w') as fout:
            for abc in new:
                rec=search(tuple(abc),10**160,1000000)
                if rec['status']=='completed':
                    known=results[tuple(abc)]
                    assert all(dict(rec['marks']).get(x)==y for xs,ys in known.items() for x,y in zip(xs,ys))
                print(json.dumps(rec),file=fout,flush=True)
    print(len(forms),dict(counts),len(params),len(valid_records),new)
if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--bound',type=int,default=10000);parser.add_argument('--out',type=Path,default=HERE);arg=parser.parse_args();arg.out.mkdir(exist_ok=True);run(arg.bound,arg.out)
