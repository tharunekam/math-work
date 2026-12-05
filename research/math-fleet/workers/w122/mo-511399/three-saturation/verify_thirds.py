"""Independently verify the local tests, exact relations, and every asserted 3-saturation."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations,product
from math import isqrt,prod
from pathlib import Path
import json
from third_membership import generated_mod,coordinates

def add(U,V,A,B,p=0):
    if U is None:return V
    if V is None:return U
    x,y=U;z,w=V
    if x==z:
        inverse_pair=((y+w)%p==0) if p else (y==-w)
        if inverse_pair:return None
        top,bot=3*x*x+2*A*x+B,2*y
    else:top,bot=w-y,z-x
    if p:
        m=top*pow(bot,-1,p)%p;h=(m*m-A-z-x)%p
        return h,(m*(x-h)-y)%p
    m=Q(top,bot);h=m*m-A-z-x
    return h,m*(x-h)-y

def neg(P,p=0):
    if P is None:return None
    x,y=P;return x,(-y)%p if p else -y

def mul(k,P,A,B,p=0):
    if k<0:return mul(-k,neg(P,p),A,B,p)
    T=None
    while k:
        if k&1:T=add(T,P,A,B,p)
        P=add(P,P,A,B,p);k//=2
    return T

def formal_sum(w,points,A,B,p=0):
    S=None
    for n,P in zip(w,points):S=add(S,mul(n,P,A,B,p),A,B,p)
    return S

def parameters(abc):
    a,b,c=abc;e=(-a*b,-a*c,-b*c)
    return e,-sum(e),sum(x*y for x,y in combinations(e,2))

@lru_cache(maxsize=3000)
def image(abc,p):
    assert p>=5 and all(p%k for k in range(2,isqrt(p)+1))
    e,A,B=parameters(abc);assert len({r%p for r in e})==3
    roots={y*y%p:y for y in range(p)};points=[None]
    for x in range(p):
        Y=prod(x-a for a in e)%p
        if Y in roots:
            y=roots[Y];points.append((x,y))
            if y:points.append((x,(-y)%p))
    third={None if (T:=mul(3,P,A,B,p)) is None else T[0] for P in points}
    return len(points),third

def seeds(path,monic=False):
    models={}
    for line in open(path):
        words=line.split();abc=tuple(map(int,words[:3]));D=1 if monic else prod(abc)
        points=[(D*Q(x),D*Q(y)) for x,y in zip(words[4::2],words[5::2])]
        e,A,B=parameters(abc)
        assert all(y*y==prod(x-z for z in e) for x,y in points)
        models[abc]=points
    return models

def proof(fname,groups):
    covered={}
    for a,tors,cert in map(json.loads,open(fname)):
        abc=tuple(a);pts=groups[abc];e,A,B=parameters(abc);n=len(pts)
        if tors:assert image(abc,tors)[0]%3
        allowed={sum((u+1)*3**i for i,u in enumerate(w)):w for w in product([-1,0,1],repeat=n) if next((u for u in w if u),0)==1}
        checked=set()
        for row in cert:
            code,p,*rest=row;assert code in allowed and code not in checked;checked.add(code);w=allowed[code]
            if p:
                size,im=image(abc,p);v=formal_sum(w,[coordinates(p,P) for P in pts],A,B,p)
                assert v is not None and v[0] not in im
            else:
                exponents,t=rest;assert len(exponents)==n and -1<=t<=2
                target=formal_sum(w,pts,A,B);Q0=formal_sum(exponents,pts,A,B);Z=mul(3,Q0,A,B)
                if t!=-1:Z=add(Z,(Q(e[t]),Q(0)),A,B)
                assert target==Z or target==neg(Z)
        covered[abc]=dict(prime=tors,total=len(allowed),checked=len(checked),missing=len(allowed)-len(checked))
    return covered

def main():
    groups=seeds('ball-inputs.txt');extended=seeds('third-extended.txt',True)
    certs=proof('thirds-main-proof.jsonl',groups);certs.update(proof('thirds-r9-proof.jsonl',groups));last=proof('thirds-extension-proof.jsonl',extended)
    ext=json.load(open('extension-witnesses.json'))
    for r in ext:
        abc=tuple(r['abc']);e,A,B=parameters(abc);k=r['replaced_index'];v=r['v'];third=tuple(map(Q,r['third']));p,size,im=r['outside']
        assert abs(v[k])==1 and mul(3,third,A,B)==formal_sum(v,groups[abc],A,B)
        new=groups[abc].copy();new[k]=third;assert new==extended[abc]
        H=generated_mod(p,abc,groups[abc]);assert len(H)==size
        W=coordinates(p,third);assert W not in H and (list(W)==im or list(neg(W,p))==im)
        assert last[abc]['prime'] and last[abc]['missing']==0
    assert len(certs)==381 and {a for a,v in certs.items() if not v['prime'] or v['missing']}==set(extended)
    assert len(extended)==4
    src_count=sum(r['total'] for r in certs.values())
    result={'curves':len(groups),'original_3_saturated':len(groups)-len(extended),'index_three_extensions':len(extended),
            'original_nonzero_vectors_up_to_sign':src_count,'all_extended_groups_3_saturated':True,
            'verified_original_classes':sum(r['checked'] for r in certs.values()),
            'verified_amended_classes':sum(r['checked'] for r in last.values())}
    Path('thirds-result.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result,flush=True)
    rays=proof('ray-thirds-proof.jsonl',seeds('ray-ball.txt'))
    assert len(rays)==2765 and all(z['prime'] and not z['missing'] for z in rays.values())
    ray_result={'curves':len(rays),'all_3_saturated':True,'signed_classes':sum(z['checked'] for z in rays.values())}
    Path('ray-thirds-result.json').write_text(json.dumps(ray_result,indent=2)+'\n')
    print(ray_result,flush=True)
if __name__=='__main__':main()
