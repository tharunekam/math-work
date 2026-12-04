"""Proof using rational isolating disks, outward-rounded logarithms and integer intervals."""
import ast
import itertools
import json
import math
from pathlib import Path

base=Path(__file__).resolve().parent
fields=json.loads((base/'fields.json').read_text())
SCALE=10**135
def ceildiv(a,b):return -((-a)//b)
def plus(v,w):return v[0]+w[0],v[1]+w[1]
def neg(v):return -v[1],-v[0]
def times(v,w):
    P=[x*y for x in v for y in w]
    return min(P)//SCALE,ceildiv(max(P),SCALE)
def scaled(v,k):return (k*v[0],k*v[1]) if k>=0 else (k*v[1],k*v[0])
def atanh2(num,den):
    """2*atanh(t) for 0<=t<=1/3 with an explicit geometric tail bound."""
    assert 0<=3*num<=den
    lo=num*SCALE//den;hi=ceildiv(num*SCALE,den)
    power=(lo,hi);sq=times(power,power);a=b=0
    for j in range(165):
        a+=power[0]//(2*j+1);b+=ceildiv(power[1],2*j+1)
        power=times(power,sq)
    return 2*a,2*b+3*power[1]
LOG2=atanh2(1,3)
def ln_ratio(a,b):
    assert a>0 and b>0
    k=a.bit_length()-b.bit_length()
    if k>=0:bb=b<<k;aa=a
    else:bb=b;aa=a<<(-k)
    if aa<bb:k-=1;aa*=2
    assert bb<=aa<2*bb
    return plus(scaled(LOG2,k),atanh2(aa-bb,aa+bb))

def cmul(v,w):return v[0]*w[0]-v[1]*w[1],v[0]*w[1]+v[1]*w[0]
def taylor(co,center,B):
    # B^n f((center+h)/B), with exact Gaussian-integer coefficients.
    n=len(co)-1
    powers=[(1,0)]
    for _ in range(n):powers.append(cmul(powers[-1],center))
    out=[]
    for j in range(n+1):
        a=b=0
        for h in range(j,n+1):
            sc=co[h]*math.comb(h,j)*B**(n-h)
            a+=sc*powers[h-j][0];b+=sc*powers[h-j][1]
        out.append((a,b))
    return out
def abs1(a):return abs(a[0])+abs(a[1])
def enclose_units(data):
    poly=data['poly'];units=data['units'];n=len(poly)-1
    centers=[tuple(z) for z in data['centers']];B=10**data['root_digits'];R=8
    coords=centers+[(a,-b) for a,b in centers if b]
    assert len(coords)==n and data['signature']==[sum(b==0 for _,b in centers),sum(b>0 for _,b in centers)]
    for z,w in itertools.combinations(coords,2):
        assert max(abs(z[0]-w[0]),abs(z[1]-w[1]))>2*R
    rows=[]
    for x,y in centers:
        assert y==0 or y>R
        c=taylor(poly,(x,y),B)
        assert abs1(c[0])+sum(abs1(c[j])*R**j for j in range(2,n+1))<max(map(abs,c[1]))*R
        cells=[]
        for d,coef in units:
            u=taylor(coef,(x,y),B);a,b=map(abs,u[0])
            err=sum(abs1(u[j])*R**j for j in range(1,len(u)))
            den=(d*B**(len(coef)-1))**2
            low=max(0,a-err)**2+max(0,b-err)**2;high=(a+err)**2+(b+err)**2
            l=ln_ratio(low,den)[0];h=ln_ratio(high,den)[1]
            cells.append((l,h) if y else (l//2,ceildiv(h,2)))
        rows.append(cells)
    return rows
def regulator(rows):
    d=len(rows)-1
    assert all(len(z)==d for z in rows)
    out={0:(SCALE,SCALE)}
    for s in range(1,1<<d):
        k=s.bit_count()-1;v=(0,0);order=0
        for j in range(d):
            if s>>j&1:
                x=times(rows[k][j],out[s^(1<<j)])
                v=plus(v,neg(x) if (order+k)%2 else x);order+=1
        out[s]=v
    r=out[(1<<d)-1]
    if r[1]<0:r=neg(r)
    assert r[0]>0
    return r

def unit_checks(f,xs):
    n=len(f)-1
    t=[n]
    for k in range(1,n):
        t.append(-(k*f[n-k]+sum(f[n-i]*t[k-i] for i in range(1,k))))
    def mul(a,b):
        out=[0]*(2*n-1)
        for j,x in enumerate(a):
            for k,y in enumerate(b):out[j+k]+=x*y
        for k in range(2*n-2,n-1,-1):
            v=out[k]
            for j in range(n):out[k-n+j]-=f[j]*v
        return out[:n]
    for d,co in xs:
        assert len(co)==n and d>0
        powers=[int(i==0) for i in range(n)];tr=[];char=[1]
        for k in range(1,n+1):
            powers=mul(powers,co);tr.append(sum(a*b for a,b in zip(powers,t)))
            a=-sum(char[j]*tr[k-j-1] for j in range(k));assert a%k==0
            char.append(a//k);assert char[-1]%(d**k)==0
        assert abs(char[-1])==d**n

def peval(f,r,p):
    out=0
    for z in reversed(f):out=(out*r+z)%p
    return out
def charproof(data):
    f=data['poly'];df=[j*f[j] for j in range(1,len(f))]
    u=[(1,[-1])]+data['units'];d=len(u);pivs={};witness=[]
    for p in range(3,3000,2):
        if any(p%q==0 for q in range(3,math.isqrt(p)+1,2)):continue
        if any(den%p==0 for den,_ in u):continue
        for r in range(p):
            if peval(f,r,p) or not peval(df,r,p):continue
            vals=[peval(v,r,p)*pow(den,-1,p)%p for den,v in u]
            if 0 in vals:continue
            m=sum((pow(z,(p-1)//2,p)!=1)<<j for j,z in enumerate(vals))
            a=m
            while a and a.bit_length()-1 in pivs:a^=pivs[a.bit_length()-1]
            if not a:continue
            pivs[a.bit_length()-1]=a;witness.append([p,r,m])
            if len(witness)==d:return witness
    raise ArithmeticError("insufficient squareclass witnesses")

def action_checks():
    from itertools import combinations as C
    roots=frozenset(range(6));duads=[frozenset(t) for t in C(roots,2)]
    match=[frozenset(t) for t in C(duads,3) if len(t[0]|t[1]|t[2])==6]
    outers=[frozenset(t) for t in C(match,5) if len(frozenset.union(*t))==15]
    triples=set(frozenset((frozenset(t),roots-set(t))) for t in C(roots,3))
    assert list(map(len,(duads,match,outers,triples)))==[15,15,6,10]
    def act(g,x):return g[x] if isinstance(x,int) else frozenset(act(g,t) for t in x)
    for g in itertools.permutations(range(6)):
        cnt=lambda s:sum(act(g,x)==x for x in s)
        assert cnt(duads)+1==cnt(roots)+cnt(triples)
        assert cnt(match)+1==cnt(outers)+cnt(triples)
    return 720

def main():
    small=[ast.literal_eval(l[5:]) for l in (base/'small_cert.txt').read_text().splitlines()
           if l.startswith('CERT ')]
    assert len(small)==2
    for (idx,h,full,cert,units),name in zip(small,('point','outer')):
        assert idx==({'point':1,'outer':2}[name]) and h==idx
        assert full==(idx==1) and cert==1 and units==fields[name]['units']
    ten=json.loads((base.parent.parent/'search2/ratio2-degree10/degree10.json').read_text())
    assert ten['full_certification']==1 and ten['class_number']==2 and ten['torsion_order']==2
    assert ten['fundamental_units']==fields['ten']['units']
    assert ten['signature']==fields['ten']['signature'] and ten['discriminant']==fields['ten']['disc']
    assert fields['ten']['poly']==[-270,-750,-70,1270,405,-300,-235,-100,-5,0,1]
    assert all(f['torsion_candidate']==-1 for f in fields.values())
    receipt={'permutations_checked':action_checks(),'fixed_point_scale':SCALE,'fields':{},'relations':{}}
    regs={}
    for name,data in fields.items():
        unit_checks(data['poly'],data['units'])
        reg=regulator(enclose_units(data));regs[name]=reg
        z=receipt['fields'][name]=dict(discriminant=data['disc'],signature=data['signature'],regulator=list(reg))
        if name in ('pair','matching'):z['independent_mod_squares']=charproof(data)
    for nm,small,hs in [('pair','point',1),('matching','outer',2)]:
        f=fields[nm];g=fields[small];h=fields['ten']
        assert f['disc']==g['disc']*h['disc']
        assert f['signature'][0]+1==g['signature'][0]+h['signature'][0]
        assert f['signature'][1]==g['signature'][1]+h['signature'][1]
        num=scaled(times(regs[small],regs['ten']),hs*2);den=regs[nm]
        lo=num[0]*SCALE//den[1];hi=ceildiv(num[1]*SCALE,den[0])
        hbound=(1<<(15+2*f['signature'][1]))*abs(f['disc'])
        assert lo>SCALE//2 and lo<=SCALE<=hi
        cut=max(hi-SCALE,SCALE-lo)
        # Pair: numerator is h_pair. Matching: numerator is
        # (2/h_outer)*J_outer*h_matching, an integer since h_outer divides 2.
        if nm=='pair':
            index_bound=2*hbound
        else:
            # R_outer >= 1/10^4: a nontrivial unit within the four-real-log
            # cube of radius 1/10 would have 0 < |Norm(u^2-1)| < 1.
            assert regs['outer'][1]<124000*SCALE
            index_bound=4*(124000*10**4)*hbound
        assert cut*index_bound<SCALE
        receipt['relations'][nm]=dict(h6=hs,h10=2,h15_upper=hbound,
            ratio_interval=[lo,hi],candidate_unit_index_upper=index_bound,exact_ratio_one=True,proved_h15_odd=True)
    print(json.dumps(receipt,indent=2))
if __name__=='__main__':main()
