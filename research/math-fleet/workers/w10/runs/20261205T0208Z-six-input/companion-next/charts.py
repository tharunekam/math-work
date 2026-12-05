"""Exact shell charts, always preserving a verified six-point example before further work."""
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import gzip,hashlib,json,math,os,sys,time
import sympy as S

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'vendor'))
import shell5_primary as p
import shell5_replay as r
sys.set_int_max_str_digits(0)


def save(path,value):
    data=(json.dumps(value,separators=(',',':'),sort_keys=True)+'\n').encode()
    part=path.with_suffix(path.suffix+'.partial')
    with part.open('wb') as f:
        f.write(gzip.compress(data,mtime=0) if path.suffix=='.gz' else data)
        f.flush();os.fsync(f.fileno())
    part.replace(path)


def vectors(level):
    v=sorted((m,n,k) for k in range(1,level+1) for m in range(1-level,level)
             for n in range(1-level,level) if abs(m)+abs(n)+k==level)
    assert len(v)==1+2*level*(level-1)
    return v


@cache
def ordinary(t,s,m,n,k,j):
    assert t>0 and s*s==33*t*t+46*t+17
    b=12*t+7;c=12*t*t+19*t+8;L=b*c;h=b+c+L;lin=1+b+c
    G=[(Q(0),Q(1)),(Q(4*t+1),Q(4*(2*t+1)*(3*t+1)*(4*t+3))),
       (Q(21*t+13+3*s,2),Q(972*t**3+2043*t*t+1458*t+351+(180*t*t+249*t+87)*s,2))]
    def add(A,B):
        if A is None:return B
        if B is None:return A
        x,y=A;u,z=B
        if x==u and y==-z:return None
        sl=(z-y)/(u-x) if x!=u else (3*L*x*x+2*h*x+lin)/(2*y)
        xx=(sl*sl-h)/L-x-u
        return xx,sl*(x-xx)-y
    out=[None,(-Q(1),Q(0)),(-Q(1,b),Q(0)),(-Q(1,c),Q(0))][j]
    for coef,P in zip((m,n,k),G):
        x,y=P;assert y*y==(1+x)*(1+b*x)*(1+c*x)
        if coef<0:P=x,-y
        z=abs(coef)
        while z:
            if z&1:out=add(out,P)
            z//=2
            if z:P=add(P,P)
    return None if out is None else out[0]


def known(t,s):
    return (t,4*t+1,(21*t+13-3*s)//2,(21*t+13+3*s)//2,
            (16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24))


def six(out,vec,t,s,x):
    if x<=0 or x in known(t,s):return None
    assert s*s==33*t*t+46*t+17
    a,b,c=1,12*t+7,12*t*t+19*t+8
    xs=sorted((*known(t,s),x));assert 0<a<b<c and len(set(xs))==6 and xs[0]>0
    roots=[]
    for xx in xs:
        prod=(a*xx+1)*(b*xx+1)*(c*xx+1);y=math.isqrt(prod)
        assert y>0 and y*y==prod
        roots.append([str(xx),str(y)])
    v=dict(vector=vec,t=str(t),s=str(s),abc=list(map(str,(a,b,c))),ordinary_roots=roots,
           six_distinct_positive_products_verified=True,source_vector_equality='pending')
    digest=hashlib.sha256(repr((vec,t,s,x)).encode()).hexdigest()
    artifact=out/'candidates'/f'{digest}.json'
    if not artifact.exists():save(artifact,v)
    same=ordinary(t,s,*vec)==x
    v['source_vector_equality']='verified' if same else 'disagrees'
    save(artifact,v)
    assert same,'six exact products retained; the purported vector did not specialize to the candidate'
    return digest


def hit(out,record,t,s,x):
    z=dict(t=str(t),s=str(s),x=str(x))
    if x>0:z.update(known=x in known(t,s),six_candidate=six(out,record['vector'],t,s,x))
    return z


def checkpoint(out,rec):
    i=rec['index'];j=rec['vector'][-1]
    save(out/'checkpoints'/f'{i:03}-{j}-symbolic.json.gz',rec)


def classify_easy(out,record,f):
    t,s=r.t,r.s
    ids={'t':t,'4t+1':4*t+1,'companion_plus':(21*t+13+3*s)/2,
         'companion_minus':(21*t+13-3*s)/2,
         'large_fifth':(16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)}
    label=next((key for key,value in ids.items() if value==f),None)
    if label:
        record.update(status='known_polynomial_section',identity=label);return
    if f.denom.degree()==0 and (not f or f.numer.degree()==0):
        q0=Q(0) if not f else Q(int(f.numer.LC.numerator),int(f.numer.LC.denominator))/Q(int(f.denom.LC.numerator),int(f.denom.LC.denominator))
        if q0.denominator!=1 or q0<=0:
            record.update(status='constant_no_positive_new_mark',constant_value=str(q0));return
    record.update(status='unresolved_polynomial_section',reason='identity after exact pole subtraction; no complete signed-Pell integrality classification')


def independently_replay(out,record,f):
    C=record['tail'];M=C['H'];poly=r.F.zero
    for j,x,y in C['terms']:
        a,b=Q(x),Q(y);assert (a*M).denominator==(b*M).denominator==1
        poly+=r.F(a.numerator)/a.denominator*r.t**j+r.F(b.numerator)/b.denominator*r.s*r.t**(j-1)
    w=M*(f-poly);g=C['equation'];power=len(g)-1
    assert power in (1,2) and all(type(a)==int for a in g)
    if power==2:
        disc=g[1]**2-4*g[0]*g[2]
        assert disc<0 or math.isqrt(disc)**2!=disc
    N,D=w.numer,w.denom
    E=sum((N**(power-i)*D**i)*a for i,a in enumerate(g))
    if C['regular_identity']:
        assert not E
        classify_easy(out,record,f);return
    assert E and not E.rem(r.H.numer)
    masks=[r.asinteger(D**power-E),r.asinteger(D**power+E)]
    if power==1:
        n=E
        while not n.rem(r.H.numer):n=n.exquo(r.H.numer)
        masks.append(r.asinteger(n))
    assert all(masks)
    poles=[];ints=[];near=[]
    for sg in [1,-1]:
        bits=2
        while bits<=2048:
            den=1<<bits;mid=math.isqrt(33*den*den)*sg
            signs=[r.sign_interval(mask,mid,den) for mask in masks]
            if all(signs) and signs[0]==signs[1]:break
            bits*=2
        else:raise ArithmeticError('independent dyadic isolation exceeded 2048 bits')
        cutoff=max(60,4+149*den);pairs=r.pell(cutoff)
        for tt,ss in pairs:
            ss*=sg;z=ordinary(tt,ss,*record['vector'])
            if z is None:poles.append([str(tt),str(ss)])
            elif z.denominator==1:ints.append(hit(out,record,tt,ss,z.numerator))
        near.append(dict(sign_s=sg,bits=bits,mid=str(mid),cutoff=str(cutoff),
                         polynomial_signs=signs,ordinary_checks=len(pairs)))
        record['replay_partial']=near.copy();checkpoint(out,record)
    assert sorted(poles)==sorted(record['poles'])
    assert sorted((q['t'],q['s'],q['x']) for q in ints)==sorted((q['t'],q['s'],q['x']) for q in record['integral'])
    record.update(replay=near,status='verified_finite_chart')


def calculate(out,vector,index,slot):
    vec=(*vector,slot);rec=dict(vector=list(vec),index=index,stage='ordinary_discovery',early_checks=0,early_integrals=[])
    try:
        for tt,sy in p.pell(100831):
            for ss in (+sy,-sy):
                x=ordinary(tt,ss,*vec);rec['early_checks']+=1
                if x is not None and x.denominator==1:rec['early_integrals'].append(hit(out,rec,tt,ss,x.numerator))
        rec['stage']='symbolic_group'
        m,n,k=vector;P=p.add(p.add(p.mult(0,m),p.mult(1,n)),p.mult(2,k))
        if slot:
            e=p.roots[slot-1]
            if P is None:Z=e
            elif P[0]==e:Z=None
            else:
                a,b=[v for v in p.roots if v!=e];Z=e+(e-a)*(e-b)/(P[0]-e)
        else:Z=None if P is None else P[0]
        if Z is None:
            assert r.generic(*vec) is None
            rec.update(status='identically_infinity',stage='complete');return rec
        f=Z/p.L
        N,D=p.rational(f);rec.update(num=N,den=D,poles=[],integral=[])
        generic=r.horner(N,r.v)/r.horner(D,r.v);assert r.generic(*vec)==generic
        rec['generic_functions_equal']=True;checkpoint(out,rec)
        if f.denom.degree()==0 and (not f or f.numer.degree()==0):
            classify_easy(out,rec,generic)
            if rec['status']!='unresolved_polynomial_section':
                rec['stage']='complete';return rec
        rec['stage']='primary_tail'
        tail,bound,_=p.integral_tail(f);rec['tail']=tail
        if bound is not None:
            pairs=p.pell(bound);rec['primary_checks']=2*len(pairs)
            rec['primary_completed']=0;checkpoint(out,rec)
            d=max(len(N),len(D))-1
            for tt,sy in pairs:
                for ss in (+sy,-sy):
                    v,w=p.slope(tt,ss);den=p.hv(D,v,w,d);num=p.hv(N,v,w,d)
                    if not den:rec['poles'].append([str(tt),str(ss)])
                    else:
                        x,rem=divmod(num,den)
                        if not rem:rec['integral'].append(hit(out,rec,tt,ss,x))
                    rec['primary_completed']+=1
                    if rec['primary_completed']%40==0:checkpoint(out,rec)
        rec['stage']='independent_tail'
        checkpoint(out,rec)
        independently_replay(out,rec,generic);rec['stage']='complete'
    except Exception as exc:
        rec.update(status='unresolved_exception',reason=f'{type(exc).__name__}: {exc}')
    return rec
