"""Exact all-orientation rational rotation fibers, bilateral balanced unions."""
import itertools,math,json,hashlib,collections
from rotation_masks import mul,conj,norm,prime_factor,tags

def add(a,b):return (a[0]+b[0],a[1]+b[1])
def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def scale(k,a):return (k*a[0],k*a[1])
def div(a,b):
    c=mul(a,conj(b));d=norm(b);assert d>0 and c[0]%d==c[1]%d==0
    return (c[0]//d,c[1]//d)
def product(xs):
    z=(1,0)
    for x in xs:z=mul(z,x)
    return z

def local_i(p):
    a,b=prime_factor(p);r=(-a*pow(b,-1,p))%p
    k=(-((r*r+1)//p)*pow(2*r,-1,p))%p
    r+=p*k;assert (r*r+1)%(p*p)==0
    return r

def eval_(z,r,m):return (z[0]+r*z[1])%m

def crt(xs,ms):
    M=math.prod(ms);return sum(x*(M//m)*pow(M//m,-1,m) for x,m in zip(xs,ms))%M

def lift(values,ps):
    # Values are evaluations at i=+r and i=-r, modulo p^2.
    ms=[p*p for p in ps];M=math.prod(ms);xs=[];ys=[]
    for (u,v),p,m in zip(values,ps,ms):
        r=local_i(p);xs.append((u+v)*pow(2,-1,m)%m);ys.append((u-v)*pow(2*r,-1,m)%m)
    def center(a):return a-M if 2*a>M else a
    return (center(crt(xs,ms)),center(crt(ys,ms)))

def orient_products(ps):
    for signs in itertools.product((-1,1),repeat=len(ps)):
        z=product(prime_factor(p) if s==1 else conj(prime_factor(p)) for p,s in zip(ps,signs))
        yield z

def fiber(pa,pb):
    ps=pa+pb;P,T=math.prod(pa),math.prod(pb);Q=P*T;M=Q*Q
    gA=next(orient_products(pa));alpha=mul(gA,gA)
    rows=[];factors=[]
    for t,gB in enumerate(orient_products(pb)):
        beta=mul(gB,gB);g=mul(gA,gB);h=div(scale(P,beta),g);s=div(scale(T,alpha),g)
        values=[]
        for p in ps:
            m=p*p;r=local_i(p);a,b=eval_(h,r,p),eval_(h,-r,p);assert (a==0)!=(b==0)
            if a==0:
                u=(eval_(s,r,m)+p)%m;assert u%p;v=pow(u,-1,m)
            else:
                v=(eval_(s,-r,m)+p)%m;assert v%p;u=pow(v,-1,m)
            # z/conj(z) has the prescribed norm-one residues (u,v).
            values.append((u,1));assert u*v%m==1
        z=lift(values,ps);assert math.gcd(norm(z),Q)==1
        rows.append((t,beta,g,h,s));factors.append(z)
    prodbar=product(conj(z) for z in factors);inv=scale(pow(norm(prodbar),-1,M),conj(prodbar));u=(inv[0]%M,inv[1]%M)
    u=scale(1+M,u);base=mul(u,prodbar);assert base[0]%M==1 and base[1]%M==0
    targets=[];labels=[];radial=[]
    for (t,beta,g,h,s),z in zip(rows,factors):
        v=mul(div(base,conj(z)),z);y=div(sub(s,v),h);assert math.gcd(norm(y),Q)==1
        b=mul(beta,y);w=sub(scale(T,alpha),scale(P,b));assert w==mul(g,v)
        L=norm(v);assert norm(w)==Q*L and math.gcd(L,Q)==1 and L>4*Q
        targets.append((t,y,b));labels.append(L);radial.append(norm(y))
    assert len(set(labels))==1 and len(set(b for _,_,b in targets))==len(rows)
    assert len(set(radial))*2>=len(rows)
    return alpha,targets,labels[0]

def gaussian_gcd(a,b):
    while b!=(0,0):
        d=norm(b);c=mul(a,conj(b));q=tuple((2*x+d)//(2*d) for x in c);a,b=b,sub(a,mul(q,b))
    return a

def run_case(pa,pb):
    P,T=math.prod(pa),math.prod(pb);Q=P*T
    a,B,L=fiber(pa,pb);b,A,M=fiber(pb,pa)
    X=[scale(T,a)]+[scale(T,x[2]) for x in A];Y=[scale(P,b)]+[scale(P,y[2]) for y in B]
    assert len(X)==len(Y)==1+2**len(pa)==1+2**len(pb) and len(set(X))==len(X) and len(set(Y))==len(Y) and not set(X)&set(Y)
    rows=[];spec=collections.Counter();gcdG=(0,0);gcdL=0
    for x in X:
        row=[]
        for y in Y:
            d=sub(x,y);h=norm(d);assert h%Q==0 and math.gcd(h//Q,Q)==1
            l=h//Q;row.append(l);spec[l]+=1;gcdL=math.gcd(gcdL,l);gcdG=gaussian_gcd(gcdG,d)
        rows.append(row)
    assert set(rows[0][1:])=={L} and {row[0] for row in rows[1:]}=={M}
    assert math.gcd(norm(gcdG),Q)==1
    maxA=max(len(set(r)) for r in rows);maxB=max(len(set(r)) for r in zip(*rows));n=len(X)
    print(pa,pb,'n',n,'K',len(spec),'radii',[len({norm(x[1]) for x in A}),len({norm(y[1]) for y in B})],'gcd',norm(gcdG),gcdL,'maxPin',maxA,maxB,'digits',len(str(L)),len(str(M)),flush=True)
    return dict(pa=pa,pb=pb,n=n,K=len(spec),radialClasses=[len({norm(x[1]) for x in A}),len({norm(y[1]) for y in B})],selectedFiber=n-1,pinMax=[maxA,maxB],gaussianGcdNorm=norm(gcdG),labelGcd=gcdL,commonLabelDigits=[len(str(L)),len(str(M))],paletteDigest=hashlib.sha256(','.join(map(str,sorted(spec))).encode()).hexdigest(),radiusOverRawPeriodSquared=str(max(map(norm,X+Y))//Q**4),weightedLogMass=[sum(math.log(p)/p for p in ps) for ps in [pa,pb]])

def run():
    cases=[]
    for pa,pb in [([5],[101]),([5,13],[101,109]),([5,13,17],[101,109,113]),([5,13,17,29],[101,109,113,137]),([5,13,17,29,37],[101,109,113,137,149]),([5,13,17,29,37,41],[101,109,113,137,149,157])]:
        cases.append(run_case(pa,pb))
    return cases
if __name__=='__main__':
    import sys
    if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
    x=run();open('all-tag-fiber-results.json','w').write(json.dumps(x,sort_keys=True,separators=(',',':'))+'\n')
