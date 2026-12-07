import json, math, sys
W=360360; M=17*W
ROWS=[(14,238,238,11,2,60929,3539),(28,476,14,3,23,42591,4325351),(30,510,170,7,2,2723,19441),(16,136,4,7,33,56824590641,1894889)]
def factor(n):
    f={}; d=2
    while d*d<=n:
        while n%d==0:f[d]=f.get(d,0)+1;n//=d
        d=3 if d==2 else d+2
    if n>1:f[n]=f.get(n,0)+1
    return f
def tau(n):return math.prod(a+1 for a in factor(n).values())
def phi(n):return math.prod((p-1)*p**(a-1) for p,a in factor(n).items())
def profile(n,L):
    cap=2*tau(L)
    return [(j,2*tau(math.gcd(n-j,L))-j-2) for j in range(1,cap+1)]
results=[]
for j,A,B,d,b,e,R in ROWS:
    D=A//B; tB=tau(B); L=math.lcm(M,A*A); H=d*tB*L*phi(L)
    assert A==B*D and e%d==0 and tB*(e+1)==B*b**d+j+2 and math.gcd(R,L)==1
    for h in range(4):
        y=b+H*h; k=B*y**d+j; ee=(k+2)//tB-1
        assert tB*(ee+1)==k+2 and ee%d==0 and ee%phi(L)==e%phi(L)
        nres=(B*pow(R,ee,L)+k)%L
        assert nres%W==0 and nres%17==j%17
        mres=(nres-j)%L
        assert mres%A==0 and math.gcd(mres//A,A)==1
    pr=R
    while pr<=max(b,D,13) or factor(pr)!={pr:1}:pr+=L
    k=B*b**d+j
    nr=(B*pow(pr,e,L)+k)%L
    pm=profile(nr,M); pl=profile(nr,L)
    assert max(v for _,v in pm)<=0
    assert 3*tau(A)>j+2
    results.append(dict(j=j,A=A,B=B,d=d,b=b,e=e,R=R,D=D,L=L,H=str(H),gap=k,prime=pr,n_mod_M=nr%M,n_mod_L=nr,cofactor_mod_A=((nr-j)%L//A)%A,lower=3*tau(A),budget=j+2,M_checks=len(pm),M_max_excess=max(v for _,v in pm),L_checks=len(pl),L_failures=[(a,v) for a,v in pl if v>0]))
print(json.dumps({'python':sys.version.split()[0],'rows':results,'period_checks':16},indent=2))
