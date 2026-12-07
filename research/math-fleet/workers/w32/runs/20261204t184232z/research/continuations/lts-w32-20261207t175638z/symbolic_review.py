import itertools,json,random
import sympy as S
# Independent symbolic polynomial calculations in the rational coefficient basis.
a,b,c,d,t,u,s,x,y=S.symbols('a b c d t u s x y', real=True)
H=lambda a,b,t:S.Matrix([[a*a+b*b,t*(a+S.I*b)],[t*(a-S.I*b),t*t]])
A,B=H(a,b,t),H(c,d,u)
assert S.expand((A-B).det()+(u*a-t*c)**2+(u*b-t*d)**2)==0
assert S.expand(((1-s)*A+s*B).det()-s*(1-s)*((u*a-t*c)**2+(u*b-t*d)**2))==0
assert S.expand((a*x-b*y)**2+(b*x+a*y+t)**2-((a*a+b*b)*(x*x+y*y)+2*t*(b*x+a*y)+t*t))==0
# Actual exact algebraic values encoded in independent Q-bases.
# rank3 norm 5: z=sqrt2+i sqrt3, basis (1,sqrt2,sqrt3)
# rank3 norm 3: z=sqrt2/2+i sqrt10/2, basis (1,sqrt2,sqrt10)
# rank4 z=sqrt2+i cuberoot2, basis (1,sqrt2,cuberoot2,cuberoot4)
def sig(a,b,t,k):
    v=a*a+b*b
    if k==5:return (5*v+t*t,2*t*b,2*t*a)
    if k==3:return (3*v+t*t,t*b,t*a)
    return (2*v+t*t,2*t*b,2*t*a,v)
def label(a,b,t):return (a*a+b*b,t*a,t*b,t*t)
checks={}
for k in (5,3,4):
    fibers={};count=0
    for a,b,t in itertools.product(range(-12,13),range(-12,13),range(-30,31)):
        if a==b==t==0:continue
        key=sig(a,b,t,k)
        fibers.setdefault(key,set()).add(label(a,b,t));count+=1
    maxfiber=max(map(len,fibers.values()))
    assert maxfiber<=(2 if k==5 else 1)
    checks[str(k)]={'formal_labels':count,'distinct_coefficient_labels':sum(map(len,fibers.values())),'distinct_distances':len(fibers),'max_coefficient_fiber':maxfiber,'double_fibers':sum(len(v)==2 for v in fibers.values())}
assert sig(5,10,5,5)==sig(1,2,25,5)==(650,100,50)
# arbitrary sparse masks, including strongly concentrated common rows
rng=random.Random(66159);scopes=[]
for n in (4,8,16,32,64):
    for biased in (False,True):
        counts={k:0 for k in (3,4,5)}; minK={k:10**9 for k in (3,4,5)}; minPin=10**9; pairs=0
        for _ in range(64):
            domain=list(itertools.product(range(-5,6),range(-5,6),range(-4,5)))
            if biased:
                zero=[p for p in domain if p[2]==0];rest=[p for p in domain if p[2]!=0]
                zc=min(2*n-2,len(zero));P=rng.sample(zero,zc)+rng.sample(rest,2*n-zc);rng.shuffle(P)
            else:P=rng.sample(domain,2*n)
            A,B=P[:n],P[n:];lo=min(p[2] for p in P);hi=max(p[2] for p in P)
            if lo==hi:continue
            best=None
            for U,V in ((A,B),(B,A)):
                for p in U:
                    if p[2] not in (lo,hi):continue
                    cnt=sum(q[2]!=p[2] for q in V)
                    if best is None or cnt>best[0]:best=(cnt,p,V)
            N,p,V=best;assert 2*N>=n;minPin=min(minPin,N)
            for k in (3,4,5):
                K=len({sig(a-c,b-d,t-u,k) for a,b,t in A for c,d,u in B})
                pinned={sig(p[0]-q[0],p[1]-q[1],p[2]-q[2],k) for q in V if p[2]!=q[2]}
                assert len(pinned)*(2 if k==5 else 1)>=N
                assert K*(4 if k==5 else 2)>=n
                minK[k]=min(minK[k],K);counts[k]+=1;pairs+=n*n
        scopes.append({'n':n,'biased':biased,'configs':counts,'min_actual_K':minK,'min_nonzero_pin':minPin,'evaluated_pairs':pairs})
print(json.dumps({'symbolic_identities':3,'rank_signatures':checks,'sharp_fiber':sig(5,10,5,5),'masks':scopes},indent=2))
