import itertools, json, math, collections

def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def powg(a,k):
    v=(1,0)
    for _ in range(k):v=mul(v,a)
    return v

def norm(a):return a[0]*a[0]+a[1]*a[1]
def gproduct(factors):
    z=(1,0)
    for g in factors:z=mul(z,g)
    return z

def bitmask(s):return sum(1<<j for j in s)
def signature(a,b,D):
    p=a&~b;q=b&~a
    return tuple((p&(p<<k)).bit_count()+(q&(q<<k)).bit_count()-(p&(q<<k)).bit_count()-(q&(p<<k)).bit_count() for k in range(D+1))
def make_masks(D,s,cap):
    colors=[[],[]]
    for t in itertools.combinations(range(D+1),s):colors[sum(t)%2].append(t)
    n=min(cap,len(colors[0]),len(colors[1]))
    return [[v[i*len(v)//n] for i in range(n)] for v in colors]

def run(D,s,cap):
    A,B=make_masks(D,s,cap);n=len(A);a=[bitmask(t) for t in A];b=[bitmask(t) for t in B]
    angles=[[(2,1)],[(3,2)],[(4,1)],[(2,1),(3,2),(6,1),(10,1)]]
    configs=[]
    for factors in angles:
        g=gproduct(factors);gb=(g[0],-g[1]);P=norm(g)
        powers=[mul(powg(g,j),powg(gb,D-j)) for j in range(D+1)]
        def ev(t):return tuple(sum(powers[j][k] for j in t) for k in range(2))
        AA=[ev(t) for t in A];BB=[ev(t) for t in B];assert len(set(AA+BB))==2*n
        configs.append(dict(factors=factors,P=P,points=(AA,BB),labels={},gcd=0,maxfiberA=0,maxfiberB=0,first_merge=None,merging_edges=0,byB=[collections.Counter() for _ in B]))
    form=set();max_form=0;byB=[collections.Counter() for _ in B];certs=0
    for i,aa in enumerate(a):
        frow=collections.Counter();rows=[collections.Counter() for _ in configs]
        for j,bb in enumerate(b):
            sig=signature(aa,bb,D);form.add(sig);frow[sig]+=1;byB[j][sig]+=1
            span=max(k for k,c in enumerate(sig) if c)
            for c,row in zip(configs,rows):
                x,y=c['points'][0][i];u,v=c['points'][1][j];L=(x-u)**2+(y-v)**2;assert L>0
                if c['P'] in (5,13,17):
                    t=L;e=0
                    while t%c['P']==0:t//=c['P'];e+=1
                    assert e==D-span;certs+=1
                rec=c['labels'].get(L)
                if rec is None:c['labels'][L]=(sig,i,j)
                elif rec[0]!=sig:
                    c['merging_edges']+=1
                    if c['first_merge'] is None:c['first_merge']={'a':A[rec[1]],'b':B[rec[2]],'a2':A[i],'b2':B[j],'label':str(L),'sig1':rec[0],'sig2':sig}
                row[L]+=1;c['byB'][j][L]+=1;c['gcd']=math.gcd(c['gcd'],L)
        max_form=max(max_form,max(frow.values()))
        for c,row in zip(configs,rows):c['maxfiberA']=max(c['maxfiberA'],max(row.values()))
    results=[]
    for c in configs:
        c['maxfiberB']=max(max(r.values()) for r in c['byB']);R2=max(norm(x) for l in c['points'] for x in l)
        assert c['P']<=4*s or len(c['labels'])==len(form)
        results.append(dict(factors=c['factors'],P=c['P'],K=len(c['labels']),maxfiberA=c['maxfiberA'],maxfiberB=c['maxfiberB'],gcd=str(c['gcd']),subperiod=R2<c['P']**(2*D),first_merge=c['first_merge'],merging_edges=c['merging_edges']))
    return dict(D=D,s=s,n=n,edges=n*n,formal_K=len(form),formal_maxfiberA=max_form,formal_maxfiberB=max(max(r.values()) for r in byB),prime_valuation_checks=certs,angles=results)

if __name__=='__main__':
    cases=[(11,2,300),(11,3,300),(11,4,300),(11,5,300),(11,6,500),(15,3,300),(15,5,300),(19,3,300)]
    out=[]
    for case in cases:
        row=run(*case);out.append(row)
        print(case,row['n'],row['formal_K'],[(r['P'],r['K'],r['maxfiberA'],r['merging_edges']) for r in row['angles']],flush=True)
    with open('/mnt/data/w32-20261213t0654z/sparse_masks.json','w') as f:json.dump(out,f,indent=2)
