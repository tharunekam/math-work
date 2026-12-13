import itertools, json, math, collections

def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def norm(a):return a[0]*a[0]+a[1]*a[1]
def prod(gs):
    g=(1,0)
    for t in gs:g=mul(g,t)
    return g

def powlist(g,D):
    w=[(1,0)]
    for _ in range(D):w.append(mul(w[-1],g))
    return w

def seeds(g):
    h1=[0]*11;h2=[0]*11
    for i in [0,1,8,9]:h1[i]=1
    for i in [2,6,7,10]:h1[i]=-1
    for i in [0,2,3,7]:h2[i]=1
    for i in [5,6,8,10]:h2[i]=-1
    powers=[mul(x,y) for x,y in zip(powlist(g,10),powlist((g[0],-g[1]),10)[::-1])]
    return [(0,0)]+[tuple(sum(c*powers[j][t] for j,c in enumerate(h)) for t in range(2)) for h in (h1,h2)]

def build(k,L,g,local):
    # For real local polynomials, first evaluate their degree-10 numerators at g.
    # For outer variant, use Gaussian-normalized scalar-only seed alphabet.
    d=10 if local else 0
    D=k*L+d
    C=seeds(g) if local else [(0,0),(-93,10),(-93,-10)]
    powers=[mul(x,y) for x,y in zip(powlist(g,k*L),powlist((g[0],-g[1]),k*L)[::-1])]
    slot=[[mul(c,powers[j*L]) for c in C] for j in range(k+1)]
    A=[];B=[];guar=[]
    for w in itertools.product(range(3),repeat=k):
        x=(0,0)
        for j,v in enumerate(w):x=add(x,slot[j][v])
        parity=sum(v!=0 for v in w)%2
        y=add(x,slot[k][1]);A.append(y if parity else x);B.append(x if parity else y)
        guar.append(k+1+w.count(0))
    assert len(set(A+B))==2*len(A)
    W=norm(slot[k][1]);W2=norm(slot[k][2]);R2=max(map(norm,A+B))
    return A,B,guar,W,W2,D,R2

def compare(k,L,groups,local):
    conf=[]
    for factors in groups:
        g=prod(factors);P=norm(g);A,B,guar,W,W2,D,R2=build(k,L,g,local)
        conf.append(dict(factors=factors,P=P,A=A,B=B,W=W,W2=W2,D=D,R2=R2,labels=set(),gg=0,maxfiberA=0,maxfiberB=0,minpin=10**10,byB=[collections.Counter() for _ in B],minW=10**10,maxW=0,extra=0))
    n=len(conf[0]['A']);mapping={};reverse={};selected=0
    for i in range(n):
        rows=[collections.Counter() for c in conf]
        for j in range(n):
            ls=[]
            for c,row in zip(conf,rows):
                x=c['A'][i];y=c['B'][j];L0=norm(sub(x,y));assert L0>0
                c['labels'].add(L0);row[L0]+=1;c['byB'][j][L0]+=1;c['gg']=math.gcd(c['gg'],L0);ls.append(L0)
            # last group is the exact-decoding control, so equality there implies equality in first
            if ls[-1] in mapping:assert mapping[ls[-1]]==ls[0]
            else:mapping[ls[-1]]=ls[0]
            reverse.setdefault(ls[0],set()).add(ls[-1])
        for c,row in zip(conf,rows):
            c['maxfiberA']=max(c['maxfiberA'],max(row.values()));c['minpin']=min(c['minpin'],len(row))
            if c['W']==c['W2']:
                w=row[c['W']];assert w>=guar[i];c['minW']=min(c['minW'],w);c['maxW']=max(c['maxW'],w);c['extra']+=w-guar[i]
    out=[]
    for c in conf:
        c['maxfiberB']=max(max(v.values()) for v in c['byB'])
        if c['W']==c['W2']:
            for j,row in enumerate(c['byB']):
                w=row[c['W']];assert w>=guar[j];c['minW']=min(c['minW'],w);c['maxW']=max(c['maxW'],w);c['extra']+=w-guar[j]
        out.append(dict(factors=c['factors'],P=c['P'],D=c['D'],K=len(c['labels']),gcd=str(c['gg']),subperiod=c['R2']<c['P']**(2*c['D']),minPinnedDistinctA=c['minpin'],maxfiberA=c['maxfiberA'],maxfiberB=c['maxfiberB'],homometric=c['W']==c['W2'],minDesignated=c['minW'] if c['W']==c['W2'] else None,maxDesignated=c['maxW'] if c['W']==c['W2'] else None,extraDesignated=c['extra']))
    return dict(k=k,L=L,local=local,n=n,edges=n*n,angles=out,formal_merger_labels=sum(len(v)>1 for v in reverse.values()),max_formal_per_actual=max(map(len,reverse.values())),palette_deficit=len(mapping)-len(reverse))

if __name__=='__main__':
    realgroups=[[(2,1)],[(3,2)],[(2,1),(3,2),(6,1),(10,1)]]
    outergroups=[[(4,1)],[(4,1),(6,1),(10,1),(14,1),(20,1),(24,1)]]
    cases=[(k,11,realgroups,True) for k in range(1,7)]+[(k,32,realgroups,True) for k in range(1,5)]+[(k,1,outergroups,False) for k in range(1,7)]
    out=[]
    for case in cases:
        row=compare(*case);out.append(row)
        print(row['k'],row['L'],row['local'],row['n'],[(c['P'],c['K'],c['minDesignated'],c['maxfiberA'],c['gcd']) for c in row['angles']],row['palette_deficit'],flush=True)
    with open('/mnt/data/w32-20261213t0654z/scalar_blocks.json','w') as f:json.dump(out,f,indent=2)
