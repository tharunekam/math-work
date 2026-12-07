"""Independent, solver-free verifier for shifted integer rows and their small models."""
from collections import Counter
from functools import lru_cache
from itertools import combinations,product
from pathlib import Path
import gzip,hashlib,json

ROOT=Path(__file__).resolve().parent

def require(ok,reason):
    if not ok:raise ValueError(reason)

def read(name):
    return json.loads(gzip.decompress((ROOT/name).read_bytes()))

@lru_cache(maxsize=None)
def integer_support(q,sg,mode,U,V):
    if mode==0: co=(-1,-1,2*q+1,sg*(2*q+1),-q*(q+1))
    elif sg==1 and mode==1: co=(0,0,0,0,0)
    elif sg==1 and mode==2: co=(0,0,2*V,2*U,-2*U*V)
    elif sg==-1 and mode==1: co=(0,0,-2*V,0,0)
    elif sg==-1 and mode==2: co=(0,0,0,-2*U,0)
    else:raise ValueError('unknown signed support')
    a,b,c,d,e=co
    for u in range(U+1):
        vconstant=a*u*u+c*u+e
        vlinear=d-2*sg*u
        for v in range(V+1):require(b*v*v+vlinear*v+vconstant<=0,'invalid difference support')
    return co

@lru_cache(maxsize=None)
def product_support(mask,cap,sg):
    require(mask>=0 and mask.bit_length()<=cap*cap,'bad mask')
    f,g=[0]*(cap+1),[0]*(cap+1); c=0
    for i in range(1,cap+1):
        for j in range(1,cap+1):
            use=(mask>>((i-1)*cap+j-1))&1
            if sg==1:
                if use:f[i]+=2
                else:g[j]+=2
            elif use:
                f[i]-=2;g[j]-=2;c+=2
    for v in range(1,cap+1):f[v]+=f[v-1];g[v]+=g[v-1]
    for a in range(cap+1):
        for b in range(cap+1):require(2*sg*a*b<=f[a]+g[b]+c,'invalid sum support')
    return f,g,c


def verify_decomposition(x):
    n,k,cap,h,sg=(x[w] for w in ('N','card','cap','shift','sign'))
    require(0<h<=2*n and sg in (-1,1) and 0<=k<=n+1,'bad range')
    num=2*n+1-h; co=Counter(); const=0
    require(len(x['q'])==len(x['modes'])==len(x['masks'])==num,'length mismatch')
    block_start=0; group=0; local=Counter(); local_const=0
    for s in range(num):
        u,v=abs(s-n),abs(s-n+h)
        if u==v:local['e',u]+=2*sg
        elif min(u,v)==0:local['d',max(u,v)]+=2*sg*k
        else:
            U=min(k,n+1-u);V=min(k,n+1-v)
            a,b,c,d,e=integer_support(x['q'][s],sg,x['modes'][s],U,V)
            local['e',u]+=a;local['e',v]+=b;local['d',u]+=c;local['d',v]+=d;local_const+=e
        f,g,c=product_support(x['masks'][s],cap,sg)
        local_const-=c
        for r in x['r_support'][s]:local['r',s,r]-=f[r]
        for r in x['r_support'][s+h]:local['r',s+h,r]-=g[r]
        block=x['blocks'][group]
        if s+1==block['end']:
            require(block['start']==block_start and block['end']>block_start,'improper partition')
            got={tuple(key):value for value,*key in block['row']}
            require(got=={key:v for key,v in local.items() if v} and block['rhs']==-local_const,'block row mismatch')
            co.update(local);const+=local_const;local=Counter();local_const=0
            block_start=s+1;group+=1
    require(group==len(x['blocks']) and block_start==num,'incomplete partition')
    undup={tuple(name):v for v,*name in x['row']}
    require(len(undup)==len(x['row']),'duplicate coefficient')
    require(undup=={name:v for name,v in co.items() if v} and x['rhs']==-const,'row coefficients differ')
    if 'point' in x:
        pv={tuple(name):v for v,*name in x['point']}; scale=x['point_scale']
        require(set(pv)==set(undup) and scale>0,'missing point terms')
        numerator=sum(pv[v]*c for v,c in undup.items())-x['rhs']*scale
        return {'shift':h,'sign':sg,'violation_numerator':numerator,'denominator':scale,'terms':len(undup)}

def exhaustive(cases):
    grouped={}
    for row in cases:
        verify_decomposition(row);grouped.setdefault((row['N'],row['card']),[]).append(row)
    sets=checks=identities=block_checks=0; most={}
    for (n,k),rows in grouped.items():
        peak=-10**40
        for subset in combinations(range(n+1),k):
            sets+=1
            r,d=Counter(),Counter()
            for a,b in product(subset,repeat=2):r[a+b]+=1;d[a-b]+=1
            fullquad=Counter()
            for a,b,c,e in product(subset,repeat=4):fullquad[(c+e)-(a+b)]+=1
            for h in range(1,2*n+1):
                c=sum(r[s]*r[s+h] for s in range(2*n+1-h)); z=sum(d[t]*d[t+h] for t in range(-n,n+1-h))
                require(c==z==fullquad[h],'unequal autocorrelations');identities+=1
            for row in rows:
                lhs=0
                for a,kind,t,*v in row['row']:
                    if kind=='r':lhs+=a*(r[t]==v[0])
                    elif kind=='e':lhs+=a*d[t]*d[t]
                    else:lhs+=a*d[t]
                margin=lhs-row['rhs'];peak=max(peak,margin);checks+=1
                require(margin<=0,'genuine set violates row')
                for B in row['blocks']:
                    z=sum(2*row['sign']*(d[s-n]*d[s-n+row['shift']]-r[s]*r[s+row['shift']]) for s in range(B['start'],B['end']))
                    part=sum(a*(d[t] if kind=='d' else d[t]**2 if kind=='e' else int(r[t]==v[0])) for a,kind,t,*v in B['row'])
                    require(part-B['rhs']<=z,'genuine set violates localized row');block_checks+=1
        most[str(k)]=peak
    return {'subsets':sets,'ordered_quadruple_identity_checks':identities,'complete_integer_row_tests':checks,'localized_integer_row_tests':block_checks,'largest_true_residual_by_cardinality':most}

if __name__=='__main__':
    s='small-shift-rows.json.gz';f='size52-shift-rows.json.gz';records=read(f)
    answer={'production_rows':[verify_decomposition(row) for row in records],'exhaustive':exhaustive(read(s)),
        'certificate_sha256':{file:hashlib.sha256((ROOT/file).read_bytes()).hexdigest() for file in (s,f)}}
    print(json.dumps(answer,indent=2))
