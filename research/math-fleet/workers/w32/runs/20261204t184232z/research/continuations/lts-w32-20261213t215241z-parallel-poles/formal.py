from search import *
from collections import defaultdict

D=((0,0),(1,0),(0,1))
U=((1,0),(-1,0),(0,1),(0,-1))
def canon(d):return min(tuple(mul(u,z) for z in d) for u in U)
def representatives(b):
    words=[w for w in product(range(3),repeat=b) if w!=(1,)*b]
    A=[w for w in words if sum(k!=0 for k in w)%2==0]
    B=[w for w in words if sum(k!=0 for k in w)%2==1]
    return sorted({canon(tuple((D[u][0]-D[v][0],D[u][1]-D[v][1]) for u,v in zip(a,c))) for a in A for c in B})
def values(reps,b,T,S):
    gs=[(T+j*S,1) for j in range(1,b+1)]
    ws=[gp(gs[:j]+gs[j+1:]) for j in range(b)]
    out=[]
    for d in reps:
        z=[mul(u,v) for u,v in zip(d,ws)]
        out.append(sum(x for x,y in z)**2+sum(y for x,y in z)**2)
    return out

def run():
    records=json.load(open('results.json'))
    out=[]
    for a in records:
        b=a['b'];reps=representatives(b);assert len(reps)==a['generic'];rows=[];witnesses=[]
        for S in sorted({r[1] for r in a['rows']}):
            samples=[values(reps,b,T,S) for T in range(2*b-1)]
            # Integer norm-polynomial degree <=2b-2; these distinct nodes exactly identify it.
            fprints=list(zip(*samples)); classes=len(set(fprints)); extra=0; max_loss=0
            for r in a['rows']:
                T,s,n,K,P,ns,h,pa,pb=r
                if s!=S:continue
                v=values(reps,b,T,S);labels=set(v);assert len(labels)==K
                hv=0
                for L in sorted(labels):hv=(1000003*hv+L)%((1<<127)-1)
                assert str(hv)==h and K<=classes
                if K<classes:
                    extra+=1;max_loss=max(max_loss,classes-K)
                    if len(witnesses)<4:
                        m=defaultdict(dict)
                        for L,f,d in zip(v,fprints,reps):m[L][f]=d
                        L,group=next((L,group) for L,group in sorted(m.items()) if len(group)>1)
                        ws=list(group.items())[:2]
                        witnesses.append(dict(T=T,S=S,L=str(L),d=ws[0][1],e=ws[1][1],d_values=list(map(str,ws[0][0])),e_values=list(map(str,ws[1][0]))))
            rows.append(dict(S=S,formal=classes,valid=sum(r[1]==S for r in a['rows']),nongeneric=extra,max_loss=max_loss))
        out.append(dict(b=b,gram=len(reps),rows=rows,nongeneric=sum(r['nongeneric'] for r in rows),formal_loss_steps=[r['S'] for r in rows if r['formal']<len(reps)],witnesses=witnesses))
    C=[(x,y) for x in range(-2,3) for y in range(-1,2) if abs(x)!=2 or y==0]
    ns=sorted({(x-u)**2+(y-v)**2 for x,y in C for u,v in C})
    assert len(C)==11 and max(ns)==16 and 13 not in ns
    return dict(steps=out,product_difference_norms=ns)
if __name__=='__main__':print(json.dumps(run(),separators=(',',':')))
