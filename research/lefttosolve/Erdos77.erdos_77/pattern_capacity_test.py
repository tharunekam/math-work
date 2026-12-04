from itertools import combinations

def clique_caps(adj):
    n=len(adj); full=(1<<n)-1
    red=[0]*(full+1); blue=[0]*(full+1)
    for S in range(1,full+1):
        bit=S&-S; v=bit.bit_length()-1; T=S^bit
        red[S]=max(red[T],1+red[T&adj[v]])
        blue[S]=max(blue[T],1+blue[T&~adj[v]])
    return red,blue

def analyze(adj,k):
    red,blue=clique_caps(adj); full=(1<<len(adj))-1
    # Exact small Ramsey table; used for k=4.
    R={(2,2):2,(2,3):3,(2,4):4,(3,3):6,(3,4):9,(4,4):18}
    def B(a,b):
        if min(a,b)==0:return 0
        return R[tuple(sorted((a+1,b+1)))]-1
    p=[(S,k-1-red[S],k-1-blue[full^S]) for S in range(full+1)
       if red[S]<=k-2 and blue[full^S]<=k-2]
    single=max((B(a,b) for S,a,b in p),default=0)
    double=0; witness=None
    for i,(S,a,b) in enumerate(p):
        for T,c,d in p[i:]:
            rr=k-1-red[S&T]; bb=k-1-blue[full^(S|T)]
            for x in range(1,a+1):
                z=min(c,rr-x)
                if z>0 and (val:=B(x,b)+B(z,d))>double:
                    double=val; witness=(S,T,'red',x,b,z,d)
            for y in range(1,b+1):
                z=min(d,bb-y)
                if z>0 and (val:=B(a,y)+B(c,z))>double:
                    double=val; witness=(S,T,'blue',a,y,c,z)
    return len(p),single,double,witness

def induced(adj,vs):
    return [sum(1<<j for j,w in enumerate(vs) if adj[v]>>w&1) for v in vs]

if __name__=='__main__':
    c5=[(1<<((v+1)%5))|(1<<((v-1)%5)) for v in range(5)]
    a=analyze(c5,4)
    assert a[:3]==(32,3,5)
    print('C5, k=4:',a)
    q={i*i%17 for i in range(1,17)}
    p17=[sum(1<<j for j in range(17) if (j-i)%17 in q) for i in range(17)]
    r,b=clique_caps(p17)
    assert r[-1]==b[-1]==3
    for h in range(1,9):
        a=analyze(induced(p17,list(range(17-h))),4)
        assert max(a[1],a[2])<=h
        print('Paley17 h=',h,':',a)
