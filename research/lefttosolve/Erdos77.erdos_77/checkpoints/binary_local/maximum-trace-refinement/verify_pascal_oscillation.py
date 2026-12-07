from math import comb
import json

def count(N=96,M=4):
    seed=[[1,1,1,1],[1,2,3,4],[1,3,6,9],[1,4,9,18]]
    e=[0,0,6]
    boundaries=[4,16,256]
    for i in range(3,N+1):
        block=next((u for u,b in enumerate(boundaries) if i<=b),3)
        e.append(e[-1]+(2 if block%2==0 else 4))
    den=1<<e[-1]
    W=[1<<(e[-1]-j) for j in e]
    binom=[[comb(n,i) for i in range(n+1)] for n in range(N)]
    raw=[[sum(W[i]*binom[a][i]*binom[b][i] for i in range(min(a,b)+1)) for b in range(N)] for a in range(N)]
    out=[]
    for a in range(1,N+1):
        row=[]
        for b in range(1,N+1):
            u,v=min(a,M),min(b,M)
            donor=seed[u-1][v-1]-(1+(u-1)*(v-1))
            row.append(max((raw[a-1][b-1]+den-1)//den,1+(a-1)*(b-1)+donor))
        out.append(row)
    pascal=0
    cov=0
    for a in range(N):
        for b in range(N):
            assert out[a][b]==out[b][a]
            if a and b:
                assert out[a][b]<=out[a-1][b]+out[a][b-1]
                assert out[a][b]>=out[a-1][b]+b
                pascal+=1
            if a<M and b<M: assert out[a][b]==seed[a][b]
        if a+1<N: assert raw[a+1][a+1]<=4*raw[a][a]
        if a+1>=N: continue
        for r in range(1,a+1):
            assert raw[a-r][a+1]*comb(2*a,a)>=raw[a][a]*comb(2*a+1-r,a-r)
            cov+=1
    return dict(max_index=N,seed_size=M,pascal_cells=pascal,mixed_covariance_cells=cov,
                edges=[out[0][-1],out[1][-1]],diagonal_last=str(out[-1][-1]),
                first_twenty_diagonal=[out[k][k] for k in range(20)])

if __name__=="__main__": print(json.dumps(count(),indent=2))
