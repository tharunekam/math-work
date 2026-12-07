"""Replay the harmonic profile using exact integers and a common denominator."""
from math import comb, lcm
import json

def verify(width=72, top=320):
    common=1
    for t in range(1,top+1):
        common=lcm(common,t)
    harmonic=[0,0]
    for m in range(1,top):
        harmonic.append(harmonic[-1]+common//m)
    den=64*16**(top-2)
    W=[den,den,den//64]
    stop,high=4,True
    for i in range(3,top+1):
        if i>stop:
            stop,high=stop*stop,not high
        W.append(W[-1]*(9 if high else 1)//16)
    C=[[comb(n,i) for i in range(n+1)] for n in range(top+1)]
    rows=[]
    for m in range(top+1):
        nums={}
        j,threshold=2,16
        while threshold<m:
            nums[j]=common+harmonic[m]-harmonic[threshold]
            j,threshold=j+1,threshold*threshold
        D=1
        for u in nums.values():
            D*=u
        f=D
        weights=[]
        for i in range(m+1):
            if i in nums:
                f=(f//nums[i])*common
            weights.append(W[i]*f)
        rows.append((weights,den*D))
    seed=[[1,1,1,1],[1,2,3,4],[1,3,6,9],[1,4,9,18]]
    def model(a,b):
        w,d=rows[max(a,b)]
        F=sum(w[i]*C[a][i]*C[b][i] for i in range(min(a,b)+1))
        x,y=min(a,3),min(b,3)
        correction=seed[x][y]-(1+x*y)
        return max((F+d-1)//d,1+a*b+correction)
    pascal=joins=coefficients=proportional=0
    for a in range(width+1):
        for b in range(width+1):
            u=model(a,b)
            if a<4 and b<4:
                assert u==seed[a][b]
            if a and b:
                assert u<=model(a-1,b)+model(a,b-1)
                assert u>=model(a-1,b)+b and u>=model(a,b-1)+a
                pascal+=1
                joins+=2
    for m in range(top):
        u,d=rows[m]
        v,e=rows[m+1]
        for i in range(m+1):
            assert v[i]*C[m+1][i]*d >= u[i]*C[m][i]*e
            if i:
                assert u[i]<=u[i-1]
            coefficients+=1
    samples=list(range(2,width+1))+list(range(80,top,8))
    for n in samples:
        H=model(n,n)
        for r in range(1,n//2+1):
            assert H-1 <= 3**r*(model(n-r,n+1)-1)
            proportional+=1
    high_steps=[n+1 for n in range(1,top) if model(n+1,n+1)>=3*model(n,n)]
    return dict(full_square_max_degree=width,maximum_degree=top,seed_size=4,
        pascal_cells=pascal,join_inequalities=joins,binomial_growth_comparisons=coefficients,
        proportional_interval_samples=len(samples),rounded_proportional_comparisons=proportional,
        threefold_indices=len(high_steps),threefold_indices_at_least_256=sum(i>=256 for i in high_steps),
        first_six_threefold_indices=high_steps[:6],last_six_threefold_indices=high_steps[-6:],
        final_diagonal_integer=str(model(top,top)))

if __name__=="__main__":
    print(json.dumps(verify(),indent=2))
