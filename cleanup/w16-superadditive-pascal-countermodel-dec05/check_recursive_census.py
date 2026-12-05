from math import comb,factorial
from check_moments import model

def check(M,limit):
    W=model(M,limit); count=0; fail=[]; strong=[]
    for n in range(1,limit+1):
        N=W[n][n]; prod=1
        for s in range(1,n+2):
            prod*=W[n-s+1][n]
            if s<2: continue
            C=min(comb(N,s),2*prod//factorial(s))
            A=W[s-1][n]; B=W[max(0,n-s)][n]
            cut=1
            while (1<<cut)*A<N: cut+=1
            assert (1<<cut)*A>=N
            for q in range(cut):
                count+=1
                if N*(N-1)**q>(1<<max(0,q-1))*(2*A*N**q+C*B**q):
                    fail.append((n,s,q))
                if 2*N**(q+1)>(1<<q)*(2*A*N**q+C*B**q):
                    strong.append((n,s,q))
    return dict(M=M,limit=limit,explicit_moments=count,failures=fail,strong_failures=strong)
if __name__=='__main__':
    import json
    for M in (2,4,9):
        print(json.dumps(check(M,128)))
