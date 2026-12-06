"""Finite regression for moving valuation strata; not a proof of asymptotics."""
import math,json,random
N=4096
C=[1]*(N+1)
for t in range(1,N+1):
    C[t]=C[t-1]*(4*t-2)//(t+1)
    assert C[t]==math.comb(2*t,t)//(t+1)
    assert (C[t]&-C[t]).bit_length()-1==(t+1).bit_count()-1
    if t>=2:assert C[t]>=2*C[t-1]
# Independent exact digit DP counts positive integers <=M with k ones.
def dp(M,k):
    if k<0:return 0
    if M==0:return int(k==0)
    j=M.bit_length()-1
    return (math.comb(j,k) if k<=j else 0)+dp(M-(1<<j),k-1)
bounds=0
for T in [1,2,3,5,17,127,129,1023,2047,3071,4095,4096]:
    M=T+1;m=M.bit_length()-1
    for k in range(1,m+2):
        J=sum((t+1).bit_count()==k for t in range(1,T+1))
        assert J==dp(M,k)-int(k==1)
        lo=math.comb(m,k) if k<=m else 0
        assert lo-int(k==1)<=J<=math.comb(m+1,k)
        bounds+=1
F=[0,1]
for s in range(2,81):F.append(F[-1]+F[-2])
rng=random.Random(154404); cases=0; collisions=0
for K in [4,5,8,16,32,64,80]:
    for T in [7,13,31,64,127]:
        rows=[t for t in range(1,T+1) if rng.randrange(3)!=0]
        for e in [0,1]:
            P=[(s,t,F[s]+C[t]) for s in range(2,K+1) for t in rows if (F[s]+C[t])%2==1-e]
            assert 6*len(P)>=K*len(rows)
            seen={}
            for s,t,h in P:
                for a,b in seen.get(h,[]):
                    assert a!=s and b!=t and max(C[b],C[t])<=2*F[K] and h<=3*F[K]
                    collisions+=1
                seen.setdefault(h,[]).append((s,t))
            cases+=1
print(json.dumps(dict(catalan_recurrence_binomial_valuation=N,digit_dp_and_binomial_bounds=bounds,arbitrary_row_parity_cases=cases,collision_localization_pairs=collisions),sort_keys=True))
