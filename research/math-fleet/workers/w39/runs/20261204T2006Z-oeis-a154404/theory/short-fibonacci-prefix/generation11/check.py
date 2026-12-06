import json, math
from collections import Counter, defaultdict
T=1024
C=[1]
for t in range(T):
    c, rem=divmod(C[-1]*2*(2*t+1),t+2)
    assert rem==0
    C.append(c)
V=[(c&-c).bit_length()-1 for c in C]
assert all(v==(t+1).bit_count()-1 for t,v in enumerate(V))
assert all(C[t]==math.comb(2*t,t)//(t+1) for t in range(T+1))
checks=0; counts=Counter()
for t in range(1,T+1):
    counts[V[t]]+=1
    m=(t+1).bit_length()-1
    for v in range(11):
        assert math.comb(m,v+1)-1<=counts[v]<=math.comb(m+1,v+1)
        checks+=1
F=[0,1]
for s in range(2,81):F.append(F[-1]+F[-2])
results=[]
for K in [2,3,6,12,30,50,80]:
    for v in range(5):
        rows=[t for t in range(1,T+1) if V[t]==v]
        shifts=Counter(F[s]+C[t] for s in range(2,K+1) for t in rows)
        E=sum(m*(m-1)//2 for m in shifts.values())
        D=Counter(F[b]-F[a] for b in range(3,K+1) for a in range(2,b))
        assert all(m<=3 for m in D.values())
        eligible=[t for t in rows if C[t]<=2*F[K]]
        E2=sum(D[C[b]-C[a]] for j,b in enumerate(eligible) for a in eligible[:j])
        assert E==E2
        for e in [0,1]:
            required=e if v==0 else 1-e
            A=sum(F[s]%2==required for s in range(2,K+1))
            assert A*len(rows)==sum(m for h,m in shifts.items() if h%2==1-e)
        results.append([K,v,len(rows),E])
print(json.dumps({'catalans_checked':T+1,'binomial_inequalities':checks,'collision_and_parity_cases':len(results),'rows_K_v_inventory_collisions':results},indent=2,sort_keys=True))
