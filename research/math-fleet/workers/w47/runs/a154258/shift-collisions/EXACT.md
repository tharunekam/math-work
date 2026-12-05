# Exact classification of equal admissible Fibonacci-square shifts

Research checkpoint, 2026-12-05. Observed W47 base 4530f7ef3c9c999bbdf30027a1148ee2f8eb5b54; run w47-a154258-20261204, generation 3. This is a mathematical proof of a supporting result, independently audited in Python, not a Lean verdict or a solution of the root. No other research directory is changed.

Let F_0=0,F_1=1, and U(s,t)=F_s+F_t^2 for s,t>=2. Call a pair admissible if F_s or F_t is odd. All unordered equal-shift pairs with unequal indices can be oriented as U(s,t)=U(b,u), t>u and b>s. For t>=6 they are precisely

* A_t: (s,t)=(2t-1,t), (b,u)=(2t,t-2);
* B_t: (s,t)=(2t-3,t), (b,u)=(2t-1,t-2).

For t=3,4,5 the unrestricted exceptional list is the nine pairs in the replay below. Among admissible pairs precisely six survive, with shifts 9,14,17,22,30,59. The A family is always admissible at both ends; its shift is even iff t=1 mod 3. The B family is admissible at both ends iff t=1 mod 3, in which case its shift is even.

**Proof (unbounded).** Fibonacci values are strictly increasing from index 2; equal t would imply equal s. From F_b-F_s=F_t^2-F_u^2, use F_b-F_s>=F_b-F_(b-1)=F_(b-2) and the standard addition identities
F_t^2+F_(t-1)^2=F_(2t-1), F_t^2-F_(t-2)^2=F_(2t-2).
Thus b<=2t. For t>=6,
F_t^2-F_(t-1)^2-F_(2t-3)=F_(t-1)F_(t-4)>0,
by the recurrence and the sum-of-squares identity. Since u<=t-1, b>=2t-2. There are three cases.

1. b=2t. If s<=2t-2 then F_b-F_s>=F_(2t-1)>F_t^2, impossible. Hence s=2t-1 and F_u^2=F_t^2-F_(2t-2)=F_(t-2)^2, so u=t-2. This gives A_t.
2. b=2t-1. Then F_s=F_(t-1)^2+F_u^2. This is strictly between F_(2t-4) and F_(2t-2): the lower bound follows from F_(t-1)^2=F_(2t-4)+F_(t-3)^2; the upper follows from 2F_(t-1)^2<F_(2t-2), since their difference is F_(t-1)F_(t-4)>0. Thus s=2t-3 and F_u^2=F_(t-2)^2. This gives B_t.
3. b=2t-2. Then F_s=F_u^2-F_(t-2)^2>0, forcing u=t-1. But F_(t-1)^2-F_(t-2)^2 is strictly between F_(2t-5) and F_(2t-4), by the first displayed gap identity at t-1 and F_(t-1)^2-F_(t-3)^2=F_(2t-4). Contradiction.

All asserted pairs are equal by the same addition identities. For t<=5 the upper bound b<=2t still holds, so the small table is exhaustive (t=2 is impossible). Parity follows from F_k even iff 3 divides k.

**No triple collisions.** Every large-t edge has high-t endpoint with first index 2t-1 or 2t-3, and low-t endpoint with first index 2t+4 or 2t+3 when expressed using its own second index t. These sets are disjoint, and each endpoint determines its unique edge. The small edges surviving parity are pairwise disjoint and do not meet a large edge (the only low-t endpoints to check have t=4,5, with first indices 11,12 or 13,14). Hence every admissible shift has at most two distinct ordered pairs. This also bounds each fixed prime's contribution to a(n) by 2.

**Exact correction.** For shift parity e, let O_e(X) count admissible ordered index pairs of that parity with U<=X, and D_e(X) count distinct shifts. Put a_t=F_(2t-1)+F_t^2 and b_t=F_(2t-3)+F_t^2. Then O_1-D_1 equals the count of {9,17,59} <=X plus the count of t>=6 with t!=1 mod3 and a_t<=X. O_0-D_0 equals the count of {14,22,30} <=X plus the counts of t>=6 with t=1 mod3 and a_t<=X or b_t<=X (sum of two counts). Both corrections are log(X)/(3 log(phi))+O(1), by Binet. For input n, replace X by n-3 and subtract only those listed duplicate shifts for which n-U is prime to obtain the exact number of distinct prime summands from the OEIS ordered count.

On any fixed AP, replacing ordered pairs by distinct shifts in a first-moment estimate changes the averaged representation count by O(1), using the prime-count upper bound O(X/log X) per collision shift and O(log X) collision shifts. Thus it does not change the leading log X coefficient. It improves finite-conductor bounds by removing duplicate shifts exactly, but cannot by itself bridge the unrestricted primality gap.

## Independent replay (Python 3, arbitrary precision)
```python
from collections import defaultdict
from itertools import combinations
import json
T=400
f=[0,1]
for _ in range(2*T+2): f.append(f[-1]+f[-2])
small=[((3,3),(5,2)),((5,3),(6,2)),((5,4),(7,2)),((7,4),(8,2)),((4,4),(6,3)),((6,4),(7,3)),((7,5),(9,3)),((9,5),(10,3)),((5,5),(8,4))]
def pair(a,b): return tuple(sorted((a,b)))
def allowed(a): s,t=a;return bool(f[s]%2 or f[t]%2)
expected={pair(a,b) for a,b in small}
for t in range(6,T+1):
    expected.add(pair((2*t-1,t),(2*t,t-2)))
    expected.add(pair((2*t-3,t),(2*t-1,t-2)))
seen=defaultdict(list)
for t in range(2,T+1):
    for s in range(2,2*T+1):
        seen[f[s]+f[t]**2].append((s,t))
actual={pair(a,b) for v in seen.values() for a,b in combinations(v,2)}
assert actual==expected
eligible={pair(a,b) for a,b in actual if allowed(a) and allowed(b)}
assert max(sum(map(allowed,v)) for v in seen.values())==2
print(json.dumps({'t_max':T,'s_max':2*T,'index_pairs':(T-1)*(2*T-1),'unrestricted_collision_pairs':len(actual),'eligible_collision_pairs':len(eligible),'maximum_eligible_multiplicity':2},sort_keys=True))
for X in (10**12,10**18,10**40,10**100):
    counts=[0,0];distinct=[0,0];pred=[0,0]
    for shift,v in seen.items():
        if shift<=X:
            k=sum(map(allowed,v));counts[shift%2]+=k;distinct[shift%2]+=bool(k)
    for a,b in eligible:
        s,t=a;shift=f[s]+f[t]**2
        if shift<=X:pred[shift%2]+=1
    assert [counts[e]-distinct[e] for e in range(2)]==pred
    assert f[2*T]>X and f[T]**2>X
    print(X,counts,distinct,pred)
```

Executed locally, exit 0. 318801 index pairs, 799 unrestricted collision pairs, 533 eligible collision pairs, maximum eligible multiplicity 2. All four exact correction checks passed:
| X | Ordered even,odd shift | Distinct even,odd shift | Correction |
| --- | --- | --- | --- |
| 10^12 | 739,749 | 720,730 | 19,19 |
| 10^18 | 1653,1638 | 1624,1610 | 29,28 |
| 10^40 | 8188,8190 | 8125,8126 | 63,64 |
| 10^100 | 50721,50959 | 50562,50799 | 159,160 |

The local runtime has no Lean/lake and cannot fetch git via DNS. The pinned compiler has not checked this new proof. The known exact million theorem and numerical trillion bound are unchanged. Second-trillion preflight succeeded, all ten shards queued when read; no coverage promotion. No upstream filing.
