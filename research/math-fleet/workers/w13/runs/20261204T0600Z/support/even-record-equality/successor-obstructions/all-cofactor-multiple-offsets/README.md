# Exact limitation of all cofactor-multiple offsets
Root UNSOLVED. Isolated support; W49 generation 4 remains principal. This extends the earlier limitation of one particular primitive-divisor estimate to every cofactor-multiple offset.

Let B>=2, p an odd prime coprime to B, T=2 tau(B)=tau(pB), r=pB, n=r+T-2. Define M(B)=max_{1<=j<B} tau(j) and C(B)=max(0,max_{1<=d<B} floor((2 tau(B-d)-T)/d)). Every positive predecessor divisible by p has the unique form m=p(B-d), 1<=d<B. Prime multiplication increases divisor count by at most two: if e=v_p(B-d), the exact factor is (e+2)/(e+1). Thus p>C(B) implies tau(m)<=2 tau(B-d)<T+pd and m+tau(m)<r+T=n+2. If p>=T-2 there is no multiple of p strictly between r and n. Consequently p>max(C(B),T-2) implies r is the unique maximizing positive multiple of p in [1,n). Any earlier tie or violation against Good(n) must occur at an index not divisible by p. This does not establish Good(n).

For B=2q^((q-1)/2), T=2q+2 with q odd prime >=5 distinct from p. C(B)<=max(0,2M(B)-T). Wigert's maximal-order theorem gives log M(B)<=(log 2+o(1))*log B/log log B=(log 2/2+o(1))*q as q tends to infinity. Apply the eventual pointwise bound uniformly to j<B by monotonicity of log j/log log j for j>e^e; finitely many small j are harmless. Thus for any epsilon>0 and sufficiently large q, p>exp((log 2/2+epsilon)q) defeats the entire cofactor-multiple offset approach, not merely the previously used cyclotomic lower bounds. No converse at this exponential scale is proved.

There are infinitely many wheel-compatible p in this regime for each q. W=360360, g=gcd(B,W)=2 or 2q, H=W/g. Then W|n iff p is in the class R=-(2q/g)(B/g)^(-1) mod H. Both factors are units: odd prime powers in W have exponent one except 3, which is not q; the 2-part of B is exactly two. Dirichlet supplies arbitrarily large primes in this reduced class. In particular none equal q eventually. For the six fixed q below, EVERY wheel-compatible prime p already lies in the barrier regime.

## Exact finite certificate
M(B) is computed exactly by enumerating nonincreasing positive exponent vectors on consecutive primes starting at 2, with product <B. Sorting exponents descending and assigning the smallest primes can only decrease a number without changing its divisor count, so this enumerates a maximizer. Stop a branch only when its product reaches B or its exponent increases. For C(B), enumerate d in increasing order until d*max(C_partial+1,3)>2M-T. All six rows terminate with C_partial>=3, so omitted d cannot improve C. The relaxed cap is exact as a maximum over d, not necessarily the largest admissible prime. For the latter, enumerate odd primes p<=C, p!=q descending and d<=floor((2M-T)/p), computing the exact factor (e+2)/(e+1). The first witness gives the greatest prime with predecessor tie or excess, and the strict version is computed separately. All factorization is by complete trial division; Python Eratosthenes and independent JS linear sieve agree. All products affecting JS comparisons are exact safe integers (the B values are at most 645375395558; exponent-vector recursion uses only small primes).

|q|M(B)|C(B)|Largest actual p with predecessor excess or tie|Least positive wheel residue R|
|---:|---:|---:|---:|---:|
|5|10|4|none|7207|
|7|24|10|5|18911|
|11|180|7|7|6179|
|13|448|106|103|2003|
|17|2400|198|197|70723|
|19|6144|100|97|148139|

In all six rows R>max(C(B),T-2). Thus every wheel-compatible candidate in these unbounded-in-p families has unique attainment among multiples of p. Every true counterexample to its budget must be off that sublattice. This is not an endpoint scan, not a root witness, and not an exclusion of these candidates themselves. The 6888 exponent-vector nodes and 198 first-pass d checks are complete for the stated maxima; full witness triples and per-row counts in stdout. The asymptotic extension uses classical Wigert and Dirichlet, while the finite certificate needs neither.

## Limitations
Lean arithmetic bridge is a draft conditional on the prime-multiplication bound and certificate inequality. No Lean executable, direct git DNS fails; no independent theorem-review subagent or authenticated site heartbeat available. Existing CI success 47457197309 does not cover this source. Next: compile bridge and formally verify maximum enumerator; seek off-sublattice actual violations or a whole witness. No registry, site, parent state, or upstream mutation.
