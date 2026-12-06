# Factored prime-block common-neighbor budget (research only)

Let A,B be disjoint n-point Gaussian integer masks in disks of radii R_A,R_B. Let P_i be pairwise disjoint nonempty sets of split rational primes, and let J be a nonempty family of distinct subsets of the block indices. Form L by choosing exactly one prime from every block in a member of J and multiplying them. All choices are included; the empty index set, if allowed, contributes 1. The CRT period need not fit either disk. Edges are covered exactly when some d in L divides their actual positive squared norm. Let E=eta*n² covered ordered edges, eta>0, eta*n>=16.

## Two-pin weighted bound

For any distinct pins a,a' in A, put h=N(a-a'), W(d,e)=2^omega(lcm(d,e)), g(d,e,h)=gcd(d,e,h). As proved in the preceding common-neighbor theorem, simultaneous d,e neighborhoods lie in at most W(d,e) ideal cosets of index de/g. Hence their count in B is at most W(d,e)(1+2R_B sqrt(g/(de)))². Sum over ordered d,e (overlap is permitted) and apply Cauchy to the middle term:

S0=Σ W(d,e), S1(h)=Σ W(d,e)g(d,e,h)/(de).

C(a,a') <= S0 + 4R_B sqrt(S0*S1(h)) + 4R_B² S1(h) <= 2S0+8R_B² S1(h).

The partial-cover spatial wedge argument supplies a pair with C(a,a')>=eta² n/4 and 0<h<=H=128 R_A²/(eta*n). Thus

    eta² n/4 <= 2 S0 + 8 R_B² S1*(H),

where S1*(H)=max S1(U) over prime subsets U whose product <=H, interpreting g(d,e,U) as the product of common primes belonging to U. The support of any actual h is feasible because its squarefree divisor product divides h. This is an upper envelope on common-neighbor capacity, not an actual distance palette, nor a sufficient condition for coverage.

## Exact local factorization (all block-selection patterns)

For an ordered pair J,K in the block-index family, the two divisors have independent choices within every block. We write c_i=|P_i| and a_i=Σ_{p in P_i}1/p, b_i=Σ 1/p². The S0 factor from a block is 1 if neither divisor uses it, 2c_i if exactly one uses it, and 4c_i²-2c_i if both use it. The S1 factor is respectively

    1,
    2 a_i,
    B_i + Σ_{p in P_i ∩ U} 2(p-1)/p²,    B_i=4a_i²-2b_i.

Indeed, for the both-use case, distinct primes p,q contribute 4/(pq); equal primes p=q contribute 2/p² if p not in U and 2/p if p in U. This gives the displayed diagonal correction exactly. Multiply the local factors and sum over ordered J,K to obtain S0 and S1(U). Distinct supports of block selections and distinct primes ensure that there are no duplicate alphabet members.

The cost constraint Σ_{p in U} log p <= log H couples otherwise independent blocks. For a scalable relaxation, let rho=max_{i,p in P_i} [2(p-1)/(p² B_i log p)]. Each B_i>0 (nonempty block). Since 1+x<=exp(x), each product of S1 factors is <= its empty-support value times exp(Σ_{p in U} rho log p) <= H^rho times its empty-support value. Summing gives

    S1*(H) <= min(S1(all primes), S1(empty)*H^rho).

For small block alphabets the exact subset optimization is preferable. It is bounded by the old min-divisor estimate: S0 <= |L|² 2^W and S1*(H) <= |L|² 2^W H/d_min². Thus the new rational bound is never larger than the old bound after the same squared-term simplification, and can be much smaller for distinct prime choices and widely separated blocks. Neither bound counts attained palettes. If H<1 then the spatial wedge pair cannot exist; the theorem uses H>=1.

## Verification

The separate overlap-audit.js uses exact BigInt arithmetic with denominator P². It enumerates every ordered divisor pair directly, and separately computes the block-local product formula for every support subset. The finite budgets are solved exactly by comparing support products to the rational H. It also reconstructs the spatial groups and checks actual covered wedges for saved masks satisfying eta*n>=16. The full-coverage budgets for other masks are counterfactual necessary conditions, not actual coverage claims.

Self-review: the bound is on ordered common neighbors at one close pair, each divisor pair is summed only as an upper bound; gcd need not equal the entire close displacement norm. Cauchy uses nonnegative W and g/de. In the exponential relaxation the exponent for a block used only once is zero; taking the max rate over all blocks remains valid. No root proof, no independent human review, and no kernel verification of this analytical theorem. The new standalone Lean file checks only the algebraic core when compiled, not the geometric or asymptotic result.
