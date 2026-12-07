# Exact isolated-critical-prime sums at three quarters

This evaluates the finite sum in critical-quarter-smooth-parent-test.md (55e615e74b9ff8948a991a66d874e21dd58aac12), not the unconditional Euler CDF. Let H=Q², B be a prescribed low-prime cutoff, R_m=φ(m)/m, and V(H)=∏_{l≤H,l prime}(1−1/l). For j=−4,...,3 we computed

    H V(H) Σ_{squarefree m, P⁺(m)≤B} 1/φ(m)
                Σ_{Q≤p≤5Q/4 prime} 1_{j≤H(R_m(1−1/p)−3/4)<j+1}/(p−1).

The sum fixes every other mark up to H above B to zero and uses exactly one critical-band mark. All endpoints in j are left closed, right open; both critical-prime band endpoints are inclusive. No parent truncation was used at the reported B. B ranges over the integer parts of H^(1/4), H^(17/64) and H^(9/32), omitting B>137 to limit the workload and deduplicating equal B values. The 16 values of Q from 64 to 16384 give 44 rows, including 27 with zero mass in every displayed bin. The cutoff-ceiling omission changes the number of experiments, not a row's probability. The H^(1/4) rows use ε=0 as a boundary control; the two positive exponents use ε=1/64 and 1/32.

## Results

Representative normalized left and right masses (rounded here) are below. The complete receipt includes every bin as an exact odds fraction times H V(H), with certified outward decimal bounds.

| Q | B | left and right hit pairs | normalized [−1,0) | normalized [0,1) |
|---:|---:|:---:|---:|---:|
| 250 | 18 | 0, 1 | 0 | 0.19388157492519 |
| 256 | 19 | 0, 1 | 0 | 0.20245301778637 |
| 2401 | 79 | 24, 23 | 0.00000089192198 | 0.00000143385018 |
| 4096 | 107 | 599, 711 | 0.00024867916505 | 0.00000536882968 |
| 10000 | 133 | 3509, 3400 | 0.00000103532079 | 0.00000876947829 |
| 16384 | 128 | 979, 1001 | 0.00000004765908 | 0.00051483442121 |

The Q=250 and 256 right mass comes entirely from m=85=5·17, p=257, exact defect p(4φ(m)−3m)−4φ(m)=1. At Q=250 the same m paired with p=251 occurs in [−4,−3), outside the unit left bin. At Q=4096 the pair m=689765=5·29·67·71 and p=4451 contributes 98.8865% of the B=107 unit left mass; its unscaled integer defect is −45. At Q=16384 the pair m=1212215=5·23·83·127, p=16607 contributes 99.9018% of the B=128 unit right mass, with defect 69. These percentages are rounded down. The negative/positive disparity at Q=4096 reverses at Q=16384. Counts of hit pairs alone do not estimate their weighted mass. The finite computations yield no asymptotic sign or root verdict.

## Exact enumeration and checks

Factors 2 and 3 cannot occur for these parameters: either would force the completed ratio ≤2/3, below 3/4−4/H. Split the eligible primes 5,...,B into halves, generate every subset pair (m,φ(m)) for each half, and sort one half by its exact ratio using integer cross multiplication. Let p₀=Q, p₁=⌊5Q/4⌋. All parents hitting any displayed bin satisfy

    [(3H−16)/(4H)]p₁/(p₁−1) ≤ R_m < [(3H+16)/(4H)]p₀/(p₀−1).

This weaker interval remains valid if either endpoint p₀ or p₁ is composite. Exact binary search chooses all eligible combinations of the two halves. For K=4φ(m)−3m the exact prime bounds are (HK+16m)p≥4Hφ(m) and (HK−16m)p<4Hφ(m). Each candidate has signed ordinate H(pK−4φ(m))/(4mp); division rounds down also for negative numerators. The common odds denominator in each row is

    D=(∏_{5≤l≤B,l prime}(l−1)) lcm_{Q≤p≤5Q/4 prime}(p−1).

Every individual odds numerator is D/[φ(m)(p−1)]. The receipt includes those integer sums by bin, the integer-inverse strata, and the largest individual weight's parent and prime. To recover an exact real normalized mass, multiply that rational sum by the explicit rational H V(H). V(H) is enclosed between two integers times 2^−96. Starting from 1, the segmented prime sieve multiplies the lower and upper endpoints by (p−1)/p with outward rounding at every prime; there are 14,630,843 such primes at the largest H=268,435,456. Decimal masses are rounded outward to 20 places after the final normalization. Every cutoff exponent is confirmed with integer powers.

Two checks use different enumeration strategies:

* For all 27 rows with Q≤625 the main driver also exhaustively generated subsets of *all* primes up to B (including 2,3), paired every such parent with every critical prime, and classified the full product directly instead of using either binary-search gate.
* A separate verifier generates primes by trial division, walks a recursively pruned full subset tree, and tests the full product for every critical prime at each surviving terminal parent. It exactly reproduced all eight odds numerators, bin counts, integer-inverse counts, and integer-inverse numerators at (Q,B)=(256,22),(2401,79),(4096,107),(10000,133),(16384,128). The total was 51,758,331 visited nodes and 8,072,452 direct comparisons of completed pairs. It additionally computed the exact unreduced full Mertens numerator and denominator at H=4096,10000,65536 and verified all three interval enclosures and prime counts.

Run with Node.js, using the filenames below, without extra dependencies.

    node critical-parent-enumeration.js > critical-parent-enumeration.json
    node check-critical-parents.js critical-parent-enumeration.json

Source and output identities in tharunekam/math-work:

| File | Git blob |
|---|---|
| critical-parent-enumeration.js | 26a5da73735ace6fe793a06c1ab1ee6bd741d009 |
| critical-parent-enumeration.json | 621246d9e0cab73b7647a953e5b7b4808efcd8da |
| check-critical-parents.js | 7a04011d952d0b904e3c8aa65abccb2dd374a4ab |
| check-critical-parents.json | a8ee534c5ef84cb4c7249e094074f3ef8732ddaa |

## Signed arithmetic for an integer inverse

Write g=gcd(m,φ(m)), d=m/g, c=φ(m)/g, and k=4c−3d. For all contributing parents at sufficiently large Q, R_m>3/4, k>0, d is odd and 3∤d. Also gcd(k,d)=1 since gcd(c,d)=1 and d is odd. The ideal inverse T=4c/k=1+3d/k is an integer exactly when k=1 or 3. Then T is even, and T−1 equals 3d if k=1 or d if k=3. With t=H(R_m(1−1/p)−3/4), the exact formula is

    t = 3Q²(p−T)/[4p(T−1)].

In the unit left bin and the stated prime band the only possible odd prime is p=T−1: the next odd offset −3 already has |t|≥9Q²/[4p(p+2)]>1 for Q≥64, and the magnitude increases at larger negative offsets for fixed p. For k=1, 3d cannot be this prime (d=1 would give p=3). For k=3, d is B-smooth so d cannot be the prime p>B. Thus every integer-inverse parent gives exactly zero unit left mass. On the right, an offset ≥3 gives t≥9Q²/[4p(p−4)]>1; p=T+1, if prime and in the band, gives 0<t=3Q²/[4p(p−2)]<1. These statements hold for every admissible m, without assuming a bound on its rank, and apply beyond the computed data.

The full integer defect pK−4φ(m) equals g times the reduced successor defect Δ=(p−1)k−3d. In general gcd(k,Δ)=gcd(k,3), Δ is odd, and gcd(d,p−1)|Δ. The prime p cannot divide φ(m), since it exceeds every prime factor of m. Hence the reduced denominator after adding p is dp/gcd(d,p−1). The support of a bounded signed window forces |Δ|≪_I k and in particular gcd(d,p−1)≪_I k, as no squarefree Euler ratio equals 3/4.

## An all-rank high-cancellation estimate

Fix a bounded window I. Without bounding rank, the part of the normalized sum for which g≥G_k, for any chosen positive lower thresholds G_k, is

    ≪_I [Q/(log Q)^2] Σ_{k≥1} φ(k)/(k G_k).                       (3)

A divergent right side gives no saving. Indeed p≈Q and the displayed window give d≍_I kQ and |3d−(p−1)k|≪_I k for all large Q. At fixed p,k, d consequently occupies O_I(1) complete residue intervals of length k, hence there are O_I(φ(k)) possible d coprime to k (including k=1). Each (k,d) determines c and the reduced ratio if it exists. Different squarefree labels cannot share that ratio: cancel common factors in the two products and consider the largest prime in the remaining supports, which occurs in one denominator and in no remaining numerator or opposite denominator. Thus at most one m realizes each pair. Each such m costs 1/φ(m)≪1/(g kQ); p costs O(1/Q). There are O(Q/log Q) primes in the band and HV(H)≪Q²/log Q by the elementary prime upper bound and Mertens. Multiplication yields (3). For example either fixed integer-inverse sector is o(1) on g≥G(Q) whenever G(Q)(log Q)^2/Q→∞. The low-cancellation sector remains, and the estimate supplies no signed cancellation from it.