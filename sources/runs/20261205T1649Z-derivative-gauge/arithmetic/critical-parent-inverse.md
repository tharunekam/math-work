# Reverse enumeration of the critical parents at three quarters

Fix Q≥64, H=Q², a prime Q≤p≤5Q/4, a squarefree m with all prime factors below Q, and R_m=φ(m)/m. Put t=H[R_m(1−1/p)−3/4]; use the eight left-closed bins [j,j+1) for −4≤j≤3. Write g=gcd(m,φ(m)), c=φ(m)/g, d=m/g and k=4c−3d. The following algorithm finds every pair with k in any prescribed finite set. It bounds neither the number of prime factors of m nor its cancellation g. Filtering on the largest recovered prime afterward gives every smooth cutoff B<Q simultaneously.

## The reverse calculation

For |t|≤4 the exact identity R_m−3/4=(3/4+pt/H)/(p−1) gives 0<R_m−3/4≤1/Q. Thus 2 and 3 do not divide m, k is positive odd and c,d are coprime. Set Δ=pk−4c. Then

    c=(pk−Δ)/4,    d=((p−1)k−Δ)/3,    t=HΔ/(4dp).

The inequalities |Δ|≤4(4dp)/H and 3d=(p−1)k−Δ imply
|Δ|≤16p(p−1)k/(3Q²−16p)<10k when Q≥64. For r=ω(m), sharp rational separation gives 4^(2^r)≥1+3Q/4 because none of the squarefree prefix ratios attains 3/4. That bound is proved in W28's sharp-rational-gap.md. Every factor of m is odd and g is odd, so 2^r divides c. Let r₀ be the smallest nonnegative integer with 4^(2^r₀)≥1+3Q/4. It suffices to test Δ≡pk modulo 4·2^r₀. These are only necessary filters; the algorithm then checks exact positivity, integrality, coprimality, and the signed bin by integer arithmetic.

For each such pair c,d there is a deterministic inverse. In a squarefree Euler product the largest support prime q is the largest prime divisor of the reduced denominator: q divides its own denominator once and cannot divide any of the numerators from primes at most q. Reversing this factor replaces c,d by c/h,(d/q)(q−1)/h, with h=gcd(c,q−1). These are coprime because gcd(c,d)=1. The new denominator is strictly smaller. Continue, requiring strictly decreasing primes in (3,Q) and ratios at most one, until reaching 1/1 or a contradiction. Every actual parent survives all steps; conversely, reversing the successful steps reconstructs the exact ratio. In particular the successful squarefree label is unique. For bounded k the integers factored have size O(Qk); the final products for φ(m) and m use unbounded integers. This costs polynomial time in Q and the largest tested k. It can count a specified small-defect family even when the number of unrestricted smooth parent subsets is enormous.

## Exact panels

The program tests odd k≤31 through Q=2,097,152, odd k≤15 at Q=4,000,000, odd k≤9 at Q=8,388,608, and k=1,3 at Q=16,777,216, 33,554,432 and 80,000,000. Across 21 panels the inclusive prime bands contain 2,083,868 primes counted with their panel multiplicities. The congruence and exact signed-bin gates pass 1,426,227 reduced candidates to inversion. They yield 108 pairs with largest parent prime below Q. Each is saved with its descending support, signed bin, m, φ(m), g, k, Δ, and odds denominator φ(m)(p−1).

For each panel the receipt gives exact odds in each bin at the integer parts of H^(1/4), H^(17/64), H^(9/32), and Q−1. Multiply the recorded rational bin odds by H V(H), V(H)=∏_{l≤H, prime}(1−1/l), to obtain the exact normalized probability for this isolated, small-k family.

* At Q=16,777,216 all eight bins are empty for k=1,3 even with all parent primes below Q.
* At Q=80,000,000, H=6,400,000,000,000,000 and ⌊H^(1/4)⌋=8,944. The entire k=1,3 family at this cutoff contains precisely two pairs. Both have m=27,874,645=5·17·353·929 and k=1. The prime 83,623,931 gives bin −4 and odds 1/1748240542597120. The prime 83,623,937 gives bin 0 and odds 1/1748240668033024. The normalized mass in the unit right bin is between 0.0564 and 0.0566 by Rosser and Schoenfeld, “Approximate formulas for some functions of prime numbers,” Theorem 7, formulas (3.25)–(3.26). The unit left mass is zero.
* With the Q−1 cutoff at this largest panel there are six pairs altogether. Precisely three contribute to the unit right bin, for p=83,623,937, 92,160,001 and 99,532,801. These data bound no untested reduced defect or future scale.

## Independent unit-right calculation

The exact integer inverse T=4c/k=1+3d/k occurs precisely at k=1 or 3. At these k the only possible unit-right successor prime is p=T+1, and unit-left mass vanishes by the divisor argument in the prior paper fef42ad7487588a411318f4badca5cee5f2a464d. Write n=3m and K=4φ(m)−3m=gk. With u=p−2 this gives n=Ku and 2φ(n)=n+K. Hence K and u are odd squarefree coprime, and

    φ(K)/K = (u+1)/(2φ(u)),       gcd(u,φ(u))=1.

Indeed φ(n)=K(u+1)/2 and gcd(K,u)=1. Conversely any such squarefree odd K,u with exactly one factor 3 in Ku, all factors below Q, u+2 prime, and the displayed Euler ratio gives a parent m=Ku/3 with raw defect K and p=T+1. If 3|u its reduced defect is 1, and if 3|K the reduced defect is 3, since p≡1 modulo 8 and gcd(u,(u+1)/4)=1. For a true parent p≡1 modulo 8 also follows from pk−k=4c with c even. The independent verifier enforces p≡1 modulo 8 from the outset.

This yields a second algorithm at the two large test scales. It enumerates shifted primes with an unsegmented odd sieve, factors u, checks its squarefreeness and coprimality against its totient, and recovers the unique candidate label K from the displayed ratio. It used neither Δ enumeration nor the sharp rank filter. Of 62,551 examined primes at Q=16,777,216 it found no unit-right pair. Of 273,171 at Q=80,000,000 it recovered exactly the same three for the Q−1 cutoff. A separate forward check enumerated every subset of primes up to B including 2 and 3 and every prime in the band in eight smaller panels, agreeing exactly on all eight bins. The inverse also recovered all 256 squarefree labels built from primes between 5 and 29.

An implication for the remaining arithmetic is that, for u=p−2 in the unit-right sector, the denominator 2φ(u)/gcd(u+1,2φ(u)) divides the squarefree K. The normalized contribution is therefore bounded by a constant multiple of

    (Q log Q)^(-1) ∑ gcd(u+1,2φ(u)),

where the sum runs over the primes p∈[Q,5Q/4] with u=p−2 squarefree, gcd(u,φ(u))=1, 2φ(u)≥u+1 and reduced denominator odd and squarefree. Each u has at most one K. To check the scale, φ(m)=K(u+1)/4 and K≥2φ(u)/gcd(u+1,2φ(u)), while 2φ(u)≥u+1 is necessary. A bound o(Q log Q) on that restricted gcd sum would eliminate the entire integer-inverse unit-right contribution at all parent ranks and cancellations. No estimate of this strength or consequence for the ordinary derivative is proved here.

## Reproduction

Use Node.js without external packages. The scripts print their complete JSON receipts.

    node critical-parent-inverse.js
    node check-critical-parent-inverse.js
    node check-critical-unit-right.js

Git blobs in tharunekam/math-work:

* critical-parent-inverse.js  03f636a5b4cbc807ceda8412d24f89246437f91e
* critical-parent-inverse.json  9972c924558eb4090edda1647c5f1d3d142b3b8d
* check-critical-parent-inverse.js  4f8c8d5981ab487dfd1679805b8b9658d5a211e4
* check-critical-parent-inverse.json  a919444d410022393055446ce7802a06e0db3a86
* check-critical-unit-right.js  6c6b53824701ae61c768c2c1426adc2a5f0a3cfa
* check-critical-unit-right.json  a92542f024894440e06aaf96e433bdf86ca737fd
