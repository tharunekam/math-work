# Pinned circle Vandermonde for exclusive split strips

Research only; exact balanced root remains open. All norms here are Eisenstein N(x,y)=x²-xy+y². Let W=A∪B be an eligible physical mask in a disk of radius R≥1. At each selected distinct split prime p, the eligible split residues are (S×Tᶜ)∪(Sᶜ×T), with |S|=|T|=q_p≤q0 and q_p≥1. Fix an actual pin a and an attained positive label L. Let b_1,…,b_k be distinct opposite targets of norm N(b_i-a)=L.

## Exact product certificate

For t≥1 and r≥1 put f(t,r)=r*s*(s-1)/2+e*s where t=rs+e, 0≤e<r. This is the minimum number of unordered within-bucket pairs in any t objects distributed among r buckets (by transfer between sizes differing by ≥2).

For p∤L, let r_p be the exact number of eligible local hyperbola residues (u,v) satisfying (u-u_a)(v-v_a)=L mod p. For a nonzero label there is at most one v for each u and vice versa; every eligible pair has u∈S or v∈T. Hence 1≤r_p≤2q_p for an attained label. At least f(k,r_p) unordered target pairs have both split coordinates equal; their coordinate differences are divisible by rational p (the two split-coordinate maps together are invertible), so their norms are divisible by p².

For p|L, all targets lie on the union of the two split coordinate lines through a. Assign each target to one line on which it lies, breaking ties arbitrarily. Pairs within the same line share one split coordinate, hence their difference norm is divisible by p. There are at least f(k,2) such pairs. If q_p=1, eligibility of the pin and each target forces all these targets to share the pin's restricted coordinate: e.g. u_a=s, v_a≠t; either u=u_a or v=v_a, and in the latter case eligibility forces u=s. Thus every pair contributes p. The other orientation is symmetric.

Define
  D_k(L)= ∏_{p∤L} p^{2 f(k,r_p)} ∏_{p|L,q_p>1} p^{f(k,2)} ∏_{p|L,q_p=1} p^{k(k-1)/2}.
The exact positive integer product V=∏_{i<j}N(b_i-b_j) is divisible by D_k(L). No independence of the CRT classes is assumed. In particular this is a necessary fiber-size bound, NOT a count of attained distance labels.

## Circle upper bound

Embed the points in C, using x+yω with ω=e^{2πi/3}, so z_i=b_i-a has |z_i|²=L. The k-by-k complex Vandermonde matrix with columns z_i^j, j=0,…,k-1, has determinant ∏_{i<j}(z_j-z_i). Divide column j by L^{j/2}; every row of the resulting matrix has k entries of modulus one, hence Euclidean norm √k. Hadamard's determinant inequality gives
  V ≤ k^k L^{k(k-1)/2}.
The physical diameter and same-circle diameter independently give V≤min(4R²,4L)^{k(k-1)/2}. If D_t(L) exceeds either bound at t, no t-subset of the fiber exists, hence the fiber has at most t-1 points. This is valid even when the actual attained fiber is much smaller than the cap. The circle estimate is stronger than the same-circle diameter for t≥3, but not necessarily stronger than all earlier CRT or geometric packing bounds.

## Uniform pointwise consequence (improves the prior pair-energy threshold)

Take q0≥2, S0=Σ_p log p, ℓ=log(2R)>0. For the nonzero-label primes, 2 f(k,r_p)≥k²/r_p-k≥k²/(2q0)-k (Cauchy on bucket sizes). For zero-label primes, f(k,2)≥k²/4-k/2≥k²/(2q0)-k. The singleton improvement is not needed for this step. Consequently
  (k²/(2q0)-k) S0 ≤ log V ≤ k(k-1)ℓ.
Since k≥1, k(S0/(2q0)-ℓ)≤S0-ℓ. If S0≥4q0 ℓ, the denominator is at least S0/(4q0), so k≤4q0.

This is **pointwise for every actual pin and attained label**, not an average over pairs. Partitioning all opposite targets into attained fibers at one pin on each side gives
  K ≥ max(m,n)/(4q0).
For m=floor(n/H), q0≤C√log n, H fixed and n sufficiently large, K≥n/(4C√log n); the lower-bound constant is independent of H, and indeed this is stronger than the epsilon/H-scale obstruction. In contrast to generation 175's pair-energy bound, there is no lost mass 2ℓ from same tags and no factor m/n. No assumption p>2R, but the log-mass threshold S0≥4q0ℓ is restrictive and may fail for wide masks. This does not settle the unrestricted root. No historical novelty claim.

A further exact certificate at label L follows directly from the circle upper: k(S0/(2q0)-(log L)/2)≤S0-(log L)/2+log k, which can be stronger for small attained labels; no asymptotic conclusion is claimed from it alone.

## Strict finite witness and interpretation

Take the six actual points from the selected 64+64 configuration:
A={(-17,-7),(13,18),(-10,22)}, B={(1,45),(-11,25),(-48,-3)}.
Complete squared palette {13,397,793,868,1101,1119,1197,2092,2881}, radius² 2169, P=3269539, all five selected primes active and primitive gcd one. At pin (-17,-7) the actual label L=2092 is attained by (1,45). Local counts for p=7,13,19,31,61 are 1,1,9,13,27. The two first nonzero residues alone force D_3≥(7*13)^6=567869252041. The circle bound is 247200192576, while the diameter bound is 585956012032. Thus the circle certificate excludes three target points at this label, whereas the comparison with the same divisor lower bound and the crude diameter does not. This is strict after the three-target color cap, but not claimed to improve every earlier capacity method. The actual fiber here is one, not two. Independent Python confirms all nine mixed edges, residue eligibility, local counts and comparisons. The full strip sets are in the replay source.
