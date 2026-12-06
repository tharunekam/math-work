# Independent native replay and a smaller explicit large-target threshold

Pinned input: W842 commit 71cd48caf3a5b7772d54ef266a0e1f773d147f58, including paired/large-target-sieve/README.md and paired/affine-grid/direction-cycle/quantitative-1500.md. This is a disjoint support result for the W842 owner. No registered declaration, publication manifest, or ownership record is modified. Prior construction credit: Stacey–Weidl (1999), Ranđelović (arXiv:2512.04233, Sections 2–3), and the W842/W253 exact arithmetic work at the pinned input.

## Result

Conditional on the two previously reviewed mathematical constructions at the pinned input, every integer c>m≥889,970,910,000 admits an exact c-coloring of the infinite complete graph with no infinite induced complete subgraph using exactly m colors. This sharpens the previous explicit sufficient cutoff 2,162,148,229,120; it is not asserted to be optimal. This packet is mathematical research with exact finite arithmetic checks, not a Lean verdict.

### Far band c≥1300m

Reuse the complete balanced-four-role argument, including its parity and tail extension, from quantitative-1500.md. Its actual needed lower bound on the prescribed total is T(36(k+1)-1)+2, where T(k)=k(k-1)/2 and k is the least k with T(k)≥m. The previously credited exceptional triangular-plus-one/two families already have all-total proofs. In every remaining case m≥T(k-1)+3.

For k≥1623,
```
1300*(T(k-1)+3) - 648*(k+1)^2 - 2
= 2*k^2 - 3246*k + 4550 > 0.
```
The value at 1623 is 4550 and its first difference is positive and increasing there. Thus c≥1300m suffices for all k≥1623, using exactly the old construction. Our new cutoff implies k≥1623. This is a restricted far-band improvement, not a replacement of the uniform 1500m statement for small m.

### Near band m<c≤1300m, with 889,970,910,000≤m<2,162,148,229,120

Larger m already follow from the pinned large-target theorem. Put g=c-m. Select a prime a from 1301,1303,1307,1319,1321 not dividing g. Their product is 3,860,512,055,680,079, strictly above 1300*2,162,148,229,120 = 2,810,792,697,856,000, which strictly bounds g. Let W=30,000.

For the first eight primes, the wheel modulus Q=9,699,690 and phi(Q)=1,658,880. The two independently implemented exhaustive scans in this directory prove the following exact interval bounds:
- Every interval of W consecutive integers contains at least 5119 integers coprime to Q.
- For all 207 primes 19<p<1321, the sum of maximum wheel occupancies in intervals of length ceil(W/p) is 5086.

Translate the wheel to indices b satisfying gcd(ab-g,Q)=1; a is invertible modulo Q. Each additional prime 19<p<a excludes one residue class b=b0 mod p. Its occurrences in the interval are consecutive indices j in b=b0+pj, at most ceil(W/p) of them. Since ap is invertible modulo Q, the wheel-admissible j again form a translate of the reduced residues. The sum bound therefore excludes at most 5086 of the 5119 admissible b. At least 33 survive every such interval. The prime a itself cannot divide ab-g. Therefore choose b in the last W integers at or below floor((c-2)/a) with gcd(L,a!)=1 for L=ab-g.

We use the original bipartite construction with the following improved occupancy estimate. Since m≥17a^2 W (the worst case 17*1321^2*30000 is exactly the new cutoff), all these b are positive. Write r=c-1-ab, so 1≤r≤aW and L=m-1-r>0. Put ell=ceil(L/a). We have 1≤ell≤b because L=ab-g<ab. Also m≥17ar and r+1≤2r, so ell≥(169/10)r, since a≥1301. The bound (r+1)/m≤2/(17a)<1/1301 implies b/ell≤c/L<1301. Further, b<1300m/a≤(a-1)m/a<L.

Color all A-B edges privately, where |A|=a, |B|=b, use one baseline color within A and on every edge meeting the infinite tail, and use r fresh colors on edges within B. For r=1 all ell-subsets see the one fresh color. Otherwise, independent uniform colors yield, by a union bound, a probability of a missing color on some ell-subset at most
```
binom(b,ell)*r*(1-1/r)^T(ell)
≤ r*(1301*e^(-149/20))^ell < 1.
```
Indeed log(1-1/r)≤-1/r-1/(2r^2) and
```
((ell-1)/(2r))*(1+1/(2r))
≥ 169/20 + (149/20)/(2r) - 1/(4r^2) > 169/20.
```
Together with binom(b,ell)≤(e*b/ell)^ell this proves the first inequality. For the strict inequality, r≤2^r≤(21/20)^ell since ell≥16r and (21/20)^16>2. Also e>27/10, and the integer test
```
27^149 * 20^20 > (1301*21)^20 * 10^149
```
proves e^(149/20)>1301*21/20. Fix a coloring in which every ell-subset of B sees all r colors; the full graph uses ab+r+1=c colors.

An infinite induced complete subgraph with x selected A anchors, y selected B anchors, and z fresh B colors has palette 1+xy+z. Equality to m would give xy=L+r-z≥L>0. Thus y≥ell (as x≤a), z=r, and xy=L. If x=1, then y=L>b. If 2≤x≤a, any prime divisor of x divides a! and L, contradiction. This proves the near band and completes the stated improvement, subject to the pinned prior mathematical proof for m≥the old cutoff.

## Native verification (2026-12-06 UTC)

Node v22.16.0 replayed the actual pinned CLIs, with no changes to their bytes. Source Git blobs and SHA256:
- quantitative-1500.mjs: 13c5e54bce51661ad93f17843a14daef7e61dfdd / 0401ae8bdb8397873df9a9046bb27e571ed4cd356adde7429246f3e4e59c91f0
- large-target-sieve.mjs: b6f2ed91594c6407d1636f3109348bdfe86c9d27 / 5cce3dd67945abc8b7b781db4deace386a84a0779dfb01b15e93830a925e364a

Both output files matched the pinned expected Git blobs exactly (6ec98d1915d5afce39e769a0cd36504a663b08f3, e387ab3ebd83d34503c5cb680e98eb7efded4c97). The recorded native CLI times and raw stdout are included here. These native arithmetic replays do not certify the infinite quantifiers in Lean.

The new two wheel checkers use different approaches. wheel-opt.cpp enumerates every cyclic start with a doubled prefix count. wheel-endpoints.cpp enumerates only actual reduced residues, generated by gcd, then uses monotone two-pointer interval endpoints: a maximum is attained at a start on a reduced residue and a minimum at a start immediately after one. This is complete because the count can decrease only when a reduced residue leaves the interval, and the maximum can be shifted to the first reduced residue without reducing the count. Both exactly reproduced the same minima/maxima and summed exclusion bound. The second checker has fixed parameters and asserts the three numerical outputs. verify_constants.py independently checks the prime product, rational probability inequalities, and far-band polynomial.

Reproduction:
```
g++ -O3 -march=native -std=c++17 wheel-opt.cpp -o wheel-opt
./wheel-opt 19 1321 30000
g++ -O3 -std=c++17 wheel-endpoints.cpp -o wheel-endpoints
./wheel-endpoints
python -I verify_constants.py
```
Independent review and Lean translation remain outstanding. Local Lean/lake and network DNS were unavailable. No hosted job was dispatched and no competing filing made.
