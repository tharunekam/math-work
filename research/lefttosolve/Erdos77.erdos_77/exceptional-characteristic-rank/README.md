# Ruling out critical rank equality over all fields

The [fixed odd characteristic argument](fixed-odd-characteristic.md) proves a stronger growth bound Ω_p(k log k) for each fixed odd characteristic, including three. With the large-prime and binary arguments below, every sufficiently large critical graph over every field has arbitrary-diagonal fitting rank at least k−1.

Assume a k-critical diagonal Ramsey graph has a zero–one off-diagonal fit of rank k−2, with k≥3. The diagonal-extension and equality-trace arguments in the companion paper imply that the field has positive characteristic p dividing k−2. Every vertex has a binary subset trace in m=k−1 coordinates, with size divisible by p. Every two distinct vertices have intersection size 0 modulo p on nonedges and −1 on edges. A given trace has multiplicity at most k−1: two copies have inner product zero and are nonadjacent. Write h=(k−2)/p, so m=ph+1.

We show that there is an absolute k₀ such that no field of characteristic p≥5 gives an equality example for k≥k₀. Consequently the critical fitting rank is at least k−1 over all such fields for sufficiently large k. The uniformity includes characteristics varying with k. This is a mathematical consequence of the stated trace representation and elementary polynomial interpolation, with one prime-number-theorem input for the two fixed characteristics 5 and 7.

The [binary balance argument](binary-balance.md) also shows that every binary critical fit of rank O(k) must contain an exponentially large induced subgraph with near-half edge density on every pair of large disjoint subsets. This same subgraph contains every graph on floor(k/64) vertices as an induced subgraph. The fixed-odd-prime note gives the quantitative order bound log₂ N=O_p(k log log k / log k) for rank O(k).

## A real polynomial bound for p≥11

For distinct traces X,Y, their positive Hamming distance is 0 or 2 modulo p. Split the trace family by the parity of its Hamming weight. Within either class the distance is even, and therefore 0 or 2 modulo 2p. Up to m=ph+1 there are exactly h such positive integers. For h=2t, there are t positive multiples of 2p and t distances in 2+2pℕ. For h=2t+1, these counts are t and t+1.

For each trace X in a given class, multiply the h linear factors d(X,y)−d for the allowed positive distances d, over the reals. As a function of a Boolean vector y, Hamming distance d(X,y) is affine linear in its coordinates. This polynomial vanishes on every other trace and is nonzero at X. Multilinearization on the cube preserves function values and gives degree at most h. These evaluations are linearly independent, so each class has at most Σ_{j=0}^h C(m,j) members. The vertex count is at most 2(k−1) times this sum.

For p≥11, h/m≤1/11, so its exponential base-two rate is at most H₂(1/11)=0.43949698…<1/2. Here H₂(x)=−x log₂x−(1−x)log₂(1−x). The strict inequality follows from 11^22<2^11·10^20. This bound is uniform for all p≥11.

## A localized modular polynomial bound for p=5,7

Write L=floor(9m/25). Average over all centers of a radius-L Hamming ball in the cube. Some ball contains at least the fraction Vol(m,L)/2^m of the family, with Vol(m,s)=Σ_{j=0}^s C(m,j). Split its traces into at most m+1 Hamming weight layers. Within a fixed layer of weight w, the positive half-distance d=w−|X∩Y| lies between 1 and L, and is 0 or 1 modulo p.

Choose a prime q≡−1 mod p with q>L/(p−1) and q=(1+o(1))L/(p−1). Such primes follow from the prime number theorem in arithmetic progressions for either fixed modulus: for every fixed η>0 the count of primes in (x,(1+η)x] in the residue class tends to infinity. A positive multiple jq≤L has 1≤j≤p−2 and residue −j mod p, outside {0,1}. Thus q divides none of the positive half-distances in this layer.

The polynomials 1−(w−Σ_{i∈X}y_i)^(q−1) over the field of q elements have value one at their respective trace X and zero on the other traces in the layer, by Fermat's little theorem. Multilinearizing gives at most Vol(m,q−1) linearly independent functions. Restoring all weights and centers yields

    total number of vertices ≤ (k−1)(m+1)·2^m Vol(m,q−1)/Vol(m,L).

Since L/m→9/25 and (q−1)/m→9/[25(p−1)]≤9/100, the exponential rate is at most

    1−H₂(9/25)+H₂(9/100) = 0.4937866278086… < 1/2.

After raising to the hundredth power the strict comparison is exactly 2^250·9^27·16^64<91^91. The only AP moduli in this step are 5 and 7, so the two thresholds can be combined with the uniform p≥11 bound.

Finally the classical Erdős first-moment bound gives R(k,k)−1≥2^(k/2−O(1)) for large k. This contradicts each strict upper exponential rate. Characteristic zero and primes not dividing k−2 were already covered by the finite principal-block theorem. Characteristic two has its separate symplectic coloring bound. The following polynomial argument alone leaves characteristic three open. The separate approximate-duality argument settles it.

The real and finite-field interpolation steps are applications of the polynomial method for few-distance and restricted-intersection families. The local averaging step is the Hamming-ball method. The paper relies on the classical prime number theorem in arithmetic progressions; the executable checks the integer inequalities and finite shape assertions independently and does not establish that asymptotic theorem in Lean.

References for the imported inputs include the classical Erdős counting argument (https://doi.org/10.1090/S0002-9904-1947-08785-1), the polynomial method in restricted intersection problems (P. Frankl and R. M. Wilson, *Intersection theorems with geometric consequences*, Combinatorica 1 (1981), 357–368), and the prime number theorem in arithmetic progressions for fixed modulus.

## Conditional implication in characteristic three

The same ball argument applies at p=3 with an arbitrary fixed radius ratio 0<t<1/2. Primes q≡−1 mod 3 just above L/2 give rate 1−H₂(t)+H₂(t/2). Its derivative vanishes when ((1−t)/t)²=(2−t)/t, giving the minimum t=1−1/sqrt(2). Substitution gives exponential base 4(sqrt(2)−1)=1.656854249… . Thus if there exist infinitely many k for which a critical graph has a characteristic-three fit of rank k−2, the actual diagonal Ramsey sequence satisfies liminf R(k,k)^(1/k)≤4(sqrt(2)−1). In particular, a liminf strictly above this value would exclude the exceptional equality at every sufficiently large k, in all characteristics. This is a conditional statement about the true Ramsey sequence.

## Finite characteristic-two equality cutoff

For even k, an equality fit of rank k−2 over a field of characteristic two has zero diagonal and entries in its prime binary subfield. Rank over the extension field equals rank over the prime field (the same nonzero minor criterion). Godsil and Royle's symplectic graph coloring theorem (https://doi.org/10.1006/jctb.2000.2003) bounds its chromatic number by 2^((k−2)/2)+1, so its vertices number at most (k−1)(2^((k−2)/2)+1). Let n be one more than that ceiling. The lopsided local lemma from the separate binary order paper gives R(k,k)>n as soon as e[K C(n−2,k−2)+1]≤2^K, K=C(k,2). The accompanying exact integer checker verifies this comparison for every even 194≤k≤514 and verifies that the same sufficient test fails at 192.

For k≥514, put h=k−2. Then C(n−2,h)≤[e(n−2)/h]^h≤e^(h+2)·2^(h²/2), since (1+1/h)^h≤e and (1+2^(−h/2))^h≤e. The sufficient-test left side divided by 2^K is thus at most e³K[e/(2sqrt(2))]^h<21K(97/100)^h. The integer checker verifies this is below one at k=514. The ratio for k+1 to k is (97/100)(k+1)/(k−1)<1 thereafter. Thus rank is at least k−1 at every even k≥194 as well as at every odd k≥3. The same threshold statements hold in all fields of characteristic two.

The generic reconstruction theorem in RamseySaturatedTrace.lean reuses the exact matrix module from [the finite all-field theorem](https://github.com/tharunekam/math-work/pull/493). `RamseyCriticalTrace.lean` specializes reconstruction to every extension-maximal two-color avoider of rank at most k−2. Its second theorem uses the actual critical order R(k,k)−1. It concludes jointly that every diagonal entry is zero, a single red (k−1)-clique supplies all incidence vectors, their coordinate sums vanish, and the negative products of these vectors recover every matrix entry. The focused gate covers seven modules and 25 named audits. The four scalar cograph declarations and five actual graph-tree declarations convert hereditary monochromatic splits into a genuine k-vertex clique in the graph or its complement. The external approximate-duality input is a published theorem. The numerical cutoff and asymptotic polynomial estimates are separate results. The archived verifier output includes 256 exact even cases, 1,500 admissible distance counts, 138 progression residues and 17 explicit saturated matrix examples with a repeated vertex profile.
