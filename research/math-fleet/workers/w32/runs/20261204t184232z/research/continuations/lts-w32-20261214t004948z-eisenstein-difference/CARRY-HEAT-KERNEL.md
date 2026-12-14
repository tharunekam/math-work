# Small-height geometric phases: carry heat kernel and exact additive energy

RESEARCH ONLY. This closes the Q=7,13 exceptions to the difference-word injectivity hypothesis in GEOMETRIC-PHASES.md. It uses a separate argument at the critical Q=7 radix, where physical difference words can collide many times.

## 1. Exact carry chain

Use the same hexagonal alphabet H, geometric weights, and ambient point set W of size U=7^b. For Q=7 or 13 and gcd(g,bar(g))=1, the point-word map is injective because |g|>2; the difference-word map need NOT be injective. The deletion-invariant mixed palette formula still holds for the full parity masks.

For four independent uniform H words, write e_j=a_j-b_j-c_j+d_j. Let p(e) denote its single-slot probability (integer representation count divided by 7^4). The exact equality of ambient difference vectors is equivalent to existence of integral Eisenstein carries c_-1=c_(b-1)=0 such that
    e_j=bar(g)c_(j-1)-g c_j.
For a given input and initial zero the carries are unique. To prove equivalence, telescoping the weighted sum gives -g^b c_(b-1). Conversely reduce a zero weighted sum modulo g, divide out the initial power and proceed inductively, using coprimality with bar(g). Equivalently the polynomial of e_j is divisible in O[t] by bar(g)t-g by the primitive linear factor and Gauss lemma.

At Q=7 the seven H digits are a complete residue system modulo g and modulo bar(g): distinct by their difference norms <=4, cardinality equals the norm. Thus p(e) has uniform residue distribution mod either ideal. The infinite carry matrix
    P(x,y)=7 p(bar(g)x-g y)
is doubly stochastic. Row sums use uniformity mod g, column sums uniformity mod bar(g). The additive energy is EXACTLY
    E(W)=U^4 * 7^(-b) P^b(0,0)=U^3 P^b(0,0).
Here the stochastic chain is not assumed reversible or a translation-invariant random walk.

## 2. Uniform nearest-neighbor minorization

Identify O with Z^2 in the 1,omega basis. The hexagonal integer norm h(a+b omega)=max(|a|,|b|,|a-b|) has H as unit ball; every vector of h<=k is a sum of k members of H (take same-sign coordinates together, then axis steps). For Q=7, g is a unit associate of 3+omega or its conjugate, so h(g)=h(bar(g))=3. The support of p is 4H, and p(e)>=7^(-4) for every e in 4H.

For any unit neighbor u,v, choose e in H congruent to -g u modulo bar(g), then x=(e+g u)/bar(g) is integral. The two arguments bar(g)x-g u=e and bar(g)x-g v=e+g(u-v) both lie in 4H. Therefore (P*P)(u,v)>=7^(-6). Likewise choose e in H congruent to bar(g)u mod g and y=(bar(g)u-e)/g. Both bar(g)u-g y and bar(g)v-g y are in 4H, giving (PP*)(u,v)>=7^(-6). Both symmetrized kernels are symmetric stochastic, and the bound holds for the two coordinate directions as well as all six unit directions.

## 3. Nash contraction and return probability

For a finitely supported probability f on Z^2, put x=||f||_2^2 and D(f)=sum over both positive coordinate directions of squared neighboring differences. The elementary two-dimensional Nash inequality D(f)>=c x^2 follows by Fourier splitting: |hat f|<=1; the Fourier symbol of D is >=c|xi|^2 on the torus. For 0<R<=1 split the Plancherel integral into radius R and its complement, obtaining x<=C(R^2+D/R^2), then choose R=D^(1/4) for D<=1; if D>1 use x<=1. All distributions after finitely many carry steps have finite support.

Since P is doubly stochastic, it and P* preserve nonnegative probability functions. The exact identity
    ||f||_2^2-||P f||_2^2 = (1/2)sum_{u,v} (P*P)(u,v)(f(u)-f(v))^2
and its adjoint counterpart give x_next<=x-c' x^2. Decrease c' if needed; iteration gives x_k<=C/(k+1) for each of P and P*. Cauchy-Schwarz after splitting b into floor(b/2) and ceil(b/2) gives P^b(0,0)<=C/b for b>=2. Hence
    E(W)<=C U^3/b.
This is an upper bound on ACTUAL physical vector additive energy, not formal digit energy. The finite energy ratio b E(W)/U^3 is approximately 0.57 at b=6, consistent with the theorem but not used to prove it.

## 4. Actual norm palette at arbitrary masks

Take arbitrary disjoint nonempty masks A,B in W, with densities delta_A,delta_B, product delta=delta_A delta_B, and let a,c be sizes. P0=7^(b-1)=U/7 is the common squared step. Independent uniform ambient difference digits have mean zero, and real/imaginary components of each weighted digit are bounded in [-2 sqrt(P0),2 sqrt(P0)]. Hoeffding gives
    Pr[N(sum w_j d_j)>X]<=4 exp(-X/(16 b P0)).
Set X=16 b P0 log(8/delta), so at least ac/2 actual mixed pairs have norm <=X. If Z denotes their ACTUAL distinct nonzero difference vectors, Cauchy using ambient energy yields |Z|>=c delta^2 b U.

For any X>=2, the number of ordered nonzero Eisenstein vectors (z,z') of equal squared norm <=X is <=C X log(2X). To prove this without a divisor-average assumption, remove an Eisenstein gcd d, leaving coprime a0,b0 with equal norm. By unique factorization b0 is a unit times conjugate(a0): inert and ramified factors cannot occur in coprime equal-norm vectors, and every split orientation in a0 must have conjugate factor to identical exponent in b0. For each nonzero a0 with N(a0)<=X there are at most 6 choices of b0 and O(X/N(a0)) possible d. The elementary disk lattice bound gives sum_{0<N(a0)<=X} 1/N(a0)=O(log(2X)). Overcounting gcd associates is harmless. This proves the stated second moment.

Partition Z by its actual norms, and use Cauchy again:
    K >= |Z|^2/(C X log(2X))
      >= c delta^4 U/log(8/delta).
The last inequality uses P0=U/7 and log(2X)<=C b, uniform since delta>=U^(-2). For balanced masks n=eta U this is K/n>=c eta^7/log(8/eta^2). It excludes fixed positive ambient density and, more generally, eta>=b^(-alpha) with any fixed alpha<1/14: then (K/n)sqrt(log n) diverges. It does not exclude arbitrary faster thinning or accuracy-dependent H in constructions whose ambient densities vanish outside this range.

## 5. The Q=13 case

For g=4+omega, H residues mod g in F13 are {0,+-1,+-3,+-4}. Convolution of four signed copies has residue counts (in order 0..12):
    199,187,180,187,187,180,180,180,180,187,187,180,187.
Thus the maximum probability of the next integral carry is rho=199/2401<1/7 regardless of the current carry. Conjugation and unit associates preserve the statement. The zero final carry probability is <=rho^b, so E(W)<=U^4 rho^b.

For all actual mixed edges, Cauchy gives at least delta^2 rho^(-b) actual vectors. The full squared-distance height is <=4 b^2 13^(b-1). The elementary divisor bound in GEOMETRIC-PHASES gives max norm multiplicity exp(o(b)) at this height. Therefore K>=delta^2 (2401/199)^b exp(-o(b)). For balanced masks eta>=exp(-alpha b), K/n grows exponentially if alpha<log(343/199)/3. In conjunction with GEOMETRIC-PHASES this covers every admissible odd split norm Q>=7 at fixed positive ambient density, including the small-height digit-overlap cases.

## 6. Independent finite replay and limitations

Python directly convolves physical difference-vector multiplicities, then sums their squares. JavaScript independently counts equal-difference quadruples by the integral carry recurrence with BigInt weights, and enumerates actual vector sets in doubled Cartesian coordinates. The complete result files match by Git blob hash 75625dd5044ece3a351e7ed2c5e21051df39128d. Eleven rows (ten distinct configurations, since b=1 is identical), including direct complete mixed pairs through b=4 and the full Q=7,b=6 palette from the attained-vector recurrence. All spectra primitive. At n=58824 the Q=7 palette has 145361 actual labels, so the radix overlaps still do not approach the target. At Q=7,b=2 the 24+24 set has 20 distances, beating the earlier compact 21-distance control at that cardinality, but no asymptotic improvement. Exact carry energy and scalar palette checks support the proof; the heat-kernel bound itself is ordinary mathematics, reviewed by the same worker, not externally or kernel-formalized.

The Q=7,13 exceptional norms do not themselves supply unbounded split-prime weighted mass; the arbitrary growing-Q construction is in GEOMETRIC-PHASES. The new obstruction is restricted to one common geometric phase and seven-digit alphabet. No general lower bound for Erdős 661 follows, and no exact root proof or publication candidate exists.
