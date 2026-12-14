# Sparse two-strip masks with prime anchors and actual label-cover bounds

Research-only, exact target Erdos661.erdos_661. No asymptotic small-palette result or submission.

## 1. Local split coordinates and an exact correlation law

Use E=Z[omega], omega^2+omega+1=0, N(x+y omega)=x^2-xy+y^2. At a rational split prime p=1 mod 3, take the two roots of t^2+t+1 modulo p. The corresponding coordinates (u,v) give E/(p) ≅ F_p × F_p, and N(z) mod p is uv. Choose arbitrary S,T⊂F_p with |S|=|T|=q, 1≤q<p, and use the exclusive strips

 C=(S×T^c) ∪ (S^c×T).

These are disjoint rectangles of equal size q(p-q), not a binary sign cube. A point has a unique orientation (vertical or horizontal) and a restricted-coordinate offset. In particular the two opposite orientations have both coordinates unequal, hence no p-dividing mixed distance. Within one orientation, divisibility is exactly equality of at least one coordinate. Each point of C has exactly p-1 neighbors (including itself) with this relation: p-q and q choices in the two coordinate fibers, subtract the common point once.

For a displacement (d,e), let a=|S∩(S+d)|, c=|T∩(T+e)|. The four rectangle intersections give exactly

 |C∩(C+(d,e))| =
 a(p-2q+c)+c(p-2q+a)+2(q-a)(q-c)
 = 2q²+(p-4q)(a+c)+4ac.

In particular if both shift overlaps vanish, the exact local overlap is 2q²; this is not a count of physical mixed distances.

For t≥1, let M_p(t) have entry t if p divides the norm of the difference, 1 otherwise, on C×C. Its constant row sum is 2q(p-q)+(t-1)(p-1). More precisely let m=q, l=p-q and let J be the all-ones matrix. The zero-norm relation matrix is two copies of I_m⊗J_l + J_m⊗I_l - I. On each copy the eigenvalues are p-1 (constants), l-1 (zero-sum first coordinate, constant second), m-1 (constant first, zero-sum second), and -1 (zero-sum both), with the corresponding tensor-space multiplicities. Thus M_p(t)=J+(t-1)C_p has global constant eigenvalue 2q(p-q)+(t-1)(p-1), orientation-contrast eigenvalue (t-1)(p-1), and other eigenvalues obtained by multiplication by t-1. The formula allows zero-dimensional eigenspaces. Tensoring over primes gives a genuine weighted mixed-edge inequality for arbitrary masks injective in full CRT residues: by Cauchy-Schwarz and operator norm,

 sum_(a,b in A×B) product_(p|N(a-b)) t_p
 <= sqrt(|A||B|) product_p [2q_p(p-q_p)+(t_p-1)(p-1)].

This bound is usually too loose for genuinely sparse physical masks. The next geometric cover improves the accounting.

## 2. Physical, offset-sensitive divisor and label covers

Let P=product p, and let arbitrary disjoint A,B be in an origin disk of radius R, satisfying the above exclusive strips at each p, possibly with different q_p and arbitrary offsets. For a positive integer Q set

 M(Q)=floor((1+2R/sqrt(Q))²).

A coset of any Eisenstein ideal of norm Q contains at most M(Q) disk points: E is Euclidean and principal, so its nonzero difference spacing is sqrt(Q); disjoint disks of radius sqrt(Q)/2 around the points fit in radius R+sqrt(Q)/2. CRT on the pairwise coprime split prime ideals gives one such coset whenever one component is fixed at each p, and both components are fixed at the primes in a set E. Its ideal norm is P D_E, D_E=product_(p in E) p.

Fix any pin a∈A. For S a subset of selected primes, the actual number of b∈B with every p∈S dividing N(a-b) obeys

 B_S = product_(p notin S) (2q_p) ·
       sum_(E⊂S) [product_(p in E)(q_p-1)] M(P D_E).

Here and below B_S denotes an upper bound, not necessarily equality. Indeed at p∉S choose one of 2q_p orientation-offset tags; at p∈S the orientation must match the pin. If the restricted offset is the same there is one choice and no further constraint. If it is different (q_p-1 choices), the unrestricted coordinate must equal that of the pin, so both coordinates of b are fixed. Partition into E of these different-offset primes. Every remaining choice gives at most one coset of the indicated ideal, and the disk packing bound applies. The argument does not require a common orientation, uniform tag occupation, a full CRT period, or independence between masks. It also gives the simpler bound product_(p notin S)(2q_p) product_(p in S) q_p M(P), but the displayed bound can be strictly sharper.

For any t_p≥1, expand the product of (1+(t_p-1)1_(p|N)) and use these covers:

 sum_(b in B) product_(p|N(a-b)) t_p
 <= sum_(S) product_(p in S)(t_p-1) min(|B|,B_S).

This counts actual edges; the right hand side is an upper envelope.

A stronger cap applies to the *exact attained label* L=N(a-b). Set S={p:p|L}. At a prime outside S, either b is vertical (q_p choices of restricted coordinate) or horizontal (q_p choices). Since the product of the two differences is the nonzero element L mod p, each chosen coordinate uniquely determines the other; both coordinates of b are now fixed. Thus, writing D_S=product_(p in S)p,

 m_a(L) <= C_S =
 product_(p notin S) (2q_p) ·
 sum_(E⊂S) [product_(p in E)(q_p-1)] M(P (P/D_S) D_E).

This is at most B_S and can be substantially smaller. The same proof works with colors interchanged. Consequently every actual complete mixed palette D satisfies

 |A||B| <= min(|A|,|B|) sum_(L in D) min(max(|A|,|B|), C_{S(L)}).

One can use the minimum of the cap and the relevant color size separately in either direction. No statement here identifies a congruence-compatible candidate as an attained norm. In particular the cap is not a positive little-o certificate.

## 3. Balanced sparse physical masks with every prime witnessed by an actual edge

The following existence statement is useful for isolating the missing step: one can have simultaneous very small physical radius, arbitrary separated split-prime blocks, every prime active as a *different actual cross-distance label*, and a primitive spectrum, without using a binary sign cube.

Let p_1,...,p_k be distinct split primes with p_i≥3k+10 and let P=product p_i. Put q=k+4 and R²=P/2^(k/2). For each p_i choose an Eisenstein generator g_i with N(g_i)=p_i (standard Euclidean-ring splitting). For k sufficiently large, 0,1,g_1,...,g_k are distinct and lie in the radius-R disk: p_i≤R² because P/p_i≥(3k+10)^(k-1)≥2^(k/2).

At each p, let S0 be the set of first split coordinates of these k+2 anchors and T0 the set of their second coordinates. Choose S uniformly from q-subsets containing S0 and T independently uniformly from q-subsets disjoint from T0. These choices are possible because |S0|,|T0|≤k+2 and p≥3k+10≥q+|T0|. All anchors belong to the vertical rectangle of every strip.

For an arbitrary physical point, write a=Pr(u∈S), c=Pr(v∈T). If u is reserved, a=1; otherwise a=(q-|S0|)/(p-|S0|)≥2/p and a≤q/p≤1/2. If v is reserved, c=0; otherwise c=q/(p-|T0|)≤1/2 by p≥3k+10=2q+(k+2). The exclusive-strip inclusion probability is a(1-c)+(1-a)c. If a=1 this is 1-c≥1/2; otherwise it is a+c(1-2a)≥a≥2/p. Independence across p gives probability at least 2^k/P for every physical point. The disk contains at least R²/4 Eisenstein points for large R, for example from the integer coordinate square |x|,|y|≤floor(R/2). The expected number of simultaneously included points is therefore at least 2^(k/2)/4. One choice of strips contains at least this many actual points, including all anchors.

Take n=floor(2^(k/2)/8), which eventually exceeds k+1. Retain 0 in A and 1,g_1,...,g_k in B and partition enough remaining included points to make disjoint |A|=|B|=n. This is actual balanced existence, not a residue upper envelope. The mixed palette contains 1 and each p_i, hence is primitive (gcd 1), and each selected prime is witnessed as the exact selected-prime divisor support of a different actual edge. Also R/sqrt(P)=2^(-k/4)→0 and R/P→0. Once R<sqrt(P)/2, the tag packing argument gives at most one point per full orientation-offset tag, and the strip mask has at most (2q)^k points. Relative to the disk, its density is at most O((2 sqrt(2) q/min p)^k), which tends to zero under min p/q→∞.

Here is one explicit asymptotic choice meeting the separated-block and growing weighted-mass constraints. Let X→∞, m=floor(sqrt(log log X)), λ=(log log X)/(4m). For j=0,...,m-1 select all split primes in [X exp(2jλ), X exp((2j+1)λ)]. The consecutive block gap ratio is exp(λ)→∞; all primes are ≤ X sqrt(log X). By the fixed-modulus prime number theorem for p=1 mod 3, partial summation gives weighted mass (1/2+o(1))λ in each block (uniform in j because θ(t;3,1)/t→1/2 uniformly for t≥X). Thus even the individual block masses grow and their sum diverges. The number k of selected primes is ≤π(X sqrt(log X))=O(X/sqrt(log X))=o(X); it tends to infinity. Consequently min p≥3k+10 for large X and min p/q→∞. Reference for the classical prime number theorem in progressions: https://kskedlaya.org/ant/chapter-5.html, Theorem 5.10 and its equivalent weighted prime-counting formulation.

The physical existence argument proves no upper bound on the complete attained palette beyond the trivial and lattice bounds. The anchored test below shows that enforcing individual prime activity and radius compression is nowhere near sufficient. In particular n here is a subsequence and there is no epsilon/H saving or all-large-n certificate.

## 4. Executed tests

experiment.js generates 64 balanced configurations in eight prime/strip-size scopes, two shifts and four coloring orders; all spectra primitive. It enumerates every mixed edge, every selected-prime support, and a second squared-norm representation. independent-replay.js reconstructs the local strip correlation tables by all ordered pairs, replays both pin directions using BigInt, and verifies the physical subset covers with exact integer comparisons for the floor. label-replay.js tests every attained pinned label against the refined exact-label cap, not merely the supports of possible labels. anchored-experiment.js chooses reserved strip offsets and produces 12 additional actual configurations with all selected primes and 1 in their full palette; it checks every mixed edge via two squared-norm formulas.

The controls are compact Eisenstein lattice configurations of the same n, not radius or residue matched. Every strip configuration performed much worse than these controls. The failure is meaningful: local zero-norm overlap and simultaneous primitive prime anchors do not guarantee global palette compression. The next route would need a coupling of the offsets and the two masks that creates many scalar collisions, not just many prime divisibility patterns.
