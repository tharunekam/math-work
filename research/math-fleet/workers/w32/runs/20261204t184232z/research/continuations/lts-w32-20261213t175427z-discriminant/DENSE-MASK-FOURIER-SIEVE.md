# Dense-mask half-dimensional sieve: Fourier control of lower-bound sieve weights

Research only, generation 166. Strengthens ONE-ORIENTATION-SIEVE.md from full/subbox masks to arbitrary positive-density opposite submasks. This is the main new mathematical result. It uses ordinary analytic theorems, not an exact-root Lean proof.

## Theorem

Fix C>2 and 0<c<=1. For even q, alpha,beta=conj(alpha) as in the preceding two-block construction, gcd(alpha,beta)=1, odd P=N(alpha), 2(q-1)^2<P<=q^C, let A',B' be arbitrary subsets of the two parity colors, each of cardinality at least c q^4/2. Then uniformly in the masks and alpha,

    |Delta(A',B')| >= k(c,C) q^4 / sqrt(log q).

In particular this rules out the entire polynomial-height two-block family at fixed positive proportions, including the previously unexcluded intermediate P~q^3, and a little-o sequence at any one fixed H imbalance inside these ambient masks. It does not settle general planar sets or arbitrary superpolynomial heights, and does not exclude submasks of density tending to zero.

## 1. Sieve graph and Fourier coefficients

Write W=[0,q-1]^4, Phi(x,y,u,v)=alpha(x+iy)+beta(u+iv). Identify masks with word subsets by the proved injectivity. Choose a large fixed p0 depending on c, a small fixed epsilon depending on c, and a sufficiently large constant s depending on epsilon. Let D=floor(sqrt(q)), Y=D^(1/s), and let M be the product of split rational primes p0<p<=Y. For each such p choose one Gaussian prime pi_p above p. Let F(w)=1 if no chosen pi_p divides Phi(w), and zero otherwise. Regard F as a function on G=(Z/MZ)^4. Uniform probability measure is used for Fourier transforms. If M=1 the asymptotic argument starts later.

For each p, Phi reduced modulo pi_p is a nonzero linear functional ell_p on F_p^4: one of alpha,beta is a unit. By the Chinese remainder theorem F is a product of local functions 1-1_{ell_p=0}. The Fourier transform of the local function is 1-1/p at the trivial character, -1/p at the p-1 nontrivial characters which are multiples of ell_p, and zero elsewhere. Hence, writing V=prod_{p|M}(1-1/p),

    hat F(0)=V,
    |hat F(theta)| <= V/(p0-1) for every nontrivial character.

This is a relative spectral estimate; the full CRT period can be enormous.

Use the pointwise lower and upper beta-sieve weights of level D, lambda_d^- and lambda_d^+, with support on d|M,d<=D, |lambda_d^+-|<=1. For w define

    F^-(w)=sum_{d|M,d<=D} lambda_d^- 1_{pi_p|Phi(w) for every p|d}.

Define F^+ analogously. They satisfy F^-<=F<=F^+ pointwise, including w with Phi(w)=0. To see that the usual divisibility formulation applies, use the squarefree product of the chosen rational primes whose Gaussian component divides Phi(w). The fundamental lemma with local g(p)=1/p on this prime set gives

    E F^- >= (1-epsilon)V, E F^+ <= (1+epsilon)V,

since s can be chosen sufficiently large, uniformly in p0 and Y (dimension at most 1). Here E is uniform on G, not on the actual masks. This is the crucial distinction from a direct, unjustified sieve on dense subsets.

The nonnegative function F-F^- has mean at most epsilon V, so the absolute value of every one of its Fourier coefficients is at most epsilon V. Thus

    hat F^-(0)>=(1-epsilon)V,
    |hat F^-(theta)| <= V(epsilon+1/(p0-1)) for theta != 0.

Moreover the Fourier support of F^- lies among frequency vectors whose four coordinates are rational modulo 1 with denominators at most D: each summand is periodic modulo d<=D in each coordinate. This remains true after regrouping frequencies which occur from more than one d. No estimate of signed sieve coefficients individually is needed.

## 2. Large-sieve restriction to arbitrary masks

For U subset of W put S_U(theta)=sum_{u in U} exp(2 pi i theta dot u). Distinct reduced fractions of denominators <=D have circular spacing at least 1/D^2. By the ordinary one-dimensional large sieve, iterated in the four independent coordinate directions,

    sum_{theta in Farey(D)^4} |S_U(theta)|^2 <= (q-1+D^2)^4 |U| <= 16 q^4 |U|.

The iteration is valid for complex coefficient arrays: fix the other frequency coordinates, apply the one-dimensional estimate to the remaining coordinate, sum, and repeat. All frequencies of F^- are in this Cartesian product. Fourier inversion, the pointwise lower bound, and Cauchy-Schwarz yield

    sum_{a in A',b in B'} F(a-b)
    >= (1-epsilon)V |A'||B'|
       -16 q^4 V(epsilon+1/(p0-1)) sqrt(|A'||B'|).

Since sqrt(|A'||B'|)>=c q^4/2, choose epsilon<=c/512 and p0-1>=512/c. The error relative to V |A'||B'| is <=32/c*(epsilon+1/(p0-1))<=1/8. In particular there are at least V|A'||B'|/2 >= c^2 V q^8/8 actual sifted mixed edges. All these vectors are nonzero by opposite parity.

## 3. Remove high powers at the finitely many omitted small primes

It is not sufficient to say the omitted primes are finitely many: their exponents in a label could grow. We remove edges for which either Gaussian component of a split p<=p0 divides Phi(w) to exponent >=T, for a sufficiently large fixed T depending on c,p0.

For each such component pi, put r=p^T. The quotient Z[i]/pi^T is Z/rZ (the integers have kernel p^T Z since the prime splits, and index r). The linear map Phi modulo pi^T is surjective, with at least one coefficient a unit. For every d|M,d<=D, the simultaneous condition pi^T|Phi(w) and pi_l|Phi(w) for all l|d selects exactly (rd)^3 residue classes in (Z/(rd)Z)^4. Use the FULL difference box [1-q,q-1]^4, with X=(2q-1)^4. For fixed r and sufficiently large q, rd<=q, and elementary class counting gives

    count = X/(rd) + O(q^3).

This holds whether the difference parity is odd or even, and the upper bound may include the zero vector. Apply the pointwise upper sieve F^+ to the class pi^T|Phi(w), with |lambda_d^+|<=1 and the previously proved mean bound:

    number of sifted difference words in this class
       <= (1+epsilon) V X/r + O(q^(7/2)).

Every difference word accounts for at most q^4 ordered word-pair representations. Summing over both components of all split p<=p0 and using X<=16 q^4, the number of bad sifted actual mixed edges is at most

    32 V q^8 sum_{p<=p0, p split} 2/p^T + O_{p0}(q^(15/2)).

Take T so that the sum is <=c^2/1024. The main term is then <=c^2 V q^8/32, and the remainder is o(V q^8). The latter follows from Mertens AP: V asymp_{p0,s} 1/sqrt(log q). For sufficiently large q there are at least c^2 V q^8/16 remaining sifted mixed edges (lower bound c^2/8 minus c^2/32 minus <=c^2/32).

## 4. Count actual vectors and then labels

The kernel of Phi on Gaussian integral pairs is (beta t,-alpha t). As in the preceding note, a physical difference vector in the full difference box has <=9 distinct word preimages because P>2(q-1)^2. Each preimage accounts for <=q^4 ordered word pairs, so the remaining edges attain at least c^2 V q^4/144 distinct physical vectors. Their norms L are odd positive and at most 8P(q-1)^2<=q^(C+3) for large q.

At each split p<=p0 the remaining vectors have both Gaussian valuations <T, so v_p(L)<=2(T-1); at most (2T-1) choices of their allocation to the two components. At each p0<p<=Y there is exactly one allocation for sifted vectors. At split p>Y, Gaussian factorization bounds the allocation product by 2^sum_{p>Y}v_p(L) <= 2^ceil(3s(C+3)) for large q (log Y>=log q/(3s)). Inert and ramified factors are forced. Multiply by the four units. Thus each actual label has at most

    4(2T-1)^#{p<=p0: p split} * 2^ceil(3s(C+3))

remaining physical vectors, a constant depending only on c,C. Divide the remaining-vector count by this constant, use Mertens AP, and note taking a square root preserves cardinality. This proves the theorem for arbitrary fixed-positive-density masks.

## 5. Review and potential generalization

The argument is a genuine extension of the first note: the earlier full-box remainder estimates cannot be applied to arbitrary masks. The replacement is the mean approximation on the *full finite residue group*, the positive difference F-F^- controlling every Fourier coefficient, and a four-dimensional large sieve for low-denominator frequency support. F^- itself need not be nonnegative. The omitted-small-prime valuations are controlled by the **upper** sieve on full difference words, not by a heuristic typical factorization or an unweighted constant-fraction deletion. Constants p0,epsilon,s,T are fixed in that order before q grows. The proof uses no equidistribution of alpha orientations; it only requires the map onto the local quotient. Even if a selected p divides P, one of alpha,beta is a unit. Multiplicity 9 is applied to difference words, not mistaken for point injectivity. Sifted edges are not all possible congruence classes: they are actual edges, and the final bound counts actual distinct vectors and actual norm labels.

The method generalizes to fixed-dimensional linear Gaussian lifts of complete boxes with uniform point injection, bounded difference-word multiplicity, polynomial height, and collectively coprime coefficients. Constants degrade with dimension and density. It does not automatically apply to growing-dimensional digit constructions or masks of vanishing ambient density, which remain possible directions.

Analytic inputs: beta-sieve fundamental lemma with pointwise weights as in Theorem 2.2 of https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/superscars-for-arithmetic-point-scatters-ii/3CCB969E058792C1803466AE0EF29136 ; Friedlander-Iwaniec, Opera de Cribro, Thm 6.9. One-dimensional large sieve (Montgomery-Vaughan form) sum |S(theta)|^2 <= (N-1+delta^-1) sum |a_n|^2 for circular delta-separated frequencies; Mertens AP per preceding note. Gaussian UFD as usual. These are cited ordinary theorems, not Lean imports. Same-worker internal review only; no historical-novelty or full kernel-verification claim. Exact root remains open.
