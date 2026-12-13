# One-orientation half-dimensional sieve: full two-block masks at polynomial height

Research only. Run lts-w32-20261213t175427z-discriminant, generation 166. Resumes 141ddfd4ad55fc48ebbc7ce9a6cddac5242ec1ec. Ordinary mathematical theorem, not an exact root proof.

## Theorem

Fix C>2. Let q tend to infinity through even integers, alpha=a+ib, beta=conj(alpha), P=N(alpha) odd, gcd(alpha,beta)=1 in Z[i], and 2(q-1)^2<P<=q^C. Embed the four-coordinate box [0,q-1]^4 by Phi(x,y,u,v)=alpha(x+iy)+beta(u+iv) and split it by sum parity. Let n=q^4/2 and K be the number of actual cross-distances. Uniformly in alpha,

    K >= c_C q^4/sqrt(log q) = Omega_C(n/sqrt(log n)).

The same conclusion, with constant depending also on c>0, holds if each color is restricted to a mask containing its entire parity class inside an axis-aligned four-coordinate subbox of side lengths >=c q (the two subboxes need not agree). This is NOT an arbitrary positive-density-mask theorem. In particular it closes the polynomial-height intermediate regime for the complete two-block family in the preceding checkpoint, including P~q^3; sparse masks without large boxes remain open.

## Proof

Injectivity of point words: the kernel consists of (beta t,-alpha t), t in Z[i], by coprimality. Differences of point words have N(d1)<=2(q-1)^2, so only t=0 is possible. Full colors have n points apiece. Every odd-parity difference word in [1-q,q-1]^4 is attained by an opposite pair: realize each coordinate difference independently in the original box, then odd parity forces distinct colors and either orientation has the same norm.

For the subbox version take the four coordinatewise difference intervals of the two boxes. Any vector in their Cartesian product is attained by two words in those boxes. When sum parity is odd the words have opposite parity, but their orientation might be the wrong one for the specified submasks. To ensure orientation, first restrict the first box to all coordinates of one fixed parity pattern of even sum, and the second to a fixed pattern of odd sum. Each resulting coordinate is an arithmetic progression of step 2, and their differences form progressions of step 2 of lengths >=c' q. Thus all differences of the chosen pattern are attained in the required orientation. The same argument can be used in the full-mask case. Call this Cartesian product W. It has size X0 asymptotic in order to q^4, with implied constants depending on c. All vectors z=Phi(d1,d2) have odd Gaussian parity and are nonzero. N(z)<=8P(q-1)^2.

For every rational prime p=1 mod 4 choose one of its two Gaussian primes pi_p, independently of alpha and of the other choices. Call a word sifted if none of pi_p for p<=Y divides z. Crucially, this forbids only ONE orientation, not both.

For squarefree m supported on split primes, imposing pi_p|z for each p|m gives one nonzero linear equation modulo each p in the four progression-index variables. Indeed the quotient by pi_p is F_p; at least one of alpha,beta survives because they are coprime, and step 2 is invertible. Constants from affine shifts are harmless. Exactly m^3 residue classes modulo m satisfy all the equations by CRT. For m<=D=q^(1/2), each progression index interval has length Theta_c(q); count the points in each residue class by replacing its size by length/m+O(1). Multiplying the four counts and summing m^3 classes gives

    |W_m| = X0/m + O_c(q^3)

uniformly in m, orientations and alpha. Thus the total absolute remainder for m<=D is O_c(q^(7/2)). One can apply the usual lower-bound fundamental lemma of the sieve to the multiset of squarefree products of forbidden primes dividing z; its local density is g(p)=1/p for p=1 mod 4 and zero otherwise. By the Mertens theorem for arithmetic progressions,

    V(Y)=prod_{p<=Y,p=1 mod4}(1-1/p) asymp (log Y)^(-1/2).

The dimension condition holds uniformly with kappa=1/2 and an absolute constant, or one may use kappa=1. Fix a sufficiently large absolute s and set Y=D^(1/s)=q^(1/(2s)). The fundamental lemma gives a lower bound (say) X0 V(Y)/2 minus O_c(q^(7/2)). Therefore at least c'_c q^4/sqrt(log q) words are sifted.

A physical vector can have at most 9 word representations in the whole difference box: compared to a fixed preimage, the other preimages have kernel parameter t with P N(t)<=8(q-1)^2<4P; N(t)<4 allows exactly 9 Gaussian integers. Hence there are at least c''_c q^4/sqrt(log q) distinct sifted vectors.

Finally fix any attained odd label L=N(z). Gaussian unique factorization implies that for every small split p<=Y, the whole exponent v_p(L) must lie in the nonforbidden orientation in a sifted vector; there is just one choice. Inert prime exponents are forced, as is the ramified exponent (in fact zero). For p>Y there are at most v_p(L)+1 choices; their product is <=2^sum(v_p(L)), with sum<=log L/log Y <=2s(C+3) for sufficiently large q. Including four units, the number of sifted vectors at L is bounded by 4*2^ceil(2s(C+3)), independent of q and L. Divide the sifted vector count by this constant to prove the theorem.

The conclusion is about actual attained labels. There is no claim that every norm or CRT-admissible label is attained. Forbidding both orientations would yield sieve dimension 1 and lose precisely the needed square root of a logarithm.

## Sources and review

* Lower-bound fundamental lemma: Friedlander and Iwaniec, Opera de Cribro, Thm 6.9 (see the stated version in Lemma 2.5 of On Gaussian primes in sparse sets, https://www.cambridge.org/core/journals/compositio-mathematica/article/on-gaussian-primes-in-sparse-sets/A0778B21557539003BAFE5D2908444E6 and Theorem 2.2 in https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/superscars-for-arithmetic-point-scatters-ii/3CCB969E058792C1803466AE0EF29136).
* Mertens AP: K. S. Williams, J. Number Theory 6 (1974), 353-359, https://people.math.carleton.ca/~williams/papers/pdf/057.pdf.

Internal review: one-component sieve does not demand L coprime to p, and multiple occurrences of a small split prime are harmless because all its valuation must use the permitted orientation. Uniformity in coefficients follows from the nonzero mod-p linear map, not from equidistribution of prime angles. Odd parity is enforced with step-2 coordinate boxes, so the counting statement applies to actual mixed pairs. The difference-word kernel bound is 9, not injectivity. A growing cutoff and polynomial height are both needed for the bounded label multiplicity. The proof deliberately makes no arbitrary-density inference: such masks may be biased towards the unsifted differences and their residue remainder estimates are unavailable. Standard analytic sieve and Gaussian unique factorization are ordinary mathematical inputs, not yet formalized here. Same-worker proof review, no external reviewer. No novelty claim relative to literature.
