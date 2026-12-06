# A finite modular reduction of Erdős 711(i) to growing-length arithmetic Kakeya

## The finite estimate

Write M(n) for the maximum, over nonnegative integer offsets, of the least *open-interval length* that admits distinct multiples of 1 through n. Let K_k(N) be the least cardinality of a finite subset of the integers that contains one length-k progression of every positive difference 1 through N. For a prime p let f_k(p) be the analogous least size for a subset of the field of p elements realizing every nonzero residue difference.

For n≥2, k≥1 and every prime p>n,

    M(n) ≤ 1 + kn ceil( (p−1)(log(p−1)+2) / f_k(p) )
         ≤ 1 + kn ceil( k(p−1)(log(p−1)+2) / K_k(p−1) ).

Here and below logarithms are natural. In particular, Bertrand's postulate gives the following estimate with no unknown modular term:

    M(n) ≤ 1 + kn ceil( 2kn(log(2n)+2) / K_k(n) ).

A proof has three finite ingredients.

1. Suppose A is a subset of the prime field that contains a k-term progression for each direction in S, where S has s≥1 nonzero members and q=p−1. Pick t=floor((q/s)log q)+1 independent uniform nonzero multipliers. The expected number of directions missed by all t dilations of S is q(1−s/q)^t<1. Hence some choice covers every direction. The union of the corresponding dilations of A realizes all the directions and has at most t|A| elements. As s≤q, we obtain s≤(q(log q+2)/f_k(p))|A|. The empty S case is immediate. This argument needs only a single modulus p for each n.

2. Put b=ceil(q(log q+2)/f_k(p)). Split knb consecutive slots into b consecutive blocks of kn slots. Fix any set D of directions from 1 through n. Its neighbor slots in each block contain a length-k progression for each d in D, since the first multiple of d after the left boundary is followed by k−1 further multiples before the right boundary. Reduce the union of these slots modulo p. Reduction provides distinct nonzero directions since p>n and can only reduce cardinality. Thus each block's actual neighbor count, multiplied by b, is at least |D|. Adding the b bounds on the disjoint blocks gives Hall's inequality for D. Hall's theorem supplies the distinct multiples. The resulting open-interval length is knb+1.

3. If A in the field realizes all p−1 directions, take its representatives in [0,p−1]. For each d from 1 through p−1, start the integer progression at a representative of the initial point. Its k terms are all in the union of the k integer translates A+tp, 0≤t<k. Consequently K_k(p−1)≤k f_k(p). Choosing n<p<2n and using monotonicity gives the displayed integer estimate.

Positive-density variant. Let f_{k,1/2}(p) minimize the size of a set realizing at least (p−1)/2 nonzero directions. With t=ceil(q/s), the expected number covered is at least (1−e^{-1})q. Thus s≤2q|A|/f_{k,1/2}(p). In the first display the full-direction factor q(log q+2)/f_k(p) can be replaced by 2q/f_{k,1/2}(p). A density-one-half expansion estimate at any suitably chosen prime suffices.

## The open hypothesis and the exact candidate

The growing-length or mild arithmetic Kakeya conjecture says that for every η>0 and every δ>0, all sufficiently large N satisfy

    K_{ceil(N^η)}(N) ≥ N^{1−δ}.

For η>1 the conjectural lower bound follows at once from progression length. The content concerns arbitrarily small positive η. For prospective improvements, K_{ceil(N^η)}(N)≫N^{1−δ} gives M(n)≪n^{1+2η+δ}log n. It improves the Chen–Korsky upper exponent whenever 2η+δ<1/3. A field bound f_k(p)≫p^{1−δ}, k≪n^η at n<p<2n, gives exponent 1+η+δ, apart from the logarithm.

The formal candidate targets the unfilled natural-power step R3.H2. Its first child is the finite disjoint-block Hall theorem used in ingredient 2. Its second child chooses, for each positive j and every sufficiently large n, a modulus p>n and positive integers k,b with (nkb+1)^j≤n^{j+1}. Every set A of residues that contains a k-term progression for each member of D⊆[1,n] must satisfy |D|≤b|A|. The statement places no condition on initial positions. Allowing any modulus is a harmless strengthening of the choice available to the hypothesis. The sufficient construction uses a prime.

This second child is equivalent to the mild arithmetic Kakeya conjecture. For its forward construction from that conjecture, choose η=1/(6j), Bertrand's n<p<2n, and k=ceil((p−1)^η). The mild bound gives K_k(p−1)≥(p−1)^{1−η} for large n. The lifting and dilation arguments give b≪(p−1)^{2η}log p. Thus kb≪n^{3η}log n=o(n^{1/j}), leaving enough margin for the +1 in the power budget. In the other direction, fix η,δ>0 and take j with 1/j<min(η,δ). The budget forces k,b≤n^{1/j}. An arbitrary finite integer set carrying ceil(n^η)-term progressions of every difference 1 through n carries the shorter k-term progressions. Reducing the set modulo the chosen modulus and taking D=[1,n] gives |A|≥n/b≥n^{1−δ}. Integer sets with negative entries may be translated before reduction. No restriction on p beyond p>n is needed in this direction.

## Comparison and upstream scope

Chen–Korsky's Appendix A already applies a fixed-length, arbitrary-direction growth inequality to disjoint Hall blocks. Green and Ruzsa equate the usual fixed-length arithmetic Kakeya conjectures over integers and prime fields, and explicitly distinguish the growing-length condition in equation (1.1). Demeter's survey calls the latter the mild form and records its implication for the geometric Kakeya conjecture. The November computation report also identifies the fixed-length Kakeya implication as previously known. The candidate gives an exact finite transfer with stated constants and leaves the recognized mild conjecture as its sole analytical input. Its review should acknowledge those antecedents. An unconditional proof of the mild conjecture was not located. Existing finite-field full-line Kakeya results use k=p. Here a proof of the power budgets needs arbitrarily small growth exponents for k. An assertion about many randomly selected modulus differences does not furnish Hall expansion for every D.

The public 711 root already has three reductions, the allowed maximum. All eleven reduction files rooted at 711(i) were compared. The three root children address prime/cofactor splitting, small/large-prime-factor matching and a real-to-natural power bridge. The other eight include rough/smooth families, small-domain or small-multiplicity estimates, minimal Hall obstructions, and local boundary arguments. None states the finite modular directional inequality. The cataloged R3.H2 had no child reduction in the inspected snapshot. All eligible filing, slot, claim and verification checks must be repeated against current upstream before submission. A proof of the finite first child can only be filed after its parent reduction lands.

## References

- Chen and Korsky, *Improved Bounds for Distinct Multiples in Intervals*, Theorem 1.1 and Appendix A. https://arxiv.org/html/2607.26450v2
- Green and Ruzsa, *On the arithmetic Kakeya conjecture of Katz and Tao*, Conjecture 1.4, Theorem 1.6 and equation (1.1) in the published version. https://doi.org/10.1007/s10998-018-0270-z
- Demeter, *Bourgain's work in Fourier restriction*, Conjecture 4.2 and its relation to Bourgain's 1999 argument. https://doi.org/10.1090/bull/1717
- November 2026 attempt and its attribution of the fixed-length conditional bound. https://isitsolved.com/journal/2611.00471/erdos-711-exact-f-n-for-n-22-lower-bounds-to-n-400-and-what
- Exact catalog root and current submission protocol. https://lefttosolve.com/p/Erdos711.erdos_711.parts.i and https://lefttosolve.com/join.txt
