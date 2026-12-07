# Component-local polynomial certificates for arbitrary phases

## Exact sufficient condition

Let D be a set of distinct positive integer steps at most n. For each d choose a finite row P_d = {a_d + td : 0 <= t < k}, with arbitrary signed starts. Form the graph on the union of the sites with an edge between successive sites of any row. For each connected component C let u_C be its smallest site. Every row lies in one component, and successive distinct sites of C differ by at most n: otherwise no row edge could cross the gap. In particular max(C)-u_C <= n(|C|-1) <= n^2 k.

Suppose for each component C there is a nonzero integer polynomial f_C of degree at most r and coefficient height at most H. For every row d in C choose g_d | d such that

    g_d | f_C(a_d-u_C).

Suppose the set of quotients d/g_d used in C has cardinality at most R (no bound on their magnitudes is needed). Put X = n^2 k, and let T = max_{1 <= v <= (r+1)H max(1,X)^r} tau(v), where tau counts positive divisors. Assume k > r and let b be a positive integer. If R T <= b(k-r), then every subfamily D' has |D'| <= b |union_{d in D'} P_d|. In particular b=1 gives a simultaneous matching by Hall.

Proof: every site y of row d in C has g_d | f_C(y-u_C), since y-a_d is divisible by d and hence by g_d. Remove the at most r integer zeros of f_C from C. At a remaining site, each incident row is uniquely specified by a divisor g_d of the nonzero absolute polynomial value and one quotient in the allowed set. Thus at most R T rows are incident. Each row retains at least k-r sites. Count incidences in an arbitrary subfamily, separately in each component, and sum the disjoint support bounds. The polynomial height bound is uniform because component diameter is at most X. No compatibility between different components is needed, and no common phase is assumed even within a component.

The same proof works with different degrees, heights and quotient sets in each component if the inequality holds separately. For expansion alone (not simultaneous matching), a certificate may be sought only on a deficient component. In that case |C| < |D_C|/b <= n/b and the stronger bound X=n^2 suffices.

## A finite arithmetic way to obtain certificates

For a component choose g_d | d in advance and consider the homomorphism from Z^(r+1) to the product of Z/g_d given by evaluating coefficient vectors at a_d-u_C. Let I be the size of its image. If (H+1)^(r+1)>I, the pigeonhole principle on coefficient vectors in {0,...,H}^(r+1) gives a nonzero difference polynomial of degree <=r, height <=H, satisfying every congruence. This is an exact lattice-index condition, not a probabilistic assertion. The trivial bound I<= product g_d can be much improved by merging congruences with common prime-power residues. For each prime p dividing some g_d, put e_p=max_d v_p(g_d) and let nu_p be the number of distinct a_d-u_C modulo p^e_p among rows with p|g_d. Reduction to those residues determines the entire p-primary output, so I<= product_p p^(e_p min(r+1,nu_p)). One can also use the actual image index via Smith normal form. None of these bounds assumes that the phases come from a single CRT-compatible translate.

## Near-linear structured corollary

For 1<=k<=n and n tending to infinity, suppose r=o(log log n), log H=O(log n), and R=n^o(1), uniformly across the components. The standard maximal-order divisor bound tau(v)<=exp(O(log(v+2)/log log(v+3))) implies T=n^o(1), since X<=n^3 and log((r+1)H X^r)=O((r+1)log n)=o(log n log log n). For any fixed epsilon>0, k=ceil(n^epsilon) suffices eventually (for epsilon<=1). Consequently this subclass has the desired near-linear matching scale, including independent starting points. For the cyclic expansion child, the same certificate criterion applies after the simultaneous integer lift when the chosen modulus admits that lift. The certificate condition must hold for the lifted rows; no claim is made that arbitrary modular phases admit such certificates.

This differs from the fixed-local-residues bound for a common interval offset in FixedLocalResidues.md: polynomials can vary between spatial components, the row phase need not be a common offset, and only the selected factor g_d is constrained. The price is a component-local certificate and the quotient-cardinality bound. The lattice argument exposes the unresolved step: a polynomial of low degree and polynomial height is not known to exist for unrestricted phase systems. The result does not improve the unrestricted exponent or prove the cash root. It is a written proof only; the companion finite test is not a Lean verdict or a novelty assertion.
