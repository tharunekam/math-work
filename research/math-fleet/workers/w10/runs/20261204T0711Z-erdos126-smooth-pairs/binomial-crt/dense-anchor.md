# Prime support constrains extensions of a dense arithmetic or Farey patch

Let A be n distinct nonnegative integers, and let S be the set of primes dividing at least one sum of two distinct members. Write k=|S|. A ratio's height is the maximum of its reduced numerator's absolute value and its positive denominator. All arguments concern positive off-diagonal sums. A zero vertex is allowed.

## An extension bound

Take an integer D>0 and e=min B for a subset B of A of size r. Suppose every b_i in B is

    b_i = e + D u_i/v_i

where v_i≥1, u_i≥0, gcd(u_i,v_i)=1. In particular v_i divides D. Let H=max_i(v_i,u_i,1). Let J be the floor of twice the area of the convex hull of the origin and all vectors (v_i,u_i). For any a in A with a+e>0, reduce (a+e)/D=U/V with positive integers U,V. If m=r−1−k≥2, then

    U^m ≤ J! H^r,             V^(m−1) ≤ J! H^r.

First omit the unique index with b_i=a if it exists. The integer linear form L_i=Uv_i+Vu_i is positive at each retained index. Since V divides D, the identity

    a+b_i = (D/V)L_i/v_i

shows that for p outside S the valuation of L_i is at most that of v_i. For each p in S choose one index maximizing v_p(L_i) over the original post-diagonal family, then delete the union of these choices. All these maximizers are chosen before deletion, with arbitrary tie breaking. At least m indices remain.

Fix p in S and an exponent h≥1. The vectors for which p^h divides L_i belong to the kernel lattice of the primitive form Uv+Vu modulo p^h, which has index p^h in the integer lattice. Any two of these vectors point in different directions and have positive determinant when ordered by increasing slope. Each such determinant is a nonzero multiple of p^h. The triangles from the origin to each consecutive pair among these selected directions have disjoint interiors. Each lies in the convex hull used in J. Therefore at most 1+floor(J/p^h) indices were present at this level. If there is any index at this level, the deleted p-maximizer was one. At most floor(J/p^h) remain. Summing over h bounds the p-valuation of the surviving product by v_p(J!). Together with the outside-S divisibility, this proves that the surviving product divides J! times the product of all v_i, hence is at most J! H^r. Every surviving L_i is at least U, and all except the possible zero-slope vector have L_i≥V. This proves the claim. For a+e=0 the reduced ratio is simply 0.

## Consequence for Erdős 126

Fix ε,C,C'>0. Suppose r→∞, r≥(1+ε)k, J≤Cr, and H≤n^{C'}. Then m satisfies m≥c_ε r for large r. Since log(J!)≤J log(max(2,J)), every reduced (a+e)/D has numerator and denominator at most n^{O(1)} uniformly over all a in A, with constants depending only on ε,C,C'. If e>0 the choice a=e gives the same bound on 2e/D, so e/D also has polynomial height. When e=0 it has height one. Subtraction now shows every a/D has polynomial height. The ratio of any two positive a,b, written in lowest terms as u/v, thus has polynomial height as well. Consequently (a+b)/gcd(a,b)=u+v≤n^{O(1)}. The normalized sum is 1 for a positive vertex paired with 0.

The earlier independently reviewed primitive prime-power height inequality in prior-height-audit.md excludes that conclusion whenever k=o(n/log n). Thus for any putative sequence witnessing little-o, each family of subsets with J≤Cr and H≤n^{C'} has limsup r/k≤1. The constraint applies even if r/n→0. A Farey box with u_i,v_i≤T and r≥δT² has J≤2T²≤2r/δ and satisfies the criterion whenever T is polynomial in n.

For the arithmetic-progression version suppose B lies in an interval of at most L steps of a progression of arbitrary positive step D and take e=min B. The vectors are (1,j), 0≤j≤L. Their hull with the origin has J≤L, and all v_i=1. More precisely, the numerator and denominator bounds above use L! alone in place of J! H^r. Thus a positive-density patch L≤Cr of more than (1+ε)k members rules out the full target sequence.

In particular a proposed integer construction with all supporting primes at most CD and all consecutive vertices 1,...,D cannot reach size N with N/D tending to infinity, even after arbitrary further vertices are added. Indeed k≤π(CD) and r=D. For large D the finite factorial bounds imply all additional vertices are O_C(D): here D in the construction is the patch length, the progression step is 1, and the stronger factorial count below gives the linear size directly. The same conclusion rules out superlinear extensions of positive-density patches of size comparable to D when invoking the height inequality and log N/log D via monotonicity of N/log N for N≥3.

For a direct linear bound with the full integer interval, apply the maximizer deletion to the sums a+j for 1≤j≤D (for a>D this has no missing diagonal). With m=D−k, every retained sum is ≥a+1 and their product divides (D−1)!. Hence (a+1)^m≤(D−1)!, giving a≤D^{D/(D−k)}≤D exp(O_C(1)) when k≤π(CD). This also works with any S of comparable cardinality, regardless of the sizes of its primes. Neither the extension theorem nor the local obstruction settles the unrestricted little-o question.

The common-maximizer argument is related to the classical Erdős–Turán argument on smooth translates. W07 already used factorial divisibility to bound the height of a set entirely inside a dense arithmetic progression and gave a more general one-dimensional derivative-lcm criterion. The new use of that argument here bounds every outside vertex from a patch of only (1+ε)k vertices, even if the patch is a vanishing proportion of A. The planar extension uses the determinant geometry separately on each congruence layer.
