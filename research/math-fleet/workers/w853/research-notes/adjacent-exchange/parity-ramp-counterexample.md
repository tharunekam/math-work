# Sorting one adjacent inversion can increase the permanent

For every sufficiently large even n=2m there is a permutation of 1,…,n−1 for which sorting bands 2 and 3 strictly increases the permanent of the symmetric Toeplitz matrix with zero diagonal. Set

    f(1)=n−1,    f(2)=2,    f(3)=1,
    f(2j)=j+1            (2≤j≤m−1),
    f(2j−1)=n−j+1        (3≤j≤m).

The remaining even bands list 3,…,m and the remaining odd bands list n−2,…,m+1, so these are precisely the required distinct values. Write P(f)=per[f(|i−j|)], f(0)=0. If g sorts f(2),f(3), then

    liminf_{n→∞, n even} (n²/4) log[P(g)/P(f)] ≥ 1/15.              (1)

The proof below also shows that sorting f(1),f(2) instead strictly *decreases* the permanent for this family at large even orders. Thus the counterexample rules out the proposed arbitrary adjacent exchange, while leaving open a different descent rule and the original minimum.

## First-order permanent cofactors of a symmetric dense stochastic matrix

Write J for the order-n matrix with every entry 1/n. Consider any sequence of symmetric doubly stochastic S with max S_ij≤C/n, all off-diagonal entries ≥c/n², and every pair of rows having common mass Σ_j min(S_ij,S_kj)≥ε, where C,c,ε>0 are fixed. Diagonal entries may vanish. Put

    T=S−J,        A=T(I−T²)⁻¹,        B=−AS,
    h=−(I+S)⁻¹ diag(SA).

Here diag(SA) is the vector of diagonal entries. For single-row and single-column deletion,

    per S_(î,ĵ)/per S = 1+A_ij+h_i+h_j+o(1/n),                     (2)

uniformly over i,j and all matrices obeying these fixed constants.

The overlap bound gives osc(Sz)≤(1−ε)osc(z), where osc(z)=max z−min z. Since S is symmetric, every nonconstant eigenmode has eigenvalue of absolute value ≤1−ε. The entries of T have absolute value O(1/n) and its row Euclidean norms are O(1/√n). Hence (T^k)_ij=O((1−ε)^(k−2)/n) for k≥2 by extracting the first and last factor. This yields A_ij,B_ij=O(1/n). Also h_i=O(1/n), since on the mean-zero space the alternating inverse series for I+S converges in oscillation norm, and the constant part has inverse 1/2.

For equal-size deleted row and column sets I,D of size r, let Q(I,D)=per S_(Iᶜ,Dᶜ)/per S. For each fixed r, uniformly for sufficiently large n depending on r,

    |Q(I,D)−1|≤C₁(r+1)²/n,                                          (3)

with C₁ independent of r. Here is a proof of the preliminary estimate, also used in the W853 adjacent deletion bounds. Let Γ_r be the greatest ratio of two r-deletion minors that differ by one row or column index, taking either order. Remaining squares of size at least two admit a positive matching, since only diagonal edges can vanish. For an adjacent column replacement, redirect the matching edge that used the old column to the new column. If this creates a diagonal edge, swap its destination with that of a fixed other surviving row, chosen independently of the matching. In the exceptional case the old column's matched row was prescribed by the new column, so this is recoverable from the output; the ordinary redirection is likewise injective. The two cases together give Γ_r≤2 max(1,C n/c)², by the entry bounds. The same argument applies to rows.

In the two minors compared at level r, expand in their distinct included columns. The same vector of (r+1)-deletion minors is averaged under the two columns restricted to the surviving rows. Each restricted column loses at most Cr/n of its mass. After normalization their common mass is at least ε−Cr/n. Their total masses have ratio at most 1/(1−Cr/n). Comparing the two expectations using the minimum of that vector gives, for Cr/n<ε,

    Γ_r−1 ≤ (Cr/n)/(1−Cr/n)
           + [(1−ε+Cr/n)/(1−Cr/n)](Γ_(r+1)−1).

Iterate up to floor(√n), where for all sufficiently large n the multiplier is ≤1−ε/2, and use the crude polynomial terminal bound. This gives Γ_r−1≤C₂(r+1)/n for r≤√n/2, with adjusted constant. For fixed deleted rows, any two r-column sets differ by at most r replacements. The r-row expansion of per S gives a weighted sum of the Q(I,D) equal to 1. The sum of its weights is between 1−C r(r−1)/(2n) and 1: independent rows drawn using their S probabilities have collision chance at most C/n per pair. Thus Γ_r^r and this normalization imply (3), with uniform C₁ when n is sufficiently large for each fixed r.

Define the following approximate r-deletion ratio:

    L(I,D) = 1 + Σ_{i∈I,j∈D} A_ij
             + Σ_{i<i' in I} B_ii' + Σ_{j<j' in D} B_jj'
             + Σ_{i∈I} h_i + Σ_{j∈D} h_j + r(r−1)/(2n).

It solves *both* exact deletion recursions up to O_r(n⁻²). For a row i outside I the proposed recursion is L(I,D)=Σ_{j∉D} S_ij L(I+i,D+j)+O_r(n⁻²). On subtracting L(I,D), removing the disallowed j from the nonconstant terms costs O_r(n⁻²). The lost constant mass is −Σ_{j∈D} S_ij. Each old row k contributes B_ki+(AS)_ki=0. Each old column l contributes A_il+(SB)_il=T_il=S_il−1/n. The remaining terms are (SA)_ii+h_i+(Sh)_i=0 and the scalar increment r/n. All first-order terms therefore cancel. Symmetry gives the column recursion.

Let E=Q−L, and let η_r be the largest absolute difference of E under a single index exchange at level r. From (3), sup|E|≤C₃(r+1)²/n for every fixed r at sufficiently large n, with C₃ independent of r. To bound a column exchange between D₀+j and D₀+k, expand E in the distinct included columns. Up to O_r(n⁻²) this gives the sum over i∉I of

    (S_ik−S_ij) E(I+i,D₀+j+k).

The positive and negative coefficient sums are each at most 1−ε, and their difference has absolute value ≤Cr/n. Subtracting the minimum of the displayed E values costs O_r(n⁻²) and leaves a difference bounded by (1−ε)η_(r+1). The row version is the same. Consequently η_r≤(1−ε)η_(r+1)+O_r(n⁻²). For fixed R>1 iterate to R first, and then take limsup over n: limsup nη₁≤2C₃(R+1)²(1−ε)^(R−1). Let R→∞. At level one the S-weighted mean of E at any fixed row i is zero, since Σ_j S_ij Q(i,j)=1 and (SA)_ii+h_i+(Sh)_i=0. Thus sup |E(i,j)|≤η₁=o(1/n), proving (2). All error constants were uniform under the stated hypotheses, so the conclusion is uniform in additional interpolation parameters.

## Stochastic scaling of the parity ramp

Interpolate with f_t(2)=1+t and f_t(3)=2−t, 0≤t≤1, keeping all other values from the displayed family. Let F be its Toeplitz matrix and X=2F/n². Define the alternating-sign diagonal matrix D, with D_ii=(−1)^i, and K_ij=(1−|i−j|/n)/n. Then

    X = J−DKD+E₀,       max_i Σ_j |(E₀)_ij| = O(1/n).

Indeed away from the finitely many exceptional distances each f value differs from n/2−(−1)^d(n−d)/2 by O(1), and each exceptional distance changes just two entries per row by O(1/n) in X. The alternating sum of a row of K is O(1/n) from its bounded total variation. Thus X has row sums 1+O(1/n). It has max entry ≤2/n, all off-diagonal entries ≥2/n², and fixed positive overlap after row normalization: at least n/2−O(1) columns have distance ≥n/8 from two prescribed rows, and each such entry is ≥c₀/n. All these estimates are uniform in t.

There are positive v_i=1+O(1/n) such that S=diag(v) X diag(v) is doubly stochastic. For detail let s_i be the row sums and P_ij=X_ij/s_i. Iterate the map on log scalings

    G(w)_i=(w_i−log s_i−log Σ_j P_ij exp(w_j))/2.

It is unchanged under common shifts of w. On osc(w)≤1 the derivative of log(P exp w) is row stochastic with a fixed positive overlap, by the row overlap of P and bounded oscillation. The derivative bound for G in oscillation norm is therefore ≤(1+(1−ε₀))/2<1 there, for fixed ε₀>0. Since osc G(0)=O(1/n), a closed oscillation ball of radius C₄/n in the quotient by constants maps into itself and is contractive. A quotient fixed point yields an actual fixed point by applying G once, since G ignores common shifts. The fixed point has max |w_i|=O(1/n) directly from the displayed formula. Its exponentials give v. Formula (2) now applies to S, since its entry and overlap bounds remain valid.

## The two band derivatives

Put F_d'=Σ_{i=1}^{n−d} v_i v_(i+d) Q(i,i+d). Then ∂_(f(d)) log per F=(4/n²) F_d'. For d=2 versus d=3 the constant term in (2) gives a difference 1+O(1/n): expand v_i v_(i+d)=1+(v_i−1)+(v_(i+d)−1)+O(n⁻²); the two linear sums differ only by boundary terms. The h_i+h_(i+d) terms likewise contribute O(1/n). Replacing v_i v_(i+d) by 1 on A_ij costs O(1/n) after summation, and summing the remainder o(1/n) in (2) costs o(1). The T term of A contributes O(1/n) to this difference since f_t(2),f_t(3) are bounded, so both bands have T entries −1/n+O(n⁻²).

Write B₀=−DKD. The error T−B₀ has maximum absolute row sum O(1/n), including the effect of the 1+O(1/n) scaling. Its Hilbert–Schmidt norm is O(n⁻¹ᐟ²). Each of T and B₀ has Hilbert–Schmidt norm O(1) and operator norm at most ρ<1 uniformly: for T use the overlap estimate and for K use its maximum row sum ≤3/4+O(1/n). By telescoping the powers, for j≥2,

    ||T^j−B₀^j||_trace ≤ C₅ j ρ^(j−2) n⁻¹ᐟ².

In each telescoping term use one Hilbert–Schmidt factor T or B₀ together with the Hilbert–Schmidt error and bound the remaining factors in operator norm. Testing against a single band shift costs no increase, since its operator norm is 1. Thus in the band sums one may replace all odd powers j≥3 of T by B₀^j with total error o(1).

For each fixed d=2,3, the d-band sum of K^j equals tr(K^j)+O(d ρ₁^(j−1)/n), with fixed ρ₁<1 an upper bound on its row sums. Indeed adjacent last-factor columns of K differ entrywise by ≤1/n²; the omitted d diagonal entries are bounded by d ρ₁^(j−1)/n. When j is odd the sign from B₀^j=−D K^j D is negative on band 2 and positive on band 3. Together these observations give uniformly

    F₂'−F₃'=1−2 Σ_{j≥3 odd} tr(K^j)+o(1).

The matrix K is positive semidefinite, since nK_ij is the length of overlap of [i/n,i/n+1] and [j/n,j/n+1]. Its top eigenvalue is at least the Rayleigh quotient at the constant vector, 2/3+1/(3n²). Hence

    Σ_{j≥3 odd} tr(K^j) ≥ (2/3)³/[1−(2/3)²]=8/15.

Integration in t proves (1). In particular P(g)>P(f) for every sufficiently large even order.

For the alternative swap f(1)=n−1>2=f(2), interpolate their values linearly over the complete exchange, with every other band fixed. The same small-row-error and overlap arguments still hold uniformly, since only fixed distances changed. In F₁'−F₂' the higher odd powers have the opposite sign, giving +2Σ tr(K^j)+o(1); the constant term is again 1+o(1). The T term this time is 2[f_t(1)−f_t(2)]/n+O(1/n), whose integral over the full swap is zero. Thus

    liminf [n²/(4(n−3))] log[P(f)/P(sort bands 1,2 of f)] ≥ 31/15.

This proves a decreasing alternative for the constructed family, without a claim that one specified rule decreases every band permutation.

## The registered largest-unplaced H1 exchange also fails

Take the same initial parity-ramp permutation, but exchange its values at distances 1 and 2 before applying the test. Thus the new input b has b(1)=2, b(2)=n−1, b(3)=1, with the displayed unchanged formula at all larger distances. Put r=n−1,d=2; extend b by zero beyond the specified supports if a map on all naturals is needed. This meets all hypotheses of OMA.R_oeis_a085807_R1.H1: the larger-weight tail condition is vacuous and 2d<n.

Let b' sort b(2),b(3). Interpolate from b' to b. All estimates for T−B₀ are still uniform, since modifying finitely many complete bands by up to n changes their normalized absolute row sums by only O(1/n). The first power T on bands 2 and 3 now contributes

    2[b_t(2)−b_t(3)]/n+O(1/n)

to F₂'−F₃', where b_t(2),b_t(3) denote the interpolated values, not their derivatives. Indeed T_ij=(2/n²)v_i v_j b_t(d)−1/n on band d, and there are n−d terms. Its integral from t=0 to 1 vanishes up to O(1/n) by the linear exchange. The remaining higher odd powers and boundary term coincide with the previous calculation. Consequently

    liminf [n²/(4(n−2))] log[P(b')/P(b)] ≥ 1/15.                    (4)

This contradicts the stated H1 proposition for every sufficiently large even order. It does not contradict the original implication from H1 and H2 to the minimum statement, or the minimum statement itself.
