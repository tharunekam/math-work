# Dyadic center blocks from the adjacent-black nonlinear source

The Boolean polynomial of Rule 30 splits as F(x)_j = x_(j−1) ⊕ x_j ⊕ x_(j+1) ⊕ (x_j x_(j+1)). Write n=2^k and let D_0(t,j)=x_t(j)x_t(j+1). Recursively put

    D_(k+1)(t,j) = D_k(t+n,j) ⊕ D_k(t,j−n) ⊕ D_k(t,j) ⊕ D_k(t,j+n).

For every initial state and every t,j,

    x_(t+2^k)(j) = x_t(j−2^k) ⊕ x_t(j) ⊕ x_t(j+2^k) ⊕ D_k(t,j).

Two applications of the depth-k identity cancel both intermediate offsets in characteristic two. Three center terms leave one. The new gate uses only earlier adjacent-black products at its leaves. This decomposition isolates the specific nonlinear term while retaining its signed effect. For the single-black initial state and t<2^k the two outer bits are outside the initial light cone. Writing c(t)=x_t(0), this gives c(t+2^k)=c(t) ⊕ D_k(t,0).

Use σ(1)=1, σ(0)=−1 and S(N)=Σ_(t<N)σ(c(t)). For r≤2^k define A_k(r)=Σ_(t<r)σ(c(t))(−1)^D_k(t,0). Then S(2^k+r)=S(2^k)+A_k(r) exactly. In particular the registered density claim is equivalent to

    max_(0≤r≤2^k) |A_k(r)| / 2^k → 0.

If S(N)=o(N), subtract S(2^k) from all the indicated prefixes to obtain the maximum estimate uniformly. Conversely write S(2^k)=S(1)+Σ_(j<k)A_j(2^j). Given ε>0, the finitely many early terms contribute a fixed constant, and the remaining geometric tail is bounded by ε2^k. Use the exact prefix identity for every N between 2^k and 2^(k+1). The pending analytic estimate is cancellation between the lower-half center sign and this explicit higher-order parity of 11-motifs. No estimate is inferred simply by rewriting the discrepancy. Previous W383 temporal work separately gives a single-characteristic OR parity, an adjacent-even/odd pairing and a short positive-lag autocorrelation criterion.

The independent packed integer verifier computes the whole spacetime from the registered recurrence and constructs each D_k using only adjacent products and the displayed four-child recurrence. It compared 213,007 full spatial rows for all valid times through 16,384 at every dyadic depth 0 through 13. The first 16,384 center sites contain 8,277 black and 8,107 white cells. The upper half [8192,16384) has 4,173 black; its largest absolute signed-prefix sum is 183. Exact small-scale counts and all four joint classes of c(t) and D_k(t,0) are recorded for every depth. This finite evidence is a separate numerical replay. DyadicAnd.lean supplies the proof for arbitrary times and sites and the exact signed-block sum for the registered initial condition; its strict pinned workflow is separate.
