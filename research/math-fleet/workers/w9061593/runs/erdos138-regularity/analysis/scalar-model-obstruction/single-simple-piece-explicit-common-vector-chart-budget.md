# A single simple graph piece gives the fixed-power quantitative local model

For n≥2 write C=2^(2^(n+8)), S₀=2^(2^(n+6)) and T=2^(2^(n+9)). For every S⊂F_p^n of density d>0, every h≥2, and all sufficiently large p in terms of n,d, there are a true ordinary box B and D⊂S∩B with
\[
 \operatorname{side}(B)\ge p^{(d/16)^T}, \qquad |D|/|B|\ge(d/16)^T ,
\]
such that **every separately h-Freiman output on the original S**, of any vector dimension, is multiaffine in the original field coordinates on the common D. The exponent and density are the same fixed explicit power of d; neither involves the number of outputs. This is a consequence on paper of the single-piece lemma in Gowers and of the one-scalar two-width reduction, not a native verification of Gowers's complete proof.

## Which source statement is used

In Gowers, *A new proof of Szemerédi's theorem*, §16, the proof of Theorem 16.2 immediately AFTER Lemma 16.10 and BEFORE the final greedy removals states that a graph with the γ-product property having projection of size at least θp^n has a (γ,1)-multiply n-linear subset of size at least p^n/s(θ,γ,n−1). [Source, p.575–576](https://www.cs.umd.edu/users/gasarch/TOPICS/vdw/sz-thm-gowers-proof.pdf#page=111). We use the stated single-piece result; its internal induction remains an explicit formal dependency. The functions c,q,s are defined on p.567, with q=1/c. The conservative exponents above give s(θ,γ,n−1)≤(2/(θγ))^S₀ and c(σ,γ,n)≥(σγ)^C for the parameters used here.

This choice matters when auditing the final computation in the printed proof of Corollary 16.11. Directly substituting r=γ^(−2)s(θ,γ,n) into q(σ/r,γ,n)^r does not, uniformly as θ,γ approach zero, turn that bound into a fixed power of their reciprocals. For a positive-density single chart, take just one large simple piece before that last removal. The tolerance can then be much smaller, since only one chart is required, while the multiplicity exponent is exactly one. This is a source-level way to recover the concluding arithmetic from the preceding stated extraction; other internal estimates in §16 are separate dependencies.

## Quantitative argument in the genuine universal graph

Retain the notation of one-scalar-probe-for-all-vector-physical-charts.md. Fix x=d/16, let τ=x^S₀, and first use the uniform target a=(τ/8)^C. The earlier one-probe test may therefore use δ=a/5, larger-parent step bound 2p^(1−δ), and final side l=floor(p^(δ/(2n(2^n+1)))). Choose the scalar probe so the globally exceptional original sites occupy at most 2(2^n+1)p^(−δ/2) of the ambient volume. Choose p large enough that this is <τ/16, both physical rectification and final tiling each lose <τ/16, and l≥p^(δ/(3n(2^n+1))). All choices here, including the tolerances, are independent of the later choice of a simple graph piece.

For the scalar projection of the universal evaluation map the product property holds with γ=1/2. Apply the source single-piece extraction at θ=d/2. The resulting single-valued graph piece has projected density at least (d/8)^S₀ ≥ τ. On the whole prime box apply its (1/2,1)-multiple multilinearity with tolerance σ=τ/4. The global surviving graph has density at least 3τ/4, the partition width is at least p^a, and every cell has at most 1/a scalar options. All accumulated extra losses are <3τ/16. Selecting a final subbox gives surviving density at least τ/2, hence some scalar list element agrees on at least τa/2 of its sites. The one-probe interpolation certificate then lifts that entire class to the true universal vector, simultaneously for every original output.

Since 1/8≥x, one has a≥x^((S₀+1)C). Thus τa/2≥x^((S₀+1)C+S₀+1), and δ/(3n(2^n+1))≥x^((S₀+1)C+2n+5), using 16^(2n+5)≥15n(2^n+1). Both exponents on the right are at most T. Indeed log₂(S₀ C)=2^(n+6)+2^(n+8)=5·2^(n+6), whereas log₂ T=8·2^(n+6), leaving more than the stated linear and additive margins. This proves both advertised inequalities.

For a prescribed scalar *Fourier* selector with weight at least λ and actual domain density d, Lemma 14.2 independently supplies γ=min(1/2,λ), even without separate Freiman laws. With x=min(d,λ,1/2)/16 one has s(d/2,γ,n−1)≤x^(−2S₀); applying a single piece as above still gives fixed-power width and density at least x^T (with the same ample exponent margin). This last assertion concerns the originally prescribed scalar selector. For the simultaneous vector extension above the tested scalar composites genuinely inherit the Freiman laws, even when many directions are nonaffine.
