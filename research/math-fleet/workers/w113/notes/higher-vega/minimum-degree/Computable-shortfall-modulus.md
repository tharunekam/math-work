# A computable modulus for the mean-shortfall theorem

Take rational \(0\le b<10^{-5}\), \(0<\tau\le1\). The positive shortfall tolerance \(\eta(b,\tau)\) for deletion into \(C_5\) in [Below one third](Below-one-third.md) can be chosen by a terminating rational algorithm. This also makes the degree neighbourhood for the [sharp local-density interval](Mean-shortfall-local-density.md) computable. The enumeration below is very large; we give no evaluated numerical threshold for the general theorem.

For a graphon let \(\phi(W)\) be the infimum of the unordered incompatible edge integral in a random assignment of five colours. More precisely, minimize over measurable \(p_i(x)\ge0,\ \sum_i p_i(x)=1\), using independent conditional assignments at the two endpoints:
\[
  \phi(W)=\inf_p\frac12\sum_{(i,j)\ {\rm incompatible}}
       \int W(x,y)p_i(x)p_j(y)\,dx\,dy .
\]
The directed sum contains five same-colour and ten nonadjacent distinct-colour terms. For a finite weighted simple graph, \(\phi\) is precisely the minimum mass of edges that must be deleted to admit a five-cycle homomorphism. Indeed the objective depends only on the five average probabilities in each vertex fibre. Independent random choices for the original vertices realize that objective in expectation since every edge has distinct endpoints. The best deterministic choice costs no more.

The quantity \(\phi\) is refinement-invariant by conditional expectation and is \(15/2\)-Lipschitz in cut distance. For each fixed set of assignments the layer-cake representation of the factors bounds the change on each directed term by the cut norm. Infimize on a coupling and use refinement invariance. The same argument for \(\beta\) gives constant \(1/2\), and \(D(W)=\int(1/3-d_W)_+\) has constant one. Define the nonnegative penalty
\[
 J(W)=D(W)+(1/50-b-\beta(W))_++(\tau-\phi(W))_+ .
\]
It is \(9\)-Lipschitz in cut distance. Its minimum \(h\) over all zero-triangle-density graphons is strictly positive. The minimum exists by cut compactness and continuity. Zero would imply both \(D=0\) and \(\beta\ge1/50-b\), so the [graphon theorem](endpoint/Closed-degree-graphons.md) supplies a measurable five-cycle homomorphism. This gives \(\phi=0\), incompatible with the positive \(\tau\). In particular if \(D<h\) and \(\beta\ge1/50-b\), deletion cost is strictly below \(\tau\).

Let \(h_n\) be the least \(J\) among all labelled simple triangle-free graphs on \(n\) vertices with uniform weights. This is a finite rational computation. Enumerate graphs, discard any containing a triangle, compute \(D\) from the degree sequence, \(\phi\) by colourings, and \(\beta\) by subsets with at most one additional partial vertex. Fix \(m\ge1\) and \(n_m=2^{2m^2}\). Then
\[
                         h_{n_m}-198/m\ \le\ h\ \le\ h_{n_m}.
\]
For the left inequality sample \(n_m\) vertices and their independent dyads from a graphon attaining \(h\). Its sampled graph is triangle-free with probability one. Lovász's second sampling lemma for graphons gives positive probability of cut distance at most \(22/\sqrt{\log n_m}\le22/m\), using either binary or natural logarithms. Thus one finite competitor has penalty at most \(h+198/m\). The reverse inequality follows by inclusion of step graphons among all graphons. [Lovász, Large Networks and Graph Limits, Lemma 10.16](https://lovasz.web.elte.hu/bookxx/hombook-almost.final.pdf#page=177).

Compute \(h_{n_m}\) for successive integers \(m\), stopping the first time its rational value exceeds \(198/m\). This test terminates since \(h_{n_m}\ge h>0\). Half the positive rational difference is a certified choice of \(\eta(b,\tau)\). Alternatively choosing any \(m>198/\epsilon\) supplies a rational interval of length less than \(\epsilon\) for the canonical penalty \(h\), without first estimating \(h\). This distinguishes an algorithmic modulus from the numerical one-sided edit tolerance \(10^{-6}\), which requires no sampling. The argument does not suggest that the enumerations at the stopping scale are practical.

The [exact small-order replay](verify_shortfall_modulus.mjs) enumerates triangle-free graphs up to isomorphism by adjoining a vertex with an independent neighbourhood. It minimizes the finite penalty over every graph through order nine. The [recorded values](shortfall-modulus-finite.json) use `node verify_shortfall_modulus.mjs 9`. They are finite checks, independent of the large-scale stopping criterion.
