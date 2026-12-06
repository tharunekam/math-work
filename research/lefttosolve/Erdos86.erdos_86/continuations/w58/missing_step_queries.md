# Positive density requires transverse queries on every large collection of retained directions

Let \(f_i(x)\) indicate the \(i\)-edge at a uniform vertex of a square-free subgraph of \(Q_n\). Write \(p_i=\mathbb E f_i\). Give the directions nonnegative weights \(\pi_i\) of sum one, set \(p=\sum_i\pi_i p_i\), and let \(S=\sum_i\pi_i^2\). Draw a pair of directions independently. Write \(\Delta_{ij}\) for the fraction of their squares with exactly one retained edge or exactly two adjacent retained edges, setting \(\Delta_{ii}=0\), and put \(\delta=\sum_{ij}\pi_i\pi_j\Delta_{ij}\).

For every \(n\ge1\),
\[
                 \delta+S\ \ge\ p^9/32768.                         \tag{1}
\]
Consequently, if \(J\) has \(m\) directions with average retention at least \(p_0>0\), any collection of private randomized algorithms predicting the \(J\)-rows with average error \(e\) must spend at least
\[
            \frac{(p_0^9/32768-4e)m-1}{2}                         \tag{2}
\]
queries on average to bits **in \(J\)**. Each algorithm may know all bits outside \(J\) for free and may choose its queries adaptively. The algorithms, their depths and their error rates can differ across directions. Probability and expected cost use a uniform root, a uniform marked direction in \(J\), and algorithm randomness independent of the root. This applies at every fixed positive density, including densities below one half.

## Collision accounting

Use the rooted directed bipartite graph and the oriented three-retained by two-missing obstruction proved in [far_corner_bicliques.md](far_corner_bicliques.md). For each vertex, \(t_x\) is the \(\pi\)-mass of ordered pairs from a retained to a missing direction with both far sides occupied. If \(s_x\) is the retained mass and \(a\) the adjacent-two frequency with the same unnormalized ordered-pair sampling, the exact far-corner count is
\[
   \mathbb E t_x
      =\tfrac12(\mathbb E s_x^2-\sum_i\pi_i^2p_i)-a/8.
\]
The sum over five iid labels counts their three-by-two configurations. Its lower bound is \((\mathbb E t_x)^6/[p^3(1-p)^4]\) by the two Jensen steps and Hölder in the cited proof. Its upper bound is \(8\delta+4S\). There are three potentially coincident pairs on the retained shore and one on the missing shore. Each collision costs \(S\). For five distinct labels their order is uniform conditional on the unordered label set, even when the \(\pi_i\) differ. At most one of the ten retained/missing designations can succeed at the root. A successful five-face must contain an exceptional square. The 80-square union bound on this event costs at most \(80\delta\) before the factor \(1/10\). Keeping the distinctness indicator can only lower each of the 80 unconditional probabilities, since a uniformly sampled root remains uniform after flipping any selected subset of the other three coordinates. In dimensions below five the distinct-label contribution is zero.

If \(S\ge p^2/4\) or \(\delta\ge p^2/2\), (1) follows immediately. Otherwise \(\mathbb E t_x\ge(p^2-S)/2-\delta/8\ge p^2/4\). Thus \(8(\delta+S)\ge p^9/4096\). The case \(p=0\) is immediate; \(p=1\) can only occur with a single positive-weight direction, since two full directions give a full square.

## Influence, Fourier energy and adaptive algorithms

Define \(D_i f_j(x)=|f_j(x)-f_j(x+e_i)|\). The exact four-side count is
\[
 \mathbb E_x\sum_{ij}\pi_i\pi_j(1-f_i(x))D_i f_j(x)=\delta/2.   \tag{3}
\]
Indeed, half the ordered side choices of a singleton or adjacent-two square contribute, and every other square contributes zero. Setting \(i=j\) makes \(D_i f_i=0\).

Couple an algorithm at \(x\) and \(x+e_i\) by the same randomness. If it never queries \(i\) on \(x\), both transcripts and outputs agree. The two actual flags can then differ only if one output is wrong. For the \(j\)-row let \(e_j\) be its error and \(q_{ji}\) its probability of querying \(i\) at least once. Free information depending only on bits outside the support of \(\pi\) is permitted. Equations (1) and (3) give the weighted bound
\[
   p^9/32768\ \le\ S+2\sum_{ji}\pi_j\pi_iq_{ji}
                         +4\sum_j\pi_je_j.                       \tag{4}
\]
Uniform weights on \(J\) give (2). In particular if each high-retention row admits small error and cost, apply (2) to the entire set of such rows. For common upper bounds \(D,e\) on expected cost and error, at most \((2D+1)/(p_0^9/32768-4e)\) directions with \(p_i\ge p_0\) can have both properties when the denominator is positive. Global query counts imply the same bound. Revealing the exterior of a *larger* bank always gives less free information than revealing the exterior of the selected subset.

There is a Fourier consequence inside the prescribed bank. For \(X_j=2f_j-1\), Walsh characters are normalized on the uniform cube, so \(\sum_{T\ni i}\widehat X_j(T)^2=\mathbb E D_i f_j\). Writing \(d=p_0^9/32768\), (1) and (3) imply
\[
   \frac1m\sum_{j\in J}\sum_T\frac{|T\cap J|}{m}\widehat X_j(T)^2
                  \ \ge\ (d-1/m)/2 .
\]
For \(0\le b<1\), the mean spectral mass with \(|T\cap J|>bm\) is therefore at least \(((d-1/m)/2-b)_+/(1-b)\). This bound holds for any bank of average retention \(p_0\) or more. If each axis of a larger bank has \(p_i\ge p_0\), it holds on every one of its nonempty subsets as well.

## Simultaneous pair constraints

On directions with \(p_i\ge p_0\), the matrix with off-diagonal \(\Delta_{ij}\) and unit diagonal has quadratic form at least \(d(\sum_i w_i)^2\) for every nonnegative vector \(w\), by (1). The relative clique-count argument of [vacant_direction_cliques.md](vacant_direction_cliques.md) now applies verbatim. For every fixed \(r\), its weighted \(r\)-clique product moment is at least \(d^{\binom r2}\). For any \(0\le\eta<d\), a set with all off-diagonal \(\Delta_{ij}\le\eta\) has size at most \((1-\eta)/(d-\eta)\). The binomial Ramsey bound thus gives a polynomial-size subset of any growing bank on which **every** \(\Delta_{ij}>\eta\).

If the bank also has \(2p_i-1\ge\gamma>0\), first use the signed directional Gram proof to obtain a polynomial-size subset with \(v_{ij}-o_{ij}>\theta\), for any fixed \(0\le\theta<\gamma^2\). Here \(v_{ij}\) and \(o_{ij}\) are the empty and parallel-two frequencies. Applying the preceding bound within this subset retains polynomial size, with both pair conditions holding throughout. Moreover \(f_{3,ij}-f_{1,ij}=2p_i+2p_j-2+2v_{ij}\) implies every such pair also has \(f_{3,ij}>2\gamma+2\theta\). Each statement concerns frequencies on a specified pair of directions, averaged across its parallel geometric squares.

The exact replay uses every square-free three-cube and a reproducible four-cube sample. It checks the weighted four-side identity, the collision-corrected far-corner equality, the weighted finite floor, and the query coupling with exterior bits free and row-specific adaptive transcripts. The five-axis theorem used in (1) has an independent exact replay in the preceding far-corner note.

## Counting probes on missing and retained directions separately

The unmasked query consequence also has an elementary retained-wedge argument. The far-corner result gives additional information about the **status of each queried direction at the input vertex**. The algorithm's oracle still returns just the coordinate bit \(x_i\). Edge status is used to account for the cost after the run.

For \(c\in\{0,1\}\), put \(T_c=\mathbb E_{x,i,j}1[f_i(x)=c]D_i f_j(x)\), with iid \(\pi\)-axes. Then
\[
 T_0=\delta/2,\qquad
 2T_1\ge\mathbb E s_x^2-\sum_i\pi_i^2p_i\ge p^2-S .
\]
For the second inequality, whenever \(i\ne j\) are retained at \(x\), square-freeness forces at least one of \(D_i f_j,D_j f_i\) to be one. Thus even the unweighted total influence and its bank Fourier consequence admit \(p_0^2\) in place of \(p_0^9/32768\) using just the retained directions.

Let \(Q_c\) be the probability, over the same sample and the private randomness of row \(j\)'s algorithm, that \(f_i(x)=c\) and the algorithm queries \(i\) at least once. If \(e_j(x)\) is the error probability on that input, then
\[
  T_c\le Q_c +2\mathbb E_{x,j}\big[e_j(x)\sum_i\pi_i1[f_i(x)=c]\big] .
\]
This follows from coupling the runs at \(x,x+e_i\); \(f_i\) has the same value at these two points. For uniform weights on \(m\) axes, at average error \(e\) the expected number of distinct queries with **missing** incident edges is at least \(((p^9/32768-4e)m-1)/2\), and the analogous **retained** count is at least \(((p^2-4e)m-1)/2\). Both charges apply to the same algorithm. Free knowledge of all exterior bits is allowed in both.

### Quantum coordinate queries

The same two charges remain linear under bounded-error quantum queries. At each query, let \(P_i\) project onto the query register addressing coordinate \(i\), and let \(\psi_{j,x}^t\) be the normalized purified state before this query. The total query mass charged to status \(c\), in the normalization of the directional law, is
\[
 C_c=\mathbb E_{x,j}\sum_{t,i}\pi_i1[f_i(x)=c]\|P_i\psi_{j,x}^t\|^2 .
\]
Allow gates depending on the exterior of the bank, and a dummy address for idle steps. For worst-case prediction error \(e<1/2\),
\[
         2C_c\ \ge\ (1-2\sqrt{e(1-e)})T_c .                     \tag{5}
\]
For average error \(\bar e\), the right side can instead be \(T_c-2\sqrt{T_c\bar e}\). With uniform weights, \(mC_c\) is the expected total amount of querying the coordinates of status \(c\). Thus a single bounded-error readout scheme must spend linear query mass on both statuses whenever \(p\) is bounded below. In particular the worst-case-error statement applies directly to the standard \(1/3\) threshold.

To prove (5), average the real inner product of the algorithm states at \(x,x+e_i\), weighted by \(1[f_i(x)=c]D_i f_j(x)\) and by the two axis probabilities. The initial potential is \(T_c\), since exterior advice agrees. Input-independent unitaries preserve every inner product. The two bit oracles differ only on address \(i\), by an operator of norm at most two. The change in each summand is bounded by \(2\|P_i\psi_{j,x}^t\|\|P_i\psi_{j,x+e_i}^t\|\). Arithmetic-geometric mean, invariance of the edge weight under \(x\mapsto x+e_i\), and dropping \(D_i f_j\le1\) bound the total absolute change by \(2C_c\). Finally two inputs with opposite correct outputs and individual errors at most \(e\) have final absolute overlap at most \(2\sqrt{e(1-e)}\), by Cauchy on the two measurement subspaces. In the average-error case the overlap is at most \(\sqrt{e_j(x)}+\sqrt{e_j(x+e_i)}\); symmetry and weighted Cauchy give total at most \(2\sqrt{T_c\bar e}\). The argument also applies to mixed algorithms by purification. More generally, squaring query amplitudes gives the usual unmasked polynomial-method formulation, since \(T\) queries yield acceptance probability of multilinear degree at most \(2T\) on each exterior fiber. [Beals, Buhrman, Cleve, Mosca and de Wolf, *Quantum Lower Bounds by Polynomials*](https://arxiv.org/abs/quant-ph/9802049).

The replay additionally uses two genuine phase queries, real four-address Walsh unitaries and two-outcome measurements on three- and four-cubes. It checks both color-specific progress changes, the final average-error overlap inequality, both classical weighted charges, and the retained-wedge count with integer arithmetic.

### Free information constant along the charged edges

For either fixed status \(c\), enlarge the freely available information at \(x\) to include the entire connected-component label of \(x\) in the graph formed by the \(c\)-status edges along the bank directions. This label can be particular to the input graph and the bank. More generally the \(j\)th algorithm can receive any advice having the same value at the two ends of each charged edge on which \(D_i f_j=1\). The \(c\)-specific classical and quantum inequalities above still hold. Their coupling and initial-state arguments compare only these endpoint pairs. When the two statuses are tested with different side information the resulting bounds refer to the corresponding two models.

For instance, approximate all bank rows by arbitrary functions of their missing-edge connected components, with all exterior coordinates known. No paid query is then used. If \(M\) is the size of the bank, its average row error is at least \((p^9/32768-1/M)/4\). Using the retained components instead gives \((p^2-1/M)/4\). One can also phrase this without algorithms. Majority labels are the optimal componentwise predictors, and the four-side count lower-bounds their mean minority mass. Thus the positive-density obstruction persists under free access to a geometric partition of the input rather than just to exterior bits.
