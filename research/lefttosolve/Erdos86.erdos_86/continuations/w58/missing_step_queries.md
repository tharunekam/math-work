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
