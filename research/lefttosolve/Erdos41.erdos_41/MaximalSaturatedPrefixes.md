# Maximal completions with recurrent saturated intervals

The block and interval notation is that of [AppendableSaturatedMomentBlocks.md](AppendableSaturatedMomentBlocks.md). All $B_3$ tests here include repeated summands. A six-distinct witness for $y$ is an equality $y+b_1+b_2=b_3+b_4+b_5$ in six distinct integers.

## Only constantly many additional vertices fit

For any $B_3$ extension $S\supseteq B_q$, even with unrestricted vertices outside the interval,
\[
              q\le |S\cap W_q|\le q+25{,}326 .
\]
After fewer than $\kappa q$ arbitrary deletions from $B_q$, the same upper bound holds for every $B_3$ extension. Nevertheless at least $215q$ distinct sites individually admit a $B_3$ extension of the undeleted block by one vertex.

Indeed every surviving extension point in $W_q$ must have a residue vector on the moment curve. Partition the extension points in the interval by their curve residue $v(x)$, with occupancies $k_x$. A pair from the same fiber differs by
\[
               q(uM^2+vM+w),\qquad u,v,w\in[-18,18]\cap\mathbb Z .
\]
There are at most $(37^3-1)/2=25{,}326$ nonzero absolute differences of this form. Each is used by at most one unordered pair in all of $S$; equality of positive differences would imply a repeated two-sum, contradicting $B_2$. Hence $\sum_x\binom{k_x}{2}\le25{,}326$, which bounds the number of points beyond the first in each occupied fiber.

To prove individual addability, restrict the three digits to $[0,6q)$ and retain residue vectors $v(x)$. This gives $6^3q$ sites, of which $q$ are the original vertices. Add any one of the others, called $y$ in the fiber of $b(x)$. Three digit sums remain below $M$, so equality of triples identifies their residue multisets. All fibers except $x$ have a single representative. The residual ordinary equality is $k(y-b(x))=0$ for the signed difference $k$ in occurrences of $y$, hence $k=0$. The enlarged set is $B_3$.

Thus the interval has linearly many individual opportunities while the number of simultaneously available additions stays bounded independently of $q$. In a larger extension, collisions involving vertices outside the interval can further reduce individual addability.

## Placing a prescribed obstruction above a threshold

Let $F$ be a finite $B_3$ set of nonnegative integers, let $y\ge0$ be absent from $F$, and fix any height threshold $H$. There exist five distinct new integers above $H$ for which $F$ together with the new vertices is $B_3$ and the new vertices supply a six-distinct witness for $y$.

Use four independent integer variables $t_1,\ldots,t_4$ and put
\[
 t_5=t_1+t_2+t_3-t_4-y .
\]
Consider any offending equality of two three-multisets from $F$ and these five labeled variables. Let $c_i$ be the signed difference in occurrences of variable $t_i$. On substitution its linear part vanishes precisely if $(c_1,\ldots,c_5)=k(1,1,1,-1,-1)$. If $k=0$ the new multisets agree and the old multisets agree by $B_3$ and padding. If $k\ne0$, limited triple length forces $|k|=1$; the only available slot is on the side of the two negative new vertices, and its old occupant would have to equal $y$. This is impossible. Consequently each actual unwanted equality either is impossible or lies on a proper affine hyperplane. Equalities between two formal vertices, or with any member of $F$ or $y$, are covered by further proper hyperplanes. Take $t_1,\ldots,t_4$ in a large integer box around a common positive height, with $t_5$ close to twice that height. A finite union of proper affine hyperplanes cannot exhaust all such choices.

More quantitatively, for $n=|F|$ there are at most $C(n+1)^5$ forbidden proper hyperplanes for an absolute $C$. Each unwanted triple equality must use at least one new occurrence, and choosing it, the remaining at most five old entries, the other new labels and multiplicities gives this count. The further coincidence exclusions are $O(n+1)$. In a side-$K$ integer box each proper affine hyperplane contains at most $K^3$ points, since one coordinate is determined by the other three. Choose $K>C(n+1)^5$; for integers $t_i\in [T+1,T+K]$, $1\le i\le4$, the fifth vertex lies between $2T-K-y$ and $2T+3K-y$. If $T\ge 4K+2y+H+2$, all five vertices are in $(H,3T]$. The forbidden hyperplane count is independent of the magnitudes of $F$.

In particular all missing targets up to $N$ can receive disjoint witnesses in a **single distant interval** above $N$ and above the previous maximum. For each target take $F$ augmented by the earlier choices. The cardinality throughout is at most $n+5(N+1)$, so one may use a common $K$ and a common $T=O(1+\max F+N+(n+N+1)^5)$. At most $5(N+1)$ vertices suffice. The finitely many previous choices need not be below $T$ during this within-interval induction; explicit coincidence exclusions and the hyperplane argument apply unchanged.

## A maximal infinite set with prescribed prefix

There exists, for every finite initial $B_3$ set, an infinite $B_3$ extension $A$ such that

* $\liminf A(N)/N^{1/3}=0$ and $\limsup A(N)/N^{1/3}>0$;
* infinitely many translated length-$(19q)^3$ intervals each contain between $q$ and $q+25{,}326$ points of $A$ and have the linear disjoint-witness guarantee at every unlisted site;
* every $y\in\mathbb N\setminus A$ has infinitely many pairwise vertex-disjoint, six-distinct witnesses in $A$.

To construct it, at stage $k$ choose an increasing $N_k>\max F$ so large that $|F|/N_k^{1/3}<1/k$. Protect every missing integer up to $N_k$ by the preceding lemma, placing all new witnesses above $N_k$. Then append an entire translated saturated block with prime much larger than the maximum so far and the previous block sizes. Use this union as the next finite prefix. Future additions exceed $N_k$, establishing the claimed liminf. The block endpoints have normalized count bounded below by an absolute positive constant. Each external $y$ is handled at every sufficiently late stage, by globally disjoint groups of new vertices, even if it was blocked at an earlier stage. The near-exact interval counts follow from the first section.

In consequence $A$ is its own unique inclusion-maximal completion from every cofinite subset, both for $B_3$ and for the weaker condition forbidding equal triples of six distinct entries. Indeed any finite deletion leaves an intact witness for each external integer. Any further admissible integer must therefore come from $A$ itself, and the deleted elements can all be restored together. The large gaps imposed on $N_k$ continue to give zero lower normalized density.

## Fully explicit placement in one step

There is also a deterministic version of the remote five-vertex lemma. For missing $y$ and $F$ with maximum $H$, choose an integer radix $R>6(H+y+1)$ and set
\[
   b_1=R^4,\quad b_2=R^3,\quad b_3=R^2,\quad b_4=R,\quad
   b_5=R^4+R^3+R^2-R-y .
\]
Increase $R$ to exceed any additional requested height. All five vertices are distinct above $H$, and the required signed sum equals $y$. For a putative triple collision write $c_i$ for differences of new multiplicities and $z$ for the old signed sum minus $c_5 y$. On inserting the powers this is the exact radix equation with constant digit $z$ and four coefficients $c_4-c_5$, $c_3+c_5$, $c_2+c_5$, $c_1+c_5$ in ascending order. The first digit has magnitude at most $3H+3y$, and each other digit has magnitude at most 6. Divisibility by $R$ first forces the constant to vanish. Iterating forces all coefficients to vanish. Now the counts are a multiple of $(1,1,1,-1,-1)$, and the same spare-slot argument applies. This formula provides a closed one-target construction; the hyperplane count gives the stronger shared-height bound for whole batches.
