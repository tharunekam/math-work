# Exact physical exchanges with a quadratic number of copies

Set $a_n=\mathbb E|\epsilon_1+\cdots+\epsilon_n|/n$ for independent fair signs. A square is covered if it has at least one retained edge. For every input graph of density exactly one half on $Q_n$, there are $O(n^2)$ isometric copies whose physical edge multiplicities can be reassigned exactly into covered square-free children. The construction also works throughout $|2p-1|\le(1-\delta)a_n$, with $O_\delta(n^2)$ copies. Each child's own density satisfies $|2p_{\rm child}-1|\le1/\sqrt n$. Individual direction counts need not agree across children. The input may be any graph on the cube edges.

There is a directional version using only translations. Let $\mathcal C_n$ be the convex hull in $\mathbb R^n$ of the vectors $\beta_i=2p_i-1$ of covered square-free graphs. Suppose the input directional signed means $b$ satisfy, for a fixed $0<\rho\le1$,
$$
 b\in (1-\rho)\mathcal C_n+(\rho a_n/4)[-1,1]^n .
 \tag{1}
$$
Then $O_\rho(n^2)$ translated inputs suffice. Total edge multiplicity is preserved at every host edge in both statements. The uniform target at global half density needs random axis permutations when the input's individual directions have unequal densities.

## Prescribing the mean on each physical edge

Fix a signing $\sigma_{xy}$ of the cube with product $-1$ on all squares, for instance prefix parity, and any prescribed array $|m_{xy}|\le a_n$. Give each even vertex $x$ an independent fair sign $\epsilon_x$. For each edge $xy$, where $y$ is odd, take an independent sign $\zeta_{yx}$ with mean $\sigma_{xy}m_{xy}/a_n$. At $y$ choose $d_y$ as the majority sign of the $n$ inputs $\zeta_{yx}\epsilon_x$, using independent fair choices at ties. Retain positive edges of the signing
$$
 X_{xy}=\sigma_{xy}\epsilon_x d_y .
$$
Every square has odd size. By symmetry, a fair majority sign including tie randomization has mean zero and its correlation with each of its $n$ input signs is $a_n$. Conditional on the incident $\zeta$ values the majority inputs are fair and independent. Hence $\mathbb E X_{xy}=m_{xy}$.

Each fixed vertex has uniformly controlled covariances. At an odd root, two distinct incident signs have product of expectation zero, since $d_y^2=1$ and the even signs are independent. At an even root $x$ with distinct odd neighbors $y,z$, let $x'$ be their other common neighbor. Conditional on $\epsilon_x,\epsilon_{x'}$, the random inputs defining $d_y,d_z$ are independent between those two majorities. In the conditional expectation of $d_y$ the only nonzero coefficients involving just these two even signs are its singleton coefficients. The constant and the two-variable coefficient vanish by simultaneous sign reversal. Therefore
$$
 \mathbb E(d_y\mid\epsilon_x,\epsilon_{x'})
 =\sigma_{xy}m_{xy}\epsilon_x+\sigma_{x'y}m_{x'y}\epsilon_{x'} .
$$
Multiplication and the negative sign around the square give
$$
 \mathbb E X_{xy}X_{xz}=m_{xy}m_{xz}-m_{x'y}m_{x'z}.
$$
On either shore each off-diagonal covariance has magnitude at most $a_n^2\le1/n$. For every $x$ and coefficients $t_i\in\{-1,1\}$, the variance of $\sum_i t_i X_{x,i}$ is at most $2n$.

## Integer loads

First take $q$ independently relabelled copies of the input. Write $c_e$ for their physical edge counts, and $\hat b_e=2c_e/q-1$. In the directional statement the relabellings are uniform translations, so $\mathbb E\hat b_e=b_i$ for $e$ in direction $i$. The elementary moment bound $\sqrt{n/3}\le \mathbb E|\sum_i\epsilon_i|\le\sqrt n$ follows from the second and fourth moments. Thus Hoeffding's inequality and a union bound on $n2^{n-1}$ edges ensure that $\max_{e\parallel i}|\hat b_e-b_i|\le\rho a_n/8$ simultaneously in all directions for sufficiently large $q=C_\rho n^2$. The same bound holds about the scalar $2p-1$ when using full uniform isometries.

Under (1), choose $\beta\in\mathcal C_n$ with $\|b-(1-\rho)\beta\|_\infty\le\rho a_n/4$. Use $j=\lfloor(1-\rho)q\rfloor$ independent covered templates of mean $\beta$, sampled from its defining mixture and then uniformly translated. Reserve an even $k=2\lfloor\rho q/4\rfloor$ of the other slots, half for full transverse parity and half for its complement. In each of the remaining $q-j-k$ slots independently use the majority construction with the physical mean array
$$
 m_e=\frac{q\hat b_e-j\beta_i}{q-j-k}.
$$
For sufficiently large $C_\rho$, (1) and the uniform sampling error give $|m_e|\le a_n$. The expected total signed edge load is exactly $q\hat b_e$.

For each uniformly translated covered template, the incident signed Gram matrix has diagonal one and off-diagonal $G_{ij}=-V^{\rm opp}_{ij}$, where $V^{\rm opp}_{ij}$ is the fraction of $ij$-squares with exactly two opposite occupied edges. To see this, average the incident sign product over the four roots of each square. Positive semidefiniteness implies $\sum_{i\ne j}|G_{ij}|\le n$ by testing the all-ones vector. The same assertions hold for mixtures. Hence $\mathbb E(\sum_i t_iX_{x,i})^2\le2n$ for every sign vector $t$. This bound applied to all ones also proves the asserted density bound on every covered child.

Conditional on the actual original counts $c_e$, all the sampled templates are independent, each with variance at most $2n$ for its signed incident sums. Let $C'_e$ be the provisional total count including the reserved templates. For each root and sign vector, Bernstein's inequality gives
$$
 \Pr\left(\sum_{e\ni x} t_e(C'_e-c_e)> k/2\right)
 \le \exp[-c_\rho q/n] .
$$
Indeed the centered contribution from one sampled template is bounded by $n$ in absolute value and has variance at most $n/2$ in the occupied-bit normalization. Taking a union over the $4^n$ choices shows that $\sum_{e\ni x}|C'_e-c_e|\le k/2$ for every $x$ is attainable.

Use only the $k$ reserved parity slots for corrections. Add each surplus required over $C'_e$ in the half originally omitting that edge, and delete each deficit in the retaining half. The two addition and two deletion multigraphs are bipartite, each of maximum degree at most $k/2$. A proper $k/2$-edge coloring distributes each collection as matchings. The original parity-template squares have two adjacent retained and two adjacent absent edges, so one addition matching and one deletion matching preserve coverage and square-freeness. This gives the required integer loads on every edge. The sources and outputs may therefore be identified by a separate physical slot permutation at every edge.

For the global-density statement simply use isometries, omit the first $j$ slots entirely, and reserve an even $k$ within two of $\delta q/2$. Take the initial sampling tolerance $\delta a_n/4$. The remaining adaptive odd templates can then match $q\hat b_e/(q-k)$ within their allowed $a_n$ bound. The same concentration and matching correction apply. In particular the elementary constant in the density window tends to $1/\sqrt{2\pi}$ in the usual $\sqrt n(p-1/2)$ normalization.

These are integer physical exchange bounds for covered children. They do not decide whether unrestricted density-maximizing sequences have vanishing vacancy. The signed-majority construction and its shared-neighbor formula are checked separately in the replay.
