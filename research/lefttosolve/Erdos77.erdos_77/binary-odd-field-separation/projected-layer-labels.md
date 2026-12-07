# One shared binary label space for layer interiors and connectors

The path construction in the preceding note can attain binary rank at most $2bs$ with the same large-graph exponent. In its sparse version $b(s-1)<k$, so this sharpens the estimate to $2k+O(b)$. For any fixed $0<\theta\le1$, the same method gives rank at most $2\theta k+O(b)$ (take $m=\lfloor\theta s\rfloor$) and
$$\log_2 n=(\theta-\theta^2/2)k/b+O_{b,\theta}(\log k)$$
for fixed $b$. In every odd field, and in characteristic zero, every fit still has rank at least $(1-1/b)n$.

## Lifting an entire punctured cube without deletion

Let $1\le m\le s$ and write $D=\binom{s-m}{2}$. Choose $d$ maximal such that
$$t=2^d-1\le {s\over 3e}\,2^{s/2-D/s}.$$
For fixed positive $m/s\to\theta$ bounded away from zero, $d\le2m$ and $t$ grows exponentially. In the precise additive-error formula above take $m=\lfloor\theta s\rfloor$. Inside $\mathbb F_2^{2m}$ fix the projection $P$ onto its first $d$ coordinates. For each distinct nonzero $y\in\mathbb F_2^d$ choose one uniform independent lift $z_y$ in its fiber. Use the symplectic bit $z_y^\mathsf{T}Bz_{y'}$ to color each within-layer pair.

When a uniformly random ordered list of distinct $s$ labels $y$ is selected, the joint law of their lifts equals the joint law of $s$ independent uniform ambient vectors conditional on their projections being nonzero and pairwise distinct. The conditioning event has probability at least $1-s(s+1)/2^{d+1}=1-o(1)$ by the union bound. Thus the average over $s$-sets of the bad Gram probability is at most $(1+o(1))C2^{-\binom s2+D}$ by the red and blue symplectic counts in the main paper. The expectation of the total number of bad $s$-sets is at most
$$ (1+o(1)) C \binom ts\,2^{-\binom s2+D}
   \le (1+o(1)) C (\sqrt2/3)^s.$$
The last inequality uses $s!\ge(s/e)^s$. For large $s$ there is a lift with zero bad sets. Every nonzero projection label remains present; no vertex deletion is required. The probabilistic symplectic Ramsey method is the classical binary construction credited in the main paper. The conditioning is the step enforcing full projection coverage.

## A common factor for the whole binary adjacency matrix

Let $Z$ be the $t$-by-$2m$ matrix whose rows are the chosen lifts. The within-layer block is $ZBZ^\mathsf{T}$, and the Boolean dot-product connector is $ZP^\mathsf{T}PZ^\mathsf{T}$ because $Pz_y=y$. Put one copy of $Z$ on each diagonal block of a rectangular matrix $L$. With $B$ on its middle diagonal and $P^\mathsf{T}P$ at the two neighboring block positions of a $2bm$-square matrix $C$, the actual sparse-path adjacency is $LCL^\mathsf{T}$ in the binary field. Its rank is therefore at most $2bm$. In a denser fixed template, the nonconsecutive constant blocks cost at most another $b$. The universal shifted minor over all the other fields is exactly as before: its diagonal bands still run over every nonzero binary projection vector.

Thus, with $b=\lfloor\log_2 k\rfloor$ and $m=s$, the sparse path has binary rank $\le2k+O(\log k)$, odd-field fitting rank fraction tending to one, and order $2^{(1+o(1))k/(2\log_2 k)}$. For fixed large $b$ one can trade a smaller binary rank for the stated lower exponential rate by decreasing $\theta$. This gives attainable parameter triples, without a claim that the maximum possible graph order or minimum rank is attained.
