# Fixed perturbations of a complete matrix of old gaps

Let $E_j$ be a sequence of ordinary integer $B_3$ sets of cardinality $n_j\to\infty$ in intervals of length $L_j\le Dn_j^3$. Fix any sufficiently large constant integer $H=H(D)$ or any larger constant. There are an infinite subsequence, a fixed set of nonzero offsets $J\subset[-H,H]$ with $|J|\gg_D H$, and constants $\sigma,\delta,\beta>0$ independent of $j$ (with $\beta$ allowed to depend on $H$) such that the following holds.

At least $\beta n_j^2$ ordered pairs of old vertices $(u,v)$ satisfy the following requirement **simultaneously for every $d\in J$**. At the exact integer shift
\[
                           (u-v)+d
\]
there are at least $\delta n_j$ pairwise vertex-disjoint four-element rows $p_1+p_2-q_1-q_2=(u-v)+d$. In each row the four inputs and two endpoints $u,v$ are all pairwise more than $\sigma L_j$ apart. At the unperturbed shift $u-v$ there is no four-distinct proper row by $B_3$.

In particular there are disjoint lists of endpoints $\{u_1,\ldots,u_k\},\{v_1,\ldots,v_k\}$ of length $k\gg_{D,H}\log n_j$ with this property on the **entire $k$-by-$k$ matrix**, for every $d\in J$. One can allocate $\gg_{D,H} n_j/k^2$ rows to every matrix entry for every $d$, with all the allocated four-element supporting sets disjoint from one another and from every chosen endpoint. No claim of macroscopic distance between different rows is needed for this disjointness.

## From six-vertex shifts to many four-vertex rows

Apply the separated triple comparison of [MicroscopicFixedDefectWitnesses.md](MicroscopicFixedDefectWitnesses.md) to $T=[0,H]\cap\mathbb Z$ and the full cloud $S=E_j$. Write $p=H+1$. For all large $j$, at least $n_j^3p/(10D)$ ordered pairs of triples have their six vertices pairwise $\sigma L_j$-separated and total discrepancy $d\in[-H,H]\setminus\{0\}$. The constant $\sigma>0$ can be chosen depending only on $D$ since $|T-T|/p<2$.

Label the positive triple $(v,p_1,p_2)$ and the negative triple $(u,q_1,q_2)$. Let $W(u,v,d)$ count the corresponding rows with ordered internal pairs. At fixed endpoints and shift this is at most $2n_j$: the positive pairs of proper unordered four-rows are disjoint, giving at most $n_j/2$ unordered rows, each with four orderings. If $W(u,v,d)\ge n_j/(100D)$, there is a matching of at least $n_j/(3200D)$ disjoint supporting four-sets. Indeed, after forgetting the four orderings, every vertex occurs in at most two rows (once on each orientation). The sum of the four entries and the shift specifies the positive pair and then the row by pair uniqueness, so further hidden multiplicities do not arise. A greedy disjoint matching costs at most a factor of eight.

Over the at most $2pn_j^2$ possible $(u,v,d)$ indices, those below this threshold contribute at most $n_j^3p/(50D)$. Hence at least $p n_j^2/(25D)$ triples of indices reach the threshold. At least $n_j^2/(100D)$ endpoint pairs consequently reach it for at least $p/(100D)$ distinct nonzero offsets; the pairs below that secondary threshold together give at most $p n_j^2/(100D)$ hits, and any remaining pair has at most $2p$ hits. For each retained pair choose a subset of $\lceil p/(100D)\rceil$ good offsets. There are at most $2^{2p}$ choices, so one subset $J_j$ works for at least $\beta n_j^2$ pairs with $\beta=(100D\,2^{2p})^{-1}$. Since $H$ is fixed, a further infinite subsequence has $J_j=J$ fixed. The associated bipartite graphs consist of the good ordered endpoint pairs.

## Large common-neighbor arrays

In a bipartite graph on $n$ vertices in each part with at least $\beta n^2$ edges, at least $\beta n/2$ right vertices have degree at least $\beta n/2$. Choose $k$ distinct left vertices uniformly. For $k\le\beta n/4$, a specified such right vertex is adjacent to all of them with probability at least $(\beta/4)^k$. Thus some $k$ left vertices have at least $(\beta n/2)(\beta/4)^k$ common neighbors. For example $k=\lfloor\log n/(3\log(4/\beta))\rfloor$ gives far more than $k$ for large $n$. Choose $k$ neighbors as the right endpoints. The two endpoint sets are disjoint because the graph contains no loops, and each cross gap is physically macroscopic. The unperturbed signed gaps are pairwise distinct by $B_2$.

For each of the $k^2|J|$ labeled requirements retain its pre-existing $\delta n$ disjoint rows. Greedily allocate $\lfloor\delta n/(10k^2|J|)\rfloor$ new rows per requirement. Removing all $2k$ endpoints costs at most $2k$ rows of that requirement. Every vertex used earlier spoils at most one further row in its own matching. Total earlier cost is less than $4\delta n/10$, so this allocation succeeds for large $n$. The exact matrix shifts need only be distinct within a fixed offset; the allocation works whether or not shifts at different offsets coincide.

The matrix gives simultaneous heavy true four-term correlation a bounded integer distance away from many old forbidden shifts. The distinguished endpoints vary with the growing clouds. The result does not place a proper four-row at any unperturbed old gap.
