# Rank and edit cutoffs with the exact number of pivot vertices

Let (R_k) be the two-colour diagonal Ramsey number. A maximum-order avoiding graph has (N=R_k-1) vertices. Suppose an arbitrary-field matrix has rank (r), and let (e) count unordered pairs on which at least one orientation differs from the graph's (0,1) adjacency. Diagonal entries are arbitrary. Earlier finite graph results give (N≤r+(k-1)2^r) for an exact fit and (N^2≤(r+(k-1)2^r)(2e+N)) for an approximate fit.

For rank at most (t) the exact order cutoff is (t+(k-1)2^t+1). For a rank/error split (r+s≤t), the maximum of (2^s(r+(k-1)2^r)) is exactly ((k-1)2^t+⌊2^t/2⌋). The inequality (2r≤2^r) gives the upper bound, and (r=1,s=t-1) attains it when (t>0). At (t=0) use (r=s=0).

Apply Joel Spencer's symmetric local-lemma sufficient condition to these two orders. For every even (k=216,218,…,244), the rank cutoff satisfies the condition with the larger multiplier (11/4) in place of (e=\exp(1)). For every even (k=230,232,…,244), so does the robust cutoff. The previously staged dyadic theorem covers the remaining odd and larger (k). Thus the proposed global statements give rank at least (⌊k/2⌋) for every (k≥216), and (N2^s<2e+N) for every (r+s<⌊k/2⌋) at (k≥230). These integer cutoffs distinguish the critical graph statement from the sufficient probabilistic test. Earlier cases can require different graph arguments.

The accompanying finite census tests every (2≤k≤247) using the strict rational brackets (27/10<\exp(1)<11/4). Each row is [clique order, largest passing t, floor(k/2)−1−largest passing t], with −1 denoting an empty set of passing nonnegative exponents. The two predecessor tests at (k=214) and (228) establish the boundary of these sufficient criteria. The Lean files are pending a strict pinned compiler replay. The Erdős 77 limit remains open.

Spencer, Joel. “Asymptotic lower bounds for Ramsey functions.” Discrete Mathematics 20 (1977), 69–76. DOI 10.1016/0012-365X(77)90044-9.
