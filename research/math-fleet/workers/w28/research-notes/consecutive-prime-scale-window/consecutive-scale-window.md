# A full-rank bound from the sizes of consecutive selected primes

Let \(R_n=\phi(n)/n\), and let \(X=\prod_p(1-1/p)^{B_p}\) with independent \(\Pr(B_p=1)=1/p\). Fix \(x\) in a compact subinterval of \((0,1)\), \(D>0\), \(L=\log H\). List **all** selected primes \(p_1<\cdots<p_k\le H\), set \(\alpha_i=(\log p_i)/L\), and append the deterministic endpoint \(\alpha_{k+1}=1\). Define
\[
 C_H=\sum_{i=1}^k\min(\alpha_i,\alpha_{i+1}-\alpha_i)
     =1-\alpha_1-\sum_{i=1}^k(\alpha_{i+1}-2\alpha_i)_+
\]
when \(k\ge1\), and zero for an empty prefix. For \(0\le s\le1\) one has, uniformly in \(s\),
\[
 \Pr(|X-x|\le D/H,\ C_H\ge s)\le H^{-s+o(1)}.                          \tag{1}
\]
This includes the finite Euler prefix through \(H\). No bound on the number of marks is assumed. In particular an \(H^{-d+o(1)}\) or larger window mass along a sequence with \(0\le d<1\) must, up to relative probability tending to zero, have \(\sum_i(\alpha_{i+1}-2\alpha_i)_+\ge1-d-\epsilon\) for every fixed \(\epsilon>0\); the last term can come from the virtual endpoint. Configurations without a macroscopic total excess over these quadratic gaps contribute at most \(H^{-1+o(1)}\). This is a power-scale bound; it does not exclude a finite positive derivative.

Here is the uniform count. The prefix rank exceeds \(K=\lceil6L/\log L\rceil\) with probability \(O(H^{-3})\), by its Bernoulli Chernoff bound and mean \(\log L+O(1)\). The tail log loss beyond \(H\) exceeds \(10L/H\) with probability \(O(H^{-4})\), by its bounded exponential moment at \(H/2\). Thus a full hit implies \(|R_{p_1\cdots p_k}-x|\ll L/H\) off these errors. Fix a weakly increasing list of dyadic indices \(b_i=\lfloor\log_2 p_i\rfloor\), write \(P_i=2^{b_i}\) and \(b_*=\lfloor\log_2 H\rfloor\). The number of lists of ranks at most \(K\) is \(\binom{b_*+1+K}{K}=\exp(O(K\log(2+L/K)))=H^{o(1)}\) as an upper bound.

At each step condition only on the earlier chosen primes. Any label completable to a hit must have current prefix ratio at least \(x/2\). For a possible next prime \(p_i\asymp P_i\), the parent ratio times \(1-1/p_i\) lies between \(x-O(L/H)\) and \(x+O(L/H+\sum_{j>i}1/P_j)\). Since the derivative in the prime variable is \(\gg_x P_i^{-2}\), counting integers gives the uniform bound on the sum of the possible odds \(1/(p_i-1)\)
\[
 O_x\left(\min\left\{1,\,P_i^{-1}+P_i\left[L/H+\sum_{j>i}P_j^{-1}\right]\right\}\right).
\]
The constant bound is the harmonic cost of a dyad. Restrict at each step to extendible prefixes and multiply the respective uniform bounds by backwards summation. The common prefix factor \(V(H)\le1\) can be dropped.

Steps with repeated dyadic index at the next place cost \(O_x(1)\) and contribute zero to the dyadic version of \(C_H\). At a strict transition \(b_i<b_{i+1}=b'\), let \(n_e\) count occupied primes in dyad \(e\) and \(S_{b'}=\sum_{e\ge b'}n_e2^{b'-e}\). The cost is at most
\[
 O_x(1+S_{b'}+L\,2^{b'-b_*})\,
                  (P_i^{-1}+P_i/2^{b'}).
\]
For the terminal prime use \(b'=b_*\), \(S=0\) and the same bound, even if the two indices are equal. All distinct transitions target distinct bins. Therefore \(\sum_{b'}S_{b'}\le2k\). The log cost of all factors \(1+L2^{b'-b_*}\) is \(O((\log L)^2)\) by splitting at \(b_*-2\log_2 L\); a possible terminal double use changes only the constant. Since \(k=o(L)\), the entire overhead is \(H^{o(1)}\). For the main factors use \(P_i^{-1}+P_i/2^{b'}\le 2\exp(-\min(\log P_i,\log(2^{b'}/P_i)))\). Replacing dyadic logs by the actual logs changes the sum of these minima by \(O(k+1)=o(L)\). This proves (1) after summing the lists.

On genuine interior hits of bounded rank as above, \(1-R_{p_1\cdots p_k}\le k/p_1\) and the tail loss is \(o(1)\); hence \(p_1\ll_x K\) and \(\alpha_1=o(1)\). Dividing (1) by the stated window lower bound now proves the conditional consequence. Prior fixed-mark bounds include d7b0bc8a73fb1e0864ccee6d8716ed2eb842a5be and c019dcfa302199f994578435559234b54d01607f. They select prescribed divisors; the estimate here accumulates all consecutive scale transitions with occupancy allowed to grow.
