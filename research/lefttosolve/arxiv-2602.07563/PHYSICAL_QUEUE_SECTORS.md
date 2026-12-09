# Physical matching integral and finite positive holding paths

For all integer $2\le k\le\min(m,n)$, set $R=mn/k$ and let $C$ be the minimum $k$-matching cost of an iid rate-one exponential board. The checked identity is
\[
  \mathbb E e^{RuC}=\sum_p w_p\prod_{\alpha\in p}(1-\alpha u)^{-1},\qquad |u|<1 .
\]
The list of paths is defined recursively from the actual queue. The same list has real $w_p\ge0$, $\sum_p w_p=1$, $0\le\alpha\le1$, and at most $2k-1$ holding factors per path. The construction includes $m=k$, with absorption in the final row.

The verified physical integral is nonzero on each of the following sets, with the catalog disk retained wherever needed for the integral identity.

- The closed disk $|u|\le1/(4k)$.
- The open disk $|u|<\sin(\pi/(2k-1))$.
- The part of $|u|<1$ satisfying $|\arg(1-u)|<\pi/(2k-1)$, including the full real diameter. The proof rotates the powers of $1-u$ of degrees zero through $2k-1$ into one strict half-plane.
- The real-tilted cone $2(2k-1)|\operatorname{Im}u|<1-\operatorname{Re}u$ within the disk. Real tilting retunes the weights and holding scales explicitly.

The continuation estimate is for the same rational path sum on the slit-plane chart $u=4w/(1+w)^2$, $|w|\le r<1$. Each holding obeys the chart bound $[(1+r)/(1-r)]^2$. When the physical disk hypothesis also holds, this bounds the original integral itself.

Wästlund's published Theorem 8 supplies the original triangular recursion; its [complete physical Lean proof](h1-preflight/REPRODUCE_H1.md) is in this archive. W08 previously derived the positive queue and holding products in ordinary mathematics. The [constructive row proof](queue-occupation-transform.md) and the [exact earlier checks](POSITIVE_QUEUE_KERNEL.md) identify the new implementation, including the finite final depletion without extrapolation.

The pinned research run [47337272804, job 145055740265](https://github.com/tharunekam/math-work/actions/runs/47337272804/job/145055740265) compiled 121 modules and audited 468 distinct declarations. Source commit a8dbadc97e5f3ae5bfaeb7667b82f3dfc7f0a688, Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The decoded 76,380-byte [receipt](physical-queue-sectors-lean-receipt.json) has SHA-256 5bae6fd4592009d5cde15e585e433f2a443dd8c8e6c613f883cb7d0fa13bc91c. [Actual compilation and axiom lines](physical-queue-sectors-lean-log.txt). The all-rank assertion on the entire unit disk remains open.
