# Thirty compulsory primes and a restriction on the binary valuation

Assume the uncharged cyclotomic hypothesis of [the twelve-prime theorem](TWELFTH-SUPPLIER.md). Put $F=s+1$, $X=4^s$, and $b=\nu_2(F)$. Use the previously established congruence $1260\mid F$. It also follows from the first ten compulsory forms by the finite residue calculation in [SupplierResidue1260.lean](../SupplierResidue1260.lean).

The primes $2X-1$, $4X-3$ and
$$
p_j=1+2^{j-2}(4X-1)\qquad(3\le j\le30)
$$
are all ordinary primes of the part. Moreover $b\ge9$, so $161280\mid s+1$. In particular $512\mid q+1$. Indeed $s=q^{j-1}\equiv2\pmod3$ forces $j-1$ odd. The quotient $(q^{j-1}+1)/(q+1)$ is then odd. These conclusions apply regardless of the available tables of Mersenne primes.

## Why a finite rank cutoff suffices

A selected path starts at a terminal of the form $2^kX-1$ with odd $k\ge1$. A step of multiplier $2^m$ from $2^kX-u$ gives rank $k+m$ and offset $2^mu+1$. The exponent $m$ is positive and odd. Any other possible multiplier is at least $X$, since every ordinary factor of the part exceeds $X$ and the part has zero charge. The offsets satisfy $1\le u<2^k$ inductively.

Write $S=(X-1)\sum_v1/(v+1)$. The twelve-prime proof gives $S>1-3/X$. A recorded rank-$k$ vertex contributes at most $2^{-k}$ to $S$. If the next multiplier at a recorded endpoint $v=2^kX-u$ is at least $c\ge2$, its next vertex $w$ satisfies $w-1\ge cv-2\ge c2^k(X-1)$. Along all subsequent selected edges the quantities $w-1$ at least double. Thus the whole continuation costs at most $2/(c2^k)$ in $S$.

For a single horizon $N$, the certificate works in units of $1/A$ where $A=3\cdot2^{N+2}$. Given the first rank still available to a path, it skips every impossible odd jump, then charges twice the weight of the first remaining rank. If no jump is allowed through $N$, the next possible binary rank is at most $N+2$ before further exclusions. A genuinely nondyadic jump has multiplier at least $X>2^{N+2}$ and also obeys that conservative bound. All new terminal paths beyond $N$ together cost at most $(8/3)2^{-K}$ where $K$ is the first odd rank exceeding $N$. These upper bounds, including the large-multiplier and infinite-terminal tails, are integers in the chosen units.

For the other pruning inequality, let $U$ be the sum of binary weights $2^{-k}$ of the actually recorded ranks, counted across all selected paths. It is an upper bound for the recorded contribution to $S$, but the relation to the Euler product is different. On one recorded path with last vertex $2^kX-u$, the actual product telescopes to $(1-u/(2^kX))^{-1}$. Its coefficient $u/2^k$ equals the sum of the weights along that path, by the offset recurrence. Hence the actual product of the recorded vertices is strictly greater than $1+U/X$ whenever there is a vertex. A state with $U\ge1$ contradicts the full product $W<1+1/X$. A state whose entire possible upper bound for $S$ is less than 1 is at most $1-1/A$. This contradicts $S>1-3/X$ because $X>3A$, checked in each case.

## Tracing every possible branch

To exclude omission of $p_d$, the checker forbids exactly its rank and offset. It considers every subset of extensions and new terminals at the current rank. Two chosen paths cannot use the same integer. A genuine forest is therefore retained until one of the two inequalities rules it out. The modular filters only discard proper multiples. Given $s\equiv R\pmod L$ and a prime $l\le14000$ with $4^L\equiv1\pmod l$, compute $X\equiv4^R\pmod l$ and test each candidate literally. The candidate is greater than $X>14000$. A terminal exponent $2s+k$ divisible by a tested prime divisor of $L$ is composite, since it exceeds that prime. Every test is exact integer arithmetic.

The eighteen independent omissions $13\le d\le30$ at $L=1260$, $R=1259$ and $N=34$ collectively visit 1,341 states. None reaches an unresolved leaf. Together with the twelve previously proved vertices this gives the thirty-prime result.

For $2\le b\le8$, consider one omission at a time, with
$$
d=2^{b+2}+1,\qquad L=315\cdot2^b,\qquad R=L-1,\qquad N=d+9.
$$
If $\nu_2(F)=b$, the congruence $s\equiv R\pmod L$ follows from $315\mid F$ and $2^b\mid F$. The seven searches range from $d=17$ through $d=1025$ and visit 7,138 states altogether, with zero unresolved leaves. Every possible forest must contain its case's $p_d$.

But let $M=2^{2^{b+1}}+1$. Since $F/2^b$ is odd, $4^F\equiv-1\pmod M$. Therefore
$$
p_d=1+2^{d-2}(4^F-1)\equiv1-2^{d-1}=1-2^{2^{b+2}}\equiv0\pmod M.
$$
Here $1<M<p_d$. For instance $F\ge315\cdot2^b$ gives $M<4^F-1$, already less than $p_d$. This contradicts primality. Since $4\mid F$, all the cases $b<9$ are excluded.

Run `python supplier_path_certificate.py` in this directory to reproduce [the exact receipt](path-receipts.json). Its `unresolved` value is zero for all 25 checks. This is a finite mathematical computation and does not constitute an official submission of the generalized Erdős problem.
