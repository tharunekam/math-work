# A sharp bound for a matching with one forced zero

Let \(w\) be a nonnegative \(m\times n\) real array with \(w_{00}=0\) and \(2\le k\le n\le m\). Write \(C\) for the minimum cost of a matching of size \(k\). Then

$$
 C\ \le\ \frac{k-1}{m(n-1)}\sum_{i=0}^{m-1}\sum_{j=0}^{n-1} w_{ij}.
$$

For each allowed triple \((k,m,n)\), some array attains equality with a positive total cost. This is the deterministic bound used by the existing W08 project in its analysis of Wästlund’s Conjecture 11. The original support note gives a proof by random matchings. The proof below uses two explicit finite families. [W08 support PR 61](https://github.com/tharunekam/math-work/pull/61)

## The two families

Put \(L=k-1,\ M=m-1,\ N=n-1\), so \(1\le L\le N\le M\). Partition the total into \(D+U+V\), where \(D\) sums entries with both indices positive, \(U\) sums the positive-column entries in row zero, and \(V\) sums the positive-row entries in column zero. The remaining entry is the forced zero.

For \(0\le a<M\), \(0\le b<N\) and \(0\le t<L\), set

$$
 r_t=1+((a+t)\bmod M),\qquad c_t=1+((b+t)\bmod N).
$$

The \(r_t\) are distinct because addition of \(a\) permutes residues modulo \(M\) and \(L\le M\). The \(c_t\) are distinct by the same argument modulo \(N\). The following assignments therefore have \(k\) distinct row endpoints and \(k\) distinct column endpoints.

| Family | Edges for the pair \((a,b)\) |
| --- | --- |
| A | \((0,0)\) and \((r_t,c_t)\) for \(0\le t<L\) |
| B | \((0,c_0)\), \((r_0,0)\), and \((r_t,c_t)\) for \(1\le t<L\) |

For fixed \(t\), the map \((a,b)\mapsto(r_t,c_t)\) is a bijection onto the positive rectangle. Thus the sum of \(w_{r_t,c_t}\) over all \(MN\) shifts is \(D\). The sum of \(w_{0,c_0}\) over the same shifts is \(MU\), since each positive column appears once for each of the \(M\) row shifts. Likewise \(w_{r_0,0}\) contributes \(NV\). Each individual matching costs at least \(C\). Summing over each family gives

$$
 MN C\le L D,\qquad MN C\le M U+N V+(L-1)D.
$$

Multiply the first inequality by \(m-L\) and the second by \(L\), both nonnegative. The coefficient on \(D\) is \((m-L)L+L(L-1)=LM\). Hence

$$
 mMN C\le LM(D+U)+LN V\le LM(D+U+V).
$$

The last inequality uses \(N\le M\) and \(V\ge0\). Division by \(mMN>0\) gives the claim.

## Sharpness and endpoints

Take \(w_{ij}=0\) in column zero and \(w_{ij}=1\) in every other column. Its total is \(m(n-1)>0\). A matching uses at most one entry of column zero, so its cost is at least \(k-1\). The diagonal matching with edges \((t,t)\) for \(0\le t<k\) has cost exactly \(k-1\). Thus every uniform bound of this form needs coefficient at least \((k-1)/(m(n-1))\).

When \(k=2\), family B consists of the two exchanged edges and its sum over \(1\le t<L\) is empty. When \(k=n\), the positive columns are all used and cyclic translation still permutes them. When \(m=n\), the comparison \(NV\le MV\) is equality. These observations cover \(k=n=m=2\) as well. At \(k=1\), the forced edge alone yields minimum zero for every nonempty board, including a \(1\times1\) board. This direct observation avoids dividing by \(n-1\) at \(n=1\).

## Connection to the registered cost

The W08 source defines `OMA.S_arxiv_2602_07563.minCost` as the infimum of all \(v\) for which there are embeddings `row : Fin k ↪ Fin m` and `col : Fin k ↪ Fin n` with \(v=\sum_t w_{\mathrm{row}(t),\mathrm{col}(t)}\). In the helper, an ordered matching is the pair of those embeddings. Pairing or unpairing the two witnesses gives equality of the sets of costs, including when there are no embeddings. Taking the same real infimum gives `ForcedZeroMatching.minimum_eq_registeredCost`. The theorem `ForcedZeroMatching.registeredCost_le_forcedZero` applies the bound above to the literal expression from the registered definition. The registered source is Git blob `6979e5347712064105573b3ba33bb22e64e97e77`. [Registered W08 statement at the reviewed revision](https://github.com/tharunekam/math-work/blob/c553f8934821ffbee3e332ab45d1e6b2c5a12ac5/research/math-fleet/workers/w08/runs/20261203T2155Z-resume/wastlund/statement.lean)

The existing W08 project retains ownership of the global zero-free conjecture. The finite estimate gives the coefficient in the deterministic domination of the forced-zero residual cost. Proving nonvanishing of the complex moment generating function throughout the conjectured disk remains a separate open obligation.
