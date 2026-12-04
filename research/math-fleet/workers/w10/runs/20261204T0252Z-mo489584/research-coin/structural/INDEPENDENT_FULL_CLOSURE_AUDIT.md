# Independent audit of the negative-offset Ramsey and projection argument

**Finding.** The new contradiction is valid for every finite period \(p\) and every zero-class height \(H=H_0\ge2\), provided the previously established periodic-profile and all-rank bad-partner results are used in their stated forms. This is an independent ordinary mathematical review. It is not a Lean run, checker receipt, or upstream acceptance.

Work in scaled integers with \(D=\{s:p s\in S\}\) and write \(F(j)=f(pj)\) for \(j\ge0\). All shortest representations and all uniqueness statements below belong to the original system \(S\). No uniqueness property of shortest representations using \(D\) alone is assumed. By the period profile, all but finitely many original denominations are divisible by \(p\); in the zero class the original rank is eventually at most \(H\), and all ranks below \(H\) there have zero upper Banach density. If \(H\le1\), each sufficiently large multiple of \(p\) has rank one and itself lies in \(S\), which would bound the denomination gaps. The argument therefore needs no separate bound on denomination-difference multiplicities.

Set \(q=H-1\ge1\), \(\alpha=1/H\), and \(M(N)=|D\cap[1,N]|\). The pure part of [ALL_RANK_BAD_LINKS.md](ALL_RANK_BAD_LINKS.md) gives the following three inputs.

1. \(M(N)\sim\kappa N^\alpha\), where \(\kappa=(H!)^{1/H}/\Gamma(1+1/H)>0\).
2. The number of ordered words of \(q\) denominations from \(D\cap[1,N]\) whose original representation is nonoptimal is \(O_H(M(N)^{q-1}\log^{O_H(1)}(2N))\). For \(q=1\) there are none.
3. Uniformly for \(1\le r<H\), tested at any admissible offset \(v\) (negative, or nonnegative with \(F(v)\ge r\)), the number of \(c\in D\cap[1,N]\) for which \(v+c\ge0\) and \(F(v+c)\le r\) is at most \(L(N)=O_H(\log^{O_H(1)}(2N))\). For every nonempty finite set of such different \(c\), its sum plus \(v\) is nonnegative and has original rank at most \(r\).

## Checking the lower count and its order of limits

The finite measures \(\nu_N=N^{-\alpha}\sum_{s\in D,\ s\le N}\delta_{s/N}\) on \([0,1]\) converge weakly to \(\nu(dx)=\kappa\alpha x^{\alpha-1}\,dx\): their distribution functions converge at every point to \(\kappa t^\alpha\). For any fixed \(0<\varepsilon<1/4\), the normalized ordered count of \((s_1,\ldots,s_q,c)\in (D\cap[1,N])^H\) for which
\[
         \varepsilon N\le c-\sum_i s_i\le2\varepsilon N
\]
converges, after division by \(N=N^{H\alpha}\), to the mass of that band for \(\nu^{\otimes H}\). The bounding hyperplanes have zero product measure.

On \(0<u<1\), the density of \(u=x_1+\cdots+x_q\) is \(A u^{q\alpha-1}\), where \(A=\kappa^q\Gamma(1+\alpha)^q/\Gamma(q\alpha)>0\), by successive beta integrals. For \(2\varepsilon\le u\le1/2\) and \(u+\varepsilon\le y\le u+2\varepsilon\), one has \(y\le2u\le1\). Since \(\alpha<1\), the density of \(y\) there is at least \(\kappa\alpha (2u)^{\alpha-1}\). The limiting band mass is consequently at least
\[
 A\kappa\alpha 2^{\alpha-1}\,\varepsilon\int_{2\varepsilon}^{1/2}
 u^{q\alpha-1+\alpha-1}\,du
 =c_H\varepsilon\log(1/(4\varepsilon)),\qquad c_H>0.
\]

Fix **any** required finite threshold \(K\) first. Choose \(\varepsilon>0\) sufficiently small that the last lower bound exceeds \(4q!K\varepsilon\). Only then send \(N\) to infinity. Deleting nonoptimal numerators costs at most their count times \(M(N)\), which is \(O_H(M(N)^q\log^{O_H(1)}(2N))=o(N)\). For each retained ordered word set \(d=\sum_i s_i-c<0\). For fixed \((d,c)\), at most \(q!\) ordered optimum numerators occur, by uniqueness of the original shortest multiset at \(p(d+c)\). Thus the sum of the sizes of the signed bad sets \(T_q(d)\cap[1,N]\) over these at most \(\varepsilon N+2\) offsets exceeds \(2K\varepsilon N\) for all sufficiently large \(N\). Each set has size at most \(L(N)\), so at least \(\gg_{H,K,\varepsilon} N/L(N)\) distinct negative offsets have at least \(K\) available denominations. The argument requires no rate of convergence of the scaled counting measure.

## Checking the Ramsey step

Set \(k=H+1\). Finite Ramsey theory provides a single finite \(K=K(H,k)\) such that any rank coloring of all nonempty subsets of \(K\) distinct elements by values \(0,\ldots,q\) has a \(k\)-element subset on which the color of a subset depends only on its size. This is the usual successive application of finite hypergraph Ramsey for sizes one through \(k\), using a sufficiently large initial size. For each rich \(d\), color \(J\) by \(F(d+\sum J)\). Signed closure gives the stated colors for every nonempty \(J\), including originally negative \(d\).

On one homogeneous ordered tuple \(c_1<\cdots<c_k\), let \(r_j\) be the common color of the \(j\)-element subsets. For \(j\ge1\), \(r_{j+1}\le r_j+1\) by appending a coin. Equality \(r_{j+1}=r_j+1\) would force the unique optimum for \(p(d+\sum J)\) to contain every \(p c\) for \(c\in J\), by appending each omitted denomination to the shortest representation after its deletion. Subtracting all of these distinct coins leaves a nonnegative payment of \(pd<0\), impossible. Therefore \(r_{j+1}\le r_j\). The proof does not color or take the rank of the negative empty-subset total.

## Checking the projections and their total budget

For each rich offset retain one homogeneous increasing tuple and record its scaled top \(T=d+\sum_{i=1}^k c_i\). The pair consisting of the top and the tuple determines \(d\), so these recorded objects are all different. Let \(\mathcal C_T\) be the set of tuples at that top.

After omitting any chosen coordinate \(c_i\), begin at \(y=d+c_i\in[0,N]\), then append the remaining \(k-1\) coins in their inherited increasing order. This path ends at \(T\), has original rank at most \(q\) throughout, and its ranks are nonincreasing by homogeneity. Write \(P_T\) for the number of all such admissible paths ending at \(T\), allowing all possible starts. For each fixed omitted coordinate, the different projected tuples inject into those paths: the retained ordered step list is visible from the path, and its starting value is \(T\) minus the sum of the steps. Thus each of the \(k\) projections has size at most \(P_T\). The discrete Loomis–Whitney inequality gives
\[
           |\mathcal C_T|\le P_T^{k/(k-1)}.
\]

There are \(O_H(M(N)^q)\) possible starts \(y\le N\) of original rank at most \(q\). Indeed the original denominations up to \(pN\) consist of the \(M(N)\) divisible ones plus at most the fixed finite exceptional alphabet. A positive step from rank zero cannot be nonincreasing. At any other rank \(1\le r\le q\), each permissible next coin lies in the uniform bad set at the current base, leaving at most \(L(N)\) choices, even when that base depends on the previous steps. Consequently \(\sum_TP_T\ll M(N)^qL(N)^{k-1}\). By superadditivity of the power with exponent \(k/(k-1)>1\),
\[
 \sum_T |\mathcal C_T|
  \le\left(\sum_T P_T\right)^{k/(k-1)}
  \ll_H N^{(H-1)(H+1)/H^2}\log^{O_H(1)}(2N)
  =o\bigl(N/L(N)\bigr).
\]
This contradicts the lower bound on distinct rich offsets. The lower bound and upper bound concern the same scaled integer inputs and use the same original shortest ranks.

The preceding reasoning excludes a bounded-rank counterexample in every period. Coupling it to the earlier binary-or-bounded dichotomy proves the positive answer to MO489584 as an ordinary mathematical argument under the audited paper lemmas. The original conditional binary dichotomy and several local lemmas have separate Lean receipts; the work here supplies no full-root Lean receipt. This argument does not require the independent nonbinary-period mask or the neutral-cycle classifications.

## Simplification using the exact singleton ranks

The analytic lower bound counts only denominations \(c\) for which \(F(d+c)=q\) exactly. Retain those incidences when defining the rich offsets. Now take \(K=k=H+1\) and choose any \(k\) distinct such denominations, without a Ramsey extraction. Fix an omitted coordinate \(c_i\) and any subset \(J\) of these denominations with \(c_i\in J\) and \(|J|\ge2\). If adding back every \(c\in J\setminus\{c_i\}\) strictly increased rank after its deletion, the increase would be exactly one each time. The unique optimizer for \(p(d+\sum J)\) would contain every \(pc\) for these \(|J|-1\) different coins. Removing them produces a payment of \(p(d+c_i)\) of length at most \(q-(|J|-1)<q\), contradicting the exact singleton rank. Hence one can remove a coin other than \(c_i\) whose addition back does not increase rank. Repeat down to the singleton and reverse the removal order. This gives a nonincreasing path for every projection. The order of its additions may depend on the projection. Sorting its step labels recovers the projected increasing tuple, so the same projection and path count applies. This second independently checked argument replaces the entire Ramsey step and strengthens the lower bound's choice of threshold.
