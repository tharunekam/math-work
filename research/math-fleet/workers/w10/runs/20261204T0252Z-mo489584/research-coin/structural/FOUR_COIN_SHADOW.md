# Two of the three pairs in a typical optimum extend by any prescribed coin

This paper argument assumes the bounded-rank period-one case with eventual maximum \(H=3\). Write \(A_2=\{n:f(n)\le2\}\). It has upper Banach density zero. Use the established matching property: for each denomination \(x\), there is at most one denomination \(y\), possibly \(x\) itself, such that \(x+y\) is a denomination. A pair of distinct vertices joined in this matching cannot occur in any optimal triple, because their two terms would shorten to one.

**Exact four-coin lemma.** Let \(F\) be four distinct denominations with no matched pair among them. If \(f(\sum F)=3\), at most one of the four triples obtained by deleting a member of \(F\) has rank below three. In fact every such deficient triple has rank exactly two. For \(i\in F\),
\[
 f\bigl(\textstyle\sum F-i\bigr)=2
 \quad\Longleftrightarrow\quad i\in R\bigl(\textstyle\sum F\bigr).
\]
Indeed a rank-zero or rank-one deletion total would give rank at most two for the whole sum. In the rank-two case appending \(i\) gives the unique three-term optimum. Conversely removing \(i\) from that optimum gives an optimum of length two. If distinct \(i,j\in F\) both occurred, the third coin in \(R(\sum F)\) would equal the sum of the other two members of \(F\), contradicting the matching exclusion. This proof uses actual equality of integer sums.

**Uniform consequence.** For all \(X\to\infty\), a proportion \(1-o(1)\) of \(n\le X\) have squarefree three-coin optima. Indeed the newly established uniform interval bound on denominations gives \(|S\cap[1,X]|=o(\sqrt X)\); the number of repeated three-coin sums up to \(X\) is at most \(|S\cap[1,X]|^2=o(X)\). The two lower ranks have upper Banach density zero. For each denomination \(x\), outside \(o(X)\) exceptional starts, \(T=R(n)\) is such a triple, \(f(n+x)=3\), and at least two of the three pairs \(T\setminus\{i\}\) form optimal triples after adjoining \(x\). The exception estimate is uniform in \(x\), even when \(x\) depends on \(X\).

To see uniformity, write \(\eta(X)=\sup_I|A_2\cap I|/X\) for intervals of \(X\) consecutive integers, extending \(A_2\) by the empty set below zero. Then \(\eta(X)\to0\). Rank drop at \(n+x\) costs at most \(X\eta(X)\), and ranks above the eventual maximum cost finitely many starts. The chance that a prescribed denomination \(t\) occurs in \(T\) is at most \(\eta(X)\), since \(n-t\in A_2\). Discard \(T\) containing \(x\) or its unique mate. Every pair inside \(T\) is optimal. Applying the exact lemma to \(F=T\cup\{x\}\) gives the result.

**Exact relation with translation.** At every remaining start the number of deficient pairs after adjoining \(x\) equals
\[
   |R(n)\cap R(n+x)|\in\{0,1\}.
\]
Deleting \(x\) from \(F\) gives \(T\), which already has rank three, so \(x\notin R(n+x)\). Every other deletion corresponds to the omitted member of \(T\) by the four-coin lemma. In particular all three pairs extend precisely when translation by \(x\) preserves no constituent. The two-of-three conclusion leaves open the possibility of a single shared coin. The rank-two link condition instead concerns which members of \(T\) extend a prescribed pair; these two directions have different quantifiers.

For localization at steps that occur as a summand of a coin equality \(a+b=c\), the separate paired-step argument of the formalization worker shows zero shared-constituent frequency at such a step. The question of an analogous conclusion at unrelated rank-two offsets remains open. This note contains no new Lean check or full-root claim.

## An exact statement in all ranks

Let \(M\) be any nonempty finite multiset of positive denominations with a one-coin deficit, so \(f(\sum M)=|M|-1\). Let \(R=R(\sum M)\) and \(K=M-(M\cap R)\), using minima and truncated subtraction of multiplicities. For **every** submultiset \(A\le M\), its displayed representation is nonoptimal exactly when \(K\le A\). In that case its minimum length is \(|A|-1\). In particular \(K\) is the unique inclusion-minimal deficient submultiset of \(M\).

Indeed, appending \(M-A\) to an optimum for \(A\)'s total gives \(f(\sum A)\ge |A|-1\). When \(A\) is deficient, equality holds and the appended representation must equal \(R\) by uniqueness, so \(M-A\le R\). Conversely, if \(M-A\le R\), deleting it from \(R\) gives a shortest representation of \(A\)'s total with \(|A|-1\) summands. Such deletion cannot occur for the empty \(A\), since then it would require \(M\le R\) despite their cardinalities. Coordinatewise, \(M-A\le R\) is equivalent to \(M-(M\cap R)\le A\). The multiset \(K\) is nonempty because \(|R|<|M|\).

In particular, if \(h\ge2\), \(F\) has \(h+1\) distinct denominations, \(f(\sum F)=h\), and every \((h-1)\)-subset is optimal, then \(|K|\ge h\). There is at most one deficient \(h\)-face, with equality precisely when \(|K|=h\). Otherwise all \(h\)-faces are optimal. Also, in any multiset containing two distinct inclusion-minimal deficient submultisets, the total deficit is at least two, even if the two overlap. In a higher-rank transport application \(F=T\cup\{x\}\), the assumption on all \((h-1)\)-faces includes those meeting \(x\); optimality of \(T\) alone only handles faces contained in \(T\).
