# Simultaneous extension to many squarefree shortest bases

Assume the bounded-rank period-one case of MO489584. Write \(f(n)=|R(n)|\) for the actual shortest length and \(H\) for its eventual limsup. W05's periodic-profile result gives uniform upper Banach density zero for \(A_{H-1}=\{n:f(n)<H\}\), and \(f(n)\le H\) for sufficiently large \(n\). An optimal multiset is one that is shortest at its own total. A basis in the statements here is a squarefree optimal multiset of the specified length \(H\).

## Sufficiently many squarefree normal bases

The Hegyvári–Hennecart–Plagne restricted-addition theorem gives positive lower asymptotic density of sums of \(H\) distinct elements of the asymptotic basis \(S\cup\{0\}\), whose exact order is \(H\). Exactness follows from the eventual limsup and integrality of \(f\). A restricted sum involving \(0\), or one with a shorter representation by \(S\), lies in \(A_{H-1}\). All other restricted sums have an \(H\)-coin optimum and uniqueness identifies their displayed squarefree multiset as that optimum. Consequently, for all sufficiently large \(X\), the set \(\mathcal E_X\) of squarefree normal bases of total at most \(X\) has cardinality at least \(\delta X\) for some \(\delta>0\). Different elements have different totals. For general \(H\) this argument gives positive lower density, allowing repeated-coin normal forms at other totals. [Hegyvári, Hennecart and Plagne (2003)](https://doi.org/10.1515/crll.2003.055) · [Same authors’ definitions and restatement, pp. 1–2](https://www.cmls.polytechnique.fr/perso/plagne/Erdos-Burr.pdf)

## Finite quantifiers and construction

Fix \(K\ge1\), a denomination cutoff \(M\), and a finite list \(D\subseteq\mathbb N\) of background totals containing zero. There are pairwise-disjoint \(B_1,\ldots,B_K\), all squarefree normal bases whose members exceed \(M\), such that for **every** \(j\), every \(d\in D\), and every subset \(F\subseteq\bigcup_{i\ne j}B_i\),
\[
                       f(d+\textstyle\sum B_j+\sum F)=H.
\]

Draw the \(K\) blocks independently and uniformly from \(\mathcal E_X\). Let \(\varepsilon(X)=X^{-1}\sup_y |A_{H-1}\cap[y+1,y+X]|\), so \(\varepsilon(X)\to0\). Conditional on all blocks other than \(B_j\), each prescribed \(d+\sum F\) is a fixed nonnegative shift. The probability that the translated total of \(B_j\) is below \(H\) is at most \(\varepsilon(X)/\delta\), uniformly in that shift. If the translated total has rank above \(H\), it belongs to the fixed finite initial exceptional set, costing \(O(1/X)\). There are at most \(K|D|2^{H(K-1)}\) such tests.

For any denomination \(s\), the totals of members of \(\mathcal E_X\) containing \(s\) lie in \(s+A_{H-1}\), by deleting \(s\). Their count is at most \(1+\varepsilon(X)X\), uniformly in \(s\), with the extra one allowing a zero boundary point. Hence the probability of overlap between a given pair of blocks is \(o(1)\) by conditioning on the first block and testing its \(H\) members. The probability that any block uses a member at most \(M\) is also \(o(1)\). Since \(H,K,M,D\) are fixed before \(X\to\infty\), all the desired conclusions hold simultaneously with probability tending to one.

## The extension property

Let \(U\) be an optimal squarefree subset of the displayed union of blocks. For any chosen block \(B_j\), the sum of \(U\) plus all the unused members of \(B_j\) has rank \(H\), by taking \(F=U\setminus B_j\). W05's squarefree augmentation argument supplies a subset \(W\subseteq B_j\setminus U\) of size \(H-|U|\) for which \(U\uplus W\) is optimal. This holds for **the same blocks**, all such \(U\), and every \(j\). A fixed background multiset \(P\) is also permitted if \(\sum P\in D\) and \(P\uplus U\) is optimal and has size at most \(H\). Then augment \(P\uplus U\) with unused members of \(B_j\), adding \(H-|P|-|U|\) denominations.

The augmentation proof asks only that the remaining augmentation set consist of distinct coins. If \(V\) is an optimum of rank \(q<H\) and every singleton addition from a finite set \(T\) fails to raise rank, then \(f(\sum V+\sum F)\le q\) for every \(F\subseteq T\). Otherwise, at a first failed induction step with \(|F|\ge2\), adjoining each deleted member to a shortest representation gives a candidate of length at most \(q+1\). If the result has rank \(q+1\), uniqueness forces all members of \(F\) into its optimum. Deleting all of them would give a representation of \(V\)'s total with fewer than \(q\) members. Apply the contrapositive successively to reach the prescribed larger rank. [W05 augmentation proof](../prior/fresh/PARTNER_AUGMENTATION.md)

The result supplies interchangeable completion blocks chosen by the construction. It gives no exchange axiom for an arbitrary pair of previously fixed top bases. The completion can depend on \(U\) and \(j\). No proof of the original classification is known from this property.

## Weighted one-step extension, uniformly over all old optima

For \(s\in S\) let
\[
 \mu_X(s)=\frac{|\{B\in\mathcal E_X:s\in B\}|}{H|\mathcal E_X|}.
\]
This is a probability measure with maximum atom tending to zero by the uniform deletion bound above. Let \(U\) be any optimal multiset of cardinality \(q<H\), even one varying with \(X\), and \(L(U)=\{s\in S: U\uplus\{s\}\text{ is optimal}\}\). For all but \(o(|\mathcal E_X|)\) choices of \(B\), the total of \(U+B\) has rank \(H\), uniformly in \(U\). W05 augmentation finds \(H-q\) distinct members of \(B\) jointly extending \(U\). Each of them also belongs to \(L(U)\), by deletion from that larger optimum. Thus
\[
                       \mu_X(L(U))\ge (H-q)/H-o(1)
\]
uniformly. Successively drawing independent coins with law \(\mu_X\), conditional on the previously obtained optimum, now gives
\[
 \mathbb P\left(U\uplus\{T_1,\ldots,T_{H-q}\}\text{ is optimal}\right)
       \ \ge\ (H-q)!/H^{H-q}-o(1).
\]
Any fixed coincidence of drawn values, or use of a value below a fixed cutoff, has probability \(o(1)\), so the extension coins may also be required distinct and above that cutoff. This is a lower bound for the incidence-weighted measure; it need not hold for coins sampled uniformly from \([1,X]\).

For \(U\) empty, this gives a Cartesian form of the conclusion. Fix \(t\ge1\). There exist \(H\) disjoint \(t\)-element sets of arbitrarily high denominations whose every transversal is a normal \(H\)-tuple, and whose \(t^H\) transversal sums are distinct. Here is the direct averaging argument. Let \(g\) be the indicator that \(H\) independent input coins are a squarefree optimal tuple. Its expectation is at least a fixed \(c>0\) for large \(X\). Replace the first input by \(t\) independent copies, asking that the assertion hold for each copy with the same other inputs. Jensen gives probability at least \(c^t\). Repeat for the remaining coordinates, each time taking the product of all previous indicators as the new zero-one function and keeping all other variables fixed. The probability all \(t^H\) tests hold is at least \(c^{t^H}\). The chance that any of the \(Ht\) sampled coins coincide or fall below a prescribed cutoff tends to zero. Distinct transversals give different multisets and hence different totals by uniqueness of a shortest representation. The same proof allows an arbitrary fixed optimum \(U\) as background with \(H-q\) transversal coordinates.
