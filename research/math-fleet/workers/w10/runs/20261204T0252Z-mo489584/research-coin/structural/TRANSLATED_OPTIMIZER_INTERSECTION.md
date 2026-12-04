# A common coin survives the sum of two shifts

Assume the period-one branch with eventual maximum rank three. Write \(R(n)\) for the unique shortest multiset of \(n\), \(f(n)=|R(n)|\), and \(A_2=\{n:f(n)\le2\}\). The prior periodicity theorem makes \(A_2\) a set of upper Banach density zero. For any fixed positive denomination \(c\), the set of \(n\) of rank three at which \(R(n)\) contains \(c\) is contained in \(c+A_2\).

Fix distinct denominations \(a,b\). Outside a set of starts of upper Banach density zero,
\[
 \operatorname{supp}R(n+a)\cap\operatorname{supp}R(n+b)
   \ \subseteq\ \operatorname{supp}R(n+a+b).
\]
Indeed, take all three ranks to equal three and exclude both fixed coins from the first two optima. If \(s\) occurs in both, remove an occurrence of \(s\) from each. Appending \(b\) to the first remaining pair and \(a\) to the second gives two three-term representations of \(n+a+b-s\). They differ because only the first contains \(b\). Uniqueness forces that subtotal to have rank at most two. Appending \(s\) now gives a shortest representation of \(n+a+b\), which has rank three. This proves the inclusion. The argument accommodates multiplicities and never invokes independence of optimizer choices.

For any translation-invariant probability mean \(\mu\), define \(I(d)=\mu_n|\operatorname{supp} R(n)\cap\operatorname{supp}R(n+d)|\), ignoring finitely many negative arguments. Translation invariance and the inclusion give \(I(a-b)\le\min\{I(a),I(b)\}\). For every fixed nonzero \(d\) the intersection has at most one distinct member off a set of upper Banach density zero. Indeed, if two common members are removed from two rank-three optima, the last coins differ by \(d\). There are only finitely many such denomination pairs by the positive-difference multiplicity bound, and generic optima omit every fixed finite list of coins. For natural-density interval means and the full-scale squarefree estimate, \(I(0)=3\). The inequality alone allows \(I(d)=0\) at all nonzero shifts. No conclusion for a shift growing with the averaging interval follows from the fixed-shift inclusion.
