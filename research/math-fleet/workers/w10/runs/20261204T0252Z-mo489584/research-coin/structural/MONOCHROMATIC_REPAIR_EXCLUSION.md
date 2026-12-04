# A primitive three-to-two repair cannot lie in one reflection class

This ordinary proof concerns the period-one, eventual-rank-three branch of MO489584. It uses uniqueness of every shortest multiset, zero upper Banach density of \(A_2=\{n:f(n)\le2\}\), and the one-mate theorem. A denomination \(x\) has at most one mate \(y\) such that \(x+y\) is a denomination. Consequently a denomination \(d\) occurs as a positive difference of denominations at most once. Write \(C_m=\{x\in S:m-x\in S\}\) for a denomination \(m\). These finite reflection classes are pairwise disjoint, and \(x^*=m-x\) denotes the involution on \(C_m\).

## A rank-two offset cannot absorb four complete pairs of equal total

If \(f(u)=2\) and \(B\) is a finite set of distinct denominations with \(f(u+x)\le2\) for all \(x\in B\), then \(f(u+\sum J)\le2\) for every \(J\subseteq B\). Indeed, at a first failing subset, adjoining each deleted member to an optimum of the remaining sum gives a representation of length at most three. If the rank is three, each such representation is the unique optimum, which must therefore contain every deleted member. Removing the whole subset leaves a representation of \(u\) of length less than two when the subset has at least two elements. This contradicts \(f(u)=2\). The singleton hypotheses cover the other cases.

Suppose that \(B\) contains the union of **four pairwise disjoint pairs**, each of two distinct denominations and each with the same sum \(d\in S\). Retain just these eight endpoints. For each \(j=1,2,3\), subset augmentation using \(j\) of the pairs gives \(f(u+jd)\le2\). It also gives \(f(u+jd+x)\le2\) for each retained endpoint \(x\), because \(j\) pairs can be chosen avoiding \(x\)'s own pair. At least one of these three positive base totals has rank two. Otherwise they would be three consecutive denominations of step \(d\), providing two distinct occurrences of that positive denomination difference. Select a rank-two base and repeat with the same eight endpoints. The resulting increasing sequence belongs to \(A_2\) and has gaps at most \(3d\), contradicting zero upper Banach density. The same proof works for four pairwise disjoint finite sets of distinct denominations of common total \(d\in S\).

## Exclusion of five distinct reflected labels

Suppose that \(E=\{x_1,\ldots,x_5\}\subset C_m\) has distinct vertices, total \(2m\), and contains no two different vertices that are mates. The five reflected vertices \(x_i^*\) are distinct. At most one equals its own reflection, so there are at least four disjoint pairs \(\{x_i,x_i^*\}\) of distinct denominations.

For each \(i\ne j\), the following distinct three-term representations force the common amount to have rank at most two:
\[
        m+x_i+x_j=\sum_{k\ne i,j}x_k^*.
\]
Only the left display contains \(m\). The pair \(\{m,x_i\}\) is optimal, since \(x_i\)'s mate is \(x_i^*<m\). Augmenting that pair by subsets of the other four vertices yields \(f(m+\sum J)\le2\) for every nonempty \(J\subseteq E\). For the reflected set \(E^*=\{x_i^*\}\), the same conclusion follows from
\[
       m+x_i^*+x_j^*=m+\sum_{k\ne i,j}x_k,
\]
whose right side has just been shown to have rank at most two. Anchor at each optimal pair \(\{m,x_i^*\}\) and augment again. In particular,
\[
   f(2m+x_i^*)\le2,\qquad f(3m+x_i)\le2
\]
by taking four-element subsets of \(E\) and \(E^*\), respectively.

If \(2m\notin S\), it has rank two. Every three-subset of \(E^*\) has rank at most two by the first displayed identity. Every four-subset also has rank at most two. If it had rank three, appending each of its four possible omitted vertices to a shortest representation of the other three would force all four into a three-term optimum. Since the four-subset omitting \(x_i^*\) sums to \(2m+x_i\), all \(x_i\) and all \(x_i^*\) are bad single additions to the rank-two base \(2m\). This contradicts the four-pair lemma with step \(m\).

If \(2m\in S\), then \(3m\) has rank two. Indeed, \(3m\in S\) would give \(m\) the two different mates \(m\) and \(2m\). At \(2m+x_i+x_j\) compare \(\{m\}\uplus R(m+x_i+x_j)\) with \(\{2m,x_i,x_j\}\). The first has at most three terms and contains \(m\); the second has three terms and omits \(m\). Thus the amount has rank at most two. Each \(\{2m,x_i\}\) is an optimal pair because \(x_i\)'s mate is less than \(m\). Subset augmentation again gives \(f(2m+\sum J)\le2\) for every nonempty \(J\subseteq E\). Taking four-element subsets yields \(f(3m+x_i^*)\le2\). We already have \(f(3m+x_i)\le2\). The base \(3m\) therefore contradicts the same four-pair lemma. This proves the exclusion for every \(m\).

## Consequence for counting repairs

Consider \(a+b+c=u+v\), where the three inputs are distinct, \(\{u,v\}\) is its unique optimum with distinct members, and the two supports are disjoint. If all five labels lie in \(C_m\), then the list \(a,b,c,u^*,v^*\) has total \(2m\). A complementary pair among the input labels would let us shorten that pair to \(m\), putting the third input into the unique output, contrary to disjoint supports. The two reflected outputs cannot be complementary because then the original total would be the coin \(m\). A complementary input and reflected output would be equal as original input and output. Thus if the five reflected-list labels are distinct, the exclusion applies.

Repetition in this list means some input, say \(a\), is the mate of an output, say \(u\). This determines \(u\) from \(a\). Fix \(a\) and a second input \(b\). Then \(v-c=a+b-u\) is nonzero, since \(v\ne c\). It has at most two ordered denomination realizations by the established positive-difference multiplicity bound. Thus amongst repairs of total at most \(X\), there are \(O(|S\cap[1,X]|^2)=o(X)\) fully monochromatic repairs, counting all assignments of roles. Exponential weighting by the total gives \(o(1/t)\) as \(t\downarrow0\) by partial summation. Any counting argument which treats these as generic unrestricted multiplicity-two fibers overcounts them.

The four-pair bootstrap and reflected five-label analysis were developed by the fleet reviewer. The four-subset deletion step came from the counterexample and counting reviewer. The direct comparison using the coin \(2m\) in the second case came from the coordinating researcher. This is a handwritten structural exclusion under the stated hypotheses. It does not by itself prove the bounded-rank case impossible.
