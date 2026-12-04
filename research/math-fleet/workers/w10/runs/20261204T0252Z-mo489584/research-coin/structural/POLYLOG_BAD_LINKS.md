# Every rank-two bad-partner set has at most logarithmic-cubed growth

In the period-one, eventual-rank-three branch of MO489584, let \(R(n)\) be the unique shortest coin multiset, \(f(n)=|R(n)|\), \(A_2=\{n:f(n)\le2\}\), and \(N(X)=|S\cap[1,X]|\). The argument uses upper Banach density zero of \(A_2\), the previously proved multiplicity bound of two for every fixed positive difference of denominations, and distinct-coin subset augmentation. In particular **no four denominations form a four-term arithmetic progression**, whatever the step. The same arguments for bad-partner growth apply whenever these three properties hold, independently of any upper bound on \(N\).

## Equal-sum subsets force a progression of low ranks

For an optimal pair of total \(u\) let \(B(u)=\{s\in S:f(u+s)\le 2\}\). If every coin of a finite set \(E\) belongs to \(B(u)\), then \(f(u+\sum J)\le2\) for every \(J\subseteq E\). To verify the augmentation, suppose \(J\) is a smallest failing subset. It has at least two members. Appending any omitted member to a shortest representation after its deletion gives a representation of length at most three. Failure means the rank equals three, forcing all the members of \(J\) into its unique optimum. Removing them gives a representation of \(u\) with at most one term, a contradiction.

No \(B(u)\) can contain five mutually disjoint finite sets of the same positive total \(d\). Indeed fix their union \(E\). For every \(j=1,2,3,4\), subset augmentation gives \(f(u+jd)\le2\). For each \(s\in E\) it also gives \(f(u+jd+s)\le2\), using \(j\) entire sets that avoid \(s\)'s own set. At least one of the four positive integers \(u+jd\) has rank two. Otherwise all four are denominations, giving three different occurrences of the positive coin difference \(d\). At that new rank-two base the same \(E\) is still a subset of its bad partners. Iteration constructs an infinite increasing sequence in \(A_2\) with gaps at most \(4d\). This contradicts zero upper Banach density. The total \(d\) need not itself be a denomination.

## An absolute counting bound

Let \(X\ge2\) be an integer and \(L=\lceil \log_2(X^2+2)\rceil\). Any set of at least \(L^3\) different positive integers at most \(X\) contains eight mutually disjoint nonempty subsets with the same total. To see this, retain exactly \(L^3\) labels and partition them into groups of \(L\). Each group has \(2^L>X^2+1\) subsets, whereas all subset totals are in \([0,X^2]\). Thus two different subsets have equal totals. Cancel their intersection to obtain two disjoint subsets of a common positive total. Each first-round group now supplies such a pair of realizations of its weight.

Partition the resulting \(L^2\) groups into clusters of \(L\) groups. Within each cluster apply the same subset argument to the group weights. They need not be distinct: subsets here are subsets of the group indices. All weight sums remain at most \(X^2\), since the contributing groups have disjoint supports amongst the original distinct labels, and one may take a representative realization from each. After cancellation we have two disjoint index sets of equal positive weight. Each index set gives two disjoint realizations by consistently choosing the first or the second realization within each group. Thus each cluster gives four mutually disjoint realizations of its weight. Applying the argument once more to the \(L\) clusters gives eight. If \(L^3>X\), the antecedent is simply empty.

Combining the two steps proves, uniformly in all optimal pair totals \(u\),
\[
             |B(u)\cap[1,X]|<\lceil\log_2(X^2+2)\rceil^3.
\]

The same bound applies to the signed set \(T_2(u)=\{s\in S:s+u\ge0,\ f(s+u)\le2\}\) when \(u<0\) or \(f(u)\ge2\). The archived signed subset-augmentation lemma puts \(u+\sum J\) in \(A_2\) for every nonempty subset. From eight disjoint equal-total sets select six. Their common total \(d\) is at least \(-u\) when \(u<0\), since each nonempty set contains a coin at least \(-u\). Test \(j=2,3,4,5\) to make the new base positive and retain one unused set for every specified endpoint. The positive-difference bound gives a genuine rank-two base, after which the first argument applies.

## Direct cubic-root growth and representation asymptotics

All unordered triples in \(S\cap[1,X]\) of distinct coins with no matched pair either are optimal at their total (at most \(3X\) possibilities) or yield an optimal pair and a bad extra coin. There are \(O(N(X)^2)\) possible pairs and \(O(\log^3(2X))\) possible bad coins for each. Repeated-coordinate triples and triples containing a matched pair account for \(O(N(X)^2)\), using the one-mate property. Thus
\[
          N(X)^3\ll X+N(X)^2\log^3(2X),
          \qquad N(X)\ll X^{1/3}.
\]
For the second implication, either \(N(X)\) is at most a sufficiently large constant times \(\log^3(2X)\) or its cubic term absorbs the quadratic error. This proof of thinness does not require the separate weighted incidence calculation or the reflection-class theorem.

Consequently the total number of **ordered nonoptimal three-coin payments** up to amount \(X\) is \(O(X^{2/3}\log^3(2X))\). Every total of eventual rank three has exactly one shortest unordered triple. There are \(O(X^{2/3})\) lower-rank totals up to \(X\), and repeated-coordinate triples contribute \(O(X^{2/3})\). Therefore
\[
 \#\{(a,b,c)\in S^3:a+b+c\le X\}=6X+O(X^{2/3}\log^3(2X)).
\]
For \(F(t)=\sum_{s\in S}e^{-ts}\), partial summation gives \(F(t)^3=6/t+O(t^{-2/3}\log^3(2/t))\) for \(t\downarrow0\). In particular \(F(t)\sim6^{1/3}t^{-1/3}\), and Karamata's Laplace–Stieltjes Tauberian theorem yields \(N(X)\sim 6^{1/3}X^{1/3}/\Gamma(4/3)\). None of these statements bounds the largest number of disjoint primitive triple displays of one exceptional positive total, nor proves that the entire branch is empty.
