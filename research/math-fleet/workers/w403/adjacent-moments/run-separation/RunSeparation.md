# Binary carries in the adjacent factorial-moment problem

Write $W_b(T)$ for the rising-factorial moment of the distinct weights $2^{i+1}$ indexed by $i\in T$. In the formulas below $m=|T|$, $r=\min T$, $w=\max T-r$, and $M=2^{r+1}$. Define the ordinary mask of a support to be the sum of its weights.

**Run exclusion.** Suppose $m\ge5$, $w\le r$, and every two maximal consecutive runs in $T$ have at least two absent indices between them. Then $W_1(S)\ne W_3(T)$ for every ordinary support $S$, regardless of its cardinality.

**One- and two-carry exclusion.** Suppose $m\ge5$, $w\le r$, every maximal run in $T$ has length at least two, and at most two gaps have exactly one absent index. The same conclusion holds whenever $S$ and $T$ have the same cardinality parity. Both the length and the positions of the runs are unbounded.

In a collision the two minimum weights agree. Each weighted sum less its constant term has that minimum 2-adic valuation, since the parameter $b$ is odd and the first weight is unique. With all weights multiples of $M$, all but the first multiples of $2M$, the insertion recurrence gives $W_b(Q)=1+b\sum Q+4M^2n$ for odd $b$. TwoExtraBits.lean verifies this refinement for arbitrary lists. Thus every bit below weight $4M^2$ in $3\sum_{i\in T}2^{i+1}$ is forced in $S$. If this integer's support is $P$, its largest exponent is at most $r+1+w+2<2(r+1)+2$. Hence $P\subseteq S$, and every extra weight is at least $4M^2$.

Multiplication of the mask by 3 sends a singleton weight $x$ to the two weights $x,2x$. In a run of length $l\ge2$ it replaces the second weight by one $l$ exponents higher. Indeed $3(2^l-1)=(2^l-1-2)+2^{l+1}$. This identity applies at every origin. If at least two indices are absent between successive runs, their resulting bits are disjoint. The length of the forced list is at least $m$, and its product is at least $2^m\prod T$. RunMasks.lean proves the doubling-mask calculation and both exponent/cardinality bounds before disjointness is used.

For all positive weights at least 4, the separately verified leading-term bound gives $3W_3(T)<4(m+2)!\prod T/2$, and $W_1(S)\ge |S|!\prod S$. The width and cardinality assumptions ensure $M\ge4$. Since $2(m+1)(m+2)\le3\cdot2^m$ for $m\ge5$, the preceding product and cardinality conditions imply $W_3(T)<W_1(S)$. RunLeading.lean proves this comparison directly from LeadingMoment.lean on the same worker branch.

For the second statement let $g\in\{0,1,2\}$ be the number of gaps with one missing index. After the initial per-run transformation, each such gap creates a single repeated bit at the start of the latter run. The next bit, originally the second bit of that latter run, is vacant. Carrying fills it and creates no further carry. The carry positions are different and lie in disjoint pairs of adjacent positions. For normalized offsets $u_j$ of the latter runs, one therefore obtains
$$
 |P|=m-g,\qquad
 \frac{\prod P}{\prod T}=
 \frac{2^m}{M^g\,2^{\sum_j(u_j-1)}}.
$$
Here $1\le u_j\le w-1$. If $h=|S\setminus P|\ge g$, each extra weight is at least $4M^2$, while each denominator factor $M2^{u_j-1}\le M^2$. Consequently $|S|\ge m$ and $\prod S\ge2^m\prod T$, giving the same strict lower bound. Otherwise parity forces $g=2,h=0$. Since $m\le w+1\le r+1$, $2^m\le M$ and the displayed formula implies $\prod P\le\prod T$. The ordinary upper leading bound, now for $P$, gives $W_1(P)<4(m-2)!\prod T/3<(m+2)!\prod T/2\le W_3(T)$. This excludes the last case.

SeparatedTheorem.lean now proves the entire first exclusion for arbitrary finite sorted ordinary supports in the moment-recurrence representation. Its dependency audit lists only propext, Classical.choice and Quot.sound. The written argument supplies the one- and two-carry extension. This is a partial result on the open adjacent-support target.
