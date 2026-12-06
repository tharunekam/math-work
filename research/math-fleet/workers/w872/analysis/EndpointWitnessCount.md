# Descending exchanges and cubic witness counts for Erdős 241

## A finite reduction of the interval upper bound

Let $A$ be a finite set of integers with unique sums of three-element multisets, including repeated labels. For $a<b<c$ in $A$, put $w=a+c-b$. Then $a<w<c$ and $w\notin A$. Indeed, $w+b=a+c$ would violate uniqueness of unordered pair sums if $w\in A$. Pair uniqueness follows from triple uniqueness by adding the same label on both sides.

Replace $c$ by $w$ whenever the new set is still $B_3$. This preserves cardinality, stays between the original extreme labels, and decreases the sum of the elements by $b-a>0$. In a fixed integer interval the process terminates. Call a set *terminal for these exchanges* if every such replacement fails.

For every $N$ and every admissible $A\subseteq[1,N]$, a terminal set of the same size lies in $[1,N]$. The sharp eventual cubic upper bound on terminal sets is therefore equivalent to the bound on all sets, with the same constants and thresholds. In the notation of W34IntervalRoot, the terminal version of UniformCubicUpper is equivalent to the original, and the verified lower-bound bridge applies. Whether exchanges preserve the Fourier or spread constraints of a separately selected extremizer is not required here.

W34Signed proves uniqueness of signed representations, W34FiniteRecords gives interval comparison, and W34RecordPerturbation obtains collisions from shortening whole-set models. The downward swap at fixed interval length and its application to all $\binom m3$ sites below use a different selection of the finite extremizer.

## Distinct sites and primitive collisions

Write $m=|A|$. All $\binom m3$ integers $w=a+c-b$ from increasing triples are distinct. Move the negative terms of two signed representations to the opposite sides. Uniqueness of three-term multiset sums forces the negative labels to agree, because each differs from both positive labels in its own representation. The unordered positive pairs then agree. Ordering fixes the roles of $a$ and $c$.

Suppose $A$ is terminal and fix one such triple. Put $C=A\setminus\{c\}$. Cancel the common entries of a pair of colliding triples in $C\cup\{w\}$ and put the copies of $w$ on the left to obtain

$$
p w+\sum X=\sum Y,\qquad |X|=k-p,\quad |Y|=k,\quad 1\le p\le k\le3.
$$

The old multisets $X,Y$ are disjoint and supported in $C$. Equal multiplicities of $w$ would give equal-sized sums of at most three old terms, contradicting $B_3$ after padding. The case $(p,k)=(1,1)$ would give $w\in A$. The case $(1,2)$ would give $w=y_1+y_2-x$. Its unique unordered positive pair in $A$ contains $c$, which was removed.

Two exceptional types can be counted over all sites. The case $(2,2)$ requires $w$ to be the integer midpoint of two distinct labels of $A$, and $(3,3)$ requires the integer centroid of a nonconstant triple multiset of $A$.

Let $P_2$ and $P_3$ count these distinct integer midpoints and centroids. If $s_0,s_1$ are the parity counts and $n_0,n_1,n_2$ the counts modulo three, then

$$
P_2=\binom{s_0}{2}+\binom{s_1}{2},\qquad
P_3=\sum_{i=0}^2 \binom{n_i+2}{3}+n_0n_1n_2-m.
$$

For the second identity, a triple with sum divisible by three either has all residues equal or one of each. Distinct multiset sums give distinct centroids. Only the $m$ constant triples have centroid in $A$, by uniqueness. The midpoint proof uses pair uniqueness. Subtracting both counts is valid even if their sets overlap or an exceptional site has other witnesses.

At least $J=\max(0,\binom m3-P_2-P_3)$ distinct sites consequently have a witness with $k=3$ and $p\in\{1,2\}$. Writing $T_j(C)$ for the set of $j$-term multiset sums of $C$, at least one of

$$
 (w+T_2(C))\cap T_3(C),\qquad (2w+C)\cap T_3(C)
$$

is nonempty at each nonexceptional site. The deletion of the specific largest label $c$ is essential to the condition.

## Counting distinct identities in the original set

Substitute $w=a+c-b$ to obtain $pa+pc+\sum X=pb+\sum Y$, and cancel common labels again. The original order is $h_0=3+p$. The left side has exactly $p$ copies of $c$ and the right side has none. The identity remains nontrivial, so its reduced order $h$ satisfies $4\le h\le3+p$. At most $p-1$ terms cancel. Consequently $a,c$ survive on one side and $b$ on the other.

Let $R_4$ be the number of unordered reduced equal-sum identities of order four, each written as two disjoint four-label multisets. Let $R_5^*$ count unordered reduced order-five identities admitting an orientation $2a+2c+x=2b+y_1+y_2+y_3$ with $a<b<c$. Then

$$
 48R_4+4R_5^*\ \ge\ J .
$$

At order four there are two orientations, at most $\binom42$ choices of positions for the increasing pair $a,c$ on one side, and at most four positions for $b$ on the other. At order five, $p=2$ and there was no second cancellation. The two distinct repeated labels on the first side determine $a,c$ in increasing order. At most two labels on the opposite side have multiplicity at least two and can be $b$. This gives at most four assignments including both orientations.

## A uniform proportion on late records

Suppose $m=f(N,3)$ and $N$ is a regularized record for $K\ge1$ in the sense of W34FiniteRecords. Choose a terminal maximizer as above. Compressing any residue class modulo three puts a $B_3$ set of size $n_i$ into an interval of length at most $\lceil N/3\rceil$. Record comparison gives

$$
\alpha=\max_i(n_i/m)\le
\left(\frac{\lceil N/3\rceil+K}{N+K}\right)^{1/3}.
$$

For $N\ge200K$, $\alpha<7/10$. Indeed $\lceil N/3\rceil+K\le(41/120)N$ and $41/120<(7/10)^3$. Put $x_i=n_i/m$. The fraction of ordered triples of labels whose sum is divisible by three satisfies

$$
P=\sum_i x_i^3+6x_0x_1x_2
\le\frac{1+2((3\alpha-1)/2)^3}{3}.
$$

Write the two frequencies other than the largest as $y,z$. The left side equals $\alpha^3+(1-\alpha)^3+(9\alpha-3)yz$. As $\alpha\ge1/3$, the maximum at fixed $\alpha$ is attained at $y=z$. Expansion gives the displayed inequality. In particular $P\le1777/4000$ for a late record.

The centroid formula gives $P_3=(Pm^3+3\sum n_i^2-4m)/6$. Using $P_2\le\binom m2$ and $\sum n_i^2\le m^2$ gives

$$
J\ge \frac{2223}{24000}m^3-\frac32m^2 .
$$

As $m$ grows, at least $55.575\%$ of the indexed triples of a late terminal record force order-four or order-five identities of the stated form, up to an $O(1/m)$ error in the proportion. At small $m$ the exact finite exceptional-site formula is preferable.

## Additional sites for a minimum-sum maximizer

Choose a maximizer of least sum in $[1,N]$. For $a<b<c$ with $a+b>c$, there is a second downward move $b\mapsto a+b-c$. Its new label is at least one and less than $a$. This move must fail. Its signed representation has negative label $c$, whereas the original site for this sorted triple has negative label $b$. Signed uniqueness distinguishes every site in both families. Alternatively, allowing both kinds of downward move in the descent gives a common terminal set of the same size as any input. A terminal set for only the first move need not be terminal for the second.

If $t$ is the number of increasing triples with $a+b>c$, the lower bound on distinct nonexceptional sites becomes $\max(0,\binom m3+t-P_2-P_3)$. Each move removes the larger positive label of its signed representation. The witness argument still applies because that label is absent after deletion. In the order-five count, allow any three distinct marks in the indicated roles, dropping the stipulation that the negative mark lies between the two positive marks. The two positive labels and the opposite negative label determine the site and its type, so the multiplicity bounds remain 48 and 4.

For a finite one-shell bound, let $u=|A\cap(N/2,N]|$. Every triple in that shell contributes to $t$, so $t\ge\binom u3$. Prefix comparison at a late record gives

$$
 u \ge m\left(1-\left(\frac{\lfloor N/2\rfloor+K}{N+K}\right)^{1/3}\right)
 \ge m\left(1-(101/201)^{1/3}\right).
$$

The last inequality uses $K/N\le1/200$. These sites share the same midpoint and centroid budget with the original sites. The added count is a lower bound on distinct blocked positions and may include another position arising from a previously counted sorted triple.

## The remaining scale obstruction

Let $r_4(t)$ count unordered four-label multisets in $A$ with sum $t$, and $Q=\binom{m+3}{4}$. At most $4N-3$ possible sums occur for $A\subseteq[1,N]$. Two distinct representations at the same sum have disjoint support because a common label would yield two equal triple sums. Cauchy–Schwarz gives, without any extremal assumption,

$$
 R_4=\tfrac12\left(\sum_t r_4(t)^2-Q\right)
 \ \ge\ \tfrac12\left(\frac{Q^2}{4N-3}-Q\right).
$$

If $m^3/N$ stays bounded below by a positive constant as $m$ grows, this already forces $\Omega(m^5)$ order-four identities. A lower bound of order $m^3$ on the aggregate count does not distinguish leading constant one. The pointwise condition requires a witness for each specified triple after *its own* largest label is deleted, with the increasing labels in their specified roles and with the multiplicity patterns above. A proof that all sets above cubic density $1+\varepsilon$ at sufficiently large $N$ admit at least one descending exchange would settle the upper bound through the reduction in the first section. Existence of such an exchange remains open.

## Independent finite check

The companion Python script verify_endpoint_witness_count.py enumerates the $B_3$ subsets of $\{0,\ldots,23\}$ containing zero and of size three through five. It found 932 such sets, 69 terminal sets, and 90 indexed order-four/five witnesses after excluding all midpoint and centroid sites. With both downward moves it found 67 terminal sets and 92 indexed witnesses after exclusions. It checks the injection of signed sites, the exact exceptional-site formulas, the witnesses, and the bounds on assignments per relation. The general results here are written proofs. An official Lean receipt for the Erdős 241 root remains outstanding.
