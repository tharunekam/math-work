# Robust congruent sites up to the cubic modulus scale

Let $E\subset[t,t+L]\cap\mathbb Z$ be $B_3$, $n=|E|$, $L\le Dn^3$. Fix $0<\eta,\delta<1$. For all large $n$, **uniformly for every integer modulus $M\le c_{\eta,\delta,D} n^3$**, all but at most $\eta n$ reference vertices $a\in E$ have at least $c'_{\eta,\delta,D}L/M$ distinct sites $y=a+d$ such that
\[
  M\mid d,\quad c'_{\eta,\delta,D}L<|d|\le\delta L .
\]
Each site has at least $c'_{\eta,\delta,D} n$ pairwise vertex-disjoint ordinary witnesses $y=p_1+p_2+p_3-q_1-q_2$ in $E$. **All seven integers** $a,y,p_1,p_2,p_3,q_1,q_2$ are pairwise at distance exceeding $c'_{\eta,\delta,D}L$ in each witness. In particular each site is excluded from every $B_3$ extension of $E$. The cubic exponent is the natural upper endpoint: once $M$ exceeds the span of all possible signed triple differences there can be no nonzero such discrepancy.

This strengthens the natural-vertex-scale construction of [FinitePhaseFiveWitnesses.md](FinitePhaseFiveWitnesses.md) by matching entire triple sums and exploiting the true integer bound on proper shifts. The following finite version includes moving phase constraints and all constants needed to recover the assertion.

## Joint triple matching

Fix positive integers $w\le L$, $M$, $s\ge2$, $k\ge0$, a positive integer separation $r$, and arbitrary real $\alpha_1,\ldots,\alpha_k$. Set
\[
 B=M(2+\lceil 3L/w\rceil)s^k,\quad W=1+2w/M,\qquad
 \omega=\sup_z |E\cap[z-r,z+r]|\le4r^{1/3}.
\]
If
\[
 90 n^2\omega W+66 n^3+144n^3r/M
                         \ \le\ \eta^6n^6/(2B),                 \tag{1}
\]
then all but at most $\eta n$ vertices $a$ have at least $\eta^6n^3/(24B)$ distinct sites $y=a+d$ with
\[
     r<|d|\le w,\quad M\mid d,\quad
     \|\alpha_i d\|_{\mathbb R/\mathbb Z}\le1/s\quad(1\le i\le k).
\]
Each site has at least $\eta^6 n^4/(360BW)$ vertex-disjoint witnesses as above. All seven pairwise physical separations exceed $r$.

It suffices to show that every reference subset $S\subset E$ with $m=|S|\ge\eta n$ contains at least one such $a$. Form the $m^3$ ordered sums of triples from $S$, allowing repetition. Bin their locations into intervals of $w$ integer sites, label their residues modulo $M$, and partition every phase into $s$ half-open equal arcs. The number of joint bins is at most $B$, so at least $m^6/B$ ordered pairs of triples lie in the same bin. Designate the third entry of the second triple as $a$. For a row $(p_1,p_2,p_3;q_1,q_2,a)$ put $y=p_1+p_2+p_3-q_1-q_2$. Its discrepancy $d=y-a$ obeys all the tests, before enforcing nonzero separation.

## Excluding close entries at large moduli

At any integer value, an ordered signed sum with three positive and one negative entries (or the reflection) has at most $6n$ presentations: choose the isolated entry, and its value fixes the other triple. For two positive and two negative entries every **nonzero** value has at most $4n$ ordered presentations. At an old single gap all pair rows share the same third vertex across the two pairs, and it specifies the row; at a nongap the positive pair supports are disjoint by $B_3$. At zero at most $2n^2$ presentations suffice by pair uniqueness; we allow $4n^2$ below.

For each of the 15 pairs among the original six positions, there are at most $n\omega$ choices of inputs within $r$. For each choice the remaining four-variable subtotal belongs to an interval of length $2w$ in a specified residue class, so there are at most $W$ candidate values. All the ordinary bounded-multiplicity cases together cost at most $90n^2\omega W$. The exceptional value zero for a two-plus-two-minus subtotal occurs only when the removed two entries have opposite signs and their difference is congruent to zero modulo $M$. There are at most $n$ equal pairs and at most $2r/M$ ordered distinct such pairs within $r$: each nonzero signed integer difference occurs at most once by $B_2$. For the nine opposite-sign position pairs the additional cost is at most $36n^3+72n^2r/M$. This arithmetic control of the exceptional zero is essential near the cubic modulus.

Among the surviving rows $y=a$ is impossible by $B_3$ and distinctness. For $0<|y-a|\le r$, the nonzero difference is one of at most $2r/M$ multiples of $M$. At any prescribed signed triple difference there are at most $6n^3$ ordered rows. This exclusion therefore costs at most $12n^3r/M$.

Finally fix $a$ and one of the five used vertices $u$, and exclude $|y-u|\le r$. In the short interval for $y$ there are at most $1+2r/M$ candidate sites congruent to $a$. When $u$ is negative the remaining four inputs have three-plus-one-minus signs, with at most $6n$ presentations for each $y$. When $u$ is positive the subtotal has two signs of each kind and is $y-u$. The case $y=u$ is impossible after the original six were separated: pair uniqueness would identify the remaining positive and negative pairs despite the four being distinct. Nonzero values again cost at most $6n$. Over all five positions the cost is at most $30n^3(1+2r/M)$. Summing these losses and using $n^2\le n^3$ gives the left side of (1). At least $\eta^6n^6/(2B)$ valid ordered rows remain.

Some $a\in S$ thus has at least $T=\eta^6n^5/(2B)$ valid rows. There are at most $W$ output sites. Those with fewer than $T/(2W)$ rows use at most $T/2$ rows. Each site contributes at most $6n^2$ ordered five-vertex presentations, since its two negative entries fix the positive triple. This proves the count of sites. At a retained site each five-element support corresponds to at most 12 orderings (the full sum fixes its negative pair by $B_2$). A given vertex lies in at most $3n/2$ such supports. When positive it fixes a proper pair shift with at most $n/2$ rows, and when negative its partner fixes the positive triple. Greedy matching yields at least $T/(180nW)$ disjoint witnesses, as asserted.

## Scales allowed by the bound

Take $w=\lfloor\delta L\rfloor$ and write $K=s^k$. Triple packing gives $L\gg n^3$ for large $n$, while $L\le Dn^3$. Thus $B\ll_\delta MK$ and, if $M\le w$, $BW\ll_{\delta,D}K n^3$. For sufficiently small constants depending on $\eta,\delta,D$, condition (1) holds whenever $MK\le c n^3$, $K\le c n$, and
\[
                    r=\lfloor c'(n/K)^3\rfloor\ge1 .
\]
Indeed, after dividing by $\eta^6 n^6/B$, the three error groups are bounded by constants times $K\omega/n$, $MK/n^3$, and $Kr/n^3$. Decrease $c,c'$ to obtain (1); in this range $M\le w$ follows by the same choice. The guaranteed site count is $\gg n^3/(MK)$ and the matching at every such site is $\gg n/K$. For $k=0$ this gives the uniform cubic-modulus result with fully macroscopic separation even when $M\gg n^2$. For $K=n^\theta$, $0<\theta<1$, it gives $\gg n^{1-\theta}$ disjoint witnesses with separation $\gg n^{3(1-\theta)}$ while accommodating moduli up to a small constant times $n^{3-\theta}$. The conclusion is about nearby excluded sites in the same arithmetic class; the reference vertices themselves remain valid members of $E$.
