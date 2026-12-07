# A signed abelian model distinguishing h sites forces almost h/2 rare distances

Let A consist of n≥2 planar sites, let R count its positive distances occurring on at most n pairs, and let L be the maximum number of collinear sites. Suppose there is any map from A to an abelian group, with h distinct image values, taking equal original lengths to differences equal up to sign. No field, prime, injectivity, finite target or rarity hypothesis is imposed.

The following alternatives hold for every such A:
\[
 \begin{split}
 h&\le\max\bigl(28R+14,\,7\sqrt{nL},\,72^{1/3}n^{2/3}\bigr),\\
 \text{and either }\quad h^3&\le146n^2
 \quad\text{or}\quad
 2R\ge h-1-85(n/h)^2L.
 \end{split}
\]
In particular for every fixed α>0, if h≥αn then
\[
                R \ge h/2-O_{\alpha,\varepsilon}(n^{43/52+\varepsilon}).
\]
Thus the limiting coefficient of h is at least 1/2, and the regular n-gon with its cyclic vertex labels attains it. The published eventual-existence theorem of Dwij Mehta proves rarity divergence for all families, with a non-effective cardinality threshold. The present explicit inequalities address arbitrary cardinalities and give a linear rate for this class of labelings.

## Finite bounds with exceptional rare colors

Write M for maximum fiber size and t=n/h≥1. There are at most (n−2)/2 abundant distances whenever R≥1, and in general fewer than n/2 by pair counting. Every physical length is confined to one signed-difference bank. At most R banks contain a rare label. In any nonzero bank the pair count is at most Mn, even for a step of order two, by summing s_i s_(i+δ). Thus each bank containing only abundant distances has fewer than M physical colors. From a maximum fiber all outsiders in such a bank are equidistant from two pins of the fiber. Consequently n≤(1+2R)M+binom(M,2)L, since at most two neighboring fibers belong to any single signed bank.

If M≤ceil(6t)≤7t, this gives h≤7(1+2R)+(49/2)nL/h. Either h≤14(1+2R) or h≤7√(nL). If M>ceil(6t), choose 3r pins with r=floor(2t). Fewer than h/4 banks contain >r abundant distances. Excluding both these banks and those containing even one rare label leaves at least h/2−1−2R occupied outside labels whose individual observers see ≤r radii. Each such observer is the center of at least r pin triples. At most binom(3r,3)/r≤(9/2)r²≤18t² centers exist. Hence h≤4R+2+36t². If h>8R+4, then h³≤72n². These cases give the first bound.

For the sharper second alternative it suffices to consider R<h/2. The total number D of physical lengths is then less than n, by the abundant pair bound. Suppose M>ceil(12t). Choose 3r pins with r=floor(4t). Fewer than h/4 banks have >r physical lengths of any kind. At least h/2−1 different occupied outside labels are observers with at most r radii. As above h/2−1 ≤(9/2)r² ≤72t², giving h³≤146n². In the other case M≤ceil(12t)≤13t. Except for at most binom(M,2)L≤85t²L sites on pin bisectors, every outsider sees M distinct lengths. Its bank must contain a rare length by strict capacity. Each bank supplies at most two occupied outside labels, so h−1≤85t²L+2R, as desired.

## A sharp asymptotic with a positive density of different labels

For h≥αn and n large, the alternative h³≤146n² fails. If L≤n^(43/52+ε) insert it into the second alternative. Otherwise the planar heavy-line theorem in certificates/lattice-line-deficit/FOREIGN_EDGE_CHARGE.md supplies R≥(5/8−o(1))n, which eventually exceeds h/2. For each fixed ε it suffices to take 0<ε<9/52, since larger exponents weaken the claim. More generally, whenever h/n^(49/52+η)→∞ with any fixed η>0, these estimates force R≥(1/2−o(1))h. For the regular n-gon, label its vertices by Z/nZ in cyclic order. Equal chord lengths have equal differences up to sign; each chord has at most n unordered occurrences, and there are exactly floor(n/2) different lengths. This shows the coefficient cannot increase even among faithful surjective cyclic labelings.

The geometric mechanism is the finite bisector cover together with counting pin triples on shells. No use is made of an unproved universal rarity statement. The geometric and finite-combinatorial arguments are conventional; the original unrestricted first question is outstanding.
