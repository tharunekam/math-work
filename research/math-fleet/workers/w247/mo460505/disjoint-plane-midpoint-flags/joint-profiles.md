# Counting local profiles and their extensions together

Let $n$ be the number of noncyclic planes in a putative 133-point Steiner triple system whose noncollinear triples generate 13-point planes. Let $N$ count ordered disjoint planes, a center, and a noncollinear triple in the first plane whose reflection about the center lies in the second. Then

$$N\ge 2{,}879{,}184+960n.$$

At least **20,245 distinct unordered plane pairs** must support these configurations. At least **660 physical planes** occur in the supporting pairs, and some center supports 21,648 ordered flags. The dependence on $n$ uses no assumption that the planes have the same isomorphism type.

## Counting by an exterior line

Fix a plane $P$ and an exterior line $M$ disjoint from it. Let $m$ be the number of lines of $P$ coplanar with $M$. In the 13 planes through $M$, the intersections with $P$ partition its 13 points into $m$ triples and $13-3m$ singletons. Exactly $2m$ of these planes are disjoint from $P$. In particular $0\le m\le4$.

Each of the $m$ lines paired to $M$ belongs to a unique local plane with it. Classify the pair by the multiplicities of its nine Steiner products in that plane, using the [two-model census](README.md). Write $b$ for the number of type-B pairs (three doubles) and $c$ for the number of type-C pairs (one triple). The other pairs are type A (two doubles).

For one ordered pair $P,R$ of disjoint planes, let $E,B,C$ count all its locally coplanar line pairs, its type-B pairs and its type-C pairs. When $R$ ranges over the planes disjoint from $P$ containing $M$, the selected line $M$ contributes $2m^2$, $2mb$ and $2mc$ to these three totals. Here the number of line pairs and the number of admissible second planes depend on the very same $m$.

There are exactly 2,120 choices of $M$ per $P$, and the sum of $m$ over them is 3,120. For the last count, choose one of the 26 lines of $P$, one of the twelve other planes through it and one of the ten disjoint lines within that plane. Summing profile counts over all $P,M$ gives

$$\sum b=1{,}248\cdot1{,}463+480n,\qquad \sum c=240n.$$

Indeed, each unordered pair of disjoint lines in a local plane has two orientations and twelve exterior choices of $P$ through its specified first line. The cyclic and noncyclic models have respectively 52 and 72 pairs of type B, and zero and ten of type C.

## The lower bound for triangles

The [third-moment argument](README.md) yields $3N_{PR}\ge4E+2B-C-169$ for each ordered plane pair, where $N_{PR}$ counts its reflected triangles. The contribution of $M$ to the sum of the first three terms is

$$8m^2+4mb-2mc\ \ge\ -24+28m+8b-4c.$$

The difference is $(m-2)(8m-12+4b-2c)$. It is nonnegative for $0\le m\le4$ and $b+c\le m$ (use $b\le1$ at $m=1$ and $c\le m$ when $m\ge3$). Summing, using the 240 disjoint partners of each $P$, gives

$$3N\ge1{,}463(-24\cdot2{,}120+28\cdot3{,}120-169\cdot240)
       +8(1{,}248\cdot1{,}463+480n)-4\cdot240n.$$

This is the asserted bound, ranging from 2,879,184 through 4,283,664. Dividing its universal part by 133 and rounding up gives the bound for some center.

## How many different plane pairs carry the flags?

Put $T=4E+2B-C-169$ for an ordered pair. We already have $T\le3N_{PR}$ and $\sum T\ge8{,}637{,}552+2{,}880n$. A pair carrying no flag has $T\le0$. For any pair the [65-edge physical-pencil bound](physical-pencils.md) gives $T\le6E-169\le221$. If $D$ unordered disjoint plane pairs carry a flag, the two orientations together give

$$442D\ge8{,}637{,}552+2{,}880n.$$

Parity gives a further bound when fewer planes are noncyclic. For fixed $P,R$ put $J=2E+B+C$, the total of $\binom{s_z}{2}$ over centers. The statistic $T$ is exactly $2J-169-3C$. When a nonsupporting pair has $C=0$, this is an odd nonpositive integer, hence at most $-1$. When such a pair has $C\ge1$, $T-C+1\le0$ as well. A supporting pair has $T-C+1\le222$.

To sum $T-C$, use

$$8m^2+4mb-4mc\ \ge\ -24+28m+8b-8c.$$

Its residual is $(m-2)(8m-12+4b-4c)$. The permitted values $m=0,1,2,3,4$ and $b+c\le m$ make the residual nonnegative. The coefficient of $n$ in the sum is $8\cdot480-8\cdot240=1{,}920$. The constant part of the sum of $T-C$ is the same as for $T$. Adding one for each of the $1{,}463\cdot240=351{,}120$ ordered disjoint plane pairs gives

$$444D\ge8{,}988{,}672+1{,}920n.$$

The two displayed bounds imply at least **20,245** unordered supporting pairs in every case and at least **29,075** when all planes are noncyclic. This uses the 65-edge bound directly and is independent of the recurrence that bounds the total triangles on each supporting pair. Run `node joint-profiles.cjs` to reproduce [the integer certificate](joint-profiles.json).

## Distribution among the physical planes

Fix $P$ and sum $T-C+1$ over its 240 disjoint partners. Each of the 312 external planes $Q$ meeting $P$ in a line $L$ contributes $8b_L-8c_L$ on the lower-bound side. Here $b_L,c_L$ count profiles B and C among the ten lines of $Q$ disjoint from $L$. The constant term for this fixed $P$ is $-24\cdot2120+28\cdot3120-168\cdot240=-3840$.

Truncate the weight of each local line at 56, setting $w(L)=\min(56,8b_L-8c_L)$. The local two-model enumeration gives the following census, with each ordered pair in the table written as $(b_L,c_L)$.

| Local plane | Multiplicity of each line profile | Sum of the 26 truncated weights |
| --- | --- | ---: |
| Cyclic | 13 of $(7,0)$, 13 of $(1,0)$ | 832 |
| Noncyclic | 6 of $(7,0)$, 3 of $(4,0)$, 3 of $(10,0)$, 1 of $(0,1)$, 9 of $(6,1)$, 3 of $(2,2)$, 1 of $(0,4)$ | 920 |

Write $Y_P=-3840+\sum w(L)$ over the 312 line intersections described above. A plane occurring in no reflected triangle has $Y_P\le0$ by the parity argument. For every plane $Y_P\le -3840+312\cdot56=13{,}632$. Each line of each local plane $Q$ occurs twelve times when summing $Y_P$ across the physical planes $P$. Hence if $H$ physical planes occur in the supporting pairs,

$$13{,}632H\ge\sum_PY_P=8{,}988{,}672+1{,}056n.$$

In particular $H\ge660$. The proof retains the separate upper cap on each individual line weight, since the noncyclic model also has lines of weight 80.

[JointProfileCertificate.lean](JointProfileCertificate.lean) gives a stand-alone candidate proof of the integer profile inequalities conditional on the stated geometric marginals. The local core Lean process was interrupted under host resource pressure before it emitted an acceptance or diagnostic. The exact arithmetic in the [checked JavaScript certificate](joint-profiles.cjs) remains reproducible independently.
