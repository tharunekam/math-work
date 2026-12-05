# Prefix transplantation with a factor depending only on prefix cardinality

Write $d_n=\min_T\max_{1\le i\le n}a_i/i^3$ over normalized increasing integer $B_3$ rows $T=(a_1,\ldots,a_n)$ with $a_1=0$. Fix any normalized $m$-point $B_3$ prefix $P$, with maximum $M$ and price $c_P$. Let $d_{m+n}(P)$ be the optimal price for rows starting with that exact prefix. Put
$$
 B=1+m+\binom{m+1}2,\quad V=\binom{m+2}3,\quad
 R=8B^2+VB,\quad q=m+1,\quad L=6R+1,\quad Q_m=qL .
$$
For $n\ge2$,
$$
 d_{m+n}\ \le\ d_{m+n}(P)\ \le\ \max\{c_P,Q_m d_n\}. \tag{1}
$$
The factor $Q_m=O(m^6)$ is uniform in all numerical entries of $P$. The earlier residue proof in [PrefixTransplantation.md](PrefixTransplantation.md) gives the simultaneous bound with factor $4M+3$. Inequality (1) leaves the input tail length unchanged, and the construction is compatible with every truncation.

## A shared vertex determines a reduced signed representation

Let $T$ be a nonempty integer $B_3$ set, $u,v\ge0$ with $1\le u+v\le4$, and $z\in\mathbb Z$. A record consists of disjointly supported multisets $(I,J)$ in $T$, of sizes $u,v$, with $\sum I-\sum J=z$. Repetitions within either side are allowed. For each $a\in T$ there is at most one record containing $a$ on its positive side, and at most one containing it on its negative side.

To see this, compare two records $(I,J)$ and $(I',J')$ with $a\in I\cap I'$. The equality $\sum(I+J')=\sum(I'+J)$ loses one occurrence of $a$ from each side. The remaining sums have equal length at most three. Pad by copies of any fixed member of $T$ to length three and apply $B_3$. Adding back $a$ gives $I+J'=I'+J$ as multisets. Disjointness within each record says that $I,J$ are the positive and negative parts of the signed multiplicity function $I-J$. It equals $I'-J'$, so the two records coincide. Exchanging the two signs gives the other assertion.

## Online placement of the new values

Choose a residue $t$ modulo $q$ missed by $P$. Let $C$ be the first integer greater than $M$ in this residue, so $C\le M+q$. Given any normalized input row $a_i$, put
$$
 b_i=C+q(L a_i+r_i),\qquad 0\le r_i\le R.
$$
At step $i$ choose the least $r_i$ which keeps $P,b_1,\ldots,b_i$ a $B_3$ row. All trial values exceed $P$, and strict increase in $i$ holds because $L>R$.

Suppose a trial offset first creates a genuine collision. A triple with two new entries cannot equal a triple with three new entries. Reduction modulo $q$ would give $p+2t=3t$ for an old point $p$, contrary to the choice of $t$. If both triples have three new entries, approximate equality before assigning the offsets yields $|L(\sum a-\sum a')|\le3R<L$. Hence the unperturbed sums coincide and $B_3$ recovers exactly the same three indices. Two old-only triples are already unique.

For any remaining collision, let $O,O'$ be the multisets of old entries on its two sides and $k,l$ their respective numbers of new terms. Cancel the common new indices, leaving disjoint multisets of lengths $u=k-d,v=l-d$ for a common cancellation count $d$. Their total is at most four by the preceding exclusions. If both are empty, then $k=l$ and equal old sums of the same size at most three imply identical old multisets by padding in $P$.

For a fixed choice of $O,O',d$, every possible reduced record has unperturbed signed value $z$ satisfying
$$
 \left|qL z-\left(\sum O'-\sum O+(l-k)C\right)\right|\le3qR .
$$
The possible integers $z$ lie in an interval of length $6R/L<1$, independently of the trial offsets, their previous choices, or the diameter of $T$. Thus there is at most one possible $z$ per choice. Once the record is fixed, its offset equation is affine linear in the trial $r_i$, with nonzero coefficient whenever $a_i$ survives cancellation. Every newly invalid equality must contain $a_i$ after cancellation. Otherwise the remaining shorter equality, which still differs as a multiset equality, could be padded by old points to a pre-existing three-term collision. A fixed record can therefore exclude at most one value of $r_i$.

When both triples contain a new entry, $O$ and $O'$ each have size zero, one, or two, giving at most $B^2$ ordered choices, with at most four choices of $d$. Each choice permits at most two reduced records containing $a_i$ by the shared-vertex lemma. This accounts for at most $8B^2$ forbidden offsets. When exactly one triple is old-only, orient it on the right. There are at most $VB$ choices for the old multisets and no common new index. Any surviving $a_i$ is on the positive side, giving at most one record per choice. In total at most $R$ trial offsets are ruled out. Some element of $\{0,\ldots,R\}$ is always available. The least-choice rule works indefinitely and uses only the existing finite prefix. Given a tail value $b_i$, one recovers $a_i$ by taking the integer part of $(b_i-C)/(qL)$, since $0\le r_i<L$. Hence the truncation-compatible map is injective on the rooted tree.

## The finite minimax bound

Take an optimizing input row. Since $n\ge2$ and its second entry is at least one, $d_n\ge1/8$. For $m,i\ge1$ the difference $(m+i)^3-m^3-i^3$ is at least six. With $R\ge1$ and $L=6R+1$, this yields
$$
 q(R+1)\le Q_m d_n\big((m+i)^3-m^3-i^3\big).
$$
Combining $M\le c_Pm^3$ with
$$
 b_i\le M+q(R+1)+Q_m d_n i^3
$$
gives $b_i\le\max(c_P,Q_md_n)(m+i)^3$. The existing entries already meet $c_P$. This proves (1).

In particular, an unrestricted infinite cubic-bounded row of price $D$ would imply that every finite normalized $m$-point $B_3$ prefix extends at price at most $\max(c_P,Q_mD)$ (or take $D\ge1/8$). If its own price already exceeds $Q_mD$, that same price would suffice for an infinite extension. Conversely the rooted lower bound at any fixed depth transfers to an unrestricted one by (1) when it exceeds $c_P$. These are conditional implications for the open Erdős 41 root.

## A fifth-degree universal factor by averaging the tail tag

One can improve the asymptotic dependence in (1) to $O(m^5)$ while retaining the original bound when it is numerically smaller. Put $q=6\lceil m/3\rceil+1$, so $2m<q\le2m+5$ and $1,2,3$ are units modulo $q$. Among the at least $q-m$ unused residue classes choose $t$ minimizing the number of old-only versus mixed contexts allowed by reduction modulo $q$.

For a fixed old triple $O'$ and an old multiset $O$ of size at most two on the other side, the count $k=3-|O|$ lies between one and three. Equality with the old-only triple requires
$$
 kt\equiv\sum O'-\sum O\pmod q.
$$
At most one residue class can pass. Thus the sum, over the unused classes, of the numbers of allowed old-only contexts is at most $VB$. For the minimizing class at most $\lfloor VB/(q-m)\rfloor$ survive. Both-mixed contexts still cost at most $8B^2$, and $t$ remains absent from $P$. The previous proof applies verbatim with
$$
 R=8B^2+\left\lfloor\frac{VB}{q-m}\right\rfloor,\qquad L=6R+1,\qquad Q'_m=qL=O(m^5).
$$
Consequently $\min(Q_m,Q'_m)$ is another valid universal factor. The online injection and the unchanged coefficient of the prescribed prefix price both persist.
