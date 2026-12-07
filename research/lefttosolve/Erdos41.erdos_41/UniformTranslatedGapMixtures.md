# A common old-anchor test for translated full-gap profiles

Let $A$ be an ordinary $B_3$ set of natural numbers, $D$ its full set of positive differences, $G(x)=|D\cap[1,x]|$ and $m(x)=|A\cap[1,x]|$. For a finite set of original sites $T$, and arbitrary nonnegative integers $q,R$, one has
\[
\sum_{a\in T}\{G(q+a+R)-G(q+a)\}\le 2R .
\]
For each contributing gap choose its endpoints $v\in A$ and $v+d\in A$. The positive signed output $d-a=(v+d)-v-a$ belongs to $(q,q+R]$. Three-term uniqueness determines its high site and unordered low pair. There are at most two choices for which low site is marked as the anchor, even for differences witnessed arbitrarily far beyond the tested interval. Positivity is essential in this argument. The checked finite signed-label theorem is **ForwardGapIncidences.translated**. The polynomial-diameter examples in **SharpTranslatedIncidenceWindows.md** attain $2R$ at every prescribed offset and width.

Assume $H\le p\,m(H)^3$ for every $H\ge n$. A nonzero original counting liminf implies such an integer floor. Set $b=8(p+1)$. If $s>0$ and $R=s^3\ge n$, use the disjoint bands
\[
 T_i=A\cap((s b^i)^3,(s b^{i+1})^3].
\]
Each has at least $s b^i$ sites, by the checked original anchor-band bound. Put $\Delta_q(a)=G(q+a+R)-G(q+a)$. The following three formulations all use the entire positive difference set.

1. For any integer $M>0$, take $k=2bM+1$. For **every** probability distribution $\mu$ on a finite set of nonnegative offsets, some original $a$ with $R<a\le b^{3k}R$ satisfies
   \[
    M^3a\,\bigl(\mathbb E_{q\sim\mu}\Delta_q(a)\bigr)^3<R^3 .
   \]
   The location bound is independent of the probabilities, their denominator, the number of shifts, and their magnitudes. The same proof works for arbitrary real probabilities on a finite set and then for any probability on the countable collection of shifts by summing nonnegative terms. The Lean source uses integer weights and a positive total.
2. For a given finite family $Q$, choose $k=2bM|Q|+1$. A single $a$ in the corresponding range satisfies the stronger inequality with $\sum_{q\in Q}\Delta_q(a)$ in place of the expectation. In particular, each individual shift at that one site satisfies the same small-increment bound.
3. The **same distribution on anchors** works in expectation for all offsets simultaneously. Choose a band uniformly among the first $k$ bands and a site uniformly in that band. For each $q$,
   \[
   \mathbb E_a\!\left[a^{1/3}\Delta_q(a)\right]
   \le \frac{b}{k}\sum_{i<k}\sum_{a\in T_i}\Delta_q(a)\le \frac{2bR}{k}.
   \]
   The first inequality uses $a^{1/3}\le b(s b^i)$ and $|T_i|\ge s b^i$. The second is the single signed budget on their disjoint union. Integrating this bound against any offset distribution gives the first assertion. Taking counting measure on $Q$ gives the second. Both statements are valid for $M=0$ as well, with strictness from $R>0$.

The moving-window retention and translated rank-clearance estimates concern different tests. Here $q$ shifts the physical argument of the *full gap count*, while the marked original site remains in the same unshifted band. For example, if a sequence of arbitrary translated full-gap profiles $G(q+x)-G(q)$ approximates a positive multiple of $x^{2/3}$ with a common positive lower coefficient on arbitrarily late cubic windows of every fixed aspect, the critical-power comparison excludes a positive original counting liminf. The offsets may grow arbitrarily fast compared with the selected window. This condition on the translated profiles still requires a separate argument for an arbitrary $B_3$ set.
