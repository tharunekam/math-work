# Refining the rectangular bound

The independent proof reviewer obtained the following improvement of the constants in [the rectangular argument](rectangular-cayley.md). Assume $k\ge2$, $n\ge k$ and $m\ge8k^{5/2}$. The normalized matching transform has no zeros on the full open unit disk. Transposition allows the larger dimension to play the role of $m$. The condition is weaker than the earlier $k+12k^{5/2}$ cutoff reported by IbnouT in the problem brief. The argument here retains the same exponent, and the balanced case still requires a different bound.

Use $S=(7/2)\sqrt{k}$ for the first crossing of $s_i=|w_i|$ and set $h=4k^{5/2}/m\le1/2$. For a post-death holding with scale $b=a(1-g)$, $g\in[0,1]$, and $w=(1-au)^{-1}$, its modulus is $s/|1-g+gw|$. The inequality $\Re w>1/2$ gives
$$
 |1-g+gw|^2\ge1-g+g^2s^2\ge1-\frac1{4s^2}.
$$
For $2\le s\le S$, the post-death factor is therefore at most $4s/\sqrt{15}\le14\sqrt{k}/\sqrt{15}$. For $s<2$, the disk ratio bound from the original argument bounds it by $2s<4\le14\sqrt{k}/\sqrt{15}$ since $k\ge2$.

We have $m/k\ge8k^{3/2}\ge16\sqrt2>22$. Consequently, writing $M=m-k$, $(m/M)e^{k/M}\le(22/21)(21/20)=11/10$. With the new post-death estimate the stage-list bound becomes
$$
 |Q_{i,d}|\le\left[\frac{77}{5\sqrt{15}}\frac{k^{5/2}}m\right]^d\le h^d,
$$
as $77^2=5929<6000=(20\sqrt{15})^2$. This holds through every stage before the crossing.

After the first crossing at $S$, the disk ratio bound gives $s_i>(7/4)\sqrt{k}$. In the original proof, put $\tau=d/i$ and $c=1-i/m$. Now $\tau s_i^2>49/16$, $c\ge17/18$, and
$$
 c^2-\frac{2-c}{\tau s_i^2}>
 \left(\frac{17}{18}\right)^2-\frac{19}{18}\frac{16}{49}>\frac12.
$$
This recovers $|x|^2-1\ge\tau^2s_i^2/2$ with the new threshold. The tail injection bound becomes
$$
 \frac{(i-d+1)s_i}{m(|x|-1)}
 \le\frac{(16/7+\sqrt{2/k})\,k^{5/2}}{m}\le h.
$$
The same triangular induction gives $|Q_{i,d}|\le h^d$ at every stage. Summing the finite geometric series for $d\ge1$ proves the result, including equality in the dimension cutoff. The full-target Lean formalization remains open.
