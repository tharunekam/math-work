# Exact test for a rounded graft against every possible donor

Let $F\subset[0,T]\cap\mathbb Z$ be a finite nonempty $B_h$ set, $h\ge2$, and fix $C=(h+1)(T+1)$. For $1\le k\le h$ write $S_k=(h-k)F+kC$. Take any real $\lambda\ge1$. We characterize whether
$$F\cup\{C+\lfloor\lambda b\rfloor:b\in B\}$$
is $B_h$ **for every** $B_h$ donor $B\subset\mathbb N_0$. All repetitions of summands are allowed.

* For a reduced rational $\lambda=p/q$, a bad donor exists if and only if there are $s\in S_k$, $t\in S_l$, and a nonzero integer $z$ with
$$-l(q-1)\ \le\ q(s-t)+pz\ \le\ k(q-1).$$
* For irrational $\lambda$, the exact condition for a bad donor is
$$-l\ <\ s-t+\lambda z\ <\ k$$
with the same finite tag choices and a nonzero integer $z$.

Each tag pair requires only an interval comparison for the integer $z$, of width at most $2h$. For rational slopes the proof produces a normalized bad donor of at most $2h+1$ sites and diameter $O_h(q(q+|z|))$. It extends to an infinite donor by taking subsequent sites larger than $h$ times the preceding maximum. Thus the criterion is equally valid when donors must be normalized and infinite. [Uniform bounds on good slopes](UniversalRoundedPrefixGraft.md)

## Why every collision is detected

Purely old $h$-sums cannot meet sums containing a donor because $C>hT$. In a remaining equality write $k,l\ge1$ for the two donor counts and $z$ for the difference of their original sums. For rational $\lambda=p/q$, multiplying by $q$ gives
$$q(s-t)+pz=\sum_{i=1}^k (px_i\bmod q)-\sum_{j=1}^l(py_j\bmod q).$$
For an irrational slope use fractional parts instead. This proves the displayed bounds. If $z=0$ and $k\ne l$, then $|s-t|>h$ by the translation and the fractional sum difference has magnitude less than $h$. If $z=0$ and $k=l$, the $B_h$ property identifies the two donor multisets. Their rounded multisets agree, and the old multisets agree by the seed property. Thus a nontrivial collision always has $z\ne0$.

## Constructing a finite donor from a rational obstruction

Choose old multisets giving $s,t$ and set $E=q(s-t)+pz$. Write $d=k+l$. Give the first $k$ coordinates sign $w_i=1$ and the final $l$ coordinates sign $w_i=-1$. The interval of permitted $E$ is precisely the set of signed sums of $d$ independently chosen integers $r_i\in[0,q-1]$, since each positive or negative interval of integers has no gaps. Solve $pa_i\equiv r_i\bmod q$ for $i<d$, with $0\le a_i<q$. For $q=1$ take $a_i=0$. Set
$$a_d=\sum_{i<d}w_i a_i-z.$$
Then $pa_d\equiv r_d\bmod q$ by the defining equality for $E$, and $\sum_i w_i a_i=z$.

Choose $d-1$ different powers of $4h+1$ with exponents $0,\ldots,d-2$ as the positive integers $v_i$ for $i<d$, putting the largest power in a positive slot. Set $v_d=\sum_{i<d}w_i v_i>0$. If integers $c_i$ satisfy $\sum|c_i|\le2h$ and $\sum_i c_i v_i=0$, substitution of $v_d$ gives a relation on the distinct powers with coefficients $c_i+w_i c_d$. Each coefficient has absolute value at most $2h$. Successive reduction modulo $4h+1$ implies all are zero. Hence $c$ is an integer multiple of $w$.

Put $H_0=\max_i|a_i|$ and $M=(2h+1)(H_0+1)$. The donor coordinates $b_i=qMv_i+a_i$ are positive. A vanishing short combination $\sum c_i b_i=0$ with $\sum|c_i|\le2h$ forces $\sum c_i v_i=0$, since the total lower-coordinate magnitude is at most $2hH_0<qM$. Thus $c=e w$ and $0=e z$ implies $c=0$. The $d$ donor sites are distinct and adjoining 0 gives a genuine $B_h$ set, including all comparisons with repeated zeros. Their prescribed raw signed sum is $z$, and their residues are precisely $r_i$. The displayed scalar equality gives an actual equality of rounded mixed $h$-sums. Their donor sites are disjoint on the two sides and the map is strictly increasing, so this is a nontrivial equality. Finally $H_0\le (d-1)(q-1)+|z|$ and $\max v_i=O_h(1)$ give the diameter bound.

## Irrational slopes

Let $E=s-t+\lambda z\in(-l,k)$. Choose $\tau_i\in(0,1)$ with $\sum w_i\tau_i=E$. Use the same leading integers $v_i$ as above. Fix sufficiently small phase intervals around $\tau_i$. For $i<d$ choose integers $b_i$ within bounded distance of $Mv_i$ with $\{\lambda b_i\}$ in their prescribed phase intervals. This is possible uniformly in $M$ for fixed intervals, by density of irrational rotation and the finite-subcover argument for a compact circle. Set $b_d=\sum_{i<d}w_i b_i-z$. Its phase is close to $\tau_d$ because $E-\lambda z=s-t$ is integral. The error intervals can be chosen so small that all phases stay in $(0,1)$ and the signed phase sum differs from $E$ by less than one. Their difference is an integer, hence the phase sum is exactly $E$. As $M$ grows, all sites become positive and their bounded lower-coordinate errors exclude every short relation except a multiple of $w$, which again cannot vanish since $z\ne0$. This constructs a normalized bad donor for every strict irrational obstruction.

For rational inputs the associated code finds the old multisets and $z$, synthesizes the actual donor by the construction above, and checks both sides as integer $h$-multisets. [Exact test and donor constructor](exact_rounded_graft.js)
