# Every square recurrence has a zero-free neighborhood on both sides of its first pole

Let k=m=n≥2, u=z/k, w=(1-u)⁻¹, and use the normalized square queue of
[square-terminal.md](square-terminal.md). Its finite triangular rows have
P(i,0)=1, P(i,d)=0 if d>i and
`x(i,d) P(i,d)=P(i-1,d)+((i-d+1)/k) P(i,d-1)`,
where x=1-d/i+[d(k-i)/(ik)]w. For u≠1 let S be the sum of the k
entries of the last finite row, i=k-1. The rational transform is the
nonzero factor ((k-1)!/k^(k-1)) w^(2k-1) times S. This note applies to
the continuation; the literal moment integral need not exist to the
right of its physical pole. The earlier square cap is recorded in
square-terminal.md and in the checked SquareCap.lean.

**Theorem.** For every complex u with 0<|1-u|≤1/[3k(k-1)], the entire
finite recurrence has nonzero pivots and |S|≥1/21. No assumption on
the real part, sign or magnitude of u is needed. At u=1 the normalized
factor S has removable value 1, not a zero.

Write l=k-i≥1. Since d≤i≤k-1, the triangle inequality applied in reverse gives

    |x(i,d)| ≥ [d l/(ik)] |w| - (1-d/i) ≥ 3dl-1.

This is positive for d≥1. We prove |P(i,d)|≤q(l,d)=(2/(3l))^d/d! by
first increasing i, then increasing d. The exterior is zero and q(l,0)=1.
The injection (i-d+1)/k belongs to [0,1]. It suffices to show

    q(l+1,d)+q(l,d-1) ≤ (3dl-1) q(l,d).

Dividing by the positive right weight q(l,d) leaves
(l/(l+1))^d+3dl/2≤3dl-1. If dl≥2, the power is ≤1 and
1+3dl/2≤3dl-1. If dl=1 both integers equal one and this is
1/2+3/2=2. This proves the induction.

At the last row, l=1, the d=1 term is bounded by 2/3 and the d=2
term by 2/9. The ratio for every transition from d≥2 to d+1 is
at most 2/9. Hence the whole tail has norm at most
2/3+(2/9)/(1-2/9)=20/21, proving the stated lower bound.
As u→1, |w|→∞ and all d≥1 entries of the finite triangle tend to zero
by the same defining recurrence (induction); the last sum therefore
tends to one. The only singularity of the rational transform in this
punctured disk's closure is its pole of order 2k−1 at the center.

**Consequence for genuine zeros.** Together with the adjacent-pole
sign-change proof for k≥3, the smallest positive real numerator zero r_k
satisfies 1/[3k(k-1)] < r_k−1 < 1/[k(k−2)]. Thus no constant factor
greater than one enlarges the numerator zero-free disk for all square
ranks. This does not settle whether the open unit disk is zero-free.

## A larger explicit cap from a geometric majorant

In fact 0<|1-u|≤5/[14k(k−1)] suffices with |S|≥1/871. This
improves the radius as well as removing the one-sided disk restriction.
Put C=14/5 and use the weights
q(l,0)=1 and q(l,d)=(10/(13l))(20/(87l))^(d−1) for d≥1.
Now |x|≥Cdl−1. For d=1 the scaled two predecessor weights sum to
l/(l+1)+(13/10)l. For l=1 this equals C−1; for l≥2 it is
≤1+(13/10)l≤Cl−1. For d≥2 their sum after division by q(l,d) is
(l/(l+1))^d+(87/20)l. When (l,d)=(1,2) this is 1/4+87/20=23/5,
equal to 2C−1. If l≥2 or d≥3, then Cdl−1−(87/20)l≥1, and the
power is ≤1. Hence these weights are supersolutions on every row.
At the terminal row the geometric tail has sum at most
(10/13)/(1−20/87)=870/871. In particular the lower bound on the
first real zero strengthens to r_k−1>5/[14k(k−1)].

These constants come from making the two exceptional transitions
(l,d)=(1,1),(1,2) exact; no optimality is claimed for the cap or its
quantitative norm estimate.
