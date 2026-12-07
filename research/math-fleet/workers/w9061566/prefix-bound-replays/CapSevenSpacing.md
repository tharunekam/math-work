# Diameter bounds at ordered representation cap seven

Let $A$ be a set of $t\ge2$ distinct integers, and suppose that every integer has at most seven ordered representations as a sum of two members of $A$. The following table gives a certified lower bound on $\max A-\min A$.

| $t$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Diameter ≥ | 1 | 2 | 3 | 4 | 5 | 6 | 8 | 9 | 10 | 12 | 14 | 16 | 19 | 21 |

| $t$ | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Diameter ≥ | 24 | 27 | 31 | 34 | 38 | 42 | 46 | 51 | 56 | 60 | 66 | 71 | 76 | 82 |

| $t$ | 44 | 48 | 53 | 54 |
|---|---:|---:|---:|---:|
| Diameter ≥ | 194 | 232 | 285 | 296 |

For ordered elements $a_0<\cdots<a_{k-1}$, the same table gives a lower bound for $a_j-a_i$ with $t=j-i+1$. Every subset inherits the representation cap. No coverage assumption or external table is used here.

## Energy and integer occupancy

To prove a proposed lower bound $D+1$, translate the set into $[0,D]$ and derive a contradiction. Write $r_s$ for the ordered sum counts and $d_h$ for the number of pairs with positive difference $h$. Then

$$
P=\sum_{h=1}^D d_h=\binom t2,\qquad
E=\sum_s r_s^2=t^2+2\sum_{h=1}^D d_h^2.
$$

For the energy identity, the equation $a+b=c+d$ is equivalent to $a-c=d-b$; the zero-difference term contributes $t^2$ and the two signs of each positive difference contribute equally. For $0\le r\le7$, one has $r^2\le6r+7(r\bmod 2)$. Exactly $t$ sum counts have odd parity, from the $t$ diagonals. At twice the minimum and twice the maximum, the count is exactly one and the inequality has slack twelve. These sums are distinct because $t\ge2$. Summing gives

$$
\sum_h d_h^2\ \le\ (5t^2+7t-24)/2.
$$

Fix a window length $w$ and let $z_i$ count the elements in each of the $D+w$ intervals of length $w$ with left ends $-(w-1),\ldots,D$. Every point occurs $w$ times, and two points at distance $h$ occur together in $\max(0,w-h)$ windows. Thus

$$
\sum_i z_i=wt,\qquad
\sum_i z_i^2=wt+2\sum_h\max(0,w-h)d_h.
$$

In the index order $i=0,\ldots,D+w-1$ used by the checker, $z_i\le\min(t,w,D+1,i+1,D+w-i)$. To obtain a lower bound on $\sum z_i^2$, take the $wt$ smallest marginal costs $1,3,5,\ldots,2b_i-1$ pooled over these coordinate ceilings $b_i$. Their sum is a lower bound because each actual integer occupancy of size $j$ uses the first $j$ marginal costs in its coordinate. After subtracting $wt$, dividing by two and rounding upward, write $C$ for the resulting bound on $\sum_h\max(0,w-h)d_h$.

## Finite dual inequality

For integers $S>0$, $u$, and $v\ge0$, put $q_h=u+v\max(0,w-h)$. Since $0\le d_h\le b_h'=\min(t-1,D+1-h)$,

$$
S\sum_h d_h^2
\ \ge\
uP+vC+\sum_{h=1}^D \min_{0\le d\le b_h',\ d\in\mathbb Z}
                  \bigl(S d^2-q_h d\bigr).
$$

This follows by adding and subtracting $q_h d_h$ and using the two mass bounds. For $t=29$ and $D=81$, take $w=31$, $S=64$, $u=576$, $v=17$. The occupancy calculation gives $C=3328$. The displayed lower bound is $141465$, while the sum-energy upper bound gives $140288$. Thus 29 points require diameter at least 82.

Smaller rows sometimes follow from elementary counting alone. For an unordered pair of distinct members, sum $s$ has at most three choices under the cap and at most $\lceil\min(s,2D-s)/2\rceil$ in the containing interval. If the sum of these capacities over $1\le s<2D$ is less than $P$, that already excludes diameter at most $D$. The simplest rows use the order bound $D\ge t-1$.

The arguments and arithmetic certificates are in [span-certificates.json](span-certificates.json), [check_spans.py](check_spans.py), and [validation-spans.json](validation-spans.json). Run the Python file to reproduce all 32 rows in exact integer arithmetic.
