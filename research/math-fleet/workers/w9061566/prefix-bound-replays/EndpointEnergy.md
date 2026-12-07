# Energy loss at the smallest and largest sums

Let $A$ consist of $t\ge2$ integers, each sum having at most seven ordered representations. Sort its distinct sums as $s_0<\dots<s_{m-1}$. The translates $\min A+A$ and $\max A+A$ meet only at $\min A+\max A$, so $m\ge2t-1$.

For every representation $a+b=s_j$, the distinct first coordinates $a$ give distinct sums $\min A+a\le s_j$. Thus $r(s_j)\le j+1$. The same argument with $\max A+a\ge s_j$ proves $r(s_j)\le m-j$. At each extreme the count is exactly one.

For a nonzero count $r\le5$, the slack $6r+7(r\bmod2)-r^2$ for $r=1,2,3,4,5$ is respectively $12,8,16,8,12$. When $t\ge6$, the first and last five sums are disjoint, each has count at most five, and both extreme sums contribute twelve. The total slack is at least $88$. When $2\le t\le5$, all $m\ge2t-1$ sums have count at most five, so their combined slack is at least $8(2t-1)+8=16t$. Therefore

$$
\sum_s r(s)^2\le6t^2+7t-\min(16t,88).
$$

Substituting this increased loss into the finite sliding-window calculation in `CapSevenSpacing.md` gives the following bound for ordered coordinates $a_i<\dots<a_j$ and $t=j-i+1$.

| $t$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $a_j-a_i\ge$ | 1 | 2 | 3 | 4 | 5 | 6 | 8 | 9 | 11 | 13 | 15 | 17 | 20 | 22 |

| $t$ | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $a_j-a_i\ge$ | 25 | 28 | 32 | 35 | 39 | 43 | 47 | 52 | 57 | 62 | 67 | 72 | 77 | 83 |

| $t$ | 44 | 48 | 53 | 54 |
|---|---:|---:|---:|---:|
| $a_j-a_i\ge$ | 195 | 233 | 286 | 297 |

The complete set of 53 rows from $t=2$ through $54$ is in `endpoint-all-sizes.json`, with replay output in `validation-endpoint-all-sizes.json`. Additional middle sizes give the following bounds.

| $t$ | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $a_j-a_i\ge$ | 89 | 95 | 102 | 108 | 115 | 122 | 130 | 137 | 145 | 153 | 161 | 169 | 178 | 186 |

| $t$ | 45 | 46 | 47 | 49 | 50 | 51 | 52 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $a_j-a_i\ge$ | 205 | 214 | 224 | 244 | 254 | 264 | 275 |

The integer dual parameters are in `endpoint-span-certificates.json`. Running `python check_endpoint_spans.py` reconstructs both sides at each row. The inequalities apply to every subset, without any interval-coverage requirement.
