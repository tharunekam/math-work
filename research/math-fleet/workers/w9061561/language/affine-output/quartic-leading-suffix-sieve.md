# Fixed-leading quartic reconstruction by signed decimal suffixes

No normalized quartic plateau with $s_3=32,48,52,68,92$ occurs in the A087597 cubic-output reduction, regardless of the other coefficients. Together with the [leading coefficients through 31](./quartic-leading-through-31.md), this excludes every original positive cubic leading coefficient $a_3=1000^t b$ with $1\le b\le111$ and $t\ge0$. The claims concern a fixed polynomial in the output index. The original A087597 infinitude question remains open.

## Upper and middle groups

We use the notation and mathematical bounds of the [fixed-leading proof](./quartic-leading-through-31.md). For $s_3$ a unit at five, only $g=\pm2$ remains by the [normalized valuation analysis](./CUBIC_LEADING_COEFFICIENT.md). Enumerating $B_6=5s_3^2$ from its known higher input digit eight gives possible $r_2=-E_6/2$ at $g=+2$, retaining $5\mid v=r_2/4$ and odd $v$. Simultaneously changing signs of $g,u,v$ supplies the other orientation. Read $B_5=10s_2s_3$ downwards for all even $1\le s_2\le115|r_2|$. This determines $u=-E_5/8$ and the upper digit $d_5$ of group four. Retain odd multiples of five for $u$. From every lower digit $d_3$ of group three, decode $E_3=-4uv$ to get $B_3$ and its upper digit $d_4$. The same exact necessary inequality as for leading 8 and 12 is
$$
75s_3s_2^2\le570s_3v^2+361B_3 .
$$

Since $E_3$ is divisible by 100 and has 2-adic valuation two, $B_3$ has valuation two as well. From $B_3=5(2s_1s_2+(2s_0+1)s_3)$ and odd $s_1$, we need $s_2\equiv2\bmod4$ when $8\mid s_3$ and $4\mid s_2$ when $s_3\equiv4\bmod8$. Each remaining row has the bounded linear equation
$$
W=(B_3/5-s_3)/2=s_0s_3+s_1s_2 .
$$
The positive odd $s_1$ are one explicit arithmetic progression, possibly empty, restricted by $s_1s_2\le W$. Each fixes $s_0\ge0$.

## Necessary congruences and exact final tests

For each sign $\eta=\pm1$ put $U=\eta u$, $V=\eta v$, and $g=2\eta$. Enumerate the possible terminal roots modulo 1000 as odd multiples of five. Four independently necessary tests must hold at a common residue $r$.

1. The canonical terminal argument is $N=(9-r_0^2)/8$, $a=N\bmod10$, $E_0=N-a$. Its first three absolute digits depend only on $r_0\bmod4000$. Enumerate all such classes and project to $r=r_0\bmod1000$ when those three digits match $5s_0(s_0+1)\bmod1000$.
2. From any lower digit of group one, the three low signed digits of $-rU$ must emit $5(2s_0+1)s_1\bmod1000$. Reflection of every digit permits the sign of $U$ to be dropped at this relaxed test.
3. From any lower digit of group two, $-2U^2-rV$ must emit $5(s_1^2+(2s_0+1)s_2)\bmod1000$.
4. From the already fixed digit $d_4$ at the bottom of group four, $-2V^2-2\eta r$ must emit $5(s_2^2+2s_1s_3)\bmod1000$.

A three-digit output uses all three positions including leading zeros. For signed argument $E$ and lower digit $d$, the next input digit is $c=(d+E)\bmod10$, the unsigned digit is $|c-d|$, and the remaining signed integer is $(E-(c-d))/10$. These first three steps depend only on $E\bmod1000$. The four lookups use a bit for each of the one hundred possible $r$ residues. All table address operations are integral. Both $s_0$ and $s_1$ advance by an integer along each progression, so the three-place screens repeat after one thousand progression steps.

For every surviving complete progression value, read the entire fourth unsigned word down from $d_5$, retaining exactly paths ending at $d_4$. Each yields
$$
r_0=(-E_4-2V^2)/(2\eta).
$$
Keep positive odd multiples of five satisfying $6r_0<19(2s_0+1)$. Decode the full terminal word from its true lower digit $a$ with this exact $r_0$, and compare it to $5s_0(s_0+1)$. The program further checks group one and group two with their actual seams if a candidate reaches them. These final terminal calculations and products use BigInt.

## Completed ranges

| $s_3$ | Possible $r_2$ at $r_4=8$ | Middle rows | Nonempty linear progressions | Arithmetic candidates before sign | Signed candidates after the modular tests | Exact fourth groups and positive roots | Exact terminals |
|---:|---|---:|---:|---:|---:|---:|---:|
| 32 | −2,540, −2,460 | 148,629 | 74,379 | 215,206,500 | 31,974 | 43 | 0 |
| 48 | −5,740, −4,740, 4,260 | 381,613 | 148,488 | 1,052,042,964 | 44,930 | 81 | 0 |
| 52 | −6,260, 3,260 | 246,169 | 114,779 | 767,228,890 | 1,254,140 | 4,320 | 0 |
| 68 | −11,540, −11,460 | 615,856 | 291,071 | 3,481,143,190 | 8,390,556 | 33,182 | 0 |
| 92 | −20,860, −19,140, −18,860 | 1,436,615 | 686,919 | 12,474,804,571 | 19,297,408 | 91,067 | 0 |

After the full initial upper-group sweep of normalized $32\le s_3\le111$, the unit-at-five phase leaves precisely these twelve upper rows at 32, 48, 52, 68 and 92. The only additional top rows in that range have $s_3=80$, $|r_4|=400$. Those rows are eliminated by the [independently verified bound for phase 400](./QUARTIC_PHASE_400_BOUNDS.md). The [replay](./quartic-leading-suffix-sieve.mjs) and its [exact output](./quartic-leading-sieve-results.json) record the independent full calculation. Use the [top-group enumerator](./quartic-leading-8-12.mjs) with arguments `--top-through 111` to reproduce the range boundary. This is an integer computation with proved finite bounds and does not claim a Lean kernel receipt.
