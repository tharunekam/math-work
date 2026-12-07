# Fixed-leading quartic reconstruction by signed decimal suffixes

No normalized quartic plateau with $s_3=32,48,52,68,92,112,132,148,152,168,188,192,208,212,288,292,332,348,368$ occurs in the A087597 cubic-output reduction, regardless of the other coefficients. Together with the [leading coefficients through 31](./quartic-leading-through-31.md), this excludes every original positive cubic leading coefficient $a_3=1000^t b$ with $1\le b\le387$ and $t\ge0$. The claims concern a fixed polynomial in the output index. The original A087597 infinitude question remains open.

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

## Additional residue and interval checks for larger leading coefficients

The executable supports several independent necessary filters. The first receipts use only the three-place test above. Its four-place extension uses the same four groups modulo 10000. For every common terminal-root residue modulo 1000 it checks all ten lifts modulo 10000. The terminal relation is computed from every compatible odd $r_0\bmod40000$. The final exact checks are unchanged.

A stronger option uses the actual seams modulo nine. The value of every signed word modulo nine equals its upper input digit minus its lower input digit. Put $\tau=\eta r_0\bmod9$. The fourth group gives
$
\tau=5(d_4-d_5-2v^2)\bmod9 .
$
The upper digit of the terminal group is $(9-r_0^2)/8\bmod9=\tau^2\bmod9$. Therefore the lower digits of the first two groups are, respectively,
$
d_0=\tau^2\bmod9,\qquad d_1=d_0-\tau u\bmod9.
$
When the residue is zero both decimal digits zero and nine are tried. Otherwise the digit is unique. The fixed lower digit of group three must satisfy $d_3\equiv d_1-2u^2-\tau v\pmod9$. This checks a whole middle row before any coefficient enumeration. The signed group-one test uses the actual orientation when its origin is specified.

A final optional filter uses the leading digits of group four. Over a fixed finite progression, $B_4=5(s_2^2+2s_1s_3)$ is increasing with $s_1$. If its least and greatest values have different lengths, no prefix filter is applied. Otherwise use their longest common prefix. Decode that prefix downwards from $d_5$. If its signed value is $F$ and $t$ decimal positions remain, every completion is within $10^t-1$ of $F10^t$, since its unexamined signed digits have absolute value at most nine. Some signed prefix interval must meet the range $E_4=-2v^2-2\eta r_0$ with $0<6r_0<19 y_{\max}$. The implementation uses inclusive outer bounds at this preliminary step.

The primitive method applies the known magnitude-eight restrictions before expanding group five. Its second coefficient is a unit at five. Its residue modulo four is two when eight divides the third coefficient, and zero otherwise, by the third-group parity above. Thus its middle-row count starts after these necessary filters. Its remaining steps are the full signed-seam and common-prefix checks. [Five-adic coefficient proof](./CUBIC_COEFFICIENT_VALUATIONS.md)

## Completed ranges

| $s_3$ | Possible $r_2$ at $r_4=8$ | Middle rows | Nonempty linear progressions | Arithmetic candidates before sign | Signed candidates after the modular tests | Exact fourth groups and positive roots | Exact terminals |
|---:|---|---:|---:|---:|---:|---:|---:|
| 32 | −2,540, −2,460 | 148,629 | 74,379 | 215,206,500 | 31,974 | 43 | 0 |
| 48 | −5,740, −4,740, 4,260 | 381,613 | 148,488 | 1,052,042,964 | 44,930 | 81 | 0 |
| 52 | −6,260, 3,260 | 246,169 | 114,779 | 767,228,890 | 1,254,140 | 4,320 | 0 |
| 68 | −11,540, −11,460 | 615,856 | 291,071 | 3,481,143,190 | 8,390,556 | 33,182 | 0 |
| 92 | −20,860, −19,140, −18,860 | 1,436,615 | 686,919 | 12,474,804,571 | 19,297,408 | 91,067 | 0 |
| 112 | −30,660 | 741,841 | 325,798 | 12,454,906,729 | 58,500 | 0 | 0 |
| 132 | −36,540, −36,460 | 1,809,480 | 157,057 | 4,392,927,555 | 2,078,968 | 101 | 0 |
| 148 | 45,740 | 1,192,946 | 127,036 | 2,065,997,572 | 930,554 | 8 | 0 |
| 152 | −57,260, −47,260, 42,740 | 3,839,059 | 390,331 | 6,650,271,921 | 627,902 | 9 | 0 |
| 168 | −70,540, −70,460, −69,540, −69,460, 29,460, 29,540 | 8,236,175 | 714,233 | 52,984,940,076 | 814,832 | 5 | 0 |
| 188 | 17,660 | 578,916 | 60,126 | 448,747,666 | 58,190 | 0 | 0 |
| 192 | 11,860, 12,140 | 763,677 | 61,481 | 480,892,007 | 3,906 | 0 | 0 |
| 208 | −97,860 | 2,517,999 | 491,099 | 104,650,090,778 | 1,634,775 | 348 | 0 |
| 212 | −111,660, −108,340 | 6,793,241 | 965,417 | 136,696,848,109 | 4,801,994 | 212 | 0 |
| 288 | −203,340, −196,660, −193,340 | 16,505,910 | 1,727,885 | 488,453,913,509 | 3,352,543 | 107 | 0 |
| 292 | −207,140, −192,860 | 10,396,985 | 1,093,754 | 116,167,419,527 | 11,093,006 | 32 | 0 |
| 332 | −225,540, −225,460 | 12,191,981 | 1,586,080 | 248,895,560,576 | 11,815,222 | 809 | 0 |
| 348 | −297,740 | 4,600,633 | 770,737 | 149,849,972,915 | 12,587,917 | 0 | 0 |
| 368 | −268,540, −268,460 | 6,991,055 | 1,523,544 | 221,645,404,386 | 2,774,729 | 58 | 0 |

The four-place test retained zero candidates at 112, 11,746 at 132, 822 at 148 and 1,728 at 152. The signed seam modulo nine was used for 132, 148 and 152 before evaluating the finite linear progressions. The common-prefix test was additionally applied at 168, 188, 192, 208, 212, 288, 292, 332. The table reports each count at the stage actually used.

After the full initial upper-group sweep of normalized $32\le s_3\le387$, the unit-at-five phase leaves precisely the upper rows at the 19 displayed values. Any additional rows in that range have $|r_4|=400$. Those rows are eliminated by the [independently verified bound for phase 400](./QUARTIC_PHASE_400_BOUNDS.md). The [replay](./quartic-leading-suffix-sieve.mjs) and its [exact output](./quartic-leading-sieve-results.json) record the independent full calculation. Use the [top-group enumerator](./quartic-leading-8-12.mjs) with arguments `--top-through 387` to reproduce the range boundary. This is an integer computation with proved finite bounds and does not claim a Lean kernel receipt.
