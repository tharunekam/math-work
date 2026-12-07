# Quartic plateau exclusion through normalized cubic leading coefficient 31

In the canonical quartic plateau construction for A087597, no normalized cubic output coefficient $1\le s_3\le31$ occurs. At $s_3=8,12$ the proof below exhausts the terminal and the three remaining polynomial coefficients, with no independent search cutoff on them. Both signs of the centered input coefficients are included.

## Source identities and highest group

Use $R=r_0+4uX+4vX^2+4gX^4$, $r_0>0$ odd, and $S=s_0+s_1X+s_2X^2+s_3X^3$, with $s_0\ge0$, $s_1,s_2,s_3>0$ and $y=2s_0+1$. Each internal ordinary difference word $B_i=5[X^i](S^2+S)$ has associated signed decimal word $E_i=-[X^i]R^2/8$. For a nonzero group one has $|E_i|\le B_i\le19|E_i|$. The canonical construction gives $5\mid u,v$, $s_3$ even, and $u\equiv s_1$, $v\equiv s_1+s_2$, $g\equiv s_2\bmod2$. W125's fixed-leading proof gives $s_2<115|r_2|$ with $r_2=4v$ and $r_0^2<10y^2$. These bounds hold regardless of the sizes of the unspecified coefficients. See the [original construction](https://github.com/tharunekam/math-work/blob/10c6121f255eb1c9949a64e682ded03cddce6b77/research/lefttosolve/oeis-a087597/continuations/math04-20261204/pell/quartic-leading-construction.md), its [independent proof audit](https://github.com/tharunekam/math-work/blob/10c6121f255eb1c9949a64e682ded03cddce6b77/research/lefttosolve/oeis-a087597/continuations/math04-20261204/independent/quartic-leading-review.md) and the [eight other normalized leading-magnitude exclusions](./quartic-normalized-low-digits.md).

For these two specific values of $s_3$, the [replay](./quartic-leading-8-12.mjs) enumerates all eleven normalized magnitudes $|4g|$ from the ordinary leading input digit $2$, $5$ or $8$. Reading $B_6=5s_3^2$ from its leading end enumerates all possible signed words $E_6$ and the lower digit of this group. Retain only $20\mid r_2=-4E_6/r_4$. Signs are initially chosen with $r_4>0$; simultaneous reversal of $r_4,r_2$ preserves their product. The only possible magnitudes are $4$ and $8$. The mod-20 argument in the linked eight-phase proof excludes $4$. For $|r_4|=8$, $s_2,s_3$ are even so that $4\mid B_4$. Even $v$ would give $v_2(E_4)=1$ since $E_4=-2v^2-r_0g$ and $g=\pm2$. The signed/unsigned word congruence up to sign modulo 20 would then contradict $4\mid B_4$. Thus $v$ is odd and $u$ is odd too. Also row four modulo five gives $5\mid r_0$.

The only surviving high groups for $r_4=8$ are

| $s_3$ | $B_6$ | $E_6$ | $r_2$ | lower digit |
|---:|---:|---:|---:|---:|
| 8 | 320 | 280 | −140 | 7 |
| 12 | 720 | 680 | −340 | 3 |

For every $1\le s_3\le31$ the eight-phase theorem leaves only $|r_4|\in\{8,400,8000\}$, with upper digit $8,2,8$ respectively. For $|r_4|=400,8000$ an odd $v$ would give $v_2(E_4)=1$, again impossible, since $4\mid g$. The finite replay of every $B_6$ in this interval gives eight $(s_3,|r_4|,r_2)$ rows with $20\mid r_2$, of which only the two displayed above have the required parity.

## Exact lower and middle reconstruction

Enumerate each even $1\le s_2\le115|r_2|$ and read $B_5=10s_2s_3$ from its fixed upper digit. If the current higher digit is $d$ and the ordinary next difference is $b$, try each legal lower digit $c=d\pm b$ and append $d-c$ to the signed word. At $r_4=8$ this gives $u=-E_5/8$; retain odd multiples of five. Starting once at each lower digit for group three, decode $E_3=-4uv$ exactly to get $B_3$ and the upper digit of group three. Neither $B_3$ nor its endpoints change under simultaneous reversal of $u,v,g$.

Use $5ys_3\le B_3$ and $r_0<(19/6)y$, since $\sqrt{10}<19/6$. As $5s_2^2\le B_4\le19(2v^2+2r_0)$, every valid row satisfies
$$
75s_3s_2^2\le570s_3v^2+361B_3 .
$$
Discard rows violating this condition or $5\mid B_3$. The exact row-three equation is $B_3/5=ys_3+2s_1s_2$, where $s_1\ge1$. It bounds $y\le\lfloor (B_3/5-2s_2)/s_3\rfloor$ for every remaining row. The largest such bound in the entire enumeration produces the rigorous limits in this table.

| $s_3$ | High and middle rows | Upper bound on $y$ | Safe upper bound on $r_0$ | Upper bound on $s_0$ |
|---:|---:|---:|---:|---:|
| 8 | 3,501 | 4,805,224 | 15,216,543 | 2,402,611 |
| 12 | 8,256 | 32,402,395 | 102,607,585 | 16,201,197 |

For each possible odd multiple $r_0$ of five, put $N=(9-r_0^2)/8$ and $a=N\bmod10$. The terminal group must start at $a$ because $E_0=N-a$ and $10\mid B_0=5s_0(s_0+1)$ imply $10\mid E_0$. Given a signed word $e$ and its bottom digit $d$, repeatedly set $c=(d+e)\bmod10$, emit $|c-d|$ at the next place, and replace $(e,d)$ by $((e-c+d)/10,c)$. Stop when $e=0$. This recovers the entire unsigned word and its upper digit. From $E_0$ obtain $B_0$ and the starting digit of row one. A candidate has $B_0=5s_0(s_0+1)$ exactly when $1+4B_0/5$ is an odd square and its implied $s_0$ is within the bound; integrality and nonnegativity are enforced. The script uses exact integer limbs for the word and verifies the square by BigInt arithmetic. Floating square root only seeds a floor-root iteration whose final inequalities are checked with integer arithmetic.

Pair the resulting terminal list with every compatible group-three row. The equation for $B_3$ fixes $s_1$ exactly after checking positivity and divisibility. For each $\eta\in\{-1,1\}$ check $E_1=-r_0\eta u$ from the terminal's actual upper digit against $B_1=5ys_1$. The test already fails at this row in every case.

| $s_3$ | Terminal rows | Pairs within the row-three bound | Positive integral $s_1$ | Both signs | Row-one matches |
|---:|---:|---:|---:|---:|---:|
| 8 | 14 | 35,926 | 82 | 164 | 0 |
| 12 | 15 | 94,367 | 298 | 596 | 0 |

The [exact outputs](./quartic-leading-8-12-results.json) give the full terminal triples and the upper groups. A separate fixed-terminal computation through $s_0=10^7$ recovered all fourteen centers for the $s_3=8$ bound and all fifteen found for $s_3=12$. The exhaustive scan above extends to the larger required $s_0$ bound for $12$. These are exact finite computations with a mathematical proof of the bounds. They are independent of the hosted Lean-check suite.

## Passage back to original cubic coefficients

Let $a_3>0$ be the leading coefficient in the original integer cubic output index $S(10^k)$. Replacing the decimal variable by a power-of-ten multiple multiplies its cubic coefficient by a power of $1000$. Thus $s_3/a_3$ is an integral power of $1000$, which can be negative in the exponent. In the remaining normalized phases, the proved valuations are $v_5(s_3)=0,1,2$ for $|r_4|=8,400,8000$ respectively. These valuations force the unique representative
$$
s_3=a_3/1000^{\lfloor v_5(a_3)/3\rfloor}.
$$
If the expression is nonintegral then that normalized presentation cannot occur. In particular every $1\le a_3\le31$ already has $v_5(a_3)\le2$, so its representative equals $a_3$. This also rules out every original leading coefficient $1000^t b$ for $1\le b\le31$, $t\ge0$. In combination with the fixed-cubic reduction to a quartic plateau, every fixed integer cubic on these rays has only finitely many triangular preimages. Other leading coefficients and the unrestricted A087597 infinitude question are separate.
