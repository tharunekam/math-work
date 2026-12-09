# Independent review of the odd-width A087597 lift

For this lift I verified the exact suffix congruences, the leading square scale, and the two next digit-boundary contributions. At a sufficiently late step of an unbounded orbit of valid inputs and outputs, the new positive output root cannot be congruent to either $y$ or $-y$ modulo $t^2$. The congruence on the squares leaves other roots possible. This is an ordinary mathematical restriction on an iteration and a separate test on 124 known seeds. No infinite family or Lean check was obtained.

| Source reviewed | SHA-256 |
|---|---|
| [Variable-width lift](../fresh-positive/variable-width-lift.md) | ef6549ac76533e6aec53136dba995c8d6ef8ec35904da1c22bdf6e06e92e1fb4 |
| [Seed test](../fresh-positive/repdigit_lift.py) | b4bcc086d9c66381c09ca9316345ab1eabe0b7583d2b9a5c4a85e92b21b5643e |
| [Recorded values](../fresh-positive/repdigit-lift-results.json) | da63420155f39228cac6f21f45e5d36c940fcc7033897c89256621ae6eb96de2 |
| [Seed source pins](../fresh-positive/pinned-w07-seeds/retrieval.json) | ecb25956fa672aa95d491e36a30299c2caef108cad83d11ded4b1fcf62e850ea |

## Exact congruences and the first change of digit

Take $w=2k+1$, $q=10^w=10t^2$, $t=10^k$, $x^2=8m+1$, and $x'=(2q^2+4q)/3+s x$ for $s=\pm1$. Because $q$ is even and $q\equiv1\bmod3$, the integer $2(q+2)/3$ is divisible by four. Thus $x'\equiv sx\bmod4q$ and $x'$ is odd. Factoring $x'^2-x^2$ gives $m'\equiv m\bmod q$. The last $w$ digits of $m'$ are exactly the old word, including the single zero when it is the input, so $D(m')\equiv D(m)\bmod(q/10)$. The digit edge joining the suffix to the rest is outside this congruence.

Direct expansion gives
$$
m'=\frac{q^4}{18}+\frac{2q^3}{9}+\frac{2q^2}{9}
    +\frac{s xq^2}{6}+\frac{s xq}{3}+m .
$$
The ratio $m'/q^4$ tends to $1/18$, uniformly in the sign since $x=O(\sqrt q)$. This number is strictly between $10^{-2}$ and $10^{-1}$, so the eventual width is $4w-1$ and the next scale is $10t^4$. Above the first relevant cut the significant digits of $q^4/18$ are repeated fives. At $q^3$, the fractional part $5/9$ becomes $7/9$ on adding $2q^3/9$, without an integer carry. The first seven below the cut contributes $2q^3/10$ at its edge with the preceding five. The discarded terms are $O(q^2(1+x))$; cuts within the remaining run of sevens keep the digits above such a cutoff unchanged once it sufficiently dominates the discarded amount. This gives $D(m')=q^3/5+O(q^2(1+x))$ and $8q^3/5=(40t^3)^2$.

## Two lower cuts along an actual iteration

For this finer calculation the old $m$ must itself have been produced at the preceding step of the same lift. On an unbounded orbit one eventually uses the width relation above at every stage, regardless of the varying signs. If $u$ is the preceding scale, then $t=10u^4$, $h=u^2$, and the previous root formula gives
$$
x=(20/3)t+(40/3)h+O(u).
$$
Here the signed preceding centered root is $O(u)$ uniformly. Set $A=q^2t$ and $H=q^2h$. Beyond the leading pair of monomials, the two retained perturbations are $s(10/9)A$ and $s(20/9)H$. Everything else is $O(q^2(u+1))=o(H)$. The separation between $q^3$, $A$, $H$ and this remainder grows without bound.

- **At $A$**, the old fractional part is $7/9$, and the units and higher nearby digits of the old integer part are sevens. For the plus sign the new fractional part is $8/9$ with an integer carry of one. The last seven becomes eight, followed by eights. For the minus sign the new fractional part is $6/9$ with an integer change of minus one. The last seven becomes six, followed by sixes. In both cases the single new difference contributes $A$.
- **At $H$**, the plus branch starts with integer digits ending in eights and fraction $8/9$. Adding $20/9$ gives an integer increment of three and fractional part $1/9$. The last three integer digits become 891, followed by ones. The edges from 8 to 9 and from 9 to 1 contribute $10H$ and $8H$. In the minus branch the old digits end in sixes; $6/9-20/9=-2+4/9$. The last three integer digits become 664, followed by fours. The edge from 6 to 4 contributes $2H$.

The unperturbed fractions have denominators nine throughout each constant tail, so cuts at intervening powers of ten preserve the same fractional digit pattern. More explicitly, below $H$ choose a power of ten $V$ with $q^2(u+1)=o(V)$ and $V=o(H)$. On division by $V$, the remaining fractional part is exactly $1/9$ or $4/9$; neither approaches an integer. Inserting the remainder cannot alter the prefix above the cut. The free difference digits below it contribute $O(V)=o(H)$. This verifies
$$
D(m')=q^3/5+q^2t+C_sq^2h+o(q^2h),\qquad C_+=18,\quad C_-=2 .
$$

## Consequence for output roots and its limit

If $8D(m')+1=y'^2$ with $y'>0$, subtract $(40t^3+10t^2)^2$ and divide by the sum of the roots. Since $100t^4=o(t^4h)$, the result is
$$
y'=40t^3+10t^2+10C_s\,t h+o(th).
$$
At the old step $y=\sqrt{8D(m)+1}=O(t)$. If $y'\equiv\sigma y\bmod t^2$ held on infinitely many interior steps for signs $\sigma\in\{-1,1\}$, then $(y'-40t^3-\sigma y)/t^2$ would be integer-valued and tend to ten. Its eventual equality to ten would make the third term $O(t)$, contradicting $h\to\infty$ and $C_s\ge2$. This argument permits both signs in the input lift to vary.

What follows directly from the suffix is $y'^2\equiv y^2\bmod 8t^2$. On its own this does not yield either globally signed root congruence modulo $t^2$. Opposite signs at 2 and 5 and non-unit cases at 5 remain outside this argument. The finer expansion also depends on being at an interior iteration step; it is not an exclusion for an arbitrary isolated starting input.

## Seed verification

I checked the three W07 seed files against their recorded manifest digests, recomputed $D$ using integer division and place values, and obtained 124 distinct simultaneous triangular seeds. Exactly 70 have odd width. Computing the new triangular index first and then its triangular number gave the same 140 signed trials as the saved result. Only $6\to666$ succeeds, with the minus sign and $D(666)=0$. At 666 the minus and plus moves produce differences 211,389,300 and 229,188,500 respectively; neither is triangular. The two previously recorded transfer lists contributed 35 distinct endpoint values, all already in the 124-source union. This verifies the finite observations without assuming anything about other starting seeds.
