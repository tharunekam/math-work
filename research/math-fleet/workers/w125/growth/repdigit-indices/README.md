# Complete classification of decimal repdigit indices for A087597

Let $T(n)=n(n+1)/2$. For a nonnegative integer $v$, let $D(v)$ concatenate the absolute differences of adjacent decimal digits in their usual order. Put $D(v)=0$ when $v$ has one digit. The decimal repdigit index $n_d(k)=d(10^k-1)/9$ consists of $k\ge1$ copies of a digit $d\in\{1,\ldots,9\}$.

**Theorem.** Exactly eleven pairs $(d,k)$ have triangular $D(T(n_d(k)))$. All have $k\le2$.

| Digit $d$ | Successful lengths $k$ | Input indices $n$ | Triangular inputs $T(n)$ | Outputs $D(T(n))$ |
|---|---|---|---|---|
| 1 | 1, 2 | 1, 11 | 1, 66 | 0, 0 |
| 2 | 1 | 2 | 3 | 0 |
| 3 | 1, 2 | 3, 33 | 6, 561 | 0, 15 |
| 4 | 1 | 4 | 10 | 1 |
| 5 | none | | | |
| 6 | 1, 2 | 6, 66 | 21, 2211 | 1, 10 |
| 7 | 1 | 7 | 28 | 6 |
| 8 | 1 | 8 | 36 | 3 |
| 9 | 1 | 9 | 45 | 1 |

The index, the triangular integer, and its digit-difference output are distinct quantities. The theorem treats all nine decimal repdigit *indices*. General A087597 infinitude remains open.

## Seven elementary rows

For $k\ge3$, $n_d(k)\equiv-89d\pmod {200}$, since $9\cdot89\equiv1\pmod {200}$. The triangular input modulo 100 consequently depends only on $d$. For $d=2,7$ the last two digits are 53, giving last output digit 2. For $d=4,5$ they are 90, giving last output digit 9. Triangular residues modulo 5 are $0,1,3$, excluding all four rows. The values for $k=1,2$ follow by direct calculation.

For $d=3$, the triangular input is the word consisting of $k-1$ fives, then 6, then $k-1$ ones. Its integer value is $(10^k-1)(10^k+2)/18$, as follows by summing two geometric series. Thus $D=15\cdot10^{k-2}$ for $k\ge2$. If $r=k-2\ge1$ and $T(j)=15\cdot10^r$, then
$$j(j+1)=3\cdot 2^{r+1}5^{r+1}.$$
One of the consecutive factors is divisible by $5^{r+1}$, so $j\ge5^{r+1}-1>3\cdot2^{r+1}$. The strict inequality holds at $r=1$ and persists by induction. Multiplying it by $5^{r+1}\le j+1$ contradicts the product equality.

For $d=6$, the triangular input consists of $k$ twos followed by $k$ ones, with value $(10^k-1)(2\cdot10^k+1)/9$. Hence $D=10^{k-1}$. For $r=k-1\ge2$, an equality $T(j)=10^r$ gives $j(j+1)=2^{r+1}5^r$ and $j\ge5^r-1>2^{r+1}$, again impossible. For $d=9$ and $k\ge2$, the triangular input is a 4 followed by $k-1$ nines, then 5 followed by $k-1$ zeros. Its transform is $5\cdot10^{k-2}(10^k+9)\equiv2\pmod3$, whereas triangles modulo 3 are 0 or 1.

## Exact polynomials for the two remaining digits

Write $k=k_0+9e$ with $3\le k_0\le11$, $e\ge0$ and $Q=10^9$. Each of the 18 pairs $(d,k_0)$ for $d=1,8$ has an explicit decimal representation of the triangular input
$$U V^e W Y^e Z,\qquad |V|=|Y|=9.$$
Here powers of words mean repetition. The five strings, including leading zeros within blocks, appear in [certificate.json](certificate.json).

The representation holds for every $e$. Appending a fixed word $S$ to an integer $v$ yields $10^{|S|}v+\operatorname{val}(S)$. Appending $e$ copies of a nine-digit block $V$ gives $Xv+\operatorname{val}(V)(X-1)/(Q-1)$ in $X=Q^e$. Consequently both the word value and the intended triangular input are quadratics of degree at most two in $X$. The Python replay equates coefficients exactly, using rational arithmetic. The JavaScript replay verifies equality at three distinct values of $X$. The words have nonzero leading digits.

Applying the transform gives a second quadratic
$$D(T(n_d(k)))=(aX^2+bX+c)/h.$$
To see the degree bound for $e\ge1$, write each run as its first copy followed by $e-1$ copies. The first copy contributes its internal edges and the edge from its preceding digit if there is one. Each later copy contributes exactly nine output digits, beginning with the edge from the last digit of the same block. This produces two repeated blocks in the output and hence a quadratic in $Q^{e-1}$. Both replays verify the identity, and each checks $e=0$ individually. Padded zeros in an edge block contribute to its length.

## The finite modular certificates

A nonnegative integer $v$ is triangular precisely when $8v+1$ is an odd square. At an odd prime $p\nmid10h$, the necessary square condition for our polynomial is that
$$h\bigl(8(aX^2+bX+c)+h\bigr)$$
be a quadratic residue or zero. For each row the certificate supplies a period $L$ and primes with $Q^L\equiv1\pmod p$. Checking all $e\bmod L$ leaves the following possibilities.

| $d$ | $k_0$ | Period(s) | Survivors |
|---|---|---|---|
| 1 | 3, 4, 5, 6, 7, 8, 10 | 2 | none |
| 1 | 9 | 5 | none |
| 1 | 11 | 27,720 | $e\equiv-1$ |
| 8 | 3, 4, 5, 6, 7, 8, 9, 11 | 2 | none |
| 8 | 10 | 27,720 | $e\equiv-1$ |

For the two survivors set $s=e+1$. Start with $M=27720\mid s$. Each certificate step supplies an integer $\ell\ge2$ and primes satisfying $Q^{M\ell}\equiv1\pmod p$. For $s=M j$ the value of $X$ is $Q^{Mj-1}$ modulo each listed prime, so one may test $j=0,\dots,\ell-1$. The only surviving residue is 0, in each of the two rows. Therefore $M\ell\mid s$, and the next step starts with $M\ell$. The 70 steps give a positive common divisor of $s$ exceeding $10^{144}$. In particular, any remaining solution satisfies $e\ge10^{144}$. The base residue $s=0$ corresponds formally to one of the genuine small-index solutions; the size argument below eliminates every positive candidate.

## An effective upper bound for the remaining exponents

For either exceptional row the putative square $y^2=8D+1$ gives
$$ h y^2=A X^2+B X+C,\quad A=8a,\quad B=8b,\quad C=8c+h.$$
The certificate supplies the following parameters and checks their size bounds by integer arithmetic.

| $d$ | $k_0$ | $A$ | $B$ |
|---|---|---|---|
| 1 | 11 | 15084172160000000000000000000 | −13362421320000000000 |
| 8 | 10 | 17217508400000000000000000000 | −7495757568000000000 |

In both rows $h=333333333$ and $C=-1388417507$. Write $H=Ah$ and $\Delta=B^2-4AC$. Then $10^{20}<A<10^{29}$, $-10^{20}<B<0$, $2A+B>A$, $0<H<10^{37}$ and $0<\Delta<10^{40}$. The 3-adic valuation of $H$ is 3, so $K=\mathbb Q(\sqrt H)$ is real quadratic.

Choose a positive norm-one unit $\epsilon>2$ in $\mathbb Z[\sqrt H]$ satisfying $\log\epsilon<10^{41}$. For completeness, the continued-fraction algorithm for $\sqrt H$ gives such a unit. The complete quotients after the first have the form $(\sqrt H+m)/w$ with $0\le m<\sqrt H$ and $1\le w<2\sqrt H$, by the usual reduced-surds inequalities. The period is consequently at most $4H$. All partial quotients are at most $2\sqrt H$. The Pell convergent within twice the period gives a norm-one unit, with numerator and denominator bounded by $(1+2\sqrt H)^{8H+1}$ by their recurrences. Thus $\log\epsilon\le(8H+3)\log(3H)<10^{41}$. This estimate does not require a fundamental unit. [Continued fractions and the Pell equation](https://people.math.harvard.edu/archive/math124_2012/Twelfth.lecture.Cont.Frac.Pell.pdf)

Take $y>0$ and define
$$u=2AX+B+2\sqrt H\,y.$$
Its conjugate is $\Delta/u>0$, since the norm of $u$ is $\Delta$. The identity
$$u-4AX=2B-\Delta/u<0$$
gives $u<4AX$ and $0<|u/(4AX)-1|<10^{41}/X$ since $u>1$. In fact $u>2AX+B>A>10^{20}>\sqrt\Delta$. Choose $m\ge0$ so that $u_0=u\epsilon^{-m}$ lies in $[\sqrt\Delta,\sqrt\Delta\,\epsilon)$. Both $u_0$ and its conjugate $\Delta/u_0$ are positive algebraic integers. Moreover $m\le\log u/\log\epsilon<100+100e$. Here $\epsilon$ is a positive Pell unit with integral rational part at least 2, so $\epsilon\ge2+\sqrt3$ and $\log\epsilon>1$.

We use Matveev's explicit lower bound in its real-number-field product form. If positive algebraic numbers $\gamma_i$ in a real number field of degree $D_K$ and integer exponents $b_i$ give $\Lambda=\prod_{i=1}^t\gamma_i^{b_i}-1\ne0$, take
$$A_i\ge\max(D_K h(\gamma_i),|\log\gamma_i|,0.16),\qquad B_0\ge\max(1,|b_1|,\dots,|b_t|).$$
With $h$ here denoting absolute logarithmic Weil height, the bound is
$$\log|\Lambda|>-1.4\,30^{t+3} t^{4.5} D_K^2(1+\log D_K)(1+\log B_0)\prod A_i.$$
See E. M. Matveev, *Izvestiya: Mathematics* 64 (2000), 1217–1269, and the explicit real form printed as Theorem 3 in *Mathematica Bohemica* 145 (2020). [Original paper](https://doi.org/10.1070/IM2000v064n06ABEH000314) · [Product form, Theorem 3](https://www.dml.cz/bitstream/handle/10338.dmlcz/148061/MathBohem_145-2020-1_3.pdf#page=7)

Apply the bound to $\gamma_1=u_0/(4A)$, $\gamma_2=\epsilon$ and $\gamma_3=10$ with exponents $1,m,-9e$; the product is $u/(4AX)$. If an exponent vanishes or a factor equals 1, remove that term, which only decreases the stated numerical estimate. There is no multiplicative independence assumption. Use $D_K=2$, $B_0=100+100e$ and $(A_1,A_2,A_3)=(10^{42},10^{42},5)$. Indeed
$$h(u_0/(4A))\le\log(4A)+\log(\sqrt\Delta\,\epsilon),\qquad 2h(\epsilon)=\log\epsilon.$$
The absolute logarithms of $\gamma_1,\gamma_2$ satisfy the same chosen bounds since $\sqrt\Delta\le u_0<\sqrt\Delta\,\epsilon$. Finally $2h(10)=2\log10<5$. The prefactor before $(1+\log B_0)\prod A_i$ is below $10^{13}$. Comparing with the preceding upper bound for $|\Lambda|$ gives
$$9e\log10<10^{101}\bigl(1+\log(100+100e)\bigr).$$
This forces $e<10^{110}$: at $e=10^{110}$ the right side is below $3\cdot10^{103}$, and $(1+\log(100+100e))/e$ decreases for $e\ge1$. The modular lower bound $e\ge10^{144}$ is incompatible. This closes the final two rows.

## Reproduction

Run the following commands from this folder.

~~~sh
python3 verify.py
node verify.mjs
~~~

Both programs use exact integer arithmetic for the modular certificates. The Python program also uses rational polynomial coefficients and checks the two word identities symbolically. The JavaScript program checks them by polynomial uniqueness, and checks square classes by direct enumeration of squares. Their implementations share only the JSON certificate. The argument using Matveev and continued fractions is a conventional mathematical proof. This packet makes no claim of a Lean proof of the full classification.

The row for digit 3 also has a standalone kernel proof in [SharpFamily.lean](SharpFamily.lean), using the equivalent recursive decimal transform defined in that file. Lean 4.33.1, revision `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, accepted `lean -DwarningAsError=true SharpFamily.lean`. The arithmetic and exact word-output theorems use `propext` and `Quot.sound`. The classification theorem additionally uses `Classical.choice`.

A separate bound audit gives $e<10^{33}$ for either exceptional row. The exact factorizations $H=v^2D_0$ use $(v,D_0)=(24000000000,8729266287567030)$ and $(60000000000,1594213739146527)$, respectively. Integer continued fractions of $\sqrt{D_0}$ have even periods 4,867,036 and 2,032,020. Each partial quotient is below $2\cdot10^8$. The corresponding Pell convergent yields a norm-one algebraic integer unit in the same quadratic field with $\log\epsilon<10^8$. Thus $A_1=A_2=3\cdot10^8$ and $A_3=5$ suffice. Bounding $3^{4.5}$ by $3^5$ and $1+\log2$ by 2 gives a complete Matveev coefficient below $10^{30}$. Substitution of $e=10^{33}$ and the same monotonicity argument yield the sharper threshold. The program checks every continued-fraction step and all integer inequalities. Run it with “python3 audit_bounds.py”. [Independent bound audit](audit_bounds.py)
