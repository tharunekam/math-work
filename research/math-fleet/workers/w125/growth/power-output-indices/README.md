# Power-of-ten output indices in the input length $2r+2$

**Theorem.** For every integer $r\ge1$ there is no triangular integer $x$ with exactly $2r+2$ decimal digits and adjacent-digit transform $D(x)=T(10^r)$, where $T(j)=j(j+1)/2$.

## Nine inverse words

Put $q=10^r$ and $R=(q-1)/9$. The $2r$-digit output $q(q+1)/2$ has word $5\,0^{r-1}\,5\,0^{r-1}$. An input with $2r+2$ digits has $2r+1$ edge positions, so pad the output with exactly one initial zero. A zero repeats the preceding input digit. A 5 uniquely replaces $b$ by $c=(b+5)\bmod10$. The second 5 replaces $c$ by $b$. For each starting digit $1\le b\le9$ the unique possible input is therefore the word $b^2 c^r b^r$, with exponents denoting repeated digits. Its value is
$$x=11bq^2+cRq+bR.$$
If $x=T(n)$ and $z=3(2n+1)>0$, then
$$z^2=9(8x+1)=Aq^2+Bq+C,\qquad (A,B,C)=\big(8(99b+c),\,8(b-c),\,9-8b\big).$$
This identity is valid even if a block consists of zeros. In particular $8x+1$ is an odd integer congruent to 1 modulo 8. All modular tests below are necessary square tests at odd primes and need no division by 2.

## Periods forcing a large exponent

At the six primes $3,5,7,11,13,37$, both $q$ and $R$ modulo the prime depend only on $r\bmod6$ for positive $r$. Indeed $10(10^6-1)$ and $10(10^6-1)/9$ are divisible by every listed prime. The recurrence $R_{r+6}=R_r+10^rR_6$ proves the assertion including $p=3,5$. Inserting the six exponent representatives $1,\dots,6$ and nine starting digits into $8x+1$ leaves only $b=5,6$ with $6\mid r$.

The certificate starts at $M=6$. Each step gives a factor $f$ and odd primes $p\nmid30$ with $10^{Mf}\equiv1\pmod p$. If $r=Mt$, evaluate the square condition for each $t\bmod f$. In both digit rows all nonzero classes have a nonsquare witness. Inductively $Mf\mid r$. The two independent implementations check every period and every square test in all 18 steps. The resulting necessary divisor is
$$23073124201850551668840\mid r.$$
The JSON lists the primes and factors of every step. The Python checker enumerates residue squares and evaluates the quadratic for each lift. The JavaScript checker uses Euler's criterion and composes affine decimal-block maps to reconstruct the word modulo each prime. The two checks share only the list of trial primes and factors.

## A small effective upper bound

For $b=5$ the coefficients $(A,B,C)$ are $(3960,40,-31)$, and for $b=6$ they are $(4760,40,-39)$. Let $\Delta=B^2-4AC$. The two values are $492640$ and $744160$, both strictly between $0$ and $900^2$. In the real quadratic field $K=\mathbb Q(\sqrt A)$ define
$$u=2Aq+40+2\sqrt A\,z.$$
Both $u$ and its conjugate are algebraic integers, with norm $\Delta$, so the conjugate equals the positive number $\Delta/u$. Hence
$$u-4Aq=80-\Delta/u.$$
Since $q\ge10$, $u>20A>\sqrt\Delta$ and $\Delta<10\cdot20A$, the right side is between 70 and 80. In particular
$$0<\Lambda=\frac{u}{4Aq}-1<q^{-1}.$$

The fields have squarefree radicands $110$ and $1190$, since $3960=6^2\cdot110$ and $4760=2^2\cdot1190$. The positive algebraic integers
$$\epsilon=21+2\sqrt{110}\quad\hbox{or}\quad69+2\sqrt{1190}$$
respectively have norm 1. Each is a unit with $e<\epsilon<140$. Choose the unique integer $m\ge0$ for which $u_0=u\epsilon^{-m}$ belongs to $[\sqrt\Delta,\sqrt\Delta\,\epsilon)$. Both conjugates of $u_0$ are positive algebraic integers, the other being $\Delta/u_0\le\sqrt\Delta$. In particular $h(u_0)\le\log(\sqrt\Delta\,\epsilon)$ for the absolute logarithmic Weil height. Also $m<\log u<11+3r$ since $u<(4A+8)q<20000q$.

We apply Matveev's real positive product estimate, in the formulation of Theorem 3 of Bravo and Herrera, *Mathematica Bohemica* **145** (2020), p. 24. For positive algebraic numbers $\gamma_i$ in a real number field of degree $D_K$, nonzero $\Lambda=\prod\gamma_i^{b_i}-1$, $B_0>\max_i|b_i|$, and $A_i>\max(D_Kh(\gamma_i),|\log\gamma_i|,0.16)$, the theorem gives
$$-\log|\Lambda|<1.4\cdot30^{t+3}t^{4.5}D_K^2(1+\log D_K)(1+\log B_0)\prod A_i.$$
[Explicit product estimate, Theorem 3](https://www.dml.cz/bitstream/handle/10338.dmlcz/148061/MathBohem_145-2020-1_3.pdf#page=7) · [Matveev's original paper](https://doi.org/10.1070/IM2000v064n06ABEH000314)

Use $\gamma_1=u_0/(4A)$, $\gamma_2=\epsilon$, $\gamma_3=10$, exponents $(1,m,-r)$ and $B_0=15+3r$. Their product is $u/(4Aq)$, whose strict inequality above proves the required nonvanishing. The factors all lie in the same degree-two field and are positive under the chosen real embedding. The height parameters $(50,6,5)$ satisfy the height conditions.

- $2h(\gamma_1)\le2\log(4A\sqrt\Delta\,\epsilon)<50$, since $20000\cdot900\cdot140<e^{25}$. Also $1/20000<\gamma_1<900\cdot140$, so $|\log\gamma_1|<25$.
- The conjugate of $\epsilon$ is $\epsilon^{-1}$, giving $2h(\epsilon)=\log\epsilon<6$.
- $2h(10)=2\log10<5$.

If a factor or exponent is trivial it may be omitted, leaving the bound below valid. With $D_K=2$ and $t\le3$, the entire coefficient multiplying $1+\log B_0$ is bounded above by $2\cdot30^6\cdot3^5\cdot4\cdot2\cdot50\cdot6\cdot5<10^{17}$. Combining both estimates on $\Lambda$ gives
$$r\log10<10^{17}\big(1+\log(15+3r)\big).$$
At $r=10^{20}$ the right side is below $51\cdot10^{17}$ and the left side exceeds $10^{20}$. The function $(1+\log(15+3r))/r$ is strictly decreasing for $r>0$, as its derivative has numerator $3r/(15+3r)-1-\log(15+3r)<0$. This proves $r<10^{20}$, contradicting the required divisor for a positive exponent. 

## Replay and scope

~~~sh
python3 check_power_output.py
node check_power_output.mjs
~~~

The Python check also verifies the two norms and all conservative numerical inequalities using integer and rational arithmetic. The result applies at the specified input length $2r+2$. The length-24 corollary has its own [nine-word proof](EXPONENT_11.md), using only three small moduli.
