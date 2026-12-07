# Unbounded-ratio exclusions for like-signed coordinates

Let $f(x)=x^3-x$ and $N=210768$. For a hypothetical integral square-pyramidal witness at 8782, the odd coordinates satisfy $\sum f(x_i)=N$. After orientation, the two like-signed magnitudes are $gu,gv$, with $1\le u\le v$ odd coprime integers and $g>0$ odd. The opposite magnitude is $w>0$. Write $w/g=A/B$ in lowest terms, $h=\gcd(g,w)$, so $g=hB$ and $w=hA$. Both $A$ and $B$ are odd. The source equation implies that $h$ divides $N$, so $h\in\{1,3,4391,13173\}$.

The following lower bounds hold for **every** odd coprime $v\ge u$, with no upper bound on the coordinates.

| Fixed $u$ | Lower bound for $B$ | Finite computation used all $v<V$ | Degree needed for every $v\ge V$ |
|---:|---:|---:|---:|
| 1 | $B>10^{200}$ | 1,980,986 | 10 |
| 3 | $B>10^{50}$ | 293,653 | 3 |
| 5 | $B>10^{15}$ | 71,783 | 1 |
| 7 | $B>10^{15}$ | 131,537 | 1 |
| 9 | $B>10^{15}$ | 165,991 | 1 |
| 11 | $B>10^{15}$ | 296,741 | 1 |
| 13 | $B>10^{15}$ | 400,838 | 1 |
| 15 | $B>10^{15}$ | 416,304 | 1 |

In particular, if one like-signed magnitude divides the other, its primitive coefficient is $u=1$. The smaller magnitude must then be greater than $10^{200}$. The calculation uses the earlier verified $|T|>20$ billion total bound and all 513 signed pair-sum exclusions through magnitude 256. It does not settle the unbounded three-coordinate existential statement. [Upstream prerequisites, signed pair sums and original total](https://github.com/tharunekam/math-work/tree/450f60d86f96756e1dfcfb0ddd4d88e0936d8723/research/math-fleet/workers/w9061577).

## The reduced fraction is a lower convergent

The signed equation is $f(gu)+f(gv)-f(w)=\sigma N$, $\sigma=\pm1$. The established size bound on each odd coordinate gives $gv<w<g(u+v)$ by monotonicity of $f$ and $f(gu+gv)-f(gu)-f(gv)=3g^3uv(u+v)$. Thus $|T|=g(u+v)-w$. Set $\alpha=\sqrt[3]{u^3+v^3}$ and $r=w/g$. Direct subtraction gives
$$g^3(\alpha^3-r^3)=|T|+\sigma N>0.$$
Using $r,\alpha\ge v$, $u+v-r\le u$, and $gu>2N$ yields
$$0<\alpha-r
=\frac{g(u+v-r)+\sigma N}{g^3(\alpha^2+\alpha r+r^2)}
<\frac{u}{2v^2g^2}\le\frac{1}{2g^2}\le\frac{1}{2B^2}.$$
Legendre's criterion shows that $A/B$ is a continued-fraction convergent of the specified real cube root. For each candidate with both numerator and denominator odd, all four scales are tested exactly:
$$h\left(h^2((u^3+v^3)B^3-A^3)+A-(u+v)B\right)=\pm N.$$
The independent JS program encloses the cube root between adjacent dyadic rationals at an adaptively doubled precision. Only common continued-fraction coefficients are accepted. The expansion continues until the next certified denominator exceeds the chosen bound. Before expansion, any prime-power or composite divisor of $u+v$ which cannot solve $z^3-z=N$ rejects the ratio at every height. Indeed both $u^3+v^3$ and $u+v$ vanish modulo that divisor. Negating $z$ handles the opposite sign.

## The Padé bounds for every larger slope

Write $k=w-gv$. The signed pair-sum result gives $k\ge514$. Expanding the equation exactly gives
$$g^2(u^3g-3kv^2)=(3k^2v+u)g+k^3-k+\sigma N>0.$$
In particular $g>1542v^2/u^3$ with strict inequality even when $k=514$.

For a nonnegative integer $n$ take the coefficient vectors $p_i,q_i$ of the degree-$n$ numerator and denominator approximating $(1+x)^{1/3}$. The program constructs them explicitly from
$$p_i=\binom{n+1/3}{i}\binom{2n-i}{n},\qquad q_i=\binom{n-1/3}{i}\binom{2n-i}{n}$$
by a common positive integral scaling. All polynomial identities below are verified directly with integer coefficient convolution. Specifically,
$$(1+x)q(x)^3-p(x)^3=x^{2n+1}R(x),$$
with $p_i\ge q_i>0$ and every coefficient of $R$ positive. For the degrees used here, $p(1)-q(1)$ is odd. No general Padé convergence result is required.

Fix $u$ and let $d$ be the gcd of all coefficients $p_i u^{3i}$ and $q_i u^{3i}$. It is odd. Define positive integers $P=v^{3n+1}p(u^3/v^3)/d$ and $Q=v^{3n}q(u^3/v^3)/d$. The parity check ensures that $Qw-Pg$ is odd. Consequently $|Qw-Pg|\ge1$. Also $v\le P/Q<\alpha$ and
$$(u^3+v^3)Q^3-P^3=d^{-3}u^{6n+3}v^{3n}R(u^3/v^3)=D>0.$$
If $r<P/Q$, then $1/(Qg)\le P/Q-r<\alpha-r<u/(2v^2g^2)$, giving $g<Qu/(2v^2)$. If $P/Q<r$, then $1/(Qg)<\alpha-P/Q\le D/(3v^2Q^3)$, giving $g>3v^2Q^2/D$. These alternatives exhaust the possibilities by the determinant parity.

For every $v\ge V$, coefficient positivity gives explicit uniform constants
$$U_n=\frac{u q((u/V)^3)}{2d},\qquad
L_n=\frac{3q_0^2d}{u^{6n+3}R((u/V)^3)}.$$
Thus $g<U_n v^{3n-2}$ or $g>L_n v^{3n+2}$. At $n=1$, the prior $g>1542v^2/u^3$ eliminates the small alternative whenever $1542 V/u^3\ge U_1$. At each next degree, $L_{n-1}V\ge U_n$ eliminates the next small alternative. The program checks every comparison in exact rational arithmetic. Once $\lfloor L_n V^{3n+2}\rfloor+1>13173\cdot10^b$, all $v\ge V$ must have $B>10^b$. This certifies an infinite tail with finitely many short polynomial identities.

## Reproduction

Run `node finite.mjs --control` to verify both signed witness controls. Run `python3 replay.py` for each entry; it recomputes the finite continued-fraction expansions and the infinite Padé certificate and compares their output with the receipt. The computations use only Python's standard library and Node's built-in integer arithmetic. `PadeGap.lean` is a separate Lean module for the determinant gap and the low-degree identities. The exact independent native GMP checker provides a second implementation of the finite search.
