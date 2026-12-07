# Exact interior test without enumerating a recurring word

Let $P$ be a fixed rational polynomial with positive leading coefficient, taking integer values at $X=10^k$ on the eventual exponent class where $k$ is a multiple of all prime-to-ten denominator periods. Write $M=T(P)=\sum c_i X^i$. On this class let $H$ be the eventual polynomial for the ordinary adjacent-digit transform of $M(X)$, as in W125's polynomial stability theorem. The number $H(1)$ can be evaluated using rational arithmetic with running time polynomial in the degree and the bit lengths of the coefficients, without constructing a recurring digit word. Any infinite family on this class must pass the test $8H(1)+1\in\mathbb Q^2$ when its eventual discriminant is a polynomial square. If the rigidity criterion instead allows a monomial times a square after reparametrizing, its value at 1 still must pass this test.

For the $i$th base-$X$ block put $A_i=\sum_{j\ge i}c_jX^{j-i}$. The numbers $e_i=A_i-\lfloor M/X^i\rfloor$ are eventually fixed: they are the fractional part of $A_i$, raised from zero to one exactly when the dominant lower term of $M/X^i$ is negative. Fractional parts are computed by the CRT, taking $X\equiv1$ modulo the prime-to-ten denominator part and $X\equiv0$ modulo the 2,5 part. Hence the padded source block is

$$B_i(X)=\lfloor M/X^i\rfloor-X\lfloor M/X^{i+1}\rfloor=e_{i+1}X+c_i-e_i=\lambda X+\mu.$$

Its preceding digit $d$ is the eventually fixed units digit of the next block, or zero above the top block. Take $0\le\lambda<1$ and $r=\{\lambda X\}$, computed by the same CRT. The unedited block $B^0=\lfloor\lambda X\rfloor$ has final digit $u\equiv-r\pmod{10}$ in the 10-adic sense. For the padded fractional edge map $\Phi_d$, which places the first difference at the tenths place, splitting the decimal at position $k$ gives the exact identity

$$E_d(B^0)=X\Phi_d(\lambda)-\Phi_u(r).$$

The value of this affine expression at $X=1$ is effectively finite. If $q$ is the denominator of $\lambda$, the denominator of $\lambda-r$ divides the 2,5 part of $q$: multiply $\lambda(1-X)$ by its complement and use $X\equiv1$ at every prime-to-ten factor. Consequently the two ordinary fractional digit strings agree after at most $\max(v_2(q),v_5(q))$ digits. Their edge differences then agree one place later. Use the canonical terminating expansion for both.

The difference between the actual block and the unedited block is the fixed integer $\mu+r$. Their suffixes converge 10-adically to $\mu$ and $-r$. To calculate the edge correction, subtract the successive low-digit edge contributions for these two rationals until their residuals are equal or are both constant under the digit shift. At each step with reduced fraction $z$ and $p=\operatorname{digit}(z)$, replace $z$ by $(z-p)/10$. The residuals always differ by an integer and have a common prime-to-ten denominator. Both eventually enter $[-1,0]$ in logarithmically many steps in their numerators and denominators. There they either agree or are the two constant endpoints. For a negative edit to an interior terminating $\lambda$, choose the other decimal expansion: the reference block is $\lambda X-1$, its prefix is the expansion of $\lambda$ ending in nines, and its tail reference is $-1$. The two residuals now both stabilize to nine tails. The reference term at 1 is the finite edge transform of that lower expansion with predecessor $d$ (the subsequent all-nine tail contributes zero). This includes $\lambda=1$, whose reference contributes $|d-9|/10$. For $\lambda=0$ the valid block has $\mu\ge0$ and the zero-tail reference applies.

Sum these block values and subtract the highest edge from leading zero to the first nonzero digit, using the eventual decimal size and leading digit of $M$. Each base-$X$ positional multiplier evaluates to 1. All operations use bounded-size rational numerators and denominators determined by the input polynomial.

For the fresh period-four walk $7975$, use $P=(1010X^4+22X^2-628X-101)/303$. The phase-zero input periods divide 404. The leading discriminant coefficient is $16/9$, $H(0)=0$, and $H(1)=10$, giving an interior square $81$. Three direct chunk computations with $k=1212,2424,3636$ agree exactly with their affine rule for every base-$X$ output chunk. The discriminant is negative at $X=-1$, so this particular control fails the polynomial identity.

## Infinitely many primitive controls with a third square

For $j\ge2$ form the word $W_j=(7975)^j(3575)(7975)^j$, put $x_j=0.\overline{W_j}$, $b_j=(x_j-5/9)/(10/3)$, and

$$P_j(X)=\tfrac{10}{3}X^4+b_jX^2-(2+b_j)X-\tfrac13.$$

All internal and cyclic edges of $W_j$ equal 2, and the sole digit 3 makes each word primitive. W125's constructive-walk theorem gives leading discriminant coefficient $16/9$ for every $j$. The denominator of $b_j$ divides $10^{|W_j|}-1$: the numerator block and its all-fives comparison have equal units digits. Thus $P_j$ is integral on the chosen exponent class. At the lower end $T(P_j(0))=-1/9$ has every 10-adic digit equal to one, giving $H_j(0)=0$.

In addition **$H_j(1)=10$ for every $j\ge2$**. Write $b_*=22/303$ and $c_i(b)=[X^i]T(P_b)$. The coefficients in ascending order are

$$-1/9,\quad -(2+b)/6,\quad (2+b)^2/2+b/6,\quad -(2+b)b,\quad b^2/2+5/9,\quad -10(2+b)/3,\quad 10b/3,\quad 0,\quad 50/9.$$

Each $b_j$ agrees with $b_*$ modulo $10^{4j-1}$ in the 10-adic integers: the words share their last $4j$ digits, their denominators $10^{|W|}-1$ reduce to $-1$ at this precision and division by $10/3$ loses one digit. In particular $b_j$ is even, and all $c_i$ have prime-to-ten reduced denominators. Define $S_i(b)=\sum_{h\ge i}c_h(b)$. The phase-zero errors are $e_i=\{S_i\}$ except at a lower-term borrow; $S_0=1$ is fixed and every $S_i$ for $1\le i\le8$ is nonintegral below. The same fraction argument gives $r=\lambda$ for every block.

The words also share their first $4j$ digits, giving $|b_j-b_*|\le(3/10)10^{-4j}$. On $0\le b\le1/10$, $\sum_i|c_i'(b)|<12$. At the seed, the list below shows that every nonzero $e_i$ is more than $1/1000$ from every tenth. All the floors of $S_i$ and all leading fractional digits therefore agree. Each $c_i(b_j)-c_i(b_*)$ is divisible by $10^3$ in both local components: the most any coefficient loses is the factor 2 in its denominator. Consequently $e_i,\mu_i$ are also congruent modulo $10^3$ to their seed values.

| Block $i$ | $\lambda_i=e_{i+1}$ at $b_*$ | Preceding digit | Steps until equal low residuals | Contribution to $H(1)$ |
|---:|---:|---:|---:|---:|
| 0 | $1/9$ | 5 | 0 | $2/5$ |
| 1 | $415/909$ | 2 | 0 | $1/10$ |
| 2 | $27230/91809$ | 6 | 1 | $-9/5$ |
| 3 | $13682/30603$ | 9 | 0 | $3/10$ |
| 4 | $8/9$ | 8 | 1 | 1 |
| 5 | $725/909$ | 5 | 2 | 10 |
| 6 | $5/9$ | 5 | 0 | 0 |
| 7 | $5/9$ | 5 | 0 | 0 |
| 8 | 0 | 0 | 1 | 5 |

For each block the integer edit $\mu_i+\lambda_i=\lfloor S_i\rfloor-\lfloor S_{i+1}\rfloor$ stays fixed. The first three low digits of both $\mu_i$ and $-\lambda_i$ agree with the seed. Since the two seed residuals coincide after at most two shifts, the two edited residuals do too: after $t$ shifts their difference is the fixed edit minus the same difference of the first $t$ digits, divided by $10^t$. All contributing edge digits, including the one-digit lookahead, therefore agree. The fractional term is $(|d-a|-|u-a|)/10$ where $a=\lfloor10\lambda_i\rfloor$ and $u$ is the low digit of $-\lambda_i$. This term also agrees. Summing the column and subtracting the omitted leading edge $5$ proves the assertion. The case $j=1$ gives the same result by direct exact evaluation.

The infinitely many different coefficients and primitive periods therefore pass the leading square, the trailing square, and the interior discriminant $8H_j(1)+1=81$ simultaneously. Evaluation at a single interior point does not prove that the entire polynomial is a square.

In fact their full square identities are impossible. Write $t_i$ for the block values at 1 and $s_i=\Phi_{d_i}(\lambda_i)$ for their slopes. On this family all suffix differences are constant corrections, so the block at $-1$ is $t_i-2s_i$. The omitted leading edge is $5X^8$, contributing $-5$ at $-1$. For the seed, the first three fractional output digits of $s_0,\ldots,s_8$ are, as thousandths, $(400,211,473,503,0,222,0,0,0)$. Substituting these lower endpoints in $\sum(-1)^i(t_i-2s_i)-5$ yields $-10674/1000$. The omitted tails can raise that value by at most $8/1000$ since only the four odd positions have a positive slope coefficient. Hence $8H_*(-1)+1\le-84328/1000$. For every marker in the proved neighborhood, the predecessor and first fractional digit agree, so each slope differs from its seed slope by at most $1/10$. All $t_i$ and the leading correction are fixed. Thus $|H_j(-1)-H_*(-1)|\le9/5$ and $8H_j(-1)+1\le-69928/1000$.

## A globally positive family and a coefficient obstruction

For this second family take $W_j=(6468)^j(642468)(6468)^j$, $b_j=(0.\overline{W_j}-8/9)/(4/3)$, and

$$P_b(X)=\tfrac43 X^4+bX^2-(\tfrac13+b)X+3.$$

Every word is primitive (a unique digit 2), has all cyclic edges equal to 2, and ends in 8. The difference of the word integer and the corresponding all-eights integer is divisible by 4, as its last two decimal digits differ by 20 with the same units digit. Hence $b_j$ has prime-to-ten denominator dividing $10^{|W_j|}-1$, and the polynomial takes integer values on the phase-zero decimal progression. The two ends of the repeating strings converge to the seed $6468$, giving $b_j\to b_*=-55/303$ both in the real numbers and in the 2- and 5-adic integers. W125's positive-walk leading coefficient is $16/9$ for the discriminant. At the lower end $T(3)=6$ gives augmented 10-adic edge value 6 and constant discriminant 49.

For all sufficiently large $j$, write $Q_j=8H_j+1$. Then

$$Q_j(1)=(51/5)^2,\qquad Q_j(x)>0\quad\text{for every real }x.$$

The seed source is $P=(404X^4-55X^2-46X+909)/303$. At the seed, the following table uses exact rationals. The last column is the integer formed by the first four fractional edge digits of the slope, with leading zeroes understood. Each slope is in the closed interval from that integer divided by 10,000 to its successor divided by 10,000.

| $i$ | $\lambda_i$ | $r_i$ | $\mu_i$ | $d_i$ | Low shifts | $t_i=E_i(1)$ | $\lfloor 10^4s_i\rfloor$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 6 | 3 | 1 | $63/10$ | 3000 |
| 1 | $19/606$ | $161/303$ | $-161/303$ | 8 | 0 | $61/100$ | 8322 |
| 2 | $60148/91809$ | $60148/91809$ | $-60148/91809$ | 8 | 0 | 0 | 2104 |
| 3 | $2603/20402$ | $6402/10201$ | $-6402/10201$ | 9 | 0 | $57/100$ | 8152 |
| 4 | $4/9$ | $4/9$ | $41/9$ | 8 | 1 | $27/5$ | 4000 |
| 5 | $196/303$ | $196/303$ | $-196/303$ | 8 | 0 | 0 | 2222 |
| 6 | $8/9$ | $8/9$ | $-8/9$ | 8 | 0 | 0 | 0 |
| 7 | $8/9$ | $8/9$ | $-8/9$ | 0 | 0 | $4/5$ | 8000 |
| 8 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

To justify persistence, all $2c_i$ are integral at 2 and 5. Write $S_i=\sum_{h\ge i}c_h$. For the phase-zero exponent, the fractional part of $A_i(X)-S_i$ is either zero or $1/2$, according to the parity of $\sum_{h>i}2c_h$: its double is an integer, and its reduction modulo 2 follows by setting $X=0$ there. These parities stabilize under the 2-adic convergence of $b_j$. Thus the block errors $e_i$ depend continuously on $b$ in both senses near the seed whenever the fractional-part operation does not cross an integer. The two possible boundary entries $e_0=e_1=0$ are fixed: $S_0=T(P_b(1))=10$ and $S_1=4$, with constant 2-adic parities and positive lower coefficient $c_0=6$. The top boundary is fixed as well. All other errors in the table are nonintegral. For $r_i=\{\lambda_iX\}$ the same argument gives $r_i=\{\lambda_i+\epsilon_i/2\}$ for a locally constant $\epsilon_i\in\{0,1\}$. In every nonconstant case $\lambda_i$ and $r_i$ have nonterminating reduced denominators. Their first four decimal digits therefore stabilize under real convergence. The 10-adic predecessor digits and the low digits used in the suffix correction stabilize too. The integer corrections $\mu_i+r_i$ are continuous in the ordinary real topology here and stabilize as integers. As in the first family, the two residuals in each row coincide after the listed finite number of shifts. These facts fix every $t_i$ and the four slope digits used in the table for all sufficiently large $j$.

The leading input coefficient $8/9$ requires the canonical leading-edge correction $(8/10)X^8$; this vanishes from all coefficients considered below. Summing the block values at 1 and subtracting $8/10$ gives $H(1)=322/25$ and $Q(1)=2601/25$. For $1\le i\le5$, the exact relation is $q_i=[X^i]Q=8(t_i-s_i+s_{i-1})$. The table therefore gives the following rational enclosures valid throughout the neighborhood:

| Coefficient | Lower bound | Upper bound |
|---|---:|---:|
| $10^4 q_1$ | 6216 | 6232 |
| $10^4 q_2$ | 49736 | 49752 |
| $10^4 q_3$ | −2792 | −2776 |
| $10^4 q_4$ | 465208 | 465224 |
| $10^4 q_5$ | 14216 | 14232 |

The polynomial has degree 6, $q_0=49$ and $q_6=16/9$ by the endpoint computation. Using $|x|^{2h+1}\le(x^{2h}+x^{2h+2})/2$, the enclosures imply

$$Q(x)\ \ge\ (49-1/2)+(4-1/2-1/2)x^2+(46-1/2-3/4)x^4+(17/10-3/4)x^6>0.$$

Nevertheless $Q$ is not a polynomial square. If $Q=(7+ux+vx^2+wx^3)^2$, then $w=\pm4/3$, $u=q_1/14$, and $v=q_5/(2w)$. It follows that $q_2=(q_1/14)^2\pm(21/4)q_5$. The displayed enclosures put $q_2$ strictly between 4.97 and 4.98, whereas the required expression is either negative or greater than 7. Every sufficiently long marker therefore fails this cross-coefficient test despite all three square checkpoints and global positivity. More generally, a coefficientwise convergent sequence of fixed-degree polynomial squares with fixed nonzero leading coefficient has square polynomial limit. The root coefficients are recovered recursively and continuously from the leading end once its sign is fixed.
