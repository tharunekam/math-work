# Schur normalization in MathOverflow 414165

The displayed MathOverflow identity fails at the coefficient of $N^{-3}$ for the one-box partition. The coefficient on the left is 41, and the coefficient on the right is zero. This is also a counterexample to equation (31) of the September 2022 arXiv version of Marcel Novaes's paper. The paper's random-matrix comparison in equation (30) has a different summand. The same one-box calculation gives zero on both sides of (30) at this order.

## Which conventions the sources use

The question defines the substitution one variable at a time and expands the result in ordinary Schur polynomials. It specifies a formal expansion at large $N$ in Edit 2. Sam Hopkins mentioned the hook-content formula, and Marcel replied that he had used that formula in Maple. The question's public timeline contains eight comments and no posted answer. The other comments concern specializations, a determinant, skew-tableau identities and related work. No comment on that timeline changes the normalization. [Question](https://mathoverflow.net/questions/414165/identity-involving-schur-polynomials-binomial-coefficients-and-contents-of-part) · [Complete comment timeline](https://mathoverflow.net/posts/414165/timeline) · [Question revisions](https://mathoverflow.net/posts/414165/revisions)

Write $P_\rho(N)=\prod_{(i,j)\in\rho}(N+j-i)$ and let $H_\rho$ denote the product of hook lengths. On printed pages 4–5 of the preprint, equations (10) and (14) and the text just after (17) fix the conventional normalization. In particular,

$$
s_\rho(1^N)=\frac{d_\rho}{|\rho|!} P_\rho(N)
=\frac{P_\rho(N)}{H_\rho}.
$$

Equations (19)–(20) define the same substitution coefficients as the question. Equation (25) gives the nonzero-content product. On printed page 6, the weight multiplying $C_{\lambda,\rho}t_\rho^2$ in (30) becomes

$$
\frac{d_\rho}{|\rho|!P_\rho(N)}
=\frac{1}{H_\rho P_\rho(N)}
=\frac{1}{H_\rho^2 s_\rho(1^N)}.
$$

Equation (31) prints $1/s_\rho(1^N)$ for this weight. The ratio of the printed weight to the preceding one is $H_\rho^2$, which depends on the partition in the summation. The right-hand side requires its own $H_\lambda^{-2}$ factor because conjugation preserves hook lengths. The published journal preview reproduces the dimension-weighted random-matrix comparison. The equation numbers and the checks of (31)–(35) here refer to the accessible arXiv v1. [Preprint, pp. 4–5](https://arxiv.org/pdf/2209.05963#page=4) · [Preprint, p. 6](https://arxiv.org/pdf/2209.05963#page=6) · [Physica D preview](https://www.sciencedirect.com/science/article/abs/pii/S0167278922003153)

## A finite coefficient calculation

Let $p_r=\sum_i x_i^r$. For $\lambda=(1)$, the substituted Schur polynomial is $\sum_{r\ge1}p_r$. In degrees one through three,

$$
p_1=s_1,\qquad p_2=s_2-s_{11},\qquad p_3=s_3-s_{21}+s_{111}.
$$

These identities follow directly by expanding the Schur polynomials in monomials. Each $1/s_\mu(1^N)$ starts in degree $N^{-|\mu|}$, so partitions of size four and above cannot affect the tested coefficient.

| $\mu$ | $C_{(1),\mu}$ | $t_\mu^2$ | $H_\mu$ | Coefficient of $N^{-3}$ in the literal summand |
|---|---:|---:|---:|---:|
| $(1)$ | 1 | 1 | 1 | 0 |
| $(2)$ | 1 | 1 | 2 | −2 |
| $(1,1)$ | −1 | 1 | 2 | −2 |
| $(3)$ | 1 | 4 | 6 | 24 |
| $(2,1)$ | −1 | 1 | 3 | −3 |
| $(1,1,1)$ | 1 | 4 | 6 | 24 |

The right-hand side is exactly $1/N$. The table gives $0-2-2+24-3+24=41$ for the left. Under (30) the table entries acquire their respective factors $H_\mu^{-2}$, and their sum becomes $-1/2-1/2+2/3-1/3+2/3=0$.

The author's example with $\lambda=(1,1)$ supplies a second check. The degree-two and degree-three terms of the substitution of $s_{11}=e_2$ are $s_{11}+s_{21}-2s_{111}$. The displayed identity therefore gives $2N^{-2}-43N^{-3}+O(N^{-4})$ on the left and $2N^{-2}-2N^{-3}+O(N^{-4})$ on the right. Edit 2 reports $1/[N(N+1)]$ for the right-hand side, whereas $1/s_2(1^N)=2/[N(N+1)]$. The example disagrees with the question's own Schur specialization. [MathOverflow, Edit 2](https://mathoverflow.net/questions/414165/identity-involving-schur-polynomials-binomial-coefficients-and-contents-of-part)

## What the hook example verifies

For clarity, put $D=N(N^2-1)(N^2-4)$. The one-box residual after summing sizes 1 through 3 and subtracting $1/N$ is $(41N^2+124)/D$ under (31), and $8/D$ under (30). After summing sizes 1 and 2, the residual under (30) is $-1/[N(N^2-1)]$. The intermediate rational expressions in (32) and (33) are exactly these latter two residuals under (30). Their displays label them as full sums and omit the leading $1/N$, which their following asymptotic expressions include. The factors in the original rendered PDF were visually checked. [Preprint, p. 6, equations (32)–(33)](https://arxiv.org/pdf/2209.05963#page=6)

For a hook $\rho=(B,1^b)$, $H_\rho=(B+b)(B-1)!b!$ and $t_\rho^2=((B-1)!b!)^2$. Consequently $t_\rho^2/H_\rho=(B-1)!b!/(B+b)$. This is exactly the numerator and scalar denominator used in (35), with the remaining denominator $P_\rho(N)$. The paper attributes the hook identity to Max Alekseyev. Its hook calculation uses (30). The one-box counterexample leaves the general comparison (30) undecided. [Preprint, pp. 6–7, equations (34)–(45)](https://arxiv.org/pdf/2209.05963#page=7)
