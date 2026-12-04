# Cubic coefficient for the one-box partition

Use the standard Schur functions and set \(z=1/N\). For the proposed identity

\[
\sum_{\mu\supseteq\lambda}
C(\lambda,\mu)\frac{t(\mu)^2}{s_\mu(1^N)}
=\frac{t(\lambda)^2}{s_{\lambda'}(1^N)},
\]

the case \(\lambda=(1)\) has left-hand coefficients \((1,0,41)\) in degrees \(1,2,3\) of \(z\). Its right-hand coefficients are \((1,0,0)\). This comparison assumes exactly the displayed denominator and the definition of \(C\) below. Attribution of this normalization to any source requires a separate check.

## Schur coefficients

Since \(s_{(1)}(x)=\sum_i x_i\), degree completion gives
\[
s_{(1)}\!\left(\frac{x_1}{1-x_1},\frac{x_2}{1-x_2},\ldots\right)
= \sum_{m\ge1}p_m(x),\qquad p_m(x)=\sum_i x_i^m .
\]
Thus \(C((1),\mu)\) is the coefficient of \(s_\mu\) in \(p_{|\mu|}\). The Frobenius character formula gives that coefficient as the irreducible character \(\chi^\mu((|\mu|))\) on a single full-length cycle. By the Murnaghan–Nakayama rule the entire diagram must be a border strip. A partition diagram is such a strip precisely when it is a hook, and the character of a hook is \((-1)^{\ell(\mu)-1}\). In particular
\[
p_1=s_{(1)},\quad
p_2=s_{(2)}-s_{(1,1)},\quad
p_3=s_{(3)}-s_{(2,1)}+s_{(1,1,1)} .
\]

## Hook–content specialization and truncation

For a cell in row \(i\) and column \(j\), let \(c=j-i\). Let \(H_\mu\) be the product of all hook lengths, let \(P_\mu(N)=\prod_{\square\in\mu}(N+c(\square))\), and take \(t(\mu)=\prod_{c(\square)\ne0}c(\square)\). In particular \(t((1))=1\) by the empty-product convention. The standard hook–content formula is
\[
s_\mu(1^N)=P_\mu(N)/H_\mu,\qquad
\frac{1}{s_\mu(1^N)}
=H_\mu z^{|\mu|}\prod_{\square\in\mu}(1+c(\square)z)^{-1}.
\]
The factors after \(z^{|\mu|}\) are units in \(\mathbb Q[[z]]\). Consequently each term for a partition of size \(m\) has order at least \(m\). There are finitely many partitions of each size, which both defines the coefficientwise sum and makes every size above three irrelevant modulo \(z^4\). This argument uses polynomial specialization in the indeterminate \(N\).

| \(\mu\) | \(C((1),\mu)\) | \(t(\mu)\) | \(H_\mu\) | \(P_\mu(N)\) | Standard summand modulo \(z^4\) |
|---|---:|---:|---:|---|---|
| \((1)\) | 1 | 1 | 1 | \(N\) | \(z\) |
| \((2)\) | 1 | 1 | 2 | \(N(N+1)\) | \(2z^2-2z^3\) |
| \((1,1)\) | −1 | −1 | 2 | \(N(N-1)\) | \(-2z^2-2z^3\) |
| \((3)\) | 1 | 2 | 6 | \(N(N+1)(N+2)\) | \(24z^3\) |
| \((2,1)\) | −1 | −1 | 3 | \(N(N+1)(N-1)\) | \(-3z^3\) |
| \((1,1,1)\) | 1 | 2 | 6 | \(N(N-1)(N-2)\) | \(24z^3\) |

The size-two terms contribute \(-4z^3\) in total and the size-three terms contribute \(45z^3\). The resulting \(41z^3\) discrepancy disproves the displayed standard-Schur identity. The one-box shape is self-transpose, so its right-hand side is exactly \(1/N\).

## Alternative denominator

If the denominator is \(H_\mu P_\mu(N)\), each summand in the final column is divided by \(H_\mu^2\). The right-hand side for the one-box shape remains \(z\). The size-two terms are \(z^2/2-z^3/2\) and \(-z^2/2-z^3/2\). The size-three terms are \(2z^3/3,-z^3/3,2z^3/3\), respectively. The cubic coefficient therefore cancels, \(-1+(2/3-1/3+2/3)=0\). This calculation verifies agreement through degree three under the alternative convention. Higher orders and other partitions require further argument.

## Reproduction

From this directory, run `python3 check.py`. The script uses the Python standard library and rational arithmetic. The captured output is in `output.txt`.
