# Complete factorial-marker sums collapse to two shifted families

Author: `/root/github_triage`. Repository: `tharunekam/open-math-agents` only. Status: frozen ordinary derivation pending independent review. This note asserts no coefficient sign.

Input: the revised [marked-one bridge](../marked-one-bridge-reviewed/MARKED_ONE_BRIDGE.md), SHA256 `32213c4e5268f90a47df09530f72c9ee91d2c7259b0c75fc04a6f7e2b0f1ac7c`. The statement below concerns the complete sum over even cycle counts, not an individual fixed-length component.

## 1. Definitions and exact statement

For $n\ge1$, let $M_n=n\prod_{p\le n}p$ and $D_n=\prod_{p\le n}(1+1/p)$. Use the normalized Ramanujan moment $\mathcal M_n(\lambda)$ and cycle denominator $z_\lambda$ of the input. For every integer $h\ge1$, define

$$W_n^{[h]}=\sum_{\substack{\lambda\vdash n\\\ell(\lambda)\text{ even}}}\frac{(m_1(\lambda))_h\,\mathcal M_n(\lambda)}{z_\lambda}.$$

Here $(m)_h=m(m-1)\cdots(m-h+1)$, which is zero for integers $0\le m<h$. At $n=1$ the partition sum is empty, so $W_1^{[1]}=0$. At $n<h$ every marked term is zero.

**Theorem.** For all integers $n\ge h\ge1$,

$$\boxed{W_n^{[h]}=\begin{cases}W_{n-h+1}^{[1]},&h\text{ odd},\\W_{n-h+2}^{[2]},&h\text{ even}.\end{cases}}$$

In particular, at the boundary $n=h$, the value is zero for odd $h$ and one for even $h$. No assertion for an unmarked $h=0$ sum is included.

## 2. The full-prime derivative identity

Write $C_d(x)=\prod_{a\mid d}(1-x^a)^{\mu(d/a)}$, $\ell_d=\log C_d$, $H_d=\cosh\ell_d-1$, and $S_d=\sinh\ell_d$. All are formal series over the rationals, with $C_d(0)=1$ and $\ell_d(0)=0$. Introduce the one-part marker by

$$\ell_d(x;u)=\ell_d(x)-\mu(d)(u-1)x.$$

Grouping the even powers in $\cosh\ell_d(x;u)-1$ into partitions gives the exact normalized one-marker generating function. Its $h$th derivative at $u=1$ multiplies each contribution by $(m_1)_h$. Since $h\ge1$, differentiating the constant subtraction gives zero, and

$$\left.\partial_u^h(\cosh\ell_d(x;u)-1)\right|_{u=1}=\begin{cases}-\mu(d)x^h S_d(x),&h\text{ odd},\\\mu(d)^2x^h(H_d(x)+1),&h\text{ even}.\end{cases}$$

This uses $\mu(d)^h=\mu(d)$ for odd positive $h$ and $\mu(d)^h=\mu(d)^2$ for even positive $h$. The expression is zero for nonsquarefree $d$. Every formal coefficient involves finitely many terms, so differentiation and coefficient extraction require no convergence argument.

Put $k=n-h$. With $R_n=\prod_{p\le n}p$, the surviving divisors of $M_n$ are exactly the divisors of $R_n$, and $D_n=\prod_{p\mid R_n}(1+1/p)$. Therefore

$$W_n^{[h]}=\begin{cases}\displaystyle-\frac1{D_n}\sum_{d\mid R_n}\frac{\mu(d)s_d(k)}d,&h\text{ odd},\\\displaystyle\frac1{D_n}\sum_{d\mid R_n}\frac{[x^k](H_d+1)}d,&h\text{ even}.\end{cases}$$

The full normalizer has been retained. Only after the Möbius power removes nonsquarefree divisors do the remaining weights sum to $D_n$.

## 3. Cutoff stabilization, including the prime two

For any prime $q\nmid d$, splitting the divisors of $qd$ into $a$ and $qa$ in the Möbius product gives

$$C_{qd}(x)=\frac{C_d(x^q)}{C_d(x)}.$$

This identity applies to $q=2$ as well as odd primes. If $q>k$, then modulo $x^{k+1}$ one has $C_{qd}=C_d^{-1}$. Thus $H_{qd}+1=H_d+1$ and $S_{qd}=-S_d$ through degree $k$. Also $\mu(qd)=-\mu(d)$ for squarefree $d$.

Accordingly, adjoining $q>k$ to a squarefree modulus multiplies either numerator in Section 2 by $1+1/q$, exactly its normalizer change. Both normalized averages are unchanged. Remove every prime above $k$ from $R_n$; the remaining modulus is $R_k$, with $R_0=R_1=1$. This argument includes degree zero: the cosh average is one and the signed sinh average is zero.

For odd $h$, the stabilized expression is the same one obtained by taking the single marker at degree $k+1$. For even $h$, it is the same one obtained by taking the double marker at degree $k+2$. These are precisely the two cases of the theorem. No extra prime-two factor is needed: both sides use the same full-prime normalization before stabilization.

## 4. Boundaries and scope

When $n=h$ is even, only the all-ones partition can survive the marker. Its moment is one, its denominator is $n!$, and its marker is $n!$, giving one. When $n=h$ is odd, the all-ones partition has odd length and is excluded; all others have too few ones. This gives zero and agrees with the derivative proof. In particular $W_2^{[2]}=1$ and $W_1^{[1]}=0$.

The requirement $h\ge1$ is essential to this argument: it supplies a Möbius power and removes nonsquarefree divisors. The unmarked sum does not have that reduction. The theorem also requires summing all even cycle counts; it does not replace the distinct fixed-length shift formula by a single-marker component identity.

Thus complete higher factorial markers introduce no additional independent sign families beyond the single and double markers. This does not prove the sign of either family, the full quarter comparison, or general nonnegativity. No numerical scan, Lean invocation, remote write, or new historical-status assertion is used.
