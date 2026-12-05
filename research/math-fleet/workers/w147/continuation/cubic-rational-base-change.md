# Rational elliptic curves over nonnormal cubic fields

The obstruction to embedding a number field in a quadratic extension of a totally real field leaves a second route when the elliptic curve descends. Let $E_0/\mathbb Q$ be an elliptic curve, $K/\mathbb Q$ a nonnormal cubic field, and $E=E_0\times_{\mathbb Q}K$. The Galois closure of $K$ has group $S_3$. Its action on the three embeddings has permutation representation $1\oplus\rho$, where $\rho$ is the two-dimensional standard representation. Artin formalism gives

$$L(E/K,s)=L(E_0/\mathbb Q,s)L(E_0,\rho,s).$$

The quadratic resolvent fixes $A_3$. Either nontrivial character of $A_3$ induces $\rho$. The rational curve is modular, and the standard Artin representation is automorphic in this dihedral case. Lemke Oliver and Thorne explain in Section 3 that the rank-two Rankin–Selberg twist is holomorphic. Their paper uses central point $1/2$ in automorphic normalization. The registered uncompleted arithmetic L-series uses central point $1$. This result applies, for example, to base changes of rational curves to $\mathbb Q(\sqrt[3]{2})$, even though that cubic cannot embed in the totally real quadratic-extension family. [Lemke Oliver and Thorne, Section 3](https://arxiv.org/pdf/1810.04018#page=5)

## Local factors away from bad and ramified primes

Let $P(t)=1-at+qt^2$ with Frobenius trace $a$ and determinant $q$ at a good rational prime unramified in $K$. At residue degree $d$, the eigenvalues are raised to the $d$th power and the Euler variable becomes $t^d$.

| Cubic splitting type | Base-changed Euler denominator | Standard-twist factor after removing $P(t)$ |
| --- | --- | --- |
| $1+1+1$ | $P(t)^3$ | $P(t)^2$ |
| $1+2$ | $P(t)[1-(a^2-2q)t^2+q^2t^4]$ | $P(t)P(-t)$ |
| $3$ | $1-(a^3-3aq)t^3+q^3t^6$ | $1+at+(a^2-q)t^2+aqt^3+q^2t^4$ |

For a root of $w^2+w+1=0$, the quartic in the last row equals $P(wt)P(w^2t)$. The worker source gives these identities over every commutative ring. It verifies the polynomial part of the comparison only. Identifying all registered Euler factors, treating bad and ramified primes, and connecting the classical global theorem to the exact Lean L-series are further steps. Curves over $K$ without rational descent require a different argument. The exact BSD rank and leading coefficient are additional arithmetic conditions. [Lean source](https://github.com/tharunekam/math-work/blob/cbdf179a81ce58d395c6be7a9a15a5e4077103f9/research/math-fleet/workers/w147/continuation/CubicEulerFactors.lean)
