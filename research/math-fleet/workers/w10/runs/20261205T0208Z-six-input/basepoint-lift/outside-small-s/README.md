# Testing nonintegral origins with an outside prime in the denominator

We tested 85 primitive coefficient triples from elliptic curves of conductor at most 1000. Each normalized origin has reduced abscissa denominator $p^2$ for a prime $71<p\le1000$, so it escapes the 20-prime table certificate in the parent packet. None of the 85 has any positive integer mark through $10^{100}$. The set of 85 curves with specified primes comes from the chord construction below and covers no other curve–prime pairs.

The primary data and source hashes are in ../provenance.json. We took the R. von Känel–B. Matschke 5,113-curve bounded-conductor input, SHA-256 da02f438b09ddf089dff299efc834795892610f4214d145888d132246aee91eb. For each of its 429 split minimal curves we completed the square, getting the monic equation $Y^2=\prod_i (X-e_i)$. We applied the exact chord and tangent law to every pair of distinct-abscissa finite non-2-torsion representatives and both signs, as well as each non-2-torsion double. We checked 28,068 sums and verified the curve equation for each finite result. Eighty-five outer-component origins had denominator $p^2$ for prime $71<p\le1000$, all on distinct curve–prime pairs. Primitivization gives e.g. $(61731,632043,2921212)$ on 798d2, with $O=182670/89^2$; on 760e2 it gives $(23409,455058,15424219)$ with $O=37465/73^2$. Each triple satisfies $p^2\mid\gcd(b-a,c-a)$. The direct native-Python sieve performed 440,725 integer square-root tests after necessary square-residue filters; none of the 85 models had a mark between 1 and 65,536.

## Extending beyond the available point list

We independently searched for **every** outer-component rational abscissa $\max_i e_i<X\le10^{125}$ with reduced denominator $p^2$, on each selected curve–prime pair. Set $R_i=4e_i\in\mathbb Z$ and $X=m/p^2$ with $p\nmid m$. There are positive squarefree integers $d_i$ and positive integers $u_i$ with

$$
4m-p^2R_i=d_i u_i^2,\qquad d_1d_2d_3\text{ a square}.
$$

The product is a square since it equals $(8p^3Y)^2$ and is integral. A prime dividing $d_i$ must divide a second factor with odd valuation, hence it divides a root difference times $p^2$. The prime $p$ divides none of the three factors, since $p>71$ and $p\nmid m$. Therefore each $d_i$ divides the radical of $(R_i-R_j)(R_i-R_k)$. We enumerate $d_i,d_j$, compute the unique required $d_k=d_id_j/\gcd(d_i,d_j)^2$, and use exact congruences modulo $16,9,5,7,11,13,17,19$ as necessary conditions. We use the pair with the fewest retained classes.

For $R_i<R_j$, put $U=d_i u_i, V=u_j, D=d_i d_j$, and $N=d_i p^2(R_j-R_i)>0$. Then $U^2-DV^2=N$. For square $D$ we use factor pairs of $N$. Otherwise set $g=\gcd(U,V)$, so $g^2\mid N, p\nmid g$, and put $u=U/g, v=V/g, M=N/g^2$. We have $\gcd(v,M)=1$ because $u^2=M+Dv^2$ and $\gcd(u,v)=1$. Hence $z\equiv u/v\pmod M$ is a square root of $D$ modulo $M$. Set $r=(u-zv)/M$. Then $\gcd(r,v)=1$ and
$$
\left|\frac r v-\frac{\sqrt D-z}M\right|=
\frac1{v^2(u/v+\sqrt D)}<\frac1{2v^2}.
$$
By Legendre's continued-fraction criterion $r/v$ is a convergent. The script enumerates all square divisors $g^2$ consistent with $p\nmid g$, all modular roots $z$, and all convergents through the induced denominator bound for $V$. It handles $M=1$ directly, computes the floors of signed quadratic surds by integer arithmetic, and verifies each norm before trying the third factor. Every surviving abscissa receives an independent exact rational-square test on the original cubic.

Across 351 admissible classes and 2,428 surd streams, 30,859 norm solutions survived the two-factor conditions. The third factor and original cubic recovered exactly one outer abscissa on each of the 85 systems, namely its known chord origin. The controls compare all solutions of 1,056 independent small norm equations with direct enumeration and compare all outer abscissae of six small rational-curve denominator fibers with brute force. The files preserve all curve labels, roots and individual numerators.

For each such origin the rational least common multiple $L=\operatorname{lcm}_{\mathbb Q}(O-e_i)$ had reduced denominator exactly $p^2$, checked for every case. Therefore $X=O+Lx$ with positive integral $x$ can have reduced denominator $1,p,p^2$. Rational abscissae on an integral minimal Weierstrass model have square reduced denominator. If $v_p(X)<0$ for this odd $p$, the monic completed cubic, which is integral at $p$, has valuation $3v_p(X)$, necessarily even. Thus only $1$ and $p^2$ can occur. All integral abscissae come from the published table, subject to its completeness, and all outer abscissae of denominator $p^2$ through $10^{125}$ came from the new Pell computation. Their union gave no positive normalized mark. The smallest individual normalized range, attained at 888b2 and $p=131$, is larger than $4\cdot10^{100}$. The receipt gives each exact floor $(10^{125}-O)/L$. This bound uses only the table's integral-point completeness and the independently enumerated nonintegral points.

## Reproduction

Obtain the immutable bounded-conductor file identified in the parent packet as ../bounded-input.tmp. Run `python -B outside.py > outside.json` and `python -B small_root_pell.py > pell.json`. Python uses fractions, integer square roots and SymPy's exact factorization and modular-root functions. The parent search.py supplies the model parser, completed cubic, rational square tests and primitive origin normalization.
