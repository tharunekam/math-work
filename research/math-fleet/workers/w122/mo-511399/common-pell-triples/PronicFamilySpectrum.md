# Four square-producing inputs on a family containing two published examples

For every positive integer $n$, put $t=n(n+1)$, $a=t-1$, $b=4t$, and $r=2t-1$. The coefficient pairs are primitive because $t$ is even and $a$ is coprime to $4t$. For each sign $\epsilon$ start $p_0=1,q_0=\epsilon$ and iterate

    p' = r p + a q,       q' = b p + r q.

At index $j$ write $u=(p_j^2-1)/a$, $v=(p_{j+1}^2-1)/a$, $w=ru+p_jq_j$, and $c=a+b+bw$. For every $j\ge 1$ with $a\mid w$, the primitive triple $(a,b,c)$ gives four distinct positive integral inputs $1,u,w/a,v$ for which $F(x)=(1+ax)(1+bx)(1+cx)$ is a square. Every $n$ has infinitely many such indices in each sign.

## Proof and exact index congruences

The identity $ab+1=r^2$ preserves $bp^2-aq^2=b-a$. Expanding the recurrence gives

    v = a+b+(2ab+1)u+2rpq,       v+u = a+b+2rw,       w² = uv+1.

The first equation establishes integrality by induction, and the invariant gives $1+bu=q^2$. Since $b=2(r+1)$, we have $c=u+v+2w$, $1+cu=(u+w)^2$, and $1+cv=(v+w)^2$. For $R=w/a$, the identity $c=a+b+abR$ gives $1+cR=(1+aR)(1+bR)$. Also $4a+b=4r$ gives $(2p+q)^2=4w+5$, hence

    1+c = t(2p+q)²,            F(1) = [t(2p+q)(2n+1)]².

At $j=1$ both coordinates are positive and $u=t+1$ or $9t-3$. The recurrence gives $v>(2ab+1)u>a^2u$. Thus $u<w/a<v$, and $u>1$. The positive coordinates and $u,w,c$ grow strictly along each branch.

Each $w_j$ is an integral polynomial in $t$, by the three recurrences for $p,q,u$. Evaluation at $t=1$ gives $p_j=1, q_j=4j+\epsilon , u_j=4j^2+2\epsilon  j$, and $w_j=4j^2+(4+2\epsilon )j+\epsilon$. If $\sigma =3$ for the positive sign and $1$ for the negative sign, regularity is equivalent to

    (4j+σ)² ≡ 5  (mod a).

Since $4a=(2n+1)^2-5$, each odd prime power dividing $a$ away from 5 has exactly the two roots $\pm (2n+1)$. When 5 divides $a$, its valuation is one and its only root is zero. The Chinese remainder theorem gives exactly $2^{\omega (a)-[5\mid a]}$ eligible classes modulo $a$ for each sign, including the unique class modulo one.

Petričević's triple $(5,24,3749)$ has $n=2,\epsilon =-1,j=1$ and inputs $1,7,31,3432$, together with 145. Dujella's $(1,8,28440881)$ has $n=1,\epsilon =+1,j=4$ and inputs $1,609960,3555109,20720703$, together with 666. Both existing examples and Dujella's fixed $(1,8)$ four-input family are recorded in Problem 1.5 of [Dujella's December 3 update](https://web.math.pmf.unizg.hr/~duje/pdf/open2.pdf). The pronic construction was derived independently on two branches of this project. The companion prescribed-input theorem and generalized Pell chart extend the construction in other directions.

## Complete bounds for fixed inputs

Fix $t$ and an integer $x>1$. Let $S=2p+q, H=2p+aS, A=t(t-1), B=3t+1, D=(1+ax)(1+bx)$. The norm invariant gives $H^2=AS^2+B$. If $F(x)$ is a square then $D(txS^2+1-x)$ is a square. Set $s=S^2, K=ADtx, B_1=BDtx, B_2=(1-x)AD$. The integer $W=S H\sqrt{F(x)}$ satisfies

    W² = s(As+B)D(tx s+1−x).

Substitution of $U=Ks, Y=KW$ gives $Y^2=U(U+B_1)(U+B_2)$. Put $L=B_1+B_2>0, C=B_1B_2$. Then $X'=9U+3L, Y'=27Y$ satisfy a monic short Weierstrass equation with coefficients

    α = 81C−27L²,       β = 54L³−243LC,       Δ = 3¹²[B₁B₂(B₁−B₂)]² > 0.

Here Δ is the polynomial discriminant. The program verifies $0<\Delta <10^{140}$, $|\alpha |<10^{50}$, and $L>0$ for each input it classifies. Write $d$ for the number of decimal digits of Δ. Theorem 1 of [Hajdu and Herendi](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf) gives

    log max(|X'|,|Y'|) ≤ 5·10⁶⁴ c₁ log(c₁)(c₁+log(c₂)).

Their explicit constants satisfy $10^4<c_1<10^{11}\sqrt{\Delta }$, $1<c_2<10^{107}$ throughout this range. Thus the right side is less than $10^{90}\Delta$. On either branch $S_j\ge 2^j$ for $j\ge 1$, by positivity from $j=1$ and $r\ge 3$. Since $X'>S_j^2$, every possible positive index is below $10^{90+d}$.

For each odd prime $p\le 65000$ away from $ab$, the norm-one unit $r+\sqrt{ab}$ has order dividing $p-(ab/p)$. The modular program computes its exact order by trial division of that upper bound and quadratic-algebra powering. If the $j$-th unit power is $\lambda +\mu \sqrt{ab}$, then $S_j=(2+\epsilon )\lambda +(b+2\epsilon  a)\mu$. Checking whether $D(tx S_j^2+1-x)$ is a square modulo $p$ is therefore periodic in $j$.

At stage $h$ the program holds all surviving nonnegative residues modulo $\ell =\operatorname{lcm}(1,\ldots ,h)$ below the proven index bound. It lifts every residue when the modulus grows, and applies every eligible prime whose order first divides that modulus. An empty residue set closes the case immediately. Once $\ell$ exceeds the bound each remaining residue is a single integer. The replay checks small indices directly with integer square roots, checks any large residual against every available prime, and reports failure if an unresolved case remains. Degenerate seeds at index zero are permitted in the calculation and excluded from the positive-index conclusions.

## Complete positive-index census for two base pairs

For each sign on each of the bases $(1,8)$ and $(5,24)$, the following table gives **every** hit with $2\le x\le65536$ at **any** positive index. It includes indices that fail the four-input regularity congruence. Every missing index has no input in this range.

| t | Sign | Index | All inputs from 2 through 65,536 |
|---:|---:|---:|---|
| 2 | -1 | 1 | 3, 19, 120 |
| 2 | -1 | 2 | 120, 701, 4095 |
| 2 | -1 | 3 | 4095, 23869 |
| 2 | 1 | 1 | 15, 89, 528 |
| 2 | 1 | 2 | 528, 3079, 17955 |
| 2 | 1 | 3 | 17955 |
| 2 | 1 | 4 | 666 |
| 6 | -1 | 1 | 7, 31, 145, 3432 |
| 6 | -1 | 2 | 3432 |
| 6 | 1 | 1 | 51, 24640 |
| 6 | 1 | 2 | 24640 |

The 262,140 fixed-input and sign cases required 139,723,377 modular tests. The largest intermediate list contained 22,224 residues. Every case closed by stage 467. The two exceptional inputs 666 and 145 occur at exactly one positive index on their respective two-branch base families. A second calculation enumerates the entire input interval directly on the first twelve positive indices of each branch using the original recurrence and exact integer square roots.

## Two finite searches across 600 coefficient pairs

For each $1\le n\le600$, each sign, and each eligible residue class modulo $a$, take its first six positive representatives. This gives 24,792 primitive models, with largest index 2,163,293. Checking every $2\le x\le65536$ gives 1,624,743,720 input tests. Sixty-four modular square tests leave 22 survivors across the entire search. Exact integer square roots recover the published extra inputs 666 and 145.

A complementary search uses the signed positive-seed index $J=j$ for the positive branch and $J=-j-1$ for the negative branch. Reflection under the inverse matrix sends $(p_{-j},q_{-j})$ to $(p_j^-,-q_j^-)$, so the two adjacent $u$-values at $J,J+1$ exchange positions on the negative branch and produce the same $c$. For each distinct $i=\lfloor J/2\rfloor,\lceil J/2\rceil$ use the bilateral positive-seed roots $p_i,q_i$ and $u_i$. The two moving inputs are

    x = uᵢ+2ℓpᵢ+aℓ²,           x = uᵢ+2ℓqᵢ+bℓ².

One linear factor is a square by construction. For $1\le|\ell|\le512$ there are 76,161,024 attempted shifts on the same models. Modular filtering leaves 120 candidates, including zero, nonpositive or already guaranteed inputs as applicable. Exact evaluation recovers 666 at $i=2,\ell=1$ in the second formula and 145 at $i=-1,\ell=3$ in the second formula. The half-index shift observation arose from the companion generalized Pell chart. Both finite searches recover precisely these two extra inputs within their stated domains.

Run `node verify-pronic-spectrum.mjs` in this directory for the complete arithmetic replay. The underlying mathematical question asks for six positive inputs on a single triple. The construction guarantees four inputs on each of infinitely many triples. The all-index classifications cover the two stated base pairs.
