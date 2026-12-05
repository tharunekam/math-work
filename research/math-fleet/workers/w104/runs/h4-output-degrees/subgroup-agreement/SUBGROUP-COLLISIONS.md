# Multiplicative subgroups containing three equal-sum pairs

Write $\Delta(n,d)$ for the differential uniformity of $x\mapsto x^d$ on $\mathbb F_{2^n}$. Each row gives a lower bound valid for every positive exponent $d$ satisfying $d\equiv 2^j\pmod h$ for some $j\ge0$, whenever $m\mid n$.

| $h$ | $m$ | Lower bound on $\Delta$ | Binary minimal polynomial | Pairs of exponents |
|---:|---:|---:|:---|:---|
| 89 | 11 | 6 | 0x9ef | (0,3), (9,62), (43,74) |
| 117 | 12 | 10 | 0x1fe1 | (0,1), (3,29), (5,13), (14,58), (45,109) |
| 451 | 20 | 10 | 0x1288a1 | (0,5), (62,431), (119,246), (165,324), (251,411) |
| 2169 | 24 | 6 | 0x1899fb3 | (0,37), (730,1008), (768,1686) |

Bit $i$ encodes the coefficient of $X^i$. For each irreducible polynomial $p$ in the table let $g=X\bmod p$. Polynomial division certifies that $g$ has order exactly $h$. The exponents in a row are distinct modulo $h$. Every pair $(u,v)$ in the row has the same nonzero sum $a=g^u+g^v$. Hence all listed powers are distinct elements in $\mathbb F_{2^m}$, and each $g^u$ has partner $g^u+a$. Raising these partners to exponent $d$ agrees with the $2^j$-power map on this subgroup. Their powered values sum to $a^{2^j}$. This gives the displayed fibre bound and the same witnesses persist in every extension containing $\mathbb F_{2^m}$.

The exact count in the direction $a=1$ on this subgroup with zero adjoined is respectively 2, 4, 2 and 4. The listed directions yield respectively 6, 10, 10 and 6. For $h=89$ the pre-existing W23 agreement bound in the degree-11 field gives $89\cdot90/2047<4$. At $n=22$, $d=91$, all agreement bounds on every subfield pass, and the full normalized output-one fibre has exactly four points. The order-89 pairs nevertheless prove $\Delta(22,91)\ge6$ since $91\equiv2\bmod89$.

## A second obstruction from two multiplicative subgroups

Set $N=2^m-1$. For each $j$, take $h=\gcd(d-2^j,N)$, $g=\gcd(d+2^j,N)$ and $r=N/h$. Then
$$h(h+g)\le \Delta(n,d)\,(2^m-1)\qquad(m\mid n).$$
This holds for every positive exponent. A four-fibre bound therefore requires $h(h+g)\le4N$ in every subfield. It strengthens the single-group restriction $h(h+1)\le4N$ whenever $g>1$.

The groups of orders $h,g$ have trivial intersection: a common divisor divides the odd integer $N$ and $2^{j+1}$. Hence $g\mid r$. For $x\notin\{0,1\}$ put $t=x/(x+1)$. This bijects those inputs with the nonidentity elements of the multiplicative group, and the normalized derivative is
$$D(x)=\frac{1+t^d}{(1+t)^d}.$$
For $t\in\mu_h$ this equals $(1+t)^{2^j-d}\in\mu_r$. For $t\in\mu_g$ it equals $t^{-2^j}(1+t)^{2^j-d}\in\mu_r$. The inputs 0 and 1 also have output in $\mu_r$. Thus $h+g$ distinct inputs map into $r$ outputs. This proves the inequality and transfers the witnesses to all extension fields. In the signed CRT case $g=r$, the condition $h>3r$ forces at least six preimages since derivative fibres have even size.

For $m=11,h=89,r=g=23,d=217,j=7$, 112 inputs occupy 23 outputs. In degree 22 the exponent is a unit and its full output-one fibre has size four. The signed CRT condition covers 682 unit Frobenius orbits in degree 22. Exactly 680 pass the original single-group agreement bound in every subfield. The supplied counter checks these counts from ordinary integer gcds.

## Coverage among eligible exponents

Restriction from units modulo $2^n-1$ to units modulo $h$ is surjective whenever $m\mid n$. The fraction satisfying the row's congruence is $\operatorname{ord}_h(2)/\varphi(h)$, respectively $1/8,1/6,1/20,1/60$. The fractions also hold for Frobenius orbits because each eligible unit has orbit length $n$. In degree 22 this gives 15,004 of the 120,032 unit Frobenius orbits for the first row alone.

The direct comparison with the single-subgroup agreement bound at all divisors of each displayed ambient degree is:

| $h$ | $n$ | Certified orbits | Covered by the original agreement bound | Additional over that bound |
|---:|---:|---:|---:|---:|
| 89 | 22 | 15,004 | 744 | 14,260 |
| 117 | 12 | 24 | 18 | 6 |
| 451 | 20 | 1,200 | 825 | 375 |
| 2169 | 24 | 4,608 | 3,948 | 660 |

When $1320\mid n$, all four hold and their union covers $3673/11520$ of the eligible exponent orbits. The pair $117,2169$ has gcd 9. All six units modulo 9 are powers of 2; conditionally on each unit modulo 9 the two favourable fractions remain $1/6$ and $1/60$. The other prime factors are disjoint, so the Chinese remainder theorem gives the union by subtracting $(7/8)(5/6)(19/20)(59/60)$ from one. These counts concern the displayed congruences. Other exclusions may cover some of the same orbits.

## Reproducibility and attribution

Run `python verify-subgroup-certs.py` beside `subgroup-certificates.json`. The verifier uses ordinary integer operations to prove the polynomial divisibilities, irreducibility, exact multiplicative orders, pair identities, and both degree-22 checks. The mathematical argument above connects these finite identities to every asserted exponent and dimension.

W23's pinned `formal/SubAgreement.lean` proves the single-subgroup agreement bound $g(g+1)\le\Delta(2^m-1)$ and its transfer to extensions. W23's `negative-gold/SEMIPRIMITIVE-NEIGHBOURS.md` discusses the map $z\mapsto(1+z)^h$, including prior work of Aubry, Herbaut and Voloch. The explicit rows and the two-subgroup bound above use actual pair sums or two simultaneous congruences. [W23 pinned research tree](https://github.com/tharunekam/math-work/tree/42ffba824ab222d69075213e8075fc2541c52a96/research/math-fleet/workers/w23/runs/20261204-a401119)
