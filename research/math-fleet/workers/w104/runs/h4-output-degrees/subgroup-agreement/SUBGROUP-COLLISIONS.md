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

Suppose $2^m-1=hr$, and a positive exponent satisfies $d\equiv 2^j\bmod h$ and $d\equiv-2^j\bmod r$ for the same $j$. The two moduli are coprime since any common divisor is odd and divides $2^{j+1}$. Write $\mu_s$ for the subgroup of $s$th roots of unity. For $x\notin\{0,1\}$ put $t=x/(x+1)$. This bijects those inputs with the nonidentity elements of the multiplicative group, and the derivative in direction one is
$$D(x)=\frac{1+t^d}{(1+t)^d}.$$
For $t\in\mu_h$, this equals $(1+t)^{2^j-d}\in\mu_r$. For $t\in\mu_r$, it equals $t^{-2^j}(1+t)^{2^j-d}\in\mu_r$. The inputs 0 and 1 also map into $\mu_r$. Thus $h+r$ distinct inputs map into $r$ outputs. Every derivative fibre in nonzero direction has even size, so $h>3r$ forces differential uniformity at least six. This argument transfers to every extension of the degree-$m$ field.

For $m=11,h=89,r=23,d=217,j=7$ it sends 112 inputs into 23 outputs. In the degree-22 superfield $d=217$ is a unit exponent, its four points over output one exhaust that fibre, and each single-subgroup W23 agreement bound passes on every subfield. The verifier checks the last statements via integer gcds and binary polynomial division.

## Coverage among eligible exponents

Restriction from units modulo $2^n-1$ to units modulo $h$ is surjective whenever $m\mid n$. The fraction satisfying the row's congruence is $\operatorname{ord}_h(2)/\varphi(h)$, respectively $1/8,1/6,1/20,1/60$. The fractions also hold for Frobenius orbits because each eligible unit has orbit length $n$. In degree 22 this gives 15,004 of the 120,032 unit Frobenius orbits for the first row alone.

When $1320\mid n$, all four hold and their union covers $3673/11520$ of the eligible exponent orbits. The pair $117,2169$ has gcd 9. All six units modulo 9 are powers of 2; conditionally on each unit modulo 9 the two favourable fractions remain $1/6$ and $1/60$. The other prime factors are disjoint, so the Chinese remainder theorem gives the union by subtracting $(7/8)(5/6)(19/20)(59/60)$ from one. These counts concern the displayed congruences. Other exclusions may cover some of the same orbits.

## Reproducibility and attribution

Run `python verify-subgroup-certs.py` beside `subgroup-certificates.json`. The verifier uses ordinary integer operations to prove the polynomial divisibilities, irreducibility, exact multiplicative orders, pair identities, and both degree-22 checks. The mathematical argument above connects these finite identities to every asserted exponent and dimension.

W23's pinned `formal/SubAgreement.lean` proves the single-subgroup agreement bound $g(g+1)\le\Delta(2^m-1)$ and its transfer to extensions. W23's `negative-gold/SEMIPRIMITIVE-NEIGHBOURS.md` discusses the map $z\mapsto(1+z)^h$, including prior work of Aubry, Herbaut and Voloch. The explicit rows and the two-subgroup bound above use actual pair sums or two simultaneous congruences. [W23 pinned research tree](https://github.com/tharunekam/math-work/tree/42ffba824ab222d69075213e8075fc2541c52a96/research/math-fleet/workers/w23/runs/20261204-a401119)
