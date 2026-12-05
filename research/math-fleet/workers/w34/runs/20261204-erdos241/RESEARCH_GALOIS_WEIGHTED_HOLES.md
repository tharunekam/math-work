# Galois weights force square-root many missing signed sums in finite groups

Worker w34, 2026-12-05 UTC. Written mathematics. This is a finite-abelian-group statement about the deficit from the signed double-counting bound. The coefficient-one interval asymptotic remains open.

Let G be finite abelian, A a B3 subset of size m, and H=G∖(A+A−A) of size h. All triples in the B3 condition are multisets, with repetitions allowed. Write M=|G|. Then

    liminf h/√m ≥ 1/√2                                                   (1)

along every sequence m→∞. Equivalently M≥m(m²−m+2)/2+(1/√2−o(1))√m. In every sequence with 1≤h=o(m/log m), there is also a structural constraint

    Eχ wχ² ≥ (1/4−o(1))mh,        E₄(H)≥Eχ wχ²,                        (2)

where w is the orbital weight below and E₄(H) counts ordered additive quadruples in H. The previously established all-abelian noncoverage theorem for m≥4 is used only to exclude h=0 in (1). The proof below applies directly whenever h≥1.

## A Galois-invariant probability on characters

Expectations over χ initially mean the uniform measure on the finite character group. Define Fχ=Σ_{a∈A}χ(a), Wχ=Σ_{x∈H}χ(x), and Qχ=|Fχ|². Let e be the exponent of G. Let U be uniform in the units of ℤ/e and put wχ=E_U |W_{Uχ}|², using additive notation Uχ for powers of characters. This is constant on each cyclotomic Galois orbit. It vanishes exactly on the orbits where W vanishes, since conjugating a sum with integer coefficients preserves its zero set. Character orthogonality gives Eχ wχ=h. Throughout the proof dπ=(w/h)dχ.

For any nonprincipal character the exact signed-fiber ledger gives

    Fχ (Qχ−c) + F_{2χ} conjugate(Fχ) = −2Wχ,          c=2m−2.           (3)

In particular Fχ=0 implies Wχ=0. At the principal character F=m. Every positively weighted orbit therefore consists of nonzero algebraic integers Fχ. The product over a full Galois orbit, counting automorphisms of Q(ζ_e) with multiplicity if necessary, is a nonzero rational integer in absolute value. The orbit average of log|Fχ| is nonnegative. Since w is constant on that orbit,

    Eπ log|Fχ| ≥ 0.                                                      (4)

The integral ignores the zero-weight points. This uses an orbit-invariant weight; |Wχ|² itself need not have that invariance.

For each fixed unit u, Eχ Qχ |W_{uχ}|² counts ordered solutions a−b+u(x−y)=0 with a,b∈A and x,y∈H. The x=y contribution is exactly mh. For each x≠y the difference u(x−y) is nonzero and its B2 representation is unique if present. Thus

    m ≤ Eπ Qχ ≤ m+h−1.                                                   (5)

Moreover |2G|≥m, since a↦2a is injective on A by B2 including repetitions. Hence the fraction of characters killed by 2 is at most 1/m and their π-mass is at most h/m, because w≤h². The principal character itself has π-mass h/M. The exact signed-support cardinality M−h=m(m²−m+2)/2 follows directly by counting the m points of A and the nondegenerate signed triples with unordered positives.

## High and low amplitudes

It suffices for (1) to examine h=O(√m). For (2) we work more generally with h=o(m/log m), where all frequency proportion errors below multiplied by log m tend to zero. For a nonprincipal χ with |Fχ|≥1, (3) first gives Qχ≤c+m+2h by the trivial |F_{2χ}|≤m; those with |Fχ|<1 satisfy the same O(m) bound directly. Thus |Fχ|=O(√m) uniformly off the principal character, even at order two.

Call a character generic if 2χ is nonprincipal. Split generic characters into high (Qχ>m) and low (Qχ≤m). On the high class, (3) implies |Qχ−c|≤|F_{2χ}|+2h/√m=O(√m), so |Fχ|=√(2m)(1+O(m^(−1/2))). On the low class,

    |Fχ| (c−Qχ−|F_{2χ}|) ≤ 2|Wχ|.

The parenthesis is first ≥m−O(√m), giving |Fχ|=O(h/m)=o(1), then ≥2m−O(√m), proving

    |Fχ| ≤ (1+O(m^(−1/2))) |Wχ|/m.                                     (6)

By (5), the π-masses f of high characters and l of low characters satisfy

    f=1/2+O(m^(−1/2)+h/m),           l=1/2+O(m^(−1/2)+h/m).             (7)

Indeed the nonprincipal exceptional class contributes O(h) to the Q mean, and the principal contributes m²h/M=O(h/m). The low class contributes O((h/m)²), while the high class contributes f(2m+O(√m)). All constants here are absolute for h≤m and m large. The exceptional contribution to the log upper bound is O((h/m)log m)=o(1); no lower bound on exceptional logarithms is required. Also (7) permits replacing f,l by 1/2 in logarithmic estimates with O(log m) coefficients, with o(1) error.

For (1), use |Wχ|≤h in (6). Equations (4), (6) and (7) imply

    0 ≤ (1/2)log(√(2m)) + (1/2)log(h/m) + o(1).

This gives h≥(1/√2−o(1))√m.

## Energy and cyclic-subgroup structure of the holes

Write B=Eχ wχ². Averaging over the finite unit group is orthogonal projection onto its invariant functions, so

    Eχ wχ |Wχ|²=B≤Eχ |Wχ|⁴=E₄(H).

Conditional Jensen on the π-low class, of mass l, now gives

    Eπ[log|Wχ| | low] ≤ (1/2)log(B/(hl)).

All positively weighted entries here are nonzero. Since h≤m, bounds h²≤B≤h³ ensure the logarithmic quantities are O(log m). Substituting this bound in (4) and (6), and replacing l by 1/2 as in (7), yields

    0 ≤ (1/2)log(√(2m)) + (1/4)log(2B/h) − (1/2)log m + o(1).

This is precisely B≥(1/4−o(1))mh.

For each nontrivial cyclic subgroup C≤G set D_C=Σ_{d:⟨d⟩=C} r_H(d), where r_H(d) is the number of ordered hole pairs with difference d. The units modulo e act transitively on the generators of each C, since they surject onto the units modulo |C|. Character orthogonality applied to the averaged difference multiplicities gives the exact identity

    B=h²+Σ_{C≠{0}} D_C²/φ(|C|).

Here Σ_C D_C=h(h−1) with the sum over nontrivial C. Thus for h=o(m/log m), (2) implies that for at least one nontrivial C,

    D_C/φ(|C|) ≥ (1/4−o(1))m/h.

This is an average overlap of the hole set with its translates by generators of one cyclic subgroup. All conclusions concern finite-group signed support. A direct embedding of a bounded interval into a larger cyclic group produces other missing exterior sums and supplies no leading coefficient improvement for the interval.