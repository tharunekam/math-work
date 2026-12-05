# Full binary differential fibres for cofinally many prime odd parts

Let L≥2, s=2^L, E=s/2, r an odd prime, b=1+sr and D=Er. For an absolute constant C, if r>max(C,E³), the geometric monodromy of the folded polynomial P_b over the algebraic closure of F₂ contains Alt(D) in its natural action. Consequently, for each such fixed b and all sufficiently large even n, the maximum size of a fibre of (X+1)^b+X^b over GF(2^n) is exactly b−1. In particular, for each fixed L, only finitely many primes r are outside this result.

## Inertia and primitive groups

Use the infinity calculation and primitivity proof in PRIME-ODD-PARTS.md and the lifting theorem in ALTERNATING-FULL-LIFTS.md (both at 762ac69d21a5f352477b0b9cb5db22d97b4d48a1). Here r>s+1, hence gcd(r,s−1)=1. The primitive geometric permutation group G of degree D has solvable transitive inertia I with odd part exactly r, an element of order r, and elementary 2-rank at least (L−1)e, e=ord_r(s). Writing K for a point stabilizer gives the factorization G=IK. This concerns geometric inertia over an algebraically closed constant field.

G is almost simple. Indeed D is neither a prime power nor a proper power, excluding affine type and nontrivial product actions. In the remaining non-almost-simple diagonal, regular and twisted-wreath types, a nonabelian simple factor has order dividing the degree, impossible by Burnside's two-prime theorem. Write T for the simple socle. It acts transitively; its least proper subgroup index m(T) is at most D.

For T neither alternating nor projective special linear, Guest, Morris, Praeger and Spiga, Theorem 1.1, bound the maximum element order of Aut(T) by m(T)^(3/4), apart from a fixed finite list. Therefore r≤(Er)^(3/4), hence r≤E³. Primes dividing automorphism group orders for finite exceptions can be included in the absolute constant C. Source: https://arxiv.org/abs/1301.5166 .

## The projective linear socle

Apply Li and Xia, Theorem 1.1, Table 1.1 and Proposition 4.1 with the solvable factor I. In the projective linear cases with nonsolvable other factor, outside finitely many groups, either I∩T is contained in the metacyclic projective Singer normalizer, or T=PSL₄(Q) in the other row. In the Singer case rk₂(I∩T)≤2. The outer diagonal, field and graph factors each have 2-rank at most one, giving rk₂(I)≤5. Therefore (L−1)e≤5 and r divides 2^(Le)−1≤1023.

In the other PSL₄(Q) row, the sharp divisibility for the solvable factor in Burness and Li, Proposition 2.2(i), gives Q³(Q³−1)/gcd(2,Q−1) dividing |I|. Odd Q supplies an odd prime cube, impossible as the odd part of |I| is prime. Even Q>2 supplies the two nontrivial odd factors Q−1 and Q²+Q+1, also impossible. Q=2 is finite.

When both factors are solvable, Li and Xia's classical Type III outside a fixed finite list is the projective line case, with parabolic and dihedral factors, up to interchange. If I lies in the dihedral orientation its intersection with T has 2-rank at most two. In the opposite orientation K∩T is contained in the dihedral normalizer of order 2(Q+1)/gcd(2,Q−1), and D=[T:K∩T]≥Q(Q−1)/2. By the same maximum-element-order theorem outside a fixed finite list, r≤meo(Aut(T))≤m(T)≤Q+1. Hence Q≤2E+2 and r≤2E+3, impossible for r>max(1023,E³).

Sources: https://arxiv.org/abs/1408.0350 ; https://research-information.bris.ac.uk/files/255668920/BL_factorisations_revised.pdf .

## The alternating socle

Suppose T=Alt(u) with u large, so G≤Sym(u) and r≤u. Li and Xia, Proposition 4.3(a,b), gives Alt(u−1)≤K≤Sym(u−1) or Alt(u−2)≤K≤Sym(u−2)×Sym(2) for nonsolvable K, apart from fixed finite groups. Both-solvable cases were covered above. Maximality of a stabilizer in the primitive group G identifies the point case as the natural action. In the two-subset case D≥u(u−1)/2. Since D=Er≤Eu this implies r≤u≤2E+1. The only remaining case is therefore Alt(D) in its natural action. Fixed finite cases throughout are absorbed by a single absolute C≥1023.

The stated fibre conclusion follows from the all-sheet lifting theorem in ALTERNATING-FULL-LIFTS.md. This is an ordinary argument for a family of fixed powers; the general simultaneous classification in A401119 remains open.
