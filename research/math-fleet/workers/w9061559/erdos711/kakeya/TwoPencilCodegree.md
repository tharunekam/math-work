# Two-pencil codegree bound from a two-relation rank barrier

Written proof, not Lean or catalog acceptance. All starts are independent. This sharpens the transverse-four-clique bound by fixing one extra pencil center, and avoids invoking Menelaus or an entire four-clique. The unrestricted exponent is not improved.

## 1. Pointwise arithmetic theorem

Let k>=2, L=k-1, and let rows of k integer sites have distinct positive directions at most n. Fix two different rows A,B with steps p,q, respectively, meeting at u. Fix an integer site v not on either base row. Write w=u-v. A transverse transversal is a third row through v meeting A and B at chosen distinct sites x,y, neither equal to u. Count actual choices of (third direction,x,y), with the third row already specified by the family. It is enough even to count all possible third directions that could support these three points in k consecutive terms, without prescribing the third-row phase.

Assume max(p,q)/gcd(p,q)>2L^3. Then the number of such choices is at most

    2 D(L^4) D(L n),

where D(N)=max_{1<=a<=N} tau(a) and tau counts positive divisors. If all directions belong to distinct primes in (X/2,X] and X>4L, the second divisor factor can be replaced by 1, since a nonzero difference of the two intersection sites in a third row has magnitude <=LX and cannot be divisible by two such primes. In this prime case the cap is 2 D(L^4)=k^{o(1)} when k grows polynomially. The primitive-direction condition holds for X/2>2L^3.

Proof. Write x=u+a p, y=u+b q, x=v+c r, y=v+e r, where r is the third direction and all of a,b,c,e are nonzero signed index differences of magnitude <=L. Also c!=e and |e-c|<=L because x,y are distinct in the same row. Eliminating r gives the homogeneous linear relation

    (e-c) w + e a p - c b q = 0.                    (1)

Each choice determines a nonzero integer relation vector R=(e-c,e a,-c b) annihilating (w,p,q). If two such vectors are linearly independent, their cross product is a nonzero integer vector proportional to (w,p,q). With G=gcd(|w|,p,q), it is a nonzero integer multiple of the primitive vector (w,p,q)/G. The second and third cross-product coordinates each have absolute value at most 2L^3: each is a difference of products of a coefficient of size <=L and one of size <=L^2. Thus max(p,q)/G<=2L^3, contradicting the hypothesis since G<=gcd(p,q). All relation vectors are therefore proportional. This argument uses signed integer coefficients, not a real approximation.

If there is no transversal the claim is immediate. Otherwise fix one seed transversal with coefficients a0,b0,c0,e0. Put t=e0-c0, A0=e0 a0, B0=-c0 b0. These are nonzero integers. Every relation vector is proportional to (t,A0,B0); its first coordinate is nonzero, so

    A0/a + B0/b = t.

Equivalently,

    (t a-A0)(t b-B0)=A0 B0.                      (2)

The nonzero right side has magnitude <=L^4. Each signed divisor determines at most one integer pair (a,b), since t!=0. There are at most 2 tau(|A0 B0|) pairs, including the seed. For each pair, r divides |x-y|, which is nonzero and <=Ln for any actual transversal. At most D(Ln) directions occur. This proves the claim, including the prime improvement.

For cyclic rows modulo M>4Ln the identical assertion holds, with u,v distinct residues and v outside both base rows. Each row has distinct sites. Fix w as the integer c0 r0-a0 p from one seed transversal. It represents u-v and has |w|<=2Ln. All other congruences w+a p-c r=0 and w+b q-e r=0 mod M are integer equalities, since their absolute left sides are <=4Ln<M. The same rank argument and divisor decoding now work, and each decoded pair of indices gives unique cyclic sites. No primality of M is needed.

## 2. Cross-intersection graph of two pencils

Suppose the family is linear (any pair of rows meets at most once) and the primitive-direction hypothesis holds for every pair of rows. This includes the prime-band case above, both on the integers and cyclically under the modulus condition. In the cyclic prime case, two common sites would give a signed gap equality mod M with absolute difference <=2Ln<M, hence an integer equality between two distinct primes times nonzero gaps of magnitude <=L; impossible for primes>L.

For distinct occupied sites u,v define U to be rows through u but not v, and V rows through v but not u. Construct a simple bipartite graph: a row in U is adjacent to a row in V iff they intersect. Any such intersection differs from u,v. Each pair of U rows has at most t0 common neighbors in V, with t0=2D(L^4) in the prime-band case (or 2D(L^4)D(Ln) in general). Indeed, use the two U rows as A,B above. A common neighbor meets them at different sites, since the U rows meet only at u. The same bound applies to pairs of V rows. This is independent of the pencil sizes and independent of all phases. Each K2,2 has six distinct pair-intersection sites, so is a transverse K4, but the argument needs no global lower bound on such cliques.

Write a=|U|, b=|V| and E for the number of edges. Counting length-two paths gives

    sum_{z in V} choose(deg(z),2) <= t0 choose(a,2),
    sum_{z in U} choose(deg(z),2) <= t0 choose(b,2).

If a,b>0, Cauchy-Schwarz gives the exact inequalities

    E^2 <= b E + t0 b a(a-1),
    E^2 <= a E + t0 a b(b-1).

In particular E<=min(b+sqrt(t0 b a(a-1)), a+sqrt(t0 a b(b-1))). If a or b is zero then E=0. Equal-size pencils of h rows have cross-density at most h^{-1}+sqrt(t0/h). Thus at prime-band k=X^(1/3-eta) with fixed 0<eta<1/3, two pencils of h>=X^epsilon cannot have positive limiting cross-density; the upper bound is X^{-epsilon/2+o(1)}. This is a genuine polynomial local sparsity result, not an unrestricted matching improvement.

## 3. Two global counting consequences

For a linear family with m rows, s occupied sites, and site degree h(u), put C=sum_u choose(h(u),2), H=max_u h(u). Let T and Q count unoriented transverse three- and four-row cycles (distinct rows and distinct sites).

For k>=3,

    3(k-2) T <= t0 s C.                             (3)

Indeed choose a vertex u of a transverse triangle (three choices), its two incident rows, and a site v on the remaining row other than its two triangle sites (k-2 choices). Linearity ensures v is outside both base rows. For each fixed (u,base pair,v), the pointwise theorem bounds choices of the remaining row by t0. This gives (3) by counting.

For each unordered distinct site pair {u,v}, denote the cross-intersection graph edge count by E_uv. One has the exact identity

    sum_{u<v} E_uv=(k-1)^2 C.                       (4)

Each intersecting unordered row pair, with common site x, yields exactly (k-1)^2 unordered pairs of sites by choosing one non-x site in each row; these are distinct, and neither is on the other row by linearity. This is a bijective count of an edge together with its pencil centers.

Furthermore twice Q is the sum over {u,v} of unordered disjoint edge pairs in its cross-intersection graph. A disjoint edge pair gives a transverse four-row cycle, because the two intermediate intersection sites are distinct and outside u,v. Conversely every cycle has exactly two pairs of opposite sites. A cycle row cannot contain both opposite sites: it would share two sites with the next row. Thus

    4 Q <= sum_{u<v} E_uv^2
        <= (H+sqrt(t0 H^3))(k-1)^2 C.              (5)

The last inequality uses Section 2 and (4). These bounds are strongest for controlled site multiplicities. Since C<=m k(H-1)/2, they give explicit triangle and quadrangle caps in that regime. They do not exclude all Hall-deficient families at k<X^(1/3), and do not furnish a strict unrestricted exponent saving. The global short-cycle lower bounds do not force a positive-density pair of pencils. This missing bridge is a real remaining obstacle.

The accompanying exact checker enumerates signed-gap transversals by gcd and divisors, positive rank-one configurations, rank-two examples outside the threshold, cyclic wrap tests, and pencil/cycle counting identities. The finite checks are not a Lean verdict. Historical novelty not established.
