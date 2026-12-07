# Rational third columns and the three collision classes

For a six-root strip, order the lower column as i<k<m and put D=k³−i³, E=m³−i³. A third column in reduced common denominator q has positive numerators x<y<z, with y³−x³=Dq³ and z³−x³=Eq³. Put h=y−x, k'=z−x, g=gcd(h,k'), a=h/g, b=k'/g, c=b−a, and T=x+y+z. Write Δ_ij for the corresponding positive difference of numerators.

**Proposition.** If a completion has b∤E, a∤D and c∤(E−D), there must be at least three distinct primes p≡1 mod 3 dividing q. At one such prime only the first and second numerator coincide modulo p, at another only the first and third coincide, and at another only the second and third coincide. This holds for every integral strip with two known positive columns, independent of the atlas or heights.

**Proof.** For p^e exactly dividing q, all three numerators are p-adic units, since one divisible numerator forces all three divisible. Their cubes coincide modulo p^(3e). At p≠3, when two roots coincide modulo p, their quadratic factor in the difference of cubes is 3 times a nonzero square modulo p. Their difference is therefore divisible by p^(3e). When all three roots are distinct modulo p, their pairwise differences are units, so the monic cubic X³−x³ has the same coefficients modulo p^(3e) as (X−x)(X−y)(X−z). Indeed their difference is of degree at most two and its three evaluations vanish; the Vandermonde determinant is a unit. In particular p^(3e) divides T. At p=3 all roots coincide modulo 3. For any pair u,v the factor v²+uv+u²=3u²+3u(v−u)+(v−u)² has valuation one, so v₃(v−u)≥3e−1. Any two differences together contribute valuation at least 6e−2≥3e.

If the first and third roots never constitute the sole coincident pair at a denominator prime, the preceding cases show q³ divides h(k'−h)T. The polynomial identity

h k'(k'−h)T=q³(Eh−Dk')

then gives k' divides Eh and consequently b divides E. Omitting the first and second pair instead gives a divides D, and omitting the second and third gives c divides E−D. A prime witnessing exactly one coincident pair must split, since the cube map on the residue field is injective for p=2 or p≡2 mod 3. These witnesses are distinct.

**Exact search.** For each coprime slope 0<a<b, put u=x/g. The necessary and sufficient ratio equation is

3(Ea−Db)u²+3(Ea²−Db²)u+(Ea³−Db³)=0 .

Positive u requires D/E<a/b<(D/E)^(1/3) by comparing (z³−x³)/(y³−x³) with b/a and (b/a)³. These strict bounds give coefficients of opposite signs and a unique positive root. The code tests the integer discriminant. For u=s/t in lowest terms it forms the primitive triple (s,s+at,s+bt) and tests whether its first cube gap divided by D is a rational cube. Exactly then scaling gives the unique positive column at that slope. It rechecks both cube gaps and counts distinct roots against the original six.

To cover the union b|E, a|D, c|E−D, scan divisors of E with a<b, divisors of D with b<aE/D, then divisors of E−D with b≤3cE/(E−D). The last bound follows from c/b>1−(D/E)^(1/3)≥(1−D/E)/3. Conditions already covered are skipped. There is no denominator or numerator cutoff. For the modular prefilter, at any good prime p (p∤DE(E−D)), normalize the projective slope (a:b) to (u:1) or (1:0). When the normalized reference root is finite, the two cube differences have ratio E/D and the first is D times a cube modulo p. A primitive normalization can be made in the p-adic integers because its first difference and D are integral with D a unit. When the reference root is infinite, the leading coefficient Ea−Db is zero modulo p. The program retains all these cases.

The two old columns must be recovered for each strip whenever their slopes fall within the searched class. Neither an excluded family nor zero computational hits decides the full registered problem.
