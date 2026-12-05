# Every finite Fibonacci-shift cover needs two distinct exceptional prime characteristics

Let \(T_p\) denote the Fibonacci-pair period in odd characteristic \(p\) and put \(d_p=T_p/\gcd(T_p,6)\). Call \(p\) exceptional here precisely when \(d_p\) is divisible by \(4q\) for some odd prime \(q\), or by \(qr\) for two distinct odd primes. Every finite family of odd primes whose individually prescribed forbidden residues cover all admissible pairs for one input parity contains **at least two distinct exceptional characteristics**.

More explicitly, a family can contain all the normalized dyadic periods and all normalized orders of the forms \(q^j,2q^j\) for arbitrarily many odd primes and exponents, and one further characteristic of any order. For every choice of residues, a positive proportion of a complete period rectangle of even indices \(s,t\) avoids that family, has shift parity opposite the input, and has at least one odd Fibonacci term. The proportion may depend on the finite family. Lifting a good pair by a common period gives arbitrarily large indices \(s,t>1\).

Consequently every reduced or nonreduced arithmetic progression \(a\bmod M\) whose odd prime divisors include at most one exceptional characteristic contains infinitely many actual inputs \(n\) with a representation \(n=P+F_s+F_t^2\) of the required type. Choose a compatible input parity, set each forbidden residue to \(a\bmod p\), and take one escaping shift. The required residue for \(P\) is coprime to \(M\), and can also be chosen odd by working modulo \(\operatorname{lcm}(2,M)\). Dirichlet's theorem supplies infinitely many such primes. The theorem for every individual \(n>4\) remains open.

## Independent coordinates and the four-intersection test

Write \(s=2i,t=2k\), and work on fixed \(i\equiv h,\ k\equiv g\bmod 6\). There are 16 eligible ordered phases for either input parity. Once these residues are fixed, each normalized dyadic constraint depends only on the remaining binary coordinates. Each constraint of order \(q^j\) or \(2q^j\) depends only on the corresponding pair of odd-prime coordinates. This follows by varying \(i,k\) in steps of six, since the ordinary Binet variable has order \(T_p/\gcd(T_p,12)\). For \(q=3\) the lowest ternary digit was already fixed. Characteristic 5 is in the five-primary family and was included directly in its finite calculation.

The simultaneous survivors on each fixed phase therefore contain a Cartesian product of one surviving set for each coordinate by the Chinese remainder theorem. The odd-coordinate bounds apply to each individual phase. The binary bound applies on average across the 16 phases. At least one such phase reaches that average. For a normalized exceptional order \(d\), the two torus coordinates at an odd prime power \(Q=q^{v_q(d)}\) vary over a product of size \(Q^2\). A binary coordinate \(2^a\Vert d,\ a\ge2\), has ordinary order \(h_2=2^{a-1}\) and squared-coordinate order \(h_2/2\), giving \(h_2^2/2\) points. These uniform projections have equal-size fibers. A surviving fraction \(s\) in the original coordinate group thus gives at least \(\lceil s\cdot\#\text{image}\rceil\) distinct projected points.

For the sole hypothetical exception use torus coordinates \(x=\alpha^{2i}\), \(y=\alpha^{4k}\) over the algebraic closure of its residue field, with \(\alpha\) a root of \(X^2-X-1\). It has characteristic at least 7. Each forbidden shift residue defines
\[
 C:\quad a x+b/x+e y+f/y=c,\qquad ab/(ef)=-5.
\]
The four coefficients are nonzero, and \(ab\ne ef\) since the characteristic does not divide 6. The quadratic discriminant in \(y\), upon removing a square factor, is the product of the two coprime quadratics \(a x^2-(c\pm2\sqrt{ef})x+b\). They are coprime because their only possible common root is zero, while their constant terms are nonzero. If the product were a square, both quadratics would have repeated roots, forcing \(c=0\) and \(ab=ef\). The curve is geometrically irreducible, including its singular members.

A multiplicative translate of \(C\) has the same bidegree \((2,2)\) in \(\mathbb P^1\times\mathbb P^1\). Two different translates therefore meet at most eight times counting multiplicity. All four boundary corners lie on both closures. Their intersection in the algebraic torus has **at most four distinct points**. A translation \((u,v)\) preserving the curve must send its Laurent polynomial to a scalar multiple: the equal Newton polygons eliminate any nonconstant monomial multiplier. Equating the four coefficients gives \(u=u^{-1}=v=v^{-1}\). The stabilizer lies in \(\{(1,1),(-1,-1)\}\), and the negative pair can occur only for \(c=0\).

Partition the independently chosen coordinate primes into two blocks with sets of surviving products \(U,V\) in the torus. Products within a block are distinct because the primary orders are coprime. If the sole exceptional curve covers all these survivors, every \(u\in U\) gives \(V\subset u^{-1}C\). Thus \(|V|\ge5\) is incompatible with \(|U|\ge2\) if \(U\) has odd order ratios, or with \(|U|\ge3\) in general. This is the geometric elimination test used in the exact enumeration.

## Survival estimates and their verification

The separate proof EXCEPTIONAL-PERIODS-REFINED.md reduced a lone exception to 69 normalized divisors of 20,160. For the present refinement the all-layer dyadic surviving averages are at least
\[
 s_{2,0}=148570814888488195/2^{60}>0.1288646,\quad
 s_{2,1}=148801162574507267/2^{60}>0.1290644.
\]
On every individual phase the respective odd-tower bounds for \(q=3,5,7\) are at least
\[
 532332725384143046968/2^{72}>0.1127258,\quad
 507120646532743262423/2^{72}>0.1073869,\quad
 386847358751677076878/2^{72}>0.0819181.
\]
The actual finite prefixes give improvements over those minima on many individual phases. The transcript records those exact original counts.

Four ternary primes at true periods 1458 and 2916 had previously been charged by the uniform geometric bound. On all 36 phase grids their largest individual forbidden class has just two of the \(243^2\) pairs. The new fraction replaces precisely those four upper charges. The binary calculation starts at the earlier strengthened 21-prime base. On seven previously incompletely factored primitive layers, every additional numerical factor must divide the exact input residual. Its asserted primality is checked recursively. The largest new 62-digit prime uses, at its penultimate node, an explicit \(n+1\) test in the quadratic ring with defining polynomial \(z^2-4z+1\). For every prime divisor \(\ell\) of the tested integer \(n\), the discriminant is a unit and the norm-one elements over \(\mathbb F_\ell\) have orders dividing \(\ell-1\) in the split case or \(\ell+1\) in the inert case. The checked ring identity at \(n+1\) and the nonzero norm at each required quotient force a common certified factor \(F\mid\ell\pm1\). Since \((F-1)^2>n\), no divisor \(\ell\le\sqrt n\) can exist. Every other nontrivial primality node uses the ordinary Pocklington criterion. The verifier also checks the order witness by direct binary powering in the quadratic ring.

The per-prime binary histograms bound large primes by integer residue hashes with \(2^{17}\) bins. Each Fibonacci value and squared Fibonacci value is first computed exactly modulo the characteristic \(p\) and represented in \([0,p-1]\). For a target residue \(r\), their ordinary integer sum is either \(r\) or \(r+p\). Adding the populations of these two low-bit bins is therefore a rigorous upper bound on the exact number of hits. The histogram includes all compatible phases with their multiplicities.

For binary layers \(j=13,14,15\), the two order families \(D=2^j,3\cdot2^j\) are rescanned up to \(2^{36}\). All potential small primes are in one of the progressions \(1,D/2-1\bmod D\); the split sign determines the residue modulo five. A sieve removes multiples of ordinary primes through 2000, below every candidate. Each remaining candidate is tested by exact divisibility of the appropriate Lucas integer. The resulting candidate sets are empty except for \(65,241,089\) at \(D=16,384\) and \(12,042,241\) at \(D=49,152\). Any composite candidate can safely be overcounted. Every removed candidate is itself at most the screening threshold, hence none of its factors can be a prime above that threshold. The remaining primitive integer \(R\) contains at most \(\lfloor\log_{2^{36}+1}R\rfloor\) distinct primes above it. All unchanged layers retain their original upper bounds.

## Finite projected boxes

Applying the four-intersection test to the 69 candidates leaves the 11 orders
\[
 12,15,20,24,28,30,36,40,56,60,72 .
\]
The exact replay also checks 48, 80 and 120 independently. It verifies complete prime factorizations of \(G_{6d}=\gcd(F_{6d},F_{6d+1}-1)\) for all 14 integers and calculates each prime's least state period from the recurrence. In total there are 26 genuine candidate characteristics in this larger redundant audit.

For each characteristic and each admissible phase, put \(O=T/\gcd(T,12)\), and index all its original pairs by
\[
 (s,t)=(2h+12i,\,2g+12k),\qquad 0\le i,k<O .
\]
For every attained forbidden residue the program records the fiber as a binary-indexed list of odd-coordinate masks. The binary coordinate here uses both original indices, with the actual twofold collapse of the squared torus coordinate counted at its original multiplicity. For each odd coordinate the required number of raw states is the ceiling of its phase-specific tower survival times the size of its image. In up to two odd coordinates, the required raw states must contain a rectangle of the two specified side sizes. The verifier enumerates choices of rows and intersects their column masks, deciding this condition exactly. It then finds the largest number of binary states that can all accommodate the **same** odd rectangle. Branching only explores intersections that can still contain the required rectangle, with identical binary masks counted at their full multiplicities.

If the exceptional residue covered all independent tower survivors, all of the surviving dyadic states would have to lie in that maximum binary set on each phase. Sum the maxima over the 16 phases for one parity **for the same forbidden residue** and compare them with the uniform dyadic average. Every case fails. In the three closest cases, characteristics 41, 107 and 281, the largest allowed proportion in either parity is \(8/64=1/8\), below both certified dyadic fractions. The remaining cases have a strictly smaller upper proportion, many identically zero.

## Replay

The standalone Node verifier uses the five earlier immutable inputs in this order.

1. `dyadic-12288-primitive-parts.json` at W47 commit `8ceda83b5e93ec208338beaac9da4fb12f896bd8`, under `third-largest/joint-census/residue-covers/`.
2. `normalized-dyadic.json`, blob `b7d36a6f8ebb62cb2b192974bf9611d070996ce3`.
3. `exceptional-periods-refined.json`, blob `6c5352a4d7b1346318c7849f3f76a3979161eff6`.
4. `coupled-ternary-towers.json`, blob `6382d103323061477b479ba2b8be90c314602245`.
5. `doubled-prime-power-towers.json`, blob `9ee1be3627e68a60365c7a1517138b02acf87040`.

The shell command is the first line of `at-least-two-exceptional.mjs`. Run it with a standard Node installation. The calculation uses integer arithmetic throughout its counts, upward charge rounding and primality witnesses. The elementary factor hints were drawn from the World Integer Factorization Center mirrors of Blair Kelly's Fibonacci and Lucas tables; their validity for this calculation is independently checked against the exact primitive residuals.

- https://www.asahi-net.or.jp/~kc2h-msm/mathland/matha1/f1000.txt
- https://www.asahi-net.or.jp/~kc2h-msm/mathland/matha1/l1000.txt
- https://www.asahi-net.or.jp/~kc2h-msm/mathland/matha1/lucas.txt
