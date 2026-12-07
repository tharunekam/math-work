# Reciprocal factorizations forced by six positive marks

A primitive model with six positive integer inputs for (1+ax)(1+bx)(1+cx)=y² forces six distinct proper unordered factor pairs k<l for one positive integer K, paired with six distinct factor pairs n<w for one positive integer V. They satisfy

    kl=K,     nw=V,     1/n−1/w=1/k+1/l.

We prove that no such model admits a common integral presentation with K≤5000000 or gcd(K,V)≤100000. Independently of all magnitudes, G=gcd(K,V) must be divisible by three distinct primes or by the squares of two distinct primes, and its divisor count is at least 14.

## Correspondence

Given original integral points (x,y) with y>0, include the source origin (0,1). In every following expression choose a common positive L to clear all denominators. Set

    k=L(1+ax)/y,                         l=aLy/[(c−b)(1+ax)],
    w=aL(1+ax)(1+bx)/[(b−a)y],           n=aLy/[c(1+ax)(1+bx)].

Direct substitution gives K=aL²/(c−b), V=a²L²/[c(b−a)] and the reciprocal equation. For the mixed Huff equation in [AllPositiveHuff.md](AllPositiveHuff.md) the parameters become 1/V and −1/K, the point is (k,−w), and w/V−1/w=k/K+1/k. Its right-branch coordinate on the root line (0,K,K+V) is Z=K+lw. The other end of its orbit is Z′=K+kw. At any origin O among the named right-branch coordinates, the smallest positive integer slope of the primitive chart is S=lcm(O,O−K,O−K−V). Its coefficients are S/(O−e) for e=0,K,K+V. Test each Z for a positive integer (Z−O)/S and verify the product directly.

The identity (Z−K−V)(Z′−K−V)=(K+V)V follows from the reciprocal equation. On the original right-branch chart this is (1+cx)(1+cz)=(c−a)(c−b)/(ab)<c². Consequently no two positive integral inputs share one reciprocal orbit and none is self-paired. Distinct positive inputs also give distinct k because (k/L)²=(1+ax)/[(1+bx)(1+cx)] strictly decreases. Each orbit fixes w−n and V, so the n,w pairs are distinct. The source origin also supplies an integer quadruple and can share an orbit with the regular input (c−a−b)/(ab).

For fixed K and each k≤l=K/k put t=k+l. Necessarily 0<n<K/t and w=Kn/(K−tn). Equivalently (K−tn)(K+tw)=K². Both formulations give all possible V with no upper bound on V.

## Uniform obstruction in terms of the gcd

The product of the numerator and denominator of each reduced ratio l/k and w/n divides G. In fact if v_p(k) differs from v_p(l), v_p(1/k+1/l) is the negative of the larger valuation. The reciprocal equation forces that larger valuation to be at most max(v_p(w),v_p(n)). Thus the difference of the k,l valuations is bounded both by v_p(K) and v_p(V). The same reasoning applies to the difference of w,n valuations.

Fix a prime p, remove its entire power from G to obtain H, and write τ(H) for the number of its positive divisors. For a fixed square class of K the p-free part ξ of a directed ratio of l and k has at most τ(H) possibilities, a set closed under inversion. At a prime of exponent e in H, the absolute exponent difference has prescribed parity, from K. Exponent zero has one sign and each positive exponent has two, giving at most e+1 choices. The same bound holds for the directed ratios η at V.

When both p-exponent differences a,c are nonzero, orient the ratios toward the larger p-valuation on each side, so they can be written p^aξ and p^cη with a,c>0. Their highest valuations agree by the reciprocal equality, giving c=a+C, C=v_p(K)−v_p(V). Set T=p^(C/2), u=p^a and u₀=max(1,T⁻²). For fixed ξ and either η or η⁻¹, use the necessary equality

    sqrt(V/K)=|f_η(u)|,     f_η(u)=[T sqrt(η) u−1/(T sqrt(η))]/[sqrt(ξ)u+1/sqrt(ξ)].

Here u>u₀. For η≥1 both f_η,f_{1/η} strictly increase. At u₀ the former is nonnegative and at least −f_{1/η}, since the sum of the numerators is (sqrt(η)+1/sqrt(η))(Tu₀−1/T)≥0. On the open interval u>u₀, the range of f_η is disjoint from the absolute values of negative f_{1/η}. The positive portion of the latter adds at most one solution. Each reciprocal pair η,η⁻¹ therefore yields at most two choices of a for this ξ, and η=1 yields at most one. The number with a,c both positive is at most τ(H)².

A solution with a=0,c>0 requires v_p(V)<v_p(K). The two k,l valuations equal v_p(K)/2, and the largest of the unequal n,w valuations is at most that value. The reverse boundary a>0,c=0 forces v_p(K)<v_p(V). Hence all boundary solutions, including a=c=0, lie on a side with its exponent difference zero. Its proper unequal positive ratios have at most floor(τ(H)/2) possibilities after quotienting by inversion. Given either unordered pair its partner is uniquely determined on the fixed K,V.

The total proper orbit count is at most τ(H)²+floor(τ(H)/2). This gives at most one for a prime-power G and at most five whenever G=p^N q for arbitrary distinct primes. G=1 gives no unequal ratios. If V=p^N, write n=p^i, w=p^(N−i), r=N−2i>0. For α=p^(N−i), β=p^r−1 the factor equation is (βk−α)(βl−α)=α². A positive divisor p^j on the smaller side forces β | p^(N−i−j)+1. Reducing the exponent modulo r gives p^r−1≤p^(r−1)+1. The only possible (p,r) are (2,1),(2,2),(3,1); parity determines r at fixed N. No V which is a power of a prime at least five occurs.

The parity argument also bounds the orbit count by floor(τ(G)/2). If τ(G)=12 and six were attained, the p-parities of both K and V must maximize the number of signed choices at every prime dividing G. The maximizing parity is uniquely v_p(G) mod 2, since the other choice loses one placement. Thus K and V have the same squarefree kernel sf(G), and the six possible unordered reduced ratios coincide on both sides. In terms of their positive half-logarithms z,z′ one has sinh(z′)=sqrt(V/K)cosh(z). This gives a strictly increasing matching of a finite ordered set onto itself, hence the identity. More than one distinct z cannot satisfy tanh(z)=sqrt(V/K). Since τ(G)=13 also forces a prime power, six needs τ(G)≥14.

## Complete gcd search

Write k:l=v:u and w:n=r:s with u>v and r>s, in lowest terms. Put κ=sf(uv), ν=sf(rs), t=sqrt(uv/κ), e=sqrt(rs/ν). We have uv|G, rs|G and the fixed ratio

    V/K=(κ/ν)[t(r−s)/(e(u+v))]².

Also Z/K=1+u(r−s)/[s(u+v)]. For each G enumerate all coprime numerator-denominator placements on its divisors. For a match of several rows with t(r−s)/(e(u+v))=A/B, reduce κA/(νB)=a/b. Then K=κ(bT)² and V=ν(aT)², with T clearing t/gcd(t,b) and e/gcd(e,a) across every row. This produces integer quadruples on a common right-root line. Any other common realization is a square rescaling, preserving the primitive chart and its inputs.

For 1≤G≤100000, 38033 gcds had a kernel group with six possible unsigned proper ratios. Among 149375569 comparisons only G=95040 even admitted six matched pairs, with κ=15, ν=330 and A/B=2. Its minimal realization K=1045440, V=190080 gives twelve named coordinates. All twelve possible named origins yield exactly one positive chart/mark, (3,13,33) at x=3 with y=200. Its κ=15 makes a self-paired origin impossible. Every genuine six would have supplied its integral source origin by the same construction. The gcd bound is unrestricted in K and V.

## Direct all-V search

For every 1≤K≤5000000 the divisor and index calculation tested 38949587 possible factor pairs and 2333423937 divisors or indices, producing 1327592 systems with at least one integer quadruple. Seven systems attained six proper reciprocal pairs. All named origins on every system with multiple pairs were tested. The greatest number of positive integral inputs on any resulting primitive chart was two. A separate literal K²-divisor calculation on the first million K used 726918563 tests and reproduced the distributions and positive outputs.

An additional 1189 values of K in [5000000,10¹⁰] had at least 300 divisors and the nonincreasing positive exponent pattern on an initial segment of the primes 2 through 31. The all-V computation found 785901 systems. Of these, 109 had six or more proper orbits. The maximum was nine at K=9409720320,V=7645397760. In those 109 presentations the two named charts with two positive inputs were (1,5,7) and (1,7,22).

The original five solutions on (1,5,26) give a positive control beyond these finite ranges. Including zero, the displayed map takes L=91439960996127563820, K=398155546046349055879362752474674904400 and V=80396792951666636283332863480463201850. All five original inputs 1,4,24,97,17480760 and their ordinates recover exactly, including y=833320674911 at the last point. The genuine four-known-input control on (1,7,22) gives K=2336584536000,V=265520970000.

The numerical conclusion concerns the named reciprocal points at common integral scales. The real curve, its other rational points, and other common scales remain relevant to the search.

## A squared second prime

Suppose G=p^N q² with different primes. Six proper orbits would require v_q(K)=v_q(V)=2 but v_p(K)≠v_p(V). To prove it, order the two products for this valuation calculation so their q-valuations are 2 and m≥2. When both q-differences are positive, the maximal denominator valuations on the two sides agree, hence the larger product's difference equals the smaller product's difference plus 2−m. A positive q-difference on the larger product with zero difference on the smaller side contradicts the strict boundary valuation inequality. If m=3 the differences are therefore 2 and 1 on every orbit. Each side then has only two directed q-cofactors. Applying the p-equation proof above to those two choices gives at most four generic and one boundary row. If m≥4 the larger product must have zero q-difference throughout (and m is even); the other side has at most three directed q-cofactors. There are at most three p-generic rows and one boundary row.

With both q-valuations exactly 2, each proper orbit has either both q-differences zero or both of magnitude two. The former sector has at most one orbit, by the single p-exponent argument. In the latter sector both directed cofactor sets are {q²,q⁻²}, hence there are at most four p-generic rows and one p-boundary row. To reach six all these upper bounds must be reached. If the p-valuations of K,V also agree, the p-boundary would have to be a double zero, forcing both oriented numerical ratios to equal q². The q-zero sector forces both numerical ratios to equal p^a for some positive a. At a pair of identical ratios R on both sides one has sqrt(V/K)=(R−1)/(R+1), a strictly increasing function. This would force p^a=q², impossible.

## Excluding the entire squared-second-prime case

In fact G=p^N q² never supports six proper orbits. In the only remaining configuration just described, the q-zero sector must contain a proper orbit and the sector with both q-differences two must have four p-generic orbits. Therefore each of the two possible ξ, including ξ=q², must yield two rows from η=q² or η=q⁻². The increasing f_{q²} is positive on u>u₀ and its values there are disjoint from the magnitudes of negative f_{q⁻²}. Since both of these branches are injective, the second row requires a positive value of f_{q⁻²} equal to λ=sqrt(V/K). Its strictly increasing horizontal limit at ξ=q² is T/q². Hence λ/T<1/q².

On the q-zero orbit, both proper ratios are powers of p, with magnitudes of their exponents a,c≥1, c=a+v_p(K)−v_p(V). Substituting ξ=η=1 gives λ/T=(1−p^(−c))/(1+p^(−a))≥(p−1)/(p+1)≥1/3. This contradicts 1/q²≤1/4. Thus a six-marker presented on precisely two gcd primes requires both of their cubes to divide the gcd, with no bound on either prime or exponent.
