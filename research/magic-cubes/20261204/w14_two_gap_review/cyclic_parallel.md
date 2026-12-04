# A cyclic subgroup cannot supply two equal-class parallel gaps of a positive grid

**Theorem.** In a positive additive three-by-three grid of nine distinct rational cubes, prescribe two nonzero differences between columns. If both differences have the same rational cube class D, their six normalized pairs on E_D cannot lie in a common cyclic subgroup. In particular the Mordell–Weil rank of that cube class must be at least two. The third parallel difference and every perpendicular difference are unrestricted. Transposition gives the same conclusion for row differences.

The corresponding two-row result is stronger than finiteness. In a positive 2×3 strip with six distinct roots, if the analogous four points lie in a cyclic subgroup, exactly one row has its shared entry the geometric mean of the other two. In particular such a two-row strip is impossible when the shared column is extremal. The argument excludes every pair of rows with neither row having this special form. It does not establish whether two-row strips with one geometric-progression row exist.

## Primitive valuations

Choose an integral cube-free representative d of the common class. Normalize the shared-to-second difference to d using a single rational scale. The shared-to-third difference is t³d for t∈Q×. For rows i write
     
    (l_i,u_i,v_i)=(L(P_i),U(P_i),tU(Q_i)),    L(P_i)=tL(Q_i).
     
The roots of the first normalized column have one common sign. Both entries in each P_i have this same sign, and both entries in each Q_i have a sign common to all those pairs. The common scale may be negative. As shown in audit.md, all curves occurring here have trivial rational torsion. Put P_i=[a_i]G, Q_i=[b_i]G in the stipulated cyclic subgroup, with four or six nonzero integer indices and a rational point G of infinite order. Here E_d:Y²=X³−432d² and (L,U)=((Y−36d)/(6X),(Y+36d)/(6X)).

Write x([n]G)=A_n/B_n² in lowest terms. Everest, Ingram and Stevens, Theorem 2.3, give a prime p dividing A_M but none of A_1,…,A_(M−1) for every M>12 on this precise integral Mordell model. This is the numerator theorem in their paper. primitive_height.md independently proves its required good-prime consequence using the earlier height lemmata and exact small-point enumeration, addressing a localized inaccuracy in the published proof. [Primary paper](https://doi.org/10.1112/S1461157000000024), [Theorem 2.3, formula (5), and local discussion](https://arxiv.org/pdf/math/0703553).

Such a prime is good and does not divide 6d. At p|6d, the reduced integral Weierstrass equation y²=x³ has the unique singular point (0,0), also in characteristics two and three. For a rational point H, p dividing the reduced abscissa numerator is equivalent to specializing to that point; a negative abscissa valuation reduces to infinity. If p does not divide A_1 then G belongs to the subgroup of points with nonsingular reduction on this integral model, hence so does every multiple. To check this subgroup statement at 2 or 3 even on a nonminimal equation, the smooth locus of an integral Weierstrass cubic with the zero section is a group scheme, with group law extending the generic one. Equivalently the standard nonsingular reduction exact sequence on an integral Weierstrass equation applies. If p divides A_1 it already appeared. In neither case can it be the primitive p for M>12.

At a good p, [M]G reduces to one of the two abscissa-zero points, which are opposite points of exact order three. If h denotes the order of the reduction of G, its cyclic subgroup has a unique subgroup of order three, necessarily these two points and O. Its smallest positive multiplier giving either nonidentity point is h/3. Consequently primitivity gives h=3M. For 0<|j|<M the point [j]G modulo p is not in E[3]. Its L coordinate is a p-unit because the zeros and poles of L specialize into E[3] on the smooth curve at p∤6d. At ±M the values of L both have a pole of equal positive order: their abscissas are identical and divisible by p, while neither of the numerators ±Y−36d vanishes since Y²=−432d² at X=0 and p∤6d. These conclusions include the possibility that p divides M.

## The bound of twelve

In two rows the equality is L([a₁]G)L([b₂]G)=L([a₂]G)L([b₁]G). Write M=max(|a₁|,|a₂|,|b₁|,|b₂|). No signed index on the left can equal a signed index on the right. An equal pair within the P column or within Q would repeat a shared-column root. An equality within one row would force t=1, duplicating the second and third columns. If M>12, the primitive valuation now forces an occurrence of absolute index M on each side, with opposite signs. Within P or within Q such opposites contradict the common signs of their entries because (L(−P),U(−P))=(−U(P),−L(P)). Thus within some one row Q_i=−P_i.

This makes t=−l_i/u_i and v_i=l_i²/u_i, so the shared entry l_i is the geometric mean after common rescaling to positive roots. For a given t there is at most one such row: u_i³(1+t³)=d and l_i=−tu_i fix it uniquely, as d≠0. For two rows which are not opposite in this sense, every absolute index must therefore be at most 12. If all three rows exist, there must be at least two with no such opposite pair. A geometric-progression row in the original grid also forces Q_i=−P_i: v_i=l_i²/u_i yields t³=(v_i³−l_i³)/(u_i³−l_i³)=−l_i³/u_i³, and the rational Fermat pair determines its point uniquely.

## Universal finite calculation

For the generator itself put r=U(G)/L(G). L(G)=0 would force d to be a cube, disallowed by positivity. After dividing all roots by L(G) the model has d₀=r³−1 and its generator is
     
    G₀=(12(r²+r+1),36(r+1)(r²+r+1)).
     
The new sign is common, possibly negative. The scaling commutes with multiplication on the elliptic curves and preserves t. Define F_n(r)=L([n]G₀) as a rational function of r for the 24 signed nonzero n with |n|≤12. The equality for two nonopposite rows compares two distinct unordered products of two F_n, allowing repeats within a product. Products on opposite sides have disjoint signed indices by the preceding nondegeneracy argument.

For each of these 38,226 choices, reduce each product to an integral numerator and denominator, cross-multiply to obtain a nonzero polynomial, and divide by its content and its largest power of r. If r=a/b in lowest terms is a root, then |a| divides its constant coefficient and b its leading coefficient. The full list has 938 distinct absolute endpoint-coefficient pairs, each component at most 2,048. The rational root theorem gives 1,601 possible positive magnitudes and both signs, independently of d or G. The ratio zero would again make d a cube, r=1 gives d₀=0 and r=−1 makes G₀ a 2-torsion point.

For each of the 3,200 remaining ratios, reconstruct all 24 signed pairs. Enumerate all (P,Q) with different absolute indices, both pairs of individually same-sign roots, and the three distinct entries L(P),U(P),tU(Q), t=L(P)/L(Q). Group these rows by the exact rational t and the sign of L(P). For each two distinct rows in one group require all six entries to be distinct. Across 696,608 eligible rows there are zero such pairs. This excludes every nonopposite two-row pair, giving both assertions. The root ratio enumeration follows from rational divisibility of characteristic-zero polynomials rather than any selected height limit for G.

## Independent arithmetic

universal.gp, coefficients.gp and classify.gp give the first computation using native PARI elliptic multiplication and rational functions. The latter two files consume the frozen universal script and the preceding output respectively. replay.cpp independently generates all 24 functions by chord addition over an NTL rational-function implementation. It regenerates the integer endpoint coefficients and solves the finite sign and distinctness conditions with exact GMP rationals. It reads none of the PARI script or log files.

For class 7 separately, G=(84,756) generates E₇(Q). PARI gives the exact rank interval [1,1] and trivial torsion. On the minimal model y²+y=x³−331 this point is (21,94). Eclib's saturation bound is 2, with success, index one and no unresolved prime. Only 168 signed nonopposite rows occur in the ±12 window for this twist, all with distinct scale/sign pairs.

From this directory use the archived elliptic runtime, with ../elliptic/runtime/usr/lib/x86_64-linux-gnu on LD_LIBRARY_PATH. Run its gp -fq -s 256M on universal.gp, coefficients.gp (write coefficients.log), classify.gp, and models.gp. Run ../elliptic/saturate_known with class7_sat.in on standard input. Compile replay.cpp using the runtime's usr/include for NTL, its usr/lib/x86_64-linux-gnu as both library and rpath-link directory, and -lntl -lgmpxx -lgmp.
