# All positive inputs on 381 marked elliptic curves

For each of the 381 primitive coefficient triples in the earlier marked-curve rank census, we determine every positive integer x for which (1+ax)(1+bx)(1+cx) is square. Exactly 318 triples have three positive inputs, 56 have four, and seven have five. The counts cover these 381 specified curves without any height limit. The seven five-input triples are (1,2,53), (1,5,26), (1,24,97), (1,55,276), (1,84,10333), (1,571,27409), and (5,24,3749).

For (1,84,10333) the complete list is 2, 11, 122, 399, 45010680. For (5,24,3749) it is 1, 7, 31, 145, 3432. The earlier MathOverflow list already identified these triples as having at least five inputs. Other cases were also known before this calculation. The finite population was selected for high incidence in earlier searches. These results leave the general six-input question open.

Original question and attribution: https://mathoverflow.net/questions/511399/how-often-can-an1bn1cn1-be-a-square

## Uniform bounds

For ordered coefficients a<b<c set X=abc x, Y=abc y and (u,v,w)=(ab,ac,bc). Then Y²=(X+u)(X+v)(X+w). Use the full-rank subgroup in each corresponding row of [the earlier rank census](../marked-curve-ranks/HostedBasis.md). Its rank r is between two and six. The coefficients, rational points, equality of ranks and descent evidence are archived at 23b9af2323b737eab054b988c3265ef93e64f81e. Only finite index is required here.

On every curve the discriminant Δ=16[(v−u)(w−v)(w−u)]² is factored into certified primes by trial division up to their square roots. For F=∏p^(vₚ(Δ) mod 12) and R=∏p over the nonzero residues, F≤|Δmin|≤Δ and R divides the conductor. The exact input checks give F≥3 and Δ<R⁵, hence Szpiro ratio σ<5. By Petsche's Theorem 2, with log(104613·25)<15, every nontorsion point has canonical height greater than 10⁻²². In the Euclidean norm √ĥ the full Mordell–Weil lattice therefore has covolume greater than (10⁻¹¹/2)ʳ. Indeed the open ball of this radius embeds in the quotient, and in each dimension 2 through 6 the unit ball has volume greater than one.

The sums of absolute coefficients of the homogeneous duplication polynomials are each smaller than 10⁴⁰. Telescoping h(x(2P))≤4h(x(P))+40 log 10 gives ĥ(P)≤½(h(x(P))+(40/3)log 10). Every generator abscissa in lowest terms has numerator and denominator of absolute value below 10²², hence norm <7. For integral X>0 the norm of P is less than √(log X+100). Hadamard and Cramer's rule, in the form given in [AllHeight9932.md](AllHeight9932.md), imply an index D<10^(13r) and coefficients |mᵢ|<10^(13r)√(log X+100) in DP=ΣmᵢPᵢ modulo torsion.

For each curve two distinct good primes p,q are recorded. Groups are counted exhaustively over both finite fields. The checks ensure p does not divide #E(Fq) and q does not divide #E(Fp). The entire rational torsion order divides g=gcd(#E(Fp),#E(Fq))≤100. Thus 2gDP=Σ(gmᵢ)(2Pᵢ). Put p₀=13r+3. Both 2gD<10^p₀ and |gmᵢ|<10^p₀√(log X+100).

The short integral chart z=9X+3d, V=27Y, for the monic cubic X³+dX²+eX+f, gives cubic discriminant δ=9⁶Δ/16 and linear coefficient 81e−27d². Applying Hajdu–Herendi Theorem 1 as in the rank-five proof yields log X<10²⁰⁰ for every curve. The input program verifies the theorem's upper bound by integer inequalities. All coefficients are below 4·10⁷. The real period ω=2R_F(0,v−u,w−u) is at least 2/√(w−u)>10⁻⁸.

## Archimedean reduction and Pell enumeration

For a nontorsion point with X>0, at least one coefficient gmᵢ is nonzero. Use the normalized real logarithms of the doubled generators. As in the rank-five proof, their integral linear form (including an unrestricted integer multiple of the period) has absolute value at most 2gD/(ω√X). If |gmᵢ|≤H and C=10ˢ, a unimodular basis whose squared Gram–Schmidt lengths all exceed [r+(r+1)²]H² proves that this form has absolute value at least H/C. Each calculation proves X<10^[2(p₀+8+s−log₁₀H)]. For a torsion P the positive logarithm u(X) is a nonzero multiple of ω/g, giving X≤(g/ω)²≤10²⁰, inside every final range.

Initially H=10^(p₀+102) suffices. The first lattice bound gives X<10⁴⁰⁰⁰, so √(log X+100)<100 and H=10^(p₀+2) suffices in the second pass. The final exponents and both full integer basis certificates are recorded per curve. The finite search of each original x runs through its calculated bound; X=abc x≥x. Across all 381 searches it tests 1,117,162 generalized-Pell norm candidates. Every resulting square root is checked by integer multiplication.

The algorithm for the finite range is in [PairedPell.md](PairedPell.md). For two factors a,b and the omitted factor c, the squarefree part d of 1+cx is supported on (a−c)(b−c). A necessary equation is (2abx+a+b)²−ab d V²=(b−a)². Factoring primitive solutions by their common divisor, solving congruences for the reduced norm and enumerating continued-fraction convergents gives a complete list; the last linear factor and the three-factor product are tested exactly. Two implementations of the norm test are supplied.

## Reproduce

1. Run python census_height.py ../marked-curve-ranks/hosted-rank-saturation.zip inputs.json.
2. Run node census_archimedean.mjs inputs.json lattices 0 381. Run python census_project.py inputs.json lattices projections 0 381.
3. With python-flint 0.8.0 installed, run python check_census.py ../marked-curve-ranks/hosted-rank-saturation.zip lattices projections --reproject. This uses FLINT/Arb for all Carlson intervals, integer Gram determinants for all 762 lattices, and the second norm-enumeration implementation to verify every final scan. You may instead first extract the supplied census-certificates.zip to recreate the lattices and projections directories.

The machine-readable summary lists every positive input, its square root, and its rigorous curve-specific cutoff. The two analytic references are [Petsche, Theorem 2](https://nyjm.albany.edu/j/2006/12-16.pdf) and [Hajdu and Herendi, Theorem 1](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf).
