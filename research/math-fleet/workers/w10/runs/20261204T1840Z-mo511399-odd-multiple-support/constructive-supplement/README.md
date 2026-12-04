# Three constructions for MO 511399

For distinct positive integers a,b,c, the question asks whether six distinct positive integer inputs x can have (1+ax)(1+bx)(1+cx) a square. The results below concern specified constructions. They give no six-witness example.

## An explicit polynomial family with integral 5P

Let t≥3 be an integer with N=t³+t congruent to 2 mod 4. Put a=t, b=(N−2)/4 and c=(N+2)/4. These are distinct positive integers and x=4N gives the three individual square roots 2t²+1, N−1 and N+1. This point has the abscissa of 5P for P=(0,1). Indeed, in the preceding odd-multiple classification's notation, D=1−t⁴, T=−t(t²−1)²/2, U=(t²−1)⁴ and W=(t²−1)⁵. Substitution into x(5P)=8TDW/U² gives 4N. For every eligible 3≤t≤1023, direct exact square-testing of all 1≤x≤8192 produced just the distinguished input when it fell in the box. There are 766 tested curves. Run five-family.js with Node to replay.

## Two square-factor inputs from a Pell recurrence

For even H≥4 put D=H²−1, K₀=1, K₁=H+1 and Kₙ₊₁=2HKₙ−Kₙ₋₁, allowing negative indices. The invariant (Kₙ₊₁−HKₙ)²−D Kₙ²=1−D proves that every positive coefficient aₙ=(Kₙ²−1)/4 has both 1+4aₙ and 1+4Daₙ square. Dividing each coefficient in a triple by its common gcd g gives two positive primitive inputs 4g and 4Dg.

The pilot tested all 56 three-element subsets of the rungs −4,−3,−2,−1,1,2,3,4 at H=4,6,8,10,12,14,20. On each primitive curve the code selected halves of either sign-combination of the two anchor points with P=(0,1), verifying each double, and evaluated all nonzero words of L1 norm at most four, up to simultaneous sign, in P and the two chosen halves with all four rational 2-torsion translates. Of 392 models, 16 produced a third input and the rest produced two. All 16 extras equal (c−a−b)/(ab) after ordering the coefficients. This is a finite group-word test.

## An integral-point-rich rank-four curve

Herrmann, Pethő and Zimmer, “On Fermat's quadruple equations,” Abh. Math. Sem. Univ. Hamburg 69 (1999), 283–291, studied the curve Y²=X³−9494304273243X+11224300076670688758. Dujella's survey reports 208 integral points. The cubic has rational roots e₁=−3556701,e₂=1696419,e₃=1860282. Direct sieving through X=40,000,000 and exact chord closure gave 104 distinct integral abscissas. All pair sums, differences and doubles gave 1,854 distinct rational abscissas in total. This inventory is defined by these computations. We make no completeness claim for the full curve. Two checks also tested whether adding the recovered integral points to the rational pool, or adding distinct rational abscissas with both signs from the pool, produced another integral abscissa. Neither added one.

For an arbitrary rational origin t=n/d>e₃ in lowest terms with d>0, put Aᵢ=n−deᵢ and M=lcm(A₁,A₂,A₃). The unique primitive positive coefficients in this affine chart are M/Aᵢ. When the origin is on the curve, a known abscissa T gives the scaled input x=(dT−n)/M. If x is integral, the reduced denominator of T divides d. Also gcd(M,d)=1 because each Aᵢ is coprime to d. Thus for every pair of integral inputs, M divides the reduced positive numerator of their coordinate difference. For at least three marked abscissas put G equal to the gcd of the reduced positive numerators of differences from the smallest mark, and let L be the lcm of the reduced denominators of all marks. Necessarily L divides d and M divides G. Moreover G≥M≥A₁>d(e₃−e₁)≥L(e₃−e₁).

Among the 956 recovered abscissas above e₃, this last bound permits 249,710 pairs, 45 triples, one quadruple and no five-element set. For each of the 45 triples and all positive divisors A₁,A₃ of its G with A₁>A₃, test d=(A₁−A₃)/(e₃−e₁), L|d, n=A₁+de₁, gcd(n,d)=1, n−de₂|G and the actual positive integer inputs. No triple survives. This calculation allows every rational origin in the positive-coefficient chart. Checking the 956 origins actually in the pool yields only (a,b,c;x)=(1,33,18240;35),(153,793,912;3).

Run hpz.js with Node to reproduce the integer sieve, chord pool, arbitrary-origin filter, and divisor enumeration. The analytic bounds and measured output apply only to this specified point pool and affine chart. Coordinate sets from other charts or algebraic curves can have different behavior.

Sources: https://mathoverflow.net/questions/511399 ; https://dujella.github.io/coell.html ; https://doi.org/10.1007/BF02940880 .
