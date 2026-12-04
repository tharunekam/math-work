# Dujella–Peral six-marked family for MO511399

**The first two sections in display (6) of Dujella and Peral cannot furnish two positive integer inputs under one normalization at any nonsingular rational parameter.** This includes independently adding any rational two-torsion point to either section. The conclusion therefore also covers those two sections in the rank-six subfamily. Other sections, group sums, and other marked families can still yield integer inputs. This scoped obstruction does not resolve MO511399.

## Curve and sections

The primary source is A. Dujella and J. C. Peral, *Construction of High Rank Elliptic Curves*, §§6.4–6.5, https://dujella.github.io/pdf/DujellaPeralConstruction.pdf. It starts from an irregular rational Diophantine quadruple and carries full rational two-torsion. Put h=w², Z=100h−1, E=20h−1, F=80h+1, G=400h−31, K=500h−41, and L=2000h²−200h+9. Its three roots are 0, FKL, EZ²G. The first two displayed abscissas are Z²FK/9 and ZFGK/9. The remaining three are in identities.json. The sixth is −9Z²EK. Its ordinate becomes rational on w=2(v²−1)/(7(v²+1)), since 4−49w²=(4v/(v²+1))². identities.py verifies every squared-ordinate identity symbolically. The literature states generic rank bounds. The computations here do not assume the specialized points remain independent.

## From integer inputs to a finite parameter calculation

After choosing a branch as the pole, all remaining freedom in the rational abscissa is an affine change. On a split cubic, translation by the two-torsion point with abscissa e has coordinate e+(e−r)(e−s)/(X−e). It implements that pole up to an affine change. The four choices of translation thus cover the possible projective branch choices. Because both section marks can also be shifted independently, the computation allows all sixteen pairs of such translations. All resulting points lie on the original real monic curve. For a common normalization by positive coefficients and positive integer inputs, their oriented positions must lie strictly beyond the largest root. Positions below the smallest root have negative cubic value.

In coordinates with increasing branches r₀<r₁<r₂, a normalization takes X=q+d x and aⱼ=d/(q−rⱼ), with positive integers aⱼ and positive x. Necessarily q>r₂ and q−r₀ divides each Xᵢ−r₀ with integer quotient. In particular gcd_Q(X₁−r₀,X₂−r₀)>r₂−r₀. All such comparisons are unchanged by common positive scaling.

Set 10w=p/q in reduced form, P=p², Q=q² and H=P+Q. The formulas depend only on w², so p≥0 and q>0 suffice. Scale all branch and section abscissas by 900q⁸. They become integral homogeneous quartics in P,Q. This also holds for all four two-torsion translates of each section, by exact polynomial cancellation. The coefficient rows are in polys.hpp.

For each of the 16 section pairs and each possible minimum branch r, let C be the homogeneous common polynomial factor of the two integral quartics X₁−r,X₂−r and let d be its degree, accounting for any common factor Q at infinity. The residual binary forms have common degree e=4−d>0 and nonzero resultant R. Since gcd(P,Q)=1, the gcd of the two evaluated residual forms divides |R|. interval_audit.py verifies both integral homogeneous Bézout identities with right-hand sides R P^(2e−1) and R Q^(2e−1), for each of the 48 possibilities.

Write u=P/H. The scaled branch spread W divided by H⁴ is bounded below by 3403125/524288 on the whole interval 0≤u≤1. This rational bound follows from exact Bernstein coefficients of the three branch differences on 256 dyadic intervals. On each interval one takes the largest certified lower bound for their absolute values, then the minimum over intervals. If |C(P,Q)|≤K Hᵈ, the necessary gcd inequality gives Hᵉ < |R| K / (3403125/524288). Every R,K,e and the resulting integer upper bounds appear in specialization.json.

The largest coarse bound is 18507603. The C++ sieve enumerated all 8836772 primitive p≥0,q>0 inside that circle, including w=0. Of these 8836771 are nonsingular. After per-branch height filtering, 4583429 section-pair configurations were distinct and exterior. None passed even the smallest-branch gcd test. The excluded parameter at infinity has the two equal leading nonzero roots and is singular.

The independent Python pass uses arbitrary-precision integers, direct binomial restrictions for Bernstein polynomials, the Bézout identity check, and local real-order conditions. It bounds H by 4573490 and inspects 2183648 primitive pairs. Of these, 216588 lie in a parameter interval with any viable height. All 261616 remaining exterior pairs fail the same gcd inequality. A signed-128-bit overflow bound for the separate C++ pass is verified by make_header.py.

## Exact criterion using all three roots

For any chosen finite set of exterior marked abscissas let Gⱼ=gcd_Q(Xᵢ−rⱼ) over the marks. A rational q with r₂<q<min Xᵢ works for integrality if and only if every Gⱼ/(q−rⱼ) is an integer. The common step d is then the positive rational lcm of the q−rⱼ. Indeed each Xᵢ−q is a multiple of each q−rⱼ and therefore of d. The product of the normalized factors at Xᵢ equals f(Xᵢ)/f(q), where f(X) is the monic branch cubic. For rational points from the same quadratic twist, testing that ratio for one mark tests it for all.

Two branch constraints give a finite divisor test without an arbitrary search cutoff. Clear denominators from G₀,G₁,r₁−r₀ to obtain positive integers A,B,D with their common scale removed. The integer quotients k₀,k₁ must satisfy (A−Dk₀)(B+Dk₁)=AB. Enumerate positive divisors of AB with the two stated linear remainders, require the third branch divisibility, then test the squareclass. The alternative in branch_lattice.py iterates the shorter mathematically bounded branch interval. Both versions recover the five marked inputs 1,4,24,97,17480760 for coefficients 1,5,26.

## Bounded rank-six subgroup experiment

For 31 reduced v=n/d with 1≤d<n≤10 the six points were checked by direct rational square roots. The exact j values are pairwise distinct and differ from all 563 cached Rubinstein rows and the seven separately assigned Elkies t=2,…,8 quotient curves. For each j the product of a recorded subset of the primes with negative valuation exceeds 500000, so the conductor exceeds the previous Cremona range. This uses the implication from good reduction to integral j.

The initial pool consists of the marked section abscissas and their two-torsion translates. Four specializations were selected by the initial pair divisibility and primitive branch width. A coefficient ball of L1 radius three over six displayed points, closed under two-torsion and subject to the recorded 512-bit orbit threshold, gave 667, 643, 755 and 755 marks for v=4/3,3,9/2,2 respectively. The first necessary pair test leaves 9,1,0,0 edges. Across all ten edges there are zero bases satisfying all three divisibility conditions. These are finite subgroup observations, separate from the universal two-section calculation above.

## An elementary check on the two-parameter source

In the original §6.2 model with the base fixed at the displayed point x=0, the third marked input X=6n/(n²−9) cannot become an integral positive input with all three normalized coefficients positive. Its products with c₁ and c₃ are 6a/(n²−9) and 3(n²−1)/(2a). Their product M=9(n²−1)/(n²−9) would be a positive integer. For 0<|n|<1 it is strictly between 0 and 1. For 1<|n|<3 it is negative. Thus |n|>3, M>9 and (M−1)/(M−9)=(n/3)². Writing the two positive integers as d times squares gives d(t²−s²)=8, with d squarefree. The only positive solution is d=1,t=3,s=1, giving |n|=9. Then a=12u with u dividing 10. The middle product is (u+2)(u+5)/(4u), which is half-integral at u=1,2,5,10. This calculation concerns the indicated original base and marked point.

Reproduce the identities and screens in order with identities.py, pilot.py, branch_lattice.py, specialization.py, make_header.py, the C++17 finite_sieve.cpp program, and interval_audit.py. pilot.json.gz contains the exact generators, branch coordinates and point-set digests. All arithmetic dependencies from earlier packets are bound in dependencies.sha256.
