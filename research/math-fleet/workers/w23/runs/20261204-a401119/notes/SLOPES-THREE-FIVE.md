# Structural obstructions at normalized slopes 3 and 5

Let q=2^m with positive even m, K=GF(q), L=GF(q²). A normalized inverse-restriction exponent is d=t(q−1)−1; put s=2t+1 modulo q+1. On K, the power permutation restricts to inversion. On the relative trace-one slice the input pairs correspond bijectively to H={h in K*: Tr_K(1/h)=1}, and the derivative outputs are g_s(h)=h D_s(h), D_s(w+w⁻¹)=w^s+w⁻s. The parameterization and treatment of 0,1 are in FULL32-TRACE-ONE-REDUCTION.md. In particular, two distinct H points sharing a nonzero output b with Tr(1/b)=0 give two circle pairs and one interior base pair, hence six inputs. At b=1 there is additionally the boundary pair. Three H points sharing any output already suffice.

## Slope 3: a proof in all even half-degrees

For s=3, t=1 and d=q−2. In characteristic two D₃(h)=h³+h, so g₃(h)=(h²+h)². There are two equivalent short counting proofs.

1. The absolute trace-one set A in K has q/2 elements, all nonzero. Its elementwise inverse also has q/2 elements, so they intersect inside K*, which has q−1 elements. Choose u with Tr(u)=Tr(1/u)=1. Since m is even, Tr(1)=0, so u≠0,1, and u≠u⁻¹. The substitution h=(u+1)⁻¹ gives h+1=(u⁻¹+1)⁻¹. Hence both h and h+1 are in H, and are distinct.

2. Directly, |H|=q/2. Because m is even, H omits both 0 and 1, so it lies in only q/2−1 of the unordered additive pairs {h,h+1}. Some additive pair must lie wholly in H.

Now P(h)=h²+h is unchanged by h→h+1 and is nonzero away from 0,1. The shared b=P(h)² satisfies 1/P(h)=1/h+1/(h+1), so Tr(1/b)=Tr(1/P(h))=1+1=0. The base inverse derivative thus supplies the third, disjoint pair. This proves δ_L(q−2)≥6 for every positive even m, including all power-of-two m≥2. The step from a monomial at exponent q−2 to other exponents by Frobenius/inversion is not being claimed by this proof alone.

In the requested Lean development, SlopeThreeCount implements the finite-set inversion argument and trace half-size by translation, without appealing to estimates for character sums. The generic trace-image and mixed-pair theorems then transfer the obstruction to the original differential-uniformity definition. Until a corresponding pinned axiom receipt exists, a source draft remains a mathematical proof in ordinary prose, not a kernel receipt.

## Slope 5: a second paper proof, covering the permutation cases

For s=5 take t=2 and d=2q−3. When m≡2 mod4, 5 divides q+1, so this is not a unit exponent in the first place. When 4 divides m, it is a unit, and D₅(h)=h⁵+h³+h implies

    g₅(h)=(h³+h²+h)²=((h+1)³+1)².

Choose a primitive cube root ω in K (m is even). Put x=h+1. Each h∈H has x≠0 and x³≠1. Indeed x=1 would give h=0; the other two cube roots give h∈GF(4)*, and the absolute trace of every GF(4) element down from K is zero when 4 divides m. Indeed the m/2 pairs of absolute-Frobenius iterates contribute an even number of identical GF(4) traces, and m/2 is even. Equivalently, the nonzero-slope fact g₅(h)≠0 on the nontrivial circle rules out this special triple directly.

Partition the nonzero x into groups {x,ωx,ω²x}. There are (q−1)/3 groups but q/2 elements in H. At least one group contains two H-points, and their outputs g₅ coincide. If all three h_i=1+ω^i x belong to H, this is already a six-input witness. Otherwise exactly two belong to H. The symmetric product and reciprocal sum are

    product_i (1+ω^i x)=1+x³,
    sum_i 1/(1+ω^i x)=1/(1+x³).

The second identity follows by clearing the nonzero denominators and using 1+ω+ω²=0. Exactly two h_i have reciprocal trace one; the third has reciprocal trace zero. Consequently Tr(1/(1+x³))=0. The common output b=(1+x³)² therefore meets Tr(1/b)=0 and the base inverse provides the third pair. Thus δ_L(2q−3)≥6 when 4 divides m. This second argument is not yet a formal Lean result.

## A route suggested by these examples, and what it does not prove

For odd s=2j+1, in characteristic two the square root of hD_s(h) is P_j(h)=D_{j+1}(h)+D_j(h). This follows by multiplying w+w⁻¹ with w^{2j+1}+w^{−2j−1} and collecting paired squares. Its constant coefficient is zero and its linear coefficient is one. When P_j(h)=y has a full separable fiber in K and y≠0, logarithmic differentiation at 0 gives a reciprocal-sum rule: the sum of 1/h over all polynomial roots, counted with multiplicities, is 1/y. In the two cases above, additive or cube symmetry supplies the necessary full fibers and a sharp pigeonhole argument. There is no claim that general P_j splits on all its image fibers, nor that arbitrary odd slopes have been excluded.

For context, Blondeau, Canteaut and Charpin, “Differential properties of x↦x^(2^t−1),” Theorem 1 (https://users.ics.aalto.fi/~blondeau/PDF/i3e-BloCanCha.pdf), gives δ(1)=2^gcd(t−1,n) and the possible nonbinary-output fiber sizes for this exponent family. The slope-three exponent q−2 is a Frobenius shift of 2^(m−1)−1. For m≥4 and n=2m, their theorem gives δ(1)=2^gcd(m−2,4); in particular it yields only four at b=1 if 4 divides m. This identifies a published related family and a useful distinction. It is not a priority claim or a citation for the two elementary slice arguments above.
