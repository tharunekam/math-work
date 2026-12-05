# Constructing split cubics from six prescribed integral abscissae

Take distinct positive integers x₁,…,x₆ with product q². Put P(X)=∏(X−xᵢ), and let eᵢ be their elementary symmetric functions. Choose either sign for C=±8q and write A=−4e₁, B=4e₂−e₁². Then

    (8X³+AX²+BX+C)²−64P(X) = X(DX²+EX+F),
    D=16C+2AB+64e₃,  E=B²+2AC−64e₄,  F=2BC+64e₅.

Each prescribed abscissa therefore gives a rational point on the right-hand cubic. Requiring DF≠0 and E²−4DF to be a nonzero square makes it nonsingular with three rational roots. The points may lie on different real components and some may be torsion. Normalization and exact square tests determine which positive integer inputs they give.

For xᵢ=rᵢ² there is a factored discriminant. Let η=C/(8∏rᵢ). Then

    E²−4DF = ∏(Σᵢ εᵢrᵢ),

over the sixteen sign vectors with ε₁=1 and ∏εᵢ=η. To see divisibility on one sign hyperplane take Q(w)=∏(w+εᵢrᵢ). On Σ εᵢrᵢ=0 its odd part has degree at most three. The even part evaluated at X=w², multiplied by 8, must equal the cubic 8X³+AX²+BX+C by matching leading coefficients and constant term. Since Q(w)Q(−w)=P(w²), the polynomial on the right becomes the square of its odd part times 64, giving a repeated root in the quadratic discriminant. The sixteen hyperplanes are distinct, the discriminant is homogeneous of degree sixteen, and setting five of the rᵢ to zero fixes its constant multiplier to one.

Fix any five distinct positive rational rᵢ. There are only finitely many rational sixth r for which this construction splits nonsingularly. Make the r-coordinate positive in each signed linear factor by changing all six signs if needed. Its distinct possible roots are shifts and rescalings of even subset sums of the first five numbers (odd sums are complementary). A repeated sum must come from subsets differing on exactly four indices. A four-subset permits only one such coincidence: its greatest member equals either the sum of the other three or the sum of the middle two minus the smallest. The fifth index must occur on both sides or on neither, as determined by parity. Write the five numbers a<b<c<d<e. If every four-subset admitted a coincidence, the two subsets containing a,b,c would give d=b+c−a and e=a+b+c. The subsets containing a,b,d and a,c,d would then force b=3a and c=3a respectively, a contradiction. Consequently at most four pairs of the sixteen sums collide. At least eight linear roots occur with odd multiplicity. The smooth model of the resulting double cover has genus at least three. Faltings's theorem applies to each sign. This leaves five or more input parameters free when searching the original problem.

## All rational origins of finite point sets

In each of the four choices of a branch point at infinity and each real orientation, normalize the three finite branch roots to 0<h<1, with outer roots 0 and 1. Write u=p/q>1 in lowest terms for a prescribed source abscissa that becomes a positive integer input. The new origin T is between 1 and u. The integer factor at the first root is m=u/T≥2. The factor at the last root is (u−1)/(T−1). Hence

    0 < p−mq,     p−mq divides m(m−1).

The second divisibility uses gcd(q,p−mq)=1. The third root h supplies a further exact integrality test. At a surviving rational origin the positive scale L is the least common multiple of T,T−h,T−1 as positive rationals. It produces primitive integer coefficients L/T,L/(T−h),L/(T−1). Each source input (u−T)/L is tested directly against the target cubic. Any common multiple of the scale gives a subset of these inputs after rescaling. The program may cap m; when fewer than six source abscissae exceed the cap plus one, every origin that could retain six still has a tested anchor.

## Finite results

* Among all 1,928,298 primitive sextuples of distinct positive rᵢ≤36, the two signs give 1,585 nonsingular split cubics. Computing every signed word through radius three in the six source points, with all rational two-torsion translates, gave 871,551 source abscissae across these cubics. The test covered every rational origin that could retain six in all 6,340 nontrivial orientations. Two target curves gave three marked inputs and none gave more.
* Dropping the individual-square restriction, all 2,564,962 primitive sextuples xᵢ≤110 with square product gave 8,723 nonsingular split cubics counted by sextuple and sign. Among these, 133 had a candidate origin retaining at least two of the six starting abscissae. Expanding those sources to signed radius four with all two-torsion translates gave 45,494 source abscissae. Thirty-one normalized models retained at least three marks. The five-mark controls (1,2,53), (1,5,26), (1,55,276) all reappeared with their complete known inputs. All 532 nontrivial source orientations in this latter expansion met the stated criterion for exhaustive six-mark origins. The separate branch proofs classify these three particular target cubics; the present construction does not assert complete integral inputs on the other targets.

The attached program reproduces the integral sextuple search and its radius-four follow-up. Its triple join uses two disjoint three-element subsets with identical product squarefree kernel; sorting their ranges counts each admissible sextuple once. Every rational elliptic sum is checked on its exact source cubic. For the finiteness theorem see the Mordell conjecture in Faltings's theorem, as summarized in the Cambridge volume *The Mordell Conjecture*, Ch. 5.