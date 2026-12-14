# Explicit three-tier Steiner lower construction and sharper finite tier separation

Independent repeated-fibre lower strand. Root IN_PROGRESS. This note extends the preceding omitted-set shadow and hierarchical rate theorems, not the foreground upper-bound work.

## General Steiner shadow lower bound

Let r>=4, t>=2, q=r+t, and suppose an S(t-1,t,q) exists. Write m=choose(q,t-1)/t. Mark the corresponding omitted t-sets, forbid the occupancy profile (r-1,1), and use the existing recursive completion of the monochromatic class. Set clocks for (1^r) equal to epsilon, for (2,1^(r-2)) equal to 1, and for all other allowed nonmonochromatic profiles equal to epsilon^(-1). Put beta(s,n)=product_{h=1}^n sh/(1+sh), with beta(s,0)=1. This equals the survival integral with n equal normalized competitor rates s, by the beta integral.

Every unmarked t-set has all its (t-1)-faces covered by marked blocks; hence all absent-fibre parent constraints of a distinct target are precovered. Occupied-fibre parent competitors have middle-tier clocks. The distinct target's survival limit is therefore 1. There are choose(q,t)-m unmarked t-sets.

For the doubleton target, every active occupied-fibre parent has a faster-tier competitor: raising the repeated fibre to three gives a (3,1^(r-3)) child, and raising a singleton to two gives a (2,2,1^(r-4)) child. If a parent has a forbidden child it already imposes no constraint (in particular when r=4 and the repeated fibre is raised to three). Each uncovered absent-fibre parent has one slow distinct competitor and r-2 middle-tier competitors, giving normalized limiting rate r-2. A parent omitted (t+1)-set contains at most one marked t-set, since two would share a (t-1)-face. Thus b1=mr and b0=choose(q,t+1)-mr count parents with one and zero marked children. The doubleton contribution is given by beta(r-2,t+1-j) for j=0,1. All other profiles contribute nonnegatively.

The existing recursive shadow formula therefore gives the following explicit lower bound:
d(r+1,r) >= [r!*(choose(q,t)-m) + r!*(r-1)/2*(b0*beta(r-2,t+1)+b1*beta(r-2,t))]/(q^r-q).
Each positive epsilon is admissible, and the lower bound follows by taking its limit. It applies also with the earlier capacity-join extension. This expression intentionally drops other profiles, so it is not claimed to be an improvement for every rank. For t=4, q=2^a, a>=3, the affine xor-zero design supplies the required system and hence an infinite explicit rational family.

## Rank four: exact optimum over every omitted-quadruple marking at these tiers

At q=8,r=4,t=4 the only remaining profile is (2,2), whose six absent-fibre parents have exclusively middle-tier competitors. Its survival vanishes. For arbitrary markings the exact limiting functions are f_j=beta(4,4-j), g_j=beta(2,5-j) (j counts covered faces or marked children respectively). The rank-four formula above for the affine design (m=14,b0=0,b1=56) is 1352/2555 = 0.5291585127201566..., strictly exceeding the earlier affine restricted certificate 51878198622086753297331680605801254659375569099288/10^50.

To prove global optimality at this hierarchy, let U count uncovered triples, D=sum (d_F-1)_+, and m count marked quadruples. The exact scalar lists are
f=(2048/3315,128/195,32/45,4/5,1);
g=(256/693,128/315,16/35,8/15,2/3,1).
Set A=(f4-f0)/4, B=g1-g0, R=3/2, K=(g5-g0-5B)/10. Direct rational comparisons give f_j<=f0+jA and g_j<=g0+jB+choose(j,2)K. For unmarked quadruples the total number of covered faces is 4*4*m-5D by incidence counting. Parent marked-child counts sum to 4m, and their second binomial moment is sum_F choose(d_F,2)<=5D/2 because d_F<=5. Therefore relative to empty marking the normalized score increment is at most mL-DP where L=-f0+4*(4A+RB)=96372/85085 and P=5*(A-RK/2)=126829/408408. Inserting 4m=56-U+D gives
Delta <= 14L - (L/4)U - (P-L/4)D.
Both penalties are strictly positive: L>0 and L-4P=-23/210. The affine design has U=D=0 and attains the envelope (every parent has one marked child), so the score is globally maximal among all 2^70 marked families at this particular hierarchy. Conversely any maximizer has U=D=0. This is neither global clock-rate optimality nor an unrestricted density claim.

## Sharper uniform rational tier separation

In the finite-net proof split adjacent ratios at T>1 and separate fast-containing competitor sums, equal-tier sums with possible slower summands, and exclusively slower sums. Let L bound factor count and M bound the multiplicity of a sum. If an exclusively slower factor occurs, I<=M/(T+M) while the limiting tier value is zero. Otherwise remove the F fast-containing factors (F<=L). Each has normalized rate >=T, so under the shared unit-exponential coupling their maximum is stochastically dominated by the maximum of F independent Exp(T) variables. Dropping these factors changes the integral by at most 1-beta(T,F), since the other factors are at most one. In particular this is at most H_F/T by 1-product(1-a_h)<=sum a_h and H_F=sum_{h<=F}1/h.

In every remaining sum, the discarded slower contribution is at most M/T times the retained equal-tier sum, because every slower rate is <=1/T times every equal-tier rate. Thus all normalized remaining rates change multiplicatively by at most 1+M/T; the preceding maximum-exponential coupling bounds the error by M/(T+M), independently of the number of factors (or by M/(eT)). Geometric coefficient rounding with factor 1+delta changes the remaining normalized rates by at most 1+delta and costs at most delta/(1+delta). Combining gives a uniform rational error ceiling
1-beta(T,L)+M/(T+M)+delta/(1+delta).
The stronger logarithmic-in-L estimate  H_L/T+M/(eT)+delta/e also follows. This replaces the former L(M/T+delta) union bound. It is a quantitative approximation result for the finite lower-construction catalogue only, with no claim of completing its global optimization.

The attached exact replay verifies the affine witness, scalar chords, strict certificate, and rational lower comparison. No new kernel verification is claimed.
