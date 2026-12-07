# Sharp capacity of a prescribed carry word in actual three-site paths

Fix b≥2. Let L be the number of base-b digits and N=b^L. Specify *every* carry bit c₀,…,c_(L−1) from least to most significant, starting with c_(−1)=0. Write v for the number of switches, including the switch from the initial zero, and define

    Γ_m = min_(0<t≤1) (1+t+⋯+t^(m−1)) t^(−(m−1)/3),     Γ_1=1.

In a finite ordinary integer B₃ row take disjoint increasing paths of three sites. Call their consecutive leg lengths X,Y and total Z=X+Y. Require the low L digits of each role to be injective across the paths, and require that adding the low digits of X,Y has the specified carry word. The largest possible number of paths is between

    Γ_b^(L−v) Γ_(b−1)^v exp(−O_b(√L+log(2+L)))
        and    3 Γ_b^(L−v) Γ_(b−1)^v.

The upper bound even allows the paths to share vertices when the three role projections remain injective. The lower construction gives three **globally consecutive** sites per path and ordinary B₃ with repetitions in the entire row. It is possible to take X in [10N,11N), Y in [40N,41N), and Z in [50N,52N). There is no invisible factor exponential in the number of switches. For binary digits, a switching column has capacity one.

## Upper bound and entropy consequence

In column j write x,y,z for the low digits of the two legs and their total. They satisfy x+y+c_(j−1)=z+b c_j. If c_j=0 put (U,V,W)=(x,y,b−1−z). If c_j=1 reflect all three of those digits about (b−1)/2. In either case all are nonnegative and their sum is r_j=b−1−|c_j−c_(j−1)|. In particular every transformed digit is at most r_j. Each role transformation is invertible for the specified word.

For r_j≥1 take the minimizing t_j for Γ_(r_j+1) and give the column weight −log t_j. Give r_j=0 columns weight zero and factor one. At least one of the three role vectors has weighted digit sum at most one third of Σ_j(−log t_j)r_j. Generating functions bound the number of such vectors in each role by ∏Γ_(r_j+1). Injectivity in that role proves the upper estimate.

For a uniformly sampled path among M with rolewise-injective low digits but varying carry word C, the bound also gives

    Entropy(C) ≥ log(M/3) − L log Γ_b + E[v(C)] log(Γ_b/Γ_(b−1)).

Indeed M times the probability of each realized word is bounded by its class size estimate. Averaging minus the logarithm gives the inequality.

## Preventing spurious carries in an integer realization

For every set of k equal-r columns, Kleinberg–Sawin–Speyer and Pebody give triples of vectors with entries in {0,…,r}, coordinatewise sum r on each diagonal triple, no other triple with that coordinatewise sum, and at least Γ_(r+1)^k exp(−O_b(√k+log(2+k))) triples. The construction has true coordinatewise integer sum r, as used in its Lemmas 8 and 9, as well as modular uniqueness. This works for composite alphabet sizes. The r=0 collection is a single all-zero triple. Padding a bounded number of columns with one chosen split of r is harmless. Take the Cartesian product of the two matchings on the switch and no-switch columns. The product remains a matching. In case the total digit weights are not already constant in each role, retain the largest common class of (ΣU,ΣV,ΣW), losing at most (bL+1)³. Each matched triple has combined weight Σr_j, so now every mixed triple does too.

Apply the inverse column transformations and pack each of the three vectors into an ordinary base-b integer x_i,y_i,z_i in [0,N). The diagonal additions have the prescribed carry word. Suppose some off-diagonal x_i+y_j=z_k modulo N. Its actual carries c'_j might initially appear to differ. Put e_j=c'_j−c_j and w_j=1−2c_j, with e_(−1)=0 and w_L=0. Summing the difference of transformed column totals from their targets gives the exact identity

    Σ_l (U_i(l)+V_j(l)+W_k(l)−r_l) = Σ_l (b w_l−w_(l+1))e_l.

The left side is zero by the constant digit weights. Each nonzero e_j has the sign of w_j, and its coefficient has the same sign and magnitude at least b−1. Thus the word agrees throughout, including its last bit. Every column is now an exact simplex equality, forcing i=j=k. More generally a mixed total-weight surplus S allows at most S/(b−1) changed carries. This integer check avoids introducing spread-out radices between columns.

## Embedding the matching into one B₃ row

Replace the first two low labels by X_i=10N+x_i and Y_i=40N+y_i, and put Z_i=X_i+Y_i. Their ranges are disjoint. In the full list of positive labels the only possible Schur equations have types X+Y=Z, and the modular guard has just proved these occur precisely on a single matched path. All labels are distinct, including across roles.

For M retained paths choose M nonnegative B₃ tags t_i, for example powers of four. Put three physical sites at 200N t_i plus 0,X_i,Z_i. In a three-sum equality the small-offset sums are in [0,156N), so the tag sums agree. The tag multisets coincide. Cancel identical physical sites, then pair remaining sites within each tag across the equality. The resulting zero sum of at most three signed within-path labels cannot have one term. Two terms would need the same edge in opposite directions. Three would have to form the directed triangle of one path, since the only positive Schur solutions are X_i+Y_i=Z_i. Either possibility would leave a common physical site on the two sides before cancellation. Thus no terms remain and the row is B₃. Different tag blocks are separated by more than 100N, so the marked triples are consecutive in the full ordering. If a polynomial diameter is desired, use moment-curve B₃ tags of diameter O(M³), giving diameter O(NM³). This construction has no global cubic-price conclusion.

[CarryWordGuard.lean](CarryWordGuard.lean) proves the nonnegative guard and the zero-surplus rigidity for arbitrary carry lists. [Native receipt](receipts/CarryWordGuard.verified.json). The [finite replay](checks/check_carry_word_guard.py) exhausts 5,376 pairs of actual and intended words, checks the sharper factor b−1, directly verifies the absence of mixed cyclic matches, and enumerates all repeated and distinct three-sums of seven true integer rows. [Finite counts](receipts/carry-word-guard-checks.json).

The external construction is Theorem 13 of [Kleinberg, Sawin and Speyer, The growth rate of tri-colored sum-free sets](https://discreteanalysisjournal.com/article/3734-the-growth-rate-of-tri-colored-sum-free-sets), with [Pebody's marginal theorem](https://discreteanalysisjournal.com/article/3733-proof-of-a-conjecture-of-kleinberg-sawin-speyer). The carry-word bounds and the B₃ realization above are deductions on paper; the unrestricted Erdős 41 conclusion remains open.
