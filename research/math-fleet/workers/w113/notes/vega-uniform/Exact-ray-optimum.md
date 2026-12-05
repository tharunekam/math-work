# Exact optimal half on the whole five-cycle-to-uniform ray

For the capacities w(t)=(1−t)c+tu from C00-sharp-ray.md, let M(t) be the minimum unordered edge weight of a fractional half. Here c is uniform on the induced cycle (0,5,6,7,8) and u is uniform on all thirteen vertices. The following formula holds for every real t in [0,1]. Every t>0 gives a strictly admissible member of the registered C00 case.

| Parameter interval | Exact minimum M(t) | Take full capacities at | Fill the remaining half mass at |
|---|---|---|---|
| 0 ≤ t ≤ 13/18 | (338−416t+328t²)/16900 | 0, 1, 4, 6, 9, 10, 11 | 7 |
| 13/18 ≤ t ≤ 1 | (260t+40t²)/16900 | 0, 1, 4, 6, 9, 11 | 10 |

In particular M(0)=1/50, M(13/18)=1/81 and M(1)=3/169. The minimum over the entire ray occurs uniquely at t=26/41 and equals 1/82. The two selectors give feasible halves on their full closed intervals and agree in cost at the switch.

## Reduction to finitely many polynomials

Fix t and a feasible half. If two coordinates are strictly between their lower and upper bounds, hold their sum fixed and move in opposite directions. On this line the objective is a quadratic with nonpositive quadratic coefficient. At least one endpoint has no greater objective; moving there makes a coordinate tight. Iteration shows a minimum is attained with all but at most one coordinate either at zero or at full capacity. Thus it suffices to examine a pivot and a subset F of the twelve remaining vertices. This reasoning also covers t=0, where some capacities vanish.

In units of 1/130 a capacity is 26−16t on the distinguished cycle and 10t elsewhere. A half has 65 units. For a given F and pivot z the pivot amount is 65 minus the sum over F. Its two capacity bounds give two affine inequalities, so this policy applies on a closed interval with rational endpoints, possibly empty. Its unordered cost is a quadratic polynomial with integer coefficients divided by 16900. The program builds the quadratic by summing the original unordered edges among F and multiplying the pivot amount by the total selected capacity of its neighbors in F.

## Exhaustive exact lower bound

The 13·2¹²=53,248 policies yield 24,458 nonempty feasible intervals and 1,597 distinct pairs of interval and cost polynomial. For each feasible interval the verifier intersects it with both proposed pieces. It compares the candidate cost against the displayed polynomial on the entire intersection. A quadratic attains its minimum at an interval endpoint or, if its leading coefficient is positive, at its stationary point when that point is interior. All these evaluations use exact fractions.

The run made 22,370 closed-interval comparisons on the first piece and 20,918 on the second. It also checked 59 and 93 interior stationary points, respectively. The minimum difference was nonnegative for every candidate. The two attaining policies above were independently required to have exactly the displayed coefficients and to be feasible across their entire claimed intervals.

Run `python c00_ray_optimum.py` to reproduce the certificate, including the digest of every candidate record, in fixed order. The full rational-arithmetic output is stored in c00-ray-exact-optimum.json. The independent C5Polynomial.lean proof addresses the sharp endpoint at t=0; the table’s exhaustive continuous-parameter check is currently a Python certificate.

## Independent integer Bernstein certificate

A second verifier enumerates each pivot first, then its 4,096 possible full sets. It evaluates the original full and pivot edge sums at −1, 0 and 1 and reconstructs each quadratic by interpolation. The value −1 serves only as a polynomial evaluation. The 53,248 resulting policy records match the first proof’s SHA-256 byte-for-byte.

On an overlap [l,r], let q be the candidate polynomial minus the claimed optimal one. The lower bound follows from three coefficients: q(l), q(r), and 2a+b(l+r)+2clr for q(t)=a+bt+ct². All three are nonnegative on all 2,594 distinct overlaps. Only 11 mixed coefficients vanish. Thus no square-root or derivative calculation is needed in the second proof. For l<t<r the identity is

    (r−l)²q(t) = (r−t)²q(l) + (r−t)(t−l)(2a+b(l+r)+2clr) + (t−l)²q(r).

The endpoint checks cover l=r. Run `python ray_bernstein.py` to regenerate the complete 116,690-byte integer table. Its SHA-256 is `9f862e442344004407c0769f8ecdfe681ca3d3fd926c25eae093fd5e555524dc`. The accompanying RayBernstein.lean states the interval soundness lemma over the reals.

The bootstrap Lean kernel independently recomputed all three signed coefficients and checked the claimed interval and side of the switch for all 2,594 rows. The declarations VegaRayControls.all_controls and VegaRayControls.row_count both have empty axiom lists. The generator preserves the table above exactly and adds 4,096 to both the endpoint and target coefficients, which cancels in every evaluation. Native compiler exit was zero on Lean 4.33.1. This receipt establishes the table arithmetic. The assignment of every graph endpoint to these rows is separately recorded by the two exhaustive enumerations.
