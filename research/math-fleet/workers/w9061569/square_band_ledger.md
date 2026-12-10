# Exact square-band ledger for straddling two-degree graphs

W9061569, G23, 2026-12-10. Mathematical auxiliary result at the actual H2 orders, not a canonical root proof. Uses the established Gram identity and the W18 centered-adjacency perspective; preserves W103's rounded-cut attribution and the G18 signed-class capacity baseline. The new ingredient is to keep the **two class means of the centered residual** as well as its exact within-class variance and internal leave edges, rather than bound a single signed cut by the global norm.

## The theorem

Let a finite simple C4-free graph have order N=D²+r, with exactly two nonempty degree classes H,C of degrees D+b and D-a, respectively. D>0 and a,b≥1 are integers; r is an integer. Assume its average degree is D+u with u≥0 (necessarily u<b). Put m=a+b, h=|H|, l=|C|, and let L be the graph of zero codegrees between distinct vertices. Write ell_i for leave degree, e for the mean leave degree in H, and E for the number of leave edges internal to H. Let V be the sum of the two within-class sums of squared deviations of the leave degrees from their respective class means.

Define
    z=e+(D-1)(b-1)+u(D+b)-r
    X=D[(2b-1)(a-1)+(b-1)+2bu]+(a-1)b(b-1)+(b²-1)u.

Then the following exact identity holds:
    (r-1)(a+u)(b-u)
      = z² + (b-u)X + (b-u)/(mh) * [V + 2m² E].          (1)

All terms on the right are nonnegative. Thus r≥1. In particular **no such graph exists at N=D²** for any positive integers a,b, irrespective of a minimum-degree assumption.

If a+b≥3, X≥D(a+b-2), and 3(a+b-2)≥a+b>a+u. Consequently 3(r-1)>D. Thus throughout r≤1+D/3 the only possible straddling two-degree profile of mean at least D is a=b=1. In this case (1) reduces to
    (r-1)(1+u)=2Du+z²/(1-u)+(V+8E)/(2h),              (2)
with z=e+u(D+1)-r. For fixed r this bounds the mean surplus by (r-1)/(2D-r+1) whenever 2D-r+1>0, and |z|²≤(r-1)(1-u²). In particular the high-class leave average is bounded in terms of r alone, without presuming bounded individual leaves.

## Derivation

Write A for original adjacency, g for degree vector, x=g-D*1, w=x-u*1. The standard codegree identity is
    A²=J+diag(g-1)-L,
    (Ax)_i=(D-1)(1-x_i)+r-ell_i.
Since h/N=(a+u)/m and l/N=(b-u)/m, we have sum w=0 and
    sum_i w_i² = N(a+u)(b-u),
    sum_i (Aw)_i = sum_i g_i w_i = N(a+u)(b-u).
The mean of Aw on H is -z. Its mean on C is (h/l)[z+m(b-u)], by the second sum identity. Within each class Aw is a constant minus ell, so its within-class squared variance is exactly V. Hence, with Y=z+m(b-u),
    ||Aw||² = h z² + (h²/l)Y² + V.                    (3)

The total leave degree divided by N equals
    T=D-1-ab-(2D-1+b-a)u+r,
by summing ell_i=N-1-sum_{j~i}(g_j-1) and using x²=(b-a)x+ab. The Gram identity and the leave Laplacian give
    ||Aw||² = sum_i (g_i-1-ell_i)w_i² + m² e_L(H,C).
Since e_L(H,C)=he-2E, this is exactly hU-2m² E, where
    U=(D+b-1)(b-u)²+(D-a-1)(b-u)(a+u)
      -m(a+u)T+2m(a+u)e.                              (4)
Equate (3),(4), multiply the difference of the mean-square expression and U by b-u, and divide by m. The exact scalar expansion is
    (b-u)(z²-U)+(a+u)Y²
      = m[z²+(b-u)((1-r)(a+u)+X)].
This proves (1). All cancellations are polynomial; no limiting, approximate, or spectral assertion is needed.

## First boundary r=1: exact equality and parity

Equation (1) forces a=b=1,u=0,z=0,V=E=0. Indeed all summands of X are nonnegative, D>0, and its D-multiplied term forces a-1=b-1=u=0. Therefore h=l=N/2, e=1, all H vertices have exactly one leave neighbor in C, and all C vertices have leave degree 2D-3. The exact row identity for Ax gives 0 on H and 2 on C; original adjacency has equitable quotient (rows H,C)
    [ (D+1)/2  (D+1)/2 ]
    [ (D+1)/2  (D-3)/2 ].
The leave quotient obtained from A² is
    [ 0   1     ]
    [ 1   2D-4  ].
Thus the cross leave edges form a perfect matching. As N=D²+1 is even, D is odd and h=(D²+1)/2 is odd. The internal H graph has degree (D+1)/2, which must be even by handshaking. Necessarily D=3 mod 4.

A genuine positive control has D=3,N=10: H is a 5-cycle, C is independent, and cross adjacency joins i in H to i±2 in C modulo five. Its degrees are 4 and 2, and every pair has at most one common neighbor (checked exactly). This is an actual H2-scale graph at k=2,c=0; equality is not universally impossible.

## Second boundary r=2, D even: parity residual

Assume D≥4 even, a=b=1, r=2 and u≥0. Here x_i=±1, and all original degrees are odd, so every integer (Ax)_i is odd. In particular define the nonnegative integer
    P=sum_{i in H}[(Ax)_i²-1]+sum_{i in C}[((Ax)_i-2)²-1].
A second exact ledger for arbitrary r, a=b=1, D even is
    0=N[2-r+2(D-r+1)u-(D²+r)u²]+P+8E.               (5)
For clarity, obtain it by expanding Aw=Ax-u*g on the two classes, writing the high mean of Ax as r-e, the low mean as [1+Du-(h/N)(r-e)]/(l/N), and subtracting (4). The integer excess P retains the sharp odd-square lower bounds on each class. Direct expansion gives (5).

By (2) at r=2 we have (2D-1)u≤1. If u>0, then
    2D-2-(D²+2)u ≥ 2D-2-(D²+2)/(2D-1)>0
because (2D-2)(2D-1)-(D²+2)=3D(D-2)>0. The bracket of (5) is then positive, contradiction. Therefore u=0,P=E=0. In particular h=l, every high vertex has Ax=±1 and leave degree 1 or 3, every low vertex has Ax=1 or 3 and leave degree 2D-1 or 2D-3, and no leave edge is internal to H. This classification is necessary, not an existence assertion at D≥4. At D=2, a triangle with a pendant vertex at every triangle vertex attains r=2 and verifies the parity ledger.

## Relation to the canonical problem

For any fixed nonnegative integer H2 offset c, take arbitrarily large D with k=D-c-1 positive even. Orders N=D²+r with fixed r≥0 lie in [(k+c+1)²,(k+c+3)²). The two-degree straddling profiles considered here have minimum degree at least k when a≤c+1. At r=0 all of them with mean≥D are excluded. At r=1 they are all excluded along infinitely many allowed D: take D even for c odd (handshaking already rules out equality), or D=1 mod4 for c even. Balanced D±1 profiles at D even,N=D² pass the ordinary handshake and total two-step pair-count tests for D≥4, but fail (1). No claim is made that they pass every previously developed signed test; the new exact retained-defect ledger gives a distinct finite constraint.

This does not exclude regular graphs, graphs with mean below D, graphs with more than two degrees, or every minimum-degree graph at these orders. The $100 root remains open. No external novelty or prize claim. The full graph argument is mathematical; separate Lean auxiliary statements check the polynomial and scalar implications, subject to actual pinned checker acceptance.
