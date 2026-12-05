# An étale curve for the negative Frobenius ground restriction

Let K=GF(2^m), L=GF(2^(2m)), q=2^m. Normalize a permutation exponent d by d≡1 (mod q+1). The CRT specifies one exponent for each ground residue. The following statements include the compositional inverses, since exchanging the two coordinates of the graph of a permutation preserves differential uniformity.

* For every even m≥2, ground residue −4 gives differential uniformity four exactly when m=2.
* For m≡2 (mod 4), ground residue −16 gives differential uniformity four exactly when m=2. For 8|m it has uniformity at least ten.

The assertions here concern the specified simultaneous residues. The unrestricted A401119 conjecture includes many other powers. These are mathematical proofs with independently replayable exact arithmetic. This packet does not claim a Lean kernel receipt for the curve theorem.

## From the actual derivative to a cover of the line

Take m=2p with p odd, fix C=ω in GF(4), where ω²+ω=1, and put D=4 or 16. The absolute binary trace of C in K equals one. The following geometric analysis works over the algebraic closure of GF(4). Put

    λ=t+t^D,    X²+λX+C=0,    s=t²+t,    V=X²+X+C=(1+λ)X,
    J=1+s/V,    A=s^(2D) X² J^(D+1).

For a finite nonzero A each K-point determines one ordered original input. The involution (t,X)↦(t+1,X) exchanges the two inputs in a pair. Indeed choose P²=1/A, take any U with U²+U=C in L, and set Y=PU. Then

    W=t^D X/(t+1),    T=(t^D+1)X/t,
    x²=(U+T)/(W+T),    y²=Y.

The square roots are unique. The calculation in ../quintic/independent/QUARTIC-NORM-PARAMETERS.md gives (x+1)^d+x^d=y. Conversely the pair of ordered norms n=N(x), n'=N(x+1) recovers t=n'/(n+n'), then W and X. Thus three points modulo the involution give at least six different original inputs. All denominators in these formulas are nonzero above G_m, as the divisor calculation below also shows.

## Degree, genus and ramification

Put z=X/λ+√C/λ. The function field is the Artin–Schreier extension z²+z=√C/λ of the t-line. Its D simple poles give geometric irreducibility and genus g=D−1 by the Artin–Schreier different formula. Over the X-line, t^D+t=X+C/X defines a finite étale cover over X≠0,∞. The map has degree D: at a point over infinity the simple pole on the right forces the ramification index to be divisible by D, and the polynomial equation bounds that index by D. The same reasoning applies at zero. There is one point over each, with v(t)=−1 and v(X)=−D or D, respectively.

At X=∞, V has order −2D and J is a unit, giving pole order 6D for A. At X=0, V is a unit and J has order −2, giving pole order 4D+2. The two distinct finite roots of X²+X+C=0 each have D unramified lifts with λ=1. As s≠0 there and V has a simple zero, these points give poles of order D+1. There are no other poles. The degree of A is therefore

    d₀ = 2D(D+1) + 6D + 4D+2 = 2D²+12D+2.

Above G_m all factors X,s,J,V are finite and nonzero. Differentiating with X as local parameter gives dt/dX=λ/X and dV/dX=1. Hence
     
    dJ/dX = [λ(1+λ)+s]/V² = s^D/V²,      dA/A = dJ/J.

This is nonzero at every point over G_m. Thus the map to G_m is finite étale. In particular the ordered triple fibre product is finite étale there. Delete the loci where two coordinate points agree or differ by the involution. These coincidences are both open and closed (sections of a separated étale map), so the remaining geometric components are still finite étale and surjective over G_m.

## Descending a component to GF(4)

At the specialization A=ω, reduce the equation
     
    A V^(D+1) + s^(2D) X²(V+s)^(D+1) = 0

modulo X²+λX+C. Write the remainder as a(t)+b(t)X. The t-coordinates satisfy a²+λab+Cb²=0. Once t is in a splitting field, its X-coordinates require at most one additional quadratic extension. The distinct-degree factorization over GF(4) is as follows, with multiplicities written as counts of irreducible factors.

| D | degree | factor degrees and counts | extension degree splitting every point |
|---|---:|---|---:|
| 4 | 82 | 3 (2), 4 (1), 12 (2), 16 (1), 32 (1) | 192 |
| 16 | 706 | 3 (2), 6 (2), 688 (1) | 4128 |

The factor degrees, with their counts, sum to d₀ in both rows. The replay implements polynomial norms, Euclidean division, and gcd with powers of Frobenius. In particular all geometric points above this target are rational over GF(4^e) for the indicated e. Every geometric triple component meets this fibre. A rational smooth point belongs to a unique such component, so every component is fixed by the e-th Frobenius.

For both D the m=10 row in finite-points.json gives at least three distinct involution classes above a single nonzero A in GF(4^5), with C a root of z²+z+1. Embed that coefficient field by sending ω to the displayed C. Choose the component through this triple. Its Frobenius orbit length divides both 5 and e. They are coprime. This component is therefore geometrically irreducible over GF(4).

## The point bound and the finite completion

Let d₀=d for this paragraph. The first two projections generate a compositum of genus at most g₂=2dg+(d−1)². Adding the third, the degrees over this compositum and the third single-coordinate field are at most d and d², respectively. The Castelnuovo–Severi inequality bounds the genus of the projective normalization by

    g₃ ≤ d g₂ + d²g + (d−1)(d²−1).

These inequalities also cover coincident coordinate function fields. The degree to the A-line is at most d³. Deleting at most 2d³ geometric points above zero and infinity leaves at least

    4^p+1 − 2g₃·2^p − 2d³

rational points on the selected separated-triple component by Hasse–Weil. This number is positive for p≥23 when D=4 (g₃≤1,143,081), and for p≥31 when D=16 (g₃≤724,725,945). The lower bounds increase thereafter. For every remaining odd p≥3, finite-points.json supplies explicit coordinates and physical.json evaluates the original power on at least six distinct original inputs. At p=1 both residues equal −1 modulo q−1, the normalized inverse orbit with uniformity four.

If 4 divides m then 5 divides gcd(−4−1,q−1). If 8 divides m then 17 divides gcd(−16−1,q−1). The norm-kernel lower bound of ../THEOREM.md gives uniformity at least ten in each indicated case.

## Replay

Run `node check.mjs` in this directory. This independently checks the irreducible field polynomials, trace of C, rational points, separation, original exponent and every supplied derivative value. It also reruns the special fibre norm factorizations. The native search uses the roots of the same specialization polynomial rather than a birthday search. It intersects a specialization with t^(2^m)−t, splits the resulting linear factors with trace polynomials, and reads X from the linear remainder. Build by `g++ -O3 -mpclmul -msse2 -std=c++17 search.cpp -o search` on an x86 processor with carryless multiplication. The four arguments are j (D=4^j), m, the low word of the binary modulus and the first target A. For example `./search 2 58 99 2` reconstructs a degree-116 witness.

The curve facts used are the Artin–Schreier different formula and Castelnuovo's inequality (Henning Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Propositions 3.7.8 and Theorem 3.11.3), and the Hasse–Weil bound for smooth projective curves.
