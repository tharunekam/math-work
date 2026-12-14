# Length-weighted angular capacity of original convex boundary gaps

w57-erdos99-20261205, generation-5 supporting work. Written mathematics, not independently reviewed or kernel-verified. Corrected normalization in Sections 1 and 3 after the native run 49199931071; the unnormalized inequality and the fixed-null-set weak-limit conclusion were unchanged. See BOUNDARY-ANGULAR-QUANTIZATION.md for a new quantitative transport bound. Extends BOUNDARY-GAP-CUBIC-CHARGE.md using DIAMETER-STAR-CUBIC-BUDGET.md. This does not assume a bound on the length of an individual bad gap, a bound on the number of original unit directions, or small boundary excess.

## 1. Unconditional angular length capacity for global optimizers

Let A be an original one-separated global n-point diameter optimizer, D>=1600, K=conv(A), with every original boundary site included in its polygon subdivision. For every boundary segment i let l_i be its length and theta_i its outward normal direction. Define the positive measure M=sum_i l_i delta_(theta_i) on the circle of circumference 2*pi. Collinear subdivisions simply divide the mass of the same atom.

For a union U of j>=1 closed circular arcs (singletons allowed), total angular length a, the following uniform estimate holds:

    M(U) <= (D/2+6 sqrt(D))*a + 5 j^(2/3) D^(2/3).       (1)

Proof. The original global lattice averaging and Oler comparison in DIAMETER-STAR-CUBIC-BUDGET.md gives P<=pi D, P^2-4*pi*area(K)<=2*pi^2 D. Translate to remove the first harmonics of the support function h. The same note proves
    integral (h')^2 <= 4*pi*D/3,
    |h-P/(2*pi)| <= 6 sqrt(D).
In particular h<=D/2+6 sqrt(D). The polygonal support identity M=h+h'' in distributions follows from h''=-h inside the open vertex normal cones and the upward jumps l_i of h' at edge normals. This identity is unaffected by translation.

For s>0, set f(theta)=max(0,1-dist(theta,U)/s), with intrinsic circle distance. The function is periodic Lipschitz, equals 1 on U, has support of length at most a+2js, and |f'|<=1/s a.e., nonzero on a set of length at most 2js. This includes overlapping enlarged arcs and the whole-circle case. Integration by parts (or direct piecewise integration across the finitely many edge normals) and positivity give
    M(U) <= integral f dM
         = integral h f - integral h' f'
         <= (D/2+6 sqrt(D))*(a+2js)
               + sqrt((4*pi*D/3)*(2j/s)).
Take s=(jD)^(-1/3), so the error beyond the a term is
    [1+12/sqrt(D)+sqrt(8*pi/3)] j^(2/3) D^(2/3).
For D>=1600 the bracket is <5 (pi<22/7, sqrt(D)>=40). This proves (1). Open arcs or measurable subsets of these arcs inherit the upper bound using the closed arcs.

In particular, all boundary segments with any prescribed normal direction have aggregate length <=5 D^(2/3), independently of how many collinear original sites subdivide that side. More generally j=o(sqrt(D)) angular windows of total length o(1) can carry only o(D) total original boundary length. This is stronger than a bound on individual long gaps when their directions repeat or cluster.

## 2. Limiting angular distribution of the entire boundary

As D tends to infinity, M/D converges weakly to half angular Lebesgue measure. Indeed (1), for any fixed finite union of open arcs, bounds its limiting mass by a/2 by the open-set weak-limit inequality. Any weak subsequential limit is dominated by half Lebesgue measure: cover compact sets by finite open arc unions of total length arbitrarily close to their angular measure, then use regularity. The mass of every subsequential limit is pi, since P/D<=pi and the same Oler area lower bound and isoperimetric inequality give P/D>=2*pi*sqrt(1/4-O(1/D))->pi. Hence the only possible limit is half Lebesgue measure, and bounded mass on the compact circle implies convergence. For ANY varying subfamily of boundary edges, every weak subsequential limit of its normalized length measure is therefore dominated by half Lebesgue measure, even when gaps have unbounded lengths.

## 3. New conditional obstruction to coherent periodic cores

Use exactly the periodic-core, labeling and island hypotheses of BOUNDARY-GAP-CUBIC-CHARGE.md at eta=1/1000, with J=o(D), including the inherited positive disk surplus gamma=73/10000. Let B denote original boundary segments with l_i>1.001, and define the positive measure
    C_D = (1/D) sum_(i in B) max(0,l_i-l_i^3/(28D)) delta_(theta_i).
This is a submeasure of M/D. The signed cubic estimate in that note and original global optimality yield
    mass(C_D) >= gamma-2*kappa*eta + (1-J)/D,
where kappa=pi/(2 sqrt(3)). Thus every weak limit C of C_D has
    0 <= C <= (1/2) angular Lebesgue measure,
    C(circle) >= gamma-2*kappa*eta > 53/10000.             (2)
In particular any measurable full-mass support of C has angular length strictly greater than 106/10000 radians. The same statements hold for the measure using all bad-gap lengths in place of positive cubic charges.

A finite version: if all but charge R_D of the positive bad-gap charges (unnormalized) have normals lying in j_D arcs of total length a_D, then combining (1) and the signed cubic estimate gives
    gamma-2*kappa*eta+(1-J)/D
       <= (1/2+6/sqrt(D))*a_D + 5*(j_D/sqrt(D))^(2/3) + R_D/D. (3)
Thus there is no unbounded sequence of original global optimizers satisfying the periodic-core hypotheses with J=o(D), j_D=o(sqrt(D)), a_D=o(1), and R_D=o(D). This even permits arbitrarily long gaps and arbitrarily many different directions within the windows. Another sufficient condition for contradiction is that, except for o(D) total positive cubic charge, the bad-gap normals approach a fixed compact angular null set uniformly: any weak limit would be supported on that null set, contrary to (2). A fixed finite direction set is a special case.

The new obstruction uses true global optimality both for the support energy and the disk surplus. It does not follow from a local jammed configuration. When (3) fails, the conditional inequalities cannot all hold for a global optimizer; the cubic comparison itself constructs a smaller-diameter competitor if its upper bound is below the disk-packing lower bound. No original unit triangle is transferred from a replacement configuration. These hypotheses are NOT consequences currently established from the n/19 nonunit matching. The unrestricted Erdős 99 root remains open.

## 4. Next target

Try to control the *length-weighted* bad-gap angular measure from coherent bulk reference labels and original unit-contact boundary skeletons. Counting exceptional sites alone does not suffice: many short bad gaps can carry diffuse length, and long gaps can have large total length despite a sublinear count. Equation (3) identifies an angular charge test rather than assuming a bound on all boundary gaps.
