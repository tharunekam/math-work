# Erdős 104: an estimate for configurations covered by few lines

Status: ordinary mathematical argument, using a published incidence theorem. This entire result has **not** been formalized in Lean. “Few” is a substantive hypothesis; the unrestricted conjecture is not proved. No claim of priority.

Let U(P) be the number of unit circles incident with at least three distinct points of the finite planar set P. There is an absolute C such that whenever |P|=n≥1 and P lies on k lines, 1≤k≤n,
    
    U(P) ≤ C k^(9/7) n^(12/7).

Thus k=o(n^(2/9)) suffices for U(P)=o(n²). More generally, if all but r points have that support, add r(n−1) to the right side. In particular, deleting o(n) arbitrary points does not change this sufficient condition. At density U(P)≥εn², every k-line cover leaving at most εn/2 uncovered requires k≥c ε^(7/9) n^(2/9). This is a necessary dispersion condition on a putative counterexample, not a contradiction.

## Reduce to triples of supporting lines

Give each point one line label, also at line intersections. Fix three groups of points on prescribed real lines, each group having at most B elements. We show O(B^(12/7)) ordered triples of **distinct, noncollinear** points, one from each group, with unit circumradius. The absolute constant is independent of the three supporting lines, including when two coincide. If all coincide the count is zero. Each noncollinear triple determines one circle and every rich circle supplies at least one triple.

Write line i as P_i(z_i)=p_i+z_i d_i with real orthonormal tangent d_i and normal n_i. Work over the complex numbers in the algebraic argument, using the bilinear extension of the real dot product. Unit means v·v=1. For fixed center c the two contact coordinates are

    z_i=(c−p_i)·d_i ± sqrt(D_i(c)),    D_i(c)=1−((c−p_i)·n_i)².

For distinct supporting lines these radicals are independent modulo squares in C(c_x,c_y). To see this, choose one direction class in any nonempty subset of lines, orient its normals the same way, and choose its smallest signed offset b. The linear factor at offset b−1 has odd order in the product: no other direction gives the same factor, and within this class no offset b−2 was selected. Hence the degree-2^s multiquadratic cover (s distinct supports) is irreducible. The coordinate ring, free over the center plane on squarefree radical monomials by the monic equations, embeds in that field. If a support occurs twice, distinct contacts require the two *opposite* signs of its one radical. These choices still lie on a single irreducible cover.

The closure of the relevant coordinate triples is an irreducible surface: the generic three contacts are distinct, no three distinct points of a smooth unit conic are collinear, and their circumcenter is rationally determined by subtracting pairs of distance equations. This rational inverse recovers the radicals as well. The irreducible defining polynomial H has degree at most six. Indeed, with L_ij=(P_i−P_j)·(P_i−P_j) and Δ=det(P_2−P_1,P_3−P_1), the nonzero degree-at-most-six polynomial L_12 L_23 L_31−4Δ² vanishes on the surface. Its degree-six homogeneous term is nonzero since each leading squared side length is a nonzero polynomial. Thus H divides it. Extraneous diagonal factors in the repeated-line case do not count. More explicit equations are in three-line-center-cover.md; the degree bound is all that is needed here. Any two prescribed distinct contacts determine at most two centers; a center gives at most two possible contacts on the third support. In particular the generic surface is not a cylinder over any pair of contact variables.

## Exhibit a smooth chart where the additive alternative is impossible

Renumber the roles so line 1 occurs just once. Choose one of its offset lines E=L_1+v, with v a unit normal, so a generic c∈E is tangent to L_1 alone. For three distinct supports choose L_1 outermost in a parallel class and v pointing outward; if the two other supports coincide, choose the singleton L_1 and point away from the repeated line when parallel. No other support with direction d_1 equals L_1+2v. In the repeated case E is also not the repeated support itself.

Along E the tangent contact P_1=c−v has parameter x=z_1 and dc/dx=d_1. The other supports have two distinct transverse intersections generically, over C even if there are no real intersections for these particular centers. Discard finitely many centers for which contacts coincide: a fixed intersection of two distinct supports lies on a unit circle with center in E for at most two centers. Neither P_1 nor its antipode c+v lies on another support generically, by our outward choice. For distinct L_2,L_3, choose one P_2, then choose P_3 not its antipode (at most one of its two choices is). For repeated L_2=L_3 use its two distinct intersections; they are antipodal only if c lies on that line, which was excluded generically. Therefore the unit vectors r_i=P_i−c are pairwise linearly independent (two dependent unit vectors are equal or opposite). Write A_i=r_i·d_i. At this point A_1=0 and A_2 A_3≠0.

Use x=z_1 and h=z_3 as local chart coordinates. Holding fixed the first and third contact equations, the center c=c(x,h) is analytic by the implicit function theorem because r_1,r_3 are independent. The second contact coordinate z_2=f(x,h) is then analytic since A_2≠0. Differentiate r_i·r_i=1:

    r_i·dc = A_i dz_i.

Writing r_2=α r_1+β r_3 gives A_2 f_x=α A_1 and A_2 f_h=β A_3, with αβ≠0. Thus near the chosen point R=f_x/f_h=K A_1, where K=α/(β A_3) is regular and nonzero. At the point, c_x=0: its dot products with r_1,r_3 at fixed h are both zero. Consequently (A_1)_x=d_1·d_1=1. Along the tangent branch, h=γ(x) and

    γ'(x)=(r_3·d_1)/A_3 ≠ 0,

since r_3 is not parallel to r_1, a normal to d_1. Differentiating A_1(x,γ(x))=0 gives (A_1)_h=−1/γ'. At the tangent point R=0, R_x=K and R_h=−K/γ'; hence

    (R R_xh − R_x R_h) = K²/γ' ≠ 0.

This computation uses one deliberately chosen branch. On another choice P_2,P_3 can be antipodal; assuming the displayed nonvanishing for all branches would be incorrect. One branch suffices by irreducibility. At a noncollinear triple the inverse by the circumcenter is regular; the displayed chart is a smooth chart of the actual image surface.

If a generic additive chart φ_1(x)+φ_2(f(x,h))+φ_3(h)=0 existed, differentiating would make R=φ_1'(x)/φ_3'(h). Whenever the local inverses exist these derivatives are nonzero. The identity R R_xh−R_x R_h=0 would then hold on a nonempty open set. The expression is rational on the irreducible surface: implicit differentiation in x,h computes the derivatives in its function field (equivalently, differentiate H=0 on H_z2≠0). An identity on that open set holds throughout the function field, contradicting the nonsingular evaluation above. A complex tangent witness is permissible: the structural alternative of the incidence theorem concerns the complex algebraic surface, and the count is for real parameter sets.

## Apply the uniform incidence bound and count groups

Solymosi–Zahl, *Improved Elekes–Szabó type estimates using proximity*, Theorem 1.4 (https://arxiv.org/pdf/2211.13294), gives O((|A||B||C|)^(4/7)+|B| |C|^(1/2)) for ordered set sizes |A|≤|B|≤|C| when an irreducible surface is neither a cylinder nor of the additive type. The constant depends only on its degree. See also the precise local coordinate form in Raz–Sharir–de Zeeuw, Theorem 1.1(ii) (https://arxiv.org/pdf/1504.05012). Equal padding or permuting coordinates gives O(B^(12/7)) per group triple. The partial-envelope approach of Elekes–Simonovits–Szabó, Theorem 14 (https://users.renyi.hu/~miki/ElekesSimSzabowww.pdf), is relevant earlier work on the same general obstruction; we make no novelty claim.

For k support lines, split each assigned point set into blocks of size at most B=ceil(n/k). There are at most n/B+k ≤2k blocks in total and B≤2n/k. Sum over ordered block triples (including repeated blocks). This proves the asserted absolute bound. For r uncovered points, each can destroy at most n−1 qualifying circles upon deletion: any such circle through p uses two other points, and each pair p,q lies on at most two unit circles. Union bound over the deleted points. The latter argument is the subject of PointDeletionStability.lean; consult its current dated receipt before describing its verification status.

Remaining gap: an arbitrary set of n planar points need not admit a cover by o(n^(2/9)) lines, even after deleting o(n) points. No theorem here forces such a cover from many rich circles, and an absence of such a cover alone does not prove sparsity. Published incidence estimates are used as external mathematical results only, never as Lean axioms.
