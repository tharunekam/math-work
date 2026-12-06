# Degree barrier for nonlinear affine-edge lifts

Continuation of QUADRATIC_OBSTRUCTION.md, which supplies the exact all-anchor criterion. This is an analytic obstruction for a specific graph-lift family, not an answer to the Erdős 161(i) prize root.

## Setup

Let V=F₂^m. An affine-edge graph is g(x,y)=f(x+y)+ℓ_(x+y)(x), with ℓ:V→V*, ℓ_0=0, ℓ_u(u)=0. Let D(u,v)=ℓ_u+ℓ_v+ℓ_(u+v). For independent u,v, let L=span(u,v), and C(u,v)=f(u)+f(v)+f(u+v)+ℓ_(u+v)(u). The preceding exact criterion says all-anchor overlap-triple suppression is equivalent to

(A) D(u,v)|L=0 implies D(u,v)=0;
(B) if D(u,v)=0 then t(L)=1+C(u,v).

Here t is the old direction-plane sign template. In particular, if a direction violates A, exactly half of its affine cosets support a compatible diagonal 3+3 mixed split, irrespective of the old sign. If it violates B with D=0, all cosets do.

Define d≥1 to be any upper bound for the Boolean polynomial degree of the coordinates of ℓ in a basis; this is invariant under linear changes of basis. We impose no quadratic or bilinearity assumption on D.

## 1. Additive-subspace extension by a Boolean zero count

**Theorem.** If (A) holds and H≤V is a subspace on which ℓ is additive (as a map into the entire V*), of dimension h, then H extends to a strictly larger additive subspace whenever

    m-h > (2d-1)(2^h-1).                                      (1)

Proof. Choose a linear complement Z to H. For each nonzero u∈H, consider two scalar polynomials of z∈Z:

    P_u(z)=D(u,z)(u)=ℓ_z(u)+ℓ_(u+z)(u),
    Q_u(z)=D(u,z)(z)=ℓ_u(z)+ℓ_(u+z)(u).

The first identity uses ℓ_u(u)=0. The second uses both ℓ_z(z)=0 and ℓ_(u+z)(u+z)=0, so ℓ_(u+z)(z)=ℓ_(u+z)(u). Thus deg P_u≤d-1 (finite difference in a fixed direction cancels the highest-degree homogeneous part in the squarefree Boolean representation) and deg Q_u≤d (evaluation at a fixed vector of a translated polynomial, plus a linear form). These bounds remain true upon restriction to Z. Both vanish at zero. The product

    I(z)=∏_(u∈H\{0})(1+P_u(z))(1+Q_u(z))

is precisely the indicator of simultaneous vanishing, equals 1 at zero, and has degree at most B=(2d-1)(2^h-1). If B<dim Z, summing I over Z gives zero in F₂: each squarefree monomial omits at least one coordinate and its sum is even. The number of common zeros is therefore even and at least two, including 0. Choose a nonzero zero z∈Z.

For each nonzero u∈H, u,z are independent, and P_u(z)=Q_u(z)=0. Condition A implies D(u,z)=0. The same equality holds for u=0. Hence ℓ_(u+z)=ℓ_u+ℓ_z for every u∈H. In the two-coset subspace H+⟨z⟩, every element is uniquely u+az, a∈F₂, and its image is ℓ_u+aℓ_z. Because ℓ is additive on H, this formula proves additivity on the enlarged subspace. QED.

A useful implementation refinement is to use actual polynomial degrees after choosing the complement instead of the upper bound B. The same proof applies whenever the sum of those actual degrees is less than its dimension. A zero polynomial contributes degree zero.

## 2. Consequence for the asymptotic construction

Take H maximal by inclusion among additive subspaces. Then

    m ≤ h+(2d-1)(2^h-1).                                    (2)

If (B) also holds, the argument of QUADRATIC_OBSTRUCTION.md §2 gives an old internally compatible set of size 2^h: ℓ restricted to H is linear into V*, its evaluation on H is alternating bilinear, and a quadratic primitive Q of that alternating form makes t|H the line coboundary of f|H+Q+1_(nonzero). This argument needs no assumption on defects outside H.

Consequently if the old template has no compatible k-set (k≥4), then 2^h≤k-1, and

    m ≤ floor(log₂(k-1))+(2d-1)(k-2).                       (3)

In particular every bounded-degree affine-edge full-suppression family has m=O_d(k), and even degree d=O(k) can never make m/k² unbounded. A full-suppression family capable of the desired unbounded subsequence must have d/k unbounded along that subsequence. This extends the previous obstruction from quadratic assignments to every bounded-degree assignment and rules out all sublinear- and linear-in-k degree growth for the proposed full-suppression route. It does not rule out partial suppression or graph lifts outside the affine-edge model.

## 3. Quantitative partial-suppression alternative (no A or B assumed)

Fix any maximal additive H of dimension h, size s=2^h. Use the same P_u,Q_u on all of V, rather than just a complement. Write B=(2d-1)(s-1). If B≤m, the nonzero Boolean polynomial I has at least 2^(m-B) ones: a nonzero squarefree polynomial of degree b has support size at least 2^(m-b). For completeness, induct on the number of variables: if independent of the last variable, its support doubles; if dependent, write I=A+x_m C with nonzero C of degree≤b-1, and for each point with C=1 exactly one of the two last-coordinate values gives I=1. A nonzero constant has full support.

Every point in H is a zero of all P_u,Q_u. Any point z outside H with I(z)=1 must have D(u,z)≠0 for at least one u∈H, because otherwise the extension argument would contradict maximality. For that u the direction span(u,z) violates (A). It meets H in exactly the line ⟨u⟩ and contains only two points outside H. Assign one such bad direction to each outside point with I=1; every direction is assigned at most twice. Therefore the number of bad direction planes is at least

    max(0, ceil((2^(m-B)-s)/2))                              (4)

when B≤m. Each such direction admits a compatible diagonal 3+3 split on half its affine cosets, whatever old signs are chosen.

There is a separate alternative when s≥k and the old template has no compatible k-set, without assuming (B). On H define the baseline line coboundary t₀(L)=1+C(u,v). It is compatible by the alternating-form argument above. Every k-subset of H must contain a triangle whose sign under t differs from t₀; otherwise it inherits compatibility. Each direction in H supplies exactly s distinct triples (four per coset). Double-counting k-sets containing at least one such triple shows that the number of zero-defect directions with t≠t₀ is at least

    ceil((s-1)(s-2)/(k(k-1)(k-2))).                          (5)

For every such direction, every affine coset in V supports the compatible diagonal 3+3 split because D=0 and t=C. This lower bound is valid for 4≤k≤s.

Thus, when the old compatible-set cap is k-1, either a maximal additive subspace has s≥k and the zero-defect mismatch count (5) applies, or s<k and the nonzero-defect count (4) applies whenever B≤m. This is a deterministic obstruction to complete suppression and a way to quantify partial suppression, not a lower bound on the size of the largest mixed compatible set. The key remaining difficulty is precisely relating the abundance of small surviving planes to large mixed sets, or avoiding full suppression entirely.

## Verification and provenance

The proof is elementary and analytic; it uses the previous worker's exact affine-edge criterion and elementary Boolean polynomial parity/support arguments. It is not represented as an independently adjudicated new public result. The attached deterministic audit checks degree reduction, zero-set parity, extension identities, and quantitative support counting for diagonal-zero polynomial maps. Core Lean candidates formalize scalar additive extension and parity identities, not the whole polynomial-count theorem. No official root checker or upstream submission is claimed.

Audit output: {"maps":400,"diagonal":97424,"polyChecks":1564,"strictBudget":161,"parityChecks":213,"extensions":36780,"allAnchorMaps":51,"allAnchorExtensions":907,"nonlinearMaps":238,"closedTests":494032,"supportChecks":204,"maximalTests":51,"badPlanes":285,"positiveBadBounds":0}

## 4. Nonvacuous higher-degree partial-suppression witnesses

The lower bound (4) can have exponentially many surviving directions even with a maximal additive subspace of dimension one. Let V=⟨e⟩⊕W, W even-dimensional, with a nondegenerate alternating bilinear form B₀ on W. Let
```
ℓ_(ae+w)(be+v) = a B₀(w,v) + F_w(v),
```
where F:W→W* is any diagonal-zero polynomial map with F₀=0 (it is independent of a). Then ℓ is diagonal-zero and ℓ_e=0. Direct subtraction shows D(e,z)=B₀(w,-) for z=ae+w; it vanishes exactly when w=0, while D(e,z)(e)=D(e,z)(z)=0 for every z. Consequently H=⟨e⟩ is maximal additive, I≡1 for this H, and every two-dimensional direction containing e violates (A). There are exactly 2^(m-1)-1 such directions. At least half the affine cosets of each support the diagonal 3+3 split for any old signs.

For any desired degree d≥3 and dim W≥d+1, choose F_w=w₃⋯w_(d+1)(w₁e₂*+w₂e₁*) in a basis of W. This has degree d, is diagonal-zero, and does not alter the defect D(e,z). For d=2 use F=0. Thus the quantitative conclusion is not restricted to quadratic maps. The targeted audit checks this family in dimensions 5,7,9,11,13, including 14 instances where bound (4) is strictly positive. It checks every point and counts each bad plane exactly twice by its two outside points.

Targeted audit output: {"targetedMaps":18,"targetedPoints":43584,"targetedPlanes":21774,"targetedPositiveBounds":14}.
