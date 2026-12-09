# One-sided rectangular rank compression and sharp Gibbs gain

Pinned inputs: W163 generation 22 checkpoint 75f8656b88d9940ee02ac8e616f088ff46614180 and cross-contraction handoff 50aa8a09bafac501da76435db29a622abcc087da. Generation 23 reacquired via guarded operations CAS dce237b607db7205a6b530e22ec18bd9260e1b2f. The following is analytic research, not a resolution of the Erdős 161(i) root.

## 1. One-sided rank-pair inequality

Let X,Y be finite-dimensional spaces, and A,M:X→Y* be rectangular matrices representing bilinear forms on X×Y. Let q=rank M, a=rank A, b=rank(A+M), u=rank(A|ker M), v=rank(A^*|ker M^*). Each of u,v is unchanged by replacing A by A+M. Then
    u,v≤min(a,b), |a−b|≤q, and u+v≤a+b−q.                 (1)
The last inequality is exactly the image-sum/image-intersection argument in the pinned cross-contraction handoff: im A+im(A+M)=im A+im M has dimension q+v; the image intersection contains A(ker M), of dimension u. This works in every field.

Restricting X to ker M or Y to ker M^* separately costs q vertex dimensions and annihilates M. Crucially it is unnecessary to delete both sides to gain rank entropy.

## 2. Sharp one-sided Gibbs inequality

Fix β>0; use weights w(k)=2^(−βk), and let Z be their average over any uniform affine scalar family A_λ=T+L(λ), λ in a finite scalar space. Choose a direction M=L(δ) of positive rank q. Write Z_X and Z_Y for the corresponding averages on the two possible one-sided restrictions. Then
    (Z_X+Z_Y)/2 ≥ Z·2/(1+2^(−βq)).                      (2)
In particular at least one restriction has this gain and costs only q.

Proof pairwise: swap a,b so a≤b, put Δ=b−a∈[0,q]. Let x=2^β, p=a−u, t=a−v. By (1), p,t≥0 and p+t≥q−Δ. Thus
    x^p+x^t≥2 x^((q−Δ)/2).
Set z=x^((q−Δ)/2)≥1 and y=x^(−q)>0. Then yz≤1 and
    z(1+y)−(1+yz²)=(z−1)(1−yz)≥0.
Combining gives (w(u)+w(v))(1+w(q))≥2(w(a)+w(b)). Average this over λ, using that translation λ→λ+δ preserves the uniform distribution, and that u,v have the same values after translation. This yields (2), without choosing one side separately for individual λ. The choice of side is global, after averaging.

Sharpness: uniform scalar family {0,M} over F₂ has Z=(1+w(q))/2 and each of Z_X,Z_Y=1. Killing M on a rectangular product costs at least q total dimensions because each deleted row or column drops rank by at most one; therefore the entropy gain and one-side cost are jointly sharp in this example. No novelty claimed for elementary image dimension identities or AM–GM.

## 3. Adaptive rank truncation; exact residual scalar dimension

For s≥1, iterate (2) on any nonzero direction whose *current* rectangular rank q is ≤s. The choices can alternate between domain and codomain, and previously high-rank directions can become low-rank and must be processed. All costs add in the two nested factors X',Y'; their sum is also the codimension of X'⊕Y' in X⊕Y. Each step kills the chosen scalar direction permanently, so the algorithm terminates. Let
    g(v)=log₂(2/(1+2^(−v))).
This function is increasing and concave with g(0)=0 (differentiate), hence g(βq)≥(q/s)g(βs). At termination Z_final≤1, so
    total codimension C≤ s log₂(1/Z_initial)/g(βs).    (3)
The surviving rectangular linear code has minimum nonzero rank >s, including directions created by restriction.

If the original shifted rectangular ball L_r={λ:rank A_λ≤r} has scalar density 2^(−d), then Z_initial≥2^(−d−βr) and
    C≤s(d+βr)/g(βs).                                  (4)
This is half the cost one obtains by applying the earlier alternating radical-truncation theorem to the cross embedding [[0,C],[C^t,0]] at doubled rank and threshold, with β correspondingly halved.

For s≥2r, every two original low-rank λ,λ' have restricted difference of rank ≤2r, so the restricted difference is zero by terminal rank distance. Hence L_r is contained in one coset of the terminal scalar kernel. If L_r is nonempty and the initial scalar dimension is h, then the terminal scalar quotient has dimension at most d (since |L_r|≤2^(h−dim quotient)). All original low-rank points restrict to one matrix of rank ≤r. One may kill that matrix at additional cost ≤r, making the entire original low-rank family vanish; the rank-distance conclusion applies before this optional extra deletion.

For example, if r≤ε m and d is bounded independently of m, choose β=1/s and s=2r (r>0). Then C≤2r(d+1/2)/g(1); this removes the entire conditional rectangular rank-ball difference span with a linear-in-r budget, preserving the rest of the scalar quotient up to d dimensions. When r=0 the original ball consists of zero matrices and needs no restriction. This is useful when the scalar entropy is high *inside a conditional coset*, even when the ambient low-rank list is exponentially sparse.

## 4. Mean-rank and weighted popular overlap without affine-flat assumptions

Averaging (1) gives (E u+E v)/2≤μ−q/2 for a uniform affine scalar family of mean rectangular rank μ. Choose the better side. Each step of cost q reduces mean by at least q/2; repeat until the scalar linear part is zero. If the final constant matrix has rank μ_final, kill it by one additional restriction of cost μ_final. Total cost is at most 2(μ−μ_final)+μ_final≤2μ. The 1×1 family {0,1} shows constant 2 is sharp.

More generally over F₂ let p be an arbitrary probability distribution on scalar labels (not necessarily on a subspace). For δ define its weighted overlap α_δ=Σ_λ min(p_λ,p_{λ+δ}). Let D_X(λ)=rank A_λ−rank(A_λ|ker M), and D_Y analogously. These drops are nonnegative. For each λ pair, (1) implies
    D_X(λ)+D_Y(λ)+D_X(λ+δ)+D_Y(λ+δ)≥2q.
Multiply by min(p_λ,p_{λ+δ}) and sum (each ordered pair counted twice); then E_p(D_X+D_Y)≥q α_δ. Therefore some one-sided restriction drops weighted mean rank by ≥q α_δ/2. For any fixed η>0, process every nonzero surviving direction from the ORIGINAL set {δ:α_δ≥η}; overlap depends only on original labels and does not change with restriction. The total cost is at most 2μ/η and annihilates the span of these directions on X'×Y'. This works without an affine flat in the low-rank list, and can use a uniform distribution on that list. It improves the cost 4μ/η from directly embedding rectangular rank as alternating rank 2μ in the previous overlap theorem. This is not a uniform entropy dichotomy: lists may have negligible translation overlaps, and (4) may cost too much for growing d.

## 5. Application and exact limitation

In the cross-contraction handoff, after fixing the residual alternating block B, cross rank is measured by C_λ:P→rad(B)* and the actual rectangular radius is floor((r−rank B)/2). Apply (2)–(4) or the weighted version to that affine rectangular code, restricting P and rad(B) independently. If the scalar directions are pure cross supported, killing C kills the entire alternating direction on the restricted direct sum. For general directions E,D in the Schur decomposition, C=0 is not sufficient: these surviving blocks must be accounted for by a separate residual alternating rank-list analysis. The terminal rank metric on the rectangular code gives a scalar quotient with dimension ≤d for a dense conditional slice, but d may still be too large for the global focusing target; no claim of a complete cross-code dichotomy or unrestricted Ramsey bound.

The next step is to combine dynamically chosen sides with the conditional Schur residual recursion, or to establish a quantitative density/translation-overlap alternative that avoids the cost proportional to r d. Need track the residual code on the surviving scalar kernel and actual vertex codimension, not only cross rank. This root is still open, no official root checker, no READY_FOR_PUBLISH, no upstream credit. Prior W99 exclusions unchanged; W72 and W120 separate.

## Verification scope

audit.cjs checks exact F₂ row ranks, rank-pair inequalities, sharp examples, three exact integer-exponential pair gains, adaptive global gain, mean-rank compression, and terminal list collapse. It is finite testing, not a proof. The accompanying Lean file formalizes arithmetic helper inequalities only; pinned hosted checker requested; no local Lean available. Original hosted W163 run 47511497103 independently reconfirmed completed success in this session.

## 6. Exact obstruction to transferring the gain to the FULL alternating partition function

One cannot simply replace rectangular rank in (2) by the original alternating rank, even when the selected direction is entirely cross-supported. This obstruction persists at arbitrary even cross rank q.

Over F₂ take J=diag(J₂,…,J₂), J₂=[[0,1],[1,0]], and E=diag(E₂,…,E₂), E₂=[[0,1],[1,1]], both q×q with q positive even. Both E and E+I are invertible and preserve J under congruence (check the two 2×2 blocks). On X⊕Y with dim X=dim Y=q define
    A=[[J,E],[E^t,J]],  M=[[0,I],[I,0]],  B=A+M.
Schur elimination gives rank A=rank B=q since J^{-1}=J and E^t J E=(E+I)^t J (E+I)=J. Both domain-side and codomain-side restrictions that kill the rectangular M delete one whole factor. The surviving form is J in either case, with rank q. Thus the FULL alternating partition function for the uniform family {A,B} does not increase at all under either restriction, at ANY temperature. In contrast the rectangular cross part of both A,B has rank q and becomes zero; its own partition function increases maximally.

Consequently the cost improvement of (2) is genuine for the rectangular code and cannot be used as a full alternating-rank Gibbs increment without a separate residual-rank invariant. A suitable tilted isotropic restriction can kill the residual for this pair, but neither full radical need be M-isotropic. In fact the following exact structural lemma treats all minimum-rank-sum pairs. If rank A+rank(A+M)=rank M=2q, (1) in its full alternating contraction form gives A(rad M)=0. Pass to V/rad M with M nondegenerate. Rad A and rad(A+M) in this quotient are disjoint because their intersection is rad M before quotient; they have dimensions summing to 2q. They are M-orthogonal, hence each is a nondegenerate symplectic subspace. Choose a Lagrangian in each and take their direct sum, then lift with rad M. This has codimension q and is common totally isotropic for A and A+M, since A is zero on the first radical and A+M is zero on the second, while on each radical the other form agrees with M (up to sign); all cross terms vanish. Thus the exact zero-full-Gibbs-gain example has a sharp half-rank *tilted* compression. The choice depends on the pair, so it need not be common to a large scalar family. A viable next step must balance cross energy against conditional Schur energy or exploit such tilted isotropic choices globally. The rectangular audit has independent exact block checks for this obstruction.
