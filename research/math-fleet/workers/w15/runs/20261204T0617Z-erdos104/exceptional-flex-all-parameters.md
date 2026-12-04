# All real exceptional flex parameters: a universal small-step certificate

**Ordinary mathematics, independent review and full formalization pending.** This strengthens exceptional-flex-generic-step-rigidity.md: every real normalized flex parameter qualifies, with only finitely many exceptional steps for each parameter. It does not prove the unrestricted Erdős 104 statement or exclude every step. The previous generic-parameter certificate is superseded for this purpose.

## 1. A universal real cusp limit

For any real a, use the smooth cubic with flex origin O, affine equation

    Y^2 = (X^2+1)(X+a),

and dual line coordinates [1:X:Y]. As in the previous note, the chart x=1 contains every actual support, and its omitted chart divisor is 3O. Use local parameter t=X/Y at O. The expansions are X=t^(-2)+O(1) and Y=t^(-3)+O(t^(-1)); these follow by substitution in the equation, on the branch tending to O. For the real point R(t) with parameter t, multiplication by a fixed nonzero integer n has local derivative n at O, hence t(nR(t))=nt+O(t^2). It follows that

    t^2 X(nR(t)) -> 1/n^2,    t^3 Y(nR(t)) -> 1/n^3.

Take A=3R, B=8R and the D labels equal to -(11+k)R for k=2,...,6. The fifteen multiples n are 3,...,7, 8,...,12, -13,...,-17. They sum to zero in each designated triple. After the invertible projective scaling of dual coordinates (x,y,h)->(x,t^2 y,t^3 h), all fifteen points approach the rational cusp sample

    L_n^0 = [1:1/n^2:1/n^3].

The line coordinates are normals and offsets, not primal points. For every t>0 sufficiently small the rescaled arrangement has the exact nineteen concurrences by the elliptic group law. The limit has these concurrences, fifteen pairwise nonparallel nonzero normals, and nineteen distinct center points. These statements, the rank-18 reduced concurrency matrix, the nonzero omitted-row kernel weight, and independent columns 0,...,17 were checked exactly over Q in the companion script. They persist near the limit. The finite sample is nondegenerate without choosing a generic flex parameter.

## 2. Relate the actual metric to the rescaled arrangement

For each t>0 let the rescaled raw normal be N'=(1,t^2 X) and height h'=t^3 Y. Use c'=(t^3 c_x,t c_y) for the rescaled center, so N' dot c'=h'. The actual normal is N=(1,X) and c=(t^(-3)c'_x,t^(-1)c'_y). Thus the common linear transformation of the center plane is diag(t^(-3),t^(-1)), with a common additional normal scale t^(-3). Choose the normal cofactor coefficients alpha' for the rescaled normals; their sum against the actual normals is also zero. Use the left kernel lambda' of the rescaled concurrency derivative, normalized at cell (4,2) to 1. This same kernel works in the actual metric when using alpha': the two line columns are offset and tangential moment, and the invertible center-plane transform changes them on each line by an invertible two-by-two coordinate change (the tangent coordinate is an affine nonconstant function of its rescaled counterpart). Therefore the actual oriented family stress, up to a common nonzero scale, is

    F_A(t,s) = sum_(l in A) s_l |N_l| sum_e lambda'_e alpha'_(e,l) |c_e|^2.

The normalized kernel depends continuously on the rescaled arrangement near the rational sample, since the eighteen retained rows are independent and its omitted entry is nonzero. Moreover

    t^2 |N_l| = sqrt(t^4+(N'_(l,y))^2),
    t^6 |c_e|^2 = (c'_(e,x))^2+t^4(c'_(e,y))^2.

Consequently t^8 F_A(t,s) converges to the signed sum of the rational moments

    f_l = |N'_(l,y)(0)| sum_e lambda'_e(0) alpha'_(e,l)(0) (c'_(e,x)(0))^2.

This is precisely the calculation in check-exceptional-cusp-limits.py. For A the moments in order are

    -1/448252294000,
    1/79103346000,
    -215933/8047025181888000,
    15639/670585431824000,
    -13/1833452992000.

All 32 signed sums are nonzero (the same holds independently for B and D). Thus for every fixed real a, on a sufficiently small punctured positive real interval of steps all A family signed sums are nonzero in the **actual fixed metric**. This is not a claim of a uniform interval in a. It uses continuity of a finite normalized stress and no genericity assertion about the metric. In the polynomial stress construction one may choose a fixed rank-18 minor at any such nondegenerate step. Its coefficients and the kernel normalization above differ only by a common nonzero scalar at that point.

## 3. Quantitative consequence for every real a

Use the polynomial degree-2128 even product of sixteen A-family sign factors from exceptional-flex-generic-step-rigidity.md. Evaluate on the smaller sample map A=3R,B=8R. The rational function of R is nonzero for **each** real a, by the small positive step calculation. The sum of squared label multiples is 1780. The common pole divisor of all fifteen raw chart coordinates has degree 3*1780=5340, by degree n^2 of elliptic multiplication and degree 3 of the chart divisor. Hence the product has pole and zero degree at most 2128*5340=11,363,520. Exclude at most another 5340 distinct chart zeros. For each real a there are therefore at most **11,368,860** distinct complex exceptional steps for this witness, not necessarily genuine exceptional rigidity steps. This improves the earlier 44,070,300 witness bound. There is no exceptional real flex parameter set.

For every other step, the A-family product is nonzero as a rational function on E x E, and the three distinct deck characters of exceptional-cubic-character-recurrence.md imply that every full signed stress is nonzero meromorphically on the common connected cover. Descend its even sign product to E x E, using the same degree and fiber argument as the earlier note. Under the previous nondegenerate full group-law grid hypotheses, m>=65,372,165 forces a window with nonzero stress for every sign, and the overlapping-core local homothety/rigidity result applies. Neither a uniform geometric neighborhood nor a density-to-grid extraction follows. The finite exceptional steps remain to be classified.

## 4. Nonflex tangent degeneration: a precise remaining cancellation

In the nonflex normal form of exceptional-cubic-generic-step-rigidity.md use Q=[0:1:b/4] as origin, with x=0 cutting out 2O+Q for O=[0:0:1]. Take A=O+3R, B=O+8R and D_k=-(11+k)R in this Q-origin group. Use the local y coordinate at O in chart h=1. The equation gives x=-y^2+O(y^3). Scale the small parameter t so the local y coordinate of O+nR is nt+O(t^2); this is possible because y is a local parameter. The dual scaling (x,y,h)->(x/t^2,y/t,h) then gives the A and B limits [-n^2:n:1]. At Q use chart y=1; the curve is transverse to x=0 at Q so x is a local parameter there. The derivative of x(Q+nR) with respect to t is n times a fixed nonzero constant. After the same scaling and multiplying the D representative by t, the D limit is [d n:1:0]. Concurrency with A_i and B_j forces d=1: the line through [-u^2:u:1] and [-v^2:v:1] intersects h=0 at [-(u+v):1:0], and the D multiple is -(u+v), nonzero. Thus the limit is exactly the conic-plus-line sample checked by the script. It too has nondegenerate normals, centers and rank. The actual center transformation is diag(t^(-2),t^(-1)); the original raw representatives can be scaled per label to make N=(t^2 N'_x,t N'_y) and h=h'. With the same kernel covariance argument, multiplying the actual family stress by t^3 gives the very same formula for limiting moments as above. Here every family has precisely two vanishing signed sums, the two constant sign words. This is a concrete failure of this leading-order witness for nonflex cubics, not a vanishing theorem at nonzero steps. Next compute higher-order terms of those constant sign families, or use a different degeneration. The unrestricted forcing and metric scale problem remains entirely open.

## Reproduction and scope

Run python check-exceptional-cusp-limits.py (SymPy 1.14.0). Exact Q arithmetic; exit status 0. Source SHA-256 71cc2489bff44932de6f7463b980be5f9d090f0dcd6c9f74222f61ae70f7ea6c. Full stdout is in receipts/exceptional-cusp-limits.stdout.txt, SHA-256 c6289e9698402976929ac4f9d723e71955a9d5f820a8f6e9c1166d047fbe2186. This certifies the finite limiting calculations, not the entire ordinary-mathematics deduction in Lean. No new Lean declarations or official verification of the original theorem are claimed.
