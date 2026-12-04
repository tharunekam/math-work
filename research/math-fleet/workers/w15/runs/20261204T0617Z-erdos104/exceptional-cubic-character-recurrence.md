# Exceptional isotropic tangent cubics: three character sums and a finite sign recurrence

**Ordinary mathematical deduction; independent review pending.** This extends the exceptional case in large-smooth-cubic-grid-rigidity.md, not the unrestricted Erdős 104 theorem. It neither proves that arbitrary dense configurations contain these grids nor excludes every exceptional grid. It supplies a new necessary condition on all-window zero stress, uniformly in the smooth cubic and step.

Retain the hypotheses, raw-coordinate chart H, and degree-132 polynomial stress coefficients A_l from that note, but now suppose the isotropic odd divisor S is empty. In particular q=(N_x^2+N_y^2)/H^2 (in homogeneous notation) is a nonsquare rational function on the smooth complex cubic E with even divisor. Use the same nineteen-cell stencil and the cofactor choice made at an actual nondegenerate window. Let r=m-4 denote the number of translated windows in each direction.

## 1. A common double cover, not fifteen independent radicals

Normalize E in the field C(E)(sqrt(q)). This is a connected degree-two unramified cover pi:E'->E: even valuations give no ramification in characteristic zero, and the nontrivial half divisor established in the previous note gives connectedness. Riemann-Hurwitz makes E' genus one. Choose a point over the flex origin as its origin, so pi is an elliptic isogeny. Its deck involution is translation by the nonzero kernel point t, with 2t=0. The meromorphic function y=sqrt(q circ pi) on E' is odd under this translation.

Choose lifts R', a', b' of R,a,b. On E' x E' the fifteen radicals can now be taken coherently as
```
u_i=y(a'+iR'),       v_j=y(b'+jR')          (0<=i,j<=4),
w_k=y(-a'-b'-kR')                         (2<=k<=6).
```
All A_l pull back from E x E and are unchanged by the two deck translations. For a sign pattern s=(s_A,s_B,s_D) with five signs in each family, write
```
F_s = U_s + V_s + W_s,
U_s = sum_i s_Ai A_Ai u_i,
V_s = sum_j s_Bj A_Bj v_j,
W_s = sum_k s_Dk A_Dk w_k.
```
The deck translation (a',b')->(a'+t,b') negates U,W and fixes V; translation (a',b')->(a',b'+t) negates V,W and fixes U. Thus U,V,W belong to three distinct nontrivial characters of (Z/2)^2. In particular, as identities of meromorphic functions,
```
F_s = 0   iff   U_s = V_s = W_s = 0.
```
For example, if F_s=0, averaging F_s with its first translate yields V_s=0, and averaging with its second yields U_s=0. Conversely the implication is immediate. This argument avoids a false assumption of independent square classes within one translated family. It also gives the usual square-class relation for the sum map via the cover.

## 2. Outer coefficients force unique endpoint signs

At a nondegenerate core the left kernel of the rank-18 concurrency derivative has nonzero weight at omitted cell (4,2). Transpose the entire eighteen-row construction (interchanging A and B, leaving D and the metric fixed). This proves that deleting (2,4) also leaves eighteen independent rows, so that weight is nonzero too. Consequently each of the three supports A4, B4 and D6 has three distinct incident core cells and at least one nonzero cell weight. The zeroth and first moments vanish. By the three-point Vandermonde identity in nonprojective-grid-metric-rigidity.md, each of their squared-distance moments is nonzero. All factors used to clear denominators are nonzero at the chosen core, so the cofactor-polynomial coefficients A_A4, A_B4, A_D6 are nonzero as functions on E x E and on the finite cover. Multiplication by the respective nonzero radical preserves nonzeroness.

Define three fixed sets L_A,L_B,L_D of length-five sign words for which the corresponding family sum is the zero meromorphic function. For each fixed first four signs, at most one last sign can belong to its L: subtracting two candidate identities gives twice the nonzero outer coefficient times its radical. Therefore each L has size at most 16, and the full set of sign patterns with identically zero stress has size at most 16^3=4096 out of 32768. Each set is closed under simultaneous sign reversal. This bound does not imply every sign pattern is nonzero; the three exceptional rational coefficient sums still need analysis.

## 3. A bounded number of accidental zero windows

Fix an actual m-by-m grid and choose H nonzero at all its finitely many labels. Take coherent lifts of the full grid using a chosen lift of A, B and R, with D-label lifts given by the negative sum. At actual labels q is positive and finite, hence the chosen y values are one of the two real square roots, regardless of whether the ambient lifts were chosen via complex uniformization. The orientation of each primal unit normal relative to this choice defines one bit. These bits are consistent across overlapping windows. All rational stress expressions below are defined at the sampled pairs.

On a fiber where b' is fixed and its five B labels have finite coordinates, there are ten variable labels. Each variable map from E' to E is pi followed by a translation or negation. The pulled-back H-zero divisor has degree six. The sum of these ten divisors bounds the poles of every variable raw coordinate and every radical y: the latter follows by taking half the valuation of y^2=q. Thus the common effective pole bound has degree 60. Each A_l is a polynomial of total degree at most 132 in raw coordinates; each term A_l y has poles bounded by 133 times this divisor. A nonzero restricted F_s has at most d=7980 distinct zeros. The same bound holds for fixed a', and for fixed c'=a'+b' (on these diagonal fibers the D labels are constant and A,B vary).

For a nonidentically zero F_s, at most d sampled fibers of each type are identically zero. To prove it for the b' fibers, choose an auxiliary generic a'_0 for which F_s(a'_0,b') is not the zero rational function, all its A labels are finite, and every D label is finite at every sampled b'. Excluding these finitely many forbidden a' points is possible. Each identically zero sampled fiber supplies a distinct zero of the auxiliary restriction, so there are at most d. Interchange variables for the a' fibers, and use coordinates (a',c'=a'+b') for the diagonal fibers. In the latter coordinates the same ten-label pole count applies both to the fibers and the auxiliary transverse restriction (where A is constant, B,D vary). Distinct original diagonal labels ensure the step has order at least 2m-1 if finite, so all these sampled fiber parameters are distinct even before lifting.

Since F_{-s}=-F_s, the union of zero loci of all nonidentically zero sign patterns uses at most 2^14 functions. Set
```
M = 2^14 * 7980 = 130744320.
```
For each of the three fiber directions at most M sampled fibers are exceptional (some nonzero F_s restricts identically to zero); on every other sampled fiber at most M sampled windows are accidental zeros of any nonzero F_s. This includes any window where the chosen cofactor minor degenerates; no generic-rank assertion about all sampled windows is needed. The constants are deliberately crude.

## 4. Necessary orientation recurrence for all-window zero stress

Suppose every translated core has zero stress for the actual fixed orientation pattern. This is necessary for an actual nontrivial limiting center split by the earlier nonprojective local rigidity theorem and whole-grid homothety propagation. If r>M, then for every nonexceptional row (fixed a') there exists a window outside all the accidental zero loci: the row contains r distinct sampled b' values. At such a window its actual sign word must give F_s identically zero. By Section 1 the A-family length-five word of that row belongs to L_A. This conclusion therefore holds at all but at most M starting positions of the A sign sequence. Interchanging a' and b' proves the same assertion for the B sign sequence.

For the D sequence, use diagonal fibers with fixed c'=a'+b'. A sampled diagonal of the r-by-r window square has length min(k+1,2r-1-k) at sum k, 0<=k<=2r-2. Whenever the diagonal length exceeds M and the fiber is nonexceptional, its D-word (indices k+2 through k+6) belongs to L_D. At most 2M short diagonals and M exceptional diagonals need to be excluded. Thus all but at most 3M of these consecutive interior D-word starting positions obey the same deterministic endpoint constraint.

On any consecutive interval of constrained starting positions, the sign sequence is generated by a partial deterministic map on the sixteen possible four-bit states. After at most sixteen transitions, if the interval continues, a state has repeated and the sequence is periodic until the interval ends, with period at most sixteen. This is a direct pigeonhole argument: equal states have equal next bit and hence equal successor as long as both transitions remain constrained. Across the whole grid there are only the bounded numbers of unconstrained starts just proved. In particular an unbounded family of all-window-zero exceptional grids necessarily contains long stretches of periodic coherent orientation words in each of A and B, and also in the interior D sequence, with periods at most sixteen. These statements allow a different cubic and step for each grid.

## 5. What is and is not resolved

This separates the genuine unramified exception into three five-term rational identities on a common isogeny cover, and forces a bounded-state orientation recurrence for every sufficiently large exceptional grid that could split. It is independent of numerical testing and does not assume generic metric perturbations or independent translated square classes. The remaining local obstruction is to rule out the admissible periodic words (or classify cubic/step pairs where they occur), e.g. by studying the family coefficients along degenerating cell intersections. The unrestricted global extraction of a grid with controlled metric scale remains entirely open. No complete root proof or formal verification of this algebraic-geometric deduction is claimed.
