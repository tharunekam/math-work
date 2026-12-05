# Exact first loss from both determinant signs of an integer square root

Put C_k=[[k,1],[1,0]]. For j≥2 let L=8j+1 and n=tr(C₄ C₃^(2j−1)). These principal moduli begin 152, 1658, 18086. The registered signed groups have **exactly 4L missing integral sphere elements at the very first change**, at radius L. The projective deficit is exactly 2L. All preceding balls are unchanged; all nonsingleton first fibers have two elements. At (n,L)=(152,17) the signed size is 16,656 instead of 16,724; at (1658,25) it is 785,572 instead of 785,672.

This family has two genuinely different sources of first collisions. Their positive integral square roots have determinants +1 and −1, with respective full-word traces n²−2 and n²+2. The integral bounds and notation α=((3+√13)/2)^(1/4), λ=α⁴, J(n)=2 arcosh(n/2)/log α are those of exact-extremal-systoles-and-first-spheres.md.

## Rigidity of the full shortest word

Let U=C₄ C₃^(2j−1). Diagonalizing C₃ as in the one-short-run proof gives n/α^L>0.9475. Explicitly bᵀC₄b/α⁵>0.9475 for b proportional to (λ,1) of unit length, and b'ᵀC₄b'=4−bᵀC₄b<0 on its orthogonal eigenline. Since n≥152 and ρ(U)>n−2/n, we have ρ(U)>0.9472 α^L. Thus J(n)>2L−1 while U²≡−I mod n supplies the length 2L principal relation. It exists in both markings by changing one rotation sign if needed. Both shortest kernel lengths are 2L. The parabolic costs at least n>2L.

Every shortest kernel word has cyclically reduced spelling and absolute trace n²−2 or n²+2: its upper trace bound is α^(2L)+α^(−2L)<2n²−2. Write f(k)=exp(asinh(k/2))/α^(k+1). The product of the f(k) must exceed 0.9472²>0.897. Now f(1), f(5), f(2)^8, f(4)^3 and f(4)f(2)^7 are all <0.897, and f is decreasing after k=3. Thus the only digits are 2,3,4, with at most seven 2s and at most two 4s. A same-sign join costs another factor <0.897: for k,l∈{2,3,4} the squared Frobenius norm of the joined pair is (kl−1)²+k²+l²+1. The checker compares all nine cases to the squared product of individual operator norms. Consequently signs alternate around the entire cycle and the number m of runs is even. The total cost gives

    (# fours) − (# twos) ≡ 2L ≡ 2 mod 8.

This leaves only two fours or six twos, never a mixture. In the first case m=4j; in the second m=4j+2.

## A congruence of index one forces the digit pattern to repeat

Start a cyclic spelling at a run boundary, choosing the translation-reflection symmetry if needed so it begins with R=T. Its positive matrix W is a product in R and H=S T⁻¹ S⁻¹ determined by alternating runs. Its entries are strictly positive and both diagonal entries exceed one. It reduces to ±I mod n. If tr W=n²−2 then W≡−I (use tr W≡±2 mod n² for the corresponding sign) and X=(W+I)/n is an integral positive matrix of determinant +1, trace n, with X²=W. If tr W=n²+2 then W≡I and X=(W−I)/n is integral positive of determinant −1, trace n, again with X²=W. Both identities follow from the quadratic characteristic polynomial.

Let J=[[0,1],[1,0]]. Every strictly positive determinant-one integral matrix is a positive shear word: remove left shears by subtracting the smaller row from the larger, or use the standard free-monoid normal form. This representation is unique. In the first case write X=Z, a positive word. In the second write X=ZJ, since XJ is positive unimodular, and JDJ interchanges the two shear generators for any generator D. The ordinary positive word representing W is therefore either ZZ or Z followed by its letterwise shear interchange. In particular cyclic shift by half its number of translation letters preserves the entire set of run boundaries and carries each run to one of identical length. The set of transitions splits equally between the two halves: translating the first half-interval onto the other pairs their transitions bijectively. The cyclic list of run lengths repeats after exactly m/2 positions (a smaller period is allowed by this inference).

With two 4s this forces them opposite and gives the repeated half C₄ C₃^(2j−1). With six 2s we obtain three 2s in the half, with 2j−2 ordinary 3s distributed between them. If the gaps are u,v,w, the half matrix H₀=C₂ C₃^u C₂ C₃^v C₂ C₃^w has determinant −1. The full cyclic trace is tr(H₀²)=(tr H₀)²+2. Thus tr H₀=n; n²−4 is strictly between (n−1)² and n² for n≥3.

## Three short digits must occur consecutively

Put m'=2j−2≥2. Among u+v+w=m', the trace tr H₀ strictly attains its maximum only on permutations of (0,0,m'). To see this, diagonalize C₃ with eigenvalues λ and −λ⁻¹. In that basis write C₂=[[x,z],[z,y]], where x>2, −1<y<0 and z≠0. The last follows since C₂ does not commute with the simple-spectrum C₃. Put t=−λ⁻², with |t|<0.1. The trace of the three-factor product, apart from terms independent of the gaps, is

    z² λ^m' [ x(t^u+t^v+t^w) + y(t^(u+v)+t^(v+w)+t^(w+u)) ].

This follows by expanding the two possible eigenspace indices round the product. In the clustered case the two sums are 2+t^m' and 1+2t^m'. Otherwise at most one gap can vanish, giving a first sum at most 1.2. Each pair of gaps has positive sum, giving a second sum at least −0.3. Since m' is even, the gain in the bracket is strictly larger than 2·0.8−1·(1.02+0.3)>0. Finally

    tr(C₂³ C₃^k)=tr(C₄ C₃^(k+1))  for every k≥0.

Both sides satisfy the same recurrence f_(k+2)=3f_(k+1)+f_k with initial values 14 and 46. Thus the clustered maximum is exactly n. This proves that the only six-short pattern at first loss has two opposite clusters of three consecutive 2s. Both this pattern and the two-four pattern do occur, since their half matrices of determinant −1 and +1 respectively have trace n and square to ±I modulo n.

## The four kinds of half-spellings

In the two-four pattern its length-L marked half has an even number of rotations. There are two distinct cyclic orientations of its length-L period, according to the sign of the unique 4-run. Their L cuts each give 2L different linear half-spellings in total. The collision partner for a half endpoint x is x⁻¹. In the six-short pattern its length-L half has an odd number of rotations. After one half-period all translation signs reverse, so the marked period has length 2L. The unsigned pattern has only one triple of consecutive 2s in a half-period, separated from its next copy by at least two 3s, giving precisely 2L distinct cuts. The other orientation is already given by the shift by L. The partner is σ(x)⁻¹, where σ is conjugation by diag(1,−1). Equality of two linear length-L half-spellings would force equality of their completions by the indicated sign rule, proving distinctness of the linear cuts.

These 4L half-spellings also give distinct projective **matrices**. Use e as the sign of the initial translation run, using the preceding run at a cut just before s. For e=+ and an even rotation count the matrix is a strictly positive word P in R,H; for odd count it is P S projectively. Move rotations to the right, changing each next translation run to its appropriate shear. The positive word and the parity recover the whole marked spelling: its successive R,H blocks dictate exactly where to toggle with s, including a possible initial or final rotation. Within either parity the e=− matrices are the conjugates by diag(1,−1) of the positive convention. Both diagonals and off-diagonals of P are positive. For P S the diagonal signs are opposite, and after normalizing the upper-left entry to be positive the signs of the off-diagonals distinguish the two choices of e. These four matrix classes are thus disjoint. Positive-monoid freeness distinguishes each member within a class.

Every shortest difference of two radius-L endpoints was classified above, and in each class the partner is uniquely determined. All indicated pairs actually collide and neither involution has a fixed point on these endpoints, since the corresponding full integral word has hyperbolic trace n²±2. Thus there are exactly 2L projective pairs. Both signs of each integral half are available at unchanged cost by its rotations, giving exactly 4L missing signed points. This is a statement about the first changed rank in the original problem; it does not imply any middle-rank reversal.
