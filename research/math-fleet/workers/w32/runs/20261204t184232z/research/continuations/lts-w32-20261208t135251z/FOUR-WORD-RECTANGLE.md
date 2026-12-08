# Four-word rectangle cancellation: no multiplier-coprimality assumption

Research only; exact balanced root remains open. Independent review of VARIABLE-WORD-TWO-PIN.md finds a stronger argument: the P factor in the earlier same-pin-word bound is unnecessary. The argument below also allows the two pin words to differ arbitrarily. No historical novelty claim.

## Theorem
In the squarefree split-prime orientation model, let a=alpha_s u, a'=alpha_s' u', b=alpha_t v, c=alpha_t' v' be four distinct actual points satisfying the two equalities

    N(a-b)=N(a-c),   N(a'-b)=N(a'-c).

Write U=N(u), U'=N(u'), V=N(v), V'=N(v'). Partition the rational primes of q into five disjoint classes:
* G: all four words agree;
* W: the two pin words agree, the two opposing words agree, but the sides disagree;
* Y: pin words differ and opposing words agree;
* Z: pin words agree and opposing words differ;
* H: both pairs of words differ.

Use G,W,Y,Z,H also for their rational products. Then

    W <= (sqrt(U)+sqrt(U'))(sqrt(V)+sqrt(V')).

In particular if all pin multiplier norms <=S and all opposing multiplier norms <=T, W<=4 sqrt(ST). There is NO dependence on Y,Z,H or coprimality of multipliers, and neither pair is required to use a single word. For s=s', the stronger exact bound is

    W^2 <= N(u-u') (sqrt(V)+sqrt(V'))^2.

This supersedes (strengthens) the earlier bound with gcd(D,U,U'). Those earlier inequalities remain true, but are not optimal.

## Proof
Subtract the two equality expansions to obtain orthogonality
    (a-a') conjugate(b-c) + conjugate(a-a') (b-c)=0.
Cancel the common Gaussian factor gamma of norm G from both differences. Let w be the opposing common factor on W, let delta be the pin common factor on Z, and beta the opposing common factor on Y. Define nonzero Gaussian integers x,y by
    (a-a')/gamma = conjugate(w) delta x,
    (b-c)/gamma = w beta y.
The four factors of the individual coordinates show
    N(x) <= Y H (sqrt(U)+sqrt(U'))^2,
    N(y) <= Z H (sqrt(V)+sqrt(V'))^2.
If s=s', then Y=H=1 and x=u-u'.

Orthogonality becomes g x conjugate(y) + conjugate(g) conjugate(x) y=0 with
    g = conjugate(w)^2 delta conjugate(beta).
Since its factors are chosen orientations at distinct odd split primes, g and conjugate(g) are coprime. Thus g divides conjugate(x) y; taking norms gives
    W^2 Y Z | N(x) N(y).
This alone yields the strengthened same-pin-word bound (no P) by cancelling Z from the norm upper bound. It also handles arbitrary pin words when H=1.

For each p in H, relabel the two B points locally if needed so a,b share one Gaussian factor lambda and a',c share conjugate(lambda). Both row-equality assumptions force N(a-c) and N(a'-b) divisible by p, because the respective agreeing mixed labels are divisible by p. For a-c the product-of-two-fields description modulo p shows either a is also divisible by conjugate(lambda) or c is also divisible by lambda. For a'-b either a' is also divisible by lambda or b is also divisible by conjugate(lambda). This gives four possibilities:
1. both a,a' have both factors: p divides (a-a'), so p^2 divides N(a-a');
2. both a,b have both factors: conjugate(lambda) divides both differences;
3. both c,a' have both factors: lambda divides both differences;
4. both c,b have both factors: p divides (b-c).
Every case forces p^2 | N(a-a') N(b-c). All factors already divided out of the two differences are coprime to p, so p^2 | N(x) N(y). This is an actual equality constraint, not a residue-envelope count. Multiplying over the distinct p in H and combining with orthogonality yields

    W^2 Y Z H^2 | N(x) N(y).

The norm product is positive, so the divisor is at most it. Substitute the two triangle bounds and cancel Y Z H^2 to get W^2 <= (sqrt(U)+sqrt(U'))^2 (sqrt(V)+sqrt(V'))^2, proving the theorem. All empty products are 1. No assumption about uniqueness of point representations was used. Indeed the proof also applies to assigned representations in overlapping orientation components.

## Actual global palette obstruction
For arbitrary A,B masks, let m=|A|, n=|B|, S,T their respective radial norm budgets. If ALL A words have one fixed orientation on a block of rational product W0, and ALL B words have the opposite orientation there, with W0>4 sqrt(ST), every unordered opposing pair has an equal-distance incidence at at most one pin. The same holds in the other direction. Counting actual pinned collisions as in VARIABLE-WORD-TWO-PIN.md gives

    m n^2 <= K (m n + n(n-1)),
    n m^2 <= K (m n + m(m-1)).
    
In particular balanced K>=n^2/(2n-1)>n/2, regardless of all other word choices or multipliers.

More generally count exceptional quadruples e = #{unordered distinct pin pair, unordered distinct opposing pair : W<=4 sqrt(ST)}. If a given opposing pair has r>=1 pins at equal distances, r<=1+binom(r,2). Each binom(r,2) corresponds to an actual repeated collision, hence to an exceptional quadruple. Summing over all opposing pairs bounds total equal-label incidences by binom(n,2)+e. Therefore

    m n^2 <= K (m n + n(n-1) + 2 e).

One may use the sharper exact pin/point norm threshold per quadruple in e. This is a bound using an upper count of *potential* repeats, not asserting that they actually occur. It is useful even with no large common opposite block if the exceptional quadruples are sparse. If e is O(n^2 sqrt(log n)) in balanced masks, little-o is impossible. This statement does not claim an unrestricted bound on e.

## Genuine multiblock family with both colors varying
Modify the growing-block family in VARIABLE-WORD-TWO-PIN.md. Use p1,p2, W0=p1 p2, q=W0 Q, T=floor(W0/8), two extra-factor multiplier types and the annuli specified there. At every Q block now BOTH colors independently choose one flip from the baseline orientation, so all mixed pairs agree at all but at most two primes of each block. Each side uses a surjective assignment onto all the words in these blocks. The common W0 block remains opposite between colors, and A multipliers fill exactly one W0 prime on the opposite side, B multipliers their conjugates. Every actual color has n distinct coordinates (different words at Q are distinct because every multiplier is coprime to Q; different types differ in valuations at p1,p2). Cross-color disjointness still follows from W0: equality would require both primes filled, whereas each multiplier fills exactly one.

To ensure primitive gcd, allocate the three consecutive real type-1 base multipliers to one fixed A word and fill all remaining word assignments surjectively; choose sufficiently large primes so enough other multipliers exist. Along those three A pins the second finite difference is 2 q p1, and both parities occur. Each p_i can be avoided by taking a pair with both multipliers of the other type, and each Q prime by choosing words across the colors differing there. Thus spectrum gcd is 1. Coverage is at least k/2 as each excluded log(p)/p<1/4 (choose all blocks sufficiently large). Physical radius/q<=1/sqrt(8Q) ->0. All pin norms >=T/2 and every multiplier has a nontrivial extra W0 factor. No unit pin. Yet W0>4T implies the actual palette bound K>n/2 directly from this FOUR-word theorem. This is a new nontrivial obstruction for genuinely variable words in both colors, outside the fixed-word previous bound. The family is not a solution; it shows that merely increasing the radial budget to the earlier single-pin threshold and allowing both word masks to vary is insufficient if a large common opposite block remains.

Next investigate near-word masks without such a common block and with many genuine repeated-collision quadruples. The finite exact experiments and independent replay must distinguish actual repeat counts from e.
