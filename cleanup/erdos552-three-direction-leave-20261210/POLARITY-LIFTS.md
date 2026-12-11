# Degree-preserving polarity lifts over arbitrary finite fields

Support generation 26, parent W9061569 and W103 ownership unchanged. Continuation of CHARACTERISTIC-TWO-POLARITY.md (receipt at 9a58dfe963aa0a6d5c122ea74e1997a326ca5f8f). The underlying incidence relation is the classical affine polarity relation; we claim no priority for it. This is a construction/obstruction stress test, not the registered H2 or root.

## Lift theorem

Let F be any finite field of order Q, A a set of distinct field labels (zero allowed), and H any simple graph on A such that x+y != 0 whenever xy is an edge. Form L on A x F* by
    (x,u) ~ (y,v) iff xy is an edge of H and x+y=uv.
For each neighbor y of x there is precisely one lift neighbor (y,(x+y)/u); the second coordinate is nonzero. Thus degree_L(x,u)=degree_H(x), so regularity is preserved and |V(L)|=|A|(Q-1). Symmetry follows from commutativity and loops are excluded by H. To see C4-freeness, suppose two distinct vertices (x,u),(y,v) have common neighbor (z,w). Then x-y=(u-v)w. If u=v, x=y, a contradiction; otherwise w is uniquely fixed and z=uw-x is uniquely fixed. This proof does not require characteristic two or that H is C4-free.

For a base triangle x,y,z put a=x+y, b=x+z, c=y+z, all nonzero. Any lifted triangle over it must have uv=a, uw=b, vw=c, so u^2=ab/c, v=a/u, w=b/u. Conversely each square root gives exactly one lifted triangle (the three labels are distinct). In characteristic two, squaring is a bijection on F*: injectivity follows from (u-v)^2=0, and finiteness gives surjectivity. Hence triangles of L are in bijection with triangles of H, not just a count. In odd characteristic each base triangle has either zero or two lifts according as ab/c is nonsquare or square. Every lifted triangle projects to a base triangle because there are no edges within any fiber.

For characteristic two with H=K_Q on the whole field, the full lift has Q(Q-1) vertices and degree Q-1. Each vertex (x,u) lies in exactly (Q-2)/2 triangles: write a=x+y and b=x+z, with a,b nonzero and distinct. The equation ab=u^2(a+b) uniquely determines b=u^2*a/(a+u^2) for every a != 0,u^2. The resulting b is nonzero, differs from a (otherwise a^2=0), and also differs from u^2. Swapping a,b is a fixed-point-free involution of the Q-2 choices. Total triangles are binom(Q,3), consistent with the bijection.

## Odd-characteristic regular construction

For ANY odd prime power Q, select any l distinct field labels, 2<=l<=Q. Pairs of distinct labels with zero sum form a matching, since each label has at most one negative distinct from itself. Arrange labels around a cyclic l-set so that every forbidden pair is at cyclic distance floor(l/2). For even l, place the pairs in distinct antipodal slots. For odd l, s=(l-1)/2 is coprime to l (a common divisor divides l and 2s=l-1). The step-s cycle is a Hamilton cycle. Its successive disjoint edges (positions 0,s), (2s,3s), ... supply floor(l/2) matching slots. Place the opposite pairs on those slots, and distribute unmatched labels arbitrarily over the unused positions.

Choose any even k with 0<=k<=l-2 if l is even, or 0<=k<=l-3 if l is odd. Join cyclic distances 1,...,k/2. These are distinct pairs and avoid all forbidden slots, because k/2 < floor(l/2). H is k-regular. The lift theorem gives a k-regular C4-free graph of order l(Q-1). This works for every odd prime power, not only Mersenne-related fields.

## At least four attainable orders at polynomially many degrees

For each fixed c>=4 let d be the even member of {c+4,c+5}. For every sufficiently large odd prime power Q put k=Q-1-d (even). For i=3,4,5,6 set e_i=2c+i-d and l_i=k+e_i. Then 2<=e_i<=d+1: the minimum is at least c-2, the maximum at most c+2, and d>=c+4. If l_i is odd, e_i is odd and therefore >=3. The odd-characteristic construction applies because l_i<=Q and k<=l_i-2 (even l_i), or k<=l_i-3 (odd l_i). The four distinct orders
    N_i=(k+d)(k+e_i)=k^2+(2c+i)k+d e_i
lie in [(k+c+1)^2,(k+c+3)^2) for all sufficiently large k. For i=3,4,5 both leading linear coefficients are strict; for i=6 the upper linear coefficients agree, but d e_6=(c+3)^2-(d-(c+3))^2 < (c+3)^2. The lower bound is eventually strict in every case. Distinctness follows from consecutive e_i and positive Q-1.

For c=0,1,2,3 one can take respectively (d; list of e)=(2;2,3),(4;2,3),(4;3,4,5),(6;3,4,5), yielding two, two, three, three attainable orders by the same strict linear-coefficient comparison. This statement extends the earlier characteristic-two Mersenne subsequence to every sufficiently large odd field order, in particular to the shifted degrees associated to all sufficiently large odd primes. It does not fill any entire band, nor does it provide the missing order required by H2.

## Verification and exact scope

PolarityLift.lean contains an explicit neighbor equivalence, degree equality, C4 exclusion and square rigidity; it is a candidate until its exact native receipt is checked. The current version assumes characteristic two for neighbor cardinality only; common-neighbor uniqueness and C4 exclusion are field-independent. The odd-field regular base placement, finite triangle bijection/count and band result are mathematical arguments, not yet Lean-checked.

The committed JavaScript audit over Q=4,8,16,32,64 enumerates all base graphs on up to five labels, plus complete and cyclic regular bases. It checks 4,500 base graphs, 664,311 lifted degrees, 9,767,442 wedges without repetition, exact triangle projection uniqueness and 54,757 triangles on both sides, including 5,332 per-vertex complete-graph triangle counts. The odd-field audit over twelve primes 5 through 43 tests 720 regular bases, 415,572 degrees, 40,561,254 wedges, 339,111 base triangles and 339,750 actual lifted triangles with exactly the predicted total, and 3,998 large-band arithmetic instances for c=0..1000. The audit is finite corroboration, not a substitute for the arguments. No root statement review, duplicate submission, or public credit claim. Independent owner review remains required.
