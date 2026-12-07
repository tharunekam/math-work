# Independent review of the periodic three-grid obstruction

I verified the graph obstruction for a stationary output under an order-three input shift, its complete 300-cell calculation, and the resulting denominator bounds. For a positive rational-square affine endpoint the strengthened condition is
\[
2\max(v_3(d),v_3(e))\le 2+M_3,\qquad
M_3=\max\bigl(\{v_3(\operatorname{ord}_p(10)):p\mid de,\ p\ne3\}\cup\{0\}\bigr).
\]
The result excludes the entire input subfamily \(d=3^hQ,\ h\ge0\), when \(Q=56{,}598{,}313\) is the largest **joint** prime, after combining the new obstruction for \(h\ge2\) with the separately established cases \(h=0,1\). A prime in \(e\) greater than \(Q\) is outside that inference. The unrestricted A087597 problem remains open. [Source proof](../affine-positive/three-grid-cycle-obstruction.md)

## The order of the three labels matters

Choose a sufficiently late input tail \(x\in[0,1)\) in its purely periodic part. Let \(\tau(x)=\{10x\}\). A shift of \(H>0\) positions yielding a translated three-grid means \(\tau^H(x)=\{x+s/3\}\) for \(s=1\) or 2. Since \(10\equiv1\bmod3\), shifting any number of places preserves the labels of \(\{x+j/3\}\) relative to one another. In particular, \(\tau^H\) rotates the **labelled** triple by \(s\) places, and \(\tau^{3H}\) returns every label to its initial tail. This follows by applying \(\{10^H\cdot\}\) again, not just from the equality of the unordered point sets. For the period argument the earlier residue proof supplies exactly this relation: three distinct units in one class modulo the denominator divided by three are spaced by \(1/3\) as fractions modulo one.

When the difference word is fixed by this same shift, the three labelled tails give the same first adjacent difference, and after any ordinary digit shift their next three differences again agree. Stationary here means invariance under \(H\); the digit is allowed to change from one ordinary position to the next. The eventual output tails are compared as actual digit words. An output represented by a trailing constant string of nines is therefore also covered.

For a point \(x\), let \(A\) be the ordered triple of leading digits of \(\{x+j/3\}\), \(j=0,1,2\), and let \(B\) be the corresponding next digits. An allowed edge \(A\to B\) requires all three \(|A_j-B_j|\) to agree. After one digit shift the new leading digits are exactly \(B\), because \(\{10(x+j/3)\}=\{10x+j/3\}\). Every actual sequence produces a directed path. The graph may allow spurious concatenations, but exclusion of a required closed walk in this larger graph is sufficient.

## Complete graph calculation

Two-digit cells change only at \(x\equiv k/100-j/3\bmod1\); all such breakpoints are multiples of \(1/300\). The cells \([i/300,(i+1)/300)\) therefore exhaust every ordered pair of triples including decimal boundaries. The actual input is nonterminating in the application, and the half-open rule gives the canonical digits at the rational endpoints in the finite check.

I rebuilt the graph independently from exact rational values at all 300 **left** endpoints. For each label I extracted the first digit, multiplied the tail by ten modulo one, and extracted the first digit again. I additionally checked an interior point two thirds of the way across each interval. I computed directed transitive closure using a Boolean adjacency matrix stored in bit sets, with the diagonal initially set only at actual self-loops. A vertex belongs to a directed cycle exactly when it reaches itself through a positive-length path; mutual reachability then recovers its cyclic component. This is independent of the source's midpoint formula and per-vertex graph traversal.

The graph has 30 vertices, 60 directed edges and twelve self-loops. Eighteen vertices are acyclic singleton components. The remaining twelve form three disjoint four-vertex components. The first is
\[
C=\{(0,3,6),(1,4,7),(2,5,8),(3,6,9)\},
\]
and the other two are its nontrivial cyclic coordinate rotations. All sixteen directed edges, including all loops, occur inside each of the three components. No nontrivial rotation of any vertex in one of these components lies in the same component. The unmodified source also reproduced the archived JSON byte for byte, with zero exit status and empty stderr. [Graph source](../affine-positive/three_grid_cycles.py) · [Graph receipt](../affine-positive/three-grid-cycles.json)

After \(H\) ordinary steps an actual path must reach a nontrivial rotation of its first state, and after \(3H\) steps it must return to that state. Those two states consequently belong to a single cyclic strongly connected component: the outbound path has length \(H\), and the return path has length \(2H\). The checked graph has no such component. This rules out a periodic input that supplies an active three-grid while its aligned difference word stays fixed under the same shift.

## Application to decimal orders

Write \(I=\max(0,2v_3(d)-2)\) and \(O=\max(0,2v_3(e)-2)\), the contributions of the three-primary moduli to the period exponents. If \(\max(I,O)>M_3\) and \(L\) is the least common multiple of the input and output periods, then \(v_3(L)=\max(I,O)\). The shift \(L/3\) fixes every other-prime component, since the full order of each such component divides \(L/3\). On each side the resulting orbit is fixed or a translated three-grid; at least one is active. A fixed input cannot yield an active output. Two active sides have disjoint two-digit-block histograms by the prior three-grid calculation. The remaining possibility is excluded by the labelled graph above. Therefore \(I,O\le M_3\), giving the claimed symmetric valuation bound, including the cases of 3-exponents zero and one. [Earlier active/active check](affine-largest-prime-review.md) · [Prior order argument](affine-prime-order-descent-review.md)

If the largest joint prime is 487, the only support primes are 3 and 487, and \(v_3(\operatorname{ord}_{487}(10))=5\). Thus \(2v_3(d)\le7\), so \(81\cdot487\) is excluded symbolically as well as by the earlier finite test.

If the joint maximum is \(Q\) and \(d=3^hQ\), the verified support table gives \(M_3\le5\), whence \(h\le3\). Suppose \(h\ge2\). The input period has 3-valuation \(\max(2h-2,v_3(Q-1))=\max(2h-2,1)\le4\). Hence \(487\) cannot divide \(e\): its order \(486=2\cdot3^5\) would have to divide the input period. It also does not divide the specified \(d\). With 487 absent, every remaining support prime other than three has an order at the prime with 3-valuation at most one. The bound now gives \(2h\le3\), a contradiction. This includes \(d=9Q\) and every higher power-of-three multiple in the specified subfamily. The cases \(Q\) and \(3Q\) require their own arguments counted above. No result for \(7Q\), any unknown larger output prime, or a general affine construction follows. No Lean or official checker ran. [Exceptional-prime support and \(d=Q\)](affine-exceptional-q-review.md) · [Independent \(d=3Q\) test](affine-three-q-review.md)

| Frozen item | SHA-256 |
|---|---|
| [Three-grid theorem](../affine-positive/three-grid-cycle-obstruction.md) | 6bb773450d397b33570c2e50f4d3f9f6c90ba7f9c0896a9f5bf8e8d2e800460a |
| [Labelled graph enumeration](../affine-positive/three_grid_cycles.py) | 2b802a82ad1b85b23856c840a11b83bb2d76f1f6dfaa47446f9e1bd73bd5bfde |
| [Graph receipt](../affine-positive/three-grid-cycles.json) | dbd9f9a136052c3ecc4b6493d378483ee9a3205c62c9fb4956ff29c382c3019d |
| [Initial largest-prime review](affine-largest-prime-review.md) | b73d3f753be84dbfa87067cc391e716e12943c6e362b8690c1b1e68f5a9443ca |
