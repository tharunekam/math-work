# The exact short geometric-chain relations and all rational slopes

Let h≥2, and let p>q≥1 be coprime. This continues [StationaryDilateWordProfiles.md](StationaryDilateWordProfiles.md) to the full range of coefficients. For a set A write kA for the k-fold sumset with repetitions and 0A={0}.

If p+q≤h, a B_h set has at most one ordered representation of every integer n=p x−q y. Indeed two representations give equal (p+q)-sums p copies of x and q copies of y' versus p copies of x' and q copies of y. Padding and uniqueness give equality of multisets; since p>q all p copies cannot be matched by the q slots if x≠x'. Hence all normalized first-level profiles vanish.

For p+q>h define S=max(0,floor((h−q)/(p−q))) (put S=0 for p>h). On a given B_h row A call an integer word admissible when each contiguous subword s_0,…,s_(l−1) of length 1≤l≤S satisfies
```
Σ s_i ∉ D_l(A),       D_l(A)=(h−q)A−(h−q−l(p−q))A .
```
The full-mass joint power profiles of an arbitrary B_h row are laws of the weighted label sums T_j from the preceding note for a stationary process supported on these admissible words. On a single suitably constructed extension A of any finite B_h prefix, this description is exact, simultaneously for every p,q: every such stationary law gives the indicated joint limits. For an individual n put
```
t_A(n)=min{1≤l≤S : l n∈D_l(A)},   or infinity if there is no such l.
```
Every row has limsup_N r_n(N)/N≤1−1/t_A(n). The same single constructed row attains equality for every n and every p,q with p+q>h. When (p,q)=(h,h−1), S=1 and D_1(A)=A, and when p>h there are no forbidden sums.

## Exact finite coefficient lemma

Put C_i=q^(L−i)p^i. Suppose a nonzero signed vector d has Σ d_i C_i=0 and both its positive and negative coefficient masses are at most h. Apart from sign, shifting positions, and zero padding, every such vector is exactly
```
(p, p−q, …, p−q, −q)
```
with a positive endpoint and a negative endpoint l positions apart, 1≤l≤S. Conversely each displayed vector is such a relation. In particular the two fresh multiplicities of the primitive relation are a=q+l(p−q) and b=q. Their sum exceeds h.

Indeed F(X)=Σd_i X^i has root p/q. By the primitive linear-factor lemma over Z[X], F=(p−qX)U with integral coefficients u_i (take u_i=0 off their finite support), so d_i=p u_i−q u_(i−1). If U has both signs, the start of a positive run contributes at least p to d's positive mass and the index immediately after a negative run contributes at least q. If they coincide the single index contributes both amounts. This contradicts h<p+q. Reverse the sign to make U nonnegative. The sum of d up to any i is p u_i+(p−q)Σ_(j<i)u_j; thus any u_i≥2 would give positive mass at least 2p>h. Every coefficient is therefore 0 or 1. Two distinct positive runs would give two starting coefficients equal to p, again impossible. Hence U is the indicator of a single consecutive interval. Its boundary and interior yield precisely the displayed vector. When p>h it has no possible length.

## Necessity of every forbidden word

On a path p x_i−q x_(i+1)=s_i of length l, summing the equations gives
```
p x_0+(p−q)(x_1+…+x_(l−1))−q x_l = Σ s_i.
```
Suppose x_l differs from all its predecessors. Membership of the right side in D_l(A) would extend this to an equal h-sum. Equality of multisets is impossible: all a positive fresh copies would have to fit among the h−q old slots on the opposite side, while a+q≥p+q>h. Consequently an actual path with distinct sites always has admissible words. For a fixed word, paths repeating any site at two fixed positions number at most one: the corresponding subpath fixes a value under an affine map of slope (p/q)^k unequal to one, and the prefix is injective. Thus removal of the finitely many repeated-site sources costs o(N) for a fixed word. The partial permutation proof in the stationary profile theorem now gives probability zero for each forbidden word. This applies to the final global D_l(A) even when its witnessing old sites are later than the path.

For a constant symbol n all directed edges belong to disjoint paths, except for at most one fixed site. On either side of its affine fixed point the map moves strictly away from it, hence no other directed cycles occur. A path cannot have t_A(n) consecutive edges. Counting edges versus vertices on each component gives r_n(N)≤(1−1/t_A(n))N+1 for every finite prefix, also when the obstruction witnesses lie beyond that prefix.

## Sufficiency and construction

The chain parametrization x_i=c_i+p^i q^(L−i)u from the preceding note realizes any prescribed word at the level of the adjacent equations. For equal h-sums from the old row and the new chain, cancel common new sites. A nonzero parameter slope rules out at most one u. When the new signed coefficient vector vanishes, old uniqueness settles the equality. In the only remaining zero-slope case the coefficient lemma gives one consecutive interval, with counts a,b. The old sites must realize its symbol sum in (h−b)A−(h−a)A, padding both old sides by the same old value if common terms had been removed. This is exactly D_l(A). Thus an admissible finite word can always be appended, and arbitrary independent subsets of its path remain safe for the usual companions because such subsets omit an endpoint of every adjacent pair. A finite initial empty prefix can first be extended to a singleton. The signed-slot bounds for nonzero slopes and the near-greedy height bound are unchanged.

Schedule all finite lists of finite words of a common length, with rational mixing weights, on each p,q. At a stage test the desired words against the current old row before appending each chain; a blocked request may be skipped. Every request whose words are admissible for the eventual A stays eligible, by inclusion. Use sorted parameter scans across different words, with extra spacing exceeding twice their largest absolute offset to preserve separate level ordering and universal half-relative grafts. Length, alphabet and total task overhead may grow as slowly as required by the chosen near-greedy envelope. Each still-eligible fixed list is revisited with arbitrarily many repetitions. The upper cubic peaks can also be retained by the preceding field resets.

To realize a stationary law on admissible words, approximate its cylinder frequencies by a rational mixture of genuine length-L sample blocks from its support. These blocks are placed in different paths. Their boundary edges are simply absent, avoiding any requirement that unrelated admissible words concatenate. For a countable alphabet take a finite collection of long sample blocks whose empirical distributions approximate the finitely many cylinder tests in question (independent sampling or finite approximation of the block law suffices). Increase L and the batch's ratio to the previous rank. The genuine path computation produces all desired weighted-word profiles at the resulting endpoints; equivalently use the same finite-alphabet source-overlap bound as in the preceding theorem. The pure word (n,…,n) of length t_A(n)−1 is always admissible. Repeating that fixed length at dominant endpoints gives at least its internal-edge fraction 1−1/t_A(n), with the case t_A(n)=1 immediate. When t_A(n)=infinity use arbitrarily long pure words. The preceding necessity gives equality in all cases.
