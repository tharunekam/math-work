# A finite dictionary obstruction and local law for the complete positive-gap set

For any finite n-site F inside any ordinary B3 row A⊂ℤ, put E=D⁺(F), D=D⁺(A). For a finite set T⊂ℤ∖{0}, define the missed set

    M(F,T)={e∈E : e+t∉D for every t∈T}.

Then, simultaneously for every F and T,

    |M(F,T)| ≥ n(n−1)/2−4n|T|/3.                              (1)

If T consists of signed native gaps of A, replace 4/3 by 1. Proof: Sidon gives |E|=binom(n,2). Sum SharpAmbientGapOverlap.md over the distinct offsets. No condition on the magnitude, direction, distribution or method of selecting the offsets is needed. Endpoints producing the translated digit may lie arbitrarily far outside F.

For F indexed by an increasing list of naturals, Erdos41.GapDictionaryBudget.bound proves the equivalent cleared-denominator inequality for any list of exception pairs. It is checked by Lean from the list-triple B3 predicate, actual source site membership, and the definition of the complete positive gap set.

## Local observation from a typical actual gap

Let F vary arbitrarily with |F|=n→∞ in any sequence of ordinary B3 rows, finite or infinite. Choose a uniformly random pair of different F-sites and root the ambient binary D-sequence at its positive difference. On **any moving mask** T of k nonzero coordinate offsets, the probability of seeing an occupied coordinate off the origin is at most 8k/[3(n−1)]. The rooted sequence therefore equals a lone occupied origin on every o(n)-size mask with probability tending to one. This includes the two-sided integer interval of radius o(n). On every fixed collection of coordinates the rooted law converges to the sequence with exactly one occupied position. For an infinite row, infinitely many true positive gaps are isolated on both sides by intervals of any prescribed length.

The o(n) hypothesis is sharp in order, even for a uniformly prescribed source F in an infinite row. Write F={a_1<…<a_n}; choose one ambient point x above F. The shifts x−a_j, 2≤j≤n, translate every e=a_j−a_i into x−a_i∈D. The m shifts associated with the m largest source sites already see at least m(2n−m−1)/2 of the source gaps. Comparing to (1) shows that for every infinite row and every F, the worst moving-mask probability is comparable to min(1,k/n). This last lower assertion is about adversarially selected masks which may depend on F, rather than a lower bound for any fixed geometric mask.

## Lossless and approximate descriptions of a prefix

Let B be the exact binary word of D on [1,L]. Take F⊂A∩[0,L], including F=A∩[0,L] if finite. Every native F-gap is in the word. Suppose all but s of these occupied offsets can be explained by *some* nonzero source displacement from a common dictionary T: for each explained e one of e+t, t∈T, is occupied in the actual ambient D. Then (1) bounds binom(n,2) by 4n|T|/3+s. Source displacements may depend on every observation; no translation-invariance of a decoder is assumed. In particular the same bound applies if a zero-preserving Boolean rule on a shared translated mask predicts the whole word with s false negatives on native labels. When T=o(n) its predictions miss almost every one of those native observations.

Suppose B is partitioned into z phrases, each either one literal or a substring copied at a different position of the true sequence. Copied phrases may overlap their sources; their sources need not be in the prefix. There are at most z distinct nonzero copy displacements and at most z literal exceptions. Thus

    z ≥ 3n(n−1)/(8n+6).

The same statement holds for an overlapping cover by z copied intervals or literals. If E0 copying errors are allowed on positive native digits, replace the right side numerator by 3n(n−1)−6E0. This gives a sufficient condition for the original zero liminf: cofinally on prefixes [1,L] there are o(L^(1/3)) copy displacements and o(L^(2/3)) native errors along the same subsequence. Indeed any opposing positive lower cubic count forces n≫L^(1/3), contradicting (1). Taking s as the total number of copying errors, which is easier to observe, suffices as well.

For a binary straight-line grammar with g concatenation rules, expand its derivation tree from left to right, expanding the first visit to a rule and copying the entire generated string on every later visit. Acyclicity ensures that a previous occurrence of a nonempty string is finished before it is used. There are at most g expanded binary nodes and at most g+1 leaves, each a copied phrase or a literal. Thus g+1 obeys the same bound as z. With additional run-length rules X→Y^k, expand the first copy of Y and copy the remaining k−1 copies in one self-overlapping phrase, so the bound in terms of the total rule count still holds. These arguments also apply to ordinary overlapping Lempel–Ziv descriptions: if a phrase appends a fresh literal to its copy, split that phrase in two, changing the bound by a factor of at most two.

The linear dependence on n is sharp for ordinary unrestricted rows. Take A={4^i:i≥0}; uniqueness of base-four digits 0 through 3 gives B3. All its positive gaps ending at 4^j lie in a disjoint ordered cluster [4^j−4^(j−1),4^j−1]. Within that cluster there is one new first gap, a zero run, and a suffix equal to the entire preceding cluster translated by 4^j−4^(j−1). Between consecutive clusters there is just one zero run. Each zero run requires at most one literal zero and one overlapping copy with displacement −1. Each cluster and connecting zero run therefore requires only a bounded number of phrases, including a partially completed final cluster by truncating its last phrase. Thus prefixes with n sites indeed have O(n) phrases. This row is sparse and gives no example with positive lower cubic density.

## Arithmetic progression descriptions

If D on [1,L] differs in at most ε sites from a disjoint union of k finite positive-step arithmetic progressions in that interval, then

    binom(n,2) ≤ 4nk/3+k+ε.

Every native gap in the approximant has a successor along its own progression unless it is the final term (at most k exceptions). A successor in the approximant but outside D is a false positive, charged at most once because the progressions are disjoint. Missing native sites are false negatives. The combined count of these two types is at most ε, and the distinct progression steps cost at most k in (1). Consequently o(L^(1/3)) disjoint progressions and o(L^(2/3)) total errors along a common sequence force the original liminf zero. In this assertion the steps, starting positions and lengths can vary independently with L. This covers exact periodic models as well as disjoint progressions with mutually unrelated periods.

One can drop disjointness for *exact* covers by arithmetic progressions contained in D or allow the error bound k times the number of false positives plus the number of false negatives. More generally if S⊂D is finite and nonempty and m=|E∩S|, then m|S| counts pairs (e,s) with e∈E∩S and s∈S. Their difference 0 receives m pairs, each nonzero difference at most 4n/3. Hence m(|S|−1)≤(4n/3)(|S−S|−1). In particular covering a positive fraction of E by sets with bounded difference-set doubling requires order n parts (unless singleton pieces already outnumber this). Both the density criterion and the gap-rooted law concern actual integer positive differences.
