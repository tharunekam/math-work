# Pencil-factorized suppression and deviation-sensitive entropy obstruction

Continuation of ../suppression-entropy/SUPPRESSION_ENTROPY.md. The old 3-flat Shearer argument treated all 21 normalized local edges at once. The following exact quotient grouping and overlapping-pencil stability argument give a stronger universal asymptotic deficit, at least 0.1551709757 bits per normalized graph edge (previously 0.1280257104), and an exact finite bound depending on the fraction of nonzero old syndromes. These are research results about the nonlinear one-dimensional lift, not a solution or external originality claim for Erdős 161(i).

## 1. Seven-state blocks and exact quotient grouping

Write V=F_2^m, N=2^m, m>=3, fix the normalization vertex b=0 (translate coordinates for another b). Normalize g by vertex switches so all its edges incident to 0 vanish. For each linear 2-space U, the three edges among U\{0} form one block. Every normalized graph edge belongs to exactly one block, since distinct nonzero x,y span a unique U. Thus the number B of blocks is (N-1)(N-2)/6, and the number of normalized edges is 3B. On the anchored affine plane U, its three triangle parities through 0 are precisely these three edge bits. Their XOR is the fourth parity. Full suppression of the old template t therefore forbids precisely the block (t(U),t(U),t(U)). There are seven allowed states, with a distinguished complement state (1-t(U),1-t(U),1-t(U)).

Choose nonzero l. The pencil P_l consists of all U containing l. Its cardinality p=(N-2)/2. If U does not contain l, then W=U+<l> is the unique 3-space containing both U and l: the sum has dimension 3, hence equals any such containing 3-space. Each 3-space containing l has seven 2-spaces, exactly three containing l and four not containing l. It follows that the B-p nonpencil blocks partition into q=(B-p)/4=(N-2)(N-4)/24 disjoint groups of four, one for each W containing l. The other three blocks of W lie in P_l. This is an exact partition, not a fractional entropy cover.

For a local pencil key a (the nine fixed bits on the three pencil blocks of W), let C_{W,l}(a) count the 12-bit completions on its four other blocks that suppress all 14 affine planes in W. Let F_l(t) be the family imposing only the full suppression conditions on the anchored 3-spaces W containing l; other affine planes need not be suppressed. Then the exact count of normalized graphs in this relaxation is

    |F_l(t)| = sum over a in the 7^p admissible global pencil states
                    product over W containing l of C_{W,l}(a restricted to W).

Indeed after fixing the common pencil, the remaining coordinates are disjoint across the factors. This is a seven-state partition function on the nonzero points of V/<l>: the three pencil blocks of W correspond to the three nonzero points of its quotient 2-space. In particular the single-pencil relaxation is *never empty*, for any t. The next subsection proves that every admissible local key has positive completion count; hence every admissible global pencil extends in this relaxation. Any impossibility argument must use constraints coupling different pencils or further affine planes.

## 2. Conditional local counts, exact audits and gauge

For W of dimension 3, identify its seven 2-spaces with their nonzero normal functionals n_U in W*. Define syndrome s=sum_U t(U)n_U. The line-coboundary map f -> delta f, delta f(U)=sum_{x in U\{0}} f(x), has rank four: its kernel consists of additive f with f(0)=0, of dimension three. The normals through any fixed nonzero x are the three nonzero elements of its annihilator, summing to zero. Thus every coboundary has syndrome zero, and the syndrome map is surjective because its seven normals exhaust W*\{0}. Its kernel is exactly the coboundary image.

Adding f(x+y) to the original graph and renormalizing at 0 adds delta f(U) to all three bits of each block U. Simultaneously add delta f(U) to t(U). On any affine plane of direction U every triangle parity changes by delta f(U), so all suppression conditions are preserved. The relative complement-state indicator is invariant. GL(3,2) permutes the seven pencils and acts transitively on nonzero syndromes. For a fixed l it is transitive on the nonzero functionals vanishing on l, and on the functionals not vanishing on l. Hence there are three local pencil types, represented by t=0, t=1 on the first pencil line, and t=1 on a line outside the pencil. The exact maxima of C are

    zero syndrome:                        1257
    nonzero syndrome with s(l)=0:        1150
    nonzero syndrome with s(l)=1:        1059.

Each type has exactly 7^3=343 positive keys among 512. The sums over keys are 325311, 321618, 321618 respectively. audit.js independently computes *all* 128*512 profiles in a fixed pencil, classifies all 128 signings by syndrome, and reproduces all 512 entries for each of the three representatives by inclusion-exclusion. For this second method, choose a set S of forbidden affine-plane events. Each event contributes three triangle-parity equations (the fourth is dependent). Eliminate the twelve unknown edge bits, leaving affine consistency conditions on the nine fixed bits. A consistent rank-r system contributes (-1)^|S| 2^(12-r) to that key. This is independent of graph enumeration. The exact profiles and local-max keys are in audit-receipt.json. All 65,536 key/template pairs and the unique quotient groups in dimensions 3 through 7 were checked.

## 3. Simultaneous-pencil conflict and stability

For a normalized local graph h that suppresses every affine plane in W, let a_l(h) denote its pencil key and define

    J_t(h) = product over the seven l in W\{0} of C_{W,l}(a_l(h)).

The naive product of the seven separate maxima is attainable for zero syndrome: J0=1257^7=4958461480601338064793, uniquely at the relative complement graph (all blocks in their complement states). For nonzero syndrome the separate maxima are *incompatible*, and the joint maximum is instead

    J1=1379233437259898448000 < 1150^3 * 1059^4=1912834347387910875000.

joint-audit.js verifies this by enumerating the normalized graphs in a conventional edge order, constructing each of the seven exact conditional profiles, then computing their products with BigInt. It finds 12 maximizing graphs for the canonical nonzero syndrome. The invariant statement follows from the gauge and GL symmetries above.

Define r(h) as the number of the seven local blocks not in their complement states. A further block-first enumeration, stability-audit.js, gives the exact maximum of J_t at every r and syndrome class:

 r       zero syndrome                 nonzero syndrome
 0       4958461480601338064793        impossible
 1       3244671238169901198708        impossible
 2       2313044124097479763284        980910313694304000000
 3       1746337249150098141600        1023070670454935872000
 4       1331602520719432089600        1190293121778003600000
 5       1182494395501549977600        1344613610694627772800
 6       1060127645511203942400        1379233437259898448000
 7       943380720149456280744         1332853412744612880000

The following particularly convenient exact rational inequality holds for every admissible h, where e=1 for nonzero syndrome and e=0 otherwise:

    J_t(h) * 6^r * 28^e <= 1257^7 * 5^r * 27^e.

It was checked for every one of the 646929 admissible local graphs in the two canonical classes; no floating-point comparison is used. The exact maxima and multiplicities are in stability-receipt.json. The separate enumerations use two different edge orderings.

There is also a direct, non-enumerative proof of the impossible r=0,1 cases for nonzero syndrome. Gauge t to a single signed plane L0=span(a,b), and put c=a+b. The complement graph has edges among {a,b,c} equal to zero and all other nonbase edges equal to one. Its plane L0+x disjoint from 0 has all four triangle parities one, violating suppression because t(L0)=1. Repairing it must change an exterior edge, say xy where y=x+a after relabeling. This edge belongs to the block U=span(a,x). If U is the only changed block, xy must change to zero. Consider the affine plane {b,c,x,y} (b+c=x+y=a). It has direction different from L0, so template sign zero. Its two within-pair edges bc and xy are zero and all four cross edges remain one: the only other edges in U are ax and ay, not in this plane. Every triangle parity is zero, giving another violation. Thus at least two blocks must deviate. This implies the global necessary condition delta >= 2 beta/7 below, without relying on the enumeration.

## 4. Universal entropy theorem

Let M_t be the number of unrestricted fully suppressing graphs, and assume nonzero. Normalize at 0; there are exactly 2^(N-1) unrestricted preimages of every normalized graph. Choose G uniformly from the normalized family and write H=H(G)=log_2 M_t-(N-1). Let delta be the mean, over its B blocks, of the probability that G's block is not the complement state. Set

    f(delta)=h_2(delta)+delta log_2(6),

with the conventional continuous endpoint values. Each block has only one complement state and six other allowed states. Conditional entropy on this two-way split and Jensen give

    H <= B f(delta).

For any fixed l, condition on all p pencil blocks. The remaining coordinates partition into the four-block groups indexed by W containing l. The entropy chain rule and subadditivity (no independence assumption on G) give

    H <= H(G restricted to P_l) +
         sum_{W containing l} E_G log_2 C_{W,l}(a_l(G restricted to W)).

Average over all N-1 nonzero l. Every block appears in exactly three pencils, so the first term averages to at most p f(delta). Every W appears in seven pencils and there are (N-1)q/7 such W. Thus

    H <= p f(delta) + (q/7) E_{W,G} log_2 J_t(G restricted to W),

where W is uniform among linear 3-spaces, independently of G. Write beta for the fraction of W with nonzero syndrome. Each block appears in the same number of 3-spaces, so E_{W,G} r(G|W)=7 delta. The direct two-deviation lemma gives 7 delta >= 2 beta. Using the joint maxima and then the rational deviation inequality, respectively, yields both inequalities

    H <= p f(delta) + (q/7) [(1-beta) log_2 J0 + beta log_2 J1],
    H <= p f(delta) + q log_2 1257
                       - q delta log_2(6/5) - (q beta/7) log_2(28/27).

Together with H <= B f(delta), these are finite, simultaneous, syndrome-sensitive necessary bounds. They may be tightened further by optimizing the exact table of eight conditional maxima under the two mean constraints beta and 7 delta. The simple closed-form consequence below needs no numerical optimization.

If delta<=3/5, then f is increasing on [0,3/5] (its derivative is log_2(6(1-delta)/delta)), and f(3/5)=log_2 5+1/5. Hence H <= B(log_2 5+1/5). If delta>=3/5, use f(delta)<=log_2 7 and discard the nonnegative syndrome penalty to get

    H <= p log_2 7 + q [log_2 1257 - (3/5) log_2(6/5)].

Consequently for every t and m>=3,

    H <= max{ B(log_2 5+1/5),
              p log_2 7 + q[log_2 1257-(3/5)log_2(6/5)] }.

Take the minimum with the previous 3-flat Shearer bound for small dimensions. As m tends to infinity, p/B tends to zero, q/B tends to 1/4. Dividing by 3B, the two bounds on entropy per normalized edge tend to 0.8406426983 and 0.8448290242 respectively. This proves the uniform asymptotic entropy deficit of at least 0.1551709757 bits per normalized edge. Independently, the syndrome-sensitive joint-max bound alone has asymptotic deficit 0.1420192554 for beta=0 and 0.1639957542 for beta=1, linearly interpolated. The exact rational inequalities, rather than the displayed decimal approximations, are the theorem.

## 5. Scope and next route

These arguments strengthen the all-anchor suppression obstruction, including high-rank/high-degree graph ensembles, and identify the exact quotient-line partition function underlying one pencil. They do not rule out a specifically engineered low-entropy graph, do not decide the diagonal triple Ramsey exponent, and do not complete the prize root. The local count tables are independently computed, not yet fully kernel-formalized. The Lean companion checks the direct local one-block obstruction and exact rational table arithmetic only, not the full enumeration or entropy inequalities.

Next: for a higher-dimensional subspace H, partition the 2-spaces disjoint from H by their 2-dimensional image in V/H, each fiber having 4^dim(H) graph-of-linear-map complements. Unlike a single pencil, multiple pencil constraints couple these fibers. Investigate whether the exact 7-state local partition function and the nonzero-syndrome two-deviation condition force further global suppression constraints or a constructive high-rank low-entropy lift. Do not mistake a one-pencil relaxation for full suppression. No official root checker or upstream claim.
