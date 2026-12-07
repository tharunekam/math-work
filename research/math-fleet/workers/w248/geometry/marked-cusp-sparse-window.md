# Only subpolynomially many small-vector incidences fold at the sharp radius

Let α=((3+√13)/2)^(1/4). At every sufficiently large modulus n, consider **all** signed integral products W of length ≤D for which some nonzero integral columns u,v satisfy Wv≡u mod n, Wv≠u over ℤ, ||u||₂,||v||₂≤n/2 and ||u||₂||v||₂≤H. Put D≤2 log(n)/log α+h, and suppose H≥1. With b=1+max(h,0)+log H, the number of such integral matrices is at most

    exp(O(b log(2+D/b))).

The same estimate holds for the number of *literal projective strings* of length ≤D admitting either sign as an exceptional integral lift. The original signed literal strings have the additional possible factor 2^(D/4+O(b)). These bounds are uniform and count across the whole family of allowed vectors jointly. Counting the vectors themselves as separate witnesses would be a different quantity.

For fixed H and h=O(1), only polynomially many in log n integral matrices can produce any such fold. If h=o(log n) and H=n^o(1), the count is n^o(1). On the entire fixed marked fibre {g:gv=u mod n}, the reached points comprise at most O(D) exact integral transporter solutions and this exceptional set. In particular the number reached on each signed translation circle is only n^o(1) at 2 log(n)/log α+o(log n), including the sharp additive window where the first nonpure incidences can already occur. The two positive and negative circles separately contain n points. At the fixed threshold h=O(1) the exceptional bound is polylogarithmic; the proof does not give an exponent universal in h and H.

## The longest digit and the norm defect

Let M=||W||₂, and K be the length of the largest positive R,L run of its canonical core. Two intermediate bounds of 7cfe50fb0a9c5f1d220ff6ce4694407abf0d5db7 are essential. primitive-vector-congruence-injectivity.md gives n²≤8H(K+3)M for any genuinely nonintegral incidence. The single-digit charge in uniform-translation-circle-injectivity.md gives

    M≪α^D (K+1) α^(−K).

Indeed a run of length K costs K+1 in positive normal form, has norm ≤K+1, and all other run norms satisfy the universal sharp exponential bound; the endpoint discrepancy is bounded. Empty cores may be treated by increasing the fixed constant (and produce no large folded incidence here). Combining with the upper radius gives α^K≪Hα^max(h,0)(K+1)(K+3). Taking logarithms, or bounding the logarithm of the quadratic by K log(α)/2+O(1), yields K=O(b). In particular

    D log α − log ||W||₂ ≤ max(h,0)log α + log(8H(K+3)) = O(b).

A bound by K≤D alone introduces a spurious log D loss precisely in the fixed-window case.

## Counting actual spellings

Take any projective string witnessing the above W up to sign. Append a word E of length at most two chosen from I,S,T,ST so that |tr(WE)|≫||W||₂; their trace functionals span the dual of the real matrix space. Thus this actual circular spelling has spectral defect O(b). By the bounded-cost bad-letter estimate 06c13196c28a7ca756e63f8680d3df13bcc87d01 (also used in rational-target-quasipolynomials.md), apart from O(b) marked letters its successive intervals follow phases of the optimal eight-letter translation/rotation word. Short cancellations at the join are included in this estimate. Remove the bounded suffix E. The same description holds for the original projective string.

Choosing at most Cb exceptional positions in a word of length ≤D and the phases of all intervening intervals costs at most exp(O(b log(2+D/b))); use the binomial entropy bound for b=o(D) and the trivial full alphabet estimate otherwise. The choice of total length is absorbed, since b≥1. Each complete phase period has two rotations out of eight, so each projective string has at most D/4+O(b) rotations. There are two signed choices per rotation. Distinct integral matrices are bounded by this projective string count times two; this supplies the first estimate without a signed-multiplicity factor.

For fixed primitive u,v, all integral exact solutions Wv=u form a coset of a conjugate of the translation group. The parameter range among solutions of length ≤D has diameter ≤2D by the stable integral length of a conjugated Tᵏ. This proves the assertion for the full fibre and both signed circles. The matrix count cannot be replaced throughout by a constant: the third-translation construction 06f0acc9dffd9a4f21421881a273e6d6e4ac52c9 has 6j−2 different integral matrices at 16j+1 mapping to one genuinely nonintegral translation at levels nⱼ≈α^(8j). The separate halfword pressure result fa8b43b90dcd26e972d33f59eb953779a332c286 extends the n−o(n) missed-circle conclusion to the larger multiplicative threshold 6.81658 log n.
