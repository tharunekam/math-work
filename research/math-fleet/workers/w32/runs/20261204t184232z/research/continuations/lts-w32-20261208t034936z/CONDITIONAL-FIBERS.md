# Sparse conditional-fiber refinement and independent comparable-block replay

Use the notation of SQUAREFREE-ERASURE-COVER.md (exactly one omission per block, independently variable orientations, primes in comparable dyadic intervals). For an arbitrary mask A, let F_j(A) be its nonempty fibers under projection onto all word choices outside block j. Write f for a fiber's actual cardinality. Fix b and its omitted p in block j. Equation (3) in the preceding proof restricts each fiber to at most nine erasing choices, and of course at most f actual choices. Thus define

    S(A) = sum_j sum_{fiber in F_j(A)} min(9, |fiber|).

For any B mask and positive odd scale u, the exact multiplicity cover obeys C_u <= |B| S(A). Therefore

    K(u) >= |B|/2 * max(0, 1 - S(A)/|A|).

Unlike the global-density estimate this uses actual occupied conditional fibers. If every block's average occupied fiber size is M_j=|A|/|F_j(A)|, a weaker simple bound is K>=|B|/2*max(0,1-sum_j 9/M_j). Hence the conclusion can hold even for globally exponentially sparse masks, provided each conditional block direction retains sufficient average occupancy. It does not hold automatically for arbitrary sparse masks with tiny fibers.

For the three-quarter mask in the comparable-block experiment, the two occupied outside-fiber counts are 18 and 24; each fiber has at least 9 points, so S(A)=9*(18+24)=378. With n=432 the refined lower is 27, whereas the global density bound was zero.

The separate replay reconstructs the coordinates via polynomial coefficient convolution of Gaussian factors, rational period divided by omitted rational product, and an independently expanded exact norm/dot formula. All 850,176 mixed pairs of the three comparable-block configurations reproduce the archived palette cardinalities, gcds, bad-edge counts, multiplicity cover, and largest unerased pin. The replay independently computes the occupied fibers and verifies the refined bound. The original enumeration observed at most one erasing candidate per conditional fiber; the mathematical bound remains nine. This is exact finite evidence and same-worker separate implementation, not external human review or Lean kernel verification.
