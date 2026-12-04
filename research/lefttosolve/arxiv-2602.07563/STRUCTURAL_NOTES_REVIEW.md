# Reviewed structural representations and scoped research status

2026-12-04. These notes support the still-open arxiv-2602.07563 research task. They do not constitute a complete finite-board zero-free proof.

## Exact rectangular interior-pivot transport

Source e6041bf62d58977f946f1c99c0361cf9930a0641 derives the entire physical transform with parameter-independent Poisson clocks at z_*=m+n-k. Root rechecked the physical pivot identity, U jump normalization cancellation, and the conditional independent V integrals. The common U jump multipliers cancel the no-death product exactly; every U stage still occurs once after extinction of the live V population. The retained exponential reward applies precisely between a V expiry and its own U expiry.

The displayed convergence condition Re w<ab/k is justified by the gamma tail of the last U arrival, since the sum of arrival times is at most k times the last. It matches the physical abscissa R-z_*=ab/k. At w=0, summation of the stick masses gives the stated GEM coefficients. Tilting by the product exp(-T_i) changes the independent gaps to rates n-j, and the affine coefficient identity v_j c_j=(n-j)/(a+j) gives the displayed recursion, including its continuous limit at a vanishing denominator.

Root ran the exact symbolic independent integration against the original physical backward flow on all five stated k=2,3 boards. Every rational identity matched as a function of w, and F(0)=1 in each case. This validates those finite checks; the general representation is supplied by the algebraic proof above. The representation alone does not exclude pivot zeros.

## Dense balanced limiting pressure

Sources 8eda5fc33e2742c5214f2ee47cb0abe5b8c1f769 and 9ad4e33bdae8db1dc592e3de3a9419b4b1dd9a29 give a limiting variational law, four scalar differential equations, and a fixed-interval equation. Root read both complete notes.

At fixed cutoff the pair functional is the exact empirical product average, with its diagonal included. Clipping the independent V overshoot makes the entropy variational proof finite-space approximable; the established real cutoff tails permit the scalar Laplace limit. The entropy midpoint argument uses positive conditional quantile transports and concavity of every minimum under the coupled interpolation. Equality forces both diagonal transport slopes to one; their supports start at zero, so the distributions and cutoff coincide. The endpoint density condition follows by a simultaneous U/cutoff dilation and one-dimensional integration by parts.

The two displayed first integrals give the four ODEs and their endpoint values. In fixed x coordinates, f and g satisfy the stated integral equation. Root checked the pressure derivative reduction: vQ'=2 integral(XY)dt-1, dx=YE dt and X=E+vf give Q'=2 integral f/E dx. The norm-two contraction near v=0 has the stated bounds. All these statements concern the limiting pressure; they are not a replacement for a finite-rank complex saddle.

Source 5271a5b8891e606c17439d7ce705af8e4fede0e8 continues that pressure to a neighborhood of the closed left half disk. Root checked the coercive split, the invariant norm-four ball, all three integral majorants, and the normalized pressure denominator. The exact checker 4a2d82e562cc3396ed294ad46c0360c8b5ce0eba was independently rerun by root and the reviewer. Every one of the 1024-by-1024 continuous interval enclosures passed. Integer inequalities, not printed floating-point summaries, establish the strict margins.

In the code, right and left quadrature maps are coordinatewise increasing; the endpoint bounds on r give an upper w and lower denominators. The lower rounded average of f_0 and lower s/X supply the correct upper common multiplier. All accumulated products and divisions round outwards. Uniform strict slack gives a convex open parameter neighborhood and a single-valued primitive. This removes one possible limiting obstruction but says nothing by itself about other saddle contributions or isolated finite-rank zeros.

## Guards against invalid inferences

The inverse-Borel countermodel 5535f09ad4e2c03b650eb197139a25169e60d35a has the exact cancellation at w=1+i sqrt(23/3): the numerator product is 24-29t^2+i(46t-6t^3), giving -595/72 after division by 24. The chosen mixture then vanishes at |u|^2=23/26. Its failure of the actual unweighted occupation/prefix law is explicitly retained, so it is not a matching counterexample.

The density-quotient note 720239feb91d60afe3be7b806ef2e0ba20942048 records the physical observable quotient, an unsuccessful natural Gram, and the precise limitation of a positive surplus-shift Schur kernel. Root checked the differential intertwining and the metric-obstruction implication of the displayed canceled/noncanceled unit pole. The explicit original state-matrix witness is author-supplied; no independent full matrix multiplication is newly claimed here. A positive complex Hilbert-space kernel does not make its bilinear diagonal nonzero.

A root attempt to rederive a weak-coupling saturated result from the conditional-minimum forest expansion was stopped on discovering the already proved n=k,m>=18k theorem. The later uniform Ck proof already uses the needed physical cancellations. These notes preserve dependencies and exclusions to avoid repeating that completed work.

