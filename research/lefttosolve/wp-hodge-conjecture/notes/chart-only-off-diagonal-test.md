# Chart-only criterion for the registered off-diagonal test

Source-level candidate, not a kernel verdict. This closes a small logical adapter in the one-way period comparison, conditional on the preceding staged arbitrary-lift factorization. It does not establish the Hodge decomposition or the existence of ambient representatives.

Use the exact two-clause Law in W863TestRestriction.lean (the fixed weight version of OffDiagonalTest): tangent closedness and unit-complex character scaling, with the same a,b everywhere. Define ChartLaw by imposing these clauses only on the Data d X immersion charts, at all their parameters.

For an arbitrary HolLiftInto g on a parameter domain of dimension e, choose the registered chart c centered at the projector point G(u), G = projPt composed with g. The previous arbitrary-lift argument gives p in c.U with c.geom(p) = G(u), and a complex continuous linear D such that

    A = D_R G(u) = T composed with restrictScalars_R(D),
    T = D_R c.geom(p).

For every vector w, T(Dw) = A(w); for every complex z, T(z Dw) = T(D(zw)) = A(zw). Applying chart closedness to the tuple D(v_i) proves the arbitrary lift closedness clause. Applying chart scaling to that tuple and using both identities proves the arbitrary lift scaling clause, without requiring that g be an immersion or that e <= d. The latter restriction in the earlier Law restriction lemma is unnecessary when X is smooth and this chart factorization is available. No change of the global character occurs.

Conversely every registered chart is itself a HolLiftInto in dimension d, so Law X d k implies ChartLaw. Combining chart sufficiency with ambient smoothness and the fixed unequal exponents of total degree 2k yields the precise OffDiagonalTest, not merely a real tangent vanishing test.

Implementation: W863ChartTest.lean (staging/relative-support) contains ChartLaw, law_of_chart, chart_law_iff, test_of_chart. It imports the previous staged W863ArbitraryHolLift and the existing W863TestRestriction. Their pinned kernel checks and the smoothness/type hypotheses in the intrinsic-to-ambient extension remain outstanding. To integrate this with intrinsic forms, prove the pullback identity on each registered immersion chart and exterior derivative naturality there. No source from the active stock checker is changed; no native theorem acceptance is claimed.

Observations: original Windows 47729970502 raw log contains W863_WINDOWS_STOCK for 83b5a558, exit 1, rejected, target OMA.R_wp_hodge_conjecture_R2.H2, with sorryAx in the failed audit. Original Stokes 47723481481 raw logs contain actual FacetEvaluation and PullbackRegularity compiler failures. Original Linux 47729970318 and scheme 47731455756 cancelled. Successor stock 48192546008, helpers 48192545989, projective comparison 48192546142 and resumed five-path census 48209845365 are queued. The historical source diagnostics are not a verdict on current repairs. No new run was dispatched to avoid duplicating the existing queued jobs. The pinned upstream statement fetch returned HTTP 429; the exact Law interface was read from current W863TestRestriction.lean, not freshly compared to canonical statement bytes.
