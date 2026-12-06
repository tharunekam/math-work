# A narrow interval for the minimum Vega16 density

Among all nonnegative, normalized real weights on the registered graph giving every independent set mass at most 2/5, the minimum ordered edge density lies between 0.246430945 and 37/150. The interval width is exactly 141433/600000000, less than 0.000236.

The lower bound 197144756/800000000 uses the integer identity from UNIFORM-DENSITY.md, with the alternative certificate in near-minimum.json. The 130 terms use 38 signed rows exclusively as squares. All 256 coefficient comparisons were independently replayed using arbitrary-precision integers, rebuilding the graph directly from its defining formula. The argument applies to the whole weight polytope, including its boundary, and uses no core or orientation hypothesis. Run `node check-density.mjs near-minimum.json`.

In the original vertex order, the integer upper witness is

    (2,3,2,2,3,2,3,3,0,0,1,0,0,1,4,4).

Its sum is 30, its largest independent-set mass is 12, and its ordered energy is 222. Normalizing gives 222/900=37/150. This also lies in the closed heavy, canonically oriented region; the strictly positive linear region approximates it by convex mixtures with an interior weight. The exact optimum between the certified endpoints remains open in this computation.

The certificate discovery used a linear relaxation on quadratic coefficients and successively added squared integer linear forms. The real proof needs only the entries of the final certificate, the graph definition and the displayed upper witness.
