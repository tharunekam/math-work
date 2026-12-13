# Review, exact exceptional labels and experiment receipt

Research-only continuation. All calculations below concern attained mixed Euclidean squared distances of actual disjoint balanced Gaussian integer point sets, not an upper envelope. No root proof, official acceptance, or filing.

## Independent arithmetic replay

The JavaScript BigInt source experiment.js and Python replay.py separately generated points and enumerated every cross pair. The latter uses SymPy primality/modular square roots, Gaussian division for the positional weights, and direct polynomial evaluation of every switch target rather than only interpolation. In all 19 records they agree byte-for-byte, including n, K, exact extrema, sorted-palette 127-bit rolling checksum, primitive gcd, subperiod, and maximum/minimum pinned multiplicities in A. Result Git blob 81bb4a480457a9df12b2f88c7ff5439b112d98c7, SHA256 f587cc330918e523a868898e3a781247ad5e04c63cb535fb95087f3a8b080107. Local executed Python source SHA256 3d16f37adcb18dfcd3ebd6a2120d32f4a646985be0b43c75985b4c7095a2cbbb, Git blob fef4f4059068babe5fa7e389f55fd8f74ceca4bf. Six high/low pairs of triangle parameters are identical because the CRT modulus is already enormous: only 13 distinct parameter configurations in the 19 records. In particular this batch alone is NOT an independent low-height comparison.

The low-height sweep fixes unscaled nodes z_j=j+i(j²+1), b=3,4,5 and examines each T in [-250,250]. Both low-search.js and low_search.py independently check primitive odd norms, pairwise coprimality, actual disjointness, balance, radius < sqrt(P), primitive palette gcd, all n² mixed edges, and actual norm factor blocks. All 257 accepted parameter cases match byte-for-byte. 128 b=3, 69 b=4, 60 b=5; respectively 21,632, 110,400, 878,460 complete mixed edges. The other 1,246 candidate cases failed primitive-odd or private-block conditions. Git blob 96e927a47bb5535d896ccdef2e0d6fe229283ca0, SHA256 840a1f980b8a7bfe35f2e3a47f24d101d4a9fe129f805907bee34f7543dfc3a2. Local executed Python source SHA256 882311fb0f7f867d8c216e4ca1d6f50d21483ec50b2010ecf50ff9bb6ed36eae, blob 7e3382d71be5c00b1e437d4054a71870893ed133.

Combined 276 experiment records, 270 distinct parameter configurations, 3,794,581 mixed edges per implementation counting repeated controls, 2,451,010 excluding the six duplicated high/low records. All accepted configurations primitive and radius < sqrt(P). No global optimality claim.

## Exact nongeneric scalar mergers

Exactly one low-height case has fewer actual labels than the same abstract high-height triangle mask. At b=3,T=0 the private norm blocks are 5,29,109 and P=15805. There are 13 points per color, K=62 rather than 64 formal polynomial norm classes. SymPy expanded all 169 mixed pairs and grouped the norm polynomials by actual evaluation. Both exceptional labels have distinct formal polynomial norms; all other labels have one norm class.

For label 5017:
- actual edge 0 to -61-36i, word (0,0,0) to (i,1,i), norm polynomial 5X^4-44X^3+458X²-756X+5017;
- actual edge -25+25i to -61-36i, word (0,1,1) to (i,1,i), norm polynomial 5X^4-54X^3+454X²-1678X+5017.

For label 1417:
- actual edge -24-8i to -35-44i, word (0,i,1) to (i,0,0), norm polynomial X^4-12X^3+94X²-564X+1417;
- actual edge -24-8i to -60-19i, word (0,i,1) to (i,1,1), norm polynomial X^4-2X^3+98X²+358X+1417.

Thus the first merger occurs at a common B pin and the second at a common A pin. These are actual beyond-polynomial collisions, not merely an overlap of conditional envelopes. They have no amplification established; all accepted low-height masks have maximum pinned multiplicity two in A, and larger cases never improve the high-height count.

## Proof review

The norm-polynomial identity follows by multiplying G/g_j and scaling variable T/M; conjugation fixes the evaluation variable. The integer Cauchy bound applies because the norm polynomial difference has integer real coefficients. Root allocation count uses multiplicities, not an assumption of squarefreeness; unit digits force the otherwise continuous phase to one of four Gaussian units. Triangle edge multiplicities count actual ordered ambient pairs, so arbitrary coupled masks can only decrease these counts. Hoeffding controls ambient bad pairs before restricting to masks. The density threshold alpha<1/900 is strict and ensures the bad-edge fraction is negligible compared to delta²; the certified growth exponent is strictly larger than 1/900. The CRT construction requires finite excluded prime sets and large T, no uniform height claim. Norm pairwise coprime and primitive odd implies all primes split. The switch family uses interpolation in Q(i) followed by exact denominator clearing, no claim that those huge words have primitive content. Unit witness edges make the COMPLETE spectrum primitive. Reflection construction guarantees only two designated high-multiplicity pins; circle intersection gives K>=2^{b-2}, so no balanced little-o improvement.

## Verification and limitations

Read worker-level STATE and CLAIM (run-packet copies absent), PLAN, RESEARCH_OVERVIEW, foreground INTERACTING-MAPS and GRAM-FLOW, prior 1070 and 1084 research receipts. Direct current Actions job readbacks confirmed success for 47454568642/job145464643391, 47457039329/job145472991187, 49145106424/job151178831388 and 49151950976/job151200631373; no new official checker. New elementary Lean sources are uncompiled, local Lean/lake missing, direct git DNS failed. No scoped workflow dispatch was available in this continuation; foreground aggregate not edited. Mathematical review and independent implementations are by the same worker, not an external reviewer. First Python replay hit its default integer-to-string digit limit, repaired by disabling that limit; the source whitespace transcription was fixed and read back by exact Git blob before publishing. Parameter shapes, ranges, split prime lists and controls selected by this worker. Finite weighted prime mass, not evidence of the asymptotic little-o. Rolling checksum is a diagnostic, not a cryptographic hash of the entire palette; canonical result files themselves have exact byte matching and SHA256. Temporary staging branches retained. Root remains open on the public site; no upstream submission.

## Handoff

Explore genuinely nongeneric multiple-parameter private Gaussian pole configurations whose complete cross-palette compression persists across many blocks, rather than amplifying isolated selected pins. The high-height sparse triangle bound excludes mild vanishing density but not alpha>=1/900 or nongeneric evaluation. The live generation 168 owns the root through 22:40 UTC; no registry or shared STATE/CLAIM/aggregate edits. Review foreground receipt before a later takeover.
