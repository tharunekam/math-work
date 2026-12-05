# Positive searches by the reduced coefficient ratio

The parametrization and rational-line theorem are proved in [RationalRays.md](RationalRays.md). To favor primitive models with very large smallest coefficients, these searches bounded the numerator of $b/a=q/p$ and placed no direct bound on any coefficient. Reconstruction from the ratio independently recovered every one of the 48,535 primitive coefficient triples $1\le a<b<c\le71$.

| Source root ratios | Reduced ratio cap | Primitive triples | Direct positive inputs | Independently extended hits |
| --- | ---: | ---: | ---: | --- |
| 197 ICARM rank-rich ratios | $q\le192$ | 1,106,056 | Every $x\le32,768$ | Four singleton models, all singleton through $10^{300}$. |
| 762 ratios from W122's 412 previous three-or-more-mark curves | $q\le128$ | 1,912,994 | Every $x\le65,536$ | All 509 positive models through $10^{160}$, zero skips. |

In the high-rank source population, 615,626 models already had smallest coefficient above $2^{64}$, and the largest coefficient was 3,087,056,339,157,979,083,082,332,992,857,920. The GMP sieve did not truncate these coefficients. In the W122 population the direct scan found 206 one-mark models, 13 with two, 245 with three, 42 with four and three with five. The corresponding counts after the independent norm projections were 206, 11, 239, 47 and six. All six five-mark examples occurred in the prior source population. No six-input witness emerged in these ranges. Every ordinate was independently squared against the original model.

Run `python coprime_shapes.py SHAPES q_max receipt.json | ../normalized-source-shapes/shape-sieve x_max` after building the GMP executable from `shape_sieve.cpp`. The first set of root ratios is the high-rank shape map in `../normalized-source-shapes`; the W122 map in this directory is reconstructed from the roots in `../reverse-normalization/all-triple-models.json.gz`. The receipt hashes apply to ordered plain-text coefficient streams. The full positive rows and independently computed wide-height lists are retained.

## Families with an integral mark supplied by the Pell construction

The exceptional-ray norm construction in `RationalRays.md` supplies the initial positive mark before a search for additional marks. For coprime $1\le D\le B\le30$, nonzero $|k|\le6$, the script considers every seed $|p|\le80$ satisfying the middle-factor norm. It tries both signs of each norm coordinate and up to 12 forward steps by the fundamental positive unit, subject to $|U|\le10^{65}$. All accepted coefficients, ratios, integer heights and square ordinates were verified directly. This produced **2,765 distinct primitive positive models** on 359 triples $(B,D,k)$, with coefficients reaching 126 digits.

On all 2,765 models the GMP scan tested **every** positive integer input through $2^{24}=16,777,216$. Exactly four models had a second marked input in this box: $(1,2,5)$ at $1,24$; $(1,5,65)$ at $3,1155$; $(1,7,35)$ at $1,24$; and $(7,14,29)$ at $1,120$. The other 2,761 had just their constructed mark. For replay, run `python exceptional_pell.py 30 6 80 12 65 ray-complete.jsonl.gz ray-complete-receipt.json`, then pass the coefficient list through the GMP height sieve. Both the constructed input list and the independent square-root results are included.
