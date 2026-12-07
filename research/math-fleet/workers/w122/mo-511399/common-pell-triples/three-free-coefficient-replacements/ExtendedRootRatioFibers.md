# Extending the root-ratio search over all positive origins and twists

This computation fixes the projective equivalence class of the three roots of the integral model, bounds its smallest positive coefficient, and permits unrestricted remaining coefficients and input heights. The root-ratio enumeration and the completed 12-shape and 33-shape controls appear in FixedInvariantSmallestCoefficient.md. Every fiber in the extended runs was solved with the unchanged effective Pell-orbit routine in sadowski-special-fibers/verify_generic_norm_cover.mjs. A separate divisor enumeration generated exactly the same coefficient domains.

For positive primitive a<b<c use p/q=c(b−a)/[b(c−a)] in lowest terms. The two possible ordered positive root ratios for this invariant are p/q and (q−p)/q. For the fixed first coefficient a set k=q−p, d=qa−kb, e=kc+pa. Then de=pqa² and 0<d<pa. Conversely each positive divisor d in this interval yields a candidate via b=(qa−d)/k and c=(e−pa)/k. Directly test integrality, increasing order and gcd(a,b,c)=1. To factor pqa² it suffices to factor the three seed coefficients, their three positive differences and a. This proof bounds neither b nor c. The earlier article identifies all rational quadratic twists and all rational origins represented by this invariant. Higher isogenous invariants are outside a fixed root-ratio sector.

## The twelve five-input source shapes

The earlier first-coefficient cap was 64. For the full additional interval 65≤a≤256 there are 2,098 primitive models. Exactly 2,086 have empty positive fibers and 12 have one positive input. Together the old and new intervals give 2,527 models: 2,495 empty, 20 with one input, and the twelve source models with five inputs. The new interval has 2,287 square classes and 12 positive inputs. For example (221,13475,121716) has the sole input 22,080 with ordinate 1,975,299,748,481.

## All shapes of the 412 two-input-selected curves

The 412 full models in TwoAnchorFibers.md give 409 distinct root invariants after allowing both ordered ratios. For 1≤a≤16 there are 1,335 models, 3,934 admissible square classes, and 1,153 positive inputs. Counts for multiplicities zero through five are 939, 40, 6, 308, 33, 9. The six two-input models are (4,35,244), (5,36,128), (7,120,391), (11,42,61), (13,27,58), (13,130,391).

For 17≤a≤32 the complete additional range gives 2,001 models and 2,443 square classes. Exactly 1,934 are empty, 37 have one positive input, one has two, 27 have three, and two have four. Across both intervals all 3,336 primitive charts on these 409 invariants are accounted for. The combined multiplicities from zero through five are 2,873, 77, 7, 335, 35, 9.

The search also reduces each of the 412 original triples by its coefficient gcd, then omits primitive triples already present among the 412. There are 93 additional primitive models, with 670 square classes. Exactly 83 have three positive inputs and ten have four. For example (1,3,19414) has the four inputs 2, 1,680, 6,470, 4,541,160. The complete norm covers can admit inputs outside the rescaled integer progression from the original triple.

Run `node verify-extended-twist-fibers.mjs` in this directory. It reconstructs both oriented ratios for each distinct source shape, enumerates all relevant divisors independently of the preceding source, and checks every exact ordinate and every complete norm transcript. The three overlapping source sets have separate scopes; the counts are given for their individual domains.
