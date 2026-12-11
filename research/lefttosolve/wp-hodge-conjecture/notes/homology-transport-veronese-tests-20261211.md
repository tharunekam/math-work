# Native homology transport and Veronese test compatibility

Run 48717472888, job 149755437022, checked worker 072c06230b1018d3dc9a23ecc841f93e74d68194. 192/201 strict helper passes; 18 newly counted public theorem names, excluding definitions and previously accepted declarations. All 187 previous accepted source hashes remain unchanged.

## Mathematical consequences

- W863SegreHomologySupport.transport_retract: for a compatible support square and p∘s=id, homology functoriality makes H(p)∘H(s)=id. A preimage of H(s)(z) on the original support pushes forward to a preimage of z on the new support.
- W863CoordinateSupport.all_classes: using the first projection of the standard Segre product and diagonal section, every ordinary rational degree-2k class of projective n-space is carried by the fixed coordinate projective min(k,n)-plane. No period hypothesis is required for this family.
- W863ProjectiveTransform.smoothProj_image: every invertible complex homogeneous-coordinate transformation preserves the actual registered smooth-projectivity predicate.
- W863VeroneseTests.pull_test: if ω is an actual registered off-diagonal test on X, its ambient partial-trace pullback is an off-diagonal test on the quadratic Veronese image. This includes every holomorphic lift admitted by the registration. Combined with verified linear-period naturality, diagonal-period vanishing on the image implies vanishing after partial-trace pushforward. The reverse implication for arbitrary tests, and reverse small-support/dimension bounds, are separate obligations; this is not a general Hodge proof.

## Proposed repairs (not yet kernel accepted)

TransformedSegre: explicitly bundle the homeomorphism as a continuous map. VeroneseSmooth: use explicitly typed coordinate evaluations, lambda-form multiplication, explicit projector base point and beta-reduced rewrite goal. The local left-trace retraction differentiates to reflect injectivity of the square-lift immersion. All original statements and hypotheses are retained.

Receipt: research/lefttosolve/wp-hodge-conjecture/receipts/48717472888/native-receipt.json
