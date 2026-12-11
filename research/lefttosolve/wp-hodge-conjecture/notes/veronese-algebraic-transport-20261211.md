# Quadratic Veronese transport: native accepted components

Source commit fd41d4034b04a95c23851d210bf562a5cd4824c2; helper run 48687116814, job 149652673657. 183/201 strict helper passes. 36 additional named public theorems relative to the prior accepted helper inventory and named state history (definitions excluded); scheme pass inventory compared separately. The registered root remains open.

The quadratic map on projective points is represented by z ↦ z⊗z and by M ↦ M⊗M on trace-one projectors. Partial trace on the second tensor factor recovers M. The native results prove path-connectedness of the projective spaces and Segre product, a homeomorphism onto the Veronese image, algebraicity of images of registered projective algebraic loci, and algebraicity of preimages by quadratic substitution of homogeneous polynomial equations (doubling their degrees). They also establish preservation of registered small support in the forward direction and image/preimage identities on the full projective locus. These do not show the reverse small-support condition for arbitrary target loci, smooth period compatibility, or the Hodge conjecture.

A concrete next reduction: if a target support Y contained in the Veronese image admits a supported ordinary homology class, pull back by the inverse homeomorphism (partial trace); the image/preimage identities place it in the preimage algebraic locus. To use this for the registered Hodge root still requires a bound on the size of that preimage in the registered SmallSupport predicate and compatibility of off-diagonal periods. This is a mathematical consequence/obligation, not a new kernel verdict.

The two remaining native quotient differentiation diagnostics are addressed by expanding division to multiplication by inverse over ℂ rather than calling the scalar-domain div lemma. These edits are candidates, not accepted theorems. The independent degree-zero sorry warnings and scheme dimension errors remain.

- W863SegreConnected: b23f477e8b2d3179c67f98206072eeda68213c68; 5 new theorems
- W863Veronese: 691e313f082787a1398cbd8ffe9e8c36df4e40aa; 7 new theorems
- W863VeroneseAlgebra: 5579492b4485c3fa1b73de23443c490bbe0da95e; 9 new theorems
- W863VeronesePreimage: c42c280caf7bea8e9423b3a308da2d4a39b7dfd7; 9 new theorems
- W863VeroneseLoci: 63a949e7749a887292016f2a0ce329daa551036f; 6 new theorems
