# R2.H2: explicit equality composition at the categorical transport boundary

Status: alternative staged source repair, not native-verified. Base 35592fa7581497db4806462741aeabe4d136efea.
Preserve all root source and active checkers until a current stock verdict is available.

The genuine Windows run 47729970502 (job 146336854495) rejected the exact
83b5a55852488ff35d67505d19bbcca5b403edee assembly. Its two transparency-sensitive
errors are at the signed prism generator composition (line 6780) and the
naturality of the retracted cylinder (line 7258). Both errors explicitly say
the expression is not type-correct at implicit transparency. The later run
47873726593 rejected the local backward.isDefEq.respectTransparency options
at lint time, so do not use those options. The current root versions
2f1a355fba06688f8e3c493595aeeeda3d0cf856 and 29634336f567e37f9e4d3037abe8ea8f8c987718 remove the options; their full stock
successor 48192546008 is queued. These alternatives have not reproduced the
errors on the current root versions and are not asserted to be necessary.

The mathematical identity for the generator is the composition of
three maps: its coproduct inclusion l, the signed sum of prism face maps m_i,
and the degreewise comparison r. Additivity of both composition operations
gives (l ; -sum_i w_i m_i) ; r = -sum_i w_i ((l ; m_i) ; r).
Use the already typed equality dist as a term in a calc chain rather
than rewriting the original expression at the implicit transparency level.
The subsequent simplification acts on the explicitly typed sum of composites.

For naturality, name v (vertex map), tau (time), s (source simplex) and
y=evaluate(s,tau). The two applications of simplexEquiv_map give typed
equalities hl and hr, with the right endpoint simplified by congrArg on
the equivalence cancellation. Then compose three equalities:
evaluate(pullback s, tau o v) = evaluate(s o vertexMap v, tau o v)
= y o vertexMap v = transported y.
The first is congrArg of hl; the middle is the existing evaluate_map;
the last is hr.symm. This avoids asking rw to discover a pattern through
the two definitional presentations of the simplex category.

These changes are alternative proofs of the same two existing declarations,
not new mathematical theorems. No active input, theorem statement, axiom
allowlist, or stock checker was changed. They still require exact-source
Lean reproduction and verification; do not promote unless native diagnostics
justify it, then reassemble and recheck the complete single-file candidate.
Other Windows diagnostics have prior root repairs and are not touched here.
