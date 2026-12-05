import SignedHostProjection

namespace W102.SignedHostProjection

universe u v w
variable {Point : Type u} {Host : Type v} {Orbit : Type w}
variable (G : Geometry Point Host Orbit)

/-- A point on any realized long support determines its whole vector host,
even when the fixed host is described directly rather than by a marked orbit. -/
theorem carries_of_long_support_meets_host {a : Orbit} {h : Host} {p : Point}
    (occurs : G.occurs a) (long : G.long a)
    (inSupport : G.onSupport p a) (inFixed : G.inHost p h) : G.carries h a := by
  obtain ⟨k, hk⟩ := G.requiredHost a occurs long
  have hn := G.nonshortOnLongSupport a p occurs long inSupport
  have same := G.uniqueAtNonshort p k h hn (G.supportInHost k a p hk inSupport) inFixed
  cases same
  exact hk

/-- Every missing signed orbit through a fixed vector host gives a global contradiction
under the hypotheses certifying that host and the nonshort long support. -/
theorem excluded_of_fixed_host_missing_long {a : Orbit} {h : Host} {p : Point}
    (long : G.long a) (inSupport : G.onSupport p a) (inFixed : G.inHost p h)
    (absent : ¬ G.carries h a) : ¬ G.occurs a := by
  intro occurs
  exact absent (carries_of_long_support_meets_host G occurs long inSupport inFixed)

end W102.SignedHostProjection

#print axioms W102.SignedHostProjection.carries_of_long_support_meets_host
#print axioms W102.SignedHostProjection.excluded_of_fixed_host_missing_long
