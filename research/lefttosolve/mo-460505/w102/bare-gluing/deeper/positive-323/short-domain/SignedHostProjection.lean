import Init

/-!
The predicates below describe long signed translation-line orbits and their vector
hosts. The geometric premises are explicit. In the marked translation models,
the fourth projective point of a long orbit's two-dimensional vector support
is also nonshort by the exhaustive local balanced-table calculation.
-/
namespace W102.SignedHostProjection

universe u v w z

structure Geometry (Point : Type u) (Host : Type v) (Orbit : Type w) where
  occurs : Orbit → Prop
  long : Orbit → Prop
  onSupport : Point → Orbit → Prop
  nonshort : Point → Prop
  inHost : Point → Host → Prop
  carries : Host → Orbit → Prop
  requiredHost : ∀ a, occurs a → long a → ∃ h, carries h a
  supportInHost : ∀ h a p, carries h a → onSupport p a → inHost p h
  nonshortOnLongSupport : ∀ a p, occurs a → long a → onSupport p a → nonshort p
  uniqueAtNonshort : ∀ p h k, nonshort p → inHost p h → inHost p k → h = k

variable {Point : Type u} {Host : Type v} {Orbit : Type w}
variable (G : Geometry Point Host Orbit)

/-- Two hosts carrying orbits through the same nonshort support point coincide. -/
theorem equal_of_shared_nonshort
    {h k : Host} {a b : Orbit} {p : Point}
    (ha : G.carries h a) (hb : G.carries k b)
    (pa : G.onSupport p a) (pb : G.onSupport p b) (hp : G.nonshort p) :
    h = k :=
  G.uniqueAtNonshort p h k hp (G.supportInHost h a p ha pa) (G.supportInHost k b p hb pb)

/-- A marked long orbit supplies its actual host for each proposed long orbit
meeting the marked support. The shared point can be the fourth projective point. -/
theorem marked_host_carries_meeting_long
    {mark candidate : Orbit} {p : Point} {h : Host}
    (markOccurs : G.occurs mark) (markLong : G.long mark)
    (candidateOccurs : G.occurs candidate) (candidateLong : G.long candidate)
    (markPoint : G.onSupport p mark) (candidatePoint : G.onSupport p candidate)
    (markedHost : G.carries h mark) : G.carries h candidate := by
  obtain ⟨k, hk⟩ := G.requiredHost candidate candidateOccurs candidateLong
  have hp := G.nonshortOnLongSupport mark p markOccurs markLong markPoint
  have same := equal_of_shared_nonshort G markedHost hk markPoint candidatePoint hp
  cases same
  exact hk

/-- A complete list for one marked orbit rules out every intersecting long orbit
absent from all hosts on that list. The list may have repetitions. -/
theorem excluded_of_complete_host_list
    {mark candidate : Orbit} {p : Point} (hosts : List Host)
    (markOccurs : G.occurs mark) (markLong : G.long mark) (candidateLong : G.long candidate)
    (markPoint : G.onSupport p mark) (candidatePoint : G.onSupport p candidate)
    (complete : ∀ h, G.carries h mark → h ∈ hosts)
    (absent : ∀ h, h ∈ hosts → ¬ G.carries h candidate) :
    ¬ G.occurs candidate := by
  intro occurs
  obtain ⟨h, hm⟩ := G.requiredHost mark markOccurs markLong
  exact absent h (complete h hm)
    (marked_host_carries_meeting_long G markOccurs markLong occurs candidateLong
      markPoint candidatePoint hm)

/-- A sound table entry test is enough to certify the absence used in the
previous theorem. The entry may encode a tested direction and its signed sum. -/
theorem excluded_of_missing_signed_entry
    {Entry : Type z} (assigns : Host → Entry → Prop) (entry : Entry)
    {mark candidate : Orbit} {p : Point} (hosts : List Host)
    (markOccurs : G.occurs mark) (markLong : G.long mark) (candidateLong : G.long candidate)
    (markPoint : G.onSupport p mark) (candidatePoint : G.onSupport p candidate)
    (complete : ∀ h, G.carries h mark → h ∈ hosts)
    (carriesEntry : ∀ h, G.carries h candidate → assigns h entry)
    (noEntry : ∀ h, h ∈ hosts → ¬ assigns h entry) :
    ¬ G.occurs candidate :=
  excluded_of_complete_host_list G hosts markOccurs markLong candidateLong
    markPoint candidatePoint complete (fun h hh hc => noEntry h hh (carriesEntry h hc))

end W102.SignedHostProjection

#print axioms W102.SignedHostProjection.equal_of_shared_nonshort
#print axioms W102.SignedHostProjection.marked_host_carries_meeting_long
#print axioms W102.SignedHostProjection.excluded_of_complete_host_list
#print axioms W102.SignedHostProjection.excluded_of_missing_signed_entry
