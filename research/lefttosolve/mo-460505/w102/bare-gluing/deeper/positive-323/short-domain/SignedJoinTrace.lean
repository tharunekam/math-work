import Primary1660SignedObstruction

namespace PlaneTranslateCertificate.SignedJoinTrace

/-- Ordered physical point labels and the signed value used for a single join. -/
structure Step where
  x : Fin 2187
  y : Fin 2187
  axis : Nat
  total : Nat
  z : Fin 2187

/-- Each endpoint must already be present and the recorded third point must be
the one calculated in the seven ternary coordinates of the signed model. -/
def validStep (signs : List (Nat × Nat)) (known : List (Fin 2187)) (s : Step) : Bool :=
  decide (s.x ∈ known ∧ s.y ∈ known ∧ s.x ≠ s.y ∧
    (s.axis, s.total) ∈ signs ∧ pairAxis s.x.val s.y.val = s.axis ∧
    thirdLabel s.total s.x.val s.y.val = s.z.val)

/-- Failed steps reject the certificate. A successful replay prepends each
new conclusion and retains all earlier members, including the seed points. -/
def replay (signs : List (Nat × Nat)) : List Step → List (Fin 2187) → Option (List (Fin 2187))
  | [], known => some known
  | s :: rest, known =>
    if validStep signs known s = true then replay signs rest (s.z :: known) else none

/-- A conjunction with one hypothesis for each entry of an explicit finite list. -/
def Facts {α : Type} (p : α → Prop) : List α → Prop
  | [] => True
  | h :: tail => p h ∧ Facts p tail

theorem facts_mem {α : Type} {p : α → Prop} {items : List α} :
    Facts p items → ∀ x ∈ items, p x := by
  induction items with
  | nil =>
    intro h x hx
    cases hx
  | cons a rest ih =>
    intro h x hx
    rcases List.mem_cons.mp hx with hxa | hxrest
    · cases hxa
      exact h.1
    · exact ih h.2 x hxrest

/-- Every stored conclusion is a member of the same physical plane. -/
theorem replay_sound {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (P : Plane)
    (signs : List (Nat × Nat))
    (hsigns : ∀ a ∈ signs, D a.1 = a.2)
    (steps : List Step) (known out : List (Fin 2187))
    (hknown : ∀ x ∈ known, I.member P x)
    (htrace : replay signs steps known = some out) : ∀ x ∈ out, I.member P x := by
  induction steps generalizing known out with
  | nil =>
    change some known = some out at htrace
    cases htrace
    exact hknown
  | cons s rest ih =>
    by_cases ok : validStep signs known s = true
    · have hstep : s.x ∈ known ∧ s.y ∈ known ∧ s.x ≠ s.y ∧
          (s.axis, s.total) ∈ signs ∧ pairAxis s.x.val s.y.val = s.axis ∧
          thirdLabel s.total s.x.val s.y.val = s.z.val := of_decide_eq_true ok
      obtain ⟨hx, hy, hne, hvalue, haxis, hthird⟩ := hstep
      have hz := member_of_signed_pair I D C P s.x s.y s.z s.axis s.total hne
        (hknown s.x hx) (hknown s.y hy) haxis (hsigns (s.axis, s.total) hvalue) hthird
      have hnext : ∀ x ∈ s.z :: known, I.member P x := by
        intro x hx'
        rcases List.mem_cons.mp hx' with heq | hrest
        · cases heq
          exact hz
        · exact hknown x hrest
      exact ih (s.z :: known) out hnext (by simpa only [replay, ok, if_true] using htrace)
    · simp only [replay, if_neg ok] at htrace
      cases htrace

/-- A distinct output longer than the certified capacity excludes the assumptions. -/
theorem capacity_contradiction {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (P : Plane) (capacity : Nat)
    (cap : ∀ points : List (Fin 2187), points.Nodup →
      (∀ x ∈ points, I.member P x) → points.length ≤ capacity)
    (signs : List (Nat × Nat)) (steps : List Step) (known out : List (Fin 2187))
    (hsigns : Facts (fun a : Nat × Nat => D a.1 = a.2) signs)
    (hknown : Facts (I.member P) known)
    (htrace : replay signs steps known = some out)
    (hnodup : out.Nodup) (hlarge : capacity < out.length) : False := by
  have members := replay_sound I D C P signs (facts_mem hsigns) steps known out
    (facts_mem hknown) htrace
  exact (Nat.not_le_of_gt hlarge) (cap out hnodup members)

end PlaneTranslateCertificate.SignedJoinTrace

#print axioms PlaneTranslateCertificate.SignedJoinTrace.facts_mem
#print axioms PlaneTranslateCertificate.SignedJoinTrace.replay_sound
#print axioms PlaneTranslateCertificate.SignedJoinTrace.capacity_contradiction
