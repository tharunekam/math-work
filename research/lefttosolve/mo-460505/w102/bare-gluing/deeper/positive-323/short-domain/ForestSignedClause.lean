import SignedJoinTrace

namespace PlaneTranslateCertificate.SignedJoinTrace.Forest

/-- One named signed orbit and its third point on the line through zero. -/
structure Family where
  d : Nat
  total : Nat
  y : Fin 2187
  z : Fin 2187

def Family.valid (o : Family) : Bool :=
  decide ((0 : Fin 2187) ≠ o.y ∧ pairAxis 0 o.y.val = o.d ∧
    thirdLabel o.total 0 o.y.val = o.z.val ∧ tripleSum 0 o.y.val o.z.val = o.total)

def Family.arms (o : Family) : List (Nat × Nat) :=
  [(o.d, o.total), (pairAxis o.y.val o.z.val, o.total), (pairAxis o.z.val 0, o.total)]

/-- A completed signed line gives the same encoded sum at its other two pairs. -/
theorem family_sound {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (o : Family) (hv : o.valid = true) (value : D o.d = o.total) :
    ∀ p ∈ o.arms, D p.1 = p.2 := by
  have correct : (0 : Fin 2187) ≠ o.y ∧ pairAxis 0 o.y.val = o.d ∧
      thirdLabel o.total 0 o.y.val = o.z.val ∧ tripleSum 0 o.y.val o.z.val = o.total :=
    of_decide_eq_true hv
  obtain ⟨hne, axis, third, total⟩ := correct
  obtain ⟨v, col, hv⟩ := C.through 0 o.y hne
  change v.val = thirdLabel (D (pairAxis 0 o.y.val)) 0 o.y.val at hv
  rw [axis, value] at hv
  have equal : v = o.z := Fin.ext (hv.trans third)
  have line : I.collinear 0 o.y o.z := equal ▸ col
  have sides := E.sums 0 o.y o.z line
  have values : Facts (fun p : Nat × Nat => D p.1 = p.2) o.arms :=
    ⟨value, sides.2.1.trans total, sides.2.2.trans total, True.intro⟩
  exact facts_mem values

/-- The original signed facts, the proposed signed orbits, and a physical triangle. -/
structure Certificate where
  original : List (Nat × Nat)
  families : List Family
  a : Fin 2187
  b : Fin 2187
  c : Fin 2187
  joins : List Step

def Certificate.signs (r : Certificate) : List (Nat × Nat) :=
  r.original ++ r.families.flatMap Family.arms

def Certificate.seed (r : Certificate) : List (Fin 2187) := [r.a, r.b, r.c]

def outputValid : Option (List (Fin 2187)) → Bool
  | none => false
  | some out => decide (out.Nodup ∧ 27 < out.length)

def Certificate.checked (r : Certificate) : Bool :=
  r.families.all Family.valid && outputValid (replay r.signs r.joins r.seed)

/-- Successful finite replay excludes the displayed conjunction of signed families. -/
theorem checked_excludes {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (ls : List (Fin 2187)), ls.Nodup →
      (∀ x ∈ ls, I.member P x) → ls.length ≤ 27)
    (r : Certificate) (ok : r.checked = true)
    (original : ∀ p ∈ r.original, D p.1 = p.2)
    (extra : ∀ o ∈ r.families, D o.d = o.total) : False := by
  obtain ⟨families, completed⟩ := Bool.and_eq_true_iff.mp ok
  have signs : ∀ p ∈ r.signs, D p.1 = p.2 := by
    intro p hp
    rcases List.mem_append.mp hp with hb | ho
    · exact original p hb
    · obtain ⟨o, inList, inArms⟩ := List.mem_flatMap.mp ho
      exact family_sound I D C E o (List.all_eq_true.mp families o inList)
        (extra o inList) p inArms
  obtain ⟨P, ha, hb, hc⟩ := cover r.a r.b r.c
  have seed : Facts (I.member P) r.seed := ⟨ha, hb, hc, True.intro⟩
  cases hr : replay r.signs r.joins r.seed with
  | none => simp [hr, outputValid] at completed
  | some out =>
    have good : out.Nodup ∧ 27 < out.length := of_decide_eq_true (by
      simpa only [hr, outputValid] using completed)
    have members := replay_sound I D C P r.signs signs r.joins r.seed out (facts_mem seed) hr
    exact (Nat.not_le_of_gt good.2) (cap P out good.1 members)

end PlaneTranslateCertificate.SignedJoinTrace.Forest

#print axioms PlaneTranslateCertificate.SignedJoinTrace.Forest.family_sound
#print axioms PlaneTranslateCertificate.SignedJoinTrace.Forest.checked_excludes
