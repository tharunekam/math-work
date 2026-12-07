import ForestSignedClause

namespace PlaneTranslateCertificate.SignedJoinTrace.Marked

open Forest

/-- A trace ends in a specific exterior point or in more than 27 distinct members. -/
inductive Terminal where
  | exterior (z : Fin 2187)
  | capacity

structure Certificate where
  original : List (Nat × Nat)
  families : List Family
  seed : List (Fin 2187)
  joins : List Step
  terminal : Terminal

def Certificate.signs (r : Certificate) : List (Nat × Nat) :=
  r.original ++ r.families.flatMap Family.arms

def terminalCheck (last : Terminal) : Option (List (Fin 2187)) → Bool
  | none => false
  | some out =>
    match last with
    | .exterior z => decide (z ∈ out)
    | .capacity => decide (out.Nodup ∧ 27 < out.length)

def Certificate.checked (r : Certificate) : Bool :=
  r.families.all Family.valid &&
    terminalCheck r.terminal (replay r.signs r.joins r.seed)

def Terminal.premise {Plane : Type} (last : Terminal) (I : Incidence (Fin 2187) Plane)
    (P : Plane) : Prop :=
  match last with
  | .exterior z => ¬ I.member P z
  | .capacity => ∀ ls : List (Fin 2187), ls.Nodup →
      (∀ x ∈ ls, I.member P x) → ls.length ≤ 27

/-- Every accepted trace contradicts its recorded physical conclusion, under precisely
the signed families, original signed cells, and physical seed incidences in that trace. -/
theorem checked_excludes {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Plane) (r : Certificate) (checked : r.checked = true)
    (original : ∀ p ∈ r.original, D p.1 = p.2)
    (assumed : ∀ o ∈ r.families, D o.d = o.total)
    (seed : ∀ x ∈ r.seed, I.member P x)
    (endFact : r.terminal.premise I P) : False := by
  have both : r.families.all Family.valid = true ∧
      terminalCheck r.terminal (replay r.signs r.joins r.seed) = true :=
    Bool.and_eq_true_iff.mp checked
  have signs : ∀ p ∈ r.signs, D p.1 = p.2 := by
    intro p hp
    rcases List.mem_append.mp hp with old | newer
    · exact original p old
    · obtain ⟨o, ho, ha⟩ := List.mem_flatMap.mp newer
      exact family_sound I D C E o (List.all_eq_true.mp both.1 o ho) (assumed o ho) p ha
  cases hr : replay r.signs r.joins r.seed with
  | none =>
    have impossible : false = true := by simpa only [hr, terminalCheck] using both.2
    cases impossible
  | some out =>
    have members := replay_sound I D C P r.signs signs r.joins r.seed out seed hr
    cases last : r.terminal with
    | exterior z =>
      have inside : z ∈ out := of_decide_eq_true (by
        simpa only [hr, last, terminalCheck] using both.2)
      have outside : ¬ I.member P z := by simpa only [last, Terminal.premise] using endFact
      exact outside (members z inside)
    | capacity =>
      have large : out.Nodup ∧ 27 < out.length := of_decide_eq_true (by
        simpa only [hr, last, terminalCheck] using both.2)
      have cap : ∀ ls : List (Fin 2187), ls.Nodup →
          (∀ x ∈ ls, I.member P x) → ls.length ≤ 27 := by
        simpa only [last, Terminal.premise] using endFact
      exact (Nat.not_le_of_gt large.2) (cap out large.1 members)

end PlaneTranslateCertificate.SignedJoinTrace.Marked

#print axioms PlaneTranslateCertificate.SignedJoinTrace.Marked.checked_excludes
