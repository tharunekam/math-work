import ForestSignedClause

namespace PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses

open Forest

abbrev Vertex := Nat × Fin 2187

def Member {Plane : Type} (I : Incidence (Fin 2187) Plane) (planes : Nat → Plane)
    (v : Vertex) : Prop := I.member (planes v.1) v.2

inductive Inference where
  | transfer (source target : Vertex)
  | join (mark : Nat) (step : Step)

def Inference.output : Inference → Vertex
  | .transfer _ target => target
  | .join mark s => (mark, s.z)

def Inference.check (signs : List (Nat × Nat)) (links : List (Vertex × Vertex))
    (known : List Vertex) : Inference → Bool
  | .transfer a b => decide (a ∈ known ∧ (a,b) ∈ links)
  | .join mark s => decide ((mark,s.x) ∈ known ∧ (mark,s.y) ∈ known ∧
      s.x ≠ s.y ∧ (s.axis,s.total) ∈ signs ∧ pairAxis s.x.val s.y.val = s.axis ∧
      thirdLabel s.total s.x.val s.y.val = s.z.val)

/-- Soundness depends only on the explicit signed cells and incidence links used by a step. -/
theorem inference_sound {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (planes : Nat → Plane)
    (signs : List (Nat × Nat)) (links : List (Vertex × Vertex)) (known : List Vertex)
    (values : ∀ a ∈ signs, D a.1 = a.2)
    (linkFacts : ∀ e ∈ links, Member I planes e.1 ↔ Member I planes e.2)
    (members : ∀ v ∈ known, Member I planes v)
    (e : Inference) (ok : e.check signs links known = true) : Member I planes e.output := by
  cases e with
  | transfer a b =>
    have checks : a ∈ known ∧ (a,b) ∈ links := of_decide_eq_true ok
    exact (linkFacts (a,b) checks.2).mp (members a checks.1)
  | join m s =>
    have checks : (m,s.x) ∈ known ∧ (m,s.y) ∈ known ∧ s.x ≠ s.y ∧
        (s.axis,s.total) ∈ signs ∧ pairAxis s.x.val s.y.val = s.axis ∧
        thirdLabel s.total s.x.val s.y.val = s.z.val := of_decide_eq_true ok
    obtain ⟨hx,hy,ne,entry,axis,last⟩ := checks
    exact member_of_signed_pair I D C (planes m) s.x s.y s.z s.axis s.total ne
      (members (m,s.x) hx) (members (m,s.y) hy) axis (values _ entry) last

def run (signs : List (Nat × Nat)) (links : List (Vertex × Vertex)) :
    List Inference → List Vertex → Option (List Vertex)
  | [], known => some known
  | e :: more, known =>
    if e.check signs links known = true then run signs links more (e.output :: known) else none

theorem run_sound {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (planes : Nat → Plane)
    (signs : List (Nat × Nat)) (links : List (Vertex × Vertex))
    (values : ∀ a ∈ signs, D a.1 = a.2)
    (linkFacts : ∀ e ∈ links, Member I planes e.1 ↔ Member I planes e.2)
    (steps : List Inference) (known out : List Vertex)
    (members : ∀ v ∈ known, Member I planes v)
    (accepted : run signs links steps known = some out) : ∀ v ∈ out, Member I planes v := by
  induction steps generalizing known out with
  | nil =>
    change some known = some out at accepted
    cases accepted
    exact members
  | cons e rest ih =>
    by_cases good : e.check signs links known = true
    · have newMember := inference_sound I D C planes signs links known values linkFacts members e good
      have next : ∀ v ∈ e.output :: known, Member I planes v := by
        intro v hv
        rcases List.mem_cons.mp hv with eq | old
        · cases eq
          exact newMember
        · exact members v old
      exact ih (e.output :: known) out next (by simpa only [run,good,if_true] using accepted)
    · simp only [run, if_neg good] at accepted
      cases accepted

inductive Terminal where
  | exterior (v : Vertex)
  | capacity (mark : Nat) (points : List (Fin 2187))

def Terminal.check (known : List Vertex) : Terminal → Bool
  | .exterior v => decide (v ∈ known)
  | .capacity m points => decide (points.Nodup ∧ 27 < points.length) &&
      points.all (fun x => decide ((m,x) ∈ known))

def Terminal.premise {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (planes : Nat → Plane) : Terminal → Prop
  | .exterior v => ¬ Member I planes v
  | .capacity m _ => ∀ pts : List (Fin 2187), pts.Nodup →
      (∀ x ∈ pts, I.member (planes m) x) → pts.length ≤ 27

structure Certificate where
  original : List (Nat × Nat)
  families : List Family
  seed : List Vertex
  links : List (Vertex × Vertex)
  steps : List Inference
  terminal : Terminal

def Certificate.signs (r : Certificate) := r.original ++ r.families.flatMap Family.arms

def Certificate.checked (r : Certificate) : Bool :=
  r.families.all Family.valid && (match run r.signs r.links r.steps r.seed with
    | none => false
    | some out => r.terminal.check out)

/-- Mixed cross-plane transfers and signed joins exclude the assumptions if they
force an exterior incidence or a list of 28 distinct members on one plane. -/
theorem checked_excludes {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (planes : Nat → Plane) (r : Certificate) (accepted : r.checked = true)
    (original : ∀ a ∈ r.original, D a.1 = a.2)
    (hypotheses : ∀ o ∈ r.families, D o.d = o.total)
    (seed : ∀ v ∈ r.seed, Member I planes v)
    (links : ∀ e ∈ r.links, Member I planes e.1 ↔ Member I planes e.2)
    (lastFact : r.terminal.premise I planes) : False := by
  have both := Bool.and_eq_true_iff.mp accepted
  have values : ∀ a ∈ r.signs, D a.1 = a.2 := by
    intro a ha
    rcases List.mem_append.mp ha with old | newer
    · exact original a old
    · obtain ⟨o,ho,harm⟩ := List.mem_flatMap.mp newer
      exact family_sound I D C E o (List.all_eq_true.mp both.1 o ho) (hypotheses o ho) a harm
  cases hr : run r.signs r.links r.steps r.seed with
  | none =>
    have impossible : false = true := by simpa only [hr] using both.2
    cases impossible
  | some out =>
    have members := run_sound I D C planes r.signs r.links values links r.steps r.seed out seed hr
    have terminalOK : r.terminal.check out = true := by simpa only [hr] using both.2
    cases ht : r.terminal with
    | exterior v =>
      have pos : v ∈ out := of_decide_eq_true (by simpa only [ht,Terminal.check] using terminalOK)
      have neg : ¬ Member I planes v := by simpa only [ht,Terminal.premise] using lastFact
      exact neg (members v pos)
    | capacity m points =>
      have ck : decide (points.Nodup ∧ 27 < points.length) = true ∧
          points.all (fun x => decide ((m,x) ∈ out)) = true :=
        Bool.and_eq_true_iff.mp (by simpa only [ht,Terminal.check] using terminalOK)
      have size := of_decide_eq_true ck.1
      have count : ∀ pts : List (Fin 2187), pts.Nodup →
          (∀ x ∈ pts, I.member (planes m) x) → pts.length ≤ 27 := by
        simpa only [ht,Terminal.premise] using lastFact
      exact (Nat.not_le_of_gt size.2) (count points size.1 (by
        intro x hx
        exact members (m,x) (of_decide_eq_true (List.all_eq_true.mp ck.2 x hx))))

end PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses

#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.inference_sound
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.run_sound
#print axioms PlaneTranslateCertificate.SignedJoinTrace.IncidenceClasses.checked_excludes
