import W96QuarterExtension
import W96ProtectedRecursion

/-! Perfect difference completion from arbitrarily late one- or two-mark quarter-arc repairs. -/

namespace W96QuarterCompletion

open W96QuarterArcs W96QuarterExtension W96ProtectedRecursion W96PermanentLimit

/-- The finite part and the finite list of deletions at a construction stage. -/
structure State (α : ℝ) (T : Set ℕ) where
  H : Finset ℕ
  R : Finset ℕ
  cutoff : ℕ
  sidon : IsSidon ((H : Set ℕ) ∪ (T \ (R : Set ℕ)))
  phase : ∀ z ∈ H, nearParity α 0 z

def fixed {α T} (s : State α T) : Set ℕ := (s.H : Set ℕ)
def tail {α T} (s : State α T) : Set ℕ := T \ (s.R : Set ℕ)

/-- Each gap has arbitrarily late candidates of at least one of the two
types. The one-mark candidate is taken from the original tail. -/
def Available (α : ℝ) (T : Set ℕ) : Prop :=
  ∀ g : ℕ, 0 < g → ∀ L : ℕ,
    (∃ m, L < m ∧ nearParity α 0 m ∧ nearParity α 0 (m+g)) ∨
    ∃ t ∈ T, L < t ∧ nearParity α 0 (t+g)

/-- Every stage has a controlled finite edit budget and a prescribed segment
on which all memberships are unchanged. -/
def Budget {α T} (delay : ℕ → ℕ) (g : ℕ) (s v : State α T) : Prop :=
  v.H.card ≤ s.H.card+2 ∧ v.R.card ≤ s.R.card+4*s.H.card+3 ∧
    ∀ x ≤ delay g, x ∈ fixed s ∪ tail s ↔ x ∈ fixed v ∪ tail v

private theorem install {α T} (s : State α T) (delay : ℕ → ℕ) {g m n a : ℕ} (R : Finset ℕ)
    (hmn : m ≤ n) (room : 2*(max s.cutoff (delay g)) < m)
    (hm : nearParity α 0 m) (hn : nearParity α 0 n)
    (size : R.card ≤ 4*s.H.card+3) (loc : ∀ y ∈ R, m ≤ 2*y)
    (hs : IsSidon (enlarged s.H m n ∪ (tail s \ (R : Set ℕ))))
    (w₁ : a ∈ enlarged s.H m n ∪ (tail s \ (R : Set ℕ)))
    (w₂ : a+g ∈ enlarged s.H m n ∪ (tail s \ (R : Set ℕ))) :
    ∃ v, Advance fixed tail State.cutoff g s v ∧ Budget delay g s v := by
  let F' := insert m (insert n s.H)
  let R' := s.R ∪ R
  have fixed_eq : (F' : Set ℕ) = enlarged s.H m n := by
    ext z
    simp [F',enlarged,or_comm,or_left_comm,or_assoc]
  have tail_eq : T \ (R' : Set ℕ) = tail s \ (R : Set ℕ) := by
    ext z
    constructor
    · rintro ⟨ht,notR⟩
      exact ⟨⟨ht,fun h => notR (Finset.mem_union_left _ h)⟩,fun h => notR (Finset.mem_union_right _ h)⟩
    · rintro ⟨⟨ht,old⟩,fresh⟩
      exact ⟨ht,fun h => (Finset.mem_union.mp h).elim old fresh⟩
  let v : State α T := {
    H := F', R := R', cutoff := max s.cutoff (a+g)
    sidon := by rw [fixed_eq,tail_eq]; exact hs
    phase := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hm
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hn
        · exact s.phase z hz }
  have eqv : fixed v ∪ tail v = enlarged s.H m n ∪ (tail s \ (R : Set ℕ)) := by
    change (F' : Set ℕ) ∪ (T \ (R' : Set ℕ)) = _
    rw [fixed_eq,tail_eq]
  have same (x : ℕ) (hx : x ≤ max s.cutoff (delay g)) :
      x ∈ fixed s ∪ tail s ↔ x ∈ fixed v ∪ tail v := by
    rw [eqv]
    constructor
    · rintro (hf | ht)
      · exact Or.inl (Or.inl hf)
      · exact Or.inr ⟨ht, fun h => by have hloc := loc x h; omega⟩
    · rintro ((hf | (rfl | rfl)) | ht)
      · exact Or.inl hf
      · omega
      · omega
      · exact Or.inr ht.1
  refine ⟨v, ?_, ?_⟩
  · refine ⟨?_,?_,le_max_left _ _,fun x hx => same x (hx.trans (le_max_left _ _)),a,le_max_right _ _,?_,?_⟩
    · intro x hx
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
    · intro x hx
      change x ∈ T \ (R' : Set ℕ) at hx
      exact ⟨hx.1,fun h => hx.2 (Finset.mem_union_left _ h)⟩
    · rwa [eqv]
    · rwa [eqv]
  · have h₁ := Finset.card_insert_le m (insert n s.H)
    have h₂ := Finset.card_insert_le n s.H
    have h₃ := Finset.card_union_le s.R R
    refine ⟨?_,?_,fun x hx => same x (hx.trans (le_max_right _ _))⟩
    · change (insert m (insert n s.H)).card ≤ _
      omega
    · change (s.R ∪ R).card ≤ _
      omega

/-- Every missing gap can be added while preserving the cutoff, with explicit
finite costs; an already represented gap only enlarges the cutoff. -/
theorem repair {α T} (phaseT : ∀ z ∈ T, nearParity α 1 z) (available : Available α T)
    (delay : ℕ → ℕ) (g : ℕ) (hg : 0 < g) (s : State α T) :
    ∃ v, Advance fixed tail State.cutoff g s v ∧ Budget delay g s v := by
  classical
  by_cases already : ∃ a, a ∈ fixed s ∪ tail s ∧ a+g ∈ fixed s ∪ tail s
  · obtain ⟨a,ha,hag⟩ := already
    let v := { s with cutoff := max s.cutoff (a+g) }
    refine ⟨v,⟨fun _ h => h,fun _ h => h,le_max_left _ _,fun _ _ => Iff.rfl,
      a,le_max_right _ _,ha,hag⟩,?_,?_,fun _ _ => Iff.rfl⟩
    · change s.H.card ≤ s.H.card+2
      omega
    · change s.R.card ≤ s.R.card+4*s.H.card+3
      omega
  have missing (x : ℕ) (hx : x ∈ fixed s ∪ tail s) (h : x+g ∈ fixed s ∪ tail s) : False :=
    already ⟨x,hx,h⟩
  let B := s.H.sup id
  let K := s.R.sup id
  let D := max s.cutoff (delay g)
  let L := 2*(D+B+K+g+1)
  have bound (f : ℕ) (hf : f ∈ s.H) : f ≤ B := Finset.le_sup (f := id) hf
  have phase (z : ℕ) (hz : z ∈ tail s) : nearParity α 1 z := phaseT z hz.1
  rcases available g hg L with ⟨m,hm,phaseM,phaseN⟩ | ⟨t,ht,htL,phaseM⟩
  · have hsep : 2*B < m := by dsimp [L] at hm; omega
    have width : B+g < m := by dsimp [L] at hm; omega
    obtain ⟨R,sz,loc,hs⟩ := two_mark_extension s.H s.sidon s.phase phase phaseM phaseN
      bound hsep width hg missing
    apply install s delay (g := g) (m := m) (n := m+g) (a := m) R (by omega)
      (by change 2*D < m; dsimp [L] at hm; omega) phaseM phaseN sz
      (fun y hy => (loc y hy).2) hs
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))
  · have hlarge : 2*D < t+g := by dsimp [L] at htL; omega
    have hsep : 2*B < t+g := by dsimp [L] at htL; omega
    have keep : t ∈ tail s := by
      refine ⟨ht,fun h => ?_⟩
      have hk : t ≤ K := Finset.le_sup (f := id) h
      dsimp [L] at htL
      omega
    obtain ⟨R,sz,still,loc,hs⟩ := one_mark_extension s.H s.sidon s.phase phase phaseM
      bound hsep keep hg rfl missing
    apply install s delay (g := g) (m := t+g) (n := t+g) (a := t) R le_rfl hlarge
      phaseM phaseM (by omega) (fun y hy => (loc y hy).2) hs
    · exact Or.inr still
    · exact Or.inl (Or.inr (Or.inl rfl))

/-- Starting with any valid quarter-arc state, obtain an entire schedule and
a perfect difference set with its initial protected prefix exactly preserved.
The schedule retains every local edit and delay bound for density estimates. -/
theorem complete {α T} (phaseT : ∀ z ∈ T, nearParity α 1 z) (available : Available α T)
    (initial : State α T) (delay : ℕ → ℕ) :
    ∃ u : ℕ → State α T, u 0 = initial ∧
      (∀ n, Advance fixed tail State.cutoff (n+1) (u n) (u (n+1)) ∧ Budget delay (n+1) (u n) (u (n+1))) ∧
      let A := survivors (fun n => fixed (u n)) (fun n => tail (u n))
      IsSidon A ∧ (∀ g : ℕ, 0 < g → ∃! a, a ∈ A ∧ a+g ∈ A) ∧
        ∀ x ≤ initial.cutoff, x ∈ A ↔ x ∈ fixed initial ∪ tail initial := by
  obtain ⟨u,hu,steps⟩ := build_schedule (Budget delay) initial (repair phaseT available delay)
  obtain ⟨hs,hp,hseg⟩ := perfect_of_schedule u (fun n => (u n).sidon) (fun n => (steps n).1)
  exact ⟨u,hu,steps,hs,hp,by simpa only [hu] using hseg⟩

end W96QuarterCompletion
