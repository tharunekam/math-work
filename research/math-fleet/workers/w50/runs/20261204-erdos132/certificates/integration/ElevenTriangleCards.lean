import NineTenComplete

namespace Erdos132.ElevenTriangleCards

open Erdos132.PatternRestriction Erdos132.TenDeletionBudget Erdos132.TenDeletionTransport

abbrev V := Fin 9
abbrev C := Fin 4
abbrev Table := Colouring 9 4

def degree (d : Table) (v : V) (c : C) : ℕ :=
  Fintype.card {x : V // x≠v ∧ label d v x=c}

def internalCount (d : Table) (v : V) (c : C) : ℕ :=
  Fintype.card {p : V×V // p.1≠p.2 ∧ p.1≠v ∧ p.2≠v ∧ label d p.1 p.2=c} / 2

def light (n : ℕ) : Prop := n=2 ∨ n=4 ∨ n=5
instance (n : ℕ) : Decidable (light n) := inferInstanceAs (Decidable (n=2 ∨ n=4 ∨ n=5))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
/-- The four nine-site tables have two small finite invariants. A colour
used 2, 4, or 5 times on the old eight sites has at most two new spokes.
Whenever the full table is not 2-regular in each colour, the eight old
sites contain such a colour, regardless of which ninth point is removed. -/
theorem model_light : ∀ (m : C) (v : V) (c : C),
    light (internalCount (Model m) v c) → degree (Model m) v c ≤ 2 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem model_shape : ∀ (m : C) (v : V),
    (∀ x c, degree (Model m) x c=2) ∨ ∃ c, light (internalCount (Model m) v c) := by decide

private noncomputable def asPerm {n : ℕ} (f : Fin n ↪ Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective)

theorem degree_transport {d e : Table} (h : Embedding d e) (x : V) (c : C) :
    degree d x c = degree e (h.site x) (h.colour c) := by
  let v := asPerm h.site
  let u := asPerm h.colour
  have edge (a b : V) (ne : a≠b) : label e (v a) (v b) = u (label d a b) := h.edges a b ne
  apply Fintype.card_congr (Equiv.subtypeEquiv v ?_)
  intro a
  change (a≠x ∧ label d x a=c) ↔ (v a≠v x ∧ label e (v x) (v a)=u c)
  by_cases ax : a=x
  · simp [ax]
  · have xa : x≠a := fun eq => ax eq.symm
    constructor
    · intro src
      exact ⟨v.injective.ne ax,(edge x a xa).trans (congrArg u src.2)⟩
    · intro target
      exact ⟨ax,u.injective ((edge x a xa).symm.trans target.2)⟩

theorem internal_transport {d e : Table} (h : Embedding d e) (x : V) (c : C) :
    internalCount d x c = internalCount e (h.site x) (h.colour c) := by
  let v := asPerm h.site
  let u := asPerm h.colour
  have edge (a b : V) (ne : a≠b) : label e (v a) (v b) = u (label d a b) := h.edges a b ne
  apply congrArg (fun n : ℕ => n/2)
  apply Fintype.card_congr (Equiv.subtypeEquiv (v.prodCongr v) ?_)
  rintro ⟨a,b⟩
  change (a≠b ∧ a≠x ∧ b≠x ∧ label d a b=c) ↔
    (v a≠v b ∧ v a≠v x ∧ v b≠v x ∧ label e (v a) (v b)=u c)
  by_cases ab : a=b
  · simp [ab]
  · simp [ab,edge a b ab]

/-- The small colour bounds hold on every realizable colouring, via the
unconditional classification of all nine-site four-distance patterns. -/
theorem physical_card (d : Table) (rd : Realizable d) (z : V) :
    (∀ c, light (internalCount d z c) → degree d z c ≤ 2) ∧
    ((∀ v c, degree d v c=2) ∨ ∃ c, light (internalCount d z c)) := by
  obtain ⟨m,⟨h⟩⟩ := NineTenComplete.classify d rd
  let v := asPerm h.site
  let u := asPerm h.colour
  obtain ⟨x,rfl⟩ := v.surjective z
  constructor
  · intro c
    obtain ⟨r,rfl⟩ := u.surjective c
    change light (internalCount d (h.site x) (h.colour r)) → degree d (h.site x) (h.colour r) ≤ 2
    rw [← internal_transport h x r, ← degree_transport h x r]
    exact model_light m x r
  · rcases model_shape m x with regular | ⟨c,small⟩
    · left
      intro a b
      obtain ⟨i,rfl⟩ := v.surjective a
      obtain ⟨j,rfl⟩ := u.surjective b
      exact (degree_transport h i j).symm.trans (regular i j)
    · refine Or.inr ⟨h.colour c,?_⟩
      change light (internalCount d (h.site x) (h.colour c))
      rw [←internal_transport h x c]
      exact small

/-- Three four-distance completions of a common eight-site core must each be
2-regular in every colour if all four full colour counts exceed eleven.
The total is the old edge count and the three disjoint old-to-new stars. -/
theorem three_regular (d : Fin 3 → Table) (real : ∀ i, Realizable (d i)) (z : V)
    (common : ∀ i c, internalCount (d i) z c = internalCount (d 0) z c)
    (popular : ∀ c, 12 ≤ internalCount (d 0) z c + degree (d 0) z c +
      degree (d 1) z c + degree (d 2) z c) :
    ∀ i v c, degree (d i) v c = 2 := by
  intro i
  rcases (physical_card (d i) (real i) z).2 with regular | ⟨c,small⟩
  · exact regular
  · rw [common] at small
    have bound (j : Fin 3) : degree (d j) z c ≤ 2 :=
      (physical_card (d j) (real j) z).1 c ((common j c).symm ▸ small)
    have total := popular c
    have a := bound 0
    have b := bound 1
    have e := bound 2
    rcases small with h | h | h <;> omega

end Erdos132.ElevenTriangleCards

#print axioms Erdos132.ElevenTriangleCards.model_light
#print axioms Erdos132.ElevenTriangleCards.model_shape
#print axioms Erdos132.ElevenTriangleCards.physical_card
#print axioms Erdos132.ElevenTriangleCards.three_regular
