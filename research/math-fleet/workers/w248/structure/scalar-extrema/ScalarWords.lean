import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace MO515077.ScalarWords

variable {G : Type*} [Group G]

/-- A word in a specified alphabet, in the same order as the registered product. -/
def Spells (A : G → Prop) (z : G) (d : ℕ) : Prop :=
  ∃ w : List G, w.length = d ∧ (∀ x ∈ w, A x) ∧ w.prod = z

private theorem split_at_letter {a : G} {w : List G} (h : a ∈ w) :
    ∃ p q : List G, w = p ++ a :: q := by
  induction w with
  | nil => simp at h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with h | h
    · subst b
      exact ⟨[], bs, rfl⟩
    · obtain ⟨p, q, e⟩ := ih h
      exact ⟨b :: p, q, by simp [e]⟩

/-- A central product allows any chosen occurrence to be rotated to the end
and then deleted. The certificate is the actual list of the remaining letters. -/
theorem delete_occurrence {A : G → Prop} {z a : G} {w : List G}
    (letters : ∀ x ∈ w, A x) (word : w.prod = z)
    (central : ∀ x : G, z * x = x * z) (occurs : a ∈ w) :
    ∃ d, w.length = d + 1 ∧ Spells A (z * a⁻¹) d := by
  obtain ⟨p, q, rfl⟩ := split_at_letter occurs
  simp only [List.prod_append, List.prod_cons] at word
  have rot : (q.prod * p.prod) * a = z := by
    apply mul_right_cancel (b := q.prod)
    calc
      (q.prod * p.prod * a) * q.prod = q.prod * (p.prod * (a * q.prod)) := by
        simp only [mul_assoc]
      _ = q.prod * z := by rw [word]
      _ = z * q.prod := (central _).symm
  refine ⟨(q ++ p).length, ?_, q ++ p, rfl, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons]
    omega
  · intro x hx
    rcases List.mem_append.mp hx with hq | hp
    · exact letters x (List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr hq))))
    · exact letters x (List.mem_append.mpr (Or.inl hp))
  · simpa [List.prod_append, mul_assoc] using congrArg (· * a⁻¹) rot

/-- Inverting a spelling of an involution converts each particular occurrence
to its inverse without changing the word length. -/
theorem invert_spelling {A : G → Prop} (closed : ∀ x, A x → A x⁻¹)
    {z a : G} {w : List G} (letters : ∀ x ∈ w, A x) (word : w.prod = z)
    (invol : z⁻¹ = z) (occurs : a ∈ w) :
    ∃ v : List G, v.length = w.length ∧ (∀ x ∈ v, A x) ∧ v.prod = z ∧ a⁻¹ ∈ v := by
  refine ⟨(w.map fun x => x⁻¹).reverse, by simp, ?_, ?_, ?_⟩
  · intro x hx
    have hm := List.mem_reverse.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    exact closed _ (letters _ hb)
  · rw [← List.prod_inv_reverse, word, invol]
  · exact List.mem_reverse.mpr (List.mem_map.mpr ⟨a, occurs, rfl⟩)

/-- Every shortest spelling that uses a letter yields exact predecessor
lengths in both signed directions at a central involution. -/
theorem both_predecessors {A : G → Prop} (closed : ∀ x, A x → A x⁻¹)
    {z a : G} {w : List G} (letters : ∀ x ∈ w, A x) (word : w.prod = z)
    (central : ∀ x : G, z * x = x * z) (invol : z⁻¹ = z) (occurs : a ∈ w)
    (shortest : ∀ d, Spells A z d → w.length ≤ d) :
    ∃ d, w.length = d + 1 ∧ Spells A (z * a) d ∧ Spells A (z * a⁻¹) d ∧
      (∀ e, Spells A (z * a) e → d ≤ e) ∧
      (∀ e, Spells A (z * a⁻¹) e → d ≤ e) := by
  obtain ⟨d, hd, hminus⟩ := delete_occurrence letters word central occurs
  obtain ⟨v, vl, va, vz, vi⟩ := invert_spelling closed letters word invol occurs
  obtain ⟨f, hf, hplus⟩ := delete_occurrence va vz central vi
  have eq : f = d := by omega
  subst f
  have plus : Spells A (z * a) d := by simpa using hplus
  have append (x : G) (hx : A x) {y : G} {e : ℕ} (hy : Spells A y e) :
      Spells A (y * x) (e+1) := by
    obtain ⟨l, hl, ha, he⟩ := hy
    refine ⟨l ++ [x], by simp [hl], ?_, by simp [List.prod_append, he]⟩
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact ha t h
    · exact (List.mem_singleton.mp h).symm ▸ hx
  refine ⟨d, hd, plus, hminus, ?_, ?_⟩
  · intro e h
    have hz : Spells A z (e + 1) := by
      simpa [mul_assoc] using append a⁻¹ (closed _ (letters a occurs)) h
    have := shortest _ hz
    omega
  · intro e h
    have hz : Spells A z (e + 1) := by
      simpa [mul_assoc] using append a (letters a occurs) h
    have := shortest _ hz
    omega

#print axioms delete_occurrence
#print axioms invert_spelling
#print axioms both_predecessors

end MO515077.ScalarWords
