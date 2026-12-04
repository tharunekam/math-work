import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite counting by disjoint pin windows

A finite family consists of pairs `(pin, circle)`. Every pair has a blue
witness in its pin's window. Disjoint windows identify the pin of every
witness fiber; a bound on its fixed-pin multiplicity then bounds the fiber.

The types and relations are abstract. Geometry, the existence of witnesses,
and the fixed-pin multiplicity are explicit hypotheses. These counting
lemmas do not assert the unrestricted Erdős 104 conjecture.
-/

namespace W15PinWindowCounting

open scoped BigOperators

variable {Pin Circle Blue Color : Type*}

open scoped Classical in
/-- A supplied charge map reduces disjoint-window counting to bounded fibers. -/
theorem card_le_of_window_charge
    (F : Finset (Pin × Circle)) (B : Finset Blue) (k : ℕ)
    (window : Pin → Blue → Prop) (witness : Pin × Circle → Blue → Prop)
    (charge : Pin × Circle → Blue)
    (hcharge : ∀ e ∈ F, charge e ∈ B ∧ window e.1 (charge e) ∧ witness e (charge e))
    (hdisjoint : ∀ e ∈ F, ∀ e' ∈ F, ∀ b,
      window e.1 b → window e'.1 b → e.1 = e'.1)
    (hmultiplicity : ∀ i b, (F.filter fun e => e.1 = i ∧ witness e b).card ≤ k) :
    F.card ≤ k * B.card := by
  classical
  have hfiber : ∀ b ∈ B, (F.filter fun e => charge e = b).card ≤ k := by
    intro b _hb
    by_cases hne : (F.filter fun e => charge e = b).Nonempty
    · obtain ⟨e₀, he₀⟩ := hne
      obtain ⟨he₀F, he₀b⟩ := Finset.mem_filter.mp he₀
      have hw₀ : window e₀.1 b := by
        simpa only [he₀b] using (hcharge e₀ he₀F).2.1
      have hsubset : (F.filter fun e => charge e = b) ⊆
          F.filter fun e => e.1 = e₀.1 ∧ witness e b := by
        intro e he
        obtain ⟨heF, heb⟩ := Finset.mem_filter.mp he
        have hw : window e.1 b := by
          simpa only [heb] using (hcharge e heF).2.1
        have hr : witness e b := by
          simpa only [heb] using (hcharge e heF).2.2
        exact Finset.mem_filter.mpr ⟨heF, hdisjoint e heF e₀ he₀F b hw hw₀, hr⟩
      exact (Finset.card_le_card hsubset).trans (hmultiplicity e₀.1 b)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact Nat.zero_le _
  calc
    F.card = ∑ b ∈ B, (F.filter fun e => charge e = b).card :=
      Finset.card_eq_sum_card_fiberwise fun e he => (hcharge e he).1
    _ ≤ ∑ _b ∈ B, k := Finset.sum_le_sum hfiber
    _ = k * B.card := by simp [Nat.mul_comm]

open scoped Classical in
/-- Witness existence suffices: choose charges only after handling an empty family. -/
theorem card_le_of_disjoint_windows
    (F : Finset (Pin × Circle)) (B : Finset Blue) (k : ℕ)
    (window : Pin → Blue → Prop) (witness : Pin × Circle → Blue → Prop)
    (hexists : ∀ e ∈ F, ∃ b ∈ B, window e.1 b ∧ witness e b)
    (hdisjoint : ∀ e ∈ F, ∀ e' ∈ F, ∀ b,
      window e.1 b → window e'.1 b → e.1 = e'.1)
    (hmultiplicity : ∀ i b, (F.filter fun e => e.1 = i ∧ witness e b).card ≤ k) :
    F.card ≤ k * B.card := by
  classical
  by_cases hne : F.Nonempty
  · obtain ⟨e₀, he₀⟩ := hne
    obtain ⟨b₀, _hb₀⟩ := hexists e₀ he₀
    let charge : Pin × Circle → Blue := fun e =>
      if he : e ∈ F then Classical.choose (hexists e he) else b₀
    apply card_le_of_window_charge F B k window witness charge
    · intro e he
      simpa only [charge, dif_pos he] using Classical.choose_spec (hexists e he)
    · exact hdisjoint
    · exact hmultiplicity
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    exact Nat.zero_le _

open scoped Classical in
/-- The two-circle multiplicity specialization of disjoint-window charging. -/
theorem card_le_two_mul_card_of_disjoint_windows
    (F : Finset (Pin × Circle)) (B : Finset Blue)
    (window : Pin → Blue → Prop) (witness : Pin × Circle → Blue → Prop)
    (hexists : ∀ e ∈ F, ∃ b ∈ B, window e.1 b ∧ witness e b)
    (hdisjoint : ∀ e ∈ F, ∀ e' ∈ F, ∀ b,
      window e.1 b → window e'.1 b → e.1 = e'.1)
    (hmultiplicity : ∀ i b, (F.filter fun e => e.1 = i ∧ witness e b).card ≤ 2) :
    F.card ≤ 2 * B.card :=
  card_le_of_disjoint_windows F B 2 window witness hexists hdisjoint hmultiplicity

open scoped Classical in
/-- Sum the charging bound when windows are disjoint within each color class. -/
theorem card_le_of_colored_windows
    (F : Finset (Pin × Circle)) (B : Finset Blue) (C : Finset Color) (k : ℕ)
    (window : Pin → Blue → Prop) (witness : Pin × Circle → Blue → Prop)
    (color : Pin → Color)
    (hexists : ∀ e ∈ F, ∃ b ∈ B, window e.1 b ∧ witness e b)
    (hcolors : ∀ e ∈ F, color e.1 ∈ C)
    (hdisjoint : ∀ e ∈ F, ∀ e' ∈ F, color e.1 = color e'.1 → ∀ b,
      window e.1 b → window e'.1 b → e.1 = e'.1)
    (hmultiplicity : ∀ i b, (F.filter fun e => e.1 = i ∧ witness e b).card ≤ k) :
    F.card ≤ k * C.card * B.card := by
  classical
  have hclass : ∀ c ∈ C, (F.filter fun e => color e.1 = c).card ≤ k * B.card := by
    intro c _hc
    apply card_le_of_disjoint_windows (F.filter fun e => color e.1 = c) B k window witness
    · intro e he
      exact hexists e (Finset.mem_filter.mp he).1
    · intro e he e' he' b hw hw'
      obtain ⟨heF, hec⟩ := Finset.mem_filter.mp he
      obtain ⟨he'F, he'c⟩ := Finset.mem_filter.mp he'
      exact hdisjoint e heF e' he'F (hec.trans he'c.symm) b hw hw'
    · intro i b
      apply (Finset.card_le_card ?_).trans (hmultiplicity i b)
      intro e he
      obtain ⟨heclass, heib⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heclass).1, heib⟩
  calc
    F.card = ∑ c ∈ C, (F.filter fun e => color e.1 = c).card :=
      Finset.card_eq_sum_card_fiberwise hcolors
    _ ≤ ∑ _c ∈ C, k * B.card := Finset.sum_le_sum hclass
    _ = k * C.card * B.card := by simp [Nat.mul_comm, Nat.mul_left_comm]

open scoped Classical in
/-- At most `2*M` classes with multiplicity two give the budget `4*M*|B|`. -/
theorem card_le_four_mul_of_two_mul_colors
    (F : Finset (Pin × Circle)) (B : Finset Blue) (C : Finset Color) (M : ℕ)
    (window : Pin → Blue → Prop) (witness : Pin × Circle → Blue → Prop)
    (color : Pin → Color)
    (hexists : ∀ e ∈ F, ∃ b ∈ B, window e.1 b ∧ witness e b)
    (hcolors : ∀ e ∈ F, color e.1 ∈ C)
    (hdisjoint : ∀ e ∈ F, ∀ e' ∈ F, color e.1 = color e'.1 → ∀ b,
      window e.1 b → window e'.1 b → e.1 = e'.1)
    (hmultiplicity : ∀ i b, (F.filter fun e => e.1 = i ∧ witness e b).card ≤ 2)
    (hC : C.card ≤ 2 * M) :
    F.card ≤ 4 * M * B.card := by
  calc
    F.card ≤ 2 * C.card * B.card :=
      card_le_of_colored_windows F B C 2 window witness color hexists hcolors
        hdisjoint hmultiplicity
    _ ≤ 2 * (2 * M) * B.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hC)
    _ = 4 * M * B.card := by simp [← Nat.mul_assoc]

end W15PinWindowCounting

#print axioms W15PinWindowCounting.card_le_of_window_charge
#print axioms W15PinWindowCounting.card_le_of_disjoint_windows
#print axioms W15PinWindowCounting.card_le_two_mul_card_of_disjoint_windows
#print axioms W15PinWindowCounting.card_le_of_colored_windows
#print axioms W15PinWindowCounting.card_le_four_mul_of_two_mul_colors
