import Mathlib

noncomputable section

open Set
open scoped BigOperators

namespace WastlundMatchingExchange

variable {I R : Type*}

def orbitSetoid (f : I → I) : Setoid I where
  r a b := ∃ p q : ℕ, f^[p] a = f^[q] b
  iseqv := {
    refl := fun _ => ⟨0, 0, rfl⟩
    symm := by rintro a b ⟨p, q, h⟩; exact ⟨q, p, h.symm⟩
    trans := by
      rintro a b c ⟨p, q, h⟩ ⟨r, s, g⟩
      refine ⟨r+p, q+s, ?_⟩
      calc
        f^[r+p] a = f^[r] (f^[p] a) := Function.iterate_add_apply _ _ _ _
        _ = f^[r] (f^[q] b) := congrArg _ h
        _ = f^[q] (f^[r] b) := by
          rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
        _ = f^[q] (f^[s] c) := congrArg _ g
        _ = f^[q+s] c := (Function.iterate_add_apply _ _ _ _).symm }

def successor (old new : I ↪ R) (c : I) : I := by
  classical
  exact if h : ∃ d, old d = new c then h.choose else c

theorem next_of_row (old new : I ↪ R) {c d : I} (h : old d = new c) :
    successor old new c = d := by
  classical
  have hex : ∃ t, old t = new c := ⟨d,h⟩
  simpa only [successor, dif_pos hex] using old.injective (hex.choose_spec.trans h.symm)

theorem next_missing (old new : I ↪ R) {c : I} (h : new c ∉ range old) :
    successor old new c = c := by
  classical
  have hn : ¬ ∃ d, old d = new c := h
  simp [successor, hn]

abbrev Block (old new : I ↪ R) := Quotient (orbitSetoid (successor old new))
abbrev blockOf (old new : I ↪ R) (c : I) : Block old new := Quotient.mk _ c

theorem shared_block (old new : I ↪ R) {c d : I} (h : old d = new c) :
    blockOf old new c = blockOf old new d := by
  apply Quotient.sound
  exact ⟨1,0,by simpa using next_of_row old new h⟩

theorem missing_unique (old new : I ↪ R) {a b : I}
    (ha : new a ∉ range old) (hb : new b ∉ range old)
    (h : blockOf old new a = blockOf old new b) : a = b := by
  obtain ⟨p, q, he⟩ := Quotient.exact h
  have hfix (n : ℕ) (c : I) (hc : successor old new c = c) : (successor old new)^[n] c = c := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, hc, ih]
  rw [hfix p a (next_missing old new ha), hfix q b (next_missing old new hb)] at he
  exact he

def flip (old new : I ↪ R) (b : Block old new) : I ↪ R := by
  classical
  refine ⟨fun c => if blockOf old new c = b then new c else old c, ?_⟩
  intro x y he
  by_cases hx : blockOf old new x = b <;> by_cases hy : blockOf old new y = b
  · exact new.injective (by simpa [hx,hy] using he)
  · have hm : new x = old y := by simpa [hx,hy] using he
    exact (hy ((shared_block old new hm.symm).symm.trans hx)).elim
  · have hm : old x = new y := by simpa [hx,hy] using he
    exact (hx ((shared_block old new hm).symm.trans hy)).elim
  · exact old.injective (by simpa [hx,hy] using he)

@[simp] theorem flip_on (old new : I ↪ R) (b : Block old new) (c : I)
    (h : blockOf old new c = b) : flip old new b c = new c := by
  classical
  change (if blockOf old new c = b then new c else old c) = new c
  exact if_pos h

@[simp] theorem flip_off (old new : I ↪ R) (b : Block old new) (c : I)
    (h : blockOf old new c ≠ b) : flip old new b c = old c := by
  classical
  change (if blockOf old new c = b then new c else old c) = old c
  exact if_neg h

theorem flip_common (old new : I ↪ R) (b : Block old new) :
    range old ∩ range new ⊆ range (flip old new b) := by
  classical
  rintro _ ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩
  have hcd := shared_block old new hd.symm
  by_cases hc : blockOf old new c = b
  · refine ⟨d, ?_⟩
    simpa [hcd.trans hc] using hd
  · exact ⟨c, by simp [hc]⟩

theorem flip_one_new (old new : I ↪ R) (b : Block old new) {c d : I}
    (hc : flip old new b c ∉ range old) (hd : flip old new b d ∉ range old) : c = d := by
  classical
  have hx (a : I) (ha : flip old new b a ∉ range old) : blockOf old new a = b := by
    by_contra hn
    exact ha ⟨a,by simp [hn]⟩
  have c' := hx c hc
  have d' := hx d hd
  apply missing_unique old new (by simpa [c'] using hc) (by simpa [d'] using hd)
  exact c'.trans d'.symm

/-- An actual improvement of complete column assignments can be realized by
one block. All commonly used rows remain used and at most one new row enters. -/
theorem improvingExchange [Fintype I] (old new : I ↪ R) (cost : I → R → ℝ)
    (less : ∑ c, cost c (new c) < ∑ c, cost c (old c)) :
    ∃ b : Block old new, (∑ c, cost c (flip old new b c)) < ∑ c, cost c (old c) ∧
      range old ∩ range new ⊆ range (flip old new b) ∧
      ∀ c d, flip old new b c ∉ range old → flip old new b d ∉ range old → c = d := by
  classical
  letI : Fintype (Block old new) := Fintype.ofFinite _
  let d := fun c => cost c (new c) - cost c (old c)
  have total : (∑ b : Block old new, ∑ c, if blockOf old new c = b then d c else 0) =
      ∑ c, d c := by rw [Finset.sum_comm]; simp
  have neg : (∑ c, d c) < 0 := by simpa [d, Finset.sum_sub_distrib] using sub_neg.mpr less
  obtain ⟨b, hb⟩ : ∃ b : Block old new,
      (∑ c, if blockOf old new c = b then d c else 0) < 0 := by
    by_contra! h
    have nn := Finset.sum_nonneg (s := Finset.univ) (fun b _ => h b)
    rw [total] at nn
    exact (not_le_of_gt neg) nn
  refine ⟨b, ?_, flip_common old new b, fun c d => flip_one_new old new b⟩
  apply sub_neg.mp
  rw [← Finset.sum_sub_distrib]
  convert hb using 1
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : blockOf old new c = b <;> simp [d, hc]

end WastlundMatchingExchange
