import PortSemantics

/-! A satisfied clause cannot report a conflict in a lane carrying valid facts. -/
namespace W40BitRoute

theorem no_conflict_at {P : Nat → Prop} (k : Circuit) {s : Nat}
    (v : Valid P (ports k s)) (i : Nat) (localModel : Satisfied P i) :
    (conflicts k s).testBit i = false := by
  cases he : (conflicts k s).testBit i
  · rfl
  · exfalso
    simp only [conflicts, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at he
    have ha := v i he.1.1.1.1
    have hb := v (i+2) (by simpa only [Nat.add_comm] using he.1.1.1.2)
    have hc := v (i+4) (by simpa only [Nat.add_comm] using he.1.1.2)
    have hd := v (i+6) (by simpa only [Nat.add_comm] using he.1.2)
    rcases localModel.hasTrue with xa | xb | xc | xd
    · exact localModel.a ha xa
    · exact localModel.b hb xb
    · exact localModel.c hc xc
    · exact localModel.d hd xd

theorem nonzero_bit {x : Nat} (h : x ≠ 0) : ∃ i, x.testBit i = true := by
  apply Classical.byContradiction
  intro hn
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  cases hi : x.testBit i
  · simp
  · exact False.elim (hn ⟨i,hi⟩)

theorem hit_lane (w rows mask lane : Nat) (h : eachBlock w rows mask = true) (within : lane < rows) :
    ∃ i, i < w ∧ mask.testBit (lane*w+i) = true := by
  induction rows generalizing mask lane with
  | zero => omega
  | succ n ih =>
    simp only [eachBlock, Bool.and_eq_true, bne_iff_ne] at h
    cases lane with
    | zero =>
      obtain ⟨i,hi⟩ := nonzero_bit h.1
      simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact ⟨i,hi.1,by simpa only [Nat.zero_mul,Nat.zero_add] using hi.2⟩
    | succ j =>
      obtain ⟨i,hi,ht⟩ := ih (mask >>> w) j h.2 (by omega)
      exact ⟨i,hi,by simpa only [Nat.testBit_shiftRight, Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht⟩

end W40BitRoute
#print axioms W40BitRoute.hit_lane
#print axioms W40BitRoute.no_conflict_at
