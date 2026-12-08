module

public import HostCubicBase
import all CubicCycleBoundary

@[expose] public section

namespace Erdos552.HostCubic

variable {V : Type} {E : V → V → Prop}

/-- A neighbor isolated inside the open neighborhood. -/
private def unmatched (E : V → V → Prop) (v x : V) : Prop :=
  E v x ∧ ¬ ∃ w, E v w ∧ E x w

private theorem unmatched_of_single_edge
    (symm : ∀ a b, E a b → E b a) (loops : ∀ a, ¬ E a a)
    (sq : SquareFree E) (v a b c : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (cover : ∀ x, E v x ↔ x = a ∨ x = b ∨ x = c) (edge : E a b) :
    ∃ z, unmatched E v z ∧ ∀ w, unmatched E v w → w = z := by
  have ha : E v a := (cover a).2 (Or.inl rfl)
  have hb : E v b := (cover b).2 (Or.inr (Or.inl rfl))
  have hc : E v c := (cover c).2 (Or.inr (Or.inr rfl))
  have iso : ¬ ∃ w, E v w ∧ E c w := by
    rintro ⟨w, hw, hw'⟩
    rcases (cover w).1 hw with h | h | h <;> subst w
    · exact hbc (sq v a b c (fun e => loops a (e ▸ ha)) hb edge hc (symm _ _ hw'))
    · exact hac (sq v b a c (fun e => loops b (e ▸ hb)) ha (symm _ _ edge) hc (symm _ _ hw'))
    · exact loops _ hw'
  refine ⟨c, ⟨hc, iso⟩, ?_⟩
  rintro w ⟨hw, hnone⟩
  rcases (cover w).1 hw with rfl | rfl | rfl
  · exact False.elim (hnone ⟨b,hb,edge⟩)
  · exact False.elim (hnone ⟨a,ha,symm _ _ edge⟩)
  · rfl

private theorem parity_pigeonhole : ∀ i j k l : Fin 4,
    i.val % 2 ≠ j.val % 2 → i.val % 2 ≠ k.val % 2 → i.val % 2 ≠ l.val % 2 →
    j = k ∨ j = l ∨ k = l := by decide

private theorem core_unmatched (symm : ∀ a b, E a b → E b a)
    (loops : ∀ a, ¬ E a a) (sq : SquareFree E) (core : Fin 4 → V)
    (closed : wholeLeave E core) (degree : ∀ i, degreeThree E (core i)) (i : Fin 4) :
    ∃ z, unmatched E (core i) z ∧ ∀ w, unmatched E (core i) w → w = z := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,cover⟩ := degree i
  by_cases ab : E a b
  · exact unmatched_of_single_edge symm loops sq _ a b c hab hac hbc cover ab
  by_cases ac : E a c
  · exact unmatched_of_single_edge symm loops sq _ a c b hac hab (Ne.symm hbc)
      (fun x => by rw [cover]; grind) ac
  by_cases bc : E b c
  · exact unmatched_of_single_edge symm loops sq _ b c a hbc (Ne.symm hab) (Ne.symm hac)
      (fun x => by rw [cover]; grind) bc
  have outside (x : V) (hx : E (core i) x) (iso : ¬ ∃ w, E (core i) w ∧ E x w) :
      ∃ j, x = core j ∧ i.val % 2 ≠ j.val % 2 :=
    (closed i x (fun e => loops x (e ▸ hx))).1 iso
  have mk (x : V) (h₁ : ¬ E x a) (h₂ : ¬ E x b) (h₃ : ¬ E x c) :
      ¬ ∃ w, E (core i) w ∧ E x w := by
    rintro ⟨w,hw,hw'⟩
    rcases (cover w).1 hw with rfl | rfl | rfl
    · exact h₁ hw'
    · exact h₂ hw'
    · exact h₃ hw'
  obtain ⟨j,hj,pj⟩ := outside a ((cover a).2 (Or.inl rfl)) (mk a (loops a) ab ac)
  obtain ⟨k,hk,pk⟩ := outside b ((cover b).2 (Or.inr (Or.inl rfl)))
    (mk b (fun h => ab (symm _ _ h)) (loops b) bc)
  obtain ⟨l,hl,pl⟩ := outside c ((cover c).2 (Or.inr (Or.inr rfl)))
    (mk c (fun h => ac (symm _ _ h)) (fun h => bc (symm _ _ h)) (loops c))
  rcases parity_pigeonhole i j k l pj pk pl with rfl | rfl | rfl
  · exact False.elim (hab (hj.trans hk.symm))
  · exact False.elim (hac (hj.trans hl.symm))
  · exact False.elim (hbc (hk.trans hl.symm))

private def table (a b c d i : Fin 4) : Fin 4 :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

private def renumber (flip : Bool) (i : Fin 4) : Fin 4 :=
  if flip then table 0 3 2 1 i else i

private theorem renumber_inv : ∀ (b : Bool) (i : Fin 4), renumber b (renumber b i) = i := by decide
private theorem renumber_par : ∀ (b : Bool) (i : Fin 4), (renumber b i).val % 2 = i.val % 2 := by decide

private theorem normalize_table : ∀ a b c d : Fin 4,
    (∀ i, (table a b c d i).val % 2 ≠ i.val % 2) →
    (∀ i, table a b c d (table a b c d i) = i) →
    ∃ f : Bool, ∀ i, table a b c d (renumber f i) = renumber f (CubicCycleBoundary.mate i) := by
  decide

/-- A cubic core forming an entire leave four-cycle can be labelled so that
its only original edges are the opposite sides 01 and 23. -/
theorem extract_matching (symm : ∀ a b, E a b → E b a) (loops : ∀ a, ¬ E a a)
    (sq : SquareFree E) (core : Fin 4 → V) (inj : Injective core)
    (closed : wholeLeave E core) (degree : ∀ i, degreeThree E (core i)) :
    ∃ core' : Fin 4 → V, Injective core' ∧ wholeLeave E core' ∧
      (∀ i, degreeThree E (core' i)) ∧
      ∀ i j, E (core' i) (core' j) ↔ j = CubicCycleBoundary.mate i := by
  classical
  have select (i : Fin 4) : ∃ j, i.val % 2 ≠ j.val % 2 ∧ E (core i) (core j) ∧
      ∀ k : Fin 4, i.val % 2 ≠ k.val % 2 → E (core i) (core k) → k = j := by
    obtain ⟨z,hz,unique⟩ := core_unmatched symm loops sq core closed degree i
    have ne : core i ≠ z := fun h => loops z (h ▸ hz.1)
    obtain ⟨j, rfl, pj⟩ := (closed i z ne).1 hz.2
    refine ⟨j,pj,hz.1,?_⟩
    intro k pk edge
    apply inj
    apply unique
    exact ⟨edge,(closed i (core k) (fun e => pk (congrArg (fun t : Fin 4 => t.val % 2) (inj e)))).2 ⟨k,rfl,pk⟩⟩
  let m (i : Fin 4) := (select i).choose
  have spec (i : Fin 4) := (select i).choose_spec
  have par (i : Fin 4) : i.val % 2 ≠ (m i).val % 2 := (spec i).1
  have adj (i : Fin 4) : E (core i) (core (m i)) := (spec i).2.1
  have inv (i : Fin 4) : m (m i) = i :=
    ((spec (m i)).2.2 i (Ne.symm (par i)) (symm _ _ (adj i))).symm
  have equiv (i j : Fin 4) : E (core i) (core j) ↔ j = m i := by
    constructor
    · intro edge
      by_cases p : i.val % 2 ≠ j.val % 2
      · exact (spec i).2.2 j p edge
      · have q : (m i).val % 2 ≠ j.val % 2 := by have := par i; omega
        have n : core (m i) ≠ core j := fun e => q (congrArg (fun t : Fin 4 => t.val % 2) (inj e))
        have no := (closed (m i) (core j) n).2 ⟨j,rfl,q⟩
        exact False.elim (no ⟨core i,symm _ _ (adj i),symm _ _ edge⟩)
    · rintro rfl; exact adj i
  have mtab : table (m 0) (m 1) (m 2) (m 3) = m := by
    funext i
    have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨f, hf⟩ := normalize_table (m 0) (m 1) (m 2) (m 3)
    (by rw [mtab]; exact fun i => Ne.symm (par i)) (by rw [mtab]; exact inv)
  rw [mtab] at hf
  have ri : Injective (renumber f) := by
    intro i j h
    have hh := congrArg (renumber f) h
    simpa only [renumber_inv] using hh
  refine ⟨fun i => core (renumber f i), (by intro i j h; exact ri (inj h)), ?_, fun i => degree _, ?_⟩
  · intro i v hn
    rw [closed (renumber f i) v hn]
    constructor
    · rintro ⟨j, rfl, hp⟩
      exact ⟨renumber f j, congrArg core (renumber_inv f j).symm,
        by simpa only [renumber_par] using hp⟩
    · rintro ⟨j, rfl, hp⟩
      exact ⟨renumber f j,rfl,by simpa only [renumber_par] using hp⟩
  · intro i j
    rw [equiv, hf]
    exact ⟨fun h => ri h, fun h => congrArg _ h⟩

end Erdos552.HostCubic

#print axioms Erdos552.HostCubic.extract_matching
