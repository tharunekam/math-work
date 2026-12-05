import WireProof

/-! Interpret bitset facts and unit propagation without a computational axiom. -/
namespace W40BitRoute

def Valid (P : Nat → Prop) (x : Nat) : Prop := ∀ i, x.testBit i = true → P i

theorem valid_or {P : Nat → Prop} {x y : Nat} (a : Valid P x) (b : Valid P y) : Valid P (x ||| y) := by
  intro i h
  rcases Bool.or_eq_true_iff.mp ((Nat.testBit_or x y i) ▸ h) with hx | hy
  · exact a i hx
  · exact b i hy

theorem valid_switch {P : Nat → Prop} {x : Nat} {s : Stage} (ok : legal s) (p : Valid P x) :
    Valid (fun i => P (wire s i)) (switch x s) := by
  intro i h
  exact p _ ((switch_at ok x i) ▸ h)

def Links (P : Nat → Prop) (s : Stage) : Prop :=
  ∀ i, s.1 ≤ i → s.2.testBit i = true → (P (i-s.1) ↔ P i)

theorem spread_valid {P : Nat → Prop} (xs : List Stage) (lx : ∀ s ∈ xs, Links P s)
    {state : Nat} (hs : Valid P state) : Valid P (spread xs state) := by
  induction xs generalizing state with
  | nil => exact hs
  | cons q qs ih =>
    apply ih (fun s h => lx s (List.mem_cons_of_mem _ h)) (state := state ||| ((state <<< q.1) &&& q.2))
    apply valid_or hs
    intro i h
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    exact (lx q (List.mem_cons_self ..) i h.1.1 h.2).mp (hs _ h.1.2)

theorem collect_valid {P : Nat → Prop} (xs : List Stage) (lx : ∀ s ∈ xs, Links P s)
    {state : Nat} (hs : Valid P state) : Valid P (collect xs state) := by
  induction xs with
  | nil => exact hs
  | cons q qs ih =>
    have hg := ih (fun s h => lx s (List.mem_cons_of_mem _ h))
    change Valid P (collect qs state ||| ((collect qs state &&& q.2) >>> q.1))
    apply valid_or hg
    intro i h
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at h
    have result := (lx q (List.mem_cons_self ..) (q.1+i) (by omega) h.2).mpr (hg _ h.1)
    simpa using result

structure Satisfied (P : Nat → Prop) (base : Nat) : Prop where
  hasTrue : P (base+1) ∨ P (base+3) ∨ P (base+5) ∨ P (base+7)
  a : P base → ¬ P (base+1)
  b : P (base+2) → ¬ P (base+3)
  c : P (base+4) → ¬ P (base+5)
  d : P (base+6) → ¬ P (base+7)

theorem need_a {P : Nat → Prop} {i : Nat} (h : Satisfied P i) (b : P (i+2))
    (c : P (i+4)) (d : P (i+6)) : P (i+1) :=
  h.hasTrue.resolve_right (fun v => v.elim (h.b b) (fun w => w.elim (h.c c) (h.d d)))

theorem need_b {P : Nat → Prop} {i : Nat} (h : Satisfied P i) (a : P i)
    (c : P (i+4)) (d : P (i+6)) : P (i+3) :=
  (h.hasTrue.resolve_left (h.a a)).resolve_right (fun v => v.elim (h.c c) (h.d d))

theorem need_c {P : Nat → Prop} {i : Nat} (h : Satisfied P i) (a : P i)
    (b : P (i+2)) (d : P (i+6)) : P (i+5) :=
  ((h.hasTrue.resolve_left (h.a a)).resolve_left (h.b b)).resolve_right (h.d d)

theorem need_d {P : Nat → Prop} {i : Nat} (h : Satisfied P i) (a : P i)
    (b : P (i+2)) (c : P (i+4)) : P (i+7) :=
  ((h.hasTrue.resolve_left (h.a a)).resolve_left (h.b b)).resolve_left (h.c c)

structure Gates (P : Nat → Prop) (i : Nat) : Prop where
  a : P (i+2) → P (i+4) → P (i+6) → P (i+1)
  b : P i → P (i+4) → P (i+6) → P (i+3)
  c : P i → P (i+2) → P (i+6) → P (i+5)
  d : P i → P (i+2) → P (i+4) → P (i+7)

theorem gates_of_model {P : Nat → Prop} {i : Nat} (h : Satisfied P i) : Gates P i :=
  ⟨need_a h,need_b h,need_c h,need_d h⟩

theorem force_valid {P : Nat → Prop} (k : Circuit) {raw : Nat} (valid : Valid P raw)
    (model : ∀ j, k.starts.testBit j = true → Gates P j) : Valid P (forcePorts k raw) := by
  intro i hi
  simp only [forcePorts, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
             Nat.testBit_shiftRight, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hi
  rcases hi with ((⟨le, ⟨⟨⟨b, ok⟩, ⟨c, _⟩⟩, ⟨d, _⟩⟩⟩ | ⟨le, ⟨⟨⟨a, ok⟩, ⟨c, _⟩⟩, ⟨d, _⟩⟩⟩) |
      ⟨le, ⟨⟨⟨a, ok⟩, ⟨b, _⟩⟩, ⟨d, _⟩⟩⟩) | ⟨le, ⟨⟨⟨a, ok⟩, ⟨b, _⟩⟩, ⟨c, _⟩⟩⟩
  · have h := (model _ ok).a (valid _ (by simpa only [Nat.add_comm] using b))
        (valid _ (by simpa only [Nat.add_comm] using c)) (valid _ (by simpa only [Nat.add_comm] using d))
    simpa only [Nat.sub_add_cancel le] using h
  · have h := (model _ ok).b (valid _ a) (valid _ (by simpa only [Nat.add_comm] using c))
        (valid _ (by simpa only [Nat.add_comm] using d))
    simpa only [Nat.sub_add_cancel le] using h
  · have h := (model _ ok).c (valid _ a) (valid _ (by simpa only [Nat.add_comm] using b))
        (valid _ (by simpa only [Nat.add_comm] using d))
    simpa only [Nat.sub_add_cancel le] using h
  · have h := (model _ ok).d (valid _ a) (valid _ (by simpa only [Nat.add_comm] using b))
        (valid _ (by simpa only [Nat.add_comm] using c))
    simpa only [Nat.sub_add_cancel le] using h

end W40BitRoute

#print axioms W40BitRoute.spread_valid
#print axioms W40BitRoute.collect_valid
