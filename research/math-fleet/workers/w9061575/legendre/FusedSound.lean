import FastMachine
import MachineSound

namespace A257926Finite.Legendre.Machine

theorem terminal_spec {small : ℕ → ℕ} (fs : Facts small) {a x v : ℕ}
    (ha : a < 1868) (hx : x < xBound) (h : terminal small a x = some v) :
    phi x (cutoff a) = v := by
  by_cases h0 : a = 0
  · have hv : wheel x = v := by simpa [terminal, h0] using h
    rw [h0]
    exact (fs.wheel_ok x).symm.trans hv
  by_cases hx0 : x = 0
  · have hv : 0 = v := by simpa [terminal, h0, hx0] using h
    rw [hx0, phi_zero]
    exact hv
  by_cases hl : x ≤ cutoff a
  · have hv : 1 = v := by simpa [terminal, h0, hx0, hl] using h
    exact (phi_of_le (Nat.pos_of_ne_zero hx0) hl).trans hv
  by_cases hc : x < 200000 ∧ x ≤ cutoff a * cutoff a
  · have hv : small x + 1 - (a+5) = v := by simpa [terminal, h0, hx0, hl, hc] using h
    have hh := terminal_count fs (⟨a,x,false⟩ : Request) ⟨ha,hx⟩
      (Nat.pos_of_ne_zero hx0) (by change cutoff a ≤ x; omega) hc.1 hc.2
    exact hh.symm.trans hv
  · simp [terminal, h0, hx0, hl, hc] at h

theorem transition_terminal {small : ℕ → ℕ} {a x v : ℕ} (acc tail sign : ℕ)
    (h : terminal small a x = some v) : transition small acc tail a x sign = leaf acc tail sign v := by
  by_cases h0 : a = 0
  · have hv : wheel x = v := by simpa [terminal, h0] using h
    simp [transition, h0, hv]
  by_cases hx : x = 0
  · have hv : 0 = v := by simpa [terminal, h0, hx] using h
    simp [transition, h0, hx, ← hv]
  by_cases hp : x ≤ cutoff a
  · have hv : 1 = v := by simpa [terminal, h0, hx, hp] using h
    simp [transition, h0, hx, hp, ← hv]
  by_cases hq : x < 200000 ∧ x ≤ cutoff a * cutoff a
  · have hv : small x + 1 - (a+5) = v := by simpa [terminal, h0, hx, hp, hq] using h
    simp [transition, h0, hx, hp, hq, hv]
  · simp [terminal, h0, hx, hp, hq] at h

theorem fusedStep_eq (small : ℕ → ℕ) (w : ℕ) : fusedStep small w = fusedUnpack small w := by
  cases w <;> rfl

theorem fused_cons (small : ℕ → ℕ) {acc : ℕ} (ha : acc < modulus)
    (r : Request) (rs : List Request) (hr : r.Valid) :
    fusedStep small (pack acc (r::rs)) = fusedTransition small acc (stack rs) r.a r.x r.sign := by
  have hj := job_lt hr
  have hn : job r.a r.x r.sign + radix * stack rs ≠ 0 := by
    have hp := job_pos r
    omega
  have hA : r.a < aBound := by have h' := hr.1; unfold aBound; omega
  rw [fusedStep_eq]
  simp only [fusedUnpack, pack, stack, high ha, if_neg hn, low ha, low hj, high hj]
  have hu : job r.a r.x r.sign - 1 = r.x + xBound * (r.a + aBound*r.sign) := by unfold job; omega
  rw [hu, low hr.2, high hr.2, low hA, high hA]

theorem flipped_sign (r : Request) : (rightReq r).sign = 1-r.sign := by
  cases r with
  | mk a x b => cases b <;> rfl

theorem fused_preserves {small : ℕ → ℕ} (fs : Facts small) {target : ZMod modulus} {word : ℕ}
    (h : Represents target word) : Represents target (fusedStep small word) := by
  obtain ⟨acc, rs, ha, hall, rfl, hv⟩ := h
  cases rs with
  | nil =>
    have he : fusedStep small (pack acc []) = pack acc [] := by
      simp [fusedStep_eq, fusedUnpack, pack, stack, Nat.div_eq_of_lt ha]
    exact he.symm ▸ ⟨acc, [], ha, hall, rfl, hv⟩
  | cons r rs =>
    have hr := hall r List.mem_cons_self
    have hs : ∀ j ∈ rs, j.Valid := fun j hj => hall j (List.mem_cons_of_mem _ hj)
    rw [fused_cons small ha r rs hr]
    cases he : terminal small r.a r.x with
    | some v =>
      simpa only [fusedTransition, he] using
        (discharge hs (terminal_spec fs hr.1 hr.2 he).symm hv)
    | none =>
      have hn : r.a ≠ 0 := by intro h0; simp [terminal, h0] at he
      have hb := expand fs ha hr hn hs hv
      by_cases h1 : r.a = 1
      · have hp : phi r.x (cutoff 0) = phi r.x (cutoff 1) +
            phi (r.x / cutoff 1) (cutoff 0) := phi_step (fs.next_ok 0 (by decide)) r.x
        have hw : wheel r.x - wheel (r.x/cutoff r.a) = phi r.x (cutoff r.a) := by
          rw [h1, fs.wheel_ok, fs.wheel_ok]
          omega
        simpa only [fusedTransition, he, if_pos h1] using (discharge hs hw hv)
      · cases ht : terminal small (r.a-1) (r.x/cutoff r.a) with
        | none => simpa only [fusedTransition, he, if_neg h1, ht] using hb
        | some u =>
          have hm := step_preserves fs hb
          rw [children_eq, step_cons small ha (rightReq r) (leftReq r :: rs) (right_valid hr)] at hm
          have hh : terminal small (rightReq r).a (rightReq r).x = some u := ht
          rw [transition_terminal _ _ _ hh, flipped_sign] at hm
          rcases r with ⟨ra, rx, rb⟩
          cases rb <;> simpa [fusedTransition, he, h1, ht, stack, leftReq, Request.sign] using hm

theorem fused_run_preserves {small : ℕ → ℕ} (fs : Facts small) {target : ZMod modulus} {w : ℕ}
    (hw : Represents target w) (n : ℕ) : Represents target (fusedRun small n w) := by
  induction n with
  | zero => exact hw
  | succ n ih => exact fused_preserves fs ih

theorem fused_accepted {small : ℕ → ℕ} (fs : Facts small) {a x steps result : ℕ}
    (ha : a < 1868) (hx : x < xBound) (hr : result < modulus)
    (h : fusedRun small steps (initial a x) = result) : phi x (cutoff a) = result := by
  let r : Request := ⟨a, x, false⟩
  have hstart : Represents (phi x (cutoff a) : ZMod modulus) (initial a x) := by
    refine ⟨0, [r], positive_modulus, ?_, ?_, ?_⟩
    · intro j hj
      have he : j = r := by simpa using hj
      simpa [he, r, Request.Valid] using And.intro ha hx
    · simp [r, initial, pack, stack, Request.sign]
    · simp [r, value, signed]
  have hend := fused_run_preserves fs hstart steps
  rw [h] at hend
  obtain ⟨acc, rs, hacc, _, hw, hv⟩ := hend
  cases rs with
  | nil =>
    simp [pack, stack] at hw
    simp only [value, add_zero] at hv
    have hc := congrArg ZMod.val hv
    have hx' : phi x (cutoff a) < modulus := by
      have hl := phi_le x (cutoff a)
      unfold xBound at hx
      unfold modulus
      omega
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hacc, Nat.mod_eq_of_lt hx'] at hc
    omega
  | cons r rs =>
    have he := pack_large (acc:=acc) r rs
    omega


end A257926Finite.Legendre.Machine
