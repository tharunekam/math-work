import FixedMachine
import FusedSound

namespace A257926Finite.Legendre.Machine

theorem nextFixed_correct {small f : ℕ → ℕ} (fs : Facts small) {j p : ℕ}
    (hj : j < 1867) (hp : p = cutoff (j+1)) (hf : ∀ z < xBound, f z = phi z (cutoff j))
    (x : ℕ) (hx : x < xBound) : nextFixed small f j p x = phi x (cutoff (j+1)) := by
  subst p
  have hy := lt_of_le_of_lt (Nat.div_le_self x (cutoff (j+1))) hx
  have hphi := phi_step (fs.next_ok j hj) x
  unfold nextFixed
  rw [hf _ hx]
  cases ht : terminal small j (x / cutoff (j+1)) with
  | none =>
    change phi x (cutoff j) - f (x / cutoff (j+1)) = _
    rw [hf _ hy]
    omega
  | some v =>
    have hv := terminal_spec fs (by omega) hy ht
    change phi x (cutoff j) - v = _
    omega

theorem fixedOne_correct {small : ℕ → ℕ} (fs : Facts small) (x : ℕ) (hx : x < xBound) :
    fixedOne small x = phi x (cutoff 1) :=
  nextFixed_correct fs (j:=0) (by decide) (by decide +kernel) (fun z _ => fs.wheel_ok z) x hx

theorem fixedTwo_correct {small : ℕ → ℕ} (fs : Facts small) (x : ℕ) (hx : x < xBound) :
    fixedTwo small x = phi x (cutoff 2) :=
  nextFixed_correct fs (j:=1) (by decide) (by decide +kernel) (fixedOne_correct fs) x hx

theorem fixedThree_correct {small : ℕ → ℕ} (fs : Facts small) (x : ℕ) (hx : x < xBound) :
    fixedThree small x = phi x (cutoff 3) :=
  nextFixed_correct fs (j:=2) (by decide) (by decide +kernel) (fixedTwo_correct fs) x hx

theorem fixedFour_correct {small : ℕ → ℕ} (fs : Facts small) (x : ℕ) (hx : x < xBound) :
    fixedFour small x = phi x (cutoff 4) :=
  nextFixed_correct fs (j:=3) (by decide) (by decide +kernel) (fixedThree_correct fs) x hx


theorem fixedTerminal_spec {small : ℕ → ℕ} (fs : Facts small) {a x v : ℕ}
    (ha : a < 1868) (hx : x < xBound) (h : fixedTerminal small a x = some v) :
    phi x (cutoff a) = v := by
  cases ht : terminal small a x with
  | some t =>
    have hv : t = v := by simpa only [fixedTerminal, ht, Option.some.injEq] using h
    exact (terminal_spec fs ha hx ht).trans hv
  | none =>
    by_cases h4 : a ≤ 4
    · interval_cases a
      · simp [fixedTerminal, ht] at h
      · exact (fixedOne_correct fs x hx).symm.trans (by simpa [fixedTerminal, ht] using h)
      · exact (fixedTwo_correct fs x hx).symm.trans (by simpa [fixedTerminal, ht] using h)
      · exact (fixedThree_correct fs x hx).symm.trans (by simpa [fixedTerminal, ht] using h)
      · exact (fixedFour_correct fs x hx).symm.trans (by simpa [fixedTerminal, ht] using h)
    · obtain ⟨k, hki⟩ : ∃ k, a = k+5 := ⟨a-5,by omega⟩
      subst a
      simp [fixedTerminal, ht] at h


theorem fixedStep_eq (small : ℕ → ℕ) (w : ℕ) : fixedStep small w = fixedUnpack small w := by
  cases w <;> rfl

theorem fixed_cons (small : ℕ → ℕ) {acc : ℕ} (ha : acc < modulus)
    (r : Request) (rs : List Request) (hr : r.Valid) :
    fixedStep small (pack acc (r::rs)) = fixedTransition small acc (stack rs) r.a r.x r.sign := by
  have hj := job_lt hr
  have hn : job r.a r.x r.sign + radix * stack rs ≠ 0 := by
    have hp := job_pos r
    omega
  have hA : r.a < aBound := by have h' := hr.1; unfold aBound; omega
  rw [fixedStep_eq]
  simp only [fixedUnpack, pack, stack, high ha, if_neg hn, low ha, low hj, high hj]
  have hu : job r.a r.x r.sign - 1 = r.x + xBound * (r.a + aBound*r.sign) := by unfold job; omega
  rw [hu, low hr.2, high hr.2, low hA, high hA]

theorem expanded_value {small : ℕ → ℕ} (fs : Facts small) {r : Request} (rs : List Request)
    (hr : r.Valid) (hn : r.a ≠ 0) :
    value (rightReq r :: leftReq r :: rs) = value (r::rs) := by
  have hlen := hr.1
  have hidx : r.a-1+1 = r.a := by omega
  have hnxt := fs.next_ok (r.a-1) (by omega)
  rw [hidx] at hnxt
  have hp := phi_step hnxt r.x
  have hcast : (phi r.x (cutoff (r.a-1)) : ZMod modulus) =
      (phi r.x (cutoff r.a) : ZMod modulus) + (phi (r.x / cutoff r.a) (cutoff (r.a-1)) : ZMod modulus) := by
    rw [hp, Nat.cast_add]
  cases hb : r.negative <;> simp [value, rightReq, leftReq, signed, hb, hcast] <;> ring

theorem fixed_preserves {small : ℕ → ℕ} (fs : Facts small) {target : ZMod modulus} {word : ℕ}
    (h : Represents target word) : Represents target (fixedStep small word) := by
  obtain ⟨acc, rs, ha, hall, rfl, hv⟩ := h
  cases rs with
  | nil =>
    have he : fixedStep small (pack acc []) = pack acc [] := by
      simp [fixedStep_eq, fixedUnpack, pack, stack, Nat.div_eq_of_lt ha]
    exact he.symm ▸ ⟨acc, [], ha, hall, rfl, hv⟩
  | cons r rs =>
    have hr := hall r List.mem_cons_self
    have hs : ∀ j ∈ rs, j.Valid := fun j hj => hall j (List.mem_cons_of_mem _ hj)
    rw [fixed_cons small ha r rs hr]
    cases he : fixedTerminal small r.a r.x with
    | some v =>
      simpa only [fixedTransition, he] using
        (discharge hs (fixedTerminal_spec fs hr.1 hr.2 he).symm hv)
    | none =>
      have hn : r.a ≠ 0 := by intro h0; simp [fixedTerminal, terminal, h0] at he
      cases ht : fixedTerminal small (r.a-1) (r.x/cutoff r.a) with
      | none =>
        simpa only [fixedTransition, he, ht] using (expand fs ha hr hn hs hv)
      | some u =>
        have hinner : (acc : ZMod modulus) + value (rightReq r :: leftReq r :: rs) = target := by
          rw [expanded_value fs rs hr hn]
          exact hv
        have hleft : ∀ k ∈ leftReq r :: rs, k.Valid := by
          intro k hk
          rcases List.mem_cons.mp hk with rfl | hk
          · exact left_valid hr
          · exact hs k hk
        have hh : fixedTerminal small (rightReq r).a (rightReq r).x = some u := ht
        have hterm := fixedTerminal_spec fs (right_valid hr).1 (right_valid hr).2 hh
        have hd := discharge hleft hterm.symm hinner
        rw [flipped_sign] at hd
        rcases r with ⟨ra, rx, rb⟩
        cases rb <;> simpa [fixedTransition, he, ht, stack, leftReq, Request.sign] using hd

theorem fixed_run_preserves {small : ℕ → ℕ} (fs : Facts small) {target : ZMod modulus} {w : ℕ}
    (hw : Represents target w) (n : ℕ) : Represents target (fixedRun small n w) := by
  induction n with
  | zero => exact hw
  | succ n ih => exact fixed_preserves fs ih

theorem fixed_accepted {small : ℕ → ℕ} (fs : Facts small) {a x steps result : ℕ}
    (ha : a < 1868) (hx : x < xBound) (hr : result < modulus)
    (h : fixedRun small steps (initial a x) = result) : phi x (cutoff a) = result := by
  let r : Request := ⟨a, x, false⟩
  have hstart : Represents (phi x (cutoff a) : ZMod modulus) (initial a x) := by
    refine ⟨0, [r], positive_modulus, ?_, ?_, ?_⟩
    · intro j hj
      have he : j = r := by simpa using hj
      simpa [he, r, Request.Valid] using And.intro ha hx
    · simp [r, initial, pack, stack, Request.sign]
    · simp [r, value, signed]
  have hend := fixed_run_preserves fs hstart steps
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
