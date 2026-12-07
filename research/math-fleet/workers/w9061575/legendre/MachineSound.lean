import MachineValue

namespace A257926Finite.Legendre.Machine

def leftReq (r : Request) : Request := ⟨r.a-1, r.x, r.negative⟩
def rightReq (r : Request) : Request := ⟨r.a-1, r.x / cutoff r.a, !r.negative⟩

theorem left_valid {r : Request} (h : r.Valid) : (leftReq r).Valid :=
  ⟨lt_of_le_of_lt (Nat.sub_le _ _) h.1, h.2⟩

theorem right_valid {r : Request} (h : r.Valid) : (rightReq r).Valid :=
  ⟨lt_of_le_of_lt (Nat.sub_le _ _) h.1, lt_of_le_of_lt (Nat.div_le_self _ _) h.2⟩

theorem children_eq (acc : ℕ) (r : Request) (rs : List Request) :
    children acc (stack rs) r.a r.x r.sign (cutoff r.a) =
      pack acc (rightReq r :: leftReq r :: rs) := by
  cases r with
  | mk a x b => cases b <;> rfl

theorem expand {small : ℕ → ℕ} (fs : Facts small) {target : ZMod modulus}
    {acc : ℕ} {r : Request} {rs : List Request} (ha : acc < modulus)
    (hr : r.Valid) (hn : r.a ≠ 0) (hs : ∀ j ∈ rs, j.Valid)
    (h : (acc : ZMod modulus) + value (r::rs) = target) :
    Represents target (children acc (stack rs) r.a r.x r.sign (cutoff r.a)) := by
  have hlen := hr.1
  have hidx : r.a-1+1 = r.a := by omega
  have hnxt := fs.next_ok (r.a-1) (by omega)
  rw [hidx] at hnxt
  have hp := phi_step hnxt r.x
  have hcast : (phi r.x (cutoff (r.a-1)) : ZMod modulus) =
      (phi r.x (cutoff r.a) : ZMod modulus) + (phi (r.x / cutoff r.a) (cutoff (r.a-1)) : ZMod modulus) := by
    rw [hp, Nat.cast_add]
  refine ⟨acc, rightReq r :: leftReq r :: rs, ha, ?_, children_eq _ _ _, ?_⟩
  · intro j hj
    simp only [List.mem_cons] at hj
    rcases hj with rfl | rfl | hj
    · exact right_valid hr
    · exact left_valid hr
    · exact hs j hj
  · rw [← h]
    cases hb : r.negative <;> simp [value, rightReq, leftReq, signed, hb, hcast] <;> ring

theorem step_preserves {small : ℕ → ℕ} (fs : Facts small) {target : ZMod modulus} {word : ℕ}
    (h : Represents target word) : Represents target (step small word) := by
  obtain ⟨acc, rs, ha, hall, rfl, hv⟩ := h
  cases rs with
  | nil =>
    rw [step_empty small ha]
    exact ⟨acc, [], ha, hall, rfl, hv⟩
  | cons r rs =>
    have hr := hall r List.mem_cons_self
    have hs : ∀ j ∈ rs, j.Valid := fun j hj => hall j (List.mem_cons_of_mem _ hj)
    rw [step_cons small ha r rs hr]
    unfold transition
    split
    · rename_i he
      apply discharge hs _ hv
      rw [he]
      exact fs.wheel_ok _
    · rename_i hn
      split
      · rename_i he
        apply discharge hs _ hv
        rw [he, phi_zero]
      · rename_i hx
        dsimp only
        split
        · rename_i he
          exact discharge hs (phi_of_le (by omega) he).symm hv
        · rename_i hpx
          split
          · rename_i he
            exact discharge hs (terminal_count fs r hr (by omega) (by omega) he.1 he.2) hv
          · exact expand fs ha hr hn hs hv

theorem run_preserves {small : ℕ → ℕ} (fs : Facts small) {target : ZMod modulus} {w : ℕ}
    (hw : Represents target w) (n : ℕ) : Represents target (run small n w) := by
  induction n with
  | zero => exact hw
  | succ n ih => exact step_preserves fs ih

theorem phi_le (x d : ℕ) : phi x d ≤ x := by
  classical
  have h := Finset.card_le_card (Finset.filter_subset (Good d) (Finset.Icc 1 x))
  simpa [phi, roughSet] using h

theorem accepted {small : ℕ → ℕ} (fs : Facts small) {a x steps result : ℕ}
    (ha : a < 1868) (hx : x < xBound) (hr : result < modulus)
    (h : run small steps (initial a x) = result) : phi x (cutoff a) = result := by
  let r : Request := ⟨a, x, false⟩
  have hstart : Represents (phi x (cutoff a) : ZMod modulus) (initial a x) := by
    refine ⟨0, [r], positive_modulus, ?_, ?_, ?_⟩
    · intro j hj
      have he : j = r := by simpa using hj
      simpa [he, r, Request.Valid] using And.intro ha hx
    · simp [r, initial, pack, stack, Request.sign]
    · simp [r, value, signed]
  have hend := run_preserves fs hstart steps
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
