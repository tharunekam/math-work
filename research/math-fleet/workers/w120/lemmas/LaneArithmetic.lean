import Init

namespace OMA.A093811Packed

def lanePack (w : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => 2^w * lanePack w n (fun i => f (i+1)) + f 0

theorem lanePack_add (w n : Nat) (f g : Nat → Nat) :
    lanePack w n f + lanePack w n g = lanePack w n (fun i => f i + g i) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [lanePack, ← ih (fun i => f (i+1)) (fun i => g (i+1)), Nat.mul_add]
    omega

theorem lanePack_smul (w n c : Nat) (f : Nat → Nat) :
    c * lanePack w n f = lanePack w n (fun i => c * f i) := by
  induction n generalizing f with
  | zero => simp [lanePack]
  | succ n ih =>
    simp only [lanePack, Nat.mul_add, ← ih (fun i => f (i+1))]
    rw [Nat.mul_left_comm]

theorem lanePack_testBit (w n : Nat) (f : Nat → Nat)
    (hf : ∀ j < n, f j < 2^w) {i k : Nat} (hi : i < n) (hk : k < w) :
    (lanePack w n f).testBit (w*i+k) = (f i).testBit k := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [lanePack, Nat.testBit_two_pow_mul_add _ (hf 0 (by omega))]
    cases i with
    | zero => simp [hk]
    | succ i =>
      rw [Nat.mul_succ]
      have hg : ¬w*i+w+k < w := by omega
      rw [if_neg hg, show w*i+w+k-w = w*i+k by omega]
      exact ih (fun j => f (j+1)) (fun j hj => hf (j+1) (by omega)) (by omega)

theorem allBelow_fromMask (n limit : Nat) (f : Nat → Nat) (hlim : limit ≤ 2^39)
    (hf : ∀ i < n, f i < 2^39)
    (hmask : (lanePack 40 n f + (2^39 - limit) * lanePack 40 n (fun _ => 1)) &&&
      (2^39 * lanePack 40 n (fun _ => 1)) = 0) :
    ∀ i < n, f i < limit := by
  intro i hi
  rw [lanePack_smul, lanePack_smul, lanePack_add] at hmask
  simp only [Nat.mul_one] at hmask
  have hm := congrArg (fun x : Nat => x.testBit (40*i+39)) hmask
  simp only [Nat.testBit_and, Nat.zero_testBit] at hm
  have near : ∀ j < n, f j + (2^39 - limit) < 2^40 := by
    intro j hj
    have := hf j hj
    omega
  rw [lanePack_testBit _ _ _ near hi (by decide),
      lanePack_testBit _ _ _ (fun _ _ => by decide) hi (by decide),
      Nat.testBit_two_pow_self, Bool.and_true] at hm
  apply Nat.lt_of_not_ge
  intro h
  have high : 2^39 ≤ f i + (2^39 - limit) := by omega
  have highBit := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt high (near i hi)
  simp [highBit] at hm

end OMA.A093811Packed
