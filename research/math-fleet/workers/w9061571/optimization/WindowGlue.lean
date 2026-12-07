prelude
import Init.Data.Nat.Bitwise.Lemmas
import Init.TacticsExtra
import Init.Omega
def clippedShift (b off width shift : Nat) : Nat :=
  if off + width ≤ shift then 0
  else (if shift ≤ off then b >>> (off - shift) else b <<< (shift - off)) &&&
    (2 ^ width - 1)

theorem clippedShift_sound {b off width shift n : Nat}
    (h : (clippedShift b off width shift).testBit n = true) :
    shift ≤ off + n ∧ b.testBit (off + n - shift) = true := by
  by_cases ho : off + width ≤ shift
  · simp [clippedShift, ho] at h
  · simp only [clippedShift, if_neg ho, Nat.testBit_and, Bool.and_eq_true] at h
    have hh := h.1
    by_cases hs : shift ≤ off
    · rw [if_pos hs, Nat.testBit_shiftRight] at hh
      have he : off - shift + n = off + n - shift := by omega
      rw [he] at hh
      exact ⟨by omega, hh⟩
    · rw [if_neg hs, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hh
      have he : n - (shift - off) = off + n - shift := by omega
      rw [he] at hh
      exact ⟨by omega, hh.2⟩

def pairFold (f : Nat → Nat) (k : Nat) : Nat × Nat :=
  Nat.rec (0, 0) (fun m v => (v.1 ||| f m, v.2 ||| (v.1 &&& f m))) k

theorem pairFold_succ (f : Nat → Nat) (k : Nat) :
    pairFold f (k + 1) =
    ((pairFold f k).1 ||| f k, (pairFold f k).2 ||| ((pairFold f k).1 &&& f k)) := rfl

theorem pairFold_sound (f : Nat → Nat) (k : Nat) :
    (∀ n, (pairFold f k).1.testBit n = true →
      ∃ i, i < k ∧ (f i).testBit n = true) ∧
    (∀ n, (pairFold f k).2.testBit n = true →
      ∃ i j, i ≠ j ∧ (f i).testBit n = true ∧ (f j).testBit n = true) := by
  induction k with
  | zero =>
    have h0 : pairFold f 0 = (0, 0) := rfl
    simp [h0]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · intro n h
      simp only [pairFold_succ, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨i, hi, hb⟩ := ih1 n h
        exact ⟨i, by omega, hb⟩
      · exact ⟨k, by omega, h⟩
    · intro n h
      simp only [pairFold_succ, Nat.testBit_or, Nat.testBit_and,
        Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨h1, h2⟩
      · exact ih2 n h
      · obtain ⟨i, hi, hb⟩ := ih1 n h1
        exact ⟨i, k, by omega, hb, h2⟩

theorem projected_mask {mask off width n : Nat}
    (h : mask.testBit (off + n) = true) (hn : n < width) :
    ((mask >>> off) &&& (2 ^ width - 1)).testBit n = true := by
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, h]
  simp [hn]


def Representation (phi : Nat → Nat) (n z : Nat) : Prop :=
  0 < z ∧ ∃ x y, 0 < y ∧ x^4+phi (y^2)+z*(z+1)/2=n
section
variable (phi : Nat → Nat) (B : Nat)
variable (basis : ∀ k, B.testBit k = true → ∃ x y, 0 < y ∧ x^4+phi (y^2)=k)
include basis
theorem test_window_rep (off width m k : Nat)
    (h : (clippedShift B off width ((m+1)*(m+2)/2)).testBit k = true) :
    Representation phi (off+k) (m+1) := by
  obtain ⟨hle, hb⟩ := clippedShift_sound h
  obtain ⟨x,y,hy,hxy⟩ := basis _ hb
  refine ⟨by omega,x,y,hy,?_⟩
  rw [show m+1+1=m+2 by omega]
  omega

noncomputable def windowMask (i mask : Nat) : Nat :=
  (mask >>> (i*65536)) &&& (2^65536-1)
noncomputable def windowState (i : Nat) : Nat × Nat :=
  pairFold (fun m => clippedShift B (i*65536) 65536 ((m+1)*(m+2)/2)) 1413

theorem test_window_inv (i : Nat) :
    (∀ k, (windowState B i).1.testBit k = true →
      ∃ z, Representation phi (i*65536+k) z) ∧
    (∀ k, (windowState B i).2.testBit k = true →
      ∃ z₁ z₂, z₁ ≠ z₂ ∧ Representation phi (i*65536+k) z₁ ∧ Representation phi (i*65536+k) z₂) := by
  obtain ⟨h1,h2⟩ := pairFold_sound
    (fun m => clippedShift B (i*65536) 65536 ((m+1)*(m+2)/2)) 1413
  constructor
  · intro k h
    obtain ⟨m,_,hm⟩ := h1 k h
    exact ⟨m+1,test_window_rep phi B basis _ _ _ _ hm⟩
  · intro k h
    obtain ⟨a,b,hab,ha,hb⟩ := h2 k h
    exact ⟨a+1,b+1,by omega,test_window_rep phi B basis _ _ _ _ ha,test_window_rep phi B basis _ _ _ _ hb⟩

end
example (n : Nat) (hn : n ≤ 1000000) :
    n / 65536 < 16 ∧ n % 65536 < 65536 ∧
    n = (n / 65536) * 65536 + n % 65536 := by omega
#print axioms test_window_rep
#print axioms test_window_inv
