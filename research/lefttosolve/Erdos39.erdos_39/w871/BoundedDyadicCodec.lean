module
prelude
public import SignedDyadicTags
public import Init.Data.Nat.Lemmas
public import Init.ByCases
public import Init.RCases
public import Init.Omega
public import Init.Data.Int.Pow

public section

namespace Erdos39.BoundedDyadicCodec

open SignedDyadicTags

/-- A common offset makes the alternating tags nonnegative through scale J. -/
@[expose] def shift (J : Nat) : Nat := if J % 2 = 0 then J-1 else J

@[expose] def base (J : Nat) : Nat := 4*J-1

@[expose] def digit (J j : Nat) : Nat :=
  if j % 2 = 0 then shift J + j else shift J - j

private theorem digit_cast {J j : Nat} (h : j ≤ J) :
    (digit J j : Int) = (shift J : Int) + tag j := by
  by_cases hJ : J % 2 = 0 <;> by_cases hj : j % 2 = 0 <;>
    simp only [digit, shift, tag, hJ, hj, if_true, if_false] <;> omega

private theorem digit_bound {J j : Nat} (h : j ≤ J) (hJ : 0 < J) :
    digit J j ≤ 2*J-1 := by
  by_cases h₀ : J % 2 = 0 <;> by_cases hj : j % 2 = 0 <;>
    simp only [digit, shift, h₀, hj, if_true, if_false] <;> omega

@[expose] def encode (J x : Nat) : Nat := base J*x + digit J x.log2

private theorem high_digit {C x y a b : Nat} (ha : a < C) (hb : b < C)
    (he : C*x+a = C*y+b) : x = y := by
  by_cases h : x < y
  · have hh := Nat.mul_le_mul_left C (show x+1 ≤ y by omega)
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega
  · by_cases hk : y < x
    · have hh := Nat.mul_le_mul_left C (show y+1 ≤ x by omega)
      rw [Nat.mul_add, Nat.mul_one] at hh
      omega
    · omega

private theorem sum_parts {J a b u v : Nat} (hJ : 0 < J)
    (ha : a.log2 ≤ J) (hb : b.log2 ≤ J) (hu : u.log2 ≤ J) (hv : v.log2 ≤ J)
    (he : encode J a + encode J b = encode J u + encode J v) :
    a+b=u+v ∧ tag a.log2 + tag b.log2 = tag u.log2 + tag v.log2 := by
  have da := digit_bound ha hJ
  have db := digit_bound hb hJ
  have du := digit_bound hu hJ
  have dv := digit_bound hv hJ
  have h₁ : digit J a.log2 + digit J b.log2 < base J := by unfold base; omega
  have h₂ : digit J u.log2 + digit J v.log2 < base J := by unfold base; omega
  have hp : base J * (a+b) + (digit J a.log2 + digit J b.log2) =
      base J * (u+v) + (digit J u.log2 + digit J v.log2) := by
    unfold encode at he
    rw [Nat.mul_add,Nat.mul_add]
    omega
  have h := high_digit h₁ h₂ hp
  rw [h] at hp
  have hlow := Nat.add_left_cancel hp
  have hz := congrArg (fun t : Nat => (t : Int)) hlow
  change (digit J a.log2 : Int) + (digit J b.log2 : Int) =
    (digit J u.log2 : Int) + (digit J v.log2 : Int) at hz
  rw [digit_cast ha, digit_cast hb, digit_cast hu, digit_cast hv] at hz
  exact ⟨h,by omega⟩

private theorem ordered_sum_bounds {a b : Nat} (ha : 0 < a)
    (horder : b.log2 ≤ a.log2) :
    2^a.log2 ≤ a+b ∧ a+b < 2^(a.log2+2) := by
  have h₁ := Nat.log2_self_le (show a ≠ 0 by omega)
  have h₂ := Nat.lt_log2_self (n:=a)
  have h₃ := Nat.lt_log2_self (n:=b)
  have hpow := Nat.pow_le_pow_of_le (a:=2) (by decide)
    (show b.log2 + 1 ≤ a.log2 + 1 by omega)
  have hh : (2:Nat)^(a.log2+2) = 2^(a.log2+1)*2 := Nat.pow_succ ..
  omega

private theorem recover_ordered {a b u v : Nat} (ha : 0 < a) (hu : 0 < u)
    (hab : b.log2 ≤ a.log2) (huv : v.log2 ≤ u.log2) (hs : a+b=u+v)
    (ht : tag a.log2 + tag b.log2 = tag u.log2 + tag v.log2) :
    a.log2 = u.log2 ∧ b.log2 = v.log2 := by
  obtain ⟨h₁,h₂⟩ := ordered_sum_bounds ha hab
  obtain ⟨h₃,h₄⟩ := ordered_sum_bounds hu huv
  have nr : a.log2 ≤ u.log2+1 := by
    by_cases h : u.log2+2 ≤ a.log2
    · have hp := Nat.pow_le_pow_of_le (a:=2) (by decide) h
      omega
    · omega
  have ns : u.log2 ≤ a.log2+1 := by
    by_cases h : a.log2+2 ≤ u.log2
    · have hp := Nat.pow_le_pow_of_le (a:=2) (by decide) h
      omega
    · omega
  exact SignedDyadicTags.recover hab huv nr ns ht

/-- One finite decoder recovers both the ordinary sum and the unordered dyadic
labels of all positive inputs through a prescribed finite horizon. -/
theorem decode {J a b u v : Nat} (hJ : 0 < J)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (hA : a.log2 ≤ J) (hB : b.log2 ≤ J) (hU : u.log2 ≤ J) (hV : v.log2 ≤ J)
    (he : encode J a + encode J b = encode J u + encode J v) :
    a+b=u+v ∧ ((a.log2=u.log2 ∧ b.log2=v.log2) ∨ (a.log2=v.log2 ∧ b.log2=u.log2)) := by
  obtain ⟨hs,ht⟩ := sum_parts hJ hA hB hU hV he
  refine ⟨hs,?_⟩
  rcases Nat.le_total b.log2 a.log2 with h|h <;> rcases Nat.le_total v.log2 u.log2 with k|k
  · exact Or.inl (recover_ordered ha hu h k hs ht)
  · exact Or.inr (recover_ordered ha hv h k (by omega) (by omega))
  · obtain ⟨h₁,h₂⟩ := recover_ordered hb hu h k (by omega) (by omega)
    exact Or.inr ⟨h₂,h₁⟩
  · obtain ⟨h₁,h₂⟩ := recover_ordered hb hv h k (by omega) (by omega)
    exact Or.inl ⟨h₂,h₁⟩

theorem scale122 : base 122 = 487 ∧ shift 122 = 121 := by decide

end Erdos39.BoundedDyadicCodec
