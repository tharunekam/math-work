import BalancedDirectUnion

/-! Merging two distinct square-shift positions keeps their sum and their order. -/

open scoped Classical

namespace Erdos66Certificates.BaseFour.Balanced

/-- The two digits can be combined into one carrier element, uniquely up to order. -/
structure Mergeable (C S : Set ℕ) : Prop where
  zero_carrier : (0 : ℕ) ∈ C
  zero_absent : (0 : ℕ) ∉ S
  closed : ∀ {a b}, a ∈ S → b ∈ S → a < b → a+b ∈ C
  separate : ∀ {a b}, a ∈ S → b ∈ S → a < b → a+b ∉ S
  unique : ∀ {a b c d}, a ∈ S → b ∈ S → c ∈ S → d ∈ S →
    a < b → c < d → a+b=c+d → a=c ∧ b=d

private theorem two_thin {i j : ℕ} (h : i < j) : Thin (4^i+4^j) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      rw [show (4:ℕ)^0+4^(j+1)=4*4^j+1 by simp [pow_succ, Nat.mul_comm, Nat.add_comm]]
      exact Thin.digit (power_thin j) 1 (by decide)
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [show (4:ℕ)^(i+1)+4^(j+1)=4*(4^i+4^j)+0 by simp only [pow_succ]; ring]
      exact Thin.digit (ih (by omega)) 0 (by decide)

private theorem two_position {i j : ℕ} (h : i ≤ j) :
    (4:ℕ)^j < 4^i+4^j ∧ 4^i+4^j < 4^(j+1) := by
  have hi : 0 < (4:ℕ)^i := by positivity
  have hj : 0 < (4:ℕ)^j := by positivity
  have hij : (4:ℕ)^i ≤ 4^j := Nat.pow_le_pow_right (by decide : 0<4) h
  rw [pow_succ]
  omega

private theorem exponent_lt {i j : ℕ} (h : (4:ℕ)^i < 4^j) : i<j := by
  by_contra! hji
  exact (Nat.not_le_of_lt h) (Nat.pow_le_pow_right (by decide : 0<4) hji)

private theorem in_gap {a j k : ℕ} (h₁ : (4:ℕ)^j < a) (h₂ : a<4^(j+1))
    (h₃ : 4^k < a) (h₄ : a<4^(k+1)) : j=k := by
  have hjk : j < k+1 := exponent_lt (h₁.trans h₄)
  have hkj : k < j+1 := exponent_lt (h₃.trans h₂)
  omega

theorem even_mergeable : Mergeable U evenShifts where
  zero_carrier := Thin.zero
  zero_absent := by
    rintro ⟨i, hi⟩
    change (4:ℕ)^(i^2)=0 at hi
    exact (Nat.ne_of_gt (by positivity)) hi
  closed := by
    rintro a b ⟨i,rfl⟩ ⟨j,rfl⟩ h
    change (4:ℕ)^(i^2) < 4^(j^2) at h
    exact two_thin (exponent_lt h)
  separate := by
    rintro a b ⟨i,rfl⟩ ⟨j,rfl⟩ h ⟨k,hk⟩
    change (4:ℕ)^(i^2) < 4^(j^2) at h
    change (4:ℕ)^(k^2) = 4^(i^2)+4^(j^2) at hk
    obtain ⟨h₁,h₂⟩ := two_position (Nat.le_of_lt (exponent_lt h))
    rw [← hk] at h₁ h₂
    have hk₁ := exponent_lt h₁
    have hk₂ := exponent_lt h₂
    omega
  unique := by
    rintro a b c d ⟨i,rfl⟩ ⟨j,rfl⟩ ⟨k,rfl⟩ ⟨l,rfl⟩ h₁ h₂ hs
    change (4:ℕ)^(i^2) < 4^(j^2) at h₁
    change (4:ℕ)^(k^2) < 4^(l^2) at h₂
    change (4:ℕ)^(i^2)+4^(j^2) = 4^(k^2)+4^(l^2) at hs
    obtain ⟨hj,hj'⟩ := two_position (Nat.le_of_lt (exponent_lt h₁))
    obtain ⟨hl,hl'⟩ := two_position (Nat.le_of_lt (exponent_lt h₂))
    rw [← hs] at hl hl'
    have hjl := in_gap hj hj' hl hl'
    rw [hjl] at hs
    change (4:ℕ)^(i^2) = 4^(k^2) ∧ 4^(j^2) = 4^(l^2)
    exact ⟨Nat.add_right_cancel hs, congrArg (fun s : ℕ => (4:ℕ)^s) hjl⟩

private theorem double_image : oddShifts = (fun x : ℕ => 2*x) '' evenShifts := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨4^(i^2), ⟨i,rfl⟩, rfl⟩
  · rintro ⟨y,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩

theorem odd_mergeable : Mergeable V oddShifts := by
  rw [double_image]
  constructor
  · exact ⟨0,Thin.zero,rfl⟩
  · rintro ⟨a,ha,h⟩
    change 2*a=0 at h
    exact even_mergeable.zero_absent ((by omega : a=0) ▸ ha)
  · rintro a b ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ h
    change 2*i<2*j at h
    exact ⟨i+j, even_mergeable.closed hi hj (by omega), by change 2*(i+j)=2*i+2*j; omega⟩
  · rintro a b ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ h ⟨k,hk,he⟩
    change 2*i<2*j at h
    change 2*k=2*i+2*j at he
    exact even_mergeable.separate hi hj (by omega) ((by omega : k=i+j) ▸ hk)
  · rintro a b c d ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ ⟨k,hk,rfl⟩ ⟨l,hl,rfl⟩ h₁ h₂ he
    change 2*i<2*j at h₁
    change 2*k<2*l at h₂
    change 2*i+2*j=2*k+2*l at he
    obtain ⟨h₃,h₄⟩ := even_mergeable.unique hi hj hk hl (by omega) (by omega) (by omega)
    exact ⟨congrArg (fun x : ℕ => 2*x) h₃, congrArg (fun x : ℕ => 2*x) h₄⟩

/-- Which side receives the two digits records the original ordering. -/
def mergeTwo (a b : ℕ) : ℕ × ℕ := if a<b then (a+b,0) else (0,a+b)

theorem mergeTwo_sum (a b : ℕ) : (mergeTwo a b).1+(mergeTwo a b).2=a+b := by
  by_cases h : a<b <;> simp [mergeTwo,h]

theorem Mergeable.output {C S : Set ℕ} (M : Mergeable C S) {a b : ℕ}
    (ha : a∈S) (hb : b∈S) (hne : a≠b) :
    (mergeTwo a b).1 ∈ C \ S ∧ (mergeTwo a b).2 ∈ C \ S := by
  rcases lt_or_gt_of_ne hne with h | h
  · simp only [mergeTwo, if_pos h]
    exact ⟨⟨M.closed ha hb h, M.separate ha hb h⟩, ⟨M.zero_carrier, M.zero_absent⟩⟩
  · have hs : a+b ∈ C \ S := by
      rw [Nat.add_comm a b]
      exact ⟨M.closed hb ha h, M.separate hb ha h⟩
    simp only [mergeTwo, if_neg (Nat.not_lt_of_ge h.le)]
    exact ⟨⟨M.zero_carrier, M.zero_absent⟩, hs⟩

theorem Mergeable.recover {C S : Set ℕ} (M : Mergeable C S) {a b c d : ℕ}
    (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S)
    (hab : a≠b) (hcd : c≠d) (he : mergeTwo a b = mergeTwo c d) : a=c ∧ b=d := by
  have hf := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  rcases lt_or_gt_of_ne hab with h | h <;> rcases lt_or_gt_of_ne hcd with k | k
  · simp only [mergeTwo, if_pos h, if_pos k] at hf
    exact M.unique ha hb hc hd h k hf
  · simp only [mergeTwo, if_pos h, if_neg (Nat.not_lt_of_ge k.le)] at hf
    omega
  · simp only [mergeTwo, if_neg (Nat.not_lt_of_ge h.le), if_pos k] at hf
    omega
  · simp only [mergeTwo, if_neg (Nat.not_lt_of_ge h.le), if_neg (Nat.not_lt_of_ge k.le)] at hs
    obtain ⟨hb',ha'⟩ := M.unique hb ha hd hc h k (by omega)
    exact ⟨ha',hb'⟩

end Erdos66Certificates.BaseFour.Balanced

#print axioms Erdos66Certificates.BaseFour.Balanced.even_mergeable
#print axioms Erdos66Certificates.BaseFour.Balanced.odd_mergeable
#print axioms Erdos66Certificates.BaseFour.Balanced.Mergeable.recover
