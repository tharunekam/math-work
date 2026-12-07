module
prelude
public import Init.Data.Nat.Lemmas
public import Init.ByCases
public import Init.Omega
public import Init.Grind

@[expose] public section
namespace Erdos41.DyadicGapWindow

def Nondecreasing (f : Nat → Nat) : Prop := ∀ {i j}, i ≤ j → f i ≤ f j

def UnboundedPrice (f : Nat → Nat) : Prop := ∀ C, ∃ n, 0 < n ∧ C*n^3 < f n

private theorem cube_scale (u : Nat) : (u*2)^3 = 8*u^3 := by
  simp only [Nat.mul_pow]
  omega

private theorem one_le_cube (k : Nat) : 1 ≤ (2^k)^3 := by
  exact Nat.zero_lt_of_lt (Nat.pow_pos (Nat.pow_pos (by decide)))

theorem cap_of_steps {f : Nat → Nat} (mono : Nondecreasing f) (C : Nat)
    (step : ∀ k, f (2^(k+1)) ≤ f (2^k) + C*(2^k)^3) :
    ∀ n, 0 < n → f n ≤ (8*(f 1+C))*n^3 := by
  have dyadic : ∀ k, f (2^k) ≤ (f 1+C)*(2^k)^3 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := Nat.le_trans (step k) (Nat.add_le_add_right ih _)
      have h' : (f 1+C)*(2^k)^3 + C*(2^k)^3 ≤
          ((f 1+C)*8)*(2^k)^3 := by
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      exact (show (f 1+C)*((2^k*2)^3) = ((f 1+C)*8)*(2^k)^3 by
        rw [cube_scale, Nat.mul_assoc]).symm ▸ Nat.le_trans h h'
  intro n hn
  have low := Nat.log2_self_le (Nat.ne_of_gt hn)
  have top := mono (Nat.le_of_lt (Nat.lt_log2_self (n:=n)))
  have h := Nat.le_trans top (dyadic (n.log2+1))
  rw [Nat.pow_succ 2 n.log2,cube_scale] at h
  apply Nat.le_trans h
  rw [← Nat.mul_assoc, Nat.mul_comm (f 1+C) 8]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 3)

theorem late_gap {f : Nat → Nat} (mono : Nondecreasing f) (unb : UnboundedPrice f)
    (C J : Nat) : ∃ k, J ≤ k ∧ f (2^k) + C*(2^k)^3 < f (2^(k+1)) := by
  apply Classical.byContradiction
  intro h
  have step : ∀ k, f (2^(k+1)) ≤ f (2^k) + (C+f (2^J))*(2^k)^3 := by
    intro k
    rcases Decidable.em (J ≤ k) with hk | hk
    · have hs : f (2^(k+1)) ≤ f (2^k) + C*(2^k)^3 := by
        exact Nat.le_of_not_gt (fun bad => h ⟨k,hk,bad⟩)
      exact Nat.le_trans hs (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (by omega)) _)
    · have le : 2^(k+1) ≤ 2^J := Nat.pow_le_pow_right (by decide) (by omega)
      have base := mono le
      have prod := Nat.mul_le_mul_left (C+f (2^J)) (one_le_cube k)
      simp only [Nat.mul_one] at prod
      omega
  obtain ⟨n,hn,high⟩ := unb (8*(f 1+(C+f (2^J))))
  exact (Nat.not_lt_of_ge (cap_of_steps mono _ step n hn)) high

theorem separated_rectangle {f : Nat → Nat} (mono : Nondecreasing f) (unb : UnboundedPrice f)
    (d C J : Nat) : ∃ k, J+d ≤ k ∧
      ∀ i j, i ≤ 2^k → 2^(k+1) ≤ j → f i+C*(2^(k+d))^3 < f j := by
  obtain ⟨k,hk,big⟩ := late_gap mono unb (C*(2^d)^3) (J+d)
  refine ⟨k,hk,?_⟩
  intro i j hi hj
  have h₂ := mono hi
  have h₃ := mono hj
  have expand : C*(2^(k+d))^3 = (C*(2^d)^3)*(2^k)^3 := by
    rw [Nat.pow_add,Nat.mul_pow]
    simp only [Nat.mul_assoc,Nat.mul_comm]
  rw [expand]
  omega

#print axioms cap_of_steps
#print axioms late_gap
#print axioms separated_rectangle
end Erdos41.DyadicGapWindow
