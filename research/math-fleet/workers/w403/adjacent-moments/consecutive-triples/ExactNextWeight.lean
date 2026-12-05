import DyadicDecoder

namespace AdjacentMoments

theorem unique_pow_odd (j e a b : Nat)
    (h : 2^j*(2*a+1)=2^e*(2*b+1)) : j=e := by
  induction j generalizing e with
  | zero =>
    cases e with
    | zero => rfl
    | succ e =>
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at h
      have he : 2^e*2*(2*b+1)=2*(2^e*(2*b+1)) := by grind
      omega
  | succ j ih =>
    cases e with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at h
      have he : 2^j*2*(2*a+1)=2*(2^j*(2*a+1)) := by grind
      omega
    | succ e =>
      rw [Nat.pow_succ, Nat.pow_succ] at h
      have hj : 2^j*2*(2*a+1)=2*(2^j*(2*a+1)) := by grind
      have he : 2^e*2*(2*b+1)=2*(2^e*(2*b+1)) := by grind
      exact congrArg Nat.succ (ih e (by omega))

theorem first_extension {q k y} (h : Extends q k y) (hne : y≠q 1) :
    ∃ j t, k≤j ∧ y=q 1+2^j*(q 2+2*t) ∧ Extends (insertWeight q j) (j+1) y := by
  induction h with
  | done => exact False.elim (hne rfl)
  | skip _ ih =>
    obtain ⟨j,t,hj,hy,hn⟩ := ih hne
    exact ⟨j,t,by omega,hy,hn⟩
  | @take q k y hn =>
    obtain ⟨t,ht⟩ := extension_residue hn
    refine ⟨k,t,Nat.le_refl _,?_,hn⟩
    rw [Nat.pow_succ,insertWeight] at ht
    grind

theorem exact_next_weight {q k y e a b} (h : Extends q k y)
    (hr : y=q 1+2^e*(2*a+1)) (hq : q 2=2*b+1) :
    Extends (insertWeight q e) (e+1) y := by
  have hp : 0<2^e := Nat.pow_pos (by decide)
  have hn : 0<2^e*(2*a+1) := Nat.mul_pos hp (by omega)
  obtain ⟨j,t,_,hy,hnext⟩ := first_extension h (by omega)
  have he : 2^j*(2*(b+t)+1)=2^e*(2*a+1) := by
    rw [hq] at hy
    rw [show 2*(b+t)+1=2*b+1+2*t by omega]
    omega
  have hj := unique_pow_odd j e (b+t) a he
  exact hj ▸ hnext

#print axioms exact_next_weight
end AdjacentMoments
