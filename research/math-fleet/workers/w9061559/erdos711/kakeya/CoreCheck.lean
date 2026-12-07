prelude
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Dvd
import Init.Omega

namespace Kakeya711

/-- A block of n*k slots contains k consecutive multiples of every 1≤d≤n. -/
theorem blockAP (m n k d : Nat) (hd : 0 < d) (hn : d ≤ n) :
    ∃ a : Nat, ∀ t : Nat, t < k →
      m < a+t*d ∧ a+t*d ≤ m+n*k ∧ d ∣ a+t*d := by
  refine ⟨d*(m/d+1), ?_⟩
  intro t ht
  have decomp := Nat.div_add_mod m d
  have hmod := Nat.mod_lt m hd
  have hlo : m < d*(m/d+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have hprod : (t+1)*d ≤ k*n := Nat.mul_le_mul (Nat.succ_le_of_lt ht) hn
  have halg : d*(m/d+1)+t*d = d*(m/d)+(t+1)*d := by
    simp [Nat.mul_add, Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  refine ⟨Nat.lt_of_lt_of_le hlo (Nat.le_add_right _ _), ?_, ?_⟩
  · rw [halg, Nat.mul_comm n k]
    exact Nat.add_le_add (by omega) hprod
  · exact ⟨m/d+1+t, by rw [Nat.mul_add d (m/d+1) t, Nat.mul_comm t d]⟩

end Kakeya711

#print axioms Kakeya711.blockAP

namespace Kakeya711

/-- In an H-slot window, every hit with first relative representative u is
one of the first k terms as soon as H≤kd. This is the endpoint step in the
CRT compression argument; y is the zero-based position in the window. -/
theorem termOfHit {y d H k u : Nat} (hd : 0<d) (hy : y<H)
    (width : H≤k*d) (phase : y%d=u) :
    ∃ t : Nat, t<k ∧ y=u+t*d := by
  refine ⟨y/d, (Nat.div_lt_iff_lt_mul hd).mpr (Nat.lt_of_lt_of_le hy width), ?_⟩
  have ident := Nat.mod_add_div y d
  rw [phase, Nat.mul_comm d (y/d)] at ident
  exact ident.symm

theorem residueOfHit {y d H k u q : Nat} (A : Nat → Prop)
    (hd : 0<d) (hy : y<H) (width : H≤k*d) (phase : y%d=u)
    (ap : ∀ t : Nat, t<k → A ((u+t*d)%q)) : A (y%q) := by
  obtain ⟨t, htk, eq⟩ := termOfHit hd hy width phase
  rw [eq]
  exact ap t htk

end Kakeya711

#print axioms Kakeya711.termOfHit
#print axioms Kakeya711.residueOfHit
