import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace Erdos373.ShortDescending

private theorem exponent_cut {b e c n : Nat} (hb : 0<b) (lo : b^e≤n) (hi : n<b^c) :
    e<c := by
  by_cases h : e<c
  · exact h
  · have h' := Nat.pow_le_pow_right hb (show c≤e by omega)
    omega

private theorem finite_products : ∀ i : Fin 13, ∀ j : Fin 5, ∀ l : Fin 2,
    (2^i.val*6^j.val*120^l.val : Nat) ≠ 600 ∧
    (2^i.val*6^j.val*120^l.val : Nat) ≠ 6480 := by decide +kernel

theorem terminal_pair_product (x y z : Nat) :
    (2^x*6^y*120^z : Nat) ≠ 600 ∧ (2^x*6^y*120^z : Nat) ≠ 6480 := by
  let N := 2^x*6^y*120^z
  change N ≠ 600 ∧ N ≠ 6480
  by_cases cap : N≤6480
  · have posx : 0<(2:Nat)^x := Nat.pow_pos (by decide)
    have posy : 0<(6:Nat)^y := Nat.pow_pos (by decide)
    have posz : 0<(120:Nat)^z := Nat.pow_pos (by decide)
    have lowxy : (2:Nat)^x*6^y≤N := Nat.le_mul_of_pos_right _ posz
    have lx := Nat.le_trans (Nat.le_mul_of_pos_right (2^x) posy) (Nat.le_trans lowxy cap)
    have ly := Nat.le_trans (Nat.le_mul_of_pos_left (6^y) posx) (Nat.le_trans lowxy cap)
    have lz := Nat.le_trans (Nat.le_mul_of_pos_left (120^z) (Nat.mul_pos posx posy)) cap
    have cx : x<13 := exponent_cut (by decide) lx (by decide)
    have cy : y<5 := exponent_cut (by decide) ly (by decide)
    have cz : z<2 := exponent_cut (by decide) lz (by decide)
    exact finite_products ⟨x,cx⟩ ⟨y,cy⟩ ⟨z,cz⟩
  · omega

#print axioms terminal_pair_product

private theorem supported_prime {p x y z : Nat} (hp : p.Prime)
    (hd : p ∣ 2^x * 6^y * 120^z) : p ≤ 5 := by
  have dvd120 : p ∣ 120 := by
    rcases hp.dvd_mul.mp hd with xy | hz
    · rcases hp.dvd_mul.mp xy with hx | hy
      · exact Nat.dvd_trans (hp.dvd_of_dvd_pow hx) (by decide : (2:Nat) ∣ 120)
      · exact Nat.dvd_trans (hp.dvd_of_dvd_pow hy) (by decide : (6:Nat) ∣ 120)
    · exact hp.dvd_of_dvd_pow hz
  change p ∣ 2^3 * 3 * 5 at dvd120
  rcases hp.dvd_mul.mp dvd120 with h6 | h5
  · rcases hp.dvd_mul.mp h6 with h2 | h3
    · exact (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h2)).trans (by decide)
    · exact (Nat.le_of_dvd (by decide) h3).trans (by decide)
  · exact Nat.le_of_dvd (by decide) h5

private theorem descending_prefix {n a k : Nat} (ha : a≤k) :
    n.descFactorial a ∣ n.descFactorial k := by
  rw [←Nat.descFactorial_mul_descFactorial (n:=n) ha]
  exact Nat.dvd_mul_left _ _

/-- The two-neighbor classification suffices even for lengths larger than six. -/
theorem exclude_descending_of_twins
    (htwin : ∀ n : Nat, 16<n →
      (∀ p : Nat, p.Prime → p ∣ n*(n-1) → p≤5) → n=25 ∨ n=81)
    (n k x y z : Nat) (hn : 16<n) (hk : 2≤k) :
    n.descFactorial k ≠ 2^x * 6^y * 120^z := by
  intro eq
  have smooth {p : Nat} (hp : p.Prime) (hd : p ∣ n.descFactorial k) : p≤5 :=
    supported_prime hp (eq ▸ hd)
  have hprefix : n*(n-1) = n.descFactorial 2 := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one]
    exact Nat.mul_comm _ _
  have twin := htwin n hn (fun p hp hd =>
    smooth hp (Nat.dvd_trans (hprefix ▸ hd) (descending_prefix hk)))
  rcases twin with rfl | rfl
  · by_cases two : k=2
    · subst k
      exact (terminal_pair_product x y z).1 eq.symm
    · exact (by decide : ¬ (23:Nat)≤5) (smooth (p:=23) (by decide) (Nat.dvd_trans
        (by decide : (23:Nat) ∣ (25:Nat).descFactorial 3) (descending_prefix (by omega))))
  · by_cases two : k=2
    · subst k
      exact (terminal_pair_product x y z).2 eq.symm
    · exact (by decide : ¬ (79:Nat)≤5) (smooth (p:=79) (by decide) (Nat.dvd_trans
        (by decide : (79:Nat) ∣ (81:Nat).descFactorial 3) (descending_prefix (by omega))))

theorem registered_of_twins
    (htwin : ∀ n : Nat, 16<n →
      (∀ p : Nat, p.Prime → p ∣ n*(n-1) → p≤5) → n=25 ∨ n=81) :
    ∀ n k x y z : Nat, 16<n → 2≤k → k≤6 → n.descFactorial k ≠ 2^x*6^y*120^z :=
  fun n k x y z hn hk _ => exclude_descending_of_twins htwin n k x y z hn hk

#print axioms exclude_descending_of_twins
#print axioms registered_of_twins
end Erdos373.ShortDescending
