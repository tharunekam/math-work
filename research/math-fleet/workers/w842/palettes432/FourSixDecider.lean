import FourSixTail

namespace EricksonFamily.FourSix

def test (n k : Nat) : Bool :=
  let r := triangle n-k
  let a := (3*r)%8
  let b := (r-3*a)/8
  decide (k≤triangle n ∧ 3*a+8*b=r ∧ 4*a+6*b≤n)

/-- In a 3a+8b representation, replacing eight four-blocks by three
six-blocks removes fourteen vertices. This gives the least-cost representative. -/
theorem test_iff {n k : Nat} : test n k = true ↔ Layout n k := by
  let r := triangle n-k
  let a := (3*r)%8
  let b := (r-3*a)/8
  change decide (k≤triangle n ∧ 3*a+8*b=r ∧ 4*a+6*b≤n) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨le,eq,room⟩
    exact ⟨a,b,room,by dsimp [r] at eq; omega⟩
  · rintro ⟨u,v,room,eq⟩
    have hr : r=3*u+8*v := by dsimp [r]; omega
    have ha : a=u%8 := by dsimp [a]; omega
    have hb : b=3*(u/8)+v := by dsimp [b]; omega
    exact ⟨by omega,by omega,by omega⟩

theorem small_order {n k : Nat} (low : k<3404) (h : Layout n k) : n<86 := by
  obtain ⟨a,b,cap,eq⟩ := h
  by_cases small : n<86
  · exact small
  · have mul := Nat.mul_le_mul_left n (show 85≤n-1 by omega)
    rw [Nat.mul_comm n 85] at mul
    unfold triangle at eq
    omega

end EricksonFamily.FourSix
