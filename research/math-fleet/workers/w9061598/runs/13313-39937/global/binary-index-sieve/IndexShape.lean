import Init.Data.Nat.Dvd
import Init.Data.Nat.Lemmas

namespace Erdos1052.BinaryRepeat

theorem index_shape_of_169 {a m : Nat} (hindex : a = 256*m) (hodd : m % 2 = 1)
    (hdiv : 169 ∣ m) : ∃ k, a = 43264 * (2*k+1) := by
  obtain ⟨b,hb⟩ := hdiv
  have hbOdd : b % 2 = 1 := by
    rw [hb, Nat.mul_mod, show (169 : Nat) % 2 = 1 from rfl, Nat.one_mul, Nat.mod_mod] at hodd
    exact hodd
  have split := Nat.div_add_mod b 2
  rw [hbOdd] at split
  refine ⟨b/2,?_⟩
  calc a = 256 * (169 * b) := hindex.trans (congrArg (fun j : Nat => 256*j) hb)
       _ = 43264 * b := (Nat.mul_assoc 256 169 b).symm
       _ = _ := congrArg (fun j : Nat => 43264*j) split.symm

end Erdos1052.BinaryRepeat

#print axioms Erdos1052.BinaryRepeat.index_shape_of_169
