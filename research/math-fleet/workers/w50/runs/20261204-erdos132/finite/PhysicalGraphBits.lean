import PhysicalMinorCertificate

namespace Erdos132.PhysicalGraphBits
open Erdos132.PhysicalMinorCertificate

/-- Encode one entire adjacency row, with the bit for vertex zero least significant. -/
def pack : Nat → (Nat→Bool) → Nat
  | 0,_ => 0
  | n+1,f => (if f n then 2^n else 0)+pack n f

theorem pack_lt (n : Nat) (f : Nat→Bool) : pack n f<2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases hf : f n <;> simp [pack,hf,Nat.pow_succ] <;> omega

theorem pack_bit {n i : Nat} (f : Nat→Bool) (hi : i<n) :
    (pack n f).testBit i=f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i=n
    · subst i
      have empty := Nat.testBit_lt_two_pow (pack_lt n f)
      cases hf : f n <;> simp [pack,hf,Nat.testBit_two_pow_add_eq,empty]
    · have small : i<n := by omega
      cases hf : f n <;> simp [pack,hf,Nat.testBit_two_pow_add_gt small,ih small]

@[simp] theorem extend_size (g : Graph) (k : Nat) : (extend g k).size=g.size+1 := by
  simp [extend,indices]

theorem old_row {g : Graph} (k i : Nat) (hi : i<g.size) :
    (extend g k)[i]! = g[i]!+(if k.testBit i then 2^g.size else 0) := by
  have a : i<(extend g k).size := by rw [extend_size]; omega
  rw [getElem!_pos _ _ a]
  unfold extend
  rw [Array.getElem_push_lt (by simpa [indices] using hi)]
  simp [indices]

theorem last_row (g : Graph) (k : Nat) : (extend g k)[g.size]! = k := by
  have a : g.size<(extend g k).size := by rw [extend_size]; omega
  rw [getElem!_pos _ _ a]
  simp [extend,indices,Array.getElem_push]

theorem old_old {g : Graph} {i j : Nat} (k : Nat) (hi : i<g.size) (hj : j<g.size) :
    adjacent (extend g k) i j=adjacent g i j := by
  unfold adjacent
  rw [old_row _ _ hi]
  cases h : k.testBit i with
  | false => simp
  | true =>
    simp only [if_true]
    rw [Nat.add_comm,Nat.testBit_two_pow_add_gt hj]

theorem old_new {g : Graph} {i : Nat} (k : Nat) (hi : i<g.size)
    (hr : g[i]!<2^g.size) : adjacent (extend g k) i g.size=k.testBit i := by
  unfold adjacent
  rw [old_row _ _ hi]
  have b := Nat.testBit_lt_two_pow hr
  cases h : k.testBit i with
  | false => simp [b]
  | true =>
    simp only [if_true]
    rw [Nat.add_comm,Nat.testBit_two_pow_add_eq,b]
    rfl

theorem new_old (g : Graph) (k j : Nat) : adjacent (extend g k) g.size j=k.testBit j := by
  simp only [adjacent,last_row]

end Erdos132.PhysicalGraphBits
#print axioms Erdos132.PhysicalGraphBits.pack_lt
#print axioms Erdos132.PhysicalGraphBits.pack_bit
#print axioms Erdos132.PhysicalGraphBits.old_old
#print axioms Erdos132.PhysicalGraphBits.old_new
#print axioms Erdos132.PhysicalGraphBits.new_old
