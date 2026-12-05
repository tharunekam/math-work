prelude
import RamifiedFive
import Init.Omega

namespace A154258.RamifiedFive

private theorem index_mod (a i : Nat) :
    (a+6*i)%20 = (a%20+6*(i%10))%20 := by
  have hx : a+6*i = (a%20+6*(i%10)) + 20*(a/20+3*(i/10)) := by
    have h₁ := Nat.mod_add_div a 20
    have h₂ := Nat.mod_add_div i 10
    omega
  rw [hx,Nat.add_mul_mod_self_left]

/-- On each progression with stride six, any direct Fibonacci residue occupies
exactly the two ten-period classes encoded by the table. -/
theorem direct_classes (a i : Nat) (r : Fin 5) :
    (state (a+6*i)).1 = r.val ↔
      i%10 = directCode (a%20) r.val % 10 ∨
      i%10 = (directCode (a%20) r.val / 10) % 10 := by
  rw [state_mod (a+6*i), index_mod]
  exact direct_table ⟨a%20, Nat.mod_lt _ (by decide)⟩ r ⟨i%10, Nat.mod_lt _ (by decide)⟩

/-- After squaring, each fiber is empty or is a union of at most two
five-period classes, uniformly in the progression offset. -/
theorem squared_classes (a i : Nat) (r : Fin 5) :
    ((state (a+6*i)).1)^2 % 5 = r.val ↔
      squareCode (a%20) r.val < 100 ∧
      (i%5 = squareCode (a%20) r.val % 5 ∨
       i%5 = (squareCode (a%20) r.val / 5) % 5) := by
  rw [state_mod (a+6*i), index_mod]
  have h := squared_table ⟨a%20, Nat.mod_lt _ (by decide)⟩ r ⟨i%10, Nat.mod_lt _ (by decide)⟩
  have hi : i%10%5=i%5 := Nat.mod_mod_of_dvd i (by decide : 5 ∣ 10)
  simpa only [hi] using h

#print axioms direct_classes
#print axioms squared_classes

end A154258.RamifiedFive
