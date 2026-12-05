import TerminalDigits

namespace A087597.W125.InputRuns
open A087597.W125.TerminalDigits

private def residue (x : Nat) := (x*((x+1)%200)%200)/2
private def forbidden (u : Nat) : Prop :=
  gap (u%10) (u/10%10)%5=2 ∨ gap (u%10) (u/10%10)%5=4
private instance (u : Nat) : Decidable (forbidden u) := by unfold forbidden; infer_instance

private theorem residue_eq (n : Nat) : tri n%100 = residue (n%200) := by
  have h : (n+1)%200=(n%200+1)%200 := by
    rw [Nat.add_mod n 1,Nat.add_mod (n%200) 1,Nat.mod_mod]
  unfold tri residue
  rw [← Nat.mod_mul_right_div_self]
  change n*(n+1)%200/2=_
  rw [Nat.mul_mod,h]

set_option maxRecDepth 10000 in
private theorem local_table : ∀ a : Fin 200, ∃ s : Fin 11,
    forbidden (residue ((a.val+s.val)%200)) := by decide

theorem every_eleven (a : Nat) : ∃ s : Fin 11,
    ∀ j, difference (tri (a+s.val)) ≠ tri j := by
  let z : Fin 200 := ⟨a%200,Nat.mod_lt _ (by decide)⟩
  obtain ⟨s,hs⟩ := local_table z
  refine ⟨s, ?_⟩
  intro j
  have hmod : (a+s.val)%200=(a%200+s.val)%200 := by
    rw [Nat.add_mod a s.val,Nat.add_mod (a%200) s.val,Nat.mod_mod]
  change forbidden (residue ((a%200+s.val)%200)) at hs
  rw [← hmod, ← residue_eq] at hs
  let n := a+s.val
  change forbidden (tri n%100) at hs
  have edge : forbidden (tri n) := by
    unfold forbidden at *
    have h1 : tri n%100%10=tri n%10 := by omega
    have h2 : tri n%100/10%10=tri n/10%10 := by omega
    rw [h1,h2] at hs
    exact hs
  apply bad_last_edge _ j _ edge
  by_cases hn : 4≤n
  · have hh : 20 ≤ n*(n+1) := Nat.mul_le_mul hn (Nat.succ_le_succ hn)
    change 10≤n*(n+1)/2
    change 20/2 ≤ n*(n+1)/2
    exact Nat.div_le_div_right hh
  · exfalso
    have hn' : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
    rcases hn' with e|e|e|e <;> rw [e] at edge <;> revert edge <;> decide

#print axioms A087597.W125.InputRuns.every_eleven
end A087597.W125.InputRuns
