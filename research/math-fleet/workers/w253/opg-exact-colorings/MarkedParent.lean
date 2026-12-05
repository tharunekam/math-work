import FinitePalettes
import Mathlib.Tactic.Tauto

namespace OMA.EricksonBoundary

def ParentConstraint (c m : Nat) : Prop :=
  let possible := fun (q : Bool) (n k i u : Nat) =>
    if q then u = (if i = 0 then 0 else 1) else
      u ≤ i ∧ u ≤ k ∧ i + k ≤ n + u
  ∀ (a b r s : Nat) (qa qb : Bool), 0 < a → 0 < b → r ≤ a → s ≤ b →
    c = a*b+(r+s)+1 → (qa = true → r = 1) → (qb = true → s = 1) →
    ∃ i ≤ a, ∃ j ≤ b, ∃ u v : Nat, possible qa a r i u ∧
      possible qb b s j v ∧ i*j+(u+v)+1=m

private theorem marked_side_bounds (q : Bool) (n r i u : Nat)
    (hu : if q then u = (if i=0 then 0 else 1)
      else u ≤ i ∧ u ≤ r ∧ i+r ≤ n+u) :
    sideLo q n r i ≤ u ∧ u ≤ sideHi q r i := by
  cases q <;> simp [sideLo, sideHi] at hu ⊢ <;> omega

theorem marked_parent_impossible (w : MarkedCase) (hw : markedEntry w = true) :
    ¬ ParentConstraint w.c w.m := by
  intro h
  unfold markedEntry at hw
  simp only [Bool.and_eq_true] at hw
  have raw : decide (0 < w.a ∧ 0 < w.b ∧ w.r ≤ w.a ∧ w.s ≤ w.b ∧
      w.c = w.a*w.b+(w.r+w.s)+1) = true := by tauto
  obtain ⟨ha, hb, hr, hs, hc⟩ := of_decide_eq_true raw
  have flagA : (!w.qa || decide (w.r = 1)) = true := by tauto
  have flagB : (!w.qb || decide (w.s = 1)) = true := by tauto
  have hqa : w.qa = true → w.r = 1 := by
    intro e
    simpa [e] using flagA
  have hqb : w.qb = true → w.s = 1 := by
    intro e
    simpa [e] using flagB
  have rows : (List.range (w.a+1)).all (fun i =>
      (List.range (w.b+1)).all fun j =>
        let lo := i*j + sideLo w.qa w.a w.r i + sideLo w.qb w.b w.s j + 1
        let hi := i*j + sideHi w.qa w.r i + sideHi w.qb w.s j + 1
        decide (w.m < lo ∨ hi < w.m)) = true := by tauto
  obtain ⟨i, hi, j, hj, u, v, hu, hv, eq⟩ :=
    h w.a w.b w.r w.s w.qa w.qb ha hb hr hs hc hqa hqb
  have imem : i ∈ List.range (w.a+1) := List.mem_range.mpr (by omega)
  have jmem : j ∈ List.range (w.b+1) := List.mem_range.mpr (by omega)
  have row := List.all_eq_true.mp rows i imem
  have outside := of_decide_eq_true (List.all_eq_true.mp row j jmem)
  have bu := marked_side_bounds w.qa w.a w.r i u hu
  have bv := marked_side_bounds w.qb w.b w.s j v hv
  dsimp at outside
  omega

end OMA.EricksonBoundary
