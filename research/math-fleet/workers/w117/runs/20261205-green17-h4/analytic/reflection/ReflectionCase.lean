import KernelBridge
import Std.Sat.CNF.Relabel
import Std.Tactic.BVDecide.LRAT.Checker

/-! The original endpoint counterexample formula restricted to reflection about the middle of 278 cells. -/
namespace Green17Bridge.ReflectionCase

def fold (i : Nat) : Nat := if i<278 then min i (277-i) else i

def original : Std.Sat.CNF Nat := ⟨Green17Bridge.counterexampleCNF.clauses⟩
def reflected : Std.Sat.CNF Nat := original.relabel fold
def selected (i : Fin 9) : Std.Sat.CNF Nat := reflected.add [(130+i.val,true)]
def cover : List (Nat × Bool) := ((List.range 17).map (fun t => (fold (130+t),true)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover_row : reflected.clauses[19312]? = some cover := by decide +kernel

private theorem cover_range : cover.all (fun l => decide (l.2=true ∧ 130≤l.1 ∧ l.1≤138)) = true := by decide +kernel

theorem all_of_nine (h : ∀ i : Fin 9, (selected i).Unsat) : reflected.Unsat := by
  intro f
  apply Bool.eq_false_iff.mpr
  intro hf
  have hc := (Array.all_eq_true_iff_forall_mem.mp hf) cover (Array.mem_of_getElem? cover_row)
  obtain ⟨l, lmem, bit⟩ := List.any_eq_true.mp hc
  have hr : l.2=true ∧ 130≤l.1 ∧ l.1≤138 := of_decide_eq_true (List.all_eq_true.mp cover_range l lmem)
  have eq : f l.1=true := (beq_iff_eq.mp bit).trans hr.1
  let i : Fin 9 := ⟨l.1-130,by omega⟩
  have ix : 130+i.val=l.1 := by dsimp [i]; omega
  have holds : (selected i).eval f=true := by
    simp only [selected,Std.Sat.CNF.eval_add,Std.Sat.CNF.Clause.eval_cons,
      Std.Sat.CNF.Clause.eval_nil, Bool.or_false, ix, eq, beq_self_eq_true, Bool.true_and, hf]
  exact Bool.noConfusion ((h i f).symm.trans holds)

private theorem foldedSourceAP (f : Nat → Bool) (m : Nat) (pol : Bool) (a d : Nat)
    (h : ¬ ∀ t : Fin (m + 1), f (a + t.val * d) = !pol) :
    (apClause m pol a d).eval f = true := by
  obtain ⟨t, ht⟩ := Classical.not_forall.mp h
  have hpol : f (a + t.val * d) = pol := by
    cases hp : pol <;> cases hf : f (a + t.val * d) <;> simp_all
  apply List.any_eq_true.mpr
  exact ⟨(a + t.val * d, pol), List.mem_map.mpr ⟨t.val, List.mem_range.mpr t.isLt, rfl⟩,
    by simp only [hpol, beq_self_eq_true]⟩

private theorem foldedSourceFamily (f : Nat → Bool) (m : Nat) (pol : Bool)
    (h : ∀ a d : Nat, 0 < d → a + m * d < 278 →
      ¬ ∀ t : Fin (m + 1), f (a + t.val * d) = !pol)
    {c : CNF.Clause Nat} (hc : c ∈ apClauses m pol) : c.eval f = true := by
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hc
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
  have ha' := List.mem_range.mp ha
  exact foldedSourceAP f m pol a (j + 1) (h a (j + 1) (by omega) (by omega))


theorem original_symmetric_endpoint (hu : reflected.Unsat) (r : Fin 278 → Bool)
    (hred : ∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true)
    (hblue : ∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false)
    (h277 : r (Fin.ofNat 278 277) = false)
    (h276 : r (Fin.ofNat 278 276) = false)
    (hw : ∃ k : ℕ, 261 ≤ k ∧ k ≤ 275 ∧ r (Fin.ofNat 278 k) = true)
    (sym : ∀ i : Nat, i<278 → r (Fin.ofNat 278 (277-i)) = r (Fin.ofNat 278 i)) :
    ∃ d : Fin 140, 0<d.val ∧ ∀ t : Fin 2, r (Fin.ofNat 278 (278-(2-t.val)*d.val))=true := by
  by_contra hn
  let f (i : Nat) := r (Fin.ofNat 278 i)
  have hsat : counterexampleCNF.eval f = true := by
    rw [CNF.eval, counterexampleCNF, List.all_toArray, List.all_eq_true]
    intro c hc
    rcases List.mem_append.mp hc with hr | hc
    · apply foldedSourceFamily f 2 false _ hr
      intro a d hd he
      exact hred ⟨a, by omega⟩ ⟨d, by omega⟩ hd he
    rcases List.mem_append.mp hc with hb | hc
    · apply foldedSourceFamily f 16 true _ hb
      intro a d hd he
      exact hblue ⟨a, by omega⟩ ⟨d, by omega⟩ hd he
    rcases List.mem_append.mp hc with hp | hs
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have hj' := List.mem_range.mp hj
      let d := j + 1
      have hnos : ¬ (f (278 - 2 * d) = true ∧ f (278 - d) = true) := by
        rintro ⟨ha, hb⟩
        apply hn
        refine ⟨⟨d, by dsimp [d]; omega⟩, by dsimp [d]; omega, ?_⟩
        intro t
        fin_cases t
        · simpa [f] using ha
        · simpa [f] using hb
      change (pairClause d).eval f = true
      cases ha : f (278 - 2 * d) <;> cases hb : f (278 - d) <;>
        simp_all [pairClause]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · simp [f]
      exact h277
    · simp [f]
      exact h276
    · obtain ⟨k, hlo, hhi, hk⟩ := hw
      apply List.any_eq_true.mpr
      refine ⟨(k, true), List.mem_map.mpr ⟨k - 261, List.mem_range.mpr (by omega), ?_⟩, ?_⟩
      · exact congrArg (fun x : Nat => (x, true)) (by omega : 261 + (k - 261) = k)
      · simp [f]
        exact hk
  have hcomp : f ∘ fold = f := by
    funext i
    by_cases hi : i<278
    · by_cases lo : i≤277-i
      · simp [Function.comp_apply,fold, hi, Nat.min_eq_left lo]
      · simp only [Function.comp_apply,fold,if_pos hi, Nat.min_eq_right (by omega : 277-i≤i)]
        exact sym i hi
    · simp [Function.comp_apply,fold,hi]
  have hp : reflected.eval f=true := by
    rw [reflected, Std.Sat.CNF.eval_relabel, hcomp]
    exact hsat
  exact Bool.noConfusion ((hu f).symm.trans hp)

#print axioms all_of_nine
#print axioms original_symmetric_endpoint
end Green17Bridge.ReflectionCase
