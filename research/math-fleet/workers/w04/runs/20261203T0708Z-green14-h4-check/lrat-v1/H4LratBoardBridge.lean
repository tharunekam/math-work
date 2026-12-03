import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/-! Exact red-endpoint transfer for the two blue-midpoint cases.
The extension and terminal arithmetic are adapted from the checked gap-112
endpoint and the repository's canonical PR 118 (Apache-2.0). -/

namespace Green14BlueMidpoint

def MonochromaticAP (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def BoardObstruction (p : Nat) : Prop :=
  ∀ c : Nat → Bool, c p = true → c 217 = true →
    (∀ i : Nat, 108 ≤ i → i < p → c i = false) → MonochromaticAP c

theorem endpoint (at117 : BoardObstruction 117) (at118 : BoardObstruction 118) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro r p lo hi mid picked gap noRed noBlue
  by_contra hcon
  obtain ⟨ext, hext⟩ : ∃ e : Nat → Bool, ∀ i,
      e i = if h : i < 217 then r ⟨i, h⟩ else decide (i = 217) :=
    ⟨_, fun _ => rfl⟩
  have hc : ∀ i, i < 217 → r (Fin.ofNat 217 i) = ext i := by
    intro i h
    have e : (Fin.ofNat 217 i : Fin 217) = ⟨i, h⟩ :=
      Fin.ext (by simp [Nat.mod_eq_of_lt h])
    rw [e, hext]; simp [h]
  have redP : ext p = true := (hc p (by omega)).symm.trans picked
  have e217 : ext 217 = true := by rw [hext]; simp
  have blues : ∀ i : Nat, 108 ≤ i → i < p → ext i = false := by
    intro i loI hiI
    by_cases isMid : i = 108
    · subst i
      rw [hext]; simpa using mid
    · have bound : i < 217 := by omega
      have h := gap ⟨i, bound⟩ (by change 108 < i; omega) hiI
      rw [hext]; simpa [bound] using h
  have forces : MonochromaticAP ext := by
    rcases (show p = 117 ∨ p = 118 by omega) with rfl | rfl
    · exact at117 ext redP e217 blues
    · exact at118 ext redP e217 blues
  obtain ⟨b, a, d, hd, hb, hall⟩ := forces
  cases b
  · -- a blue progression of length fifteen
    simp only [Bool.false_eq_true, if_false] at hb hall
    by_cases hlt : a + 14 * d < 217
    · apply noBlue ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt
      intro t
      have tb : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d (Nat.le_of_lt_succ t.isLt)
      show r (Fin.ofNat 217 (a + t.val * d)) = false
      rw [hc _ (by omega)]
      exact hall t (Nat.le_of_lt_succ t.isLt)
    · have h14 := hall 14 (by decide)
      rw [show a + (14 : Fin 15).val * d = 217 by change a + 14 * d = 217; omega, e217] at h14
      exact Bool.noConfusion h14
  · -- a red progression of length three
    simp only [if_true] at hb hall
    have h0 := hall 0 (by decide)
    have h1 := hall 1 (by decide)
    have h2 := hall 2 (by decide)
    change ext (a + 0 * d) = true at h0
    change ext (a + 1 * d) = true at h1
    change ext (a + 2 * d) = true at h2
    by_cases hlt : a + 2 * d < 217
    · apply noRed ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt
      intro t
      fin_cases t
      · show r (Fin.ofNat 217 (a + 0 * d)) = true
        rw [hc _ (by omega)]; exact h0
      · show r (Fin.ofNat 217 (a + 1 * d)) = true
        rw [hc _ (by omega)]; exact h1
      · show r (Fin.ofNat 217 (a + 2 * d)) = true
        rw [hc _ (by omega)]; exact h2
    · apply hcon
      refine ⟨⟨d, by omega⟩, hd, ?_⟩
      intro t
      fin_cases t
      · show r (Fin.ofNat 217 (217 - (2 - 0) * d)) = true
        rw [hc _ (by omega), show 217 - (2 - 0) * d = a + 0 * d by omega]; exact h0
      · show r (Fin.ofNat 217 (217 - (2 - 1) * d)) = true
        rw [hc _ (by omega), show 217 - (2 - 1) * d = a + 1 * d by omega]; exact h1



private def apSpan (b : Bool) : Nat := if b then 2 else 14

private def apClause (b : Bool) (a d : Nat) : Std.Sat.CNF.Clause Nat :=
  (List.range (apSpan b + 1)).map fun t => (a + t * d, !b)

private def apClauses (b : Bool) (numberOfSteps : Nat) : List (Std.Sat.CNF.Clause Nat) :=
  (List.range numberOfSteps).flatMap fun index =>
    let d := index + 1
    (List.range (218 - apSpan b * d)).map fun a => apClause b a d

private def unitClauses (p : Nat) : List (Std.Sat.CNF.Clause Nat) :=
  [[(217, true)], [(p, true)]] ++
    (List.range (p - 108)).map fun offset => [(108 + offset, false)]

private def boardClauses (p : Nat) : List (Std.Sat.CNF.Clause Nat) :=
  apClauses true 108 ++ (apClauses false 15 ++ unitClauses p)

def boardCNF (p : Nat) : Std.Sat.CNF Nat :=
  ⟨(boardClauses p).toArray⟩

private theorem apClause_satisfied (c : Nat → Bool) (noAP : ¬ MonochromaticAP c)
    (b : Bool) (a d : Nat) (hd : 0 < d) (bound : a + apSpan b * d < 218) :
    Std.Sat.CNF.Clause.eval c (apClause b a d) = true := by
  by_contra unsatisfied
  apply noAP
  refine ⟨b, a, d, hd, bound, ?_⟩
  intro t ht
  by_contra different
  apply unsatisfied
  unfold Std.Sat.CNF.Clause.eval apClause
  apply List.any_eq_true.mpr
  refine ⟨(a + t.val * d, !b), ?_, ?_⟩
  · apply List.mem_map.mpr
    exact ⟨t.val, List.mem_range.mpr (Nat.lt_succ_of_le ht), rfl⟩
  · change (c (a + t.val * d) == !b) = true
    exact beq_iff_eq.mpr (Bool.eq_not_of_ne different)

private theorem apRows_satisfied (c : Nat → Bool) (noAP : ¬ MonochromaticAP c)
    (b : Bool) (n : Nat) (row : Std.Sat.CNF.Clause Nat) (member : row ∈ apClauses b n) :
    Std.Sat.CNF.Clause.eval c row = true := by
  unfold apClauses at member
  obtain ⟨index, _, starts⟩ := List.mem_flatMap.mp member
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp starts
  have bound : a < 218 - apSpan b * (index + 1) := List.mem_range.mp ha
  exact apClause_satisfied c noAP b a (index + 1) (by omega) (by omega)

private theorem unit_satisfied (c : Nat → Bool) (v : Nat) (b : Bool) (value : c v = b) :
    Std.Sat.CNF.Clause.eval c [(v, b)] = true := by
  simp [Std.Sat.CNF.Clause.eval, value]

private theorem units_satisfied (c : Nat → Bool) (p : Nat)
    (anchor : c p = true) (last : c 217 = true)
    (interval : ∀ i : Nat, 108 ≤ i → i < p → c i = false)
    (row : Std.Sat.CNF.Clause Nat) (member : row ∈ unitClauses p) :
    Std.Sat.CNF.Clause.eval c row = true := by
  simp only [unitClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with (rfl | rfl) | fromInterval
  · exact unit_satisfied c 217 true last
  · exact unit_satisfied c p true anchor
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp fromInterval
    have bound : i < p - 108 := List.mem_range.mp hi
    exact unit_satisfied c (108 + i) false (interval (108 + i) (by omega) (by omega))

theorem boardObstruction_of_unsat (p : Nat) (unsat : (boardCNF p).Unsat) :
    BoardObstruction p := by
  intro c anchor last interval
  by_contra noAP
  have rows : ∀ row ∈ boardClauses p, Std.Sat.CNF.Clause.eval c row = true := by
    intro row member
    simp only [boardClauses, List.mem_append] at member
    rcases member with red | blue | unit
    · exact apRows_satisfied c noAP true 108 row red
    · exact apRows_satisfied c noAP false 15 row blue
    · exact units_satisfied c p anchor last interval row unit
  have yes : (boardCNF p).eval c = true := by
    change (boardClauses p).toArray.all (fun row => Std.Sat.CNF.Clause.eval c row) = true
    apply Array.all_eq_true.mpr
    intro i hi
    exact rows _ (Array.mem_toArray.mp (Array.getElem_mem hi))
  exact Bool.false_ne_true ((unsat c).symm.trans yes)

theorem endpoint_of_unsat (case117 : (boardCNF 117).Unsat) (case118 : (boardCNF 118).Unsat) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1.H4 :=
  endpoint (boardObstruction_of_unsat 117 case117) (boardObstruction_of_unsat 118 case118)

end Green14BlueMidpoint

#check Green14BlueMidpoint.endpoint_of_unsat
#print "H4_LRAT_BRIDGE_73f983621f414d0eaf20c82a4d020ebc"
#print axioms Green14BlueMidpoint.endpoint_of_unsat
