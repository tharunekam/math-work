namespace MathFleetNatGroupVega

open scoped BigOperators
abbrev K := Fin 8
abbrev V := MathFleetVegaStructure.V

def label : V → K
  | Sum.inl p =>
      if p.val = 0 then 0 else if p.val = 5 then 1
      else if p.val = 6 ∨ p.val = 7 then 2 else 7
  | Sum.inr p =>
      if p.val = 1 then 3 else if p.val = 3 then 4
      else if p.val = 5 then 5 else if p.val = 6 then 6 else 7

def quotientAdj (i j : K) : Prop :=
  i = 7 ∨ j = 7 ∨
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
  (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨
  (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨
  (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2)

instance : DecidableRel quotientAdj := by
  intro i j
  unfold quotientAdj
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem covers : ∀ u v : V,
    MathFleetVegaStructure.adj u v → quotientAdj (label u) (label v) := by
  decide

theorem quotientAdj_symmetric : ∀ i j : K,
    quotientAdj i j ↔ quotientAdj j i := by decide

def members : K → Finset V :=
  ![{Sum.inl 0},
    {Sum.inl 5},
    {Sum.inl 6, Sum.inl 7},
    {Sum.inr 1},
    {Sum.inr 3},
    {Sum.inr 5},
    {Sum.inr 6},
    {Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4,
     Sum.inr 0, Sum.inr 2, Sum.inr 4, Sum.inr 7}]

theorem label_fibers : ∀ i : K,
    Finset.univ.filter (fun v : V => label v = i) = members i := by
  decide

theorem groupMass_eq_sum_members (w : V → ℝ) (i : K) :
    MathFleetCapacityProfiles.groupMass label w i =
      ∑ v ∈ members i, w v := by
  classical
  unfold MathFleetCapacityProfiles.groupMass
  rw [← Finset.sum_filter, label_fibers]

theorem label_mass (w : V → ℝ) (k : Fin 7) :
    MathFleetCapacityProfiles.groupMass label w k.castSucc =
      ![w (Sum.inl 0), w (Sum.inl 5),
        w (Sum.inl 6) + w (Sum.inl 7),
        w (Sum.inr 1), w (Sum.inr 3), w (Sum.inr 5), w (Sum.inr 6)] k := by
  fin_cases k <;>
    norm_num [groupMass_eq_sum_members, members, Fin.ext_iff,
      Sum.inl_ne_inr, Sum.inr_ne_inl]

theorem mass0 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 0 = w (Sum.inl 0) := by
  simpa using label_mass w 0

theorem mass1 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 1 = w (Sum.inl 5) := by
  simpa using label_mass w 1

theorem mass2 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 2 =
      w (Sum.inl 6) + w (Sum.inl 7) := by
  simpa using label_mass w 2

theorem mass3 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 3 = w (Sum.inr 1) := by
  simpa using label_mass w 3

theorem mass4 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 4 = w (Sum.inr 3) := by
  simpa using label_mass w 4

theorem mass5 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 5 = w (Sum.inr 5) := by
  simpa using label_mass w 5

theorem mass6 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 6 = w (Sum.inr 6) := by
  simpa using label_mass w 6

end MathFleetNatGroupVega
