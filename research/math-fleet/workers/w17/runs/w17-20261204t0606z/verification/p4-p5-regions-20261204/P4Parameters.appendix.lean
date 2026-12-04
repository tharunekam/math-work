
namespace MathFleetP4Vega
open scoped BigOperators

/-- Vary the isolated mass independently of the four path allocations. -/
noncomputable def highParamAllocation (a : Fin 4 → ℝ) (d : ℝ) : Fin 6 → ℝ :=
  ![a 0,a 1,a 2,a 3,d,0]

theorem highParamAllocation0 (a : Fin 4 → ℝ) (d : ℝ) :
    highParamAllocation a d 0 = a 0 := rfl
theorem highParamAllocation1 (a : Fin 4 → ℝ) (d : ℝ) :
    highParamAllocation a d 1 = a 1 := rfl
theorem highParamAllocation2 (a : Fin 4 → ℝ) (d : ℝ) :
    highParamAllocation a d 2 = a 2 := rfl
theorem highParamAllocation3 (a : Fin 4 → ℝ) (d : ℝ) :
    highParamAllocation a d 3 = a 3 := rfl
theorem highParamAllocation4 (a : Fin 4 → ℝ) (d : ℝ) :
    highParamAllocation a d 4 = d := rfl
theorem highParamAllocation5 (a : Fin 4 → ℝ) (d : ℝ) :
    highParamAllocation a d 5 = 0 := rfl

theorem highParamAllocation_mass (a : Fin 4 → ℝ) (d : ℝ) :
    (∑ i : Fin 6, highParamAllocation a d i) = (∑ i : Fin 4, a i)+d := by
  rw [sum_six, MathFleetP4.sum_four]
  change a 0+a 1+a 2+a 3+d+0 = (a 0+a 1+a 2+a 3)+d
  ring

theorem highParamAllocation_energy (a : Fin 4 → ℝ) (d : ℝ) :
    MathFleetMantelGroups.mantelEnergy highAdj (highParamAllocation a d) =
      MathFleetP4.energy a := by
  simp only [MathFleetMantelGroups.mantelEnergy, sum_six,
    highParamAllocation0,highParamAllocation1,highParamAllocation2,
    highParamAllocation3,highParamAllocation4,highParamAllocation5]
  norm_num [highAdj, Fin.ext_iff, MathFleetP4.energy] <;> ring

/-- The whole real parameter family of path-plus-isolate certificates. -/
theorem high_sparse_param_of_capacities (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (m d t : ℝ) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hlo : 2*t ≤ m) (htotal : m+d=(1:ℝ)/2)
    (hbudget : m^2/2-2*t^2 ≤ (1:ℝ)/25)
    (h0 : t ≤ highCaps w 0) (h3 : t ≤ highCaps w 3)
    (hpath : m ≤ ∑ i : Fin 4, highCaps w i)
    (hisolate : d ≤ MathFleetCapacityProfiles.groupMass highLabel w 4) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ v ∈ I, w v) ≤ (1:ℝ)/2 ∧
      (1:ℝ)/2-(∑ v ∈ I, w v) ≤ w j ∧
      25*MathFleetFractionalRounding.Q MathFleetCanonicalVega.graph
        (fun v => if v ∈ I then w v else if v=j then
          (1:ℝ)/2-(∑ u ∈ I, w u) else 0) ≤ 1 := by
  have hx (i : Fin 4) : 0 ≤ highCaps w i := by
    fin_cases i
    · exact MathFleetCapacityProfiles.groupMass_nonneg highLabel w hw 0
    · exact MathFleetCapacityProfiles.groupMass_nonneg highLabel w hw 1
    · exact MathFleetCapacityProfiles.groupMass_nonneg highLabel w hw 2
    · exact MathFleetCapacityProfiles.groupMass_nonneg highLabel w hw 3
  obtain ⟨a,ha,hm,he0,he3⟩ := MathFleetP4.exists_endpoint_allocation
    (highCaps w) m t hx ht h0 h3 hlo hpath
  have ha0 (i : Fin 6) : 0 ≤ highParamAllocation a d i := by
    fin_cases i
    · exact (ha 0).1
    · exact (ha 1).1
    · exact (ha 2).1
    · exact (ha 3).1
    · exact hd
    · exact le_rfl
  have hcap (i : Fin 6) :
      highParamAllocation a d i ≤
        MathFleetCapacityProfiles.groupMass highLabel w i := by
    fin_cases i
    · exact (ha 0).2
    · exact (ha 1).2
    · exact (ha 2).2
    · exact (ha 3).2
    · exact hisolate
    · exact MathFleetCapacityProfiles.groupMass_nonneg highLabel w hw 5
  have hmass : (∑ i : Fin 6, highParamAllocation a d i) = (1:ℝ)/2 := by
    rw [highParamAllocation_mass,hm,htotal]
  have hcost : MathFleetMantelGroups.mantelEnergy highAdj
      (highParamAllocation a d) ≤ (1:ℝ)/25 := by
    rw [highParamAllocation_energy]
    exact (MathFleetP4.energy_le_endpoint_credit a m t ht hm he0 he3).trans hbudget
  obtain ⟨f,hf,hfm,hfQ⟩ :=
    MathFleetMantelGroups.exists_half_of_mantel_group_capacities
      MathFleetCanonicalVega.graph MathFleetVegaStructure.adj_triangle_free
      highAdj highLabel w (highParamAllocation a d) hw ha0 hcap high_covers hmass hcost
  obtain ⟨I,j,hj,hI,hp,hQ⟩ :=
    MathFleetFractionalRounding.half_to_mask MathFleetCanonicalVega.graph w f hf hfm
  exact ⟨I,j,hj,hI,hp,by linarith only [hQ,hfQ]⟩

def highMembers : Fin 6 → Finset V := ![
  {Sum.inl 4,Sum.inl 5},
  {Sum.inl 0,Sum.inl 7,Sum.inr 4},
  {Sum.inr 3,Sum.inr 6},
  {Sum.inr 7},
  {Sum.inl 6},
  {Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inr 0,Sum.inr 1,Sum.inr 2,Sum.inr 5}]

theorem highLabel_fibers : ∀ i : Fin 6,
    Finset.univ.filter (fun v : V => highLabel v=i) = highMembers i := by decide

theorem high_groupMass_eq_sum_members (w : V → ℝ) (i : Fin 6) :
    MathFleetCapacityProfiles.groupMass highLabel w i =
      ∑ v ∈ highMembers i, w v := by
  classical
  unfold MathFleetCapacityProfiles.groupMass
  rw [← Finset.sum_filter,highLabel_fibers]

theorem high_label_mass (w : V → ℝ) (i : Fin 5) :
    MathFleetCapacityProfiles.groupMass highLabel w i.castSucc =
      ![w (Sum.inl 4)+w (Sum.inl 5),
        w (Sum.inl 0)+w (Sum.inl 7)+w (Sum.inr 4),
        w (Sum.inr 3)+w (Sum.inr 6),
        w (Sum.inr 7),w (Sum.inl 6)] i := by
  fin_cases i <;>
    norm_num [high_groupMass_eq_sum_members,highMembers,Fin.ext_iff,
      Sum.inl_ne_inr,Sum.inr_ne_inl] <;> ring

theorem high_mass0 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass highLabel w 0 =
      w (Sum.inl 4)+w (Sum.inl 5) := by
  simpa using high_label_mass w 0
theorem high_mass1 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass highLabel w 1 =
      w (Sum.inl 0)+w (Sum.inl 7)+w (Sum.inr 4) := by
  simpa using high_label_mass w 1
theorem high_mass2 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass highLabel w 2 =
      w (Sum.inr 3)+w (Sum.inr 6) := by
  simpa using high_label_mass w 2
theorem high_mass3 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass highLabel w 3 = w (Sum.inr 7) := by
  simpa using high_label_mass w 3
theorem high_mass4 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass highLabel w 4 = w (Sum.inl 6) := by
  simpa using high_label_mass w 4

theorem high_caps_mass (w : V → ℝ) :
    (∑ i : Fin 4, highCaps w i) =
      w (Sum.inl 0)+w (Sum.inl 4)+w (Sum.inl 5)+w (Sum.inl 7)+
      w (Sum.inr 3)+w (Sum.inr 4)+w (Sum.inr 6)+w (Sum.inr 7) := by
  rw [MathFleetP4.sum_four]
  change MathFleetCapacityProfiles.groupMass highLabel w 0+
    MathFleetCapacityProfiles.groupMass highLabel w 1+
    MathFleetCapacityProfiles.groupMass highLabel w 2+
    MathFleetCapacityProfiles.groupMass highLabel w 3 = _
  rw [high_mass0,high_mass1,high_mass2,high_mass3]
  ring

/-- Four linear guards on masks64,55473,48,32768, with any admissible
real parameters. A rational parameter bank needs only exact scalar checks. -/
theorem high_sparse_param (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (m d t : ℝ) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hlo : 2*t ≤ m) (htotal : m+d=(1:ℝ)/2)
    (hbudget : m^2/2-2*t^2 ≤ (1:ℝ)/25)
    (hisolate : d ≤ w (Sum.inl 6))
    (hpath : m ≤ w (Sum.inl 0)+w (Sum.inl 4)+w (Sum.inl 5)+w (Sum.inl 7)+
      w (Sum.inr 3)+w (Sum.inr 4)+w (Sum.inr 6)+w (Sum.inr 7))
    (h0 : t ≤ w (Sum.inl 4)+w (Sum.inl 5))
    (h3 : t ≤ w (Sum.inr 7)) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ v ∈ I, w v) ≤ (1:ℝ)/2 ∧
      (1:ℝ)/2-(∑ v ∈ I, w v) ≤ w j ∧
      25*MathFleetFractionalRounding.Q MathFleetCanonicalVega.graph
        (fun v => if v ∈ I then w v else if v=j then
          (1:ℝ)/2-(∑ u ∈ I, w u) else 0) ≤ 1 := by
  apply high_sparse_param_of_capacities w hw m d t hd ht hlo htotal hbudget
  · change t ≤ MathFleetCapacityProfiles.groupMass highLabel w 0
    rw [high_mass0]
    exact h0
  · change t ≤ MathFleetCapacityProfiles.groupMass highLabel w 3
    rw [high_mass3]
    exact h3
  · rw [high_caps_mass]
    exact hpath
  · rw [high_mass4]
    exact hisolate

end MathFleetP4Vega
