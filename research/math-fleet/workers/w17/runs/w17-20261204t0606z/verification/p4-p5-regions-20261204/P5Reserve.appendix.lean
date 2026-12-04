
namespace MathFleetBipartiteReserve
open scoped BigOperators

/-- Any bound by complete cross-shore energy minus a missing-edge reserve
improves the usual half-square estimate by twice that reserve. -/
theorem energy_le_reserve (E X Y m reserve : ℝ)
    (hm : X+Y=m) (hcost : E ≤ 2*X*Y-2*reserve) :
    E ≤ m^2/2-2*reserve := by
  rw [← hm]
  nlinarith only [hcost, sq_nonneg (X-Y)]

/-- Nonnegative prescribed masses on any finite collection of missing
cross-pairs give a reusable lower bound for the removed products. -/
theorem energy_le_product_reserves
    {I : Type} [Fintype I]
    (E X Y m : ℝ) (a b r s : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i)
    (hra : ∀ i, r i ≤ a i) (hsb : ∀ i, s i ≤ b i)
    (hm : X+Y=m)
    (hcost : E ≤ 2*X*Y-2*(∑ i : I, a i*b i)) :
    E ≤ m^2/2-2*(∑ i : I, r i*s i) := by
  classical
  have hp (i : I) : r i*s i ≤ a i*b i := by
    calc
      r i*s i ≤ a i*s i := mul_le_mul_of_nonneg_right (hra i) (hs i)
      _ ≤ a i*b i := mul_le_mul_of_nonneg_left (hsb i) ((hr i).trans (hra i))
  have hsum : (∑ i : I, r i*s i) ≤ ∑ i : I, a i*b i :=
    Finset.sum_le_sum (fun i _ => hp i)
  apply energy_le_reserve E X Y m (∑ i : I, r i*s i) hm
  linarith only [hcost, hsum]

end MathFleetBipartiteReserve

namespace MathFleetP5
open scoped BigOperators

theorem univ_two : (Finset.univ : Finset (Fin 2)) = {0,1} := by decide
theorem sum_two (f : Fin 2 → ℝ) :
    (∑ i : Fin 2, f i) = f 0+f 1 := by
  norm_num [univ_two, Fin.ext_iff] <;> ring

theorem univ_five : (Finset.univ : Finset (Fin 5)) = {0,1,2,3,4} := by decide
theorem sum_five (f : Fin 5 → ℝ) :
    (∑ i : Fin 5, f i) = f 0+f 1+f 2+f 3+f 4 := by
  norm_num [univ_five, Fin.ext_iff] <;> ring

noncomputable def energy (a : Fin 5 → ℝ) : ℝ :=
  2*(a 0*a 1+a 1*a 2+a 2*a 3+a 3*a 4)

theorem energy_cross_identity (a : Fin 5 → ℝ) :
    energy a = 2*(a 0+a 2+a 4)*(a 1+a 3) -
      2*(a 0*a 3+a 4*a 1) := by
  unfold energy
  ring

theorem energy_le_reserved (a r : Fin 5 → ℝ) (m : ℝ)
    (hr : ∀ i, 0 ≤ r i) (hra : ∀ i, r i ≤ a i)
    (hm : (∑ i : Fin 5, a i) = m) :
    energy a ≤ m^2/2-2*(r 0*r 3+r 4*r 1) := by
  let u : Fin 2 → ℝ := ![a 0,a 4]
  let v : Fin 2 → ℝ := ![a 3,a 1]
  let p : Fin 2 → ℝ := ![r 0,r 4]
  let q : Fin 2 → ℝ := ![r 3,r 1]
  have hp (i : Fin 2) : 0 ≤ p i := by
    fin_cases i
    · exact hr 0
    · exact hr 4
  have hq (i : Fin 2) : 0 ≤ q i := by
    fin_cases i
    · exact hr 3
    · exact hr 1
  have hpu (i : Fin 2) : p i ≤ u i := by
    fin_cases i
    · exact hra 0
    · exact hra 4
  have hqv (i : Fin 2) : q i ≤ v i := by
    fin_cases i
    · exact hra 3
    · exact hra 1
  have hmass : (a 0+a 2+a 4)+(a 1+a 3) = m := by
    rw [sum_five] at hm
    linarith only [hm]
  have hcost : energy a ≤ 2*(a 0+a 2+a 4)*(a 1+a 3) -
      2*(∑ i : Fin 2, u i*v i) := by
    rw [sum_two]
    change energy a ≤ 2*(a 0+a 2+a 4)*(a 1+a 3) -
      2*(a 0*a 3+a 4*a 1)
    exact le_of_eq (energy_cross_identity a)
  have h := MathFleetBipartiteReserve.energy_le_product_reserves
    (energy a) (a 0+a 2+a 4) (a 1+a 3) m u v p q
    hp hq hpu hqv hmass hcost
  rw [sum_two] at h
  change energy a ≤ m^2/2-2*(r 0*r 3+r 4*r 1) at h
  exact h

end MathFleetP5

namespace MathFleetP5Vega
open scoped BigOperators
abbrev V := MathFleetVegaStructure.V
abbrev K := Fin 7

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Path positions are10,9,3,12,13; class5 is the independent isolate{1,2}. -/
def label : V → K
  | Sum.inl i => ![6,5,5,2,6,6,6,6] i
  | Sum.inr i => ![6,1,0,6,3,4,6,6] i

def quotientAdj (i j : K) : Prop :=
  i=6 ∨ j=6 ∨
  (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨
  (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) ∨
  (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) ∨
  (i=3 ∧ j=4) ∨ (i=4 ∧ j=3)

instance : DecidableRel quotientAdj := by
  intro i j
  unfold quotientAdj
  infer_instance

theorem covers : ∀ u v : V, MathFleetCanonicalVega.graph.Adj u v →
    quotientAdj (label u) (label v) := by decide

def members : K → Finset V := ![
  {Sum.inr 2}, {Sum.inr 1}, {Sum.inl 3}, {Sum.inr 4}, {Sum.inr 5},
  {Sum.inl 1,Sum.inl 2},
  {Sum.inl 0,Sum.inl 4,Sum.inl 5,Sum.inl 6,Sum.inl 7,
   Sum.inr 0,Sum.inr 3,Sum.inr 6,Sum.inr 7}]

theorem label_fibers : ∀ k : K,
    Finset.univ.filter (fun v : V => label v=k) = members k := by decide

theorem groupMass_eq_sum_members (w : V → ℝ) (k : K) :
    MathFleetCapacityProfiles.groupMass label w k = ∑ v ∈ members k, w v := by
  classical
  unfold MathFleetCapacityProfiles.groupMass
  rw [← Finset.sum_filter, label_fibers]

theorem label_mass (w : V → ℝ) (k : Fin 6) :
    MathFleetCapacityProfiles.groupMass label w k.castSucc =
      ![w (Sum.inr 2),w (Sum.inr 1),w (Sum.inl 3),
        w (Sum.inr 4),w (Sum.inr 5),w (Sum.inl 1)+w (Sum.inl 2)] k := by
  fin_cases k <;>
    norm_num [groupMass_eq_sum_members, members, Fin.ext_iff,
      Sum.inl_ne_inr, Sum.inr_ne_inl]

theorem mass0 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 0 = w (Sum.inr 2) := by
  simpa using label_mass w 0
theorem mass1 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 1 = w (Sum.inr 1) := by
  simpa using label_mass w 1
theorem mass2 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 2 = w (Sum.inl 3) := by
  simpa using label_mass w 2
theorem mass3 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 3 = w (Sum.inr 4) := by
  simpa using label_mass w 3
theorem mass4 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 4 = w (Sum.inr 5) := by
  simpa using label_mass w 4
theorem mass5 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 5 = w (Sum.inl 1)+w (Sum.inl 2) := by
  simpa using label_mass w 5

noncomputable def caps (w : V → ℝ) : Fin 5 → ℝ := ![
  MathFleetCapacityProfiles.groupMass label w 0,
  MathFleetCapacityProfiles.groupMass label w 1,
  MathFleetCapacityProfiles.groupMass label w 2,
  MathFleetCapacityProfiles.groupMass label w 3,
  MathFleetCapacityProfiles.groupMass label w 4]

theorem caps_mass (w : V → ℝ) :
    (∑ i : Fin 5, caps w i) =
      w (Sum.inr 2)+w (Sum.inr 1)+w (Sum.inl 3)+w (Sum.inr 4)+w (Sum.inr 5) := by
  rw [MathFleetP5.sum_five]
  change MathFleetCapacityProfiles.groupMass label w 0+
    MathFleetCapacityProfiles.groupMass label w 1+
    MathFleetCapacityProfiles.groupMass label w 2+
    MathFleetCapacityProfiles.groupMass label w 3+
    MathFleetCapacityProfiles.groupMass label w 4 = _
  rw [mass0,mass1,mass2,mass3,mass4]

noncomputable def allocation (a : Fin 5 → ℝ) : K → ℝ :=
  ![a 0,a 1,a 2,a 3,a 4,3/20,0]

theorem allocation0 (a : Fin 5 → ℝ) : allocation a 0 = a 0 := rfl
theorem allocation1 (a : Fin 5 → ℝ) : allocation a 1 = a 1 := rfl
theorem allocation2 (a : Fin 5 → ℝ) : allocation a 2 = a 2 := rfl
theorem allocation3 (a : Fin 5 → ℝ) : allocation a 3 = a 3 := rfl
theorem allocation4 (a : Fin 5 → ℝ) : allocation a 4 = a 4 := rfl
theorem allocation5 (a : Fin 5 → ℝ) : allocation a 5 = 3/20 := rfl
theorem allocation6 (a : Fin 5 → ℝ) : allocation a 6 = 0 := rfl

theorem allocation_mass (a : Fin 5 → ℝ) :
    (∑ i : K, allocation a i) = (∑ i : Fin 5, a i)+3/20 := by
  rw [MathFleetP4Vega.sum_seven, MathFleetP5.sum_five]
  change a 0+a 1+a 2+a 3+a 4+3/20+0 = (a 0+a 1+a 2+a 3+a 4)+3/20
  ring

theorem allocation_energy (a : Fin 5 → ℝ) :
    MathFleetMantelGroups.mantelEnergy quotientAdj (allocation a) =
      MathFleetP5.energy a := by
  simp only [MathFleetMantelGroups.mantelEnergy, MathFleetP4Vega.sum_seven,
    allocation0,allocation1,allocation2,allocation3,allocation4,allocation5,allocation6]
  norm_num [quotientAdj, Fin.ext_iff, MathFleetP5.energy] <;> ring

noncomputable def baseline : Fin 5 → ℝ := ![53/1000,97/1000,0,61/1000,78/1000]

theorem baseline_nonneg (i : Fin 5) : 0 ≤ baseline i := by
  fin_cases i
  · change (0:ℝ) ≤ 53/1000
    norm_num
  · change (0:ℝ) ≤ 97/1000
    norm_num
  · exact le_rfl
  · change (0:ℝ) ≤ 61/1000
    norm_num
  · change (0:ℝ) ≤ 78/1000
    norm_num

theorem baseline_mass : (∑ i : Fin 5, baseline i) = (289:ℝ)/1000 := by
  rw [MathFleetP5.sum_five]
  change (53:ℝ)/1000+97/1000+0+61/1000+78/1000 = 289/1000
  norm_num

theorem low_sparse_of_capacities (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (h0 : (53:ℝ)/1000 ≤ caps w 0)
    (h1 : (97:ℝ)/1000 ≤ caps w 1)
    (h3 : (61:ℝ)/1000 ≤ caps w 3)
    (h4 : (78:ℝ)/1000 ≤ caps w 4)
    (hpath : (7:ℝ)/20 ≤ ∑ i : Fin 5, caps w i)
    (hisolate : (3:ℝ)/20 ≤ MathFleetCapacityProfiles.groupMass label w 5) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ v ∈ I, w v) ≤ (1:ℝ)/2 ∧
      (1:ℝ)/2-(∑ v ∈ I, w v) ≤ w j ∧
      25*MathFleetFractionalRounding.Q MathFleetCanonicalVega.graph
        (fun v => if v ∈ I then w v else if v=j then
          (1:ℝ)/2-(∑ u ∈ I, w u) else 0) ≤ 1 := by
  have hx (i : Fin 5) : 0 ≤ caps w i := by
    fin_cases i
    · exact MathFleetCapacityProfiles.groupMass_nonneg label w hw 0
    · exact MathFleetCapacityProfiles.groupMass_nonneg label w hw 1
    · exact MathFleetCapacityProfiles.groupMass_nonneg label w hw 2
    · exact MathFleetCapacityProfiles.groupMass_nonneg label w hw 3
    · exact MathFleetCapacityProfiles.groupMass_nonneg label w hw 4
  have hbx (i : Fin 5) : baseline i ≤ caps w i := by
    fin_cases i
    · exact h0
    · exact h1
    · exact hx 2
    · exact h3
    · exact h4
  obtain ⟨a,ha,hm⟩ := MathFleetCapacityFill.exists_nonnegative_allocation_between
    baseline (caps w) (7/20) baseline_nonneg hbx
    (by rw [baseline_mass]; norm_num) hpath
  have ha0 (i : K) : 0 ≤ allocation a i := by
    fin_cases i
    · exact (ha 0).1
    · exact (ha 1).1
    · exact (ha 2).1
    · exact (ha 3).1
    · exact (ha 4).1
    · change (0:ℝ) ≤ 3/20
      norm_num
    · exact le_rfl
  have hcap (i : K) :
      allocation a i ≤ MathFleetCapacityProfiles.groupMass label w i := by
    fin_cases i
    · exact (ha 0).2.2
    · exact (ha 1).2.2
    · exact (ha 2).2.2
    · exact (ha 3).2.2
    · exact (ha 4).2.2
    · exact hisolate
    · exact MathFleetCapacityProfiles.groupMass_nonneg label w hw 6
  have hmass : (∑ i : K, allocation a i) = (1:ℝ)/2 := by
    rw [allocation_mass,hm]
    norm_num
  have hpathcost := MathFleetP5.energy_le_reserved a baseline (7/20)
    baseline_nonneg (fun i => (ha i).2.1) hm
  have hpathcost' : MathFleetP5.energy a ≤ (9913:ℝ)/250000 := by
    change MathFleetP5.energy a ≤ (7/20)^2/2 -
      2*((53/1000)*(61/1000)+(78/1000)*(97/1000)) at hpathcost
    norm_num at hpathcost
    exact hpathcost
  have hcost : MathFleetMantelGroups.mantelEnergy quotientAdj (allocation a) ≤
      (1:ℝ)/25 := by
    rw [allocation_energy]
    linarith only [hpathcost']
  obtain ⟨f,hf,hfm,hfQ⟩ :=
    MathFleetMantelGroups.exists_half_of_mantel_group_capacities
      MathFleetCanonicalVega.graph MathFleetVegaStructure.adj_triangle_free
      quotientAdj label w (allocation a) hw ha0 hcap covers hmass hcost
  obtain ⟨I,j,hj,hI,hp,hQ⟩ :=
    MathFleetFractionalRounding.half_to_mask MathFleetCanonicalVega.graph w f hf hfm
  exact ⟨I,j,hj,hI,hp,by linarith only [hQ,hfQ]⟩

/-- Six directly usable guards for the path10-9-3-12-13 and isolate{1,2}. -/
theorem low_sparse (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hisolate : (3:ℝ)/20 ≤ w (Sum.inl 1)+w (Sum.inl 2))
    (hpath : (7:ℝ)/20 ≤ w (Sum.inl 3)+w (Sum.inr 1)+
      w (Sum.inr 2)+w (Sum.inr 4)+w (Sum.inr 5))
    (h10 : (53:ℝ)/1000 ≤ w (Sum.inr 2))
    (h12 : (61:ℝ)/1000 ≤ w (Sum.inr 4))
    (h13 : (78:ℝ)/1000 ≤ w (Sum.inr 5))
    (h9 : (97:ℝ)/1000 ≤ w (Sum.inr 1)) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ v ∈ I, w v) ≤ (1:ℝ)/2 ∧
      (1:ℝ)/2-(∑ v ∈ I, w v) ≤ w j ∧
      25*MathFleetFractionalRounding.Q MathFleetCanonicalVega.graph
        (fun v => if v ∈ I then w v else if v=j then
          (1:ℝ)/2-(∑ u ∈ I, w u) else 0) ≤ 1 := by
  apply low_sparse_of_capacities w hw
  · change (53:ℝ)/1000 ≤ MathFleetCapacityProfiles.groupMass label w 0
    rw [mass0]
    exact h10
  · change (97:ℝ)/1000 ≤ MathFleetCapacityProfiles.groupMass label w 1
    rw [mass1]
    exact h9
  · change (61:ℝ)/1000 ≤ MathFleetCapacityProfiles.groupMass label w 3
    rw [mass3]
    exact h12
  · change (78:ℝ)/1000 ≤ MathFleetCapacityProfiles.groupMass label w 4
    rw [mass4]
    exact h13
  · rw [caps_mass]
    linarith only [hpath]
  · rw [mass5]
    exact hisolate

end MathFleetP5Vega
