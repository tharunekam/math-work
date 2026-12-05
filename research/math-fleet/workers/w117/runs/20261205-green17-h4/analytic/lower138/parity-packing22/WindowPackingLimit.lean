import Mathlib.Tactic

/-! Exact finite dual certificate for the linear packing with all 5,873 geometric lower windows. -/
namespace Green17WindowPacking

private def packed : Nat := 90127923157180727946157006678365523538022106960172674360744414299159199962571467991009818949497959947959867423487947882954352759029586301044353933960809274604132371005941315728847902368700252871326385750147072
def mass (i : Nat) : Nat := (packed >>> (5*min i (277-i))) % 32
def strideMass (a d : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => strideMass a d k + mass (a+k*d)

def check (w k d : Nat) : Bool :=
  (List.range (278-(w-1)*d)).all (fun a => decide (200*k≤strideMass a d w))

set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem good_17_1 : check 17 1 1=true := by decide +kernel
theorem good_17_2 : check 17 1 2=true := by decide +kernel
theorem good_17_3 : check 17 1 3=true := by decide +kernel
theorem good_17_4 : check 17 1 4=true := by decide +kernel
theorem good_17_5 : check 17 1 5=true := by decide +kernel
theorem good_17_6 : check 17 1 6=true := by decide +kernel
theorem good_17_7 : check 17 1 7=true := by decide +kernel
theorem good_17_8 : check 17 1 8=true := by decide +kernel
theorem good_17_9 : check 17 1 9=true := by decide +kernel
theorem good_17_10 : check 17 1 10=true := by decide +kernel
theorem good_17_11 : check 17 1 11=true := by decide +kernel
theorem good_17_12 : check 17 1 12=true := by decide +kernel
theorem good_17_13 : check 17 1 13=true := by decide +kernel
theorem good_17_14 : check 17 1 14=true := by decide +kernel
theorem good_17_15 : check 17 1 15=true := by decide +kernel
theorem good_17_16 : check 17 1 16=true := by decide +kernel
theorem good_17_17 : check 17 1 17=true := by decide +kernel
theorem good_34_1 : check 34 2 1=true := by decide +kernel
theorem good_34_2 : check 34 2 2=true := by decide +kernel
theorem good_34_3 : check 34 2 3=true := by decide +kernel
theorem good_34_4 : check 34 2 4=true := by decide +kernel
theorem good_34_5 : check 34 2 5=true := by decide +kernel
theorem good_34_6 : check 34 2 6=true := by decide +kernel
theorem good_34_7 : check 34 2 7=true := by decide +kernel
theorem good_34_8 : check 34 2 8=true := by decide +kernel
theorem good_51_1 : check 51 3 1=true := by decide +kernel
theorem good_51_2 : check 51 3 2=true := by decide +kernel
theorem good_51_3 : check 51 3 3=true := by decide +kernel
theorem good_51_4 : check 51 3 4=true := by decide +kernel
theorem good_51_5 : check 51 3 5=true := by decide +kernel
theorem good_62_1 : check 62 4 1=true := by decide +kernel
theorem good_62_2 : check 62 4 2=true := by decide +kernel
theorem good_62_3 : check 62 4 3=true := by decide +kernel
theorem good_62_4 : check 62 4 4=true := by decide +kernel
theorem good_69_1 : check 69 5 1=true := by decide +kernel
theorem good_69_2 : check 69 5 2=true := by decide +kernel
theorem good_69_3 : check 69 5 3=true := by decide +kernel
theorem good_69_4 : check 69 5 4=true := by decide +kernel
theorem good_73_1 : check 73 5 1=true := by decide +kernel
theorem good_73_2 : check 73 5 2=true := by decide +kernel
theorem good_73_3 : check 73 5 3=true := by decide +kernel
theorem good_85_1 : check 85 6 1=true := by decide +kernel
theorem good_85_2 : check 85 6 2=true := by decide +kernel
theorem good_85_3 : check 85 6 3=true := by decide +kernel
theorem good_102_1 : check 102 8 1=true := by decide +kernel
theorem good_102_2 : check 102 8 2=true := by decide +kernel

theorem total : (∑ i : Fin 278, mass i.val)=4200 := by decide +kernel

theorem lower_of_check {a d w k : Nat} (fit : a+(w-1)*d<278) (good : check w k d=true) :
    200*k≤strideMass a d w := by
  have mem : a∈List.range (278-(w-1)*d) := List.mem_range.mpr (by omega)
  exact of_decide_eq_true (List.all_eq_true.mp good _ mem)

def Profile (w k : Nat) : Prop := (w=17 ∧ k=1) ∨ (w=34 ∧ k=2) ∨ (w=51 ∧ k=3) ∨ (w=62 ∧ k=4) ∨ (w=69 ∧ k=5) ∨ (w=73 ∧ k=5) ∨ (w=85 ∧ k=6) ∨ (w=102 ∧ k=8)

theorem profile_mass {a d w k : Nat} (shape : Profile w k) (pos : 0<d)
    (fit : a+(w-1)*d<278) : 200*k≤strideMass a d w := by
  apply lower_of_check fit
  rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have possibilities : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 ∨ d=11 ∨ d=12 ∨ d=13 ∨ d=14 ∨ d=15 ∨ d=16 ∨ d=17 := by omega
    rcases possibilities with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> subst d
    · exact good_17_1
    · exact good_17_2
    · exact good_17_3
    · exact good_17_4
    · exact good_17_5
    · exact good_17_6
    · exact good_17_7
    · exact good_17_8
    · exact good_17_9
    · exact good_17_10
    · exact good_17_11
    · exact good_17_12
    · exact good_17_13
    · exact good_17_14
    · exact good_17_15
    · exact good_17_16
    · exact good_17_17
  · have possibilities : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 := by omega
    rcases possibilities with e|e|e|e|e|e|e|e <;> subst d
    · exact good_34_1
    · exact good_34_2
    · exact good_34_3
    · exact good_34_4
    · exact good_34_5
    · exact good_34_6
    · exact good_34_7
    · exact good_34_8
  · have possibilities : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
    rcases possibilities with e|e|e|e|e <;> subst d
    · exact good_51_1
    · exact good_51_2
    · exact good_51_3
    · exact good_51_4
    · exact good_51_5
  · have possibilities : d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
    rcases possibilities with e|e|e|e <;> subst d
    · exact good_62_1
    · exact good_62_2
    · exact good_62_3
    · exact good_62_4
  · have possibilities : d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
    rcases possibilities with e|e|e|e <;> subst d
    · exact good_69_1
    · exact good_69_2
    · exact good_69_3
    · exact good_69_4
  · have possibilities : d=1 ∨ d=2 ∨ d=3 := by omega
    rcases possibilities with e|e|e <;> subst d
    · exact good_73_1
    · exact good_73_2
    · exact good_73_3
  · have possibilities : d=1 ∨ d=2 ∨ d=3 := by omega
    rcases possibilities with e|e|e <;> subst d
    · exact good_85_1
    · exact good_85_2
    · exact good_85_3
  · have possibilities : d=1 ∨ d=2 := by omega
    rcases possibilities with e|e <;> subst d
    · exact good_102_1
    · exact good_102_2

def multiplicity (a d w : Nat) (i : Fin 278) : Nat :=
  ∑ j ∈ Finset.range w, if a+j*d=i.val then 1 else 0

theorem stride_eq_sum (a d w : Nat) : strideMass a d w = ∑ j ∈ Finset.range w, mass (a+j*d) := by
  induction w with
  | zero => simp [strideMass]
  | succ w ih => rw [strideMass,Finset.sum_range_succ,ih]

theorem sum_multiplicity {a d w : Nat} (fit : a+(w-1)*d<278) :
    (∑ i : Fin 278, multiplicity a d w i * mass i.val) = strideMass a d w := by
  classical
  simp only [multiplicity,Finset.sum_mul]
  rw [Finset.sum_comm,stride_eq_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have mult := Nat.mul_le_mul_right d (show j≤w-1 by omega)
  let v : Fin 278 := ⟨a+j*d,by omega⟩
  have term (i : Fin 278) : (if a+j*d=i.val then 1 else 0)*mass i.val =
      (if i=v then mass v.val else 0) := by
    by_cases h : i=v
    · subst i
      simp [v]
    · have neq : a+j*d ≠ i.val := by
        intro e
        exact h (Fin.ext e.symm)
      simp [h,neq]
  simp only [term]
  simp

theorem packing_bound {W : Type*} [Fintype W] (weight floor : W → Nat)
    (inc : W → Fin 278 → Nat) (capacity : Nat)
    (row : ∀ r, 200*floor r ≤ ∑ i : Fin 278, inc r i*mass i.val)
    (cell : ∀ i : Fin 278, (∑ r : W, weight r*inc r i) ≤ capacity) :
    (∑ r : W, weight r*floor r) ≤ 21*capacity := by
  classical
  have h : 200*(∑ r : W, weight r*floor r) ≤ 4200*capacity := by
    calc
      200*(∑ r : W, weight r*floor r) = ∑ r : W, weight r*(200*floor r) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ ≤ ∑ r : W, weight r*(∑ i : Fin 278, inc r i*mass i.val) := by
        exact Finset.sum_le_sum fun r _ => Nat.mul_le_mul_left _ (row r)
      _ = ∑ i : Fin 278, (∑ r : W, weight r*inc r i)*mass i.val := by
        simp only [Finset.mul_sum,Finset.sum_mul,Nat.mul_assoc]
        exact Finset.sum_comm
      _ ≤ ∑ i : Fin 278, capacity*mass i.val := by
        exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (cell i)
      _ = 4200*capacity := by rw [← Finset.mul_sum,total,Nat.mul_comm]
  omega

theorem full_packing_bound {W : Type*} [Fintype W] (weight start step width floor : W → Nat)
    (capacity : Nat) (shape : ∀ r, Profile (width r) (floor r)) (pos : ∀ r, 0<step r)
    (fit : ∀ r, start r+(width r-1)*step r<278)
    (cell : ∀ i : Fin 278, (∑ r : W, weight r*multiplicity (start r) (step r) (width r) i)≤capacity) :
    (∑ r : W, weight r*floor r)≤21*capacity := by
  apply packing_bound weight floor (fun r => multiplicity (start r) (step r) (width r)) capacity _ cell
  intro r
  rw [sum_multiplicity (fit r)]
  exact profile_mass (shape r) (pos r) (fit r)

#print axioms total
#print axioms profile_mass
#print axioms full_packing_bound
end Green17WindowPacking
