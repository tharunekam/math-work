import RegularCutComplete
import RayMaskBits
import Transport
import H1Bridge
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace VegaRegularPacking.Physical
open VegaC00Primitive VegaRegularCenter W113Vega13
noncomputable section

abbrev V := Fin 13
abbrev A (i j : V) : Prop := edge i.val j.val = true
abbrev q (i : V) : Nat := capacity i.val
def selected (F : Finset V) (i : V) : Nat := if i ∈ F then q i else 0
def total (F : Finset V) : Nat := ∑ i : V, selected F i
def neighbors (F : Finset V) (i : V) : Nat := ∑ j : V, if A i j then selected F j else 0
def crossing (F : Finset V) : Nat := ∑ i : V, selected F i * (12 - neighbors F i)
def encodes (m : Fin 8192) (F : Finset V) : Prop :=
  ∀ i : V, bit m.val i.val = decide (i ∈ F)

theorem agrees : ∀ i j : V, FlatVega.graph i j ↔ A i j := by decide +kernel
theorem symmetric : Symmetric A := by
  change ∀ i j : V, A i j → A j i
  decide +kernel
theorem loopless : ∀ i : V, ¬ A i i := by decide +kernel

def graph : SimpleGraph V where
  Adj := A
  symm := ⟨symmetric⟩
  loopless := ⟨loopless⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel A)

theorem has_mask (F : Finset V) : ∃ m : Fin 8192, encodes m F :=
  VegaRayPolicies.MaskBits.represents (fun i => decide (i ∈ F))

theorem fin_sum (n : Nat) (f : Nat → Nat) :
    (∑ i : Fin n, f i.val) = tabulateSum n f := by
  induction n with
  | zero => simp [tabulateSum]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin n, f i.val) + f n = tabulateSum n f + f n
    rw [ih]

theorem of_every {f : Nat → Bool} {n : Nat} (h : every n f = true) (i : Fin n) :
    f i.val = true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have h' : both (every n f) (f n) = true := h
    have parts : every n f = true ∧ f n = true := by
      cases ha : every n f <;> cases hb : f n <;> simp_all [both]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with lt | eq
    · exact ih parts.1 ⟨i.val,lt⟩
    · rw [eq]
      exact parts.2

theorem mask_mass {m : Fin 8192} {F : Finset V} (h : encodes m F) :
    mass capacity m.val = total F := by
  unfold mass total
  rw [← fin_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i]
  by_cases hi : i ∈ F <;> simp [selected,choose,hi]

theorem mask_neighbors {m : Fin 8192} {F : Finset V} (h : encodes m F) (i : V) :
    neighborhoodMass m.val i.val = neighbors F i := by
  unfold neighborhoodMass neighbors
  rw [← fin_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [h j]
  by_cases adjacent : edge i.val j.val = true
  · by_cases member : j ∈ F <;>
      simp [A, selected, both, choose, adjacent, member]
  · have absent : edge i.val j.val = false := by
      cases value : edge i.val j.val <;> simp_all
    by_cases member : j ∈ F <;>
      simp [A, selected, both, choose, absent, member]

theorem mask_crossing {m : Fin 8192} {F : Finset V} (h : encodes m F) :
    cutValue m.val = crossing F := by
  unfold cutValue crossing
  rw [← fin_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i,mask_neighbors h i]
  by_cases hi : i ∈ F <;> simp [selected,choose,hi]

theorem all_neighbors : ∀ i : V, neighbors Finset.univ i = 12 := by decide +kernel

theorem neighbors_le (F : Finset V) (i : V) : neighbors F i ≤ 12 := by
  rw [← all_neighbors i]
  apply Finset.sum_le_sum
  intro j _
  by_cases a : A i j <;> by_cases f : j ∈ F <;> simp [selected,a,f]

theorem listed_information {m : Nat} (hm : m ∈ cutMasks) :
    (mass capacity m = 17 ∧ ∀ i : V, bit m i.val = false → 16 ≤ 2*neighborhoodMass m i.val) ∨
    (mass capacity m = 18 ∧ ∀ i : V, bit m i.val = true → 2*neighborhoodMass m i.val ≤ 8) := by
  have hr := List.all_eq_true.mp all_restoring_slopes m hm
  cases h : Nat.beq (mass capacity m) 17 with
  | true =>
    left
    refine ⟨Nat.eq_of_beq_eq_true h,?_⟩
    have all : every 13 (fun i => either (bit m i) (Nat.ble 16 (Nat.mul 2 (neighborhoodMass m i)))) = true := by
      simpa [allRestoring,h] using hr
    intro i out
    have z := of_every all i
    have cmp : Nat.ble 16 (Nat.mul 2 (neighborhoodMass m i.val)) = true := by
      simpa only [out, either] using z
    change 16 ≤ Nat.mul 2 (neighborhoodMass m i.val)
    exact Nat.le_of_ble_eq_true cmp
  | false =>
    right
    have v : both (Nat.beq (mass capacity m) 18)
        (every 13 (fun i => either (no (bit m i)) (Nat.ble (Nat.mul 2 (neighborhoodMass m i)) 8))) = true := by
      simpa [allRestoring,h] using hr
    have split {a b : Bool} (z : both a b = true) : a = true ∧ b = true := by
      cases a <;> cases b <;> simp_all [both]
    obtain ⟨a,b⟩ := split v
    refine ⟨Nat.eq_of_beq_eq_true a,?_⟩
    intro i inside
    have z := of_every b i
    have cmp : Nat.ble (Nat.mul 2 (neighborhoodMass m i.val)) 8 = true := by
      simpa only [inside, no, either] using z
    change Nat.mul 2 (neighborhoodMass m i.val) ≤ 8
    exact Nat.le_of_ble_eq_true cmp

theorem cut_cases (F : Finset V) :
    crossing F ≤ 166 ∨
    (crossing F = 168 ∧
      ((total F = 17 ∧ ∀ i : V, i ∉ F → 16 ≤ 2*neighbors F i) ∨
       (total F = 18 ∧ ∀ i : V, i ∈ F → 2*neighbors F i ≤ 8))) := by
  obtain ⟨m,hm⟩ := has_mask F
  rcases Census.bound_or_listed m.val m.isLt with small | listed
  · exact Or.inl ((mask_crossing hm) ▸ small)
  right
  have value := Nat.eq_of_beq_eq_true (List.all_eq_true.mp extremal_values m.val listed)
  refine ⟨(mask_crossing hm).symm.trans value,?_⟩
  rcases listed_information listed with ⟨mass17,lo⟩ | ⟨mass18,hi⟩
  · left
    refine ⟨(mask_mass hm).symm.trans mass17,?_⟩
    intro i absent
    rw [← mask_neighbors hm i]
    exact lo i (by simp [hm i,absent])
  · right
    refine ⟨(mask_mass hm).symm.trans mass18,?_⟩
    intro i present
    rw [← mask_neighbors hm i]
    exact hi i (by simp [hm i,present])

end
end VegaRegularPacking.Physical
#print axioms VegaRegularPacking.Physical.cut_cases
