/- SPDX-License-Identifier: Apache-2.0
The raw root has r marked children, whereas an interior Architect digit r
means r+1 marked children. The residual is computed from the genuine
positive physical table after its first marked leaf is consumed.
-/
import W19FrontierWeight
import W19PhysicalRecordTable
namespace W19RootFrontierWeight
open Ordinal Set W19FrontierWeight W19PhysicalRecordTable W19CursorTransfer W19ControlShape
  W19MarkedCuts W19ShapeCodec
noncomputable section

def initialPositive (k : ℕ) := batch 2 (k+1)++List.replicate k 2

def initial : ℕ → Option Frontier
  | 0 => none
  | k+1 => some (initialPositive k)

/-- All remaining leaves of the first block precede the remaining blocks
of the first group, which precede the remaining outer groups. -/
def afterFirst : Table → Option Frontier
  | ((a+1)::bs)::gs => some (List.replicate a 0 ++ List.replicate bs.length 1 ++
      List.replicate gs.length 2)
  | _ => none

theorem initial_zero : initial 0=none := rfl
theorem initial_one : initial 1=some [0,1] := rfl

theorem initial_weight (k : ℕ) :
    weight (initialPositive k)=unitWeight 2*(k : Ordinal) +
      (ω : Ordinal)*(k+1 : ℕ)+(k+1 : ℕ) := by
  rw [initialPositive,weight_append,weight_replicate,batch_weight,batch_weight]
  simp [batch,weight,unitWeight,add_assoc]

theorem first_three {t : Table} (hp : Positive t) {u v w : ℕ} {ds : List ℕ}
    (eq : digits t=u::v::w::ds) :
    ∃ k,u=k+1 ∧ afterFirst t=some (List.replicate w 0++List.replicate v 1++List.replicate k 2) := by
  cases t with
  | nil => simp [digits] at eq
  | cons g gs =>
    obtain ⟨nonempty,positive⟩ := hp g List.mem_cons_self
    cases g with
    | nil => contradiction
    | cons b bs =>
      cases b with
      | zero => exact (Nat.lt_irrefl 0 (positive _ List.mem_cons_self)).elim
      | succ b =>
        simp only [digits,List.length_cons,List.flatMap_cons,List.map_cons,
          List.cons_append,List.cons.injEq,Nat.add_sub_cancel] at eq
        exact ⟨gs.length,eq.1.symm,by rw [←eq.2.1,←eq.2.2.1]; rfl⟩

theorem empty_digits {t : Table} {ds : List ℕ} (eq : digits t=0::ds) :
    t=[] ∧ ds=[] ∧ afterFirst t=none := by
  cases t with
  | nil => simp [digits] at eq; exact ⟨rfl,eq,rfl⟩
  | cons a t => simp [digits] at eq

theorem equal_digits {t : Table} (hp : Positive t) {r : ℕ} {ds : List ℕ}
    (eq : digits t=r::r::r::ds) : afterFirst t=initial r := by
  obtain ⟨k,rfl,h⟩ := first_three hp eq
  exact h

/-- This is a statement about an actual increasing root read. Its first
three Architect digits are used verbatim; the rest of the table is free. -/
theorem actual_root {s : List Event} {x : Value 3} (hr : Reads (root 2) s x)
    (hs : (0::s.filterMap Event.number).Pairwise (·<·)) :
    ∃ t : Table, Positive t ∧ s.filterMap countEvent=digits t ∧ s.count .cut=leafCount t ∧
      (∀ ds,s.filterMap countEvent=0::ds → s.count .cut=0 ∧ afterFirst t=none) ∧
      (∀ r ds,s.filterMap countEvent=r::r::r::ds → afterFirst t=initial r) := by
  obtain ⟨t,p,hd,count⟩ := W19PhysicalRecordTable.actual hr hs
  refine ⟨t,p,hd,count,?_,fun _ _ eq => equal_digits p (hd.symm.trans eq)⟩
  intro ds eq
  obtain ⟨rfl,_,none'⟩ := empty_digits (hd.symm.trans eq)
  exact ⟨count,none'⟩

theorem initial_lt (k : ℕ) : weight (initialPositive k)<unitWeight 3 := by
  rw [initialPositive,weight_append,weight_replicate]
  calc unitWeight 2*(k : Ordinal)+weight (batch 2 (k+1))
      < unitWeight 2*(k : Ordinal)+unitWeight 2 :=
        (isNormal_add_right _).strictMono (batch_lt 2 (k+1))
    _ = unitWeight 2*((k : Ordinal)+1) := (mul_add_one _ _).symm
    _ < unitWeight 2*ω := mul_lt_mul_of_pos_left
      (by simpa only [Nat.cast_succ] using natCast_lt_omega0 (k+1)) (pow_pos omega0_pos _)
    _ = unitWeight 3 := (pow_succ _ 2).symm

theorem initial_leading (k : ℕ) : unitWeight 2*(k : Ordinal)≤weight (initialPositive k) := by
  rw [initialPositive,weight_append,weight_replicate]
  exact le_self_add

theorem initial_cofinal : IsLUB (Set.range (fun k : ℕ => weight (initialPositive k))) (unitWeight 3) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨k,rfl⟩
    exact (initial_lt k).le
  · intro b ub
    change unitWeight 2*ω≤b
    apply (isNormal_mul_right (pow_pos omega0_pos 2)).le_iff_forall_le isSuccLimit_omega0 |>.mpr
    intro x hx
    obtain ⟨k,rfl⟩ := lt_omega0.mp hx
    exact (initial_leading k).trans (ub (Set.mem_range_self k))

theorem root_cone (A : Ordinal.{0})
    (stages : ∀ k : ℕ,∃ r≥k,coneBound (initialPositive r)≤A) :
    (ω : Ordinal.{0})^(unitWeight 3)≤A := by
  change (ω : Ordinal.{0})^(unitWeight 2*ω)≤A
  apply ((isNormal_opow one_lt_omega0).comp (isNormal_mul_right (pow_pos omega0_pos 2))).le_iff_forall_le
    isSuccLimit_omega0 |>.mpr
  intro x hx
  obtain ⟨k,rfl⟩ := lt_omega0.mp hx
  obtain ⟨r,hr,cap⟩ := stages k
  apply le_trans _ cap
  apply opow_le_opow_right omega0_pos
  exact ((isNormal_mul_right (pow_pos omega0_pos 2)).monotone (Nat.cast_le.mpr hr)).trans (initial_leading r)

end
end W19RootFrontierWeight
