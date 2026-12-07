import RegularThirteenWords
import RegularCircleCentroid
import RegularCycleClosure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace Erdos132.RegularThirteenPhysical

open Erdos132.RegularThirteenWords (Row digit orbit151 orbit213 orbit214)
open Erdos132.RegularPathRigidity

def siteIndex (r : Row) (a : ℕ) : Fin 13 := Fin.ofNat 13 (r.original.getD (a%13) 0)
def label (r : Row) (a b : ℕ) : ℕ := digit r.word (siteIndex r a).val (siteIndex r b).val

def separation (r : Row) : Prop :=
  ∀ a b : Fin 13,a≠b → siteIndex r a.val≠siteIndex r b.val
def sameSteps (r : Row) (m : ℕ) : Prop :=
  ∀ a : Fin 13,a.val+1<m → label r (a.val+1) a.val=label r 1 0
def sameRadii (r : Row) (m : ℕ) : Prop :=
  ∀ a : Fin 13,a.val<m → label r a.val 12=label r 0 12

theorem named151 : separation orbit151 ∧ sameSteps orbit151 12 ∧ sameRadii orbit151 12 ∧
    label orbit151 11 0=label orbit151 1 0 := by decide +kernel
theorem named213 : separation orbit213 ∧ sameSteps orbit213 12 ∧ sameRadii orbit213 12 ∧
    label orbit213 6 0=label orbit213 7 0 := by decide +kernel
theorem named214 : separation orbit214 ∧ sameSteps orbit214 13 ∧
    label orbit214 12 0=label orbit214 1 0 := by decide +kernel

def rowTag (r : Row) (i j : Fin 13) : ℕ := if i=j then 8 else digit r.word i.val j.val
def rowTags (r : Row) (i : Fin 13) : List ℕ := List.ofFn (rowTag r i)

theorem row214 (i : Fin 13) : (rowTags orbit214 i).Perm (rowTags orbit214 0) := by
  fin_cases i <;> decide +kernel

def wordRealized (r : Row) (p : Fin 13 → ℂ) (d : ℕ → ℝ) : Prop :=
  ∀ a b : Fin 13,a≠b → ‖p a-p b‖=d (digit r.word a.val b.val)

private theorem nonzero_diff {r : Row} {p : Fin 13 → ℂ} (inj : Function.Injective p)
    (separate : separation r) {a b : ℕ} (ha : a<13) (hb : b<13) (ab : a≠b) :
    p (siteIndex r a)-p (siteIndex r b)≠0 :=
  sub_ne_zero.mpr (inj.ne (separate ⟨a,ha⟩ ⟨b,hb⟩ (fun eq=>ab (congrArg Fin.val eq))))

private theorem distanceAt {r : Row} {p : Fin 13 → ℂ} {d : ℕ → ℝ}
    (w : wordRealized r p d) (separate : separation r)
    {a b : ℕ} (ha : a<13) (hb : b<13) (ab : a≠b) :
    ‖p (siteIndex r a)-p (siteIndex r b)‖=d (label r a b) :=
  w _ _ (separate ⟨a,ha⟩ ⟨b,hb⟩ (fun eq=>ab (congrArg Fin.val eq)))

private theorem pathFacts {r : Row} {p : Fin 13 → ℂ} {d : ℕ → ℝ}
    (inj : Function.Injective p) (w : wordRealized r p d) {m : ℕ} (two : 2≤m) (small : m≤13)
    (sep : separation r) (steps : sameSteps r m) (c : ℂ) :
    (∀ j,j+1<m → ‖(p (siteIndex r (j+1))-c)-(p (siteIndex r j)-c)‖=
      ‖(p (siteIndex r 1)-c)-(p (siteIndex r 0)-c)‖) ∧
    (∀ i j,i<m → j<m → i≠j → p (siteIndex r i)-c≠p (siteIndex r j)-c) := by
  constructor
  · intro j h
    simp only [sub_sub_sub_cancel_right]
    rw [distanceAt w sep (by omega : j+1<13) (by omega : j<13) (by omega),
      distanceAt w sep (by decide : 1<13) (by decide : 0<13) (by decide),
      steps ⟨j,by omega⟩ h]
  · intro i j hi hj diff eq
    exact nonzero_diff inj sep (by omega) (by omega) diff (sub_eq_zero.mpr (add_right_cancel (by simpa only [sub_eq_add_neg] using eq)))

private theorem rimRadii {r : Row} {p : Fin 13 → ℂ} {d : ℕ → ℝ}
    (w : wordRealized r p d) (sep : separation r) (radii : sameRadii r 12) :
    ∀ j<12,‖p (siteIndex r j)-p (siteIndex r 12)‖=‖p (siteIndex r 0)-p (siteIndex r 12)‖ := by
  intro j hj
  rw [distanceAt w sep (by omega : j<13) (by decide : 12<13) (by omega),
    distanceAt w sep (by decide : 0<13) (by decide : 12<13) (by decide),
    radii ⟨j,by omega⟩ hj]

theorem rigid213 (p : Fin 13 ↪ ℂ) (d : ℕ → ℝ) (w : wordRealized orbit213 p d) :
    let r := orbit213
    let c := p (siteIndex r 12)
    ∃ z : ℂ,z^13=1 ∧ z≠1 ∧ ∀ j<12,
      p (siteIndex r j)-c=(p (siteIndex r 0)-c)*z^j := by
  dsimp only
  obtain ⟨sep,steps,radii,pair⟩ := named213
  let c := p (siteIndex orbit213 12)
  let q := fun j => p (siteIndex orbit213 j)-c
  have base : q 0≠0 := nonzero_diff p.injective sep (by decide) (by decide) (by decide)
  obtain ⟨chord,distinct⟩ := pathFacts p.injective w (by decide : 2≤12)
    (by decide : 12≤13) sep steps c
  apply punctured_thirteen q base (rimRadii w sep radii) chord distinct
  change ‖(p (siteIndex orbit213 6)-c)-(p (siteIndex orbit213 0)-c)‖=_
  simp only [q,sub_sub_sub_cancel_right]
  rw [distanceAt w sep (by decide : 6<13) (by decide : 0<13) (by decide),
    distanceAt w sep (by decide : 7<13) (by decide : 0<13) (by decide),pair]

theorem rigid151 (p : Fin 13 ↪ ℂ) (d : ℕ → ℝ) (w : wordRealized orbit151 p d) :
    let r := orbit151
    let c := p (siteIndex r 12)
    ∃ z : ℂ,z^12=1 ∧ ∀ j<12,p (siteIndex r j)-c=(p (siteIndex r 0)-c)*z^j := by
  dsimp only
  obtain ⟨sep,steps,radii,pair⟩ := named151
  let c := p (siteIndex orbit151 12)
  let q := fun j => p (siteIndex orbit151 j)-c
  have base : q 0≠0 := nonzero_diff p.injective sep (by decide) (by decide) (by decide)
  obtain ⟨chord,distinct⟩ := pathFacts p.injective w (by decide : 2≤12)
    (by decide : 12≤13) sep steps c
  apply complete_cycle q (k:=11) (by decide) base (rimRadii w sep radii) chord distinct
  simp only [q,sub_sub_sub_cancel_right]
  rw [distanceAt w sep (by decide : 11<13) (by decide : 0<13) (by decide),
    distanceAt w sep (by decide : 1<13) (by decide : 0<13) (by decide),pair]

private theorem sum_tags (p : Fin 13 → ℂ) (d : ℕ → ℝ) (w : wordRealized orbit214 p d) (i : Fin 13) :
    ∑ j,‖p i-p j‖^2=((rowTags orbit214 i).map (fun c=>if c=8 then 0 else (d c)^2)).sum := by
  rw [rowTags,List.map_ofFn,Fin.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  by_cases eq : i=j
  · subst j
    simp [rowTag]
  · have size : digit orbit214.word i.val j.val<8 := Nat.mod_lt _ (by decide)
    have different := size.ne
    simp [rowTag,eq,different,w i j eq]

theorem rigid214 (p : Fin 13 ↪ ℂ) (d : ℕ → ℝ) (w : wordRealized orbit214 p d) :
    ∃ c a z : ℂ,a≠0 ∧ z^13=1 ∧ ∀ j<13,p (siteIndex orbit214 j)=c+a*z^j := by
  obtain ⟨sep,steps,pair⟩ := named214
  have same (i j : Fin 13) : (rowTags orbit214 i).Perm (rowTags orbit214 j) :=
    (row214 i).trans (row214 j).symm
  have rows (i j : Fin 13) : ∑ b,‖p i-p b‖^2=∑ b,‖p j-p b‖^2 := by
    rw [sum_tags p d w i,sum_tags p d w j]
    exact ((same i j).map _).sum_eq
  obtain ⟨c,rad⟩ := common_circle p (by decide) rows
  let q := fun j => p (siteIndex orbit214 j)-c
  have base : q 0≠0 := by
    intro zero
    have h := rad (siteIndex orbit214 1) (siteIndex orbit214 0)
    change ‖q 1‖=‖q 0‖ at h
    rw [zero,norm_zero,norm_eq_zero] at h
    have eq : p (siteIndex orbit214 1)=p (siteIndex orbit214 0) := (sub_eq_zero.mp h).trans (sub_eq_zero.mp zero).symm
    exact nonzero_diff p.injective sep (by decide) (by decide) (by decide) (sub_eq_zero.mpr eq)
  obtain ⟨chord,distinct⟩ := pathFacts p.injective w (by decide : 2≤13)
    (by decide : 13≤13) sep steps c
  have close : ‖q 12-q 0‖=‖q 1-q 0‖ := by
    simp only [q,sub_sub_sub_cancel_right]
    rw [distanceAt w sep (by decide : 12<13) (by decide : 0<13) (by decide),
      distanceAt w sep (by decide : 1<13) (by decide : 0<13) (by decide),pair]
  obtain ⟨z,root,powers⟩ := complete_cycle q (k:=12) (by decide) base
    (fun j _=>rad (siteIndex orbit214 j) (siteIndex orbit214 0)) chord distinct close
  refine ⟨c,q 0,z,base,root,?_⟩
  intro j hj
  have eq : p (siteIndex orbit214 j)-c=q 0*z^j := powers j hj
  linear_combination eq

end Erdos132.RegularThirteenPhysical
#print axioms Erdos132.RegularThirteenPhysical.rigid151
#print axioms Erdos132.RegularThirteenPhysical.rigid213
#print axioms Erdos132.RegularThirteenPhysical.rigid214
