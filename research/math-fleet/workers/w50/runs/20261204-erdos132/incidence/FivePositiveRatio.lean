import PlanarGram
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Erdos132.FivePositiveRatio
open Erdos132.PlanarGram Matrix

noncomputable def abscissa (r : ℝ) := (1-r)/2
noncomputable def height (r : ℝ) := Real.sqrt (r-(abscissa r)^2)

noncomputable def site (r : ℝ) : Fin 5→Plane := ![
  !₂[(0:ℝ),0],!₂[(-1:ℝ),0],!₂[(1:ℝ),0],
  !₂[abscissa r,height r],!₂[-abscissa r,-height r]]

def base : Fin 5→Fin 5→ℕ := ![![0,1,1,0,0],![1,0,4,2,0],![1,4,0,0,2],![0,2,0,0,0],![0,0,2,0,0]]
def coefficient : Fin 5→Fin 5→ℕ := ![![0,0,0,1,1],![0,0,0,0,2],![0,0,0,2,0],![1,0,2,0,4],![1,2,0,4,0]]

theorem coordinates (r : ℝ) (low : 1<r) (high : r<2) :
    (abscissa r)^2+(height r)^2=r ∧ 2*abscissa r=1-r := by
  have a : -1<abscissa r := by unfold abscissa; linarith only [high]
  have b : abscissa r<1 := by unfold abscissa; linarith only [low]
  have sq : (abscissa r)^2<1 := by nlinarith only [mul_pos (sub_pos.mpr b) (show 0<1+abscissa r by linarith only [a])]
  have pos : 0<r-(abscissa r)^2 := by linarith only [low,sq]
  constructor
  · unfold height
    rw [Real.sq_sqrt pos.le]
    ring
  · unfold abscissa
    ring

theorem squared (r : ℝ) (low : 1<r) (high : r<2) (i j : Fin 5) :
    sqDist (site r i) (site r j)=(base i j:ℝ)+r*(coefficient i j:ℝ) := by
  obtain ⟨length,dot⟩ := coordinates r low high
  rw [sqDist_coords]
  fin_cases i <;> fin_cases j
  · change ((0 : ℝ)-(0))^2+((0 : ℝ)-(0))^2=0+r*0
    nlinarith only [length,dot]
  · change ((0 : ℝ)-(-1))^2+((0 : ℝ)-(0))^2=1+r*0
    nlinarith only [length,dot]
  · change ((0 : ℝ)-(1))^2+((0 : ℝ)-(0))^2=1+r*0
    nlinarith only [length,dot]
  · change ((0 : ℝ)-(abscissa r))^2+((0 : ℝ)-(height r))^2=0+r*1
    nlinarith only [length,dot]
  · change ((0 : ℝ)-(-abscissa r))^2+((0 : ℝ)-(-height r))^2=0+r*1
    nlinarith only [length,dot]
  · change ((-1 : ℝ)-(0))^2+((0 : ℝ)-(0))^2=1+r*0
    nlinarith only [length,dot]
  · change ((-1 : ℝ)-(-1))^2+((0 : ℝ)-(0))^2=0+r*0
    nlinarith only [length,dot]
  · change ((-1 : ℝ)-(1))^2+((0 : ℝ)-(0))^2=4+r*0
    nlinarith only [length,dot]
  · change ((-1 : ℝ)-(abscissa r))^2+((0 : ℝ)-(height r))^2=2+r*0
    nlinarith only [length,dot]
  · change ((-1 : ℝ)-(-abscissa r))^2+((0 : ℝ)-(-height r))^2=0+r*2
    nlinarith only [length,dot]
  · change ((1 : ℝ)-(0))^2+((0 : ℝ)-(0))^2=1+r*0
    nlinarith only [length,dot]
  · change ((1 : ℝ)-(-1))^2+((0 : ℝ)-(0))^2=4+r*0
    nlinarith only [length,dot]
  · change ((1 : ℝ)-(1))^2+((0 : ℝ)-(0))^2=0+r*0
    nlinarith only [length,dot]
  · change ((1 : ℝ)-(abscissa r))^2+((0 : ℝ)-(height r))^2=0+r*2
    nlinarith only [length,dot]
  · change ((1 : ℝ)-(-abscissa r))^2+((0 : ℝ)-(-height r))^2=2+r*0
    nlinarith only [length,dot]
  · change ((abscissa r : ℝ)-(0))^2+((height r : ℝ)-(0))^2=0+r*1
    nlinarith only [length,dot]
  · change ((abscissa r : ℝ)-(-1))^2+((height r : ℝ)-(0))^2=2+r*0
    nlinarith only [length,dot]
  · change ((abscissa r : ℝ)-(1))^2+((height r : ℝ)-(0))^2=0+r*2
    nlinarith only [length,dot]
  · change ((abscissa r : ℝ)-(abscissa r))^2+((height r : ℝ)-(height r))^2=0+r*0
    nlinarith only [length,dot]
  · change ((abscissa r : ℝ)-(-abscissa r))^2+((height r : ℝ)-(-height r))^2=0+r*4
    nlinarith only [length,dot]
  · change ((-abscissa r : ℝ)-(0))^2+((-height r : ℝ)-(0))^2=0+r*1
    nlinarith only [length,dot]
  · change ((-abscissa r : ℝ)-(-1))^2+((-height r : ℝ)-(0))^2=0+r*2
    nlinarith only [length,dot]
  · change ((-abscissa r : ℝ)-(1))^2+((-height r : ℝ)-(0))^2=2+r*0
    nlinarith only [length,dot]
  · change ((-abscissa r : ℝ)-(abscissa r))^2+((-height r : ℝ)-(height r))^2=0+r*4
    nlinarith only [length,dot]
  · change ((-abscissa r : ℝ)-(-abscissa r))^2+((-height r : ℝ)-(-height r))^2=0+r*0
    nlinarith only [length,dot]

theorem injective (r : ℝ) (low : 1<r) (high : r<2) : Function.Injective (site r) := by
  intro i j eq
  by_contra not_same
  have graph : ∀a b : Fin 5,a≠b→0<base a b ∨ 0<coefficient a b := by decide
  have rp : 0<r := by linarith only [low]
  have pos : 0<(base i j:ℝ)+r*(coefficient i j:ℝ) := by
    rcases graph i j not_same with h|h
    · have : 0<(base i j:ℝ) := by exact_mod_cast h
      positivity
    · have : 0<(coefficient i j:ℝ) := by exact_mod_cast h
      have rp : 0<r := by linarith only [low]
      positivity
  have zero := squared r low high i j
  rw [eq] at zero
  simp [sqDist] at zero
  linarith only [zero,pos]

/-- The six-site algebraic restriction is sharp even for multipliers of
unbounded algebraic degree and for transcendental multipliers. With five
sites every chosen positive ratio x outside an arbitrary real subfield
occurs, after rescaling it by a positive rational in that subfield. -/
theorem every_ratio (K : Subfield ℝ) (x : ℝ) (positive : 0<x) (foreign : x∉K) :
    ∃(r : ℝ) (P : Fin 5→Plane),1<r ∧ r<2 ∧ r∉K ∧ r/x∈K ∧ Function.Injective P ∧
      (∀i j,sqDist (P i) (P j)=(base i j:ℝ)+r*(coefficient i j:ℝ)) ∧
      (∀i j,sqDist (P i) (P j)∈K ∨ sqDist (P i) (P j)/x∈K) ∧
      sqDist (P 0) (P 1)∈K ∧ sqDist (P 0) (P 3)∉K := by
  have interval : (1:ℝ)/x<2/x := (div_lt_div_iff_of_pos_right positive).mpr (by norm_num)
  obtain ⟨q,l,u⟩ := exists_rat_btwn interval
  let r := (q:ℝ)*x
  have low : 1<r := (div_lt_iff₀ positive).mp l
  have high : r<2 := (lt_div_iff₀ positive).mp u
  have qn : (q:ℝ)≠0 := (lt_trans (div_pos (by norm_num) positive) l).ne'
  have inK : (q:ℝ)∈K := K.ratCast_mem q
  have away : r∉K := by
    intro mem
    have val := K.div_mem mem inK
    have cancel : r/(q:ℝ)=x := by dsimp [r]; field_simp [qn] <;> ring
    exact foreign (cancel ▸ val)
  have quotient : r/x=(q:ℝ) := by dsimp [r]; field_simp [positive.ne'] <;> ring
  refine ⟨r,site r,low,high,away,quotient.symm ▸ inK,injective r low high,squared r low high,?_,?_,?_⟩
  · intro i j
    have table : ∀i j : Fin 5,base i j=0 ∨ coefficient i j=0 := by decide
    rw [squared r low high]
    rcases table i j with b|c
    · right
      have cancel : ((0:ℝ)+r*(coefficient i j:ℝ))/x=(q:ℝ)*(coefficient i j:ℝ) := by
        dsimp [r]
        field_simp [positive.ne'] <;> ring
      rw [b,Nat.cast_zero,cancel]
      exact K.mul_mem inK (K.natCast_mem (coefficient i j))
    · left
      simpa [c] using K.natCast_mem (base i j)
  · rw [squared r low high]
    change (1:ℝ)+r*0∈K
    simpa using K.one_mem
  · rw [squared r low high]
    change (0:ℝ)+r*1∉K
    simpa using away

/-- The five-point example itself has a continuous family of positive
realisations, even when no second positive field conjugate exists. -/
theorem flexible (r s : ℝ) (ra : 1<r) (rb : r<2) (sa : 1<s) (sb : s<2) (i j : Fin 5) :
    sqDist (site s i) (site s j)=if coefficient i j≠0 then
      (s/r)*sqDist (site r i) (site r j) else sqDist (site r i) (site r j) := by
  have rn : r≠0 := by linarith only [ra]
  rw [squared s sa sb,squared r ra rb]
  by_cases z : coefficient i j=0
  · simp [z]
  · have disjoint : ∀a b : Fin 5,base a b=0 ∨ coefficient a b=0 := by decide
    have zero := (disjoint i j).resolve_right z
    simp only [z,not_false_eq_true,if_true,zero,Nat.cast_zero,zero_add]
    field_simp [rn] <;> ring

end Erdos132.FivePositiveRatio
#print axioms Erdos132.FivePositiveRatio.coordinates
#print axioms Erdos132.FivePositiveRatio.squared
#print axioms Erdos132.FivePositiveRatio.injective
#print axioms Erdos132.FivePositiveRatio.every_ratio
#print axioms Erdos132.FivePositiveRatio.flexible
