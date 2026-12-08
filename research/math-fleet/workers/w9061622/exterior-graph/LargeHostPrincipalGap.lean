module

public import GraphExteriorSquare
public import LargeQuotientExterior
import all FiniteRankCertificate
import all LowRankEighteen

@[expose] public section

namespace Erdos552.ExteriorGraph

open QuotientSpectrum

variable {p s q : Nat}

private theorem sufficient_margin (F : Family p s q) (hp : 0<p) (t : Nat) (st : s≤t) (four : 4≤t)
    (margin : (t-4)*(q+4)<4*(q*q+q+1)) :
    q+4<4*p-(q*q+q+1) := by
  let h := q*q+q+1
  let l := 4*p-h
  have pos := principal_positive F hp
  have decomp : h+l=4*p := by dsimp [h,l]; omega
  have cauchy := principal_mass_cauchy F hp
  have total : 16*p≤t*l := Nat.le_trans cauchy (Nat.mul_le_mul_right l st)
  have id : 4*h+4*l=16*p := by rw [←Nat.mul_add,decomp]; omega
  have reduce : (t-4)*l+4*l=t*l := by rw [←Nat.add_mul,Nat.sub_add_cancel four]
  apply Classical.byContradiction
  intro no
  have small : l≤q+4 := Nat.le_of_not_gt no
  have cap := Nat.mul_le_mul_left (t-4) small
  change (t-4)*(q+4)<4*h at margin
  omega

private theorem finite_margin : ∀ k : Fin 26,
    ((bounds (indexQ k)).exterior-4)*(indexQ k+4)<4*(indexQ k*indexQ k+indexQ k+1) := by decide

/-- The centered Gram bound is strictly below its principal eigenvalue
for every actual nonempty even quotient of degree at least eighteen. -/
theorem large_host_principal_gap (F : Family p s q) (hp : 0<p) (even : q%2=0) (large : 18≤q) :
    q+4<4*p-(q*q+q+1) := by
  have ext := graph_exterior_bound F hp even
  by_cases top : 72≤q
  · let t := 5*(q/2)
    have st : s≤t := large_exterior_bound q s top even ext.1 ext.2
    have size : 4≤t := by dsimp [t]; omega
    apply sufficient_margin F hp t st size
    have base : 5*q*(q+4)<8*(q*q+q+1) := by
      obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 4≤q by omega)
      rw [hv]
      have id : 5*(4+v)*(4+v+4)+(3*v*v+12*v+8)=8*((4+v)*(4+v)+(4+v)+1) := by grind only
      omega
    have small : 2*(t-4)≤5*q := by dsimp [t]; omega
    have cover := Nat.mul_le_mul_right (q+4) small
    rw [Nat.mul_assoc] at cover
    omega
  by_cases low : q=18
  · subst q
    have pos := principal_positive F hp
    have many : 86≤p := by omega
    let i : Fin 118 := ⟨s,by have := ext.1; omega⟩
    have cap : s≤64 := exterior_at_86 i (lowerPairs 86 p s many (graph_exterior_pair_bound F hp))
    exact sufficient_margin F hp 64 cap (by decide) (by decide)
  · let k : Fin 26 := ⟨(q-20)/2,by omega⟩
    have val : indexQ k=q := by change 20+2*((q-20)/2)=q; omega
    have facts := row_data k
    let i : Fin 430 := ⟨s,by have := ext.1; rw [val] at facts; omega⟩
    have cap := exterior_table k i
    have m := finite_margin k
    rw [val] at facts cap m
    exact sufficient_margin F hp _ (cap ext) (by omega) m

#print axioms large_host_principal_gap

end Erdos552.ExteriorGraph
