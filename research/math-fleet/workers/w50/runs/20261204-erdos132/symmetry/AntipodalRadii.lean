import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Erdos132.AntipodalRadii

open Finset
open scoped Classical

/-- If two points at unequal squared radii r < s are paired with both signs,
the squared radii giving the two antipodal lengths are strictly below s.
The parallelogram identity gives 2*(u+v)=r+s. -/
def Descends (T : Finset ℝ) : Prop :=
  ∀ r ∈ T, ∀ s ∈ T, r < s →
    ∃ u ∈ T, ∃ v ∈ T, u < s ∧ v < s ∧ 2*(u+v) = r+s

/-- A finite positive radial spectrum satisfying midpoint descent contains
only its smallest value and three times that value. -/
theorem two_levels (T : Finset ℝ) (positive : ∀ s ∈ T, 0 < s)
    (step : Descends T) (nonempty : T.Nonempty) :
    ∃ a ∈ T, 0 < a ∧ ∀ x ∈ T, x = a ∨ x = 3*a := by
  classical
  obtain ⟨a,ha,least⟩ := T.exists_min_image id nonempty
  have amin (x : ℝ) (hx : x ∈ T) : a ≤ x := least x hx
  refine ⟨a,ha,positive a ha,?_⟩
  let U := T.erase a
  rcases U.eq_empty_or_nonempty with empty | non
  · intro x hx
    left
    by_contra ne
    have mem : x ∈ U := mem_erase.mpr ⟨ne,hx⟩
    rw [empty] at mem
    exact notMem_empty x mem
  obtain ⟨b,hb,bmin⟩ := U.exists_min_image id non
  obtain ⟨bne,bt⟩ := mem_erase.mp hb
  have ab : a < b := lt_of_le_of_ne (amin b bt) bne.symm
  have below_b {x : ℝ} (hx : x ∈ T) (small : x < b) : x = a := by
    by_contra ne
    have lower : b ≤ x := bmin x (mem_erase.mpr ⟨ne,hx⟩)
    exact (not_lt_of_ge lower) small
  obtain ⟨u,hu,v,hv,ub,vb,eq⟩ := step a ha b bt ab
  rw [below_b hu ub,below_b hv vb] at eq
  have ratio : b = 3*a := by linarith only [eq]
  intro x hx
  by_contra! different
  let V := U.erase b
  have inV : x ∈ V := mem_erase.mpr ⟨fun h => different.2 (h.trans ratio),
    mem_erase.mpr ⟨different.1,hx⟩⟩
  obtain ⟨c,hc,cmin⟩ := V.exists_min_image id ⟨x,inV⟩
  obtain ⟨cne,cu⟩ := mem_erase.mp hc
  have ct := (mem_erase.mp cu).2
  have bc : b < c := lt_of_le_of_ne (show b ≤ c from bmin c cu) cne.symm
  have below_c {z : ℝ} (hz : z ∈ T) (small : z < c) : z = a ∨ z = b := by
    by_cases za : z = a
    · exact Or.inl za
    by_cases zb : z = b
    · exact Or.inr zb
    have lower : c ≤ z := cmin z (mem_erase.mpr ⟨zb,mem_erase.mpr ⟨za,hz⟩⟩)
    exact ((not_lt_of_ge lower) small).elim
  obtain ⟨p,hp,q,hq,pc,qc,pe⟩ := step a ha c ct (ab.trans bc)
  obtain ⟨s,hs,t,ht,sc,tc,se⟩ := step b bt c ct bc
  have pa := positive a ha
  rcases below_c hp pc with h|h <;> rcases below_c hq qc with i|i <;>
    rcases below_c hs sc with j|j <;> rcases below_c ht tc with k|k <;>
    linarith only [h,i,j,k,pe,se,pa,ratio]

end Erdos132.AntipodalRadii

#print axioms Erdos132.AntipodalRadii.two_levels
