import Mathlib.Data.List.Sort
import ThirteenExtremalSpectra00
import ThirteenExtremalSpectra01
import ThirteenExtremalSpectra02
import ThirteenExtremalSpectra03
import ThirteenExtremalSpectra04
import ThirteenExtremalSpectra05
import ThirteenExtremalSpectra06

namespace Erdos132.ThirteenExtremalRigidity
open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes key Agrees)

def groups : List (List (ℕ × List ℕ)) := [
  Erdos132.ThirteenExtremalSpectra00.profiles,
  Erdos132.ThirteenExtremalSpectra01.profiles,
  Erdos132.ThirteenExtremalSpectra02.profiles,
  Erdos132.ThirteenExtremalSpectra03.profiles,
  Erdos132.ThirteenExtremalSpectra04.profiles,
  Erdos132.ThirteenExtremalSpectra05.profiles,
  Erdos132.ThirteenExtremalSpectra06.profiles]

def profiles : List (ℕ × List ℕ) := groups.flatten

/-- The list contains the 69 representatives with exactly three rare
colours, with a positive scale denominator and a realized anchor colour. -/
def Admissible (r : ℕ × List ℕ) : Prop :=
  0<r.2.getD 0 0 ∧
    (r.2.mergeSort=[1,3,4,7,9,12] ∨ r.2.mergeSort=[1,3,4,7,9,12,13]) ∧
    ∃ i j : Vertex, i≠j ∧ key r.1 i j=0

instance (r : ℕ × List ℕ) : Decidable (Admissible r) := by unfold Admissible; infer_instance

set_option maxRecDepth 25000
set_option maxHeartbeats 4000000

theorem table : profiles.length=69 ∧ profiles.all (fun r => decide (Admissible r))=true := by
  have finite : profiles.length=69 ∧ profiles.all (fun r => decide
      (0 < r.2.getD 0 0 ∧ (r.2.mergeSort=[1,3,4,7,9,12] ∨ r.2.mergeSort=[1,3,4,7,9,12,13]) ∧
        key r.1 0 1 = 0)) = true := by
    have sort (xs : List ℕ) : xs.mergeSort = xs.insertionSort (· ≤ ·) :=
      List.mergeSort_eq_insertionSort (· ≤ ·) xs
    simp only [sort]
    decide +kernel
  refine ⟨finite.1,List.all_eq_true.mpr ?_⟩
  intro r hr
  obtain ⟨pos,sorted,first⟩ := of_decide_eq_true (List.all_eq_true.mp finite.2 r hr)
  exact decide_eq_true ⟨pos,sorted,0,1,by decide,first⟩

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  obtain ⟨group,listed,inside⟩ := List.mem_flatten.mp mem
  simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Erdos132.ThirteenExtremalSpectra00.calibrated inside f v real
  · exact Erdos132.ThirteenExtremalSpectra01.calibrated inside f v real
  · exact Erdos132.ThirteenExtremalSpectra02.calibrated inside f v real
  · exact Erdos132.ThirteenExtremalSpectra03.calibrated inside f v real
  · exact Erdos132.ThirteenExtremalSpectra04.calibrated inside f v real
  · exact Erdos132.ThirteenExtremalSpectra05.calibrated inside f v real
  · exact Erdos132.ThirteenExtremalSpectra06.calibrated inside f v real

/-- Every physical realization has a positive common scale. Its squared
lengths by octal label are precisely that scale times the recorded integers. -/
theorem scaled_palette {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) :
    (r.2.mergeSort=[1,3,4,7,9,12] ∨ r.2.mergeSort=[1,3,4,7,9,12,13]) ∧
    ∃ scale : ℝ, 0<scale ∧ ∀ i : Fin r.2.length, v i.val=scale*(r.2.getD i.val 0 : ℝ) := by
  have cert : Admissible r := of_decide_eq_true (List.all_eq_true.mp table.2 r mem)
  obtain ⟨den,signature,i,j,ne,first⟩ := cert
  have measured := real i j
  rw [first] at measured
  have positive : 0<v 0 := by
    rw [←measured]
    exact sq_pos_of_pos (dist_pos.mpr (fun eq => ne (f.injective eq)))
  let denom : ℝ := r.2.getD 0 0
  have denpos : 0<denom := by
    dsimp [denom]
    exact_mod_cast den
  refine ⟨signature,v 0/denom,div_pos positive denpos,?_⟩
  intro n
  have eq := calibrated mem f v real n
  change denom*v n.val=(r.2.getD n.val 0 : ℝ)*v 0 at eq
  calc
    v n.val = (v 0*(r.2.getD n.val 0 : ℝ))/denom := by
      apply (eq_div_iff denpos.ne').mpr
      calc
        v n.val*denom=denom*v n.val := mul_comm _ _
        _=(r.2.getD n.val 0 : ℝ)*v 0 := eq
        _=v 0*(r.2.getD n.val 0 : ℝ) := mul_comm _ _
    _=(v 0/denom)*(r.2.getD n.val 0 : ℝ) := by ring

end Erdos132.ThirteenExtremalRigidity
#print axioms Erdos132.ThirteenExtremalRigidity.table
#print axioms Erdos132.ThirteenExtremalRigidity.calibrated
#print axioms Erdos132.ThirteenExtremalRigidity.scaled_palette
