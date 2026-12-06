import Mathlib.Data.List.Sort
import ThirteenExtremalSpectra00
import ThirteenExtremalSpectra01
import ThirteenExtremalSpectra02
import ThirteenExtremalSpectra03
import ThirteenExtremalSpectra04
import ThirteenExtremalSpectra05
import ThirteenExtremalSpectra06
import ThirteenRigidSpectra00
import ThirteenRigidSpectra01
import ThirteenRigidSpectra02
import ThirteenRigidSpectra03
import ThirteenRigidSpectra04
import ThirteenRigidSpectra05
import ThirteenRigidSpectra06
import ThirteenRigidSpectra07
import ThirteenRigidSpectra08
import ThirteenRigidSpectra09
import ThirteenRigidSpectra10
import ThirteenRigidSpectra11
import ThirteenRigidSpectra12
import ThirteenRigidSpectra13
import ThirteenRigidSpectra14
import ThirteenRigidSpectra15
import ThirteenRigidSpectra16
import ThirteenRigidSpectra17
import ThirteenRigidSpectra18
import ThirteenRigidSpectra19
import ThirteenRigidSpectra20
import ThirteenRigidSpectra21
import ThirteenRigidSpectra22
import ThirteenRigidSpectra23
import ThirteenRigidSpectra24
import ThirteenRigidSpectra25
import ThirteenOrbitRepresentatives

namespace Erdos132.ThirteenFullRigidity
open Erdos132.ThirteenCuts (Vertex)
open Erdos132.ThirteenWordOrbit (representative)
open Erdos132.RhombusPolarization (Agrees Plane Realizes key)

set_option maxRecDepth 75000
set_option maxHeartbeats 30000000

def groups : List (List (ℕ × List ℕ)) := [
  Erdos132.ThirteenExtremalSpectra00.profiles,
  Erdos132.ThirteenExtremalSpectra01.profiles,
  Erdos132.ThirteenExtremalSpectra02.profiles,
  Erdos132.ThirteenExtremalSpectra03.profiles,
  Erdos132.ThirteenExtremalSpectra04.profiles,
  Erdos132.ThirteenExtremalSpectra05.profiles,
  Erdos132.ThirteenExtremalSpectra06.profiles,
  Erdos132.ThirteenRigidSpectra00.profiles,
  Erdos132.ThirteenRigidSpectra01.profiles,
  Erdos132.ThirteenRigidSpectra02.profiles,
  Erdos132.ThirteenRigidSpectra03.profiles,
  Erdos132.ThirteenRigidSpectra04.profiles,
  Erdos132.ThirteenRigidSpectra05.profiles,
  Erdos132.ThirteenRigidSpectra06.profiles,
  Erdos132.ThirteenRigidSpectra07.profiles,
  Erdos132.ThirteenRigidSpectra08.profiles,
  Erdos132.ThirteenRigidSpectra09.profiles,
  Erdos132.ThirteenRigidSpectra10.profiles,
  Erdos132.ThirteenRigidSpectra11.profiles,
  Erdos132.ThirteenRigidSpectra12.profiles,
  Erdos132.ThirteenRigidSpectra13.profiles,
  Erdos132.ThirteenRigidSpectra14.profiles,
  Erdos132.ThirteenRigidSpectra15.profiles,
  Erdos132.ThirteenRigidSpectra16.profiles,
  Erdos132.ThirteenRigidSpectra17.profiles,
  Erdos132.ThirteenRigidSpectra18.profiles,
  Erdos132.ThirteenRigidSpectra19.profiles,
  Erdos132.ThirteenRigidSpectra20.profiles,
  Erdos132.ThirteenRigidSpectra21.profiles,
  Erdos132.ThirteenRigidSpectra22.profiles,
  Erdos132.ThirteenRigidSpectra23.profiles,
  Erdos132.ThirteenRigidSpectra24.profiles,
  Erdos132.ThirteenRigidSpectra25.profiles]
def profiles : List (ℕ × List ℕ) := groups.flatten

theorem table_size : profiles.length=321 ∧ (profiles.map Prod.fst).Nodup := by decide +kernel

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  obtain ⟨g,listed,inside⟩ := List.mem_flatten.mp mem
  simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Erdos132.ThirteenExtremalSpectra00.calibrated inside f v real
  · exact Erdos132.ThirteenExtremalSpectra01.calibrated inside f v real
  · exact Erdos132.ThirteenExtremalSpectra02.calibrated inside f v real
  · exact Erdos132.ThirteenExtremalSpectra03.calibrated inside f v real
  · exact Erdos132.ThirteenExtremalSpectra04.calibrated inside f v real
  · exact Erdos132.ThirteenExtremalSpectra05.calibrated inside f v real
  · exact Erdos132.ThirteenExtremalSpectra06.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra00.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra01.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra02.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra03.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra04.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra05.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra06.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra07.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra08.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra09.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra10.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra11.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra12.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra13.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra14.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra15.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra16.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra17.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra18.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra19.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra20.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra21.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra22.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra23.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra24.calibrated inside f v real
  · exact Erdos132.ThirteenRigidSpectra25.calibrated inside f v real

private def Recorded (i : Fin 325) : Prop :=
  i=124 ∨ i=151 ∨ i=213 ∨ i=214 ∨ representative i ∈ profiles.map Prod.fst
private instance (i : Fin 325) : Decidable (Recorded i) := by unfold Recorded; infer_instance
private theorem complete : (List.finRange 325).all (fun i => decide (Recorded i))=true := by decide +kernel

theorem classified (i : Fin 325) (a : i≠124) (b : i≠151) (c : i≠213) (d : i≠214) :
    ∃ xs : List ℕ, (representative i,xs)∈profiles := by
  have total : Recorded i := of_decide_eq_true (List.all_eq_true.mp complete i (List.mem_finRange i))
  have seen : representative i∈profiles.map Prod.fst :=
    (((total.resolve_left a).resolve_left b).resolve_left c).resolve_left d
  obtain ⟨⟨w,xs⟩,mem,eq⟩ := List.mem_map.mp seen
  change w=representative i at eq
  subst w
  exact ⟨xs,mem⟩

private theorem anchors : profiles.all (fun r => decide (0<r.2.getD 0 0 ∧ key r.1 0 1=0))=true := by
  decide

theorem scaled {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) :
    ∃ scale : ℝ, 0<scale ∧ ∀ i : Fin r.2.length, v i.val=scale*(r.2.getD i.val 0 : ℝ) := by
  have certificate : 0<r.2.getD 0 0 ∧ key r.1 0 1=0 :=
    of_decide_eq_true (List.all_eq_true.mp anchors r mem)
  have dist0 := real 0 1
  rw [certificate.2] at dist0
  have radius : 0<v 0 := by
    rw [←dist0]
    exact sq_pos_of_pos (dist_pos.mpr (f.injective.ne (by decide)))
  let denominator : ℝ := r.2.getD 0 0
  have positive : 0<denominator := by
    dsimp [denominator]
    exact_mod_cast certificate.1
  refine ⟨v 0/denominator,div_pos radius positive,?_⟩
  intro i
  have eq := calibrated mem f v real i
  change denominator*v i.val=(r.2.getD i.val 0 : ℝ)*v 0 at eq
  calc
    v i.val=(v 0*(r.2.getD i.val 0 : ℝ))/denominator := by
      apply (eq_div_iff positive.ne').mpr
      calc
        v i.val*denominator=denominator*v i.val := mul_comm _ _
        _=(r.2.getD i.val 0 : ℝ)*v 0 := eq
        _=v 0*(r.2.getD i.val 0 : ℝ) := mul_comm _ _
    _=(v 0/denominator)*(r.2.getD i.val 0 : ℝ) := by ring

/-- Only three integer spectra occur across the 321 linearly rigid representatives. -/
theorem multiplicities :
    ([([1,3,4,7,9,12] : List ℕ),[1,3,4,7,9,12,13],[1,3,4,7,9,12,16]].map
      (fun s => (profiles.filter fun r => decide (r.2.mergeSort=s)).length)) = [1,319,1] := by
  have sort (xs : List ℕ) : xs.mergeSort = xs.insertionSort (· ≤ ·) :=
    List.mergeSort_eq_insertionSort (· ≤ ·) xs
  simp only [sort]
  decide +kernel

end Erdos132.ThirteenFullRigidity
#print axioms Erdos132.ThirteenFullRigidity.table_size
#print axioms Erdos132.ThirteenFullRigidity.calibrated
#print axioms Erdos132.ThirteenFullRigidity.classified
#print axioms Erdos132.ThirteenFullRigidity.scaled
#print axioms Erdos132.ThirteenFullRigidity.multiplicities
