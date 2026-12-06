import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra25

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit323 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 38350650390356970415299641922323360923813068956896728255565849994888 f v) :
    Agrees v [12,9,3,4,1,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,9,4⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 0-v 3-v 3 at h0
  have h1 := row real (⟨4,7,8,12,4⟩ : Rhombus) (by decide)
  change v 8+v 2-v 2-v 2 = v 3+v 4-v 5-v 4 at h1
  have h2 := row real (⟨4,10,7,8,7⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 3+v 5-v 4-v 5 at h2
  have h3 := row real (⟨4,7,8,12,1⟩ : Rhombus) (by decide)
  change v 3+v 5-v 4-v 6 = v 3+v 4-v 5-v 4 at h3
  have h4 := row real (⟨5,6,9,10,4⟩ : Rhombus) (by decide)
  change v 5+v 5-v 3-v 1 = v 2+v 1-v 3-v 5 at h4
  have h5 := row real (⟨5,9,7,10,8⟩ : Rhombus) (by decide)
  change v 3+v 4-v 2-v 2 = v 2+v 3-v 4-v 5 at h5
  simp only [zero] at h0 h1 h2
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((12:ℕ):ℝ)*v 0=((12:ℕ):ℝ)*v 0
    rfl
  · change ((12:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (9:ℝ)*h0 + (21:ℝ)*h1 + (6:ℝ)*h2 + (-6:ℝ)*h4 + (-3:ℝ)*h5
  · change ((12:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (3:ℝ)*h1 + (6:ℝ)*h2 + (-3:ℝ)*h5
  · change ((12:ℕ):ℝ)*v 3=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0
  · change ((12:ℕ):ℝ)*v 4=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h1 + (6:ℝ)*h2 + (3:ℝ)*h5
  · change ((12:ℕ):ℝ)*v 5=((7:ℕ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (15:ℝ)*h1 + (6:ℝ)*h2 + (-3:ℝ)*h5
  · change ((12:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (13:ℝ)*h0 + (33:ℝ)*h1 + (6:ℝ)*h2 + (-12:ℝ)*h3 + (-9:ℝ)*h5

private theorem orbit324 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 4914892657050827451294374760930914945805904191336981186209446395692680 f v) :
    Agrees v [12,3,9,1,7,4,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,2,6,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 2-v 1-v 1 at h0
  have h1 := row real (⟨0,6,4,8,4⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h1
  have h2 := row real (⟨0,6,4,8,2⟩ : Rhombus) (by decide)
  change v 1+v 1-v 5-v 3 = v 8+v 1-v 3-v 3 at h2
  have h3 := row real (⟨1,2,3,6,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 1-v 2-v 1 at h3
  have h4 := row real (⟨6,9,7,8,6⟩ : Rhombus) (by decide)
  change v 8+v 3-v 3-v 3 = v 1+v 5-v 4-v 3 at h4
  have h5 := row real (⟨2,7,4,11,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 4-v 3 = v 1+v 4-v 3-v 6 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((12:ℕ):ℝ)*v 0=((12:ℕ):ℝ)*v 0
    rfl
  · change ((12:ℕ):ℝ)*v 1=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (3:ℝ)*h3
  · change ((12:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (9:ℝ)*h3
  · change ((12:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (4:ℝ)*h1 + (1:ℝ)*h3
  · change ((12:ℕ):ℝ)*v 4=((7:ℕ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (4:ℝ)*h1 + (-12:ℝ)*h2 + (7:ℝ)*h3 + (12:ℝ)*h4
  · change ((12:ℕ):ℝ)*v 5=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (4:ℝ)*h1 + (-12:ℝ)*h2 + (4:ℝ)*h3
  · change ((12:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (13:ℝ)*h0 + (4:ℝ)*h1 + (-24:ℝ)*h2 + (13:ℝ)*h3 + (24:ℝ)*h4 + (12:ℝ)*h5

def profiles : List (ℕ × List ℕ) := [
  (38350650390356970415299641922323360923813068956896728255565849994888, [12,9,3,4,1,7,13]),
  (4914892657050827451294374760930914945805904191336981186209446395692680, [12,3,9,1,7,4,13])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact orbit323 f v real
  · exact orbit324 f v real

end Erdos132.ThirteenRigidSpectra25
#print axioms Erdos132.ThirteenRigidSpectra25.calibrated
