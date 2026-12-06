import RhombusPolarization

namespace Erdos132.ThirteenRigidSpectra13

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit188 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 8469216184583239901269460613542543556647586913578226973103398945043520 f v) :
    Agrees v [7,1,9,3,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,5,8,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨0,9,10,11,10⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 5 = v 8+v 4-v 4-v 4 at h1
  have h2 := row real (⟨0,9,10,11,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 0-v 1 = v 8+v 4-v 4-v 4 at h2
  have h3 := row real (⟨1,5,6,10,1⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 0+v 3-v 0-v 4 at h3
  have h4 := row real (⟨3,5,7,12,2⟩ : Rhombus) (by decide)
  change v 3+v 0-v 1-v 6 = v 1+v 3-v 0-v 1 at h4
  have h5 := row real (⟨1,5,6,10,6⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 3 = v 0+v 3-v 0-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (-3:ℝ)*h3 + (2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (9:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h2 + (-2:ℝ)*h3 + (-1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h2 + (2:ℝ)*h3 + (1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h1 + (12:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h2 + (3:ℝ)*h3 + (-7:ℝ)*h4 + (-2:ℝ)*h5

private theorem orbit189 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 11754964620754198358690862888432189985475718740766807599118692309283904 f v) :
    Agrees v [7,1,9,3,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,5,8,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨1,5,6,10,1⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 0+v 3-v 0-v 4 at h1
  have h2 := row real (⟨3,5,7,12,3⟩ : Rhombus) (by decide)
  change v 8+v 4-v 4-v 4 = v 1+v 3-v 0-v 1 at h2
  have h3 := row real (⟨3,5,7,12,2⟩ : Rhombus) (by decide)
  change v 3+v 0-v 1-v 6 = v 1+v 3-v 0-v 1 at h3
  have h4 := row real (⟨1,5,6,10,6⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 3 = v 0+v 3-v 0-v 4 at h4
  have h5 := row real (⟨1,5,6,10,2⟩ : Rhombus) (by decide)
  change v 5+v 0-v 0-v 6 = v 0+v 3-v 0-v 4 at h5
  simp only [zero] at h0 h1 h2 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-1:ℝ)*h2 + (2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-6:ℝ)*h1 + (-9:ℝ)*h2 + (-3:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (-3:ℝ)*h2 + (-1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (-4:ℝ)*h2 + (1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (2:ℝ)*h2 + (-7:ℝ)*h3 + (-4:ℝ)*h4 + (7:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (1:ℝ)*h2 + (-7:ℝ)*h3 + (-2:ℝ)*h4

private theorem orbit190 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 12644656018378875863030671776826803867962354917299730394054200035128384 f v) :
    Agrees v [7,1,9,3,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,5,8,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨0,9,10,12,10⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 5 = v 8+v 4-v 4-v 4 at h1
  have h2 := row real (⟨0,9,10,12,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 0-v 1 = v 8+v 4-v 4-v 4 at h2
  have h3 := row real (⟨1,5,6,10,1⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 0+v 3-v 0-v 4 at h3
  have h4 := row real (⟨1,5,6,10,6⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 3 = v 0+v 3-v 0-v 4 at h4
  have h5 := row real (⟨1,5,6,10,2⟩ : Rhombus) (by decide)
  change v 5+v 0-v 0-v 6 = v 0+v 3-v 0-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (-3:ℝ)*h3 + (2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (9:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h2 + (-2:ℝ)*h3 + (-1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h2 + (2:ℝ)*h3 + (1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h1 + (12:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h1 + (13:ℝ)*h2 + (10:ℝ)*h3 + (5:ℝ)*h4 + (-7:ℝ)*h5

private theorem orbit191 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 16735868024600916639154232414469529057881054711491099262090120118940736 f v) :
    Agrees v [7,1,9,3,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,5,8,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨1,3,9,12,9⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 1-v 4-v 1 at h1
  have h2 := row real (⟨1,9,5,6,5⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 4-v 3-v 0 at h2
  have h3 := row real (⟨4,8,5,10,4⟩ : Rhombus) (by decide)
  change v 8+v 3-v 3-v 3 = v 2+v 3-v 3-v 5 at h3
  have h4 := row real (⟨1,3,9,12,11⟩ : Rhombus) (by decide)
  change v 6+v 1-v 0-v 4 = v 0+v 1-v 4-v 1 at h4
  have h5 := row real (⟨1,9,5,6,1⟩ : Rhombus) (by decide)
  change v 8+v 3-v 1-v 1 = v 0+v 4-v 3-v 0 at h5
  simp only [zero] at h0 h1 h2 h3 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (3:ℝ)*h2 + (-2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (9:ℝ)*h1 + (6:ℝ)*h2 + (3:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h1 + (-2:ℝ)*h2 + (-1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (12:ℝ)*h1 + (8:ℝ)*h2 + (7:ℝ)*h3 + (4:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-3:ℝ)*h2 + (7:ℝ)*h4 + (2:ℝ)*h5

private theorem orbit192 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 21005498406921109046668649850653768762295260594590763246514351993009216 f v) :
    Agrees v [7,1,9,3,4,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,5,8,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨0,9,11,12,11⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 6 = v 8+v 4-v 4-v 4 at h1
  have h2 := row real (⟨0,9,11,12,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 0-v 1 = v 8+v 4-v 4-v 4 at h2
  have h3 := row real (⟨1,5,6,11,1⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 0+v 3-v 0-v 4 at h3
  have h4 := row real (⟨2,9,3,10,4⟩ : Rhombus) (by decide)
  change v 4+v 1-v 0-v 1 = v 0+v 4-v 1-v 5 at h4
  have h5 := row real (⟨1,5,6,11,6⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 3 = v 0+v 3-v 0-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (-3:ℝ)*h3 + (2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (9:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h2 + (-2:ℝ)*h3 + (-1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h2 + (2:ℝ)*h3 + (1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h2 + (3:ℝ)*h3 + (7:ℝ)*h4 + (-2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h1 + (12:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h5

private theorem orbit193 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 22892693851020021015878361596123330613195766367700935025610698082235456 f v) :
    Agrees v [7,1,9,3,4,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,5,8,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨0,9,11,12,11⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 6 = v 8+v 4-v 4-v 4 at h1
  have h2 := row real (⟨0,9,11,12,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 0-v 1 = v 8+v 4-v 4-v 4 at h2
  have h3 := row real (⟨1,5,6,11,1⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 0+v 3-v 0-v 4 at h3
  have h4 := row real (⟨3,10,5,7,4⟩ : Rhombus) (by decide)
  change v 0+v 1-v 3-v 1 = v 1+v 5-v 3-v 0 at h4
  have h5 := row real (⟨1,5,6,11,6⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 3 = v 0+v 3-v 0-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (-3:ℝ)*h3 + (2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (9:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h2 + (-2:ℝ)*h3 + (-1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (4:ℝ)*h2 + (2:ℝ)*h3 + (1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h2 + (3:ℝ)*h3 + (-7:ℝ)*h4 + (-2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h1 + (12:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h5

private theorem orbit194 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 15990952440341357901150771967832586198356577810860043408896560442913856 f v) :
    Agrees v [7,1,9,3,4,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,5,8,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨0,11,9,12,9⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 6-v 4-v 4 at h1
  have h2 := row real (⟨1,9,5,6,5⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 4-v 3-v 0 at h2
  have h3 := row real (⟨2,3,8,12,8⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 1-v 3-v 4 at h3
  have h4 := row real (⟨4,8,5,11,4⟩ : Rhombus) (by decide)
  change v 8+v 3-v 3-v 3 = v 2+v 3-v 3-v 6 at h4
  have h5 := row real (⟨3,10,5,7,4⟩ : Rhombus) (by decide)
  change v 0+v 1-v 3-v 1 = v 1+v 5-v 3-v 0 at h5
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h1 + (7:ℝ)*h2 + (1:ℝ)*h3 + (2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-3:ℝ)*h1 + (9:ℝ)*h3 + (-3:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (3:ℝ)*h3 + (-1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (4:ℝ)*h3 + (1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-2:ℝ)*h1 + (-7:ℝ)*h2 + (-1:ℝ)*h3 + (-2:ℝ)*h4 + (-7:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-4:ℝ)*h1 + (12:ℝ)*h3 + (3:ℝ)*h4

private theorem orbit195 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 2348378573934392068525492703601168213122734629428118818827577006765120 f v) :
    Agrees v [7,1,9,3,4,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,5,8,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨1,9,5,6,5⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 4-v 3-v 0 at h1
  have h2 := row real (⟨1,11,9,10,9⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 5-v 4-v 5 at h2
  have h3 := row real (⟨2,9,3,11,4⟩ : Rhombus) (by decide)
  change v 4+v 1-v 0-v 1 = v 0+v 4-v 1-v 5 at h3
  have h4 := row real (⟨1,9,5,6,1⟩ : Rhombus) (by decide)
  change v 8+v 3-v 1-v 1 = v 0+v 4-v 3-v 0 at h4
  have h5 := row real (⟨1,11,9,10,2⟩ : Rhombus) (by decide)
  change v 6+v 3-v 3-v 2 = v 0+v 5-v 4-v 5 at h5
  simp only [zero] at h0 h1 h2 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (1:ℝ)*h2 + (-2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (6:ℝ)*h1 + (9:ℝ)*h2 + (3:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (4:ℝ)*h2 + (-1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-1:ℝ)*h2 + (7:ℝ)*h3 + (2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (8:ℝ)*h1 + (5:ℝ)*h2 + (4:ℝ)*h4 + (7:ℝ)*h5

private theorem orbit196 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 17445935540288513775461463197538412194319402009405407083365557348611136 f v) :
    Agrees v [7,1,9,3,4,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,5,8,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨1,5,6,12,1⟩ : Rhombus) (by decide)
  change v 8+v 1-v 1-v 1 = v 0+v 3-v 0-v 4 at h1
  have h2 := row real (⟨1,11,9,10,9⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 5-v 4-v 5 at h2
  have h3 := row real (⟨1,11,9,10,12⟩ : Rhombus) (by decide)
  change v 1+v 5-v 4-v 0 = v 0+v 5-v 4-v 5 at h3
  have h4 := row real (⟨1,5,6,12,6⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 3 = v 0+v 3-v 0-v 4 at h4
  have h5 := row real (⟨1,5,6,12,2⟩ : Rhombus) (by decide)
  change v 6+v 0-v 0-v 5 = v 0+v 3-v 0-v 4 at h5
  simp only [zero] at h0 h1 h2 h4
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (1:ℝ)*h2 + (2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-6:ℝ)*h1 + (9:ℝ)*h2 + (-3:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (3:ℝ)*h2 + (-1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (4:ℝ)*h2 + (1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-1:ℝ)*h2 + (7:ℝ)*h3 + (-2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-2:ℝ)*h2 + (7:ℝ)*h3 + (-4:ℝ)*h4 + (7:ℝ)*h5

private theorem orbit197 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 3642482335602591582249281344874609590312547387700593480627601576834112 f v) :
    Agrees v [7,1,9,3,4,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,5,8,5⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨1,9,5,6,5⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 4-v 3-v 0 at h1
  have h2 := row real (⟨1,11,9,10,9⟩ : Rhombus) (by decide)
  change v 3+v 3-v 8-v 3 = v 0+v 5-v 4-v 5 at h2
  have h3 := row real (⟨2,11,7,12,7⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 0+v 5-v 0-v 6 at h3
  have h4 := row real (⟨4,8,5,12,4⟩ : Rhombus) (by decide)
  change v 8+v 3-v 3-v 3 = v 2+v 3-v 3-v 6 at h4
  have h5 := row real (⟨1,9,5,6,1⟩ : Rhombus) (by decide)
  change v 8+v 3-v 1-v 1 = v 0+v 4-v 3-v 0 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (1:ℝ)*h2 + (-2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (6:ℝ)*h1 + (9:ℝ)*h2 + (3:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 3=((3:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (4:ℝ)*h2 + (-1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (11:ℝ)*h1 + (13:ℝ)*h2 + (-7:ℝ)*h3 + (7:ℝ)*h4 + (2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (8:ℝ)*h1 + (12:ℝ)*h2 + (7:ℝ)*h4 + (4:ℝ)*h5

def profiles : List (ℕ × List ℕ) := [
  (8469216184583239901269460613542543556647586913578226973103398945043520, [7,1,9,3,4,12,13]),
  (11754964620754198358690862888432189985475718740766807599118692309283904, [7,1,9,3,4,12,13]),
  (12644656018378875863030671776826803867962354917299730394054200035128384, [7,1,9,3,4,12,13]),
  (16735868024600916639154232414469529057881054711491099262090120118940736, [7,1,9,3,4,12,13]),
  (21005498406921109046668649850653768762295260594590763246514351993009216, [7,1,9,3,4,13,12]),
  (22892693851020021015878361596123330613195766367700935025610698082235456, [7,1,9,3,4,13,12]),
  (15990952440341357901150771967832586198356577810860043408896560442913856, [7,1,9,3,4,13,12]),
  (2348378573934392068525492703601168213122734629428118818827577006765120, [7,1,9,3,4,13,12]),
  (17445935540288513775461463197538412194319402009405407083365557348611136, [7,1,9,3,4,13,12]),
  (3642482335602591582249281344874609590312547387700593480627601576834112, [7,1,9,3,4,13,12])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit188 f v real
  · exact orbit189 f v real
  · exact orbit190 f v real
  · exact orbit191 f v real
  · exact orbit192 f v real
  · exact orbit193 f v real
  · exact orbit194 f v real
  · exact orbit195 f v real
  · exact orbit196 f v real
  · exact orbit197 f v real

end Erdos132.ThirteenRigidSpectra13
#print axioms Erdos132.ThirteenRigidSpectra13.calibrated
