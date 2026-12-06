import RhombusPolarization

namespace Erdos132.ThirteenExtremalSpectra02

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes Rhombus Agrees row diagonal)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem orbit066 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 2821148543651449550702483122062729513513654507410563852828620786040896 f v) :
    Agrees v [7,9,3,1,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,1⟩ : Rhombus) (by decide)
  change v 0+v 4-v 3-v 0 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,3,6,7,4⟩ : Rhombus) (by decide)
  change v 0+v 3-v 3-v 4 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨0,3,6,7,10⟩ : Rhombus) (by decide)
  change v 5+v 2-v 1-v 2 = v 8+v 1-v 2-v 2 at h3
  have h4 := row real (⟨0,6,8,12,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 4-v 2 = v 8+v 2-v 3-v 3 at h4
  have h5 := row real (⟨0,6,8,12,10⟩ : Rhombus) (by decide)
  change v 5+v 1-v 0-v 6 = v 8+v 2-v 3-v 3 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-6:ℝ)*h1 + (8:ℝ)*h2 + (-3:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-2:ℝ)*h1 + (5:ℝ)*h2 + (-1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-3:ℝ)*h1 + (4:ℝ)*h2 + (2:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-5:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-12:ℝ)*h0 + (-8:ℝ)*h1 + (6:ℝ)*h2 + (7:ℝ)*h3 + (-4:ℝ)*h4
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (-20:ℝ)*h0 + (-18:ℝ)*h1 + (17:ℝ)*h2 + (7:ℝ)*h3 + (-2:ℝ)*h4 + (-7:ℝ)*h5

private theorem orbit070 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 22459768234539095693912878027350242770269360217831922502058544944709696 f v) :
    Agrees v [7,9,3,1,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,1⟩ : Rhombus) (by decide)
  change v 0+v 4-v 3-v 0 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,3,6,7,4⟩ : Rhombus) (by decide)
  change v 0+v 3-v 3-v 4 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨0,3,6,7,10⟩ : Rhombus) (by decide)
  change v 5+v 2-v 1-v 2 = v 8+v 1-v 2-v 2 at h3
  have h4 := row real (⟨0,3,6,7,11⟩ : Rhombus) (by decide)
  change v 6+v 3-v 4-v 0 = v 8+v 1-v 2-v 2 at h4
  have h5 := row real (⟨0,10,9,12,1⟩ : Rhombus) (by decide)
  change v 0+v 6-v 2-v 6 = v 8+v 5-v 4-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h1 + (5:ℝ)*h2 + (-3:ℝ)*h3 + (-3:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (4:ℝ)*h2 + (-1:ℝ)*h3 + (-1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-3:ℝ)*h1 + (6:ℝ)*h2 + (2:ℝ)*h3 + (2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h3 + (1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-8:ℝ)*h1 + (2:ℝ)*h2 + (3:ℝ)*h3 + (-4:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (-4:ℝ)*h1 + (-6:ℝ)*h2 + (-2:ℝ)*h3 + (7:ℝ)*h4 + (-2:ℝ)*h5

private theorem orbit073 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 1916288875777197174731527068045935127342265090893435741278010897662016 f v) :
    Agrees v [7,9,3,1,4,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,6,7,1⟩ : Rhombus) (by decide)
  change v 0+v 4-v 3-v 0 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,3,6,7,4⟩ : Rhombus) (by decide)
  change v 0+v 3-v 3-v 4 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,3,6,7,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨0,3,6,7,10⟩ : Rhombus) (by decide)
  change v 5+v 2-v 1-v 2 = v 8+v 1-v 2-v 2 at h3
  have h4 := row real (⟨0,3,6,7,11⟩ : Rhombus) (by decide)
  change v 6+v 3-v 0-v 4 = v 8+v 1-v 2-v 2 at h4
  have h5 := row real (⟨0,10,9,12,1⟩ : Rhombus) (by decide)
  change v 0+v 6-v 2-v 6 = v 8+v 5-v 4-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((7:ℕ):ℝ)*v 0=((7:ℕ):ℝ)*v 0
    rfl
  · change ((7:ℕ):ℝ)*v 1=((9:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h1 + (5:ℝ)*h2 + (-3:ℝ)*h3 + (-3:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 2=((3:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (4:ℝ)*h2 + (-1:ℝ)*h3 + (-1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 3=((1:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-3:ℝ)*h1 + (6:ℝ)*h2 + (2:ℝ)*h3 + (2:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 4=((4:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h3 + (1:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-8:ℝ)*h1 + (2:ℝ)*h2 + (3:ℝ)*h3 + (-4:ℝ)*h5
  · change ((7:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (-4:ℝ)*h1 + (-6:ℝ)*h2 + (-2:ℝ)*h3 + (7:ℝ)*h4 + (-2:ℝ)*h5

private theorem orbit077 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 17965614785070089497437558408578721472876473927172138717134657646563392 f v) :
    Agrees v [13,4,9,7,3,1,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,6,8,10,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 1-v 0 = v 8+v 2-v 4-v 4 at h0
  have h1 := row real (⟨0,6,8,10,2⟩ : Rhombus) (by decide)
  change v 0+v 5-v 3-v 1 = v 8+v 2-v 4-v 4 at h1
  have h2 := row real (⟨0,6,8,10,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 5-v 3 = v 8+v 2-v 4-v 4 at h2
  have h3 := row real (⟨0,6,8,10,8⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 2-v 4-v 4 at h3
  have h4 := row real (⟨0,8,11,12,1⟩ : Rhombus) (by decide)
  change v 0+v 1-v 2-v 3 = v 8+v 4-v 5-v 5 at h4
  have h5 := row real (⟨0,8,11,12,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 3-v 6 = v 8+v 4-v 5-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-7:ℝ)*h1 + (-1:ℝ)*h2 + (9:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-6:ℝ)*h1 + (-12:ℝ)*h2 + (17:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-9:ℝ)*h1 + (-5:ℝ)*h2 + (6:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 4=((3:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-2:ℝ)*h1 + (-4:ℝ)*h2 + (10:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-5:ℝ)*h1 + (-10:ℝ)*h2 + (12:ℝ)*h3 + (4:ℝ)*h4
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-8:ℝ)*h1 + (-16:ℝ)*h2 + (14:ℝ)*h3 + (9:ℝ)*h4 + (-13:ℝ)*h5

private theorem orbit079 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 4861091316497304101978484565575829675399641273690133269804433076457536 f v) :
    Agrees v [13,4,9,7,3,12,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,6,8,11,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 1-v 0 = v 8+v 2-v 4-v 4 at h0
  have h1 := row real (⟨0,6,8,11,2⟩ : Rhombus) (by decide)
  change v 0+v 6-v 3-v 1 = v 8+v 2-v 4-v 4 at h1
  have h2 := row real (⟨0,6,8,11,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 6-v 3 = v 8+v 2-v 4-v 4 at h2
  have h3 := row real (⟨0,6,8,11,8⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 2-v 4-v 4 at h3
  have h4 := row real (⟨0,6,8,11,10⟩ : Rhombus) (by decide)
  change v 5+v 4-v 4-v 2 = v 8+v 2-v 4-v 4 at h4
  have h5 := row real (⟨0,10,3,5,1⟩ : Rhombus) (by decide)
  change v 0+v 6-v 4-v 3 = v 8+v 5-v 1-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-7:ℝ)*h1 + (-4:ℝ)*h2 + (9:ℝ)*h3 + (3:ℝ)*h4 + (3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-6:ℝ)*h1 + (-9:ℝ)*h2 + (17:ℝ)*h3 + (-3:ℝ)*h4 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-9:ℝ)*h1 + (-7:ℝ)*h2 + (6:ℝ)*h3 + (2:ℝ)*h4 + (2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((3:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-2:ℝ)*h1 + (-3:ℝ)*h2 + (10:ℝ)*h3 + (-1:ℝ)*h4 + (-1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-12:ℝ)*h0 + (-8:ℝ)*h1 + (-12:ℝ)*h2 + (14:ℝ)*h3 + (9:ℝ)*h4 + (-4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-5:ℝ)*h1 + (-14:ℝ)*h2 + (12:ℝ)*h3 + (4:ℝ)*h4 + (4:ℝ)*h5

private theorem orbit081 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 5022626564947483712936443704562567863927097616383359575342343841976384 f v) :
    Agrees v [13,4,9,7,3,1,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,6,8,11,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 1-v 0 = v 8+v 2-v 4-v 4 at h0
  have h1 := row real (⟨0,6,8,11,2⟩ : Rhombus) (by decide)
  change v 0+v 5-v 3-v 1 = v 8+v 2-v 4-v 4 at h1
  have h2 := row real (⟨0,6,8,11,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 5-v 3 = v 8+v 2-v 4-v 4 at h2
  have h3 := row real (⟨0,6,8,11,8⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 2-v 4-v 4 at h3
  have h4 := row real (⟨1,10,4,8,1⟩ : Rhombus) (by decide)
  change v 8+v 6-v 1-v 1 = v 0+v 3-v 0-v 4 at h4
  have h5 := row real (⟨1,10,4,8,3⟩ : Rhombus) (by decide)
  change v 4+v 2-v 3-v 5 = v 0+v 3-v 0-v 4 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (-10:ℝ)*h0 + (-4:ℝ)*h1 + (-1:ℝ)*h2 + (12:ℝ)*h3 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-9:ℝ)*h1 + (-12:ℝ)*h2 + (14:ℝ)*h3 + (3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-7:ℝ)*h1 + (-5:ℝ)*h2 + (8:ℝ)*h3 + (-2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((3:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-3:ℝ)*h1 + (-4:ℝ)*h2 + (9:ℝ)*h3 + (1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((1:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-1:ℝ)*h1 + (-10:ℝ)*h2 + (16:ℝ)*h3 + (-4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-17:ℝ)*h0 + (-12:ℝ)*h1 + (-3:ℝ)*h2 + (23:ℝ)*h3 + (13:ℝ)*h4 + (-9:ℝ)*h5

private theorem orbit082 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 12272337904728870295302052491206799698106043013065273103838684210073664 f v) :
    Agrees v [13,4,9,7,3,12,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,11,3,5,1⟩ : Rhombus) (by decide)
  change v 0+v 6-v 4-v 3 = v 8+v 5-v 1-v 1 at h0
  have h1 := row real (⟨0,11,3,5,2⟩ : Rhombus) (by decide)
  change v 0+v 3-v 0-v 4 = v 8+v 5-v 1-v 1 at h1
  have h2 := row real (⟨0,11,3,5,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 5-v 1-v 1 at h2
  have h3 := row real (⟨0,11,3,5,6⟩ : Rhombus) (by decide)
  change v 2+v 4-v 3-v 6 = v 8+v 5-v 1-v 1 at h3
  have h4 := row real (⟨0,11,3,5,8⟩ : Rhombus) (by decide)
  change v 4+v 4-v 6-v 6 = v 8+v 5-v 1-v 1 at h4
  have h5 := row real (⟨1,9,7,11,1⟩ : Rhombus) (by decide)
  change v 8+v 4-v 6-v 6 = v 0+v 3-v 3-v 5 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-2:ℝ)*h1 + (9:ℝ)*h2 + (-3:ℝ)*h4 + (2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-11:ℝ)*h0 + (2:ℝ)*h1 + (4:ℝ)*h2 + (13:ℝ)*h3 + (-10:ℝ)*h4 + (-2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (-10:ℝ)*h0 + (3:ℝ)*h1 + (6:ℝ)*h2 + (-2:ℝ)*h4 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((3:ℕ):ℝ)*v 0
    linear_combination (-8:ℝ)*h0 + (-8:ℝ)*h1 + (10:ℝ)*h2 + (1:ℝ)*h4 + (-5:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-6:ℝ)*h1 + (14:ℝ)*h2 + (-9:ℝ)*h4 + (6:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-7:ℝ)*h1 + (12:ℝ)*h2 + (-4:ℝ)*h4 + (-6:ℝ)*h5

private theorem orbit083 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 9663936743037175172051151654859372050993308100210530018972450746601536 f v) :
    Agrees v [13,4,9,7,3,12,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,6,8,12,1⟩ : Rhombus) (by decide)
  change v 0+v 3-v 1-v 0 = v 8+v 2-v 4-v 4 at h0
  have h1 := row real (⟨0,6,8,12,2⟩ : Rhombus) (by decide)
  change v 0+v 6-v 3-v 1 = v 8+v 2-v 4-v 4 at h1
  have h2 := row real (⟨0,6,8,12,3⟩ : Rhombus) (by decide)
  change v 1+v 3-v 6-v 3 = v 8+v 2-v 4-v 4 at h2
  have h3 := row real (⟨0,6,8,12,8⟩ : Rhombus) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 2-v 4-v 4 at h3
  have h4 := row real (⟨0,6,8,12,11⟩ : Rhombus) (by decide)
  change v 5+v 4-v 4-v 2 = v 8+v 2-v 4-v 4 at h4
  have h5 := row real (⟨0,11,3,5,1⟩ : Rhombus) (by decide)
  change v 0+v 6-v 4-v 3 = v 8+v 5-v 1-v 1 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((13:ℕ):ℝ)*v 0=((13:ℕ):ℝ)*v 0
    rfl
  · change ((13:ℕ):ℝ)*v 1=((4:ℕ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-7:ℝ)*h1 + (-4:ℝ)*h2 + (9:ℝ)*h3 + (3:ℝ)*h4 + (3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 2=((9:ℕ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-6:ℝ)*h1 + (-9:ℝ)*h2 + (17:ℝ)*h3 + (-3:ℝ)*h4 + (-3:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-9:ℝ)*h1 + (-7:ℝ)*h2 + (6:ℝ)*h3 + (2:ℝ)*h4 + (2:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 4=((3:ℕ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-2:ℝ)*h1 + (-3:ℝ)*h2 + (10:ℝ)*h3 + (-1:ℝ)*h4 + (-1:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 5=((12:ℕ):ℝ)*v 0
    linear_combination (-12:ℝ)*h0 + (-8:ℝ)*h1 + (-12:ℝ)*h2 + (14:ℝ)*h3 + (9:ℝ)*h4 + (-4:ℝ)*h5
  · change ((13:ℕ):ℝ)*v 6=((1:ℕ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-5:ℝ)*h1 + (-14:ℝ)*h2 + (12:ℝ)*h3 + (4:ℝ)*h4 + (4:ℝ)*h5

private theorem orbit102 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 4914319338754396987447899765818456960429285806778942403085246674051648 f v) :
    Agrees v [3,1,4,7,12,9,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,12,2⟩ : Rhombus) (by decide)
  change v 0+v 5-v 3-v 2 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,3,12,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,3,12,4⟩ : Rhombus) (by decide)
  change v 1+v 3-v 2-v 0 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,3,12,5⟩ : Rhombus) (by decide)
  change v 2+v 3-v 3-v 0 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨0,1,3,12,10⟩ : Rhombus) (by decide)
  change v 4+v 5-v 6-v 3 = v 8+v 0-v 1-v 1 at h4
  have h5 := row real (⟨0,9,1,2,10⟩ : Rhombus) (by decide)
  change v 4+v 0-v 5-v 5 = v 8+v 0-v 0-v 0 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h1 + (3:ℝ)*h2 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 4=((12:ℕ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-18:ℝ)*h1 + (6:ℝ)*h2 + (12:ℝ)*h3 + (3:ℝ)*h5
  · change ((3:ℕ):ℝ)*v 5=((9:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-9:ℝ)*h1 + (3:ℝ)*h2 + (6:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 6=((13:ℕ):ℝ)*v 0
    linear_combination (9:ℝ)*h0 + (-20:ℝ)*h1 + (6:ℝ)*h2 + (15:ℝ)*h3 + (-3:ℝ)*h4 + (3:ℝ)*h5

private theorem orbit105 (f : Vertex ↪ Plane) (v : ℕ → ℝ)
    (real : Realizes 8205444257186156510292678540833265360137559313102572510943589899772480 f v) :
    Agrees v [3,1,4,7,9,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,12,2⟩ : Rhombus) (by decide)
  change v 0+v 4-v 3-v 2 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,3,12,3⟩ : Rhombus) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,3,12,4⟩ : Rhombus) (by decide)
  change v 1+v 3-v 2-v 0 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,3,12,5⟩ : Rhombus) (by decide)
  change v 2+v 3-v 3-v 0 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨0,1,3,12,10⟩ : Rhombus) (by decide)
  change v 2+v 5-v 4-v 3 = v 8+v 0-v 1-v 1 at h4
  have h5 := row real (⟨0,5,6,10,6⟩ : Rhombus) (by decide)
  change v 2+v 2-v 8-v 6 = v 8+v 2-v 2-v 2 at h5
  simp only [zero] at h0 h1 h2 h3 h4 h5
  intro i
  change Fin 7 at i
  fin_cases i
  · change ((3:ℕ):ℝ)*v 0=((3:ℕ):ℝ)*v 0
    rfl
  · change ((3:ℕ):ℝ)*v 1=((1:ℕ):ℝ)*v 0
    linear_combination (1:ℝ)*h1
  · change ((3:ℕ):ℝ)*v 2=((4:ℕ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 3=((7:ℕ):ℝ)*v 0
    linear_combination (-5:ℝ)*h1 + (3:ℝ)*h2 + (3:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 4=((9:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-9:ℝ)*h1 + (3:ℝ)*h2 + (6:ℝ)*h3
  · change ((3:ℕ):ℝ)*v 5=((13:ℕ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-14:ℝ)*h1 + (6:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h4
  · change ((3:ℕ):ℝ)*v 6=((12:ℕ):ℝ)*v 0
    linear_combination (-6:ℝ)*h1 + (9:ℝ)*h3 + (-3:ℝ)*h5

def profiles : List (ℕ × List ℕ) := [
  (2821148543651449550702483122062729513513654507410563852828620786040896, [7,9,3,1,4,12,13]),
  (22459768234539095693912878027350242770269360217831922502058544944709696, [7,9,3,1,4,12,13]),
  (1916288875777197174731527068045935127342265090893435741278010897662016, [7,9,3,1,4,12,13]),
  (17965614785070089497437558408578721472876473927172138717134657646563392, [13,4,9,7,3,1,12]),
  (4861091316497304101978484565575829675399641273690133269804433076457536, [13,4,9,7,3,12,1]),
  (5022626564947483712936443704562567863927097616383359575342343841976384, [13,4,9,7,3,1,12]),
  (12272337904728870295302052491206799698106043013065273103838684210073664, [13,4,9,7,3,12,1]),
  (9663936743037175172051151654859372050993308100210530018972450746601536, [13,4,9,7,3,12,1]),
  (4914319338754396987447899765818456960429285806778942403085246674051648, [3,1,4,7,12,9,13]),
  (8205444257186156510292678540833265360137559313102572510943589899772480, [3,1,4,7,9,13,12])]

theorem calibrated {r : ℕ × List ℕ} (mem : r∈profiles) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes r.1 f v) : Agrees v r.2 := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orbit066 f v real
  · exact orbit070 f v real
  · exact orbit073 f v real
  · exact orbit077 f v real
  · exact orbit079 f v real
  · exact orbit081 f v real
  · exact orbit082 f v real
  · exact orbit083 f v real
  · exact orbit102 f v real
  · exact orbit105 f v real

end Erdos132.ThirteenExtremalSpectra02
#print axioms Erdos132.ThirteenExtremalSpectra02.calibrated
