import BitWindowSound
import LaneGeometry

/-! One sweep of the packed red-triple and blue-run propagation on a 218-point
board. Each theorem follows one lane that agrees with a fixed coloring. -/

namespace Green14Packed.Sweep

def LaneCompatible (width lane : Nat) (color : Nat → Bool) (reds blues : Nat) : Prop :=
  ∀ point, point < 218 →
    (reds.testBit (point * width + lane) = true → color point = true) ∧
    (blues.testBit (point * width + lane) = true → color point = false)

/-- A set bit carries a board-bound guarantee as well as its color. -/
def PlaneSound (width lane : Nat) (color : Nat → Bool) (bits : Nat) (value : Bool) : Prop :=
  ∀ point, bits.testBit (point * width + lane) = true → point < 218 ∧ color point = value

def ClearLane (width lane bits : Nat) : Prop :=
  ∀ point, bits.testBit (point * width + lane) ≠ true

def NoRedTriples (color : Nat → Bool) : Prop :=
  ∀ start distance, 0 < distance → start + 2 * distance < 218 →
    ¬ (color start = true ∧ color (start + distance) = true ∧
       color (start + 2 * distance) = true)

def NoBlueRuns (color : Nat → Bool) : Prop :=
  ∀ start distance, 0 < distance → start + 14 * distance < 218 →
    ∃ offset : Fin 15, color (start + offset.val * distance) = true

theorem compatible_of_planes {w l c r b}
    (hr : PlaneSound w l c r true) (hb : PlaneSound w l c b false) :
    LaneCompatible w l c r b := by
  intro p _
  exact ⟨fun h => (hr p h).2, fun h => (hb p h).2⟩

theorem clip_planes {w l c r b} (hl : l < w) (h : LaneCompatible w l c r b) :
    PlaneSound w l c (r &&& lowMask (218 * w)) true ∧
    PlaneSound w l c (b &&& lowMask (218 * w)) false := by
  constructor <;> intro p hp <;>
    simp only [Nat.testBit_and, lowMask_lane hl, Bool.and_eq_true, decide_eq_true_eq] at hp
  · exact ⟨hp.2, (h p hp.2).1 hp.1⟩
  · exact ⟨hp.2, (h p hp.2).2 hp.1⟩

theorem plane_or {w l c x y v} (hx : PlaneSound w l c x v) (hy : PlaneSound w l c y v) :
    PlaneSound w l c (x ||| y) v := by
  intro p hp
  rw [Nat.testBit_or, Bool.or_eq_true] at hp
  exact hp.elim (hx p) (hy p)

theorem plane_zero (w l : Nat) (c : Nat → Bool) (v : Bool) : PlaneSound w l c 0 v := by
  intro p hp
  simp at hp

theorem clear_or {w l x y} (hx : ClearLane w l x) (hy : ClearLane w l y) :
    ClearLane w l (x ||| y) := by
  intro p hp
  rw [Nat.testBit_or, Bool.or_eq_true] at hp
  exact hp.elim (hx p) (hy p)

theorem overlap_clear {w l c r b} (hr : PlaneSound w l c r true)
    (hb : PlaneSound w l c b false) : ClearLane w l (r &&& b) := by
  intro p hp
  rw [Nat.testBit_and, Bool.and_eq_true] at hp
  have conflict := (hr p hp.1).2.symm.trans (hb p hp.2).2
  contradiction

def stage {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

def pairStage {α : Type} (pair : Nat × Nat) (k : Nat → Nat → α) : α :=
  match pair with
  | (a, b) => stage a fun x => stage b fun y => k x y

theorem stage_eq {α : Type} (n : Nat) (k : Nat → α) : stage n k = k n := by
  cases n <;> rfl

theorem pairStage_eq {α : Type} (pair : Nat × Nat) (k : Nat → Nat → α) :
    pairStage pair k = k pair.1 pair.2 := by
  cases pair
  simp only [pairStage, stage_eq]

def joinWindows (a m b n shift : Nat) : Nat × Nat :=
  stage (b >>> shift) fun right =>
    (a &&& right, (m &&& right) ||| (a &&& (n >>> shift)))

def blueWindow (b cover h : Nat) : Nat × Nat :=
  pairStage (joinWindows b cover b cover h) fun a2 m2 =>
  pairStage (joinWindows a2 m2 a2 m2 (2*h)) fun a4 m4 =>
  pairStage (joinWindows a4 m4 a4 m4 (4*h)) fun a8 m8 =>
  pairStage (joinWindows a8 m8 a4 m4 (8*h)) fun a12 m12 =>
  pairStage (joinWindows a12 m12 a2 m2 (12*h)) fun a14 m14 =>
  joinWindows a14 m14 b cover (14*h)

theorem blueWindow_eq (b cover h : Nat) :
    blueWindow b cover h = ((window15 b cover h).every, (window15 b cover h).almost) := by
  simp only [blueWindow, pairStage_eq, joinWindows, stage_eq, window15, combine]

def expand (x h : Nat) : Nat :=
  stage (x ||| (x <<< h)) fun x2 =>
  stage (x2 ||| (x2 <<< (2*h))) fun x4 =>
  stage (x4 ||| (x4 <<< (4*h))) fun x8 =>
  x8 ||| (x8 <<< (7*h))

theorem expand_eq (x h : Nat) : expand x h = expand15 x h := by
  simp only [expand, stage_eq, expand15, spread]

def removeBits (x y : Nat) : Nat := x ^^^ (x &&& y)

theorem removeBits_bit (x y i : Nat) :
    (removeBits x y).testBit i = true ↔ x.testBit i = true ∧ y.testBit i = false := by
  simp only [removeBits, Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> decide

private theorem mask_bits {w l x y count p : Nat} (hl : l < w)
    (h : (x &&& y &&& lowMask (count * w)).testBit (p * w + l) = true) :
    x.testBit (p * w + l) = true ∧ y.testBit (p * w + l) = true ∧ p < count := by
  simp only [Nat.testBit_and, lowMask_lane hl, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem shift_forced {w l bits offset : Nat} {c : Nat → Bool} {v : Bool}
    (hl : l < w)
    (h : ∀ a, bits.testBit (a * w + l) = true → a + offset < 218 ∧ c (a + offset) = v) :
    PlaneSound w l c (bits <<< (offset * w)) v := by
  intro p hp
  rw [shiftLeft_lane hl, Bool.and_eq_true, decide_eq_true_eq] at hp
  simpa only [Nat.sub_add_cancel hp.1] using h (p - offset) hp.2

private theorem false_of_ne_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b <;> simp_all

/-- Exact contribution of the three possible missing positions of a red triple. -/
def redStep (w r d : Nat) : Nat :=
  let h := d * w
  let b := r >>> h
  let z := b >>> h
  let valid := lowMask ((218 - 2 * d) * w)
  (b &&& z &&& valid) ||| ((r &&& z &&& valid) <<< h) |||
    ((r &&& b &&& valid) <<< (2*h))

theorem redStep_sound {w l r d : Nat} {c : Nat → Bool} (hl : l < w) (hd : 0 < d)
    (red : PlaneSound w l c r true) (avoid : NoRedTriples c) :
    PlaneSound w l c (redStep w r d) false := by
  let b := r >>> (d * w)
  let z := b >>> (d * w)
  let valid := lowMask ((218 - 2 * d) * w)
  have next (a : Nat) (h : b.testBit (a*w+l) = true) : c (a+d) = true := by
    exact (red (a+d) (by simpa only [b, shiftRight_lane] using h)).2
  have last (a : Nat) (h : z.testBit (a*w+l) = true) : c (a+2*d) = true := by
    have h' : c ((a+d)+d) = true := next (a+d) (by simpa only [z, shiftRight_lane] using h)
    simpa only [show (a+d)+d = a+2*d by omega] using h'
  change PlaneSound w l c
    (((b &&& z &&& valid) ||| ((r &&& z &&& valid) <<< (d*w))) |||
      ((r &&& b &&& valid) <<< (2*(d*w)))) false
  rw [← Nat.mul_assoc 2 d w]
  apply plane_or
  · apply plane_or
    · intro a h
      obtain ⟨hb, hz, hv⟩ := mask_bits hl h
      refine ⟨by omega, false_of_ne_true fun ha => ?_⟩
      exact avoid a d hd (by omega) ⟨ha, next a hb, last a hz⟩
    · apply shift_forced hl
      intro a h
      obtain ⟨hr, hz, hv⟩ := mask_bits hl h
      refine ⟨by omega, false_of_ne_true fun hb => ?_⟩
      exact avoid a d hd (by omega) ⟨(red a hr).2, hb, last a hz⟩
  · apply shift_forced hl
    intro a h
    obtain ⟨hr, hb, hv⟩ := mask_bits hl h
    refine ⟨by omega, false_of_ne_true fun hz => ?_⟩
    exact avoid a d hd (by omega) ⟨(red a hr).2, next a hb, hz⟩

def redPass (w r : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | d+1, acc =>
    let step := d+1
    let h := step*w
    let valid := lowMask ((218-2*step)*w)
    stage (r >>> h) fun b =>
    stage (b >>> h) fun z =>
    stage (acc ||| (b &&& z &&& valid) ||| ((r &&& z &&& valid) <<< h) |||
      ((r &&& b &&& valid) <<< (2*h))) fun acc' =>
    redPass w r d acc'

theorem redPass_sound {w l r : Nat} {c : Nat → Bool} (hl : l < w)
    (red : PlaneSound w l c r true) (avoid : NoRedTriples c) (distances acc : Nat)
    (hacc : PlaneSound w l c acc false) : PlaneSound w l c (redPass w r distances acc) false := by
  induction distances generalizing acc with
  | zero => exact hacc
  | succ d ih =>
    simp only [redPass, stage_eq]
    apply ih
    have h := plane_or hacc (redStep_sound hl (Nat.succ_pos d) red avoid)
    simpa only [redStep, Nat.lor_assoc] using h

private theorem blue_at {w l b : Nat} {c : Nat → Bool} (blue : PlaneSound w l c b false)
    (start distance offset : Nat)
    (h : b.testBit ((start*w+l) + offset * (distance*w)) = true) :
    c (start + offset * distance) = false := by
  rw [progression_lane_index] at h
  exact (blue _ h).2

theorem allBlue_clear {w l b d cover : Nat} {c : Nat → Bool} (hl : l < w) (hd : 0 < d)
    (blue : PlaneSound w l c b false) (avoid : NoBlueRuns c) :
    ClearLane w l ((blueWindow b cover (d*w)).1 &&& lowMask ((218-14*d)*w)) := by
  intro a ha
  rw [Nat.testBit_and, Bool.and_eq_true, lowMask_lane hl, decide_eq_true_eq] at ha
  obtain ⟨j, hj⟩ := avoid a d hd (by omega)
  rw [blueWindow_eq] at ha
  have all := (window15_correct b cover (d*w)).every (a*w+l) ha.1
  have conflict := (blue_at blue a d j.val (all _ j.isLt)).symm.trans hj
  contradiction

theorem almostRed_sound {w l b d cover : Nat} {c : Nat → Bool} (hl : l < w) (hd : 0 < d)
    (blue : PlaneSound w l c b false) (avoid : NoBlueRuns c) :
    PlaneSound w l c
      (removeBits (expand ((blueWindow b cover (d*w)).2 &&& lowMask ((218-14*d)*w)) (d*w)) b) true := by
  intro p hp
  rw [removeBits_bit, expand_eq, blueWindow_eq] at hp
  let anchors := (window15 b cover (d*w)).almost &&& lowMask ((218-14*d)*w)
  obtain ⟨t, ht, hle, ha⟩ := expand15_correct anchors (d*w) (p*w+l) hp.1
  have le : t*d ≤ p :=
    (lane_shift_le_iff hl p (t*d)).1 (by simpa only [Nat.mul_assoc] using hle)
  let a := p - t*d
  have ha' : anchors.testBit (a*w+l) = true := by
    simpa only [a, ← Nat.mul_assoc, lane_sub_index le] using ha
  change ((window15 b cover (d*w)).almost &&& lowMask ((218-14*d)*w)).testBit (a*w+l) = true at ha'
  rw [Nat.testBit_and, Bool.and_eq_true, lowMask_lane hl, decide_eq_true_eq] at ha'
  have bound : a+14*d < 218 := by omega
  have pos : a+t*d = p := Nat.sub_add_cancel le
  have hmul : t*d ≤ 14*d := Nat.mul_le_mul_right d ht
  refine ⟨by omega, ?_⟩
  obtain ⟨witness, hw⟩ := avoid a d hd bound
  let posColor : Fin 15 → Bool := fun j => c (a+j.val*d)
  let t' : Fin 15 := ⟨t, by omega⟩
  have atT : posColor t' = true := by
    apply almost_forces ((window15_correct b cover (d*w)).almost (a*w+l) ha'.1) posColor
    · intro j h
      exact blue_at blue a d j.val h
    · exact ⟨witness, hw⟩
    · simpa only [t', progression_lane_index, pos] using hp.2
  simpa only [posColor, t', pos] using atT

def bluePass (w b : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, bad, newRed => (bad, newRed)
  | d+1, bad, newRed =>
    let step := d+1
    let h := step*w
    let valid := lowMask ((218-14*step)*w)
    pairStage (blueWindow b (lowMask (218*w)) h) fun allBlue almost =>
    stage (bad ||| (allBlue &&& valid)) fun bad' =>
    stage (newRed ||| removeBits (expand (almost &&& valid) h) b) fun newRed' =>
    bluePass w b d bad' newRed'

theorem bluePass_sound {w l b : Nat} {c : Nat → Bool} (hl : l < w)
    (blue : PlaneSound w l c b false) (avoid : NoBlueRuns c)
    (distances bad newRed : Nat) (hbad : ClearLane w l bad)
    (hred : PlaneSound w l c newRed true) :
    ClearLane w l (bluePass w b distances bad newRed).1 ∧
      PlaneSound w l c (bluePass w b distances bad newRed).2 true := by
  induction distances generalizing bad newRed with
  | zero => exact ⟨hbad, hred⟩
  | succ d ih =>
    simp only [bluePass, pairStage_eq, stage_eq]
    apply ih
    · exact clear_or hbad (allBlue_clear hl (Nat.succ_pos d) blue avoid)
    · exact plane_or hred (almostRed_sound hl (Nat.succ_pos d) blue avoid)

/-- The exact quantities fed to the pilot's later lane folding and broadcast. -/
theorem sweep_sound {w l r b : Nat} {c : Nat → Bool} (hl : l < w)
    (hr : PlaneSound w l c r true) (hb : PlaneSound w l c b false)
    (noRed : NoRedTriples c) (noBlue : NoBlueRuns c) :
    let b' := b ||| redPass w r 108 0
    let found := bluePass w b' 15 (r &&& b') 0
    let r' := r ||| found.2
    PlaneSound w l c r' true ∧ PlaneSound w l c b' false ∧
      ClearLane w l (found.1 ||| (r' &&& b')) := by
  dsimp only
  have hb' := plane_or hb (redPass_sound hl hr noRed 108 0 (plane_zero w l c false))
  have hpass := bluePass_sound hl hb' noBlue 15 _ 0 (overlap_clear hr hb') (plane_zero w l c true)
  have hr' := plane_or hr hpass.2
  exact ⟨hr', hb', clear_or hpass.1 (overlap_clear hr' hb')⟩

end Green14Packed.Sweep
