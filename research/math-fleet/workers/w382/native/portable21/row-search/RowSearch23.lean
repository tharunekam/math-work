import Width23Core

namespace FourTermInterval.MaskCapacity.Width23.RowSearch
open FourTermInterval.GroupedMask
open FourTermInterval.MaskCapacity.Width23 (Row partitions baseValue base_local)

/-- Try the production-width covers until one fits the requested ceiling. -/
def baseTest (word limit : Nat) : List (List Nat) → Bool
  | [] => decide (23 ≤ limit)
  | p :: rest =>
      (decide (p.sum = 23) && p.all (fun n => decide (n ≤ 20)) &&
        decide (cost FourTermInterval.MaskCapacity.Table20.cap word 0 p ≤ limit)) ||
      baseTest word limit rest

theorem baseTest_iff (word limit : Nat) (ps : List (List Nat)) :
    baseTest word limit ps = true ↔ baseValue word ps ≤ limit := by
  induction ps with
  | nil => simp [baseTest, baseValue]
  | cons p ps ih =>
    by_cases a : p.sum = 23 <;> by_cases b : p.all (fun n => decide (n ≤ 20)) = true <;>
      simp [baseTest, baseValue, a, b, ih] <;> omega

/-- Select the largest step of a present four-term progression, then its largest start. -/
def longest (m : Nat) : Nat → Option Row
  | 0 => none
  | d+1 =>
    let step := d+1
    let starts := m &&& (m >>> step) &&& (m >>> (2*step)) &&& (m >>> (3*step))
    if starts = 0 then longest m d else some (Nat.log2 starts, step)

/-- If one embedded width-20 block already exceeds the target, skip further search. -/
def lowerExceeds (m t : Nat) : Bool :=
  (List.range 4).any (fun i =>
    decide (t < FourTermInterval.MaskCapacity.Table20.cap (block m i 20)))

def bounded (pick : Nat → Option Row) (t : Nat) : Nat → Nat → Bool
  | 0, m => baseTest m t partitions
  | h+1, m =>
    baseTest m t partitions || (!lowerExceeds m t &&
      match pick m with
      | none => false
      | some (a,d) =>
        decide (0 < d ∧ a + 3*d < 23) &&
          ((bounded pick t h (m ^^^ 2^a) && bounded pick t h (m ^^^ 2^(a+d))) &&
           (bounded pick t h (m ^^^ 2^(a+2*d)) && bounded pick t h (m ^^^ 2^(a+3*d)))))

private theorem weaken {word a b : Nat} (ok : Local 23 word a) (ab : a ≤ b) : Local 23 word b :=
  fun s free held => Nat.le_trans (ok s free held) ab

theorem bounded_sound (pick : Nat → Option Row) (t h m : Nat)
    (yes : bounded pick t h m = true) : Local 23 m t := by
  induction h generalizing m with
  | zero =>
    exact weaken (base_local m partitions) ((baseTest_iff m t partitions).mp yes)
  | succ h ih =>
    rw [bounded, Bool.or_eq_true] at yes
    rcases yes with direct | branch
    · exact weaken (base_local m partitions) ((baseTest_iff m t partitions).mp direct)
    · have split := (Bool.and_eq_true.mp branch).2
      cases hr : pick m with
      | none => simp [hr] at split
      | some r =>
        obtain ⟨a,d⟩ := r
        simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at split
        obtain ⟨⟨hd, hi⟩, ⟨ha, hb⟩, hc, he⟩ := split
        exact by_progression (a := a) (d := d) hd hi (ih _ ha) (ih _ hb) (ih _ hc) (ih _ he)

/-- Descend only while the next integer bound has a positive physical certificate. -/
def tighten (test : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if test n then tighten test n else n+1

private theorem tighten_sound {m : Nat} (test : Nat → Bool)
    (sound : ∀ t, test t = true → Local 23 m t) (b : Nat) (start : Local 23 m b) :
    Local 23 m (tighten test b) := by
  induction b with
  | zero => exact start
  | succ b ih =>
    by_cases ok : test b = true
    · simpa [tighten, ok] using ih (sound b ok)
    · simpa [tighten, ok] using start

def capacity (pick : Nat → Option Row) (fuel m : Nat) : Nat :=
  tighten (fun t => bounded pick t fuel m) (baseValue m partitions)

theorem upper (pick : Nat → Option Row) (fuel : Nat) : Oracle 23 (capacity pick fuel) := by
  intro m _
  exact tighten_sound _ (fun t yes => bounded_sound pick t fuel m yes)
    (baseValue m partitions) (base_local m partitions)

/-- A width-23 oracle using the already checked width-20 covers and no width-23 data. -/
def geometric (m : Nat) : Nat := capacity (fun w => longest w 7) 7 m

theorem geometric_upper : Oracle 23 geometric := upper (fun w => longest w 7) 7

#print axioms geometric_upper
#print axioms bounded_sound
#print axioms upper
end FourTermInterval.MaskCapacity.Width23.RowSearch
