import Init

namespace Rule30WeightedSharp

def mask (t : Nat) : Nat :=
  (#[34018046463971801262056909463909989507282489943,
    23307593389313449281879823414351458995755311056,
    35457757208718011413405315690284315749817696345,
    19001079419067814718822559829098036953246490830,
    30465483876396857963954322099272582410945933683,
    30398957673815549451195930114455634888267701020,
    30640366682132924215088273309238979682048797095,
    30063096850559149356979728948225418398440500920,
    31003362430561402452521414845389209582046241421,
    29331576786089335827282397141406186972798596820] : Array Nat).getD (t % 10) 0

def cell (t i : Nat) : Bool := (mask t).testBit (i % 155)
def lattice (t : Nat) (i : Int) : Bool := cell t (i % 155).toNat

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem finite_update : ∀ p : Fin 10, ∀ j : Fin 155,
    cell (p.val+1) j.val =
      xor (cell p.val (j.val+154)) (cell p.val j.val || cell p.val (j.val+1)) := by decide

theorem cell_congr {t s i j : Nat} (ht : t % 10 = s % 10) (hi : i % 155 = j % 155) :
    cell t i = cell s j := by simp only [cell, mask, ht, hi]

theorem lattice_update (t : Nat) (i : Int) :
    lattice (t+1) i = xor (lattice t (i-1)) (lattice t i || lattice t (i+1)) := by
  let p : Fin 10 := ⟨t%10, by omega⟩
  let j : Fin 155 := ⟨(i%155).toNat, by omega⟩
  have hc : lattice (t+1) i = cell (p.val+1) j.val := cell_congr (by dsimp [p]; omega) rfl
  have hl : lattice t (i-1) = cell p.val (j.val+154) := cell_congr (by dsimp [p]; omega) (by dsimp [j]; omega)
  have hm : lattice t i = cell p.val j.val := cell_congr (by dsimp [p]; omega) rfl
  have hr : lattice t (i+1) = cell p.val (j.val+1) := cell_congr (by dsimp [p]; omega) (by dsimp [j]; omega)
  simpa only [hc, hl, hm, hr] using finite_update p j

def tally (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tally f n + f n

theorem tally_add (f : Nat → Nat) (n m : Nat) :
    tally f (n+m) = tally f n + tally (fun k => f (n+k)) m := by
  induction m with
  | zero => simp [tally]
  | succ m ih =>
    simp only [Nat.add_succ, tally, ih, Nat.add_assoc]

theorem tally_ten (f : Nat → Nat) (h : ∀ m r, f (10*m+r) = f r) (m : Nat) :
    tally f (10*m) = m * tally f 10 := by
  induction m with
  | zero => simp [tally]
  | succ m ih =>
    have p : (fun r => f (10*m+r)) = f := funext (h m)
    rw [show 10*(m+1)=10*m+10 by omega, tally_add, p, ih, Nat.succ_mul]

def leftWhite (t : Nat) : Nat := if lattice t (-1) then 0 else 1
def rightBlack (t : Nat) : Nat := if lattice t 0 then 1 else 0

theorem left_periodic (m r : Nat) : leftWhite (10*m+r) = leftWhite r := by
  have h : lattice (10*m+r) (-1) = lattice r (-1) := cell_congr (by omega) rfl
  simp only [leftWhite, h]

theorem right_periodic (m r : Nat) : rightBlack (10*m+r) = rightBlack r := by
  have h : lattice (10*m+r) 0 = lattice r 0 := cell_congr (by omega) rfl
  simp only [rightBlack, h]

theorem period_counts : tally leftWhite 10 = 1 ∧ tally rightBlack 10 = 5 := by decide

theorem sharp_counts (m : Nat) : tally leftWhite (10*m) = m ∧ tally rightBlack (10*m) = 5*m := by
  rw [tally_ten leftWhite left_periodic, tally_ten rightBlack right_periodic, period_counts.1, period_counts.2]
  omega

/-- For this explicit lattice orbit every integral uniform coefficient is at least five,
even with an arbitrary additive constant. -/
theorem coefficient_optimal (a C : Nat) (h : ∀ n, tally rightBlack n ≤ a*tally leftWhite n+C) :
    5 ≤ a := by
  have z := h (10*(C+1))
  rw [(sharp_counts _).1, (sharp_counts _).2] at z
  by_contra hn
  have ha : a ≤ 4 := by omega
  have hm := Nat.mul_le_mul_right (C+1) ha
  omega

/-- During phases 4 through 12 the left column stays black and the right
column is black five times. This forces a boundary allowance of at least five. -/
theorem sharp_offset : tally (fun t => leftWhite (4+t)) 9 = 0 ∧
    tally (fun t => rightBlack (4+t)) 9 = 5 := by decide

theorem offset_optimal (a C : Nat) (h : ∀ n t,
    tally (fun u => rightBlack (t+u)) n ≤ a * tally (fun u => leftWhite (t+u)) n + C) : 5 ≤ C := by
  have hz := h 9 4
  rw [sharp_offset.1, sharp_offset.2] at hz
  omega

end Rule30WeightedSharp

#print axioms Rule30WeightedSharp.finite_update
#print axioms Rule30WeightedSharp.lattice_update
#print axioms Rule30WeightedSharp.sharp_counts
#print axioms Rule30WeightedSharp.coefficient_optimal

#print axioms Rule30WeightedSharp.offset_optimal
