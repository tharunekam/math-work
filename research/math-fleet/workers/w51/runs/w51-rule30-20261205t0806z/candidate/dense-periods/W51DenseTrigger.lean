import W51DenseReset

namespace W51.DenseTrigger

open W51.DenseGate W51.Word13 W51.DenseReset

private def rowSet (k x : Nat) : Bool := (0x46464446460444464647444746054447c6c7c4474685c447c6d7c4574695c457e6d7e4576695e457e7d7e5576695e557e7d7e5d76695e5d7f7d7f5d77795f5d7ffffffffffffffff : Nat).testBit (64*k+x)
private def phaseSet (k i : Nat) : Bool := (0xc00180030007000f001f003f207f7fff : Nat).testBit (15*k+i)

private theorem initialRow : ∀ x : Fin 64, rowSet 0 x.val=true := by decide +kernel
private theorem initialPhase : ∀ i : Fin 15, phaseSet 0 i.val=true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row_step : ∀ (k : Fin 8) (x : Fin 64) (z : Bool), rowSet k.val x.val=true →
    rowSet (k.val+1) (step true z x.val)=true := by decide +kernel

private theorem phase_step : ∀ (k : Fin 8) (i : Fin 15) (w : Bool),
    phaseSet k.val i.val=true → centerBit i.val=true → phaseSet (k.val+1) (nextPhase i.val w)=true :=
  by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem after_eight : ∀ (i : Fin 15) (x : Fin 64) (w z : Bool),
    rowSet 8 x.val=true → phaseSet 8 i.val=true →
    mark false (nextPhase i.val w) (step (centerBit i.val) z x.val)=0 := by decide +kernel

/-- Eight successive black center observations synchronize the effective
gate to the primary phase mask from the ninth following tick onward.
The observer need not see any eastern cells or know the starting phase. -/
theorem eight_black (phase row : Nat → Nat) (bound : ∀ t, phase t<15) (fits : ∀ t, row t<64)
    (path : ∀ t, ∃ w z, phase (t+1)=nextPhase (phase t) w ∧
      row (t+1)=step (centerBit (phase t)) z (row t))
    (A : Nat) (black : ∀ j, j<8 → centerBit (phase (A+j))=true) :
    ∀ t, gate (phase (A+9+t)) (row (A+9+t))=prediction false (phase (A+9+t)) := by
  have reached (k : Nat) (hk : k≤8) :
      rowSet k (row (A+k))=true ∧ phaseSet k (phase (A+k))=true := by
    induction k with
    | zero => exact ⟨initialRow ⟨row A,fits A⟩,initialPhase ⟨phase A,bound A⟩⟩
    | succ k ih =>
      obtain ⟨r,p⟩ := ih (by omega)
      obtain ⟨w,z,ep,er⟩ := path (A+k)
      have h := black k (by omega)
      have r' := row_step ⟨k,by omega⟩ ⟨row (A+k),fits _⟩ z r
      have p' := phase_step ⟨k,by omega⟩ ⟨phase (A+k),bound _⟩ w p h
      rw [h] at er
      exact ⟨by simpa only [er] using r',by simpa only [ep] using p'⟩
  obtain ⟨r,p⟩ := reached 8 (by decide)
  obtain ⟨w,z,ep,er⟩ := path (A+8)
  have start := after_eight ⟨phase (A+8),bound _⟩ ⟨row (A+8),fits _⟩ w z r p
  rw [←ep,←er] at start
  exact permanent false (fun t => phase (A+9+t)) (fun t => row (A+9+t)) (fun _ => bound _)
    (fun _ => fits _) (fun t => path (A+9+t)) start

/-- A sharp witness for the one-tick delay: start at row 19, hold the
sixth phase once, and feed zero at the seventh eastern cell. -/
def delayWitness : Nat → Nat × Nat
  | 0 => (0,19)
  | n+1 =>
    let v := delayWitness n
    (nextPhase v.1 (decide (n=6)),step (centerBit v.1) false v.2)

theorem delay_sharp :
    (∀ i : Fin 8, centerBit (delayWitness i.val).1=true) ∧
    gate (delayWitness 8).1 (delayWitness 8).2≠prediction false (delayWitness 8).1 :=
  by decide +kernel

/-- Apply a constant input and a constant seventh-cell boundary for n ticks. -/
def repeatStep (bit z : Bool) : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => step bit z (repeatStep bit z n x)

/-- A complete block with exactly seven blacks, q+3 whites and black-white.
Only the third-from-last white tick receives a nonzero boundary input. -/
def sevenBlock (q x : Nat) : Nat :=
  let whites := repeatStep false false q (repeatStep true false 7 x)
  let last := repeatStep false false 2 (step false true whites)
  step false false (step true false last)

theorem returns_to_row37 (q : Nat) : sevenBlock q 37=37 := by
  have seven : repeatStep true false 7 37=0 := by decide +kernel
  have cold (n : Nat) : repeatStep false false n 0=0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [repeatStep,ih]; rfl
  unfold sevenBlock
  rw [seven,cold]
  decide +kernel

/-- Arbitrary concatenations of the seven-black blocks return to the same
nonpermanent starting row at every subsequent block boundary. -/
theorem seven_only (gaps : List Nat) :
    gaps.foldl (fun x q => sevenBlock q x) 37=37 ∧
      Reaches false 8 0 37 ∧ ∀ k, k<8 → ¬ Reaches false k 0 37 := by
  have fold (qs : List Nat) : qs.foldl (fun x q => sevenBlock q x) 37=37 := by
    induction qs with
    | nil => rfl
    | cons q qs ih => simpa only [List.foldl_cons,returns_to_row37] using ih
  exact ⟨fold gaps,((block_profile 37 (by decide)).2 8).mp (by decide +kernel)⟩

#print axioms eight_black
#print axioms delayWitness
#print axioms delay_sharp
#print axioms repeatStep
#print axioms sevenBlock
#print axioms returns_to_row37
#print axioms seven_only
end W51.DenseTrigger
