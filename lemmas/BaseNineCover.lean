import Init

/-! The finite base-nine covering in the obstruction at second root 250.
Primality and complete prime factorizations are certified separately. -/
namespace SunBaseNineCover

structure Row where
  period : Nat
  residue : Nat
  prime : Nat
deriving DecidableEq

def rows : List Row := [
  ⟨3, 1, 7⟩,
  ⟨5, 4, 11⟩,
  ⟨9, 3, 19⟩,
  ⟨15, 2, 31⟩,
  ⟨15, 11, 271⟩,
  ⟨21, 3, 43⟩,
  ⟨25, 3, 151⟩,
  ⟨25, 5, 8951⟩,
  ⟨25, 8, 391151⟩,
  ⟨25, 18, 22996651⟩,
  ⟨27, 0, 19927⟩,
  ⟨35, 0, 71⟩,
  ⟨35, 5, 2664097031⟩,
  ⟨45, 6, 387631⟩,
  ⟨45, 42, 755551⟩,
  ⟨63, 6, 127⟩,
  ⟨63, 27, 883⟩,
  ⟨75, 23, 2551⟩,
  ⟨75, 38, 26251⟩,
  ⟨105, 20, 211⟩,
  ⟨105, 50, 1051⟩,
  ⟨105, 80, 24151⟩,
  ⟨105, 95, 3369031⟩,
  ⟨135, 36, 3511⟩,
  ⟨135, 72, 4591⟩,
  ⟨135, 117, 487891⟩,
  ⟨135, 126, 86548771⟩,
  ⟨175, 65, 1430128198787051⟩,
  ⟨175, 100, 4260648635770037050051⟩,
  ⟨175, 170, 18265797539870818825168051⟩,
  ⟨189, 99, 379⟩,
  ⟨225, 60, 16985251⟩,
  ⟨225, 123, 697381651⟩,
  ⟨225, 213, 1988005951⟩,
  ⟨315, 15, 631⟩,
  ⟨315, 60, 70755931⟩,
  ⟨315, 270, 28546729429051⟩,
  ⟨525, 485, 12571651⟩,
  ⟨675, 63, 28351⟩,
  ⟨675, 198, 33751⟩,
  ⟨675, 288, 166148551⟩,
  ⟨675, 423, 47317973274744751⟩,
  ⟨945, 225, 17297447591971⟩,
  ⟨1575, 135, 110251⟩]

def Source (r : Row) : Prop :=
  0 < r.period ∧ 4725 % r.period = 0 ∧ r.residue < r.period ∧
  1 < r.prime ∧ r.prime % 4 = 3 ∧ 9 ^ r.period % r.prime = 1 ∧
  (if r.prime = 11 then 9 ^ r.period % (r.prime^2) = 1
   else 9 ^ r.period % (r.prime^2) ≠ 1) ∧
  (62500 + 9 ^ r.residue) % r.prime ≠ (1 + 3125^2) % r.prime ∧
  (∀ p ∈ ([3,5,7] : List Nat), p ∣ r.period → 9^(r.period/p) % r.prime ≠ 1)

instance (r : Row) : Decidable (Source r) := by unfold Source; infer_instance

set_option exponentiation.threshold 1575 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem source_data : ∀ r ∈ rows, Source r := by decide

private def leaf (start stride : Nat) : Bool :=
  rows.any fun r => stride % r.period == 0 && start % r.period == r.residue

private def radix : Nat → Nat → Nat
  | 0, 1 => 3
  | 0, 3 => 5
  | 0, 15 => 7
  | 15, 105 => 3
  | 225, 315 => 3
  | 30, 105 => 5
  | 135, 525 => 3
  | 60, 105 => 3
  | 90, 105 => 3
  | 3, 15 => 5
  | 48, 75 => 3
  | 198, 225 => 3
  | 63, 75 => 3
  | 63, 225 => 3
  | 6, 15 => 3
  | 36, 45 => 3
  | 12, 15 => 3
  | 27, 45 => 3
  | 2, 3 => 5
  | 5, 15 => 7
  | 65, 105 => 5
  | 8, 15 => 5
  | _, _ => 0

private def checkTree : Nat → Nat → Nat → Bool
  | 0, start, stride => leaf start stride
  | depth + 1, start, stride =>
    if leaf start stride then true
    else
      let p := radix start stride
      decide (0 < p) && (List.range p).all fun digit =>
        checkTree depth (start + stride*digit) (stride*p)

private theorem leaf_sound (start stride u : Nat) (h : leaf start stride = true) :
    ∃ r ∈ rows, (start + stride*u) % r.period = r.residue := by
  obtain ⟨r, mem, good⟩ := List.any_eq_true.mp h
  have ⟨step, initial⟩ := Bool.and_eq_true_iff.mp good
  refine ⟨r, mem, ?_⟩
  rw [Nat.add_mod, Nat.mul_mod, beq_iff_eq.mp step, Nat.zero_mul, Nat.zero_mod,
    Nat.add_zero, Nat.mod_mod, beq_iff_eq.mp initial]

private theorem sound (depth start stride u : Nat) (h : checkTree depth start stride = true) :
    ∃ r ∈ rows, (start + stride*u) % r.period = r.residue := by
  induction depth generalizing start stride u with
  | zero => exact leaf_sound start stride u h
  | succ depth ih =>
    simp only [checkTree] at h
    split at h
    next hl => exact leaf_sound start stride u hl
    next _ =>
      let p := radix start stride
      have ⟨pos, all⟩ := Bool.and_eq_true_iff.mp h
      have hp : 0 < p := of_decide_eq_true pos
      have child := List.all_eq_true.mp all (u%p) (List.mem_range.mpr (Nat.mod_lt _ hp))
      have eqn : start+stride*u = (start+stride*(u%p))+(stride*p)*(u/p) := calc
        start+stride*u = start+stride*(u%p+p*(u/p)) :=
          congrArg (fun v => start+stride*v) (Nat.mod_add_div u p).symm
        _ = _ := by rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
      rw [eqn]
      exact ih (start+stride*(u%p)) (stride*p) (u/p) child

/-- Every natural exponent belongs to a marked progression. The finite
certificate visits 87 progressions and uses 44 source rows. -/
theorem covers (b : Nat) : ∃ r ∈ rows, b % r.period = r.residue := by
  have h : checkTree 6 0 1 = true := by decide
  simpa using sound 6 0 1 b h

end SunBaseNineCover

#print axioms SunBaseNineCover.source_data
#print axioms SunBaseNineCover.covers
