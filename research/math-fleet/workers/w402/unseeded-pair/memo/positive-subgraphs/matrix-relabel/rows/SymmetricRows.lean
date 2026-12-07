import Init

namespace W402.SymmetricRows

private def copies : Nat → Nat
  | 0 => 0
  | n+1 => 1 + 2097152 * copies n

private theorem copies_succ (word n : Nat) :
    word * copies (n+1) = word + (word * copies n) * 2097152 := by
  rw [copies, Nat.mul_add, Nat.mul_one]
  ac_rfl

private theorem low (word n k : Nat) (small : word < 2097152) (inside : k < 21) :
    (word * copies (n+1)).testBit k = word.testBit k := by
  have eq : (word * copies (n+1)) % 2^21 = word := by
    rw [copies_succ]
    change (word + word * copies n * 2097152) % 2097152 = word
    omega
  have hit := congrArg (fun value : Nat => value.testBit k) eq
  change ((word * copies (n+1)) % 2^21).testBit k = word.testBit k at hit
  simpa only [Nat.testBit_mod_two_pow, decide_eq_true inside, Bool.true_and] using hit

private theorem drop (word n : Nat) (small : word < 2097152) :
    (word * copies (n+1)) >>> 21 = word * copies n := by
  rw [Nat.shiftRight_eq_div_pow, copies_succ]
  change (word + word * copies n * 2097152) / 2097152 = word * copies n
  omega

theorem copy_bit (word n place k : Nat) (small : word < 2097152)
    (present : place < n) (inside : k < 21) :
    (word * copies n).testBit (21*place+k) = word.testBit k := by
  induction place generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simpa only [Nat.mul_zero, Nat.zero_add] using low word n k small inside
  | succ place ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [show 21*(place+1)+k = 21+(21*place+k) by omega,
        ← Nat.testBit_shiftRight, drop word n small]
      exact ih n (by omega)

private def diagonal : Nat := 0x100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001
private def multiplier : Nat := 0x1000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001

private theorem multiplier_spec : multiplier = copies 21 := by decide +kernel

private theorem diagonal_spec : ∀ p : Fin 484,
    diagonal.testBit p.val = decide (p.val % 22 = 0 ∧ p.val / 22 < 21) := by
  decide +kernel

def scatter (word : Nat) : Nat := (word * multiplier) &&& diagonal

theorem scatter_bit (word p : Nat) (small : word < 2097152) (bound : p < 484) :
    (scatter word).testBit p =
      (decide (p%22 = 0 ∧ p/22 < 21) && word.testBit (p/22)) := by
  have marker := diagonal_spec ⟨p,bound⟩
  change diagonal.testBit p = decide (p%22 = 0 ∧ p/22 < 21) at marker
  rw [scatter, Nat.testBit_and, marker]
  by_cases selected : p%22 = 0 ∧ p/22 < 21
  · simp only [decide_eq_true selected, Bool.and_true, Bool.true_and]
    rw [multiplier_spec]
    have hit := copy_bit word 21 (p/22) (p/22) small selected.2 selected.2
    simpa only [show 21*(p/22)+(p/22) = p by omega] using hit
  · simp only [decide_eq_false selected, Bool.and_false, Bool.false_and]

private theorem high_false (word k : Nat) (small : word < 2097152) (outside : 21 ≤ k) :
    word.testBit k = false := by
  have eq : word % 2^21 = word := Nat.mod_eq_of_lt small
  have hit := congrArg (fun x : Nat => x.testBit k) eq
  change (word % 2^21).testBit k = word.testBit k at hit
  simpa only [Nat.testBit_mod_two_pow, decide_eq_false (by omega : ¬ k<21), Bool.false_and] using hit.symm

private theorem shifted_row_bit (word pos i j : Nat) (small : word < 2097152) (hj : j<22) :
    (word <<< (22*pos)).testBit (22*i+j) = (decide (i=pos) && word.testBit j) := by
  rw [Nat.testBit_shiftLeft]
  by_cases same : i=pos
  · subst i
    simp only [decide_eq_true (by omega : 22*pos+j ≥ 22*pos), decide_eq_true (rfl : pos=pos),
      Bool.true_and, show 22*pos+j-22*pos=j by omega]
  · simp only [decide_eq_false same, Bool.false_and]
    by_cases before : 22*i+j < 22*pos
    · simp only [decide_eq_false (by omega : ¬ 22*i+j≥22*pos), Bool.false_and]
    · rw [high_false word _ small (by omega)]
      exact Bool.and_false _

private theorem shifted_column_bit (word pos i j : Nat) (small : word < 2097152)
    (hp : pos < 22) (hi : i < 22) (hj : j < 22) :
    ((scatter word) <<< pos).testBit (22*i+j) = (decide (j=pos) && word.testBit i) := by
  rw [Nat.testBit_shiftLeft]
  by_cases before : 22*i+j < pos
  · have different : j ≠ pos := by omega
    simp only [decide_eq_false (by omega : ¬ 22*i+j≥pos), decide_eq_false different, Bool.false_and]
  · rw [decide_eq_true (by omega : 22*i+j≥pos), Bool.true_and,
      scatter_bit word _ small (by omega)]
    by_cases same : j=pos
    · subst j
      rw [show 22*i+pos-pos = 22*i by omega]
      simp only [show (22*i)%22=0 by omega, show (22*i)/22=i by omega,
        decide_eq_true (rfl : pos=pos), Bool.true_and]
      by_cases live : i<21
      · have selected : 0=0 ∧ i<21 := ⟨rfl,live⟩
        simp only [decide_eq_true selected, Bool.true_and]
      · rw [high_false word i small (by omega), Bool.and_false]
    · have absent : ¬ ((22*i+j-pos)%22=0 ∧ (22*i+j-pos)/22<21) := by omega
      simp only [decide_eq_false same, decide_eq_false absent, Bool.false_and]

def star (pos word : Nat) : Nat := (word <<< (22*pos)) ||| ((scatter word) <<< pos)

theorem star_bit (pos i j : Fin 22) (word : Nat) (small : word < 2097152) :
    (star pos.val word).testBit (22*i.val+j.val) =
      ((decide (i.val=pos.val) && word.testBit j.val) || (decide (j.val=pos.val) && word.testBit i.val)) := by
  rw [star, Nat.testBit_or, shifted_row_bit word pos.val i.val j.val small j.isLt,
    shifted_column_bit word pos.val i.val j.val small pos.isLt i.isLt j.isLt]

theorem star_symmetric (pos i j : Fin 22) (word : Nat) (small : word < 2097152) :
    (star pos.val word).testBit (22*i.val+j.val) = (star pos.val word).testBit (22*j.val+i.val) := by
  rw [star_bit pos i j word small, star_bit pos j i word small, Bool.or_comm]

def assemble (rows : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => assemble rows n ||| star (n%22) (rows n % 2097152)

theorem assembled_symmetric (rows : Nat → Nat) (count : Nat) (i j : Fin 22) :
    (assemble rows count).testBit (22*i.val+j.val) = (assemble rows count).testBit (22*j.val+i.val) := by
  induction count with
  | zero => simp only [assemble, Nat.zero_testBit]
  | succ n ih =>
    have mirror := star_symmetric ⟨n%22,Nat.mod_lt _ (by decide)⟩ i j (rows n%2097152)
      (Nat.mod_lt _ (by decide))
    change (star (n%22) (rows n%2097152)).testBit (22*i.val+j.val) =
      (star (n%22) (rows n%2097152)).testBit (22*j.val+i.val) at mirror
    simp only [assemble, Nat.testBit_or, ih, mirror]

end W402.SymmetricRows

#print axioms W402.SymmetricRows.copy_bit
#print axioms W402.SymmetricRows.scatter_bit
#print axioms W402.SymmetricRows.star_bit
#print axioms W402.SymmetricRows.star_symmetric
#print axioms W402.SymmetricRows.assembled_symmetric
