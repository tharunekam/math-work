prelude
import Init.Classical
import Init.Omega
import Init.Data.List.Count
import Init.Data.List.Range
import Init.Data.List.Nat
import Init.Data.Nat.Mod
import Init.Data.Fin

/-! Uniform local sieving for Sun's two odd restricted roots.
Each 42 by 9 exponent block contains two distinct second exponents for
which a first exponent survives all inert primes through 59. -/
namespace SunSieveWindows

/-- Each entry pairs a prime with its maximal number of hits in a 42-row window. -/
def primeCaps : List (Nat × Nat) :=
  [(7,14), (11,9), (19,5), (23,4), (31,3), (43,2), (47,2), (59,2)]

private def inverseNine : Nat := 69100259134

private def hit (m p i : Nat) : Bool := 9^i % p == m % p

private def table (pc : Nat × Nat) : Bool :=
  decide (1 < pc.1) && (9*inverseNine%pc.1 == 1) &&
    (List.range pc.1).all fun t => decide ((List.range 42).countP (hit t pc.1) ≤ pc.2)

private theorem capacity7 : table (7,14)=true := by decide +kernel
private theorem capacity11 : table (11,9)=true := by decide +kernel
private theorem capacity19 : table (19,5)=true := by decide +kernel
private theorem capacity23 : table (23,4)=true := by decide +kernel
private theorem capacity31 : table (31,3)=true := by decide +kernel
private theorem capacity43 : table (43,2)=true := by decide +kernel
private theorem capacity47 : table (47,2)=true := by decide +kernel
private theorem capacity59 : table (59,2)=true := by decide +kernel

private theorem tables : primeCaps.all table = true := by
  simp [primeCaps,capacity7,capacity11,capacity19,capacity23,capacity31,capacity43,capacity47,capacity59]

private theorem count_or_le (l : List Nat) (f g : Nat → Bool) :
    l.countP (fun i => f i || g i) ≤ l.countP f + l.countP g := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.countP_cons]
    cases f i <;> cases g i <;> simp <;> omega

private def blocked (rows : List (Nat × Nat)) (m i : Nat) : Bool :=
  rows.any fun row => hit m row.1 i

private theorem cover_le (m : Nat) (rows : List (Nat × Nat))
    (incl : ∀ pc ∈ rows, pc ∈ primeCaps) :
    (List.range 42).countP (blocked rows m) ≤ (rows.map Prod.snd).sum := by
  induction rows with
  | nil => simp [blocked]
  | cons pc rows ih =>
    have ht := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp tables pc (incl pc (by simp)))).2
    have pos := of_decide_eq_true (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp tables pc (incl pc (by simp)))).1).1
    have hc : (List.range 42).countP (hit (m%pc.1) pc.1) ≤ pc.2 := of_decide_eq_true
      (List.all_eq_true.mp ht (m%pc.1) (List.mem_range.mpr (Nat.mod_lt _ (by omega))))
    have pe : hit (m%pc.1) pc.1 = hit m pc.1 := by
      funext i
      simp [hit]
    rw [pe] at hc
    have tail := ih (fun q h => incl q (by simp [h]))
    exact Nat.le_trans (count_or_le _ (hit m pc.1) (blocked rows m)) (Nat.add_le_add hc tail)

private theorem escape (m : Nat) : ∃ i < 42, ∀ pc ∈ primeCaps, 9^i%pc.1 ≠ m%pc.1 := by
  apply Classical.byContradiction
  intro no
  have all : ∀ i ∈ List.range 42, blocked primeCaps m i = true := by
    intro i hi
    apply Classical.byContradiction
    intro fail
    apply no
    refine ⟨i,List.mem_range.mp hi,?_⟩
    intro pc hp he
    apply fail
    exact List.any_eq_true.mpr ⟨pc,hp,beq_iff_eq.mpr he⟩
  have hc := List.countP_eq_length.mpr all
  have le := cover_le m primeCaps (fun _ h => h)
  rw [hc,List.length_range] at le
  have sum : (primeCaps.map Prod.snd).sum = 41 := by decide
  omega

/-- Every 42 consecutive first exponents contain a power avoiding the
divisibility target at all eight primes, for an arbitrary common target. -/
theorem escape_window (m start : Nat) :
    ∃ i < 42, ∀ pc ∈ primeCaps, 9^(start+i)%pc.1 ≠ m%pc.1 := by
  obtain ⟨i,hi,free⟩ := escape (m*inverseNine^start)
  refine ⟨i,hi,?_⟩
  intro pc hpc he
  apply free pc hpc
  have row := List.all_eq_true.mp tables pc hpc
  have hpair := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp row).1)
  have pos := of_decide_eq_true hpair.1
  have hInv : (9*inverseNine)%pc.1=1 := beq_iff_eq.mp hpair.2
  have hunit : (9*inverseNine)^start%pc.1=1 := by
    rw [Nat.pow_mod, hInv, Nat.one_pow, Nat.mod_eq_of_lt pos]
  have eqn : (9^(start+i)*inverseNine^start)%pc.1 = (m*inverseNine^start)%pc.1 := by
    rw [Nat.mul_mod, he, ← Nat.mul_mod]
  rw [Nat.pow_add, Nat.mul_right_comm, ← Nat.mul_pow,
    Nat.mul_mod, hunit, Nat.one_mul, Nat.mod_mod] at eqn
  exact eqn

#print axioms escape_window
end SunSieveWindows
