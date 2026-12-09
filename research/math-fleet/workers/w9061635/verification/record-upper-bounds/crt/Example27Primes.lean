import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

namespace WilsonConcrete

private theorem prime_divisor_mem {q : ℕ} (hq : q.Prime) (xs : List ℕ)
    (pr : ∀ p ∈ xs,p.Prime) (div : q ∣ xs.prod) : q ∈ xs := by
  induction xs with
  | nil =>
    have impossible : q ∣ 1 := by simpa using div
    exact (hq.not_dvd_one impossible).elim
  | cons x xs ih =>
    rw [List.prod_cons] at div
    rcases hq.dvd_mul.mp div with hx | hxs
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (pr x (by simp))).mp hx
      simp [eq]
    · exact List.mem_cons_of_mem _ (ih (fun p h => pr p (List.mem_cons_of_mem _ h)) hxs)

private theorem zmod_binary_power {d : ℕ} (a : ZMod (d+1)) (k : ℕ) :
    a^k=npowBinRec k a := by
  change npowRecAuto k a = npowBinRecAuto k a
  rw [npowRec_eq_npowBinRec]

private theorem prime_from_binary_lucas {d : ℕ} (a : ZMod (d+1)) (xs : List ℕ)
    (factor : xs.prod=d) (pr : ∀ p ∈ xs,p.Prime)
    (fermat : npowBinRec d a=1)
    (steps : xs.toFinset.filter (fun q => npowBinRec (d/q) a=1)=∅) :
    (d+1).Prime := by
  apply lucas_primality (d+1) a
  · simpa only [Nat.add_sub_cancel,zmod_binary_power] using fermat
  · intro q hq div
    have dv : q ∣ xs.prod := by simpa only [factor,Nat.add_sub_cancel] using div
    have mem := prime_divisor_mem hq xs pr dv
    rw [Nat.add_sub_cancel,zmod_binary_power]
    intro eq
    have bad : q ∈ xs.toFinset.filter (fun t => npowBinRec (d/t) a=1) :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr mem,eq⟩
    rw [steps] at bad
    exact Finset.notMem_empty _ bad

theorem prime_2 : Nat.Prime 2 := by decide +kernel

theorem prime_3 : Nat.Prime 3 := by decide +kernel

theorem prime_5 : Nat.Prime 5 := by decide +kernel

theorem prime_29 : Nat.Prime 29 := by decide +kernel

theorem prime_191 : Nat.Prime 191 := by decide +kernel

theorem prime_353 : Nat.Prime 353 := by decide +kernel

theorem prime_409 : Nat.Prime 409 := by decide +kernel

theorem prime_557 : Nat.Prime 557 := by decide +kernel

theorem prime_1117 : Nat.Prime 1117 := by decide +kernel

theorem prime_1319 : Nat.Prime 1319 := by decide +kernel

theorem prime_1321 : Nat.Prime 1321 := by decide +kernel

theorem prime_2539 : Nat.Prime 2539 := by decide +kernel

theorem prime_25391 : Nat.Prime 25391 :=
  prime_from_binary_lucas (d:=25390) 7 [2,5,2539]
    (by decide +kernel) (by simp [prime_2,prime_5,prime_2539])
    (by decide +kernel) (by decide +kernel)

theorem prime_6753281 : Nat.Prime 6753281 :=
  prime_from_binary_lucas (d:=6753280) 3 [2,2,2,2,2,2,2,2,2,2,5,1319]
    (by decide +kernel) (by simp [prime_2,prime_5,prime_1319])
    (by decide +kernel) (by decide +kernel)

theorem prime_45616073 : Nat.Prime 45616073 :=
  prime_from_binary_lucas (d:=45616072) 3 [2,2,2,29,353,557]
    (by decide +kernel) (by simp [prime_2,prime_29,prime_353,prime_557])
    (by decide +kernel) (by decide +kernel)

theorem prime_384385716061 : Nat.Prime 384385716061 :=
  prime_from_binary_lucas (d:=384385716060) 6 [2,2,3,5,191,1321,25391]
    (by decide +kernel) (by simp [prime_2,prime_3,prime_5,prime_191,prime_1321,prime_25391])
    (by decide +kernel) (by decide +kernel)

theorem prime_691894288909801 : Nat.Prime 691894288909801 :=
  prime_from_binary_lucas (d:=691894288909800) 7 [2,2,2,3,3,5,5,384385716061]
    (by decide +kernel) (by simp [prime_2,prime_3,prime_5,prime_384385716061])
    (by decide +kernel) (by decide +kernel)

theorem prime_4928930545368209 : Nat.Prime 4928930545368209 :=
  prime_from_binary_lucas (d:=4928930545368208) 3 [2,2,2,2,6753281,45616073]
    (by decide +kernel) (by simp [prime_2,prime_6753281,prime_45616073])
    (by decide +kernel) (by decide +kernel)

theorem prime_12095595558333584887 : Nat.Prime 12095595558333584887 :=
  prime_from_binary_lucas (d:=12095595558333584886) 5 [2,3,409,4928930545368209]
    (by decide +kernel) (by simp [prime_2,prime_3,prime_409,prime_4928930545368209])
    (by decide +kernel) (by decide +kernel)

theorem prime_13911226572820458907 : Nat.Prime 13911226572820458907 :=
  prime_from_binary_lucas (d:=13911226572820458906) 2 [2,3,3,1117,691894288909801]
    (by decide +kernel) (by simp [prime_2,prime_3,prime_1117,prime_691894288909801])
    (by decide +kernel) (by decide +kernel)

#print axioms prime_12095595558333584887
#print axioms prime_13911226572820458907
end WilsonConcrete
