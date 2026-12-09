import SharpPrimes01

namespace Sierpinski.SharpLower

theorem prime331 : Nat.Prime 331 := by
  have factors : ∀ t ∈ ([2,3,5,11] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime5,prime11⟩
  apply lucas_primality 331 (3 : ZMod 331)
  · exact ModularPowerBits.certified [false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,5,11] : List ℕ) factors hd
    have neq2 : (3 : ZMod 331)^((331-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 331)^((331-1)/2 : ℕ)=(330 : ZMod 331) :=
        ModularPowerBits.certified [true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (3 : ZMod 331)^((331-1)/3 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 331)^((331-1)/3 : ℕ)=(299 : ZMod 331) :=
        ModularPowerBits.certified [false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (3 : ZMod 331)^((331-1)/5 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 331)^((331-1)/5 : ℕ)=(64 : ZMod 331) :=
        ModularPowerBits.certified [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq11 : (3 : ZMod 331)^((331-1)/11 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 331)^((331-1)/11 : ℕ)=(270 : ZMod 331) :=
        ModularPowerBits.certified [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,5,11] : List ℕ), (3 : ZMod 331)^((331-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq5,neq11⟩
    exact test q memb

theorem prime433 : Nat.Prime 433 := by
  have factors : ∀ t ∈ ([2,2,2,2,3,3,3] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime2,prime2,prime3,prime3,prime3⟩
  apply lucas_primality 433 (5 : ZMod 433)
  · exact ModularPowerBits.certified [false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,2,2,3,3,3] : List ℕ) factors hd
    have neq2 : (5 : ZMod 433)^((433-1)/2 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 433)^((433-1)/2 : ℕ)=(432 : ZMod 433) :=
        ModularPowerBits.certified [false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (5 : ZMod 433)^((433-1)/3 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 433)^((433-1)/3 : ℕ)=(198 : ZMod 433) :=
        ModularPowerBits.certified [false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,2,2,3,3,3] : List ℕ), (5 : ZMod 433)^((433-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq2,neq2,neq3,neq3,neq3⟩
    exact test q memb

theorem prime443 : Nat.Prime 443 := by
  have factors : ∀ t ∈ ([2,13,17] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime13,prime17⟩
  apply lucas_primality 443 (2 : ZMod 443)
  · exact ModularPowerBits.certified [false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,13,17] : List ℕ) factors hd
    have neq2 : (2 : ZMod 443)^((443-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 443)^((443-1)/2 : ℕ)=(442 : ZMod 443) :=
        ModularPowerBits.certified [true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq13 : (2 : ZMod 443)^((443-1)/13 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 443)^((443-1)/13 : ℕ)=(35 : ZMod 443) :=
        ModularPowerBits.certified [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq17 : (2 : ZMod 443)^((443-1)/17 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 443)^((443-1)/17 : ℕ)=(123 : ZMod 443) :=
        ModularPowerBits.certified [false,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,13,17] : List ℕ), (2 : ZMod 443)^((443-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq13,neq17⟩
    exact test q memb

theorem prime631 : Nat.Prime 631 := by
  have factors : ∀ t ∈ ([2,3,3,5,7] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime3,prime5,prime7⟩
  apply lucas_primality 631 (3 : ZMod 631)
  · exact ModularPowerBits.certified [false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,3,5,7] : List ℕ) factors hd
    have neq2 : (3 : ZMod 631)^((631-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 631)^((631-1)/2 : ℕ)=(630 : ZMod 631) :=
        ModularPowerBits.certified [true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (3 : ZMod 631)^((631-1)/3 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 631)^((631-1)/3 : ℕ)=(587 : ZMod 631) :=
        ModularPowerBits.certified [false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (3 : ZMod 631)^((631-1)/5 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 631)^((631-1)/5 : ℕ)=(242 : ZMod 631) :=
        ModularPowerBits.certified [false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (3 : ZMod 631)^((631-1)/7 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 631)^((631-1)/7 : ℕ)=(269 : ZMod 631) :=
        ModularPowerBits.certified [false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,3,5,7] : List ℕ), (3 : ZMod 631)^((631-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq3,neq5,neq7⟩
    exact test q memb

theorem prime643 : Nat.Prime 643 := by
  have factors : ∀ t ∈ ([2,3,107] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime107⟩
  apply lucas_primality 643 (11 : ZMod 643)
  · exact ModularPowerBits.certified [false,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,107] : List ℕ) factors hd
    have neq2 : (11 : ZMod 643)^((643-1)/2 : ℕ) ≠ 1 := by
      have eval : (11 : ZMod 643)^((643-1)/2 : ℕ)=(642 : ZMod 643) :=
        ModularPowerBits.certified [true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (11 : ZMod 643)^((643-1)/3 : ℕ) ≠ 1 := by
      have eval : (11 : ZMod 643)^((643-1)/3 : ℕ)=(465 : ZMod 643) :=
        ModularPowerBits.certified [false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq107 : (11 : ZMod 643)^((643-1)/107 : ℕ) ≠ 1 := by
      have eval : (11 : ZMod 643)^((643-1)/107 : ℕ)=(96 : ZMod 643) :=
        ModularPowerBits.certified [false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,107] : List ℕ), (11 : ZMod 643)^((643-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq107⟩
    exact test q memb

theorem prime677 : Nat.Prime 677 := by
  have factors : ∀ t ∈ ([2,2,13,13] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime13,prime13⟩
  apply lucas_primality 677 (2 : ZMod 677)
  · exact ModularPowerBits.certified [false,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,13,13] : List ℕ) factors hd
    have neq2 : (2 : ZMod 677)^((677-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 677)^((677-1)/2 : ℕ)=(676 : ZMod 677) :=
        ModularPowerBits.certified [false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq13 : (2 : ZMod 677)^((677-1)/13 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 677)^((677-1)/13 : ℕ)=(362 : ZMod 677) :=
        ModularPowerBits.certified [false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,13,13] : List ℕ), (2 : ZMod 677)^((677-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq13,neq13⟩
    exact test q memb

theorem prime691 : Nat.Prime 691 := by
  have factors : ∀ t ∈ ([2,3,5,23] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime5,prime23⟩
  apply lucas_primality 691 (3 : ZMod 691)
  · exact ModularPowerBits.certified [false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,5,23] : List ℕ) factors hd
    have neq2 : (3 : ZMod 691)^((691-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 691)^((691-1)/2 : ℕ)=(690 : ZMod 691) :=
        ModularPowerBits.certified [true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (3 : ZMod 691)^((691-1)/3 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 691)^((691-1)/3 : ℕ)=(437 : ZMod 691) :=
        ModularPowerBits.certified [false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (3 : ZMod 691)^((691-1)/5 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 691)^((691-1)/5 : ℕ)=(132 : ZMod 691) :=
        ModularPowerBits.certified [false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq23 : (3 : ZMod 691)^((691-1)/23 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 691)^((691-1)/23 : ℕ)=(271 : ZMod 691) :=
        ModularPowerBits.certified [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,5,23] : List ℕ), (3 : ZMod 691)^((691-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq5,neq23⟩
    exact test q memb

theorem prime769 : Nat.Prime 769 := by
  have factors : ∀ t ∈ ([2,2,2,2,2,2,2,2,3] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime3⟩
  apply lucas_primality 769 (11 : ZMod 769)
  · exact ModularPowerBits.certified [false,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,2,2,2,2,2,2,3] : List ℕ) factors hd
    have neq2 : (11 : ZMod 769)^((769-1)/2 : ℕ) ≠ 1 := by
      have eval : (11 : ZMod 769)^((769-1)/2 : ℕ)=(768 : ZMod 769) :=
        ModularPowerBits.certified [false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (11 : ZMod 769)^((769-1)/3 : ℕ) ≠ 1 := by
      have eval : (11 : ZMod 769)^((769-1)/3 : ℕ)=(360 : ZMod 769) :=
        ModularPowerBits.certified [false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,2,2,2,2,2,2,3] : List ℕ), (11 : ZMod 769)^((769-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq2,neq2,neq2,neq2,neq2,neq2,neq3⟩
    exact test q memb

theorem prime809 : Nat.Prime 809 := by
  have factors : ∀ t ∈ ([2,2,2,101] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime2,prime101⟩
  apply lucas_primality 809 (3 : ZMod 809)
  · exact ModularPowerBits.certified [false,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,2,101] : List ℕ) factors hd
    have neq2 : (3 : ZMod 809)^((809-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 809)^((809-1)/2 : ℕ)=(808 : ZMod 809) :=
        ModularPowerBits.certified [false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq101 : (3 : ZMod 809)^((809-1)/101 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 809)^((809-1)/101 : ℕ)=(89 : ZMod 809) :=
        ModularPowerBits.certified [false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,2,101] : List ℕ), (3 : ZMod 809)^((809-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq2,neq101⟩
    exact test q memb

theorem prime887 : Nat.Prime 887 := by
  have factors : ∀ t ∈ ([2,443] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime443⟩
  apply lucas_primality 887 (5 : ZMod 887)
  · exact ModularPowerBits.certified [false,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,443] : List ℕ) factors hd
    have neq2 : (5 : ZMod 887)^((887-1)/2 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 887)^((887-1)/2 : ℕ)=(886 : ZMod 887) :=
        ModularPowerBits.certified [true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq443 : (5 : ZMod 887)^((887-1)/443 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 887)^((887-1)/443 : ℕ)=(25 : ZMod 887) :=
        ModularPowerBits.certified [false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,443] : List ℕ), (5 : ZMod 887)^((887-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq443⟩
    exact test q memb

theorem prime997 : Nat.Prime 997 := by
  have factors : ∀ t ∈ ([2,2,3,83] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime3,prime83⟩
  apply lucas_primality 997 (7 : ZMod 997)
  · exact ModularPowerBits.certified [false,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,3,83] : List ℕ) factors hd
    have neq2 : (7 : ZMod 997)^((997-1)/2 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 997)^((997-1)/2 : ℕ)=(996 : ZMod 997) :=
        ModularPowerBits.certified [false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (7 : ZMod 997)^((997-1)/3 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 997)^((997-1)/3 : ℕ)=(304 : ZMod 997) :=
        ModularPowerBits.certified [false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq83 : (7 : ZMod 997)^((997-1)/83 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 997)^((997-1)/83 : ℕ)=(9 : ZMod 997) :=
        ModularPowerBits.certified [false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,3,83] : List ℕ), (7 : ZMod 997)^((997-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq3,neq83⟩
    exact test q memb

theorem prime1171 : Nat.Prime 1171 := by
  have factors : ∀ t ∈ ([2,3,3,5,13] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime3,prime5,prime13⟩
  apply lucas_primality 1171 (2 : ZMod 1171)
  · exact ModularPowerBits.certified [false,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,3,5,13] : List ℕ) factors hd
    have neq2 : (2 : ZMod 1171)^((1171-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1171)^((1171-1)/2 : ℕ)=(1170 : ZMod 1171) :=
        ModularPowerBits.certified [true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (2 : ZMod 1171)^((1171-1)/3 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1171)^((1171-1)/3 : ℕ)=(420 : ZMod 1171) :=
        ModularPowerBits.certified [false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (2 : ZMod 1171)^((1171-1)/5 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1171)^((1171-1)/5 : ℕ)=(70 : ZMod 1171) :=
        ModularPowerBits.certified [false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq13 : (2 : ZMod 1171)^((1171-1)/13 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1171)^((1171-1)/13 : ℕ)=(166 : ZMod 1171) :=
        ModularPowerBits.certified [false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,3,5,13] : List ℕ), (2 : ZMod 1171)^((1171-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq3,neq5,neq13⟩
    exact test q memb

theorem prime1571 : Nat.Prime 1571 := by
  have factors : ∀ t ∈ ([2,5,157] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime5,prime157⟩
  apply lucas_primality 1571 (2 : ZMod 1571)
  · exact ModularPowerBits.certified [false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,5,157] : List ℕ) factors hd
    have neq2 : (2 : ZMod 1571)^((1571-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1571)^((1571-1)/2 : ℕ)=(1570 : ZMod 1571) :=
        ModularPowerBits.certified [true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (2 : ZMod 1571)^((1571-1)/5 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1571)^((1571-1)/5 : ℕ)=(746 : ZMod 1571) :=
        ModularPowerBits.certified [false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq157 : (2 : ZMod 1571)^((1571-1)/157 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1571)^((1571-1)/157 : ℕ)=(1024 : ZMod 1571) :=
        ModularPowerBits.certified [false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,5,157] : List ℕ), (2 : ZMod 1571)^((1571-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq5,neq157⟩
    exact test q memb

theorem prime1693 : Nat.Prime 1693 := by
  have factors : ∀ t ∈ ([2,2,3,3,47] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime3,prime3,prime47⟩
  apply lucas_primality 1693 (2 : ZMod 1693)
  · exact ModularPowerBits.certified [false,false,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,3,3,47] : List ℕ) factors hd
    have neq2 : (2 : ZMod 1693)^((1693-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1693)^((1693-1)/2 : ℕ)=(1692 : ZMod 1693) :=
        ModularPowerBits.certified [false,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (2 : ZMod 1693)^((1693-1)/3 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1693)^((1693-1)/3 : ℕ)=(1259 : ZMod 1693) :=
        ModularPowerBits.certified [false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq47 : (2 : ZMod 1693)^((1693-1)/47 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1693)^((1693-1)/47 : ℕ)=(642 : ZMod 1693) :=
        ModularPowerBits.certified [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,3,3,47] : List ℕ), (2 : ZMod 1693)^((1693-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq3,neq3,neq47⟩
    exact test q memb

theorem prime1889 : Nat.Prime 1889 := by
  have factors : ∀ t ∈ ([2,2,2,2,2,59] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime59⟩
  apply lucas_primality 1889 (3 : ZMod 1889)
  · exact ModularPowerBits.certified [false,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,2,2,2,59] : List ℕ) factors hd
    have neq2 : (3 : ZMod 1889)^((1889-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 1889)^((1889-1)/2 : ℕ)=(1888 : ZMod 1889) :=
        ModularPowerBits.certified [false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq59 : (3 : ZMod 1889)^((1889-1)/59 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 1889)^((1889-1)/59 : ℕ)=(1719 : ZMod 1889) :=
        ModularPowerBits.certified [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,2,2,2,59] : List ℕ), (3 : ZMod 1889)^((1889-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq2,neq2,neq2,neq59⟩
    exact test q memb

theorem prime1901 : Nat.Prime 1901 := by
  have factors : ∀ t ∈ ([2,2,5,5,19] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime5,prime5,prime19⟩
  apply lucas_primality 1901 (2 : ZMod 1901)
  · exact ModularPowerBits.certified [false,false,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,5,5,19] : List ℕ) factors hd
    have neq2 : (2 : ZMod 1901)^((1901-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1901)^((1901-1)/2 : ℕ)=(1900 : ZMod 1901) :=
        ModularPowerBits.certified [false,true,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (2 : ZMod 1901)^((1901-1)/5 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1901)^((1901-1)/5 : ℕ)=(1126 : ZMod 1901) :=
        ModularPowerBits.certified [false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq19 : (2 : ZMod 1901)^((1901-1)/19 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1901)^((1901-1)/19 : ℕ)=(1233 : ZMod 1901) :=
        ModularPowerBits.certified [false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,5,5,19] : List ℕ), (2 : ZMod 1901)^((1901-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq5,neq5,neq19⟩
    exact test q memb

theorem prime1999 : Nat.Prime 1999 := by
  have factors : ∀ t ∈ ([2,3,3,3,37] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime3,prime3,prime37⟩
  apply lucas_primality 1999 (3 : ZMod 1999)
  · exact ModularPowerBits.certified [false,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,3,3,37] : List ℕ) factors hd
    have neq2 : (3 : ZMod 1999)^((1999-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 1999)^((1999-1)/2 : ℕ)=(1998 : ZMod 1999) :=
        ModularPowerBits.certified [true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (3 : ZMod 1999)^((1999-1)/3 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 1999)^((1999-1)/3 : ℕ)=(808 : ZMod 1999) :=
        ModularPowerBits.certified [false,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq37 : (3 : ZMod 1999)^((1999-1)/37 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 1999)^((1999-1)/37 : ℕ)=(1309 : ZMod 1999) :=
        ModularPowerBits.certified [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,3,3,37] : List ℕ), (3 : ZMod 1999)^((1999-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq3,neq3,neq37⟩
    exact test q memb

theorem prime2089 : Nat.Prime 2089 := by
  have factors : ∀ t ∈ ([2,2,2,3,3,29] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime2,prime3,prime3,prime29⟩
  apply lucas_primality 2089 (7 : ZMod 2089)
  · exact ModularPowerBits.certified [false,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,2,3,3,29] : List ℕ) factors hd
    have neq2 : (7 : ZMod 2089)^((2089-1)/2 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 2089)^((2089-1)/2 : ℕ)=(2088 : ZMod 2089) :=
        ModularPowerBits.certified [false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (7 : ZMod 2089)^((2089-1)/3 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 2089)^((2089-1)/3 : ℕ)=(1262 : ZMod 2089) :=
        ModularPowerBits.certified [false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq29 : (7 : ZMod 2089)^((2089-1)/29 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 2089)^((2089-1)/29 : ℕ)=(914 : ZMod 2089) :=
        ModularPowerBits.certified [false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,2,3,3,29] : List ℕ), (7 : ZMod 2089)^((2089-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq2,neq3,neq3,neq29⟩
    exact test q memb

theorem prime2389 : Nat.Prime 2389 := by
  have factors : ∀ t ∈ ([2,2,3,199] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime3,prime199⟩
  apply lucas_primality 2389 (2 : ZMod 2389)
  · exact ModularPowerBits.certified [false,false,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,3,199] : List ℕ) factors hd
    have neq2 : (2 : ZMod 2389)^((2389-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 2389)^((2389-1)/2 : ℕ)=(2388 : ZMod 2389) :=
        ModularPowerBits.certified [false,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (2 : ZMod 2389)^((2389-1)/3 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 2389)^((2389-1)/3 : ℕ)=(689 : ZMod 2389) :=
        ModularPowerBits.certified [false,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq199 : (2 : ZMod 2389)^((2389-1)/199 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 2389)^((2389-1)/199 : ℕ)=(1707 : ZMod 2389) :=
        ModularPowerBits.certified [false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,3,199] : List ℕ), (2 : ZMod 2389)^((2389-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq3,neq199⟩
    exact test q memb

theorem prime2711 : Nat.Prime 2711 := by
  have factors : ∀ t ∈ ([2,5,271] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime5,prime271⟩
  apply lucas_primality 2711 (7 : ZMod 2711)
  · exact ModularPowerBits.certified [false,true,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,5,271] : List ℕ) factors hd
    have neq2 : (7 : ZMod 2711)^((2711-1)/2 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 2711)^((2711-1)/2 : ℕ)=(2710 : ZMod 2711) :=
        ModularPowerBits.certified [true,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (7 : ZMod 2711)^((2711-1)/5 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 2711)^((2711-1)/5 : ℕ)=(18 : ZMod 2711) :=
        ModularPowerBits.certified [false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq271 : (7 : ZMod 2711)^((2711-1)/271 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 2711)^((2711-1)/271 : ℕ)=(2604 : ZMod 2711) :=
        ModularPowerBits.certified [false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,5,271] : List ℕ), (7 : ZMod 2711)^((2711-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq5,neq271⟩
    exact test q memb

end Sierpinski.SharpLower
