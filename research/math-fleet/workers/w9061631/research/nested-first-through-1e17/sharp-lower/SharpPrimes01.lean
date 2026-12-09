import SharpPrimes00

namespace Sierpinski.SharpLower

theorem prime79 : Nat.Prime 79 := by
  have factors : ∀ t ∈ ([2,3,13] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime13⟩
  apply lucas_primality 79 (3 : ZMod 79)
  · exact ModularPowerBits.certified [false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,13] : List ℕ) factors hd
    have neq2 : (3 : ZMod 79)^((79-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 79)^((79-1)/2 : ℕ)=(78 : ZMod 79) :=
        ModularPowerBits.certified [true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (3 : ZMod 79)^((79-1)/3 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 79)^((79-1)/3 : ℕ)=(23 : ZMod 79) :=
        ModularPowerBits.certified [false,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq13 : (3 : ZMod 79)^((79-1)/13 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 79)^((79-1)/13 : ℕ)=(18 : ZMod 79) :=
        ModularPowerBits.certified [false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,13] : List ℕ), (3 : ZMod 79)^((79-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq13⟩
    exact test q memb

theorem prime83 : Nat.Prime 83 := by
  have factors : ∀ t ∈ ([2,41] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime41⟩
  apply lucas_primality 83 (2 : ZMod 83)
  · exact ModularPowerBits.certified [false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,41] : List ℕ) factors hd
    have neq2 : (2 : ZMod 83)^((83-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 83)^((83-1)/2 : ℕ)=(82 : ZMod 83) :=
        ModularPowerBits.certified [true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq41 : (2 : ZMod 83)^((83-1)/41 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 83)^((83-1)/41 : ℕ)=(4 : ZMod 83) :=
        ModularPowerBits.certified [false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,41] : List ℕ), (2 : ZMod 83)^((83-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq41⟩
    exact test q memb

theorem prime89 : Nat.Prime 89 := by
  have factors : ∀ t ∈ ([2,2,2,11] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime2,prime11⟩
  apply lucas_primality 89 (3 : ZMod 89)
  · exact ModularPowerBits.certified [false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,2,11] : List ℕ) factors hd
    have neq2 : (3 : ZMod 89)^((89-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 89)^((89-1)/2 : ℕ)=(88 : ZMod 89) :=
        ModularPowerBits.certified [false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq11 : (3 : ZMod 89)^((89-1)/11 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 89)^((89-1)/11 : ℕ)=(64 : ZMod 89) :=
        ModularPowerBits.certified [false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,2,11] : List ℕ), (3 : ZMod 89)^((89-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq2,neq11⟩
    exact test q memb

theorem prime97 : Nat.Prime 97 := by
  have factors : ∀ t ∈ ([2,2,2,2,2,3] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime3⟩
  apply lucas_primality 97 (5 : ZMod 97)
  · exact ModularPowerBits.certified [false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,2,2,2,3] : List ℕ) factors hd
    have neq2 : (5 : ZMod 97)^((97-1)/2 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 97)^((97-1)/2 : ℕ)=(96 : ZMod 97) :=
        ModularPowerBits.certified [false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (5 : ZMod 97)^((97-1)/3 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 97)^((97-1)/3 : ℕ)=(35 : ZMod 97) :=
        ModularPowerBits.certified [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,2,2,2,3] : List ℕ), (5 : ZMod 97)^((97-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq2,neq2,neq2,neq3⟩
    exact test q memb

theorem prime101 : Nat.Prime 101 := by
  have factors : ∀ t ∈ ([2,2,5,5] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime5,prime5⟩
  apply lucas_primality 101 (2 : ZMod 101)
  · exact ModularPowerBits.certified [false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,5,5] : List ℕ) factors hd
    have neq2 : (2 : ZMod 101)^((101-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 101)^((101-1)/2 : ℕ)=(100 : ZMod 101) :=
        ModularPowerBits.certified [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (2 : ZMod 101)^((101-1)/5 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 101)^((101-1)/5 : ℕ)=(95 : ZMod 101) :=
        ModularPowerBits.certified [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,5,5] : List ℕ), (2 : ZMod 101)^((101-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq5,neq5⟩
    exact test q memb

theorem prime103 : Nat.Prime 103 := by
  have factors : ∀ t ∈ ([2,3,17] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime17⟩
  apply lucas_primality 103 (5 : ZMod 103)
  · exact ModularPowerBits.certified [false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,17] : List ℕ) factors hd
    have neq2 : (5 : ZMod 103)^((103-1)/2 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 103)^((103-1)/2 : ℕ)=(102 : ZMod 103) :=
        ModularPowerBits.certified [true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (5 : ZMod 103)^((103-1)/3 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 103)^((103-1)/3 : ℕ)=(56 : ZMod 103) :=
        ModularPowerBits.certified [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq17 : (5 : ZMod 103)^((103-1)/17 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 103)^((103-1)/17 : ℕ)=(72 : ZMod 103) :=
        ModularPowerBits.certified [false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,17] : List ℕ), (5 : ZMod 103)^((103-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq17⟩
    exact test q memb

theorem prime107 : Nat.Prime 107 := by
  have factors : ∀ t ∈ ([2,53] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime53⟩
  apply lucas_primality 107 (2 : ZMod 107)
  · exact ModularPowerBits.certified [false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,53] : List ℕ) factors hd
    have neq2 : (2 : ZMod 107)^((107-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 107)^((107-1)/2 : ℕ)=(106 : ZMod 107) :=
        ModularPowerBits.certified [true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq53 : (2 : ZMod 107)^((107-1)/53 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 107)^((107-1)/53 : ℕ)=(4 : ZMod 107) :=
        ModularPowerBits.certified [false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,53] : List ℕ), (2 : ZMod 107)^((107-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq53⟩
    exact test q memb

theorem prime113 : Nat.Prime 113 := by
  have factors : ∀ t ∈ ([2,2,2,2,7] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime2,prime2,prime7⟩
  apply lucas_primality 113 (3 : ZMod 113)
  · exact ModularPowerBits.certified [false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,2,2,7] : List ℕ) factors hd
    have neq2 : (3 : ZMod 113)^((113-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 113)^((113-1)/2 : ℕ)=(112 : ZMod 113) :=
        ModularPowerBits.certified [false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (3 : ZMod 113)^((113-1)/7 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 113)^((113-1)/7 : ℕ)=(49 : ZMod 113) :=
        ModularPowerBits.certified [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,2,2,7] : List ℕ), (3 : ZMod 113)^((113-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq2,neq2,neq7⟩
    exact test q memb

theorem prime127 : Nat.Prime 127 := by
  have factors : ∀ t ∈ ([2,3,3,7] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime3,prime7⟩
  apply lucas_primality 127 (3 : ZMod 127)
  · exact ModularPowerBits.certified [false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,3,7] : List ℕ) factors hd
    have neq2 : (3 : ZMod 127)^((127-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 127)^((127-1)/2 : ℕ)=(126 : ZMod 127) :=
        ModularPowerBits.certified [true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (3 : ZMod 127)^((127-1)/3 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 127)^((127-1)/3 : ℕ)=(107 : ZMod 127) :=
        ModularPowerBits.certified [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (3 : ZMod 127)^((127-1)/7 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 127)^((127-1)/7 : ℕ)=(4 : ZMod 127) :=
        ModularPowerBits.certified [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,3,7] : List ℕ), (3 : ZMod 127)^((127-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq3,neq7⟩
    exact test q memb

theorem prime137 : Nat.Prime 137 := by
  have factors : ∀ t ∈ ([2,2,2,17] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime2,prime17⟩
  apply lucas_primality 137 (3 : ZMod 137)
  · exact ModularPowerBits.certified [false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,2,17] : List ℕ) factors hd
    have neq2 : (3 : ZMod 137)^((137-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 137)^((137-1)/2 : ℕ)=(136 : ZMod 137) :=
        ModularPowerBits.certified [false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq17 : (3 : ZMod 137)^((137-1)/17 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 137)^((137-1)/17 : ℕ)=(122 : ZMod 137) :=
        ModularPowerBits.certified [false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,2,17] : List ℕ), (3 : ZMod 137)^((137-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq2,neq17⟩
    exact test q memb

theorem prime151 : Nat.Prime 151 := by
  have factors : ∀ t ∈ ([2,3,5,5] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime5,prime5⟩
  apply lucas_primality 151 (6 : ZMod 151)
  · exact ModularPowerBits.certified [false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,5,5] : List ℕ) factors hd
    have neq2 : (6 : ZMod 151)^((151-1)/2 : ℕ) ≠ 1 := by
      have eval : (6 : ZMod 151)^((151-1)/2 : ℕ)=(150 : ZMod 151) :=
        ModularPowerBits.certified [true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (6 : ZMod 151)^((151-1)/3 : ℕ) ≠ 1 := by
      have eval : (6 : ZMod 151)^((151-1)/3 : ℕ)=(32 : ZMod 151) :=
        ModularPowerBits.certified [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (6 : ZMod 151)^((151-1)/5 : ℕ) ≠ 1 := by
      have eval : (6 : ZMod 151)^((151-1)/5 : ℕ)=(59 : ZMod 151) :=
        ModularPowerBits.certified [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,5,5] : List ℕ), (6 : ZMod 151)^((151-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq5,neq5⟩
    exact test q memb

theorem prime157 : Nat.Prime 157 := by
  have factors : ∀ t ∈ ([2,2,3,13] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime3,prime13⟩
  apply lucas_primality 157 (5 : ZMod 157)
  · exact ModularPowerBits.certified [false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,3,13] : List ℕ) factors hd
    have neq2 : (5 : ZMod 157)^((157-1)/2 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 157)^((157-1)/2 : ℕ)=(156 : ZMod 157) :=
        ModularPowerBits.certified [false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (5 : ZMod 157)^((157-1)/3 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 157)^((157-1)/3 : ℕ)=(12 : ZMod 157) :=
        ModularPowerBits.certified [false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq13 : (5 : ZMod 157)^((157-1)/13 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 157)^((157-1)/13 : ℕ)=(130 : ZMod 157) :=
        ModularPowerBits.certified [false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,3,13] : List ℕ), (5 : ZMod 157)^((157-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq3,neq13⟩
    exact test q memb

theorem prime163 : Nat.Prime 163 := by
  have factors : ∀ t ∈ ([2,3,3,3,3] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime3,prime3,prime3⟩
  apply lucas_primality 163 (2 : ZMod 163)
  · exact ModularPowerBits.certified [false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,3,3,3] : List ℕ) factors hd
    have neq2 : (2 : ZMod 163)^((163-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 163)^((163-1)/2 : ℕ)=(162 : ZMod 163) :=
        ModularPowerBits.certified [true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (2 : ZMod 163)^((163-1)/3 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 163)^((163-1)/3 : ℕ)=(104 : ZMod 163) :=
        ModularPowerBits.certified [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,3,3,3] : List ℕ), (2 : ZMod 163)^((163-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq3,neq3,neq3⟩
    exact test q memb

theorem prime191 : Nat.Prime 191 := by
  have factors : ∀ t ∈ ([2,5,19] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime5,prime19⟩
  apply lucas_primality 191 (19 : ZMod 191)
  · exact ModularPowerBits.certified [false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,5,19] : List ℕ) factors hd
    have neq2 : (19 : ZMod 191)^((191-1)/2 : ℕ) ≠ 1 := by
      have eval : (19 : ZMod 191)^((191-1)/2 : ℕ)=(190 : ZMod 191) :=
        ModularPowerBits.certified [true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (19 : ZMod 191)^((191-1)/5 : ℕ) ≠ 1 := by
      have eval : (19 : ZMod 191)^((191-1)/5 : ℕ)=(39 : ZMod 191) :=
        ModularPowerBits.certified [false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq19 : (19 : ZMod 191)^((191-1)/19 : ℕ) ≠ 1 := by
      have eval : (19 : ZMod 191)^((191-1)/19 : ℕ)=(52 : ZMod 191) :=
        ModularPowerBits.certified [false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,5,19] : List ℕ), (19 : ZMod 191)^((191-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq5,neq19⟩
    exact test q memb

theorem prime199 : Nat.Prime 199 := by
  have factors : ∀ t ∈ ([2,3,3,11] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime3,prime11⟩
  apply lucas_primality 199 (3 : ZMod 199)
  · exact ModularPowerBits.certified [false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,3,11] : List ℕ) factors hd
    have neq2 : (3 : ZMod 199)^((199-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 199)^((199-1)/2 : ℕ)=(198 : ZMod 199) :=
        ModularPowerBits.certified [true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (3 : ZMod 199)^((199-1)/3 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 199)^((199-1)/3 : ℕ)=(106 : ZMod 199) :=
        ModularPowerBits.certified [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq11 : (3 : ZMod 199)^((199-1)/11 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 199)^((199-1)/11 : ℕ)=(125 : ZMod 199) :=
        ModularPowerBits.certified [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,3,11] : List ℕ), (3 : ZMod 199)^((199-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq3,neq11⟩
    exact test q memb

theorem prime211 : Nat.Prime 211 := by
  have factors : ∀ t ∈ ([2,3,5,7] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime5,prime7⟩
  apply lucas_primality 211 (2 : ZMod 211)
  · exact ModularPowerBits.certified [false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,5,7] : List ℕ) factors hd
    have neq2 : (2 : ZMod 211)^((211-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 211)^((211-1)/2 : ℕ)=(210 : ZMod 211) :=
        ModularPowerBits.certified [true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (2 : ZMod 211)^((211-1)/3 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 211)^((211-1)/3 : ℕ)=(196 : ZMod 211) :=
        ModularPowerBits.certified [false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (2 : ZMod 211)^((211-1)/5 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 211)^((211-1)/5 : ℕ)=(107 : ZMod 211) :=
        ModularPowerBits.certified [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (2 : ZMod 211)^((211-1)/7 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 211)^((211-1)/7 : ℕ)=(171 : ZMod 211) :=
        ModularPowerBits.certified [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,5,7] : List ℕ), (2 : ZMod 211)^((211-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq5,neq7⟩
    exact test q memb

theorem prime227 : Nat.Prime 227 := by
  have factors : ∀ t ∈ ([2,113] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime113⟩
  apply lucas_primality 227 (2 : ZMod 227)
  · exact ModularPowerBits.certified [false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,113] : List ℕ) factors hd
    have neq2 : (2 : ZMod 227)^((227-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 227)^((227-1)/2 : ℕ)=(226 : ZMod 227) :=
        ModularPowerBits.certified [true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq113 : (2 : ZMod 227)^((227-1)/113 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 227)^((227-1)/113 : ℕ)=(4 : ZMod 227) :=
        ModularPowerBits.certified [false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,113] : List ℕ), (2 : ZMod 227)^((227-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq113⟩
    exact test q memb

theorem prime251 : Nat.Prime 251 := by
  have factors : ∀ t ∈ ([2,5,5,5] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime5,prime5,prime5⟩
  apply lucas_primality 251 (6 : ZMod 251)
  · exact ModularPowerBits.certified [false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,5,5,5] : List ℕ) factors hd
    have neq2 : (6 : ZMod 251)^((251-1)/2 : ℕ) ≠ 1 := by
      have eval : (6 : ZMod 251)^((251-1)/2 : ℕ)=(250 : ZMod 251) :=
        ModularPowerBits.certified [true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (6 : ZMod 251)^((251-1)/5 : ℕ) ≠ 1 := by
      have eval : (6 : ZMod 251)^((251-1)/5 : ℕ)=(219 : ZMod 251) :=
        ModularPowerBits.certified [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,5,5,5] : List ℕ), (6 : ZMod 251)^((251-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq5,neq5,neq5⟩
    exact test q memb

theorem prime271 : Nat.Prime 271 := by
  have factors : ∀ t ∈ ([2,3,3,3,5] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime3,prime3,prime5⟩
  apply lucas_primality 271 (6 : ZMod 271)
  · exact ModularPowerBits.certified [false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,3,3,5] : List ℕ) factors hd
    have neq2 : (6 : ZMod 271)^((271-1)/2 : ℕ) ≠ 1 := by
      have eval : (6 : ZMod 271)^((271-1)/2 : ℕ)=(270 : ZMod 271) :=
        ModularPowerBits.certified [true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (6 : ZMod 271)^((271-1)/3 : ℕ) ≠ 1 := by
      have eval : (6 : ZMod 271)^((271-1)/3 : ℕ)=(242 : ZMod 271) :=
        ModularPowerBits.certified [false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (6 : ZMod 271)^((271-1)/5 : ℕ) ≠ 1 := by
      have eval : (6 : ZMod 271)^((271-1)/5 : ℕ)=(10 : ZMod 271) :=
        ModularPowerBits.certified [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,3,3,5] : List ℕ), (6 : ZMod 271)^((271-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq3,neq3,neq5⟩
    exact test q memb

theorem prime283 : Nat.Prime 283 := by
  have factors : ∀ t ∈ ([2,3,47] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime47⟩
  apply lucas_primality 283 (3 : ZMod 283)
  · exact ModularPowerBits.certified [false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,47] : List ℕ) factors hd
    have neq2 : (3 : ZMod 283)^((283-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 283)^((283-1)/2 : ℕ)=(282 : ZMod 283) :=
        ModularPowerBits.certified [true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (3 : ZMod 283)^((283-1)/3 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 283)^((283-1)/3 : ℕ)=(238 : ZMod 283) :=
        ModularPowerBits.certified [false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq47 : (3 : ZMod 283)^((283-1)/47 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 283)^((283-1)/47 : ℕ)=(163 : ZMod 283) :=
        ModularPowerBits.certified [false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,47] : List ℕ), (3 : ZMod 283)^((283-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq47⟩
    exact test q memb

end Sierpinski.SharpLower
