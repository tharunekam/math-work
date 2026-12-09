import SharpLowerCore

namespace Sierpinski.SharpLower

theorem prime2 : Nat.Prime 2 := Nat.prime_two

theorem prime3 : Nat.Prime 3 := by
  have factors : ∀ t ∈ ([2] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact prime2
  apply lucas_primality 3 (2 : ZMod 3)
  · exact ModularPowerBits.certified [false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2] : List ℕ) factors hd
    have neq2 : (2 : ZMod 3)^((3-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 3)^((3-1)/2 : ℕ)=(2 : ZMod 3) :=
        ModularPowerBits.certified [true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2] : List ℕ), (2 : ZMod 3)^((3-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact neq2
    exact test q memb

theorem prime5 : Nat.Prime 5 := by
  have factors : ∀ t ∈ ([2,2] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2⟩
  apply lucas_primality 5 (2 : ZMod 5)
  · exact ModularPowerBits.certified [false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2] : List ℕ) factors hd
    have neq2 : (2 : ZMod 5)^((5-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 5)^((5-1)/2 : ℕ)=(4 : ZMod 5) :=
        ModularPowerBits.certified [false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2] : List ℕ), (2 : ZMod 5)^((5-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2⟩
    exact test q memb

theorem prime7 : Nat.Prime 7 := by
  have factors : ∀ t ∈ ([2,3] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3⟩
  apply lucas_primality 7 (3 : ZMod 7)
  · exact ModularPowerBits.certified [false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3] : List ℕ) factors hd
    have neq2 : (3 : ZMod 7)^((7-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 7)^((7-1)/2 : ℕ)=(6 : ZMod 7) :=
        ModularPowerBits.certified [true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (3 : ZMod 7)^((7-1)/3 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 7)^((7-1)/3 : ℕ)=(2 : ZMod 7) :=
        ModularPowerBits.certified [false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3] : List ℕ), (3 : ZMod 7)^((7-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3⟩
    exact test q memb

theorem prime11 : Nat.Prime 11 := by
  have factors : ∀ t ∈ ([2,5] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime5⟩
  apply lucas_primality 11 (2 : ZMod 11)
  · exact ModularPowerBits.certified [false,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,5] : List ℕ) factors hd
    have neq2 : (2 : ZMod 11)^((11-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 11)^((11-1)/2 : ℕ)=(10 : ZMod 11) :=
        ModularPowerBits.certified [true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (2 : ZMod 11)^((11-1)/5 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 11)^((11-1)/5 : ℕ)=(4 : ZMod 11) :=
        ModularPowerBits.certified [false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,5] : List ℕ), (2 : ZMod 11)^((11-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq5⟩
    exact test q memb

theorem prime13 : Nat.Prime 13 := by
  have factors : ∀ t ∈ ([2,2,3] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime3⟩
  apply lucas_primality 13 (2 : ZMod 13)
  · exact ModularPowerBits.certified [false,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,3] : List ℕ) factors hd
    have neq2 : (2 : ZMod 13)^((13-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 13)^((13-1)/2 : ℕ)=(12 : ZMod 13) :=
        ModularPowerBits.certified [false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (2 : ZMod 13)^((13-1)/3 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 13)^((13-1)/3 : ℕ)=(3 : ZMod 13) :=
        ModularPowerBits.certified [false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,3] : List ℕ), (2 : ZMod 13)^((13-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq3⟩
    exact test q memb

theorem prime17 : Nat.Prime 17 := by
  have factors : ∀ t ∈ ([2,2,2,2] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime2,prime2⟩
  apply lucas_primality 17 (3 : ZMod 17)
  · exact ModularPowerBits.certified [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,2,2] : List ℕ) factors hd
    have neq2 : (3 : ZMod 17)^((17-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 17)^((17-1)/2 : ℕ)=(16 : ZMod 17) :=
        ModularPowerBits.certified [false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,2,2] : List ℕ), (3 : ZMod 17)^((17-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq2,neq2⟩
    exact test q memb

theorem prime19 : Nat.Prime 19 := by
  have factors : ∀ t ∈ ([2,3,3] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime3⟩
  apply lucas_primality 19 (2 : ZMod 19)
  · exact ModularPowerBits.certified [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,3] : List ℕ) factors hd
    have neq2 : (2 : ZMod 19)^((19-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 19)^((19-1)/2 : ℕ)=(18 : ZMod 19) :=
        ModularPowerBits.certified [true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (2 : ZMod 19)^((19-1)/3 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 19)^((19-1)/3 : ℕ)=(7 : ZMod 19) :=
        ModularPowerBits.certified [false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,3] : List ℕ), (2 : ZMod 19)^((19-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq3⟩
    exact test q memb

theorem prime23 : Nat.Prime 23 := by
  have factors : ∀ t ∈ ([2,11] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime11⟩
  apply lucas_primality 23 (5 : ZMod 23)
  · exact ModularPowerBits.certified [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,11] : List ℕ) factors hd
    have neq2 : (5 : ZMod 23)^((23-1)/2 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 23)^((23-1)/2 : ℕ)=(22 : ZMod 23) :=
        ModularPowerBits.certified [true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq11 : (5 : ZMod 23)^((23-1)/11 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 23)^((23-1)/11 : ℕ)=(2 : ZMod 23) :=
        ModularPowerBits.certified [false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,11] : List ℕ), (5 : ZMod 23)^((23-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq11⟩
    exact test q memb

theorem prime29 : Nat.Prime 29 := by
  have factors : ∀ t ∈ ([2,2,7] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime7⟩
  apply lucas_primality 29 (2 : ZMod 29)
  · exact ModularPowerBits.certified [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,7] : List ℕ) factors hd
    have neq2 : (2 : ZMod 29)^((29-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 29)^((29-1)/2 : ℕ)=(28 : ZMod 29) :=
        ModularPowerBits.certified [false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (2 : ZMod 29)^((29-1)/7 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 29)^((29-1)/7 : ℕ)=(16 : ZMod 29) :=
        ModularPowerBits.certified [false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,7] : List ℕ), (2 : ZMod 29)^((29-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq7⟩
    exact test q memb

theorem prime31 : Nat.Prime 31 := by
  have factors : ∀ t ∈ ([2,3,5] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime5⟩
  apply lucas_primality 31 (3 : ZMod 31)
  · exact ModularPowerBits.certified [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,5] : List ℕ) factors hd
    have neq2 : (3 : ZMod 31)^((31-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 31)^((31-1)/2 : ℕ)=(30 : ZMod 31) :=
        ModularPowerBits.certified [true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (3 : ZMod 31)^((31-1)/3 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 31)^((31-1)/3 : ℕ)=(25 : ZMod 31) :=
        ModularPowerBits.certified [false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (3 : ZMod 31)^((31-1)/5 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 31)^((31-1)/5 : ℕ)=(16 : ZMod 31) :=
        ModularPowerBits.certified [false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,5] : List ℕ), (3 : ZMod 31)^((31-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq5⟩
    exact test q memb

theorem prime37 : Nat.Prime 37 := by
  have factors : ∀ t ∈ ([2,2,3,3] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime3,prime3⟩
  apply lucas_primality 37 (2 : ZMod 37)
  · exact ModularPowerBits.certified [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,3,3] : List ℕ) factors hd
    have neq2 : (2 : ZMod 37)^((37-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 37)^((37-1)/2 : ℕ)=(36 : ZMod 37) :=
        ModularPowerBits.certified [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (2 : ZMod 37)^((37-1)/3 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 37)^((37-1)/3 : ℕ)=(26 : ZMod 37) :=
        ModularPowerBits.certified [false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,3,3] : List ℕ), (2 : ZMod 37)^((37-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq3,neq3⟩
    exact test q memb

theorem prime41 : Nat.Prime 41 := by
  have factors : ∀ t ∈ ([2,2,2,5] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime2,prime5⟩
  apply lucas_primality 41 (6 : ZMod 41)
  · exact ModularPowerBits.certified [false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,2,5] : List ℕ) factors hd
    have neq2 : (6 : ZMod 41)^((41-1)/2 : ℕ) ≠ 1 := by
      have eval : (6 : ZMod 41)^((41-1)/2 : ℕ)=(40 : ZMod 41) :=
        ModularPowerBits.certified [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (6 : ZMod 41)^((41-1)/5 : ℕ) ≠ 1 := by
      have eval : (6 : ZMod 41)^((41-1)/5 : ℕ)=(10 : ZMod 41) :=
        ModularPowerBits.certified [false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,2,5] : List ℕ), (6 : ZMod 41)^((41-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq2,neq5⟩
    exact test q memb

theorem prime43 : Nat.Prime 43 := by
  have factors : ∀ t ∈ ([2,3,7] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime7⟩
  apply lucas_primality 43 (3 : ZMod 43)
  · exact ModularPowerBits.certified [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,7] : List ℕ) factors hd
    have neq2 : (3 : ZMod 43)^((43-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 43)^((43-1)/2 : ℕ)=(42 : ZMod 43) :=
        ModularPowerBits.certified [true,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (3 : ZMod 43)^((43-1)/3 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 43)^((43-1)/3 : ℕ)=(36 : ZMod 43) :=
        ModularPowerBits.certified [false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (3 : ZMod 43)^((43-1)/7 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 43)^((43-1)/7 : ℕ)=(41 : ZMod 43) :=
        ModularPowerBits.certified [false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,7] : List ℕ), (3 : ZMod 43)^((43-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq7⟩
    exact test q memb

theorem prime47 : Nat.Prime 47 := by
  have factors : ∀ t ∈ ([2,23] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime23⟩
  apply lucas_primality 47 (5 : ZMod 47)
  · exact ModularPowerBits.certified [false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,23] : List ℕ) factors hd
    have neq2 : (5 : ZMod 47)^((47-1)/2 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 47)^((47-1)/2 : ℕ)=(46 : ZMod 47) :=
        ModularPowerBits.certified [true,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq23 : (5 : ZMod 47)^((47-1)/23 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 47)^((47-1)/23 : ℕ)=(25 : ZMod 47) :=
        ModularPowerBits.certified [false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,23] : List ℕ), (5 : ZMod 47)^((47-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq23⟩
    exact test q memb

theorem prime53 : Nat.Prime 53 := by
  have factors : ∀ t ∈ ([2,2,13] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime13⟩
  apply lucas_primality 53 (2 : ZMod 53)
  · exact ModularPowerBits.certified [false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,13] : List ℕ) factors hd
    have neq2 : (2 : ZMod 53)^((53-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 53)^((53-1)/2 : ℕ)=(52 : ZMod 53) :=
        ModularPowerBits.certified [false,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq13 : (2 : ZMod 53)^((53-1)/13 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 53)^((53-1)/13 : ℕ)=(16 : ZMod 53) :=
        ModularPowerBits.certified [false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,13] : List ℕ), (2 : ZMod 53)^((53-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq13⟩
    exact test q memb

theorem prime59 : Nat.Prime 59 := by
  have factors : ∀ t ∈ ([2,29] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime29⟩
  apply lucas_primality 59 (2 : ZMod 59)
  · exact ModularPowerBits.certified [false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,29] : List ℕ) factors hd
    have neq2 : (2 : ZMod 59)^((59-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 59)^((59-1)/2 : ℕ)=(58 : ZMod 59) :=
        ModularPowerBits.certified [true,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq29 : (2 : ZMod 59)^((59-1)/29 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 59)^((59-1)/29 : ℕ)=(4 : ZMod 59) :=
        ModularPowerBits.certified [false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,29] : List ℕ), (2 : ZMod 59)^((59-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq29⟩
    exact test q memb

theorem prime67 : Nat.Prime 67 := by
  have factors : ∀ t ∈ ([2,3,11] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime11⟩
  apply lucas_primality 67 (2 : ZMod 67)
  · exact ModularPowerBits.certified [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,11] : List ℕ) factors hd
    have neq2 : (2 : ZMod 67)^((67-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 67)^((67-1)/2 : ℕ)=(66 : ZMod 67) :=
        ModularPowerBits.certified [true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (2 : ZMod 67)^((67-1)/3 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 67)^((67-1)/3 : ℕ)=(37 : ZMod 67) :=
        ModularPowerBits.certified [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq11 : (2 : ZMod 67)^((67-1)/11 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 67)^((67-1)/11 : ℕ)=(64 : ZMod 67) :=
        ModularPowerBits.certified [false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,11] : List ℕ), (2 : ZMod 67)^((67-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq11⟩
    exact test q memb

theorem prime71 : Nat.Prime 71 := by
  have factors : ∀ t ∈ ([2,5,7] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime5,prime7⟩
  apply lucas_primality 71 (7 : ZMod 71)
  · exact ModularPowerBits.certified [false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,5,7] : List ℕ) factors hd
    have neq2 : (7 : ZMod 71)^((71-1)/2 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 71)^((71-1)/2 : ℕ)=(70 : ZMod 71) :=
        ModularPowerBits.certified [true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (7 : ZMod 71)^((71-1)/5 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 71)^((71-1)/5 : ℕ)=(54 : ZMod 71) :=
        ModularPowerBits.certified [false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (7 : ZMod 71)^((71-1)/7 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 71)^((71-1)/7 : ℕ)=(45 : ZMod 71) :=
        ModularPowerBits.certified [false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,5,7] : List ℕ), (7 : ZMod 71)^((71-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq5,neq7⟩
    exact test q memb

theorem prime73 : Nat.Prime 73 := by
  have factors : ∀ t ∈ ([2,2,2,3,3] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime2,prime3,prime3⟩
  apply lucas_primality 73 (5 : ZMod 73)
  · exact ModularPowerBits.certified [false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,2,3,3] : List ℕ) factors hd
    have neq2 : (5 : ZMod 73)^((73-1)/2 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 73)^((73-1)/2 : ℕ)=(72 : ZMod 73) :=
        ModularPowerBits.certified [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (5 : ZMod 73)^((73-1)/3 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 73)^((73-1)/3 : ℕ)=(8 : ZMod 73) :=
        ModularPowerBits.certified [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,2,3,3] : List ℕ), (5 : ZMod 73)^((73-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq2,neq3,neq3⟩
    exact test q memb

end Sierpinski.SharpLower
