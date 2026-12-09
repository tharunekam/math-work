import SharpPrimes04

namespace Sierpinski.SharpLower

theorem prime594481273 : Nat.Prime 594481273 := by
  have factors : ∀ t ∈ ([2,2,2,3,7,11,19,16931] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime2,prime3,prime7,prime11,prime19,prime16931⟩
  apply lucas_primality 594481273 (5 : ZMod 594481273)
  · exact ModularPowerBits.certified [false,false,false,true,true,true,true,false,false,false,false,false,true,false,false,false,true,true,true,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,2,3,7,11,19,16931] : List ℕ) factors hd
    have neq2 : (5 : ZMod 594481273)^((594481273-1)/2 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 594481273)^((594481273-1)/2 : ℕ)=(594481272 : ZMod 594481273) :=
        ModularPowerBits.certified [false,false,true,true,true,true,false,false,false,false,false,true,false,false,false,true,true,true,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (5 : ZMod 594481273)^((594481273-1)/3 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 594481273)^((594481273-1)/3 : ℕ)=(468194592 : ZMod 594481273) :=
        ModularPowerBits.certified [false,false,false,true,false,true,false,false,false,false,false,false,true,true,false,true,true,true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (5 : ZMod 594481273)^((594481273-1)/7 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 594481273)^((594481273-1)/7 : ℕ)=(408022472 : ZMod 594481273) :=
        ModularPowerBits.certified [false,false,false,true,false,false,true,true,true,false,true,true,true,false,true,true,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq11 : (5 : ZMod 594481273)^((594481273-1)/11 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 594481273)^((594481273-1)/11 : ℕ)=(425334175 : ZMod 594481273) :=
        ModularPowerBits.certified [false,false,false,true,false,true,true,false,false,false,true,false,false,true,false,true,false,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq19 : (5 : ZMod 594481273)^((594481273-1)/19 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 594481273)^((594481273-1)/19 : ℕ)=(88311436 : ZMod 594481273) :=
        ModularPowerBits.certified [false,false,false,true,false,true,false,true,false,false,true,true,false,true,true,false,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq16931 : (5 : ZMod 594481273)^((594481273-1)/16931 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 594481273)^((594481273-1)/16931 : ℕ)=(568628462 : ZMod 594481273) :=
        ModularPowerBits.certified [false,false,false,true,false,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,2,3,7,11,19,16931] : List ℕ), (5 : ZMod 594481273)^((594481273-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq2,neq3,neq7,neq11,neq19,neq16931⟩
    exact test q memb

theorem prime714875111 : Nat.Prime 714875111 := by
  have factors : ∀ t ∈ ([2,5,4451,16061] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime5,prime4451,prime16061⟩
  apply lucas_primality 714875111 (13 : ZMod 714875111)
  · exact ModularPowerBits.certified [false,true,true,false,false,true,true,true,false,false,false,false,false,true,false,false,false,false,true,true,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,5,4451,16061] : List ℕ) factors hd
    have neq2 : (13 : ZMod 714875111)^((714875111-1)/2 : ℕ) ≠ 1 := by
      have eval : (13 : ZMod 714875111)^((714875111-1)/2 : ℕ)=(714875110 : ZMod 714875111) :=
        ModularPowerBits.certified [true,true,false,false,true,true,true,false,false,false,false,false,true,false,false,false,false,true,true,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (13 : ZMod 714875111)^((714875111-1)/5 : ℕ) ≠ 1 := by
      have eval : (13 : ZMod 714875111)^((714875111-1)/5 : ℕ)=(540168859 : ZMod 714875111) :=
        ModularPowerBits.certified [false,true,true,true,false,true,false,false,false,false,false,false,false,true,false,true,true,false,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq4451 : (13 : ZMod 714875111)^((714875111-1)/4451 : ℕ) ≠ 1 := by
      have eval : (13 : ZMod 714875111)^((714875111-1)/4451 : ℕ)=(421176299 : ZMod 714875111) :=
        ModularPowerBits.certified [false,true,false,false,false,true,true,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq16061 : (13 : ZMod 714875111)^((714875111-1)/16061 : ℕ) ≠ 1 := by
      have eval : (13 : ZMod 714875111)^((714875111-1)/16061 : ℕ)=(82704063 : ZMod 714875111) :=
        ModularPowerBits.certified [false,true,true,true,true,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,5,4451,16061] : List ℕ), (13 : ZMod 714875111)^((714875111-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq5,neq4451,neq16061⟩
    exact test q memb

theorem prime1170366803 : Nat.Prime 1170366803 := by
  have factors : ∀ t ∈ ([2,11,17,3129323] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime11,prime17,prime3129323⟩
  apply lucas_primality 1170366803 (2 : ZMod 1170366803)
  · exact ModularPowerBits.certified [false,true,false,false,true,false,true,false,true,false,false,false,false,true,true,false,false,true,false,false,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,11,17,3129323] : List ℕ) factors hd
    have neq2 : (2 : ZMod 1170366803)^((1170366803-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1170366803)^((1170366803-1)/2 : ℕ)=(1170366802 : ZMod 1170366803) :=
        ModularPowerBits.certified [true,false,false,true,false,true,false,true,false,false,false,false,true,true,false,false,true,false,false,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq11 : (2 : ZMod 1170366803)^((1170366803-1)/11 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1170366803)^((1170366803-1)/11 : ℕ)=(470621294 : ZMod 1170366803) :=
        ModularPowerBits.certified [false,true,true,false,true,true,false,false,true,false,true,true,true,true,true,false,true,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq17 : (2 : ZMod 1170366803)^((1170366803-1)/17 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1170366803)^((1170366803-1)/17 : ℕ)=(795980109 : ZMod 1170366803) :=
        ModularPowerBits.certified [false,true,false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3129323 : (2 : ZMod 1170366803)^((1170366803-1)/3129323 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1170366803)^((1170366803-1)/3129323 : ℕ)=(349590553 : ZMod 1170366803) :=
        ModularPowerBits.certified [false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,11,17,3129323] : List ℕ), (2 : ZMod 1170366803)^((1170366803-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq11,neq17,neq3129323⟩
    exact test q memb

theorem prime2513388337 : Nat.Prime 2513388337 := by
  have factors : ∀ t ∈ ([2,2,2,2,3,433,120929] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime2,prime2,prime3,prime433,prime120929⟩
  apply lucas_primality 2513388337 (5 : ZMod 2513388337)
  · exact ModularPowerBits.certified [false,false,false,false,true,true,false,false,true,true,false,false,false,false,true,false,true,true,true,true,false,false,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,2,2,3,433,120929] : List ℕ) factors hd
    have neq2 : (5 : ZMod 2513388337)^((2513388337-1)/2 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 2513388337)^((2513388337-1)/2 : ℕ)=(2513388336 : ZMod 2513388337) :=
        ModularPowerBits.certified [false,false,false,true,true,false,false,true,true,false,false,false,false,true,false,true,true,true,true,false,false,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (5 : ZMod 2513388337)^((2513388337-1)/3 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 2513388337)^((2513388337-1)/3 : ℕ)=(1067048033 : ZMod 2513388337) :=
        ModularPowerBits.certified [false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq433 : (5 : ZMod 2513388337)^((2513388337-1)/433 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 2513388337)^((2513388337-1)/433 : ℕ)=(1958339367 : ZMod 2513388337) :=
        ModularPowerBits.certified [false,false,false,false,true,true,false,false,false,true,false,false,true,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq120929 : (5 : ZMod 2513388337)^((2513388337-1)/120929 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 2513388337)^((2513388337-1)/120929 : ℕ)=(1603392521 : ZMod 2513388337) :=
        ModularPowerBits.certified [false,false,false,false,true,true,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,2,2,3,433,120929] : List ℕ), (5 : ZMod 2513388337)^((2513388337-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq2,neq2,neq3,neq433,neq120929⟩
    exact test q memb

theorem prime2525801671 : Nat.Prime 2525801671 := by
  have factors : ∀ t ∈ ([2,3,3,3,5,7,19,37,1901] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime3,prime3,prime5,prime7,prime19,prime37,prime1901⟩
  apply lucas_primality 2525801671 (12 : ZMod 2525801671)
  · exact ModularPowerBits.certified [false,true,true,false,false,false,true,true,false,false,true,true,false,true,false,true,false,false,true,true,false,false,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,3,3,5,7,19,37,1901] : List ℕ) factors hd
    have neq2 : (12 : ZMod 2525801671)^((2525801671-1)/2 : ℕ) ≠ 1 := by
      have eval : (12 : ZMod 2525801671)^((2525801671-1)/2 : ℕ)=(2525801670 : ZMod 2525801671) :=
        ModularPowerBits.certified [true,true,false,false,false,true,true,false,false,true,true,false,true,false,true,false,false,true,true,false,false,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (12 : ZMod 2525801671)^((2525801671-1)/3 : ℕ) ≠ 1 := by
      have eval : (12 : ZMod 2525801671)^((2525801671-1)/3 : ℕ)=(391695396 : ZMod 2525801671) :=
        ModularPowerBits.certified [false,true,false,false,false,false,true,false,false,false,true,false,false,true,true,true,false,true,true,true,false,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (12 : ZMod 2525801671)^((2525801671-1)/5 : ℕ) ≠ 1 := by
      have eval : (12 : ZMod 2525801671)^((2525801671-1)/5 : ℕ)=(1455642501 : ZMod 2525801671) :=
        ModularPowerBits.certified [false,true,true,true,false,false,false,true,false,true,false,false,false,true,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (12 : ZMod 2525801671)^((2525801671-1)/7 : ℕ) ≠ 1 := by
      have eval : (12 : ZMod 2525801671)^((2525801671-1)/7 : ℕ)=(2046706332 : ZMod 2525801671) :=
        ModularPowerBits.certified [false,true,false,true,false,false,false,true,true,true,true,true,false,false,true,true,true,false,false,false,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq19 : (12 : ZMod 2525801671)^((2525801671-1)/19 : ℕ) ≠ 1 := by
      have eval : (12 : ZMod 2525801671)^((2525801671-1)/19 : ℕ)=(1093858188 : ZMod 2525801671) :=
        ModularPowerBits.certified [false,true,false,false,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq37 : (12 : ZMod 2525801671)^((2525801671-1)/37 : ℕ) ≠ 1 := by
      have eval : (12 : ZMod 2525801671)^((2525801671-1)/37 : ℕ)=(682676187 : ZMod 2525801671) :=
        ModularPowerBits.certified [false,true,true,true,false,false,true,true,true,true,false,false,false,true,false,true,true,false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq1901 : (12 : ZMod 2525801671)^((2525801671-1)/1901 : ℕ) ≠ 1 := by
      have eval : (12 : ZMod 2525801671)^((2525801671-1)/1901 : ℕ)=(899785267 : ZMod 2525801671) :=
        ModularPowerBits.certified [false,true,true,true,true,false,false,false,false,true,true,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,3,3,5,7,19,37,1901] : List ℕ), (12 : ZMod 2525801671)^((2525801671-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq3,neq3,neq5,neq7,neq19,neq37,neq1901⟩
    exact test q memb

theorem prime18577034029 : Nat.Prime 18577034029 := by
  have factors : ∀ t ∈ ([2,2,3,3,7,53,1390913] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime3,prime3,prime7,prime53,prime1390913⟩
  apply lucas_primality 18577034029 (13 : ZMod 18577034029)
  · exact ModularPowerBits.certified [false,false,true,true,false,true,false,false,true,true,false,true,false,false,false,false,true,true,true,false,false,false,true,false,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,3,3,7,53,1390913] : List ℕ) factors hd
    have neq2 : (13 : ZMod 18577034029)^((18577034029-1)/2 : ℕ) ≠ 1 := by
      have eval : (13 : ZMod 18577034029)^((18577034029-1)/2 : ℕ)=(18577034028 : ZMod 18577034029) :=
        ModularPowerBits.certified [false,true,true,false,true,false,false,true,true,false,true,false,false,false,false,true,true,true,false,false,false,true,false,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (13 : ZMod 18577034029)^((18577034029-1)/3 : ℕ) ≠ 1 := by
      have eval : (13 : ZMod 18577034029)^((18577034029-1)/3 : ℕ)=(6101811183 : ZMod 18577034029) :=
        ModularPowerBits.certified [false,false,true,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,false,true,false,false,false,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (13 : ZMod 18577034029)^((18577034029-1)/7 : ℕ) ≠ 1 := by
      have eval : (13 : ZMod 18577034029)^((18577034029-1)/7 : ℕ)=(13535769240 : ZMod 18577034029) :=
        ModularPowerBits.certified [false,false,true,false,true,true,true,false,false,false,false,true,true,true,false,true,false,true,true,true,false,true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq53 : (13 : ZMod 18577034029)^((18577034029-1)/53 : ℕ) ≠ 1 := by
      have eval : (13 : ZMod 18577034029)^((18577034029-1)/53 : ℕ)=(10987644525 : ZMod 18577034029) :=
        ModularPowerBits.certified [false,false,true,true,true,true,true,true,true,true,false,true,true,false,true,false,false,false,true,false,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq1390913 : (13 : ZMod 18577034029)^((18577034029-1)/1390913 : ℕ) ≠ 1 := by
      have eval : (13 : ZMod 18577034029)^((18577034029-1)/1390913 : ℕ)=(11682929481 : ZMod 18577034029) :=
        ModularPowerBits.certified [false,false,true,true,false,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,3,3,7,53,1390913] : List ℕ), (13 : ZMod 18577034029)^((18577034029-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq3,neq3,neq7,neq53,neq1390913⟩
    exact test q memb

theorem prime19318835477 : Nat.Prime 19318835477 := by
  have factors : ∀ t ∈ ([2,2,67,72085207] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime67,prime72085207⟩
  apply lucas_primality 19318835477 (2 : ZMod 19318835477)
  · exact ModularPowerBits.certified [false,false,true,false,true,false,false,false,true,false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,67,72085207] : List ℕ) factors hd
    have neq2 : (2 : ZMod 19318835477)^((19318835477-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 19318835477)^((19318835477-1)/2 : ℕ)=(19318835476 : ZMod 19318835477) :=
        ModularPowerBits.certified [false,true,false,true,false,false,false,true,false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq67 : (2 : ZMod 19318835477)^((19318835477-1)/67 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 19318835477)^((19318835477-1)/67 : ℕ)=(11666140967 : ZMod 19318835477) :=
        ModularPowerBits.certified [false,false,true,true,true,false,true,false,true,true,false,true,true,true,false,true,true,true,true,true,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq72085207 : (2 : ZMod 19318835477)^((19318835477-1)/72085207 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 19318835477)^((19318835477-1)/72085207 : ℕ)=(3132839442 : ZMod 19318835477) :=
        ModularPowerBits.certified [false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,67,72085207] : List ℕ), (2 : ZMod 19318835477)^((19318835477-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq67,neq72085207⟩
    exact test q memb

theorem prime254933278559 : Nat.Prime 254933278559 := by
  have factors : ∀ t ∈ ([2,7,151,3469,34763] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime7,prime151,prime3469,prime34763⟩
  apply lucas_primality 254933278559 (7 : ZMod 254933278559)
  · exact ModularPowerBits.certified [false,true,true,true,true,false,true,false,true,true,true,true,true,false,false,false,true,false,true,false,true,true,false,false,true,true,false,true,true,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,7,151,3469,34763] : List ℕ) factors hd
    have neq2 : (7 : ZMod 254933278559)^((254933278559-1)/2 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 254933278559)^((254933278559-1)/2 : ℕ)=(254933278558 : ZMod 254933278559) :=
        ModularPowerBits.certified [true,true,true,true,false,true,false,true,true,true,true,true,false,false,false,true,false,true,false,true,true,false,false,true,true,false,true,true,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (7 : ZMod 254933278559)^((254933278559-1)/7 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 254933278559)^((254933278559-1)/7 : ℕ)=(254506122101 : ZMod 254933278559) :=
        ModularPowerBits.certified [false,true,false,false,true,true,false,false,false,true,false,false,true,true,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq151 : (7 : ZMod 254933278559)^((254933278559-1)/151 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 254933278559)^((254933278559-1)/151 : ℕ)=(202463978989 : ZMod 254933278559) :=
        ModularPowerBits.certified [false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,true,false,false,false,false,true,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3469 : (7 : ZMod 254933278559)^((254933278559-1)/3469 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 254933278559)^((254933278559-1)/3469 : ℕ)=(149106134698 : ZMod 254933278559) :=
        ModularPowerBits.certified [false,true,true,false,true,false,true,false,false,true,false,true,true,false,true,false,true,false,false,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq34763 : (7 : ZMod 254933278559)^((254933278559-1)/34763 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 254933278559)^((254933278559-1)/34763 : ℕ)=(164532907546 : ZMod 254933278559) :=
        ModularPowerBits.certified [false,true,false,true,true,false,true,false,false,true,true,false,false,true,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,7,151,3469,34763] : List ℕ), (7 : ZMod 254933278559)^((254933278559-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq7,neq151,neq3469,neq34763⟩
    exact test q memb

theorem prime945943737461 : Nat.Prime 945943737461 := by
  have factors : ∀ t ∈ ([2,2,5,5653,8366741] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime5,prime5653,prime8366741⟩
  apply lucas_primality 945943737461 (2 : ZMod 945943737461)
  · exact ModularPowerBits.certified [false,false,true,false,true,true,true,false,false,false,true,false,true,true,true,true,true,true,false,false,false,true,false,true,false,true,true,true,true,true,false,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,5,5653,8366741] : List ℕ) factors hd
    have neq2 : (2 : ZMod 945943737461)^((945943737461-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 945943737461)^((945943737461-1)/2 : ℕ)=(945943737460 : ZMod 945943737461) :=
        ModularPowerBits.certified [false,true,false,true,true,true,false,false,false,true,false,true,true,true,true,true,true,false,false,false,true,false,true,false,true,true,true,true,true,false,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (2 : ZMod 945943737461)^((945943737461-1)/5 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 945943737461)^((945943737461-1)/5 : ℕ)=(932982986098 : ZMod 945943737461) :=
        ModularPowerBits.certified [false,false,true,false,false,true,true,true,false,false,false,false,true,true,false,false,true,true,true,false,false,false,false,true,false,false,true,true,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5653 : (2 : ZMod 945943737461)^((945943737461-1)/5653 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 945943737461)^((945943737461-1)/5653 : ℕ)=(487375996528 : ZMod 945943737461) :=
        ModularPowerBits.certified [false,false,true,false,false,true,false,true,true,true,false,false,true,false,true,false,true,false,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq8366741 : (2 : ZMod 945943737461)^((945943737461-1)/8366741 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 945943737461)^((945943737461-1)/8366741 : ℕ)=(807758023161 : ZMod 945943737461) :=
        ModularPowerBits.certified [false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,5,5653,8366741] : List ℕ), (2 : ZMod 945943737461)^((945943737461-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq5,neq5653,neq8366741⟩
    exact test q memb

theorem prime993435562963 : Nat.Prime 993435562963 := by
  have factors : ∀ t ∈ ([2,3,3,41,283,4756603] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime3,prime41,prime283,prime4756603⟩
  apply lucas_primality 993435562963 (3 : ZMod 993435562963)
  · exact ModularPowerBits.certified [false,true,false,false,true,false,true,true,true,true,false,false,true,true,false,true,true,true,true,true,true,false,true,false,true,false,true,true,false,false,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,3,41,283,4756603] : List ℕ) factors hd
    have neq2 : (3 : ZMod 993435562963)^((993435562963-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 993435562963)^((993435562963-1)/2 : ℕ)=(993435562962 : ZMod 993435562963) :=
        ModularPowerBits.certified [true,false,false,true,false,true,true,true,true,false,false,true,true,false,true,true,true,true,true,true,false,true,false,true,false,true,true,false,false,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (3 : ZMod 993435562963)^((993435562963-1)/3 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 993435562963)^((993435562963-1)/3 : ℕ)=(847260888680 : ZMod 993435562963) :=
        ModularPowerBits.certified [false,true,true,false,false,false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq41 : (3 : ZMod 993435562963)^((993435562963-1)/41 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 993435562963)^((993435562963-1)/41 : ℕ)=(544963001738 : ZMod 993435562963) :=
        ModularPowerBits.certified [false,true,false,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,false,true,true,true,false,false,false,false,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq283 : (3 : ZMod 993435562963)^((993435562963-1)/283 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 993435562963)^((993435562963-1)/283 : ℕ)=(353014432151 : ZMod 993435562963) :=
        ModularPowerBits.certified [false,true,true,false,true,false,false,true,false,true,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq4756603 : (3 : ZMod 993435562963)^((993435562963-1)/4756603 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 993435562963)^((993435562963-1)/4756603 : ℕ)=(606033191698 : ZMod 993435562963) :=
        ModularPowerBits.certified [false,true,true,false,true,false,true,true,true,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,3,41,283,4756603] : List ℕ), (3 : ZMod 993435562963)^((993435562963-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq3,neq41,neq283,neq4756603⟩
    exact test q memb

theorem prime1099548673411 : Nat.Prime 1099548673411 := by
  have factors : ∀ t ∈ ([2,3,5,11,17,17,67,172079] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime5,prime11,prime17,prime17,prime67,prime172079⟩
  apply lucas_primality 1099548673411 (2 : ZMod 1099548673411)
  · exact ModularPowerBits.certified [false,true,false,false,false,false,false,true,true,false,true,false,false,false,true,false,true,false,true,false,true,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,5,11,17,17,67,172079] : List ℕ) factors hd
    have neq2 : (2 : ZMod 1099548673411)^((1099548673411-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1099548673411)^((1099548673411-1)/2 : ℕ)=(1099548673410 : ZMod 1099548673411) :=
        ModularPowerBits.certified [true,false,false,false,false,false,true,true,false,true,false,false,false,true,false,true,false,true,false,true,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (2 : ZMod 1099548673411)^((1099548673411-1)/3 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1099548673411)^((1099548673411-1)/3 : ℕ)=(768617834820 : ZMod 1099548673411) :=
        ModularPowerBits.certified [false,true,true,false,true,false,true,true,true,false,false,false,false,false,true,true,true,false,false,false,true,false,false,false,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (2 : ZMod 1099548673411)^((1099548673411-1)/5 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1099548673411)^((1099548673411-1)/5 : ℕ)=(1085810033669 : ZMod 1099548673411) :=
        ModularPowerBits.certified [false,true,false,true,true,false,false,false,true,false,false,false,false,false,true,false,false,false,true,false,false,true,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq11 : (2 : ZMod 1099548673411)^((1099548673411-1)/11 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1099548673411)^((1099548673411-1)/11 : ℕ)=(161983258596 : ZMod 1099548673411) :=
        ModularPowerBits.certified [false,true,true,false,false,false,true,true,true,true,true,false,true,false,true,true,false,false,true,false,false,false,false,false,false,true,true,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq17 : (2 : ZMod 1099548673411)^((1099548673411-1)/17 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1099548673411)^((1099548673411-1)/17 : ℕ)=(633195624124 : ZMod 1099548673411) :=
        ModularPowerBits.certified [false,true,false,false,false,true,true,false,true,true,true,true,false,false,true,false,false,false,false,false,true,true,false,false,true,true,true,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq67 : (2 : ZMod 1099548673411)^((1099548673411-1)/67 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1099548673411)^((1099548673411-1)/67 : ℕ)=(1053547766817 : ZMod 1099548673411) :=
        ModularPowerBits.certified [false,true,true,false,true,false,true,false,true,false,true,false,false,true,false,true,false,true,true,true,false,true,false,false,false,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq172079 : (2 : ZMod 1099548673411)^((1099548673411-1)/172079 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1099548673411)^((1099548673411-1)/172079 : ℕ)=(756815125979 : ZMod 1099548673411) :=
        ModularPowerBits.certified [false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,5,11,17,17,67,172079] : List ℕ), (2 : ZMod 1099548673411)^((1099548673411-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq5,neq11,neq17,neq17,neq67,neq172079⟩
    exact test q memb

theorem prime1568689440733 : Nat.Prime 1568689440733 := by
  have factors : ∀ t ∈ ([2,2,3,3,3,691,21020119] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime3,prime3,prime3,prime691,prime21020119⟩
  apply lucas_primality 1568689440733 (5 : ZMod 1568689440733)
  · exact ModularPowerBits.certified [false,false,true,true,true,false,true,true,true,true,true,false,false,false,true,false,true,false,true,true,false,true,false,false,true,false,true,true,true,true,false,false,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,3,3,3,691,21020119] : List ℕ) factors hd
    have neq2 : (5 : ZMod 1568689440733)^((1568689440733-1)/2 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 1568689440733)^((1568689440733-1)/2 : ℕ)=(1568689440732 : ZMod 1568689440733) :=
        ModularPowerBits.certified [false,true,true,true,false,true,true,true,true,true,false,false,false,true,false,true,false,true,true,false,true,false,false,true,false,true,true,true,true,false,false,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (5 : ZMod 1568689440733)^((1568689440733-1)/3 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 1568689440733)^((1568689440733-1)/3 : ℕ)=(710136571472 : ZMod 1568689440733) :=
        ModularPowerBits.certified [false,false,true,false,true,true,true,true,true,true,true,false,true,false,false,false,true,true,true,true,false,false,false,false,true,true,true,true,true,true,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq691 : (5 : ZMod 1568689440733)^((1568689440733-1)/691 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 1568689440733)^((1568689440733-1)/691 : ℕ)=(810486490860 : ZMod 1568689440733) :=
        ModularPowerBits.certified [false,false,true,false,true,true,false,true,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq21020119 : (5 : ZMod 1568689440733)^((1568689440733-1)/21020119 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 1568689440733)^((1568689440733-1)/21020119 : ℕ)=(277438674559 : ZMod 1568689440733) :=
        ModularPowerBits.certified [false,false,true,false,false,false,false,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,3,3,3,691,21020119] : List ℕ), (5 : ZMod 1568689440733)^((1568689440733-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq3,neq3,neq3,neq691,neq21020119⟩
    exact test q memb

theorem prime1838307938359 : Nat.Prime 1838307938359 := by
  have factors : ∀ t ∈ ([2,3,37,331,25017119] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime37,prime331,prime25017119⟩
  apply lucas_primality 1838307938359 (3 : ZMod 1838307938359)
  · exact ModularPowerBits.certified [false,true,true,false,true,true,false,false,false,false,false,false,true,false,false,false,true,false,false,false,true,true,false,true,true,true,false,false,false,false,false,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,37,331,25017119] : List ℕ) factors hd
    have neq2 : (3 : ZMod 1838307938359)^((1838307938359-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 1838307938359)^((1838307938359-1)/2 : ℕ)=(1838307938358 : ZMod 1838307938359) :=
        ModularPowerBits.certified [true,true,false,true,true,false,false,false,false,false,false,true,false,false,false,true,false,false,false,true,true,false,true,true,true,false,false,false,false,false,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (3 : ZMod 1838307938359)^((1838307938359-1)/3 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 1838307938359)^((1838307938359-1)/3 : ℕ)=(140816047273 : ZMod 1838307938359) :=
        ModularPowerBits.certified [false,true,false,false,true,false,false,false,false,false,false,false,true,true,false,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq37 : (3 : ZMod 1838307938359)^((1838307938359-1)/37 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 1838307938359)^((1838307938359-1)/37 : ℕ)=(1671564780510 : ZMod 1838307938359) :=
        ModularPowerBits.certified [false,true,true,true,true,true,true,false,false,true,true,false,false,true,false,true,true,false,true,false,false,true,true,false,true,false,false,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq331 : (3 : ZMod 1838307938359)^((1838307938359-1)/331 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 1838307938359)^((1838307938359-1)/331 : ℕ)=(111985790633 : ZMod 1838307938359) :=
        ModularPowerBits.certified [false,true,false,false,false,true,true,true,false,false,true,false,false,false,true,false,false,false,false,true,false,false,false,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq25017119 : (3 : ZMod 1838307938359)^((1838307938359-1)/25017119 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 1838307938359)^((1838307938359-1)/25017119 : ℕ)=(1728262421482 : ZMod 1838307938359) :=
        ModularPowerBits.certified [false,true,false,true,false,false,false,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,37,331,25017119] : List ℕ), (3 : ZMod 1838307938359)^((1838307938359-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq37,neq331,neq25017119⟩
    exact test q memb

theorem prime2704636966781 : Nat.Prime 2704636966781 := by
  have factors : ∀ t ∈ ([2,2,5,7,19318835477] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime5,prime7,prime19318835477⟩
  apply lucas_primality 2704636966781 (3 : ZMod 2704636966781)
  · exact ModularPowerBits.certified [false,false,true,true,true,true,true,false,true,true,true,false,true,true,true,true,false,false,true,true,false,true,true,true,false,false,false,true,true,true,false,true,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,5,7,19318835477] : List ℕ) factors hd
    have neq2 : (3 : ZMod 2704636966781)^((2704636966781-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 2704636966781)^((2704636966781-1)/2 : ℕ)=(2704636966780 : ZMod 2704636966781) :=
        ModularPowerBits.certified [false,true,true,true,true,true,false,true,true,true,false,true,true,true,true,false,false,true,true,false,true,true,true,false,false,false,true,true,true,false,true,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (3 : ZMod 2704636966781)^((2704636966781-1)/5 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 2704636966781)^((2704636966781-1)/5 : ℕ)=(1293639061758 : ZMod 2704636966781) :=
        ModularPowerBits.certified [false,false,true,true,false,false,true,false,false,true,true,true,true,true,true,true,false,false,false,true,false,false,true,true,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (3 : ZMod 2704636966781)^((2704636966781-1)/7 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 2704636966781)^((2704636966781-1)/7 : ℕ)=(1719653264686 : ZMod 2704636966781) :=
        ModularPowerBits.certified [false,false,true,false,false,true,false,true,true,false,true,false,true,true,false,true,false,false,false,true,true,false,true,true,true,false,true,false,true,true,true,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq19318835477 : (3 : ZMod 2704636966781)^((2704636966781-1)/19318835477 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 2704636966781)^((2704636966781-1)/19318835477 : ℕ)=(1114303005574 : ZMod 2704636966781) :=
        ModularPowerBits.certified [false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,5,7,19318835477] : List ℕ), (3 : ZMod 2704636966781)^((2704636966781-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq5,neq7,neq19318835477⟩
    exact test q memb

theorem prime5960613377779 : Nat.Prime 5960613377779 := by
  have factors : ∀ t ∈ ([2,3,993435562963] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime993435562963⟩
  apply lucas_primality 5960613377779 (2 : ZMod 5960613377779)
  · exact ModularPowerBits.certified [false,true,false,false,true,true,true,true,false,true,true,false,true,true,false,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false,true,true,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,993435562963] : List ℕ) factors hd
    have neq2 : (2 : ZMod 5960613377779)^((5960613377779-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 5960613377779)^((5960613377779-1)/2 : ℕ)=(5960613377778 : ZMod 5960613377779) :=
        ModularPowerBits.certified [true,false,false,true,true,true,true,false,true,true,false,true,true,false,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false,true,true,true,true,false,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (2 : ZMod 5960613377779)^((5960613377779-1)/3 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 5960613377779)^((5960613377779-1)/3 : ℕ)=(5151940022450 : ZMod 5960613377779) :=
        ModularPowerBits.certified [false,true,true,false,false,true,false,true,true,true,true,false,false,true,true,false,true,true,true,true,true,true,false,true,false,true,false,true,true,false,false,true,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq993435562963 : (2 : ZMod 5960613377779)^((5960613377779-1)/993435562963 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 5960613377779)^((5960613377779-1)/993435562963 : ℕ)=(64 : ZMod 5960613377779) :=
        ModularPowerBits.certified [false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,993435562963] : List ℕ), (2 : ZMod 5960613377779)^((5960613377779-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq993435562963⟩
    exact test q memb

theorem prime7871897015219 : Nat.Prime 7871897015219 := by
  have factors : ∀ t ∈ ([2,19,23,21191,425027] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime19,prime23,prime21191,prime425027⟩
  apply lucas_primality 7871897015219 (2 : ZMod 7871897015219)
  · exact ModularPowerBits.certified [false,true,false,false,true,true,false,true,true,true,false,false,true,false,false,false,false,false,false,false,false,true,false,true,true,false,false,false,true,false,true,true,false,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,19,23,21191,425027] : List ℕ) factors hd
    have neq2 : (2 : ZMod 7871897015219)^((7871897015219-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 7871897015219)^((7871897015219-1)/2 : ℕ)=(7871897015218 : ZMod 7871897015219) :=
        ModularPowerBits.certified [true,false,false,true,true,false,true,true,true,false,false,true,false,false,false,false,false,false,false,false,true,false,true,true,false,false,false,true,false,true,true,false,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq19 : (2 : ZMod 7871897015219)^((7871897015219-1)/19 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 7871897015219)^((7871897015219-1)/19 : ℕ)=(3376358335630 : ZMod 7871897015219) :=
        ModularPowerBits.certified [false,true,true,false,false,false,true,true,true,true,true,false,false,false,false,true,false,true,false,false,true,false,true,true,false,true,true,false,true,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq23 : (2 : ZMod 7871897015219)^((7871897015219-1)/23 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 7871897015219)^((7871897015219-1)/23 : ℕ)=(6752396858901 : ZMod 7871897015219) :=
        ModularPowerBits.certified [false,true,true,true,true,false,false,false,true,true,true,false,true,false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,true,true,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq21191 : (2 : ZMod 7871897015219)^((7871897015219-1)/21191 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 7871897015219)^((7871897015219-1)/21191 : ℕ)=(5960210830726 : ZMod 7871897015219) :=
        ModularPowerBits.certified [false,true,true,true,true,true,false,true,false,false,true,true,true,true,false,false,false,false,true,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq425027 : (2 : ZMod 7871897015219)^((7871897015219-1)/425027 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 7871897015219)^((7871897015219-1)/425027 : ℕ)=(2874437338723 : ZMod 7871897015219) :=
        ModularPowerBits.certified [false,true,true,false,false,true,true,false,true,true,false,true,true,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,19,23,21191,425027] : List ℕ), (2 : ZMod 7871897015219)^((7871897015219-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq19,neq23,neq21191,neq425027⟩
    exact test q memb

theorem prime19608618009163 : Nat.Prime 19608618009163 := by
  have factors : ∀ t ∈ ([2,3,7,7,7,13,13,17,19,23,7589] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime7,prime7,prime7,prime13,prime13,prime17,prime19,prime23,prime7589⟩
  apply lucas_primality 19608618009163 (7 : ZMod 19608618009163)
  · exact ModularPowerBits.certified [false,true,false,true,false,false,true,false,false,true,false,false,false,false,false,false,false,true,true,false,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,7,7,7,13,13,17,19,23,7589] : List ℕ) factors hd
    have neq2 : (7 : ZMod 19608618009163)^((19608618009163-1)/2 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 19608618009163)^((19608618009163-1)/2 : ℕ)=(19608618009162 : ZMod 19608618009163) :=
        ModularPowerBits.certified [true,false,true,false,false,true,false,false,true,false,false,false,false,false,false,false,true,true,false,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (7 : ZMod 19608618009163)^((19608618009163-1)/3 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 19608618009163)^((19608618009163-1)/3 : ℕ)=(3958806330940 : ZMod 19608618009163) :=
        ModularPowerBits.certified [false,true,true,true,false,true,true,false,true,true,false,true,false,true,false,true,false,false,true,true,true,true,false,false,false,false,true,false,true,false,true,true,true,false,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (7 : ZMod 19608618009163)^((19608618009163-1)/7 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 19608618009163)^((19608618009163-1)/7 : ℕ)=(4316636125237 : ZMod 19608618009163) :=
        ModularPowerBits.certified [false,true,true,false,false,true,true,true,false,false,true,false,false,true,false,false,true,true,false,false,false,true,true,false,false,true,true,false,true,true,false,false,false,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq13 : (7 : ZMod 19608618009163)^((19608618009163-1)/13 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 19608618009163)^((19608618009163-1)/13 : ℕ)=(16732934186437 : ZMod 19608618009163) :=
        ModularPowerBits.certified [false,true,false,false,true,true,true,true,false,true,true,true,false,false,true,false,false,true,false,true,true,true,true,true,false,false,false,false,true,true,false,false,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq17 : (7 : ZMod 19608618009163)^((19608618009163-1)/17 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 19608618009163)^((19608618009163-1)/17 : ℕ)=(8070507910317 : ZMod 19608618009163) :=
        ModularPowerBits.certified [false,true,false,true,false,true,false,true,true,true,true,false,false,false,false,true,true,false,true,true,true,false,true,true,false,true,true,true,false,false,false,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq19 : (7 : ZMod 19608618009163)^((19608618009163-1)/19 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 19608618009163)^((19608618009163-1)/19 : ℕ)=(13244389304758 : ZMod 19608618009163) :=
        ModularPowerBits.certified [false,true,true,true,false,false,true,true,true,false,false,false,false,true,false,true,false,true,true,true,false,true,true,true,true,false,false,true,false,false,true,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq23 : (7 : ZMod 19608618009163)^((19608618009163-1)/23 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 19608618009163)^((19608618009163-1)/23 : ℕ)=(1244870426406 : ZMod 19608618009163) :=
        ModularPowerBits.certified [false,true,true,false,false,false,true,false,false,false,true,false,false,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true,false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7589 : (7 : ZMod 19608618009163)^((19608618009163-1)/7589 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 19608618009163)^((19608618009163-1)/7589 : ℕ)=(56357810144 : ZMod 19608618009163) :=
        ModularPowerBits.certified [false,true,false,false,false,false,false,false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,7,7,7,13,13,17,19,23,7589] : List ℕ), (7 : ZMod 19608618009163)^((19608618009163-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq7,neq7,neq7,neq13,neq13,neq17,neq19,neq23,neq7589⟩
    exact test q memb

theorem prime47060683221989 : Nat.Prime 47060683221989 := by
  have factors : ∀ t ∈ ([2,2,31,151,2513388337] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime31,prime151,prime2513388337⟩
  apply lucas_primality 47060683221989 (2 : ZMod 47060683221989)
  · exact ModularPowerBits.certified [false,false,true,false,false,true,true,true,true,true,false,true,false,true,true,false,false,true,true,true,false,false,true,false,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,31,151,2513388337] : List ℕ) factors hd
    have neq2 : (2 : ZMod 47060683221989)^((47060683221989-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 47060683221989)^((47060683221989-1)/2 : ℕ)=(47060683221988 : ZMod 47060683221989) :=
        ModularPowerBits.certified [false,true,false,false,true,true,true,true,true,false,true,false,true,true,false,false,true,true,true,false,false,true,false,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq31 : (2 : ZMod 47060683221989)^((47060683221989-1)/31 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 47060683221989)^((47060683221989-1)/31 : ℕ)=(519925522410 : ZMod 47060683221989) :=
        ModularPowerBits.certified [false,false,true,true,true,false,false,true,true,true,true,false,false,false,false,true,false,true,false,false,false,false,false,false,true,false,true,false,true,true,true,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq151 : (2 : ZMod 47060683221989)^((47060683221989-1)/151 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 47060683221989)^((47060683221989-1)/151 : ℕ)=(26985899813055 : ZMod 47060683221989) :=
        ModularPowerBits.certified [false,false,true,true,true,true,false,true,true,true,false,true,false,false,false,true,false,false,true,false,false,true,true,false,false,false,false,false,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq2513388337 : (2 : ZMod 47060683221989)^((47060683221989-1)/2513388337 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 47060683221989)^((47060683221989-1)/2513388337 : ℕ)=(26701966079209 : ZMod 47060683221989) :=
        ModularPowerBits.certified [false,false,true,false,false,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,31,151,2513388337] : List ℕ), (2 : ZMod 47060683221989)^((47060683221989-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq31,neq151,neq2513388337⟩
    exact test q memb

theorem prime109729473545477 : Nat.Prime 109729473545477 := by
  have factors : ∀ t ∈ ([2,2,29,945943737461] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime29,prime945943737461⟩
  apply lucas_primality 109729473545477 (2 : ZMod 109729473545477)
  · exact ModularPowerBits.certified [false,false,true,false,false,false,false,false,true,false,true,false,false,false,true,true,false,true,false,true,false,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,29,945943737461] : List ℕ) factors hd
    have neq2 : (2 : ZMod 109729473545477)^((109729473545477-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 109729473545477)^((109729473545477-1)/2 : ℕ)=(109729473545476 : ZMod 109729473545477) :=
        ModularPowerBits.certified [false,true,false,false,false,false,false,true,false,true,false,false,false,true,true,false,true,false,true,false,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq29 : (2 : ZMod 109729473545477)^((109729473545477-1)/29 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 109729473545477)^((109729473545477-1)/29 : ℕ)=(106130173112695 : ZMod 109729473545477) :=
        ModularPowerBits.certified [false,false,true,false,true,false,true,true,true,false,false,false,true,false,true,true,true,true,true,true,false,false,false,true,false,true,false,true,true,true,true,true,false,false,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq945943737461 : (2 : ZMod 109729473545477)^((109729473545477-1)/945943737461 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 109729473545477)^((109729473545477-1)/945943737461 : ℕ)=(69470467861616 : ZMod 109729473545477) :=
        ModularPowerBits.certified [false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,29,945943737461] : List ℕ), (2 : ZMod 109729473545477)^((109729473545477-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq29,neq945943737461⟩
    exact test q memb

theorem prime117651708054973 : Nat.Prime 117651708054973 := by
  have factors : ∀ t ∈ ([2,2,3,3,7,7,7,13,13,17,19,23,7589] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime3,prime3,prime7,prime7,prime7,prime13,prime13,prime17,prime19,prime23,prime7589⟩
  apply lucas_primality 117651708054973 (2 : ZMod 117651708054973)
  · exact ModularPowerBits.certified [false,false,true,true,true,true,false,true,true,false,true,true,false,false,false,false,false,false,true,false,false,false,true,false,false,false,true,true,false,true,true,true,false,false,false,false,false,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,3,3,7,7,7,13,13,17,19,23,7589] : List ℕ) factors hd
    have neq2 : (2 : ZMod 117651708054973)^((117651708054973-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 117651708054973)^((117651708054973-1)/2 : ℕ)=(117651708054972 : ZMod 117651708054973) :=
        ModularPowerBits.certified [false,true,true,true,true,false,true,true,false,true,true,false,false,false,false,false,false,true,false,false,false,true,false,false,false,true,true,false,true,true,true,false,false,false,false,false,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (2 : ZMod 117651708054973)^((117651708054973-1)/3 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 117651708054973)^((117651708054973-1)/3 : ℕ)=(13763499721588 : ZMod 117651708054973) :=
        ModularPowerBits.certified [false,false,true,false,true,false,false,true,false,false,true,false,false,false,false,false,false,false,true,true,false,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (2 : ZMod 117651708054973)^((117651708054973-1)/7 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 117651708054973)^((117651708054973-1)/7 : ℕ)=(90115587861628 : ZMod 117651708054973) :=
        ModularPowerBits.certified [false,false,true,false,false,true,true,false,true,false,true,true,true,false,true,true,false,true,false,false,true,false,true,false,false,true,true,false,false,false,true,false,true,false,false,true,false,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq13 : (2 : ZMod 117651708054973)^((117651708054973-1)/13 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 117651708054973)^((117651708054973-1)/13 : ℕ)=(56606724118720 : ZMod 117651708054973) :=
        ModularPowerBits.certified [false,false,true,true,false,true,false,true,true,false,false,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,false,false,true,false,false,true,true,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq17 : (2 : ZMod 117651708054973)^((117651708054973-1)/17 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 117651708054973)^((117651708054973-1)/17 : ℕ)=(39838124521839 : ZMod 117651708054973) :=
        ModularPowerBits.certified [false,false,true,true,true,true,true,true,true,false,true,true,false,true,false,false,true,false,false,false,true,true,false,false,true,false,false,true,true,false,true,false,true,true,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq19 : (2 : ZMod 117651708054973)^((117651708054973-1)/19 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 117651708054973)^((117651708054973-1)/19 : ℕ)=(77670834936866 : ZMod 117651708054973) :=
        ModularPowerBits.certified [false,false,true,false,true,false,true,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,false,true,true,true,false,true,true,true,false,true,true,false,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq23 : (2 : ZMod 117651708054973)^((117651708054973-1)/23 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 117651708054973)^((117651708054973-1)/23 : ℕ)=(112302441413857 : ZMod 117651708054973) :=
        ModularPowerBits.certified [false,false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,false,true,false,false,true,false,false,true,true,true,true,true,true,true,true,false,true,true,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7589 : (2 : ZMod 117651708054973)^((117651708054973-1)/7589 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 117651708054973)^((117651708054973-1)/7589 : ℕ)=(56958281430014 : ZMod 117651708054973) :=
        ModularPowerBits.certified [false,false,true,true,false,false,false,false,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,3,3,7,7,7,13,13,17,19,23,7589] : List ℕ), (2 : ZMod 117651708054973)^((117651708054973-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq3,neq3,neq7,neq7,neq7,neq13,neq13,neq17,neq19,neq23,neq7589⟩
    exact test q memb

end Sierpinski.SharpLower
