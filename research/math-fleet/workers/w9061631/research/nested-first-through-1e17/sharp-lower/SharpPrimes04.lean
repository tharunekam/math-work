import SharpPrimes03

namespace Sierpinski.SharpLower

theorem prime158429 : Nat.Prime 158429 := by
  have factors : ∀ t ∈ ([2,2,39607] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime39607⟩
  apply lucas_primality 158429 (2 : ZMod 158429)
  · exact ModularPowerBits.certified [false,false,true,true,true,false,true,true,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,39607] : List ℕ) factors hd
    have neq2 : (2 : ZMod 158429)^((158429-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 158429)^((158429-1)/2 : ℕ)=(158428 : ZMod 158429) :=
        ModularPowerBits.certified [false,true,true,true,false,true,true,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq39607 : (2 : ZMod 158429)^((158429-1)/39607 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 158429)^((158429-1)/39607 : ℕ)=(16 : ZMod 158429) :=
        ModularPowerBits.certified [false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,39607] : List ℕ), (2 : ZMod 158429)^((158429-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq39607⟩
    exact test q memb

theorem prime164023 : Nat.Prime 164023 := by
  have factors : ∀ t ∈ ([2,3,27337] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime27337⟩
  apply lucas_primality 164023 (3 : ZMod 164023)
  · exact ModularPowerBits.certified [false,true,true,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,27337] : List ℕ) factors hd
    have neq2 : (3 : ZMod 164023)^((164023-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 164023)^((164023-1)/2 : ℕ)=(164022 : ZMod 164023) :=
        ModularPowerBits.certified [true,true,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (3 : ZMod 164023)^((164023-1)/3 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 164023)^((164023-1)/3 : ℕ)=(98906 : ZMod 164023) :=
        ModularPowerBits.certified [false,true,false,false,true,false,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq27337 : (3 : ZMod 164023)^((164023-1)/27337 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 164023)^((164023-1)/27337 : ℕ)=(729 : ZMod 164023) :=
        ModularPowerBits.certified [false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,27337] : List ℕ), (3 : ZMod 164023)^((164023-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq27337⟩
    exact test q memb

theorem prime172079 : Nat.Prime 172079 := by
  have factors : ∀ t ∈ ([2,97,887] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime97,prime887⟩
  apply lucas_primality 172079 (13 : ZMod 172079)
  · exact ModularPowerBits.certified [false,true,true,true,false,true,false,false,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,97,887] : List ℕ) factors hd
    have neq2 : (13 : ZMod 172079)^((172079-1)/2 : ℕ) ≠ 1 := by
      have eval : (13 : ZMod 172079)^((172079-1)/2 : ℕ)=(172078 : ZMod 172079) :=
        ModularPowerBits.certified [true,true,true,false,true,false,false,false,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq97 : (13 : ZMod 172079)^((172079-1)/97 : ℕ) ≠ 1 := by
      have eval : (13 : ZMod 172079)^((172079-1)/97 : ℕ)=(16244 : ZMod 172079) :=
        ModularPowerBits.certified [false,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq887 : (13 : ZMod 172079)^((172079-1)/887 : ℕ) ≠ 1 := by
      have eval : (13 : ZMod 172079)^((172079-1)/887 : ℕ)=(70374 : ZMod 172079) :=
        ModularPowerBits.certified [false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,97,887] : List ℕ), (13 : ZMod 172079)^((172079-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq97,neq887⟩
    exact test q memb

theorem prime197947 : Nat.Prime 197947 := by
  have factors : ∀ t ∈ ([2,3,3,7,1571] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime3,prime7,prime1571⟩
  apply lucas_primality 197947 (5 : ZMod 197947)
  · exact ModularPowerBits.certified [false,true,false,true,true,true,false,false,true,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,3,7,1571] : List ℕ) factors hd
    have neq2 : (5 : ZMod 197947)^((197947-1)/2 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 197947)^((197947-1)/2 : ℕ)=(197946 : ZMod 197947) :=
        ModularPowerBits.certified [true,false,true,true,true,false,false,true,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (5 : ZMod 197947)^((197947-1)/3 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 197947)^((197947-1)/3 : ℕ)=(9838 : ZMod 197947) :=
        ModularPowerBits.certified [false,true,true,true,true,true,false,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (5 : ZMod 197947)^((197947-1)/7 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 197947)^((197947-1)/7 : ℕ)=(169524 : ZMod 197947) :=
        ModularPowerBits.certified [false,true,true,false,true,true,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq1571 : (5 : ZMod 197947)^((197947-1)/1571 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 197947)^((197947-1)/1571 : ℕ)=(8810 : ZMod 197947) :=
        ModularPowerBits.certified [false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,3,7,1571] : List ℕ), (5 : ZMod 197947)^((197947-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq3,neq7,neq1571⟩
    exact test q memb

theorem prime223367 : Nat.Prime 223367 := by
  have factors : ∀ t ∈ ([2,11,11,13,71] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime11,prime11,prime13,prime71⟩
  apply lucas_primality 223367 (5 : ZMod 223367)
  · exact ModularPowerBits.certified [false,true,true,false,false,false,false,true,false,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,11,11,13,71] : List ℕ) factors hd
    have neq2 : (5 : ZMod 223367)^((223367-1)/2 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 223367)^((223367-1)/2 : ℕ)=(223366 : ZMod 223367) :=
        ModularPowerBits.certified [true,true,false,false,false,false,true,false,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq11 : (5 : ZMod 223367)^((223367-1)/11 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 223367)^((223367-1)/11 : ℕ)=(46750 : ZMod 223367) :=
        ModularPowerBits.certified [false,true,false,false,true,false,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq13 : (5 : ZMod 223367)^((223367-1)/13 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 223367)^((223367-1)/13 : ℕ)=(72091 : ZMod 223367) :=
        ModularPowerBits.certified [false,true,true,true,true,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq71 : (5 : ZMod 223367)^((223367-1)/71 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 223367)^((223367-1)/71 : ℕ)=(82901 : ZMod 223367) :=
        ModularPowerBits.certified [false,true,false,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,11,11,13,71] : List ℕ), (5 : ZMod 223367)^((223367-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq11,neq11,neq13,neq71⟩
    exact test q memb

theorem prime418337 : Nat.Prime 418337 := by
  have factors : ∀ t ∈ ([2,2,2,2,2,17,769] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime17,prime769⟩
  apply lucas_primality 418337 (3 : ZMod 418337)
  · exact ModularPowerBits.certified [false,false,false,false,false,true,false,false,false,true,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,2,2,2,17,769] : List ℕ) factors hd
    have neq2 : (3 : ZMod 418337)^((418337-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 418337)^((418337-1)/2 : ℕ)=(418336 : ZMod 418337) :=
        ModularPowerBits.certified [false,false,false,false,true,false,false,false,true,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq17 : (3 : ZMod 418337)^((418337-1)/17 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 418337)^((418337-1)/17 : ℕ)=(379890 : ZMod 418337) :=
        ModularPowerBits.certified [false,false,false,false,false,true,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq769 : (3 : ZMod 418337)^((418337-1)/769 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 418337)^((418337-1)/769 : ℕ)=(362781 : ZMod 418337) :=
        ModularPowerBits.certified [false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,2,2,2,17,769] : List ℕ), (3 : ZMod 418337)^((418337-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq2,neq2,neq2,neq17,neq769⟩
    exact test q memb

theorem prime425027 : Nat.Prime 425027 := by
  have factors : ∀ t ∈ ([2,7,7,4337] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime7,prime7,prime4337⟩
  apply lucas_primality 425027 (2 : ZMod 425027)
  · exact ModularPowerBits.certified [false,true,false,false,false,false,true,false,false,false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,7,7,4337] : List ℕ) factors hd
    have neq2 : (2 : ZMod 425027)^((425027-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 425027)^((425027-1)/2 : ℕ)=(425026 : ZMod 425027) :=
        ModularPowerBits.certified [true,false,false,false,false,true,false,false,false,true,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (2 : ZMod 425027)^((425027-1)/7 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 425027)^((425027-1)/7 : ℕ)=(360828 : ZMod 425027) :=
        ModularPowerBits.certified [false,true,true,true,false,true,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq4337 : (2 : ZMod 425027)^((425027-1)/4337 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 425027)^((425027-1)/4337 : ℕ)=(95465 : ZMod 425027) :=
        ModularPowerBits.certified [false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,7,7,4337] : List ℕ), (2 : ZMod 425027)^((425027-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq7,neq7,neq4337⟩
    exact test q memb

theorem prime1390913 : Nat.Prime 1390913 := by
  have factors : ∀ t ∈ ([2,2,2,2,2,2,103,211] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime103,prime211⟩
  apply lucas_primality 1390913 (3 : ZMod 1390913)
  · exact ModularPowerBits.certified [false,false,false,false,false,false,true,false,true,false,false,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,2,2,2,2,103,211] : List ℕ) factors hd
    have neq2 : (3 : ZMod 1390913)^((1390913-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 1390913)^((1390913-1)/2 : ℕ)=(1390912 : ZMod 1390913) :=
        ModularPowerBits.certified [false,false,false,false,false,true,false,true,false,false,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq103 : (3 : ZMod 1390913)^((1390913-1)/103 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 1390913)^((1390913-1)/103 : ℕ)=(387022 : ZMod 1390913) :=
        ModularPowerBits.certified [false,false,false,false,false,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq211 : (3 : ZMod 1390913)^((1390913-1)/211 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 1390913)^((1390913-1)/211 : ℕ)=(210626 : ZMod 1390913) :=
        ModularPowerBits.certified [false,false,false,false,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,2,2,2,2,103,211] : List ℕ), (3 : ZMod 1390913)^((1390913-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq2,neq2,neq2,neq2,neq103,neq211⟩
    exact test q memb

theorem prime1433633 : Nat.Prime 1433633 := by
  have factors : ∀ t ∈ ([2,2,2,2,2,71,631] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime71,prime631⟩
  apply lucas_primality 1433633 (3 : ZMod 1433633)
  · exact ModularPowerBits.certified [false,false,false,false,false,true,false,false,false,false,false,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,2,2,2,71,631] : List ℕ) factors hd
    have neq2 : (3 : ZMod 1433633)^((1433633-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 1433633)^((1433633-1)/2 : ℕ)=(1433632 : ZMod 1433633) :=
        ModularPowerBits.certified [false,false,false,false,true,false,false,false,false,false,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq71 : (3 : ZMod 1433633)^((1433633-1)/71 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 1433633)^((1433633-1)/71 : ℕ)=(225595 : ZMod 1433633) :=
        ModularPowerBits.certified [false,false,false,false,false,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq631 : (3 : ZMod 1433633)^((1433633-1)/631 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 1433633)^((1433633-1)/631 : ℕ)=(1008554 : ZMod 1433633) :=
        ModularPowerBits.certified [false,false,false,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,2,2,2,71,631] : List ℕ), (3 : ZMod 1433633)^((1433633-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq2,neq2,neq2,neq71,neq631⟩
    exact test q memb

theorem prime1786937 : Nat.Prime 1786937 := by
  have factors : ∀ t ∈ ([2,2,2,223367] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime2,prime223367⟩
  apply lucas_primality 1786937 (3 : ZMod 1786937)
  · exact ModularPowerBits.certified [false,false,false,true,true,true,false,false,false,false,true,false,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,2,223367] : List ℕ) factors hd
    have neq2 : (3 : ZMod 1786937)^((1786937-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 1786937)^((1786937-1)/2 : ℕ)=(1786936 : ZMod 1786937) :=
        ModularPowerBits.certified [false,false,true,true,true,false,false,false,false,true,false,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq223367 : (3 : ZMod 1786937)^((1786937-1)/223367 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 1786937)^((1786937-1)/223367 : ℕ)=(6561 : ZMod 1786937) :=
        ModularPowerBits.certified [false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,2,223367] : List ℕ), (3 : ZMod 1786937)^((1786937-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq2,neq223367⟩
    exact test q memb

theorem prime3129323 : Nat.Prime 3129323 := by
  have factors : ∀ t ∈ ([2,7,107,2089] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime7,prime107,prime2089⟩
  apply lucas_primality 3129323 (2 : ZMod 3129323)
  · exact ModularPowerBits.certified [false,true,false,true,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,7,107,2089] : List ℕ) factors hd
    have neq2 : (2 : ZMod 3129323)^((3129323-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 3129323)^((3129323-1)/2 : ℕ)=(3129322 : ZMod 3129323) :=
        ModularPowerBits.certified [true,false,true,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (2 : ZMod 3129323)^((3129323-1)/7 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 3129323)^((3129323-1)/7 : ℕ)=(1971006 : ZMod 3129323) :=
        ModularPowerBits.certified [false,true,true,false,false,false,true,false,false,true,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq107 : (2 : ZMod 3129323)^((3129323-1)/107 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 3129323)^((3129323-1)/107 : ℕ)=(2787982 : ZMod 3129323) :=
        ModularPowerBits.certified [false,true,true,true,true,true,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq2089 : (2 : ZMod 3129323)^((3129323-1)/2089 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 3129323)^((3129323-1)/2089 : ℕ)=(1997898 : ZMod 3129323) :=
        ModularPowerBits.certified [false,true,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,7,107,2089] : List ℕ), (2 : ZMod 3129323)^((3129323-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq7,neq107,neq2089⟩
    exact test q memb

theorem prime3473549 : Nat.Prime 3473549 := by
  have factors : ∀ t ∈ ([2,2,13,67,997] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime13,prime67,prime997⟩
  apply lucas_primality 3473549 (10 : ZMod 3473549)
  · exact ModularPowerBits.certified [false,false,true,true,false,false,false,true,false,false,false,false,false,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,13,67,997] : List ℕ) factors hd
    have neq2 : (10 : ZMod 3473549)^((3473549-1)/2 : ℕ) ≠ 1 := by
      have eval : (10 : ZMod 3473549)^((3473549-1)/2 : ℕ)=(3473548 : ZMod 3473549) :=
        ModularPowerBits.certified [false,true,true,false,false,false,true,false,false,false,false,false,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq13 : (10 : ZMod 3473549)^((3473549-1)/13 : ℕ) ≠ 1 := by
      have eval : (10 : ZMod 3473549)^((3473549-1)/13 : ℕ)=(2799902 : ZMod 3473549) :=
        ModularPowerBits.certified [false,false,true,true,true,true,false,true,true,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq67 : (10 : ZMod 3473549)^((3473549-1)/67 : ℕ) ≠ 1 := by
      have eval : (10 : ZMod 3473549)^((3473549-1)/67 : ℕ)=(3098480 : ZMod 3473549) :=
        ModularPowerBits.certified [false,false,true,false,false,false,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq997 : (10 : ZMod 3473549)^((3473549-1)/997 : ℕ) ≠ 1 := by
      have eval : (10 : ZMod 3473549)^((3473549-1)/997 : ℕ)=(1698825 : ZMod 3473549) :=
        ModularPowerBits.certified [false,false,true,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,13,67,997] : List ℕ), (10 : ZMod 3473549)^((3473549-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq13,neq67,neq997⟩
    exact test q memb

theorem prime4756603 : Nat.Prime 4756603 := by
  have factors : ∀ t ∈ ([2,3,677,1171] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime677,prime1171⟩
  apply lucas_primality 4756603 (2 : ZMod 4756603)
  · exact ModularPowerBits.certified [false,true,false,true,true,true,true,false,false,false,true,false,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,677,1171] : List ℕ) factors hd
    have neq2 : (2 : ZMod 4756603)^((4756603-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 4756603)^((4756603-1)/2 : ℕ)=(4756602 : ZMod 4756603) :=
        ModularPowerBits.certified [true,false,true,true,true,true,false,false,false,true,false,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (2 : ZMod 4756603)^((4756603-1)/3 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 4756603)^((4756603-1)/3 : ℕ)=(3985648 : ZMod 4756603) :=
        ModularPowerBits.certified [false,true,true,true,true,true,true,false,true,false,false,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq677 : (2 : ZMod 4756603)^((4756603-1)/677 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 4756603)^((4756603-1)/677 : ℕ)=(2626759 : ZMod 4756603) :=
        ModularPowerBits.certified [false,true,false,false,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq1171 : (2 : ZMod 4756603)^((4756603-1)/1171 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 4756603)^((4756603-1)/1171 : ℕ)=(97112 : ZMod 4756603) :=
        ModularPowerBits.certified [false,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,677,1171] : List ℕ), (2 : ZMod 4756603)^((4756603-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq677,neq1171⟩
    exact test q memb

theorem prime8366741 : Nat.Prime 8366741 := by
  have factors : ∀ t ∈ ([2,2,5,418337] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime5,prime418337⟩
  apply lucas_primality 8366741 (2 : ZMod 8366741)
  · exact ModularPowerBits.certified [false,false,true,false,true,false,false,true,false,true,false,true,false,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,5,418337] : List ℕ) factors hd
    have neq2 : (2 : ZMod 8366741)^((8366741-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 8366741)^((8366741-1)/2 : ℕ)=(8366740 : ZMod 8366741) :=
        ModularPowerBits.certified [false,true,false,true,false,false,true,false,true,false,true,false,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (2 : ZMod 8366741)^((8366741-1)/5 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 8366741)^((8366741-1)/5 : ℕ)=(2008478 : ZMod 8366741) :=
        ModularPowerBits.certified [false,false,true,false,false,false,false,true,false,false,false,true,false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq418337 : (2 : ZMod 8366741)^((8366741-1)/418337 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 8366741)^((8366741-1)/418337 : ℕ)=(1048576 : ZMod 8366741) :=
        ModularPowerBits.certified [false,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,5,418337] : List ℕ), (2 : ZMod 8366741)^((8366741-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq5,neq418337⟩
    exact test q memb

theorem prime12014201 : Nat.Prime 12014201 := by
  have factors : ∀ t ∈ ([2,2,2,5,5,11,43,127] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime2,prime5,prime5,prime11,prime43,prime127⟩
  apply lucas_primality 12014201 (3 : ZMod 12014201)
  · exact ModularPowerBits.certified [false,false,false,true,true,true,true,false,false,true,false,false,true,false,true,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,2,5,5,11,43,127] : List ℕ) factors hd
    have neq2 : (3 : ZMod 12014201)^((12014201-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 12014201)^((12014201-1)/2 : ℕ)=(12014200 : ZMod 12014201) :=
        ModularPowerBits.certified [false,false,true,true,true,true,false,false,true,false,false,true,false,true,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (3 : ZMod 12014201)^((12014201-1)/5 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 12014201)^((12014201-1)/5 : ℕ)=(2321056 : ZMod 12014201) :=
        ModularPowerBits.certified [false,false,false,true,true,false,false,false,false,true,false,true,false,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq11 : (3 : ZMod 12014201)^((12014201-1)/11 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 12014201)^((12014201-1)/11 : ℕ)=(6536045 : ZMod 12014201) :=
        ModularPowerBits.certified [false,false,false,true,false,true,true,false,false,true,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq43 : (3 : ZMod 12014201)^((12014201-1)/43 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 12014201)^((12014201-1)/43 : ℕ)=(9863104 : ZMod 12014201) :=
        ModularPowerBits.certified [false,false,false,true,false,true,true,false,true,true,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq127 : (3 : ZMod 12014201)^((12014201-1)/127 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 12014201)^((12014201-1)/127 : ℕ)=(7604490 : ZMod 12014201) :=
        ModularPowerBits.certified [false,false,false,true,false,false,false,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,2,5,5,11,43,127] : List ℕ), (3 : ZMod 12014201)^((12014201-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq2,neq5,neq5,neq11,neq43,neq127⟩
    exact test q memb

theorem prime21020119 : Nat.Prime 21020119 := by
  have factors : ∀ t ∈ ([2,3,7,7,19,53,71] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime7,prime7,prime19,prime53,prime71⟩
  apply lucas_primality 21020119 (3 : ZMod 21020119)
  · exact ModularPowerBits.certified [false,true,true,false,true,false,true,true,true,false,true,true,true,true,false,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,7,7,19,53,71] : List ℕ) factors hd
    have neq2 : (3 : ZMod 21020119)^((21020119-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 21020119)^((21020119-1)/2 : ℕ)=(21020118 : ZMod 21020119) :=
        ModularPowerBits.certified [true,true,false,true,false,true,true,true,false,true,true,true,true,false,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (3 : ZMod 21020119)^((21020119-1)/3 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 21020119)^((21020119-1)/3 : ℕ)=(9417880 : ZMod 21020119) :=
        ModularPowerBits.certified [false,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (3 : ZMod 21020119)^((21020119-1)/7 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 21020119)^((21020119-1)/7 : ℕ)=(15038113 : ZMod 21020119) :=
        ModularPowerBits.certified [false,true,false,true,true,true,true,true,true,false,false,false,true,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq19 : (3 : ZMod 21020119)^((21020119-1)/19 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 21020119)^((21020119-1)/19 : ℕ)=(3661081 : ZMod 21020119) :=
        ModularPowerBits.certified [false,true,false,false,true,false,false,true,true,false,false,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq53 : (3 : ZMod 21020119)^((21020119-1)/53 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 21020119)^((21020119-1)/53 : ℕ)=(3329611 : ZMod 21020119) :=
        ModularPowerBits.certified [false,true,true,true,true,true,false,false,true,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq71 : (3 : ZMod 21020119)^((21020119-1)/71 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 21020119)^((21020119-1)/71 : ℕ)=(19468574 : ZMod 21020119) :=
        ModularPowerBits.certified [false,true,false,true,true,true,true,false,false,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,7,7,19,53,71] : List ℕ), (3 : ZMod 21020119)^((21020119-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq7,neq7,neq19,neq53,neq71⟩
    exact test q memb

theorem prime25017119 : Nat.Prime 25017119 := by
  have factors : ∀ t ∈ ([2,7,1786937] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime7,prime1786937⟩
  apply lucas_primality 25017119 (7 : ZMod 25017119)
  · exact ModularPowerBits.certified [false,true,true,true,true,false,false,false,true,true,false,true,true,true,false,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,7,1786937] : List ℕ) factors hd
    have neq2 : (7 : ZMod 25017119)^((25017119-1)/2 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 25017119)^((25017119-1)/2 : ℕ)=(25017118 : ZMod 25017119) :=
        ModularPowerBits.certified [true,true,true,true,false,false,false,true,true,false,true,true,true,false,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (7 : ZMod 25017119)^((25017119-1)/7 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 25017119)^((25017119-1)/7 : ℕ)=(9459295 : ZMod 25017119) :=
        ModularPowerBits.certified [false,true,false,false,true,true,true,false,false,false,false,true,false,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq1786937 : (7 : ZMod 25017119)^((25017119-1)/1786937 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 25017119)^((25017119-1)/1786937 : ℕ)=(8976759 : ZMod 25017119) :=
        ModularPowerBits.certified [false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,7,1786937] : List ℕ), (7 : ZMod 25017119)^((25017119-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq7,neq1786937⟩
    exact test q memb

theorem prime51330997 : Nat.Prime 51330997 := by
  have factors : ∀ t ∈ ([2,2,3,3,3,3,158429] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime3,prime3,prime3,prime3,prime158429⟩
  apply lucas_primality 51330997 (5 : ZMod 51330997)
  · exact ModularPowerBits.certified [false,false,true,false,true,true,false,true,true,true,true,true,true,true,false,false,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,3,3,3,3,158429] : List ℕ) factors hd
    have neq2 : (5 : ZMod 51330997)^((51330997-1)/2 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 51330997)^((51330997-1)/2 : ℕ)=(51330996 : ZMod 51330997) :=
        ModularPowerBits.certified [false,true,false,true,true,false,true,true,true,true,true,true,true,false,false,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (5 : ZMod 51330997)^((51330997-1)/3 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 51330997)^((51330997-1)/3 : ℕ)=(39274225 : ZMod 51330997) :=
        ModularPowerBits.certified [false,false,true,true,true,true,false,false,true,false,true,false,true,false,false,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq158429 : (5 : ZMod 51330997)^((51330997-1)/158429 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 51330997)^((51330997-1)/158429 : ℕ)=(33102476 : ZMod 51330997) :=
        ModularPowerBits.certified [false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,3,3,3,3,158429] : List ℕ), (5 : ZMod 51330997)^((51330997-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq3,neq3,neq3,neq3,neq158429⟩
    exact test q memb

theorem prime72085207 : Nat.Prime 72085207 := by
  have factors : ∀ t ∈ ([2,3,12014201] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime12014201⟩
  apply lucas_primality 72085207 (6 : ZMod 72085207)
  · exact ModularPowerBits.certified [false,true,true,false,true,false,true,true,false,true,true,true,false,true,true,true,true,true,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,12014201] : List ℕ) factors hd
    have neq2 : (6 : ZMod 72085207)^((72085207-1)/2 : ℕ) ≠ 1 := by
      have eval : (6 : ZMod 72085207)^((72085207-1)/2 : ℕ)=(72085206 : ZMod 72085207) :=
        ModularPowerBits.certified [true,true,false,true,false,true,true,false,true,true,true,false,true,true,true,true,true,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (6 : ZMod 72085207)^((72085207-1)/3 : ℕ) ≠ 1 := by
      have eval : (6 : ZMod 72085207)^((72085207-1)/3 : ℕ)=(58394405 : ZMod 72085207) :=
        ModularPowerBits.certified [false,true,false,false,true,true,true,true,false,false,true,false,false,true,false,true,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq12014201 : (6 : ZMod 72085207)^((72085207-1)/12014201 : ℕ) ≠ 1 := by
      have eval : (6 : ZMod 72085207)^((72085207-1)/12014201 : ℕ)=(46656 : ZMod 72085207) :=
        ModularPowerBits.certified [false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,12014201] : List ℕ), (6 : ZMod 72085207)^((72085207-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq12014201⟩
    exact test q memb

theorem prime297179821 : Nat.Prime 297179821 := by
  have factors : ∀ t ∈ ([2,2,3,3,3,5,7,29,2711] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime3,prime3,prime3,prime5,prime7,prime29,prime2711⟩
  apply lucas_primality 297179821 (10 : ZMod 297179821)
  · exact ModularPowerBits.certified [false,false,true,true,false,true,false,true,false,true,false,true,true,false,false,true,false,true,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,3,3,3,5,7,29,2711] : List ℕ) factors hd
    have neq2 : (10 : ZMod 297179821)^((297179821-1)/2 : ℕ) ≠ 1 := by
      have eval : (10 : ZMod 297179821)^((297179821-1)/2 : ℕ)=(297179820 : ZMod 297179821) :=
        ModularPowerBits.certified [false,true,true,false,true,false,true,false,true,false,true,true,false,false,true,false,true,true,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (10 : ZMod 297179821)^((297179821-1)/3 : ℕ) ≠ 1 := by
      have eval : (10 : ZMod 297179821)^((297179821-1)/3 : ℕ)=(54712553 : ZMod 297179821) :=
        ModularPowerBits.certified [false,false,true,false,false,true,true,true,false,false,false,true,false,false,false,true,true,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (10 : ZMod 297179821)^((297179821-1)/5 : ℕ) ≠ 1 := by
      have eval : (10 : ZMod 297179821)^((297179821-1)/5 : ℕ)=(149353674 : ZMod 297179821) :=
        ModularPowerBits.certified [false,false,true,true,true,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (10 : ZMod 297179821)^((297179821-1)/7 : ℕ) ≠ 1 := by
      have eval : (10 : ZMod 297179821)^((297179821-1)/7 : ℕ)=(185850573 : ZMod 297179821) :=
        ModularPowerBits.certified [false,false,true,false,true,true,true,true,false,false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq29 : (10 : ZMod 297179821)^((297179821-1)/29 : ℕ) ≠ 1 := by
      have eval : (10 : ZMod 297179821)^((297179821-1)/29 : ℕ)=(21283999 : ZMod 297179821) :=
        ModularPowerBits.certified [false,false,true,true,true,false,false,true,true,false,true,true,true,false,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq2711 : (10 : ZMod 297179821)^((297179821-1)/2711 : ℕ) ≠ 1 := by
      have eval : (10 : ZMod 297179821)^((297179821-1)/2711 : ℕ)=(143758592 : ZMod 297179821) :=
        ModularPowerBits.certified [false,false,true,false,true,true,false,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,3,3,3,5,7,29,2711] : List ℕ), (10 : ZMod 297179821)^((297179821-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq3,neq3,neq3,neq5,neq7,neq29,neq2711⟩
    exact test q memb

end Sierpinski.SharpLower
