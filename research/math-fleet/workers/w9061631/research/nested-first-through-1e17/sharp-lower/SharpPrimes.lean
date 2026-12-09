import SharpPrimes05

namespace Sierpinski.SharpLower

theorem prime1034592179143069 : Nat.Prime 1034592179143069 := by
  have factors : ∀ t ∈ ([2,2,3,3,7,13,17,18577034029] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime3,prime3,prime7,prime13,prime17,prime18577034029⟩
  apply lucas_primality 1034592179143069 (2 : ZMod 1034592179143069)
  · exact ModularPowerBits.certified [false,false,true,true,true,false,false,true,true,false,false,false,false,false,true,false,true,true,false,false,true,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,true,true,true,true,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,3,3,7,13,17,18577034029] : List ℕ) factors hd
    have neq2 : (2 : ZMod 1034592179143069)^((1034592179143069-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1034592179143069)^((1034592179143069-1)/2 : ℕ)=(1034592179143068 : ZMod 1034592179143069) :=
        ModularPowerBits.certified [false,true,true,true,false,false,true,true,false,false,false,false,false,true,false,true,true,false,false,true,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,true,true,true,true,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (2 : ZMod 1034592179143069)^((1034592179143069-1)/3 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1034592179143069)^((1034592179143069-1)/3 : ℕ)=(817821473750509 : ZMod 1034592179143069) :=
        ModularPowerBits.certified [false,false,true,false,true,true,false,false,true,true,false,true,false,true,true,false,false,true,true,false,false,false,true,true,true,true,false,true,false,true,true,true,false,true,true,false,false,true,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (2 : ZMod 1034592179143069)^((1034592179143069-1)/7 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1034592179143069)^((1034592179143069-1)/7 : ℕ)=(785001910303084 : ZMod 1034592179143069) :=
        ModularPowerBits.certified [false,false,true,false,false,false,false,true,false,true,false,false,true,false,true,false,true,true,true,false,false,true,true,true,true,true,false,true,true,false,false,false,false,false,true,true,false,true,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq13 : (2 : ZMod 1034592179143069)^((1034592179143069-1)/13 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1034592179143069)^((1034592179143069-1)/13 : ℕ)=(610120030217730 : ZMod 1034592179143069) :=
        ModularPowerBits.certified [false,false,true,true,false,false,false,false,true,false,true,false,false,false,false,false,true,true,true,true,true,false,true,true,false,false,false,true,true,false,false,true,true,false,false,false,false,true,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq17 : (2 : ZMod 1034592179143069)^((1034592179143069-1)/17 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1034592179143069)^((1034592179143069-1)/17 : ℕ)=(231335799434505 : ZMod 1034592179143069) :=
        ModularPowerBits.certified [false,false,true,true,true,false,true,true,true,true,false,false,false,false,false,false,true,true,false,false,false,true,false,false,true,false,false,false,true,true,false,true,true,false,false,true,true,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq18577034029 : (2 : ZMod 1034592179143069)^((1034592179143069-1)/18577034029 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 1034592179143069)^((1034592179143069-1)/18577034029 : ℕ)=(567367678423850 : ZMod 1034592179143069) :=
        ModularPowerBits.certified [false,false,true,true,false,false,false,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,3,3,7,13,17,18577034029] : List ℕ), (2 : ZMod 1034592179143069)^((1034592179143069-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq3,neq3,neq7,neq13,neq17,neq18577034029⟩
    exact test q memb

theorem prime2414048418000493 : Nat.Prime 2414048418000493 := by
  have factors : ∀ t ∈ ([2,2,3,7,7,13,17,18577034029] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime3,prime7,prime7,prime13,prime17,prime18577034029⟩
  apply lucas_primality 2414048418000493 (5 : ZMod 2414048418000493)
  · exact ModularPowerBits.certified [false,false,true,true,false,true,true,false,false,true,true,true,false,true,true,true,false,false,true,true,false,true,true,false,false,true,false,false,true,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,3,7,7,13,17,18577034029] : List ℕ) factors hd
    have neq2 : (5 : ZMod 2414048418000493)^((2414048418000493-1)/2 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 2414048418000493)^((2414048418000493-1)/2 : ℕ)=(2414048418000492 : ZMod 2414048418000493) :=
        ModularPowerBits.certified [false,true,true,false,true,true,false,false,true,true,true,false,true,true,true,false,false,true,true,false,true,true,false,false,true,false,false,true,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (5 : ZMod 2414048418000493)^((2414048418000493-1)/3 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 2414048418000493)^((2414048418000493-1)/3 : ℕ)=(1519379436914156 : ZMod 2414048418000493) :=
        ModularPowerBits.certified [false,false,true,false,false,true,false,false,false,true,false,true,true,true,true,true,false,true,true,true,false,false,true,true,false,false,false,false,true,false,true,true,false,true,false,true,true,false,true,true,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (5 : ZMod 2414048418000493)^((2414048418000493-1)/7 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 2414048418000493)^((2414048418000493-1)/7 : ℕ)=(1023169485964831 : ZMod 2414048418000493) :=
        ModularPowerBits.certified [false,false,true,false,true,true,false,false,true,true,false,true,false,true,true,false,false,true,true,false,false,false,true,true,true,true,false,true,false,true,true,true,false,true,true,false,false,true,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq13 : (5 : ZMod 2414048418000493)^((2414048418000493-1)/13 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 2414048418000493)^((2414048418000493-1)/13 : ℕ)=(1250242521955432 : ZMod 2414048418000493) :=
        ModularPowerBits.certified [false,false,true,true,true,false,false,false,true,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,false,true,false,true,true,true,false,true,true,true,false,false,false,true,true,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq17 : (5 : ZMod 2414048418000493)^((2414048418000493-1)/17 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 2414048418000493)^((2414048418000493-1)/17 : ℕ)=(716815395476235 : ZMod 2414048418000493) :=
        ModularPowerBits.certified [false,false,true,true,false,true,false,true,true,true,false,false,true,true,false,true,true,false,false,false,true,false,true,false,true,false,true,true,true,false,false,true,false,true,true,false,false,true,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq18577034029 : (5 : ZMod 2414048418000493)^((2414048418000493-1)/18577034029 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 2414048418000493)^((2414048418000493-1)/18577034029 : ℕ)=(1135155890389135 : ZMod 2414048418000493) :=
        ModularPowerBits.certified [false,false,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,3,7,7,13,17,18577034029] : List ℕ), (5 : ZMod 2414048418000493)^((2414048418000493-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq3,neq7,neq7,neq13,neq17,neq18577034029⟩
    exact test q memb

theorem prime3621072627000739 : Nat.Prime 3621072627000739 := by
  have factors : ∀ t ∈ ([2,3,3,7,7,13,17,18577034029] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime3,prime7,prime7,prime13,prime17,prime18577034029⟩
  apply lucas_primality 3621072627000739 (7 : ZMod 3621072627000739)
  · exact ModularPowerBits.certified [false,true,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true,false,false,false,true,false,true,true,true,false,true,false,true,false,true,false,false,false,true,true,false,true,false,true,false,true,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,3,7,7,13,17,18577034029] : List ℕ) factors hd
    have neq2 : (7 : ZMod 3621072627000739)^((3621072627000739-1)/2 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 3621072627000739)^((3621072627000739-1)/2 : ℕ)=(3621072627000738 : ZMod 3621072627000739) :=
        ModularPowerBits.certified [true,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true,false,false,false,true,false,true,true,true,false,true,false,true,false,true,false,false,false,true,true,false,true,false,true,false,true,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (7 : ZMod 3621072627000739)^((3621072627000739-1)/3 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 3621072627000739)^((3621072627000739-1)/3 : ℕ)=(1136663520245486 : ZMod 3621072627000739) :=
        ModularPowerBits.certified [false,true,true,false,true,true,false,false,true,true,true,false,true,true,true,false,false,true,true,false,true,true,false,false,true,false,false,true,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (7 : ZMod 3621072627000739)^((3621072627000739-1)/7 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 3621072627000739)^((3621072627000739-1)/7 : ℕ)=(2911863226283686 : ZMod 3621072627000739) :=
        ModularPowerBits.certified [false,true,true,true,false,false,true,true,false,false,false,false,false,true,false,true,true,false,false,true,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,true,true,true,true,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq13 : (7 : ZMod 3621072627000739)^((3621072627000739-1)/13 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 3621072627000739)^((3621072627000739-1)/13 : ℕ)=(615820112616485 : ZMod 3621072627000739) :=
        ModularPowerBits.certified [false,true,false,true,false,true,false,true,true,false,false,false,true,false,false,true,false,false,true,true,false,false,false,false,true,true,true,false,true,false,false,true,true,false,true,false,true,false,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq17 : (7 : ZMod 3621072627000739)^((3621072627000739-1)/17 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 3621072627000739)^((3621072627000739-1)/17 : ℕ)=(1093787348756433 : ZMod 3621072627000739) :=
        ModularPowerBits.certified [false,true,false,false,false,false,false,true,true,false,true,true,false,false,false,true,false,true,false,true,true,true,true,true,true,true,false,true,false,true,true,true,true,false,false,true,true,true,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq18577034029 : (7 : ZMod 3621072627000739)^((3621072627000739-1)/18577034029 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 3621072627000739)^((3621072627000739-1)/18577034029 : ℕ)=(2129424399351075 : ZMod 3621072627000739) :=
        ModularPowerBits.certified [false,true,false,true,false,true,true,false,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,3,7,7,13,17,18577034029] : List ℕ), (7 : ZMod 3621072627000739)^((3621072627000739-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq3,neq7,neq7,neq13,neq17,neq18577034029⟩
    exact test q memb

theorem prime7242145254001477 : Nat.Prime 7242145254001477 := by
  have factors : ∀ t ∈ ([2,2,3,3,7,7,13,17,18577034029] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime3,prime3,prime7,prime7,prime13,prime17,prime18577034029⟩
  apply lucas_primality 7242145254001477 (2 : ZMod 7242145254001477)
  · exact ModularPowerBits.certified [false,false,true,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true,false,false,false,true,false,true,true,true,false,true,false,true,false,true,false,false,false,true,true,false,true,false,true,false,true,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,3,3,7,7,13,17,18577034029] : List ℕ) factors hd
    have neq2 : (2 : ZMod 7242145254001477)^((7242145254001477-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 7242145254001477)^((7242145254001477-1)/2 : ℕ)=(7242145254001476 : ZMod 7242145254001477) :=
        ModularPowerBits.certified [false,true,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,true,false,false,false,true,false,true,true,true,false,true,false,true,false,true,false,false,false,true,true,false,true,false,true,false,true,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (2 : ZMod 7242145254001477)^((7242145254001477-1)/3 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 7242145254001477)^((7242145254001477-1)/3 : ℕ)=(4217727111496074 : ZMod 7242145254001477) :=
        ModularPowerBits.certified [false,false,true,true,false,true,true,false,false,true,true,true,false,true,true,true,false,false,true,true,false,true,true,false,false,true,false,false,true,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (2 : ZMod 7242145254001477)^((7242145254001477-1)/7 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 7242145254001477)^((7242145254001477-1)/7 : ℕ)=(2126079844964866 : ZMod 7242145254001477) :=
        ModularPowerBits.certified [false,false,true,true,true,false,false,true,true,false,false,false,false,false,true,false,true,true,false,false,true,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,true,true,true,true,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq13 : (2 : ZMod 7242145254001477)^((7242145254001477-1)/13 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 7242145254001477)^((7242145254001477-1)/13 : ℕ)=(3327830393474228 : ZMod 7242145254001477) :=
        ModularPowerBits.certified [false,false,true,false,true,false,true,false,true,true,false,false,false,true,false,false,true,false,false,true,true,false,false,false,false,true,true,true,false,true,false,false,true,true,false,true,false,true,false,true,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq17 : (2 : ZMod 7242145254001477)^((7242145254001477-1)/17 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 7242145254001477)^((7242145254001477-1)/17 : ℕ)=(1968256120330666 : ZMod 7242145254001477) :=
        ModularPowerBits.certified [false,false,true,false,false,false,false,false,true,true,false,true,true,false,false,false,true,false,true,false,true,true,true,true,true,true,true,false,true,false,true,true,true,true,false,false,true,true,true,false,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq18577034029 : (2 : ZMod 7242145254001477)^((7242145254001477-1)/18577034029 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 7242145254001477)^((7242145254001477-1)/18577034029 : ℕ)=(1685415849189510 : ZMod 7242145254001477) :=
        ModularPowerBits.certified [false,false,true,false,true,false,true,true,false,true,false,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,3,3,7,7,13,17,18577034029] : List ℕ), (2 : ZMod 7242145254001477)^((7242145254001477-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq3,neq3,neq7,neq7,neq13,neq17,neq18577034029⟩
    exact test q memb

end Sierpinski.SharpLower
