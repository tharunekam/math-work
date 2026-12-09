import SharpPrimes02

namespace Sierpinski.SharpLower

theorem prime3109 : Nat.Prime 3109 := by
  have factors : ∀ t ∈ ([2,2,3,7,37] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime3,prime7,prime37⟩
  apply lucas_primality 3109 (6 : ZMod 3109)
  · exact ModularPowerBits.certified [false,false,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,3,7,37] : List ℕ) factors hd
    have neq2 : (6 : ZMod 3109)^((3109-1)/2 : ℕ) ≠ 1 := by
      have eval : (6 : ZMod 3109)^((3109-1)/2 : ℕ)=(3108 : ZMod 3109) :=
        ModularPowerBits.certified [false,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (6 : ZMod 3109)^((3109-1)/3 : ℕ) ≠ 1 := by
      have eval : (6 : ZMod 3109)^((3109-1)/3 : ℕ)=(2023 : ZMod 3109) :=
        ModularPowerBits.certified [false,false,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (6 : ZMod 3109)^((3109-1)/7 : ℕ) ≠ 1 := by
      have eval : (6 : ZMod 3109)^((3109-1)/7 : ℕ)=(1652 : ZMod 3109) :=
        ModularPowerBits.certified [false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq37 : (6 : ZMod 3109)^((3109-1)/37 : ℕ) ≠ 1 := by
      have eval : (6 : ZMod 3109)^((3109-1)/37 : ℕ)=(621 : ZMod 3109) :=
        ModularPowerBits.certified [false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,3,7,37] : List ℕ), (6 : ZMod 3109)^((3109-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq3,neq7,neq37⟩
    exact test q memb

theorem prime3469 : Nat.Prime 3469 := by
  have factors : ∀ t ∈ ([2,2,3,17,17] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime3,prime17,prime17⟩
  apply lucas_primality 3469 (2 : ZMod 3469)
  · exact ModularPowerBits.certified [false,false,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,3,17,17] : List ℕ) factors hd
    have neq2 : (2 : ZMod 3469)^((3469-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 3469)^((3469-1)/2 : ℕ)=(3468 : ZMod 3469) :=
        ModularPowerBits.certified [false,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (2 : ZMod 3469)^((3469-1)/3 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 3469)^((3469-1)/3 : ℕ)=(1785 : ZMod 3469) :=
        ModularPowerBits.certified [false,false,true,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq17 : (2 : ZMod 3469)^((3469-1)/17 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 3469)^((3469-1)/17 : ℕ)=(1095 : ZMod 3469) :=
        ModularPowerBits.certified [false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,3,17,17] : List ℕ), (2 : ZMod 3469)^((3469-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq3,neq17,neq17⟩
    exact test q memb

theorem prime3779 : Nat.Prime 3779 := by
  have factors : ∀ t ∈ ([2,1889] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime1889⟩
  apply lucas_primality 3779 (2 : ZMod 3779)
  · exact ModularPowerBits.certified [false,true,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,1889] : List ℕ) factors hd
    have neq2 : (2 : ZMod 3779)^((3779-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 3779)^((3779-1)/2 : ℕ)=(3778 : ZMod 3779) :=
        ModularPowerBits.certified [true,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq1889 : (2 : ZMod 3779)^((3779-1)/1889 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 3779)^((3779-1)/1889 : ℕ)=(4 : ZMod 3779) :=
        ModularPowerBits.certified [false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,1889] : List ℕ), (2 : ZMod 3779)^((3779-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq1889⟩
    exact test q memb

theorem prime4337 : Nat.Prime 4337 := by
  have factors : ∀ t ∈ ([2,2,2,2,271] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime2,prime2,prime271⟩
  apply lucas_primality 4337 (3 : ZMod 4337)
  · exact ModularPowerBits.certified [false,false,false,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,2,2,271] : List ℕ) factors hd
    have neq2 : (3 : ZMod 4337)^((4337-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 4337)^((4337-1)/2 : ℕ)=(4336 : ZMod 4337) :=
        ModularPowerBits.certified [false,false,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq271 : (3 : ZMod 4337)^((4337-1)/271 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 4337)^((4337-1)/271 : ℕ)=(1996 : ZMod 4337) :=
        ModularPowerBits.certified [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,2,2,271] : List ℕ), (3 : ZMod 4337)^((4337-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq2,neq2,neq271⟩
    exact test q memb

theorem prime4451 : Nat.Prime 4451 := by
  have factors : ∀ t ∈ ([2,5,5,89] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime5,prime5,prime89⟩
  apply lucas_primality 4451 (2 : ZMod 4451)
  · exact ModularPowerBits.certified [false,true,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,5,5,89] : List ℕ) factors hd
    have neq2 : (2 : ZMod 4451)^((4451-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 4451)^((4451-1)/2 : ℕ)=(4450 : ZMod 4451) :=
        ModularPowerBits.certified [true,false,false,false,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (2 : ZMod 4451)^((4451-1)/5 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 4451)^((4451-1)/5 : ℕ)=(2174 : ZMod 4451) :=
        ModularPowerBits.certified [false,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq89 : (2 : ZMod 4451)^((4451-1)/89 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 4451)^((4451-1)/89 : ℕ)=(3833 : ZMod 4451) :=
        ModularPowerBits.certified [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,5,5,89] : List ℕ), (2 : ZMod 4451)^((4451-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq5,neq5,neq89⟩
    exact test q memb

theorem prime5653 : Nat.Prime 5653 := by
  have factors : ∀ t ∈ ([2,2,3,3,157] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime3,prime3,prime157⟩
  apply lucas_primality 5653 (5 : ZMod 5653)
  · exact ModularPowerBits.certified [false,false,true,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,3,3,157] : List ℕ) factors hd
    have neq2 : (5 : ZMod 5653)^((5653-1)/2 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 5653)^((5653-1)/2 : ℕ)=(5652 : ZMod 5653) :=
        ModularPowerBits.certified [false,true,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (5 : ZMod 5653)^((5653-1)/3 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 5653)^((5653-1)/3 : ℕ)=(4912 : ZMod 5653) :=
        ModularPowerBits.certified [false,false,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq157 : (5 : ZMod 5653)^((5653-1)/157 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 5653)^((5653-1)/157 : ℕ)=(357 : ZMod 5653) :=
        ModularPowerBits.certified [false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,3,3,157] : List ℕ), (5 : ZMod 5653)^((5653-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq3,neq3,neq157⟩
    exact test q memb

theorem prime7589 : Nat.Prime 7589 := by
  have factors : ∀ t ∈ ([2,2,7,271] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime7,prime271⟩
  apply lucas_primality 7589 (2 : ZMod 7589)
  · exact ModularPowerBits.certified [false,false,true,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,7,271] : List ℕ) factors hd
    have neq2 : (2 : ZMod 7589)^((7589-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 7589)^((7589-1)/2 : ℕ)=(7588 : ZMod 7589) :=
        ModularPowerBits.certified [false,true,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (2 : ZMod 7589)^((7589-1)/7 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 7589)^((7589-1)/7 : ℕ)=(4417 : ZMod 7589) :=
        ModularPowerBits.certified [false,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq271 : (2 : ZMod 7589)^((7589-1)/271 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 7589)^((7589-1)/271 : ℕ)=(4937 : ZMod 7589) :=
        ModularPowerBits.certified [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,7,271] : List ℕ), (2 : ZMod 7589)^((7589-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq7,neq271⟩
    exact test q memb

theorem prime7717 : Nat.Prime 7717 := by
  have factors : ∀ t ∈ ([2,2,3,643] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime3,prime643⟩
  apply lucas_primality 7717 (2 : ZMod 7717)
  · exact ModularPowerBits.certified [false,false,true,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,3,643] : List ℕ) factors hd
    have neq2 : (2 : ZMod 7717)^((7717-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 7717)^((7717-1)/2 : ℕ)=(7716 : ZMod 7717) :=
        ModularPowerBits.certified [false,true,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (2 : ZMod 7717)^((7717-1)/3 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 7717)^((7717-1)/3 : ℕ)=(4277 : ZMod 7717) :=
        ModularPowerBits.certified [false,false,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq643 : (2 : ZMod 7717)^((7717-1)/643 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 7717)^((7717-1)/643 : ℕ)=(4096 : ZMod 7717) :=
        ModularPowerBits.certified [false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,3,643] : List ℕ), (2 : ZMod 7717)^((7717-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq3,neq643⟩
    exact test q memb

theorem prime12437 : Nat.Prime 12437 := by
  have factors : ∀ t ∈ ([2,2,3109] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime3109⟩
  apply lucas_primality 12437 (2 : ZMod 12437)
  · exact ModularPowerBits.certified [false,false,true,false,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,3109] : List ℕ) factors hd
    have neq2 : (2 : ZMod 12437)^((12437-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 12437)^((12437-1)/2 : ℕ)=(12436 : ZMod 12437) :=
        ModularPowerBits.certified [false,true,false,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3109 : (2 : ZMod 12437)^((12437-1)/3109 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 12437)^((12437-1)/3109 : ℕ)=(16 : ZMod 12437) :=
        ModularPowerBits.certified [false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,3109] : List ℕ), (2 : ZMod 12437)^((12437-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq3109⟩
    exact test q memb

theorem prime16061 : Nat.Prime 16061 := by
  have factors : ∀ t ∈ ([2,2,5,11,73] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime5,prime11,prime73⟩
  apply lucas_primality 16061 (12 : ZMod 16061)
  · exact ModularPowerBits.certified [false,false,true,true,true,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,5,11,73] : List ℕ) factors hd
    have neq2 : (12 : ZMod 16061)^((16061-1)/2 : ℕ) ≠ 1 := by
      have eval : (12 : ZMod 16061)^((16061-1)/2 : ℕ)=(16060 : ZMod 16061) :=
        ModularPowerBits.certified [false,true,true,true,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (12 : ZMod 16061)^((16061-1)/5 : ℕ) ≠ 1 := by
      have eval : (12 : ZMod 16061)^((16061-1)/5 : ℕ)=(7618 : ZMod 16061) :=
        ModularPowerBits.certified [false,false,true,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq11 : (12 : ZMod 16061)^((16061-1)/11 : ℕ) ≠ 1 := by
      have eval : (12 : ZMod 16061)^((16061-1)/11 : ℕ)=(5796 : ZMod 16061) :=
        ModularPowerBits.certified [false,false,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq73 : (12 : ZMod 16061)^((16061-1)/73 : ℕ) ≠ 1 := by
      have eval : (12 : ZMod 16061)^((16061-1)/73 : ℕ)=(6997 : ZMod 16061) :=
        ModularPowerBits.certified [false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,5,11,73] : List ℕ), (12 : ZMod 16061)^((16061-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq5,neq11,neq73⟩
    exact test q memb

theorem prime16931 : Nat.Prime 16931 := by
  have factors : ∀ t ∈ ([2,5,1693] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime5,prime1693⟩
  apply lucas_primality 16931 (2 : ZMod 16931)
  · exact ModularPowerBits.certified [false,true,false,false,false,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,5,1693] : List ℕ) factors hd
    have neq2 : (2 : ZMod 16931)^((16931-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 16931)^((16931-1)/2 : ℕ)=(16930 : ZMod 16931) :=
        ModularPowerBits.certified [true,false,false,false,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (2 : ZMod 16931)^((16931-1)/5 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 16931)^((16931-1)/5 : ℕ)=(14538 : ZMod 16931) :=
        ModularPowerBits.certified [false,true,false,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq1693 : (2 : ZMod 16931)^((16931-1)/1693 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 16931)^((16931-1)/1693 : ℕ)=(1024 : ZMod 16931) :=
        ModularPowerBits.certified [false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,5,1693] : List ℕ), (2 : ZMod 16931)^((16931-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq5,neq1693⟩
    exact test q memb

theorem prime21191 : Nat.Prime 21191 := by
  have factors : ∀ t ∈ ([2,5,13,163] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime5,prime13,prime163⟩
  apply lucas_primality 21191 (7 : ZMod 21191)
  · exact ModularPowerBits.certified [false,true,true,false,false,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,5,13,163] : List ℕ) factors hd
    have neq2 : (7 : ZMod 21191)^((21191-1)/2 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 21191)^((21191-1)/2 : ℕ)=(21190 : ZMod 21191) :=
        ModularPowerBits.certified [true,true,false,false,false,true,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (7 : ZMod 21191)^((21191-1)/5 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 21191)^((21191-1)/5 : ℕ)=(3032 : ZMod 21191) :=
        ModularPowerBits.certified [false,true,true,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq13 : (7 : ZMod 21191)^((21191-1)/13 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 21191)^((21191-1)/13 : ℕ)=(19951 : ZMod 21191) :=
        ModularPowerBits.certified [false,true,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq163 : (7 : ZMod 21191)^((21191-1)/163 : ℕ) ≠ 1 := by
      have eval : (7 : ZMod 21191)^((21191-1)/163 : ℕ)=(5489 : ZMod 21191) :=
        ModularPowerBits.certified [false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,5,13,163] : List ℕ), (7 : ZMod 21191)^((21191-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq5,neq13,neq163⟩
    exact test q memb

theorem prime27337 : Nat.Prime 27337 := by
  have factors : ∀ t ∈ ([2,2,2,3,17,67] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime2,prime3,prime17,prime67⟩
  apply lucas_primality 27337 (5 : ZMod 27337)
  · exact ModularPowerBits.certified [false,false,false,true,false,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,2,3,17,67] : List ℕ) factors hd
    have neq2 : (5 : ZMod 27337)^((27337-1)/2 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 27337)^((27337-1)/2 : ℕ)=(27336 : ZMod 27337) :=
        ModularPowerBits.certified [false,false,true,false,false,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (5 : ZMod 27337)^((27337-1)/3 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 27337)^((27337-1)/3 : ℕ)=(23060 : ZMod 27337) :=
        ModularPowerBits.certified [false,false,false,true,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq17 : (5 : ZMod 27337)^((27337-1)/17 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 27337)^((27337-1)/17 : ℕ)=(23138 : ZMod 27337) :=
        ModularPowerBits.certified [false,false,false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq67 : (5 : ZMod 27337)^((27337-1)/67 : ℕ) ≠ 1 := by
      have eval : (5 : ZMod 27337)^((27337-1)/67 : ℕ)=(4538 : ZMod 27337) :=
        ModularPowerBits.certified [false,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,2,3,17,67] : List ℕ), (5 : ZMod 27337)^((27337-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq2,neq3,neq17,neq67⟩
    exact test q memb

theorem prime32059 : Nat.Prime 32059 := by
  have factors : ∀ t ∈ ([2,3,3,13,137] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime3,prime13,prime137⟩
  apply lucas_primality 32059 (2 : ZMod 32059)
  · exact ModularPowerBits.certified [false,true,false,true,true,true,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,3,13,137] : List ℕ) factors hd
    have neq2 : (2 : ZMod 32059)^((32059-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 32059)^((32059-1)/2 : ℕ)=(32058 : ZMod 32059) :=
        ModularPowerBits.certified [true,false,true,true,true,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (2 : ZMod 32059)^((32059-1)/3 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 32059)^((32059-1)/3 : ℕ)=(12659 : ZMod 32059) :=
        ModularPowerBits.certified [false,true,true,true,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq13 : (2 : ZMod 32059)^((32059-1)/13 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 32059)^((32059-1)/13 : ℕ)=(8167 : ZMod 32059) :=
        ModularPowerBits.certified [false,true,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq137 : (2 : ZMod 32059)^((32059-1)/137 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 32059)^((32059-1)/137 : ℕ)=(4189 : ZMod 32059) :=
        ModularPowerBits.certified [false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,3,13,137] : List ℕ), (2 : ZMod 32059)^((32059-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq3,neq13,neq137⟩
    exact test q memb

theorem prime34763 : Nat.Prime 34763 := by
  have factors : ∀ t ∈ ([2,7,13,191] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime7,prime13,prime191⟩
  apply lucas_primality 34763 (2 : ZMod 34763)
  · exact ModularPowerBits.certified [false,true,false,true,false,false,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,7,13,191] : List ℕ) factors hd
    have neq2 : (2 : ZMod 34763)^((34763-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 34763)^((34763-1)/2 : ℕ)=(34762 : ZMod 34763) :=
        ModularPowerBits.certified [true,false,true,false,false,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (2 : ZMod 34763)^((34763-1)/7 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 34763)^((34763-1)/7 : ℕ)=(7547 : ZMod 34763) :=
        ModularPowerBits.certified [false,true,true,false,false,true,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq13 : (2 : ZMod 34763)^((34763-1)/13 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 34763)^((34763-1)/13 : ℕ)=(27591 : ZMod 34763) :=
        ModularPowerBits.certified [false,true,false,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq191 : (2 : ZMod 34763)^((34763-1)/191 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 34763)^((34763-1)/191 : ℕ)=(31210 : ZMod 34763) :=
        ModularPowerBits.certified [false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,7,13,191] : List ℕ), (2 : ZMod 34763)^((34763-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq7,neq13,neq191⟩
    exact test q memb

theorem prime35983 : Nat.Prime 35983 := by
  have factors : ∀ t ∈ ([2,3,3,1999] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime3,prime1999⟩
  apply lucas_primality 35983 (3 : ZMod 35983)
  · exact ModularPowerBits.certified [false,true,true,true,false,false,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,3,1999] : List ℕ) factors hd
    have neq2 : (3 : ZMod 35983)^((35983-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 35983)^((35983-1)/2 : ℕ)=(35982 : ZMod 35983) :=
        ModularPowerBits.certified [true,true,true,false,false,false,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (3 : ZMod 35983)^((35983-1)/3 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 35983)^((35983-1)/3 : ℕ)=(5093 : ZMod 35983) :=
        ModularPowerBits.certified [false,true,false,true,true,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq1999 : (3 : ZMod 35983)^((35983-1)/1999 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 35983)^((35983-1)/1999 : ℕ)=(27511 : ZMod 35983) :=
        ModularPowerBits.certified [false,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,3,1999] : List ℕ), (3 : ZMod 35983)^((35983-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq3,neq1999⟩
    exact test q memb

theorem prime39607 : Nat.Prime 39607 := by
  have factors : ∀ t ∈ ([2,3,7,23,41] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime7,prime23,prime41⟩
  apply lucas_primality 39607 (3 : ZMod 39607)
  · exact ModularPowerBits.certified [false,true,true,false,true,true,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,3,7,23,41] : List ℕ) factors hd
    have neq2 : (3 : ZMod 39607)^((39607-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 39607)^((39607-1)/2 : ℕ)=(39606 : ZMod 39607) :=
        ModularPowerBits.certified [true,true,false,true,true,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (3 : ZMod 39607)^((39607-1)/3 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 39607)^((39607-1)/3 : ℕ)=(19347 : ZMod 39607) :=
        ModularPowerBits.certified [false,true,false,false,true,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7 : (3 : ZMod 39607)^((39607-1)/7 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 39607)^((39607-1)/7 : ℕ)=(6705 : ZMod 39607) :=
        ModularPowerBits.certified [false,true,false,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq23 : (3 : ZMod 39607)^((39607-1)/23 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 39607)^((39607-1)/23 : ℕ)=(30330 : ZMod 39607) :=
        ModularPowerBits.certified [false,true,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq41 : (3 : ZMod 39607)^((39607-1)/41 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 39607)^((39607-1)/41 : ℕ)=(23001 : ZMod 39607) :=
        ModularPowerBits.certified [false,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,3,7,23,41] : List ℕ), (3 : ZMod 39607)^((39607-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq3,neq7,neq23,neq41⟩
    exact test q memb

theorem prime49033 : Nat.Prime 49033 := by
  have factors : ∀ t ∈ ([2,2,2,3,3,3,227] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime2,prime3,prime3,prime3,prime227⟩
  apply lucas_primality 49033 (10 : ZMod 49033)
  · exact ModularPowerBits.certified [false,false,false,true,false,false,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,2,3,3,3,227] : List ℕ) factors hd
    have neq2 : (10 : ZMod 49033)^((49033-1)/2 : ℕ) ≠ 1 := by
      have eval : (10 : ZMod 49033)^((49033-1)/2 : ℕ)=(49032 : ZMod 49033) :=
        ModularPowerBits.certified [false,false,true,false,false,false,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3 : (10 : ZMod 49033)^((49033-1)/3 : ℕ) ≠ 1 := by
      have eval : (10 : ZMod 49033)^((49033-1)/3 : ℕ)=(39825 : ZMod 49033) :=
        ModularPowerBits.certified [false,false,false,true,true,false,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq227 : (10 : ZMod 49033)^((49033-1)/227 : ℕ) ≠ 1 := by
      have eval : (10 : ZMod 49033)^((49033-1)/227 : ℕ)=(3601 : ZMod 49033) :=
        ModularPowerBits.certified [false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,2,3,3,3,227] : List ℕ), (10 : ZMod 49033)^((49033-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq2,neq3,neq3,neq3,neq227⟩
    exact test q memb

theorem prime77171 : Nat.Prime 77171 := by
  have factors : ∀ t ∈ ([2,5,7717] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime5,prime7717⟩
  apply lucas_primality 77171 (2 : ZMod 77171)
  · exact ModularPowerBits.certified [false,true,false,false,true,true,true,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,5,7717] : List ℕ) factors hd
    have neq2 : (2 : ZMod 77171)^((77171-1)/2 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 77171)^((77171-1)/2 : ℕ)=(77170 : ZMod 77171) :=
        ModularPowerBits.certified [true,false,false,true,true,true,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq5 : (2 : ZMod 77171)^((77171-1)/5 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 77171)^((77171-1)/5 : ℕ)=(71592 : ZMod 77171) :=
        ModularPowerBits.certified [false,true,false,true,false,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq7717 : (2 : ZMod 77171)^((77171-1)/7717 : ℕ) ≠ 1 := by
      have eval : (2 : ZMod 77171)^((77171-1)/7717 : ℕ)=(1024 : ZMod 77171) :=
        ModularPowerBits.certified [false,true,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,5,7717] : List ℕ), (2 : ZMod 77171)^((77171-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq5,neq7717⟩
    exact test q memb

theorem prime120929 : Nat.Prime 120929 := by
  have factors : ∀ t ∈ ([2,2,2,2,2,3779] : List ℕ), t.Prime := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime3779⟩
  apply lucas_primality 120929 (3 : ZMod 120929)
  · exact ModularPowerBits.certified [false,false,false,false,false,true,true,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    have memb := prime_in_factors hq ([2,2,2,2,2,3779] : List ℕ) factors hd
    have neq2 : (3 : ZMod 120929)^((120929-1)/2 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 120929)^((120929-1)/2 : ℕ)=(120928 : ZMod 120929) :=
        ModularPowerBits.certified [false,false,false,false,true,true,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have neq3779 : (3 : ZMod 120929)^((120929-1)/3779 : ℕ) ≠ 1 := by
      have eval : (3 : ZMod 120929)^((120929-1)/3779 : ℕ)=(61381 : ZMod 120929) :=
        ModularPowerBits.certified [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
      rw [eval]
      decide +kernel
    have test : ∀ t ∈ ([2,2,2,2,2,3779] : List ℕ), (3 : ZMod 120929)^((120929-1)/t : ℕ) ≠ 1 := by
      simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
      exact ⟨neq2,neq2,neq2,neq2,neq2,neq3779⟩
    exact test q memb

end Sierpinski.SharpLower
