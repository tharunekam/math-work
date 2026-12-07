import Init
namespace W406.SmallWheel

private def wheel (q : Nat) := Nat.testBit 0x5dacb3696693cf259a5b34d6e9 (q % 105)

private theorem wheel_eq (q : Nat) :
    wheel q = (Nat.beq (q%3) 0 || (Nat.beq (q%5) 0 || Nat.beq (q%7) 0)) := by
  have all : ∀ i : Fin 105, Nat.testBit 0x5dacb3696693cf259a5b34d6e9 i.val =
      (Nat.beq (i.val%3) 0 || (Nat.beq (i.val%5) 0 || Nat.beq (i.val%7) 0)) := by decide +kernel
  simpa only [wheel, Nat.mod_mod_of_dvd q (by decide : 3 ∣ 105),
    Nat.mod_mod_of_dvd q (by decide : 5 ∣ 105), Nat.mod_mod_of_dvd q (by decide : 7 ∣ 105)]
    using all ⟨q % 105, Nat.mod_lt q (by decide)⟩

def old (q : Nat) : Bool :=
  Nat.blt 13 q && (Nat.beq (q%3) 0 || (Nat.beq (q%5) 0 ||
    (Nat.beq (q%7) 0 || (Nat.beq (q%11) 0 || Nat.beq (q%13) 0))))

def optimized (q : Nat) : Bool :=
  Nat.blt 13 q && (wheel q || (Nat.beq (q%11) 0 || Nat.beq (q%13) 0))

theorem optimized_eq (q : Nat) : optimized q = old q := by
  simp only [optimized, old, wheel_eq, Bool.or_assoc]

#print axioms optimized_eq
end W406.SmallWheel
