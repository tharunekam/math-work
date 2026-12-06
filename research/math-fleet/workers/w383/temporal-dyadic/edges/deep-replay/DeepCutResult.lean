import DeepCut71609
import LeftSeed

namespace Rule30DeepCut
open Rule30LeftSeed

private theorem runs_agree (w seed n : Nat) : Rule30DeepRun.run w seed n = run w seed n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun z => Rule30Packed.next z % 2^w) ih

theorem true_row : run 53562 1 71609 = row71609 :=
  (runs_agree _ _ _).symm.trans reach71609

set_option maxRecDepth 200000 in
theorem loop : run 53562 row71609 16 = row71609 := by decide +kernel

set_option maxRecDepth 200000 in
theorem first : ∀ i : Fin 16, (run 53562 row71609 i.val).testBit 0=true := by decide +kernel

set_option maxRecDepth 200000 in
theorem sample53450 : ∀ i : Fin 16, (run 53562 row71609 i.val).testBit 53450 =
    (36966:Nat).testBit i.val := by decide +kernel

private theorem align53450 : ∀ i : Fin 16, (36966:Nat).testBit i.val =
    (52512:Nat).testBit ((71609+i.val)%16) := by decide +kernel

theorem true_53450 (n : Nat) :
    physical 1 (71609+n) ((53450:Int)-((71609+n:Nat):Int)) =
    (52512:Nat).testBit ((71609+n)%16) := by
  have cyc : run 53562 (run 53562 1 71609) 16 = run 53562 1 71609 := by
    rw [true_row]; exact loop
  have smp : ∀ i : Fin 16, (run 53562 (run 53562 1 71609) i.val).testBit 53450 =
      (36966:Nat).testBit i.val := by rw [true_row]; exact sample53450
  have actual := repeat_trace_after 53562 1 53450 71609 16 36966 (by decide) (by decide) cyc smp n
  have h:=align53450 ⟨n%16,Nat.mod_lt n (by decide)⟩
  have fix : (71609+(n%16))%16=(71609+n)%16 := by omega
  exact actual.trans (h.trans (congrArg ((52512:Nat).testBit) fix))

set_option maxRecDepth 200000 in
theorem sample53451 : ∀ i : Fin 16, (run 53562 row71609 i.val).testBit 53451 =
    (64309:Nat).testBit i.val := by decide +kernel

private theorem align53451 : ∀ i : Fin 16, (64309:Nat).testBit i.val =
    (27638:Nat).testBit ((71609+i.val)%16) := by decide +kernel

theorem true_53451 (n : Nat) :
    physical 1 (71609+n) ((53451:Int)-((71609+n:Nat):Int)) =
    (27638:Nat).testBit ((71609+n)%16) := by
  have cyc : run 53562 (run 53562 1 71609) 16 = run 53562 1 71609 := by
    rw [true_row]; exact loop
  have smp : ∀ i : Fin 16, (run 53562 (run 53562 1 71609) i.val).testBit 53451 =
      (64309:Nat).testBit i.val := by rw [true_row]; exact sample53451
  have actual := repeat_trace_after 53562 1 53451 71609 16 64309 (by decide) (by decide) cyc smp n
  have h:=align53451 ⟨n%16,Nat.mod_lt n (by decide)⟩
  have fix : (71609+(n%16))%16=(71609+n)%16 := by omega
  exact actual.trans (h.trans (congrArg ((27638:Nat).testBit) fix))

end Rule30DeepCut
#print axioms Rule30DeepCut.true_53450
#print axioms Rule30DeepCut.true_53451
