prelude
import Init.Omega
import PairTransfer

namespace Rule30PulseMachine
open Rule30SharpFlipTransfer (Orbit Law bit tick)

abbrev State := Fin 512

def advance (s : State) (b e : Bool) : State :=
  ⟨(((2*s.val+bit b) ^^^ (s.val ||| (s.val >>> 1) ||| (256*bit e))) % 512),
    Nat.mod_lt _ (by decide)⟩

def pack (v1 v2 v3 v4 v5 v6 v7 v8 v9 : Bool) : State :=
  ⟨(bit v1+2*(bit v2+2*(bit v3+2*(bit v4+2*(bit v5+2*(bit v6+2*(bit v7+2*(bit v8+2*(bit v9)))))))))%512, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem packed_tick : ∀ b v1 v2 v3 v4 v5 v6 v7 v8 v9 e : Bool,
    pack (tick b v1 v2) (tick v1 v2 v3) (tick v2 v3 v4) (tick v3 v4 v5) (tick v4 v5 v6) (tick v5 v6 v7) (tick v6 v7 v8) (tick v7 v8 v9) (tick v8 v9 e) =
      advance (pack v1 v2 v3 v4 v5 v6 v7 v8 v9) b e := by decide +kernel

def along (x : Orbit) (t : Nat) (z : Int) : State :=
  pack (x t (z+1)) (x t (z+2)) (x t (z+3)) (x t (z+4)) (x t (z+5)) (x t (z+6)) (x t (z+7)) (x t (z+8)) (x t (z+9))

theorem along_succ (x : Orbit) (law : Law x) (t : Nat) (z : Int) :
    along x (t+1) z = advance (along x t z) (x t z) (x t (z+10)) := by
  have fw (i : Int) : x (t+1) i=tick (x t (i-1)) (x t i) (x t (i+1)) := law t i
  unfold along
  simp only [fw,
    show z+1-1=z by omega,
    show z+1+1=z+2 by omega,
    show z+2-1=z+1 by omega,
    show z+2+1=z+3 by omega,
    show z+3-1=z+2 by omega,
    show z+3+1=z+4 by omega,
    show z+4-1=z+3 by omega,
    show z+4+1=z+5 by omega,
    show z+5-1=z+4 by omega,
    show z+5+1=z+6 by omega,
    show z+6-1=z+5 by omega,
    show z+6+1=z+7 by omega,
    show z+7-1=z+6 by omega,
    show z+7+1=z+8 by omega,
    show z+8-1=z+7 by omega,
    show z+8+1=z+9 by omega,
    show z+9-1=z+8 by omega,
    show z+9+1=z+10 by omega]
  exact packed_tick _ _ _ _ _ _ _ _ _ _ _

theorem ready_iff : ∀ v1 v2 v3 v4 v5 v6 v7 v8 v9 : Bool, (pack v1 v2 v3 v4 v5 v6 v7 v8 v9).val % 32 = 21 ↔
    v1 = true ∧ v2 = false ∧ v3 = true ∧ v4 = false ∧ v5 = true := by decide +kernel

private theorem packed_second : ∀ v1 v2 v3 v4 v5 v6 v7 v8 v9 : Bool, (pack v1 v2 v3 v4 v5 v6 v7 v8 v9).val.testBit 1 = v2 := by decide +kernel

theorem along_second (x : Orbit) (t : Nat) (z : Int) :
    (along x t z).val.testBit 1 = x t (z+2) := packed_second _ _ _ _ _ _ _ _ _

end Rule30PulseMachine
#print axioms Rule30PulseMachine.along_succ
#print axioms Rule30PulseMachine.ready_iff
