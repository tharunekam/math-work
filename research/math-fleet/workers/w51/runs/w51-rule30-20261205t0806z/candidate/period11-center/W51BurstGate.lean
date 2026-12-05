import W51Word13Certificate

/-! The phase clock emits 1011 followed by at least nine zeros. At phase
12 it may wait for any number of additional zero ticks, or start a new
burst. Each right boundary input and each legal waiting decision is free. -/

namespace W51.BurstGate
open W51.Word13

def nextPhase (i : Nat) (wait : Bool) : Nat :=
  if i=12 then (if wait then 12 else 0) else i+1

def gate (i x : Nat) : Bool := phaseBit i || x.testBit 0

private def ranks : Nat := 0x3410203df74870200700e6de1c101c34e21d79b00901d01f3410203df75d70200704e6de70200779b3a13df00d01f0200010203df74870200304e41e00101c24e21d79000205d05f0010603df75d70200304e41e7020037903a13df00305f0610820203df74444200308141e08201124a01d79000205d09f0820203df75d44200308141e4420037900213df00305f0a20c202001f48444300300341e0c201104a0d27900030120df0c206001f49244300304341e4430037900e105f00301f0a30c102011f4844420040840131010111021124c100305201f10106011f4924420040840134420044c112111f00405f0240020201544850430430851530020021451524c50020520d40020601544920430030851530030034c51611540030540a50c20151940041830040811931020461860034c60030820d41020151940041830840811931830844c60211940040540a60c20550141c51c30c40451c51030470071470470430070d41030550141c71c30c40051c51c30c40071560540c40140e7100115180205200104085048101088180148200083108086100115180208202104085048202104200156180104102068a431475c00c52461495800491c9109240083181585140182a491495c10c52461495800492461492400455c12491402431002981811c628028a28a0840c018710128518022a28704210129818128628028a28a08428028a18228618028a28204a08b2c02c72cb0cb2c02c51c708b2402c51082072c02cb2c508b2c02c72cb0cb2c02c51c70cb2c02c71592c72c02c72cb30800c68830c20600400c20c18c00924630a30800300c18830c00c68830c20600404c20c20600430830c68800400830c
private def classes : Nat := 0xa6aaa66aa6aaa666a6aaa6aaa6aaa66466aaa6aa66aaa6aa6aaaa6aaa6aaa6aaa6aaa6aaa6a6a6aaa6aaa6aaa6a6a6aaa66aa66aa6aaa66aaa6aa6aaa6aaa66aa6aaa6a6a6aaa6a6aaaaa6a6a6aaa6a666aaaaaa66aaa6aa6aaaa6aa66aaa6aaa6a6a6aaaaa6a6aaa6a6aaaaaaa6a6aaaa6aaaaaaa6aaa6aaa6aaa6aaa6aaa6a9a9a9aaaaa9a9aaa9a9aaaaaaa9a9aaaaa9aaa9aaa9aaa9aaaaaaa9aaa9aaa9a9aaa9aaa9aaa9aaaaaaa9aaa9aaa9aaaa9aaa9aaa9aaa9aaa9aaa9aaa9aaa9aaa6aaa66aa6aaa66aa6aaa6aaa6aaa66a

def rank (i x : Nat) : Nat := (ranks >>> (6*(64*i+x))) % 64
def kind (i x : Nat) : Nat := (classes >>> (2*(64*i+x))) % 4
def pattern (k : Nat) : Nat := if k=0 then 0 else 0x1fed

def Good (i x : Nat) (z wait : Bool) : Prop :=
  let j := nextPhase i wait
  let y := step (phaseBit i) z x
  rank j y < rank i x ∨
    (rank j y=rank i x ∧ kind j y=kind i x ∧ kind i x<2 ∧
      gate i x=(pattern (kind i x)).testBit i)

instance (i x : Nat) (z wait : Bool) : Decidable (Good i x z wait) := by unfold Good; infer_instance

set_option maxRecDepth 24000 in
set_option maxHeartbeats 42000000 in
private theorem table : ∀ (i : Fin 13) (x : Fin 64) (z wait : Bool), Good i.val x.val z wait := by
  decide +kernel

theorem checked (i x : Nat) (hi : i<13) (hx : x<64) (z wait : Bool) : Good i x z wait :=
  table ⟨i,hi⟩ ⟨x,hx⟩ z wait

#print axioms checked
end W51.BurstGate
