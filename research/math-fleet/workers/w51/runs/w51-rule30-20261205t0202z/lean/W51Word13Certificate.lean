import Init

/-! A finite certificate for the periodic center phase with black residues
0, 2 and 3 modulo eleven. Six eastern neighbors have 64 configurations.
The exterior bit at distance seven is free at each tick. -/

namespace W51.Word13

def phaseBit (i : Nat) : Bool := (13 : Nat).testBit i
def successor (i : Nat) : Nat := (i+1)%11

def encode (a b c d e f : Bool) : Nat :=
  a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat+32*f.toNat

def step (w outside : Bool) (x : Nat) : Nat :=
  (((x <<< 1) ||| w.toNat) ^^^ (x ||| ((x >>> 1) ||| (outside.toNat <<< 5)))) &&& 63

theorem encode_bound : ∀ a b c d e f : Bool, encode a b c d e f<64 := by decide +kernel
theorem first_bit : ∀ a b c d e f : Bool, (encode a b c d e f).testBit 0=a := by decide +kernel

theorem encode_step : ∀ w a b c d e f z : Bool,
    encode (xor w (a||b)) (xor a (b||c)) (xor b (c||d))
      (xor c (d||e)) (xor d (e||f)) (xor e (f||z)) =
    step w z (encode a b c d e f) := by decide +kernel

private def ranks : Nat := 0x484096d125488061050d304096a407a24090a408484096d127488061050d48806a24076d0080d014008150554748c03029c80080a0b8ea538020286e008350554a48c030a9c840c035394a0d40305455184165ad04788041040b2040f4080b584030a809204165ad0b788041040b78804584165ac040ac160080c0320508c230158c008020a4b04b0020406c0082c0321008c030958c00c03430b70b003030571840d3240468804104312042d30803884031080d2040d324046884410411688448840d320040a81808828049c500c63014e508c2201cae01c220387200c28049ce10c63014e510c6301cae04863048792009330064400841002f200483004378043200262009330064404841082f4008478048300842003ad84a74802580ca9a000438490200232868528002d84b04840580ca9a002480ca928025405292800218148304862815188840180c6204453011c51020185483048628151888422815130846302315082012e4019cd21c960590e712d201948729d6059a4012e4019cd21c960590e71c96029c8819d6091d60020044226c414040310701c064198a9a00304ca8020264226c414040b107414049a1934a00402113
private def classes : Nat := 0xa2aaa2a6a2a2a2a2a2aaa2a6a2a2a2a2222aa22a22aaa22a2a2aa2aa62aaa22aa2a6a2a2a2a2a2a2a2a6a2a2a2a2a2a2222aaa2a22aaa22a2a2aa2aa226aa22aa2a2a2aaaaa2a2a2a2a2aaa2aaa292a2a92a2a2aaa2a2a2a292aaa2aaa2a2a2a8a8a8a8a8a8a8a8a8a8aaaaa8a898a8aaa8aaa82aa8aaa82aaa2aa8aaa8a6a8289aa8aa88aaa8aa8a9aa8aaa8aaa8aa8a8aaa8aaa8aaa8a8a8aaa8aaa8a9a8a8226aa22a22aaa22a2a6aa2aaa2aaa22a

def rank (i x : Nat) : Nat := (ranks >>> (5*(64*i+x))) % 32
def kind (i x : Nat) : Nat := (classes >>> (2*(64*i+x))) % 4
def pattern (c : Nat) : Nat := if c=0 then 1003 else 907
def left (i x : Nat) : Bool := xor (phaseBit (successor i)) (phaseBit i || x.testBit 0)

def Good (i x : Nat) (z : Bool) : Prop :=
  let j := successor i
  let y := step (phaseBit i) z x
  rank j y < rank i x ∨
    (rank j y = rank i x ∧ kind j y = kind i x ∧ kind i x < 2 ∧
      left i x = (pattern (kind i x)).testBit i)

instance (i x : Nat) (z : Bool) : Decidable (Good i x z) := by unfold Good; infer_instance

set_option maxRecDepth 24000 in
set_option maxHeartbeats 28000000 in
private theorem finite : ∀ (i : Fin 11) (x : Fin 64) (z : Bool), Good i.val x.val z := by
  decide +kernel

/-- Every possible transition independently satisfies the decreasing-rank
or stable-phase certificate, including both choices of the outer cell. -/
theorem checked (i x : Nat) (hi : i<11) (hx : x<64) (z : Bool) : Good i x z :=
  finite ⟨i,hi⟩ ⟨x,hx⟩ z

#print axioms encode_bound
#print axioms first_bit
#print axioms encode_step
#print axioms checked
end W51.Word13
