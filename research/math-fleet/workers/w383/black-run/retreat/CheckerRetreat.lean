import PackedOrbit

namespace Rule30CheckerRetreat
open Rule30Packed

def iterate (seed : Nat) : Nat→Nat
  | 0 => seed
  | t+1 => next (iterate seed t)

def cell (seed : Nat) (t : Nat) (i : Int) : Bool := read (iterate seed t) (i+(t:Int))

theorem cell_step (seed : Nat) (t : Nat) (i : Int) :
    cell seed (t+1) i=(cell seed t (i-1) ^^ (cell seed t i || cell seed t (i+1))) := by
  unfold cell
  rw [iterate,read_next]
  rw [show i+((t+1:Nat):Int)-2=(i-1)+(t:Int) by omega,
      show i+((t+1:Nat):Int)-1=i+(t:Int) by omega,
      show i+((t+1:Nat):Int)=(i+1)+(t:Int) by omega]

def defectSeed : Nat := 0x22ee1ca7fdd24461ee0147fbb3ff84027781c70b97fb8888cc110074d45a21334ed900ecb265d6f8dc521666d86713f164d017f480ff971bc0aad5d2b961dc8c598f33d9d6ae0b4b39e309c54bd971aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def checkerSeed : Nat := 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa

/-- The lowest unequal bit has packed offset 256+5t for every t≤125. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem exact_front : ∀t : Fin 126,
    (iterate defectSeed t.val ^^^ iterate checkerSeed t.val) % 2^(256+5*t.val+1)=
        2^(256+5*t.val) := by decide +kernel

theorem first_bit_of_mod {a b j : Nat} (h : (a ^^^ b) % 2^(j+1)=2^j) :
    (∀i, i<j → a.testBit i=b.testBit i) ∧ a.testBit j≠b.testBit j := by
  have readAt (i : Nat) (hi : i≤j) : (a.testBit i ^^ b.testBit i)=decide (j=i) := by
    have atbit := congrArg (fun x : Nat=>x.testBit i) h
    have lt : i<j+1 := by omega
    simpa [Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_two_pow,lt] using atbit
  constructor
  · intro i hi
    have eq := readAt i (by omega)
    have ne : j≠i := by omega
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
  · have eq := readAt j (by omega)
    cases ha : a.testBit j <;> cases hb : b.testBit j <;> simp_all

/-- In laboratory coordinates, the first disagreement is 256+4t. -/
theorem laboratory_front (t : Fin 126) :
    (∀i : Int, i<256+4*(t.val:Int) → cell defectSeed t.val i=cell checkerSeed t.val i) ∧
    cell defectSeed t.val (256+4*(t.val:Int))≠cell checkerSeed t.val (256+4*(t.val:Int)) := by
  obtain ⟨low,atFront⟩:=first_bit_of_mod (exact_front t)
  constructor
  · intro i hi
    by_cases nn : 0≤i+(t.val:Int)
    · simp only [cell,read,if_pos nn]
      exact low _ (by omega)
    · simp [cell,read,nn]
  · have id : (256: Int)+4*(t.val:Int)+(t.val:Int)=((256+5*t.val:Nat):Int) := by omega
    simpa [cell,read,id] using atFront

end Rule30CheckerRetreat
#print axioms Rule30CheckerRetreat.cell_step
#print axioms Rule30CheckerRetreat.exact_front
#print axioms Rule30CheckerRetreat.first_bit_of_mod
#print axioms Rule30CheckerRetreat.laboratory_front
