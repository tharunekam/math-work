import Init
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000
set_option maxRecDepth 20000
namespace SierpinskiVaughan
end SierpinskiVaughan
namespace SierpinskiFused
structure Witness where
  r : Nat
  s : Nat
  t : Nat

def modulus (w : Witness) := 5*w.r*w.s*w.t-1

def accepts (n : Nat) (w : Witness) : Bool :=
  decide (0<w.r ∧ 0<w.s ∧ 0<w.t ∧ 108<modulus w ∧
    108*(5*w.s^2*w.t)≤(modulus w-108)*2241206 ∧ modulus w ∣ w.r*n+w.s)

def closes (m u : Nat) (w : Witness) : Bool :=
  accepts (278460*u+1) w && decide (modulus w ∣ w.r*278460*m)

def valid (m old keep : Nat) (ws : List Witness) : Bool :=
  decide (0<m) && (List.range m).all (fun u =>
    let a := (278460*u+1)%m
    if old.testBit a then (if keep.testBit a then true else ws.any (closes m u)) else true)

def unpack (arr : Array Nat) (bits i : Nat) : Nat :=
  (((arr[i/32]?).getD 0) >>> (bits*(i%32))) % (1 <<< bits)

structure Group where
  m : Nat
  mask : Nat
  witnesses : List Witness

def groupValid (g : Group) : Bool :=
  decide (0<g.m) && (List.range g.m).all (fun u =>
    if g.mask.testBit u then g.witnesses.any (closes g.m u) else true)

def groupHit (k : Nat) (g : Group) : Bool := g.mask.testBit (k%g.m)

private def group179 : Group := ⟨179,0x8107001480000c0804009830401110246c18200008,[⟨1,1,36⟩,⟨1,2,18⟩,⟨1,3,12⟩,⟨1,4,9⟩,⟨1,6,6⟩,⟨1,9,4⟩,⟨1,12,3⟩,⟨1,18,2⟩,⟨1,36,1⟩,⟨2,1,18⟩,⟨2,3,6⟩,⟨2,9,2⟩,⟨3,1,12⟩,⟨3,2,6⟩,⟨3,4,3⟩,⟨4,1,9⟩,⟨4,3,3⟩,⟨4,9,1⟩,⟨6,1,6⟩,⟨9,1,4⟩,⟨9,2,2⟩,⟨9,4,1⟩,⟨12,1,3⟩,⟨18,1,2⟩,⟨36,1,1⟩,⟨5,43,1⟩,⟨43,5,1⟩,⟨16,47,1⟩,⟨47,16,1⟩,⟨7,19,7⟩,⟨19,7,7⟩]⟩
theorem verifyGroup179 : groupValid group179=true := by decide +kernel
#print axioms verifyGroup179
private def group667 : Group := ⟨667,0x14000000000400000001000000000000000008000008000000000000000080000000400000084000000000000020048000080000000000a000000000000000000000001000000000000000000008000200,[⟨1,1,267⟩,⟨1,3,89⟩,⟨1,89,3⟩,⟨1,267,1⟩,⟨3,1,89⟩,⟨3,89,1⟩,⟨89,1,3⟩,⟨89,3,1⟩,⟨267,1,1⟩,⟨2,467,1⟩,⟨467,2,1⟩,⟨1,84,27⟩,⟨3,14,54⟩,⟨4,81,7⟩,⟨7,27,12⟩,⟨14,3,54⟩,⟨27,7,12⟩,⟨81,4,7⟩,⟨84,1,27⟩]⟩
theorem verifyGroup667 : groupValid group667=true := by decide +kernel
#print axioms verifyGroup667
private def group1237 : Group := ⟨1237,0x28000000000000000000000a000000000010000002000080412e00000000000000000200000000000000000000018000000000040401000004000000000000000000000000000000000001000000000000000000000000040000000000000000000000000000002a088020200100c000080000004000200010000002400000000000000100000000000820000000000000000000080800000,[⟨1,1,495⟩,⟨1,3,165⟩,⟨1,5,99⟩,⟨1,9,55⟩,⟨1,11,45⟩,⟨1,15,33⟩,⟨1,33,15⟩,⟨1,45,11⟩,⟨1,55,9⟩,⟨1,99,5⟩,⟨1,165,3⟩,⟨1,495,1⟩,⟨3,1,165⟩,⟨3,5,33⟩,⟨3,11,15⟩,⟨3,55,3⟩,⟨5,3,33⟩,⟨5,9,11⟩,⟨5,11,9⟩,⟨5,33,3⟩,⟨5,99,1⟩,⟨9,1,55⟩,⟨9,5,11⟩,⟨9,11,5⟩,⟨9,55,1⟩,⟨11,1,45⟩,⟨11,3,15⟩,⟨11,5,9⟩,⟨11,9,5⟩,⟨11,15,3⟩,⟨11,45,1⟩,⟨15,11,3⟩,⟨33,1,15⟩,⟨33,5,3⟩,⟨45,11,1⟩,⟨55,3,3⟩,⟨55,9,1⟩,⟨99,1,5⟩,⟨99,5,1⟩,⟨1,433,4⟩,⟨433,1,4⟩,⟨1,155,83⟩,⟨1,415,31⟩]⟩
theorem verifyGroup1237 : groupValid group1237=true := by decide +kernel
#print axioms verifyGroup1237
private def group331 : Group := ⟨331,0x80010000000001000000000000000000000000400000000000000000000000040000010000000000,[⟨4,149,1⟩,⟨149,4,1⟩,⟨9,103,1⟩,⟨103,9,1⟩,⟨1,83,67⟩,⟨83,1,67⟩]⟩
theorem verifyGroup331 : groupValid group331=true := by decide +kernel
#print axioms verifyGroup331

end SierpinskiFused
