import W51SevenHistory

/-! Complete classification of forcing the first eastern bit with at most nine
previous observations, allowing all eastern seeds in the finite causal cone.
Words are encoded in chronological order, earliest bit first. -/

namespace W51.MemoryForcing

open W51.SevenHistory

private def trueMask : Nat → Nat
  | 7 => 0x40
  | 8 => 0x3040
  | 9 => 0x800000000000004000000000000000000000800000000000000000800f003040
  | _ => 0

private def falseMask : Nat → Nat
  | 7 => 0x400000000000000000
  | 8 => 0x304000000000000000000000000000000000
  | 9 => 0x800000000000004000000000000000000000800000000000000000800f0030400000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

def forced (n w : Nat) : Bool := (trueMask n).testBit w || (falseMask n).testBit w

def color (n w : Nat) : Bool := (trueMask n).testBit w

def ForcedByCone (n w : Nat) : Prop :=
  ∃ z : Bool, ∀ x : Fin (2^(n+1)), (east w x.val n).testBit 0=z

private def otherSeed (n w : Nat) : Nat :=
  (0x1c073800c1e030400c700107910121f4000c02010080c10010081c02010381c10010089c200100870040f1000c02040400c1007138e00227080243e1c010f4000e03890247f8004c04010780c02010080c04010081004010081c02010081c02010080c02010380c10010080c04010100c04010080c04010080c04010102002010081c04030100c02010380c10070084c100107810441f20024040f0081c0401008001c073800c1e040400c701013910123f4000c04030080c10010081c020100824040f0109c20010081c04030480c02010400c100713870040f1003802010091410113e010449f2000c2410010e0020e038001c073800c1e040401ce012070000000000404e030484c9001078207c0000088087c0887400761dc9093ff008001c073800c1e030400c700107910121f4000c02010080c10010081c02010381c10010089c200100870040f1000c02040400c1007138e00227080243e1c010f4000e03890247f8004c04010780c02010080c04010081004010081c02010081c02010080c02010380c10010080c04010100c04010080c04010080c04010102002010081c04030100c02010380c10070084c100107810441f20024040f0081c0401008001c073800c1e040400c701013910123f4000c04030080c10010081c020100824040f0109c20010081c04030480c02010400c100713870040f1003802010091410113e010449f2000c2410010e0020e038001c073800c1e040401ce012070000000000404e030484c9001078207c0000088087c0887400761dc9093ff0084c100102010041f1000c02040080c0401008e002070800c1e040400c701003910123f4001c04030081002010080c02010080c04040081004040081002040100c02070200c040400870040f1001c02010084c100107810441f2001002040080c0207038e002070200c04040401c200100870740f700100e030484c100107820260000088083c01074000e1d89092ff0084c100102010041f1000c02040080c0401008e002070800c1e040400c701003910123f4001c04030081002010080c02010080c04040081004040081002040100c02070200c040400870040f1001c02010084c100107810441f2001002040080c0207038e002070200c04040401c200100870740f700100e030484c100107820260000088083c01074000e1d89092ff0087004071000c02010080c100107810121f2001c02010080c02010081c02010380c10010081c200100870040f1000c02030400c100107820022708024081c01074000e03890247f0087004071000c02010080c100107810121f2001c02010080c02010081c02010380c10010081c200100870040f1000c02030400c100107820022708024081c01074000e03890247f0081c100300810040f1000c02030080c04040082002070800c08040100c700e03890123f0081c100300810040f1000c02030080c04040082002070800c08040100c700e03890123f0082002070800c02010080c100103810121f0082002070800c02010080c100103810121f0080c100300810040f0080c100300810040f0081002070081002070080c0203008040201 >>> (9*(2^n-1+w)))%512

private theorem bounds : ∀ n : Fin 10,
    0<2^(n.val+1) ∧ 2^n.val≤512 ∧ 2^(n.val+1)≤1024 := by decide +kernel

private def PositivePage (p : Nat) : Prop :=
  ∀ (n : Fin 10) (r : Fin 32), let w := 32*p+r.val
    forced n.val w=true → ∀ x : Fin 1024, (east w x.val n.val).testBit 0=color n.val w

private instance (p : Nat) : Decidable (PositivePage p) := by unfold PositivePage; infer_instance

set_option maxRecDepth 22000 in
set_option maxHeartbeats 60000000 in
private theorem page0 : PositivePage 0 := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 60000000 in
private theorem page1 : PositivePage 1 := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 60000000 in
private theorem page2 : PositivePage 2 := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 60000000 in
private theorem page3 : PositivePage 3 := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 60000000 in
private theorem page4 : PositivePage 4 := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 60000000 in
private theorem page5 : PositivePage 5 := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 60000000 in
private theorem page6 : PositivePage 6 := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 60000000 in
private theorem page7 : PositivePage 7 := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 60000000 in
private theorem page8 : PositivePage 8 := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 60000000 in
private theorem page9 : PositivePage 9 := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 60000000 in
private theorem page10 : PositivePage 10 := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 60000000 in
private theorem page11 : PositivePage 11 := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 60000000 in
private theorem page12 : PositivePage 12 := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 60000000 in
private theorem page13 : PositivePage 13 := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 60000000 in
private theorem page14 : PositivePage 14 := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 60000000 in
private theorem page15 : PositivePage 15 := by decide +kernel

private theorem pages : ∀ p : Nat, p<16 → PositivePage p
  | 0,_ => page0
  | 1,_ => page1
  | 2,_ => page2
  | 3,_ => page3
  | 4,_ => page4
  | 5,_ => page5
  | 6,_ => page6
  | 7,_ => page7
  | 8,_ => page8
  | 9,_ => page9
  | 10,_ => page10
  | 11,_ => page11
  | 12,_ => page12
  | 13,_ => page13
  | 14,_ => page14
  | 15,_ => page15
  | p+16,h => by omega

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem separates : ∀ (n : Fin 10) (w : Fin 512), w.val<2^n.val → forced n.val w.val=false →
    otherSeed n.val w.val<2^(n.val+1) ∧
    (east w.val 0 n.val).testBit 0≠(east w.val (otherSeed n.val w.val) n.val).testBit 0 := by
  decide +kernel

theorem predicts (n w : Nat) (hn : n≤9) (hw : w<2^n) (h : forced n w=true)
    (x : Fin (2^(n+1))) : (east w x.val n).testBit 0=color n w := by
  have lim := bounds ⟨n,by omega⟩
  change 0<2^(n+1) ∧ 2^n≤512 ∧ 2^(n+1)≤1024 at lim
  have part := pages (w/32) (by omega) ⟨n,by omega⟩ ⟨w%32,by omega⟩
  change forced n (32*(w/32)+w%32)=true → ∀ x : Fin 1024,
    (east (32*(w/32)+w%32) x.val n).testBit 0=color n (32*(w/32)+w%32) at part
  rw [show 32*(w/32)+w%32=w by omega] at part
  exact part h ⟨x.val,Nat.lt_of_lt_of_le x.isLt lim.2.2⟩

theorem cone_iff (n w : Nat) (hn : n≤9) (hw : w<2^n) : ForcedByCone n w ↔ forced n w=true := by
  constructor
  · rintro ⟨z,each⟩
    cases h : forced n w with
    | true => rfl
    | false =>
      have lim := bounds ⟨n,by omega⟩
      change 0<2^(n+1) ∧ 2^n≤512 ∧ 2^(n+1)≤1024 at lim
      obtain ⟨bounded,diff⟩ := separates ⟨n,by omega⟩ ⟨w,Nat.lt_of_lt_of_le hw lim.2.1⟩ hw h
      exact False.elim (diff ((each ⟨0,lim.1⟩).trans (each ⟨otherSeed n w,bounded⟩).symm))
  · exact fun h => ⟨color n w,predicts n w hn hw h⟩

/-- The forced value holds for every Rule 30 trajectory exhibiting the driver word. -/
theorem physical (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (c : Int)
    (n w : Nat) (hn : n≤9) (hw : w<2^n) (strong : forced n w=true)
    (wall : ∀ j, j<n → s (A+j) c=w.testBit j) : s (A+n) (c+1)=color n w := by
  let f (j : Nat) := s A (c+((j+1 : Nat) : Int))
  let x := pack f (n+1) 0
  have seed (j : Nat) (hj : j≤n) : x.testBit j=f j := by
    simpa only [Nat.zero_add] using packed_value f (n+1) 0 j (by omega)
  have result := transfer s update A c n w x (fun j hj => (wall j hj).symm) seed n 0 (by omega)
  change (east w x n).testBit 0=s (A+n) (c+1) at result
  exact result.symm.trans (predicts n w hn hw strong ⟨x,packed_bound f (n+1) 0⟩)

#print axioms forced
#print axioms color
#print axioms ForcedByCone
#print axioms predicts
#print axioms cone_iff
#print axioms physical
end W51.MemoryForcing
