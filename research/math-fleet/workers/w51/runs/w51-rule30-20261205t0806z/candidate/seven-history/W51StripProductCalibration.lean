import W51StripProductLayers

/-! Calibration of the symbolic image checker against the published
nine-black reset, using a six-cell strip with a free exterior. -/
namespace W51.StripProductCalibration
open W51.SevenHistory W51.StripProduct W51.StripProductLayers

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def field (width data i : Nat) : Nat := (data >>> (i*width))%2^width
private def d : Diagram := ⟨fun i bit =>
  field 6 (if bit then 0x98b98084b0216806cb55b6992532d501349124f0cd08b283201185103081040 else 0x28a0092092355e80e79d5574003575910cc4000ce009005109080185103081040) i⟩

private def state (x : Nat) : State :=
  ⟨(x >>> 2)%64,(x >>> 8)%64,x.testBit 0,x.testBit 1⟩

private def L0 : Layer := ⟨5,fun i => state (field 14 0x206081c2052018204 i)⟩
private theorem ok0 : Valid d d 0 L0 := first_layer d d L0 (by decide +kernel)

private def L1 : Layer := ⟨8,fun i => state (field 14 0xc8c3220c2030a0c2c3093428908 i)⟩
private def links1 (i : Nat) (b : Bool) : Nat := field 5 0x18060200621888018820 (2*i+b.toNat)
private theorem ok1 : Valid d d 1 L1 :=
  next_layer d d 0 L0 L1 links1 ok0 (by decide +kernel)

private def L2 : Layer := ⟨19,fun i => state (field 14 0x152754d590d3c99127543ca361090425283840c103c40d1038a0c443d10d3c38e0c i)⟩
private def links2 (i : Nat) (b : Bool) : Nat := field 5 0xe220020388e218860314c51888518885188801888018820 (2*i+b.toNat)
private theorem ok2 : Valid d d 2 L2 :=
  next_layer d d 1 L1 L2 links2 ok1 (by decide +kernel)

private def L3 : Layer := ⟨18,fun i => state (field 14 0x8d9e054759dd3e6959044591d63e2ce0b2b144c5111448b102c4cb114849010 i)⟩
private def links3 (i : Nat) (b : Bool) : Nat := field 5 0x94400945a0041e0709a062cea398a839928398a418820 (2*i+b.toNat)
private theorem ok3 : Valid d d 3 L3 :=
  next_layer d d 2 L2 L3 links3 ok2 (by decide +kernel)

private def L4 : Layer := ⟨18,fun i => state (field 14 0xa20682e9a3246b920642e85d1e6b7905e2e6d6174b5d0572e305cc153059314 i)⟩
private def links4 (i : Nat) (b : Bool) : Nat := field 5 0x250204220025026c1e0725026b16052502398a418820 (2*i+b.toNat)
private theorem ok4 : Valid d d 4 L4 :=
  next_layer d d 3 L3 L4 links4 ok3 (by decide +kernel)

private def L5 : Layer := ⟨18,fun i => state (field 14 0xaa6eaa1a66e9919e1e791961e57989be2797dbdf5d713dc5d613d831506d419 i)⟩
private def links5 (i : Nat) (b : Bool) : Nat := field 5 0x46000460f7358f7358b5250b52507314873148018820 (2*i+b.toNat)
private theorem ok5 : Valid d d 5 L5 :=
  next_layer d d 4 L4 L5 links5 ok4 (by decide +kernel)

private theorem edge0 (s : Nat → Int → Bool) (update : Evolves s) (t : Nat)
    (black : s t 0=true) (prior : accepts d 6 7 (eastern s t)) :
    accepts d 6 20 (eastern s (t+1)) := by
  apply physical d d 5 7 20 s update t _ prior
  intro curr
  rw [black]
  cases curr with
  | false => exact ok5 ⟨0,by decide⟩
  | true => exact ok5 ⟨1,by decide⟩

private theorem edge1 (s : Nat → Int → Bool) (update : Evolves s) (t : Nat)
    (black : s t 0=true) (prior : accepts d 6 20 (eastern s t)) :
    accepts d 6 24 (eastern s (t+1)) := by
  apply physical d d 5 20 24 s update t _ prior
  intro curr
  rw [black]
  cases curr with
  | false => exact ok5 ⟨2,by decide⟩
  | true => exact ok5 ⟨3,by decide⟩

private theorem edge2 (s : Nat → Int → Bool) (update : Evolves s) (t : Nat)
    (black : s t 0=true) (prior : accepts d 6 24 (eastern s t)) :
    accepts d 6 28 (eastern s (t+1)) := by
  apply physical d d 5 24 28 s update t _ prior
  intro curr
  rw [black]
  cases curr with
  | false => exact ok5 ⟨4,by decide⟩
  | true => exact ok5 ⟨5,by decide⟩

private theorem edge3 (s : Nat → Int → Bool) (update : Evolves s) (t : Nat)
    (black : s t 0=true) (prior : accepts d 6 28 (eastern s t)) :
    accepts d 6 31 (eastern s (t+1)) := by
  apply physical d d 5 28 31 s update t _ prior
  intro curr
  rw [black]
  cases curr with
  | false => exact ok5 ⟨6,by decide⟩
  | true => exact ok5 ⟨7,by decide⟩

private theorem edge4 (s : Nat → Int → Bool) (update : Evolves s) (t : Nat)
    (black : s t 0=true) (prior : accepts d 6 31 (eastern s t)) :
    accepts d 6 34 (eastern s (t+1)) := by
  apply physical d d 5 31 34 s update t _ prior
  intro curr
  rw [black]
  cases curr with
  | false => exact ok5 ⟨8,by decide⟩
  | true => exact ok5 ⟨9,by decide⟩

private theorem edge5 (s : Nat → Int → Bool) (update : Evolves s) (t : Nat)
    (black : s t 0=true) (prior : accepts d 6 34 (eastern s t)) :
    accepts d 6 37 (eastern s (t+1)) := by
  apply physical d d 5 34 37 s update t _ prior
  intro curr
  rw [black]
  cases curr with
  | false => exact ok5 ⟨10,by decide⟩
  | true => exact ok5 ⟨11,by decide⟩

private theorem edge6 (s : Nat → Int → Bool) (update : Evolves s) (t : Nat)
    (black : s t 0=true) (prior : accepts d 6 37 (eastern s t)) :
    accepts d 6 39 (eastern s (t+1)) := by
  apply physical d d 5 37 39 s update t _ prior
  intro curr
  rw [black]
  cases curr with
  | false => exact ok5 ⟨12,by decide⟩
  | true => exact ok5 ⟨13,by decide⟩

private theorem edge7 (s : Nat → Int → Bool) (update : Evolves s) (t : Nat)
    (black : s t 0=true) (prior : accepts d 6 39 (eastern s t)) :
    accepts d 6 41 (eastern s (t+1)) := by
  apply physical d d 5 39 41 s update t _ prior
  intro curr
  rw [black]
  cases curr with
  | false => exact ok5 ⟨14,by decide⟩
  | true => exact ok5 ⟨15,by decide⟩

private theorem edge8 (s : Nat → Int → Bool) (update : Evolves s) (t : Nat)
    (black : s t 0=true) (prior : accepts d 6 41 (eastern s t)) :
    accepts d 6 42 (eastern s (t+1)) := by
  apply physical d d 5 41 42 s update t _ prior
  intro curr
  rw [black]
  cases curr with
  | false => exact ok5 ⟨16,by decide⟩
  | true => exact ok5 ⟨17,by decide⟩

private theorem full0 (s : Nat → Bool) : accepts d 0 1 s := rfl
private theorem full1 (s : Nat → Bool) : accepts d 1 2 s := by
  refine ⟨by decide,?_⟩
  cases color : s 0 <;> exact full0 (tail s)
private theorem full2 (s : Nat → Bool) : accepts d 2 3 s := by
  refine ⟨by decide,?_⟩
  cases color : s 0 <;> exact full1 (tail s)
private theorem full3 (s : Nat → Bool) : accepts d 3 4 s := by
  refine ⟨by decide,?_⟩
  cases color : s 0 <;> exact full2 (tail s)
private theorem full4 (s : Nat → Bool) : accepts d 4 5 s := by
  refine ⟨by decide,?_⟩
  cases color : s 0 <;> exact full3 (tail s)
private theorem full5 (s : Nat → Bool) : accepts d 5 6 s := by
  refine ⟨by decide,?_⟩
  cases color : s 0 <;> exact full4 (tail s)
private theorem full6 (s : Nat → Bool) : accepts d 6 7 s := by
  refine ⟨by decide,?_⟩
  cases color : s 0 <;> exact full5 (tail s)

theorem nine_black (s : Nat → Int → Bool) (update : Evolves s) (t : Nat)
    (black : ∀ j, j<9 → s (t+j) 0=true) : s (t+9) 1=false := by
  have b0 := full6 (eastern s t)
  have b1 := edge0 s update (t+0) (black 0 (by decide)) b0
  have b2 := edge1 s update (t+1) (black 1 (by decide)) b1
  have b3 := edge2 s update (t+2) (black 2 (by decide)) b2
  have b4 := edge3 s update (t+3) (black 3 (by decide)) b3
  have b5 := edge4 s update (t+4) (black 4 (by decide)) b4
  have b6 := edge5 s update (t+5) (black 5 (by decide)) b5
  have b7 := edge6 s update (t+6) (black 6 (by decide)) b6
  have b8 := edge7 s update (t+7) (black 7 (by decide)) b7
  have b9 := edge8 s update (t+8) (black 8 (by decide)) b8
  have possible := b9.2.1
  change d.child 42 (s (t+9) 1)≠0 at possible
  cases bit : s (t+9) 1 with
  | false => rfl
  | true =>
    have bad : d.child 42 true≠0 := by simpa only [bit] using possible
    exact False.elim (bad (by decide))

#print axioms nine_black
end W51.StripProductCalibration
