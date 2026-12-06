import CertificatePieces
import HomogeneousAvoid
import AffineThreeFiveSixGraph

namespace EricksonAffineFinite
open EricksonFamily.AffineThreeFiveSix EricksonSevenFinite

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def baseMask : Bool → Bool → Nat
  | false, false => 0x0
  | false, true => 0x10000000002000000000400000002004000502a0028550422a0154290
  | true, false => 0x8000000001000000000200000001002000281500142a8211500aa148
  | true, true => 0x18000000003000000000600000003006000783f003c7f8633f01fe3d8

def requiredAt (m : Nat) (one two : Bool) : Bool :=
  (!gaps.contains (m-1) || one) && (!gaps.contains (m-2) || two)

private theorem masks_correct (one two : Bool) :
    targets.all (fun m => decide ((baseMask one two).testBit m = requiredAt m one two)) = true := by
  cases one <;> cases two <;> decide +kernel

private theorem mask_bit {m : Nat} (hm : m∈targets) (one two : Bool) :
    (baseMask one two).testBit m = requiredAt m one two :=
  of_decide_eq_true (List.all_eq_true.mp (masks_correct one two) m hm)

def rowMask (c : Nat) : Nat :=
  baseMask (gaps.contains (c-1)) (gaps.contains (c-2)) % (2^c)

structure WitnessRow where
  c : Nat
  proof : Covered c (rowMask c)

private theorem cover_6 : Covered 6 (rowMask 6) :=
  certifyPieces 6 [
    ⟨⟨4,0,0,⟨1,2,0,0,0,0,0,0,0⟩⟩, 0x8⟩] (by decide +kernel)

private theorem cover_7 : Covered 7 (rowMask 7) :=
  certifyPieces 7 [
    ⟨⟨4,1,0,⟨1,1,0,0,0,0,2,0,0⟩⟩, 0x10⟩] (by decide +kernel)

private theorem cover_8 : Covered 8 (rowMask 8) :=
  certifyPieces 8 [
    ⟨⟨2,2,0,⟨1,2,1,2,0,0,1,0,0⟩⟩, 0x8⟩,
    ⟨⟨2,2,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x40⟩] (by decide +kernel)

private theorem cover_9 : Covered 9 (rowMask 9) :=
  certifyPieces 9 [
    ⟨⟨2,2,0,⟨1,2,1,0,0,0,2,0,0⟩⟩, 0x80⟩,
    ⟨⟨6,1,0,⟨1,1,0,0,0,0,2,0,0⟩⟩, 0x10⟩] (by decide +kernel)

private theorem cover_13 : Covered 13 (rowMask 13) :=
  certifyPieces 13 [
    ⟨⟨3,2,0,⟨2,1,1,1,0,0,2,0,0⟩⟩, 0x100⟩,
    ⟨⟨3,3,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x40⟩,
    ⟨⟨4,1,0,⟨2,2,0,1,0,0,1,0,0⟩⟩, 0x8⟩] (by decide +kernel)

private theorem cover_14 : Covered 14 (rowMask 14) :=
  certifyPieces 14 [
    ⟨⟨3,3,0,⟨1,2,0,0,0,0,2,0,0⟩⟩, 0x280⟩,
    ⟨⟨5,2,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩] (by decide +kernel)

private theorem cover_15 : Covered 15 (rowMask 15) :=
  certifyPieces 15 [
    ⟨⟨3,2,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, 0x2100⟩,
    ⟨⟨3,3,0,⟨1,2,0,1,0,0,2,0,0⟩⟩, 0x8⟩,
    ⟨⟨3,2,1,⟨0,2,0,0,0,0,2,2,2⟩⟩, 0x40⟩] (by decide +kernel)

private theorem cover_16 : Covered 16 (rowMask 16) :=
  certifyPieces 16 [
    ⟨⟨3,2,0,⟨2,2,1,2,0,0,2,0,0⟩⟩, 0x4200⟩,
    ⟨⟨3,3,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, 0x80⟩,
    ⟨⟨4,3,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩] (by decide +kernel)

private theorem cover_17 : Covered 17 (rowMask 17) :=
  certifyPieces 17 [
    ⟨⟨6,0,0,⟨2,1,0,0,0,0,0,0,0⟩⟩, 0xa040⟩,
    ⟨⟨15,0,0,⟨1,2,0,0,0,0,0,0,0⟩⟩, 0x8⟩,
    ⟨⟨4,4,0,⟨0,0,0,0,0,0,2,0,0⟩⟩, 0x100⟩] (by decide +kernel)

private theorem cover_18 : Covered 18 (rowMask 18) :=
  certifyPieces 18 [
    ⟨⟨3,3,0,⟨1,2,1,2,0,0,2,0,0⟩⟩, 0x10000⟩,
    ⟨⟨6,2,0,⟨2,1,1,0,0,0,0,0,0⟩⟩, 0x4080⟩,
    ⟨⟨4,4,0,⟨1,0,0,0,0,0,2,0,0⟩⟩, 0x200⟩,
    ⟨⟨15,1,0,⟨1,1,0,0,0,0,2,0,0⟩⟩, 0x10⟩] (by decide +kernel)

private theorem cover_19 : Covered 19 (rowMask 19) :=
  certifyPieces 19 [
    ⟨⟨4,3,0,⟨1,2,1,0,0,0,2,0,0⟩⟩, 0x22000⟩,
    ⟨⟨6,2,0,⟨2,1,1,1,0,0,0,0,0⟩⟩, 0x8000⟩,
    ⟨⟨4,3,0,⟨1,2,0,1,0,0,2,0,0⟩⟩, 0x108⟩,
    ⟨⟨5,2,0,⟨2,2,1,2,0,0,0,0,0⟩⟩, 0x40⟩] (by decide +kernel)

private theorem cover_20 : Covered 20 (rowMask 20) :=
  certifyPieces 20 [
    ⟨⟨5,2,0,⟨2,2,1,2,0,0,1,0,0⟩⟩, 0x4000⟩,
    ⟨⟨6,3,0,⟨2,0,1,2,0,0,0,0,0⟩⟩, 0x40200⟩,
    ⟨⟨3,3,0,⟨2,2,2,1,0,0,2,0,0⟩⟩, 0x10000⟩,
    ⟨⟨4,3,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, 0x80⟩,
    ⟨⟨4,4,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩] (by decide +kernel)

private theorem cover_28 : Covered 28 (rowMask 28) :=
  certifyPieces 28 [
    ⟨⟨6,2,0,⟨2,0,0,0,0,0,2,0,0⟩⟩, 0xa2100⟩,
    ⟨⟨26,0,0,⟨1,2,0,0,0,0,0,0,0⟩⟩, 0x8⟩,
    ⟨⟨7,4,0,⟨2,0,2,0,0,0,0,0,0⟩⟩, 0x8040⟩] (by decide +kernel)

private theorem cover_29 : Covered 29 (rowMask 29) :=
  certifyPieces 29 [
    ⟨⟨8,0,0,⟨2,0,0,0,0,0,0,0,0⟩⟩, 0x144200⟩,
    ⟨⟨5,5,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩,
    ⟨⟨4,3,1,⟨2,1,2,1,0,1,2,2,0⟩⟩, 0x80⟩,
    ⟨⟨5,4,0,⟨1,1,2,0,0,0,2,0,0⟩⟩, 0x10000⟩] (by decide +kernel)

private theorem cover_30 : Covered 30 (rowMask 30) :=
  certifyPieces 30 [
    ⟨⟨8,0,0,⟨2,1,0,0,0,0,0,0,0⟩⟩, 0x1008a040⟩,
    ⟨⟨28,0,0,⟨1,2,0,0,0,0,0,0,0⟩⟩, 0x8⟩,
    ⟨⟨7,4,0,⟨2,0,2,1,0,0,1,0,0⟩⟩, 0x20000⟩,
    ⟨⟨4,3,1,⟨1,2,1,2,0,1,2,2,2⟩⟩, 0x100⟩] (by decide +kernel)

private theorem cover_31 : Covered 31 (rowMask 31) :=
  certifyPieces 31 [
    ⟨⟨8,2,0,⟨2,1,1,0,0,0,0,0,0⟩⟩, 0x20114080⟩,
    ⟨⟨28,1,0,⟨1,1,0,0,0,0,2,0,0⟩⟩, 0x10⟩,
    ⟨⟨4,4,0,⟨2,2,0,2,0,0,2,0,0⟩⟩, 0x40200⟩] (by decide +kernel)

private theorem cover_32 : Covered 32 (rowMask 32) :=
  certifyPieces 32 [
    ⟨⟨2,6,0,⟨1,2,2,1,0,0,2,0,0⟩⟩, 0x50008000⟩,
    ⟨⟨4,4,0,⟨2,2,1,2,0,0,2,0,0⟩⟩, 0x82108⟩,
    ⟨⟨5,5,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x20000⟩,
    ⟨⟨6,4,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x40⟩] (by decide +kernel)

private theorem cover_33 : Covered 33 (rowMask 33) :=
  certifyPieces 33 [
    ⟨⟨7,2,0,⟨2,2,1,2,0,0,1,0,0⟩⟩, 0x4000⟩,
    ⟨⟨8,3,0,⟨2,0,1,2,0,0,0,0,0⟩⟩, 0x80040200⟩,
    ⟨⟨6,6,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x20100000⟩,
    ⟨⟨4,4,0,⟨2,2,2,0,0,0,2,0,0⟩⟩, 0x10000⟩,
    ⟨⟨5,4,0,⟨2,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩,
    ⟨⟨5,4,0,⟨0,2,2,1,0,0,2,0,0⟩⟩, 0x80⟩] (by decide +kernel)

private theorem cover_36 : Covered 36 (rowMask 36) :=
  certifyPieces 36 [
    ⟨⟨7,2,0,⟨2,0,0,0,0,0,2,0,0⟩⟩, 0x1400a2100⟩,
    ⟨⟨7,3,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x10000008⟩,
    ⟨⟨4,6,0,⟨1,2,0,2,0,0,2,0,0⟩⟩, 0x8000⟩,
    ⟨⟨8,2,1,⟨2,1,0,1,0,1,1,1,2⟩⟩, 0x40⟩] (by decide +kernel)

private theorem cover_37 : Covered 37 (rowMask 37) :=
  certifyPieces 37 [
    ⟨⟨9,0,0,⟨2,0,0,0,0,0,0,0,0⟩⟩, 0x280144200⟩,
    ⟨⟨8,4,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x20000000⟩,
    ⟨⟨5,3,1,⟨2,1,2,1,0,1,2,2,0⟩⟩, 0x80⟩,
    ⟨⟨34,1,0,⟨1,1,0,0,0,0,2,0,0⟩⟩, 0x10⟩,
    ⟨⟨6,4,0,⟨1,2,1,2,0,0,2,0,0⟩⟩, 0x10000⟩] (by decide +kernel)

private theorem cover_41 : Covered 41 (rowMask 41) :=
  certifyPieces 41 [
    ⟨⟨8,2,0,⟨2,2,1,2,0,0,1,0,0⟩⟩, 0x11500a0008⟩,
    ⟨⟨9,3,0,⟨2,0,1,2,0,0,0,0,0⟩⟩, 0x2000⟩,
    ⟨⟨3,6,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x8100⟩,
    ⟨⟨7,2,1,⟨2,0,0,2,0,0,2,1,2⟩⟩, 0x40⟩] (by decide +kernel)

private theorem cover_42 : Covered 42 (rowMask 42) :=
  certifyPieces 42 [
    ⟨⟨5,5,0,⟨0,2,2,1,0,0,2,0,0⟩⟩, 0x20a0114080⟩,
    ⟨⟨9,4,0,⟨2,0,1,2,0,0,0,0,0⟩⟩, 0x40000⟩,
    ⟨⟨8,5,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x200⟩,
    ⟨⟨39,1,0,⟨1,1,0,0,0,0,2,0,0⟩⟩, 0x10⟩,
    ⟨⟨2,9,0,⟨1,2,2,1,0,0,1,0,0⟩⟩, 0x200000000⟩] (by decide +kernel)

private theorem cover_47 : Covered 47 (rowMask 47) :=
  certifyPieces 47 [
    ⟨⟨10,0,0,⟨2,1,0,0,0,0,0,0,0⟩⟩, 0x2111008a040⟩,
    ⟨⟨6,5,0,⟨2,0,1,0,0,0,2,0,0⟩⟩, 0x40000108⟩,
    ⟨⟨11,3,0,⟨1,2,1,0,0,0,2,0,0⟩⟩, 0x20000⟩] (by decide +kernel)

private theorem cover_48 : Covered 48 (rowMask 48) :=
  certifyPieces 48 [
    ⟨⟨10,2,0,⟨2,1,1,0,0,0,0,0,0⟩⟩, 0x42220114080⟩,
    ⟨⟨6,5,0,⟨2,1,1,0,0,0,2,0,0⟩⟩, 0x80000210⟩,
    ⟨⟨9,4,0,⟨1,0,2,2,0,0,2,0,0⟩⟩, 0x40000⟩] (by decide +kernel)

private theorem cover_49 : Covered 49 (rowMask 49) :=
  certifyPieces 49 [
    ⟨⟨10,10,0,⟨1,1,2,0,0,0,1,0,0⟩⟩, 0x821050028100⟩,
    ⟨⟨10,3,0,⟨2,0,2,0,0,0,0,0,0⟩⟩, 0x2040⟩,
    ⟨⟨23,22,0,⟨1,2,1,2,0,0,1,0,0⟩⟩, 0x8⟩,
    ⟨⟨5,6,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x100000000⟩,
    ⟨⟨6,6,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, 0x80000⟩] (by decide +kernel)

private theorem cover_50 : Covered 50 (rowMask 50) :=
  certifyPieces 50 [
    ⟨⟨10,3,0,⟨2,1,2,0,0,0,0,0,0⟩⟩, 0x42020014080⟩,
    ⟨⟨9,4,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, 0x1000280000000⟩,
    ⟨⟨23,2,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩,
    ⟨⟨6,4,0,⟨2,2,0,2,0,0,2,0,0⟩⟩, 0x140200⟩] (by decide +kernel)

private theorem cover_51 : Covered 51 (rowMask 51) :=
  certifyPieces 51 [
    ⟨⟨5,5,0,⟨2,2,2,0,0,0,2,0,0⟩⟩, 0x2801050000000⟩,
    ⟨⟨6,4,0,⟨2,2,1,2,0,0,2,0,0⟩⟩, 0x8a108⟩,
    ⟨⟨6,6,0,⟨1,2,1,2,0,0,2,0,0⟩⟩, 0x20000000000⟩,
    ⟨⟨7,5,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x100020000⟩,
    ⟨⟨9,2,1,⟨2,2,1,2,0,0,0,1,1⟩⟩, 0x40⟩] (by decide +kernel)

private theorem cover_52 : Covered 52 (rowMask 52) :=
  certifyPieces 52 [
    ⟨⟨7,3,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, 0x5000080104200⟩,
    ⟨⟨8,5,0,⟨1,0,2,0,0,0,2,0,0⟩⟩, 0x200040000⟩,
    ⟨⟨10,4,0,⟨2,1,1,2,0,0,0,0,0⟩⟩, 0x2020000000⟩,
    ⟨⟨3,9,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x40000000000⟩,
    ⟨⟨6,5,0,⟨2,1,0,2,0,0,2,0,0⟩⟩, 0x10080⟩,
    ⟨⟨7,4,0,⟨2,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩] (by decide +kernel)

private theorem cover_53 : Covered 53 (rowMask 53) :=
  certifyPieces 53 [
    ⟨⟨7,7,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0xa821040028000⟩,
    ⟨⟨10,3,0,⟨2,0,2,2,0,0,1,0,0⟩⟩, 0x110080000⟩,
    ⟨⟨8,5,0,⟨1,1,2,0,0,0,2,0,0⟩⟩, 0x2000⟩,
    ⟨⟨5,6,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x8⟩,
    ⟨⟨7,2,1,⟨2,2,0,1,0,1,2,2,1⟩⟩, 0x40⟩,
    ⟨⟨9,2,1,⟨2,2,0,2,0,1,1,1,2⟩⟩, 0x100⟩] (by decide +kernel)

private theorem cover_54 : Covered 54 (rowMask 54) :=
  certifyPieces 54 [
    ⟨⟨8,3,0,⟨2,0,1,0,0,0,2,0,0⟩⟩, 0x15040280040000⟩,
    ⟨⟨7,7,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x2000010000⟩,
    ⟨⟨10,3,0,⟨2,1,2,2,0,0,1,0,0⟩⟩, 0x20100000⟩,
    ⟨⟨7,4,2,⟨2,2,2,2,0,0,0,2,1⟩⟩, 0x200⟩,
    ⟨⟨6,6,0,⟨2,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩,
    ⟨⟨8,5,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x4000⟩,
    ⟨⟨7,3,1,⟨2,1,1,0,0,1,2,2,1⟩⟩, 0x80⟩] (by decide +kernel)

private theorem cover_58 : Covered 58 (rowMask 58) :=
  certifyPieces 58 [
    ⟨⟨1,10,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x2a021110088000⟩,
    ⟨⟨6,5,0,⟨2,1,2,1,0,0,2,0,0⟩⟩, 0x800040000000⟩,
    ⟨⟨6,5,0,⟨2,2,1,2,0,0,2,0,0⟩⟩, 0x108⟩,
    ⟨⟨6,6,0,⟨2,2,0,0,0,0,2,0,0⟩⟩, 0x20000⟩,
    ⟨⟨7,7,0,⟨1,2,0,0,0,0,2,0,0⟩⟩, 0x2000⟩,
    ⟨⟨8,6,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x40⟩] (by decide +kernel)

private theorem cover_59 : Covered 59 (rowMask 59) :=
  certifyPieces 59 [
    ⟨⟨6,6,0,⟨2,2,1,0,0,0,2,0,0⟩⟩, 0x550002a0040000⟩,
    ⟨⟨6,6,0,⟨1,2,2,0,0,0,2,0,0⟩⟩, 0x2000100000⟩,
    ⟨⟨6,6,0,⟨0,2,2,1,0,0,2,0,0⟩⟩, 0x10000⟩,
    ⟨⟨7,4,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, 0x200⟩,
    ⟨⟨7,5,0,⟨2,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩,
    ⟨⟨7,7,0,⟨1,2,1,0,0,0,2,0,0⟩⟩, 0x40000000000⟩,
    ⟨⟨7,7,0,⟨1,2,0,1,0,0,2,0,0⟩⟩, 0x4000⟩,
    ⟨⟨8,3,1,⟨2,1,0,1,0,0,2,1,2⟩⟩, 0x80⟩] (by decide +kernel)

private theorem cover_60 : Covered 60 (rowMask 60) :=
  certifyPieces 60 [
    ⟨⟨10,2,0,⟨2,2,1,2,0,0,1,0,0⟩⟩, 0x2a8011500a0008⟩,
    ⟨⟨11,3,0,⟨2,0,1,2,0,0,0,0,0⟩⟩, 0x400000000002000⟩,
    ⟨⟨8,7,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x20000008000⟩,
    ⟨⟨9,2,1,⟨2,0,0,2,0,0,2,1,2⟩⟩, 0x40⟩,
    ⟨⟨8,2,1,⟨2,2,1,2,0,1,2,1,2⟩⟩, 0x100⟩] (by decide +kernel)

private theorem cover_61 : Covered 61 (rowMask 61) :=
  certifyPieces 61 [
    ⟨⟨9,2,1,⟨2,1,1,1,0,1,2,0,2⟩⟩, 0x850002020004080⟩,
    ⟨⟨8,7,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x5040080050000⟩,
    ⟨⟨11,3,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x200100000⟩,
    ⟨⟨9,7,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x200⟩,
    ⟨⟨19,3,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩] (by decide +kernel)

private theorem cover_72 : Covered 72 (rowMask 72) :=
  certifyPieces 72 [
    ⟨⟨12,3,0,⟨2,0,2,1,0,0,1,0,0⟩⟩, 0x1020821050028100⟩,
    ⟨⟨10,5,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0xa000000080008⟩,
    ⟨⟨12,4,0,⟨2,0,1,2,0,0,0,0,0⟩⟩, 0x400000000002000⟩,
    ⟨⟨6,8,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, 0x100000000⟩,
    ⟨⟨11,2,1,⟨2,2,1,2,0,0,0,1,1⟩⟩, 0x40⟩] (by decide +kernel)

private theorem cover_73 : Covered 73 (rowMask 73) :=
  certifyPieces 73 [
    ⟨⟨11,2,1,⟨2,1,1,2,0,1,0,2,1⟩⟩, 0x2840042020014080⟩,
    ⟨⟨7,7,0,⟨2,1,1,0,0,0,2,0,0⟩⟩, 0x4000080100010⟩,
    ⟨⟨9,4,0,⟨2,0,0,0,0,0,2,0,0⟩⟩, 0x11000200040200⟩] (by decide +kernel)

private theorem cover_74 : Covered 74 (rowMask 74) :=
  certifyPieces 74 [
    ⟨⟨8,8,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x10010028000500a0008⟩,
    ⟨⟨10,8,0,⟨2,0,2,0,0,0,0,0,0⟩⟩, 0x28021000008040⟩,
    ⟨⟨11,6,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x400000000000000⟩,
    ⟨⟨3,11,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x100000000⟩,
    ⟨⟨3,9,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x2100⟩] (by decide +kernel)

private theorem cover_75 : Covered 75 (rowMask 75) :=
  certifyPieces 75 [
    ⟨⟨9,4,0,⟨2,1,1,0,0,0,2,0,0⟩⟩, 0x20028450020a0114210⟩,
    ⟨⟨9,7,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x10040000000000⟩,
    ⟨⟨8,5,0,⟨2,1,0,2,0,0,2,0,0⟩⟩, 0x80⟩,
    ⟨⟨17,4,0,⟨0,0,2,0,0,0,2,0,0⟩⟩, 0x200000000⟩,
    ⟨⟨3,12,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x40000⟩] (by decide +kernel)

private theorem cover_76 : Covered 76 (rowMask 76) :=
  certifyPieces 76 [
    ⟨⟨3,9,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x500140a820140020000⟩,
    ⟨⟨8,5,0,⟨2,1,1,2,0,0,2,0,0⟩⟩, 0x1010008000⟩,
    ⟨⟨9,6,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x20000000000000⟩,
    ⟨⟨11,7,0,⟨2,2,1,2,0,0,1,0,0⟩⟩, 0x8⟩,
    ⟨⟨9,2,1,⟨2,2,0,1,0,1,2,2,1⟩⟩, 0x40⟩,
    ⟨⟨7,4,1,⟨2,2,2,2,0,1,2,2,1⟩⟩, 0x100⟩,
    ⟨⟨7,5,1,⟨2,1,2,0,0,0,2,2,1⟩⟩, 0x2000⟩,
    ⟨⟨10,3,1,⟨2,2,2,2,0,0,1,2,2⟩⟩, 0x80000⟩] (by decide +kernel)

private theorem cover_77 : Covered 77 (rowMask 77) :=
  certifyPieces 77 [
    ⟨⟨2,10,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0xa002815040280040000⟩,
    ⟨⟨5,8,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x40000000100200⟩,
    ⟨⟨9,8,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x10000⟩,
    ⟨⟨10,6,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, 0x2020000000⟩,
    ⟨⟨17,4,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x10⟩,
    ⟨⟨9,3,1,⟨2,1,1,0,0,1,2,2,1⟩⟩, 0x80⟩,
    ⟨⟨7,5,1,⟨2,1,2,0,0,1,2,2,1⟩⟩, 0x4000⟩] (by decide +kernel)

private theorem cover_83 : Covered 83 (rowMask 83) :=
  certifyPieces 83 [
    ⟨⟨4,9,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x11001022001040088108⟩,
    ⟨⟨2,13,0,⟨0,2,2,1,0,0,1,0,0⟩⟩, 0x4000408000010002000⟩,
    ⟨⟨8,8,0,⟨1,2,1,2,0,0,2,0,0⟩⟩, 0x20000000000⟩,
    ⟨⟨9,8,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x800000020000⟩,
    ⟨⟨9,8,0,⟨1,1,0,2,0,0,2,0,0⟩⟩, 0x100000000⟩,
    ⟨⟨11,2,1,⟨2,0,0,2,0,0,2,1,2⟩⟩, 0x40⟩] (by decide +kernel)

private theorem cover_84 : Covered 84 (rowMask 84) :=
  certifyPieces 84 [
    ⟨⟨8,5,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x2a000050002000000000⟩,
    ⟨⟨8,6,0,⟨2,1,0,2,0,0,2,0,0⟩⟩, 0x2004000000110000⟩,
    ⟨⟨9,4,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, 0x80000200⟩,
    ⟨⟨9,4,0,⟨2,1,2,2,0,0,2,0,0⟩⟩, 0x20000000⟩,
    ⟨⟨9,5,0,⟨2,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩,
    ⟨⟨9,8,0,⟨1,2,1,0,0,0,2,0,0⟩⟩, 0x40000000000⟩,
    ⟨⟨9,8,0,⟨1,2,0,1,0,0,2,0,0⟩⟩, 0x4000⟩,
    ⟨⟨9,8,0,⟨1,1,1,2,0,0,2,0,0⟩⟩, 0x801000200000000⟩,
    ⟨⟨10,7,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x40000⟩,
    ⟨⟨11,2,1,⟨2,1,0,2,0,0,2,1,2⟩⟩, 0x80⟩] (by decide +kernel)

private theorem cover_85 : Covered 85 (rowMask 85) :=
  certifyPieces 85 [
    ⟨⟨5,9,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x804000008821110000000⟩,
    ⟨⟨3,12,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x11001420000000008040⟩,
    ⟨⟨7,7,0,⟨2,2,0,2,0,0,2,0,0⟩⟩, 0x2000040020000⟩,
    ⟨⟨10,7,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x80008⟩,
    ⟨⟨11,3,1,⟨2,2,1,1,0,1,1,2,2⟩⟩, 0x100⟩,
    ⟨⟨9,4,1,⟨2,0,2,1,0,0,2,1,2⟩⟩, 0x2000⟩] (by decide +kernel)

private theorem cover_86 : Covered 86 (rowMask 86) :=
  certifyPieces 86 [
    ⟨⟨6,8,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x102a002015000280040000⟩,
    ⟨⟨4,13,0,⟨1,2,2,1,0,0,1,0,0⟩⟩, 0x40002000100000⟩,
    ⟨⟨7,6,0,⟨2,2,2,0,0,0,2,0,0⟩⟩, 0x800000000000000⟩,
    ⟨⟨9,4,0,⟨2,2,0,2,0,0,2,0,0⟩⟩, 0x40000004200⟩,
    ⟨⟨9,9,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x10000⟩,
    ⟨⟨11,8,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x20000000⟩,
    ⟨⟨41,2,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩,
    ⟨⟨13,2,1,⟨2,1,1,2,0,0,0,1,2⟩⟩, 0x80⟩] (by decide +kernel)

private theorem cover_101 : Covered 101 (rowMask 101) :=
  certifyPieces 101 [
    ⟨⟨7,10,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, 0x28140000088001000a0000⟩,
    ⟨⟨3,11,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x100142200105000a108⟩,
    ⟨⟨10,8,0,⟨1,2,1,2,0,0,2,0,0⟩⟩, 0x20000000000⟩,
    ⟨⟨10,9,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x40⟩] (by decide +kernel)

private theorem cover_102 : Covered 102 (rowMask 102) :=
  certifyPieces 102 [
    ⟨⟨4,11,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x50220028450020a0114210⟩,
    ⟨⟨9,10,0,⟨0,0,1,2,0,0,2,0,0⟩⟩, 0x8000000000200000000⟩,
    ⟨⟨8,8,0,⟨2,2,1,0,0,0,2,0,0⟩⟩, 0x40000⟩,
    ⟨⟨10,5,0,⟨2,1,0,2,0,0,2,0,0⟩⟩, 0x80⟩,
    ⟨⟨10,9,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x10040000000000⟩] (by decide +kernel)

private theorem cover_112 : Covered 112 (rowMask 112) :=
  certifyPieces 112 [
    ⟨⟨14,2,1,⟨2,1,1,2,0,1,0,2,1⟩⟩, 0x2000001500002a001100080000⟩,
    ⟨⟨15,3,0,⟨2,1,1,2,0,0,1,0,0⟩⟩, 0x800001400020000008000⟩,
    ⟨⟨10,10,0,⟨1,2,0,0,0,0,2,0,0⟩⟩, 0x2000000000000010002000⟩,
    ⟨⟨12,9,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x800040020000⟩,
    ⟨⟨4,11,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x108⟩,
    ⟨⟨11,9,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x40⟩] (by decide +kernel)

private theorem cover_113 : Covered 113 (rowMask 113) :=
  certifyPieces 113 [
    ⟨⟨8,7,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x40000028000040002000000000⟩,
    ⟨⟨10,6,0,⟨2,1,0,2,0,0,2,0,0⟩⟩, 0x4002002004000000110000⟩,
    ⟨⟨10,10,0,⟨1,2,1,0,0,0,2,0,0⟩⟩, 0x40020000000⟩,
    ⟨⟨10,10,0,⟨1,2,0,1,0,0,2,0,0⟩⟩, 0x4000⟩,
    ⟨⟨11,4,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, 0x80000200⟩,
    ⟨⟨11,5,0,⟨2,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩,
    ⟨⟨11,9,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x1000000010000000000000⟩,
    ⟨⟨12,7,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x1000200000000⟩,
    ⟨⟨12,9,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x40000⟩,
    ⟨⟨13,7,0,⟨1,2,0,2,0,0,2,0,0⟩⟩, 0x800000000000000⟩,
    ⟨⟨15,2,1,⟨2,1,1,2,0,0,0,1,2⟩⟩, 0x80⟩] (by decide +kernel)

private theorem cover_145 : Covered 145 (rowMask 145) :=
  certifyPieces 145 [
    ⟨⟨4,13,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x2011001022001040088108⟩,
    ⟨⟨3,17,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x10020000804000400020010002000⟩,
    ⟨⟨11,9,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x100020000⟩,
    ⟨⟨11,11,0,⟨1,2,0,2,0,0,2,0,0⟩⟩, 0x800000000000⟩,
    ⟨⟨12,11,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000000000040⟩] (by decide +kernel)

private theorem cover_146 : Covered 146 (rowMask 146) :=
  certifyPieces 146 [
    ⟨⟨9,8,0,⟨2,2,2,0,0,0,2,0,0⟩⟩, 0x40000020000000000000000000⟩,
    ⟨⟨10,9,0,⟨2,2,0,0,0,0,2,0,0⟩⟩, 0x20000001008000841040200000000⟩,
    ⟨⟨10,9,0,⟨2,1,0,2,0,0,2,0,0⟩⟩, 0x4000002004000000000000⟩,
    ⟨⟨11,7,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, 0x80000000⟩,
    ⟨⟨11,8,0,⟨2,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩,
    ⟨⟨11,9,0,⟨1,0,2,2,0,0,2,0,0⟩⟩, 0x2000000000000040000⟩,
    ⟨⟨11,11,0,⟨1,2,1,2,0,0,2,0,0⟩⟩, 0x10000⟩,
    ⟨⟨12,6,0,⟨2,1,0,2,0,0,2,0,0⟩⟩, 0x2000100000⟩,
    ⟨⟨12,11,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x10000000000000⟩,
    ⟨⟨13,4,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, 0x200⟩,
    ⟨⟨13,10,0,⟨1,2,1,0,0,0,2,0,0⟩⟩, 0x20000000⟩,
    ⟨⟨11,6,1,⟨2,1,2,1,0,0,2,1,2⟩⟩, 0x80⟩,
    ⟨⟨16,3,1,⟨2,2,2,0,0,1,1,1,2⟩⟩, 0x4000⟩] (by decide +kernel)

private theorem cover_184 : Covered 184 (rowMask 184) :=
  certifyPieces 184 [
    ⟨⟨5,15,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x2000000010020000804000008021110000000⟩,
    ⟨⟨7,13,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x2010001002000040000008⟩,
    ⟨⟨12,14,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x1000020000000008040⟩,
    ⟨⟨11,8,0,⟨2,2,2,1,0,0,2,0,0⟩⟩, 0x400800000000000⟩,
    ⟨⟨13,13,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0xa0000⟩,
    ⟨⟨10,8,1,⟨2,2,2,2,0,1,2,2,1⟩⟩, 0x100⟩,
    ⟨⟨10,9,1,⟨2,1,2,0,0,0,2,2,1⟩⟩, 0x2000⟩] (by decide +kernel)

private theorem cover_185 : Covered 185 (rowMask 185) :=
  certifyPieces 185 [
    ⟨⟨12,14,0,⟨0,1,1,2,0,0,2,0,0⟩⟩, 0x4020002044002000100000⟩,
    ⟨⟨3,16,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x4000000020040001008000811040200044200⟩,
    ⟨⟨12,14,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x2000000000000000000⟩,
    ⟨⟨13,7,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, 0x80000000⟩,
    ⟨⟨13,8,0,⟨2,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩,
    ⟨⟨14,14,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x20000000⟩,
    ⟨⟨10,9,1,⟨2,1,2,1,0,0,2,2,1⟩⟩, 0x80⟩,
    ⟨⟨17,3,2,⟨2,1,2,2,0,1,0,2,2⟩⟩, 0x10000⟩] (by decide +kernel)

private theorem cover_223 : Covered 223 (rowMask 223) :=
  certifyPieces 223 [
    ⟨⟨4,21,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x10020002814001020001000000000⟩,
    ⟨⟨4,17,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x10000000000000000000000000001000002000040088108⟩,
    ⟨⟨11,14,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, 0x2000000000000000000000000800000000000⟩,
    ⟨⟨12,18,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x408000000000000⟩,
    ⟨⟨12,12,0,⟨2,2,0,0,0,0,2,0,0⟩⟩, 0x100020000⟩,
    ⟨⟨16,12,0,⟨1,2,1,2,0,0,2,0,0⟩⟩, 0x10000000⟩,
    ⟨⟨20,10,0,⟨1,2,1,0,0,0,2,0,0⟩⟩, 0x20000000000⟩,
    ⟨⟨20,4,1,⟨2,2,2,2,0,0,0,1,1⟩⟩, 0x40⟩,
    ⟨⟨11,10,1,⟨2,0,2,1,0,0,2,1,2⟩⟩, 0x2000⟩] (by decide +kernel)

private theorem cover_224 : Covered 224 (rowMask 224) :=
  certifyPieces 224 [
    ⟨⟨12,12,0,⟨2,2,1,0,0,0,2,0,0⟩⟩, 0x2000000000000000002000000100a002004000280040000⟩,
    ⟨⟨12,12,0,⟨1,2,2,0,0,0,2,0,0⟩⟩, 0x4020000000000000000000⟩,
    ⟨⟨13,11,0,⟨2,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩,
    ⟨⟨15,11,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x4000000000000000000000000000000100000⟩,
    ⟨⟨15,13,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, 0x40000000000800002020000000⟩,
    ⟨⟨16,6,0,⟨2,1,0,2,0,0,2,0,0⟩⟩, 0x40000000010000⟩,
    ⟨⟨17,4,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, 0x200⟩,
    ⟨⟨20,10,0,⟨1,2,1,1,0,0,2,0,0⟩⟩, 0x40000000000⟩,
    ⟨⟨21,5,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x1000000000000⟩,
    ⟨⟨11,10,1,⟨2,1,2,1,0,0,2,1,2⟩⟩, 0x80⟩,
    ⟨⟨11,10,1,⟨2,0,2,1,0,1,2,1,2⟩⟩, 0x4000⟩,
    ⟨⟨20,8,1,⟨2,1,1,1,0,1,1,2,2⟩⟩, 0x10000000000000⟩] (by decide +kernel)

private def rows : List WitnessRow := [
  ⟨3, empty 3⟩,
  ⟨4, empty 4⟩,
  ⟨6, cover_6⟩,
  ⟨7, cover_7⟩,
  ⟨8, cover_8⟩,
  ⟨9, cover_9⟩,
  ⟨13, cover_13⟩,
  ⟨14, cover_14⟩,
  ⟨15, cover_15⟩,
  ⟨16, cover_16⟩,
  ⟨17, cover_17⟩,
  ⟨18, cover_18⟩,
  ⟨19, cover_19⟩,
  ⟨20, cover_20⟩,
  ⟨28, cover_28⟩,
  ⟨29, cover_29⟩,
  ⟨30, cover_30⟩,
  ⟨31, cover_31⟩,
  ⟨32, cover_32⟩,
  ⟨33, cover_33⟩,
  ⟨36, cover_36⟩,
  ⟨37, cover_37⟩,
  ⟨41, cover_41⟩,
  ⟨42, cover_42⟩,
  ⟨47, cover_47⟩,
  ⟨48, cover_48⟩,
  ⟨49, cover_49⟩,
  ⟨50, cover_50⟩,
  ⟨51, cover_51⟩,
  ⟨52, cover_52⟩,
  ⟨53, cover_53⟩,
  ⟨54, cover_54⟩,
  ⟨58, cover_58⟩,
  ⟨59, cover_59⟩,
  ⟨60, cover_60⟩,
  ⟨61, cover_61⟩,
  ⟨72, cover_72⟩,
  ⟨73, cover_73⟩,
  ⟨74, cover_74⟩,
  ⟨75, cover_75⟩,
  ⟨76, cover_76⟩,
  ⟨77, cover_77⟩,
  ⟨83, cover_83⟩,
  ⟨84, cover_84⟩,
  ⟨85, cover_85⟩,
  ⟨86, cover_86⟩,
  ⟨101, cover_101⟩,
  ⟨102, cover_102⟩,
  ⟨112, cover_112⟩,
  ⟨113, cover_113⟩,
  ⟨145, cover_145⟩,
  ⟨146, cover_146⟩,
  ⟨184, cover_184⟩,
  ⟨185, cover_185⟩,
  ⟨223, cover_223⟩,
  ⟨224, cover_224⟩]

private theorem row_keys : rows.map WitnessRow.c = targets := by rfl

private theorem sparse_cover {c : Nat} (hc : c∈targets) : Covered c (rowMask c) := by
  have member : c ∈ rows.map WitnessRow.c := by rw [row_keys]; exact hc
  obtain ⟨r,_,eq⟩ := List.mem_map.mp member
  exact eq ▸ r.proof

private theorem failed_shift {c m h : Nat} (no : ¬(m-h∈gaps ∧ c-h∉gaps)) :
    m-h ∉ gaps ∨ c-h ∈ gaps := by
  by_cases gap : m-h∈gaps
  · exact Or.inr (Classical.byContradiction (fun miss => no ⟨gap,miss⟩))
  · exact Or.inl gap

private theorem target_lower {m : Nat} (hm : m∈targets) : 3 ≤ m := by
  have lower : targets.all (fun j => decide (3≤j)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp lower m hm)

/-- A failed admissible shift forces the full color count to be one of 56 row keys. -/
private theorem sparse_key {c m : Nat} (hm : m∈targets) (mc : m<c)
    (one : ¬(m-1∈gaps ∧ c-1∉gaps)) (two : ¬(m-2∈gaps ∧ c-2∉gaps)) : c∈targets := by
  have low := target_lower hm
  obtain ⟨j,hj,eq | eq⟩ := (shifted_iff m).mp hm
  · have gap : m-1∈gaps := by simpa [eq] using hj
    have belongs : c-1∈gaps := Classical.byContradiction (fun miss => one ⟨gap,miss⟩)
    exact (shifted_iff c).mpr ⟨c-1,belongs,Or.inl (by omega)⟩
  · have gap : m-2∈gaps := by simpa [eq] using hj
    have belongs : c-2∈gaps := Classical.byContradiction (fun miss => two ⟨gap,miss⟩)
    exact (shifted_iff c).mpr ⟨c-2,belongs,Or.inr (by omega)⟩

/-- Every listed target has a complete coloring witness at every greater total count. -/
theorem all_greater {c m : Nat} (hm : m ∈ targets) (mc : m<c) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P c m := by
  have low := target_lower hm
  by_cases one : m-1∈gaps ∧ c-1∉gaps
  · exact avoids (h:=1) (by omega) low mc (Or.inl rfl) one.2 one.1
  by_cases two : m-2∈gaps ∧ c-2∉gaps
  · exact avoids (h:=2) (by omega) low mc (Or.inr rfl) two.2 two.1
  have needed : requiredAt m (gaps.contains (c-1)) (gaps.contains (c-2)) = true := by
    simp [requiredAt]
    exact ⟨failed_shift one, failed_shift two⟩
  have bit : (rowMask c).testBit m = true := by
    rw [rowMask,Nat.testBit_mod_two_pow,mask_bit hm]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true mc, needed⟩
  obtain ⟨w,hw⟩ := sparse_cover (sparse_key hm mc one two) m bit
  exact homogeneous_avoids hw

#print axioms all_greater
end EricksonAffineFinite
