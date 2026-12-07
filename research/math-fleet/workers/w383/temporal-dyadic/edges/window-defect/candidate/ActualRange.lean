prelude
import FullWindow

namespace Rule30ActualRange

open Rule30LeftSeed (full)
open Rule30FullWindow (pairs width changes)
open Rule30ImpulseRank (fold image)

def checksum (T : Nat) :=
  let diff := full 1 T ^^^ full 1 (T+16)
  image (fold (fun j => diff.testBit j) 0 (width T))

private theorem read_nat (row j : Nat) : Rule30Packed.read row (j:Int)=row.testBit j := by
  simp [Rule30Packed.read]

private theorem one_change (T j : Nat) :
    changes T j=(full 1 T ^^^ full 1 (T+16)).testBit j := by
  unfold changes Rule30FullWindow.sample Rule30SeedFlux.bit
  rw [show ((j+2:Nat):Int)-2=(j:Int) by omega,Nat.add_zero,read_nat,read_nat,Nat.testBit_xor]

/-- The aggregate computed from all physical pair products can be evaluated using two true rows. -/
theorem checksum_correct (T t : Nat) : pairs T 0 t=(checksum T).testBit (t%8) :=
  (Rule30FullWindow.whole T 0 t).trans
    (congrArg (fun f => (image (fold f 0 (width T))).testBit (t%8)) (funext (one_change T)))

/-- The entry at b contains the verified candidate age in little-endian 11-bit slots. -/
def packedAges : Nat := 0xa3471004003016369518f00e81b40981704c1584d0422245107a35f0c853c560190ec1bd900400600e03110412814c089682184e07620f0ae038e900d25433d2800c1f812c0384320a0c4008dc0824c0a38481c03641381c03e125228840ba7052b88510e1384f9360662003f0a337a114768041168f41004d11434c6d8b60e01ec250540cc068220de286af4bd93938c5145aa53418828d00930f0578d091600a7cd0d0a907e19c1482318c1fc9708e15e42c618d102a284109fe05c440238ad52a0f1098e60aa6a04b05c6d6455070341021e4c010333698c918594764f95081b058a181c9a304a61ce5032240ccc628461a8b78870bf1e20d8d803e03a86c6a9cc16e2ac7593224a1e8800ca544a6dad00a1202d1309352c03f5488d82044285c00f11a2e46b1bb1fe0582786b0981c45986e2da0b40c1ff58c6201d0000241412d10f124018049b52c6b7044814076008f807512e4b49111d53a2ec5105e

def age (b : Fin 256) := min 1306 ((packedAges >>> (11*b.val))%2048)

theorem age_bound (b : Fin 256) : age b ≤ 1306 := Nat.min_le_left _ _

end Rule30ActualRange
#print axioms Rule30ActualRange.checksum_correct
#print axioms Rule30ActualRange.age_bound
