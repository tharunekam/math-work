module
public import Sub0_3unit0
public import Sub0_3unit1
public import Sub0_3unit2
public import Sub0_3unit3
public import Sub0_3unit4
public import Sub0_3unit5
public import Sub0_3unit6
public import Sub0_3unit7
public import BlockConcatenate

@[expose] public section
namespace W844MiddleSlice4_1.RowCertificate.Sub0_3
open W844MiddleSlice4_1.W844Large4 W844MiddleSlice4_1.SegmentSplit
theorem join7 : block 30110134441897 31110 983040 32768 PLm NLm (primes7) r7 m7 = ⟨rough4, mask0_4, (-39201118 : Int), false⟩ :=
  unit7.down

theorem join6 : block 30110134441897 31110 983040 32768 PLm NLm (primes6 ++ primes7) r6 m6 = ⟨rough4, mask0_4, (-80558938 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit6.down join7

theorem join5 : block 30110134441897 31110 983040 32768 PLm NLm (primes5 ++ primes6 ++ primes7) r5 m5 = ⟨rough4, mask0_4, (-123892770 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit5.down join6

theorem join4 : block 30110134441897 31110 983040 32768 PLm NLm (primes4 ++ primes5 ++ primes6 ++ primes7) r4 m4 = ⟨rough4, mask0_4, (-169366400 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit4.down join5

theorem join3 : block 30110134441897 31110 983040 32768 PLm NLm (primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r3 m3 = ⟨rough4, mask0_4, (-217349418 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit3.down join4

theorem join2 : block 30110134441897 31110 983040 32768 PLm NLm (primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r2 m2 = ⟨rough4, mask0_4, (-268282271 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit2.down join3

theorem join1 : block 30110134441897 31110 983040 32768 PLm NLm (primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r1 m1 = ⟨rough4, mask0_4, (-322440092 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit1.down join2

theorem join0 : block 30110134441897 31110 983040 32768 PLm NLm (primes0 ++ primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) rough3 mask0_3 = ⟨rough4, mask0_4, (-379880930 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit0.down join1

theorem registered_group : block 30110134441897 31110 983040 32768 PLm NLm g3 rough3 mask0_3 = ⟨rough4, mask0_4, (-379880930 : Int), false⟩ := join0
end W844MiddleSlice4_1.RowCertificate.Sub0_3
#print axioms W844MiddleSlice4_1.RowCertificate.Sub0_3.registered_group
