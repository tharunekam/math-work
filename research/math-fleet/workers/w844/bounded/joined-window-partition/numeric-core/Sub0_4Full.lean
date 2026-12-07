module
public import Sub0_4unit0
public import Sub0_4unit1
public import Sub0_4unit2
public import Sub0_4unit3
public import Sub0_4unit4
public import Sub0_4unit5
public import Sub0_4unit6
public import Sub0_4unit7
public import BlockConcatenate

@[expose] public section
namespace W844MiddleSlice4_1.RowCertificate.Sub0_4
open W844MiddleSlice4_1.W844Large4 W844MiddleSlice4_1.SegmentSplit
theorem join7 : block 30110134441897 31110 983040 32768 PLm NLm (primes7) r7 m7 = ⟨rough5, mask0_5, (-27017191 : Int), false⟩ :=
  unit7.down

theorem join6 : block 30110134441897 31110 983040 32768 PLm NLm (primes6 ++ primes7) r6 m6 = ⟨rough5, mask0_5, (-54884695 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit6.down join7

theorem join5 : block 30110134441897 31110 983040 32768 PLm NLm (primes5 ++ primes6 ++ primes7) r5 m5 = ⟨rough5, mask0_5, (-83602311 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit5.down join6

theorem join4 : block 30110134441897 31110 983040 32768 PLm NLm (primes4 ++ primes5 ++ primes6 ++ primes7) r4 m4 = ⟨rough5, mask0_5, (-113756619 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit4.down join5

theorem join3 : block 30110134441897 31110 983040 32768 PLm NLm (primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r3 m3 = ⟨rough5, mask0_5, (-145954017 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit3.down join4

theorem join2 : block 30110134441897 31110 983040 32768 PLm NLm (primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r2 m2 = ⟨rough5, mask0_5, (-179255724 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit2.down join3

theorem join1 : block 30110134441897 31110 983040 32768 PLm NLm (primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r1 m1 = ⟨rough5, mask0_5, (-214468250 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit1.down join2

theorem join0 : block 30110134441897 31110 983040 32768 PLm NLm (primes0 ++ primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) rough4 mask0_4 = ⟨rough5, mask0_5, (-251443665 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit0.down join1

theorem registered_group : block 30110134441897 31110 983040 32768 PLm NLm g4 rough4 mask0_4 = ⟨rough5, mask0_5, (-251443665 : Int), false⟩ := join0
end W844MiddleSlice4_1.RowCertificate.Sub0_4
#print axioms W844MiddleSlice4_1.RowCertificate.Sub0_4.registered_group
