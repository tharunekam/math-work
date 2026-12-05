import ErdosAlterationCertificate

namespace Erdos77Model.Numeric

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem lower_2 : 1<SimpleGraph.diagonalRamsey 2 :=
  alteration_falling 1 1 2 (by decide) (by decide) (by decide)

theorem lower_3 : 3<SimpleGraph.diagonalRamsey 3 :=
  alteration_falling 3 4 3 (by decide) (by decide) (by decide)

theorem lower_4 : 6<SimpleGraph.diagonalRamsey 4 :=
  first_falling 6 4 (by decide) (by decide)

theorem lower_5 : 11<SimpleGraph.diagonalRamsey 5 :=
  first_falling 11 5 (by decide) (by decide)

theorem lower_6 : 17<SimpleGraph.diagonalRamsey 6 :=
  alteration_falling 17 21 6 (by decide) (by decide) (by decide)

theorem lower_7 : 28<SimpleGraph.diagonalRamsey 7 :=
  alteration_falling 28 33 7 (by decide) (by decide) (by decide)

theorem lower_8 : 46<SimpleGraph.diagonalRamsey 8 :=
  alteration_falling 46 53 8 (by decide) (by decide) (by decide)

theorem lower_9 : 73<SimpleGraph.diagonalRamsey 9 :=
  alteration_falling 73 82 9 (by decide) (by decide) (by decide)

theorem lower_10 : 115<SimpleGraph.diagonalRamsey 10 :=
  alteration_falling 115 127 10 (by decide) (by decide) (by decide)

theorem lower_11 : 178<SimpleGraph.diagonalRamsey 11 :=
  alteration_falling 178 196 11 (by decide) (by decide) (by decide)

theorem lower_12 : 275<SimpleGraph.diagonalRamsey 12 :=
  alteration_falling 275 301 12 (by decide) (by decide) (by decide)

theorem lower_13 : 423<SimpleGraph.diagonalRamsey 13 :=
  alteration_falling 423 458 13 (by decide) (by decide) (by decide)

theorem lower_14 : 645<SimpleGraph.diagonalRamsey 14 :=
  alteration_falling 645 694 14 (by decide) (by decide) (by decide)

theorem lower_15 : 979<SimpleGraph.diagonalRamsey 15 :=
  alteration_falling 979 1049 15 (by decide) (by decide) (by decide)

theorem lower_16 : 1479<SimpleGraph.diagonalRamsey 16 :=
  alteration_falling 1479 1578 16 (by decide) (by decide) (by decide)

theorem lower_17 : 2226<SimpleGraph.diagonalRamsey 17 :=
  alteration_falling 2226 2366 17 (by decide) (by decide) (by decide)

end Erdos77Model.Numeric

#print axioms Erdos77Model.Numeric.lower_2
#print axioms Erdos77Model.Numeric.lower_3
#print axioms Erdos77Model.Numeric.lower_4
#print axioms Erdos77Model.Numeric.lower_5
#print axioms Erdos77Model.Numeric.lower_6
#print axioms Erdos77Model.Numeric.lower_7
#print axioms Erdos77Model.Numeric.lower_8
#print axioms Erdos77Model.Numeric.lower_9
#print axioms Erdos77Model.Numeric.lower_10
#print axioms Erdos77Model.Numeric.lower_11
#print axioms Erdos77Model.Numeric.lower_12
#print axioms Erdos77Model.Numeric.lower_13
#print axioms Erdos77Model.Numeric.lower_14
#print axioms Erdos77Model.Numeric.lower_15
#print axioms Erdos77Model.Numeric.lower_16
#print axioms Erdos77Model.Numeric.lower_17
