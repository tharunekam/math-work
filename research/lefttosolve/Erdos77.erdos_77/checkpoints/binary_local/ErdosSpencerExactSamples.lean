import ErdosSpencerExactGraph

namespace Erdos77SpencerExact

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem bound_3 : 3<SimpleGraph.diagonalRamsey 3 :=by
  apply canonical_integer (by decide) (by decide)
  apply integer_of_scaled (by decide)
  decide +kernel

theorem bound_4 : 5<SimpleGraph.diagonalRamsey 4 :=by
  apply canonical_integer (by decide) (by decide)
  apply integer_of_scaled (by decide)
  decide +kernel

theorem bound_5 : 9<SimpleGraph.diagonalRamsey 5 :=by
  apply canonical_integer (by decide) (by decide)
  apply integer_of_scaled (by decide)
  decide +kernel

theorem bound_6 : 15<SimpleGraph.diagonalRamsey 6 :=by
  apply canonical_integer (by decide) (by decide)
  apply integer_of_scaled (by decide)
  decide +kernel

theorem bound_8 : 40<SimpleGraph.diagonalRamsey 8 :=by
  apply canonical_integer (by decide) (by decide)
  apply integer_of_scaled (by decide)
  decide +kernel

theorem bound_10 : 102<SimpleGraph.diagonalRamsey 10 :=by
  apply canonical_integer (by decide) (by decide)
  apply integer_of_scaled (by decide)
  decide +kernel

theorem bound_16 : 1455<SimpleGraph.diagonalRamsey 16 :=by
  apply canonical_integer (by decide) (by decide)
  apply integer_of_scaled (by decide)
  decide +kernel

theorem bound_32 : 875081<SimpleGraph.diagonalRamsey 32 :=by
  apply canonical_integer (by decide) (by decide)
  apply integer_of_scaled (by decide)
  decide +kernel

theorem bound_64 : 126322132772<SimpleGraph.diagonalRamsey 64 :=by
  apply canonical_integer (by decide) (by decide)
  apply integer_of_scaled (by decide)
  decide +kernel

theorem bound_128 : 1146032553428408264635<SimpleGraph.diagonalRamsey 128 :=by
  apply canonical_integer (by decide) (by decide)
  apply integer_of_scaled (by decide)
  decide +kernel

end Erdos77SpencerExact

#print axioms Erdos77SpencerExact.bound_3
#print axioms Erdos77SpencerExact.bound_4
#print axioms Erdos77SpencerExact.bound_5
#print axioms Erdos77SpencerExact.bound_6
#print axioms Erdos77SpencerExact.bound_8
#print axioms Erdos77SpencerExact.bound_10
#print axioms Erdos77SpencerExact.bound_16
#print axioms Erdos77SpencerExact.bound_32
#print axioms Erdos77SpencerExact.bound_64
#print axioms Erdos77SpencerExact.bound_128
