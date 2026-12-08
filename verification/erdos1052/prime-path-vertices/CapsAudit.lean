prelude
import PrimePathSeedBounds
import PrimePathSharpness
open BranchPathGain BranchPathTail PrimePathBarrier PrimePathExamples

example (ss : List Step) (hall : AllVertices PrimeVertex 3 ss) :
    eulerNumerator 3 ss * 9 < eulerDenominator 3 ss * 16 :=
  PrimePathSeedBounds.seven_seed_caps (p := 3) (A := 16) (B := 9) (by decide) ss hall

example (ss : List Step) (hall : AllVertices PrimeVertex 5 ss) :
    eulerNumerator 5 ss * 3 < eulerDenominator 5 ss * 4 :=
  PrimePathSeedBounds.seven_seed_caps (p := 5) (A := 4) (B := 3) (by decide) ss hall

example (ss : List Step) (hall : AllVertices PrimeVertex 7 ss) :
    eulerNumerator 7 ss * 25 < eulerDenominator 7 ss * 32 :=
  PrimePathSeedBounds.seven_seed_caps (p := 7) (A := 32) (B := 25) (by decide) ss hall

example (ss : List Step) (hall : AllVertices PrimeVertex 19 ss) :
    eulerNumerator 19 ss * 29 < eulerDenominator 19 ss * 32 :=
  PrimePathSeedBounds.seven_seed_caps (p := 19) (A := 32) (B := 29) (by decide) ss hall

example (ss : List Step) (hall : AllVertices PrimeVertex 31 ss) :
    eulerNumerator 31 ss * 121 < eulerDenominator 31 ss * 128 :=
  PrimePathSeedBounds.seven_seed_caps (p := 31) (A := 128) (B := 121) (by decide) ss hall

example (ss : List Step) (hall : AllVertices PrimeVertex 223 ss) :
    eulerNumerator 223 ss * 445 < eulerDenominator 223 ss * 448 :=
  PrimePathSeedBounds.seven_seed_caps (p := 223) (A := 448) (B := 445) (by decide) ss hall

example (ss : List Step) (hall : AllVertices PrimeVertex 607 ss) :
    eulerNumerator 607 ss * 2425 < eulerDenominator 607 ss * 2432 :=
  PrimePathSeedBounds.seven_seed_caps (p := 607) (A := 2432) (B := 2425) (by decide) ss hall

#print axioms PrimePathSeedBounds.prime_path_cap
#print axioms PrimePathSeedBounds.seven_seed_caps
#print axioms PrimePathSharpness.bypass_vertices
#print axioms PrimePathSharpness.euler_telescopes
#print axioms PrimePathSharpness.bypass_ratio
#print axioms PrimePathSharpness.cofinal_below_cap
