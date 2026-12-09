import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Tactic

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace BealFiveThree

/-- Binary coordinates modulo t²+t+1. -/
inductive BinaryFour where
  | v0
  | v1
  | v2
  | v3
  deriving DecidableEq, Fintype

namespace BinaryFour
private def addTable : BinaryFour → BinaryFour → BinaryFour
  | .v0, .v0 => .v0
  | .v0, .v1 => .v1
  | .v0, .v2 => .v2
  | .v0, .v3 => .v3
  | .v1, .v0 => .v1
  | .v1, .v1 => .v0
  | .v1, .v2 => .v3
  | .v1, .v3 => .v2
  | .v2, .v0 => .v2
  | .v2, .v1 => .v3
  | .v2, .v2 => .v0
  | .v2, .v3 => .v1
  | .v3, .v0 => .v3
  | .v3, .v1 => .v2
  | .v3, .v2 => .v1
  | .v3, .v3 => .v0

private def mulTable : BinaryFour → BinaryFour → BinaryFour
  | .v0, .v0 => .v0
  | .v0, .v1 => .v0
  | .v0, .v2 => .v0
  | .v0, .v3 => .v0
  | .v1, .v0 => .v0
  | .v1, .v1 => .v1
  | .v1, .v2 => .v2
  | .v1, .v3 => .v3
  | .v2, .v0 => .v0
  | .v2, .v1 => .v2
  | .v2, .v2 => .v3
  | .v2, .v3 => .v1
  | .v3, .v0 => .v0
  | .v3, .v1 => .v3
  | .v3, .v2 => .v1
  | .v3, .v3 => .v2

private def invTable : BinaryFour → BinaryFour
  | .v0 => .v0
  | .v1 => .v1
  | .v2 => .v3
  | .v3 => .v2

local instance : Zero BinaryFour := ⟨.v0⟩
local instance : One BinaryFour := ⟨.v1⟩
local instance : Add BinaryFour := ⟨addTable⟩
local instance : Mul BinaryFour := ⟨mulTable⟩
local instance : Neg BinaryFour := ⟨id⟩
local instance : Inv BinaryFour := ⟨invTable⟩

instance : Field BinaryFour := Field.ofMinimalAxioms BinaryFour
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) ⟨.v0, .v1, by decide⟩

theorem cardinality : Fintype.card BinaryFour = 4 := by decide +kernel
end BinaryFour

/-- Binary coordinates modulo t⁴+t+1. -/
inductive BinarySixteen where
  | v0
  | v1
  | v2
  | v3
  | v4
  | v5
  | v6
  | v7
  | v8
  | v9
  | v10
  | v11
  | v12
  | v13
  | v14
  | v15
  deriving DecidableEq, Fintype

namespace BinarySixteen
private def addTable : BinarySixteen → BinarySixteen → BinarySixteen
  | .v0, .v0 => .v0
  | .v0, .v1 => .v1
  | .v0, .v2 => .v2
  | .v0, .v3 => .v3
  | .v0, .v4 => .v4
  | .v0, .v5 => .v5
  | .v0, .v6 => .v6
  | .v0, .v7 => .v7
  | .v0, .v8 => .v8
  | .v0, .v9 => .v9
  | .v0, .v10 => .v10
  | .v0, .v11 => .v11
  | .v0, .v12 => .v12
  | .v0, .v13 => .v13
  | .v0, .v14 => .v14
  | .v0, .v15 => .v15
  | .v1, .v0 => .v1
  | .v1, .v1 => .v0
  | .v1, .v2 => .v3
  | .v1, .v3 => .v2
  | .v1, .v4 => .v5
  | .v1, .v5 => .v4
  | .v1, .v6 => .v7
  | .v1, .v7 => .v6
  | .v1, .v8 => .v9
  | .v1, .v9 => .v8
  | .v1, .v10 => .v11
  | .v1, .v11 => .v10
  | .v1, .v12 => .v13
  | .v1, .v13 => .v12
  | .v1, .v14 => .v15
  | .v1, .v15 => .v14
  | .v2, .v0 => .v2
  | .v2, .v1 => .v3
  | .v2, .v2 => .v0
  | .v2, .v3 => .v1
  | .v2, .v4 => .v6
  | .v2, .v5 => .v7
  | .v2, .v6 => .v4
  | .v2, .v7 => .v5
  | .v2, .v8 => .v10
  | .v2, .v9 => .v11
  | .v2, .v10 => .v8
  | .v2, .v11 => .v9
  | .v2, .v12 => .v14
  | .v2, .v13 => .v15
  | .v2, .v14 => .v12
  | .v2, .v15 => .v13
  | .v3, .v0 => .v3
  | .v3, .v1 => .v2
  | .v3, .v2 => .v1
  | .v3, .v3 => .v0
  | .v3, .v4 => .v7
  | .v3, .v5 => .v6
  | .v3, .v6 => .v5
  | .v3, .v7 => .v4
  | .v3, .v8 => .v11
  | .v3, .v9 => .v10
  | .v3, .v10 => .v9
  | .v3, .v11 => .v8
  | .v3, .v12 => .v15
  | .v3, .v13 => .v14
  | .v3, .v14 => .v13
  | .v3, .v15 => .v12
  | .v4, .v0 => .v4
  | .v4, .v1 => .v5
  | .v4, .v2 => .v6
  | .v4, .v3 => .v7
  | .v4, .v4 => .v0
  | .v4, .v5 => .v1
  | .v4, .v6 => .v2
  | .v4, .v7 => .v3
  | .v4, .v8 => .v12
  | .v4, .v9 => .v13
  | .v4, .v10 => .v14
  | .v4, .v11 => .v15
  | .v4, .v12 => .v8
  | .v4, .v13 => .v9
  | .v4, .v14 => .v10
  | .v4, .v15 => .v11
  | .v5, .v0 => .v5
  | .v5, .v1 => .v4
  | .v5, .v2 => .v7
  | .v5, .v3 => .v6
  | .v5, .v4 => .v1
  | .v5, .v5 => .v0
  | .v5, .v6 => .v3
  | .v5, .v7 => .v2
  | .v5, .v8 => .v13
  | .v5, .v9 => .v12
  | .v5, .v10 => .v15
  | .v5, .v11 => .v14
  | .v5, .v12 => .v9
  | .v5, .v13 => .v8
  | .v5, .v14 => .v11
  | .v5, .v15 => .v10
  | .v6, .v0 => .v6
  | .v6, .v1 => .v7
  | .v6, .v2 => .v4
  | .v6, .v3 => .v5
  | .v6, .v4 => .v2
  | .v6, .v5 => .v3
  | .v6, .v6 => .v0
  | .v6, .v7 => .v1
  | .v6, .v8 => .v14
  | .v6, .v9 => .v15
  | .v6, .v10 => .v12
  | .v6, .v11 => .v13
  | .v6, .v12 => .v10
  | .v6, .v13 => .v11
  | .v6, .v14 => .v8
  | .v6, .v15 => .v9
  | .v7, .v0 => .v7
  | .v7, .v1 => .v6
  | .v7, .v2 => .v5
  | .v7, .v3 => .v4
  | .v7, .v4 => .v3
  | .v7, .v5 => .v2
  | .v7, .v6 => .v1
  | .v7, .v7 => .v0
  | .v7, .v8 => .v15
  | .v7, .v9 => .v14
  | .v7, .v10 => .v13
  | .v7, .v11 => .v12
  | .v7, .v12 => .v11
  | .v7, .v13 => .v10
  | .v7, .v14 => .v9
  | .v7, .v15 => .v8
  | .v8, .v0 => .v8
  | .v8, .v1 => .v9
  | .v8, .v2 => .v10
  | .v8, .v3 => .v11
  | .v8, .v4 => .v12
  | .v8, .v5 => .v13
  | .v8, .v6 => .v14
  | .v8, .v7 => .v15
  | .v8, .v8 => .v0
  | .v8, .v9 => .v1
  | .v8, .v10 => .v2
  | .v8, .v11 => .v3
  | .v8, .v12 => .v4
  | .v8, .v13 => .v5
  | .v8, .v14 => .v6
  | .v8, .v15 => .v7
  | .v9, .v0 => .v9
  | .v9, .v1 => .v8
  | .v9, .v2 => .v11
  | .v9, .v3 => .v10
  | .v9, .v4 => .v13
  | .v9, .v5 => .v12
  | .v9, .v6 => .v15
  | .v9, .v7 => .v14
  | .v9, .v8 => .v1
  | .v9, .v9 => .v0
  | .v9, .v10 => .v3
  | .v9, .v11 => .v2
  | .v9, .v12 => .v5
  | .v9, .v13 => .v4
  | .v9, .v14 => .v7
  | .v9, .v15 => .v6
  | .v10, .v0 => .v10
  | .v10, .v1 => .v11
  | .v10, .v2 => .v8
  | .v10, .v3 => .v9
  | .v10, .v4 => .v14
  | .v10, .v5 => .v15
  | .v10, .v6 => .v12
  | .v10, .v7 => .v13
  | .v10, .v8 => .v2
  | .v10, .v9 => .v3
  | .v10, .v10 => .v0
  | .v10, .v11 => .v1
  | .v10, .v12 => .v6
  | .v10, .v13 => .v7
  | .v10, .v14 => .v4
  | .v10, .v15 => .v5
  | .v11, .v0 => .v11
  | .v11, .v1 => .v10
  | .v11, .v2 => .v9
  | .v11, .v3 => .v8
  | .v11, .v4 => .v15
  | .v11, .v5 => .v14
  | .v11, .v6 => .v13
  | .v11, .v7 => .v12
  | .v11, .v8 => .v3
  | .v11, .v9 => .v2
  | .v11, .v10 => .v1
  | .v11, .v11 => .v0
  | .v11, .v12 => .v7
  | .v11, .v13 => .v6
  | .v11, .v14 => .v5
  | .v11, .v15 => .v4
  | .v12, .v0 => .v12
  | .v12, .v1 => .v13
  | .v12, .v2 => .v14
  | .v12, .v3 => .v15
  | .v12, .v4 => .v8
  | .v12, .v5 => .v9
  | .v12, .v6 => .v10
  | .v12, .v7 => .v11
  | .v12, .v8 => .v4
  | .v12, .v9 => .v5
  | .v12, .v10 => .v6
  | .v12, .v11 => .v7
  | .v12, .v12 => .v0
  | .v12, .v13 => .v1
  | .v12, .v14 => .v2
  | .v12, .v15 => .v3
  | .v13, .v0 => .v13
  | .v13, .v1 => .v12
  | .v13, .v2 => .v15
  | .v13, .v3 => .v14
  | .v13, .v4 => .v9
  | .v13, .v5 => .v8
  | .v13, .v6 => .v11
  | .v13, .v7 => .v10
  | .v13, .v8 => .v5
  | .v13, .v9 => .v4
  | .v13, .v10 => .v7
  | .v13, .v11 => .v6
  | .v13, .v12 => .v1
  | .v13, .v13 => .v0
  | .v13, .v14 => .v3
  | .v13, .v15 => .v2
  | .v14, .v0 => .v14
  | .v14, .v1 => .v15
  | .v14, .v2 => .v12
  | .v14, .v3 => .v13
  | .v14, .v4 => .v10
  | .v14, .v5 => .v11
  | .v14, .v6 => .v8
  | .v14, .v7 => .v9
  | .v14, .v8 => .v6
  | .v14, .v9 => .v7
  | .v14, .v10 => .v4
  | .v14, .v11 => .v5
  | .v14, .v12 => .v2
  | .v14, .v13 => .v3
  | .v14, .v14 => .v0
  | .v14, .v15 => .v1
  | .v15, .v0 => .v15
  | .v15, .v1 => .v14
  | .v15, .v2 => .v13
  | .v15, .v3 => .v12
  | .v15, .v4 => .v11
  | .v15, .v5 => .v10
  | .v15, .v6 => .v9
  | .v15, .v7 => .v8
  | .v15, .v8 => .v7
  | .v15, .v9 => .v6
  | .v15, .v10 => .v5
  | .v15, .v11 => .v4
  | .v15, .v12 => .v3
  | .v15, .v13 => .v2
  | .v15, .v14 => .v1
  | .v15, .v15 => .v0

private def mulTable : BinarySixteen → BinarySixteen → BinarySixteen
  | .v0, .v0 => .v0
  | .v0, .v1 => .v0
  | .v0, .v2 => .v0
  | .v0, .v3 => .v0
  | .v0, .v4 => .v0
  | .v0, .v5 => .v0
  | .v0, .v6 => .v0
  | .v0, .v7 => .v0
  | .v0, .v8 => .v0
  | .v0, .v9 => .v0
  | .v0, .v10 => .v0
  | .v0, .v11 => .v0
  | .v0, .v12 => .v0
  | .v0, .v13 => .v0
  | .v0, .v14 => .v0
  | .v0, .v15 => .v0
  | .v1, .v0 => .v0
  | .v1, .v1 => .v1
  | .v1, .v2 => .v2
  | .v1, .v3 => .v3
  | .v1, .v4 => .v4
  | .v1, .v5 => .v5
  | .v1, .v6 => .v6
  | .v1, .v7 => .v7
  | .v1, .v8 => .v8
  | .v1, .v9 => .v9
  | .v1, .v10 => .v10
  | .v1, .v11 => .v11
  | .v1, .v12 => .v12
  | .v1, .v13 => .v13
  | .v1, .v14 => .v14
  | .v1, .v15 => .v15
  | .v2, .v0 => .v0
  | .v2, .v1 => .v2
  | .v2, .v2 => .v4
  | .v2, .v3 => .v6
  | .v2, .v4 => .v8
  | .v2, .v5 => .v10
  | .v2, .v6 => .v12
  | .v2, .v7 => .v14
  | .v2, .v8 => .v3
  | .v2, .v9 => .v1
  | .v2, .v10 => .v7
  | .v2, .v11 => .v5
  | .v2, .v12 => .v11
  | .v2, .v13 => .v9
  | .v2, .v14 => .v15
  | .v2, .v15 => .v13
  | .v3, .v0 => .v0
  | .v3, .v1 => .v3
  | .v3, .v2 => .v6
  | .v3, .v3 => .v5
  | .v3, .v4 => .v12
  | .v3, .v5 => .v15
  | .v3, .v6 => .v10
  | .v3, .v7 => .v9
  | .v3, .v8 => .v11
  | .v3, .v9 => .v8
  | .v3, .v10 => .v13
  | .v3, .v11 => .v14
  | .v3, .v12 => .v7
  | .v3, .v13 => .v4
  | .v3, .v14 => .v1
  | .v3, .v15 => .v2
  | .v4, .v0 => .v0
  | .v4, .v1 => .v4
  | .v4, .v2 => .v8
  | .v4, .v3 => .v12
  | .v4, .v4 => .v3
  | .v4, .v5 => .v7
  | .v4, .v6 => .v11
  | .v4, .v7 => .v15
  | .v4, .v8 => .v6
  | .v4, .v9 => .v2
  | .v4, .v10 => .v14
  | .v4, .v11 => .v10
  | .v4, .v12 => .v5
  | .v4, .v13 => .v1
  | .v4, .v14 => .v13
  | .v4, .v15 => .v9
  | .v5, .v0 => .v0
  | .v5, .v1 => .v5
  | .v5, .v2 => .v10
  | .v5, .v3 => .v15
  | .v5, .v4 => .v7
  | .v5, .v5 => .v2
  | .v5, .v6 => .v13
  | .v5, .v7 => .v8
  | .v5, .v8 => .v14
  | .v5, .v9 => .v11
  | .v5, .v10 => .v4
  | .v5, .v11 => .v1
  | .v5, .v12 => .v9
  | .v5, .v13 => .v12
  | .v5, .v14 => .v3
  | .v5, .v15 => .v6
  | .v6, .v0 => .v0
  | .v6, .v1 => .v6
  | .v6, .v2 => .v12
  | .v6, .v3 => .v10
  | .v6, .v4 => .v11
  | .v6, .v5 => .v13
  | .v6, .v6 => .v7
  | .v6, .v7 => .v1
  | .v6, .v8 => .v5
  | .v6, .v9 => .v3
  | .v6, .v10 => .v9
  | .v6, .v11 => .v15
  | .v6, .v12 => .v14
  | .v6, .v13 => .v8
  | .v6, .v14 => .v2
  | .v6, .v15 => .v4
  | .v7, .v0 => .v0
  | .v7, .v1 => .v7
  | .v7, .v2 => .v14
  | .v7, .v3 => .v9
  | .v7, .v4 => .v15
  | .v7, .v5 => .v8
  | .v7, .v6 => .v1
  | .v7, .v7 => .v6
  | .v7, .v8 => .v13
  | .v7, .v9 => .v10
  | .v7, .v10 => .v3
  | .v7, .v11 => .v4
  | .v7, .v12 => .v2
  | .v7, .v13 => .v5
  | .v7, .v14 => .v12
  | .v7, .v15 => .v11
  | .v8, .v0 => .v0
  | .v8, .v1 => .v8
  | .v8, .v2 => .v3
  | .v8, .v3 => .v11
  | .v8, .v4 => .v6
  | .v8, .v5 => .v14
  | .v8, .v6 => .v5
  | .v8, .v7 => .v13
  | .v8, .v8 => .v12
  | .v8, .v9 => .v4
  | .v8, .v10 => .v15
  | .v8, .v11 => .v7
  | .v8, .v12 => .v10
  | .v8, .v13 => .v2
  | .v8, .v14 => .v9
  | .v8, .v15 => .v1
  | .v9, .v0 => .v0
  | .v9, .v1 => .v9
  | .v9, .v2 => .v1
  | .v9, .v3 => .v8
  | .v9, .v4 => .v2
  | .v9, .v5 => .v11
  | .v9, .v6 => .v3
  | .v9, .v7 => .v10
  | .v9, .v8 => .v4
  | .v9, .v9 => .v13
  | .v9, .v10 => .v5
  | .v9, .v11 => .v12
  | .v9, .v12 => .v6
  | .v9, .v13 => .v15
  | .v9, .v14 => .v7
  | .v9, .v15 => .v14
  | .v10, .v0 => .v0
  | .v10, .v1 => .v10
  | .v10, .v2 => .v7
  | .v10, .v3 => .v13
  | .v10, .v4 => .v14
  | .v10, .v5 => .v4
  | .v10, .v6 => .v9
  | .v10, .v7 => .v3
  | .v10, .v8 => .v15
  | .v10, .v9 => .v5
  | .v10, .v10 => .v8
  | .v10, .v11 => .v2
  | .v10, .v12 => .v1
  | .v10, .v13 => .v11
  | .v10, .v14 => .v6
  | .v10, .v15 => .v12
  | .v11, .v0 => .v0
  | .v11, .v1 => .v11
  | .v11, .v2 => .v5
  | .v11, .v3 => .v14
  | .v11, .v4 => .v10
  | .v11, .v5 => .v1
  | .v11, .v6 => .v15
  | .v11, .v7 => .v4
  | .v11, .v8 => .v7
  | .v11, .v9 => .v12
  | .v11, .v10 => .v2
  | .v11, .v11 => .v9
  | .v11, .v12 => .v13
  | .v11, .v13 => .v6
  | .v11, .v14 => .v8
  | .v11, .v15 => .v3
  | .v12, .v0 => .v0
  | .v12, .v1 => .v12
  | .v12, .v2 => .v11
  | .v12, .v3 => .v7
  | .v12, .v4 => .v5
  | .v12, .v5 => .v9
  | .v12, .v6 => .v14
  | .v12, .v7 => .v2
  | .v12, .v8 => .v10
  | .v12, .v9 => .v6
  | .v12, .v10 => .v1
  | .v12, .v11 => .v13
  | .v12, .v12 => .v15
  | .v12, .v13 => .v3
  | .v12, .v14 => .v4
  | .v12, .v15 => .v8
  | .v13, .v0 => .v0
  | .v13, .v1 => .v13
  | .v13, .v2 => .v9
  | .v13, .v3 => .v4
  | .v13, .v4 => .v1
  | .v13, .v5 => .v12
  | .v13, .v6 => .v8
  | .v13, .v7 => .v5
  | .v13, .v8 => .v2
  | .v13, .v9 => .v15
  | .v13, .v10 => .v11
  | .v13, .v11 => .v6
  | .v13, .v12 => .v3
  | .v13, .v13 => .v14
  | .v13, .v14 => .v10
  | .v13, .v15 => .v7
  | .v14, .v0 => .v0
  | .v14, .v1 => .v14
  | .v14, .v2 => .v15
  | .v14, .v3 => .v1
  | .v14, .v4 => .v13
  | .v14, .v5 => .v3
  | .v14, .v6 => .v2
  | .v14, .v7 => .v12
  | .v14, .v8 => .v9
  | .v14, .v9 => .v7
  | .v14, .v10 => .v6
  | .v14, .v11 => .v8
  | .v14, .v12 => .v4
  | .v14, .v13 => .v10
  | .v14, .v14 => .v11
  | .v14, .v15 => .v5
  | .v15, .v0 => .v0
  | .v15, .v1 => .v15
  | .v15, .v2 => .v13
  | .v15, .v3 => .v2
  | .v15, .v4 => .v9
  | .v15, .v5 => .v6
  | .v15, .v6 => .v4
  | .v15, .v7 => .v11
  | .v15, .v8 => .v1
  | .v15, .v9 => .v14
  | .v15, .v10 => .v12
  | .v15, .v11 => .v3
  | .v15, .v12 => .v8
  | .v15, .v13 => .v7
  | .v15, .v14 => .v5
  | .v15, .v15 => .v10

private def invTable : BinarySixteen → BinarySixteen
  | .v0 => .v0
  | .v1 => .v1
  | .v2 => .v9
  | .v3 => .v14
  | .v4 => .v13
  | .v5 => .v11
  | .v6 => .v7
  | .v7 => .v6
  | .v8 => .v15
  | .v9 => .v2
  | .v10 => .v12
  | .v11 => .v5
  | .v12 => .v10
  | .v13 => .v4
  | .v14 => .v3
  | .v15 => .v8

local instance : Zero BinarySixteen := ⟨.v0⟩
local instance : One BinarySixteen := ⟨.v1⟩
local instance : Add BinarySixteen := ⟨addTable⟩
local instance : Mul BinarySixteen := ⟨mulTable⟩
local instance : Neg BinarySixteen := ⟨id⟩
local instance : Inv BinarySixteen := ⟨invTable⟩

instance : Field BinarySixteen := Field.ofMinimalAxioms BinarySixteen
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) ⟨.v0, .v1, by decide⟩

theorem cardinality : Fintype.card BinarySixteen = 16 := by decide +kernel
end BinarySixteen

end BealFiveThree
