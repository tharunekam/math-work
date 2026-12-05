import Init

namespace Erdos77PaleyInteraction

/- Masks use the interface pair identifiers listed above each pair of theorems.
The minimum mask hits every required rectangle, contains no forbidden rectangle,
and is cheaper than every different hitting mask for the same orientation. -/

def hits (s : Nat) (clauses : List Nat) : Bool :=
  clauses.all fun c => (s &&& c) != 0

def safe (s : Nat) (clauses : List Nat) : Bool :=
  clauses.all fun c => (s &&& c) != c

def cost (s : Nat) (weights : List Nat) : Nat :=
  match weights with
  | [] => 0
  | w :: ws => (if s % 2 = 1 then w else 0) + cost (s / 2) ws

def rowCost (u v f g : Nat) := u + v + f * g

/-- Pair identifiers in increasing bit order: 2, 4, 5, 10, 24, 26, 27, 32, 112, 114, 115, 120. -/
def rawWeights : List Nat :=
  [rowCost 1 1 2 23, rowCost 1 1 2 7, rowCost 1 8 2 1, rowCost 1 46 2 1, rowCost 1 1 4 23, rowCost 1 1 4 7, rowCost 1 8 4 1, rowCost 1 46 4 1, rowCost 23 1 1 23, rowCost 23 1 1 7, rowCost 23 8 1 1, rowCost 23 46 1 1]

def raw0Required : List Nat := [9, 13, 144, 208, 544, 1088, 1280, 1360, 2448, 2720, 3264, 3328]
def raw0Forbidden : List Nat := [16, 17, 34, 48, 51, 96, 102, 136, 257, 771, 1536, 1542]

theorem raw0_minimum :
    hits 1185 raw0Required = true ∧ safe 1185 raw0Forbidden = true ∧
    cost 1185 rawWeights = 161 ∧
    ∀ s : Fin 4096, hits s.val raw0Required = true →
      s.val ≠ 1185 → 161 < cost s.val rawWeights := by
  decide +kernel

#print axioms raw0_minimum

def raw1Required : List Nat := [16, 17, 34, 48, 51, 96, 102, 136, 257, 771, 1536, 1542]
def raw1Forbidden : List Nat := [9, 13, 144, 208, 544, 1088, 1280, 1360, 2448, 2720, 3264, 3328]

theorem raw1_minimum :
    hits 858 raw1Required = true ∧ safe 858 raw1Forbidden = true ∧
    cost 858 rawWeights = 250 ∧
    ∀ s : Fin 4096, hits s.val raw1Required = true →
      s.val ≠ 858 → 250 < cost s.val rawWeights := by
  decide +kernel

#print axioms raw1_minimum

/-- Pair identifiers in increasing bit order: 2, 10, 24, 26, 27, 32, 112, 114, 115. -/
def coreWeights : List Nat :=
  [rowCost 1 1 2 23, rowCost 1 46 2 1, rowCost 1 1 4 23, rowCost 1 1 4 7, rowCost 1 8 4 1, rowCost 1 46 4 1, rowCost 23 1 1 23, rowCost 23 1 1 7, rowCost 23 8 1 1]

def core0Required : List Nat := [3, 36, 136, 272, 320]
def core0Forbidden : List Nat := [4, 24, 34, 65, 384]

theorem core0_minimum :
    hits 297 core0Required = true ∧ safe 297 core0Forbidden = true ∧
    cost 297 coreWeights = 161 ∧
    ∀ s : Fin 512, hits s.val core0Required = true →
      s.val ≠ 297 → 161 < cost s.val coreWeights := by
  decide +kernel

#print axioms core0_minimum

def core1Required : List Nat := [4, 24, 34, 65, 384]
def core1Forbidden : List Nat := [3, 36, 136, 272, 320]

theorem core1_minimum :
    hits 214 core1Required = true ∧ safe 214 core1Forbidden = true ∧
    cost 214 coreWeights = 234 ∧
    ∀ s : Fin 512, hits s.val core1Required = true →
      s.val ≠ 214 → 234 < cost s.val coreWeights := by
  decide +kernel

#print axioms core1_minimum

end Erdos77PaleyInteraction
