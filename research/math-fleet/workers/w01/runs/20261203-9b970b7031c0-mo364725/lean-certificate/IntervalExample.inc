namespace W01MO364725.IntervalExample

open OMA.S_mo_364725

def interval : Finset (Faces 2) := {{0}, {1}, {0, 1}}

def edgeColumn (t s : Faces 2) : ℤ :=
  if t = {1} ∧ s = {0, 1} then 1 else 0

def baseColumn (t s : Faces 2) : ℤ :=
  if t = ∅ ∧ s = {0} then 1 else 0

def K (i : Fin 2) (t s : Faces 2) : ℤ :=
  if i = 0 then edgeColumn t s else 0

def L (i : Fin 2) (t s : Faces 2) : ℤ :=
  if i = 0 then baseColumn t s else edgeColumn t s

theorem interval_acyclic : Acyclic interval := by
  apply acyclic_of_certificate (n := 1) K L
  · decide +kernel
  · decide +kernel
  · decide +kernel

def disconnected : Finset (Faces 2) := {{0}, {1}}

def cycle (s : Faces 2) : ℤ :=
  if s = {1} then 1 else if s = {0} then -1 else 0

def row (s : Faces 2) : ℤ := if s = {1} then 1 else 0

theorem disconnected_not_acyclic : ¬ Acyclic disconnected := by
  apply not_acyclic_of_divisibility (p := 0) 2 cycle row
  · unfold IsChain
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end W01MO364725.IntervalExample

#print axioms W01MO364725.IntervalExample.interval_acyclic

#print axioms W01MO364725.IntervalExample.disconnected_not_acyclic
