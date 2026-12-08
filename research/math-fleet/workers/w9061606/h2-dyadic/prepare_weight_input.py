"""Extract the already-checked W96 finite energy estimate for a native H2 replay."""
from hashlib import sha256
from pathlib import Path
import sys

candidate = Path(sys.argv[1]).read_bytes()
assert sha256(candidate).hexdigest() == "c19239dad954f005c0fcd7de814af62475f8909b0801e26a06ddc6978526e193"
source = candidate.decode()
body = source[source.index("-- Proof of Erdos1191."):source.index("end W96PeakEndpointUpper") + len("end W96PeakEndpointUpper")]
imports = """module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Group.Action.Defs

@[expose] public section
variable {α : Type*} [AddCommMonoid α]
def IsSidon (A : Set α) : Prop := ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
  i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

"""
target = Path(sys.argv[2])
target.write_text(imports + body + "\nend W96RegularEndpoint\n\n#print axioms W96RegularEndpoint.W96PeakEndpointUpper.mark_weight_square\n")
print(sha256(target.read_bytes()).hexdigest())
