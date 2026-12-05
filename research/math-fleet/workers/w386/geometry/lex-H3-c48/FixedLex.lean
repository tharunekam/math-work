import LexModel
import PhysicalAtoms
namespace W386FixedLex
open W386Resolution W386Geometry W386LexClauses W386Symmetry W386LexModel W40Coloring W40Rules
abbrev Triple := Fin 16 × Fin 16 × Fin 16
structure Slot where
  n : Nat
  a : Nat
  b : Nat
  t : Nat
deriving Inhabited
def ps : List Triple := [(6,7,9),(6,7,8),(4,7,8),(5,7,8),(5,6,9),(4,6,9),(3,7,8),(2,7,8)]
def slots : Array Slot := #[⟨0,441,448,2⟩,⟨1,440,476,2⟩,⟨2,359,478,0⟩,⟨2,359,478,1⟩,⟨2,359,478,2⟩,⟨3,404,477,0⟩,⟨3,404,477,1⟩,⟨3,404,477,2⟩,⟨4,397,455,0⟩,⟨4,397,455,1⟩,⟨4,397,455,2⟩,⟨5,352,456,0⟩,⟨5,352,456,1⟩,⟨5,352,456,2⟩,⟨6,304,479,0⟩,⟨6,304,479,1⟩,⟨6,304,479,2⟩,⟨7,238,480,0⟩]
def slot (i : Nat) := slots.getD i default
def atTriple (s : Slot) := ps[s.n]?.getD (0,0,0)
def ls (i : Nat) := let s := slot i; row s.n s.a s.b s.t
def shape (i : Nat) :=
  let s := slot i
  let q := atTriple s
  decide (ps[s.n]? = some q ∧ s.a < 1040 ∧ s.b < 1040 ∧
    W386Physical.atom s.a = .inl q ∧ W386Physical.atom s.b = .inl (mirrored q))
theorem allShape : ((List.range 18).all shape) = true := by decide +kernel
noncomputable def assign (k : Coloring) := model (W386Physical.primitive k)
  (readings k ps) (readings (reflect k) ps)
theorem agree (k : Coloring) (j : Nat) (hj : j<1040) :
    assign k j ↔ W386Physical.primitive k j = true := by simp [assign,model,hj]
theorem sat_row {k : Coloring} (hc : LexOK (readings k ps) (readings (reflect k) ps) = true)
    (i : Nat) (hi : i<18) : Sat (assign k) (maskOf (ls i)) := by
  obtain ⟨entry,smallA,smallB,colorA,colorB⟩ := of_decide_eq_true
    (List.all_eq_true.mp allShape i (List.mem_range.mpr hi))
  exact lexical W386Physical.atom k ps hc _ _ _ _ _ entry smallA smallB colorA colorB
theorem canonical {h : Coloring} (he : ChildCounterexample true h) :
    ∃ k : Coloring, ChildCounterexample true k ∧
      (∀ j, j<1040 → (assign k j ↔ W386Physical.primitive k j=true)) ∧
      ∀ i, i<18 → Sat (assign k) (maskOf (ls i)) := by
  obtain ⟨k,child,hlex⟩ := child_representative _ ps he
  exact ⟨k,child,agree k,sat_row hlex⟩
end W386FixedLex
#print axioms W386FixedLex.canonical
