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
def ps : List Triple := [(0,1,2),(1,2,3),(2,3,4),(1,2,4),(4,7,8),(3,4,5),(5,7,8),(5,6,9),(2,3,5),(4,5,7),(4,5,6),(1,2,5),(4,6,9)]
def slots : Array Slot := #[⟨0,0,559,0⟩,⟨0,0,559,1⟩,⟨0,0,559,2⟩,⟨1,105,556,0⟩,⟨1,105,556,1⟩,⟨1,105,556,2⟩,⟨2,196,550,1⟩,⟨3,106,553,0⟩,⟨3,106,553,1⟩,⟨3,106,553,2⟩,⟨4,359,478,0⟩,⟨4,359,478,1⟩,⟨4,359,478,2⟩,⟨5,274,540,0⟩,⟨5,274,540,1⟩,⟨5,274,540,2⟩,⟨6,404,477,0⟩,⟨6,404,477,1⟩,⟨6,404,477,2⟩,⟨7,397,455,0⟩,⟨7,397,455,1⟩,⟨7,397,455,2⟩,⟨8,197,544,0⟩,⟨8,197,544,1⟩,⟨8,197,544,2⟩,⟨9,341,510,0⟩,⟨9,341,510,1⟩,⟨9,341,510,2⟩,⟨10,340,525,1⟩,⟨10,340,525,2⟩,⟨11,107,547,0⟩,⟨11,107,547,1⟩,⟨11,107,547,2⟩,⟨12,352,456,0⟩]
def slot (i : Nat) := slots.getD i default
def atTriple (s : Slot) := ps[s.n]?.getD (0,0,0)
def ls (i : Nat) := let s := slot i; row s.n s.a s.b s.t
def shape (i : Nat) :=
  let s := slot i
  let q := atTriple s
  decide (ps[s.n]? = some q ∧ s.a < 1040 ∧ s.b < 1040 ∧
    W386Physical.atom s.a = .inl q ∧ W386Physical.atom s.b = .inl (mirrored q))
theorem allShape : ((List.range 34).all shape) = true := by decide +kernel
noncomputable def assign (k : Coloring) := model (W386Physical.primitive k)
  (readings k ps) (readings (reflect k) ps)
theorem agree (k : Coloring) (j : Nat) (hj : j<1040) :
    assign k j ↔ W386Physical.primitive k j = true := by simp [assign,model,hj]
theorem sat_row {k : Coloring} (hc : LexOK (readings k ps) (readings (reflect k) ps) = true)
    (i : Nat) (hi : i<34) : Sat (assign k) (maskOf (ls i)) := by
  obtain ⟨entry,smallA,smallB,colorA,colorB⟩ := of_decide_eq_true
    (List.all_eq_true.mp allShape i (List.mem_range.mpr hi))
  exact lexical W386Physical.atom k ps hc _ _ _ _ _ entry smallA smallB colorA colorB
theorem canonical {h : Coloring} (he : ChildCounterexample false h) :
    ∃ k : Coloring, ChildCounterexample false k ∧
      (∀ j, j<1040 → (assign k j ↔ W386Physical.primitive k j=true)) ∧
      ∀ i, i<34 → Sat (assign k) (maskOf (ls i)) := by
  obtain ⟨k,child,hlex⟩ := child_representative _ ps he
  exact ⟨k,child,agree k,sat_row hlex⟩
end W386FixedLex
#print axioms W386FixedLex.canonical
