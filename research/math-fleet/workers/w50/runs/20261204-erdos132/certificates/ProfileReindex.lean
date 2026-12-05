module
public import TriangleOutcomes
public section

namespace Erdos132.Coverage.ProfileReindex

open Erdos132.Coverage.TriangleJoin

@[expose] def old (i : Fin 6) : Fin 9 := i.castSucc.castSucc.castSucc

def profile (g : Fin 9 → Fin 9 → Fin 4) (v : Fin 9) : Profile :=
  ⟨encodeRow 6 (fun i => g (old i) v), encodeRow_lt 6 _⟩

def triple (g : Fin 9 → Fin 9 → Fin 4) : Triple :=
  ⟨profile g 6, profile g 7, profile g 8, g 6 7, g 6 8, g 7 8⟩

@[expose] def full (parent : Nat) (t : Triple) : Fin 9 → Fin 9 → Fin 4 :=
  ProfileGraph.graph (t := 3) (by decide) parent id (TriangleOutcomes.incoming t) (TriangleOutcomes.cross t)

set_option maxRecDepth 4096

private theorem nine_cases : ∀ i : Fin 9, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by decide

/-- The three profile words encode all eighteen incidences with the old
sites. Together with their three mutual edges they reconstruct the full
colouring on every off-diagonal position. -/
theorem upper (parent : Nat) (g : Fin 9 → Fin 9 → Fin 4)
    (base : ∀ a b : Fin 6, a < b → g (old a) (old b) = packed 6 parent a b)
    (i j : Fin 9) (h : i < j) : full parent (triple g) i j = g i j := by
  rcases nine_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases nine_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd h (by decide)
  · exact (base 0 1 (by decide)).symm
  · exact (base 0 2 (by decide)).symm
  · exact (base 0 3 (by decide)).symm
  · exact (base 0 4 (by decide)).symm
  · exact (base 0 5 (by decide)).symm
  · exact digit_encodeRow 6 (fun a => g (old a) 6) (0 : Fin 6)
  · exact digit_encodeRow 6 (fun a => g (old a) 7) (0 : Fin 6)
  · exact digit_encodeRow 6 (fun a => g (old a) 8) (0 : Fin 6)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact (base 1 2 (by decide)).symm
  · exact (base 1 3 (by decide)).symm
  · exact (base 1 4 (by decide)).symm
  · exact (base 1 5 (by decide)).symm
  · exact digit_encodeRow 6 (fun a => g (old a) 6) (1 : Fin 6)
  · exact digit_encodeRow 6 (fun a => g (old a) 7) (1 : Fin 6)
  · exact digit_encodeRow 6 (fun a => g (old a) 8) (1 : Fin 6)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact (base 2 3 (by decide)).symm
  · exact (base 2 4 (by decide)).symm
  · exact (base 2 5 (by decide)).symm
  · exact digit_encodeRow 6 (fun a => g (old a) 6) (2 : Fin 6)
  · exact digit_encodeRow 6 (fun a => g (old a) 7) (2 : Fin 6)
  · exact digit_encodeRow 6 (fun a => g (old a) 8) (2 : Fin 6)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact (base 3 4 (by decide)).symm
  · exact (base 3 5 (by decide)).symm
  · exact digit_encodeRow 6 (fun a => g (old a) 6) (3 : Fin 6)
  · exact digit_encodeRow 6 (fun a => g (old a) 7) (3 : Fin 6)
  · exact digit_encodeRow 6 (fun a => g (old a) 8) (3 : Fin 6)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact (base 4 5 (by decide)).symm
  · exact digit_encodeRow 6 (fun a => g (old a) 6) (4 : Fin 6)
  · exact digit_encodeRow 6 (fun a => g (old a) 7) (4 : Fin 6)
  · exact digit_encodeRow 6 (fun a => g (old a) 8) (4 : Fin 6)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact digit_encodeRow 6 (fun a => g (old a) 6) (5 : Fin 6)
  · exact digit_encodeRow 6 (fun a => g (old a) 7) (5 : Fin 6)
  · exact digit_encodeRow 6 (fun a => g (old a) 8) (5 : Fin 6)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem symmetric (parent : Nat) (t : Triple) (i j : Fin 9) :
    full parent t i j = full parent t j i := by
  unfold full ProfileGraph.graph
  rw [Nat.min_comm i.val j.val, Nat.max_comm i.val j.val]

end Erdos132.Coverage.ProfileReindex

#print axioms Erdos132.Coverage.ProfileReindex.upper
#print axioms Erdos132.Coverage.ProfileReindex.symmetric
