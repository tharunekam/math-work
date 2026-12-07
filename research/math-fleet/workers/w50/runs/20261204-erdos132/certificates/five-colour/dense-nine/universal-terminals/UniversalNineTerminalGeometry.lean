import AllActualExclusions
import AllSixRootObstructions
import MarkedTerminalGeometry

namespace Erdos132.UniversalNineTerminals
open Erdos132.PatternRestriction Erdos132.PlanarGram Erdos132.Coverage Erdos132.Coverage.Catalogue
open Erdos132.FourNineTerminalGeometry

def board (w : Nat) : Colouring 9 5 := fun i j =>
  ⟨Erdos132.FourNineTerminals.colour w (slot i.val j.val),Nat.mod_lt _ (by decide)⟩

/-- Pass from faithfully represented squared distances to the unsigned
distances used by the two-circle theorem. The padding colours never affect
this conversion. -/
theorem radii (w : Nat) (h : Realizable (board w)) : Realizes w := by
  obtain ⟨p,x,inj,_,edges⟩ := h
  let radius (c : Nat) : ℝ := if h : c<5 then Real.sqrt (x ⟨c,h⟩) else 0
  refine ⟨p,radius,inj,?_⟩
  intro i j lt
  let c := Erdos132.FourNineTerminals.colour w (slot i.val j.val)
  have small : c<5 := Nat.mod_lt _ (by decide : 0<5)
  change dist (p i) (p j) = (if h : c<5 then Real.sqrt (x ⟨c,h⟩) else 0)
  rw [dif_pos small]
  exact (Real.sqrt_sq dist_nonneg).symm.trans (congrArg Real.sqrt (edges i j lt))

theorem exclude_circle (w : Nat) (q : Erdos132.MarkedTerminalGeometry.Chart)
    (h : Erdos132.MarkedTerminalGeometry.valid w q) : ¬Realizable (board w) :=
  fun actual => Erdos132.MarkedTerminalGeometry.impossible w q h (radii w actual)

def Compatible (n code w : Nat) (s : Fin n → Fin 9) (h : Fin 4 → Fin 5) : Prop :=
  (∀ i j, s i = s j → i = j) ∧ (∀ a b, h a=h b → a=b) ∧
  (∀ i j, i≠j → label (board w) (s i) (s j) = h (label (packed n code) i j))

instance (n code w : Nat) (s : Fin n→Fin 9) (h : Fin 4→Fin 5) :
    Decidable (Compatible n code w s h) := by unfold Compatible; infer_instance

theorem exclude_pattern {n code : Nat} (w : Nat) (s : Fin n→Fin 9) (h : Fin 4→Fin 5)
    (no : ¬Realizable (packed n code)) (check : Compatible n code w s h) :
    ¬Realizable (board w) := by
  obtain ⟨si,hi,edge⟩ := check
  let e : Embedding (packed n code) (board w) := ⟨⟨s,fun {i j} => si i j⟩,
    ⟨h,fun {a b} => hi a b⟩,edge⟩
  exact forbidden_subpattern e no

end Erdos132.UniversalNineTerminals
#print axioms Erdos132.UniversalNineTerminals.radii
#print axioms Erdos132.UniversalNineTerminals.exclude_circle
#print axioms Erdos132.UniversalNineTerminals.exclude_pattern
