import NearRows

namespace Erdos77SingleFlip

/-- A red-neighbor row can stay unchanged or lose one red label. -/
def RemoveOne {V : Type*} [DecidableEq V] (P Q : Finset V) : Prop :=
  Q = P ∨ ∃ v ∈ P, Q = P.erase v

/-- A row at Hamming distance at most one. -/
def OneFlip {V : Type*} [DecidableEq V] (P Q : Finset V) : Prop :=
  RemoveOne P Q ∨ ∃ v ∉ P, Q = insert v P

/-- A feasible row with one addition can be replaced by the original
feasible row for any downward-closed test of common red neighbors. -/
theorem shrink_oneFlip {V : Type*} [DecidableEq V]
    (F : Finset V → Prop) (P Q : Finset V)
    (hFP : F P) (hFQ : F Q) (h : OneFlip P Q) :
    ∃ A, RemoveOne P A ∧ F A ∧ A ⊆ Q := by
  rcases h with h | ⟨v, _, h⟩
  · exact ⟨Q, h, hFQ, fun _ hv => hv⟩
  · subst Q
    exact ⟨P, Or.inl rfl, hFP, fun _ hv => Finset.mem_insert.mpr (Or.inr hv)⟩

/-- Exact one-sided reduction for a feasible pair of single-flip rows.
Safe tests the common red neighbors (e.g. absence of a (k-2)-clique).
No monotonicity of feasibility itself is assumed. -/
theorem pair_safe_iff_removeOne {V : Type*} [DecidableEq V]
    (F Safe : Finset V → Prop) (P : Finset V) (hFP : F P)
    (hmono : ∀ {S T : Finset V}, S ⊆ T → Safe T → Safe S) :
    (∃ A B, OneFlip P A ∧ F A ∧ OneFlip P B ∧ F B ∧ Safe (A ∩ B)) ↔
    (∃ A B, RemoveOne P A ∧ F A ∧ RemoveOne P B ∧ F B ∧ Safe (A ∩ B)) := by
  constructor
  · rintro ⟨A,B,hA,hFA,hB,hFB,hSafe⟩
    obtain ⟨A',hA',hFA',hAA⟩ := shrink_oneFlip F P A hFP hFA hA
    obtain ⟨B',hB',hFB',hBB⟩ := shrink_oneFlip F P B hFP hFB hB
    refine ⟨A',B',hA',hFA',hB',hFB',hmono ?_ hSafe⟩
    intro v hv
    exact Finset.mem_inter.mpr
      ⟨hAA (Finset.mem_inter.mp hv).1,hBB (Finset.mem_inter.mp hv).2⟩
  · rintro ⟨A,B,hA,hFA,hB,hFB,hSafe⟩
    exact ⟨A,B,Or.inl hA,hFA,Or.inl hB,hFB,hSafe⟩

#print axioms shrink_oneFlip
#print axioms pair_safe_iff_removeOne

end Erdos77SingleFlip
