import SavageReflection

open OMA.S_mo_455291

namespace SavageGoProof

theorem sourceTarget_of_six {w h : ℕ} (hw : 0 < w) (hh : 0 < h)
    (states : Fin 6 → Position w h) (moves : Fin 6 → Stones w h)
    (hreach : Relation.ReflTransGen step (start w h) (states 1))
    (hplays : ∀ i, plays (states i) (moves i))
    (hafter : ∀ i, afterMove (states i) (moves i) = states (i+1))
    (hcap : (captured (states 1) (moves 1)).Nonempty) : SourceTarget := by
  refine ⟨w, h, hw, hh, states 1, hreach, moves 1, hplays 1, hcap, ?_⟩
  rw [hafter 1]
  have one (i : Fin 6) : step (states i) (states (i+1)) :=
    ⟨moves i, hplays i, hafter i⟩
  exact ((((Relation.ReflTransGen.single (one 2)).tail (one 3)).tail (one 4)).tail
    (one 5)).tail (one 0)

end SavageGoProof
