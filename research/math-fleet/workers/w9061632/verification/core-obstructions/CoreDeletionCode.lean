module
public import CoreWitnessSound

@[expose] public section
namespace E19Obstruction

/-- Base-five digits give the colors, starting with the first mask. -/
def replay : List Nat → Nat → (Fin 5 → Nat) → Bool
  | [], _, _ => true
  | m :: tail, word, used =>
    let c : Fin 5 := ⟨word % 5,Nat.mod_lt _ (by decide)⟩
    (m &&& used c == 0) && replay tail (word/5) (addLine used c m)

theorem search_of_replay (rows : List Nat) (word : Nat) (used : Fin 5 → Nat)
    (ok : replay rows word used = true) : search rows used = true := by
  induction rows generalizing word used with
  | nil => rfl
  | cons m rest ih =>
    let c : Fin 5 := ⟨word % 5,Nat.mod_lt _ (by decide)⟩
    obtain ⟨localFree,remaining⟩ := Bool.and_eq_true_iff.mp ok
    apply List.any_eq_true.mpr
    exact ⟨c,List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨localFree,ih _ _ remaining⟩⟩

#print axioms search_of_replay
end E19Obstruction
