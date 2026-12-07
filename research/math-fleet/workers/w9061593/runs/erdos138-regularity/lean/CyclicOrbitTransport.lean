import OrbitTransportAlgebra

namespace E138Regularity.Higher

open Lean.Grind

private theorem cyclic_translation_perm (n : Nat) [NeZero n] (q : Fin n) :
    ((List.finRange n).map (fun x => x+q)).Perm (List.finRange n) := by
  have inj : ∀ a b : Fin n, a ≠ b → a+q ≠ b+q := by
    intro a b h e
    apply h
    calc a = (a+q)-q := by grind
         _ = (b+q)-q := congrArg (fun z => z-q) e
         _ = b := by grind
  have unique : ((List.finRange n).map (fun x => x+q)).Nodup :=
    (List.nodup_finRange n).map _ inj
  apply (List.perm_ext_iff_of_nodup unique (List.nodup_finRange n)).mpr
  intro v
  refine ⟨fun _ => List.mem_finRange _, fun _ => ?_⟩
  refine List.mem_map.mpr ⟨v-q,List.mem_finRange _,?_⟩
  grind

/-- The orbit globalization identity on every finite cyclic group, with
every offset and every row multiplier retained. This includes composite
orders and multiple visits by the chosen offsets. -/
theorem cyclic_weighted_orbit_transport {n : Nat} [NeZero n]
    {R : Type} [CommSemiring R] (js : List Nat) (offset : Nat → Fin n)
    (F w : Fin n → R) (phase : Fin n → Nat → R) :
    orbitTotal ((List.finRange n).map (fun x => F x * orbitTotal
      (js.map (fun j => w (x-offset j) * phase (x-offset j) j)))) =
    orbitTotal ((List.finRange n).map (fun a => w a * orbitTotal
      (js.map (fun j => F (a+offset j) * phase a j)))) := by
  exact weighted_orbit_transport (List.finRange n) js
    (fun j x => x+offset j) (fun j x => x-offset j)
    (fun j => cyclic_translation_perm n (offset j))
    (fun j a => by grind) F w phase

end E138Regularity.Higher
