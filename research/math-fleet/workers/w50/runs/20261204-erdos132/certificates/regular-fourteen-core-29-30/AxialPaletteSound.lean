import AxialPaletteCore
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos132.AxialPalette

theorem accepted_sound (adj : Nat → Nat → Bool) (w : Witness) (V : List Nat) (k : Nat)
    (checked : accepted adj w V k=true) (S : Finset Nat)
    (subset : ∀ i∈S, i∈V)
    (clique : ∀ i∈S, ∀ j∈S, i≠j → adj i j=true) : S.card≤k := by
  classical
  induction w generalizing S V k with
  | paint colors =>
    obtain ⟨bounds,proper⟩ := Bool.and_eq_true_iff.mp checked
    have into : S.image (hue colors) ⊆ Finset.range k := by
      intro c hc
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_range.mpr (of_decide_eq_true ((List.all_eq_true.mp bounds) i (subset i hi)))
    have injective : Set.InjOn (hue colors) (↑S : Set Nat) := by
      intro i hi j hj same
      by_contra ne
      have rowOK := (List.all_eq_true.mp proper) i (subset i hi)
      have cellOK := of_decide_eq_true ((List.all_eq_true.mp rowOK) j (subset j hj))
      rcases cellOK with e|off|diff
      · exact ne e
      · have yes := clique i hi j hj ne
        simp [yes] at off
      · exact diff same
    have h := Finset.card_le_card into
    rwa [Finset.card_image_of_injOn injective, Finset.card_range] at h
  | split pin absent present ihAbsent ihPresent =>
    obtain ⟨positive,rest⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨without,withPin⟩ := Bool.and_eq_true_iff.mp rest
    have kpos : 0<k := of_decide_eq_true positive
    by_cases hp : pin∈S
    · have smaller := ihPresent (V:=V.filter fun i => decide (i≠pin) && adj pin i)
        (k:=k-1) withPin (S:=S.erase pin) (by
          intro i hi
          obtain ⟨ne,inside⟩ := Finset.mem_erase.mp hi
          exact List.mem_filter.mpr ⟨subset i inside,
            Bool.and_eq_true_iff.mpr ⟨decide_eq_true ne,clique pin hp i inside (Ne.symm ne)⟩⟩)
        (by
          intro i hi j hj ne
          exact clique i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) ne)
      have balance := Finset.card_erase_add_one hp
      omega
    · apply ihAbsent (V:=V.filter fun i => decide (i≠pin)) (k:=k) without (S:=S) _ clique
      intro i hi
      exact List.mem_filter.mpr ⟨subset i hi, decide_eq_true (fun e => hp (e ▸ hi))⟩

theorem trial_bound (m : Model) (row : List Nat) (M : Matrix) (K : Nat) (trials : List Trial)
    (ok : trialsPass m row M K trials=true) (t : Trial) (ht : t∈trials)
    (S : Finset Nat) (indices : ∀ i∈S, i < M.size)
    (allowed : ∀ i∈S, ∀ j∈S, i≠j → edge m.old row t.extra M i j=true) : S.card ≤ K :=
  accepted_sound _ t.witness _ _ ((List.all_eq_true.mp ok) t ht) S
    (fun i hi => List.mem_range.mpr (indices i hi)) allowed

#print axioms accepted_sound
#print axioms trial_bound

end Erdos132.AxialPalette
