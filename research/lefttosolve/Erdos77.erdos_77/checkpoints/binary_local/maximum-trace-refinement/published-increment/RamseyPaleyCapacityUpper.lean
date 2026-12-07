import RamseyPaleyCapacity

namespace Erdos77PaleyCapacity

open Finset Erdos77PaleyBase

/-- Multiplicity-two cover of all twelve outsiders on the five-vertex core. -/
def charged (i : Fin 9) : Fin 10 :=
  ([1,2,2,3,4,6,7,7,9] : List (Fin 10))[i.val]!

theorem charged_cover (v : ℕ) (hv : v ∈ outside.toFinset) :
    2 ≤ (univ.filter (fun i : Fin 9 => v ∈ oldFiber (charged i))).card := by
  have allRows : outside.all (fun x => decide (2 ≤
      (univ.filter (fun i : Fin 9 => x ∈ oldFiber (charged i))).card)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp allRows v (by simpa only [List.mem_toFinset] using hv))

/-- Upper bound in the same set representation as the constructive lower
bound. Every point of a possibly correlated subset is counted at least 2^s
times by nine charged choices in each coordinate. -/
theorem capped_outsider_words_upper {s K : ℕ} (S : Finset (Fin s → ℕ))
    (sub : S ⊆ Fintype.piFinset (fun _ : Fin s => outside.toFinset))
    (cap : ∀ I : Fin s → Fin 10, (S ∩ oldBlock I).card ≤ K) :
    2^s * S.card ≤ 9^s*K := by
  classical
  let hit (w : Fin s → ℕ) (J : Fin s → Fin 9) := w ∈ oldBlock (fun j => charged (J j))
  have fiber (w : Fin s → ℕ) : (univ.filter (hit w)) =
      Fintype.piFinset (fun j => univ.filter (fun i : Fin 9 => w j ∈ oldFiber (charged i))) := by
    ext J
    simp [hit, oldBlock, Fintype.mem_piFinset]
  have many (w) (hw : w ∈ S) : 2^s ≤ (univ.filter (hit w)).card := by
    rw [fiber, Fintype.card_piFinset]
    calc
      _ = ∏ _j : Fin s, (2 : ℕ) := by simp
      _ ≤ _ := prod_le_prod' (fun j _ => charged_cover (w j) (Fintype.mem_piFinset.mp (sub hw) j))
  have few (J : Fin s → Fin 9) : (S.filter (fun w => hit w J)).card ≤ K := by
    have same : S.filter (fun w => hit w J) = S ∩ oldBlock (fun j => charged (J j)) := by
      ext w
      simp [hit]
    rw [same]
    exact cap _
  calc
    _ = ∑ _w ∈ S, 2^s := by simp [Nat.mul_comm]
    _ ≤ ∑ w ∈ S, (univ.filter (hit w)).card := sum_le_sum many
    _ = ∑ J : Fin s → Fin 9, (S.filter (fun w => hit w J)).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := univ) hit
    _ ≤ ∑ _J : Fin s → Fin 9, K := sum_le_sum (fun J _ => few J)
    _ = _ := by simp

end Erdos77PaleyCapacity

#print axioms Erdos77PaleyCapacity.charged_cover
#print axioms Erdos77PaleyCapacity.capped_outsider_words_upper
