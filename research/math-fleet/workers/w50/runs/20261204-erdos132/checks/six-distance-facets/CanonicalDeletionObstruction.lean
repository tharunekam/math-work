import DeletionAverages
import DeletionMeanTransfer

namespace Erdos132.SixColourFacets

open Finset
open OMA.S_erdos_132 (pairMultiplicity)
open Erdos132.ScarceColourCover (Plane)

private theorem bracket_of_deletions (A : Finset Plane) (ne : A.Nonempty) (d : ℝ)
    (available : List Nat)
    (covers : ∀ v ∈ A, pairMultiplicity (A.erase v) d ∈ available) :
    brackets A.card ((A.card-2)*pairMultiplicity A d) available = true := by
  obtain ⟨⟨v,hv,small⟩,⟨w,hw,large⟩⟩ := deletion_mean_witnesses A ne d
  have lo : available.any (fun x => decide (A.card*x ≤ (A.card-2)*pairMultiplicity A d)) = true :=
    List.any_eq_true.mpr ⟨_,covers v hv,by simpa using small⟩
  have hi : available.any (fun x => decide ((A.card-2)*pairMultiplicity A d ≤ A.card*x)) = true :=
    List.any_eq_true.mpr ⟨_,covers w hw,by simpa using large⟩
  simp [brackets,lo,hi]

/-- The projected lower-catalogue frequencies are the remaining geometric
hypothesis. The one-rare thirteen-point numerical obstruction is unconditional
once these memberships have been supplied. -/
theorem exclude_thirteen_projected_deletions (A : Finset Plane) (size : A.card = 13)
    (d : ℝ) (q : Fin 7) (r : Fin 14) (five : 5 ≤ q.val) (pos : 1 ≤ r.val)
    (freq : pairMultiplicity A d = r.val)
    (covers : ∀ v ∈ A, pairMultiplicity (A.erase v) d ∈ candidates13 q.val r.val) : False := by
  have ne : A.Nonempty := card_pos.mp (by omega)
  have accepts := bracket_of_deletions A ne d _ covers
  rw [size,freq] at accepts
  have rejects := no_thirteen_one_rare_average q r five pos
  change brackets 13 (11*r.val) (candidates13 q.val r.val) = true at accepts
  simp [rejects] at accepts

/-- Canonical fourteen-site contradiction from the possible joint projections
of the rare colour and a largest colour in every thirteen-point deletion. -/
theorem exclude_fourteen_projected_deletions (A : Finset Plane) (size : A.card = 14)
    (d high : ℝ) (r : Fin 15) (m : Fin 32)
    (pos : 1 ≤ r.val) (common : 15 ≤ m.val) (budget : r.val + m.val + 60 ≤ 91)
    (rareFreq : pairMultiplicity A d = r.val) (highFreq : pairMultiplicity A high = m.val)
    (covers : ∀ v ∈ A, (pairMultiplicity (A.erase v) d, pairMultiplicity (A.erase v) high)
      ∈ candidates14 r.val m.val) : False := by
  have ne : A.Nonempty := card_pos.mp (by omega)
  let pairs := candidates14 r.val m.val
  have low := bracket_of_deletions A ne d (pairs.map Prod.fst)
    (fun v hv => List.mem_map.mpr ⟨_, covers v hv, rfl⟩)
  have large := bracket_of_deletions A ne high (pairs.map Prod.snd)
    (fun v hv => List.mem_map.mpr ⟨_, covers v hv, rfl⟩)
  rw [size,rareFreq] at low
  rw [size,highFreq] at large
  have rejected := no_fourteen_one_rare_averages r m pos common budget
  change (brackets 14 (12*r.val) (pairs.map Prod.fst) &&
    brackets 14 (12*m.val) (pairs.map Prod.snd)) = false at rejected
  change brackets 14 (12*r.val) (pairs.map Prod.fst) = true at low
  change brackets 14 (12*m.val) (pairs.map Prod.snd) = true at large
  simp [low,large] at rejected

end Erdos132.SixColourFacets

#print axioms Erdos132.SixColourFacets.exclude_thirteen_projected_deletions
#print axioms Erdos132.SixColourFacets.exclude_fourteen_projected_deletions
