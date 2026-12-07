import FiveSignedBank
import SixPaletteCompletion

namespace Erdos132.FiveSixSeed
open Erdos132.PatternRestriction (Realizable restrict_realization)
open Erdos132.SixHereditary (Padded full_to_active)
open Erdos132.ReflectedPattern (colour excludes_realization)

private theorem signed_denied (s : Signed) (ok : s.valid=true)
    (b : 0<s.key.1 ∧ s.key.1≤6) : ¬Realizable (Padded 5 s.key b) := by
  intro live
  letI : NeZero s.palette := ⟨b.1.ne'⟩
  have small := restrict_realization (full_to_active 5 s.key b) live
  obtain ⟨p,x,hp,hx,edges⟩ := small
  have tests := (Bool.and_eq_true.mp ok)
  have identity := (Bool.and_eq_true.mp tests.1).2
  apply excludes_realization (show s.palette ≤ 8 from le_trans b.2 (by decide))
    s.certificate identity p hp x hx edges
  intro c
  have h := List.all_eq_true.mp tests.2 c.val (List.mem_range.mpr c.isLt)
  obtain ⟨i,hi,jtest⟩ := List.any_eq_true.mp h
  obtain ⟨j,hj,last⟩ := List.any_eq_true.mp jtest
  obtain ⟨lt,edge_eq⟩ := of_decide_eq_true last
  exact ⟨⟨i,List.mem_range.mp hi⟩,⟨j,List.mem_range.mp hj⟩,lt,Fin.ext edge_eq⟩

theorem denied (k : Key) (mem : k∈negativeKeys.toList) (b : 0<k.1 ∧ k.1≤6) :
    ¬Realizable (Padded 5 k b) := by
  rw [←negative_binding] at mem
  have mapped : k ∈ signed.map Signed.key := by simpa using mem
  obtain ⟨s,hs,hk⟩ := List.mem_map.mp mapped
  subst k
  exact signed_denied s (List.all_eq_true.mp all_signed s hs) b
end Erdos132.FiveSixSeed
#print axioms Erdos132.FiveSixSeed.denied
