import SpreadingRoutes
import ContactRoutes
import SpineDetours

namespace W07Niko

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v : V}

/-- Every two weighted spokes give ordinary and wrap gap inequalities on the
longest spine. A change in spoke type contributes the interior of the pivot arm. -/
theorem spoke_pair_gap {P : G.Walk u v} (hP : P.IsPath)
    (hmax : ∀ {x y : V} (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (S : Spreading G (fun i : Fin (P.length+1) => P.getVert i.val))
    {i j k : Fin (P.length+1)} (ha : (S.leg i).path.length ≠ 0) (hjk : j < k)
    {s t : Bool} (J : S.Spoke i j s) (K : S.Spoke i k t)
    {a b : ℕ} (hJ : a ≤ J.route.length) (hK : b ≤ K.route.length) :
    let d := a+b+(if s=t then 0 else (S.leg i).path.length-1)
    j.val+d ≤ k.val ∧ k.val+d ≤ j.val+(P.length+1) := by
  obtain ⟨D, hD, hlen, sub⟩ := S.exists_two_spoke_detour ha hjk.ne J K
  have meet (x : V) (hx : x ∈ D.support) (hp : x ∈ P.support) :
      x = P.getVert j.val ∨ x = P.getVert k.val := by
    rcases sub x hx with h | h | h
    · exact Or.inl (spreading_meets_spine S j h.1 hp)
    · exact Or.inr (spreading_meets_spine S k h.1 hp)
    · change x ∈ (S.leg i).path.support.tail at h
      have eq := spreading_meets_spine S i (List.mem_of_mem_tail h) hp
      have nd := (S.leg i).simple.support_nodup
      rw [← (S.leg i).path.cons_tail_support, List.nodup_cons] at nd
      rw [eq] at h
      exact (nd.1 h).elim
  apply longest_spine_detour_pair P hP hmax (show j.val < k.val from hjk) (by omega) D hD meet
  omega

theorem pivot_twice_length_le {P : G.Walk u v} (hP : P.IsPath)
    (hmax : ∀ {x y : V} (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (S : Spreading G (fun i : Fin (P.length+1) => P.getVert i.val))
    (i : Fin (P.length+1)) : 2*(S.leg i).path.length ≤ P.length :=
  (longest_spine_leg_bounds P hP hmax (show i.val ≤ P.length by omega)
    (S.leg i).path (S.leg i).simple (fun _ hx hp => spreading_meets_spine S i hx hp)).2.2

end W07Niko
