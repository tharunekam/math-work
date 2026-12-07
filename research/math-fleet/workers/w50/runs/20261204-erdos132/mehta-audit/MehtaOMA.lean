import OMAStatements.S_erdos_132
import Solution

/-! Correspondence with Dwij Mehta's unrestricted large-cardinality theorem.
Author snapshot 83ad87b6d1ca47cb606b9518ca75f7042833d17f, part-2/lean.
Compile in the 4.35.0 proof project after copying the exact OMA statement
under its usual module name. Only the source definitions are used
from the canonical statement module. -/

namespace Erdos132.OMACorrespondence
open Filter
open scoped Classical
abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem low_eq (P : Finset Plane) :
    Erdos132.lowMultiplicityDistances P=(↑(OMA.S_erdos_132.rareDistances P) : Set ℝ) := by
  classical
  ext d
  constructor
  · intro member
    obtain ⟨pos,limited⟩ := member
    have many : 0<(P.offDiag.filter (fun p=>dist p.1 p.2=d)).card := by
      change 0<(P.offDiag.filter (fun p=>dist p.1 p.2=d)).card/2 at pos
      omega
    obtain ⟨p,hp⟩ := Finset.card_pos.mp many
    obtain ⟨inP,value⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,inP,value⟩,pos,limited⟩
  · intro member
    exact (Finset.mem_filter.mp member).2

theorem counts (P : Finset Plane) :
    (Erdos132.lowMultiplicityDistances P).ncard=(OMA.S_erdos_132.rareDistances P).card := by
  rw [low_eq,Set.ncard_coe_finset]

theorem minimum (n : ℕ) :
    OMA.S_erdos_132.minRareCount n=Erdos132.minLowMultiplicityDistances n := by
  unfold OMA.S_erdos_132.minRareCount Erdos132.minLowMultiplicityDistances
  apply congrArg sInf
  ext k
  constructor
  · rintro ⟨P,card,eq⟩
    exact ⟨P,card,(counts P).trans eq⟩
  · rintro ⟨P,card,eq⟩
    exact ⟨P,card,(counts P).symm.trans eq⟩

/-- Exact second conjunct of the canonical OMA theorem. -/
theorem large_sets :
    Tendsto (fun n : ℕ=>(OMA.S_erdos_132.minRareCount n : ℝ)) atTop atTop := by
  have hp : Tendsto OMA.S_erdos_132.minRareCount atTop atTop := by
    rw [show OMA.S_erdos_132.minRareCount=Erdos132.minLowMultiplicityDistances from funext minimum]
    exact Erdos132.erdos_132.parts.ii
  exact (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop).comp hp

end Erdos132.OMACorrespondence
#print axioms Erdos132.OMACorrespondence.large_sets
