import TwelveTriangularTransfer

namespace Erdos132.TwelveTriangular
open Finset
open Erdos132.PlanarGram (Plane sqDist)
open OMA.S_erdos_132 (rareDistances)
noncomputable section
open scoped Classical

/-- Each point sees two neighbours of every realised colour. -/
def RegularRows (B : Finset Plane) : Prop :=
  ∀ p∈B, ∀ d∈lengths B, (B.filter (fun r => dist p r=d)).card=2

/-- The normalised five-distance lattice model contains a shortest equilateral triangle. -/
def TriangularFrame (B : Finset Plane) : Prop :=
  ∃ o∈B, ∃ b∈B, ∃ c∈B, ∃ L : ℝ, 0<L ∧
    sqDist o b=L ∧ sqDist o c=L ∧ sqDist b c=L ∧ HasPalette B L

/-- For a fixed incident edge, its degree at one endpoint cannot remain
two after every possible deletion of another vertex. -/
theorem varying_deleted_degree {A : Finset Plane} (enough : 5≤A.card)
    {p q : Plane} (hp : p∈A) (hq : q∈A) (pq : p≠q) :
    ∃ z∈A, z≠p ∧ ((A.erase z).filter (fun r => dist p r=dist p q)).card≠2 := by
  classical
  by_contra missing
  have allTwo (z : Plane) (hz : z∈A) (zp : z≠p) :
      ((A.erase z).filter (fun r => dist p r=dist p q)).card=2 := by
    by_contra h
    exact missing ⟨z,hz,zp,h⟩
  let E := A.filter (fun r => dist p r=dist p q)
  have qE : q∈E := mem_filter.mpr ⟨hq,rfl⟩
  have afterQ := allTwo q hq pq.symm
  rw [filter_erase] at afterQ
  change (E.erase q).card=2 at afterQ
  have sizeE : E.card=3 := by have := card_erase_add_one qE; omega
  have ins := card_insert_le p E
  obtain ⟨z,hz,absent⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert p E).card<A.card by omega)
  have zp : z≠p := fun e => absent (mem_insert.mpr (Or.inl e))
  have zE : z∉E := fun h => absent (mem_insert_of_mem h)
  have afterZ := allTwo z hz zp
  rw [filter_erase] at afterZ
  change (E.erase z).card=2 at afterZ
  rw [erase_eq_of_notMem zE] at afterZ
  omega

/-- In the five-distance case, the eleven-site classification is needed
only through its frame-or-regular consequence on the twelve deletions. -/
theorem three_of_deletion_types {A : Finset Plane} (size : A.card=12)
    (few : (lengths A).card≤5)
    (classify : ∀ z∈A, 5≤(lengths (A.erase z)).card ∧
      (RegularRows (A.erase z) ∨ TriangularFrame (A.erase z))) :
    3≤(rareDistances A).card := by
  classical
  obtain ⟨p,q,hp,hq,pq⟩ := one_lt_card_iff.mp (show 1<A.card by omega)
  obtain ⟨z,hz,zp,vary⟩ := varying_deleted_degree (by omega) hp hq pq
  have sub := erase_subset z A
  obtain ⟨five,types⟩ := classify z hz
  rcases types with reg | tri
  · have eq := eq_of_subset_of_card_le (lengths_mono sub) (few.trans five)
    have measured : dist p q∈lengths A := mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨hp,hq,pq⟩,rfl⟩
    have m : dist p q∈lengths (A.erase z) := eq.symm ▸ measured
    exact False.elim (vary (reg p (mem_erase.mpr ⟨zp.symm,hp⟩) (dist p q) m))
  · obtain ⟨o,ho,b,hb,c,hc,L,pos,ob,oc,bc,pal⟩ := tri
    exact three_of_subconfiguration size sub few five ho hb hc pos ob oc bc pal

end
end Erdos132.TwelveTriangular

#print axioms Erdos132.TwelveTriangular.varying_deleted_degree
#print axioms Erdos132.TwelveTriangular.three_of_deletion_types
