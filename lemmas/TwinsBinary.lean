import ClassifierStripStarts
import SparseSeven

/-! # The all-binary alternative forces a five-clique
Session sess-20261210-0059-a615. -/
namespace Cage70.Twins
open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

def Avoid (R : Inc) : Prop := ∀ s, NoFive (side R s)

theorem binary_five {R : Inc} (h : ValidInc 35 R) (perfect : Perfect R) :
    ∃ S : Finset V, S.card = 5 ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → distant R i j := by
  by_contra n
  obtain ⟨F,pr,col⟩ := seven h perfect n
  obtain ⟨T,a,b,hT,bin,edges,cross⟩ := seed_of_projection h perfect pr col
  exact Strip.replay_seven hT bin a b edges cross

theorem Avoid.pair {R : Inc} (n : Avoid R) (h : ValidInc 35 R) :
    ∃ s x z, 2 ≤ pointCount (side R s) x z := by
  by_contra! small
  exact n false (binary_five h fun s x z => Nat.le_of_lt_succ (small s x z))

theorem Avoid.flip {R : Inc} (n : Avoid R) (s : Bool) : Avoid (side R s) := by
  intro t
  cases s <;> cases t
  · exact n false
  · exact n true
  · exact n true
  · exact n false

theorem Avoid.move {R : Inc} (n : Avoid R) (p : Perms) : Avoid (renamed R p) := by
  intro s bad
  obtain ⟨S,count,d⟩ := bad
  apply n s
  refine ⟨S.map (p s).toEmbedding,by rw [card_map,count],?_⟩
  intro u hu v hv ne
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
  exact (renamed_distant R p s x y).mp
    (d _ hx _ hy (fun e => ne (congrArg (p s) e)))

end Cage70.Twins
#print axioms Cage70.Twins.binary_five
#print axioms Cage70.Twins.Avoid.pair
#print axioms Cage70.Twins.Avoid.flip
#print axioms Cage70.Twins.Avoid.move
