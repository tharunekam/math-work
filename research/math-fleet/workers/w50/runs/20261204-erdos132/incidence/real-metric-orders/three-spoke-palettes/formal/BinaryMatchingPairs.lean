import BinaryMatchingRatio
import BinaryMatchingPhysical

namespace Erdos132.BinaryMatching
open Erdos132.PlanarGram Erdos132.BinaryMatchingRatio

def loEdge : Fin 6→Fin 4 := ![0,0,0,1,1,2]
def hiEdge : Fin 6→Fin 4 := ![1,2,3,2,3,3]
private theorem endpoints : ∀i j : Fin 4,i≠j→
    (loEdge (edge i j)=i ∧ hiEdge (edge i j)=j) ∨ (loEdge (edge i j)=j ∧ hiEdge (edge i j)=i) := by decide
private theorem edge_ne : ∀k : Fin 6,loEdge k≠hiEdge k := by decide

theorem matches {t : ℝ} (yes : potential t) : ∃m : Model,ev m (ratio m)=t := by
  rcases yes with rfl|rfl|rfl|rfl
  · exact ⟨.two,by norm_num [ratio]⟩
  · exact ⟨.three,by norm_num [ratio]⟩
  · exact ⟨.angular,by norm_num [ev,ratio,rt,rad]⟩
  · exact ⟨.pentagon,by norm_num [ev,ratio,rt,rad] <;> ring⟩

/-- Eight actual sites partitioned into four labeled pairs. The two-valued
cross spectrum forces an internal ratio different from 1, 3 and 1/3. -/
theorem no_four_pairs (p z : Fin 4→Plane) (t : ℝ) (tp : 1<t)
    (pins : ∀i j,i≠j→sqDist (p i) (p j)=1 ∨ sqDist (p i) (p j)=t)
    (spokes : ∀i j,i≠j→sqDist (z i) (p j)=1 ∨ sqDist (z i) (p j)=t)
    (mates : ∀i j,i≠j→sqDist (z i) (z j)=1 ∨ sqDist (z i) (z j)=t)
    (separate : ∀i j,z i≠p j)
    (within : ∀i j,sqDist (z i) (p i)=sqDist (z j) (p j) ∨
      3*sqDist (z i) (p i)=sqDist (z j) (p j) ∨ sqDist (z i) (p i)=3*sqDist (z j) (p j)) : False := by
  classical
  obtain ⟨m,em⟩ := matches (physical_ratio p t tp pins)
  have bit {x : ℝ} (hit : x=1 ∨ x=t) : ∃b : Bool,x=ev m (tag m b) := by
    rcases hit with rfl|rfl
    · exact ⟨false,by simp [tag]⟩
    · exact ⟨true,by simpa [tag] using em.symm⟩
  choose g hg using fun k=>bit (pins _ _ (edge_ne k))
  have allPins (i j : Fin 4) : sqDist (p i) (p j)=ev m (side m g i j) := by
    by_cases eq : i=j
    · subst j; simp [side,sqDist]
    rw [side,if_neg eq]
    rcases endpoints i j eq with ⟨lo,hi⟩|⟨lo,hi⟩
    · simpa only [lo,hi] using hg (edge i j)
    · simpa only [lo,hi,sqDist,dist_comm (p j) (p i)] using hg (edge i j)
  choose w hw using fun (k : Fin 4) (j : Fin 3)=>bit (spokes k (others k j) (others_ne k j).symm)
  exact physical_block m g w p z allPins hw separate
    (fun i j ne=>(mates i j ne).imp_right (fun eq=>eq.trans em.symm)) within

#print axioms no_four_pairs
end Erdos132.BinaryMatching
