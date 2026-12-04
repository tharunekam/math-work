/-
SPDX-License-Identifier: Apache-2.0
Use a well-founded path encoding of a countable alphabet. The encoded
word set does not need its shortlex image order to agree with leaf order.
-/
import W19PrefixPrograms
import W19ThreeOuterBudget
namespace W19TreeBottom
open Ordinal Set W19MarkedForest W19FreedomProgram W19PrefixTree
open W19PrefixPrograms W19ThreeOuterBudget W19SuffixBudget W19FourLevelExtraction

theorem bottom_of_iso {X : Type} [LinearOrder X] [WellFoundedLT X] (t : Tree) (e : X ≃o Leaf t) :
    Bottom (fun x => code t (e x)) := by
  intro J c cs hJ
  let T := e '' J
  have ht : typeLT T = typeLT J := ((e.strictMono.strictMonoOn J).orderIso).ordinalType_congr.symm
  obtain ⟨p,hp⟩ := W19PrefixPrograms.builds t T c cs (hJ.trans_eq ht.symm)
  let back : T → J := fun u => ⟨e.symm u.1, by
    obtain ⟨x,hx,ex⟩ := u.2
    simpa only [← ex,OrderIso.symm_apply_apply] using hx⟩
  refine ⟨p.map back,?_⟩
  intro ts x hx
  obtain ⟨u,hu,rfl⟩ := Program.runs_map hx
  change m1.paint (code t (e (e.symm u.1))) ts (some (c::cs))
  rw [OrderIso.apply_symm_apply]
  exact hp _ _ hu

end W19TreeBottom
