import NineStarLink
import FiveRejectionGeometry

namespace Erdos132.NineStarLink
open Erdos132.FiveColourRejection Erdos132.PatternRestriction

/-- The root/spoke notation and the packed obstruction share every physical
edge. The second palette may contain five mutually distinct real labels. -/
theorem not_realizable (s : Star) (e : Entry) (ok : test e=true) (fit : Fits s e) :
    ¬ Realizable (table s) := by
  obtain ⟨n,agrees⟩ := fit
  rintro ⟨p,x,pinj,xinj,real⟩
  apply impossible e ok
  let cast : Fin (e.old+1) ≃ Fin (arity s) := finCongr n
  refine ⟨fun i => p (cast i),x,pinj.comp cast.injective,xinj,?_⟩
  intro i j hj
  have h : cast i<cast j := hj
  have value := real (cast i) (cast j) h
  change _=x (labelAt s i.val j.val) at value
  exact value.trans (congrArg x (agrees i j hj).symm)

theorem valid_transition (f : Family) (stage : f.kind<3) (fit : checked f=true) (done : covers f=true)
    (w c : Nat) (candidate : (w,c)∈f.candidates) (physical : Realizable (table (shape f w c))) :
    w∈f.live := by
  rcases transition f stage done w c candidate with keep|⟨r,mem,eq⟩
  · exact keep
  · obtain ⟨ok,same⟩ := obstruction f fit r mem
    exact (not_realizable _ _ ok same (eq ▸ physical)).elim

end Erdos132.NineStarLink
#print axioms Erdos132.NineStarLink.not_realizable
#print axioms Erdos132.NineStarLink.valid_transition
