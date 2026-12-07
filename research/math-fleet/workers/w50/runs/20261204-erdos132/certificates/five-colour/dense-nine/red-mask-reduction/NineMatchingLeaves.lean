import NineMatchingBalance
import NineStarLinkGeometry

namespace Erdos132.NineMatchingLeaves
open Erdos132.PatternRestriction Erdos132.FiveColourRejection Erdos132.NineExteriorGeometry
open Erdos132.NineMatchingSystem Erdos132.NineMatchingRows Erdos132.NineStarLink
open Erdos132.DoubleMatchingCover

deriving instance DecidableEq for Erdos132.DoubleMatchingCover.Radial

@[expose] def links (sheet : Sheet) (f : Family) : Bool :=
  sheet.blocked.all fun triple => f.refusals.any fun leaf =>
    (leaf.first==triple.1 && leaf.second==triple.2.1) && leaf.between==triple.2.2

theorem pair_impossible {root : Nat} {d : Colouring 9 5} (real : Realizable d)
    (e : Embedding (board 6 root) d) (x y : Fin 9) (hx : Fresh e x) (hy : Fresh e y) (xy : x≠y)
    (sheet : Sheet) (f : Family) (old : f.old=6) (code : f.root=root) (kind : f.kind=3)
    (complete : checked f=true) (mapped : links sheet f=true) :
    (radial e x,radial e y,(col e x y).val)∉sheet.blocked := by
  intro mem
  obtain ⟨r,hr,flags⟩ := List.any_eq_true.mp (List.all_eq_true.mp mapped _ mem)
  obtain ⟨both,last⟩ := Bool.and_eq_true_iff.mp flags
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp both
  have a : r.first=radial e x := beq_iff_eq.mp first
  have b : r.second=radial e y := beq_iff_eq.mp second
  have c : r.between=(col e x y).val := beq_iff_eq.mp last
  have shape : diagram f r=two 6 root (radial e x) (radial e y) (col e x y) := by
    simp [diagram,two,old,code,kind,a,b,c]
  obtain ⟨entry,fit⟩ := obstruction f complete r hr
  exact not_realizable _ _ entry fit (shape.symm ▸ two_realizable real e x y hx hy xy)

end Erdos132.NineMatchingLeaves
#print axioms Erdos132.NineMatchingLeaves.pair_impossible
