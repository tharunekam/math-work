import UncappedStarBound
import CircleFibers
import ScarceColourCover
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Tauto

namespace Erdos132.UncappedStarBound
open Erdos132.ScarceColourCover (Plane)

/-- An edge word drawn at seven different planar sites cannot contain any
of the certified common-circle witnesses, regardless of the other distances. -/
theorem no_witness {base star : List Nat} (site : Nat→Plane) (value : Nat→ℝ)
    (one : ∀i<7,∀j<7,i≠j → site i≠site j)
    (measured : ∀i<7,∀j<7,i≠j → dist (site i) (site j)=value (edge base star i j))
    (h : Nat) (w : Witness) : witnessed base star h w=false := by
  cases flag : witnessed base star h w with
  | false => rfl
  | true =>
    exfalso
    unfold witnessed at flag
    simp only [Bool.and_eq_true,decide_eq_true_eq] at flag
    have bounds : [w.left,w.right,w.a,w.b,w.c].all (fun x=>decide (x<7))=true := by tauto
    have distinct : [w.left,w.right,w.a,w.b,w.c].Nodup := by tauto
    have edge_matches : [w.a,w.b,w.c].all (fun x=>decide (edge base star w.left x=h ∧
        edge base star w.right x=h))=true := by tauto
    have small {i} (hi : i∈[w.left,w.right,w.a,w.b,w.c]) : i<7 :=
      of_decide_eq_true (List.all_eq_true.mp bounds i hi)
    have lab {i} (hi : i∈[w.a,w.b,w.c]) :
        edge base star w.left i=h ∧ edge base star w.right i=h :=
      of_decide_eq_true (List.all_eq_true.mp edge_matches i hi)
    have l:=small (i:=w.left) (by simp)
    have r:=small (i:=w.right) (by simp)
    have a:=small (i:=w.a) (by simp)
    have b:=small (i:=w.b) (by simp)
    have c:=small (i:=w.c) (by simp)
    have ha:=lab (i:=w.a) (by simp)
    have hb:=lab (i:=w.b) (by simp)
    have hc:=lab (i:=w.c) (by simp)
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at distinct
    let z:=Complex.orthonormalBasisOneI.repr.symm
    have read {i j} (hi : i<7) (hj : j<7) (ne : i≠j) (col : edge base star i j=h) :
        dist (z (site j)) (z (site i))=value h := by
      rw [z.isometry.dist_eq,dist_comm,measured i hi j hj ne,col]
    have la:=read l a (by tauto) ha.1
    have lb:=read l b (by tauto) hb.1
    have lc:=read l c (by tauto) hc.1
    have ra:=read r a (by tauto) ha.2
    have rb:=read r b (by tauto) hb.2
    have rc:=read r c (by tauto) hc.2
    have equal:=CircleFibers.same_center
      (z.injective.ne (one _ a _ b (by tauto)))
      (z.injective.ne (one _ a _ c (by tauto)))
      (z.injective.ne (one _ b _ c (by tauto)))
      (la.trans lb.symm) (la.trans lc.symm) (ra.trans rb.symm) (ra.trans rc.symm)
    exact one _ l _ r (by tauto) (z.injective equal)

/-- Physical Euclidean consequence of a concrete sparse-six local enumeration. -/
theorem measured_cap {base star : List Nat} {W : List Witness}
    (ok : checked base W=true) (six : star.length=6) (bound : ∀x∈star,x<5)
    (five : coversFive base star=true) (site : Nat→Plane) (value : Nat→ℝ)
    (one : ∀i<7,∀j<7,i≠j → site i≠site j)
    (measured : ∀i<7,∀j<7,i≠j → dist (site i) (site j)=value (edge base star i j))
    (h : Nat) (range : h<5) : (base++star).count h≤13 :=
  local_cap ok six bound five (fun s w _=>no_witness site value one measured s w) h range
end Erdos132.UncappedStarBound
#print axioms Erdos132.UncappedStarBound.no_witness
#print axioms Erdos132.UncappedStarBound.measured_cap
