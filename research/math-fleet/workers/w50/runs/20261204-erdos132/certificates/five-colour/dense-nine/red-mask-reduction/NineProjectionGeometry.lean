import NineMaskEncoding
import NineExteriorGeometry
import RedMaskGeometry

namespace Erdos132.NineProjectionGeometry
open Erdos132.PatternRestriction Erdos132.Coverage Erdos132.Coverage.Catalogue
open Erdos132.FiveColourRejection Erdos132.RedMask Erdos132.RedMaskGeometry
open Erdos132.NineExteriorGeometry Erdos132.NineMaskEncoding Erdos132.Amalgamation

/-- A certified subanchor controls an actual exterior site after exactly
its red spokes have been removed. Reintroducing those spokes recovers the
same encoded physical row and a member of the finite allowed list. -/
theorem projection {n : Nat} {d : Colouring n 5} (actual : Realizable d)
    (t : Trial) (j : Id) (good : Good t.chart j)
    (e : Embedding (board (t.chart.frame.old+1) t.chart.frame.word) d)
    (x : Fin n) (fresh : ∀i,e.site i≠x)
    (shown : t.chart.red=mask (t.chart.frame.old+1) (radial e x))
    (length : t.faceSize=sites j)
    (allowed : AllowedSpokes (sites j) (codes j) t.rows) :
    ∃ z∈t.rows, radial e x=reconstructed t.chart t.faceSize z := by
  let m := t.chart.frame.old+1
  let r (i : Fin m) := inverseHue e (label d (e.site i) x)
  have point (i : Fin m) : e.colour (r i)=label d (e.site i) x := (inverseHue e).symm_apply_apply _
  have bit (i : Fin m) : outside t.chart i.val=true ↔ r i=4 := by
    change ((t.chart.red/2^i.val)%2==1)=true ↔ r i=4
    rw [shown,bit_correct m (radial e x) i]
    simpa only [beq_iff_eq,radial,digit_encode]
  have nonred (i : Fin m) (no : outside t.chart i.val=false) : label d (e.site i) x≠e.colour 4 := by
    intro eq
    have red : r i=4 := e.colour.injective ((point i).trans eq)
    have yes := (bit i).mpr red
    rw [no] at yes
    contradiction
  obtain ⟨z,mem,values⟩ := allowed_after_deleting_red actual t.chart j good e x fresh nonred t.rows allowed
  refine ⟨z,mem,?_⟩
  rw [length]
  apply reconstruction t.chart j good r z bit
  intro a
  apply e.colour.injective
  exact (point _).trans (values a)

theorem viable {n : Nat} {d : Colouring n 5} (actual : Realizable d)
    (t : Trial) (j : Id) (good : Good t.chart j)
    (e : Embedding (board (t.chart.frame.old+1) t.chart.frame.word) d)
    (x : Fin n) (fresh : ∀i,e.site i≠x)
    (shown : t.chart.red=mask (t.chart.frame.old+1) (radial e x))
    (length : t.faceSize=sites j)
    (allowed : AllowedSpokes (sites j) (codes j) t.rows)
    (complete : RedMask.complete t=true) (tail : Nat) (bound : tail<if t.kind=1 then 5 else 1)
    (qualifies : RedMask.qualifies t (radial e x) tail=true) : (radial e x,tail)∈t.keeps := by
  obtain ⟨z,ok,eq⟩ := projection actual t j good e x fresh shown length allowed
  rw [eq] at qualifies ⊢
  exact projected_outcome t complete z ok tail bound qualifies

end Erdos132.NineProjectionGeometry
#print axioms Erdos132.NineProjectionGeometry.projection
#print axioms Erdos132.NineProjectionGeometry.viable
