import ClassifierGlobalRoot

/-! Both colors of the cubic incidence graph in one type.
The first coordinate is false for a point and true for a line.
Session sess-20261210-0059-a615. -/
namespace Cage70.PerfectStrip
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance

abbrev Node := Bool × Fin 35

def side (R : Inc) : Bool → Inc
  | false => R
  | true => fun x l => R l x

def Adj (R : Inc) (p q : Node) : Prop :=
  p.1 ≠ q.1 ∧ side R p.1 p.2 q.2 = true

def Far (R : Inc) (p q : Node) : Prop :=
  p.1 = q.1 ∧ distant (side R p.1) p.2 q.2

variable {R : Inc} {p q : Node}

theorem side_valid (h : ValidInc 35 R) (s : Bool) : ValidInc 35 (side R s) := by
  cases s
  · exact h
  · exact h.transpose

theorem side_flip (R : Inc) (s : Bool) :
    side R (!s) = fun x l => side R s l x := by
  cases s <;> rfl

theorem adj_symm (e : Adj R p q) : Adj R q p := by
  obtain ⟨s,i⟩ := p
  obtain ⟨t,j⟩ := q
  cases s <;> cases t <;> simp_all [Adj,side]

theorem far_symm (e : Far R p q) : Far R q p := by
  obtain ⟨eq, ne, no, no2⟩ := e
  have rev {u v : V} (ha : linked (side R p.1) u v) : linked (side R p.1) v u := by
    obtain ⟨hne,l,a,b⟩ := ha
    exact ⟨hne.symm,l,b,a⟩
  unfold Far
  rw [← eq]
  exact ⟨rfl, ne.symm, fun a => no (rev a), fun u h => no2 u ⟨rev h.2,rev h.1⟩⟩

end Cage70.PerfectStrip
#print axioms Cage70.PerfectStrip.side_valid
#print axioms Cage70.PerfectStrip.adj_symm
#print axioms Cage70.PerfectStrip.far_symm
