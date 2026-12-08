import SignedJointFrequency

open Finset
open scoped BigOperators Classical
namespace Erdos132.JointValuationChildren
open SignedColorCapacity SignedParentCounts

variable {I P L : Type*}

theorem cap (T : Finset I) (g : I→P) (d : I→I→L) (D : L)
    (within : ∀x∈T,∀y∈T,x≠y→g x=g y→d x y=D)
    (no_triangle : ∀a∈T,∀b∈T,∀c∈T,a≠b→d a c=d a b→d b c≠d a b)
    (p : P) : (cell T g p).card≤2 := by
  classical
  by_contra! many
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp many
  obtain ⟨ma,xa⟩ := mem_filter.mp ha
  obtain ⟨mb,xb⟩ := mem_filter.mp hb
  obtain ⟨mc,xc⟩ := mem_filter.mp hc
  have dab := within a ma b mb ab (xa.trans xb.symm)
  have dac := within a ma c mc ac (xa.trans xc.symm)
  have dbc := within b mb c mc bc (xb.trans xc.symm)
  exact no_triangle a ma b mb c mc ab (dac.trans dab.symm) (dbc.trans dab.symm)

noncomputable def doubled (T : Finset I) (g : I→P) : Finset P :=
  (T.image g).filter (fun p => (cell T g p).card=2)

/-- Once the single old label D is equivalent to sharing a child, the
physical number of D edges is exactly the number of doubled children, and
the parent population is the number of children plus the number doubled. -/
theorem budget (T : Finset I) (g : I→P) (d : I→I→L) (D : L)
    (sym : ∀x y,d x y=d y x)
    (old : ∀x∈T,∀y∈T,x≠y→(d x y=D ↔ g x=g y))
    (small : ∀p,(cell T g p).card≤2) :
    T.card=(T.image g).card+(doubled T g).card ∧ pairCount T d D=(doubled T g).card := by
  classical
  let N (p : P) := (cell T g p).card
  have indicator : (doubled T g).card=∑p∈T.image g,if N p=2 then 1 else 0 := by
    rw [doubled,Finset.card_eq_sum_ones,Finset.sum_filter]
  have each (p : P) (mp : p∈T.image g) : N p=1+(if N p=2 then 1 else 0) := by
    obtain ⟨x,mx,eq⟩ := mem_image.mp mp
    have pos : 0<N p := card_pos.mpr ⟨x,mem_filter.mpr ⟨mx,eq⟩⟩
    have max : N p≤2 := small p
    split_ifs <;> omega
  constructor
  · have eq := card_partition T g
    change T.card=∑p∈T.image g,N p at eq
    rw [eq,sum_congr rfl each,Finset.sum_add_distrib,←indicator]
    simp
  · have loc : ∀x∈T,∀y∈T,x≠y→d x y=D→g x=g y :=
      fun x mx y my xy eq => (old x mx y my xy).mp eq
    rw [partition T g d D sym loc,indicator]
    apply sum_congr rfl
    intro p _
    let B := cell T g p
    have full : ordered B d D=B.offDiag := by
      change B.offDiag.filter (fun q => d q.1 q.2=D)=B.offDiag
      apply filter_eq_self.mpr
      intro pair hp
      obtain ⟨ma,mb,ab⟩ := mem_offDiag.mp hp
      obtain ⟨a,xa⟩ := mem_filter.mp ma
      obtain ⟨b,xb⟩ := mem_filter.mp mb
      exact (old pair.1 a pair.2 b ab).mpr (xa.trans xb.symm)
    have eq := twice B d D sym
    rw [full,Finset.offDiag_card] at eq
    change N p*N p-N p=2*pairCount B d D at eq
    have max : N p≤2 := small p
    have cases : N p=0 ∨ N p=1 ∨ N p=2 := by omega
    rcases cases with zero|one|two
    · simp [zero] at eq ⊢ <;> omega
    · simp [one] at eq ⊢ <;> omega
    · simp [two] at eq ⊢ <;> omega

end Erdos132.JointValuationChildren
#print axioms Erdos132.JointValuationChildren.cap
#print axioms Erdos132.JointValuationChildren.budget
