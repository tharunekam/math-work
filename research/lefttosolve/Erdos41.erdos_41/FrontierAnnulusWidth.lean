module
prelude
public import FrontierAnnulus

@[expose] public section
namespace Erdos41.FrontierAnnulusWidth
open FrontierPrimitiveRelation FrontierPrimitiveScales FrontierAnnulus

/-- Each high occurrence consumes a slot formerly available for a small
term. The two budgets depend separately on the opposite high cardinality. -/
theorem shortfall {P : Nat → Prop} {Y x k : Nat} {u v : List Nat} (hx : x≤Y) (h : Relation P x k u v) :
    (high Y u).sum≤(high Y v).sum+(3-(high Y v).length)*Y ∧
    (high Y v).sum≤(high Y u).sum+(3-(high Y u).length)*Y := by
  obtain ⟨_,len,cap,eq,_,_⟩ := h
  have up := parts Y u
  have vp := parts Y v
  have el := Nat.mul_le_mul_left k hx
  have lu := low_bound Y u
  have lv := low_bound Y v
  have cu : (k+(low Y u).length)*Y≤(3-(high Y u).length)*Y := Nat.mul_le_mul_right Y (by omega)
  have cv : (low Y v).length*Y≤(3-(high Y v).length)*Y := Nat.mul_le_mul_right Y (by omega)
  rw [Nat.add_mul] at cu
  constructor <;> omega

theorem sum_width (T W : Nat) {l : List Nat} (band : ∀a∈l,T≤a ∧ a≤T+W) :
    l.length*T≤l.sum ∧ l.sum≤l.length*(T+W) := by
  refine ⟨?_,sum_bound l (T+W) (fun a ha => (band a ha).2)⟩
  induction l with
  | nil => simp
  | cons a l ih =>
    have first := (band a List.mem_cons_self).1
    have rest := ih (fun z hz => band z (List.mem_cons_of_mem _ hz))
    change (l.length+1)*T≤a+l.sum
    calc
      _=T+l.length*T := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
      _≤_ := Nat.add_le_add first rest

/-- The width criterion only uses the maximum imbalance possible when
one side has two or three high values and the other side has fewer. -/
theorem equal_counts {P : Nat → Prop} {T W Y x k : Nat} {u v : List Nat}
    (hx : x≤Y) (three : 2*W+Y<T) (two : W+2*Y<T)
    (h : Relation P x k u v) (distant : (∃a∈u,3*Y<a) ∨ (∃a∈v,3*Y<a))
    (ub : ∀a∈high Y u,T≤a ∧ a≤T+W) (vb : ∀a∈high Y v,T≤a ∧ a≤T+W) :
    ((high Y u).length=1 ∧ (high Y v).length=1) ∨
    ((high Y u).length=2 ∧ (high Y v).length=2) := by
  obtain ⟨u0,v0,_,_⟩ := high_balance hx h distant
  obtain ⟨forward,backward⟩ := shortfall hx h
  obtain ⟨pos,len,cap,_,_,_⟩ := h
  have c1 := (parts Y u).1
  have c2 := (parts Y v).1
  obtain ⟨ul,uu⟩ := sum_width T W ub
  obtain ⟨vl,vu⟩ := sum_width T W vb
  have a : (high Y u).length=1 ∨ (high Y u).length=2 := by omega
  have b : (high Y v).length=1 ∨ (high Y v).length=2 ∨ (high Y v).length=3 := by omega
  rcases a with a|a <;> rcases b with b|b|b <;>
    rw [a] at ul uu backward <;> rw [b] at vl vu forward <;> omega

theorem concentrated {P : Nat → Prop} {T W Y x k : Nat} {u v : List Nat}
    (hx : x≤Y) (three : 2*W+Y<T) (two : W+2*Y<T)
    (h : Relation (fun a => P a ∧ a≠x) x k u v) (disj : Disjoint u v)
    (distant : (∃a∈u,3*Y<a) ∨ (∃a∈v,3*Y<a))
    (ub : ∀a∈high Y u,T≤a ∧ a≤T+W) (vb : ∀a∈high Y v,T≤a ∧ a≤T+W) :
    ClosePair Y u v ∨ ((high Y u).length=2 ∧ (high Y v).length=2 ∧
      ∃b∈v,P b ∧ b≤Y ∧ b≠x ∧ x+(high Y u).sum=b+(high Y v).sum ∧
        (high Y u).sum≠(high Y v).sum) := by
  rcases equal_counts hx three two h distant ub vb with ⟨u1,v1⟩|⟨u2,v2⟩
  · rcases scale hx h disj distant with many|pair
    · omega
    · exact Or.inl pair
  · exact Or.inr ⟨u2,v2,pair_sums h u2 v2⟩

end Erdos41.FrontierAnnulusWidth
#print axioms Erdos41.FrontierAnnulusWidth.shortfall
#print axioms Erdos41.FrontierAnnulusWidth.equal_counts
#print axioms Erdos41.FrontierAnnulusWidth.concentrated

