module
prelude
public import FrontierPrimitiveScales

@[expose] public section
namespace Erdos41.FrontierAnnulus
open FrontierPrimitiveRelation FrontierPrimitiveScales

theorem sum_annulus (T : Nat) {l : List Nat} (band : ∀a∈l,T≤a ∧ 4*a≤5*T) :
    l.length*T≤l.sum ∧ 4*l.sum≤l.length*(5*T) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have first := band a List.mem_cons_self
    have old := ih (fun z h => band z (List.mem_cons_of_mem _ h))
    constructor
    · change (l.length+1)*T≤a+l.sum
      calc
        _=T+l.length*T := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
        _≤_ := Nat.add_le_add first.1 old.1
    · change 4*(a+l.sum)≤(l.length+1)*(5*T)
      calc
        _=4*a+4*l.sum := Nat.mul_add 4 a l.sum
        _≤5*T+l.length*(5*T) := Nat.add_le_add first.2 old.2
        _=_ := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]

/-- A narrow band starting above 4Y forces the two large supports to
have the same number of terms, necessarily one or two per side. -/
theorem balanced_counts {P : Nat → Prop} {Y T x k : Nat} {u v : List Nat} (hx : x≤Y) (gt : 4*Y<T)
    (h : Relation P x k u v) (distant : (∃a∈u,3*Y<a) ∨ (∃a∈v,3*Y<a))
    (ub : ∀a∈high Y u,T≤a ∧ 4*a≤5*T) (vb : ∀a∈high Y v,T≤a ∧ 4*a≤5*T) :
    ((high Y u).length=1 ∧ (high Y v).length=1) ∨
    ((high Y u).length=2 ∧ (high Y v).length=2) := by
  obtain ⟨u0,v0,forward,backward⟩ := high_balance hx h distant
  obtain ⟨pos,len,cap,_,_,_⟩ := h
  have c1 := (parts Y u).1
  have c2 := (parts Y v).1
  obtain ⟨ul,uu⟩ := sum_annulus T ub
  obtain ⟨vl,vu⟩ := sum_annulus T vb
  have a : (high Y u).length=1 ∨ (high Y u).length=2 := by omega
  have b : (high Y v).length=1 ∨ (high Y v).length=2 ∨ (high Y v).length=3 := by omega
  rcases a with a|a <;> rcases b with b|b|b <;> rw [a] at ul uu <;> rw [b] at vl vu <;> omega

/-- For a two-against-two high relation, no more terms on the side
containing x are possible. The remaining term b on the opposite side is
old and small, and the two high pair sums differ by the nonzero b-x. -/
theorem pair_sums {P : Nat → Prop} {Y x k : Nat} {u v : List Nat}
    (h : Relation (fun a => P a ∧ a≠x) x k u v)
    (hu : (high Y u).length=2) (hv : (high Y v).length=2) :
    ∃b∈v,P b ∧ b≤Y ∧ b≠x ∧ x+(high Y u).sum=b+(high Y v).sum ∧ (high Y u).sum≠(high Y v).sum := by
  obtain ⟨pos,len,cap,eq,_,points⟩ := h
  have pp := parts Y u
  have qq := parts Y v
  have k1 : k=1 := by omega
  have lo : low Y u=[] := List.length_eq_zero_iff.mp (by omega)
  obtain ⟨b,small⟩ := single (l:=low Y v) (by omega)
  have mem : b∈low Y v := by rw [small]; simp
  obtain ⟨bv,bound⟩ := List.mem_filter.mp mem
  obtain ⟨pb,bx⟩ := points b bv
  simp only [lo,small,List.sum_cons,List.sum_nil,Nat.add_zero] at pp qq
  rw [k1,Nat.one_mul] at eq
  exact ⟨b,bv,pb,of_decide_eq_true bound,bx,by omega,by omega⟩

theorem alternatives {P : Nat → Prop} {Y T x k : Nat} {u v : List Nat}
    (hx : x≤Y) (gt : 4*Y<T) (h : Relation (fun a => P a ∧ a≠x) x k u v) (disj : Disjoint u v)
    (distant : (∃a∈u,3*Y<a) ∨ (∃a∈v,3*Y<a))
    (ub : ∀a∈high Y u,T≤a ∧ 4*a≤5*T) (vb : ∀a∈high Y v,T≤a ∧ 4*a≤5*T) :
    ClosePair Y u v ∨ ((high Y u).length=2 ∧ (high Y v).length=2 ∧
      ∃b∈v,P b ∧ b≤Y ∧ b≠x ∧ x+(high Y u).sum=b+(high Y v).sum ∧
        (high Y u).sum≠(high Y v).sum) := by
  rcases balanced_counts hx gt h distant ub vb with ⟨u1,v1⟩ | ⟨u2,v2⟩
  · rcases scale hx h disj distant with many|pair
    · omega
    · exact Or.inl pair
  · exact Or.inr ⟨u2,v2,pair_sums h u2 v2⟩

end Erdos41.FrontierAnnulus
#print axioms Erdos41.FrontierAnnulus.balanced_counts
#print axioms Erdos41.FrontierAnnulus.pair_sums
#print axioms Erdos41.FrontierAnnulus.alternatives

