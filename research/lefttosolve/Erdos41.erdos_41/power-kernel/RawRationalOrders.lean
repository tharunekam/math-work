module
prelude
public import IndexedBH
public import RationalPowerRelations

@[expose] public section
namespace Erdos41.RawRationalOrders
open RationalPowerOrder RationalPowerEndpoints

/-- Every finite prefix of the rational powers has unique h-term sums
after clearing the common denominator. -/
def HasOrder (p q h : Nat) : Prop :=
  ∀ D, BH h (fun x => ∃ e, e≤D ∧ weight p q D e=x)

theorem below (p q h : Nat) (hq : 0<q) (hp : q<p) (co : Nat.gcd p q=1)
    (small : h<p+q) : HasOrder p q h := by
  intro D
  apply IndexedBH.of_disjoint h (fun e => e≤D) (weight p q D)
  intro xs ys ne limit lengths bl br dis same
  have all : ∀ e∈xs++ys, e≤D := by
    intro e he
    rcases List.mem_append.mp he with left|right
    · exact bl e left
    · exact br e right
  have nonempty : xs++ys≠[] := by simp [ne]
  have count := (RationalPowerRelations.budget p q D xs ys hq hp co nonempty all dis same).2 lengths
  omega

private theorem raw_collision (p q : Nat) :
    p*weight p q 2 0+q*weight p q 2 2=(p+q)*weight p q 2 1 := by
  simp only [weight,Nat.sub_zero,Nat.sub_self,show 2-1=1 by decide,Nat.pow_succ,Nat.pow_zero,
    Nat.mul_one,Nat.one_mul,Nat.add_mul]
  ac_rfl

/-- Padding the three-exponent relation by copies of the middle power
produces an explicit collision at every order at or above p+q. -/
theorem above (p q h : Nat) (hq : 0<q) (hp : q<p) (large : p+q≤h) :
    ¬ HasOrder p q h := by
  intro yes
  let f:=weight p q 2
  let r:=h-(p+q)
  let u:=List.replicate p (f 0)++List.replicate q (f 2)++List.replicate r (f 1)
  let v:=List.replicate h (f 1)
  have len : p+q+r=h := Nat.add_sub_of_le large
  have support : ∀ x∈u, ∃ e, e≤2 ∧ f e=x := by
    intro x hx
    rcases List.mem_append.mp hx with left|middle
    · rcases List.mem_append.mp left with low|high
      · exact ⟨0,by decide,(List.eq_of_mem_replicate low).symm⟩
      · exact ⟨2,by decide,(List.eq_of_mem_replicate high).symm⟩
    · exact ⟨1,by decide,(List.eq_of_mem_replicate middle).symm⟩
  have supportedV : ∀ x∈v, ∃ e, e≤2 ∧ f e=x := by
    intro x hx
    exact ⟨1,by decide,(List.eq_of_mem_replicate hx).symm⟩
  have sum : u.sum=v.sum := by
    simp only [u,v,List.sum_append,List.sum_replicate_nat]
    change p*weight p q 2 0+q*weight p q 2 2+r*f 1=h*f 1
    rw [raw_collision]
    change (p+q)*f 1+r*f 1=h*f 1
    rw [←Nat.add_mul,len]
  have eq := yes 2 u v support supportedV (by simpa [u,Nat.add_assoc] using len) (by simp [v]) sum
  have member : f 2∈u := by
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_replicate.mpr ⟨by omega,rfl⟩
  have contradicts : f 2=f 1 := List.eq_of_mem_replicate (eq.mem_iff.mp member)
  have lt := increases p q 2 1 2 hq hp (by decide) (by decide)
  exact (Nat.ne_of_gt lt) contradicts

theorem classification (p q : Nat) (hq : 0<q) (hp : q<p) (co : Nat.gcd p q=1) (h : Nat) :
    HasOrder p q h ↔ h<p+q := by
  constructor
  · intro valid
    by_cases small : h<p+q
    · exact small
    · exact False.elim (above p q h hq hp (by omega) valid)
  · exact below p q h hq hp co

end Erdos41.RawRationalOrders
#print axioms Erdos41.RawRationalOrders.classification
