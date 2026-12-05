module
prelude
public import UniformRationalSeparation

@[expose] public section
namespace Erdos41.RationalPerturbationBounds
open RationalPowerEndpoints SignedRationalPowers

def tagged (b : Bool) (i : Nat) : Atom := ⟨i,b⟩

private theorem signed_sum (p q D : Nat) (b : Bool) (xs : List Nat) :
    raw p q D (xs.map (tagged b)) =
    if b then (((xs.map (weight p q D)).sum : Nat) : Int) else -(((xs.map (weight p q D)).sum : Nat) : Int) := by
  induction xs with
  | nil => cases b <;> simp [raw]
  | cons x xs ih =>
    change value p q D (tagged b x) + raw p q D (xs.map (tagged b)) = _
    cases b <;> simp [ih,tagged,value,Int.neg_add,Int.natCast_add]

theorem difference_bound (p q K m D : Nat) (xs ys : List Nat)
    (hq : 0<q) (hp : q<p) (size : xs.length+ys.length≤K)
    (rx : ∀ i∈xs, m≤i ∧ i≤D) (ry : ∀ i∈ys, m≤i ∧ i≤D)
    (ne : (xs.map (weight p q D)).sum ≠ (ys.map (weight p q D)).sum) :
    p^m*q^(D-m)≤UniformRationalSeparation.factor p q K *
      ((((xs.map (weight p q D)).sum : Nat) : Int) - (((ys.map (weight p q D)).sum : Nat) : Int)).natAbs := by
  let row := xs.map (tagged true) ++ ys.map (tagged false)
  have diff : raw p q D row = (((xs.map (weight p q D)).sum : Nat) : Int) -
      (((ys.map (weight p q D)).sum : Nat) : Int) := by
    change ((List.map _ (_ ++ _)).sum : Int)=_
    rw [List.map_append,List.sum_append]
    change raw p q D (xs.map (tagged true))+raw p q D (ys.map (tagged false))=_
    simp [signed_sum,Int.sub_eq_add_neg]
  rw [←diff]
  apply UniformRationalSeparation.bound p q K m D row hq hp (by simpa [row] using size)
  · intro u hu
    rcases List.mem_append.mp hu with pos|neg
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp pos
      exact rx i hi
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp neg
      exact ry i hi
  · rw [diff]
    omega

/-- Error at most E/r from the rational multiple (s/r)(p/q)^n,
expressed without divisions in the integers. -/
def Fits (p q s r E first : Nat) (a : Nat → Nat) : Prop :=
  ∀ n,first≤n → r*a n*q^n≤s*p^n+E*q^n ∧ s*p^n≤r*a n*q^n+E*q^n

private theorem one (p q s r E first D n : Nat) (a : Nat → Nat)
    (fits : Fits p q s r E first a) (lower : first≤n) (upper : n≤D) :
    (r*q^D)*a n≤s*weight p q D n+E*q^D ∧
    s*weight p q D n≤(r*q^D)*a n+E*q^D := by
  have h:=fits n lower
  have u:=Nat.mul_le_mul_right (q^(D-n)) h.1
  have v:=Nat.mul_le_mul_right (q^(D-n)) h.2
  have pow : q^D=q^n*q^(D-n) :=
    (congrArg (fun j => q^j) (Nat.add_sub_of_le upper).symm).trans (Nat.pow_add ..)
  have left : (r*q^D)*a n=(r*a n*q^n)*q^(D-n) := by rw [pow]; ac_rfl
  have right : s*weight p q D n=(s*p^n)*q^(D-n) := by simp only [weight]; ac_rfl
  have err : E*q^D=E*q^n*q^(D-n) := by rw [pow]; ac_rfl
  rw [left,right,err]
  simpa only [Nat.add_mul] using And.intro u v

theorem sum_fits (p q s r E first D : Nat) (a : Nat → Nat)
    (fits : Fits p q s r E first a) (xs : List Nat)
    (range : ∀ n∈xs, first≤n ∧ n≤D) :
    (r*q^D)*(xs.map a).sum ≤ s*(xs.map (weight p q D)).sum + xs.length*(E*q^D) ∧
    s*(xs.map (weight p q D)).sum ≤ (r*q^D)*(xs.map a).sum + xs.length*(E*q^D) := by
  induction xs with
  | nil => simp
  | cons n xs ih =>
    have rn:=range n (by simp)
    have x:=one p q s r E first D n a fits rn.1 rn.2
    have more:=ih (fun i hi => range i (List.mem_cons_of_mem n hi))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.succ_mul]
    omega

end Erdos41.RationalPerturbationBounds
#print axioms Erdos41.RationalPerturbationBounds.difference_bound
#print axioms Erdos41.RationalPerturbationBounds.sum_fits
