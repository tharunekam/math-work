module
prelude
public import RationalDefectPowers
public import RationalPerturbationOrders

@[expose] public section
namespace Erdos41.RationalDefectOrders
open RationalDefectPowers RationalPowerEndpoints RationalPowerOrder

private theorem sum_compare (p q T : Nat) (a : Nat → Nat) (hp : q<p) (ds : Defect p q T 0 a)
    (high : T<a 0) (D : Nat) (xs : List Nat) (bounded : ∀ i∈xs,i≤D) :
    p^D*(xs.map a).sum≤a D*(xs.map (weight p q D)).sum+xs.length*(T*p^D) ∧
    a D*(xs.map (weight p q D)).sum≤p^D*(xs.map a).sum+xs.length*(T*p^D) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have one:=compare p q T a hp ds high D i (bounded i (by simp))
    have tail_:=ih (fun j hj => bounded j (List.mem_cons_of_mem i hj))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.succ_mul]
    omega

private theorem remove_scale (d u v K : Nat) (hd : 0<d) (l : d*u≤d*v+d*K) (r : d*v≤d*u+d*K) :
    ((u : Int)-(v : Int)).natAbs≤K := by
  rw [←Nat.mul_add] at l r
  have uv:=Nat.le_of_mul_le_mul_left l hd
  have vu:=Nat.le_of_mul_le_mul_left r hd
  by_cases order : v≤u
  · rw [←Int.ofNat_sub order,Int.natAbs_natCast]
    omega
  · have flip : (u:Int)-(v:Int) = -((v:Int)-(u:Int)) := by omega
    rw [flip,Int.natAbs_neg,←Int.ofNat_sub (Nat.le_of_lt (Nat.lt_of_not_ge order)),Int.natAbs_natCast]
    omega

theorem below (p q T h : Nat) (a : Nat → Nat) (hq : 0<q) (hp : q<p)
    (co : Nat.gcd p q=1) (small : h<p+q) (ds : Defect p q T 0 a) (high : T<a 0) :
    BH h (tail a (RationalPerturbationTails.cutoff p q h T 0)) := by
  apply RationalPerturbationTails.of_raw_error p q T 0 h a hq hp co small
  intro D xs ys rx ry size same
  have lx:=sum_compare p q T a hp ds high D xs (fun i hi => (rx i hi).2)
  have ly:=sum_compare p q T a hp ds high D ys (fun i hi => (ry i hi).2)
  rw [same] at lx
  have amp:=amplitude_lower p q T a hp ds high D
  have positive := (increasing p q T 0 a hp ds high D (Nat.zero_le _)).1
  have error : xs.length*(T*p^D)+ys.length*(T*p^D)≤a D*((2*h*T)*q^D) := by
    calc
      _ = (xs.length+ys.length)*(T*p^D) := (Nat.add_mul ..).symm
      _ ≤ (2*h)*(T*p^D) := Nat.mul_le_mul_right _ size
      _ = (2*h*T)*p^D := (Nat.mul_assoc ..).symm
      _ ≤ (2*h*T)*(a D*q^D) := Nat.mul_le_mul_left _ amp
      _ = _ := by ac_rfl
  apply remove_scale (a D) _ _ _ (by omega) <;> omega

/-- A bounded-error rational linear recurrence on the positive escape
branch has exactly the same additive orders as its associated powers. -/
theorem classification (p q T h : Nat) (a : Nat → Nat) (hq : 0<q) (hp : q<p)
    (co : Nat.gcd p q=1) (ds : Defect p q T 0 a) (high : T<a 0) :
    (∃ m, BH h (tail a m)) ↔ h<p+q := by
  constructor
  · rintro ⟨m,good⟩
    by_cases small : h<p+q
    · exact small
    · have increasing' (i j : Nat) (_ : 0≤i) (lt : i<j) : a i<a j := by
        induction j with
        | zero => omega
        | succ j ih =>
          by_cases equal : i=j
          · subst j; exact (increasing p q T 0 a hp ds high i (Nat.zero_le _)).2
          · exact Nat.lt_trans (ih (by omega)) (increasing p q T 0 a hp ds high j (Nat.zero_le _)).2
      have excluded:=bounded_defect_excludes a p q T 0 (by omega) increasing' ds m
      have anchor : tail a m (a m) := ⟨m,Nat.le_refl _,rfl⟩
      exact False.elim (excluded (RationalPerturbationOrders.downward _ _ anchor h (p+q) (by omega) good))
  · exact fun small => ⟨_,below p q T h a hq hp co small ds high⟩

end Erdos41.RationalDefectOrders
#print axioms Erdos41.RationalDefectOrders.below
#print axioms Erdos41.RationalDefectOrders.classification
