module
prelude
public import RationalPerturbationBounds
public import RawRationalOrders
public import RationalFloorOrder

@[expose] public section
namespace Erdos41.RationalPerturbationTails
open RationalPowerEndpoints RationalPowerOrder RationalPerturbationBounds

private theorem ordered_diff (s u v b : Nat) (hs : 0<s) (vu : v≤u) (bound : s*u≤s*v+b) :
    u-v≤b := by
  have eqn : s*v+s*(u-v)=s*u := by rw [←Nat.mul_add,Nat.add_sub_of_le vu]
  have sub := Nat.le_mul_of_pos_left (u-v) hs
  omega

private theorem absdiff (s u v b : Nat) (hs : 0<s) (pos : s*u≤s*v+b) (neg : s*v≤s*u+b) :
    ((u:Int)-(v:Int)).natAbs≤b := by
  by_cases vu : v≤u
  · rw [←Int.ofNat_sub vu,Int.natAbs_natCast]
    exact ordered_diff s u v b hs vu pos
  · have uv : u≤v := by omega
    have flip : (u:Int)-(v:Int) = -((v:Int)-(u:Int)) := by omega
    rw [flip,Int.natAbs_neg,←Int.ofNat_sub uv,Int.natAbs_natCast]
    exact ordered_diff s v u b hs uv neg

def cutoff (p q h E first : Nat) :=
  first+(UniformRationalSeparation.factor p q (2*h)*(2*h*E)+1)*q

private theorem escapes (p q L m D : Nat) (hq : 0<q) (hp : q<p) (big : (L+1)*q≤m) (mD : m≤D) :
    L*q^D < p^m*q^(D-m) := by
  have step : (L+1)*q^m≤p^m := by
    apply Nat.le_of_mul_le_mul_left (c:=q) _ hq
    calc
      _ = ((L+1)*q)*q^m := by ac_rfl
      _ ≤ (q+m)*q^m := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := RationalFloorOrder.linear_growth p q hp m
  have win : L*q^m<p^m := by
    have lt:=Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self L) (Nat.pow_pos hq (n:=m))
    exact Nat.lt_of_lt_of_le lt step
  have pow : q^D=q^m*q^(D-m) :=
    (congrArg (fun k => q^k) (Nat.add_sub_of_le mD).symm).trans (Nat.pow_add ..)
  rw [pow,←Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right win (Nat.pow_pos hq)

private theorem rounded_bound (p q s r E first D h : Nat) (a : Nat → Nat)
    (fits : Fits p q s r E first a) (hs : 0<s) (xs ys : List Nat)
    (rx : ∀ i∈xs, first≤i ∧ i≤D) (ry : ∀ i∈ys, first≤i ∧ i≤D)
    (sz : xs.length+ys.length≤2*h) (same : (xs.map a).sum=(ys.map a).sum) :
    ((((xs.map (weight p q D)).sum : Nat) : Int)-(((ys.map (weight p q D)).sum : Nat) : Int)).natAbs≤
      (2*h*E)*q^D := by
  have x:=sum_fits p q s r E first D a fits xs rx
  have y:=sum_fits p q s r E first D a fits ys ry
  rw [same] at x
  have err : xs.length*(E*q^D)+ys.length*(E*q^D)≤(2*h*E)*q^D := by
    rw [←Nat.add_mul,Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ sz
  apply absdiff s _ _ _ hs <;> omega

/-- A common-denominator error bound for finite equal sums suffices for
an explicit B_h tail, without prescribing how the sequence is generated. -/
theorem of_raw_error (p q E first h : Nat) (a : Nat → Nat) (hq : 0<q) (hp : q<p)
    (co : Nat.gcd p q=1) (small : h<p+q)
    (error : ∀ (D : Nat) (xs ys : List Nat), (∀ i∈xs,first≤i ∧ i≤D) →
      (∀ i∈ys,first≤i ∧ i≤D) → xs.length+ys.length≤2*h → (xs.map a).sum=(ys.map a).sum →
      ((((xs.map (weight p q D)).sum : Nat) : Int)-(((ys.map (weight p q D)).sum : Nat) : Int)).natAbs≤
        (2*h*E)*q^D) : BH h (tail a (cutoff p q h E first)) := by
  let m:=cutoff p q h E first
  let K:=2*h
  let F:=UniformRationalSeparation.factor p q K
  have fm : first≤m := Nat.le_add_right ..
  apply IndexedBH.of_disjoint h (fun i => m≤i) a
  intro xs ys ne len bal left right dis same
  have inhabited : xs++ys≠[] := by simp [ne]
  let D:=(xs++ys).max inhabited
  have upper (i : Nat) (hi : i∈xs++ys) : i≤D := List.le_max_of_mem hi
  have rx (i : Nat) (hi : i∈xs) : m≤i ∧ i≤D := ⟨left i hi,upper i (List.mem_append_left ys hi)⟩
  have ry (i : Nat) (hi : i∈ys) : m≤i ∧ i≤D := ⟨right i hi,upper i (List.mem_append_right xs hi)⟩
  have unequal : (xs.map (weight p q D)).sum≠(ys.map (weight p q D)).sum := by
    intro eq
    have lower := (RationalPowerRelations.budget p q D xs ys hq hp co inhabited upper dis eq).2 bal
    omega
  have size : xs.length+ys.length≤K := by dsimp [K]; omega
  have lo:=difference_bound p q K m D xs ys hq hp size rx ry unequal
  have hi:=error D xs ys
    (fun i hi => ⟨Nat.le_trans fm (rx i hi).1,(rx i hi).2⟩)
    (fun i hi => ⟨Nat.le_trans fm (ry i hi).1,(ry i hi).2⟩) size same
  have moved := Nat.le_trans lo (Nat.mul_le_mul_left F hi)
  obtain ⟨i,mem⟩ := List.exists_mem_of_ne_nil xs ne
  have d:=rx i mem
  have break_ := escapes p q (F*(2*h*E)) m D hq hp (Nat.le_add_left ..) (Nat.le_trans d.1 d.2)
  rw [←Nat.mul_assoc] at moved
  exact (Nat.not_lt_of_ge moved) break_

/-- Every integer sequence with a fixed bounded error from a positive
rational multiple of (p/q)^n has an explicit order-h tail for h<p+q. -/
theorem below (p q s r E first h : Nat) (a : Nat → Nat) (hq : 0<q) (hp : q<p)
    (co : Nat.gcd p q=1) (hs : 0<s) (small : h<p+q) (fits : Fits p q s r E first a) :
    BH h (tail a (cutoff p q h E first)) := by
  exact of_raw_error p q E first h a hq hp co small
    (fun D => rounded_bound p q s r E first D h a fits hs)

end Erdos41.RationalPerturbationTails
#print axioms Erdos41.RationalPerturbationTails.of_raw_error
#print axioms Erdos41.RationalPerturbationTails.below
