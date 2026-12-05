prelude
import RamseyWelchExterior

namespace Erdos77WelchCentered

open Erdos77TripleEnergy (total total_add total_constant total_congr)
open Erdos77WelchExterior (outside exteriorPair exteriorFour deletion_loss)
open Erdos77Welch (dot four square_order_four)
open Erdos77WelchCells (phase)

private def pick (b x : Bool) : Int := if x=b then 1 else 0
private def bs (f : Bool → Int) := f false+f true

private def marked : List Nat → Nat → Bool
  | [], _ => false
  | z::zs,x => if z=x then true else marked zs x

private theorem outside_at (pins : List Nat) (f : Nat → Int) (x : Nat) :
    outside pins f x=(if marked pins x=true then 0 else f x) := by
  induction pins with
  | nil => rfl
  | cons z zs ih =>
    by_cases h : z=x
    · simp [outside,marked,h]
    · simp [outside,marked,h,ih]

private theorem square_cap {h D : Int} (bounds : -D≤h ∧ h≤D) (d0 : 0≤D) : h*h≤D*D := by
  have mono (t : Int) (t0 : 0≤t) (tD : t≤D) : t*t≤D*D :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right tD t0) (Int.mul_le_mul_of_nonneg_left tD d0)
  by_cases h0 : 0≤h
  · exact mono h h0 bounds.2
  · simpa only [Int.neg_mul_neg] using mono (-h) (by omega) (by omega)

private def weight2 (p q a b : Bool) : Int := if p=a ∧ q=b then 1 else 0
private def fold2 (f : Bool → Int) : Int := bs (fun p => f p)
private theorem swap2 (n : Nat) (f : Bool → Nat → Int) :
    fold2 (fun p => total n (f p))=total n (fun x => fold2 (fun p => f p x)) := by
  induction n with
  | zero => rfl
  | succ n ih => change fold2 (fun p => total n (f p)+f p n)=_+_; rw [←ih]; dsimp only [fold2,bs]; omega

private theorem point2 : ∀e a b : Bool,
    fold2 (fun p => weight2 p (e ^^ p) a b)=pick e (a ^^ b) := by decide

private theorem centered2 (n : Nat) (pins : List Nat) (a b : Nat → Bool) (L : Int)
    (cap : ∀p q, 4*total n (outside pins (fun x => weight2 p q (a x) (b x)))≤(n:Int)-(pins.length:Int)+L) :
    let h:=total n (fun x => phase (a x)*phase (b x))
    (-(L+(pins.length:Int))≤h ∧ h≤L+(pins.length:Int)) := by
  let z (x : Nat) := phase (a x)*phase (b x)
  let g (x : Nat) := ((a x) ^^ (b x))
  have bound (e : Bool) : 2*total n (fun x => pick e (g x))≤(n:Int)+L+(pins.length:Int) := by
    let f (p : Bool) (x : Nat) := outside pins (fun v =>
      weight2 p (e ^^ p) (a v) (b v)) x
    have le (p : Bool) : 4*total n (f p)≤(n:Int)-(pins.length:Int)+L := cap p (e ^^ p)
    have h : fold2 (fun p => 4*total n (f p))≤fold2 (fun _ => (n:Int)-(pins.length:Int)+L) :=
      (Int.add_le_add (le false) (le true))
    have a1 : fold2 (fun p => 4*total n (f p))=4*total n (fun x => outside pins (fun y => pick e (g y)) x) := by
      have scale : fold2 (fun p => 4*total n (f p))=4*fold2 (fun p => total n (f p)) := by
        simp only [fold2,bs,Int.mul_add]
      rw [scale,swap2]
      congr 1
      apply total_congr
      intro x _
      by_cases hit : marked pins x=true
      · simp [f,fold2,bs,outside_at,hit]
      · simp only [f,outside_at,if_neg hit]
        exact point2 e (a x) (b x)
    rw [a1] at h
    have cst : fold2 (fun _ => (n:Int)-(pins.length:Int)+L)=2*((n:Int)-(pins.length:Int)+L) := by
      dsimp only [fold2,bs]; omega
    rw [cst] at h
    have lost:=deletion_loss n pins (fun x => pick e (g x)) (fun x => by unfold pick; split <;> decide)
    change total n (fun x => pick e (g x))≤total n (fun x => outside pins (fun y => pick e (g y)) x)+(pins.length:Int) at lost
    omega
  have pos:=bound false
  have neg:=bound true
  have both : total n (fun x => pick false (g x))+total n (fun x => pick true (g x))=(n:Int) := by
    rw [←total_add]
    have pt (x : Nat) (_ : x<n) : pick false (g x)+pick true (g x)=1 := by cases g x <;> rfl
    rw [total_congr pt,total_constant,Int.mul_one]
  have diff : total n z+total n (fun x => pick true (g x))=total n (fun x => pick false (g x)) := by
    rw [←total_add]
    apply total_congr
    intro x _
    unfold g z
    cases a x <;> cases b x <;> rfl
  change -(L+(pins.length:Int))≤total n z ∧ total n z≤L+(pins.length:Int)
  omega

private def weight4 (p q r s a b c d : Bool) : Int := if p=a ∧ q=b ∧ r=c ∧ s=d then 1 else 0
private def fold4 (f : Bool → Bool → Bool → Int) : Int := bs (fun p => bs (fun q => bs (fun r => f p q r)))
private theorem swap4 (n : Nat) (f : Bool → Bool → Bool → Nat → Int) :
    fold4 (fun p q r => total n (f p q r))=total n (fun x => fold4 (fun p q r => f p q r x)) := by
  induction n with
  | zero => rfl
  | succ n ih => change fold4 (fun p q r => total n (f p q r)+f p q r n)=_+_; rw [←ih]; dsimp only [fold4,bs]; omega

private theorem point4 : ∀e a b c d : Bool,
    fold4 (fun p q r => weight4 p q r (((e ^^ p) ^^ q) ^^ r) a b c d)=pick e (((a ^^ b) ^^ c) ^^ d) := by decide

private theorem centered4 (n : Nat) (pins : List Nat) (a b c d : Nat → Bool) (L : Int)
    (cap : ∀p q r s, 16*total n (outside pins (fun x => weight4 p q r s (a x) (b x) (c x) (d x)))≤(n:Int)-(pins.length:Int)+L) :
    let h:=total n (fun x => (phase (a x)*phase (b x))*(phase (c x)*phase (d x)))
    (-(L+(pins.length:Int))≤h ∧ h≤L+(pins.length:Int)) := by
  let z (x : Nat) := (phase (a x)*phase (b x))*(phase (c x)*phase (d x))
  let g (x : Nat) := ((((a x) ^^ (b x)) ^^ (c x)) ^^ (d x))
  have bound (e : Bool) : 2*total n (fun x => pick e (g x))≤(n:Int)+L+(pins.length:Int) := by
    let f (p q r : Bool) (x : Nat) := outside pins (fun v =>
      weight4 p q r (((e ^^ p) ^^ q) ^^ r) (a v) (b v) (c v) (d v)) x
    have le (p q r : Bool) : 16*total n (f p q r)≤(n:Int)-(pins.length:Int)+L := cap p q r (((e ^^ p) ^^ q) ^^ r)
    have h : fold4 (fun p q r => 16*total n (f p q r))≤fold4 (fun _ _ _ => (n:Int)-(pins.length:Int)+L) :=
      (Int.add_le_add (Int.add_le_add (Int.add_le_add (le false false false) (le false false true)) (Int.add_le_add (le false true false) (le false true true))) (Int.add_le_add (Int.add_le_add (le true false false) (le true false true)) (Int.add_le_add (le true true false) (le true true true))))
    have a1 : fold4 (fun p q r => 16*total n (f p q r))=16*total n (fun x => outside pins (fun y => pick e (g y)) x) := by
      have scale : fold4 (fun p q r => 16*total n (f p q r))=16*fold4 (fun p q r => total n (f p q r)) := by
        simp only [fold4,bs,Int.mul_add]
      rw [scale,swap4]
      congr 1
      apply total_congr
      intro x _
      by_cases hit : marked pins x=true
      · simp [f,fold4,bs,outside_at,hit]
      · simp only [f,outside_at,if_neg hit]
        exact point4 e (a x) (b x) (c x) (d x)
    rw [a1] at h
    have cst : fold4 (fun _ _ _ => (n:Int)-(pins.length:Int)+L)=8*((n:Int)-(pins.length:Int)+L) := by
      dsimp only [fold4,bs]; omega
    rw [cst] at h
    have lost:=deletion_loss n pins (fun x => pick e (g x)) (fun x => by unfold pick; split <;> decide)
    change total n (fun x => pick e (g x))≤total n (fun x => outside pins (fun y => pick e (g y)) x)+(pins.length:Int) at lost
    omega
  have pos:=bound false
  have neg:=bound true
  have both : total n (fun x => pick false (g x))+total n (fun x => pick true (g x))=(n:Int) := by
    rw [←total_add]
    have pt (x : Nat) (_ : x<n) : pick false (g x)+pick true (g x)=1 := by cases g x <;> rfl
    rw [total_congr pt,total_constant,Int.mul_one]
  have diff : total n z+total n (fun x => pick true (g x))=total n (fun x => pick false (g x)) := by
    rw [←total_add]
    apply total_congr
    intro x _
    unfold g z
    cases a x <;> cases b x <;> cases c x <;> cases d x <;> rfl
  change -(L+(pins.length:Int))≤total n z ∧ total n z≤L+(pins.length:Int)
  omega

/-- With the correct numbers of available columns n−2 and n−4, the only
puncture penalty is four in the signed moment, independent of the 16 patterns. -/
theorem pair_or_four {n : Nat} (hn : 9≤n) (a : Nat → Nat → Bool) (L : Int)
    (l0 : 0≤L) (large : 4*((L+4)*(L+4))≤(n:Int)) :
    (∃i, i<n ∧ ∃j, j<n ∧ i≠j ∧ ∃p q, (n:Int)-2+L<4*exteriorPair n a i j p q) ∨
    (∃u, u<n-2 ∧ ∃v, v<n-2 ∧ u≠v ∧ ∃p q r s,
      (n:Int)-4+L<16*exteriorFour n a 0 (u+2) 1 (v+2) p q r s) := by
  by_cases bad : ∃i, i<n ∧ ∃j, j<n ∧ i≠j ∧ ∃p q, (n:Int)-2+L<4*exteriorPair n a i j p q
  · exact Or.inl bad
  apply Or.inr
  let D:=L+4
  let A (i x : Nat) := phase (a i x)
  have d0 : 0≤D := by dsimp [D]; omega
  have sg (i : Nat) (_ : i<n) (x : Nat) (_ : x<n) : A i x=1 ∨ A i x= -1 := by unfold A; cases a i x <;> decide
  have pair (i : Nat) (hi : i<n) (j : Nat) (hj : j<n) (ne : i≠j) : dot n (A i) (A j)*dot n (A i) (A j)≤D*D := by
    have cap (p q : Bool) : 4*exteriorPair n a i j p q≤(n:Int)-2+L := by
      by_cases h : (n:Int)-2+L<4*exteriorPair n a i j p q
      · exact (bad ⟨i,hi,j,hj,ne,p,q,h⟩).elim
      · omega
    have h:=centered2 n [i,j] (a i) (a j) L cap
    change -(L+2)≤dot n (A i) (A j) ∧ dot n (A i) (A j)≤L+2 at h
    apply square_cap _ d0
    dsimp only [D]
    omega
  obtain ⟨u,hu,v,hv,ne,big⟩:=square_order_four hn A (D*D) (Int.mul_nonneg d0 d0) large sg pair
  refine ⟨u,hu,v,hv,ne,?_⟩
  apply Classical.byContradiction
  intro no
  have cap (p q r s : Bool) : 16*exteriorFour n a 0 (u+2) 1 (v+2) p q r s≤(n:Int)-4+L := by
    by_cases h : (n:Int)-4+L<16*exteriorFour n a 0 (u+2) 1 (v+2) p q r s
    · exact (no ⟨p,q,r,s,h⟩).elim
    · omega
  have h:=centered4 n [0,u+2,1,v+2] (a 0) (a (u+2)) (a 1) (a (v+2)) L cap
  have b : four n A 0 (u+2) 1 (v+2)*four n A 0 (u+2) 1 (v+2)≤D*D := square_cap h d0
  omega

/-- The moment of an arbitrary distinct pair is controlled by its four
centered exterior color cells, with the exact two-column puncture allowance. -/
theorem pair_sign_bounds (n : Nat) (a : Nat → Nat → Bool) (i j : Nat) (L : Int)
    (cap : ∀p q, 4*exteriorPair n a i j p q≤(n:Int)-2+L) :
    let h:=dot n (fun x => phase (a i x)) (fun x => phase (a j x))
    (-(L+2)≤h ∧ h≤L+2) := centered2 n [i,j] (a i) (a j) L cap

end Erdos77WelchCentered

#print axioms Erdos77WelchCentered.pair_or_four

#print axioms Erdos77WelchCentered.pair_sign_bounds
