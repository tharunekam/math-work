prelude
import RamseyPositiveScale
import RamseyWelchCentered

namespace Erdos77MonochromeFour

open Erdos77Welch (dot four)
open Erdos77WelchCells (phase)
open Erdos77WelchExterior (outside exteriorPair exteriorFour deletion_loss)
open Erdos77TripleEnergy (total total_add total_scale total_congr total_constant)

private def mono (s a b c d : Bool) : Int := if s=a ∧ s=b ∧ s=c ∧ s=d then 1 else 0

private theorem point : ∀a b c d : Bool,
    8*(mono false a b c d+mono true a b c d)=1+
      phase a*phase b+phase a*phase c+phase a*phase d+phase b*phase c+
      phase b*phase d+phase c*phase d+(phase a*phase b)*(phase c*phase d) := by decide

private theorem mono_indicator : ∀a b c d : Bool, mono false a b c d+mono true a b c d≤1 := by decide

private theorem cut_add (pins : List Nat) (f g : Nat → Int) (x : Nat) :
    outside pins (fun z => f z+g z) x=outside pins f x+outside pins g x := by
  induction pins with
  | nil => rfl
  | cons i is ih => by_cases h : i=x <;> simp [outside,h,ih]

/-- Eight times the total of the two monochromatic four-pin cells contains
the six pair correlations and the fourth correlation. Puncturing four columns
loses at most four measured vertices across both colors together. -/
theorem monochrome_identity_lower (n : Nat) (a : Nat → Nat → Bool) (i j k l : Nat) :
    let A u x:=phase (a u x)
    let H u v:=dot n (A u) (A v)
    (n:Int)+H i j+H i k+H i l+H j k+H j l+H k l+four n A i j k l ≤
      8*(exteriorFour n a i j k l false false false false+exteriorFour n a i j k l true true true true+4) := by
  let A (u x : Nat):=phase (a u x)
  let H (u v : Nat):=dot n (A u) (A v)
  let F (s : Bool) (x : Nat) := mono s (a i x) (a j x) (a k x) (a l x)
  let R (s : Bool) := total n (F s)
  let E (s : Bool) := exteriorFour n a i j k l s s s s
  have id:=total_congr (fun x (_ : x<n) => point (a i x) (a j x) (a k x) (a l x))
  simp only [total_scale,total_add,total_constant,Int.mul_one] at id
  change 8*(R false+R true)=(n:Int)+H i j+H i k+H i l+H j k+H j l+H k l+four n A i j k l at id
  have lost:=deletion_loss n [i,j,k,l] (fun x => F false x+F true x)
    (fun x => mono_indicator (a i x) (a j x) (a k x) (a l x))
  have eq : total n (outside [i,j,k,l] (fun x => F false x+F true x))=E false+E true := by
    change _=total n (outside [i,j,k,l] (F false))+total n (outside [i,j,k,l] (F true))
    rw [←total_add]
    exact total_congr (fun x _ => cut_add [i,j,k,l] (F false) (F true) x)
  rw [total_add,eq] at lost
  change R false+R true≤E false+E true+4 at lost
  change _≤8*(E false+E true+4)
  rw [←id]
  omega

/-- At every sufficiently large order, uniformly bounded mixed pair cells
force an oversized pure-color common neighborhood of four distinct pins.
The four pins themselves may have either color on their six internal edges. -/
theorem pair_or_pure_four {n : Nat} (a : Nat → Nat → Bool) (L : Int) (l0 : 0≤L)
    (large : 8*((7*L+40)*(7*L+40))≤(n:Int)) :
    (∃i, i<n ∧ ∃j, j<n ∧ i≠j ∧ ∃p q, (n:Int)-2+L<4*exteriorPair n a i j p q) ∨
    (∃s, 2*s≤n ∧ ∃i, i<s ∧ ∃j, j<s ∧ ∃k, k<s ∧ ∃l, l<s ∧ i≠k ∧ j≠l ∧
      ∃p : Bool, (n:Int)-4+L<16*exteriorFour n a i (s+j) k (s+l) p p p p) := by
  by_cases bad : ∃i, i<n ∧ ∃j, j<n ∧ i≠j ∧ ∃p q, (n:Int)-2+L<4*exteriorPair n a i j p q
  · exact Or.inl bad
  apply Or.inr
  let D:=7*L+40
  let K:=L+2
  let s:=n/2
  let A (u x : Nat) := phase (a u x)
  let H (u v : Nat) := dot n (A u) (A v)
  have dmin : 10≤D := by dsimp only [D]; omega
  have dd : D≤D*D := by
    have h:=Int.mul_le_mul_of_nonneg_right (show 1≤D by omega) (show 0≤D by omega)
    simpa only [Int.one_mul] using h
  change 8*(D*D)≤(n:Int) at large
  have nn : 9≤n := by omega
  have hs : 0<s := by dsimp only [s]; omega
  have lb : 4*(D*D)≤(s:Int) := by dsimp only [s]; omega
  have lo : 2*s≤n := by dsimp only [s]; omega
  have hi : n≤3*s := by dsimp only [s]; omega
  have bounds (u : Nat) (hu : u<n) (v : Nat) (hv : v<n) (ne : u≠v) : -K≤H u v ∧ H u v≤K := by
    apply Erdos77WelchCentered.pair_sign_bounds n a u v L
    intro p q
    by_cases h : (n:Int)-2+L<4*exteriorPair n a u v p q
    · exact (bad ⟨u,hu,v,hv,ne,p,q,h⟩).elim
    · omega
  have sg (u : Nat) (_ : u<2*s) (x : Nat) (_ : x<n) : A u x=1 ∨ A u x= -1 := by
    unfold A; cases a u x <;> decide
  have cap (u : Nat) (hu : u<2*s) (v : Nat) (hv : v<2*s) (ne : u≠v) : dot n (A u) (A v)≤D := by
    have h:=(bounds u (by omega) v (by omega) ne).2
    change H u v≤D
    dsimp only [K,D] at *
    omega
  obtain ⟨i,ii,j,jj,k,kk,l,ll,ik,jl,ex⟩:=Erdos77OneSided.positive_four_at_large_order hs A D dmin lb lo hi sg cap
  refine ⟨s,lo,i,ii,j,jj,k,kk,l,ll,ik,jl,?_⟩
  have h01:=(bounds i (by omega) (s+j) (by omega) (by omega)).1
  have h02:=(bounds i (by omega) k (by omega) ik).1
  have h03:=(bounds i (by omega) (s+l) (by omega) (by omega)).1
  have h12:=(bounds (s+j) (by omega) k (by omega) (by omega)).1
  have h13:=(bounds (s+j) (by omega) (s+l) (by omega) (by omega)).1
  have h23:=(bounds k (by omega) (s+l) (by omega) (by omega)).1
  have id:=monochrome_identity_lower n a i (s+j) k (s+l)
  change (n:Int)+H i (s+j)+H i k+H i (s+l)+H (s+j) k+H (s+j) (s+l)+H k (s+l)+four n A i (s+j) k (s+l)≤_ at id
  by_cases yes : (n:Int)-4+L<16*exteriorFour n a i (s+j) k (s+l) true true true true
  · exact ⟨true,yes⟩
  · refine ⟨false,?_⟩
    dsimp only [K,D] at *
    omega

end Erdos77MonochromeFour

#print axioms Erdos77MonochromeFour.monochrome_identity_lower
#print axioms Erdos77MonochromeFour.pair_or_pure_four
