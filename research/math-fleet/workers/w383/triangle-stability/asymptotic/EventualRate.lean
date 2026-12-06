import DyadicRate
import FourRowPeak

namespace Rule30TriangleAsymptotic
open Rule30TriangleSum Rule30FourRows

def exponentThreshold (a b : Nat) :=
  let k:=28*a+2
  max ((2*(k+1))*(2^21*(k+1)^2)) (b*(6*k^2*(k+1)+377*(k+1)^2))

theorem dyadic_after (G : Nat → Int)
    (charge : ∀s n,6*(s:Int)*((n-Rule30TriangleLog.burnIn s:Nat):Int)≤14*G n+202*(n:Int)+175)
    (a b : Nat) (less : 14*a<3*b) :
    ∀q n,exponentThreshold a b≤q → 2^q≤n → (a:Int)*(q:Int)*(n:Int)≤(b:Int)*G n := by
  let k:=28*a+2
  let D:=2*(k+1)
  let C:=6*k^2*(k+1)+377*(k+1)^2
  let L:=2^21*(k+1)^2
  intro q n late scale
  change max (D*L) (b*C)≤q at late
  have bigq : D*L≤q := le_trans (Nat.le_max_left _ _) late
  have absorb : b*C≤q := le_trans (Nat.le_max_right _ _) late
  let l:=q/D
  have dp : 0<D := by dsimp [D]; positivity
  have divEq:=Nat.mod_add_div q D
  have modLt:=Nat.mod_lt q dp
  change q%D+D*l=q at divEq
  have lo : D*l≤q := by omega
  have hi : q≤D*l+D := by omega
  have idx : L≤l := by
    apply Classical.byContradiction
    intro low
    have bad : D*(l+1)≤D*L := Nat.mul_le_mul_left D (by omega)
    rw [Nat.mul_succ] at bad
    omega
  have blockStart : 2^(2*(k+1)*l)≤n := le_trans (Nat.pow_le_pow_right (by decide) lo) scale
  have core:=dyadic_block G charge k l n idx blockStart
  have one : 1≤n := by have pos : 0<2^q := by positivity; omega
  have ihi : (q:Int)≤2*((k:Int)+1)*(l:Int)+2*((k:Int)+1) := by
    change q≤2*(k+1)*l+2*(k+1) at hi
    exact_mod_cast hi
  have highScale:=mul_le_mul_of_nonneg_right ihi (show (0:Int)≤3*(b:Int)*(k:Int)^2*(n:Int) by positivity)
  have highCore:=mul_le_mul_of_nonneg_left core (show (0:Int)≤(b:Int)*((k:Int)+1) by positivity)
  have ione : (1:Int)≤(n:Int) := by exact_mod_cast one
  have last:=mul_le_mul_of_nonneg_left ione
    (show (0:Int)≤175*(b:Int)*((k:Int)+1)^2 by positivity)
  have iabsorb : (b:Int)*(6*(k:Int)^2*((k:Int)+1)+377*((k:Int)+1)^2)≤(q:Int) := by
    dsimp [C] at absorb
    exact_mod_cast absorb
  have budget:=mul_le_mul_of_nonneg_right iabsorb (show (0:Int)≤(n:Int) by positivity)
  have margin : 14*(a:Int)*((k:Int)+1)^2+1≤3*(b:Int)*(k:Int)^2 := by
    have h : 14*(a:Int)+1≤3*(b:Int) := by exact_mod_cast less
    have m:=mul_le_mul_of_nonneg_right h (show (0:Int)≤(k:Int)^2 by positivity)
    have e : (k:Int)=28*(a:Int)+2 := by dsimp [k]; push_cast; ring
    rw [e] at m ⊢
    nlinarith only [m,show (0:Int)≤(a:Int) by positivity]
  have factor:=mul_le_mul_of_nonneg_right margin
    (show (0:Int)≤(q:Int)*(n:Int) by positivity)
  have endI : (14*((k:Int)+1)^2)*((a:Int)*(q:Int)*(n:Int))≤
      (14*((k:Int)+1)^2)*((b:Int)*G n) := by
    nlinarith only [highScale,highCore,last,budget,factor]
  apply Classical.byContradiction
  intro wrong
  have rev:=mul_lt_mul_of_pos_left (lt_of_not_ge wrong) (show (0:Int)<14*((k:Int)+1)^2 by positivity)
  omega

theorem dyadic_eventually (G : Nat → Int)
    (charge : ∀s n,6*(s:Int)*((n-Rule30TriangleLog.burnIn s:Nat):Int)≤14*G n+202*(n:Int)+175)
    (a b : Nat) (less : 14*a<3*b) :
    ∃Q : Nat,∀q n,Q≤q → 2^q≤n → (a:Int)*(q:Int)*(n:Int)≤(b:Int)*G n :=
  ⟨exponentThreshold a b,dyadic_after G charge a b less⟩

theorem uniform_floor_logarithm (a b : Nat) (less : 14*a<3*b) :
    ∃T : Nat,∀ x : Nat → Int → Bool,
      (∀t z,x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1))) →
      (∀z : Int,z<0 → x 0 z=false) → ∀n, T≤n →
      (a:Int)*(n.log2:Int)*(n:Int)≤(b:Int)*(5*(mass x n:Int)-2*(n:Int)^2) := by
  refine ⟨2^(exponentThreshold a b),?_⟩
  intro x law blank n hn
  have nz : n≠0 := by have h : 0<2^(exponentThreshold a b) := by positivity; omega
  exact dyadic_after _ (improved_triangle x law blank) a b less n.log2 n ((Nat.le_log2 nz).mpr hn)
    (Nat.log2_self_le nz)

theorem singleton_dyadic_eventually (a b : Nat) (less : 14*a<3*b) :
    ∃Q : Nat,∀q n,Q≤q → 2^q≤n →
      (a:Int)*(q:Int)*(n:Int)≤(b:Int)*(5*(mass Rule30.state n:Int)-2*(n:Int)^2) := by
  exact dyadic_eventually _ Rule30.singleton_improved_triangle a b less

end Rule30TriangleAsymptotic
#print axioms Rule30TriangleAsymptotic.dyadic_after
#print axioms Rule30TriangleAsymptotic.uniform_floor_logarithm
#print axioms Rule30TriangleAsymptotic.dyadic_eventually
#print axioms Rule30TriangleAsymptotic.singleton_dyadic_eventually
