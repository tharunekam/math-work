import Mathlib.NumberTheory.LSeries.PrimesInAP
import PrimeSquareUnitary

namespace SunA154258.PrimeSquareUnitary
open PrimeSquareGap

/-- At least k distinct prime factors above B, all proper. -/
def Many (B k n : ℕ) : Prop :=
  ∃ ps : Finset ℕ, ps.card=k ∧ ∀ q∈ps, q.Prime ∧ B<q ∧ q∣n ∧ q<n

private theorem grow_count {B k H x n : ℕ} (hx : 1<x) (base : x∣H)
    (before : Many B k x) (change : Step (B.factorial*H) x n) : Many B (k+1) n := by
  classical
  obtain ⟨ps,count,old⟩ := before
  obtain ⟨t,tall,eq,co,_⟩ := change
  obtain ⟨p,prime,pt⟩ := Nat.exists_prime_and_dvd (n:=t) (by omega)
  have avoid : ¬p∣B.factorial*H := fun hd => prime.ne_one (Nat.gcd_eq_one_iff.mp co p pt hd)
  have big : B<p := by
    by_contra h
    exact avoid (Nat.dvd_mul_right_of_dvd (Nat.dvd_factorial prime.pos (by omega : p≤B)) _)
  have hprod : H∣B.factorial*H := Nat.dvd_mul_left _ _
  have fresh : p∉ps := fun mem => avoid (((old p mem).2.2.1.trans base).trans hprod)
  have xlt : x<n := by
    rw [eq]
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left tall (show 0<x by omega)
  have tlt : t<n := by
    rw [eq]
    simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hx (show 0<t by omega)
  have xd : x∣n := by rw [eq]; exact Nat.dvd_mul_right x t
  have td : t∣n := by rw [eq]; exact Nat.dvd_mul_left t x
  refine ⟨insert p ps,by rw [Finset.card_insert_of_notMem fresh,count],?_⟩
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | mem
  · exact ⟨prime,big,pt.trans td,lt_of_le_of_lt (Nat.le_of_dvd (by omega) pt) tlt⟩
  · obtain ⟨pr,large,factor,lt⟩ := old q mem
    exact ⟨pr,large,factor.trans xd,lt_trans lt xlt⟩

private theorem progressions (q a X : ℕ) (positive : q≠0) (unit : a.Coprime q) :
    ∃ p, X<p ∧ Prime p ∧ p%q=a%q := by
  obtain ⟨p,large,prime,res⟩ := Nat.forall_exists_prime_gt_and_modEq X positive unit
  exact ⟨p,large,Nat.prime_def.mp prime,res⟩

/-- In any prescribed reduced progression, arbitrarily large prime squares
have k distinct large proper prime factors at every noncentral position on both
sides of any prescribed finite window. -/
theorem many_two_sided (B L k M r X : ℕ) (mpos : 0<M) (unit : r.Coprime M) :
    ∃ m, X+L+M+B.factorial+2<m ∧ m.Prime ∧ m≡r [MOD M] ∧
      ∀ d, 0<d → d≤L → Many B k (m*m-d) ∧ Many B k (m*m+d) := by
  classical
  induction k with
  | zero =>
    obtain ⟨m,large,prime,res⟩ := Nat.forall_exists_prime_gt_and_modEq
      (X+L+M+B.factorial+2) mpos.ne' unit
    have empty (n : ℕ) : Many B 0 n := ⟨∅,rfl,by simp⟩
    exact ⟨m,large,prime,res,fun d _ _ => ⟨empty (m*m-d),empty (m*m+d)⟩⟩
  | succ k ih =>
    obtain ⟨a,large,prime,res,previous⟩ := ih
    have cp := Nat.prime_def.mp prime
    have small : L+2<a := by omega
    have below (s : ℕ) (pos : 0<s) (lt : s<a) : a.Coprime s := by
      apply Nat.gcd_eq_one_iff.mpr
      intro d da ds
      rcases cp.2 d da with one | same
      · exact one
      · have le:=Nat.le_of_dvd pos ds
        omega
    obtain ⟨m,top,_,mp,mr,steps⟩ := two_sided progressions a L B.factorial M
      (X+L+M+B.factorial+2) cp small (Nat.factorial_pos _) mpos
      (below _ (Nat.factorial_pos _) (by omega)) (below _ mpos (by omega))
    refine ⟨m,top,Nat.prime_def.mpr mp,mr.trans res,?_⟩
    intro d pos le
    obtain ⟨left,right⟩ := steps d pos le
    obtain ⟨oldl,oldr⟩ := previous d pos le
    obtain ⟨dl,dr⟩ := (modulus_spec a L cp small).2.2 d pos le
    have sq := Nat.le_mul_of_pos_right a (show 0<a by omega)
    exact ⟨grow_count (by omega) dl oldl left,grow_count (by omega) dr oldr right⟩

#print axioms many_two_sided
end SunA154258.PrimeSquareUnitary
