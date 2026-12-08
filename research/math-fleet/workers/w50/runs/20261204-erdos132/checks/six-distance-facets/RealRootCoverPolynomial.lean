import RealRootCoverCore
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos132.RealRootCover

noncomputable def val (x : ℝ) : Coeffs → ℝ
  | [] => 0
  | a::p => (a : ℝ) + x * val x p

theorem val_add (x : ℝ) (p q : Coeffs) :
    val x (add p q) = val x p + val x q := by
  induction p generalizing q with
  | nil => simp [add,val]
  | cons a p ih =>
    cases q with
    | nil => simp [add,val]
    | cons b q =>
      simp only [add,val,Int.cast_add,ih]
      ring

theorem val_scale (x : ℝ) (a : Int) (p : Coeffs) :
    val x (scale a p) = (a : ℝ) * val x p := by
  induction p with
  | nil => simp [scale,val]
  | cons b p ih =>
    change ((a*b : Int) : ℝ) + x * val x (scale a p) = _
    rw [Int.cast_mul,ih]
    change _ = (a : ℝ) * ((b : ℝ) + x*val x p)
    ring

theorem val_mul (x : ℝ) (p q : Coeffs) :
    val x (mul p q) = val x p * val x q := by
  induction p with
  | nil => simp [mul,val]
  | cons a p ih =>
    simp only [mul,val_add,val_scale,val,Int.cast_zero,zero_add,ih]
    ring

theorem val_power (x : ℝ) (p : Coeffs) (k : Nat) :
    val x (power p k) = (val x p)^k := by
  induction k with
  | zero => simp [power,val]
  | succ k ih => rw [power,val_mul,ih,pow_succ]; ring

theorem val_agree (x : ℝ) (p q : Coeffs) (ok : agree p q = true) :
    val x p = val x q := by
  have vanish (r : Coeffs) (h : r.all (fun c => c==0) = true) : val x r=0 := by
    induction r with
    | nil => rfl
    | cons c r ih =>
      have hc : c=0 := by simpa using List.all_eq_true.mp h c (.head _)
      have ht : r.all (fun c => c==0) = true :=
        List.all_eq_true.mpr (fun a ha => List.all_eq_true.mp h a (.tail _ ha))
      simp [val,hc,ih ht]
  have h := vanish (sub p q) ok
  rw [sub,val_add,val_scale] at h
  norm_num at h
  linarith

private theorem val_nonnegative (x : ℝ) (hx : 0 ≤ x) (p : Coeffs)
    (h : ∀ c ∈ p, (0:Int) ≤ c) : 0 ≤ val x p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    have ha : (0:ℝ) ≤ a := by exact_mod_cast h a (.head _)
    exact add_nonneg ha (mul_nonneg hx (ih (fun c hc => h c (.tail _ hc))))

theorem val_signed_nonzero (x : ℝ) (hx : 0 ≤ x) (p : Coeffs) (s : Int)
    (ok : signed p s = true) : val x p ≠ 0 := by
  have hpos := (Bool.and_eq_true_iff.mp ok).2
  have strict (q : Coeffs) (h : positive q=true) : 0 < val x q := by
    cases q with
    | nil => simp [positive] at h
    | cons a q =>
      obtain ⟨ha,tail⟩ := Bool.and_eq_true_iff.mp h
      have ha' : (0:Int) < a := of_decide_eq_true ha
      have realPos : (0:ℝ) < a := by exact_mod_cast ha'
      exact add_pos_of_pos_of_nonneg realPos (mul_nonneg hx
        (val_nonnegative x hx q (fun c hc => of_decide_eq_true (List.all_eq_true.mp tail c hc))))
  have hp := strict (scale s p) hpos
  rw [val_scale] at hp
  intro hz
  rw [hz,mul_zero] at hp
  exact (lt_irrefl _ hp)

theorem val_hom (y x : ℝ) (p n d : Coeffs) (rel : val y n = x * val y d) :
    val y (hom p n d) = (val y d)^p.length * val x p := by
  induction p with
  | nil => simp [hom,val]
  | cons a p ih =>
    simp only [hom,val_add,val_scale,val_power,val_mul,ih,rel,List.length_cons,val,pow_succ]
    ring

theorem gap_nonzero (x : ℝ) (p : Coeffs) (den lo hi s : Int)
    (left : (lo : ℝ) ≤ den*x) (right : den*x < (hi : ℝ))
    (ok : gap p den lo hi s = true) : val x p ≠ 0 := by
  let y := ((den : ℝ)*x - lo) / ((hi : ℝ) - den*x)
  have hd : 0 < (hi : ℝ)-den*x := sub_pos.mpr right
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr left) hd.le
  have rel : val y [lo,hi] = x * val y [den,den] := by
    simp only [val,mul_zero,add_zero]
    dsimp [y]
    field_simp [ne_of_gt hd] <;> ring
  have ht := val_signed_nonzero y hy (hom p [lo,hi] [den,den]) s ok
  rw [val_hom y x p _ _ rel] at ht
  intro h
  exact ht (by rw [h,mul_zero])

theorem tail_nonzero (x : ℝ) (p : Coeffs) (den lo s : Int)
    (left : (lo : ℝ) ≤ den*x) (ok : tail p den lo s = true) : val x p ≠ 0 := by
  let y := (den : ℝ)*x - lo
  have hy : 0 ≤ y := sub_nonneg.mpr left
  have rel : val y [lo,1] = x * val y [den] := by
    simp only [val,Int.cast_one,mul_zero,add_zero,mul_one]
    dsimp [y]
    ring
  have ht := val_signed_nonzero y hy (hom p [lo,1] [den]) s ok
  rw [val_hom y x p _ _ rel] at ht
  intro h
  exact ht (by rw [h,mul_zero])

end Erdos132.RealRootCover
#print axioms Erdos132.RealRootCover.gap_nonzero
#print axioms Erdos132.RealRootCover.tail_nonzero
