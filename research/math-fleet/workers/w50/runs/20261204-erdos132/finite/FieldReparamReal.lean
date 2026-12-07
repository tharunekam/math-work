import FieldReparam
import Mathlib.Tactic

namespace Erdos132.FieldReparam

def eval (t : ℝ) : List Int → ℝ
  | [] => 0
  | c::cs => (c:ℝ)+t*eval t cs

theorem eval_scale (t : ℝ) (k : Int) (v : List Int) :
    eval t (v.map (k*·))=(k:ℝ)*eval t v := by
  induction v with
  | nil => simp [eval]
  | cons a as ih => simp [eval,ih]; ring

private theorem eval_tail_zero (t : ℝ) (v : List Int) :
    eval t (v++[0])=eval t v := by
  induction v with
  | nil => simp [eval]
  | cons a as ih => simp [eval,ih]

private theorem eval_zip (t : ℝ) (u v : List Int) (same : u.length=v.length) :
    eval t (List.zipWith (·+·) u v)=eval t u+eval t v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [eval]
  | cons a as ih =>
    cases v with
    | nil => simp at same
    | cons b bs =>
      simp only [List.length_cons,Nat.succ.injEq] at same
      simp [eval,ih bs same]
      <;> ring

theorem eval_affine (a b : Int) (t : ℝ) (p : List Int) :
    eval t (affine a b p) = eval ((a:ℝ)*t+b) p := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    rw [affine,eval_zip _ _ _ (by simp),eval_tail_zero]
    simp only [eval,eval_scale,ih]
    ring

theorem transport {r : Change} (verified : r.check=true) (t : ℝ) :
    eval ((r.dilation:ℝ)*t+r.shift) r.original =
      (factorScale r:ℝ)*eval t r.normalized ∧
    (r.oldPalette.map (eval ((r.dilation:ℝ)*t+r.shift))) =
      r.newPalette.map (fun p => (r.divisor:ℝ)*eval t p) := by
  obtain ⟨_,_,_,_,fm,pal⟩ := of_decide_eq_true verified
  constructor
  · rw [←eval_affine,fm,eval_scale]
  · have h := congrArg (List.map (eval t)) pal
    simpa [List.map_map,Function.comp_def,eval_affine,eval_scale] using h

end Erdos132.FieldReparam
#print axioms Erdos132.FieldReparam.eval_affine
#print axioms Erdos132.FieldReparam.transport
