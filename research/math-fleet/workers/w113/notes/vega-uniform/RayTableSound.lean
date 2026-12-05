import RayFiniteControls
import RayBernstein
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open VegaC00Sharp
namespace VegaRayControls
noncomputable section

def targetA (x : Row) : Nat := match Nat.beq x.piece 0 with | true => 4434 | false => 4096
def targetB (x : Row) : Nat := match Nat.beq x.piece 0 with | true => 3680 | false => 4356
def targetC (x : Row) : Nat := match Nat.beq x.piece 0 with | true => 4424 | false => 4136

def difference (x : Row) (t : ℝ) : ℝ :=
  quadratic ((x.a:ℝ)-targetA x) ((x.b:ℝ)-targetB x) ((x.c:ℝ)-targetC x) t

private theorem both_true (a b : Bool) : both a b=true ↔ a=true ∧ b=true := by
  cases a <;> cases b <;> decide

private theorem item {x : Row} {xs : List Row} (hf : allRows xs=true) (hm : x∈xs) :
    check x=true := by
  induction xs with
  | nil => simp at hm
  | cons a as ih =>
    obtain ⟨ha,ht⟩ := (both_true _ _).mp hf
    rcases List.mem_cons.mp hm with h|h
    · simpa only [h] using ha
    · exact ih ht h

private theorem group_item {xs : List Row} {gs : List (List Row)} (hf : allGroups gs=true)
    (hm : xs∈gs) : allRows xs=true := by
  induction gs with
  | nil => simp at hm
  | cons a as ih =>
    obtain ⟨ha,ht⟩ := (both_true _ _).mp hf
    rcases List.mem_cons.mp hm with h|h
    · simpa only [h] using ha
    · exact ih ht h

private theorem endpoint_nonnegative (a b c p q k : ℝ) (hq : 0<q) (hk : 0≤k)
    (h : a*q*q+b*p*q+c*p*p=k) : 0≤quadratic a b c (p/q) := by
  have eq : q^2*quadratic a b c (p/q)=k := by
    rw [←h]
    unfold quadratic
    field_simp [ne_of_gt hq]
    <;> ring
  exact nonneg_of_mul_nonneg_right (eq.symm ▸ hk) (sq_pos_of_pos hq)

private theorem middle_nonnegative (a b c p q r s k : ℝ) (hq : 0<q) (hs : 0<s) (hk : 0≤k)
    (h : 2*a*q*s+b*(p*s+r*q)+2*c*p*r=k) :
    0≤2*a+b*(p/q+r/s)+2*c*(p/q)*(r/s) := by
  have eq : (q*s)*(2*a+b*(p/q+r/s)+2*c*(p/q)*(r/s))=k := by
    rw [←h]
    field_simp [ne_of_gt hq,ne_of_gt hs]
    <;> ring
  exact nonneg_of_mul_nonneg_right (eq.symm ▸ hk) (mul_pos hq hs)

private theorem poly_nonnegative (x : Row) (p q k : Nat) (hq : 1≤q)
    (h : poly x.a x.b x.c p q=poly (targetA x) (targetB x) (targetC x) p q+k) :
    0≤quadratic ((x.a:ℝ)-targetA x) ((x.b:ℝ)-targetB x) ((x.c:ℝ)-targetC x) (p/q) := by
  apply endpoint_nonnegative _ _ _ _ _ (k:ℝ) (by exact_mod_cast (show 0<_ from hq)) (Nat.cast_nonneg _)
  have cast : (x.a:ℝ)*(q*q)+x.b*(p*q)+x.c*(p*p)=
      (targetA x:ℝ)*(q*q)+targetB x*(p*q)+targetC x*(p*p)+k := by
    unfold poly at h
    push_cast
    exact_mod_cast (by simpa only [Nat.add_assoc] using h :
      x.a*(q*q)+x.b*(p*q)+x.c*(p*p)=targetA x*(q*q)+targetB x*(p*q)+targetC x*(p*p)+k)
  linear_combination cast

private theorem mixed_nonnegative (x : Row) (hq : 1≤x.q) (hs : 1≤x.s)
    (h : twiceMixed x.a x.b x.c x.p x.q x.r x.s =
      twiceMixed (targetA x) (targetB x) (targetC x) x.p x.q x.r x.s+x.middle) :
    0≤2*((x.a:ℝ)-targetA x)+((x.b:ℝ)-targetB x)*(x.p/(x.q:ℝ)+x.r/(x.s:ℝ))
      +2*((x.c:ℝ)-targetC x)*(x.p/(x.q:ℝ))*(x.r/(x.s:ℝ)) := by
  apply middle_nonnegative _ _ _ _ _ _ _ (x.middle:ℝ)
    (by exact_mod_cast (show 0<_ from hq)) (by exact_mod_cast (show 0<_ from hs)) (Nat.cast_nonneg _)
  have cast : 2*(x.a:ℝ)*(x.q*x.s)+x.b*(x.p*x.s+x.r*x.q)+2*x.c*(x.p*x.r)=
      2*(targetA x:ℝ)*(x.q*x.s)+targetB x*(x.p*x.s+x.r*x.q)+2*targetC x*(x.p*x.r)+x.middle := by
    unfold twiceMixed at h
    push_cast
    exact_mod_cast (by simpa only [Nat.add_assoc] using h :
      2*x.a*(x.q*x.s)+x.b*(x.p*x.s+x.r*x.q)+2*x.c*(x.p*x.r)=
        2*targetA x*(x.q*x.s)+targetB x*(x.p*x.s+x.r*x.q)+2*targetC x*(x.p*x.r)+x.middle)
  linear_combination cast

/-- All 2,594 finite coefficient comparisons imply inequalities for every real parameter in
their closed intervals, including intervals consisting of a single parameter. -/
theorem nonnegative_for_every_record (xs : List Row) (x : Row) (t : ℝ)
    (hxs : xs∈groups) (hx : x∈xs) (hl : x.p/(x.q:ℝ)≤t) (hr : t≤x.r/(x.s:ℝ)) :
    0≤difference x t := by
  have ok := item (group_item all_controls hxs) hx
  simp only [check,both_true,Nat.ble_eq,Nat.beq_eq] at ok
  obtain ⟨_,hq,hs,_,_,l,m,r⟩ := ok
  unfold difference
  exact nonnegative_on_interval _ _ _ _ _ _ hl hr
    (poly_nonnegative x _ _ _ hq l)
    (mixed_nonnegative x hq hs m)
    (poly_nonnegative x _ _ _ hs r)

end
end VegaRayControls
#print axioms VegaRayControls.nonnegative_for_every_record
