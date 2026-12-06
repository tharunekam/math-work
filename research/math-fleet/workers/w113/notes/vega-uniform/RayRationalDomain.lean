import RayPolicyKernel
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace VegaRayPolicies.Semantics
noncomputable section

def value (q : Frac) : ℝ := (q.num : ℝ) / q.den

def within (i : Interval) (t : ℝ) : Prop := value i.lo ≤ t ∧ t ≤ value i.hi

def contains : Option Interval → ℝ → Prop
  | none, _ => False
  | some i, t => within i t

def well : Option Interval → Prop
  | none => True
  | some i => 0 < i.lo.den ∧ 0 < i.hi.den ∧ value i.lo ≤ value i.hi

theorem value_mul_den (q : Frac) (hq : 0 < q.den) :
    value q * (q.den : ℝ) = q.num :=
  div_mul_cancel₀ _ (by exact_mod_cast (Nat.ne_of_gt hq))

private theorem le_true {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := by
  simpa only [Nat.ble_eq] using h

private theorem le_false {a b : Nat} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases e : Nat.ble a b with
  | false => rfl
  | true => exact (h (by simpa only [Nat.ble_eq] using e)).elim

private theorem cut_bounds {p n : ℝ} (hp : 0 ≤ p) (hn : 0 ≤ n) (h : 0 < p+n) :
    0 ≤ p/(p+n) ∧ p/(p+n) ≤ 1 := by
  refine ⟨div_nonneg hp h.le,(div_le_iff₀ h).2 ?_⟩
  linarith

private theorem down_cross (p n t : ℝ) (hp : 0 ≤ p) (hn : 0 < n) :
    (0 ≤ t ∧ t ≤ p/(p+n)) ↔
      (0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ p*(1-t)-n*t) := by
  have w : 0 < p+n := by linarith
  constructor
  · rintro ⟨ht,hi⟩
    exact ⟨ht,hi.trans (cut_bounds hp hn.le w).2,by
      have w' := (le_div_iff₀ w).1 hi
      nlinarith only [w']⟩
  · rintro ⟨ht,_,hi⟩
    exact ⟨ht,(le_div_iff₀ w).2 (by nlinarith only [hi])⟩

private theorem up_cross (n p t : ℝ) (hn : 0 < n) (hp : 0 ≤ p) :
    (n/(n+p) ≤ t ∧ t ≤ 1) ↔
      (0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ -n*(1-t)+p*t) := by
  have w : 0 < n+p := by linarith
  constructor
  · rintro ⟨lo,ht⟩
    exact ⟨(cut_bounds hn.le hp w).1.trans lo,ht,by
      have w' := (div_le_iff₀ w).1 lo
      nlinarith only [w']⟩
  · rintro ⟨_,ht,lo⟩
    exact ⟨(div_le_iff₀ w).2 (by nlinarith only [lo]),ht⟩

/-- The exact rational clip encodes the entire closed solution of the affine inequality. -/
theorem halfspace_spec (a b c d : Nat) :
    well (halfspace a b c d) ∧ ∀ t : ℝ,
      contains (halfspace a b c d) t ↔
        0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ ((a:ℝ)-b)*(1-t)+((c:ℝ)-d)*t := by
  by_cases hba : b ≤ a
  · by_cases hdc : d ≤ c
    · simp only [halfspace,le_true hba,le_true hdc]
      constructor
      · norm_num [well,unit,zero,one,value]
      · intro t
        change (value zero ≤ t ∧ t ≤ value one) ↔ _
        rw [show value zero = 0 by norm_num [value,zero], show value one = 1 by norm_num [value,one]]
        constructor
        · rintro ⟨h0,h1⟩
          exact ⟨h0,h1,add_nonneg
            (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hba)) (sub_nonneg.mpr h1))
            (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hdc)) h0)⟩
        · rintro ⟨h0,h1,_⟩
          exact ⟨h0,h1⟩
    · have hcd : c < d := Nat.lt_of_not_ge hdc
      have pos : 0 < (d:ℝ)-c := sub_pos.mpr (by exact_mod_cast hcd)
      have nonneg : 0 ≤ (a:ℝ)-b := sub_nonneg.mpr (by exact_mod_cast hba)
      have den : 0 < (a-b)+(d-c) := by omega
      have cutval : value ⟨a-b,(a-b)+(d-c)⟩ =
          ((a:ℝ)-b)/(((a:ℝ)-b)+((d:ℝ)-c)) := by
        simp [value,Nat.cast_sub hba,Nat.cast_sub hcd.le]
      simp only [halfspace,le_true hba,le_false hdc]
      constructor
      · refine ⟨?_,den,?_⟩
        · change 0 < (1 : Nat)
          decide
        · change value zero ≤ value ⟨a-b,(a-b)+(d-c)⟩
          rw [cutval, show value zero = 0 by norm_num [value,zero]]
          exact (cut_bounds nonneg pos.le (by linarith)).1
      · intro t
        change (value zero ≤ t ∧ t ≤ value ⟨a-b,(a-b)+(d-c)⟩) ↔ _
        rw [cutval]
        have zz : value zero = 0 := by norm_num [value,zero]
        rw [zz]
        rw [show ((a:ℝ)-b)*(1-t)+((c:ℝ)-d)*t = ((a:ℝ)-b)*(1-t)-((d:ℝ)-c)*t by ring]
        exact down_cross _ _ t nonneg pos
  · have hab : a < b := Nat.lt_of_not_ge hba
    by_cases hdc : d ≤ c
    · have pos : 0 < (b:ℝ)-a := sub_pos.mpr (by exact_mod_cast hab)
      have nonneg : 0 ≤ (c:ℝ)-d := sub_nonneg.mpr (by exact_mod_cast hdc)
      have den : 0 < (b-a)+(c-d) := by omega
      have cutval : value ⟨b-a,(b-a)+(c-d)⟩ =
          ((b:ℝ)-a)/(((b:ℝ)-a)+((c:ℝ)-d)) := by
        simp [value,Nat.cast_sub hab.le,Nat.cast_sub hdc]
      simp only [halfspace,le_false hba,le_true hdc]
      constructor
      · refine ⟨den,?_,?_⟩
        · change 0 < (1 : Nat)
          decide
        · change value ⟨b-a,(b-a)+(c-d)⟩ ≤ value one
          rw [cutval, show value one = 1 by norm_num [value,one]]
          exact (cut_bounds pos.le nonneg (by linarith)).2
      · intro t
        change (value ⟨b-a,(b-a)+(c-d)⟩ ≤ t ∧ t ≤ value one) ↔ _
        rw [cutval]
        have oo : value one = 1 := by norm_num [value,one]
        rw [oo]
        rw [show ((a:ℝ)-b)*(1-t)+((c:ℝ)-d)*t = -((b:ℝ)-a)*(1-t)+((c:ℝ)-d)*t by ring]
        exact up_cross _ _ t pos nonneg
    · have hcd : c < d := Nat.lt_of_not_ge hdc
      have x : (a:ℝ)-b < 0 := sub_neg.mpr (by exact_mod_cast hab)
      have y : (c:ℝ)-d < 0 := sub_neg.mpr (by exact_mod_cast hcd)
      simp only [halfspace,le_false hba,le_false hdc]
      refine ⟨trivial,?_⟩
      intro t
      change False ↔ _
      constructor
      · exact False.elim
      · rintro ⟨h0,h1,h⟩
        by_cases ht : t = 1
        · subst t
          linarith [show (0:ℝ) ≤ (c:ℝ)-d by simpa using h]
        · have left := mul_neg_of_neg_of_pos x (sub_pos.mpr (lt_of_le_of_ne h1 ht))
          have right := mul_nonpos_of_nonpos_of_nonneg y.le h0
          linarith

private theorem ratLe_iff (x y : Frac) (hx : 0 < x.den) (hy : 0 < y.den) :
    ratLe x y = true ↔ value x ≤ value y := by
  have dx : 0 < (x.den : ℝ) := by exact_mod_cast hx
  have dy : 0 < (y.den : ℝ) := by exact_mod_cast hy
  rw [ratLe,Nat.ble_eq,value,value,div_le_div_iff₀ dx dy]
  constructor <;> intro h <;> exact_mod_cast h

private def later (x y : Frac) : Frac :=
  match ratLe x y with | true => y | false => x
private def earlier (x y : Frac) : Frac :=
  match ratLe x y with | true => x | false => y

private theorem later_spec {x y : Frac} (hx : 0 < x.den) (hy : 0 < y.den) :
    0 < (later x y).den ∧ value (later x y) = max (value x) (value y) := by
  cases h : ratLe x y with
  | true => simpa only [later,h,max_eq_right ((ratLe_iff _ _ hx hy).1 h)] using And.intro hy (rfl : value y = value y)
  | false =>
    have le : value y ≤ value x := le_of_not_ge (fun e => by
      have c := (ratLe_iff _ _ hx hy).2 e; rw [h] at c; contradiction)
    simpa only [later,h,max_eq_left le] using And.intro hx (rfl : value x = value x)

private theorem earlier_spec {x y : Frac} (hx : 0 < x.den) (hy : 0 < y.den) :
    0 < (earlier x y).den ∧ value (earlier x y) = min (value x) (value y) := by
  cases h : ratLe x y with
  | true => simpa only [earlier,h,min_eq_left ((ratLe_iff _ _ hx hy).1 h)] using And.intro hx (rfl : value x = value x)
  | false =>
    have le : value y ≤ value x := le_of_not_ge (fun e => by
      have c := (ratLe_iff _ _ hx hy).2 e; rw [h] at c; contradiction)
    simpa only [earlier,h,min_eq_right le] using And.intro hy (rfl : value y = value y)

/-- The original rational maximum/minimum and final nonemptiness check are intersection. -/
theorem meet_spec (a b : Option Interval) (ha : well a) (hb : well b) :
    well (meet a b) ∧ ∀ t : ℝ, contains (meet a b) t ↔ contains a t ∧ contains b t := by
  cases a with
  | none => cases b <;> simp [meet,well,contains]
  | some u =>
    cases b with
    | none => simp [meet,well,contains]
    | some v =>
      obtain ⟨h0,h1,_⟩ := ha
      obtain ⟨k0,k1,_⟩ := hb
      let l := later u.lo v.lo
      let r := earlier u.hi v.hi
      obtain ⟨hl,el⟩ := later_spec h0 k0
      obtain ⟨hr,er⟩ := earlier_spec h1 k1
      change 0 < l.den at hl
      change 0 < r.den at hr
      change value l = _ at el
      change value r = _ at er
      change well (match ratLe l r with | true => some ⟨l,r⟩ | false => none) ∧
        ∀ t : ℝ, contains (match ratLe l r with | true => some ⟨l,r⟩ | false => none) t ↔
          within u t ∧ within v t
      cases hh : ratLe l r with
      | true =>
        have ok := (ratLe_iff _ _ hl hr).1 hh
        refine ⟨⟨hl,hr,ok⟩,?_⟩
        intro t
        change (value l ≤ t ∧ t ≤ value r) ↔ _
        rw [el,er,max_le_iff,le_min_iff]
        change ((_ ∧ _) ∧ (_ ∧ _)) ↔ ((_ ∧ _) ∧ (_ ∧ _))
        constructor
        · rintro ⟨⟨a,b⟩,c,d⟩; exact ⟨⟨a,c⟩,b,d⟩
        · rintro ⟨⟨a,c⟩,b,d⟩; exact ⟨⟨a,b⟩,c,d⟩
      | false =>
        have bad : ¬ value l ≤ value r := fun e => by
          have c := (ratLe_iff _ _ hl hr).2 e; rw [hh] at c; contradiction
        refine ⟨trivial,?_⟩
        intro t
        change False ↔ ((value u.lo ≤ t ∧ t ≤ value u.hi) ∧ (value v.lo ≤ t ∧ t ≤ value v.hi))
        constructor
        · exact False.elim
        · rintro ⟨⟨a,c⟩,b,d⟩
          exact bad (by rw [el,er]; exact (max_le a b).trans (le_min c d))

def insideCap (t : ℝ) := 26-16*t
def outsideCap (t : ℝ) := 10*t
def residual (s : Counts) (t : ℝ) :=
  65-(s.inside:ℝ)*insideCap t-(s.outside:ℝ)*outsideCap t
def pivotCap (p : Nat) (t : ℝ) :=
  (1-t)*(26*(VegaC00Primitive.capacity0 p : ℝ))+10*t

/-- Exact semantics of the original two clips: the unique fractional pivot is in its box. -/
theorem feasible_spec (s : Counts) (p : Nat) :
    well (feasible s p) ∧ ∀ t : ℝ, contains (feasible s p) t ↔
      0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ residual s t ∧ residual s t ≤ pivotCap p t := by
  let a := 26*s.inside
  let b := 10*(s.inside+s.outside)
  let c := 26*VegaC00Primitive.capacity0 p
  have L := halfspace_spec 65 a 65 b
  have U := halfspace_spec (a+c) 65 (b+10) 65
  have M := meet_spec _ _ L.1 U.1
  refine ⟨M.1,?_⟩
  intro t
  rw [show feasible s p = meet (halfspace 65 a 65 b) (halfspace (a+c) 65 (b+10) 65) by rfl,
    M.2,L.2,U.2]
  have low : ((65:ℝ)-(a:ℝ))*(1-t)+((65:ℝ)-(b:ℝ))*t = residual s t := by
    simp [a,b,residual,insideCap,outsideCap] <;> ring
  have high : (((a+c:Nat):ℝ)-65)*(1-t)+(((b+10:Nat):ℝ)-65)*t =
      pivotCap p t-residual s t := by
    simp [a,b,c,pivotCap,residual,insideCap,outsideCap] <;> ring
  have cast65 : ((65 : Nat) : ℝ) = 65 := by norm_num
  simp only [cast65]
  rw [low,high]
  constructor
  · rintro ⟨⟨h0,h1,hl⟩,_,_,hu⟩
    exact ⟨h0,h1,hl,sub_nonneg.mp hu⟩
  · rintro ⟨h0,h1,hl,hu⟩
    exact ⟨⟨h0,h1,hl⟩,h0,h1,sub_nonneg.mpr hu⟩

end
end VegaRayPolicies.Semantics
#print axioms VegaRayPolicies.Semantics.feasible_spec
