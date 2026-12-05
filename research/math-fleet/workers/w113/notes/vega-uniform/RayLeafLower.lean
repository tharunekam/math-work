import RayRationalDomain
import RayBernstein
import Mathlib.Tactic.NormNum

namespace VegaRayPolicies.Semantics
noncomputable section

/-- The five edge-count terms in the original graph, normalized to unordered cost. -/
def unorderedCost (s : Counts) (t : ℝ) : ℝ :=
  let a := insideCap t
  let b := outsideCap t
  let r := residual s t
  ((s.ii : ℝ)*a^2 + (s.io : ℝ)*a*b + (s.oo : ℝ)*b^2 +
    (s.pivotI : ℝ)*r*a + (s.pivotO : ℝ)*r*b)/16900

def minimumCost (t : ℝ) : ℝ :=
  if t ≤ 13/18 then (338-416*t+328*t^2)/16900 else (260*t+40*t^2)/16900

private def orderedRaw (s : Counts) (x y : ℝ) : ℝ :=
  2*(s.ii : ℝ)*insideCap x*insideCap y +
  (s.io : ℝ)*(insideCap x*outsideCap y + outsideCap x*insideCap y) +
  2*(s.oo : ℝ)*outsideCap x*outsideCap y +
  (s.pivotI : ℝ)*(residual s x*insideCap y + insideCap x*residual s y) +
  (s.pivotO : ℝ)*(residual s x*outsideCap y + outsideCap x*residual s y)

private def target : Bool → ℝ → ℝ → ℝ
  | true, x, y => 676-416*(x+y)+656*x*y
  | false, x, y => 260*(x+y)+80*x*y

private def gap (s : Counts) (low : Bool) (x y : ℝ) : ℝ :=
  orderedRaw s x y - target low x y

private theorem allocation_scale (s : Counts) (q : Frac) (hd : 0 < q.den)
    (h1 : value q ≤ 1) (hres : 0 ≤ residual s (value q)) :
    ((allocation s q).inside : ℝ) = insideCap (value q)*q.den ∧
    ((allocation s q).outside : ℝ) = outsideCap (value q)*q.den ∧
    ((allocation s q).pivot : ℝ) = residual s (value q)*q.den := by
  have hd' : (0:ℝ) < q.den := by exact_mod_cast hd
  have hq := value_mul_den q hd
  have tr : (q.num:ℝ) ≤ q.den := by
    have e := (div_le_iff₀ hd').1 h1
    simpa only [one_mul] using e
  have tn : q.num ≤ q.den := by exact_mod_cast tr
  have tn' : 16*q.num ≤ 26*q.den := by omega
  let x := 26*q.den-16*q.num
  let y := 10*q.num
  have hI : (x:ℝ) = insideCap (value q)*q.den := by
    simp only [x,Nat.cast_sub tn',Nat.cast_mul,Nat.cast_ofNat,insideCap]
    nlinarith only [hq]
  have hO : (y:ℝ) = outsideCap (value q)*q.den := by
    simp only [y,Nat.cast_mul,Nat.cast_ofNat,outsideCap]
    nlinarith only [hq]
  have mass : (s.inside:ℝ)*(x:ℝ)+(s.outside:ℝ)*(y:ℝ) ≤ 65*(q.den:ℝ) := by
    calc
      _ = ((s.inside:ℝ)*insideCap (value q)+(s.outside:ℝ)*outsideCap (value q))*q.den := by
        rw [hI,hO]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [residual] at hres; linarith) hd'.le
  have mn : s.inside*x+s.outside*y ≤ 65*q.den := by exact_mod_cast mass
  refine ⟨hI,hO,?_⟩
  change ((65*q.den-(s.inside*x+s.outside*y) : Nat) : ℝ) = _
  simp only [Nat.cast_sub mn,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [hI,hO]
  unfold residual
  ring

private theorem ordered_scale (s : Counts) (l r : Frac) (hl : 0 < l.den) (hr : 0 < r.den)
    (hl1 : value l ≤ 1) (hr1 : value r ≤ 1)
    (hl0 : 0 ≤ residual s (value l)) (hr0 : 0 ≤ residual s (value r)) :
    (ordered s (allocation s l) (allocation s r) : ℝ) =
      orderedRaw s (value l) (value r)*l.den*r.den := by
  obtain ⟨la,lb,lc⟩ := allocation_scale s l hl hl1 hl0
  obtain ⟨ra,rb,rc⟩ := allocation_scale s r hr hr1 hr0
  simp only [ordered,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,la,lb,lc,ra,rb,rc,orderedRaw]
  ring

/-- The integer mixed comparison is the true polarized difference after both positive
denominator factors are removed.  Feasibility justifies both natural subtractions. -/
private theorem above_sound (s : Counts) (low : Bool) (l r : Frac)
    (hl : 0 < l.den) (hr : 0 < r.den) (hl1 : value l ≤ 1) (hr1 : value r ≤ 1)
    (hl0 : 0 ≤ residual s (value l)) (hr0 : 0 ≤ residual s (value r))
    (ok : above s low l r = true) : 0 ≤ gap s low (value l) (value r) := by
  have positive : 0 < (l.den:ℝ)*(r.den:ℝ) :=
    mul_pos (by exact_mod_cast hl) (by exact_mod_cast hr)
  have energy := ordered_scale s l r hl hr hl1 hr1 hl0 hr0
  have lx := value_mul_den l hl
  have rx := value_mul_den r hr
  have scaled : 0 ≤ ((l.den:ℝ)*(r.den:ℝ))*gap s low (value l) (value r) := by
    cases low with
    | true =>
      simp only [above,Nat.ble_eq] at ok
      have cast : 676*(l.den:ℝ)*r.den+656*(l.num:ℝ)*r.num ≤
          (ordered s (allocation s l) (allocation s r):ℝ)+
          416*((l.num:ℝ)*r.den+(r.num:ℝ)*l.den) := by exact_mod_cast ok
      rw [energy,←lx,←rx] at cast
      unfold gap
      simp only [target]
      nlinarith only [cast]
    | false =>
      simp only [above,Nat.ble_eq] at ok
      have cast : 260*((l.num:ℝ)*r.den+(r.num:ℝ)*l.den)+80*(l.num:ℝ)*r.num ≤
          (ordered s (allocation s l) (allocation s r):ℝ) := by exact_mod_cast ok
      rw [energy,←lx,←rx] at cast
      unfold gap
      simp only [target]
      nlinarith only [cast]
  exact nonneg_of_mul_nonneg_right scaled positive

private def piece : Bool → Interval
  | true => ⟨zero,cut⟩
  | false => ⟨cut,one⟩

private theorem piece_well (low : Bool) : well (some (piece low)) := by
  cases low <;> norm_num [piece,well,value,cut,zero,one]

private theorem both_true {a b : Bool} :
    VegaC00Primitive.both a b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

/-- Every symmetric bivariate polynomial of degree at most one in each coordinate
is determined by the values at (0,0), (0,1) and (1,1). -/
private theorem gap_polarized (s : Counts) (low : Bool) (x y : ℝ) :
    gap s low x y = gap s low 0 0 +
      (gap s low 0 1-gap s low 0 0)*(x+y) +
      (gap s low 1 1+gap s low 0 0-2*gap s low 0 1)*x*y := by
  cases low <;>
    simp only [gap,target,orderedRaw,insideCap,outsideCap,residual] <;> ring

private theorem interpolate (s : Counts) (low : Bool) (l r t : ℝ)
    (hlt : l ≤ t) (htr : t ≤ r)
    (left : 0 ≤ gap s low l l) (mid : 0 ≤ gap s low l r) (right : 0 ≤ gap s low r r) :
    0 ≤ gap s low t t := by
  let A := gap s low 0 0
  let B := 2*(gap s low 0 1-gap s low 0 0)
  let C := gap s low 1 1+gap s low 0 0-2*gap s low 0 1
  have diag (x : ℝ) : gap s low x x = VegaC00Sharp.quadratic A B C x := by
    rw [gap_polarized s low x x]
    dsimp only [VegaC00Sharp.quadratic,A,B,C]
    ring
  have twice : 2*gap s low l r = 2*A+B*(l+r)+2*C*l*r := by
    rw [gap_polarized s low l r]
    dsimp only [A,B,C]
    ring
  rw [diag] at left right ⊢
  exact VegaC00Sharp.nonnegative_on_interval A B C l r t hlt htr left
    (by rw [←twice]; linarith only [mid]) right

private theorem onPiece_sound (s : Counts) (p : Nat) (low : Bool) (t : ℝ)
    (contain : contains (meet (feasible s p) (some (piece low))) t)
    (ok : onPiece s low (meet (feasible s p) (some (piece low))) = true) :
    0 ≤ gap s low t t := by
  have F := feasible_spec s p
  have M := meet_spec (feasible s p) (some (piece low)) F.1 (piece_well low)
  cases h : meet (feasible s p) (some (piece low)) with
  | none =>
    rw [h] at contain
    exact False.elim contain
  | some i =>
    have w := M.1
    rw [h] at w contain ok
    obtain ⟨dl,dr,sorted⟩ := w
    obtain ⟨htl,htr⟩ := contain
    have fs (x : ℝ) (hx : within i x) : contains (feasible s p) x :=
      ((M.2 x).1 (by rw [h]; exact hx)).1
    have cl := (F.2 (value i.lo)).1 (fs _ ⟨le_rfl,sorted⟩)
    have cr := (F.2 (value i.hi)).1 (fs _ ⟨sorted,le_rfl⟩)
    simp only [onPiece,both_true] at ok
    obtain ⟨ol,om,or'⟩ := ok
    exact interpolate s low (value i.lo) (value i.hi) t htl htr
      (above_sound s low i.lo i.lo dl dl cl.2.1 cl.2.1 cl.2.2.1 cl.2.2.1 ol)
      (above_sound s low i.lo i.hi dl dr cl.2.1 cr.2.1 cl.2.2.1 cr.2.2.1 om)
      (above_sound s low i.hi i.hi dr dr cr.2.1 cr.2.1 cr.2.2.1 cr.2.2.1 or')

/-- Every original kernel-approved endpoint policy obeys the exact two-piece lower
bound wherever its half-mass residual lies inside the single fractional pivot's box. -/
theorem leaf_unordered_lower (s : Counts) (p : Nat) (t : ℝ)
    (ok : leaf s p = true) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hr0 : 0 ≤ residual s t) (hr1 : residual s t ≤ pivotCap p t) :
    minimumCost t ≤ unorderedCost s t := by
  have F := feasible_spec s p
  have fi := (F.2 t).2 ⟨h0,h1,hr0,hr1⟩
  have checked : onPiece s true (meet (feasible s p) (some (piece true))) = true ∧
      onPiece s false (meet (feasible s p) (some (piece false))) = true := both_true.mp ok
  have sound (lo : Bool) (ht : contains (some (piece lo)) t)
      (ok' : onPiece s lo (meet (feasible s p) (some (piece lo))) = true) :
      0 ≤ gap s lo t t :=
    onPiece_sound _ p lo t ((meet_spec _ _ F.1 (piece_well lo)).2 t |>.2 ⟨fi,ht⟩) ok'
  by_cases hc : t ≤ 13/18
  · have ht : contains (some (piece true)) t := by
      change value zero ≤ t ∧ t ≤ value cut
      simpa only [value,zero,cut,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_div] using And.intro h0 hc
    have h := sound true ht checked.1
    simp only [gap,target,orderedRaw] at h
    simp only [minimumCost,if_pos hc,unorderedCost]
    nlinarith only [h]
  · have ht : contains (some (piece false)) t := by
      change value cut ≤ t ∧ t ≤ value one
      simpa only [value,one,cut,Nat.cast_one,Nat.cast_ofNat,div_one] using
        And.intro (le_of_not_ge hc) h1
    have h := sound false ht checked.2
    simp only [gap,target,orderedRaw] at h
    simp only [minimumCost,if_neg hc,unorderedCost]
    nlinarith only [h]

end
end VegaRayPolicies.Semantics
#print axioms VegaRayPolicies.Semantics.leaf_unordered_lower
