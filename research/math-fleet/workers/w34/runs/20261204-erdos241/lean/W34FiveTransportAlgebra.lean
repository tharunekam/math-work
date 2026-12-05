import W34GroupSigned

/-!
# Finite translation sums for the five-label transport identity
-/

open scoped BigOperators

namespace W34FiveTransportAlgebra

open W34GroupSigned

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def sweep (A : Finset G) (p : G → G) (f : G → ℤ) (x : G) : ℤ :=
  ∑ a ∈ A, f (x+p a)

def flip (f : G → ℤ) (x : G) : ℤ := f (-x)
def spike (x : G) : ℤ := if x = 0 then 1 else 0

abbrev up (A : Finset G) := sweep A (fun a => a)
abbrev down (A : Finset G) := sweep A (fun a => -a)
abbrev upTwo (A : Finset G) := sweep A (fun a => a+a)
abbrev downTwo (A : Finset G) := sweep A (fun a => -(a+a))

def diffAverage (A : Finset G) (f : G → ℤ) := up A (down A f)
def sumAverage (A : Finset G) (f : G → ℤ) := down A (down A (flip f))

def signed (A : Finset G) := down A (down A (up A spike))
def pure (A : Finset G) := down A (down A (down A spike))

omit [DecidableEq G] in
theorem sweep_comm (A : Finset G) (p q : G → G) (f : G → ℤ) :
    sweep A p (sweep A q f) = sweep A q (sweep A p f) := by
  funext x
  unfold sweep
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  abel

omit [DecidableEq G] in
theorem flip_sweep (A : Finset G) (p q : G → G) (hp : ∀ a, p a = -q a) (f : G → ℤ) :
    flip (sweep A p f) = sweep A q (flip f) := by
  funext x
  unfold flip sweep
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  rw [hp]
  abel

theorem flip_spike : flip (spike : G → ℤ) = spike := by
  funext x
  simp [flip,spike]

omit [DecidableEq G] in
theorem flip_up (A : Finset G) (f : G → ℤ) : flip (up A f) = down A (flip f) :=
  flip_sweep A _ _ (fun a => (neg_neg a).symm) f

omit [DecidableEq G] in
theorem flip_down (A : Finset G) (f : G → ℤ) : flip (down A f) = up A (flip f) :=
  flip_sweep A _ _ (fun _ => rfl) f

omit [DecidableEq G] in
theorem flip_downTwo (A : Finset G) (f : G → ℤ) : flip (downTwo A f) = upTwo A (flip f) :=
  flip_sweep A _ _ (fun _ => rfl) f

omit [DecidableEq G] in
theorem up_down (A : Finset G) (f : G → ℤ) : up A (down A f) = down A (up A f) :=
  sweep_comm A _ _ f

theorem diffAverage_signed (A : Finset G) :
    diffAverage A (signed A) = sumAverage A (signed A) := by
  simp only [diffAverage,sumAverage,signed,flip_down,flip_up,flip_spike,up_down]

theorem down_spike (A : Finset G) : down A spike = indicator A := by
  funext x
  simp [down,sweep,spike,indicator,← sub_eq_add_neg,sub_eq_zero]

theorem diffAverage_indicator (A : Finset G) :
    diffAverage A (indicator A) = sumAverage A (indicator A) := by
  rw [← down_spike]
  simp only [diffAverage,sumAverage,flip_down,flip_spike,up_down]

theorem signed_eq_fiber (A : Finset G) (x : G) :
    signed A x = ((tripleFiber A x).card : ℤ) := by
  let T := (A ×ˢ A) ×ˢ A
  have h : signed A x = ∑ p ∈ T, if signedValue p = x then (1:ℤ) else 0 := by
    simp only [signed,down,up,sweep,T,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    dsimp only [spike,signedValue]
    have heq : x + -a + -b + c = 0 ↔ a+b-c=x := by
      constructor
      · intro hx
        calc
          a+b-c = (a+b-c)+(x + -a + -b + c) := by rw [hx,add_zero]
          _ = x := by abel
      · intro hx
        rw [← hx]
        abel
    by_cases hs : a+b-c=x
    · rw [if_pos (heq.mpr hs),if_pos hs]
    · rw [if_neg (fun h' => hs (heq.mp h')),if_neg hs]
  rw [h, ← Finset.sum_filter]
  simp [T,tripleFiber]

theorem doubled_eq (A : Finset G) (hB3 : IsB3 A) :
    downTwo A (up A spike) = indicator (doubledImage A) := by
  funext x
  rw [← down_spike]
  change (∑ u ∈ A, ∑ v ∈ A, spike (x + -(u+u)+v)) =
    ∑ z ∈ (A ×ˢ A).image (fun p : G × G => p.1+p.1-p.2), spike (x + -z)
  rw [Finset.sum_image (fun _ ha _ hb he => doubled_sub_injOn hB3 ha hb he)]
  simp only [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  abel

theorem diffAverage_doubled (A : Finset G) (hB3 : IsB3 A) :
    diffAverage A (indicator (doubledImage A)) = downTwo A (flip (signed A)) := by
  rw [← doubled_eq A hB3]
  have h₁ (f : G → ℤ) : down A (downTwo A f) = downTwo A (down A f) :=
    sweep_comm A _ _ f
  have h₂ (f : G → ℤ) : up A (downTwo A f) = downTwo A (up A f) :=
    sweep_comm A _ _ f
  simp only [diffAverage,signed,flip_down,flip_up,flip_spike,h₁,h₂,up_down]

theorem sumAverage_doubled (A : Finset G) (hB3 : IsB3 A) :
    sumAverage A (indicator (doubledImage A)) = upTwo A (pure A) := by
  rw [← doubled_eq A hB3]
  have h (f : G → ℤ) : down A (upTwo A f) = upTwo A (down A f) := sweep_comm A _ _ f
  simp only [sumAverage,pure,flip_downTwo,flip_up,flip_spike,h]

end W34FiveTransportAlgebra
