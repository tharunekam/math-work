module
prelude
public import SortedTripleMask
public import Init.Grind
public import Init.GrindInstances.Ring.Int
public import Init.Omega
public import Init.RCases
@[expose] public section

namespace Erdos41.SharpCubicShift
open PrefixTransplant

private theorem lift_words (P : Nat → Prop) (f : Nat → Nat) (l : List Nat)
    (h : ∀ x∈l, ∃ a, P a ∧ f a=x) :
    ∃ w : List Nat, Supported P w ∧ w.map f=l := by
  induction l with
  | nil => exact ⟨[],by simp [Supported],rfl⟩
  | cons x xs ih =>
    obtain ⟨a,ha,he⟩ := h x (.head _)
    obtain ⟨w,hw,hmap⟩ := ih (fun y hy => h y (.tail _ hy))
    refine ⟨a::w,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with hya|hyw
      · simpa only [hya] using ha
      · exact hw y hyw
    · simp only [List.map_cons,he,hmap]

private theorem encoded (T : Nat) (g : Nat → Nat) (w : List Nat) :
    (w.map (fun a => T*a+g a)).sum = T*w.sum+(w.map g).sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add,ih]
    omega

private theorem low (g : Nat → Nat) (W : Nat) (hg : ∀a,g a≤W) (w : List Nat) :
    (w.map g).sum≤w.length*W := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := hg a
    omega

private theorem digit (T a b u v : Nat) (hu : u<T) (hv : v<T)
    (eqn : T*a+u=T*b+v) : a=b := by
  rcases Nat.lt_trichotomy a b with h|h|h
  · have ht := Nat.mul_le_mul_left T (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at ht
    omega
  · exact h
  · have ht := Nat.mul_le_mul_left T (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at ht
    omega

/-- Bounded individual perturbations preserve B₃ after integer dilation. -/
theorem bounded_digits (P : Nat → Prop) (hP : B3 P) (T W : Nat) (g : Nat → Nat)
    (hg : ∀a,g a≤W) (ht : 3*W<T) :
    B3 (fun x => ∃ a, P a ∧ T*a+g a=x) := by
  intro u v hu hv lu lv he
  obtain ⟨s,hs,rfl⟩ := lift_words P (fun a => T*a+g a) u hu
  obtain ⟨r,hr,rfl⟩ := lift_words P (fun a => T*a+g a) v hv
  simp only [List.length_map] at lu lv
  rw [encoded,encoded] at he
  have h₁ := low g W hg s
  have h₂ := low g W hg r
  rw [lu] at h₁
  rw [lv] at h₂
  have eqn := digit T s.sum r.sum (s.map g).sum (r.map g).sum (by omega) (by omega) he
  exact (hP s r hs hr lu lv eqn).map _

def base : List Nat := [0,320,357,420,1637,2142,7140,7262]
def offset (a : Nat) : Nat :=
  if a=0 then 0 else if a=357 then 11 else if a=2142 then 4 else 5
def Site (T x : Nat) : Prop := ∃a, a∈base ∧ T*a+offset a=x

theorem all_b3 (T : Nat) (h : 33<T) : B3 (Site T) := by
  apply bounded_digits (fun a => a∈base) (SortedTripleMask.b3_of_pass base (by decide +kernel)) T 11 offset _ h
  intro a
  unfold offset
  split
  · decide
  · split
    · decide
    · split <;> decide

def cubes (z a b c d : Int) : Int := (a+z)^3+(b+z)^3+(c+z)^3+(d+z)^3
def cubicDifference (t : Int) : Int := 1020+44982*t-11470410*t^2-13599456000*t^3
def shift (k : Int) : Int :=
  15795135268 + 489626282646*k + 5059234687140*k^2 + 17425436288000*k^3

theorem difference (t z : Int) :
    cubes z 0 (357*t+11) (2142*t+4) (7140*t+5) -
      cubes z (320*t+5) (1637*t+5) (7262*t+5) (420*t+5) =
      cubicDifference t+186*z := by
  unfold cubes cubicDifference
  grind

theorem physical (t : Int) :
    0+(357*t+11)+(2142*t+4)+(7140*t+5) =
      (320*t+5)+(1637*t+5)+(7262*t+5)+(420*t+5) := by grind

theorem shifted_cubic (k : Int) :
    let t:=62*k+6
    cubes (shift k) 0 (357*t+11) (2142*t+4) (7140*t+5) =
      cubes (shift k) (320*t+5) (1637*t+5) (7262*t+5) (420*t+5) := by
  dsimp only
  have hh := difference (62*k+6) (shift k)
  have hz : cubicDifference (62*k+6)+186*shift k=0 := by
    unfold cubicDifference shift
    grind
  omega

end Erdos41.SharpCubicShift
#print axioms Erdos41.SharpCubicShift.bounded_digits
#print axioms Erdos41.SharpCubicShift.all_b3
#print axioms Erdos41.SharpCubicShift.physical
#print axioms Erdos41.SharpCubicShift.shifted_cubic
