import Init
import Init.Omega
import Init.Data.List.Perm
import Init.Grind.Ring.Field
import Init.Grind.Ring.CommSolver
import Init.Grind.Lemmas

namespace A401119.MersenneCyclicMoments
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]

def total (f : K → K) : List K → K
  | [] => 0
  | x::xs => f x + total f xs

private theorem total_perm (f : K → K) {xs ys : List K} (h : xs.Perm ys) :
    total f xs = total f ys := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [total,ih]
  | swap x y xs => simp only [total]; grind
  | trans h₁ h₂ ha hb => exact ha.trans hb

omit [IsCharP K 2] in
private theorem total_map (f g : K → K) (xs : List K) :
    total f (xs.map g) = total (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total,ih]

private theorem total_mul (c : K) (f : K → K) (xs : List K) :
    total (fun x => c*f x) xs = c*total f xs := by
  induction xs with
  | nil => simp [total]; grind
  | cons x xs ih => simp [total,ih]; grind

private theorem total_add (f g : K → K) (xs : List K) :
    total (fun x => f x+g x) xs=total f xs+total g xs := by
  induction xs with
  | nil => simp [total]; grind
  | cons x xs ih => simp [total,ih]; grind

private theorem pow_product (a b : K) (e : Nat) : (a*b)^e = a^e*b^e := by
  induction e with
  | zero => simp [Semiring.pow_zero]; grind
  | succ e ih => simp only [Semiring.pow_succ,ih]; grind

/-- Multiplication by g permutes the chosen enumeration. Every moment outside
the orders of g vanishes, without any choice of ordering of the enumeration. -/
theorem cyclic_moment (xs : List K) (g : K) (e : Nat)
    (hg : (xs.map (g*·)).Perm xs) (he : g^e ≠ 1) : total (·^e) xs=0 := by
  have h := total_perm (fun x : K => x^e) hg
  rw [total_map] at h
  simp only [pow_product] at h
  rw [total_mul] at h
  have hprod : (g^e-1)*total (·^e) xs=0 := by grind
  rcases Field.of_mul_eq_zero hprod with ha | ha
  · exact False.elim (he (by grind))
  · exact ha

/-- This is the slope at a nonzero tag for the run of length k+1. -/
def slope (z : K) : Nat → K
  | 0 => 1
  | i+1 => slope z i + z^(2^(i+1)-1)

theorem short_slope_sum (xs : List K) (g : K) (k : Nat) (hg : (xs.map (g*·)).Perm xs)
    (he : ∀ i, 0<i → i≤k → g^(2^i-1)≠1) :
    total (fun z => slope z k) xs = total (fun _ => 1) xs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk := ih (fun i hi hle => he i hi (by omega))
    have hm := cyclic_moment xs g (2^(k+1)-1) hg (he _ (by omega) (by omega))
    simp only [slope,total_add,hk,hm]; grind

private theorem total_ones (xs : List K) :
    total (fun _ => 1) xs = if xs.length%2=0 then 0 else (1:K) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total,List.length_cons,ih]
    by_cases h : xs.length%2=0
    · have h' : (xs.length+1)%2≠0 := by omega
      simp [h,h']; grind
    · have h' : (xs.length+1)%2=0 := by omega
      simp [h,h']; grind

/-- If the slope takes each value except c exactly once, c is forced to be one.
This follows solely from the multiplicative cyclic enumeration and odd cardinality. -/
theorem forced_missing_value (xs : List K) (g c : K) (k : Nat) (hg : (xs.map (g*·)).Perm xs)
    (hn : g≠1) (hlen : xs.length%2=1) (he : ∀ i, 0<i → i≤k → g^(2^i-1)≠1)
    (himage : (c :: xs.map (fun z => slope z k)).Perm (0 :: xs)) : c=1 := by
  have h := total_perm (fun x : K => x) himage
  have h0 := cyclic_moment xs g 1 hg (by simpa [Semiring.pow_one] using hn)
  simp only [Semiring.pow_one] at h0
  simp only [total,total_map] at h
  rw [short_slope_sum xs g k hg he,total_ones,if_neg (by omega),h0] at h
  grind

theorem slope_one (k : Nat) :
    slope (1:K) k = if k%2=0 then 1 else 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [slope,Semiring.one_pow,ih]
    by_cases h : k%2=0
    · have h' : (k+1)%2≠0 := by omega
      simp [h,h']; grind
    · have h' : (k+1)%2=0 := by omega
      simp [h,h']; grind

/-- For an odd run length, no such enumeration of all different slopes is possible. -/
theorem no_distinct_complete_slopes (xs : List K) (g c : K) (k : Nat)
    (hg : (xs.map (g*·)).Perm xs) (hn : g≠1) (hlen : xs.length%2=1)
    (he : ∀ i, 0<i → i≤k → g^(2^i-1)≠1) (hmem : (1:K)∈xs) (hk : k%2=0)
    (himage : (c :: xs.map (fun z => slope z k)).Perm (0 :: xs)) :
    ¬ (c :: xs.map (fun z => slope z k)).Nodup := by
  intro hh
  have hc := forced_missing_value xs g c k hg hn hlen he himage
  subst c
  apply (List.nodup_cons.mp hh).1
  exact List.mem_map.mpr ⟨1,hmem,by rw [slope_one,if_pos hk]⟩

#print axioms no_distinct_complete_slopes
#print axioms cyclic_moment
#print axioms short_slope_sum
#print axioms forced_missing_value
end A401119.MersenneCyclicMoments
