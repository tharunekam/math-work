import ReflectedSparseSoundness
import ReflectedGramCore
import PatternSoundness

namespace Erdos132.ReflectedPattern
open Erdos132.ReflectedSparse
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.MixedGram (det3 entry minor_zero)

theorem eval_determinant (X : ℕ → ℝ) (m : Fin 3 → Fin 3 → Poly) :
    eval X (determinant m) = det3 (fun i j => eval X (m i j)) := by
  simp only [determinant,det3,eval_add,eval_sub,eval_mul]

theorem eval_minor_zero (X : ℕ → ℝ) (d : ℕ → ℕ → Poly) (p : ℕ → Plane)
    (edge : ∀ i j, eval X (d i j) = sqDist (p i) (p j)) (code : ℕ) :
    eval X (minor d code) = 0 := by
  rw [minor,eval_determinant]
  simpa only [eval_add,eval_sub,edge,entry] using
    minor_zero (p (vertex code 0)) (fun i => p (vertex code (i.val+1)))
      (fun j => p (vertex code (j.val+4)))

theorem eval_sum_zero (X : ℕ → ℝ) (d : ℕ → ℕ → Poly) (p : ℕ → Plane)
    (edge : ∀ i j, eval X (d i j) = sqDist (p i) (p j)) (terms : List WeightedMinor) :
    eval X (sumTerms d terms) = 0 := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨q,w⟩ := t
    simp only [sumTerms,eval_add,eval_mul,eval_minor_zero X d p edge,ih,mul_zero,add_zero]

theorem contradiction_of_identity (s : Certificate) (X : ℕ → ℝ) (key : ℕ → ℕ)
    (d : ℕ → ℕ → Poly) (p : ℕ → Plane)
    (edge : ∀ i j, eval X (d i j) = sqDist (p i) (p j))
    (valid : identityHolds key d s = true) (scale : s.scale ≠ 0)
    (nonzero : ∀ f ∈ s.factors, eval X (factor key f) ≠ 0) : False := by
  have prod_ne (fs : List Factor) (nz : ∀ f ∈ fs, eval X (factor key f) ≠ 0) :
      eval X (product key fs) ≠ 0 := by
    induction fs with
    | nil => simp [product,eval_constant]
    | cons f fs ih =>
      rw [product,eval_mul]
      exact mul_ne_zero (nz f (.head _)) (ih (fun g hg => nz g (.tail _ hg)))
  have same := equal_of_checked X valid
  rw [eval_mul,eval_constant,eval_sum_zero X d p edge] at same
  exact (mul_ne_zero (by exact_mod_cast scale) (prod_ne s.factors nonzero)) same

def colour {n k : ℕ} [NeZero k] (word : ℕ) (i j : Fin n) : Fin k :=
  Fin.ofNat k (digit n word i.val j.val)

private theorem all_primes : ∀ c : Fin 8, Nat.Prime (primeKey c.val) := by decide
private theorem distinct_keys :
    ∀ c d : Fin 8, primeKey c.val = primeKey d.val → c=d := by decide

private theorem key_prime {k : ℕ} (hk : k ≤ 8) (c : Fin k) :
    Nat.Prime (primeKey c.val) := all_primes ⟨c.val,lt_of_lt_of_le c.isLt hk⟩

private theorem key_inj {k : ℕ} (hk : k ≤ 8) {c d : Fin k}
    (same : primeKey c.val = primeKey d.val) : c = d := by
  have h := distinct_keys ⟨c.val,lt_of_lt_of_le c.isLt hk⟩
    ⟨d.val,lt_of_lt_of_le d.isLt hk⟩ same
  exact Fin.ext (congrArg (fun z : Fin 8 => z.val) h)

noncomputable def assign {k : ℕ} (x : Fin k → ℝ) (z : ℕ) : ℝ := by
  classical
  exact if h : ∃ c : Fin k, primeKey c.val = z then x (Classical.choose h) else 0

private theorem eval_key {k : ℕ} (hk : k ≤ 8) (x : Fin k → ℝ) (c : Fin k) :
    eval (assign x) (indeterminate (primeKey c.val)) = x c := by
  rw [eval_variable,monomial_prime _ (key_prime hk c)]
  have hit : ∃ d : Fin k, primeKey d.val = primeKey c.val := ⟨c,rfl⟩
  simp only [assign,dif_pos hit]
  exact congrArg x (key_inj hk (Classical.choose_spec hit))

theorem excludes {n k : ℕ} [NeZero n] [NeZero k] (hk : k ≤ 8) (s : Certificate)
    (good : checked n k s = true) (p : Fin n → Plane) (x : Fin k → ℝ)
    (inj : Function.Injective x) (nz : ∀ c, x c ≠ 0)
    (h : ∀ i j, i < j → sqDist (p i) (p j) = x (colour (k:=k) s.word i j)) : False := by
  classical
  obtain ⟨valid,identity⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨scale,factors⟩ := Bool.and_eq_true_iff.mp valid
  let pt := fun i : ℕ => p (Fin.ofNat n i)
  refine contradiction_of_identity s (assign x) primeKey (table n k s.word) pt ?_ identity
    (of_decide_eq_true scale) ?_
  · intro i j
    let a := Fin.ofNat n i
    let b := Fin.ofNat n j
    change eval (assign x) (if a.val=b.val then [] else
      indeterminate (primeKey (digit n s.word a.val b.val % k))) = sqDist (p a) (p b)
    by_cases eq : a=b
    · rw [eq,if_pos rfl]
      simp [eval,sqDist]
    · rw [if_neg (fun e => eq (Fin.ext e))]
      change eval (assign x) (indeterminate (primeKey (colour (k:=k) s.word a b).val)) = _
      rw [eval_key hk x]
      rcases lt_or_gt_of_ne eq with lt | gt
      · exact (h a b lt).symm
      · have swap : colour (k:=k) s.word a b = colour (k:=k) s.word b a := by
          simp only [colour,digit,min_comm a.val b.val,max_comm a.val b.val]
        rw [swap,←h b a gt]
        exact congrArg (fun z : ℝ => z^2) (dist_comm (p b) (p a))
  · intro f hf
    obtain ⟨ha,hb⟩ := of_decide_eq_true (List.all_eq_true.mp factors f hf)
    let a : Fin k := ⟨f.1,ha⟩
    by_cases zero : f.2 = 0
    · rw [factor,if_pos zero]
      exact (eval_key hk x a).symm ▸ nz a
    · obtain ⟨hb,ne⟩ := hb.resolve_left zero
      let b : Fin k := ⟨f.2-1,hb⟩
      rw [factor,if_neg zero,eval_sub,eval_key hk x a,eval_key hk x b]
      exact sub_ne_zero.mpr (fun e => ne (congrArg Fin.val (inj e)))

theorem excludes_realization {n k : ℕ} [NeZero n] [NeZero k] (hk : k ≤ 8)
    (s : Certificate) (good : checked n k s = true) (p : Fin n → Plane)
    (hp : Function.Injective p) (x : Fin k → ℝ) (hx : Function.Injective x)
    (h : ∀ i j, i < j → sqDist (p i) (p j) = x (colour (k:=k) s.word i j))
    (hits : ∀ c : Fin k, ∃ i j : Fin n, i < j ∧ colour (k:=k) s.word i j = c) : False :=
  excludes hk s good p x hx (Erdos132.PatternSoundness.colour_ne_zero p hp _ x h hits) h

end Erdos132.ReflectedPattern
#print axioms Erdos132.ReflectedPattern.excludes_realization
