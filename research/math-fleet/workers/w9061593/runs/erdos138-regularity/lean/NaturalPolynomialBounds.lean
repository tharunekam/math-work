import Mathlib

namespace E138Regularity.Higher

/-- A uniform natural polynomial upper bound, including the origin. -/
def HasNaturalPolynomialBound (f : ℕ → ℕ) : Prop :=
  ∃ C E : ℕ, ∀ n, f n≤C*(n+1)^E

theorem HasNaturalPolynomialBound.of_le {f g : ℕ → ℕ} (hg : HasNaturalPolynomialBound g)
    (h : ∀ n, f n≤g n) : HasNaturalPolynomialBound f := by
  obtain ⟨C,E,b⟩ := hg
  exact ⟨C,E,fun n => (h n).trans (b n)⟩

theorem natural_polynomial_bound_const (c : ℕ) : HasNaturalPolynomialBound (fun _ => c) :=
  ⟨c,0,fun _ => by simp⟩

theorem natural_polynomial_bound_id : HasNaturalPolynomialBound (fun n => n) :=
  ⟨1,1,fun n => by simp⟩

theorem HasNaturalPolynomialBound.add {f g : ℕ → ℕ} (hf : HasNaturalPolynomialBound f)
    (hg : HasNaturalPolynomialBound g) : HasNaturalPolynomialBound (fun n => f n+g n) := by
  obtain ⟨A,e,fa⟩ := hf
  obtain ⟨B,j,gb⟩ := hg
  refine ⟨A+B,max e j,fun n => ?_⟩
  have a := (fa n).trans (Nat.mul_le_mul_left A
    (Nat.pow_le_pow_right (by omega : 1≤n+1) (le_max_left e j)))
  have b := (gb n).trans (Nat.mul_le_mul_left B
    (Nat.pow_le_pow_right (by omega : 1≤n+1) (le_max_right e j)))
  simpa only [Nat.add_mul] using Nat.add_le_add a b

theorem HasNaturalPolynomialBound.max {f g : ℕ → ℕ} (hf : HasNaturalPolynomialBound f)
    (hg : HasNaturalPolynomialBound g) : HasNaturalPolynomialBound (fun n => max (f n) (g n)) :=
  (hf.add hg).of_le (fun n => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

theorem HasNaturalPolynomialBound.mul {f g : ℕ → ℕ} (hf : HasNaturalPolynomialBound f)
    (hg : HasNaturalPolynomialBound g) : HasNaturalPolynomialBound (fun n => f n*g n) := by
  obtain ⟨A,e,fa⟩ := hf
  obtain ⟨B,j,gb⟩ := hg
  refine ⟨A*B,e+j,fun n => ?_⟩
  calc
    _ ≤ (A*(n+1)^e)*(B*(n+1)^j) := Nat.mul_le_mul (fa n) (gb n)
    _ = _ := by rw [pow_add]; ring

theorem HasNaturalPolynomialBound.pow {f : ℕ → ℕ} (hf : HasNaturalPolynomialBound f) (k : ℕ) :
    HasNaturalPolynomialBound (fun n => (f n)^k) := by
  obtain ⟨A,e,fa⟩ := hf
  refine ⟨A^k,e*k,fun n => ?_⟩
  calc
    _ ≤ (A*(n+1)^e)^k := Nat.pow_le_pow_left (fa n) k
    _ = _ := by rw [mul_pow,pow_mul]

theorem HasNaturalPolynomialBound.comp {f g : ℕ → ℕ} (hf : HasNaturalPolynomialBound f)
    (hg : HasNaturalPolynomialBound g) : HasNaturalPolynomialBound (fun n => f (g n)) := by
  obtain ⟨A,e,fa⟩ := hf
  exact ((natural_polynomial_bound_const A).mul ((hg.add (natural_polynomial_bound_const 1)).pow e)).of_le
    (fun n => fa (g n))

theorem finite_sum_natural_polynomial_bound {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℕ)
    (each : ∀ i ∈ s, HasNaturalPolynomialBound (f i)) :
    HasNaturalPolynomialBound (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using natural_polynomial_bound_const 0
  | @insert a s ha ih =>
    have p := (each a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => each i (Finset.mem_insert_of_mem hi)))
    simpa only [Finset.sum_insert ha] using p

end E138Regularity.Higher
