import GlobalIteration
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Units.Equiv

namespace MO121687.Full
open Finset MvPolynomial

private theorem pow_below {σ : Type*} {x y : Poly σ} (hx : Positive x) (hy : Positive y)
    (h : Below x y) (k : ℕ) : Below (x^k) (y^k) := by
  induction k with
  | zero => exact Below.refl _
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact (ih.mul_right hx).trans (by simpa [mul_comm] using h.mul_right (hy.pow k))

/-- Positive differences of two ordered powers prove one symmetric
degree-preserving transfer without any general Muirhead machinery. -/
theorem transfer_pair {σ : Type*} (x y : Poly σ) (l d : ℕ)
    (hx : Positive x) (hy : Positive y) (h : Below x y ∨ Below y x) :
    Below (x^(l+d+1)*y^(l+1)+y^(l+d+1)*x^(l+1))
      (x^(l+d+2)*y^l+y^(l+d+2)*x^l) := by
  have H (a b : Poly σ) (ha : Positive a) (hb : Positive b) (hab : Below a b) :
      Positive ((b-a)*(b^(d+1)-a^(d+1))) :=
    ((below_iff _ _).mp hab).mul ((below_iff _ _).mp (pow_below ha hb hab (d+1)))
  have hpos : Positive ((y-x)*(y^(d+1)-x^(d+1))) := by
    rcases h with h|h
    · exact H x y hx hy h
    · convert H y x hy hx h using 1; ring
  rw [below_iff]
  convert ((hx.mul hy).pow l).mul hpos using 1
  simp only [pow_add,pow_one,pow_two,mul_pow]
  ring

abbrev PermN (n : ℕ) := Equiv.Perm (Fin n)
noncomputable def orbitTerm {n : ℕ} {σ : Type*} (A : Fin n → Poly σ)
    (e : Fin n → ℕ) (p : PermN n) := ∏ i, (A (p i))^(e i)

noncomputable def orbitSum {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (e : Fin n → ℕ) :=
  ∑ p : PermN n, orbitTerm A e p

def move {n : ℕ} (e : Fin n → ℕ) (i j : Fin n) :=
  Function.update (Function.update e i (e i-1)) j (e j+1)

private theorem pair_prod {n : ℕ} {R : Type*} [CommMonoid R] (f : Fin n → R)
    {i j : Fin n} (h : i≠j) :
    (∏ k,f k) = (∏ k ∈ (univ.erase i).erase j,f k) * (f i*f j) := by
  rw [← prod_erase_mul _ f (mem_univ i),
    ← prod_erase_mul _ f (mem_erase.mpr ⟨h.symm,mem_univ j⟩)]
  ac_rfl

private theorem sum_swap {n : ℕ} {R : Type*} [AddCommMonoid R] (f : PermN n → R)
    (i j : Fin n) : (∑ p : PermN n, f (p * Equiv.swap i j)) = ∑ p, f p := by
  exact Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) f

theorem orbit_transfer {n : ℕ} {σ : Type*} (A : Fin n → Poly σ)
    (hp : ∀ i, Positive (A i)) (hchain : ∀ i j, i≤j → Below (A i) (A j))
    (e : Fin n → ℕ) (i j : Fin n) (hgap : e j+2 ≤ e i) :
    Below (orbitSum A (move e i j)) (orbitSum A e) := by
  classical
  have hij : i≠j := by rintro rfl; omega
  let t := Equiv.swap i j
  let s : Finset (Fin n) := (univ.erase i).erase j
  have pair (p : PermN n) : Below
      (orbitTerm A (move e i j) p + orbitTerm A (move e i j) (p*t))
      (orbitTerm A e p + orbitTerm A e (p*t)) := by
    let x := A (p i)
    let y := A (p j)
    let l := e j
    let d := e i-e j-2
    let rest := ∏ k∈s,(A (p k))^(e k)
    have he : e i=l+d+2 := by dsimp [l,d]; omega
    have he' : e i-1=l+d+1 := by omega
    have hm : move e i j i=l+d+1 := by simp [move,hij,he']
    have hm' : move e i j j=l+1 := by simp [move,l]
    have H (v : Fin n → ℕ) (hv : ∀ k∈s, v k = e k) :
        orbitTerm A v p = rest*(x^(v i)*y^(v j)) ∧
        orbitTerm A v (p*t) = rest*(y^(v i)*x^(v j)) := by
      have hrest : (∏ k∈s,(A (p k))^(v k)) = rest :=
        prod_congr rfl fun k hk => by rw [hv k hk]
      have hswap : (∏ k∈s,(A ((p*t) k))^(v k)) = rest := by
        apply prod_congr rfl
        intro k hk
        obtain ⟨hkj,hki,_⟩ := (show k ≠ j ∧ k ≠ i ∧ k∈(univ:Finset (Fin n)) from
          by simpa only [s,mem_erase] using hk)
        simp [t,Equiv.swap_apply_of_ne_of_ne hki hkj,hv k hk]
      constructor
      · exact (pair_prod _ hij).trans (by rw [hrest])
      · exact (pair_prod _ hij).trans (by rw [hswap]; simp [t,x,y])
    have H₀ := H e (fun _ _ => rfl)
    have H₁ := H (move e i j) (fun k hk => by
      obtain ⟨hkj,hki,_⟩ := (show k ≠ j ∧ k ≠ i ∧ k∈(univ:Finset (Fin n)) from
        by simpa only [s,mem_erase] using hk)
      simp [move,hki,hkj])
    have hr : Positive rest := Positive.prod _ _ fun k _ => (hp _).pow _
    have ord : Below x y ∨ Below y x := (le_total (p i) (p j)).imp (hchain _ _) (hchain _ _)
    have B := (transfer_pair x y l d (hp _) (hp _) ord).mul_right hr
    rw [H₁.1,H₁.2,H₀.1,H₀.2,hm,hm',he]
    simpa only [add_mul,mul_comm rest] using B
  intro m
  have H := sum_le_sum (fun p (_ : p ∈ (univ:Finset (PermN n))) => pair p m)
  simp only [coeff_add,sum_add_distrib] at H
  rw [sum_swap (fun p => (orbitTerm A (move e i j) p).coeff m) i j,
    sum_swap (fun p => (orbitTerm A e p).coeff m) i j] at H
  simp only [orbitSum,coeff_sum]
  linarith

#print axioms orbit_transfer
end MO121687.Full
