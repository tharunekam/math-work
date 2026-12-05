import DigitCriterion
import RamifiedUniqueness

namespace Erdos132.ConjugateResidues

open Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F] [CharP F 2] [LinearOrder F]

private def residual (tail : R → R) : Nat → R → R
  | 0, a => a
  | k+1, a => tail (residual tail k a)

omit [IsDomain R] [CharP F 2] [LinearOrder F] in
private theorem difference (rho : R →+* F) (pi : R) (lift : F → R) (tail : R → R)
    (expand : ∀ a, a = lift (rho a) + pi*tail a) (a b : R) (k : Nat)
    (same : ∀ j < k, rho (residual tail j a) = rho (residual tail j b)) :
    a-b = pi^k*(residual tail k a - residual tail k b) := by
  induction k with
  | zero => simp [residual]
  | succ k ih =>
    have prev := ih (fun j hj => same j (Nat.lt_succ_of_lt hj))
    have step : residual tail k a-residual tail k b =
        pi*(residual tail (k+1) a - residual tail (k+1) b) := by
      calc residual tail k a - residual tail k b =
            (lift (rho (residual tail k a)) + pi*tail (residual tail k a)) -
            (lift (rho (residual tail k b)) + pi*tail (residual tail k b)) :=
              congrArg₂ (fun x y : R => x-y) (expand _) (expand _)
           _ = _ := by rw [same k (Nat.lt_succ_self k)]; simp only [residual]; ring
    rw [prev,step,pow_succ,mul_assoc]

omit [IsDomain R] [CharP F 2] [LinearOrder F] in
/-- If conjugation acts trivially on residues, the reduced leading norm of
pi^k*a is a fixed scalar times the square of the first unequal digit. -/
theorem norm_leading (rho : R →+* F) (sigma : R →+* R) (pi unit a : R)
    (uniformizer : sigma pi = pi*unit) (acts : ∀ x, rho (sigma x)=rho x) (k : Nat) :
    RamifiedLeading.Leading rho pi ((pi^k*a)*sigma (pi^k*a)) (k+k)
      ((rho unit)^k*(rho a)^2) := by
  refine ⟨unit^k*a*sigma a, ?_, ?_⟩
  · rw [map_mul,map_pow,uniformizer,mul_pow,pow_add]
    ring
  · simp only [map_mul,map_pow,acts]
    ring

/-- Euclidean lengths modeled by z·σ(z) satisfy the logarithmic bound at
a separated dyadic place fixed by conjugation with trivial residue action.
The uniformizer can have any absolute ramification index. -/
theorem card_le (A : Finset Plane) (rho : R →+* F) (onto : Function.Surjective rho)
    (pi unit : R) (pn : pi ≠ 0) (pz : rho pi = 0) (un : rho unit ≠ 0)
    (kernel_pi : ∀ a, rho a = 0 → ∃ c, a=pi*c)
    (separated : ∀ a : R, (∀ k : Nat, pi^k ∣ a) → a=0)
    (sigma : R →+* R) (uniformizer : sigma pi = pi*unit) (acts : ∀ a, rho (sigma a)=rho a)
    (z : Plane → R) (inj : Set.InjOn z (A : Set Plane)) (score : ℝ → R)
    (scores : ∀ x ∈ A, ∀ y ∈ A, score (dist x y) = (z y-z x)*sigma (z y-z x)) :
    A.card ≤ 2^(rareDistances A).card := by
  classical
  let lift (d : F) := (onto d).choose
  have right (d : F) : rho (lift d) = d := (onto d).choose_spec
  have decomp (a : R) : ∃ c, a=lift (rho a)+pi*c := by
    have zero : rho (a-lift (rho a))=0 := by rw [map_sub,right,sub_self]
    obtain ⟨c,hc⟩ := kernel_pi _ zero
    exact ⟨c,by linear_combination hc⟩
  let tail (a : R) := (decomp a).choose
  have expand (a : R) : a = lift (rho a)+pi*tail a := (decomp a).choose_spec
  let digit (k : Nat) (x : Plane) := rho (residual tail k (z x))
  let valid (d : ℝ) (k : Nat) (a : F) :=
    RamifiedLeading.Leading rho pi (score d) (k+k) ((rho unit)^k*a^2)
  apply DigitCriterion.card_le A digit valid
  · intro d k l a b na nb left right'
    let weight (j : Nat) := (rho unit)^(j/2)
    have normK : (k+k)/2=k := by omega
    have normL : (l+l)/2=l := by omega
    have h₁ : RamifiedLeading.Leading rho pi (score d) (k+k) (weight (k+k)*a^2) := by
      simpa only [weight,normK] using left
    have h₂ : RamifiedLeading.Leading rho pi (score d) (l+l) (weight (l+l)*b^2) := by
      simpa only [weight,normL] using right'
    obtain ⟨level,digit_eq⟩ := RamifiedLeading.unique_digit rho pn pz weight
      (fun j => pow_ne_zero _ un) na nb h₁ h₂
    exact ⟨by omega, digit_eq⟩
  · intro x hx y hy ne
    by_contra! all
    apply ne
    apply inj hx hy
    apply sub_eq_zero.mp
    exact separated (z x-z y) (fun k => ⟨_,difference rho pi lift tail expand _ _ k (fun j _ => all j)⟩)
  · intro x hx y hy k prev _
    have eq := difference rho pi lift tail expand (z y) (z x) k (fun j hj => (prev j hj).symm)
    change RamifiedLeading.Leading rho pi (score (dist x y)) (k+k)
      ((rho unit)^k * (rho (residual tail k (z y))-rho (residual tail k (z x)))^2)
    rw [scores x hx y hy,eq,←map_sub]
    exact norm_leading rho sigma pi unit _ uniformizer acts k

end Erdos132.ConjugateResidues

#print axioms Erdos132.ConjugateResidues.norm_leading
#print axioms Erdos132.ConjugateResidues.card_le
