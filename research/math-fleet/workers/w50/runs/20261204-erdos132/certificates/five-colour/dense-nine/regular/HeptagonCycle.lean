import UnitCircleSpokes
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin

namespace Erdos132.HeptagonAxis
open Finset ComplexConjugate

/-- Equal consecutive chords of an injectively traversed seven-cycle on the unit
circle force a single rotation throughout the cycle. -/
theorem unit_cycle_is_rotation (v : ℕ → ℂ) (initial : v 0=1)
    (unit : ∀ k, Complex.normSq (v k)=1)
    (sides : ∀ k, Complex.normSq (v (k+1)-v k)=Complex.normSq (v 1-v 0))
    (skip : ∀ k, v k≠v (k+2)) :
    ∀ k, v k=(v 1)^k := by
  have nonzero (k : ℕ) : v k≠0 := by intro e; simpa [e] using unit k
  have recurrence (k : ℕ) : v k*v (k+2)=v (k+1)^2 := by
    let a := v k / v (k+1)
    let b := v (k+2) / v (k+1)
    have au : Complex.normSq a=1 := by simp [a,unit]
    have bu : Complex.normSq b=1 := by simp [b,unit]
    have an : a≠0 := div_ne_zero (nonzero _) (nonzero _)
    have bn : b≠0 := div_ne_zero (nonzero _) (nonzero _)
    have different : a≠b := fun h => skip k ((div_left_inj' (nonzero _)).mp h)
    have ab : Complex.normSq (1-a)=Complex.normSq (1-b) := by
      have va : 1-a=(v (k+1)-v k)/v (k+1) := by dsimp [a]; field_simp [nonzero]
      have vb : 1-b= -((v (k+2)-v (k+1))/v (k+1)) := by dsimp [b]; field_simp [nonzero] <;> ring
      rw [va,vb]
      simpa [unit] using (sides k).trans (sides (k+1)).symm
    have eq : spoke (1:ℂ) 1 a=spoke (1:ℂ) 1 b := by
      simpa only [map_one] using
        (spoke_norm 1 a au).trans ((congrArg (fun x : ℝ => (x:ℂ)) ab).trans (spoke_norm 1 b bu).symm)
    have product := equal_spokes_axis an bn different eq
    dsimp [a,b] at product
    field_simp [nonzero] at product
    linear_combination -product
  have advance (k : ℕ) : v (k+1)=v 1*v k := by
    induction k with
    | zero => simp [initial]
    | succ k ih =>
      apply mul_left_cancel₀ (nonzero k)
      calc v k*v (k+2) = v (k+1)^2 := recurrence k
           _ = v k*(v 1*v (k+1)) := by rw [ih]; ring
  intro k
  induction k with
  | zero => simpa using initial
  | succ k ih => rw [advance,ih,pow_succ,mul_comm]

def centre7 (f : Fin 7 → ℂ) : ℂ :=
  ⟨(∑ i, (f i).re)/7,(∑ i, (f i).im)/7⟩

private theorem centroid_expansion (f : Fin 7 → ℂ) (a b : ℂ)
    (equal : (∑ i, Complex.normSq (a-f i))=∑ i, Complex.normSq (b-f i)) :
    Complex.normSq (a-centre7 f)=Complex.normSq (b-centre7 f) := by
  simp [centre7,Complex.normSq_apply,Fin.sum_univ_succ] at equal ⊢
  linear_combination (1/7:ℝ)*equal

def cyclic7 (k : ℕ) : Fin 7 := ⟨k%7,Nat.mod_lt _ (by decide)⟩

/-- A seven-cycle whose vertices have equal squared-distance row sums and whose
consecutive edges have one length is a regular heptagon in an arbitrary frame. -/
theorem cycle_is_regular (f : Fin 7 → ℂ) (injective : Function.Injective f)
    (same_row : ∀ i, (∑ j, Complex.normSq (f i-f j))=∑ j, Complex.normSq (f 0-f j))
    (sides : ∀ k : ℕ, Complex.normSq (f (cyclic7 (k+1))-f (cyclic7 k))
                   =Complex.normSq (f (cyclic7 1)-f (cyclic7 0))) :
    ∃ o w z : ℂ, w≠0 ∧ z^7=1 ∧ Function.Injective (fun i : Fin 7 => z^i.val) ∧
      ∀ i : Fin 7, f i=o+w*z^i.val := by
  let o := centre7 f
  let w := f 0-o
  have sphere (i : Fin 7) : Complex.normSq (f i-o)=Complex.normSq w :=
    centroid_expansion f _ _ (same_row i)
  have wn : w≠0 := by
    intro zero
    have eq := sphere 1
    rw [zero] at eq
    have v : f 1=o := sub_eq_zero.mp (Complex.normSq_eq_zero.mp (by simpa using eq))
    have v0 : f 0=o := sub_eq_zero.mp zero
    exact (by decide : (1:Fin 7)≠0) (injective (v.trans v0.symm))
  have wn' : Complex.normSq w≠0 := fun e => wn (Complex.normSq_eq_zero.mp e)
  let v := fun k : ℕ => (f (cyclic7 k)-o)/w
  have initial : v 0=1 := by change w/w=1; exact div_self wn
  have unit (k : ℕ) : Complex.normSq (v k)=1 := by simp [v,sphere,wn']
  have difference (a b : ℕ) : v a-v b=(f (cyclic7 a)-f (cyclic7 b))/w := by
    dsimp [v]
    rw [←sub_div]
    ring
  have edge (k : ℕ) : Complex.normSq (v (k+1)-v k)=Complex.normSq (v 1-v 0) := by
    simp only [difference,map_div₀,sides k]
  have skip (k : ℕ) : v k≠v (k+2) := by
    intro eq
    have line : f (cyclic7 k)-o=f (cyclic7 (k+2))-o := (div_left_inj' wn).mp eq
    have e := congrArg Fin.val (injective (sub_left_inj.mp line))
    change k%7=(k+2)%7 at e
    omega
  have powers := unit_cycle_is_rotation v initial unit edge skip
  refine ⟨o,w,v 1,wn,?_,?_,?_⟩
  · rw [←powers]
    exact initial
  · intro i j h
    rw [←powers,←powers] at h
    have e : f (cyclic7 i.val)-o=f (cyclic7 j.val)-o := (div_left_inj' wn).mp h
    have ne := injective (sub_left_inj.mp e)
    simpa [cyclic7,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using ne
  · intro i
    rw [←powers]
    simp only [v,cyclic7,Nat.mod_eq_of_lt i.isLt,Fin.eta]
    field_simp [wn] <;> ring

end Erdos132.HeptagonAxis

#print axioms Erdos132.HeptagonAxis.unit_cycle_is_rotation
#print axioms Erdos132.HeptagonAxis.cycle_is_regular
