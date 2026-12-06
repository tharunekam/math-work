import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos132.BinaryGramAxes

abbrev V := ℝ × ℝ

noncomputable def energy (x : V) : ℝ := x.1^2+x.2^2

noncomputable def gram (a b c : ℝ) (x : V) : ℝ :=
  a*x.1^2+b*x.1*x.2+c*x.2^2

noncomputable def frame (p q : ℝ) (x : V) : V :=
  (p*x.1+q*x.2,q*x.1-p*x.2)

theorem injective {p q : ℝ} (nz : p^2+q^2 ≠ 0) : Function.Injective (frame p q) := by
  intro x y equal
  have h₁ : p*x.1+q*x.2=p*y.1+q*y.2 := congrArg Prod.fst equal
  have h₂ : q*x.1-p*x.2=q*y.1-p*y.2 := congrArg Prod.snd equal
  apply Prod.ext
  · apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (p^2+q^2)*(x.1-y.1)=0 by linear_combination p*h₁+q*h₂)).resolve_left nz
  · apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (p^2+q^2)*(x.2-y.2)=0 by linear_combination q*h₁-p*h₂)).resolve_left nz

theorem subtract (p q : ℝ) (x y : V) : frame p q (x-y)=frame p q x-frame p q y := by
  apply Prod.ext
  · change p*(x.1-y.1)+q*(x.2-y.2)=(p*x.1+q*x.2)-(p*y.1+q*y.2)
    ring
  · change q*(x.1-y.1)-p*(x.2-y.2)=(q*x.1-p*x.2)-(q*y.1-p*y.2)
    ring

/-- Equal values of the ordinary squared norm and any nonscalar binary
quadratic form fix the two squared coordinates in one common orthogonal frame. -/
theorem diagonalize (a b c : ℝ) (nonscalar : a≠c ∨ b≠0) :
    ∃ p q : ℝ, p^2+q^2≠0 ∧ ∀ x y : V,
      energy x=energy y → gram a b c x=gram a b c y →
      (frame p q x).1^2=(frame p q y).1^2 ∧ (frame p q x).2^2=(frame p q y).2^2 := by
  by_cases zero : b=0
  · subst b
    have different : a≠c := nonscalar.resolve_right (fun h => h rfl)
    refine ⟨1,0,by norm_num,?_⟩
    intro x y he hq
    unfold energy at he
    unfold gram at hq
    have mulzero : (a-c)*(x.1^2-y.1^2)=0 := by linear_combination hq-c*he
    have first := sub_eq_zero.mp ((mul_eq_zero.mp mulzero).resolve_left (sub_ne_zero.mpr different))
    have second : x.2^2=y.2^2 := by linarith only [first,he]
    simpa [frame] using And.intro first second
  · let delta := (c-a)^2+b^2
    let k := (c-a)+Real.sqrt delta
    have nd : 0≤delta := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have root := Real.sq_sqrt nd
    have eigen : k^2-b^2-2*k*(c-a)=0 := by
      dsimp only [k,delta] at root ⊢
      linear_combination root
    have nz : b^2+k^2≠0 := by nlinarith only [sq_pos_of_ne_zero zero,sq_nonneg k]
    refine ⟨b,k,nz,?_⟩
    have axis (v : V) : (frame b k v).1^2 =
        (b^2-2*k*a)*energy v+2*k*gram a b c v := by
      unfold frame energy gram
      linear_combination v.2^2*eigen
    have total (v : V) : (frame b k v).1^2+(frame b k v).2^2=(b^2+k^2)*energy v := by
      unfold frame energy
      ring
    intro x y he hq
    have first : (frame b k x).1^2=(frame b k y).1^2 := by rw [axis x,axis y,he,hq]
    have sum := (total x).trans ((congrArg (fun e : ℝ => (b^2+k^2)*e) he).trans (total y).symm)
    exact ⟨first,by linarith only [sum,first]⟩

end Erdos132.BinaryGramAxes

#print axioms Erdos132.BinaryGramAxes.injective
#print axioms Erdos132.BinaryGramAxes.subtract
#print axioms Erdos132.BinaryGramAxes.diagonalize
