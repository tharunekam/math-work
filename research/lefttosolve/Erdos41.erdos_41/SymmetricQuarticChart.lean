module
prelude
public import QuarticPairedMoments
public import Init.ByCases

@[expose] public section
namespace Erdos41.SymmetricQuarticChart
open Lean.Grind

variable {K : Type} [Field K]

def Unique (S : K → Prop) : Prop :=
  ∀ a b c u v w, S a → S b → S c → S u → S v → S w →
    a+b+c=u+v+w → a^2+b^2+c^2=u^2+v^2+w^2 →
    a^4+b^4+c^4=u^4+v^4+w^4 → [a,b,c].Perm [u,v,w]

def SumFreeOffZero (S : K → Prop) : Prop :=
  ∀ a b c, S a → S b → S c → a≠0 → b≠0 → c≠0 → a+b≠c

private def product : List K → K
  | [] => 1
  | x::xs => x*product xs

private theorem product_perm {l r : List K} (h : l.Perm r) : product l=product r := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [product, ih]
  | swap a b t => simp only [product]; grind only
  | trans _ _ ih jh => exact ih.trans jh

private theorem zero_cubes {S : K → Prop} (sym : ∀ x, S x → S (-x))
    (hs : SumFreeOffZero S) {a b c : K} (sa : S a) (sb : S b) (sc : S c)
    (total : a+b+c=0) : a^3+b^3+c^3=0 := by
  by_cases ha : a=0
  · have e : c= -b := by grind only
    rw [ha,e]; grind only
  by_cases hb : b=0
  · have e : c= -a := by grind only
    rw [hb,e]; grind only
  by_cases hc : c=0
  · have e : b= -a := by grind only
    rw [hc,e]; grind only
  exact False.elim (hs a b (-c) sa sb (sym c sc) ha hb (by grind only) (by grind only))

/-- Negation-invariant parameter sets for the quartic moment chart are classified by
sum-freeness of their nonzero parameters. -/
theorem unique_iff (S : K → Prop) (sym : ∀ x, S x → S (-x))
    (two : (2:K)≠0) (three : (3:K)≠0) : Unique S ↔ SumFreeOffZero S := by
  constructor
  · intro uni a b c sa sb sc ha hb hc eq
    have pr := uni a b (-c) (-a) (-b) c sa sb (sym c sc) (sym a sa) (sym b sb) sc
      (by grind only) (by grind only) (by grind only)
    have prod := product_perm pr
    simp only [product] at prod
    have z : (2:K)*(a*(b*c))=0 := by grind only
    have yz := (Field.of_mul_eq_zero ((Field.of_mul_eq_zero z).resolve_left two)).resolve_left ha
    exact (Field.of_mul_eq_zero yz).elim hb hc
  · intro hs a b c u v w sa sb sc su sv sw one second fourth
    by_cases zero : a+b+c=0
    · have rhs : u+v+w=0 := one ▸ zero
      exact MomentCurveTripleFibers.power_sum_permutation two three one second
        ((zero_cubes sym hs sa sb sc zero).trans (zero_cubes sym hs su sv sw rhs).symm)
    · exact QuarticPairedMoments.permutation two three zero one second fourth

end Erdos41.SymmetricQuarticChart
#print axioms Erdos41.SymmetricQuarticChart.unique_iff
