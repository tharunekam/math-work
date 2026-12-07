module
prelude
public import Init.Data.List.Int.Sum
public import Init.Data.List.Lemmas
public import Init.Data.Int.Order
public import Init.Grind
public import Init.GrindInstances.Ring.Int
public import Init.Grind.Ordered.Int
public import Init.Omega

@[expose] public section

namespace PhaseGram

structure Site where
  representations : Int
  weight : Int
  minimum : Int

def total (f : Site → Int) (sites : List Site) : Int := (sites.map f).sum

def count (site : Site) := site.representations
def parity (site : Site) := site.representations % 2
def square (site : Site) := site.representations * site.representations
def weighted (site : Site) := site.weight * site.representations

/-- Sum the integer lower bounds certified independently for the sum rows. -/
theorem sumSiteBounds (S v w : Int) (sites : List Site)
    (siteBound : ∀ a, List.Mem a sites → a.minimum ≤
      S*(6*count a+7*parity a-square a)+(a.weight-v)*count a-w*parity a) :
    total Site.minimum sites ≤
      (6*S-v)*total count sites + (7*S-w)*total parity sites
      - S*total square sites + total weighted sites := by
  induction sites with
  | nil => simp [total]
  | cons a sites ih =>
    have first := siteBound a (List.Mem.head _)
    have rest := ih (fun b hb => siteBound b (List.Mem.tail a hb))
    simp only [total] at rest
    simp only [total, List.map_cons, List.sum_cons]
    calc
      _ ≤ _ := Int.add_le_add first rest
      _ = _ := by unfold weighted count; grind

/-- Substitute the representation counts, diagonal parity count and energy
into the list inequality. -/
theorem phaseTail (S v w k E LR B : Int) (sites : List Site)
    (hcount : total count sites = k*k) (hparity : total parity sites = k)
    (hsquares : total square sites = E) (hweighted : total weighted sites = LR)
    (hminima : total Site.minimum sites = B)
    (siteBound : ∀ a, List.Mem a sites → a.minimum ≤
      S*(6*count a+7*parity a-square a)+(a.weight-v)*count a-w*parity a) :
    (v-6*S)*k*k+(w-7*S)*k+B ≤ LR-S*E := by
  have summed := sumSiteBounds S v w sites siteBound
  rw [hcount,hparity,hsquares,hweighted,hminima] at summed
  have norm : (v-6*S)*k*k+(w-7*S)*k =
      -((6*S-v)*(k*k)+(7*S-w)*k) := by grind
  rw [norm]
  omega

/-- Eliminate the shared energy and weighted sum from the two total bounds. -/
theorem combine (S t δ W₀ v w k E LR C B : Int)
    (gram : (S+t-δ)*k*k-W₀*k+LR-2*C ≤ S*E)
    (tail : (v-6*S)*k*k+(w-7*S)*k+B ≤ LR-S*E) :
    (S+t-δ+v-6*S)*k*k+(w-7*S-W₀)*k+B-2*C ≤ 0 := by
  have joined := Int.add_le_add gram tail
  have norm : (S+t-δ+v-6*S)*k*k+(w-7*S-W₀)*k+B-2*C =
      ((S+t-δ)*k*k-W₀*k+LR-2*C)+((v-6*S)*k*k+(w-7*S)*k+B)-LR := by grind
  rw [norm]
  omega

theorem polynomial (k : Int) (hk : 54 ≤ k) :
    815889 ≤ 80662*k*k-320590*k-217082643 := by
  have h₁ : 0 ≤ k-54 := by omega
  have h₂ : 0 ≤ 80662*(k+54)-320590 := by omega
  have h := Int.mul_nonneg h₁ h₂
  grind

/-- The row-table and Gram totals imply the contradiction for every k ≥ 54.
The two hypotheses correspond directly to the independently evaluated table. -/
theorem no54 (k E LR : Int) (hk : 54 ≤ k)
    (gram : (10000+101900-8)*k*k-212850*k+LR-2*74990435 ≤ 10000*E)
    (tail : (28770-6*10000)*k*k+(-37740-7*10000)*k-67101773 ≤ LR-10000*E) :
    False := by
  have h := combine 10000 101900 8 212850 28770 (-37740) k E LR
    74990435 (-67101773) gram tail
  have positive := polynomial k hk
  grind

#print axioms sumSiteBounds
#print axioms phaseTail
#print axioms combine
#print axioms polynomial
#print axioms no54

end PhaseGram
