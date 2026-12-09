import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A coordinate model for the finite affine planes used in sparse Sidon
extension obstructions. It counts the lines and their sizes, proves uniqueness
of the line through two distinct points, and rules out two common points on
distinct lines. -/

namespace DenseSidon.AffinePlane

abbrev Line (F : Type*) := F ⊕ (F×F)

/-- Vertical x=c and nonvertical y=a*x+b lines. -/
def On {F : Type*} [Field F] : Line F → F×F → Prop
  | .inl c, u => u.1=c
  | .inr (a,b), u => u.2=a*u.1+b

instance {F : Type*} [Field F] [DecidableEq F] (l : Line F) (u : F×F) :
    Decidable (On l u) := by
  rcases l with c|⟨a,b⟩ <;> dsimp [On] <;> infer_instance

/-- One coordinate parametrizes all points of each line bijectively. -/
def parametrize {F : Type*} [Field F] (l : Line F) : F ≃ {u : F×F // On l u} := by
  rcases l with c|⟨a,b⟩
  · exact {
      toFun := fun t => ⟨(c,t),rfl⟩
      invFun := fun u => u.val.2
      left_inv := fun _ => rfl
      right_inv := fun u => Subtype.ext (Prod.ext u.property.symm rfl) }
  · exact {
      toFun := fun t => ⟨(t,a*t+b),rfl⟩
      invFun := fun u => u.val.1
      left_inv := fun _ => rfl
      right_inv := fun u => Subtype.ext (Prod.ext rfl u.property.symm) }

/-- Two different points lie on exactly one line. This includes verticals. -/
theorem exists_unique_line {F : Type*} [Field F] {u v : F×F} (distinct : u≠v) :
    ∃! l : Line F, On l u ∧ On l v := by
  classical
  rcases u with ⟨x,y⟩
  rcases v with ⟨x',y'⟩
  by_cases h : x=x'
  · subst x'
    refine ⟨Sum.inl x,⟨rfl,rfl⟩,?_⟩
    intro l along
    rcases l with c|⟨a,b⟩
    · have same : x=c := along.1
      exact congrArg Sum.inl same.symm
    · change y=a*x+b ∧ y'=a*x+b at along
      exact (distinct (Prod.ext rfl (along.1.trans along.2.symm))).elim
  · let a := (y'-y)/(x'-x)
    let b := y-a*x
    have den : x'-x≠0 := sub_ne_zero.mpr (Ne.symm h)
    have slope : a*(x'-x)=y'-y := div_mul_cancel₀ _ den
    have first : y=a*x+b := by dsimp only [b]; ring
    have second : y'=a*x'+b := by dsimp only [b]; linear_combination -slope
    refine ⟨Sum.inr (a,b),⟨first,second⟩,?_⟩
    intro l along
    rcases l with c|⟨c,d⟩
    · change x=c ∧ x'=c at along
      exact (h (along.1.trans along.2.symm)).elim
    · change y=c*x+d ∧ y'=c*x'+d at along
      have slope' : c*(x'-x)=y'-y := by rw [along.1,along.2]; ring
      have ac : c=a := mul_right_cancel₀ den (slope'.trans slope.symm)
      have bd : d=b := by dsimp only [b]; rw [along.1, ac]; ring
      exact congrArg Sum.inr (Prod.ext ac bd)

/-- Distinct line blocks share at most one label. -/
theorem common_point_unique {F : Type*} [Field F] {l m : Line F} (diff : l≠m)
    {u v : F×F} (lu : On l u) (lv : On l v) (mu : On m u) (mv : On m v) : u=v := by
  by_contra ne
  exact diff ((exists_unique_line ne).unique ⟨lu,lv⟩ ⟨mu,mv⟩)

/-- A prime affine plane has p² labels, p(p+1) lines and p labels on every line. -/
theorem prime_plane_counts (p : ℕ) [Fact p.Prime] :
    Fintype.card (ZMod p × ZMod p)=p*p ∧
    Fintype.card (Line (ZMod p))=p*(p+1) ∧
    ∀l : Line (ZMod p), Fintype.card {u : ZMod p × ZMod p // On l u}=p := by
  classical
  refine ⟨by simp,?_,?_⟩
  · simp only [Line,Fintype.card_sum,Fintype.card_prod,ZMod.card]
    ring
  · intro l
    simpa using (Fintype.card_congr (parametrize l)).symm

end DenseSidon.AffinePlane

#print axioms DenseSidon.AffinePlane.exists_unique_line
#print axioms DenseSidon.AffinePlane.common_point_unique
#print axioms DenseSidon.AffinePlane.prime_plane_counts
