import UnsplitLatticeRarity
import IrrationalGramRelations

namespace Erdos132.GramRelationDiscriminant
open Erdos132.GaussianDyadic (Site)
open Erdos132.CollinearRare (Plane)
open Erdos132.AffineGramTransfer

private theorem all_zero {p q r s : ℚ} (first : 2*p*r=0) (cross : p*s+q*r=0)
    (last : 2*q*s=0) : (p=0 ∧ q=0) ∨ (r=0 ∧ s=0) := by
  by_cases hp : p=0
  · by_cases hq : q=0
    · exact Or.inl ⟨hp,hq⟩
    · have hs := (mul_eq_zero.mp last).resolve_left (mul_ne_zero (by norm_num) hq)
      rw [hp,zero_mul,zero_add] at cross
      exact Or.inr ⟨(mul_eq_zero.mp cross).resolve_left hq,hs⟩
  · have hr := (mul_eq_zero.mp first).resolve_left (mul_ne_zero (by norm_num) hp)
    rw [hr,mul_zero,add_zero] at cross
    exact Or.inr ⟨hr,(mul_eq_zero.mp cross).resolve_left hp⟩

/-- The unique rational Gram relation obstructs a nonzero orthogonal lattice
pair exactly in the nonsquare case. This implication is the one needed by
the canonical frequency bound. -/
theorem no_pair {a b c : ℝ} (ha : a≠0)
    (rank : ¬∃ B C : ℚ, b=a*(B:ℝ) ∧ c=a*(C:ℝ))
    {u v w : ℚ} (nonzero : u≠0 ∨ v≠0 ∨ w≠0)
    (rel : a*(u:ℝ)+b*(v:ℝ)+c*(w:ℝ)=0)
    (nonsquare : ¬∃ z : ℚ, z^2=v^2-u*w) :
    ∀ x y : Site, twiceInner a b c x y=0 → x=(0,0) ∨ y=(0,0) := by
  intro x y orth
  let U : ℚ := 2*(x.1:ℚ)*y.1
  let V : ℚ := (x.1:ℚ)*y.2+(x.2:ℚ)*y.1
  let W : ℚ := 2*(x.2:ℚ)*y.2
  let e : ℚ := (x.1:ℚ)*y.2-(x.2:ℚ)*y.1
  have relation : a*(U:ℝ)+b*(V:ℝ)+c*(W:ℝ)=0 := by
    unfold U V W
    push_cast
    unfold twiceInner at orth
    linear_combination orth
  have disc : V^2-U*W=e^2 := by dsimp [U,V,W,e]; ring
  obtain ⟨t,h₁,h₂,h₃⟩ := IrrationalGramRelations.proportional ha rank nonzero rel relation
  by_cases zero : t=0
  · have first : U=0 := by rw [←h₁,zero,zero_mul]
    have cross : V=0 := by rw [←h₂,zero,zero_mul]
    have last : W=0 := by rw [←h₃,zero,zero_mul]
    rcases all_zero first cross last with hx | hy
    · exact Or.inl (Prod.ext (by exact_mod_cast hx.1) (by exact_mod_cast hx.2))
    · exact Or.inr (Prod.ext (by exact_mod_cast hy.1) (by exact_mod_cast hy.2))
  · exfalso
    apply nonsquare
    refine ⟨e/t,?_⟩
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero 2 zero)).mpr
    rw [← h₁,← h₂,← h₃] at disc
    linear_combination -disc

/-- The square case factors the relation into two genuinely transverse
rational directions. Clearing their denominators gives integer directions. -/
theorem factor_square (u v w e : ℚ) (root : e^2=v^2-u*w) (he : e≠0) :
    ∃ p q : ℚ × ℚ, ∃ k : ℚ, k≠0 ∧ p.1*q.2-p.2*q.1≠0 ∧
      2*p.1*q.1=k*u ∧ p.1*q.2+p.2*q.1=k*v ∧ 2*p.2*q.2=k*w := by
  by_cases hu : u=0
  · subst u
    have hv : v≠0 := by
      intro zero
      rw [zero,zero_pow (by decide),zero_mul,sub_zero] at root
      exact (pow_ne_zero 2 he) root
    refine ⟨(0,1),(2*v,w),2,by norm_num,?_,?_,?_,?_⟩
    · change 0*w-1*(2*v)≠0
      simp [hv]
    · change 2*0*(2*v)=2*0
      ring
    · change 0*w+1*(2*v)=2*v
      ring
    · change 2*1*w=2*w
      ring
  · refine ⟨(u,v+e),(u,v-e),2*u,mul_ne_zero (by norm_num) hu,?_,?_,?_,?_⟩
    · change u*(v-e)-(v+e)*u≠0
      rw [show u*(v-e)-(v+e)*u=(-2)*u*e by ring]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hu) he
    · rfl
    · change u*(v-e)+(v+e)*u=2*u*v
      ring
    · change 2*(v+e)*(v-e)=2*u*w
      linear_combination -2*root

/-- All distances are rare, and an extremal site has n−1 different pinned
distances, for every finite lattice realization with a nonsquare relation
discriminant. No height or minimum-distance condition is used. -/
theorem all_rare (A : Finset Plane) (site : Plane → Site) (a b c scale : ℝ)
    (positive : 0<scale) (ha : a≠0)
    (rank : ¬∃ B C : ℚ, b=a*(B:ℝ) ∧ c=a*(C:ℝ))
    (u v w : ℚ) (nonzero : u≠0 ∨ v≠0 ∨ w≠0)
    (rel : a*(u:ℝ)+b*(v:ℝ)+c*(w:ℝ)=0)
    (nonsquare : ¬∃ z : ℚ, z^2=v^2-u*w)
    (metric : ∀ x ∈ A, ∀ y ∈ A, scale*(dist x y)^2=quad a b c (diff (site x) (site y))) :
    UnsplitLatticeRarity.Full A :=
  UnsplitLatticeRarity.no_orthogonal_pair A site a b c scale positive metric
    (no_pair ha rank nonzero rel nonsquare)

end Erdos132.GramRelationDiscriminant

#print axioms Erdos132.GramRelationDiscriminant.no_pair
#print axioms Erdos132.GramRelationDiscriminant.all_rare

#print axioms Erdos132.GramRelationDiscriminant.factor_square
