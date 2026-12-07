import Mathlib

namespace Erdos132.CrossAnchorNormalization
open Finset
open scoped Classical

def z {H : Subgroup ℂˣ} (u : H) : ℂ := ((u:ℂˣ):ℂ)
@[simp] theorem z_mul {H : Subgroup ℂˣ} (u v : H) : z (u*v)=z u*z v := rfl
@[simp] theorem z_inv {H : Subgroup ℂˣ} (u : H) : z u⁻¹=(z u)⁻¹ := by
  change (((u:ℂˣ)⁻¹:ℂˣ):ℂ) = ((u:ℂˣ):ℂ)⁻¹
  simp
@[simp] theorem z_one {H : Subgroup ℂˣ} : z (1:H)=1 := rfl

def Internal (H : Subgroup ℂˣ) (d : ℝ) : Prop :=
  ∃u : H,u≠1 ∧ d=dist 1 (z u)
def Cross (H : Subgroup ℂˣ) (a : ℂˣ) (d : ℝ) : Prop :=
  ∃u : H,d=dist 1 ((a:ℂ)*z u)
def Available (H : Subgroup ℂˣ) (a : ℂˣ) (d : ℝ) : Prop := Internal H d ∨ Cross H a d

theorem choose_cross (H : Subgroup ℂˣ) [Fintype H] (a : ℂˣ) (p : ℂ)
    (all : ∀u:H,Available H a (dist p (z u)))
    (few : (univ.filter (fun u:H=>Internal H (dist p (z u)))).card<Fintype.card H) :
    ∃v b : H,dist p (z v)=dist 1 ((a:ℂ)*z b) := by
  classical
  by_contra! absent
  have full : univ.filter (fun u:H=>Internal H (dist p (z u)))=univ := by
    ext u
    simp only [mem_filter,mem_univ,true_and,iff_true]
    rcases all u with old|cross
    · exact old
    · obtain ⟨b,eq⟩:=cross
      exact False.elim (absent u b eq)
  rw [full,card_univ] at few
  omega

theorem palette_rebase {H : Subgroup ℂˣ} (a : ℂˣ) (b : H) {d : ℝ}
    (old : Available H a d) : Available H (a*(b:ℂˣ)) d := by
  rcases old with h|h
  · exact Or.inl h
  · obtain ⟨u,hu⟩:=h
    apply Or.inr
    refine ⟨b⁻¹*u,?_⟩
    rw [hu,Units.val_mul,z_mul,z_inv]
    congr 1
    have bz : z b≠0 := (b:ℂˣ).ne_zero
    change (a:ℂ)*z u=((a:ℂ)*z b)*((z b)⁻¹*z u)
    field_simp [bz]

/-- A cross-labeled observer incidence can be moved to the marked site 1
and the first cross label simultaneously, without changing either polygon
or the genuine full availability hypotheses. -/
theorem normalize (H : Subgroup ℂˣ) (unit : ∀u:H,‖z u‖=1) (a : ℂˣ) (p : ℂ)
    (offphase : a^2∉H)
    (observed : ∀u:H,Available H a (dist p (z u)) ∧ Available H a (dist p ((a:ℂ)*z u)))
    (v b : H) (first : dist p (z v)=dist 1 ((a:ℂ)*z b)) :
    ∃(q : ℂ) (c : ℂˣ), ‖q‖=‖p‖ ∧ ‖(c:ℂ)‖=‖(a:ℂ)‖ ∧ c^2∉H ∧
      dist q 1=dist 1 (c:ℂ) ∧
      ∀u:H,Available H c (dist q (z u)) ∧ Available H c (dist q ((c:ℂ)*z u)) := by
  let q:=p/z v
  let c:=a*(b:ℂˣ)
  have nz : z v≠0 := (v:ℂˣ).ne_zero
  have iso (x : ℂ) : dist q x=dist p (x*z v) := by
    rw [Complex.dist_eq,Complex.dist_eq]
    have scaling : (q-x)*z v=p-x*z v := by dsimp [q];field_simp [nz]
    rw [←scaling,norm_mul,unit,mul_one]
  refine ⟨q,c,?_,?_,?_,?_,?_⟩
  · change ‖p/z v‖=‖p‖
    rw [norm_div,unit,div_one]
  · change ‖(a:ℂ)*z b‖=‖(a:ℂ)‖
    rw [norm_mul,unit,mul_one]
  · intro bad
    apply offphase
    have back:=H.mul_mem bad (H.inv_mem (H.pow_mem b.property 2))
    simpa [c,mul_pow,mul_assoc] using back
  · rw [iso,one_mul]
    exact first
  · intro u
    constructor
    · rw [iso,←z_mul]
      exact palette_rebase a b (observed (u*v)).1
    · rw [iso]
      have val : (c:ℂ)*z u*z v=(a:ℂ)*z (b*u*v) := by
        change ((a:ℂ)*z b)*z u*z v=(a:ℂ)*z (b*u*v)
        simp [mul_assoc]
      rw [val]
      exact palette_rebase a b (observed (b*u*v)).2

/-- The first two normalized squared-distance moments of the regular polygon
and a noncentral observer are already incompatible with two of every old chord. -/
theorem even_moments_incompatible (m u : ℝ) (pos : 0<m)
    (first : m*(1+u)=2*m+4) (second : m*((1+u)^2+2*u)=6*m+16) : False := by
  have ne : m≠0 := ne_of_gt pos
  have val : u=(m+4)/m := (eq_div_iff ne).2 (by linarith)
  rw [val] at second
  field_simp [ne] at second
  nlinarith [sq_nonneg m]

end Erdos132.CrossAnchorNormalization
#print axioms Erdos132.CrossAnchorNormalization.choose_cross
#print axioms Erdos132.CrossAnchorNormalization.palette_rebase
#print axioms Erdos132.CrossAnchorNormalization.normalize
#print axioms Erdos132.CrossAnchorNormalization.even_moments_incompatible
