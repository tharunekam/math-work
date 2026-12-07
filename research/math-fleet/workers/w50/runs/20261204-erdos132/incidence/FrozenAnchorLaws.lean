import ReflectionAnchorFrame

namespace Erdos132.FrozenAnchorLaws
open Erdos132.PlanarGram
open Erdos132.ReflectionStarRare (flip)
open scoped Classical

def TriangleFree {ι : Type*} (E : ι→ι→Prop) : Prop :=
  ∀a b c,E a b → E b c → E a c → False
def Rectangle {ι : Type*} (E : ι→ι→Prop) : Prop :=
  ∀a b c d,E a b → E c d → (E a c ∧ E b d) ∨ (E a d ∧ E b c)

private theorem both (x y : Plane) : sqDist (flip x) (flip y)=sqDist x y := by
  rw [sqDist_coords,sqDist_coords]
  change (x 0-y 0)^2+(-x 1-(-y 1))^2=(x 0-y 0)^2+(x 1-y 1)^2
  ring

private theorem right (x y : Plane) : sqDist x (flip y)-sqDist x y=4*x 1*y 1 := by
  rw [sqDist_coords,sqDist_coords]
  change (x 0-y 0)^2+(x 1-(-y 1))^2-((x 0-y 0)^2+(x 1-y 1)^2)=_
  ring

private theorem changed {a b u v : ℝ} (difference : a-b=4*u*v) :
    a≠b ↔ u≠0 ∧ v≠0 := by
  constructor
  · intro ne
    constructor
    · intro zero
      rw [zero] at difference
      exact ne (by linarith only [difference])
    · intro zero
      rw [zero] at difference
      exact ne (by linarith only [difference])
  · rintro ⟨pu,pv⟩ equal
    rw [equal,sub_self] at difference
    exact mul_ne_zero (mul_ne_zero (by norm_num) pu) pv difference.symm

theorem sign_laws {ι : Type*} (X Y : ι→Plane) (E : ι→ι→Prop)
    (sites : ∀i,Y i=X i ∨ Y i=flip (X i))
    (actual : ∀i j,E i j ↔ sqDist (Y i) (Y j)≠sqDist (X i) (X j)) :
    TriangleFree E ∧ Rectangle E := by
  classical
  let fixed := fun i => decide (Y i=X i)
  have parts (i j : ι) : E i j ↔ (X i) 1≠0 ∧ (X j) 1≠0 ∧ fixed i≠fixed j := by
    rw [actual]
    by_cases pi : Y i=X i <;> by_cases pj : Y j=X j
    · simp [fixed,pi,pj]
    · have fi : fixed i=true := by simp [fixed,pi]
      have fj : fixed j=false := by simp [fixed,pj]
      have move := (sites j).resolve_left pj
      simpa [fi,fj,pi,move] using changed (right (X i) (X j))
    · have fi : fixed i=false := by simp [fixed,pi]
      have fj : fixed j=true := by simp [fixed,pj]
      have move := (sites i).resolve_left pi
      simpa [fi,fj,pj,move] using changed (ReflectionStarRare.difference (X i) (X j))
    · have fi : fixed i=false := by simp [fixed,pi]
      have fj : fixed j=false := by simp [fixed,pj]
      have mi := (sites i).resolve_left pi
      have mj := (sites j).resolve_left pj
      simp [fi,fj,mi,mj,both]
  constructor
  · intro a b c ab bc ac
    obtain ⟨_,_,h₁⟩ := (parts a b).mp ab
    obtain ⟨_,_,h₂⟩ := (parts b c).mp bc
    obtain ⟨_,_,h₃⟩ := (parts a c).mp ac
    cases ha : fixed a <;> cases hb : fixed b <;> cases hc : fixed c <;> simp_all
  · intro a b c d ab cd
    obtain ⟨ap,bp,ab'⟩ := (parts a b).mp ab
    obtain ⟨cp,dp,cd'⟩ := (parts c d).mp cd
    have bits : (fixed a≠fixed c ∧ fixed b≠fixed d) ∨ (fixed a≠fixed d ∧ fixed b≠fixed c) := by
      cases ha : fixed a <;> cases hb : fixed b <;> cases hc : fixed c <;>
        cases hd : fixed d <;> simp_all
    rcases bits with ⟨ac,bd⟩|⟨ad,bc⟩
    · exact Or.inl ⟨(parts a c).mpr ⟨ap,cp,ac⟩,(parts b d).mpr ⟨bp,dp,bd⟩⟩
    · exact Or.inr ⟨(parts a d).mpr ⟨ap,dp,ad⟩,(parts b c).mpr ⟨bp,cp,bc⟩⟩

/-- The two originally frozen anchors need not be members of the common
neighbour set. Every pair in that set has a changed square exactly when its
two off-axis signs are different. In particular the induced changed graph
has neither a triangle nor a pair of edges violating the rectangle law. -/
theorem coordinate_free {ι : Type*} (X Y : ι→Plane) (E : ι→ι→Prop) (a b a' b' : Plane)
    (different : a≠b) (base : sqDist a' b'=sqDist a b)
    (left : ∀i,sqDist a' (Y i)=sqDist a (X i)) (right : ∀i,sqDist b' (Y i)=sqDist b (X i))
    (actual : ∀i j,E i j ↔ sqDist (Y i) (Y j)≠sqDist (X i) (X j)) :
    TriangleFree E ∧ Rectangle E := by
  have d : dist a' b'=dist a b := by
    simpa only [sqDist,Real.sqrt_sq dist_nonneg] using congrArg Real.sqrt base
  have ne : a'≠b' := dist_ne_zero.mp (d.symm ▸ dist_ne_zero.mpr different)
  obtain ⟨F,f₀,f₁⟩ := ReflectionAnchorFrame.normalize different
  obtain ⟨G,g₀,g₁⟩ := ReflectionAnchorFrame.normalize ne
  rw [d] at g₁
  have aeq := f₀.trans g₀.symm
  have beq := f₁.trans g₁.symm
  have sm (T : Plane ≃ᵢ Plane) (u v : Plane) : sqDist (T u) (T v)=sqDist u v := by
    simp only [sqDist,T.dist_eq]
  apply sign_laws (fun i => F (X i)) (fun i => G (Y i)) E
  · intro i
    apply ReflectionAnchoredRare.same_or_flip (u:=F a) (v:=F b)
    · rw [f₀] <;> rfl
    · rw [f₁] <;> rfl
    · rw [f₀,f₁]
      change (0:ℝ)≠dist a b
      exact (dist_ne_zero.mpr different).symm
    · calc
        sqDist (F a) (G (Y i)) = sqDist a' (Y i) := by rw [aeq,sm]
        _ = sqDist a (X i) := left i
        _ = sqDist (F a) (F (X i)) := (sm F _ _).symm
    · calc
        sqDist (F b) (G (Y i)) = sqDist b' (Y i) := by rw [beq,sm]
        _ = sqDist b (X i) := right i
        _ = sqDist (F b) (F (X i)) := (sm F _ _).symm
  · intro i j
    simpa only [sm] using actual i j

end Erdos132.FrozenAnchorLaws
#print axioms Erdos132.FrozenAnchorLaws.sign_laws
#print axioms Erdos132.FrozenAnchorLaws.coordinate_free
