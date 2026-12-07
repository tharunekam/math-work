import ResidualAdmission

namespace Erdos132.ResidualResidues

open Polynomial
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ScaledTrilateration
open Erdos132.ResidualScreen (Triple)

def observes (P : ℕ → Plane) (p : Plane) (λ₀ : ℝ) (hue : ℕ→ℝ) (s : Triple) :
    Option Triple → Prop
  | none=>sqDist p (P s.1)=sqDist p (P s.2.1) ∧ sqDist p (P s.1)=sqDist p (P s.2.2)
  | some q=>hue q.1=λ₀*sqDist p (P s.1) ∧ hue q.2.1=λ₀*sqDist p (P s.2.1) ∧
      hue q.2.2=λ₀*sqDist p (P s.2.2)

theorem observed_deltas (P : ℕ→Plane) (p : Plane) (L : ℝ) (hue : ℕ→ℝ) (s : Triple)
    (k : Option Triple) (hk : observes P p L hue s k) :
    deltas hue k=(L*(sqDist p (P s.1)-sqDist p (P s.2.1)),
      L*(sqDist p (P s.1)-sqDist p (P s.2.2))) := by
  cases k with
  | none =>
    obtain ⟨h₁,h₂⟩ := hk
    simp only [deltas,←h₁,←h₂,sub_self,mul_zero]
  | some r =>
    obtain ⟨a,b,c⟩ := hk
    simp only [deltas,a,b,c,mul_sub]

theorem area_hom (L a b c : ℝ) : areaFactor (L*a) (L*b) (L*c)=L^2*areaFactor a b c := by
  unfold areaFactor
  ring

theorem norm_hom (L a b c u v : ℝ) :
    normNumerator (L*a) (L*b) (L*c) (L*u) (L*v)=L^3*normNumerator a b c u v := by
  unfold normNumerator
  ring

theorem spoke_hom (L a b c u v x y z : ℝ) :
    spokeNumerator (L*a) (L*b) (L*c) (L*u) (L*v) (L*x) (L*y) (L*z)=L^3*spokeNumerator a b c u v x y z := by
  unfold spokeNumerator normNumerator areaFactor
  ring

theorem physical_inputs (P : ℕ→Plane) (p : Plane) (L : ℝ) (s : Triple)
    (i : s.1<10) (j : s.2.1<10) (h : s.2.2<10) (k : Option Triple) (old : List ℕ)
    (E : Polynomial ℚ →+* ℝ) (hue : ℕ→Polynomial ℤ) (v : ℕ→ℕ→Polynomial ℤ)
    (radius : observes P p L (fun x=>E ((hue x).map (algebraMap ℤ ℚ))) s k)
    (measured : ∀ a<10, ∀ b<10,E ((v a b).map (algebraMap ℤ ℚ))=L*sqDist (P a) (P b))
    (T : Finset ℝ) (included : ∀ x∈old,∃ d∈T,E ((hue x).map (algebraMap ℤ ℚ))=L*d)
    (spokes : ∀ w<10,sqDist p (P w)∈T) :
    pinEquation E hue v s k ∧ ∃ scale : ℝ, ∀ x∈terms hue v old s k,
      ∃ d∈T,E (x.map (algebraMap ℤ ℚ))=scale*d := by
  let φ : Polynomial ℤ →+* ℝ := E.comp (Polynomial.mapRingHom (algebraMap ℤ ℚ))
  let a:=P s.1
  let b:=P s.2.1
  let c:=P s.2.2
  let H:=areaFactor (sqDist a b) (sqDist a c) (sqDist b c)
  have sides (n m : ℕ) (hn : n<10) (hm : m<10) : φ (v n m)=L*sqDist (P n) (P m) := measured n hn m hm
  have area_eval : φ (area v s)=L^2*H := by
    change φ (areaFactor _ _ _)=_
    rw [map_area,sides _ _ i j,sides _ _ i h,sides _ _ j h,area_hom]
  have radii : observes P p L (fun x=>φ (hue x)) s k := radius
  have diff:=observed_deltas P p L (fun x=>φ (hue x)) s k radii
  have map_diff : (φ (deltas hue k).1,φ (deltas hue k).2)=
      deltas (fun x=>φ (hue x)) k := by cases k <;> simp [deltas]
  have xu:=congrArg Prod.fst (map_diff.trans diff)
  have yv:=congrArg Prod.snd (map_diff.trans diff)
  have first_eval : φ (first hue v s k)=L^3*(H*sqDist p a) := by
    unfold first
    rw [map_norm,sides _ _ i j,sides _ _ i h,sides _ _ j h,xu,yv,norm_hom]
    rw [←three_measured]
  have sample_eval (w : ℕ) (hw : w<10) : φ (sample hue v s k w)=L^3*(H*sqDist p (P w)) := by
    unfold sample
    rw [map_spoke,sides _ _ i j,sides _ _ i h,sides _ _ j h,xu,yv,
      sides _ _ i hw,sides _ _ j hw,sides _ _ h hw,spoke_hom,←scaled_spoke]
  constructor
  · cases k with
    | none => trivial
    | some t =>
      obtain ⟨r,_,_⟩ := radii
      change φ (first hue v s (some t))=φ (area v s*hue t.1)
      rw [first_eval,map_mul,area_eval,r]
      change L^3*(H*sqDist p a)=L^2*H*(L*sqDist p a)
      ring
  · refine ⟨L^3*H,?_⟩
    intro x hx
    change x∈old.map _ ++ (List.range 10).map _ at hx
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨m,hm,rfl⟩:=List.mem_map.mp hx
      obtain ⟨d,hd,eq⟩:=included m hm
      refine ⟨d,hd,?_⟩
      change φ (area v s*hue m)=_
      change φ (hue m)=L*d at eq
      rw [map_mul,area_eval,eq]
      ring
    · obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      have lt:=List.mem_range.mp hw
      refine ⟨sqDist p (P w),spokes w lt,?_⟩
      change φ (sample hue v s k w)=_
      rw [sample_eval w lt]
      ring

#print axioms observed_deltas
#print axioms physical_inputs

end Erdos132.ResidualResidues
