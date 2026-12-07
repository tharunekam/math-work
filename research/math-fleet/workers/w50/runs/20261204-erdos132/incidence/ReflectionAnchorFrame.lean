import ReflectionAnchoredRare
import RareIsometry

namespace Erdos132.ReflectionAnchorFrame
open Erdos132.PlanarGram Finset OMA.S_erdos_132
open scoped Classical

private theorem ext2 {p q : Plane} (a : p 0=q 0) (b : p 1=q 1) : p=q := by
  ext i
  fin_cases i
  · exact a
  · exact b

private def fore (a : Plane) (u v : ℝ) (p : Plane) : Plane :=
  !₂[u*(p 0-a 0)+v*(p 1-a 1),-v*(p 0-a 0)+u*(p 1-a 1)]

private def back (a : Plane) (u v : ℝ) (z : Plane) : Plane :=
  !₂[a 0+u*z 0-v*z 1,a 1+v*z 0+u*z 1]

private noncomputable def frame (a : Plane) (u v : ℝ) (unit : u^2+v^2=1) : Plane ≃ᵢ Plane where
  toFun := fore a u v
  invFun := back a u v
  left_inv := by
    intro p
    apply ext2
    · change a 0+u*(u*(p 0-a 0)+v*(p 1-a 1))-v*(-v*(p 0-a 0)+u*(p 1-a 1))=p 0
      linear_combination (p 0-a 0)*unit
    · change a 1+v*(u*(p 0-a 0)+v*(p 1-a 1))+u*(-v*(p 0-a 0)+u*(p 1-a 1))=p 1
      linear_combination (p 1-a 1)*unit
  right_inv := by
    intro z
    apply ext2
    · change u*((a 0+u*z 0-v*z 1)-a 0)+v*((a 1+v*z 0+u*z 1)-a 1)=z 0
      linear_combination z 0*unit
    · change -v*((a 0+u*z 0-v*z 1)-a 0)+u*((a 1+v*z 0+u*z 1)-a 1)=z 1
      linear_combination z 1*unit
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro p q
    have sq : sqDist (fore a u v p) (fore a u v q)=sqDist p q := by
      rw [sqDist_coords,sqDist_coords]
      change ((u*(p 0-a 0)+v*(p 1-a 1))-(u*(q 0-a 0)+v*(q 1-a 1)))^2+
        ((-v*(p 0-a 0)+u*(p 1-a 1))-(-v*(q 0-a 0)+u*(q 1-a 1)))^2=
        (p 0-q 0)^2+(p 1-q 1)^2
      linear_combination ((p 0-q 0)^2+(p 1-q 1)^2)*unit
    simpa only [sqDist,Real.sqrt_sq dist_nonneg] using congrArg Real.sqrt sq

/-- A common horizontal frame for any ordered pair of genuinely distinct sites.
It preserves physical lengths exactly, including their scale. -/
theorem normalize {a b : Plane} (different : a≠b) :
    ∃ F : Plane ≃ᵢ Plane, F a=0 ∧ F b=(!₂[dist a b,0] : Plane) := by
  let r := dist a b
  let x := b 0-a 0
  let y := b 1-a 1
  have nz : r≠0 := dist_ne_zero.mpr different
  have norm : x^2+y^2=r^2 := by
    have h := sqDist_coords a b
    change (b 0-a 0)^2+(b 1-a 1)^2=dist a b^2
    change dist a b^2=(a 0-b 0)^2+(a 1-b 1)^2 at h
    linear_combination -h
  have unit : (x/r)^2+(y/r)^2=1 := by
    field_simp [nz]
    nlinarith only [norm]
  refine ⟨frame a (x/r) (y/r) unit,?_,?_⟩
  · apply ext2
    · change (x/r)*(a 0-a 0)+(y/r)*(a 1-a 1)=0
      ring
    · change -(y/r)*(a 0-a 0)+(x/r)*(a 1-a 1)=0
      ring
  · apply ext2
    · change (x/r)*x+(y/r)*y=r
      field_simp [nz]
      nlinarith only [norm]
    · change -(y/r)*x+(x/r)*y=0
      ring

private theorem sq_map (F : Plane ≃ᵢ Plane) (x y : Plane) :
    sqDist (F x) (F y)=sqDist x y := by simp only [sqDist,F.dist_eq]

/-- A coordinate-free version with any two frozen anchor sites, which can
move between the original and the comparison realization. -/
theorem quarter (A : Finset Plane) (f : Plane→Plane) (M : Finset ℝ) {a b : Plane} (h : ℝ)
    (hn : 2≤A.card) (hb : b∈A) (ab : a≠b)
    (ua : ∀ x∈A, sqDist (f a) (f x)=sqDist a x)
    (ub : ∀ x∈A, sqDist (f b) (f x)=sqDist b x)
    (hp : 0<h) (h1 : h≠1) (nonempty : M.Nonempty)
    (realized : ∀ d∈M, ∃e∈A.offDiag, dist e.1 e.2=d)
    (measured : ∀ e∈A.offDiag, sqDist (f e.1) (f e.2)=
      if dist e.1 e.2∈M then h*sqDist e.1 e.2 else sqDist e.1 e.2) :
    A.card≤4*(rareDistances A).card+2 := by
  classical
  have same : dist (f a) (f b)=dist a b := by
    simpa only [sqDist,Real.sqrt_sq dist_nonneg] using congrArg Real.sqrt (ua b hb)
  have fn : f a≠f b := by
    apply dist_ne_zero.mp
    rw [same]
    exact dist_ne_zero.mpr ab
  obtain ⟨F,fa,fb⟩ := normalize ab
  obtain ⟨G,ga,gb⟩ := normalize fn
  rw [same] at gb
  let T := A.map F.toEquiv.toEmbedding
  let g := fun x : Plane => G (f (F.symm x))
  have eqg (x : Plane) : g (F x)=G (f x) := by simp [g]
  have join_a : F a=G (f a) := fa.trans ga.symm
  have join_b : F b=G (f b) := fb.trans gb.symm
  have lift (x : Plane) (hx : x∈T) : ∃p∈A, F p=x := by
    obtain ⟨p,hp,e⟩ := Finset.mem_map.mp hx
    exact ⟨p,hp,e⟩
  have cast_mem {p : Plane} (hp : p∈A) : F p∈T := Finset.mem_map.mpr ⟨p,hp,rfl⟩
  have result := ReflectionAnchoredRare.quarter T g M (F a) (F b) h
    (by simpa [T] using hn) (by rw [fa] <;> rfl) (by rw [fb] <;> rfl)
    (by rw [fa,fb]; change (0:ℝ)≠dist a b; exact (dist_ne_zero.mpr ab).symm)
    (by intro x hx; obtain ⟨p,hp,rfl⟩ := lift x hx
        calc
          sqDist (F a) (g (F p)) = sqDist (G (f a)) (G (f p)) := by rw [join_a,eqg]
          _ = sqDist (f a) (f p) := sq_map G _ _
          _ = sqDist a p := ua p hp
          _ = sqDist (F a) (F p) := (sq_map F _ _).symm)
    (by intro x hx; obtain ⟨p,hp,rfl⟩ := lift x hx
        calc
          sqDist (F b) (g (F p)) = sqDist (G (f b)) (G (f p)) := by rw [join_b,eqg]
          _ = sqDist (f b) (f p) := sq_map G _ _
          _ = sqDist b p := ub p hp
          _ = sqDist (F b) (F p) := (sq_map F _ _).symm)
    hp h1 nonempty
    (by
      intro d hd
      obtain ⟨⟨u,v⟩,he,eq⟩ := realized d hd
      obtain ⟨hu,hv,ne⟩ := mem_offDiag.mp he
      exact ⟨(F u,F v),mem_offDiag.mpr ⟨cast_mem hu,cast_mem hv,F.injective.ne ne⟩,
        (F.dist_eq u v).trans eq⟩)
    (by
      rintro ⟨x,y⟩ he
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp he
      obtain ⟨u,hu,rfl⟩ := lift x hx
      obtain ⟨v,hv,rfl⟩ := lift y hy
      have un : u≠v := fun eq => ne (congrArg F eq)
      have ed := measured (u,v) (mem_offDiag.mpr ⟨hu,hv,un⟩)
      change sqDist (g (F u)) (g (F v))=(if dist (F u) (F v)∈M then _ else _)
      simpa only [eqg,sq_map,F.dist_eq] using ed)
  simpa only [T,Finset.card_map,RareIsometry.rareDistances_map] using result

end Erdos132.ReflectionAnchorFrame
#print axioms Erdos132.ReflectionAnchorFrame.normalize
#print axioms Erdos132.ReflectionAnchorFrame.quarter
