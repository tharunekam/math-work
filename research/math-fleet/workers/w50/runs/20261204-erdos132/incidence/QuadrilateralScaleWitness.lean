import UniversalScaleSeparation

namespace Erdos132.QuadrilateralScaleWitness
open Erdos132.PlanarGram Erdos132.QuadraticPaletteSites Erdos132.QuadraticPalettePlane
open Erdos132.QuadraticPaletteGraph Erdos132.ConjugatePalettePlane Erdos132.PhysicalScaleSeparation
open Erdos132.HeronFrameTransport Erdos132.HeronFrameAlgebra Finset

universe uI
variable {ι : Type uI} {K : Subfield ℝ} {x : ℝ} (M : Model ι K x)

def restriction (S : Finset ι) : Model S K x where
  site i := M.site i.val
  injective := M.injective.comp Subtype.val_injective
  unit := M.unit
  unit_pos := M.unit_pos
  colour i j := M.colour i.val j.val
  symmetry i j := M.symmetry i.val j.val
  weight i j := M.weight i.val j.val
  weight_pos := fun {i j} ne => M.weight_pos (fun h => ne (Subtype.ext h))
  realized i j := M.realized i.val j.val

theorem restrict (S : Finset ι) {t : ℝ} (h : Realizes M t) : Realizes (restriction M S) t := by
  obtain ⟨k,kp,g,row⟩ := h
  exact ⟨k,kp,fun i => g i.val,fun i j => row i.val j.val⟩

private theorem anchoreq {t : ℝ} (realized : Realizes M t) (a b c i j : ι) :
    Equation (profile M t) a b c i j := by
  obtain ⟨k,hk,g,p⟩ := realized
  have q : Equation (fun u v : ι => lengthSq k (g u) (g v)) a b c i j :=
    EuclideanHeronFrame.metric_frame k hk (g a) (g b) (g c) (g i) (g j)
  simpa only [Equation,p] using q

private theorem diag (xp : 0<x) (t : ℝ) (i : ι) : profile M t i i=0 := by
  have orig := M.realized i i
  have z : lengthSq M.unit (M.site i) (M.site i)=0 := by simp [lengthSq,sqDist]
  rw [z] at orig
  cases col : M.colour i i with
  | false => simpa only [profile,col,Bool.false_eq_true,if_false] using orig.symm
  | true =>
    have prod : x*(M.weight i i:ℝ)=0 := by simpa only [col,if_true] using orig.symm
    simp only [profile,col,if_true,(mul_eq_zero.mp prod).resolve_left xp.ne',mul_zero]

/-- If an opposite-colour edge changes, some opposite-colour edge touches
the fixed nonflat anchor triangle. Three unchanged anchor ranges to each
endpoint would otherwise determine the unchanged separation of the endpoints. -/
private theorem incident {y : ℝ} (xp : 0<x) (xy : x≠y) (second : Realizes M y) {a b c u v : ι}
    (tri : Triangle M.colour false a b c) (nf : ¬Flat (M.site a) (M.site b) (M.site c))
    (uv : u≠v) (mark : M.colour u v=true) :
    ∃i q,(i=a ∨ i=b ∨ i=c) ∧ i≠q ∧ M.colour i q=true := by
  classical
  by_contra no
  obtain ⟨ab,_,_,rab,rac,rbc⟩ := tri
  have frozen (i : ι) (hi : i=a ∨ i=b ∨ i=c) (j : ι) : profile M y i j=profile M x i j := by
    by_cases same : i=j
    · subst j
      rw [diag M xp,diag M xp]
    · cases col : M.colour i j with
      | false => simp [profile,col]
      | true => exact (no ⟨i,j,hi,same,col⟩).elim
  have fixed (i j : ι) (tag : M.colour i j=false) :
      lengthSq M.unit (M.site i) (M.site j)=(M.weight i j:ℝ) := by simpa [tag] using M.realized i j
  have harea := scaled_heron M.unit (M.site a) (M.site b) (M.site c)
  rw [fixed a b rab,fixed a c rac,fixed b c rbc] at harea
  have nz : Erdos132.QuadraticPaletteAlgebra.area (coords (M.site a)) (coords (M.site b))
      (coords (M.site c))≠0 := nf
  have hpos : 0<heron (profile M x a b) (profile M x a c) (profile M x b c) := by
    simp only [profile,rab,rac,rbc,Bool.false_eq_true,if_false,heron,along]
    rw [harea]
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero M.unit_pos.ne' nz))
  have dpos : 0<profile M x a b := by simpa only [profile,rab,Bool.false_eq_true,if_false] using M.weight_pos ab
  let D := 4*profile M x a b*heron (profile M x a b) (profile M x a c) (profile M x b c)
  have pos : 0<D := mul_pos (mul_pos (by norm_num) dpos) hpos
  have first := anchoreq M (original M) a b c u v
  have next := anchoreq M second a b c u v
  dsimp only [Equation] at first next
  simp only [frozen a (Or.inl rfl),frozen b (Or.inr (Or.inl rfl)),frozen c (Or.inr (Or.inr rfl))] at next
  have diff : D*(profile M y u v-profile M x u v)=0 := by
    dsimp only [D]
    linear_combination next-first
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_left pos.ne')
  simp only [profile,mark,if_true] at eq
  have prod : (y-x)*(M.weight u v:ℝ)=0 := by linear_combination eq
  exact xy (((sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (M.weight_pos uv).ne'))).symm)

private theorem within {a b c : ι} (tri : Triangle M.colour false a b c) {i j : ι}
    (ii : i=a ∨ i=b ∨ i=c) (jj : j=a ∨ j=b ∨ j=c) (ij : i≠j) : M.colour i j=false := by
  obtain ⟨_,_,_,ab,ac,bc⟩ := tri
  rcases ii with (rfl|rfl|rfl) <;> rcases jj with (rfl|rfl|rfl) <;>
    first | exact (ij rfl).elim | exact ab | exact ac | exact bc |
      exact (M.symmetry _ _).trans ab | exact (M.symmetry _ _).trans ac | exact (M.symmetry _ _).trans bc

/-- A four-site test on a fixed-colour nonflat frame captures all possible
positive realization parameters of a template already admitting two scales. -/
theorem fixed_four {y : ℝ} (xp : 0<x) (xy : x≠y) (second : Realizes M y) {a b c u v : ι}
    (tri : Triangle M.colour false a b c) (nf : ¬Flat (M.site a) (M.site b) (M.site c))
    (uv : u≠v) (mark : M.colour u v=true) :
    ∃S : Finset ι,S.card=4 ∧ ∀t : ℝ,Realizes (restriction M S) t→t=x ∨ t=y := by
  classical
  obtain ⟨i,q,hit,iq,tag⟩ := incident M xp xy second tri nf uv mark
  have away : ¬(q=a ∨ q=b ∨ q=c) := by
    intro inside
    have bad := within M tri hit inside iq
    rw [bad] at tag
    contradiction
  have qa : q≠a := fun h => away (Or.inl h)
  have qb : q≠b := fun h => away (Or.inr (Or.inl h))
  have qc : q≠c := fun h => away (Or.inr (Or.inr h))
  obtain ⟨ab,ac,bc,rab,rac,rbc⟩ := tri
  let S : Finset ι := {q,a,b,c}
  let A : S := ⟨a,by simp [S]⟩
  let B : S := ⟨b,by simp [S]⟩
  let C : S := ⟨c,by simp [S]⟩
  let Q : S := ⟨q,by simp [S]⟩
  let I : S := ⟨i,by rcases hit with h|h|h <;> simp [S,h]⟩
  have t0 : Triangle (restriction M S).colour false A B C :=
    ⟨fun eq => ab (congrArg Subtype.val eq),fun eq => ac (congrArg Subtype.val eq),
      fun eq => bc (congrArg Subtype.val eq),rab,rac,rbc⟩
  refine ⟨S,by simp [S,qa,qb,qc,ab,ac,bc],?_⟩
  intro t realT
  exact fixed_frame (restriction M S) t0 nf (show I≠Q from fun eq => iq (congrArg Subtype.val eq))
    tag xy (original _) (restrict M S second) realT

/-- With six sites, two actual positive realizations, and both colours in use,
one four-site restriction already has exactly the global positive scale set. -/
theorem exact_four {y : ℝ} (xp : 0<x) (yp : 0<y) (xy : x≠y) (second : Realizes M y)
    (both : ∀r,∃i j,i≠j ∧ M.colour i j≠r) (six : Fin 6→ι) (inj : Function.Injective six) :
    ∃S : Finset ι,S.card=4 ∧ ∀t : ℝ,0<t→(Realizes (restriction M S) t ↔ Realizes M t) := by
  obtain ⟨r,a,b,c,tri,nf⟩ := UniversalScaleSeparation.nonflat M xp yp xy second both six inj
  obtain ⟨u,v,uv,other⟩ := both r
  have finish {S : Finset ι} (size : S.card=4) (roots : ∀t : ℝ,0<t→Realizes (restriction M S) t→t=x ∨ t=y) :
      ∃T : Finset ι,T.card=4 ∧ ∀t : ℝ,0<t→(Realizes (restriction M T) t ↔ Realizes M t) := by
    refine ⟨S,size,fun t tp => ⟨?_,restrict M S⟩⟩
    intro localR
    rcases roots t tp localR with rfl|rfl
    · exact original M
    · exact second
  cases r with
  | false =>
    have tag : M.colour u v=true := by cases col : M.colour u v <;> simp_all
    obtain ⟨S,size,capture⟩ := fixed_four M xp xy second tri nf uv tag
    exact finish size (fun t _ => capture t)
  | true =>
    obtain ⟨ab,ac,bc,rab,rac,rbc⟩ := tri
    have fixed : Triangle (M.swap xp).colour false a b c :=
      ⟨ab,ac,bc,by simp [Model.swap,rab],by simp [Model.swap,rac],by simp [Model.swap,rbc]⟩
    have tag : (M.swap xp).colour u v=true := by cases col : M.colour u v <;> simp_all [Model.swap]
    obtain ⟨S,size,capture⟩ := fixed_four (M.swap xp) (inv_pos.mpr xp)
      (fun h => xy (inv_inj.mp h)) (swapped M xp yp second) fixed nf uv tag
    apply finish size
    intro t tp realT
    have reverse : Realizes (restriction (M.swap xp) S) t⁻¹ := swapped (restriction M S) xp tp realT
    exact (capture t⁻¹ reverse).imp inv_inj.mp inv_inj.mp

end Erdos132.QuadrilateralScaleWitness
#print axioms Erdos132.QuadrilateralScaleWitness.restrict
#print axioms Erdos132.QuadrilateralScaleWitness.fixed_four
#print axioms Erdos132.QuadrilateralScaleWitness.exact_four
