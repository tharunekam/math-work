import ThreeSpokeSampling
import ThreeSpokeProfiles

namespace Erdos132.ThreeSpokeCells
open Erdos132.PlanarGram Erdos132.ThreeSpokeProfiles

private theorem rev (x y : Plane) : sqDist x y=sqDist y x := by simp only [sqDist,dist_comm x y]

/-- The unordered three side lengths choose both the frame shape and its
apex. A triangle with three diameter edges is the only omitted case. -/
theorem identify (v : Fin 3→Plane)
    (side : ∀i j,i≠j→sqDist (v i) (v j)=1 ∨ sqDist (v i) (v j)=3)
    (short : ∃i j,i≠j ∧ sqDist (v i) (v j)=1) :
    ∃ (h : Shape) (i j k : Fin 3), ShapeAt h (v i) (v j) (v k) := by
  have a := side 0 1 (by decide)
  have b := side 0 2 (by decide)
  have c := side 1 2 (by decide)
  have eql (i j k : Fin 3) (x : sqDist (v i) (v j)=1) (y : sqDist (v i) (v k)=1)
      (z : sqDist (v j) (v k)=1) : ShapeAt .equilateral (v i) (v j) (v k) := by
    constructor <;> norm_num [Shape.r,Shape.s,Shape.third] <;> assumption
  have nar (i j k : Fin 3) (x : sqDist (v i) (v j)=1) (y : sqDist (v i) (v k)=1)
      (z : sqDist (v j) (v k)=3) : ShapeAt .narrow (v i) (v j) (v k) := by
    constructor <;> norm_num [Shape.r,Shape.s,Shape.third] <;> assumption
  have wid (i j k : Fin 3) (x : sqDist (v i) (v j)=3) (y : sqDist (v i) (v k)=3)
      (z : sqDist (v j) (v k)=1) : ShapeAt .wide (v i) (v j) (v k) := by
    constructor <;> norm_num [Shape.r,Shape.s,Shape.third] <;> assumption
  rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c
  · exact ⟨.equilateral,0,1,2,eql _ _ _ a b c⟩
  · exact ⟨.narrow,0,1,2,nar _ _ _ a b c⟩
  · exact ⟨.narrow,1,0,2,nar _ _ _ ((rev _ _).trans a) c b⟩
  · exact ⟨.wide,2,0,1,wid _ _ _ ((rev _ _).trans b) ((rev _ _).trans c) a⟩
  · exact ⟨.narrow,2,0,1,nar _ _ _ ((rev _ _).trans b) ((rev _ _).trans c) a⟩
  · exact ⟨.wide,1,0,2,wid _ _ _ ((rev _ _).trans a) c b⟩
  · exact ⟨.wide,0,1,2,wid _ _ _ a b c⟩
  · obtain ⟨i,j,ne,eq⟩ := short
    have a' := (rev (v 1) (v 0)).trans a
    have b' := (rev (v 2) (v 0)).trans b
    have c' := (rev (v 2) (v 1)).trans c
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exfalso; linarith

theorem scaled (c : ℝ) (x y : Plane) : sqDist (c • x) (c • y)=c^2*sqDist x y := by
  simp only [sqDist,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

private theorem scale_inj {c : ℝ} (cp : 0<c) : Function.Injective (fun x : Plane=>c • x) := by
  intro x y eq
  have h := congrArg (fun v : Plane=>c⁻¹ • v) eq
  simpa [smul_smul,cp.ne'] using h

/-- Normalize the chosen short three-site child and its sampled outsiders. -/
theorem sample_at (S : Finset Plane) (g : Plane→Fin 4) {c : ℝ} (pc : 0<c)
    (P : List ℝ) (d : Fin 4) (v : Fin 3→Plane) (X : Fin 6→Plane) (child : Fin 6→Fin 3)
    (vi : Function.Injective v) (xi : Function.Injective X) (sur : Function.Surjective child)
    (ve : ∀j,v j∈S ∧ g (v j)=d) (xe : ∀i,X i∈S ∧ g (X i)=d.succAbove (child i))
    (inside : ∀x∈S,∀y∈S,x≠y→g x=g y→c^2*sqDist x y=1 ∨ c^2*sqDist x y=3)
    (outside : ∀x∈S,∀y∈S,g x≠g y→c^2*sqDist x y∈P)
    (short : ∃i j,i≠j ∧ c^2*sqDist (v i) (v j)=1) :
    ∃ (h : Shape) (o u v : Plane) (X : Fin 6→Plane) (child : Fin 6→Fin 3),
      Function.Injective X ∧ Function.Surjective child ∧ ShapeAt h o u v ∧
      (∀ i,∀y∈([o,u,v]:List Plane),sqDist (X i) y∈P) ∧
      (∀i j,i≠j→child i=child j→sqDist (X i) (X j)=1 ∨ sqDist (X i) (X j)=3) ∧
      (∀i j,child i≠child j→sqDist (X i) (X j)∈P) := by
  classical
  let V i := c • v i
  have m (i) := (ve i).1
  obtain ⟨i,j,ne,sh⟩ := short
  have t : ∃i j,i≠j ∧ sqDist (V i) (V j)=1 :=
    ⟨i,j,ne,by simpa only [V,scaled] using sh⟩
  obtain ⟨h,a,b,e,shape⟩ := identify V (fun i j ne=>by
    simpa only [V,scaled] using inside _ (m i) _ (m j) (fun eq=>ne (vi eq))
      ((ve i).2.trans (ve j).2.symm)) t
  have sep (i : Fin 6) (j : Fin 3) : g (X i)≠g (v j) := by
    rw [(xe i).2,(ve j).2]
    exact Fin.succAbove_ne _ _
  have spoke (i : Fin 6) (j : Fin 3) : sqDist (c • X i) (V j)∈P := by
    simpa only [V,scaled] using outside _ (xe i).1 _ (ve j).1 (sep i j)
  refine ⟨h,V a,V b,V e,fun i=>c • X i,child,(scale_inj pc).comp xi,sur,shape,?_,?_,?_⟩
  · intro i y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    exacts [spoke i a,spoke i b,spoke i e]
  · intro i j ne eq
    have same : g (X i)=g (X j) := by rw [(xe i).2,(xe j).2,eq]
    simpa only [scaled] using inside _ (xe i).1 _ (xe j).1 (fun h=>ne (xi h)) same
  · intro i j ne
    have diff : g (X i)≠g (X j) := by
      intro eq
      exact ne (Fin.succAbove_right_injective (((xe i).2.symm.trans eq).trans (xe j).2))
    simpa only [scaled] using outside _ (xe i).1 _ (xe j).1 diff

/-- Converts a physical occupied four-child cell into a normalized
three-spoke witness, allowing the paint scale to be arbitrary. -/
theorem sample (S : Finset Plane) (g : Plane→Fin 4) {c : ℝ} (pc : 0<c)
    (many : 9≤S.card) (small : ∀k,(S.filter (fun x=>g x=k)).card≤3)
    (occ : ∀k,∃x∈S,g x=k) (P : List ℝ)
    (inside : ∀x∈S,∀y∈S,x≠y→g x=g y→c^2*sqDist x y=1 ∨ c^2*sqDist x y=3)
    (outside : ∀x∈S,∀y∈S,g x≠g y→c^2*sqDist x y∈P)
    (short : ∀(v : Fin 3→Plane), Function.Injective v→(∀j,v j∈S)→
      (∀j,g (v j)=g (v 0))→∃i j,i≠j ∧ c^2*sqDist (v i) (v j)=1) :
    ∃ (h : Shape) (o u v : Plane) (X : Fin 6→Plane) (child : Fin 6→Fin 3),
      Function.Injective X ∧ Function.Surjective child ∧ ShapeAt h o u v ∧
      (∀ i,∀y∈([o,u,v]:List Plane),sqDist (X i) y∈P) ∧
      (∀i j,i≠j→child i=child j→sqDist (X i) (X j)=1 ∨ sqDist (X i) (X j)=3) ∧
      (∀i j,child i≠child j→sqDist (X i) (X j)∈P) := by
  classical
  obtain ⟨d,v,X,child,vi,xi,sur,ve,xe⟩ := ThreeSpokeSampling.from_four S g many small occ
  exact sample_at S g pc P d v X child vi xi sur ve xe inside outside
    (short v vi (fun i=>(ve i).1) (fun i=>(ve i).2.trans (ve 0).2.symm))

#print axioms sample_at
#print axioms identify
#print axioms sample
end Erdos132.ThreeSpokeCells
