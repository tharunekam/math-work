import TriangularModels
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

namespace Erdos132.HexagramRigidity

open EuclideanGeometry
open scoped Classical
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Vertex := Fin 13

/-- The published thirteen-site centered triangular hexagram in an integral
basis with sixty-degree angle, in TriangularModels.hexagram's order. -/
def coordinate (i : Vertex) : ℤ × ℤ :=
  match i.val with
  | 0 => (-2,1)
  | 1 => (-1,-1)
  | 2 => (-1,0)
  | 3 => (-1,1)
  | 4 => (-1,2)
  | 5 => (0,-1)
  | 6 => (0,0)
  | 7 => (0,1)
  | 8 => (1,-2)
  | 9 => (1,-1)
  | 10 => (1,0)
  | 11 => (1,1)
  | _ => (2,-1)

theorem coordinate_list : (List.finRange 13).map coordinate =
    Erdos132.TriangularModels.hexagram := by decide

def squared (i j : Vertex) : ℤ := Erdos132.TriangularModels.distSq (coordinate i) (coordinate j)

noncomputable def chart (O U V : Plane) (i : Vertex) : Plane :=
  O + ((coordinate i).1 : ℝ) • U + ((coordinate i).2 : ℝ) • V

/-- The opposite apices of two unit equilateral triangles sharing their
base have vector sum equal to the sum of the base endpoints. -/
theorem opposite {A B C D : Plane} {d : ℝ} (centres : A≠B) (apices : C≠D)
    (ab : dist A B=d) (ca : dist C A=d) (cb : dist C B=d)
    (da : dist D A=d) (db : dist D B=d) : D=A+B-C := by
  let X := A+B-C
  let S : Sphere Plane := ⟨A,d⟩
  let T : Sphere Plane := ⟨B,d⟩
  have distinct : S ≠ T := fun eq => centres (congrArg Sphere.center eq)
  have xa : dist X A=d := calc
    dist X A = dist B C := by
      simp only [dist_eq_norm]
      exact congrArg (fun p : Plane => ‖p‖) (show X-A=B-C by dsimp [X]; abel)
    _ = d := (dist_comm B C).trans cb
  have xb : dist X B=d := calc
    dist X B = dist A C := by
      simp only [dist_eq_norm]
      exact congrArg (fun p : Plane => ‖p‖) (show X-B=A-C by dsimp [X]; abel)
    _ = d := (dist_comm A C).trans ca
  have possible : X=C ∨ X=D :=
    eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (by simp [Plane]) distinct apices
      (show C∈S from ca) (show D∈S from da) (show X∈S from xa)
      (show C∈T from cb) (show D∈T from db) (show X∈T from xb)
  have other : X≠C := by
    intro midpoint
    have double : B-A = (2:ℝ) • (C-A) := calc
      B-A = (X-A)+(C-A) := by dsimp [X]; abel
      _ = (C-A)+(C-A) := by rw [midpoint]
      _ = (2:ℝ) • (C-A) := (two_smul ℝ (C-A)).symm
    have eq := congrArg (fun p : Plane => ‖p‖) double
    have ba : ‖B-A‖=d := by simpa only [dist_eq_norm] using (dist_comm B A).trans ab
    have ac : ‖C-A‖=d := by simpa only [dist_eq_norm] using ca
    change ‖B-A‖ = ‖(2:ℝ) • (C-A)‖ at eq
    rw [ba,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),ac] at eq
    have positive := (dist_pos.mpr centres).trans_eq ab
    linarith
  exact (possible.resolve_left other).symm

private theorem chart_step (O U V : Plane) {a b c d : Vertex}
    (xx : (coordinate d).1 = (coordinate a).1+(coordinate b).1-(coordinate c).1)
    (yy : (coordinate d).2 = (coordinate a).2+(coordinate b).2-(coordinate c).2) :
    chart O U V a+chart O U V b-chart O U V c=chart O U V d := by
  unfold chart
  rw [xx,yy]
  push_cast
  simp only [add_smul,sub_smul]
  abel

/-- The 24 unit edges alone determine every site affinely from the centre
and two adjacent unit neighbours. Only injectivity and those 24 measurements
are required. -/
theorem anchored (f : Vertex ↪ Plane) {d : ℝ}
    (unit : ∀ i j, squared i j=1 → dist (f i) (f j)=d) :
    ∀ i, f i=chart (f 6) (f 10-f 6) (f 7-f 6) i := by
  let O := f 6
  let U := f 10-f 6
  let V := f 7-f 6
  have step (a b c x : Vertex) (ab : a≠b) (cx : c≠x)
      (ab1 : squared a b=1) (ca1 : squared c a=1) (cb1 : squared c b=1)
      (xa1 : squared x a=1) (xb1 : squared x b=1)
      (ha : f a=chart O U V a) (hb : f b=chart O U V b) (hc : f c=chart O U V c)
      (xx : (coordinate x).1 = (coordinate a).1+(coordinate b).1-(coordinate c).1)
      (yy : (coordinate x).2 = (coordinate a).2+(coordinate b).2-(coordinate c).2) :
      f x=chart O U V x := calc
    f x = f a+f b-f c := opposite (fun eq => ab (f.injective eq)) (fun eq => cx (f.injective eq))
      (unit _ _ ab1) (unit _ _ ca1) (unit _ _ cb1) (unit _ _ xa1) (unit _ _ xb1)
    _ = chart O U V a+chart O U V b-chart O U V c :=
      congrArg₂ (fun p q : Plane => p-q) (congrArg₂ (fun p q : Plane => p+q) ha hb) hc
    _ = chart O U V x := chart_step O U V xx yy
  have site6 : f 6=chart O U V 6 := by norm_num [chart,coordinate,O,U,V]
  have site10 : f 10=chart O U V 10 := by norm_num [chart,coordinate,O,U,V] <;> abel
  have site7 : f 7=chart O U V 7 := by norm_num [chart,coordinate,O,U,V] <;> abel
  have site3 : f 3=chart O U V 3 :=
    step 6 7 10 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) site6 site7 site10 (by decide) (by decide)
  have site2 : f 2=chart O U V 2 :=
    step 3 6 7 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) site3 site6 site7 (by decide) (by decide)
  have site0 : f 0=chart O U V 0 :=
    step 2 3 6 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) site2 site3 site6 (by decide) (by decide)
  have site4 : f 4=chart O U V 4 :=
    step 3 7 6 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) site3 site7 site6 (by decide) (by decide)
  have site5 : f 5=chart O U V 5 :=
    step 2 6 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) site2 site6 site3 (by decide) (by decide)
  have site1 : f 1=chart O U V 1 :=
    step 2 5 6 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) site2 site5 site6 (by decide) (by decide)
  have site9 : f 9=chart O U V 9 :=
    step 6 10 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) site6 site10 site7 (by decide) (by decide)
  have site8 : f 8=chart O U V 8 :=
    step 5 9 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) site5 site9 site6 (by decide) (by decide)
  have site11 : f 11=chart O U V 11 :=
    step 7 10 6 11 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) site7 site10 site6 (by decide) (by decide)
  have site12 : f 12=chart O U V 12 :=
    step 9 10 6 12 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) site9 site10 site6 (by decide) (by decide)
  intro i
  change f i=chart O U V i
  fin_cases i <;> first | assumption

private theorem norm_in_unit_frame {U V : Plane} {d : ℝ}
    (hu : ‖U‖=d) (hv : ‖V‖=d) (hd : ‖U-V‖=d) (x y : ℝ) :
    ‖x • U+y • V‖^2=(x^2+x*y+y^2)*d^2 := by
  have u := congrArg (fun t : ℝ => t^2) hu
  have v := congrArg (fun t : ℝ => t^2) hv
  have s := congrArg (fun t : ℝ => t^2) hd
  change ‖U‖^2=d^2 at u
  change ‖V‖^2=d^2 at v
  change ‖U-V‖^2=d^2 at s
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two] at u v s ⊢
  change (U 0-V 0)^2+(U 1-V 1)^2=d^2 at s
  change (x*U 0+y*V 0)^2+(x*U 1+y*V 1)^2=(x^2+x*y+y^2)*d^2
  linear_combination (x^2+x*y)*u+(y^2+x*y)*v-(x*y)*s

/-- All 78 squared lengths are fixed multiples of the square of the common
unit-edge length. This identifies the complete normalized distance matrix. -/
theorem exact_metric (f : Vertex ↪ Plane) {d : ℝ}
    (unit : ∀ i j, squared i j=1 → dist (f i) (f j)=d) (i j : Vertex) :
    (dist (f i) (f j))^2=(squared i j : ℝ)*d^2 := by
  let O := f 6
  let U := f 10-f 6
  let V := f 7-f 6
  have hu : ‖U‖=d := by simpa only [U,dist_eq_norm] using unit 10 6 (by decide)
  have hv : ‖V‖=d := by simpa only [V,dist_eq_norm] using unit 7 6 (by decide)
  have hd : ‖U-V‖=d := by
    have eq : U-V=f 10-f 7 := by dsimp [U,V]; abel
    rw [eq,←dist_eq_norm]
    exact unit 10 7 (by decide)
  have form : ∀ k, f k=chart O U V k := anchored f unit
  rw [form i,form j,dist_eq_norm]
  let x := ((coordinate i).1 : ℝ)-((coordinate j).1 : ℝ)
  let y := ((coordinate i).2 : ℝ)-((coordinate j).2 : ℝ)
  have difference : chart O U V i-chart O U V j=x • U+y • V := by
    dsimp only [chart,x,y]
    rw [sub_smul,sub_smul]
    abel
  rw [difference,norm_in_unit_frame hu hv hd]
  dsimp [squared,Erdos132.TriangularModels.distSq,Erdos132.TriangularModels.normSq,x,y]
  push_cast
  ring

end Erdos132.HexagramRigidity
#print axioms Erdos132.HexagramRigidity.coordinate_list
#print axioms Erdos132.HexagramRigidity.opposite
#print axioms Erdos132.HexagramRigidity.anchored
#print axioms Erdos132.HexagramRigidity.exact_metric
