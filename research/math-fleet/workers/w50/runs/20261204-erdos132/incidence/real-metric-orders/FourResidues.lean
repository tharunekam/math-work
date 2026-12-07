import Mathlib

namespace Erdos132.FourResidues

def pairs : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def edges (m : Nat) : List (Nat × Nat) :=
  (pairs.zipIdx.filter fun z => m.testBit z.2).map Prod.fst

def near (m i j : Nat) : Bool :=
  (edges m).contains (min i j, max i j)

def triples : List (Nat × Nat × Nat) :=
  [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]

def avoidsTriangles (m : Nat) (b : Bool) : Bool :=
  triples.all fun (i,j,k) =>
    !((near m i j == b) && (near m j k == b) && (near m i k == b))

/-- Images of path, matching and cycle under the chosen vertex order. -/
def shape (m : Nat) (a b c d : Nat) : Bool :=
  let path := near m a b && near m b c && near m c d &&
    !(near m a c) && !(near m a d) && !(near m b d)
  let matching := near m a b && near m c d &&
    !(near m a c) && !(near m a d) && !(near m b c) && !(near m b d)
  let cycle := !(near m a b) && !(near m c d) &&
    near m a c && near m a d && near m b c && near m b d
  path || matching || cycle

set_option maxRecDepth 30000 in
theorem four_vertex_types :
    (List.range 64).all (fun m =>
      !(avoidsTriangles m true && avoidsTriangles m false) ||
      [0,1,2,3].permutations.any (fun xs => match xs with
        | [a,b,c,d] => shape m a b c d
        | _ => false)) = true := by decide

theorem four_vertex_edges :
    (List.range 64).all (fun m => !(avoidsTriangles m true) ||
      decide ((edges m).length ≤ 4)) = true := by decide

/-- Planar normalized P4. The midpoint line of the two anchor tips contains
a center equidistant from both tips and the other two sites. -/
theorem path_circle {x y u v t : ℝ} (ht : 0<t)
    (ab : x^2+y^2=1) (ac : (x-1)^2+y^2=t)
    (db : u^2+v^2=t) (dc : (u-1)^2+v^2=1)
    (ad : (x-u)^2+(y-v)^2=t) :
    ∃ k : ℝ, (x-1/2)^2+(y-k)^2=1/4+k^2 ∧
      (u-1/2)^2+(v-k)^2=1/4+k^2 := by
  have hx : x=1-t/2 := by nlinarith [ab,ac]
  have hu : u=t/2 := by nlinarith [db,dc]
  have hy2 : y^2=t-t^2/4 := by rw [hx] at ab; nlinarith [ab]
  have hv2 : v^2=t-t^2/4 := by rw [hu] at db; nlinarith [db]
  have roots : (v-y)*(v+y)=0 := by nlinarith [hy2,hv2]
  have notOpp : v+y≠0 := by
    intro h
    have hv : v= -y := by linarith
    rw [hx,hu,hv] at ad
    nlinarith [ad,hy2]
  have hv : v=y := sub_eq_zero.mp ((mul_eq_zero.mp roots).resolve_right notOpp)
  have hy : y≠0 := by intro h; apply notOpp; rw [hv,h]; norm_num
  let k := ((x-1/2)^2+y^2-1/4)/(2*y)
  have hk : k*(2*y)=(x-1/2)^2+y^2-1/4 := by
    exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hy)
  refine ⟨k, ?_, ?_⟩
  · nlinarith [hk]
  · rw [hv]
    have sym : (u-1/2)^2=(x-1/2)^2 := by rw [hu,hx]; ring
    rw [sym]
    nlinarith [hk]

/-- A full equal-sided four-cycle with equal diagonals after its first
diagonal is normalized to the unit anchor segment. -/
theorem cycle_circle {x y u v s : ℝ}
    (ab : x^2+y^2=s) (ac : (x-1)^2+y^2=s)
    (db : u^2+v^2=s) (dc : (u-1)^2+v^2=s)
    (ad : (x-u)^2+(y-v)^2=1) :
    (x-1/2)^2+y^2=1/4 ∧ (u-1/2)^2+v^2=1/4 := by
  have hx : x=1/2 := by nlinarith [ab,ac]
  have hu : u=1/2 := by nlinarith [db,dc]
  rw [hx] at ab
  rw [hu] at db
  rw [hx,hu] at ad ⊢
  have roots : (v-y)*(v+y)=0 := by nlinarith [ab,db]
  rcases mul_eq_zero.mp roots with z | z
  · have h := sub_eq_zero.mp z
    rw [h] at ad
    norm_num at ad
  · have h : v= -y := by linarith
    rw [h] at ad ⊢
    constructor <;> nlinarith [ad]

#print axioms four_vertex_types
#print axioms four_vertex_edges
#print axioms path_circle
#print axioms cycle_circle

end Erdos132.FourResidues
