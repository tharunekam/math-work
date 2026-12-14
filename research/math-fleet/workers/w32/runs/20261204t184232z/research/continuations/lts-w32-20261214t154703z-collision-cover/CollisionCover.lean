import FormalConjectures.ErdosProblems.«661»

namespace W32CollisionCover

def norm (x y : ℤ) : ℤ := x^2-x*y+y^2

def bilinear (u v s t : ℤ) : ℤ := (2*u-v)*s+(2*v-u)*t

theorem norm_positive (x y : ℤ) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < norm x y := by
  unfold norm
  rcases h with hx | hy
  · nlinarith [sq_nonneg (x-y), sq_nonneg y, sq_pos_of_ne_zero hx]
  · nlinarith [sq_nonneg (x-y), sq_nonneg x, sq_pos_of_ne_zero hy]

theorem gram_identity (u v s t : ℤ) :
    4*norm u v*norm s t = (bilinear u v s t)^2+3*(u*t-v*s)^2 := by
  unfold norm bilinear
  ring

theorem midpoint_four_norms (x y u v s t : ℤ)
    (hu : u ≠ 0 ∨ v ≠ 0) (hs : s ≠ 0 ∨ t ≠ 0)
    (h1 : norm (x+u) (y+v)=norm x y)
    (h2 : norm (x-s) (y-t)=norm x y)
    (h3 : norm (x+u-s) (y+v-t)=norm x y) :
    2*x+u-s=0 ∧ 2*y+v-t=0 := by
  have huv : bilinear u v s t = 0 := by
    unfold norm at h1 h2 h3
    unfold bilinear
    nlinarith only [h1,h2,h3]
  have hU : bilinear u v (2*x+u-s) (2*y+v-t)=0 := by
    unfold norm at h1
    unfold bilinear at huv ⊢
    nlinarith only [h1,huv]
  have hV : bilinear s t (2*x+u-s) (2*y+v-t)=0 := by
    unfold norm at h2
    unfold bilinear at huv ⊢
    nlinarith only [h2,huv]
  have hd : u*t-v*s ≠ 0 := by
    intro he
    have hid := gram_identity u v s t
    rw [huv,he] at hid
    have hp : 0 < 4*norm u v*norm s t :=
      mul_pos (mul_pos (by norm_num) (norm_positive u v hu)) (norm_positive s t hs)
    nlinarith only [hid,hp]
  have hD : 3*(u*t-v*s) ≠ 0 := mul_ne_zero (by norm_num) hd
  have hx : (3*(u*t-v*s))*(2*x+u-s)=0 := calc
    _ = (2*t-s)*bilinear u v (2*x+u-s) (2*y+v-t) -
        (2*v-u)*bilinear s t (2*x+u-s) (2*y+v-t) := by unfold bilinear; ring
    _ = 0 := by rw [hU,hV]; ring
  have hy : (3*(u*t-v*s))*(2*y+v-t)=0 := calc
    _ = (2*u-v)*bilinear s t (2*x+u-s) (2*y+v-t) -
        (2*s-t)*bilinear u v (2*x+u-s) (2*y+v-t) := by unfold bilinear; ring
    _ = 0 := by rw [hU,hV]; ring
  exact ⟨(mul_eq_zero.mp hx).resolve_left hD, (mul_eq_zero.mp hy).resolve_left hD⟩

theorem midpoint_residue_eq {F : Type*} [Field F] (x y : F)
    (htwo : (2 : F) ≠ 0) (h : x+x=y+y) : x=y := by
  have hp : (2 : F)*(x-y)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left htwo)

theorem nonzero_midpoint_obstruction {F : Type*} [Field F]
    (x y s t : F) (htwo : (2 : F) ≠ 0)
    (hx : x+x=s+s) (hy : y+y=t+t)
    (hn : (x-s)*(y-t) ≠ 0) : False := by
  have h := midpoint_residue_eq x s htwo hx
  exact hn (by rw [h,sub_self,zero_mul])

theorem sharp_path_norms (q : ℤ) :
    norm 1 q = q^2-q+1 ∧ norm (1-q) (-q) = q^2-q+1 ∧
    norm (1+q) (3*q) = 7*q^2-q+1 := by
  unfold norm
  constructor
  · ring
  constructor <;> ring

end W32CollisionCover

namespace W32CollisionWitness

def A : Finset (ℤ × ℤ) := {(1,3),(8,17),(0,0)}
def B : Finset (ℤ × ℤ) := {(2,10),(9,24),(7,0)}
def sq (a b : ℤ × ℤ) : ℤ :=
  W32CollisionCover.norm (a.1-b.1) (a.2-b.2)
def labels : Finset ℤ := (A.product B).image (fun z => sq z.1 z.2)
def nondiv : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := (A.product B).filter (fun z => sq z.1 z.2 % 7 ≠ 0)
def exactL : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := (A.product B).filter (fun z => sq z.1 z.2 = 43)

theorem exact_palette : A.card=3 ∧ B.card=3 ∧ Disjoint A B ∧
    labels={43,337,63,273,84,441,49} := by decide

theorem nondiv_counts : nondiv.card=4 ∧ exactL.card=3 ∧
    (nondiv.image (fun z => sq z.1 z.2)) = {43,337} := by decide

theorem primitive : Nat.gcd 43 337=1 ∧ (43:ℤ)∈labels ∧ (337:ℤ)∈labels := by decide

end W32CollisionWitness
