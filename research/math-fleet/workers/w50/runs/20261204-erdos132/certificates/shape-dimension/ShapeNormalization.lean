import ShapeRank

namespace Erdos132.ShapeNormalization

open ShapeField (Site lengthSq)
open ShapeConstruction (squaredPalette)
open ShapeDimension (rankOf)
open Finset
open scoped Classical

def transform (p q x : Site) : Site :=
  let u := q.1-p.1
  let v := q.2-p.2
  let a := x.1-p.1
  let b := x.2-p.2
  ((u*a+v*b)/lengthSq p q,(u*b-v*a)/lengthSq p q)

theorem scale_pos {p q : Site} (different : p≠q) : 0<lengthSq p q := by
  unfold lengthSq
  by_cases a : p.1=q.1
  · have b : p.2≠q.2 := fun e => different (Prod.ext a e)
    nlinarith [sq_nonneg (p.1-q.1),sq_pos_of_ne_zero (sub_ne_zero.mpr b)]
  · nlinarith [sq_nonneg (p.2-q.2),sq_pos_of_ne_zero (sub_ne_zero.mpr a)]

theorem anchor_zero (p q : Site) : transform p q p=(0,0) := by
  apply Prod.ext <;> simp [transform]

theorem anchor_one {p q : Site} (different : p≠q) : transform p q q=(1,0) := by
  have nonzero := (scale_pos different).ne'
  apply Prod.ext
  · change ((q.1-p.1)*(q.1-p.1)+(q.2-p.2)*(q.2-p.2))/lengthSq p q = 1
    apply (div_eq_iff nonzero).mpr
    dsimp [lengthSq]
    ring
  · change ((q.1-p.1)*(q.2-p.2)-(q.2-p.2)*(q.1-p.1))/lengthSq p q=0
    ring

theorem scales {p q : Site} (different : p≠q) (x y : Site) :
    lengthSq (transform p q x) (transform p q y)=lengthSq x y/lengthSq p q := by
  have nonzero := (scale_pos different).ne'
  change (((q.1-p.1)*(x.1-p.1)+(q.2-p.2)*(x.2-p.2))/lengthSq p q -
    ((q.1-p.1)*(y.1-p.1)+(q.2-p.2)*(y.2-p.2))/lengthSq p q)^2 +
    (((q.1-p.1)*(x.2-p.2)-(q.2-p.2)*(x.1-p.1))/lengthSq p q -
    ((q.1-p.1)*(y.2-p.2)-(q.2-p.2)*(y.1-p.1))/lengthSq p q)^2=_
  field_simp [nonzero] <;> dsimp [lengthSq] <;> ring

theorem injective {p q : Site} (different : p≠q) : Function.Injective (transform p q) := by
  intro x y same
  by_contra apart
  have pos := div_pos (scale_pos apart) (scale_pos different)
  have eq := scales different x y
  rw [same] at eq
  have zero : lengthSq (transform p q y) (transform p q y)=0 := by simp [lengthSq]
  linarith

noncomputable def ratios (A : Finset Site) (p q : Site) : Finset ℝ :=
  (squaredPalette A).image (fun d => d/lengthSq p q)

theorem palette (A : Finset Site) {p q : Site} (different : p≠q) :
    squaredPalette (A.image (transform p q))=ratios A p q := by
  classical
  ext d
  constructor
  · intro hd
    obtain ⟨⟨a,b⟩,off,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨ha,hb,ne⟩ := Finset.mem_offDiag.mp off
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    have uv : u≠v := fun e => ne (congrArg _ e)
    exact Finset.mem_image.mpr ⟨lengthSq u v,Finset.mem_image.mpr
      ⟨(u,v),Finset.mem_offDiag.mpr ⟨hu,hv,uv⟩,rfl⟩,(scales different u v).symm⟩
  · intro hd
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨⟨u,v⟩,off,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hu,hv,uv⟩ := Finset.mem_offDiag.mp off
    exact Finset.mem_image.mpr ⟨(transform p q u,transform p q v),Finset.mem_offDiag.mpr
      ⟨Finset.mem_image_of_mem _ hu,Finset.mem_image_of_mem _ hv,fun e => uv (injective different e)⟩,
      scales different u v⟩

/-- No position hypothesis: the squared lengths are divided by any one positive
squared length to remove the arbitrary scale. -/
theorem arbitrary_shape (A : Finset Site) {p q : Site} (hp : p∈A) (hq : q∈A) (different : p≠q) :
    (rankOf (ratios A p q)+3)^2≤8*(squaredPalette A).card+1 := by
  classical
  let B := A.image (transform p q)
  have h0 : (0,0)∈B := by
    rw [←anchor_zero p q]
    exact Finset.mem_image_of_mem _ hp
  have h1 : (1,0)∈B := by
    rw [←anchor_one different]
    exact Finset.mem_image_of_mem _ hq
  have counted := ShapeDimension.normalized B h0 h1
  rw [show squaredPalette B=ratios A p q from palette A different] at counted
  have lower : (ratios A p q).card≤(squaredPalette A).card := Finset.card_image_le
  omega

#print axioms arbitrary_shape

end Erdos132.ShapeNormalization
