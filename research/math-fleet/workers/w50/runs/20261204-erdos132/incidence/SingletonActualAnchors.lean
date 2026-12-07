import SingletonPairCount
import SingletonCircumradius

namespace Erdos132.SingletonDistanceField
open Finset
open scoped Classical
open Erdos132.CircleCubes (dSq dot normSq)

def relative (a p : XY) : XY := (p.1-a.1,p.2-a.2)
def det (p q : XY) : ℝ := p.1*q.2-p.2*q.1
noncomputable def anchor (a b p : XY) : XY :=
  let u := relative a b
  let v := relative a p
  (dot u v/dSq a b,det u v/dSq a b)

private theorem difference_gram (a b p q : XY) :
    (dot (relative a b) (relative a p)-dot (relative a b) (relative a q))^2+
    (det (relative a b) (relative a p)-det (relative a b) (relative a q))^2 =
    dSq a b*dSq p q := by
  simp only [relative,det,dot,dSq]
  ring

theorem anchor_isometry {a b : XY} (different : a≠b) (p q : XY) :
    chartSq (dSq a b) (anchor a b p) (anchor a b q)=dSq p q := by
  have nz := CircleCubes.dSq_ne_zero different
  calc
    _ = ((dot (relative a b) (relative a p)-dot (relative a b) (relative a q))^2+
        (det (relative a b) (relative a p)-det (relative a b) (relative a q))^2)/dSq a b := by
      unfold chartSq anchor
      field_simp [nz]
      <;> ring
    _ = _ := by rw [difference_gram]; field_simp [nz]

theorem anchor_injective {a b : XY} (different : a≠b) : Function.Injective (anchor a b) := by
  intro p q eq
  by_contra ne
  apply CircleCubes.dSq_ne_zero ne
  rw [← anchor_isometry different p q,eq]
  simp [chartSq]

theorem anchor_parts (F : Subfield ℝ) {a b p : XY} (different : a≠b)
    (ab : dSq a b∈F) (ap : dSq a p∈F) (bp : dSq b p∈F) :
    (anchor a b p).1∈F ∧ (anchor a b p).2^2∈F := by
  have nz := CircleCubes.dSq_ne_zero different
  have proj : 2*dot (relative a b) (relative a p)=dSq a b+dSq a p-dSq b p := by
    simp only [relative,dot,dSq]
    ring
  have hx : (anchor a b p).1=(dSq a b+dSq a p-dSq b p)/(2*dSq a b) := by
    change dot (relative a b) (relative a p)/dSq a b=_
    field_simp [nz]
    <;> nlinarith [proj]
  have xmem : (anchor a b p).1∈F := hx.symm ▸ F.div_mem (F.sub_mem (F.add_mem ab ap) bp)
    (F.mul_mem (F.natCast_mem 2) ab)
  have base : anchor a b a=(0,0) := by simp [anchor,relative,dot,det]
  have iso := anchor_isometry different a p
  rw [base] at iso
  change dSq a b*((0-(anchor a b p).1)^2+(0-(anchor a b p).2)^2)=dSq a p at iso
  have eq : (anchor a b p).2^2=dSq a p/dSq a b-(anchor a b p).1^2 := by
    apply (eq_sub_iff_add_eq).mpr
    apply (eq_div_iff nz).mpr
    nlinarith only [iso]
  exact ⟨xmem,eq.symm ▸ F.sub_mem (F.div_mem ap ab) (F.pow_mem xmem 2)⟩

/-- Every actual planar set with two frozen anchor sites has at most two unordered
occurrences of any squared distance outside the field of all its other distances. -/
theorem two_frozen_anchors (F : Subfield ℝ) (A : Finset XY) {a b : XY} {d : ℝ}
    (hb : b∈A) (different : a≠b) (foreign : d∉F)
    (frozen : ∀ p∈A, dSq a p∈F ∧ dSq b p∈F)
    (palette : ∀ p∈A, ∀ q∈A, dSq p q=d ∨ dSq p q∈F) :
    (A.offDiag.filter (fun e => dSq e.1 e.2=d)).card≤4 := by
  classical
  let φ := anchor a b
  let B := A.image φ
  have inj : Function.Injective φ := anchor_injective different
  have L := (frozen b hb).1
  have nz := CircleCubes.dSq_ne_zero different
  have coords : ∀ p∈B, p.1∈F ∧ p.2^2∈F := by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    exact anchor_parts F different L (frozen p hp).1 (frozen p hp).2
  have inside : ∀ p∈B, ∀ q∈B,
      chartSq (dSq a b) p q=d ∨ chartSq (dSq a b) p q∈F := by
    intro u hu v hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
    simpa only [φ,anchor_isometry different] using palette p hp q hq
  have cap := ordered_pair_cap F B L nz foreign coords inside
  let embed : XY×XY ↪ XY×XY :=
    ⟨fun e => (φ e.1,φ e.2),fun _ _ e => Prod.ext (inj (congrArg Prod.fst e)) (inj (congrArg Prod.snd e))⟩
  have sub : (A.offDiag.filter (fun e => dSq e.1 e.2=d)).map embed ⊆
      B.offDiag.filter (fun e => chartSq (dSq a b) e.1 e.2=d) := by
    intro pair h
    obtain ⟨⟨p,q⟩,mem,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨both,length⟩ := Finset.mem_filter.mp mem
    obtain ⟨hp,hq,ne⟩ := Finset.mem_offDiag.mp both
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_image.mpr ⟨p,hp,rfl⟩,
      Finset.mem_image.mpr ⟨q,hq,rfl⟩,fun eq => ne (inj eq)⟩,?_⟩
    exact (anchor_isometry different p q).trans length
  have count := Finset.card_le_card sub
  rw [Finset.card_map] at count
  exact count.trans cap

end Erdos132.SingletonDistanceField
#print axioms Erdos132.SingletonDistanceField.anchor_parts
#print axioms Erdos132.SingletonDistanceField.two_frozen_anchors
