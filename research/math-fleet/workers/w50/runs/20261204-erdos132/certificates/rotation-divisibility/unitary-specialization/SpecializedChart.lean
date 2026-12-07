import SpecializedReciprocals
import SpecializedDiameter
import OddPlaneTransport

namespace Erdos132.SpecializedChart

open SpecializedReciprocals DiameterArc OddPlaneTransport
open OMA.S_erdos_132 (rareDistances)

variable {ι : Type*}

def tag (s : Data ι ℂ) (i : ι) : Quotient s.blockSetoid := Quotient.mk _ i
noncomputable def base (s : Data ι ℂ) (i : ι) := (tag s i).out
noncomputable def point (s : Data ι ℂ) (i : ι) := s.coordinate (base s i) i

theorem member (s : Data ι ℂ) (i : ι) : s.sameBlock i (base s i) :=
  Quotient.exact (Quotient.out_eq (tag s i)).symm

theorem sub (s : Data ι ℂ) {i j : ι} (h : tag s i = tag s j) :
    point s i - point s j = (s.r i j)⁻¹ := by
  have b : base s i = base s j := congrArg Quotient.out h
  unfold point
  rw [←b]
  exact s.difference (member s i) (by rw [b]; exact member s j)

theorem norm_distance (s : Data ι ℂ) {i j : ι} (h : tag s i = tag s j) :
    dist (e (point s i)) (e (point s j)) = ‖s.r i j‖⁻¹ := by
  rw [e.dist_map,dist_eq_norm,sub s h,norm_inv]

noncomputable def extend {K : Type*} [Inhabited K] (A : Finset Plane)
    (g : {v // v ∈ A} → K) (v : Plane) : K := by
  classical
  exact if h : v ∈ A then g ⟨v,h⟩ else default

theorem extend_mem {K : Type*} [Inhabited K] (A : Finset Plane)
    (g : {v // v ∈ A} → K) (v : Plane) (h : v ∈ A) : extend A g v = g ⟨v,h⟩ := by
  classical
  simp [extend,h]

/-- Input copies are unit rotations of the reciprocal. No faithfulness or preservation of
distinct original lengths is assumed for the field specialization. -/
theorem gap (A : Finset Plane) (s : Data {v // v ∈ A} ℂ)
    (copies : ∀ (i j a b : {v // v ∈ A}), i ≠ j → dist a.val b.val = dist i.val j.val →
      ∃ γ : ℂ, ‖γ‖ = 1 ∧ s.r a b = γ * s.r i j)
    (anchor : ∃ (i j : {v // v ∈ A}), dist i.val j.val = 1 ∧ ‖s.r i j‖ = 1)
    (oneRare : (1:ℝ) ∈ rareDistances A) (few : (rareDistances A).card ≤ 1) :
    ∀ i j, s.r i j = 0 ∨ 1 ≤ ‖s.r i j‖ := by
  classical
  let tags := extend A (fun i => some (tag s i))
  let f := extend A (fun i => e (point s i))
  have ht (i j : {v // v ∈ A}) : tags i.val = tags j.val ↔ tag s i = tag s j := by
    simp [tags,extend,i.property,j.property]
  have hf (i : {v // v ∈ A}) : f i.val = e (point s i) := extend_mem _ _ _ _
  have inv (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A)
      (h : tags x = tags y) (eq : f x = f y) : x = y := by
    let i : {v // v ∈ A} := ⟨x,hx⟩
    let j : {v // v ∈ A} := ⟨y,hy⟩
    have same := (ht i j).mp h
    have ep : point s i = point s j := e.injective ((hf i).symm.trans (eq.trans (hf j)))
    have zero := sub s same
    rw [ep,sub_self] at zero
    by_contra ne
    have diff : i ≠ j := fun equ => ne (congrArg Subtype.val equ)
    have nz := (show s.sameBlock i j from Quotient.exact same).resolve_left diff
    exact (inv_ne_zero nz) zero.symm
  have cp (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A)
      (a : Plane) (ha : a ∈ A) (b : Plane) (hb : b ∈ A)
      (ne : x ≠ y) (len : dist a b = dist x y) (ts : tags x = tags y) :
      tags a = tags b ∧ dist (f a) (f b) = dist (f x) (f y) := by
    let i : {v // v ∈ A} := ⟨x,hx⟩
    let j : {v // v ∈ A} := ⟨y,hy⟩
    let l : {v // v ∈ A} := ⟨a,ha⟩
    let k : {v // v ∈ A} := ⟨b,hb⟩
    have ij : i ≠ j := fun eq => ne (congrArg Subtype.val eq)
    have same := (ht i j).mp ts
    have nz := (show s.sameBlock i j from Quotient.exact same).resolve_left ij
    obtain ⟨γ,normγ,eq⟩ := copies i j l k ij len
    have ng : γ ≠ 0 := by intro z; rw [z,norm_zero] at normγ; exact zero_ne_one normγ
    have lk : tag s l = tag s k := Quotient.sound (show s.sameBlock l k from
      Or.inr (eq.symm ▸ mul_ne_zero ng nz))
    refine ⟨(ht l k).mpr lk,?_⟩
    change dist (f l.val) (f k.val) = dist (f i.val) (f j.val)
    rw [hf l,hf k,hf i,hf j,norm_distance s lk,norm_distance s same,eq,norm_mul,normγ,one_mul]
  obtain ⟨u,v,uv,nuv⟩ := anchor
  have nz : s.r u v ≠ 0 := by intro z; rw [z,norm_zero] at nuv; exact zero_ne_one nuv
  have same : tag s u = tag s v := Quotient.sound (show s.sameBlock u v from Or.inr nz)
  have cap := SpecializedDiameter.gap A tags f inv cp
    ⟨u.val,u.property,v.val,v.property,uv,(ht u v).mpr same,by
      rw [hf u,hf v,norm_distance s same,nuv,inv_one]⟩ oneRare few
  intro i j
  by_cases z : s.r i j = 0
  · exact Or.inl z
  apply Or.inr
  have same : tag s i = tag s j := Quotient.sound (show s.sameBlock i j from Or.inr z)
  have h := cap i.val i.property j.val j.property ((ht i j).mpr same)
  rw [hf i,hf j,norm_distance s same] at h
  have mul := mul_le_mul_of_nonneg_right h (norm_nonneg (s.r i j))
  rwa [inv_mul_cancel₀ (norm_ne_zero_iff.mpr z),one_mul] at mul

#print axioms member
#print axioms sub
#print axioms norm_distance
#print axioms gap

end Erdos132.SpecializedChart
