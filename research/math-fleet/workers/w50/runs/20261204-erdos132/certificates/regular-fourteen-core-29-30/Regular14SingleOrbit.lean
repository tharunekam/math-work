import Regular14OrbitAgreement

namespace Erdos132.RegularFourteenSingleOrbit

open RegularFourteenOffsets RegularFourteenPinSound RegularFourteenRows RegularFourteenDoubleRing
open RegularFourteenPhysicalRows RegularFourteenOrbitAgreement PhysicalOddSpokes OddGridAxis OddGridSpectrum OddOrbitPure
open scoped Classical

noncomputable def orbit (v : Bool) (b : ℝ) : Finset ℂ :=
  (grid 14).image (fun x => axis v*x*(b:ℂ))

theorem squared_card (A : Finset ℂ) : ((palette A).image Complex.re).card≤(chords A).card := by
  classical
  have e : (palette A).image Complex.re=(chords A).image (fun d : ℝ => d^2) := by
    unfold palette chords
    rw [Finset.image_image,Finset.image_image]
    rfl
  rw [e]
  exact Finset.card_image_le

theorem unit_fresh (v : Bool) (k : ℕ) (b : ℝ) (u : b^2=1) (out : direction v k*(b:ℂ)∉grid 14) :
    Disjoint (P v b) O := by
  classical
  let z := direction v k*(b:ℂ)
  have phase := unit_of_root (by decide : 28≠0) ((mem_grid (by decide : 0<28)).mp (dir_root v k))
  have abs : |b|=1 := by
    have f : (b-1)*(b+1)=0 := by linear_combination u
    rcases mul_eq_zero.mp f with e|e
    · rw [show b=1 by linarith];norm_num
    · rw [show b= -1 by linarith];norm_num
  have unit : ‖z‖=1 := by simp [z,norm_mul,phase,Complex.norm_real,Real.norm_eq_abs,abs]
  have empty := missing_unit (by decide : 0<14) unit out
  apply Finset.disjoint_left.mpr
  intro r rp ro
  obtain ⟨i,_,eq⟩ := Finset.mem_image.mp rp
  obtain ⟨x,hx,e⟩ := angular_value v k b i
  obtain ⟨a,ha,c,hc,ne,old⟩ := old_witness ro
  have dist : (dist z x)^2=(dist a c)^2 := by
    change (((dist z x)^2:ℝ):ℂ)=(spokeLength v b i.val:ℂ) at e
    exact ((Complex.ofReal_injective e).trans eq).trans old.symm
  have same := (pow_left_inj₀ dist_nonneg dist_nonneg (by decide : (2:ℕ)≠0)).mp dist
  have match' : x∈matching (grid 14) z := Finset.mem_filter.mpr ⟨hx,
    Finset.mem_image.mpr ⟨(a,c),Finset.mem_offDiag.mpr ⟨ha,hc,ne⟩,same.symm⟩⟩
  rw [empty] at match'
  exact Finset.notMem_empty _ match'

theorem fresh (v : Bool) (k : ℕ) (b : ℝ) (bn : b≠0) (out : direction v k*(b:ℂ)∉grid 14) :
    6≤(P v b\O).card := by
  by_cases u : b^2=1
  · have dis := unit_fresh v k b u out
    have balance := Finset.card_sdiff_add_card_inter (P v b) O
    rw [Finset.disjoint_iff_inter_eq_empty.mp dis,Finset.card_empty,pCard v bn] at balance
    cases v <;> simp at balance <;> omega
  · exact six_new v bn u

theorem orbit_member (v : Bool) (k : ℕ) {b c : ℝ} (same : c^2=b^2) :
    direction v k*(c:ℂ)∈orbit v b := by
  let u := omega28^(2*k)
  have ug : u∈grid 14 := even_root k
  have form : direction v k=axis v*u := by
    change omega28^(2*k+bit v)=omega28^(bit v)*omega28^(2*k)
    rw [pow_add,mul_comm]
  have factor : (c-b)*(c+b)=0 := by linear_combination same
  rcases mul_eq_zero.mp factor with e|e
  · have cEq : c=b := sub_eq_zero.mp e
    exact Finset.mem_image.mpr ⟨u,ug,by rw [form,cEq]⟩
  · have cEq : c= -b := by linear_combination e
    have mg : -u∈grid 14 := (mem_grid (by decide : 0<14)).mpr (by
      rw [(show Even 14 from ⟨7,rfl⟩).neg_pow,(mem_grid (by decide : 0<14)).mp ug])
    refine Finset.mem_image.mpr ⟨-u,mg,?_⟩
    rw [form,cEq,Complex.ofReal_neg]
    ring

theorem cover {A : Finset ℂ} (core : grid 14⊆A) (cap : (chords A).card≤14)
    {z : ℂ} (site : z∈A) (nz : z≠0) (out : z∉grid 14) :
    ∃v : Bool,∃b : ℝ,b≠0 ∧ P v b⊆(palette A).image Complex.re ∧
        A⊆insert 0 (grid 14∪orbit v b) := by
  classical
  let D := (palette A).image Complex.re
  have dcap : D.card≤14 := (squared_card A).trans cap
  have oldD : O⊆D := old_in core
  have select {x : ℂ} (xa : x∈A) (xn : x≠0) (xo : x∉grid 14) :
      ∃v : Bool,∃k : ℕ,∃b : ℝ,x=direction v k*(b:ℂ) := by
    obtain ⟨r,hr,b,e⟩ := EvenPrimaryObservers.axes prim14 core cap xa xn xo
    obtain ⟨v,k,er⟩ := grid_indices hr
    exact ⟨v,k,b,by rwa [er] at e⟩
  obtain ⟨v,k,b,repr⟩ := select site nz out
  have bn : b≠0 := by rintro rfl;exact nz (by simpa using repr)
  have xD := angular_in core v k b (repr ▸ site) (repr ▸ out)
  refine ⟨v,b,bn,xD,?_⟩
  intro y ya
  by_cases zero : y=0
  · exact Finset.mem_insert.mpr (Or.inl zero)
  by_cases orig : y∈grid 14
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ orig)
  obtain ⟨w,l,c,ey⟩ := select ya zero orig
  have cn : c≠0 := by rintro rfl;exact zero (by simpa using ey)
  have yD := angular_in core w l c (ey ▸ ya) (ey ▸ orig)
  obtain ⟨same,phase⟩ := agree D v w b c bn cn (fresh v k b bn (repr ▸ out))
    (fresh w l c cn (ey ▸ orig)) oldD xD yD dcap
  apply Finset.mem_insert_of_mem
  apply Finset.mem_union_right
  rw [ey,←phase]
  exact orbit_member v l same.symm

theorem scaled_contained {A : Finset ℂ} (v : Bool) (b : ℝ) (bn : b≠0)
    (sub : orbit v b⊆A) : scaledOld b⊆(palette A).image Complex.re := by
  intro d hd
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨u,hu,w,hw,ne,old⟩ := old_witness hr
  have phase : ‖axis v‖=1 := by
    unfold axis
    rw [norm_pow,prim28.norm'_eq_one (by decide),one_pow]
  have pn := nonzero_of_unit phase
  have neq : axis v*u*(b:ℂ)≠axis v*w*(b:ℂ) :=
    fun e => ne (mul_left_cancel₀ pn (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr bn) e))
  have pu := sub (Finset.mem_image_of_mem _ hu)
  have pw := sub (Finset.mem_image_of_mem _ hw)
  have present : sqd (axis v*u*(b:ℂ)) (axis v*w*(b:ℂ))∈palette A :=
    Finset.mem_image.mpr ⟨_,Finset.mem_offDiag.mpr ⟨pu,pw,neq⟩,rfl⟩
  have isom : dist (axis v*u) (axis v*w)=dist u w := by
    rw [dist_eq_norm,←mul_sub,norm_mul,phase,one_mul,dist_eq_norm]
  refine Finset.mem_image.mpr ⟨_,present,?_⟩
  rw [scale_sqd]
  simp only [sqd,isom,old,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]
  ring

#print axioms squared_card
#print axioms unit_fresh
#print axioms fresh
#print axioms orbit_member
#print axioms cover
#print axioms scaled_contained

end Erdos132.RegularFourteenSingleOrbit
