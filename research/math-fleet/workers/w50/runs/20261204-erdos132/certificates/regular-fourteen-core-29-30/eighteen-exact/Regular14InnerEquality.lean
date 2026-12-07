import Regular14Nineteen

namespace Erdos132.RegularFourteenInnerEquality

open RegularFourteenOffsets RegularFourteenOffsets.Cubic RegularFourteenCoreCounts RegularFourteenPhysicalRows
open RegularFourteenObservedLine OddGridAxis OddGridSpectrum OddOrbitPure
open scoped Classical

def smallRadius : Cubic := ⟨-1,1,0⟩
def radius (i : Fin 18) : Cubic := if i.val<14 then constant 1 else if i.val=14 then constant 0 else smallRadius
def angular (i : Fin 18) : Nat := if i.val<14 then i.val else if i.val=16 then 3 else if i.val=17 then 6 else 0
def delta (i j : Fin 18) : Nat := (angular i-angular j)+(angular j-angular i)
def lengthCode (i j : Fin 18) : Cubic :=
  sub (add (sq (radius i)) (sq (radius j))) (mul (mul (radius i) (radius j)) (cheb (delta i j)))
def codes : Finset Cubic := (Finset.univ : Finset (Fin 18)).offDiag.image (fun p => lengthCode p.1 p.2)
def listing : List Cubic := [⟨2,-1,0⟩,⟨4,0,-1⟩,⟨3,1,-1⟩,⟨1,-1,1⟩,⟨0,0,1⟩,⟨2,1,0⟩,⟨4,0,0⟩,⟨1,0,0⟩,⟨4,-4,1⟩,⟨2,-4,2⟩,⟨2,-3,2⟩,⟨1,-2,1⟩,⟨3,-2,1⟩,⟨2,0,0⟩]
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem catalogue : codes=listing.toFinset := by decide +kernel

def profile : List Nat :=
  (listing.map (fun w => (((Finset.univ : Finset (Fin 18)).offDiag.filter
    (fun p => p.1<p.2 ∧ lengthCode p.1 p.2=w)).card))).mergeSort (·≤·)

private theorem codes_card : codes.card=14 := by decide +kernel
private theorem nonzero : ∀i j : Fin 18,i≠j → (lengthCode i j).norm≠0 := by decide +kernel
private theorem separate : (listing.all fun x => listing.all fun y =>
    decide (x=y ∨ (sub x y).norm≠0))=true := by decide +kernel
theorem exact_counts : profile=[3,6,6,6,6,7,9,14,14,14,15,16,17,20] := by decide +kernel

noncomputable def site (i : Fin 18) : ℂ := direction false (angular i)*(value generator (radius i):ℂ)
noncomputable def model : Finset ℂ := Finset.univ.image site

theorem distance (i j : Fin 18) : (dist (site i) (site j))^2=value generator (lengthCode i j) := by
  have arg (k : Nat) : (((2*k+bit false:Nat):ℝ)*angle)/2=(k:ℝ)*angle := by simp [bit];ring
  have cos : Real.cos ((angular i:ℝ)*angle-(angular j:ℝ)*angle)=Real.cos ((delta i j:ℝ)*angle) := by
    by_cases h : angular i≤angular j
    · have eq : delta i j=angular j-angular i := by simp [delta,Nat.sub_eq_zero_of_le h]
      rw [eq,Nat.cast_sub h]
      have rev : (angular i:ℝ)*angle-(angular j:ℝ)*angle= -(((angular j:ℝ)-(angular i:ℝ))*angle) := by ring
      rw [rev,Real.cos_neg]
    · have le : angular j≤angular i := by omega
      have eq : delta i j=angular i-angular j := by simp [delta,Nat.sub_eq_zero_of_le le]
      rw [eq,Nat.cast_sub le,sub_mul]
  unfold site
  rw [coordinates,coordinates,arg,arg,polar_law,cos]
  simp only [lengthCode,value_sub,value_add,value_sq generator_cubic,value_mul generator_cubic,cheb_value,cosTrace]
  ring

theorem injective : Function.Injective site := by
  intro i j e
  by_contra ne
  have bad := distance i j
  rw [e,dist_self,zero_pow (by decide : (2:Nat)≠0)] at bad
  exact value_ne_of_norm generator_cubic (nonzero i j ne) bad.symm

theorem square_labels : (chords model).image (fun d => d^2)=codes.image (value generator) := by
  classical
  ext s
  constructor
  · intro h
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨⟨u,v⟩,off,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨ha,hb,ne⟩ := Finset.mem_offDiag.mp off
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨(i,j),Finset.mem_offDiag.mpr
      ⟨Finset.mem_univ _,Finset.mem_univ _,fun e => ne (congrArg site e)⟩,rfl⟩,(distance i j).symm⟩
  · intro h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨⟨i,j⟩,off,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨_,_,ne⟩ := Finset.mem_offDiag.mp off
    exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨(site i,site j),Finset.mem_offDiag.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),Finset.mem_image_of_mem _ (Finset.mem_univ _),
       fun e => ne (injective e)⟩,rfl⟩,distance i j⟩

/-- The off-grid eighteen-site bound is attained. The only additional sites
are the center and three vertices of one smaller homothetic polygon. -/
theorem sharp : model.card=18 ∧ (chords model).card=14 ∧ grid 14⊆model ∧ ¬model⊆grid 28 := by
  classical
  have sz : model.card=18 := by
    unfold model
    rw [Finset.card_image_of_injective _ injective,Finset.card_univ,Fintype.card_fin]
  have num : (chords model).card=14 := by
    have sep : Set.InjOn (value generator) (↑codes : Set Cubic) := by
      intro x hx y hy eq
      have flag := List.all_eq_true.mp (List.all_eq_true.mp separate x (List.mem_toFinset.mp (catalogue ▸ hx))) y (List.mem_toFinset.mp (catalogue ▸ hy))
      rcases of_decide_eq_true flag with same|different
      · exact same
      · exact False.elim (value_ne_of_norm generator_cubic different (by rw [value_sub,eq,sub_self]))
    have nonneg {x : ℝ} (hx : x∈chords model) : 0≤x := by
      obtain ⟨⟨u,v⟩,_,rfl⟩ := Finset.mem_image.mp hx
      exact dist_nonneg
    have inj : Set.InjOn (fun d : ℝ => d^2) (↑(chords model) : Set ℝ) := fun _ hx _ hy e =>
      (pow_left_inj₀ (nonneg hx) (nonneg hy) (by decide : (2:Nat)≠0)).mp e
    have count := congrArg Finset.card square_labels
    rwa [Finset.card_image_of_injOn inj,Finset.card_image_of_injOn sep,codes_card] at count
  refine ⟨sz,num,?_,?_⟩
  · intro x hx
    obtain ⟨k,hk,e⟩ := prim14.eq_pow_of_pow_eq_one ((mem_grid (by decide : 0<14)).mp hx)
    let i : Fin 18 := ⟨k,by omega⟩
    refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
    simp [site,i,radius,angular,hk,direction,bit,pow_mul,e]
  · intro sub
    have z : (0:ℂ)∈model := Finset.mem_image.mpr ⟨(14:Fin 18),Finset.mem_univ _,by
      norm_num [site,radius,value,constant]⟩
    have h := (mem_grid (by decide : 0<28)).mp (sub z)
    norm_num at h

#print axioms distance
#print axioms exact_counts
#print axioms sharp

end Erdos132.RegularFourteenInnerEquality
