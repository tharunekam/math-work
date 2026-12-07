import OddSimilarity

namespace Erdos132.SmallPolygonCanonical

open OddGridAxis OddGridSpectrum OddPlaneTransport OddProtectedCore MarkedCoreTransfer PhysicalOddSpokes
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

theorem chords_eq (B : Finset ℂ) : chords B=spectrum (model B) := by
  classical
  ext d
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,off,eq⟩ := Finset.mem_image.mp h
    obtain ⟨xb,yb,ne⟩ := Finset.mem_offDiag.mp off
    exact Finset.mem_image.mpr ⟨(e x,e y),Finset.mem_offDiag.mpr
      ⟨Finset.mem_image_of_mem _ xb,Finset.mem_image_of_mem _ yb,e.injective.ne ne⟩,(e.dist_map x y).trans eq⟩
  · intro h
    obtain ⟨⟨x,y⟩,off,eq⟩ := Finset.mem_image.mp h
    obtain ⟨xb,yb,ne⟩ := Finset.mem_offDiag.mp off
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp xb
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp yb
    exact Finset.mem_image.mpr ⟨(u,v),Finset.mem_offDiag.mpr ⟨hu,hv,fun h => ne (congrArg e h)⟩,
      (e.dist_map u v).symm.trans eq⟩

theorem decode {B : Finset ℂ} {T : Finset Plane} (sub : model B⊆T) :
    B⊆complexSites T := by
  intro z hz
  exact Finset.mem_image.mpr ⟨e z,sub (Finset.mem_image_of_mem e hz),e.symm_apply_apply z⟩

/-- For any labelled grid chord, at most two rotated copies per omitted vertex disappear. -/
theorem repeated {n : ℕ} (large : 6≤n) {ζ : ℂ} (primitive : IsPrimitiveRoot ζ n)
    (B : Finset ℂ) (sub : B⊆grid n) (few : ((grid n)\B).card≤1)
    {d : ℝ} (hd : d∈spectrum (model B)) : 2≤pairMultiplicity (model B) d := by
  classical
  have pos : 0<n := by omega
  have old : d∈chords B := by rwa [chords_eq]
  obtain ⟨⟨x,y⟩,off,eq⟩ := Finset.mem_image.mp old
  obtain ⟨xb,yb,ne⟩ := Finset.mem_offDiag.mp off
  have uz := unit_of_root pos.ne' primitive.pow_eq_one
  have nz := nonzero_of_unit uz
  let rot (i : Fin n) (v : ℂ) := ζ^(i:ℕ)*v
  let miss (v : ℂ) := Finset.univ.filter (fun i : Fin n => rot i v∉B)
  have into {v : ℂ} (vg : v∈grid n) (i : Fin n) : rot i v∈grid n := by
    apply (mem_grid pos).mpr
    change (ζ^(i:ℕ)*v)^n=1
    rw [mul_pow,←pow_mul,Nat.mul_comm (i:ℕ) n,pow_mul,primitive.pow_eq_one,one_pow,
      (mem_grid pos).mp vg,one_mul]
  have gi {v : ℂ} (vg : v∈grid n) : Function.Injective (fun i : Fin n => rot i v) := by
    have vn := nonzero_of_unit (unit_of_root pos.ne' ((mem_grid pos).mp vg))
    intro i j eq
    exact Fin.ext (primitive.pow_inj i.isLt j.isLt (mul_right_cancel₀ vn eq))
  have upper {v : ℂ} (vg : v∈grid n) : (miss v).card≤1 := by
    have valid : (miss v).image (fun i => rot i v)⊆grid n\B := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_sdiff.mpr ⟨into vg i,(Finset.mem_filter.mp hi).2⟩
    have count := (Finset.card_le_card valid).trans few
    rwa [Finset.card_image_of_injective _ (gi vg)] at count
  let S := (Finset.univ : Finset (Fin n))\(miss x∪miss y)
  let pair (i : Fin n) := (e (rot i x),e (rot i y))
  have inj : Function.Injective pair := fun _ _ h => gi (sub xb) (e.injective (congrArg Prod.fst h))
  have inc : S.image pair⊆arcs (model B) d := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    have kept := (Finset.mem_sdiff.mp hi).2
    have xx : rot i x∈B := by
      by_contra absent
      exact kept (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,absent⟩))
    have yy : rot i y∈B := by
      by_contra absent
      exact kept (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,absent⟩))
    have diff : e (rot i x)≠e (rot i y) := e.injective.ne (fun h => ne (mul_left_cancel₀ (pow_ne_zero _ nz) h))
    refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
      ⟨Finset.mem_image_of_mem _ xx,Finset.mem_image_of_mem _ yy,diff⟩,?_⟩
    change dist (e (ζ^(i:ℕ)*x)) (e (ζ^(i:ℕ)*y))=d
    rw [e.dist_map,dist_eq_norm,←mul_sub,norm_mul,norm_pow,uz,one_pow,one_mul,←dist_eq_norm,eq]
  have lo := Finset.card_le_card inc
  rw [Finset.card_image_of_injective _ inj] at lo
  have u := Finset.card_union_le (miss x) (miss y)
  have mx := upper (sub xb)
  have my := upper (sub yb)
  have sc : S.card=n-(miss x∪miss y).card := by
    rw [show S=(Finset.univ : Finset (Fin n))\(miss x∪miss y) from rfl,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  change 2≤(arcs (model B) d).card/2
  omega

/-- A population bound is enough for every size between the bound and 30. -/
theorem past_capacity {A B : Finset Plane} (sub : B⊆A) (rep : ∀d∈spectrum B,2≤pairMultiplicity B d)
    (nmax : ℕ) (small : nmax<29) (lb : nmax<A.card) (ub : A.card≤30) (two : 2≤A.card)
    (capacity : ∀T : Finset Plane,B⊆T → (spectrum T).card≤14 → T.card≤nmax) :
    2≤(rareDistances A).card := by
  apply OddExtendedRange.interval (limit:=14) (population:=nmax) sub two ub small rep
  · intro few
    have upper := capacity A sub few
    omega
  · exact capacity

/-- Every noncentral distance in a unit grid with an optional center is globally rare. -/
theorem grid_center_lower {q : ℕ} (pos : 0<q) {A : Finset ℂ} (sub : A⊆insert 0 (grid q)) :
    (palette A).card-1≤(rareDistances (model A)).card := by
  classical
  let G := A.erase 0
  have gridMem {a : ℂ} (ha : a∈G) : a∈grid q :=
    (Finset.mem_insert.mp (sub (Finset.mem_of_mem_erase ha))).resolve_left (Finset.mem_erase.mp ha).1
  have chosen : (palette A).erase 1⊆OddRealRarity.rare A := by
    intro d hd
    obtain ⟨notRad,realized⟩ := Finset.mem_erase.mp hd
    have both {x y : ℂ} (xa : x∈A) (ya : y∈A) (ne : x≠y) (eq : sqd x y=d) : x∈G := by
      apply Finset.mem_erase.mpr
      refine ⟨?_,xa⟩
      rintro rfl
      have gy := (Finset.mem_insert.mp (sub ya)).resolve_left ne.symm
      exact notRad (eq.symm.trans ((OddOrbitPure.symmetric 0 y).trans (OddOrbitPure.center_first pos gy)))
    have bound : (OddRealRarity.arc A d).card≤2*G.card := by
      apply OddRealRarity.rowcount
      · rintro ⟨x,y⟩ hx
        obtain ⟨off,eq⟩ := Finset.mem_filter.mp hx
        obtain ⟨xa,ya,ne⟩ := Finset.mem_offDiag.mp off
        exact ⟨both xa ya ne eq,both ya xa ne.symm ((OddOrbitPure.symmetric y x).trans eq)⟩
      · intro x hx
        have inc : G.filter (fun y => sqd x y=d)⊆(grid q).filter (fun y => sqd x y=d) :=
          fun y hy => Finset.mem_filter.mpr ⟨gridMem (Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2⟩
        exact (Finset.card_le_card inc).trans (OddOrbitRows.two_neighbors pos
          (nonzero_of_unit (unit_of_root pos.ne' ((mem_grid pos).mp (gridMem hx)))) d)
    have sc : G.card≤A.card := Finset.card_le_card (Finset.erase_subset _ _)
    exact Finset.mem_filter.mpr ⟨realized,by omega⟩
  have upper := (Finset.card_le_card chosen).trans (OddPlaneTransport.rare_bound A)
  by_cases one : (1:ℂ)∈palette A
  · rw [Finset.card_erase_of_mem one] at upper
    exact upper
  · rw [Finset.erase_eq_of_notMem one] at upper
    omega

#print axioms grid_center_lower
#print axioms chords_eq
#print axioms repeated
#print axioms past_capacity

end Erdos132.SmallPolygonCanonical
