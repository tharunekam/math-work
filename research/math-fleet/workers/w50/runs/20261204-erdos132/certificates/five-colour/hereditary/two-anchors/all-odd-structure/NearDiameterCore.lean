import EvenDiameterExtension

namespace Erdos132.NearDiameterCore
open Finset OddDiameterPartition OddDiameterExceptions OddDiameterMoments EvenDiameterExtension
open Erdos132.CircleIncidence (Plane)
open PinnedIncidences (deg)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

theorem few_lengths {m : Nat} (hm : 3≤m) {A B : Finset Plane} {D : ℝ}
    (sub : B⊆A) (sizeA : A.card≤2*m+3) (sizeB : B.card=2*m+1)
    (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) (dense : Dense m B D)
    (rare : (rareDistances A).card≤1) : (lengths A).card≤m := by
  have upperB := fun x (hx : x∈B) y (hy : y∈B) => upper x (sub hx) y (sub hy)
  have hs := saturated (by omega) sizeB upperB dense
  rw [PinnedIncidences.twice_multiplicity] at hs
  have mono := multiplicity_mono (d:=D) sub
  have minD : 2*m+1≤pairMultiplicity A D := by omega
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0<B.card)
  obtain ⟨v,hv,uv,d⟩ := positive (by omega) sizeB upperB dense u hu
  have inD : D∈lengths A := mem_image.mpr ⟨(u,v),mem_offDiag.mpr ⟨sub hu,sub hv,uv⟩,d⟩
  have rareD : D∈rareDistances A := mem_filter.mpr ⟨inD,by omega,diameter_cap upper⟩
  have popular (e : ℝ) (he : e∈(lengths A).erase D) : A.card+1≤pairMultiplicity A e := by
    obtain ⟨ne,inside⟩ := mem_erase.mp he
    by_contra! small
    have r : e∈rareDistances A := mem_filter.mpr ⟨inside,Erdos132.CollinearRare.realized_pos inside,by omega⟩
    exact ne (card_le_one.mp rare e r D rareD)
  by_contra! many
  have h := Nat.mul_le_mul_right (A.card+1) (by omega : m≤(lengths A).card-1)
  have demand : ((lengths A).card-1)*(A.card+1)≤∑e∈(lengths A).erase D,pairMultiplicity A e := by
    have t : (∑_e∈(lengths A).erase D,(A.card+1))≤∑e∈(lengths A).erase D,pairMultiplicity A e :=
      sum_le_sum popular
    simpa [card_erase_of_mem inD] using t
  have add := sum_erase_add (lengths A) (pairMultiplicity A) inD
  have low : m*(A.card+1)+(2*m+1)≤∑e∈lengths A,pairMultiplicity A e := by omega
  have massBound := Nat.mul_le_mul_left 2 low
  rw [mass A] at massBound
  have minSize := card_le_card sub
  have choices : A.card=2*m+1 ∨ A.card=2*m+2 ∨ A.card=2*m+3 := by omega
  rcases choices with a|a|a <;> rw [a] at massBound
  · rw [show 2*m+1-1=2*m by omega] at massBound; nlinarith
  · rw [show 2*m+2-1=2*m+1 by omega] at massBound; nlinarith
  · rw [show 2*m+3-1=2*m+2 by omega] at massBound; nlinarith

/-- No set of at most m distances covers all distances from a noncentral
additional point to 2m+1 points on the same circle. -/
theorem outside_is_center
    (overlap : ∀ (B : Finset Plane) (o x : Plane) (r d : ℝ), x≠o →
      (∀ y∈B,dist o y=r) → (B.filter (fun y => dist x y=d)).card≤2)
    {m : Nat} {A B : Finset Plane} {o : Plane} {r : ℝ}
    (sub : B⊆A) (size : B.card=2*m+1) (small : (lengths A).card≤m)
    (circle : ∀ y∈B,dist o y=r) {x : Plane} (hx : x∈A) (out : x∉B) : x=o := by
  by_contra ne
  let S := insert x B
  have cardS : S.card=2*m+2 := by dsimp [S]; rw [card_insert_of_notMem out,size]
  have capS : (lengths S).card≤m := (card_le_card (palette_mono (insert_subset hx sub))).trans small
  have input : x∈S := mem_insert_self _ _
  have degS (d : ℝ) : deg S x d≤2 := by
    change ((S.erase x).filter (fun y => dist x y=d)).card≤2
    rw [show S.erase x=B by simp [S,out]]
    exact overlap B o x r d ne circle
  have count := PinnedIncidences.row S input
  change (∑d∈lengths S,deg S x d)=S.card-1 at count
  have lim : (∑d∈lengths S,deg S x d)≤(lengths S).card*2 := by
    have h : (∑d∈lengths S,deg S x d)≤∑_d∈lengths S,(2:ℕ) := sum_le_sum (fun d _ => degS d)
    simpa using h
  rw [count,cardS] at lim
  omega

theorem two_of_overlap
    (overlap : ∀ (B : Finset Plane) (o x : Plane) (r d : ℝ), x≠o →
      (∀ y∈B,dist o y=r) → (B.filter (fun y => dist x y=d)).card≤2)
    {m : Nat} (hm : 3≤m) {A B : Finset Plane} {D : ℝ} (sub : B⊆A)
    (sizeA : A.card≤2*m+3) (sizeB : B.card=2*m+1) (upper : ∀ x∈A, ∀ y∈A, dist x y≤D)
    (dense : Dense m B D) : 2≤(rareDistances A).card := by
  by_contra! smallRare
  have upperB := fun x (hx : x∈B) y (hy : y∈B) => upper x (sub hx) y (sub hy)
  obtain ⟨p,arc⟩ := OddDiameterDichotomy.order (by omega : 1≤m) sizeB upperB dense
  have capB : ∀ x∈B,∀d : ℝ,deg B x d≤2 := by
    intro x hx d
    let a := p.symm ⟨x,hx⟩
    have at_a : OddDiameterPhysical.site p (a.val:ℤ)=x := by
      change (p (((a.val:ℤ):ZMod (2*m+1))) : Plane)=x
      simp only [Int.cast_natCast,ZMod.natCast_zmod_val]
      exact congrArg Subtype.val (p.apply_symm_apply ⟨x,hx⟩)
    rw [←at_a]
    exact OddDiameterPhysical.degree_le_two (by omega) p D d arc upperB a.val
  have few := few_lengths hm sub sizeA sizeB upper dense (by omega)
  obtain ⟨r,circle⟩ := concyclic sizeB ((card_le_card (palette_mono sub)).trans few) capB
  by_cases same : A=B
  · have many := OddDiameterPhysical.half_rare (by omega) p D arc upperB
    rw [same] at smallRare
    omega
  · have more : ∃ x∈A,x∉B := by
      by_contra! no
      exact same (subset_antisymm no sub)
    obtain ⟨x,hx,out⟩ := more
    have centerX := outside_is_center overlap sub sizeB few circle hx out
    have eq : A=insert x B := by
      apply subset_antisymm _ (insert_subset hx sub)
      intro y hy
      by_cases inB : y∈B
      · exact mem_insert_of_mem inB
      · exact mem_insert.mpr (Or.inl ((outside_is_center overlap sub sizeB few circle hy inB).trans centerX.symm))
    have bound := at_center hm eq (many_lengths sizeB capB)
      (OddDiameterPhysical.every_distance_rare (by omega) p D arc upperB)
      (by simpa only [centerX] using circle)
    omega

/-- Two distinct centers fix at most two points of a known circle at a prescribed distance. -/
theorem circle_bound (B : Finset Plane) (o x : Plane) (r d : ℝ) (ne : x≠o)
    (circle : ∀ y∈B,dist o y=r) : (B.filter (fun y => dist x y=d)).card≤2 := by
  classical
  let C : EuclideanGeometry.Sphere Plane := ⟨o,r⟩
  let T : EuclideanGeometry.Sphere Plane := ⟨x,d⟩
  have different : C≠T := fun h => ne (congrArg EuclideanGeometry.Sphere.center h).symm
  apply le_trans _ (CircleIncidence.overlap_le_two B different)
  apply card_le_card
  intro y hy
  obtain ⟨inside,atX⟩ := mem_filter.mp hy
  exact mem_inter.mpr
    ⟨mem_filter.mpr ⟨inside,EuclideanGeometry.mem_sphere.mpr ((dist_comm y o).trans (circle y inside))⟩,
     mem_filter.mpr ⟨inside,EuclideanGeometry.mem_sphere.mpr ((dist_comm y x).trans atX)⟩⟩

/-- An exceptional odd subset within two sites of the whole set forces two rare distances. -/
theorem two_rare {m : Nat} (hm : 3≤m) {A B : Finset Plane} {D : ℝ}
    (sub : B⊆A) (sizeA : A.card≤2*m+3) (sizeB : B.card=2*m+1)
    (upper : ∀ x∈A,∀ y∈A, dist x y≤D) (dense : Dense m B D) :
    2≤(rareDistances A).card :=
  two_of_overlap circle_bound hm sub sizeA sizeB upper dense

/-- With at most one rare distance, every near-spanning odd subset has a
strict majority missing the common diameter. -/
theorem all_near_cards {m : Nat} (hm : 3≤m) {A B : Finset Plane} {D : ℝ}
    (sub : B⊆A) (sizeA : A.card≤2*m+3) (sizeB : B.card=2*m+1)
    (upper : ∀ x∈A,∀ y∈A, dist x y≤D) (rare : (rareDistances A).card≤1) :
    ∃ H⊆B, H.card=m+1 ∧ Independent H D := by
  classical
  have no : ¬ Dense m B D := by
    intro dense
    have lower := two_rare hm sub sizeA sizeB upper dense
    omega
  unfold Dense at no
  push_neg at no
  obtain ⟨S,contain,free,lo⟩ := no
  obtain ⟨H,inside,size⟩ := Finset.exists_subset_card_eq (by omega : m+1≤S.card)
  exact ⟨H,inside.trans contain,size,fun x hx y hy => free x (inside hx) y (inside hy)⟩

end Erdos132.NearDiameterCore
#print axioms Erdos132.NearDiameterCore.few_lengths
#print axioms Erdos132.NearDiameterCore.outside_is_center
#print axioms Erdos132.NearDiameterCore.two_of_overlap
#print axioms Erdos132.NearDiameterCore.circle_bound
#print axioms Erdos132.NearDiameterCore.two_rare
#print axioms Erdos132.NearDiameterCore.all_near_cards
