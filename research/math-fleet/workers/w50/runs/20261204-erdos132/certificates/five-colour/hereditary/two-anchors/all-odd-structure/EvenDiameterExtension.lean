import OddDiameterDichotomy
import OddDiameterExceptions
import OddDiameterMoments

namespace Erdos132.EvenDiameterExtension
open Finset OddDiameterPartition OddDiameterExceptions OddDiameterMoments
open Erdos132.CircleIncidence (Plane)
open PinnedIncidences (deg neighbors edges)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

theorem mass (A : Finset Plane) :
    2*(∑ d∈lengths A,pairMultiplicity A d)=A.card*(A.card-1) := by
  calc
    _ = ∑ d∈lengths A,2*pairMultiplicity A d := by rw [mul_sum]
    _ = ∑ d∈lengths A,∑ x∈A,deg A x d := sum_congr rfl (fun d _ =>
      (PinnedIncidences.twice_multiplicity A d).symm.trans (PinnedIncidences.column A d).symm)
    _ = ∑ x∈A,∑ d∈lengths A,deg A x d := sum_comm
    _ = ∑ _x∈A,(A.card-1) := sum_congr rfl (fun x hx => PinnedIncidences.row A hx)
    _ = _ := by simp

theorem palette_of_one {m : Nat} (hm : 1≤m) {A B : Finset Plane} {D : ℝ}
    (sub : B⊆A) (sizeA : A.card=2*m+2) (sizeB : B.card=2*m+1)
    (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) (dense : Dense m B D)
    (rare : (rareDistances A).card≤1) : (lengths A).card≤m := by
  have upperB := fun x (hx : x∈B) y (hy : y∈B) => upper x (sub hx) y (sub hy)
  have sat := saturated hm sizeB upperB dense
  rw [PinnedIncidences.twice_multiplicity] at sat
  have mono := multiplicity_mono (d:=D) sub
  have many : 2*m+1≤pairMultiplicity A D := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<B.card)
  obtain ⟨y,hy,ne,d⟩ := positive hm sizeB upperB dense x hx
  have inD : D∈lengths A := mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨sub hx,sub hy,ne⟩,d⟩
  have rareD : D∈rareDistances A := mem_filter.mpr ⟨inD,by omega,diameter_cap upper⟩
  have popular (e : ℝ) (he : e∈(lengths A).erase D) : 2*m+3≤pairMultiplicity A e := by
    obtain ⟨ne,inside⟩ := mem_erase.mp he
    by_contra! small
    have eRare : e∈rareDistances A := mem_filter.mpr
      ⟨inside,Erdos132.CollinearRare.realized_pos inside,by omega⟩
    exact ne (card_le_one.mp rare e eRare D rareD)
  have lim : (∑ _e∈(lengths A).erase D,(2*m+3)) ≤ ∑e∈(lengths A).erase D,pairMultiplicity A e :=
    sum_le_sum popular
  have low : ((lengths A).card-1)*(2*m+3) ≤ ∑e∈(lengths A).erase D,pairMultiplicity A e := by
    simpa [card_erase_of_mem inD] using lim
  have add := sum_erase_add (lengths A) (pairMultiplicity A) inD
  have total := mass A
  rw [sizeA] at total
  have pairs : ∑e∈lengths A,pairMultiplicity A e=(m+1)*(2*m+1) := by
    have twice : (2*m+2)*(2*m+2-1)=2*((m+1)*(2*m+1)) := by
      rw [show 2*m+2-1=2*m+1 by omega]; ring
    omega
  by_contra! big
  have demand := Nat.mul_le_mul_right (2*m+3) (by omega : m≤(lengths A).card-1)
  have contradiction : m*(2*m+3)+(2*m+1)≤(m+1)*(2*m+1) := by omega
  nlinarith

theorem palette_mono {B A : Finset Plane} (sub : B⊆A) : lengths B⊆lengths A := by
  intro d h
  obtain ⟨⟨x,y⟩,old,eq⟩ := mem_image.mp h
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp old
  exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨sub hx,sub hy,ne⟩,eq⟩

theorem unchanged {A B : Finset Plane} {x : Plane} {r d : ℝ}
    (eq : A=insert x B) (omit : d≠r) (uniform : ∀ y∈B,dist x y=r) :
    pairMultiplicity A d=pairMultiplicity B d := by
  classical
  subst A
  have same : edges (insert x B) d=edges B d := by
    apply subset_antisymm
    · rintro ⟨y,z⟩ h
      obtain ⟨old,dz⟩ := mem_filter.mp h
      obtain ⟨hy,hz,ne⟩ := mem_offDiag.mp old
      rcases mem_insert.mp hy with rfl | hy <;> rcases mem_insert.mp hz with rfl | hz
      · exact (ne rfl).elim
      · exact (omit (dz.symm.trans (uniform z hz))).elim
      · exact (omit (dz.symm.trans ((dist_comm _ _).trans (uniform y hy)))).elim
      · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hy,hz,ne⟩,dz⟩
    · rintro ⟨u,v⟩ h
      obtain ⟨old,e⟩ := mem_filter.mp h
      obtain ⟨hu,hv,ne⟩ := mem_offDiag.mp old
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_insert_of_mem hu,mem_insert_of_mem hv,ne⟩,e⟩
  have counts := congrArg Finset.card same
  rw [PinnedIncidences.twice_multiplicity,PinnedIncidences.twice_multiplicity] at counts
  omega

/-- Adding the common centre can spoil at most one of the old rare labels. -/
theorem at_center {m : Nat} (hm : 3≤m) {A B : Finset Plane} {x : Plane} {r : ℝ}
    (eq : A=insert x B) (old : m≤(lengths B).card) (row : ∀ d,pairMultiplicity B d≤B.card)
    (uniform : ∀ y∈B,dist x y=r) : 2≤(rareDistances A).card := by
  have sub : B⊆A := by rw [eq]; exact subset_insert x B
  have incl : (lengths B).erase r⊆rareDistances A := by
    intro d hd
    obtain ⟨ne,inside⟩ := mem_erase.mp hd
    have h := palette_mono sub inside
    have cap : pairMultiplicity A d≤A.card :=
      by rw [unchanged eq ne uniform]; exact (row d).trans (card_le_card sub)
    exact mem_filter.mpr ⟨h,Erdos132.CollinearRare.realized_pos h,cap⟩
  have count := card_le_card incl
  by_cases present : r∈lengths B
  · rw [card_erase_of_mem present] at count
    omega
  · rw [erase_eq_of_notMem present] at count
    omega

/-- The geometric part consumes the elementary two-circle incidence
estimate in a form independent of its specific archive representation. -/
theorem two_of_circle_bound
    (circle_bound : ∀ (B : Finset Plane) (o x : Plane) (r d : ℝ), x≠o →
      (∀ y∈B,dist o y=r) → (B.filter (fun y => dist x y=d)).card≤2)
    {m : Nat} (hm : 3≤m) {A : Finset Plane} {D : ℝ} {x : Plane}
    (hx : x∈A) (sizeA : A.card=2*m+2)
    (upper : ∀ y∈A, ∀ z∈A, dist y z≤D) (dense : Dense m (A.erase x) D) :
    2≤(rareDistances A).card := by
  classical
  let B := A.erase x
  have sub : B⊆A := erase_subset x A
  have add : A=insert x B := (insert_erase hx).symm
  have sizeB : B.card=2*m+1 := by dsimp [B]; rw [card_erase_of_mem hx,sizeA]; omega
  have upperB := fun y (hy : y∈B) z (hz : z∈B) => upper y (sub hy) z (sub hz)
  obtain ⟨p,arc⟩ := OddDiameterDichotomy.order (by omega : 1≤m) sizeB upperB dense
  have capB : ∀ y∈B, ∀ d : ℝ, deg B y d≤2 := by
    intro y hy d
    let a := p.symm ⟨y,hy⟩
    have at_a : OddDiameterPhysical.site p (a.val:ℤ)=y := by
      change (p (((a.val:ℤ):ZMod (2*m+1))) : Plane)=y
      simp only [Int.cast_natCast,ZMod.natCast_zmod_val]
      exact congrArg Subtype.val (p.apply_symm_apply ⟨y,hy⟩)
    rw [←at_a]
    exact OddDiameterPhysical.degree_le_two (by omega) p D d arc upperB a.val
  have old := many_lengths sizeB capB
  by_contra! smallRare
  have low := palette_of_one (by omega : 1≤m) sub sizeA sizeB upper dense (by omega)
  have lowB : (lengths B).card≤m := (card_le_card (palette_mono sub)).trans low
  obtain ⟨r,common⟩ := concyclic sizeB lowB capB
  by_cases isCenter : x=center B
  · have allB := OddDiameterPhysical.every_distance_rare (by omega) p D arc upperB
    have h := at_center hm add old allB (by simpa only [isCenter] using common)
    omega
  · have outside (d : ℝ) : deg A x d≤2 :=
      circle_bound B (center B) x r d isCenter common
    have total := PinnedIncidences.row A hx
    change (∑ e∈lengths A,deg A x e)=A.card-1 at total
    have bounded : (∑ e∈lengths A,deg A x e)≤(lengths A).card*2 := by
      have h : (∑ e∈lengths A,deg A x e)≤∑ _e∈lengths A,(2:ℕ) :=
        sum_le_sum (fun e _ => outside e)
      simpa using h
    rw [total,sizeA] at bounded
    omega

end Erdos132.EvenDiameterExtension
#print axioms Erdos132.EvenDiameterExtension.palette_of_one
#print axioms Erdos132.EvenDiameterExtension.unchanged
#print axioms Erdos132.EvenDiameterExtension.two_of_circle_bound
