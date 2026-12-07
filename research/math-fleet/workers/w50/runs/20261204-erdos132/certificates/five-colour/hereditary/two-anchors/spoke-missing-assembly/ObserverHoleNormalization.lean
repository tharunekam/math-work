import SpokeHoleCover
import CircleSpokeDenseCriterion

namespace Erdos132.ObserverHoleNormalization
open Erdos132.CircleSpokeGrid Erdos132.CircleSpokeShift Erdos132.CircleSpokePhysicalRows
open Erdos132.CompactSpokeChart
open scoped Classical

noncomputable def oldPalette (m : ℕ) (z w : ℂ) : Finset ℝ :=
  (Finset.range (m+m/2)).image (FourSpokeChart.old m z w)

noncomputable def newLengths (m : ℕ) (z w p : ℂ) : Finset ℝ :=
  ((Finset.univ : Finset (Fin m)).image (fun j=>dist p (z^j.val)))\oldPalette m z w

theorem old_iff {m : ℕ} (z w p : ℂ) (j : ℕ) :
    IsOld m z w p j ↔ dist p (z^j)∈oldPalette m z w := by
  classical
  constructor
  · rintro ⟨e,he,eq⟩
    exact Finset.mem_image.mpr ⟨e,Finset.mem_range.mpr he,eq.symm⟩
  · intro h
    obtain ⟨e,he,eq⟩:=Finset.mem_image.mp h
    exact ⟨e,Finset.mem_range.mp he,eq.symm⟩

/-- If only r distinct spokes are new, mark exactly 2r vertices and rotate
one of those marked vertices to exponent zero. The polygon and its original
internal/cross palette are invariant under this rotation. -/
theorem mark {m : ℕ} (ht : 0<m) {z w p : ℂ} (root : IsPrimitiveRoot z m)
    (nc : p≠0) (oc : ‖p‖≠1) (r : ℕ) (pos : 0<r) (room : 2*r≤m)
    (few : (newLengths m z w p).card≤r) :
    ∃q : ℂ,q≠0 ∧ ‖q‖≠1 ∧ ∃H : Finset ℕ,0∈H ∧ H⊆Finset.range m ∧
      H.card=2*r ∧ ∀t<m,¬IsOld m z w q t→t∈H := by
  classical
  letI : NeZero m:=⟨ht.ne'⟩
  let f:=fun j : Fin m=>dist p (z^j.val)
  let L:=oldPalette m z w
  let F:=(Finset.univ : Finset (Fin m)).filter (fun j=>f j∉L)
  have bound : F.card≤2*r:=(unlisted_count Finset.univ f L
    (CircleSpokeDenseCriterion.real_fiber ht root p nc)).trans (Nat.mul_le_mul_left 2 few)
  have total : 2*r≤(Finset.univ : Finset (Fin m)).card:=by simpa using room
  obtain ⟨A,sub,_,card⟩:=Finset.exists_subsuperset_card_eq (Finset.filter_subset _ Finset.univ) bound total
  obtain ⟨e,mem⟩:=Finset.card_pos.mp (show 0<A.card by omega)
  let step:=move m ht e
  have jin : Function.Injective step:=move_injective ht root e
  have onto : Function.Surjective step:=Finite.surjective_of_injective jin
  let q:=p/z^e.val
  have unitE : ‖z^e.val‖=1:=by rw [norm_pow,root.norm'_eq_one ht.ne',one_pow]
  have nz : z^e.val≠0:=pow_ne_zero _ (root.isUnit ht.ne').ne_zero
  have normQ : ‖q‖=‖p‖:=by simp [q,norm_div,unitE]
  have iso (j : Fin m) : dist q (z^(step j).val)=f j := by
    change dist (p/z^e.val) (z^(shift m e.val j.val))=dist p (z^j.val)
    rw [shifted_power ht root e j.val,Complex.dist_eq,Complex.dist_eq,←sub_div,norm_div,unitE,div_one]
  let H:=A.image (fun j=>(step j).val)
  have zero : 0∈H := by
    refine Finset.mem_image.mpr ⟨e,mem,?_⟩
    change (e.val+(m-e.val))%m=0
    rw [Nat.add_sub_of_le e.isLt.le,Nat.mod_self]
  have inRange : H⊆Finset.range m := by
    intro j h
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
    exact Finset.mem_range.mpr (step i).isLt
  have count : H.card=2*r := by
    rw [show H=A.image (fun j=>(step j).val) by rfl,Finset.card_image_of_injective _ (Fin.val_injective.comp jin),card]
  refine ⟨q,div_ne_zero nc nz,fun eq=>oc (normQ.symm.trans eq),H,zero,inRange,count,?_⟩
  intro j jb missing
  let t : Fin m:=⟨j,jb⟩
  obtain ⟨i,ei⟩:=onto t
  have eq : (step i).val=j:=congrArg Fin.val ei
  have notOld : f i∉L:=by
    intro h
    apply missing
    apply (old_iff z w q j).mpr
    rw [←eq,iso]
    exact h
  exact Finset.mem_image.mpr ⟨i,sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,notOld⟩),eq⟩

theorem two_marks {m : ℕ} (H : Finset ℕ) (zero : 0∈H) (inRange : H⊆Finset.range m)
    (size : H.card=2) : ∃a,0<a ∧ a<m ∧ H={0,a} := by
  have cnt : (H.erase 0).card=1:=by rw [Finset.card_erase_of_mem zero,size]
  obtain ⟨a,ident⟩:=Finset.card_eq_one.mp cnt
  have haveA : a∈H.erase 0:=by rw [ident];simp
  obtain ⟨positive,mem⟩:=Finset.mem_erase.mp haveA
  refine ⟨a,by omega,Finset.mem_range.mp (inRange mem),?_⟩
  rw [←Finset.insert_erase zero,ident]

theorem four_marks {m : ℕ} (H : Finset ℕ) (zero : 0∈H) (inRange : H⊆Finset.range m)
    (size : H.card=4) : ∃a b c,0<a ∧ a<b ∧ b<c ∧ c<m ∧ H={0,a,b,c} := by
  classical
  have cnt : (H.erase 0).card=3:=by rw [Finset.card_erase_of_mem zero,size]
  obtain ⟨x,y,z,xy,xz,yz,ident⟩:=Finset.card_eq_three.mp cnt
  have bounds (j : ℕ) (inSmall : j∈({x,y,z}:Finset ℕ)) : 0<j ∧ j<m := by
    rw [←ident] at inSmall
    obtain ⟨ne,mem⟩:=Finset.mem_erase.mp inSmall
    exact ⟨by omega,Finset.mem_range.mp (inRange mem)⟩
  have bx:=bounds x (by simp)
  have by':=bounds y (by simp)
  have bz:=bounds z (by simp)
  have form : H={0,x,y,z}:=by rw [←Finset.insert_erase zero,ident]
  have perm (a b c : ℕ) (first : 0<a) (ordered1 : a<b) (ordered2 : b<c) (last : c<m)
      (same : ({x,y,z}:Finset ℕ)={a,b,c}) : ∃u v w,0<u ∧ u<v ∧ v<w ∧ w<m ∧ H={0,u,v,w} := by
    refine ⟨a,b,c,first,ordered1,ordered2,last,?_⟩
    rw [form,same]
  rcases lt_or_gt_of_ne xy with h|h
  · rcases lt_or_gt_of_ne yz with k|k
    · exact perm x y z (by omega) (by omega) (by omega) (by omega) rfl
    · rcases lt_or_gt_of_ne xz with l|l
      · exact perm x z y (by omega) (by omega) (by omega) (by omega) (by ext j;simp [or_comm,or_assoc,or_left_comm])
      · exact perm z x y (by omega) (by omega) (by omega) (by omega) (by ext j;simp [or_comm,or_assoc,or_left_comm])
  · rcases lt_or_gt_of_ne xz with k|k
    · exact perm y x z (by omega) (by omega) (by omega) (by omega) (by ext j;simp [or_comm,or_assoc,or_left_comm])
    · rcases lt_or_gt_of_ne yz with l|l
      · exact perm y z x (by omega) (by omega) (by omega) (by omega) (by ext j;simp [or_comm,or_assoc,or_left_comm])
      · exact perm z y x (by omega) (by omega) (by omega) (by omega) (by ext j;simp [or_comm,or_assoc,or_left_comm])

end Erdos132.ObserverHoleNormalization
#print axioms Erdos132.ObserverHoleNormalization.mark
#print axioms Erdos132.ObserverHoleNormalization.two_marks
#print axioms Erdos132.ObserverHoleNormalization.four_marks
