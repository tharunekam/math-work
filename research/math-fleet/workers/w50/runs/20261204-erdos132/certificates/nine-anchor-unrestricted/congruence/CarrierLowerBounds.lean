import CarrierIntersection

namespace Erdos132.EuclideanCarrier.ComplexModel

open Finset
open scoped Classical

/-- Some similarity copy occurs in the finite point set, with its own nonzero
scale and either orientation. -/
def Contains (T : Finset ℂ) (P : List Point) : Prop :=
  ∃ r : Bool,∃ a c : ℂ,c≠0 ∧ sites P (pose r a c)⊆T

noncomputable def undo (r : Bool) (a c z : ℂ) : ℂ := twist r ((z-a)/c)

theorem undo_pose (r : Bool) (a c : ℂ) (nz : c≠0) (x : Point) :
    undo r a c (pose r a c x)=coord x := by
  cases r <;> simp [undo,pose,twist,nz]

theorem undo_other (r s : Bool) (a c b d : ℂ) (nc : c≠0) (nd : d≠0) :
    ∃ t : Bool,∃ e f : ℂ,f≠0 ∧ ∀ z,undo r a c (pose s b d z)=pose t e f z := by
  have ratio := div_ne_zero nd nc
  have conjNonzero : star (d/c)≠0 := by
    intro h
    exact ratio (by simpa using congrArg (fun x : ℂ => star x) h)
  cases r with
  | false =>
    refine ⟨s,(b-a)/c,d/c,ratio,?_⟩
    intro z
    simp [undo,twist,pose] <;> ring
  | true =>
    refine ⟨!s,star ((b-a)/c),star (d/c),conjNonzero,?_⟩
    intro z
    cases s <;> simp [undo,pose,twist,map_div₀,div_eq_mul_inv] <;> ring

theorem normalize {T : Finset ℂ} {P : List Point} (anchor : Contains T P) :
    ∃ U : Finset ℂ,U.card≤T.card ∧ sites P coord⊆U ∧
      ∀ Q : List Point,Contains T Q → Contains U Q := by
  classical
  obtain ⟨r,a,c,nc,copy⟩ := anchor
  let U := T.image (undo r a c)
  refine ⟨U,Finset.card_image_le,?_,?_⟩
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨pose r a c p,copy (mem_image.mpr ⟨p,hp,rfl⟩),undo_pose r a c nc p⟩
  · rintro Q ⟨s,b,d,nd,old⟩
    obtain ⟨t,e,f,nf,eq⟩ := undo_other r s a c b d nc nd
    refine ⟨t,e,f,nf,?_⟩
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨pose s b d p,old (mem_image.mpr ⟨p,hp,rfl⟩),eq p⟩

private theorem shared {T P A : Finset ℂ} (p : P⊆T) (a : A⊆T) :
    P.card+A.card≤T.card+(P∩A).card := by
  have join := Finset.card_le_card (Finset.union_subset p a)
  have identity := Finset.card_union_add_card_inter P A
  omega

theorem joint_le {T : Finset ℂ} (A P Q : List Point) (m n : Motion) (F G : Point → ℂ)
    (old : sites A coord⊆T) (p : sites P F⊆T) (q : sites Q G⊆T)
    (first : ∀ z,coord (m.act z)=(denominator:ℂ)*F z)
    (second : ∀ z,coord (n.act z)=(denominator:ℂ)*G z) :
    jointSize A P Q m n≤T.card := by
  classical
  let combined := A.map (scaled denominator) ++ (P.map m.act ++ Q.map n.act)
  let decode (x : Point) := coord x/(denominator:ℂ)
  have nz : (denominator:ℂ)≠0 := by norm_num [denominator]
  have idiv : Function.Injective decode := by
    intro x y eq
    exact coord_injective (by simpa [decode,nz] using congrArg (fun v : ℂ => v*(denominator:ℂ)) eq)
  have size := sites_card (unique combined) (unique_nodup _) decode idiv
  change (unique combined).length≤T.card
  rw [←size]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨x,mx,rfl⟩ := mem_image.mp hz
  have h := (unique_members combined x).mp (List.mem_toFinset.mp mx)
  change x∈A.map (scaled denominator) ++ (P.map m.act ++ Q.map n.act) at h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    have member := old (mem_image.mpr ⟨v,List.mem_toFinset.mpr hv,rfl⟩)
    simpa [decode,coord_scale,nz] using member
  · rcases List.mem_append.mp h with h|h
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      have member := p (mem_image.mpr ⟨v,List.mem_toFinset.mpr hv,rfl⟩)
      simpa [decode,first,nz] using member
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      have member := q (mem_image.mpr ⟨v,List.mem_toFinset.mpr hv,rfl⟩)
      simpa [decode,second,nz] using member

theorem lower_twenty (A P Q : List Point) (nodupA : A.Nodup) (nodupP : P.Nodup) (nodupQ : Q.Nodup)
    (sizeA : A.length=13) (sizeP : P.length=13) (sizeQ : Q.length=13)
    (allowedP allowedQ : List Motion)
    (scanP : complete A P 7 allowedP=true) (scanQ : complete A Q 7 allowedQ=true)
    (separate : allowedP.all (tooLarge A P Q 19 allowedQ)=true)
    (T : Finset ℂ) (anchor : Contains T A) (copyP : Contains T P) (copyQ : Contains T Q) :
    20≤T.card := by
  classical
  by_contra! small
  obtain ⟨U,smaller,base,other⟩ := normalize anchor
  obtain ⟨r,a,c,nc,p⟩ := other P copyP
  obtain ⟨s,b,d,nd,q⟩ := other Q copyQ
  have a13 := (sites_card A nodupA coord coord_injective).trans sizeA
  have p13 := (sites_card P nodupP _ (pose_injective r a nc)).trans sizeP
  have q13 := (sites_card Q nodupQ _ (pose_injective s b nd)).trans sizeQ
  have oldP := shared p base
  have oldQ := shared q base
  obtain ⟨m,hm,f⟩ := motion_of_overlap P A nodupP 7 (by decide) allowedP scanP r a c nc (by omega)
  obtain ⟨n,hn,g⟩ := motion_of_overlap Q A nodupQ 7 (by decide) allowedQ scanQ s b d nd (by omega)
  have too := union_lower separate hm hn
  have upper := joint_le A P Q m n _ _ base p q f g
  omega

theorem lower_seventeen (A P : List Point) (ndA : A.Nodup) (ndP : P.Nodup)
    (sizeA : A.length=13) (sizeP : P.length=13) (scan : complete A P 10 []=true)
    (T : Finset ℂ) (anchor : Contains T A) (copy : Contains T P) : 17≤T.card := by
  classical
  by_contra! small
  obtain ⟨U,smaller,base,other⟩ := normalize anchor
  obtain ⟨r,a,c,nc,p⟩ := other P copy
  have a13 := (sites_card A ndA coord coord_injective).trans sizeA
  have p13 := (sites_card P ndP _ (pose_injective r a nc)).trans sizeP
  have combined := shared p base
  obtain ⟨m,hm,_⟩ := motion_of_overlap P A ndP 10 (by decide) [] scan r a c nc (by omega)
  simpa using hm

end Erdos132.EuclideanCarrier.ComplexModel
#print axioms Erdos132.EuclideanCarrier.ComplexModel.normalize
#print axioms Erdos132.EuclideanCarrier.ComplexModel.joint_le
#print axioms Erdos132.EuclideanCarrier.ComplexModel.lower_twenty
#print axioms Erdos132.EuclideanCarrier.ComplexModel.lower_seventeen
