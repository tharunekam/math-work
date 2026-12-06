import FrontSignatureBase

/-! Once a first-nine classification is known, the original endpoint geometry and fifteen-row incompatibility suffice. -/
namespace Green17FrontSignatures
open Green17Embed12 Green17Embed12.Catalogue Green17Signature15 Green17Embed12.TreeCertificate
open Green17Projected.Registry

private theorem first_hit (f : Nat → Bool) {e : Nat} (h : FrontHit f e) : Front (half f e) := by
  obtain ⟨i,fit,red⟩:=h
  exact ⟨i,by omega,red⟩

private theorem last_hit (f : Nat → Bool) {e : Nat} (side : e<2) (h : BackHit f e) : Back (half f e) := by
  obtain ⟨i,lo,hi,red⟩:=h
  exact ⟨i,by omega,by omega,red⟩

private theorem covered_ends {f : Nat → Bool} {e : Nat} {p : List Nat}
    (shape : Identifies (half f e) p) (front : FrontHit f e) (back : BackHit f e) :
    bothEnds p e=true := by
  obtain ⟨i,ib,ir⟩:=front
  obtain ⟨j,jlo,jhi,jr⟩:=back
  have im:=shape i (by omega)
  have jm:=shape j (by omega)
  have mi : i∈p := of_decide_eq_true (im.symm.trans ir)
  have mj : j∈p := of_decide_eq_true (jm.symm.trans jr)
  exact Bool.and_eq_true_iff.mpr ⟨List.any_eq_true.mpr ⟨i,mi,decide_eq_true ib⟩,
    List.any_eq_true.mpr ⟨j,mj,decide_eq_true ⟨jlo,jhi⟩⟩⟩

private theorem corner_mirror : ∀i : Fin 139,decide (i.val∈oddCorner)=decide (138-i.val∈cornerPoints) :=
  by decide +kernel

theorem refute_pair {xs : List Entry} (known : ∀x∈xs,Valid x) (cls : Classifies xs)
    (f : Nat → Bool) (model : Coloring f) (endEven : f 276=false) (endOdd : f 277=false)
    (evenSize : population (half f 0) 139=12) (oddSize : population (half f 1) 139=12) : False := by
  have locE:=half_local f model 0 (by decide)
  have locO:=half_local f model 1 (by decide)
  have noE : ¬(FrontHit f 0 ∧ BackHit f 0) := by
    rintro ⟨first,last⟩
    obtain ⟨x,mem,shape⟩:=cls _ locE evenSize endEven (first_hit f first)
    obtain ⟨_,_,_,_,corner,_⟩:=known x mem
    have eqn:=corner (covered_ends shape first last)
    exact corner_excluded f model (by simpa only [Pinned,Identifies,half,Nat.add_zero,eqn] using shape)
  have noO : ¬(FrontHit f 1 ∧ BackHit f 1) := by
    rintro ⟨first,last⟩
    obtain ⟨x,mem,shape⟩:=cls _ locO oddSize endOdd (first_hit f first)
    obtain ⟨_,_,_,_,_,corner⟩:=known x mem
    have eqn:=corner (covered_ends shape first last)
    apply corner_excluded (reflect f) (reflect_model f model)
    apply mirror_pinned
    intro i fit
    have bit:=shape i fit
    rw [eqn] at bit
    exact bit.trans (corner_mirror ⟨i,fit⟩)
  obtain paths:=opposite_boundary_parities f model noE noO
  have each : (Front (half f 0) ∨ Back (half f 0)) ∧ (Front (half f 1) ∨ Back (half f 1)) := by
    rcases paths with ⟨first,_,_,last⟩|⟨first,_,_,last⟩
    · exact ⟨Or.inl (first_hit f first),Or.inr (last_hit f (by decide) last)⟩
    · exact ⟨Or.inr (last_hit f (by decide) last),Or.inl (first_hit f first)⟩
  have ev:=cap_from_boundary known cls _ locE evenSize endEven 0 (Or.inl rfl) each.1
  have od:=cap_from_boundary known cls _ locO oddSize endOdd 1 (Or.inr rfl) each.2
  exact excludes_original f model.hit ev od

theorem lower25 {xs : List Entry} (known : ∀x∈xs,Valid x) (cls : Classifies xs)
    (f : Nat → Bool) (model : Coloring f) (endEven : f 276=false) (endOdd : f 277=false)
    (evenFloor : 12≤population (half f 0) 139) (oddFloor : 12≤population (half f 1) 139) :
    25≤population f 278 := by
  have split:=pair_count f 139
  change population f 278=population (half f 0) 139+population (half f 1) 139 at split
  apply Nat.le_of_not_gt
  intro small
  exact refute_pair known cls f model endEven endOdd (by omega) (by omega)

#print axioms refute_pair
#print axioms lower25
end Green17FrontSignatures
