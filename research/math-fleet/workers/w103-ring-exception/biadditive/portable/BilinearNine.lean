import BilinearSharp
import NineExactLift

/-! The exceptional full label order nine has degree threshold seven for
all biadditive tables on groups admitting a nonzero proper scalar image. -/
namespace Ramsey552.BilinearNine
open Lean.Grind PrincipalColors BilinearTable GroupScalar

theorem upper {A:Type u} {C:Type v} [IntModule A] [IntModule C]
    (N:Numbering A 9) (not_elementary:∀ p,Prime p→∃ x:A,mulNat p x≠0)
    (B:Map A C) (L M:Fin 9→A) (E:Fin 9→Fin 9→Prop) [DecidableRel E]
    (degree:∀ i,7≤(List.finRange 9).countP (fun j=>decide (E i j))) : Repeated B L M E := by
  obtain ⟨r,s,R,S,size,hr,hs,forward,_⟩:=colors_non_elementary N (by decide) not_elementary B
  have r3:3≤r := by
    by_cases two:r=2
    · subst r;omega
    · omega
  have s3:3≤s := by
    by_cases two:s=2
    · subst s;rw [Nat.mul_comm r 2] at size;omega
    · omega
  have rr:=Nat.mul_le_mul_left r s3
  have ss:=Nat.mul_le_mul_right s r3
  rw [Nat.mul_comm r 3] at rr
  obtain ⟨i,j,u,v,ij,uv,x,y,iu,ju,iv,jv⟩:=ColoredTriple.rectangle E
    (fun a=>R (L a)) (fun a=>S (M a)) (by omega : 2*r<9) (by omega : 9+3*s<3*7) degree
  exact DenseTable.lift (0:C) (·+·) (·-·) (fun _=>by grind) (fun _ _=>by grind)
    (fun a b=>B.value (L a) (M b)) E ij uv iu ju iv jv (forward _ _ _ _ x y)

private theorem value (n:Nat):mulNat n (1:Fin 9)=(@OfNat.ofNat (Fin 9) n (Semiring.ofNat n)) := by
  induction n with
  | zero=>exact GroupScalar.zero _
  | succ n ih=>rw [GroupScalar.succ,ih];exact (Semiring.ofNat_succ n).symm

private theorem cyclic_non_elementary (p:Nat) (hp:Prime p):∃ x:Fin 9,mulNat p x≠0 := by
  refine ⟨1,?_⟩
  intro h
  rw [value] at h
  have v:=congrArg Fin.val h
  change p%9=0 at v
  rcases hp.2 9 (Nat.dvd_of_mod_eq_zero v) with zero|whole
  · omega
  · have div:3∣p:=by rw [←whole];decide
    rcases hp.2 3 div with a|b <;> omega

/-- On the cyclic label group of order nine, six remains exactly optimal
across all biadditive tables and all additive fiber groups. -/
theorem maximum :
    BilinearSharp.Achievable (Fin 9) (Fin 9) 9 6 ∧
    ∀ (C:Type v) [IntModule C] (k:Nat),BilinearSharp.Achievable (Fin 9) C 9 k→k≤6 := by
  constructor
  · obtain ⟨L,E,D,deg,free⟩:=NineExactLift.lower (⟨id,id,fun _=>rfl,fun _=>rfl⟩:NineRingLaws.Numbering (Fin 9))
    refine ⟨BilinearSharp.multiplication _,L,L,E,D,deg,?_⟩
    rintro ⟨x,y,z,w,xy,zw,xz,yz,xw,yw⟩
    exact zw (free x y z w xy xz yz xw yw)
  · rintro C _ k ⟨B,L,M,E,D,degree,free⟩
    letI:=D
    exact Nat.le_of_not_gt (fun high=>free (upper (⟨id,id,fun _=>rfl,fun _=>rfl⟩:Numbering (Fin 9) 9)
      cyclic_non_elementary B L M E (fun i=>Nat.le_trans (by omega : 7≤k) (degree i))))

#print axioms maximum
#print axioms upper
end Ramsey552.BilinearNine
