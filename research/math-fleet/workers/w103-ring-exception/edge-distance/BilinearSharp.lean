import BilinearTable
import PrimeProductMaximum
import FieldWindowCore

/-! At ring orders 2p the full-table degree bound is sharp even if all
biadditive tables and all additive fiber groups are allowed. -/
namespace Ramsey552.BilinearSharp
open Lean.Grind PrincipalColors BilinearTable FieldProductMaximum BoundaryInfinite
universe u v

local instance {p:Nat} [NeZero p] : CommRing (Fin 2 × Fin p) := ProductRingCore.structureOn (Fin 2) (Fin p)

def Achievable (A:Type u) (C:Type v) [IntModule A] [IntModule C] (q k:Nat):Prop :=
  ∃ (B:Map A C) (L M:Fin q→A) (E:Fin q→Fin q→Prop) (D:DecidableRel E),
    (∀ i,k≤(List.finRange q).countP (fun j=>@decide (E i j) (D i j))) ∧ ¬Repeated B L M E

def multiplication (A:Type u) [CommRing A]:Map A A where
  value x y:=x*y
  add_left _ _ _:=by grind
  add_right _ _ _:=by grind

theorem attained {p:Nat} [NeZero p] (hp:NaturalPrime p) :
    Achievable (Fin 2×Fin p) (Fin 2×Fin p) (2*p) (p+1) := by
  obtain ⟨L,E,D,degree,free⟩:=(PrimeProductMaximum.sharp hp).1
  refine ⟨multiplication _,L,L,E,D,degree,?_⟩
  rintro ⟨x,y,z,w,xy,zw,xz,yz,xw,yw⟩
  exact zw (free x y z w xy xz yz xw yw)

/-- An upper bound uniform over the fiber group, the biadditive map, both
label maps, and the potentially directed class mask. -/
def NoHigher (p:Nat) [NeZero p] : Prop :=
  ∀ (C:Type u) [IntModule C] (B:Map (Fin 2×Fin p) C) (L M:Fin (2*p)→Fin 2×Fin p)
    (E:Fin (2*p)→Fin (2*p)→Prop) [DecidableRel E] (k:Nat),p+1<k →
    (∀ i,k≤(List.finRange (2*p)).countP (fun j=>decide (E i j))) → Repeated B L M E

theorem prime {p:Nat} [NeZero p] (big:2<p) (hp:NaturalPrime p) : PrimeProductMaximum.SharpAt p ∧ NoHigher.{u} p := by
  refine ⟨PrimeProductMaximum.sharp hp,?_⟩
  intro C _ B L M E _ k hm deg
  let N:=FieldProductMaximum.numbering (⟨id,id,fun _=>rfl,fun _=>rfl⟩:Numbering (Fin p) p)
  have coprime:Nat.gcd 2 p=1 := by
    rcases hp.2 _ (Nat.gcd_dvd_right 2 p) with one|all
    · exact one
    · have le:=Nat.le_of_dvd (by decide : 0<2) (Nat.gcd_dvd_left 2 p)
      omega
  exact full_bound N (by omega) (fun r hr d=>FieldWindowCore.coprime_split (u:=2) (v:=p)
    (by decide) (by omega) coprime hr) B L M E (by omega) deg

theorem maximum {p:Nat} [NeZero p] (big:2<p) (hp:NaturalPrime p) :
    Achievable (Fin 2×Fin p) (Fin 2×Fin p) (2*p) (p+1) ∧
    ∀ (C:Type u) [IntModule C] (k:Nat),Achievable (Fin 2×Fin p) C (2*p) k→k≤p+1 := by
  refine ⟨attained hp,?_⟩
  rintro C _ k ⟨B,L,M,E,D,degree,free⟩
  letI:=D
  exact Nat.le_of_not_gt (fun high=>free ((prime big hp).2 C B L M E k high degree))

theorem infinitely_many (K:Nat) : ∃ p,∃ pos:NeZero p,K<2*p ∧ NaturalPrime p ∧
    @PrimeProductMaximum.SharpAt p pos ∧ @NoHigher.{u} p pos := by
  obtain ⟨p,large,hp⟩:=large_prime (K+2)
  letI : NeZero p:=⟨by omega⟩
  exact ⟨p,inferInstance,by omega,hp,prime (by omega) hp⟩

#print axioms attained
#print axioms maximum
#print axioms prime
#print axioms infinitely_many
end Ramsey552.BilinearSharp
