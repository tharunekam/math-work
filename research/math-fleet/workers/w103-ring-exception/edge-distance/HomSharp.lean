import LargePrimeRows
import BilinearSharp

/-! The high-prime density bound is attained at equality infinitely often,
even when the rows may be chosen independently and translated separately. -/
namespace Ramsey552.HomSharp
open Lean.Grind PrincipalColors FiniteGroupImages GroupScalar AffineTranslation BoundaryInfinite

local instance {p:Nat} [NeZero p] : CommRing (Fin 2×Fin p):=ProductRingCore.structureOn (Fin 2) (Fin p)

def Achievable (A:Type u) [IntModule A] (q k:Nat):Prop:=
  ∃ (rows:Fin q→Morphism A) (L r s:Fin q→A) (E:Fin q→Fin q→Prop) (D:DecidableRel E),
    (∀i,k≤(List.finRange q).countP (fun j=>@decide (E i j) (D i j))) ∧
    ¬ Witness (translate (fun i j=>(rows i).fn (L j)) r s) E

theorem attained {p:Nat} [NeZero p] (prime:NaturalPrime p):
    Achievable (Fin 2×Fin p) (2*p) (p+1):=by
  obtain ⟨L,E,D,deg,free⟩:=(PrimeProductMaximum.sharp prime).1
  let row (i:Fin (2*p)):Morphism (Fin 2×Fin p):=⟨fun x=>L i*x,by grind,fun _ _=>by grind⟩
  refine ⟨row,L,fun _=>0,fun _=>0,E,D,deg,?_⟩
  have table:translate (fun i j=>(row i).fn (L j)) (fun _=>0) (fun _=>0)=(fun i j=>L i*L j):=by
    funext i j
    simp only [translate,row]
    grind
  rw [table]
  rintro ⟨x,y,z,w,xy,zw,xz,yz,xw,yw⟩
  exact zw (free x y z w xy xz yz xw yw)

/-- Uniform over all finite abelian fiber groups of order 2p, independent
row endomorphisms, labels, translations, and directed class masks. -/
theorem upper {p k:Nat} (prime:NaturalPrime p) (big:2<p) {A:Type u} [IntModule A]
    (N:Numbering A (2*p)) (ok:Achievable A (2*p) k):k≤p+1:=by
  obtain ⟨rows,L,r,s,E,D,deg,free⟩:=ok
  letI:=D
  apply Nat.le_of_not_gt
  intro large
  have gcd:Nat.gcd 2 p=1:=by
    rcases prime.2 _ (Nat.gcd_dvd_right 2 p) with one|all
    · exact one
    · have cap:=Nat.le_of_dvd (by decide : 0<2) (Nat.gcd_dvd_left 2 p);omega
  have nonpower (e:Nat):2*p≠p^e:=FieldWindowCore.coprime_split (by decide) (by omega) gcd prime
  have mult:=Nat.mul_lt_mul_of_pos_left (show 2*p+2<2*k by omega) (show 0<p by omega)
  have eq:p*(2*p+2)=p*(2*p)+2*p:=by grind
  exact free (LargePrimeRows.witness N prime (Nat.dvd_mul_left _ _) nonpower (Nat.le_refl p)
    rows L r s E (by omega) (by omega) deg)

theorem maximum {p:Nat} [NeZero p] (prime:NaturalPrime p) (big:2<p):
    Achievable (Fin 2×Fin p) (2*p) (p+1) ∧
    ∀ (A:Type u) [IntModule A] (_:Numbering A (2*p)) (k:Nat),Achievable A (2*p) k→k≤p+1:=
  ⟨attained prime,fun _ _ N _ ok=>upper prime big N ok⟩

#print axioms attained
#print axioms upper
#print axioms maximum
end Ramsey552.HomSharp
