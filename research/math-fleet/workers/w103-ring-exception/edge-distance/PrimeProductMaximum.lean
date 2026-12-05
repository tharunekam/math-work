import FieldProductMaximum
import BoundaryInfinite

/-! Arbitrarily large actual nonfield product rings attain the full sharp
minimum class degree. -/
namespace Ramsey552.PrimeProductMaximum
open Lean.Grind PrincipalColors FieldProductMaximum BoundaryInfinite

private theorem onto {p:Nat} (f:Fin p→Fin p) (inj:∀ a b,f a=f b→a=b) (z:Fin p):∃ b,f b=z := by
  apply Classical.byContradiction
  intro absent
  have missing:z∉(List.finRange p).map f := by
    rintro h;obtain ⟨a,_,ha⟩:=List.mem_map.mp h;exact absent ⟨a,ha⟩
  have nd:((List.finRange p).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun h eq=>h (inj _ _ eq)))
  have bound:=(List.nodup_cons.mpr ⟨missing,nd⟩).length_le_of_subset (l₂:=List.finRange p) (fun {_} _=>List.mem_finRange _)
  simp at bound
  omega

private theorem units {p:Nat} [NeZero p] (hp:NaturalPrime p) (a:Fin p) (nz:a≠0) : ∃ b,a*b=1 := by
  apply onto (fun z=>a*z) _ 1
  intro x y eq
  have congr:((a.val:Int)*x.val)%p=((a.val:Int)*y.val)%p := by
    have hh:=congrArg Fin.val eq
    change (a.val*x.val)%p=(a.val*y.val)%p at hh
    exact_mod_cast hh
  have div:(p:Int)∣(a.val:Int)*(x.val-y.val) := by
    rw [Int.mul_sub]
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp congr)
  rcases product_of_natural hp _ _ div with zero|equal
  · obtain ⟨j,hj⟩:=Int.natCast_dvd_natCast.mp zero
    have lt:=a.isLt
    have positive:a.val≠0:=fun e=>nz (Fin.ext (by simpa using e))
    have bounds:=Nat.le_of_dvd (by omega : 0<a.val) (show p∣a.val from ⟨j,hj⟩)
    omega
  · have same:=Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd equal)
    have X:=x.isLt
    have Y:=y.isLt
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at same
    exact Fin.ext (by omega)

def SharpAt (p:Nat) [NeZero p] : Prop :=
  letI:=ProductRingCore.structureOn (Fin 2) (Fin p)
  UniversalRingBound.Feasible (Product (Fin p)) (2*p) (p+1) ∧
  ∀ k,UniversalRingBound.Feasible (Product (Fin p)) (2*p) k→k≤p+1

theorem sharp {p:Nat} [NeZero p] (hp:NaturalPrime p) : SharpAt p := by
  apply maximum (⟨id,id,fun _=>rfl,fun _=>rfl⟩:Numbering (Fin p) p) _ (units hp)
  intro eq
  have e:=congrArg Fin.val eq
  change 1%p=0%p at e
  have h:=hp.1
  rw [Nat.mod_eq_of_lt (by omega),Nat.zero_mod] at e
  contradiction

theorem infinitely_many (K:Nat): ∃ p,∃ pos:NeZero p,K<2*p ∧ NaturalPrime p ∧ @SharpAt p pos := by
  obtain ⟨p,larger,hp⟩:=large_prime K
  letI:NeZero p:=⟨by have:=hp.1;omega⟩
  exact ⟨p,inferInstance,by omega,hp,sharp hp⟩

theorem order_four : SharpAt 2 := by
  apply sharp
  refine ⟨by decide,?_⟩
  intro d hd
  have le:=Nat.le_of_dvd (by decide : 0<2) hd
  by_cases z:d=0
  · subst d;simp at hd
  · omega

theorem order_six : SharpAt 3 := by
  apply sharp
  refine ⟨by decide,?_⟩
  intro d hd
  have le:=Nat.le_of_dvd (by decide : 0<3) hd
  by_cases z:d=0
  · subst d;simp at hd
  · by_cases two:d=2
    · subst d;omega
    · omega

#print axioms sharp
#print axioms infinitely_many
#print axioms order_four
#print axioms order_six
end Ramsey552.PrimeProductMaximum
