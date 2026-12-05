import PrimeInvolution
import PrimeInverseLabels

namespace Ramsey552.PrimeResidue
open Lean.Grind PivotTrace PrimeInvolution

theorem unit {p : Nat} [NeZero p] (big : 1<p) (prime : PrimeRuler.PrimeDivisor p)
    (x : Fin p) (nz:x≠0) : ∃ y,x*y=1 := by
  have nonzero:x.val≠0:=fun h=>nz (Fin.ext (by simpa using h))
  let y:=PrimeInverseLabels.inverse big prime x
  have div:=PrimeInverseLabels.inverse_pair big prime nonzero
  change (p:Int)∣(x.val:Int)*y.val-1 at div
  have eq:=Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd div)
  refine ⟨y,Fin.ext ?_⟩
  change (x.val*y.val)%p=1%p
  exact Int.ofNat_inj.mp (by simpa [Int.natCast_mul] using eq)

theorem scalar {p : Nat} [NeZero p] (big : 2<p) (prime : PrimeRuler.PrimeDivisor p)
    (k : Fin p) (nz:k≠0) (B : Matrix (Fin p) (Fin p)) (t:=List.finRange p)
    (st : t=List.finRange p)
    (square : ∀i j,mul t B B i j=(k*k)*delta i j)
    (columns : ∀j,total t (fun i=>B i j)=k) (traceZero : trace t B=0) :
    ∀i j,B i j=k*delta i j := by
  subst t
  let t:=List.finRange p
  obtain ⟨u,hu⟩:=unit (by omega) prime k nz
  have two_ne:(2:Fin p)≠0 := by
    intro eq
    have vv:=congrArg Fin.val eq
    change 2%p=0%p at vv
    rw [Nat.mod_eq_of_lt big,Nat.zero_mod] at vv;omega
  obtain ⟨v,hv⟩:=unit (by omega) prime 2 two_ne
  let Y : Matrix (Fin p) (Fin p):=fun i j=>u*B i j
  have sq (i j:Fin p) : mul t Y Y i j=delta i j := by
    have ex (z:Fin p) : Y i z*Y z j=(u*u)*(B i z*B z j) := by dsimp [Y];grind +ring
    unfold mul;rw [congr t ex,scale]
    change (u*u)*mul t B B i j=_
    rw [square];grind +ring
  have co (j:Fin p) : total t (fun i=>Y i j)=1 := by
    change total t (fun i=>u*B i j)=1
    rw [scale,columns];grind +ring
  have tr : trace t Y=0 := by
    unfold trace;rw [show (fun i=>Y i i)=(fun i=>u*B i i) from rfl,scale]
    change u*trace t B=0;rw [traceZero];grind +ring
  have no (m:Nat) (pos:0<m) (smaller:m<t.length) : (OfNat.ofNat m : Fin p)≠0 := by
    simp [t] at smaller
    intro eq;have vv:=congrArg Fin.val eq
    change m%p=0%p at vv;rw [Nat.mod_eq_of_lt smaller,Nat.zero_mod] at vv;omega
  have p0 : (OfNat.ofNat t.length : Fin p)=0 := by
    apply Fin.ext
    change t.length%p=0%p
    simp [t]
  have go:=rigidity (unit (by omega) prime) t (List.nodup_finRange _) (fun i=>List.mem_finRange i)
    0 no p0 v hv Y sq co tr
  intro i j;have e:=go i j
  change u*B i j=delta i j at e
  grind +ring

#print axioms unit
#print axioms scalar
end Ramsey552.PrimeResidue
