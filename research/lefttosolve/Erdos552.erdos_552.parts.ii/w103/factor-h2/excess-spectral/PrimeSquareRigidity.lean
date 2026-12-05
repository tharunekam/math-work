import PrimePowerAlgebra

/-! A loopless matrix on p indices over F_p having a nonzero constant column sum
inherits cyclic translation invariance from its square. -/
namespace Ramsey552.PrimeSquareRigidity
open Lean.Grind PivotTrace PrimeInvolution PrimeWalkTrace PrimeCirculantPower PrimePowerAlgebra
variable {p:Nat} [NeZero p]

theorem square_root (big:2<p) (odd:p%2=1) (prime:PrimeRuler.PrimeDivisor p)
    (A:Matrix (Fin p) (Fin p)) (k:Fin p) (nz:k≠0)
    (columns:∀j,total (List.finRange p) (fun i=>A i j)=k)
    (loopless:∀i,A i i=0) (circ:Circulant (mul (List.finRange p) A A)) : Circulant A := by
  let t:=List.finRange p
  have nd:t.Nodup:=List.nodup_finRange _
  have full (i:Fin p):i∈t:=List.mem_finRange i
  let H:=power t A p
  let h:=k^p
  let B:=mul t A A
  have off (i j:Fin p) (ne:i≠j):mul t H H i j=0 := by
    have eq:mul t H H=power t B p := by
      rw [power_square t nd full A p]
      change mul t (power t A p) (power t A p)=power t A (2*p)
      rw [power_add t nd full,show p+p=2*p by omega]
    rw [eq];exact diagonal (by omega) prime B circ i j ne
  have col (j:Fin p):total t (fun i=>H i j)=h:=column_power t nd full A k columns p j
  have sq (i j:Fin p):mul t H H i j=(h*h)*delta i j := by
    by_cases eq:i=j
    · subst i
      have tag (u:Fin p):mul t H H u j=if u=j then mul t H H j j else 0 := by
        by_cases e:u=j
        · subst u;simp
        · rw [off _ _ e,if_neg e]
      have cc:=column_product t H H h h col col j
      rw [congr t tag,PrimePivot.marker t j _ nd (full j)] at cc
      simp [cc,delta,Lean.Grind.Fin.mul_one]
    · rw [off _ _ eq];simp [delta,eq];grind +ring
  have tr: trace t H=0:=trace_prime (by omega) prime t nd full A loopless
  obtain ⟨u,hu⟩:=PrimeResidue.unit (by omega) prime k nz
  have inv (n:Nat):k^n*u^n=1 := by
    induction n with
    | zero => rw [Lean.Grind.Fin.pow_zero,Lean.Grind.Fin.pow_zero];grind +ring
    | succ n ih => rw [Lean.Grind.Fin.pow_succ,Lean.Grind.Fin.pow_succ];grind +ring
  have nh:h≠0 := by
    intro zero
    have v:=inv p;change h*u^p=1 at v
    rw [zero,Lean.Grind.Fin.zero_mul] at v
    have vv:=congrArg Fin.val v
    change 0%p=1%p at vv;rw [Nat.zero_mod,Nat.mod_eq_of_lt (by omega)] at vv;omega
  have hs:=PrimeResidue.scalar big prime h nh H t rfl sq col tr
  have multiple (i j:Fin p):power t B ((p+1)/2) i j=h*A i j := by
    rw [power_square t nd full A,show 2*((p+1)/2)=p+1 by omega,power]
    change total t (fun u=>A i u*H u j)=_
    have ex (u:Fin p):A i u*H u j=h*(A i u*delta u j) := by rw [hs];grind +ring
    rw [congr t ex,scale]
    change h*mul t A delta i j=h*A i j
    rw [diag_right t nd full]
  have cp:=power_circulant B circ ((p+1)/2)
  intro i j a
  have same:power t B ((p+1)/2) (i+a) (j+a)=power t B ((p+1)/2) i j:=cp i j a
  rw [multiple,multiple] at same
  obtain ⟨w,hw⟩:=PrimeResidue.unit (by omega) prime h nh
  grind +ring

#print axioms square_root
end Ramsey552.PrimeSquareRigidity
