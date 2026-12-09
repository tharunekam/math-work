import NestedFiniteBankEscape
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.Wilson

/-! Every sufficiently large prime q≡3 modulo 4 occurs as the exact least
multiplier of a second nested obstruction with divisor 4 on arbitrarily large
primes in the registered 25-mask progression. -/

namespace SierpinskiNestedEscape

private theorem mask_at_factorial {p : ℕ} (one : p ≡ 1 [MOD (127 : ℕ).factorial]) :
    p%278460=1 ∧ original.all (fun z => z.2.testBit (p%z.1))=true := by
  have mainclass := one.of_dvd (show 278460 ∣ (127 : ℕ).factorial by decide +kernel)
  constructor
  · exact mainclass
  · have seed' : original.all (fun z => decide (1<z.1 ∧ z.1≤127) && z.2.testBit 1)=true := by
      decide +kernel
    apply List.all_eq_true.mpr
    intro row mem
    obtain ⟨dims,bit⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp seed' row mem)
    have sizes : 1<row.1 ∧ row.1≤127 := of_decide_eq_true dims
    have congr := one.of_dvd (Nat.dvd_factorial (by omega : 0<row.1) sizes.2)
    change p%row.1=1%row.1 at congr
    rw [Nat.mod_eq_of_lt sizes.1] at congr
    simpa only [congr] using bit

/-- The fixed divisor 4 has least multiplier exactly q on infinitely many
masked primes. Wilson supplies a specific reduced Dirichlet class. -/
theorem exact_least_multipliers {q : ℕ} (primeQ : q.Prime) (largeQ : 127<q)
    (residueQ : q%4=3) (bound : ℕ) :
    ∃ p : ℕ, p.Prime ∧ bound<p ∧ p%278460=1 ∧
      original.all (fun z => z.2.testBit (p%z.1))=true ∧
      4 ∣ q*p+1 ∧ 5*q ∣ p+4 ∧
      ∀ s : ℕ, 0<s → 4 ∣ s*p+1 → 5*s ∣ p+4 → q ≤ s := by
  let F := (q-1).factorial
  let A := 5*F
  let r := 1+A
  have fpos : 0<F := Nat.factorial_pos _
  have apos : 0<A := Nat.mul_pos (by decide) fpos
  have wilson : ((F : ℕ) : ZMod q) = -1 :=
    (Nat.prime_iff_fac_equiv_neg_one (by omega : q≠1)).mp primeQ
  have divq : q ∣ F+1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,wilson,neg_add_cancel]
  have forward : 5*q ∣ r+4 := by
    obtain ⟨t,ht⟩ := divq
    refine ⟨t,?_⟩
    calc
      r+4 = 5*(F+1) := by dsimp [r,A]; ring
      _ = 5*q*t := by rw [ht]; ring
  have rA : r.Coprime A := by simp [r]
  have rq : r.Coprime q := by
    apply Nat.Coprime.symm
    apply primeQ.coprime_iff_not_dvd.mpr
    intro divides
    have both : q ∣ r+4 := (show q ∣ 5*q from dvd_mul_left _ _).trans forward
    have small := Nat.le_of_dvd (by decide : 0<4) ((Nat.dvd_add_iff_right divides).mpr both)
    omega
  have cop : r.Coprime (A*q) := Nat.coprime_mul_iff_right.mpr ⟨rA,rq⟩
  obtain ⟨p,large,prime,pc⟩ := Nat.forall_exists_prime_gt_and_modEq bound
    (Nat.mul_pos apos primeQ.pos).ne' cop
  have rone : r ≡ 1 [MOD A] := by
    change (1+A)%A=1%A
    simp
  have pone := (pc.of_dvd (show A ∣ A*q from ⟨q,rfl⟩)).trans rone
  have fa : F ∣ A := dvd_mul_left _ _
  have ft : (127 : ℕ).factorial ∣ F := Nat.factorial_dvd_factorial (by omega)
  obtain ⟨base,masks⟩ := mask_at_factorial (pone.of_dvd (ft.trans fa))
  have fourfac : 4 ∣ F := Nat.dvd_factorial (by decide) (by omega)
  have four : p ≡ 1 [MOD 4] := pone.of_dvd (fourfac.trans fa)
  have fwd : 4 ∣ q*p+1 := by
    have congr : q*p+1 ≡ q+1 [MOD 4] := by simpa only [Nat.mul_one] using (four.mul_left q).add_right 1
    have div : 4 ∣ q+1 := by omega
    exact Nat.modEq_zero_iff_dvd.mp (congr.trans (Nat.modEq_zero_iff_dvd.mpr div))
  have d : 5*q ∣ A*q := ⟨F,by dsimp [A]; ring⟩
  have rev : 5*q ∣ p+4 := Nat.modEq_zero_iff_dvd.mp
    (((pc.of_dvd d).add_right 4).trans (Nat.modEq_zero_iff_dvd.mpr forward))
  refine ⟨p,prime,large,base,masks,fwd,rev,?_⟩
  intro s sp first second
  by_contra! smaller
  have sf : s ∣ F := Nat.dvd_factorial sp (by omega)
  have reduction := pone.of_dvd (show 5*s ∣ A from mul_dvd_mul_left 5 sf)
  have atOne : 5*s ∣ 5 := Nat.modEq_zero_iff_dvd.mp
    ((reduction.add_right 4).symm.trans (Nat.modEq_zero_iff_dvd.mpr second))
  have small := Nat.le_of_dvd (by decide : 0<5) atOne
  have eqn : s=1 := by omega
  rw [eqn,Nat.one_mul] at first
  have impossible : 4 ∣ 2 := Nat.modEq_zero_iff_dvd.mp
    ((four.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr first))
  omega

end SierpinskiNestedEscape
