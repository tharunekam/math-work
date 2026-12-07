prelude
import ExceptionalDensity

namespace Rule30RawRingBalance
open Rule30PairSeparation (RuleLaw)
open Rule30FirstWrap (signedSum sign diagonal errorTerm clearRay)
open Rule30ExceptionalDensity (corrections tested)
open Rule30DiagonalCensus (oddRecord correctedHere)
open Rule30WrapPhase (weight total)

def Balanced (f:Nat→Int) : Prop :=
  ∀ k:Nat,∃ N₀:Nat,∀ N:Nat,N₀≤N → k*(signedSum f N).natAbs≤N

private theorem odd_error (x:Nat→Int→Bool) (ux:RuleLaw x) (seed:∀z:Int,x 0 z=decide (z=0))
    (m:Nat) : errorTerm (2*m+1)=0 := by
  have no:=Rule30FirstWrap.odd_first_wrap x ux seed (2*m+1) (by omega)
  have noRay:clearRay (2*m+1)≠true:=fun hz=>no
    ((Rule30FirstWrap.finite_ring_criterion x ux seed _ (by omega)).mpr
      ((Rule30FirstWrap.clearRay_iff _).mp hz))
  simp [errorTerm,noRay]

private theorem half_weight (m:Nat) : (errorTerm (2*m)).natAbs≤weight (correctedHere m) := by
  unfold errorTerm correctedHere
  split
  · exact Nat.zero_le _
  · cases clearRay (2*m) <;> cases diagonal (2*m) <;> decide

private theorem error_pairs (x:Nat→Int→Bool) (ux:RuleLaw x) (seed:∀z:Int,x 0 z=decide (z=0))
    (m:Nat) : (signedSum errorTerm (2*m)).natAbs≤corrections m := by
  induction m with
  | zero=>exact Nat.zero_le _
  | succ m ih=>
    rw [show 2*(m+1)=2*m+1+1 by omega,signedSum,odd_error x ux seed,Int.add_zero,signedSum]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ih (half_weight m))

theorem error_mass (x:Nat→Int→Bool) (ux:RuleLaw x) (seed:∀z:Int,x 0 z=decide (z=0))
    (N:Nat) : (signedSum errorTerm N).natAbs≤corrections ((N+1)/2) := by
  let m:=N/2
  by_cases ev:N%2=0
  · have a:N=2*m:=by dsimp [m];omega
    rw [a,show (2*m+1)/2=m by omega]
    exact error_pairs x ux seed m
  · have a:N=2*m+1:=by dsimp [m];omega
    rw [a,show (2*m+1+1)/2=m+1 by omega,signedSum]
    exact Nat.le_trans (Int.natAbs_add_le _ _)
      (Nat.add_le_add (error_pairs x ux seed m) (half_weight m))

theorem sparse_error (x:Nat→Int→Bool) (ux:RuleLaw x) (seed:∀z:Int,x 0 z=decide (z=0))
    (many:∀j:Nat,∃r:Nat,j≤tested (oddRecord x) r) : Balanced errorTerm := by
  intro k
  obtain ⟨M,bound⟩:=Rule30ExceptionalDensity.sparse_of_unbounded_odd x ux seed many k
  refine ⟨2*M,fun N h=>?_⟩
  have comp:=Nat.mul_le_mul_left k (error_mass x ux seed N)
  have old:=bound ((N+1)/2) (by omega)
  omega

private theorem transfer (a b e:Nat→Int) (identity:∀N,signedSum a N=2*signedSum e N-signedSum b N)
    (err:Balanced e) (other:Balanced b) : Balanced a := by
  intro k
  obtain ⟨E,hE⟩:=err (4*k)
  obtain ⟨B,hB⟩:=other (4*k)
  refine ⟨E+B,fun N h=>?_⟩
  have one:=hE N (by omega)
  have two:=hB N (by omega)
  have magnitude:=Int.natAbs_sub_le (2*signedSum e N) (signedSum b N)
  rw [Int.natAbs_mul] at magnitude
  change (2*signedSum e N-signedSum b N).natAbs ≤ 2*(signedSum e N).natAbs+(signedSum b N).natAbs at magnitude
  have bound:=Nat.mul_le_mul_left k magnitude
  rw [Nat.mul_add,←Nat.mul_assoc k 2,Nat.mul_comm k 2,Nat.mul_assoc] at bound
  rw [Nat.mul_assoc] at one two
  rw [identity]
  omega

/-- If the singleton has infinitely many odd dyadic record sites, the uncorrected ring diagonal
has zero signed bias exactly when the actual infinite-line center has zero signed bias. -/
theorem singleton_iff_raw_ring (x:Nat→Int→Bool) (ux:RuleLaw x)
    (seed:∀z:Int,x 0 z=decide (z=0))
    (many:∀j:Nat,∃r:Nat,j≤tested (oddRecord x) r) :
    Balanced (fun t=>sign (x t 0)) ↔ Balanced (fun t=>sign (diagonal t)) := by
  have original:=Rule30FirstWrap.signed_prefix x ux seed
  have reverse (N:Nat) :
      signedSum (fun t=>sign (diagonal t)) N=
        2*signedSum errorTerm N-signedSum (fun t=>sign (x t 0)) N := by
    have equal:=original N;omega
  exact ⟨transfer _ _ _ reverse (sparse_error x ux seed many),
    transfer _ _ _ original (sparse_error x ux seed many)⟩

end Rule30RawRingBalance
#print axioms Rule30RawRingBalance.error_mass
#print axioms Rule30RawRingBalance.sparse_error
#print axioms Rule30RawRingBalance.singleton_iff_raw_ring
