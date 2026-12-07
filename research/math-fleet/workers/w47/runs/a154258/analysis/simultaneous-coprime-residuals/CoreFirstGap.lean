module

prelude
public import CoreFirstGapLower
import Init.RCases

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace A154258.ResidueCertificate.Core.Gap443
open Nat

def residualData : Array Nat := #[41,57,65,185,201,209,219,253,261,269,271,273,329,345,353,363,379,387,397,405,413,415,417,421,429,431,433,437,439,441]
def colorData : Array Nat := #[0,10,11,11,10,13,10,13,10,1,2,10,12,10,3,10,4,10,5,10,12,11,10,6,10,7,8,13,9,10]
def residual (i : Fin 30) := residualData[i.val]!
def color (i : Fin 30) : Fin 14 := ⟨colorData[i.val]! % 14,Nat.mod_lt _ (by decide)⟩
def packingData : Array CandidateStamp := #[(4,4,2),(10,2,4),(12,4,4),(22,7,4),(46,8,5),(64,10,4),(90,11,2),(114,11,5),(172,4,7),(174,5,7),(190,8,7),(378,14,2),(386,14,4),(402,13,7)]
def packing (i : Fin 14) := packingData[i.val]!
def hittingData : Array Nat := #[3,5,7,11,19,41,269,271,353,379,397,421,431,433,439]
def hitting (i : Fin 15) := hittingData[i.val]!

private theorem step (n : Nat) : fib n≤fib (n+1) := by
  cases n with
  | zero => decide
  | succ n =>
    change (fibPair n).2 ≤ (fibPair n).1+(fibPair n).2
    omega
private theorem mono {a b : Nat} (h : a≤b) : fib a≤fib b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (step _)

private theorem indices : ∀ s : Fin 15, ∀ t : Fin 9, 2≤s.val → 2≤t.val →
    (fib s.val%2=1 ∨ fib t.val%2=1) →
    let h := fib s.val + fib t.val^2
    3≤443-h → (443-h)%2=1 → ∃ i : Fin 30, residual i = 443-h := by decide +kernel

private theorem complete {h : Nat} (allowed : Eligible h) (pos : 3≤443-h) (odd : (443-h)%2=1) :
    ∃ i : Fin 30, residual i = 443-h := by
  obtain ⟨s,t,hs,ht,par,eq⟩ := allowed
  have sb : s<15 := by
    apply Classical.byContradiction
    intro bad
    have l := mono (show 15≤s by omega)
    change 610≤fib s at l
    omega
  have tb : t<9 := by
    apply Classical.byContradiction
    intro bad
    have l := mono (show 9≤t by omega)
    change 34≤fib t at l
    have sq := Nat.mul_le_mul l l
    change 1156≤fib t*fib t at sq
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at eq
    omega
  rw [←eq] at pos odd ⊢
  exact indices ⟨s,sb⟩ ⟨t,tb⟩ hs ht par pos odd

private theorem same_color : ∀ i j : Fin 30, color i=color j → ¬Coprime (residual i) (residual j) := by
  decide +kernel

theorem packing_bound {k B : Nat} (pack : CandidateConclusion k B 443) : k≤14 := by
  obtain ⟨w,entries,pairs⟩ := pack
  have existsIdx (i : Fin k) := complete (entries i).1 (entries i).2.2.1 (entries i).2.2.2
  let row (i : Fin k) := Classical.choose (existsIdx i)
  have eq (i : Fin k) : residual (row i) = 443-w i := Classical.choose_spec (existsIdx i)
  apply fin_width (fun i => color (row i))
  intro i j same
  apply Classical.byContradiction
  intro ne
  have vals : i.val≠j.val := fun e => ne (Fin.eq_of_val_eq e)
  have cop : Coprime (443-w i) (443-w j) := by
    rcases Classical.em (i.val<j.val) with o|o
    · exact (pairs i j o).2
    · exact (pairs j i (show j.val<i.val by omega)).2.symm
  exact same_color _ _ same (by simpa only [eq] using cop)

private theorem hit_table : ∀ i : Fin 30, ∃ j : Fin 15, hitting j ∣ residual i := by decide +kernel

theorem fifteen_hit : ¬Avoids 15 443 := by
  intro avoid
  have big : ∀ j : Fin 15, 1<hitting j := by decide +kernel
  obtain ⟨h,allowed,pos,odd,avoided⟩ := avoid hitting big
  obtain ⟨i,eq⟩ := complete allowed pos odd
  obtain ⟨j,factor⟩ := hit_table i
  exact avoided j (by simpa only [eq] using factor)

theorem packing_realized : CandidateConclusion 14 402 443 :=
  conclusion_of_direct packing (by decide +kernel)

/-- The unrestricted positive odd eligible residuals at 443 have packing number 14 and hitting number 15. -/
theorem packing_transversal_gap :
    CandidateConclusion 14 402 443 ∧
    (∀ k B, CandidateConclusion k B 443 → k≤14) ∧
    Avoids 14 443 ∧ ¬Avoids 15 443 :=
  ⟨packing_realized,fun _ _ h => packing_bound h,avoids_fourteen,fifteen_hit⟩

#print axioms packing_transversal_gap
end A154258.ResidueCertificate.Core.Gap443
