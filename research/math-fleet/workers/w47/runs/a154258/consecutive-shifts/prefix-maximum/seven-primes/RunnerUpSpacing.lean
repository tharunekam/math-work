module
prelude
public import LeastBasesProof
import Init.ByCases
import Init.RCases
@[expose] public section
namespace SunA154258.ConsecutiveShifts.RunnerUpSpacing
open SunA154258.ConsecutiveShifts.PrimeObstructions
open SunA154258.ConsecutiveShifts.ShortPrime
open SunA154258.ConsecutiveShifts.LeastBases

def allResidues : List Nat := [11,97,131,167,187]

def Fits (r : Report) (b : Nat) : Prop := ∀ d ∈ r.sample.offsets, OddPrime (b+d)

theorem necessary (r : Report) (hr : r∈reports) (b : Nat) (hb : Fits r b) :
    b%210 ∈ r.residues := by
  have minimum := least_base r hr b hb
  have lower := (example_sizes r.sample (List.get_mem _ _)).2.2
  exact (residues_iff r hr _ (Nat.mod_lt _ (by decide))).1
    (sieve_of_primes _ b (by omega) hb)

theorem unique_family (r s : Report) (hr : r∈reports) (hs : s∈reports) (b : Nat)
    (fitR : Fits r b) (fitS : Fits s b) : r = s := by
  have tab : reports.all (fun x => reports.all (fun y => x.sampleIndex == y.sampleIndex ||
      x.residues.all (fun a => decide (a ∉ y.residues)))) = true := by decide +kernel
  have v := List.all_eq_true.mp (List.all_eq_true.mp tab r hr) s hs
  simp only [Bool.or_eq_true_iff, beq_iff_eq] at v
  have same : r.sampleIndex = s.sampleIndex := by
    rcases v with id | disjoint
    · exact id
    · exact False.elim ((of_decide_eq_true
        (List.all_eq_true.mp disjoint _ (necessary r hr b fitR))) (necessary s hs b fitS))
  have fixed (t : Report) (ht : t ∈ reports) : t = reports.get t.sampleIndex := by
    simp only [reports,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl <;> rfl
  exact (fixed r hr).trans ((congrArg (fun i => reports.get i) same).trans (fixed s hs).symm)

theorem global_residues (r : Report) (hr : r∈reports) (b : Nat) (hb : Fits r b) :
    b%210 ∈ allResidues := by
  have table : reports.all (fun s => s.residues.all (fun a => decide (a ∈ allResidues))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table r hr) _ (necessary r hr b hb))

/-- Two different nonexceptional starting sites have distance at least 20. -/
theorem gap_at_least_twenty (r s : Report) (hr : r∈reports) (hs : s∈reports)
    (b c : Nat) (small : b<c) (fitR : Fits r b) (fitS : Fits s c) : 20 ≤ c-b := by
  have table : allResidues.all (fun a => (List.range 20).all (fun k =>
      decide (k=0 ∨ (a+k)%210 ∉ allResidues))) = true := by decide +kernel
  by_cases gap : 20 ≤ c-b
  · exact gap
  · have prev := List.all_eq_true.mp table _ (global_residues r hr b fitR)
    have obstruct := of_decide_eq_true (List.all_eq_true.mp prev (c-b) (List.mem_range.mpr (by omega)))
    have add : b+(c-b)=c := by omega
    have align : (b%210+(c-b))%210 = c%210 := by rw [Nat.mod_add_mod, add]
    rcases obstruct with zero | out
    · omega
    · rw [align] at out
      exact False.elim (out (global_residues s hs c fitS))

#print axioms unique_family
#print axioms gap_at_least_twenty
end SunA154258.ConsecutiveShifts.RunnerUpSpacing
