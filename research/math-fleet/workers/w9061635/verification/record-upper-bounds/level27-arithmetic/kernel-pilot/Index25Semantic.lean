import Index25RowsProof
import PrefixCertificateSound
import PrefixClassCoverage
import ExplicitRecordUpper

namespace WilsonCRT

theorem smallSubsets_length {cap k acc : ℕ} {xs ys : List ℕ}
    (member : ys∈smallSubsets cap xs k acc) : ys.length=k := by
  induction xs generalizing k acc ys with
  | nil =>
    cases k with
    | zero =>
      by_cases ok : acc≤cap
      · have eq : ys=[] := by simpa [smallSubsets,ok] using member
        simp [eq]
      · simp [smallSubsets,ok] at member
    | succ k => simp [smallSubsets] at member
  | cons p ps ih =>
    cases k with
    | zero =>
      by_cases ok : acc≤cap
      · have eq : ys=[] := by simpa [smallSubsets,ok] using member
        simp [eq]
      · simp [smallSubsets,ok] at member
    | succ k =>
      by_cases cut : cap<acc*((p::ps).take (k+1)).prod
      · simp [smallSubsets,cut] at member
      · simp only [smallSubsets,if_neg cut,List.mem_append] at member
        rcases member with left | right
        · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp left
          simpa only [List.length_cons] using congrArg Nat.succ (ih hz)
        · exact ih right

end WilsonCRT

namespace WilsonIndex25Certificate
open Finset WilsonCRT WilsonPrefixCertificate WilsonPrefixKernel OMA.S_oeis_a059958
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def hiCutoff (s : ℕ) : ℕ := ([223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101] : List ℕ).getD s 0

theorem tail_formula : ∀s : Fin 23,
    tailFloor s = ∏p∈primesThrough (hiCutoff s)\primesThrough 79,p := by decide +kernel

theorem prefix_formula : permitted.tail.toFinset=(primesThrough 79).erase 2 := by decide +kernel

theorem interval_card : ∀s : Fin 23,
    (primesThrough (hiCutoff s)\primesThrough 79).card+s.val=26 := by decide +kernel

theorem interval_order : ∀s : Fin 23,79≤hiCutoff s := by decide +kernel

theorem row_coverage :
    allRows.map Entry.primes =
      (List.range 22).flatMap (fun i =>
        (smallSubsets (upper*(upper+1)) permitted.tail i (2*tailFloor (i+1))).map (List.cons 2)) :=
  by decide +kernel

private theorem permitted_prime (p : ℕ) (hp : p∈permitted) : p.Prime := by
  have check : permitted.all (fun q => decide q.Prime)=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check p hp)

private theorem trial_prime (p : ℕ) (hp : p∈trial) : p.Prime := by
  have check : trial.all (fun q => decide q.Prime)=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check p hp)

private theorem trial_domain (N : ℕ) : Covered trial N := by
  apply covered_of_list_all_primes (H:=137)
  · have check : trial.all (fun q => decide (q≤137))=true := by decide +kernel
    exact fun p hp => of_decide_eq_true (List.all_eq_true.mp check p hp)
  · have full : ∀q : Fin 138,q.val.Prime → q.val∈trial := by decide +kernel
    exact fun p hp prime => full ⟨p,by omega⟩ prime

/-- Every prefix row has an independently reflected count rejection. The
coverage theorem accounts for every possible actual prefix intersection. -/
theorem no_level26_through_witness {m : ℕ} (pos : 1≤m) (small : m≤upper) :
    (m*(m+1)).primeFactors.card<26 := by
  have fcard : (primesThrough 79).card=22 := by decide +kernel
  apply no_count_of_prefix_classes (k:=26) (lo:=79) (U:=upper) (by decide)
    permitted.tail prefix_formula (by decide +kernel) hiCutoff
  · intro s hs
    exact interval_order ⟨s,by omega⟩
  · intro s hs
    exact interval_card ⟨s,by omega⟩
  · intro s spos ssmall ys member r rpos rupper mass roots
    have slt : s<23 := by omega
    have length : ys.length=s-1 := smallSubsets_length member
    have present : 2::ys∈allRows.map Entry.primes := by
      rw [row_coverage]
      apply List.mem_flatMap.mpr
      refine ⟨s-1,List.mem_range.mpr (by omega),?_⟩
      apply List.mem_map.mpr
      refine ⟨ys,?_,rfl⟩
      have matchTail := tail_formula ⟨s,slt⟩
      change tailFloor s=(∏p∈primesThrough (hiCutoff s)\primesThrough 79,p) at matchTail
      simpa only [show s-1+1=s by omega,matchTail] using member
    obtain ⟨e,found,equal⟩ := List.mem_map.mp present
    have elength : e.primes.length=s := by
      rw [equal,List.length_cons,length]
      omega
    have checked : e.check 26 upper (tailFloor e.primes.length) permitted trial=true :=
      List.all_eq_true.mp all_verified e found
    apply entry_sound e permitted_prime trial_prime (by decide +kernel) (trial_domain _) checked rpos rupper
    · rw [elength,tail_formula ⟨s,slt⟩,equal,List.prod_cons]
      exact mass
    · intro p hp
      exact roots p (equal ▸ hp)
  · exact pos
  · exact small

theorem wilson_at_twenty_five : a 25=base 25-1 := by
  obtain ⟨positive,lower⟩ := Record23.least_spec 25
  have small : a 25≤upper := WilsonUpper.upper_25.1
  have count := no_level26_through_witness positive small
  apply (Record23.eq_iff_exact 25).mpr
  change ((a 25)*((a 25)+1)).primeFactors.card=25
  change 25≤((a 25)*((a 25)+1)).primeFactors.card at lower
  omega

#print axioms row_coverage
#print axioms no_level26_through_witness
#print axioms wilson_at_twenty_five
end WilsonIndex25Certificate
