import PrefixCertificateCore
import ExecutableClassSound

namespace WilsonPrefixCertificate
open Finset WilsonCRT WilsonPrefixKernel

/-- A checked row rejects every pronic root with the original minimum
completion mass. All residue-table arithmetic occurs in the closed check. -/
theorem entry_sound (e : Entry) {k U tail m : ℕ} {permitted trial : List ℕ}
    (allowedPrime : ∀p∈permitted,p.Prime)
    (trialPrime : ∀p∈trial,p.Prime) (trialSort : trial.Pairwise (·<·))
    (domain : Covered trial (m*(m+1)))
    (checked : e.check k U tail permitted trial=true)
    (positive : 1≤m) (upper : m≤U)
    (mass : e.primes.prod*tail≤m*(m+1))
    (root : ∀p∈e.primes,p∣m*(m+1)) :
    (m*(m+1)).primeFactors.card<k := by
  classical
  unfold Entry.check at checked
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨distinct,inside⟩,large⟩,before⟩,diagonal⟩,offDiagonal⟩,actual⟩ := checked
  let S := e.primes.toFinset
  let cut := e.primes.length/2
  let L := e.primes.take cut
  let R := e.primes.drop cut
  have covers : S ⊆ L.toFinset∪R.toFinset := by
    intro p hp
    have h : p∈L++R := by
      simpa only [L,R,List.take_append_drop] using List.mem_toFinset.mp hp
    rcases List.mem_append.mp h with left | right
    · exact Finset.mem_union.mpr (Or.inl (List.mem_toFinset.mpr left))
    · exact Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr right))
  have pr (p : ℕ) (hp : p∈S) : p.Prime :=
    allowedPrime p (of_decide_eq_true (List.all_eq_true.mp inside p (List.mem_toFinset.mp hp)))
  have diag (p : ℕ) (hp : p∈S) : p∣e.coeff p+1 :=
    of_decide_eq_true (List.all_eq_true.mp diagonal p (List.mem_toFinset.mp hp))
  have off (p : ℕ) (hp : p∈S) (q : ℕ) (hq : q∈S) (ne : q≠p) : p∣e.coeff q :=
    of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp offDiagonal p (List.mem_toFinset.mp hp)) q
        (List.mem_toFinset.mp hq)) ne
  have prod : e.primes.prod=∏p∈S,p := by
    simpa using (List.prod_toFinset id distinct).symm
  have lower : e.lower≤m := by
    by_contra! early
    have tooSmall := Nat.mul_le_mul (show m≤e.lower-1 by omega) (show m+1≤e.lower by omega)
    exact (Nat.not_lt_of_ge (mass.trans tooSmall)) before
  exact reject_class L R trial S e.coeff covers pr diag off prod
    (by omega) (upper.trans_lt large) (fun p hp => root p (List.mem_toFinset.mp hp))
    lower upper trialPrime trialSort domain actual

#print axioms entry_sound
end WilsonPrefixCertificate
