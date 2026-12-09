import ExactHigherWitnesses
import ResidualSieve
import HigherPrimeFloors

namespace WilsonNewTable
open Finset OMA.S_oeis_a059958

/-- At any level, the known upper witness settles every larger index in the
registered high-record problem. -/
private theorem earlier_of_record_upper {k m w : ℕ} (upper : a k ≤ w) (after : w < m) :
    ∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card=k ∧
      (∀ p ∈ S,p.Prime) ∧ (∏ p ∈ S,p) ∣ r*(r+1) := by
  obtain ⟨pos,count⟩ := Record23.least_spec k
  change k ≤ ((a k)*(a k+1)).primeFactors.card at count
  obtain ⟨S,sub,size⟩ := Finset.exists_subset_card_eq count
  exact ⟨a k,pos,upper.trans_lt after,S,size,fun p hp => (Nat.mem_primeFactors.mp (sub hp)).1,
    (Finset.prod_dvd_prod_of_subset S _ id sub).trans ((a k)*(a k+1)).prod_primeFactors_dvd⟩

theorem known_upper_family (i : Fin 11) :
    let upper : Fin 11 → ℕ := ![11633946302454493380,63802619805897502530,1891859025782808017649,52947359934592422422045,1471233513262814351458485,18278792879853273930993830,852499239793154549137029410,9678050031986329941647106329,10554943949396025018696859470,9482179937586374370789191935179,167794296636709341357863056769894]
    a (i.val+24) ≤ upper i ∧ base (i.val+24) ≤ upper i+1 := by
  fin_cases i
  · exact upper_exact_24.2
  · exact upper_exact_25.2
  · exact upper_exact_26.2
  · exact upper_exact_27.2
  · exact upper_exact_28.2
  · exact upper_exact_29.2
  · exact upper_exact_30.2
  · exact upper_exact_31.2
  · exact upper_exact_32.2
  · exact upper_exact_33.2
  · exact upper_exact_34.2

theorem finite_window_necessary (i : Fin 11) (m : ℕ) (pos : 1 ≤ m)
    (overshoot : i.val+25 ≤ (m*(m+1)).primeFactors.card)
    (first : ¬∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card=i.val+24 ∧
      (∀ p ∈ S,p.Prime) ∧ (∏ p ∈ S,p) ∣ r*(r+1)) :
    let lower : Fin 11 → ℕ := ![1800000000000000000,18000000000000000000,180000000000000000000,1601991297602767695658,16725280171580233835800,177792166982737481308293,2003615966030675297856330,22932432907404912775664091,268417245403886075431841150,3164592651606078362870770337,38628776202971785578467849921]
    let upper : Fin 11 → ℕ := ![11633946302454493380,63802619805897502530,1891859025782808017649,52947359934592422422045,1471233513262814351458485,18278792879853273930993830,852499239793154549137029410,9678050031986329941647106329,10554943949396025018696859470,9482179937586374370789191935179,167794296636709341357863056769894]
    lower i < m ∧ m ≤ upper i := by
  constructor
  · by_contra! le
    fin_cases i
    · have reject := WilsonCRT.no_25_through_residual_window pos le
      omega
    · have reject := WilsonCRT.no_26_through_residual_window pos le
      omega
    · have reject := WilsonCRT.no_27_through_residual_window pos le
      omega
    · have reject := WilsonCRT.lower_window_27 pos le
      omega
    · have reject := WilsonCRT.lower_window_28 pos le
      omega
    · have reject := WilsonCRT.lower_window_29 pos le
      omega
    · have reject := WilsonCRT.lower_window_30 pos le
      omega
    · have reject := WilsonCRT.lower_window_31 pos le
      omega
    · have reject := WilsonCRT.lower_window_32 pos le
      omega
    · have reject := WilsonCRT.lower_window_33 pos le
      omega
    · have reject := WilsonCRT.lower_window_34 pos le
      omega
  · by_contra! after
    exact first (earlier_of_record_upper (known_upper_family i).1 after)

#print axioms known_upper_family
#print axioms finite_window_necessary
end WilsonNewTable
