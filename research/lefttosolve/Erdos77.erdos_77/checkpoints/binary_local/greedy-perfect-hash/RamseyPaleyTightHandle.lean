prelude
import RamseyPaleyUniversalHandle
import RamseyPaleyAutomatonBounds

namespace Erdos77PaleyTight

open Erdos77PaleyBase Erdos77PaleyCompression Erdos77TripleEnergy Erdos77PaleyUniversal

/-- An exact rational approximation to Lovász's pentagon representation, obtained from
p/q=785465/143796 and (p²−2pq, 2pq, −2q², −2q², 2pq). -/
private def value (k : Nat) : Int :=
  ([391061815945,225893450280,-41354579232,-41354579232,225893450280] : List Int)[k%5]?.getD 0
private def row (i j : Nat) : Int :=
  if i<5 then (if j<5 then value (j+5-i) else 0)
  else if i=5 then (if 5≤j && j<10 then value j else 0)
  else if i=6 then (if 10≤j && j<15 then value j else 0) else 0
private def D : Int := 258405448095918251819473
private def M : Int := 760139558041
private def U : Int := 2447651535877124874612727
private def handle (j : Nat) : Int := if j<5 then D else M*value j

private theorem cert :
    (List.range 7).all (fun i => decide (total 15 (fun j => row i j*row i j)=D) &&
      decide (total 15 (fun j => handle j*row i j)=D*M) &&
      (List.range 7).all (fun k => smallHit i k || decide (total 15 (fun j => row i j*row k j)=0)))=true := by
  decide +kernel

private def exactHandle : Handle where
  row := row
  handle := handle
  D := D
  M := M
  U := U
  positive := by decide
  diagonal i hi := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp cert i (List.mem_range.mpr hi))).1).1
  height i hi := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp cert i (List.mem_range.mpr hi))).1).2
  zero i hi k hk raw := by
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp cert i (List.mem_range.mpr hi))).2 k (List.mem_range.mpr hk)
    simpa [raw] using h
  length := by decide +kernel

theorem optimal_code_upper (s n : Nat) (W : Nat → Nat → Nat)
    (valid : ∀ a, a<n → ∀ j, j<s → W a j∈outside)
    (separate : ∀ a, a<n → ∀ b, b<n → a≠b → ∃ j, j<s ∧ hit (W a j) (W b j)=false) :
    (n:Int)*577812147698766807757681^s ≤ 2447651535877124874612727^s :=
  all_lengths exactHandle s n W valid separate

/-- The upper and constructive lower exponential bases are enclosed in a
rational interval of width 2·10⁻²⁵. The finite lower estimate includes factor 2. -/
theorem lower_and_width (n : Nat) :
    42360679774997896964091736^n ≤ 2*((10^25)^n*Erdos77PaleyAutomaton.count n) ∧
    2447651535877124874612727*10^25 < 42360679774997896964091738*577812147698766807757681 :=
  ⟨Erdos77PaleyAutomaton.rate_lower _ _ _ (by decide) (by decide) (by decide) n,by decide⟩

end Erdos77PaleyTight
#print axioms Erdos77PaleyTight.optimal_code_upper
#print axioms Erdos77PaleyTight.lower_and_width
