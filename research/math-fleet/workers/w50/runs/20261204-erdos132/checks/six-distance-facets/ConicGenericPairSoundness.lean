import ConicGenericMeasuredChart
import ConicGenericBankSoundness

namespace Erdos132.ConicGeneric
open Erdos132.RealRootCover (Coeffs val val_mul val_agree)
open Erdos132.ConicFrame (Diagram)
open Erdos132.ConicSpokes (val_sub)
open Erdos132.ConicReduction (Reduction valid reduction_sound)

theorem nonzero_guard (t : ℝ) (bad : List Coeffs) (p : Coeffs) (r : Reduction)
    (free : ∀ j,j<bad.length → val t (bad.getD j [])≠0)
    (linked : tied p r=true) (verified : valid bad r=true) : val t p≠0 := by
  obtain ⟨rv,one⟩:=Bool.and_eq_true_iff.mp linked
  intro h
  have raw : val t r.raw=0:=(val_agree t _ _ rv).trans h
  have root:=reduction_sound t bad r free verified raw
  have value:=val_agree t _ _ one
  rw [root] at value
  simp [val] at value

theorem compatible_measurements (C : Diagram) (a b : Entry) (t z x y u v : ℝ)
    (ca : entryOK C a=true) (cb : entryOK C b=true)
    (m : Measures C a.chart.word t z x y) (n : Measures C b.chart.word t z u v) :
    val t (incompatible C a b)=0 := by
  obtain ⟨ca₁,ca₂⟩:=Bool.and_eq_true_iff.mp ca
  obtain ⟨cb₁,cb₂⟩:=Bool.and_eq_true_iff.mp cb
  have xy:=coordinates_of_chart C a.chart t z x y ca₁ m
  have uv:=coordinates_of_chart C b.chart t z u v cb₁ n
  cases ha : a.fate <;> cases hb : b.fate <;> try simp only [incompatible,ha,hb,val]
  case candidate.candidate i j =>
    simp only [fateOK,ha,decide_eq_true_eq] at ca₂
    simp only [fateOK,hb,decide_eq_true_eq] at cb₂
    have h:=measured_new_numerator C a t z x y xy m i ca₂.1 ca₂.2
    have k:=measured_new_numerator C b t z u v uv n j cb₂.1 cb₂.2
    rw [val_sub,val_mul,val_mul,val_mul,val_mul,h,k]
    ring

theorem four_indices_impossible (n : Nat) (pairs : List (Nat × Nat))
    (cert : atMostThree n pairs) (f : Fin 4 → Fin n) (unique : Function.Injective f)
    (fits : ∀ a b : Fin 4,a≠b → clashAt pairs (f a) (f b)=false) : False := by
  have h:=cert (f 0) (f 1) (f 2) (f 3)
    (unique.ne (by decide)) (unique.ne (by decide)) (unique.ne (by decide))
    (unique.ne (by decide)) (unique.ne (by decide)) (unique.ne (by decide))
  rw [fits 0 1 (by decide),fits 0 2 (by decide),fits 0 3 (by decide),
    fits 1 2 (by decide),fits 1 3 (by decide),fits 2 3 (by decide)] at h
  contradiction

end Erdos132.ConicGeneric
#print axioms Erdos132.ConicGeneric.nonzero_guard
#print axioms Erdos132.ConicGeneric.compatible_measurements
#print axioms Erdos132.ConicGeneric.four_indices_impossible
