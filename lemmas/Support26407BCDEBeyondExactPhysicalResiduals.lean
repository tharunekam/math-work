prelude
import Support26407BCDEBeyondExactPhysical
import Support26407BCDEFullChain

namespace Support26407BCDEBeyondExactPhysicalResiduals
open Support26407BCDEBeyondExactPhysical Repeated41TailEulerOvershoot Support26407PredecessorForcing

/-- Both residuals start from the ordinary 34-prime core and the same two suppliers. -/
def shared := Support26407BCDEFullChain.core ++ [137437872127,289075604863]

private theorem same_entries {V K : List Nat} (vn : V.Nodup) (kn : K.Nodup)
    (toK : V.all (fun p => decide (p∈K)) = true)
    (toV : K.all (fun p => decide (p∈V)) = true) : V.Perm K :=
  (List.perm_ext_iff_of_nodup vn kn).mpr (fun p => ⟨
    fun hp => of_decide_eq_true (List.all_eq_true.mp toK p hp),
    fun hp => of_decide_eq_true (List.all_eq_true.mp toV p hp)⟩)

/-- Sorted complete support of the recorded depth-seven residual 1. -/
def residual1 : List Nat := [3,5,7,13,127,163,1303,3301,3361,8191,26407,131071,262111,524221,524287,671743,4194271,13520383,13676287,13770751,16777183,90424351,108163063,440532991,1375555903,1762653631,2147483647,2242911067,2258403163,2751458011,3524263927,7414796863,14101229047,46297267711,137437872127,289075604863,1804423130623,7540667007253,22539944026111,1183701573688687,1943744487578623,316587363632509951,606055205728607743]

theorem recorded1 : (shared ++ [1804423130623,7540667007253,22539944026111,1183701573688687,1943744487578623,316587363632509951,606055205728607743]).Perm residual1 := by
  apply same_entries <;> decide +kernel

theorem shape1 : residual1.length = 43 ∧ residual1.Nodup ∧ residual1.Pairwise (· < ·) := by decide +kernel

theorem power1 : 2^306 ∣ numerator residual1 ∧ ¬ 2^(306+1) ∣ numerator residual1 :=
  by decide +kernel

theorem reject1 {V : List Nat} {a b seed : Nat} (perm : V.Perm residual1) :
    ¬Support V (2^a) (41^b) seed :=
  reject perm power1 (by decide +kernel)

/-- Sorted complete support of the recorded depth-seven residual 2. -/
def residual2 : List Nat := [3,5,7,13,127,163,1303,3301,3361,8191,26407,131071,262111,524221,524287,671743,4194271,13520383,13676287,13770751,16777183,90424351,108163063,440532991,1375555903,1762653631,2147483647,2242911067,2258403163,2751458011,3524263927,7414796863,14101229047,46297267711,137437872127,289075604863,1804423130623,7540667007253,22539944026111,1309527737575843,1943744487578623,15549955900628983,46161896180547583]

theorem recorded2 : (shared ++ [1804423130623,7540667007253,22539944026111,1309527737575843,1943744487578623,15549955900628983,46161896180547583]).Perm residual2 := by
  apply same_entries <;> decide +kernel

theorem shape2 : residual2.length = 43 ∧ residual2.Nodup ∧ residual2.Pairwise (· < ·) := by decide +kernel

theorem power2 : 2^338 ∣ numerator residual2 ∧ ¬ 2^(338+1) ∣ numerator residual2 :=
  by decide +kernel

theorem reject2 {V : List Nat} {a b seed : Nat} (perm : V.Perm residual2) :
    ¬Support V (2^a) (41^b) seed :=
  reject perm power2 (by decide +kernel)

#print axioms reject1
#print axioms reject2
end Support26407BCDEBeyondExactPhysicalResiduals
