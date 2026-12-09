prelude
import Support26407PredecessorForcing
import Repeated41TailEulerOvershoot
import Support26407BCDETailTPP
import Support26407BCDETailTPN
import Support26407BCDETailTNNYes
import Support26407BCDETailTNNNo
import Support26407BCDETailPJHUPYesYes
import Support26407BCDETailPJHUPYesNo
import Support26407BCDETailPJHUPNo
import Support26407BCDETailPJHUN
import Support26407BCDETailPJHN
import Support26407BCDETailPNN
import Support26407BCDETailL

namespace Support26407BCDETailConsequences
open Support26407PredecessorForcing Support26407PackingMass

/-- The Y anchors, the four BCDE primes and the ten preceding forced primes,
together with the fixed support. -/
def core : List Nat := Repeated41TailEulerOvershoot.fixed ++
    [26407, 131071, 262111, 524287, 524221, 671743, 4194271, 13520383, 13676287, 13770751, 16777183, 90424351, 108163063, 440532991, 1762653631, 2147483647, 2242911067, 2258403163, 2751458011, 3524263927, 7414796863]

private theorem contradict_row {V K A : List Nat} {u v seed : Nat}
    (h : Support V u v seed) {row : Support26407FirstCheck.Row} {pure : Bool}
    (cert : Support26407BranchValues.Checked K (K ++ A) row pure)
    (kn : K.Nodup) (known : K ⊆ V) (absent : ∀ p ∈ A, p ∉ V) : False :=
  Support26407PredecessorPhysical.contradict cert h.distinct kn known absent
    h.binaryFloor h.otherFloor h.ordinary h.child h.unique h.seedExclusive
    h.binaryCongruence h.squareFree h.balance

/-- Force 14101229047 by splitting its putative absence on possible suppliers. -/
theorem force14101229047 {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (base : core ⊆ V) : 14101229047 ∈ V := by
  apply Classical.byContradiction
  intro hn14101229047
  by_cases hp1375555903 : 1375555903 ∈ V
  · by_cases hp11005767103 : 11005767103 ∈ V
    · apply contradict_row h Support26407BCDETailTPP.checked (by decide +kernel) (add_known (add_known base hp1375555903) hp11005767103)
      intro p hp
      exact (List.not_mem_nil hp).elim
    · have hn11005767103 := hp11005767103
      apply contradict_row h Support26407BCDETailTPN.checked (by decide +kernel) (add_known base hp1375555903)
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hn14101229047
      · exact hn11005767103
  · have hn1375555903 := hp1375555903
    by_cases hp1762431001 : 1762431001 ∈ V
    · apply contradict_row h Support26407BCDETailTNNYes.checked (by decide +kernel) (add_known base hp1762431001)
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      exact hn14101229047
    · have hn1762431001 := hp1762431001
      apply contradict_row h Support26407BCDETailTNNNo.checked (by decide +kernel) base
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hn1375555903
      · exact hn1762431001

/-- Once 14101229047 is present, absence of 1375555903 contradicts every supplier case. -/
theorem force1375555903 {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (base : core ⊆ V) (hp14101229047 : 14101229047 ∈ V) : 1375555903 ∈ V := by
  apply Classical.byContradiction
  intro hn1375555903
  by_cases hp1762431001 : 1762431001 ∈ V
  · by_cases hp11005767103 : 11005767103 ∈ V
    · by_cases hp14099448007 : 14099448007 ∈ V
      · by_cases hp370378118731 : 370378118731 ∈ V
        · by_cases hp46297267711 : 46297267711 ∈ V
          · apply contradict_row h Support26407BCDETailPJHUPYesYes.checked (by decide +kernel) (add_known (add_known (add_known (add_known (add_known (add_known base hp14101229047) hp1762431001) hp11005767103) hp14099448007) hp370378118731) hp46297267711)
            intro p hp
            exact (List.not_mem_nil hp).elim
          · have hn46297267711 := hp46297267711
            apply contradict_row h Support26407BCDETailPJHUPYesNo.checked (by decide +kernel) (add_known (add_known (add_known (add_known (add_known base hp14101229047) hp1762431001) hp11005767103) hp14099448007) hp370378118731)
            intro p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            subst p
            exact hn46297267711
        · have hn370378118731 := hp370378118731
          apply contradict_row h Support26407BCDETailPJHUPNo.checked (by decide +kernel) (add_known (add_known (add_known (add_known base hp14101229047) hp1762431001) hp11005767103) hp14099448007)
          intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          subst p
          exact hn370378118731
      · have hn14099448007 := hp14099448007
        apply contradict_row h Support26407BCDETailPJHUN.checked (by decide +kernel) (add_known (add_known (add_known base hp14101229047) hp1762431001) hp11005767103)
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst p
        exact hn14099448007
    · have hn11005767103 := hp11005767103
      apply contradict_row h Support26407BCDETailPJHN.checked (by decide +kernel) (add_known (add_known base hp14101229047) hp1762431001)
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      exact hn11005767103
  · have hn1762431001 := hp1762431001
    apply contradict_row h Support26407BCDETailPNN.checked (by decide +kernel) (add_known base hp14101229047)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hn1375555903
    · exact hn1762431001

/-- Adding 11005767103 to both forced primes makes the known Euler product
strictly larger than two. -/
theorem omit11005767103 {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (base : core ⊆ V) (hp14101229047 : 14101229047 ∈ V)
    (hp1375555903 : 1375555903 ∈ V) : 11005767103 ∉ V := by
  intro hp11005767103
  have hf : 0 < exceptionalFloor := by decide +kernel
  apply Repeated41TailEulerOvershoot.excess (Nat.lt_of_lt_of_le hf h.binaryFloor)
    (Nat.lt_of_lt_of_le hf h.otherFloor) V (core ++ [14101229047,1375555903,11005767103])
    (fun q hq => Nat.lt_trans Nat.zero_lt_one (h.ordinary q hq).1.1)
    (by decide +kernel) _ (by decide +kernel) h.balance
  exact add_known (add_known (add_known base hp14101229047) hp1375555903) hp11005767103

/-- The final supplier is forced after the first two memberships. -/
theorem force46297267711 {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (base : core ⊆ V) (hp14101229047 : 14101229047 ∈ V) (hp1375555903 : 1375555903 ∈ V) : 46297267711 ∈ V := by
  apply Classical.byContradiction
  intro hn46297267711
  apply contradict_row h Support26407BCDETailL.checked (by decide +kernel) (add_known (add_known base hp14101229047) hp1375555903)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact hn46297267711

/-- All four tail consequences follow from the preceding ten-prime chain. -/
theorem consequences {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (base : core ⊆ V) : 14101229047 ∈ V ∧ 1375555903 ∈ V ∧
      11005767103 ∉ V ∧ 46297267711 ∈ V := by
  have first := force14101229047 h base
  have second := force1375555903 h base first
  exact ⟨first, second, omit11005767103 h base first second,
    force46297267711 h base first second⟩

#print axioms force14101229047
#print axioms force1375555903
#print axioms omit11005767103
#print axioms force46297267711
#print axioms consequences

end Support26407BCDETailConsequences
