import Init

namespace MathFleet.W406.Prime103Divisors

def obligations : List Nat :=
  [123,171,185,187,205,225,247,253,255,301,303,343,371,375,381,411,451,495,507,511,
   513,515,561,603,687,763,765,767,903,1015,1023,1027,1207,1375,1501,1503,1527,
   1535,1807,2031,2047,2055,2415,2751,3003,3007,3055,4063,4095,6111,8127]

def bank : List Nat := [3,5,7,11,13,17,19,23,31]
private def witnesses : List Nat := [303,185,301,451,767,1207,1501,2047,3007]

private theorem remove_one {d : Nat} {xs : List Nat} (inside : d∈xs) :
    ∃ ys : List Nat, xs.length = ys.length+1 ∧ ∀ e∈xs, e≠d → e∈ys := by
  induction xs with
  | nil => simp at inside
  | cons x xs ih =>
    by_cases eq : d=x
    · subst x
      refine ⟨xs,rfl,?_⟩
      intro e he different
      exact (List.mem_cons.mp he).resolve_left different
    · obtain ⟨ys,len,keep⟩ := ih ((List.mem_cons.mp inside).resolve_left eq)
      refine ⟨x::ys,by simp only [List.length_cons]; omega,?_⟩
      intro e he different
      rcases List.mem_cons.mp he with rfl | tail
      · simp
      · exact List.mem_cons_of_mem _ (keep e tail different)

private theorem lower (qs ds : List Nat) (independent : qs.Pairwise (fun a b => Nat.gcd a b = 1))
    (cover : ∀ q∈qs, ∃ d∈ds, 1<d ∧ d∣q) : qs.length ≤ ds.length := by
  induction qs generalizing ds with
  | nil => simp
  | cons q tail ih =>
    obtain ⟨separate,others⟩ := List.pairwise_cons.mp independent
    obtain ⟨d,hd,large,dq⟩ := cover q (by simp)
    obtain ⟨rest,len,keep⟩ := remove_one hd
    have bound : tail.length ≤ rest.length := by
      apply ih rest others
      intro r hr
      obtain ⟨e,he,pos,er⟩ := cover r (List.mem_cons_of_mem q hr)
      have different : e ≠ d := by
        intro eq
        subst e
        have divides := Nat.dvd_gcd dq er
        rw [separate r hr] at divides
        have small : d ≤ 1 := Nat.le_of_dvd (by decide) divides
        omega
      exact ⟨e,keep e he different,pos,er⟩
    simp only [List.length_cons]
    omega

private theorem covers_bank :
    obligations.all (fun q => bank.any (fun d => decide (1<d ∧ d<q ∧ d∣q))) = true := by
  decide +kernel

theorem sufficient {q : Nat} (member : q∈obligations) :
    ∃ d∈bank, 1<d ∧ d<q ∧ d∣q := by
  obtain ⟨d,hd,test⟩ := List.any_eq_true.mp (List.all_eq_true.mp covers_bank q member)
  exact ⟨d,hd,of_decide_eq_true test⟩

theorem minimal (ds : List Nat) (covers : ∀ q∈obligations, ∃ d∈ds, 1<d ∧ d∣q) :
    9 ≤ ds.length := by
  have independent : witnesses.Pairwise (fun a b => Nat.gcd a b=1) := by decide +kernel
  have contained : witnesses.all (fun q => decide (q∈obligations)) = true := by decide +kernel
  exact lower witnesses ds independent (fun q h =>
    covers q (of_decide_eq_true (List.all_eq_true.mp contained q h)))

#print axioms sufficient
#print axioms minimal
end MathFleet.W406.Prime103Divisors

