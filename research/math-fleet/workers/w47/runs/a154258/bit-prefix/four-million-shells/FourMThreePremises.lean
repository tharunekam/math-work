module

public import FourMThreeArithmetic
public import Init.Data.List.Pairwise
@[expose] public section
namespace A154258.Bits.Cert4004000.Basis.WindowPremises
private def increasing : List Nat → Bool
 | [] => true
 | [_] => true
 | a :: b :: rest => decide (a < b) && increasing (b :: rest)

private theorem strict {xs : List Nat} (h : increasing xs = true) : xs.Pairwise (· < ·) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b rest =>
      have facts : a < b ∧ increasing (b :: rest) = true := by
        simpa only [increasing,Bool.and_eq_true,decide_eq_true_eq] using h
      have tail := ih facts.2
      refine List.pairwise_cons.mpr ⟨?_,tail⟩
      intro x hx
      rcases List.mem_cons.mp hx with same|inner
      · simpa [same] using facts.1
      · exact Nat.lt_trans facts.1 ((List.pairwise_cons.mp tail).1 x inner)

theorem distinct : (rows.map Prod.fst).Nodup :=
  (strict (xs := rows.map Prod.fst) (by decide +kernel)).imp (fun h => Nat.ne_of_lt h)
#print axioms distinct
end A154258.Bits.Cert4004000.Basis.WindowPremises
