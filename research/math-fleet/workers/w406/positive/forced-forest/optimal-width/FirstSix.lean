import MathFleet.W406.NecessaryCutoff

/-! All six immediate successors of TheBarLab's registered finite prime-43
row are necessary for every witness family. W43, W36 and W114 contributed
the historical trace. The local prices below use their horizon-free bounds. -/
open Finset
namespace MathFleet.W406.UnavoidableFirstRow
open MathFleet.W114 MathFleet.W406.ForcedForest

private theorem edgeAt {F : Family} {b c D z k j p : ℕ} {X U : Finset ℕ}
    (h : Edges F b c D X z) (hU : U ∈ X.powerset) (hk : 1 ≤ k) (hj : j ≤ c)
    (pow : 2^k ≤ p+1) (value : candidate k j U = p)
    (lower : b < p) (upper : p < z) (prime : Nat.Prime p)
    (outside : p ∉ ({23,137,547} : Finset ℕ)) :
    F p (c-j) (D*2^k) (insert p (X \ U)) := by
  let ki : Fin ((z+1).log2+1) := ⟨k,Nat.lt_succ_of_le
    ((Nat.le_log2 (Nat.succ_ne_zero z)).2 (le_trans pow (by omega)))⟩
  let ji : Fin (c+1) := ⟨j,by omega⟩
  have out := h ki ji U hU
  dsimp only at out
  change 1 ≤ k → b < candidate k j U → candidate k j U < z →
    Nat.Prime (candidate k j U) → candidate k j U ∉ ({23,137,547}:Finset ℕ) →
    F (candidate k j U) (c-j) (D*2^k) (insert (candidate k j U) (X \ U)) at out
  rw [value] at out
  exact out hk lower upper prime outside

theorem necessarySix {F : Family} (hr : Row F 43 2 16777216 {13,19,31,43}) :
    F 47 1 268435456 {13,19,31,43,47} ∧
    F 61 2 33554432 {13,19,43,61} ∧
    F 71 0 134217728 {13,19,31,43,71} ∧
    F 103 2 134217728 {19,31,43,103} ∧
    F 113 1 33554432 {13,31,43,113} ∧
    F 127 2 2147483648 {13,19,31,43,127} := by
  rcases hr with terminal | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel :
      ¬ 2*(3^(2+1)*(∏ f∈({13,19,31,43}:Finset ℕ),f)) ≤ 16777216) terminal)
  have tail (h : z ≤ 127) : 8/(3*((2:ℚ)^7-2)) ≤ 8/(3*((2:ℚ)^e-2)) :=
    mersennePrice (m:=7) row (le_trans h (by decide)) (by decide +kernel) (by decide)
  have charge (h : z ≤ 127) :
      2*(2/(191-1):ℚ) + 2/(151-1) + 2/(991-1) + 2/(1117-1) ≤
      (2:ℚ)*rate + ∑ f∈({13,19,31,43}:Finset ℕ),cost f := by
    have a191 := ForcedPrice.horizonFree (k:=6) (j:=1) (q:=191) (U:=∅)
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by decide +kernel) (Or.inl (by decide))
    have a151 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=151) (U:={19})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by decide +kernel) (Or.inr ⟨19,by decide⟩)
    have a991 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=991) (U:={31})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by decide +kernel) (Or.inr ⟨31,by decide⟩)
    have a1117 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=1117) (U:={13,43})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by decide +kernel) (Or.inr ⟨13,by decide⟩)
    norm_num [Finset.sum_insert] at a191 a151 a991 a1117 ⊢
      <;> linarith only [a191, a151, a991, a1117]
  have cut : 127 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have e47 := edgeAt (k:=4) (j:=1) (p:=47) (U:=∅) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) (by decide +kernel) (by decide)
  have n47 : F 47 1 268435456 {13,19,31,43,47} := by
    rw [show ({13,19,31,43,47}:Finset ℕ) = insert 47 (({13,19,31,43}:Finset ℕ) \ (∅:Finset ℕ)) by decide]
    exact e47
  have e61 := edgeAt (k:=1) (j:=0) (p:=61) (U:={31}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) (by decide +kernel) (by decide)
  have n61 : F 61 2 33554432 {13,19,43,61} := by
    rw [show ({13,19,43,61}:Finset ℕ) = insert 61 (({13,19,31,43}:Finset ℕ) \ ({31}:Finset ℕ)) by decide]
    exact e61
  have e71 := edgeAt (k:=3) (j:=2) (p:=71) (U:=∅) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) (by decide +kernel) (by decide)
  have n71 : F 71 0 134217728 {13,19,31,43,71} := by
    rw [show ({13,19,31,43,71}:Finset ℕ) = insert 71 (({13,19,31,43}:Finset ℕ) \ (∅:Finset ℕ)) by decide]
    exact e71
  have e103 := edgeAt (k:=3) (j:=0) (p:=103) (U:={13}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) (by decide +kernel) (by decide)
  have n103 : F 103 2 134217728 {19,31,43,103} := by
    rw [show ({19,31,43,103}:Finset ℕ) = insert 103 (({13,19,31,43}:Finset ℕ) \ ({13}:Finset ℕ)) by decide]
    exact e103
  have e113 := edgeAt (k:=1) (j:=1) (p:=113) (U:={19}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) (by decide +kernel) (by decide)
  have n113 : F 113 1 33554432 {13,31,43,113} := by
    rw [show ({13,31,43,113}:Finset ℕ) = insert 113 (({13,19,31,43}:Finset ℕ) \ ({19}:Finset ℕ)) by decide]
    exact e113
  have e127 := edgeAt (k:=7) (j:=0) (p:=127) (U:=∅) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) (by decide +kernel) (by decide)
  have n127 : F 127 2 2147483648 {13,19,31,43,127} := by
    rw [show ({13,19,31,43,127}:Finset ℕ) = insert 127 (({13,19,31,43}:Finset ℕ) \ (∅:Finset ℕ)) by decide]
    exact e127
  exact ⟨n47, n61, n71, n103, n113, n127⟩

end MathFleet.W406.UnavoidableFirstRow
