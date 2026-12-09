import CatalogProof

namespace CheckedCatalogInterface
open CatalogModel

def H1 : Prop :=
  ∃ search : ℕ → ℕ → ℕ → List (ℕ × List ℕ),
    (∀ B lower, search 0 B lower = [(B, [])]) ∧
    (∀ n B lower, search (n+1) B lower =
      (B, []) :: ((List.range' lower (B-lower)).filter
        (fun p => decide (p.Prime ∧ p+1 ∣ B))).flatMap
        (fun p => (search n (B/(p+1)*p) (p+1)).map (fun z => (z.1, p :: z.2)))) ∧
    (∀ slots B lower C : ℕ, ∀ ps : List ℕ, 0 < B → 3 ≤ lower →
    ((C, ps) ∈ search slots B lower ↔
      ps.length ≤ slots ∧ (∀ p ∈ ps, p.Prime ∧ lower ≤ p) ∧
      ps.Pairwise (· < ·) ∧ C * (ps.map (fun p => 1 + p)).prod = B * ps.prod))

theorem solution : H1 := by
  refine ⟨supportCatalog, ?_, ?_, supportCatalog_list_iff⟩
  · intro B lower
    rfl
  · intro n B lower
    rfl

#print axioms solution
end CheckedCatalogInterface
