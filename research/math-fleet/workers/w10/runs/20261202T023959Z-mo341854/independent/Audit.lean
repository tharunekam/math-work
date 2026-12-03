import Proof

theorem audit_exact :
    ∀ n k : ℕ, n ^ 2 = 1 + k * (k + 1) / 2 →
      ∃ (M : Fin k → Matrix (Fin n) (Fin n) ℂ) (o : {p : Fin k × Fin k // p.1 < p.2} → Bool),
        (∀ i, M i * M i = 1) ∧ LinearIndependent ℂ (OMA.S_mo_341854.products M o) ∧
          Submodule.span ℂ (Set.range (OMA.S_mo_341854.products M o)) = ⊤ :=
  OMA.solution

#check @OMA.solution
#print axioms OMA.solution
#print axioms audit_exact
