import MathFleet.W406.FullFuelBoundary
import MathFleet.W406.FastEndpoint
import MathFleet.W114.WitnessDerives

/-! Every proof of the registered finite-43 target has a priced cutoff
along the explicit 46-prime history. The finite-index lifting is the
edgeAt argument from W406's forced-forest proof. TheBarLab supplied the
registered rule, W43 and W36 the search, and W114 the finite derivations. -/
open Finset
namespace MathFleet.W406.FullFuel
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
open MathFleet.W406.RegisteredEndpoint MathFleet.W406.TraceRatio MathFleet.W114

private def derivable (s : Position) : Prop :=
  Derives s.remaining s.floor s.threes s.scale s.support

private def eligible (p : ℕ) : Prop :=
  1 ≤ twos (p+1) ∧ 2^(twos (p+1)) ≤ p+1 ∧ p ∉ ({23,137,547} : Finset ℕ)

private theorem eligible_at (p : ℕ) (hp : p ∈ fullWord) : eligible p := by
  have passed : fullWord.all (fun q => decide (1 ≤ twos (q+1) ∧
      2^(twos (q+1)) ≤ q+1 ∧ q ∉ ({23,137,547} : Finset ℕ))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp passed p hp)

def PricedCut (p : ℕ) (ps : List ℕ) : Prop :=
  ∃ s : Position, Run s ps ∧ s.scale < twiceK s.threes s.support ∧
    (∃ (z H e : ℕ) (cost : ℕ → ℚ) (rate : ℚ),
      Bounds s.floor s.threes s.scale s.support z H e cost rate ∧
      Edges (Derives (s.remaining-1)) s.floor s.threes s.scale s.support z) ∧
    ∀ z, Edges (Derives (s.remaining-1)) s.floor s.threes s.scale s.support z → z ≤ p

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

private theorem priced_of_loss {p : ℕ} {ps : List ℕ}
    (admissible : eligible p) (loss : EdgeLoss derivable p ps) : PricedCut p ps := by
  obtain ⟨s,k,j,U,prefix,nonterminal,prime,lower,fuel,three,sub,factor,live,lost⟩ := loss
  obtain ⟨twosEq,_,_⟩ := scalar_decode (three.trans prefix.threes_le_two)
    (fun r hr => prefix.support_factors r (sub hr)) factor
  obtain ⟨positive,power,outside⟩ := admissible
  rw [twosEq] at positive power
  have value : candidate k j U = p := by
    unfold candidate
    rw [factor]
    omega
  refine ⟨s,prefix,nonterminal,?_,?_⟩
  · cases level : s.remaining with
    | zero => omega
    | succ l =>
      change Derives s.remaining s.floor s.threes s.scale s.support at live
      rw [level] at live
      change Row (Derives l) s.floor s.threes s.scale s.support at live
      rcases live with terminal | ⟨z,H,e,cost,rate,bounds,edges⟩
      · exact ((Nat.not_le_of_lt nonterminal) terminal).elim
      · exact ⟨z,H,e,cost,rate,bounds,by simpa [level] using edges⟩
  · intro z edges
    by_contra! above
    apply lost
    exact edgeAt edges (Finset.mem_powerset.mpr sub) positive three power value lower above prime outside

/-- Interpret a lost arithmetic edge as an upper bound on every valid
cutoff at the same original priced state. -/
theorem priced_at_derivation_loss {p : ℕ} {ps : List ℕ}
    (admissible : 1 ≤ twos (p+1) ∧ 2^(twos (p+1)) ≤ p+1 ∧
      p ∉ ({23,137,547} : Finset ℕ))
    (loss : EdgeLoss (fun s => Derives s.remaining s.floor s.threes s.scale s.support) p ps) :
    PricedCut p ps :=
  priced_of_loss admissible loss

private theorem mapWithin {A B : ℕ → List ℕ → Prop} :
    ∀ {xs : List ℕ}, Within A xs →
      (∀ p ∈ xs, ∀ tail, A p tail → B p tail) → Within B xs
  | [], h, _ => h.elim
  | p :: ps, h, transform => h.elim
      (fun current => Or.inl (transform p (by simp) ps current))
      (fun earlier => Or.inr (mapWithin earlier
        (fun q member tail prop => transform q (List.mem_cons_of_mem p member) tail prop)))

/-- Every nonterminal history ending at zero fuel must lose an eligible edge
at a priced row of any witness for the registered finite-43 statement. -/
theorem registered_cutoff_of_history {s : Position} {ps : List ℕ}
    (history : NonterminalPrefixes s ps) (zero : s.remaining = 0)
    (admissible : ∀ p ∈ ps, 1 ≤ twos (p+1) ∧
      2^(twos (p+1)) ≤ p+1 ∧ p ∉ ({23,137,547} : Finset ℕ))
    (registered : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1.H2) : Within PricedCut ps := by
  have root : derivable start := hasWitness_derives (target_iff_hasWitness.mp registered)
  have lost : ¬ derivable s := by
    change ¬ Derives s.remaining s.floor s.threes s.scale s.support
    rw [zero]
    exact fun impossible => impossible
  exact mapWithin (boundary_of_lost root history lost)
    (fun p member _ loss => priced_of_loss (admissible p member) loss)

theorem registered_cutoff :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1.H2 →
    Within PricedCut fullWord :=
  registered_cutoff_of_history full_path endpoint_empty eligible_at

#print axioms registered_cutoff_of_history
#print axioms registered_cutoff
end MathFleet.W406.FullFuel
