import GuardedCoinBridge

namespace IndependentCoins489584.RootAssembly

open IndependentCoins489584.OneSided

/-- A persistent state cannot always admit another persistent state of
    smaller rank, or of the same rank and a smaller exponent. Lower-rank
    mask transfers may increase the exponent; the induction allows that. -/
theorem no_rank_exponent_descent (P : ℕ → ℕ → ℕ → Prop)
    (step : ∀ h e N, P h e N →
      ∃ q p M, P q p M ∧ q≤h ∧ (q=h → p<e)) :
    ∀ h e N, ¬P h e N := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h ihRank =>
    intro e
    induction e using Nat.strong_induction_on with
    | h e ihExponent =>
      intro N hP
      obtain ⟨q,p,M,hnew,hq,hdecrease⟩ := step h e N hP
      rcases lt_or_eq_of_le hq with hlt | heq
      · exact ihRank q hlt p M hnew
      · subst q
        exact ihExponent p (hdecrease rfl) M hnew

/-- The potential uses normalized units of the original binary block.
    A gate must provide an actual next ray, an admissible guard, the strict
    integer measure decrease, and a nonincreasing endpoint potential.
    This is a conditional assembly interface, not a supplied gate theorem. -/
def BudgetedCorridorStep (R : ℕ → Multiset ℕ) (k A : ℕ)
    (room : ℕ → ℕ → ℚ) : Prop :=
  ∀ h e N : ℕ, 1≤h → e+requiredDepth h≤k → 2^k≤N →
    (N:ℚ)+(2:ℚ)^k*room h (k-e)<2*A →
    (∀ t : ℕ, (R (N+t*2^e)).card≤h) →
    ∃ q p M : ℕ, 1≤q ∧ p+requiredDepth q≤k ∧ 2^k≤M ∧
      q≤h ∧ (q=h → p<e) ∧
      (M:ℚ)+(2:ℚ)^k*room q (k-p)≤(N:ℚ)+(2:ℚ)^k*room h (k-e) ∧
      ∀ t : ℕ, (R (M+t*2^p)).card≤q

theorem no_ray_of_budgeted_corridor_step
    (R : ℕ → Multiset ℕ) (k A : ℕ) (room : ℕ → ℕ → ℚ)
    (step : BudgetedCorridorStep R k A room) :
    ∀ h e N : ℕ, 1≤h → e+requiredDepth h≤k → 2^k≤N →
      (N:ℚ)+(2:ℚ)^k*room h (k-e)<2*A →
      ¬∀ t : ℕ, (R (N+t*2^e)).card≤h := by
  let P : ℕ → ℕ → ℕ → Prop := fun h e N =>
    1≤h ∧ e+requiredDepth h≤k ∧ 2^k≤N ∧
      (N:ℚ)+(2:ℚ)^k*room h (k-e)<2*A ∧
      ∀ t : ℕ, (R (N+t*2^e)).card≤h
  have descent : ∀ h e N, P h e N →
      ∃ q p M, P q p M ∧ q≤h ∧ (q=h → p<e) := by
    intro h e N hP
    obtain ⟨hh,he,hN,hroom,hray⟩ := hP
    obtain ⟨q,p,M,hq,hp,hM,hqh,hd,hpotential,hnew⟩ := step h e N hh he hN hroom hray
    refine ⟨q,p,M,?_,hqh,hd⟩
    exact ⟨hq,hp,hM,hpotential.trans_lt hroom,hnew⟩
  intro h e N hh he hN hroom hray
  exact no_rank_exponent_descent P descent h e N ⟨hh,he,hN,hroom,hray⟩

theorem guarded_corridors_of_budgeted_step
    (R : ℕ → Multiset ℕ) (k A : ℕ) (room : ℕ → ℕ → ℚ)
    (hbound : ∀ h e : ℕ, 1≤h → e+requiredDepth h≤k → room h (k-e)≤1)
    (step : BudgetedCorridorStep R k A room) : GuardedCorridors R k A := by
  intro h e N hh he hN hmargin
  apply no_ray_of_budgeted_corridor_step R k A room step h e N hh he hN
  have hreal : (N:ℚ)+(2:ℚ)^k<2*A := by exact_mod_cast hmargin
  have hprod : (2:ℚ)^k*room h (k-e)≤(2:ℚ)^k := by
    simpa using mul_le_mul_of_nonneg_left (hbound h e hh he) (by positivity : 0≤(2:ℚ)^k)
  linarith

/-- Arithmetic interface for a window-transfer lemma and a finite room
    certificate. All lengths are natural integers; only the saved normalized
    potential is rational. -/
theorem transport_corridor_potential (N M travel k : ℕ) (oldRoom newRoom : ℚ)
    (htravel : M≤N+travel)
    (hcharge : (travel:ℚ)+(2:ℚ)^k*newRoom≤(2:ℚ)^k*oldRoom) :
    (M:ℚ)+(2:ℚ)^k*newRoom≤(N:ℚ)+(2:ℚ)^k*oldRoom := by
  have hcast : (M:ℚ)≤(N:ℚ)+travel := by exact_mod_cast htravel
  linarith

theorem fractional_transfer_decreases (h e q p : ℕ)
    (hq : q≤h) (hgain : p+q+1≤e+h) : q≤h ∧ (q=h → p<e) := by
  exact ⟨hq,by omega⟩

end IndependentCoins489584.RootAssembly

#print axioms IndependentCoins489584.RootAssembly.no_rank_exponent_descent
#print axioms IndependentCoins489584.RootAssembly.no_ray_of_budgeted_corridor_step
#print axioms IndependentCoins489584.RootAssembly.guarded_corridors_of_budgeted_step
#print axioms IndependentCoins489584.RootAssembly.transport_corridor_potential
#print axioms IndependentCoins489584.RootAssembly.fractional_transfer_decreases
