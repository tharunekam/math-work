import Mathlib

/- Requires WindowCandidateSemantics, WindowTokenAccounting, WindowRowFacts
   and WindowSelectedRows. -/
open scoped BigOperators

namespace FleetCertificate

def windowPrepared (f : ℕ → ℚ) (ps : List ℕ) (cs : List Choice) : List WindowRow :=
  (windowSuffixes (windowOrder (cs.map (windowMakeRow f ps)))).2

theorem windowChoice_exponent {c : Choice} {r : ℕ} (value : c.value = r)
    (cost : c.oddPart = FleetOddTerminalCost.oddCost r) :
    c.dyadicExponent = (r+1).factorization 2 := by
  let d := FleetOddTerminalCost.oddCost r
  have dp : 0 < d := FleetOddTerminalCost.oddCost_pos r
  have p : 0 < 2 ^ c.dyadicExponent * d := Nat.mul_pos (by positivity) dp
  change c.oddPart * 2 ^ c.dyadicExponent - 1 = r at value
  rw [cost,Nat.mul_comm] at value
  change 2 ^ c.dyadicExponent * d - 1 = r at value
  have form : 2 ^ c.dyadicExponent * d = r + 1 := by omega
  have exact_form : 2 ^ (r+1).factorization 2 * d = r + 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (r+1) 2
  have same := Nat.eq_of_mul_eq_mul_right dp (form.trans exact_form.symm)
  apply le_antisymm
  · by_contra! lt
    have impossible := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr lt
    omega
  · by_contra! lt
    have impossible := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr lt
    omega

structure WindowRowsData (E : Finset ℕ) (f : ℕ → ℚ) (rows : List WindowRow) : Prop where
  valid : windowSuffixValid rows
  unique : (rows.map (fun r => r.choice.value)).Nodup
  cover : ∀ q ∈ E, ∃ r ∈ rows, r.choice.value = q
  nonnegative : ∀ r ∈ rows, 0 ≤ r.gain
  matching : ∀ r ∈ rows, r.choice.value ∈ E →
    r.choice.oddPart = FleetOddTerminalCost.oddCost r.choice.value ∧
    r.choice.dyadicExponent = (r.choice.value+1).factorization 2 ∧
    r.gain = (((r.choice.value : ℚ)+1) / r.choice.value) *
      FleetSeparableTokenBound.primeWeight f r.choice.value /
      FleetSeparableTokenBound.primeWeight f (FleetOddTerminalCost.oddCost r.choice.value)

theorem window_prepared_values (f : ℕ → ℚ) (ps : List ℕ) (cs : List Choice) :
    ((windowPrepared f ps cs).map (fun r => r.choice.value)).Perm (cs.map Choice.value) := by
  simpa only [windowPrepared, List.map_map, Function.comp_def, WindowRow.tag, windowMakeRow]
    using (windowPriced_tags f ps cs).map (fun x => x.1.value)

theorem window_prepared_exponents (f : ℕ → ℚ) (ps : List ℕ) (cs : List Choice) :
    ((windowPrepared f ps cs).map (fun r => r.choice.dyadicExponent)).sum =
      (cs.map Choice.dyadicExponent).sum := by
  simpa only [windowPrepared,List.map_map,Function.comp_def,WindowRow.tag,windowMakeRow]
    using ((windowPriced_tags f ps cs).map (fun x => x.1.dyadicExponent)).sum_eq

theorem windowRow_gain_nonnegative (f : ℕ → ℚ) (nonnegative : ∀ q, 0 ≤ f q)
    (ps : List ℕ) (c : Choice) : 0 ≤ (windowMakeRow f ps c).gain := by
  have prod : ∀ xs : List ℕ, 0 ≤ (xs.map f).prod := by
    intro xs
    induction xs with
    | nil => simp
    | cons a as ih => exact mul_nonneg (nonnegative a) ih
  change 0 ≤ ((((c.value : ℚ)+1) / c.value) * f c.value /
    ((windowTokenTake c.oddPart ps).map f).prod)
  exact div_nonneg (mul_nonneg (div_nonneg (by positivity) (by positivity)) (nonnegative _)) (prod _)

theorem window_prepared_data (E : Finset ℕ) (f : ℕ → ℚ) (ps : List ℕ) (cs : List Choice)
    (one : ∀ q, 1 ≤ f q) (tokens : ∀ q ∈ ps, q.Prime) (primes : ∀ q ∈ E, q.Prime)
    (spent : FleetTerminalWindow.oddSpend E ∣ ps.prod) (unique : (cs.map Choice.value).Nodup)
    (cover : ∀ q ∈ E, ∃ c ∈ cs, c.value = q ∧ c.oddPart = FleetOddTerminalCost.oddCost q) :
    WindowRowsData E f (windowPrepared f ps cs) := by
  classical
  let rows := windowPrepared f ps cs
  have perm := window_prepared_values f ps cs
  have represent : ∀ r ∈ rows, ∃ c ∈ cs, (windowMakeRow f ps c).tag = r.tag := by
    intro r hr
    have tag : r.tag ∈ ((cs.map (windowMakeRow f ps)).map WindowRow.tag) :=
      (windowPriced_tags f ps cs).mem_iff.mp (List.mem_map.mpr ⟨r,hr,rfl⟩)
    obtain ⟨row,made,eq⟩ := List.mem_map.mp tag
    obtain ⟨c,hc,make_eq⟩ := List.mem_map.mp made
    exact ⟨c,hc,by simpa only [make_eq] using eq⟩
  refine ⟨(windowSuffixes_facts _).1,perm.nodup_iff.mpr unique,?_,?_,?_⟩
  · intro q hq
    obtain ⟨c,hc,cq,_⟩ := cover q hq
    have vin := perm.mem_iff.mpr (List.mem_map.mpr ⟨c,hc,cq⟩)
    exact List.mem_map.mp vin
  · intro r hr
    obtain ⟨c,_,tag⟩ := represent r hr
    have eq : (windowMakeRow f ps c).gain = r.gain := congrArg Prod.snd tag
    exact eq ▸ windowRow_gain_nonnegative f (fun q => zero_le_one.trans (one q)) ps c
  · intro r hr hq
    obtain ⟨c,hc,tag⟩ := represent r hr
    have choice : c = r.choice := congrArg Prod.fst tag
    have gain : (windowMakeRow f ps c).gain = r.gain := congrArg Prod.snd tag
    obtain ⟨real_choice,real_member,real_value,real_cost⟩ := cover r.choice.value hq
    have same : c = real_choice := window_map_injective_on Choice.value cs unique
      c hc real_choice real_member ((congrArg Choice.value choice).trans real_value.symm)
    have oddpart : r.choice.oddPart = FleetOddTerminalCost.oddCost r.choice.value := by
      exact (congrArg Choice.oddPart choice.symm).trans
        ((congrArg Choice.oddPart same).trans real_cost)
    refine ⟨oddpart,windowChoice_exponent rfl oddpart,?_⟩
    have divides : FleetOddTerminalCost.oddCost r.choice.value ∣ ps.prod :=
      (Finset.dvd_prod_of_mem FleetOddTerminalCost.oddCost hq).trans spent
    have prime := primes _ hq
    have wt : FleetSeparableTokenBound.primeWeight f r.choice.value = f r.choice.value := by
      have singleton := FleetSeparableTokenBound.primeWeight_eq_of_prime_tokens f
        [r.choice.value] r.choice.value (by simp) (by simpa using prime)
      simpa using singleton
    rw [←gain,choice]
    change _ * f r.choice.value / ((windowTokenTake r.choice.oddPart ps).map f).prod = _
    rw [oddpart,window_cost_price ps tokens f _ divides,wt]

end FleetCertificate
