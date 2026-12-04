import Mathlib

/- The actual support subset determines one path through the finite sweep. -/
open scoped BigOperators

namespace FleetCertificate

def windowStart (s : State) (cap : ℚ) : WindowAcc :=
  ⟨s.budget,[],0,9*s.budget,2^s.exponent,cap⟩

theorem Witness.window_finish_actual {s : State} (w : Witness s)
    (T : ℕ) (large : 3 < T) (small : T ≤ w.reserved) (need : s.needDen < s.needNum)
    (enough : s.exponent + FleetTerminalWindow.dyadicSpend
      (FleetTerminalWindow.window w.support T) ≤ huge)
    (xs : List ℕ) (unique : xs.Nodup) (represented : xs.toFinset = FleetTerminalWindow.window w.support T)
    (rem : ℕ) (paid : s.budget = FleetTerminalWindow.oddSpend
      (FleetTerminalWindow.window w.support T) * rem)
    (acc : WindowAcc) (bs : List State) (sel : acc.selected = xs)
    (add : acc.dyadic = FleetTerminalWindow.dyadicSpend (FleetTerminalWindow.window w.support T))
    (left : acc.remaining = rem) (done : windowFinish s T (cutoff s) acc = some bs) :
    ∃ b ∈ bs, Counterexample b := by
  classical
  let E := FleetTerminalWindow.window w.support T
  have skip : (acc.selected.isEmpty && decide (cutoff s < T)) = false := by
    cases h : acc.selected.isEmpty && decide (cutoff s < T) with
    | false => rfl
    | true =>
      have both : acc.selected.isEmpty = true ∧ decide (cutoff s < T) = true := by
        simpa only [Bool.and_eq_true] using h
      obtain ⟨empty,above⟩ := both
      obtain ⟨q,hq⟩ := w.window_nonempty_of_cutoff T need (of_decide_eq_true above)
      have qxs : q ∈ xs := by
        have qt : q ∈ xs.toFinset := by rw [represented]; exact hq
        simpa using qt
      rw [sel] at empty
      cases xs <;> simp_all
  let spent := s.budget / acc.remaining
  let rest := removeCost spent s.tokens
  let v := s.exponent + acc.dyadic
  have form : (if 0 < acc.remaining ∧ spent * rest.prod = s.budget ∧
      rest.prod = acc.remaining ∧ v ≤ huge then some [⟨acc.selected ++ rest,v,T⟩]
      else none) = some bs := by
    simpa only [windowFinish,skip,Bool.false_eq_true,↓reduceIte] using done
  split at form
  next check =>
    have bs_eq := Option.some.inj form
    refine ⟨⟨acc.selected ++ rest,v,T⟩,bs_eq ▸ List.mem_cons_self,?_⟩
    have prod : acc.selected.prod = ∏ r ∈ E, r := by
      rw [sel]
      simpa [represented,E] using window_list_prod (fun r : ℕ => r) xs unique
    have inside : ∀ q ∈ acc.selected, q ∈ E := by
      intro q hq
      rw [sel] at hq
      have member : q ∈ xs.toFinset := by simpa using hq
      change q ∈ FleetTerminalWindow.window w.support T
      rwa [represented] at member
    have origin : ∀ q ∈ acc.selected ++ rest, q ∈ s.tokens ∨ q ∈ w.support := by
      intro q hq
      rcases List.mem_append.mp hq with h | h
      · exact Or.inr (FleetTerminalWindow.window_mem.mp (inside q h)).1
      · exact Or.inl (windowRemove_member s.tokens spent q h)
    have rest_prod : rest.prod = rem := check.2.2.1.trans left
    have accounted : s.budget * (∏ r ∈ E, r) =
        FleetTerminalWindow.oddSpend E * (acc.selected++rest).prod := by
      rw [List.prod_append,prod,rest_prod,paid]
      ring
    have residual := w.eraseWindow T (acc.selected++rest) large small enough origin accounted
    change Counterexample ⟨acc.selected++rest,s.exponent+acc.dyadic,T⟩
    rw [add]
    exact ⟨residual⟩
  next => cases form

theorem Witness.window_actual_path {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (seed : smallPureCheck composite = true) (T m : ℕ) (rows : List WindowRow)
    (large : 3 < T) (small : T ≤ w.reserved) (need : s.needDen < s.needNum)
    (ls : ∀ r ∈ w.support, m ≤ r) (ltok : ∀ q ∈ s.tokens, m ≤ q)
    (enough : s.exponent + FleetTerminalWindow.dyadicSpend
      (FleetTerminalWindow.window w.support T) ≤ huge)
    (pay : FleetTerminalWindow.oddSpend (FleetTerminalWindow.window w.support T) ∣ s.budget)
    (data : WindowRowsData (FleetTerminalWindow.window w.support T)
      (linearWeight (linearIncrement composite T m)) rows)
    (bs : List State)
    (ok : windowSweep (windowPrune s.need) windowTake (windowFinish s T (cutoff s)) rows
      (windowStart s ((s.tokens.map (linearWeight (linearIncrement composite T m))).prod *
        ((roundedPure composite T : ℚ)/scale))) = some bs) :
    ∃ b ∈ bs, Counterexample b := by
  classical
  let E := FleetTerminalWindow.window w.support T
  let f := linearWeight (linearIncrement composite T m)
  let W := FleetSeparableTokenBound.primeWeight f
  let P := (roundedPure composite T : ℚ)/scale
  let G : ℕ → ℚ := fun r => (((r : ℚ)+1)/r) * W r / W (FleetOddTerminalCost.oddCost r)
  let yes := windowSelect E
  let ys := windowPickedValues yes rows
  let xs := ys.reverse
  let A := FleetTerminalWindow.dyadicSpend E
  let D := FleetTerminalWindow.oddSpend E
  let cap := (s.tokens.map f).prod * P
  have p_cost : windowPickedProd yes (fun r => r.choice.oddPart) rows = D :=
    window_picked_prod_finset E rows (fun r => r.choice.oddPart) FleetOddTerminalCost.oddCost
      data.unique data.cover (fun r hr hq => (data.matching r hr hq).1)
  have p_value : windowPickedProd yes (fun r => r.choice.value) rows = ∏ q ∈ E, q :=
    window_picked_prod_finset E rows _ (fun q => q) data.unique data.cover (fun _ _ _ => rfl)
  have p_succ : windowPickedProd yes (fun r => r.choice.value+1) rows = ∏ q ∈ E, (q+1) :=
    window_picked_prod_finset E rows _ (fun q => q+1) data.unique data.cover (fun _ _ _ => rfl)
  have p_gain : windowPickedProd yes WindowRow.gain rows = ∏ q ∈ E, G q :=
    window_picked_prod_finset E rows _ G data.unique data.cover
      (fun r hr hq => (data.matching r hr hq).2.2)
  have p_dyadic : windowPickedDyadic yes rows = A :=
    window_picked_dyadic_finset E rows data.unique data.cover
      (fun r hr hq => (data.matching r hr hq).2.1)
  have set : ys.toFinset = E := window_selected_set E rows data.cover
  have unique : ys.Nodup := window_map_filter_nodup (fun r : WindowRow => r.choice.value)
    yes rows data.unique
  have rev_unique : xs.Nodup := by simpa only [xs,List.nodup_reverse] using unique
  have rev_set : xs.toFinset = E := by
    ext q
    have eq : q ∈ ys.toFinset ↔ q ∈ E := by rw [set]
    simpa only [xs,List.mem_toFinset,List.mem_reverse] using eq
  have lower : ∀ q ∈ E, 0 < q := fun q hq =>
    w.support_positive q (FleetTerminalWindow.window_mem.mp hq).1
  obtain ⟨ps,accounted,floor,⟨res⟩⟩ := w.exists_window_residual T m large small ls ltok enough pay
  have strict : s.need < P * (W s.budget * (∏ q ∈ E, G q)) :=
    res.need_lt_window_exchange E lower w.budget_positive rfl accounted composite sound seed m floor
  have p_tokens : W s.budget = (s.tokens.map f).prod :=
    FleetSeparableTokenBound.primeWeight_eq_of_prime_tokens f s.tokens s.budget rfl w.token_primes
  have price : s.need < cap * windowPickedProd yes WindowRow.gain rows := by
    rw [p_gain]
    change s.need < ((s.tokens.map f).prod * P) * _
    rw [←p_tokens]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using strict
  have nn : 0 ≤ cap := by
    change 0 ≤ (s.tokens.map f).prod * P
    rw [←p_tokens]
    exact mul_nonneg (zero_le_one.trans (FleetSeparableTokenBound.primeWeight_one_le f
      (linearWeight_one_le _) s.budget)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  obtain ⟨rem,hrem⟩ := pay
  have path : WindowPath yes s.need xs A rem rows (windowStart s cap) := by
    refine ⟨data.valid,data.nonnegative,?_,nn,price,?_,?_,?_,?_⟩
    · intro row hr ok
      have hq : row.choice.value ∈ E := of_decide_eq_true ok
      rw [(data.matching row hr hq).1]
      exact FleetOddTerminalCost.oddCost_pos _
    · change 2^s.exponent * _ < 9*s.budget * _
      rw [p_succ,p_value]
      exact w.window_subset_abundance E (fun _ hq => (FleetTerminalWindow.window_mem.mp hq).1)
    · change s.budget = _ * rem
      rw [p_cost]
      exact hrem
    · simpa only [windowStart,Nat.zero_add] using p_dyadic
    · simp only [windowStart,List.append_nil,xs,ys]
  exact windowSweep_follows yes s.need xs A rem (windowFinish s T (cutoff s)) Counterexample
    (w.window_finish_actual T large small need enough xs rev_unique rev_set rem hrem) rows
    (windowStart s cap) bs path ok

end FleetCertificate
