import Mathlib

/- Soundness of each concrete simultaneous-window instruction. -/
open scoped BigOperators

namespace FleetCertificate

theorem window_fold_eq (xs : List Choice) (b : ℕ) :
    xs.foldl (fun v c => min v c.value) b = (xs.map Choice.value).foldl min b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => exact ih (min b x.value)

theorem window_candidate_min (c : Choice) (cs : List Choice) :
    ∀ q ∈ c :: cs, cs.foldl (fun v t => min v t.value) c.value ≤ q.value := by
  intro q hq
  rw [window_fold_eq]
  rcases List.mem_cons.mp hq with rfl | h
  · exact fold_min_le_head _ _
  · exact fold_min_le_member _ _ _ (List.mem_map.mpr ⟨q,h,rfl⟩)

theorem windowChildren_sound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (seed : smallPureCheck composite = true)
    (s : State) (T : ℕ) (bs : List State) (pass : windowChildren composite s T = some bs) :
    Counterexample s → ∃ b ∈ bs, Counterexample b := by
  rintro ⟨w⟩
  cases gate : stepGate s with
  | false => simp [windowChildren,gate] at pass
  | true =>
    have gate_facts : s.needDen < s.needNum ∧ cutoff s + 1 < 2^exponentLimit ∧
        cutoff s < huge ∧ 3 < s.lower := of_decide_eq_true gate
    cases live : (rawChoices s).filter (choiceActive composite s) with
    | nil =>
      have empty : ∀ c ∈ (rawChoices s).filter (choiceActive composite s),
          w.reserved+1 ≤ c.value := by rw [live]; simp
      have impossible := w.support_lower_of_candidates composite sound gate (w.reserved+1)
        empty w.reserved w.reserved_mem
      omega
    | cons a as =>
      let m := as.foldl (fun v c => min v c.value) a.value
      let win := (a :: as).filter (fun c => decide (c.value < T))
      let basic := decide (3 < T ∧ m < T ∧ T ≤ cutoff s + 1 ∧
        s.exponent + (win.map Choice.dyadicExponent).sum ≤ huge)
      let test := basic && (decide (T < 2*m) || windowParentChecks composite s T m)
      let distinct := decide (win.map Choice.value).Nodup
      let tm := min (linearMinimum s.tokens) m
      let f := linearWeight (linearIncrement composite T tm)
      let rows := windowPrepared f s.tokens win
      let cap := (s.tokens.map f).prod * ((roundedPure composite T : ℚ)/scale)
      let swept := windowSweep (windowPrune s.need) windowTake (windowFinish s T (cutoff s))
        rows (windowStart s cap)
      have accepted : (if !test then none else if !distinct then none else swept) = some bs := by
        dsimp only [test,basic,distinct,swept,win,m,tm,f,rows,windowPrepared,windowStart,cap]
        simpa only [windowChildren,gate,Bool.not_true,Bool.false_eq_true,↓reduceIte,live] using pass
      cases ok : test with
      | false => simp [ok] at accepted
      | true =>
        cases du : distinct with
        | false => simp [ok,du] at accepted
        | true =>
          have sweep_ok : swept = some bs := by simpa only [ok,du,Bool.not_true,
            Bool.false_eq_true,↓reduceIte] using accepted
          have valid : basic = true ∧
              (decide (T < 2*m) || windowParentChecks composite s T m) = true := by
            simpa only [test,Bool.and_eq_true] using ok
          have bounds : 3 < T ∧ m < T ∧ T ≤ cutoff s + 1 ∧
              s.exponent + (win.map Choice.dyadicExponent).sum ≤ huge :=
            of_decide_eq_true valid.1
          have candidates : ∀ c ∈ (rawChoices s).filter (choiceActive composite s), m ≤ c.value := by
            rw [live]
            exact window_candidate_min a as
          have floor := w.support_lower_of_candidates composite sound gate m candidates
          have small : T ≤ w.reserved := by
            have lo := bounds.2.2.1
            have hi := gate_facts.2.2.1
            have z := w.reserved_large
            omega
          let E := FleetTerminalWindow.window w.support T
          have terminal : ∀ r ∈ E, ∀ q ∈ w.support, ¬q ∣ r+1 := by
            have alternatives : decide (T < 2*m) = true ∨ windowParentChecks composite s T m = true := by
              simpa only [Bool.or_eq_true] using valid.2
            rcases alternatives with width | parent
            · exact FleetTerminalWindow.all_terminal w.support m T w.primes_three floor
                (of_decide_eq_true width)
            · exact w.window_terminal_of_checks composite sound gate T m bounds.2.2.1 floor parent
          have paid : FleetTerminalWindow.oddSpend E ∣ s.budget :=
            FleetTerminalWindow.joint_odd_budget_of_terminal w.support w.p s.exponent s.budget
              T w.reserved w.primes_three w.reserved_mem small w.seed_three w.reserve_three
              terminal w.balance
          have cover : ∀ q ∈ E, ∃ c ∈ win,
              c.value=q ∧ c.oddPart = FleetOddTerminalCost.oddCost q := by
            intro q hq
            obtain ⟨member,below⟩ := FleetTerminalWindow.window_mem.mp hq
            have maxq := bounds.2.2.1
            obtain ⟨c,active,value,cost⟩ := w.window_terminal_choice composite sound gate
              q member (terminal q hq) (by omega)
            rw [live] at active
            have smallc : c.value < T := value.symm ▸ below
            exact ⟨c,List.mem_filter.mpr ⟨active,decide_eq_true smallc⟩,value,cost⟩
          have data : WindowRowsData E f rows := window_prepared_data E f s.tokens win
            (linearWeight_one_le _) w.token_primes
            (fun q hq => (w.support_primes q (FleetTerminalWindow.window_mem.mp hq).1).1)
            paid (of_decide_eq_true du) cover
          have exponent := window_picked_dyadic_finset E rows data.unique data.cover
            (fun r hr hq => (data.matching r hr hq).2.1)
          have bound := window_picked_dyadic_le (windowSelect E) rows
          rw [exponent,window_prepared_exponents] at bound
          have enough := (Nat.add_le_add_left bound s.exponent).trans bounds.2.2.2
          exact w.window_actual_path composite sound seed T tm rows bounds.1 small gate_facts.1
            (fun q hq => (min_le_right _ _).trans (floor q hq))
            (fun q hq => (min_le_left _ _).trans (linearMinimum_le s.tokens q hq))
            enough paid data bs sweep_ok

theorem window_exclusion_of_plan (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (seed : smallPureCheck composite = true)
    (s : State) (code : List ℕ)
    (accepted : windowPlan (leafOKLinearDirect composite) (windowChildren composite) code [s] = true) :
    ¬ Counterexample s :=
  windowPlan_sound Counterexample (leafOKLinearDirect composite) (windowChildren composite)
    (leafOKLinearDirect_sound composite sound seed) (windowChildren_sound composite sound seed)
    code [s] accepted s List.mem_cons_self

end FleetCertificate
