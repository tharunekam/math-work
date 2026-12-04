import Mathlib

/- Assemble after WindowWitness and window token accounting. -/
open scoped BigOperators

namespace FleetCertificate

theorem window_list_exists (E : Finset ℕ) :
    ∃ xs : List ℕ, xs.Nodup ∧ xs.toFinset = E := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp⟩
  | @insert a E absent ih =>
    obtain ⟨xs,unique,eq⟩ := ih
    have not_in : a ∉ xs := by simpa [← eq] using absent
    exact ⟨a :: xs,List.nodup_cons.mpr ⟨not_in,unique⟩,by simp [eq]⟩

theorem window_list_prod {α : Type*} [CommMonoid α] (f : ℕ → α) (xs : List ℕ)
    (unique : xs.Nodup) : (xs.map f).prod = ∏ r ∈ xs.toFinset, f r := by
  classical
  induction xs with
  | nil => simp
  | cons a as ih =>
    obtain ⟨absent,nodup⟩ := List.nodup_cons.mp unique
    have separate : a ∉ as.toFinset := by simpa using absent
    simp only [List.map_cons,List.prod_cons,List.toFinset_cons,Finset.prod_insert separate,ih nodup]

theorem window_list_sum (f : ℕ → ℕ) (xs : List ℕ) (unique : xs.Nodup) :
    (xs.map f).sum = ∑ r ∈ xs.toFinset, f r := by
  classical
  induction xs with
  | nil => simp
  | cons a as ih =>
    obtain ⟨absent,nodup⟩ := List.nodup_cons.mp unique
    have separate : a ∉ as.toFinset := by simpa using absent
    simp only [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert separate,ih nodup]

/-- A genuine window subset has a residual witness before the numerical
    search has chosen any of its members. This justifies early aggregate
    pruning using the price of a whole class of possible completions. -/
theorem Witness.exists_window_residual {s : State} (w : Witness s) (T m : ℕ)
    (large : 3 < T) (small : T ≤ w.reserved)
    (lower_support : ∀ r ∈ w.support, m ≤ r)
    (lower_tokens : ∀ q ∈ s.tokens, m ≤ q)
    (enough : s.exponent + FleetTerminalWindow.dyadicSpend
      (FleetTerminalWindow.window w.support T) ≤ huge)
    (pay : FleetTerminalWindow.oddSpend (FleetTerminalWindow.window w.support T) ∣ s.budget) :
    ∃ ps : List ℕ,
      s.budget * (∏ r ∈ FleetTerminalWindow.window w.support T, r) =
        FleetTerminalWindow.oddSpend (FleetTerminalWindow.window w.support T) * ps.prod ∧
      (∀ r ∈ ps, m ≤ r) ∧
      Counterexample ⟨ps,s.exponent + FleetTerminalWindow.dyadicSpend
        (FleetTerminalWindow.window w.support T),T⟩ := by
  classical
  let E := FleetTerminalWindow.window w.support T
  let spent := FleetTerminalWindow.oddSpend E
  let rest := removeCost spent s.tokens
  obtain ⟨xs,unique,eq⟩ := window_list_exists E
  have represented : xs.prod = ∏ r ∈ E, r := by
    simpa [eq] using window_list_prod (fun r : ℕ => r) xs unique
  have inside : ∀ r ∈ xs, r ∈ w.support := by
    intro r hr
    have h : r ∈ E := by rw [←eq]; simpa using hr
    exact (FleetTerminalWindow.window_mem.mp h).1
  have split : spent * rest.prod = s.budget := by
    have identity := windowTokenTake_split s.tokens spent
    rw [windowTokenTake_prod s.tokens w.token_primes spent pay] at identity
    exact identity
  have accounted : s.budget * (∏ r ∈ E, r) = spent * (xs ++ rest).prod := by
    rw [←split,List.prod_append,represented]
    ring
  have origin : ∀ q ∈ xs ++ rest, q ∈ s.tokens ∨ q ∈ w.support := by
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact Or.inr (inside _ h)
    · exact Or.inl (windowRemove_member s.tokens _ _ h)
  refine ⟨xs ++ rest,accounted,?_,⟨w.eraseWindow T (xs++rest) large small enough origin accounted⟩⟩
  intro q hq
  exact (origin q hq).elim (lower_tokens q) (lower_support q)

end FleetCertificate
