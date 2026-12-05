import IntervalSearch

namespace FourTermInterval.DensitySweep

/-- Choosing the third term c removes a future x if the first two terms were chosen. -/
def keepAfter (prior : List Nat) (c x : Nat) : Bool :=
  let d := x-c
  !(decide (0<d ∧ 2*d≤c) && prior.contains (c-2*d) && prior.contains (c-d))

theorem keepAfter_of_free {s : Nat → Bool} {n c x : Nat} (free : Free s n)
    (prior : List Nat) (known : ∀ i ∈ prior, s i = true)
    (hc : s c = true) (hx : s x = true) (inside : x<n) : keepAfter prior c x = true := by
  by_cases ok : keepAfter prior c x = true
  · exact ok
  exfalso
  have reject : keepAfter prior c x = false := Bool.eq_false_iff.mpr ok
  simp only [keepAfter, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at reject
  obtain ⟨⟨⟨hd,hc2⟩,hfirst⟩,hsecond⟩ := reject
  let d := x-c
  have step : 0<d := hd
  have eq1 : c-2*d+d = c-d := by dsimp [d]; omega
  have eq2 : c-2*d+2*d = c := by dsimp [d]; omega
  have eq3 : c-2*d+3*d = x := by dsimp [d]; omega
  apply free (c-2*d) d step (by omega) (known _ hfirst)
  · rw [eq1]; exact known _ hsecond
  · rw [eq2]; exact hc
  · rw [eq3]; exact hx

private theorem count_survives (s p : Nat → Bool) (xs : List Nat)
    (keep : ∀ x ∈ xs, s x = true → p x = true) :
    (xs.filter p).countP s = xs.countP s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun i hi => keep i (List.mem_cons_of_mem _ hi))
    cases a : s x <;> cases b : p x <;> simp [a, b, tail]
    exact Bool.noConfusion ((keep x (by simp) a).symm.trans b)

/-- `fresh` asks for the rank bound when entering the recursion after a choice.
Successive omissions reuse the original C++ loop's cardinality guard. -/
def search (upper : List Nat → Nat) :
    Nat → Bool → List Nat → List Nat → Nat → Bool
  | _, _, _, _, 0 => true
  | 0, _, _, _, _+1 => false
  | _+1, _, [], _, _+1 => false
  | fuel+1, fresh, c::rest, prior, k+1 =>
    if k+1 ≤ (c::rest).length ∧ (fresh = false ∨ k+1 ≤ upper (c::rest)) then
      search upper fuel true (rest.filter (keepAfter prior c)) (c::prior) k ||
        search upper fuel false rest prior (k+1)
    else false

theorem search_complete {s : Nat → Bool} {n lo : Nat} (free : Free s n)
    (upper : List Nat → Nat)
    (cap : ∀ xs : List Nat, xs.Nodup → (∀ i ∈ xs, lo≤i ∧ i<n) → xs.countP s ≤ upper xs)
    (fuel : Nat) (fresh : Bool) (xs prior : List Nat) (need : Nat)
    (remaining : xs.length ≤ fuel) (distinct : xs.Nodup)
    (inside : ∀ i ∈ xs, lo≤i ∧ i<n) (known : ∀ i ∈ prior, s i = true)
    (enough : need ≤ xs.countP s) : search upper fuel fresh xs prior need = true := by
  induction fuel generalizing xs prior need fresh with
  | zero =>
    have eq : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    have en : need=0 := by simpa only [List.countP_nil, Nat.le_zero] using enough
    subst need; rfl
  | succ fuel ih =>
    cases need with
    | zero => rfl
    | succ k =>
      cases xs with
      | nil => simp at enough
      | cons c rest =>
        have ok : k+1 ≤ (c::rest).length ∧ (fresh=false ∨ k+1≤upper (c::rest)) :=
          ⟨Nat.le_trans enough (List.countP_le_length), Or.inr (Nat.le_trans enough (cap _ distinct inside))⟩
        simp only [search, if_pos ok, Bool.or_eq_true]
        have available : rest.length ≤ fuel := by simpa using remaining
        have nodup : rest.Nodup := (List.nodup_cons.mp distinct).2
        have location : ∀ i ∈ rest, lo≤i ∧ i<n :=
          fun i hi => inside i (List.mem_cons_of_mem c hi)
        cases ch : s c with
        | false =>
          right
          apply ih false rest prior (k+1) available nodup location known
          simpa [List.countP_cons, ch] using enough
        | true =>
          left
          let good := keepAfter prior c
          have retained : (rest.filter good).countP s = rest.countP s :=
            count_survives s good rest (fun x hx hsel => keepAfter_of_free free prior known ch hsel (location x hx).2)
          apply ih true (rest.filter good) (c::prior) k
          · exact Nat.le_trans (List.length_filter_le good rest) available
          · exact List.filter_sublist.nodup nodup
          · intro x hx
            exact location x (List.mem_filter.mp hx).1
          · simpa [ch] using known
          · rw [retained]
            simp [ch] at enough
            omega

private theorem count_range (s : Nat → Bool) (start width : Nat) :
    (List.range' start width).countP s = count s start width := by
  induction width generalizing start with
  | zero => rfl
  | succ k ih => simp only [List.range'_succ,List.countP_cons,count,ih,Nat.add_comm]

/-- Any checked rejection from a selected first-half pattern gives a true upper bound
on the neighboring half. No prior point is required to be the only selected point. -/
theorem suffix_upper {s : Nat → Bool} (free : Free s 90) (prior : List Nat)
    (known : ∀ i ∈ prior, s i = true) (upper : List Nat → Nat) (bound : Nat)
    (cap : ∀ xs : List Nat, xs.Nodup → (∀ i ∈ xs, 45≤i ∧ i<90) → xs.countP s ≤ upper xs)
    (checked : search upper 45 true ((List.range' 45 45).filter (allowed prior)) prior (bound+1) = false) :
    count s 45 45 ≤ bound := by
  let r := List.range' 45 45
  have whereAt : ∀ i ∈ r, 45≤i ∧ i<90 := by
    intro x hx
    exact List.mem_range'_1.mp hx
  have same : (r.filter (allowed prior)).countP s = count s 45 45 := by
    rw [count_survives s (allowed prior) r (fun x hx hsel => allowed_of_free free (whereAt x hx).2 hsel known)]
    exact count_range s 45 45
  by_cases h : count s 45 45 ≤ bound
  · exact h
  have enough : bound+1 ≤ (r.filter (allowed prior)).countP s := by omega
  have avail : (r.filter (allowed prior)).length ≤ 45 := by
    simpa [r] using @List.length_filter_le Nat (allowed prior) r
  have nd : r.Nodup := List.nodup_range' 1
  have passes := search_complete free upper cap 45 true (r.filter (allowed prior)) prior (bound+1)
    avail (List.filter_sublist.nodup nd) (fun i hi => whereAt i (List.mem_filter.mp hi).1) known enough
  exact Bool.noConfusion (passes.symm.trans checked)

#print axioms keepAfter_of_free
#print axioms search_complete
#print axioms suffix_upper
end FourTermInterval.DensitySweep
