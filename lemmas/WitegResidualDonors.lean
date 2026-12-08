import WitegFiniteAbundance

/-! Reconstruct the donor assignment from witeg4's residual divisibility
invariant. Each stripped successor receives its entire disjoint list of
ordinary prime factors. Keeping the first factor of each nonempty list gives
the allocation used by the abundance bound. -/

namespace WitegResidualDonors

/-- Factor all outstanding costs at once, using each occurrence of a resource
at most once. For distinct prime resources this is a disjoint factorization
even when the same prime divides two candidate costs considered separately. -/
theorem factor_allocation (cost : Nat → Nat) {pending pool : List Nat}
    (distinct : pending.Nodup) (positive : ∀ p ∈ pending, 0 < cost p)
    (primeSize : ∀ q ∈ pool, 2 ≤ q)
    (irreducible : ∀ q ∈ pool, ∀ d, d ∣ q → d = 1 ∨ d = q)
    (ledger : (pending.map cost).prod ∣ pool.prod) :
    ∃ (factors : Nat → List Nat) (unused : List Nat),
      ((pending.flatMap factors) ++ unused).Perm pool ∧
      ∀ p ∈ pending, (factors p).prod = cost p := by
  induction pending generalizing pool with
  | nil => exact ⟨fun _ => [], pool, by simp, by simp⟩
  | cons p ps ih =>
    have tailDistinct := List.nodup_cons.mp distinct
    have tailPos (t : Nat) (ht : t ∈ ps) := positive t (List.mem_cons_of_mem p ht)
    have ledger' : cost p * (ps.map cost).prod ∣ pool.prod := ledger
    obtain ⟨paid, part, eq⟩ := WitegFiniteAbundance.divisor_sublist
      (fun q hq => Nat.lt_of_lt_of_le (by decide : 0 < 2) (primeSize q hq))
      irreducible (Nat.dvd_trans (Nat.dvd_mul_right _ _) ledger')
    obtain ⟨rest, split⟩ := part.exists_perm_append
    have remMem (q : Nat) (hq : q ∈ rest) : q ∈ pool :=
      split.symm.mem_iff.mp (List.mem_append_right _ hq)
    have productEq : pool.prod = cost p * rest.prod := by
      simpa only [List.prod_append, eq] using split.prod_nat
    rw [productEq] at ledger'
    have tailLedger := (Nat.mul_dvd_mul_iff_left (positive p (by simp))).mp ledger'
    obtain ⟨later, unused, order, costs⟩ := ih tailDistinct.2 tailPos
      (fun q hq => primeSize q (remMem q hq)) (fun q hq => irreducible q (remMem q hq)) tailLedger
    let assign (q : Nat) := if q = p then paid else later q
    have tailAgree (q : Nat) (hq : q ∈ ps) : assign q = later q := by
      have ne : q ≠ p := fun e => tailDistinct.1 (e ▸ hq)
      simp [assign, ne]
    have flat : ps.flatMap assign = ps.flatMap later := congrArg List.flatten (List.map_congr_left tailAgree)
    refine ⟨assign, unused, ?_, ?_⟩
    · simpa only [List.flatMap_cons, flat, show assign p = paid by simp [assign], List.append_assoc] using
        (order.append_left paid).trans split.symm
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hr
      · simpa [assign] using eq
      · rw [tailAgree q hr]
        exact costs q hr

private theorem split_heads (f : Nat → List Nat) (ps : List Nat) :
    ∃ left, ((ps.filterMap (fun p => (f p).head?)) ++ left).Perm (ps.flatMap f) := by
  induction ps with
  | nil => exact ⟨[], .nil⟩
  | cons p ps ih =>
    obtain ⟨rest, split⟩ := ih
    cases e : f p with
    | nil => exact ⟨rest, by simpa [e] using split⟩
    | cons q qs =>
      let heads := ps.filterMap fun t => (f t).head?
      have move := List.perm_append_comm_assoc heads qs rest
      have step : (heads ++ (qs ++ rest)).Perm (qs ++ ps.flatMap f) :=
        move.trans (split.append_left qs)
      exact ⟨qs ++ rest, by simpa [e, heads] using step.cons q⟩

/-- The cost divisibility alone supplies the permutation required by
`WitegRefinedPrices.donor_floor_bound`. A nonterminal pays with a resource
dividing its cost, and exactly the donors of cost one are terminal. -/
theorem donor_allocation (cost : Nat → Nat) {pending pool : List Nat}
    (distinct : pending.Nodup) (positive : ∀ p ∈ pending, 0 < cost p)
    (primeSize : ∀ q ∈ pool, 2 ≤ q)
    (irreducible : ∀ q ∈ pool, ∀ d, d ∣ q → d = 1 ∨ d = q)
    (ledger : (pending.map cost).prod ∣ pool.prod) :
    ∃ (assign : Nat → Option Nat) (unused : List Nat),
      ((pending.filterMap assign) ++ unused).Perm pool ∧
      (∀ p ∈ pending, assign p = none ↔ cost p = 1) ∧
      ∀ p ∈ pending, ∀ q, assign p = some q → q ∈ pool ∧ q ∣ cost p := by
  obtain ⟨f, rest, order, costs⟩ := factor_allocation cost distinct positive primeSize irreducible ledger
  obtain ⟨extra, split⟩ := split_heads f pending
  have member (p : Nat) (hp : p ∈ pending) (q : Nat) (hq : q ∈ f p) : q ∈ pool :=
    order.mem_iff.mp (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p,hp,hq⟩))
  refine ⟨fun p => (f p).head?, extra ++ rest, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using (split.append_right rest).trans order
  · intro p hp
    have eq := costs p hp
    cases e : f p with
    | nil => simpa [e] using eq.symm
    | cons q qs =>
      have hq := primeSize q (member p hp q (by simp [e]))
      have qdvd : q ∣ cost p := by rw [← eq,e,List.prod_cons]; exact Nat.dvd_mul_right ..
      have ne : cost p ≠ 1 := fun one => by
        rw [one] at qdvd
        have := Nat.eq_one_of_dvd_one qdvd
        omega
      simp [e, ne]
  · intro p hp q h
    have eq := costs p hp
    cases e : f p with
    | nil => simp [e] at h
    | cons r rs =>
      have hr : r = q := by simpa [e] using h
      subst r
      exact ⟨member p hp q (by simp [e]), by rw [← eq,e,List.prod_cons]; exact Nat.dvd_mul_right ..⟩

/-- On the actual tag and pending-prime pool there are no repeated payments.
The half-successor bound for the stripped cost supplies the doubling
inequality for each pending-prime payment, without a separate edge bound. -/
theorem residual_payments (cost : Nat → Nat) {tags pending : List Nat}
    (poolDistinct : (tags ++ pending).Nodup)
    (positive : ∀ p ∈ pending, 0 < cost p)
    (halfCost : ∀ p ∈ pending, 2 * cost p ≤ p + 1)
    (primeSize : ∀ q ∈ tags ++ pending, 2 ≤ q)
    (irreducible : ∀ q ∈ tags ++ pending, ∀ d, d ∣ q → d = 1 ∨ d = q)
    (ledger : (pending.map cost).prod ∣ tags.prod * pending.prod) :
    ∃ (assign : Nat → Option Nat) (unused : List Nat),
      ((pending.filterMap assign) ++ unused).Perm (tags ++ pending) ∧
      (pending.filterMap assign).Nodup ∧
      (∀ p ∈ pending, assign p = none ↔ cost p = 1) ∧
      ∀ p ∈ pending, ∀ q, assign p = some q →
        (q ∈ tags ∨ q ∈ pending) ∧ q ∣ cost p ∧ 2 ≤ q ∧ 2 * q ≤ p + 1 := by
  obtain ⟨assign, unused, allocation, ends, paid⟩ :=
    donor_allocation cost (List.nodup_append.mp poolDistinct).2.1 positive primeSize
      irreducible (by simpa only [List.prod_append] using ledger)
  refine ⟨assign, unused, allocation, (List.nodup_append.mp (allocation.symm.nodup poolDistinct)).1,
    ends, ?_⟩
  intro p hp q edge
  obtain ⟨mem, dvd⟩ := paid p hp q edge
  have small := Nat.le_of_dvd (positive p hp) dvd
  exact ⟨List.mem_append.mp mem, dvd, primeSize q mem,
    Nat.le_trans (Nat.mul_le_mul_left 2 small) (halfCost p hp)⟩

end WitegResidualDonors
