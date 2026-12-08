import WitegResidualDonors
import WitegSixSlabFloor

/-! Choose a pending factor whenever possible. If all factors are tags,
choose the least factor, as in the six-slab capacity calculation. -/

namespace WitegLeastDonor

open WitegSixSlabFloor

private theorem dvd_prod_mem {q : Nat} {xs : List Nat} (h : q ∈ xs) : q ∣ xs.prod := by
  rw [(List.perm_cons_erase h).prod_nat, List.prod_cons]
  exact Nat.dvd_mul_right ..

private theorem prime_in_block {xs : List Nat} {q : Nat} (hq : 2 ≤ q)
    (isPrime : ∀ d, d ∣ q → d = 1 ∨ d = q)
    (sizes : ∀ t ∈ xs, 2 ≤ t)
    (primes : ∀ t ∈ xs, ∀ d, d ∣ t → d = 1 ∨ d = t)
    (dvd : q ∣ xs.prod) : q ∈ xs := by
  obtain ⟨block, part, value⟩ := WitegFiniteAbundance.divisor_sublist
    (fun t ht => Nat.lt_of_lt_of_le (by decide : 0 < 2) (sizes t ht)) primes dvd
  cases block with
  | nil => simp at value; omega
  | cons x rest =>
    have xm := part.subset (show x ∈ x :: rest by simp)
    have xd : x ∣ q := by rw [← value,List.prod_cons]; exact Nat.dvd_mul_right ..
    rcases isPrime x xd with h | h
    · have := sizes x xm; omega
    · exact h ▸ xm

private theorem sep_product (d : Nat) (pending : List Nat)
    (primes : ∀ q ∈ pending, ∀ t, t ∣ q → t = 1 ∨ t = q)
    (absent : ∀ q ∈ pending, ¬ q ∣ d) : Nat.Coprime d pending.prod := by
  induction pending with
  | nil => simp
  | cons q qs ih =>
    have cop : Nat.Coprime d q := by
      rcases primes q (by simp) _ (Nat.gcd_dvd_right d q) with one|eq
      · exact one
      · exact False.elim (absent q (by simp) (eq ▸ Nat.gcd_dvd_left d q))
    exact cop.mul_right (ih (fun t ht => primes t (List.mem_cons_of_mem _ ht))
      (fun t ht => absent t (List.mem_cons_of_mem _ ht)))

/-- The selector uses the smallest pending factor if there is one, and the
smallest prime in the entire factor block otherwise. -/
noncomputable def pick (pending block : List Nat) : Option Nat :=
  (block.filter (fun t => pending.contains t)).min?.or block.min?

private theorem pick_mem {pending block : List Nat} {q : Nat}
    (sel : pick pending block = some q) : q ∈ block := by
  unfold pick at sel
  cases e : (block.filter (fun t => pending.contains t)).min? with
  | none =>
    rw [e] at sel
    exact List.min?_mem sel
  | some r =>
    rw [e] at sel
    have hr : r = q := Option.some.inj sel
    subst r
    exact (List.mem_filter.mp (List.min?_mem e)).1

private theorem no_pick {pending block : List Nat} : pick pending block = none ↔ block = [] := by
  unfold pick
  cases e : (block.filter (fun t => pending.contains t)).min? with
  | none => simp
  | some r =>
    have h : block ≠ [] := by
      intro empty
      simp [empty] at e
    simp [h]

private theorem picked_tag {pending block : List Nat} {q : Nat}
    (sel : pick pending block = some q) (notPending : q ∉ pending) :
    (∀ t ∈ block, t ∉ pending) ∧ ∀ t ∈ block, q ≤ t := by
  unfold pick at sel
  cases e : (block.filter (fun t => pending.contains t)).min? with
  | none =>
    have empty := List.min?_eq_none_iff.mp e
    rw [e] at sel
    have least := List.min?_eq_some_iff.mp (show block.min? = some q from sel)
    refine ⟨?_,least.2⟩
    intro t ht hp
    have h : t ∈ block.filter (fun n => pending.contains n) := List.mem_filter.mpr ⟨ht,by simpa using hp⟩
    rw [empty] at h
    exact List.not_mem_nil h
  | some r =>
    rw [e] at sel
    have hr : r = q := Option.some.inj sel
    subst r
    exact False.elim (notPending (by simpa using (List.mem_filter.mp (List.min?_mem e)).2))

private theorem split_picks (pending : List Nat) (f : Nat → List Nat) (ps : List Nat) :
    ∃ left, ((ps.filterMap (fun p => pick pending (f p))) ++ left).Perm (ps.flatMap f) := by
  induction ps with
  | nil => exact ⟨[], .nil⟩
  | cons p ps ih =>
    obtain ⟨rest, split⟩ := ih
    cases e : pick pending (f p) with
    | none =>
      refine ⟨rest, ?_⟩
      rw [List.filterMap_cons,e,List.flatMap_cons,no_pick.mp e,List.nil_append]
      exact split
    | some q =>
      let heads := ps.filterMap fun t => pick pending (f t)
      let others := (f p).erase q
      have step : (heads ++ (others ++ rest)).Perm (others ++ ps.flatMap f) :=
        (List.perm_append_comm_assoc heads others rest).trans (split.append_left others)
      have move : (q :: (others ++ ps.flatMap f)).Perm (f p ++ ps.flatMap f) :=
        (List.perm_cons_erase (pick_mem e)).symm.append_right _
      exact ⟨others ++ rest, by simpa [e, heads] using (step.cons q).trans move⟩

/-- From the product ledger, assign distinct prime resources to every
nonterminal, with a pending prime preferred over every tag. A tag payment
satisfies exactly the least-divisor test of the search, and its entire
stripped cost divides the product of the available tags. -/
theorem priority_allocation (cost : Nat → Nat) {tags pending : List Nat}
    (poolDistinct : (tags ++ pending).Nodup)
    (positive : ∀ p ∈ pending, 0 < cost p)
    (sizes : ∀ q ∈ tags ++ pending, 2 ≤ q)
    (prime : ∀ q ∈ tags ++ pending, ∀ d, d ∣ q → d = 1 ∨ d = q)
    (ledger : (pending.map cost).prod ∣ tags.prod * pending.prod) :
    ∃ (assign : Nat → Option Nat) (unused : List Nat),
      ((pending.filterMap assign) ++ unused).Perm (tags ++ pending) ∧
      (∀ p ∈ pending, assign p = none ↔ cost p = 1) ∧
      ∀ p ∈ pending, ∀ q, assign p = some q →
        q ∣ cost p ∧ ((q ∈ pending ∧ q ∉ tags) ∨
        (pays tags q (cost p) = true ∧ cost p ∣ tags.prod ∧
         ∀ t ∈ pending, ¬t ∣ cost p)) := by
  obtain ⟨fs, rest, ord, costEq⟩ := WitegResidualDonors.factor_allocation cost
    (List.nodup_append.mp poolDistinct).2.1 positive sizes prime
    (by simpa only [List.prod_append] using ledger)
  obtain ⟨extra, chosen⟩ := split_picks pending fs pending
  have member {p t : Nat} (hp : p ∈ pending) (ht : t ∈ fs p) : t ∈ tags ++ pending :=
    ord.mem_iff.mp (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p,hp,ht⟩))
  have occurrence {p t : Nat} (hp : p ∈ pending) (ht : t ∈ tags ++ pending)
      (dvd : t ∣ cost p) : t ∈ fs p :=
    prime_in_block (sizes t ht) (prime t ht)
      (fun r hr => sizes r (member hp hr)) (fun r hr => prime r (member hp hr))
      (by simpa only [costEq p hp] using dvd)
  refine ⟨fun p => pick pending (fs p), extra ++ rest, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using (chosen.append_right rest).trans ord
  · intro p hp
    rw [no_pick]
    have c := costEq p hp
    constructor
    · intro h; simpa only [h,List.prod_nil] using c.symm
    · intro one
      cases h : fs p with
      | nil => rfl
      | cons q qs =>
        have inBlock : q ∈ fs p := by simp [h]
        have qdvd := dvd_prod_mem inBlock
        rw [c,one] at qdvd
        have := Nat.eq_one_of_dvd_one qdvd
        have := sizes q (member hp inBlock)
        omega
  · intro p hp q h
    have inBlock := pick_mem h
    have qpool := member hp inBlock
    have qdvd : q ∣ cost p := (costEq p hp) ▸ dvd_prod_mem inBlock
    refine ⟨qdvd, ?_⟩
    by_cases future : q ∈ pending
    · exact Or.inl ⟨future, fun tag => (List.nodup_append.mp poolDistinct).2.2 q tag q future rfl⟩
    · have qtag := (List.mem_append.mp qpool).resolve_right future
      obtain ⟨absent, least⟩ := picked_tag h future
      have noFuture (t : Nat) (ht : t ∈ pending) (hd : t ∣ cost p) : False :=
        absent t (occurrence hp (List.mem_append_right _ ht) hd) ht
      have cop := sep_product (cost p) pending (fun t ht => prime t (List.mem_append_right _ ht)) noFuture
      have allDvd : cost p ∣ tags.prod * pending.prod :=
        Nat.dvd_trans (dvd_prod_mem (List.mem_map.mpr ⟨p,hp,rfl⟩)) ledger
      have size := Nat.le_trans (sizes q qpool) (Nat.le_of_dvd (positive p hp) qdvd)
      exact Or.inr ⟨pays_iff.mpr ⟨size,qtag,qdvd, fun t ht hd =>
        least t (occurrence hp (List.mem_append_left _ ht) hd)⟩, cop.dvd_of_dvd_mul_right allDvd, noFuture⟩

/-- The precise incoming decomposition used by the capacity bound. The factor
z is bounded below only because the positive exponent case actually contains
z as a divisor of the successor. The size bound is not needed when j = 0. -/
theorem capacity_allocation (cost : Nat → Nat) {tags pending : List Nat} {L Z w z : Nat}
    {permit : Nat → Bool} (hL : 2 ≤ L) (evenL : L % 2 = 0) (hw : 2 ≤ w)
    (poolDistinct : (tags ++ pending).Nodup)
    (positive : ∀ p ∈ pending, 0 < cost p)
    (sizes : ∀ q ∈ tags ++ pending, 2 ≤ q)
    (prime : ∀ q ∈ tags ++ pending, ∀ d, d ∣ q → d = 1 ∨ d = q)
    (ledger : (pending.map cost).prod ∣ tags.prod * pending.prod)
    (ground : ∀ p ∈ pending, L ≤ p ∧ permit p = true ∧
      ∃ k i j : Nat, 0 < k ∧ (w^i * (z^j * cost p)) % 2 = 1 ∧
        p+1 = 2^k * (w^i * (z^j * cost p)) ∧ (0 < j → min L Z ≤ z)) :
    ∃ (assign : Nat → Option Nat) (unused : List Nat),
      ((pending.filterMap assign) ++ unused).Perm (tags ++ pending) ∧
      (∀ p ∈ pending, assign p = none ↔ cost p = 1) ∧
      ∀ p ∈ pending, ∀ q, assign p = some q →
        if q ∈ tags then
          2 ≤ max (max L (2*q-1)) (tagFloor L Z w tags permit q) ∧
          max (max L (2*q-1)) (tagFloor L Z w tags permit q) ≤ p
        else 2 ≤ q ∧ 2*q ≤ p+1 := by
  obtain ⟨assign,unused,allocated,terminal,paid⟩ :=
    priority_allocation cost poolDistinct positive sizes prime ledger
  refine ⟨assign,unused,allocated,terminal,?_⟩
  intro p hp q edge
  obtain ⟨lo,allowed,k,i,j,hk,odd,form,hz⟩ := ground p hp
  obtain ⟨divides,wherePaid⟩ := paid p hp q edge
  obtain ⟨b,hb⟩ := divides
  cases k with
  | zero => omega
  | succ k =>
    rcases wherePaid with ⟨hpending,notTag⟩ | ⟨hpay,allCost,_⟩
    · rw [if_neg notTag]
      refine ⟨sizes q (List.mem_append_right _ hpending), Nat.le_of_dvd (by omega) ?_⟩
      refine ⟨2^k * (w^i * (z^j * b)), ?_⟩
      rw [form,hb,Nat.pow_succ]
      ac_rfl
    · rw [if_pos (pays_iff.mp hpay).2.1]
      refine ⟨Nat.le_trans hL (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)), ?_⟩
      apply covered_capacity_floor evenL hw lo
        (fun t ht => Nat.lt_of_lt_of_le (by decide : 0 < 2) (sizes t (List.mem_append_left _ ht)))
        (fun t ht => prime t (List.mem_append_left _ ht))
      cases j with
      | zero =>
        exact Or.inr ⟨cost p,i,k+1,hpay,hk,by simpa using odd,by simpa using form,allowed,allCost⟩
      | succ j =>
        refine Or.inl ⟨z,hz (by omega),2^k * (w^i * (z^j*b)),?_⟩
        rw [form,hb,Nat.pow_succ 2,Nat.pow_succ z]
        ac_rfl

end WitegLeastDonor
