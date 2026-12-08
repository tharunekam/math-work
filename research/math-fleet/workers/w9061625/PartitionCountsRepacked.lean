import OMAReductions.R_oeis_a239207_R1

/-!
# Certified coefficients for the finite A239207 step

The partition identities below are adapted from the published A000009 reductions
by @Jwolf52 (R8) and @wispiANt (R10). The R10 Git blob is
d679d65d9e0bbe4004806b7bef848aa417772b08 in lefttosolve2/open-math-agents,
under the Apache License, Version 2.0. The relevant declarations are reproduced
because stock submissions may import only the target and Mathlib.
Here the two counting functions are the canonical A239207 definitions. The
final certificates compare 1001 coefficients with two compact base-2^112
tables, whose least significant entries have index zero.
-/

namespace A239207Counts

/-! ## `q(n)` as a subset count -/

/-- Distinct-part partitions of `n` are the subsets of `{1, …, n}` summing to `n`. -/
theorem strictPartitionCount_eq_subsetCount (n : ℕ) :
    OMA.S_oeis_a239207.q n =
      ((Finset.Icc 1 n).powerset.filter (fun s => ∑ x ∈ s, x = n)).card := by
  unfold OMA.S_oeis_a239207.q
  refine Finset.card_bij' (fun p _ => p.parts.toFinset)
    (fun s hs => ⟨s.val, fun {i} hi => by
        have := (Finset.mem_powerset.1 (Finset.mem_filter.1 hs).1) hi
        exact (Finset.mem_Icc.1 this).1,
      by simpa [Finset.sum_val] using (Finset.mem_filter.1 hs).2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    have hnd : p.parts.Nodup := (Finset.mem_filter.1 hp).2
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [Multiset.mem_toFinset] at hi
      exact Finset.mem_Icc.2 ⟨p.parts_pos hi, by
        have := Multiset.le_sum_of_mem hi; rw [p.parts_sum] at this; exact this⟩
    · rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
      simpa using p.parts_sum
  · intro s hs
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact s.nodup
  · intro p hp
    have hnd : p.parts.Nodup := (Finset.mem_filter.1 hp).2
    ext1
    simp [Multiset.dedup_eq_self.2 hnd]
  · intro s hs
    ext1
    simp

theorem subsetCount_zero (n : ℕ) :
    ((Finset.Icc 1 0).powerset.filter (fun s => ∑ x ∈ s, x = n)).card =
      if n = 0 then 1 else 0 := by
  by_cases h : n = 0 <;> simp [h, Finset.filter_singleton, eq_comm]

theorem subsetCount_succ (K n : ℕ) :
    ((Finset.Icc 1 (K + 1)).powerset.filter (fun s => ∑ x ∈ s, x = n)).card =
      ((Finset.Icc 1 K).powerset.filter (fun s => ∑ x ∈ s, x = n)).card +
        if K + 1 ≤ n then
          ((Finset.Icc 1 K).powerset.filter (fun s => ∑ x ∈ s, x = n - (K + 1))).card
        else 0 := by
  simp only [Finset.card_filter]
  have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : K + 1 ∉ Finset.Icc 1 K := by simp
  rw [hIcc, Finset.sum_powerset_insert hnot]
  congr 1
  have key : ∀ t ∈ (Finset.Icc 1 K).powerset,
      (if ∑ x ∈ insert (K + 1) t, x = n then 1 else 0) =
        if K + 1 ≤ n then (if ∑ x ∈ t, x = n - (K + 1) then 1 else 0) else 0 := by
    intro t ht
    have hKt : K + 1 ∉ t := fun h => hnot (Finset.mem_powerset.1 ht h)
    rw [Finset.sum_insert hKt]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl key]
  split_ifs <;> simp

/-- For `n ≤ K` the bound `K` on the parts is irrelevant. -/
theorem subsetCount_of_le (n : ℕ) : ∀ K, n ≤ K →
    ((Finset.Icc 1 K).powerset.filter (fun s => ∑ x ∈ s, x = n)).card =
      ((Finset.Icc 1 n).powerset.filter (fun s => ∑ x ∈ s, x = n)).card := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => rfl
  | succ K hK ih =>
    rw [subsetCount_succ, if_neg (by omega), add_zero, ih]

/-! ## The coefficient table of `∏ (1 + x^k)` -/

section Table

variable (N : ℕ) (t : ℕ → List ℕ) (h0 : t 0 = 1 :: List.replicate N 0)
  (hs : ∀ K, t (K + 1) = List.zipWith (· + ·) (t K) (List.replicate (K + 1) 0 ++ t K))
include h0 hs

theorem tbl_length (K : ℕ) : (t K).length = N + 1 := by
  induction K with
  | zero => simp [h0]
  | succ K ih => simp [hs, ih]

theorem tbl_getD (K : ℕ) : ∀ i ≤ N, (t K).getD i 0 =
    ((Finset.Icc 1 K).powerset.filter (fun s => ∑ x ∈ s, x = i)).card := by
  induction K with
  | zero =>
    intro i hi
    rw [subsetCount_zero]
    rcases i with _ | i
    · simp [h0]
    · simp [h0, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  | succ K ih =>
    intro i hi
    have hlen := tbl_length N t h0 hs K
    rw [subsetCount_succ, ← ih i hi]
    simp only [hs, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
    have h1 : i < (t K).length := by omega
    rw [List.getElem?_eq_getElem h1]
    by_cases hk : K + 1 ≤ i
    · rw [if_pos hk, ← ih (i - (K + 1)) (by omega), List.getElem?_append_right (by simp; omega)]
      simp only [List.length_replicate, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by omega)]
      simp
    · rw [if_neg hk, List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
      simp [show i < K + 1 by omega]

end Table

/-- One table gives every value `q(n)` with `n ≤ N`. -/
theorem strictPartitionCount_eq_rec (N n : ℕ) (hn : n ≤ N) :
    OMA.S_oeis_a239207.q n = (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) N).getD n 0 := by
  rw [strictPartitionCount_eq_subsetCount,
    tbl_getD N (fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) rfl (fun _ => rfl)
      N n hn,
    subsetCount_of_le n N hn]

/-- Partitions of `n` with every part at most `K`. -/
theorem pc_le_card (n : ℕ) : ∀ p : n.Partition, ∀ i ∈ p.parts, i ≤ n := by
  intro p i hi
  have := Multiset.le_sum_of_mem hi
  rw [p.parts_sum] at this
  exact this

theorem partitionCount_eq_bounded (n : ℕ) :
    OMA.S_oeis_a239207.pt n = (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ n)).card := by
  unfold OMA.S_oeis_a239207.pt
  rw [Finset.filter_true_of_mem (fun p _ => pc_le_card n p), Finset.card_univ]

theorem bounded_zero (n : ℕ) :
    (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ 0)).card =
      if n = 0 then 1 else 0 := by
  have key : ∀ p : n.Partition, (∀ i ∈ p.parts, i ≤ 0) ↔ p.parts = 0 := by
    intro p
    constructor
    · intro h
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro i hi
      have := p.parts_pos hi
      have := h i hi
      omega
    · intro h i hi
      rw [h] at hi
      simp at hi
  simp only [key]
  split_ifs with hn
  · subst hn
    rw [Finset.card_eq_one]
    refine ⟨Nat.Partition.indiscrete 0, ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; exact Subsingleton.elim _ _
    · intro _
      have := p.parts_sum
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro i hi
      have h1 := p.parts_pos hi
      have h2 := Multiset.le_sum_of_mem hi
      omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    have := p.parts_sum
    rw [hp] at this
    simp at this
    omega

theorem bounded_succ (K n : ℕ) :
    (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ K + 1)).card =
      (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ K)).card +
        if K + 1 ≤ n then
          (Finset.univ.filter (fun p : (n - (K + 1)).Partition => ∀ i ∈ p.parts, i ≤ K + 1)).card
        else 0 := by
  rw [← Finset.card_filter_add_card_filter_not (fun p : n.Partition => K + 1 ∈ p.parts),
    Finset.filter_filter, Finset.filter_filter, add_comm]
  congr 1
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, hK⟩ i hi
      have := h i hi
      have : i ≠ K + 1 := fun e => hK (e ▸ hi)
      omega
    · intro h
      exact ⟨fun i hi => by have := h i hi; omega, fun hm => by have := h _ hm; omega⟩
  · split_ifs with hn
    · refine Finset.card_bij'
        (fun p hp => Nat.Partition.partitionWithPartEquiv (by omega) hn
          ⟨p, (Finset.mem_filter.1 hp).2.2⟩)
        (fun q _ => ((Nat.Partition.partitionWithPartEquiv (n := n) (a := K + 1)
          (by omega) hn).symm q).1) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        intro i hi
        rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
        exact hp.1 i (Multiset.mem_of_mem_erase hi)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts]
        refine ⟨fun i hi => ?_, Multiset.mem_cons_self _ _⟩
        rcases Multiset.mem_cons.1 hi with h | h
        · omega
        · exact hq i h
      · intro p hp
        simp
      · intro q hq
        simp
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro p _ ⟨_, hm⟩
      have := pc_le_card n p _ hm
      omega


theorem bounded_of_le (n : ℕ) : ∀ K, n ≤ K →
    (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ K)).card =
      (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ n)).card := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => rfl
  | succ K hK ih => rw [bounded_succ, if_neg (by omega), add_zero, ih]

/-- The reversed scan computing `new i = old i + new (i - (k+1))`. -/
theorem scan_spec (N k : ℕ) (old : List ℕ) (f : ℕ → ℕ)
    (hf : ∀ i ≤ N, f i = old.getD i 0 + if k + 1 ≤ i then f (i - (k + 1)) else 0) :
    ∀ m ≤ N + 1, (Nat.rec (motive := fun _ => List ℕ) []
      (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) m).length = m ∧
      ∀ j < m, (Nat.rec (motive := fun _ => List ℕ) []
      (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) m).getD j 0 =
        f (m - 1 - j) := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hlen, hget⟩ := ih (by omega)
    refine ⟨congrArg Nat.succ hlen, ?_⟩
    intro j hj
    rcases j with _ | j
    · show List.getD (_ :: _) 0 0 = _
      rw [List.getD_cons_zero, show m + 1 - 1 - 0 = m by omega, hf m (by omega)]
      congr 1
      split_ifs with h
      · rw [hget k (by omega)]; congr 1; omega
      · rfl
    · show List.getD (_ :: _) (j + 1) 0 = _
      rw [List.getD_cons_succ, hget j (by omega)]
      congr 1; omega

theorem getD_reverse_of_lt (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    l.reverse.getD i 0 = l.getD (l.length - 1 - i) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse hi]

theorem scan_rev (N k : ℕ) (old : List ℕ) (f : ℕ → ℕ)
    (hf : ∀ i ≤ N, f i = old.getD i 0 + if k + 1 ≤ i then f (i - (k + 1)) else 0) :
    ∀ i ≤ N, (Nat.rec (motive := fun _ => List ℕ) []
      (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse.getD
        i 0 = f i := by
  intro i hi
  obtain ⟨hlen, hget⟩ := scan_spec N k old f hf (N + 1) le_rfl
  rw [getD_reverse_of_lt _ i (by omega), hlen, hget _ (by omega)]
  congr 1; omega

/-- Row `K` of the table holds the number of partitions of `i` with parts `≤ K`. -/
theorem prow_spec (N : ℕ) (K : ℕ) :
    (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
        (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse)
      K).length = N + 1 ∧
    ∀ i ≤ N, (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
        (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse)
      K).getD i 0 =
      (Finset.univ.filter (fun p : i.Partition => ∀ j ∈ p.parts, j ≤ K)).card := by
  induction K with
  | zero =>
    refine ⟨by simp, fun i hi => ?_⟩
    rw [bounded_zero]
    rcases i with _ | i
    · simp
    · simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  | succ K ih =>
    obtain ⟨_, hrow⟩ := ih
    have hf : ∀ i ≤ N,
        (Finset.univ.filter (fun p : i.Partition => ∀ j ∈ p.parts, j ≤ K + 1)).card =
          (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
            (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
              (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r)
                (N + 1)).reverse) K).getD i 0 +
          if K + 1 ≤ i then
            (Finset.univ.filter (fun p : (i - (K + 1)).Partition => ∀ j ∈ p.parts, j ≤ K + 1)).card
          else 0 := by
      intro i hi
      rw [hrow i hi, bounded_succ]
    obtain ⟨hlen, _⟩ := scan_spec N K _ _ hf (N + 1) le_rfl
    exact ⟨by simp only [List.length_reverse]; exact hlen, scan_rev N K _ _ hf⟩

/-- One table gives every value `p(n)` with `n ≤ N`. -/
theorem partitionCount_eq_rec (N n : ℕ) (hn : n ≤ N) :
    OMA.S_oeis_a239207.pt n = (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
        (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse)
      N).getD n 0 := by
  rw [(prow_spec N N).2 n hn, bounded_of_le n N hn, ← partitionCount_eq_bounded]


/-- A packed list with slot width `w` is less than `2 ^ (w * length)`. -/
theorem pack_lt (w : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ w) :
    l.foldr (fun a acc => a + 2 ^ w * acc) 0 < 2 ^ (w * l.length) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a < 2 ^ w := hl a (by simp)
    have hP := ih (fun x hx => hl x (by simp [hx]))
    simp only [List.foldr_cons, List.length_cons]
    calc a + 2 ^ w * l.foldr (fun a acc => a + 2 ^ w * acc) 0
        < 2 ^ w * (l.foldr (fun a acc => a + 2 ^ w * acc) 0 + 1) := by rw [mul_add]; omega
      _ ≤ 2 ^ w * 2 ^ (w * l.length) := Nat.mul_le_mul_left _ hP
      _ = 2 ^ (w * (l.length + 1)) := by rw [← pow_add]; ring_nf

/-- Slot `i` of a packed list is entry `i`. -/
theorem pack_digit (w : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ w) (i : ℕ) :
    (l.foldr (fun a acc => a + 2 ^ w * acc) 0 / 2 ^ (w * i)) % 2 ^ w = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    have ha : a < 2 ^ w := hl a (by simp)
    have hl' : ∀ x ∈ l, x < 2 ^ w := fun x hx => hl x (by simp [hx])
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    simp only [List.foldr_cons]
    rcases i with _ | i
    · rw [mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      simp
    · rw [show w * (i + 1) = w + w * i by ring, pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ha, zero_add, ih hl' i]
      simp

theorem pack_append (w : ℕ) (l₁ l₂ : List ℕ) :
    (l₁ ++ l₂).foldr (fun a acc => a + 2 ^ w * acc) 0 =
      l₁.foldr (fun a acc => a + 2 ^ w * acc) 0 +
        2 ^ (w * l₁.length) * l₂.foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih =>
    simp only [List.cons_append, List.foldr_cons, List.length_cons, ih]
    rw [show w * (l₁.length + 1) = w + w * l₁.length by ring, pow_add]
    ring

theorem pack_replicate_zero (w k : ℕ) :
    (List.replicate k 0).foldr (fun a acc => a + 2 ^ w * acc) 0 = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

/-- A shift by `k` slots is a multiplication by `2 ^ (w * k)`. -/
theorem pack_shift (w k : ℕ) (l : List ℕ) :
    (List.replicate k 0 ++ l).foldr (fun a acc => a + 2 ^ w * acc) 0 =
      2 ^ (w * k) * l.foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  rw [pack_append, pack_replicate_zero, List.length_replicate, zero_add]

/-- Entrywise addition (equal lengths) is addition of the packed numbers. -/
theorem pack_add (w : ℕ) (l₁ l₂ : List ℕ) (h : l₁.length = l₂.length) :
    (List.zipWith (· + ·) l₁ l₂).foldr (fun a acc => a + 2 ^ w * acc) 0 =
      l₁.foldr (fun a acc => a + 2 ^ w * acc) 0 + l₂.foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons b l₂ =>
      simp only [List.zipWith_cons_cons, List.foldr_cons, List.length_cons] at h ⊢
      rw [ih l₂ (by omega)]
      ring

/-- Truncation to `m` entries is reduction modulo `2 ^ (w * m)`. -/
theorem pack_take (w m : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ w) :
    (l.take m).foldr (fun a acc => a + 2 ^ w * acc) 0 =
      l.foldr (fun a acc => a + 2 ^ w * acc) 0 % 2 ^ (w * m) := by
  have hsplit := pack_append w (l.take m) (l.drop m)
  rw [List.take_append_drop] at hsplit
  have hlt := pack_lt w (l.take m) (fun x hx => hl x (List.mem_of_mem_take hx))
  rw [List.length_take] at hsplit hlt
  rcases le_total m l.length with hm | hm
  · rw [min_eq_left hm] at hsplit hlt
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · rw [min_eq_right hm] at hsplit hlt
    rw [List.take_of_length_le hm]
    have hfull := pack_lt w l hl
    refine (Nat.mod_eq_of_lt (lt_of_lt_of_le hfull ?_)).symm
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hm)

/-! ### The packed q-table -/

section PackQ

variable (w N : ℕ) (hw : N < w) (t : ℕ → List ℕ) (h0 : t 0 = 1 :: List.replicate N 0)
  (hs : ∀ K, t (K + 1) = List.zipWith (· + ·) (t K) (List.replicate (K + 1) 0 ++ t K))
  (Q : ℕ → ℕ) (hQ0 : Q 0 = 1)
  (hQs : ∀ K, Q (K + 1) = Q K + (2 ^ (w * (K + 1)) * Q K) % 2 ^ (w * (N + 1)))
include h0 hs

theorem tbl_entry_le (K x : ℕ) (hx : x ∈ t K) : x ≤ 2 ^ K := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have hlen := tbl_length N t h0 hs K
  have h := tbl_getD N t h0 hs K i (by omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  rw [h]
  calc _ ≤ ((Finset.Icc 1 K).powerset).card := Finset.card_filter_le _ _
    _ = 2 ^ K := by rw [Finset.card_powerset, Nat.card_Icc]; congr 1

include hw hQ0 hQs in
theorem Q_eq_pack : ∀ K ≤ N, Q K = (t K).foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  intro K hK
  induction K with
  | zero =>
    rw [hQ0, h0]
    simp only [List.foldr_cons, pack_replicate_zero]
    ring
  | succ K ih =>
    have hl := tbl_length N t h0 hs K
    have hbound : ∀ x ∈ List.replicate (K + 1) 0 ++ t K, x < 2 ^ w := by
      intro x hx
      rcases List.mem_append.1 hx with h | h
      · rw [List.eq_of_mem_replicate h]; exact Nat.two_pow_pos w
      · exact lt_of_le_of_lt (tbl_entry_le N t h0 hs K x h)
          (Nat.pow_lt_pow_right (by norm_num) (by omega))
    rw [hQs, ih (by omega), hs, List.zipWith_eq_zipWith_take_min]
    have hmin : min (t K).length (List.replicate (K + 1) 0 ++ t K).length = N + 1 := by
      simp [hl]
    rw [hmin, List.take_of_length_le (by omega),
      pack_add w _ _ (by simp [hl]), pack_take w (N + 1) _ hbound, pack_shift]

end PackQ

/-- `q(n)` is slot `n` of the packed q-table. -/
theorem strictPartitionCount_eq_packed (w N n : ℕ) (hw : N < w) (hn : n ≤ N) :
    OMA.S_oeis_a239207.q n = ((Nat.rec (motive := fun _ => ℕ) 1
      (fun K B => B + (2 ^ (w * (K + 1)) * B) % 2 ^ (w * (N + 1))) N) / 2 ^ (w * n)) % 2 ^ w := by
  have ht0 : (fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) 0 =
      1 :: List.replicate N 0 := rfl
  have hts : ∀ K, (fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) (K + 1) =
      List.zipWith (· + ·) ((fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
        (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) K)
        (List.replicate (K + 1) 0 ++ (fun K => Nat.rec (motive := fun _ => List ℕ)
          (1 :: List.replicate N 0)
          (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) K) :=
    fun _ => rfl
  rw [Q_eq_pack w N hw _ ht0 hts (fun K => Nat.rec (motive := fun _ => ℕ) 1
      (fun K B => B + (2 ^ (w * (K + 1)) * B) % 2 ^ (w * (N + 1))) K) rfl (fun _ => rfl) N le_rfl,
    pack_digit w _ (fun x hx => lt_of_le_of_lt (tbl_entry_le N _ ht0 hts N x hx)
      (Nat.pow_lt_pow_right (by norm_num) hw)) n]
  exact strictPartitionCount_eq_rec N n hn

theorem partitionCount_le_two_pow (n : ℕ) : OMA.S_oeis_a239207.pt n ≤ 2 ^ n := by
  unfold OMA.S_oeis_a239207.pt
  calc Fintype.card (Nat.Partition n) ≤ Fintype.card (Composition n) :=
        Fintype.card_le_of_surjective _ Nat.Partition.ofComposition_surj
    _ = 2 ^ (n - 1) := composition_card n
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Horner iteration: if `P ≡ A + X P`, then `P ≡ A (1 + X + ⋯ + X^j) + X^(j+1) P`. -/
theorem geo_iter (A P X M : ℕ) (G : ℕ → ℕ) (hG0 : G 0 = 1)
    (hGs : ∀ j, G (j + 1) = (1 + X * G j) % M) (h : P ≡ A + X * P [MOD M]) :
    ∀ j, P ≡ A * G j + X ^ (j + 1) * P [MOD M] := by
  intro j
  induction j with
  | zero => simpa [hG0] using h
  | succ j ih =>
    have step : P ≡ A + X * (A * G j + X ^ (j + 1) * P) [MOD M] :=
      h.trans (Nat.ModEq.add_left _ (Nat.ModEq.mul_left _ ih))
    refine step.trans ?_
    have e : A + X * (A * G j + X ^ (j + 1) * P) =
        A * (1 + X * G j) + X ^ (j + 1 + 1) * P := by ring
    rw [e, hGs]
    exact Nat.ModEq.add_right _ (Nat.ModEq.mul_left _ (Nat.mod_modEq _ _).symm)

section PackP

variable (w N : ℕ) (hw : N < w) (pr : ℕ → List ℕ)
  (hpr : ∀ K, pr K = Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
    (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
      (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse) K)
include hpr

theorem pr_length (K : ℕ) : (pr K).length = N + 1 := by rw [hpr]; exact (prow_spec N K).1

theorem pr_getD (K i : ℕ) (hi : i ≤ N) : (pr K).getD i 0 =
    (Finset.univ.filter (fun p : i.Partition => ∀ j ∈ p.parts, j ≤ K)).card := by
  rw [hpr]; exact (prow_spec N K).2 i hi

include hw in
theorem pr_entry_lt (K x : ℕ) (hx : x ∈ pr K) : x < 2 ^ w := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have hlen := pr_length N pr hpr K
  have h := pr_getD N pr hpr K i (by omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  rw [h]
  calc _ ≤ (Finset.univ : Finset i.Partition).card := Finset.card_filter_le _ _
    _ = OMA.S_oeis_a239207.pt i := by rw [Finset.card_univ]; rfl
    _ ≤ 2 ^ i := partitionCount_le_two_pow i
    _ < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- The list identity behind the packed step: `new = old + shift (K+1) new`, truncated. -/
theorem pr_succ_eq (K : ℕ) : pr (K + 1) =
    List.zipWith (· + ·) (pr K) ((List.replicate (K + 1) 0 ++ pr (K + 1)).take (N + 1)) := by
  apply List.ext_getElem
  · simp [pr_length N pr hpr]
  · intro i h1 h2
    have hi : i ≤ N := by rw [pr_length N pr hpr] at h1; omega
    have e1 := pr_getD N pr hpr (K + 1) i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at e1
    rw [e1, List.getElem_zipWith, List.getElem_take, bounded_succ]
    have e0 := pr_getD N pr hpr K i hi
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [pr_length N pr hpr]; omega), Option.getD_some] at e0
    rw [e0]
    congr 1
    by_cases hk : K + 1 ≤ i
    · rw [if_pos hk, List.getElem_append_right (by simp; omega)]
      have e2 := pr_getD N pr hpr (K + 1) (i - (K + 1)) (by omega)
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [pr_length N pr hpr]; omega), Option.getD_some] at e2
      simp only [List.length_replicate]
      rw [e2]
    · rw [if_neg hk, List.getElem_append_left (by simp; omega)]
      simp

include hw in
theorem P_eq_pack (P : ℕ → ℕ) (hP0 : P 0 = 1)
    (hPs : ∀ K, P (K + 1) = (P K * Nat.rec (motive := fun _ => ℕ) 1
      (fun _ g => (1 + 2 ^ (w * (K + 1)) * g) % 2 ^ (w * (N + 1))) (N / (K + 1)))
        % 2 ^ (w * (N + 1))) :
    ∀ K, P K = (pr K).foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  intro K
  induction K with
  | zero =>
    rw [hP0, hpr]
    show 1 = (1 :: List.replicate N 0).foldr (fun a acc => a + 2 ^ w * acc) 0
    simp only [List.foldr_cons, pack_replicate_zero]; ring
  | succ K ih =>
    set M := 2 ^ (w * (N + 1)) with hM
    set X := 2 ^ (w * (K + 1)) with hX
    set A := (pr K).foldr (fun a acc => a + 2 ^ w * acc) 0
    set Pk := (pr (K + 1)).foldr (fun a acc => a + 2 ^ w * acc) 0 with hPk
    have hbound : ∀ x ∈ List.replicate (K + 1) 0 ++ pr (K + 1), x < 2 ^ w := by
      intro x hx
      rcases List.mem_append.1 hx with h | h
      · rw [List.eq_of_mem_replicate h]; exact Nat.two_pow_pos w
      · exact pr_entry_lt w N hw pr hpr (K + 1) x h
    have hP : Pk = A + (X * Pk) % M := by
      rw [hPk]
      conv_lhs => rw [pr_succ_eq N pr hpr K]
      rw [pack_add w _ _ (by simp [pr_length N pr hpr]), pack_take w (N + 1) _ hbound,
        pack_shift]
    have hPlt : Pk < M := by
      have := pack_lt w (pr (K + 1)) (fun x hx => pr_entry_lt w N hw pr hpr (K + 1) x hx)
      rwa [pr_length N pr hpr] at this
    have hmod : Pk ≡ A + X * Pk [MOD M] := by
      conv_lhs => rw [hP]
      exact Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
    have hit := geo_iter A Pk X M (fun j => Nat.rec (motive := fun _ => ℕ) 1
      (fun _ g => (1 + X * g) % M) j) rfl (fun _ => rfl) hmod (N / (K + 1))
    have hdvd : M ∣ X ^ (N / (K + 1) + 1) := by
      rw [hM, hX, ← pow_mul]
      apply Nat.pow_dvd_pow
      have : N + 1 ≤ (K + 1) * (N / (K + 1) + 1) := Nat.lt_mul_div_succ N (by omega)
      calc w * (N + 1) ≤ w * ((K + 1) * (N / (K + 1) + 1)) := Nat.mul_le_mul_left _ this
        _ = w * (K + 1) * (N / (K + 1) + 1) := by ring
    have hzero : X ^ (N / (K + 1) + 1) * Pk ≡ 0 [MOD M] :=
      (Nat.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_right hdvd Pk))
    have hfin := hit.trans (Nat.ModEq.add_left _ hzero)
    rw [add_zero] at hfin
    rw [hPs, ih]
    exact Eq.trans (hfin.symm : _ % M = Pk % M) (Nat.mod_eq_of_lt hPlt)

end PackP

/-- `p(n)` is slot `n` of the packed p-table. -/
theorem partitionCount_eq_packed (w N n : ℕ) (hw : N < w) (hn : n ≤ N) :
    OMA.S_oeis_a239207.pt n = ((Nat.rec (motive := fun _ => ℕ) 1
      (fun K B => (B * Nat.rec (motive := fun _ => ℕ) 1
        (fun _ g => (1 + 2 ^ (w * (K + 1)) * g) % 2 ^ (w * (N + 1))) (N / (K + 1)))
          % 2 ^ (w * (N + 1))) N) / 2 ^ (w * n)) % 2 ^ w := by
  have hpr : ∀ K, (fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
        (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse)
      K) K = Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
        (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse) K :=
    fun _ => rfl
  rw [P_eq_pack w N hw _ hpr (fun K => Nat.rec (motive := fun _ => ℕ) 1
      (fun K B => (B * Nat.rec (motive := fun _ => ℕ) 1
        (fun _ g => (1 + 2 ^ (w * (K + 1)) * g) % 2 ^ (w * (N + 1))) (N / (K + 1)))
          % 2 ^ (w * (N + 1))) K) rfl (fun _ => rfl) N,
    pack_digit w _ (fun x hx => pr_entry_lt w N hw _ hpr N x hx) n]
  exact partitionCount_eq_rec N n hn

/-- Evaluate the truncated geometric factor by a single natural division. -/
theorem geom_fast (X M j : ℕ) (hx : 1 < X) (hm : 1 < M) :
    Nat.rec (motive := fun _ => ℕ) 1 (fun _ g => (1 + X * g) % M) j =
      ((X^(j+1)-1)/(X-1)) % M := by
  let F (t : ℕ) := Nat.rec (motive := fun _ => ℕ) 1 (fun _ g => 1 + X*g) t
  have series (t : ℕ) : F t * (X-1) + 1 = X^(t+1) := by
    induction t with
    | zero => change 1 * (X-1) + 1 = X^1; simp; omega
    | succ t ih =>
      change (1+X*F t)*(X-1)+1 = X^(t+1+1)
      rw [pow_succ, ← ih]
      have h : X-1+1 = X := by omega
      calc
        _ = F t*(X-1)*X + (X-1+1) := by ring
        _ = _ := by rw [h]; ring
  have reduction (t : ℕ) :
      Nat.rec (motive := fun _ => ℕ) 1 (fun _ g => (1 + X*g) % M) t = F t % M := by
    induction t with
    | zero => exact (Nat.mod_eq_of_lt hm).symm
    | succ t ih =>
      change (1+X*_ ) % M = (1+ X*F t) % M
      rw [ih]
      exact Nat.ModEq.add_left 1 (Nat.ModEq.mul_left X (Nat.mod_modEq _ _))
  rw [reduction, ← series, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

theorem partitionCount_eq_fast (w N n : ℕ) (hw : N < w) (hn : n ≤ N) :
    OMA.S_oeis_a239207.pt n = ((Nat.rec (motive := fun _ => ℕ) 1 (fun K B =>
      (B * (((2 ^ (w*(K+1)*(N/(K+1)+1))-1) / (2 ^ (w*(K+1))-1)) % 2 ^ (w*(N+1))))
        % 2 ^ (w*(N+1))) N) / 2^(w*n)) % 2^w := by
  rw [partitionCount_eq_packed w N n hw hn]
  have hwpos : 0 < w := by omega
  have factor (K : ℕ) :
      Nat.rec (motive := fun _ => ℕ) 1
        (fun _ g => (1+2^(w*(K+1))*g) % 2^(w*(N+1))) (N/(K+1)) =
        ((2^(w*(K+1)*(N/(K+1)+1))-1)/(2^(w*(K+1))-1)) % 2^(w*(N+1)) := by
    rw [geom_fast, ← pow_mul] <;> apply Nat.one_lt_two_pow <;> positivity
  simp_rw [factor]

/-- Read one coefficient of a natural number whose slots have equal width. -/
def digit (width packed i : ℕ) : ℕ := (packed / 2 ^ (width * i)) % 2 ^ width

/-- Coefficients of the ordinary partition function, indexed from zero. -/
def pValue (n : ℕ) : ℕ := digit 112 0x12fb2cbba08b7497cc0aa1c42f70123ea17b8360531d527ecdf6cba0118950e0f9e0caaa58bc468ce93010daf4ce722190164580f4f91290103349c657ffc65cfc5fe53fca500f920ed239178330d0ec6fd23f400ef7056ad15de44a90203274f1600e61f160f7f76f9cfe7a5b2220300dd298c764304467ddaf5e1685e00d48c3dd42c5b55d3ab9aea07f500cc43cf993f85d3f84c9feee38300c44d0774b22ae9c69003de13b400bca4ca228d28337beca6ed8ab100b5481a448a456237f7ec36de3400ae341745c5cb9380135440980000a765fc48df8483f002d9b7a87800a0db1f202a3f4c5d052d5af4aa009a90ef4f8c710b64c2ab1a757c009484f517b7e1506a09c71baa40008eb4d08a618cf8c2618ca4469f00891e38a72607f3cfb410ea0f4e0083befa80c9a7a87ed1db42dff7007e94f86a86a5e6e4bf84f82ab200799e292d1e37f752ba010be04d0074d897436447c8989ef7a08500007042601e0016f87ef4c6a64a0a006bd9b36e1e95b32101e5a6f97e00679cd276d5a2a33c1e99f80e8a00638a0f64f9be93517423d2df83005f9fccad29fe5651b4169a3b59005bdc7c6fd831315de1d16add5500583e9fe31549adb9e92f64fd5e0054c4c6c1ec1b7cb2300073617e00516d8ec116734486970ec6fc0d004e37a308da6dc03154763084be004b21bbb3dfc2e13eef21abfe2200482a9d52ce78871053c9a253f600455118748a1f272a9a1ef7994e0042940932de5a4d1b5f45ff21f9003ff256c37307642fcbbeb0f26b003d6af30cdfd79b567e7e67f68d003afcda3fb8a61ba9ab221613660038a712736d3b01c32f5fef0be6003668ab46d885c2bde6efea3a61003440bd845ca799bb87124a58db00322e6ac96a6875fefa2fe29b1b003030dd3153e7538edd73d1d2c3002e4747034b8217dea8a5787a0e002c70e26371119e8b309a5554f2002aacf106d0acba1bcb4f7c9f770028fabbea373125e0c348f77072002759930bc1d3de80d3ba508bc20025c8cd270ef3a19fcefabaa0ac002447c773f7588c681b893bde980022d5e567b7f37f5e604a41d8610021729078750f2a597f51b2ed4f00201d37e300bbf0a0b50c44eed3001ed55072cf0f4664417231b8a1001d9a544c03973982b22dc7f606001c6bc2b784239834536531cbb4001b491ff0fdc00d5864f06de0cf001a31f4f6c96da167dcb9910533001925cf5b9ed6c68a9a1c56a03c001824411a03df792d11a4e45c9700172ce069689374a537c29a10dc00163f4794df8f0df2a83895f86500155b14d363945790ac390f580c00147fea219b8dc7a0fec1725e470013ad6d1d0eca121d600cd201ca0012e346e0bbc2486107561d8dfb00122123e3043bedcd2fa4f784e1001166b3d4e214920c66c68699720010b3a982587bf748f5f46af1ce001007bab415d4d78ed9a9160f90000f62a0123ae34ec1f3249a3203000ec415083c5ac6bb38c862def8000e2bd7a9d4444b36805e858a2f000d99a898f91962ba0413b442a4000d0d4aecd0cf367565fca07262000c8684199669f3aa6904ce6714000c051bd9690927a77837b4d900000b88dc15fbb3612ac47375bffe000b1190d31d79ddbb014a560c43000a9f081a11dc73c02559ae0d6c000a3111e5b1a27e1b80df2f48f30009c7800f4ca7478be339ba80e3000962263c455f8b53faf86db21d000900d9cc5f221097ecb2bea5970008a371c8b87f63c066642dd705000849c6d36b34378c190afd70a10007f3b317cb7f3886bd1c93614f0007a1123b40de1386594060edc3000751c14eb26e4a1cd07acf6ef40007059ec08165285706a51d81c80006bc8a4f0c46f2b14373714f9f00067664fbb5b82b36c278608f9400063310fe69f4c3f6917dab36300005f271b99e2834601ecd77e5af0005b46baec50ed71f2d1a5fa67d000578e4733474af7e0284c47f3500053fc2a5774fde79ae706c93f6000508ede3085da126a0a584108c0004d44ebe714fd010d83aa1e1ef0004a1ceb5cabe7a57d363a639130004715829993581ce15ca22998a000442d65403d907ab63d51c217a0004163540613d240afb19e010930003eb61c3172dc5b199f2e97b3d0003c24971ca42d266c811d33e0300039ada9bda3aaaafcfbf4caf53000375044328322b4f0824f1e339000350b61523ed23add0dada611700032de0641d7d162827a5e8724200030c7420d8adee2b164d9c93790002ec62d45fb942aceeeae870690002cd9e9a12d8b1d8f144adb1ba0002b01a19f266fdf13f8858666d000293c8832155cb9543e432f6050002789d869dd34e9c50ee9d8d6900025e8d522e0fccc61099997a180002458c8b7f26bb450962fd53d800022d904b744255e75fe282f3200002168e19a422f9dca3e43660710002007be80345432f5a6b660b6c0001eb500eb8f2ff681e2d27e3930001d701481d9b71f2702148b5730001c386ace0df3b25d3ab6ca4380001b0d7b055cb69e0932e38c83400019eec1ce3cdebdab0e849b66300018dbc109afbaaf5a60175a85400017d3ff9ea4e3f54db364ae3b700016d7094768c2fd276246054bf00015e46e6109b5512c238c48a1b00014fbc3bca091007cac521f968000141ca27269fb2fb4b82770b590001346a7b69ebb54c784cf04eca000127974aff9e1d06e6bc287fcf00011b4ae4fdc3ef92c6f2f7860300010f7fd2bfd4824d983b06607100010430d599a2264668823e60950000f958e4a141f53fa6013df02d0000eef32a8f08730a40474a91980000e4fb03b2c1523ee9d0c426b80000db6bfbfd50f001ded24773e30000d241cd1df6142f7227c11b930000c9785cb26a2beaca31e826c00000c10bba892597c7e2f78d8ee10000b8f81ef514beb53eeeaedb950000b139e932116e8b1c346e7b070000a9cd9dd97aa4ecf05768cb2b0000a2afe5664b3197616eee8cbb00009bdd8ac815b8a096007563c8000095537a045279b92281bfa1c400008f0ebee570e3a0d6476de9a60000890c83b7246a66fa9a99f5230000834a100f694e58e6c219676400007dc4c7a3c309e14ae3ede5f60000787a292a3af0dd80349c3e8a00007367cd45aa34d207c693de0700006e8b657cdef9e2985b09bc25000069e2bb3c3078d8161e6c9b080000656baee11a4decb665b0e4b60000612436cf7b127afb7b936d3000005d0a5e9016344a7f553426cf0000591c45f7fcaf9c7851945b1e00005558205883dcb27f2bd48a39000051bc33b774ed881974cc5a9900004e46d80f230068e9630dce8a00004af6769618d6cf473dd9fe92000047c9890e12493bcc73478971000044be9919f87f08d08053fc03000041d43f9a9ac07304eea87b6100003f092411e06f66cab93ac96a00003c5bfc0c334d11786af76858000039cb8a8fe3b4b0a8674abc1b000037569f924adbbaea25a6358d000034fc17727179f014532f0ef6000032bada7903756084a04fe37700003091dc5d5b5471a98dc2a6b400002e801bcf7246b074f7522db500002c84a2068392077a2a23be8200002a9e825434192b8e46462d0e000028ccd9bc1086b166e803023d0000270ece8f366add076e9fcafb00002563900bfe4d895330b2f727000023ca56017e563d34bf6d18b0000022426076bebf1da365cc98ab000020caf7557ac8c04177cd2f0800001f636a184a5935d1f90d568900001e0b0f7c11d4eadcfa7a626e00001cc14534971849d2b7a7480a00001b856fa41bc26d36d56225fd00001a56f995de3f8c53fae1905f0000193553fb64324d20927670fb0000181ff5ac72017f4b34a403d0000017165b2994693c95d4e53f7500001618066121fe8b4a4fd2a471000015247e769b98c7eafa1ec3a20000143b4f8c538fab8555528c2f0000135c0a8f44ad343c83332871000012864505029b3e8ccda87c6b000011b998dbae72cf6e634c6132000010f5a43bdae9fd1d21e325ee0000103a095c4c6ab52168fbef7a00000f866e57822341b6786c43ff00000eda7d02f5df249414eed90a00000e35e2c8012e6ec59083ac6a00000d98507e57110020176fc58e00000d017a480204b9dc590ecaf900000c71176ed6f79772e08f181b00000be6e2434e3b5cdc4da9733800000b6297fcb42e16c2d69bb95c00000ae3f89aa3db782e0b679e7d00000a6ac6c7be654277e43de16e000009f6c7bd9286abd4d5736dd700000987c329a8064a325472ff740000091d8313a3659ca3bbbae016000008b7d3c476931b38e30892150000085683ae93d5db37acf1755e000007f9635718969c46321cf046000007a0453fe61380e73c34dbee0000074afdd29e7022e5feddd415000006f9634c7cf512561e1b24ed000006ab4dab00ae855be228f12400000660969960f3e91af36a3eb000000619195ec3b79aa68ec16d6c000005d4b2cd2dd11565bbc1e50a00000593413125c2e43397e4b0ec00000554a44201ca4b0c24c2f27600000518bd12da4f88536f10342e000004df6e041a1452c5cfc2622e000004a89ab5a5c1823c9729866d0000047427f994b627342954aaf100000441fbc775386b91431a8ca000000411fd301664e65e024036de000003e41451d2725596a6595c40000003b82a4d54175b9c892199c00000038e293ad214b7d0aa0f5ef900000365fc1fbc19d20bd481d6970000033f8ee4d46a31d04dd71b280000031ace4cb1d9e3a250151d38000002f7a7eaa5e3c77d56136f17000002d60a1a02c883a5c55daba2000002b5e3f5bdce511f168288ad00000297255069e2359819b33f6700000279beac87017eac63366c5d0000025da13522f79146efa7226e00000242beb6c81f655ba7329463000002290998b6fa62a3def1846c0000021074d6678ed85cbd785740000001f8f3f94f9ffc8d6ee7dca1000001e27b12eaef5ab51ad3c103000001ccfeb702d4d69938b656ce000001b873f632960b51b1b58f2f000001a4d058a600c6271d3423c30000019209d90fe5d67f230bb4980000018016dfd62a4acb85d02ca80000016eee3e713cad104396314e0000015e872afcd2c0d0249802610000014ed93bf7e9e73c9aeb602b0000013fdc64321974623ca4b16f0000013188eee45a2ffad1345a9b00000123d77bf379bc44d9e4c7a400000116c0fc5a82fbbf817ea4570000010a3eaebb7688c68a0ef825000000fe4a1c14bf3e33351926ab000000f2dd1499df62ba45a630ae000000e7f1acade29f4de5f96e5c000000dd8239fe302f9988d6d045000000d38950bc67172a38f98a35000000ca01c0f5fc3a888aaf8e8d000000c0e694085f7473881b7e89000000b8330a3079b9b3c1cc9a39000000afe29834628af516baf51c000000a7f0e52636e9d42d20ff73000000a059c83f073c34558019c5000000991946d0dc8e5c6b2d5cd3000000922b924edff6796531365f0000008b8d066ab903e317ef21cd000000853a274641a4a4abc74faa0000007f2f9fb8b74715effc66c1000000796a3fa699bbea44ea6b0100000073e6fa6b70fbdab638ba3c0000006ea2e554bb00443c4f9205000000699b362d4acef7ab9b762900000064cd41d8694145ccfc2a0e00000060367afc0f5ee76ca2a3fd0000005bd470b998f5b0c1f089f200000057a4cd7454d3c7a43ee85d00000053a555a55e4ecf5e37c0160000004fd3e6bc31f702e1b9824e0000004c2e760b75195a5ed8aa4d00000048b30fc16d6ac3ea11de47000000455fd5ebab8426fb4c6ec60000004232ff85701a0e3a5ede360000003f2ad79058bb685c7738c20000003c45bc36e5bb3f32a97b2100000039821df86f655df04055c000000036de7ede2513f6835a2a96000000345971b8b4dbe7f9493ba600000031f199663ea0bf15f8b2b30000002fa5a820392be9774ccc380000002d745ed0f3aa89c25521200000002b5c8c7061714a24f4d722000000295d0d67e160907ceee9530000002774cafcb577313e83990500000025a2bac0e255e272f37caa00000023e5de0a3166f36445c49b000000223d416f1350a5b743a4e800000020a7fc49230c9cd0a225e30000001f25303d0cb58aad6786ff0000001db408c79d980f7dd669970000001c53bacfc5930d3b1c7eec0000001b03843d541bb39debfbf200000019c2ab943d85cf0499936b00000018907f94374941a6ef6649000000176c56dc7c1ad7ce7d21cc00000016558f938a9b2f63c30dc9000000154b8f12b3506fe3cf7220000000144dc1954c63c63fbb9be5000000135b99eb6365c6059f913e0000001274912fc6fbf390887ce40000001198268143ff3abe7df64900000010c5debef3101f9a237df00000000ffd44477529317231c8680000000f3de6baff15f974cdc3800000000e875ac01519431e421f7c0000000dd939cad94e7b92877ee30000000d3321e6d099ed268767750000000c94b5830321fd7a9dd6040000000bfd9b405e7946b70e8f5a0000000b6d7dc240af6ca3569f100000000ae40b81149403a642d81f0000000a60f69ee86e88164cd5e700000009e3f4bde96d8b6dc0682d000000096cbed8aef256716daecb00000008fb111c41c8e011f8be7f000000088eaac3cc2c2f3328556400000008274df5e04efb842c8e4800000007c4bfa343df3e8d991aad0000000766c7672fc1c3d10eade1000000070d2f68f3f1b49e9ddc4600000006b7c43ef0267d9c1daab1000000066654d2d282b7b34aed7c0000000618b2470e366acdce333b00000005ceafdd7c91dcea6a6415000000058822df1ba045c9a2f5b20000000544e284dde845e286ce910000000504c7e17f7db3c609c67500000004c7adcc550b86fcf1f73c000000048d70cd09feea576399570000000455ef08436d4f525f4c740000000421082d1dc718e157429000000003ee9d637bcfba7e7cb50100000003be913b1dc23767b62c4a0000000390c79b77e774c5b24214000000036525b44048fa321dc296000000033b91eeab813c4b8d86860000000313f3df510786d4b74aad00000002ee3438afa4bf9b6e8e2200000002ca3cbe4b13af151ca01b00000002a7f8385c17df28a452e4000000028752680ca4a9819330ca000000026837fc39f041bd179666000000024a9686b696b4ace192f1000000022e5c72072d5c3cedf483000000021378f793e99bed33106700000001f9dc164a350c9fd5ae6e00000001e17689a9463343cfe57000000001ca39c135076c7c00d2b800000001b417d84acdbbb7d32b47000000019f038e538f5cc5e06037000000018af03f4f7d71145fabd80000000177d1dcb70e5228b4b3c500000001659ce6adb560ec2c2eb90000000154466582abafa32537b30000000143c3e37c585cd827a24f00000001340b66eb0aa0ab84082c0000000125136c7fdf8055f6069f0000000116d2e1e4cd34447a4a310000000109412092f3029f719acd00000000fc55e8e46998a6a647c100000000f0095d5ef1a8f98cd22600000000e453fe34f94a8c8367a500000000d92ea4fa8f93cbc83a2e00000000ce92808bf6482223364000000000c47911239deac052fbc300000000badc249d6ebca19f34bf00000000b1b5d2e55b598b547e3b00000000a9007a8f4de26ab2f2ef00000000a0b6bd9698b252d8d2390000000098d37e432608afcbf398000000009151dc32b82f603c3fdd000000008a2d31849c6afefd234c0000000083611026475585d27518000000007ce93f3f608998139af80000000076c1b8bbd631ac83776c0000000070e6a6f29ef437ce044b000000006b546267e1e02a9227900000000066076fa948a13a9ae2db0000000060fc7d43500a59704796000000005c3061ce768302244fb00000000057a01a133664952ec26b000000005348c743c4c6eae4c834000000004f27ad4a9a9006365836000000004b3a312cd717d2f9b3eb00000000477dd77f97f23184f5670000000043f042ef6a0f10237c7700000000408f32d903a4aa21d9a7000000003d5881f27e29958ba0fc000000003a4a250452003a6ec87200000000376229b15c8ce3c6a26e00000000349eb54d42f60becffe20000000031fe03c08a3c8bbdad81000000002f7e6679c61ba6065107000000002d1e436b45f45d210b41000000002adc1414af15ab43220f0000000028b66497f8f9d52476050000000026abd2d94779b57ba50f0000000024bb0da923bd39c644100000000022e2d3f89b80e2e288f0000000002121f416d299a6ac587c000000001f774af798e57c24fc6f000000001de1c3829abe14d7123e000000001c6055eac7c7db967821000000001af2070d8f7dcf9bd7fd000000001995e7d998297fad334500000000184b14bc9824eae31a3b000000001710b517fe2665d8b6850000000015e5fabc1835273c503e0000000014ca21696d63ec2a17040000000013bc6e580104f976da3c0000000012bc2fc43a2e14b84d450000000011c8bc812cb6db4ce5110000000010e1739004ab27942fff000000001005bbbc57430baa5ab5000000000f35033d1ff3f340de32000000000e6ebf5a320fee52e38e000000000db26c15eaa33286f3e6000000000cff8bdaefeff5ed35e0000000000c55a72dcee29334fa57000000000bb44c62485b3e16d2f3000000000b1b0f5422e86070e70f000000000a89892356e786536e800000000009ff57f36d896d7fbd1200000000097c1eadec6be33a4a2b0000000008ff84c7a9d019d3a6980000000008893608e688fbaf5472000000000818e2580ce2630e84320000000007ae3d86f4b8ee93be30000000000748ff228ef4af7686b80000000006e8e244db7494c71a6400000000068da5690e4b929104b40000000006370a41c9f3a18804b90000000005e4d59155c98d168ed7000000000596cf03b8d18076c35a00000000054cc10aa251c28b41b400000000050678bb0a6a125730f30000000004c3c5ac763ce710217500000000048479d9cbc6da98cbe60000000004486983a2d319979dad00000000040f6b1400f28674468e0000000003d957036f93d4edd09a0000000003a607bf5bc3237f11570000000003755991b03846a20c2b0000000003472a899ab621fca19f00000000031b5a656ec815367ddb0000000002f1ca7d9839eb16ba640000000002ca5db0909d1d5526d40000000002a4f84fcb731ed03d84000000000281800d8d781742599a00000000025fdbeba3c4ebbea99c00000000023ff42af051f5c889bb000000000221b23bc196cc54f35a00000000020500aeebc630c3ac220000000001e9cb279a50aa3b84410000000001cffe4dd10c704d38960000000001b787c19486067f55720000000001a0560eb1a38be94e8900000000018a58a11ce3890519420000000001757fb9e21a40084ff0000000000161bc649da9fa9bd39300000000014f006d78c19af1bd4000000000013d3e57a24176b9757000000000012c69543e6ac0d0290500000000011c7539c78e5cca82f800000000010d567bda6a7aafac9f0000000000ff022368f34127870e0000000000f16dc74eb455bbabb20000000000e48f854202bd77e0b20000000000d85dfb1d9fcf8f8b1c0000000000ccd0407e74c74550d60000000000c1dde0b1701ae8ffe70000000000b77ed4ed9214397b750000000000adab7ed690aeed47fc0000000000a45ca3447ceda227c600000000009b8b654d27d6a8121d00000000009331418c0594a4f6c400000000008b4809a59b30554081000000000083c9e0038202e7988400000000007cb133c65467633193000000000075f8bcead47681e6f900000000006f9b789fe0d7b6aabb00000000006994a5cac7c6ea6087000000000063dfc1b7c6e9a3360a00000000005e7884f481a0d064c30000000000595ae05271977278e800000000005482fa0f4f8883d75d00000000004fed2b21a834abcbec00000000004b95fca7cb07aed4eb0000000000477a25777224c066870000000000439687cc7c8580f67100000000003fe82f15418fc8f31600000000003c6c4ddafe0598d218000000000039203bc505ad3295510000000000360173b55d3357aec40000000000330d91fd8843c66e070000000000304252aa4fb2a1e6e600000000002d9d8fe56943a9a0af00000000002b1d406be24964c074000000000028bf76185173d838d7000000000026825c7fcbb422beb50000000000246437a0b8d3192e000000000000226362a29bd5c00c670000000000207e4ea601cb2c34fe00000000001eb381a3c1187413bb00000000001d01955acfc822bbad00000000001b67364beee3e5ba36000000000019e322c28365fc0c890000000000187429e9ece2877c18000000000017192aeec2c8f6bfe9000000000015d1142b58ca3751d80000000000149ae25f020962fdcd000000000013759fef828a679cc500000000001260643433e21a60e50000000000115a52ca5a1faa5930000000000010629af23a0a3776bd00000000000f7876f479eda918ef00000000000e9b2b8f690091a72700000000000dca076bc1bd77e4a700000000000d0462988d1c3e719100000000000c499e0dc51be4e19d00000000000b992335657920af4c00000000000af2637a92277c147500000000000a54d7de8a7c9f719a000000000009c0009318ee8432ce00000000000933649a3d9feb6285000000000008ae916acb206b1f81000000000008311a99ba325d7e8e000000000007ba9987f2cce245c50000000000074aad14551f36a9c0000000000006e0f951c6f94314100000000000067d274115bd8c04820000000000061ee48e76d9c622ba000000000005c5e3527bc30372f500000000000571d9d64885eef8f400000000000522825ae64737364c000000000004d79ae3855e043e6300000000000490e5028c56158e850000000000044e25a94bae191c000000000000040f24fa372e044559000000000003d3ae1d8070a74dd60000000000039b8f17f6b06ae3170000000000036698a40ade45f62f000000000003349e0cdef5f01ed500000000000305750b42afa926c0000000000002d8f5a4871c50b8dd000000000002aefa0b0e1ae8f5fb000000000002875e80818b78e21700000000000262013999b98648b60000000000023ec24360fd8de36a0000000000021d8369de5d4f8b91000000000001fe2820170fb4f38d000000000001e0956952c250537e000000000001c4b1c394399abf7d000000000001aa6513340dc0eb5b00000000000191988f90a58f04c60000000000017a36b0c2e75588eb000000000001642b1e4c2200959e0000000000014f629eae330b0ff90000000000013bcb07e3a82c8bab000000000001295330aa48ce536000000000000117eae296e28b365b0000000000010782cce60a1d3aad000000000000f80c7801ab3d4624000000000000e97a39b03f8e6ed8000000000000dbbf29e66bf1ef7a000000000000cecf1830e7470628000000000000c29e81b037367970000000000000b722879d17a76336000000000000ac50e64fd172496e000000000000a21fecc22fcfdb5400000000000098867486fdbfead20000000000008f7bda2f812286e900000000000086f7f61a7035a4610000000000007ef315a58a9fb0220000000000007765f4bdd6a9e3d40000000000007049b7c84e6623ad0000000000006997e5df73417365000000000000634a636027028a310000000000005d5b6cc2aa16c50600000000000057c591baa3790fb50000000000005283b09b703123250000000000004d90f1fc17849ac800000000000048e8c49875bb713b0000000000004486d96b6804a9a700000000000040671fffd636d05b0000000000003c85c2f4c80ccc5200000000000038df24b2a54e59e7000000000000356fdc4e28573d420000000000003234b2975db9a5c70000000000002f2a9f5189d671930000000000002c4ec69283f31b9a000000000000299e7646a95b5462000000000000271723d82702e10800000000000024b669f6ff0e9b35000000000000227a0680b25001c4000000000000205fd8852fb5af700000000000001e65de6816a92c8b0000000000001c8a341c253e7dcd0000000000001acb1177ffe67f140000000000001926c8a25d577436000000000000179bc494e140b995000000000000162887b3ddabbeb700000000000014cbaa7a5f30b3590000000000001383da38e4ce6d16000000000000124fd7e63e1e635c000000000000112e770115dfc85d000000000000101e9c81b7688b620000000000000f1f3ddab6b48ba60000000000000e2f60081b1df6d20000000000000d4e16abd309a67d0000000000000c7a83371fefdc1d0000000000000bb3d41fdcd668ab0000000000000af944215c1040f70000000000000a4a1987d7960a1400000000000009a5a5863c90fff8000000000000090b4395644e41af000000000000087a58dc8d7bf54500000000000007f253a23cb8fb370000000000000772aac56041713100000000000006fadd3df0af5e94000000000000068a71a4f25d10bc0000000000000620f5c3228c546500000000000005bdfe263a9a149a000000000000056125bc24060de7000000000000050a0d740d59e9b500000000000004b85be4c8f3ff94000000000000046bbcf86abb647c0000000000000423e19c9aacf2bc00000000000003e07f77958ab58800000000000003a150a15d6656bd0000000000000366136116e8cf86000000000000032e89ee1fcce3fe00000000000002fa7a34de7f341b00000000000002c9ad9ee1198a57000000000000029bf0de4e40f374000000000000027113bc470497e10000000000000248e8ea3e641614000000000000022345d5edbba0de0000000000000200027fec81972800000000000001def95499f60b9000000000000001c0070760a26b0300000000000001a30a70090b47b40000000000000187e46a24953be4000000000000016e77b64c2aee9d0000000000000156a8dd3c8db40800000000000001405e14917b63f7000000000000012b7f252a45dc5f0000000000000117f552fe2b99770000000000000105ab466b8b90e300000000000000f48cf6ccf862fa00000000000000e487965f9ec5b600000000000000d5897f4a4b3d7000000000000000c78221d0bb173100000000000000ba61f386733de100000000000000ae1a5f8cde23f300000000000000a29db7b38593ac0000000000000097df268629ec08000000000000008dd2a222d323b700000000000000846cdfe3896e2d000000000000007ba348b8d6613e00000000000000736bee4092a69e000000000000006bbd8078e6001400000000000000648f441ac907a3000000000000005dd9097e742a760000000000000057932414cbc19a0000000000000051b6625a882d69000000000000004c3c064fdcd5bb00000000000000471dbe5b8034310000000000000042559ea38689ec000000000000003dde1ac4e4129f0000000000000039b1fff3b2409f0000000000000035cc6f6ed9a0ea000000000000003228d950de1a05000000000000002ec2f7aa175928000000000000002b96c9edb53f190000000000000028a0909f5cd4980000000000000025dcc94a5ea7e70000000000000023482ab1b9322d0000000000000020dfa141854892000000000000001ea04bb2496341000000000000001c8777e67153c0000000000000001a929ff3943bf80000000000000018bf675f6744f700000000000000170b98831e46b0000000000000001575221cb8339b0000000000000013fa1501fa740d000000000000001298a1fc3c394800000000000000114f17c1b02e1400000000000000101be112f35c96000000000000000efd82f26a7157000000000000000df29afbd9f60e000000000000000cf9ddd28cfa8d000000000000000c1215ac210755000000000000000b3a20ef033ec5000000000000000a70f0ea6311530000000000000009b5889f52508f000000000000000906fba08552020000000000000008646d010a1b6f0000000000000007cd0e571c49d40000000000000007401ecbfdbd630000000000000006bcea3db036a0000000000000000642c86bff69f50000000000000005d11c356f6b5300000000000000056752ddfc97e7000000000000000504e363fd1eca0000000000000004a94ddd83ba570000000000000004541ae2536f6d000000000000000404dafd2efa2e0000000000000003bb262854d36d0000000000000003769b5055dc31000000000000000336dfe0dcf6c80000000000000002fb9f56f0115e0000000000000002c48adc097f3700000000000000029158e5e6f904000000000000000261c4de371fca0000000000000002358ece51b0af00000000000000020c7b11f120600000000000000001e6520d6176c10000000000000001c2dfe9ebf38e0000000000000001a1f45536aa23000000000000000183624631be0c000000000000000166ffc4880efd00000000000000014ca5b50294fe0000000000000001342fa80d196800000000000000011d7baca3c1a90000000000000001086a250d9fd00000000000000000f4dd9f8523e30000000000000000e2bab064772f0000000000000000d1e7cfd309090000000000000000c24d38b781510000000000000000b3d4caca1bc80000000000000000a669edb53a4a000000000000000099f976fff20200000000000000008e7190d8114a000000000000000083c1a359c63d000000000000000079da3e8e4df8000000000000000070ad06a4328b0000000000000000682ca0bc6d4e0000000000000000604ca1b434ad000000000000000059017d666ba10000000000000000524077b3fc5100000000000000004bff95eaa26f0000000000000000463591c2a4d8000000000000000040d9cca60ba700000000000000003be44463c0630000000000000000374d881a5bf90000000000000000330eae68ede300000000000000002f214bc836f800000000000000002b7f6a07ef80000000000000000028237fe81b9f0000000000000000250869b7ec6200000000000000002229620648ea00000000000000001f81fb3d055700000000000000001d0e1944f0dd00000000000000001ac9ebfc7df6000000000000000018b1e9b055af000000000000000016c2ca50cf6f000000000000000014f982a3a0d900000000000000001353401f5857000000000000000011cd64be4d7900000000000000001065836a33bf00000000000000000f195c5ba10a00000000000000000de6da02b06100000000000000000ccc0de0d1d700000000000000000bc72dde128700000000000000000ad6918d4f36000000000000000009f8afdf968b0000000000000000092c1cc508470000000000000000086f8731bafb000000000000000007c1b70f1867000000000000000007218b8777590000000000000000068df93d67fa0000000000000000060608d4668800000000000000000588d56507bc000000000000000005158b3a7a37000000000000000004ab667b7e2500000000000000000449b215a2c3000000000000000003efc6940d970000000000000000039d0932228c00000000000000000350eada25fd0000000000000000030ae759e1d2000000000000000002ca8483c9020000000000000000028f5181004700000000000000000258e61069ed00000000000000000226e1f1ef55000000000000000001f8ec3f8ebd000000000000000001ceb2ee5c2b000000000000000001a7ea3e0a6c000000000000000001844c4cac3d000000000000000001639899b2890000000000000000014593a9bba30000000000000000012a069a7ddc00000000000000000110bed45a95000000000000000000f98dace281000000000000000000e4482446ae000000000000000000d0c6947c77000000000000000000bee478cd23000000000000000000ae8027f5050000000000000000009f7aa4585800000000000000000091b75f9760000000000000000000851c123517000000000000000000799087559b0000000000000000006efe7ab58a00000000000000000065516b85260000000000000000005c767fbf3e000000000000000000545c5d20770000000000000000004cf3111d5d000000000000000000462bef1f000000000000000000003ff97c5eaa0000000000000000003a4f52bb3b00000000000000000035220fe14f00000000000000000030673c11860000000000000000002c153c1eb300000000000000000028233b993f0000000000000000002489212c5f000000000000000000213f7bc1da0000000000000000001e3f78ddfd0000000000000000001b82d44d0b0000000000000000001903d0366a00000000000000000016bd26f96b00000000000000000014aa04abf200000000000000000012c5fae221000000000000000000110cfb5c2f0000000000000000000f7b4d70910000000000000000000e0d89bf000000000000000000000cc09102440000000000000000000b918898250000000000000000000a7dd290c600000000000000000009830ae671000000000000000000089f009a4000000000000000000007cfb383e900000000000000000007134e55ea000000000000000000066824e6b700000000000000000005ccaf0299000000000000000000053f87176d00000000000000000004bf65b465000000000000000000044b208bc800000000000000000003e1a687b80000000000000000000381ff0e77000000000000000000032b469d0700000000000000000002dcae40470000000000000000000295789fd80000000000000000000254f9a5f0000000000000000000021a93eaac00000000000000000001e5b87e3700000000000000000001b5e4ab88000000000000000000018aa1dca9000000000000000000016383a670000000000000000000014027c4c800000000000000000001203464be00000000000000000001035830c800000000000000000000e948d46700000000000000000000d1c313a400000000000000000000bc897e3800000000000000000000a96492140000000000000000000098219741000000000000000000008892c850000000000000000000007a8e5453000000000000000000006dee8a78000000000000000000006290fb39000000000000000000005856a81f000000000000000000004f233f7c0000000000000000000046dd4cd8000000000000000000003f6d8e430000000000000000000038bf23e90000000000000000000032bef9f4000000000000000000002d5bf8ac0000000000000000000028867fe3000000000000000000002430956200000000000000000000204d7180000000000000000000001cd1aafc0000000000000000000019b2d14d0000000000000000000016e7977000000000000000000000146779cd00000000000000000000122ae65500000000000000000000102aee36000000000000000000000e616ae3000000000000000000000cc8b8e6000000000000000000000b5bdb4c000000000000000000000a163e330000000000000000000008f3d7780000000000000000000007f0f15200000000000000000000070a480000000000000000000000063cda9b00000000000000000000058607180000000000000000000004e36041000000000000000000000452c72f0000000000000000000003d246e70000000000000000000003602b3d0000000000000000000002fae0950000000000000000000002a1094d00000000000000000000025160f900000000000000000000020acfb20000000000000000000001cc513d000000000000000000000195062c0000000000000000000001641de5000000000000000000000138e68f000000000000000000000112b9670000000000000000000000f108fc0000000000000000000000d3504a0000000000000000000000b91f440000000000000000000000a20bd700000000000000000000008dbd8300000000000000000000007bdff800000000000000000000006c2d5c00000000000000000000005e62d9000000000000000000000052498f000000000000000000000047ac7500000000000000000000003e60a00000000000000000000000363c2900000000000000000000002f1d77000000000000000000000028e389000000000000000000000023744000000000000000000000001eb58e00000000000000000000001a933e000000000000000000000016f8db000000000000000000000013d6bc0000000000000000000000111ce100000000000000000000000ebf4300000000000000000000000cb14c00000000000000000000000ae9d40000000000000000000000095f0a00000000000000000000000809e7000000000000000000000006e2cc000000000000000000000005e46b00000000000000000000000508cb0000000000000000000000044bf5000000000000000000000003a9470000000000000000000000031dc2000000000000000000000002a5d50000000000000000000000023f49000000000000000000000001e7520000000000000000000000019c560000000000000000000000015c2e00000000000000000000000125a7000000000000000000000000f71d000000000000000000000000cfb6000000000000000000000000ae2700000000000000000000000091da00000000000000000000000079d1000000000000000000000000659f000000000000000000000000548500000000000000000000000046390000000000000000000000003a230000000000000000000000003016000000000000000000000000279f000000000000000000000000209d0000000000000000000000001aba00000000000000000000000015e400000000000000000000000011d50000000000000000000000000e860000000000000000000000000bc2000000000000000000000000098400000000000000000000000007a6000000000000000000000000062700000000000000000000000004e700000000000000000000000003ea0000000000000000000000000318000000000000000000000000027300000000000000000000000001ea0000000000000000000000000181000000000000000000000000012900000000000000000000000000e700000000000000000000000000b000000000000000000000000000870000000000000000000000000065000000000000000000000000004d0000000000000000000000000038000000000000000000000000002a000000000000000000000000001e0000000000000000000000000016000000000000000000000000000f000000000000000000000000000b000000000000000000000000000700000000000000000000000000050000000000000000000000000003000000000000000000000000000200000000000000000000000000010000000000000000000000000001 n

/-- Coefficients of the distinct-part partition function, indexed from zero. -/
def qValue (n : ℕ) : ℕ := digit 112 0x1d4228cba0a73d7d3a20000000001c73cb29c636d9d58220000000001bab0462cd3e47b87000000000001ae7ae5dfe5cda5246e0000000001a29a401e5e954ab4200000000001970c12dc2872bb780000000000018bce2b31e43ca18612000000000180de64f912d0d4859a0000000001763aaa6ac58e363e9c00000000016be0f3c0c5c589c000000000000161cf46d9236aeb0a7200000000015803b6dc1bb508b29800000000014e7c63e448b67c0800000000000145377aa90b5b36c1fe00000000013c33342b219080e0040000000001336dd5635ab67b300000000000012ae5aef35cd118f000000000000122991cd86d448a009e00000000011a868620303b402040000000000112ac5c9f5224908f0000000000010b091caa0f0af0ee000000000001039b4cce8bcd268cca0000000000fc617d90f590dc69ce0000000000f55a49295c0f738d000000000000ee8453433ba4c943d60000000000e7de48beac4d7829380000000000e166df732b073e20140000000000db1cd5f3f34809c0120000000000d4fef355de8106c5000000000000cf0c06f6bfe348eec00000000000c942e84632d8d83c180000000000c3a2768fd2e11ac1c00000000000be2998c6d3bb5945880000000000b8d73d52f102df06e20000000000b3aa59deac9824f5a40000000000aea1eb26d36a0358000000000000a9bcf4cb4066967d000000000000a4fa8120d58f76044c0000000000a059a104a3607e4b0000000000009bd96bb036e954710000000000009778fe8f072a0b057e000000000093377d14fa7348c1a200000000008f141095fcb7b6c5aa00000000008b0de81e9fe946ed4800000000008724384dbfa97a7600000000000083563b2f21bdefe28200000000007fa330170ce415b91800000000007c0a5b7ecfc85028000000000000788b06e2320bf4302400000000007524809dc96c16c360000000000071d61bce2d41b008d100000000006e9f303002b7d4764600000000006b7f1a00dc389bd1c00000000000687539e0e6b516280000000000006580f4b55f8e501800000000000062a1b38bce06aae04000000000005fd6e37dfb440bd40000000000005d1ff596a40a9760c000000000005a7c5eb6df768a5000000000000057eb977c361aa7c8340000000000556d1c2765059e9ee0000000000053006c83c84d6de528000000000050a50bcf68dc83400000000000004e5a80a3a9571eae0000000000004c2054de8e0a1b9ee4000000000049f6158c9beee84cd6000000000047db52d34ae950b83c000000000045cf9fdc077c6b2036000000000043d292bfc04cb83b9e000000000041e3c472fbdc94bd0000000000004002d0b27306f9570000000000003e2f55f02cd38874e000000000003c68f541185443f4be00000000003aaf524b21527cb800000000000039021333bca5ed12f800000000003760e08ee924b8ff31000000000035cb654ea22ebc9000000000000034414eb2c0ea6afcf6000000000032c24c39495bd616b20000000000314e0f8f2090b5963400000000002fe44c81292eb5c00000000000002e84b8edc3c250b80000000000002d2f0cb6b03d616a8000000000002be301b34e25befcc000000000002aa053a33903eaa43c00000000002966c0213eb1898d76000000000028360696ad374c6d720000000000270de82ef5f8772e00000000000025ee27cba3f8c5fbc0000000000024d689f8a31832cecc000000000023c6d4e0d62d9ac50e000000000022bed042f9f6bd9526000000000021be4566d2e1c97a00000000000020c4ff12a3c121c4a000000000001fd2c980eb868ca22400000000001ee77256682fb23d4000000000001e02c8985d196551c000000000001d249ca31afac10e6200000000001c4cc020c7d4fd3f6e00000000001b7b0600652f8ad98800000000001aaf426d1302c516c2000000000019e94ac58dbe8091fe00000000001928f593e5e3a5ec280000000000186e1a856fb1f5d4f2000000000017b89262e97548e000000000000017083708d706c3a2ca0000000000165ce360111facb000000000000015b6735687250c109200000000001514c3d8321bb1e04800000000001477b2c8377cc8f800000000000013df1efa3aabe775000000000000134ae82bdbd761c000000000000012baeefe63138a93e20000000000122f14f09689b6ca40000000000011a73c58ba9b171d7c00000000001123485ebadeca4140000000000010a31cf67aea20e02e000000000010269eda4dd8bbf84200000000000fadb3859390f3988e00000000000f38412f7ac800a48c00000000000ec62ec5e6cf90fee200000000000e5763e8783cb2801e00000000000debc8e3b77e8cf3c000000000000d8346ac608117a01000000000000d1dc6dace7dc4924900000000000cbb33a6872230357600000000000c5b77e1e43a287ac000000000000bfe7ef5db0fbdc80000000000000ba434dde0b9b5647a00000000000b4c8623ea9592660000000000000af75fdc8a2f626a0000000000000aa4afa323deba1c4600000000000a5463963f64cadd6000000000000a066a53f1dc142abe000000000009bab2f6604f1291dc000000000009712d105a4f72754000000000000929c8aa0beb8e3c00000000000008e4763dc66485d6a0000000000008a126b4df0b0fec000000000000085fcb64a3ad14a73400000000000820560b6402560b82000000000007e2b8cd8f89f0262c000000000007a6e632e74e1f4df60000000000076cd123c307a23800000000000007346ce6691d4db100000000000006fdad1c78ffc571e2000000000006c885c06764ee4f3800000000000694eb230be9acc04000000000000662d1e93fa39f800f000000000006322f098c2fe5020000000000000602f7c9eacebcd000000000000005d521bd931eb6a000000000000005a8a2c2d90d42aec60000000000057d710119950194f40000000000055382e6b5e4dac8800000000000052acf271c8dc9f800000000000005034cb8e057aa9800000000000004dcf2d3dc5fbe3bc2000000000004b7b8ef65265ec3780000000000049396c0863374dee00000000000047084384bfb90c4fa0000000000044e798219b206bcc00000000000042d6f020ab66c49560000000000040d5d535f4dec015a000000000003ee3d46f45b3c84c4000000000003d007e1c5c9d96026000000000003b2b65b7b630d074000000000000396421cffc587504e0000000000037aa4bf2139e898000000000000035fd8093c2074250c00000000000345d5efeeb6218b400000000000032c9893d5f0ced394000000000003141a405333fc6800000000000002fc556a5aa15cc800000000000002e544af49c9ebe1c0000000000002cee2d3c685c89ce6000000000002b92ac2a5bacaa7be000000000002a4178bd9db1a9bb60000000000028fa46368e67b44c00000000000027bcca069ba932a60000000000002688bbc087fb5fe9a00000000000255dd509200fa982000000000000243bd1885bfed66440000000000023226edae95468d8e0000000000022116c841b13e27440000000000021088be03cf817b880000000000020079017473cc0558000000000001f0e3e0ff05427a00000000000001e1c5c6319ffd8b9a000000000001d31b34f9751c8700000000000001c4e0cae492bd4852000000000001b7133e68ee6f7586000000000001a9af5e308d8f58000000000000019cb2106aa7e5c2d800000000000190185221a20d701800000000000183df3695bde23f230000000000017803e69c601d20000000000000016c83a003cb4e6a82000000000001615bb4fb311b874e00000000000156898b7efb71d1860000000000014c0a9cc9305cfc0000000000000141dc74c5d3d2ed5800000000000137fcb18b2b83dd800000000000012e6902d5c9a8c800000000000001251f2988445f91040000000000011c1cf72e7fd22e1600000000000113604d84724190000000000000010ae71e004995047800000000000102af695fdaaf1282000000000000fab73f394395722c000000000000f2fcbd8ea9f58000000000000000eb7e10650022428c000000000000e439715dbb67e09e000000000000dd2d275367010040000000000000d65785f8ff828940000000000000cfb6ed7c03443e20000000000000c949ca2924b2fc08000000000000c30e94138bf69222000000000000bd03cebe95fb4b47000000000000b72808c9ff4c2800000000000000b179dba0699de00c000000000000abf7eb282b85fe28000000000000a6a0e5765a2d8000000000000000a1738283fd3854000000000000009c6e83e55dac11980000000000009790b48360ec500000000000000092d8e856e14483400000000000008e45fc25f5feb49a00000000000089d6d5431d4b2498000000000000858a614e3a96920c000000000000815f95f75c6b6c360000000000007d5570c33d3843f2000000000000796af6d172a82a22000000000000759f34a43fb00d0000000000000071f13de9fdac02840000000000006e602d4811330e000000000000006aeb24275fb6c64000000000000067914a823b3659960000000000006451ceb3b991f336000000000000612be5486d7344000000000000005e1ec8d076ecc9000000000000005b29b9b2e231545e000000000000584bfe024b2670000000000000005584e152bcbc521200000000000052d3b490c330c8000000000000005037cdd9a8bd63be0000000000004db08854d4550ad20000000000004b3d440e424acd2000000000000048dd65d20f11283e000000000000469057090c60b1280000000000004455859659466800000000000000422c63b5f5e9f926000000000000401467dc4bf84cc00000000000003e0d0c96a4cc00b60000000000003c15d06c86b879040000000000003a2e35c1f2f4efa60000000000003855c2ba7dce7218000000000000368c011d3b0e200000000000000034d07e397896bac00000000000003322cacc4162a1ec00000000000031827ae6a34d6a660000000000002fef25d4b227447e0000000000002e68660542b32c760000000000002cedd8f2586f001b0000000000002b7f1f0a411514840000000000002a1bdb9958e6b00000000000000028c3b4b47309458800000000000027765323e14e70140000000000002633624f16dbca1a00000000000024fa9028e15ec00c00000000000023cb8d1c34847bf800000000000022a60bf98388b78e0000000000002189c1e4a4e1f7e4000000000000207666433c1bdaea0000000000001f6bb2aba60881000000000000001e6962d463a2c72e0000000000001d6f3484000380a60000000000001c7ce7816de214000000000000001b923d84d946c6000000000000001aaefa28ea1be54c00000000000019d2e2dc745f474000000000000018fdbed492e0d9aa000000000000182f56ff29807e00000000000000176775f5cbefe0ae00000000000016a5e7f10625df8000000000000015ea7abc03b5342b0000000000001534fda89348ff8a0000000000001485418383b05ac000000000000013db188957e518000000000000001336565b4f8943340000000000001296cff4c17b4f9200000000000011fc5ba0c622e8000000000000001166d0f02f264efe00000000000010d608afca5aa0000000000000001049dcdeedc2607c0000000000000fc228a64a7a77b20000000000000f3ec84f049638400000000000000ebf993a0deb60000000000000000e4479d7c1da79a00000000000000dcd499fc03ee0de0000000000000d59e90905b11b9c0000000000000cea39823f50be000000000000000c7e1d6a586833200000000000000c157809403b94720000000000000bb02d88e65d44000000000000000b4e22ee6bfe8f180000000000000aef3e1388b0e7120000000000000a9365a02114d2c60000000000000a3a81040e0de70000000000000009e478711310d5c0000000000000099134d502285f7200000000000009409fd40c66d00000000000000008f2a3c33d76f01600000000000008a72ba3210656e0000000000000085e231a90daa20000000000000008177671aa5feb0000000000000007d3128cea852fa60000000000000790e4e86ed1c00a0000000000000750db935a9b44b60000000000000712e52b5f49abe000000000000006d6f0d866ab8600000000000000069cee485e5996000000000000000664cdab232d776e000000000000062e7fae8be370a600000000000005f9f57a91fb80c000000000000005c720ad97f249000000000000000595f358cbfdb3c800000000000005665ffca674f06c00000000000005385985830f76b9000000000000050bd34854391af400000000000004e0c0ff6fb4b8c000000000000004b716c773cab1a6000000000000048ec91c4451e6a20000000000000467ccd61edd311800000000000004421726c55ab000000000000000041d9d96be82ce8000000000000003fa5602ab70314600000000000003d83698b1bc9ede00000000000003b735d5f98ec89600000000000003974a843f00080000000000000003786bb77643b010000000000000035a90cb8208b1be000000000000033db161fb8963000000000000000321c5600bbf7c400000000000000306c4ec5540d00000000000000002eca86cee443af800000000000002d368856a5053e000000000000002bafe14f3231f9800000000000002a36234705d071a000000000000028c8e34bd7b149d00000000000002767b9cedb997ca000000000000026124289d734dc0000000000000024c81c65092ad4800000000000002388e95ddb78394000000000000022544e6e5ae096000000000000002129f3756d5e20000000000000002009831fc237d0000000000000001ef2aad1761480000000000000001de51a906573e0000000000000001ce084ef28ae30000000000000001be49ef8b44affa00000000000001af1201c988f01200000000000001a05c21bdbd09ee0000000000000192240f66ad32d2000000000000018465ad91a7600000000000000001771d00c36ac67e000000000000016a462e29a6500a000000000000015ddd7a94c1165a0000000000000151df4979b204e00000000000000146481bfba6e600000000000000013b148ffd3ba4960000000000000130415f390c37480000000000000125cb5e6166d4da000000000000011baf7c46e47e2c0000000000000111eac105b7308e00000000000001087a4d397847c800000000000000ff5b593741f40000000000000000f68b344de7820000000000000000ee07440c1b81f200000000000000e5cd038c531da000000000000000ddda02c63e680000000000000000d62be5e5a8d8c000000000000000cec064a6954e0000000000000000c79549b67114c000000000000000c0a8721a34f50400000000000000b9f7cc994b4fd400000000000000b381592d1a365200000000000000ad4328750beb1200000000000000a73b5b2ef044c000000000000000a16821b398f1e0000000000000009bc7bb778e3929000000000000009658768fb9d000000000000000009118af39ec95ba000000000000008c06cf691fb9000000000000000087214e5551be5c000000000000008266b00ee6c640000000000000007dd585156f460000000000000000796c69f1b8460000000000000000752a06d30edd5200000000000000710d0f2f9c907a000000000000006d144167c208ba00000000000000693e666c5c044000000000000000658a5167da5d080000000000000061f6df6a10d000000000000000005e82f716af59c4000000000000005b2d88564c0eca0000000000000057f58c09e8207c0000000000000054da03c0dfa8000000000000000051d9f9712ffcc0000000000000004ef47f32002214000000000000004c28aef85c800f000000000000004975aa561368000000000000000046da9a3a9f9d20000000000000004456aeb613900c0000000000000041e91ebdf46008000000000000003f9127f3f36400000000000000003d4e0e6e7a4500000000000000003b1f1c82fa28a8000000000000003903a291ee1a400000000000000036faf6d485f50c000000000000003504752beb9be600000000000000331f7ef213fcc000000000000000314b7acc123b2e000000000000002f87d47de002a0000000000000002dd3fcbf8db068000000000000002c2f6913d1b040000000000000002a99939feb2800000000000000002911fb04cbb7000000000000000027982239808ec200000000000000262b9066d003f40000000000000024cbd0c400594a0000000000000023787274c0e15800000000000000223108682b7f1e0000000000000020f52938d43158000000000000001fc46f0de08800000000000000001e9e777d1de000000000000000001d82e36e0ceada000000000000001c7156fddd0d82000000000000001b6979644f3800000000000000001a6af4d9778154000000000000001975767c58ae3a000000000000001888ae3a51fbca0000000000000017a44eb7572a400000000000000016c80d36ee7ecc0000000000000015f3a185edbb00000000000000001526c5e4eea86000000000000000146136f37773ce0000000000000013a2b39bd06ac00000000000000012eafcff8050fa000000000000001239d6646c005900000000000000118f0522936c000000000000000010ea509265cad200000000000000104b81fbaa01b8000000000000000fb26484f5e600000000000000000f1ec523ae9afc000000000000000e90728c8f80e8000000000000000e073d24b2c300000000000000000d82f6f316398a000000000000000d0373929a6cae000000000000000c88882477300c000000000000000c120b4320f440000000000000000b9fd4f59ceb00000000000000000b31bea33fd3c0000000000000000ac7a307d2f032000000000000000a615e281d83e00000000000000009fecd46cf0aaa00000000000000099fced9c60168000000000000000944427fb1e0400000000000000008ec08f60cc36f000000000000000897040f68f0cc00000000000000084516aa110f8a0000000000000007f624a6f7db0e0000000000000007aa12e0f3c800000000000000000760c72445a40000000000000000071a2826673d280000000000000006d61d7e1ecb260000000000000006948f9bd651fe00000000000000065567c23446c20000000000000006188ffef270000000000000000005ddf323f263000000000000000005a57cc08d1c4800000000000000056f191b1ae9d600000000000000053ab52ab3296a0000000000000005083e91218dc60000000000000004d7a3950e57440000000000000004a8d31c59200000000000000000047bbca6a4200a00000000000000045050480d84880000000000000004267ea41697460000000000000003fe38e8b6c6a00000000000000003d770c99854120000000000000003b2187b7e820000000000000000038e22afd3760000000000000000036b82905bc00000000000000000034a2bbb0f756000000000000000032a123e17380000000000000000030b2a93eb41460000000000000002ed699f9471f60000000000000002d0c4a90de0560000000000000002b53159c5204000000000000000029aa5b93955600000000000000002811829b7a9400000000000000002687f65337f36000000000000000250d27a3a858800000000000000023a08c9035a240000000000000002241a009538a500000000000000020efe1c08e0000000000000000001faad5fe17dba0000000000000001e720577c300a0000000000000001d44fd296594c0000000000000001c234e2e9a8000000000000000001b0c8d9dc80060000000000000001a0054647070000000000000000018fe3f24bcd220000000000000001805ee142d6c4000000000000000171704db74f3800000000000000016312a776f3c20000000000000001554091b20e4a000000000000000147f4e12c500000000000000000013b2a9a7dad2c00000000000000012edcf0622400000000000000000123074218c62a000000000000000117a519d1352000000000000000010cb22b268dc30000000000000001022a51a820360000000000000000f8098f6f31c00000000000000000ee4c0bc0d7b80000000000000000e4ee11bc4a8e0000000000000000dbec0f14fd3a0000000000000000d34292d798000000000000000000caee4c3a37640000000000000000c2ec097749da0000000000000000bb38b6b238000000000000000000b3d15ce63b000000000000000000acb320dec7dc0000000000000000a5db4238c77200000000000000009f471a6d0200000000000000000098f41be32e5e000000000000000092dfd10ce94000000000000000008d07db88fd1400000000000000008769f34e734000000000000000008203e5dec00000000000000000007cd3957f70ae000000000000000077d6f87adea80000000000000000730c1867436000000000000000006e711174940000000000000000006a0411c0b100000000000000000065c358b14e80000000000000000061ad3653fc0000000000000000005dc00ac3e02e000000000000000059fa459495580000000000000000565a65428e40000000000000000052def6a89d8600000000000000004f86947a155e00000000000000004c4fe6c1e6c400000000000000004939a2665fe00000000000000000464288b108a60000000000000000436966db0250000000000000000040ad159d902100000000000000003e0c78c6500800000000000000003b867ecf85800000000000000000391a207c2400000000000000000036c66077252a0000000000000000348a4af68c0000000000000000003264f561c800000000000000000030557dfb09d400000000000000002e5b0b8bea4000000000000000002c74cd151a0000000000000000002aa1f980b27e000000000000000028e1cf5786ac0000000000000000273394792e2e0000000000000000259695d669780000000000000000240a272e3b420000000000000000228da2cd75c0000000000000000021206950602600000000000000001fc1e166cda100000000000000001e71779a696200000000000000001d2e9e16e00000000000000000001bf8cc743d8800000000000000001acf7f834800000000000000000019b2391b8200000000000000000018a07feb2c0000000000000000001799df490e280000000000000000169de707bb0e000000000000000015ac2b4aa01c000000000000000014c4445caf98000000000000000013e5ce885a000000000000000000131069f1280000000000000000001243ba6ec4600000000000000000117f67692fac000000000000000010c31bb66bc00000000000000000100e8579726600000000000000000f615602334800000000000000000ebb41aee58a00000000000000000e1bffce82fc00000000000000000d834a842bba00000000000000000cf0deabbd5e00000000000000000c647bbf750000000000000000000bdde3be5e6e00000000000000000b5cdb13d9c000000000000000000ae12880100200000000000000000a6a95011d40000000000000000009f8ebbd36000000000000000000098bf9eda340000000000000000009238eca5e5c000000000000000008bf7b7690000000000000000000085f92edd00600000000000000000803a9f1f18e000000000000000007ab96f99c6300000000000000000757321f93d40000000000000000070655127800000000000000000006b8db05416e0000000000000000066ea0a058000000000000000000062783f314c8000000000000000005e36465ed00000000000000000005a222ad27ce00000000000000000563a0bbf1c000000000000000000527c1b80934000000000000000004ee69ede724000000000000000004b77ec539c000000000000000000482e6b5e92800000000000000000450893d8c40000000000000000004204ed52400000000000000000003f220e7540e000000000000000003c5e9c7001b0000000000000000039b94a625aa000000000000000003730d8d28000000000000000000034c41527618000000000000000003271d92647e0000000000000000030390a76f00000000000000000002e189a2cac0000000000000000002c0f8452500000000000000000002a1ccf7c00600000000000000000283f8c5d800000000000000000002676d562e200000000000000000024c1ce4e8fa00000000000000000231fa3db5be00000000000000000218f8b60982000000000000000002010c27b00a000000000000000001ea28eb94f4000000000000000001d443d4a75e000000000000000001bf522b0478000000000000000001ab49a7564000000000000000000198206e480000000000000000000185cd0c3bbc0000000000000000017446712e020000000000000000016383ecabdc000000000000000001537d2a03c0000000000000000001442a2ca00000000000000000000135834c701600000000000000000127813287680000000000000000011a1cd5e1a60000000000000000010d4f7832a20000000000000000010112a2e6f6000000000000000000f5602446a0000000000000000000ea320ca005000000000000000000df82aba000000000000000000000d54c8dc81e000000000000000000cb8a79eaea000000000000000000c2376ed1ac000000000000000000b94ea0fce6000000000000000000b0cb786938000000000000000000a8a98e7a00000000000000000000a0e4abfbfa0000000000000000009978c72aa4000000000000000000926201d8000000000000000000008b9ca7aa2e00000000000000000085252c5a060000000000000000007ef82a114000000000000000000079125fdc600000000000000000007370b01c170000000000000000006e101f13ec00000000000000000068edd18a7a00000000000000000064070b68000000000000000000005f592e70120000000000000000005ae1b90ad4000000000000000000569e450be0000000000000000000528c86920a0000000000000000004eaa4af5000000000000000000004af577b000000000000000000000476c09633e000000000000000000440c12e20000000000000000000040d3bc3d000000000000000000003dc141e1a80000000000000000003ad2f3c50000000000000000000038073489fe000000000000000000355c78bb7600000000000000000032d1461060000000000000000000306432ab060000000000000000002e13e46a940000000000000000002bdf1045a800000000000000000029c4799fd200000000000000000027c2f1afda00000000000000000025d956ee2a0000000000000000002406947e000000000000000000002249a1a5fa00000000000000000020a181503a0000000000000000001f0d4184e80000000000000000001d8bfaf3000000000000000000001c1cd0800f0000000000000000001abeeed20000000000000000000019718be66a0000000000000000001833e6b000000000000000000000170546adf200000000000000000015e4fb900400000000000000000014d25ce00400000000000000000013ccc9a55600000000000000000012d3a8144000000000000000000011e6654200000000000000000000110474d320000000000000000000102d50b48a0000000000000000000f6078d9280000000000000000000e9d72f1a80000000000000000000de3ca2e3b0000000000000000000d330f049c0000000000000000000c8ad6f0120000000000000000000beabc3b000000000000000000000b525dcc360000000000000000000ac15eee480000000000000000000a3767200000000000000000000009b421e80000000000000000000009373ea2c000000000000000000008c07058f2000000000000000000084f6d98c000000000000000000007e3f049a8000000000000000000077db58800000000000000000000071c7d835200000000000000000006c00b5746000000000000000000066824ebba000000000000000000061492d79400000000000000000005c5203e0e00000000000000000005799ab3000000000000000000000531d2217800000000000000000004ed98ad0000000000000000000004acc29984000000000000000000046f26353200000000000000000004349bbd5e00000000000000000003fcfd498000000000000000000003c826b8000000000000000000000395f596400000000000000000000366490e49000000000000000000033901d63e000000000000000000030e021b2000000000000000000002e52d70d800000000000000000002be68c3fc00000000000000000002999a46ea0000000000000000000276a9640000000000000000000002557eb15a000000000000000000023603e000000000000000000000021823b00a00000000000000000001fbc9e60000000000000000000001e0e33c0000000000000000000001c75d577a00000000000000000001af26c00300000000000000000001982ed23c000000000000000000018265b6da000000000000000000016dbc5ae2000000000000000000015a24640000000000000000000001479028c00000000000000000000135f2aa0000000000000000000001253f887800000000000000000001156afe22000000000000000000010669d89c00000000000000000000f8316fd200000000000000000000eab7a06000000000000000000000ddf2c6be00000000000000000000d1d9b70000000000000000000000c663b80000000000000000000000bb887f4600000000000000000000b14029b400000000000000000000a7833756000000000000000000009e4a880000000000000000000000958f54c0000000000000000000008d4b2c42000000000000000000008577f008000000000000000000007e0fce8000000000000000000000770d400000000000000000000000706b0474000000000000000000006a241e0b000000000000000000006433ceb4000000000000000000005e9596260000000000000000000059452d2800000000000000000000543e8372000000000000000000004f7dbe06000000000000000000004aff33000000000000000000000046bf67c00000000000000000000042bb0fa0000000000000000000003eef082e000000000000000000003b5857980000000000000000000037f42bb40000000000000000000034bfd6890000000000000000000031b8cd0c000000000000000000002edca65e000000000000000000002c2918a200000000000000000000299bf80000000000000000000000273336000000000000000000000024ecdec00000000000000000000022c718200000000000000000000020c02140000000000000000000001ed65006000000000000000000001d081062000000000000000000001b53e4000000000000000000000019b860020000000000000000000018342c660000000000000000000016c603dc00000000000000000000156cb1a800000000000000000000142711360000000000000000000012f40e000000000000000000000011d2a1a00000000000000000000010c1d380000000000000000000000fc0b8ce000000000000000000000ece72c0000000000000000000000dea2e5a000000000000000000000d13246b000000000000000000000c489800000000000000000000000b89d632000000000000000000000ad63638000000000000000000000a2d180000000000000000000000098de4000000000000000000000008f80b6000000000000000000000086b06a40000000000000000000007e655960000000000000000000007697f760000000000000000000006f411b8000000000000000000000685a00500000000000000000000061dc4620000000000000000000005bc1e1600000000000000000000056051ae00000000000000000000050a09260000000000000000000004b8f2ec00000000000000000000046cc1e00000000000000000000004252d8e0000000000000000000003e1f1400000000000000000000003a2cc0000000000000000000000036780dc00000000000000000000032fd6000000000000000000000002fb94c80000000000000000000002ca8a0000000000000000000000029c850e000000000000000000000271580c000000000000000000000248d800000000000000000000000222dc200000000000000000000001ff3dea0000000000000000000001ddd95a0000000000000000000001be8c400000000000000000000001a13655000000000000000000000185b97600000000000000000000016bf906000000000000000000000153da0000000000000000000000013d43380000000000000000000001281cc00000000000000000000001145002000000000000000000000101c8000000000000000000000000f070be0000000000000000000000e037640000000000000000000000d10a730000000000000000000000c2d9420000000000000000000000b5941e0000000000000000000000a92c7800000000000000000000009d9474000000000000000000000092befe000000000000000000000088a00000000000000000000000007f2bf6000000000000000000000076580000000000000000000000006e1a1c00000000000000000000006668b800000000000000000000005f3ace000000000000000000000058881800000000000000000000005248a600000000000000000000004c7500000000000000000000000047064e000000000000000000000041f60000000000000000000000003d3de8000000000000000000000038d862000000000000000000000034c003000000000000000000000030efae00000000000000000000002d62c000000000000000000000002a14c2000000000000000000000027017c00000000000000000000002425200000000000000000000000217c0000000000000000000000001f02a200000000000000000000001cb5ea00000000000000000000001a92d1000000000000000000000018967c000000000000000000000016be6000000000000000000000001508000000000000000000000000137106000000000000000000000011f75e000000000000000000000010990000000000000000000000000f540000000000000000000000000e26ae00000000000000000000000d0f6200000000000000000000000c0c8800000000000000000000000b1cc400000000000000000000000a3eba0000000000000000000000097120000000000000000000000008b2de00000000000000000000000802d80000000000000000000000076002000000000000000000000006c9790000000000000000000000063e56000000000000000000000005bdc00000000000000000000000054700000000000000000000000004d95c000000000000000000000004742200000000000000000000000416c0000000000000000000000003c0a000000000000000000000000371310000000000000000000000032800000000000000000000000002e492000000000000000000000002a6720000000000000000000000026d4600000000000000000000000238aa0000000000000000000000020840000000000000000000000001dbc0000000000000000000000001b2da0000000000000000000000018d420000000000000000000000016ac00000000000000000000000014b140000000000000000000000012e000000000000000000000000011358000000000000000000000000faea000000000000000000000000e483000000000000000000000000d002000000000000000000000000bd3e000000000000000000000000ac0e0000000000000000000000009c5a0000000000000000000000008e0000000000000000000000000080e000000000000000000000000074e700000000000000000000000069fa000000000000000000000000600000000000000000000000000056ea0000000000000000000000004ea40000000000000000000000004718000000000000000000000000403c0000000000000000000000003a0000000000000000000000000034520000000000000000000000002f2c0000000000000000000000002a80000000000000000000000000264000000000000000000000000022680000000000000000000000001eed0000000000000000000000001bc400000000000000000000000018ea0000000000000000000000001656000000000000000000000000140000000000000000000000000011e600000000000000000000000010010000000000000000000000000e4a0000000000000000000000000cc00000000000000000000000000b5e0000000000000000000000000a1e000000000000000000000000090000000000000000000000000008000000000000000000000000000718000000000000000000000000064a000000000000000000000000059200000000000000000000000004ec000000000000000000000000045900000000000000000000000003d6000000000000000000000000036000000000000000000000000002f8000000000000000000000000029c0000000000000000000000000249000000000000000000000000020000000000000000000000000001c0000000000000000000000000018600000000000000000000000001540000000000000000000000000128000000000000000000000000010000000000000000000000000000de00000000000000000000000000c000000000000000000000000000a5000000000000000000000000008e000000000000000000000000007a00000000000000000000000000680000000000000000000000000059000000000000000000000000004c00000000000000000000000000400000000000000000000000000036000000000000000000000000002e00000000000000000000000000260000000000000000000000000020000000000000000000000000001b00000000000000000000000000160000000000000000000000000012000000000000000000000000000f000000000000000000000000000c000000000000000000000000000a0000000000000000000000000008000000000000000000000000000600000000000000000000000000050000000000000000000000000004000000000000000000000000000300000000000000000000000000020000000000000000000000000002000000000000000000000000000100000000000000000000000000010000000000000000000000000001 n

/-- Truncated product of the geometric factors for ordinary partitions. -/
def computedP (w N : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun K B =>
    (B * (((2 ^ (w*(K+1)*(N/(K+1)+1))-1) / (2 ^ (w*(K+1))-1)) % 2 ^ (w*(N+1))))
      % 2 ^ (w*(N+1))) N

/-- Truncated product of the factors for distinct-part partitions. -/
def computedQ (w N : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun K B =>
    B + (2 ^ (w * (K + 1)) * B) % 2 ^ (w * (N + 1))) N

def packedValues (f : Nat → Nat) : Nat :=
  ((List.range 1001).map f).foldr (fun a b => a + 2 ^ 1001 * b) 0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem strict_match : computedQ 1001 1000 = packedValues qValue := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordinary_match : computedP 1001 1000 = packedValues pValue := by
  decide +kernel


theorem getD_map_range (f : Nat → Nat) (N n : Nat) (hn : n < N) :
    ((List.range N).map f).getD n 0 = f n := by
  have hi : n < ((List.range N).map f).length := by simpa using hn
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  simp

theorem valuesBound (v n width upper : Nat) (h : width < upper) :
    (v / 2^(width*n)) % 2^width < 2^upper := by
  exact Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos width))
    (Nat.pow_lt_pow_right (by decide : 1 < 2) h)

private theorem digit_packedValues (f : Nat → Nat) (bound : ∀ i, f i < 2^1001)
    (n : Nat) (hn : n ≤ 1000) : digit 1001 (packedValues f) n = f n := by
  have hb : ∀ x ∈ (List.range 1001).map f, x < 2^1001 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact bound i
  unfold digit packedValues
  rw [pack_digit 1001 ((List.range 1001).map f) hb n]
  exact getD_map_range f 1001 n (by omega)

theorem counts_correct (n : Nat) (_hn : 1 < n) (hn : n ≤ 1000) :
    OMA.S_oeis_a239207.pt n = pValue n ∧ OMA.S_oeis_a239207.q n = qValue n := by
  constructor
  · have hp : OMA.S_oeis_a239207.pt n = digit 1001 (computedP 1001 1000) n :=
      partitionCount_eq_fast 1001 1000 n (by decide) hn
    rw [ordinary_match] at hp
    exact hp.trans (digit_packedValues pValue (fun i => valuesBound _ i 112 1001 (by decide)) n hn)
  · have hq : OMA.S_oeis_a239207.q n = digit 1001 (computedQ 1001 1000) n :=
      strictPartitionCount_eq_packed 1001 1000 n (by decide) hn
    rw [strict_match] at hq
    exact hq.trans (digit_packedValues qValue (fun i => valuesBound _ i 112 1001 (by decide)) n hn)

end A239207Counts
