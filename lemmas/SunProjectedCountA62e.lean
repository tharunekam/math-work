import lemmas.SunShortProjectionA62e

/-!
# Retaining many survivors in the short translated window

Original sieve by sess-20261208-1450-91c7b2, certificate by a639.
This refinement is by sess-20261210-0100-a62e. The large-period
count is an explicit hypothesis throughout.
-/

namespace SunProjectedCountA62e

open SunPeelingCertificateA639 (Row rows period survivorLowerBound)
open SunShortProjectionA62e (Counted stride budget budgets denied union_bound)

/-- A surviving lift in the short window keeps its starting residue. -/
theorem lift_one {N L x : Nat} {f : Nat → Nat} (rs : List Row)
    (pos : 0 < N) (slack : budget N L rs < L)
    (hm : ∀ r ∈ rs, 0 < r.2)
    (ok : ∀ r ∈ rs, r.2 ∣ N → x % r.2 ≠ f r.1 % r.2) :
    ∃ b : Nat, b < L * N ∧ b % N = x % N ∧
      ∀ r ∈ rs, b % r.2 ≠ f r.1 % r.2 := by
  have pick : ∃ t ∈ List.range L, denied N x f rs t = false := by
    apply Classical.byContradiction
    intro none
    have eq : (List.range L).countP (denied N x f rs) = (List.range L).length := by
      apply List.countP_eq_length.mpr
      intro t ht
      cases he : denied N x f rs t with
      | false => exact False.elim (none ⟨t, ht, he⟩)
      | true => rfl
    rw [List.length_range] at eq
    have cap := union_bound (N := N) (x := x) (L := L) (f := f) rs hm ok
    omega
  obtain ⟨t, ht, safe⟩ := pick
  refine ⟨x % N + t * N, ?_, ?_, ?_⟩
  · have h := Nat.mul_le_mul_right N (Nat.succ_le_of_lt (List.mem_range.mp ht))
    rw [Nat.succ_mul] at h
    have hx := Nat.mod_lt x pos
    omega
  · rw [Nat.mul_comm t N, Nat.add_mul_mod_self_left, Nat.mod_mod]
  · simp [denied, SunShortProjectionA62e.hit] at safe
    rintro ⟨p, m⟩ hr
    exact safe p m hr

/-- One block contains enough inputs, and reduction is injective on it. -/
theorem bucket {N B K : Nat} (hN : 0 < N) (bs : List Nat) (nd : bs.Nodup)
    (bound : ∀ b ∈ bs, b < B * N) (mass : (K - 1) * B < bs.length) :
    ∃ ys : List Nat, ys.Nodup ∧ K ≤ ys.length ∧ (∀ y ∈ ys, y ∈ bs) ∧
      (∀ u ∈ ys, ∀ v ∈ ys, u % N = v % N → u = v) := by
  let atQ (q b : Nat) := decide (b / N = q)
  let below (q b : Nat) := decide (b / N < q)
  have partition (q : Nat) (l : List Nat) :
      l.countP (below (q + 1)) = l.countP (below q) + l.countP (atQ q) := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.countP_cons, below, atQ, decide_eq_true_eq] at ih ⊢
      split <;> split <;> split <;> omega
  have dense : ∃ q, K ≤ bs.countP (atQ q) := by
    apply Classical.byContradiction
    intro no
    have cap (q : Nat) : bs.countP (atQ q) ≤ K - 1 := by
      have h : ¬ K ≤ bs.countP (atQ q) := fun e => no ⟨q, e⟩
      omega
    have total (q : Nat) : bs.countP (below q) ≤ (K - 1) * q := by
      induction q with
      | zero =>
        have h0 : bs.countP (below 0) = 0 := List.countP_eq_zero.mpr (by
          intro x _ h
          exact Nat.not_lt_zero _ (of_decide_eq_true h))
        exact Nat.le_of_eq (h0.trans (Nat.mul_zero _).symm)
      | succ q ih =>
        rw [partition, Nat.mul_succ]
        exact Nat.add_le_add ih (cap q)
    have cover : bs.countP (below B) = bs.length := List.countP_eq_length.mpr (by
      intro b hb
      exact decide_eq_true ((Nat.div_lt_iff_lt_mul hN).mpr (bound b hb)))
    have h := total B
    rw [cover] at h
    exact Nat.not_le_of_lt mass h
  obtain ⟨q, hq⟩ := dense
  rw [List.countP_eq_length_filter] at hq
  refine ⟨bs.filter (atQ q), List.Pairwise.filter _ nd, hq, fun _ h => (List.mem_filter.mp h).1, ?_⟩
  intro u hu v hv he
  have uq : u / N = q := of_decide_eq_true (List.mem_filter.mp hu).2
  have vq : v / N = q := of_decide_eq_true (List.mem_filter.mp hv).2
  calc
    u = u % N + N * (u / N) := (Nat.mod_add_div _ _).symm
    _ = v % N + N * (v / N) := by rw [he, uq, vq]
    _ = v := Nat.mod_add_div _ _

/-- With a positive budget surplus, one retained row per projection
suffices to transfer the pigeonhole bound to the short window. -/
theorem transfer {M R N B L K : Nat} (full : Counted M R)
    (pos : 0 < N) (width : M ≤ B * N) (mass : (K - 1) * B < R)
    (slack : budget N L rows < L) : Counted (L * N) K := by
  intro f
  obtain ⟨bs, nd, len, pass⟩ := full f
  obtain ⟨ys, ynd, lower, mem, inj⟩ := bucket (K := K) (B := B) pos bs nd
    (fun b h => Nat.lt_of_lt_of_le (pass b h).1 width) (Nat.lt_of_lt_of_le mass len)
  have hm : ∀ r ∈ rows, 0 < r.2 := by
    intro r h
    have hrow := List.all_eq_true.mp SunPeelingCertificateA639.all_table_moduli_divide r h
    have ho : 1 < r.2 := of_decide_eq_true (Bool.and_eq_true_iff.mp hrow).1
    omega
  have choices (x : Nat) : ∃ b : Nat, x ∈ ys → b < L * N ∧ b % N = x % N ∧
      ∀ r ∈ rows, b % r.2 ≠ f r.1 % r.2 := by
    by_cases hx : x ∈ ys
    · obtain ⟨b, hb⟩ := lift_one (x := x) (f := f) rows pos slack hm
        (fun r h _ => (pass x (mem x hx)).2 r h)
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => False.elim (hx h)⟩
  let g (x : Nat) := Classical.choose (choices x)
  have good (x : Nat) (h : x ∈ ys) := Classical.choose_spec (choices x) h
  refine ⟨ys.map g, ?_, ?_, ?_⟩
  · change (ys.map g).Pairwise (· ≠ ·)
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ (show ys.Pairwise (· ≠ ·) from ynd)
    intro a b ha hb ne he
    have h : g a % N = g b % N := congrArg (fun x : Nat => x % N) he
    exact ne (inj a ha b hb (((good a ha).2.1.symm.trans h).trans (good b hb).2.1))
  · rw [List.length_map]
    exact lower
  · intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    exact ⟨(good x hx).1, (good x hx).2.2⟩

/-- Exact block size, with strict lower and non-strict upper rounding. -/
theorem division :
    period = (period / stride) * stride ∧
    (21039398089936067677382617330350185 - 1) * (period / stride) < survivorLowerBound ∧
    survivorLowerBound ≤ 21039398089936067677382617330350185 * (period / stride) := by
  decide +kernel

/-- A 35-digit guaranteed count within a 49-digit interval. -/
theorem dense_short (full : Counted period survivorLowerBound) :
    Counted 3153589019063742335523310084809066808941830468250
      21039398089936067677382617330350185 := by
  have hs : budget stride 5502 rows < 5502 := by
    rw [budgets.1]
    decide
  exact transfer (N := stride) (B := period / stride) (L := 5502)
    (K := 21039398089936067677382617330350185) full (by decide)
    (Nat.le_of_eq division.1) division.2.1 hs

end SunProjectedCountA62e
