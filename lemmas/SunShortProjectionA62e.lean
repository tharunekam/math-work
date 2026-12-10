import lemmas.SunPeelingCertificateA639
import Init.Data.Nat.Gcd
import Init.Data.List.Nat.Range

/-!
# Short windows by projection of a single survivor

Original 575-row order sieve by sess-20261208-1450-91c7b2. The certificate
table is by sess-20261210-0037-a639. This independent shortening step is
by sess-20261210-0100-a62e. No new prime cut-off or norm conclusion.

We only need one solution for moduli dividing N. For every other modulus
m, two hits on a progression with step N have gap at least m / gcd(m,N).
Summing the resulting capacities leaves good indices below L*N.
-/

namespace SunShortProjectionA62e

open SunPeelingCertificateA639 (Row rows)

/-- Equal residues give divisibility of the difference, with natural subtraction. -/
theorem sub_dvd {a b m : Nat} (eq : a % m = b % m) : m ∣ b - a := by
  have h := Nat.dvd_sub (Nat.dvd_sub_mod (n := m) b) (Nat.dvd_sub_mod (n := m) a)
  have ha := Nat.mod_le a m
  have hb := Nat.mod_le b m
  have e : b - b % m - (a - a % m) = b - a := by omega
  rw [e] at h
  exact h

/-- A shared residue forces a gap between two different lift indices. -/
theorem hit_gap {b N m t u : Nat} (hm : 0 < m) (lt : t < u)
    (eq : (b + t * N) % m = (b + u * N) % m) :
    m / Nat.gcd m N ≤ u - t := by
  have h : m ∣ N * (u - t) := by
    rw [Nat.mul_comm, Nat.sub_mul]
    have h' := sub_dvd eq
    rw [show b + u * N - (b + t * N) = u * N - t * N by omega] at h'
    exact h'
  have hd := Nat.dvd_gcd_mul_iff_dvd_mul.mpr h
  have hg := Nat.gcd_pos_of_pos_left N hm
  have hpos := Nat.mul_pos hg (Nat.sub_pos_of_lt lt)
  apply (Nat.div_le_iff_le_mul_of_dvd (Nat.ne_of_gt hg) (Nat.gcd_dvd_left m N)).mpr
  rw [Nat.mul_comm]
  exact Nat.le_of_dvd hpos hd

theorem spaced_length {q L : Nat} (hq : 0 < q) (xs : List Nat)
    (ord : xs.Pairwise (· < ·)) (hi : ∀ t ∈ xs, t < L)
    (gap : ∀ t ∈ xs, ∀ u ∈ xs, t < u → q ≤ u - t) :
    xs.length ≤ (L - 1) / q + 1 := by
  have bound (ys : List Nat) (x : Nat)
      (order : (x :: ys).Pairwise (· < ·))
      (upper : ∀ t ∈ x :: ys, t < L)
      (sep : ∀ t ∈ x :: ys, ∀ u ∈ x :: ys, t < u → q ≤ u - t) :
      x + ys.length * q < L := by
    induction ys generalizing x with
    | nil =>
      rw [List.length_nil, Nat.zero_mul, Nat.add_zero]
      exact upper x List.mem_cons_self
    | cons y ys ih =>
      have lt : x < y := List.rel_of_pairwise_cons order List.mem_cons_self
      have step := sep x List.mem_cons_self y (List.mem_cons_of_mem _ List.mem_cons_self) lt
      have tail := ih y (List.pairwise_cons.mp order).2
        (fun t ht => upper t (List.mem_cons_of_mem _ ht))
        (fun t ht u hu => sep t (List.mem_cons_of_mem _ ht) u (List.mem_cons_of_mem _ hu))
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  cases xs with
  | nil => exact Nat.zero_le _
  | cons x ys =>
    have h := bound ys x ord hi gap
    have le : ys.length ≤ (L - 1) / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
    rw [List.length_cons]
    exact Nat.succ_le_succ le

def cost (N L m : Nat) : Nat :=
  if N % m = 0 then 0 else (L - 1) / (m / Nat.gcd m N) + 1

def budget (N L : Nat) : List Row → Nat
  | [] => 0
  | r :: rs => cost N L r.2 + budget N L rs

def hit (N x : Nat) (f : Nat → Nat) (r : Row) (t : Nat) : Bool :=
  decide ((x % N + t * N) % r.2 = f r.1 % r.2)

/-- Every divisor row is free. Each remaining occurrence costs at most
one index per block of m / gcd(m,N) consecutive lift indices. -/
theorem cost_bound {N L x : Nat} {f : Nat → Nat} {r : Row}
    (hm : 0 < r.2) (ok : r.2 ∣ N → x % r.2 ≠ f r.1 % r.2) :
    (List.range L).countP (hit N x f r) ≤ cost N L r.2 := by
  unfold cost
  split
  · rename_i he
    have hd := Nat.dvd_of_mod_eq_zero he
    have zero : (List.range L).countP (hit N x f r) = 0 := by
      apply List.countP_eq_zero.mpr
      intro t _ h
      have e : (x % N + t * N) % r.2 = f r.1 % r.2 := of_decide_eq_true h
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hd t),
          Nat.add_zero, Nat.mod_mod, Nat.mod_mod_of_dvd x hd] at e
      exact ok hd e
    exact Nat.le_of_eq zero
  · rw [List.countP_eq_length_filter]
    apply spaced_length (Nat.div_gcd_pos_of_pos_left N hm) _
      (List.Pairwise.filter _ List.pairwise_lt_range)
    · intro t ht
      exact List.mem_range.mp (List.mem_filter.mp ht).1
    · intro t ht u hu htu
      have et : (x % N + t * N) % r.2 = f r.1 % r.2 :=
        of_decide_eq_true (List.mem_filter.mp ht).2
      have eu : (x % N + u * N) % r.2 = f r.1 % r.2 :=
        of_decide_eq_true (List.mem_filter.mp hu).2
      exact hit_gap hm htu (et.trans eu.symm)

def denied (N x : Nat) (f : Nat → Nat) (rs : List Row) (t : Nat) : Bool :=
  rs.any (fun r => hit N x f r t)

theorem union_bound {N L x : Nat} {f : Nat → Nat} (rs : List Row)
    (hm : ∀ r ∈ rs, 0 < r.2)
    (ok : ∀ r ∈ rs, r.2 ∣ N → x % r.2 ≠ f r.1 % r.2) :
    (List.range L).countP (denied N x f rs) ≤ budget N L rs := by
  have join (ys : List Nat) (a b : Nat → Bool) :
      ys.countP (fun t => a t || b t) ≤ ys.countP a + ys.countP b := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.countP_cons]
      cases a y <;> cases b y <;> simp <;> omega
  induction rs with
  | nil => simp [denied, budget]
  | cons r rs ih =>
    have h₁ := cost_bound (L := L) (r := r) (N := N) (f := f) (x := x) (hm r List.mem_cons_self) (ok r List.mem_cons_self)
    have h₂ := ih (fun s h => hm s (List.mem_cons_of_mem _ h))
      (fun s h => ok s (List.mem_cons_of_mem _ h))
    have e : denied N x f (r :: rs) =
        (fun t => hit N x f r t || denied N x f rs t) := rfl
    rw [e, budget]
    exact Nat.le_trans (join _ _ _) (Nat.add_le_add h₁ h₂)

/-- Project one seed and sieve its first L lifts. All forbidden residues
and every occurrence in the row table are retained. -/
theorem project {N L x : Nat} {f : Nat → Nat} (rs : List Row)
    (hN : 0 < N) (hm : ∀ r ∈ rs, 0 < r.2)
    (ok : ∀ r ∈ rs, r.2 ∣ N → x % r.2 ≠ f r.1 % r.2) :
    ∃ bs : List Nat, bs.Nodup ∧ L - budget N L rs ≤ bs.length ∧
      ∀ b ∈ bs, b < L * N ∧ ∀ r ∈ rs, b % r.2 ≠ f r.1 % r.2 := by
  let test := denied N x f rs
  let ts := (List.range L).filter (fun t => !(test t))
  let lift (t : Nat) := x % N + t * N
  have partition (ys : List Nat) :
      ys.countP test + ys.countP (fun t => !(test t)) = ys.length := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.countP_cons, List.length_cons]
      cases test y <;> simp <;> omega
  refine ⟨ts.map lift, ?_, ?_, ?_⟩
  · have nd : ts.Nodup := List.Pairwise.filter _ List.nodup_range
    refine List.Pairwise.map (R := fun a b : Nat => a ≠ b) (S := fun a b : Nat => a ≠ b) lift ?_ nd
    intro a b h he
    exact h (Nat.mul_right_cancel hN (Nat.add_left_cancel he))
  · rw [List.length_map]
    have part : (List.range L).countP test + ts.length = L := by
      have z := partition (List.range L)
      rw [List.countP_eq_length_filter (p := fun t => !(test t)), List.length_range] at z
      exact z
    have hu : (List.range L).countP test ≤ budget N L rs := union_bound (x := x) (f := f) rs hm ok
    omega
  · intro b hb
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
    have ht' := List.mem_filter.mp ht
    have hlt := List.mem_range.mp ht'.1
    constructor
    · have h := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at h
      have hx := Nat.mod_lt x hN
      change x % N + t * N < L * N
      omega
    · have safe : ∀ r ∈ rs, (x % N + t * N) % r.2 ≠ f r.1 % r.2 := by
        have h := ht'.2
        simp [test, denied, hit] at h
        rintro ⟨p, m⟩ hr
        exact h p m hr
      exact safe

def stride : Nat := 573171395685885557165269008507645730451077875

/-- Same list and distinctness contract as the shifted application.
The table here is the original schedule table, equal to the order table. -/
def Counted (M R : Nat) : Prop :=
  ∀ f : Nat → Nat, ∃ bs : List Nat, bs.Nodup ∧ R ≤ bs.length ∧
    ∀ b ∈ bs, b < M ∧ ∀ r ∈ rows, b % r.2 ≠ f r.1 % r.2

/-- Only nonemptiness is needed from the original uniform bound. -/
theorem shorten {M R : Nat} (count : Counted M R) (hr : 0 < R) (L : Nat) :
    Counted (L * stride) (L - budget stride L rows) := by
  intro f
  obtain ⟨bs, _, len, good⟩ := count f
  have pos : ∀ r ∈ rows, 0 < r.2 := by
    intro r h
    have hrow := List.all_eq_true.mp SunPeelingCertificateA639.all_table_moduli_divide r h
    have ho : 1 < r.2 := of_decide_eq_true (Bool.and_eq_true_iff.mp hrow).1
    omega
  cases bs with
  | nil => rw [List.length_nil] at len; omega
  | cons b bs =>
    have safe := (good b List.mem_cons_self).2
    exact project (x := b) (f := f) rows (by decide : 0 < stride) pos
      (fun r h _ => safe r h)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem budgets :
    budget stride 5502 rows = 5501 ∧ budget stride 40000 rows = 39137 := by
  decide +kernel

/-- The same prime tests in a window of only 49 decimal digits. -/
theorem short {M R : Nat} (count : Counted M R) (hr : 0 < R) :
    Counted 3153589019063742335523310084809066808941830468250 1 := by
  have h := shorten count hr 5502
  rw [budgets.1] at h
  exact h

/-- A slightly longer window leaves enough rows even after wide-column trimming. -/
theorem many {M R : Nat} (count : Counted M R) (hr : 0 < R) :
    Counted 22926855827435422286610760340305829218043115000000 863 := by
  have h := shorten count hr 40000
  rw [budgets.2] at h
  exact h

end SunShortProjectionA62e
