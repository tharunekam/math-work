import RoughUnion

namespace HouZengRough

open HouZengCertificate

structure Row where
  shift : ℕ
  weight : ℕ
  s : ℕ
  t : ℕ
deriving DecidableEq

def smallPrimes : List ℕ := (List.range 74).filter fun p => decide p.Prime

def residueHit (p v : ℕ) (x : Row) : Bool := decide (x.shift % p = v)

def rowOK (threshold cap : ℕ) (x : Row) : Bool :=
  decide (2 ≤ x.s ∧ x.s ≤ threshold + 1 ∧ 1 ≤ x.t ∧ x.t ≤ threshold ∧
    x.shift + 3 ≤ threshold ∧ x.weight ≤ cap ∧ Nat.fastFib x.s + catalanValue x.t = x.shift)

def bucketOK (rows : List Row) (bounds : List ℕ) (r p : ℕ) : Bool :=
  if p ∣ 30 then decide (mass Row.weight (residueHit p (r % p)) rows ≤ bounds.getD p 0)
  else (List.range p).all fun v =>
    decide (mass Row.weight (residueHit p v) rows ≤ bounds.getD p 0)

def HasThree (n : ℕ) : Prop :=
  ∃ shifts : List ℕ, shifts.Nodup ∧ 3 ≤ shifts.length ∧
    ∀ x ∈ shifts, ∃ s t : ℕ, 2 ≤ s ∧ s ≤ n + 1 ∧ 1 ≤ t ∧ t ≤ n ∧
      x = Nat.fib s + catalan t ∧
      3 ≤ n - x ∧ ∀ q : ℕ, q.Prime → q ≤ 73 → ¬q ∣ n - x

theorem bucket_sound {rows : List Row} {bounds : List ℕ} {r n p : ℕ}
    (h : bucketOK rows bounds r p = true) (hp : 0 < p) (hr : n % 30 = r) :
    mass Row.weight (residueHit p (n % p)) rows ≤ bounds.getD p 0 := by
  unfold bucketOK at h
  split at h
  next hd =>
    have he : r % p = n % p := by rw [← hr, Nat.mod_mod_of_dvd n hd]
    rw [← he]
    exact of_decide_eq_true h
  next =>
    exact of_decide_eq_true (List.all_eq_true.mp h (n % p) (List.mem_range.mpr (Nat.mod_lt n hp)))

theorem family_sound (threshold r cap : ℕ) (rows : List Row) (bounds : List ℕ)
    (hnodup : (rows.map Row.shift).Nodup)
    (hrows : rows.all (rowOK threshold cap) = true)
    (hbuckets : smallPrimes.all (bucketOK rows bounds r) = true)
    (hgap : (smallPrimes.map (fun p => bounds.getD p 0)).sum + cap * 2 <
      mass Row.weight (fun _ => true) rows)
    {n : ℕ} (hn : threshold ≤ n) (hr : n % 30 = r) : HasThree n := by
  let hit : ℕ → Row → Bool := fun p x => residueHit p (n % p) x
  let keep : Row → Bool := fun x => !(caught hit smallPrimes x)
  have row_facts (x : Row) (hx : x ∈ rows) :
      2 ≤ x.s ∧ x.s ≤ threshold + 1 ∧ 1 ≤ x.t ∧ x.t ≤ threshold ∧
      x.shift + 3 ≤ threshold ∧ x.weight ≤ cap ∧ Nat.fib x.s + catalan x.t = x.shift := by
    have h := List.all_eq_true.mp hrows x hx
    simpa only [rowOK, Nat.fastFib_eq, catalanValue_eq, decide_eq_true_eq] using h
  have hweight (x : Row) (hx : x ∈ rows) : x.weight ≤ cap := (row_facts x hx).2.2.2.2.2.1
  have hcap (p : ℕ) (hp : p ∈ smallPrimes) : mass Row.weight (hit p) rows ≤ bounds.getD p 0 := by
    have hprime : p.Prime := of_decide_eq_true (List.mem_filter.mp hp).2
    exact bucket_sound (List.all_eq_true.mp hbuckets p hp) hprime.pos hr
  have count := weighted_survivor_count rows smallPrimes Row.weight hit (fun p => bounds.getD p 0)
    cap 2 hweight hcap hgap
  let good := rows.filter keep
  have hsub : good.Sublist rows := List.filter_sublist
  refine ⟨good.map Row.shift, hnodup.sublist (hsub.map Row.shift), ?_, ?_⟩
  · rw [List.length_map]
    have hcount : 2 < good.length := count
    omega
  · intro x hx
    obtain ⟨v, hv, hshift⟩ := List.mem_map.mp hx
    obtain ⟨hvrow, hvkeep⟩ := List.mem_filter.mp hv
    obtain ⟨hs, hsi, ht, hti, hsize, _, hform⟩ := row_facts v hvrow
    subst x
    refine ⟨v.s, v.t, hs, by omega, ht, by omega, hform.symm, by omega, ?_⟩
    intro q hq h73 hdvd
    have hqmem : q ∈ smallPrimes :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true hq⟩
    have hfalse : caught hit smallPrimes v = false := by
      cases he : caught hit smallPrimes v <;> simp [keep, he] at hvkeep ⊢
    have hnot := (caught_false_iff hit smallPrimes v).mp hfalse q hqmem
    have hmod : v.shift % q = n % q := (Nat.modEq_iff_dvd' (by omega : v.shift ≤ n)).mpr hdvd
    simp [hit, residueHit, hmod] at hnot

end HouZengRough
