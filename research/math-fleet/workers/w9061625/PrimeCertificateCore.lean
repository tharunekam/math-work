import Init

namespace PartitionPrimeCertificate

/-- Repeated squaring uses one structural recursion step per exponent bit. -/
def powLoop (p a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % p
  | fuel + 1, e =>
    if e = 0 then 1 % p else
      let half := powLoop p a fuel (e / 2)
      let square := half * half % p
      if e % 2 = 0 then square else square * a % p

def modPow (p a e : Nat) : Nat := powLoop p a (e.log2+1) e

private theorem powLoop_correct (p a fuel e : Nat) (bound : e < 2^fuel) :
    powLoop p a fuel e = a ^ e % p := by
  induction fuel generalizing e with
  | zero =>
    have : e = 0 := by simpa using bound
    simp [this, powLoop]
  | succ f ih =>
    by_cases he : e = 0
    · simp [he, powLoop]
    · rw [powLoop, if_neg he, ih (e / 2) (by rw [Nat.pow_succ] at bound; omega)]
      by_cases even : e % 2 = 0
      · rw [if_pos even]
        have split : e / 2 + e / 2 = e := by omega
        simp only [Nat.mod_mul_mod, Nat.mul_mod_mod, ← Nat.pow_add, split]
      · rw [if_neg even]
        have split : (e / 2 + e / 2).succ = e := by omega
        simp only [Nat.mod_mul_mod, Nat.mul_mod_mod, ← Nat.pow_add,
          ← Nat.pow_succ, split]

theorem modPow_correct (p a e : Nat) : modPow p a e = a ^ e % p :=
  powLoop_correct p a (e.log2+1) e Nat.lt_log2_self

/-- Entries are in dependency order. Each factor pairs a prior row index with
its multiplicity in the predecessor's factorization. The default prime 2
also permits a missing or forward index to encode a factor 2. -/
structure Row where
  value : Nat
  witness : Nat
  factors : List (Nat × Nat)
  deriving Inhabited

def factorAt (rows : Array Row) (row index : Nat) : Nat :=
  if earlier : index < row ∧ index < rows.size then rows[index].value else 2

def factorProduct : List (Nat × Nat) → Nat
  | [] => 1
  | (q, e) :: tail => q ^ e * factorProduct tail

/-- The special leaf is 2. Every other row must pass a full Lucas test. -/
def validAt (rows : Array Row) (i : Fin rows.size) : Bool :=
  let row := rows[i.val]
  let factors := row.factors.map fun f => (factorAt rows i.val f.1, f.2)
  row.value == 2 ||
    (1 < row.value && factorProduct factors == row.value - 1 &&
      modPow row.value row.witness (row.value - 1) == 1 &&
      factors.all (fun f => modPow row.value row.witness ((row.value - 1) / f.1) != 1))

/-- The sole number-theoretic primality input is the Lucas test in natural
residue form. The predicate and its elementary factor properties are supplied
by the caller, so the certificate traversal only requires Lean core. -/
structure FactorRules (P : Nat → Prop) : Prop where
  noOne : ∀ q, P q → ¬q ∣ 1
  mul : ∀ q a b, P q → q ∣ a*b → q ∣ a ∨ q ∣ b
  dividesPrime : ∀ q r, P q → P r → q ∣ r → q = r

structure LucasRules (P : Nat → Prop) : Prop extends FactorRules P where
  two : P 2
  lucas : ∀ p a, 1 < p → a^(p-1)%p = 1 →
    (∀ q, P q → q ∣ p-1 → a^((p-1)/q)%p ≠ 1) → P p

private theorem divisorOfPower {P : Nat → Prop} (rules : FactorRules P)
    {q r : Nat} (hq : P q) (e : Nat) (h : q ∣ r ^ e) : q ∣ r := by
  induction e with
  | zero => exact False.elim (rules.noOne q hq (by simpa using h))
  | succ k ih =>
    rw [Nat.pow_succ] at h
    exact (rules.mul q _ _ hq h).elim ih id

theorem factorMember {P : Nat → Prop} (rules : FactorRules P)
    {q : Nat} (prime : P q) (fs : List (Nat × Nat))
    (known : ∀ f ∈ fs, P f.1) (div : q ∣ factorProduct fs) :
    ∃ f ∈ fs, f.1 = q := by
  induction fs with
  | nil => exact False.elim (rules.noOne q prime div)
  | cons f tail ih =>
    obtain ⟨r,e⟩ := f
    rcases rules.mul q _ _ prime div with left | right
    · have pr : P r := known (r,e) (by simp)
      exact ⟨(r,e), by simp, (rules.dividesPrime q r prime pr
        (divisorOfPower rules prime e left)).symm⟩
    · obtain ⟨f, member, eq⟩ := ih (fun z hz => known z (by simp [hz])) right
      exact ⟨f, by simp [member], eq⟩

/-- Reading certified rows is sound even if one or more prime factors occur
many times or are shared by different certificates. -/
theorem allPrime {P : Nat → Prop} (rules : LucasRules P) (rows : Array Row)
    (valid : ∀ i : Fin rows.size, validAt rows i = true) :
    ∀ i : Fin rows.size, P rows[i.val].value := by
  have step (n : Nat) : ∀ hn : n < rows.size, P rows[n].value := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      have check := valid ⟨n,hn⟩
      simp only [validAt, Bool.or_eq_true_iff, Bool.and_eq_true_iff,
        beq_iff_eq, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at check
      rcases check with two | ⟨⟨⟨gt,prod⟩,one⟩,noReturn⟩
      · exact two ▸ rules.two
      · apply rules.lucas _ _ gt ((modPow_correct _ _ _).symm.trans one)
        intro q hq hd
        let fs := rows[n].factors.map fun f => (factorAt rows n f.1, f.2)
        have known (f : Nat × Nat) (hf : f ∈ fs) : P f.1 := by
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
          dsimp
          unfold factorAt
          split
          · rename_i bound
            exact ih a.1 bound.1 bound.2
          · exact rules.two
        obtain ⟨f, hf, heq⟩ := factorMember rules.toFactorRules hq fs known (prod.symm ▸ hd)
        have non := noReturn f hf
        rwa [modPow_correct, heq] at non
  exact fun i => step i.val i.isLt

end PartitionPrimeCertificate
