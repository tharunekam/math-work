import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic

namespace A087597.SignedDecimal

/-- Signed decimal difference digits, least significant first. -/
def signed : List ℤ → ℤ
  | [] => 0
  | d :: ds => d + 10 * signed ds

/-- The same decimal word with the absolute value of each individual digit. -/
def unsigned : List ℤ → ℤ
  | [] => 0
  | d :: ds => (d.natAbs : ℤ) + 10 * unsigned ds

private theorem abs_sign (d : ℤ) : (d.natAbs : ℤ) = d ∨ (d.natAbs : ℤ) = -d := by
  cases d with
  | ofNat n => exact Or.inl rfl
  | negSucc n => exact Or.inr rfl

/-- The units sign fixes the residue up to sign modulo 20. The sign of the tens
digit is immaterial because changing it changes the value by a multiple of 20. -/
theorem transfer (ds : List ℤ) :
    (20 : ℤ) ∣ signed ds - unsigned ds ∨ (20 : ℤ) ∣ signed ds + unsigned ds := by
  cases ds with
  | nil => simp [signed, unsigned]
  | cons a ds =>
    cases ds with
    | nil =>
      simp only [signed, unsigned]
      rcases abs_sign a with ha | ha <;> omega
    | cons b ds =>
      simp only [signed, unsigned]
      rcases abs_sign a with ha | ha <;> rcases abs_sign b with hb | hb <;> omega

/-- Numerical divisibility on either side forces the corresponding low signed
digits to vanish. Digits are bounded because they represent decimal jumps. -/
theorem strip (k : ℕ) (ds : List ℤ) (bound : ∀ z ∈ ds, -10 < z ∧ z < 10)
    (h : (10 : ℤ)^k ∣ signed ds ∨ (10 : ℤ)^k ∣ unsigned ds) :
    signed ds = 10^k * signed (ds.drop k) ∧ unsigned ds = 10^k * unsigned (ds.drop k) := by
  induction k generalizing ds with
  | zero => simp
  | succ k ih =>
    cases ds with
    | nil => simp [signed, unsigned]
    | cons z zs =>
      have ten (a : ℤ) (hh : (10 : ℤ)^(k+1) ∣ a) : (10 : ℤ) ∣ a := by
        obtain ⟨m, hm⟩ := hh
        exact ⟨10^k*m, by rw [hm, pow_succ]; ring⟩
      have hz : z = 0 := by
        have hb := bound z (by simp)
        rcases h with hh | hh
        · have hd := ten _ hh
          simp only [signed] at hd
          omega
        · have hd := ten _ hh
          simp only [unsigned] at hd
          rcases abs_sign z with he | he <;> omega
      subst z
      have peel (a m : ℤ) (hm : 10*a = 10^(k+1)*m) : a = 10^k*m := by
        rw [pow_succ] at hm
        nlinarith only [hm]
      have htail : (10 : ℤ)^k ∣ signed zs ∨ (10 : ℤ)^k ∣ unsigned zs := by
        rcases h with ⟨m, hm⟩ | ⟨m, hm⟩
        · left
          exact ⟨m, peel _ _ (by simpa [signed] using hm)⟩
        · right
          exact ⟨m, peel _ _ (by simpa [unsigned] using hm)⟩
      obtain ⟨hs, hu⟩ := ih zs (fun z hz => bound z (List.mem_cons_of_mem 0 hz)) htail
      constructor
      · change 0 + 10 * signed zs = 10^(k+1) * signed (zs.drop k)
        rw [hs, pow_succ]
        ring
      · change 0 + 10 * unsigned zs = 10^(k+1) * unsigned (zs.drop k)
        rw [hu, pow_succ]
        ring

/-- A positive signed jump means that the adjacent higher digit exceeds the lower one. -/
def jumps (lo hi : List ℕ) : List ℤ :=
  List.zipWith (fun a b : ℕ => (b : ℤ) - a) lo hi

def decimalJumps (n : ℕ) : List ℤ :=
  let ds := Nat.digits 10 n
  jumps ds ds.tail

/-- Ordinary absolute adjacent difference transform as in OEIS A040115. -/
def decimalDifference (n : ℕ) : ℕ :=
  let ds := Nat.digits 10 n
  Nat.ofDigits 10 (List.zipWith (fun a b : ℕ => ((a : ℤ) - b).natAbs) ds ds.tail)

private theorem unsigned_of_jumps (lo hi : List ℕ) :
    unsigned (jumps lo hi) =
      ((Nat.ofDigits 10 (List.zipWith (fun a b : ℕ => ((a : ℤ)-b).natAbs) lo hi) : ℕ) : ℤ) := by
  induction lo generalizing hi with
  | nil => rfl
  | cons a lo ih =>
    cases hi with
    | nil => rfl
    | cons b hi =>
      change (((b : ℤ)-a).natAbs : ℤ) + 10 * unsigned (jumps lo hi) = _
      have hflip : ((b : ℤ)-a).natAbs = ((a : ℤ)-b).natAbs := by
        rw [show (b : ℤ)-a = -((a : ℤ)-b) by ring, Int.natAbs_neg]
      rw [hflip, ih]
      simp [Nat.ofDigits_cons]

private theorem bounded_jumps (lo hi : List ℕ)
    (hl : ∀ a ∈ lo, a < 10) (hh : ∀ b ∈ hi, b < 10) :
    ∀ z ∈ jumps lo hi, -10 < z ∧ z < 10 := by
  induction lo generalizing hi with
  | nil => simp [jumps]
  | cons a lo ih =>
    cases hi with
    | nil => simp [jumps]
    | cons b hi =>
      intro z hz
      change z ∈ ((b : ℤ) - a) :: jumps lo hi at hz
      rcases List.mem_cons.mp hz with he | he
      · subst z
        have ha := hl a (by simp)
        have hb := hh b (by simp)
        omega
      · exact ih hi (fun x hx => hl x (List.mem_cons_of_mem a hx))
          (fun x hx => hh x (List.mem_cons_of_mem b hx)) z he

theorem unsigned_decimal (n : ℕ) : unsigned (decimalJumps n) = (decimalDifference n : ℤ) :=
  unsigned_of_jumps _ _

/-- If either ordinary decimal word is divisible by ten to the power k, both
have that factor. Their stripped values agree up to sign modulo twenty. -/
theorem decimal_strip_and_transfer (n k : ℕ)
    (h : (10 : ℤ)^k ∣ signed (decimalJumps n) ∨ (10 : ℤ)^k ∣ (decimalDifference n : ℤ)) :
    let ds := (decimalJumps n).drop k
    signed (decimalJumps n) = 10^k * signed ds ∧ (decimalDifference n : ℤ) = 10^k * unsigned ds ∧
      ((20 : ℤ) ∣ signed ds - unsigned ds ∨ (20 : ℤ) ∣ signed ds + unsigned ds) := by
  have hd : ∀ a ∈ Nat.digits 10 n, a < 10 :=
    fun _ hx => Nat.digits_lt_base (by decide) hx
  have tail_bound (xs : List ℕ) (hx : ∀ a ∈ xs, a < 10) : ∀ a ∈ xs.tail, a < 10 := by
    cases xs <;> simp_all
  have hb := bounded_jumps _ _ hd (tail_bound _ hd)
  have bridge := unsigned_decimal n
  obtain ⟨hs, hu⟩ := strip k (decimalJumps n) hb (by simpa only [bridge] using h)
  exact ⟨hs, bridge.symm.trans hu, transfer _⟩

#print axioms decimal_strip_and_transfer

end A087597.SignedDecimal
