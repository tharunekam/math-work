namespace DensityHeader

open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

def frame (bits : List Bool) : List Bool :=
  bits.flatMap (fun b => [true,b]) ++ [false,false]

def unframe : List Bool → List Bool × List Bool
  | true :: b :: rest =>
    let v := unframe rest
    (b :: v.1, v.2)
  | false :: _ :: rest => ([], rest)
  | _ => ([], [])

theorem unframe_frame (bits suffix : List Bool) :
    unframe (frame bits ++ suffix) = (bits,suffix) := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    change (fun v : List Bool × List Bool => (b::v.1,v.2))
        (unframe (frame bs ++ suffix)) = (b::bs,suffix)
    rw [ih]

def value : List Bool → ℕ
  | [] => 0
  | b::bs => (if b then 1 else 0) + 2 * value bs

theorem value_bits (n : ℕ) : value (Nat.bits n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n=0
    · subst n; rfl
    · have half : n/2 < n := Nat.div_lt_self (by omega) (by decide)
      have bit : (if decide (n%2=1) then 1 else 0) = n%2 := by
        have hb := Nat.mod_lt n (by decide : 0<2)
        by_cases e : n%2=1 <;> simp [e] <;> omega
      rw [bits_halve hz]
      change (if decide (n%2=1) then 1 else 0) + 2 * value (Nat.bits (n/2)) = n
      rw [bit, ih _ half]
      exact Nat.mod_add_div n 2

/-- Subtract one at fixed width, reporting underflow if all bits are zero. -/
def decWord : List Bool → Option (List Bool)
  | [] => none
  | true::bits => some (false::bits)
  | false::bits => (decWord bits).map (true :: ·)

theorem decWord_spec (bits : List Bool) :
    match decWord bits with
    | none => value bits=0
    | some ys => value bits=value ys+1 ∧ ys.length=bits.length := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | true => simp [decWord, value] <;> omega
    | false =>
      cases h : decWord bs with
      | none =>
        simp [h] at ih
        simp [decWord, h, value, ih]
      | some ys =>
        simp [h] at ih
        obtain ⟨hv,hl⟩ := ih
        simp [decWord, h, value, hl, hv] <;> omega

/-- Each attempt consumes one payload byte, including on malformed inputs. -/
def ticks : ℕ → List Bool → ℕ
  | 0, _ => 0
  | fuel+1, bs =>
    match decWord bs with
    | none => 0
    | some ys => ticks fuel ys + 1

theorem ticks_eq (fuel : ℕ) (bs : List Bool) :
    ticks fuel bs = min fuel (value bs) := by
  induction fuel generalizing bs with
  | zero => simp [ticks]
  | succ fuel ih =>
    have spec := decWord_spec bs
    cases h : decWord bs with
    | none =>
      simp [h] at spec
      simp [ticks,h,spec]
    | some ys =>
      simp [h] at spec
      rw [ticks,h,ih,spec.1]
      omega

def preprocess (p q : ℕ) (xs : List Bool) : List Bool :=
  let first := unframe xs
  let body := (unframe first.2).2
  let t := p*ticks body.length first.1 / q
  List.replicate t true ++ [false] ++ frame first.1 ++ frame (Nat.bits t) ++ body

theorem preprocess_valid (δ : ℚ) (d : ℕ) (hδ : 0<δ) (hd : δ ≤ (d:ℚ))
    (n : ℕ) (body : List Bool) (hbody : d*n ≤ body.length) :
    let t := ⌊δ*n⌋.toNat
    preprocess δ.num.natAbs δ.den (encNat n ++ encNat (d*n) ++ body) =
      List.replicate t true ++ [false] ++ encNat n ++ encNat t ++ body := by
  have hdpos : 0 < (d:ℚ) := hδ.trans_le hd
  have dn : 1 ≤ d := by exact_mod_cast hdpos
  have nb : n ≤ body.length := (show n ≤ d*n from
    calc n = 1*n := by simp
         _ ≤ d*n := Nat.mul_le_mul_right n dn).trans hbody
  have enc (x : ℕ) : encNat x = frame (Nat.bits x) := rfl
  simp only [enc, preprocess, List.append_assoc, unframe_frame, ticks_eq, value_bits,
    Nat.min_eq_right nb, rat_target δ hδ n]

end DensityHeader
