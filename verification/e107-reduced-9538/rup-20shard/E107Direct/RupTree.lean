import E107Direct.PackedDefinitions

/-! Sound RUP (reverse unit propagation) binary decision tree checker for Erdős 107.
Every clause is unpacked directly from the 150 packed 36-bit chunks and verified in
forward unit-propagation order with a single Nat bitmask `m` (`m.testBit l` means
literal `l` with `2 ≤ l` is forced true under any satisfying valuation extending the branch). -/

namespace E107.RupTree
open E107.PackedUnitCases

/-- Literal `l` (`2 ≤ l`, `2*x` positive, `2*x+1` negative) holds under valuation `v`. -/
def litHolds (v : Nat → Bool) (l : Nat) : Prop :=
  v (l / 2) = decide (l % 2 = 0)

/-- A packed 36-bit row holds under `v` iff at least one nonzero 12-bit literal (`≥ 2`) holds. -/
def PackedHolds (v : Nat → Bool) (p : Nat) : Prop :=
  (2 ≤ p % 4096 ∧ litHolds v (p % 4096)) ∨
  (2 ≤ (p / 4096) % 4096 ∧ litHolds v ((p / 4096) % 4096)) ∨
  (2 ≤ (p / 16777216) % 4096 ∧ litHolds v ((p / 16777216) % 4096))

/-- Every literal `l ≥ 2` asserted in bitmask `m` holds under `v`. -/
def MaskOk (v : Nat → Bool) (m : Nat) : Prop :=
  ∀ l, 2 ≤ l → m.testBit l = true → litHolds v l

/-- Single-literal update against the current forced-literal mask `m`.
Returns `0` (already falsified or empty), `u` (new unit), or `1` (two distinct open literals). -/
def updLit (m u l : Nat) : Nat :=
  if l < 2 then u
  else if m.testBit (l ^^^ 1) then u
  else if u = 0 then l
  else if u = l then l
  else 1

/-- Unpack a 36-bit row and run one unit-propagation step.
Sentinel return values: `0` = conflict, `1` = non-unit failure, otherwise new mask `m'`. -/
def stepBase (m i : Nat) : Nat :=
  let p := packedRow i
  let u1 := updLit m 0 (p % 4096)
  let u2 := if u1 = 1 then 1 else updLit m u1 ((p / 4096) % 4096)
  let u3 := if u2 = 1 then 1 else updLit m u2 ((p / 16777216) % 4096)
  if u3 = 0 then 0 else if u3 = 1 then 1 else m ||| (1 <<< u3)

def signLit (p : Nat) (b : Bool) : Nat := if b then 2 * p else 2 * p + 1

def pathLit : List (Nat × Bool) → Nat → Nat
  | [], _ => 0
  | (p, b) :: _, 0 => signLit p b
  | _ :: rest, i + 1 => pathLit rest i

def stepLit (m l : Nat) : Nat :=
  if l < 2 then 1
  else if m.testBit (l ^^^ 1) then 0
  else m ||| (1 <<< l)

def stepRow (word : Nat) (path : List (Nat × Bool)) (m r : Nat) : Nat :=
  if r < 9538 then stepBase m r
  else if r < 9552 then stepLit m (signLit (unitIndex (r - 9538)) (word.testBit (r - 9538)))
  else stepLit m (pathLit path (r - 9552))

/-- Run forward unit propagation over clause indices `rs` starting from mask `m`. -/
def rupRun (word : Nat) (path : List (Nat × Bool)) : Nat → List Nat → Bool
  | 0, _ => true
  | 1, _ => false
  | _, [] => false
  | m, r :: rs =>
    match stepRow word path m r with
    | 0 => true
    | 1 => false
    | m' => rupRun word path m' rs

/-- Check a leaf proof starting from `m = 2` (so every asserted bit `l ≥ 2` keeps `m' ≠ 0, 1`). -/
def checkRup (word : Nat) (path : List (Nat × Bool)) (rs : List Nat) : Bool :=
  rupRun word path 2 rs

abbrev Path := List (Nat × Bool)

inductive Tree where
  | leaf (steps : List Nat)
  | split (pivot : Nat) (yes no : Tree)

def Tree.Valid : Tree → Nat → Path → Prop
  | .leaf rs, word, path => checkRup word path rs = true
  | .split p yes no, word, path =>
    yes.Valid word (path ++ [(p, true)]) ∧ no.Valid word (path ++ [(p, false)])

def Agrees (v : Nat → Bool) (path : Path) : Prop :=
  ∀ e ∈ path, v e.1 = e.2

private theorem xor_one_ge_two {l : Nat} (hl : 2 ≤ l) : 2 ≤ l ^^^ 1 := by
  have hdiv : (l ^^^ 1) / 2 = l / 2 := by
    have := Nat.shiftRight_eq_div_pow (l ^^^ 1) 1
    have h2 := Nat.shiftRight_eq_div_pow l 1
    rw [← this, ← h2]
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_xor]
    have hb : (1 : Nat).testBit (1 + k) = false := by
      simpa using Nat.testBit_two_pow_of_ne (show 0 ≠ 1 + k by omega)
    simp [hb]
  omega

private theorem not_litHolds_of_neg {v : Nat → Bool} {l : Nat}
    (h : litHolds v (l ^^^ 1)) : ¬ litHolds v l := by
  have hdiv : (l ^^^ 1) / 2 = l / 2 := by
    have := Nat.shiftRight_eq_div_pow (l ^^^ 1) 1
    have h2 := Nat.shiftRight_eq_div_pow l 1
    rw [← this, ← h2]
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_xor]
    have hb : (1 : Nat).testBit (1 + k) = false := by
      simpa using Nat.testBit_two_pow_of_ne (show 0 ≠ 1 + k by omega)
    simp [hb]
  have hmod : (l ^^^ 1) % 2 ≠ l % 2 := by
    have hb : (l ^^^ 1).testBit 0 = !(l.testBit 0) := by
      rw [Nat.testBit_xor]; simp
    simp only [Nat.testBit_zero] at hb
    intro heq; rw [heq] at hb
    cases h0 : decide (l % 2 = 1) <;> simp_all
  unfold litHolds at h ⊢
  rw [hdiv] at h
  intro hgood
  rw [hgood] at h
  have : decide ((l ^^^ 1) % 2 = 0) = decide (l % 2 = 0) := h.symm
  have h1 : (l ^^^ 1) % 2 = 0 ↔ l % 2 = 0 := by
    simpa only [decide_eq_decide] using (show decide ((l ^^^ 1) % 2 = 0) = decide (l % 2 = 0) from h.symm)
  omega

private theorem maskOk_set {v : Nat → Bool} {m u : Nat} (hm : MaskOk v m)
    (hu : litHolds v u) : MaskOk v (m ||| (1 <<< u)) := by
  intro l hl hbit
  rw [Nat.testBit_or, Bool.or_eq_true] at hbit
  rcases hbit with h1 | h2
  · exact hm l hl h1
  · rw [Nat.shiftLeft_eq, Nat.one_mul] at h2
    have heq : l = u :=
      if hne : l = u then hne else False.elim (by
        have := Nat.testBit_two_pow_of_ne (Ne.symm hne : u ≠ l)
        simp [this] at h2)
    exact heq ▸ hu

/-- Clean characterization of `updLit m u l`: if `u` is either `0` (no open lit) or
holds the unique open lit forcing `litHolds v u` whenever the remaining lits are false,
then `updLit` preserves that invariant across the literal `l`. -/
private theorem updLit_open {v : Nat → Bool} {m u l : Nat} (hm : MaskOk v m) :
    (updLit m u l = 0 → u = 0 ∧ ¬ (2 ≤ l ∧ litHolds v l)) ∧
    (2 ≤ l → litHolds v l → u = 0 → updLit m u l = l) ∧
    (updLit m u l = u ∨ updLit m u l = l ∨ updLit m u l = 1) := by
  unfold updLit
  split
  · next h => exact ⟨fun hu => ⟨hu, fun hl => by omega⟩, fun hl => by omega, Or.inl rfl⟩
  · next hge =>
    split
    · next hneg =>
      have hn : ¬ litHolds v l := not_litHolds_of_neg (hm (l ^^^ 1) (xor_one_ge_two (by omega)) hneg)
      exact ⟨fun hu => ⟨hu, fun hl => hn hl.2⟩, fun _ hl _ => False.elim (hn hl), Or.inl rfl⟩
    · split
      · next hu0 =>
        subst hu0
        exact ⟨fun h => False.elim (by omega), fun _ _ _ => rfl, Or.inr (Or.inl rfl)⟩
      · next hge =>
        split
        · next heq => exact ⟨fun h => False.elim (by omega), fun _ _ h0 => by omega, Or.inl heq.symm⟩
        · exact ⟨fun h => False.elim (by omega), fun _ _ h0 => by omega, Or.inr (Or.inr rfl)⟩

private theorem updLit_eq_l {m u l : Nat} (h0 : u ≠ 0) (hl : 2 ≤ l)
    (heq : updLit m u l = l) : l = u := by
  unfold updLit at heq
  by_cases hlt : l < 2
  · omega
  · by_cases hneg : m.testBit (l ^^^ 1) = true
    · simp only [hlt, ↓reduceIte, hneg] at heq; exact heq.symm
    · by_cases hu : u = 0
      · exact (h0 hu).elim
      · by_cases hul : u = l
        · exact hul.symm
        · simp [hlt, hneg, hu, hul] at heq; omega

private theorem stepBase_sound {v : Nat → Bool} {m i : Nat}
    (hm : MaskOk v m) (hp : PackedHolds v (packedRow i)) :
    stepBase m i ≠ 0 ∧ (stepBase m i ≠ 1 → MaskOk v (stepBase m i)) := by
  unfold stepBase
  let p := packedRow i
  let a := p % 4096
  let b := (p / 4096) % 4096
  let c := (p / 16777216) % 4096
  let u1 := updLit m 0 a
  let u2 := if u1 = 1 then 1 else updLit m u1 b
  let u3 := if u2 = 1 then 1 else updLit m u2 c
  change (if u3 = 0 then 0 else if u3 = 1 then 1 else m ||| (1 <<< u3)) ≠ 0 ∧
    ((if u3 = 0 then 0 else if u3 = 1 then 1 else m ||| (1 <<< u3)) ≠ 1 →
      MaskOk v (if u3 = 0 then 0 else if u3 = 1 then 1 else m ||| (1 <<< u3)))
  have h1 := updLit_open (u := 0) (l := a) hm
  have h2 := updLit_open (u := u1) (l := b) hm
  have h3 := updLit_open (u := u2) (l := c) hm
  have hno0 : u3 ≠ 0 := by
    intro hz
    have hu2_ne1 : u2 ≠ 1 := by intro e; simp [u3, e] at hz
    have hz' : updLit m u2 c = 0 := by simpa [u3, hu2_ne1] using hz
    obtain ⟨hu2_0, hnc⟩ := h3.1 hz'
    have hu1_ne1 : u1 ≠ 1 := by intro e; simp [u2, e] at hu2_0
    have hu2_eq : updLit m u1 b = 0 := by simpa [u2, hu1_ne1] using hu2_0
    obtain ⟨hu1_0, hnb⟩ := h2.1 hu2_eq
    obtain ⟨_, hna⟩ := h1.1 hu1_0
    rcases hp with ha | hb | hc
    · exact hna ha
    · exact hnb hb
    · exact hnc hc
  have hok_u3 : ∀ hne1 : u3 ≠ 1, 2 ≤ u3 ∧ litHolds v u3 := by
    intro hne1
    have hu2_ne1 : u2 ≠ 1 := by intro e; simp [u3, e] at hne1
    have hu1_ne1 : u1 ≠ 1 := by intro e; simp [u2, e] at hu2_ne1
    have hu3_eq : u3 = updLit m u2 c := by simp [u3, hu2_ne1]
    have hu2_eq : u2 = updLit m u1 b := by simp [u2, hu1_ne1]
    -- Case analysis on whether a, b, c is forced false!
    by_cases ha_zero : u1 = 0
    · obtain ⟨_, hna⟩ := h1.1 ha_zero
      by_cases hb_zero : u2 = 0
      · have : updLit m u1 b = 0 := hu2_eq ▸ hb_zero
        obtain ⟨_, hnb⟩ := h2.1 this
        have hc : 2 ≤ c ∧ litHolds v c := by
          rcases hp with h | h | h
          · exact False.elim (hna h)
          · exact False.elim (hnb h)
          · exact h
        have hres : updLit m u2 c = c := h3.2.1 hc.1 hc.2 hb_zero
        rw [hu3_eq, hres]; exact hc
      · -- u2 ≠ 0 and u2 ≠ 1, so u2 = b and a is false; either b holds or c holds and forces u3 = 1!
        have hb_eq : u2 = b := by
          rcases h2.2.2 with e | e | e
          · exact False.elim (hb_zero (by rw [hu2_eq, e, ha_zero]))
          · rw [hu2_eq, e]
          · exact False.elim (hu2_ne1 (hu2_eq ▸ e))
        have hb_ge2 : 2 ≤ b :=
          Classical.byContradiction fun hlt => by
          have : updLit m u1 b = u1 := by simp [updLit, hlt]
          exact hb_zero (by rw [hu2_eq, this, ha_zero])
        have hnb_false : ¬ m.testBit (b ^^^ 1) = true := by
          intro hneg
          have : updLit m u1 b = u1 := by simp [updLit, show ¬ b < 2 by omega, hneg]
          exact hb_zero (by rw [hu2_eq, this, ha_zero])
        have hb_or_c : litHolds v b ∨ (2 ≤ c ∧ litHolds v c) := by
          rcases hp with h | h | h
          · exact False.elim (hna h)
          · exact Or.inl h.2
          · exact Or.inr h
        rcases hb_or_c with hb_true | hc_true
        · rcases h3.2.2 with e | e | e
          · rw [hu3_eq, e, hb_eq]; exact ⟨hb_ge2, hb_true⟩
          · -- u3 = c; since u2 = b ≠ 0 and u2 ≠ 1, updLit m u2 c = c only when c = b
            have hcb : c = b := by
              by_cases hc2 : 2 ≤ c
              · exact hb_eq ▸ updLit_eq_l hb_zero hc2 e
              · have : updLit m u2 c = u2 := by simp [updLit, hc2]
                rw [this, hb_eq] at e; exact e.symm
            rw [hu3_eq, e, hcb]; exact ⟨hb_ge2, hb_true⟩
          · exact False.elim (hne1 (hu3_eq ▸ e))
        · -- c holds; if u3 = c we're done, if u3 = u2 then u2 = c = b so b holds!
          by_cases hcb : c = b
          · rcases h3.2.2 with e | e | e
            · rw [hu3_eq, e, hb_eq, ← hcb]; exact hc_true
            · rw [hu3_eq, e]; exact hc_true
            · exact False.elim (hne1 (hu3_eq ▸ e))
          · by_cases hcm : m.testBit (c ^^^ 1) = true
            · exact False.elim (not_litHolds_of_neg (hm (c ^^^ 1) (xor_one_ge_two hc_true.1) hcm) hc_true.2)
            · have : updLit m u2 c = 1 := by
                simp [updLit, show ¬ c < 2 by omega, hcm, hb_eq, show b ≠ 0 by omega, show b ≠ c from Ne.symm hcb]
              exact False.elim (hne1 (hu3_eq ▸ this))
    · -- u1 ≠ 0 and u1 ≠ 1, so u1 = a with a ≥ 2 and a not falsified in m!
      have ha_eq : u1 = a := by
        rcases h1.2.2 with e | e | e
        · exact False.elim (ha_zero e)
        · exact e
        · exact False.elim (hu1_ne1 e)
      have ha_ge2 : 2 ≤ a :=
        Classical.byContradiction fun hlt => ha_zero (by simp [u1, updLit, hlt])
      have ha_nm : ¬ m.testBit (a ^^^ 1) = true := by
        intro hneg; exact ha_zero (by simp [u1, updLit, show ¬ a < 2 by omega, hneg])
      have ha_ok : u2 = a := by
        rcases h2.2.2 with e | e | e
        · rw [hu2_eq, e, ha_eq]
        · have hab : b = a := by
            by_cases hb2 : 2 ≤ b
            · exact ha_eq ▸ updLit_eq_l ha_zero hb2 e
            · have : updLit m u1 b = u1 := by simp [updLit, hb2]
              rw [this, ha_eq] at e; exact e.symm
          rw [hu2_eq, e, hab]
        · exact False.elim (hu2_ne1 (hu2_eq ▸ e))
      have ha_eq3 : u3 = a := by
        rcases h3.2.2 with e | e | e
        · rw [hu3_eq, e, ha_ok]
        · have hac : c = a := by
            by_cases hc2 : 2 ≤ c
            · exact ha_ok ▸ updLit_eq_l (by omega) hc2 e
            · have : updLit m u2 c = u2 := by simp [updLit, hc2]
              rw [this, ha_ok] at e; exact e.symm
          rw [hu3_eq, e, hac]
        · exact False.elim (hne1 (hu3_eq ▸ e))
      -- Now we know b is either skipped or = a, and c is either skipped or = a!
      have hnb : 2 ≤ b → ¬ m.testBit (b ^^^ 1) = true → b = a := by
        intro hb2 hbm
        exact Classical.byContradiction fun hba =>
          have : updLit m u1 b = 1 := by
            simp [updLit, show ¬ b < 2 by omega, hbm, ha_eq, show a ≠ 0 by omega, show a ≠ b from Ne.symm hba]
          hu2_ne1 (hu2_eq ▸ this)
      have hnc : 2 ≤ c → ¬ m.testBit (c ^^^ 1) = true → c = a := by
        intro hc2 hcm
        exact Classical.byContradiction fun hca =>
          have : updLit m u2 c = 1 := by
            simp [updLit, show ¬ c < 2 by omega, hcm, ha_ok, show a ≠ 0 by omega, show a ≠ c from Ne.symm hca]
          hne1 (hu3_eq ▸ this)
      have ha_true : litHolds v a := by
        rcases hp with h | h | h
        · exact h.2
        · by_cases hbm : m.testBit (b ^^^ 1) = true
          · exact False.elim (not_litHolds_of_neg (hm (b ^^^ 1) (xor_one_ge_two h.1) hbm) h.2)
          · exact (hnb h.1 hbm) ▸ h.2
        · by_cases hcm : m.testBit (c ^^^ 1) = true
          · exact False.elim (not_litHolds_of_neg (hm (c ^^^ 1) (xor_one_ge_two h.1) hcm) h.2)
          · exact (hnc h.1 hcm) ▸ h.2
      rw [ha_eq3]; exact ⟨ha_ge2, ha_true⟩
  constructor
  · simp [hno0]
    split
    · omega
    · intro hz
      have hne1 : u3 ≠ 1 := by assumption
      have ⟨hu3_ge2, _⟩ := hok_u3 hne1
      have hb : (m ||| (1 <<< u3)).testBit u3 = true := by
        rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_self]; simp
      rw [hz] at hb; simp at hb
  · intro hne1
    have hu3_ne1 : u3 ≠ 1 := by intro e; simp [e] at hne1
    have ⟨_, hu3_true⟩ := hok_u3 hu3_ne1
    simp only [hno0, ↓reduceIte, hu3_ne1]
    exact maskOk_set hm hu3_true

private theorem stepLit_sound {v : Nat → Bool} {m l : Nat}
    (hm : MaskOk v m) (hl : 2 ≤ l → litHolds v l) (hne : stepLit m l ≠ 1) :
    stepLit m l ≠ 0 ∧ MaskOk v (stepLit m l) := by
  unfold stepLit at hne ⊢
  split at hne
  · exact False.elim (hne rfl)
  · next hge =>
    split at hne
    · next hneg =>
      have : ¬ litHolds v l := not_litHolds_of_neg (hm (l ^^^ 1) (xor_one_ge_two (by omega)) hneg)
      exact False.elim (this (hl (by omega)))
    · next hneg =>
      simp only [show ¬ l < 2 by omega, ↓reduceIte, hneg]
      have hok := maskOk_set hm (hl (by omega))
      have hne0 : m ||| (1 <<< l) ≠ 0 := by
        intro hz
        have hb : (m ||| (1 <<< l)).testBit l = true := by
          rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_self]; simp
        rw [hz] at hb; simp at hb
      exact ⟨hne0, hok⟩

private theorem holds_signLit {v : Nat → Bool} {p : Nat} {b : Bool} (h : v p = b) :
    litHolds v (signLit p b) := by
  cases b
  · have hdiv : (2 * p + 1) / 2 = p := by omega
    have hmod : (2 * p + 1) % 2 = 1 := by omega
    simp [signLit, litHolds, hdiv, hmod, h]
  · simp [signLit, litHolds, h]

private theorem holds_pathLit {v : Nat → Bool} {path : Path} (ok : Agrees v path)
    (k : Nat) (hk : 2 ≤ pathLit path k) : litHolds v (pathLit path k) := by
  induction path generalizing k with
  | nil => simp [pathLit] at hk
  | cons e rest ih =>
    rcases e with ⟨p, b⟩
    cases k with
    | zero => exact holds_signLit (ok (p, b) (by simp))
    | succ k' => exact ih (fun x hx => ok x (List.mem_cons_of_mem _ hx)) k' hk

private theorem stepRow_sound {word : Nat} {path : Path} {v : Nat → Bool}
    (base : ∀ i, i < 9538 → PackedHolds v (packedRow i))
    (bits : ∀ j, j < 14 → v (unitIndex j) = word.testBit j)
    (ok : Agrees v path) {m : Nat} (hm : MaskOk v m) (r : Nat)
    (hne : stepRow word path m r ≠ 1) :
    stepRow word path m r ≠ 0 ∧ MaskOk v (stepRow word path m r) := by
  unfold stepRow at hne ⊢
  split at hne
  · next h1 =>
    simp only [h1, ↓reduceIte] at hne ⊢
    have ⟨hn0, hok⟩ := stepBase_sound hm (base r h1)
    exact ⟨hn0, hok hne⟩
  · next h1 =>
    simp only [h1, ↓reduceIte] at hne ⊢
    split at hne
    · next h2 =>
      simp only [h2, ↓reduceIte] at hne ⊢
      exact stepLit_sound hm (fun _ => holds_signLit (bits (r - 9538) (by omega))) hne
    · next h2 =>
      simp only [h2, ↓reduceIte] at hne ⊢
      exact stepLit_sound hm (holds_pathLit ok (r - 9552)) hne

private theorem rupRun_sound {word : Nat} {path : Path} {v : Nat → Bool}
    (base : ∀ i, i < 9538 → PackedHolds v (packedRow i))
    (bits : ∀ j, j < 14 → v (unitIndex j) = word.testBit j)
    (ok : Agrees v path) :
    ∀ (rs : List Nat) (m : Nat), m ≠ 0 → MaskOk v m → rupRun word path m rs = true → False := by
  intro rs
  induction rs with
  | nil =>
    intro m hm0 _ hr
    cases m with
    | zero => exact hm0 rfl
    | succ m' => cases m' <;> simp [rupRun] at hr
  | cons r rs ih =>
    intro m hm0 hm hr
    cases m with
    | zero => exact hm0 rfl
    | succ m' =>
      cases m' with
      | zero => simp [rupRun] at hr
      | succ k =>
        rw [show rupRun word path (k + 2) (r :: rs) =
          match stepRow word path (k + 2) r with
          | 0 => true
          | 1 => false
          | m' => rupRun word path m' rs from rfl] at hr
        cases hs : stepRow word path (k + 2) r with
        | zero =>
          have ⟨hn0, _⟩ := stepRow_sound base bits ok hm r (by rw [hs]; decide)
          exact hn0 hs
        | succ m'' =>
          cases m'' with
          | zero => simp [hs] at hr
          | succ k' =>
            have hne1 : stepRow word path (k + 2) r ≠ 1 := by omega
            have ⟨_, hok'⟩ := stepRow_sound base bits ok hm r hne1
            exact ih (k' + 2) (by omega) (hs ▸ hok') (by simpa [hs] using hr)

private theorem extend {v : Nat → Bool} {path : Path} (ok : Agrees v path)
    (p : Nat) (b : Bool) (eq : v p = b) : Agrees v (path ++ [(p, b)]) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact ok e h
  · have same : e = (p, b) := by simpa using h
    exact same ▸ eq

theorem Tree.refutes (t : Tree) (word : Nat) (path : Path) (cert : t.Valid word path)
    (v : Nat → Bool) (base : ∀ i, i < 9538 → PackedHolds v (packedRow i))
    (bits : ∀ j, j < 14 → v (unitIndex j) = word.testBit j) (ok : Agrees v path) : False := by
  induction t generalizing path with
  | leaf rs =>
    have h2 : MaskOk v 2 := by
      intro l hl hb
      have : (2 : Nat).testBit l = false := by
        simpa using Nat.testBit_two_pow_of_ne (show 1 ≠ l by omega)
      simp [this] at hb
    exact rupRun_sound base bits ok rs 2 (by omega) h2 cert
  | split p yes no iy ino =>
    cases eq : v p with
    | false => exact ino _ cert.2 (extend ok p false eq)
    | true => exact iy _ cert.1 (extend ok p true eq)

theorem refute (word : Nat) (t : Tree) (cert : t.Valid word [])
    (v : Nat → Bool) (base : ∀ i, i < 9538 → PackedHolds v (packedRow i))
    (bits : ∀ j, j < 14 → v (unitIndex j) = word.testBit j) : False :=
  t.refutes word [] cert v base bits (by intro e he; cases he)

end E107.RupTree
