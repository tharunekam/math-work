import ClassifierStripNode

/-! Packed incidence arithmetic for seven-rung completion.
Bit operations, their elementary proofs, and the bounded odd-walk
exclusion are extracted from W878 ClassifierSym.lean (Sean McLellan,
Oceanswave, PR 216508, and subsequent W878 adaptations).
Session sess-20261210-0059-a615. -/

namespace Cage70.Strip.Search
open Finset Erdos64Cage35 Cage70.Geometry.RootDistance

def rowMask (n mat u : ℕ) : ℕ := (mat >>> (n * u)) % (2 ^ n)
def setBit2 (n mat u v : ℕ) : ℕ := mat ||| (1 <<< (n * u + v))
def bitDiff (a b : ℕ) : ℕ := a &&& (a ^^^ b)

/-- O(1) lowest-set-bit index for `0 < bits < 2^36` via mod-37 lookup table (`ord_37(2) = 36`). -/
def ctzTable37 : ℕ :=
  0x124c850524e56218c29d3df5998d11c43612dc79840381b5c2681000

def ctz34 (bits : ℕ) : ℕ :=
  let p := bits - (bits &&& (bits - 1))
  (ctzTable37 >>> (6 * (p % 37))) % 64

def popLe3 (b : ℕ) : ℕ :=
  if b = 0 then 0 else
    let b1 := b &&& (b - 1)
    if b1 = 0 then 1 else
      let b2 := b1 &&& (b1 - 1)
      if b2 = 0 then 2 else 3

def stepMask (n mat : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, bits =>
    if bits = 0 then 0
    else
      let u := ctz34 bits
      let rest := stepMask n mat fuel (bits &&& (bits - 1))
      if u < n then
        if bits.testBit u then rowMask n mat u ||| rest
        else rest
      else rest

def distForb (n mat1 mat2 v : ℕ) : ℕ :=
  let s1 := rowMask n mat1 v
  let v0 := 1 <<< v
  let s2 := bitDiff (stepMask n mat2 n s1) v0
  let s3 := bitDiff (stepMask n mat1 n s2) s1
  let s4 := bitDiff (stepMask n mat2 n s3) (s2 ||| v0)
  let s5 := bitDiff (stepMask n mat1 n s4) (s1 ||| s3)
  let s6 := bitDiff (stepMask n mat2 n s5) (s2 ||| s4 ||| v0)
  let s7 := stepMask n mat1 n s6
  s1 ||| s3 ||| s5 ||| s7

lemma singleBit (i j : ℕ) : ((1 : ℕ) <<< i).testBit j = (i == j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero, beq_iff_eq]
  omega

lemma rowMask_lt (n mat u : ℕ) : rowMask n mat u < 2 ^ n :=
  Nat.mod_lt _ (Nat.two_pow_pos n)

lemma rowMask_testBit (n mat u v : ℕ) (hv : v < n) :
    (rowMask n mat u).testBit v = mat.testBit (n * u + v) := by
  rw [rowMask, Nat.testBit_mod_two_pow, decide_eq_true hv, Bool.true_and, Nat.testBit_shiftRight]

lemma pos_inj {n u1 v1 u2 v2 : ℕ} (hv1 : v1 < n) (hv2 : v2 < n)
    (h : n * u1 + v1 = n * u2 + v2) : u1 = u2 ∧ v1 = v2 := by
  have hpos : 0 < n := by omega
  have hmod := congrArg (fun x => x % n) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hv1, Nat.mod_eq_of_lt hv2] at hmod
  have hdiv := congrArg (fun x => x / n) h
  simp only [Nat.mul_add_div hpos, Nat.div_eq_of_lt hv1, Nat.div_eq_of_lt hv2, Nat.add_zero] at hdiv
  exact ⟨hdiv, hmod⟩

lemma setBit2_rowMask {n mat u v x y : ℕ} (hv : v < n) (hy : y < n) :
    (rowMask n (setBit2 n mat u v) x).testBit y =
      ((rowMask n mat x).testBit y || decide (x = u ∧ y = v)) := by
  rw [rowMask_testBit n _ x y hy, setBit2, Nat.testBit_or, singleBit, rowMask_testBit n _ x y hy]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := pos_inj hv hy h
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma bitDiff_testBit_imp {a b i : ℕ} (h : (bitDiff a b).testBit i = true) :
    a.testBit i = true := by
  rw [bitDiff, Nat.testBit_and, Bool.and_eq_true] at h
  exact h.1

lemma testBit_and_sub_one {b n : ℕ} (hb : b ≠ 0) (hlt : b < 2 ^ n) :
    ∃ k < n, b.testBit k = true ∧
      ∀ j : ℕ, (b &&& (b - 1)).testBit j = if j = k then false else b.testBit j := by
  classical
  have hex : ∃ i, b.testBit i = true := by
    by_contra hall
    apply hb
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    cases hi : b.testBit i
    · rfl
    · exact (hall ⟨i, hi⟩).elim
  let k := Nat.find hex
  have hk : b.testBit k = true := Nat.find_spec hex
  have hk_lt : k < n := by
    by_contra hge
    have h1 : b < 2 ^ k := lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : b.testBit k = false := Nat.testBit_lt_two_pow h1
    rw [hk] at h2
    cases h2
  have hmod0 : b % 2 ^ k = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hj : j < k
    · have hfalse : b.testBit j = false := by
        cases hbj : b.testBit j
        · rfl
        · exact (Nat.find_min hex hj hbj).elim
      simp [hj, hfalse]
    · simp [hj]
  set q := b / 2 ^ k with hq_def
  have hbq : b = 2 ^ k * q := by
    have := Nat.div_add_mod b (2 ^ k)
    rw [← hq_def, hmod0] at this
    omega
  have hqodd : q % 2 = 1 := by
    have h1 := hk
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← hq_def] at h1
    exact h1
  have hpos2k : 0 < 2 ^ k := Nat.two_pow_pos k
  have hbsub : b - 1 = 2 ^ k * (q - 1) + (2 ^ k - 1) := by
    have hq1 : 1 ≤ q := by
      rw [← Nat.div_add_mod q 2, hqodd]
      exact Nat.le_add_left 1 _
    have h1 : 2 ^ k * q = 2 ^ k * (q - 1) + 2 ^ k := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hq1]
    omega
  have hdiv_sub : (b - 1) / 2 ^ k = q - 1 := by
    rw [hbsub, Nat.mul_add_div hpos2k, Nat.div_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ k),
      Nat.add_zero]
  refine ⟨k, hk_lt, hk, fun j => ?_⟩
  rw [Nat.testBit_and]
  by_cases hjlt : j < k
  · have hbj : b.testBit j = false := by
      cases h1 : b.testBit j
      · rfl
      · exact (Nat.find_min hex hjlt h1).elim
    simp [hbj, show j ≠ k by omega]
  · by_cases hjeq : j = k
    · subst hjeq
      have hsubk : (b - 1).testBit k = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_sub]
        simp [show (q - 1) % 2 ≠ 1 by omega]
      rw [hsubk, Bool.and_false, if_pos rfl]
    · have hgt : k < j := by omega
      let d := j - k - 1
      have hdiv1 : (b - 1) / 2 ^ j = (q - 1) / 2 ^ (d + 1) := by
        rw [show j = k + (d + 1) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdiv_sub]
      have hdiv2 : b / 2 ^ j = q / 2 ^ (d + 1) := by
        rw [show j = k + (d + 1) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← hq_def]
      have hqdiv2 : (q - 1) / 2 = q / 2 := by
        have hq_eq : q - 1 = 2 * (q / 2) := by
          conv_lhs => rw [← Nat.div_add_mod q 2, hqodd]
          exact Nat.add_sub_cancel (2 * (q / 2)) 1
        rw [hq_eq, Nat.mul_comm, Nat.mul_div_cancel _ (by decide : 0 < 2)]
      have hdiv_eq : (q - 1) / 2 ^ (d + 1) = q / 2 ^ (d + 1) := by
        rw [show d + 1 = 1 + d by omega, Nat.pow_add, Nat.pow_one,
          ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hqdiv2]
      have htest : (b - 1).testBit j = b.testBit j := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          hdiv1, hdiv2, hdiv_eq]
      simp [htest, hjeq]

lemma card_bits_and_sub_one {b n : ℕ} (hb : b ≠ 0) (hlt : b < 2 ^ n) :
    ((univ : Finset (Fin n)).filter (fun i => (b &&& (b - 1)).testBit i.val = true)).card + 1 =
      ((univ : Finset (Fin n)).filter (fun i => b.testBit i.val = true)).card := by
  obtain ⟨k, hk_lt, hk, hbits⟩ := testBit_and_sub_one hb hlt
  let kf : Fin n := ⟨k, hk_lt⟩
  have heq : (univ : Finset (Fin n)).filter (fun i => (b &&& (b - 1)).testBit i.val = true) =
      ((univ : Finset (Fin n)).filter (fun i => b.testBit i.val = true)).erase kf := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_erase, hbits i.val]
    by_cases hi : i = kf
    · subst hi; simp [kf]
    · have hne : i.val ≠ k := fun e => hi (Fin.ext e)
      simp [hi, hne]
  have hmem : kf ∈ (univ : Finset (Fin n)).filter (fun i => b.testBit i.val = true) :=
    mem_filter.mpr ⟨mem_univ _, hk⟩
  rw [heq, Finset.card_erase_of_mem hmem]
  have hpos : 0 < ((univ : Finset (Fin n)).filter (fun i => b.testBit i.val = true)).card :=
    Finset.card_pos.mpr ⟨kf, hmem⟩
  omega

lemma card_bits_zero (n : ℕ) :
    ((univ : Finset (Fin n)).filter (fun i => (0 : ℕ).testBit i.val = true)).card = 0 := by
  simp

lemma popLe3_eq_min {b n : ℕ} (hlt : b < 2 ^ n) :
    popLe3 b = min 3 ((univ : Finset (Fin n)).filter (fun i => b.testBit i.val = true)).card := by
  let c := ((univ : Finset (Fin n)).filter (fun i => b.testBit i.val = true)).card
  change popLe3 b = min 3 c
  unfold popLe3
  by_cases h0 : b = 0
  · subst h0; simp [c, card_bits_zero]
  · simp only [h0, ↓reduceIte]
    have hlt1 : b &&& (b - 1) < 2 ^ n := lt_of_le_of_lt Nat.and_le_left hlt
    have hc1 := card_bits_and_sub_one h0 hlt
    by_cases h1 : b &&& (b - 1) = 0
    · simp only [h1, ↓reduceIte]
      rw [h1, card_bits_zero] at hc1
      change 1 = min 3 c; omega
    · simp only [h1, ↓reduceIte]
      have hc2 := card_bits_and_sub_one h1 hlt1
      by_cases h2 : (b &&& (b - 1)) &&& ((b &&& (b - 1)) - 1) = 0
      · simp only [h2, ↓reduceIte]
        rw [h2, card_bits_zero] at hc2
        change 2 = min 3 c; omega
      · simp only [h2, ↓reduceIte]
        have hlt2 : (b &&& (b - 1)) &&& ((b &&& (b - 1)) - 1) < 2 ^ n :=
          lt_of_le_of_lt Nat.and_le_left hlt1
        have hc3 := card_bits_and_sub_one h2 hlt2
        change 3 = min 3 c; omega

lemma stepMask_sound (n mat fuel bits v : ℕ)
    (hv : (stepMask n mat fuel bits).testBit v = true) :
    ∃ u < n, bits.testBit u = true ∧ (rowMask n mat u).testBit v = true := by
  induction fuel generalizing bits with
  | zero => simp [stepMask] at hv
  | succ fuel ih =>
    unfold stepMask at hv
    by_cases hb : bits = 0
    · simp [hb] at hv
    · simp only [hb, ↓reduceIte] at hv
      by_cases hu : ctz34 bits < n
      · simp only [hu, ↓reduceIte] at hv
        by_cases hbit : bits.testBit (ctz34 bits) = true
        · rw [if_pos hbit, Nat.testBit_or, Bool.or_eq_true] at hv
          rcases hv with hrow | hrest
          · exact ⟨ctz34 bits, hu, hbit, hrow⟩
          · obtain ⟨w, hw_lt, hw_bit, hw_row⟩ := ih _ hrest
            rw [Nat.testBit_and, Bool.and_eq_true] at hw_bit
            exact ⟨w, hw_lt, hw_bit.1, hw_row⟩
        · rw [if_neg hbit] at hv
          obtain ⟨w, hw_lt, hw_bit, hw_row⟩ := ih _ hv
          rw [Nat.testBit_and, Bool.and_eq_true] at hw_bit
          exact ⟨w, hw_lt, hw_bit.1, hw_row⟩
      · simp only [hu, ↓reduceIte] at hv
        obtain ⟨w, hw_lt, hw_bit, hw_row⟩ := ih _ hv
        rw [Nat.testBit_and, Bool.and_eq_true] at hw_bit
        exact ⟨w, hw_lt, hw_bit.1, hw_row⟩

lemma no_walk3 {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {A : Fin n → Fin n → Bool} (hsub : ∀ x z, A x z = true → R x z = true)
    {p p1 l1 l : Fin n} (hR : R p l = true) (hno : A p l = false)
    (e1 : A p l1 = true) (e2 : A p1 l1 = true) (e3 : A p1 l = true) : False := by
  have hl : l1 ≠ l := fun e => by subst e; rw [hno] at e1; cases e1
  have hp : p ≠ p1 := fun e => by subst e; rw [hno] at e3; cases e3
  exact h.no_4cycle hp hl (hsub _ _ e1) (hsub _ _ e2) hR (hsub _ _ e3)

lemma no_walk5 {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {A : Fin n → Fin n → Bool} (hsub : ∀ x z, A x z = true → R x z = true)
    {p p1 p2 l1 l2 l : Fin n} (hR : R p l = true) (hno : A p l = false)
    (e1 : A p l1 = true) (e2 : A p1 l1 = true) (e3 : A p1 l2 = true)
    (e4 : A p2 l2 = true) (e5 : A p2 l = true) : False := by
  have hp2 : p ≠ p2 := fun e => by subst e; rw [hno] at e5; cases e5
  by_cases hp1 : p = p1
  · subst hp1; exact no_walk3 h hsub hR hno e3 e4 e5
  · by_cases hl2 : l2 = l
    · subst hl2; exact no_walk3 h hsub hR hno e1 e2 e3
    · by_cases hp12 : p1 = p2
      · subst hp12; exact no_walk3 h hsub hR hno e1 e2 e5
      · by_cases hl12 : l1 = l2
        · subst hl12; exact no_walk3 h hsub hR hno e1 e4 e5
        · exact h.no_6cycle hp1 hp2 hp12 hl12
            (hsub _ _ e1) (hsub _ _ e2) (hsub _ _ e3) (hsub _ _ e4) (hsub _ _ e5) hR

lemma no_walk7 {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {A : Fin n → Fin n → Bool} (hsub : ∀ x z, A x z = true → R x z = true)
    {p p1 p2 p3 l1 l2 l3 l : Fin n} (hR : R p l = true) (hno : A p l = false)
    (e1 : A p l1 = true) (e2 : A p1 l1 = true) (e3 : A p1 l2 = true) (e4 : A p2 l2 = true)
    (e5 : A p2 l3 = true) (e6 : A p3 l3 = true) (e7 : A p3 l = true) : False := by
  by_cases hp1 : p = p1
  · subst hp1; exact no_walk5 h hsub hR hno e3 e4 e5 e6 e7
  · by_cases hp2 : p = p2
    · subst hp2; exact no_walk3 h hsub hR hno e5 e6 e7
    · by_cases hp3 : p = p3
      · subst hp3; rw [hno] at e7; cases e7
      · by_cases hp12 : p1 = p2
        · subst hp12; exact no_walk5 h hsub hR hno e1 e2 e5 e6 e7
        · by_cases hp13 : p1 = p3
          · subst hp13; exact no_walk3 h hsub hR hno e1 e2 e7
          · by_cases hp23 : p2 = p3
            · subst hp23; exact no_walk5 h hsub hR hno e1 e2 e3 e4 e7
            · exact h.no_8cycle hp2 hp1 (Ne.symm hp12) hp3 hp23 hp13
                (hsub _ _ e1) (hsub _ _ e2) (hsub _ _ e3) (hsub _ _ e4)
                (hsub _ _ e5) (hsub _ _ e6) (hsub _ _ e7) hR

lemma distForb_sound {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {mat1 mat2 : ℕ}
    (hsub : ∀ x z : Fin n, (rowMask n mat1 x.val).testBit z.val = true → R x z = true)
    (hsym : ∀ x z : Fin n, (rowMask n mat1 x.val).testBit z.val = (rowMask n mat2 z.val).testBit x.val)
    {p l : Fin n} (hR : R p l = true) (hno : (rowMask n mat1 p.val).testBit l.val = false)
    (hdf : (distForb n mat1 mat2 p.val).testBit l.val = true) : False := by
  let A : Fin n → Fin n → Bool := fun x z => (rowMask n mat1 x.val).testBit z.val
  have hA1 : ∀ x z : Fin n, (rowMask n mat1 x.val).testBit z.val = true → A x z = true :=
    fun _ _ hx => hx
  have hA2 : ∀ z x : Fin n, (rowMask n mat2 z.val).testBit x.val = true → A x z = true :=
    fun z x hx => (hsym x z).trans hx
  unfold distForb at hdf
  simp only [Nat.testBit_or, Bool.or_eq_true] at hdf
  rcases hdf with ((h1 | h3) | h5) | h7
  · rw [hno] at h1; cases h1
  · have h3' := bitDiff_testBit_imp h3
    obtain ⟨p1, hp1, h2, e3⟩ := stepMask_sound n mat1 n _ l.val h3'
    have h2' := bitDiff_testBit_imp h2
    obtain ⟨l1, hl1, e1, e2⟩ := stepMask_sound n mat2 n _ p1 h2'
    exact no_walk3 h hsub hR hno
      (hA1 p ⟨l1, hl1⟩ e1) (hA2 ⟨l1, hl1⟩ ⟨p1, hp1⟩ e2) (hA1 ⟨p1, hp1⟩ l e3)
  · have h5' := bitDiff_testBit_imp h5
    obtain ⟨p2, hp2, h4, e5⟩ := stepMask_sound n mat1 n _ l.val h5'
    have h4' := bitDiff_testBit_imp h4
    obtain ⟨l2, hl2, h3, e4⟩ := stepMask_sound n mat2 n _ p2 h4'
    have h3' := bitDiff_testBit_imp h3
    obtain ⟨p1, hp1, h2, e3⟩ := stepMask_sound n mat1 n _ l2 h3'
    have h2' := bitDiff_testBit_imp h2
    obtain ⟨l1, hl1, e1, e2⟩ := stepMask_sound n mat2 n _ p1 h2'
    exact no_walk5 h hsub hR hno
      (hA1 p ⟨l1, hl1⟩ e1) (hA2 ⟨l1, hl1⟩ ⟨p1, hp1⟩ e2) (hA1 ⟨p1, hp1⟩ ⟨l2, hl2⟩ e3)
      (hA2 ⟨l2, hl2⟩ ⟨p2, hp2⟩ e4) (hA1 ⟨p2, hp2⟩ l e5)
  · obtain ⟨p3, hp3, h6, e7⟩ := stepMask_sound n mat1 n _ l.val h7
    have h6' := bitDiff_testBit_imp h6
    obtain ⟨l3, hl3, h5, e6⟩ := stepMask_sound n mat2 n _ p3 h6'
    have h5' := bitDiff_testBit_imp h5
    obtain ⟨p2, hp2, h4, e5⟩ := stepMask_sound n mat1 n _ l3 h5'
    have h4' := bitDiff_testBit_imp h4
    obtain ⟨l2, hl2, h3, e4⟩ := stepMask_sound n mat2 n _ p2 h4'
    have h3' := bitDiff_testBit_imp h3
    obtain ⟨p1, hp1, h2, e3⟩ := stepMask_sound n mat1 n _ l2 h3'
    have h2' := bitDiff_testBit_imp h2
    obtain ⟨l1, hl1, e1, e2⟩ := stepMask_sound n mat2 n _ p1 h2'
    exact no_walk7 h hsub hR hno
      (hA1 p ⟨l1, hl1⟩ e1) (hA2 ⟨l1, hl1⟩ ⟨p1, hp1⟩ e2) (hA1 ⟨p1, hp1⟩ ⟨l2, hl2⟩ e3)
      (hA2 ⟨l2, hl2⟩ ⟨p2, hp2⟩ e4) (hA1 ⟨p2, hp2⟩ ⟨l3, hl3⟩ e5)
      (hA2 ⟨l3, hl3⟩ ⟨p3, hp3⟩ e6) (hA1 ⟨p3, hp3⟩ l e7)


def mask (x : V) := (1 : ℕ) <<< x.val

def bits (b : ℕ) : Finset V := univ.filter (fun i => b.testBit i.val = true)

@[simp] theorem mem_bits {x : V} {b : ℕ} :
    x ∈ bits b ↔ b.testBit x.val = true := by simp [bits]

@[simp] theorem mem_mask {x y : V} : y ∈ bits (mask x) ↔ y = x := by
  rw [mem_bits, mask, singleBit, beq_iff_eq, Fin.val_inj]
  exact eq_comm

theorem hit {x : V} {a b : ℕ} (p : x ∈ bits a) (q : x ∈ bits b) :
    a &&& b ≠ 0 := by
  have bit : (a &&& b).testBit x.val = true := by
    rw [Nat.testBit_and, mem_bits.mp p, mem_bits.mp q]
    rfl
  intro h
  simp [h] at bit

theorem hit_and {x : V} {a b : ℕ} (p : x ∈ bits a) (q : x ∈ bits b) :
    x ∈ bits (a &&& b) := by
  rw [mem_bits, Nat.testBit_and, mem_bits.mp p, mem_bits.mp q]
  rfl

theorem hit_or {x : V} {a b : ℕ} :
    x ∈ bits (a ||| b) ↔ x ∈ bits a ∨ x ∈ bits b := by
  simp only [mem_bits, Nat.testBit_or, Bool.or_eq_true]

theorem hit_diff {x : V} {a b : ℕ} :
    x ∈ bits (bitDiff a b) ↔ x ∈ bits a ∧ x ∉ bits b := by
  simp only [mem_bits, bitDiff, Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit x.val <;> cases b.testBit x.val <;> decide

theorem subset_bits {a b : ℕ} (h : bitDiff a b = 0) :
    bits a ⊆ bits b := by
  intro x hx
  by_contra hy
  have m := hit_diff.mpr ⟨hx,hy⟩
  simp [h] at m

def cap : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, b => if b = 0 then 0 else 1 + cap n (b &&& (b-1))

theorem cap_eq (n : ℕ) {b : ℕ} (h : b < 2^35) :
    cap n b = min n (bits b).card := by
  induction n generalizing b with
  | zero => simp [cap]
  | succ n ih =>
    rw [cap]
    by_cases hb : b = 0
    · subst b
      simp [bits]
    · rw [if_neg hb, ih (lt_of_le_of_lt Nat.and_le_left h)]
      have eq := card_bits_and_sub_one hb h
      change (bits (b &&& (b-1))).card + 1 = (bits b).card at eq
      omega

end Cage70.Strip.Search
#print axioms Cage70.Strip.Search.distForb_sound
#print axioms Cage70.Strip.Search.cap_eq
