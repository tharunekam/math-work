import Normal35
import PositiveCases

/-!
A completion certificate splits on open incidences, closes impossible nodes using
the girth and cubic-degree constraints, and closes positive nodes by certifying
an explicit isomorphism to a listed model. The packed bounds and their original
proof are by Sean McLellan (Oceanswave, PR 216508). The tail-count proof here
supports four leftover vertices by bounding the selected set using the input
row degree. A set of four candidate neighbors can contain at most three actual
neighbors even when all four candidate bits are set.
-/
namespace Cage70.Checker
open Finset Erdos64Cage35

private def actVert (i : ℕ) : ℕ := if i < 16 then i else i + 15
private def rowMask (n mat u : ℕ) : ℕ := (mat >>> (n * u)) % (2 ^ n)
private def setBit2 (n mat u v : ℕ) : ℕ := mat ||| (1 <<< (n * u + v))
private def bitDiff (a b : ℕ) : ℕ := a &&& (a ^^^ b)

/-- O(1) lowest-set-bit index for `0 < bits < 2^36` via mod-37 lookup table (`ord_37(2) = 36`). -/
private def ctzTable37 : ℕ :=
  0x124c850524e56218c29d3df5998d11c43612dc79840381b5c2681000

private def ctz34 (bits : ℕ) : ℕ :=
  let p := bits - (bits &&& (bits - 1))
  (ctzTable37 >>> (6 * (p % 37))) % 64

private def popLe3 (b : ℕ) : ℕ :=
  if b = 0 then 0 else
    let b1 := b &&& (b - 1)
    if b1 = 0 then 1 else
      let b2 := b1 &&& (b1 - 1)
      if b2 = 0 then 2 else 3

private def stepMask (n mat : ℕ) : ℕ → ℕ → ℕ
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

private def distForb (n mat1 mat2 v : ℕ) : ℕ :=
  let s1 := rowMask n mat1 v
  let v0 := 1 <<< v
  let s2 := bitDiff (stepMask n mat2 n s1) v0
  let s3 := bitDiff (stepMask n mat1 n s2) s1
  let s4 := bitDiff (stepMask n mat2 n s3) (s2 ||| v0)
  let s5 := bitDiff (stepMask n mat1 n s4) (s1 ||| s3)
  let s6 := bitDiff (stepMask n mat2 n s5) (s2 ||| s4 ||| v0)
  let s7 := stepMask n mat1 n s6
  s1 ||| s3 ||| s5 ||| s7

private def buildCand (n mat2 bad : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let rest := buildCand n mat2 bad i
    let u := actVert i
    if bad.testBit u then rest
    else if popLe3 (rowMask n mat2 u) < 3 then rest ||| (1 <<< u)
    else rest

private def checkDeadSide (n mat1 mat2 forb1 v : ℕ) : Bool :=
  if v < n then
    if v < 16 ∨ 31 ≤ v then
      let rv := rowMask n mat1 v
      let dv := popLe3 rv
      let bad := rv ||| rowMask n forb1 v ||| distForb n mat1 mat2 v
      let cand := buildCand n mat2 bad (n - 15)
      let m0 := if (cand &&& 255) = 0 then 0 else 1
      let m1 := if (cand &&& 65280) = 0 then 0 else 1
      let mE := popLe3 (cand >>> 31)
      decide (dv + m0 + m1 + mE < 3)
    else false
  else false

private def checkBlockL (n adjL forbL f0 base : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    let u := base + j
    (rowMask n adjL u == (1 <<< (23 + u / 2))) &&
    (rowMask n forbL u == f0) &&
    checkBlockL n adjL forbL f0 base j

private def checkBlockP (n adjP forbP f0 base : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    let u := base + j
    (rowMask n adjP u == (1 <<< (16 + u / 2))) &&
    (rowMask n forbP u == f0) &&
    checkBlockP n adjP forbP f0 base j

private def checkSym (n adjP adjL forbP forbL p l sym : ℕ) : Bool :=
  if sym = 0 then true
  else if sym ≤ 4 then
    if l < 16 then
      let sz := 1 <<< sym
      let base := (l >>> sym) <<< sym
      checkBlockL n adjL forbL (rowMask n forbL l) base sz
    else false
  else if sym ≤ 8 then
    let s := sym - 4
    if p < 16 then
      let sz := 1 <<< s
      let base := (p >>> s) <<< s
      checkBlockP n adjP forbP (rowMask n forbP p) base sz
    else false
  else false

private def forbBlockL (n p base : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, fP, fL => (fP, fL)
  | j + 1, fP, fL =>
    let u := base + j
    forbBlockL n p base j (setBit2 n fP p u) (setBit2 n fL u p)

private def forbBlockP (n l base : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, fP, fL => (fP, fL)
  | j + 1, fP, fL =>
    let u := base + j
    forbBlockP n l base j (setBit2 n fP u l) (setBit2 n fL l u)

private def applyForbOrbit (n forbP forbL p l sym : ℕ) : ℕ × ℕ :=
  if sym = 0 then (setBit2 n forbP p l, setBit2 n forbL l p)
  else if sym ≤ 4 then
    let sz := 1 <<< sym
    let base := (l >>> sym) <<< sym
    forbBlockL n p base sz forbP forbL
  else
    let s := sym - 4
    let sz := 1 <<< s
    let base := (p >>> s) <<< s
    forbBlockP n l base sz forbP forbL


private def treeEdgesList : List (ℕ × ℕ) :=
  [(20, 26), (20, 24), (20, 25), (16, 24), (17, 24), (18, 25), (19, 25),
   (16, 16), (16, 17), (17, 18), (17, 19), (18, 20), (18, 21), (19, 22), (19, 23),
   (0, 16), (1, 16), (2, 17), (3, 17), (4, 18), (5, 18), (6, 19), (7, 19),
   (8, 20), (9, 20), (10, 21), (11, 21), (12, 22), (13, 22), (14, 23), (15, 23),
   (21, 26), (22, 26), (21, 27), (21, 28), (22, 29), (22, 30),
   (23, 27), (24, 27), (25, 28), (26, 28), (27, 29), (28, 29), (29, 30), (30, 30),
   (23, 0), (23, 1), (24, 2), (24, 3), (25, 4), (25, 5), (26, 6), (26, 7),
   (27, 8), (27, 9), (28, 10), (28, 11), (29, 12), (29, 13), (30, 14), (30, 15)]

private lemma treeEdgesList_iff (x z : Fin 31) :
    (x.val, z.val) ∈ treeEdgesList ↔ treeEdge x.val z.val = true := by
  revert x z
  decide

private def addEdgeList (n : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ × ℕ
  | [], aP, aL => (aP, aL)
  | (p, l) :: rest, aP, aL => addEdgeList n rest (setBit2 n aP p l) (setBit2 n aL l p)

/- ### Section 6: Soundness of the bit-packed verifier -/

private lemma singleBit (i j : ℕ) : ((1 : ℕ) <<< i).testBit j = (i == j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero, beq_iff_eq]
  omega

private lemma rowMask_lt (n mat u : ℕ) : rowMask n mat u < 2 ^ n :=
  Nat.mod_lt _ (Nat.two_pow_pos n)

private lemma rowMask_testBit (n mat u v : ℕ) (hv : v < n) :
    (rowMask n mat u).testBit v = mat.testBit (n * u + v) := by
  rw [rowMask, Nat.testBit_mod_two_pow, decide_eq_true hv, Bool.true_and, Nat.testBit_shiftRight]

private lemma pos_inj {n u1 v1 u2 v2 : ℕ} (hv1 : v1 < n) (hv2 : v2 < n)
    (h : n * u1 + v1 = n * u2 + v2) : u1 = u2 ∧ v1 = v2 := by
  have hpos : 0 < n := by omega
  have hmod := congrArg (fun x => x % n) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hv1, Nat.mod_eq_of_lt hv2] at hmod
  have hdiv := congrArg (fun x => x / n) h
  simp only [Nat.mul_add_div hpos, Nat.div_eq_of_lt hv1, Nat.div_eq_of_lt hv2, Nat.add_zero] at hdiv
  exact ⟨hdiv, hmod⟩

private lemma setBit2_rowMask {n mat u v x y : ℕ} (hv : v < n) (hy : y < n) :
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

private lemma bitDiff_testBit_imp {a b i : ℕ} (h : (bitDiff a b).testBit i = true) :
    a.testBit i = true := by
  rw [bitDiff, Nat.testBit_and, Bool.and_eq_true] at h
  exact h.1

private lemma testBit_and_sub_one {b n : ℕ} (hb : b ≠ 0) (hlt : b < 2 ^ n) :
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

private lemma card_bits_and_sub_one {b n : ℕ} (hb : b ≠ 0) (hlt : b < 2 ^ n) :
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

private lemma card_bits_zero (n : ℕ) :
    ((univ : Finset (Fin n)).filter (fun i => (0 : ℕ).testBit i.val = true)).card = 0 := by
  simp

private lemma popLe3_eq_min {b n : ℕ} (hlt : b < 2 ^ n) :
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

private lemma stepMask_sound (n mat fuel bits v : ℕ)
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

private lemma no_walk3 {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {A : Fin n → Fin n → Bool} (hsub : ∀ x z, A x z = true → R x z = true)
    {p p1 l1 l : Fin n} (hR : R p l = true) (hno : A p l = false)
    (e1 : A p l1 = true) (e2 : A p1 l1 = true) (e3 : A p1 l = true) : False := by
  have hl : l1 ≠ l := fun e => by subst e; rw [hno] at e1; cases e1
  have hp : p ≠ p1 := fun e => by subst e; rw [hno] at e3; cases e3
  exact h.no_4cycle hp hl (hsub _ _ e1) (hsub _ _ e2) hR (hsub _ _ e3)

private lemma no_walk5 {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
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

private lemma no_walk7 {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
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

private lemma distForb_sound {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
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

private lemma buildCand_testBit (n mat2 bad k i : ℕ) (hik : i < k)
    (hbad : bad.testBit (actVert i) = false)
    (hdeg : popLe3 (rowMask n mat2 (actVert i)) < 3) :
    (buildCand n mat2 bad k).testBit (actVert i) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold buildCand
    dsimp only
    by_cases heq : i = k
    · subst heq
      simp only [hbad, Bool.false_eq_true, ↓reduceIte, hdeg, Nat.testBit_or, singleBit,
        beq_self_eq_true, Bool.or_true]
    · have hrec := ih (by omega)
      split_ifs
      · exact hrec
      · rw [Nat.testBit_or, hrec]; rfl
      · exact hrec

private lemma buildCand_lt (n mat2 bad k : ℕ) (hk : k ≤ n - 15) (hn : 32 ≤ n) :
    buildCand n mat2 bad k < 2 ^ n := by
  induction k with
  | zero => exact Nat.two_pow_pos n
  | succ k ih =>
    unfold buildCand
    dsimp only
    have hrec := ih (by omega)
    split_ifs
    · exact hrec
    · have hu : actVert k < n := by unfold actVert; split_ifs <;> omega
      have hbit : (1 : ℕ) <<< actVert k < 2 ^ n := by
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by omega) hu
      exact Nat.or_lt_two_pow hrec hbit
    · exact hrec

private lemma checkDeadSide_sound {n : ℕ} (hn1 : 32 ≤ n) (hn2 : n ≤ 35)
    {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {mat1 mat2 forb1 : ℕ}
    (hfull : ∀ (p l : Fin n), 16 ≤ l.val → l.val < 31 → R p l = true →
      (rowMask n mat1 p.val).testBit l.val = true)
    (hhalf : ∀ (p l1 l2 : Fin n), (p.val < 16 ∨ 31 ≤ p.val) →
      l1.val < 16 → l2.val < 16 → l1.val / 8 = l2.val / 8 →
      R p l1 = true → R p l2 = true → l1 = l2)
    (hsub : ∀ x z : Fin n, (rowMask n mat1 x.val).testBit z.val = true → R x z = true)
    (hsym : ∀ x z : Fin n, (rowMask n mat1 x.val).testBit z.val = (rowMask n mat2 z.val).testBit x.val)
    (hforb : ∀ x z : Fin n, (rowMask n forb1 x.val).testBit z.val = true → R x z = false)
    {v : ℕ} (hdead : checkDeadSide n mat1 mat2 forb1 v = true) : False := by
  unfold checkDeadSide at hdead
  by_cases hvn : v < n
  · simp only [hvn, ↓reduceIte] at hdead
    by_cases hv_act : v < 16 ∨ 31 ≤ v
    · simp only [hv_act, ↓reduceIte, decide_eq_true_eq] at hdead
      let p : Fin n := ⟨v, hvn⟩
      let rv := rowMask n mat1 v
      let bad := rv ||| rowMask n forb1 v ||| distForb n mat1 mat2 v
      let cand := buildCand n mat2 bad (n - 15)
      let S := univ.filter (fun l : Fin n => R p l = true)
      let S_old := S.filter (fun l => rv.testBit l.val = true)
      let S_new := S.filter (fun l => rv.testBit l.val = false)
      have hS : S.card = 3 := h.rows p
      have hsplit : S_old.card + S_new.card = 3 := by
        have hpart := Finset.card_filter_add_card_filter_not (s := S) (fun l : Fin n => rv.testBit l.val = true)
        have hnot : S.filter (fun l => ¬ rv.testBit l.val = true) = S_new := by
          ext l; simp [S_new]
        rw [hnot, hS] at hpart
        exact hpart
      have hSold_eq : S_old = univ.filter (fun l : Fin n => rv.testBit l.val = true) := by
        ext l
        simp only [S_old, S, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
        exact hsub p l
      have hSold_le3 : S_old.card ≤ 3 := by omega
      have hdp : popLe3 rv = S_old.card := by
        rw [popLe3_eq_min (rowMask_lt n mat1 v), ← hSold_eq]
        omega
      have hSnew_act : ∀ l ∈ S_new, l.val < 16 ∨ 31 ≤ l.val := by
        intro l hl
        have hl' := mem_filter.mp hl
        have hRl : R p l = true := (mem_filter.mp hl'.1).2
        by_contra hmid
        have h16 : 16 ≤ l.val := by omega
        have h31 : l.val < 31 := by omega
        have hbit := hfull p l h16 h31 hRl
        rw [hl'.2] at hbit
        cases hbit
      have hSnew_cand : ∀ l ∈ S_new, cand.testBit l.val = true := by
        intro l hl
        have hl' := mem_filter.mp hl
        have hRl : R p l = true := (mem_filter.mp hl'.1).2
        have hno : rv.testBit l.val = false := hl'.2
        have hact := hSnew_act l hl
        have hforb_l : (rowMask n forb1 v).testBit l.val = false := by
          cases hf : (rowMask n forb1 v).testBit l.val
          · rfl
          · have := hforb p l hf; rw [hRl] at this; cases this
        have hdf_l : (distForb n mat1 mat2 v).testBit l.val = false := by
          cases hd : (distForb n mat1 mat2 v).testBit l.val
          · rfl
          · exact (distForb_sound h hsub hsym hRl hno hd).elim
        have hbad_l : bad.testBit l.val = false := by
          simp [bad, Nat.testBit_or, hno, hforb_l, hdf_l]
        have hdeg_l : popLe3 (rowMask n mat2 l.val) < 3 := by
          rw [popLe3_eq_min (rowMask_lt n mat2 l.val)]
          let T := univ.filter (fun x : Fin n => (rowMask n mat2 l.val).testBit x.val = true)
          have hTsub : T ⊆ (univ.filter (fun x : Fin n => R x l = true)).erase p := by
            intro x hx
            have hxb : (rowMask n mat1 x.val).testBit l.val = true :=
              (hsym x l).trans (mem_filter.mp hx).2
            have hxp : x ≠ p := by
              intro e; subst e; rw [hno] at hxb; cases hxb
            exact mem_erase.mpr ⟨hxp, mem_filter.mpr ⟨mem_univ _, hsub x l hxb⟩⟩
          have hTcard : T.card ≤ 2 := by
            have hle := Finset.card_le_card hTsub
            have hmem : p ∈ univ.filter (fun x : Fin n => R x l = true) :=
              mem_filter.mpr ⟨mem_univ _, hRl⟩
            rw [Finset.card_erase_of_mem hmem, h.cols l] at hle
            exact hle
          change min 3 T.card < 3
          omega
        rcases hact with hl16 | hl31
        · have hact_eq : actVert l.val = l.val := by simp [actVert, hl16]
          rw [← hact_eq]
          exact buildCand_testBit n mat2 bad (n - 15) l.val (by omega)
            (by simpa [hact_eq] using hbad_l) (by simpa [hact_eq] using hdeg_l)
        · have hact_eq : actVert (l.val - 15) = l.val := by
            unfold actVert; simp [show ¬ (l.val - 15 < 16) by omega]; omega
          rw [← hact_eq]
          exact buildCand_testBit n mat2 bad (n - 15) (l.val - 15) (by omega)
            (by simpa [hact_eq] using hbad_l) (by simpa [hact_eq] using hdeg_l)
      let S0 := S_new.filter (fun l => l.val < 8)
      let S1 := S_new.filter (fun l => 8 ≤ l.val ∧ l.val < 16)
      let SE := S_new.filter (fun l => 31 ≤ l.val)
      have hSnew_sub : S_new ⊆ S0 ∪ (S1 ∪ SE) := by
        intro l hl
        rcases hSnew_act l hl with hl16 | hl31
        · by_cases hl8 : l.val < 8
          · exact mem_union_left _ (mem_filter.mpr ⟨hl, hl8⟩)
          · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hl, by omega, hl16⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hl, hl31⟩))
      have hSnew_le : S_new.card ≤ S0.card + S1.card + SE.card := by
        calc S_new.card ≤ (S0 ∪ (S1 ∪ SE)).card := Finset.card_le_card hSnew_sub
          _ ≤ S0.card + (S1 ∪ SE).card := Finset.card_union_le _ _
          _ ≤ S0.card + (S1.card + SE.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ = S0.card + S1.card + SE.card := by omega
      have hS0 : S0.card ≤ if (cand &&& 255) = 0 then 0 else 1 := by
        have hle1 : S0.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
          have ha' := mem_filter.mp ha; have hb' := mem_filter.mp hb
          exact hhalf p a b hv_act (by omega) (by omega) (by omega)
            (mem_filter.mp (mem_filter.mp ha'.1).1).2 (mem_filter.mp (mem_filter.mp hb'.1).1).2
        by_cases hne : S0.Nonempty
        · obtain ⟨l, hl⟩ := hne
          have hl' := mem_filter.mp hl
          have hc := hSnew_cand l hl'.1
          have h255 : (255 : ℕ).testBit l.val = true := by
            have : (255 : ℕ) = 2 ^ 8 - 1 := by decide
            rw [this, Nat.testBit_two_pow_sub_one, decide_eq_true hl'.2]
          have hnz : (cand &&& 255) ≠ 0 := by
            intro hz
            have hb := congrArg (fun x => x.testBit l.val) hz
            rw [Nat.testBit_and, hc, h255, Nat.zero_testBit] at hb
            cases hb
          simp [hnz, hle1]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          exact Nat.zero_le _
      have hS1 : S1.card ≤ if (cand &&& 65280) = 0 then 0 else 1 := by
        have hle1 : S1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
          have ha' := mem_filter.mp ha; have hb' := mem_filter.mp hb
          exact hhalf p a b hv_act ha'.2.2 hb'.2.2 (by omega)
            (mem_filter.mp (mem_filter.mp ha'.1).1).2 (mem_filter.mp (mem_filter.mp hb'.1).1).2
        by_cases hne : S1.Nonempty
        · obtain ⟨l, hl⟩ := hne
          have hl' := mem_filter.mp hl
          have hc := hSnew_cand l hl'.1
          have h65280 : (65280 : ℕ).testBit l.val = true := by
            have h1 : (65280 : ℕ) = (2 ^ 8 - 1) <<< 8 := by decide
            rw [h1, Nat.testBit_shiftLeft, decide_eq_true (by omega : l.val ≥ 8), Bool.true_and,
              Nat.testBit_two_pow_sub_one, decide_eq_true (by omega : l.val - 8 < 8)]
          have hnz : (cand &&& 65280) ≠ 0 := by
            intro hz
            have hb := congrArg (fun x => x.testBit l.val) hz
            rw [Nat.testBit_and, hc, h65280, Nat.zero_testBit] at hb
            cases hb
          simp [hnz, hle1]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          exact Nat.zero_le _
      have hSE : SE.card ≤ popLe3 (cand >>> 31) := by
        have hcand_lt : cand < 2 ^ 35 :=
          lt_of_lt_of_le (buildCand_lt n mat2 bad (n - 15) le_rfl hn1)
            (Nat.pow_le_pow_right (by omega) hn2)
        have hshr_lt : cand >>> 31 < 2 ^ 4 := by
          rw [Nat.shiftRight_eq_div_pow]
          have : 2 ^ 35 = 2 ^ 4 * 2 ^ 31 := by decide
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 31)]
          omega
        rw [popLe3_eq_min hshr_lt]
        let f : Fin n → Fin 4 := fun l => ⟨min (l.val - 31) 3, by omega⟩
        have hinj : Set.InjOn f (SE : Set (Fin n)) := by
          intro a ha b hb eq
          have ha' := (mem_filter.mp ha).2
          have hb' := (mem_filter.mp hb).2
          have hv := congrArg Fin.val eq
          dsimp [f] at hv
          exact Fin.ext (by omega)
        let T3 := (univ : Finset (Fin 4)).filter (fun j => (cand >>> 31).testBit j.val = true)
        have hsub3 : SE.image f ⊆ T3 := by
          intro j hj
          obtain ⟨l, hl, rfl⟩ := mem_image.mp hj
          have hl' := mem_filter.mp hl
          have hbit := hSnew_cand l hl'.1
          have hfl : (f l).val = l.val - 31 := by dsimp [f]; omega
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [Nat.testBit_shiftRight, hfl, show 31 + (l.val - 31) = l.val by omega]
          exact hbit
        have hcard3 : SE.card ≤ T3.card := by
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card hsub3
        have hSEle3 : SE.card ≤ 3 :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega : S_new.card ≤ 3)
        change SE.card ≤ min 3 T3.card
        omega
      change popLe3 rv + (if (cand &&& 255) = 0 then 0 else 1) +
        (if (cand &&& 65280) = 0 then 0 else 1) + popLe3 (cand >>> 31) < 3 at hdead
      omega
    · simp [hv_act] at hdead
  · simp [hvn] at hdead

/- ### Section 6B: Binary-tree XOR involutions and `runCert` soundness -/

private lemma xor16_self_cancel (a b : Fin 16) : a.val ^^^ (a.val ^^^ b.val) = b.val := by
  revert a b; decide

private lemma xor16_block_lt (s : Fin 4) (a b : Fin 16) :
    a.val / (2 ^ (s.val + 1)) = b.val / (2 ^ (s.val + 1)) →
    a.val ^^^ b.val < 2 ^ (s.val + 1) := by
  revert s a b; decide

private lemma block_mem_bounds {d x l : ℕ} (hd : 0 < d) (hdiv : x / d = l / d) :
    (l / d) * d ≤ x ∧ x - (l / d) * d < d := by
  have h1 := Nat.div_add_mod x d
  have h2 := Nat.mod_lt x hd
  rw [hdiv, Nat.mul_comm] at h1
  omega

private def bxLP (s base m x : ℕ) : ℕ :=
  if 23 ≤ x ∧ x < 31 ∧ 2 ≤ s ∧ (x - 23) / (2 ^ (s - 1)) = base / (2 ^ s) then
    23 + ((x - 23) ^^^ (m / 2))
  else if 21 ≤ x ∧ x < 23 ∧ s = 4 then
    21 + ((x - 21) ^^^ (m / 8))
  else x

private def bxLL (s base m z : ℕ) : ℕ :=
  if z < 16 ∧ z / (2 ^ s) = base / (2 ^ s) then
    z ^^^ m
  else if 27 ≤ z ∧ z < 31 ∧ 3 ≤ s ∧ (z - 27) / (2 ^ (s - 2)) = base / (2 ^ s) then
    27 + ((z - 27) ^^^ (m / 4))
  else z

private lemma bxL_props (s : Fin 4) (k : Fin 16) :
    let sv := s.val + 1
    let base := (k.val / 2 ^ sv) * 2 ^ sv
    let m := k.val % 2 ^ sv
    (∀ x : Fin 31, bxLP sv base m x.val < 31 ∧ bxLP sv base m (bxLP sv base m x.val) = x.val) ∧
    (∀ z : Fin 31, bxLL sv base m z.val < 31 ∧ bxLL sv base m (bxLL sv base m z.val) = z.val) ∧
    (∀ x : Fin 16, bxLP sv base m x.val = x.val) ∧
    (∀ z : Fin 16,
      (z.val / 2 ^ sv = base / 2 ^ sv → bxLL sv base m z.val = z.val ^^^ m ∧
        bxLL sv base m z.val < 16 ∧ bxLL sv base m z.val / 2 ^ sv = base / 2 ^ sv) ∧
      (z.val / 2 ^ sv ≠ base / 2 ^ sv → bxLL sv base m z.val = z.val)) := by
  revert s k
  decide +kernel

private lemma bxL_treeEdge (s : Fin 4) (k : Fin 16) :
    let sv := s.val + 1
    let base := (k.val / 2 ^ sv) * 2 ^ sv
    let m := k.val % 2 ^ sv
    ∀ e ∈ treeEdgesList, treeEdge (bxLP sv base m e.1) (bxLL sv base m e.2) = true := by
  revert s k
  decide +kernel

private def bxPP (s base m x : ℕ) : ℕ :=
  if x < 16 ∧ x / (2 ^ s) = base / (2 ^ s) then
    x ^^^ m
  else if 16 ≤ x ∧ x < 20 ∧ 3 ≤ s ∧ (x - 16) / (2 ^ (s - 2)) = base / (2 ^ s) then
    16 + ((x - 16) ^^^ (m / 4))
  else x

private def bxPL (s base m z : ℕ) : ℕ :=
  if 16 ≤ z ∧ z < 24 ∧ 2 ≤ s ∧ (z - 16) / (2 ^ (s - 1)) = base / (2 ^ s) then
    16 + ((z - 16) ^^^ (m / 2))
  else if 24 ≤ z ∧ z < 26 ∧ s = 4 then
    24 + ((z - 24) ^^^ (m / 8))
  else z

private lemma bxP_props (s : Fin 4) (k : Fin 16) :
    let sv := s.val + 1
    let base := (k.val / 2 ^ sv) * 2 ^ sv
    let m := k.val % 2 ^ sv
    (∀ x : Fin 31, bxPP sv base m x.val < 31 ∧ bxPP sv base m (bxPP sv base m x.val) = x.val) ∧
    (∀ z : Fin 31, bxPL sv base m z.val < 31 ∧ bxPL sv base m (bxPL sv base m z.val) = z.val) ∧
    (∀ z : Fin 16, bxPL sv base m z.val = z.val) ∧
    (∀ x : Fin 16,
      (x.val / 2 ^ sv = base / 2 ^ sv → bxPP sv base m x.val = x.val ^^^ m ∧
        bxPP sv base m x.val < 16 ∧ bxPP sv base m x.val / 2 ^ sv = base / 2 ^ sv) ∧
      (x.val / 2 ^ sv ≠ base / 2 ^ sv → bxPP sv base m x.val = x.val)) := by
  revert s k
  decide +kernel

private lemma bxP_treeEdge (s : Fin 4) (k : Fin 16) :
    let sv := s.val + 1
    let base := (k.val / 2 ^ sv) * 2 ^ sv
    let m := k.val % 2 ^ sv
    ∀ e ∈ treeEdgesList, treeEdge (bxPP sv base m e.1) (bxPL sv base m e.2) = true := by
  revert s k
  decide +kernel


private structure StateInv (n : ℕ) (R : Fin n → Fin n → Bool)
    (adjP adjL forbP forbL : ℕ) : Prop where
  adj_sub : ∀ x z : Fin n, (rowMask n adjP x.val).testBit z.val = true → R x z = true
  adj_sym : ∀ x z : Fin n,
    (rowMask n adjP x.val).testBit z.val = (rowMask n adjL z.val).testBit x.val
  tree_sub : ∀ x z : Fin n, treeEdge x.val z.val = true →
    (rowMask n adjP x.val).testBit z.val = true
  forb_disj : ∀ x z : Fin n, (rowMask n forbP x.val).testBit z.val = true → R x z = false
  forb_sym : ∀ x z : Fin n,
    (rowMask n forbP x.val).testBit z.val = (rowMask n forbL z.val).testBit x.val
  forb_act : ∀ x z : Fin n, (rowMask n forbP x.val).testBit z.val = true →
    (x.val < 16 ∨ 31 ≤ x.val) ∧ (z.val < 16 ∨ 31 ≤ z.val)

private lemma stateInv_addEdge {n : ℕ} {R : Fin n → Fin n → Bool}
    {adjP adjL forbP forbL p l : ℕ} (hp : p < n) (hl : l < n)
    (hinv : StateInv n R adjP adjL forbP forbL) (hR : R ⟨p, hp⟩ ⟨l, hl⟩ = true) :
    StateInv n R (setBit2 n adjP p l) (setBit2 n adjL l p) forbP forbL where
  adj_sub x z hb := by
    rw [setBit2_rowMask hl z.isLt, Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with h1 | ⟨hx, hz⟩
    · exact hinv.adj_sub x z h1
    · have hxx : x = ⟨p, hp⟩ := Fin.ext hx
      have hzz : z = ⟨l, hl⟩ := Fin.ext hz
      subst hxx; subst hzz; exact hR
  adj_sym x z := by
    rw [setBit2_rowMask hl z.isLt, setBit2_rowMask hp x.isLt, hinv.adj_sym x z]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    tauto
  tree_sub x z ht := by
    rw [setBit2_rowMask hl z.isLt, hinv.tree_sub x z ht]
    rfl
  forb_disj := hinv.forb_disj
  forb_sym := hinv.forb_sym
  forb_act := hinv.forb_act

private lemma stateInv_addForb {n : ℕ} {R : Fin n → Fin n → Bool}
    {adjP adjL forbP forbL p l : ℕ} (hp : p < n) (hl : l < n)
    (hp_act : p < 16 ∨ 31 ≤ p) (hl_act : l < 16 ∨ 31 ≤ l)
    (hinv : StateInv n R adjP adjL forbP forbL) (hR : R ⟨p, hp⟩ ⟨l, hl⟩ = false) :
    StateInv n R adjP adjL (setBit2 n forbP p l) (setBit2 n forbL l p) where
  adj_sub := hinv.adj_sub
  adj_sym := hinv.adj_sym
  tree_sub := hinv.tree_sub
  forb_disj x z hb := by
    rw [setBit2_rowMask hl z.isLt, Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with h1 | ⟨hx, hz⟩
    · exact hinv.forb_disj x z h1
    · have hxx : x = ⟨p, hp⟩ := Fin.ext hx
      have hzz : z = ⟨l, hl⟩ := Fin.ext hz
      subst hxx; subst hzz; exact hR
  forb_sym x z := by
    rw [setBit2_rowMask hl z.isLt, setBit2_rowMask hp x.isLt, hinv.forb_sym x z]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    tauto
  forb_act x z hb := by
    rw [setBit2_rowMask hl z.isLt, Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with h1 | ⟨hx, hz⟩
    · exact hinv.forb_act x z h1
    · rw [hx, hz]; exact ⟨hp_act, hl_act⟩

private lemma checkBlockL_spec {n adjL forbL f0 base sz : ℕ}
    (h : checkBlockL n adjL forbL f0 base sz = true) :
    ∀ j < sz, rowMask n adjL (base + j) = (1 <<< (23 + (base + j) / 2)) ∧
      rowMask n forbL (base + j) = f0 := by
  induction sz with
  | zero => intro j hj; omega
  | succ sz ih =>
    unfold checkBlockL at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    intro j hj
    by_cases heq : j = sz
    · subst heq; exact h.1
    · exact ih h.2 j (by omega)

private lemma checkBlockP_spec {n adjP forbP f0 base sz : ℕ}
    (h : checkBlockP n adjP forbP f0 base sz = true) :
    ∀ j < sz, rowMask n adjP (base + j) = (1 <<< (16 + (base + j) / 2)) ∧
      rowMask n forbP (base + j) = f0 := by
  induction sz with
  | zero => intro j hj; omega
  | succ sz ih =>
    unfold checkBlockP at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    intro j hj
    by_cases heq : j = sz
    · subst heq; exact h.1
    · exact ih h.2 j (by omega)


private lemma addEdgeList_adj {n : ℕ} (es : List (ℕ × ℕ)) {aP aL : ℕ}
    {R : Fin n → Fin n → Bool}
    (hes : ∀ e ∈ es, ∃ (hp : e.1 < n) (hl : e.2 < n), R ⟨e.1, hp⟩ ⟨e.2, hl⟩ = true)
    (hsub : ∀ x z : Fin n, (rowMask n aP x.val).testBit z.val = true → R x z = true)
    (hsym : ∀ x z : Fin n, (rowMask n aP x.val).testBit z.val = (rowMask n aL z.val).testBit x.val) :
    (∀ x z : Fin n, (rowMask n (addEdgeList n es aP aL).1 x.val).testBit z.val = true → R x z = true) ∧
    (∀ x z : Fin n, (rowMask n (addEdgeList n es aP aL).1 x.val).testBit z.val =
      (rowMask n (addEdgeList n es aP aL).2 z.val).testBit x.val) ∧
    (∀ x z : Fin n, (rowMask n aP x.val).testBit z.val = true →
      (rowMask n (addEdgeList n es aP aL).1 x.val).testBit z.val = true) ∧
    (∀ e ∈ es, e.1 < n → e.2 < n →
      (rowMask n (addEdgeList n es aP aL).1 e.1).testBit e.2 = true) := by
  induction es generalizing aP aL with
  | nil =>
    exact ⟨hsub, hsym, fun _ _ h => h, fun _ h => by cases h⟩
  | cons e rest ih =>
    rcases e with ⟨p, l⟩
    obtain ⟨hp, hl, hRpl⟩ := hes (p, l) (by simp)
    have hsub' : ∀ x z : Fin n, (rowMask n (setBit2 n aP p l) x.val).testBit z.val = true → R x z = true := by
      intro x z hb
      rw [setBit2_rowMask hl z.isLt, Bool.or_eq_true, decide_eq_true_eq] at hb
      rcases hb with h1 | ⟨hx, hz⟩
      · exact hsub x z h1
      · have hxx : x = ⟨p, hp⟩ := Fin.ext hx
        have hzz : z = ⟨l, hl⟩ := Fin.ext hz
        subst hxx; subst hzz; exact hRpl
    have hsym' : ∀ x z : Fin n, (rowMask n (setBit2 n aP p l) x.val).testBit z.val =
        (rowMask n (setBit2 n aL l p) z.val).testBit x.val := by
      intro x z
      rw [setBit2_rowMask hl z.isLt, setBit2_rowMask hp x.isLt, hsym x z]
      congr 1; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; tauto
    obtain ⟨h1, h2, h3, h4⟩ := ih (fun e' he' => hes e' (by simp [he'])) hsub' hsym'
    refine ⟨h1, h2, fun x z hb => h3 x z (by rw [setBit2_rowMask hl z.isLt, hb]; rfl), ?_⟩
    intro e' he' hp' hl'
    rcases List.mem_cons.mp he' with rfl | hmem
    · exact h3 ⟨p, hp'⟩ ⟨l, hl'⟩ (by rw [setBit2_rowMask hl' hl']; simp)
    · exact h4 e' hmem hp' hl'

private lemma addEdgeList_forb {n : ℕ} (es : List (ℕ × ℕ)) {fP fL : ℕ}
    {R : Fin n → Fin n → Bool}
    (hes : ∀ e ∈ es, ∃ (hp : e.1 < n) (hl : e.2 < n),
      (e.1 < 16 ∨ 31 ≤ e.1) ∧ (e.2 < 16 ∨ 31 ≤ e.2) ∧ R ⟨e.1, hp⟩ ⟨e.2, hl⟩ = false)
    (hdisj : ∀ x z : Fin n, (rowMask n fP x.val).testBit z.val = true → R x z = false)
    (hsym : ∀ x z : Fin n, (rowMask n fP x.val).testBit z.val = (rowMask n fL z.val).testBit x.val)
    (hact : ∀ x z : Fin n, (rowMask n fP x.val).testBit z.val = true →
      (x.val < 16 ∨ 31 ≤ x.val) ∧ (z.val < 16 ∨ 31 ≤ z.val)) :
    (∀ x z : Fin n, (rowMask n (addEdgeList n es fP fL).1 x.val).testBit z.val = true → R x z = false) ∧
    (∀ x z : Fin n, (rowMask n (addEdgeList n es fP fL).1 x.val).testBit z.val =
      (rowMask n (addEdgeList n es fP fL).2 z.val).testBit x.val) ∧
    (∀ x z : Fin n, (rowMask n (addEdgeList n es fP fL).1 x.val).testBit z.val = true →
      (x.val < 16 ∨ 31 ≤ x.val) ∧ (z.val < 16 ∨ 31 ≤ z.val)) := by
  induction es generalizing fP fL with
  | nil => exact ⟨hdisj, hsym, hact⟩
  | cons e rest ih =>
    rcases e with ⟨p, l⟩
    obtain ⟨hp, hl, hpa, hla, hRpl⟩ := hes (p, l) (by simp)
    refine ih (fun e' he' => hes e' (by simp [he'])) ?_ ?_ ?_
    · intro x z hb
      rw [setBit2_rowMask hl z.isLt, Bool.or_eq_true, decide_eq_true_eq] at hb
      rcases hb with h1 | ⟨hx, hz⟩
      · exact hdisj x z h1
      · have hxx : x = ⟨p, hp⟩ := Fin.ext hx
        have hzz : z = ⟨l, hl⟩ := Fin.ext hz
        subst hxx; subst hzz; exact hRpl
    · intro x z
      rw [setBit2_rowMask hl z.isLt, setBit2_rowMask hp x.isLt, hsym x z]
      congr 1; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; tauto
    · intro x z hb
      rw [setBit2_rowMask hl z.isLt, Bool.or_eq_true, decide_eq_true_eq] at hb
      rcases hb with h1 | ⟨hx, hz⟩
      · exact hact x z h1
      · rw [hx, hz]; exact ⟨hpa, hla⟩

private lemma treeIndices {p l : ℕ} (he : treeEdge p l = true) : p < 31 ∧ l < 31 := by
  unfold treeEdge at he
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  omega

private lemma mkStateInv {n : ℕ} (hn : 32 ≤ n)
    {R : Fin n → Fin n → Bool} (ht : HasTree n R)
    (extraEdges extraForbs : List (ℕ × ℕ))
    (he : ∀ e ∈ extraEdges, ∃ (hp : e.1 < n) (hl : e.2 < n), R ⟨e.1, hp⟩ ⟨e.2, hl⟩ = true)
    (hf : ∀ e ∈ extraForbs, ∃ (hp : e.1 < n) (hl : e.2 < n),
      (e.1 < 16 ∨ 31 ≤ e.1) ∧ (e.2 < 16 ∨ 31 ≤ e.2) ∧ R ⟨e.1, hp⟩ ⟨e.2, hl⟩ = false) :
    let a := addEdgeList n (treeEdgesList ++ extraEdges) 0 0
    let f := addEdgeList n extraForbs 0 0
    StateInv n R a.1 a.2 f.1 f.2 := by
  have hall_e : ∀ e ∈ treeEdgesList ++ extraEdges,
      ∃ (hp : e.1 < n) (hl : e.2 < n), R ⟨e.1, hp⟩ ⟨e.2, hl⟩ = true := by
    intro e hmem
    rcases List.mem_append.mp hmem with hm | hm
    · have hb : e.1 < 31 ∧ e.2 < 31 ∧ treeEdge e.1 e.2 = true := by
        have : ∀ x ∈ treeEdgesList, x.1 < 31 ∧ x.2 < 31 ∧ treeEdge x.1 x.2 = true := by decide
        exact this e hm
      exact ⟨by omega, by omega, ht ⟨e.1, by omega⟩ ⟨e.2, by omega⟩ hb.2.2⟩
    · exact he e hm
  have hzero_row : ∀ x z : Fin n, (rowMask n 0 x.val).testBit z.val = false := by
    intro x z; rw [rowMask_testBit n 0 x.val z.val z.isLt, Nat.zero_testBit]
  obtain ⟨ha1, ha2, _, ha4⟩ := addEdgeList_adj (treeEdgesList ++ extraEdges) hall_e
    (fun x z hb => by rw [hzero_row] at hb; cases hb)
    (fun x z => by rw [hzero_row, hzero_row])
  obtain ⟨hf1, hf2, hf3⟩ := addEdgeList_forb extraForbs hf
    (fun x z hb => by rw [hzero_row] at hb; cases hb)
    (fun x z => by rw [hzero_row, hzero_row])
    (fun x z hb => by rw [hzero_row] at hb; cases hb)
  refine ⟨ha1, ha2, ?_, hf1, hf2, hf3⟩
  intro x z hte
  obtain ⟨hx31, hz31⟩ := treeIndices hte
  have hmem : (x.val, z.val) ∈ treeEdgesList := (treeEdgesList_iff ⟨x.val, hx31⟩ ⟨z.val, hz31⟩).mpr hte
  exact ha4 (x.val, z.val) (List.mem_append_left _ hmem) x.isLt z.isLt

/-- A branch refuting every counterexample at the representative also refutes
the whole binary-tree orbit. The invariant is transported under relabeling;
it may include the assertion that no listed cage model embeds. -/
private theorem orbit_forbidden {n : ℕ} (hn1 : 32 ≤ n)
    {bad : (Fin n → Fin n → Bool) → Prop}
    (stable : ∀ (σ τ : Equiv.Perm (Fin n)) R, bad R → bad (fun x l => R (σ x) (τ l)))
    {p l sym adjP adjL forbP forbL : ℕ} (hp_lt : p < n) (hl_lt : l < n)
    (hp_act : p < 16 ∨ 31 ≤ p) (hl_act : l < 16 ∨ 31 ≤ l) (hsym_le : sym ≤ 8)
    (hsym_ok : checkSym n adjP adjL forbP forbL p l sym = true)
    {R : Fin n → Fin n → Bool} (hR : ValidInc n R) (ht : HasTree n R)
    (hinv : StateInv n R adjP adjL forbP forbL) (hb : bad R)
    (hno_pl : ∀ R', ValidInc n R' → HasTree n R' →
      StateInv n R' adjP adjL forbP forbL → bad R' → R' ⟨p,hp_lt⟩ ⟨l,hl_lt⟩ = false) :
    StateInv n R adjP adjL
      (applyForbOrbit n forbP forbL p l sym).1 (applyForbOrbit n forbP forbL p l sym).2 := by
  unfold applyForbOrbit
  by_cases hs0 : sym = 0
  · simp only [hs0, ↓reduceIte]
    exact stateInv_addForb hp_lt hl_lt hp_act hl_act hinv (hno_pl R hR ht hinv hb)
  · simp only [hs0, ↓reduceIte]
    by_cases hs4 : sym ≤ 4
    · simp only [hs4, ↓reduceIte]
      unfold checkSym at hsym_ok
      simp only [hs0, hs4, ↓reduceIte] at hsym_ok
      have hl16 : l < 16 := by
        by_contra hge; simp [hge] at hsym_ok
      simp only [hl16, ↓reduceIte] at hsym_ok
      have hblk := checkBlockL_spec hsym_ok
      set sz := 1 <<< sym
      set base := (l >>> sym) <<< sym
      have hsz_eq : sz = 2 ^ sym := by dsimp [sz]; rw [Nat.shiftLeft_eq, one_mul]
      have hbase_eq : base = (l / 2 ^ sym) * 2 ^ sym := by
        dsimp [base]; rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      have hbase_div : base / 2 ^ sym = l / 2 ^ sym := by
        rw [hbase_eq, Nat.mul_div_cancel _ (Nat.two_pow_pos sym)]
      have hbase_le : base + sz ≤ 16 := by
        rw [hsz_eq, hbase_eq]
        rcases show sym = 1 ∨ sym = 2 ∨ sym = 3 ∨ sym = 4 by omega with
          hs | hs | hs | hs <;> rw [hs] <;> omega
      have hR_orbit : ∀ (j : ℕ) (hj : j < sz),
          R ⟨p, hp_lt⟩ ⟨base + j, lt_of_lt_of_le (Nat.add_lt_add_left hj base) (hbase_le.trans (by omega))⟩ = false := by
        intro j hj
        have hu16 : base + j < 16 := lt_of_lt_of_le (Nat.add_lt_add_left hj base) hbase_le
        have hsame_div : l / 2 ^ sym = (base + j) / 2 ^ sym := by
          have hj0 : j / 2 ^ sym = 0 := Nat.div_eq_of_lt (hsz_eq ▸ hj)
          rw [hbase_eq, Nat.mul_comm (l / 2 ^ sym),
            Nat.mul_add_div (Nat.two_pow_pos sym), hj0, Nat.add_zero]
        let sf : Fin 4 := ⟨sym - 1, by omega⟩
        have hsv : sf.val + 1 = sym := by dsimp [sf]; omega
        let m := l ^^^ (base + j)
        have hm_lt : m < 2 ^ sym := by
          have := xor16_block_lt sf ⟨l, hl16⟩ ⟨base + j, hu16⟩
            (by simpa [hsv] using hsame_div)
          simpa [hsv, m] using this
        have hkm_lt : base + m < 16 := by rw [hsz_eq] at hbase_le; omega
        let kf : Fin 16 := ⟨base + m, hkm_lt⟩
        have hk_div : kf.val / 2 ^ sym = l / 2 ^ sym := by
          dsimp [kf]
          rw [hbase_eq, Nat.mul_comm (l / 2 ^ sym),
            Nat.mul_add_div (Nat.two_pow_pos sym),
            Nat.div_eq_of_lt hm_lt, Nat.add_zero]
        have hk_base : (kf.val / 2 ^ (sf.val + 1)) * 2 ^ (sf.val + 1) = base := by
          rw [hsv, hk_div, hbase_eq]
        have hk_m : kf.val % 2 ^ (sf.val + 1) = m := by
          rw [hsv]; dsimp [kf]
          rw [hbase_eq, Nat.mul_comm (l / 2 ^ sym), Nat.mul_add_mod,
            Nat.mod_eq_of_lt hm_lt]
        have hprops := bxL_props sf kf
        have hte_eq := bxL_treeEdge sf kf
        dsimp only at hprops hte_eq
        rw [hk_base, hk_m, hsv] at hprops hte_eq
        let gPf : Fin n → Fin n := fun a =>
          if ha : a.val < 31 then
            ⟨bxLP sym base m a.val, by have h1 : bxLP sym base m a.val < 31 := (hprops.1 ⟨a.val, ha⟩).1; omega⟩
          else a
        let gLf : Fin n → Fin n := fun b =>
          if hb : b.val < 31 then
            ⟨bxLL sym base m b.val, by have h1 : bxLL sym base m b.val < 31 := (hprops.2.1 ⟨b.val, hb⟩).1; omega⟩
          else b
        have hgP_inv : ∀ a : Fin n, gPf (gPf a) = a := by
          intro a; apply Fin.ext; dsimp [gPf]
          by_cases ha : a.val < 31
          · have hlt := (hprops.1 ⟨a.val, ha⟩).1
            simp only [ha, ↓reduceDIte, hlt]
            exact (hprops.1 ⟨a.val, ha⟩).2
          · simp [ha]
        have hgL_inv : ∀ b : Fin n, gLf (gLf b) = b := by
          intro b; apply Fin.ext; dsimp [gLf]
          by_cases hb : b.val < 31
          · have hlt := (hprops.2.1 ⟨b.val, hb⟩).1
            simp only [hb, ↓reduceDIte, hlt]
            exact (hprops.2.1 ⟨b.val, hb⟩).2
          · simp [hb]
        let gP : Equiv.Perm (Fin n) := ⟨gPf, gPf, hgP_inv, hgP_inv⟩
        let gL : Equiv.Perm (Fin n) := ⟨gLf, gLf, hgL_inv, hgL_inv⟩
        let R' := fun a b => R (gP a) (gL b)
        have hR' : ValidInc n R' := hR.perm gP gL
        have hgP_act : ∀ a : Fin n, (a.val < 16 ∨ 31 ≤ a.val) → gP a = a := by
          intro a ha; apply Fin.ext; dsimp [gP, gPf]
          rcases ha with ha16 | ha31
          · simp only [show a.val < 31 by omega, ↓reduceDIte]
            exact hprops.2.2.1 ⟨a.val, ha16⟩
          · simp [show ¬ (a.val < 31) by omega]
        have ht' : HasTree n R' := by
          intro a b htab
          obtain ⟨ha31, hb31⟩ := treeIndices htab
          have hmem := (treeEdgesList_iff ⟨a.val, ha31⟩ ⟨b.val, hb31⟩).mpr htab
          apply ht (gP a) (gL b)
          dsimp [gP, gL, gPf, gLf]
          simp only [ha31, hb31, ↓reduceDIte]
          exact hte_eq (a.val, b.val) hmem
        have hinv' : StateInv n R' adjP adjL forbP forbL := by
          refine ⟨?_, hinv.adj_sym, hinv.tree_sub, ?_, hinv.forb_sym, hinv.forb_act⟩
          · intro a b hab
            by_cases hb_int : 16 ≤ b.val ∧ b.val < 31
            · exact ht' a b (internal_line_full hn1 hR ht hb_int.1 hb_int.2 (hinv.adj_sub a b hab))
            · by_cases ha_int : 16 ≤ a.val ∧ a.val < 31
              · exact ht' a b (internal_point_full hn1 hR ht ha_int.1 ha_int.2 (hinv.adj_sub a b hab))
              · by_cases hb_blk : b.val < 16 ∧ b.val / 2 ^ sym = l / 2 ^ sym
                · have ⟨hlo, hhi⟩ := block_mem_bounds (Nat.two_pow_pos sym) hb_blk.2
                  have hbj : b.val - base < sz := by rw [hsz_eq, hbase_eq]; exact hhi
                  have hbe : base + (b.val - base) = b.val := by rw [hbase_eq]; omega
                  have hrow := (hblk (b.val - base) hbj).1
                  rw [hbe] at hrow
                  have hbit : (rowMask n adjL b.val).testBit a.val = true :=
                    (hinv.adj_sym a b).symm.trans hab
                  rw [hrow, singleBit, beq_iff_eq] at hbit
                  exact ht' a b (by unfold treeEdge; simp [hb_blk.1, hbit.symm])
                · have hga : gP a = a := hgP_act a (by omega)
                  have hgb : gL b = b := by
                    apply Fin.ext; dsimp [gL, gLf]
                    by_cases hb31 : b.val < 31
                    · simp only [hb31, ↓reduceDIte]
                      have hb16 : b.val < 16 := by omega
                      have hndiv : b.val / 2 ^ sym ≠ base / 2 ^ sym := by
                        rw [hbase_div]; exact fun hd => hb_blk ⟨hb16, hd⟩
                      exact (hprops.2.2.2 ⟨b.val, hb16⟩).2 hndiv
                    · simp [hb31]
                  dsimp [R']; rw [hga, hgb]; exact hinv.adj_sub a b hab
          · intro a b hab
            have hact_ab := hinv.forb_act a b hab
            have hga : gP a = a := hgP_act a hact_ab.1
            dsimp [R']; rw [hga]
            by_cases hb_blk : b.val < 16 ∧ b.val / 2 ^ sym = l / 2 ^ sym
            · have hb_bdiv : b.val / 2 ^ sym = base / 2 ^ sym := hb_blk.2.trans hbase_div.symm
              have h1 := (hprops.2.2.2 ⟨b.val, hb_blk.1⟩).1 hb_bdiv
              have hgb_val : (gL b).val = bxLL sym base m b.val := by
                dsimp [gL, gLf]; simp [show b.val < 31 by omega]
              have ⟨hlo1, hhi1⟩ := block_mem_bounds (Nat.two_pow_pos sym) hb_blk.2
              have hgb_div : (gL b).val / 2 ^ sym = l / 2 ^ sym := by
                rw [hgb_val, h1.2.2, hbase_div]
              have ⟨hlo2, hhi2⟩ := block_mem_bounds (Nat.two_pow_pos sym) hgb_div
              have hf1 := (hblk (b.val - base) (by rw [hsz_eq, hbase_eq]; exact hhi1)).2
              have hf2 := (hblk ((gL b).val - base) (by rw [hsz_eq, hbase_eq]; exact hhi2)).2
              rw [show base + (b.val - base) = b.val by rw [hbase_eq]; omega] at hf1
              rw [show base + ((gL b).val - base) = (gL b).val by rw [hbase_eq]; omega] at hf2
              have hflb : (rowMask n forbL b.val).testBit a.val = true :=
                (hinv.forb_sym a b).symm.trans hab
              rw [hf1, ← hf2] at hflb
              exact hinv.forb_disj a (gL b) ((hinv.forb_sym a (gL b)).trans hflb)
            · have hgb : gL b = b := by
                apply Fin.ext; dsimp [gL, gLf]
                by_cases hb31 : b.val < 31
                · simp only [hb31, ↓reduceDIte]
                  have hb16 : b.val < 16 := by rcases hact_ab.2 with h' | h' <;> omega
                  have hndiv : b.val / 2 ^ sym ≠ base / 2 ^ sym := by
                    rw [hbase_div]; exact fun hd => hb_blk ⟨hb16, hd⟩
                  exact (hprops.2.2.2 ⟨b.val, hb16⟩).2 hndiv
                · simp [hb31]
              rw [hgb]; exact hinv.forb_disj a b hab
        have hres := hno_pl R' hR' ht' hinv' (stable gP gL R hb)
        have hgp_fix : gP ⟨p, hp_lt⟩ = ⟨p, hp_lt⟩ := hgP_act _ hp_act
        have hgl_map : gL ⟨l, hl_lt⟩ = ⟨base + j, by omega⟩ := by
          apply Fin.ext; dsimp [gL, gLf]
          simp only [show l < 31 by omega, ↓reduceDIte]
          have h1 := ((hprops.2.2.2 ⟨l, hl16⟩).1 hbase_div.symm).1
          rw [h1]
          exact xor16_self_cancel ⟨l, hl16⟩ ⟨base + j, hu16⟩
        dsimp [R'] at hres
        rw [hgp_fix, hgl_map] at hres
        exact hres
      have hfold : ∀ k ≤ sz, ∀ fP fL,
          StateInv n R adjP adjL fP fL →
          StateInv n R adjP adjL (forbBlockL n p base k fP fL).1
            (forbBlockL n p base k fP fL).2 := by
        intro k hk
        induction k with
        | zero => intro fP fL hi; exact hi
        | succ k ihk =>
          intro fP fL hi
          unfold forbBlockL
          exact ihk (by omega) _ _
            (stateInv_addForb hp_lt (by omega) hp_act (Or.inl (by omega))
              hi (hR_orbit k (by omega)))
      exact hfold sz le_rfl forbP forbL hinv
    · -- Symmetric case: 5 ≤ sym ≤ 8 (block on A-side)
      simp only [hs4, ↓reduceIte]
      unfold checkSym at hsym_ok
      simp only [hs0, hs4, hsym_le, ↓reduceIte] at hsym_ok
      set s := sym - 4
      have hp16 : p < 16 := by
        by_contra hge; simp [hge] at hsym_ok
      simp only [hp16, ↓reduceIte] at hsym_ok
      have hblk := checkBlockP_spec hsym_ok
      set sz := 1 <<< s
      set base := (p >>> s) <<< s
      have hsz_eq : sz = 2 ^ s := by dsimp [sz]; rw [Nat.shiftLeft_eq, one_mul]
      have hbase_eq : base = (p / 2 ^ s) * 2 ^ s := by
        dsimp [base]; rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      have hbase_div : base / 2 ^ s = p / 2 ^ s := by
        rw [hbase_eq, Nat.mul_div_cancel _ (Nat.two_pow_pos s)]
      have hbase_le : base + sz ≤ 16 := by
        rw [hsz_eq, hbase_eq]
        rcases show s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 by omega with
          hs | hs | hs | hs <;> rw [hs] <;> omega
      have hR_orbit : ∀ (j : ℕ) (hj : j < sz),
          R ⟨base + j, lt_of_lt_of_le (Nat.add_lt_add_left hj base) (hbase_le.trans (by omega))⟩ ⟨l, hl_lt⟩ = false := by
        intro j hj
        have hu16 : base + j < 16 := lt_of_lt_of_le (Nat.add_lt_add_left hj base) hbase_le
        have hsame_div : p / 2 ^ s = (base + j) / 2 ^ s := by
          have hj0 : j / 2 ^ s = 0 := Nat.div_eq_of_lt (hsz_eq ▸ hj)
          rw [hbase_eq, Nat.mul_comm (p / 2 ^ s),
            Nat.mul_add_div (Nat.two_pow_pos s), hj0, Nat.add_zero]
        let sf : Fin 4 := ⟨s - 1, by omega⟩
        have hsv : sf.val + 1 = s := by dsimp [sf]; omega
        let m := p ^^^ (base + j)
        have hm_lt : m < 2 ^ s := by
          have := xor16_block_lt sf ⟨p, hp16⟩ ⟨base + j, hu16⟩
            (by simpa [hsv] using hsame_div)
          simpa [hsv, m] using this
        have hkm_lt : base + m < 16 := by rw [hsz_eq] at hbase_le; omega
        let kf : Fin 16 := ⟨base + m, hkm_lt⟩
        have hk_div : kf.val / 2 ^ s = p / 2 ^ s := by
          dsimp [kf]
          rw [hbase_eq, Nat.mul_comm (p / 2 ^ s),
            Nat.mul_add_div (Nat.two_pow_pos s),
            Nat.div_eq_of_lt hm_lt, Nat.add_zero]
        have hk_base : (kf.val / 2 ^ (sf.val + 1)) * 2 ^ (sf.val + 1) = base := by
          rw [hsv, hk_div, hbase_eq]
        have hk_m : kf.val % 2 ^ (sf.val + 1) = m := by
          rw [hsv]; dsimp [kf]
          rw [hbase_eq, Nat.mul_comm (p / 2 ^ s), Nat.mul_add_mod,
            Nat.mod_eq_of_lt hm_lt]
        have hprops := bxP_props sf kf
        have hte_eq := bxP_treeEdge sf kf
        dsimp only at hprops hte_eq
        rw [hk_base, hk_m, hsv] at hprops hte_eq
        let gPf : Fin n → Fin n := fun a =>
          if ha : a.val < 31 then
            ⟨bxPP s base m a.val, by have h1 : bxPP s base m a.val < 31 := (hprops.1 ⟨a.val, ha⟩).1; omega⟩
          else a
        let gLf : Fin n → Fin n := fun b =>
          if hb : b.val < 31 then
            ⟨bxPL s base m b.val, by have h1 : bxPL s base m b.val < 31 := (hprops.2.1 ⟨b.val, hb⟩).1; omega⟩
          else b
        have hgP_inv : ∀ a : Fin n, gPf (gPf a) = a := by
          intro a; apply Fin.ext; dsimp [gPf]
          by_cases ha : a.val < 31
          · have hlt := (hprops.1 ⟨a.val, ha⟩).1
            simp only [ha, ↓reduceDIte, hlt]
            exact (hprops.1 ⟨a.val, ha⟩).2
          · simp [ha]
        have hgL_inv : ∀ b : Fin n, gLf (gLf b) = b := by
          intro b; apply Fin.ext; dsimp [gLf]
          by_cases hb : b.val < 31
          · have hlt := (hprops.2.1 ⟨b.val, hb⟩).1
            simp only [hb, ↓reduceDIte, hlt]
            exact (hprops.2.1 ⟨b.val, hb⟩).2
          · simp [hb]
        let gP : Equiv.Perm (Fin n) := ⟨gPf, gPf, hgP_inv, hgP_inv⟩
        let gL : Equiv.Perm (Fin n) := ⟨gLf, gLf, hgL_inv, hgL_inv⟩
        let R' := fun a b => R (gP a) (gL b)
        have hR' : ValidInc n R' := hR.perm gP gL
        have hgL_act : ∀ b : Fin n, (b.val < 16 ∨ 31 ≤ b.val) → gL b = b := by
          intro b hb; apply Fin.ext; dsimp [gL, gLf]
          rcases hb with hb16 | hb31
          · simp only [show b.val < 31 by omega, ↓reduceDIte]
            exact hprops.2.2.1 ⟨b.val, hb16⟩
          · simp [show ¬ (b.val < 31) by omega]
        have ht' : HasTree n R' := by
          intro a b htab
          obtain ⟨ha31, hb31⟩ := treeIndices htab
          have hmem := (treeEdgesList_iff ⟨a.val, ha31⟩ ⟨b.val, hb31⟩).mpr htab
          apply ht (gP a) (gL b)
          dsimp [gP, gL, gPf, gLf]
          simp only [ha31, hb31, ↓reduceDIte]
          exact hte_eq (a.val, b.val) hmem
        have hinv' : StateInv n R' adjP adjL forbP forbL := by
          refine ⟨?_, hinv.adj_sym, hinv.tree_sub, ?_, hinv.forb_sym, hinv.forb_act⟩
          · intro a b hab
            by_cases hb_int : 16 ≤ b.val ∧ b.val < 31
            · exact ht' a b (internal_line_full hn1 hR ht hb_int.1 hb_int.2 (hinv.adj_sub a b hab))
            · by_cases ha_int : 16 ≤ a.val ∧ a.val < 31
              · exact ht' a b (internal_point_full hn1 hR ht ha_int.1 ha_int.2 (hinv.adj_sub a b hab))
              · by_cases ha_blk : a.val < 16 ∧ a.val / 2 ^ s = p / 2 ^ s
                · have ⟨hlo, hhi⟩ := block_mem_bounds (Nat.two_pow_pos s) ha_blk.2
                  have haj : a.val - base < sz := by rw [hsz_eq, hbase_eq]; exact hhi
                  have hae : base + (a.val - base) = a.val := by rw [hbase_eq]; omega
                  have hrow := (hblk (a.val - base) haj).1
                  rw [hae] at hrow
                  have hbit := hab
                  rw [hrow, singleBit, beq_iff_eq] at hbit
                  exact ht' a b (by unfold treeEdge; simp [ha_blk.1, hbit.symm])
                · have hgb : gL b = b := hgL_act b (by omega)
                  have hga : gP a = a := by
                    apply Fin.ext; dsimp [gP, gPf]
                    by_cases ha31 : a.val < 31
                    · simp only [ha31, ↓reduceDIte]
                      have ha16 : a.val < 16 := by omega
                      have hndiv : a.val / 2 ^ s ≠ base / 2 ^ s := by
                        rw [hbase_div]; exact fun hd => ha_blk ⟨ha16, hd⟩
                      exact (hprops.2.2.2 ⟨a.val, ha16⟩).2 hndiv
                    · simp [ha31]
                  dsimp [R']; rw [hga, hgb]; exact hinv.adj_sub a b hab
          · intro a b hab
            have hact_ab := hinv.forb_act a b hab
            have hgb : gL b = b := hgL_act b hact_ab.2
            dsimp [R']; rw [hgb]
            by_cases ha_blk : a.val < 16 ∧ a.val / 2 ^ s = p / 2 ^ s
            · have ha_bdiv : a.val / 2 ^ s = base / 2 ^ s := ha_blk.2.trans hbase_div.symm
              have h1 := (hprops.2.2.2 ⟨a.val, ha_blk.1⟩).1 ha_bdiv
              have hga_val : (gP a).val = bxPP s base m a.val := by
                dsimp [gP, gPf]; simp [show a.val < 31 by omega]
              have ⟨hlo1, hhi1⟩ := block_mem_bounds (Nat.two_pow_pos s) ha_blk.2
              have hga_div : (gP a).val / 2 ^ s = p / 2 ^ s := by
                rw [hga_val, h1.2.2, hbase_div]
              have ⟨hlo2, hhi2⟩ := block_mem_bounds (Nat.two_pow_pos s) hga_div
              have hf1 := (hblk (a.val - base) (by rw [hsz_eq, hbase_eq]; exact hhi1)).2
              have hf2 := (hblk ((gP a).val - base) (by rw [hsz_eq, hbase_eq]; exact hhi2)).2
              rw [show base + (a.val - base) = a.val by rw [hbase_eq]; omega] at hf1
              rw [show base + ((gP a).val - base) = (gP a).val by rw [hbase_eq]; omega] at hf2
              have hfpb : (rowMask n forbP a.val).testBit b.val = true := hab
              rw [hf1, ← hf2] at hfpb
              exact hinv.forb_disj (gP a) b hfpb
            · have hga : gP a = a := by
                apply Fin.ext; dsimp [gP, gPf]
                by_cases ha31 : a.val < 31
                · simp only [ha31, ↓reduceDIte]
                  have ha16 : a.val < 16 := by rcases hact_ab.1 with h' | h' <;> omega
                  have hndiv : a.val / 2 ^ s ≠ base / 2 ^ s := by
                    rw [hbase_div]; exact fun hd => ha_blk ⟨ha16, hd⟩
                  exact (hprops.2.2.2 ⟨a.val, ha16⟩).2 hndiv
                · simp [ha31]
              rw [hga]; exact hinv.forb_disj a b hab
        have hres := hno_pl R' hR' ht' hinv' (stable gP gL R hb)
        have hgl_fix : gL ⟨l, hl_lt⟩ = ⟨l, hl_lt⟩ := hgL_act _ hl_act
        have hgp_map : gP ⟨p, hp_lt⟩ = ⟨base + j, by omega⟩ := by
          apply Fin.ext; dsimp [gP, gPf]
          simp only [show p < 31 by omega, ↓reduceDIte]
          have h1 := ((hprops.2.2.2 ⟨p, hp16⟩).1 hbase_div.symm).1
          rw [h1]
          exact xor16_self_cancel ⟨p, hp16⟩ ⟨base + j, hu16⟩
        dsimp [R'] at hres
        rw [hgp_map, hgl_fix] at hres
        exact hres
      have hfold : ∀ k ≤ sz, ∀ fP fL,
          StateInv n R adjP adjL fP fL →
          StateInv n R adjP adjL (forbBlockP n l base k fP fL).1
            (forbBlockP n l base k fP fL).2 := by
        intro k hk
        induction k with
        | zero => intro fP fL hi; exact hi
        | succ k ihk =>
          intro fP fL hi
          unfold forbBlockP
          exact ihk (by omega) _ _
            (stateInv_addForb (by omega) hl_lt (Or.inl (by omega)) hl_act
              hi (hR_orbit k (by omega)))
      exact hfold sz le_rfl forbP forbL hinv

abbrev Lab := Fin 35
abbrev Models := Fin 3 → Vector Lab 35

structure ModelWitness where
  model : Fin 3
  flip : Bool
  p : Lab → Lab
  invP : Lab → Lab
  l : Lab → Lab
  invL : Lab → Lab

inductive Cert where
  | deadPoint (x : Lab)
  | deadLine (x : Lab)
  | split (p l : Lab) (yes no : Cert)
  | symSplit (p l : Lab) (s : Fin 9) (yes no : Cert)
  | model (w : ModelWitness)

def known (adj : ℕ) (x z : Lab) : Bool := (rowMask 35 adj x.val).testBit z.val

def check (b c : Models) : Cert → ℕ → ℕ → ℕ → ℕ → Bool
  | .deadPoint x, ap, al, fp, _ => checkDeadSide 35 ap al fp x.val
  | .deadLine x, ap, al, _, fl => checkDeadSide 35 al ap fl x.val
  | .model w, ap, _, _, _ =>
      decide (CageWitness.Checks b c (known ap) w.model w.flip w.p w.invP w.l w.invL)
  | .split p l yes no, ap, al, fp, fl =>
      decide ((p.val < 16 ∨ 31 ≤ p.val) ∧ (l.val < 16 ∨ 31 ≤ l.val)) &&
      check b c yes (setBit2 35 ap p l) (setBit2 35 al l p) fp fl &&
      check b c no ap al (setBit2 35 fp p l) (setBit2 35 fl l p)
  | .symSplit p l s yes no, ap, al, fp, fl =>
      let f := applyForbOrbit 35 fp fl p l s
      decide ((p.val < 16 ∨ 31 ≤ p.val) ∧ (l.val < 16 ∨ 31 ≤ l.val)) &&
      checkSym 35 ap al fp fl p l s &&
      check b c yes (setBit2 35 ap p l) (setBit2 35 al l p) fp fl &&
      check b c no ap al f.1 f.2

theorem supports_mono {b c : Models} {S R : Lab → Lab → Bool}
    (sub : ∀ x l, S x l = true → R x l = true) (h : Supports b c S) : Supports b c R := by
  obtain ⟨t, flip, p, l, hs⟩ := h
  refine ⟨t, flip, p, l, ?_⟩
  intro x y eq
  cases flip <;> exact sub _ _ (hs x y eq)

set_option maxHeartbeats 0 in
private theorem check_sound {b c : Models} (cert : Cert) :
    ∀ {ap al fp fl : ℕ} {R : Lab → Lab → Bool},
      ValidInc 35 R → HasTree 35 R → StateInv 35 R ap al fp fl →
      check b c cert ap al fp fl = true → Supports b c R := by
  induction cert with
  | deadPoint x =>
    intro ap al fp fl R hv ht inv ok
    exact (checkDeadSide_sound (by decide) (by decide) hv
      (fun p l hl1 hl2 hinc => inv.tree_sub p l (internal_line_full (by decide) hv ht hl1 hl2 hinc))
      (fun p l1 l2 hp hl1 hl2 hs h1 h2 => half_bound_L (by decide) hv ht hp hl1 hl2 hs h1 h2)
      inv.adj_sub inv.adj_sym inv.forb_disj ok).elim
  | deadLine x =>
    intro ap al fp fl R hv ht inv ok
    exact (checkDeadSide_sound (by decide) (by decide) hv.transpose
      (fun l p hp1 hp2 he => (inv.adj_sym p l).symm.trans
        (inv.tree_sub p l (internal_point_full (by decide) hv ht hp1 hp2 he)))
      (fun l p1 p2 hl hp1 hp2 hs h1 h2 => half_bound_P (by decide) hv ht hl hp1 hp2 hs h1 h2)
      (fun z x he => inv.adj_sub x z ((inv.adj_sym x z).trans he))
      (fun z x => (inv.adj_sym x z).symm)
      (fun z x he => inv.forb_disj x z ((inv.forb_sym x z).trans he)) ok).elim
  | model w =>
    intro ap al fp fl R hv ht inv ok
    change decide (CageWitness.Checks b c (known ap) w.model w.flip w.p w.invP w.l w.invL) = true at ok
    have positive : CageWitness.Checks b c (known ap) w.model w.flip w.p w.invP w.l w.invL :=
      of_decide_eq_true ok
    exact supports_mono (S := known ap) inv.adj_sub
      (CageWitness.sound b c (known ap) w.model w.flip w.p w.invP w.l w.invL positive)
  | split p l yes no ihy ihn =>
    intro ap al fp fl R hv ht inv ok
    change (decide ((p.val < 16 ∨ 31 ≤ p.val) ∧ (l.val < 16 ∨ 31 ≤ l.val)) && check b c yes (setBit2 35 ap p l) (setBit2 35 al l p) fp fl &&
      check b c no ap al (setBit2 35 fp p l) (setBit2 35 fl l p)) = true at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hp, hl⟩, hy⟩, hn⟩ := ok
    cases edge : R p l with
    | false => exact ihn hv ht (stateInv_addForb p.isLt l.isLt hp hl inv edge) hn
    | true => exact ihy hv ht (stateInv_addEdge p.isLt l.isLt inv edge) hy
  | symSplit p l s yes no ihy ihn =>
    intro ap al fp fl R hv ht inv ok
    by_contra hbad
    change ((decide ((p.val < 16 ∨ 31 ≤ p.val) ∧ (l.val < 16 ∨ 31 ≤ l.val)) && checkSym 35 ap al fp fl p l s) &&
      check b c yes (setBit2 35 ap p l) (setBit2 35 al l p) fp fl &&
      check b c no ap al (applyForbOrbit 35 fp fl p l s).1 (applyForbOrbit 35 fp fl p l s).2) = true at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨hp, hl⟩, symOK⟩, hy⟩, hn⟩ := ok
    have stable : ∀ (σ τ : Equiv.Perm Lab) (S : Lab → Lab → Bool),
        (¬ Supports b c S) → ¬ Supports b c (fun x z => S (σ x) (τ z)) :=
      fun σ τ S hS hs => hS (supports_of_relabel σ τ hs)
    have orbit := orbit_forbidden (by decide) stable p.isLt l.isLt hp hl
      (by omega : s.val ≤ 8) symOK hv ht inv hbad (by
        intro S hs hst si hno
        cases edge : S p l with
        | false => rfl
        | true => exact (hno (ihy hs hst (stateInv_addEdge p.isLt l.isLt si edge) hy)).elim)
    exact hbad (ihn hv ht orbit hn)

def checkFrom (b c : Models) (cert : Cert) (edges absent : List (ℕ × ℕ)) : Bool :=
  let a := addEdgeList 35 (treeEdgesList ++ edges) 0 0
  let f := addEdgeList 35 absent 0 0
  check b c cert a.1 a.2 f.1 f.2

theorem checkFrom_sound {b c : Models} {cert : Cert} {R : Lab → Lab → Bool}
    (hv : ValidInc 35 R) (ht : HasTree 35 R) (edges absent : List (ℕ × ℕ))
    (he : ∀ e ∈ edges, ∃ (hp : e.1 < 35) (hl : e.2 < 35), R ⟨e.1,hp⟩ ⟨e.2,hl⟩ = true)
    (hf : ∀ e ∈ absent, ∃ (hp : e.1 < 35) (hl : e.2 < 35),
      (e.1 < 16 ∨ 31 ≤ e.1) ∧ (e.2 < 16 ∨ 31 ≤ e.2) ∧ R ⟨e.1,hp⟩ ⟨e.2,hl⟩ = false)
    (ok : checkFrom b c cert edges absent = true) : Supports b c R :=
  check_sound cert hv ht (mkStateInv (by decide) ht edges absent he hf) ok

end Cage70.Checker
#print axioms Cage70.Checker.checkFrom_sound
