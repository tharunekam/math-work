import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-! An exact certificate for the Vega13 mass stratum. The proof checks every selector row, half-mass identity and graph-energy inequality. -/

namespace W113Vega13.AffineSelectors
open scoped BigOperators
variable {V : Type*} [Fintype V]
noncomputable def line (A : V → V → ℤ) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j, (A i j : ℝ) * w j
noncomputable def energy (R : V → V → Prop) [DecidableRel R] (s : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if R i j then s i * s j else 0
theorem doubled_mass (A : V → V → ℤ) (D : ℤ) (w : V → ℝ)
    (hcol : ∀ j, 2 * (∑ i, A i j) = D) :
    2 * (∑ i, line A w i) = (D : ℝ) * ∑ j, w j := by
  unfold line
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  have hc : (2 : ℝ) * (∑ i, (A i j : ℝ)) = (D : ℝ) := by exact_mod_cast hcol j
  rw [hc]
theorem energy_div (R : V → V → Prop) [DecidableRel R] (L : V → ℝ) (D : ℝ) :
    energy R (fun i => L i / D) = energy R L / D ^ 2 := by
  unfold energy
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, div_mul_div_comm, pow_two]
  · simp only [if_neg h, zero_div]
theorem half_of_margin
    (R : V → V → Prop) [DecidableRel R] (w : V → ℝ) (hw : (∑ j, w j) = 1)
    (A : V → V → ℤ) (D : ℤ) (hD : 0 < D)
    (hcol : ∀ j, 2 * (∑ i, A i j) = D)
    (hrow : ∀ i, 0 ≤ line A w i ∧ line A w i ≤ (D : ℝ) * w i)
    (hm : 0 ≤ (∑ j, w j)^2 - 25 * energy R (line A w) / (D : ℝ)^2) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy R s ≤ 1 := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  refine ⟨fun i => line A w i / (D : ℝ), ?_, ?_, ?_⟩
  · intro i
    exact ⟨div_nonneg (hrow i).1 hd.le, (div_le_iff₀ hd).2 (by
      simpa only [mul_comm (D : ℝ)] using (hrow i).2)⟩
  · rw [← Finset.sum_div]
    apply (div_eq_iff (ne_of_gt hd)).2
    have h := doubled_mass A D w hcol
    rw [hw, mul_one] at h
    linarith
  · rw [energy_div, ← mul_div_assoc]
    rw [hw, one_pow] at hm
    linarith
theorem half_of_mixture {K : Type*} [Fintype K] [Nonempty K]
    (R : V → V → Prop) [DecidableRel R] (w : V → ℝ) (hw : (∑ j, w j) = 1)
    (A : K → V → V → ℤ) (D : K → ℤ) (a : K → ℝ)
    (hD : ∀ k, 0 < D k) (ha : ∀ k, 0 < a k)
    (hcol : ∀ k j, 2 * (∑ i, A k i j) = D k)
    (hrow : ∀ k i, 0 ≤ line (A k) w i ∧ line (A k) w i ≤ (D k : ℝ) * w i)
    (hm : 0 ≤ ∑ k, a k * ((∑ j, w j)^2 - 25 * energy R (line (A k) w) / (D k : ℝ)^2)) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy R s ≤ 1 := by
  classical
  let m (k : K) := (∑ j, w j)^2 - 25 * energy R (line (A k) w) / (D k : ℝ)^2
  have hx : ∃ k, 0 ≤ m k := by
    by_contra h
    have hneg (k : K) : a k * m k < 0 :=
      mul_neg_of_pos_of_neg (ha k) (lt_of_not_ge (fun hk => h ⟨k, hk⟩))
    have hn : (∑ k, a k * m k) < ∑ _k : K, (0 : ℝ) := by
      apply Finset.sum_lt_sum
      · exact fun k _ => (hneg k).le
      · obtain ⟨k⟩ := ‹Nonempty K›
        exact ⟨k, Finset.mem_univ k, hneg k⟩
    rw [Finset.sum_const_zero] at hn
    exact (not_lt_of_ge hm) hn
  obtain ⟨k, hk⟩ := hx
  exact half_of_margin R w hw (A k) (D k) (hD k) (hcol k) (hrow k) hk
end W113Vega13.AffineSelectors

namespace W113Vega13.PackedRadix
abbrev Coeff (n : ℕ) := Fin n → ℤ
def pack (base : ℤ) : {n : ℕ} → Coeff n → ℤ
  | 0, _ => 0
  | _ + 1, f => f 0 + base * pack base (fun i => f i.succ)
theorem pack_add (base : ℤ) {n : ℕ} (f g : Coeff n) :
    pack base (fun i => f i + g i) = pack base f + pack base g := by
  induction n with
  | zero => simp only [pack, add_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring
theorem pack_sub (base : ℤ) {n : ℕ} (f g : Coeff n) :
    pack base (fun i => f i - g i) = pack base f - pack base g := by
  induction n with
  | zero => simp only [pack, sub_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring
theorem pack_scale (base k : ℤ) {n : ℕ} (f : Coeff n) :
    pack base (fun i => k * f i) = k * pack base f := by
  induction n with
  | zero => simp only [pack, mul_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ)]
    ring
theorem pack_zero (base : ℤ) (n : ℕ) : pack base (fun _ : Fin n => (0 : ℤ)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack, ih, mul_zero, add_zero]
def linearCombination {n : ℕ} (terms : List (ℕ × Coeff n)) : Coeff n :=
  fun i => (terms.map fun t => (t.1 : ℤ) * t.2 i).sum
theorem pack_combination (base : ℤ) {n : ℕ} (terms : List (ℕ × Coeff n)) :
    pack base (linearCombination terms) =
      (terms.map fun t => (t.1 : ℤ) * pack base t.2).sum := by
  induction terms with
  | nil =>
    exact pack_zero base n
  | cons a t ih =>
    have heq : linearCombination (a :: t) =
        fun i => (a.1 : ℤ) * a.2 i + linearCombination t i := by
      funext i
      simp only [linearCombination, List.map_cons, List.sum_cons]
    rw [heq, pack_add, pack_scale, ih]
    simp only [List.map_cons, List.sum_cons]
def checkGuards (base guard : ℤ) : ℕ → ℤ → Bool
  | 0, _ => true
  | n + 1, value => decide (guard ≤ value % base) && checkGuards base guard n (value / base)
theorem checkGuards_sound (base guard : ℤ) {n : ℕ} (f : Coeff n)
    (hb : 0 < base) (hbound : ∀ i, 0 ≤ guard + f i ∧ guard + f i < base)
    (hc : checkGuards base guard n (pack base (fun i => guard + f i)) = true) :
    ∀ i, 0 ≤ f i := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    let tail : Coeff n := fun i => f i.succ
    let tv : ℤ := pack base (fun i => guard + tail i)
    change (decide (guard ≤ (guard + f 0 + base * tv) % base) &&
      checkGuards base guard n ((guard + f 0 + base * tv) / base)) = true at hc
    obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp hc
    have hh : 0 ≤ f 0 := by
      have hh' := of_decide_eq_true hhead
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (hbound 0).1 (hbound 0).2] at hh'
      linarith
    have hq : (guard + f 0 + base * tv) / base = tv := by
      rw [Int.add_mul_ediv_left _ _ (ne_of_gt hb),
        Int.ediv_eq_zero_of_lt (hbound 0).1 (hbound 0).2, zero_add]
    rw [hq] at htail
    have htail' : ∀ i, 0 ≤ tail i := ih tail (fun i => hbound i.succ) htail
    exact Fin.cases hh (fun i => htail' i)
def sumPacked (terms : List (ℕ × ℤ)) : ℤ :=
  (terms.map fun t => (t.1 : ℤ) * t.2).sum
def totalWeight {α : Type*} (terms : List (ℕ × α)) : ℕ := (terms.map Prod.fst).sum
theorem combination_abs_bound {n : ℕ} (terms : List (ℕ × Coeff n)) (bound : ℤ)
    (_hb : 0 ≤ bound) (ht : ∀ t ∈ terms, ∀ i, -bound ≤ t.2 i ∧ t.2 i ≤ bound) :
    ∀ i, -(totalWeight terms : ℤ) * bound ≤ linearCombination terms i ∧
       linearCombination terms i ≤ (totalWeight terms : ℤ) * bound := by
  induction terms with
  | nil =>
    intro i
    simp only [totalWeight, linearCombination, List.map_nil, List.sum_nil, Int.natCast_zero,
      neg_zero, zero_mul, le_refl, and_self]
  | cons a t ih =>
    intro i
    have ha := ht a (List.mem_cons_self) i
    have hrest := ih (fun u hu => ht u (List.mem_cons_of_mem a hu)) i
    have hw : (0 : ℤ) ≤ a.1 := Int.natCast_nonneg _
    have hlo := mul_le_mul_of_nonneg_left ha.1 hw
    have hhi := mul_le_mul_of_nonneg_left ha.2 hw
    simp only [totalWeight, linearCombination, List.map_cons, List.sum_cons, Int.natCast_add]
    dsimp only [totalWeight, linearCombination] at hrest
    constructor <;> nlinarith only [hrest.1, hrest.2, hlo, hhi]
structure Entry (n : ℕ) where
  coeff : Coeff n
  value : ℤ
def entriesCoeff {n : ℕ} (ts : List (ℕ × Entry n)) : List (ℕ × Coeff n) :=
  ts.map fun t => (t.1, t.2.coeff)
def entriesValue {n : ℕ} (ts : List (ℕ × Entry n)) : List (ℕ × ℤ) :=
  ts.map fun t => (t.1, t.2.value)
def Correct {n : ℕ} (base bound : ℤ) (e : Entry n) : Prop :=
  e.value = pack base e.coeff ∧ ∀ i, -bound ≤ e.coeff i ∧ e.coeff i ≤ bound
theorem entries_pack {n : ℕ} (base bound : ℤ) (ts : List (ℕ × Entry n))
    (ht : ∀ t ∈ ts, Correct base bound t.2) :
    pack base (linearCombination (entriesCoeff ts)) = sumPacked (entriesValue ts) := by
  rw [pack_combination]
  unfold sumPacked entriesValue entriesCoeff
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t hmem
  dsimp only [Function.comp_apply]
  rw [(ht t hmem).1]
theorem entries_bound {n : ℕ} (base bound : ℤ) (ts : List (ℕ × Entry n))
    (hb : 0 ≤ bound) (ht : ∀ t ∈ ts, Correct base bound t.2) (i : Fin n) :
    -(totalWeight ts : ℤ) * bound ≤ linearCombination (entriesCoeff ts) i ∧
      linearCombination (entriesCoeff ts) i ≤ (totalWeight ts : ℤ) * bound := by
  have h := combination_abs_bound (entriesCoeff ts) bound hb
    (by
      intro t hmem j
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmem
      exact (ht u hu).2 j) i
  have hweight : totalWeight (entriesCoeff ts) = totalWeight ts := by
    clear h ht
    induction ts with
    | nil => rfl
    | cons u us ih =>
      change u.1 + totalWeight (entriesCoeff us) = u.1 + totalWeight us
      rw [ih]
  rw [hweight] at h
  exact h
def checkPacked {n : ℕ} (base guard bound : ℤ) (lhs rhs : List (ℕ × Entry n)) : Bool :=
  decide (0 ≤ bound ∧ bound * ((totalWeight lhs : ℤ) + (totalWeight rhs : ℤ)) < guard ∧
    2 * guard ≤ base) &&
    checkGuards base guard n (pack base (fun _ : Fin n => guard) +
      sumPacked (entriesValue lhs) - sumPacked (entriesValue rhs))
theorem checkPacked_sound {n : ℕ} (base guard bound : ℤ) (lhs rhs : List (ℕ × Entry n))
    (hl : ∀ t ∈ lhs, Correct base bound t.2) (hr : ∀ t ∈ rhs, Correct base bound t.2)
    (hc : checkPacked base guard bound lhs rhs = true) :
    ∀ i, 0 ≤ linearCombination (entriesCoeff lhs) i - linearCombination (entriesCoeff rhs) i := by
  obtain ⟨hbound', hcheck⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb, hsize, hbase⟩ := of_decide_eq_true hbound'
  let l := linearCombination (entriesCoeff lhs)
  let r := linearCombination (entriesCoeff rhs)
  have hmass : 0 ≤ (totalWeight lhs : ℤ) + (totalWeight rhs : ℤ) :=
    add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hg : 0 < guard := lt_of_le_of_lt (mul_nonneg hb hmass) hsize
  have hpos : 0 < base := by linarith
  have hlim (i : Fin n) : 0 ≤ guard + (l i - r i) ∧ guard + (l i - r i) < base := by
    have hli := entries_bound base bound lhs hb hl i
    have hri := entries_bound base bound rhs hb hr i
    change -(totalWeight lhs : ℤ) * bound ≤ l i ∧ l i ≤ (totalWeight lhs : ℤ) * bound at hli
    change -(totalWeight rhs : ℤ) * bound ≤ r i ∧ r i ≤ (totalWeight rhs : ℤ) * bound at hri
    constructor <;> nlinarith only [hsize, hbase, hli.1, hli.2, hri.1, hri.2]
  have heq : pack base (fun i => guard + (l i - r i)) =
      pack base (fun _ : Fin n => guard) + sumPacked (entriesValue lhs) -
        sumPacked (entriesValue rhs) := by
    rw [pack_add, pack_sub, entries_pack base bound lhs hl, entries_pack base bound rhs hr]
    ring
  apply checkGuards_sound base guard (fun i => l i - r i) hpos hlim
  rw [heq]
  exact hcheck
end W113Vega13.PackedRadix

namespace W113Vega13.QuadraticCertificate
open scoped BigOperators
abbrev Linear (n : ℕ) := Fin n → ℤ
abbrev Quadratic (n : ℕ) := Fin n → Fin n → ℤ
noncomputable def evalLinear {n : ℕ} (l : Linear n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (l i : ℝ) * x i
noncomputable def eval {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (q i j : ℝ) * x i * x j
def add {n : ℕ} (q r : Quadratic n) : Quadratic n := fun i j => q i j + r i j
def sub {n : ℕ} (q r : Quadratic n) : Quadratic n := fun i j => q i j - r i j
def scale {n : ℕ} (a : ℕ) (q : Quadratic n) : Quadratic n := fun i j => (a : ℤ) * q i j
def transpose {n : ℕ} (q : Quadratic n) : Quadratic n := fun i j => q j i
def outer {n : ℕ} (l m : Linear n) : Quadratic n := fun i j => l i * m j
theorem eval_add {n : ℕ} (q r : Quadratic n) (x : Fin n → ℝ) :
    eval (add q r) x = eval q x + eval r x := by
  simp only [eval, add, Int.cast_add, add_mul, Finset.sum_add_distrib]
theorem eval_sub {n : ℕ} (q r : Quadratic n) (x : Fin n → ℝ) :
    eval (sub q r) x = eval q x - eval r x := by
  simp only [eval, sub, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
theorem eval_scale {n : ℕ} (a : ℕ) (q : Quadratic n) (x : Fin n → ℝ) :
    eval (scale a q) x = (a : ℝ) * eval q x := by
  simp only [eval, scale, Int.cast_mul, Int.cast_natCast, mul_assoc, Finset.mul_sum]
theorem eval_transpose {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ) :
    eval (transpose q) x = eval q x := by
  unfold eval transpose
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem eval_outer {n : ℕ} (l m : Linear n) (x : Fin n → ℝ) :
    eval (outer l m) x = evalLinear l x * evalLinear m x := by
  calc
    _ = ∑ i, ∑ j, ((l i : ℝ) * x i) * ((m j : ℝ) * x j) := by
      unfold eval outer
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Int.cast_mul]
      ring
    _ = _ := by
      unfold evalLinear
      symm
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
theorem eval_nonneg_of_coefficients {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hq : ∀ i j, 0 ≤ q i j) : 0 ≤ eval q x := by
  unfold eval
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (mul_nonneg (Int.cast_nonneg (hq i j)) (hx i)) (hx j)
theorem eval_nonneg_of_symmetric_coefficients {n : ℕ}
    (q : Quadratic n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hq : ∀ i j, i ≤ j → 0 ≤ q i j + q j i) : 0 ≤ eval q x := by
  have hall (i j : Fin n) : 0 ≤ q i j + q j i := by
    by_cases hij : i ≤ j
    · exact hq i j hij
    · simpa only [add_comm] using hq j i (le_of_not_ge hij)
  have hs := eval_nonneg_of_coefficients (add q (transpose q)) x hx hall
  rw [eval_add, eval_transpose] at hs
  linarith
def combination {n : ℕ} (terms : List (ℕ × Quadratic n)) : Quadratic n :=
  fun i j => (terms.map fun t => (t.1 : ℤ) * t.2 i j).sum
theorem combination_cons {n : ℕ} (t : ℕ × Quadratic n)
    (terms : List (ℕ × Quadratic n)) :
    combination (t :: terms) = add (scale t.1 t.2) (combination terms) := by
  funext i j
  simp only [combination, List.map_cons, List.sum_cons, add, scale]
theorem eval_combination {n : ℕ} (terms : List (ℕ × Quadratic n)) (x : Fin n → ℝ) :
    eval (combination terms) x = (terms.map fun t => (t.1 : ℝ) * eval t.2 x).sum := by
  induction terms with
  | nil =>
    simp only [combination, List.map_nil, List.sum_nil, eval, Int.cast_zero,
      zero_mul, Finset.sum_const_zero]
  | cons t terms ih =>
    rw [combination_cons, eval_add, eval_scale, ih]
    simp only [List.map_cons, List.sum_cons]
theorem eval_combination_nonneg {n : ℕ} (terms : List (ℕ × Quadratic n))
    (x : Fin n → ℝ) (ht : ∀ t ∈ terms, 0 ≤ eval t.2 x) :
    0 ≤ eval (combination terms) x := by
  rw [eval_combination]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨t, ht', rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg t.1) (ht t ht')
abbrev ProductTerm (m : ℕ) := ℕ × Fin m × Fin m
abbrev SquareTerm (n : ℕ) := ℕ × Linear n
def products {n m : ℕ} (forms : Fin m → Linear n)
    (terms : List (ProductTerm m)) : Quadratic n :=
  combination (terms.map fun t => (t.1, outer (forms t.2.1) (forms t.2.2)))
def squares {n : ℕ} (terms : List (SquareTerm n)) : Quadratic n :=
  combination (terms.map fun t => (t.1, outer t.2 t.2))
def generators {n m : ℕ} (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) : Quadratic n :=
  add (add (products forms pt) (squares st)) (scale d density)
theorem eval_products_nonneg {n m : ℕ} (forms : Fin m → Linear n)
    (terms : List (ProductTerm m)) (x : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ evalLinear (forms i) x) : 0 ≤ eval (products forms terms) x := by
  apply eval_combination_nonneg
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rw [eval_outer]
  exact mul_nonneg (hf u.2.1) (hf u.2.2)
theorem eval_squares_nonneg {n : ℕ} (terms : List (SquareTerm n))
    (x : Fin n → ℝ) : 0 ≤ eval (squares terms) x := by
  apply eval_combination_nonneg
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rw [eval_outer]
  exact mul_self_nonneg _
theorem eval_generators_nonneg {n m : ℕ} (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) (x : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ evalLinear (forms i) x) (hd : 0 ≤ eval density x) :
    0 ≤ eval (generators forms pt st d density) x := by
  rw [generators, eval_add, eval_add, eval_scale]
  exact add_nonneg (add_nonneg (eval_products_nonneg forms pt x hf)
    (eval_squares_nonneg st x)) (mul_nonneg (Nat.cast_nonneg d) hd)
def check {n m : ℕ} (lhs : Quadratic n) (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) : Bool :=
  decide (∀ i j : Fin n, i ≤ j →
    0 ≤ sub lhs (generators forms pt st d density) i j +
      sub lhs (generators forms pt st d density) j i)
theorem check_sound {n m : ℕ} (lhs : Quadratic n) (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ i, 0 ≤ evalLinear (forms i) x)
    (hd : 0 ≤ eval density x) (hc : check lhs forms pt st d density = true) :
    0 ≤ eval lhs x := by
  have hr : ∀ i j : Fin n, i ≤ j →
      0 ≤ sub lhs (generators forms pt st d density) i j +
        sub lhs (generators forms pt st d density) j i := of_decide_eq_true hc
  have hs := eval_nonneg_of_symmetric_coefficients
    (sub lhs (generators forms pt st d density)) x hx hr
  rw [eval_sub] at hs
  have hg := eval_generators_nonneg forms pt st d density x hf hd
  linarith
end W113Vega13.QuadraticCertificate

namespace W113Vega13.PackedMatrix
open scoped BigOperators
def pairs : List (Fin 13 × Fin 13) :=
  ((List.finRange 13).flatMap fun i => (List.finRange 13).map fun j => (i, j)).filter
    fun u => decide (u.1 ≤ u.2)
theorem pairs_length : pairs.length = 91 := by decide
def position (k : Fin 91) : Fin 13 × Fin 13 := pairs.get (k.cast pairs_length.symm)
theorem position_complete : ∀ i j : Fin 13, i ≤ j → ∃ k : Fin 91, position k = (i, j) := by
  intro i j hij
  have hmem : (i, j) ∈ pairs := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩, decide_eq_true hij⟩
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  obtain ⟨k, hk⟩ := List.get_of_mem hmem
  exact ⟨k.cast pairs_length, hk⟩
def coeffAt (q : (W113Vega13.QuadraticCertificate.Quadratic 13)) (i j : Fin 13) : ℤ :=
  if i = j then q i i else q i j + q j i
def coeff (q : (W113Vega13.QuadraticCertificate.Quadratic 13)) (k : Fin 91) : ℤ := coeffAt q (position k).1 (position k).2
theorem coeffAt_add (q r : (W113Vega13.QuadraticCertificate.Quadratic 13)) (i j : Fin 13) :
    coeffAt (QuadraticCertificate.add q r) i j = coeffAt q i j + coeffAt r i j := by
  by_cases hij : i = j
  · simp only [coeffAt, if_pos hij, QuadraticCertificate.add]
  · simp only [coeffAt, if_neg hij, QuadraticCertificate.add]
    ring
theorem coeffAt_scale (a : ℕ) (q : (W113Vega13.QuadraticCertificate.Quadratic 13)) (i j : Fin 13) :
    coeffAt (QuadraticCertificate.scale a q) i j = (a : ℤ) * coeffAt q i j := by
  by_cases hij : i = j
  · simp only [coeffAt, if_pos hij, QuadraticCertificate.scale]
  · simp only [coeffAt, if_neg hij, QuadraticCertificate.scale, mul_add]
theorem coeffAt_combination (terms : List (ℕ × (W113Vega13.QuadraticCertificate.Quadratic 13))) (i j : Fin 13) :
    coeffAt (QuadraticCertificate.combination terms) i j =
      (terms.map fun t => (t.1 : ℤ) * coeffAt t.2 i j).sum := by
  induction terms with
  | nil =>
    by_cases hij : i = j <;>
      simp only [coeffAt, QuadraticCertificate.combination, List.map_nil, List.sum_nil,
        add_zero, ite_self]
  | cons t ts ih =>
    rw [QuadraticCertificate.combination_cons, coeffAt_add, coeffAt_scale, ih]
    simp only [List.map_cons, List.sum_cons]
structure MatrixEntry where
  matrix : (W113Vega13.QuadraticCertificate.Quadratic 13)
  value : ℤ
def entry (e : MatrixEntry) : PackedRadix.Entry 91 := ⟨coeff e.matrix, e.value⟩
def asEntries (ts : List (ℕ × MatrixEntry)) : List (ℕ × PackedRadix.Entry 91) :=
  ts.map fun t => (t.1, entry t.2)
def asMatrices (ts : List (ℕ × MatrixEntry)) : List (ℕ × (W113Vega13.QuadraticCertificate.Quadratic 13)) :=
  ts.map fun t => (t.1, t.2.matrix)
theorem entry_coefficients (ts : List (ℕ × MatrixEntry)) (k : Fin 91) :
    PackedRadix.linearCombination (PackedRadix.entriesCoeff (asEntries ts)) k =
      coeff (QuadraticCertificate.combination (asMatrices ts)) k := by
  induction ts with
  | nil =>
    change 0 = coeffAt (QuadraticCertificate.combination []) (position k).1 (position k).2
    rw [coeffAt_combination]
    rfl
  | cons t ts ih =>
    change (t.1 : ℤ) * coeff t.2.matrix k +
        PackedRadix.linearCombination (PackedRadix.entriesCoeff (asEntries ts)) k =
      coeff (QuadraticCertificate.combination ((t.1, t.2.matrix) :: asMatrices ts)) k
    unfold coeff
    rw [QuadraticCertificate.combination_cons, coeffAt_add, coeffAt_scale, ih]
    rfl
def check (base guard bound : ℤ) (lhs rhs : List (ℕ × MatrixEntry)) : Bool :=
  PackedRadix.checkPacked base guard bound (asEntries lhs) (asEntries rhs)
theorem check_sound (base guard bound : ℤ) (lhs rhs : List (ℕ × MatrixEntry))
    (hl : ∀ t ∈ lhs, PackedRadix.Correct base bound (entry t.2))
    (hr : ∀ t ∈ rhs, PackedRadix.Correct base bound (entry t.2))
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : check base guard bound lhs rhs = true) :
    QuadraticCertificate.eval (QuadraticCertificate.combination (asMatrices rhs)) x ≤
      QuadraticCertificate.eval (QuadraticCertificate.combination (asMatrices lhs)) x := by
  have hl' (t) (ht : t ∈ asEntries lhs) : PackedRadix.Correct base bound t.2 := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hl u hu
  have hr' (t) (ht : t ∈ asEntries rhs) : PackedRadix.Correct base bound t.2 := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hr u hu
  have hp := PackedRadix.checkPacked_sound base guard bound (asEntries lhs) (asEntries rhs)
    hl' hr' hc
  let a := QuadraticCertificate.combination (asMatrices lhs)
  let b := QuadraticCertificate.combination (asMatrices rhs)
  have hcoeff (i j : Fin 13) (hij : i ≤ j) : 0 ≤
      QuadraticCertificate.sub a b i j + QuadraticCertificate.sub a b j i := by
    obtain ⟨k, hk⟩ := position_complete i j hij
    have h := hp k
    rw [entry_coefficients lhs k, entry_coefficients rhs k] at h
    change 0 ≤ coeffAt a (position k).1 (position k).2 -
      coeffAt b (position k).1 (position k).2 at h
    rw [hk] at h
    change 0 ≤ coeffAt a i j - coeffAt b i j at h
    change 0 ≤ (a i j - b i j) + (a j i - b j i)
    by_cases hdiag : i = j
    · subst j
      simp only [coeffAt, if_true] at h
      linarith
    · simp only [coeffAt, if_neg hdiag] at h
      linarith
  have he := QuadraticCertificate.eval_nonneg_of_symmetric_coefficients
    (QuadraticCertificate.sub a b) x hx hcoeff
  rw [QuadraticCertificate.eval_sub] at he
  exact sub_nonneg.mp he
end W113Vega13.PackedMatrix

namespace W113Vega13.QuadraticCertificate
open scoped BigOperators
structure Constraint (n : ℕ) where
  form : Linear n
  strict : Bool
abbrev Context (n : ℕ) := List (Constraint n)
def Holds {n : ℕ} (c : Constraint n) (x : Fin n → ℝ) : Prop :=
  if c.strict then 0 < evalLinear c.form x else 0 ≤ evalLinear c.form x
def Valid {n : ℕ} (ctx : Context n) (x : Fin n → ℝ) : Prop :=
  ∀ c ∈ ctx, Holds c x
theorem Holds.nonneg {n : ℕ} {c : Constraint n} {x : Fin n → ℝ}
    (h : Holds c x) : 0 ≤ evalLinear c.form x := by
  cases hc : c.strict
  · simpa only [Holds, hc, Bool.false_eq_true, if_false] using h
  · exact le_of_lt (by simpa only [Holds, hc, if_true] using h)
theorem Holds.pos {n : ℕ} {c : Constraint n} {x : Fin n → ℝ}
    (h : Holds c x) (hc : c.strict = true) : 0 < evalLinear c.form x := by
  simpa only [Holds, hc, if_true] using h
def negLinear {n : ℕ} (l : Linear n) : Linear n := fun i => -l i
theorem evalLinear_neg {n : ℕ} (l : Linear n) (x : Fin n → ℝ) :
    evalLinear (negLinear l) x = -evalLinear l x := by
  simp only [evalLinear, negLinear, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
def linearCombination {n : ℕ} (ts : List (ℕ × Constraint n)) : Linear n :=
  fun i => (ts.map fun t => (t.1 : ℤ) * t.2.form i).sum
theorem evalLinear_combination {n : ℕ} (ts : List (ℕ × Constraint n)) (x : Fin n → ℝ) :
    evalLinear (linearCombination ts) x =
      (ts.map fun t => (t.1 : ℝ) * evalLinear t.2.form x).sum := by
  induction ts with
  | nil => simp only [evalLinear, linearCombination, List.map_nil, List.sum_nil,
      Int.cast_zero, zero_mul, Finset.sum_const_zero]
  | cons t ts ih =>
    have hstep : evalLinear (linearCombination (t :: ts)) x =
        (t.1 : ℝ) * evalLinear t.2.form x + evalLinear (linearCombination ts) x := by
      simp only [evalLinear, linearCombination, List.map_cons, List.sum_cons,
        Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul, mul_assoc,
        Finset.sum_add_distrib, Finset.mul_sum]
    rw [hstep, ih]
    simp only [List.map_cons, List.sum_cons]
theorem term_values_nonneg {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (x : Fin n → ℝ) (hc : Valid ctx x) :
    ∀ a ∈ (weights.zip ctx).map (fun t => (t.1 : ℝ) * evalLinear t.2.form x), 0 ≤ a := by
  intro a ha
  obtain ⟨⟨k, c⟩, hkc, rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg k) (hc c (List.of_mem_zip hkc).2).nonneg
def checkImplication {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (target : Linear n) : Bool :=
  decide (∀ i, 0 ≤ target i - linearCombination (weights.zip ctx) i)
theorem checkImplication_sound {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (target : Linear n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : Valid ctx x) (hcheck : checkImplication ctx weights target = true) :
    0 ≤ evalLinear target x := by
  have hcoef : ∀ i, 0 ≤ target i - linearCombination (weights.zip ctx) i :=
    of_decide_eq_true hcheck
  have hl : evalLinear (linearCombination (weights.zip ctx)) x ≤ evalLinear target x := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (sub_nonneg.mp (hcoef i))) (hx i)
  have hn : 0 ≤ evalLinear (linearCombination (weights.zip ctx)) x := by
    rw [evalLinear_combination]
    exact List.sum_nonneg (term_values_nonneg ctx weights x hc)
  exact le_trans hn hl
def checkClosure {n : ℕ} (ctx : Context n) (weights : List ℕ) : Bool :=
  decide (∀ i, linearCombination (weights.zip ctx) i ≤ 0) &&
    (weights.zip ctx).any (fun t => decide (0 < t.1) && t.2.strict)
theorem checkClosure_sound {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : Valid ctx x)
    (hcheck : checkClosure ctx weights = true) : False := by
  obtain ⟨hcoef', hpos'⟩ := Bool.and_eq_true_iff.mp hcheck
  have hcoef : ∀ i, linearCombination (weights.zip ctx) i ≤ 0 :=
    of_decide_eq_true hcoef'
  obtain ⟨⟨k, c⟩, hkc, hstrict⟩ := List.any_eq_true.mp hpos'
  obtain ⟨hk', hs⟩ := Bool.and_eq_true_iff.mp hstrict
  have hk : 0 < k := of_decide_eq_true hk'
  have hcv := hc c (List.of_mem_zip hkc).2
  have hn : evalLinear (linearCombination (weights.zip ctx)) x ≤ 0 := by
    unfold evalLinear
    exact Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (hcoef i)) (hx i)
  have hterm : 0 < (k : ℝ) * evalLinear c.form x :=
    mul_pos (Nat.cast_pos.mpr hk) (hcv.pos hs)
  have hm : (k : ℝ) * evalLinear c.form x ∈
      (weights.zip ctx).map (fun t => (t.1 : ℝ) * evalLinear t.2.form x) :=
    List.mem_map.mpr ⟨(k, c), hkc, rfl⟩
  have hle := List.single_le_sum (term_values_nonneg ctx weights x hc) _ hm
  rw [evalLinear_combination] at hn
  exact (not_lt_of_ge hn) (lt_of_lt_of_le hterm hle)
inductive CaseTree (n : ℕ) (Payload : Type*) where
  | leaf (payload : Payload)
  | closed (weights : List ℕ)
  | split (form : Linear n) (nonnegative negative : CaseTree n Payload)
def checkTree {n : ℕ} {Payload : Type*}
    (leafCheck : Context n → Payload → Bool) (ctx : Context n) : CaseTree n Payload → Bool
  | .leaf payload => leafCheck ctx payload
  | .closed weights => checkClosure ctx weights
  | .split l yes no =>
      checkTree leafCheck (ctx ++ [⟨l, false⟩]) yes &&
      checkTree leafCheck (ctx ++ [⟨negLinear l, true⟩]) no
theorem checkTree_sound {n : ℕ} {Payload : Type*}
    (leafCheck : Context n → Payload → Bool) (goal : (Fin n → ℝ) → Prop)
    (leafSound : ∀ ctx payload x, (∀ i, 0 ≤ x i) → Valid ctx x →
      leafCheck ctx payload = true → goal x)
    (tree : CaseTree n Payload) (ctx : Context n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : Valid ctx x) (hcheck : checkTree leafCheck ctx tree = true) :
    goal x := by
  induction tree generalizing ctx with
  | leaf p => exact leafSound ctx p x hx hc hcheck
  | closed weights => exact False.elim (checkClosure_sound ctx weights x hx hc hcheck)
  | split l yes no ihY ihN =>
    obtain ⟨hY, hN⟩ := Bool.and_eq_true_iff.mp hcheck
    by_cases hl : 0 ≤ evalLinear l x
    · apply ihY (ctx ++ [⟨l, false⟩]) _ hY
      intro c hmem
      rcases List.mem_append.mp hmem with h | h
      · exact hc c h
      · have heq := List.mem_singleton.mp h
        subst c
        simpa only [Holds, Bool.false_eq_true, if_false] using hl
    · apply ihN (ctx ++ [⟨negLinear l, true⟩]) _ hN
      intro c hmem
      rcases List.mem_append.mp hmem with h | h
      · exact hc c h
      · have heq := List.mem_singleton.mp h
        subst c
        have hneg : 0 < -evalLinear l x := neg_pos.mpr (lt_of_not_ge hl)
        simpa only [Holds, if_true, evalLinear_neg] using hneg
end W113Vega13.QuadraticCertificate

namespace W113Vega13.PackedLeaf
open scoped BigOperators
theorem exists_nonnegative_of_nat_mixture {α : Type*} (ts : List (ℕ × α)) (r : α → ℝ)
    (hp : ∃ t ∈ ts, 0 < t.1)
    (hm : 0 ≤ (ts.map fun t => (t.1 : ℝ) * r t.2).sum) :
    ∃ t ∈ ts, 0 < t.1 ∧ 0 ≤ r t.2 := by
  by_contra h
  have hn (t : ℕ × α) (ht : t ∈ ts) (hp' : 0 < t.1) : r t.2 < 0 :=
    lt_of_not_ge fun hr => h ⟨t, ht, hp', hr⟩
  have hall (t : ℕ × α) (ht : t ∈ ts) : (t.1 : ℝ) * r t.2 ≤ 0 := by
    by_cases hz : t.1 = 0
    · simp only [hz, Nat.cast_zero, zero_mul, le_refl]
    · exact le_of_lt (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))
        (hn t ht (Nat.pos_of_ne_zero hz)))
  obtain ⟨t, ht, hp'⟩ := hp
  have hs := List.sum_lt_sum (fun u : ℕ × α => (u.1 : ℝ) * r u.2)
    (fun _ : ℕ × α => (0 : ℝ)) hall
    ⟨t, ht, mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hp') (hn t ht hp')⟩
  have hz : (ts.map (fun _ : ℕ × α => (0 : ℝ))).sum = 0 := by simp
  rw [hz] at hs
  exact (not_lt_of_ge hm) hs
theorem packed_endpoint_leaf_sound (goal : Prop) (base guard bound : ℤ)
    (lhs rhs : List (ℕ × PackedMatrix.MatrixEntry))
    (hl : ∀ t ∈ lhs, PackedRadix.Correct base bound (PackedMatrix.entry t.2))
    (hr : ∀ t ∈ rhs, PackedRadix.Correct base bound (PackedMatrix.entry t.2))
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : PackedMatrix.check base guard bound lhs rhs = true)
    (hp : ∃ t ∈ lhs, 0 < t.1)
    (hgenerators : ∀ t ∈ rhs, 0 ≤ QuadraticCertificate.eval t.2.matrix x)
    (hendpoint : ∀ t ∈ lhs, 0 < t.1 → 0 ≤ QuadraticCertificate.eval t.2.matrix x → goal) :
    goal := by
  have hcmp := PackedMatrix.check_sound base guard bound lhs rhs hl hr x hx hc
  have hnon : 0 ≤ QuadraticCertificate.eval
      (QuadraticCertificate.combination (PackedMatrix.asMatrices rhs)) x := by
    apply QuadraticCertificate.eval_combination_nonneg
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hgenerators u hu
  have hmix := le_trans hnon hcmp
  rw [QuadraticCertificate.eval_combination] at hmix
  have hm : 0 ≤ (lhs.map fun t => (t.1 : ℝ) * QuadraticCertificate.eval t.2.matrix x).sum := by
    simpa only [PackedMatrix.asMatrices, List.map_map, Function.comp_def] using hmix
  obtain ⟨t, ht, hp', hval⟩ :=
    exists_nonnegative_of_nat_mixture lhs (fun e => QuadraticCertificate.eval e.matrix x) hp hm
  exact hendpoint t ht hp' hval
def scaledLinear {n : ℕ} (d : ℕ) (l : QuadraticCertificate.Linear n) :
    QuadraticCertificate.Linear n := fun i => (d : ℤ) * l i
theorem eval_scaledLinear {n : ℕ} (d : ℕ) (l : QuadraticCertificate.Linear n)
    (x : Fin n → ℝ) :
    QuadraticCertificate.evalLinear (scaledLinear d l) x =
      (d : ℝ) * QuadraticCertificate.evalLinear l x := by
  simp only [QuadraticCertificate.evalLinear, scaledLinear, Int.cast_mul,
    Int.cast_natCast, mul_assoc, Finset.mul_sum]
theorem check_scaled_implication_sound {n : ℕ} (ctx : QuadraticCertificate.Context n)
    (weights : List ℕ) (d : ℕ) (target : QuadraticCertificate.Linear n)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : QuadraticCertificate.Valid ctx x)
    (hd : 0 < d)
    (hcheck : QuadraticCertificate.checkImplication ctx weights (scaledLinear d target) = true) :
    0 ≤ QuadraticCertificate.evalLinear target x := by
  have hs := QuadraticCertificate.checkImplication_sound ctx weights (scaledLinear d target)
    x hx hc hcheck
  rw [eval_scaledLinear] at hs
  exact nonneg_of_mul_nonneg_right hs (Nat.cast_pos.mpr hd)
end W113Vega13.PackedLeaf

namespace W113Vega13.AffineCapacity
open scoped BigOperators
open QuadraticCertificate
structure Implication (m : ℕ) where
  denominator : ℕ
  terms : List (ℕ × Fin m)
def premises {m n : ℕ} (forms : Fin m → Linear n) (c : Implication m) : Context n :=
  c.terms.map fun u => ⟨forms u.2, false⟩
def checkRow {n m : ℕ} (forms : Fin m → Linear n) (target : Linear n)
    (c : Implication m) : Bool :=
  decide (0 < c.denominator) &&
    checkImplication (premises forms c) (c.terms.map Prod.fst)
      (PackedLeaf.scaledLinear c.denominator target)
theorem checkRow_sound {n m : ℕ} (forms : Fin m → Linear n) (target : Linear n)
    (c : Implication m) (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hf : ∀ j, 0 ≤ evalLinear (forms j) x) (hcheck : checkRow forms target c = true) :
    0 ≤ evalLinear target x := by
  obtain ⟨hd, hrow⟩ := Bool.and_eq_true_iff.mp hcheck
  apply PackedLeaf.check_scaled_implication_sound (premises forms c) (c.terms.map Prod.fst)
    c.denominator target x hx _ (of_decide_eq_true hd) hrow
  intro z hz
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
  exact hf u.2
def basis {n : ℕ} (D : ℕ) (i : Fin n) : Linear n := fun j =>
  if j = i then (D : ℤ) else 0
def upperRow {n : ℕ} (A : Quadratic n) (D : ℕ) (i : Fin n) : Linear n := fun j =>
  basis D i j - A i j
theorem eval_basis {n : ℕ} (D : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    evalLinear (basis D i) x = (D : ℝ) * x i := by
  unfold evalLinear basis
  simp only [apply_ite, Int.cast_natCast, Int.cast_zero, ite_mul, zero_mul]
  simp
theorem eval_upperRow {n : ℕ} (A : Quadratic n) (D : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    evalLinear (upperRow A D i) x = (D : ℝ) * x i - AffineSelectors.line A x i := by
  rw [← eval_basis]
  simp only [evalLinear, upperRow, Int.cast_sub, sub_mul, Finset.sum_sub_distrib,
    AffineSelectors.line]
def checkPolicy {n m : ℕ} (forms : Fin m → Linear n) (D : ℕ) (A : Quadratic n)
    (lower upper : Fin n → Implication m) : Bool :=
  decide (0 < D) && (decide (∀ j, 2 * (∑ i, A i j) = (D : ℤ)) &&
    decide (∀ i, checkRow forms (A i) (lower i) = true ∧
      checkRow forms (upperRow A D i) (upper i) = true))
theorem checkPolicy_sound {n m : ℕ} (forms : Fin m → Linear n) (D : ℕ) (A : Quadratic n)
    (lower upper : Fin n → Implication m) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (forms j) x)
    (hcheck : checkPolicy forms D A lower upper = true) :
    0 < D ∧ (∀ j, 2 * (∑ i, A i j) = (D : ℤ)) ∧
      ∀ i, 0 ≤ AffineSelectors.line A x i ∧ AffineSelectors.line A x i ≤ (D : ℝ) * x i := by
  obtain ⟨hd, rest⟩ := Bool.and_eq_true_iff.mp hcheck
  obtain ⟨hc, hr⟩ := Bool.and_eq_true_iff.mp rest
  refine ⟨of_decide_eq_true hd, of_decide_eq_true hc, ?_⟩
  intro i
  obtain ⟨hl, hu⟩ := (of_decide_eq_true hr) i
  have hlo := checkRow_sound forms (A i) (lower i) x hx hf hl
  have hup := checkRow_sound forms (upperRow A D i) (upper i) x hx hf hu
  rw [eval_upperRow] at hup
  exact ⟨hlo, sub_nonneg.mp hup⟩
end W113Vega13.AffineCapacity

namespace W113Vega13.AffineCodec
open QuadraticCertificate AffineCapacity
abbrev Reader := StateT (List ℕ) Option
def reject {α : Type} : Reader α := fun _ => none
def readU : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | b :: bs =>
    if b < 128 then some (b, bs)
    else if b < 256 then do
      let (tailValue, rest) ← readU bs
      return (b - 128 + 128 * tailValue, rest)
    else none
def unzigzag (n : ℕ) : ℤ :=
  if n % 2 = 0 then (n / 2 : ℕ) else -((n / 2 + 1 : ℕ) : ℤ)
def readZ : Reader ℤ := do return unzigzag (← readU)
def repeatRead {α : Type} (r : Reader α) : ℕ → Reader (List α)
  | 0 => pure []
  | n + 1 => do
      let a ← r
      return a :: (← repeatRead r n)
def readVector : Reader (Linear 13) := do
  let mask ← readU
  if mask ≥ 8192 then return ← reject
  let coeffs ← (List.finRange 13).mapM fun i =>
    if mask.testBit i.val then readZ else pure 0
  return fun i => coeffs.getD i.val 0
def readTerm (m : ℕ) : Reader (ℕ × Fin m) := do
  let i ← readU
  let q ← readU
  if hi : i < m then
    if 0 < q then return (q, ⟨i, hi⟩) else reject
  else reject
def readImplication (m : ℕ) : Reader (Implication m) := do
  let code ← readU
  let d ← if code % 2 = 1 then readU else pure 1
  if d = 0 then return ← reject
  let ts ← repeatRead (readTerm m) (code / 2)
  return ⟨d, ts⟩
def numerator {m : ℕ} (forms : Fin m → Linear 13) (c : Implication m) : Linear 13 :=
  fun i => (c.terms.map fun t => (t.1 : ℤ) * forms t.2 i).sum
structure Row (m : ℕ) where
  coefficients : Linear 13
  lower : Implication m
  upper : Implication m
def emptyRow (m : ℕ) : Row m := ⟨fun _ => 0, ⟨1, []⟩, ⟨1, []⟩⟩
def diagonalProof {m : ℕ} (i : Fin m) (k : ℕ) : Implication m :=
  ⟨1, if k = 0 then [] else [(k, i)]⟩
def diagonalRow (m D : ℕ) (i : Fin 13) (z : ℕ) : Reader (Row m) := do
  if hi : i.val < m then
    if z ≤ D then
      return ⟨basis z i, diagonalProof ⟨i.val, hi⟩ z, diagonalProof ⟨i.val, hi⟩ (D-z)⟩
    else reject
  else reject
def readRow {m : ℕ} (forms : Fin m → Linear 13) (D : ℕ) (i : Fin 13) : Reader (Row m) := do
  match ← readU with
  | 0 => diagonalRow m D i 0
  | 1 => diagonalRow m D i D
  | 2 => diagonalRow m D i (← readU)
  | 3 =>
      let low ← readImplication m
      let up ← readImplication m
      let lo := numerator forms low
      let hi := numerator forms up
      let row : Linear 13 := fun j => lo j / (low.denominator : ℤ)
      if (∀ j, lo j % (low.denominator : ℤ) = 0) ∧
          (∀ j, hi j = (up.denominator : ℤ) * (basis D i j - row j)) then
        return ⟨row, low, up⟩
      else reject
  | _ => reject
structure Policy (m : ℕ) where
  denominator : ℕ
  weight : ℕ
  matrix : Quadratic 13
  lower : Fin 13 → Implication m
  upper : Fin 13 → Implication m
def readPolicy {m : ℕ} (forms : Fin m → Linear 13) : Reader (Policy m) := do
  let D ← readU
  let a ← readU
  if D = 0 ∨ a = 0 then return ← reject
  let rows ← (List.finRange 13).mapM (readRow forms D)
  let row := fun (i : Fin 13) => rows.getD i.val (emptyRow m)
  return ⟨D, a, fun i => (row i).coefficients, fun i => (row i).lower, fun i => (row i).upper⟩
def checkDecoded {m : ℕ} (forms : Fin m → Linear 13) (p : Policy m) : Bool :=
  decide (0 < p.weight) && checkPolicy forms p.denominator p.matrix p.lower p.upper
theorem checkDecoded_sound {m : ℕ} (forms : Fin m → Linear 13) (p : Policy m)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (forms j) x)
    (h : checkDecoded forms p = true) :
    0 < p.weight ∧ 0 < p.denominator ∧ (∀ j, 2 * (∑ i, p.matrix i j) = (p.denominator : ℤ)) ∧
      ∀ i, 0 ≤ AffineSelectors.line p.matrix x i ∧
        AffineSelectors.line p.matrix x i ≤ (p.denominator : ℝ) * x i := by
  obtain ⟨ha, hc⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true ha, checkPolicy_sound forms p.denominator p.matrix p.lower p.upper x hx hf hc⟩
example : readU [194, 243, 93, 11] = some (1538498, [11]) := by decide
example : readU [255] = none := by decide
example : readU [283] = none := by decide
example : readZ [3, 17] = some (-2, [17]) := by decide
example : ((readVector [5, 4, 5, 99]).map fun p => (p.1 0, p.1 1, p.1 2, p.2)) =
    some (2, 0, -3, [99]) := by decide
example : (readImplication 3 [3, 0, 0, 2]).isNone := by decide
example : (readImplication 3 [2, 3, 1]).isNone := by decide
example : (readImplication 3 [2, 0, 0]).isNone := by decide
end W113Vega13.AffineCodec

namespace W113Vega13.AffineClosure
open scoped BigOperators
open QuadraticCertificate AffineCapacity
inductive Kind where
  | negativeTotal
  | strictPositiveZero
  deriving DecidableEq
def total {n : ℕ} : Constraint n := ⟨fun _ => 1, true⟩
theorem total_holds {n : ℕ} (x : Fin n → ℝ) (hs : (∑ i, x i) = 1) :
    Holds total x := by
  simp only [Holds, total, if_true, evalLinear, Int.cast_one, one_mul, hs, zero_lt_one]
def withTotal {n : ℕ} (ctx : Context n) : Context n := total :: ctx
def cited {n : ℕ} (ctx : Context n) (c : Implication (withTotal ctx).length) :
    List (ℕ × Constraint n) :=
  c.terms.map fun t => (t.1, (withTotal ctx).get t.2)
def uses {n : ℕ} (ctx : Context n) (kind : Kind) (c : Implication (withTotal ctx).length) :
    List (ℕ × Constraint n) :=
  match kind with
  | .negativeTotal => (c.denominator, total) :: cited ctx c
  | .strictPositiveZero => cited ctx c
def check {n : ℕ} (ctx : Context n) (kind : Kind) (c : Implication (withTotal ctx).length) : Bool :=
  let u := uses ctx kind c
  decide (0 < c.denominator) && QuadraticCertificate.checkClosure (u.map Prod.snd) (u.map Prod.fst)
theorem checkClosure_sound {n : ℕ} (ctx : Context n) (kind : Kind)
    (c : Implication (withTotal ctx).length) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : (∑ i, x i) = 1) (hctx : Valid ctx x)
    (hcheck : check ctx kind c = true) : False := by
  obtain ⟨_, hclose⟩ := Bool.and_eq_true_iff.mp hcheck
  have hT := total_holds x hs
  have hwith : Valid (withTotal ctx) x := by
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · subst a; exact hT
    · exact hctx a h
  have hcit (t) (ht : t ∈ cited ctx c) : Holds t.2 x := by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    exact hwith _ (List.get_mem ..)
  have hu (t) (ht : t ∈ uses ctx kind c) : Holds t.2 x := by
    cases kind with
    | negativeTotal =>
      rcases List.mem_cons.mp ht with h | h
      · subst t; exact hT
      · exact hcit t h
    | strictPositiveZero => exact hcit t ht
  apply QuadraticCertificate.checkClosure_sound _ _ x hx _ hclose
  intro a ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  exact hu t ht
def readClosure {n : ℕ} (ctx : Context n) :
    AffineCodec.Reader (Kind × Implication (withTotal ctx).length) := do
  match ← AffineCodec.readU with
  | 0 => return (.negativeTotal, ← AffineCodec.readImplication _)
  | 1 => return (.strictPositiveZero, ← AffineCodec.readImplication _)
  | _ => AffineCodec.reject
def same {n : ℕ} (a b : Linear n) : Bool := decide (∀ i, a i = b i)
def strengthen {n : ℕ} (a b : Constraint n) : Constraint n :=
  ⟨a.form, a.strict || b.strict⟩
theorem strengthen_holds {n : ℕ} (a b : Constraint n) (x : Fin n → ℝ)
    (eqf : ∀ i, a.form i = b.form i) (ha : Holds a x) (hb : Holds b x) :
    Holds (strengthen a b) x := by
  have he := funext eqf
  unfold Holds at *
  rw [← he] at hb
  cases e1 : a.strict <;> cases e2 : b.strict <;> simp_all only [strengthen,
    Bool.false_or, Bool.true_or, Bool.false_eq_true, if_false, if_true]
def mergeForm {n : ℕ} (d : Constraint n) : Context n → Context n
  | [] => [d]
  | c :: cs => if same c.form d.form then strengthen c d :: cs else c :: mergeForm d cs
theorem merge_valid {n : ℕ} (d : Constraint n) (x : Fin n → ℝ) (hd : Holds d x) :
    ∀ ctx, Valid ctx x → Valid (mergeForm d ctx) x := by
  intro ctx
  induction ctx with
  | nil =>
    intro hc a ha
    have he := List.mem_singleton.mp ha
    subst a; exact hd
  | cons c cs ih =>
    intro hc a ha
    have hhead := hc c (List.mem_cons_self ..)
    have htail : Valid cs x := fun z hz => hc z (List.mem_cons_of_mem _ hz)
    rw [mergeForm] at ha
    split_ifs at ha with h
    · rcases List.mem_cons.mp ha with he | ht
      · subst a; exact strengthen_holds c d x (of_decide_eq_true h) hhead hd
      · exact htail _ ht
    · rcases List.mem_cons.mp ha with he | ht
      · subst a; exact hhead
      · exact ih htail a ht
def pushAfter {n : ℕ} (baseCount : ℕ) (ctx : Context n) (d : Constraint n) : Context n :=
  ctx.take baseCount ++ mergeForm d (ctx.drop baseCount)
theorem push_valid {n : ℕ} (baseCount : ℕ) (ctx : Context n) (d : Constraint n)
    (x : Fin n → ℝ) (hc : Valid ctx x) (hd : Holds d x) :
    Valid (pushAfter baseCount ctx d) x := by
  intro z hz
  rcases List.mem_append.mp hz with hp | hm
  · exact hc z (List.mem_of_mem_take hp)
  · exact merge_valid d x hd _ (fun a ha => hc a (List.mem_of_mem_drop ha)) z hm
def positive {n : ℕ} (ctx : Context n) (l : Linear n) := pushAfter 38 ctx ⟨l, false⟩
def negative {n : ℕ} (ctx : Context n) (l : Linear n) := pushAfter 38 ctx ⟨negLinear l, true⟩
theorem wireSplit {n : ℕ} (ctx : Context n) (l : Linear n) (x : Fin n → ℝ)
    (hc : Valid ctx x) : Valid (positive ctx l) x ∨ Valid (negative ctx l) x := by
  by_cases h : 0 ≤ evalLinear l x
  · left
    apply push_valid 38 ctx _ x hc
    exact h
  · right
    apply push_valid 38 ctx _ x hc
    simpa only [Holds, if_true, evalLinear_neg] using neg_pos.mpr (lt_of_not_ge h)
example : (readClosure ([] : Context 1) [2]).isNone := by decide
end W113Vega13.AffineClosure

namespace W113Vega13.FlatCases
open QuadraticCertificate
open scoped BigOperators
def masks : Fin 13 → ℕ := ![300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392]
def base : Fin 38 → Linear 13 := ![![1,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0,0,0,0,0,1],![2,2,-3,-3,2,-3,2,2,-3,2,2,2,2],![2,2,2,-3,-3,-3,2,2,-3,2,2,2,2],![-3,-3,2,2,2,2,-3,2,2,-3,2,2,2],![-3,2,2,2,-3,2,-3,2,2,-3,2,2,2],![-3,-3,2,2,2,2,2,-3,2,2,-3,2,2],![2,-3,-3,2,2,2,2,-3,2,2,-3,2,2],![2,2,-3,-3,2,2,2,-3,2,2,-3,2,2],![-3,2,2,2,-3,2,-3,2,2,2,2,-3,2],![2,2,2,-3,-3,2,2,2,-3,2,2,-3,2],![2,2,2,2,-3,2,-3,2,-3,2,2,-3,2],![2,-3,-3,2,2,2,2,2,2,2,-3,-3,2],![-3,-3,2,2,2,2,-3,2,2,2,-3,-3,2],![2,2,-3,-3,2,2,2,2,-3,2,-3,-3,2],![2,2,2,2,2,2,-3,2,-3,2,-3,-3,2],![2,2,2,-3,-3,-3,2,2,2,2,2,2,-3],![2,-3,-3,2,2,2,2,-3,2,2,2,2,-3],![2,2,-3,-3,2,-3,2,-3,2,2,2,2,-3],![-3,2,2,2,-3,2,2,2,2,-3,2,2,-3],![2,2,2,2,-3,-3,2,2,2,-3,2,2,-3],![-3,-3,2,2,2,2,2,-3,2,-3,2,2,-3],![2,2,2,2,2,-3,2,-3,2,-3,2,2,-3],![0,0,0,0,0,1,-1,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,-1,0,0,0,0],![0,0,0,0,0,0,0,0,1,-1,0,0,0],![-1,-1,-1,-1,-1,1,1,1,1,1,1,1,1]]
def strict : Fin 38 → Bool := ![false,false,false,false,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false]
def low : Fin 5 → Linear 13 := ![![-39,-39,11,11,11,11,11,11,11,11,11,11,11],![-39,11,11,11,-39,11,11,11,11,11,11,11,11],![11,-39,-39,11,11,11,11,11,11,11,11,11,11],![11,11,-39,-39,11,11,11,11,11,11,11,11,11],![11,11,11,-39,-39,11,11,11,11,11,11,11,11]]
def high : Fin 5 → Linear 13 := ![![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1],![-1,1,1,1,-1,1,-1,1,1,-1,1,-1,-1],![1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1],![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,-1],![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,-1]]
def graph (i j : Fin 13) : Prop := (masks i).testBit j.val = true
instance : DecidableRel graph := fun _ _ => inferInstanceAs (Decidable (_ = true))
def goal (x : Fin 13 → ℝ) : Prop :=
  ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
    25 * AffineSelectors.energy graph s ≤ 1
def bit (cell : ℕ) (i : Fin 5) := cell.testBit (4-i.val)
def region (b : Bool) (i : Fin 5) := if b then high i else low i
def roots (cell : ℕ) (strong : Bool) : Context 13 :=
  ((List.finRange 38).map (fun i => ⟨base i,strict i⟩) ++
    (List.finRange 5).map (fun i => ⟨region (bit cell i) i,false⟩)) ++
    (if strong then ((List.finRange 5).filter (bit cell)).map
      (fun i => ⟨negLinear (low i),false⟩) else [])
def form (ctx : Context 13) (i : Fin ctx.length) : Linear 13 := (ctx.get i).form
theorem form_nonneg {ctx : Context 13} (x : Fin 13 → ℝ) (hc : Valid ctx x)
    (i : Fin ctx.length) : 0 ≤ evalLinear (form ctx i) x := (hc _ (List.get_mem ..)).nonneg
end W113Vega13.FlatCases

namespace W113Vega13
open scoped BigOperators
theorem fill_one_vertex
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (hirrefl : ∀ x, ¬ R x x)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (F : Finset V) (v : V) (hvF : v ∉ F) (m : ℝ)
    (hF_le : (∑ x ∈ F, w x) ≤ m)
    (hFv_ge : m ≤ (∑ x ∈ F, w x) + w v) :
    ∃ s : V → ℝ,
      (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = m ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) =
        (∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0) +
        2 * (m - ∑ x ∈ F, w x) * (∑ x ∈ F, if R x v then w x else 0) := by
  let r : ℝ := m - ∑ x ∈ F, w x
  have hr0 : 0 ≤ r := sub_nonneg.mpr hF_le
  have hr_le : r ≤ w v := by dsimp only [r]; linarith
  let s : V → ℝ := fun z => if z ∈ F then w z else if z = v then r else 0
  refine ⟨s, ?_, ?_, ?_⟩
  · intro z
    dsimp only [s]
    split_ifs
    · exact ⟨hw0 z, le_refl _⟩
    · subst z; exact ⟨hr0, hr_le⟩
    · exact ⟨le_refl 0, hw0 z⟩
  · have hsupp : ∑ z, s z = ∑ z ∈ insert v F, s z := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      simp only [Finset.mem_insert, not_or] at hz
      simp only [s, if_neg hz.2, if_neg hz.1]
    rw [hsupp, Finset.sum_insert hvF]
    have hsv : s v = r := by simp only [s, if_neg hvF, ite_true]
    have hsF : ∑ z ∈ F, s z = ∑ z ∈ F, w z :=
      Finset.sum_congr rfl fun z hz => by simp only [s, if_pos hz]
    rw [hsv, hsF]
    dsimp only [r]
    ring
  · have hsupp_xy : (∑ x, ∑ y, if R x y then s x * s y else 0) =
        ∑ x ∈ insert v F, ∑ y ∈ insert v F, if R x y then s x * s y else 0 := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
      · intro x hx
        have hx' : x ≠ v ∧ x ∉ F := by
          simpa [Finset.mem_sdiff, Finset.mem_insert, not_or] using hx
        refine Finset.sum_eq_zero fun y _ => by
          simp only [s, if_neg hx'.2, if_neg hx'.1, zero_mul, ite_self]
      · intro x _
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        simp only [Finset.mem_insert, not_or] at hy
        simp only [s, if_neg hy.2, if_neg hy.1, mul_zero, ite_self]
    rw [hsupp_xy, Finset.sum_insert hvF]
    simp_rw [Finset.sum_insert hvF]
    rw [Finset.sum_add_distrib, if_neg (hirrefl v), zero_add]
    have hFF : (∑ x ∈ F, ∑ y ∈ F, if R x y then s x * s y else 0) =
        ∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0 :=
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
        simp only [s, if_pos hx, if_pos hy]
    have hFv : (∑ x ∈ F, if R x v then s x * s v else 0) =
        r * (∑ x ∈ F, if R x v then w x else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [s, if_pos hx, if_neg hvF, ite_true]
      split_ifs <;> ring
    have hvF' : (∑ x ∈ F, if R v x then s v * s x else 0) =
        r * (∑ x ∈ F, if R x v then w x else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [hsymm v x, s, if_pos hx, if_neg hvF, ite_true]
      split_ifs <;> ring
    rw [hFF, hFv, hvF']
    dsimp only [r]
    ring
theorem sparse_half_of_full_set_and_one_vertex
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (hirrefl : ∀ x, ¬ R x x)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (F : Finset V) (v : V) (hvF : v ∉ F)
    (hF_le : (∑ x ∈ F, w x) ≤ 1 / 2)
    (hFv_ge : 1 / 2 ≤ (∑ x ∈ F, w x) + w v)
    (hcost : 25 * ((∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0) +
      2 * (1 / 2 - ∑ x ∈ F, w x) * (∑ x ∈ F, if R x v then w x else 0)) ≤ 1) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  obtain ⟨s, hs0, hsm, hsQ⟩ :=
    fill_one_vertex R hsymm hirrefl w hw0 F v hvF (1 / 2) hF_le hFv_ge
  refine ⟨s, hs0, hsm, ?_⟩
  rw [hsQ]
  exact hcost
theorem sparse_half_of_homogeneous_certificate
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (hirrefl : ∀ x, ¬ R x x)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z) (hwsum : (∑ z, w z) = 1)
    (F : Finset V) (v : V) (hvF : v ∉ F)
    (hA : 0 ≤ (∑ z, w z) - 2 * (∑ x ∈ F, w x))
    (hB : 0 ≤ 2 * ((∑ x ∈ F, w x) + w v) - (∑ z, w z))
    (hP : 0 ≤ (∑ z, w z) ^ 2 -
      25 * ((∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0) +
        2 * ((∑ z, w z) / 2 - ∑ x ∈ F, w x) *
          (∑ x ∈ F, if R x v then w x else 0))) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  refine sparse_half_of_full_set_and_one_vertex R hsymm hirrefl w hw0 F v hvF ?_ ?_ ?_
  · rw [hwsum] at hA
    linarith
  · rw [hwsum] at hB
    linarith
  · simpa only [hwsum, one_pow] using (sub_nonneg.mp hP)
end W113Vega13
namespace W113Vega13
open scoped BigOperators
abbrev Vertex := Fin 5 ⊕ Fin 8
abbrev p (i : Fin 5) : Vertex := Sum.inl i
abbrev t (i : Fin 8) : Vertex := Sum.inr i
def Adj (x y : Vertex) : Prop :=
  match x, y with
  | Sum.inl p, Sum.inl q =>
      2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
instance instDecidableAdj : DecidableRel Adj := fun x y => by
  cases x <;> cases y <;> unfold Adj <;> infer_instance
theorem adj_symm (x y : Vertex) : Adj x y ↔ Adj y x := by
  revert x y
  decide
theorem adj_irrefl (x : Vertex) : ¬ Adj x x := by
  revert x
  decide
def independentSet (k : Fin 21) : Finset Vertex :=
  match k.val with
  | 0 => {p 2, p 3, t 0, t 3}
  | 1 => {p 3, p 4, t 0, t 3}
  | 2 => {p 0, p 1, t 1, t 4}
  | 3 => {p 0, p 4, t 1, t 4}
  | 4 => {p 0, p 1, t 2, t 5}
  | 5 => {p 1, p 2, t 2, t 5}
  | 6 => {p 2, p 3, t 2, t 5}
  | 7 => {p 0, p 4, t 1, t 6}
  | 8 => {p 3, p 4, t 3, t 6}
  | 9 => {p 4, t 1, t 3, t 6}
  | 10 => {p 1, p 2, t 5, t 6}
  | 11 => {p 0, p 1, t 1, t 5, t 6}
  | 12 => {p 2, p 3, t 3, t 5, t 6}
  | 13 => {t 1, t 3, t 5, t 6}
  | 14 => {p 3, p 4, t 0, t 7}
  | 15 => {p 1, p 2, t 2, t 7}
  | 16 => {p 2, p 3, t 0, t 2, t 7}
  | 17 => {p 0, p 4, t 4, t 7}
  | 18 => {p 4, t 0, t 4, t 7}
  | 19 => {p 0, p 1, t 2, t 4, t 7}
  | _ => {t 0, t 2, t 4, t 7}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem independentSet_independent (k : Fin 21) :
    ∀ x ∈ independentSet k, ∀ y ∈ independentSet k, ¬ Adj x y := by
  revert k
  decide
theorem independent_form_pos (w : Vertex → ℝ) (hwsum : (∑ z, w z) = 1)
    (hI : ∀ I : Finset Vertex,
      (∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) → (∑ z ∈ I, w z) < 2 / 5)
    (k : Fin 21) :
    0 < 2 * (∑ z, w z) - 5 * (∑ z ∈ independentSet k, w z) := by
  have hk := hI (independentSet k) (independentSet_independent k)
  rw [hwsum]
  linarith
theorem independent_form_nonneg (w : Vertex → ℝ) (hwsum : (∑ z, w z) = 1)
    (hI : ∀ I : Finset Vertex,
      (∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) → (∑ z ∈ I, w z) < 2 / 5)
    (k : Fin 21) :
    0 ≤ 2 * (∑ z, w z) - 5 * (∑ z ∈ independentSet k, w z) :=
  le_of_lt (independent_form_pos w hwsum hI k)
theorem pentagon_light_nonneg (w : Vertex → ℝ) (hwsum : (∑ z, w z) = 1)
    (hP : (∑ i : Fin 5, w (p i)) ≤ 1 / 2) :
    0 ≤ (∑ z, w z) - 2 * (∑ i : Fin 5, w (p i)) := by
  rw [hwsum]
  linarith
theorem sum_weights (w : Vertex → ℝ) :
    (∑ z, w z) =
      w (p 0) + w (p 1) + w (p 2) + w (p 3) + w (p 4) +
      w (t 0) + w (t 1) + w (t 2) + w (t 3) + w (t 4) +
      w (t 5) + w (t 6) + w (t 7) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_succ]
  ring
end W113Vega13
namespace W113Vega13
open scoped BigOperators
theorem crown_quadratic_identity
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (f g h : V → ℝ)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (a : ℝ) :
    (∑ x, ∑ y, if R x y then
      (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) =
      a ^ 2 * (∑ x, ∑ y, if R x y then (g x + h x) * (g y + h y) else 0) := by
  have hp (x y : V) :
      (if R x y then
        (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) =
        a ^ 2 * (if R x y then (g x + h x) * (g y + h y) else 0) := by
    by_cases hxy : R x y
    · rw [if_pos hxy, if_pos hxy]
      obtain ⟨hff, hfg, hfh, hgf, hhf, _, _⟩ := hz x y hxy
      calc
        _ = f x * f y + a * (f x * g y) + a * (f x * h y) +
            a * (g x * f y) + a * (h x * f y) +
            a ^ 2 * ((g x + h x) * (g y + h y)) := by ring
        _ = _ := by rw [hff, hfg, hfh, hgf, hhf]; ring
    · simp only [if_neg hxy, mul_zero]
  calc
    _ = ∑ x, ∑ y, a ^ 2 * (if R x y then (g x + h x) * (g y + h y) else 0) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hp x y
    _ = _ := by simp only [Finset.mul_sum]
theorem crown_quadratic_bound
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (f g h : V → ℝ) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (a : ℝ) :
    (∑ x, ∑ y, if R x y then
      (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) ≤
      2 * a ^ 2 * (∑ x, g x) * (∑ x, h x) := by
  have hp (x y : V) :
      (if R x y then
        (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) ≤
        a ^ 2 * (g x * h y + h x * g y) := by
    by_cases hxy : R x y
    · rw [if_pos hxy]
      obtain ⟨hff, hfg, hfh, hgf, hhf, hgg, hhh⟩ := hz x y hxy
      have heq : (f x + a * g x + a * h x) * (f y + a * g y + a * h y) =
          f x * f y + a * (f x * g y) + a * (f x * h y) +
          a * (g x * f y) + a * (h x * f y) + a ^ 2 * (g x * g y) +
          a ^ 2 * (h x * h y) + a ^ 2 * (g x * h y + h x * g y) := by ring
      rw [heq, hff, hfg, hfh, hgf, hhf, hgg, hhh]
      simp
    · rw [if_neg hxy]
      exact mul_nonneg (sq_nonneg a)
        (add_nonneg (mul_nonneg (hg x) (hh y)) (mul_nonneg (hh x) (hg y)))
  calc
    _ ≤ ∑ x, ∑ y, a ^ 2 * (g x * h y + h x * g y) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hp x y
    _ = a ^ 2 * ((∑ x, g x) * (∑ y, h y) + (∑ x, h x) * (∑ y, g y)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1 <;> rw [Finset.sum_comm]
    _ = _ := by ring
theorem scaled_crown_functions
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (w f g h : V → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (hdom : ∀ x, f x + g x + h x ≤ w x)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (hcore : (∑ x, f x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x, f x) + (∑ x, g x) + (∑ x, h x)) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) ≤
        (1 / 2 - ∑ x, f x) ^ 2 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) =
        ((1 / 2 - ∑ x, f x) / ((∑ x, g x) + (∑ x, h x))) ^ 2 *
          (∑ x, ∑ y, if R x y then (g x + h x) * (g y + h y) else 0) := by
  let u : ℝ := ∑ x, f x
  let b : ℝ := ∑ x, g x
  let c : ℝ := ∑ x, h x
  let z : ℝ := b + c
  let r : ℝ := 1 / 2 - u
  let a : ℝ := r / z
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun x _ => hg x
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun x _ => hh x
  have hz0 : 0 ≤ z := add_nonneg hb0 hc0
  have hr0 : 0 ≤ r := sub_nonneg.mpr hcore
  have hrz : r ≤ z := by dsimp only [r, z, u, b, c]; linarith
  have ha0 : 0 ≤ a := div_nonneg hr0 hz0
  have ha1 : a ≤ 1 := by
    by_cases hz' : z = 0
    · simp [a, hz']
    · exact (div_le_one (lt_of_le_of_ne hz0 (Ne.symm hz'))).mpr hrz
  have haz : a * z = r := by
    by_cases hz' : z = 0
    · have hr' : r = 0 := le_antisymm (by simpa [hz'] using hrz) hr0
      simp [a, hz', hr']
    · exact div_mul_cancel₀ r hz'
  let s : V → ℝ := fun x => f x + a * g x + a * h x
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro x
    have hag : a * g x ≤ g x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (hg x)
    have hah : a * h x ≤ h x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (hh x)
    refine ⟨add_nonneg (add_nonneg (hf x) (mul_nonneg ha0 (hg x)))
      (mul_nonneg ha0 (hh x)), ?_⟩
    exact le_trans (add_le_add (add_le_add (le_refl (f x)) hag) hah) (hdom x)
  · have hsum : (∑ x, s x) = u + a * b + a * c := by
      simp only [s, u, b, c, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum]
    dsimp only [z, r] at haz
    nlinarith only [haz]
  · have hquad := crown_quadratic_bound R f g h hg hh hz a
    change (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 2 * a ^ 2 * b * c at hquad
    have hbc : 2 * b * c ≤ (b + c) ^ 2 / 2 := by nlinarith [sq_nonneg (b - c)]
    calc
      _ ≤ 2 * a ^ 2 * b * c := hquad
      _ ≤ a ^ 2 * z ^ 2 / 2 := by
        have hm := mul_le_mul_of_nonneg_left hbc (sq_nonneg a)
        dsimp only [z]
        nlinarith only [hm]
      _ = (a * z) ^ 2 / 2 := by ring
      _ = r ^ 2 / 2 := by rw [haz]
      _ = _ := rfl
  · exact crown_quadratic_identity R f g h hz a
def restrictWeights {V : Type*} [DecidableEq V] (F : Finset V) (w : V → ℝ) : V → ℝ :=
  fun x => if x ∈ F then w x else 0
theorem restrictWeights_nonneg {V : Type*} [DecidableEq V]
    (F : Finset V) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (x : V) :
    0 ≤ restrictWeights F w x := by
  unfold restrictWeights
  split_ifs <;> first | exact hw x | exact le_refl 0
theorem restrictWeights_sum {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset V) (w : V → ℝ) :
    (∑ x, restrictWeights F w x) = ∑ x ∈ F, w x := by
  calc
    _ = ∑ x ∈ F, restrictWeights F w x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [restrictWeights, if_neg hx]
    _ = _ := Finset.sum_congr rfl fun x hx => by simp only [restrictWeights, if_pos hx]
theorem restrictWeights_mul_zero {V : Type*} [DecidableEq V]
    (R : V → V → Prop) (F G : Finset V)
    (hFG : ∀ x ∈ F, ∀ y ∈ G, ¬ R x y) (w : V → ℝ)
    (x y : V) (hxy : R x y) :
    restrictWeights F w x * restrictWeights G w y = 0 := by
  by_cases hx : x ∈ F
  · by_cases hy : y ∈ G
    · exact False.elim (hFG x hx y hy hxy)
    · simp only [restrictWeights, if_neg hy, mul_zero]
  · simp only [restrictWeights, if_neg hx, zero_mul]
theorem scaled_crown
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (I A B : Finset V)
    (hIA : Disjoint I A) (hIB : Disjoint I B) (hAB : Disjoint A B)
    (hI : ∀ x ∈ I, ∀ y ∈ I ∪ A ∪ B, ¬ R x y)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ R x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ R x y)
    (hcore : (∑ x ∈ I, w x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x ∈ I, w x) + (∑ x ∈ A, w x) + (∑ x ∈ B, w x)) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) ≤
        (1 / 2 - ∑ x ∈ I, w x) ^ 2 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) =
        ((1 / 2 - ∑ x ∈ I, w x) / ((∑ x ∈ A, w x) + (∑ x ∈ B, w x))) ^ 2 *
          (∑ x, ∑ y, if R x y then
            (restrictWeights A w x + restrictWeights B w x) *
            (restrictWeights A w y + restrictWeights B w y) else 0) := by
  have hII' : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inl (Or.inl hy))
  have hIA' : ∀ x ∈ I, ∀ y ∈ A, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inl (Or.inr hy))
  have hIB' : ∀ x ∈ I, ∀ y ∈ B, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inr hy)
  have hAI' : ∀ x ∈ A, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy hxy
    exact hIA' y hy x hx ((hsymm x y).mp hxy)
  have hBI' : ∀ x ∈ B, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy hxy
    exact hIB' y hy x hx ((hsymm x y).mp hxy)
  have hdom (x : V) :
      restrictWeights I w x + restrictWeights A w x + restrictWeights B w x ≤ w x := by
    by_cases hi : x ∈ I
    · have ha : x ∉ A := fun ha => Finset.disjoint_left.mp hIA hi ha
      have hb : x ∉ B := fun hb => Finset.disjoint_left.mp hIB hi hb
      simp only [restrictWeights, if_pos hi, if_neg ha, if_neg hb, add_zero, le_refl]
    · by_cases ha : x ∈ A
      · have hb : x ∉ B := fun hb => Finset.disjoint_left.mp hAB ha hb
        simp only [restrictWeights, if_neg hi, if_pos ha, if_neg hb, zero_add, add_zero, le_refl]
      · by_cases hb : x ∈ B
        · simp only [restrictWeights, if_neg hi, if_neg ha, if_pos hb, zero_add, le_refl]
        · simpa only [restrictWeights, if_neg hi, if_neg ha, if_neg hb, zero_add] using hw x
  have hzero (x y : V) (hxy : R x y) :=
    And.intro (restrictWeights_mul_zero R I I hII' w x y hxy)
      (And.intro (restrictWeights_mul_zero R I A hIA' w x y hxy)
      (And.intro (restrictWeights_mul_zero R I B hIB' w x y hxy)
      (And.intro (restrictWeights_mul_zero R A I hAI' w x y hxy)
      (And.intro (restrictWeights_mul_zero R B I hBI' w x y hxy)
      (And.intro (restrictWeights_mul_zero R A A hA w x y hxy)
        (restrictWeights_mul_zero R B B hB w x y hxy))))))
  have hs := scaled_crown_functions R w (restrictWeights I w) (restrictWeights A w)
    (restrictWeights B w) (restrictWeights_nonneg I w hw) (restrictWeights_nonneg A w hw)
    (restrictWeights_nonneg B w hw) hdom hzero
    (by simpa only [restrictWeights_sum] using hcore)
    (by simpa only [restrictWeights_sum] using hcover)
  simpa only [restrictWeights_sum] using hs
theorem scaled_crown_sparse_half
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (I A B : Finset V)
    (hIA : Disjoint I A) (hIB : Disjoint I B) (hAB : Disjoint A B)
    (hI : ∀ x ∈ I, ∀ y ∈ I ∪ A ∪ B, ¬ R x y)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ R x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ R x y)
    (hcore : (∑ x ∈ I, w x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x ∈ I, w x) + (∑ x ∈ A, w x) + (∑ x ∈ B, w x))
    (hcost : (1 / 2 - ∑ x ∈ I, w x) ^ 2 / 2 ≤ 1 / 25) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  obtain ⟨s, hs0, hsm, hsQ, _⟩ :=
    scaled_crown R hsymm w hw I A B hIA hIB hAB hI hA hB hcore hcover
  refine ⟨s, hs0, hsm, ?_⟩
  linarith
end W113Vega13
namespace W113Vega13
open scoped BigOperators
structure Admissible (w : Vertex → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ w z
  mass : (∑ z, w z) = 1
  p4_pos : 0 < w (p 4)
  sym10 : w (t 1) ≤ w (t 0)
  sym30 : w (t 3) ≤ w (t 0)
  sym43 : w (t 4) ≤ w (t 3)
  pentagon : (∑ i : Fin 5, w (p i)) ≤ 1 / 2
  dense : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0)
  independent : ∀ I : Finset Vertex,
    (∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) → (∑ z ∈ I, w z) < 2 / 5
def SparseHalf (w : Vertex → ℝ) : Prop :=
  ∃ s : Vertex → ℝ,
    (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
    25 * (∑ x, ∑ y, if Adj x y then s x * s y else 0) ≤ 1
theorem quadratic_eq_classical (w : Vertex → ℝ) :
    (∑ x, ∑ y, if Adj x y then w x * w y else 0) =
      ∑ x, ∑ y, @ite ℝ (Adj x y) (Classical.propDecidable (Adj x y))
        (w x * w y) 0 := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : Adj x y
  · simp only [if_pos hxy]
  · simp only [if_neg hxy]
def FullSetCertificate (w : Vertex → ℝ) : Prop :=
  ∃ (F : Finset Vertex) (v : Vertex), v ∉ F ∧
    0 ≤ (∑ z, w z) - 2 * (∑ x ∈ F, w x) ∧
    0 ≤ 2 * ((∑ x ∈ F, w x) + w v) - (∑ z, w z) ∧
    0 ≤ (∑ z, w z) ^ 2 -
      25 * ((∑ x ∈ F, ∑ y ∈ F, if Adj x y then w x * w y else 0) +
        2 * ((∑ z, w z) / 2 - ∑ x ∈ F, w x) *
          (∑ x ∈ F, if Adj x v then w x else 0))
theorem sparse_half_of_certificate (w : Vertex → ℝ) (ha : Admissible w)
    (hc : FullSetCertificate w) : SparseHalf w := by
  obtain ⟨F, v, hvF, hA, hB, hP⟩ := hc
  exact sparse_half_of_homogeneous_certificate Adj adj_symm adj_irrefl
    w ha.nonneg ha.mass F v hvF hA hB hP
theorem h1_of_sparse_half
    (solve : ∀ w : Vertex → ℝ, Admissible w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  intro w hw0 hsum hp4 h10 h30 h43 hP hQ hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hQ
  obtain ⟨s, hs0, hsum', hcost⟩ :=
    solve w ⟨hw0, hsum, hp4, h10, h30, h43, hP, hQ', hI⟩
  refine ⟨s, hs0, hsum', ?_⟩
  rw [quadratic_eq_classical] at hcost
  exact hcost
end W113Vega13

namespace W113Vega13.FlatTransport
open scoped BigOperators
open W113Vega13.AffineSelectors
theorem energy_transport {V U : Type*} [Fintype V] [Fintype U]
    (e : V ≃ U) (R : V → V → Prop) [DecidableRel R]
    (S : U → U → Prop) [DecidableRel S] (h : ∀ v u, R v u ↔ S (e v) (e u))
    (t : U → ℝ) : energy R (fun v => t (e v)) = energy S t := by
  let f (i j : U) : ℝ := if S i j then t i * t j else 0
  calc
    _ = ∑ v : V, ∑ u : V, f (e v) (e u) := by
      unfold energy
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      simp only [f, h v u]
    _ = ∑ v : V, ∑ j : U, f (e v) j :=
      Finset.sum_congr rfl fun v _ => e.sum_comp (f (e v))
    _ = _ := e.sum_comp (fun i : U => ∑ j : U, f i j)
theorem sparse_half_transport {V U : Type*} [Fintype V] [Fintype U]
    (e : V ≃ U) (R : V → V → Prop) [DecidableRel R]
    (S : U → U → Prop) [DecidableRel S] (h : ∀ v u, R v u ↔ S (e v) (e u))
    (w : V → ℝ)
    (hs : ∃ t : U → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w (e.symm i)) ∧
      (∑ i, t i) = 1/2 ∧ 25 * energy S t ≤ 1) :
    ∃ s : V → ℝ, (∀ v, 0 ≤ s v ∧ s v ≤ w v) ∧
      (∑ v, s v) = 1/2 ∧ 25 * energy R s ≤ 1 := by
  obtain ⟨t, ht, htMass, htCost⟩ := hs
  exact ⟨fun v => t (e v), fun v => by simpa only [e.symm_apply_apply] using ht (e v),
    (e.sum_comp t).trans htMass, by rwa [energy_transport e R S h t]⟩
end W113Vega13.FlatTransport

namespace W113Vega13.FlatVega
open scoped BigOperators
open AffineSelectors
def masks : Fin 13 → ℕ := ![300, 312, 593, 579, 1158, 3139, 4268, 2384, 4739, 3340, 4656, 4768, 3392]
def graph (i j : Fin 13) : Prop := (masks i).testBit j.val = true
instance : DecidableRel graph := fun _ _ => inferInstanceAs (Decidable (_ = true))
abbrev flatten : Vertex ≃ Fin 13 := finSumFinEquiv
def weights (w : Vertex → ℝ) (i : Fin 13) : ℝ := w (flatten.symm i)
set_option maxRecDepth 100000 in
theorem graph_agrees (v u : Vertex) : Adj v u ↔ graph (flatten v) (flatten u) := by
  revert v u
  decide +kernel
theorem weights_mass (w : Vertex → ℝ) (h : Admissible w) : (∑ i, weights w i) = 1 :=
  (flatten.symm.sum_comp w).trans h.mass
theorem sparse_half_of_flat (w : Vertex → ℝ)
    (hs : ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ weights w i) ∧
      (∑ i, s i) = 1/2 ∧ 25 * energy graph s ≤ 1) : SparseHalf w :=
  FlatTransport.sparse_half_transport flatten Adj graph graph_agrees w hs
end W113Vega13.FlatVega

namespace W113Vega13
open scoped BigOperators
theorem exists_positive_weight_nonneg
    {ι : Type*} [Fintype ι] (a r : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hsum : (∑ i, a i) = 1)
    (hmix : 0 ≤ ∑ i, a i * r i) :
    ∃ i, 0 < a i ∧ 0 ≤ r i := by
  classical
  by_contra h
  have hr (i : ι) (hi : 0 < a i) : r i < 0 :=
    lt_of_not_ge fun hi' => h ⟨i, hi, hi'⟩
  have hterm (i : ι) : a i * r i ≤ 0 := by
    by_cases hi : a i = 0
    · simp only [hi, zero_mul, le_refl]
    · have hi' : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hi)
      exact le_of_lt (mul_neg_of_pos_of_neg hi' (hr i hi'))
  have hex : ∃ i, 0 < a i := by
    by_contra hpos
    have hi (i : ι) : a i ≤ 0 := le_of_not_gt fun hi' => hpos ⟨i, hi'⟩
    have hz : (∑ i, a i) ≤ 0 := Finset.sum_nonpos fun i _ => hi i
    rw [hsum] at hz
    linarith
  obtain ⟨i, hi⟩ := hex
  have hneg : (∑ j, a j * r j) < ∑ _j : ι, (0 : ℝ) := by
    apply Finset.sum_lt_sum
    · intro j _
      exact hterm j
    · exact ⟨i, Finset.mem_univ i, mul_neg_of_pos_of_neg hi (hr i hi)⟩
  have hneg' : (∑ j, a j * r j) < 0 := by simpa only [Finset.sum_const_zero] using hneg
  exact (not_lt_of_ge hmix) hneg'
noncomputable def endpointMargin (w : Vertex → ℝ) (F : Finset Vertex) (v : Vertex) : ℝ :=
  (∑ z, w z) ^ 2 -
    25 * ((∑ x ∈ F, ∑ y ∈ F, if Adj x y then w x * w y else 0) +
      2 * ((∑ z, w z) / 2 - ∑ x ∈ F, w x) *
        (∑ x ∈ F, if Adj x v then w x else 0))
theorem sparse_half_of_endpoint_mixture
    {ι : Type*} [Fintype ι]
    (w : Vertex → ℝ) (hw : Admissible w)
    (F : ι → Finset Vertex) (v : ι → Vertex) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hasum : (∑ i, a i) = 1)
    (hvF : ∀ i, v i ∉ F i)
    (hA : ∀ i, 0 ≤ (∑ z, w z) - 2 * (∑ x ∈ F i, w x))
    (hB : ∀ i, 0 ≤ 2 * ((∑ x ∈ F i, w x) + w (v i)) - (∑ z, w z))
    (hmix : 0 ≤ ∑ i, a i * endpointMargin w (F i) (v i)) : SparseHalf w := by
  obtain ⟨i, _, hi⟩ :=
    exists_positive_weight_nonneg a (fun i => endpointMargin w (F i) (v i)) ha hasum hmix
  exact sparse_half_of_certificate w hw ⟨F i, v i, hvF i, hA i, hB i, hi⟩
end W113Vega13

namespace W113Vega13.GraphMatrixBridge
open W113Vega13
open W113Vega13.QuadraticCertificate
open scoped BigOperators
abbrev indexEquiv : Vertex ≃ Fin 13 := finSumFinEquiv
def coordinates (w : Vertex → ℝ) : Fin 13 → ℝ := fun i => w (indexEquiv.symm i)
def ones : Linear 13 := fun _ => 1
def indicator (F : Finset Vertex) : Linear 13 :=
  fun i => if indexEquiv.symm i ∈ F then 1 else 0
def gap (F : Finset Vertex) : Linear 13 := fun i => 1 - 2 * indicator F i
def neighbors (F : Finset Vertex) (v : Vertex) : Linear 13 :=
  fun i => if indexEquiv.symm i ∈ F ∧ Adj (indexEquiv.symm i) v then 1 else 0
def edges (F : Finset Vertex) : Quadratic 13 :=
  fun i j => if indexEquiv.symm i ∈ F ∧ indexEquiv.symm j ∈ F ∧
    Adj (indexEquiv.symm i) (indexEquiv.symm j) then 1 else 0
def endpoint (F : Finset Vertex) (v : Vertex) : Quadratic 13 :=
  sub (outer ones ones) (scale 25 (add (edges F) (outer (gap F) (neighbors F v))))
theorem eval_reindex (f : Vertex → ℝ) :
    (∑ i : Fin 13, f (indexEquiv.symm i)) = ∑ x, f x :=
  indexEquiv.symm.sum_comp f
theorem eval_ones (w : Vertex → ℝ) :
    evalLinear ones (coordinates w) = ∑ x, w x := by
  simpa only [evalLinear, ones, Int.cast_one, one_mul, coordinates] using eval_reindex w
theorem eval_indicator (w : Vertex → ℝ) (F : Finset Vertex) :
    evalLinear (indicator F) (coordinates w) = ∑ x ∈ F, w x := by
  calc
    _ = ∑ i : Fin 13, if indexEquiv.symm i ∈ F then w (indexEquiv.symm i) else 0 := by
      unfold evalLinear indicator coordinates
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    _ = ∑ x : Vertex, if x ∈ F then w x else 0 := eval_reindex (fun x : Vertex => if x ∈ F then w x else 0)
    _ = _ := by simp
theorem eval_gap (w : Vertex → ℝ) (F : Finset Vertex) :
    evalLinear (gap F) (coordinates w) = (∑ x, w x) - 2 * (∑ x ∈ F, w x) := by
  rw [← eval_ones, ← eval_indicator]
  simp only [evalLinear, gap, ones, Int.cast_sub, Int.cast_mul, Int.cast_one,
    Int.cast_ofNat, sub_mul, one_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem eval_neighbors (w : Vertex → ℝ) (F : Finset Vertex) (v : Vertex) :
    evalLinear (neighbors F v) (coordinates w) =
    ∑ x ∈ F, if Adj x v then w x else 0 := by
  calc
    _ = ∑ i : Fin 13, if indexEquiv.symm i ∈ F then
          (if Adj (indexEquiv.symm i) v then w (indexEquiv.symm i) else 0) else 0 := by
      unfold evalLinear neighbors coordinates
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hF : indexEquiv.symm i ∈ F <;> by_cases hA : Adj (indexEquiv.symm i) v <;>
        simp [hF, hA]
    _ = ∑ x : Vertex, if x ∈ F then (if Adj x v then w x else 0) else 0 :=
      eval_reindex (fun x : Vertex => if x ∈ F then (if Adj x v then w x else 0) else 0)
    _ = _ := by simp
theorem eval_edges (w : Vertex → ℝ) (F : Finset Vertex) :
    eval (edges F) (coordinates w) =
      ∑ x ∈ F, ∑ y ∈ F, if Adj x y then w x * w y else 0 := by
  let f : Vertex → Vertex → ℝ := fun x y =>
    if x ∈ F then (if y ∈ F then (if Adj x y then w x * w y else 0) else 0) else 0
  calc
    _ = ∑ i : Fin 13, ∑ j : Fin 13, f (indexEquiv.symm i) (indexEquiv.symm j) := by
      unfold eval edges coordinates
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : indexEquiv.symm i ∈ F <;> by_cases hj : indexEquiv.symm j ∈ F <;>
        by_cases ha : Adj (indexEquiv.symm i) (indexEquiv.symm j) <;> simp [f, hi, hj, ha]
    _ = ∑ i : Fin 13, ∑ y : Vertex, f (indexEquiv.symm i) y :=
      Finset.sum_congr rfl fun i _ => eval_reindex (f (indexEquiv.symm i))
    _ = ∑ x : Vertex, ∑ y : Vertex, f x y := eval_reindex (fun x : Vertex => ∑ y : Vertex, f x y)
    _ = _ := by
      calc
        _ = ∑ x : Vertex, if x ∈ F then
              (∑ y ∈ F, if Adj x y then w x * w y else 0) else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ F <;> simp [f, hx]
        _ = _ := by simp
theorem eval_endpoint (w : Vertex → ℝ) (F : Finset Vertex) (v : Vertex) :
    eval (endpoint F v) (coordinates w) = endpointMargin w F v := by
  rw [endpoint, eval_sub, eval_outer, eval_scale, eval_add, eval_edges, eval_outer,
    eval_ones, eval_gap, eval_neighbors]
  unfold endpointMargin
  push_cast
  ring
end W113Vega13.GraphMatrixBridge

namespace W113Vega13.CanonicalForms
open scoped BigOperators
open QuadraticCertificate
def subtract (a b : Linear 13) : Linear 13 := fun i => a i - b i
def times (d : ℤ) (a : Linear 13) : Linear 13 := fun i => d * a i
theorem eval_subtract (a b : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (subtract a b) x = evalLinear a x - evalLinear b x := by
  simp only [evalLinear, subtract, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
theorem eval_times (d : ℤ) (a : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (times d a) x = (d : ℝ) * evalLinear a x := by
  simp only [evalLinear, times, Int.cast_mul, mul_assoc, Finset.mul_sum]
def massAt (u : Vertex) : Linear 13 := GraphMatrixBridge.indicator {u}
theorem eval_massAt (w : Vertex → ℝ) (u : Vertex) :
    evalLinear (massAt u) (GraphMatrixBridge.coordinates w) = w u := by
  simpa only [massAt, Finset.sum_singleton] using GraphMatrixBridge.eval_indicator w {u}
def pentagon : Finset Vertex := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
theorem pentagon_sum (w : Vertex → ℝ) :
    (∑ z ∈ pentagon, w z) = ∑ i : Fin 5, w (p i) := by
  simp only [pentagon, Finset.sum_map, Function.Embedding.coeFn_mk, p]
def coordinate (i : Fin 13) : Constraint 13 :=
  ⟨massAt (GraphMatrixBridge.indexEquiv.symm i), decide (i = 4)⟩
def independence (k : Fin 21) : Constraint 13 :=
  ⟨subtract (times 2 GraphMatrixBridge.ones) (times 5 (GraphMatrixBridge.indicator (independentSet k))), true⟩
def symmetry (a b : Fin 8) : Constraint 13 := ⟨subtract (massAt (t a)) (massAt (t b)), false⟩
def pentagonLight : Constraint 13 :=
  ⟨subtract GraphMatrixBridge.ones (times 2 (GraphMatrixBridge.indicator pentagon)), false⟩
def semantic (k : Fin 38) : Constraint 13 :=
  if h : k.val < 13 then coordinate ⟨k.val, h⟩
  else if h' : k.val < 34 then independence ⟨k.val - 13, by omega⟩
  else match k.val with
    | 34 => symmetry 0 1
    | 35 => symmetry 0 3
    | 36 => symmetry 3 4
    | _ => pentagonLight
theorem coordinate_holds (w : Vertex → ℝ) (hw : Admissible w) (i : Fin 13) :
    Holds (coordinate i) (GraphMatrixBridge.coordinates w) := by
  by_cases hi : i = 4
  · subst i
    have hv : GraphMatrixBridge.indexEquiv.symm (4 : Fin 13) = p 4 := by decide
    simpa only [Holds, coordinate, decide_true, if_true, eval_massAt, hv] using hw.p4_pos
  · simpa only [Holds, coordinate, decide_eq_false hi, Bool.false_eq_true, if_false,
      eval_massAt] using hw.nonneg (GraphMatrixBridge.indexEquiv.symm i)
theorem independence_holds (w : Vertex → ℝ) (hw : Admissible w) (k : Fin 21) :
    Holds (independence k) (GraphMatrixBridge.coordinates w) := by
  simpa only [Holds, independence, if_true, eval_subtract, eval_times, Int.cast_ofNat,
    GraphMatrixBridge.eval_ones, GraphMatrixBridge.eval_indicator] using
    independent_form_pos w hw.mass hw.independent k
theorem symmetry_holds (w : Vertex → ℝ) (a b : Fin 8) (hab : w (t b) ≤ w (t a)) :
    Holds (symmetry a b) (GraphMatrixBridge.coordinates w) := by
  simpa only [Holds, symmetry, Bool.false_eq_true, if_false, eval_subtract, eval_massAt] using
    (sub_nonneg.mpr hab)
theorem pentagonLight_holds (w : Vertex → ℝ) (hw : Admissible w) :
    Holds pentagonLight (GraphMatrixBridge.coordinates w) := by
  simpa only [Holds, pentagonLight, Bool.false_eq_true, if_false, eval_subtract, eval_times, Int.cast_ofNat,
    GraphMatrixBridge.eval_indicator, GraphMatrixBridge.eval_ones, pentagon_sum] using
    pentagon_light_nonneg w hw.mass hw.pentagon
theorem semantic_holds (w : Vertex → ℝ) (hw : Admissible w) (k : Fin 38) :
    Holds (semantic k) (GraphMatrixBridge.coordinates w) := by
  unfold semantic
  split_ifs with h h'
  · exact coordinate_holds w hw _
  · exact independence_holds w hw _
  · have ht : k.val = 34 ∨ k.val = 35 ∨ k.val = 36 ∨ k.val = 37 := by omega
    rcases ht with ha | hb | hc | hd
    · simpa only [ha] using symmetry_holds w 0 1 hw.sym10
    · simpa only [hb] using symmetry_holds w 0 3 hw.sym30
    · simpa only [hc] using symmetry_holds w 3 4 hw.sym43
    · simpa only [hd] using pentagonLight_holds w hw
def literalForms : Fin 38 → Linear 13 :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![2, 2, -3, -3, 2, -3, 2, 2, -3, 2, 2, 2, 2],
    ![2, 2, 2, -3, -3, -3, 2, 2, -3, 2, 2, 2, 2],
    ![-3, -3, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2, 2],
    ![-3, 2, 2, 2, -3, 2, -3, 2, 2, -3, 2, 2, 2],
    ![-3, -3, 2, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2],
    ![2, -3, -3, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2],
    ![2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3, 2, 2],
    ![-3, 2, 2, 2, -3, 2, -3, 2, 2, 2, 2, -3, 2],
    ![2, 2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3, 2],
    ![2, 2, 2, 2, -3, 2, -3, 2, -3, 2, 2, -3, 2],
    ![2, -3, -3, 2, 2, 2, 2, 2, 2, 2, -3, -3, 2],
    ![-3, -3, 2, 2, 2, 2, -3, 2, 2, 2, -3, -3, 2],
    ![2, 2, -3, -3, 2, 2, 2, 2, -3, 2, -3, -3, 2],
    ![2, 2, 2, 2, 2, 2, -3, 2, -3, 2, -3, -3, 2],
    ![2, 2, 2, -3, -3, -3, 2, 2, 2, 2, 2, 2, -3],
    ![2, -3, -3, 2, 2, 2, 2, -3, 2, 2, 2, 2, -3],
    ![2, 2, -3, -3, 2, -3, 2, -3, 2, 2, 2, 2, -3],
    ![-3, 2, 2, 2, -3, 2, 2, 2, 2, -3, 2, 2, -3],
    ![2, 2, 2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3],
    ![-3, -3, 2, 2, 2, 2, 2, -3, 2, -3, 2, 2, -3],
    ![2, 2, 2, 2, 2, -3, 2, -3, 2, -3, 2, 2, -3],
    ![0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
    ![-1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1]]
def strictFlag (k : Fin 38) : Bool := decide (k = 4 ∨ (13 ≤ k.val ∧ k.val < 34))
def raw (k : Fin 38) : Constraint 13 := ⟨literalForms k, strictFlag k⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem literal_coefficients (k : Fin 38) (i : Fin 13) :
    (raw k).form i = (semantic k).form i := by
  revert k i
  decide +kernel
theorem literal_strictness (k : Fin 38) : (raw k).strict = (semantic k).strict := by
  revert k
  decide +kernel
theorem raw_holds (w : Vertex → ℝ) (hw : Admissible w) (k : Fin 38) :
    Holds (raw k) (GraphMatrixBridge.coordinates w) := by
  unfold Holds
  rw [literal_strictness, show (raw k).form = (semantic k).form from funext (literal_coefficients k)]
  exact semantic_holds w hw k
def baseContext : Context 13 := (List.finRange 38).map raw
theorem base_valid (w : Vertex → ℝ) (hw : Admissible w) :
    Valid baseContext (GraphMatrixBridge.coordinates w) := by
  intro c hc
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
  exact raw_holds w hw k
end W113Vega13.CanonicalForms

namespace W113Vega13
open scoped BigOperators
def crownI (k : Fin 5) : Finset Vertex :=
  match k.val with
  | 0 => {p 0, p 1}
  | 1 => {p 1, p 2}
  | 2 => {p 2, p 3}
  | 3 => {p 3, p 4}
  | _ => {p 4, p 0}
def crownA (k : Fin 5) : Finset Vertex :=
  match k.val with
  | 0 => {t 2, t 4, t 7}
  | 1 => {t 2, t 7}
  | 2 => {t 0, t 2, t 7}
  | 3 => {t 0, t 7}
  | _ => {t 4, t 7}
def crownB (k : Fin 5) : Finset Vertex :=
  match k.val with
  | 0 => {t 1, t 5, t 6}
  | 1 => {t 5, t 6}
  | 2 => {t 3, t 5, t 6}
  | 3 => {t 3, t 6}
  | _ => {t 1, t 6}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem crown_properties (k : Fin 5) :
    Disjoint (crownI k) (crownA k) ∧
    Disjoint (crownI k) (crownB k) ∧
    Disjoint (crownA k) (crownB k) ∧
    (∀ x ∈ crownI k, ∀ y ∈ crownI k ∪ crownA k ∪ crownB k, ¬ Adj x y) ∧
    (∀ x ∈ crownA k, ∀ y ∈ crownA k, ¬ Adj x y) ∧
    (∀ x ∈ crownB k, ∀ y ∈ crownB k, ¬ Adj x y) := by
  have sep : ∀ (j : Fin 5) (x : Vertex),
      ¬ (x ∈ crownI j ∧ x ∈ crownA j) ∧
      ¬ (x ∈ crownI j ∧ x ∈ crownB j) ∧
      ¬ (x ∈ crownA j ∧ x ∈ crownB j) := by decide +kernel
  have edge : ∀ (j : Fin 5) (x y : Vertex),
      ¬ (x ∈ crownI j ∧ y ∈ crownI j ∪ crownA j ∪ crownB j ∧ Adj x y) ∧
      ¬ (x ∈ crownA j ∧ y ∈ crownA j ∧ Adj x y) ∧
      ¬ (x ∈ crownB j ∧ y ∈ crownB j ∧ Adj x y) := by decide +kernel
  refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_,
    Finset.disjoint_left.mpr ?_, ?_, ?_, ?_⟩
  · intro x hx hy
    exact (sep k x).1 ⟨hx, hy⟩
  · intro x hx hy
    exact (sep k x).2.1 ⟨hx, hy⟩
  · intro x hx hy
    exact (sep k x).2.2 ⟨hx, hy⟩
  · intro x hx y hy ha
    exact (edge k x y).1 ⟨hx, hy, ha⟩
  · intro x hx y hy ha
    exact (edge k x y).2.1 ⟨hx, hy, ha⟩
  · intro x hx y hy ha
    exact (edge k x y).2.2 ⟨hx, hy, ha⟩
theorem crown_core_mass_lt (k : Fin 5) (w : Vertex → ℝ) (ha : Admissible w) :
    (∑ x ∈ crownI k, w x) < 2 / 5 := by
  apply ha.independent
  intro x hx y hy
  exact (crown_properties k).2.2.2.1 x hx y
    (by simp only [Finset.mem_union]; exact Or.inl (Or.inl hy))
theorem sparse_half_from_crown_mass (k : Fin 5) (w : Vertex → ℝ) (ha : Admissible w)
    (hcover : 1 / 2 ≤ (∑ x ∈ crownI k, w x) +
      (∑ x ∈ crownA k, w x) + (∑ x ∈ crownB k, w x))
    (hlarge : 109 / 500 ≤ ∑ x ∈ crownI k, w x) : SparseHalf w := by
  obtain ⟨hIA, hIB, hAB, hI, hA, hB⟩ := crown_properties k
  have hcore : (∑ x ∈ crownI k, w x) ≤ 1 / 2 := by
    have hi := crown_core_mass_lt k w ha
    linarith
  apply scaled_crown_sparse_half Adj adj_symm w ha.nonneg (crownI k) (crownA k)
    (crownB k) hIA hIB hAB hI hA hB hcore hcover
  nlinarith [mul_nonneg (show 0 ≤ (∑ x ∈ crownI k, w x) - 109 / 500 by linarith)
    (show 0 ≤ 1 / 2 - ∑ x ∈ crownI k, w x by linarith)]
end W113Vega13

namespace W113Vega13.ThresholdPartition
def Cell {I : Type*} (L T : ℝ) (u v : I → ℝ) (b : I → Bool) : Prop :=
  ∀ i, if b i then L ≤ u i ∧ v i ≤ T else u i ≤ L
theorem cover {I : Type*} (L T : ℝ) (u v : I → ℝ) (P : Prop)
    (positive : ∀ i, L ≤ u i → T ≤ v i → P)
    (residual : ∀ b : I → Bool, Cell L T u v b → P) : P := by
  classical
  by_cases h : ∃ i, L ≤ u i ∧ T ≤ v i
  · obtain ⟨i, hi, hj⟩ := h
    exact positive i hi hj
  · let b : I → Bool := fun i => decide (L ≤ u i)
    apply residual b
    intro i
    by_cases hi : L ≤ u i
    · simp only [b, decide_eq_true hi, if_true]
      exact ⟨hi, le_of_lt (lt_of_not_ge (fun hj => h ⟨i, hi, hj⟩))⟩
    · simp only [b, decide_eq_false hi, Bool.false_eq_true, if_false]
      exact le_of_lt (lt_of_not_ge hi)
theorem forget {I : Type*} {L T : ℝ} {u v : I → ℝ} {b : I → Bool}
    (h : Cell L T u v b) (i : I) : if b i then v i ≤ T else u i ≤ L := by
  have hi := h i
  cases hb : b i <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at hi ⊢
  · exact hi
  · exact hi.2
end W113Vega13.ThresholdPartition

namespace W113Vega13
open scoped BigOperators
def cellTemplate (i : Fin 5) : Fin 5 :=
  match i.val with
  | 0 => 0
  | 1 => 4
  | 2 => 1
  | 3 => 2
  | _ => 3
noncomputable def pairMass (w : Vertex → ℝ) (i : Fin 5) : ℝ :=
  ∑ x ∈ crownI (cellTemplate i), w x
noncomputable def availableMass (w : Vertex → ℝ) (i : Fin 5) : ℝ :=
  pairMass w i + (∑ x ∈ crownA (cellTemplate i), w x) +
    (∑ x ∈ crownB (cellTemplate i), w x)
def InComplementCell (bits : Fin 5 → Bool) (w : Vertex → ℝ) : Prop :=
  ∀ i, if bits i then availableMass w i ≤ 1 / 2 else pairMass w i ≤ 11 / 50
theorem h1_of_all_complement_cells
    (solve : ∀ (bits : Fin 5 → Bool) (w : Vertex → ℝ),
      Admissible w → InComplementCell bits w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  apply h1_of_sparse_half
  intro w hw
  classical
  by_cases hg : ∃ i : Fin 5, 11 / 50 ≤ pairMass w i ∧ 1 / 2 ≤ availableMass w i
  · obtain ⟨i, hl, hc⟩ := hg
    apply sparse_half_from_crown_mass (cellTemplate i) w hw hc
    change 109 / 500 ≤ pairMass w i
    linarith only [hl]
  · let bits : Fin 5 → Bool := fun i => decide (11 / 50 ≤ pairMass w i)
    apply solve bits w hw
    intro i
    by_cases hl : 11 / 50 ≤ pairMass w i
    · simp only [bits, decide_eq_true hl, if_true]
      exact le_of_lt (lt_of_not_ge fun hc => hg ⟨i, hl, hc⟩)
    · simp only [bits, decide_eq_false hl, Bool.false_eq_true, if_false]
      exact le_of_lt (lt_of_not_ge hl)
end W113Vega13
namespace W113Vega13
abbrev InStrongCell (bs : Fin 5 → Bool) (w : Vertex → ℝ) :=
  ThresholdPartition.Cell (11/50) (1/2) (pairMass w) (availableMass w) bs
theorem strongCell_broad {bs : Fin 5 → Bool} {w : Vertex → ℝ}
    (h : InStrongCell bs w) : InComplementCell bs w := ThresholdPartition.forget h
theorem h1_of_all_strong_cells
    (solve : ∀ (bs : Fin 5 → Bool) (w : Vertex → ℝ),
      Admissible w → InStrongCell bs w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  apply h1_of_sparse_half
  intro w hw
  apply ThresholdPartition.cover (11/50) (1/2) (pairMass w) (availableMass w) (SparseHalf w)
  · intro i hl hc
    apply sparse_half_from_crown_mass (cellTemplate i) w hw hc
    change 109/500 ≤ pairMass w i
    linarith only [hl]
  · exact fun bs h => solve bs w hw h
end W113Vega13
namespace W113Vega13.OuterForms
open scoped BigOperators
open QuadraticCertificate GraphMatrixBridge
def plus (L M : Linear 13) : Linear 13 := fun z => L z + M z
def scaledDiff (a b : ℤ) (L M : Linear 13) : Linear 13 := fun z => a * L z - b * M z
theorem eval_plus (L M : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (plus L M) x = evalLinear L x + evalLinear M x := by
  simp only [evalLinear, plus, Int.cast_add, add_mul, Finset.sum_add_distrib]
theorem eval_scaledDiff (a b : ℤ) (L M : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (scaledDiff a b L M) x = (a : ℝ) * evalLinear L x - (b : ℝ) * evalLinear M x := by
  simp only [evalLinear, scaledDiff, Int.cast_sub, Int.cast_mul, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
def pair (i : Fin 5) := indicator (crownI (cellTemplate i))
def available (i : Fin 5) :=
  plus (plus (pair i) (indicator (crownA (cellTemplate i)))) (indicator (crownB (cellTemplate i)))
theorem pair_value (i : Fin 5) (w : Vertex → ℝ) :
    evalLinear (pair i) (coordinates w) = pairMass w i := eval_indicator w _
theorem available_value (i : Fin 5) (w : Vertex → ℝ) :
    evalLinear (available i) (coordinates w) = availableMass w i := by
  simp only [available, eval_plus, pair_value, eval_indicator, availableMass]
def bits (cell : ℕ) (i : Fin 5) : Bool := cell.testBit (4 - i.val)
def region (b : Bool) (i : Fin 5) : Linear 13 :=
  if b then scaledDiff 1 2 ones (available i) else scaledDiff 11 50 ones (pair i)
theorem region_value_nonneg (w : Vertex → ℝ) (hw : Admissible w) (sel : Fin 5 → Bool)
    (hh : InComplementCell sel w) (i : Fin 5) :
    0 ≤ evalLinear (region (sel i) i) (coordinates w) := by
  have hi := hh i
  cases hb : sel i with
  | false =>
    simp only [hb, Bool.false_eq_true, if_false] at hi
    simp only [region, Bool.false_eq_true, if_false, eval_scaledDiff, eval_ones, hw.mass,
      pair_value, Int.cast_ofNat, mul_one]
    linarith only [hi]
  | true =>
    simp only [hb, if_true] at hi
    simp only [region, if_true, eval_scaledDiff, eval_ones, hw.mass, available_value,
      Int.cast_one, Int.cast_ofNat, mul_one]
    linarith only [hi]
end W113Vega13.OuterForms
namespace W113Vega13.OuterForms
open GraphMatrixBridge QuadraticCertificate
def lowerThreshold (i : Fin 5) := scaledDiff 50 11 (pair i) ones
theorem threshold_value (w : Vertex → ℝ) (hw : Admissible w) (sel : Fin 5 → Bool)
    (hh : InStrongCell sel w) (i : Fin 5) (hi : sel i = true) :
    0 ≤ evalLinear (lowerThreshold i) (coordinates w) := by
  have hu := hh i
  simp only [hi, if_true] at hu
  simp only [lowerThreshold, eval_scaledDiff, pair_value, eval_ones, hw.mass,
    Int.cast_ofNat, mul_one]
  linarith only [hu.1]
end W113Vega13.OuterForms

namespace W113Vega13.AffineWireTree
open scoped BigOperators
open QuadraticCertificate AffineClosure
abbrev Bytes := List ℕ
abbrev Handler := Context 13 → Bytes → Option Bytes
def Solves {n : ℕ} (ctx : Context n) (goal : (Fin n → ℝ) → Prop) : Prop :=
  ∀ x, (∀ i, 0 ≤ x i) → (∑ i, x i) = 1 → Valid ctx x → goal x
theorem combine {n : ℕ} (ctx : Context n) (l : Linear n) (goal : (Fin n → ℝ) → Prop)
    (yes : Solves (positive ctx l) goal) (no : Solves (negative ctx l) goal) : Solves ctx goal := by
  intro x hx hs hc
  rcases wireSplit ctx l x hc with hy | hn
  · exact yes x hx hs hy
  · exact no x hx hs hn
inductive Head (ctx : Context 13) where
  | split (l : Linear 13)
  | leaf
  | closed (kind : Kind) (c : AffineCapacity.Implication (withTotal ctx).length)
def readHead (ctx : Context 13) : AffineCodec.Reader (Head ctx) := do
  match ← AffineCodec.readU with
  | 0 => return .split (← AffineCodec.readVector)
  | 1 => return .leaf
  | 2 =>
      let (kind, c) ← readClosure ctx
      return .closed kind c
  | _ => AffineCodec.reject
def walk (leaf : Handler) : ℕ → Context 13 → Bytes → Option Bytes
  | 0, _, _ => none
  | depth + 1, ctx, bytes =>
      match readHead ctx bytes with
      | none => none
      | some (.leaf, rest) => leaf ctx rest
      | some (.closed kind c, rest) => if AffineClosure.check ctx kind c then some rest else none
      | some (.split l, rest) =>
          (walk leaf depth (positive ctx l) rest).bind (walk leaf depth (negative ctx l))
theorem walk_sound (leaf : Handler) (goal : (Fin 13 → ℝ) → Prop)
    (leafSound : ∀ ctx bytes rest, leaf ctx bytes = some rest → Solves ctx goal) :
    ∀ depth ctx bytes rest, walk leaf depth ctx bytes = some rest → Solves ctx goal := by
  intro depth
  induction depth with
  | zero =>
    intro ctx bytes rest hrun
    change none = some rest at hrun
    cases hrun
  | succ depth ih =>
    intro ctx bytes rest hrun
    cases hh : readHead ctx bytes with
    | none => simp [walk, hh] at hrun
    | some result =>
      obtain ⟨head, input⟩ := result
      cases head with
      | leaf => exact leafSound ctx input rest (by simpa only [walk, hh] using hrun)
      | closed kind c =>
        by_cases hc : AffineClosure.check ctx kind c = true
        · intro x hx hs hctx
          exact False.elim (AffineClosure.checkClosure_sound ctx kind c x hx hs hctx hc)
        · simp only [walk, hh, if_neg hc] at hrun
          cases hrun
      | split l =>
        cases hy : walk leaf depth (positive ctx l) input with
        | none => simp [walk, hh, hy] at hrun
        | some middle =>
          have hn : walk leaf depth (negative ctx l) middle = some rest := by
            simpa only [walk, hh, hy, Option.bind_some] using hrun
          exact combine ctx l goal (ih _ _ _ hy) (ih _ _ _ hn)
def checkBody (leaf : Handler) (depth : ℕ) (ctx : Context 13) (bytes : Bytes) : Bool :=
  decide (walk leaf depth ctx bytes = some [])
theorem checkBody_sound (leaf : Handler) (goal : (Fin 13 → ℝ) → Prop)
    (leafSound : ∀ ctx bytes rest, leaf ctx bytes = some rest → Solves ctx goal)
    (depth : ℕ) (ctx : Context 13) (bytes : Bytes) (h : checkBody leaf depth ctx bytes = true) :
    Solves ctx goal := walk_sound leaf goal leafSound depth ctx bytes [] (of_decide_eq_true h)
inductive Version where
  | v1
  | v2
def versionByte : Version → ℕ
  | .v1 => 49
  | .v2 => 50
def bodyFor (v : Version) (cell : Fin 32) : Bytes → Option Bytes
  | 79 :: 77 :: 65 :: 97 :: 102 :: ver :: xs =>
      if ver = versionByte v then do
        let (c, bytes) ← AffineCodec.readU xs
        if c = cell.val then some bytes else none
      else none
  | _ => none
def checkPacket (leaf : Handler) (v : Version) (cell : Fin 32)
    (depth : ℕ) (ctx : Context 13) (bytes : Bytes) : Bool :=
  match bodyFor v cell bytes with
  | none => false
  | some body => checkBody leaf depth ctx body
theorem checkPacket_sound (leaf : Handler) (goal : (Fin 13 → ℝ) → Prop)
    (leafSound : ∀ ctx bytes rest, leaf ctx bytes = some rest → Solves ctx goal)
    (v : Version) (cell : Fin 32) (depth : ℕ) (ctx : Context 13) (bytes : Bytes)
    (h : checkPacket leaf v cell depth ctx bytes = true) : Solves ctx goal := by
  cases hh : bodyFor v cell bytes with
  | none => simp [checkPacket, hh] at h
  | some body =>
    exact checkBody_sound leaf goal leafSound depth ctx body (by simpa only [checkPacket, hh] using h)
def fixtureLeaf : Handler := fun _ bytes =>
  match bytes with
  | 7 :: rest => some rest
  | _ => none
def fixturePacket : Bytes := [79,77,65,97,102,49,17,0,1,2,1,7,1,7]
example : checkPacket fixtureLeaf .v1 17 2 [] fixturePacket = true := by decide
example : checkPacket fixtureLeaf .v1 17 1 [] fixturePacket = false := by decide
example : checkPacket fixtureLeaf .v2 17 2 [] fixturePacket = false := by decide
example : checkPacket fixtureLeaf .v1 18 2 [] fixturePacket = false := by decide
example : checkPacket fixtureLeaf .v1 17 2 [] (fixturePacket ++ [0]) = false := by decide
example : checkBody fixtureLeaf 2 [] [0,1,2,1,7] = false := by decide
example : checkBody fixtureLeaf 2 [] [3] = false := by decide
end W113Vega13.AffineWireTree

namespace W113Vega13.CanonicalCaseTable
open scoped BigOperators
open QuadraticCertificate
set_option maxRecDepth 100000 in
theorem base_agrees : ∀ i j, FlatCases.base i j = CanonicalForms.literalForms i j := by decide +kernel
theorem strict_agrees : ∀ i, FlatCases.strict i = CanonicalForms.strictFlag i := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2400000 in
theorem region_agrees : ∀ b i j, FlatCases.region b i j = OuterForms.region b i j := by decide +kernel
set_option maxRecDepth 100000 in
theorem lower_agrees : ∀ i j, negLinear (FlatCases.low i) j = OuterForms.lowerThreshold i j := by decide +kernel
theorem valid (cell : ℕ) (strong : Bool) (w : Vertex → ℝ) (hw : Admissible w)
    (hc : InStrongCell (OuterForms.bits cell) w) :
    Valid (FlatCases.roots cell strong) (FlatVega.weights w) := by
  intro c hc0
  rw [FlatCases.roots, List.mem_append] at hc0
  rcases hc0 with hbase | hextra
  · rcases List.mem_append.mp hbase with hb | hr
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      have hrow : (⟨FlatCases.base i, FlatCases.strict i⟩ : Constraint 13) = CanonicalForms.raw i := by
        change Constraint.mk (FlatCases.base i) (FlatCases.strict i) =
          Constraint.mk (CanonicalForms.literalForms i) (CanonicalForms.strictFlag i)
        rw [strict_agrees i, show FlatCases.base i = CanonicalForms.literalForms i
          from funext (base_agrees i)]
      change Holds (⟨FlatCases.base i, FlatCases.strict i⟩ : Constraint 13) (FlatVega.weights w)
      rw [hrow]
      exact CanonicalForms.raw_holds w hw i
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
      change 0 ≤ evalLinear (FlatCases.region (FlatCases.bit cell i) i) _
      rw [show FlatCases.region (FlatCases.bit cell i) i = OuterForms.region (OuterForms.bits cell i) i
        from funext (region_agrees _ i)]
      exact OuterForms.region_value_nonneg w hw _ (strongCell_broad hc) i
  · cases strong with
    | false => simp at hextra
    | true =>
      simp only [if_true] at hextra
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hextra
      change 0 ≤ evalLinear (negLinear (FlatCases.low i)) _
      rw [show negLinear (FlatCases.low i) = OuterForms.lowerThreshold i from funext (lower_agrees i)]
      exact OuterForms.threshold_value w hw _ hc i (List.mem_filter.mp hi).2
theorem transfer (cell : ℕ) (strong : Bool)
    (cert : AffineWireTree.Solves (FlatCases.roots cell strong) FlatCases.goal)
    (w : Vertex → ℝ) (hw : Admissible w) (hc : InStrongCell (OuterForms.bits cell) w) : SparseHalf w := by
  apply FlatVega.sparse_half_of_flat
  exact cert (FlatVega.weights w) (fun i => hw.nonneg _) (FlatVega.weights_mass w hw)
    (valid cell strong w hw hc)
noncomputable def chosen (w : Vertex → ℝ) (i : Fin 5) : Bool :=
  decide (11 / 50 ≤ pairMass w i)
theorem chosen_case (w : Vertex → ℝ) (hw : Admissible w)
    (use : InStrongCell (chosen w) w → SparseHalf w) : SparseHalf w := by
  by_cases h : ∃ i, 11 / 50 ≤ pairMass w i ∧ 1 / 2 ≤ availableMass w i
  · obtain ⟨i, hp, ha⟩ := h
    apply sparse_half_from_crown_mass (cellTemplate i) w hw ha
    change 109 / 500 ≤ pairMass w i
    linarith only [hp]
  · apply use
    intro i
    by_cases hi : 11 / 50 ≤ pairMass w i
    · simp only [chosen, decide_eq_true hi, if_true]
      exact ⟨hi, le_of_lt (lt_of_not_ge (fun ha => h ⟨i, hi, ha⟩))⟩
    · simp only [chosen, decide_eq_false hi, Bool.false_eq_true, if_false]
      exact le_of_lt (lt_of_not_ge hi)
end W113Vega13.CanonicalCaseTable

namespace W113Vega13.StrongContext
open QuadraticCertificate GraphMatrixBridge OuterForms
def flags (cell : ℕ) : List (Fin 5) :=
  (List.finRange 5).filter (OuterForms.bits cell)
def rows (cell : ℕ) : List (Linear 13) :=
  ((List.finRange 38).map CanonicalForms.literalForms ++
    (List.finRange 5).map (fun i => region (OuterForms.bits cell i) i)) ++
    (flags cell).map lowerThreshold
def form (cell : ℕ) (k : Fin (rows cell).length) := (rows cell).get k
theorem valid (cell : ℕ) (w : Vertex → ℝ) (hw : Admissible w)
    (h : InStrongCell (OuterForms.bits cell) w) (k : Fin (rows cell).length) :
    0 ≤ evalLinear (form cell k) (coordinates w) := by
  have hm : form cell k ∈ rows cell := List.get_mem _ _
  rw [rows, List.mem_append, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨j, _, e⟩ := List.mem_map.mp hm
    rw [← e]
    exact (CanonicalForms.raw_holds w hw j).nonneg
  · obtain ⟨i, _, e⟩ := List.mem_map.mp hm
    rw [← e]
    exact region_value_nonneg w hw (OuterForms.bits cell) (strongCell_broad h) i
  · obtain ⟨i, hi, e⟩ := List.mem_map.mp hm
    rw [← e]
    exact threshold_value w hw (OuterForms.bits cell) h i (List.mem_filter.mp hi).2
end W113Vega13.StrongContext

namespace W113Vega13.PolicyRadix
open AffineCodec QuadraticCertificate
def bytes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, v => (v % 256) :: bytes k (v / 256)
def invalid (m : ℕ) : Policy m :=
  ⟨0, 0, fun _ _ => 0, fun _ => ⟨0, []⟩, fun _ => ⟨0, []⟩⟩
def policy {m : ℕ} (forms : Fin m → Linear 13) (len val : ℕ) : Policy m :=
  match readPolicy forms (bytes len val) with
  | some (p, []) => p
  | _ => invalid m
end W113Vega13.PolicyRadix

namespace W113Vega13.AffineEnergy
open scoped BigOperators
open W113Vega13.QuadraticCertificate
open W113Vega13.AffineSelectors
def sumMatrices {K : Type*} {n : ℕ} (s : Finset K) (f : K → Quadratic n) : Quadratic n :=
  fun i j => ∑ k ∈ s, f k i j
theorem eval_sumMatrices {K : Type*} {n : ℕ} (s : Finset K) (f : K → Quadratic n)
    (x : Fin n → ℝ) : eval (sumMatrices s f) x = ∑ k ∈ s, eval (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sumMatrices, Finset.sum_empty, eval, Int.cast_zero, zero_mul, Finset.sum_const_zero]
  | @insert k s hk ih =>
    have hi : sumMatrices (insert k s) f = add (f k) (sumMatrices s f) := by
      funext i j
      simp only [sumMatrices, add, Finset.sum_insert hk]
    rw [hi, eval_add, ih, Finset.sum_insert hk]
def pullback {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (A : Quadratic n) :
    Quadratic n :=
  sumMatrices Finset.univ (fun i => sumMatrices Finset.univ (fun j =>
    if R i j then outer (A i) (A j) else (fun _ _ => 0)))
theorem eval_pullback {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (A : Quadratic n) (x : Fin n → ℝ) : eval (pullback R A) x = energy R (line A x) := by
  unfold pullback energy
  rw [eval_sumMatrices]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_sumMatrices]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, eval_outer, line, evalLinear]
  · simp only [if_neg h, eval, Int.cast_zero, zero_mul, Finset.sum_const_zero]
def margin {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (D : ℕ)
    (A : Quadratic n) : Quadratic n :=
  sub (scale (D^2) (outer (fun _ => 1) (fun _ => 1))) (scale 25 (pullback R A))
theorem eval_margin {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (D : ℕ) (A : Quadratic n) (x : Fin n → ℝ) :
    eval (margin R D A) x = (D : ℝ)^2 * (∑ j, x j)^2 - 25 * energy R (line A x) := by
  simp only [margin, eval_sub, eval_scale, eval_outer, evalLinear, Int.cast_one, one_mul,
    Nat.cast_ofNat, eval_pullback, sq, Nat.cast_mul]
theorem half_of_integer_margins {K : Type*} [Fintype K] [Nonempty K] {n : ℕ}
    (R : Fin n → Fin n → Prop) [DecidableRel R] (x : Fin n → ℝ) (hs : (∑ j, x j) = 1)
    (A : K → Quadratic n) (D b : K → ℕ) (hD : ∀ k, 0 < D k) (hb : ∀ k, 0 < b k)
    (hcol : ∀ k j, 2 * (∑ i, A k i j) = (D k : ℤ))
    (hrow : ∀ k i, 0 ≤ line (A k) x i ∧ line (A k) x i ≤ (D k : ℝ) * x i)
    (hcert : 0 ≤ ∑ k, (b k : ℝ) * eval (margin R (D k) (A k)) x) :
    ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy R s ≤ 1 := by
  apply half_of_mixture R x hs A (fun k => (D k : ℤ)) (fun k => (b k : ℝ) * (D k : ℝ)^2)
  · intro k
    exact_mod_cast hD k
  · intro k
    exact mul_pos (Nat.cast_pos.mpr (hb k)) (sq_pos_of_pos (Nat.cast_pos.mpr (hD k)))
  · exact hcol
  · simpa only [Int.cast_natCast] using hrow
  · convert hcert using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_margin, Int.cast_natCast]
    have hd : (D k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hD k))
    field_simp [hd]
end W113Vega13.AffineEnergy

namespace W113Vega13.AffineCoeffBound
open scoped BigOperators
open QuadraticCertificate AffineEnergy
abbrev Cap (q : Quadratic 13) (b : ℤ) := ∀ i j, |q i j| ≤ b
def linNorm (l : Linear 13) : ℤ := ∑ i, |l i|
def matNorm (A : Quadratic 13) : ℤ := ∑ i, linNorm (A i)
theorem norm_nonneg (l : Linear 13) : 0 ≤ linNorm l :=
  Finset.sum_nonneg fun i _ => abs_nonneg (l i)
theorem entry_le (l : Linear 13) (i : Fin 13) : |l i| ≤ linNorm l :=
  Finset.single_le_sum (fun k _ => abs_nonneg (l k)) (Finset.mem_univ i)
theorem cap_outer (l m : Linear 13) : Cap (outer l m) (linNorm l * linNorm m) := by
  intro i j
  rw [outer, abs_mul]
  exact mul_le_mul (entry_le l i) (entry_le m j) (abs_nonneg _) (norm_nonneg l)
theorem cap_add {a b : ℤ} {q r : Quadratic 13} (hq : Cap q a) (hr : Cap r b) :
    Cap (add q r) (a+b) := fun i j => (abs_add_le _ _).trans (add_le_add (hq i j) (hr i j))
theorem cap_sub {a b : ℤ} {q r : Quadratic 13} (hq : Cap q a) (hr : Cap r b) :
    Cap (sub q r) (a+b) := by
  intro i j
  change |q i j - r i j| ≤ a + b
  have h := abs_sub_le (q i j) 0 (r i j)
  simp only [sub_zero, zero_sub, abs_neg] at h
  exact h.trans (add_le_add (hq i j) (hr i j))
theorem cap_scale {b : ℤ} {q : Quadratic 13} (a : ℕ) (hq : Cap q b) :
    Cap (scale a q) ((a : ℤ)*b) := by
  intro i j
  unfold scale
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg a)]
  exact mul_le_mul_of_nonneg_left (hq i j) (Int.natCast_nonneg a)
theorem cap_sum {K : Type*} (s : Finset K) (f : K → Quadratic 13) (b : K → ℤ)
    (h : ∀ k ∈ s, Cap (f k) (b k)) : Cap (sumMatrices s f) (∑ k ∈ s, b k) := by
  intro i j
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => h k hk i j)
theorem cap_pull (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Quadratic 13) :
    Cap (pullback R A) ((matNorm A)^2) := by
  have he : (matNorm A)^2 = ∑ i, ∑ j, linNorm (A i) * linNorm (A j) := by
    simp only [matNorm, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [he]
  apply cap_sum
  intro i _
  apply cap_sum
  intro j _
  by_cases h : R i j
  · simp only [if_pos h]
    exact cap_outer _ _
  · simp only [if_neg h]
    intro _ _
    simpa only [abs_zero] using mul_nonneg (norm_nonneg (A i)) (norm_nonneg (A j))
def marginBound (D : ℕ) (A : Quadratic 13) : ℤ := ((D^2 : ℕ) : ℤ) + 25*(matNorm A)^2
theorem cap_margin (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (D : ℕ) (A : Quadratic 13) :
    Cap (margin R D A) (marginBound D A) := by
  have ho : Cap (outer (fun _ => 1) (fun _ => 1)) 1 := by
    intro i j
    change |(1:ℤ)*1| ≤ 1
    decide
  simpa only [margin, marginBound, Nat.cast_ofNat, mul_one] using
    cap_sub (cap_scale (D^2) ho) (cap_scale 25 (cap_pull R A))
theorem cap_combination {K : Type*} (ts : List K) (a : K → ℕ) (q : K → Quadratic 13) (b : K → ℤ)
    (h : ∀ t ∈ ts, Cap (q t) (b t)) :
    Cap (combination (ts.map fun v => (a v,q v))) ((ts.map fun v => (a v : ℤ)*b v).sum) := by
  induction ts with
  | nil => intro i j; simp only [List.map_nil, List.sum_nil, combination, abs_zero, le_refl]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, combination_cons]
    exact cap_add (cap_scale _ (h t List.mem_cons_self)) (ih fun u hu => h u (List.mem_cons_of_mem t hu))
def genBound {m : ℕ} (forms : Fin m → Linear 13) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (B : ℤ) : ℤ :=
  (pt.map (fun t => (t.1:ℤ)*(linNorm (forms t.2.1)*linNorm (forms t.2.2)))).sum +
  (st.map (fun t => (t.1:ℤ)*(linNorm t.2*linNorm t.2))).sum + (d:ℤ)*B
theorem cap_generators {m : ℕ} (forms : Fin m → Linear 13) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (density : Quadratic 13) (B : ℤ) (hd : Cap density B) :
    Cap (generators forms pt st d density) (genBound forms pt st d B) := by
  apply cap_add _ (cap_scale d hd)
  apply cap_add
  · exact cap_combination pt Prod.fst (fun t => outer (forms t.2.1) (forms t.2.2))
      (fun t => linNorm (forms t.2.1) * linNorm (forms t.2.2)) (fun _ _ => cap_outer _ _)
  · exact cap_combination st Prod.fst (fun t => outer t.2 t.2)
      (fun t => linNorm t.2 * linNorm t.2) (fun _ _ => cap_outer _ _)
end W113Vega13.AffineCoeffBound

namespace W113Vega13.SidonPacking
open scoped BigOperators
abbrev Q := QuadraticCertificate.Quadratic 13
abbrev L := QuadraticCertificate.Linear 13
def mark : Fin 13 → ℕ := ![0, 7, 8, 17, 21, 36, 47, 63, 69, 81, 101, 104, 106]
theorem mark_le (i : Fin 13) : mark i ≤ 106 := by revert i; decide
def slot (i j : Fin 13) : Fin 213 :=
  ⟨mark i + mark j, by have hi := mark_le i; have hj := mark_le j; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem marks_sidon : ∀ i j a b : Fin 13,
    mark i + mark j = mark a + mark b → (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  decide +kernel
theorem slot_eq_iff (i j a b : Fin 13) :
    slot i j = slot a b ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  constructor
  · intro h
    exact marks_sidon i j a b (congrArg Fin.val h)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · apply Fin.ext
      exact Nat.add_comm _ _
def coefficients (q : Q) (k : Fin 213) : ℤ :=
  ∑ i, ∑ j, if k = slot i j then q i j else 0
def linearValue (base : ℤ) (l : L) : ℤ := ∑ i, l i * base ^ mark i
def matrixValue (base : ℤ) (q : Q) : ℤ := ∑ i, ∑ j, q i j * base ^ (mark i + mark j)
theorem pack_single (base : ℤ) {n : ℕ} (k : Fin n) (v : ℤ) :
    PackedRadix.pack base (fun i => if i = k then v else 0) = v * base ^ k.val := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [PackedRadix.pack, Fin.succ_ne_zero, ↓reduceIte,
        PackedRadix.pack_zero, mul_zero, add_zero, Fin.val_zero, pow_zero, mul_one]
    · have hz : (0 : Fin (n + 1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      simp only [PackedRadix.pack, if_neg hz, zero_add, Fin.succ_inj,
        ih, Fin.val_succ, pow_succ]
      ring
theorem pack_sum (base : ℤ) {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → PackedRadix.Coeff n) :
    PackedRadix.pack base (fun i => ∑ a ∈ s, f a i) =
      ∑ a ∈ s, PackedRadix.pack base (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, PackedRadix.pack_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [PackedRadix.pack_add, ih]
theorem pack_coefficients (base : ℤ) (q : Q) :
    PackedRadix.pack base (coefficients q) = matrixValue base q := by
  unfold coefficients matrixValue
  rw [pack_sum]
  simp_rw [pack_sum, pack_single]
  rfl
theorem matrixValue_outer (base : ℤ) (l m : L) :
    matrixValue base (QuadraticCertificate.outer l m) = linearValue base l * linearValue base m := by
  unfold matrixValue linearValue QuadraticCertificate.outer
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring
theorem pack_outer (base : ℤ) (l m : L) :
    PackedRadix.pack base (coefficients (QuadraticCertificate.outer l m)) =
      linearValue base l * linearValue base m := by
  rw [pack_coefficients, matrixValue_outer]
theorem coefficients_slot (q : Q) (i j : Fin 13) :
    coefficients q (slot i j) = if i = j then q i i else q i j + q j i := by
  by_cases hdiag : i = j
  · subst j
    have he (a b : Fin 13) :
        (if slot i i = slot a b then q a b else 0) =
          if a = i then (if b = i then q i i else 0) else 0 := by
      by_cases ha : a = i
      · subst a
        by_cases hb : b = i
        · subst b; simp [slot_eq_iff]
        · simp [slot_eq_iff, hb, Ne.symm hb]
      · by_cases hb : b = i
        · subst b; simp [slot_eq_iff, ha, Ne.symm ha]
        · simp [slot_eq_iff, ha, Ne.symm ha, hb, Ne.symm hb]
    unfold coefficients
    simp_rw [he]
    simp
  · have he (a b : Fin 13) :
        (if slot i j = slot a b then q a b else 0) =
          (if a = i then (if b = j then q i j else 0) else 0) +
          (if a = j then (if b = i then q j i else 0) else 0) := by
      by_cases hai : a = i <;> by_cases haj : a = j <;>
        by_cases hbi : b = i <;> by_cases hbj : b = j <;>
        simp_all [slot_eq_iff, eq_comm]
    unfold coefficients
    simp_rw [he, Finset.sum_add_distrib]
    simp [hdiag]
end W113Vega13.SidonPacking

namespace W113Vega13.AffinePackedValue
open scoped BigOperators
open QuadraticCertificate AffineEnergy SidonPacking
theorem mv_add (base : ℤ) (q r : Q) :
    matrixValue base (add q r) = matrixValue base q + matrixValue base r := by
  simp only [matrixValue, add, add_mul, Finset.sum_add_distrib]
theorem mv_sub (base : ℤ) (q r : Q) :
    matrixValue base (sub q r) = matrixValue base q - matrixValue base r := by
  simp only [matrixValue, sub, sub_mul, Finset.sum_sub_distrib]
theorem mv_scale (base : ℤ) (a : ℕ) (q : Q) :
    matrixValue base (scale a q) = (a : ℤ) * matrixValue base q := by
  simp only [matrixValue, scale, mul_assoc, Finset.mul_sum]
theorem mv_sum {K : Type*} (base : ℤ) (s : Finset K) (f : K → Q) :
    matrixValue base (sumMatrices s f) = ∑ k ∈ s, matrixValue base (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [matrixValue, sumMatrices, Finset.sum_empty, zero_mul, Finset.sum_const_zero]
  | @insert k s hk ih =>
    have he : sumMatrices (insert k s) f = add (f k) (sumMatrices s f) := by
      funext i j
      simp only [sumMatrices, add, Finset.sum_insert hk]
    rw [he, mv_add, ih, Finset.sum_insert hk]
def policyVal (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Q) : ℤ :=
  ∑ i, ∑ j, if R i j then linearValue base (A i) * linearValue base (A j) else 0
theorem mv_pull (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Q) :
    matrixValue base (pullback R A) = policyVal base R A := by
  unfold pullback policyVal
  rw [mv_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mv_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, matrixValue_outer]
  · simp only [if_neg h, matrixValue, zero_mul, Finset.sum_const_zero]
def marginVal (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (D : ℕ) (A : Q) : ℤ :=
  (D : ℤ)^2 * (linearValue base (fun _ => 1))^2 - 25 * policyVal base R A
theorem mv_margin (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (D : ℕ) (A : Q) :
    matrixValue base (margin R D A) = marginVal base R D A := by
  simp only [margin, marginVal, mv_sub, mv_scale, mv_pull, matrixValue_outer, sq,
    Nat.cast_mul, Nat.cast_ofNat]
theorem mv_combination (base : ℤ) (ts : List (ℕ × Q)) :
    matrixValue base (combination ts) = (ts.map (fun t => (t.1 : ℤ) * matrixValue base t.2)).sum := by
  induction ts with
  | nil => simp only [combination, matrixValue, List.map_nil, List.sum_nil, zero_mul, Finset.sum_const_zero]
  | cons t ts ih =>
    rw [combination_cons, mv_add, mv_scale, ih]
    simp only [List.map_cons, List.sum_cons]
def genVal {m : ℕ} (base : ℤ) (forms : Fin m → L) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (densityValue : ℤ) : ℤ :=
  (pt.map (fun t => (t.1 : ℤ) * (linearValue base (forms t.2.1) * linearValue base (forms t.2.2)))).sum +
  (st.map (fun t => (t.1 : ℤ) * (linearValue base t.2 * linearValue base t.2))).sum +
  (d : ℤ) * densityValue
theorem mv_generators {m : ℕ} (base : ℤ) (forms : Fin m → L) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (density : Q) :
    matrixValue base (generators forms pt st d density) =
      genVal base forms pt st d (matrixValue base density) := by
  simp only [generators, products, squares, genVal, mv_add, mv_scale, mv_combination,
    List.map_map, Function.comp_def, matrixValue_outer]
end W113Vega13.AffinePackedValue

namespace W113Vega13.PackedGuardMask
def mask (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ bits + 2 ^ (bits + 1) * mask bits n
theorem guard_lt_base (bits : ℕ) : (2 : ℕ) ^ bits < 2 ^ (bits + 1) := by
  have h : 0 < (2 : ℕ) ^ bits := Nat.pow_pos (by decide)
  rw [pow_succ]
  omega
theorem mask_mod (bits n : ℕ) : mask bits (n + 1) % 2 ^ (bits + 1) = 2 ^ bits := by
  rw [mask, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (guard_lt_base bits)]
theorem mask_div (bits n : ℕ) : mask bits (n + 1) / 2 ^ (bits + 1) = mask bits n := by
  rw [mask, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt (guard_lt_base bits), Nat.zero_add]
theorem mask_implies_guards (bits n value : ℕ)
    (hm : value &&& mask bits n = mask bits n) :
    PackedRadix.checkGuards ((2 : ℕ) ^ (bits + 1) : ℕ) ((2 : ℕ) ^ bits : ℕ)
      n (value : ℤ) = true := by
  induction n generalizing value with
  | zero => rfl
  | succ n ih =>
    have head := congrArg (fun z : ℕ => z % 2 ^ (bits + 1)) hm
    change (value &&& mask bits (n + 1)) % 2 ^ (bits + 1) =
      mask bits (n + 1) % 2 ^ (bits + 1) at head
    rw [Nat.and_mod_two_pow, mask_mod] at head
    have hhead : 2 ^ bits ≤ value % 2 ^ (bits + 1) := by
      rw [← head]
      exact Nat.and_le_left
    have tail := congrArg (fun z : ℕ => z >>> (bits + 1)) hm
    change (value &&& mask bits (n + 1)) >>> (bits + 1) =
      mask bits (n + 1) >>> (bits + 1) at tail
    rw [Nat.shiftRight_and_distrib] at tail
    simp only [Nat.shiftRight_eq_div_pow, mask_div] at tail
    have ht := ih (value / 2 ^ (bits + 1)) tail
    rw [PackedRadix.checkGuards]
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      exact_mod_cast hhead
    · simpa only [Int.natCast_ediv] using ht
def check (bits n : ℕ) (value : ℤ) : Bool :=
  decide (0 ≤ value) && decide (value.toNat &&& mask bits n = mask bits n)
theorem check_sound (bits n : ℕ) (value : ℤ) (hc : check bits n value = true) :
    PackedRadix.checkGuards ((2 : ℕ) ^ (bits + 1) : ℕ) ((2 : ℕ) ^ bits : ℕ) n value = true := by
  obtain ⟨hv', hm'⟩ := Bool.and_eq_true_iff.mp hc
  have hv : 0 ≤ value := of_decide_eq_true hv'
  have hm : value.toNat &&& mask bits n = mask bits n := of_decide_eq_true hm'
  have h := mask_implies_guards bits n value.toNat hm
  rwa [Int.toNat_of_nonneg hv] at h
end W113Vega13.PackedGuardMask

namespace W113Vega13.FastPacked
def guard (bits : ℕ) : ℤ := ((2 : ℕ) ^ bits : ℕ)
def base (bits : ℕ) : ℤ := ((2 : ℕ) ^ (bits + 1) : ℕ)
def check {n : ℕ} (bits : ℕ) (bound : ℤ) (lhs rhs : List (ℕ × PackedRadix.Entry n)) : Bool :=
  decide (0 ≤ bound ∧
    bound * ((PackedRadix.totalWeight lhs : ℤ) + (PackedRadix.totalWeight rhs : ℤ)) < guard bits) &&
    PackedGuardMask.check bits n (PackedRadix.pack (base bits) (fun _ : Fin n => guard bits) +
      PackedRadix.sumPacked (PackedRadix.entriesValue lhs) - PackedRadix.sumPacked (PackedRadix.entriesValue rhs))
theorem implies_digit_check {n : ℕ} (bits : ℕ) (bound : ℤ)
    (lhs rhs : List (ℕ × PackedRadix.Entry n)) (hc : check bits bound lhs rhs = true) :
    PackedRadix.checkPacked (base bits) (guard bits) bound lhs rhs = true := by
  obtain ⟨hb', hm⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb, hmass⟩ := of_decide_eq_true hb'
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply decide_eq_true
    refine ⟨hb, hmass, ?_⟩
    simp only [guard, base, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    omega
  · exact PackedGuardMask.check_sound bits n _ hm
def checkMatrix (bits : ℕ) (bound : ℤ)
    (lhs rhs : List (ℕ × PackedMatrix.MatrixEntry)) : Bool :=
  check bits bound (PackedMatrix.asEntries lhs) (PackedMatrix.asEntries rhs)
theorem checkMatrix_sound (bits : ℕ) (bound : ℤ)
    (lhs rhs : List (ℕ × PackedMatrix.MatrixEntry))
    (hl : ∀ t ∈ lhs, PackedRadix.Correct (base bits) bound (PackedMatrix.entry t.2))
    (hr : ∀ t ∈ rhs, PackedRadix.Correct (base bits) bound (PackedMatrix.entry t.2))
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : checkMatrix bits bound lhs rhs = true) :
    QuadraticCertificate.eval (QuadraticCertificate.combination (PackedMatrix.asMatrices rhs)) x ≤
      QuadraticCertificate.eval (QuadraticCertificate.combination (PackedMatrix.asMatrices lhs)) x :=
  PackedMatrix.check_sound (base bits) (guard bits) bound lhs rhs hl hr x hx
    (implies_digit_check bits bound (PackedMatrix.asEntries lhs) (PackedMatrix.asEntries rhs) hc)
end W113Vega13.FastPacked

namespace W113Vega13.SidonResidual
open SidonPacking
theorem coefficient_bounds (M : ℤ) (q : Q) (hM : 0 ≤ M)
    (hEntries : ∀ i j, -M ≤ q i j ∧ q i j ≤ M) (k : Fin 213) :
    -(2*M) ≤ coefficients q k ∧ coefficients q k ≤ 2*M := by
  by_cases h : ∃ (i j : Fin 13), k = slot i j
  · obtain ⟨i, j, rfl⟩ := h
    rw [coefficients_slot]
    by_cases hdiag : i = j
    · subst j
      simp only [if_true]
      have hb := hEntries i i
      omega
    · simp only [if_neg hdiag]
      have hb := hEntries i j
      have hb' := hEntries j i
      omega
  · have empty (i j : Fin 13) : k ≠ slot i j := fun he => h ⟨i, j, he⟩
    simp only [coefficients, if_neg (empty _ _), Finset.sum_const_zero]
    omega
theorem pack_constant_guard (bits n : ℕ) :
    PackedRadix.pack (FastPacked.base bits) (fun _ : Fin n => FastPacked.guard bits) =
      (PackedGuardMask.mask bits n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change FastPacked.guard bits + FastPacked.base bits *
      PackedRadix.pack (FastPacked.base bits) (fun _ : Fin n => FastPacked.guard bits) = _
    rw [ih, PackedGuardMask.mask]
    simp only [Nat.cast_add, Nat.cast_mul, FastPacked.guard, FastPacked.base]
def maskedValue (bits : ℕ) (q : Q) : ℤ :=
  (PackedGuardMask.mask bits 213 : ℤ) + matrixValue (FastPacked.base bits) q
theorem eval_nonneg_of_mask (bits : ℕ) (M : ℤ) (q : Q) (hM : 0 ≤ M)
    (hEntries : ∀ i j, -M ≤ q i j ∧ q i j ≤ M)
    (hGuard : 2*M < FastPacked.guard bits)
    (hMask : PackedGuardMask.check bits 213 (maskedValue bits q) = true)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ QuadraticCertificate.eval q x := by
  have hb : FastPacked.base bits = 2 * FastPacked.guard bits := by
    simp only [FastPacked.base, FastPacked.guard, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hbase : 0 < FastPacked.base bits := by rw [hb]; omega
  have he : PackedRadix.pack (FastPacked.base bits)
      (fun k => FastPacked.guard bits + coefficients q k) = maskedValue bits q := by
    calc
      _ = PackedRadix.pack (FastPacked.base bits) (fun _ : Fin 213 => FastPacked.guard bits) +
          PackedRadix.pack (FastPacked.base bits) (coefficients q) :=
        PackedRadix.pack_add _ _ _
      _ = _ := by rw [pack_constant_guard, pack_coefficients]; rfl
  have hc := PackedGuardMask.check_sound bits 213 (maskedValue bits q) hMask
  have hn := PackedRadix.checkGuards_sound (FastPacked.base bits) (FastPacked.guard bits)
    (coefficients q) hbase (fun k => by
      have hu := coefficient_bounds M q hM hEntries k
      omega) (by rw [he]; exact hc)
  apply QuadraticCertificate.eval_nonneg_of_symmetric_coefficients q x hx
  intro i j _
  have hpos := hn (slot i j)
  rw [coefficients_slot] at hpos
  by_cases h : i = j
  · subst j
    simp only [if_true] at hpos
    omega
  · simpa only [if_neg h] using hpos
end W113Vega13.SidonResidual

namespace W113Vega13.PackedAffineProgram
open scoped BigOperators
open QuadraticCertificate AffineEnergy AffinePackedValue AffineCoeffBound AffineCapacity
def lhs {K : Type*} [Fintype K] (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) : Quadratic 13 :=
  sumMatrices Finset.univ fun k => scale (b k) (margin R (D k) (A k))
def bound {K : Type*} [Fintype K] {m : ℕ}
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (densityBound : ℤ) : ℤ :=
  (∑ k, (b k : ℤ) * marginBound (D k) (A k)) + genBound forms pt st d densityBound
def masked {K : Type*} [Fintype K] {m : ℕ} (bits : ℕ)
    (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (densityValue : ℤ) : ℤ :=
  (PackedGuardMask.mask bits 213 : ℤ) +
    ((∑ k, (b k : ℤ) * marginVal (FastPacked.base bits) R (D k) (A k)) -
      genVal (FastPacked.base bits) forms pt st d densityValue)
theorem sound {K : Type*} [Fintype K] [Nonempty K] {m : ℕ} (bits : ℕ)
    (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (lo hi : K → Fin 13 → Implication m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (den : Quadratic 13)
    (Mden Vden : ℤ) (hdB : Cap den Mden)
    (hdV : SidonPacking.matrixValue (FastPacked.base bits) den = Vden)
    (hb : ∀ k, 0 < b k) (hc : ∀ k, checkPolicy forms (D k) (A k) (lo k) (hi k) = true)
    (hguard : 2 * bound D b A forms pt st d Mden < FastPacked.guard bits)
    (hpacked : PackedGuardMask.check bits 213 (masked bits R D b A forms pt st d Vden) = true)
    (x : Fin 13 → ℝ) (hS : (∑ j, x j) = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ j, 0 ≤ evalLinear (forms j) x) (hd : 0 ≤ eval den x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * AffineSelectors.energy R s ≤ 1 := by
  let q := sub (lhs R D b A) (generators forms pt st d den)
  let M := bound D b A forms pt st d Mden
  have hcap : Cap q M := by
    apply cap_sub _ (cap_generators forms pt st d den Mden hdB)
    exact cap_sum Finset.univ _ _ (fun k _ => cap_scale (b k) (cap_margin R (D k) (A k)))
  have hcMask : PackedGuardMask.check bits 213 (SidonResidual.maskedValue bits q) = true := by
    simpa only [q, lhs, SidonResidual.maskedValue, mv_sub, mv_sum, mv_scale, mv_margin,
      mv_generators, hdV, masked] using hpacked
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hcap 0 0)
  have hpos := SidonResidual.eval_nonneg_of_mask bits M q hM0
    (fun i j => abs_le.mp (hcap i j)) hguard hcMask x hx
  change 0 ≤ eval (sub (lhs R D b A) (generators forms pt st d den)) x at hpos
  rw [eval_sub] at hpos
  have hTot := (eval_generators_nonneg forms pt st d den x hf hd).trans (sub_nonneg.mp hpos)
  have capacity (k : K) := checkPolicy_sound forms (D k) (A k) (lo k) (hi k) x hx hf (hc k)
  apply half_of_integer_margins R x hS A D b (fun k => (capacity k).1) hb
    (fun k => (capacity k).2.1) (fun k => (capacity k).2.2)
  simpa only [lhs, eval_sumMatrices, eval_scale] using hTot
end W113Vega13.PackedAffineProgram

namespace W113Vega13.CompactAffineLeaf
open scoped BigOperators
open AffineCodec QuadraticCertificate
def mulProd {m : ℕ} (sc : ℕ) (ts : List (ProductTerm m)) : List (ProductTerm m) :=
  ts.map fun t => (sc * t.1, t.2)
def mulSq (sc : ℕ) (ts : List (SquareTerm 13)) : List (SquareTerm 13) :=
  ts.map fun t => (sc * t.1, t.2)
def mix {m : ℕ} (sc : ℕ) (p : Policy m) : ℕ :=
  p.weight * (sc / p.denominator ^ 2)
def capOK {m k : ℕ} (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m) :=
  decide (∀ i, checkDecoded f (p i) = true)
def boundOK {m k : ℕ} (bits sc : ℕ) (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  decide (2 * PackedAffineProgram.bound (fun i => (p i).denominator) (fun i => mix sc (p i))
    (fun i => (p i).matrix) f (mulProd sc pt) (mulSq sc st) 0 0 < FastPacked.guard bits)
def maskOK {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  PackedGuardMask.check bits 213 (PackedAffineProgram.masked bits R
    (fun i => (p i).denominator) (fun i => mix sc (p i)) (fun i => (p i).matrix)
    f (mulProd sc pt) (mulSq sc st) 0 0)
theorem sound {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13))
    (hp : ∀ i, 0 < mix sc (p i)) (hc : capOK f p = true)
    (hg : boundOK bits sc f p pt st = true) (hm : maskOK R bits sc f p pt st = true)
    (x : Fin 13 → ℝ) (hs : (∑ i, x i) = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ i, 0 ≤ evalLinear (f i) x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * AffineSelectors.energy R s ≤ 1 := by
  apply PackedAffineProgram.sound bits R (fun i => (p i).denominator)
    (fun i => mix sc (p i)) (fun i => (p i).matrix) f
    (fun i => (p i).lower) (fun i => (p i).upper)
    (mulProd sc pt) (mulSq sc st) 0 (fun _ _ => 0) 0 0
  · intro i j; simp
  · simp [SidonPacking.matrixValue]
  · exact hp
  · intro i
    exact (Bool.and_eq_true_iff.mp (of_decide_eq_true hc i)).2
  · exact of_decide_eq_true hg
  · exact hm
  · exact hs
  · exact hx
  · exact hf
  · simp [eval]
end W113Vega13.CompactAffineLeaf

namespace W113Vega13.CachedRows
open scoped BigOperators
open QuadraticCertificate AffineCapacity AffineCodec
inductive Row where
  | diag (z : ℕ)
  | raw (bits value len cert : ℕ)
structure Data where
  D : ℕ
  a : ℕ
  tags : ℕ
  extras : List Row
def atRow (p : Data) (i : Fin 13) : Row :=
  let tag := (p.tags >>> (4*i.val)) % 16
  if tag = 0 then .diag 0 else if tag = 1 then .diag p.D
  else p.extras.getD (tag-2) (.diag 0)
def digit (bits value : ℕ) (j : Fin 13) : ℤ :=
  (((value >>> (bits*j.val)) % (2^bits) : ℕ) : ℤ) - ((2^(bits-1):ℕ):ℤ)
def row (i : Fin 13) : Row → Linear 13
  | .diag z => basis z i
  | .raw bits value _ _ => digit bits value
def matrix (p : Data) : Quadratic 13 := fun i => row i (atRow p i)
def pairReader (m : ℕ) : Reader (Implication m × Implication m) := do
  let l ← readImplication m
  let u ← readImplication m
  return (l,u)
def bounds (m len v : ℕ) : Option (Implication m × Implication m) :=
  match pairReader m (PolicyRadix.bytes len v) with
  | some (p,[]) => some p
  | _ => none
def checkOne {m : ℕ} (f : Fin m → Linear 13) (D : ℕ) (i : Fin 13) : Row → Bool
  | .diag z => decide (z ≤ D)
  | .raw bits value len cert =>
    match bounds m len cert with
    | none => false
    | some (lo,hi) => checkRow f (digit bits value) lo &&
      checkRow f (fun j => basis D i j - digit bits value j) hi
theorem checkOne_sound {m : ℕ} (f : Fin m → Linear 13) (D : ℕ) (i : Fin 13) (r : Row)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (hc : checkOne f D i r = true) :
    0 ≤ evalLinear (row i r) x ∧ evalLinear (row i r) x ≤ (D : ℝ)*x i := by
  cases r with
  | diag z =>
    simp only [row, eval_basis]
    have hz : z ≤ D := of_decide_eq_true hc
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (hx _),
      mul_le_mul_of_nonneg_right (by exact_mod_cast hz) (hx _)⟩
  | raw bits v len cert =>
    cases hb : bounds m len cert with
    | none => simp [checkOne,hb] at hc
    | some p =>
      rcases p with ⟨lo,hi⟩
      simp only [checkOne,hb,Bool.and_eq_true] at hc
      have hl := checkRow_sound f (digit bits v) lo x hx hf hc.1
      have hu := checkRow_sound f (upperRow (fun _ => digit bits v) D i) hi x hx hf hc.2
      rw [eval_upperRow] at hu
      exact ⟨hl, sub_nonneg.mp hu⟩
def check {m : ℕ} (f : Fin m → Linear 13) (p : Data) : Bool :=
  decide (0 < p.D) && (decide (∀ i, checkOne f p.D i (atRow p i) = true) &&
    decide (∀ j, 2 * (∑ i, matrix p i j) = (p.D : ℤ)))
theorem sound {m : ℕ} (f : Fin m → Linear 13) (p : Data) (x : Fin 13 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x) (hc : check f p = true) :
    0 < p.D ∧ (∀ j, 2 * (∑ i, matrix p i j) = (p.D : ℤ)) ∧
    ∀ i, 0 ≤ AffineSelectors.line (matrix p) x i ∧
      AffineSelectors.line (matrix p) x i ≤ (p.D : ℝ) * x i := by
  obtain ⟨hd,h⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hr,hm⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true hd, of_decide_eq_true hm,
    fun i => checkOne_sound f p.D i (atRow p i) x hx hf (of_decide_eq_true hr i)⟩
end W113Vega13.CachedRows

namespace W113Vega13.PackedAffineProgram
open scoped BigOperators
open QuadraticCertificate AffineEnergy AffinePackedValue AffineCoeffBound AffineCapacity
theorem energy_only {K : Type*} [Fintype K] [Nonempty K] {m : ℕ} (bits : ℕ)
    (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (den : Quadratic 13)
    (Mden Vden : ℤ) (hdB : Cap den Mden)
    (hdV : SidonPacking.matrixValue (FastPacked.base bits) den = Vden)
    (hguard : 2 * bound D b A forms pt st d Mden < FastPacked.guard bits)
    (hpacked : PackedGuardMask.check bits 213 (masked bits R D b A forms pt st d Vden) = true)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ j, 0 ≤ evalLinear (forms j) x) (hd : 0 ≤ eval den x) :
    0 ≤ ∑ k, (b k : ℝ) * eval (margin R (D k) (A k)) x := by
  let q := sub (lhs R D b A) (generators forms pt st d den)
  let M := bound D b A forms pt st d Mden
  have hcap : Cap q M := by
    apply cap_sub _ (cap_generators forms pt st d den Mden hdB)
    exact cap_sum Finset.univ _ _ (fun k _ => cap_scale (b k) (cap_margin R (D k) (A k)))
  have hcMask : PackedGuardMask.check bits 213 (SidonResidual.maskedValue bits q) = true := by
    simpa only [q, lhs, SidonResidual.maskedValue, mv_sub, mv_sum, mv_scale, mv_margin,
      mv_generators, hdV, masked] using hpacked
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hcap 0 0)
  have hpos := SidonResidual.eval_nonneg_of_mask bits M q hM0
    (fun i j => abs_le.mp (hcap i j)) hguard hcMask x hx
  change 0 ≤ eval (sub (lhs R D b A) (generators forms pt st d den)) x at hpos
  rw [eval_sub] at hpos
  have hTot := (eval_generators_nonneg forms pt st d den x hf hd).trans (sub_nonneg.mp hpos)
  simpa only [lhs, eval_sumMatrices, eval_scale] using hTot
end W113Vega13.PackedAffineProgram

namespace W113Vega13.CachedLeaf
open scoped BigOperators
open QuadraticCertificate CachedRows
open CompactAffineLeaf (mulProd mulSq)
def mix (sc : ℕ) (p : CachedRows.Data) : ℕ :=
  (p.a * sc) / p.D ^ 2
def capOK {m k : ℕ} (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data) :=
  decide (∀ i, CachedRows.check f (p i) = true)
def boundOK {m k : ℕ} (bits sc : ℕ) (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  decide (2 * PackedAffineProgram.bound (fun i => (p i).D) (fun i => mix sc (p i))
    (fun i => matrix (p i)) f (mulProd sc pt) (mulSq sc st) 0 0 < FastPacked.guard bits)
def maskOK {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  PackedGuardMask.check bits 213 (PackedAffineProgram.masked bits R
    (fun i => (p i).D) (fun i => mix sc (p i)) (fun i => matrix (p i))
    f (mulProd sc pt) (mulSq sc st) 0 0)
theorem sound {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13))
    (hp : ∀ i, 0 < mix sc (p i)) (hc : capOK f p = true)
    (hg : boundOK bits sc f p pt st = true) (hm : maskOK R bits sc f p pt st = true)
    (x : Fin 13 → ℝ) (hs : (∑ i, x i) = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ i, 0 ≤ evalLinear (f i) x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * AffineSelectors.energy R s ≤ 1 := by
  have hr (i) := CachedRows.sound f (p i) x hx hf (of_decide_eq_true hc i)
  apply AffineEnergy.half_of_integer_margins R x hs (fun i => matrix (p i))
    (fun i => (p i).D) (fun i => mix sc (p i)) (fun i => (hr i).1) hp
    (fun i => (hr i).2.1) (fun i => (hr i).2.2)
  apply PackedAffineProgram.energy_only bits R (fun i => (p i).D) (fun i => mix sc (p i))
    (fun i => matrix (p i)) f (mulProd sc pt) (mulSq sc st) 0 (fun _ _ => 0) 0 0
  · intro i j; simp
  · simp [SidonPacking.matrixValue]
  · exact of_decide_eq_true hg
  · exact hm
  · exact hx
  · exact hf
  · simp [eval]
end W113Vega13.CachedLeaf

namespace W113Vega13.FiveBitIndex
def flag (c : Fin 32) (i : Fin 5) := c.val.testBit (4-i.val)
def code (b : Fin 5 → Bool) : Fin 32 :=
  ⟨(if b 0 then 16 else 0) + (if b 1 then 8 else 0) +
    (if b 2 then 4 else 0) + (if b 3 then 2 else 0) + (if b 4 then 1 else 0), by
    split <;> split <;> split <;> split <;> split <;> decide⟩
set_option maxRecDepth 100000 in
theorem reconstruct : ∀ (b : Fin 5 → Bool) (i : Fin 5), flag (code b) i = b i := by
  have ht : ∀ a b c d e : Bool, ∀ i : Fin 5,
      flag (code ![a,b,c,d,e]) i = ![a,b,c,d,e] i := by decide +kernel
  intro f i
  have he : f = ![f 0,f 1,f 2,f 3,f 4] := by funext j; fin_cases j <;> rfl
  simpa only [← he] using ht (f 0) (f 1) (f 2) (f 3) (f 4) i
end W113Vega13.FiveBitIndex

namespace W113Vega13.ChildRouter
open scoped BigOperators
open CanonicalCaseTable FiveBitIndex
abbrev SolvesCell (c : Fin 32) : Prop :=
  ∀ w : Vertex → ℝ, Admissible w → InStrongCell (OuterForms.bits c.val) w → SparseHalf w
theorem route {P : Fin 32 → Prop} (solve : ∀ c, P c → SolvesCell c)
    (w : Vertex → ℝ) (hw : Admissible w) (hp : P (code (chosen w))) : SparseHalf w := by
  apply chosen_case w hw
  intro hc
  apply solve (code (chosen w)) hp w hw
  have he : OuterForms.bits (code (chosen w)).val = chosen w :=
    funext (reconstruct (chosen w))
  rw [he]
  exact hc

/-- The easy crown branch is discharged before this finite enumeration. -/
theorem h1_of_region_proofs (solve : ∀ c : Fin 32, SolvesCell c) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  apply h1_of_sparse_half
  intro w hw
  exact route (P := fun _ => True) (fun c _ => solve c) w hw True.intro

/-- An endpoint or affine certificate may also use the ordered-energy lower bound. -/
theorem transferDense (c : Fin 32)
    (cert : ∀ x : Fin 13 → ℝ, (∀ i, 0 ≤ x i) → (∑ i, x i) = 1 →
      QuadraticCertificate.Valid (FlatCases.roots c.val true) x →
      4 < 25 * AffineSelectors.energy FlatCases.graph x → FlatCases.goal x) :
    SolvesCell c := by
  intro w hw hc
  apply FlatVega.sparse_half_of_flat
  apply cert (FlatVega.weights w) (fun i => hw.nonneg _) (FlatVega.weights_mass w hw)
    (CanonicalCaseTable.valid c.val true w hw hc)
  have eq := FlatTransport.energy_transport FlatVega.flatten Adj FlatVega.graph
    FlatVega.graph_agrees (FlatVega.weights w)
  have pull : (fun v => FlatVega.weights w (FlatVega.flatten v)) = w := by
    funext v
    simp only [FlatVega.weights, Equiv.symm_apply_apply]
  rw [pull] at eq
  change 4 < 25 * AffineSelectors.energy FlatVega.graph (FlatVega.weights w)
  rw [← eq]
  exact hw.dense

end W113Vega13.ChildRouter

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
def t0 := roots 8 true
def l0 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1212 := AffineClosure.negative t0 l0
def l1212 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t3354 := AffineClosure.negative t1212 l1212
def l3354 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3355 := AffineClosure.positive t3354 l3354
def l3355 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,1]
def t3356 := AffineClosure.positive t3355 l3355
def l3356 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t3596 := AffineClosure.negative t3356 l3356
def l3596 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3706 := AffineClosure.negative t3596 l3596
def l3706 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t3798 := AffineClosure.negative t3706 l3706
def l3798 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t4116 := AffineClosure.negative t3798 l3798
def l4116 : Linear 13 := ![1,-1,-1,-1,1,-1,-1,1,-1,-1,1,1,-1]
def t4430 := AffineClosure.negative t4116 l4116
def l4430 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4431 := AffineClosure.positive t4430 l4430
def l4431 : Linear 13 := ![-1,1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t4432 := AffineClosure.positive t4431 l4431
def l4432 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t4433 := AffineClosure.positive t4432 l4432
def l4433 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4434 := AffineClosure.positive t4433 l4433
def l4434 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t4435 := AffineClosure.positive t4434 l4434
def t4436 := AffineClosure.negative t4434 l4434
def l4436 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,1]
def t4437 := AffineClosure.positive t4436 l4436
def t4438 := AffineClosure.negative t4436 l4436
def l4438 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t4439 := AffineClosure.positive t4438 l4438
def l4439 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t4440 := AffineClosure.positive t4439 l4439
def l4440 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t4441 := AffineClosure.positive t4440 l4440
def t4442 := AffineClosure.negative t4440 l4440
def l4442 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t4443 := AffineClosure.positive t4442 l4442
def t4444 := AffineClosure.negative t4442 l4442
def t4445 := AffineClosure.negative t4439 l4439
def l4445 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t4446 := AffineClosure.positive t4445 l4445
def t4447 := AffineClosure.negative t4445 l4445
def l4447 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,1,-1,-1,1]
def t4448 := AffineClosure.positive t4447 l4447
def l4448 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t4449 := AffineClosure.positive t4448 l4448
def t4450 := AffineClosure.negative t4448 l4448
def t4451 := AffineClosure.negative t4447 l4447
def t4452 := AffineClosure.negative t4438 l4438
def t4453 := AffineClosure.negative t4433 l4433
def l4453 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,1,1]
def t4454 := AffineClosure.positive t4453 l4453
def l4454 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t4455 := AffineClosure.positive t4454 l4454
def t4456 := AffineClosure.negative t4454 l4454
def l4456 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t4457 := AffineClosure.positive t4456 l4456
def t4458 := AffineClosure.negative t4456 l4456
def l4458 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t4459 := AffineClosure.positive t4458 l4458
def t4460 := AffineClosure.negative t4458 l4458
def t4461 := AffineClosure.negative t4453 l4453
def l4461 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t4462 := AffineClosure.positive t4461 l4461
def t4463 := AffineClosure.negative t4461 l4461
def l4463 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t4464 := AffineClosure.positive t4463 l4463
def t4465 := AffineClosure.negative t4463 l4463
def l4465 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t4466 := AffineClosure.positive t4465 l4465
def t4467 := AffineClosure.negative t4465 l4465
def l4467 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t4468 := AffineClosure.positive t4467 l4467
def t4469 := AffineClosure.negative t4467 l4467
def t4470 := AffineClosure.negative t4432 l4432
def l4470 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4471 := AffineClosure.positive t4470 l4470
def l4471 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t4472 := AffineClosure.positive t4471 l4471
def l4472 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4473 := AffineClosure.positive t4472 l4472
def t4474 := AffineClosure.negative t4472 l4472
def t4475 := AffineClosure.negative t4471 l4471
def l4475 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,1,-1,-1]
def t4476 := AffineClosure.positive t4475 l4475
def l4476 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t4477 := AffineClosure.positive t4476 l4476
def l4477 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t4478 := AffineClosure.positive t4477 l4477
def t4479 := AffineClosure.negative t4477 l4477
def l4479 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t4480 := AffineClosure.positive t4479 l4479
def t4481 := AffineClosure.negative t4479 l4479
def t4482 := AffineClosure.negative t4476 l4476
def l4482 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t4483 := AffineClosure.positive t4482 l4482
def t4484 := AffineClosure.negative t4482 l4482
def l4484 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t4485 := AffineClosure.positive t4484 l4484
def t4486 := AffineClosure.negative t4484 l4484
def l4486 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t4487 := AffineClosure.positive t4486 l4486
def l4487 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t4488 := AffineClosure.positive t4487 l4487
def l4488 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t4489 := AffineClosure.positive t4488 l4488
def t4490 := AffineClosure.negative t4488 l4488
def l4490 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t4491 := AffineClosure.positive t4490 l4490
def l4491 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4492 := AffineClosure.positive t4491 l4491
def t4493 := AffineClosure.negative t4491 l4491
def t4494 := AffineClosure.negative t4490 l4490
def t4495 := AffineClosure.negative t4487 l4487
def l4495 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4496 := AffineClosure.positive t4495 l4495
def t4497 := AffineClosure.negative t4495 l4495
def t4498 := AffineClosure.negative t4486 l4486
def l4498 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t4499 := AffineClosure.positive t4498 l4498
def t4500 := AffineClosure.negative t4498 l4498
def t4501 := AffineClosure.negative t4475 l4475
def l4501 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t4502 := AffineClosure.positive t4501 l4501
def l4502 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4503 := AffineClosure.positive t4502 l4502
def l4503 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t4504 := AffineClosure.positive t4503 l4503
def l4504 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t4505 := AffineClosure.positive t4504 l4504
def l4505 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t4506 := AffineClosure.positive t4505 l4505
def t4507 := AffineClosure.negative t4505 l4505
def t4508 := AffineClosure.negative t4504 l4504
def t4509 := AffineClosure.negative t4503 l4503
def l4509 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,1,-1,-1,-1]
def t4510 := AffineClosure.positive t4509 l4509
def t4511 := AffineClosure.negative t4509 l4509
def l4511 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t4512 := AffineClosure.positive t4511 l4511
def t4513 := AffineClosure.negative t4511 l4511
def l4513 : Linear 13 := ![1,-1,-1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t4514 := AffineClosure.positive t4513 l4513
def t4515 := AffineClosure.negative t4513 l4513
def t4516 := AffineClosure.negative t4502 l4502
def t4517 := AffineClosure.negative t4501 l4501
def l4517 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t4518 := AffineClosure.positive t4517 l4517
def l4518 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4519 := AffineClosure.positive t4518 l4518
def l4519 : Linear 13 := ![1,1,-1,1,1,-1,-1,1,-1,1,-1,-1,1]
def t4520 := AffineClosure.positive t4519 l4519
def l4520 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t4521 := AffineClosure.positive t4520 l4520
def t4522 := AffineClosure.negative t4520 l4520
def l4522 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,-1]
def t4523 := AffineClosure.positive t4522 l4522
def t4524 := AffineClosure.negative t4522 l4522
def t4525 := AffineClosure.negative t4519 l4519
def t4526 := AffineClosure.negative t4518 l4518
def t4527 := AffineClosure.negative t4517 l4517
def t4528 := AffineClosure.negative t4470 l4470
def l4528 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t4529 := AffineClosure.positive t4528 l4528
def l4529 : Linear 13 := ![-1,-1,1,-1,1,1,1,-1,1,-1,-1,-1,1]
def t4530 := AffineClosure.positive t4529 l4529
def l4530 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4531 := AffineClosure.positive t4530 l4530
def t4532 := AffineClosure.negative t4530 l4530
def t4533 := AffineClosure.negative t4529 l4529
def l4533 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t4534 := AffineClosure.positive t4533 l4533
def t4535 := AffineClosure.negative t4533 l4533
def l4535 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t4536 := AffineClosure.positive t4535 l4535
def t4537 := AffineClosure.negative t4535 l4535
def t4538 := AffineClosure.negative t4528 l4528
def l4538 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,1,-1,-1]
def t4539 := AffineClosure.positive t4538 l4538
def l4539 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4540 := AffineClosure.positive t4539 l4539
def l4540 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4541 := AffineClosure.positive t4540 l4540
def t4542 := AffineClosure.negative t4540 l4540
def t4543 := AffineClosure.negative t4539 l4539
def t4544 := AffineClosure.negative t4538 l4538
end W113Vega13.C08

namespace W113Vega13.C08.N4435
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4435
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4435.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x6581cc57f23da58f466ef8,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0xccfbd6df2ccdbfc30e43c,0x1001001010021,[.raw 2 0x1f7ddfd 19 0x13902053605301422021f041e02180210140f]⟩,⟨2,0xbd4f075f0f11ac1d2cce5c,0x1001001020011,[.raw 2 0x1f7dff5 32 0x1390232360f3501aa30062b01aa2230200e1f2e1e061c061b4418500f02cf19]⟩,⟨2,0x755ec5621221ea31d34712,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x377a0e98842eab7c34be70,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x52a2771d049b8fc5635988,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x3da28ce19bb656e81393e2,0x111001020011,[.raw 2 0x357dff5 8 0x12e020135022404]⟩,⟨2,0x57aef7d950b5c6eac8cadc,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0xe222ce0c5ab8df015f8736,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x1390131012d022308053605301422021f041e02180210140f]⟩,⟨2,0x70999d91dfa43f92313690,0x1110010001112,[.raw 2 0x15f7f57 14 0x1320201390131022d012702230a]⟩,⟨2,0x22a0604e63d3be032ce13c,0x120100111100,[.raw 2 0x37df55f 16 0x1360131012d02230801390131013006]⟩,⟨2,0xb63134ca48681dbe4d0918,0x101201010001,[.raw 2 0x377ddfd 19 0x12d0205390a3105270221021902140410140f]⟩,⟨2,0x4c7fa51d9079fc2e29b36e,0x110211001011,[.raw 2 0x35f5f75 10 0x1300224020306013302]⟩,⟨2,0x35d725a8689f5f82d861e2,0x1001001120001,[.raw 2 0x1f7d7fd 14 0x1390131012d0223080136020704]⟩,⟨2,0x1e09c38e7e4b96e1a92caa,0x101101020001,[.raw 2 0x375dffd 12 0x12d02013701360131022308]⟩,⟨2,0x1db008320a1d8832d4aa00,0x1001020111100,[.raw 2 0x1f7f55f 8 0x135020130022404]⟩,⟨2,0x472fbe2de8f9e042068e8a,0x1010010121110,[.raw 2 0x1df7757 12 0x13701360131022308012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4435.length) := [(0x409a38e2ef9d2379e963b0,3,26),(0xf2c6dcf3a81935e91053b8,3,38),(0x29b75d6f09e4e30de01be,3,40),(0x5d6fd5d6809c715e20696,13,43),(0x3150ecd4cbeafe777a9318,14,22),(0x75a43b68378f7b732cdddc,14,32),(0x142553cc617d71e0ddf6e6,15,43),(0xe58a46720d66a42d17410c,16,16),(0x465dd6809f665df28eced8,16,49),(0xbcdb185125c95f1053c8b0,17,17),(0xdd4e37bc8e4d0d6d3d40c,17,32),(0xd53497e911f06ec7ffc9e,17,43),(0x2db4f67d813927a644a1cc,18,43),(0x4a672d37e146100f39b7c,20,25),(0xda8c2b622937928c2efe4,21,22),(0x3472520df5d4b32adb4ad0,21,44),(0x61e89a9eb2320819bcb9f0,21,45),(0x17a607c047969479ea68cd4,21,48),(0x9f4a5bf4a27f8031ba832c,21,53),(0x42dabd84e416a43e0453d4,21,57),(0x3234e6f537cd4a73420c9c,22,25),(0x1124b32f547499570e2972c,22,31),(0x11cd8ce6d12ce0757b5b38e,22,53),(0x14f42097758eac475731ffa,22,57),(0x17e65770cfeb72e9dceeb0,23,24),(0x237912006b28e9e0351b552,23,45),(0xc546c27d8ad8e8784fc462,23,57),(0x557ba357cf229f10e6f6,24,38),(0x2f90f2bb71f33af4448ce78,24,49),(0x211cc15ef42ba6242961b4,24,57),(0xd3b22bf27a593bb708a85c,26,35),(0x31ddd262a1b83b761bf61f6,26,57),(0x531abe9d535092e04f9c60,27,32),(0x20040ec0fd69975903c6252,27,57),(0x364136aba988cf5de9fd14,28,32),(0x1f23b2f56be268537d286,28,43),(0x10bc02758dac0bfd2b2df5c,28,48),(0x49e345dfb9e5dc6fb8671a,28,57),(0x115adc76e108ab329b2750c,29,48),(0x2626786dc2cb94b2dece806,29,57),(0x405f0289c70fecd2fceab0,31,31),(0x32de5232babba08c098f10,31,32),(0x96b7440e6aff5e4cb12a0,31,43),(0x1209994408dc1bb7748f96,31,44),(0xf6364b2575889c4d9f414e,31,48),(0x2d1d8ba6bdf86b88603c00,32,32),(0x243a1a20994f0e999d7c8,32,38),(0xa93be16c35583c0d3bdda,32,42),(0x43a3daac6b59ddae2a804,32,43),(0xf4482ae0d9b296ecc872a8,33,35),(0x337fc00bbadc184abe0578,33,45),(0x3e253ca780c30f7c32eb8e,35,40),(0x1ebe025c0e9f5aef05a108,35,41),(0x7adbf3beb4683b349d630,35,42),(0x334d169e8d8caccd25fe6c,38,39),(0x531a4d1ad4b7e1e4f3c97,38,43),(0xfefa1151507b8c1f02606,38,44),(0x347ccbdd73b31981905396,38,48),(0x2f25d969c6721a8e9ed62,38,49),(0x967926b50d080b46bec10,38,53),(0x1312501710df470a2e8b3c,39,40),(0x27d8275086f1f546345c7,40,48),(0x36572afc7d72b957d61f9,40,53),(0xb316831d075f0e74dc903,40,57),(0x271c65d47aaae1abf6795,42,49),(0x3f0e6e2b9dfb79f0d5369,42,51),(0x2676a569581201efdc03a,42,57),(0xff6079c3a3d19054d498,43,43),(0xa4fab4323125df0dd45c,43,44),(0x9d80818ace422da09f6b,43,45),(0x26821e8d049936de08f6e0,43,48),(0x249e4cc0db4742ff912276,43,50),(0x2193714728f959f7c70fedf,47,54),(0x26aafa633850d51ad9b451,48,48),(0x2dbbf174b84ee81af868711,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4435 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4435

namespace W113Vega13.C08.N4437
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4437
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4437.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2c5f4,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,87724,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,43179,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩,⟨2,0x29cef,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,89073,0x1101001210001,[.raw 2 0x177ddfd 12 0x1380131012d022308012702]⟩,⟨2,53041,0x1101201010001,[.raw 2 0x177ddfd 10 0x1380131012d06012702]⟩,⟨2,0x26f17,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13a02013202]⟩,⟨2,51124,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x13a020132012d012706]⟩,⟨2,41747,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,12874,0x1001011020011,[.raw 2 0x1f75ff5 12 0x1370201360131012d022308]⟩,⟨2,80131,0x2110010001111,[.raw 2 0x35f7f55 6 0x13202013a02]⟩,⟨2,28600,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4437.length) := [(4615,0,0),(9402,0,1),(9200,0,2),(9170,0,3),(9012,0,4),(9601,0,5),(9256,0,6),(9349,0,7),(9592,0,8),(8765,0,9),(9038,0,10),(9516,0,11),(8947,0,12),(4525,1,1),(9382,1,2),(9120,1,3),(9000,1,4),(9645,1,5),(10060,1,6),(9717,1,7),(9664,1,8),(8571,1,9),(7900,1,10),(9898,1,11),(8213,1,12),(4633,2,2),(9670,2,3),(9748,2,4),(8957,2,5),(8004,2,6),(8557,2,7),(8962,2,8),(9827,2,9),(10760,2,10),(8618,2,11),(10773,2,12),(4889,3,3),(9505,3,4),(9090,3,5),(9158,3,6),(9223,3,7),(9067,3,8),(9813,3,9),(9568,3,10),(8650,3,11),(9593,3,12),(0x35283,3,14),(22367,3,38),(0x141997,3,46),(79511,3,50),(0xad586,3,51),(0xc3361,3,53),(69573,3,54),(0xbaa58,3,56),(4755,4,4),(8715,4,5),(9068,4,6),(9287,4,7),(8728,4,8),(9787,4,9),(10066,4,10),(8896,4,11),(10117,4,12),(5155,5,5),(10392,5,6),(9352,5,7),(10296,5,8),(8482,5,9),(7751,5,10),(9751,5,11),(7026,5,12),(3351,6,6),(8307,6,7),(10395,6,8),(7787,6,9),(10192,6,10),(9726,6,11),(10671,6,12),(0x343dc3,6,44),(0x3d7b5,6,54),(4739,7,7),(9321,7,8),(9386,7,9),(9511,7,10),(9091,7,11),(10038,7,12),(5147,8,8),(8477,8,9),(7736,8,10),(9740,8,11),(7017,8,12),(4885,9,9),(10725,9,10),(8645,9,11),(11846,9,12),(35558,9,43),(5130,10,10),(8536,10,11),(10161,10,12),(0x7c5ff,10,52),(5152,11,11),(8357,11,12),(5220,12,12),(44448,13,35),(49263,13,43),(19677,14,54),(862,15,43),(2935,16,43),(22919,17,43),(36475,18,43),(0x18840,21,58),(41270,22,52),(0x283e5,22,55),(0x32270,22,58),(0x28c92,24,35),(0x3e21c,24,36),(167,24,43),(0x2d032,24,47),(27772,24,58),(3014,27,43),(241,29,43),(0xa6784,32,45),(0x118d27,34,35),(11899,34,43),(0x5dcf4,34,47),(14251,35,38),(51812,35,40),(0x5fefd,35,45),(0x3b96a6,35,48),(0x3ce04a,35,50),(0x128fe2,35,51),(0xf1d96,35,53),(0x12d630,35,54),(0xe13ec,36,44),(24154,37,43),(0x30f49,39,45),(93296,39,48),(0x1cffc,39,49),(0x5696a,39,58),(1423,43,45),(51407,43,51),(0x47c2c,44,47),(61698,45,54),(0x17134f,45,55),(0x34d8d,46,48),(0x724ad,46,56),(0xb60d1,47,54),(0x951b4,48,48),(0xc8bc1,48,54),(0x57267,48,55),(0x2aadd6,48,58),(33057,49,52),(0x2ea9c,49,53),(0xa49a6,49,54),(84249,49,55),(0xa6429,51,52),(0x8b247,52,53),(0x1aa10,52,54),(0xfb572,52,58),(0xf61fd,53,58),(79825,56,56),(0xf144a,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(24,![8,21,-24,-7,-15,24,5,12,24,-20,-40,12,-35]),(254,![3,28,-32,-5,-3,13,-40,-18,13,-4,26,-2,20]),(16907,![0,0,2,-1,0,0,-2,1,0,-3,-3,1,4]),(71164,![1,-1,-2,1,-1,0,-1,4,0,1,0,-3,1]),(1218,![5,15,-26,-40,-5,-25,19,15,-25,14,4,36,11]),(1418,![6,9,-10,-12,-13,29,11,-22,29,-35,-12,25,-40]),(1258,![5,10,-2,-9,-2,-13,40,9,-13,29,-10,-2,-30]),(216,![2,-4,-25,-11,-8,16,-10,18,16,6,28,-40,-18])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4437 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4437

namespace W113Vega13.C08.N4441
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4441
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4441.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,13863,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x299ab,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩,⟨2,10774,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13802013902]⟩,⟨2,27284,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,75687,0x1101201010001,[.raw 2 0x177ddfd 10 0x1380131012d06012702]⟩,⟨2,85337,0x1200101111000,[.raw 2 0x1fdd57f 10 0x12f02013a0133013006]⟩,⟨2,0x21e3c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x288ea,0x1001010120001,[.raw 2 0x1f777fd 16 0x13d0131012d022308013c0136013006]⟩,⟨2,13302,0x1000101111200,[.raw 2 0x1fdd57f 10 0x13c02013a0133013006]⟩,⟨2,0x18fbb,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩,⟨2,37838,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x26771,0x210010001111,[.raw 2 0x3df7f55 10 0x13a0201330130012f06]⟩,⟨2,687,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4441.length) := [(1419,0,0),(3856,0,1),(4180,0,2),(3986,0,3),(3394,0,4),(4266,0,5),(4263,0,6),(3513,0,7),(3829,0,8),(4001,0,9),(4364,0,10),(4339,0,11),(3702,0,12),(2091,1,1),(3870,1,2),(3680,1,3),(3938,1,4),(3018,1,5),(3701,1,6),(3271,1,7),(3663,1,8),(4433,1,9),(3492,1,10),(4149,1,11),(4824,1,12),(1875,2,2),(4399,2,3),(3879,2,4),(3446,2,5),(3478,2,6),(4338,2,7),(3512,2,8),(3957,2,9),(3491,2,10),(3406,2,11),(4355,2,12),(1652,3,3),(3655,3,4),(4240,3,5),(3731,3,6),(3104,3,7),(4222,3,8),(2503,3,9),(5130,3,10),(4263,3,11),(2369,3,12),(65777,3,14),(4883,3,32),(0x95a30,3,36),(0x20abb,3,37),(40770,3,38),(0x5095d,3,45),(0x3c9af,3,47),(0x155d93,3,49),(0x17f7d6,3,51),(0x157150,3,59),(1770,4,4),(4556,4,5),(3831,4,6),(3680,4,7),(3832,4,8),(3935,4,9),(3902,4,10),(3853,4,11),(3609,4,12),(1646,5,5),(3516,5,6),(4058,5,7),(3998,5,8),(3317,5,9),(3713,5,10),(3804,5,11),(3940,5,12),(1940,6,6),(4709,6,7),(3764,6,8),(4832,6,9),(3193,6,10),(2628,6,11),(3788,6,12),(0x31cb2,6,58),(1999,7,7),(4315,7,8),(3518,7,9),(4346,7,10),(3701,7,11),(2037,7,12),(1695,8,8),(3712,8,9),(3421,8,10),(3902,8,11),(4003,8,12),(1344,9,9),(4413,9,10),(4502,9,11),(2981,9,12),(41277,9,60),(2065,10,10),(2929,10,11),(4365,10,12),(1542,11,11),(5044,11,12),(1926,12,12),(0x662db,12,60),(0x5893a,12,61),(55914,14,35),(1108,14,43),(55390,14,61),(0x3fba6,20,60),(0x5139a,22,60),(0x3e80c,22,61),(0x3030f,24,49),(53476,25,58),(62881,29,32),(0x274a1,29,45),(0x1ce21,31,35),(0x21f02,32,47),(0x353c1,32,48),(54448,32,49),(0x8f690,32,52),(0x402f0,34,60),(0x27b2b1,35,36),(46664,35,38),(0x1fec8d,35,47),(0x4450d,35,48),(0x5654a,35,49),(0x107c00,35,59),(0x304c28,35,61),(0x45ee2,36,58),(5032,38,43),(15761,38,52),(0x4c361,39,45),(0xdec90,39,49),(38095,43,45),(44970,43,47),(30848,43,48),(2942,43,49),(2826,43,54),(9152,43,58),(61036,43,61),(0x477e8,44,49),(0x3e92a,45,47),(0x14f14c,45,60),(0xa7ced,48,48),(0x6b7a4,48,53),(54757,48,55),(0x14f820,48,61),(0x31ce0f,49,61),(0x61b03,50,60),(0x3d3ee,50,61),(0x8c5c7,51,60),(0x19aef,52,53),(0x10e01a,52,61),(0x63a56,56,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(831,![0,3,1,0,0,-1,-3,-3,-1,-4,-1,4,4]),(336,![3,31,11,-1,-1,-8,-29,-28,-8,-40,-6,35,38]),(400,![3,-13,-3,18,11,-6,-1,-31,-6,21,40,3,11]),(78,![3,-40,-34,16,22,22,-31,-4,24,-7,-25,0,15]),(2853,![40,20,-35,-35,30,-37,6,-19,-5,29,-28,4,-4]),(806,![5,39,5,-16,-14,2,-5,13,1,-40,-15,1,3]),(15569,![0,0,0,3,2,-3,0,0,-3,-2,1,3,4]),(472,![3,0,0,-31,-17,27,2,1,27,20,-7,-27,-40]),(512,![21,-9,-7,13,2,-2,-40,23,1,9,-23,-27,15]),(1490,![13,-23,13,23,5,2,-22,4,9,-40,29,4,-40]),(218,![2,9,-8,5,-4,0,-5,32,-22,-40,-31,28,15]),(283,![0,2,21,-22,-1,-1,1,-21,6,-40,27,26,-30]),(476,![31,-25,-19,3,40,-38,-13,-6,21,-16,-5,-4,3]),(96438,![3,2,-2,-4,-1,-3,2,2,-3,3,1,1,-2]),(293,![28,17,-24,-40,-6,-25,20,16,-27,27,9,13,-19])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4441 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4441

namespace W113Vega13.C08.N4443
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4443
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4443.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xae35882b846b1c8ca30e,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x1970b7daa6ff4753c50a,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩,⟨2,0xa97d22727ae46d00ba8,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13802013902]⟩,⟨2,0x101ed74ea6c42f1a660b8,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x64d644b10b7669a22512,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x55da0f36016f1376e23a,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x6c0e20f648a83703640c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0xbba3e48c1d342d37fb6e,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x165b78aa32cd27fe8916,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x13302013d013a013706]⟩,⟨2,0x42cc78cd3cc6a55c6d10,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,0x6f23d5e19f5bfe61b8c4,0x110010001211,[.raw 2 0x35f7f75 10 0x13a02013d0137013306]⟩,⟨2,0x20235f6d39f1884254aa,0x110010001112,[.raw 2 0x35f7f57 31 0x13a0201873e193432331931052d012b022a6e241e1d1e1702140a1201eb19]⟩,⟨2,0x1e70208ea8c4f281babc,0x1001011020011,[.raw 2 0x1f75ff5 15 0x13702193d1936012b01263222320b]⟩,⟨2,0x32822c3cae169e80dbdc,0x1001001110002,[.raw 2 0x1f7d5ff 25 0x13e02193a142d012b0a1f011d011b0118091401120a103215]⟩,⟨2,0x441fb8bf4cfebad89528,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13e02053a0a22041e021d021802100f0d]⟩,⟨2,0x1240bbc5992c40b11cee,0x1001001111002,[.raw 2 0x1f7d57f 14 0x13e020304013a01330130022408]⟩,⟨2,0x311d06245aa73ff92fd6,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x17972a09a4d2c6e398ea,0x1010010101112,[.raw 2 0x1df7757 10 0x13e0132012706012d02]⟩,⟨2,0x6b2998c0448640808b0,0x10110101102,[.raw 2 0x3dd775f 14 0x13e013a0131012d01270a013802]⟩,⟨2,0x53a24102737730dfe496,0x1001010210011,[.raw 2 0x1f77df5 8 0x137022204013d02]⟩,⟨2,0x3fecf3e480fb878aaa08,0x210010001111,[.raw 2 0x3df7f55 10 0x13a0201330130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4443.length) := [(0x2a2282b23a0a8e5e56ec,3,23),(0xea1f8d3e096221783d1a,3,38),(0xd8a7ff2d135d98454a,3,40),(0x1aca95619f3705168048,3,43),(0x3d1b89d7d03900097a36,3,55),(0x438af986cd6c83822895e,13,62),(0x413c7a87f8f65829b86,14,52),(0x28d44a5b98353f101314,14,54),(0x24142fe8144eebd956c2,14,56),(0x458c1f21b3fa29cabbda,14,58),(0xd05b8afec2bf5665070,16,16),(0x33e0614b67ac4471a73d4,16,36),(0x16633fda0a2ee394f6452,16,47),(0x307e394f584839c6cb8e,16,54),(0x9d8348c5647066dac400,16,56),(0x4b2044e18e2bafb4884a,17,60),(0x1429461bf90f8be7144a,18,43),(0xada829baab669613194,20,43),(0x24bf686e0ce97e362e76,21,56),(0x124ce05848709c6befef4,22,55),(0xaceb0d45dfe225c85fbe,22,56),(0x657615ec5d0934feeab6,22,62),(0x93443bc041018636104,24,43),(0xd5b36f09089aad582eea,24,52),(0x20ff05cc2c35791e49a44,24,60),(0xbb9b56fb8663f28194e0,25,45),(0x1bc766ab4b2a8f5184206,25,48),(0x1158ba32cabae6cc15fce,25,58),(0x2c0d4709dd92f02e53340,26,62),(0xe585d45ea6ee76ff52da,28,62),(0x67617085aa6cff37aa0c,29,29),(0x6953cc036565b5c7e3ba,29,44),(0x14ca8f4187749a70e9a0a,29,62),(0x102914af207c68e1d14dc,30,58),(0xaf18ac5a1edb50edbb2e,30,61),(0x68e2ea518286f9b3b7dc,31,35),(0x2ef0cf2ed3b82f50a496,32,44),(0x2bdb7823561ca01bed2c6,32,45),(0x42b20c78f29dbff3351c,32,47),(0x3f7ceeccb683ec906534,32,48),(0xa2add4543438784a5610,32,56),(0x1891fde30bb69d0ca1486,32,61),(0x4164c027f394d899f5ea,35,42),(0x8a7ee1282a46a0db4c31a,35,47),(0x142e34d8f6d2b808504,38,43),(0x9647e5f786e94b64344,38,62),(0x9317fafbdc4a1017b4,40,43),(0x26dec24830e8673014c1,40,54),(0x8fb3a7b89b628e29d17,40,62),(0xf6d8d04e27ed7251ca9,43,44),(0x5019f5de7e0d34428fad,43,45),(0x3cfdbac188aa1edf5324,43,47),(0x65c8e9cb0b56c95e26e4,43,50),(0x139c33ea3dc3d599954a,43,51),(0x116aa9900335e174eb61,43,56),(0x1940750e31f2c202cd7dd,44,45),(0x2cff32d4299adc101b100,44,55),(0x376c9775d6dc45612c87,45,45),(0x135ec56ff83d172ac490a,45,52),(0x6daf05dd2bf991bb49bc5,45,55),(0xc86f9f05e4c9c4eead4f,46,46),(0x790d4bd9faf7c8811494,48,48),(0x335a298e5bbdf6f721f23,48,55),(0x2506d4ccf69e425795c1c,50,50),(0x11b4b8c0d17700ecd7afd,50,58),(0xa4e9d3d17ea9e4c09adb,51,51),(0xddf6540bcc1f17060ad1,51,56),(0x1d31172d88d88acff6d3f,52,52),(0x98e401249b81b842f3a6,53,60),(0x4ea8ef837642b1aad25e9,54,56),(0x17eb73816016bb0057e1b,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4443 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4443

namespace W113Vega13.C08.N4444
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4444
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4444.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1fbc7ce,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13802013902]⟩,⟨2,0x86ddd91,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩,⟨2,0xc9591e,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x50529ea,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x4f60eba,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x7e2801f,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x32e06e5,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a0133012f06013002]⟩,⟨2,0xf1140,0x1200101111000,[.raw 2 0x1fdd57f 10 0x12f02013a0133013006]⟩,⟨2,0x2d7b89a,0x110100121100,[.raw 2 0x35df75f 15 0x193d1936012b01263222320b013702]⟩,⟨2,0x3cf804a,0x2010110101100,[.raw 2 0x3dd775f 6 0x13102013802]⟩,⟨2,0x6d385c,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,0x366b25,0x110010001211,[.raw 2 0x35f7f75 10 0x13a02013d0137013306]⟩,⟨2,0x2cb4323,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x10c07dc,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x13302013d013a013706]⟩,⟨2,0x953c669,0x210010001111,[.raw 2 0x3df7f55 10 0x13a0201330130012f06]⟩,⟨2,0x3da9336,0x1001021110001,[.raw 2 0x1f7d5fd 12 0x1370131012d022308013e02]⟩,⟨2,0x67b061,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x294c938,0x110100021110,[.raw 2 0x35dff57 12 0x1360201370131012d022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4444.length) := [(0xadbcd,0,0),(0x15ba4c,0,1),(0x15bc25,0,2),(0x15bc51,0,3),(0x15b86e,0,4),(0x15bb64,0,5),(0x15bb8d,0,6),(0x15bc51,0,7),(0x15bc05,0,8),(0x15ba6d,0,9),(0x15ba74,0,10),(0x15bc8f,0,11),(0x15ba42,0,12),(0xadcc0,1,1),(0x15ba7f,1,2),(0x15be59,1,3),(0x15b902,1,4),(0x15b961,1,5),(0x15bbad,1,6),(0x15bc23,1,7),(0x15b9fc,1,8),(0x15bd11,1,9),(0x15bbaa,1,10),(0x15bb83,1,11),(0x15ba32,1,12),(0xadca8,2,2),(0x15ba8e,2,3),(0x15bb7b,2,4),(0x15baac,2,5),(0x15bc5a,2,6),(0x15bb36,2,7),(0x15bb1f,2,8),(0x15bb4e,2,9),(0x15ba27,2,10),(0x15b958,2,11),(0x15b807,2,12),(0xadbf3,3,3),(0x15b969,3,4),(0x15bb84,3,5),(0x15ba48,3,6),(0x15bae4,3,7),(0x15bc81,3,8),(0x15b610,3,9),(0x15b7ed,3,10),(0x15bc14,3,11),(0x15b8ad,3,12),(0x388c17f3,3,47),(0x83056428,3,49),(0x524ef81e,3,51),(0xbbba68f,3,53),(0x68abb361,3,55),(0x66db8f53,3,59),(0x4e7446ed,3,60),(0x2e5a1674,3,62),(0xade08,4,4),(0x15bbf6,4,5),(0x15bb23,4,6),(0x15b9c1,4,7),(0x15bbb5,4,8),(0x15bbb1,4,9),(0x15bb70,4,10),(0x15b983,4,11),(0x15bbb0,4,12),(0xadcce,5,5),(0x15b97e,5,6),(0x15b97c,5,7),(0x15b96b,5,8),(0x15bc81,5,9),(0x15bc3d,5,10),(0x15ba2a,5,11),(0x15bc9a,5,12),(0xadc05,6,6),(0x15b8b6,6,7),(0x15b8e3,6,8),(0x15b8f2,6,9),(0x15bb23,6,10),(0x15bc52,6,11),(0x15be69,6,12),(0xadd1d,7,7),(0x15ba9f,7,8),(0x15b7c8,7,9),(0x15b9fb,7,10),(0x15bd92,7,11),(0x15bb21,7,12),(0xadc20,8,8),(0x15bb1c,8,9),(0x15bb5c,8,10),(0x15bae9,8,11),(0x15bc9f,8,12),(0xadc6d,9,9),(0x15baa1,9,10),(0x15b968,9,11),(0x15be35,9,12),(0xadd39,10,10),(0x15b887,10,11),(0x15baec,10,12),(0xaddc9,11,11),(0x15b62d,11,12),(0x4e5f93e,11,43),(0xadba3,12,12),(0x2921b5,13,43),(0xcc68ab,13,52),(0xa8f8474,14,35),(0xb741ce,17,43),(0x10438e58,22,60),(0x5b55e82,25,35),(0x1ca24b,29,43),(0x67eae3d,30,35),(0xb91c89a,31,35),(0xf3229f,32,52),(0x941a4f8,34,60),(0xa13cae,35,42),(0x49bd089a,35,47),(0xbb4b8db,35,50),(0x1310823e,35,52),(0x1b93fc74,35,55),(0x16b482fb,35,56),(0x2cd233e6,35,59),(0x1c12a28d,35,60),(0xff71226,35,62),(0x262b1741,36,45),(0x55e6d48d,36,58),(0x12004f0,37,43),(0x706aca0,37,52),(0xc0ad6,38,43),(0x461436,38,52),(0x218ab37,39,58),(0x18e338b4,39,61),(0x2872a4,40,43),(0x119a01d,43,44),(0x790bc5,43,45),(0xc8351a,43,47),(0x1f3ccd2,43,51),(0x165795,43,56),(0x1e064403,44,61),(0x3d5eb22d,45,46),(0xa1d7926,45,55),(0x6176493b,45,60),(0x18b15dd1,47,51),(0xab2d502,47,52),(0x5e25656,47,53),(0x2362c34d,47,61),(0x3a42649,48,54),(0x701e623,48,62),(0xad16749,49,52),(0x265c02c5,49,54),(0x198e42b0,49,60),(0x4d0323bb,51,52),(0x19c69925,51,61),(0x3acd6d8,52,59),(0x4012ee6,52,62),(0x1897b04b,54,61),(0x1824e9ab,56,56),(0xfa5fab7,60,61),(0x44bb949f,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xc5f778,![0,1,2,0,0,-1,-3,-2,-1,-2,1,2,4]),(0xce14e,![0,7,21,-4,1,-10,-29,-21,-11,-19,7,20,40]),(0xc504f,![3,32,4,-25,-11,12,0,6,12,-40,-25,9,-12]),(0x12bb26,![7,-5,22,4,-13,7,-40,25,7,-12,26,-39,-16]),(0x1ced9,![18,22,-4,10,-23,-4,-2,28,8,-40,-31,31,-37]),(0x2554ed0,![0,1,2,-1,-1,1,-4,-1,2,-2,-1,-1,2]),(0x8ee2d,![0,6,13,22,6,-5,-9,20,-40,-6,-5,1,24]),(0x7c40b,![4,26,22,-3,-6,-10,1,4,-10,-40,-18,21,2]),(0x26ce54,![14,16,-10,-3,-6,-14,40,-17,-14,23,3,24,-22])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4444 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4444

namespace W113Vega13.C08.N4446
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4446
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4446.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x582b66bb8c9501d11596,0x200100111100,[.raw 2 0x3fdf55f 14 0x13d013a01330601380131013006]⟩,⟨2,0x418250861f7bfe509ea,0x200101111000,[.raw 2 0x3fdd57f 21 0x13d02283c0f330f32022b0a140a110a101a0e5011]⟩,⟨2,0x68aef6a1fdaba8dca7e2,0x100101211000,[.raw 2 0x37ddd7f 33 0x13d0202c53c01963602c5330d2b0c2a06293c1a01fa1602c01546103c0f0b9117]⟩,⟨2,0x2985ec9faf3215fb79a8,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0xf5fbe1889364dd78ea9c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x8dacbf6b0b140dc8f730,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x18986a03f0df5282a460,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0xb5643ed99608b735ba0,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0x3191cfa72e4f755a7e18,0x1101201010001,[.raw 2 0x177ddfd 10 0x1380131012d06012702]⟩,⟨2,0x3e906af225b74144ad5a,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x20916cd0e19a474865fe,0x1011010200111,[.raw 2 0x1d77fd5 33 0x2c53c01963602c5330d2b0c2a06293c1a01fa1602c01546103c0f0b9117013d02]⟩,⟨2,0xcfc93cf64265fd24668,0x110010001211,[.raw 2 0x35f7f75 8 0x13a020133020604]⟩,⟨2,0xbc1e4a0227c8cbfad56,0x1011010020111,[.raw 2 0x1d77fd5 30 0x193c32374b36193519331931062b012614151e141e0e0a0d019619013d02]⟩,⟨2,0x492c52a9a8bb4b626148,0x210010001111,[.raw 2 0x3df7f55 13 0x13a02013d0138013301250209]⟩,⟨2,0xebca578262886391382,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,0x3ee46912baf6d97b96c8,0x1011210000111,[.raw 2 0x1d77fd5 29 0x3c3c1e370f362d341e334b310a2d022b1424061f061d0e0e4119013d02]⟩,⟨2,0x1927ada5ae62ea383f44,0x2010110101100,[.raw 2 0x3dd775f 6 0x13102013802]⟩,⟨2,0x111b3ce933a918ad4a20,0x1010210101100,[.raw 2 0x1df775f 28 0x13102373c19383c363734732d012b3224021f0a1e18190213019117]⟩,⟨2,0x694343a1f013a924416a,0x100201111000,[.raw 2 0x37fd57f 29 0x13d023c3c1e370f362d341e334b310a2d022b1424061f061d0e0e4119]⟩,⟨2,0x88cbeb0684f26d02f96,0x110100021110,[.raw 2 0x35dff57 12 0x1360201370131012d022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4446.length) := [(0x1c7eb4627246329cd738c,3,24),(0x1dbced77deaa7fcff498,3,38),(0x23ea733e59b431e88a2e,3,40),(0x2f3ea5f0cffddd92cb88,3,41),(0x72ac2ef3ee3645ed1d8,3,42),(0x8e4c3a1a5cfb5e83a22,13,43),(0x1da0b5637fcea036b8712,14,55),(0x7c2917b54272a745a32,14,56),(0x798a4f9182d03079fb4,15,43),(0x281a0bce77a9bbc43a30,15,49),(0xab2d948e5c43d5392cec,15,61),(0x8e6409d54c015b2f27d4,16,36),(0x7568e282fa76412c18,16,43),(0x14676f608536e563ed59e,16,49),(0x2732fb1bd49979bf257c,17,47),(0xd797498a298dfca9b2ca,17,55),(0x102c4a63070bcdb31458c,17,61),(0x1f5a6f74959aad7ba094,18,43),(0xe0e27fe3fd339ffc50e2,18,54),(0x819b3a2747a765af64dc,19,52),(0x75b07a8ca40d0333bd8c,20,22),(0x292cfdfb18a19ef6b466,20,43),(0x14d6a5d948abf461adc00,20,52),(0x106ea2dfb1e2fa1ac5e36,20,60),(0x5cb69e8e9f61567b2a4,21,39),(0x212dd27748b5d8dd0f8a,21,60),(0x2b905eee5bcd49b617fc,22,39),(0x101ddc7c5dea499dfa0c2,22,55),(0x3d36f815e8f9299b8c2,23,43),(0x57dbf6e99fb117e336a,24,43),(0x1391790b031e43a05a428,24,52),(0xb9ea813cd0052b00e110,24,55),(0x11fc330738740a93700c,25,43),(0xe88d48781b8a6d810c96,25,52),(0x1e8204659571c6ff33e28,25,60),(0x39767d8ee4f7c84c62e,26,52),(0x167c0fefc70c02b39590,29,29),(0x1d1b2c9312dd84d708,29,40),(0xbb206271434775c3db42,29,46),(0x9c3ca069c2a2dff1e988,29,48),(0xbc6773c7563c996d03b8,29,52),(0x48dc82b2b626dd8cc67e,29,60),(0x157d133710602c59a4150,30,36),(0x383627d7719e06c0f5e8,31,35),(0x5a317949e86a976f5ca0,31,58),(0x1473c5d1bc4d2751b489c,32,36),(0x1bbfba672d241025de5c,33,61),(0x12cd91af2cc4f75fbf4,36,42),(0x1f5536cab1d5fe99a70e,38,55),(0x1048bd81e0d195565d3a,38,61),(0x17b34af126652fd1eff9,39,60),(0x6807438fef1b32613f,40,43),(0x139a0fd25f7021634d2e,40,55),(0x5a3f9cd6365f0440050,40,60),(0x26f53f8a170c5fac1d6,41,43),(0x2f1144fb9db4ec2c73f,41,49),(0x12641bb3efcadc3546ac,41,52),(0x3b47566b452c5206d96d,42,49),(0x1c506e1aac9a162c05c2,42,52),(0xb9d6eccc5d4e473f1a0,42,55),(0xa421bf7266043f8430e,42,58),(0x3dfefdd0feb272e87e,42,61),(0x131b4a7398632908709,43,43),(0x4417487e49c2e7a33c,43,47),(0xef6347b09610c630904,43,51),(0x175762e9fa60ffa8ea8da,45,46),(0x2e604eff89846a959eda,45,55),(0xce568b41b73dbca4d532,47,51),(0x30d625ca8026169658760,50,50),(0x5392aa2259f4e0d40d73,51,52),(0x3b8053cab7adc51f649a,55,60),(0x23d2cf83cbcc1f2c35426,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4446 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4446

namespace W113Vega13.C08.N4449
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4449
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4449.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x26c67,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩,⟨2,18811,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13802013902]⟩,⟨2,15040,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x18cd7,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a0133012f06013002]⟩,⟨2,44090,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x29e2a,0x1001010120001,[.raw 2 0x1f777fd 14 0x13f0131012d0223080136020604]⟩,⟨2,30684,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,21652,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013d02]⟩,⟨2,26505,0x1101201010001,[.raw 2 0x177ddfd 10 0x13d012f012d06012702]⟩,⟨2,99067,0x2010110101100,[.raw 2 0x3dd775f 6 0x13102013802]⟩,⟨2,43854,0x100101111002,[.raw 2 0x37dd57f 12 0x12d02240223020308013d02]⟩,⟨2,60532,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13d02012c02]⟩,⟨2,1146,0x110101021110,[.raw 2 0x35ddf57 14 0x136020604013f0131012d022308]⟩,⟨2,37302,0x1001021101110,[.raw 2 0x1f7d757 13 0x13e02193c012b012632241909]⟩,⟨2,25644,0x1010210101110,[.raw 2 0x1df7757 10 0x13d012f012706012d02]⟩,⟨2,0x23150,0x210010001111,[.raw 2 0x3df7f55 10 0x13a0201330130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4449.length) := [(3400,0,0),(7045,0,1),(7209,0,2),(7023,0,3),(7098,0,4),(7389,0,5),(7028,0,6),(6975,0,7),(7779,0,8),(7455,0,9),(7056,0,10),(6968,0,11),(7191,0,12),(2893,1,1),(6818,1,2),(7726,1,3),(7299,1,4),(6648,1,5),(8421,1,6),(7782,1,7),(6584,1,8),(7754,1,9),(8993,1,10),(7523,1,11),(7000,1,12),(3428,2,2),(7823,2,3),(7147,2,4),(7106,2,5),(7941,2,6),(8080,2,7),(6094,2,8),(7404,2,9),(7565,2,10),(7361,2,11),(7436,2,12),(3678,3,3),(7044,3,4),(7260,3,5),(7053,3,6),(6629,3,7),(6821,3,8),(6592,3,9),(7353,3,10),(7675,3,11),(6807,3,12),(0x21d69,3,14),(0x38ead,3,29),(0x21219,3,37),(45659,3,38),(0x12ac43,3,45),(0x7a256,3,47),(0x1559be,3,49),(0xeba89,3,55),(0x7b253,3,60),(0x4902c,3,63),(3642,4,4),(7381,4,5),(6998,4,6),(7335,4,7),(7133,4,8),(7255,4,9),(6452,4,10),(6850,4,11),(7763,4,12),(3358,5,5),(7559,5,6),(7268,5,7),(6859,5,8),(6977,5,9),(7993,5,10),(7615,5,11),(6930,5,12),(3409,6,6),(6815,6,7),(6807,6,8),(6819,6,9),(6054,6,10),(6878,6,11),(7891,6,12),(0xeb550,6,53),(2823,7,7),(7972,7,8),(7064,7,9),(7007,7,10),(6779,7,11),(6920,7,12),(3972,8,8),(7411,8,9),(6919,8,10),(6929,8,11),(7130,8,12),(3533,9,9),(6091,9,10),(6647,9,11),(8346,9,12),(2796,10,10),(7698,10,11),(6897,10,12),(3994,11,11),(5711,11,12),(4239,12,12),(0x650cb,14,63),(0x6de9a,24,35),(842,24,47),(0x47a0f,24,49),(8767,29,52),(5277,31,43),(45685,32,43),(0x95014,32,47),(0x3cca5,32,49),(0xb1ec9,32,52),(0x115e6b,32,60),(0x3e0437,35,36),(52050,35,38),(0x186b6,35,54),(0x114b06,35,62),(0x2635a7,35,63),(14099,36,43),(0x6192b,36,47),(0x1e7791,36,52),(0x271827,36,60),(1827,38,43),(10442,38,52),(0xacac4,39,45),(0x154452,39,49),(0x1b21a,39,52),(32787,43,45),(0x19b58,43,47),(93996,43,49),(5786,43,54),(1308,43,59),(48602,43,60),(0x284b1,43,63),(4017,44,47),(0x1fc9f,44,52),(0xa0877,45,47),(0x59ab2,45,55),(0xb52a5,45,63),(0x85a7c,47,47),(0xacb22,47,51),(0xedb42,47,52),(0x484f7,47,54),(0x868ad,47,58),(73824,48,62),(10685,48,63),(0x128ac8,49,49),(0x6f856,49,53),(0xe0399,49,54),(56007,49,60),(0x21ee7e,49,63),(0x61bac,51,52),(0x18daf,52,52),(0x1ec47d,52,63),(34346,54,60),(0x5e74e,55,60),(0x386f7,60,62),(0x1ca74a,60,63),(4884,61,63),(0x35704,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(717,![1,22,34,-9,-1,-16,-1,-10,-22,-40,-7,24,36]),(1272,![11,0,27,-16,-10,-16,26,-7,20,-19,29,-4,-40]),(1844,![8,4,-25,10,-11,5,-5,40,-18,-5,-22,9,12]),(654,![10,-14,-32,-7,-5,4,-23,5,40,7,-2,-1,-35]),(374,![6,-40,-15,6,10,-19,27,18,-10,12,40,6,0]),(641,![7,-8,-7,-20,11,-9,6,4,18,28,-19,-40,38])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4449 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4449

namespace W113Vega13.C08.N4450
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4450
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4450.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x18dc6,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩,⟨2,0x2503a,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13802013902]⟩,⟨2,0x1d996,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a0133012f06013002]⟩,⟨2,67396,0x1101201010001,[.raw 2 0x177ddfd 10 0x13d012f012d06012702]⟩,⟨2,48963,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,2190,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,67059,0x2010110101100,[.raw 2 0x3dd775f 6 0x13102013802]⟩,⟨2,70910,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,18282,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013d02]⟩,⟨2,8355,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,1604,0x110100210001,[.raw 2 0x35dfdfd 37 0x2c53f03c23c01e13301e13101e12f182b042902de2402de2364225a1d141004a619013e02]⟩,⟨2,37583,0x100101111002,[.raw 2 0x37dd57f 29 0x413f323e503c0f391e34462f0f2d0a2c062b4624021e06175f19013d02]⟩,⟨2,12404,0x110011001211,[.raw 2 0x35f5f75 10 0x13f013a013706013302]⟩,⟨2,40285,0x1001011120001,[.raw 2 0x1f757fd 12 0x1370131012d022308013602]⟩,⟨2,86712,0x110100021110,[.raw 2 0x35dff57 12 0x1360201370131012d022308]⟩,⟨2,0x27efa,0x210010001111,[.raw 2 0x3df7f55 10 0x13a0201330130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4450.length) := [(418,0,0),(1557,0,1),(2253,0,2),(2039,0,3),(1361,0,4),(2361,0,5),(1853,0,6),(2726,0,7),(2436,0,8),(2874,0,9),(2507,0,10),(1830,0,11),(2486,0,12),(1526,1,1),(2360,1,2),(1594,1,3),(324,1,4),(2924,1,5),(150,1,6),(3013,1,7),(2823,1,8),(1707,1,9),(2144,1,10),(971,1,11),(1875,1,12),(804,2,2),(1326,2,3),(1652,2,4),(2182,2,5),(986,2,6),(1673,2,7),(2089,2,8),(2489,2,9),(2262,2,10),(1803,2,11),(1981,2,12),(832,3,3),(2675,3,4),(1896,3,5),(0x296de4,3,6),(743,3,7),(1717,3,8),(2937,3,9),(1682,3,10),(2541,3,11),(2043,3,12),(0x35b11,3,14),(0x9694a,3,32),(0x12f60d,3,35),(0x15bbad,3,47),(0x359ee,3,49),(0x201d6b,3,51),(0x4489d2,3,55),(0x17366f,3,59),(1394,4,4),(2500,4,5),(2506,4,6),(1957,4,7),(2443,4,8),(1985,4,9),(2114,4,10),(2425,4,11),(2051,4,12),(427,5,5),(3518,5,6),(923,5,7),(1324,5,8),(1460,5,9),(1548,5,10),(3543,5,11),(1633,5,12),(815,6,6),(2271,6,7),(3589,6,8),(1043,6,9),(1428,6,10),(999,6,11),(1477,6,12),(0x27bffc,6,45),(0x388600,6,60),(1262,7,7),(604,7,8),(3624,7,9),(2119,7,10),(1568,7,11),(1634,7,12),(926,8,8),(1329,8,9),(1051,8,10),(3242,8,11),(2290,8,12),(275,9,9),(2387,9,10),(1412,9,11),(1784,9,12),(1183,10,10),(1503,10,11),(2453,10,12),(299,11,11),(2014,11,12),(667,12,12),(78186,12,43),(40404,12,47),(431,15,43),(15203,16,43),(4008,24,43),(88700,24,63),(74557,25,52),(15259,29,43),(0x2ac14,32,49),(0x27e45,32,52),(0xed801,35,36),(0x1a6c94,35,45),(0x9a0a0,35,47),(0x3b18d,35,52),(0x4d000,35,58),(33409,36,43),(0x3fe06,36,44),(0x72261,36,52),(0x5d136,36,60),(0x417b5,36,62),(0x18e398,36,63),(14816,37,43),(1273,38,43),(10176,39,45),(0x1cedf,39,49),(0x3b9e4,39,60),(0x12e8c5,39,63),(1677,40,43),(41124,43,45),(49440,43,47),(27224,43,51),(52569,43,60),(0x5ef9b,44,63),(0x3fbbb,45,46),(72721,46,47),(0xd2344,47,51),(0xe40f2,47,52),(0x1ff56,47,56),(0xeb766,47,60),(0x667b9,47,61),(0x7af2d,47,63),(0xab9c1,49,52),(0x73807,49,54),(0x986d7,51,52),(0xb8051,51,55),(91089,52,55),(0x111a5e,52,60),(0xb3f47,54,60),(0x19db45,54,63),(0x2d3af,55,58),(0x82871,55,63),(0x2b99f,60,62),(29919,60,63),(0x473ec,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(606,![0,6,15,-6,1,-1,-33,-40,-5,3,19,10,37]),(866,![0,31,11,-16,-7,18,-13,0,-4,-40,-26,16,-2]),(286,![5,23,24,22,10,-40,16,-17,-27,-7,15,21,21]),(801,![9,27,-9,-29,-8,-19,23,-37,40,22,-12,5,-8]),(888,![7,1,26,-10,-8,8,34,8,-25,7,-1,-11,-40]),(2318,![9,-2,-19,14,-12,-19,-7,15,13,-15,20,32,-40]),(784,![4,17,19,4,-1,-11,16,17,-30,-40,-13,29,3]),(619,![2,-1,13,12,0,-24,24,16,22,-2,3,-17,-40]),(1904,![4,28,-7,-34,0,-31,40,-36,-6,40,-3,27,-1]),(2220,![19,35,12,-30,-24,-24,-39,40,-27,22,20,-25,-3])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4450 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4450

namespace W113Vega13.C08.N4451
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4451
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4451.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2cc3308987f1173678ea4,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a0133012f06013002]⟩,⟨2,0x1ca0160d947569986d60,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩,⟨2,0x17d149aca66b1bff4c390,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0xe4b3c1cdaafc29166e64,0x110101020001,[.raw 2 0x35ddffd 21 0x13e020604053c053a0f3619350a34081902101e0f]⟩,⟨2,0x261b4a09358a56af70800,0x110201010001,[.raw 2 0x35fddfd 21 0x13e0206040a3c053a0f340a24021906180210140f]⟩,⟨2,0x2eb87a92dd15732f2600,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13e0135013406013002]⟩,⟨2,0xc91d3f24436f048a612c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x84317d13ed28adbd03bc,0x1001011110002,[.raw 2 0x1f755ff 16 0x1370131012d022308013e013a013406]⟩,⟨2,0x8d59f5f3b157eedd29f8,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xecfa081b052609afc780,0x100101111002,[.raw 2 0x37dd57f 12 0x12d02240223020308013d02]⟩,⟨2,0x1b7972f6f9421feef1674,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13702013902]⟩,⟨2,0x1b97d50bda2c87918cca4,0x110010001211,[.raw 2 0x35f7f75 8 0x13a020133020604]⟩,⟨2,0x40effb7d99861108b634,0x2010110101100,[.raw 2 0x3dd775f 6 0x13102013802]⟩,⟨2,0x2f58fdca9a5b2ed9a200,0x1010210101100,[.raw 2 0x1df775f 28 0x13102373c19383c363734732d012b3224021f0a1e18190213019117]⟩,⟨2,0xf10d802a07f9cae8ee30,0x110100021110,[.raw 2 0x35dff57 12 0x1360201370131012d022308]⟩,⟨2,0x21252d49d5d469443798c,0x210010001111,[.raw 2 0x3df7f55 10 0x13a0201330130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4451.length) := [(0x265c01e3cfc55df36c748,3,38),(0x1061785c1770b5aa6a9cc,3,40),(0x3267ca2db28a84df33580,3,45),(0x32d10dad3a71a7b042668,6,31),(0xdfb3e8a085c1d57de080,6,43),(0x5189790fb5723bf0a52884,6,48),(0x1e583c70399dd076b4460,13,35),(0x1a7b5436078a339dfc60c,13,52),(0x89937893f75aac158740,13,62),(0x1cf35d5ab39f4a4fad98,14,32),(0x6730c959c6fa859373f10,14,35),(0x48ea1715a08ebb6c89d08,14,54),(0x16aa1027064541ea51224,14,62),(0x848c4c00a9255b084d0,15,47),(0xe2fd101849da787ae1300,16,35),(0x45c7373f33b114149807c,16,47),(0x41d33daa2100d56702714,16,52),(0x3bae45f9628ac15673acc,16,62),(0x1f272bddd9861356fc5f8,18,35),(0x119f2dc6a844d0afeebd0,18,62),(0x14e96d2aa3a66f76ac600,19,35),(0x268284ab86be35f420600,20,35),(0x28b4a650bec7905193f08,22,47),(0x2c11c82eb120c6bc9f39c,22,62),(0x4f52790bbf4daabea900,24,25),(0x2a029d8459a560b858898,24,55),(0x3c685cdcc6ee88944938,25,25),(0xa34927b3f476871141228,25,52),(0xd1b75cbaf6e03b85e068,29,45),(0x184f542f600319291cf8,30,36),(0x287f5898efc46eccf1e04,31,58),(0x3b0ff886ef40093279a10,32,45),(0x4cfa842f917e9e192fbbc,32,47),(0x860b85cfa518b9b7f030,32,49),(0xd47f31fd1a50c710a8168,32,52),(0x268a3f5247e1798b03f28,32,60),(0x196150c17e9874b13cd24,32,62),(0x316b887d565f6fa31d5f4,33,62),(0x3496700320e7c7b81d0bc,35,43),(0x92f64781c53a1c3c6eac8,35,49),(0xe6cb1ea099a3b3cb1df14,36,39),(0x1a4b0e398a16e9c27a018,36,54),(0xa1515b3a96847db455318,36,58),(0x5ecb1de20fdef549adb,38,43),(0x41a226b421aa9769cbe4,38,52),(0xdc5993826505a1f0fb2ea,39,45),(0xf0702021c4f03653f4a2e,39,60),(0x189758cdb9edaa39084,40,43),(0x4176909f34952cc66302,40,62),(0x2f38df9f26d016288ea,41,52),(0x2a834859e3d80c0d0832,42,54),(0x6cfd675ec6f99035c092,42,62),(0x24850f053e0b78c98dfb,43,45),(0x18f7f573dc72d42f59ba6,43,47),(0xb7a9acf26fd729b1b92d,43,48),(0xe087fad1c98b4d2c72bb,43,55),(0x9d267636726dc3772bd,43,56),(0x580791d3e54352312e10,43,59),(0x1234cafaa2380888ff05b,43,62),(0x4d9aeafcaf9cdafd04c78,44,45),(0xfc16e39a0d253aae61538,45,46),(0x42d748c5b72863ba3fd1a,45,48),(0x7746419fb217ec0e0a3d0,45,55),(0x50bdfef7f253dd4ace3d8,47,47),(0xea6a96b85ea72cc00edb6,47,51),(0x282185e18ea91aea24160,47,53),(0x43db18a420d8aaba99dc4,49,49),(0x3dc4eec8b4115364ad2e6,50,56),(0x9667a197080d5f47f6782,51,52),(0x678b80eb5ba9bfbc42712,52,54),(0x895d5f09bc280c96061e,52,60),(0x9c76d55116ea853e72ec6,56,56),(0xb145c58dc9a5b4da602e,56,61),(0x12b8e08a23990ce166f68,58,58),(0x860d8d96635828345fd28,61,61),(0x14635712bad775f35ae24,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4451 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4451

namespace W113Vega13.C08.N4452
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4452
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4452.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x4883647f0fc6d7817ad79c,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x358825d393c9f8a72dfadc,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x3507e8121fc214305e2ce,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13802013902]⟩,⟨2,0x5d61f592737e7851b66cd4,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x16ea7caf5553aa42823b02,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x12ee25ad305582ccdf962c,0x1100101211000,[.raw 2 0x17ddd7f 15 0x12f02193b19351930012b012a190b]⟩,⟨2,0xdcfdd7ef53dbe286ac19e,0x1100100121100,[.raw 2 0x17df75f 19 0x13a0133012f06193b19371930012b0126190b]⟩,⟨2,0x1105188a123a93ecef7f6a,0x1101001010012,[.raw 2 0x177ddf7 16 0x13802013b013a01370231022d02230c]⟩,⟨2,0x4ce6c4744b636834af6fb0,0x1110010001112,[.raw 2 0x15f7f57 14 0x13202013b01370131022d02230a]⟩,⟨2,0x4a55cb45f4b4fa96194006,0x110100121100,[.raw 2 0x35df75f 21 0x193b193a19391933192f192e012b01263211013702]⟩,⟨2,0x88712aa08264a0f3f3922,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a0133012f06013002]⟩,⟨2,0x619becf3d733f84ab409b6,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x75d1235b020f65d57c64ee,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x7ddd4a6f87d7dcacfbbbae,0x20100111100,[.raw 2 0x3fdf55f 13 0x193b012b012619070130020c04]⟩,⟨2,0x4e8a0ec51682ed4b50806,0x210110101100,[.raw 2 0x3dd775f 6 0x13902013802]⟩,⟨2,0x1bd355b7e85badb1ce62c,0x110010001112,[.raw 2 0x35f7f57 16 0x13a02013b01370131022d0223020c0c]⟩,⟨2,0x1d2805c749687efa7a049e,0x110010001211,[.raw 2 0x35f7f75 8 0x13a020133020604]⟩,⟨2,0x6d024fc1c9041615180be,0x110010001121,[.raw 2 0x35f7f5d 14 0x13a02013b013701330130012f0a]⟩,⟨2,0xaba767c6a8212d9e022d5a,0x210010001111,[.raw 2 0x3df7f55 10 0x13a0201330130012f06]⟩,⟨2,0x541fb18cd8948c8767560,0x211010000111,[.raw 2 0x3d77fd5 10 0x13a0133013006012f02]⟩,⟨2,0x330e3baa35d09b0b5871ee,0x110101020011,[.raw 2 0x35ddff5 27 0x143b0f380f30052f012b46240620021e0a1d020e080d3c17013502]⟩,⟨2,0x117f0723f5a37081b6c5ba,0x110100201110,[.raw 2 0x35dff57 14 0x13b020b0401370131012d022308]⟩,⟨2,0x17079ab594df6662851492,0x1100201111000,[.raw 2 0x17fd57f 18 0x12f02013b013a0137013301310130012d0e]⟩,⟨2,0x13ba8cea6b32eade5694c2,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13702013902]⟩,⟨2,0x32a4cabe407da349fe06fe,0x11010200111,[.raw 2 0x3d77fd5 15 0x193b19351930012b012a190b012f02]⟩,⟨2,0x34854d79ab3fe349ba31b2,0x1001011210001,[.raw 2 0x1f75dfd 14 0x1370131012d022308013b020b04]⟩,⟨2,0x136b5ee53861e43fcae1a,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x13b0137012d0223020c0a013902]⟩,⟨2,0x88e0fac94b59b18049390,0x110100001112,[.raw 2 0x35dff57 16 0x13b0132012d0601370131012d022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4452.length) := [(0x94a9c087e0fc9496d9d822,3,38),(0x2004083ff0d48935ad0bc0,13,14),(0xc3e41117a011c8e5567bc,14,14),(0xf8c89f10d9aa441b20f774,14,48),(0x755bf12c62b1972c0ea65c,15,47),(0x41860e24f516cf3390b678,15,49),(0x6d1e13284433245595899c,15,58),(0xf6c8c44ca865c73633dd8,16,43),(0x17b2e6cbcd6d47530686238,17,47),(0xc09846a990a33ce7ff17ba,17,51),(0x31e158b87cbff3246b6386,18,51),(0x3af7b59cbe29690f27effe,18,59),(0x1cb36da5ed2bd42f9817226,19,59),(0x105d52999e93f92aa0aa8c,20,43),(0x40a66b89373457053db028,21,48),(0x101549a840e69a06fa1b11e,22,49),(0x54693a169a8161c21da238,22,55),(0x6cdc0288f3d375b681f4f8,23,24),(0x578a188dae57caeffeb904,24,24),(0x4f7ab9f8958d4b89d5a10,24,42),(0xa70bc7497b37235bda3fa,24,43),(0x54aa7fd5fcb78c0df31b44,24,49),(0x9c2e2bffba0ebc32d52976,24,52),(0x76e1c746fc77eae733eec6,24,59),(0x85239b4cc3610348ed1164,25,25),(0x42d7503acd7b53c66312a,25,42),(0x54dcb3ecc093b27031d1e,25,43),(0x1fbec157bcfa50ea919d23a,25,45),(0xcd4dde7b1682418eeee52,25,55),(0x8c8cbd3939e5e1ba4460f8,26,36),(0x20dadb8279d600211487d0,26,47),(0xb2317f244099c461cdd340,26,59),(0x1345b60ccbbd2bc095e030,28,47),(0x107a12969d3022c6f576b8,29,32),(0x1201fbe376bb17ec802390c,29,45),(0x50dc65b2bfe6e61abd640,30,42),(0x1b79bee034fa9504e3ac2c0,30,59),(0x1ede63ef8cb75dc9f37fda,31,39),(0x11b383c2a59e98b89481724,31,57),(0x20c176be9e67c291609a3e,31,58),(0x216a6a45682f96d29a7cc,32,32),(0x156032c3104cc18d6ea95b2,32,45),(0x806b97dc4d583986fcff60,33,59),(0x419458af77fe4f897fac6,35,40),(0x61e92158c0bf369647eb6,36,42),(0x3eabedf24743fed43d38,38,40),(0x146fa9f2c42fb705d73f77,38,45),(0x3b955a16cc78e5929df306,38,47),(0x8ecb38b6551fd718e112e,38,49),(0x3833637837124ac8be9f3,38,58),(0x6009a54cd48b6c1e85ce38,38,59),(0x3192b88cadc34ae6f66a4,40,43),(0x3cbb8a19af9008dae42276,40,48),(0x29ddeb270add6818b4a9d3,40,55),(0x1ac299d134b4854b31ca8,41,43),(0x11e1d6654bbd43ec5fde4a,41,45),(0x48a2ac487de8a6514adede,41,59),(0x122e0e7b8eb09995150b75,42,59),(0x1b7a1f42725caae18e560,43,43),(0x11de292d58f15fe625139b,43,44),(0x42ecef05b7c9f05482578b,43,47),(0xbeb85d0da6c6869462b1e,43,54),(0x1498e19a87a830145491c2,43,59),(0x23dd99311af74d423607190,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4452 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4452

namespace W113Vega13.C08.N4455
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4455.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,22478,0x1101001210011,[.raw 2 0x177ddf5 23 0xf390534052f052e0221021e0419020e0a011413013802]⟩,⟨2,5491,0x1101201010011,[.raw 2 0x177ddf5 29 0xf3a0f39143714360f340532052f1e2d142404130410020e2d19013802]⟩,⟨2,0x3884e,0x1001010120001,[.raw 2 0x1f777fd 12 0x13901380137060136020604]⟩,⟨2,0x3061a,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x421fe,0x1121001010011,[.raw 2 0x177ddf5 27 0x553a3c3937361e34192f192e012b02210c200a0e0e0d7317013802]⟩,⟨2,56443,0x10110201100,[.raw 2 0x3dd7f5f 23 0x138020f390534052f052e0221021e0419020e0a011413]⟩,⟨2,50532,0x1002100110100,[.raw 2 0x1fdf5df 8 0x133020130020304]⟩,⟨2,78280,0x120100111100,[.raw 2 0x37df55f 28 0x78395f387836012b44200a1c0a1b0a1a0a140a100a0f02a217013a02]⟩,⟨2,25810,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,60449,0x112011001011,[.raw 2 0x35f5f75 8 0x130020304013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4455.length) := [(10053,0,0),(19763,0,1),(19696,0,2),(20053,0,3),(20436,0,4),(20033,0,5),(20235,0,6),(20096,0,7),(20241,0,8),(20380,0,9),(20197,0,10),(19834,0,11),(19938,0,12),(9710,1,1),(20011,1,2),(20132,1,3),(20097,1,4),(20666,1,5),(20126,1,6),(20009,1,7),(20102,1,8),(20419,1,9),(20564,1,10),(19513,1,11),(19629,1,12),(0x45575e,1,35),(10445,2,2),(20154,2,3),(20110,2,4),(20895,2,5),(19415,2,6),(19538,2,7),(20347,2,8),(19962,2,9),(20155,2,10),(20380,2,11),(18970,2,12),(0x167902,2,47),(10093,3,3),(20096,3,4),(20164,3,5),(20051,3,6),(20172,3,7),(20137,3,8),(20120,3,9),(20167,3,10),(20054,3,11),(20190,3,12),(0x604a6,3,13),(0x4c723,3,32),(13591,3,33),(0x5f1e8,3,35),(0x11d535,3,50),(0x13d700,3,53),(0x168e49,3,54),(0x64aa9,3,55),(0x29cc0e,3,58),(10059,4,4),(20265,4,5),(20509,4,6),(19654,4,7),(20027,4,8),(19968,4,9),(20193,4,10),(20424,4,11),(19754,4,12),(9485,5,5),(19578,5,6),(21043,5,7),(20448,5,8),(19903,5,9),(18952,5,10),(20787,5,11),(21327,5,12),(10075,6,6),(20497,6,7),(20068,6,8),(20389,6,9),(20172,6,10),(19603,6,11),(20827,6,12),(9912,7,7),(19943,7,8),(20268,7,9),(20867,7,10),(19664,7,11),(19540,7,12),(10033,8,8),(19963,8,9),(20104,8,10),(20193,8,11),(19789,8,12),(0x3539a,8,52),(10005,9,9),(20147,9,10),(20192,9,11),(20574,9,12),(9818,10,10),(20349,10,11),(21579,10,12),(9908,11,11),(19024,11,12),(9670,12,12),(35207,12,43),(0x5db93,12,52),(0x138575,12,57),(0x3350d,13,57),(0x4ab14,14,52),(78372,14,58),(674,16,43),(93366,16,57),(28974,17,43),(1754,18,43),(3777,20,43),(62245,22,47),(26515,24,43),(0xba2c4,24,52),(57200,24,55),(0x52952,25,45),(0x4a458,26,47),(41125,29,45),(75796,29,52),(44466,29,54),(8173,31,43),(22807,31,47),(0x2f8b9,32,57),(0x6a218,33,52),(0x6c53c,34,47),(0x149901,35,45),(0xb6035,35,47),(0x734a7,35,48),(0x27623,35,57),(0x109ab1,35,58),(93206,43,45),(58002,43,49),(45153,43,50),(75155,43,54),(52284,44,45),(0x15a8c2,44,47),(0x15eb60,45,46),(0xa6cd7,45,47),(0x45ae1,45,51),(0x6a796,45,52),(0x9a7bc,45,54),(0x9ea3c,45,58),(0x1aebc8,47,54),(77759,47,56),(41677,47,57),(0x42ada,48,54),(0x6ef92,50,52),(378,50,55),(0x4a550,50,57),(0xd670a,51,52),(0x8c3ad,52,52),(0xcf334,52,54),(5421,52,55),(0x53487,52,58),(68306,53,55),(0x106c86,53,57),(0x97a29,54,54),(0x141b39,54,57),(0x296cf8,54,58),(86729,55,55),(0x2da236,55,57),(0x2d3ecb,55,58),(0x10e060,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(337,![20,40,7,0,-12,13,6,-35,-9,-23,10,36,-16]),(126,![18,10,8,0,-6,-31,17,18,-8,-9,-18,15,40]),(86633,![0,1,-4,0,0,2,4,1,-3,1,1,-2,0]),(1472,![4,23,10,0,4,-19,12,-40,-16,-7,29,21,15]),(276,![6,-24,-12,0,-14,40,24,-24,-14,2,32,-19,-36]),(725,![11,-4,-40,1,-5,-17,34,20,-12,13,14,-26,40])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4455 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4455

namespace W113Vega13.C08.N4457
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4457.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xdc0c523ac7ab11e412a35c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x1a4ab25b98b744a8aecc05c,0x200100111100,[.raw 2 0x3fdf55f 8 0x13a020130020c04]⟩,⟨2,0x8ad0d15a72fa36eadd6dbc,0x100100121100,[.raw 2 0x37df75f 10 0x13a0201370131012e06]⟩,⟨2,0x18aec742f891efb56a5789e,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13b020130020204]⟩,⟨2,0xe19f5a8449ee046b6d9342,0x1001200111000,[.raw 2 0x1f7f57f 27 0x13b0219371936092b032a012602de24141f501e461b460e03a915]⟩,⟨2,0x63e416c3b0390b794d8d58,0x1101201010011,[.raw 2 0x177ddf5 31 0xa3b05390a37053605340532052f0f2d1424021d0213060e14011e1b013802]⟩,⟨2,0x4aa559424e9368a3296480,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,0x636ad38664886e76f6677a,0x10110201100,[.raw 2 0x3dd7f5f 25 0x13802053a053905340532052f0a2e0a2304190413020e1915]⟩,⟨2,0x5bdcfb862c2837c912860c,0x1101001210001,[.raw 2 0x177ddfd 27 0x193b1e39322f322d012b6423022002190a150212160e6e17012702]⟩,⟨2,0x149d51b4b87fa100a7fa062,0x1001100211000,[.raw 2 0x1f5fd7f 21 0x13b021939082b032a0196235a1e0a15280e01c80f]⟩,⟨2,0x6a5a70dfb35b94448551e,0x1101000210001,[.raw 2 0x177fdfd 8 0x139020127020604]⟩,⟨2,0x2e9f9cb34e1b717c0495b4,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x19036d2235e6ba286a2611e,0x1001010120001,[.raw 2 0x1f777fd 12 0x13901380137060136020604]⟩,⟨2,0xb98d4599616a46ddd9b140,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1314f067e5458dd272e15c8,0x1001021010011,[.raw 2 0x1f7ddf5 31 0x1370202933a193902de38193201af30192f192d042801263c10320e03db17]⟩,⟨2,0x3138b523bf978176b0253e,0x110101021110,[.raw 2 0x35ddf57 12 0x13602060401390138013706]⟩,⟨2,0x23b5de96bccc866caf3fa0,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x82d57ae3f36cb5cb154954,0x110011020111,[.raw 2 0x35f5fd5 31 0xf3a0f3819370f360a30012b142414230620041e02190e0e020d231b013b02]⟩,⟨2,0x612e45c5bcd14909ac7850,0x110011200111,[.raw 2 0x35f5fd5 21 0x1939082b032a0196235a1e0a15280e01c80f013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4457.length) := [(0x2f9dd068a3c64a8d1e455b8,3,16),(0x65ca27adb99db533d633b0,3,41),(0x196de42efeee36bb7913da,13,43),(0x303288ba868b6c4d7a71cb4,14,14),(0x21ae9c345789be1d955a670,14,46),(0x3cb0a0ba6dd5cccf7097d0e,14,48),(0x1994b7b85b4475b58827f94,15,35),(0x4cbe7e398b499ab565bc8c,15,50),(0x3867f9316e51ba5d57d62,16,47),(0x1240b37abe3f234bc316dc2,16,50),(0x1547602c579ae9f96a5b576,16,56),(0x9f2e1c6e408f390be82738,17,35),(0x196b3176b3d93102d69b5e,18,43),(0x1007f79f3a9e7f67d461f4c,18,54),(0x28ca197b4aa73971df984aa,19,52),(0x1f06e9cf6f7bae8194044,21,29),(0x3106769145a4aeb6d7c018c,21,46),(0xffb1f5981323574aced264,21,52),(0xd4d3727782699b4000e88,22,33),(0x8645251ad37cdc10765cc6,22,47),(0x221cc5172734113286a121c,22,49),(0x6d2f070f7cf84f78dab354,22,50),(0x1d8c33eaf33a29cfccd20da,22,54),(0x314daf4736e1c72765fba54,22,55),(0x36154a3aa00bc06f928e27c,24,35),(0x342fd9b403a13b93292952,24,43),(0x95931d4f353b9b839df664,25,25),(0x1d98b3dc7cb37256fb1f78,25,31),(0x2578819d0507f3b0906385a,25,48),(0x15b1c81e7490e0f6f7cf44,25,52),(0x45a4b9700004bcf0b9472a,25,55),(0x34fbf9415482d0c2595d1cc,26,35),(0x16c196b9555689c88cacdc,26,36),(0x25d6c272ced8d958abbbb6,26,43),(0x272c522927ef86879f7d5da,26,47),(0x215eb78699bf16e69fa7ef0,26,52),(0x176653c7c37466b185b510,27,43),(0x40103f577460a811bd0f18,29,29),(0x14adebe047bde13e4d7bac4,29,32),(0xef540693d16536442c9536,29,55),(0x13a33c39d6425341b861c78,31,32),(0x1ba72d9a7d02916fd3a9194,31,35),(0x1828e9532eceba1a4cf807a,31,39),(0x1999f2de1cb7ab71e89f4a,31,43),(0x298704dc6f0c7fd2ea674a4,31,56),(0x4d42c930e251cdc0b3f4b0,32,33),(0x1572937eff4304adcf842fc,33,35),(0x35e70b7e153f1d032cf2980,33,46),(0x5ac1deb4977424619ceaa5a,33,47),(0x19e31c1c3859a5dde92f510,33,52),(0xb160cee5c2e3dc628ee02,33,59),(0x137ff3e16b21da438ad58c0,35,38),(0x80950f0635665d18f1674c,35,42),(0xd16565ac9a52e3ceda8142,38,59),(0x5f5e5cd2d24c51e9c95ca,40,43),(0x4616d49fa418275af399cc,40,47),(0x2ffa1bc476adad428ac69,40,49),(0x4e751cf8e0a9ff9a40c5b,40,50),(0x833fd1669f40610c7a6ebf,40,55),(0x4e94b7f65d521b7d1e08f,40,56),(0x5f2364923bcde8ca2a662a,42,48),(0x331ccb4c172e9d3738613f,42,54),(0x84af1dc54b3934144bfeb3,42,55),(0xd141a589e842eead999ecc,42,56),(0x105ffe7a670222a7137b48d,42,58),(0x9c3ae2a3a8f2228b8bab9,43,44),(0xd2bcc325ddf01fb57b225,43,45),(0x4917e25fa4007974fc57f3,43,48),(0x17c27d0d39b18c4d345f7f,43,50),(0x550c7664caf5bb70079c7e,43,54),(0x34a56c7fdf6f7c9da088c32,47,50),(0x4970d918cec5de0ae73447a,50,50),(0x5a5465570c555203a167bab,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4457 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4457

namespace W113Vega13.C08.N4459
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4459
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4459.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x3b34a8fe2b9e501da8a40,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x284bcc320cfdfeeb3edc0,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x3cf8d85795615b0d50540,0x200100111100,[.raw 2 0x3fdf55f 8 0x13a020130020c04]⟩,⟨2,0x1ceb2a1808d66a0fbc500,0x1200100111100,[.raw 2 0x1fdf55f 13 0x13a01330132012f0209013002]⟩,⟨2,0x2492329089c1334bd1540,0x100100121100,[.raw 2 0x37df75f 10 0x13a0201370131012e06]⟩,⟨2,0x3b0487c6cd9aa4ac6ad00,0x100101211000,[.raw 2 0x37ddd7f 23 0x13c02193b1933012b012a322214160a150a140a0d6413]⟩,⟨2,0x755deb15ed79d0aa7e700,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x15e555f82f2e90dc76660,0x1101001210011,[.raw 2 0x177ddf5 31 0xf3c19390a360f340f32052f142e282302210e190e130211080e551b013802]⟩,⟨2,0x930cc41a94fb3e6ba2e0,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013802]⟩,⟨2,0x29eb3548b0f7640ce3840,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0x2e6d15ccc710834128180,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0xa6f71cef387ef979c880,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1ec91d4dac251eee2e00,0x10110201100,[.raw 2 0x3dd7f5f 31 0x138020f3c19390a360f340f32052f142e282302210e190e130211080e551b]⟩,⟨2,0x2f80656d84829f77b1300,0x10210101100,[.raw 2 0x3df775f 10 0x13802012d020c020106]⟩,⟨2,0x1688f53e6f78c0eeaeb40,0x110101021110,[.raw 2 0x35ddf57 12 0x13602060401390138013706]⟩,⟨2,0x9106f527197e81aa2bc0,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,0x134ebbd55fcd2c02fbec0,0x110011000211,[.raw 2 0x35f5ff5 8 0x13b020133020304]⟩,⟨2,0x2a695ae928cad6e089d00,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x439ae5c85070791dc0c40,0x100101121000,[.raw 2 0x37dd77f 25 0x13c02053805370a3605350533012b02150614060e040d1915]⟩,⟨2,0x26c41d51db937d5d8cc0,0x1121110000,[.raw 2 0x3f5d5ff 14 0x13c01380137013301300a013202]⟩,⟨2,0x539965d05a5f310fa09c0,0x1210010001111,[.raw 2 0x1df7f55 10 0x13202013c0133013006]⟩,⟨2,0x88562122e5af0d4bc840,0x1110020001111,[.raw 2 0x15fff55 14 0x13202013c01380137013301300a]⟩,⟨2,0xd50262c97a0e00be1180,0x1011010020111,[.raw 2 0x1d77fd5 25 0x53805370a3605350533012b02150614060e040d1915013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4459.length) := [(0x1277388435bc120fffee80,3,24),(0x594555ea46edbbafc5c00,3,38),(0x2ab0a7bf2975f44272e80,3,41),(0x62396ee683e4b8f508540,13,55),(0x1efba6d8cdaf2faacc380,14,36),(0x5b621d6fdc81c57b01c40,14,50),(0x42ed9fd3935464f5f40c0,14,52),(0x96e876359ef9ecfe81100,14,55),(0x4e7581732d79792393c00,15,60),(0x14292b497f005be499680,16,35),(0xe8c26f8920aef344c7280,16,36),(0xb56fa1a8a0d267f172ba,16,43),(0x5d4601de1d30af9646fc0,16,47),(0xb33eb56622b31d08daa80,16,49),(0x18b1552a6d1043accfb00,16,50),(0x319aa91002b0e2b814900,16,59),(0x2b418c0bbeff17e6ac4c0,16,60),(0x32b0f099164c12b130a00,17,47),(0x1640a8f1b5c87215efc17,18,43),(0x710026243ee538f3c1140,18,54),(0x15636ac9543db8d14daa80,19,52),(0x4f91ed9ab7511a658dd00,20,22),(0x517d82309fe91651d8c3,20,43),(0xad3c1ba8b2ef5e234340,21,54),(0x7e88650e3fac4c1f1500,22,24),(0x1ef98a71d9a015444f500,22,25),(0x30f3ec1ce63307b0f2400,22,29),(0x9ae6ace5bb2b66f38fc0,22,55),(0x9abf856d69e7c5f3fc0,23,57),(0x9df10f2c4f83ee948923,24,43),(0xd7d396313befda2987bc0,24,52),(0x49eb334daec707519694,26,43),(0x19f87173e95be88d5b3d,27,43),(0x273c0415f3344372bcd40,27,52),(0x8938d188338ef16c69a,28,43),(0xc2283ec1d511fa77cb7c0,28,60),(0x164f158f443f54c71e380,29,29),(0x1235d615eb5a60ef1e1d,29,43),(0x13a48077c06ab2b9f7cb40,29,46),(0x7f9e85a9ba86d73556400,29,48),(0x1e89d04dd95d48ec96a00,29,52),(0x497d488e4949df67ee580,31,59),(0xc6e1cf632aff0c44ab080,32,36),(0x9bf84500551c23b14a900,32,45),(0x1adb8938409823e719640,32,58),(0xd945329d2dce01d852c0,36,42),(0x2b8926c1ac4d843842,38,43),(0x6a0260c38ca9032a8400,38,45),(0x1bfcebd01819bfb08ae0,38,52),(0x6b00a842d1b4d2d982c10,39,56),(0xc82a3a7b73c71b6fdc7,40,43),(0x237b713719cd8241518a0,40,55),(0x1aa9e1f187836e8f1a99,41,43),(0x41fe9326f45b83409980,41,52),(0x2c2058cf437717af4f60,41,56),(0x7f4bb1202333e30394a0,42,52),(0xcc0127b2d5e2943ecd40,42,56),(0xcc25996afe48f6c709a0,42,60),(0x5c72154a0c09c908accf,43,44),(0xc23098922ace51a50e2f,43,57),(0x1109580fccfd434c5469c0,45,46),(0x15672a9a8100d718be5340,47,50),(0x182bab018e0dfc99c886c0,47,54),(0x230b19527e237d3f41ed60,50,50),(0x91e2354b3b407be577340,52,54),(0x3dc66d64e76a7e58f5d80,52,57),(0xf9638376abbb5c6d0a220,55,57),(0x1e7e25a1941bc6ee29ffe0,56,56),(0x110b18fc573f478441e40,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4459 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4459

namespace W113Vega13.C08.N4460
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4460
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4460.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,45617,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013c02]⟩,⟨2,0x35163,0x100100111200,[.raw 2 0x37df57f 8 0x13a02013c020604]⟩,⟨2,76282,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,28198,0x1200100111100,[.raw 2 0x1fdf55f 13 0x13a01330132012f0209013002]⟩,⟨2,1440,0x1101021010011,[.raw 2 0x177ddf5 27 0xf3a0539233705320f30052f052d02110410020e020d2317013802]⟩,⟨2,0x32cd9,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,51744,0x1101001210011,[.raw 2 0x177ddf5 25 0x53a053905340532052f0a2e0a2304190413020e1915013802]⟩,⟨2,24889,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,9186,0x10120101100,[.raw 2 0x3ddf75f 27 0x138020f3a0539233705320f30052f052d02110410020e020d2317]⟩,⟨2,0x2122a,0x10110201100,[.raw 2 0x3dd7f5f 25 0x13802053a053905340532052f0a2e0a2304190413020e1915]⟩,⟨2,4677,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,33117,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,16949,0x1002100110100,[.raw 2 0x1fdf5df 8 0x133020130020304]⟩,⟨2,79745,0x1001010120001,[.raw 2 0x1f777fd 12 0x13901380137060136020604]⟩,⟨2,3025,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,19013,0x110011001211,[.raw 2 0x35f5f75 8 0x13b020304013302]⟩,⟨2,44864,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13c02012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4460.length) := [(3093,0,0),(6434,0,1),(5609,0,2),(5898,0,3),(5950,0,4),(5876,0,5),(6547,0,6),(5538,0,7),(6030,0,8),(5679,0,9),(6360,0,10),(5943,0,11),(5580,0,12),(3401,1,1),(6355,1,2),(6037,1,3),(5692,1,4),(5694,1,5),(6799,1,6),(5498,1,7),(5664,1,8),(5177,1,9),(5980,1,10),(6683,1,11),(5754,1,12),(2279,2,2),(6021,2,3),(6029,2,4),(6255,2,5),(6866,2,6),(5659,2,7),(6753,2,8),(6044,2,9),(7347,2,10),(4858,2,11),(4943,2,12),(2992,3,3),(5873,3,4),(5974,3,5),(5996,3,6),(5997,3,7),(5977,3,8),(5950,3,9),(6000,3,10),(5996,3,11),(5983,3,12),(0x18f717,3,13),(0x38c9b,3,21),(44231,3,23),(54010,3,25),(0x3822f,3,26),(0xa9e52,3,30),(85555,3,33),(29650,3,38),(0x16411d,3,44),(0xedca9,3,47),(0x1cda0,3,59),(3012,4,4),(6062,4,5),(5689,4,6),(6158,4,7),(5854,4,8),(6103,4,9),(5620,4,10),(5935,4,11),(5982,4,12),(2841,5,5),(5249,5,6),(5916,5,7),(5935,5,8),(6238,5,9),(5890,5,10),(6113,5,11),(6776,5,12),(3126,6,6),(5253,6,7),(5510,6,8),(5275,6,9),(5921,6,10),(7192,6,11),(6689,6,12),(0x1a7f27,6,36),(0x15c51b,6,45),(3000,7,7),(6252,7,8),(6537,7,9),(6310,7,10),(5515,7,11),(6488,7,12),(2773,8,8),(5964,8,9),(5136,8,10),(6523,8,11),(6428,8,12),(3213,9,9),(5443,9,10),(5620,9,11),(6037,9,12),(2281,10,10),(7185,10,11),(6272,10,12),(2618,11,11),(4797,11,12),(2232,12,12),(0x57622,12,52),(0x484c8,12,54),(0x2c74e,14,55),(0x1a1d0,14,57),(4649,16,43),(4385,17,43),(38088,18,43),(0x36948,18,52),(76400,19,52),(24021,20,43),(0x7779d,20,47),(0x44882,20,52),(16873,24,43),(24679,24,47),(0x49706,24,52),(72462,26,52),(0x2043c,27,52),(0x2911e,29,52),(0x573f1,29,58),(5679,31,43),(68934,31,52),(10018,32,57),(0xf9cbd,35,36),(0x338ce,35,45),(0x992e0,35,55),(0x83519,35,56),(0x101399,36,48),(0x1db97,39,45),(27044,43,45),(33786,43,49),(24737,43,50),(21204,43,54),(18881,43,58),(0x1295e7,45,46),(0xa7935,45,47),(0x48bea,45,48),(0x9b8d4,45,54),(0x284b2,45,55),(0x1e374,45,59),(0xb2f4c,46,55),(0x2d53e,47,47),(0x548ac,47,54),(0x16265a,47,55),(0x6af0c,47,57),(0x2370c1,47,58),(0x91e06,48,55),(0x2e7be,50,50),(0x6f77e,50,52),(0x59f86,50,54),(0x89c19,52,52),(56845,52,55),(0x68fc2,52,60),(0x44fc4,53,57),(9379,54,54),(0x76046,54,57),(0x99896,55,55),(0x2459d3,55,57),(0x53562,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(719,![2,-7,9,0,-8,26,21,29,-12,-11,-36,-1,-40]),(532,![9,-5,40,0,-5,-11,-21,4,-21,-4,-33,35,32]),(683,![21,40,7,0,-10,-13,40,-25,-8,-31,13,26,-10])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4460 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4460

namespace W113Vega13.C08.N4462
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4462
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4462.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x22e1e40cb365814b46ed1e,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0x7cb4034125a9e797d9e004,0x1101021010011,[.raw 2 0x177ddf5 8 0x137020b04013802]⟩,⟨2,0xd6997cf637051882df1fd2,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xc1082dd355187b214ecb7a,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,0x2f1fa0bbbaf8cfc7b00e00,0x10210101100,[.raw 2 0x3df775f 10 0x13802012d020c020106]⟩,⟨2,0x91cc1d3d8f24d0cac8c32,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x7e0e6a4f0b14ebce14ab66,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0xe4a29f851d969d3138fbe2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0xce070a2a855f3fbcb3688,0x111001020011,[.raw 2 0x357dff5 8 0x12e020135022404]⟩,⟨2,0x4ce3b391d70c7b78c2ad38,0x101111200,[.raw 2 0x3fdd57f 16 0x13a0139013302230801330132013006]⟩,⟨2,0x2f88cdd31ce4fdfc3982e4,0x110100121100,[.raw 2 0x35df75f 21 0x238013601330132012f012e012d02230211013702]⟩,⟨2,0x5e7521fcd56f9652c4148e,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,0x2ff0124ede120d109c6db2,0x1110010001211,[.raw 2 0x15f7f75 12 0x1320201390133012d022308]⟩,⟨2,0x34d8b14fcea43eb5ad24ae,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x25ec9d72ab070ff46d00d2,0x1001011020011,[.raw 2 0x1f75ff5 21 0x137020238013601330132012f012e012d02230211]⟩,⟨2,0x4ca123ec0825a1a28ad4e,0x1010010101112,[.raw 2 0x1df7757 25 0x14391432052f012b462446231816021502101e0c5015012d02]⟩,⟨2,0xec0103772f22c45032892,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x98fcccb713ced2e8c4c36,0x100102011001,[.raw 2 0x37dfd7d 14 0x13a020139013301300223020c0a]⟩,⟨2,0xed3c5c02c30d109f6eb1e0,0x100101021001,[.raw 2 0x37ddf7d 23 0x13a020a3805370a360a33142302190214020e040d0f13]⟩,⟨2,0x6379d6460452357a901596,0x100101011002,[.raw 2 0x37ddd7f 21 0x13a021933012b01291927322214160a15140e6411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4462.length) := [(0x185c244a5c1add7e725726,11,43),(0x14b5f9649f30805d77683e2,13,46),(0x1136b43f4c4e3bc48b5b110,13,55),(0x434025d2bd5458d9e5b16c,14,14),(0x38a00bb017775ebfa42f2c,14,21),(0x6dd935d1035a3f85d73b40,14,29),(0x176762df66c26bacdd9b80,14,42),(0x1f80793ec715af0fe6fd6e,14,46),(0x9ee38eb111f39034c40630,16,16),(0x4700d7d97c3b0e5f458bf2,16,56),(0xb0553480ab32cf6a860c86,16,57),(0xb492753d9b3ac35ee780be,17,47),(0x819823b5bb8e42812fb7ae,17,52),(0x2d7a1702d34b0b0007f8a6,17,58),(0x3024c19ea5dd01690ce88c4,18,54),(0x13dd6cf237b125194d4e45c,18,55),(0x7c1d119f31a64bab537f32,19,52),(0x11d9b0882a5a1c879b42300,20,51),(0x2314d756365ef165c025e92,23,51),(0xae689c2323e5cf28e1032a,24,51),(0x15a422fbf2953c9a38ef7bc,24,52),(0xccea23ec8470d1dd298210,25,44),(0x102493e80d91c5012ab4ce,25,52),(0xde745875fad9d73e2ae8f4,25,53),(0x5b81b06a3df3a0c2e658c14,26,35),(0x2c7272b152d929b286e140a,26,58),(0xc51b4f15bcc6113c382d70,27,35),(0x254504a0fb616ef9ef6792,27,51),(0x62b71d21141b8e29ff58a4,27,52),(0x2275518c2569fcdab79b6c,29,29),(0x2fa7935b034376b62b4d08,29,45),(0xb0d030c6ae9278f3e80230,29,46),(0xcabfb8de9bb0178ed2d7f0,29,57),(0xf02babc8622af5619c3988,30,52),(0x1962be55d23f37a589e56fc,30,58),(0x340d3281b24af75dfe5ece0,31,35),(0x18a33c87b80871ecc1830d0,32,54),(0x21b0997ea0be330044539d8,32,58),(0x1d088fa637097643954034,33,47),(0x241f53a50e0353a16a0df50,33,51),(0x329baceaa29ef556de5e66,35,38),(0x473ec3a4d80a3a95271ece,35,40),(0x6c90a081374c2d25c9fbfe,35,41),(0x192550dea201bc93c36931e,35,42),(0x105c992a5055c924509178,35,43),(0x44adb415422b58f8167ea0,36,42),(0xf7b888b72d1d9e757461,38,43),(0x27afe0c06f0d840c08a34c,38,47),(0x89fbf4b61e348ca0125dd,38,51),(0x308b9711b3de1728a8b223,38,58),(0xb484e345c4408c0b4d4be,40,54),(0x116582a6e547ea956665eb,40,55),(0x11538aa1098dc41e200d37,41,57),(0x4817fe9b6a88273901f5f2,41,58),(0x54b46e299ec088a867bdc2,42,51),(0x77852673120507fbfb7f6,42,54),(0x387554a5dbe98c3c5f5353,42,57),(0x4342e1b6429d61ad642442,42,58),(0x10ffa7a697115078fecd04,43,45),(0x519b4b4768333d32f3d6cd,43,47),(0x271432befeb2f90873d293,43,50),(0x1f686700c8602bb44fa51d,43,51),(0x1243dad7212350d19ff73b,43,53),(0x91712ef34f6bca09d3a50,43,58),(0x349a4040a52a6032a24a0c,46,46),(0xff9b20001d6e996bc572da,46,55),(0x27923644dea74749edcc5e,47,54),(0x35c4d75f233f5c9674dcb9a,50,50),(0x28a9a72fda07c8f6f4a415c,52,54),(0x9ed697554683222b191f9e,52,55),(0x25641062e298c4fdb83eba0,53,53),(0x3e1aaca0d427d4afcccc0b8,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4462 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4462

namespace W113Vega13.C08.N4464
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4464
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4464.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x12af5c08bedaa5c794c104,0x10210101100,[.raw 2 0x3df775f 10 0x13802012d020c020106]⟩,⟨2,0x22a02cf2fc43091b3fa64c,0x10120101100,[.raw 2 0x3ddf75f 8 0x138020137020b04]⟩,⟨2,0x480763e50ecc65e070ad28,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,0x21fdb41abd5f284d44fb6c,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13802012d0223020c020108]⟩,⟨2,0x2afb3d4bf65440fb07766a,0x101201010001,[.raw 2 0x377ddfd 23 0x12d020f3b05390f31052f012b061902150a140a102d13]⟩,⟨2,0x2cbfb7533a8908b3639f2c,0x102101010001,[.raw 2 0x37dddfd 8 0x12d02013a020304]⟩,⟨2,0x2f52de2dd16b5458754ff0,0x101101010002,[.raw 2 0x375ddff 29 0x12d02143b053814320f31052f012b1e241e2308191016021502103c19]⟩,⟨2,0x47fd9da5c70665d29b305a,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x31dce38005e9cc4499c34e,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0x3adc3920a3b8028ff13d18,0x110100121100,[.raw 2 0x35df75f 13 0x193b012b012632221909013702]⟩,⟨2,0x15dc35ac7b9d1bc0bc486e,0x110100201110,[.raw 2 0x35dff57 14 0x13b02220401370131012d022308]⟩,⟨2,0x264baee63ea017d2b5250a,0x101102010001,[.raw 2 0x375fdfd 10 0x12d0201390223020c06]⟩,⟨2,0xa1ea5d662edcc9a9a0fe0a,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0xca25c002dce02caa2cc08,0x110101021100,[.raw 2 0x35ddf5f 13 0x193b012b012619070137022204]⟩,⟨2,0x322d93a9cb60faae74ccc4,0x110101020011,[.raw 2 0x35ddff5 11 0x193b012b01291907013502]⟩,⟨2,0x4eba6c8273e72fb5def5f2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x2489981e4078c42fe2e9f4,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x6a27b72c1a530f99bb630a,0x110101001210,[.raw 2 0x35ddf77 11 0x13b021935012b012a1907]⟩,⟨2,0x64e4c81e26881e6c0c7ede,0x1110010001211,[.raw 2 0x15f7f75 12 0x1320201390133012d022308]⟩,⟨2,0x4dd9c5cf76adb299784b0,0x1001010121100,[.raw 2 0x1f7775f 11 0x13502193b012b01291907]⟩,⟨2,0x3abb5f9f8902425204402e,0x1021010110001,[.raw 2 0x1f775fd 11 0x193a012b01281907013b02]⟩,⟨2,0x6fb0f3e83f3edb08f34ce8,0x1100101121000,[.raw 2 0x17dd77f 27 0x12f02233b4b3a1439143614353730142e062b0c1b161804166917]⟩,⟨2,0x10abb7537a18869c25261a,0x1010010101112,[.raw 2 0x1df7757 29 0x143b053814320f31052f012b1e241e2308191016021502103c19012d02]⟩,⟨2,0x1619c709ab08fecf86f498,0x100101211001,[.raw 2 0x37ddd7d 12 0x12d02240223020308013a02]⟩,⟨2,0x4ade82d89f566f46004bc,0x120101011001,[.raw 2 0x37ddd7d 11 0x193b012b01281907013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4464.length) := [(0x176cc73e19f478b56f92ec,3,38),(0x1d8ed16dc4f8c87376285e,3,40),(0x80c92dd56be2fcab3d934,13,43),(0xec9e787da53fe351263068,13,48),(0xe455e520a5384ea3712b8,13,55),(0x5b63978af403da7db205bc,14,22),(0x1f420090804ec440425f5c,14,29),(0xdff3fa7ae22f4018f38dc,14,43),(0x78d0b9c622f02ba55c5366,14,50),(0x18bbce3637e285de83b7fe,15,43),(0x62f08ce61aa2dd0b3b62aa,15,47),(0xedb06325a49af9f87542d0,15,56),(0x2fda07bf13baf63d9acdc4,16,21),(0x10116074dac604e83a1f07c,16,35),(0x1042deab784ef3e0bfa608,16,43),(0xa187ad1a25ac73f74336b2,16,47),(0x7908060659abfaf1e9a53c,16,56),(0x9dd7fc1213058fe0af700,17,43),(0xa176beaa56dfb4d4053656,17,45),(0x1631f3ad998f2a8131049e,18,43),(0xc33bdd8f6e1890b72ffa04,18,53),(0x176e1bbebde5109a3a18,20,35),(0x8faf3d7e4edf71661664c,20,38),(0x73d9865230ed0e145146c,20,43),(0x5657a37f54880bf8573576,20,53),(0xff61a35d37cdbf66c6fb28,21,48),(0x13256aa747599216e68118a,22,53),(0x9a0414c5db64efa2389dc0,23,51),(0x245fb75e84a53627ff2b4,24,43),(0x1307d46782438d85f3dde,24,47),(0x10d136a962e18b9eb763b40,24,51),(0x11f9a3aa90ef76d49d8f026,24,52),(0x109448c521ed63e5ce9914,24,56),(0x26eb39cf7d2cc0f9fce264,25,25),(0x251021ef1ec62e4a2800f8e,25,51),(0x9352b98661602a331f3b7e,25,58),(0x1b11d6fa6b527e9d723088c,26,35),(0x12261bfb5dbff57b70537c,26,43),(0xb99515e0f8328f697f5d0,27,43),(0x122715faf2b11834059da0,29,43),(0xb6c1fd831000e114f671e2,29,48),(0xb5bb848cf5c83c721ce7c,29,55),(0x4cf4f05304d677a6ef1324,29,57),(0x454888872ad721a92d0914,29,59),(0x1b75e26f138bc6f14a5eab8,31,34),(0x2374f18a53134d8863daf80,31,35),(0x159f332303f838159974e80,32,45),(0x5cb6d7ff972035b4ee166e,32,54),(0x1ee0e2d5fa4201cb8dda80a,33,59),(0x20eb00b555fbba11c6f456,34,42),(0x3d75995e73ebe7765c3182,35,41),(0x35a87ca5f8f125173c2b8,35,42),(0xc6cb03bc5a81362d49250,36,42),(0x5f36d4496719a8eab2cd3,38,45),(0x3b9f7627fbc86a1065c487,38,59),(0x1de9889f16677a7fd10a7,40,43),(0x1d24900c00d567160a21c1,40,48),(0x232c3a0efbab16ab5a527f,40,55),(0x142499bd8a93f8083e39bb,40,56),(0xe7d86f75e3860a8ed2b88,41,45),(0x1d17c5fb3cb3e044b36ef0,41,59),(0x6603f1ba87becee80d9,42,42),(0x858975fa31780d0953298,42,56),(0x5706f5150fcf320bd9a2b3,42,59),(0xa07749969cc0a87bb2628,43,50),(0x1491526057624a7cfcc8877,50,50),(0x358d91a2d9b979198457601,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4464 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4464

namespace W113Vega13.C08.N4466
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4466
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4466.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,25601,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13802012d0223020c020108]⟩,⟨2,14996,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,0x2e905,0x10120101100,[.raw 2 0x3ddf75f 8 0x138020137020b04]⟩,⟨2,49552,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0x23eba,0x100100121100,[.raw 2 0x37df75f 10 0x13c0201370131012e06]⟩,⟨2,0x1fd5d,0x1110010001211,[.raw 2 0x15f7f75 12 0x1320201390133012d022308]⟩,⟨2,0x19398,0x200100111100,[.raw 2 0x3fdf55f 8 0x13c020130020c04]⟩,⟨2,32880,0x1200100111100,[.raw 2 0x1fdf55f 13 0x13c01330132012f0209013002]⟩,⟨2,0x1a45f,0x102101010001,[.raw 2 0x37dddfd 8 0x12d02013a020304]⟩,⟨2,22636,0x101201010001,[.raw 2 0x377ddfd 29 0x12d020f3a143905340a310f2f012b1424021d0219061606140c103c19]⟩,⟨2,35683,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013a02]⟩,⟨2,30193,0x1001020110001,[.raw 2 0x1f7f5fd 23 0x13b020a3c143905360f300a2f021f02180210040e1e13]⟩,⟨2,593,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,29380,0x110011001211,[.raw 2 0x35f5f75 12 0x1390132012d022308013302]⟩,⟨2,16873,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,36756,0x1001010120001,[.raw 2 0x1f777fd 23 0x13b020a390f36052f052e0221022002190211020e1913]⟩,⟨2,25670,0x1012010100110,[.raw 2 0x1df77d7 8 0x13a02012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4466.length) := [(9377,0,0),(19743,0,1),(19041,0,2),(20468,0,3),(20708,0,4),(19370,0,5),(18863,0,6),(19155,0,7),(19901,0,8),(20054,0,9),(20702,0,10),(19992,0,11),(19324,0,12),(9070,1,1),(19692,1,2),(20737,1,3),(19561,1,4),(20511,1,5),(20240,1,6),(20186,1,7),(20038,1,8),(18911,1,9),(18811,1,10),(19561,1,11),(19663,1,12),(98984,1,14),(0x3d156,1,32),(0xe945d,1,47),(9629,2,2),(19823,2,3),(20333,2,4),(19716,2,5),(19606,2,6),(19486,2,7),(19803,2,8),(20149,2,9),(19983,2,10),(19243,2,11),(19755,2,12),(9369,3,3),(19039,3,4),(18979,3,5),(19708,3,6),(20017,3,7),(18605,3,8),(20604,3,9),(20140,3,10),(19929,3,11),(0x9f5046,3,12),(0xc1f68,3,14),(90685,3,22),(0x30dcc6,3,35),(0x147afd,3,45),(0x1cace8,3,46),(0x2550b,3,51),(0x7f594,3,53),(0x69634,3,59),(9398,4,4),(19930,4,5),(20449,4,6),(20173,4,7),(19377,4,8),(19158,4,9),(18658,4,10),(19666,4,11),(20044,4,12),(9735,5,5),(19527,5,6),(19189,5,7),(19828,5,8),(19994,5,9),(19917,5,10),(19339,5,11),(19956,5,12),(9527,6,6),(18662,6,7),(20384,6,8),(19523,6,9),(20245,6,10),(19755,6,11),(19773,6,12),(9549,7,7),(20022,7,8),(19665,7,9),(20683,7,10),(20249,7,11),(19241,7,12),(9730,8,8),(20079,8,9),(19102,8,10),(18790,8,11),(20269,8,12),(9269,9,9),(19370,9,10),(20584,9,11),(19292,9,12),(9538,10,10),(20136,10,11),(19356,10,12),(9901,11,11),(19258,11,12),(10028,12,12),(1466,12,43),(12281,16,43),(0x2695a,17,48),(20499,20,43),(8683,20,47),(0xa0954,22,57),(6012,24,43),(0x29e1e,24,47),(0x43ae0,24,52),(0x1dea1,25,35),(0x5ba8c,29,45),(0x79301,29,57),(21512,31,45),(34402,32,45),(42900,32,55),(0x477c4,32,60),(0x2804f,33,45),(0xc0bd4,35,36),(77607,35,45),(0x50c5f,35,48),(0x23a339,35,55),(0xb7721,35,59),(0x16d706,35,60),(0x3a0c6,36,57),(4460,42,57),(68923,43,47),(78402,43,48),(33421,43,50),(33971,43,54),(3260,43,55),(78153,43,59),(183,44,56),(0x607c6,45,46),(0xed4fa,45,47),(0x8afd4,45,50),(0x4d0e2,45,60),(24764,47,48),(0xc6612,47,52),(0x49219,47,54),(49464,47,55),(0x14a0f4,47,57),(0x6210d,48,52),(0x520d1,48,53),(0x108119,48,57),(0x327b1,48,60),(0x59242,50,57),(0x2990a,50,60),(656,51,52),(33802,52,54),(0x577c8,52,55),(0x8e340,52,56),(0xbccc8,52,58),(0x29b9e,52,59),(0x15a328,52,60),(0x12e06b,56,57),(0x13f9ac,56,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(466,![40,-4,36,-4,-38,8,14,-3,-4,-37,-27,30,-1]),(202,![9,-27,-12,0,-10,12,26,40,-15,15,-21,-27,5]),(441,![21,-11,-13,34,-16,-23,-20,29,-35,21,34,40,-40]),(2059,![14,38,6,-40,-13,-17,6,2,-23,26,7,-6,8]),(1187,![21,17,30,0,-16,-4,-3,-32,-3,-23,0,40,-5]),(43130,![1,4,-2,0,0,-3,4,1,-3,0,1,1,3])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4466 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4466

namespace W113Vega13.C08.N4468
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4468
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4468.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x57b2843ae1650328670cca18,0x1121001010011,[.raw 2 0x177ddf5 15 0x13c01330132012f022e020b013802]⟩,⟨2,0x6f2ee9a58ebc1e8e81e2cb04,0x110101020001,[.raw 2 0x35ddffd 12 0x13d0131012d060135020104]⟩,⟨2,0x1ddb7a4a3aa36e9c432313b8,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1907f85d10d3019fe3b11f3e,0x110011001211,[.raw 2 0x35f5f75 12 0x1390132012d022308013302]⟩,⟨2,0x1f7a2f113f07fc2276460c2a,0x110211001011,[.raw 2 0x35f5f75 10 0x1300224020306013302]⟩,⟨2,0x5300d89993df615c79124096,0x120101010001,[.raw 2 0x37dddfd 12 0x13d0131012d06013a020304]⟩,⟨2,0x1feef81549950f8df640f3fa,0x101201010001,[.raw 2 0x377ddfd 25 0x12d020f3d19390f341e310a2f022b0619041514141a106915]⟩,⟨2,0x422063d0b41354dfeb8e2acc,0x102101010001,[.raw 2 0x37dddfd 8 0x12d02013a020304]⟩,⟨2,0x26ba50aac1b960f46fa4aa6,0x101101010002,[.raw 2 0x375ddff 32 0x12d020f3d19390f3437321e310a2f022b6e246e2306192a160415041001a01b]⟩,⟨2,0x2bbff46bce219d29beb98248,0x20110101100,[.raw 2 0x3fd775f 15 0x13802013c01330132012f022e020b]⟩,⟨2,0x39e835615abafc3a42e2fa32,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x6f0afb7786f671455f7fec1e,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x468032c3a4fac4ad4884a44a,0x1110010001211,[.raw 2 0x15f7f75 12 0x1320201390133012d022308]⟩,⟨2,0x20c1445b6a31712e5386294,0x1101110002,[.raw 2 0x3f5d5ff 14 0x13d013b01380134012d0a013202]⟩,⟨2,0x7666529273ed3193c9de12b0,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13b020139020b04]⟩,⟨2,0x4a05f6de5841089c6d728d0,0x1101001210001,[.raw 2 0x177ddfd 17 0x13c01330132012f022d0423020d012702]⟩,⟨2,0x1bf7374b35f1f5d86ff27c24,0x110101020011,[.raw 2 0x35ddff5 15 0x1e3d01293c240a210c1d550b013502]⟩,⟨2,0x23dede7b30dca35dc9d3a1d2,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x13d013b0134060138020b04]⟩,⟨2,0x2f6bd47847d485351f1835ee,0x120100111100,[.raw 2 0x37df55f 21 0x238013601330132012f012e012d02230211013c02]⟩,⟨2,0xf2d4ac4324180f0fe5a259c,0x1120010001111,[.raw 2 0x17f7f55 14 0x13202013d013c01380133012c0a]⟩,⟨2,0x6e3fa167d74fc5f27aeeb62,0x10112001110,[.raw 2 0x3dd7f57 17 0x13902013c01330132012f022d0423020d]⟩,⟨2,0x167d5012ad19665693a05c8,0x100101210001,[.raw 2 0x37dddfd 12 0x12d0224022306013a020304]⟩,⟨2,0x1dc090857caa2feae32ba52,0x100101211001,[.raw 2 0x37ddd7d 12 0x12d02240223020308013a02]⟩,⟨2,0x173b44f51bf8a927d395708,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013a02]⟩,⟨2,0xaa4a3810458906232c612cc,0x120101011001,[.raw 2 0x37ddd7d 12 0x13d0131012d020308013a02]⟩,⟨2,0xc136c9c9f95b38bf36ae39e,0x110110201100,[.raw 2 0x35d7f5f 12 0x138020b04013d013b013406]⟩,⟨2,0x37dd5fc3bdafcece0bd088c,0x1101110200,[.raw 2 0x3f5d5ff 12 0x1390133012d022308013202]⟩,⟨2,0x44aa9f6fb301adaecbff15d4,0x1100101121000,[.raw 2 0x17dd77f 27 0x12f02503a2839283628352830052e232d052b0a1b021808166917]⟩,⟨2,0x2f55ee4baa005550ce673b4,0x110101001112,[.raw 2 0x35ddf57 14 0x13d013801340132012d0a013b02]⟩,⟨2,0x2744cbe9ad38d63a42a01f12,0x1010010020111,[.raw 2 0x1df7fd5 14 0x13d01380137013301320a012c02]⟩,⟨2,0x497a05a3c1f0765c2a31e3e,0x11010020111,[.raw 2 0x3d77fd5 27 0x503a2839283628352830052e232d052b0a1b021808166917012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4468.length) := [(0x2d5020933b176832827c9458,3,40),(0xf101301ad8699414caef960,13,43),(0x7f66b4886b55c38c0e6b70,13,52),(0xc65fc3581862ad4d65c24350,13,60),(0x46ab2cdfc14ece366dea85a4,14,22),(0x101374bcdc7ccb64dc10b49d6,14,50),(0xbd327d547623b8563aaa478c,14,52),(0x3cdf503d65b0872a73eaae7c,16,47),(0x8baa0086f384224e14f020bc,16,56),(0x2490c03157df7a2e47919682,17,45),(0x12684c1975769033c49179fe6,17,52),(0x11d9abefeaffe672c48e41c1c,18,53),(0x1a1ab8d1509cf11ffdfb68d0,19,25),(0x14a3d474ad1f1860b964bf4,19,52),(0x43610cf4323a7a3db4d88f28,20,57),(0xddb2ca8cfbbd8aeaffad608,22,50),(0x7f81168cd675b701e36ee83a,22,55),(0x19331126463b50f05ef594e4,22,60),(0x555daac7f320e4a5e36c48a8,24,47),(0xaf6311ffea4263e3e88ec34,24,51),(0x131bcf6c4921b1b35ed7a4cb6,24,52),(0x44b5bb263b396ce37774f538,25,25),(0x9df062e2101f839cecc93406,25,51),(0xbadb1a5ac4bf8a39a454c70,27,52),(0x45f81132695b8af9fe9f2fd0,27,61),(0x196491307f689a30a4d16af0a,28,61),(0x11c102cb8b90af286853f452e,29,45),(0x4d69eb66e829a0573bad9a,29,55),(0x1d89be2857c58883faae0d1a,29,57),(0x344576029b8ad0821c1c4e86,29,61),(0xc7867edf968068c3ace8fa0c,31,35),(0xd98c84e7efb8d3db44c2998e,31,61),(0x4eefcc6c1068c3b231a0839e,33,45),(0x41b731b5182a8bddfc8eaec6,33,61),(0x194784f430afa58dd492920a,35,40),(0xf1252888aa5f2dea253955c,35,41),(0x28ef8c87b98ffd3808120d9e,35,42),(0x282c3a94cbe650fbe4ba2,38,43),(0x3c69b3cf5452269375b477c8,38,45),(0x11135c56e9abead82e821662,38,56),(0x1bdaef6d3de84b7415b7924,40,56),(0xc32b173c423faeff7ab6da4,40,61),(0x1bc5d1b129bebfae4ed40505,41,45),(0x1a453383fdae7995c389a846,42,54),(0x1e5108d64a878adb7f76c93c,42,57),(0x3492a75b15fff2950b134747,42,61),(0x1efa93b976e5b950ad84a784,43,45),(0xad82582bd1801bd6d696f4b,43,46),(0x2f7e6f7a8fa05ae630ebb453,43,47),(0x30296411db54cbbb294d1269,43,50),(0x46ff629ad12dcc30f5c1f5e,43,51),(0x4a22ddbf35c03a9f6e5f0b7f,43,53),(0x18d58de96437e9caf02cee6e,43,54),(0xab1b43b6f2bbc7c6c832f4c,43,60),(0x25b08948ebdaa693f5edb2c,43,61),(0x3a90bd0f8c29317d0f57b04fc,47,54),(0x834563536286b4bdd91bcd6c,48,60),(0x8f66f6a808519e2ac31b3ffc,50,50),(0xafbfebaa5ccf68e21ece5018,52,54),(0x39ae48aaa3e372ff86d876000,56,56),(0xf5e2c0cdfc1d7a2467e0824c,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4468 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4468

namespace W113Vega13.C08.N4469
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4469
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4469.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2733d1e,0x1101021010011,[.raw 2 0x177ddf5 8 0x137020b04013802]⟩,⟨2,0x9390a60,0x1121001010011,[.raw 2 0x177ddf5 15 0x13c01330132012f022e020b013802]⟩,⟨2,0xa8863f,0x102100111100,[.raw 2 0x37df55f 12 0x13d0136012d022308013c02]⟩,⟨2,0x2d577fc,0x10110201100,[.raw 2 0x3dd7f5f 19 0x13802013c01330132012f022d04230401020f]⟩,⟨2,0x8cde089,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x3a53145,0x120100111100,[.raw 2 0x37df55f 21 0x238013601330132012f012e012d02230211013c02]⟩,⟨2,0x147591,0x1012011000011,[.raw 2 0x1df5ff5 12 0x13c02013d0136012d022308]⟩,⟨2,0x28ec3c9,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13b020139020b04]⟩,⟨2,0x5e83ea4,0x1001010120001,[.raw 2 0x1f777fd 23 0x13b020a390f36052f052e0221022002190211020e1913]⟩,⟨2,0xb702e04,0x1110010001211,[.raw 2 0x15f7f75 12 0x1320201390133012d022308]⟩,⟨2,0x1f6d363,0x101201010001,[.raw 2 0x377ddfd 29 0x12d02193c0a3a1939193419310a2f032b0a2706200619101424107d19]⟩,⟨2,0x3c4841f,0x10210101110,[.raw 2 0x3df7757 15 0x12702013c01330132012f022d020b]⟩,⟨2,0x55578a6,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,0xf0fc4d,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4469.length) := [(88969,0,0),(0x2b46f,0,1),(0x2b219,0,2),(0x2b59d,0,3),(0x2bacf,0,4),(0x2b36d,0,5),(0x2b46f,0,6),(0x2b5c5,0,7),(0x2b470,0,8),(0x2b515,0,9),(0x2ba90,0,10),(0x2b345,0,11),(0x2b1fb,0,12),(88666,1,1),(0x2b20e,1,2),(0x2b7ae,1,3),(0x2b832,1,4),(0x2b336,1,5),(0x2b568,1,6),(0x2b8d4,1,7),(0x2b3c3,1,8),(0x2b7a8,1,9),(0x2b809,1,10),(0x2b152,1,11),(0x2b64e,1,12),(0x17b1e0d1,1,47),(0x99f397a,1,60),(88203,2,2),(0x2b86e,2,3),(0x2b18e,2,4),(0x2b716,2,5),(0x2ba46,2,6),(0x2bb6c,2,7),(0x2b6cf,2,8),(0x2b61a,2,9),(0x2b709,2,10),(0x2b384,2,11),(0x2b46c,2,12),(88909,3,3),(0x2b556,3,4),(0x2b468,3,5),(0x2b508,3,6),(0x2b31c,3,7),(0x2b7b1,3,8),(0x2b2d6,3,9),(0x2b691,3,10),(0x2b75a,3,11),(0x2b2ac,3,12),(0x41bc3800,3,14),(0xddbc9e2,3,17),(0x146b7364,3,32),(0x4ba71578,3,47),(0xb0aa9ca1,3,51),(0xc365aba,3,57),(0x2f500cd6,3,61),(88761,4,4),(0x2b3e4,4,5),(0x2b708,4,6),(0x2b514,4,7),(0x2b2d5,4,8),(0x2b2aa,4,9),(0x2b9f1,4,10),(0x2ba94,4,11),(0x2b4e2,4,12),(89218,5,5),(0x2b672,5,6),(0x2b63c,5,7),(0x2b67d,5,8),(0x2b7e8,5,9),(0x2b121,5,10),(0x2b4bb,5,11),(0x2b7f0,5,12),(88361,6,6),(0x2b390,6,7),(0x2b747,6,8),(0x2b7a6,6,9),(0x2b061,6,10),(0x2b416,6,11),(0x2b966,6,12),(88176,7,7),(0x2b733,7,8),(0x2b440,7,9),(0x2b4a1,7,10),(0x2b828,7,11),(0x2b412,7,12),(88943,8,8),(0x2b60b,8,9),(0x2b368,8,10),(0x2b5e2,8,11),(0x2b645,8,12),(88456,9,9),(0x2b757,9,10),(0x2b8da,9,11),(0x2b2be,9,12),(0x330a345,9,43),(88261,10,10),(0x2b45d,10,11),(0x2bc9d,10,12),(87796,11,11),(0x2b5f2,11,12),(0x8df73d5b,11,35),(0x1a3d6a2,11,43),(87483,12,12),(0x183e685,12,43),(0x1e05f778,12,52),(0x78848ec,13,35),(0xda53e8f,13,45),(0x13dc5d44,14,52),(0x420d64c,25,35),(0x7b3d6b,29,54),(0x8e12950,32,54),(0x7992277a,34,57),(0x263196,35,38),(0x1ca0911,35,41),(0x1aeeb4b,35,44),(0x35eb5508,35,47),(0x399115d5,35,48),(0x1144be6f,35,53),(0x68b80c7f,35,54),(0x7c93d662,35,55),(0x3fa42b4,35,58),(0x627fcdba,35,59),(0x113a76,38,43),(0x5d8b21,38,45),(0x1943ef3,38,52),(0xc937d,40,43),(0x3f2c4bd,43,45),(0x52882da,43,47),(0x4de8aa0,43,50),(0xfd15e0,43,53),(0xbc6667,43,54),(0x3b9a2d1,43,61),(0x2c9df05f,44,47),(0x8a43034,44,51),(0x5c7a05b0,45,46),(0x48e1cc55,45,47),(0x12659a4a,45,51),(0x880db8,45,53),(0x4ef21c47,45,54),(0x23c1337f,45,55),(0x34259fcd,45,58),(0x10cea548,45,60),(0x5a2b0b5,47,48),(0x25a57975,47,52),(0x28868890,47,53),(0x37035994,47,54),(0x1245ebe5,47,57),(0x1c0b911b,47,61),(0x118689d,50,52),(0x22ef09aa,51,55),(0x142f4762,52,53),(0x290fb952,52,54),(0xa292249,52,60),(0x23ca6410,54,56),(0x352ba846,54,60),(0x5dc025cc,55,60),(0x3581013,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1c40dd,![0,0,0,2,-2,0,2,0,0,-2,3,2,-4]),(0x21106b,![2,1,-4,18,-19,-4,25,2,-4,-17,31,22,-40]),(0x1d4dc9,![26,40,-13,-11,29,-27,-16,-20,-27,-9,25,14,10]),(0x48fc4,![29,32,11,-8,-20,1,-5,-21,1,-21,-6,40,15]),(0xa3587,![26,-6,-40,18,-15,-16,19,35,-16,-11,10,7,8]),(0x469fe58,![1,3,1,-3,-1,1,1,-2,1,-4,0,2,-1]),(0x210f0,![13,-1,1,40,-4,-20,6,3,2,-15,7,17,-11]),(0x7e42d,![14,34,27,-11,-9,-8,-8,-25,-9,-12,-1,40,9]),(0x9c319,![16,-9,11,27,5,-15,-13,8,-8,19,-32,-3,40]),(0xff12e,![40,8,-26,11,1,-37,-1,24,-22,-15,27,1,-9]),(0x3eff0,![21,-15,-18,-40,31,24,-6,-8,-38,8,-16,5,1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4469 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4469

namespace W113Vega13.C08.N4473
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4473
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4473.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xab7b99df99f3debbe542,0x110101020001,[.raw 2 0x35ddffd 12 0x1390131012d060135020104]⟩,⟨2,0x479697ba16f4cb9ca598,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩,⟨2,0xa86017014e6a82b240b0,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x851f6b5e5a7f51038be6,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0xe0af2dd54e5ffb6d6d6,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0x61851f1c5dcd2b89387a,0x110011001211,[.raw 2 0x35f5f75 8 0x13a020604013302]⟩,⟨2,0x8b0b851bc36d9f118930,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x726a8550ed3c2efc4e04,0x110010001211,[.raw 2 0x35f7f75 8 0x13a020133020604]⟩,⟨2,0x34ad876a20f08bd535c,0x1101001210001,[.raw 2 0x177ddfd 12 0x1380131012d022308012702]⟩,⟨2,0xcfa53126e3bb3c8b62,0x110121000011,[.raw 2 0x35ddff5 8 0x130022404013502]⟩,⟨2,0x21ed72404fed2872bbc8,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a0133012f06013002]⟩,⟨2,0xd9bbf45a969b3527f3f2,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x1a6d57039dc0ce8685c6,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0xd98ddb299c3619ae371c,0x210010001111,[.raw 2 0x3df7f55 10 0x13a0201330130012f06]⟩,⟨2,0x24d5437981ae818443c,0x101101010002,[.raw 2 0x375ddff 29 0x12d020f3a14390f37143414322831012b0a23021f0e190a1602104119]⟩,⟨2,0x49e9f03350717c71a148,0x1200101111000,[.raw 2 0x1fdd57f 10 0x12f02013a0133013006]⟩,⟨2,0x1e6b9545d727eb42622a,0x210110101100,[.raw 2 0x3dd775f 8 0x137020704013802]⟩,⟨2,0x1265f90fd62e5ae3ee98,0x120001010011,[.raw 2 0x37fddf5 8 0x139020131020904]⟩,⟨2,0x2a2694e3bba6ff205e74,0x210100101100,[.raw 2 0x3ddf75f 8 0x137020138020704]⟩,⟨2,0x496745795457f6b31c,0x110100201100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4473.length) := [(0xaf0ff073b59d3f5daed4,3,38),(0x2c9519501813521c5ca,13,43),(0xf645b1a262461dec08,14,43),(0x27d62e168ad4b982380f8,14,57),(0x18d000b6cfb10707cfc4,16,36),(0xf28afdd042100586bb0,16,43),(0x798fb66e7f5e2d666474,16,47),(0xc9c6c38c825c170e77b2,16,49),(0x1354025cf08b0e35ebe8,16,52),(0x139b463504369b4c0f464,16,55),(0xf4db6977f8dda762fe8c,17,47),(0x73ffa1231c013e055cb0,17,52),(0x458e1d8d994ad03a9548,17,56),(0x1ce42bad7f45f94501be8,18,35),(0x1ee4ca61354a212267484,18,57),(0xb8c550c26d5274f28a08,19,25),(0x1e5a9e3f3c137ae81eb46,19,52),(0x19c01424f78ab731a91c8,19,55),(0x4e413300ac8670aa07d8,20,25),(0x344e69e0db2e44bf2698c,20,45),(0x15b4b2c45431fa5e0db9a,20,49),(0x6922f7104ee145bf49c0,21,48),(0x66faa343579d9c43d468,22,25),(0x2a9df1393621888eef0,22,42),(0x1289ff565d2f72567f930,22,49),(0x94a45693b9804a9022f0,23,24),(0x1b9e35dd19c0d2774ac5e,23,48),(0x31b2cb1828683d7981b8,24,43),(0xb25e49870253a0b23ea,24,45),(0x23fcd74f1d2a43eb99ada,24,52),(0x7f0ad5740851b69ceb48,25,29),(0x4c4083451de5f0985b2,25,42),(0xd9e7d149c8184aeca5a,25,43),(0x192d309172a8b53d96e54,25,58),(0x274df357cd462cbf47bfc,26,36),(0x1c3402ab6e907fbaa74a4,29,45),(0x65d8bcaff0394d56619e,29,57),(0x5cb1e94b14ad6ee0420,30,31),(0xf5be5dca94618a99a608,30,36),(0x5df10a51d6c4ea81299c,30,52),(0x3d1733730a1b23296f60,31,35),(0x119b8374d549165c7a220,31,39),(0x2d60cd4f021ae3b306c,31,43),(0x1a1be793fa21980f66610,31,55),(0x1ef873b588f7516ee7880,32,45),(0x12aeafb5d0cbb1e7c5236,32,57),(0x224411513901490f591e,33,55),(0x171d1798bef7eeabae1c0,33,57),(0x129bb5a2cd071b0aafaa,36,42),(0x7eff6aa89a2e00c301,38,43),(0xc7739595c97402901d6,38,45),(0x3e9acc9fa0b96f637a22,38,52),(0x2d82a63464e9ae42ce1c,39,42),(0x27e1b455d06e7cbdebf,40,43),(0x8dff9e4648a9e902e38,40,48),(0x4ca7ab3e217515efd682,40,49),(0x5c6dde267e7b8c5e20c2,40,57),(0x27b95dd230c2ef26cbec,41,57),(0x103f515a4531967162ba,42,52),(0x5796359bf27d6aad946,42,55),(0x4b458d8bd301c0c431bb,42,57),(0x19c21cde75797dffd0af,42,58),(0x31976f0daa09043f4b73,43,45),(0x693bc5577023b9852bd6,43,47),(0x492bf8a994615e41ad4b,43,48),(0x182d298e28daa3a17793,43,56),(0x37c5663fece4a731f2c9,43,58),(0x2b8c98553943e81d135b0,47,55),(0x3fb6c5e6fae636807706b,48,48),(0x112b42f3e07cdfccfbd7a,50,50),(0x2786edfc9a34c7502aa3d,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4473 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4473

namespace W113Vega13.C08.N4474
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4474
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4474.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x201e9280a8e5edce25aa20,0x110101020001,[.raw 2 0x35ddffd 12 0x1390131012d060135020104]⟩,⟨2,0x26a4adf2000d6ac9b52b54,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x6a62a71ec2c467331c14c,0x101201010001,[.raw 2 0x377ddfd 25 0x12d0205390536053405320f3105270a240419041402101e15]⟩,⟨2,0x975adc2964c03f1646376,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x138020137020704]⟩,⟨2,0x29577ed32cdc95907fa95c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1cbf840689154143124f9c,0x1101001210001,[.raw 2 0x177ddfd 12 0x1380131012d022308012702]⟩,⟨2,0x3b5379ad705295a834f07e,0x110210001111,[.raw 2 0x35f7f55 10 0x132012d012706013a02]⟩,⟨2,0x44d5b7676f5ea82010ba06,0x2110010001111,[.raw 2 0x35f7f55 6 0x13202013a02]⟩,⟨2,0x16092c805dba388a78abe4,0x1200100111100,[.raw 2 0x1fdf55f 12 0x13801370135022408013002]⟩,⟨2,0x3112b20ce07a5f70d7d610,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x307e5ed9a84e4a34fd966e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x1234c5f0ce2a0b049691e6,0x110121000011,[.raw 2 0x35ddff5 8 0x130022404013502]⟩,⟨2,0x2417a64eb5585e85f06dac,0x1001001210011,[.raw 2 0x1f7ddf5 27 0x193a193914380f371934012b0a2310190a1602134b150137020704]⟩,⟨2,0x24fbdfc67f7750860b100,0x110010021111,[.raw 2 0x35f7f55 22 0x4b3632354b324b30062b01261e1e0a1a019611013a02]⟩,⟨2,0xd42ddec2ffec5336901f4,0x210100101100,[.raw 2 0x3ddf75f 8 0x137020138020704]⟩,⟨2,0xf81d7e5d92c1b16728596,0x1001020111100,[.raw 2 0x1f7f55f 8 0x135020130022404]⟩,⟨2,0x727ec8c944df08e47320,0x10110201110,[.raw 2 0x3dd7f57 12 0x1270201380131012d022308]⟩,⟨2,0x10cb13d5c0415161b89b0,0x110110201100,[.raw 2 0x35d7f5f 27 0x137020704193a193914380f371934012b0a2310190a1602134b15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4474.length) := [(0x777dcec4fd148e584873c2,3,38),(0x714abb51b9b0ce09af5cc,3,42),(0x5887b0c3cdc52cb95a53c,13,14),(0x3a58a6430f8348aed7b44,13,22),(0x55eb5adc192d01d3f2452,13,43),(0xfff414d780dba221dec64,13,48),(0xeca6a3599a6bb73cac2e4,13,50),(0xe29576a373619c135eb98,14,14),(0xd16bf8b9d76fe283aba98,14,22),(0xe3e56cc4394b996fe5c882,14,57),(0x5547b5260f83e4012a1fa2,15,55),(0x14cb580d3bd0ff5f451cfc,16,16),(0x455c007bf1f35f3191c1c8,16,35),(0xdf362b1b576a078f900ec,16,43),(0xa15d495e23befeee2acc06,16,50),(0x9b598247fc2a6c90792a9c,16,55),(0x369fec076e5ad5a088652c,17,47),(0x109c6de5aea8fc0c7389d4,17,55),(0x4d9769edc9df302e3efa3c,17,56),(0xc7d95d3b6bf442a916db0,18,55),(0xc6f2e3a329fc6fabd8cb56,18,57),(0x6d9b0e6e1d09fcb7934706,19,52),(0xcea7978fc0b93c3b26f4,20,25),(0x8321932c521c591154f8c,21,48),(0x581166fc169d7ded0f8e8,22,22),(0x34029328ba70f210505ae4,22,25),(0x402e7e6790530c90e4212,22,40),(0x46b8dfd6331db7143562,22,48),(0x3f18be1a09afb8e8b1ea1a,22,50),(0x84fc77fbb9f10a1a77c4e,23,58),(0x13d7a232b4624e1a9c081c,24,31),(0x6ed8d5318f65ef2d38d50,24,43),(0xe0a1f62093a0966f855dda,24,49),(0x6a0bee543a4e53bb6d3f76,24,52),(0xf98042780858d4a4da2f14,24,58),(0x734c1b68c9303b0471f1c,25,25),(0x3112045e93bbce6ec1a84,25,26),(0x274b2319fda5ffbb362b2c,25,31),(0x2a44d4747b92edd348648,25,42),(0x1793a78a8be109d46a572,26,43),(0x87b09c8cb519a26b658eaa,26,56),(0x4b0fbd50dd6befd7c727d8,27,48),(0x7eb2366a8508b3e0ec18c,29,31),(0x1dfdccd31a6a3e032632a8,29,52),(0x8bb62e6a6df5b404c0034,30,31),(0xc7c11294bc5b2ec44944,31,32),(0x613199ecc63a3eedfe4f7a,31,39),(0x1843aaec6c2b4a3b0843e,31,44),(0x4c624b2527810430a5ab80,32,45),(0x3c6309d7af734a0e87bf1c,32,47),(0x5c34d0378431f7048039d8,33,55),(0x2ab55754a1c6cc883c08b8,33,57),(0x388c15e6214fae0de522b,38,49),(0x53556b797edde6c650c4d,38,52),(0xadd5105ef5a3ca68d723,38,55),(0x17ee38fe2c3be85befcfc,38,58),(0x14b2f76228c8b7620ec69,39,42),(0x1a1ad4bdfcbd549023dd3,40,43),(0x85362405d0e2bbdafa58a,40,48),(0xa5e6a22daef7497026be9,40,57),(0x180db3411c918fb9c1af,41,52),(0xf43c92037c848ba70e01,41,55),(0x9d08908b4aad4d2f2ced0,41,57),(0x484bfe0d74989ee4c9ede,42,52),(0xe7544932c177123152a60,42,55),(0x6e8829c8470e90f0b62cd,42,57),(0x7d36f05a13211d429943,43,43),(0xd61af467dd4162b6b2a27,43,44),(0x3b7426d2e4b307503f6b8,43,47),(0x56a928810ce8b46878413,43,54),(0x145a08ac461f32d3d9a687,43,56),(0x1e5c93fdbaae18b42cffbe,48,48),(0x7bf1651e5912d73a944346,50,50),(0x2c08ccde3dffeb67415729,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4474 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4474

namespace W113Vega13.C08.N4478
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4478
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4478.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3c2b4a22879afd2e2a1f30,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x285ba7b313390e21c42ff2,0x1002100111100,[.raw 2 0x1fdf55f 30 0x7d3c4b37323619357d343233072b022628180a160a111e0e02c519013002]⟩,⟨2,0x5c6eac891ba0730daa0a5e,0x1200100111100,[.raw 2 0x1fdf55f 12 0x13801370135022408013002]⟩,⟨2,0x74f0a474a40cec88aa4bc4,0x1001200111000,[.raw 2 0x1f7f57f 27 0x13c02193b0b2b012a03c2240a1f641e6e1b0a105a0e0a0d048d15]⟩,⟨2,0x2c90f1e843bfe28c531e8e,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13c020130020204]⟩,⟨2,0x601759266d334e4e5a8992,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x43f298b0f68882fe798300,0x1101001210001,[.raw 2 0x177ddfd 33 0x2933c1938193302ac2f02ac2d0c2b062a012807b6230a1201b40e058a17012702]⟩,⟨2,0xce918d49e42fb2a4e3790,0x1101201010001,[.raw 2 0x177ddfd 24 0x5f3c322f5f2d022b6424021d021802123c0e019613012702]⟩,⟨2,0x4c9b22fcaa201a8234f79c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x34fd91c19b1e8af64d132a,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x13de044baae37398b9efd4,0x210100101100,[.raw 2 0x3ddf75f 8 0x137020138020704]⟩,⟨2,0x3fcb777a0f688dbe6ae4a4,0x110100201100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x2c7a203436e5738584804,0x1201011010011,[.raw 2 0x1f75df5 8 0x138020704013702]⟩,⟨2,0x2d372a18d2067ea8e1384e,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013702]⟩,⟨2,0x9b9b76662d11049f3f8b8,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13c02492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x19f037a182ece909f3e59a,0x110211000111,[.raw 2 0x35f5fd5 27 0x193b0b2b012a03c2240a1f641e6e1b0a105a0e0a0d048d15013c02]⟩,⟨2,0x26da4c9aebbdeb7a114de,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204013c02]⟩,⟨2,0x3b8c2671893ce3d17d4d00,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4478.length) := [(0x2c172fd15569fad2a3a859c,3,13),(0x8f2fadde47545046eb924,3,40),(0x8c593fbf3aed3627e50b4,3,41),(0x8e70d6c86135639e9c3c,13,43),(0x1df83c1aae0f3d8b2986d0,14,14),(0x2b95aa707b7298e5bf83254,14,35),(0x48e908c01b84d36572a4a6,14,46),(0x576f5534ed03f8b51d20a0,14,48),(0x83a05e50da7cd0e1eb56e,14,58),(0x17e90e266ee9a173ad1de,15,43),(0xd81f3798457fff5931d23e,15,55),(0x14eb3db783b4ed291b3a60,16,43),(0x3124e64047c57ee414c304,16,55),(0x25d6e570537f6496fefb62,16,59),(0xb7b59d04cb460600ff920,17,43),(0x675e5c296befe84ead61a4,18,35),(0x12f56d0d2b527530e4c272,18,43),(0xa43891601c3ec7f8a5c5d2,19,52),(0x4118408dd33b8b916a5416,20,52),(0x1a298b98b0b2785f2fad328,20,60),(0x56c0225a427dc57be9626,21,46),(0xad19567c44a4a96c6a340a,21,54),(0x55baac61221d5b647ba38c,22,50),(0xb971fa43822dfba45970ea,22,59),(0x7b8a1df3b9c8d690b3fc8,24,36),(0x44d78c7963e2665499195c,25,25),(0x85b8bc2f707f4883f9d040,25,26),(0x97140f304f4facd7da3474,25,31),(0x511bfaada90ca144103dd4,25,44),(0x252b690854816cd921db5c,26,36),(0x92ba2b90ddfbad961b6fb2,26,59),(0x50b6a7b21a00454f66a2e,27,43),(0x47349e35056e09cec0417c,27,55),(0x17085cb3bf2003318041bcc,28,59),(0x1627415c81c0d83dc23a1a,29,43),(0x28c9f9450981f6d9b01c506,29,48),(0x119e316b9a402b1db3179bc,30,31),(0x3cd6f0b24c696da0e00338,30,36),(0x8f8a4d1bc7133cfb4f8c20,30,45),(0x2494e563320299387d96fe8,30,55),(0x6e43c234645568f4f5cb0,31,43),(0x546e508dfb61edaf8e31d6,31,48),(0x1d22ebde79acbf02fa97bd4,32,56),(0x1ac6ec71c8d7eb64503c84,33,52),(0x8cd96bd2e7c2a86a9f86e,33,56),(0x1c43b3d810348ad41976fe,33,60),(0x2c771385dee6f79736725c,35,40),(0x1a66167ef288417b8fc62a,35,41),(0x9978a170b806abf6c25ee,35,42),(0x11aa07a8d1cd4d3ec0aa3,38,58),(0x1c641cc6c02b62ca9afe03,38,60),(0xceb867a79aa40e2faabf5,39,42),(0x43b6b1eb10e2f09af30cad,39,57),(0x1e588a49ccb60dcd02058,40,43),(0x7ee9662afedb390d18a55,40,59),(0xf24d77b6073aa85900553,42,53),(0x9d71c05b1c7aca4b23a5,43,44),(0xed73a4f30f849944ca583,43,45),(0x1111f5a32f1f2032beb435,43,50),(0xf6107d65e1c18483afbe1,43,54),(0x9d6d344fd58ce319f16812,45,45),(0x65a908c0de959048df947,45,58),(0x12041a433ef71d07440edf0,47,47),(0x285adca8c1a0bc45931036f,47,54),(0x7e6956c1393b572929a384,47,56),(0x324236b83fd236c6c23059,48,48),(0xc758624b3b7c8ebaab2880,48,58),(0x523e6a284b5f9c5b4b369a,49,54),(0x238016a73fdb810a01c2309,50,50),(0xbe0f153f032df93892b7ae,54,55),(0x92e852266f306f1509c528,54,60),(0xf51f54b6ad6e3aa8feb33d,56,56),(0x267b81346beb7911223204,58,58),(0x94ad8e8e8bd9898b60831,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4478 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4478

namespace W113Vega13.C08.N4480
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4480
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4480.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x7f5d773,0x1200100111100,[.raw 2 0x1fdf55f 31 0x503d323c0a3b14370a360a341e331432012b041a08180e110210731b013002]⟩,⟨2,0x95b1459,0x1001100111200,[.raw 2 0x1f5f57f 8 0x133020304013c02]⟩,⟨2,0xd9db57b,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x74c44db,0x1101201010001,[.raw 2 0x177ddfd 10 0x1380131012d06012702]⟩,⟨2,0xd2ef99,0x2010110101100,[.raw 2 0x3dd775f 6 0x13102013802]⟩,⟨2,0x32a2bb,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x78589c3,0x110100201100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x329edeb,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013902]⟩,⟨2,0x3a851e,0x110011000211,[.raw 2 0x35f5ff5 8 0x13c020133020304]⟩,⟨2,0x6e09783,0x210011000111,[.raw 2 0x3df5fd5 10 0x13c02013d0139012e06]⟩,⟨2,0x28fbd3c,0x210011001111,[.raw 2 0x3df5f55 12 0x13c020304013d0133013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4480.length) := [(0x77dfe,0,0),(0xefbd4,0,1),(0xefb26,0,2),(0xefadf,0,3),(0xefb83,0,4),(0xefb35,0,5),(0xefb19,0,6),(0xefb43,0,7),(0xefacf,0,8),(0xefbb1,0,9),(0xefa66,0,10),(0xefb39,0,11),(0xefb50,0,12),(0x77d74,1,1),(0xefb1e,1,2),(0xefb20,1,3),(0xefbb9,1,4),(0xefb8f,1,5),(0xefb25,1,6),(0xefbed,1,7),(0xefb1b,1,8),(0xefae5,1,9),(0xef9c0,1,10),(0xefb61,1,11),(0xef9ba,1,12),(0x77da2,2,2),(0xefb5d,2,3),(0xefb39,2,4),(0xefb03,2,5),(0xefb41,2,6),(0xefac7,2,7),(0xefb57,2,8),(0xefb27,2,9),(0xefc50,2,10),(0xefb23,2,11),(0xefbdc,2,12),(0x77db8,3,3),(0xefb04,3,4),(0xefb68,3,5),(0xefb6e,3,6),(0xefb54,3,7),(0xefb66,3,8),(0xefb3e,3,9),(0xefb71,3,10),(0xefb62,3,11),(0xefb40,3,12),(0x3c09b9aa,3,13),(0x16986f2d,3,14),(0x217e1491,3,23),(0xe72a049,3,25),(0xdcd4fc9,3,27),(0xbd1b470,3,31),(0xb035b66,3,33),(0xa20f6,3,38),(0x2c91f82b,3,45),(0x221a414b,3,48),(0x6a027c4e,3,58),(0x77da1,4,4),(0xefb06,4,5),(0xefb08,4,6),(0xefab0,4,7),(0xefae2,4,8),(0xefc2a,4,9),(0xefbbd,4,10),(0xefb04,4,11),(0xefcb7,4,12),(0x77dcb,5,5),(0xefc29,5,6),(0xefbc8,5,7),(0xefbf3,5,8),(0xefa63,5,9),(0xefa3d,5,10),(0xefbc6,5,11),(0xefa01,5,12),(0x77dcd,6,6),(0xefcbc,6,7),(0xefb97,6,8),(0xefaea,6,9),(0xef8bb,6,10),(0xefbd6,6,11),(0xef8f9,6,12),(0x26c24fab,6,35),(0x145024c6,6,39),(0x76a8011c,6,55),(0x2548da75,6,58),(0x77e3e,7,7),(0xefc66,7,8),(0xef9ce,7,9),(0xef8f9,7,10),(0xefc50,7,11),(0xef8a3,7,12),(0x77db5,8,8),(0xefb21,8,9),(0xef9a1,8,10),(0xefbce,8,11),(0xef9c5,8,12),(0x77da8,9,9),(0xefd97,9,10),(0xefa7a,9,11),(0xefceb,9,12),(0x7802c,10,10),(0xef99d,10,11),(0xf0002,10,12),(0x4e14c8,10,43),(0x77dec,11,11),(0xef96b,11,12),(0x77fcc,12,12),(0x23f3b2e,13,43),(0x6cf0810,13,52),(0x1f045dc,14,61),(0x51ea3b,15,43),(0x2638b3,16,43),(0x131a944,17,43),(0x829d6c,18,43),(0x15048f6,19,43),(0xfb11af6,20,59),(0xaf99875,21,52),(0x9a6609,22,43),(0x7ef35f8,22,52),(0x1acdd9f2,22,61),(0x113d4aa,23,35),(0x8dc8959,24,58),(0x1c07445,25,49),(0x333c218,25,58),(0x5ff9d5d,26,52),(0x28e823,28,43),(0x574e1b9,30,55),(0x235996,32,43),(0x9f572b,32,52),(0x829eb41,35,36),(0x2997a2c4,35,45),(0x25ea47e4,35,48),(0x446248e7,35,49),(0x2ac6936e,35,52),(0x67196dfc,36,55),(0x271362d6,36,58),(0xb4c501a,39,48),(0x2372a837,39,49),(0x203ced10,39,55),(0x11c9e0,40,43),(0x25d44cd,43,59),(0x2e3883,43,61),(0x10999f12,45,54),(0x246a0438,45,58),(0x28eb1292,46,61),(0x1b424044,47,54),(0x51365d1c,47,55),(0x375f859e,48,54),(0x2300fdb0,48,55),(0x2cdaa5a7,48,58),(0x3d79372f,48,59),(0x30ffb04d,48,60),(0xee49c71,49,54),(0x1f164817,52,53),(0x172bb0e0,52,54),(0x33261972,52,56),(0x234f489f,52,58),(0x189c7a90,52,59),(0x21b1522e,53,59),(0x36e7a88e,53,61),(0x30c1aa01,54,55),(0x1303f7aa,54,61),(0x303292dc,55,55),(0x50382cc0,56,58),(0x3cde28c3,56,61),(0x35e791d2,57,58),(0x217d7f18,58,58),(0x65521769,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xaed6c,![5,15,-9,0,-8,8,25,19,17,-23,-39,16,-40]),(0x215821a,![1,3,-2,0,-1,0,4,1,3,-4,-2,2,-3]),(0x161de7,![12,28,-16,0,-8,-4,40,5,29,-39,-16,17,-30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4480 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4480

namespace W113Vega13.C08.N4481
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4481
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4481.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3b8e6,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,4934,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x138020137020704]⟩,⟨2,71652,0x1200100111100,[.raw 2 0x1fdf55f 12 0x13801370135022408013002]⟩,⟨2,47223,0x1001100111200,[.raw 2 0x1f5f57f 8 0x133020304013c02]⟩,⟨2,0x1aea9,0x2010110101100,[.raw 2 0x3dd775f 6 0x13102013802]⟩,⟨2,0x2845c,0x1101201010001,[.raw 2 0x177ddfd 10 0x1380131012d06012702]⟩,⟨2,27486,0x210100101100,[.raw 2 0x3ddf75f 8 0x137020138020704]⟩,⟨2,96131,0x110100201100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩,⟨2,82927,0x1001100110200,[.raw 2 0x1f5f5ff 8 0x13302013c020304]⟩,⟨2,1118,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x24787,0x110011000211,[.raw 2 0x35f5ff5 8 0x13c020133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4481.length) := [(743,0,0),(1531,0,1),(1676,0,2),(1621,0,3),(1374,0,4),(1386,0,5),(2052,0,6),(1552,0,7),(1874,0,8),(797,0,9),(1478,0,10),(1708,0,11),(1509,0,12),(944,1,1),(975,1,2),(1437,1,3),(1285,1,4),(1567,1,5),(1807,1,6),(1583,1,7),(2035,1,8),(1090,1,9),(1415,1,10),(1665,1,11),(1462,1,12),(1497,2,2),(1460,2,3),(1658,2,4),(492,2,5),(2380,2,6),(1384,2,7),(1030,2,8),(1197,2,9),(2130,2,10),(1110,2,11),(1725,2,12),(747,3,3),(1646,3,4),(1485,3,5),(1522,3,6),(1426,3,7),(1448,3,8),(1443,3,9),(1424,3,10),(1442,3,11),(1489,3,12),(0xaea44,3,13),(12278,3,15),(0x6ab94,3,21),(25977,3,30),(0x5fd69,3,31),(0xcd180,3,36),(0x46d13,3,37),(46118,3,40),(0x41d83,3,58),(0xd1300,3,60),(739,4,4),(1776,4,5),(1046,4,6),(1520,4,7),(1310,4,8),(1823,4,9),(1512,4,10),(1352,4,11),(1395,4,12),(685,5,5),(1360,5,6),(1094,5,7),(2112,5,8),(1983,5,9),(1558,5,10),(1740,5,11),(1377,5,12),(1458,6,6),(1510,6,7),(1072,6,8),(527,6,9),(1720,6,10),(1590,6,11),(1277,6,12),(0x30a850,6,55),(0x26f31d,6,56),(0x210ff8,6,61),(840,7,7),(2128,7,8),(1217,7,9),(1844,7,10),(1060,7,11),(1635,7,12),(867,8,8),(731,8,9),(994,8,10),(1118,8,11),(1291,8,12),(1155,9,9),(811,9,10),(2239,9,11),(2480,9,12),(396,10,10),(1784,10,11),(1683,10,12),(889,11,11),(1039,11,12),(12833,11,43),(340,12,12),(14301,12,43),(8290,13,43),(26623,14,43),(22138,15,43),(0x1cb73,16,59),(22731,17,43),(9821,18,43),(824,19,43),(0x21dfa,20,59),(81153,21,55),(45955,22,52),(87478,22,59),(22513,23,43),(90656,23,59),(0x45dc1,24,58),(83075,24,59),(2907,25,43),(61960,25,59),(6177,29,55),(0x50bbf,30,55),(4962,31,43),(0x317f3,31,55),(0x44e45,33,55),(0x161f2f,35,45),(78147,35,47),(0x69b64,35,57),(0x2685e,36,45),(0x272634,36,55),(0x326aa9,36,61),(26217,39,57),(16359,41,59),(1610,42,59),(94280,43,56),(0x5be57,44,47),(0x2deef,45,46),(0x3b6f5,45,54),(0x1c2e8,45,56),(0x739a4,45,58),(0xbd14a,47,54),(0x56bfb,47,61),(0x410c5,48,55),(0x273b0,48,56),(0xd610b,48,59),(0x1e8827,48,61),(92599,51,52),(0x2d670,52,52),(0x135896,52,53),(24564,52,54),(0xcdb51,52,56),(0x241b1,52,58),(48543,52,61),(0x19d81,53,58),(0x6f8e6,55,55),(0x44591,55,56),(0x459c9,55,60),(21567,56,56),(0x4d859,56,61),(0x1c7ba,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(232,![6,16,-4,0,-9,13,23,18,6,-25,-40,18,-36]),(34914,![1,1,3,0,-1,3,-4,2,-4,-4,-1,-1,4]),(104,![0,11,-18,0,-4,-1,-27,25,40,-8,4,-34,-7]),(52,![13,-2,40,0,-7,-25,29,10,1,-17,23,-25,-13]),(2244,![16,25,-18,0,-12,7,40,7,22,-37,-17,15,-30]),(633,![18,8,20,0,-16,-6,3,13,0,17,29,-40,-40]),(812,![4,6,10,0,-3,5,40,2,-22,-19,-12,23,-27]),(246,![0,0,7,0,-5,37,-28,6,-40,-5,-23,7,21])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4481 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4481

namespace W113Vega13.C08.N4483
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4483.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xafb95001f226f7e157be,0x200100111100,[.raw 2 0x3fdf55f 10 0x13c0202040130020c04]⟩,⟨2,0x74d476c36625d3f033b2,0x200101111100,[.raw 2 0x3fdd55f 12 0x13c0206020206013b020c04]⟩,⟨2,0x305070b0c25154c598f38,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x74dd4a74288002ae480c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x29d3b21b68d30beed074,0x1200100111100,[.raw 2 0x1fdf55f 15 0x13c01330132012f0202020b013002]⟩,⟨2,0x6deca6018b1ad551c732,0x200101111000,[.raw 2 0x3fdd57f 23 0x13c020604283b0f330f32022b0a140a110a101a0e5011]⟩,⟨2,0x24b3acd5f30072208d078,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x300179361e3992e65544,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩,⟨2,0x283e0e590d4acdd6a284,0x1101001020011,[.raw 2 0x177dff5 11 0x13802012b192701261907]⟩,⟨2,0x58e34a46222ead33f570,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x8e33821e350c24ff2cc,0x1002100110100,[.raw 2 0x1fdf5df 8 0x133020130020304]⟩,⟨2,0x155f8c5d355646a281f38,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x13f89bc5bc78b64ef92ac,0x100100211000,[.raw 2 0x37dfd7f 29 0x13c021934032a02290228032628210a1e281a0a1601a0150a0d03a917]⟩,⟨2,0x7f2216d9cba2ba5e65ae,0x100101211000,[.raw 2 0x37ddd7f 35 0x13c02060402c53b01963602c5330d2b0c2a06293c1a01fa1602c01546103c0f0b9117]⟩,⟨2,0x57d2e7943bf03b00aeac,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x5a9357859a5db077d79c,0x2010110101100,[.raw 2 0x3dd775f 6 0x13102013802]⟩,⟨2,0x12f8a5865a4e3b0737380,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x1655131288e597ac8a0b4,0x1210011001111,[.raw 2 0x1df5f55 12 0x132020604013c0133013006]⟩,⟨2,0x2d11db8d81f5fae4b0be,0x110100201100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x2b5689ca76ef4b97a766,0x110101201100,[.raw 2 0x35ddf5f 34 0x1370206044b3c01963b4b384b33092b0429281a0196191e181e161e143c1004a619]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4483.length) := [(0xc93b46ec321f635d4d428,3,13),(0x11c65be4dae1424e5232c,3,38),(0xdea82c7e0b8460634e54,3,41),(0x12f59fde80c20fb92d248,6,40),(0x1b50e37f0785893692b6,6,41),(0x15964bceb1289028bc126,6,42),(0x32f8e5e8d240192e9a0c,13,47),(0x3d85dc994199473847674,13,56),(0x2a9c90db3f7b918ed95e,15,43),(0x13b755056019fafefd8c,16,43),(0x97a628fef6e257cf181d0,16,49),(0xa45ff038349c69aa1fc4,17,60),(0x88ffe7f270f9b62c7b6a,18,43),(0x36e09d9d28278cb96e3ec,19,52),(0x582b4e0e433d1386f4d22,19,60),(0xa8f759ce72909b0faa98,20,25),(0x6e3d2df6e151100f0574,20,43),(0x58eac4dfde7c2a82b84ee,20,52),(0xf72b31c285e56e958f30,21,25),(0x19f81edc1b0a384dbfa24,21,31),(0x7fb225e66f05db965288,21,58),(0x15f70a6db0588accb150,22,25),(0x2c8800f46cfa2b73c2880,23,53),(0x890903b351148a69c934,23,54),(0x45c73ffb683c1a38857c,24,25),(0x34c53b9cb49ad4d3fa18,24,43),(0xb37d3d85491b5f8f8bb4,24,47),(0x44646a3e3dfd0c8424384,24,49),(0x6934ec570fc06d77db286,24,52),(0x26d7f6e34ecae6f67fc90,24,60),(0x4ee588212fccbbfc813c,25,25),(0x12db85903eb6c7addc,25,38),(0xdf4cee474926980f324,25,58),(0xc09a82664cc39d5552fc,26,49),(0xe59b16ee9d9a1788e21e,26,60),(0x832d73621b4eb5a74860,27,58),(0xaea0da0e2167883fd16e,28,52),(0x2329b494707f161c659c,29,43),(0x21ec6278097dc1c1c8f76,29,52),(0x33d2b6df4a29c63bc9218,29,60),(0x27d53dfc12494529a9910,30,36),(0xa29ad3a4ec8ffa796c272,30,60),(0x437a29704a98cf7d3868,31,31),(0xec33d76339e0dd4b569c,31,39),(0xef4d269d340c409a279e,31,55),(0x666e220226e27f8decf18,32,36),(0xe5d07d6a15b0bdb244,32,43),(0x387c3404bb0de5a1349bc,32,52),(0x2104c50163dfa77f7368,32,59),(0x26726c94fae9f8a37d3c8,32,60),(0x10166ab6ae2c3400686e,33,43),(0x28648558f23aa9024282c,33,52),(0x3acd200de1f67dea1b87a,33,60),(0x5885bbd95bb2ba435e3b,38,60),(0x2bdeb2608a989d60b18,40,43),(0x3d92301ae41c69853e76,40,54),(0x70c9d380f9089d9dec8,41,43),(0x2146b8596516dbcf635b,41,52),(0x3f10682808d0a6c3e61e,42,52),(0x32b1bfc929fbbd99781,43,43),(0x8be03538687b490d9475,43,47),(0x4d661c3aa8c61c3ed45c,43,51),(0x6f183da799717ce75af6,47,47),(0x44474dab7705f17875916,47,50),(0x2cbee622bf2830fe49c72,47,53),(0x7d947ff88118084f9756,47,54),(0x308504ad21df80d2656f6,47,56),(0x486b83bf587caad5825b8,48,58),(0x3b4eab6fd2f6f76fc1bb2,49,50),(0x2bebd94aa6930830ccf1c,56,56),(0xa065cc959e5236b9e7920,58,58),(0x3a3742ffec351a83cc42,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4483 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4483

namespace W113Vega13.C08.N4485
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4485.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x9f303ae9550c37205e89bc,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x1fcf40c0f3080a102f3aa6,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩,⟨2,0x2825918d82e2199a974a6,0x1002100111100,[.raw 2 0x1fdf55f 17 0x193d193919361934012b0126320d013002]⟩,⟨2,0x3b73eb3ece4e521fe30f08,0x1200100111100,[.raw 2 0x1fdf55f 12 0x13801370135022408013002]⟩,⟨2,0x118414f3fb307f896c8d9d8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x1990ee07f4f17f6d73c5d6,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x2447bb55218ce2ec33cb9e,0x1000121111100,[.raw 2 0x1fdd55f 10 0x1350224020606013b02]⟩,⟨2,0x7044d5c491d5f270a13cd2,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x5e05a9c90efbce89f442ea,0x1201010010011,[.raw 2 0x1f77df5 14 0x13b013801350224080137020604]⟩,⟨2,0x5cd15d7d0ef20760e9c4e2,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13d02070401370206020106]⟩,⟨2,0x4893cf40d900a6b41774a8,0x1101001010012,[.raw 2 0x177ddf7 29 0x13802143d0a3a2339283723311930032b19271423161f061706155519]⟩,⟨2,0x7b873f0f7690d07197c6a0,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013902]⟩,⟨2,0x11d3587f47b45ad4594e1a,0x110101021110,[.raw 2 0x35ddf57 10 0x136020604013d020704]⟩,⟨2,0x125b594c88a3efb7ac297a,0x101201010011,[.raw 2 0x377ddf5 28 0x373b19383c363734732d012b3224021f0a1e18190213019117013102]⟩,⟨2,0x1ffd4f1b91ea1f334fc46e,0x1100100211100,[.raw 2 0x17dfd5f 18 0x13801370135022408013d01300127020608]⟩,⟨2,0x1ce308b9805b81d98c985e,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013702]⟩,⟨2,0x1361ec7a4cf6dc1488fd4a2,0x1001000210001,[.raw 2 0x1f7fdfd 22 0x13d02022901260a210a1f421e0a1a0a160a1101a511]⟩,⟨2,0x13f0be5e0bb3cc290b2356,0x1001001110002,[.raw 2 0x1f7d5ff 39 0x13d02060404a63b03a9397d3703a9367d322a2b022a049c1f501b321a6414641201fa100eba1b]⟩,⟨2,0x193fb66aeefb8868b128e0,0x1001000110002,[.raw 2 0x1f7f5ff 20 0x13d02022901260a214c1f0a1a0a160a1101a50f]⟩,⟨2,0x805842304c740e7599b5f6,0x121000010011,[.raw 2 0x377fdf5 15 0x13d013b0136012e02090131020604]⟩,⟨2,0x310c2fe1f21e0cf61346aa,0x110111021110,[.raw 2 0x35d5f57 10 0x1360207020606013d02]⟩,⟨2,0x35da357d5784bfe484dc62,0x1001020111100,[.raw 2 0x1f7f55f 8 0x135020130022404]⟩,⟨2,0x3ca217c1d73a12bdea64be,0x1110010001112,[.raw 2 0x15f7f57 12 0x13202013d012d0127020608]⟩,⟨2,0x43b575b09d601ce4afbe,0x110100201100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x5077933f35d80cab9e7066,0x112011000011,[.raw 2 0x35f5ff5 17 0x13002193d193919361934012b0126320d]⟩,⟨2,0x952cac9d03bb3bf072e0,0x112011001011,[.raw 2 0x35f5f75 8 0x130020304013302]⟩,⟨2,0x24416f309b6cf35efa61c0,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013802]⟩,⟨2,0x1a89e584725f4410149fa2,0x1001000211001,[.raw 2 0x1f7fd7d 21 0x13d020304053b05330a240220041e0219020e0a0f]⟩,⟨2,0x7b7e2230b150275ccf2ca,0x120101011110,[.raw 2 0x37ddd57 12 0x136020604013d0131013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4485.length) := [(0x246c68870bf5fe7aecabbc0,3,13),(0x7c9fa7970f25e6629810be,3,38),(0x423fa98f50dc6532f8c264,3,40),(0x72ddc48cabd283de13967c,3,41),(0x15c33433d4dbeebb98b0436,3,43),(0x40b886c7f26083fc8305a,6,42),(0xa2505aeb005398f3f4754,13,22),(0xc6ef9d2b36f94df45026c,14,14),(0x21b2ece6fbbbab91a06024,14,25),(0x9ab883843ce09cd1cb17c,14,31),(0x1063505772ab16a209bbe7c,15,47),(0x22e032c55b61506dc37ff4,16,32),(0x37c10140b595d2d2c8e486,16,47),(0xcc06fc1fbde44962937fa,16,49),(0x29abb0c7824cf1bb44bc14,18,25),(0x2a6b6c0c012af34769744f4,18,54),(0x1f66a9444796047fc9a520,18,58),(0xb68835a32a32d4148bba70,18,60),(0xdd3074191e8cce0584e7f6,19,52),(0x16ea8e34caaebd2a13805ba,20,49),(0xe42afe5b5ed6cbae6b73ee,20,52),(0x87a3a3f52bb4b5d59ef144,22,50),(0x1881193f0ac7a5dbac78a72,22,60),(0xdb67452e2112935b8e38ec,23,52),(0x1fc8ccf85a31a22e8113c8,24,24),(0x1b589bfa504a5a480f1b052,24,49),(0x23e1c2710db77afc0a7520e,24,57),(0x11af6ba457c7830711cec2,25,40),(0x99ea3753c5ba28653c0ace,25,45),(0xb00eecd21f9101b6eb13c4,25,56),(0x108e837ec60ab73d9898068,26,47),(0xdb93f18ae220f3c0754f10,26,56),(0x174e7bd1f34b97a62d8d330,26,61),(0xc229fa838603acae131e2,29,52),(0xe47d999039cd9499653116,29,58),(0x131e9a76b3b0d28d6ab9cd2,30,55),(0x26bbb2d3db781080fbfb768,32,36),(0x248a4e4e8870a29b448c94e,32,47),(0x17e93e8b6a7ae7355c4582,32,55),(0xd7eec3f39c752a9775f9ca,33,54),(0xd0fa01d22607d5bc65451e,33,61),(0xd782c2b652856c0e2e23,38,43),(0x48a0cfb656553d0a7f57e,38,52),(0x2a40505e2e48e33aa077a5,38,61),(0x24d2dbf92e10e2dc23f59,40,60),(0x77cba138f1d44422700d,41,52),(0x5f8375c5c8ab6aed977ebf,41,61),(0x94422741c336ef31e386c,42,54),(0xb2a6abf908acaec4906033,43,45),(0x8006b43ab48dd4d033d7,43,47),(0xdfdef55bff705e5cf53c20,43,49),(0x1ba892b056e82748b5fad5,43,50),(0x15703459b2a66ae229e44f,43,54),(0x64dc85d28f8942fc52129,43,55),(0xa49821913e9097ac4e2701,43,56),(0x4054e91ad7d9fd1ef11786,43,57),(0x9ae133ce6ab3fb05caf0d7,43,61),(0x2ba623aafc4739466459345,45,58),(0x180aab4a968143a5801af4c,47,51),(0xcfcbb4fe2663a84fad253e,48,48),(0x250519bc5ce92b08f54771f,50,50),(0x4cef83158635821e3c8887,52,52),(0x85e2441d843d3cbecf8e39,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4485 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4485

namespace W113Vega13.C08.N4489
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4489
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4489.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3dc2541b40bac6e42cdf7e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13f020204013002]⟩,⟨2,0xd45a2281ac1e2a945e1396,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x4666bbec71be5b9549a2b1a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0xa6c6aa54fe8ee74158c5fa,0x200101111100,[.raw 2 0x3fdd55f 12 0x140020204013b0138013106]⟩,⟨2,0x93f9a1f24c2e1406440cc6,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x14ef713619f09b599a36354,0x1101001020011,[.raw 2 0x177dff5 11 0x13802012b192701261907]⟩,⟨2,0x2917f1c470416e2b7a18a80,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x4ce5c49b131976fe794530,0x101201010001,[.raw 2 0x377ddfd 10 0x12d0201380131012706]⟩,⟨2,0x2af025727572b298993c8be,0x1101201010001,[.raw 2 0x177ddfd 10 0x1380131012d06012702]⟩,⟨2,0x110210cab78087230394632,0x110101020011,[.raw 2 0x35ddff5 31 0x323e193b193a19381936012b012a01c8240a20141d0a190a0e019619013502]⟩,⟨2,0x18e11f783b98381685217f8,0x1001010121100,[.raw 2 0x1f7775f 31 0x13502323e193b193a19381936012b012a01c8240a20141d0a190a0e019619]⟩,⟨2,0x92998861368ef0adcae3f0,0x100102111000,[.raw 2 0x37df57f 6 0x14002013c02]⟩,⟨2,0x1c938c6d8c85cc2a3f7322,0x2100100111000,[.raw 2 0x37df57f 6 0x13f02013c02]⟩,⟨2,0x3efd45e2d45c6e24090858,0x1101001210001,[.raw 2 0x177ddfd 12 0x1380131012d022308012702]⟩,⟨2,0x1670a587c5ca511cc82656e,0x100101211000,[.raw 2 0x37ddd7f 33 0x1400202c53b01963602c5330d2b0c2a06293c1a01fa1602c01546103c0f0b9117]⟩,⟨2,0x714e8c01a517b6c19069ba,0x110001012011,[.raw 2 0x35fddf5 6 0x13e02013902]⟩,⟨2,0x2a39c1a448e5cf38b6de416,0x1210010001111,[.raw 2 0x1df7f55 10 0x1320201400133013006]⟩,⟨2,0x1fbaf2694ca05038eb45e88,0x100201111000,[.raw 2 0x37fd57f 31 0x14002553c413b0f390f380f360f34233314321e312d2d022b78241a14781b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4489.length) := [(0x3a72cf7c229dd9e8ac4c86,13,43),(0x48e32824a37c66208067cd8,13,62),(0x349283b8526c7ccd18fa914,13,63),(0x8446ad94f06c2975c92a2a6,14,60),(0xab03d777a102c8a1222f5c,15,36),(0x140b963321b8bb4c0d5cf8,15,43),(0x1f9af48374bd314fbb4105a,15,49),(0xb10fb18cc576600c923ca2,15,62),(0xc65ebb851d56570ff8071d2,16,49),(0x7217f9476bf7f5c6a98824,17,43),(0x380a23e080f7e0252b628a,17,62),(0x417323eb224ae63e4c3254,19,43),(0x1ea6ca279142c22460afbe6,19,52),(0x5a1ff6d9e2cbbcf329fa37a,19,62),(0x817b30337d5352f166fb28,20,43),(0x5fc8ff586758c637f67bb26,20,52),(0x585b86d80b0c1cf5405d6c,21,31),(0x2cebe800b972ff15eaf800c,21,59),(0x1d03a69b81c58022c09bbd8,22,25),(0x8602db66779c184d018828,23,24),(0x20101bdf36138f5dc1f708,23,25),(0x2b9c0724f7d55bbfdd9c86,23,43),(0xee05d86ef6094844e99cb6,23,51),(0x4868aea85cdf909386cbb26,23,53),(0x83e480e3062c8d8249d612a,24,47),(0x481ff0aabc7b6945d1a8fa,24,49),(0x924e70fcba2054037b5b8,25,42),(0x1bbcd8afc210338b03a2b3a,25,59),(0x7575a6e60567b7a11eed81c,26,36),(0x17ab36db0a8df2f99c6190e,26,63),(0x117c66f5fb9caa5853894d0,27,58),(0x283691f04ac7371ec022a5c,27,64),(0x921438688b663d7a6eeea2,28,52),(0x430e6637903952ac74507e,28,59),(0x34528911a9ae8fbb759eacc,29,52),(0x21c42f3bac52a9cc7c287d4,29,55),(0x6d6a91f3811f0fa11cf49a,29,59),(0x4d84d976debdb5c0cf15608,29,64),(0x44f498051760b3c45c12e44,30,36),(0x6f90d2472135030e9229ea0,30,64),(0xbc75b64c1cc6e8a6ab8dba,31,55),(0x429d10309b75cf8597c9978,32,36),(0x684c0f2926aff74bc36ed60,32,64),(0x32ac9c3ea20988430982de,33,43),(0x36956632481b2bffefa6922,33,64),(0x3f85cfb621d2e31d22abd8,36,42),(0x3fa67c49c3283cc6729774,38,52),(0x1ce504def2871d28d9ea2a8,38,57),(0xba92178e4eceb20914b745,38,62),(0x55e72461c6081ee2ffd8c01,39,55),(0x139443c42018e19091478e,40,43),(0x4fde0ac2414ce20add9864,40,56),(0x20584c05e1b253519c961,40,59),(0x4a15c39396b1572875e2a1,40,60),(0x79f2b6fdd1454544b67eea,40,62),(0x2ee1aed55927f912f5180,41,43),(0x8f6bc12aa997a2f1811129,41,52),(0xa83991ce8c2e9db8c21d4,41,59),(0x10b503dce95c817347195,42,43),(0xa1c07e653ce6fa820e7e00,42,64),(0x6b55e6380a16629c54e09e,43,49),(0x13fc3e4428d32f9933a5a20,43,51),(0x66ce3a1f08a863d5ee19e8,43,63),(0x36afeadb966d6370df34b98,45,58),(0x14ca5e9d1933dd581d13a95,50,63),(0x145bb0b54f8e2d6c1db8fd6b,51,52),(0x1dfcdada96465fb4d8e3537,54,63),(0x3b26a2b708beffcc537557e,54,64),(0x810363146a217fd313f387f,56,56),(0x1ed33b43d7fe084c6b56c78,57,58),(0xe01b833767dd2f2cdc78328,58,58),(0x890a1e233666f20cf967ad3,58,59),(0x2de9e26a26161cf228d7be0,62,63),(0x359a3dffb88067e5dd48b45,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4489 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4489

namespace W113Vega13.C08.N4492
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4492
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4492.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xe7e93285787b17fb643a1e62,0x110011000211,[.raw 2 0x35f5ff5 10 0x14202013e0139013306]⟩,⟨2,0x591c4b46659e0a27a51bec66,0x1200100111100,[.raw 2 0x1fdf55f 13 0x14101330132012f0209013002]⟩,⟨2,0x1f6f30a045f289e2e7a0ab86,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1420140013f06012c02]⟩,⟨2,0x5e8d65b28a970db9225fa906,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13e0139013306013002]⟩,⟨2,0x1016fc55127c4d066ede2eb06,0x210011000111,[.raw 2 0x3df5fd5 25 0x14202143f053e0a3b053a0a390538021d0218021604111915]⟩,⟨2,0x5fc6edbee61ffbcdbd3f9cf0,0x200100111100,[.raw 2 0x3fdf55f 10 0x1410201380131013006]⟩,⟨2,0x2ec80d28c157a09bd0a68b76,0x1000121111100,[.raw 2 0x1fdd55f 10 0x1350224020606013b02]⟩,⟨2,0xcc3702e8b7032ce9d2ca5b88,0x100100111200,[.raw 2 0x37df57f 6 0x14102013c02]⟩,⟨2,0xadb717975abb4e36d7cf900,0x100101111200,[.raw 2 0x37dd57f 8 0x141020604014002]⟩,⟨2,0x34a3fbce60d25595c4286d4e,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02014002]⟩,⟨2,0x1300fee806751f48e42f14892,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x2bcbfa80cef523ecf4bd574,0x101201010011,[.raw 2 0x377ddf5 25 0x5410a3b05380a360a34142d0a24021f021d06191e15013102]⟩,⟨2,0x92efec521e2168ad49e36006,0x101201010001,[.raw 2 0x377ddfd 25 0x12d020540053e053605340f3105270a240419021404101e15]⟩,⟨2,0x50fc6a7aa22d8b33991d804e,0x110101020011,[.raw 2 0x35ddff5 29 0x32424b3e323a32381936022b012a012901fa24281d0a1001fa17013502]⟩,⟨2,0x452610559131c4184e674daa,0x1012010000111,[.raw 2 0x1df7fd5 6 0x14002012c02]⟩,⟨2,0x35c2fb7281f85f31a18adfc8,0x1201000110001,[.raw 2 0x1f7f5fd 12 0x140013f012d022308013d02]⟩,⟨2,0x2ab72c24b8594e10b2add842,0x1101000210001,[.raw 2 0x177fdfd 14 0x140013f012d0223080127020604]⟩,⟨2,0x2355481ebc03aec9eb22dd34,0x1101001210001,[.raw 2 0x177ddfd 12 0x1380131012d022308012702]⟩,⟨2,0x3751a2d200a1dafde190559c,0x1001010121100,[.raw 2 0x1f7775f 29 0x1350232424b3e323a32381936022b012a012901fa24281d0a1001fa17]⟩,⟨2,0x497d282e19fbc0affae077dc,0x110001021011,[.raw 2 0x35fdf75 23 0x13e027d42193b0196330429012632240a196418029311]⟩,⟨2,0x3544fdce6ddeb96d1e746918,0x10110201110,[.raw 2 0x3dd7f57 12 0x1270201380131012d022308]⟩,⟨2,0x6b442f7e553448f709a50e6c,0x210001011011,[.raw 2 0x3dfdd75 14 0x13e020142013f0139013301300a]⟩,⟨2,0x658e388574f6b5035463694,0x1010010101112,[.raw 2 0x1df7757 31 0x54205400a3e0a3b143414321e31012b05271424282304190416321b012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4492.length) := [(0x1ce5f5f1264e8ed636090ce0,13,43),(0x197c8d245a858be08684e044,14,43),(0x60644fcbfb3f90062e2bc39a,14,59),(0x10a17b011a34272755901b6e2,14,64),(0xeac775e21b091132b5232d1e,15,63),(0x29515f88b8a621fea2ac629b8,16,49),(0x1745f1f40778e31f51b3f868,17,43),(0x2e89159f6110880f89437a278,17,63),(0x274a5865cbca8cb15f3015c,18,43),(0x759a6e1fa185211570e96d24,18,58),(0x2c351dcd6fdef7405176de18,19,52),(0x196a2dae8a4522f001e77758,19,55),(0x70551172fd6566dcff431314,20,49),(0x2bd8ad3e14583ea7f8778c0c,22,25),(0x790ac58d5ee1a01c5f574fbc,22,49),(0x1672eb19ddb538684739ea7e4,22,64),(0x1e14d66d3274174205d13e60,23,25),(0x14876c0ce9645ac71398ff804,23,58),(0xd802d8419a849427ac73ac4a,23,59),(0x1ae744ebaf0a25b0ad831b60,24,24),(0x22b026e4a8bb8e48f99415f0,24,43),(0x14c2b1e6c93860c5c1e2f1400,24,49),(0x1415ec69821d6e0341c81497a,24,57),(0x3e641d2070433ee99cea32c,25,40),(0x14e69072fd8c54e70b5378b2,25,42),(0x2eb155411c15293a4e359cfa,25,43),(0xe81641db1ebce0309160961a,26,52),(0x1d424c6c194a78a8210d23e7c,26,63),(0x4b8b0abccf68013e7ff1921e,27,58),(0xc14d53c94dfdb81b7e2c10f4,28,52),(0xb3d67e8b4ccc250580473a8a,28,58),(0xbeeda9cb0b8a57e544ea91ae,29,45),(0x11f9344a67d0a54c5127216c0,29,52),(0x57ad687465762c1f1904d216,29,62),(0x10deeda0f5896f9587216bfe4,30,36),(0x7e441adfa6332b76195adda8,30,39),(0x213b0f2bbf5775ef3abc8c2e,31,43),(0x239a989c2158b7cc4e45dcf12,31,48),(0x1cde6f7512e040255f61a1952,31,66),(0x3ce6ddd27d7d549eb782230e,32,45),(0x53d52106b02c7f1eddd2f34,32,52),(0x1123584175429e9b82cb9e85a,33,55),(0x173e05626ea3ebb68e27d5e0e,33,62),(0x29c5b69f6f74f9491a0fc6814,33,63),(0x5fb489257a086ab5d74ab4be,36,42),(0x21dcc53e8995a1e900f3401a,38,45),(0x2104adf50c92b80d59ee9de2,38,52),(0x15a179445b0e7fd96e668802,38,57),(0x193126cb1c8eac16ebdd8769,38,59),(0x5dd11182e32432c1de12bb8,40,43),(0xf6c939efec1a70fa50fcce0,40,49),(0xce0f74375a3ed6b45b71b5c,40,59),(0x8a3d7b55a81bb149cdbee9a,40,61),(0x367a6d7302f20b86a3361a9e,40,62),(0x68f9f8fd7a02ba7254d9f92,40,64),(0x1ed1eb609b77d5cb0f003a93,41,52),(0x198f7d61599d2973b676dc8,41,55),(0x4ae693ebf06f06dc9ace0be7,41,62),(0xdd122dfe6098a954220fec,42,43),(0x19f95fbb2f8fc78a4fbd7480,42,58),(0x1638c85eb2a78b2c187f1bde,42,59),(0xda1bfd2f5d6781430ba630d,42,62),(0x1be5d0580b789bb6e8eb774,43,45),(0x56687a5625fca97158eef69f,43,59),(0x5735941795c7938c094ce163,43,63),(0x350b6aa585433531bca8ab79,43,65),(0x164e5eb879f824dbbd63c28d,44,58),(0x3e9fa4083cd4ae591fa46a88,54,63),(0x89586535b54afae9f0f64184,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4492 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4492

namespace W113Vega13.C08.N4493
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4493
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4493.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0xcccc61d158095d1e2ba8230,0x100100111200,[.raw 2 0x37df57f 6 0x14102013c02]⟩,⟨2,0x1313bf405f4e6040db069686,0x200100111100,[.raw 2 0x3fdf55f 10 0x1410201380131013006]⟩,⟨2,0x75eb3f57016a3edd2d14cd8,0x1002100111000,[.raw 2 0x1fdf57f 8 0x142020130020204]⟩,⟨2,0x7fc0e1024961a2e6fa2672a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0xe204896c0c7690d794560c,0x1000121111100,[.raw 2 0x1fdd55f 10 0x1350224020606013b02]⟩,⟨2,0x111fd1e560d1653c145d1644,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x3c9ea537b57bf391f70fde6,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204014202]⟩,⟨2,0xdef8e1ef809865ca031eb4,0x1200100111000,[.raw 2 0x1fdf57f 8 0x13f020130020204]⟩,⟨2,0x654f4e5075d991e5fcfeee,0x112010000111,[.raw 2 0x35f7fd5 12 0x14101400130060142020604]⟩,⟨2,0xb973eba408ad484092a0e4a,0x110211000111,[.raw 2 0x35f5fd5 11 0x193d012b012a1907014202]⟩,⟨2,0x3ae2e726a5529bfb1fe2494,0x1001200110001,[.raw 2 0x1f7f5fd 11 0x1942012b012a1907013d02]⟩,⟨2,0x6658aa390f34e2c03dcd9da,0x1201000110001,[.raw 2 0x1f7f5fd 29 0xf42143f0a3b05390538143705330a2d012b1e2306190c0e2319013d02]⟩,⟨2,0x67f1fa3d0d6bc01eac6015e,0x100101111002,[.raw 2 0x37dd57f 31 0x5420a3f053e1e3705340f2f142d052c012b1e230e1f0a190417321b014002]⟩,⟨2,0xbc2a4bb0acce43a13c7e20,0x211010000011,[.raw 2 0x3d77ff5 31 0x13b022841053d193528340531502f022b32241020021904180210200e731b]⟩,⟨2,0x1a6085b76bad883e15b46fc,0x121010000011,[.raw 2 0x3777ff5 12 0x13b02013e01330131020608]⟩,⟨2,0x56a3730ab2c10c98858e2b8,0x110101020011,[.raw 2 0x35ddff5 31 0x323e193b193a19381936012b012a01c8240a20141d0a190a0e019619013502]⟩,⟨2,0x42bc54da44b8269c4e28b2c,0x1001010121100,[.raw 2 0x1f7775f 31 0x13502323e193b193a19381936012b012a01c8240a20141d0a190a0e019619]⟩,⟨2,0x6722f8ae3f18d2af9733c82,0x1101000210001,[.raw 2 0x177fdfd 31 0xf42143f0a3b05390538143705330a2d012b1e2306190c0e23190127020604]⟩,⟨2,0x43ea716a36bd549e640d890,0x100200111100,[.raw 2 0x37ff55f 12 0x141020142013c0130022408]⟩,⟨2,0x47fd7dc6622a98e68790476,0x1012010000111,[.raw 2 0x1df7fd5 6 0x14002012c02]⟩,⟨2,0x27c3176c3f25f741305802a,0x121000010011,[.raw 2 0x377fdf5 12 0x13e013b0133060131020604]⟩,⟨2,0x6778e2343062c6c9ff99a56,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x14202193e442b252a01280cf223142005b21e1e1a02d40e0a0d0dbd15]⟩,⟨2,0x7dd50a6a769a59b49dc3026,0x110011200111,[.raw 2 0x35f5fd5 29 0x193e442b252a01280cf223142005b21e1e1a02d40e0a0d0dbd15014202]⟩,⟨2,0x578a075e129c0cb0b589e,0x1100200111000,[.raw 2 0x17ff57f 10 0x13f02013c012d012706]⟩,⟨2,0xe8421865ac4bb5e96321a4,0x101201010001,[.raw 2 0x377ddfd 25 0x12d020540053e053605340f3105270a240419021404101e15]⟩,⟨2,0xa57dd9a692eda6eb812ac28,0x1001010210011,[.raw 2 0x1f77df5 29 0x1964202ac3b0196330c2b072901821a01f0197810079d110137020604]⟩,⟨2,0x68c24048b22571ea939e4b4,0x110100201100,[.raw 2 0x35dff5f 26 0x13702012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x56fb15c0d6d1ebf04772f98,0x10110201110,[.raw 2 0x3dd7f57 33 0x127020293421938193302ac2f02ac2d0c2b062a012807b6230a1201b40e058a17]⟩,⟨2,0x6325f1c4459d0fe9728e8e,0x1011010200011,[.raw 2 0x1d77ff5 27 0xa420540053f053e0f3b053705310a240419061514150141020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4493.length) := [(0x31a1f41a81dfe6c688ac138,6,40),(0x1eb3c12e998c27bf1f59284,13,14),(0x190f655f3b8f563ca8cba3c,13,31),(0x12c6911909cd02e142c5dc0,13,43),(0x87339170f82f9c424ea3d60,13,62),(0x219f910f69ee58ac874f1fa0,14,14),(0x124773cf17874e60108f9d6,14,43),(0x256d8cd4d0e49f1e308fc8e2,14,59),(0x1ec05e9af1624c45a10477c,15,43),(0x244b71999dada0a940fa348,15,55),(0x4b4f10e781814c23b930ed0,16,16),(0x8697731f4023f6429015774,16,31),(0x84abbcfe9f6980b1cce4158,16,39),(0x290f89b2cba74a8b8bb25fe,16,43),(0x5e494595130779dd2628d9c,16,54),(0x286a8ec486acfa19a3b3b976,17,63),(0x53158c48668aaaa74fd6392,18,43),(0x8cb7bfc086c1fa1720ebdae,18,66),(0x63106ce6b0b7b6d56324080,19,52),(0x4a9c55fa1311dd81afee7e,19,65),(0x564f8615778d2d1fff22578,20,22),(0x8a0cfface31af2184155414,20,49),(0xc7afc12e539e9c2aa1cf8c,21,24),(0x5abb481ef803e4d1595a5a4,22,24),(0xccb154721e69c5807b9b3b4,22,25),(0x1505f180e142f283e5d7a1e2,22,49),(0x873e17f04436ae6cd15b934,23,25),(0x640bdbee6f10452f8ccf5b6,23,58),(0x671893906349e1cb67c90f8,24,25),(0x1121f505952438b46e330a8,24,43),(0x1a5510a6e5b21fe3acb4c1c,25,28),(0x101ede835190ea8a592b2,25,42),(0x5c3ab7687edf4dd5647840,26,43),(0xd2b1df262322e56b9bb8710,26,52),(0x56894869abba2285c0e96dc,26,63),(0xe2a2b9f41586d06f6b278,27,43),(0x2791178ed41c0691cf88228,29,47),(0xad6f07c788f9764425c3d4,30,30),(0x1164d43f1e422cc1472d04a0,30,31),(0x54f090af19af6b53c73d818,30,32),(0xfe5285760c8db8e824c5e0c,31,59),(0x58baad4ae546a4d9991d520,33,55),(0x303f75467755ec11f9944266,33,62),(0x260895fd6f8c1aedf4c0480,36,38),(0x6b1a57c3ea35417fbbfc3f9,38,55),(0x125fc0dbb7d20fcfa0f4c1e,38,63),(0x5b55cc2de719f74c6fa59ba,38,66),(0x3a6330ebcee15206198622d,39,42),(0x20ced1878cc72d6242e4e0,40,43),(0x2712dfd0be6a18aed3da87e,40,60),(0x4f46e35b7f7c015ad313321,40,61),(0xa6a7c2eee78d8cae295625,40,62),(0x3c7ee826181189ac1316c06,40,66),(0x26ddeae2a0766c4c72c131,41,43),(0x21457349a0191b8529bb309,41,52),(0x388380f9c152e7529a1184,41,55),(0x440d18f2999b1e429859445,41,62),(0x65744bb803de7154b84914,42,53),(0x20859208ccac0ce915d04bb,42,54),(0x23ea7b60cb5c50919cf24eb,42,58),(0x6b589820700b0241497a5,43,43),(0x6bac63ff5cbd051f7f851ae,43,59),(0x3c1e7198caa2da75ced002be,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4493 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4493

namespace W113Vega13.C08.N4494
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4494
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4494.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x32f76af08836711b852e8ec5e,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013702]⟩,⟨2,0x12e3c562989b1cf1090df41070,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x16d56149136e1d504245a2ff50,0x1001010210011,[.raw 2 0x1f77df5 31 0x1963f02ac3b0196330c2b072901821a01f0193c143c10079d130137020604]⟩,⟨2,0x2764366f136dbbb0123894c10,0x1001010121100,[.raw 2 0x1f7775f 28 0x135021941193e193b19381936012b012a0196241420141d0a197d17]⟩,⟨2,0x65d34a54b4bec3869370178f6,0x1001011210001,[.raw 2 0x1f75dfd 18 0x1410135012d022402230a01380137012706]⟩,⟨2,0x6b8ea16616af29f3e066a718a,0x1001020111100,[.raw 2 0x1f7f55f 8 0x135020130022404]⟩,⟨2,0x3002640bf9fd83db716a9991a,0x2100100111100,[.raw 2 0x37df55f 8 0x13f020204014102]⟩,⟨2,0xc6a1c8fdf5e331f10d4ba0a8,0x1002100111100,[.raw 2 0x1fdf55f 32 0x2d410540053f323e28385a3732343233022b021d3a1802160411019b1b013002]⟩,⟨2,0x16d01b856b783d8e75eba83750,0x120100111100,[.raw 2 0x37df55f 34 0x193f323b058a3702c53619330e2b0c290c2601aa2001821a0a140a0f08b319014102]⟩,⟨2,0x9392a6b96d9956a3da3674fd4,0x1001200110001,[.raw 2 0x1f7f5fd 39 0xbc34112f93f0a943b08e53a0bc33902de370bc33407b63301cc2b452a1e1464121dd819013d02]⟩,⟨2,0x1fa0ad2669be8eb47ddf72608,0x102100111100,[.raw 2 0x37df55f 31 0x143b143828370a361e350f340a33192d0a2c012b0a1e021a0618371b014102]⟩,⟨2,0x7bb6e4fa8302c8f698b493cc0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x132c468900749f8db7cdcca246,0x112011000011,[.raw 2 0x35f5ff5 32 0x130022d410540053f323e28385a3732343233022b021d3a1802160411019b1b]⟩,⟨2,0x2063ef507e8f188c5c9067706,0x1101001210001,[.raw 2 0x177ddfd 38 0x2934102933f323802c53302c52f04d82d0d2b012a02280eec2301821201fa0e0a9419012702]⟩,⟨2,0x121ba5437708683f47c0fd3c9e,0x110211001110,[.raw 2 0x35f5f57 39 0x13d020bc34112f93f0a943b08e53a0bc33902de370bc33407b63301cc2b452a1e1464121dd819]⟩,⟨2,0x3a0e3c0a1aafbb3457ddec3ce,0x110211000011,[.raw 2 0x35f5ff5 34 0x1300224042d410540053f323e28385a3732343233022b021d3a1802160411019b1b]⟩,⟨2,0x9cc9c3e705f2c40a0d8f1096c,0x110101020011,[.raw 2 0x35ddff5 28 0x1941193e193b19381936012b012a0196241420141d0a197d17013502]⟩,⟨2,0x23fed8f5d3f15544e9f206a4a,0x121010000011,[.raw 2 0x3777ff5 29 0x13b0219410a3e0f3c0a3605350f340f331e31142f012b102002193219]⟩,⟨2,0x16c17dbccd6c6ac06c1d7502,0x110201010011,[.raw 2 0x35fddf5 28 0x1941193e193b19381936012b012a0196241420141d0a197d17013902]⟩,⟨2,0x4762d2479c07ddbebe3eea19a,0x110100021110,[.raw 2 0x35dff57 14 0x1360201410135012d022402230a]⟩,⟨2,0x89076bdd782dcda4c8501af44,0x1012010000111,[.raw 2 0x1df7fd5 6 0x14002012c02]⟩,⟨2,0x6b0499600530a6b0e2b887064,0x1100200111000,[.raw 2 0x17ff57f 10 0x13f02013c012d012706]⟩,⟨2,0x1b7cf1146188c71d42932bc68,0x120001011011,[.raw 2 0x37fdd75 23 0x13e020f3b0a3a053914331e31052d021e0219060e2313]⟩,⟨2,0x26bf70b5696c0154c5c7e4ce,0x101201010001,[.raw 2 0x377ddfd 25 0x12d021941193619343731012b192702210c19021416106e15]⟩,⟨2,0x11801f8b9d1a9b629853c5fd4,0x102101010001,[.raw 2 0x37dddfd 27 0x12d0228410a3b0f37143623350f34053205273223081402104117]⟩,⟨2,0x6db0e4225778f382521c79c,0x1011011000012,[.raw 2 0x1d75ff7 29 0x14102323f4b394b3801af37322d0c2b022a141f321e281a141101e117]⟩,⟨2,0x89d211521bc8d9f9f638329d2,0x100101210001,[.raw 2 0x37dddfd 31 0x12d022402230628410a3b0f37143623350f34053205273223081402104117]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4494.length) := [(0x47c5156a9baca6bcfe402bb8e,13,59),(0x21a0cbcae20d3b61ce4ab9028c,13,62),(0x23694c57f58e1cdbce8d3aa58,14,14),(0x21614e1b961fde28760679b7e,14,43),(0xfff0ff267c825ecbaa93b9cb6,14,65),(0xb04b10d826a78ee39fb5740c,15,43),(0x18d6b4b0bf9969206ba97637c4,15,63),(0x1659310ba5b4fe54a06f7ceebc,16,54),(0x5bcb27164d0957b25b7b84486,17,43),(0x1180c0385cc4bb5b776abe7900,17,52),(0x1c1e4c23b021f2026d5de525fa,17,63),(0x2e6f2000dbc54c5a2670a1c06,18,43),(0x1c78b1f594723c679c290a5a6c,19,52),(0x1f0bb29441e55adcaf0c2390de,19,56),(0x187f1c487018ff6e98ba06b3b4,22,24),(0x3676006c6083a14d3f506704,22,26),(0x256dffab0a62e86a2bec5b714,22,43),(0x277ca2ee1c7917af12b8a96396,22,64),(0x12fffb8f42c7d7a37810005716,22,65),(0x13b2e3882709fd1e97187ff930,23,24),(0x6f388aefd5f2bd9ec31394d0e,23,58),(0x13cc94d72818b5f485ea657c8,24,25),(0x1a0b9b23f9444bda8bfa67484a,24,49),(0x8b15db39a869ea4e2b7dfa9e8,25,28),(0x3c7138621ede56f0ff083cc,25,38),(0x4241ea0c6a5a675a660cf227e,25,59),(0x2200220c7106c33e10abfeccc2,26,63),(0x315ca6323cf3858903c333cf4,28,52),(0x253f53a53df385295439836ce,29,43),(0xabe75eb3ba3cdfae00cf4996c,29,47),(0x18c7630d0a8e40b8c1adb750a6,29,56),(0x3e660d0acbab38607a114372c,30,30),(0x1da3540fdc34fb1fe64096d1c,30,31),(0x1ff443f7a575fe3709ff44841a,30,55),(0x1f98df10742cfcb05cb2858a4,31,31),(0x3fc9262fcfbfbebd6fbe7a40a2,31,59),(0x7ca7f06b46264487a27bad9f4,32,32),(0x1050a9f60ba496bb5ee916e932,33,55),(0x182a1b4479e8ef00a968ab74c0,33,62),(0x560a87594d84e82dbe7df0806,33,63),(0xa223c6af638bf8c7e781693ac,38,45),(0x52cc8fcbad91d5ba0b32778ee,38,52),(0xedb40ee0bd00059eb6fa57ad1,38,55),(0x6cd124d3774753617f8dd286e,38,63),(0x60370dd8ee8a46efd2ec8f3a3,38,65),(0x5a708f38722a38b2f5152717,40,43),(0x20d8b9d18c77c29c9f06ea000,40,52),(0x2bdd68abf45081d1a9cdf7b6b,40,62),(0x388afdb082c9ee676f63d45a3,40,65),(0x8197ea37456bbf8323ee37db1,41,55),(0x1615392706199e14d67cfe9f1,41,59),(0x1c51c566b9a71caad01f2272a,41,62),(0x477b00111c8426be05e9a60d9,41,65),(0x429201f5572c6c1b6369ef22,42,43),(0x31321114df515359b61c56999,42,52),(0x23fd34d7ac6df7944aef40a7f,42,54),(0x175b330b19f9b25669cdb0cd,42,59),(0x1278ffeaea506b91bf44ae0b3,42,61),(0x1d973e30f8ea0a400dfd4572,42,64),(0x292ff88f1dba34af60a880e2b,42,65),(0x4d2f3dc775e6d7bf840820bf,43,43),(0x173d9ce855235a5648989022,43,55),(0x69181e62637afb080912f4ec6,43,63),(0x15caf1d333eb9f8b051fdb5097,44,44),(0x38977b92ef76af7fc96661fd1b,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4494 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4494

namespace W113Vega13.C08.N4496
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4496.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xa378794f22a31b732633c34,0x1200100111100,[.raw 2 0x1fdf55f 12 0x13801370135022408013002]⟩,⟨2,0x7a039a3d67266d59bc698a,0x1000121111100,[.raw 2 0x1fdd55f 12 0x13f0135012f022408013b02]⟩,⟨2,0xf95adbacf2ca7e972709fa6,0x110011000211,[.raw 2 0x35f5ff5 8 0x140020133020304]⟩,⟨2,0x137b8ed7048521117505f764,0x210011000111,[.raw 2 0x3df5fd5 12 0x14002013b0133012f020308]⟩,⟨2,0xa9e6fd714f7703cd9967652,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x2b4b10c9fc486049192cc06,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩,⟨2,0xd5bff562188923bc8a218a,0x210110101100,[.raw 2 0x3dd775f 23 0x3240323b4b371931192f012b0128141e1e187d13013802]⟩,⟨2,0xa0e97470ecd7682782084f8,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x24d3464437b041bcdefcb92,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013802]⟩,⟨2,0x13187f7c40c71014ce88262,0x1101201010001,[.raw 2 0x177ddfd 10 0x1380131012d06012702]⟩,⟨2,0x57b168b8ced0702d8cbf4de,0x112011001011,[.raw 2 0x35f5f75 8 0x130020304013302]⟩,⟨2,0x623970aa1deefeeadb157c4,0x1100100111200,[.raw 2 0x17df57f 12 0x13801370135022408013f02]⟩,⟨2,0x599c46a0620f8c896c3b738,0x2010110101100,[.raw 2 0x3dd775f 6 0x13102013802]⟩,⟨2,0x684586d0c9f971c68f273ae,0x110101020011,[.raw 2 0x35ddff5 29 0x32404b3e323a32381936022b012a012901fa24281d0a1001fa17013502]⟩,⟨2,0x6625b526326aa556314f994,0x101201010001,[.raw 2 0x377ddfd 10 0x12d0201380131012706]⟩,⟨2,0x2162787efb7fec6c16acbe2,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x2c58214d984f75dc1653546,0x1101001210001,[.raw 2 0x177ddfd 12 0x1380131012d022308012702]⟩,⟨2,0x8cebeac56cafef851cee3a,0x120001011011,[.raw 2 0x37fdd75 33 0x13e02193f01963b643a323901af3301fa31032a022632240a190a18280e02f719]⟩,⟨2,0x27da444ed886e1844e4b85e,0x110001021011,[.raw 2 0x35fdf75 23 0x13e027d40193b0196330429012632240a196418029311]⟩,⟨2,0x1313161d8794e5c0f591b60,0x110100201100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x307d0c39588ee54c58c1e08,0x210001011011,[.raw 2 0x3dfdd75 14 0x13e020140013b01390133012f0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4496.length) := [(0x4acae4650cec3fc5122c8b6,13,62),(0x184e68e078d64749a0c3606,14,43),(0x1d6f0872a7a41d47ef3edb2,15,43),(0x53fb5edb68c48c650fbc9dc,15,55),(0x5351a25390f8ff264c4aa24,16,47),(0x2f6ec0fe4727f8df2051620,16,55),(0x17883c6aab29ad389c3278e4,17,55),(0x21d826bc583fdd8ca35074d6,17,56),(0xbad612e0b0044116d9d934,18,25),(0x667897fbceba6284b4e4ec,19,47),(0x133c2da6de60697851af9462,19,55),(0xc484d309e105f3e1265a70e,19,62),(0xc7206b5ebd46195349ec200,21,25),(0xb68d4f46410e9cbbebf2270,21,59),(0x2aac8a65e8e45b79da8b864,22,36),(0x43d6d40c511c8ee2da111c,22,47),(0x363fbe76cfab54b89c9082e,22,49),(0x2b845b7b785066e0328d586,23,58),(0xfafe19b3562f6c5f69ece74,23,59),(0x22f7c3bfce82f02d1100654,23,63),(0x384017c5ab50a0bd7df0302,24,43),(0x9fa49f1340bacaa2c0bbc18,24,55),(0x1dc39847a7eaf9ca83a0826e,24,57),(0x554bd8b5d694838877fd296,24,59),(0x22683762f2a1920293d8064,25,25),(0xe4fa2ade00180f13b3c8e34,25,31),(0x536de7e01c987150dbbb2c,25,40),(0x13e7be6a41e481fd5d932ca,25,42),(0x28e47140608d7b95b7dd8ea,25,43),(0x2b869ae7dc9a0a04ab0c08e,27,59),(0x9f21979bceb271784519ba,29,45),(0x4774568b95255d62faa56c8,29,58),(0x223323312bb5d6a0391bd858,29,63),(0x5be058bc1ae4619d9fc5f0,30,31),(0x2bd2b2e6951c16be9b03eda0,30,36),(0xd6a6d8c3886ea6f513df848,30,55),(0x9b41efbe6aafef3df1338,31,43),(0x2cedc16e2bffda045771a024,31,55),(0x37146668f4c7623d062a186e,31,59),(0x18c2494321b9ce38613f9d5a,31,63),(0x128970426dddc7cced56e91c,31,64),(0x410107df354b03c38c319aa,32,45),(0x1015fd8dcdd8599a3a4a7560,32,47),(0x479c251f9bd42d4b17a8962,33,55),(0x2c754a450d66ff9c2a669a84,33,62),(0x32dd082e4496157a021f3ee,36,40),(0x6f799c04bd8e2e56e5693bc,36,42),(0xf6db45eb812d3f1ed8e68a,38,52),(0x29dbc607e379404c13000b7,38,59),(0x4e2f55bfa0e9148e8f183,40,43),(0x2a4668fef4afe13baeafe9,40,49),(0x4d1530ef9c60e4a5b7f110,40,58),(0x8800a06825fb1aa31b239ed,40,62),(0x2ae62078c73ef7dd8046419,40,63),(0x33a84b5f9188ce8e1c7fdb3,41,52),(0x27e455a726740c2c64de4cd,41,55),(0xcc6d5c712578845ce79592,41,62),(0xcd00eb4b001218dc80f63,42,43),(0x903d18532054d7effb4b7f,42,55),(0x2dc29e662f7a05dd85fdac3,42,62),(0x5b319cfd053d90fa520e,43,43),(0x4a9a0e1303b1a26f17fbf75,43,45),(0xbb73160ecbb2da4b28df61d,43,47),(0xa1914624ce20d475baa3764,43,59),(0x1d625ce924ff9f9255e7560,43,64),(0x2f45f88d4601aed5eab706db,44,52),(0x5e3497bc10db621475efa551,45,58),(0x76ab42ed6ac30d6b2103d8be,49,49),(0x1496001b1afea014393384f3,56,56),(0x3e1b583715f0b5e734cf7266,57,58),(0x236b7ab8de2d14185db91ce1,59,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4496 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4496

namespace W113Vega13.C08.N4497
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4497
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4497.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x116035414647e38854e25582,0x1200100111100,[.raw 2 0x1fdf55f 12 0x13801370135022408013002]⟩,⟨2,0x187c4ae70722513d26736d3e,0x1001010111200,[.raw 2 0x1f7757f 12 0x13502013f01380137022408]⟩,⟨2,0x1b605231e8d3702bb5ca76fc,0x1100100111200,[.raw 2 0x17df57f 12 0x13801370135022408013f02]⟩,⟨2,0x18a8d121bdcd1c658699b050,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x1d21798504d4ea630feb1720,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0xbb31f712ce7593b99fa064,0x1100100211100,[.raw 2 0x17dfd5f 27 0x138013701350224080240033f013e043701310330022402190411]⟩,⟨2,0x4ae8c89a6114d040089d178,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x138020137020704]⟩,⟨2,0x6e00e77bcf1a05edbe79a,0x1102001010011,[.raw 2 0x17fddf5 27 0x13802143f0f3b0a3a053914370a31052c05270818021714032817]⟩,⟨2,0x6307e8dc6b5b8dcb9f9c460,0x1102100111000,[.raw 2 0x17df57f 26 0x6940643b05382d2f052c022b021228111610020f01a015013f02]⟩,⟨2,0x9b57312debfa69ea4b61c60,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xa20cf452a97a8a28a437de0,0x1101001010012,[.raw 2 0x177ddf7 34 0x13802783f413b3c3902ca37053401b9310c2b012a37273c1f32193a170a1603811b]⟩,⟨2,0x14f4636c75a2e4264a7c4fde,0x1001200110001,[.raw 2 0x1f7f5fd 11 0x1940012b012a1907013d02]⟩,⟨2,0x1264309fd5ea4035251c4020,0x1101001210001,[.raw 2 0x177ddfd 33 0x293401938193302ac2f02ac2d0c2b062a012807b6230a1201b40e058a17012702]⟩,⟨2,0x1e06a9530e713212d96a1c60,0x110211000111,[.raw 2 0x35f5fd5 11 0x193d012b012a1907014002]⟩,⟨2,0x72107a6e9d4659832df9d18,0x112011000011,[.raw 2 0x35f5ff5 29 0x1300219400a3c0f370a3605350f340a33012b081802160611020e4119]⟩,⟨2,0x9e92eeb213fad203b9079ac,0x112011001011,[.raw 2 0x35f5f75 8 0x130020304013302]⟩,⟨2,0x29a9e4d57cfd85cbb89fc7e,0x10110101102,[.raw 2 0x3dd775f 34 0x783f413b3c3902ca37053401b9310c2b012a37273c1f32193a170a1603811b013802]⟩,⟨2,0xfae35be0814275bee0274e0,0x110011200111,[.raw 2 0x35f5fd5 29 0x193e442b242a012901280cf223142005b21e1e1a02de0e0dbd15014002]⟩,⟨2,0x7226097082592f754a5fb22,0x112010000011,[.raw 2 0x35f7ff5 11 0x13b021934012b01261907]⟩,⟨2,0x1ceb711f6a47e09c44c678,0x110211001110,[.raw 2 0x35f5f57 11 0x13d021940012b012a1907]⟩,⟨2,0x28c9a62ce1a76d7a7fa00f4,0x110210000111,[.raw 2 0x35f7fd5 14 0x13b02240202060140013f012f06]⟩,⟨2,0xea53d28d865aea90387e6a2,0x110101020011,[.raw 2 0x35ddff5 31 0x323e193b193a19381936012b012a01c8240a20141d0a190a0e019619013502]⟩,⟨2,0xe29badbf0fab7b8252674ac,0x1001010210011,[.raw 2 0x1f77df5 31 0x1964002ac3b0196330c2b072901821a01f0197810079d11013f0137012f06]⟩,⟨2,0x1f5b3bd9773dc9afbb8fa3da,0x210100101100,[.raw 2 0x3ddf75f 32 0x1370201963d01af3b01e13801962f062b0126141f501946180a0f3c0e02f717]⟩,⟨2,0xb7e72fa913fdffa8a72151e,0x110100201100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x4258389542ffa91825e452a,0x11010200111,[.raw 2 0x3d77fd5 33 0x1fa3f02c53b4b3a02f7377d33082b032a7d271e1e6e1a46195015058a19012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4497.length) := [(0x4bc75f1cf869838b939ece4,13,43),(0xd64fd83535a67332399236c,13,50),(0x4ec98294482d684e2739dd66,13,62),(0xf549b1bd560753f4d1511f0,14,14),(0x435db69dd1d4e9ef8ee2a46,14,43),(0x5acb1f93e27c44f99144464,14,53),(0x6da05066a064afd38639e300,14,62),(0x15093e0d02445d8bea064090,15,50),(0x7fcc42abcf570174863aba8,15,55),(0x8f8b8ffbee9558c9f35e574,16,43),(0x2318746a2709303f7e424db0,16,49),(0x2072e81ff1adc6fe81c4938,16,50),(0x54376d106c1a5baccb14682,16,55),(0x1390cc3666cf96293576b70,17,32),(0x685c5f6d27cc2104980c38,17,51),(0x15e04066f859f8caa42c1f4e,17,64),(0x76a73cb7fdd1294e684a846,18,43),(0x1e518760a879eb4764312778,18,62),(0x12fce1ea25cfcb79aae7fa5c,19,52),(0x499da97d33377b8aa1c8a58,20,25),(0x4a0a421acad291ec73f46baa,20,49),(0x11a71ab160ceb8e30dfb1c30,20,52),(0x1ac8bd710bfa11ad52394e40,22,25),(0x37175226a4348762da1f18a0,22,49),(0x90341989a3146f76f06700c,22,56),(0x1b4f050593f2f3dd82a2040a,22,60),(0x3c8476d555e3997a81976e0,23,25),(0x2b79a55f93bda09d09ca6d8,23,43),(0x35c564f15087f4087165aa58,23,64),(0x5eca9e405bd8680e7673766,24,43),(0x3dab5aabb1c9cdadf2b4f90,25,29),(0x16ee07c650dd74d2730dfeb0,25,31),(0x27e3cf3ef8bb683c43111e48,25,52),(0x879bfc5d42e20ebb685391a,26,51),(0x358da612ac958da97c7e5c2c,26,52),(0xf35f88daa2856362302a6a0,26,64),(0x232dfd96656a69a140a65c48,27,63),(0x7d58fe45b7b50ed0144dd3a,28,56),(0xa4e0772ce61fa77fb0f58,29,43),(0x4c8589567fec86894ba8680c,30,31),(0x5b8a4b4a326d7b13e7d4d2a8,30,55),(0x697fa3a95e6ce56a00fcb88,31,32),(0x7c570baa468fe6ee703cd2,31,58),(0x6ebf5238a52ed116e25f3eec,31,59),(0x18c54015aba0f5d3913090fa,32,45),(0x7c4fb57237cdee100e707a1e,32,47),(0xfb359ae5e8a15f3bc646db4,32,55),(0xa9cfa3b5e815c3120e48a8,33,43),(0x369c9abc5f54c3f40b54bcb6,33,55),(0x3c908fdfd0b8e77207d55e0e,33,62),(0xf1786c6c86f63f936d0ad6,35,42),(0x421eb7ae2bf4a2db081f532,36,42),(0xffdeeb6f38a0dcaf328cc4,36,43),(0x691a67a5c068fe6084315c2,38,57),(0x14bc9160fc6f0092afd24378,38,64),(0x3ad0e52c1a107291900f18,40,43),(0x7339346eee1640f7ec544e2,40,62),(0xbb630c82a93d4b28a3daa33,40,63),(0x5c8becc977f37601b218b,41,43),(0x1e9fccbfe7a9d638b586ee8,41,52),(0x26b9867b57fb589113d65b5,41,55),(0x6391c3de3124ac4b5859e1,41,63),(0x7c37150275443cebe2b1ebf,42,63),(0x5f677fa76239ef3e258cd2,43,43),(0x1cefb50ad9b70ae2a8ffd00,43,64),(0x69358bb4ec4f2d3fc5558e29,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4497 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4497

namespace W113Vega13.C08.N4499
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4499
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4499.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x15f75508a4a9b2368527c,0x1200100111100,[.raw 2 0x1fdf55f 12 0x13801370135022408013002]⟩,⟨2,0x62f949835099c4aa12d4,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x10024095187799cb512c,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩,⟨2,0x5b7ffe3ff15f69a7929c,0x1002101111000,[.raw 2 0x1fdd57f 8 0x13f02013b020204]⟩,⟨2,0x56bb30854819fe2f9e00,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x8b8f8a3cea44788efb8c,0x1101001210001,[.raw 2 0x177ddfd 39 0x1963f01c83e193a02f73801af3701c82f01af2d0f2b032a072807b6231412780e06871b012702]⟩,⟨2,0x42ccadaf584d836d9db4,0x2010110101100,[.raw 2 0x3dd775f 6 0x13102013802]⟩,⟨2,0x3460e95ab42bb688f3dc,0x1001200110001,[.raw 2 0x1f7f5fd 33 0x693f373e733b0a3a0a3855372d341933082b012a5024101901aa0c019b1b013d02]⟩,⟨2,0xb7ddb38ab3e2d6b88db4,0x110210000111,[.raw 2 0x35f7fd5 33 0x643e643b193819374b36072b022a19270196241e1f141e0a101e0e01e11b013f02]⟩,⟨2,0x76d074b48b32443fe07c,0x112010000111,[.raw 2 0x35f7fd5 8 0x13b020204013f02]⟩,⟨2,0x62f876ce120a41545d8c,0x1001010210011,[.raw 2 0x1f77df5 27 0x1963b4b334b2f062b0129281a5a191e141e1002c5130137020604]⟩,⟨2,0x191b2e72ff4b8c0ae838,0x110101201100,[.raw 2 0x35ddf5f 27 0x13702060401963b4b334b2f062b0129281a5a191e141e1002c513]⟩,⟨2,0x4851e8fea99be6deabf4,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,0x6aa58004247454dfcde4,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4499.length) := [(0xc37ebd0d9a4e6e8abb28,3,20),(0xf40b770ae9223086b538,3,25),(0x5389aa7d29ffe53ad84c0,6,32),(0x8c548f7d2bcce010f9e6c,6,45),(0x4afe471210bd36ac1f74,6,54),(0x79a3cfb30fcd9a334a754,12,50),(0x2f9f44450cbb2ce07f78,13,43),(0x5158313d096195d2a27c,14,52),(0x5e3470d71dc77dc9abfc,15,52),(0xa1c38bfad737c185298,15,55),(0x3ef24811f9946e923ad30,16,35),(0x25a12092eea4d3bfed14,16,43),(0x10f41a9c936d62e11bb88,16,52),(0x2500b5503d6bbb978925c,17,55),(0x147d6c0d7dea7a8419c40,18,35),(0x211b5135f2d0e49e3824,18,43),(0xd10d7e7be8bd7ac532b8,20,35),(0x4b7d678212e25649c188,21,52),(0x25898917881fd175fdc8,21,56),(0xb8183f25c9d40235df0,22,43),(0x1e49a23f5105e74661aa8,22,49),(0xac5d3a8fdf0c92d19d34,22,56),(0x8a4fbc0b7acd128f7dd8,22,63),(0xe0e273a7f4567ddf028,25,43),(0x179505dff26694aa5290c,25,52),(0x4d57a4154a7788d42a8,25,55),(0xb4a346e6cccc80e1304,26,43),(0xd4ed5bec7cb6b88a890,28,43),(0x909bd0d5b310baa6bfc0,29,35),(0xd2c444af0e31d12ae08,29,43),(0x988848dff3ae4c7e33ac,29,59),(0xce1b135eb4934ecacd8,30,43),(0x7856c7185ef4edbe9980,30,52),(0x371f0859198a093ba3d0,32,52),(0x100e5da51d93478fcaf0,33,43),(0x2ea920fca1bef5bc0cb4,33,55),(0x16abc400ae67dab4989a0,33,59),(0x2d3db75c3af0cdf5e38d8,35,36),(0xe95e73b94de5f2826cc,35,42),(0x3ab59a9bd721d04ad4794,35,49),(0x99c4ae02364fd70224540,35,50),(0xbe43a8b7f8b510cc045e0,35,56),(0x51c0f3b3dc80b66054a28,35,62),(0x9bd268f1499cb7d6880a8,36,39),(0x117928d077cca79bd2e50,36,53),(0x6be7916f7ab2afe5d25e8,36,54),(0x869f722a8d0d1919d0e,38,55),(0x5f2aa82d29ededcb71275,39,59),(0x2475b38a93466921e,40,43),(0x21226033803af5feccf2,41,55),(0x46c0e80e0b4f3bce634e,43,47),(0x3b85c69be09685a7ed6d,43,59),(0x44a030ff255ead739b082,46,59),(0x1f46a9f75529f1f193512,47,47),(0x533a9799c8122b2767958,47,54),(0x14cb5203efe403a7f8c46,47,55),(0x9bfce11258aade636cd0,47,62),(0x39cbafd7e75c2bddf4f40,48,54),(0xbcff4f492ec0a7d13148,48,58),(0x2a300729304737d63362,48,59),(0xb40f58df254536bb651dc,48,61),(0x3c28cde870834cfcf5e1c,49,49),(0x23915beafa958e3b66fd0,49,53),(0x54fa5dfd3ddcfecac25c2,49,54),(0xa0dac4afc4611b93de52,49,63),(0x6bb6e0f5c05ffe6dfc78,50,50),(0x24f237be1eca81dd2fea4,50,54),(0x4118863b0c933b55ad584,50,56),(0x8ab62cbb426f338b78ac,51,52),(0x686b609c79659255d58ee,52,54),(0xecc281ef7839f62338ee,53,63),(0x4594284387e926372c308,54,55),(0x996b50970e7434e2881e,54,60),(0x275e4f3927026b90e1fea,56,56),(0x8ae675a174cc058a8d64,58,59),(0x1ea407424555e03b22e67,59,60),(0x16033ac8d1d29d666616f,59,63),(0x8ec7fde8d1b28bd17566a,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4499 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4499

namespace W113Vega13.C08.N4500
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4500
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4500.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3f83e,0x1200100111100,[.raw 2 0x1fdf55f 33 0x643f283850371436143528343c33283201a02f032b20180611061001d71b013002]⟩,⟨2,54979,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩,⟨2,0x2fb1a,0x1201001010011,[.raw 2 0x1f7ddf5 28 0x13802323f323b32394b371931192f032b01280226281e0a1801af17]⟩,⟨2,16550,0x2010110101100,[.raw 2 0x3dd775f 6 0x13102013802]⟩,⟨2,7527,0x1001100111200,[.raw 2 0x1f5f57f 10 0x133020304013f020604]⟩,⟨2,0x19296,0x1001101111002,[.raw 2 0x1f5d57f 11 0x1934012b01281907013f02]⟩,⟨2,17491,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x2ecce,0x110010000112,[.raw 2 0x35f7fd7 11 0x13f021934012b01281907]⟩,⟨2,38818,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013902]⟩,⟨2,848,0x110100201100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩,⟨2,92844,0x110101201100,[.raw 2 0x35ddf5f 27 0x13702060401963b4b334b2f062b0129281a5a191e141e1002c513]⟩,⟨2,20675,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4500.length) := [(859,0,0),(1762,0,1),(1432,0,2),(1323,0,3),(1225,0,4),(1290,0,5),(1239,0,6),(2069,0,7),(1482,0,8),(1405,0,9),(1225,0,10),(907,0,11),(1235,0,12),(977,1,1),(1626,1,2),(1336,1,3),(1053,1,4),(1234,1,5),(1181,1,6),(2059,1,7),(1380,1,8),(1443,1,9),(1119,1,10),(971,1,11),(1395,1,12),(707,2,2),(1448,2,3),(1437,2,4),(1060,2,5),(1417,2,6),(1549,2,7),(572,2,8),(2307,2,9),(1855,2,10),(1519,2,11),(1383,2,12),(731,3,3),(1445,3,4),(1590,3,5),(1366,3,6),(1397,3,7),(1588,3,8),(1260,3,9),(1356,3,10),(1440,3,11),(1553,3,12),(0xef940,3,13),(0x14714b,3,23),(0x713d9,3,24),(0xacfd7,3,25),(0x2ebf89,3,36),(99137,3,43),(0x8babb,3,45),(0x128eef,3,47),(0x129741,3,49),(0x44a24,3,56),(0x271ea9,3,58),(0x2a45c2,3,59),(886,4,4),(1653,4,5),(1364,4,6),(850,4,7),(1327,4,8),(1416,4,9),(1536,4,10),(1690,4,11),(1634,4,12),(531,5,5),(2281,5,6),(903,5,7),(1282,5,8),(1903,5,9),(2157,5,10),(2105,5,11),(921,5,12),(237,6,6),(2394,6,7),(2440,6,8),(213,6,9),(494,6,10),(478,6,11),(1948,6,12),(0x25f04d,6,36),(0x8abf5,6,54),(0xa5d4b,6,55),(0x10c8b3,6,58),(0x95738,6,59),(858,7,7),(2349,7,8),(888,7,9),(1108,7,10),(1390,7,11),(516,7,12),(1436,8,8),(687,8,9),(1531,8,10),(1135,8,11),(149,8,12),(725,9,9),(830,9,10),(1374,9,11),(2752,9,12),(413,10,10),(1278,10,11),(2418,10,12),(637,11,11),(2394,11,12),(698,12,12),(0x1d617,12,43),(0x1bfed6,12,52),(10459,16,43),(3655,18,43),(20123,19,43),(42909,20,43),(0x11f852,20,52),(19659,23,58),(3723,25,55),(0x622c5,25,58),(8973,28,43),(0x22965,32,55),(12029,32,59),(81426,34,43),(45512,35,43),(0x1a51ac,35,45),(0x14a848,35,47),(0x3a5657,35,49),(0x2ba87f,35,52),(0xc2b7f,35,55),(0x72bb7,35,59),(0x89f3a,35,62),(0xa35e5,36,45),(0x28e838,36,57),(0x19cd09,36,58),(0x91bc4,39,49),(0x8af26,39,55),(0x18e39,43,47),(41812,43,54),(393,43,55),(3152,43,59),(0x14e6a6,45,58),(0x46169,47,47),(0x82efe,47,50),(0x3a58e0,47,52),(0x28351,47,53),(0x1023c9,47,54),(0xf3522,47,55),(0xb3cbf,47,56),(0x97f01,47,59),(2209,47,63),(0x25133a,48,54),(0xa9a5d,48,58),(0x19ec43,49,54),(0x45c4e,51,52),(0x656e5,52,53),(0xbdd5b,52,54),(0x2f565,52,55),(47448,52,56),(0x1f9cda,52,59),(0x14eac2,54,55),(0xaadd7,55,61),(0xc8e8c,57,58),(0x1bc58,58,58),(0x22d36,58,60),(0x2a2c2,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1441,![8,16,-4,0,-9,3,26,13,13,-17,-19,5,-40]),(1075,![10,10,14,0,-8,-19,38,-3,11,-8,-3,10,-40]),(2430,![19,18,9,0,-11,-28,40,-17,1,8,8,19,-31]),(962,![16,15,-10,0,-15,-10,25,28,40,-24,-11,-14,-34]),(147,![7,5,33,-6,-12,21,-26,-13,20,-37,-40,-9,31]),(2574,![30,40,31,-7,-25,-29,0,2,-29,24,-9,-3,-3])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4500 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4500

namespace W113Vega13.C08.N4506
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4506
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4506.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x961d51c3b39e10f3ac3694,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x6562c0022cd046c63756ec,0x110201010011,[.raw 2 0x35fddf5 22 0x1963e062b012902ac240a213c1e781d03db0f013902]⟩,⟨2,0x15f9ddfbcf0a5e74729c4c,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x3e041ab2b93237545f4db8,0x110001012011,[.raw 2 0x35fddf5 6 0x13d02013902]⟩,⟨2,0x987f6df4c7890a5b4eacb0,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xccce554c03d5bdf277dc30,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x3026839219ec19b4f72e1c,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13d0139013306013002]⟩,⟨2,0x53b477d2c97b25ae980fd8,0x1200100111100,[.raw 2 0x1fdf55f 31 0x193a05380f37053605351e33192f052c012b042004110810020f461b013002]⟩,⟨2,0x4b7323138cf78b38d71bc0,0x1001010121100,[.raw 2 0x1f7775f 22 0x1350201963e062b012902ac240a213c1e781d03db0f]⟩,⟨2,0x2f283da4c7acc9e8f88a08,0x1101001010012,[.raw 2 0x177ddf7 25 0x13802053f0a390f370a310a30012b0a27021f021704151915]⟩,⟨2,0x8abcc1c9f02968f57fffd0,0x210100101100,[.raw 2 0x3ddf75f 19 0x13702053a0538052d021e02190218040d0f0f]⟩,⟨2,0xe6d4892b5346e405c1aba8,0x110100201100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x71676ec8ddcb79e4a3b70,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x50944239eefd5489bb8f34,0x112011000011,[.raw 2 0x35f5ff5 10 0x13002013d0139013306]⟩,⟨2,0x397c3a7ddf032479c90d7c,0x120001011011,[.raw 2 0x37fdd75 10 0x13d0201330131013006]⟩,⟨2,0x3bc6bafb6543bd9e782cd4,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013702]⟩,⟨2,0x2d886b1c84afb3ad4ba8fc,0x1010010101112,[.raw 2 0x1df7757 27 0x143d0f3a0a3705341931012b052706190816081506103717012d02]⟩,⟨2,0x930be0996c23f65925e59c,0x100201011001,[.raw 2 0x37fdd7d 27 0x13f02053e323305311430012923270a240219101402100c0e5017]⟩,⟨2,0x7c37896fb90df26be8b044,0x100101011002,[.raw 2 0x37ddd7f 21 0x13f021933012b01291927322214160a15140e6411]⟩,⟨2,0x66ee898b29a12d6dfc44f8,0x1000101211100,[.raw 2 0x1fddd5f 8 0x13b020130022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4506.length) := [(0x1e741bc5bfd407ed230bd4,6,42),(0xafff78166ddad7632663c8,13,61),(0x378eb9fb94b0d0efbf58e8,13,62),(0xaf09ae0d43d058f1234948,14,14),(0x491df6f3c606f43c79bda,14,43),(0x302bb36338b18fd8a062b0,14,62),(0x36f76199d8d8bbc6bbdd220,15,55),(0xf3f802fb7a8e42ccb9e468,15,58),(0x1fafce0e532dde68132720,16,55),(0x10008f9dacb6bc2004e7794,16,58),(0x159c91fdab26895d7243c8,17,25),(0xd3f1d6b85027a4434b8ea,17,43),(0x13893d95309efba46a759b0,17,52),(0x900d725dfe886b8f8a43c4,17,59),(0x4bd58aca0850e88b66cb8,18,32),(0x1e272a2469caf7ba930ff6,18,43),(0x1460d4f5a890a83e575aa44,18,54),(0x9e8979ed9757ee77a4c8f8,18,61),(0x245412d23e1166b24658c8,19,52),(0x13a57629fc1e009b348f0c8,19,59),(0x26c8b39b73a26fe0062a6c,19,63),(0x373cfb2f3786e36f782af8,21,25),(0x220a02394fa0d43fc68188,21,30),(0xc51ea9ca3a9aba2dc86c8,21,42),(0x22b6d9ce80fa145e976e94,21,43),(0x9479c814ae15bdca7e2304,22,54),(0x1dcbe499594370a0f55fe0,22,58),(0xb52b9fc8560bbae004603c,23,51),(0x9c21e645d4bc4ac5cbd370,24,24),(0xf6dd05682e7dcc6383a400,24,25),(0x1142ed9c7583b168b93f188,24,59),(0x8932a08b8969f024c079f8,25,25),(0x3465ab0e5d13b439d6e848,25,27),(0xd2abd7581648fe9fa2ec,25,42),(0x974aa417002c0a558e0250,26,58),(0x1f3039910e62586fbc690,26,59),(0x2c9c152d10d5fba8e673ec,26,61),(0x112a3fa4eae50c1ea11258c,26,63),(0x17aa7d93e1e67038f1d69e4,27,45),(0x65e04763c92118be765824,27,63),(0x3a271940732e6bfe9edd80,29,29),(0x5185cd0beef27f11271d58,29,45),(0xd65502a2a103467558a60c,29,63),(0x44f9d60e4468c610230e50,30,31),(0x1ddc92eda63c4878d458cbc,30,52),(0xe77daf7c4605b701dbc80c,30,55),(0x35b59cb3f578c475a7bfaa0,30,63),(0x94d57d27f729a7cc2fd2cc,31,55),(0x76d9b9535a051b1904164,32,42),(0x4725cf608dac02b360aea0,32,58),(0xcea10dd0c50e2efd106b4,33,52),(0x8f0cfcdff0abf2d60a28a8,35,42),(0xb2930e227434fda134738,35,43),(0x1c4d09849991506fe4eb16,38,49),(0x46deda7e17cb8b8d3d046c,38,63),(0x3ba12c192639c584311bd8,39,42),(0x63d9baf00d5cc78e39f00,40,48),(0x4105b1bbb8391985746ec4,40,53),(0x2309c02ba936c308fc85b4,40,54),(0x4dc7d0b22199144a549c8,40,60),(0x61abba7cfaf9f99fe00b28,41,63),(0x131218005efe75dbe0628,42,48),(0x29fa8b7a30da9cbb84e1a7,43,47),(0x2ee2ccd0c07c09f574145,43,52),(0xfb2b55fb16378ea97ecae,43,56),(0x2a9ad9c4406714c8b96bed,43,58),(0x18e63441afdeab56af1dec,43,59),(0x11f7dd81b4638334c27af3,43,61),(0x79671c581dc40bb74d19c2,43,63),(0xbc9fc29af48162f3231438,50,58),(0x5a86c9034b88ac5ff8d68e,50,61),(0x4220c907ab59791cf5ec9a,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4506 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4506

namespace W113Vega13.C08.N4507
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4507
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4507.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x1cb1635,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x159c6de0,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x2ea6c92,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x58d96fa,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13d0139013306013002]⟩,⟨2,0xa2802a4,0x110100201100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x11933fbc,0x120101011001,[.raw 2 0x37ddd7d 10 0x13d0131012d06013f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4507.length) := [(0xaa3e5,0,0),(0x154fec,0,1),(0x154a0c,0,2),(0x1552e3,0,3),(0x155079,0,4),(0x154d1d,0,5),(0x154ce8,0,6),(0x154eec,0,7),(0x154da3,0,8),(0x1550a8,0,9),(0x154b01,0,10),(0x155014,0,11),(0x155209,0,12),(0xaa78b,1,1),(0x154e58,1,2),(0x154be1,1,3),(0x154b5d,1,4),(0x154d2d,1,5),(0x155330,1,6),(0x1550f4,1,7),(0x154ad9,1,8),(0x154dfc,1,9),(0x154d4b,1,10),(0x15501e,1,11),(0x154e2f,1,12),(0xaa2b2,2,2),(0x1554a3,2,3),(0x1555cf,2,4),(0x154bb1,2,5),(0x15469f,2,6),(0x154ae4,2,7),(0x154f5b,2,8),(0x154fbc,2,9),(0x154f71,2,10),(0x154d18,2,11),(0x155159,2,12),(0xaa31d,3,3),(0x154972,3,4),(0x154fb2,3,5),(0x155468,3,6),(0x154e77,3,7),(0x154d98,3,8),(0x154b2d,3,9),(0x1550e4,3,10),(0x154c47,3,11),(0x1548da,3,12),(0x106050cbd,3,51),(0x387dd145,3,53),(0xd4519cc,3,54),(0xaa623,4,4),(0x154e0e,4,5),(0x1550a1,4,6),(0x154d63,4,7),(0x154cd6,4,8),(0x154aff,4,9),(0x154ff6,4,10),(0x154cd3,4,11),(0x154a54,4,12),(0xaaa0f,5,5),(0x154b57,5,6),(0x154b73,5,7),(0x1552fa,5,8),(0x1549c1,5,9),(0x154ce0,5,10),(0x154de5,5,11),(0x1549c2,5,12),(0xaa91a,6,6),(0x154ef0,6,7),(0x1546f6,6,8),(0x154bb6,6,9),(0x154cda,6,10),(0x155563,6,11),(0x1551b9,6,12),(0x1792ee8f,6,25),(0x9a4630d7,6,39),(0x567da5da,6,51),(0x34a6aabc,6,54),(0xaa90a,7,7),(0x154b85,7,8),(0x15536c,7,9),(0x1546ff,7,10),(0x154f5e,7,11),(0x155337,7,12),(0xaaa98,8,8),(0x154c4b,8,9),(0x154e46,8,10),(0x154a53,8,11),(0x1549c8,8,12),(0xaaa40,9,9),(0x154a93,9,10),(0x154c4a,9,11),(0x155227,9,12),(0xaabb7,10,10),(0x154d7d,10,11),(0x154cd6,10,12),(0xaa84e,11,11),(0x154d81,11,12),(0xaa842,12,12),(0x5f4f4c2,12,43),(0x402d1f,13,43),(0x7f756b,14,43),(0x277fc7,15,43),(0x107fe7b,17,43),(0xd90850f,24,45),(0x6cd6b5d,24,58),(0x18925fad,24,59),(0x9751b3,25,43),(0x831ca615,25,45),(0x1afc055b,25,55),(0xeeb99f0,25,57),(0x1477491b,25,58),(0x48d6787f,25,59),(0x7315a2b,25,61),(0xd1c0475,30,45),(0x1b0ab29,30,52),(0x134360d2,30,55),(0x15e4d2b5,30,58),(0x1b6fc86d,32,45),(0x187cfebb,32,58),(0x7dc7b9b4,35,36),(0x3eb4225,35,43),(0x48c8faf8,35,47),(0x1967fa816,35,48),(0x21faf312,35,49),(0x446c135,35,58),(0x885319c2,35,59),(0x52e2fe8,35,61),(0x128292c8,36,45),(0x918e958,36,55),(0x175604a,36,58),(0x2927f1,38,43),(0x8fbc87,38,45),(0x10dfac9,38,58),(0x43d89ff9,39,47),(0x668620bb,39,48),(0x76cdfca,39,49),(0xb82347a,39,52),(0x101939bf,39,61),(0x2b241,40,43),(0x1ee3f0,43,43),(0xe32d85,43,47),(0x53f81ff,43,56),(0xecd37d,43,58),(0x6f27847,45,51),(0x722bd8a2,45,54),(0x11684bcd,45,58),(0x106a1ad1d,45,60),(0x7a5cef1,45,63),(0x704667e0,47,60),(0x1ce1683d,48,51),(0x74efaae1,48,60),(0xeaacbe6,49,51),(0x3d508d52,49,53),(0x39107b0c,49,54),(0x6e27237d,49,60),(0x5e295e3e,51,55),(0x21c948d5,51,57),(0xe5ecec,51,58),(0xc9fc9ca,52,53),(0x1f3f85f5,52,60),(0x2f544798,52,63),(0x47ead174,53,61),(0x31a54dc1,54,58),(0x6304b784,54,59),(0x35d7af5e,54,61),(0x1ae305d1,55,59),(0x5468a39a,55,60),(0x6ae2872,58,58),(0x4916c622,59,63),(0x28597c20,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xffa32,![17,-3,40,-25,-16,-3,21,-13,-4,0,6,-9,-7]),(0x201174,![4,-11,24,25,-12,11,-40,-16,3,-36,13,17,-17]),(0x7281d,![4,7,-28,6,-5,38,10,15,12,-22,-40,18,-19]),(0xaf16d,![25,-15,32,-40,-28,7,21,22,-2,-9,8,-8,-24]),(0x7b9e5,![1,-12,3,-11,-8,4,-40,18,28,32,-27,-25,7]),(0x658e2,![15,21,-16,-12,-2,-32,35,40,-39,35,-34,13,35])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4507 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4507

namespace W113Vega13.C08.N4508
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4508
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4508.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2a3c08e6a8569a2159d02,0x2010110101100,[.raw 2 0x3dd775f 6 0x13102013802]⟩,⟨2,0x34524b07afb31f3f4183a,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0xfa5cd70aa2e478545f4,0x210110101100,[.raw 2 0x3dd775f 8 0x137020704013802]⟩,⟨2,0xcb49eebe74ed0415dce4,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x2f2eb3a795edd1576b926,0x110100201100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x34fc2a29bac790ff7976,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x6c9441dca4b160cf0e4c,0x210100101100,[.raw 2 0x3ddf75f 19 0x13702053a0538052d021e02190218040d0f0f]⟩,⟨2,0x343756ae9193282d7fab8,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1381477e44ee29115081c,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x1b9280c34acbfa1773aa4,0x1200100111100,[.raw 2 0x1fdf55f 31 0x193a05380f37053605351e33192f052c012b042004110810020f461b013002]⟩,⟨2,0x20ab98d2f0f89711dafe2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x21e0438430d8e2b46119c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x148e67b3f47a5d1dbb132,0x1010010101112,[.raw 2 0x1df7757 27 0x143d0f3a0a3705341931012b052706190816081506103717012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4508.length) := [(0xc94c80345a22893519ad6,13,61),(0x29afb123cce149f70dab4,14,14),(0x4a92df8d0031635d3138,14,22),(0x1f526ce18db003b20946c,14,48),(0x49c188c373cdd44605e84,15,58),(0x37ed9ac77b2e1475bc420,15,59),(0x4774d095fa00bd3f050,16,43),(0xfd0e37a2cdbb2f0baeb7e,16,55),(0x4804006be605d6b50408,16,58),(0x8456e50307578cdb32a98,16,59),(0x3dbf6187298533df4c66,17,52),(0x40c872a0cc1a9919788c,18,43),(0xd330cb83a4a8e804bd00,18,51),(0x19e4d9c22c4303de6d63c,18,58),(0x72d9311c44341814e280e,18,59),(0x205474bef768eefbc670,20,43),(0x9a2866997b58a9f322a54,20,61),(0x33942a17dbc0f80e487cc,20,62),(0x60e49941833af7c3df68,21,31),(0x4318894560cc1c3ecf2d6,21,49),(0x6c4a4d11462876945f47c,21,62),(0xf1b7bf672add4d8408fc,22,58),(0x1e8606bf40dfb5c59ad02,22,59),(0xdbfb7f8758309800d8b94,23,35),(0x56afd3b2aa8bf145c72,23,59),(0x426ca0ca5c24d9c5ec754,23,62),(0x2576d7cf655def3043d5c,24,52),(0x2f2b18fc012869b7b41cc,25,25),(0x290440aa65ac00cc80fe2,25,47),(0x738ec2e2dbe661c0097fe,25,58),(0x503de91a6d6fc5d0845da,26,58),(0xb7b989e917c7ee3df7716,26,59),(0x635a7b0a003420752885e,26,62),(0x524baa7de693fd538d284,27,61),(0x370bae0d6a657c199d18,27,62),(0x41032b524283663606472,28,62),(0x99dc228f6d8ba6471902,29,43),(0x2393506e1ceb9e056c64e,29,61),(0xb99cac3f9a7ec8c0ffb2e,29,62),(0xdb1420e2b6bc5705ae598,30,36),(0x618607a57eac5e1100a,31,43),(0x983daf55fc3385ba0f03c,31,55),(0x6dd9e1b7c1b9ab86ed1be,31,61),(0xa657d392ecd035470958,32,36),(0x3235bbfbb7629630b4ca8,32,47),(0x1c3870d0891c9e6c68a7e,32,59),(0x7f1b5bf2c96120d8d712,33,43),(0x9bc6e50418bed9eb5e8ec,33,52),(0x11cccc75e2103f0b4a2ce,33,55),(0x5aa5836792608f0d3641e,33,62),(0x22bf1e44af6f8521101738,35,58),(0x5688a19491ece1af0b75,38,49),(0x15acd94d7b14e5f00c545,38,61),(0xd0e52c37a2f30b6aba51,38,62),(0x54b8d98241717d1800a,40,43),(0x810a0b8086e6985d09f4,40,51),(0x3838b61c1e1e2b5de58a,40,53),(0x94a82cadf1faeb145358,40,58),(0x50fa468f047c098ed1f9,40,59),(0x730b5d6c664c46c0492d,40,60),(0x731605ae54c5836d61a1,40,61),(0x229a7286d2463410d6d9,41,55),(0xeeff662b53e43ddf9d32,41,62),(0x31067381ae9ec8a27bf9,42,55),(0x304ffdb4244d8361b639,42,58),(0xee276470cc466c05770a,42,59),(0x6c76bcf51c3c2a35da37,42,62),(0x6b5ecdb9a373c6642fc9,43,47),(0x6b8794692620621bf4e2,43,49),(0x1f8cb309b08d55c73d4a,43,50),(0x9de615fc22294aab77b,43,52),(0x7046d6b5a8320c13a289,43,55),(0x2c78089a37018c6339ed,43,61),(0xb90b766372aa9c5f64674,45,46),(0x3eb079255118e32f8565b,48,48),(0xde739c67309bc8881aa86,49,49),(0x65e2da803d3d501c8b0cb,52,52),(0x6ec6113145ab81ec51fdc,58,58),(0xcc0ebe5f59389f67050a,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4508 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4508

namespace W113Vega13.C08.N4510
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4510
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4510.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x11afe96d0f35bc24a113fe,0x2010110101100,[.raw 2 0x3dd775f 6 0x13102013802]⟩,⟨2,0x2090a7a720b762cb0b86fe,0x1010210101100,[.raw 2 0x1df775f 31 0x13102233e1e3d2d3a0f360534142f1e2d0a2c012b14242e1d08190413731b]⟩,⟨2,0x22cea8642e988cd3affa6c,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x1bb6ef30d5400e83f570,0x1010110101200,[.raw 2 0x1dd777f 32 0x131026e3e373d7838373737360530142d062b1e240e20021e081d220e018c1b]⟩,⟨2,0xe499f3f9f493fb3ebe80,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013802]⟩,⟨2,0xd43d83a9b3057f70306a,0x110100201100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x137f73fc6fe9d34e24616,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x3bfb34a809df655d46d3a8,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x20e3b31f4d77ab5f1e72f0,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x72784f0948f74c1162328,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xea33b3dc3f9d319c40700,0x1200100111100,[.raw 2 0x1fdf55f 31 0x193a05380f37053605351e33192f052c012b042004110810020f461b013002]⟩,⟨2,0x2ca5b520071e16a056e4a0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x1d45819acc4003f97642a,0x1100101211000,[.raw 2 0x17ddd7f 27 0x12f02053e193d053a0a370a30192e012b14270a23041604152317]⟩,⟨2,0x38510b50d0e0092018041a,0x110100010201,[.raw 2 0x35dfdfd 25 0xa3d053c0f370536012b0a24021d040e020d1413013e020c04]⟩,⟨2,0x8f38f6e1ee1ba9f3ff850,0x1001011201110,[.raw 2 0x1f75f57 13 0x13e020c041937012b01291907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4510.length) := [(0x115bc8c9c93af5b7d8dd48,3,22),(0x55c9f29005ea651d3fa6,3,38),(0x9cc2eed051f1a52545213a,13,48),(0xcb9016676190377ba4906,13,49),(0x13366d1964f792c127684a,13,58),(0x3a115ce8ff7ab6b512350,13,62),(0x430f952a8aae96de3a6162,14,58),(0x39f3ec4eb2d1b8553f2d8e,14,62),(0xd5611d3bf6a04cca07bdc,15,43),(0x6334b80aba5778acc93c86,15,47),(0x181b4d7e3d2ed6e8025862,15,58),(0x8256696afc00f5a35bf552,16,47),(0x384d591f7de39f28cc1394,16,55),(0x3f1176fdf72f8d3f2a8e7a,16,58),(0x1761656deecc1cc51e3618,16,59),(0x4686447015f9c75bd70862,17,47),(0xb3bd476a95cf1097b62bc,18,43),(0x8d31b7d7b7421a83d115ce,18,62),(0x4c2ae4ff211640efc1224a,19,55),(0x67e26b75b4065947acb3dc,20,45),(0x3282651142cf284630ec3c,20,52),(0x187ac547986ab2b09c6890,21,58),(0x799ced93ca58a06c069ba,21,61),(0x9b6c33eee257f2918c6cd2,22,49),(0x24754377a128543c4f0dae,24,47),(0x22e18233dc04c3ccdb5bd4,24,52),(0x734a378a478e5f3591122c,24,55),(0x66cdcd51647b4ae6e46f10,25,45),(0x6c65421c39b52c7e4d6092,25,47),(0x773e0038be78bd3579abcc,25,58),(0x6852e6697c78af5feb123e,25,61),(0x6683be234699e33a33dd2a,25,62),(0x26cb701bd83d8f97a58cfe,26,58),(0xe046164b7c65cde3e63e0,29,43),(0x48d265bf0a21711aabc56a,29,45),(0x600ae5a8b70dd01d9b05fe,29,52),(0x5f08d3055572d670a832c6,29,62),(0x8dd3c8fea831338d77880,30,36),(0x18daecaf219afb45c8b108,30,62),(0x3d4576b449b2e0f0981e0a,31,48),(0x1234c0ea10142806f8dce14,31,55),(0x30d40b5a14e9c80a7c9076,31,62),(0x2ff0daedd940c8601188bc,32,36),(0xcd1e3948de8c2c5d19f03e,32,45),(0x64123a9076d08507ce4f18,32,58),(0x32559c2ef578093c05a216,32,62),(0x61282a070e15a0d5d2eb6,35,58),(0x3ca8e27909f77cc9a7034,36,42),(0x2fb9c3cc0c73ae8c8071,38,43),(0x875571eeb2ea84ca51dc7,38,49),(0x7773d7ac1e4bd8e5086e,40,43),(0x165dacba34763d4809d70,40,53),(0x61641095c41dd45723b62,40,60),(0x1cc73e52a38553b34b236,40,62),(0xfe81849a38825957c66,41,43),(0x2734e13c3e232514ba7e8,41,49),(0xc2289e2bf20756f74282c,41,55),(0x110de5f682eb4ba5ef2cc,41,59),(0xa58721c7dba8e911d59f,42,43),(0x29c2378b039592bf1e0b1,42,47),(0x626e7ce8c172b6eddc753,42,49),(0xafc6981ed14231c8c45aa,42,55),(0x2129f6da3fc10049e2bb,42,61),(0x7d8279bf751461a605251,42,62),(0x94d17f06bdc89867fc6b,43,43),(0x4daf50a37d8240dd2c9bb,43,45),(0x336a5fb40f8ea9ab40656,43,51),(0xceb9274dd9ccbddf75cf1,43,56),(0xea54ba15f17d157282798,43,58),(0x10057d0837713fe493a0b6d,45,46),(0xb25353843b4774a0e7e74c,45,54),(0x159bf6a8f8ce1f9e47fed4,47,51),(0xeac81972c13b96d332c89,50,58),(0xa5f9846b8e6465920b66,51,52),(0x409dcf37c69022d0cec389,51,61),(0x59a439d2a0bf389b069053,52,54),(0x51e362b594e8b3b784eab4,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4510 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4510

namespace W113Vega13.C08.N4512
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4512.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x35c06e333e901323105d6392,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0xaed752bb6a8541539f0d1c,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1df0bc18319604ca88b7cb34,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩,⟨2,0x97ea03a24f68883f3f36aa92,0x110201010001,[.raw 2 0x35fddfd 25 0x13f022404053d0a3a0534052c0527021d0219021804141413]⟩,⟨2,0x14ffeda88750088476e6a87c,0x1101001210001,[.raw 2 0x177ddfd 33 0x2ac3f02ac3d02c53802ac2f0d2b072a012807b62378120a113c0e07b617012702]⟩,⟨2,0x4303b2668b81a63d90f8b61a,0x110101010002,[.raw 2 0x35dddff 31 0x13f0224040a3d193a0a390a3714340f300a2c012b021e061a06190e164119]⟩,⟨2,0x22535a20c5930a10ada5ce84,0x110100021110,[.raw 2 0x35dff57 19 0x136020a3f053d053a05310220061902170f0f]⟩,⟨2,0x5dc80753c0b887eeccd835b4,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x500b9fad35393964a3db3eb0,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0xa93d1df0ab9133e77fdf42c,0x1000110121100,[.raw 2 0x1fd775f 8 0x135022404012e02]⟩,⟨2,0xe3a5c09382548f1c35e98be,0x110201011001,[.raw 2 0x35fdd7d 14 0x13f0224020306013d0138012706]⟩,⟨2,0x186931abece6487d3d4a2786,0x110100201110,[.raw 2 0x35dff57 23 0x13801370127060a3f053d053a05310220061902170f0f]⟩,⟨2,0x215d6055f89529b32cbd70ec,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x2267f60c79063705be1fcc3a,0x1001011210001,[.raw 2 0x1f75dfd 23 0xa3f053d053a05310220061902170f0f01380137012706]⟩,⟨2,0x17a84e10e2cc1eb07f99f162,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x7bac57f33ff9cff00c12646,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013902]⟩,⟨2,0x2f911f306da8ac6a2ea5896,0x10110201110,[.raw 2 0x3dd7f57 33 0x1270202ac3f02ac3d02c53802ac2f0d2b072a012807b62378120a113c0e07b617]⟩,⟨2,0x2d2c3be060487ee3ebbb9812,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x38a8e1bc681c8271b64f4efe,0x210100101100,[.raw 2 0x3ddf75f 19 0x13702053a0538052d021e02190218040d0f0f]⟩,⟨2,0x2baf18fba9c9e1788af40a64,0x110100201100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x6d605a80f252cc6ecb4836,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x437884f7b24e637a3747aa38,0x110010001112,[.raw 2 0x35f7f57 41 0x13f013a01270603a93f01963e02ac3d193b01963704d834132b012a0d2804a6240a1d01b419068719]⟩,⟨2,0x49b442e9a0825fa7c689dd96,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013702]⟩,⟨2,0xd9efae3d339f67aa87f9426,0x1001010101112,[.raw 2 0x1f77757 31 0xa3d193a0a390a3714340f300a2c012b021e061a06190e164119013f022404]⟩,⟨2,0x496bc3889b482feec9515e74,0x210010001111,[.raw 2 0x3df7f55 14 0x13f013a012706013d012f012e06]⟩,⟨2,0x1db92cb76d7d973459bc3e8,0x1000101111200,[.raw 2 0x1fdd57f 14 0x13b02013f013d013a012e01270a]⟩,⟨2,0xc14c676007aadaa9e80ec64,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x3654c0dc0dfb82142e6ce292,0x1000101211100,[.raw 2 0x1fddd5f 8 0x13b020130022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4512.length) := [(0x995ff5c72a4fc2b6e32a75d2,3,38),(0x345bdb524bbea8b4b041bec,3,42),(0x1927ec10f2093d29b881b7abe,13,58),(0x22887c7cfcc41bc31be0c554,14,22),(0x59b971193ec56509ef595b8,14,43),(0x589fe077573025dfd7b30de4,14,63),(0x1d4a310c5d4f962321b255b52,15,55),(0x7b04d4461bc03dcb47b3a288,15,58),(0x34700f9f84302ffa3e88648e,16,47),(0x10e302b5a97c4956d5c80331c,16,55),(0x17d2b61df684170ce8de7958,17,47),(0xd1f8cfb0544a5f353a3c1fa,17,54),(0x7ef6057cc4b27f85d3d7d88,17,56),(0x163a0f7a2df5bebe5826662,18,43),(0x959de474a451e5f49284b94,18,47),(0x3816cd3fce5caf4552372724,19,56),(0x7724b6f4a2302a62e1a339c2,19,59),(0x649499f4911d49481de9a770,23,25),(0x1125ed26f56563cc918c3dda,23,43),(0x4035f95f705f79fd45c8b918,24,24),(0x276722d4f8b9b59c3f12b12c,24,59),(0x283c678a6362a30d1025c330,25,25),(0x2b55a78a3990f0f1cf578468,25,27),(0x5d6b5531ad63eec70dde290,25,42),(0x401d064142c8628e866ca382,25,44),(0xb0f3764e9c1bb91ad60cf460,25,45),(0x11070e4b53ef21025a35ca3de,26,58),(0x6cb477cacada89a61c081c54,26,59),(0x795f33c7958dc737dbbf2e54,29,29),(0xb69b829857b9ebeb8125ccb8,29,45),(0x1597909f5a8c3ea43eeb1894,30,31),(0x656c63203bd9721d3b67c85e,30,59),(0x23c29a0c2833a3ac2cd43e9c,31,31),(0x97cffdd80054669a99da520,31,32),(0x35429413234c6b55229cf20,31,43),(0xdb2225fcf2f8787e4aeefe7e,31,63),(0x237de2365237bc4a5bf75784e,32,45),(0x101e9d60980bd1ba5ec65fd30,32,52),(0xeb037fd0852d31ad7ffcd320,32,58),(0x5f66bead251c9ec89e43d07c,33,58),(0x2cdef4dc55c2f56df2b4cd0,35,42),(0x25ec939da35bdac7ec6dc1c7,38,52),(0x3d66d75b1b654a6d89415f,40,43),(0x440a511411b086125eb1b40,40,48),(0x11a9978718a9b2af7145b7ca,40,49),(0x245ea8ca7151db927bfec64c,40,63),(0x47d4abdfa8c26273925449f,41,52),(0x79b647202b972841ca4fe78,41,55),(0x6032074ff088c40772295e0,42,54),(0x7680c18a9008c2fef7da17a,42,63),(0x3b0a94cacae506442e58e99,43,45),(0x3ad58d1002a3d799736038f2,43,47),(0x83f98ab4a3288b3acf97c5c,43,55),(0x11d769f7a3791ddcb3f090e1,43,57),(0x123052f11545228c6aa46d35,43,58),(0x251404a97d43864838d4c7f,43,59),(0x40b11605928322f847b9da4a,43,63),(0x118717a6118027def2cea014,44,44),(0x545c7428be24a46407ff3805,44,45),(0x4f91cc0226570dd064226f36,49,49),(0x4edbadd68daaf1e23d79551f,51,54),(0xa0e1d0759a09dd426a800b4b,52,54),(0xf9756d7dc250f3525d092a20,56,56),(0x1f17e0fce3c632b997ff1206,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4512 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4512

namespace W113Vega13.C08.N4514
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4514
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4514.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x7e9a4c880676dfa17eee,0x1200100111100,[.raw 2 0x1fdf55f 31 0x193a05380f37053605351e33192f052c012b042004110810020f461b013002]⟩,⟨2,0xbc2829394775fba738ca,0x1000120111100,[.raw 2 0x1fdf55f 11 0x193f012b01261907013002]⟩,⟨2,0x624c55fc5ea5fd423790,0x1002100111100,[.raw 2 0x1fdf55f 13 0x1400135013401330209013002]⟩,⟨2,0x1aa815d80016ea9a45404,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0xeaf32763216c3b4ebaa8,0x110101021100,[.raw 2 0x35ddf5f 31 0x13c022d40053e2d3d143a143823360a351930012b2823322234191014781b]⟩,⟨2,0x4d51e6345562792fd69a,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩,⟨2,0x7d3a21cb0e952c1483be,0x110100201100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x531eb136a44275a43a3a,0x210100101100,[.raw 2 0x3ddf75f 19 0x13702053a0538052d021e02190218040d0f0f]⟩,⟨2,0x1267f9f347b2058eddc1e,0x110201011001,[.raw 2 0x35fdd7d 14 0x140013b013006013d0138012706]⟩,⟨2,0x70a39e21058a6fe9c2d4,0x110200011001,[.raw 2 0x35ffd7d 21 0x14002053f0a3d053c0534021e021d0419020e0f11]⟩,⟨2,0x923bd2cadd7c1cf0f9e,0x1010210101110,[.raw 2 0x1df7757 10 0x1380131012706012d02]⟩,⟨2,0x552eba81cb97108f0870,0x1001210100110,[.raw 2 0x1f777d7 14 0x13d01380127060140013b013006]⟩,⟨2,0x201f11c9873622baa828,0x210111001110,[.raw 2 0x3dd5f57 16 0x13f013c0130060140013d0138022308]⟩,⟨2,0x335e747a620b3cb45946,0x1001211100110,[.raw 2 0x1f757d7 21 0x53f0a3d053c0534021e021d0419020e0f11014002]⟩,⟨2,0x3e6eee48091e328ee4f2,0x1001011100112,[.raw 2 0x1f757d7 29 0x143d0f3a053519340f2d012b1e23041f061e0a190c15060e4119014002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4514.length) := [(0xa264d7f44496e83159c4,3,13),(0x51ffe1cc2b52baf187ef4,3,20),(0x193c2191afd7bb24fcbb0,3,29),(0x2bbe1f73588ed2a546b0,3,38),(0x3261bfee8da7d75794e5c,3,51),(0x3c6597c3ef5f04eb22f9c,3,62),(0x31cc86729e7e5bf41aea,13,59),(0xf6200af6308ba51dd7e,14,43),(0x4170a29e0b34ed57bcbc,14,48),(0x2ae9203fc117e5832dd6,14,58),(0x1d505b1148e92ac81c8a,16,55),(0x32b0f25cc9ab3f821921c,16,58),(0x2fa350baab449759254,18,43),(0x121f5539f013ab00cc4a6,20,52),(0x1b1f2e795d72e28159a40,20,57),(0x1abb8d8ffcf39063f1978,21,55),(0xb2c49ed335f70273691e,21,59),(0x10fc82aa5c68934b5fdc4,22,49),(0x19c20ae6a96635ce9b510,22,55),(0x1d68b423ef58a531380a,23,51),(0xe5922463ff303fd05a38,23,53),(0xb4b42aba549114d8c6f4,24,47),(0xee2a7948ebe1ba293282,24,57),(0x5afd2cfbd3244fbed102,24,63),(0x118eb8e53636137fc3be0,25,25),(0x325477f3748b8a9db9568,25,44),(0x187279f61c6fd10aaf8cc,25,45),(0x2313b1631f76f26e9736e,25,58),(0x160bdacf86a2818bfaecc,25,61),(0x2e1c65f87f6a8e1d49b4,27,48),(0x871cecd2b0deb23b914c,29,45),(0x29311429001f002d2cf4,29,59),(0x47817acf0edd97c27737c,30,45),(0x79885c0cae0b51648ba4,30,58),(0xe77675c31aaa6436af7c,30,61),(0x859106fa4f425c458bec,30,63),(0x20ca72c07b08be7218088,31,35),(0x41e329340542700618d4a,31,48),(0x2bfcfbe1cce27924da644,31,55),(0x83ee688bc92b9bf4a988,31,61),(0x407ad97cedc97199b5800,32,36),(0xf827126c7821892c4c5c,32,45),(0x137a9226670c00836512,32,47),(0x46b2c3574f3c6ac3f7148,32,55),(0x2006fabfd8c1221992dcc,32,58),(0x92f0cbbe114dbbdf38b0,33,55),(0x26e9335fe5b481cceccbc,35,58),(0x1c5cab422f66234129c9,38,45),(0x1269a2cd327abd6b9057,38,52),(0xcb3abd5054a4a1e5b015,39,45),(0x2feb85412a5f946bd30e8,39,47),(0x6bfc422496e28333cf9,40,43),(0x4b72ff3804e8e23423d9,40,55),(0x1c756bbb7e3b062b2548,41,59),(0x203662ec88abc58fbf2e,42,55),(0x579e6403a77f3fa36f7c,42,59),(0x8c09742b172204093ebc,43,45),(0x331a8c7dac50d0cf7517,43,52),(0x3642f81fd25c5ca82b97,43,55),(0x470b2409b6c196c8e63f,43,56),(0xbcd6844f74dc0776691,43,57),(0x8f6b28ab14fc110e5894,43,58),(0x96779abbce2f7dc61bf7,43,59),(0x542acd98e4a6c055100,43,62),(0x5206f30a6c80289da821,43,64),(0x4e8fe6452b595cfb1e118,44,47),(0x3d0671574358387fbfbad,45,54),(0x578da94694d70f6f041ea,47,53),(0x4300afd8e79174b81f3d4,47,54),(0x3274c69074e50638ed0bc,51,57),(0x1f994bc792bf00e997d2b,52,54),(0x1f285d39e1d7d44330c5f,52,60),(0x2e5db71e7bd40b4fd2bfc,53,58),(0x4be9b609f89a08008447d,54,57),(0x4dde086e5d48a2d6bb938,54,58),(0x3ee2dd6c9eebf023d9ea9,54,59),(0x2400b6290884124efb68a,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4514 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4514

namespace W113Vega13.C08.N4515
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4515
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4515.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2ef5e7cd9dc354a3b738,0x1200100111100,[.raw 2 0x1fdf55f 31 0x193a05380f37053605351e33192f052c012b042004110810020f461b013002]⟩,⟨2,0x11c9de8b8d70175f69280,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x179e47a77a2c9bea6f988,0x2010110101100,[.raw 2 0x3dd775f 6 0x13102013802]⟩,⟨2,0x3023524a9c44b96358c8,0x1000120111100,[.raw 2 0x1fdf55f 11 0x193f012b01261907013002]⟩,⟨2,0x1b90c00596d3cadf32088,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x820f180107c67bf86e40,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x203554fea918e66bfca50,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x195527bf5efb49ca61990,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩,⟨2,0x6ea91033d15253081218,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x138020137020704]⟩,⟨2,0xe982c41d0492160b2138,0x110100011201,[.raw 2 0x35dfd7d 29 0x1e3e233c0f3a2d371e362d2d032b012604210c1f061818167819014002]⟩,⟨2,0x9dac9c0f9bf894f6f940,0x1001011210001,[.raw 2 0x1f75dfd 15 0x1940012b0128190701380137012706]⟩,⟨2,0x10ab8d26ffe29310bb170,0x110100201110,[.raw 2 0x35dff57 15 0x13801370127061940012b01281907]⟩,⟨2,0x1f43aff4f5e8a6a41ea88,0x110100010201,[.raw 2 0x35dfdfd 25 0x53e0a3d053c0a370536012b021e021d040e14130140020304]⟩,⟨2,0xaa4b9fd2920a85ebfb60,0x1001011201110,[.raw 2 0x1f75f57 13 0x1400203041937012b01291907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4515.length) := [(0x61b90bf926101b7d183f0,3,14),(0x887a158c1ecbcf20489d0,3,20),(0x2a5273a2bd22235d256f0,3,29),(0x12f035830f26c31830350,3,38),(0x19c11b790dd0a93e039a0,13,58),(0x438bbbbf18479030ced0,14,58),(0x15e520b8b0a69891ce4,15,43),(0x62584df459038282d5530,15,55),(0x131e4baceddd11a409380,15,58),(0x40a70a33fa4185ee83470,16,58),(0x51c48dc68da7c889dc36,17,43),(0x24339afe66c2c2bf5446,18,43),(0x12ca2dc00f5cfdea5c9f8,20,55),(0x9be76224c863afeb4728,21,55),(0x4b8d016443a8057a2400,22,59),(0xaefd7fdb9c0562c9d338,23,55),(0x5976cbbe989d936cd9e0,24,43),(0x1e680cf025401a984b7f8,24,52),(0x17f42bdb89a100d535c50,24,55),(0x92d7c84e4ad1b97cfd218,25,45),(0x201932c99d0450a56aed8,25,47),(0x5a363a5b1f16a68ff6400,25,58),(0x3c3ce6062af02c7487430,25,64),(0x39b0ccc539ad8049d89a,27,43),(0x3e57e4303d4e00cfde98,29,45),(0xad3fc64be25927e8aaf0,29,60),(0x7bcf9ef7b8c974ecfa80,30,45),(0x2f213a586266bddba1d98,30,47),(0xe89a8a3b76ddfd6c5ae8,30,48),(0x194da06fc40180b24d48,31,43),(0x1f749de29450250bb8f00,31,55),(0x5cc635f4bd9ade1b7dda8,32,45),(0xe2f47c508c6c1e070010,32,47),(0x27bcb82e6f0bdc9f51970,32,48),(0x6f3cdb4649b8248e78a00,32,58),(0x1c394589e8212b0a49f8,33,43),(0x80c8e92c1b85379892958,33,55),(0x29ec1c25a00ca6d71cc28,35,58),(0x6e555dd62beebbb8a50d8,36,53),(0x65dc5bd53ca9ece7f20e8,36,54),(0x57c11b9e3a7933e0e7c8,38,45),(0x2eefe338e979b71afd60,38,47),(0x11389b634a2212430e12,40,43),(0x73b8ec8eb7534018d7a4,41,55),(0x531eb36124451ffd2140,42,55),(0x9cf7f8bab9ed54a075c,43,43),(0x3f8466ba3e8110ed0846,43,50),(0x6564ba80c8911f774b73,43,55),(0x4b75f5349e764d1d97b2,43,58),(0x4d2b2353a79dca9f4d9b,43,62),(0x503131065a9342a331de4,44,45),(0x5534b7fb3f71f2874f6d8,44,47),(0x9a042ac3183a1613f609c,45,46),(0xfde873f68a76ad53d4988,45,54),(0x6a354f3dc5f17a251bbb0,45,64),(0x5c4a4e13bd95a25f2fc8,47,47),(0x864b08c17718168f23264,47,53),(0x5cd7a1c692afe63050550,48,48),(0x1b8903a60c8099035e818,48,60),(0x331f52aadc367e859f630,48,64),(0x8226b5bc3f0dfdf861e00,49,49),(0x37646bf023840f0c45168,49,57),(0x1937d4c377118f97601d8,49,61),(0xed6f053b071571e16bf0,51,52),(0x5b2be7094b3c7e9601a18,52,52),(0x2c8cdc3acc1d5298eb9ac,52,57),(0x6e02699f2330f1f755ad0,52,60),(0xf335237ece8f395a96ac,52,61),(0xa50230746b1a5c0327d4,54,62),(0x30c7944857ecdb34c8fe0,55,59),(0x1269fa08545bf66c888ca4,55,63),(0xf5da3e1a47687b0a58cd8,56,58),(0x150219c5116c974ce0464,56,60),(0x1d8f4ec9852cc446bb7ac,57,61),(0x40b76ecc3e1daf0107f50,58,58),(0x76551264d8e528653a28,60,62),(0xca686efeaa9d783b0338,61,61),(0x12876b2b099efe2b6bb14,64,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4515 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4515

namespace W113Vega13.C08.N4516
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4516
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4516.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1393260a469f3f720c7728e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x10112de54ea518148ae8308,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x6c98763630a2275a578324,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩,⟨2,0x499eca0d6bd7777a8f6994,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x138020137020704]⟩,⟨2,0x3e90bbe85192fa3a6679a2,0x1200100111100,[.raw 2 0x1fdf55f 31 0x193a05380f37053605351e33192f052c012b042004110810020f461b013002]⟩,⟨2,0x135d95e8b2588680e03e1c,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1837687c1955d92cc611e8,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013902]⟩,⟨2,0x374ca08d8f278cc0c5c,0x110100211100,[.raw 2 0x35dfd5f 26 0x29337019636062b0529062632223c20321a03c211013c020604]⟩,⟨2,0xc0161ce6ba840f0bcfd32e,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x2e7b998d0b1f976fdb1184,0x110101011102,[.raw 2 0x35ddd5f 31 0x193b19377d317d2d072b0226462128200a1f0a1c3c0e01fa0302c519013c02]⟩,⟨2,0xd4111496cf6039659e6e7a,0x110101021110,[.raw 2 0x35ddf57 13 0x136020604193c012b01261907]⟩,⟨2,0x3bcfe76fc20acf56c6d464,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x5cc03e6f28521aaac6d84c,0x2010110101100,[.raw 2 0x3dd775f 6 0x13102013802]⟩,⟨2,0x21aa7aba339ab54913ee62,0x110100021110,[.raw 2 0x35dff57 13 0x13602193c012b012632061909]⟩,⟨2,0x4f263ad75e195a8b1ebbb4,0x1002100110100,[.raw 2 0x1fdf5df 8 0x133020130020304]⟩,⟨2,0x771c8ba96af679833a3c6c,0x1001010210001,[.raw 2 0x1f77dfd 15 0x193c012b0126190701370206020106]⟩,⟨2,0x6c5d05e08470290174b778,0x1000101211100,[.raw 2 0x1fddd5f 8 0x13b020130022204]⟩,⟨2,0x204a10bc0b4db8041c4b6,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩,⟨2,0x4ad3b723be92be827a31a,0x110100201110,[.raw 2 0x35dff57 15 0x137020104193c012b012632061909]⟩,⟨2,0x213100e78fd67c62b73c1e,0x1001011210001,[.raw 2 0x1f75dfd 15 0x193c012b0126320619090137020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4516.length) := [(0x60c7a3a5f213a1518bf2f8,3,15),(0x48fac315f29ce8a5e82f814,3,20),(0x2e1c7565e208090658d3bb8,3,33),(0x10b02c23352a6c5af20c98a,3,38),(0xc7ec37d21c32b4cc32fa4e,3,41),(0x19aa45d90e59bece14ba3ec,3,43),(0xa20bd6ab8490be2e47e05a,12,43),(0x11715021fc939170c7f0ebc,13,47),(0x30b84a64bb44aa34fe9d4c,14,14),(0xb09e1c5e8f3bf051416820,15,58),(0x18370f64fddffc663b5a62e,15,59),(0x319dda0f31a28ffe91d23fa,16,55),(0x19d26b48ec7d5208478af24,16,59),(0x12a2032cbcd6b0a0b4c3fe,20,43),(0x22e34e4f708140f1da6aac,20,55),(0x12c2633e8e32bbc0aa685ac,20,59),(0x1f57e7c771aae775eac1a4,21,31),(0x2ac9573b4a3a18dfca57e4,22,49),(0x110f3b8840efcef76e9577e,22,58),(0x3b58f84da8b82464e0d2e3e,24,45),(0x3ae157ba5f75931daa54ebc,24,55),(0x2a8a3460260db90d5e42a12,24,59),(0x2150311d884622cc29e5528,24,60),(0x2a9eb779287c2110bd60936,25,45),(0x2658a7ba4ca4b2599603e02,25,47),(0x14b23badbdd1fe71ca522e0,25,48),(0x34f16724c01eb4cfe273a8,25,58),(0xff48685ad6e138b7994a72,25,60),(0x1cd87e2ce90fa4623baef62,26,60),(0x5090c0965b52e860d271fa,27,45),(0x14a364203d56734757e7478,27,55),(0x11c9ef87591f4001bf5b060,27,59),(0x3be19178d6da41bd4a2be,29,43),(0x9f5bad5b917690e1203fc2,29,46),(0x127d2394185a3686580537e,30,45),(0xebd9344e0f6c4f62fff864,30,60),(0x1a1a98dce7b1a00db6fa27e,31,48),(0x14d8d3fb03b299f1ea5694e,31,55),(0x210d75e2d82a36432866be,31,57),(0x204a1c2b06ae7d022b26834,32,36),(0x19c7dab6707c40f3cb075da,32,45),(0x16c6a24e175a0d0bcbb5d6a,32,47),(0x22498e74514ff110ac1503c,33,52),(0x4a2ee02c5362d5a8ab4f62c,33,55),(0x1709df891da7517f2e1db8,33,59),(0x5ba4de25e46da998f39b0,35,40),(0x1bdbec17ce841417fb117ae,35,47),(0x6a8c7bdbb1af5a3601d971a,35,58),(0xcb88fa3b3f5539dec52bf,38,49),(0x1c84b244159d286d9a57a1,38,58),(0x1298dac563bce6789baedb,38,59),(0x491e1c36ac127dcd6e7f44,38,60),(0x2925b945dfd352322d245b,40,48),(0x2fa947391bc0f3c49756e7,40,53),(0x34ba8e4a8f82009f3ce9b,40,58),(0x64d5874fddb7df8921bd1b,41,55),(0x28f2187b0c195fd8ec2177,42,59),(0x397435950c88a9c91c97df,42,60),(0x35b9b6a522827c9895e6b,43,43),(0xaddd541ac25d1c6dc91c30,43,45),(0x6e32fe1b59b50080a9a368,43,47),(0x74b313b6296f9758ebf10c,43,49),(0x2fe6f6cfcf9ca6ca55ed9d,43,60),(0x1e84875907ce8341e63feb7,45,45),(0x726541e36126dce4bb8cd87,46,56),(0x2acde0e8e85cfc3ffc8d32f,47,47),(0x132e28cda4c886e1ddc1a12,47,53),(0xd0e183bd4cb6c8efd0ff89,47,56),(0x61787d19346b7960477e0,49,53),(0x10fc22d5c4bc61d8093ed1d,52,52),(0x1be47a7560fd97252160361,56,56),(0x4efef1616648c1e59b52129,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4516 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4516

namespace W113Vega13.C08.N4521
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4521
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4521.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x4162c658c2e7509e521adf2,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x351ff4fece3fabef867661a,0x1200100111100,[.raw 2 0x1fdf55f 27 0x53b143a0a37053605351933192f012b0420061108103c17013002]⟩,⟨2,0xfcd848eff228f0ee0323314,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x25cb129b70ee105b148ee36,0x1000121111100,[.raw 2 0x1fdd55f 10 0x1350224020606013b02]⟩,⟨2,0x11ae46f938bdc1221cb98386,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013902]⟩,⟨2,0x70db102274a92f30f8c5e96,0x110101011002,[.raw 2 0x35ddd7f 14 0x13d02013f013a0133013001270a]⟩,⟨2,0x1450b7e24c281c714de2df4e,0x1001010210001,[.raw 2 0x1f77dfd 25 0x13f013b01350224080137013601340130022402230206020f]⟩,⟨2,0x20de8180e497bbae3bb2566,0x110101021110,[.raw 2 0x35ddf57 14 0x136020604013f013b0135022408]⟩,⟨2,0x85f291630a49d7f0de21030,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x14391037c442a836d8c6f5e,0x101201010011,[.raw 2 0x377ddf5 25 0xa3b0a3a053714360f34282d0a24021e061d0c193215013102]⟩,⟨2,0x33d5ebbc595b0f08dfebdc2,0x121000010011,[.raw 2 0x377fdf5 12 0x13f013b0136060131020604]⟩,⟨2,0x8f6131de360cda8f6e42a10,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x26c6da9a83a2d6a956a0a82,0x1001001210001,[.raw 2 0x1f7ddfd 37 0x13f0203903b0390371936102b012903ea1e01961d0a1c0a1b01aa1a01a01802ca100cf219]⟩,⟨2,0x166294016d3cb51bf125f10,0x1001001110002,[.raw 2 0x1f7d5ff 32 0x13f0201823b5f3a37374b360c2b018e1f101c261b1e183c1416124410048d19]⟩,⟨2,0x596e6e9567d4d4fe609c284,0x1101001010012,[.raw 2 0x177ddf7 25 0x13802053f0a390f370a310a30012b0a27041f021702151915]⟩,⟨2,0x8d4b9fc0343e741cdd57322,0x1201010010011,[.raw 2 0x1f77df5 31 0x643b323a323819361933192f012b01263224141914180a0d7d190137020604]⟩,⟨2,0x1e18eb22d2e0909a955adf8,0x1101000210001,[.raw 2 0x177fdfd 36 0x1cd3f01f53b3c3a2838503714356433642f052b28231a111a10080f02891b0127020604]⟩,⟨2,0x296490b48df56c582fa750e,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1745cf8aa0d58f248ce8162,0x1002110101100,[.raw 2 0x1fd775f 6 0x13902012e02]⟩,⟨2,0x2bc65a922b2214c2c9448b4,0x1001000111002,[.raw 2 0x1f7f57f 31 0x13f013e0137061936082b022a012602de24141f461e461b0a19460e039015]⟩,⟨2,0x71bf2bd78ee4ee3b6c76de8,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x1e22166ea61f1e29547d8e,0x112010000011,[.raw 2 0x35f7ff5 11 0x13b021934012b01261907]⟩,⟨2,0x158f13774458e10872c743e,0x111020000011,[.raw 2 0x357fff5 10 0x13b0201350224020606]⟩,⟨2,0x316428d66e1b52ece7bf82a,0x1110010001112,[.raw 2 0x15f7f57 10 0x13202013f012d012706]⟩,⟨2,0x2981482f4d75b7800c6abde,0x1001010100112,[.raw 2 0x1f777d7 14 0x13f013a0133013001270a013d02]⟩,⟨2,0x1064ae57d0842892e7bc35a,0x210100101100,[.raw 2 0x3ddf75f 19 0x13702053a0538052d021e02190218040d0f0f]⟩,⟨2,0x21e54d6168973fb6ce20bfa,0x110110001112,[.raw 2 0x35d7f57 32 0x1823b5f3a37374b360c2b018e1f101c261b1e183c1416124410048d19013f02]⟩,⟨2,0x5557a40e780fc8f0e425af0,0x110110021110,[.raw 2 0x35d7f57 8 0x136020704013f02]⟩,⟨2,0x783c5fb445dad7c9d9aba4,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4521.length) := [(0x829cdf57cb9c017cfafff6e,6,40),(0x7742f363f278d973da8d3fc,6,42),(0x1af1e3eae526da7e536ef918,13,58),(0xab47a31a94b5c261ef83f2c,14,22),(0x13f2f0048abb69a9bd21024,14,43),(0x1080c077793ae7f0f184fc14,14,48),(0x67e2d9109eb0907cc6eb0e4,14,62),(0x1c316163dd09acd3c5ef9e78,15,55),(0x22c3ed1303ccef9f1c553d56,15,58),(0x4523180a9725a1fef05cd7c,16,47),(0xf8cd4352664090116eb5726,16,58),(0x8193e9725bfd089d1b1cdc8,17,47),(0xa42e7b4b6e602d3114fe6e8,17,52),(0x2b2f9069d88ccea8355fe4b4,18,54),(0x13dceac3ca2849d9185ee30a,20,49),(0x235c96680f343c5143cfc6b8,21,58),(0x290fa3326cf84d455283c2c,24,24),(0x99a8deef7d73712f676ddf8,24,51),(0x11417b9cd582c0ddbe10d5fe,25,45),(0x71450cb21db9f8d9ea1fad6,25,57),(0xb40d4a7dbbb32d06bab220,25,58),(0x1c8bad84d5cdeaa8bf5bfb0,25,59),(0xf39e84a3122d84d87117192,26,56),(0xdeda26b9748e5a750e7002e,26,58),(0x276a2b57dcb7e5de51e4cb86,26,63),(0xeab142c31c5eef2b47b7a8c,29,29),(0x15711e9f35a3c81dc34573c6,30,55),(0x6528b443f4078e4253ac864,31,32),(0xe21568dd588e3dd5cb19a2,31,38),(0x87b5094d37c48264531138,32,40),(0x20908357b9133e59cf3af308,32,47),(0x3b034126aa066275bca60fa,32,61),(0x10970dc8b47b087fc72430f4,33,54),(0x415de63e4d78836ee1dde20,33,61),(0x958e14c908967450a5cbec,36,38),(0x12205ea989b218adfc8146,38,43),(0x1b55e8b38c0122519d876df,38,45),(0x11ba1f1df11729248d2b778,38,52),(0x20c3bc3b8f62fc639cd1d9c,38,55),(0x75531ccd40331ef35f47bfc,38,57),(0x6ca10808d4d5f0c92a62077,38,63),(0x1570510817728a8a4f9016a,39,42),(0x186529e482e158a1fd41aef,40,49),(0x789279d32e80c51fc7eb169,40,62),(0x1bfe9b2533cc80b8d37511,41,52),(0x712b1f6f75f047dee44a3b6,41,55),(0xb81d7ead964f390096ac1e,41,58),(0xbc096ab04ba17aed7d9bf6,41,62),(0xbd03d02adbbd5976596cc6d,41,63),(0xb1da445f4ce9f596665c8b,42,62),(0x7c887c84f67bab4fe0fe6ba,43,45),(0x1c4e2079b0e82c6e115ea4e,43,47),(0x46ca53a3075baa9abd4b5a1,43,49),(0x772d05ddaf90cb3311049d9,43,55),(0x49287fa1e7e88231acee34a,43,56),(0x6bacbcce04ba146842a33c4,43,57),(0x409df8dfe4edf6cedf2c63a,43,58),(0x453013e5bf1e9554dfcef2f,43,61),(0x42fcad71306194dfbe96c99,43,62),(0x982353b80d1819aa07d3abf,43,63),(0x349a188dc33979bf5bf3ab19,48,48),(0x183448784442c97dda7af75a,56,56),(0x11cf3fdbbebafc4eca91be01,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4521 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4521

namespace W113Vega13.C08.N4523
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4523
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4523.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,63150,0x1002100111100,[.raw 2 0x1fdf55f 17 0x193e193719341933012b0126320d013002]⟩,⟨2,0x1d243,0x1200100111100,[.raw 2 0x1fdf55f 27 0x53b143a0a37053605351933192f012b0420061108103c17013002]⟩,⟨2,0x2a567,0x110100201100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩,⟨2,92414,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x333ba,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩,⟨2,28809,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013902]⟩,⟨2,70462,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x133020140013a0130020608]⟩,⟨2,3816,0x1001101110200,[.raw 2 0x1f5d5ff 12 0x1330206040140013a013006]⟩,⟨2,22137,0x2010110101100,[.raw 2 0x3dd775f 6 0x13102013802]⟩,⟨2,9603,0x1201001110001,[.raw 2 0x1f7d5fd 12 0x1380131012d022308013f02]⟩,⟨2,0x32885,0x210010001111,[.raw 2 0x3df7f55 14 0x140013a01300601330130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4523.length) := [(2571,0,0),(4921,0,1),(4681,0,2),(4491,0,3),(4934,0,4),(4927,0,5),(4660,0,6),(4313,0,7),(5074,0,8),(5186,0,9),(4741,0,10),(4336,0,11),(4581,0,12),(2272,1,1),(4644,1,2),(5152,1,3),(5021,1,4),(4626,1,5),(4804,1,6),(5020,1,7),(4751,1,8),(4963,1,9),(5028,1,10),(4771,1,11),(4678,1,12),(2259,2,2),(4960,2,3),(4933,2,4),(4856,2,5),(4876,2,6),(4592,2,7),(4973,2,8),(5415,2,9),(5030,2,10),(4741,2,11),(4632,2,12),(2131,3,3),(4861,3,4),(5196,3,5),(4894,3,6),(4220,3,7),(4876,3,8),(4638,3,9),(4260,3,10),(5243,3,11),(5032,3,12),(2371,4,4),(4881,4,5),(4720,4,6),(5043,4,7),(4565,4,8),(4389,4,9),(4483,4,10),(4860,4,11),(4993,4,12),(2305,5,5),(4820,5,6),(5366,5,7),(4535,5,8),(4513,5,9),(4942,5,10),(4903,5,11),(4914,5,12),(2439,6,6),(4878,6,7),(4877,6,8),(4864,6,9),(4902,6,10),(4911,6,11),(4847,6,12),(0x61731,6,30),(0xb238a,6,39),(0x27c77,6,43),(0x381da4,6,47),(0x239a6b,6,48),(0x215782,6,52),(17587,6,55),(0x3f8873,6,63),(1782,7,7),(5303,7,8),(5499,7,9),(4348,7,10),(4961,7,11),(4710,7,12),(2418,8,8),(4737,8,9),(5309,8,10),(4631,8,11),(4805,8,12),(2020,9,9),(5119,9,10),(4761,9,11),(5051,9,12),(2537,10,10),(4623,10,11),(4762,10,12),(2653,11,11),(4949,11,12),(2417,12,12),(0x122624,12,64),(19376,13,43),(92754,13,52),(3322,14,61),(0x7c4d9,21,36),(0x1929c,21,55),(0x62d2c,25,36),(79188,25,43),(0x46f54,25,49),(0xd6a04,25,52),(0x30c5c,25,55),(0x1ed72,27,52),(3630,29,43),(15422,29,52),(70125,30,52),(74012,31,59),(38615,32,52),(0x15729c,35,45),(0x2f318,35,47),(0x135be3,35,49),(0x19c5cf,35,55),(0x28c12d,36,36),(0x80c17,36,39),(0x16eb73,36,45),(0x91a86,36,48),(0x52344,36,52),(0x3eaefe,36,55),(0x47afd,36,57),(0x1f3663,36,58),(0x33d374,36,59),(0x5574f,37,52),(1294,38,43),(6443,38,52),(8840,39,55),(24713,43,46),(45715,43,47),(8608,43,48),(42280,43,51),(60434,43,63),(328,43,64),(0x12aac8,45,61),(0x2ab1a,45,62),(0x26c3a7,45,64),(0x22cb7,47,47),(42186,47,51),(0x135c6a,47,56),(0x5c596,47,58),(0x13e370,47,64),(0xc4fe1,48,48),(77828,48,52),(0x69b9d,48,64),(0x4b25b,49,49),(13518,49,57),(0x3b5ef,49,58),(0x198a16,49,62),(0x44d1ed,49,64),(0x122110,51,52),(0x775f7,51,61),(0xd143d,52,64),(50120,53,61),(0x10a84f,54,55),(0x1165c6,55,56),(0x938de,55,58),(0xe751a,55,64),(0x1e211,57,62),(0x34818,58,61),(0xe9dd7,59,64),(0x8349b,61,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(70913,![0,1,-1,0,-1,1,0,3,2,0,-3,-1,-4]),(269,![8,23,29,-40,-13,6,0,-8,2,-39,-17,7,15]),(146,![25,2,11,-25,-22,-11,0,-3,28,18,40,-39,-13]),(741,![13,-5,10,18,-9,-17,0,40,-14,-24,14,-1,5])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4523 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4523

namespace W113Vega13.C08.N4524
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4524
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4524.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x5a897827c35af4815af60,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x1d1cb83c09413bbee1d08,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩,⟨2,0x4fd655d27c907bfbb0a90,0x1200100111100,[.raw 2 0x1fdf55f 27 0x53b143a0a37053605351933192f012b0420061108103c17013002]⟩,⟨2,0x52659f69a823666c0e038,0x1002100111100,[.raw 2 0x1fdf55f 17 0x193e193719341933012b0126320d013002]⟩,⟨2,0x13144eb3efdfae243ba418,0x110201011001,[.raw 2 0x35fdd7d 10 0x13d0201400133012706]⟩,⟨2,0x2cc6c2101e0f73a964b80,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x5e6773eab4f716bf4898,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x637845e1ffdf970e77f0,0x1010210101100,[.raw 2 0x1df775f 21 0x13102053f053a0537053605340f2d041d06191411]⟩,⟨2,0x2613b09864aba4761fd08,0x112011000011,[.raw 2 0x35f5ff5 17 0x13002193e193719341933012b0126320d]⟩,⟨2,0x20a25ef5271a60afa768,0x111020000011,[.raw 2 0x357fff5 10 0x13b0201350224020606]⟩,⟨2,0x29076d5984580b407b1a0,0x112010000011,[.raw 2 0x35f7ff5 11 0x13b021934012b01261907]⟩,⟨2,0x5ed69feec768991a6ea58,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013702]⟩,⟨2,0x6bc09ec945453bb3fb9b0,0x210100101100,[.raw 2 0x3ddf75f 28 0x1370264405f3f042b021f021e021a26190218021328112c0d01cd17]⟩,⟨2,0x68b0dee1df0487afd2b0,0x1010210101110,[.raw 2 0x1df7757 10 0x1380131012706012d02]⟩,⟨2,0x3af296256dccb9f3973d0,0x1001010210011,[.raw 2 0x1f77df5 25 0x193e193b1933012b012932220a1a1e190a107d130137020604]⟩,⟨2,0x1f5cfd797a9fda6ca308,0x1001010021011,[.raw 2 0x1f77f75 17 0x13e02053b05330a2406200219020e0a0d]⟩,⟨2,0x3332bf2be63caed33a930,0x1001210100110,[.raw 2 0x1f777d7 10 0x1400133012706013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4524.length) := [(0xd06e2d17425038abe868,3,38),(0x82486eefa12fec9de040,6,38),(0xe9216b87bde187d1c0408,6,42),(0x4ef4808b3911024366858,13,55),(0x2b2da748490380571cd6a0,13,64),(0x1246afc5b23000462a930,14,14),(0x28a3eb49ebebf19035420,14,22),(0x19f5ccde9ba2cb39277f4,14,43),(0x49a08647f6fa61f6acab0,15,47),(0x1648354809e712e2a651d2,15,55),(0x35f96aae038d1e48a1358,16,47),(0x3e74994ebbfa786101ad8,16,49),(0x846867b1ebe88f136f536,16,55),(0xcd85679871dd282c48318,16,58),(0xcf5cad555073e9e077d90,17,52),(0x113bebbfe50e876525d1c,18,43),(0xfba243945ac2f9a06530,19,52),(0x92eeb4af99c769e691b80,20,62),(0xac5cbc0d230e26d22a60,21,21),(0x6cb1712c98f4af3718828,21,55),(0x1459aa5798382790d4768,21,64),(0x9df6bd1a6eef493327988,22,49),(0xbb586e1bb6099d0299e88,22,60),(0x5888c70a991b42e56a150,23,51),(0x51421879b7c8a2efc18d0,24,24),(0x38621c8eda39253af4ca0,24,25),(0x145e2c8563e4dfaa6b598,24,47),(0x6f61ac20fc35295c1f40,24,62),(0x618b87b524705c8fac30,25,25),(0x19bda9f76b99f34b42f72,25,43),(0x4543f76f7d8710b29a3c8,25,45),(0x26e52c505982db2f6cca68,25,52),(0xcddea3215cc5ecb12c308,25,57),(0x3cee84a28b298f25dd570,25,58),(0xafa8ddca12d3b8f2eaeb0,25,64),(0x1629fae9e0da9ee7d6fe00,26,64),(0x6526703b0b20ab70f2e8,29,52),(0x1b17acd9225b4c2b50b60,29,61),(0x37038bf37cc867e8f1280,29,62),(0x88960b710a3fe455f36c8,30,45),(0x1891557cd88283fd94478,30,55),(0x3fa48147f923fba3be578,30,64),(0x4df12c1bfa44c9cd26298,31,59),(0x166ae20e18098cc84ff06,32,43),(0x14c150e9586fa85e25e5e8,32,45),(0xbd6b2130c98878a183608,32,47),(0x103dc06ec341145ae3860,32,55),(0x8dccb17a4dfa9e191ed30,32,58),(0x1e38442b66adfdcaaf42a,33,43),(0x35da2a2f5316433c1598,33,52),(0x1a9962084081b7b42e4b,38,43),(0x2a37d1424a4391143e280,38,52),(0x230573fc63e6f2b3314f,38,55),(0x732d8947696869ae5a98c,39,45),(0x2af6069a8a8d38bbf764,40,43),(0xa1af0ac5c57e7b385a14,40,55),(0x9d56239a7f15250bc80c,40,59),(0x1776cc93781cd970fdbc,42,49),(0x19550539f670df5195d6,43,43),(0xb85f7c08ba9120ee4ec8,43,47),(0x2a524f34628146da2bc1e,43,56),(0x195b78563eae3584016b4,43,58),(0x30f44fa442e738581760,43,64),(0x1b798a130b3d12b449ad40,46,61),(0x71da38cb493dc2f8af90,47,51),(0x2082c2ce8765dec86b1ebc,47,53),(0xee45930ff77df9677a71c,48,48),(0xad8106cf7a693acb71cc,49,60),(0x4e17219c44328aa6273c2c,52,54),(0x5aa34cc23ffa8939e95ac,53,58),(0x265ee6ccb9ed4ce4636454,54,57),(0x4f6a23e53dd4d6eafd7c94,54,64),(0x439ecb4b22bce98dc99ec,56,58),(0x1df1c4f23bedf0c80889c4,58,60),(0x2ee5911e77fa7a8c71894,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4524 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4524

namespace W113Vega13.C08.N4525
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4525
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4525.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x29ea5f440c856d1524c4d2,0x110101011002,[.raw 2 0x35ddd7f 34 0x13d02463e01963b01963a50390f3750347333052b2d272823061a34192a1502a21b]⟩,⟨2,0xc0fdba859bf472b048c44,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0xb41bdedf28515bcab2934,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x82283a7545f61a29c0024,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩,⟨2,0x1905b9fd6ba538793c24a2,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0xcd12f70ad127106b711a,0x1201001010011,[.raw 2 0x1f7ddf5 25 0x13802193e323b193a32371931022b012801261e1e14187d15]⟩,⟨2,0x26346ec6f43cf2bcda24e,0x210100101100,[.raw 2 0x3ddf75f 19 0x13702053a0538052d021e02190218040d0f0f]⟩,⟨2,0x57097d804c5b766fbaaf4,0x110101201100,[.raw 2 0x35ddf5f 27 0x13e02030401963b4b334b2f062b0129281a5a191e141e1002c513]⟩,⟨2,0x251ce1b6c234973bb86d4,0x1201011010011,[.raw 2 0x1f75df5 19 0x53a0538052d021e02190218040d0f0f013702]⟩,⟨2,0x66cfe327aeb5af7bdef6e,0x1001010100112,[.raw 2 0x1f777d7 34 0x463e01963b01963a50390f3750347333052b2d272823061a34192a1502a21b013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4525.length) := [(0x5ab41afb5083901945c34,3,29),(0x12ddf01af7f4962e0be4e,3,38),(0x1bb0d68d7adbf09ab996fca,3,49),(0x11b09860f0d187f93013cca,3,54),(0x1640ab45dbf8d5045807082,3,59),(0x9a55906ad23278f32dd564,3,61),(0x2fb4a75ad4fa543c0e4cb4,6,16),(0x29761b6c70ffa6ed522afc,6,19),(0x3e91c89906c317818c7a3c,6,24),(0xbbcf31e70dffefb556cb04,6,29),(0x17867a23114771095cf568,6,30),(0x8cbff4567c8f19f02e3850,6,39),(0x1a4f0c91eb06de3ee5aa806,6,45),(0x5874ecf01695eadd2954e,6,51),(0x1acf9b558287228ef10b2c,6,59),(0x174a0bf8ff5905f04f923c,13,58),(0x53ac1d0972c63a168668c,14,35),(0x28962e5d7a9a07a20da9c2,14,62),(0xc3948b1a4f6446539c4,15,43),(0x4383eaeb552af2de4a0a,16,43),(0x19a61d062fa20bf9f3c02,17,43),(0x37d2e048e5ee66456a6630,21,35),(0x1f15baf23b7dedadc1b44,24,43),(0x1a855f6f79f8c8f0c08ce,24,45),(0x3ffab466b124a9a9b71960,24,47),(0xf651f44dfb68ef842d1dc,25,25),(0x5f05da04171c7875a38a4,25,35),(0x86e2c6b939a7af8aadae8,25,44),(0x147e7209bc7acf97a68838,25,45),(0x162d984b38699d6fdcdea,25,52),(0x4bb51870fbb1bf9afca5ee,25,53),(0x13395b187d0749cbdc7342,25,56),(0x5fd486c5d965a00f2ab7fe,25,58),(0x5a27e848c0042ba922c706,25,62),(0x10d175245d91a843742f10,32,36),(0x372ff7d87680411211baee,32,45),(0x7040c2ea8bce6738b7446,32,47),(0x27c164cca670a68480bd74,32,58),(0x3f62b122373ca0cf80e2ac,35,35),(0x35812343a4058eb272459a,35,58),(0x7a26a30602db8baf0a32c4,35,62),(0x61eb9144463420d54358d0,36,39),(0x1684d27eeca8163a8c8c,38,43),(0x6a2498706a12297351e7c,38,57),(0x8b1e23c2125276c84da99e,39,45),(0x1bc8df029fe361ee4b8667,39,47),(0x68823da77e1cb5a8f66288,39,55),(0x157bca22f20be1377950d3,39,61),(0x2d86959a42549182b76ea0,39,62),(0x4fafc9cd26b2f36ada53,40,43),(0x29af72e621a9accaf5a13,43,45),(0x1a3536f362cff2ca3de1e,43,47),(0x6bf76f09907b56b42b311,43,51),(0x1d7f61da1477cbff1a358,43,54),(0x32bc32ea7d60c992610da,43,56),(0x63bcafd4c4b59ae8534c9,43,58),(0x18f080807e69da291d281,43,59),(0x174b599a421447272ec1d6,44,45),(0x6219a69fbfa8dd4896f0af,44,47),(0xd6aaaf5536008c68f5427,44,48),(0x6c0c275216bc43dedf99bd,45,54),(0x62e66e98c3360b6d08454,46,57),(0x133c8ecf2bfe0d97f798d9,47,47),(0x55cdce2624ec6b5c98a490,47,48),(0xae6faba44964be6bd6d841,47,54),(0x906922979008d5706f7731,47,61),(0xc5e2a187045293d0ac779,49,49),(0xab5d0db62c50ffd98ee81,49,52),(0x5ccf0ae09990f2985a7d6,49,55),(0x285ea1f60c03539e24b6c3,49,60),(0x55209e4ebf851f2374f6a5,52,53),(0x1b5e0a2306f2acc8b8f0fa,52,54),(0x685d8b69a00828002b97e3,52,60),(0x50ea872823d5cb1c2ced42,53,58),(0x492c5a3a3136fcdabed83d,53,62),(0x32e59f757586245e4104af,54,55),(0x67908c576e76a6f2154915,54,57),(0x722e21e59e8726b5869328,54,58),(0x4b381558a6da6e444a682d,58,58),(0xb11c1f1882f0bbdfe12b98,58,62),(0x2c2c799dd85a17daccd9bf,61,61),(0x77b602862d5d9ce68ddf91,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4525 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4525

namespace W113Vega13.C08.N4526
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4526.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xa12815a487e53c0e2b30,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x29db39f6156939bb05520,0x1001010200110,[.raw 2 0x1f77fd7 33 0x13d027d374b3002f72f112b07284b273220321f281e461d321c4616321504a61b]⟩,⟨2,0x155ab290542b4b3fa6f60,0x1002010101110,[.raw 2 0x1ff7757 10 0x13d020304012d020a04]⟩,⟨2,0x142e9a8988e15663194d0,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩,⟨2,0x4a4222a8f53f05389ff0,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x160c2327a56673e8a05d0,0x1200100111100,[.raw 2 0x1fdf55f 26 0x143d283a2837143628333c2f032b16110e10080f019b15013002]⟩,⟨2,0x51e0ca92a9f361eaee10,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x1e7278c1d89b21b38980,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x44d0e1d94d7ad8c21250,0x101201010011,[.raw 2 0x377ddf5 33 0x373d783a41363c3401dc2d372c012b232732240c1e5e1d3219021302ed1b013102]⟩,⟨2,0x17f4f020a331d57ab4ea0,0x110100011201,[.raw 2 0x35dfd7d 30 0x193c19394b374b361931322d062b01280a1f1e0e6403019617013d020604]⟩,⟨2,0x57eea525830a2f597e0,0x1001010201110,[.raw 2 0x1f77f57 31 0x13d02030432371930192f032b012a01290128322414200a1d0a190a156419]⟩,⟨2,0x2a3b82f4340bc2fb6f10,0x110100211001,[.raw 2 0x35dfd7d 30 0x643b01c83701c82f132b04286427281d461c2816461003db15013d020604]⟩,⟨2,0x56db48b3f98a3181bad0,0x101001210011,[.raw 2 0x377ddf5 29 0xa3d0a380a3705340a30052e0a2c012b0a23041e021902131919013102]⟩,⟨2,0xe96003a0cf99dc9e5dc0,0x110101010021,[.raw 2 0x35dddfd 10 0x12e022404013d020304]⟩,⟨2,0xaf3099cac530112f87d0,0x200101111100,[.raw 2 0x3fdd55f 31 0x1e3d0a3a05340f2f0a2d0f2c012b1220081f02180a063217013b0138013106]⟩,⟨2,0x914b71bb216e43fee9d0,0x1000121111100,[.raw 2 0x1fdd55f 10 0x1350224020606013b02]⟩,⟨2,0x996bd22b760bd613aa50,0x1002101111100,[.raw 2 0x1fdd55f 11 0x1934012b01261907013b02]⟩,⟨2,0x1da561fd78da206ce9aa0,0x1010210101100,[.raw 2 0x1df775f 33 0x13102373d783a41363c3401dc2d372c012b232732240c1e5e1d3219021302ed1b]⟩,⟨2,0xe89e90c96bd805668c0,0x110100210001,[.raw 2 0x35dfdfd 15 0x1937012b01291907013d0206020306]⟩,⟨2,0x46c792b8de883bada880,0x110100021110,[.raw 2 0x35dff57 13 0x13602193d012b012832061909]⟩,⟨2,0x141762895b8b643e3f110,0x1001010211001,[.raw 2 0x1f77d7d 21 0x193d012b012832031909013d0137012e022402060a]⟩,⟨2,0x66d88e2d53c528fe20e0,0x1001011211001,[.raw 2 0x1f75d7d 21 0x193d012b012832063203190b013d0137012e022408]⟩,⟨2,0x796d55555241149156c0,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x1d658383067f9a97cfd0,0x1001010120001,[.raw 2 0x1f777fd 13 0x193d012b012819070136020604]⟩,⟨2,0x2a3b82f4340bc2fb6f10,0x11010200111,[.raw 2 0x3d77fd5 25 0x193d143b0f2d012b14270820021c021b081608152d15012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4526.length) := [(0x434e7e8566059a932740,3,38),(0x8da5349adbd6b7b2be40,3,40),(0x9daf338f5305a54448b0,3,42),(0x30539eb7ca3757798b40,6,42),(0xa149a8d55bf2bcabb980,13,45),(0x1772a13dafd8982456b00,13,58),(0x8357ad980694081013a0,14,25),(0x2066f991363c3b8182ff0,14,48),(0x9c9b44fb307e30be698,15,43),(0x11e046474b6375a759100,15,47),(0x1aadd9b126d8ad0e56320,15,52),(0x2abdb1237843f685dd870,15,55),(0x4e8cf9194e44ca06b4ae0,16,58),(0x6a21cf21b698352071f40,17,47),(0x5821d94e7639ef9db340,18,43),(0x20f78fe2e25ed2225c880,18,61),(0x523677827d23acb855e50,20,49),(0x176ea9e38640d64458850,20,57),(0x29f7efcc4242d04e5cf40,21,58),(0x864aefe9cb2e90f7ee20,22,58),(0x19e0675a408e79215c600,23,49),(0x37026266106c1f6ad18a,24,43),(0x3c54eb27d73755056b960,24,52),(0x2eb28209ee4c8e30b4d50,24,55),(0x5f91eb20a3a320413dfe0,25,45),(0x37fb40dec9bbc2f9fde50,25,57),(0x47dbdcf4dea7d4ca31860,26,47),(0x17064ec45cb491a2ef4f0,26,58),(0xd94bceeb4d212f8da630,26,61),(0x149813d713aa81eda5e00,29,29),(0x676efdba7e86dd67c2370,29,45),(0x6a76399bc2f1ffda44a30,30,45),(0x25832d53144e7b2922800,30,49),(0x21b834cbe8841badf4dc0,30,55),(0x7439a9bf3fd3ffd006e0,31,32),(0x4827a0e1b81cf1efa9080,32,36),(0x57a4a13889dab850fe810,32,45),(0x1a0336b65fffc7dc52180,32,47),(0x3054336ea72ec637e8680,32,58),(0xb508e123817f0f13bfa,33,43),(0x1750e7764094af8d3328,38,43),(0xbd27bd11f7020e814a0,38,45),(0x1c773d81d3841475cbd98,38,47),(0x1887a05b660c3fd1541b8,38,48),(0x26c38ddaef1add73529d8,38,49),(0xf4eb47e7f0e3631b7b30,38,52),(0x2e763b85c9382e917608,38,55),(0xf59272f962497ebc7ba8,38,59),(0x16eed144281060938cc3,40,43),(0x4bdceb4af47c2a1e6960,40,48),(0xb39cb9411506e65b138,40,55),(0x4c0b8a34b90434026a40,40,59),(0x974ec5127856277575b,42,43),(0x10ffe566c9a23911b9d8,42,47),(0x1d9a99ed2e34be7877a0,42,49),(0x77fed5feae87c8439618,42,55),(0x4dc4317f3c37ccde4650,42,61),(0x935e629c27c6954ef8e,43,43),(0x45a26ce450802559e5f,43,45),(0x5577033cc9053e4c2ee9,43,49),(0x8aeee87e0b09315f7bc2,43,55),(0xeabf325fa7fe3b5a61da,43,58),(0x8d4e2a5408d881107ab8,43,60),(0x16fa9ca1f67cbd0f50ae8,45,46),(0x6a9a2a6fd06c41c5f34e8,50,58),(0x217fa680c55aa6580b68,52,60),(0x82b37333eae79a536f20,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4526 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4526

namespace W113Vega13.C08.N4527
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4527
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4527.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xb3bb6719929b41e85e8ec,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xabfb74ef962881766d624,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩,⟨2,0x4978cea0f31965866b768,0x1201001010011,[.raw 2 0x1f7ddf5 31 0x13802323c4b3b193a0196374b31052b012a012803263c1e1e180a0f029319]⟩,⟨2,0x70ca59561e189e3cc778,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x4b71f0991f38d631f9c1c,0x2010110101100,[.raw 2 0x3dd775f 6 0x13102013802]⟩,⟨2,0x4757b617e16646935f760,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x7a1ed3fa831ad882afce8,0x200100111100,[.raw 2 0x3fdf55f 32 0x693c1e3a5a372d362d3505344b334b2f042b32271420021801a0190130020c04]⟩,⟨2,0x737a58f56763799864b04,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x58499958396e3562a8aac,0x101020010011,[.raw 2 0x377fdf5 37 0x2ca3c01f53b053801cd36503550334b2f052c0a2b321922181210120f039f1b0131020604]⟩,⟨2,0x1ba750f0855614de1f5f4,0x1002110101100,[.raw 2 0x1fd775f 6 0x13902012e02]⟩,⟨2,0xce56df422018bd18fe74,0x101000210011,[.raw 2 0x377fdf5 35 0x3c3c783b783802a7375a3623341933192c052b0a23081a6a19101801cd1b0131020604]⟩,⟨2,0x1bcf71de0554bf42eb49c,0x1000121111100,[.raw 2 0x1fdd55f 10 0x1350224020606013b02]⟩,⟨2,0x528d5ef3a201fd2b21454,0x200101111100,[.raw 2 0x3fdd55f 27 0x143c0a3a0a340a330a2f012b1020061e041802112d15013b020c04]⟩,⟨2,0xd0b4fdf3a9953c6b0f24,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xf0ac62643c4531269f28,0x1001210100100,[.raw 2 0x1f777df 14 0x13c0133013106012e0224020306]⟩,⟨2,0x1963f30ea48f8f4821018,0x1211010000011,[.raw 2 0x1d77ff5 27 0x13b020c04143c0a3a0a340a330a2f012b1020061e041802112d15]⟩,⟨2,0x8ac2f882893933805da90,0x110100201100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xfdfd0b7f899a6865a3fc,0x110101201100,[.raw 2 0x35ddf5f 29 0x1370206044b3b4b38062b01290196220a1a5a191e181e141e1002c515]⟩,⟨2,0x1a1facc5a3eeea091d31c,0x1001010210011,[.raw 2 0x1f77df5 29 0x4b3b4b38062b01290196220a1a5a191e181e141e1002c5150137020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4527.length) := [(0x2259827b4bc0d0c3edfe80,3,13),(0x18d0ede900d3646d220b08,3,20),(0xb48d9236de9de67e33120,3,29),(0x183eb732905eeba98bd5c,3,38),(0x91131ca171acd1d995ac,3,40),(0x4317664afddb7b59436fc,3,41),(0x635dd7146d3d9176a1e78,6,40),(0x7337fcb1d1a33d9ad4e44,15,47),(0x342b5cd67511d1371c82a,16,43),(0x165b53e3ba6ccaff1992dc,16,47),(0x1af3c46398542b1afe4e90,16,55),(0xd93fd1f50587437eb882,18,43),(0x14ae7d98c866eeb78a64,19,43),(0xbe4a2d2704e7365dab04,19,47),(0x11ec0e05e03d2209dcc8be,19,52),(0x453505ded724fe94db8a,20,43),(0x400c94e3cdf806fb8c6454,20,49),(0xd5c21d7b2f32e8b7007a2,20,52),(0x2a53aaa1d5119f4f1cea4,20,60),(0x10601bdba6838b208fd9f4,21,49),(0x5a46c91b6f4ef33f19890,21,58),(0xba9111818d57816d3130,22,43),(0x18b4473cff8a33b5dae8,22,49),(0x181b2c45d5e56bb8fae9e,23,43),(0x8f19bc82055fef34bca5a,23,52),(0x40eed3134818f4b8d55d8,24,25),(0x22a35491c3c708efa16f38,24,35),(0x2fcd383f0629ca7ae91de,24,43),(0x109c0567ac1c6466d1cd7c,24,44),(0x90bbd5f9c403fb2531c4,24,47),(0x235444c45b7c6a0d2acb30,24,49),(0xf021e2581739bfa2b7124,24,52),(0xa48416bcd83c0482ee650,25,47),(0x10ba1c474f224594d29190,25,55),(0x33eae4592250272c229ff8,25,60),(0xfe241ebd6a19a4e2538e,26,43),(0x7819d4d8de9dee084eedc,26,47),(0x1e1db302ea8c38754592c6,26,52),(0x14326b026b409476f9f028,26,60),(0xf5bc53e6983d2bdf27a7e,27,52),(0x237e83526dbb780a9b75e,28,43),(0x73a9f6b3ba7330dd158fc,28,52),(0x629171d75c6fefc5f3336,29,52),(0x17ed2300479bf50b63ee8,30,43),(0x2d5487b147b170e2fc5ca4,30,49),(0x2946d073cdc415878bf1f4,30,52),(0x499ba2358e95ff06c05ef4,30,55),(0x2a80462f565d75fc433eb0,30,60),(0x269249c045c8a30476ee6,32,43),(0xc2f7cca950585c16d24,32,45),(0x23a2573ffd5cb30692e058,32,47),(0x16cadb6f822c6afc4cec34,32,60),(0x12bac3c853e7de072321dc,33,55),(0x6cd3f3a1ac552370d1a4,33,60),(0x2a68fcb4dbd58454d9368,38,60),(0x51be1b7ffdc0b9285122,40,53),(0x3c36d9d02ae9e1fd6b948,40,54),(0x3f0402bb90b159d74830e,41,60),(0x2d044e54b27ad0bf7f65,42,43),(0x27e00368f3070c273b96,42,47),(0x6062e7a81b0e5148808c,42,49),(0x2c134c661d7488fdef1,43,43),(0x3308e90a251400f4afd40,47,51),(0x16ac1698a6eb6380d5295f,48,54),(0x30809ba43f29afb6feeab0,51,55),(0x1daec9c796accc27efd49c,52,52),(0x348f844334331d746a60c9,54,55),(0x15f18720c20f5ca1fa0f4f,54,56),(0x38cb5958401183840c5c5b,54,60),(0x1a9a611eadc7176f9b78a2,55,58),(0x1763c9c38ada9b238530fa,56,56),(0x42855756dfb7ce5f98acb6,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4527 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4527

namespace W113Vega13.C08.N4531
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4531
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4531.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2e9a0,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,70062,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13802012d0223020c020108]⟩,⟨2,50880,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,97870,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013802]⟩,⟨2,30613,0x110100201100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩,⟨2,178,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,83696,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,0x40616,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13b0133012f06013002]⟩,⟨2,6261,0x1001101110200,[.raw 2 0x1f5d5ff 17 0x193a193419331930012b0126320d013b02]⟩,⟨2,22170,0x110010001211,[.raw 2 0x35f7f75 17 0x13b02193a193419331930012b0126320d]⟩,⟨2,0x2ca1e,0x210010001111,[.raw 2 0x3df7f55 10 0x13b0201330130012f06]⟩,⟨2,873,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4531.length) := [(2603,0,0),(5321,0,1),(5009,0,2),(4874,0,3),(5173,0,4),(5031,0,5),(5167,0,6),(5047,0,7),(4965,0,8),(5220,0,9),(5116,0,10),(5154,0,11),(5377,0,12),(2771,1,1),(5010,1,2),(4573,1,3),(5194,1,4),(4760,1,5),(5526,1,6),(4886,1,7),(4838,1,8),(5327,1,9),(4935,1,10),(5451,1,11),(5558,1,12),(2593,2,2),(5271,2,3),(5048,2,4),(5222,2,5),(4904,2,6),(5172,2,7),(5166,2,8),(5047,2,9),(5165,2,10),(5057,2,11),(5122,2,12),(0x279696,3,3),(5010,3,4),(5484,3,5),(4609,3,6),(5387,3,7),(5420,3,8),(4818,3,9),(5326,3,10),(4756,3,11),(4587,3,12),(21396,3,13),(0x1e353f,3,14),(0x1abff6,3,24),(0x2f7e8,3,25),(0x429bc,3,31),(0x26c610,3,47),(0xd9c29,3,54),(2588,4,4),(5146,4,5),(5292,4,6),(5128,4,7),(5138,4,8),(5127,4,9),(4963,4,10),(5121,4,11),(4920,4,12),(2652,5,5),(4548,5,6),(5200,5,7),(5203,5,8),(4934,5,9),(5415,5,10),(4847,5,11),(5064,5,12),(3004,6,6),(4802,6,7),(5026,6,8),(5521,6,9),(5117,6,10),(5375,6,11),(5348,6,12),(59151,6,47),(2589,7,7),(5226,7,8),(5007,7,9),(5377,7,10),(4909,7,11),(5032,7,12),(2660,8,8),(5012,8,9),(5289,8,10),(4909,8,11),(4782,8,12),(2609,9,9),(4898,9,10),(5378,9,11),(5133,9,12),(2414,10,10),(5114,10,11),(4497,10,12),(2648,11,11),(5687,11,12),(2718,12,12),(48404,12,43),(0x2c4437,12,54),(0x12e6f3,12,57),(7254,16,43),(0x565cd,16,52),(2083,18,58),(93742,19,52),(28169,20,43),(0xe6ed0,24,35),(0x26ded,24,55),(0x4a608,24,57),(0x63b88,25,35),(4258,25,43),(0x48d39,25,52),(60375,25,55),(0x83305,25,57),(9315,29,43),(0x5c907,29,52),(0x2e37f,30,48),(86195,30,52),(11455,32,47),(76225,34,43),(0x4279b,34,58),(0x36f2eb,35,36),(0xa633b,35,45),(0xe72b5,35,47),(0x903ae,35,49),(0xa1ef1,35,50),(0x220be,35,52),(0x199276,35,59),(50963,36,43),(0x1a75e0,36,54),(0x6fb92,36,55),(35469,37,52),(0x249eb,39,48),(73579,39,56),(31175,43,45),(94801,43,47),(71727,43,48),(2717,43,51),(83695,44,56),(0x182d12,45,46),(0x44400,45,58),(0xbe493,46,47),(0xada93,46,59),(0x2ff07,47,47),(0x9fc5c,47,52),(0x28250,47,54),(0x1736c0,47,55),(50914,47,57),(0x56fac,48,48),(0x16cc84,48,52),(0x1bfb3c,48,54),(0xc4dfc,48,56),(0x15004d,48,59),(0x857d3,50,58),(0xfd391,51,52),(0x565f1,51,55),(0x27f91,52,52),(0x17158b,52,55),(0x66300,52,58),(0x108afa,54,55),(0x14bb41,55,56),(0x93d56,55,58),(0x314ec,56,56),(0x810ec,58,59),(10986,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1117,![8,4,3,-5,-15,17,10,13,1,-13,-40,18,-31]),(1661,![8,5,10,-5,-11,17,-40,2,-18,-11,-15,9,35]),(1056,![11,36,-9,-40,2,-25,40,-17,-18,21,-18,27,32])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4531 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4531

namespace W113Vega13.C08.N4532
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4532
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4532.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,59769,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x13b020132012d012706]⟩,⟨2,0x18caa,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13b02013202]⟩,⟨2,0x20ebb,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,23954,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,60418,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13802012d0223020c020108]⟩,⟨2,11753,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013802]⟩,⟨2,0x30d1b,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,73279,0x110100201100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x20381,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,13631,0x110210001111,[.raw 2 0x35f7f55 10 0x132012d012706013b02]⟩,⟨2,0x20b38,0x2110010001111,[.raw 2 0x35f7f55 6 0x13202013b02]⟩,⟨2,40445,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,14486,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4532.length) := [(6007,0,0),(12452,0,1),(12854,0,2),(12537,0,3),(12072,0,4),(12193,0,5),(11835,0,6),(12402,0,7),(12306,0,8),(12174,0,9),(12395,0,10),(12230,0,11),(12425,0,12),(5710,1,1),(12568,1,2),(12337,1,3),(12710,1,4),(12461,1,5),(11561,1,6),(12654,1,7),(12400,1,8),(12174,1,9),(11909,1,10),(11694,1,11),(12529,1,12),(0xb0e48,1,58),(5906,2,2),(12226,2,3),(12710,2,4),(12031,2,5),(12769,2,6),(12010,2,7),(12138,2,8),(12198,2,9),(12487,2,10),(12662,2,11),(11889,2,12),(6317,3,3),(12123,3,4),(12287,3,5),(12119,3,6),(12309,3,7),(12288,3,8),(11751,3,9),(12763,3,10),(12937,3,11),(11955,3,12),(0x35eea,3,13),(0x83379,3,14),(0x26c13,3,15),(0x4fef1,3,17),(0x1c03f,3,24),(0x4b879,3,35),(3003,3,38),(9178,3,40),(0x31c66,3,45),(0x4f14d,3,47),(0x45e42,3,51),(0xe1228,3,53),(0x174fbb,3,58),(6050,4,4),(12370,4,5),(12341,4,6),(12248,4,7),(12245,4,8),(12350,4,9),(12139,4,10),(12192,4,11),(12241,4,12),(6107,5,5),(12762,5,6),(12276,5,7),(12348,5,8),(12712,5,9),(12341,5,10),(12286,5,11),(12475,5,12),(6117,6,6),(12911,6,7),(12537,6,8),(12623,6,9),(11450,6,10),(11595,6,11),(12462,6,12),(6078,7,7),(12277,7,8),(12268,7,9),(12477,7,10),(12796,7,11),(11905,7,12),(6156,8,8),(12401,8,9),(12378,8,10),(12457,8,11),(12308,8,12),(6421,9,9),(11857,9,10),(11738,9,11),(12721,9,12),(6348,10,10),(12499,10,11),(12538,10,12),(6253,11,11),(12103,11,12),(6481,12,12),(49082,12,43),(0x17283d,12,54),(11498,13,43),(99832,14,54),(3740,16,43),(3596,18,43),(0x89762,20,35),(2787,20,43),(5954,23,43),(0x2f13f,24,35),(27020,24,43),(92456,24,47),(0x7b40b,24,52),(0x2b33a,24,57),(0x52689,25,35),(45136,25,52),(0x18ca4,25,55),(14902,29,43),(9759,31,43),(0x44f5e,31,55),(0x2c877,31,59),(0x1c42ee,34,35),(0x3b3105,35,45),(0x3dcd7f,35,50),(0x14ac1e,36,54),(0x38243,39,47),(272,40,43),(49804,43,47),(28997,43,54),(0x1ea56,44,47),(0x50d29,45,47),(0xd013d,45,54),(79535,45,55),(0x3d8c6,45,57),(0xfc282,45,59),(0x2d20f,46,48),(0x3c241,47,48),(0x748e0,47,52),(0xbb369,47,53),(0x679c6,47,54),(0x62214,47,55),(0x361c2,47,56),(0x1096d1,48,54),(0x3bc2d,49,54),(0x8cbfb,50,54),(23668,52,52),(0xae013,52,54),(17027,52,56),(0x7fdc9,52,58),(74886,52,59),(88008,53,59),(0x196f43,54,55),(0x10e737,55,56),(0x60c51,55,57),(0x46b07,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(616,![11,10,-11,0,-5,-3,-25,-20,-5,5,26,0,40]),(59766,![2,4,-4,0,-2,2,2,0,2,-2,2,-1,-3]),(93120,![1,1,1,-1,0,0,-3,-2,-2,1,-1,2,4]),(539,![7,10,7,-6,-2,1,-27,-16,-15,7,-5,22,40]),(60832,![1,4,-3,-1,0,-1,4,-3,-1,1,2,3,-1]),(1169,![13,40,-28,-7,-2,-12,36,-27,-7,6,22,26,-9]),(86244,![1,0,1,-3,-2,4,0,-1,0,-2,-1,0,-2]),(138,![11,5,7,-29,-22,40,-3,-11,-1,-23,-9,4,-17]),(1141,![9,-4,7,35,-8,-14,-29,7,-2,-40,30,37,-23])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4532 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4532

namespace W113Vega13.C08.N4534
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4534
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4534.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x3f6a9b7b4d0350b7c5944,0x1002100111100,[.raw 2 0x1fdf55f 28 0x643b19374b3664341931192d022b022628180a0e320301c817013002]⟩,⟨2,0xa688ffa52994c6339f874,0x1101001210011,[.raw 2 0x177ddf5 37 0x643b733a01d236693401d72f0a2e5a2d052b0594235819018e13081101840e05a81b013802]⟩,⟨2,0x3c3a15e099d826e68bc8fc,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x262bd5221c27104175d068,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x85fd659963f44acda9a80,0x1000101112100,[.raw 2 0x1fdd5df 6 0x13902013a02]⟩,⟨2,0x15d7cfa7f172bbf9eb1140,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0x2abd54231645d15896148,0x110101021110,[.raw 2 0x35ddf57 10 0x136020604013b020704]⟩,⟨2,0x97db4d2aa174f1ccd5338,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13b02070401370206020106]⟩,⟨2,0x6adf394faa490e58c0368,0x1002100110100,[.raw 2 0x1fdf5df 8 0x133020130020304]⟩,⟨2,0x21411aafd27ad47706f7e,0x110111001112,[.raw 2 0x35d5f57 29 0x22a0129022801261e2101841f0a1e1e1a0a140a110a0d02ca17013b02]⟩,⟨2,0x4e68c589759dedb003254,0x110111021110,[.raw 2 0x35d5f57 10 0x1360207020606013b02]⟩,⟨2,0xcad8762f935a4ebef0a62,0x110111201110,[.raw 2 0x35d5f57 27 0x22a0129022801261e21018e1e1e1a0a140a110a0d02ca15013b02]⟩,⟨2,0x2da96ada67ce0c47e379bc,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xe6c84ea092acf87a64d64,0x20100111100,[.raw 2 0x3fdf55f 17 0x13b013902380136012e020b0130020c04]⟩,⟨2,0x159aaba7d04cee72d71fba,0x1001000210001,[.raw 2 0x1f7fdfd 27 0x13b02022a0129022801261e21018e1e1e1a0a140a110a0d02ca15]⟩,⟨2,0x194dc232676f700ae57a0,0x1001000110002,[.raw 2 0x1f7f5ff 29 0x13b02022a0129022801261e2101841f0a1e1e1a0a140a110a0d02ca17]⟩,⟨2,0xeaad2fbb994cd305c77a8,0x1001000111002,[.raw 2 0x1f7f57f 29 0x13b02030419390b2b012a03c2240a1f641e6e1b0a105a0e0a0d048d15]⟩,⟨2,0x1451bbf8beece6681c05d0,0x1001001110002,[.raw 2 0x1f7d5ff 34 0x13b0206043c3a0a3705360a3423330a320a2d042b301f0a1b06180414221001a01b]⟩,⟨2,0x47ef16f9972937a42ba98,0x1001010210011,[.raw 2 0x1f77df5 24 0x1963a019633062b01290a1a78193c1002c50f0137020604]⟩,⟨2,0x762461bbc27fcfbaf13c,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,0x9e675a49bf465300ecfb4,0x110100201100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x252b916834dbe6aefeb8,0x112011001011,[.raw 2 0x35f5f75 8 0x130020304013302]⟩,⟨2,0x6099664646f9943c18520,0x111010002011,[.raw 2 0x3577ff5 6 0x13a02013902]⟩,⟨2,0xa3b1478e628322b648982,0x1001000120001,[.raw 2 0x1f7f7fd 10 0x13b0201360207020606]⟩,⟨2,0x125c00e080ab344ebacd08,0x110211000011,[.raw 2 0x35f5ff5 30 0x130022404643b19374b3664341931192d022b022628180a0e320301c817]⟩,⟨2,0x50bbc5a1c4dd3187842a0,0x110211001011,[.raw 2 0x35f5f75 10 0x1300224020306013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4534.length) := [(0x206cb9e7d31cfbf7cdd608,3,13),(0x969b667a2c5e60d7e996c,3,38),(0xd653052bc723078cba008,3,40),(0xc47417267fc08b48e8920,3,41),(0x248c34694e1ff95128767c,3,43),(0x2b4783eb12599a8e9d571c,12,43),(0x165e4149b7b9030452b440,13,35),(0x2569930cff0ffbca64d738,13,46),(0x6df14704a48bf3af16e0e4,13,47),(0x2c4464a85280101d7b32c0,13,52),(0x56f0a3a74eb2e73f5c2b90,13,58),(0x1a59e193363251d7e70fb8,14,14),(0x1490279ef9d8a07fe912d0,14,25),(0x22c403a2a581a8090e0c44,14,52),(0x19db0faa871792e1b7310,15,59),(0x624433d1a4a6cbbc55390,16,16),(0x273038bc48c834dd532194,16,54),(0x1ee66ec2711a6a0e770f94,16,55),(0x26baf45237b7cd285a8cc,17,47),(0x4613fca96f5f25ff075208,17,52),(0x4f55e5b3da5614922c890c,18,54),(0x16f93b9e0416203640bdc0,19,47),(0x23a9240a0b57ad2b61a75c,19,52),(0x2b21dd1b1f185a78247b48,19,59),(0x1f70f37d386f46cbf2cdc,20,52),(0x2897b2ade71351bcddcf24,20,57),(0x1964eae327919d08c6668c,21,58),(0x890125b21abf3d928c92c,22,50),(0x7eb4ee0dc23fa4b845aa4,23,52),(0xc9f9ff22a6703cc911c00,24,24),(0x4269768383d8e6c4d29b0,24,43),(0x25fbeacdb3f16445311950,24,56),(0x172de5436fdf1269815e24,24,57),(0x12b89370990115fe0290a0,25,25),(0x1170bbe2b3ed0c3b6c208,25,38),(0x11d887d4d312d81fea698c,25,47),(0x7e3673e6ca26323466bfa0,25,58),(0x3cdeff823e8424a25cd86c,26,47),(0x2756e2160f6b4453b82148,26,52),(0x5f9c847d65fc45e168920,26,58),(0x4ebe5b076763006081511a,26,59),(0x151329966e3f3ae4d55fa8,29,29),(0x1a210bd4663f47b8634c8,29,45),(0x4cc151a3727a8810921cf0,29,46),(0x14f8765c2fc5350f8fe06c,29,52),(0x22ef2e1a88a53e0516a668,31,56),(0x9aacfeaa6db9c1a4a4ff28,32,47),(0x17fd1acd4263cecfcf4180,32,54),(0x183a8135894af11b04bffc,33,54),(0xadcd5bebc90f8cb33c7a4,33,59),(0x3b59d817a480b204ebfb4,38,57),(0xe5445bcc9ea831f7825a1,38,59),(0x44890f01a77556e704fcc,40,54),(0x174583641e98e71546312,40,57),(0x9ff96ebdb3ab84364c6e6,41,57),(0xd085db3c68123a4772f41,41,59),(0x1245d503603616fe7d1b68,43,45),(0x3135e36f49caccdcbf8ca,43,47),(0x1700eca1459c41d6fb744,43,50),(0x32f048e761e788c8e5012,43,57),(0xe79be3325d3aab91dfaa2,43,59),(0x591efb70853933992ea206,47,54),(0x1e2f3d116b6c247653088c,48,48),(0xf9fb7463aa0de1d137bcc8,50,50),(0x70e88d20e1aff7db92286,52,52),(0x429ebc812590324264a14c,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4534 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4534

namespace W113Vega13.C08.N4536
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4536.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x7f139ff31e3da1359d7828,0x110101001120,[.raw 2 0x35ddf5f 22 0x13c0201963a019633062b01290a1a78193c1002c50f]⟩,⟨2,0x8244a0c923788bac3b64f6,0x110201001110,[.raw 2 0x35fdf57 27 0x13c02323a32333231322d022b012a012832241e190a180a106417]⟩,⟨2,0xbff47c78198932b0965f6c,0x110101001210,[.raw 2 0x35ddf77 11 0x13c021935012b012a1907]⟩,⟨2,0x1727d269186a850baa384d6,0x110100201100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x647821af769448a5adc48c,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,0xf1d7d94f27c7aa73228c6,0x101201010001,[.raw 2 0x377ddfd 19 0x12d02193c1e31012b02210c190c140c103c0f]⟩,⟨2,0x2e1ac40b1b3204b35952dc,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x794ee553682ec2babf05ee,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x213c791bb4d23c9d599734,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0x116f91e9746511c5b70e25e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x8379787c304a70976f60f2,0x101101010002,[.raw 2 0x375ddff 29 0x12d02283c1e3723322831052f022b0a23021f1c191416021504105a19]⟩,⟨2,0xbc1efa1a12d20b962790fe,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x727b60afed5c9579d4326a,0x111021000011,[.raw 2 0x357dff5 8 0x130020135022404]⟩,⟨2,0x968e2ccbf2216a404d8bf0,0x1100101211000,[.raw 2 0x17ddd7f 31 0x12f022d3c283a2d3832330f30022b012a05273223021a10190216080e371b]⟩,⟨2,0x81d4c073e0623a0b99cb46,0x110101020011,[.raw 2 0x35ddff5 11 0x193c012b01291907013502]⟩,⟨2,0x342f3783906129cb1ffe1e,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x2b2b905f0026c6ff655634,0x1001010121100,[.raw 2 0x1f7775f 11 0x13502193c012b01291907]⟩,⟨2,0x65c4e3769e57422236b7c4,0x1001010110201,[.raw 2 0x1f775fd 11 0x1935012b012a1907013c02]⟩,⟨2,0xc018df6053b5125a62f28,0x110211001011,[.raw 2 0x35f5f75 29 0x4b3c4b3a19313230192f012b0128019624141f14190a17019617013302]⟩,⟨2,0x31b9d14b816fb72e8d3d74,0x1010010101112,[.raw 2 0x1df7757 29 0x283c1e3723322831052f022b0a23021f1c191416021504105a19012d02]⟩,⟨2,0x7a30e6949ac71343d01216,0x11010200111,[.raw 2 0x3d77fd5 31 0x2d3c283a2d3832330f30022b012a05273223021a10190216080e371b012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4536.length) := [(0x89a4c4a74cc98a7eae7f18,12,38),(0x8a0a9cba35a46ba396d5dc,13,14),(0x41e7f37fdaeebdf05a7728,14,19),(0xb5e81355576e0557d33528,14,22),(0x8f6a91760c627cb7d2f088,14,29),(0x2234c4b25013061b65728,14,41),(0x10c5d88e53760df7835a52,14,43),(0x13d8d1a935adae4d6bd37a,14,58),(0x20a8c0b15bf2f4da8ee956,15,43),(0xd1f8ed01d3b2243f1a6d2,15,47),(0x3513fac06c07ad126ca9724,15,55),(0x32c552a8c3d5fe0d6c43968,16,35),(0x7faccae7f3bdc9d6ec3b92,16,50),(0x6e6a305b7ff8ba9b281ae4,17,18),(0x5be3d29ab6f2a8aaabd3e,17,43),(0x763fa0c22a45d09568e130,17,47),(0x3e72dde9400a39367059ae,17,51),(0x459d2b99adc0634f21749c,18,24),(0x1028dd06ed9d4c8bede098,19,43),(0x814f01bc9add6d3c61c730,20,21),(0x3b106fad10eb9ff62bda40,20,43),(0x2b03c5e8f418fc6e914db48,20,56),(0xc51b8b8888136fa534292a,21,58),(0x578b63f5f49aea2df23e04,22,22),(0x5398816b73dae10b7337b4,22,24),(0x8b49879f185143b5b1efa0,22,58),(0x13429474853dd4a0772c20,23,24),(0xaca4c26efe0bcb0ae7934,23,43),(0x15fde074788dd5041bf2798,24,24),(0xbad7e38d14f2d6dfcd09d0,24,25),(0x3fe46336fc5722f15ded2,24,42),(0x19a9b10dc2b9a1335b293a,24,43),(0x1ea0ba7f404f94d63fdccf2,24,52),(0x8fce3cc631ef3370d57d68,24,56),(0xcf79013b0a81e7d581d818,25,25),(0x27da06e476d65587442d90,25,42),(0x217e8471e857e62ca0650c,26,26),(0x1f3c9b465eb8321e624400,26,43),(0x862cb5431211cab77684e0,28,45),(0x92cd72cf3892289f88d026,29,57),(0x1d402b4bb3a68ceb6882c8,29,60),(0xf6e433cf11135c62e4824,30,45),(0x47ed5fcdb0368cbd7eba4f2,31,55),(0x809fe664f30612a8bc744,33,43),(0x2b2db1d43198c938666ba1a,33,60),(0x14a3d337ba8de272c76950,35,41),(0xd7c10323518ed47d55b116,36,38),(0x6e8b85c84499d1aa39821,38,45),(0x3bac905c1422010f11ddeb,38,47),(0x2f8ef921fc20de7a5b0956,38,49),(0x1061d1ebc04d3946c5e24a,38,52),(0x856a8c00ee82dfe2b7dd5,38,55),(0x5333712de8dac5412199e1,38,58),(0xa45ef611899c2445742d5,38,60),(0x5a32ac8f025774be173f3,40,43),(0x23a1d08f8e2b22dc5e5730,40,45),(0x3722caa7ea6587864e236e,40,48),(0x901d8028a2665a5ab257,40,56),(0x15bed523a372ac35ffab8a,40,58),(0x32ccb3fedf323348a77e2,41,43),(0x1ef4f3c5b62db41df9f0b5,41,56),(0x213ad25e71b6846d3614be,41,57),(0xa4d8dfdee519fb91543440,41,60),(0x917ca5a040d3b54f1ddd,42,43),(0x606057214b57e736f89cc,42,45),(0xccbd1dd45c2d0efabe0,42,47),(0x4afba0c07b977def5021c,42,53),(0x2116afb763e0896eb59f75,42,56),(0x26338882f935bc1734f631,42,60),(0x432d715b0064ce0279d3a,43,43),(0x568ddcdeaa32f1bc949cdff,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4536 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4536

namespace W113Vega13.C08.N4537
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4537
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4537.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x11c04507,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x7e6311e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0xc7dba97,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0x459976c,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13802012d0223020c020108]⟩,⟨2,0x4a3cf3,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,0x6356ef,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013802]⟩,⟨2,0x96c2966,0x110101021110,[.raw 2 0x35ddf57 13 0x13b01390136012e0209013c02]⟩,⟨2,0x1eda6e7,0x110121001110,[.raw 2 0x35ddf57 6 0x13b02013c02]⟩,⟨2,0x5159da7,0x1001020110001,[.raw 2 0x1f7f5fd 6 0x13c02013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4537.length) := [(0xa1f2a,0,0),(0x143e14,0,1),(0x143ba5,0,2),(0x143ad7,0,3),(0x143b9c,0,4),(0x143ace,0,5),(0x143e7e,0,6),(0x14383e,0,7),(0x143915,0,8),(0x14389b,0,9),(0x143f4f,0,10),(0x143d34,0,11),(0x143dc1,0,12),(0xa1e88,1,1),(0x143cd5,1,2),(0x143ba5,1,3),(0x1438dc,1,4),(0x143f66,1,5),(0x143e70,1,6),(0x14395e,1,7),(0x1435d3,1,8),(0x143825,1,9),(0x143e3d,1,10),(0x143c76,1,11),(0x143e45,1,12),(0x2912a2f,1,55),(0xa1df1,2,2),(0x143ac0,2,3),(0x1439d1,2,4),(0x143b70,2,5),(0x143f51,2,6),(0x14395f,2,7),(0x143b3f,2,8),(0x143b36,2,9),(0x143dc2,2,10),(0x143cbb,2,11),(0x143b42,2,12),(0xa1d27,3,3),(0x143b97,3,4),(0x143a28,3,5),(0x143ca7,3,6),(0x143ba5,3,7),(0x143ebb,3,8),(0x143d00,3,9),(0x143a40,3,10),(0x143bc9,3,11),(0x14385a,3,12),(0xc901387,3,43),(0xdc0bbe5,3,49),(0xa1db2,4,4),(0x143d2a,4,5),(0x1439da,4,6),(0x143e9a,4,7),(0x143c75,4,8),(0x143d7b,4,9),(0x14389d,4,10),(0x143ac0,4,11),(0x143a03,4,12),(0xa1e8a,5,5),(0x143b46,5,6),(0x1437e9,5,7),(0x1438a8,5,8),(0x143aa1,5,9),(0x143eb5,5,10),(0x143c86,5,11),(0x143d1a,5,12),(0xa1d50,6,6),(0x143c16,6,7),(0x14394b,6,8),(0x1435b3,6,9),(0x143a47,6,10),(0x143d82,6,11),(0x144007,6,12),(0xa1dac,7,7),(0x1440e6,7,8),(0x1440a1,7,9),(0x143d01,7,10),(0x143946,7,11),(0x14377d,7,12),(0xa201f,8,8),(0x143fd6,8,9),(0x1438f6,8,10),(0x14380f,8,11),(0x1439cb,8,12),(0xa1f8d,9,9),(0x14367e,9,10),(0x1439af,9,11),(0x1439e8,9,12),(0xa1b44,10,10),(0x143e6d,10,11),(0x143d3e,10,12),(0xa1dec,11,11),(0x143de3,11,12),(0xa1ce8,12,12),(0x5dbf035a,12,35),(0x9b81c24,12,43),(0x342aa31,12,50),(0xa35cb514,12,53),(0xc3a7a901,12,54),(0x2490fe7b,12,57),(0xc05e9a37,12,58),(0xebbdbe4,13,47),(0x1c2e6944,14,52),(0xf0e41a2,15,58),(0x47fa5c8,16,58),(0x196a050,17,43),(0xed17480,17,47),(0x2935ac65,17,52),(0x437602,18,43),(0x1099f84e,20,45),(0x2319626f,20,57),(0x761ef99,21,58),(0x1861b82c,22,52),(0x3982f06,24,43),(0x21f74140,24,52),(0x27c400c7,24,55),(0x3c9434e,25,35),(0xe4bcb85,25,47),(0x67a2297,26,55),(0x90235c8,27,47),(0xbd0af1,28,52),(0x6b0f735,29,35),(0x196b47b,29,43),(0x7b77a6,29,45),(0x6dd37c3,30,55),(0x290f8,31,43),(0x2fbe4e2,31,55),(0xbe4ce7,32,47),(0x5eafbd7,32,52),(0x460df5,33,43),(0x6b11c85,33,52),(0x6a34c13e,35,36),(0x242599ff,35,49),(0x48d1d14,35,58),(0x6f24e5b,36,45),(0x9c935ce8,36,55),(0x1d8478e0d,36,57),(0x2924b34e,39,45),(0x3d166257,39,58),(40238,40,43),(0xf0cf25,40,47),(0x3b2c4ff,43,45),(0xff4e0,43,47),(0x20d0111,43,50),(0x6772ae8,43,55),(0x167c2365,44,47),(0x280d27e9,45,47),(0x80ce4e7,45,54),(0x8c4264,45,56),(0x1790ba81,46,46),(0x58df5614,46,47),(0xaeb364d,47,48),(0x760c9e87,47,53),(0x8045121,47,60),(0xabab8c1,49,52),(0x1f14a80d,49,54),(0x1d785a55,49,57),(0x5b962c1,51,52),(0x3f99cbf7,51,57),(0x205c2854,51,58),(0x3c5854cc,52,54),(0x2d9d8862,52,55),(0x12ccabc8,54,58),(0x55f3ef7a,55,55),(0xa73a19cf,55,59),(0x42fd93bc,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x979d8,![12,2,7,-5,-17,15,-14,22,1,-15,-40,11,-2]),(0x94148,![2,-21,22,-1,2,-15,-26,-11,-14,24,-6,22,40]),(0xc5327,![24,38,14,-12,-14,9,22,-30,-32,-40,19,24,23]),(0x29944,![10,1,14,8,-4,-40,14,5,28,-14,-3,6,2]),(0x20d3236,![0,2,-1,1,-1,2,0,4,2,-4,-4,-1,-3]),(0x5fa9c,![2,30,27,12,9,-29,-27,3,5,-33,-4,15,40]),(0xfc712,![0,40,-7,-32,1,-19,28,-33,26,-7,8,25,-27])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4537 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4537

namespace W113Vega13.C08.N4541
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4541
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4541.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2b199,0x1200100111100,[.raw 2 0x1fdf55f 12 0x13c0133012f020308013002]⟩,⟨2,82190,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13c0133012f060130020304]⟩,⟨2,0x208d6,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,3208,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,33580,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,98283,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,93730,0x10110201100,[.raw 2 0x3dd7f5f 34 0x138027d393236643419331e3201962f372e062b02b6232a1940131611320e02ed1b]⟩,⟨2,8423,0x1002100110100,[.raw 2 0x1fdf5df 8 0x133020130020304]⟩,⟨2,92759,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,88725,0x110010000112,[.raw 2 0x35f7fd7 11 0x13c021934012b01281907]⟩,⟨2,0x1a23c,0x210010000111,[.raw 2 0x3df7fd5 31 0x13c027d3919357d34193301fa2f642e192d042801261e181e11320302de19]⟩,⟨2,30796,0x102101011001,[.raw 2 0x37ddd7d 10 0x12d020304013a020c04]⟩,⟨2,37849,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,13518,0x1001101111002,[.raw 2 0x1f5d57f 11 0x1934012b01281907013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4541.length) := [(3806,0,0),(7097,0,1),(6583,0,2),(6651,0,3),(7596,0,4),(7172,0,5),(7277,0,6),(7101,0,7),(7182,0,8),(7239,0,9),(7169,0,10),(7229,0,11),(7086,0,12),(3562,1,1),(7260,1,2),(7263,1,3),(7115,1,4),(7075,1,5),(7088,1,6),(7140,1,7),(7113,1,8),(7084,1,9),(7098,1,10),(7096,1,11),(7121,1,12),(3693,2,2),(7396,2,3),(6579,2,4),(7257,2,5),(7236,2,6),(7258,2,7),(7269,2,8),(7242,2,9),(7262,2,10),(7256,2,11),(7283,2,12),(3681,3,3),(6635,3,4),(7246,3,5),(0xd007e,3,6),(7260,3,7),(7207,3,8),(7235,3,9),(7259,3,10),(7207,3,11),(7259,3,12),(0xd9bd1,3,13),(0x3f392,3,14),(0x40e79,3,23),(0x76f8e,3,31),(0x1e6af3,3,36),(0x1622ea,3,49),(0xd89e6,3,50),(3786,4,4),(7226,4,5),(7272,4,6),(7105,4,7),(7164,4,8),(7239,4,9),(7171,4,10),(7223,4,11),(7134,4,12),(3563,5,5),(7026,5,6),(7079,5,7),(7110,5,8),(7047,5,9),(7047,5,10),(7041,5,11),(7130,5,12),(0x10690f,6,6),(7082,6,7),(7045,6,8),(7051,6,9),(7048,6,10),(7008,6,11),(7060,6,12),(0x62337,6,31),(0x19f73,6,55),(3569,7,7),(7097,7,8),(7086,7,9),(7120,7,10),(7114,7,11),(7111,7,12),(3536,8,8),(7081,8,9),(7099,8,10),(7051,8,11),(7092,8,12),(3515,9,9),(7062,9,10),(7066,9,11),(7085,9,12),(3544,10,10),(7086,10,11),(7075,10,12),(20476,10,43),(3506,11,11),(7075,11,12),(0x4530b7,12,12),(0xedb8a,12,54),(5002,14,54),(0x9bef5,14,58),(7485,15,43),(8298,16,43),(0x61e1d,16,52),(0x350c9,17,52),(6334,18,43),(3817,19,43),(49480,20,43),(0x910da,20,47),(0x2ae80,20,52),(0x50ca2,22,47),(0x2301f,22,52),(0x11cd62,24,35),(70632,24,52),(55107,25,25),(760,25,43),(0x2291b,25,47),(4310,25,56),(41247,26,47),(8776,28,43),(33961,30,52),(44834,31,55),(0xafe8e,32,47),(0x4c8fc,32,52),(0x36518,32,57),(18176,34,43),(0xebd22,34,47),(0x206bae,34,52),(74045,35,43),(0x50827,35,45),(0x1f12dd,35,47),(0xa0f30,35,56),(0x6e8e0,35,57),(0x2b6ba8,35,60),(0x2893ba,36,55),(0x7eb12,36,60),(1227,41,43),(3335,43,46),(36915,43,47),(0x1b2d8,45,55),(0x2bc78,47,47),(0x74e06,47,49),(0xb1dcc,47,51),(0x5e9d6,47,54),(0xd9db5,48,54),(0x20a717,49,58),(74408,51,52),(0x1c37d,52,52),(34430,52,55),(0xe386f,52,58),(0x55061,53,56),(0x5a398,53,57),(0x472f2,54,55),(0xa63e9,54,57),(0x22ac0,55,55),(0xf921e,56,56),(0x5e3b5,56,58),(0x3d258,56,59),(0xe2f6d,56,60),(0xc8471,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(60537,![2,1,1,0,-2,1,2,2,-1,-2,-4,2,-3]),(0x4ba04,![0,1,-3,0,0,0,2,-1,2,2,1,0,-4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4541 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4541

namespace W113Vega13.C08.N4542
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4542
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4542.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2a9aa,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13c02013b02]⟩,⟨2,33795,0x1002101111000,[.raw 2 0x1fdd57f 33 0x13c02323b2d3a018239463723360f340a332d2d022b081f161a14182e0e01dc1b]⟩,⟨2,0x1d605,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,78586,0x10110201100,[.raw 2 0x3dd7f5f 34 0x138027d393236643419331e3201962f372e062b02b6232a1940131611320e02ed1b]⟩,⟨2,38096,0x1001100111200,[.raw 2 0x1f5f57f 8 0x133020304013b02]⟩,⟨2,53707,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,96345,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,33560,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,1336,0x110012000111,[.raw 2 0x35f7fd5 6 0x13b02013c02]⟩,⟨2,0x1cad1,0x112010000111,[.raw 2 0x35f7fd5 33 0x323b2d3a018239463723360f340a332d2d022b081f161a14182e0e01dc1b013c02]⟩,⟨2,59331,0x110100201100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩,⟨2,71568,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,0x1da2c,0x1001010210011,[.raw 2 0x1f77df5 27 0x4b3c0196394b33062b0129281a5a193c1002c511013c013b013706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4542.length) := [(6677,0,0),(13746,0,1),(13867,0,2),(13890,0,3),(13486,0,4),(13804,0,5),(13430,0,6),(13736,0,7),(13838,0,8),(13744,0,9),(13675,0,10),(13632,0,11),(13951,0,12),(6800,1,1),(13629,1,2),(13814,1,3),(13772,1,4),(13472,1,5),(13456,1,6),(13574,1,7),(13444,1,8),(13874,1,9),(13927,1,10),(13716,1,11),(14133,1,12),(0x22b535,1,52),(0x9e4f8,1,57),(6825,2,2),(13235,2,3),(13795,2,4),(13625,2,5),(14301,2,6),(13495,2,7),(13661,2,8),(13597,2,9),(13658,2,10),(13731,2,11),(13038,2,12),(7186,3,3),(13778,3,4),(13660,3,5),(13028,3,6),(14092,3,7),(13630,3,8),(13514,3,9),(13765,3,10),(13322,3,11),(14139,3,12),(0x1dc6c2,3,47),(0x107b41,3,51),(0xa63aa,3,58),(6764,4,4),(13910,4,5),(13668,4,6),(13740,4,7),(13968,4,8),(13522,4,9),(13559,4,10),(13540,4,11),(13523,4,12),(6744,5,5),(13692,5,6),(13416,5,7),(13432,5,8),(13878,5,9),(13903,5,10),(13716,5,11),(13926,5,12),(6592,6,6),(13592,6,7),(13500,6,8),(14022,6,9),(13065,6,10),(14366,6,11),(14107,6,12),(0xce49f,6,55),(6758,7,7),(13420,7,8),(13920,7,9),(14283,7,10),(13544,7,11),(14205,7,12),(6676,8,8),(13902,8,9),(13881,8,10),(13754,8,11),(14054,8,12),(6680,9,9),(13437,9,10),(13674,9,11),(13053,9,12),(6531,10,10),(13725,10,11),(13736,10,12),(6882,11,11),(13129,11,12),(0x11fb35,12,12),(0xad3fdb,12,35),(0x2de91,12,50),(0x1ab60f,12,52),(0xd8595,12,53),(0x1ee919,12,54),(0x412ca6,12,57),(0x45a4f,12,60),(8752,13,43),(0x75cce,14,54),(64809,16,52),(4349,17,43),(14724,18,43),(17306,19,43),(45341,20,43),(0x62383,20,52),(14642,24,35),(1173,24,43),(0x448cd,25,52),(72533,25,55),(26436,26,43),(15748,31,58),(0x267357,35,45),(0x38d81,35,49),(0x214bd2,35,53),(0x334f69,35,57),(0x5f7cd,36,53),(0x5df9e,36,54),(0x9c090,36,55),(0xd0da6,39,55),(8617,43,44),(0x1d7a0,43,47),(2414,43,52),(43515,43,54),(28446,43,57),(24937,43,60),(0x65091,45,54),(50361,45,58),(0x239c9,46,46),(62697,46,57),(0x18b881,47,47),(0xfbfc7,47,49),(0x2e0d14,47,52),(0xa2434,47,53),(0xcfaf1,47,54),(0xdc90f,47,55),(0x3306e,47,56),(0x263f17,47,57),(0x9344d,47,58),(0xaf9a1,47,60),(0x399a9,49,53),(0x226d6,50,52),(0x85613,51,60),(0x6e941,52,52),(0x11651e,52,53),(0x1a8d66,52,57),(0xb157c,52,58),(0x14cba7,54,55),(0x6ab4b,54,57),(0x1a7ee,54,60),(0xdd6b2,55,56),(0x731ce,55,58),(0x6262b,55,59),(0x6df28,56,58),(0xaa67d,57,57),(0x101be2,57,58),(61366,57,60),(0x8b1c4,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(194,![2,-8,-9,9,4,-13,29,-24,-10,11,40,-9,3]),(81243,![1,1,-2,4,0,0,-2,2,0,-1,1,-2,2]),(1391,![6,9,-22,40,0,0,-24,18,2,-9,13,-22,20]),(1662,![6,15,-15,4,-8,10,27,13,16,-22,-1,-15,-40])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4542 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4542

namespace W113Vega13.C08.N4543
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4543
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4543.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x257bedfb0f9d2fb7845832d2,0x1002100111000,[.raw 2 0x1fdf57f 23 0x13b02193a1e30012b02200a1f021b021a0a110c0e3c13]⟩,⟨2,0x535b235c39a5d1b4d14c2b3c,0x1001200111000,[.raw 2 0x1f7f57f 27 0x13b021936082b022a012602de24141f461e461b0a19460e039015]⟩,⟨2,0x1286691403f4fde290883a0e,0x1002100111100,[.raw 2 0x1fdf55f 30 0x7d3b4b37323619357d343233072b022628180a160a111e0e02c519013002]⟩,⟨2,0x7a41dd239629ed5936f1bf4,0x1200101111100,[.raw 2 0x1fdd55f 8 0x12f020204013902]⟩,⟨2,0x50c10fc59e1e1f08c81542a6,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x280ddb773e51f7d3bcc89434,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x17b9c5570d03a4bd40bad0ba,0x1100101211000,[.raw 2 0x17ddd7f 23 0x12f0202ac3a642c0d2b082a1e1f0a1e0a1b5a1603a911]⟩,⟨2,0xcf28312e1b1bbea751a9a02,0x1101001211001,[.raw 2 0x177dd7d 27 0x143b0530142f0f2d012b50230a120211100e50034115013a022404]⟩,⟨2,0x2636443fcdcb642ab402dde0,0x112010000111,[.raw 2 0x35f7fd5 10 0x139020204013b020604]⟩,⟨2,0x15ce03c309ab54fbf54e11c8,0x1210010001111,[.raw 2 0x1df7f55 10 0x13202013a012f012d06]⟩,⟨2,0x2f74b806a757ee2a366287ba,0x1001010210011,[.raw 2 0x1f77df5 29 0x1963b02ac390196330c2b072901821a01f0197810079d110137020604]⟩,⟨2,0x28b049d24792d73146d11b22,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013702]⟩,⟨2,0x1310360dfc90a40fa6597ac4,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,0xfd0c7e6be161dba2769e440,0x110100201100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x104919c23be02ec43f5b9d6,0x112010001011,[.raw 2 0x35f7f75 10 0x1390203040133020604]⟩,⟨2,0x303fed6d12e07ea42a809f2,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4543.length) := [(0x4cb3c8be5dd16405eefbef8c,3,21),(0x1556f624b0cbd63cd4f73286,3,41),(0x3c795f0969c2a4f5af269dc,6,40),(0x10af642cc15a0515a87ac2bec,13,35),(0x493ba5b8876c0508e2cb659e,13,52),(0x39a1181a704219f5326e78e,13,59),(0x3bd0c8bbeee87992fa4553c,14,14),(0x72fc1d1880d39dd977019f4,14,32),(0xcf08bc85ea3895d6ece852b0,14,35),(0x1a529bb7bc3b931fcb08e450,14,53),(0x2dfe3feb97f9620cc2f8f362,14,58),(0x1b2637b6297470191fe25714,15,35),(0x4f528c7f8d7a99d596706a0,15,43),(0x83388b4e7ed452136b07ebe4,15,59),(0x8a27f21568d58ce7d642ebc,16,35),(0x1ba015ea134ea110cd4f4984,16,50),(0x41ea6d7c882c2a14147abe9a,16,59),(0x49ab589013e046db2e36e206,17,47),(0x63150ac84b6af2ad1105d6e4,18,47),(0x41497edad7f4ab7e0c7dab72,18,54),(0x9fb56ee9c8552c1f78e3ae6,19,43),(0x36cfe48f4ade9114bb953184,19,52),(0x53811f8588b1a9fbad51b2e,20,43),(0x11729e66f96a17739503e0c8a,20,59),(0x41b0594b49510119ef9c2490,21,54),(0x372e31369988083a9a73da90,22,25),(0x547246acc78b7e11d84cb646,22,47),(0x18750ff86513dddce539b1a2,22,50),(0x341fc79687127f46dde957c,23,43),(0x99fc6c6ee23e3ab11045428,24,43),(0xc37e36e5958449ae23ddce2e,24,52),(0xa89e9f013a2b54df4a9f3bfe,24,55),(0x2820ee0672760856a8ec7cb4,25,25),(0x6d69458578a34044932c2060,25,31),(0x4fe4ce5ed0f7728d1f7c64ee,25,50),(0xaaf0728e21bc7ba77e44cfac,25,52),(0x199a329121a30860d872d882,25,57),(0xfe74162406c5253fa4401c12,25,59),(0x9c7f567e856dcbf1ddfbd04,26,36),(0x1d1821e8ec74f2a9b52e81db4,30,36),(0x2e03006d4cb718d845448f30,30,45),(0x72e4c36eea606a5eab068bc0,30,55),(0x19d7a3d05c888fdf11156f81c,31,36),(0x1c5ec4e351f55017fce4bbcc,31,56),(0x77b93e72980ca3bc74a60152,31,58),(0xb9210ba0a46f4d6cd5d8e8,32,32),(0x6b8bcdf0d114154c633f862,32,47),(0x50ecace33265db07153c8d6,33,43),(0x1283d9f9f01e4a3fd7350118,33,47),(0x682a5803a8414e23fc60716,33,59),(0x6c8a1b54c35718c16784d6,35,38),(0xd7b9d6118aed94f26270964,35,40),(0x17679f7effd6275fd57f9bc4,35,42),(0x492bd7204d5e628ce7108e,38,43),(0x8d9fd4cc8ecbaef4e343ce6,38,47),(0xb9165d1c52c8f86bb761271,38,55),(0x58a4759b1b5fecbe16995e,40,43),(0xfb3537c899cf6ce12c814a,41,43),(0xbf56a85ea14c60e1263a39,41,52),(0x5b43e04163c7bedccae261,42,54),(0x59d22043ca2e7c164ead7cd,42,57),(0x1abffaf34b98193b75cc07b5,42,58),(0x550b22cafe610ca8f52fd3,43,43),(0x1fa0951ae0a33bb2ad4f698,43,51),(0xc22a60211596c8781beb73c,43,59),(0x40bd2c11ef9f1fd0bde79609,44,52),(0x2f0c911a0233dcba3d09fdc6,45,45),(0x98713db7a4a91bb9e33dd9b5,46,46),(0x493dbfd17b7a0c6383e77425,49,50),(0x9b5ee37708a054bd20baed7c,49,53),(0x2073bd36a7d5f4e3805decfa2,50,50),(0x2b2baf11bb283afbf654b7a8,51,53),(0x5b949ff2b81cd8fdfd918d3c,52,54),(0x1c1c4d80d9282430d5b5bc8e9,54,55),(0xbe99b0652a4806ce2289b1ce,56,56),(0x7b8424581341bd839b3a52c,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4543 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4543

namespace W113Vega13.C08.N4544
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4544.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x339d4,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,80604,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x18aad,0x1101001210011,[.raw 2 0x177ddf5 34 0x7d3932366434193301b42f372e062b02b6230c1a1e1940130a113e0e02ed1b013802]⟩,⟨2,0x404a9,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x28421,0x110100201100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩,⟨2,37204,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,15672,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,44750,0x112011001011,[.raw 2 0x35f5f75 8 0x130020304013302]⟩,⟨2,8828,0x1001010210011,[.raw 2 0x1f77df5 27 0x196394b334b2f062b0129281a5a191e141e1002c5130137020604]⟩,⟨2,72259,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4544.length) := [(2679,0,0),(5421,0,1),(5583,0,2),(5134,0,3),(5379,0,4),(5689,0,5),(6143,0,6),(5316,0,7),(5370,0,8),(5629,0,9),(5426,0,10),(5668,0,11),(5195,0,12),(2711,1,1),(5322,1,2),(5349,1,3),(5418,1,4),(5604,1,5),(5952,1,6),(5715,1,7),(5755,1,8),(5578,1,9),(4955,1,10),(5545,1,11),(4684,1,12),(2508,2,2),(5357,2,3),(5414,2,4),(5777,2,5),(6012,2,6),(5741,2,7),(5702,2,8),(5468,2,9),(5235,2,10),(5355,2,11),(4790,2,12),(2934,3,3),(5829,3,4),(5244,3,5),(5213,3,6),(5524,3,7),(5353,3,8),(5995,3,9),(5696,3,10),(5344,3,11),(5785,3,12),(0xabb9a,3,25),(0x1912ba,3,51),(0xb1881,3,56),(0x1b7294,3,58),(2797,4,4),(5398,4,5),(5160,4,6),(5585,4,7),(5451,4,8),(5608,4,9),(5785,4,10),(5175,4,11),(5946,4,12),(2705,5,5),(5442,5,6),(5381,5,7),(5592,5,8),(5164,5,9),(5216,5,10),(5718,5,11),(5238,5,12),(2346,6,6),(4975,6,7),(5127,6,8),(4614,6,9),(5881,6,10),(5607,6,11),(6708,6,12),(0x7b5c4,6,47),(0x1ecc96,6,57),(2827,7,7),(5484,7,8),(5401,7,9),(4850,7,10),(5884,7,11),(5547,7,12),(2646,8,8),(5323,8,9),(5113,8,10),(5955,8,11),(5767,8,12),(2713,9,9),(6121,9,10),(5093,9,11),(6532,9,12),(3391,10,10),(4922,10,11),(5909,10,12),(2713,11,11),(4871,11,12),(2088,12,12),(0x28ddf4,12,52),(0x11d6b3,12,53),(0x2ab219,12,57),(33728,13,52),(0x82c7f,13,58),(27670,14,35),(40652,14,43),(58181,14,54),(0x2d3d1,14,57),(16621,15,43),(0x20e24,15,52),(2554,17,43),(0x50bf7,17,52),(6461,19,43),(61782,19,52),(1860,21,43),(0x4c7ca,21,47),(0x48153,21,52),(48061,23,43),(13124,24,43),(0x944cf,24,52),(0x63ae3,25,35),(8360,25,43),(0x98f94,25,52),(0x4929d,25,54),(0x78c86,25,57),(45831,25,58),(0x3103f,26,52),(0x3d0c9,26,58),(5724,27,43),(0x39946,27,52),(0x6a219,31,55),(1018,33,43),(0x9d78e,33,52),(0x398f5,33,58),(0xf4c98,35,35),(0x7c577,35,46),(0xb4e26,35,47),(0x17cfd5,35,48),(0xdc978,35,50),(0x3c0b9,35,53),(0x1ab762,35,54),(0x9f350,35,57),(0x31284e,35,58),(25810,36,43),(0x3745f,36,55),(149,38,43),(63902,43,51),(14577,44,58),(0x151d65,45,47),(0xe1269,46,46),(0x6b2a8,47,51),(38826,47,53),(0xe4ebc,47,56),(0xc93ad,47,58),(0xd41bb,49,53),(0x1d43d,50,55),(0x44be3,51,52),(0x6f2c8,51,54),(0x6123d,53,55),(0x5ff87,53,58),(0x175fce,54,55),(0x9c9e2,54,56),(0x159b38,54,57),(0x31c17a,54,58),(0x17e41c,55,56),(13560,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(227,![3,15,6,-10,-9,11,-10,16,11,-21,-40,17,-15]),(894,![4,16,22,-3,-1,-6,-32,-14,-15,-14,5,15,40]),(294,![20,4,16,-37,-21,12,40,-33,-7,-20,18,14,-11]),(94161,![3,4,-2,1,-2,-2,2,2,-1,0,0,-1,1]),(406,![16,-1,32,14,-18,-36,-14,1,40,-18,18,-22,-20]),(666,![14,-6,-1,-21,-25,22,25,21,18,-23,-38,3,-40]),(222,![18,15,-12,13,-18,13,-40,24,12,-34,-6,-19,32]),(64284,![4,2,1,-2,-3,-1,1,-1,-3,1,0,2,3])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4544 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4544

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve4544 : AffineWireTree.Solves t4544 goal := N4544.conclusion
theorem solve4543 : AffineWireTree.Solves t4543 goal := N4543.conclusion
theorem solve4542 : AffineWireTree.Solves t4542 goal := N4542.conclusion
theorem solve4541 : AffineWireTree.Solves t4541 goal := N4541.conclusion
theorem solve4540 : AffineWireTree.Solves t4540 goal := AffineWireTree.combine t4540 l4540 goal solve4541 solve4542
theorem solve4539 : AffineWireTree.Solves t4539 goal := AffineWireTree.combine t4539 l4539 goal solve4540 solve4543
theorem solve4538 : AffineWireTree.Solves t4538 goal := AffineWireTree.combine t4538 l4538 goal solve4539 solve4544
theorem solve4537 : AffineWireTree.Solves t4537 goal := N4537.conclusion
theorem solve4536 : AffineWireTree.Solves t4536 goal := N4536.conclusion
theorem solve4535 : AffineWireTree.Solves t4535 goal := AffineWireTree.combine t4535 l4535 goal solve4536 solve4537
theorem solve4534 : AffineWireTree.Solves t4534 goal := N4534.conclusion
theorem solve4533 : AffineWireTree.Solves t4533 goal := AffineWireTree.combine t4533 l4533 goal solve4534 solve4535
theorem solve4532 : AffineWireTree.Solves t4532 goal := N4532.conclusion
theorem solve4531 : AffineWireTree.Solves t4531 goal := N4531.conclusion
theorem solve4530 : AffineWireTree.Solves t4530 goal := AffineWireTree.combine t4530 l4530 goal solve4531 solve4532
theorem solve4529 : AffineWireTree.Solves t4529 goal := AffineWireTree.combine t4529 l4529 goal solve4530 solve4533
theorem solve4528 : AffineWireTree.Solves t4528 goal := AffineWireTree.combine t4528 l4528 goal solve4529 solve4538
theorem solve4527 : AffineWireTree.Solves t4527 goal := N4527.conclusion
theorem solve4526 : AffineWireTree.Solves t4526 goal := N4526.conclusion
theorem solve4525 : AffineWireTree.Solves t4525 goal := N4525.conclusion
theorem solve4524 : AffineWireTree.Solves t4524 goal := N4524.conclusion
theorem solve4523 : AffineWireTree.Solves t4523 goal := N4523.conclusion
theorem solve4522 : AffineWireTree.Solves t4522 goal := AffineWireTree.combine t4522 l4522 goal solve4523 solve4524
theorem solve4521 : AffineWireTree.Solves t4521 goal := N4521.conclusion
theorem solve4520 : AffineWireTree.Solves t4520 goal := AffineWireTree.combine t4520 l4520 goal solve4521 solve4522
theorem solve4519 : AffineWireTree.Solves t4519 goal := AffineWireTree.combine t4519 l4519 goal solve4520 solve4525
theorem solve4518 : AffineWireTree.Solves t4518 goal := AffineWireTree.combine t4518 l4518 goal solve4519 solve4526
theorem solve4517 : AffineWireTree.Solves t4517 goal := AffineWireTree.combine t4517 l4517 goal solve4518 solve4527
theorem solve4516 : AffineWireTree.Solves t4516 goal := N4516.conclusion
theorem solve4515 : AffineWireTree.Solves t4515 goal := N4515.conclusion
theorem solve4514 : AffineWireTree.Solves t4514 goal := N4514.conclusion
theorem solve4513 : AffineWireTree.Solves t4513 goal := AffineWireTree.combine t4513 l4513 goal solve4514 solve4515
theorem solve4512 : AffineWireTree.Solves t4512 goal := N4512.conclusion
theorem solve4511 : AffineWireTree.Solves t4511 goal := AffineWireTree.combine t4511 l4511 goal solve4512 solve4513
theorem solve4510 : AffineWireTree.Solves t4510 goal := N4510.conclusion
theorem solve4509 : AffineWireTree.Solves t4509 goal := AffineWireTree.combine t4509 l4509 goal solve4510 solve4511
theorem solve4508 : AffineWireTree.Solves t4508 goal := N4508.conclusion
theorem solve4507 : AffineWireTree.Solves t4507 goal := N4507.conclusion
theorem solve4506 : AffineWireTree.Solves t4506 goal := N4506.conclusion
theorem solve4505 : AffineWireTree.Solves t4505 goal := AffineWireTree.combine t4505 l4505 goal solve4506 solve4507
theorem solve4504 : AffineWireTree.Solves t4504 goal := AffineWireTree.combine t4504 l4504 goal solve4505 solve4508
theorem solve4503 : AffineWireTree.Solves t4503 goal := AffineWireTree.combine t4503 l4503 goal solve4504 solve4509
theorem solve4502 : AffineWireTree.Solves t4502 goal := AffineWireTree.combine t4502 l4502 goal solve4503 solve4516
theorem solve4501 : AffineWireTree.Solves t4501 goal := AffineWireTree.combine t4501 l4501 goal solve4502 solve4517
theorem solve4500 : AffineWireTree.Solves t4500 goal := N4500.conclusion
theorem solve4499 : AffineWireTree.Solves t4499 goal := N4499.conclusion
theorem solve4498 : AffineWireTree.Solves t4498 goal := AffineWireTree.combine t4498 l4498 goal solve4499 solve4500
theorem solve4497 : AffineWireTree.Solves t4497 goal := N4497.conclusion
theorem solve4496 : AffineWireTree.Solves t4496 goal := N4496.conclusion
theorem solve4495 : AffineWireTree.Solves t4495 goal := AffineWireTree.combine t4495 l4495 goal solve4496 solve4497
theorem solve4494 : AffineWireTree.Solves t4494 goal := N4494.conclusion
theorem solve4493 : AffineWireTree.Solves t4493 goal := N4493.conclusion
theorem solve4492 : AffineWireTree.Solves t4492 goal := N4492.conclusion
theorem solve4491 : AffineWireTree.Solves t4491 goal := AffineWireTree.combine t4491 l4491 goal solve4492 solve4493
theorem solve4490 : AffineWireTree.Solves t4490 goal := AffineWireTree.combine t4490 l4490 goal solve4491 solve4494
theorem solve4489 : AffineWireTree.Solves t4489 goal := N4489.conclusion
theorem solve4488 : AffineWireTree.Solves t4488 goal := AffineWireTree.combine t4488 l4488 goal solve4489 solve4490
theorem solve4487 : AffineWireTree.Solves t4487 goal := AffineWireTree.combine t4487 l4487 goal solve4488 solve4495
theorem solve4486 : AffineWireTree.Solves t4486 goal := AffineWireTree.combine t4486 l4486 goal solve4487 solve4498
theorem solve4485 : AffineWireTree.Solves t4485 goal := N4485.conclusion
theorem solve4484 : AffineWireTree.Solves t4484 goal := AffineWireTree.combine t4484 l4484 goal solve4485 solve4486
theorem solve4483 : AffineWireTree.Solves t4483 goal := N4483.conclusion
theorem solve4482 : AffineWireTree.Solves t4482 goal := AffineWireTree.combine t4482 l4482 goal solve4483 solve4484
theorem solve4481 : AffineWireTree.Solves t4481 goal := N4481.conclusion
theorem solve4480 : AffineWireTree.Solves t4480 goal := N4480.conclusion
theorem solve4479 : AffineWireTree.Solves t4479 goal := AffineWireTree.combine t4479 l4479 goal solve4480 solve4481
theorem solve4478 : AffineWireTree.Solves t4478 goal := N4478.conclusion
theorem solve4477 : AffineWireTree.Solves t4477 goal := AffineWireTree.combine t4477 l4477 goal solve4478 solve4479
theorem solve4476 : AffineWireTree.Solves t4476 goal := AffineWireTree.combine t4476 l4476 goal solve4477 solve4482
theorem solve4475 : AffineWireTree.Solves t4475 goal := AffineWireTree.combine t4475 l4475 goal solve4476 solve4501
theorem solve4474 : AffineWireTree.Solves t4474 goal := N4474.conclusion
theorem solve4473 : AffineWireTree.Solves t4473 goal := N4473.conclusion
theorem solve4472 : AffineWireTree.Solves t4472 goal := AffineWireTree.combine t4472 l4472 goal solve4473 solve4474
theorem solve4471 : AffineWireTree.Solves t4471 goal := AffineWireTree.combine t4471 l4471 goal solve4472 solve4475
theorem solve4470 : AffineWireTree.Solves t4470 goal := AffineWireTree.combine t4470 l4470 goal solve4471 solve4528
theorem solve4469 : AffineWireTree.Solves t4469 goal := N4469.conclusion
theorem solve4468 : AffineWireTree.Solves t4468 goal := N4468.conclusion
theorem solve4467 : AffineWireTree.Solves t4467 goal := AffineWireTree.combine t4467 l4467 goal solve4468 solve4469
theorem solve4466 : AffineWireTree.Solves t4466 goal := N4466.conclusion
theorem solve4465 : AffineWireTree.Solves t4465 goal := AffineWireTree.combine t4465 l4465 goal solve4466 solve4467
theorem solve4464 : AffineWireTree.Solves t4464 goal := N4464.conclusion
theorem solve4463 : AffineWireTree.Solves t4463 goal := AffineWireTree.combine t4463 l4463 goal solve4464 solve4465
theorem solve4462 : AffineWireTree.Solves t4462 goal := N4462.conclusion
theorem solve4461 : AffineWireTree.Solves t4461 goal := AffineWireTree.combine t4461 l4461 goal solve4462 solve4463
theorem solve4460 : AffineWireTree.Solves t4460 goal := N4460.conclusion
theorem solve4459 : AffineWireTree.Solves t4459 goal := N4459.conclusion
theorem solve4458 : AffineWireTree.Solves t4458 goal := AffineWireTree.combine t4458 l4458 goal solve4459 solve4460
theorem solve4457 : AffineWireTree.Solves t4457 goal := N4457.conclusion
theorem solve4456 : AffineWireTree.Solves t4456 goal := AffineWireTree.combine t4456 l4456 goal solve4457 solve4458
theorem solve4455 : AffineWireTree.Solves t4455 goal := N4455.conclusion
theorem solve4454 : AffineWireTree.Solves t4454 goal := AffineWireTree.combine t4454 l4454 goal solve4455 solve4456
theorem solve4453 : AffineWireTree.Solves t4453 goal := AffineWireTree.combine t4453 l4453 goal solve4454 solve4461
theorem solve4452 : AffineWireTree.Solves t4452 goal := N4452.conclusion
theorem solve4451 : AffineWireTree.Solves t4451 goal := N4451.conclusion
theorem solve4450 : AffineWireTree.Solves t4450 goal := N4450.conclusion
theorem solve4449 : AffineWireTree.Solves t4449 goal := N4449.conclusion
theorem solve4448 : AffineWireTree.Solves t4448 goal := AffineWireTree.combine t4448 l4448 goal solve4449 solve4450
theorem solve4447 : AffineWireTree.Solves t4447 goal := AffineWireTree.combine t4447 l4447 goal solve4448 solve4451
theorem solve4446 : AffineWireTree.Solves t4446 goal := N4446.conclusion
theorem solve4445 : AffineWireTree.Solves t4445 goal := AffineWireTree.combine t4445 l4445 goal solve4446 solve4447
theorem solve4444 : AffineWireTree.Solves t4444 goal := N4444.conclusion
theorem solve4443 : AffineWireTree.Solves t4443 goal := N4443.conclusion
theorem solve4442 : AffineWireTree.Solves t4442 goal := AffineWireTree.combine t4442 l4442 goal solve4443 solve4444
theorem solve4441 : AffineWireTree.Solves t4441 goal := N4441.conclusion
theorem solve4440 : AffineWireTree.Solves t4440 goal := AffineWireTree.combine t4440 l4440 goal solve4441 solve4442
theorem solve4439 : AffineWireTree.Solves t4439 goal := AffineWireTree.combine t4439 l4439 goal solve4440 solve4445
theorem solve4438 : AffineWireTree.Solves t4438 goal := AffineWireTree.combine t4438 l4438 goal solve4439 solve4452
theorem solve4437 : AffineWireTree.Solves t4437 goal := N4437.conclusion
theorem solve4436 : AffineWireTree.Solves t4436 goal := AffineWireTree.combine t4436 l4436 goal solve4437 solve4438
theorem solve4435 : AffineWireTree.Solves t4435 goal := N4435.conclusion
theorem solve4434 : AffineWireTree.Solves t4434 goal := AffineWireTree.combine t4434 l4434 goal solve4435 solve4436
theorem solve4433 : AffineWireTree.Solves t4433 goal := AffineWireTree.combine t4433 l4433 goal solve4434 solve4453
theorem solve4432 : AffineWireTree.Solves t4432 goal := AffineWireTree.combine t4432 l4432 goal solve4433 solve4470
end W113Vega13.C08

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C08 FlatVega
theorem pair0 (w : Vertex → ℝ) : pairMass w 0 = w (p 0) + w (p 1) := by
  change (∑ z ∈ ({p 0, p 1} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 0 ∉ ({p 1} : Finset Vertex)), Finset.sum_singleton]
theorem pair1 (w : Vertex → ℝ) : pairMass w 1 = w (p 0) + w (p 4) := by
  change (∑ z ∈ ({p 4, p 0} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 4 ∉ ({p 0} : Finset Vertex)), Finset.sum_singleton]
  exact add_comm _ _
theorem pair2 (w : Vertex → ℝ) : pairMass w 2 = w (p 1) + w (p 2) := by
  change (∑ z ∈ ({p 1, p 2} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 1 ∉ ({p 2} : Finset Vertex)), Finset.sum_singleton]
theorem pair3 (w : Vertex → ℝ) : pairMass w 3 = w (p 2) + w (p 3) := by
  change (∑ z ∈ ({p 2, p 3} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 2 ∉ ({p 3} : Finset Vertex)), Finset.sum_singleton]
theorem pair4 (w : Vertex → ℝ) : pairMass w 4 = w (p 3) + w (p 4) := by
  change (∑ z ∈ ({p 3, p 4} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 3 ∉ ({p 4} : Finset Vertex)), Finset.sum_singleton]

private def number (z : Vertex) : ℕ := match z with | .inl i => i.val | .inr j => 5 + j.val
private theorem number_agrees : ∀ z : Vertex, number z = (flatten z).val := by decide +kernel
private noncomputable def signedMass (w : Vertex → ℝ) (m : ℕ) : ℝ :=
  ∑ z, if m.testBit (number z) then w z else -w z
private theorem eval_mask (w : Vertex → ℝ) (m : ℕ) (l : Linear 13)
    (hl : ∀ i, l i = if m.testBit i.val then 1 else -1) :
    evalLinear l (weights w) = signedMass w m := by
  let f : Vertex → ℝ := fun z => if m.testBit (number z) then w z else -w z
  calc
    evalLinear l (weights w) = ∑ i, f (flatten.symm i) := by
      apply Finset.sum_congr rfl
      intro i _
      change (l i : ℝ) * w (flatten.symm i) = _
      rw [hl i]
      by_cases h : m.testBit i.val = true <;> simp [f, number_agrees, h]
    _ = signedMass w m := flatten.symm.sum_comp f

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 8 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = true
      rw [pair1]
      exact decide_eq_true h1
    · change decide (11 / 50 ≤ pairMass w 2) = false
      rw [pair2]
      exact decide_eq_false (not_le.mpr h2)
    · change decide (11 / 50 ≤ pairMass w 3) = false
      rw [pair3]
      exact decide_eq_false (not_le.mpr low3)
    · change decide (11 / 50 ≤ pairMass w 4) = false
      rw [pair4]
      exact decide_eq_false (not_le.mpr low4)
  have hs : SparseHalf w := by
    apply chosen_case w hw
    intro hc
    rw [fixed] at hc
    apply sparse_half_of_flat
    let x := weights w
    have v0 : Valid t0 x := CanonicalCaseTable.valid 8 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 5255 := eval_mask w 5255 l0 (by decide +kernel)
    have v1212 : Valid t1212 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 5255 (by decide))
    have e1212 : evalLinear l1212 x = signedMass w 5294 := eval_mask w 5294 l1212 (by decide +kernel)
    have v3354 : Valid t3354 x := by
      refine push_valid 38 t1212 ⟨negLinear l1212, true⟩ x v1212 ?_
      change 0 < evalLinear (negLinear l1212) x
      rw [evalLinear_neg, e1212]
      exact neg_pos.mpr (hneg 5294 (by decide))
    have e3354 : evalLinear l3354 x = signedMass w 3667 := eval_mask w 3667 l3354 (by decide +kernel)
    have v3355 : Valid t3355 x := by
      refine push_valid 38 t3354 ⟨l3354, false⟩ x v3354 ?_
      change 0 ≤ evalLinear l3354 x
      rw [e3354]
      exact hpos 3667 (by decide)
    have e3355 : evalLinear l3355 x = signedMass w 6520 := eval_mask w 6520 l3355 (by decide +kernel)
    have v3356 : Valid t3356 x := by
      refine push_valid 38 t3355 ⟨l3355, false⟩ x v3355 ?_
      change 0 ≤ evalLinear l3355 x
      rw [e3355]
      exact hpos 6520 (by decide)
    have e3356 : evalLinear l3356 x = signedMass w 4412 := eval_mask w 4412 l3356 (by decide +kernel)
    have v3596 : Valid t3596 x := by
      refine push_valid 38 t3356 ⟨negLinear l3356, true⟩ x v3356 ?_
      change 0 < evalLinear (negLinear l3356) x
      rw [evalLinear_neg, e3356]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e3596 : evalLinear l3596 x = signedMass w 2643 := eval_mask w 2643 l3596 (by decide +kernel)
    have v3706 : Valid t3706 x := by
      refine push_valid 38 t3596 ⟨negLinear l3596, true⟩ x v3596 ?_
      change 0 < evalLinear (negLinear l3596) x
      rw [evalLinear_neg, e3596]
      exact neg_pos.mpr (hneg 2643 (by decide))
    have e3706 : evalLinear l3706 x = signedMass w 880 := eval_mask w 880 l3706 (by decide +kernel)
    have v3798 : Valid t3798 x := by
      refine push_valid 38 t3706 ⟨negLinear l3706, true⟩ x v3706 ?_
      change 0 < evalLinear (negLinear l3706) x
      rw [evalLinear_neg, e3706]
      exact neg_pos.mpr (hneg 880 (by decide))
    have e3798 : evalLinear l3798 x = signedMass w 3275 := eval_mask w 3275 l3798 (by decide +kernel)
    have v4116 : Valid t4116 x := by
      refine push_valid 38 t3798 ⟨negLinear l3798, true⟩ x v3798 ?_
      change 0 < evalLinear (negLinear l3798) x
      rw [evalLinear_neg, e3798]
      exact neg_pos.mpr (hneg 3275 (by decide))
    have e4116 : evalLinear l4116 x = signedMass w 3217 := eval_mask w 3217 l4116 (by decide +kernel)
    have v4430 : Valid t4430 x := by
      refine push_valid 38 t4116 ⟨negLinear l4116, true⟩ x v4116 ?_
      change 0 < evalLinear (negLinear l4116) x
      rw [evalLinear_neg, e4116]
      exact neg_pos.mpr (hneg 3217 (by decide))
    have e4430 : evalLinear l4430 x = signedMass w 4796 := eval_mask w 4796 l4430 (by decide +kernel)
    have v4431 : Valid t4431 x := by
      refine push_valid 38 t4430 ⟨l4430, false⟩ x v4430 ?_
      change 0 ≤ evalLinear l4430 x
      rw [e4430]
      exact hpos 4796 (by decide)
    have e4431 : evalLinear l4431 x = signedMass w 3358 := eval_mask w 3358 l4431 (by decide +kernel)
    have v4432 : Valid t4432 x := by
      refine push_valid 38 t4431 ⟨l4431, false⟩ x v4431 ?_
      change 0 ≤ evalLinear l4431 x
      rw [e4431]
      exact hpos 3358 (by decide)
    exact solve4432 x (fun j => hw.nonneg _) (weights_mass w hw) v4432
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
