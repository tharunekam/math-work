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
def t4545 := AffineClosure.negative t4431 l4431
def l4545 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t4546 := AffineClosure.positive t4545 l4545
def l4546 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t4547 := AffineClosure.positive t4546 l4546
def t4548 := AffineClosure.negative t4546 l4546
def l4548 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t4549 := AffineClosure.positive t4548 l4548
def l4549 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4550 := AffineClosure.positive t4549 l4549
def t4551 := AffineClosure.negative t4549 l4549
def l4551 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t4552 := AffineClosure.positive t4551 l4551
def t4553 := AffineClosure.negative t4551 l4551
def l4553 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4554 := AffineClosure.positive t4553 l4553
def l4554 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4555 := AffineClosure.positive t4554 l4554
def t4556 := AffineClosure.negative t4554 l4554
def l4556 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t4557 := AffineClosure.positive t4556 l4556
def l4557 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t4558 := AffineClosure.positive t4557 l4557
def t4559 := AffineClosure.negative t4557 l4557
def l4559 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t4560 := AffineClosure.positive t4559 l4559
def t4561 := AffineClosure.negative t4559 l4559
def t4562 := AffineClosure.negative t4556 l4556
def l4562 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t4563 := AffineClosure.positive t4562 l4562
def t4564 := AffineClosure.negative t4562 l4562
def t4565 := AffineClosure.negative t4553 l4553
def l4565 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t4566 := AffineClosure.positive t4565 l4565
def t4567 := AffineClosure.negative t4565 l4565
def l4567 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t4568 := AffineClosure.positive t4567 l4567
def t4569 := AffineClosure.negative t4567 l4567
def l4569 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t4570 := AffineClosure.positive t4569 l4569
def t4571 := AffineClosure.negative t4569 l4569
def l4571 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t4572 := AffineClosure.positive t4571 l4571
def l4572 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t4573 := AffineClosure.positive t4572 l4572
def t4574 := AffineClosure.negative t4572 l4572
def t4575 := AffineClosure.negative t4571 l4571
def t4576 := AffineClosure.negative t4548 l4548
def l4576 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4577 := AffineClosure.positive t4576 l4576
def t4578 := AffineClosure.negative t4576 l4576
def l4578 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t4579 := AffineClosure.positive t4578 l4578
def l4579 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,-1]
def t4580 := AffineClosure.positive t4579 l4579
def l4580 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t4581 := AffineClosure.positive t4580 l4580
def t4582 := AffineClosure.negative t4580 l4580
def l4582 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t4583 := AffineClosure.positive t4582 l4582
def t4584 := AffineClosure.negative t4582 l4582
def l4584 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t4585 := AffineClosure.positive t4584 l4584
def l4585 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t4586 := AffineClosure.positive t4585 l4585
def t4587 := AffineClosure.negative t4585 l4585
def t4588 := AffineClosure.negative t4584 l4584
def t4589 := AffineClosure.negative t4579 l4579
def t4590 := AffineClosure.negative t4578 l4578
def t4591 := AffineClosure.negative t4545 l4545
def l4591 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4592 := AffineClosure.positive t4591 l4591
def l4592 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t4593 := AffineClosure.positive t4592 l4592
def t4594 := AffineClosure.negative t4592 l4592
def t4595 := AffineClosure.negative t4591 l4591
def l4595 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4596 := AffineClosure.positive t4595 l4595
def t4597 := AffineClosure.negative t4595 l4595
end W113Vega13.C08

namespace W113Vega13.C08.N4547
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4547
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4547.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,95039,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x25c0c,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x38205,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x24157,0x1001200111000,[.raw 2 0x1f7f57f 25 0x1380219370b2b012903c2240a1f641e6e1b0a10640e048d13]⟩,⟨2,4917,0x1002100111000,[.raw 2 0x1fdf57f 8 0x138020130020204]⟩,⟨2,0x3e60d,0x1101001210001,[.raw 2 0x177ddfd 31 0x3db38193303f42f03f42d142b092a01290c8e23141202b60e089a15012702]⟩,⟨2,11538,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,40096,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,60581,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4547.length) := [(7454,0,0),(15243,0,1),(14664,0,2),(14270,0,3),(15070,0,4),(14798,0,5),(14516,0,6),(15368,0,7),(15031,0,8),(14476,0,9),(15049,0,10),(14534,0,11),(14544,0,12),(7169,1,1),(14748,1,2),(14764,1,3),(14560,1,4),(14784,1,5),(15080,1,6),(13872,1,7),(14706,1,8),(15010,1,9),(14633,1,10),(15174,1,11),(14634,1,12),(0x38e07,1,32),(15901,1,33),(0x55729,1,39),(0x5c18b,1,46),(18021,1,50),(0xcf8b6,1,56),(7368,2,2),(15010,2,3),(14988,2,4),(14541,2,5),(14782,2,6),(15060,2,7),(14487,2,8),(14767,2,9),(14781,2,10),(14536,2,11),(15198,2,12),(7510,3,3),(14270,3,4),(14908,3,5),(14896,3,6),(14868,3,7),(14860,3,8),(14965,3,9),(14683,3,10),(14988,3,11),(0x26bc5a,3,12),(0x2fc22,3,25),(0x1d3ba5,3,47),(0x107db3,3,51),(6833,4,4),(14765,4,5),(15604,4,6),(14370,4,7),(15001,4,8),(15359,4,9),(14833,4,10),(15600,4,11),(15064,4,12),(7516,5,5),(14762,5,6),(14040,5,7),(14935,5,8),(14666,5,9),(15080,5,10),(14705,5,11),(14345,5,12),(7022,6,6),(15632,6,7),(14692,6,8),(14317,6,9),(14551,6,10),(14186,6,11),(14624,6,12),(7343,7,7),(13967,7,8),(15544,7,9),(14139,7,10),(15362,7,11),(16080,7,12),(0x78724,7,35),(7423,8,8),(14609,8,9),(15030,8,10),(14639,8,11),(14288,8,12),(7226,9,9),(14676,9,10),(14287,9,11),(14874,9,12),(7267,10,10),(15003,10,11),(13997,10,12),(7017,11,11),(14696,11,12),(7772,12,12),(0x363756,12,35),(34183,12,43),(0x81846,12,52),(0x1ab432,12,56),(0x4968a,13,35),(13736,13,43),(0xd9242,13,56),(46202,14,14),(0x10ae62,14,35),(28086,14,46),(0x339c9,14,54),(10290,15,43),(0x23f6e,17,35),(13118,17,43),(27297,18,43),(2324,19,43),(5438,20,43),(6313,22,43),(0x741b7,23,35),(0xa5811,24,55),(0x56b1d,24,56),(0x315dc,25,50),(0x3ba63,25,56),(3658,26,43),(1145,28,43),(8424,29,43),(0x4ddfa,30,35),(46709,31,35),(0x707af,31,55),(0x4cc9d,32,36),(0x34a3b,32,47),(12105,33,43),(0x35b4c,33,47),(0x1a942,33,56),(0x181ed0,34,55),(10381,35,38),(46003,35,41),(0x12f51a,35,47),(0x1d9cd,35,50),(0x3c949,36,53),(0x30188,36,56),(0x8f2c2,39,39),(0x3670f,39,51),(0x6c891,39,53),(0x20f9ef,39,56),(470,42,43),(0x12f1ed,45,47),(0xe3edf,45,54),(0x6cf41,45,55),(0xc2e98,46,46),(0x11f32d,46,47),(0x909ad,46,52),(0xfe979,46,54),(0x59419,47,47),(0x9f1d9,47,50),(0x22d4f,47,54),(0x4adc2,49,53),(0x9bf88,50,50),(0x5417b,50,53),(0x9ba5a,50,55),(0x44d76,51,52),(0x36984,51,55),(0x1371e2,51,56),(0x524c1,52,54),(0xa30dd,52,55),(0x11eba7,53,54),(12073,54,55),(0x2d9f7,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(844,![1,-7,22,-12,-5,13,-16,13,13,2,-40,20,-25]),(563,![25,-26,3,-5,-25,-6,29,-40,-6,22,-8,28,10]),(441,![3,-10,11,1,6,-23,7,39,-23,10,-22,1,40])]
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
theorem conclusion : AffineWireTree.Solves t4547 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4547

namespace W113Vega13.C08.N4550
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4550
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4550.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x18197c295a8aefa835e,0x1101001010021,[.raw 2 0x177ddfd 6 0x13a02012702]⟩,⟨2,0xada054f59e7e9d0e44,0x2101001010011,[.raw 2 0x377ddf5 6 0x13a02013102]⟩,⟨2,0xa3892835dd30eb5df0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x83645897e435b5ca50,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xba701a9978c30faf06,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0xdc768e4a6d1fc98d9a,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0xb6a5655f1b70f89a68,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x585f8e5300f68b60a,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,0x869551ff3afa20c1ca,0x110011001211,[.raw 2 0x35f5f75 8 0x138020304013302]⟩,⟨2,0x589b1ad01f10c9fbd8,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4550.length) := [(0x314c9bf0fb6ee7b131c,3,13),(0x3809bc53fc53b49c8,3,21),(0x29954919973f62c0594,3,25),(0xdb511829e03f87d4d8,3,29),(0x3430b1a903154b9a150,3,32),(0x3bf189322d44096251c,3,33),(0x6547fe5a675374c64a,3,38),(0x2d7edf0891b60f9d18a,3,56),(0x110a9b441bef027b9bea,3,57),(0xa8dce4da9e5f7afdaa8,9,57),(0x11ee6add30e87dd4e8e,11,47),(0x165a89ceed08c66eafc,14,35),(0x50e09eb7a3c037e2d74,16,35),(0x65bf984b4e95a2cd3e,16,47),(0xc84778003a1e33f44c,16,58),(0x19fc092f0d7957d7f38,17,35),(0xba5469af155e9bea6,17,43),(0x2e5ed83bed803abc54,22,49),(0x177164b3546c9324b40,22,52),(0xe9625d4e99f1c04b70,22,55),(0x115fe378cb817afab38,22,57),(0x198eae432a4287ca8e,25,54),(0x1e905300a053a909390,26,35),(0x3dfa7c2ebc0b70536e,27,52),(0x327079f28d3d9738d9e,29,46),(0x2efc240101841d2a90c,30,45),(0x26d20f7638ba91939d8,30,47),(0x389999982278a5fd0e,30,54),(0x2ca41cb46bf1ff39bf8,31,35),(0xaaf33f9a3a5d4cc5a6,32,39),(0x3f7815b40c499774900,32,44),(0xd8a7fa66a9abdb82b0,32,52),(0x587ce2a609da09757ce,34,55),(0x1d5cbcf99c85a8e33e,35,42),(0x475253adfb4c1137b0,35,43),(0x1fa76f9d1f61e762ae8,35,50),(0x280898aa9882497d53c,35,56),(0x4d445f4407cda178914,35,58),(0x47f45dd0a6fcbcacb46,36,50),(0x9dd0a71da616d4707,37,43),(0x4b17027dc501d7f60,38,43),(0x1a583d9b835eb0331c,38,57),(0x20a936c2f10a3fc5f7d,39,50),(0x76fd7ea020cc53bf99f,39,54),(0x564d82dc8082050d88,43,44),(0x10976d03f410eba99e4,43,45),(0x85ca191542413a1e37,43,46),(0x5b4363f4d7d1aa11bc,43,47),(0x108da8e9889303995d0,43,50),(0x3e2e206b69d53c7c42,43,51),(0x9ce6dafd1237c50d69,43,54),(0x4f4fc969cf89c33f9,43,58),(0x542a2d878a4d4a9a664,44,54),(0x6aea4197a25de1f02e8,44,56),(0x1fa379645f405271227,45,47),(0xa1ade73b4a45f4d5f83,45,52),(0x6a7a877fbda706f6b06,46,46),(0x38bffb7582eca003b14,46,51),(0x9169172699cf63c3843,46,54),(0x59e2e0f3e390910d126,46,57),(0x1cbe0fd6b3fdc87bbf2,47,48),(0x14f0d81c0d8b41ba9fe,47,56),(0x5786770c212ffaf0fb2,47,58),(0x1fc388adee462dcd5b1,48,52),(0x53655b9b9b9e4172c1a,48,54),(0x2691500f3cce7beebf9,48,58),(0x1604d8df433239e7a50,50,50),(0x62050a9d015509836f3,50,55),(0x12670facbea27d99c0,51,52),(0x511b759e8343901fcf2,51,55),(0x8e5506efe3c01601092,51,57),(0x2194f4689cb08513458,52,52),(0x1ed9c09ee11cc2be155,52,53),(0x1f332d06fe717241aa1,53,54),(0x1e8a691c6cb7d490b1,53,55),(0x1fdd45b294ca7e4db16,53,57),(0x504fd724f2f8f4a49d,53,58),(0xd9c7908f2c4caa7753,54,56),(0x52ab636da7c4ea0b9cf,54,57),(0x96e0956361bf941b1e5,56,56),(0x2327161758e0165c41f,57,58),(0x454ab76dd25539260,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 98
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
theorem conclusion : AffineWireTree.Solves t4550 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4550

namespace W113Vega13.C08.N4552
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4552
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4552.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x501ee92862892ee1b1c,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013a02]⟩,⟨2,0xa5c687d3aa079b8aad8,0x1101021010011,[.raw 2 0x177ddf5 10 0x139020b020106013a02]⟩,⟨2,0x176aca51cf88e7e8336,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x3afa61b57274c424faa,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xc3d7ae6d2ed3b9a8c28,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x332906c1398b61e858c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x793e4995d00b816bb14,0x1001010121100,[.raw 2 0x1f7775f 19 0x135020a3b0538053328240a23081d020d1e0f]⟩,⟨2,0x4e3da65fcf611ac6746,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x8329b41849f57207066,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x13b01360133060127020b04]⟩,⟨2,0x8ad5cf753b120891eae,0x110101020011,[.raw 2 0x35ddff5 19 0xa3b0538053328240a23081d020d1e0f013502]⟩,⟨2,0xebb6ba500292854c1bc,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xcd32b61f1e1f8de25d0,0x110011000211,[.raw 2 0x35f5ff5 8 0x138020133020304]⟩,⟨2,0x45db9beb891f410888e,0x1110010001112,[.raw 2 0x15f7f57 14 0x13202013b01360133012d01270a]⟩,⟨2,0x10fdd3f03eaed9fb1cc,0x10110201100,[.raw 2 0x3dd7f5f 21 0x13a02013601330132012f012e012d022304010211]⟩,⟨2,0x560a0672a1f2410bb1e,0x10210101100,[.raw 2 0x3df775f 10 0x13a02012d020c020106]⟩,⟨2,0x1bae6998472524ec1e6,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x20c14103888faa3b824,0x110110201100,[.raw 2 0x35d7f5f 14 0x13a020b04013b01360133020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4552.length) := [(0x36b9e97558e139ad96bc,1,54),(0x1e9db7d6d32df51d574,3,43),(0x66970c0d5fbf07fcb88a,3,53),(0x132038ae9933c729efccc,3,57),(0x31aee8238b5aefd20de,9,43),(0x3f7256a2ec2c1e0df52,11,52),(0x1c44509d6d1a6d947c42,13,51),(0x3254b0e253223a056a6c,13,59),(0x249825ce4a8fbcc8944,14,14),(0x38f7811fbe5ff17f5f4a,14,45),(0xa5d4b5594212818d2d4,14,52),(0x34e5f1e6fe39ef8756f2,14,59),(0x1a8b1c42e40277d8f2f4,17,35),(0x2d56ff4eca98f8d3dc,17,43),(0x379b92d80df867b9cd4,17,45),(0x1ebd87b9a2e5e7d70ed2,17,52),(0x11da0ff56cb05e84247c,19,35),(0x283da53c0e81658bd36e,19,51),(0x41997e8357195ef32464,19,59),(0x976604bb3ecbb2a60de,20,51),(0x389f9d8be47d8adfe858,22,57),(0x141f430f64efbbf6f028,25,54),(0x1295ada5caec388ad3ac,26,35),(0xb6c77995585ed353e68,26,51),(0x5818d1831e17e08b98,26,59),(0x2cd7590b06ac81a372c,27,59),(0x1788ed4ff25c1deaa562,28,59),(0x4a520f8346e3489ba40,29,29),(0x5c56f4454a075717f94,29,54),(0x23af1dd18ad5696d9166,29,59),(0x2978a739d0b6a21b892c,31,35),(0x2e538196c211074fa708,31,59),(0x1c1640e8a5405e0583dc,32,45),(0x35823eea6cf64598b604,34,47),(0x14b3e8a58390a8194c64,34,52),(0x4debb076ffb06045740c,35,35),(0x48ff7bd303ca3e09c01a,35,45),(0x886cdeccbbada055ee20,35,50),(0x2baa066f1f99ac84a84,35,52),(0x51114fb073b47e614956,35,56),(0x126a7efbafba014cf0,38,43),(0x13e1b61dd64bd14f34d,41,51),(0x188ea6bd8a01a13926e,42,52),(0x1e026b750d4f20be401,43,44),(0x6303fe50c13715808bd,43,45),(0x56ae369cf274857f9d0,43,47),(0x41aa5aca06cce3b91f5,43,50),(0x1ce22d8eb9f8d235352,43,51),(0x251936a12fd16a79bb8,43,53),(0x332b5ad37cd8ce15229,43,54),(0x702e1772345758ed9c,43,59),(0x2034dadf599828909524,44,52),(0x324ed67b430f4f48e3b9,45,45),(0x2148d968dc07d4ed1fc,45,46),(0x1d08fb621c6b375cfb74,45,51),(0xfe24369f4c910a20419,45,52),(0x3eec3ab820f26245376d,45,54),(0x573c58928bfda60aee3,45,56),(0x4fc7f33a3eafe0a98f7b,46,54),(0x2cecf9e594e79507edff,47,47),(0x158895b3ac3ec205c582,47,50),(0x2e39a68af08f8c6a8b0a,47,53),(0x2abd695d6ba7c8ceb492,48,51),(0x8c08bb884efb5592bfc6,48,54),(0x141a5d326875dccd1ee1,48,59),(0x36912de4127e814ea88b,50,50),(0x4cb79d6aebf5bf2615b7,50,51),(0xe279fc3ca3dc3c61263,50,52),(0x4f27ba3c1c5e3fcf2728,50,56),(0x846d2a812365d869ac31,51,57),(0x14fcef4703ea377449e8,52,56),(0x4b1a082c078afbfdddfc,54,56),(0x31ad60bed1099f9f220c,57,57),(0x26dd485e73a8d74aac38,58,58),(0x1531c8b92cadc582fdee,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 101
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
theorem conclusion : AffineWireTree.Solves t4552 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4552

namespace W113Vega13.C08.N4555
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4555
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4555.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3bcda,0x1101021010011,[.raw 2 0x177ddf5 27 0x3c3c1e391e38192f372d012b022102130c10160e28015517013a02]⟩,⟨2,94530,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0x36afd,0x1001100111200,[.raw 2 0x1f5f57f 8 0x133020304013802]⟩,⟨2,62484,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x19924,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x1f238,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x1e342,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩,⟨2,18037,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4555.length) := [(4480,0,0),(7639,0,1),(7237,0,2),(8006,0,3),(8327,0,4),(8105,0,5),(7802,0,6),(7996,0,7),(8026,0,8),(7724,0,9),(7703,0,10),(8010,0,11),(7775,0,12),(4483,1,1),(8298,1,2),(7651,1,3),(7826,1,4),(7841,1,5),(7537,1,6),(8201,1,7),(7848,1,8),(7777,1,9),(7574,1,10),(8581,1,11),(9004,1,12),(0x3873b7,1,35),(72525,1,47),(0x61aa8,1,52),(0x10a1eb,1,54),(4181,2,2),(8077,2,3),(7312,2,4),(8134,2,5),(8009,2,6),(8221,2,7),(8145,2,8),(8027,2,9),(7982,2,10),(8155,2,11),(8220,2,12),(4004,3,3),(8071,3,4),(7983,3,5),(8010,3,6),(7916,3,7),(8018,3,8),(7898,3,9),(7963,3,10),(7644,3,11),(7505,3,12),(0x1eb21,3,43),(0x17b2de,3,47),(0x149bbc,3,51),(0x3e0f3,3,57),(4191,4,4),(7804,4,5),(8205,4,6),(7631,4,7),(7749,4,8),(8297,4,9),(8448,4,10),(8195,4,11),(8504,4,12),(4097,5,5),(7737,5,6),(8259,5,7),(8229,5,8),(7649,5,9),(7484,5,10),(7782,5,11),(7400,5,12),(4154,6,6),(7558,6,7),(7750,6,8),(8252,6,9),(8545,6,10),(7538,6,11),(7697,6,12),(4210,7,7),(8236,7,8),(7516,7,9),(7271,7,10),(8034,7,11),(7757,7,12),(4130,8,8),(7640,8,9),(7509,8,10),(7791,8,11),(7375,8,12),(4158,9,9),(8567,9,10),(7774,9,11),(8043,9,12),(4461,10,10),(7577,10,11),(7988,10,12),(0x7c983,10,61),(4144,11,11),(8619,11,12),(0x303e95,11,35),(4733,12,12),(0xf4acd,12,61),(0x2a7c7,13,52),(0x89270,13,61),(23368,14,43),(74162,14,51),(0x4d32b,14,52),(0x34565,14,61),(19299,17,43),(746,20,52),(0x5bb8d,21,52),(0x5dcc5,21,61),(16575,22,43),(0x2e05c,22,61),(25532,24,43),(0x8d206,24,52),(10431,28,43),(23445,29,43),(85579,29,52),(0x4db10,31,35),(0x572a8,32,51),(0x56c1e,32,52),(0x1de26,32,54),(843,33,43),(0xe4463,33,47),(0x100574,34,55),(0x374288,35,45),(0x2c2752,35,47),(0x280780,35,50),(0x127767,35,54),(0x9e5c2,35,56),(0x15069d,35,57),(0x11b5b1,35,59),(0xc5926,36,50),(174,38,43),(0x21385,39,47),(1662,40,43),(19401,43,50),(47389,43,51),(0x48780,44,47),(0x67732,45,45),(0x1f33db,45,47),(0x7dce7,45,51),(0x1bda6,45,55),(0x1adb39,45,57),(0x1bf237,46,46),(0x3a239,46,47),(0x69fca,46,51),(0x18db4,46,52),(0xd5996,46,54),(0x72f61,46,57),(0x29cf6,47,53),(0xdc77e,47,56),(0x145d3f,47,60),(0x115fda,49,61),(0x42476,50,50),(0x1716e4,50,55),(0x16d7e5,50,56),(0x9ec2a,50,57),(80117,50,60),(0x35ea9,51,51),(0x2f2a2,51,52),(0xa546d,51,54),(0x1075ab,51,61),(0x3ee87,52,55),(0x64a11,52,57),(0x3fb33,54,55),(0x106201,54,56),(0x1ecb9,54,60),(0x8aa51,55,61),(0x12b20c,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(7004,![1,2,0,0,-1,2,-3,2,2,-2,-4,1,0]),(226,![11,17,4,-4,-14,15,-25,25,15,-25,-40,12,-3]),(2612,![2,-26,-2,11,-13,13,7,5,13,-2,0,-19,-40])]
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
theorem conclusion : AffineWireTree.Solves t4555 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4555

namespace W113Vega13.C08.N4558
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4558
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4558.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x478d8b0678a1e7e407c1c,0x1101201010011,[.raw 2 0x177ddf5 12 0x13d013c012d020c08013a02]⟩,⟨2,0x5ad4fc4683bb0c5afb4bde,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x20954af171d54d48f4d61a,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x349a3d0cce75cfe7165418,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013a02]⟩,⟨2,0x4c50b6dc9128df09ead52a,0x1101001210011,[.raw 2 0x177ddf5 12 0x13e0136012e020c08013a02]⟩,⟨2,0x24c2eab5c0d26811e408a6,0x1200100111100,[.raw 2 0x1fdf55f 13 0x13f01330132012f0209013002]⟩,⟨2,0x36a3d964fb6aa890787ce6,0x101201010001,[.raw 2 0x377ddfd 10 0x12d02013d013c013106]⟩,⟨2,0xa9dbde8fa214be7e97e07e,0x200100111100,[.raw 2 0x3fdf55f 8 0x13f020130020c04]⟩,⟨2,0x223b7dbb6699b8bff136e2,0x100100211100,[.raw 2 0x37dfd5f 12 0x13f02013d013c0136020a08]⟩,⟨2,0x5c7e8cd11c32422c38c548,0x100100121100,[.raw 2 0x37df75f 12 0x13f02013d013c0139020a08]⟩,⟨2,0x23a48dedfb6607cdc3eb04,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x32ce0c342e80a979007ca8,0x10210101100,[.raw 2 0x3df775f 12 0x13a02013d013c012d020c08]⟩,⟨2,0x4eec6d1155a65ccf3d810,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x777c023b837b2c52075f00,0x1010210101110,[.raw 2 0x1df7757 10 0x13d013c013106012d02]⟩,⟨2,0x20ee4a73fe699b9bd41dca,0x1001021010011,[.raw 2 0x1f7ddf5 19 0x13d013c013906023f023a013201300125030b]⟩,⟨2,0x463251e974b75f54a596b2,0x1001210100100,[.raw 2 0x1f777df 10 0x13b02012e0224020306]⟩,⟨2,0x379b0ed2d87907967b84aa,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x3994bc9e547760388a33a6,0x1110010001112,[.raw 2 0x15f7f57 27 0x132020a3f143a19360f340533052d052c012b02200c1d04192817]⟩,⟨2,0x27a04faab2cbac12921e78,0x1101110002,[.raw 2 0x3f5d5ff 27 0xa3f143a19360f340533052d052c012b02200c1d04192817013202]⟩,⟨2,0x1d5da54531636ed990f812,0x1211011000011,[.raw 2 0x1d75ff5 8 0x130020c04013f02]⟩,⟨2,0x587fe8e3f6cd5f99b7162a,0x110201011011,[.raw 2 0x35fdd75 10 0x12e0224020306013b02]⟩,⟨2,0x68294a6eb882da27289a0,0x1001010110002,[.raw 2 0x1f775ff 10 0x139022204013d020304]⟩,⟨2,0x724ace97e44574797cc3fa,0x1001010111002,[.raw 2 0x1f7757f 10 0x1390222020306013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4558.length) := [(0x151afc7a0ede5440796864,3,13),(0x299d8a980456a53ae651120,3,32),(0x153339f6abf908aa7e8e338,3,33),(0x71655d68e5ddf8ca109d14,3,38),(0x1d1728339ffd21c29383e2,3,41),(0x1b5c13c64138e12e99e60e,11,43),(0xaacede4e91ce2deb3262f0,14,45),(0x4e00d1052fecace5216abe,14,50),(0x19d656e77e428e6d275d680,14,52),(0x12f524e138825f4cdc8914c,14,57),(0xe82a1b5b06ac45df9c30ea,16,55),(0xa41c06b3c189fbdf3ace,16,60),(0x577718bc89c45e83f37a7c,16,63),(0x15927998abf5a0ca8a640d6,17,63),(0x2b34519e04463e1b752e98,18,43),(0x4b35c0741fa9091e0f4146,18,52),(0x13dc52e01fa996a5dcc1f3e,18,57),(0x4686b4deb0844f0dac1cf4,18,63),(0x132c865466298e60b3a2cdc,19,52),(0xa9b6ffca8a510b74b2c1a,20,47),(0x124cb9cf2709bc89d59249e,22,52),(0x268bc3acef1e9a336be3210,22,57),(0x14e611751e94de66d2b422a,22,60),(0x1294c62384705a7cf3e5c5e,22,63),(0x28886f35a32fc3ea7e51f4,23,35),(0x1e1ea183b51eb61937b7a2,24,47),(0x188ae3e8243a1545c6b5524,24,54),(0x118727855232b2c7502227e,25,54),(0x135fffc830718905af3e164,26,35),(0x3fe46b903ca5f55e9e1316,26,47),(0x687a5c9f6efe9bd920edb2,27,54),(0x2f44ee37c968f0cd269276,28,52),(0x56a0346d8ca457d0485250,29,29),(0x1a514e2bd09669c7befea88,29,46),(0x104dcec8b59afd5b2082438,29,54),(0x10987c127de318a1e32e3d4,29,57),(0xec6b7f3fd3063b3bc399b8,30,35),(0x16a480b8d361d50be70804c,31,35),(0x3a03fa59279ee53b0c254c,31,46),(0x585e6a62a3814c95d88b52,31,61),(0x24c3054bd74ca2722e18610,32,45),(0x1013e56990d1cb7e7c9162c,32,54),(0x13885971c78e89749765fd4,32,63),(0xe8581aee6bd03a14ce70aa,33,47),(0x2d78f231e65f2516850a8e,34,43),(0x14d90b95210b24bf3184a6,35,43),(0x34d125ab67c9f17676e670,38,54),(0xc455cdd36b87d3a3ce1fe,38,60),(0x9f5ce4c048ba1496f0bbc7,39,47),(0x10d27e07be7237eaadf4ca,40,60),(0x11665b6345a44f99530d81,41,52),(0x381d29a451191f52abe7a,42,52),(0x20d14d9484034472c6329f,42,63),(0x3c1cf0c3b535d9971f1df,43,44),(0x20498068bc786825e6eb22,43,46),(0x11afe57cec129479c8bdc1,43,47),(0xfbb2b572cb9f63b6e8493,43,48),(0x4b69b26bc7df3c33573c,43,52),(0x9ff50819e4b088568f6c3,43,54),(0xd82a47ae745c673d91d5ca,45,46),(0x2f1694b5862676653a0004e,47,60),(0xb762068f0a483954ddcd9c,47,62),(0x188f3c97d5885cfd69fe6e4,48,48),(0x3dbd42c92e70c829151d96e,50,50),(0x790bf6ea9614067328269f,50,52),(0x1b3d49c1c260ef98bf6c9ca,50,56),(0x16e9c95a081f70a62669e91,54,62),(0x44063391996f12ca5db6f74,58,58),(0xfeaf7c50a9d553affaa9ad,61,61)]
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
theorem conclusion : AffineWireTree.Solves t4558 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4558

namespace W113Vega13.C08.N4560
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4560
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4560.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x52dcee4ce3fee4b1e140c5c,0x1121001010011,[.raw 2 0x177ddf5 15 0x13f01330132012f022e020b013a02]⟩,⟨2,0x1d7f7311ff74cdf1cecb01dc,0x1101021010011,[.raw 2 0x177ddf5 25 0x540053e053c0a3905380a2d02190410020e020d1415013a02]⟩,⟨2,0xe1cca75cc559e1fe1415b1e,0x1101201010001,[.raw 2 0x177ddfd 15 0x13f01330132012f022d020b012702]⟩,⟨2,0x86f66468d09b06e581c4e5e,0x1001100111200,[.raw 2 0x1f5f57f 8 0x133020304013802]⟩,⟨2,0x43dad782fd7d0f9be0fc704,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x97350a0e73d91493c2b8762,0x101201010001,[.raw 2 0x377ddfd 23 0x12d02193f19370531012b1927022102190c1416105513]⟩,⟨2,0x143a9986ae50a49ec83c9c8,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x13f013e013906013a020b04]⟩,⟨2,0x7ef63724c601cca2236bb7c,0x110201010011,[.raw 2 0x35fddf5 10 0x12e022404013b020304]⟩,⟨2,0x9d3e4728dae2f947de1bd54,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x7c60ff7b11a395483951896,0x100120111100,[.raw 2 0x37df55f 12 0x13e013a0139020b08013f02]⟩,⟨2,0xdf189a5f6b1af8abb490ae4,0x1010210101110,[.raw 2 0x1df7757 23 0x193f19370531012b1927022102190c1416105513012d02]⟩,⟨2,0x93425faa8746cce58aed6f8,0x1011021000011,[.raw 2 0x1d7dff5 12 0x13f02013e013a0139020b08]⟩,⟨2,0x2f72d3e9eb9e54f606a2752,0x10210101110,[.raw 2 0x3df7757 15 0x12702013f01330132012f022d020b]⟩,⟨2,0x3dc136c6d70fd32af42b658,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0xf910ea9c4eaf549cd207438,0x110011000211,[.raw 2 0x35f5ff5 8 0x138020133020304]⟩,⟨2,0x36bdff8b9108d1503d31f7e,0x1101001011012,[.raw 2 0x177dd77 11 0x14002193a012b012a1907]⟩,⟨2,0x2d6c480b65833a2f35075c,0x1001010111200,[.raw 2 0x1f7757f 6 0x13502013d02]⟩,⟨2,0x7e0a4c9053a270dc7c28742,0x1001010110002,[.raw 2 0x1f775ff 10 0x139022204013d020304]⟩,⟨2,0x4ee53b267f94e2d78e89844,0x1001010111002,[.raw 2 0x1f7757f 10 0x1390222020306013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4560.length) := [(0x158bd8f5f80f764f68149a4c,11,43),(0x139bcf7e270530c70eda9f06,13,54),(0x2c37db790b39ecb657652a46,13,64),(0x1cd7734b731bb05818c77e2,14,43),(0x5585d819183333a7ca99260,14,52),(0x2f4982103cf01322d6867af6,14,64),(0xb8ecd5ff332b935548942e,16,47),(0x2f2dafa4f828de04f9f1f8fc,16,50),(0x5977726c142e37f7cdf5a7a,16,59),(0x9910c23889aa6253c43009a,16,62),(0xc03e34232eeeb2432ce304,17,43),(0x570a4e1ffa16c9d86230e0,17,47),(0x3411c55fa86233586244de38,17,64),(0x178029bfcb37bb59ac1924a,18,43),(0xcd4aba6e0d12b822305fb52,18,57),(0x6202d9b6425da3ee7590186,18,62),(0xa0e3f3b9421641bf48f09a0,18,64),(0x453ae5d28b49183b29f94c8,21,35),(0x274a911254ba5337a2ca1b1e,22,55),(0x57db1321cd7c4618a03f2b94,22,57),(0x6774d26c712db30af589eb4,22,60),(0x10017269209a4c6e3e39b3e,24,47),(0x1f2d85acca4f72b8518fef16,24,51),(0x335e1d1f07268ba848377dd8,25,35),(0x2f8ba6a5ca7d7b55635afc0c,25,45),(0x29f5c5865c732e5d15da847e,25,64),(0x12ef5722f82a493aaeebb538,26,35),(0x9d8a1cb259f651860f1464e,26,54),(0x5af585ad5280ec383b5c178,27,35),(0x4bf352616dd0c8742a0f42c,27,52),(0x17318491260c7617a1861aae,27,54),(0x32f9572543b7430c31ddb98,29,45),(0x1850fa86fb3be34e7dd3998a,29,46),(0x13170c5f9631a893a6a69574,29,52),(0x5a17abaddc2572a819b3b54,29,54),(0x187fcd9b9d529cf34e0b21e,29,57),(0xe67486f2130e58a9b423724,29,61),(0x11f634b591c20a513f79cd96,29,63),(0x785cc89337daa049524d0830,30,35),(0x83493cba71d14fd65cc8a49a,32,45),(0x17469468d7fcbe8e6443432,32,52),(0x38250d1302b334311ea89452,32,64),(0x335246f7acaff26cb531b8e,33,64),(0x8ea02197301e6650476c438,35,38),(0x83778626703a0183e5bd738,35,42),(0x7ed58ab087b635e8ab6e126,35,43),(0x14a51b1e9addbd9141a8da3,38,64),(0x5744e28b058e6c0d53cfba,40,43),(0x1fda6c4b8ab2de52d262023,42,62),(0x21c8ee802c789afef64752a,42,64),(0x93104f60d6dbd0af6825e,43,43),(0x215ae0987ca3fab87de60a5,43,45),(0x20617590d2a1a8ec920c9ad,43,46),(0x4babb5fae2c0eee797aa82a,43,50),(0x32a2722074e7fbcce70b6d4,43,51),(0x5f77b7d9f3cb4da0768791a,43,64),(0x55cdeb19ef561ed843ccfd1e,45,45),(0x81c5c0e24f5f3e440fb5ec5,45,61),(0x121cce3935c818c668f6218f,46,46),(0x1762128c05ad657b4e543d06,46,54),(0x782a95b51f7c7e3e189ed62c,47,62),(0x3080c47e00457e88f859e82a,48,52),(0x3e8a00b2325721b364115696,48,54),(0x375e3512aefbeaba10684966,48,61),(0x1117196e5b366414a49a36b2,49,60),(0x562894d155bd52e6463c1cbc,50,62),(0x5df908b2f0048f3964dfd016,51,51),(0x22dd8ddb041ff5c6437aab57,51,57),(0x1d4b39936def6646208b5e2a,51,60),(0xa0fc777c75a44481c6882146,56,61),(0x58724dde2e90689ff0dfb5ac,58,58),(0x189b5afb10c2ef09a207f238,59,59),(0xbdf220c91b250dc86cf3c0b,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 117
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
theorem conclusion : AffineWireTree.Solves t4560 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4560

namespace W113Vega13.C08.N4561
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4561
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4561.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x36f26,0x1121001010011,[.raw 2 0x177ddf5 15 0x13f01330132012f022e020b013a02]⟩,⟨2,66577,0x1101021010011,[.raw 2 0x177ddf5 27 0x53e0f3c053905380532052f0f2d0a240219060e020d1917013a02]⟩,⟨2,0x30eea,0x1110010001112,[.raw 2 0x15f7f57 23 0x132020f400a360f34052d0a2c012b041d021c02191e13]⟩,⟨2,6869,0x100120111100,[.raw 2 0x37df55f 23 0x140013e013c013a013801350132012f022d0213013f02]⟩,⟨2,0x2b75b,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,37832,0x101201010001,[.raw 2 0x377ddfd 23 0x12d02193f19370531012b1927022102190c1416105513]⟩,⟨2,19249,0x1101201011001,[.raw 2 0x177dd7d 21 0x13f01330132012f022d0403020d0140013f013e06]⟩,⟨2,0x1899c,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,62835,0x1010210101110,[.raw 2 0x1df7757 23 0x193f19370531012b1927022102190c1416105513012d02]⟩,⟨2,83359,0x1001010110002,[.raw 2 0x1f775ff 10 0x139022204013d020304]⟩,⟨2,19016,0x1001010111002,[.raw 2 0x1f7757f 10 0x1390222020306013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4561.length) := [(2303,0,0),(4802,0,1),(5214,0,2),(4915,0,3),(4863,0,4),(4697,0,5),(4746,0,6),(4859,0,7),(4714,0,8),(4748,0,9),(4893,0,10),(4973,0,11),(5024,0,12),(2861,1,1),(5216,1,2),(4163,1,3),(5007,1,4),(4477,1,5),(4796,1,6),(4513,1,7),(4470,1,8),(4656,1,9),(5007,1,10),(5379,1,11),(5654,1,12),(1760,2,2),(4775,2,3),(4227,2,4),(5681,2,5),(4786,2,6),(5003,2,7),(5722,2,8),(4618,2,9),(5125,2,10),(3995,2,11),(3414,2,12),(0x1854f8,3,3),(4718,3,4),(4993,3,5),(4747,3,6),(5094,3,7),(4992,3,8),(4905,3,9),(4710,3,10),(4488,3,11),(4423,3,12),(0x163eac,3,50),(0x4a6f38,3,55),(1095,3,56),(0xec804,3,60),(0xee5e1,3,62),(2311,4,4),(5185,4,5),(4885,4,6),(4876,4,7),(5178,4,8),(4773,4,9),(4978,4,10),(4516,4,11),(4169,4,12),(2167,5,5),(4747,5,6),(4788,5,7),(4300,5,8),(4929,5,9),(4618,5,10),(5280,5,11),(5698,5,12),(2515,6,6),(4803,6,7),(4742,6,8),(5026,6,9),(4747,6,10),(4959,6,11),(4994,6,12),(2455,7,7),(4765,7,8),(4893,7,9),(4730,7,10),(4772,7,11),(4893,7,12),(2143,8,8),(4914,8,9),(4643,8,10),(5281,8,11),(5659,8,12),(2523,9,9),(4743,9,10),(4779,9,11),(4714,9,12),(11487,9,43),(2421,10,10),(5030,10,11),(5145,10,12),(2267,11,11),(4179,11,12),(0x72e35,11,52),(1841,12,12),(0x6af8b,12,43),(0x4e66b4,12,52),(0x2c45f8,12,60),(47584,13,35),(0xc3f69,14,52),(17054,17,43),(18771,17,60),(7188,18,43),(0x1a2fe,19,35),(0x22039,27,35),(0x4d89d,29,45),(89367,32,54),(83115,32,60),(0x135f0e,34,57),(0xc89fd,34,62),(35907,35,41),(0x10cdec,35,44),(0xfd944,35,45),(0x13833d,35,47),(0x12243a,35,48),(0x234932,35,50),(0x114017,35,56),(0x58d1c,35,62),(42176,43,44),(42055,43,45),(76729,43,48),(75530,43,51),(18135,43,52),(23843,43,54),(7593,43,59),(4995,43,60),(5185,43,63),(0xa5460,45,46),(0x1c34c5,45,47),(0x47b29,45,61),(0x1379a0,45,63),(0x338ad,45,64),(0xd57c2,46,46),(0x9c08d,46,47),(0xc6c29,46,51),(0xfb50e,46,54),(0xdaae2,46,60),(0x1257d6,46,63),(0x3d4a8,47,48),(0x25986,47,51),(0x1273ff,47,52),(0x5c8f7,47,53),(0x3e9c9,47,60),(0x5a671,47,62),(0x6624b,47,64),(63716,48,51),(0xb702a,48,52),(0x7826d,50,50),(0x1af567,50,57),(0x4a4a5,51,52),(73914,51,56),(0x2e5c3,51,57),(0xfc96a,51,60),(0x21b3d,51,62),(0x1f757,52,57),(0x1a7cc5,52,59),(0x5239b,52,60),(0x5cfd4,52,64),(0xddf05,54,57),(0x1817e6,54,60),(52906,54,62),(0x1e9bf3,54,64),(0x203c8,57,63),(0x113855,60,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1175,![7,13,-40,-5,-18,25,3,4,25,-3,8,-22,-39]),(1048,![0,40,-5,-29,0,-3,2,-12,-3,-7,10,13,14]),(2166,![3,14,33,18,-16,8,-37,3,8,-40,18,-7,-5])]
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
theorem conclusion : AffineWireTree.Solves t4561 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4561

namespace W113Vega13.C08.N4563
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4563
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4563.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x375fd609aac6629ea2818ae,0x1101021010011,[.raw 2 0x177ddf5 23 0xa3f0a3c0a390f3805330f2d02190610020d1913013a02]⟩,⟨2,0x7ca49fef2dcfff367a8882,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013a02]⟩,⟨2,0x193d8d08810a93632516092,0x1101201010001,[.raw 2 0x177ddfd 37 0x1963f01963e0a39019b334b2f02b12d032b0196240221021d04124010200e03861b012702]⟩,⟨2,0xf10fa4a65ee12aaaf94cd0,0x110201010011,[.raw 2 0x35fddf5 12 0x12e022404013f013b013a06]⟩,⟨2,0x15850e621b9a62bb6f080b8,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x138847fe79001ff7f048450,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x13d013c013906013a020b04]⟩,⟨2,0x16d5aaa3d9d326c4d12c4ee,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13f013a013306013002]⟩,⟨2,0x1c5f0263782b0a3b139650,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13f013a013306013802]⟩,⟨2,0x11110342919ba12cef5bb38,0x1001010111200,[.raw 2 0x1f7757f 6 0x13502013d02]⟩,⟨2,0x15dc80ed3cff63884c0ac24,0x1001010110002,[.raw 2 0x1f775ff 34 0x233e3c3c413b32360530052f062b01260a236e220a0d3c0b01af19013f013d013a06]⟩,⟨2,0x4984ecf5be19a7203f1bdc,0x1001010111002,[.raw 2 0x1f7757f 27 0xa3e0f3c053a0a360f320f2c012b0a220418021602122317013d02]⟩,⟨2,0x1ed2315ebbb71f256f6ce74,0x101201010001,[.raw 2 0x377ddfd 25 0x12d02193e143d143c1937012b1927022102190c1416105015]⟩,⟨2,0x1ff78197759c89854137ae,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x95c704465fed44b888fea4,0x20110101100,[.raw 2 0x3fd775f 8 0x13a02012e020c04]⟩,⟨2,0xa638384a2575a7fb2d769e,0x112011000011,[.raw 2 0x35f5ff5 10 0x13002013f013a013306]⟩,⟨2,0x1c58c8becd6c350bcb7f21e,0x110011000211,[.raw 2 0x35f5ff5 10 0x13802013f013a013306]⟩,⟨2,0x1a721dbc7eb0884f316100,0x10210101110,[.raw 2 0x3df7757 37 0x1270201963f01963e0a39019b334b2f02b12d032b0196240221021d04124010200e03861b]⟩,⟨2,0x12eaaca7c6e9ff8e6844716,0x1010210101110,[.raw 2 0x1df7757 25 0x193e143d143c1937012b1927022102190c1416105015012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4563.length) := [(0x1adad5bf7d179021cc0a0e4,11,43),(0x4367813ac4a89dd33ff91da,13,51),(0x29987d1730d4cefa174ec00,13,62),(0x5d12e94ce0085a065aef15c,13,63),(0x21691a1f0b4ed0017f7134,14,43),(0x71635bfdf6e007bc1912128,14,63),(0x1cb6a4831aad7972d131c60,16,16),(0x1b897f1862a7b425ec84776,16,47),(0xa4074a356d01f2f08e4914,16,59),(0x52196e87121e00a2ef860a,17,43),(0x2a51be1afbcd80fdb943066,17,63),(0x2380d4f1a971d030463d50,18,43),(0xabf2b5a9bc4ad02603d198,18,60),(0x70e5c0fad1e1f129692a202,19,63),(0x1df15eeb89f27ec698224f8,20,62),(0x2ec24c96f3e32c79ab7100a,22,55),(0x7375ce4561f766e0e878b14,22,57),(0x173288e3c3798221c3c0b70,22,60),(0x837073d8a9057572422ec70,24,51),(0x4b412eb8a610dca1d1085f0,24,52),(0x9ef327a5381291ab74fbf8a,24,62),(0x3ca6d4865340136c000270,25,29),(0x1988e68eaec84843aa2852c,25,34),(0x69d0280efbcb431cd523420,25,35),(0x59d0391e830295236189fdc,25,45),(0x2ca2bd6264217bf55e22b52,25,46),(0x55292e9c28a294bc24185e,25,61),(0x82a3e92dd9aa3286f184a50,25,63),(0xfe253493369186b51550e6,26,47),(0x4c1a3e2cf6a7206d212eeb4,27,35),(0xa502cedf4ede7bf12a07ec,27,47),(0x885971c1880b05143d3148,27,52),(0x3ae23eca3257b90b4a09038,27,54),(0x494c97ef060810d6d79a12,27,62),(0x12b432255f3f305ecce2f6e,27,63),(0x16e28e6b787c627faf43e44,29,29),(0x36f5ac06bda1f52f8094078,29,61),(0x6d021ec2d490f29f8f1f8c4,29,62),(0x7abcc11c675f9dc65e373cc,30,35),(0xcd77356fa50d27a222aeaa,30,52),(0x1024f6656c8a26e6e4783ce,30,54),(0xaad0029adb4025e742edf34,32,45),(0x48f549eaf419bacb884c6,32,52),(0xa4c1b35e4645f87ad7ef156,32,63),(0x4a8832337c7e1ce89688eb8,33,63),(0x1987818d65c3c28fca7af26,35,38),(0x6f01886e22c3753acd28b2,35,41),(0x132140e15c7411edc758596,35,42),(0xfba8827c9ca7c260506cec,35,43),(0x45f89962d008b18cda7cc,38,51),(0x3c00b4fd2b39c7c7a11e7b,38,52),(0x6783555bb109681612028f,38,63),(0xb2c90f0621edc31f85e69,40,43),(0x170eb04fa2217d1b9f384c,41,51),(0x1351ecbcee53a53f4b7f3,43,43),(0x85a8ab592b5bc3f7b30694,43,50),(0x6a4b96d5ddcab92bc67f0a,43,51),(0x3a9cd3fd751471429e6f66,43,53),(0x3ba87cdf705c3118346b0a,43,54),(0x25d65ec8b24c8d3b26107f,43,62),(0x8d30180d620b5e74f5f857,43,63),(0x9dac041a18fc2bc0fd9164c,45,45),(0x9614cb6e41961bf57d806c4,46,62),(0x1e2e78e418c0378123b690,47,50),(0x9538b8c030dc06d012299cc,48,54),(0x609d1febdc3fb2e234c2b07,50,50),(0x491bb436027b64d2f823d2d,51,51),(0x1abc78a085f4529e7e15944,51,55),(0x696e2c0ac26576a495734b0,54,56),(0x1f95653f457bf8855b80739,54,60),(0xcfe772154e9c13136d81c78,56,61),(0x479bc45b629ecaab9f5b3c3,58,58),(0xc5af7f1bc42fb940182150,60,62),(0x69921a1d61a1b1c5c8853e2,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 114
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
theorem conclusion : AffineWireTree.Solves t4563 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4563

namespace W113Vega13.C08.N4564
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4564
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4564.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x309db,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013a02]⟩,⟨2,78647,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,15385,0x110201010011,[.raw 2 0x35fddf5 10 0x12e022404013b020304]⟩,⟨2,98853,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x26b44,0x1110010001112,[.raw 2 0x15f7f57 23 0x132020f3f0a360f34052d0a2c012b041d021c02191e13]⟩,⟨2,0x1b0e8,0x1001010110002,[.raw 2 0x1f775ff 41 0x193f03a93e05ee3c05ee3b058a36192f192d482b0c2664230ac62201820d06a00b10e61b013d020304]⟩,⟨2,0x21719,0x1001010111002,[.raw 2 0x1f7757f 27 0xa3e0f3c053a0a360f320f2c012b0a220418021602122317013d02]⟩,⟨2,48442,0x1110020001111,[.raw 2 0x15fff55 25 0x13202143f0f3c0f3905340f2d052c0220041e021d02191915]⟩,⟨2,89330,0x101201010001,[.raw 2 0x377ddfd 25 0x12d02193e143d143c1937012b1927022102190c1416105015]⟩,⟨2,63870,0x1010210101110,[.raw 2 0x1df7757 25 0x193e143d143c1937012b1927022102190c1416105015012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4564.length) := [(7011,0,0),(14017,0,1),(14886,0,2),(14599,0,3),(15164,0,4),(15399,0,5),(14746,0,6),(14176,0,7),(15348,0,8),(15146,0,9),(14201,0,10),(15093,0,11),(14600,0,12),(6901,1,1),(14949,1,2),(14540,1,3),(15475,1,4),(15300,1,5),(14693,1,6),(14059,1,7),(15277,1,8),(15303,1,9),(14060,1,10),(15222,1,11),(14645,1,12),(0x41d03a,1,45),(0xb39a5,1,51),(0x1c07d5,1,62),(6844,2,2),(14363,2,3),(14614,2,4),(15249,2,5),(14988,2,6),(14762,2,7),(15304,2,8),(14478,2,9),(14917,2,10),(14101,2,11),(14128,2,12),(7253,3,3),(14947,3,4),(15130,3,5),(14841,3,6),(14507,3,7),(15177,3,8),(14849,3,9),(14580,3,10),(14624,3,11),(14455,3,12),(0x1cc544,3,47),(0x228598,3,55),(0xacdaf,3,57),(7077,4,4),(14503,4,5),(14798,4,6),(15258,4,7),(14472,4,8),(14312,4,9),(15271,4,10),(14385,4,11),(14810,4,12),(6958,5,5),(14597,5,6),(15257,5,7),(13917,5,8),(14531,5,9),(15118,5,10),(14759,5,11),(15247,5,12),(7351,6,6),(14762,6,7),(14600,6,8),(14832,6,9),(14721,6,10),(14901,6,11),(14898,6,12),(7090,7,7),(15256,7,8),(15160,7,9),(14251,7,10),(15117,7,11),(14592,7,12),(0x22a4c0,7,35),(6974,8,8),(14550,8,9),(15129,8,10),(14796,8,11),(15246,8,12),(7206,9,9),(15173,9,10),(14401,9,11),(14692,9,12),(7134,10,10),(15124,10,11),(14721,10,12),(7095,11,11),(14513,11,12),(0x32f3d3,11,35),(0x232c8,11,43),(0xeb0b2,11,52),(7154,12,12),(0x149131,12,60),(5316,14,43),(0x154583,14,52),(0x19192,15,35),(1562,17,43),(0x1a21b,18,60),(0x3f436,19,60),(0x1a20e,21,60),(75083,22,47),(0x36524,22,60),(83555,25,60),(44136,25,62),(0x68597,29,45),(15372,32,62),(0x1dfe54,34,57),(7228,35,38),(39731,35,40),(5155,35,42),(0x1891c,35,43),(0xb6e2a,35,47),(0x22a4e1,35,48),(96270,35,56),(0x18aba7,35,60),(0xc0d4b,35,63),(67359,43,45),(29429,43,46),(70150,43,47),(57129,43,50),(0x20fa9,43,51),(65286,43,52),(40682,43,60),(66171,43,62),(0x95b7f,45,46),(0x125b0d,45,47),(0xcdc42,45,54),(0x36237,45,61),(0x1c4a91,45,62),(0x6a88f,45,63),(0xeb1b9,46,46),(0x26cb8,46,47),(0x5c9a1,46,51),(58367,46,52),(0x4840d,46,54),(65878,46,60),(0xb4c2c,46,62),(0x21e83,47,51),(0x1c4c08,47,52),(0x9dcfd,47,53),(26101,47,58),(0xa5ea3,48,51),(0x1d0f4,50,50),(0x197de,50,52),(0x82b18,50,56),(0x98994,50,57),(0x165046,51,52),(0x1d111,51,60),(0x248f4,51,62),(0x72296,52,57),(0x1bf3ee,52,60),(0x64f10,52,62),(0x14b1bd,52,63),(0x57058,53,62),(0x107717,54,63),(0x6ed01,56,62),(0x114334,57,62),(0xdba49,60,62),(0x35d4c,62,63),(71823,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1494,![1,11,-40,-13,-12,20,10,4,21,-12,9,-25,-23]),(0x2761c,![0,4,0,-4,1,0,0,-2,0,0,0,1,2]),(1061,![35,40,2,14,-27,-33,-1,32,-32,-22,29,-16,12])]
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
theorem conclusion : AffineWireTree.Solves t4564 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4564

namespace W113Vega13.C08.N4566
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4566
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4566.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x130ada3ff3a0b7f349ae25c,0x1101021010011,[.raw 2 0x177ddf5 10 0x139020b020106013a02]⟩,⟨2,0x36907724433cc1761d6112,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xb1211d9a387c804c67e7a4,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013a02]⟩,⟨2,0x1793d6a011facf498d20952,0x110201010011,[.raw 2 0x35fddf5 10 0x12e022404013b020304]⟩,⟨2,0x1213d65cb189e64f6a4352e,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x139020104013a020b04]⟩,⟨2,0x128de26c6ee3aee4fc5e84a,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xa4999be969e8cc50c1b8fc,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0xde46f1b68582cd952f9fa2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0xd1bad9a845f86e0ed74b68,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x17263df40a7bbe9b91d4e96,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0x21856ba326e09c927e5c8e0,0x1001010110002,[.raw 2 0x1f775ff 12 0x139022204013d013c012706]⟩,⟨2,0x5a84d0205bd9332a88ce46,0x20110101100,[.raw 2 0x3fd775f 8 0x13a02012e020c04]⟩,⟨2,0x4874924f3cb911d5dde868,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x9f834bf7ca6367d8a18900,0x110011000211,[.raw 2 0x35f5ff5 8 0x138020133020304]⟩,⟨2,0x9463ab7f983778a36bceb6,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4566.length) := [(0x2ed5c1c0278d31b1eb326e,1,42),(0x137aada0b9ce0f080cf727e,11,43),(0x1a843db6238feb4097d3e6,13,43),(0x27bd6744cfb01f8b0eab74c,13,54),(0x3275f7e6bf8607a6700be92,13,60),(0x36ca33bbd20229f0bf40210,13,61),(0x7c330a749925d764830f44,14,52),(0x35bc44492ea4037b70e1fbe,14,61),(0xa5435f550f2e4bb36f174,15,43),(0x127f983aa8353612327e448,15,61),(0x1c476037e0c39c801b1ba1c,16,16),(0x27cbcf3f7d4e1dbf9e156be,16,47),(0x2eab5a1a91e73aaed5ec76c,17,35),(0x14ce4013578493bc06ad9ea,17,51),(0xc8c32597efdebf4e42d56c,18,35),(0x1f450305234540f5956950,18,43),(0xceddc877572ff03c8a5b24,19,35),(0xac7f5f2da550efab2c1cc2,19,61),(0x35a4d58e0f27d1d6148d96,22,55),(0x6434211b99216326baa3088,22,57),(0x4289fb522978322b8a9d096,24,52),(0x5798610f6a07e98650e3c8c,24,54),(0x14fc017618af330803a0c56,24,55),(0xb47abcb46d828525b5da34,24,60),(0x20d0cee3599d3e156a91c,25,45),(0x11d9f6e20957523b8300542,25,54),(0x104e8b2e4771614e9000242,25,59),(0x5e43a5558f47224d1dd6f2e,25,61),(0x71cf5f70169ed1f3f0c67c4,26,35),(0x25f8ac436f461e596fbd024,26,60),(0x1f3d64cb799c7f7c7bb54fe,26,61),(0x11c84ef5f16962d7667a2b4,27,35),(0x104a6bf3fbf38194f82720,27,52),(0x132ff02627d8ce8d4daa124,27,60),(0x3258211fcbd3d90cb4c4e0,28,57),(0x15441ac7ab8a0d546ceb2a0,29,29),(0x2bbc02ebe472a481b8928b8,29,46),(0x4b76ad1884f618ae2ad9672,29,52),(0xf810de6d2053087d05723a,29,54),(0x179bb76179d02b731f4348a,29,57),(0x548f2882a42b4d592be9108,30,35),(0x3a7148e16597ae51897bc76,30,54),(0x5a797304264bf26869c5cd4,30,60),(0xfe2d7ad054c36bbd39b35a,30,61),(0x26e57b576cb12a534526aec,32,45),(0x31007f7469489b38dff6d30,32,61),(0xe145bcf9104f7673da43ba,33,52),(0x21b960f67033ca954e4441a,33,60),(0x94e60ad9abd9109ff878842,33,61),(0xfdb8e9ad46600290c315f4,35,41),(0x23839c37f4832034dd86fe,35,42),(0x2bd0777afe10f378200e5,38,43),(0x62010af442d41aa25563bb,38,51),(0x221cf8c65d9bc0e5f9bd,38,52),(0x6f34630747b099fb57585f,38,61),(0x365406f2c3527909b0995,40,43),(0x1e52546b49d12381f3c358,41,61),(0x27cde1159f3ae11ecd11e,43,43),(0x49ae4c0c125b0a85ee2fee,43,45),(0x318d2aba803cd8ae3111d,43,46),(0x3e7deff10ace6f3815c4a3,43,47),(0x971749bfd16d94c086fa1e,43,51),(0x5ab6dae73ff730c3a3fcb0,43,60),(0x35f6580289fb0517047dec,43,61),(0x5846afc63bbdcaa16de73aa,44,44),(0x9100b7485cc8fb0a52d877a,44,57),(0x322985860f5bdf33170851,45,45),(0x17a4b831139f28507c42aa7,45,57),(0xee50d05323642b2bcc5b113,46,54),(0x16bbe77506fe7c33143a32f,47,47),(0x3e9eca6e57e7b9111840573,47,59),(0x498f4f4571adf2b3f5c06b,50,50),(0x18a3781259d46c52458fcc8,51,51),(0x5564ee039cb36c50f0be3cb,51,57),(0x5eae32a23670c3ac3c404a4,54,56),(0xd578d784c530a3da89ae53,56,60),(0x60ee91ac9fd25126a68a66f,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4566 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4566

namespace W113Vega13.C08.N4568
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4568
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4568.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,27933,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013a02]⟩,⟨2,0x18b83,0x110101020001,[.raw 2 0x35ddffd 10 0x13e0224040135020104]⟩,⟨2,81093,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x203dd,0x110201010001,[.raw 2 0x35fddfd 12 0x13e022404013b0203020106]⟩,⟨2,44885,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,92833,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,29577,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,12599,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x139020104013d0132012c06]⟩,⟨2,4124,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,28235,0x1001010121110,[.raw 2 0x1f77757 10 0x135020104013e022404]⟩,⟨2,0x291e2,0x1001010110002,[.raw 2 0x1f775ff 12 0x139022204013c0203020106]⟩,⟨2,41138,0x1101021010011,[.raw 2 0x177ddf5 10 0x139020b020106013a02]⟩,⟨2,73350,0x10210101100,[.raw 2 0x3df775f 10 0x13a02012d020c020106]⟩,⟨2,95083,0x1110010001112,[.raw 2 0x15f7f57 23 0x132020f3d0a360f34052d0a2c012b041d021c02191e13]⟩,⟨2,10289,0x1121110000,[.raw 2 0x3f5d5ff 12 0x13d0139012c020108013202]⟩,⟨2,57132,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4568.length) := [(1975,0,0),(3949,0,1),(4362,0,2),(4748,0,3),(3980,0,4),(4619,0,5),(4366,0,6),(4680,0,7),(4660,0,8),(4293,0,9),(4594,0,10),(4214,0,11),(4228,0,12),(1820,1,1),(4549,1,2),(4979,1,3),(4067,1,4),(4359,1,5),(4121,1,6),(5005,1,7),(4434,1,8),(4556,1,9),(4523,1,10),(4013,1,11),(4471,1,12),(0x5232e4,1,35),(0x2d17d0,1,45),(0x69c0e,1,51),(0x1c8018,1,52),(0x1c7809,1,57),(1645,2,2),(3676,2,3),(4602,2,4),(4754,2,5),(4514,2,6),(4424,2,7),(4699,2,8),(4669,2,9),(4420,2,10),(3856,2,11),(3770,2,12),(1756,3,3),(4632,3,4),(4568,3,5),(4764,3,6),(3918,3,7),(4623,3,8),(4271,3,9),(4412,3,10),(4404,3,11),(3666,3,12),(0x4a01e,3,32),(0x11ba07,3,50),(0xcfde5,3,51),(0x60339,3,53),(0x110802,3,56),(0x190339,3,57),(1842,4,4),(4811,4,5),(4536,4,6),(4614,4,7),(4704,4,8),(3779,4,9),(4730,4,10),(4542,4,11),(3722,4,12),(2037,5,5),(4029,5,6),(4416,5,7),(3887,5,8),(4620,5,9),(4008,5,10),(4434,5,11),(5142,5,12),(2112,6,6),(4498,6,7),(4228,6,8),(4825,6,9),(4298,6,10),(4232,6,11),(4940,6,12),(2005,7,7),(4281,7,8),(4275,7,9),(4208,7,10),(4684,7,11),(4352,7,12),(1963,8,8),(4679,8,9),(4183,8,10),(4495,8,11),(5191,8,12),(1827,9,9),(4791,9,10),(4839,9,11),(3559,9,12),(2084,10,10),(4372,10,11),(4962,10,12),(1929,11,11),(4390,11,12),(0x20520e,11,35),(3062,11,43),(1242,12,12),(2833,13,43),(0xaf75f,16,35),(4195,16,43),(0x2794b,17,47),(0x4274e,22,47),(0x1b039,26,47),(56933,28,47),(0x70b86,29,62),(0x22d52,32,45),(74317,32,47),(55169,32,52),(13636,33,47),(0x86ae6,34,35),(0x5f838,34,47),(0x1ee2c5,34,57),(0x9b632,35,35),(92175,35,43),(0x64982,35,47),(0x27b0ef,35,48),(0xbd499,35,53),(0x18b195,35,59),(0xbb0e1,35,61),(65832,43,47),(58522,43,50),(37841,43,51),(26568,43,53),(17809,43,57),(82083,43,62),(0x752d0,44,47),(0xb396e,45,46),(16400,45,50),(0x658dd,45,51),(0xaa9f5,45,55),(0x28c99,45,61),(0x721e3,46,47),(0x674ad,46,50),(0x16a328,46,52),(0x53d82,46,54),(99292,47,47),(0xacddb,47,52),(0x811ca,48,62),(0x103023,50,52),(0x77b18,50,56),(95825,50,57),(0xd6ef6,50,62),(0x77769,51,52),(0x3d17b,51,54),(0x16a7cf,52,53),(0xd1fc7,52,57),(0xa27cf,52,61),(0x254d7,53,54),(0x2a640,54,55),(0x105a79,54,57),(0x179039,54,62),(0x6da6e,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(29,![6,15,10,-17,-13,13,14,-14,12,-34,7,21,-40]),(458,![11,5,2,24,-14,-40,34,-22,3,6,28,11,12]),(1273,![13,9,31,14,13,-22,-7,-11,-21,5,-13,17,40]),(20716,![1,3,1,0,-3,-1,4,-2,0,-3,3,3,-1]),(358,![5,31,6,1,-29,-7,40,-19,-4,-27,32,35,-8]),(1031,![19,37,-31,-40,29,2,7,-26,0,16,-15,-1,3]),(20329,![4,-3,-2,2,4,-1,-1,-1,-4,-2,2,3,-4])]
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
theorem conclusion : AffineWireTree.Solves t4568 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4568

namespace W113Vega13.C08.N4570
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4570
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4570.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1ecc1,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013a02]⟩,⟨2,56677,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,1586,0x1000120111100,[.raw 2 0x1fdf55f 11 0x193e012b01261907013002]⟩,⟨2,0x2ed18,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,9982,0x1101021010011,[.raw 2 0x177ddf5 12 0x13e0139012e020b08013a02]⟩,⟨2,0x2dd9c,0x110201011001,[.raw 2 0x35fdd7d 12 0x13f022404013e0133013006]⟩,⟨2,95879,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,75810,0x10210101100,[.raw 2 0x3df775f 12 0x13a02013e012e012d020c08]⟩,⟨2,1847,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x21460,0x1110010001112,[.raw 2 0x15f7f57 23 0x132020f3d0a360f34052d0a2c012b041d021c02191e13]⟩,⟨2,74768,0x1001010110002,[.raw 2 0x1f775ff 14 0x139022204013e013c012e020308]⟩,⟨2,15883,0x1001010111002,[.raw 2 0x1f7757f 14 0x1390222020306013e013c012e06]⟩,⟨2,25564,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4570.length) := [(1759,0,0),(1575,0,1),(2012,0,2),(2270,0,3),(3508,0,4),(1723,0,5),(1533,0,6),(1284,0,7),(1765,0,8),(1031,0,9),(2298,0,10),(2283,0,11),(1180,0,12),(250,1,1),(2859,1,2),(3165,1,3),(1571,1,4),(1910,1,5),(1736,1,6),(3023,1,7),(1900,1,8),(1874,1,9),(2345,1,10),(1942,1,11),(2241,1,12),(0x86eeb,1,47),(1470,2,2),(1880,2,3),(1576,2,4),(1943,2,5),(2221,2,6),(1898,2,7),(1941,2,8),(1821,2,9),(2202,2,10),(2773,2,11),(2516,2,12),(98,3,3),(1254,3,4),(2382,3,5),(2567,3,6),(2202,3,7),(2354,3,8),(2349,3,9),(1824,3,10),(1457,3,11),(2468,3,12),(0x1afd8,3,43),(0x18fb8b,3,47),(0x163ce7,3,51),(0x4d836,3,56),(62490,3,57),(52288,3,61),(1632,4,4),(1697,4,5),(1569,4,6),(2336,4,7),(1721,4,8),(1709,4,9),(1644,4,10),(1277,4,11),(1526,4,12),(1041,5,5),(2193,5,6),(2675,5,7),(2062,5,8),(2560,5,9),(1927,5,10),(1675,5,11),(2551,5,12),(1020,6,6),(2545,6,7),(2191,6,8),(2232,6,9),(2319,6,10),(2060,6,11),(2157,6,12),(282,7,7),(2633,7,8),(2439,7,9),(2298,7,10),(3255,7,11),(1696,7,12),(0x28a2d1,7,35),(1035,8,8),(2542,8,9),(1949,8,10),(1675,8,11),(2551,8,12),(1164,9,9),(2239,9,10),(2292,9,11),(1569,9,12),(0x1e77b9,9,47),(966,10,10),(1689,10,11),(2808,10,12),(657,11,11),(3211,11,12),(0x17a4e4,11,35),(93679,11,43),(662,12,12),(0x2f5d8,12,43),(0xb09f0,12,45),(0x40f64,13,52),(0x459cb,15,35),(0x6e00f,16,35),(0x2d0ae,16,52),(26189,21,35),(0x3ee7f,25,35),(14491,26,47),(52425,30,35),(94553,32,54),(42835,32,62),(491,33,43),(61204,34,43),(0x2ddd0,34,47),(0x1856dd,34,57),(0x44393,35,37),(14093,35,42),(0x442d0,35,54),(0x33347,35,56),(0x99fe4,35,59),(0x142511,35,61),(387,43,43),(34102,43,45),(26329,43,46),(69378,43,47),(1535,43,50),(5099,43,51),(13182,43,63),(0x91939,44,47),(0x1a0148,45,46),(0xc1f14,45,47),(0x2fb84,45,51),(0x9717b,45,55),(0x20bd6c,45,61),(0x24da1d,46,54),(0x29d9a,46,63),(0x5ae48,47,48),(0xcadc8,47,52),(0x1876f,47,54),(0xd9b83,47,62),(0x765cf,50,52),(0x50c7e,50,55),(0x9bfbb,50,63),(0xf89ec,51,52),(0x96698,51,57),(0xf89de,51,63),(0x5946b,52,53),(0x33600,52,57),(0x5c12d,52,61),(0x23380,53,54),(0x23a5a1,53,62),(52139,54,55),(0xd7ebb,54,57),(0xbba81,56,63),(18407,57,62),(0x1e1767,60,62),(0x117157,61,62),(0x8de9c,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(599,![0,6,40,-1,12,-15,-4,-15,-15,6,-13,25,25]),(574,![6,29,12,4,12,-21,3,-11,-21,17,-8,20,40]),(593,![17,-1,25,12,-14,-5,4,-14,-5,-40,22,20,-4]),(2067,![1,31,-7,-40,-3,14,11,-27,14,-2,2,9,-13]),(1362,![22,7,9,-25,13,-16,8,-2,-16,21,-30,-19,40]),(50,![17,36,-23,-2,-15,3,25,7,3,-40,10,10,-23]),(2624,![3,-40,21,5,-13,0,-1,10,0,-30,12,0,-13]),(1621,![7,-3,-14,-27,-19,-1,-4,40,-1,7,-7,-38,6])]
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
theorem conclusion : AffineWireTree.Solves t4570 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4570

namespace W113Vega13.C08.N4573
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4573
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4573.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x298d0e2c56ba904d40,0x110201010001,[.raw 2 0x35fddfd 12 0x141013d012e06013e020904]⟩,⟨2,0x482f40b51edb44a22,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013a02]⟩,⟨2,0x24fe242843cd0d20a,0x110101020001,[.raw 2 0x35ddffd 14 0x141013d012e06013e0135012e06]⟩,⟨2,0x1c71b3237045e0bc2,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xcfddbddb4a719bfbe,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0xff92aacf70962aa04,0x1000120111100,[.raw 2 0x1fdf55f 11 0x193e012b01261907013002]⟩,⟨2,0x12607b908bc392e26,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x13e0139012e06013a020b04]⟩,⟨2,0xef192a862f44347e,0x1001010121110,[.raw 2 0x1f77757 14 0x13e0135012e060141013d012e06]⟩,⟨2,0x2feb4522b2956701a,0x1010210101110,[.raw 2 0x1df7757 8 0x13e020a04012d02]⟩,⟨2,0x51a95f532eb10c0cc,0x1101001210011,[.raw 2 0x177ddf5 27 0x141023f0136013501340132012f042e012d022302220317013a02]⟩,⟨2,0xdd9b1cd4d0240844,0x1101021010011,[.raw 2 0x177ddf5 12 0x13e0139012e020b08013a02]⟩,⟨2,0x3e24c4b39f9bb9ca0,0x1110010001112,[.raw 2 0x15f7f57 23 0x132020f3d0a360f34052d0a2c012b041d021c02191e13]⟩,⟨2,0x11afdd80316be76e0e,0x1001010110002,[.raw 2 0x1f775ff 14 0x139022204013e013c012e020308]⟩,⟨2,0x315e7a7a5bb69673a,0x1001010111002,[.raw 2 0x1f7757f 14 0x1390222020306013e013c012e06]⟩,⟨2,0x5a271b9f50d664460,0x101201010001,[.raw 2 0x377ddfd 8 0x12d02013e020a04]⟩,⟨2,0x18e6a1e527ccffaa8,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x1ceba2728a89244e0,0x112011001011,[.raw 2 0x35f5f75 8 0x130020304013302]⟩,⟨2,0x695dd65032e053e8c,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4573.length) := [(0xf65c892504ecd2e6da,1,63),(0x5ff4d0021532dc805c,3,32),(0x2af0b3c29de223840,3,38),(0xcdffd357fcdd73e96,3,47),(0x24cbc96c55b89ea546,3,51),(0x5f95c262feac134000,3,55),(0x4fd965305ce089ae8,3,63),(0x502dc33b8af5233adc,11,35),(0x85de999661dea1f264,13,35),(0x16027113b705c145e,13,45),(0x733ec2cec3491b9d24,14,35),(0xef2cba0c3f6fdfdea,14,65),(0x2d2cd67722456ad60,15,35),(0x1eecb26468d45772f4,16,35),(0x2a73e5d4768e6e80f4,17,62),(0x1e3521d9e55b4fce52,17,63),(0xfd9dfbc60d62fedbc,20,45),(0x912d2dde3736d1d66,22,65),(0x75a86872b613e0a674,32,34),(0x1abb58b9e0a8ee4fa0,32,35),(0x21318a79b70cd58116,32,45),(0x2edc1e8d1772524e6,32,54),(0x4b2975349e4f5e1be8,33,65),(0x6a5ceb8a45926bb9c,34,43),(0x1447d18699a5343ac24,34,47),(0xfc807a8c6fb04bd29c,34,57),(0x79e96daf630c7d1c6c,35,35),(0x9ada3ad2cdb33ff90,35,40),(0xf7dcbd9557e8ec9de,35,43),(0x56df54915da3fa108c,35,46),(0x5199b87075a8440e8,35,48),(0x3ba482f389ca907cc0,35,50),(0x498bdb8835ada1f60,38,52),(0x39f26463da6bc20e8,38,65),(0x65ee575718f14f440,43,45),(0x1e2e1d345a193a7da,43,46),(0x373672e8d31b50872,43,47),(0xbcee98eab99fd9e3,43,50),(0x55d07505f36a469e8,43,51),(0x23a3c8aa8db22900b,43,65),(0x2285c938553df0b76b,44,47),(0x11a41006b9c07fad1e,44,63),(0x14c725941ae08f23f0d,45,46),(0x98b5056cc8d40fcf5a,45,47),(0x54b508975f86b7a194,45,53),(0x2289cb5d7740b7aed0,45,57),(0x324caac212b5e419a8,45,61),(0x18acfad206d225cea0,45,64),(0x40538ae8207fc42fd3,46,46),(0x249cd8edc0393b6a79,46,48),(0xa4deb8899187de1abe,46,50),(0x12004f33ad8a58fa689,46,52),(0x702ab034fadc3f437b,46,54),(0x3b70b9f1e823770ef8,46,63),(0x918c38ed73d21e7eb5,46,65),(0x3f0ffe6a3a42938efe,47,52),(0x5b5a16403e64c91432,47,62),(0x20075f8aa61d475a52,48,54),(0x25c0848e9314ceaaf4,50,50),(0x150a9bfe7d563b14c8,50,52),(0x1691de0fe0baec3fb1,50,64),(0x57108465e975d0ff51,50,65),(0x1d254f381dbfd7d3e4,51,53),(0x291de563ce84a8f353,51,62),(0x3dd6693079f0816f33,52,53),(0x40d406258f03c31c07,52,55),(0x70f5dabbdcd1facb24,52,64),(0xe33bb6b1e98439706,53,65),(0x3b11af19804699f7f6,54,57),(0x1ff2b904fb8b73e063,54,58),(0x1650e75dad00f84973,54,61),(0x210b09600e4ad01473,55,65),(0xacedddd59f5dc3acf8,57,65),(0x601bdbbe502a3bd88d,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 94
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
theorem conclusion : AffineWireTree.Solves t4573 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4573

namespace W113Vega13.C08.N4574
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4574
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4574.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x89e1a57be903399bc03c,0x110201010011,[.raw 2 0x35fddf5 10 0x12e022404013b020304]⟩,⟨2,0x17ed3a07b590ea793e0a,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013a02]⟩,⟨2,0x19876e04ca48f878e4fac,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x15b4977c507966d60dbba,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x115928c21c259daa11452,0x1000120111100,[.raw 2 0x1fdf55f 11 0x193e012b01261907013002]⟩,⟨2,0x2fd6a0b2020f92ff9d38,0x1001210101100,[.raw 2 0x1f7775f 10 0x13b020304012e022404]⟩,⟨2,0x1b599d885c4b07ebf474,0x1101110200,[.raw 2 0x3f5d5ff 10 0x1410137012d06013202]⟩,⟨2,0xad92a305bddcbeb8e0c,0x201101110000,[.raw 2 0x3f5d5ff 10 0x141012f012d06013202]⟩,⟨2,0xf1cb2be5d2313a15d8dc,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1615f334128528328216,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,0xd87d29c9ec206175993c,0x102101011001,[.raw 2 0x37ddd7d 10 0x12d0203040141020c04]⟩,⟨2,0xcbf918c5c232564aef44,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0xf4662710d73cdd046eba,0x1101021010011,[.raw 2 0x177ddf5 12 0x13e0139012e020b08013a02]⟩,⟨2,0x2caa771d96df01b1c34de,0x1210010001111,[.raw 2 0x1df7f55 10 0x132020141012f012d06]⟩,⟨2,0x15c6bc27b550db37096c0,0x1001010110002,[.raw 2 0x1f775ff 14 0x139022204013e013c012e020308]⟩,⟨2,0x8b481392b2e4295cfee8,0x1001010111002,[.raw 2 0x1f7757f 14 0x1390222020306013e013c012e06]⟩,⟨2,0xa425c80ad5cc4f9508ba,0x1012010100110,[.raw 2 0x1df77d7 10 0x141020c04012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4574.length) := [(0x20257b3a681fae60c166,3,38),(0x17a6b2a68ef4c7e8b34e44,3,49),(0x61719011ae93f9ade0854,3,51),(0x174ddc174bc92284a46082,3,57),(0x81b2b7baf92bae96867c0,3,61),(0x52d33eb5297e83b3af20,12,43),(0x2ed725bbd8e86ef90f09e,12,57),(0x1623b9d86441fcb7ac1a18,12,62),(0x64a9d69fe6bb49ede4a58,13,35),(0x28041ae35c11cabb26ffc,13,52),(0x99f2603aae83cd38314c,14,63),(0x146710e38b1807b2d34524,16,35),(0x6af7eb538308172ac896,16,63),(0x8fe25d88169b31720ffc,17,47),(0xef5e557a63cafd8c9444,17,52),(0x9f99788507f5aec3b512,18,47),(0xe81a0c6b80b7f5c4fc22,20,62),(0xa6009bd9db705a3a1476,20,63),(0x1ef7fffb3deb8a8aa27c4,22,57),(0x4d3f3ab4ff5717446128c,25,54),(0x368f260b75449278f6660,26,47),(0x42b4ff258c0303fe300d6,29,62),(0x3cea652d864375f213dc6,29,63),(0x2b57799bd9ce815f70c26,31,47),(0x969b23f84d2dfb0206e2,32,60),(0x1b5ca14f67d18e7bd7bd0,34,43),(0x5e7315601f0be4ae9ace,35,38),(0x280dea6e58f593f13a414,35,51),(0xcc6429ec610e318e35194,35,64),(0x1c40023d4974f52854e,40,43),(0x59a3043005ae3e2ca038,43,46),(0x190d18946268089352d2b,43,47),(0x1458c55b6178b9aafffde,43,48),(0x140a549410ca55dfde267,43,51),(0x84abdf3b06e067fbe58e,43,57),(0x184a848e66ef6bcdae97,43,64),(0x131c78a978531fada52a,43,65),(0xc141c71f8b999423fc280,44,47),(0x9b3d1bf01fd786664b5f,44,52),(0x1181d6de8966cbeebcde58,45,46),(0xfa64844bdc5877c3782bd,45,47),(0x2aba98e3ca0aba61948a7,45,52),(0xd9367cab03852919b358,45,55),(0x23f35496ba736b9096623,45,65),(0x1f7e043dd5d1204818cfab,46,46),(0xd05b50fbe6e757fbfb258,46,50),(0xaad384812e86732dc90e8,46,52),(0xc3f7fc27b992e67244829,46,54),(0xf03f8551161372d628257,47,50),(0xa4e2083947a42d6d84559,47,52),(0x2a9e1cc15f8e199cd835c,47,54),(0x98b9b9eafaf90f5dd6a5d,48,54),(0x109597aea25cfceb65c830,50,50),(0x1be52a2b02cd6b8c11d82,50,55),(0x21a02dd5909861e884a5bb,50,57),(0x14628f73427ca7f16ee197,50,63),(0x3a41c87a26a42978afd4f,51,52),(0xde7b644127c878f3983b7,51,57),(0x7721738471999497bc53,51,62),(0x2a4ad2d3ffdf413caa12c,51,65),(0x1116dfcdf2694c11fb6f6,52,52),(0x591887d488734caeff635,52,63),(0x11dd690efb47425f513bb4,52,64),(0x1c3ceeb9c106318d7c588,53,55),(0x89a4eee67debf7dc69ef,54,54),(0x3edd2ea83f0746b4186f3,54,57),(0x1a7b59c448a423b7b448f,54,63),(0xa25ef823d2a382f50986a,54,65),(0xa36a234b42398a6e73fa,56,60),(0x28401f8356f54d1f89481,57,57),(0x8c534680caad57f411ce0,60,63),(0xf92b2784e2bb593656e1,60,65),(0xa9ba13f83c18ffac5e80,63,63),(0x194e44b3b105c43d82434,63,65),(0x2130cb2ca563339c804db,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t4574 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4574

namespace W113Vega13.C08.N4575
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4575
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4575.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x14fa7e45e9a9b4315c0c0f00,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x1cec2e0c258919e957cf2b40,0x1000120111100,[.raw 2 0x1fdf55f 11 0x193e012b01261907013002]⟩,⟨2,0x9cb799696f4fe49dc307d80,0x112001010011,[.raw 2 0x35fddf5 8 0x12e02013b020304]⟩,⟨2,0x142542b1e0903314dea09fa0,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x7db84b4079315b01cf9b620,0x111001020011,[.raw 2 0x357dff5 11 0x12e02193e012b01261907]⟩,⟨2,0xc13f03859af165aac3b3620,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013702]⟩,⟨2,0x60ab04f568a2bc1d1ecebe0,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x15ea83e8ee0336cd15d07920,0x110201011001,[.raw 2 0x35fdd7d 13 0x1940012b01261907013f020904]⟩,⟨2,0x7c4136d5d8d28187fea7080,0x110011000211,[.raw 2 0x35f5ff5 8 0x138020133020304]⟩,⟨2,0xd7d22c27337c3444faafb60,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x221eb0af9ac1e0cbe6270c0,0x1110010001112,[.raw 2 0x15f7f57 23 0x132020f3d0a360f34052d0a2c012b041d021c02191e13]⟩,⟨2,0x2a6076ee417b4b486e632a0,0x20110101100,[.raw 2 0x3fd775f 8 0x13a02012e020c04]⟩,⟨2,0x5e172fbf01777c66a5fc520,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13a02013f013901340132012f022e012d022302220213]⟩,⟨2,0xc93e4b9886fb210e4eb3600,0x110211001011,[.raw 2 0x35f5f75 30 0x2ac40193e7d39019630062b01280a1f3c1e3c1832100a0d02c517013302]⟩,⟨2,0x3c10d5dba143bf36676fe60,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x96d8330420349934a5bc7a0,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x13e0139012e06013a020b04]⟩,⟨2,0xd1fc8e93c7b3c384974b2c0,0x110101001112,[.raw 2 0x35ddf57 10 0x1400202040139022204]⟩,⟨2,0x27f3d2bfdb6225e667b62240,0x1001010110002,[.raw 2 0x1f775ff 10 0x1390222040140020204]⟩,⟨2,0x5ae214529c36100bb728700,0x1110020001111,[.raw 2 0x15fff55 17 0x13202013f013d0239012e022c0127020d]⟩,⟨2,0x60221fa93104d8a01fc8960,0x1010010200111,[.raw 2 0x1df7fd5 36 0x3c40018c3f018c3d0f39143764325f2e052b01c82320161a15020d01f00c029d1b012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4575.length) := [(0xbc6d60273e6b326f96e504,11,43),(0x2f749c8f1796bc385cb33fc,13,43),(0x15791cb2e25f30f4ebfa0900,13,52),(0x355cab84129336cf31be6420,13,54),(0x10d8cbeccd4577d510ccfe40,13,60),(0xdc5b7dd1a2b17cdeabaed70,13,64),(0x1482a14a7f467df4b159ae40,14,14),(0x39fc8e932e712be42b559140,14,35),(0x2f4b9eba667385c9ca62b700,14,46),(0xc98511bd3460d2f18480560,14,55),(0x757a647629f12db24d1d480,14,64),(0x52d3dc529db8422250773160,15,64),(0x477eed8ffdc342dd9b78f8a0,16,47),(0xd6824402af5f44ff3d31800,17,47),(0x26dd3be567ab1d32764d4b00,17,51),(0x345a5c4e63ae61bf33930ea0,17,55),(0x15785cb20aafe7d293a7c70,18,43),(0xf29c42b5f096b2b0aba44c0,18,53),(0xa85a1ab7705f36d01f252e0,18,57),(0x4d1c5ec148dd82ab31be1040,19,46),(0x218169cb03d19ef2356982a0,20,57),(0x11fa8ac03bcb4c8aa13a4cc0,20,62),(0x203da4c247ce4db14d3fc60,20,63),(0x93d6672db6e24040e3132c0,22,56),(0x11b148f9c40d828d6bb51240,22,57),(0xfd9a91ff987c33b5a3613c0,24,24),(0x72066c7bf7d604dcfc2ae60,24,47),(0x5265434a6a45d0a79d54bc20,24,51),(0x243cbe7beea6a64094586500,26,35),(0x9b92b709f88cc0f95631760,26,47),(0x6624e2b40e378ac511b1c1f0,27,64),(0x3e1687406aebd94fecb1d40,29,45),(0x451a294b47a89a825e56baa0,29,57),(0x62260c88b8a99c3e4ede3c0,30,35),(0xb6a44b18899ea75c7f49f10,30,64),(0x865b7c3b891dd3a728c9ac0,31,61),(0x81246409604f5f70da26300,32,34),(0x16ffd1ada7f7b96e0b8bfc00,32,45),(0x4646c75a02e450193529a200,32,50),(0xa05bd703f73433feea3c4180,33,51),(0x56206b9034865aef65e5970,33,63),(0x7b1f00a973c5fbfed100e4d0,33,64),(0x1a54bbb7a4ee587b8146a26,34,43),(0xda44f1443e5553f2e987e60,35,38),(0x3252cd536aa76e7ea5656e0,35,40),(0x1f9d98fa63e99b3a9376cd00,35,41),(0x5370d7d9930d8f3026f3c40,35,42),(0x4e0f4a02452312f84fdbc60,38,51),(0x7b32ef1ece7b97da2ad398,38,63),(0xc3608af12c1b503406a7478,38,64),(0x2f107ffa4cba21e895f607,40,43),(0x6a176de91eb8017bd7380,40,53),(0x2b7a2a74d2f091ed404caf0,40,57),(0x12ea73af33aac585b3e5518,40,63),(0x2fd9c2f51711b8e5c340eb0,41,64),(0x45317a36fa28747378ed940,42,57),(0x6b436561a92f775984aca00,42,63),(0x26588071644bac05a747ca,43,43),(0x1a8202574fa1e5f98330bfc,43,45),(0xdd3307b9d554693deb57a1,43,46),(0xc75b54e6dd0029197a8f90a,43,47),(0x2cfa8eeae7badcfd0735802,43,48),(0x52b8564a1631d97e3c5723d,43,50),(0x2ccd3b496d8fcf885c012c2,43,54),(0x230e520232b6e91ca567b69,43,60),(0x4e8b7602c148e9716a95d680,45,55),(0x4f280a59f97c493ae8a75590,47,51),(0xbcd987bbc333543a4892d6d0,50,50),(0xb0c25926a5d6ed967094520,56,60),(0xebf096f2685882b810a1a0,58,58),(0x2694a94e53826bc4f1a25ad0,58,61),(0x4b97d183b61f7b5dbf3f1cd0,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4575 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4575

namespace W113Vega13.C08.N4577
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4577
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4577.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x199f315b64e10d10d518,0x2101001010011,[.raw 2 0x377ddf5 6 0x13a02013102]⟩,⟨2,0x18e43d57273cd28c0768,0x1101001010021,[.raw 2 0x177ddfd 6 0x13a02012702]⟩,⟨2,0x133d5b6e077b95c7a98e,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x5648dfac8b7c9ea02ea,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xf2c7f1132bf95ee8c90,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xbf8ef59d6be8b95efac,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x344568bfaef98d6483e,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,0x485a988f05524432dd2,0x1002100110100,[.raw 2 0x1fdf5df 8 0x133020130020304]⟩,⟨2,0xd5e663476e6082fddc8,0x110011001211,[.raw 2 0x35f5f75 8 0x138020304013302]⟩,⟨2,0x8856d735a77ad2212ba,0x110100211100,[.raw 2 0x35dfd5f 13 0x1939012b012619070136020104]⟩,⟨2,0x3a6f2884eadb27558b8,0x1001011210001,[.raw 2 0x1f75dfd 28 0x4bf36212b052a05282626321f321a02fc19321532120cf215013902]⟩,⟨2,0x2134d91506adca09b56,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4577.length) := [(0x6dafccc77da4a37a5270,3,13),(0x2ed14f915439efc07264,3,21),(0x19f24e9f50af1b956f7c,3,25),(0x6d59ae55e1063aca53a4,3,30),(0x279c105934c77724180,3,31),(0x37dc0988b9d5d9cec4bc,3,33),(0x37bb5e9aead5298d70e,3,38),(0x24d55b9db75ddd556c8,3,41),(0x218faa2ecbccc262c098,13,35),(0x171d300e3ed43a91bc7e,13,54),(0x121002b27083affe7976,13,58),(0xbfd27d05f1036e5f50a,14,52),(0x9edd8d3bed2be72772c,16,35),(0xa69857d2aa25b6d898,16,43),(0x25df220776218e482e26,16,57),(0x1d6f0c43bdd8f7925bca,16,58),(0x5518a4adbaace3a5b9c,18,43),(0xa8cd8dfbd64df7cb7a,20,43),(0x5f1b6bce4b1ad23cd380,20,49),(0x6eb4c4bfb6ddf1102f6,22,49),(0x187f67527e261e6c311c,22,52),(0x191e082da8602d299076,22,55),(0x111bcb0796e4ddf3860,24,43),(0x4ef3a4fe26274cf3834,25,35),(0x4543b2a0dc029345085a,25,45),(0x493acda5532016b2e0d2,25,54),(0x10a0c30f7b9d94d746c4,25,57),(0x19d7110437eadaf40774,25,58),(0x78c9868ec975c71cb34,27,54),(0x5ec1f6d85a6327bbdbc,29,29),(0xdbe3c1e05a7c28a794,29,43),(0x53338ede91169d1d0342,29,46),(0x38b2e9ad0fc006f50cf0,30,45),(0x2362ef2e3f30f1bdc7c0,30,57),(0x1acb132ed759a28760ea,30,58),(0x6e8fba2b8850beaae8,31,43),(0x11e01ac6d9d583c7c6ac,31,57),(0x319b3352b8b7cce6fe8,32,32),(0x14d1894459477843dc0e,32,44),(0x219b332a3c6a518773b6,32,47),(0xbc1f2685c4f411a34ce,32,58),(0x782013644b5fc2e42a,33,43),(0x29e3aa8b7dad50c0d97e,33,54),(0x2fa866ff7408450d92a6,35,47),(0x55fe9adcbbbb220860f0,35,50),(0x3e0b874c736a2843f3e6,35,56),(0x3e280be65a2c0321f958,35,58),(0xbaa72800e0776ef4538e,36,57),(0x824da126b6ae4a5bfe,38,43),(0xef21cee01060268b4a,38,54),(0x10b5bbac0f8bef18ba4cf,39,54),(0x26fa58808df943bd505a,39,57),(0x3f84ce2f08303faa1,40,43),(0x241655d998ee8bf2eb,42,43),(0x13e14e58fed1c5544e8,43,45),(0xb89ea27eead69703df5,43,50),(0x325bae923cb76ddba3,43,51),(0x1e7fd38350fe7c20fc77,44,44),(0x1138fcf2e9560c026fcc,45,52),(0xe4e8734666c9a2154889,45,55),(0x42c0a3b4663a293433a5,46,46),(0x8741293c83c281bd25a9,46,54),(0x17ba24bd1eff01fb6a58,47,47),(0x27f5b9cfb10a4274b329,47,48),(0x39e3c1abdc3d6bf3c1fd,47,50),(0x3ce9717f835c7a7ba757,47,56),(0xafb24744ca9e9f368b6,47,58),(0x1252c78459978b140258,48,54),(0x54a64e8123d4da8e736,50,50),(0x374e3ee3ccacd74c40ca,50,55),(0x1ae4315d419c6e6a71d6,51,52),(0x33ee6b8ff5ab277f200c,52,52),(0x110eb5783bf7eef7525f,52,53),(0x40550da3a69d08e09038,53,54),(0x4fdd08150f30ea6d3d3b,53,55),(0x3dc20ea9b367fc6156f,53,58),(0x4de793eadf01a9d1ac70,54,56),(0x55eed153bb029b507be9,55,57),(0x79bbe3e478cfad578c46,56,56),(0x789361c66bdb265fe686,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 102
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
theorem conclusion : AffineWireTree.Solves t4577 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4577

namespace W113Vega13.C08.N4581
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4581
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4581.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x486c7e045d72b7ae4778,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x93a155db2dd483cc1a1e,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0xb05de9d01ec051d0a0c2,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x3d92395b5bf6b30182c6,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013a02]⟩,⟨2,0x8bb787e9bd0a1810b794,0x1101021010011,[.raw 2 0x177ddf5 8 0x13b020b04013a02]⟩,⟨2,0x2032557e7253ca329e78,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b02013a020b04]⟩,⟨2,0x2980dd45b13081797130,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x6527631e388ec2fe1770,0x1001011020011,[.raw 2 0x1f75ff5 11 0x13b021939012b01261907]⟩,⟨2,0x9736bd39a19ee765f8,0x1001100111200,[.raw 2 0x1f5f57f 8 0x133020304013802]⟩,⟨2,0x2763c7b6882276101790,0x101201010001,[.raw 2 0x377ddfd 10 0x12d02013b0139013106]⟩,⟨2,0x421d181711e08a93732a,0x20110101100,[.raw 2 0x3fd775f 8 0x13a02012e020c04]⟩,⟨2,0x12b8ea3ab0d457cbd078,0x10210101100,[.raw 2 0x3df775f 25 0x13a020f3d0a3b053905360a330a2d1424041d0410020e1915]⟩,⟨2,0xc05f3592d90bb96e48e,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,0xcd9573d8e1bf46445c4,0x1110010001112,[.raw 2 0x15f7f57 29 0x132020a3c143a0a3919360f340533192d052c012b0220081d08193219]⟩,⟨2,0x14f6e394eb233909e98c,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x177afa74e66db78971ac,0x110011000211,[.raw 2 0x35f5ff5 8 0x138020133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4581.length) := [(0x6b464e2d2a4cd14f4e56,12,51),(0xf7eb93c07c49241ed670,13,54),(0x161ba06aadec8c5e13c10,13,61),(0x182ce2135bdea089092b0,14,35),(0xa6e7ccb53bc057b296,14,43),(0x5108c5a9ead26c7396e4,14,47),(0x604abfa5860105b529a,15,43),(0xac81b051bd8ba042d5c,16,43),(0x9a8292cca4402d2d4fea,16,54),(0x184c184b559f5a3e8f444,16,57),(0x1900d701cf4599b61750,17,43),(0x8d2fd60fc659c8187d0c,17,47),(0x97f43eeda936e9d05944,17,55),(0xd063b074d437fb079124,17,61),(0xd2e0d62498c37b85430,18,43),(0x474618586c2022dc5062,20,52),(0xa063ff9a0e4b659a742,21,54),(0x20e90022851580237aa02,22,52),(0x5458edeca585fbde2c0,24,43),(0x166a308ca1d014cea5c52,24,52),(0x16098ff9f63acec695dc0,25,45),(0xcd194b8d3a74a438c9ea,25,54),(0x3e1cd06466f47c99cf98,25,57),(0x2b3895943ea6d8bd1e8b2,25,61),(0xa733f62d946df3da6e8,26,43),(0x6fa4e2fc918f2b8add5c,26,54),(0x106e982446c35533d7f0,26,57),(0x1397150e7e8b0eb43260,26,61),(0x9f8ec29a2e813cde342,27,43),(0x7423a13cfc2402f88a02,27,52),(0x335f32c64aaf566cc2c,28,43),(0xabe65c8803a85ff2be,29,43),(0xb77fe5d147a2ab5deb6e,29,46),(0x78cc62f8b42d937568a2,29,61),(0x16f26335439001b1f082a,30,54),(0x9cccbcefc657a5b9c38a,30,57),(0x89575cdf8612b1489d1c,30,61),(0x72956ef1f44abe220770,31,35),(0x200969d0001c9c76330ee,31,57),(0x5437fb0c85cb85e50370,32,35),(0x21c31c5418ca65a8daffc,32,45),(0x737166563831b693d8fe,32,47),(0xb606d5c2405fdb372a1e,32,54),(0x8429917a35d3c1619f02,32,61),(0x18849e2f83edae039875a,33,52),(0x56a3507884797fe51e52,33,61),(0x18d5dabfe499544ee516,35,42),(0x2aa179dc89578532a3470,35,56),(0x24a323edc61b55066ce6,38,61),(0x6f0c161a9533e884336ee,39,54),(0x2f5bbd2980eae24fd7b,40,43),(0x1ff68f6d276ceb9057d,41,61),(0x24b282581c0d44020f70,43,45),(0x2c5f9ec0a17648b303a3,43,50),(0x503fb07f7564027d1aea,44,45),(0x4ce972784124dcd618bc,45,45),(0x5163ed534b600ff6dc657,45,52),(0x27e77bd2c980a6aeb40e4,45,56),(0xd53bbf8e93c6d5b8d0aa,45,59),(0x34de352b1e0b03350bd6d,46,46),(0x1f50b206fa7b719cf0ad5,46,54),(0x1177d1680471b5daa1f95,47,53),(0x444c1d5560d868ff43054,47,57),(0x2906065011a0ed114ecf6,50,50),(0x242c891dd41b432555565,50,55),(0x99dd71c0670ecb0a2711,51,51),(0x140acd6cb33f57e4b1a3f,51,54),(0x7122d57594b7f0410444,51,61),(0x1195816f19bece7ff1aa,52,52),(0x7905bfe268e7df0eb266,52,57),(0x1121f8daa8a80fe3d1fe8,53,54),(0x17f3c603146731a6f4e2,53,55),(0x21bd6989fdd5c027ac8cc,55,57),(0x7488f71c67660d7a2ae7,55,58),(0xa1db51ddf8b73457d66d,56,56),(0x2cb5c2fa68208e5ad9f9c,60,60)]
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
theorem conclusion : AffineWireTree.Solves t4581 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4581

namespace W113Vega13.C08.N4583
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4583
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4583.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2139d,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013a02]⟩,⟨2,17696,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,64718,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x43a82,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x1a0e6,0x1101021010011,[.raw 2 0x177ddf5 8 0x13b020b04013a02]⟩,⟨2,22121,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13b02013d0132012c06]⟩,⟨2,42113,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,13199,0x1110010001112,[.raw 2 0x15f7f57 23 0x132020f3d0a360f34052d0a2c012b041d021c02191e13]⟩,⟨2,0x461cd,0x110101020001,[.raw 2 0x35ddffd 12 0x13e022404013b0139013506]⟩,⟨2,33031,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4583.length) := [(3505,0,0),(7090,0,1),(7622,0,2),(7288,0,3),(6978,0,4),(6986,0,5),(7933,0,6),(6724,0,7),(7742,0,8),(7460,0,9),(7814,0,10),(7231,0,11),(7766,0,12),(2987,1,1),(8164,1,2),(8004,1,3),(6858,1,4),(7197,1,5),(6807,1,6),(8016,1,7),(7019,1,8),(6796,1,9),(7464,1,10),(7383,1,11),(7488,1,12),(76433,1,43),(0x28fb22,1,45),(0xb6fe7,1,50),(0x2f0087,1,52),(0x7cf65,1,54),(0x2a8c7a,1,62),(3773,2,2),(6948,2,3),(7520,2,4),(6749,2,5),(7423,2,6),(6878,2,7),(6495,2,8),(7338,2,9),(7358,2,10),(8655,2,11),(7994,2,12),(3493,3,3),(7516,3,4),(7425,3,5),(7263,3,6),(7142,3,7),(7546,3,8),(7659,3,9),(6876,3,10),(7101,3,11),(0x1579c2,3,12),(0xbd6da,3,33),(0x204e35,3,36),(79718,3,43),(0x638b9,3,47),(0xc41d6,3,50),(0x1d376b,3,51),(0x42538,3,55),(0xc1c4f,3,57),(27251,3,60),(0x4b3d5,3,62),(3784,4,4),(7520,4,5),(6873,4,6),(7836,4,7),(6996,4,8),(7300,4,9),(6916,4,10),(7461,4,11),(7426,4,12),(4140,5,5),(6515,5,6),(8343,5,7),(7616,5,8),(7500,5,9),(6091,5,10),(6444,5,11),(6050,5,12),(4032,6,6),(6465,6,7),(7111,6,8),(6707,6,9),(8659,6,10),(7412,6,11),(7915,6,12),(4033,7,7),(8147,7,8),(8196,7,9),(5284,7,10),(6403,7,11),(5816,7,12),(2883,8,8),(6244,8,9),(8275,8,10),(8150,8,11),(7622,8,12),(3321,9,9),(7336,9,10),(8043,9,11),(7418,9,12),(4526,10,10),(6445,10,11),(8052,10,12),(3675,11,11),(7391,11,12),(4097,12,12),(0x11b617,12,35),(0x470a0,12,62),(0x55d33,13,47),(16711,16,35),(7410,24,43),(0xbba66,24,47),(0x569d4,24,52),(2021,29,43),(0x8dfbe,29,62),(0x19b5c,31,57),(0x37c32,32,47),(0x1fddc,32,54),(9064,33,43),(0x8d374,33,47),(0x4e4ca,35,36),(0x3c0feb,35,45),(0x171236,35,48),(0x48f982,35,50),(0x27e07e,35,54),(0x14c919,35,59),(20229,35,61),(0x14c4eb,36,57),(0xb5900,36,62),(2790,38,43),(24156,43,47),(71367,43,50),(55824,43,51),(54654,43,53),(43905,43,59),(27071,43,60),(0x13b237,45,55),(0xacf01,45,59),(0xdaffc,46,47),(0x1c606f,46,54),(0xd36d9,46,62),(44683,47,47),(0xed5ac,47,53),(0x12bc2a,47,59),(0x4bed1,47,62),(83762,50,50),(0xace12,50,52),(0x30a9d,50,53),(0xf33a5,50,59),(0x3cb81,51,59),(0x21a482,52,53),(0x60f67,52,55),(0x3d0f1,52,56),(0x116863,52,59),(0x38c29,52,61),(0x406af,53,54),(0x185270,54,55),(0xb0ea9,54,57),(0xd9cab,54,60),(0x3b70c2,55,57),(0x2211a5,57,57),(0xb815f,57,62),(0x3a9c4,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(478,![2,0,-26,0,-4,1,11,-13,9,-9,40,-30,7]),(42335,![2,-2,-4,0,-3,2,4,0,1,-2,3,-3,-4]),(30,![19,-19,-39,-4,-34,16,40,-3,14,-20,30,-31,-35]),(17548,![2,0,2,-1,-1,-4,3,-4,0,-1,4,1,3]),(930,![16,-2,19,-7,-6,-36,26,-40,-1,-5,35,14,32]),(3428,![2,40,-28,-14,5,9,8,-5,-12,4,4,17,2]),(848,![7,-19,-7,13,-7,7,-10,27,-40,-28,20,26,11])]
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
theorem conclusion : AffineWireTree.Solves t4583 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4583

namespace W113Vega13.C08.N4586
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4586
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4586.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x12406afa,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x803f5ff,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013a02]⟩,⟨2,0x1f79707,0x1000120111100,[.raw 2 0x1fdf55f 11 0x193e012b01261907013002]⟩,⟨2,0xe7bb40,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x6619739,0x1101021010011,[.raw 2 0x177ddf5 8 0x13b020b04013a02]⟩,⟨2,0xacdcd7,0x1002100110100,[.raw 2 0x1fdf5df 8 0x133020130020304]⟩,⟨2,0x32c2279,0x121001011011,[.raw 2 0x377dd75 10 0x12e020304013d020c04]⟩,⟨2,0x119e27b,0x20110101100,[.raw 2 0x3fd775f 8 0x13a02012e020c04]⟩,⟨2,0x3307fed,0x10210101100,[.raw 2 0x3df775f 12 0x13a02013b0139012d020c08]⟩,⟨2,0x1046f2e,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02014002]⟩,⟨2,0x2a97d0b,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x5214418,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,0x722ed7f,0x1012010000111,[.raw 2 0x1df7fd5 6 0x14002012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4586.length) := [(0x643f9,0,0),(0xc85d8,0,1),(0xc80d5,0,2),(0xc821e,0,3),(0xc84ea,0,4),(0xc81d4,0,5),(0xc8331,0,6),(0xc831b,0,7),(0xc8074,0,8),(0xc82d4,0,9),(0xc840d,0,10),(0xc835b,0,11),(0xc81a9,0,12),(0x6419d,1,1),(0xc8189,1,2),(0xc8310,1,3),(0xc83f2,1,4),(0xc8330,1,5),(0xc86b5,1,6),(0xc82c3,1,7),(0xc828a,1,8),(0xc81ce,1,9),(0xc847d,1,10),(0xc842b,1,11),(0xc7fdf,1,12),(0x2b20eea9,1,47),(0xe7b59551,1,54),(0x6dbf3fc,1,57),(0x642fa,2,2),(0xc83cd,2,3),(0xc83ad,2,4),(0xc83e5,2,5),(0xc80e2,2,6),(0xc83ee,2,7),(0xc848d,2,8),(0xc8421,2,9),(0xc81c4,2,10),(0xc8298,2,11),(0xc8664,2,12),(0x641f9,3,3),(0xc82f4,3,4),(0xc83ea,3,5),(0xc83af,3,6),(0xc83a5,3,7),(0xc8405,3,8),(0xc839b,3,9),(0xc8375,3,10),(0xc83c1,3,11),(0xc83c3,3,12),(0x64c85d39,3,36),(0x10fb2a3e,3,43),(0x287af2c4,3,49),(0x1a4fd8d6,3,50),(0x79ad0de8,3,51),(0x26640b9b,3,55),(0x8d618883,3,60),(0xae20335c,3,62),(0x5410f0a,3,64),(0x641b4,4,4),(0xc81da,4,5),(0xc846b,4,6),(0xc82bd,4,7),(0xc8328,4,8),(0xc833c,4,9),(0xc825f,4,10),(0xc8339,4,11),(0xc840d,4,12),(0x642d7,5,5),(0xc812b,5,6),(0xc83af,5,7),(0xc85e2,5,8),(0xc820e,5,9),(0xc8485,5,10),(0xc82e1,5,11),(0xc8163,5,12),(0x644c5,6,6),(0xc8180,6,7),(0xc829f,6,8),(0xc85b7,6,9),(0xc83c0,6,10),(0xc8564,6,11),(0xc8592,6,12),(0x64386,7,7),(0xc7f5d,7,8),(0xc8457,7,9),(0xc84ce,7,10),(0xc834c,7,11),(0xc8504,7,12),(0x6460b,8,8),(0xc819e,8,9),(0xc812d,8,10),(0xc8205,8,11),(0xc816b,8,12),(0x642d0,9,9),(0xc82dd,9,10),(0xc83e3,9,11),(0xc85c9,9,12),(0x642bd,10,10),(0xc84da,10,11),(0xc8112,10,12),(0x64281,11,11),(0xc835e,11,12),(0x6441a,12,12),(0x2ec62b2,12,43),(0x3d6c2c,13,43),(0x3c9892b,13,47),(0x1ac7c96e,17,62),(0x96722f,24,43),(0x11fffff0,24,52),(0x22ea763,29,43),(0x5a830ed,29,52),(0x8cd00c3,31,47),(0x5906985,32,54),(0xd88387b,32,62),(0x2c56da,34,35),(0xf6ff7aa2,35,45),(0x39ec89d7,35,48),(0x8e54da81,35,50),(0x82a04d91,35,54),(0x29a69494,35,62),(0x71f1e3fb,35,64),(0x13263330,36,57),(0x4d9aa0,38,43),(0xcf63c,43,43),(0x1308335,43,45),(0x3493aa4,43,47),(0x52eefa0,43,50),(0x46cd8b7,43,51),(0x4f0be1a,43,59),(0x77465681,44,47),(0x25034e6,44,54),(0x283126d5,45,47),(0x22bd78af,45,52),(0x169f1b39,45,59),(0x399c955,45,60),(0x268ddac4,46,46),(0x2f57807c,46,47),(0x1775117e,46,52),(0x69a6591,46,57),(0xa3f4255,47,48),(0x1eea2642,47,50),(0x72291bc8,47,53),(0x1daf5139,47,56),(0x12bcdac5,47,59),(0x4ff8c500,50,52),(0x2cb6af33,50,62),(0x1cd38f37,51,52),(0x20d0f538,51,59),(0x13bea3a6,52,57),(0x30f45345,52,60),(0x20bfc2ab,52,63),(0x1377cdeb,52,64),(0x4a966f1d,54,55),(0x6aea633e,54,59),(0x40507944,54,60),(0x8da1fd0,54,62),(0x9080fa8f,55,57),(0x5ce4afc6,57,59),(0xdcaa574,57,60),(0x1d9c65d,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xc4190,![2,-1,-3,0,-3,2,2,0,3,-2,1,-3,-4]),(0xa5b4f,![1,-11,-16,0,-11,14,8,9,13,7,-13,-5,-40]),(0x109fe3,![5,40,-33,0,4,8,3,-5,-13,13,1,20,-1]),(0x3fe754,![3,10,8,0,-7,17,-25,-15,8,-40,24,18,-20]),(0x1b67e9,![4,8,-26,0,-8,12,3,-10,17,17,-1,8,-40]),(0x270ad5,![8,35,-24,0,12,-23,40,-8,-30,21,12,24,20]),(0xd2600,![7,22,-28,0,-10,16,13,-3,14,-12,8,0,-40]),(0x8e767,![4,-40,29,0,-20,21,-17,8,11,-37,-6,-6,-21]),(0x32ddd0,![9,2,-7,0,-10,5,-15,31,-40,3,18,5,-6])]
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
theorem conclusion : AffineWireTree.Solves t4586 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4586

namespace W113Vega13.C08.N4587
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4587
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4587.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x95f6cdc86241b130b6f9f6,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x3bc39c2055f7b1ecd48f9e,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1400133013206013002]⟩,⟨2,0x693b49505e501d56215f60,0x111001010021,[.raw 2 0x357ddfd 6 0x12e02013e02]⟩,⟨2,0x8c48e2406e70101ede092c,0x1000120111100,[.raw 2 0x1fdf55f 11 0x193e012b01261907013002]⟩,⟨2,0x49f2477ec8b0da61ba7cfc,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x7eff707299b49be0d52308,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x76eacc6d60e27081299336,0x101201010001,[.raw 2 0x377ddfd 10 0x12d02013b0139013106]⟩,⟨2,0x65a39aab6860e6c5e7e3b0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xcf0ed2e7dec89594172a4,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13f0224040130020304]⟩,⟨2,0x5dafddbeeba5769133732,0x1101001210011,[.raw 2 0x177ddf5 23 0x23b0239013601330132012f012e012d02230213013a02]⟩,⟨2,0xa073774db208869c37e9a,0x1101021010011,[.raw 2 0x177ddf5 8 0x13b020b04013a02]⟩,⟨2,0x1bcd1cfb1ce283ff8ae52a,0x1110010001112,[.raw 2 0x15f7f57 23 0x132020f3d0a360f34052d0a2c012b041d021c02191e13]⟩,⟨2,0x2d7458e9003b6435065172,0x200101111000,[.raw 2 0x3fdd57f 10 0x1400201330132013006]⟩,⟨2,0xd582ec94bd15e5b0bbe8e,0x100101211000,[.raw 2 0x37ddd7f 19 0x14002193f012b012a0a1d14160a150a104b0f]⟩,⟨2,0xa34c511551d0119763afd0,0x100101121000,[.raw 2 0x37dd77f 25 0x14002143f0f3c0f3b0f32012b0221061d0a14080e020d2815]⟩,⟨2,0xd159fe60d5a869102d32,0x20110100100,[.raw 2 0x3fd77df 10 0x13d02012e020c020306]⟩,⟨2,0x82672e322be736aa99c62,0x10210100100,[.raw 2 0x3df77df 14 0x13d02013b0139012d020c02030a]⟩,⟨2,0x1905af9bdab289aa8d5466,0x10210101100,[.raw 2 0x3df775f 12 0x13a02013b0139012d020c08]⟩,⟨2,0x252d0448224c836f5ac7f6,0x10120101100,[.raw 2 0x3ddf75f 8 0x13a02013b020b04]⟩,⟨2,0x6a24e28c0c3451dc4f3a46,0x1210010001111,[.raw 2 0x1df7f55 10 0x1320201400133013006]⟩,⟨2,0x199031e66a0d28de6c100c,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b02013a020b04]⟩,⟨2,0x57c16dd008f6c35dc9da2,0x1001011020011,[.raw 2 0x1f75ff5 11 0x13b021939012b01261907]⟩,⟨2,0x53c98a8edb5f4cb719bb6,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,0x11781395941fe8eab11638,0x1010010101112,[.raw 2 0x1df7757 14 0x13c013b0139013601320a012d02]⟩,⟨2,0x1085fa06a41be5444a6cb4,0x10210100110,[.raw 2 0x3df77d7 14 0x13d013b013906012d020c020306]⟩,⟨2,0x23dbcfb74afe36685bbd3c,0x1011010200111,[.raw 2 0x1d77fd5 19 0x193f012b012a0a1d14160a150a104b0f014002]⟩,⟨2,0x16e29bbc4bf573a3553e22,0x110011001211,[.raw 2 0x35f5f75 8 0x138020304013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4587.length) := [(0xaf1a46ced3b0affba1818c,3,38),(0x16a88e0b62038fce850676,3,41),(0x1402ec450f3e1d19289058,3,42),(0xd2890d8c71ccc995c73e2,13,43),(0x515044b1b336f4f5cfe2e,13,54),(0x9a9bc495e59d0c8747ecb0,14,14),(0xff6e480d8753e608eaf28a,14,54),(0x9796fd727f03a6c15a33d4,14,55),(0xdb589c1f7bc87a92aaaaaa,14,59),(0xfec5a482d6ac070589050,15,43),(0xe90856487536b4a8cc2aec,15,64),(0x4381b1c7ce190fa6a2db96,16,47),(0x19dad8f0a20eecd8d6f18fa,16,55),(0x577c1733fc98ba39a4a8ba,16,57),(0x1a2d4f13eed01fe4338184e,16,62),(0x693f7a3a2a7da3017266a,17,43),(0x36bac8a9f5322c943a4c64,17,47),(0x1391133b364976f38665da2,17,55),(0x2f14c85e934af4b5c9e2b0,18,43),(0x1c515de5beb81b77c9210a,18,52),(0x8e2ca4b66f9112f444328e,19,52),(0xf254c130dd620e88de688,20,43),(0xba0adcc080f40f651fb340,22,59),(0x1649c8475f121c62ef91d3a,22,62),(0x581043e1daa7aaab13e46,23,63),(0x59202ec183640a59045f6,24,43),(0x1893324bfc81299e18c9a72,24,52),(0x84f94444a7a5db6f3a0a8a,24,53),(0xd022fac3c66578e099b74,26,43),(0x13b425d5f0c959f0c75e6ac,26,54),(0xde219a59262c8ccdc9129c,26,59),(0x9dcf9cfc35e91eab5e88ec,27,64),(0x754eb1cb960970f396c5e,28,64),(0x3883f764229798c2cd1cc,29,29),(0x19350dc5684ed93eb50910,29,43),(0x223755384d1b91c3f5a5920,29,46),(0x16fb9e9c5ca1e64280972bc,29,52),(0xecbe9a1acd5dc255708412,29,54),(0xb4ae3c47e08fb0f9841a64,29,64),(0xc63013166f0fdb969abc60,31,61),(0x8abace1cffd2be1e470e34,32,50),(0x132d0f871f9f39b51d355c4,32,62),(0x11f698b18e2588e8995a8,33,43),(0x607d04714972e59b9a9350,33,64),(0x9cb25d50315b26ec05a9a,35,40),(0x5e7d7fcf63d5c37dcb30e,35,41),(0x1473ea4d97290664572e7,38,43),(0x14a5b1cf4b5578bd6ce98d,38,59),(0x442c9ddd997f8a8ef1c5a7,39,61),(0x5a572f361fececeea826,40,52),(0x36c11f441bfe942db813c,40,59),(0x42b196fae2cdc4dda172e,40,63),(0x77abaec34ef19643d8fa,41,43),(0x77047ae8fb208bba67b06,42,52),(0xffc6017dbb675b34cede5,42,60),(0x58e10b472920c1e217839,42,62),(0x8e135c380fca4d9e7c5f0,42,64),(0x25e53393bd23888a00bc,43,43),(0x13619ce58d715761a33230,43,47),(0x1372a541790bb668f76e200,45,52),(0x12f9c1fd495435f67334cac,47,50),(0x520c26bfa3adbc0a9c85b4e,50,50),(0xb1bc50a2b260117c077a18,50,55),(0x78c8d240f188a1af573409,51,55),(0x26095f432b9d5b75485e732,58,61)]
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
theorem conclusion : AffineWireTree.Solves t4587 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4587

namespace W113Vega13.C08.N4588
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4588
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4588.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x31ad83bf977b5d56048fe2d2,0x1000120111100,[.raw 2 0x1fdf55f 11 0x193e012b01261907013002]⟩,⟨2,0x2f5c60e0c818c9e3045f6d1a,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13f0135013306013002]⟩,⟨2,0x22e2968aeaa2c46e5c453e2,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13702013002]⟩,⟨2,0x2b454f07998ec3cbf5bdac8,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013a02]⟩,⟨2,0x20dedd83eb92cc5e8f416d1c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xae89cb9ccfe9da0ac1d8062,0x111001020011,[.raw 2 0x357dff5 11 0x12e02193e012b01261907]⟩,⟨2,0x2acf0ce22f22951de0d9513e,0x110201011001,[.raw 2 0x35fdd7d 15 0x193f012b01261907013e0133013006]⟩,⟨2,0x39b9b830213603a4ebd23dc4,0x112011000011,[.raw 2 0x35f5ff5 10 0x13002013f0135013306]⟩,⟨2,0x16e2ad66a3f183f149c14768,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1ae8a1f4d01bb1bd48f65f4e,0x110011000211,[.raw 2 0x35f5ff5 10 0x13802013f0135013306]⟩,⟨2,0x35e9871c53037601f0a3396,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x19172b895f1ceee02ef29028,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13b02013d0132012c06]⟩,⟨2,0x1584179a5c6faf0f09eae4a6,0x1001011020011,[.raw 2 0x1f75ff5 11 0x13b021939012b01261907]⟩,⟨2,0x1911e26e401c08a81e030966,0x20110101100,[.raw 2 0x3fd775f 8 0x13a02012e020c04]⟩,⟨2,0xce5230c02255a2c1f9bbb42,0x1110010001112,[.raw 2 0x15f7f57 23 0x132020f3d0a360f34052d0a2c012b041d021c02191e13]⟩,⟨2,0x14e9c0653608070dadf6a13e,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,0x24630266e5cd488377d215e,0x1110020001111,[.raw 2 0x15fff55 10 0x13202013d013b012c06]⟩,⟨2,0x3a98f559cc07a72f624df2e,0x1100101211000,[.raw 2 0x17ddd7f 33 0x12f02693d32390f380f3532343233019630142e042b2823021b161a1c1601af1b]⟩,⟨2,0x1fd60e7f29b1d3f426f245c,0x11010200111,[.raw 2 0x3d77fd5 33 0x693d32390f380f3532343233019630142e042b2823021b161a1c1601af1b012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4588.length) := [(0x40113b2507f96799236044c,13,43),(0x48b029eb2dad6891bb0ec682,13,54),(0x11afe368a8d91ff290ca88d4,13,63),(0x16e1b1b082df0b84a23be39c,14,14),(0x8fb93123bb7c40061abe2324,14,35),(0x375630b453b647fa28fa6d1a,14,56),(0x4cfd7745f0b7128868481fea,14,63),(0x4d94a6b23b15b44122c148c,15,43),(0x8612bd282e4dad3e1a532f5a,15,63),(0x2c41f88967ef677a7bd31cc,17,43),(0x73d36475e17acf2f3a72c70,17,47),(0x8be2b636758af5935bc2fdae,17,51),(0x7f5f6cea2bbf411ddba346c4,17,55),(0x30e6a68f2359dc5b7753286,18,43),(0xe084994bd97f362aee6971a,18,46),(0x1f3169b45a532ad2f40dfb3e,19,46),(0x2ee5d0e628b29bb5ddf84906,20,59),(0x9b0205d9f3a213639906d6,22,59),(0x2d613a606281de93b6168768,22,63),(0x496c5fc1565a61ea0d41916,23,43),(0x207dcc95cd9fa9e45c690048,24,24),(0x9a23938e60dee4ec69d8dd8,24,51),(0xff80c25814315e97ac20336,24,52),(0x3a931272e0bc23b58bcfa3c4,24,53),(0xaf23ae90c532cdcd825afeba,24,62),(0x50cdbca8145147bf73b0fcb2,25,46),(0x23ccc937546756503dddfe60,25,52),(0x703a690b0cca0c965421518c,26,35),(0x47c4102907a71c8c55f478fa,26,55),(0x24a553ba470b105ed5d5511a,27,52),(0x760d599a7d8db07951b576bc,27,63),(0x20963d67cfe9237dd75eef88,29,45),(0x12ffff96a80b6918f6f2719e,29,52),(0x734500c1e61e4ecfccccca94,29,59),(0xfe86454a390b2d895778a5c,30,35),(0x128bfd6698790f783b3f9d6,30,51),(0xfcbd317431e0f52672c7546,30,52),(0xbf24f885b206c37b5f0e5a6,30,57),(0xc88fd56017547f67b675746a,30,63),(0x140ef2842553cbd1659746f6c,31,35),(0x425907700c837a310ac5ac8,31,43),(0xce2199ccb3fc0bf10c43a61a,31,51),(0x14f14c0a01f25866afc80e9c,31,61),(0x1f33f40c68ad2185bb47880,31,63),(0x3a770cd6184e3b629f6b214,32,45),(0x25e8c426da098891bc0a9fc0,32,50),(0x51cc5fae459898c297ec78fc,32,57),(0x2729f24f4110ca265e719e8,33,43),(0x3f591836927cfed08b833280,33,51),(0x5731afbf7ccafe86e0cfa580,33,54),(0xfdd6b43edb004a068a58542,33,57),(0xbcb0d31413bde78b17706c04,33,63),(0x125688d83ac38352e47a330c,35,40),(0xfbfb04339a3dcc3f3899818,35,41),(0x1dee01abb2bea022001cedfe,35,42),(0x17f54f7efec09a817f46ace,38,54),(0x9f2993608602aff5bda5692,38,63),(0x245787bd893d5dc5cf50ac3d,39,54),(0x3afe5d3a07d85398c9f8b4,40,43),(0x34d2401f7a4419d4a0b56,41,43),(0xc2d74662d7b8d30cfab9ba,41,52),(0x142fbe6136a44029857297,42,43),(0x2106e94ae6644dc5ce96077,42,63),(0x1979bfe2e827f71b29fe08,43,43),(0x6ec1380f82d4836e4f13e38,43,47),(0xcd4e131503b12d46a543c7c9,45,60),(0x9a1776834f38688a27041c24,47,57),(0xfc8f030b356fb2d065c92f1b,50,50),(0x25aadc9af1d122aa407441fa,54,60),(0x98acd421fa49c424dde922f3,60,62),(0x101dbc664186ee51b075c04ee,61,61),(0x1dd7fc41b877050bfeb71a48,61,62),(0x681c39fecac3988936916678,62,62)]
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
theorem conclusion : AffineWireTree.Solves t4588 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4588

namespace W113Vega13.C08.N4589
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4589
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4589.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3b7cc,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013a02]⟩,⟨2,0x21b4b,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,72068,0x112001010011,[.raw 2 0x35fddf5 12 0x12e02013c013a0133020308]⟩,⟨2,0x469de,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,83164,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,75291,0x1001011020011,[.raw 2 0x1f75ff5 11 0x13b021939012b01261907]⟩,⟨2,40946,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩,⟨2,49038,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013702]⟩,⟨2,8525,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4589.length) := [(4758,0,0),(9960,0,1),(10772,0,2),(10629,0,3),(9905,0,4),(10488,0,5),(10573,0,6),(10663,0,7),(10511,0,8),(10179,0,9),(10470,0,10),(10624,0,11),(10582,0,12),(5292,1,1),(10120,1,2),(10396,1,3),(9989,1,4),(10494,1,5),(10473,1,6),(10259,1,7),(10447,1,8),(10685,1,9),(10494,1,10),(10376,1,11),(10186,1,12),(0x4a7e4,1,45),(0x1bdca2,1,60),(5542,2,2),(10220,2,3),(10231,2,4),(10078,2,5),(10089,2,6),(10567,2,7),(10197,2,8),(9595,2,9),(9802,2,10),(10300,2,11),(10718,2,12),(5106,3,3),(10516,3,4),(10244,3,5),(10212,3,6),(10217,3,7),(10238,3,8),(10317,3,9),(10237,3,10),(10224,3,11),(10258,3,12),(0x54475,3,13),(0xfbdbc,3,16),(0x382a7,3,20),(0x2bc2d,3,25),(0x172d11,3,35),(0x1049f1,3,39),(0x4ac9d,3,50),(0x3d9ce,3,51),(0x2de96,3,53),(0x7d3c62,3,55),(0x64937,3,57),(0x1df0a6,3,59),(5247,4,4),(10453,4,5),(10520,4,6),(10406,4,7),(10446,4,8),(10382,4,9),(10591,4,10),(10471,4,11),(10159,4,12),(5154,5,5),(10251,5,6),(10177,5,7),(10277,5,8),(10467,5,9),(10398,5,10),(10244,5,11),(10211,5,12),(5093,6,6),(10224,6,7),(10240,6,8),(10374,6,9),(10325,6,10),(10175,6,11),(10331,6,12),(5145,7,7),(10254,7,8),(10016,7,9),(10053,7,10),(10295,7,11),(10443,7,12),(5139,8,8),(10374,8,9),(10311,8,10),(10249,8,11),(10288,8,12),(5457,9,9),(10767,9,10),(10321,9,11),(9999,9,12),(0x2ac14e,9,52),(5198,10,10),(10152,10,11),(9986,10,12),(5074,11,11),(10336,11,12),(5150,12,12),(0x6c321b,12,35),(0x16443d,12,55),(0x3b56e0,12,60),(42646,14,43),(2403,17,43),(58975,18,43),(29730,20,43),(0x4104d,20,52),(0x116fef,20,60),(45492,24,43),(0x20530,24,52),(0xc4df6,29,35),(29299,29,43),(82732,29,47),(0x23e81,29,52),(0x9379a,29,57),(0x5a1f0,30,54),(9363,31,43),(0x7019a,31,57),(0x190a8,32,46),(44059,32,47),(0xaeaf3,32,54),(3375,33,43),(0xadb74,35,45),(0x3f4e9,35,46),(0x15249a,35,50),(0x166393,35,51),(0x75479,35,59),(0x242644,35,60),(0xa7765,36,57),(992,38,43),(0xefa00,39,54),(39041,43,47),(19563,43,49),(25148,43,50),(0x1d42f,44,46),(0x31d66,44,54),(0x17a4a0,45,47),(0x5ac41,45,52),(0x120f34,45,59),(0x1593a5,46,46),(0xd56b8,46,47),(0xc0b50,46,60),(0xa49b5,47,48),(0x1c7ab,47,50),(0x1565a5,47,53),(0x9a7b4,47,56),(0x1b4410,47,57),(0x7d964,47,60),(0x9bf4a,48,52),(0x9a68f,49,57),(0x113a82,50,52),(0x188335,51,52),(0xac04d,51,55),(0x38025,52,58),(0xa1429,54,55),(0xa093f,54,58),(0x2420d5,54,59),(0x88371,55,55),(0x388fe1,55,57),(0x280908,57,58),(0x125a12,57,60),(72627,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2542,![4,-16,5,0,-11,4,22,6,5,3,-20,4,-40]),(1518,![9,-13,40,0,-11,-8,-6,16,-3,-33,-22,2,20]),(36010,![2,3,3,0,-1,-1,0,-2,1,3,-1,-4,-1]),(0x35708,![2,2,1,0,-3,3,-3,1,-4,-1,2,1,-3])]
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
theorem conclusion : AffineWireTree.Solves t4589 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4589

namespace W113Vega13.C08.N4590
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4590
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4590.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,54021,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x39a91,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013a02]⟩,⟨2,0x359b0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x2fb2f,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,65019,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x29cb7,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013502]⟩,⟨2,28520,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013b02]⟩,⟨2,30129,0x110011001211,[.raw 2 0x35f5f75 8 0x138020304013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4590.length) := [(2286,0,0),(4746,0,1),(3831,0,2),(3840,0,3),(3085,0,4),(3938,0,5),(4006,0,6),(3973,0,7),(3333,0,8),(3575,0,9),(4273,0,10),(4210,0,11),(4258,0,12),(1963,1,1),(3785,1,2),(0x2abda2,1,3),(3451,1,4),(3999,1,5),(4292,1,6),(3685,1,7),(4174,1,8),(3019,1,9),(0x885c7,1,10),(4064,1,11),(0x5c2aa,1,12),(0x2de13b,1,35),(0x1d9658,1,46),(0x4547e,1,47),(0x54759,1,52),(0x31d9ed,1,54),(1673,2,2),(3771,2,3),(3884,2,4),(4383,2,5),(3723,2,6),(3980,2,7),(3994,2,8),(4398,2,9),(4014,2,10),(3923,2,11),(3083,2,12),(1773,3,3),(4116,3,4),(4059,3,5),(4026,3,6),(3707,3,7),(3988,3,8),(3979,3,9),(3907,3,10),(3922,3,11),(3948,3,12),(73959,3,14),(0xe6fb8,3,24),(0x3daf6,3,25),(0xf1b12,3,36),(99381,3,43),(0x16b9fd,3,47),(0x18fb33,3,50),(0x112408,3,51),(0x1909f6,3,55),(0x29faab,3,56),(1865,4,4),(4455,4,5),(3907,4,6),(4050,4,7),(4748,4,8),(4040,4,9),(3404,4,10),(3625,4,11),(3561,4,12),(1679,5,5),(3850,5,6),(3521,5,7),(3635,5,8),(3949,5,9),(4069,5,10),(4236,5,11),(4792,5,12),(2535,6,6),(3589,6,7),(4509,6,8),(3283,6,9),(4167,6,10),(3630,6,11),(3368,6,12),(2340,7,7),(2754,7,8),(4818,7,9),(4532,7,10),(3769,7,11),(3969,7,12),(2234,8,8),(3954,8,9),(4132,8,10),(4213,8,11),(4207,8,12),(2191,9,9),(3198,9,10),(3543,9,11),(4201,9,12),(1893,10,10),(3545,10,11),(3533,10,12),(2112,11,11),(4014,11,12),(1516,12,12),(0x7645a,12,35),(0x2d15d,12,43),(26875,13,43),(0x91bde,13,47),(0x4f161,13,52),(5718,15,43),(1720,17,43),(64796,24,43),(0x6acfa,24,47),(0x9c8d9,24,52),(0x4cf21,24,59),(0x5a910,25,46),(0x204ef,25,59),(0x5f642,29,35),(21567,29,43),(0x6df5c,29,47),(0x8d0b6,30,59),(0x2413e,32,47),(15431,33,43),(0x33919,33,47),(0x5bff6,33,52),(0x2c78c8,35,36),(0x28ba0c,35,45),(0x3c6348,35,50),(0x25ac80,35,54),(0xa294d,36,52),(52573,36,59),(1133,38,43),(0x10718e,39,47),(0x1dd10,39,52),(0x8914e,39,59),(1244,43,43),(12390,43,46),(34945,43,47),(79538,43,59),(0xe108b,45,55),(0x2dd5a,46,46),(0xfc51f,46,54),(0x1bd342,47,53),(8472,50,50),(0x62452,50,52),(7889,50,54),(0xc6de9,51,52),(0x91b45,52,53),(12084,52,55),(0x1b8df2,53,54),(0x19614f,54,55),(0x94823,54,56),(0x189b66,55,57),(0x6ad20,55,59),(0x79e48,56,59),(0x277ce,57,57),(32359,57,59),(0x3aa33,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(279,![3,-10,24,1,4,-22,-3,-14,-21,7,5,17,40]),(573,![11,22,-7,-40,-16,8,-9,28,-38,15,9,-9,5]),(869,![20,29,-32,2,-11,-6,40,-28,-6,-3,38,6,-9]),(1029,![5,7,17,3,-7,1,-9,-5,15,-40,4,10,-11]),(98106,![3,3,3,0,-3,-2,-1,3,-2,1,1,-4,-1]),(197,![10,15,4,0,0,-6,-22,-21,-20,11,3,30,40]),(906,![34,35,-23,-1,-28,3,40,-29,-1,-17,22,18,-24]),(907,![7,14,12,0,-6,2,-4,15,1,-40,-5,-10,17]),(1218,![2,32,-7,0,17,-21,-1,-40,-30,31,31,34,37]),(1370,![7,-4,-31,-1,-12,12,17,-14,1,21,15,5,-40]),(940,![17,7,-1,-22,-21,1,-13,38,-40,13,11,-9,0])]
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
theorem conclusion : AffineWireTree.Solves t4590 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4590

namespace W113Vega13.C08.N4593
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4593
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4593.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x195b6,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x49372,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x19bf6,0x1001010200011,[.raw 2 0x1f77ff5 30 0x1380137013606012a0129012803261e2166200a1e141a0a160a13029815]⟩,⟨2,33751,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x20534,0x1001010100012,[.raw 2 0x1f777f7 35 0x1380137013606193905341e322331412d022b12212020041f0618041602110a0e6e1b]⟩,⟨2,0x37182,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,29530,0x110101211100,[.raw 2 0x35ddd5f 30 0x12a0129012803261e2166200a1e141a0a160a1302981501380137013606]⟩,⟨2,69435,0x110211001011,[.raw 2 0x35f5f75 27 0x32393737232f142c012b05275a24181f0a1e021d02176e17013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4593.length) := [(3404,0,0),(7654,0,1),(6004,0,2),(6719,0,3),(7899,0,4),(6937,0,5),(7538,0,6),(6803,0,7),(7205,0,8),(7914,0,9),(7151,0,10),(5933,0,11),(6181,0,12),(2772,1,1),(8774,1,2),(8289,1,3),(7351,1,4),(6217,1,5),(7138,1,6),(7501,1,7),(5419,1,8),(6626,1,9),(6801,1,10),(7671,1,11),(7787,1,12),(0x192969,1,55),(0x9986a,1,57),(2379,2,2),(5660,2,3),(7573,2,4),(7616,2,5),(7522,2,6),(6145,2,7),(8560,2,8),(8294,2,9),(7321,2,10),(5847,2,11),(5837,2,12),(3430,3,3),(7199,3,4),(6930,3,5),(7701,3,6),(6547,3,7),(7181,3,8),(7535,3,9),(7580,3,10),(6872,3,11),(0x12147b,3,12),(0xe916d,3,24),(0xa2efed,3,36),(52876,3,49),(0x19782b,3,50),(0x193f2f,3,51),(0x13e361,3,53),(0x478a8,3,56),(3191,4,4),(6685,4,5),(6965,4,6),(6812,4,7),(6069,4,8),(6303,4,9),(6912,4,10),(7894,4,11),(8074,4,12),(0xd58e9,4,47),(3612,5,5),(6513,5,6),(7199,5,7),(7507,5,8),(6693,5,9),(6764,5,10),(7012,5,11),(6811,5,12),(3450,6,6),(7227,6,7),(5413,6,8),(6636,6,9),(6909,6,10),(8481,6,11),(8183,6,12),(61201,6,51),(0x32fefd,6,54),(0xfa4e1,6,55),(3320,7,7),(8017,7,8),(7269,7,9),(7310,7,10),(6440,7,11),(6534,7,12),(3448,8,8),(5713,8,9),(6282,8,10),(8042,8,11),(7427,8,12),(2855,9,9),(6861,9,10),(8421,9,11),(8423,9,12),(3496,10,10),(7738,10,11),(7548,10,12),(2600,11,11),(5872,11,12),(3059,12,12),(0x289830,12,35),(60060,13,47),(0x28d54,14,54),(31199,14,57),(0x26992,20,54),(0x3df8c,21,54),(0x52717,24,35),(5749,24,43),(0x3ed32,24,56),(22782,25,43),(0x9b70d,25,47),(0x561c0,25,51),(19498,25,54),(0x117033,25,55),(0x19703,25,57),(0x1bf92,27,47),(80662,28,47),(0x1e81d,29,47),(57362,30,47),(0x68ea9,30,54),(22752,30,56),(79085,31,49),(88210,31,51),(49068,31,54),(0xa80c6,31,56),(0x212d7,31,57),(0x467f5,32,47),(0x8092f,35,36),(0x255e0,35,49),(0x1a96ca,35,55),(0xe655c,35,57),(117,38,43),(817,41,47),(21159,43,44),(60443,43,45),(27277,43,51),(11311,43,52),(21835,43,53),(50802,43,55),(57439,43,57),(0x2b14c,44,47),(0x848aa,45,57),(0x111353,46,47),(0x7bb75,47,53),(0x2a823,47,55),(0x11f644,48,55),(0xb05ae,48,57),(73677,49,54),(0x8ef9c,50,56),(0x47b1c,51,52),(0x8cfe1,52,53),(19216,52,54),(0x230cd,52,55),(0xb0972,52,56),(42966,52,57),(0xe5653,53,54),(56404,53,56),(0x1bb0b2,54,56),(51601,54,57),(0x4bdf0,55,57),(0x488b8,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(228,![36,0,28,3,-38,-10,-2,-20,-9,-33,0,28,40]),(1009,![2,36,2,-9,22,-17,37,-40,-22,32,-3,2,15]),(770,![3,9,-3,-34,-18,6,-2,-21,40,4,-13,-3,-11]),(276,![15,-33,40,17,-14,-2,-28,24,-28,-29,-15,35,22]),(351,![14,34,-21,-2,-9,4,10,4,-16,-40,22,4,20]),(2296,![16,-9,12,3,-17,1,-11,13,-9,-40,7,12,20]),(688,![7,27,-20,31,13,-23,36,-1,-40,4,28,7,21]),(13,![4,40,-36,-25,-7,11,-25,-7,-1,1,-10,31,9])]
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
theorem conclusion : AffineWireTree.Solves t4593 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4593

namespace W113Vega13.C08.N4594
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4594
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4594.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2da6e,0x1200100111100,[.raw 2 0x1fdf55f 15 0x13901330132012f0203020b013002]⟩,⟨2,0x2bf6c,0x200100111100,[.raw 2 0x3fdf55f 10 0x1390203040130020c04]⟩,⟨2,0x3b49c,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x39a35,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,64079,0x1211011000011,[.raw 2 0x1d75ff5 10 0x130020c040139020304]⟩,⟨2,50639,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,39287,0x1001010100012,[.raw 2 0x1f777f7 38 0x138013701360602933102932d0c2b012801260182216e200a1f0a160a116e0e03f40304d819]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4594.length) := [(13007,0,0),(26180,0,1),(25717,0,2),(25984,0,3),(26137,0,4),(26301,0,5),(26109,0,6),(26033,0,7),(26094,0,8),(26115,0,9),(26175,0,10),(25777,0,11),(25998,0,12),(12962,1,1),(26451,1,2),(26060,1,3),(26033,1,4),(25799,1,5),(25999,1,6),(26113,1,7),(25938,1,8),(26017,1,9),(25819,1,10),(26267,1,11),(26202,1,12),(12301,2,2),(26088,2,3),(26310,2,4),(26803,2,5),(26187,2,6),(25786,2,7),(26520,2,8),(26108,2,9),(27004,2,10),(25426,2,11),(25481,2,12),(0x20b886,2,54),(13051,3,3),(0x4161c9,3,4),(26052,3,5),(26059,3,6),(26062,3,7),(26090,3,8),(26063,3,9),(26096,3,10),(26100,3,11),(26055,3,12),(0xf7fe7,3,15),(0x1c3183,3,25),(17814,3,27),(0x177b18,3,31),(0xbe4df,3,32),(0x131c7c,3,33),(0x2f5f6e,3,36),(0x3bdd3,3,39),(39976,3,43),(0xf4651,3,53),(0x2582b3,3,57),(13011,4,4),(25985,4,5),(26057,4,6),(26132,4,7),(25940,4,8),(26086,4,9),(25810,4,10),(26042,4,11),(26201,4,12),(12819,5,5),(25929,5,6),(26169,5,7),(25808,5,8),(25994,5,9),(25562,5,10),(26394,5,11),(26288,5,12),(13011,6,6),(26054,6,7),(26030,6,8),(26022,6,9),(25977,6,10),(26157,6,11),(26083,6,12),(58857,6,32),(0x90ab2,6,52),(0x23909f,6,55),(13003,7,7),(26132,7,8),(26068,7,9),(26234,7,10),(25954,7,11),(25961,7,12),(12976,8,8),(26027,8,9),(25839,8,10),(26317,8,11),(26237,8,12),(13003,9,9),(26032,9,10),(26118,9,11),(26075,9,12),(12760,10,10),(26532,10,11),(26405,10,12),(0x184015,10,47),(12919,11,11),(25817,11,12),(12890,12,12),(34879,12,43),(0xf925d,12,47),(36567,13,55),(0x682b6,14,54),(13603,20,43),(0x34929,24,35),(74057,24,54),(0x564ee,24,55),(7215,25,43),(0x5b0ae,25,44),(0x43cfe,25,45),(0x3f8b8,25,51),(0x3a3c6,25,52),(0x63077,25,55),(9392,29,29),(25163,29,43),(0x495db,29,45),(0x1dd2c,29,47),(0x71b21,29,52),(0x666b3,31,49),(0x6918f,31,54),(0x2468e,31,57),(0x236d2,32,36),(9216,32,47),(0x4a2ab,32,54),(54127,32,56),(0x7a5c6,32,57),(0x18a945,35,36),(0x289af,35,53),(0x9a877,35,56),(0x219f33,36,54),(0xb6924,36,55),(0x1205b6,36,57),(0x22c6f,39,45),(0x6cad4,39,52),(0xb88fa,39,57),(72583,43,46),(0x188ec,43,47),(39597,43,51),(5617,43,52),(71625,43,54),(26202,43,55),(14937,43,56),(0xafa9f,45,55),(0x4541f,46,47),(0xa59ad,47,47),(0x7c053,47,51),(0xab023,47,52),(0x3072d,47,54),(0x118b89,49,54),(0x162dfe,49,56),(0x1eb23,49,57),(0x4c9f9,50,50),(0x161a8f,50,56),(0x3c46e,51,56),(0xac0f0,52,52),(47195,52,54),(0x2cc1d5,53,54),(0x65b1c,53,56),(0x49dfa,53,57),(0x1514be,54,56),(0x52199,54,57),(0x10f822,56,57),(0x51f58,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1680,![9,-11,40,0,-7,-21,-4,7,-12,-2,-25,18,15]),(73563,![3,-2,2,0,-4,3,-1,-2,0,-4,1,0,-2]),(9996,![1,1,0,0,-2,-1,-1,0,4,3,-3,-1,-4])]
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
theorem conclusion : AffineWireTree.Solves t4594 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4594

namespace W113Vega13.C08.N4596
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4596
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4596.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x61ac4c70e4f4565c5c92,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0x9996783b9908ffa0ff57a,0x1001010121000,[.raw 2 0x1f7777f 27 0x139020f33012b142408210420061e061d021902100a0e0a012817]⟩,⟨2,0x10cfda9dfc3c09307ce14,0x1001010121010,[.raw 2 0x1f77777 29 0x1390201040a380f330531052d012b1e2404210a20021f021d0a0e2817]⟩,⟨2,0xf50a8db929da2c6103588,0x1001020111000,[.raw 2 0x1f7f57f 27 0x139020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x3af7209f272dd3df7450a,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x6a3581f676feedab93536,0x1001011200011,[.raw 2 0x1f75ff5 23 0x13602010414370f33012b10200214021108101e032811]⟩,⟨2,0xadb57a6356d34c6465768,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f020137020204]⟩,⟨2,0xb568cda6cf649926e5494,0x1002010111000,[.raw 2 0x1ff757f 25 0x1390232384b374b343233012b012a32241e210a200a0e6415]⟩,⟨2,0xb74561970f7c483c86e38,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x3d3ded1cac9faff5e5350,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x489e2201722db69af11b2,0x1101001210001,[.raw 2 0x177ddfd 29 0xf3819370a360f3423333c2f0a2e0a2d022b5a230812120e5a19012702]⟩,⟨2,0x363a0b1721ae42729c542,0x1001010211000,[.raw 2 0x1f77d7f 24 0x139024b374b34032b032a01962464230a211e200a0e6413]⟩,⟨2,0x2318e1185c5f5eae2a5d2,0x1100101211000,[.raw 2 0x17ddd7f 35 0x12f023738018c370a3541344b33062b018c2701aa230420101b08161e155a0201eb1b]⟩,⟨2,0x6606a0487e4e755888e1a,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xc33b64a76179384912fe,0x101001210011,[.raw 2 0x377ddf5 10 0x12d0223020106013102]⟩,⟨2,0x788511358566c5bcdf1f8,0x211010000111,[.raw 2 0x3d77fd5 8 0x137020204012f02]⟩,⟨2,0x5b0130ff967beed351764,0x110100211100,[.raw 2 0x35dfd5f 23 0x14370f33012b10200214021108101e0328110136020104]⟩,⟨2,0x5f2793768df4cc7e359ea,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x7cc9d9a243b5e10d3318a,0x11010200111,[.raw 2 0x3d77fd5 35 0x3738018c370a3541344b33062b018c2701aa230420101b08161e155a0201eb1b012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4596.length) := [(0x1cefae7c9106183242ca0c,12,14),(0xf3b05f17d184f43b522f0,13,35),(0x327747fead0078ac86c20,13,43),(0x2d2cfd56e5732533b4251c,13,52),(0x1021340146bfb4803c8808,13,55),(0xcbb39a4b2c20eb996d646,13,57),(0x142a25930155ad1e67206e,14,46),(0x1a792d9aa6d7717dc7a2e,14,47),(0x1cb613fa1b35dff8621d8,14,51),(0x830da69db567142675978,14,52),(0x2be18317e6ff8e80c0bc8,14,54),(0x22cca22969cab589f9846c,16,47),(0x114c9b1d9b78b6f6c2e48,16,52),(0x1ca3a1e251de9ca65f35b8,16,57),(0xffe3e42ada0bf0797709a,17,47),(0x255eef0c47ac0bf284b5c,18,43),(0x1ae95802b9f3c95dae3ea,19,43),(0x35fb24ed836f2c16af55a,19,52),(0x124cc75d8f7a6b70dd77f0,20,55),(0x1545c139fd6b91a4019ce,21,55),(0x82a273fe1b84e66407d6e0,22,36),(0xc97cd6fcb3b0b02a22a8,22,43),(0xfc78641c99882b00ccc70,22,57),(0xf7477005245c209e13918,24,35),(0xbd1ec428497b7678f22a2,24,52),(0xc9419724a3b83743dd20a,24,54),(0x119293f60f0d1a1b9dda0,25,43),(0xbf9923f9eee614eee01ec,25,47),(0xd23136f4fbc3ccfab2974,25,50),(0x86885e6b75251668052d4,25,51),(0x79618783d3caee05e6c058,25,52),(0x40e3bd81e09eaeb15ca204,25,55),(0x3f34533e183b56ba37d688,25,56),(0xe4ea998047ea2491c24e4,25,57),(0x766c2238a05dfd4d1a302,26,52),(0xcd09b1ca312820afabe38,26,57),(0x16506e6019c4c9af169ae0,27,52),(0x3ba045b69c1f74ffd134ce,27,55),(0xb2585cc7b39bcf2fd9210,29,51),(0x271a6df799cb8f3c12be84,30,36),(0x136d3e3acb70b7ed9a3e06,30,52),(0xb804325675b64df64e88,30,54),(0x16edc5506b117796e86a94,31,54),(0xc91584f2886c02fb0b650,31,55),(0x21f074445f70b9c033c34e,32,45),(0x384dc709a425e04bb379e,32,47),(0x3f1c780f0dbad942791d2,33,52),(0x4160e24cfeeca3ede37c6,35,38),(0x226b1138b992e523a9d4,35,40),(0x2fcf219adbe711287ff82,35,43),(0x22dbf8a4422c6461dca3b4,35,47),(0x2a00867d87c03602741a0e,35,50),(0x2c033d7c9e6fae56611b,37,43),(0x1340f6ce34a6415981220,38,55),(0xde0002813a7bb1ce62,40,43),(0x13e835e3802a33a8ffb63,41,57),(0xcba5d406daaff80ee46f,42,54),(0x1d370d55b6b31140b0fa,43,44),(0x1f6a2a2c5f06cdb5d55bb,43,46),(0x2cadcb704481ec8c2f8a,43,48),(0x1f86d1679e62b26c068cf,43,52),(0x65313867fb9890e1f9f2d,43,57),(0x56efd4b689ee07ca6d6791,45,45),(0x2026fd2a30af9c734a244c,45,54),(0x3329b20996f1ce269d142c,46,46),(0x24cdebd2980f664645d4f4,46,51),(0x4041a27fde86d65596cd84,47,47),(0x20996bc1c85d041f02afc8,47,50),(0x33b6d1cf51d3a14f240d8c,50,50),(0x128b0ed94f65c1f8d1d3a6,51,51),(0x420058c41e6e43f2566388,51,52),(0x45c5f39895a45fbc8f578,56,56),(0x3a93ab5239eb3e14d25ce7,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 108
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
theorem conclusion : AffineWireTree.Solves t4596 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4596

namespace W113Vega13.C08.N4597
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4597
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4597.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3b6a429,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502012e022404]⟩,⟨2,0xc7b867,0x1001010111200,[.raw 2 0x1f7757f 6 0x13502013902]⟩,⟨2,0x14b76714,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xb3f2932,0x1001010110002,[.raw 2 0x1f775ff 28 0x7d374b364b354b333231322f062b01281e190a1001e1150139020304]⟩,⟨2,0x45b2753,0x1001010111002,[.raw 2 0x1f7757f 31 0x1af377d367d3501af2f0c2b02281419281828161e1402de03039017013902]⟩,⟨2,0xbed37e4,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x1ed6e63,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x231f1cd,0x1000121111100,[.raw 2 0x1fdd55f 10 0x1350224020606013702]⟩,⟨2,0x65ec95,0x101001210011,[.raw 2 0x377ddf5 10 0x12d0223020106013102]⟩,⟨2,0xdbfd9c,0x211010000111,[.raw 2 0x3d77fd5 8 0x137020204012f02]⟩,⟨2,0x17c3392,0x11010200111,[.raw 2 0x3d77fd5 35 0x3738018c370a3541344b33062b018c2701aa230420101b08161e155a0201eb1b012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4597.length) := [(0xd603a,0,0),(0x1ac413,0,1),(0x1ac931,0,2),(0x1ac79f,0,3),(0x1ac57d,0,4),(0x1ac874,0,5),(0x1ac771,0,6),(0x1ac8b0,0,7),(0x1ac7e9,0,8),(0x1ac94d,0,9),(0x1ac97e,0,10),(0x1aca97,0,11),(0x1ac713,0,12),(0xd618f,1,1),(0x1ace0c,1,2),(0x9f26ae00,1,3),(0x1ac742,1,4),(0x1ac0dc,1,5),(0x1ac59a,1,6),(0x1ac53f,1,7),(0x1ac9bd,1,8),(0x1acc4a,1,9),(0x1ac65f,1,10),(0x1ace3c,1,11),(0x1ac516,1,12),(0x4f99cd37,1,35),(0xb0293db,1,49),(0x1544319e,1,51),(0x4dc63ecf,1,52),(0x26086d81,1,54),(0x83c0af24,1,55),(0x47657309,1,56),(0xd60d9,2,2),(0x1ac373,2,3),(0x1ac7d6,2,4),(0x1ace50,2,5),(0x1acb02,2,6),(0x1ac5c5,2,7),(0x1ac155,2,8),(0x1ac3c8,2,9),(0x1ac8a1,2,10),(0x1ac2c4,2,11),(0x1ac7ea,2,12),(0xd6225,3,3),(0x1ac734,3,4),(0x1acb0e,3,5),(0x1ac78a,3,6),(0x1ac789,3,7),(0x1ac4fa,3,8),(0x1ac5f0,3,9),(0x1ac7fc,3,10),(0x1ac409,3,11),(0xc102420,3,12),(0x134aa265,3,25),(0x6ae368,3,32),(0xda95f14,3,36),(0x1dab492c,3,46),(0x1526407f,3,51),(0x1adfea5b,3,52),(0x94d43a8,3,57),(0xd63a0,4,4),(0x1ac921,4,5),(0x1ac914,4,6),(0x1ac77f,4,7),(0x1ac65e,4,8),(0x1ac5b8,4,9),(0x1ac8b3,4,10),(0x1ac6a6,4,11),(0x1ac8d8,4,12),(0x1b9c10d2,4,47),(0xd5b58,5,5),(0x1ac843,5,6),(0x1ac300,5,7),(0x1ad063,5,8),(0x1ad0c1,5,9),(0x1ac300,5,10),(0x1acdc7,5,11),(0x1ac2e2,5,12),(0xd6134,6,6),(0x1ac6d9,6,7),(0x1ac3b6,6,8),(0x1ac4e6,6,9),(0x1ac733,6,10),(0x1acaf6,6,11),(0x1ac680,6,12),(0x685284d6,6,52),(0xd63b8,7,7),(0x1aca85,7,8),(0x1ac9cf,7,9),(0x1ac596,7,10),(0x1ac68d,7,11),(0x1ac573,7,12),(0xd6124,8,8),(0x1ac152,8,9),(0x1ac8a1,8,10),(0x1ac280,8,11),(0x1ac8a1,8,12),(0xd5f86,9,9),(0x1ac875,9,10),(0x1ac1ce,9,11),(0x1acb5c,9,12),(0xd62bc,10,10),(0x1ac837,10,11),(0x1ac607,10,12),(0xd6099,11,11),(0x1aca9c,11,12),(0xd619d,12,12),(0x201bc4927,12,35),(0xd7bd260,12,50),(0x17683d3,13,35),(0x265b646,13,43),(0x45a40980,13,52),(0x29ec0c4,13,55),(0x52a077,17,43),(0x36b3c1,18,43),(0xf8e871,23,43),(0x2f65a16a,24,35),(0x1d00c6a,24,43),(0xa8b3577,24,47),(0x2b1ff930,24,52),(0x27734b3e,25,35),(0x5dbd68,25,43),(0x28d53e05,25,47),(0x20698865,25,51),(0x1dc15b04,25,52),(0x4728ad0f,25,55),(0x3a7eb3b9,25,56),(0x14ee39d0,26,47),(0x197c021c,29,47),(0x5557ed3,31,51),(0x19c3e727,32,47),(0xf0e14be,32,54),(0x162b1c45,32,55),(0x3f31910,32,56),(0x20ed6d4b,33,47),(0x84412c5c,35,36),(0x1ab59be2,35,39),(0x600eb831,35,53),(0x1caacf3e,36,52),(0x3d90d509,36,54),(0x94266,38,43),(0x2303af28,39,47),(0x31d7c367,39,54),(0x5da813,43,44),(0x96e4555,43,46),(0x255884,43,47),(0x2a5ad2b,43,52),(0x261b50c,43,53),(0x1e171f,43,54),(0x28c17379,45,51),(0x36ef905c,46,55),(0x1583e4d5,46,56),(0x20603b28,47,47),(0xf8ddd07,47,51),(0x51fa015c,47,53),(0x104b294e,51,55),(0xb5b47b5,52,52),(0x1e05cd6b,52,53),(0x166b0825,53,54),(0x2b780e35,53,55),(0x3e54431f,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3391c05,![1,-1,0,1,-2,2,-3,2,2,-4,-1,-1,-2]),(17954,![4,-12,-1,32,-2,-40,-8,3,34,26,-16,16,-28]),(0x99cee,![14,-5,33,-5,-10,-5,4,5,-11,-40,3,6,31]),(0x609f6,![11,-27,-15,30,-20,-15,-38,40,36,-14,-14,-13,0]),(0xbfe49,![11,-1,12,2,-3,-40,28,-13,27,18,-9,-4,8]),(0x18388207,![1,-1,-4,-2,-1,-2,2,2,-2,0,2,4,1]),(0x2748bd,![16,-10,19,22,-15,-2,-29,24,7,-40,-7,-5,24]),(41683,![12,40,-36,-7,-11,40,20,6,-17,-26,6,-37,14])]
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
theorem conclusion : AffineWireTree.Solves t4597 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4597

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve4597 : AffineWireTree.Solves t4597 goal := N4597.conclusion
theorem solve4596 : AffineWireTree.Solves t4596 goal := N4596.conclusion
theorem solve4595 : AffineWireTree.Solves t4595 goal := AffineWireTree.combine t4595 l4595 goal solve4596 solve4597
theorem solve4594 : AffineWireTree.Solves t4594 goal := N4594.conclusion
theorem solve4593 : AffineWireTree.Solves t4593 goal := N4593.conclusion
theorem solve4592 : AffineWireTree.Solves t4592 goal := AffineWireTree.combine t4592 l4592 goal solve4593 solve4594
theorem solve4591 : AffineWireTree.Solves t4591 goal := AffineWireTree.combine t4591 l4591 goal solve4592 solve4595
theorem solve4590 : AffineWireTree.Solves t4590 goal := N4590.conclusion
theorem solve4589 : AffineWireTree.Solves t4589 goal := N4589.conclusion
theorem solve4588 : AffineWireTree.Solves t4588 goal := N4588.conclusion
theorem solve4587 : AffineWireTree.Solves t4587 goal := N4587.conclusion
theorem solve4586 : AffineWireTree.Solves t4586 goal := N4586.conclusion
theorem solve4585 : AffineWireTree.Solves t4585 goal := AffineWireTree.combine t4585 l4585 goal solve4586 solve4587
theorem solve4584 : AffineWireTree.Solves t4584 goal := AffineWireTree.combine t4584 l4584 goal solve4585 solve4588
theorem solve4583 : AffineWireTree.Solves t4583 goal := N4583.conclusion
theorem solve4582 : AffineWireTree.Solves t4582 goal := AffineWireTree.combine t4582 l4582 goal solve4583 solve4584
theorem solve4581 : AffineWireTree.Solves t4581 goal := N4581.conclusion
theorem solve4580 : AffineWireTree.Solves t4580 goal := AffineWireTree.combine t4580 l4580 goal solve4581 solve4582
theorem solve4579 : AffineWireTree.Solves t4579 goal := AffineWireTree.combine t4579 l4579 goal solve4580 solve4589
theorem solve4578 : AffineWireTree.Solves t4578 goal := AffineWireTree.combine t4578 l4578 goal solve4579 solve4590
theorem solve4577 : AffineWireTree.Solves t4577 goal := N4577.conclusion
theorem solve4576 : AffineWireTree.Solves t4576 goal := AffineWireTree.combine t4576 l4576 goal solve4577 solve4578
theorem solve4575 : AffineWireTree.Solves t4575 goal := N4575.conclusion
theorem solve4574 : AffineWireTree.Solves t4574 goal := N4574.conclusion
theorem solve4573 : AffineWireTree.Solves t4573 goal := N4573.conclusion
theorem solve4572 : AffineWireTree.Solves t4572 goal := AffineWireTree.combine t4572 l4572 goal solve4573 solve4574
theorem solve4571 : AffineWireTree.Solves t4571 goal := AffineWireTree.combine t4571 l4571 goal solve4572 solve4575
theorem solve4570 : AffineWireTree.Solves t4570 goal := N4570.conclusion
theorem solve4569 : AffineWireTree.Solves t4569 goal := AffineWireTree.combine t4569 l4569 goal solve4570 solve4571
theorem solve4568 : AffineWireTree.Solves t4568 goal := N4568.conclusion
theorem solve4567 : AffineWireTree.Solves t4567 goal := AffineWireTree.combine t4567 l4567 goal solve4568 solve4569
theorem solve4566 : AffineWireTree.Solves t4566 goal := N4566.conclusion
theorem solve4565 : AffineWireTree.Solves t4565 goal := AffineWireTree.combine t4565 l4565 goal solve4566 solve4567
theorem solve4564 : AffineWireTree.Solves t4564 goal := N4564.conclusion
theorem solve4563 : AffineWireTree.Solves t4563 goal := N4563.conclusion
theorem solve4562 : AffineWireTree.Solves t4562 goal := AffineWireTree.combine t4562 l4562 goal solve4563 solve4564
theorem solve4561 : AffineWireTree.Solves t4561 goal := N4561.conclusion
theorem solve4560 : AffineWireTree.Solves t4560 goal := N4560.conclusion
theorem solve4559 : AffineWireTree.Solves t4559 goal := AffineWireTree.combine t4559 l4559 goal solve4560 solve4561
theorem solve4558 : AffineWireTree.Solves t4558 goal := N4558.conclusion
theorem solve4557 : AffineWireTree.Solves t4557 goal := AffineWireTree.combine t4557 l4557 goal solve4558 solve4559
theorem solve4556 : AffineWireTree.Solves t4556 goal := AffineWireTree.combine t4556 l4556 goal solve4557 solve4562
theorem solve4555 : AffineWireTree.Solves t4555 goal := N4555.conclusion
theorem solve4554 : AffineWireTree.Solves t4554 goal := AffineWireTree.combine t4554 l4554 goal solve4555 solve4556
theorem solve4553 : AffineWireTree.Solves t4553 goal := AffineWireTree.combine t4553 l4553 goal solve4554 solve4565
theorem solve4552 : AffineWireTree.Solves t4552 goal := N4552.conclusion
theorem solve4551 : AffineWireTree.Solves t4551 goal := AffineWireTree.combine t4551 l4551 goal solve4552 solve4553
theorem solve4550 : AffineWireTree.Solves t4550 goal := N4550.conclusion
theorem solve4549 : AffineWireTree.Solves t4549 goal := AffineWireTree.combine t4549 l4549 goal solve4550 solve4551
theorem solve4548 : AffineWireTree.Solves t4548 goal := AffineWireTree.combine t4548 l4548 goal solve4549 solve4576
theorem solve4547 : AffineWireTree.Solves t4547 goal := N4547.conclusion
theorem solve4546 : AffineWireTree.Solves t4546 goal := AffineWireTree.combine t4546 l4546 goal solve4547 solve4548
theorem solve4545 : AffineWireTree.Solves t4545 goal := AffineWireTree.combine t4545 l4545 goal solve4546 solve4591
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
    have v4545 : Valid t4545 x := by
      refine push_valid 38 t4431 ⟨negLinear l4431, true⟩ x v4431 ?_
      change 0 < evalLinear (negLinear l4431) x
      rw [evalLinear_neg, e4431]
      exact neg_pos.mpr (hneg 3358 (by decide))
    exact solve4545 x (fun j => hw.nonneg _) (weights_mass w hw) v4545
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
