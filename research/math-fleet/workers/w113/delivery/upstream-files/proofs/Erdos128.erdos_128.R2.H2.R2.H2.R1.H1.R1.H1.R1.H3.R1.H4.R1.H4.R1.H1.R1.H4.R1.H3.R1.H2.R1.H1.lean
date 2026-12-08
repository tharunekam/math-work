import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
def t4117 := AffineClosure.positive t4116 l4116
def l4117 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4263 := AffineClosure.negative t4117 l4117
def l4263 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,1,-1,-1]
def t4264 := AffineClosure.positive t4263 l4263
def l4264 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,-1,1,1]
def t4265 := AffineClosure.positive t4264 l4264
def l4265 : Linear 13 := ![-1,1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t4266 := AffineClosure.positive t4265 l4265
def l4266 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,1]
def t4267 := AffineClosure.positive t4266 l4266
def l4267 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t4268 := AffineClosure.positive t4267 l4267
def t4269 := AffineClosure.negative t4267 l4267
def l4269 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t4270 := AffineClosure.positive t4269 l4269
def t4271 := AffineClosure.negative t4269 l4269
def t4272 := AffineClosure.negative t4266 l4266
def l4272 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t4273 := AffineClosure.positive t4272 l4272
def t4274 := AffineClosure.negative t4272 l4272
def l4274 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t4275 := AffineClosure.positive t4274 l4274
def t4276 := AffineClosure.negative t4274 l4274
def t4277 := AffineClosure.negative t4265 l4265
def l4277 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4278 := AffineClosure.positive t4277 l4277
def l4278 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t4279 := AffineClosure.positive t4278 l4278
def t4280 := AffineClosure.negative t4278 l4278
def l4280 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t4281 := AffineClosure.positive t4280 l4280
def t4282 := AffineClosure.negative t4280 l4280
def l4282 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t4283 := AffineClosure.positive t4282 l4282
def t4284 := AffineClosure.negative t4282 l4282
def t4285 := AffineClosure.negative t4277 l4277
def l4285 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4286 := AffineClosure.positive t4285 l4285
def l4286 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t4287 := AffineClosure.positive t4286 l4286
def l4287 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t4288 := AffineClosure.positive t4287 l4287
def t4289 := AffineClosure.negative t4287 l4287
def l4289 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t4290 := AffineClosure.positive t4289 l4289
def l4290 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t4291 := AffineClosure.positive t4290 l4290
def t4292 := AffineClosure.negative t4290 l4290
def l4292 : Linear 13 := ![-1,1,-1,-1,1,1,1,1,-1,1,-1,-1,1]
def t4293 := AffineClosure.positive t4292 l4292
def l4293 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t4294 := AffineClosure.positive t4293 l4293
def l4294 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4295 := AffineClosure.positive t4294 l4294
def t4296 := AffineClosure.negative t4294 l4294
def t4297 := AffineClosure.negative t4293 l4293
def t4298 := AffineClosure.negative t4292 l4292
def t4299 := AffineClosure.negative t4289 l4289
def t4300 := AffineClosure.negative t4286 l4286
def l4300 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t4301 := AffineClosure.positive t4300 l4300
def l4301 : Linear 13 := ![1,-1,1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t4302 := AffineClosure.positive t4301 l4301
def t4303 := AffineClosure.negative t4301 l4301
def t4304 := AffineClosure.negative t4300 l4300
def t4305 := AffineClosure.negative t4285 l4285
def l4305 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t4306 := AffineClosure.positive t4305 l4305
def t4307 := AffineClosure.negative t4305 l4305
def l4307 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4308 := AffineClosure.positive t4307 l4307
def t4309 := AffineClosure.negative t4307 l4307
def t4310 := AffineClosure.negative t4264 l4264
def l4310 : Linear 13 := ![-1,1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t4311 := AffineClosure.positive t4310 l4310
def l4311 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4312 := AffineClosure.positive t4311 l4311
def l4312 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t4313 := AffineClosure.positive t4312 l4312
def l4313 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t4314 := AffineClosure.positive t4313 l4313
def t4315 := AffineClosure.negative t4313 l4313
def t4316 := AffineClosure.negative t4312 l4312
def l4316 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t4317 := AffineClosure.positive t4316 l4316
def t4318 := AffineClosure.negative t4316 l4316
def t4319 := AffineClosure.negative t4311 l4311
def l4319 : Linear 13 := ![1,1,-1,1,1,-1,-1,1,-1,1,-1,-1,1]
def t4320 := AffineClosure.positive t4319 l4319
def l4320 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t4321 := AffineClosure.positive t4320 l4320
def l4321 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t4322 := AffineClosure.positive t4321 l4321
def t4323 := AffineClosure.negative t4321 l4321
def l4323 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4324 := AffineClosure.positive t4323 l4323
def t4325 := AffineClosure.negative t4323 l4323
def t4326 := AffineClosure.negative t4320 l4320
def t4327 := AffineClosure.negative t4319 l4319
def t4328 := AffineClosure.negative t4310 l4310
def l4328 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1,1]
def t4329 := AffineClosure.positive t4328 l4328
def l4329 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t4330 := AffineClosure.positive t4329 l4329
def l4330 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t4331 := AffineClosure.positive t4330 l4330
def t4332 := AffineClosure.negative t4330 l4330
def l4332 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4333 := AffineClosure.positive t4332 l4332
def t4334 := AffineClosure.negative t4332 l4332
def t4335 := AffineClosure.negative t4329 l4329
def l4335 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4336 := AffineClosure.positive t4335 l4335
def l4336 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1,-1]
def t4337 := AffineClosure.positive t4336 l4336
def t4338 := AffineClosure.negative t4336 l4336
def l4338 : Linear 13 := ![-1,1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t4339 := AffineClosure.positive t4338 l4338
def l4339 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4340 := AffineClosure.positive t4339 l4339
def t4341 := AffineClosure.negative t4339 l4339
def t4342 := AffineClosure.negative t4338 l4338
def l4342 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4343 := AffineClosure.positive t4342 l4342
def t4344 := AffineClosure.negative t4342 l4342
def t4345 := AffineClosure.negative t4335 l4335
def l4345 : Linear 13 := ![1,-1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t4346 := AffineClosure.positive t4345 l4345
def t4347 := AffineClosure.negative t4345 l4345
def l4347 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4348 := AffineClosure.positive t4347 l4347
def l4348 : Linear 13 := ![1,-1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t4349 := AffineClosure.positive t4348 l4348
def l4349 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t4350 := AffineClosure.positive t4349 l4349
def l4350 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t4351 := AffineClosure.positive t4350 l4350
def t4352 := AffineClosure.negative t4350 l4350
def l4352 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,1]
def t4353 := AffineClosure.positive t4352 l4352
def t4354 := AffineClosure.negative t4352 l4352
def t4355 := AffineClosure.negative t4349 l4349
def t4356 := AffineClosure.negative t4348 l4348
def t4357 := AffineClosure.negative t4347 l4347
def t4358 := AffineClosure.negative t4328 l4328
def l4358 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t4359 := AffineClosure.positive t4358 l4358
def l4359 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4360 := AffineClosure.positive t4359 l4359
def l4360 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4361 := AffineClosure.positive t4360 l4360
def t4362 := AffineClosure.negative t4360 l4360
def l4362 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4363 := AffineClosure.positive t4362 l4362
def t4364 := AffineClosure.negative t4362 l4362
def l4364 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t4365 := AffineClosure.positive t4364 l4364
def t4366 := AffineClosure.negative t4364 l4364
def l4366 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t4367 := AffineClosure.positive t4366 l4366
def t4368 := AffineClosure.negative t4366 l4366
def l4368 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t4369 := AffineClosure.positive t4368 l4368
def t4370 := AffineClosure.negative t4368 l4368
def l4370 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t4371 := AffineClosure.positive t4370 l4370
def t4372 := AffineClosure.negative t4370 l4370
def t4373 := AffineClosure.negative t4359 l4359
def t4374 := AffineClosure.negative t4358 l4358
def l4374 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t4375 := AffineClosure.positive t4374 l4374
def t4376 := AffineClosure.negative t4374 l4374
def l4376 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4377 := AffineClosure.positive t4376 l4376
def l4377 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4378 := AffineClosure.positive t4377 l4377
def t4379 := AffineClosure.negative t4377 l4377
def t4380 := AffineClosure.negative t4376 l4376
def l4380 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t4381 := AffineClosure.positive t4380 l4380
def l4381 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t4382 := AffineClosure.positive t4381 l4381
def t4383 := AffineClosure.negative t4381 l4381
def l4383 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t4384 := AffineClosure.positive t4383 l4383
def t4385 := AffineClosure.negative t4383 l4383
def t4386 := AffineClosure.negative t4380 l4380
end W113Vega13.C08

namespace W113Vega13.C08.N4268
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4268
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4268.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x90ab27d9ef92e2b246a,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13902013202]⟩,⟨2,0x136695c30483c2ed7c,0x200101111000,[.raw 2 0x3fdd57f 10 0x13a0201330132013006]⟩,⟨2,0x73bacf5e5e46399efcc,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x10b158712be53abdd5e,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a0133013206013002]⟩,⟨2,0x15ec95e5902a99013c0,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0x3fc5aa0dbdd383148e4,0x1001010120010,[.raw 2 0x1f777f7 32 0x13802193519327d3101962d062b01263c213c200a1f0a16320e01c80302ac19]⟩,⟨2,0x17c4d4648067cbb16e8,0x1001010121010,[.raw 2 0x1f77777 32 0x1380203040196364b314b2f01962d072b012a012628211e201e1f5a0e02c517]⟩,⟨2,0xc8c216cf03ddedc86,0x110210001111,[.raw 2 0x35f7f55 10 0x132012d012706013902]⟩,⟨2,0x417b8bfdb30829bb550,0x100101211000,[.raw 2 0x37ddd7f 24 0x13a023238029336022b0d2a09295a1a01f0166e0e06eb11]⟩,⟨2,0x4c62aa45d00b78267d0,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0x36723643982ee4d1dbc,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1373b21cf8f1b9d054e,0x1011010200111,[.raw 2 0x1d77fd5 24 0x3238029336022b0d2a09295a1a01f0166e0e06eb11013a02]⟩,⟨2,0xf5d0b8a2660f943fee,0x1001101121000,[.raw 2 0x1f5d77f 29 0x1350219381437143614340532012b0a21061f021e021b080e1e012d19]⟩,⟨2,0x2c92b8eccab6d54c44e,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x3b3a723cb8931fd78ea,0x1211010000111,[.raw 2 0x1d77fd5 10 0x1330132013006013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4268.length) := [(0x441b1b665332927bd6,3,38),(0xeb4d31e5051f446cad0,6,24),(0x36b989f47e9a738fd428,6,45),(0x123755578f9c47b40,14,14),(0xc4951514042b27c20ae,14,57),(0x36da33770f143cc4ce,15,43),(0x2a61025bceb6401fe6,16,43),(0x20edefafc0f5c1b6a208,16,58),(0x3f197b04563283ec1a,17,43),(0x14f5e78344f7c1f5816,17,51),(0x160d2f133f53a27cef8,17,53),(0x18c9a6e6b62a8a2c710,18,43),(0x30396634970a0cd6e46,18,57),(0x1248770f49b1f2ba3064,20,35),(0x6d0bcb70b3645704ce,20,43),(0x19e1954e2206b590a7b0,20,56),(0x154f02932b5934df310,22,22),(0x5799313b2965fd0316,22,43),(0x6d6b60b881249fee52,22,53),(0xff02f31f345a6ba5ee2,22,55),(0xf65bc69bfb27e2b454,24,33),(0x71af6c8364e09a7740c,24,36),(0xf896cb4f3e53cc666c6,25,45),(0xb57750c6af8c48b4ba4,25,52),(0x126e405f31ff7519ed8c,25,53),(0x1434dc7e3599ec01dce0,25,56),(0x383a14adf62c25358,26,57),(0x7465905a0fdcd5512b2,27,57),(0x6a09b0fadb4ea23da0,28,43),(0x4687f496a297ab163b6,28,53),(0x212f20bca6dabbea316,28,57),(0x10b9a5c5369aa6836060,29,35),(0xe3b5de5aee00b0fac2,29,43),(0x5a9bfcded3a5f947a,29,56),(0x1a7716e09e8a2eeee6e,29,58),(0x13f3b510fb00fc6f700,31,31),(0x8b9283389499316f2a0,31,54),(0x995a25b17f98ad76e72,31,56),(0x5859cf1ae53509c83ce,31,57),(0xe4441cd04bf53c0d140,31,58),(0x2b11834981e11a5d328,32,53),(0x6e11feeb3e0a6941ffc,32,58),(0x783e12ff6dafe74cb44,33,53),(0xb7e85f63a3356cdef78,33,57),(0x1deb043d1aa9e2debca,33,58),(0x1c2b5cb856524310f2c8,35,50),(0x17caf86dcbc4f2c275b0,35,51),(0x38f4d10d731940ee1f64,35,52),(0x37a11820af42ecec33e0,36,39),(0x24875375b0cd2bcb7528,36,54),(0x155bd0023770329442de,36,56),(0x3c1a4b8a4d0a6dcf6,38,43),(0x10418cb1bacac66c012,38,53),(0x80eee7f88164a7eed8,43,46),(0x117b28f85eb4340deea,43,50),(0xbfc02466e87955c80b,43,51),(0x10c6f44171a1adcd94c,43,55),(0x1d652eeb53fc7c00ee2f,45,58),(0xf12ca054cc1be4b1131,46,46),(0x3369b54a24df0d6457f,46,52),(0x36cda37c8b26bf728f9,47,47),(0x33c0c05c6272b56f801,47,50),(0x2b0ad1266f1ad19506ea,47,55),(0x1e483f46a71fd4c71889,48,48),(0xe6d45ccfa126601b755,48,52),(0xbcbdc2b083fc046f0ff,48,56),(0x2b33f9c2e20ef29b58b2,49,54),(0x48a72829c918ff8ea2ba,50,50),(0x114980eca9b609267c81,50,54),(0x4a61225ff81e2510608,50,55),(0x200ca4e6e93fa5f5d314,50,56),(0xcdc3763a98f096ea076,51,55),(0xb486403fd0f335d123b,52,52),(0x6b71c7f8beff279f76c,53,53),(0x1a37e916b6774f41c845,54,58),(0x8df27813f8e9472ce53,56,56),(0x507968a823925092c49,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 100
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
theorem conclusion : AffineWireTree.Solves t4268 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4268

namespace W113Vega13.C08.N4270
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4270
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4270.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,98747,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13902013202]⟩,⟨2,0x2c9ca,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x139020132012d012706]⟩,⟨2,44358,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013a02]⟩,⟨2,96455,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,91422,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,16880,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,17652,0x1001010120010,[.raw 2 0x1f777f7 29 0x13802193b01af3101af2d072b0128012664214620460e02ac03039015]⟩,⟨2,29646,0x110210001111,[.raw 2 0x35f7f55 10 0x132012d012706013902]⟩,⟨2,0x250d4,0x2110010001111,[.raw 2 0x35f7f55 6 0x13202013902]⟩,⟨2,0x284c8,0x1001010101102,[.raw 2 0x1f7775f 8 0x13b02012e022404]⟩,⟨2,15508,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,70884,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,18891,0x1001020110010,[.raw 2 0x1f7f5f7 21 0x13802053b053505340531052d0220061f020e0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4270.length) := [(7045,0,0),(14911,0,1),(14538,0,2),(14637,0,3),(14919,0,4),(14774,0,5),(15150,0,6),(14040,0,7),(14890,0,8),(14605,0,9),(14327,0,10),(14965,0,11),(14880,0,12),(8232,1,1),(12899,1,2),(14494,1,3),(14398,1,4),(15205,1,5),(14475,1,6),(13677,1,7),(14965,1,8),(13902,1,9),(15296,1,10),(15670,1,11),(14571,1,12),(0x24828f,1,52),(8233,2,2),(14647,2,3),(14623,2,4),(14598,2,5),(13988,2,6),(14468,2,7),(14348,2,8),(15199,2,9),(13605,2,10),(14535,2,11),(15694,2,12),(0x10196a,3,3),(14744,3,4),(14699,3,5),(0x96c58f,3,6),(14605,3,7),(14707,3,8),(14572,3,9),(14484,3,10),(14590,3,11),(14561,3,12),(0x42429a,3,47),(0x27393,3,49),(0x950d0,3,52),(0x33027,3,53),(0x4ec7a0,3,54),(0x29707e,3,55),(0x186f94,3,59),(7150,4,4),(14655,4,5),(14037,4,6),(14783,4,7),(14449,4,8),(14756,4,9),(15122,4,10),(14526,4,11),(14791,4,12),(7654,5,5),(14139,5,6),(14658,5,7),(14783,5,8),(13432,5,9),(14065,5,10),(14996,5,11),(14308,5,12),(7397,6,6),(15780,6,7),(14409,6,8),(15295,6,9),(15393,6,10),(13939,6,11),(13852,6,12),(0x127e95,6,45),(0x1248ab,6,54),(0x1e613,6,55),(7883,7,7),(15908,7,8),(15315,7,9),(13859,7,10),(12965,7,11),(12942,7,12),(7305,8,8),(13810,8,9),(14855,8,10),(14048,8,11),(13448,8,12),(0x12888c,8,56),(7909,9,9),(15268,9,10),(14002,9,11),(14843,9,12),(7955,10,10),(14486,10,11),(14719,10,12),(8301,11,11),(16193,11,12),(13714,11,43),(8525,12,12),(41264,12,43),(7662,13,56),(13622,14,43),(35661,16,35),(995,17,43),(54344,17,56),(16775,18,43),(46014,18,52),(0x7b001,20,35),(36715,20,56),(0x3d8ec,21,56),(0x1cc21,22,56),(49658,23,56),(25403,25,52),(0x2f8a8,26,56),(0x65f66,29,35),(9920,29,43),(0x3f3f6,29,52),(44419,29,56),(42368,31,52),(0x37707,33,56),(0x2bb4f,34,35),(8682,34,43),(625,35,43),(0x1128a3,35,45),(0x2327ea,35,51),(0x16012c,35,52),(0x2e7415,35,55),(0x27374d,35,58),(0x119596,36,45),(0x1ef44d,36,54),(0xd9543,36,55),(12415,37,43),(0x1f646,39,47),(0x1bf8f,39,54),(89818,39,57),(791,40,43),(24117,43,52),(5622,43,55),(14051,44,52),(0x11f079,45,57),(0x53deb,46,52),(0x9650c,47,52),(0x910cd,47,55),(83762,47,58),(0x4fd36,48,52),(0x42b90,48,57),(0x2eb3e,49,54),(0x63554,50,55),(0x12de6a,53,56),(0xe0637,53,59),(0xb7c3a,54,55),(8024,54,59),(0x392c7,56,58),(0x9bb34,57,57),(0x12bcfd,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(169,![26,6,-40,-2,-30,25,-30,-18,20,6,6,15,-1]),(408,![2,-5,-9,1,-11,13,11,34,17,-8,-29,-15,-40]),(3196,![10,13,-20,-8,-4,-10,40,-6,-17,24,-5,20,-9]),(789,![12,40,-31,-1,-9,24,-18,-30,5,-28,1,38,9]),(727,![1,-20,40,1,-1,5,-17,-14,-15,-4,-31,22,34]),(991,![13,5,-17,-6,-2,-30,24,-15,-28,40,17,21,27]),(2909,![25,6,9,5,-25,-7,-32,40,-37,-14,27,2,-2])]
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
theorem conclusion : AffineWireTree.Solves t4270 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4270

namespace W113Vega13.C08.N4271
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4271.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3545d040eaf7dce6730,0x2110010001111,[.raw 2 0x35f7f55 6 0x13202013902]⟩,⟨2,0x24740f497b6010a80d4,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13902013202]⟩,⟨2,0xc6cdd73a3a226ebd490,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x139020132012d012706]⟩,⟨2,0x506beb50fff23938328,0x1210010001111,[.raw 2 0x1df7f55 17 0x13202013b01390137022d01270223020d]⟩,⟨2,0x478355e19d63bc0679c,0x110010021111,[.raw 2 0x35f7f55 21 0x53805370a3405270621021a020e0a030f11013902]⟩,⟨2,0x2e40aee2bd879de81d8,0x102101011001,[.raw 2 0x37ddd7d 19 0x12d020304013b023a0139013701270223020d]⟩,⟨2,0x4fe0329717a71effa88,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x4e29da7cca13e159018,0x102101010001,[.raw 2 0x37dddfd 19 0x12d02013b023a01370135012702230203020f]⟩,⟨2,0x2b644167b59bf4b4d38,0x100101211001,[.raw 2 0x37ddd7d 23 0x12d02240223020308013b023a0139013701270223020d]⟩,⟨2,0xd46306f69188a9eecc,0x120101111000,[.raw 2 0x37dd57f 12 0x1360130012f020308013a02]⟩,⟨2,0x8ab87afddaaf6b1a160,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x1f766a93325995ffb4,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x646692356a84e81e68,0x1001010120101,[.raw 2 0x1f777dd 29 0x196374b36102b072a0426281a1e193c181e151e0e039015013b020304]⟩,⟨2,0xa3d9c33e440f787ecc,0x1021010100101,[.raw 2 0x1f777dd 14 0x13a0131012d022308013b020304]⟩,⟨2,0x1fac51fc2c2c6f9f60,0x1021010101101,[.raw 2 0x1f7775d 14 0x13a0131012d022302030a013b02]⟩,⟨2,0x4c20f78c3ee4b4f85c,0x1001010120010,[.raw 2 0x1f777f7 29 0x13802193a7d317d2d062b01283c213c200a1f0a11320e01fa0302ac17]⟩,⟨2,0x2aca28b967e48b43c98,0x110101020101,[.raw 2 0x35ddfdd 32 0x193b193619334b31642d062b012a3224142132200a1f3c0e01e1190138020304]⟩,⟨2,0x3bd409a9720f25b9e74,0x110101021101,[.raw 2 0x35ddf5d 29 0x193a7d317d2d062b01283c213c200a1f0a11320e01fa0302ac17013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4271.length) := [(0x2b17a0b94c80c6dcef30,1,36),(0x447bb94e631b1417a48,1,47),(0x299a920572c9d3d51f18,3,24),(0xdc9079c942bc84f32e4,3,38),(0x199c1be5022f66b8bb10,6,6),(0x1f5b1b1d6b0f02746d58,6,24),(0xd4014168d65436ce35c,6,52),(0x551a208b44ec16ca8304,6,58),(0x1f1c35dce3e7e2e5dc0,16,43),(0x1162b7dd9f1855c5f678,16,55),(0xae628d91bf5a2d9b0ec,18,59),(0x22239005a563747c0b2,19,59),(0x7c4656a942fd503fcc,20,43),(0xddcb0b8b8b6ab0b1e4a,20,59),(0x3e90054376c9fa2423c,21,52),(0x30f85dd3da9c79986ef8,22,35),(0x9cc86e76a491ed1018,22,43),(0x5097e7eaf3451f41330,22,52),(0x1c0c4b9cf4f7bf85aa4,22,55),(0xd28f8115f0a8612974,23,43),(0x6f01e531f0dcf576e30,24,54),(0x252b8f389757aebb28c,25,48),(0x4812b2b69995d55a4d08,29,35),(0x113286703b7d7ecbd4c,29,43),(0xab55b2ff2a3931c36a2,29,59),(0x92d731f5c74a169ba28,31,31),(0x18c69cf62abd68648a8,31,43),(0x11dec3d137de98a91954,31,45),(0xf5224b08a231ba44724,31,52),(0x4c3814f034bb5abc63c,31,54),(0x37a7001092869dbbe28e,31,59),(0x3a2bcca5310b35504f8,32,55),(0x1585db8e186402dad8,33,43),(0x135a1a4420b5edd060e4,33,54),(0x314107dbf1ed15e30eb4,33,55),(0x334ced6972a45230243e,33,59),(0x85139485197a1e2d8c0,34,36),(0x6b1322a02554a4bf75d4,34,47),(0x15082a2ebe6e9fa9b18,35,42),(0xbe29e6129fbfad4f7070,35,45),(0x607c6d61b23b42a96a4c,35,48),(0x8987a5fb86cbbd52e2bc,35,50),(0x2a8a72cd94f0b3784334,35,52),(0xb650451f0c561f9b6bc,35,55),(0x2b510f5af7ea22d0af1c,36,39),(0x7fe4196d8614422a1f94,36,55),(0x426f4a4f430552a4724e,36,59),(0x44b2aa801a5a2c32f84e,39,39),(0xac515f98b6e4216b0,40,43),(0x14af27d13760b040baf,40,59),(0xd8afe7d84b76d6fa2,41,43),(0x61df818838ef880bf8,42,55),(0x2370d8263615902b77d,42,59),(0x2597e7165b9d17abf4,43,43),(0x45032e21ee825b8ae44,43,47),(0x1748365cf60f25e3fc2,43,50),(0x266aef460a15c93f0f2,43,59),(0x367f4a05426abb0b7ff8,45,45),(0x5a490a4fc56dff646b0,45,47),(0x2b1416856d1f0ab9f188,45,57),(0x1e80d6de59b2eebcc5e2,47,55),(0x3630100b296c85d63098,48,52),(0x1c7bcabe4fae07646024,48,57),(0x742938729af5ec1665a,49,58),(0xf82deab31d6c171aa76,50,50),(0xfb69c1b4cc2fc563fa4,52,58),(0x151f1033711770d4aa10,53,57),(0x5bf75337c509b95a4a4,53,58),(0x25c70ef36ba144ad4392,53,59),(0x27bd5126b97f8436e9b6,54,54),(0x30ee3d96b92a150b94b0,54,55),(0xb3ac02425fd9f884716,54,58),(0x2c25e24cd9d908e568de,56,56),(0x1d3ede7e35c375563c64,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 100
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
theorem conclusion : AffineWireTree.Solves t4271 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4271

namespace W113Vega13.C08.N4273
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4273
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4273.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,68003,0x1002101111000,[.raw 2 0x1fdd57f 10 0x1350201390133013006]⟩,⟨2,82577,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13502013902]⟩,⟨2,31578,0x1201101110000,[.raw 2 0x1f5d5ff 10 0x1330130012f06013902]⟩,⟨2,0x1ae2c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,34635,0x1001001110002,[.raw 2 0x1f7d5ff 25 0x13a021939142d012b0a1f011d011b0118091401120a103215]⟩,⟨2,187,0x1001001111002,[.raw 2 0x1f7d57f 16 0x13a0139013506013901330130022408]⟩,⟨2,96986,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1390135013306013002]⟩,⟨2,27133,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1390133012f06013002]⟩,⟨2,23659,0x1101001210001,[.raw 2 0x177ddfd 17 0x193a1937192f192e012b012a320d012702]⟩,⟨2,80862,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,15041,0x110010001112,[.raw 2 0x35f7f57 11 0x139021935012b012a1907]⟩,⟨2,0x1f853,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902013502]⟩,⟨2,82152,0x112010000111,[.raw 2 0x35f7fd5 10 0x1390133013006013502]⟩,⟨2,17944,0x1001010121010,[.raw 2 0x1f77777 34 0x13901380135060196364b314b2f01962d072b012a012628211e201e1f5a0e02c517]⟩,⟨2,57086,0x1001010120010,[.raw 2 0x1f777f7 31 0x1380264397d3519327d3101962d062b01263c213c200a1f0a16320e02ac19]⟩,⟨2,55393,0x1001020110010,[.raw 2 0x1f7f5f7 25 0x13802053a0539053705360a3505340531052d081f020e0f15]⟩,⟨2,84402,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩,⟨2,3131,0x1010010101112,[.raw 2 0x1df7757 10 0x13a0132012706012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4273.length) := [(2770,0,0),(5895,0,1),(5568,0,2),(5554,0,3),(5774,0,4),(5756,0,5),(5590,0,6),(5843,0,7),(5629,0,8),(5864,0,9),(5653,0,10),(5553,0,11),(5419,0,12),(2582,1,1),(6063,1,2),(6299,1,3),(5645,1,4),(5597,1,5),(5893,1,6),(5502,1,7),(5872,1,8),(5545,1,9),(5540,1,10),(5526,1,11),(5898,1,12),(0x9e978,1,52),(0xbc8cb,1,55),(3088,2,2),(5384,2,3),(5892,2,4),(5300,2,5),(5554,2,6),(5351,2,7),(5583,2,8),(5872,2,9),(5883,2,10),(5807,2,11),(6285,2,12),(0x25827,2,54),(2138,3,3),(5652,3,4),(5298,3,5),(6010,3,6),(5629,3,7),(5575,3,8),(6058,3,9),(6325,3,10),(6179,3,11),(5267,3,12),(0x2fb57,3,47),(0x2893ff,3,52),(2870,4,4),(5312,4,5),(5866,4,6),(5395,4,7),(5785,4,8),(5670,4,9),(5869,4,10),(5815,4,11),(5987,4,12),(2870,5,5),(6312,5,6),(6215,5,7),(5783,5,8),(5852,5,9),(5877,5,10),(5471,5,11),(4753,5,12),(2330,6,6),(5307,6,7),(5561,6,8),(5472,6,9),(5159,6,10),(6227,6,11),(6179,6,12),(0x1216e6,6,53),(2459,7,7),(5886,7,8),(5507,7,9),(5404,7,10),(6976,7,11),(5600,7,12),(2783,8,8),(5825,8,9),(5616,8,10),(5574,8,11),(5450,8,12),(2659,9,9),(5413,9,10),(5645,9,11),(6147,9,12),(0x135b61,9,58),(2719,10,10),(5858,10,11),(6414,10,12),(1980,11,11),(5468,11,12),(3035,12,12),(0x52df8,12,53),(0x3eafa0,12,57),(0x224c08,12,58),(64163,13,53),(0x3da15,13,58),(41926,14,54),(0x898e9,14,56),(0xe1a02,14,57),(0x36a42,14,58),(0x28582,16,54),(0xc6d27,16,57),(0x1b968,20,47),(0x49b91,20,56),(0x494b2,20,58),(0x1d632,23,53),(0x35916,24,53),(0x24326,29,32),(29536,29,43),(57189,29,52),(32280,29,56),(0x5134f,29,58),(10423,30,54),(0x7d62b,31,54),(0x25175,31,56),(26416,32,54),(46616,34,43),(0x25eb9,34,52),(81339,35,43),(0xc4227,35,45),(5398,35,51),(0x84825,35,55),(0x58ad4,36,52),(0x77fcf,36,56),(28819,37,57),(5427,39,43),(0x4e495,39,52),(20084,43,47),(28699,43,52),(6258,43,56),(0x6c5bd,45,46),(0xa72b9,45,57),(0x34340,46,55),(53787,46,58),(0x4fb7a,47,51),(0x3eccf,47,53),(0x70833,47,54),(0xeb3b4,47,55),(0x8a8f8,49,54),(0xa2ab4,49,56),(0x54e9f,49,57),(0x21bbe,51,54),(0xce754,51,58),(0x42980,52,57),(0x17a5de,52,58),(14582,53,53),(0x2d94a,54,54),(0x145e6e,54,55),(0x40c5a,55,57),(0x12734c,55,58),(0x31ece,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(863,![8,-8,-25,0,-16,20,13,28,8,-8,-9,-16,-40]),(1121,![14,2,-17,0,-11,22,-17,-7,14,-40,-12,14,25]),(629,![3,-5,-6,1,-6,-4,25,35,3,-3,6,-40,-22]),(348,![7,15,40,-3,-3,-9,1,-11,7,28,-24,-13,-13]),(4599,![2,-15,9,40,2,13,-12,3,2,-11,-18,-14,14]),(1686,![24,-40,9,10,-21,-15,38,-26,24,-11,6,21,-12])]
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
theorem conclusion : AffineWireTree.Solves t4273 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4273

namespace W113Vega13.C08.N4275
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4275
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4275.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x5687f42027c44650a7a40c,0x1201101110000,[.raw 2 0x1f5d5ff 10 0x1330130012f06013902]⟩,⟨2,0x564d1d29105e8706dd69bc2,0x200101011001,[.raw 2 0x3fddd7d 36 0x13b0204d83805ee3703c23606872e132a01263c200a1a3c163c1402b61001f00e0bf519]⟩,⟨2,0x6b8310546549f72f4f6022,0x110101020001,[.raw 2 0x35ddffd 16 0x13b01360130020c0801380203020206]⟩,⟨2,0xd9aad99c9d3b178f088ac0,0x1001021110001,[.raw 2 0x1f7d5fd 25 0x193b1937193519341931192d012b01261e1914156415013a02]⟩,⟨2,0xfefba47ddb188e2b314d2a,0x100201011001,[.raw 2 0x37fdd7d 27 0x13b021e381e360533032a0a240821021b08182414020e0a0d7817]⟩,⟨2,0x122db98a8911875f1cc05c8,0x100101011002,[.raw 2 0x37ddd7f 24 0x13b023238029336022b162a5a1a01f016140e5a0d06eb11]⟩,⟨2,0x48c22b1c09b0d7d962a3d20,0x200100111100,[.raw 2 0x3fdf55f 14 0x13b013701360201080130020c04]⟩,⟨2,0x1b2254af50a1b9c3c75f032,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0xf5fde240d59787dc1d79bc,0x1101021010001,[.raw 2 0x177ddfd 25 0xf3b053805370a350f34052f052d041904180c0e1e15012702]⟩,⟨2,0x42994613c8204610a5db8c,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x25baba00f4468b50d499850,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xb96b48256aac0192ac5214,0x1001100110200,[.raw 2 0x1f5f5ff 8 0x133020139020604]⟩,⟨2,0x3660cbcbfea1230aacada4,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13b01380131020208013002]⟩,⟨2,0xcb899c79e97d2925dd8094,0x1001010121110,[.raw 2 0x1f77757 16 0x1380203020206013b01360130020c08]⟩,⟨2,0x66fb9b72a98b03f86cf04c,0x111001020011,[.raw 2 0x357dff5 12 0x12e02013b01380131020208]⟩,⟨2,0x36d56249aba24129d47f72,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902013502]⟩,⟨2,0x16187076c1a3f0742efeaa2,0x112010000111,[.raw 2 0x35f7fd5 10 0x1390133013006013502]⟩,⟨2,0x1132c5a4dfb4d1142b95562,0x110010020111,[.raw 2 0x35f7fd5 25 0x7d3a643901c838102b012a50201e1b1e10500e02ac13013502]⟩,⟨2,0x5eeefd3f3349f3bd2ffc98,0x1001010121010,[.raw 2 0x1f77777 21 0x1380203041e3b1e36012b012a01260a210c0e370f]⟩,⟨2,0x90a4eb64fd2dd3a7e28700,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x162470b0541d687941fc464,0x1001020110010,[.raw 2 0x1f7f5f7 33 0x1380201c33b23373236143446311e300326321f101b061816161615140e01d71b]⟩,⟨2,0x2ff1da3072d7d17063210e,0x211010000111,[.raw 2 0x3d77fd5 10 0x1390133013006012f02]⟩,⟨2,0x4ecfe086c20755e157441a,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4275.length) := [(0x502cfa1f5d7a11fb92ee21a,6,42),(0x74acac23da8bb2f40187c8,12,43),(0x27e29ed40a3717ec7cde1e0,13,13),(0x415cca562fa9e534d468a7a,13,46),(0xb4b250ad7c26d63ee251ea,13,52),(0x29591f9944e4e4f9cd25d30,14,14),(0xe70f8fe76f255adb0ec0ac,14,22),(0xcb97c32818bc979ddb0b60,14,25),(0x21cc7d04af76989134dbf2,14,40),(0x2b81eb2be003a8921f1b8e,14,42),(0x55baffc030e5a75efd7d88,14,43),(0x2dc5521c7b020c9088e322a,14,52),(0x2a99fadd07c5a2ec3c932e4,16,32),(0xb415f1e3a1227cc1c25e560,16,50),(0x14a9b826788227dc969f77c,16,57),(0x2e6bbb02bec0adf596752e0,17,19),(0x55a03467cd38f3b0b6db324,17,35),(0xfd8d634d12075ffcd2fda,19,51),(0x2555b92f75de78e235c8dfa,19,55),(0x9856fcdabedfc9f0b9e9b4,19,56),(0x846e4707323d353c31a43be,20,56),(0x2b33b1432b0878d80f98f8,21,51),(0x164013b7604e7afcbb591f2,21,55),(0xa4ca5b998a45d582b1378,22,38),(0x4ccb496dc1860a87e395d8,22,47),(0x447e4902f24b9e8cc3a739c,22,52),(0x3176edb3d399f5ae2b254b4,22,55),(0x2721c8bdb21bfbed55cb350,23,54),(0x74211e9855bff14b31cb460,23,56),(0xa2ba56a255a39c2a0341f0,25,27),(0xb8e3ec06f63a36c1205446,26,51),(0xc33c5316740cfde5538efa,26,55),(0x4592e704f168c7399e9c582,26,56),(0x24fb552ab113d1e62044754,28,54),(0x327608216047212cf2c2d94,28,56),(0xab14f8bc45b6be685716f4,29,33),(0x598eb3c605ca154f2e3a632,29,46),(0x750a606f10cb5bb014585c,29,53),(0x474795e46d5ab246e05dd4a,30,54),(0x23eb1f29da27cdcccf3f444,30,55),(0xaf90bc764e5228b3850562,30,58),(0x119fefaf67211efab9c7afa,31,54),(0x68e520d7987f75a4670deb4,32,34),(0x26a0ccc4c36ab87a127181a,32,55),(0x69a9cc4c603317ad2b3d36,33,51),(0x2ec5a0e025d4b8efa40201e,33,55),(0x11219660c6e8a75163a92a6,33,56),(0x11c109a08196f8770a8732a,35,38),(0xca8e1e43e3191e8e26589a,35,42),(0x452b3fcce27ac0f9a9a3dac,35,43),(0x104f097113c775e8247d79e,38,53),(0xb92d022523e8f5ea70ae9,38,56),(0xb4525bdfe8ee37427a0687,38,59),(0x91ff8d6ddd502d07b0098e,40,54),(0x246b21a4ad750156008a7d,40,56),(0x323929ea979702ce8b4f55,40,57),(0xb93bd0be5d5f922e35d93a,40,59),(0x25947aa420e66865993c3b,41,53),(0x5a281283fb49b284337d3d,41,56),(0xabbd9b8dfeaee27a631da5,41,59),(0x15c575fd3ad80b0353ec046,42,54),(0x86c9829e5b2c374a3ce414,42,56),(0x10d172ad9269ed51e80ff4d,42,57),(0x963b24f5f6418d36f39efd,43,46),(0x8b8aadf500387b55204fe1,43,47),(0x54caaa5dffbb68500b0469,43,52),(0xab04b0d2abad79a8c60d32,43,53),(0x542073a0c524261478bc5a,43,54),(0xb9d73171f9f87a55e76c2d,43,59)]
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
theorem conclusion : AffineWireTree.Solves t4275 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4275

namespace W113Vega13.C08.N4276
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4276
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4276.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,97558,0x1002101111000,[.raw 2 0x1fdd57f 10 0x1350201390133013006]⟩,⟨2,0x1c29d,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13502013902]⟩,⟨2,69867,0x1001021110001,[.raw 2 0x1f7d5fd 38 0x2933701fa3502933401fa31192f02932d0c2b022601e619141701821503f406078419013a02]⟩,⟨2,18012,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x1935012b012a1907013a02]⟩,⟨2,66616,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1390133012f06013002]⟩,⟨2,64527,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,79859,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902013502]⟩,⟨2,6726,0x110010200111,[.raw 2 0x35f7fd5 42 0xfe93904bf3801963705d53601963402932d1b2b432a04a62410e62301962201d21e781312e01b013502]⟩,⟨2,0x22ffe,0x210010001111,[.raw 2 0x3df7f55 10 0x1390201330130012f06]⟩,⟨2,19878,0x1001010120010,[.raw 2 0x1f777f7 34 0x1380202933102932d0c2b012801260182216e200a1f0a160a116e0e03f40304d819]⟩,⟨2,17032,0x1001010121010,[.raw 2 0x1f77777 30 0x1380203044b364b3101962d072b012a012601962428213c205a0e02c515]⟩,⟨2,63703,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013b02]⟩,⟨2,69224,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,56445,0x1001020110010,[.raw 2 0x1f7f5f7 12 0x1380201390131012d020608]⟩,⟨2,6574,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x19b30,0x1012010101110,[.raw 2 0x1df7757 8 0x13b020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4276.length) := [(1123,0,0),(2295,0,1),(1846,0,2),(1728,0,3),(2108,0,4),(2069,0,5),(2314,0,6),(1890,0,7),(2382,0,8),(2075,0,9),(2115,0,10),(2535,0,11),(1841,0,12),(1682,1,1),(1439,1,2),(2913,1,3),(1929,1,4),(3309,1,5),(935,1,6),(2095,1,7),(3330,1,8),(396,1,9),(482,1,10),(2870,1,11),(1986,1,12),(0xe31d6,1,52),(0x2487aa,1,55),(843,2,2),(1878,2,3),(2114,2,4),(1655,2,5),(2292,2,6),(2949,2,7),(2244,2,8),(2617,2,9),(2488,2,10),(1873,2,11),(1808,2,12),(1026,3,3),(2372,3,4),(1694,3,5),(1962,3,6),(2591,3,7),(2835,3,8),(2091,3,9),(1856,3,10),(1855,3,11),(1956,3,12),(0x355cf4,3,47),(1081,4,4),(1990,4,5),(1894,4,6),(2587,4,7),(2063,4,8),(2137,4,9),(2220,4,10),(1885,4,11),(2018,4,12),(1272,5,5),(2395,5,6),(1490,5,7),(3084,5,8),(1603,5,9),(1482,5,10),(2742,5,11),(1845,5,12),(1085,6,6),(1591,6,7),(1434,6,8),(2229,6,9),(2514,6,10),(2963,6,11),(2716,6,12),(0xbcf8d,6,56),(1102,7,7),(1597,7,8),(2521,7,9),(2500,7,10),(1642,7,11),(3089,7,12),(1273,8,8),(1062,8,9),(1105,8,10),(2447,8,11),(2292,8,12),(1425,9,9),(3080,9,10),(1950,9,11),(2654,9,12),(1575,10,10),(1897,10,11),(2435,10,12),(1016,11,11),(1287,11,12),(623,12,12),(94700,12,35),(0x1e900,12,43),(0xe35ad,12,57),(0x45809,14,35),(0x6d3ed,14,56),(46925,20,35),(0x4148d,20,56),(31223,22,32),(0x1be87,22,47),(0x28e49,22,54),(0x6598f,22,56),(0xa3fae,24,53),(0x40537,24,54),(22842,25,53),(39178,26,54),(45609,29,32),(0x3cff1,29,35),(7288,29,43),(34810,31,56),(26814,32,46),(35313,32,53),(0x20c7a,33,56),(43351,34,43),(0x381c6c,35,51),(0x2ff9e8,35,52),(0xe31ee,35,53),(0x11b70d,35,58),(60469,36,43),(0x2aa25b,36,54),(32938,36,56),(0x1c6319,36,57),(7012,40,53),(57143,43,45),(10383,43,47),(82247,43,48),(10086,43,50),(10093,43,52),(78565,43,56),(12369,43,58),(25461,45,46),(0x44b89,45,47),(51406,45,52),(0x29555,45,54),(0x2acab,46,46),(9047,46,56),(0xc5714,47,51),(0xe490c,47,53),(0x7eb4c,49,53),(0x254f3a,49,57),(0x59ec9,50,54),(0x67155,50,56),(0x6837e,50,57),(65321,51,54),(0x1858e4,52,53),(0x122857,52,57),(0xabc5d,53,54),(2313,53,55),(0x1f2ac,54,55),(10861,54,57),(0x3ee0f,54,58),(61854,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(705,![2,-2,-19,0,-10,12,14,30,13,-6,-13,-17,-40]),(1474,![3,10,19,0,4,-13,24,5,-13,21,20,-40,-7]),(329,![0,13,40,7,10,2,-4,-33,-22,-5,-7,11,35]),(317,![11,-22,-8,-36,-13,10,40,-34,-12,16,18,30,-10]),(1681,![0,4,-2,0,-1,3,-1,-1,4,-4,-4,3,-1]),(107,![4,39,-23,1,-7,27,-12,-13,38,-39,-40,26,-12]),(31154,![1,-1,2,1,-1,1,-2,-1,-1,-1,-1,0,4]),(388,![7,-20,-7,-2,-14,-6,12,40,10,2,1,-37,-19]),(564,![0,3,-16,5,-6,5,-20,15,33,-40,-30,14,9]),(2281,![11,-26,23,40,-8,22,-26,8,-32,-11,1,-10,21])]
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
theorem conclusion : AffineWireTree.Solves t4276 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4276

namespace W113Vega13.C08.N4279
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4279
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4279.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xfbf68eda4d71c558bf2c8,0x200100111100,[.raw 2 0x3fdf55f 14 0x13a013701360201080130020c04]⟩,⟨2,0xbf22e04417214307c1fd2,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x115407ad97e12e6bf525e4,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xb2ba51338bf439fc08d7e,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x209f47756f1fc9e668162,0x200101011001,[.raw 2 0x3fddd7d 14 0x13a02013701360130020c02010a]⟩,⟨2,0x822b83ceb9126be026bf2,0x100101011002,[.raw 2 0x37ddd7f 30 0x13a02029336323432330d2a0729141d5a1a281902841614106e0e079d17]⟩,⟨2,0xbb9f5c158c1c7bc2f02e,0x110010020101,[.raw 2 0x35f7fdd 10 0x1340202040135020104]⟩,⟨2,0x8c086c845eacb7c5013fc,0x110010020111,[.raw 2 0x35f7fd5 10 0x1340202020106013502]⟩,⟨2,0x14a85bc64375592e8b154,0x1000200111110,[.raw 2 0x1fff557 10 0x1390201310130012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4279.length) := [(0x7c97cd8a143ef3c1dd26,2,42),(0x75a8794b7ac21910dbcec,3,18),(0x28896cb4f66692574b5374,6,19),(0x1147bb41b6a5ea678564e4,6,29),(0x6769f2707231da06e0a02,6,42),(0x21138dab53eb064b68948c,12,14),(0xd15f155be144c3e1bc486,13,46),(0xf72d7e5ddd624b67c947a,13,52),(0x64bf8281a491e1956f90c,14,14),(0x7906e39c63101598f3cc,14,21),(0x480724bb61b70ddd6c510,14,22),(0x124c0dc2f1074fd6c4138,14,42),(0x3241bdc85c3ed75f4db18,14,56),(0x1b0af63eb535dace1cfb44,15,35),(0x3bc9d8dde27e5bd7cc16ae,15,58),(0x11b87c03e2e155b75e37f4,16,35),(0x1a9c78bc9562339f521884,16,52),(0x223c972782590f3523cffc,16,57),(0x3a14db0beb29ca82b51a98,17,35),(0x2043654eeea06061208f60,17,58),(0xe697095e139cdd83d1dc,18,43),(0x6fc8e55938e37949d3e7c,19,46),(0x197477e51039069a1b9c28,19,58),(0x5429d524ca993ba4ef9b4,20,25),(0x1d6ace6977469495977e7e,21,52),(0x19cfa3f93105da1ad00578,21,55),(0x131ff9ba8124c2c4d9a2f6,22,57),(0x4465aa7d63d4590f65d0c,24,25),(0x9f120eb3bf882647a1da0,24,29),(0x192b16ade92fafddffe52,24,53),(0x29a027ba31aed6037a494,24,57),(0x3b62ef6e27e3afde103c,25,29),(0xde376c03e1bbb8e90ba2,25,43),(0xfd27fc11ef9961cb73a20,25,46),(0x2792f3ea29b089f78fdeca,25,48),(0xc3c53490183ba31b95b0e,25,55),(0x8db5970e522c203187416,26,45),(0x8de0b21efdba4e103e05c,26,51),(0x7235fec8a6d9598e03b1a,26,57),(0x9cd84c2e8b960800c4e7c,27,48),(0x27f20dcccabf280db76e8,27,54),(0x129d2f663ee831b928dcd0,27,58),(0x83fb75f46453e8d605378,28,57),(0x1494c940d7aa8eca99c8,29,43),(0x21928ebfcbd8e81f62d960,29,46),(0x118d84581e0cbf30d65f16,29,55),(0x7cf76b82e976107ce7e24,29,58),(0x5169658df15838c2c5560,30,48),(0x3427459e1f2c4ddb715a8,31,52),(0x7daac178ef0981dfd4398,32,34),(0x833ee9cb00a87ac69e9d8,32,35),(0x3716ce858473dd870469c,32,48),(0x942e3ce83448b4f4cf9be,32,55),(0x11fddc8ca815d69225f2c,33,35),(0x11ee789cf1c0c0d17164c,33,52),(0x4522eb85ae1327d47bb2e,33,58),(0x3414ee7b93bf5e498d40c,35,42),(0x5c329ef03adb8fbb54c7a,35,43),(0xbdb73474cd3ae19f4db,38,58),(0x10c8f721988c36b96bef70,39,39),(0x33084e921ab181e0472675,39,54),(0x63c092fc604f0b7b9ad8c,39,55),(0xd9e170b4a92bc1d4b1,40,43),(0x31bf3d4b140e5d53c5de,40,57),(0x3dc5cfe1d3962073dd2e5,42,54),(0x3ee8687c5593d83ab06e6,42,57),(0x6196e5d5c5b750e0290b,42,58),(0x156dd0bf2875ad37e7da,43,43),(0x10f6e4f97d5acf22707b5,43,46),(0x166a21a0ebc11cf4ce7f1,43,47),(0x359e4f3252b89ba96134b,43,48),(0x48d5fa051f5d7623f2452,43,53),(0x44584fbe9377049f922d,43,58),(0x6ae2ab0226b32d374536,44,55),(0x1f13aefcb838b4e5d76973,46,46),(0x4e6158645ecb7b1dec9e9,49,52),(0x1c41d874bd5a7dd9fefdd9,50,50),(0x5888887d9d915f5a6a089,50,52),(0x1c0941c6d6aee785f12889,52,52),(0x2c80c4eac462bcc115f4e4,53,53),(0x432a7587f3252efa7cb8f,53,55),(0x2231ed1ac998df3582410,54,55),(0x13ed30a8dcdb2e0bbfe7f5,55,57)]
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
theorem conclusion : AffineWireTree.Solves t4279 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4279

namespace W113Vega13.C08.N4281
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4281
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4281.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2a8fdf0a9c037d219ef9b2,0x1001200111000,[.raw 2 0x1f7f57f 27 0x13b0219390d2b022a012604a624141f781e781b6e0e0a0d04f115]⟩,⟨2,0x403a6e3a37e095b4eca434,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13b020130020204]⟩,⟨2,0x6393cb6abc8e728716d2e0,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x14dc07867ab5978e30e8c6,0x1200100111100,[.raw 2 0x1fdf55f 32 0x6439283850370f36283419333c2f142d012b0220081d0a10080e01911b013002]⟩,⟨2,0x4d8898b3e4de2579ee1496,0x1001010110012,[.raw 2 0x1f775f7 27 0x4b3b64374b34082b032a0a1d501928140a1002ac01029315013802]⟩,⟨2,0x1b43b83f383d07320c8a64,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x259ade436b661608f4d20c,0x1101001210001,[.raw 2 0x177ddfd 34 0x1913b05340a33019b2f052e01962d062b032a03d623021908125e0e02c519012702]⟩,⟨2,0x239f379312879fe99dff0c,0x110011020111,[.raw 2 0x35f5fd5 12 0x13402060202020108013b02]⟩,⟨2,0x44e118b782648dcadc138,0x110211000111,[.raw 2 0x35f5fd5 27 0x19390d2b022a012604a624141f781e781b6e0e0a0d04f115013b02]⟩,⟨2,0x1389eccbf713c3831250c8,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204013b02]⟩,⟨2,0x17956433345c6064fa8432,0x120101011001,[.raw 2 0x37ddd7d 17 0x13801350134012e02240203020d013a02]⟩,⟨2,0x11fdf3d0ca189c8862fd3c,0x110010020111,[.raw 2 0x35f7fd5 10 0x1340202020106013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4281.length) := [(0x269484ce6ed8bf17b63164,3,42),(0x2cab2b10cf3313e65678648,3,47),(0x1f151e1db135ec8fbb12596,3,50),(0x9e2727bef5d1196afe0d0c,6,14),(0x5f58934cf691054067894,6,42),(0x43251d28946cc67c7d900,6,50),(0xbd827792e8f31557a70010,12,32),(0x2bafd199619f1ccbcb1c8,13,43),(0x6e28fe30a5d836d88d890e,13,56),(0x65e389ed0ff0a8634ddc18,14,14),(0x20f90b815043f3702f8f1b0,14,35),(0x266eb6b30c1db1c24118be,14,46),(0x471c3170fcb24da79132b0,14,52),(0x261d8a3a18cf00a942bdc0,16,57),(0x91f6d2e4752da3456b4790,17,57),(0x67633aaa80d54b9a61a3b4,19,35),(0x9513cf946a149e88fec7e,21,57),(0x8b839daf3d475f9794176,22,43),(0x8d06a6ce7660c3c4cee3c6,22,52),(0xb6710bc0ce38b746d397c8,22,57),(0x1586e0cc9ad9ce1407c4804,24,36),(0x2e888c38248ca2b66747bc,24,54),(0x89e2c237e9344c82f9ff58,24,56),(0x1255733ad93f4881d86434,25,25),(0x2a9eaa2026be17069b0d58,25,35),(0x1f3e55485c1177da142944,25,36),(0x3310e3ba83e5b51adff19a,25,39),(0x4daecdb5242476cb03fd4,25,42),(0x6aa1afae35f9b8cfb45d6,25,43),(0x18c96e0f6b25fe07e12f044,25,48),(0x136068ce9733f499439f8f2,25,59),(0x7dc32fa6757ae652978bd8,26,35),(0xb1485de67933787b7804,26,43),(0x14d31b4cb725484ad452b0,26,54),(0xb9c28bcace3dcec6eb32f4,26,59),(0x63587d9f8571efae59ec78,27,54),(0x5865e5f83a0cfddf38370c,29,48),(0x5e9c4b3b0e0948dc95c69a,29,52),(0x124aa6fc57038092fdf5ad0,30,36),(0x3d37d0d07f10f298944cc0,31,52),(0xf256ba541efe147a238cc4,32,36),(0x49b042b714cee6be01432,32,43),(0x55355482583e4146d388d8,35,38),(0x19f867abdbd0f1ae5f13a2,35,41),(0x163503b4b05e2468bd28c6,35,42),(0x5403c9232ff5a156dbff4,35,43),(0x5ce00f6ce1b17d7a2d51a6,35,55),(0x78b93da03b7c8f9cf2622,36,44),(0x1f883b83d37dab73bc60,38,43),(0x3edb694533972d231ed3c,38,56),(0x18b0381a8c2de3d76c79a7,38,59),(0x435d4492ee85eb955134fd,39,39),(0xc02c98f55658d76f50199d,39,54),(0x52622151e82b95a3716c8,40,52),(0x84b62261f2f226889f463,42,52),(0x6530eb5a9990c5fd671be,42,55),(0xc9bb121342b4052b95c8c,42,57),(0x3b18b4dc9482f580d1f7,43,43),(0x2aeaf78958b9b6e9bc09e6,43,47),(0x6bcd9c7610b219eac9e83,43,50),(0x4fcdf67d1c6a72238ab67,43,52),(0x739ad04b0415cac026961,43,57),(0x3e3519353fc33cf5337ba,43,59),(0x198f7db520e86df54ad777,44,59),(0x17bce9f55e9e32e4004f205,45,45),(0xaabff8e6362bb2fa60d39,45,48),(0x15767aa04f7da28cb31e7c0,45,54),(0xc8ae7c3744ace88f210e2d,46,46),(0x208ee1c7723ac2c9bc68652,46,47),(0xc5d77bf0d9c71d0fdc7ff8,46,56),(0xae1f077187944af67fe8b7,47,47),(0x1710a302ff72ee8745d1cbd,48,54),(0x5c76de27ed9f44f9399ab4,50,52),(0xccf3c56e76c763f0de2079,50,53),(0x2cb0088079b3b8312eded0,50,57),(0x1cd949d0e831a03f14771,52,56),(0xf29a095e6efdb5d9a33f0e,53,56),(0x2f550567c670457b65ebf20,53,59),(0x5ce114339c59cc370bd734,55,57),(0x1234409192dd1bacaa84f62,56,57)]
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
theorem conclusion : AffineWireTree.Solves t4281 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4281

namespace W113Vega13.C08.N4283
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4283
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4283.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xb788bba7f3eb3f7310,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013b02]⟩,⟨2,0x1ea799e744ddb1b3550,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0xa8eb6c39f77547fe80,0x1200100111100,[.raw 2 0x1fdf55f 25 0x283c143914371433012b0820081f02110210080e4115013002]⟩,⟨2,0x25d511f02f6d592510,0x1101001210001,[.raw 2 0x177ddfd 37 0x5ee3c05d5353233322f192e06872d1f2b0f2a012812e0230a191e1203e00e0cf21b012702]⟩,⟨2,0x139e4aced9acab24c84,0x1001010110012,[.raw 2 0x1f775f7 27 0x323c3237193419333230062b012a3219281401960101af15013802]⟩,⟨2,0x110a1ab5aad884d8bd8,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xb341e05628e2273108,0x110010200111,[.raw 2 0x35f7fd5 8 0x13b022204013502]⟩,⟨2,0x18065b1ce839685b764,0x110012000111,[.raw 2 0x35f7fd5 6 0x13b02013502]⟩,⟨2,0x2454611b9e47776e60,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x69b4aa1e2b20a9fdc0,0x10110201110,[.raw 2 0x3dd7f57 37 0x1270205ee3c05d5353233322f192e06872d1f2b0f2a012812e0230a191e1203e00e0cf21b]⟩,⟨2,0x188ac41bdf0cda1d504,0x120101011001,[.raw 2 0x37ddd7d 17 0x13801350134012e02240203020d013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4283.length) := [(0xb7304299f1760fc630,1,43),(0x9c51dfe2c764faeb8c,3,20),(0x1849a5caf7708cc6d4c,3,29),(0x32e5f29153cda5ec500,3,53),(0x4d1ce80a7f9408151ee,3,60),(0x126ee973aa2d8c0da6,13,56),(0x95f3894c7ca0a3d8958,14,35),(0x3f38b4c4e38b472dc6,14,46),(0x1af72342945aa5a03f0,14,56),(0x4dabd610ebead111b6,14,59),(0x1ae087ca089e8acb39e,16,57),(0x1da548034e65e22e3f2,18,57),(0x1b81d5a70357356c788,20,35),(0x9f64087dd2433eb94a,20,57),(0x135b177f7694cb95e30,22,35),(0x266f0a4fbc04d5db756,22,52),(0xa9a74ab2d5569c99a4,22,53),(0x195c55245d10ee1fd6,22,57),(0x4bf30dd8665aa269068,24,35),(0x86a144db2682874bf0,24,39),(0xa8a017c1bea360cf3c,24,54),(0x22612f3479dc1791736,24,56),(0x608294e076bec2ff50,24,57),(0x47f232697b96236844,25,25),(0x2ba3561db2920fd5ca0,25,35),(0x1239ce5f991ff63cd9c,25,39),(0x122f4654dd68b5f9e2,25,43),(0x208b8cd2045bdb5e13c,25,48),(0x19944dea34f5f8a0f56,25,52),(0xf2df77760028e134e2,25,54),(0x2db05f9a3599b5c3fb2,26,60),(0x2bf22d0ecfdc2399254,29,44),(0x803d1af60fee38380e,29,46),(0x739f616e2f4cc667d2,29,59),(0x52e6cd18f8fdfb7a0,30,43),(0x17e0c9b07b6fa4acf6,30,54),(0x2cbf05777f5d81e4266,31,54),(0x57e176e6bfb9a5ce08,31,57),(0x2ae25d92a6b0f22c78,32,53),(0x391fbe2c00bf2eca3ba,32,60),(0xc125ad33a8232f222c,35,40),(0x8811da0a5312ded718,35,42),(0x9afe3bfb5849d932608,35,51),(0xcfcb92f6876120c51ba,35,60),(0xa5a173b2dd16e01b17e,36,52),(0x54fdcf884625778e9d,38,56),(0x153d865d26287208b5,38,60),(0x57c114de5002fdb6254,39,39),(0x53b4ccd861ac57b20d,39,52),(0x1ca93fd95ff15634d6,39,53),(0x2b42c4cfd9b384d8dd8,39,54),(0x17b804a954b7ce60b4,42,57),(0x18914638c824e7feae,43,44),(0x335da258f68c915c3f,43,46),(0xb6cf9b3fb72d0f8c64,43,52),(0xddee9d7e7af10fb74d,43,53),(0x4176b709de2985c6f1,43,55),(0x45f4e82e66a08c14b0,43,57),(0x3ba3f95f85c690e9dc1,45,45),(0x4da1d666b98ef2bfdb7,45,54),(0x639f580c5b51a531402,45,59),(0x4bc234bc44b79287a77,46,46),(0x2988512d3abe15f17aa,46,50),(0x1a5887bffafab41720f,46,56),(0x360d318abf0915c5378,46,60),(0x9f68ede8584ca652187,48,52),(0x1fb0f7796516d59181,49,52),(0x34b1726ddec8d884b1b,50,50),(0x53c266dc51361a4a88,50,57),(0x342e6d6c71e76557701,52,53),(0xd04ed412a0282de66f8,52,56),(0x821607c1f4267c2a02d,52,60),(0xb70267d4f7b2f413bb0,53,53),(0x89b7d63cb8a9ed0f065,53,60),(0x61cc2b69fade2bac6e9,55,57),(0x11c65284f23d33c9b401,56,57),(0x263cd3952304136ae22,56,59),(0xf19c242bfe5c17ad16,57,57),(0x3f67cf72f06511ffa2d,57,60),(0xe261bbbf2f2e45d0e,58,60),(0x2fb6226e0da22780be5,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 97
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
theorem conclusion : AffineWireTree.Solves t4283 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4283

namespace W113Vega13.C08.N4284
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4284
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4284.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,42165,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1ff33,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1be14,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013b02]⟩,⟨2,0x1b370,0x1001010121100,[.raw 2 0x1f7775f 16 0x13c01390137013501340a012e022404]⟩,⟨2,11835,0x110101020011,[.raw 2 0x35ddff5 16 0x12e022404013c01390137013501340a]⟩,⟨2,59696,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x29dc2,0x1200100111100,[.raw 2 0x1fdf55f 32 0x6439283850370f36283419333c2f142d012b0220081d0a10080e01911b013002]⟩,⟨2,0x21751,0x110012000111,[.raw 2 0x35f7fd5 6 0x13b02013502]⟩,⟨2,57061,0x110010200111,[.raw 2 0x35f7fd5 8 0x13b022204013502]⟩,⟨2,12452,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x250cc,0x120101011001,[.raw 2 0x37ddd7d 17 0x13801350134012e02240203020d013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4284.length) := [(7161,0,0),(14518,0,1),(13686,0,2),(14620,0,3),(14698,0,4),(14455,0,5),(14389,0,6),(14024,0,7),(14423,0,8),(14698,0,9),(14754,0,10),(14397,0,11),(14563,0,12),(7127,1,1),(14940,1,2),(14204,1,3),(14234,1,4),(14367,1,5),(14419,1,6),(14656,1,7),(14373,1,8),(14188,1,9),(14078,1,10),(14365,1,11),(14393,1,12),(0x113a40,1,52),(6499,2,2),(14942,2,3),(14923,2,4),(14711,2,5),(14452,2,6),(14266,2,7),(14736,2,8),(14998,2,9),(14842,2,10),(14378,2,11),(13673,2,12),(7116,3,3),(14097,3,4),(14233,3,5),(14326,3,6),(14342,3,7),(14232,3,8),(14232,3,9),(14386,3,10),(14472,3,11),(14829,3,12),(13916,3,14),(0x307aa,3,25),(0x10238f,3,47),(0x2c0247,3,52),(0xb60eb,3,53),(0x4c884,3,55),(0x2b9033,3,57),(0x192139,3,58),(7152,4,4),(14325,4,5),(14453,4,6),(14592,4,7),(14296,4,8),(14140,4,9),(14063,4,10),(14334,4,11),(14535,4,12),(7198,5,5),(14421,5,6),(14649,5,7),(14389,5,8),(14259,5,9),(14125,5,10),(14344,5,11),(14215,5,12),(7220,6,6),(14577,6,7),(14450,6,8),(14339,6,9),(14228,6,10),(14383,6,11),(14116,6,12),(7511,7,7),(14701,7,8),(14392,7,9),(13898,7,10),(14251,7,11),(13395,7,12),(7198,8,8),(14245,8,9),(14118,8,10),(14380,8,11),(14233,8,12),(7071,9,9),(14326,9,10),(14443,9,11),(14757,9,12),(7394,10,10),(14572,10,11),(15395,10,12),(7244,11,11),(14562,11,12),(7625,12,12),(0x43f49f,12,35),(85419,12,43),(0x912a9,12,55),(62316,16,57),(0x6b12a,20,35),(0x2f862,20,57),(20531,22,25),(0x28432,22,35),(0x43733,22,52),(0x75da8,22,57),(19073,25,43),(0x19b5c,25,52),(0x19dcb,25,53),(0x4fa80,25,55),(4683,29,43),(0x7980f,34,35),(0x76df7,34,52),(0x251ebc,34,53),(0x9f012,34,57),(0x2939e,35,36),(37423,35,42),(0xffa92,35,45),(0x760e8,35,50),(0x18c307,35,51),(0xbf4fb,35,55),(0x773fa,35,56),(0xb7f8e,36,44),(0x12ded5,36,46),(0x2556a5,36,52),(0x57e3c,36,53),(0xe42dc,36,54),(0x3175a,36,55),(0x256fe7,36,57),(0xf028c,36,60),(0x2c525,39,39),(0x9f566,39,52),(0x1c0de,39,54),(95198,43,46),(74889,43,47),(18982,43,48),(45246,43,52),(9526,43,53),(0x48bad,44,56),(1249,45,46),(41039,45,47),(0x30275,45,52),(87024,45,54),(0x1a07a6,46,47),(0x1bacb1,46,48),(59936,46,56),(0xc6574,47,47),(0x3c6af,47,53),(0x6873c,47,55),(0x3b8fb,47,56),(0xa5297,47,57),(0x198e1,47,60),(0x34b71,48,52),(0x50955,48,54),(0x566e9,48,57),(0xdd377,48,60),(0x3af0d,50,55),(0x15ad8c,52,55),(0xc290b,52,56),(0xaddfe,53,53),(0xa2ef8,55,56),(0x8f4d4,55,57),(0x6e3b7,55,60),(0x81af7,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(991,![12,-7,-6,8,-4,-10,-9,-32,-10,5,29,7,40]),(1423,![1,-23,-15,12,-2,0,-2,29,0,0,3,-40,19]),(1409,![16,-13,40,-16,-16,-8,0,8,-8,-16,-14,1,15])]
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
theorem conclusion : AffineWireTree.Solves t4284 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4284

namespace W113Vega13.C08.N4288
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4288.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5e4a7,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x3716b,0x200100111100,[.raw 2 0x3fdf55f 14 0x13c013701360201080130020c04]⟩,⟨2,14010,0x200100111110,[.raw 2 0x3fdf557 14 0x13c013701360401080139020c04]⟩,⟨2,52897,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,12975,0x1002100111110,[.raw 2 0x1fdf557 10 0x1330203020106013902]⟩,⟨2,0x1cff7,0x1001010111002,[.raw 2 0x1f7757f 32 0x1963c019637019635019634062b01280a1a3c193c163c1402c515013a020104]⟩,⟨2,15017,0x1001010111012,[.raw 2 0x1f77577 29 0x233c1e3723352334012b021d041a0e190e160c14021078014619013a02]⟩,⟨2,68677,0x110010020111,[.raw 2 0x35f7fd5 10 0x1340202020106013502]⟩,⟨2,21957,0x1101110002,[.raw 2 0x3f5d5ff 10 0x13b012d012706013202]⟩,⟨2,32145,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,51688,0x1110010001112,[.raw 2 0x15f7f57 10 0x13202013b012d012706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4288.length) := [(15210,0,0),(30204,0,1),(30635,0,2),(30745,0,3),(30068,0,4),(30259,0,5),(30069,0,6),(29985,0,7),(30334,0,8),(30234,0,9),(29944,0,10),(30183,0,11),(31131,0,12),(15142,1,1),(30277,1,2),(30264,1,3),(30159,1,4),(30247,1,5),(30272,1,6),(30267,1,7),(30284,1,8),(30306,1,9),(30281,1,10),(30261,1,11),(30275,1,12),(0x25525,1,21),(0x77313,1,26),(0xe036a,1,28),(0x31ed6,1,44),(0x32914c,1,45),(0xb2dbd,1,46),(0x3e954,1,51),(0x14aa4d,1,55),(0xcea78,1,59),(14855,2,2),(28898,2,3),(30108,2,4),(29959,2,5),(30964,2,6),(30876,2,7),(29885,2,8),(29547,2,9),(31187,2,10),(30305,2,11),(29364,2,12),(0x1f693,2,55),(14581,3,3),(30458,3,4),(29892,3,5),(30820,3,6),(31374,3,7),(29528,3,8),(29361,3,9),(31841,3,10),(29865,3,11),(28940,3,12),(0x407409,3,35),(0x41556,3,36),(0x53a4d,3,47),(15222,4,4),(30266,4,5),(30092,4,6),(30279,4,7),(30142,4,8),(30508,4,9),(30251,4,10),(30252,4,11),(30179,4,12),(15219,5,5),(30501,5,6),(30705,5,7),(30155,5,8),(29610,5,9),(30647,5,10),(30102,5,11),(29555,5,12),(15005,6,6),(29709,6,7),(30671,6,8),(30537,6,9),(29464,6,10),(30392,6,11),(30961,6,12),(0x47de5,6,22),(0x118aeb,6,29),(0xfbf10,6,34),(0x25d76e,6,48),(0x133724,6,55),(0x172462,6,58),(14822,7,7),(30748,7,8),(30667,7,9),(29247,7,10),(30202,7,11),(31046,7,12),(15018,8,8),(29795,8,9),(30903,8,10),(30291,8,11),(29564,8,12),(15356,9,9),(31124,9,10),(30487,9,11),(29321,9,12),(14427,10,10),(30260,10,11),(31653,10,12),(15251,11,11),(30072,11,12),(14832,12,12),(0x35fcb,13,60),(0x49183,14,46),(0x67666,15,60),(0x2744a,16,54),(0x38162,20,25),(67122,22,24),(28207,22,25),(68058,22,54),(88771,24,35),(0x1b401,24,48),(0x2a0f5,24,58),(0x15d998,24,59),(0xaeb4f,24,60),(74122,25,29),(0x8c6be,25,35),(40533,25,48),(0x4a0b3,25,55),(0x5e7ba,26,60),(0x33360,28,60),(36604,29,43),(0x2666d6,34,54),(0x76c14,34,60),(80396,35,43),(0x199cc5,35,47),(0xdd963,35,52),(0x1d9538,35,53),(0x169a7b,35,54),(0x1837bf,35,55),(0x1cf42,35,60),(0x8f6d2,36,39),(0xc9e53,39,39),(0x15d52f,39,55),(8310,40,60),(868,43,46),(410,43,47),(0x1a565,43,48),(9365,43,53),(31508,43,55),(22984,43,59),(0x2db34,46,46),(0x1838fa,46,59),(0xe1ae0,47,60),(0x9b003,50,50),(0xcdc02,50,55),(0x1a91f,50,58),(0x63f2e,52,60),(0x2923a,53,57),(0x8528c,53,60),(0x42255,54,55),(0x196a6,54,57),(0x3be9b,54,58),(0x2e288,54,59),(0xcd505,54,60),(78458,55,58),(0x46d95,55,59),(0xc1999,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(4578,![15,0,8,6,-15,11,6,5,4,-40,0,-13,19]),(567,![8,0,-32,40,18,-3,-21,11,-14,4,17,-27,7]),(56,![36,0,1,-15,-2,-38,4,-14,-15,16,8,5,40]),(19830,![1,0,-3,-4,0,-1,2,3,-2,-2,4,0,-3]),(168,![10,0,-28,-39,0,-13,20,27,-18,-21,40,-2,-34])]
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
theorem conclusion : AffineWireTree.Solves t4288 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4288

namespace W113Vega13.C08.N4291
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4291
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4291.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x25941,0x1121001010001,[.raw 2 0x177ddfd 12 0x13e01390136020c08012702]⟩,⟨2,0x19b9d,0x1101001210001,[.raw 2 0x177ddfd 29 0x53e233b053a14370f34052f052e0a2304200a130212040e3c19012702]⟩,⟨2,99322,0x120101010001,[.raw 2 0x37dddfd 17 0x13a01350134012e0224020b013c020304]⟩,⟨2,5735,0x1201001011011,[.raw 2 0x1f7dd75 12 0x13e02013701360130022408]⟩,⟨2,0x243c9,0x1200100111100,[.raw 2 0x1fdf55f 12 0x13e01370136022408013002]⟩,⟨2,30094,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,70795,0x1000120111100,[.raw 2 0x1fdf55f 23 0xf3d05370a34053205271424021908180a011e13013002]⟩,⟨2,85837,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,58392,0x1101001021011,[.raw 2 0x177df75 23 0x13e0219360a340531021f041e021b04190618020d1e13]⟩,⟨2,0x1db7f,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x13b021437012b0f270a1e081d02140810280f]⟩,⟨2,83794,0x110010020111,[.raw 2 0x35f7fd5 10 0x1340202020106013502]⟩,⟨2,36586,0x112011001011,[.raw 2 0x35f5f75 10 0x13e0139012706013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4291.length) := [(5359,0,0),(10268,0,1),(10877,0,2),(9971,0,3),(9963,0,4),(9944,0,5),(10635,0,6),(9985,0,7),(9967,0,8),(9966,0,9),(10483,0,10),(10351,0,11),(10296,0,12),(0x2f6e8d,1,1),(10287,1,2),(10403,1,3),(10255,1,4),(10416,1,5),(10135,1,6),(10227,1,7),(9987,1,8),(10076,1,9),(10307,1,10),(10465,1,11),(10160,1,12),(0xfff98,1,35),(0x588f9,1,48),(0x26a5c8,1,52),(0x86952,1,58),(5662,2,2),(10002,2,3),(9630,2,4),(9902,2,5),(10792,2,6),(9849,2,7),(9797,2,8),(9821,2,9),(10667,2,10),(10493,2,11),(10296,2,12),(5458,3,3),(10480,3,4),(10956,3,5),(9598,3,6),(10441,3,7),(9683,3,8),(9821,3,9),(10335,3,10),(10863,3,11),(9960,3,12),(0xfb5ad,3,47),(0x29c50,3,51),(0x1a7ff6,3,61),(5349,4,4),(10573,4,5),(9862,4,6),(10452,4,7),(10352,4,8),(10321,4,9),(10032,4,10),(10222,4,11),(10223,4,12),(5520,5,5),(9519,5,6),(10457,5,7),(9674,5,8),(9826,5,9),(10286,5,10),(10878,5,11),(9932,5,12),(5494,6,6),(9988,6,7),(10656,6,8),(10547,6,9),(10336,6,10),(9766,6,11),(10491,6,12),(5194,7,7),(10359,7,8),(10395,7,9),(10109,7,10),(10251,7,11),(10209,7,12),(5765,8,8),(11233,8,9),(9818,8,10),(9226,8,11),(10630,8,12),(5533,9,9),(9913,9,10),(9449,9,11),(10576,9,12),(5236,10,10),(10562,10,11),(10166,10,12),(5554,11,11),(9860,11,12),(5219,12,12),(0x49201,12,43),(0x1d165f,12,55),(9877,13,43),(8260,16,43),(0x30355,19,62),(4959,20,43),(0x21510,20,54),(21083,22,55),(16842,23,43),(2972,24,43),(0x99c25,24,59),(89737,25,29),(3266,25,43),(72339,25,57),(0x4df34,25,58),(0x3053e,25,59),(0x2ade3,28,62),(0x3aa8f,29,61),(10597,29,62),(0x3fde5,30,45),(0x5653a,30,52),(81489,32,45),(37048,32,62),(0x1b6997,34,54),(0x16f76b,34,61),(0x2dcea,34,62),(0x1ed322,35,36),(0x2c315,35,52),(0xcf39e,35,58),(0xc9333,35,59),(0x4c2fc,35,60),(0x3bd1e2,36,54),(0x195998,36,55),(2169,37,43),(20253,41,62),(52574,43,45),(41280,43,52),(981,43,53),(56651,43,57),(10483,44,52),(0x42d1d,44,61),(0x6098d,45,45),(0x81cd2,45,46),(0x2fdaa,45,54),(0xd5838,45,61),(0x6a060,46,62),(0xa3c80,47,52),(0x74f41,47,61),(0x5899a,50,55),(47973,51,55),(0x3268e,51,62),(7159,52,52),(0xaf6e4,52,54),(0x156ebc,52,62),(0x3a99a,53,54),(69895,53,61),(0x3d100,54,55),(0x166945,54,57),(0x10733e,54,58),(0x6d5d9,54,59),(16697,55,59),(65561,56,61),(0x194122,57,57),(93271,57,62),(0x120a6f,58,62),(0x11119c,59,60),(0x6bef6,59,61),(0x1cca5c,59,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2fcd3,![0,0,0,1,0,-1,-3,0,-1,0,2,-1,4]),(1411,![25,1,40,-15,-22,-19,24,-15,-13,-13,15,4,3]),(710,![1,9,6,26,2,28,-22,1,-40,-31,11,35,-15])]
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
theorem conclusion : AffineWireTree.Solves t4291 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4291

namespace W113Vega13.C08.N4295
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4295
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4295.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xab72a1c3c5ab974116cc,0x1101201010011,[.raw 2 0x177ddf5 12 0x12d020c020106013e020304]⟩,⟨2,0x359fce8a43fa47fde11c,0x1121001010011,[.raw 2 0x177ddf5 29 0x374019371935192e012b0c1d02160a1402110a0e020d5517013e020304]⟩,⟨2,0xb28bec4d3a81ea2ba2d0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x67e980cb79c3458e55628,0x120101010001,[.raw 2 0x37dddfd 37 0x2934002933e048d3a03f43503f43402932f0c2b012801266e1f01dc1d0ac617013c020304]⟩,⟨2,0x65443cc4ded720ffbbcc,0x1101021010011,[.raw 2 0x177ddf5 12 0x13f0132012d06013e020304]⟩,⟨2,0x2a5d403adb191e315fd8,0x1101021011011,[.raw 2 0x177dd75 12 0x13f0132012d020308013e02]⟩,⟨2,0x13fe86e627471a104280,0x110101020001,[.raw 2 0x35ddffd 37 0x2934002933e048d3a03f43503f43402932f0c2b012801266e1f01dc1d0ac6170141020104]⟩,⟨2,0x18e59682a98ee647cf5a0,0x120101011001,[.raw 2 0x37ddd7d 37 0x1964003c23803c23503c23401962f062b01280196270a213c1f781d04d803079d19013c02]⟩,⟨2,0x12b639ff7f25bc0b0205c,0x1101001210001,[.raw 2 0x177ddfd 36 0x3db4007e83b03db3907e837152b012a322301d22003901314120a0e140d108219012702]⟩,⟨2,0x1793e8f74d9d0e26dc68,0x110010020111,[.raw 2 0x35f7fd5 10 0x1340202020106013502]⟩,⟨2,0x1814874bd34a200250730,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x310a35c3a6a334c9c1550,0x110210000111,[.raw 2 0x35f7fd5 12 0x13e0132012d020108013502]⟩,⟨2,0x1534cd04553327160b0f8,0x110101000211,[.raw 2 0x35ddff5 8 0x13a020104014102]⟩,⟨2,0x26093d55cc4f14e5bea94,0x1001010121100,[.raw 2 0x1f7775f 22 0x14102019640062b012902ac240a213c1e781d03db0f]⟩,⟨2,0x104455d538c585c0b5f24,0x1001010121110,[.raw 2 0x1f77757 37 0x14102010402934002933e048d3a03f43503f43402932f0c2b012801266e1f01dc1d0ac617]⟩,⟨2,0x2b063297c381d2fb9a978,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x39e2b67373026bcca9a40,0x1001010111200,[.raw 2 0x1f7757f 8 0x14102013a020104]⟩,⟨2,0xf38fb9e8337f1a2681b0,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x13b021437012b0f270a1e081d02140810280f]⟩,⟨2,0x52abf5a88bc16a260868,0x1001001210011,[.raw 2 0x1f7ddf5 38 0x13b02010401f53e5f38028e3701aa34782c012b0191271e203c1f0a1d321c14186c1005c61b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4295.length) := [(0x15c855dbea23a0152d280,3,25),(0x47f4389eacb1728d9b10,3,41),(0x9939a04ad03e6446acd0,3,43),(0x24fc0195f8ac7fb696e70,14,25),(0x127710418290af0681d8c,14,55),(0xd0f95a6a6c0786d6cb10,14,59),(0x971769dbb653ccef80f7e,16,55),(0x7dbe5e664d2fda937c466,17,55),(0x627fe5cb41615eb3d5b40,18,63),(0x76fef53d31ad87dad0b30,18,64),(0x50ad8b6b71142eea1ad90,19,46),(0x1359257f69e5b747055d2,19,55),(0x225fa29b02459158a224c,19,63),(0x3b9309805a77a534f5e20,19,64),(0x1843f80de91e206319ab8,21,57),(0xe63d443617f13cdce5720,22,35),(0x3f7f306c714e9e301b2d0,22,57),(0xed982d143fc9e213a354,22,63),(0xc25a2afa3043298fe9d68,22,64),(0x75c1952a9f9844b419c58,23,55),(0x3582a90d8f72a115786fa,24,55),(0x10efda4447e587f9573c8,25,46),(0x14c69cf6d59955bf35d0c,25,63),(0x2bdb1e72a4cf2608fa430,25,65),(0x2c0b3854fc88da1403b82,26,55),(0x77aa606b1bd1fe3cc1c58,29,52),(0xb460d5b7dd5c0a4fd2d0,31,31),(0xe72ffa2698e969d029d20,31,35),(0xe38f949a5a5e96dd850,31,43),(0x19c9e492bf9157c422ec6,31,55),(0x3e15849c7412bd8df0cd0,31,61),(0x25eb0141cf6df45d16f98,31,63),(0x33010942a198fe79ee5e8,31,64),(0x6c9a70e474e47d9a4628,32,45),(0xc8e681282921db9b7c4c8,32,47),(0x4f2096477046e2fb6e10,33,43),(0x995808334de129361a750,33,47),(0x5920d71ec38fce5dd03b0,34,52),(0x14b60532d0e48747f0678,35,42),(0xc8f86e61d16739b518d08,35,48),(0x509de4fcd0173ba49942,42,55),(0x145f4a2f872cbef5ad38,43,43),(0xf4bc6c3de979f0c91008,43,47),(0x42fa17c82b051a4a3d98,43,52),(0x25ef327486b1846cbf579,43,55),(0xc265bd109376e0a74618,43,57),(0x726ee15b229c9a3f58a0,43,61),(0x8064eba3a1a6a9159e5e,43,63),(0x7e710c086a9416a6c890,43,64),(0x91425e5fbbeea3ad4bae0,44,52),(0x1e8b1aa771f3c877cdce84,45,46),(0x109ecb1ccb1a8cba4d38c,45,54),(0x4f5e2aeac4306ec18d7d8,45,61),(0xfe88243620d87f9bd64de,45,63),(0xcb525a88e58759653e878,45,64),(0x124f041dab383a7ee5cb70,46,47),(0x12b2510d30d6d31de8b898,46,59),(0x79afb87671218795ea1b6,48,63),(0x42f30a903ee80ad66bcdc,48,64),(0x260305cc349f4195d51e2,50,55),(0x13b53b8594d3f155b48dfc,50,64),(0x20a3bfc4aa1626d54fe2a0,51,53),(0x5f5e0651e9d1b3cf03058,52,52),(0x21f4f5ca3a926c9e0c1710,52,53),(0x22de2bfbbfb9291b699c8c,53,53),(0x3620632fc885c9a1900e0,53,54),(0x48ed55c08c0e6800553df,55,61),(0x1c37db646f60ca80796f4,56,61),(0x8b8f0a4200c66e305c5f4,57,57),(0x79b0a281da83f61f0010,57,60),(0x7cb13598ab40154dabdc,57,62),(0x24e52dbfa2f8584e50a08,58,58),(0x40231dd187c4aa86f24c0,58,61)]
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
theorem conclusion : AffineWireTree.Solves t4295 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4295

namespace W113Vega13.C08.N4296
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4296
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4296.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x3979abcddc081948d733f10e,0x110101000012,[.raw 2 0x35ddff7 34 0x1410204bf373e2b032a1d2601821f02a21a641801821702841664150182110ed317]⟩,⟨2,0x2f0be042eb932abfa48b9d84,0x110101001012,[.raw 2 0x35ddf77 31 0x1410203044b3e0196374b33132b072a0726461a1e191e181e151e0e03db17]⟩,⟨2,0x157b31769155f83e679ee3ce,0x1200100110100,[.raw 2 0x1fdf5df 18 0x141013d01370134013302010c0130020304]⟩,⟨2,0xf9dba2eb38d6195c43bd8a4,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x10414ab7aee10b6645f7ee10,0x210101000011,[.raw 2 0x3dddff5 23 0x14102053f0f370534052e0221021a02180211020f1413]⟩,⟨2,0xa6fafca0206e27857af48db0,0x120101010001,[.raw 2 0x37dddfd 13 0x1941012b01261907013c020304]⟩,⟨2,0x34b1b179f05705d2ad1efdbe,0x111001020011,[.raw 2 0x357dff5 29 0x12e02143f323d143719341432012b14275024021f02191e1804107819]⟩,⟨2,0x487db825ebf54d40e9295cb4,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x6089eedf8b4794943226f2be,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0xca19299a99f8ecaa0d09158,0x1000120111100,[.raw 2 0x1fdf55f 29 0x143f323d143719341432012b14275024021f02191e1804107819013002]⟩,⟨2,0xb2a7a2984b17a587a2f934,0x1001210110100,[.raw 2 0x1f775df 29 0x1e13f7d3402de33042b092a321f281b01b418280f05a3130141020304]⟩,⟨2,0x3128730680ed2e5211f96b68,0x1001200110100,[.raw 2 0x1f7f5df 23 0x133020f41053f05340530041f0218021702101e031413]⟩,⟨2,0xf778614f3c77e39ee501bf2,0x110201000101,[.raw 2 0x35fdfdd 25 0x13a020f41053f05370a350a34021a061802140a031e010f15]⟩,⟨2,0x3bfa9dde1f3314b94d3df7a0,0x110010020111,[.raw 2 0x35f7fd5 10 0x1340202020106013502]⟩,⟨2,0x5c800b489f9247fe0559468,0x1001210110010,[.raw 2 0x1f775f7 29 0x5f41413f28370f351e340f33022b041d2018101404105a015019013802]⟩,⟨2,0x91ef14bea41b3ebf92a5cee6,0x1001010110002,[.raw 2 0x1f775ff 37 0x2de4102de3b03903702f7341933122b012a022801aa19018c1801a01406b9170138020104]⟩,⟨2,0x34a2e7fe84c19e092d80da76,0x1001010111002,[.raw 2 0x1f7757f 29 0xa4114370f350f34012b061902180217041604141e0323170141020204]⟩,⟨2,0x160c5b1fe6b8e2ff91dc9e6,0x1201011010011,[.raw 2 0x1f75df5 16 0x13f0132012d06014101370136020308]⟩,⟨2,0x23eaa6168e98678c5f7d3332,0x1210010001111,[.raw 2 0x1df7f55 17 0x132020141013f01370136012d012c020d]⟩,⟨2,0x299d4364dcacca6bcdc5bca4,0x1000101211100,[.raw 2 0x1fddd5f 8 0x13d020130022204]⟩,⟨2,0x3261beec8f35c0964bf746c,0x1001010210001,[.raw 2 0x1f77dfd 43 0x2de4102de3b03903702f7341933122b012a022801aa19018c1801a01406b9170141013d0137012e01270a]⟩,⟨2,0x16a1f80a6bc3b6bd6d4fe374,0x1001010210011,[.raw 2 0x1f77df5 36 0xf410f3f1937022b041d08190a14041023110241023d013902370136012e012702030211]⟩,⟨2,0xf1e88e6646f2bbc06a0b960,0x1001010211001,[.raw 2 0x1f77d7d 42 0xa4114370f350f34012b061902180217041604141e0323170341013f013d02370136012e012702020211]⟩,⟨2,0x1bf6ff118386b3bb738d95cc,0x20110101100,[.raw 2 0x3fd775f 29 0x13e020304374019371935192e012b0c1d02160a1402110a0e020d5517]⟩,⟨2,0x3873ce1d5e2bc3bf6048ac4c,0x100101210001,[.raw 2 0x37dddfd 29 0x41412d3e193a2d37232f232c052b0e1e12190a1308117317013c020304]⟩,⟨2,0xb77ce88623c0dc743f66d4c,0x1001011210011,[.raw 2 0x1f75df5 32 0x12901260a210a1e141a40190a170a150a130a0d01d215014101370136020308]⟩,⟨2,0x1ee038721370ac4d067fdafa,0x1001211010011,[.raw 2 0x1f75df5 33 0x3241193f05350532012b021f021d021916180a0e28031e17014101370136020308]⟩,⟨2,0x1e719b98aa669319ad74f7f0,0x1210001010011,[.raw 2 0x1dfddf5 10 0x140020137012d012706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4296.length) := [(0x6f58be28c6999fdd80186372,3,38),(0x54381eb807dafc3dcbc8d5de,3,40),(0x78e783c6d4eeac07a9030e,13,43),(0x563ed6b61c62382b31f9e860,13,59),(0x6fff5aeecdc4fcf0804fa7a4,14,14),(0x937ab4354245fdaf7cd0bc0,14,22),(0x2545b9580ff985d18584adc,14,25),(0x85c59d4746ba05dc3cde9014,15,55),(0xe3481d04f8300698861f568,16,64),(0xa11a537efee7a830a1f26ce8,17,17),(0x6010f26e36e2a6e90a6ed90,17,43),(0x5564bd0d6235651040cc1d8a,17,61),(0xb01ce5efc8fa18e3452c72a,18,43),(0x106afd7b57df0635fcce28be0,18,63),(0x435127654f04e34d434e583e,19,64),(0x514346cf0bbb86c4961bae38,21,52),(0x56d93bfea8a9c35d86c71320,21,60),(0x60d5df6add93ccd11d2a11f8,22,25),(0x21220fed7d5a85f3019340a8,22,52),(0x12c20b1a84c18dbbb69670df6,22,55),(0x37a0b7cd095974916b2b07a6,22,60),(0x51ac2327f6deae85ddd8a42,22,64),(0x8cc84ecb7c157d0cab82d94,24,53),(0x69551ede5bf5eea33d87fb9a,24,54),(0xa14741d888ad605223d13dbe,24,61),(0x7a483dd7d0c7fc57a5ca79b0,26,59),(0x65576a4607f330aa5b33dd28,26,64),(0x380a6575be5f6277334e3890,27,65),(0x92a5dbc7301c189a328ad6dc,28,52),(0x1607fc573bd8c758d5be2078,28,63),(0x43c5aee61ee8a588d5bb6008,29,29),(0x11e84825c6d34634018086e4,29,44),(0x6efed3add6da458bbc62dc06,29,63),(0x6dd7cc9a16e341029e9dc9ba,30,52),(0x3515098731220a1fd4402302,31,58),(0xbe2060f43cb14bd73449ba,32,43),(0x717b206e6496ace101f4b16c,32,55),(0x611dd23ade6a5256b435055c,33,64),(0x21ced49a053964f27fff258ae,33,65),(0x2a8bf25ecfc64ed4e737426a,35,41),(0x170da5afb87a4ff7471e77d,38,43),(0xa9647d6fe0bd926d77aea40,38,53),(0x1abea6f61323382a661e8127,38,54),(0x2374e347a16fa07e8fe821d7,38,55),(0x1333f187a77c6cbf5218bd9a,38,61),(0x8114cabbb0e82f838ff39574,38,65),(0x576e308b77df71884c4f8a2,40,52),(0xc81ab5c3efc84fc461a45c6,40,54),(0x198397681e4dc6b81b6af82c,40,63),(0x13c2de2579ad39218a946b5b,41,46),(0x2621be8fd78d13d9ae6041f4,41,55),(0x1b113a90422ffeaf57f11175,41,65),(0x17ec3f1001f30f4bced4a2bc,42,52),(0x9d3f38f72f29aa42eb306c7,42,54),(0x2a70549a8c7bf3ae13d45fca,42,63),(0x18033f992e0c67f9b6e033b,43,43),(0xb755abf7f1ed99ded848fb2,43,46),(0x239941b99e1ad5aa6bfac7e5,43,47),(0xe4afa35246014508ca16ff5,43,55),(0x1bc9ada09291a5821b1ec536,43,57),(0x20c6fa5876a593fbaa7fa0a9,43,64),(0x2144187e8fee250c33cc8d792,50,50),(0x5ce3e13ce1314d276a05a104,62,62),(0x1011bb0b1ada5141378af2838,64,64)]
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
theorem conclusion : AffineWireTree.Solves t4296 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4296

namespace W113Vega13.C08.N4297
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4297.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x35c5e78923f9fce9dc,0x1001201111000,[.raw 2 0x1f7d57f 12 0x13502013e0132012d020108]⟩,⟨2,0xdf233f29d1b90700,0x110201010001,[.raw 2 0x35fddfd 19 0x13a01350134012e0224020b0140020c020106]⟩,⟨2,0x3f883c5e3e4f8a4e7c,0x110201010011,[.raw 2 0x35fddf5 10 0x12e0224040140020c04]⟩,⟨2,0x6ae4692da8c41e5d88,0x120101010001,[.raw 2 0x37dddfd 17 0x13a01350134012e0224020b013c020304]⟩,⟨2,0x2616c3fc452387f02c,0x1101201010011,[.raw 2 0x177ddf5 12 0x12d020c020106013e020304]⟩,⟨2,0xab0412af1c8a6f274,0x1121001010011,[.raw 2 0x177ddf5 10 0x12e020c04013e020304]⟩,⟨2,0x2c3b0174843861ee2c,0x20110101100,[.raw 2 0x3fd775f 10 0x13e020304012e020c04]⟩,⟨2,0x8ef05d680bd4ad7de8,0x1001010110002,[.raw 2 0x1f775ff 16 0x140013b0134020c02010a0138020104]⟩,⟨2,0x333479f219defeb40,0x1001010111002,[.raw 2 0x1f7757f 18 0x140013b01350134013202010c013a020104]⟩,⟨2,0x4f13468ea0f60cb2a0,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x448c6c860f81779438,0x1001010101112,[.raw 2 0x1f77757 21 0x140013b0132020108013a01350134012e0224020b]⟩,⟨2,0x2451e018ab7ea419bc,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x10b1c56931761c61ac,0x110210000111,[.raw 2 0x35f7fd5 12 0x13e0132012d020108013502]⟩,⟨2,0x24ead2697e63a49ea0,0x1110020001111,[.raw 2 0x15fff55 40 0x1320206a0400cc03f079d3e7d39079d3503a934079d2d122b0326142001aa1f01821e641d10b41b]⟩,⟨2,0x1706132aa49885e20,0x1110010001112,[.raw 2 0x15f7f57 25 0x132022840053e3c3b0535012b1e24021f081e101d02134115]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4297.length) := [(0x2c22ac4336e75b8c610,1,13),(0x281bd77d760708d8680,1,14),(0xf8a864f606809095d8,1,17),(0x85631d999117ee7c60,1,19),(0x189a49aa0160149cdf8,1,29),(0x4f2589ce48970fbafc,1,43),(0x569b5ec65dbb7dd1dc8,1,63),(0x10e78b0a433abbfb36c,3,59),(0x449b7ca5089e7acef2c,12,46),(0x8e1800e86daf3aa884,13,59),(0x7fee83aa193db4814,14,50),(0x27c2e764c46dd66eb60,16,35),(0x4a5bb66e61cf330008,16,47),(0xee6c5eee9327c1b2a8,18,55),(0xda43852b29960eb44,19,63),(0x51d5d239cfe5fbdf90,20,59),(0x5e21c5ebcd21b0e448,21,55),(0x521414aee2d76c5ab4,22,55),(0x3d6303f66b6481d318,22,59),(0x1bcfc643a8f3e446e08,24,47),(0xaca40a891bfd307840,24,59),(0x1cdb6346238657cef48,25,35),(0x1932ef16b7ec61c238,25,55),(0xe9afd39e6e955821f8,26,55),(0x12a3040865aa04a34,29,43),(0x415172048bda97f4d6,29,47),(0x17079a5bad30f070cc,30,55),(0x293bbeaba314d46a40,31,55),(0x7e6c501df05713d80,32,36),(0x2b1eafeef1604ecd98,32,55),(0x3d11c9513889325340,33,47),(0x4fa07771534eb3dbdc,33,58),(0x22a5bbf2286e433767c,34,52),(0x10ee52e8196f4629a64,35,52),(0xfaadef6f5e854d67a0,35,64),(0x16610ec5f17afb2efa0,36,46),(0x22823440795e12d0b80,36,63),(0x1a4e0fdaaa4fdf98c,43,43),(0x38847b46a35f6046,43,45),(0x1bb04263e364216894,43,47),(0x65fd584294af7c332,43,55),(0x8fd26b4799ff5c39c,43,56),(0xf4f2a705ed5aa06cc,43,58),(0xb91ce45c0a548ba8b,43,59),(0x7518e88094eb7fd1e1,44,47),(0x3f5c9126c6b0c3ad50a,45,46),(0x194f139e79279ec806,45,54),(0x1ff64a6c9cc1d627c20,45,61),(0x4f3345ff13dc18a378,46,51),(0x2acd415b0ba34e17313,46,59),(0x499107496c4c893526,47,51),(0x186eeab15c29292cad9,47,52),(0xf8061a5019b900d543,47,54),(0x1001d426c098b2bc4f4,47,63),(0x3247d1994eade658fe4,48,52),(0xa273d8bc6cf5e821f6,48,63),(0x2132d0be186833457d6,50,61),(0x636c37ce2be7a7a7fe,51,51),(0x2ee32d68a4bfa32fda,51,61),(0xeb03eeff06df720434,52,58),(0x2118400e675d1eb098b,52,59),(0xbe0f9461bf9f431c,52,64),(0x9113008fe968998d2a,53,53),(0x276cbf40f6d6cd7e340,53,59),(0x28a0ed4ddb6a6b03b3c,54,64),(0xb3fa9c460084aa3a,55,55),(0xa6cff68814ad72fe18,55,56),(0x92b3f721f465793f06,55,61),(0x207fd6a1753252fd324,56,61),(0x12c6d4c28ad4f775cde,56,63),(0xf2d192800910a2b638,57,57),(0x2bbeb9ea5f5a207b1c,58,61),(0x252fd0b86a41dc519ee,58,63),(0x268492d26f1c5c12c21,59,60),(0x3916f3fca08f3412995,59,63),(0x16f364172a96e170eb8,62,64),(0x3cd19ceee01a88da7c4,63,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 95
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
theorem conclusion : AffineWireTree.Solves t4297 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4297

namespace W113Vega13.C08.N4298
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4298
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4298.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x82a7b956ccc80c3c95e,0x1121001010011,[.raw 2 0x177ddf5 10 0x12e020c04013e020304]⟩,⟨2,0x229989aa0b2f1b250936,0x1200100111100,[.raw 2 0x1fdf55f 19 0x13f013d013701340133012f0401020f013002]⟩,⟨2,0x3fe523461e97d565c258,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x861464430e499f8eb0a,0x1001010111002,[.raw 2 0x1f7757f 27 0x643f7d3764356434062b01285a19321401fa0301fa13013a020104]⟩,⟨2,0x3842a38fdc007b0de816,0x1001010110002,[.raw 2 0x1f775ff 21 0xa3f053705350a340533081902140f0f0138020104]⟩,⟨2,0x274da4d16a142c0bd00a,0x1001010110012,[.raw 2 0x1f775f7 21 0xa3f053705350a340533081902141e010f11013802]⟩,⟨2,0x1d0aa74fcbc062d17e00,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x202218012aa312c750,0x1101001210011,[.raw 2 0x177ddf5 27 0x193b19371e2f1e2e012b3c23021a18130c0e64017315013e020304]⟩,⟨2,0x317cb6395625903c53a2,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xfa1449e2cb995c85900,0x120101010001,[.raw 2 0x37dddfd 17 0x13a01350134012e0224020b013c020304]⟩,⟨2,0x99951873ecaaf2a391e,0x20110101100,[.raw 2 0x3fd775f 10 0x13e020304012e020c04]⟩,⟨2,0x8975558fbe66788b62a,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13e020304193b19371e2f1e2e012b3c23021a18130c0e64017315]⟩,⟨2,0xe1375a64795bd14703e,0x10110201110,[.raw 2 0x3dd7f57 32 0x1270202a73b2d3a01c33764345f2f5f2e022b64231620501316122a0e04a119]⟩,⟨2,0x20a67240a166d97bfeac,0x110010020111,[.raw 2 0x35f7fd5 10 0x1340202020106013502]⟩,⟨2,0x12622d560ec844cf270e,0x110210000111,[.raw 2 0x35f7fd5 12 0x13e0132012d020108013502]⟩,⟨2,0x11f42929691d0304652a,0x110101001102,[.raw 2 0x35ddf5f 21 0x138020a3f053705350a340533081902141e010f11]⟩,⟨2,0xbc4698674bad502fae6,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4298.length) := [(0x732e5b9911df1757a014,1,17),(0x998739bacaaeac302ab0,1,24),(0x1163528f936586fbbac6,1,38),(0x130ef07b95dcbcda7eca,1,42),(0x812762aac6142a5d5ae,1,43),(0x58d405e0ee73d8522422,1,51),(0x134ae1debb67e755096,3,41),(0xc259f95d3bef9066d580,13,59),(0x868a85ca34571063cd04,13,63),(0x779061d2b3e7c8bc9134,14,46),(0x615c87ebfb141faba968,14,61),(0x3e96e7f62e83691409a,14,63),(0xed067e3442b07c570808,16,35),(0x5b07b09b6649f53910b2,17,53),(0xcf208ab2f5025f9cc50,17,61),(0xd2c57f9f812a58e3ee8,17,63),(0x5a8d47d464d9655eadb0,19,55),(0x3b937d057f89b3fe113c,20,35),(0x5e4fc61ac379ef95c34,20,47),(0x2ca8996154d321a4ff2e,20,61),(0xd77d1d338c2e407b8ea,22,47),(0x2f06d39d5995746af252,22,52),(0x12319ad7673c436045748,24,35),(0x59427946eb55c792cff2,24,59),(0x118207ea61bbeee20333a,24,63),(0x15462829782c11e4dc78,25,25),(0xbd5902fef34eeb92ae28,25,35),(0x4a588f3abefdeb4d7460,25,52),(0x39b66dfa0367a8a96760,25,53),(0x21cc17e0435ff8b6f054,25,62),(0x178c8b22ad384d793c7a,26,59),(0xa58559387d48c61840a,29,43),(0x989c498049fffaf9c642,29,46),(0xc2b8db3d8e4d575376a,32,45),(0x71903154f49169b18768,32,47),(0x8e989ece6255dc6a134,32,53),(0x275eded213b607fd69e,33,51),(0x6e016b667013de668156,33,63),(0x9c8fb28638f57297376,34,43),(0x839ec28d8fc467ae604,35,40),(0x32f6db4f86de967da6c,35,41),(0x15b7a97e0c63e3a14e00e,35,52),(0x483291d9ebfa24f9a5fb,39,52),(0x4ce0a8d188dd6098adaa,39,62),(0x2f68b91ddc219fe509e,42,61),(0x1efc5f9dc87207e6ccc3,43,47),(0x1e56c1941e8c2fe1b0b,43,51),(0x1211548d47f805140c97,43,53),(0x2041a0fb16b89ab469a,43,55),(0x174dcd9aab51658091a2,43,59),(0x3753334108bbd4fa218,43,60),(0x3fb50e52dd7a3aef887,43,63),(0x341892ac83ab06c3f80a,44,45),(0xd1331d023b78958c8da5,47,47),(0x7d8694df6e7f12f0bbee,47,52),(0x34e936f4a8edc8c9e18d,47,53),(0x75ebc18771e67395ed1f,47,54),(0xc4c9740261383c30c66a,47,60),(0xfcbec4d86d41c2436640,48,52),(0x14f8c4337ea6c50bfe54c,50,50),(0x210006220cf17969bdbd,51,55),(0x22ed4683e9497f3e4fea,51,61),(0xba8042efbc6d41ebcfc,51,63),(0xa4f7ef542f4782c70fe,52,52),(0xd0054d9ce31d772906f2,52,63),(0x188d1a0ccd2ea7ba47aa2,53,53),(0x22f71f061ef448adab61,53,55),(0x35bd8c935d4129b91493,53,61),(0x592f82a4bae7bbf694d9,54,55),(0x198d314ca456cc784dfbc,55,59),(0x80308e29fdbd4ee43c49,55,61),(0x48b773f2de127dc02dec,57,57),(0xaeac79f8531261269884,59,60),(0x207d6a31138a74f986679,61,63),(0xaca7c342607cf9013318,62,62)]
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
theorem conclusion : AffineWireTree.Solves t4298 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4298

namespace W113Vega13.C08.N4299
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4299
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4299.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,99571,0x1002101111000,[.raw 2 0x1fdd57f 8 0x13502013d020204]⟩,⟨2,0x4235f,0x1001010110002,[.raw 2 0x1f775ff 31 0x1963d643b3237193419336431322f062b012a321928180293170138020104]⟩,⟨2,1619,0x1001210111000,[.raw 2 0x1f7757f 25 0xa3d0a350534052f0a240219061802140a031413013a020104]⟩,⟨2,54933,0x1001210111010,[.raw 2 0x1f77577 25 0xa3d0a350534052f0a240219061802140a0328011415013a02]⟩,⟨2,74006,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x31eb6,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,27971,0x110210000101,[.raw 2 0x35f7fdd 34 0x2933d7d3c03a93a7d37019634062b012a03f4243c1f78180a1004bf170135020104]⟩,⟨2,63695,0x110210000111,[.raw 2 0x35f7fd5 27 0x283d0f370f361933012b4624101f021e0210080e1e013c17013502]⟩,⟨2,98407,0x112010000111,[.raw 2 0x35f7fd5 8 0x13d020204013502]⟩,⟨2,14301,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,11204,0x110101001102,[.raw 2 0x35ddf5f 25 0x1380201963d4b334b2f062b0129281a5a191e141e1002c513]⟩,⟨2,18225,0x110101001112,[.raw 2 0x35ddf57 31 0x13802010401963d643b3237193419336431322f062b012a32192818029317]⟩,⟨2,60399,0x120101010001,[.raw 2 0x37dddfd 17 0x13a01350134012e0224020b013c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4299.length) := [(1290,0,0),(2003,0,1),(1951,0,2),(1945,0,3),(2654,0,4),(2012,0,5),(2019,0,6),(1964,0,7),(1993,0,8),(2060,0,9),(2028,0,10),(1994,0,11),(1910,0,12),(1106,1,1),(2195,1,2),(2161,1,3),(1960,1,4),(2166,1,5),(2166,1,6),(2228,1,7),(2157,1,8),(2201,1,9),(2172,1,10),(2181,1,11),(2197,1,12),(0x13507d,1,14),(0xb728f,1,18),(27922,1,43),(0x16c5b8,1,45),(0xc8d74,1,46),(0x192fdb,1,51),(0x3d5983,1,52),(0xadb83,1,55),(0xa2492,1,59),(748,2,2),(2485,2,3),(2067,2,4),(2203,2,5),(2148,2,6),(2403,2,7),(2260,2,8),(2437,2,9),(2171,2,10),(1891,2,11),(1759,2,12),(1102,3,3),(1921,3,4),(2241,3,5),(1910,3,6),(2113,3,7),(2215,3,8),(1967,3,9),(2232,3,10),(2230,3,11),(2555,3,12),(93707,3,25),(77968,3,43),(0x17625c,3,47),(0xf9b70,3,61),(1296,4,4),(2094,4,5),(1763,4,6),(2060,4,7),(1983,4,8),(1758,4,9),(2096,4,10),(1920,4,11),(2238,4,12),(1038,5,5),(2189,5,6),(2040,5,7),(2151,5,8),(2330,5,9),(2138,5,10),(2258,5,11),(2090,5,12),(1361,6,6),(2357,6,7),(2220,6,8),(2005,6,9),(2057,6,10),(2167,6,11),(1977,6,12),(0x51899,6,58),(0x2f31a0,6,59),(0xd0d0e,6,61),(974,7,7),(2111,7,8),(2364,7,9),(2104,7,10),(2384,7,11),(2088,7,12),(1096,8,8),(2209,8,9),(2141,8,10),(2225,8,11),(2153,8,12),(780,9,9),(2250,9,10),(2110,9,11),(2654,9,12),(1084,10,10),(2184,10,11),(2186,10,12),(998,11,11),(2106,11,12),(934,12,12),(0x2f8662,12,35),(0x4639c,13,59),(91987,14,58),(91169,18,47),(0x206f7,22,47),(0x408a8,24,35),(0x8a748,24,59),(0x6ff68,25,35),(89483,25,54),(41438,25,56),(0xc1de0,25,61),(63360,26,47),(0x2097ce,35,36),(0x620d7,35,47),(0x102bfb,35,51),(0x180f5a,35,52),(0xd22f7,35,55),(0x326142,35,60),(0xf78e8,35,61),(0xa4132,36,55),(0x1e362c,36,60),(0x28b9d,39,55),(178,43,43),(17378,43,46),(57455,43,47),(28749,43,52),(28175,43,53),(36789,43,54),(59307,43,59),(76737,43,61),(46033,45,46),(0x46fe1,45,54),(0xd9877,46,46),(50473,46,47),(0x37034,46,51),(4999,46,59),(0xd89ed,47,47),(0x5659a,47,52),(0x2501c,47,53),(0xa38de,47,54),(0x1c72d,47,55),(0x7bcc6,47,61),(0xc5894,50,50),(0x4bb8c,51,52),(0x345d3,51,53),(60384,51,54),(0xd4f23,52,55),(0xea3ee,52,56),(0x1f15dc,52,58),(0x84689,52,59),(0x14ba5f,52,61),(0xc2fb4,53,59),(0x125134,53,61),(0x42e87,54,55),(0x110e39,55,59),(69036,55,60),(0xace85,55,61),(0x409c6,58,60),(0x16eb6a,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1377,![3,0,-40,4,-16,19,-10,40,11,-30,7,-33,3]),(662,![1,0,1,-17,-13,-1,40,8,2,-6,-8,3,-18]),(55,![5,0,39,-22,-16,7,-4,2,0,-40,3,7,37])]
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
theorem conclusion : AffineWireTree.Solves t4299 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4299

namespace W113Vega13.C08.N4302
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4302.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x29b11,0x1001201111000,[.raw 2 0x1f7d57f 11 0x13502193b012b012a1907]⟩,⟨2,29774,0x1001101211000,[.raw 2 0x1f5dd7f 13 0x13502193b012b012a32231909]⟩,⟨2,16059,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,74055,0x1001010121100,[.raw 2 0x1f7775f 14 0x13d013b0135022308012e022404]⟩,⟨2,0x37cb8,0x200100111100,[.raw 2 0x3fdf55f 8 0x13c020130020c04]⟩,⟨2,0x25796,0x110101020001,[.raw 2 0x35ddffd 23 0x13a01350134012e0224020b013d013b0135022302010a]⟩,⟨2,15502,0x1001010121110,[.raw 2 0x1f77757 23 0x13d013b0135022302010a013a01350134012e0224020b]⟩,⟨2,42000,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,27339,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x2684e,0x110210000111,[.raw 2 0x35f7fd5 11 0x193b012b012a1907013502]⟩,⟨2,21829,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,37649,0x1101021010001,[.raw 2 0x177ddfd 10 0x13d0130012f06012702]⟩,⟨2,25220,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4302.length) := [(4880,0,0),(9227,0,1),(10564,0,2),(10203,0,3),(10650,0,4),(11153,0,5),(11663,0,6),(9899,0,7),(11669,0,8),(10829,0,9),(10548,0,10),(11184,0,11),(9849,0,12),(4727,1,1),(10753,1,2),(10432,1,3),(10643,1,4),(11685,1,5),(11100,1,6),(10124,1,7),(11705,1,8),(10682,1,9),(10467,1,10),(10909,1,11),(10366,1,12),(0x16286b,1,35),(8564,1,43),(0x1a3387,1,46),(45787,1,48),(0xb26d3,1,57),(0x1f595,1,58),(0x17ddb6,1,59),(0x1627c8,1,60),(5638,2,2),(10747,2,3),(10452,2,4),(11083,2,5),(11217,2,6),(11157,2,7),(10861,2,8),(10649,2,9),(9886,2,10),(10320,2,11),(9979,2,12),(5346,3,3),(10623,3,4),(11028,3,5),(10704,3,6),(10568,3,7),(10970,3,8),(10670,3,9),(10651,3,10),(10765,3,11),(0x289490,3,12),(22090,3,43),(0x133dd1,3,47),(0xa73f2,3,51),(0x2a0c78,3,52),(0xb8524,3,55),(0x4a3f1,3,58),(5457,4,4),(10731,4,5),(10443,4,6),(10451,4,7),(10667,4,8),(10679,4,9),(10906,4,10),(10734,4,11),(10999,4,12),(5451,5,5),(10225,5,6),(11250,5,7),(10146,5,8),(10377,5,9),(10307,5,10),(10153,5,11),(10968,5,12),(5752,6,6),(11388,6,7),(10411,6,8),(10744,6,9),(9979,6,10),(10381,6,11),(9642,6,12),(0x950b6,6,34),(0xad18f,6,48),(0x7fa66,6,57),(5526,7,7),(11314,7,8),(10892,7,9),(9889,7,10),(10335,7,11),(9870,7,12),(4983,8,8),(10603,8,9),(10695,8,10),(10423,8,11),(10874,8,12),(5484,9,9),(10699,9,10),(10637,9,11),(10676,9,12),(6001,10,10),(11422,10,11),(11715,10,12),(5613,11,11),(11155,11,12),(6025,12,12),(1934,16,43),(0xe07f4,22,35),(1471,22,43),(92262,22,47),(0x3d8a0,22,59),(51225,25,25),(83840,25,55),(0x2576a,25,57),(0xa5288,25,59),(0x50db3,25,61),(0x50472,29,47),(0x26cab,29,53),(44005,34,35),(0x1f632,34,43),(0x2c766,34,53),(0x8d2c4,34,54),(34451,34,59),(0x859eff,35,36),(0x250e15,35,39),(42926,35,43),(0x1d26d1,35,45),(0x13833b,35,51),(0x208e16,35,55),(0x76f41,35,58),(0x169147,35,60),(0x21fe8,36,43),(0x1073cb,36,54),(0x5b94f2,36,59),(0x17172e,39,59),(37286,43,47),(82364,43,48),(6526,43,50),(0xbd263,45,54),(0x45b91,45,59),(0x2c862,46,47),(0xe4501,46,48),(0x5c9fc,46,52),(0x63d84,47,50),(0x322ab,47,51),(0xfbfb5,47,53),(0x5008d,47,55),(0x32df9,48,54),(0x49e78,48,59),(0x45b91,50,52),(0x64a37,51,53),(0x4b4d6,52,56),(0x1aa72,52,57),(0xa2092,53,54),(31650,53,58),(0x9e205,54,57),(0x11efe8,55,59),(0x371e5,55,61),(39269,57,61),(0x12384b,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(619,![6,3,26,0,-11,7,31,26,3,2,-39,-19,-40]),(647,![8,-5,-9,-7,-5,7,4,3,8,-18,36,-40,-13]),(507,![20,10,9,4,4,25,6,-31,-4,-40,-6,17,-8]),(1631,![28,-14,-13,-9,-9,-40,32,-13,1,11,19,30,-25]),(0x1a774,![4,4,0,1,0,-2,-1,2,-3,0,0,-1,1]),(236,![40,40,3,10,1,-22,-14,20,-30,-3,2,-10,11])]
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
theorem conclusion : AffineWireTree.Solves t4302 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4302

namespace W113Vega13.C08.N4303
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4303
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4303.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x8da704648025f8190,0x1001201111000,[.raw 2 0x1f7d57f 11 0x13502193b012b012a1907]⟩,⟨2,0xf691de9ab24c39c00,0x1001101211000,[.raw 2 0x1f5dd7f 13 0x13502193b012b012a32231909]⟩,⟨2,0x37c4ea0fb4a5328980,0x200100111100,[.raw 2 0x3fdf55f 8 0x13c020130020c04]⟩,⟨2,0x1f95b34e3aed61e70,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x11f9ba7be5f46ec0,0x110101000102,[.raw 2 0x35ddfdf 25 0x13a02053d053b0a370a3505320530012b041904140a010f15]⟩,⟨2,0x112866796f09ff39d0,0x100100211100,[.raw 2 0x37dfd5f 21 0x13c02053d05390531021d0419021602150a0c0f11]⟩,⟨2,0x130138d106d804de20,0x110210000111,[.raw 2 0x35f7fd5 11 0x193b012b012a1907013502]⟩,⟨2,0x175d5b1a737f3030e0,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x13ece302844f1c3a90,0x1001010111012,[.raw 2 0x1f77577 25 0x53d053b0a370a3505320530012b041904140a010f15013a02]⟩,⟨2,0xd4702f19203dcfae0,0x110010200111,[.raw 2 0x35f7fd5 13 0x193b012b012a32231909013502]⟩,⟨2,0x9f88f7ece2a624180,0x110010020111,[.raw 2 0x35f7fd5 31 0x193c4b3b19360f340f2e032b14230620061a101906101a0e040d5a1b013502]⟩,⟨2,0xed6a2488c9958ed0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x130020c04013c02]⟩,⟨2,0xef5e1b67372b3ff88,0x1101001210001,[.raw 2 0x177ddfd 23 0xf3d05390a3705350a33052f012b0219060e0f13012702]⟩,⟨2,0x417a1262fa6a652a8,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xbd65ed2ea98ffb360,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4303.length) := [(0x2697db4d03d848220,1,19),(0x13487045a36be6007b0,3,52),(0x16ccb22ae1cdaf57c00,6,57),(0x11348835f594b760,13,43),(0xf1c63935433f38280,13,61),(0x265f18366111a3e080,14,29),(0x2c1b319a8e9ca2b550,14,45),(0x38b431625693a9e88,16,43),(0x14a3596cac701befa0,16,54),(0xb66c8789b1b4d1b24,16,61),(0x190b13480f20e015b0,17,55),(0x2b905deb534ee9d422,17,61),(0x6680bb3cb4e33d140,19,35),(0x76e366d9910eedb5e0,20,35),(0x1d9197ef5b4747b070,22,25),(0x827ce8af2e6829da0,22,35),(0xb5a1b770e50a853d0,22,54),(0x1573a01c5c92e83d00,22,59),(0x15dbe26a99936e6f98,24,61),(0x283f013fe5e08ff250,25,39),(0x2d6dbdd72974f0a280,25,45),(0x1c4f6a8ffb796d1d18,25,48),(0x16a69b21b2a11a5388,25,56),(0x773fd07e0946e6b18,25,57),(0x1a40ab0392c06c3a98,25,58),(0x65cc965cc363e1e0,25,59),(0x240c9a7ae98d3682f8,25,60),(0x85a0fd85554ca938,26,43),(0x1c3dbbb712a3742fe8,26,61),(0x3d001556761984908,28,43),(0x2ccf59dba08394c690,29,46),(0x184969e005c7d86f8,30,43),(0x31dde99703923dce50,31,59),(0x15c15801938a2bc570,32,55),(0x1cada60fdfe56df0ca,32,61),(0x440e379db32452c4d0,33,45),(0x17f125ee19935caf20,33,55),(0x98c759c31facedd70,33,57),(0x24494920a017c01f0,35,42),(0x57596c8ff33f7f73f0,35,45),(0x279003e6524f538c50,35,51),(0x8a69726c63ce15fa40,35,55),(0x174bb98ef2142a2590,36,58),(0x960cff6284a8c4b044,39,39),(0xcef9154f83da6968,41,43),(0xf739a9ccad0309aa8,42,59),(0x5ba92d0cc3ef4274,43,43),(0x2182eb5c2a2ffca40,43,44),(0x22b0b627f3dfd82c8,43,46),(0x51f4ee399c308c2e0,43,52),(0xa4edfaf3b392fe3a4,43,55),(0xa53bd5686f7af3c38,43,60),(0x60767c374b032575a,43,61),(0x1b164b1ba417ae2484,46,46),(0x3c0cdfe7cd986c130,46,52),(0x25cee5695b474d1800,47,50),(0x5df5863ba5c61ca08,47,51),(0x6eeb3b17dd7b3ef79b,47,61),(0x2b45e03ff5f820b708,49,54),(0x6f125334307643670,49,59),(0x1071b02ed0786677834,50,50),(0x2b602102be77008ea0,50,52),(0x50603886643737ee83,50,61),(0x612ef425277da8ab30,51,55),(0x539f9cc5aee9e6b2a0,51,58),(0x50ff11c8c17a66a628,51,60),(0xa155fa4b54f9660ea0,52,53),(0x8c1bee1228ccd157c0,52,59),(0x105c4d3c0b397767f00,53,53),(0x390f5a6649c9197618,54,57),(0x71669a778ccfe2874f,54,61),(0x752ab1d64ada05ddc0,55,60),(0x2e23a6a6f012f21d8,57,59),(0x258b10289ad8c49f44,58,58),(0x26e344c3634cf1dbe8,58,60),(0xbdfe62d811fd5141c0,59,61),(0x117c2f07241885b641f,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 93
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
theorem conclusion : AffineWireTree.Solves t4303 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4303

namespace W113Vega13.C08.N4304
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4304.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x51e68,0x110210000111,[.raw 2 0x35f7fd5 11 0x193b012b012a1907013502]⟩,⟨2,864,0x110210000101,[.raw 2 0x35f7fdd 40 0x7d3c02f73b02933a0293390293374b3401c833152b062a642704a6243222141404f11b0135020104]⟩,⟨2,0x33104,0x120100111100,[.raw 2 0x37df55f 25 0xf3b14370f360f2f012b0a20081d0616021402102815013c02]⟩,⟨2,22098,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,11294,0x110010200111,[.raw 2 0x35f7fd5 13 0x193b012b012a32231909013502]⟩,⟨2,0x2173f,0x1001010111002,[.raw 2 0x1f7757f 31 0x233c0f3b323728350f34032b0a27322206190617021632035019013a020104]⟩,⟨2,2437,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x367d5,0x120101010001,[.raw 2 0x37dddfd 43 0x2933c048d3a01e13503f43402932f0c2b0128012604a6246e2001dc1d0ac617013c013b0133022302030a]⟩,⟨2,46068,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,12407,0x1012010101110,[.raw 2 0x1df7757 14 0x13c013b0133022302030a012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4304.length) := [(2811,0,0),(5581,0,1),(5743,0,2),(5516,0,3),(5466,0,4),(5521,0,5),(5659,0,6),(5606,0,7),(5573,0,8),(5626,0,9),(5670,0,10),(5916,0,11),(5449,0,12),(2776,1,1),(5543,1,2),(5606,1,3),(5645,1,4),(5639,1,5),(5638,1,6),(5550,1,7),(5597,1,8),(5659,1,9),(5534,1,10),(5567,1,11),(5622,1,12),(0x206a3e,1,14),(0xb05f9,1,19),(11062,1,25),(0x1a91c,1,43),(0x14db25,1,45),(0x148f71,1,46),(88676,1,48),(0x295e88,1,52),(2778,2,2),(5415,2,3),(5669,2,4),(5490,2,5),(5678,2,6),(5561,2,7),(5500,2,8),(5693,2,9),(5499,2,10),(5705,2,11),(5476,2,12),(2993,3,3),(5856,3,4),(5789,3,5),(5317,3,6),(5592,3,7),(5809,3,8),(5294,3,9),(5594,3,10),(4988,3,11),(5939,3,12),(0x119eb8,3,47),(0x2d948e,3,52),(2765,4,4),(5683,4,5),(5475,4,6),(5592,4,7),(5803,4,8),(5404,4,9),(5750,4,10),(5496,4,11),(5735,4,12),(2879,5,5),(5466,5,6),(5611,5,7),(5687,5,8),(5487,5,9),(5644,5,10),(5249,5,11),(5842,5,12),(2904,6,6),(5621,6,7),(5436,6,8),(5863,6,9),(5579,6,10),(5967,6,11),(5388,6,12),(0xc17b9,6,58),(2795,7,7),(5589,7,8),(5616,7,9),(5556,7,10),(5586,7,11),(5621,7,12),(2842,8,8),(5429,8,9),(5604,8,10),(5231,8,11),(5772,8,12),(2945,9,9),(5570,9,10),(6028,9,11),(5385,9,12),(2759,10,10),(5468,10,11),(5649,10,12),(3157,11,11),(5087,11,12),(2968,12,12),(0xa52d4,12,55),(0x82690,14,34),(0x6393c,14,58),(57088,15,59),(4028,16,43),(0x2e3d2,16,55),(51193,18,55),(0xf50e1,19,35),(20850,19,43),(0x38c9f,19,59),(0x1bf6a,21,59),(0x1b5a9,22,55),(0x5e8e8,23,35),(0x47eac,24,35),(5001,25,43),(0x8ef99,25,58),(0xf2147,26,35),(0x42c55,26,59),(54948,27,59),(2205,28,55),(0x3cd21,29,55),(77777,30,35),(13057,31,43),(0x3e91d,31,59),(0x9d183,33,59),(92324,34,43),(71986,34,54),(0x200b7a,34,60),(0x195d40,35,36),(0x3c05f7,35,39),(10815,35,42),(0x19da8,35,43),(0x199437,35,55),(1310,35,58),(85209,36,43),(0x3181b,36,46),(0x14cc7d,36,59),(0x1a692,39,54),(0x12ad33,39,59),(0x61d1a,39,60),(0x252d9,42,59),(65472,43,48),(11631,43,50),(81916,43,52),(66633,43,58),(62340,43,59),(0xc143e,44,54),(0x72d8a,45,46),(0xd9e02,45,51),(0xbbccd,45,54),(0x150e7e,46,47),(0x14bf3e,46,58),(0xc2ed5,47,47),(0x13fbde,47,51),(0xad621,47,54),(0x3752e,47,55),(0x19399c,47,56),(0x3eb18,49,59),(77751,52,55),(0x572c4,54,54),(0x45283,54,55),(0x1650b7,54,58),(0x1d0380,55,58),(0x89c11,55,60),(0x2918ed,58,60),(0xe6381,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(84,![11,0,8,-29,-12,-16,19,-1,-16,21,-4,40,-25]),(13690,![0,0,0,1,1,1,2,-2,1,-4,-2,4,2]),(0x262a4,![1,0,0,-2,-2,0,0,4,0,-2,-1,-3,2]),(0x1d766,![3,0,-2,0,-3,-4,3,3,-4,2,1,4,-1])]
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
theorem conclusion : AffineWireTree.Solves t4304 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4304

namespace W113Vega13.C08.N4306
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4306
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4306.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x8ccbc300bd6bdf49966f4,0x1001200111000,[.raw 2 0x1f7f57f 27 0x13b020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x19e641dae913447890da14,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13b020130020204]⟩,⟨2,0x1a5ba64bd41f073315348,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0xd16a3f72423fa53071cec,0x1001010121010,[.raw 2 0x1f77777 32 0x13a0201963802ac3602ac2d192b072a0d2604d824018221782001f00e08b315]⟩,⟨2,0x1569626fb3081522b97984,0x1001010110002,[.raw 2 0x1f775ff 28 0x643b323964374b3419333231082b032a461914140293150138020104]⟩,⟨2,0x1814ecc0cfab828daec1c,0x1001210110010,[.raw 2 0x1f775f7 12 0x13a01330130022408013802]⟩,⟨2,0x7791c56e94422a32d50a0,0x1001100211000,[.raw 2 0x1f5fd7f 31 0x13b021937312b182a08cc23142003ea1e0a1914160a1301f00e0a0d09b017]⟩,⟨2,0x9916b1a3796c32ff57a4,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xb0ad04da783228f7db44,0x1101001210001,[.raw 2 0x177ddfd 32 0x1af3b1939193301c82f01af2d082b032a04d8230a130a12780e03a917012702]⟩,⟨2,0x33014521cdff9e9d5f380,0x110011020111,[.raw 2 0x35f5fd5 12 0x13402060202020108013b02]⟩,⟨2,0x27e86ccd54bebb8df1f58,0x110011200111,[.raw 2 0x35f5fd5 31 0x1937312b182a08cc23142003ea1e0a1914160a1301f00e0a0d09b017013b02]⟩,⟨2,0x3cbe32825352e61372bec,0x20100111100,[.raw 2 0x3fdf55f 10 0x1360203040130020c04]⟩,⟨2,0x1934c1e4e29e4afef6950,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x1a5ba64bd41f073315348,0x110201001111,[.raw 2 0x35fdf55 14 0x138020104013a01390133022408]⟩,⟨2,0x15006cf9b3654aaadcb84,0x110101001102,[.raw 2 0x35ddf5f 11 0x13802193a012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4306.length) := [(0x1ba4958c00962e89a04918,12,22),(0x2c287321d61fad6402f850,12,32),(0x2d5f1507d3cbefafa4,12,38),(0x1168b33f7c6e93dfdbafe0,13,59),(0x1f0fc96b7b7d7500ddb888,14,14),(0xb5d3d68fd9c9b45946400,14,32),(0x107dd661924690c628c990,14,33),(0x2b6bf3f561af01631b9518,14,35),(0x20d899d9b9ca755bbbd4c,14,43),(0x2e5f21835638cc8ace4d30,14,46),(0x5824c0cd0fc6b75772818,14,55),(0x2ffe0656a41df19f020c,16,43),(0x1a09462adce1056b753b0,16,53),(0x631ce094612e242347088,16,55),(0x2f967e7fc2db45ab0112e4,16,58),(0x33dd4f336c4ba3af74,17,43),(0x386dad4a971531de4c34c,17,47),(0x3f3d25d3f228044acfd58,19,45),(0x15261d11dbc7f16c308c0,20,25),(0x44d9ad6bdfbf32dd05b18,22,25),(0x118f17ca5b9e5192df948,22,43),(0x189de3074befa2647d70e8,22,47),(0x16c4ce33a6529ef6402ac0,22,58),(0x4255aaf1208d1244d72f20,23,36),(0x1a5a36c981a3a301f97e58,24,35),(0x4923bd6bbedbd5464fde8,25,25),(0xab42f51f685c71c13fd8,25,42),(0x372f7c581291a1554b032c,25,48),(0xe0d2ac50a4ad4b49f2b4c,25,55),(0xaac770ffd036db4e97694,25,58),(0x13d8c0ae2db9958408044c,25,59),(0x14233c7767ed51ceb43b28,26,54),(0x393c23852cc6997a97d84c,27,54),(0xc71f00dcfe456e793c4c0,28,36),(0x8c7ee2759208811af8e50,28,47),(0x1d56d06cfabd8fd40e1be,28,54),(0x4647585ab284b70cf1758,29,45),(0x41e51fbd924d91ffb5034,29,46),(0x1bf35848f318f9360d3bc6,29,54),(0x25ebf21dabe3c23c483c30,31,36),(0x19f979f22280be1b7f6f9c,31,52),(0x928eea03418a55482a800,31,57),(0x58cd9536a100723067ec,32,43),(0x390a7926d3014eb9cbbc8,32,50),(0xf427fd9b8c35ae3c7a906,32,54),(0x1b17f27719e71401b7bec,33,43),(0x39f58ef5f76fd121668e48,33,47),(0x7ca2bb42bb92c468834ee,33,54),(0x2bc45b5899c996dbb9018,33,59),(0x18d91d5b24032246009868,35,38),(0x56d8629bfc271edda691c,35,41),(0x4ec8a0d0ba6e2e031b610,35,42),(0x1799434c555d4ab8dccbd4,35,43),(0x8a540f0c41d2cc0158440,35,51),(0x1024b2f5fdb9401912d570,36,57),(0x3721201a67b2b7ad2ece,38,47),(0x5fb446644eb5bb718aa8,38,50),(0x7a2a27eb74cabcc4500,38,56),(0xb70221c20524c784d3816,38,59),(0x2ca83aa66606d9e943ae,42,45),(0x3fa1d132086608c48a203,42,54),(0x5250fa6c432ca2b38e11e,42,55),(0x39b7713e9a68a5d6dc922,42,57),(0x5553485a6e2403aa192c2,42,58),(0x10f7ebbdace78a054ed2e,43,46),(0x52cd95bc004adfb1762c,43,50),(0x4f5afc446c9a13e1dc0f,43,54),(0xf1e9bd18f3471ada2a44,43,55),(0xd60614d7cb11fb1b8a1f8,43,59),(0x337879522343f884e76d7c,45,45),(0xf838343b2b4ec0e8e5d1c,47,53),(0x14da53656af4ee81d9813c,47,59),(0x5203cc42a72b161348e42c,49,56),(0x4dc1b31f97ed858a20ec8,50,53),(0x29b806c45fb6dea0c7e4d4,52,56),(0xa4bccf59edc1ecff44882,52,57),(0x687623ac04b389952a08c,53,59)]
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
theorem conclusion : AffineWireTree.Solves t4306 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4306

namespace W113Vega13.C08.N4308
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4308
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4308.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x10343d3a65fcb8ba7f96a94,0x2101001010011,[.raw 2 0x377ddf5 6 0x13c02013102]⟩,⟨2,0xb0b0074602c7c8fa286b8,0x1102001010011,[.raw 2 0x17fddf5 14 0x13c02013a01390138013301270a]⟩,⟨2,0xfc8fbc332608ec61854c94,0x1101001010021,[.raw 2 0x177ddfd 6 0x13c02012702]⟩,⟨2,0x12d888ce79f65db05e3b1a4,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013b02]⟩,⟨2,0x17692deb3854becf0168b7c,0x110101020001,[.raw 2 0x35ddffd 23 0x13c01390138013601350134012e04240311013a020204]⟩,⟨2,0x111903e8fd173d7a118264c,0x1101001010012,[.raw 2 0x177ddf7 38 0x13c0201e13901e13801af3701963532334b31132b042a03c22702ac2432221419321603db1b]⟩,⟨2,0x13290c3b609661aed42c178,0x1200100111100,[.raw 2 0x1fdf55f 16 0x13c013a01380137013602240c013002]⟩,⟨2,0x3e8941acb06eb76cba588,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0xa6e3aec987c66c0e881be0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13b02013502]⟩,⟨2,0x155735aae3af96b4e642bf0,0x1001010110012,[.raw 2 0x1f775f7 11 0x193a012b012a1907013802]⟩,⟨2,0x98c419c459ee6571cebb70,0x110010200111,[.raw 2 0x35f7fd5 8 0x13b022204013502]⟩,⟨2,0x302950a716adbc53a475c,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,0x5b5e1fb709e4d51846dd24,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩,⟨2,0xc955f9f193e97b314dede4,0x110101001201,[.raw 2 0x35ddf7d 10 0x13802013b013a013306]⟩,⟨2,0x147f89c3a95af227860c8c,0x110101001102,[.raw 2 0x35ddf5f 11 0x13802193a012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4308.length) := [(0x3a8cd010722f8bd40605c8,3,40),(0x25e8c8babc5f16ec1c00e84,13,57),(0x1cbf3a7d8c01bf317599c0,14,22),(0x115bfe8dfb36678ff0aec6,14,43),(0x174086266981980cdbc9904,14,54),(0x29fc8a9f0e7bc51ead20a60,15,35),(0x35eec8efa35c06389361108,16,47),(0x170477e51f6fdd3873f9d68,17,35),(0x107210f0513b72c98a9340,17,55),(0x1c512dcba4b91da944fabc0,18,58),(0x2aa297c223cff0b0edf8fa8,19,35),(0x130fb4e30c65ef17fa55b58,20,54),(0x1e72d6e9c496ad0a7739068,21,57),(0x53d60d6f15795783cd3c98,22,43),(0x62223a071bfa3e547dceb6c,22,49),(0x307fb8f45fce2f2577bfa5c,22,60),(0xe985eca0c45e9db2f79570,23,54),(0x5b6d98f2e2c9930c674b84,24,54),(0xe113f73910e95505379054,24,55),(0x3235f3dbaa711143da9858,25,29),(0x2779b71a8d08926124893bc,25,45),(0x23978b6e42cf53ecb982170,25,48),(0x2f8eb3f069a053183f13c74,25,55),(0x19a2ac2343ccbba8b5c3810,25,58),(0x12e8ad84212962c7800948,26,55),(0x1f1b8e25bd741d6e6e47cd8,29,36),(0x676945d3de940283f24bd4,29,47),(0x33b2a842fb6acc01b04134c,29,56),(0x3654f36bc2eebcb1c2c65e4,29,57),(0xdd5075d646ac26f9872c0,29,59),(0xdc9d82263d4546517d3894,30,45),(0x56d715c1c2fcc417b45d98,31,35),(0x4635558431466ef34928ed8,31,39),(0x1056967f3ae948fc3736214,31,56),(0x3f9a6c1fe3637197cbbe68c,31,57),(0x16af14cb8a3cccf3c036554,31,59),(0x372e954ded8cc5e51462e,32,43),(0x213fc743966f7f3cff82e74,32,45),(0x2aadec9eba052712d27da08,32,55),(0x27db18d456216ab571578d4,32,56),(0x3031b7de003eb4d1265cac,32,60),(0x7e48d338ea69de787b5704,33,56),(0x18a31a19d765a679eca81a4,33,57),(0x394e5e8e8a922ec53a0a3d8,33,60),(0x20a788d0b4efda65c366d68,34,47),(0x89fe4c2373f60e424b0c0,35,38),(0x42b2e3c2803aa3ecbb5198,35,42),(0x5a9bdc396fe40121415d,38,43),(0x3a518b564d56e7c4e51dc6,38,54),(0x4e822fd88eb7a1090f7854,38,56),(0x1dfd71048c81e235d367eb4,39,59),(0x3591904e33e314a9ec7f78,40,53),(0x19cb66fbda61e57d6e4c36,40,54),(0x58f58bb820afa927e5c102,40,58),(0x82b443fc7945bd62766744,41,54),(0x6c1d2e4f9beec47c84f35a,41,56),(0xe79f69ab0138322cedec0,42,54),(0x9285d500104c3b30be8f60,42,58),(0x247a50d1a027a72c2aa6e6,42,59),(0xf015eacfe1a528c1dedf41,43,47),(0x7c94471de330b0ab0bb6a8,43,52),(0x8ed0df567aedfe2acff347,43,53),(0x6fe3d5550a7adea7c79299,43,54),(0x35deef16dff4fc4e1641d7,43,55),(0x4218863162010526daceab,43,56),(0x644d21d633c2db4723bb95,43,57),(0x52c4f6959a4aee8eb03087,43,60),(0xb9941fb356e82c25441dce,44,47),(0xf2332ec4c4312bb4adf4cc6,45,59),(0x1944fa2dae6cfe081eefb44,47,47),(0x28d562a9c90a2f34d7c864a,47,52),(0x41a9141ab7cdc860d376638,50,50),(0x1394fd92283039ec3937ee8,51,53),(0xb16c1af14a048625a2008b8,53,53),(0x4d73911937f3f88ee430d6,53,55),(0x128cacd338c44fb02485f30,53,57),(0x15571b38e55c89696a53c64,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4308 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4308

namespace W113Vega13.C08.N4309
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4309
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4309.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xf6ea040,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013b02]⟩,⟨2,0x4e11c2f,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013c02]⟩,⟨2,0x716f2df,0x110101021001,[.raw 2 0x35ddf7d 21 0x13a023801350134012e0224020d013b013a013306]⟩,⟨2,0x6d6dccc,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13a0138013306013002]⟩,⟨2,0x13626e4,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013c02]⟩,⟨2,0x54cb9d8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13b02013502]⟩,⟨2,0x3a175cf,0x1001010121010,[.raw 2 0x1f77777 32 0x13a0201963802ac3602ac2d192b072a0d2604d824018221782001f00e08b315]⟩,⟨2,0x1761da9,0x1101021010011,[.raw 2 0x177ddf5 29 0x323b01913a322f5f2d022b5a24021f021802133a0e020d019617013c02]⟩,⟨2,0x414c7f2,0x1001010110012,[.raw 2 0x1f775f7 11 0x193a012b012a1907013802]⟩,⟨2,0x2dee0f2,0x110010200111,[.raw 2 0x35f7fd5 8 0x13b022204013502]⟩,⟨2,0x2afb5d3,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,0x41f6afa,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4309.length) := [(0xa23ac,0,0),(0x144402,0,1),(0x144715,0,2),(0x144a59,0,3),(0x144947,0,4),(0x144883,0,5),(0x1449dc,0,6),(0x14489e,0,7),(0x14483d,0,8),(0x1449bb,0,9),(0x1446ec,0,10),(0x1448d5,0,11),(0x144775,0,12),(0xa24c6,1,1),(0x144677,1,2),(0x1448ff,1,3),(0x1445cb,1,4),(0x144a24,1,5),(0x144a54,1,6),(0x144996,1,7),(0x144a4e,1,8),(0x144933,1,9),(0x144914,1,10),(0x1448fd,1,11),(0x14482b,1,12),(0x1578ba49,1,52),(0x2ce034f2,1,55),(0x293d5d0e,1,57),(0xa22a7,2,2),(0x1448da,2,3),(0x1449d4,2,4),(0x1449d1,2,5),(0x1449f9,2,6),(0x1445a3,2,7),(0x1449d9,2,8),(0x144954,2,9),(0x1446ed,2,10),(0x1449fe,2,11),(0x144a7e,2,12),(0xa1f3d,3,3),(0x144c7a,3,4),(0x144553,3,5),(0x144a6d,3,6),(0x14490b,3,7),(0x144567,3,8),(0x1449da,3,9),(0x144685,3,10),(0x14494a,3,11),(0x1b4256ee,3,12),(0xfbacb5f0,3,47),(0x601f0b9e,3,51),(0xa240a,4,4),(0x14476e,4,5),(0x1446b9,4,6),(0x144909,4,7),(0x14470c,4,8),(0x1446fe,4,9),(0x144963,4,10),(0x1447bc,4,11),(0x144930,4,12),(0xa23bf,5,5),(0x144831,5,6),(0x144a41,5,7),(0x14479b,5,8),(0x14487a,5,9),(0x144862,5,10),(0x1447d9,5,11),(0x14462c,5,12),(0xa22ab,6,6),(0x1449d4,6,7),(0x144845,6,8),(0x1446bd,6,9),(0x144984,6,10),(0x14463d,6,11),(0x144831,6,12),(0xa2233,7,7),(0x144a8b,7,8),(0x14483d,7,9),(0x144812,7,10),(0x14490f,7,11),(0x1448ef,7,12),(0xa23ce,8,8),(0x1448b2,8,9),(0x144860,8,10),(0x1447f1,8,11),(0x144674,8,12),(0xa241a,9,9),(0x14489b,9,10),(0x1446fc,9,11),(0x144944,9,12),(0xa2455,10,10),(0x144905,10,11),(0x144875,10,12),(0xa23fb,11,11),(0x144a14,11,12),(0xa254c,12,12),(0x5f53b199,12,35),(0x80edaf3,12,43),(0x6a568529,12,55),(0xea19f63f,12,58),(0x1614a545,18,35),(0x2b2f7689,20,35),(0x951330,20,54),(0x68dfcce,22,47),(0x4e20985,22,54),(0x8765026,22,58),(0x2c99307,23,35),(0x60ea3a1,25,55),(0x17075d2,25,58),(0x7c923d,29,43),(0x2eab64f,29,59),(0x118823e8,31,54),(0x39113a,32,34),(0x2b4c60f1,34,47),(0x20b132d9,34,58),(0x7e6be74b,35,36),(0x4064eb5,35,43),(0x617a9d85,35,45),(0xb0ea9b7a,35,51),(0x2bb1372f,35,52),(0xf93ae1b,35,53),(0x1cf96f37,35,55),(0x9e4fe0ca,35,57),(0x986c4783,35,58),(0x798404d4,36,54),(0x3716ad06,36,58),(0xbbd9a1,37,43),(0x11c0cbf0,39,54),(0x28ba2,40,43),(0x60c01,41,43),(0x2909e90,43,46),(0x3457bd,43,47),(0x1f3734b,43,51),(0xaa4552,43,52),(0x22e0927,43,53),(0x95a731,43,55),(0x635677,43,58),(0xab57f65,45,52),(0x336b2e96,45,54),(0x192b842a,46,52),(0xadc1a82,46,57),(0x1c9dd6dc,47,51),(0x18c8cddc,47,53),(0x3062386,47,55),(0x20b14cdf,47,56),(0x8698d18,47,60),(0x12d06e5f,49,58),(0x515ca2b,50,58),(0x37730840,51,53),(0x1425c65,51,58),(0xd337d,52,53),(0x393ec65e,52,56),(0x9eb6d5f,53,54),(0x3fe93557,54,55),(0x2f23399f,54,56),(0xa85e45c,54,58),(0x10eb753e,54,60),(0x806e8b5,55,59),(0x161b4c09,57,59),(0x19bd2dd,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x63a0e17,![0,2,0,-2,0,1,0,2,1,-1,-4,1,-3]),(0x87db0,![16,-16,-15,40,-20,12,-6,25,12,-31,3,-29,-7]),(0x47ca573,![0,1,3,4,1,1,-1,-4,1,-2,-2,3,2]),(0x698b9,![14,7,-4,40,-2,10,-14,-31,10,-15,12,-2,29]),(0xe9547,![1,1,12,18,-7,3,-24,34,3,-40,-7,-3,-18]),(0x8b9a7,![12,-31,40,1,-11,-6,-17,2,-6,18,-28,7,24]),(0x5c043,![3,3,-9,-8,-11,9,9,17,9,10,-13,-16,-40]),(0x33a107,![5,21,18,-40,-3,-10,16,-11,-10,10,6,10,-2]),(0x1ecccd,![17,12,40,7,-18,-15,-34,30,-15,-17,9,-16,-5])]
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
theorem conclusion : AffineWireTree.Solves t4309 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4309

namespace W113Vega13.C08.N4314
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4314
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4314.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x9a3e76750e5e1085297496,0x1210010001111,[.raw 2 0x1df7f55 10 0x13202013b0133013006]⟩,⟨2,0xcf01ee48ce1562f27baa598,0x200101111000,[.raw 2 0x3fdd57f 10 0x13b0201330132013006]⟩,⟨2,0x60596ae05f7f901bd08452,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x3eec70da856c50efd208f4a,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x8baecc03857e1f7d7ed327e,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x7199136c20bd54ea536e8ac,0x100101211000,[.raw 2 0x37ddd7f 24 0x13b023238029336022b162a5a1a01f016140e5a0d06eb11]⟩,⟨2,0x6e5ebd375a085d3143613d2,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x5bbd788633a0646d510866,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0xa356744d9306b944c7ba674,0x100101121000,[.raw 2 0x37dd77f 30 0x13b022d3928380537233605340533062b20210e182e14400e0c0d019b19]⟩,⟨2,0x5a00e652a03764f6aae004e,0x1011010200111,[.raw 2 0x1d77fd5 24 0x3238029336022b162a5a1a01f016140e5a0d06eb11013b02]⟩,⟨2,0xe75d7764769f5d7355f84a,0x1002100110100,[.raw 2 0x1fdf5df 8 0x133020130020304]⟩,⟨2,0x59c52108d5302647448cd66,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x51c762b4360da06bb1fb51e,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13b0133013206013002]⟩,⟨2,0x7faa150d783e9d8867ec262,0x110101020011,[.raw 2 0x35ddff5 23 0x53b0a3705340221021d02130210020e14110139020204]⟩,⟨2,0x1cb726d28eadcaa7bff0b96,0x101001210011,[.raw 2 0x377ddf5 10 0x12d0223020106013102]⟩,⟨2,0xa2e1eac051d6454b3da89a,0x1001010121100,[.raw 2 0x1f7775f 23 0x139020204053b0a3705340221021d02130210020e1411]⟩,⟨2,0x7ccc979cee525e99e49ae5c,0x110010020111,[.raw 2 0x35f7fd5 10 0x1340202020106013502]⟩,⟨2,0x2d8918118fce45a0d6082,0x1001200110100,[.raw 2 0x1f7f5df 10 0x1330201300224020306]⟩,⟨2,0x14158f7036ed498701d6a2c6,0x1001020111000,[.raw 2 0x1f7f57f 27 0x139021938082b022a012602de240a21141f461e461b460e039015]⟩,⟨2,0x2ccaaba466891bdeb3df3e2,0x1001010121000,[.raw 2 0x1f7777f 21 0x1390219381936192f012b012a1e210a1b0a0e4b11]⟩,⟨2,0xb2a3f6f6c96350f3029efe,0x110121000111,[.raw 2 0x35ddfd5 27 0x1938082b022a012602de240a21141f461e461b460e039015013902]⟩,⟨2,0x3f4eacb2b2bd79d7f0ee990,0x101101020001,[.raw 2 0x375dffd 19 0x12d02013a013901380236023201270406020f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4314.length) := [(0x17e5c7d453740fbbd67fc76,3,41),(0x1f4740613c6d031e763192c,3,42),(0x1207e8728c0dde95ce591f54,13,58),(0x1413e8b04134614c991b9540,14,14),(0x277889fcfe181bd0f2a1484,14,23),(0x24cf64bc37583673dd58ee0,14,31),(0x4aa20c09b0ef080bc2f1ae,14,43),(0x758f720081a9f8d02d1246e,14,55),(0x481bcd26f11ef8e03f62a0e,15,47),(0xb33055572e06e26aec89c8e,15,57),(0x1321336c5be376556d35bcf8,16,22),(0x880e164431ae8aa74496ea0,16,32),(0x12c0a43bf965af4163a01c00,16,33),(0x28487cb9fa4bcd83492321c,16,39),(0x1dc8fff9594b3d52d3c40c92,16,47),(0xea0e4b9b2402c083a80d398,16,50),(0xfd44099a0926f97e4003322,16,55),(0x8f36777c1fd1f3941fb8482,16,59),(0xd55225ff6389ae37154821c,17,45),(0x12105d49611fdd2652c0ccd2,17,47),(0x804b17fa01438645b1dbec6,17,51),(0xd0bc253d7828532a402d16a,17,53),(0xed3b8aeb7a2973b8127702a,17,58),(0x1462e996bf90047f8cb11dc,18,43),(0x78f70fb5694b590ff932bf8,20,21),(0x101dbf6f52760034c4b6788,20,25),(0xda1ff1f2dcd8cd3c56902dc,20,35),(0x4bd194aed2287655a8f0260,21,29),(0xbbe1da231ebbd25509eac80,21,45),(0x537f127b1ff97409c7690fa,21,51),(0x319bd30add27b67129c5444,22,22),(0x36467ce8773774c3bb4cf54,22,43),(0x506be084d0833d15f487f70,22,55),(0x1a4ca19725cb730465657abc,22,56),(0x2173e7a888cd5a8d0937c46,23,51),(0x23bd113379bceb741d75e3a,23,52),(0xc021aba44e49eb85fefba1a,25,45),(0x30458ad63116fe921241f20,25,52),(0x18258ccb61e5645a33fdf2e,26,51),(0x5da30d110bcc45f54d0707e,26,56),(0x206d4f786cb9adc3bb2a7d0,27,45),(0x5a9ad547f398b93d6abb6a2,28,55),(0x1cd4359e4c94e84217f4465a,29,46),(0xc9458cf875d371b8ef61c22,29,48),(0x498c6fdc60ecc51610596a,31,42),(0x182e6e8b7b489c9b679ceaa2,31,52),(0x6ff2d0fc53bc704ce9de6c,32,36),(0x1ffd1e46dc64e73b6da72b2,32,43),(0x19bb551ffdb4d7477fb2404,32,55),(0xd4cfdb5175518d703e5800,32,59),(0xe5a050bd93a2bc2e5eb3a6,33,58),(0x7debb3cab5e0cb4ed4c93c,36,38),(0x229220770619059e57556,38,43),(0x13be64975d67c0e0092ee59,38,51),(0xbc2054000948093402345a,38,57),(0x1b0ab35c14741afe5b6342,40,43),(0x38a03da23e0a336b8143000,41,57),(0xa2858a1e056210bc8b0371,41,59),(0x2a7e866966f3e0482f802f,42,48),(0x3b0cd99f13858b36febd00f,42,55),(0x365d12f4ecc590ffbe6ffa3,43,46),(0x17ca639ce7e757b4b0a6fae,43,51),(0x21858b4a83ea3ad882c446b,43,53),(0x43cee81343b243fadd45964,43,57),(0x5483642ed5c00253939c2c2,43,58),(0x57546bfa8d57dfee0215316,45,45),(0x25cdc7cab30ab11265acb61c,46,55),(0x1e6d9210c1d620b4e70df1d2,50,50),(0xe4cc3ff6b575b3cc7dac998,52,55),(0xf5879fb4d4b732b8cc54568,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4314 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4314

namespace W113Vega13.C08.N4315
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4315
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4315.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x65f7c44dcb7e7403787d6,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013b02]⟩,⟨2,0x302d7183f32f809a644ac,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x22942c2571ce26d2b7e8,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x3b48d216a69e8742d680,0x120101111000,[.raw 2 0x37dd57f 12 0x1360130012f020308013b02]⟩,⟨2,0x36a35cd3fb35b2882d5de,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1582cc0a19d8bc3e8aae2,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x420b2d1ea0c0969abdbc0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13b02012c02]⟩,⟨2,0x9cd651448896f2157aa0,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0x1e68ca31f5840890f35bc,0x1101001021011,[.raw 2 0x177df75 30 0x13a024b3803c23601af34032a64270726641f0a1b501946180a0f04a617]⟩,⟨2,0x67c377199001c9d5d858,0x110101020011,[.raw 2 0x35ddff5 25 0x5370534052f14240a230221061d020e0a0119130139020204]⟩,⟨2,0x7b7963396e84d4d4757a,0x1100201111000,[.raw 2 0x17fd57f 10 0x12f02013b012d012706]⟩,⟨2,0x7989e1d992d258a8a364,0x1100101211000,[.raw 2 0x17ddd7f 12 0x12f02013b012d0127022308]⟩,⟨2,0x220f540ad8be7ff228584,0x110010020111,[.raw 2 0x35f7fd5 10 0x1340202020106013502]⟩,⟨2,0x3b9810769904b6aa8740c,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x6660dd9949e11740cda1c,0x1001020111000,[.raw 2 0x1f7f57f 27 0x139021938082b022a012602de240a21141f461e461b460e039015]⟩,⟨2,0x2861a5da8977e56d32420,0x1001010121000,[.raw 2 0x1f7777f 21 0x1390219381936192f012b012a1e210a1b0a0e4b11]⟩,⟨2,0xe8c3e4c89273c6d38c,0x1001101121000,[.raw 2 0x1f5d77f 10 0x1350201340202020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4315.length) := [(0x1e2c28f6274de97ab88228,3,16),(0xfec4eb350b51d81056b38,3,52),(0x141fb94e14f0f12f786e6c,3,56),(0x1f6383d4183e6c975dd60,14,14),(0xd117230196a72b1072ac0,14,35),(0x7446957d5c4f35fee698,16,31),(0xe4ee520f628cd1e331400,16,36),(0x4ad642765a37060ca4380,16,39),(0x2908fa059b3f3d4ed65c,16,43),(0xa8170a21712a295d72710,16,47),(0x1276e434a7b3c24967a94,16,55),(0x45f0da9557ff6a72103e4,16,58),(0x3c64fcdc9b7bac21da9bc,17,47),(0x11dcad634b7570331afdc,17,56),(0x5f2d1ba0b45381fb2ceac,17,58),(0x45ba47b0f0d5081ee8c0,18,43),(0x4d5920a1942ac4fc43010,18,45),(0xd9902359d302a5874774,18,47),(0x383db598c238e2df785c4,20,55),(0x9d261d5981e57d61c1afe,20,56),(0x1487277fac44fc359c8c8,20,57),(0x11d3fdbf7ea789e0e3818,22,43),(0x2a3e9648c4ced952f0c38,22,56),(0x70e102c5f35e7281d2888,24,35),(0xcee8db5e42ba03fb3ade8,24,54),(0x15c68fa239ee0e0fe1598,24,57),(0x12805868fb65864631728,25,35),(0xdf0722c5035df2e3f7a70,25,45),(0xbd7f41a58237afcd5c084,25,57),(0x2ee3b5f1eef8ab1dfad60,28,55),(0x1b8246831d0d197c4e9cc0,29,35),(0x9c604a11e81022508dcc,29,43),(0x60104a0f82d06c9f8ae98,29,55),(0x1aed7354f1aaf5edc1e76,30,56),(0x6be0075db9353e7b27520,30,57),(0x9754ea82b2b743ab914a8,31,45),(0x14facec26ad2f6710ec018,31,47),(0x1440c1e08fc313b0ca3d8,31,52),(0xcf1e41c62d299170c870,32,36),(0x3bf10e36ba868d20aca8,32,43),(0x2e3f980a4426e2a2524b8,32,52),(0x1a1dd14d31880993e6b70,32,56),(0x67bc6e3c9a1c8dc371fa8,33,54),(0x30c3f11cf5e967dffcca0,33,58),(0x1f4e108f33d71da909234,35,41),(0xe3a4c9753c635af5834c,35,42),(0x13bccddf7a9f0b04973be0,35,45),(0x46da82ce5de37c1c76efd4,36,44),(0x160b2881734d0b6b12b95,40,57),(0x6b2631227b7fd5133f7,41,57),(0xc27419c95260e1e5d81a,42,55),(0x379aba01b444f83e2c09d,43,47),(0xbb6c234a1afedd0deb8e,43,50),(0x3401b47b91088162a7de,43,53),(0x5a4b9469da83042b7cb6,43,54),(0x1cd1a2408e651ac6672f5,43,57),(0x126375a3a913f08c1e717,43,58),(0x23ff322e29db58aea0052,43,59),(0xe9ad9eaabc0e1784b3e15,44,47),(0x47a4c29d60c7dbd8d66ea,44,55),(0x2d9a13d1910862bb3a53fe,45,45),(0x15948130409cd35a433959,45,47),(0x22b6bd2e891fbae4ebc4f6,45,48),(0x975ae248e52f91407cf34,45,53),(0x5687a736af1d8b819bf29,47,47),(0x12d72726fb11de116124a0,47,58),(0x1527debc2c88b13f9a8d96,48,55),(0x1fbca3cf6f06f97d6406e,50,50),(0x939b3fd01e9626de0fb56,50,54),(0x287e146579a349f7c557dc,51,53),(0xe6c96b4343a6c3a1f204,52,52),(0x177e5f15dd64c2fe546e2,54,54),(0x133f1d182c65bd8b4f41a3,56,58),(0x6a7416c8812031a3352c1,58,58),(0x16e4ef496ab16129ba4066,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4315 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4315

namespace W113Vega13.C08.N4317
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4317
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4317.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xbd15b7c,0x1001201111000,[.raw 2 0x1f7d57f 12 0x13502013a0132012d020108]⟩,⟨2,0x116f1c0,0x110210000111,[.raw 2 0x35f7fd5 12 0x13a0132012d020108013502]⟩,⟨2,0x19738ce,0x1101001210011,[.raw 2 0x177ddf5 14 0x12d0223020c020108013a020304]⟩,⟨2,0x68b35e8,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x8198a1f,0x110101021001,[.raw 2 0x35ddf7d 12 0x13b01350134060138020204]⟩,⟨2,0x3c3da9,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x62ecc0e,0x1110020001111,[.raw 2 0x15fff55 17 0x13202013a01390138022d01270406020d]⟩,⟨2,0x3cdf3a3,0x1101021010011,[.raw 2 0x177ddf5 25 0x5390a380532052f0a2d0221021f0219040e0f13013a020304]⟩,⟨2,0x5d38579,0x1001010121100,[.raw 2 0x1f7775f 31 0x1390202040a3b1437053614340f2f0a240221021e081d0413040e1e013c19]⟩,⟨2,0xfe15fb,0x110010200111,[.raw 2 0x35f7fd5 14 0x13a0132012d022302010a013502]⟩,⟨2,0x59e6197,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x6dc81e9,0x1001020111000,[.raw 2 0x1f7f57f 27 0x139021938082b022a012602de240a21141f461e461b460e039015]⟩,⟨2,0xf107a3,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4317.length) := [(0x51101,0,0),(0xa2332,0,1),(0xa2821,0,2),(0xa2026,0,3),(0xa1fab,0,4),(0xa2318,0,5),(0xa2534,0,6),(0xa2335,0,7),(0xa234c,0,8),(0xa241b,0,9),(0xa2065,0,10),(0xa2047,0,11),(0xa223f,0,12),(0x511ee,1,1),(0xa2277,1,2),(0xa2474,1,3),(0xa2227,1,4),(0xa2184,1,5),(0xa22d6,1,6),(0xa21eb,1,7),(0xa2172,1,8),(0xa2167,1,9),(0xa234f,1,10),(0xa24c9,1,11),(0xa23d7,1,12),(0x513a0,2,2),(0xa24c1,2,3),(0xa1fbe,2,4),(0xa20f1,2,5),(0xa2967,2,6),(0xa2358,2,7),(0xa2101,2,8),(0xa2248,2,9),(0xa2058,2,10),(0xa1e7c,2,11),(0xa1e90,2,12),(0x50da3,3,3),(0xa2249,3,4),(0xa2464,3,5),(0xa22a6,3,6),(0xa2377,3,7),(0xa243a,3,8),(0xa2679,3,9),(0xa1d27,3,10),(0xa2073,3,11),(0xa23ef,3,12),(0x17207eb88,3,47),(0x11e634aa3,3,51),(0x4d99441,3,54),(0x3f0c931c,3,56),(0x51287,4,4),(0xa22d1,4,5),(0xa1e39,4,6),(0xa2238,4,7),(0xa22ed,4,8),(0xa224a,4,9),(0xa226e,4,10),(0xa24d4,4,11),(0xa2618,4,12),(0x51137,5,5),(0xa2237,5,6),(0xa212d,5,7),(0xa2275,5,8),(0xa2105,5,9),(0xa24de,5,10),(0xa2364,5,11),(0xa216f,5,12),(0x51463,6,6),(0xa255d,6,7),(0xa223d,6,8),(0xa22e9,6,9),(0xa1f85,6,10),(0xa1d7f,6,11),(0xa1de3,6,12),(0x1e6ed631,6,57),(0x5139a,7,7),(0xa211f,7,8),(0xa269a,7,9),(0xa1d20,7,10),(0xa1d46,7,11),(0xa2278,7,12),(0x51142,8,8),(0xa20df,8,9),(0xa24d4,8,10),(0xa235e,8,11),(0xa2147,8,12),(0x51074,9,9),(0xa2194,9,10),(0xa203a,9,11),(0xa2068,9,12),(0x875c6bba,9,35),(0x5143a,10,10),(0xa2728,10,11),(0xa21ba,10,12),(0x514b8,11,11),(0xa261c,11,12),(0xa15838,11,43),(0x5135f,12,12),(0x3e1d2a87,12,45),(0x240beef6,12,46),(0xb2f26e8,13,35),(0x394855,14,43),(0x1c6ed9ed,14,45),(0xcb5cce5,14,56),(0x267025ba,14,57),(0x767615,16,43),(0xad2f544,17,56),(0xc8c54ef,18,56),(0x7382e10,19,35),(0x343e50b,22,45),(0x60da128,22,47),(0xef3d220,22,54),(0x7fd3260,22,56),(0xccaf5c5,25,56),(0xbbbc777,26,35),(0xa169ad,26,56),(0x29660,34,43),(0x10e0c8ca,34,46),(0x2ded0c09,34,54),(0x1be196d,35,41),(0x2181c56,35,42),(0xc40b2e,35,43),(0x135b7fc4b,35,45),(0x29e07e32,35,48),(0xfcc456e1,35,50),(0x3e787fc3,35,52),(0x57ac5fa3,35,56),(0x3c019c57,35,57),(0x32304e,42,45),(0x8b3058,43,48),(0x1afd86b,43,51),(0x2d83b28,43,57),(0xa60bd6,43,58),(0x46377f0c,45,45),(0x679d98c,45,48),(0x17fe1218,45,51),(0x2848f2af,45,52),(0x49f57aec,45,55),(0x2798ec76,45,56),(0x2c233dd5,46,47),(0x12e00902,46,53),(0x62a2dd08,47,51),(0x2323981,47,54),(0x1e1777a4,47,59),(0x3b9fedd8,48,55),(0x280e71ef,51,55),(0x3042f002,51,57),(0x1c23d320,52,53),(0x580ca010,52,59),(0x2b4a1de1,53,54),(0x2bb9148a,53,56),(0x26a00e6,54,59),(0x1637e137,55,57),(0x3df7a87,56,59),(0x8d9abf1,57,57),(0x49979c38,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(50258,![11,-10,30,1,-21,-2,37,25,-2,23,-28,-40,-22]),(0xca9e6,![22,9,26,3,6,-9,0,-16,-9,5,-26,10,40]),(0x14c75b,![1,28,-3,-40,-3,0,4,-1,0,8,0,2,-3]),(0x4cffa,![8,-10,9,-11,-12,-11,26,0,-11,36,17,-40,-3]),(0x23d34e,![33,11,-40,15,19,-23,4,-10,-23,3,14,10,4]),(0x29326,![1,15,40,13,-3,-1,11,15,-1,-11,-40,-12,14]),(0x2a8934,![6,-11,5,-13,1,-8,25,-15,-8,40,-5,-12,13]),(52027,![25,29,-13,-40,4,-4,3,1,-4,-1,-25,28,-11]),(0x856ca,![7,-27,-40,-13,-4,-4,18,-4,-4,32,26,-14,-24]),(0x110cfb,![11,0,-23,30,5,-10,-12,8,-10,-40,27,20,-17]),(0x1fbaf,![14,40,-24,-19,4,-18,4,12,-18,11,-10,17,10]),(0x4cf198d,![2,3,4,-4,-4,1,4,-4,1,-2,4,2,-4]),(0x489f7,![23,33,39,-37,-39,9,39,-40,9,-22,38,23,-38])]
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
theorem conclusion : AffineWireTree.Solves t4317 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4317

namespace W113Vega13.C08.N4318
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4318
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4318.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,66690,0x1110020001111,[.raw 2 0x15fff55 12 0x13202013b012d0127020608]⟩,⟨2,43430,0x1101001210011,[.raw 2 0x177ddf5 14 0x12d0223020c020108013a020304]⟩,⟨2,14157,0x1120010001111,[.raw 2 0x17f7f55 10 0x1320201360135013006]⟩,⟨2,25390,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,8427,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1ac46,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,66032,0x110101021011,[.raw 2 0x35ddf75 29 0x539193719301e2f012b0c21021f0c1d02160a105a035017013b020204]⟩,⟨2,0x1c70f,0x1001010121100,[.raw 2 0x1f7775f 25 0x13902020405370534052f14240a230221061d020e0a011913]⟩,⟨2,76251,0x110210000111,[.raw 2 0x35f7fd5 12 0x13a0132012d020108013502]⟩,⟨2,0x2ba0f,0x1001201111000,[.raw 2 0x1f7d57f 12 0x13502013a0132012d020108]⟩,⟨2,16463,0x1101021010011,[.raw 2 0x177ddf5 25 0x5390a380532052f0a2d0221021f0219040e0f13013a020304]⟩,⟨2,0x210ed,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,13770,0x101201011001,[.raw 2 0x377dd7d 12 0x12d020304013a020c020106]⟩,⟨2,5228,0x1001200110100,[.raw 2 0x1f7f5df 10 0x1330201300224020306]⟩,⟨2,0x1e411,0x1001020111000,[.raw 2 0x1f7f57f 27 0x139021938082b022a012602de240a21141f461e461b460e039015]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4318.length) := [(2405,0,0),(6278,0,1),(6653,0,2),(5962,0,3),(5520,0,4),(7003,0,5),(6393,0,6),(7922,0,7),(7033,0,8),(5933,0,9),(6242,0,10),(5958,0,11),(4807,0,12),(2907,1,1),(6355,1,2),(6486,1,3),(6430,1,4),(6026,1,5),(6891,1,6),(6496,1,7),(6028,1,8),(6879,1,9),(6486,1,10),(5866,1,11),(0x2d7a7f,1,12),(0x23c40d,1,35),(0x23523,1,50),(0x9e58a,1,58),(2236,2,2),(6057,2,3),(6563,2,4),(6416,2,5),(5566,2,6),(6621,2,7),(6386,2,8),(5844,2,9),(7023,2,10),(7133,2,11),(5378,2,12),(24344,2,53),(3082,3,3),(6310,3,4),(6567,3,5),(6201,3,6),(6532,3,7),(6585,3,8),(5809,3,9),(6576,3,10),(6650,3,11),(0x4a815,3,12),(0x79019d,3,47),(0x31a546,3,50),(0x3daf8b,3,54),(0xce5f2,3,55),(0x79426,3,58),(0x1b248,3,59),(3217,4,4),(6510,4,5),(6549,4,6),(6417,4,7),(6557,4,8),(5800,4,9),(6404,4,10),(6546,4,11),(6512,4,12),(2896,5,5),(6861,5,6),(6135,5,7),(5753,5,8),(7651,5,9),(6438,5,10),(5609,5,11),(6696,5,12),(2597,6,6),(6272,6,7),(6866,6,8),(4913,6,9),(6315,6,10),(7709,6,11),(6093,6,12),(4674,6,51),(0x12c875,6,59),(2727,7,7),(6108,7,8),(6703,7,9),(6108,7,10),(6503,7,11),(7053,7,12),(2876,8,8),(7632,8,9),(6416,8,10),(5612,8,11),(6671,8,12),(1933,9,9),(6649,9,10),(7678,9,11),(5074,9,12),(0xff449,9,35),(33350,9,55),(3089,10,10),(5966,10,11),(6783,10,12),(2746,11,11),(7250,11,12),(0x495003,11,35),(33281,11,43),(2938,12,12),(0x10679d,12,45),(0x527c0,12,46),(0x671eb,14,35),(0x5a11d,14,45),(0x22b45,14,56),(53751,14,57),(0x1c6f6,14,59),(5673,16,43),(0x79d28,17,59),(0x27f01,18,46),(0x2a003,19,35),(2161,20,43),(79600,22,32),(14267,22,33),(56785,22,45),(0x1f7c4,22,46),(0xd6f2d,22,59),(8152,24,59),(0x63c5d,27,35),(0x90c07,29,35),(0x1d096,31,59),(0x2f08a,32,51),(63712,34,43),(0xaeb5e,34,55),(40729,35,42),(49260,35,43),(0x1fd2af,35,45),(0x73bcf,35,48),(0x1b31b0,35,50),(26468,43,48),(9517,43,50),(40110,43,57),(37629,43,59),(0x16bf35,45,45),(0x143d73,45,55),(0x19fba,45,59),(0xad6f2,46,47),(0x790bf,46,53),(0xb93ed,46,55),(0x64a3b,47,50),(0xd1f2d,47,51),(0x57d8a,47,54),(0x2f820,48,55),(0x593a5,50,55),(0x97dfe,51,53),(0x74663,53,54),(0x181e2c,53,59),(0x79b33,54,58),(0x44274,57,58),(0x89ac7,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(497,![10,-21,32,4,-13,-11,36,-1,-11,33,2,-40,4]),(194,![40,-6,-24,-6,-4,-22,13,18,-22,12,-23,26,-5]),(510,![40,7,-19,-1,14,-1,-16,-37,-1,-30,4,38,23]),(185,![2,13,34,3,9,-8,7,-17,-8,22,-20,-9,40]),(832,![26,-17,-35,2,13,-28,13,4,-28,40,5,-7,-1]),(198,![11,-12,17,-2,-26,4,7,20,4,29,3,-40,-35]),(1494,![4,32,-40,-29,3,-10,19,-13,-10,27,27,-1,-10]),(962,![35,5,22,18,12,-17,7,-28,-17,40,-17,-14,39])]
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
theorem conclusion : AffineWireTree.Solves t4318 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4318

namespace W113Vega13.C08.N4322
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4322
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4322.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x60b08883689532ae01b57c8,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x3283043e5d9d93465bb5afe,0x1001010110002,[.raw 2 0x1f775ff 35 0x1d73c6e3419320a3146300a2f022a3223121f3019481810170a1002d41b0139020304]⟩,⟨2,0xddf1f611e253ca9bbdf032,0x1001010111002,[.raw 2 0x1f7757f 29 0x2d3c233a053405310a30052f012846230e1f1018021714035019013902]⟩,⟨2,0x1b926a54385f076320bb740,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x13b020127020b04]⟩,⟨2,0xa3578af420cdd11f27b90c,0x110101020001,[.raw 2 0x35ddffd 14 0x139013501340601380203020206]⟩,⟨2,0x3a9f97ed25db0742ecea236,0x1001210110000,[.raw 2 0x1f775ff 12 0x1380131012d060139020304]⟩,⟨2,0x5e6c3ae6f7be5dac98d0508,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x22b740418bb982abd9710b8,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x8d1b48617c44fd3695d6ec,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0xc8bd6d0a344ab122ff74b8,0x112011001011,[.raw 2 0x35f5f75 8 0x130020304013302]⟩,⟨2,0x1fe0f066d81a67d534df744,0x1001200110100,[.raw 2 0x1f7f5df 10 0x1330201300224020306]⟩,⟨2,0x2edde13cfb0c026832db8ca,0x110010020111,[.raw 2 0x35f7fd5 10 0x1340202020106013502]⟩,⟨2,0x123caf15b2a765eeb5db1ce,0x1001011021011,[.raw 2 0x1f75f75 10 0x13a0206040136020b04]⟩,⟨2,0xf1628d0171cc04c332d0be,0x1101110002,[.raw 2 0x3f5d5ff 10 0x13b012d012706013202]⟩,⟨2,0x45171b01ab1d9318187063e,0x1001000210001,[.raw 2 0x1f7fdfd 22 0x13c02012902260a210a1f421e0a1a0a160a1301a511]⟩,⟨2,0x2f8de4cee59a9d8ca5c402a,0x1001000110002,[.raw 2 0x1f7f5ff 20 0x13c02012902260a214c1f0a1a0a160a1301a50f]⟩,⟨2,0x2ec590f7765a587e4f9cfe,0x101201011001,[.raw 2 0x377dd7d 12 0x12d02030401390138013106]⟩,⟨2,0x29262bb545ca18adbd0ca08,0x110211001011,[.raw 2 0x35f5f75 10 0x1300224020306013302]⟩,⟨2,0x1a47b39df80ecb76c57104a,0x11010200111,[.raw 2 0x3d77fd5 12 0x13c01300127020208012f02]⟩,⟨2,0x55689c2b75f6ff62733e90,0x1001101121000,[.raw 2 0x1f5d77f 10 0x1350201340202020106]⟩,⟨2,0x7f5e98e30a4f47f30e7fe2,0x1110010001112,[.raw 2 0x15f7f57 10 0x13202013b012d012706]⟩,⟨2,0x2372c17261715702de07d6c,0x20100111100,[.raw 2 0x3fdf55f 10 0x1360203040130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4322.length) := [(0x2a9e5887c7bd5f4fe727fc8,3,38),(0x35b7b04b68c941fc3d7346,3,41),(0x5ff8a20010f193796fd91a6,3,43),(0x6c787a804fa8a4287a03bc8,13,48),(0xa9ba298658469f438f45ae,13,58),(0x220179e90f7af33cd68cdfe,13,60),(0x350e8e698c146ed34babf04,14,14),(0x5ab92905938b164c319c24e,14,57),(0x5fa45db155a0c5345f4f314,14,60),(0x543f0ee2814ce3a6ef8b6b0,16,32),(0x7e809a4b4a3b02bdc5358f0,16,35),(0x13acee3d58f4780158e7bb6,16,54),(0x539cf07bb3fe23666ffea76,16,56),(0x690ddad5122dc663e5f7ff0,17,17),(0x9425a24db950102921f178,17,33),(0xea5e25d5e58f1addead600,17,47),(0x49f505edde61ba430490564,17,53),(0x8d199cdcbe5d9e12641ecd4,17,55),(0xa11318ab610dbaf3ae61f0,17,60),(0x3f0871fff4695354aa6879a,18,56),(0xa899ff58f6e97ff1116ad8,18,58),(0x46d3abf777f38fe22469eaa,19,56),(0x2a5d0dcf26d83ee1c7ddf9a,19,58),(0xee052b58f0ec1a502edc972,19,60),(0x1e8e24a369bcdc915d4d3a8,20,25),(0xdf5b6cad6ae398b4fa7e644,21,60),(0x1233f83b31eaa0ab9375e84,22,47),(0x54ff1b91450046d9cdb67fe,22,56),(0x21c975bad039c4c5caee276,24,53),(0x11aeac83a8241ce54229fc6,24,55),(0x12edb915688b6dc53f47dc4c,25,48),(0x67fdec727184248e80a6fca,26,56),(0xb7a6bd1b91c864d8d883eda,27,55),(0x31b208cddcb76557d26e57c,28,47),(0x5005d974c9c70413f442130,28,56),(0xc837cca7a0042789fa8d0a8,29,35),(0x9de544d3012abfdca2e698,29,43),(0x47b1ef5b014b45fd2a35f7c,29,44),(0x41c54d643e62cf7643e2d0a,29,46),(0x1282c5089b36febb12604c,30,38),(0x52c5cc8e5c18a66b681bc4e,30,52),(0x4527898d3df2fad4d57e3ca,30,54),(0x36d1ccadc6194045a394fe4,30,56),(0x30599443729822f181778b0,31,52),(0x49a5277242ed55c398b8014,31,54),(0x380d66adcfc78512d816862,31,55),(0x485c2e8417826c5ddc048c0,32,47),(0x4c300e0b719d74de3ffeda8,32,57),(0x29c5117a82a7faa72bdb2dc,33,47),(0x6bdb5e5503df5cf0b3d2422,33,57),(0x152659f454c86046c32c644,35,38),(0x7ad862ac76212f2c518448,38,48),(0x47d4a984bc67a54b0f8d7c,38,55),(0x39d532619394ec325f92fe7,38,60),(0x689fd1db3ab2908fc84a1b,40,52),(0x75fbf7b39a5ce7fb9bc376,40,58),(0xe88d40db3188e6cd619c6,42,54),(0x4987775b107ea79736bcb4,42,56),(0x9dff08cf8b006911ea9f77,43,47),(0xb0f25f88cef32137e4f42a,43,50),(0x148cf367abeb6db6a554cb5,43,53),(0xac078342297034a5508f10,43,57),(0x4559e8184fa7ae1f4acbc92,43,60),(0x1c01c8b958b51842a84d5124,46,46),(0x1e798970223cbe42f98436a,46,47),(0xb971e31c37ebdbdd6e1817,48,48),(0x5ee9ad25d72b63f02d239f2,48,52),(0x218cec5557f1180484f915d,49,49),(0x2169f2b007154d4213809084,50,50),(0xbdf8f9e3b0b0f7ca1ee1de4,52,55)]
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
theorem conclusion : AffineWireTree.Solves t4322 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4322

namespace W113Vega13.C08.N4324
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4324
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4324.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2b04f,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013d02]⟩,⟨2,92799,0x110012000111,[.raw 2 0x35f7fd5 6 0x13d02013502]⟩,⟨2,0x1eb90,0x110101020001,[.raw 2 0x35ddffd 14 0x139013501340601380203020206]⟩,⟨2,0x1bc2a,0x1001100111200,[.raw 2 0x1f5f57f 8 0x133020304013d02]⟩,⟨2,38828,0x1101001210001,[.raw 2 0x177ddfd 8 0x13b020b04012702]⟩,⟨2,0x1d829,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,15881,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,59474,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x13b02013c022204]⟩,⟨2,9427,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,26511,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,16064,0x1120010001111,[.raw 2 0x17f7f55 10 0x1320201360135013006]⟩,⟨2,0x19940,0x1001010121110,[.raw 2 0x1f77757 14 0x138020302020601390135013406]⟩,⟨2,27405,0x110010200111,[.raw 2 0x35f7fd5 8 0x13d022204013502]⟩,⟨2,21271,0x1010010020111,[.raw 2 0x1df7fd5 12 0x13d013a0136020c08012c02]⟩,⟨2,50945,0x1001010111002,[.raw 2 0x1f7757f 12 0x13a0131012d022308013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4324.length) := [(17832,0,0),(35663,0,1),(35807,0,2),(35768,0,3),(35641,0,4),(35704,0,5),(35723,0,6),(35697,0,7),(35703,0,8),(35654,0,9),(35647,0,10),(35647,0,11),(35721,0,12),(17888,1,1),(35932,1,2),(35651,1,3),(35700,1,4),(35662,1,5),(35716,1,6),(35664,1,7),(35665,1,8),(35777,1,9),(35466,1,10),(35756,1,11),(35690,1,12),(18393,2,2),(35527,2,3),(35760,2,4),(35457,2,5),(35747,2,6),(35742,2,7),(35449,2,8),(35675,2,9),(34910,2,10),(35816,2,11),(35708,2,12),(0x45ad0,2,56),(17820,3,3),(35619,3,4),(35690,3,5),(35674,3,6),(35721,3,7),(35694,3,8),(35636,3,9),(35867,3,10),(35675,3,11),(35629,3,12),(0x479cf,3,43),(0x7fd19a,3,47),(0x836b9,3,54),(22895,3,56),(0x28b6a4,3,59),(17852,4,4),(35669,4,5),(35751,4,6),(35612,4,7),(35703,4,8),(35735,4,9),(35644,4,10),(35748,4,11),(35684,4,12),(17846,5,5),(35674,5,6),(35712,5,7),(35703,5,8),(35677,5,9),(35829,5,10),(35647,5,11),(35626,5,12),(17840,6,6),(35686,6,7),(35666,6,8),(35693,6,9),(35615,6,10),(35649,6,11),(35638,6,12),(17889,7,7),(35709,7,8),(35661,7,9),(35612,7,10),(35642,7,11),(35636,7,12),(17842,8,8),(35728,8,9),(35797,8,10),(35639,8,11),(35653,8,12),(17898,9,9),(35631,9,10),(35707,9,11),(35647,9,12),(18113,10,10),(35636,10,11),(35776,10,12),(17878,11,11),(35776,11,12),(17895,12,12),(0xc734a,14,35),(83214,14,55),(0x3390f,14,57),(0x5e7e3,14,58),(0x236dc,16,54),(0x2e2da,16,58),(48588,17,35),(0x22803,17,56),(0x126bc3,20,35),(3064,20,43),(0x52fe9,20,54),(0x4ebc8,20,58),(0x21aff,22,35),(0x2042b,22,58),(0x2a8b6,24,35),(0x2311c,24,58),(0x620d9,26,56),(0x2c26b,32,34),(0x1d938,32,57),(22955,34,43),(0x1ced30,34,47),(0x1c4e3,34,52),(58964,34,58),(0x4e90f,34,59),(0xb9186,35,37),(0x10dd0f,35,50),(0x18e2b9,35,51),(0xfe482,35,52),(0x4d1bf,35,56),(0x8404e,35,58),(2885,42,58),(3399,43,44),(17969,43,52),(0x26c7c,44,54),(0x6449c,44,56),(0x36c56,44,59),(0x13b39f,45,46),(0x2adbc,45,47),(0x683cc,45,50),(0x29526,45,52),(0xe18dd,45,54),(0xd603f,45,56),(0xd4752,45,59),(0x1ba5a,46,46),(0x1fc77,46,48),(0xe7ae8,46,59),(0x2f02c,47,47),(0x79ce1,47,51),(0x1a68d,47,52),(0x29101,47,54),(0x6e6b8,47,59),(19682,48,54),(55831,48,55),(8216,48,58),(0x3d54d,51,55),(0x27f68,51,56),(0x4113b,51,59),(0x35738,52,52),(52310,52,55),(0xbd485,52,57),(0xba7a3,52,59),(0x4b55f,53,59),(0x8eec3,56,57),(0x81a9a,56,58),(81286,57,60),(0x10255e,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(33232,![0,0,1,0,1,-1,-1,-3,-1,0,2,3,4]),(675,![4,-3,-6,4,-13,10,12,30,11,2,-18,-29,-40]),(2654,![2,10,40,-7,2,-8,3,2,-7,1,-27,5,0]),(486,![21,-22,16,15,-13,-6,-11,18,-11,-40,13,-12,14])]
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
theorem conclusion : AffineWireTree.Solves t4324 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4324

namespace W113Vega13.C08.N4325
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4325
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4325.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x78122b6bc3630b80185daa20,0x1001200111000,[.raw 2 0x1f7f57f 11 0x13d02193c012b012a1907]⟩,⟨2,0x7ef14b103f71b552d360a042,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13d020130020204]⟩,⟨2,0xc40b1e940f0a1474828023a6,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x5a660d4899a0900777251e9e,0x1001010111002,[.raw 2 0x1f7757f 12 0x13a0131012d022308013902]⟩,⟨2,0x51146f474b14d321fd0ea13c,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13d02492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115]⟩,⟨2,0xa585044a3765066e979a444,0x1120010001111,[.raw 2 0x17f7f55 10 0x1320201360135013006]⟩,⟨2,0x59b9f6cdbefd8d5be1a39346,0x110101020001,[.raw 2 0x35ddffd 14 0x139013501340601380203020206]⟩,⟨2,0x289220796bfb4cf1db63cc90,0x1001210110000,[.raw 2 0x1f775ff 12 0x1380131012d060139020304]⟩,⟨2,0x697613f0dfb69b409e056c6c,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x13b02013c022204]⟩,⟨2,0x174e605cba75f0953cafea6e,0x1001002110001,[.raw 2 0x1f7f5fd 6 0x13b02013c02]⟩,⟨2,0xa3e7ffe11a17cf2ea8a7066c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x2c90e7c75784ece511fb45ba,0x1101110002,[.raw 2 0x3f5d5ff 10 0x13b012d012706013202]⟩,⟨2,0x36ead91382ebf8489e678ad4,0x110011020111,[.raw 2 0x35f5fd5 21 0x193c3238062b01260a210a201e1e280e6411013d02]⟩,⟨2,0x6a09400fabaf53f0ee63e07e,0x110211000111,[.raw 2 0x35f5fd5 11 0x193c012b012a1907013d02]⟩,⟨2,0x323fcaef57abb55f44f2b380,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115013d02]⟩,⟨2,0x4e2850806fa5ba15d7be158c,0x1001010110020,[.raw 2 0x1f775ff 8 0x138020139020304]⟩,⟨2,0x43425c7a96babd12e4bf5d80,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x11fa747a2887447b50cbac5e,0x1001200110100,[.raw 2 0x1f7f5df 10 0x1330201300224020306]⟩,⟨2,0x8a59cfdc807bd9b561805ef8,0x1001010120010,[.raw 2 0x1f777f7 27 0x1380201e13d19310b2b012614215a20641f0a1c0a11640e02ac15]⟩,⟨2,0xa51592678ef24ba51b0438ea,0x1001001110002,[.raw 2 0x1f7d5ff 10 0x13b020132012d012706]⟩,⟨2,0xd9f86a4cfbf1662bb13bd3e,0x110101001121,[.raw 2 0x35ddf5d 8 0x139020304013802]⟩,⟨2,0x316041fba3967bd949a8c5bc,0x110211001011,[.raw 2 0x35f5f75 10 0x1300224020306013302]⟩,⟨2,0x27eefd27a8cac6c8cc42878,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0xf9b8d07706524070d56692a,0x101201011001,[.raw 2 0x377dd7d 12 0x12d02030401390138013106]⟩,⟨2,0x31e11ff3e3072858921de204,0x21101110000,[.raw 2 0x3f5d5ff 10 0x1360135013006013202]⟩,⟨2,0x1c99db80661d15899dfae8c2,0x10110201110,[.raw 2 0x3dd7f57 31 0x12702373d693b3234053337323c2f732d012a02982314131211220e028e19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4325.length) := [(0x28d1829c8a18544f3c2ec3ae,3,43),(0x8200e19676831de7b4d5641c,14,14),(0x7bafd47cc3e86f0540a0c6a,14,43),(0x24e585be7c579af76395d9f50,14,46),(0x16450e31b4a0450be3ba911ac,14,48),(0x15fadfdcaa39a511ba9a36bac,15,35),(0x5416bde4d1fcf2884f5e2e4a,15,61),(0xa539bc4e53cfb1909ef06354,17,17),(0x35f9ed69dec789c172e2564,17,19),(0x162d5301f1592a2a3bf82f98,17,43),(0x318461a913ce8cbaed8eeda6,17,50),(0x2b61ca75165658c524dfa342,17,51),(0x3d57f54302d144e743ca34fe,17,57),(0x1a48a50f42886a4d5ce8d302a,17,59),(0x5f74020acf72e7b82730390c,19,46),(0x3477e914a7ae5e44a4f77fc8,21,52),(0x4469ebe569f223b4b78c1ce,22,43),(0xf69aa3402672c80ac304297e,22,47),(0x318461a913ce8cbaed8eeda6,22,50),(0x1f8e5b123078738cf61e65076,22,59),(0x153fd72634616ed85f50657dc,24,39),(0x388fd2922be302680191e7b92,25,48),(0x56a3ddeb08739e0c9bfe5e5e,25,58),(0x109488cee80cdd38794226828,25,61),(0x2e0916803028269460641248,26,51),(0x2fea21a4b1c91b84a86f0b69a,26,56),(0x214883e472956148e213dfe5c,27,54),(0x1352ee805f0f8a8d8bd0a111e,28,59),(0xfe87a32aca9388120b078e80,29,32),(0x148ed3d66296932c5b0497062,29,45),(0x4499ec8e28133207ddd02540,29,46),(0x6a902d4fbea698458ade340c,29,55),(0x22b63d0510ed01f557d1afca6,29,56),(0x3835dbf7b388573c0c2e53e8,31,31),(0x18931660cce9493d62e394732,31,52),(0x210cdb12236a46309349e46a0,31,55),(0x458ea8dfde03dfaebe5213a,32,43),(0x17cd4c8c1d87b35143b4a1c20,32,50),(0x15c3d119a80539dc59e3970b2,33,47),(0xb0e4c3e8b2fe70dcbf62dd78,35,38),(0xa05fe845b719d4cbcb7fecbe,35,41),(0x164c3d59e0a78441a4c576be,35,42),(0xd58cb84f233a226c6cbe33,38,52),(0x3ae51e2cd1edff218f72909,38,54),(0x1d2c8aee52694343277c6970,38,57),(0x997c321f39f4146baaa34d4,38,59),(0x7c2eee6f0cc01e2d77dfed49,38,61),(0x1e2411afd4993c4b2468bec0,40,52),(0x320b9ddef955c005faa5e32,40,54),(0x1ff6d708042463272eb25f7b,40,55),(0x91292d92ace211351c9c05b,40,58),(0x174210a6cff93dfbb9f39473,41,52),(0x1e290932ad1f2b6d621440c,41,56),(0x8566bc79b362fc8df9bd31e,42,52),(0x807af07296d463bacc0442,42,54),(0x2f5a4fa24a7ffc92c47e06cd,42,56),(0x11223a6aa52cef7d7f98da0a,42,60),(0x53e03b3d9d48d826e720be,43,43),(0x9e70c2fd8c1cd68bcc32b75,43,46),(0xbb961a098ffee7a3f6c9c53,43,50),(0x4c020f67345f43303184e313,43,59),(0x285b007172691d30dcba1396,43,61),(0x4fb8a9c18a4d864453f4114a,45,55),(0x248ab690af4c33470946b7a64,46,46),(0x44a371a2838995791ff486b42,47,61),(0x5a96fbff68f9e805353ae8aba,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 120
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
theorem conclusion : AffineWireTree.Solves t4325 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4325

namespace W113Vega13.C08.N4326
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4326
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4326.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x444fe,0x1001201111000,[.raw 2 0x1f7d57f 11 0x13502193b012b012a1907]⟩,⟨2,44563,0x110210000111,[.raw 2 0x35f7fd5 11 0x193b012b012a1907013502]⟩,⟨2,9384,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x1935012b012a1907013b02]⟩,⟨2,0x30963,0x110101020001,[.raw 2 0x35ddffd 14 0x139013501340601380203020206]⟩,⟨2,22908,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1db58,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,14689,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,4329,0x1120010001111,[.raw 2 0x17f7f55 10 0x1320201360135013006]⟩,⟨2,48829,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,74508,0x110010200111,[.raw 2 0x35f7fd5 13 0x193b012b012a32231909013502]⟩,⟨2,0x1d666,0x1001010111002,[.raw 2 0x1f7757f 12 0x13a0131012d022308013902]⟩,⟨2,13924,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,45939,0x1001010121110,[.raw 2 0x1f77757 14 0x138020302020601390135013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4326.length) := [(4791,0,0),(9858,0,1),(8603,0,2),(8239,0,3),(8454,0,4),(8021,0,5),(8977,0,6),(9272,0,7),(8063,0,8),(9365,0,9),(8851,0,10),(9125,0,11),(8818,0,12),(4831,1,1),(9025,1,2),(9355,1,3),(8256,1,4),(7983,1,5),(8019,1,6),(9720,1,7),(7973,1,8),(8489,1,9),(9153,1,10),(8973,1,11),(9170,1,12),(4354,2,2),(8502,2,3),(8541,2,4),(8623,2,5),(8887,2,6),(8979,2,7),(8642,2,8),(9286,2,9),(9176,2,10),(8898,2,11),(8747,2,12),(0xc9e43,2,56),(3736,3,3),(8443,3,4),(8672,3,5),(9641,3,6),(8721,3,7),(8641,3,8),(10206,3,9),(9160,3,10),(9012,3,11),(8451,3,12),(0x1b6f72,3,47),(0x22e41f,3,51),(0x2fb55d,3,52),(4635,4,4),(9235,4,5),(9334,4,6),(8148,4,7),(9260,4,8),(8925,4,9),(8569,4,10),(8799,4,11),(8660,4,12),(4770,5,5),(9262,5,6),(8117,5,7),(9500,5,8),(8853,5,9),(8653,5,10),(8721,5,11),(8670,5,12),(4213,6,6),(8543,6,7),(9255,6,8),(7762,6,9),(8413,6,10),(8667,6,11),(9051,6,12),(4757,7,7),(8121,7,8),(9173,7,9),(9253,7,10),(8969,7,11),(8894,7,12),(4746,8,8),(8839,8,9),(8628,8,10),(8698,8,11),(8676,8,12),(3716,9,9),(8738,9,10),(8608,9,11),(9215,9,12),(4432,10,10),(8662,10,11),(8783,10,12),(4400,11,11),(8931,11,12),(0x28cf5d,11,35),(4343,12,12),(91975,12,45),(0x26493,14,45),(28738,14,56),(0x301b1,14,57),(0x20b381,16,35),(7630,16,43),(0x3315f,17,51),(68627,17,57),(0x91a31,20,35),(23385,22,43),(90595,22,45),(0x7b898,22,56),(19285,22,59),(0x483b8,24,35),(96681,27,35),(0x59c57,32,34),(28275,32,57),(16829,34,43),(0x6d101,34,47),(0x32d5a,34,52),(1674,35,41),(45557,35,42),(72583,35,43),(0x215955,35,45),(0x211cd8,35,50),(0x242d04,35,52),(0x1a7f98,35,58),(0x620c9,36,54),(0x634c5f,36,59),(0x29982,39,59),(26596,42,54),(26099,43,57),(3813,43,58),(0x3abd3,45,46),(0x2923b,45,50),(0x122d83,45,52),(0x7e75c,45,54),(0x29087,45,55),(0xd9e13,45,56),(0x34945,45,57),(0xaf2c0,46,47),(24809,46,56),(0xfddb1,46,57),(0x33b65,47,47),(0x17b7b9,47,51),(0x18d4ae,47,58),(0x8261f,48,52),(0x11b897,48,56),(0x3ff99,50,58),(0xfdfb0,50,59),(0x32ed8,51,51),(0x43778,51,53),(0x8f6dc,51,56),(0xa8ba6,51,58),(0x8141e,51,59),(0x512f2,52,53),(0xe6c95,52,55),(0xc1a20,52,57),(0x36b08,54,56),(14,54,59),(0x24fa1,56,57),(0x98ac4,56,58),(0x512e9,56,59),(0x75773,57,59),(72550,58,58),(0x24800,58,59),(0x30e31,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1394,![12,-15,14,39,6,5,-27,5,5,-40,-3,-9,10]),(1150,![26,40,9,5,-25,-32,-20,34,-32,6,16,5,5]),(1982,![6,-25,-27,0,-6,-6,-5,-9,-6,-2,40,15,24]),(44084,![0,2,4,2,0,-1,1,-3,-1,1,0,0,4]),(820,![14,-4,-2,40,7,-2,-32,16,-2,-29,-16,10,9]),(488,![40,19,-22,-16,8,-16,16,-4,-16,2,-22,19,7])]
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
theorem conclusion : AffineWireTree.Solves t4326 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4326

namespace W113Vega13.C08.N4327
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4327
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4327.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xc890b81,0x201101110000,[.raw 2 0x3f5d5ff 13 0x13a0138012d012c0209013202]⟩,⟨2,0xbc9a83a,0x110101020001,[.raw 2 0x35ddffd 21 0x13a0137013501340132012d020d01380203020206]⟩,⟨2,0x19c03e8,0x110101021001,[.raw 2 0x35ddf7d 21 0x13a0137013501340132012d0403020f0138020204]⟩,⟨2,0x7fe6ff8,0x1210010001111,[.raw 2 0x1df7f55 13 0x13202013a0138012d012c0209]⟩,⟨2,0x64ecc5a,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x51c38d9,0x110010020111,[.raw 2 0x35f7fd5 10 0x1340202020106013502]⟩,⟨2,0x11f5212,0x1001101121000,[.raw 2 0x1f5d77f 10 0x1350201340202020106]⟩,⟨2,0xd116ec,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x3012219,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x33386d,0x1001200110100,[.raw 2 0x1f7f5df 10 0x1330201300224020306]⟩,⟨2,0x44a0f7b,0x1001210111000,[.raw 2 0x1f7757f 12 0x1380131012d020308013902]⟩,⟨2,0x4d3ca32,0x1001010210011,[.raw 2 0x1f77df5 31 0x2ac381930092b042a1e1f0a1a0a1728160a131e120a1002de17013a020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4327.length) := [(0xbf228,0,0),(0x17d865,0,1),(0x17d882,0,2),(0x17deb5,0,3),(0x17dea2,0,4),(0x17d4fa,0,5),(0x17d95a,0,6),(0x17d7b3,0,7),(0x17dad7,0,8),(0x17d297,0,9),(0x17dc3b,0,10),(0x17d862,0,11),(0x17db56,0,12),(0xbf579,1,1),(0x17db99,1,2),(0x17d47a,1,3),(0x17d7b9,1,4),(0x17d627,1,5),(0x17d867,1,6),(0x17dffe,1,7),(0x17d922,1,8),(0x17d746,1,9),(0x17da6c,1,10),(0x17dca3,1,11),(0x17de5b,1,12),(0xbf090,2,2),(0x17ddef,2,3),(0x17d62e,2,4),(0x17d770,2,5),(0x17dc36,2,6),(0x17d9b3,2,7),(0x17dd9d,2,8),(0x17dacf,2,9),(0x17d989,2,10),(0x17dee4,2,11),(0x17d9cc,2,12),(0xbf336,3,3),(0x17d979,3,4),(0x17d75d,3,5),(0x17da95,3,6),(0x17d88e,3,7),(0x17dbe0,3,8),(0x17d33c,3,9),(0x17dc76,3,10),(0x17ddfd,3,11),(0x17ab74a5,3,12),(0xa1c96710,3,47),(0x3ad1ce80,3,49),(0x55030c49,3,51),(0x597ec5cf,3,53),(0xab0e0396,3,54),(0x6012007,3,55),(0x3217b25f,3,56),(0x95642fb1,3,58),(0xbf2da,4,4),(0x17dea3,4,5),(0x17d346,4,6),(0x17d6bf,4,7),(0x17dafc,4,8),(0x17d85f,4,9),(0x17d337,4,10),(0x17d492,4,11),(0x17d97c,4,12),(0xbf271,5,5),(0x17d775,5,6),(0x17d91f,5,7),(0x17d938,5,8),(0x17e19d,5,9),(0x17d535,5,10),(0x17d6cf,5,11),(0x17d611,5,12),(0xbf095,6,6),(0x17da31,6,7),(0x17dac2,6,8),(0x17dd49,6,9),(0x17e095,6,10),(0x17dd18,6,11),(0x17d81c,6,12),(0x6d9fa19a,6,50),(0xbf0b2,7,7),(0x17d5f4,7,8),(0x17da5c,7,9),(0x17db94,7,10),(0x17da95,7,11),(0x17e219,7,12),(0xbef9c,8,8),(0x17d942,8,9),(0x17d956,8,10),(0x17dcea,8,11),(0x17d5e6,8,12),(0xbf4a8,9,9),(0x17d6dc,9,10),(0x17d737,9,11),(0x17d699,9,12),(0xbf248,10,10),(0x17de11,10,11),(0x17d9c1,10,12),(0xbf06c,11,11),(0x17d8d4,11,12),(0xbf42d,12,12),(0x865c8949,12,35),(0x141dea9,12,43),(0x15e31c42,12,48),(0x269ad1e,14,35),(0x356e1b5,18,52),(0x7703aac,20,35),(0x915b03a,20,55),(0x1335d1d1,22,35),(0x7c45828,22,47),(0xf9153a5,22,52),(0xa661580,22,55),(0x2413eefd,22,56),(0x51e5f36,26,56),(0xb9b972,29,43),(0x36df703,29,52),(0x1a1724a8,29,58),(0x80df4c5,31,50),(0x101130d5,34,47),(0x19cf4ac9,34,52),(0x15723966,34,58),(0xdcbf4df9,35,45),(0x56a33181,35,48),(0x41c5a17,35,50),(0x568d5eb6,35,51),(0x6b4e682b,35,56),(0x6b8b4ca7,36,54),(0x2a52a497,36,56),(0x39e160c9,39,56),(0x3807741,43,50),(0x8ca91e,43,51),(0x2420aa1,43,53),(0x3aba54,43,56),(0x3b29e73b,45,46),(0x1e8419b8,45,47),(0x3c9c531,45,52),(0x4f06b798,45,53),(0xcda8298,45,54),(0x35399cc2,45,55),(0x624c7a98,45,56),(0x2671987,47,51),(0xa29a3e8,47,54),(0x2841f404,48,52),(0x3078e0c8,48,55),(0x185e86f7,50,52),(0x8603884,50,55),(0x19e9c930,51,56),(0xd8940b7,51,58),(0x12c12f5c,52,55),(0x65db627,52,57),(0x3933ce06,53,56),(0x477ca96c,54,58),(0x148449a0,55,57),(0x4cc2383d,56,57),(0x12f25e47,57,58),(0x36f9f91,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x34b1f,![1,-2,-4,0,-2,2,0,-1,-1,1,4,-1,0]),(0xa4e810,![2,-2,1,0,-2,-2,1,4,0,0,0,-4,2]),(31761,![34,40,-13,-31,11,-31,4,-12,8,-18,14,-10,-12]),(0x2f5eb,![40,-37,-4,37,38,-1,-18,-25,8,-28,-15,-14,-5]),(0xebb98,![7,-15,28,35,-40,-33,35,-16,22,-18,39,38,-24]),(0x615ca,![21,-33,-27,-1,-15,-18,24,19,-28,1,36,-19,40]),(0x1bc563,![4,13,21,0,2,-29,-9,8,12,-15,-19,6,40]),(0x1276e6,![2,-1,-21,0,14,4,-14,-4,6,-40,13,9,-1]),(0x4d8181,![1,-4,0,-1,3,2,0,-3,-3,1,-3,3,2]),(0x153f0f6,![2,-4,-4,0,-2,-1,0,4,0,0,3,-3,0]),(0x1f6b1a6,![4,2,-4,-2,0,1,3,-4,-4,1,2,2,1]),(0x4615b22,![1,4,0,2,-1,-2,-1,3,-2,-4,1,1,3]),(0xc1412,![12,39,3,22,-13,-24,-9,29,-17,-40,14,12,33]),(0x11ac77a,![1,-1,-1,0,2,-1,0,-3,3,-4,2,0,-2])]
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
theorem conclusion : AffineWireTree.Solves t4327 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4327

namespace W113Vega13.C08.N4331
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4331
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4331.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1c5ca,0x1101001210001,[.raw 2 0x177ddfd 25 0x53a0f39053505340f330a30052d3c230612040e2815012702]⟩,⟨2,0x54277,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,65273,0x1101201010001,[.raw 2 0x177ddfd 23 0x53a0f390535053405330f2d04140212040e1e13012702]⟩,⟨2,0x48a6a,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,81211,0x110011021011,[.raw 2 0x35f5f75 12 0x13a01340127020608013302]⟩,⟨2,26572,0x1101001021011,[.raw 2 0x177df75 30 0x13a020a377d363c34012a19270126101f0e1e14192218040e060d01a019]⟩,⟨2,68501,0x110010020111,[.raw 2 0x35f7fd5 10 0x1340202020106013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4331.length) := [(3177,0,0),(8408,0,1),(6641,0,2),(8040,0,3),(7571,0,4),(7825,0,5),(7462,0,6),(7725,0,7),(7867,0,8),(6879,0,9),(8053,0,10),(8291,0,11),(7263,0,12),(3236,1,1),(7547,1,2),(7248,1,3),(8085,1,4),(7137,1,5),(7422,1,6),(7635,1,7),(7197,1,8),(8603,1,9),(7081,1,10),(6419,1,11),(7773,1,12),(0x663a0,1,48),(0x18ebed,1,52),(0x123c14,1,54),(0x2b4d3f,1,56),(3039,2,2),(7910,2,3),(8159,2,4),(7555,2,5),(7235,2,6),(8141,2,7),(7541,2,8),(7846,2,9),(7977,2,10),(7251,2,11),(7401,2,12),(0x6e6f7,2,22),(0x128b2f,2,34),(0x2075ea,2,51),(0xab304,2,57),(3185,3,3),(7957,3,4),(7362,3,5),(7558,3,6),(7239,3,7),(7351,3,8),(8683,3,9),(6742,3,10),(7583,3,11),(6995,3,12),(0x5092a,3,57),(3182,4,4),(7455,4,5),(7904,4,6),(7494,4,7),(7441,4,8),(6253,4,9),(8454,4,10),(8727,4,11),(7156,4,12),(3641,5,5),(7570,5,6),(7735,5,7),(7253,5,8),(7879,5,9),(7760,5,10),(7446,5,11),(7266,5,12),(3703,6,6),(7612,6,7),(7555,6,8),(7808,6,9),(7366,6,10),(7144,6,11),(7660,6,12),(0x210a0b,6,51),(3589,7,7),(7735,7,8),(7598,7,9),(7035,7,10),(7558,7,11),(7788,7,12),(3606,8,8),(7872,8,9),(7756,8,10),(7432,8,11),(7252,8,12),(2749,9,9),(8696,9,10),(8587,9,11),(7728,9,12),(3015,10,10),(6546,10,11),(8189,10,12),(2773,11,11),(8580,11,12),(0x584ac7,11,35),(0x1ea2a5,11,59),(3170,12,12),(0x8777b,13,35),(42895,14,29),(0xc57ba,14,35),(0x8c6c3,14,48),(0x6a2ae,14,57),(0x48b72,15,59),(51741,16,50),(37660,17,55),(70863,22,24),(40736,22,25),(0xb59e4,22,54),(73555,22,57),(0x55fce,22,58),(81169,22,59),(0x2cb0a,24,55),(0xeba4f,24,59),(21553,25,29),(0xef3b9,25,34),(0xd261d,25,48),(96370,25,53),(0x2a752,25,58),(42132,27,35),(5213,28,59),(0x1f3f7,30,55),(66159,31,35),(0xc8239,32,59),(0x403ba,33,35),(10642,34,43),(14905,34,58),(0x101bae,35,37),(66803,35,38),(23836,35,40),(29063,35,45),(0xaddb1,35,50),(0x6c605,35,56),(0xb4402,35,58),(2847,38,59),(62360,42,54),(82462,42,59),(24548,43,45),(49799,43,47),(67424,43,48),(16160,43,52),(51628,43,53),(12716,43,57),(30794,43,58),(0xe108a,44,55),(0x1f9ee2,45,58),(0x12ceec,48,55),(0x85d13,48,57),(26352,48,58),(0x91fc9,50,50),(56929,51,51),(0xe2df3,51,54),(0x4ae26,51,58),(0x414bb,51,59),(0x78c80,52,52),(0x1100b8,52,55),(0x2f8af,52,57),(0x2da4b,52,59),(0x8bc7e,53,58),(0x1987bd,54,59),(0xad82e,55,58),(0x6c463,56,57),(69429,57,58),(0x9ab0b,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1254,![25,-14,22,28,-10,2,1,-5,2,-25,-3,-31,40]),(21,![17,8,40,-21,-19,1,10,-17,1,-4,-11,22,-8]),(770,![34,-39,5,-20,8,-22,-1,8,-22,40,-3,-23,-13]),(0x1b95b,![1,2,3,3,-1,2,-2,0,2,-4,-3,-1,3]),(34956,![0,4,1,-2,-1,2,4,-2,2,1,-2,-1,-4]),(1491,![9,-12,0,-17,32,6,-7,-11,6,32,-40,-31,18])]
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
theorem conclusion : AffineWireTree.Solves t4331 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4331

namespace W113Vega13.C08.N4333
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4333
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4333.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,15344,0x1101201010001,[.raw 2 0x177ddfd 23 0x53a0f390535053405330f2d04140212040e1e13012702]⟩,⟨2,0x433ba,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,79828,0x110101020001,[.raw 2 0x35ddffd 30 0x3c3923381e372336053523342330052f01280a200c1d019b17013c020104]⟩,⟨2,5056,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x3321f,0x120101010001,[.raw 2 0x37dddfd 30 0x3c3923381e372336053523342330052f01280a200c1d019b17013b020304]⟩,⟨2,0x2e81d,0x1101021010001,[.raw 2 0x177ddfd 10 0x13c0139013006012702]⟩,⟨2,47647,0x1101001021011,[.raw 2 0x177df75 32 0x13a027d3b323704f13602ac34022a0329052601821f461e641901aa1806a017]⟩,⟨2,39852,0x110211001011,[.raw 2 0x35f5f75 10 0x1300224020306013302]⟩,⟨2,90589,0x110010020111,[.raw 2 0x35f7fd5 10 0x1340202020106013502]⟩,⟨2,21174,0x1001010121110,[.raw 2 0x1f77757 30 0x13c0201043c3923381e372336053523342330052f01280a200c1d019b17]⟩,⟨2,25192,0x1001010121100,[.raw 2 0x1f7775f 27 0x13c0201963901963701962e062b01290a213c1e3c1d3c1003db13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4333.length) := [(2864,0,0),(5391,0,1),(5324,0,2),(5738,0,3),(5742,0,4),(5635,0,5),(5325,0,6),(5975,0,7),(5677,0,8),(5560,0,9),(5826,0,10),(5286,0,11),(5898,0,12),(2841,1,1),(5467,1,2),(5677,1,3),(6113,1,4),(5834,1,5),(4928,1,6),(6342,1,7),(5806,1,8),(5367,1,9),(5135,1,10),(6045,1,11),(5183,1,12),(0xc1a16,1,56),(0x1fd84b,1,57),(2537,2,2),(5904,2,3),(6528,2,4),(5989,2,5),(4495,2,6),(6471,2,7),(5941,2,8),(5412,2,9),(4966,2,10),(5422,2,11),(5390,2,12),(0x1a5383,3,3),(5320,3,4),(5591,3,5),(5745,3,6),(5759,3,7),(5571,3,8),(5442,3,9),(5880,3,10),(5896,3,11),(5760,3,12),(0x23bf0,3,47),(0x2e930e,3,54),(0xe66db,3,58),(0x293f75,3,60),(2391,4,4),(5428,4,5),(6449,4,6),(5361,4,7),(5436,4,8),(5424,4,9),(6020,4,10),(6870,4,11),(5326,4,12),(2807,5,5),(5796,5,6),(5658,5,7),(5634,5,8),(5513,5,9),(5684,5,10),(6139,5,11),(5477,5,12),(2140,6,6),(6908,6,7),(5806,6,8),(5615,6,9),(5453,6,10),(4999,6,11),(5739,6,12),(1820,6,34),(0x14cb2d,6,45),(0x7e9bb,6,51),(0x56be5,6,57),(2088,7,7),(5686,7,8),(6043,7,9),(5663,7,10),(5655,7,11),(5725,7,12),(2812,8,8),(5525,8,9),(5658,8,10),(6131,8,11),(5491,8,12),(2866,9,9),(6074,9,10),(5758,9,11),(5726,9,12),(2936,10,10),(4370,10,11),(6368,10,12),(2783,11,11),(4960,11,12),(0x30818e,11,35),(3194,12,12),(28650,14,14),(60139,14,57),(0xa2ff4,21,35),(0x1b3df,22,35),(34422,22,52),(32039,25,25),(56907,25,48),(0x22649,25,52),(65857,25,58),(46071,25,59),(0x2962b,26,35),(0x49d5c,27,35),(33482,30,56),(92090,31,58),(0x5acca,32,34),(0x2d2a7,32,45),(0x19228,32,56),(0x935ea,32,57),(0x64cc9,34,52),(0x92ae7,34,54),(0x11637c,34,55),(0x95a69,34,58),(0xe3789,34,60),(47092,35,38),(14811,35,40),(0x7cceb,35,45),(0x97610,35,46),(0x33adce,35,48),(0x940d6,35,50),(18960,35,56),(0xf62e3,35,58),(0x23418,39,52),(0x1ee36,39,58),(76914,43,47),(20328,43,52),(8559,43,53),(20622,43,58),(44408,43,59),(35231,43,60),(0x93db7,44,47),(0x121980,45,55),(0x98be7,45,57),(81465,45,58),(0xc9572,45,60),(0x16ef70,46,57),(0x2584e,47,47),(0x42971,47,56),(0x1be025,48,52),(0x152c45,48,55),(0x13c7f0,48,58),(0x19ffc,50,50),(26552,50,56),(11116,51,60),(0x5a8c2,52,55),(0x6ebde,52,56),(0x11f0e3,52,57),(0x22545,53,53),(0x805d5,54,56),(0x3a26d,54,57),(0x68434,56,60),(0x1335c9,57,58),(0x1c567b,57,60),(0x3aef2,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(557,![14,-26,-18,1,-17,-11,9,-1,-11,11,38,-40,39]),(2736,![16,6,22,28,-6,5,-15,-2,5,-40,-4,-8,18]),(40977,![1,-3,3,0,-1,0,1,3,0,2,-4,-1,0]),(562,![10,16,30,-6,-28,-7,40,-31,-7,2,14,20,1]),(316,![2,14,1,14,27,12,12,-40,12,21,-24,-35,4])]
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
theorem conclusion : AffineWireTree.Solves t4333 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4333

namespace W113Vega13.C08.N4334
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4334
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4334.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2288de46582bb69ff7a,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x25d57d4431ea55588f8,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x1b71329dcfb213403a,0x110211001011,[.raw 2 0x35f5f75 23 0xa3c053505340530041f02190218021014030f13013302]⟩,⟨2,0x5be3bf533d665472fa,0x1001200110100,[.raw 2 0x1f7f5df 23 0x133020a3c053505340530041f02190218021014030f13]⟩,⟨2,0x9129681b6e49527442,0x1101001210001,[.raw 2 0x177ddfd 25 0xa3b053a0f390535053405330f2d3c230612040e2815012702]⟩,⟨2,0x532baaa02aa1fea574,0x110201000011,[.raw 2 0x35fdff5 26 0x13c02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0xb4307e4408b10116ca,0x110101000012,[.raw 2 0x35ddff7 19 0x13c021938012b01283223141a14180a0e4b0f]⟩,⟨2,0x997c956dc4b2044a1e,0x1101001021011,[.raw 2 0x177df75 32 0x13a027d3b323704f13602ac34022a0329052601821f461e641901aa1806a017]⟩,⟨2,0x7af021781ef6cce9cc,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1b0d6a3fab4a8e7b12,0x1101201010001,[.raw 2 0x177ddfd 23 0x53a0f390535053405330f2d04140212040e1e13012702]⟩,⟨2,0x11f821150a7ef0458fa,0x120101010001,[.raw 2 0x37dddfd 13 0x193c012b01261907013b020304]⟩,⟨2,0x1cefe267be6ad2f5e1c,0x110010020111,[.raw 2 0x35f7fd5 10 0x1340202020106013502]⟩,⟨2,0x611339ff97a6fdae8,0x1020100111100,[.raw 2 0x1fdf55f 10 0x1360135013206013002]⟩,⟨2,0x4d55095338ef94e5c2,0x1001210110100,[.raw 2 0x1f775df 33 0x19391936323401913301260a1e261b30194e181410080f0a0e02a219013c020304]⟩,⟨2,0x12a21147b7e2acb28dc,0x1001010110012,[.raw 2 0x1f775f7 21 0xa3c053b053a05340a22021a041904180f11013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4334.length) := [(0x2ae68ad198d93fa00e,3,43),(0xa4e8ffbc48ecde617c,6,22),(0x7f685b2ee4d6b848810,9,25),(0xabada0db3697f0964d0,13,35),(0x3a29188764cea44590e,13,52),(0xa9c6e38f8b9ef96bcc6,13,60),(0xb9142a4f8b6777bd50,14,14),(0x338bd838d7ea75acb90,14,35),(0x178810cefd1270f648,14,43),(0x2ca6c38e38521df00d8,14,58),(0x429a5ba4b4c56d474fe,14,59),(0x39b6aab8d54513c64e0,16,35),(0xb53219d2f14eb0360,16,55),(0x9f0f8ac1639825a3b4,17,32),(0xf0110cf637b04458bc,17,57),(0x301eb0969001eefc83a,17,58),(0x5b860f5ccf90305c2,18,54),(0x95f2a69dd91d0caeb8,18,58),(0x1db151895669420e0dc,19,35),(0x37c51f7546931444f0,19,58),(0x1cba7e678912bfae3c2,20,52),(0xfed45abeb448f3e884,21,50),(0x12b796ac7eab8fa1bbe,21,58),(0x2792e06a770b60b34e0,22,25),(0x41a88c73559f6c9970,22,35),(0x3021ab0427f4b862d92,22,52),(0x1089ebdc081cb0c1a52,22,55),(0x35f76eb515b3083410,24,24),(0x1742aa8115c89ab9cbe,24,49),(0x25a55d8a7a985432fe,24,53),(0x7f9c7ce1a497208454,24,54),(0x48d1d1cdfcaa002642e,24,55),(0x3e185726ae7414bdc8,25,45),(0x174c8cd3cb514b3e3f6,25,48),(0x139b9030ff362cd9572,25,51),(0x20d85d065f418690834,25,52),(0x139d960bc93cc803cde,25,60),(0x3d60c0822164fd1900,26,35),(0x263cfff694ed801b2cc,28,35),(0x13c675f5d65fb539a5e,29,52),(0x138fc4dc6ed98900526,29,60),(0x7b9e072c8eae8c3be86,30,60),(0x248c1296b6896345e0a,31,50),(0x55cb8d84e43a262a102,31,54),(0x2b483b9ac330d8ca6d2,31,59),(0xf588ff4c8f1ee09ca0,32,34),(0x5938576a2a074ce7b64,32,35),(0xa75bd7b98e27be664a,32,45),(0x1da171b6ebd6aab4d08,32,50),(0xd41bc2b384b8366cd2,32,56),(0xfd93ba9e4ac872358c,33,50),(0x38ca9943d39e61b50,33,57),(0x241571047d5f786666c,33,60),(0xc303b51ea5339daa94,35,41),(0x768bf0c89d292251,38,43),(0x4146a74b147a811491,38,52),(0x876a1c01f76cb520ecb,39,50),(0xb6c50ade69e533bdc,40,52),(0x4b9f2b71c1cb5a6e95,42,54),(0xd3d016408c6657f821,43,47),(0x60eca62f64a990275d,43,52),(0x3abc40a8181ffee356,43,58),(0x15cb8ea3484b9969407,44,57),(0x8a0e6398a82e36b9ee1,45,55),(0x1544cfaaea4bfc81e91,46,52),(0x62c78d37f3f207e1f,46,57),(0x761b620f9d2e829b30b,46,60),(0x4c58095e349fe9419a,47,56),(0x907f493701cc79873d4,48,52),(0x7af760ab535802eacf0,50,50),(0x3e89627cf123129c9f,50,55),(0x5fab1b3fb183264fb58,52,55),(0x644f64ba76e7cfccd43,53,53),(0x25120ea03d0a13a386e,56,57),(0x5ba97863917c1bfa8c,57,58),(0x2853768247b45459bef,58,58),(0x5864de83111da37d0be,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 97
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
theorem conclusion : AffineWireTree.Solves t4334 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4334

namespace W113Vega13.C08.N4337
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4337
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4337.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xd2e63e43ecd9f465c190e,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x6a7ab7c8d007d9a3eaf2,0x121001011011,[.raw 2 0x377dd75 10 0x12e020304013a020c04]⟩,⟨2,0x48fa9fb454d2a7056068,0x1121001010011,[.raw 2 0x177ddf5 10 0x12e020c04013a020304]⟩,⟨2,0x27fa9662a2da4960fab8c,0x1101201010011,[.raw 2 0x177ddf5 12 0x12d020c020106013a020304]⟩,⟨2,0xa4617d9cfd7de75b54e8e,0x1002100110100,[.raw 2 0x1fdf5df 8 0x133020130020304]⟩,⟨2,0x65c4c30f335b6ff7e043c,0x1000120111100,[.raw 2 0x1fdf55f 25 0x53c0a3b0a3a05340a32052f0219081814060a031915013002]⟩,⟨2,0xbda9871b72954d23ef65a,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x52e072ad7b79a7c4be232,0x111001020011,[.raw 2 0x357dff5 25 0x12e02053c0a3b0a3a05340a32052f0219081814060a031915]⟩,⟨2,0x20cf1dd4de2649b2ebde2,0x110210000101,[.raw 2 0x35f7fdd 12 0x13a0132012d060135020104]⟩,⟨2,0xc9afa77ff121d7897476,0x110011021011,[.raw 2 0x35f5f75 12 0x13402060203020108013302]⟩,⟨2,0x1c1492e865f57af2cc24e,0x1120010001111,[.raw 2 0x17f7f55 10 0x13202013a0135012e06]⟩,⟨2,0xbbe6b5f90d645343c1128,0x110010020111,[.raw 2 0x35f7fd5 10 0x1340202020106013502]⟩,⟨2,0x1db9958961b2a2a0effd2,0x1101001210011,[.raw 2 0x177ddf5 14 0x12d0223020c020108013a020304]⟩,⟨2,0x9e89f3f8fa78e138b2ae6,0x100201010001,[.raw 2 0x37fddfd 22 0x13c02012902260a210a1f0a1a0a1642140a1301a511]⟩,⟨2,0xd622a16134392f988500,0x1001200110100,[.raw 2 0x1f7f5df 23 0x133020f3c053705310f30021f02190214041028031413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4337.length) := [(0x2ded1ea2ea46d65b0408,2,42),(0x5f717c3955f01f780e918,3,40),(0x59ca76416b0e474e8b6e2,3,41),(0x17ab629c45f9c8bcf875c,3,42),(0x44ab0c9d9487894e83768,3,43),(0xa2b30b563c5873809c7d0,13,52),(0xce112074b5f550c516afc,14,14),(0xa2436aab04f99e02bc638,14,16),(0x334c939b176262ca8616c,14,21),(0x12099261d54ca0f60be300,14,22),(0x1303de97f77ded03e4f62c,14,35),(0xa94499175d278f875c852,14,47),(0x90a02782671580331c5a0,16,31),(0x2a0184e51933f88489b4c,16,32),(0x1f04e5ebfeeb6eb42f07bc,16,35),(0x11c93149271e342f253818,16,52),(0xcc30b642ba04a4b97309c,16,55),(0xfeb3e64914376d23bcade,16,58),(0x12aefc9656dcc37a9922ec,16,59),(0x14b4e2f9965d25d6bff82,17,55),(0x17ee8b0e2c991aa99af726,17,59),(0x147f35c8a2592c1b382ae6,18,59),(0x145f2b3060b70ac684ebdc,19,46),(0x5d7c7bb0d8ddc38de0ec,20,43),(0x8fa2bf0145a204f89586c,20,54),(0xe062e4a25e0b2ca1b7618,20,60),(0x2d4732dc4143a1b2723b0,21,48),(0xb6f2d98da8f57b6b94a74,22,25),(0x7355b0307bed731813c8,22,26),(0xeab9fda1872a1746ed80,22,32),(0x15090f99400de3306cc1fe,22,52),(0x5449cecd7dece18c6512c,23,60),(0x975607be2c72eb3b2ef4,24,43),(0xcfcd186be45589e04ecbc,24,51),(0x13e38580fc43105963a622,24,53),(0x5862921c047b5753e2c0a,24,55),(0x11276d4cc369aec3486ed0,24,58),(0xc71305488d0ed57555bfe,24,60),(0xca2899de90e0d196f1604,25,45),(0x32b0ed2aba509fee8c8464,25,48),(0x18b7dd4fc51d58988b0382,25,52),(0x1bf812645b806caaadc1a4,26,59),(0x5a47e8d5374b8495d6b8,27,35),(0x55dc24657878a252d5dd0,27,48),(0x21f1324e5875fab99d4f5c,27,58),(0x63fcd83974bab47c442c8,27,60),(0x1c9b964cc25d9462e65954,29,46),(0x16fc6555c8bced2b5ce8a8,29,48),(0xa875a3bd94e1d94b94f46,30,56),(0x1454404d0bf3b95ec57878,31,59),(0x10be777a6e2cb607af422c,32,50),(0x2d0b6ab3480257fd33db0,32,56),(0x18ad7222ef204145bddfbc,33,34),(0x21fb116e98296efed7ff5c,33,35),(0x1758864c9b17100f6c2d98,33,60),(0x4edc3fd33fd977c93208,34,43),(0x306ae2540cac65c447aa2,35,38),(0x7c35273deb38448c889be,35,40),(0x54abb08d41f31f2b24d3c,35,41),(0x4bfba280d2976d02a7436,35,42),(0x65735ecb656d3232c3442,38,60),(0x56a68514361caf95b1fe3,39,58),(0x14431d233d08c21bcf67d,40,60),(0xfc726a916f90da9113d0,41,60),(0x6a22b5507943e7ba802ae,42,59),(0x725031cf12b5c89702755,42,60),(0xd82650c71386a0dd2bff,43,44),(0x125fc53ad9819f4f0df00,43,47),(0x141d44d913bb10408c302,43,53),(0x51dc7f6330f4d38232af,43,57),(0x8f83691f16e01bb18401f,43,60),(0x2cb1f25df1d6b2a974803,50,50),(0x3e7c59ea8a9f4c128ffb56,50,52),(0x5a19716ac1548443cc1b9,52,52),(0x2dfa97df0e4b7898420d60,52,55),(0x184dd242f0880ddb567e5d,53,53),(0x21a8ddda3c40c0305ba6d1,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4337 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4337

namespace W113Vega13.C08.N4340
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4340
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4340.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x7d7aceb9105f79ac378,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013e02]⟩,⟨2,0x802698b8b8423b3590c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13e02013502]⟩,⟨2,0x35079231a5996448c,0x1121001010011,[.raw 2 0x177ddf5 10 0x12e020c04013a020304]⟩,⟨2,0x532776d49e42a32aa0,0x1121001011011,[.raw 2 0x177dd75 10 0x1350132012e06013a02]⟩,⟨2,0x52078f04c2707de3788,0x121001011011,[.raw 2 0x377dd75 10 0x12e020304013a020c04]⟩,⟨2,0x6d23d67048f74e0c67e,0x1002100110100,[.raw 2 0x1fdf5df 8 0x133020130020304]⟩,⟨2,0xe675f818e58e6cb6528,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x6879356b48ba88b5ea2,0x1101001210011,[.raw 2 0x177ddf5 16 0x13b01390130022302090a013a020304]⟩,⟨2,0x460328eed5e272571ea,0x20110101100,[.raw 2 0x3fd775f 10 0x13a020304012e020c04]⟩,⟨2,0x5c89c54cc08b156fd4e,0x110210000111,[.raw 2 0x35f7fd5 17 0x13d013a02320130022d0127020d013502]⟩,⟨2,0x3563d50278a8c3f0aa,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xbbed2fdeb5accfa63c4,0x120101010001,[.raw 2 0x37dddfd 28 0x233a3c3923381e3705352334052f232e01280a200c1d019b17013c02]⟩,⟨2,0x423361ea18a9b1104dc,0x1010010200111,[.raw 2 0x1df7fd5 25 0xa3d0f3a0a3905370f32053014230219061602151e15012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4340.length) := [(0x41526e228aa0f87d8e8,1,43),(0x9ed94bf7e29b4b65caa,3,40),(0x175a04aab5ae1af036e,3,42),(0x2cb5ce76bff36ecd73d4,13,35),(0x1cad2cf0bcb28001783c,14,35),(0x6cf810fecb308deaabc,14,48),(0x4e01f4c107897a213fc,16,35),(0x1456b74f223cf2c130be,16,59),(0xc2ee7aa7852ce2eae12,17,57),(0x7fb4a5312ac563c75d4,17,61),(0xfbdb92f7c7c9136ced8,18,35),(0x28ccd855d7159e5a8d0,18,52),(0x2a93f28ea8b81f8bef92,18,59),(0x2a9c0c4b2ca0dce3bbac,19,35),(0x85f507891510ea447c,19,61),(0x314d6ebdee2ba2d7a82c,20,35),(0x9811fd2267c47e487e,20,43),(0x16570f3385a6a3f32ce2,20,55),(0x103bf5c1981dc8008008,22,35),(0xb6ce64d1212f8cfd91a,23,52),(0x1b7e703ed14ac9549f6,24,55),(0xb704e04c6c59ab2e2a2,24,56),(0x4e05576e6a9d7c56a48,24,61),(0x504c674551dcfa42118,25,34),(0xb04017f6927562e3c2,25,43),(0x882e298e37e4c24cdf4,25,45),(0x26e13b91df1a3ab6c9c6,25,48),(0x8a9b465e20ab2141e58,25,57),(0x93ed8bf9b03832b675c,25,61),(0x831d6096d6442df0318,26,61),(0x215ed418a35e73f51a5e,27,61),(0x448c414219e9cb637e,28,59),(0xd283508b3da47482c98,29,46),(0x1d553b2565e12747f2c,30,45),(0x2731ce13c9422b46b24,30,61),(0x2480a565d1cc49b37774,31,52),(0xaf275f07bb9b298aa80,31,59),(0x276c1802fb59930809d0,31,61),(0x1a7536baa61a3435b2de,31,62),(0x1104c1927323386def6a,32,44),(0x979bb7039a9b32791fc,32,45),(0x1a322f5712c4e255adc,32,58),(0x52fa99052272dcdab6c,32,59),(0x21f36ecaf5aaedcc826,33,52),(0xfaa1b46c875e91163c,33,59),(0xd7aceb0ba6fd1242fe,34,43),(0x132e0e728cb0e4b8338,35,40),(0x2959bc50d9776260ccb2,35,50),(0x3ec64f878d93c001ab4,35,57),(0x25d4a3a7fb89390844,39,55),(0x4c9a1d0ce6956fded,40,52),(0x157c6c45762b0882e1a,41,52),(0x184915a93e17e7d331,42,52),(0x1eb2222b15d4fe809e7,43,47),(0x17a0384b592f86bf261,43,48),(0x4cc346b69d10f304647,43,52),(0x2c6e163df0391e73aec,43,53),(0x77367b5e29e20fe59f,43,57),(0xc6385612af858b4401,43,61),(0x24fb054bacb3fd5f8c22,44,44),(0x179caebfc7406fd8d42c,44,45),(0x1ed259a3bfce6f7fd05a,44,55),(0x2426f984ca799a152a5a,44,58),(0x28568e03b588ea1b40c,44,61),(0x1f33b6442b3b07064ba3,45,62),(0x2c19663a66d450a7ee6b,46,48),(0x19528fbae2e4615bec74,46,50),(0x7a5e1cc8217acac65844,46,57),(0x7f2447275e21c66871f,47,47),(0xb4c33ec7b8752d2aefc,47,52),(0x606c2f751b48a44d05c5,48,48),(0x59790f6b21ef7d3a49a,50,50),(0xa316eb870f0a9b2eae0,52,55),(0x1d288419130fa55cd1ea,53,53),(0xa47917ac356be173c7b,53,55),(0x223bc71f7db948fa406,56,59),(0xea6dd517a9ead279967,56,62),(0x2fecd2fd5080e41c8395,58,58),(0xacb57f739e5a000ede6,58,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 100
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
theorem conclusion : AffineWireTree.Solves t4340 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4340

namespace W113Vega13.C08.N4341
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4341
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4341.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x9d7a0c562da0fe49d231c0,0x1002100110100,[.raw 2 0x1fdf5df 8 0x133020130020304]⟩,⟨2,0x1b7acec108b0d7f17093792,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x6740adbf3e16abffa12e52,0x1121001010011,[.raw 2 0x177ddf5 34 0x1a53e193d4637193646327d2f01dc2e012b28230c16600e140d02bb19013a020304]⟩,⟨2,0x10c67d2cf30ea9d40711406,0x1001200111000,[.raw 2 0x1f7f57f 28 0x13e02323d193a1939042b032a01263c1f1e1e1e1b0a0e140d01fa17]⟩,⟨2,0xac94e02b463e264d6ab4be,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13e020130020204]⟩,⟨2,0x10cd2f9e75815dfc2f7293a,0x1020100111100,[.raw 2 0x1fdf55f 10 0x1360135013206013002]⟩,⟨2,0x1cb7633698759737e380f38,0x1001010110012,[.raw 2 0x1f775f7 23 0x323e193d19343230012b012a141a14190a106413013802]⟩,⟨2,0x1ca96d046f12ec7fed71058,0x1001210110010,[.raw 2 0x1f775f7 29 0x2d3e2d3d053905370a344130041f041e081910180610020d3719013802]⟩,⟨2,0xb706bec9834493bce4f47c,0x110011020111,[.raw 2 0x35f5fd5 14 0x13b01340130020602020a013e02]⟩,⟨2,0x1283ace32324341525566b8,0x110211000111,[.raw 2 0x35f5fd5 28 0x323d193a1939042b032a01263c1f1e1e1e1b0a0e140d01fa17013e02]⟩,⟨2,0xe03b588d5ade944cbd2588,0x121001011011,[.raw 2 0x377dd75 10 0x12e020304013a020c04]⟩,⟨2,0x8541cad631b1a00cdf74cc,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x40a1d8446ecafd8d5fcfb2,0x1101001210001,[.raw 2 0x177ddfd 32 0x693e019b3932343233322e692d012a059e2314193c121411480e03cc19012702]⟩,⟨2,0x441459783a8bd6266e7b60,0x1101001210011,[.raw 2 0x177ddf5 31 0x53e0a3b053905320a30052e052d1e23021904130211020e1919013a020304]⟩,⟨2,0x9d28528b4fbdc2d6f11554,0x110210000111,[.raw 2 0x35f7fd5 17 0x13d013a02320130022d0127020d013502]⟩,⟨2,0xe522b1a7ba93871e3bb186,0x20100111100,[.raw 2 0x3fdf55f 10 0x1360203040130020c04]⟩,⟨2,0x8e33158bb0d03ea98d5cae,0x120101010001,[.raw 2 0x37dddfd 28 0x53e1e3a3c391e381e371e3405301e2e01280c200a1d019117013c02]⟩,⟨2,0x9a88f7d1ad4f7063ef2712,0x110201001101,[.raw 2 0x35fdf5d 29 0x138022d3e2d3d053905370a344130041f041e081910180610020d3719]⟩,⟨2,0x40840cc7dd97c6ceadfea0,0x1010010200111,[.raw 2 0x1df7fd5 25 0xa3d0f3a0a3905370f32053014230219061602151e15012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4341.length) := [(0x4536e4585fa8e69d09e9f4,3,40),(0x1ee00a69818a3498df3dce,3,42),(0xfb61c4cc6f015276feb3e8,13,14),(0x16dc50092c17270207f647c,14,14),(0x1bfd2d492a77b38577460,14,38),(0xb4868a1037fb8e0f65387a,14,46),(0x48679c9c71bb78c85af7538,15,35),(0x14cffcbc189ef06b55bbfd4,16,59),(0x507da956126a76f42fb88,17,17),(0x3ffa01c163a4752d52c310,17,59),(0x2acd1dd113c9d6a1d534384,17,61),(0x8322cb8606d84bac214020,17,62),(0x2d7fb87bdf612ad2b860978,18,59),(0x3e506a8cacac1f09abd7cd2,21,52),(0x12474a0e4a0043c858f1bac,22,25),(0x64a75cc4f98d3bee20fe4,22,43),(0x471623433cf5c4fd2f4baea,22,59),(0x1ddbf327d9b7c023f390a6,23,62),(0x159bab0b07dea09859e5fbc,24,56),(0x31b626801eac6a62bd00968,24,58),(0x55f7c62431109c4cf1fddd2,24,61),(0x4c5297ec591fc7b40fe9f8,25,25),(0x2a9b6d464a9633ad247708,25,42),(0x5573358cc0f66fbf3e47194,25,48),(0xab70848e4c680c89ec5b84,25,55),(0x11f2a659ccf4f99c16435b8,25,57),(0x5216a1612697f9ef6509eac,25,62),(0x46a78317076a73aa715b66,26,57),(0x4d345e9d9900f903c8f42c2,27,58),(0xa3bbbaff444479b1f6fa4,29,32),(0x2c7b4660eb2503e0716d18c,29,45),(0x114029ca663892fc8c633d0,29,46),(0xc8b8fd2eea4d65239196,29,48),(0x158b0ebd244a9b14c72e98,30,52),(0x926e080117eaeb418a0f64,30,57),(0x9f6049ffce6a6f96d66112,30,58),(0xd32a0a1e5677c7ee08f890,30,61),(0x6af8745f325be7f93eb6294,31,52),(0x66a96b7bb3504bb41480ae8,31,58),(0x645f01c4e8d526bad5218,32,32),(0x1da4447b1a3b0fd91974e4,32,33),(0x6e8cb4c89d97781a198fe5e,32,56),(0x2c0d0168dd8075e1c305bb0,32,57),(0x1514faa9bc3a14d84093728,32,61),(0x2396b2b903066f68f2d8b0e,33,47),(0x2454ecd43d13e4cefdec216,33,57),(0x2c70662a7624b1227a63b9e,35,38),(0x4ce0242f87c57168dad778,35,40),(0x650032e8980d3249a8e110,35,41),(0x153072d21a9dbf7563a83ce,35,42),(0x210bc2758dde6fc10fa0c56,35,43),(0x260fd010d2fbd198c2148e,38,52),(0x26f17a19a6967f640ae417,38,55),(0x2a0ee691f8686c3f2df204,38,56),(0x2217d53e0f7891ed2c7db1,38,57),(0x27670017d63d759c5278483,38,62),(0x188c11135c5479908414214,39,58),(0x4c57e916847df6e567f38b,41,52),(0x195251e787418f6ba6ab9,41,55),(0x478e1b4071e072d5dcffa7,42,59),(0x4bc566eb2cf0d4782c4ffc,43,47),(0x21e8a030a0dd91b207c4d7,43,50),(0x81f6f7199990591e98b1a8,43,52),(0x7dbb6d51a9a7ebe291ad21,43,56),(0x4c47bae8b2f1f1632f5e78,43,57),(0x28487c0f635ee718e22788,43,58),(0x1a002afb5a3c06c331b836d,43,62),(0x1ab228d2a53e23f5a574c1,44,45),(0x41c023adee8a74e9936432d,45,45),(0x29ed0e0d2c877d98c4760f5,46,46),(0x455eeef8ce1d379df43e6a7,50,50),(0x1dd0435852d06a02563764e,55,55),(0x1e56d4ce67741492b2e84cf,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4341 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4341

namespace W113Vega13.C08.N4343
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4343.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x8ed3f8dc32f3f0a66,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0xccc71eada18b1276,0x1121001010011,[.raw 2 0x177ddf5 10 0x12e020c04013a020304]⟩,⟨2,0x26051f2969be4332,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xfe1dfdb520ff9440,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x1392c9fd37e8fed52,0x1001201111000,[.raw 2 0x1f7d57f 14 0x13502013b013a01320130012d0a]⟩,⟨2,0x46ec843892bc41450,0x1101021010011,[.raw 2 0x177ddf5 14 0x13e013b0139023008013a020304]⟩,⟨2,0x42f53523da390e31a,0x110210000111,[.raw 2 0x35f7fd5 14 0x13b013a01320130012d0a013502]⟩,⟨2,0x7929731a00ebd5158,0x120101010001,[.raw 2 0x37dddfd 31 0x643d01e1394b380196376436019634192f032a022832203c1d04d817013c02]⟩,⟨2,0x6634097e6e43cc24,0x110101020001,[.raw 2 0x35ddffd 35 0x643d01e1394b380196376436019634192f032a022832203c1d04d817013e013b013006]⟩,⟨2,0x1bf9180a9a4a5b3b6,0x1001010121100,[.raw 2 0x1f7775f 27 0x13e0201963901963701962e062b01290a213c1e3c1d3c1003db13]⟩,⟨2,0x6b2b66783be2d37e,0x1120010001111,[.raw 2 0x17f7f55 10 0x13202013a0135012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4343.length) := [(0x17e04678410316c06,6,45),(0x8274c923527ea3084,13,35),(0x1101fdc1f0c83b9238,14,35),(0x6c92e469694b0bd2c,14,48),(0x892e0b7f78069748,14,61),(0xb5c54166090f8ff4e,15,59),(0x59039f7c9ce5f4eb6,15,61),(0x1cd3b99b1236ba4cc,16,35),(0x2c51e082f05f47686,16,55),(0xf6d377838044ae54e,16,59),(0x113751e9a9abbdeba,16,61),(0x577b0c24ee0e07300,18,35),(0x2933a66814946917c,18,52),(0x134c1f8a56d9a091bc,19,35),(0xa60cb52adbc1174a,21,61),(0xd991786cfe7737868,22,35),(0x9437ff18ff56fa52,22,60),(0x684964a3b7e7aa510,22,62),(0xa84acd05704cccf4,25,25),(0x4e5bf7ac451f2c116,25,45),(0x3599885589e372d2,25,48),(0x233d6be3e53e8c0f4,25,52),(0x26a009354abb119d0,25,62),(0x61048bbdb8e853818,26,35),(0xee0f72d355dc371f6,27,59),(0x992d00479b2f59d0c,29,35),(0x6ae201ee61a1e6510,29,46),(0x19d605c1f1ab87b3ac,30,35),(0x122845646484e32f3e,30,45),(0x86cd1d3a76c489814,30,48),(0xb9a667296e9e14c8,31,31),(0x608e941030e7763a8,31,50),(0x63cb71d871eb8ba3e,31,57),(0xee34fbc1c163410fe,31,59),(0x7df91351dbf748b98,32,44),(0x431c205bf40193ab4,32,45),(0x88b3fc97e92b2efbe,32,59),(0x32fd13bdaa76909d0,33,35),(0x618d290900a54a4f4,33,57),(0x115a2174dd6df649aa,34,46),(0x195ada772ecd2a83d6,34,52),(0x15d29ea10ca07f92d2,34,55),(0x4b41638427d292afe,34,62),(0x1571d42476a98326a2,35,46),(0x5c1a381216b5de31f4,35,50),(0xb3031624706e71b40,39,52),(0xf8efebc9165d4951,40,59),(0x7a366991de6a438e,42,59),(0xb81440b6c6e99bae,43,44),(0xfa052d3ae337adb1,43,48),(0x127f0ba7b3f9146ee,43,52),(0x1c9d694d734849819,43,59),(0xc1902d0d0af1745d,43,61),(0x830858697ceac53f,43,62),(0x11c06e0229f2ffe5c,44,44),(0x984e63943d7fe3c1,44,45),(0x5945c00d0742808e4,44,57),(0xabe7ae312c3cb6f9,45,45),(0x726a9b4e032297be9,45,47),(0xa86248c294e171ec1,45,59),(0xfd33b72d5cf79add9,45,62),(0x1f74b2b1048289f18d,46,48),(0x2f7d7683e76ac637b3,46,53),(0x5fd0b2c6300e1795de,46,57),(0x35ef2fe5bef47cf9a,47,52),(0x41ea124de3eca97868,48,48),(0x49db9cc9a3ec8c7627,48,52),(0x1dc5b94a68c66eb124,49,61),(0x483baafa857a15d9b,50,50),(0x4368b600109b28be6,50,56),(0x4bb2afa0bf29efea2,52,55),(0x24efd2a95c87286904,52,57),(0xdbc65f7d633b7a747,52,59),(0x40d58782875100854,52,61),(0x6c5e2ce01e7713241,53,53),(0xadf2f0ff42c499fb4,53,62),(0x19b124cebf33fbfe77,54,61),(0x13f0eaaa1ca077b3e2,57,57),(0x407dd26507a355fe4c,57,62),(0x14c54e02447ece0247,58,58),(0x7d42afb31ca71964a,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 92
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
theorem conclusion : AffineWireTree.Solves t4343 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4343

namespace W113Vega13.C08.N4344
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4344.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x131ccebcc29272c5be50,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x34eb90c820c0eb72d3be,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x474829ba5feb7bfbd8,0x110011020011,[.raw 2 0x35f5ff5 14 0x13b013401300206080133020304]⟩,⟨2,0x70872c16f874b05caa0,0x1121001010011,[.raw 2 0x177ddf5 10 0x12e020c04013a020304]⟩,⟨2,0xa39fb9085beb4ed8e36,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xca91eaaaaf9ae5ac40c,0x110210000111,[.raw 2 0x35f7fd5 14 0x13b013a01320130012d0a013502]⟩,⟨2,0x263f1798a757e7371710,0x110101000012,[.raw 2 0x35ddff7 34 0x13e0202c53d7d3201c8311a2b082a032601fa2301f01a019618321501821107cf17]⟩,⟨2,0x64e55bd4cb467c0376e,0x1020100110100,[.raw 2 0x1fdf5df 10 0x136020c040130020304]⟩,⟨2,0x8efd3d7c20c0958f380,0x1001201111000,[.raw 2 0x1f7d57f 14 0x13502013b013a01320130012d0a]⟩,⟨2,0x886ffc44f22ef92fb8e,0x1101001210011,[.raw 2 0x177ddf5 16 0x13b0130012d0223020c0a013a020304]⟩,⟨2,0x2e546bca1c92521bd1c,0x120101010001,[.raw 2 0x37dddfd 11 0x193e012b01261907013c02]⟩,⟨2,0x2b673ed5785382d46ee,0x1120010001111,[.raw 2 0x17f7f55 10 0x13202013a0135012e06]⟩,⟨2,0xd948bb73e133f0ec0ba,0x110010020111,[.raw 2 0x35f7fd5 12 0x13b01340130020208013502]⟩,⟨2,0x8bd5dbb75237eecd944,0x1001010110102,[.raw 2 0x1f775df 23 0xd2b072a012602ac230a1a78183c0e02c50f013e020304]⟩,⟨2,0x1bfc635e5157bdb97c8,0x1010010200111,[.raw 2 0x1df7fd5 25 0x53e053b0a3a053905360a320a2304190416020e1415012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4344.length) := [(0x984c0b8cd5ebf171402,3,38),(0x3d2c87e15e0148906c8,3,40),(0x1383682f10e9694737c6,3,43),(0x39ca9519e810c210b0e4,6,22),(0x8d409671314e068c5af4,13,35),(0x2eac5d6b21489d07b52a,13,46),(0x1a89059c43278e633a24,13,52),(0x1e466580c42e3de3d72e,13,61),(0x2a01f25b4d9c39dfe048,13,62),(0xbc602faad6d026503dc,14,14),(0x5c43ad94167bd16b5b4,14,25),(0x30af6ca0cbd2de3f0bb4,14,35),(0x9b1e6a0cb2dbbf0697c,14,50),(0x28677c986225a26ac0ce,15,59),(0x5af8b14b1cc4343cc00,16,32),(0x1083a2fee0e41b264e8,16,33),(0xa07ce1a2f2375c09ae48,16,35),(0x36f39c6b340dbc31c,16,43),(0x204b5789bb24928adf4a,16,55),(0x14d1ddb22a2db2580740,17,32),(0xa5d260d859c95a3a56e,17,53),(0xca5cebb43bfd820d31c,17,56),(0x123da418f00290b0d620,17,57),(0x7290f0726369532ec97c,17,59),(0x1bd39446dae90fba92ce,17,62),(0xfcedcbe09ec810b75d4,19,46),(0xa64fc744c2ea622c320,22,25),(0x2812906e9776bd1f5e0a,22,52),(0x348b077d01f102c2e410,22,59),(0x127cf3c276ff0561820,24,43),(0x2b34d696457019c40f4,24,54),(0x31c18222e0ab41a8c464,24,55),(0x15ffaa85260a4e4fe430,24,58),(0x5dd019b58a5bdf89270a,25,46),(0x1fe08338d398d83b38cc,25,51),(0xdcb7928e60773c20e6c,25,52),(0xbc681abc4bc83e0a2a,25,62),(0x9cf8356214529b04c50c,26,35),(0x54683eecfd2f5521be6,26,59),(0x1bb52c3deec2c188574,27,35),(0x5eccf1750296b971b8a,27,62),(0x148e70b67d60da477ae8,29,52),(0x73bdb23dceb1f02ea9e0,29,62),(0x35fa7e7d1f89318e232a,30,52),(0x71cd0a50f852e7f9baa6,30,62),(0x54b37e3dcd2017e323da,31,58),(0x707529f8b55dea1d08e8,31,59),(0x11a1b4624352b602aee8,32,34),(0x7dff8377315c5f39be2,32,44),(0x4623a03de662d4c910c,32,45),(0x17f52b9aa8e04d4a8ea,32,50),(0x3360366d038d2bd933b4,32,51),(0x40be706559236ab6f092,32,61),(0xc71984376c172973ea8,33,34),(0x5c43fb53c998e4a91e5c,33,35),(0xdd1da56d79905560c3a,33,50),(0x1f439f1ebcf7fadd8cac,33,62),(0x1796c94528458000fc8,34,43),(0x4287cc4750e5360b08e,35,40),(0xf71448769b0a6ff1d74,35,42),(0x584c1fd64f76256db3,38,59),(0x3d8058e8a86c7a2963a,38,62),(0x49a0074de8c0b31bb4,40,59),(0x5456e13ed7cc9a7e216,41,52),(0x12d8f6c4e931344f387,42,59),(0x5dffd0192bdcc0084ca,43,47),(0x59e742c6d2a2bd2b7e6,43,52),(0x39b9802d00423987a52,43,53),(0x199b5e3b0c6f2d9be5,43,61),(0x913deb247b1a3c37e70,43,62),(0x1ddd49ed70dfe88451a0,46,47),(0x1cd58f5409adb17c2543,48,48),(0x8c95a47ffe7445af677b,50,50),(0x328a1402ee28994bae73,50,55),(0x31977f983b74be982462,52,55),(0x4ac4f8d9be1721f4bda1,53,53),(0x52da907934bad52c1a63,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4344 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4344

namespace W113Vega13.C08.N4346
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4346
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4346.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3beef,0x1121001010011,[.raw 2 0x177ddf5 10 0x12e020c04013a020304]⟩,⟨2,40589,0x112011000001,[.raw 2 0x35f5ffd 10 0x13b0201330203020106]⟩,⟨2,0x1e5c6,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x42b95,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,18257,0x112011001011,[.raw 2 0x35f5f75 8 0x130020304013302]⟩,⟨2,64662,0x110201001001,[.raw 2 0x35fdf7d 34 0x13c020a390a37283401a033012b1a1e1a1b221944181610080e0e0d03900101f51b]⟩,⟨2,0x18dc3,0x110201001011,[.raw 2 0x35fdf75 31 0x13c020104053a05390a342833041e081b0a1912180210040f020e020d4619]⟩,⟨2,16607,0x1001201111000,[.raw 2 0x1f7d57f 12 0x13502013a0132012d020108]⟩,⟨2,33482,0x110210000111,[.raw 2 0x35f7fd5 12 0x13a0132012d020108013502]⟩,⟨2,6907,0x1101001210011,[.raw 2 0x177ddf5 14 0x12d0223020c020108013a020304]⟩,⟨2,5386,0x1001010110102,[.raw 2 0x1f775df 23 0xd2b072a012602ac230a1a78183c0e02c50f013c020104]⟩,⟨2,69138,0x1001010110112,[.raw 2 0x1f775d7 34 0x7d367d34029333062b012a3c1e321b028e1a641932133210640e0a0d06a01b013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4346.length) := [(3407,0,0),(6715,0,1),(6370,0,2),(5532,0,3),(6573,0,4),(6616,0,5),(6238,0,6),(6906,0,7),(6644,0,8),(6487,0,9),(6978,0,10),(7729,0,11),(4658,0,12),(3356,1,1),(6661,1,2),(0x6d7ff6,1,3),(6694,1,4),(6645,1,5),(6692,1,6),(6664,1,7),(6693,1,8),(6659,1,9),(6675,1,10),(6687,1,11),(0xb3664,1,12),(0x25ea43,1,14),(0x5ffa6,1,16),(0xadf35,1,20),(0xab217,1,32),(0x300430,1,46),(0x4a70e,1,50),(0x380e01,1,60),(4676,2,2),(5428,2,3),(4973,2,4),(5932,2,5),(7548,2,6),(6504,2,7),(5912,2,8),(6289,2,9),(8278,2,10),(7807,2,11),(7875,2,12),(0x563ce,2,35),(0x6bc80,2,60),(3269,3,3),(6251,3,4),(6955,3,5),(7238,3,6),(6990,3,7),(6915,3,8),(6987,3,9),(7840,3,10),(7957,3,11),(3287,3,12),(38067,3,43),(0x79767,3,47),(0x2189fe,3,51),(0x10869a,3,53),(0x20c69e,3,57),(0xacc12,3,60),(3846,4,4),(7340,4,5),(6289,4,6),(7441,4,7),(7342,4,8),(6730,4,9),(5221,4,10),(5876,4,11),(6351,4,12),(2970,5,5),(7617,5,6),(7100,5,7),(5943,5,8),(7592,5,9),(6746,5,10),(6638,5,11),(7599,5,12),(3132,6,6),(6136,6,7),(7603,6,8),(5837,6,9),(6270,6,10),(6231,6,11),(6978,6,12),(0x5cd374,6,51),(0x2e5e52,6,60),(3354,7,7),(7098,7,8),(6077,7,9),(5756,7,10),(6163,7,11),(6662,7,12),(2971,8,8),(7586,8,9),(6738,8,10),(6640,8,11),(7602,8,12),(3416,9,9),(5891,9,10),(6014,9,11),(6599,9,12),(0x15795e,9,57),(4043,10,10),(6941,10,11),(6005,10,12),(2781,11,11),(8134,11,12),(3161,12,12),(0x361a5,12,25),(81124,12,43),(0x84faf,12,57),(0x2916f,14,60),(0x4408a,16,55),(18734,20,43),(0x3873b,21,35),(0x3e4e2,24,55),(0x562c3,25,35),(0xf8432,25,46),(0x3269c,25,50),(0x1b1a5,25,52),(61335,26,47),(0x2ec5f,30,35),(1609,30,54),(0x6a8d5,30,60),(0x2cc03,31,54),(0x1a6e4,32,35),(36020,32,60),(0xd758f,33,35),(0x86b5c,33,60),(62169,35,38),(12466,35,40),(82311,35,41),(0x2a922,35,44),(0x314687,35,48),(0x1c2a82,35,50),(0x96d5a,35,56),(37202,43,47),(65151,43,51),(12563,43,53),(0x32c0d,45,47),(0xdf4bd,45,55),(1007,46,47),(0x120a20,46,52),(0x200fd1,46,57),(0xa452a,47,51),(0x133ead,48,55),(0x726ec,50,52),(0x7d92c,50,57),(71899,50,58),(0x21368,50,60),(0x229ba,51,55),(25840,51,57),(0x28ab4,52,57),(0xcab2e,52,59),(0x1cde87,52,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(630,![19,0,40,-10,-16,17,-2,-10,17,-21,-31,-7,-25]),(193,![33,0,-10,37,2,1,-26,5,1,-22,-5,-40,33]),(32615,![3,0,-1,-4,-4,-1,2,2,-1,1,1,-3,1]),(371,![29,0,-8,-40,-36,-11,22,21,-11,15,8,-28,7]),(4124,![4,0,-7,-2,-2,-14,7,-18,-14,40,10,6,11]),(649,![28,0,14,40,6,-1,-10,-16,-1,-2,-17,-29,25]),(712,![12,0,-21,6,-5,-17,1,40,-17,-2,8,-8,11]),(768,![20,0,40,-24,-24,-13,-10,-2,-13,-16,18,9,14]),(735,![9,0,-18,10,13,-36,26,1,-36,40,21,7,32]),(251,![31,0,-40,9,24,-2,-24,14,-2,-1,-21,-22,-10]),(55607,![1,0,4,3,2,-1,-4,0,-1,-3,-1,1,4]),(951,![13,0,-1,40,-18,-7,-4,-7,-7,-7,33,4,-35])]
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
theorem conclusion : AffineWireTree.Solves t4346 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4346

namespace W113Vega13.C08.N4351
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4351
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4351.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x531867dbda556b5ccafc0c,0x1101021010001,[.raw 2 0x177ddfd 12 0x13c013b0139020308012702]⟩,⟨2,0x1b3258c6d9535a96ee16012,0x1121001010011,[.raw 2 0x177ddf5 10 0x12e020c04013a020304]⟩,⟨2,0x24616d66569943a93e74460,0x1001010110002,[.raw 2 0x1f775ff 28 0x6440323b3234012b012a0a1a1e191e180a17141001c815013d020304]⟩,⟨2,0x62bb649971db539dc07d68,0x1001010111002,[.raw 2 0x1f7757f 23 0xa40053b0534021a02190218021702101e031413013d02]⟩,⟨2,0x120e6804ac201f2955ddfbc,0x112011000001,[.raw 2 0x35f5ffd 10 0x13b0201330203020106]⟩,⟨2,0x1615890ac3fe4d11668fc94,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1b7f9f5333e8ddda80a0e90,0x1001010110200,[.raw 2 0x1f775ff 8 0x13f02013d020304]⟩,⟨2,0x89fc1b2d3c3b0a913b909e,0x1001010110210,[.raw 2 0x1f775f7 6 0x13c02013802]⟩,⟨2,0x622e634b3441019217abee,0x1001010120100,[.raw 2 0x1f777df 29 0x13f02053e283728302d2f022b1421021e161d0219141001b403018c17]⟩,⟨2,0x72a61a4780d177ffc4732,0x1001010121100,[.raw 2 0x1f7775f 29 0x13f02030401963901963701962e062b01290a213c1e3c1d3c1003db13]⟩,⟨2,0x9e0e38bed99d5aae7dbef8,0x1001020110110,[.raw 2 0x1f7f5d7 10 0x13c02013b0224020306]⟩,⟨2,0x28179644ad69b6288f6200c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13f0224020306013002]⟩,⟨2,0x1b7fa5a42dfae5f8cad092,0x1000120111110,[.raw 2 0x1fdf557 10 0x13c0224020306013b02]⟩,⟨2,0xbf98e87d33864d8331ae40,0x110101020011,[.raw 2 0x35ddff5 29 0x1963901963701962e062b01290a213c1e3c1d3c1003db13013f020304]⟩,⟨2,0x1036219bee3675e10228e8e,0x110011020011,[.raw 2 0x35f5ff5 12 0x13402060201060133020304]⟩,⟨2,0x46f4612a389784177f1662,0x110211001011,[.raw 2 0x35f5f75 10 0x1300224020306013302]⟩,⟨2,0x22c02f5454bc1a2c694932,0x1101110002,[.raw 2 0x3f5d5ff 12 0x140012d0127020608013202]⟩,⟨2,0x1bf4ea7164c3b183fbcfc,0x1021011001001,[.raw 2 0x1f75f7d 10 0x13e020136020b020106]⟩,⟨2,0x3bcd82ac37f8b5b86ff7ee,0x110010020111,[.raw 2 0x35f7fd5 12 0x13d013c0134020308013502]⟩,⟨2,0xe0b0d2518cad5c0a971444,0x110210000111,[.raw 2 0x35f7fd5 12 0x13a0132012d020108013502]⟩,⟨2,0xacfe62b512e3f7a41a999a,0x20110101100,[.raw 2 0x3fd775f 10 0x13a020304012e020c04]⟩,⟨2,0x18ad21724c6aee82505952a,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1400206040127020b04]⟩,⟨2,0x9381c0c109818af4137afe,0x1100101211000,[.raw 2 0x17ddd7f 12 0x12f02014001300127020208]⟩,⟨2,0x1528253199df5c23d3c77e,0x110101001102,[.raw 2 0x35ddf5f 21 0x1380205400534052d021a0419021402100a010f11]⟩,⟨2,0x1b7e29e1f2055e09297da1e,0x1001000110002,[.raw 2 0x1f7f5ff 29 0x14002012a0229022801261e2101841f0a1e1e1a0a140a110a0e02ca17]⟩,⟨2,0xf9ab9b8aa6e3ce51ef588,0x1020100111100,[.raw 2 0x1fdf55f 10 0x1360135013206013002]⟩,⟨2,0x561882c333953ee5b0c0ee,0x110010200111,[.raw 2 0x35f7fd5 14 0x13a0132012d022302010a013502]⟩,⟨2,0x1614fe343fcc70d83604532,0x120100110100,[.raw 2 0x37df5df 10 0x136020b04013e020104]⟩,⟨2,0x6cc638b1891b6ae8416024,0x1110010001112,[.raw 2 0x15f7f57 12 0x132020140012d0127020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4351.length) := [(0x2a5ff536f472c132b11078,1,38),(0x8393c54695fa94daa04326,1,42),(0x3edb5411e73260efb4f518,3,38),(0x9922a8aa8d715915c0d1bc,3,41),(0x82479fced6cc04c1e682cc0,13,46),(0x1280d2e5c2d530e3c69d89c,14,14),(0x15383803a00e86ad1b884,14,22),(0x1027fd1bff459ffdd3a0314,14,31),(0x1444d6422f44b23a7aedde,14,56),(0x31837d2cfa8660b457c8c2a,14,62),(0x17f2e912f529cb4f91df99c,16,16),(0x5f74f21989cf560fea59ec,16,43),(0x21d031a48d7a07bf82e3c10,16,50),(0xd4f6a9b956c5a2517bc520,16,52),(0x10f9397f4f6a10b6e5bb7be,16,54),(0x1e0760560974f36ac694810,17,17),(0xa0b0b9e9809e3f6d8ee7c4,17,32),(0x18fb9aef8978b23dfe8dfc,17,43),(0x341e030ad2f24247f8a40e,17,47),(0x33fa74950a2a7f1f248ac26,17,55),(0x3de48cc77bc43304531569e,17,60),(0x6643b1e923127dafcf6a3c,18,60),(0x1f4de5271a2fc832f732b3a,19,60),(0x1763cb9cfc7ed64c16b4484,20,25),(0x64e8bbf7840ae8d3b858c,20,55),(0x521699427417d9b29cdd56,22,57),(0x6f0e31c877b597944d34c8,24,24),(0x4cbeae90b912abafec084fe,24,53),(0xa4e79987da0b92728b08ec,25,44),(0x1f0910f9ef662ff52c2e052,25,59),(0x8bc1259f20a6fb4b95ee542,25,64),(0x37bef5aa9be95aa3774e958,26,64),(0xde6782dd13355010ee77fe,27,55),(0xfaa375986097b97d00e79c,29,32),(0x80cca3c3e60f88b08e056a,29,46),(0x154e7b26fa84166b5799888,29,47),(0xa64e418afdaf919114a244,29,53),(0xb1bf44942ebd985ac1be88,29,55),(0x1ec9674a9b3a687428138ca,30,52),(0x58fb63dc6cdba9334a793fc,30,58),(0x33819dbdfd212b94346f32e,30,59),(0x2f0bb6b4152407665faa4a0,30,63),(0x1a3867a0c74ef5ea592533c,31,58),(0x64111247074649c77df276a,31,62),(0x1aa53657575e52ad687a808,32,44),(0x111f058562d979533c91bf4,32,46),(0x4fdf2d33392ef31a2aa26f0,32,47),(0x21baa404ffe5d5421d9b4ca,32,52),(0x7e4f1fb98574267bbb07622,33,57),(0x9ad8e4a6ee9a83dac83c4,35,38),(0x26276dc67c16f9107af446,35,42),(0x51917d5a5d20fb6f31ef86,38,47),(0x26faa073d878b604e9ecd5c,38,64),(0x64b0fc850469734fee323,40,52),(0xec0b53c346918fa2c7bed8,41,64),(0x26d87c4ecb0055b4c99e20,42,60),(0x17a89aef80067bbd6fd6f,43,44),(0x1a2f6e843ad2d9366e9115,43,45),(0x1c97e7553a36584525998bb,43,64),(0x25dc0beeb7b34d2d6f74f94,45,55),(0x572b9f97cf72638d30153f2,50,50),(0x8eeca55855d89eeb5bc07af,58,58),(0x150e714e988daf865c18533,62,62)]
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
theorem conclusion : AffineWireTree.Solves t4351 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4351

namespace W113Vega13.C08.N4353
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4353
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4353.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,90695,0x2110010001111,[.raw 2 0x35f7f55 6 0x13202014102]⟩,⟨2,0x18dee,0x110210001111,[.raw 2 0x35f7f55 10 0x132012d012706014102]⟩,⟨2,35329,0x1121001010011,[.raw 2 0x177ddf5 10 0x12e020c04013a020304]⟩,⟨2,0x18f13,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,21345,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,54659,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,2423,0x112011000001,[.raw 2 0x35f5ffd 10 0x13b0201330203020106]⟩,⟨2,0x1cfb3,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x14102013202]⟩,⟨2,40808,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,38650,0x120100110100,[.raw 2 0x37df5df 10 0x136020b04013e020104]⟩,⟨2,0x2b0e1,0x110101020001,[.raw 2 0x35ddffd 30 0x283b733941385a3728365a340f2f012a02281e20241d02e817013c020304]⟩,⟨2,0x1b018,0x1001010121100,[.raw 2 0x1f7775f 29 0x13f02030401963901963701962e062b01290a213c1e3c1d3c1003db13]⟩,⟨2,4482,0x110101000211,[.raw 2 0x35ddff5 8 0x13d02013f020304]⟩,⟨2,7159,0x110101001201,[.raw 2 0x35ddf7d 6 0x13802013c02]⟩,⟨2,94739,0x1101021010011,[.raw 2 0x177ddf5 14 0x13c01390130020308013a020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4353.length) := [(4242,0,0),(6609,0,1),(5368,0,2),(6408,0,3),(5888,0,4),(5274,0,5),(7033,0,6),(7244,0,7),(5256,0,8),(6725,0,9),(7061,0,10),(6921,0,11),(7713,0,12),(3271,1,1),(6545,1,2),(6568,1,3),(6656,1,4),(6562,1,5),(6574,1,6),(6529,1,7),(6568,1,8),(6560,1,9),(6552,1,10),(6550,1,11),(6554,1,12),(0x59de9,1,14),(0x39916,1,19),(27147,1,42),(0x1fc921,1,50),(0x132a3a,1,51),(35553,1,57),(0x2a5cb,1,60),(0xe8f05,1,61),(3465,2,2),(6605,2,3),(6288,2,4),(7463,2,5),(7115,2,6),(6222,2,7),(7465,2,8),(6411,2,9),(6909,2,10),(5781,2,11),(5969,2,12),(0x134f81,2,35),(3304,3,3),(6910,3,4),(6690,3,5),(6364,3,6),(6596,3,7),(6708,3,8),(6655,3,9),(6392,3,10),(0x399f20,3,11),(6263,3,12),(77709,3,14),(0x31e4b,3,32),(0xfbcb2,3,46),(0x1d026f,3,47),(0xd1717,3,54),(0x1c63e6,3,57),(0x1e78a,3,61),(0x18b778,3,63),(0x11e7d3,3,64),(3954,4,4),(6740,4,5),(5355,4,6),(7506,4,7),(6710,4,8),(7175,4,9),(5501,4,10),(6195,4,11),(5867,4,12),(3824,5,5),(6293,5,6),(6020,5,7),(7644,5,8),(5915,5,9),(6531,5,10),(6455,5,11),(5541,5,12),(3687,6,6),(5393,6,7),(6297,6,8),(6500,6,9),(7712,6,10),(7136,6,11),(7932,6,12),(3382,7,7),(6032,7,8),(6799,7,9),(6165,7,10),(7183,7,11),(7083,7,12),(3820,8,8),(5929,8,9),(6551,8,10),(6467,8,11),(5559,8,12),(4280,9,9),(6224,9,10),(6106,9,11),(6870,9,12),(0x27a380,9,35),(3578,10,10),(6554,10,11),(6316,10,12),(3191,11,11),(6892,11,12),(4335,12,12),(7745,16,43),(0x20e66,22,52),(0x1a705,25,65),(0x3d0b6c,34,35),(0x9f675,34,52),(0x1621b7,34,55),(0x59043,34,64),(0x45dc5,35,39),(0xfe20a,35,44),(0x251f4a,35,45),(0x5168b,35,46),(0x117048,35,48),(0x3806ca,35,50),(86591,35,51),(0x35ccb,35,52),(0x20e383,35,60),(33881,43,47),(30892,43,60),(38694,43,62),(5345,43,65),(0xe9c85,44,55),(53464,44,64),(0x5a7fb,45,46),(0xa409e,45,47),(0x34a6c,45,54),(18959,45,55),(0xafa3b,45,60),(71277,45,65),(0x7c003,46,46),(0xe7d49,46,48),(0x1fb633,46,57),(0x2e97b,46,62),(0x5844d,47,56),(0xadcd7,48,55),(0x24fec,50,50),(0x33879,50,52),(0xaed8b,51,57),(54738,52,56),(15765,52,57),(0x2a4bd,52,59),(0x121160,52,61),(0x42fd1,52,62),(0x72caf,53,63),(0x9c862,54,57),(24333,55,59),(0x1c0c6,57,60),(95424,57,62),(98288,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1266,![5,0,-10,0,-9,4,-16,-21,4,-14,40,5,1]),(181,![10,0,40,0,13,-12,-26,-30,-12,13,-12,37,26]),(1740,![40,0,-35,0,13,-26,-20,23,-26,6,0,8,1]),(1102,![5,0,5,0,-6,-9,13,-13,-9,40,16,-16,-7]),(1336,![3,0,1,0,23,-18,1,18,-18,35,-40,1,31]),(1144,![13,0,6,3,15,-7,-35,-1,-7,-27,-2,40,7]),(727,![30,0,-7,-8,-33,-18,30,-8,-18,-8,21,13,40]),(948,![7,0,26,-1,-27,-12,-34,40,-12,1,15,-29,2])]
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
theorem conclusion : AffineWireTree.Solves t4353 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4353

namespace W113Vega13.C08.N4354
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4354
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4354.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x1eca368760b963191d4742c,0x110101020001,[.raw 2 0x35ddffd 30 0x283b733941385a3728365a340f2f012a02281e20241d02e817013c020304]⟩,⟨2,0x3873595808e4a826eeacb4,0x110101020011,[.raw 2 0x35ddff5 29 0x1963901963701962e062b01290a213c1e3c1d3c1003db13013f020304]⟩,⟨2,0x224da0f44e4f952c55c4bfa,0x110010002111,[.raw 2 0x35f7fd5 6 0x14102013502]⟩,⟨2,0xa047f57d668e18a8ef9f68,0x110010001211,[.raw 2 0x35f7f75 8 0x141020133020604]⟩,⟨2,0x26ef627c4032ddc961424a8,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0xea981b3f774e4cbfe1b0c8,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1410133012f06013002]⟩,⟨2,0x6788a919f6ebef0a004112,0x110010020101,[.raw 2 0x35f7fdd 30 0x2d412d3f28365534022b0220101f021b1011020f120e0187170135020104]⟩,⟨2,0x5756e6e3f3b69f392f7f96,0x1121001010011,[.raw 2 0x177ddf5 10 0x12e020c04013a020304]⟩,⟨2,0x14e49d2414d272d22f86dca,0x1101021010001,[.raw 2 0x177ddfd 17 0x141013e023c013b0239012c020d012702]⟩,⟨2,0x3ef66b1bc35a331c4eb708,0x1101021010011,[.raw 2 0x177ddf5 14 0x13c01390130020308013a020304]⟩,⟨2,0x12c3cfcbe251c2096d6bbde,0x110010001112,[.raw 2 0x35f7f57 11 0x141021935012b012a1907]⟩,⟨2,0x149e807fe976d9280b3f756,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xe0973d9d06e0db8a736ca,0x112011000001,[.raw 2 0x35f5ffd 10 0x13b0201330203020106]⟩,⟨2,0xa9d0914531eef907f3702a,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0xa467b700913d66f0a76fc8,0x210010001111,[.raw 2 0x3df7f55 10 0x1410201330130012f06]⟩,⟨2,0x48c066ca52e705bcf025ca,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x21bcec9d34c12d913f716e,0x1101201011001,[.raw 2 0x177dd7d 12 0x1350132012d06013a020104]⟩,⟨2,0x11d87c521631afd88828efe,0x120100110100,[.raw 2 0x37df5df 10 0x136020b04013e020104]⟩,⟨2,0x80f9702ab6a4d355915d70,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13a020304012d0223020c020108]⟩,⟨2,0x61714f411c5d7ce494fdce,0x110101001201,[.raw 2 0x35ddf7d 6 0x13802013c02]⟩,⟨2,0xb26e87b77becd5494bf18,0x1010010200101,[.raw 2 0x1df7fdd 20 0x141013e013a01390133022302010e012c020104]⟩,⟨2,0x1645004696ff8663ac401e,0x1010010200111,[.raw 2 0x1df7fd5 18 0x141013e013a01390133022304010e012c02]⟩,⟨2,0x2dd6d6345cca4a72924d88,0x1001010120100,[.raw 2 0x1f777df 25 0x13f0237413737372f01281421201d0a190a1001a00301a013]⟩,⟨2,0x7e89c52f08460d0b893c38,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x79ed04a3a748403c8f4fd0,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4354.length) := [(0x7a2a2a75789bcbaa8f7470,1,42),(0x1e22daa4faa26a4678cda94,1,43),(0x8d07890c515bbe6aaec66fc,14,35),(0x66df2a342caaa22f4b374f4,16,35),(0x1e704baf9868d8d6e3c9d4c,16,54),(0x63b51e47f29c4de918e18ae,16,55),(0x2550b18510fa97faaf9497c,16,57),(0x512e2ac003257ef27c7e54c,16,65),(0x97c699782e39e9360d1ff0,17,17),(0xaea3112b702807f2f8a7b6,17,47),(0x80c8cd9f344e1cd5eaf3a,17,57),(0xd58d3d4de9c9bc7f5f4870,18,52),(0x3a3403d01d6cd04f25d1dec,18,54),(0x657aa69288387395ff6c6b4,19,35),(0x481bf572af7f5be2c531886,20,55),(0x925605d1032d1d0e2f0a74,22,52),(0x3778e3cfe4f8eab6f287372,22,57),(0x720955d10c82a45a1ebf8e4,22,65),(0x4521a552df0d1feebccedae,24,53),(0x4b99518c2b676990fcd260,25,25),(0x335173b5159e2482b49ed0,25,43),(0x143448227f96e200ab806e0,25,45),(0xe6cc942305bcfeb7cc86a,26,60),(0x5e490c8d97500579eac05c,29,35),(0x3b2fba1be6f23967983fe82,29,47),(0x921fc953dac513ee0390e6,29,55),(0xc512c50764b92ca2d5d6b2,30,65),(0x2b13d64daacc5cb703dd57c,32,47),(0x2ab17a494837c66a07aa54e,32,56),(0x46cf1d9a9a0a9b41b7358d4,32,65),(0x24b4712431f3ab1c7f6952,34,43),(0x8578daa0ce1e3900859662,35,40),(0xad6b0a4d30e269db7ac4b2,35,41),(0x33410176fc122a3dc65e0e,35,42),(0x498d64faf0856f34279d4f,38,53),(0x39dba929482592fdf8f8b31,39,58),(0x41011acf9b4ef797dae346,41,55),(0x2f2a8023cb92dff7e91465,42,65),(0x755ed3204bcba016169500,43,44),(0x8fa078d2e210fd8cd6941e,43,47),(0x20ce9cb851c0c48c0f2a15,43,48),(0xe584e803ad770dfb6238f4,43,52),(0x1e5e60e73673e964a485181,44,44),(0x10e4789d60b5538805644a4,44,55),(0xa02b38ecef7ac72e95d0124,45,46),(0x81a2b075b7c3b5d1e63b437,45,55),(0xb9de57956d7220a617162f4,46,46),(0x97f4a4ad40978bd64294bff,46,48),(0x12ab8c83f64e23f4008b88cf,46,57),(0x5296ca23c037da4ba0af58d,46,61),(0x81ba24a943cd106ab03fdfe,47,47),(0x35be30b40fc51811269c831,47,51),(0x5fb2ec8959a6d0a6bf34868,47,56),(0x1a41758678d42b496fe9885,47,57),(0x1f32fced408b5c1e6a8c5a9,50,50),(0xd07c01350e9405b12489bf1,50,57),(0x2735c67b9cdcac83d41589d,51,57),(0x228810f46c0525eb0f9dc47,52,56),(0x8222bcfe7f05542ca88ebbc,52,62),(0x2f5a25ec64b7b4710094484,53,63),(0x22faf08f5397107070fec30,54,56),(0x84bff8606c382ad0f8d4a45,55,58),(0x118a7bae07cf63e5fcf21af1,55,59),(0x13abcc9c3096c1fd92b5c5c,57,57),(0x577b39032103a027e13fad9,58,58),(0x2cd44be88027890a4088328,59,59),(0x73b93d0a542e983a22383b0,62,62)]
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
theorem conclusion : AffineWireTree.Solves t4354 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4354

namespace W113Vega13.C08.N4355
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4355
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4355.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x25623e6fceaa98f8ba8b4,0x1121001010011,[.raw 2 0x177ddf5 10 0x12e020c04013a020304]⟩,⟨2,0x2588140470b4f6c87524c,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x2569a0172ec4db5e38ccc,0x110011021011,[.raw 2 0x35f5f75 14 0x13f013c0134020602030a013302]⟩,⟨2,0x32322df677711f0222a,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x2f31deb5ed571b6fccd00,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x58d5bf0378aebf8390c20,0x110101020001,[.raw 2 0x35ddffd 34 0x193f7d3b03903901af380293377d36029334032a07286e206e1d08fe17013c020304]⟩,⟨2,0x110a424980ce060d2af0a,0x110210000111,[.raw 2 0x35f7fd5 14 0x13f013c013a0132012d0a013502]⟩,⟨2,0x3881009113dc91e3b9f3a,0x1101021010011,[.raw 2 0x177ddf5 14 0x13c01390130020308013a020304]⟩,⟨2,0x231a0379050c1da7801d0,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13c013a0139040308013002]⟩,⟨2,0xbe25ad7d97fd0c6ae0bc,0x110101001021,[.raw 2 0x35ddf7d 6 0x13f02013c02]⟩,⟨2,0x1156c64ef57cf7f80aea4,0x110121001001,[.raw 2 0x35ddf7d 32 0x553f193e413b233a0a391e34322f181f081a021916180217021001821b013c02]⟩,⟨2,0x116c2bd36fd48a797e134,0x1120010001111,[.raw 2 0x17f7f55 10 0x1320201360135013006]⟩,⟨2,0x15217786d99cc94c156d8,0x120100110100,[.raw 2 0x37df5df 12 0x136020b04013f013e013c06]⟩,⟨2,0xb4c69767442cd3c22c74,0x1001010110102,[.raw 2 0x1f775df 21 0xd2b072a012602ac230a1a78183c0e02c50f013f02]⟩,⟨2,0x1f93323aa91a13ea4b53c,0x1001010121110,[.raw 2 0x1f77757 34 0x13c020304193f7d3b03903901af380293377d36029334032a07286e206e1d08fe17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4355.length) := [(0x9bceb36ddf54fc53efcf8,1,14),(0x3e125db598eee3799734,13,52),(0x178cc770738e088bf2b18,13,57),(0xadd78f53628600495890e,13,63),(0x2bb1e189ea0aec6244aa4,14,14),(0x208bb521510470df61fbe8,14,35),(0x88ec12c4f7c2dc9133944,14,63),(0x6e9946db8354037e9d2a0,15,35),(0x34c222dbea53610016b40,16,52),(0x12e4d08fb7cfcf3d74c7a,16,55),(0x8a885fb2d3fbefda32c34,16,63),(0xaa48dafd92bf6739f5de8,17,47),(0x31454849fe955ff05930c,19,60),(0x6436bbfdf4996ded66a60,20,55),(0x2523cd37882bae7298568,20,57),(0x3b3b642d4c65fbf81ecc2,20,62),(0xe48795c6b02d7aa67734,21,63),(0x17d43dd78823c9ac4211c,22,55),(0x1250a8c723c39aa3dd24,24,43),(0x90095c306c898bcbe897c,25,46),(0x41957f603b99fc3f90fca,25,50),(0x2e78a3e49d758b90e212c,25,60),(0xe2bc77870af7552030d2,25,62),(0x4190485e3076ddc9d1df0,26,60),(0x2eb16afb46ff6678ffd64,27,35),(0xd3a8c6e76e8ce720ff9b4,28,35),(0xb9b092f6c5563a62cc158,30,35),(0x82b718087f466bfac89f2,30,63),(0x12ef6871d73c21f9edebc,31,35),(0x2cb845fc595a95eb8f668,31,54),(0x236dcdb5bf99d37d0044c,32,35),(0xc812be4200a3c0eb8a0da,32,51),(0x12f625e110615896d5cc06,32,63),(0x5768c78b4460bf0a9705a,33,51),(0x8a768d8eadd299636ad48,33,57),(0x1bb00066ac2e563655ae1c,34,55),(0xc0711ec84c7ff5fba984,35,38),(0x24245a404e0f2fbb3e8a4,35,42),(0x3499fe4454efecfd4ed02,35,43),(0x111ab7e54b3390e8afd33e,35,52),(0x622af33ed00229cab3ad,38,63),(0x1e4cde292a8bf5b3a5f33,43,47),(0x6d9ceba7ab01ad5236f7,43,50),(0x835692b2679a9dac3005,43,51),(0x7162f80864bedc6b2e5,43,57),(0x83b5bf61cac50906ab5,43,58),(0x48ce3d5b2215879881a9,43,60),(0x3c03a298bfe5aac55443,43,62),(0x4d8b25fc627bbca4dad2e,45,54),(0x5575157026b426e177b22,45,55),(0x185274d5b88220a2eecbab,46,46),(0x109d078b94582fafc3a116,46,47),(0x1cbe4a11aad4d0594cdd,46,52),(0x28d75db606e0fd428d8b29,46,57),(0x1a8e7446fd4872d6b28980,46,59),(0x401e7569e6bfbfcbd9d81,47,47),(0x95906b8b68c75b9c66946,47,52),(0xc6aafe7880d6feb42582f,50,50),(0x3ea9e57d6e08a1fd40b7b,50,57),(0x1313fdd0e844ba80d55ae,50,61),(0x177341dc1c2704219c1911,51,57),(0x14cdb345c707536bbee56b,51,62),(0x102748470dbbb5427a9036,52,52),(0x4b87b33c9135e10ecad0e,52,53),(0x13fbcf7052ee9f8f919ed8,52,62),(0x15d224b824631bf46cd8f9,52,63),(0x4d60c160be545351f9f83,53,53),(0x4db71d1a64a70c8d001c7,54,59),(0x74a7646d56db03ab068a0,55,57),(0x1e637f648a76ad6c073fde,55,59),(0xfe74ac403f97f58da9ded,55,63),(0x1167faec7f8e90bb556df0,57,60),(0xa788ffa19545dd71679a2,57,62),(0xac2ebc7ef1df8b1e86e02,58,58),(0xb70efa945be751aa44347,60,60),(0x7e23673203ad4a7817b89,62,62),(0x68af11d4c617b0af40718,62,63)]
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
theorem conclusion : AffineWireTree.Solves t4355 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4355

namespace W113Vega13.C08.N4356
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4356
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4356.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x23d29,0x1121001010011,[.raw 2 0x177ddf5 10 0x12e020c04013a020304]⟩,⟨2,41424,0x1002100110100,[.raw 2 0x1fdf5df 8 0x133020130020304]⟩,⟨2,0x30169,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,28827,0x1001201111000,[.raw 2 0x1f7d57f 12 0x13502013a0132012d020108]⟩,⟨2,10863,0x1101201011011,[.raw 2 0x177dd75 12 0x1350132012d020108013a02]⟩,⟨2,0x1be27,0x110210000111,[.raw 2 0x35f7fd5 12 0x13a0132012d020108013502]⟩,⟨2,6083,0x110010020111,[.raw 2 0x35f7fd5 19 0x53e0a3c0f340421021f0216020e140f013502]⟩,⟨2,0x1da99,0x1210010001111,[.raw 2 0x1df7f55 10 0x13202013e013b013506]⟩,⟨2,2535,0x200100110110,[.raw 2 0x3fdf5d7 10 0x13e02013b0135013206]⟩,⟨2,29695,0x200100111110,[.raw 2 0x3fdf557 10 0x13e020304013b020c04]⟩,⟨2,67253,0x201101110000,[.raw 2 0x3f5d5ff 10 0x13e013b013506013202]⟩,⟨2,17727,0x1001010120110,[.raw 2 0x1f777d7 24 0x13c023c381e371e353c341e2f01280a210c1d7803019113]⟩,⟨2,59768,0x1101021010011,[.raw 2 0x177ddf5 14 0x13c01390130020308013a020304]⟩,⟨2,0x262ff,0x110101020001,[.raw 2 0x35ddffd 30 0x283b733941385a3728365a340f2f012a02281e20241d02e817013c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4356.length) := [(1189,0,0),(2960,0,1),(2169,0,2),(2598,0,3),(2417,0,4),(2696,0,5),(2907,0,6),(2444,0,7),(2697,0,8),(2331,0,9),(2846,0,10),(3053,0,11),(2164,0,12),(0x7a9ed7,1,1),(1741,1,2),(2554,1,3),(3025,1,4),(2128,1,5),(2525,1,6),(2748,1,7),(2119,1,8),(2541,1,9),(2350,1,10),(3849,1,11),(2136,1,12),(0x8dcee,1,14),(0x20925,1,43),(0xa6c7e,1,50),(0x30585e,1,52),(0x128d27,1,60),(1556,2,2),(2566,2,3),(2472,2,4),(2826,2,5),(2282,2,6),(2453,2,7),(2809,2,8),(3214,2,9),(2571,2,10),(1958,2,11),(2275,2,12),(1283,3,3),(2604,3,4),(2556,3,5),(2564,3,6),(2544,3,7),(2571,3,8),(2583,3,9),(2535,3,10),(2526,3,11),(2562,3,12),(0x65df2,3,17),(0x3a677,3,32),(0x240d91,3,47),(0xd0ddd,3,49),(0x7e2fb,3,50),(0x1a3fa2,3,54),(0x709ce,3,56),(0x1de1fb,3,57),(0x2ca488,3,58),(1290,4,4),(2528,4,5),(2984,4,6),(2089,4,7),(2565,4,8),(2618,4,9),(2673,4,10),(2798,4,11),(3135,4,12),(1315,5,5),(2114,5,6),(2761,5,7),(2648,5,8),(2229,5,9),(2622,5,10),(2143,5,11),(2643,5,12),(1203,6,6),(2857,6,7),(2087,6,8),(3104,6,9),(1987,6,10),(3152,6,11),(2561,6,12),(1623,7,7),(2730,7,8),(2647,7,9),(2580,7,10),(2471,7,11),(1016,7,12),(1329,8,8),(2252,8,9),(2591,8,10),(2118,8,11),(2626,8,12),(2273,9,9),(1649,9,10),(2038,9,11),(3055,9,12),(0x336509,9,35),(1417,10,10),(2469,10,11),(3032,10,12),(1646,11,11),(3389,11,12),(1556,12,12),(73582,12,43),(13513,16,43),(86737,20,55),(59227,22,52),(42369,22,60),(0x38421,24,35),(0x2c1fd,25,46),(0x1d616,25,50),(67995,25,60),(3530,30,62),(0x3cf425,34,35),(0x22714e,34,55),(0x48915,34,60),(0x370a0,35,44),(0x14cd73,35,45),(0x138e71,35,48),(0x1bd5f9,35,50),(79321,35,52),(0x26efaf,35,59),(0x7e8e1,35,60),(0x10b0ff,35,62),(15591,43,47),(1916,43,50),(46723,43,52),(90975,43,53),(15199,43,60),(0x6b56e,44,62),(98965,45,60),(0x34dd8,46,46),(0x16fdf1,46,53),(96707,46,55),(0x109987,46,57),(0x94d7b,46,59),(0x20842,47,51),(3452,47,54),(0x8379c,47,56),(0x139e9b,48,52),(0x590f9,50,50),(79604,50,55),(0x6bc66,50,57),(0x4e112,51,55),(0x95b7b,52,56),(0xa3c41,52,57),(48198,52,61),(0xc9bc3,53,53),(0x1261ed,53,62),(0x8889a,54,57),(0xbca64,55,56),(0x27ba12,55,59),(0x41e68,55,62),(0x60472,56,62),(0x111ef8,57,60),(0x8c393,58,58),(0xcf218,58,62),(0x102c53,61,62),(0x342d5,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1357,![17,19,15,0,-5,-9,0,25,-9,-16,-15,-27,40]),(388,![8,21,-7,0,-9,-10,17,39,-10,19,-23,4,-40]),(2510,![4,-4,-2,0,-11,10,-13,16,10,-40,14,-8,-21]),(544,![14,31,-30,0,11,-11,8,-8,-11,-26,6,40,11]),(1480,![18,-32,-5,0,22,-14,-40,17,-14,2,-17,16,1])]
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
theorem conclusion : AffineWireTree.Solves t4356 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4356

namespace W113Vega13.C08.N4357
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4357
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4357.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,31110,0x1101001210001,[.raw 2 0x177ddfd 25 0xa3d053b19390f330a2e0a2d5a2302130a12080e4115012702]⟩,⟨2,0x1cbd1,0x1101001210011,[.raw 2 0x177ddf5 32 0x53d0a39052e052d1e23021604130211020e1e011915013d013a013801270209]⟩,⟨2,0x242a5,0x110101020001,[.raw 2 0x35ddffd 30 0x283b733941385a3728365a340f2f012a02281e20241d02e817013c020304]⟩,⟨2,0x2206e,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x23148,0x1001201111000,[.raw 2 0x1f7d57f 12 0x13502013a0132012d020108]⟩,⟨2,67182,0x1110020001111,[.raw 2 0x15fff55 14 0x13202013d013a012d020602010a]⟩,⟨2,1665,0x1101021010011,[.raw 2 0x177ddf5 32 0xf3d0a3c14390a30052e052c041f021a040e14011915013d013a013801270209]⟩,⟨2,72224,0x110210000111,[.raw 2 0x35f7fd5 12 0x13a0132012d020108013502]⟩,⟨2,65826,0x1001010121100,[.raw 2 0x1f7775f 29 0x13d02020401963901963701962e062b01290a213c1e3c1d3c1003db13]⟩,⟨2,24443,0x1001010121110,[.raw 2 0x1f77757 30 0x13c020304283b733941385a3728365a340f2f012a02281e20241d02e817]⟩,⟨2,79025,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,47438,0x1001010112000,[.raw 2 0x1f775ff 8 0x13d020138020104]⟩,⟨2,62178,0x1001010121000,[.raw 2 0x1f7777f 35 0x13d0203c23c02c53902c5360d2b122a0a2904ce213220501e501d321b01820e0d8b19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4357.length) := [(3075,0,0),(5811,0,1),(6395,0,2),(5994,0,3),(6082,0,4),(5770,0,5),(5778,0,6),(5324,0,7),(5766,0,8),(6019,0,9),(5780,0,10),(5855,0,11),(6526,0,12),(3216,0,61),(0x2edde8,1,1),(5909,1,2),(5948,1,3),(5836,1,4),(5923,1,5),(5874,1,6),(5886,1,7),(5942,1,8),(5846,1,9),(5927,1,10),(0x2e8955,1,11),(5871,1,12),(14891,1,17),(0x1160df,1,33),(0x52cebd,1,35),(0xec602,1,45),(0x5955b,1,47),(0x30e3ef,1,50),(0x1fc25d,1,57),(3074,2,2),(5900,2,3),(5837,2,4),(5524,2,5),(5726,2,6),(5675,2,7),(5533,2,8),(6076,2,9),(5883,2,10),(6156,2,11),(6623,2,12),(2932,3,3),(5803,3,4),(5797,3,5),(5850,3,6),(5902,3,7),(5792,3,8),(5932,3,9),(5912,3,10),(5970,3,11),(6039,3,12),(0x9c199,3,17),(0x62ae20,3,57),(2992,4,4),(5748,4,5),(5877,4,6),(5854,4,7),(5707,4,8),(5959,4,9),(5816,4,10),(5913,4,11),(5968,4,12),(2954,5,5),(5929,5,6),(6272,5,7),(5906,5,8),(5818,5,9),(5938,5,10),(5928,5,11),(5487,5,12),(2933,6,6),(6056,6,7),(5976,6,8),(5769,6,9),(5911,6,10),(5818,6,11),(5588,6,12),(0x99a07,6,51),(3024,7,7),(6298,7,8),(5655,7,9),(5970,7,10),(5653,7,11),(5160,7,12),(2950,8,8),(5796,8,9),(5943,8,10),(5955,8,11),(5479,8,12),(2992,9,9),(5845,9,10),(5914,9,11),(6247,9,12),(2944,10,10),(5881,10,11),(5796,10,12),(2900,11,11),(6135,11,12),(3646,12,12),(5889,12,43),(16362,14,25),(0x46840,14,35),(1947,14,43),(0x4a74a,14,45),(92205,15,61),(5488,16,43),(0x44047,17,35),(0x3587a,17,51),(0x4dfd9,18,35),(0x3d2b3,19,35),(4125,20,43),(0x34cb2,22,46),(0x2a619,22,57),(0x97972,22,61),(0x30016,23,61),(0x50c03,24,61),(0x40ddb,25,35),(0x2e19c,25,46),(0x6680e,25,51),(16406,28,61),(11973,32,34),(0x4954b,32,56),(0x42956,32,61),(0xf9235,34,46),(0x1dcecc,34,54),(0xc8efb,34,55),(0x2cc6e,34,57),(0x12704c,35,35),(0x405f54,35,45),(0x38151,35,46),(0x2cd362,35,48),(0x562813,35,50),(0xa246e,35,57),(0x1036fd,35,61),(0xefb90,36,61),(5956,43,61),(44806,44,47),(0xdf597,45,46),(0x28f34,45,48),(0x21a83,45,53),(0x1b3e8,45,55),(0x1c668e,45,57),(0x1330e0,46,53),(0x9fb6b,46,55),(0xce5dd,46,57),(0x1b1b6,46,58),(0xeb95a,46,59),(35570,47,52),(0xcbd6f,47,54),(0xeb508,50,56),(0xf2e52,50,57),(0x3ae1b,51,53),(66840,51,57),(0x49789,52,56),(0x151fa7,54,56),(18212,54,61),(0xd6d58,55,59),(0x87f2e,56,61),(0x639ac,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(90597,![1,0,3,0,-1,0,2,2,0,1,-4,-1,-1]),(60933,![1,0,1,4,1,1,-3,0,1,-3,-2,4,-2]),(753,![20,0,22,4,3,-12,-8,-21,-12,10,-3,7,40]),(5560,![4,0,-3,-1,-1,-3,-1,4,-3,0,0,2,0]),(1094,![35,0,-34,-14,-11,-31,-6,40,-31,5,-1,24,-2])]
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
theorem conclusion : AffineWireTree.Solves t4357 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4357

namespace W113Vega13.C08.N4361
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4361
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4361.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1dcaa,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013b02]⟩,⟨2,0x269a0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13b02013502]⟩,⟨2,1832,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x2967e,0x120101010001,[.raw 2 0x37dddfd 39 0x1963a02de3802933701e13603a93403a92f01e12d022b052a0226501d1e0e089a190139020c04]⟩,⟨2,0x3f48e,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x1c430,0x110010200111,[.raw 2 0x35f7fd5 8 0x13b022204013502]⟩,⟨2,0x275dd,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,12214,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4361.length) := [(11461,0,0),(22677,0,1),(23005,0,2),(22108,0,3),(22316,0,4),(22181,0,5),(22295,0,6),(23079,0,7),(22760,0,8),(22422,0,9),(21669,0,10),(22032,0,11),(21886,0,12),(0x19e090,0,52),(11035,1,1),(21992,1,2),(23083,1,3),(22557,1,4),(21926,1,5),(22354,1,6),(22492,1,7),(22775,1,8),(22621,1,9),(22792,1,10),(21817,1,11),(22685,1,12),(75325,1,43),(0x721ed,1,52),(0x1a76f3,1,56),(10790,2,2),(22959,2,3),(22845,2,4),(23182,2,5),(21914,2,6),(23351,2,7),(21801,2,8),(23487,2,9),(21281,2,10),(21306,2,11),(22496,2,12),(10719,3,3),(22346,3,4),(22553,3,5),(22877,3,6),(22608,3,7),(22766,3,8),(21870,3,9),(22364,3,10),(22703,3,11),(21933,3,12),(0x36090,3,14),(0x5e0f04,3,35),(0x5d64c,3,45),(0xb4429,3,46),(0x688c8,3,47),(0x10d599,3,51),(0x12caa4,3,58),(0x1e30be,3,60),(11140,4,4),(22148,4,5),(22613,4,6),(22237,4,7),(22831,4,8),(22046,4,9),(22779,4,10),(22794,4,11),(22274,4,12),(11557,5,5),(22265,5,6),(22251,5,7),(22111,5,8),(22330,5,9),(22277,5,10),(23518,5,11),(22288,5,12),(11277,6,6),(22010,6,7),(22438,6,8),(22531,6,9),(23152,6,10),(22433,6,11),(22967,6,12),(10945,7,7),(21833,7,8),(22723,7,9),(22163,7,10),(23456,7,11),(22935,7,12),(11035,8,8),(22829,8,9),(22929,8,10),(22348,8,11),(23320,8,12),(11010,9,9),(22081,9,10),(22834,9,11),(21846,9,12),(11861,10,10),(21947,10,11),(22720,10,12),(10665,11,11),(21973,11,12),(45997,11,43),(10925,12,12),(1975,14,43),(64290,14,55),(54701,16,52),(0x9fc7c,16,60),(0x36359,20,60),(0x4c9f9,23,60),(93617,24,35),(0x3c2b1,24,55),(0x19f75,24,56),(19883,24,57),(0x18f1e,24,60),(35531,25,29),(8154,25,46),(41462,26,35),(0x25db1,26,52),(0x44a81,27,52),(0x3a8d5,32,45),(25009,32,60),(79249,33,52),(0x1ec18,33,60),(0x1cecb1,34,35),(0x7d675,34,46),(51477,34,47),(0xcaa28,34,53),(0x423a43,35,45),(0x3df124,35,50),(0x16f7cf,35,51),(0xeaaee,35,57),(0x40a0c3,35,58),(0x1e7c76,36,46),(0x200942,36,52),(0x34d2b1,36,57),(0x22b99,36,60),(0x1ce23,39,52),(0x7c957,39,60),(14101,43,45),(15332,43,46),(0x1e7b8,43,47),(33778,43,51),(17444,43,52),(8153,43,58),(0x9be58,44,60),(0x2a06a,45,46),(0x87777,45,47),(0x85a53,45,55),(52861,45,56),(0x2d77f,45,59),(0x168c3a,46,48),(0x5bbcf,47,47),(0xb97e7,47,53),(0x4beeb,47,55),(0xcbf05,47,56),(18619,48,48),(0x67517,48,52),(90223,48,55),(0xc05a0,50,52),(59814,51,57),(0x84b48,52,55),(0x23692,52,59),(0xb3a1a,54,57),(0x18783,56,59),(0xc280a,56,60),(20020,57,59),(0x19a93,58,58),(76353,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(814,![22,-5,3,28,3,-11,-17,-37,-30,20,11,30,40]),(2807,![4,-13,-40,19,15,13,-6,14,-10,21,-7,-34,7]),(300,![18,-10,25,-1,-6,14,-18,16,-15,12,-40,7,-12]),(2555,![2,40,-13,-34,14,14,9,-5,-25,6,-10,4,9]),(3134,![30,19,7,-3,1,-40,-4,4,13,5,-7,-24,7])]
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
theorem conclusion : AffineWireTree.Solves t4361 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4361

namespace W113Vega13.C08.N4363
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4363
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4363.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x36862bdcbe5e82010345b60,0x1101001010021,[.raw 2 0x177ddfd 6 0x13d02012702]⟩,⟨2,0x10d001e005571a5382dfb60,0x1102001010011,[.raw 2 0x17fddf5 25 0x13d020f3c0a390a3805360535052d0a270a22061804141e15]⟩,⟨2,0x36af59260958756fe5ffaa0,0x1101001020011,[.raw 2 0x177dff5 11 0x13d02012b192701261907]⟩,⟨2,0x4a61521392ce996037de280,0x110012000111,[.raw 2 0x35f7fd5 6 0x13b02013502]⟩,⟨2,0x116855b2f641722bc374ca0,0x1101001210001,[.raw 2 0x177ddfd 32 0x2c53d02ac3c02ac3302ac2f0d2b072a012607b6230182123c0e07b615012702]⟩,⟨2,0x1c7509bd88e02a4416686a0,0x1101201010001,[.raw 2 0x177ddfd 15 0x13a01330132012f022d020b012702]⟩,⟨2,0x73a39fb208a86e5d3fc4840,0x120101010001,[.raw 2 0x37dddfd 47 0x1963c02de3803a9374b3603a93401963303a92f4b2d022b052a0226501d1e0e089a1b013a023901330132012f020b]⟩,⟨2,0x235c376c4eb3500d10fe5a0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013b02]⟩,⟨2,0x10c5c51c76db3fe50150ca0,0x110011000211,[.raw 2 0x35f5ff5 8 0x13b020133020304]⟩,⟨2,0x11ede5be820459ee1c0f800,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x138554e0c0a55a0e45c7ec0,0x110011001211,[.raw 2 0x35f5f75 8 0x13b020304013302]⟩,⟨2,0x557edd18e6867d147ef360,0x110011021011,[.raw 2 0x35f5f75 27 0xa3d0a3b05390a370f34052f041e02190218020d3c031917013302]⟩,⟨2,0xd9a64384325a1209a7cf20,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x42d991afc5422f7e1f805c0,0x1001100111200,[.raw 2 0x1f5f57f 8 0x133020304013b02]⟩,⟨2,0x97e66cc55cd8e7dd480c0,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0x28df9d24aec64f80871900,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013d02]⟩,⟨2,0x1f0fcd3e597e6e4aa81cf20,0x10110201110,[.raw 2 0x3dd7f57 32 0x1270202c53d02ac3c02ac3302ac2f0d2b072a012607b6230182123c0e07b615]⟩,⟨2,0x40863bfa5e5118b6fcf3c0,0x110010200111,[.raw 2 0x35f7fd5 8 0x13b022204013502]⟩,⟨2,0x1e05ec203b2aea357b089e0,0x11010200111,[.raw 2 0x3d77fd5 11 0x1939012b012a1907012f02]⟩,⟨2,0x2a925aa7f6984e4ba298a0,0x1021010110010,[.raw 2 0x1f775f7 16 0x13a013901340133012f02010c013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4363.length) := [(0xa29006f82087d7ac7f2c26,13,43),(0x459288429300fde7a7de80,14,52),(0x1bd71fb6925c0d0bb57a000,16,16),(0x1d69c1333ff384f2cda0e80,16,32),(0x84fde423a8f5632978fa40,16,35),(0xaadaa218fbd82cc85af28,16,43),(0x49d7f5ba17935f4e85b1120,16,49),(0x1bc898b68d8d213b09ce1e0,16,50),(0x61c25113e800c5c7d578e6,17,43),(0x2fecac5d00e937775e65f00,17,61),(0x78d38fc21ed16aca844040,18,25),(0xe0226277f5562a80c989100,18,35),(0x839c3f1236c8104f72ef00,18,57),(0x31ed02dfec70bf96cb163c0,19,35),(0x6ec8a548c041aeb01d9a4e0,19,61),(0x9efa38de06507fbfbc46020,20,53),(0x4d387540bdf9ea1f2072f20,21,52),(0x7d3698737e234c464e9be00,21,57),(0xd5256f1bcfea9a2845aa80,22,25),(0x323186b51cd57f150113340,22,35),(0x1a81a601b3dbad7ea3b020,22,47),(0x388a81938fad9f660320580,22,50),(0xd7e514b79e59be2e4cb1b60,22,58),(0x1009966f1d8a9d44da3dbc0,23,57),(0xd4b3dd73284c3ef5ab07c0,24,51),(0xac4e7b359f40a9f18dfc800,24,54),(0x4ce712a512fdd7be9cf80,25,29),(0xe29cd227727047f5d330440,25,45),(0xba1949bfa8f1f8ad0ecfe0,25,61),(0x5fb247f7dde8f71b2b1640,26,43),(0x9283ac7dd0f844c6b650fc0,27,55),(0x29db5c8afe78c18694caa40,27,61),(0xa842dd993836649f82c7f40,28,47),(0x4e05602576688cc08097560,29,55),(0x3c8ca3a86654f58a23ee340,30,30),(0x8ac526a99f4cd0bab86838,30,43),(0x47ca0d4ed110a5e312539e0,30,56),(0x9695881fc592f669905f4c0,30,59),(0x916687153739284e9c9700,30,61),(0x2024809cb52c8cbfe76c80,31,43),(0x9e979ef5351f7c7b2479e60,31,52),(0x24ea5d75abdfe66ab2fde0,31,54),(0x3ce53ac4095149f5c6377e0,31,57),(0x6d7ea2b002e82e9a931b0e0,31,59),(0x2007457e34ab796eccceac0,32,33),(0x10405f38ee64a7c635b9e900,32,45),(0xef72f0341dae83769e8e80,32,56),(0x8451e4e5fc6be2e43503ec0,33,35),(0x450bc0934930004e29adbc0,33,61),(0xa8c2bd2889ae8800d23900,35,42),(0x50090f884a45f8e728edd,38,43),(0x1598fd9a2fb32cf54e8540,38,45),(0x79d64cd0966d0a9469d380,38,52),(0x2b5d0297c730c74220c640,38,56),(0x17a5896afdcf0123ef6854,40,43),(0x13733615f032d59bdd46c00,40,53),(0x4c7b58438da363b96948b0,40,55),(0x101f3f339b5500e2df84f80,40,57),(0x486bcf9e00a7322d2bbb40,40,58),(0xf71536dcc7a37b520576d0,42,52),(0x683268387a0fcd4686dc0,42,54),(0x30ecb2d8b1f86861196b90,42,55),(0x1a602d8ddfee70d58ce0b10,42,57),(0x122fdfb275a83870c059730,42,59),(0xc1e4c9e5db27f26bde3390,42,61),(0xbb9ff6927952085842ae8,43,44),(0x6f88bb903e1dad675febb4,43,47),(0x114e28366711c247fa2ae50,43,50),(0x183c8ef54f505980257c19c,43,52),(0xd503dae8d4ff413bfa4545,43,61),(0x1974aaed9b7a748f6b8650,45,55),(0x71eadac91368ca160ede970,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4363 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4363

namespace W113Vega13.C08.N4365
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4365
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4365.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xd7b79bbb6f7b8cdfb8f35c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013b02]⟩,⟨2,0xd75c1bedfe1c6b363436066,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013d02]⟩,⟨2,0x73ebb46e383eb721a398594,0x1101001210011,[.raw 2 0x177ddf5 34 0x1913e283b14343c33142f412e012b03a4231a1976130a1112101a0e03e51b013d02]⟩,⟨2,0xfed354407f16b2833cd4046,0x110012000111,[.raw 2 0x35f7fd5 6 0x13b02013502]⟩,⟨2,0x2cf03650853ab26604cc136,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x151f77a353a6308ed345806c,0x120101010001,[.raw 2 0x37dddfd 40 0x1963c02de3803a9374b3603a93401963303a92f4b2d022b052a0226501d1e0e089a1b0139020c04]⟩,⟨2,0x6f58c85a39995a1c8334638,0x110011000211,[.raw 2 0x35f5ff5 8 0x13b020133020304]⟩,⟨2,0x1019dae61767a339a40660a,0x110011001211,[.raw 2 0x35f5f75 8 0x13b020304013302]⟩,⟨2,0x3eb6388288be556878a88c,0x110011021011,[.raw 2 0x35f5f75 32 0x7d3e283b463a32393237733405322d2f032b0420381e18185a0301af1b013302]⟩,⟨2,0x66634bf707151f53d793212,0x1001100111200,[.raw 2 0x1f5f57f 8 0x133020304013b02]⟩,⟨2,0xbc06547694219875b285fe2,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x23fc26687d29f30326f6908,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0xa281e2ce6266f04e63f6e42,0x1101001210001,[.raw 2 0x177ddfd 19 0x193e193c1933192f012b012a3223320f012702]⟩,⟨2,0x168607ae04fd22bfe02312e,0x10210101100,[.raw 2 0x3df775f 25 0x13d020f3e053a0a330f2d1424021d02190410020e0a011915]⟩,⟨2,0x74508b12cdfd31728992594,0x10110201100,[.raw 2 0x3dd7f5f 34 0x13d0201913e283b14343c33142f412e012b03a4231a1976130a1112101a0e03e51b]⟩,⟨2,0x18e0d2a9ece234958bd4bbc,0x10110201110,[.raw 2 0x3dd7f57 19 0x12702193e193c1933192f012b012a3223320f]⟩,⟨2,0x7b9bf20cd9e4b67e79c50c,0x110010200111,[.raw 2 0x35f7fd5 8 0x13b022204013502]⟩,⟨2,0x218e12120edb0e54b048f06,0x120100111100,[.raw 2 0x37df55f 33 0x5f3e6e39643801c33669345f2c052b0620041d021c02143011581002c51b013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4365.length) := [(0xa2cf9425867ce7b2508d7c,13,43),(0x1d3ae82c8367889887c40dba,14,62),(0x628e1af609b875f4756a74,16,36),(0x2d63e0927cfd49fe57f28dc,16,47),(0x121453d82181a81eb0d840ca,16,54),(0x310108850f650a1dbed2306,16,55),(0x69addbe1ebaa26d1155cbc,18,35),(0x12805e572f02d4346c422040,18,54),(0x3a7183bc0c7148b19cfb21e2,18,62),(0x2e055f00eea0d8c4376c1d7a,19,59),(0x4716a73d5d59ae296f76d096,19,62),(0x7b708c34b571b6cf58c97d6,21,57),(0x20f89a6dfc23bfcb50e4d668,21,62),(0x2d3d3bad318123b22c35000,22,25),(0x226b37fed15570826842482,22,58),(0x1087cf2025eaacc49cd5c1c,24,43),(0x100e7db215c00aa922ae2fa,24,54),(0x1da7b87887d57d5b7ef36df8,24,55),(0x5ed94d77aa7a1e5f899b3268,25,34),(0xf2b7e8d13562d6df3dc992,25,43),(0x24d8c6a43d7e3bbc8ea10e8c,25,45),(0x1f3fd47f08020053970d8084,25,60),(0xee3058cdd1557ee9c201d5a,27,54),(0xfa627b4bd13cc06b366a59c,28,47),(0xaba85f219712fcf11be8412,29,47),(0x1701ae1144cb2d722c36dc84,29,55),(0xc71774d2c76230319900af0,30,35),(0xd96a867091f115e98718c78,30,47),(0x31a12319cc35fe6dc341a82,30,56),(0x8ea3757804ee9f5d40355c0,30,59),(0x1d303d4d1ec37d5b74d12c14,31,35),(0xe0b951b464c57177a02f770,31,54),(0x45c65b46fa7d35c1cc0e88c,32,35),(0xb353c87749013f7924d3e0,32,44),(0x1f1af4831379d5528c5d4dee,32,45),(0x778f30b7e41674bed380b56,32,47),(0x7a6f24264665093e4e7746e,32,56),(0x4d4b52b18ba58c469662070,33,47),(0xd55c13cf9b394227bd50bd4,33,62),(0x27c574b0af743a5d7b1d8c0,35,40),(0x3dfdc2eea135f29814d45ac,35,42),(0x29b52628b79747cc933982,38,43),(0x1607231ab38a773087bfb60,38,52),(0x35d8ec812f12470e3731b24,38,62),(0x402401757e787622f39ea6,40,52),(0x26091eeab947bcba5c61b6e,40,54),(0x122c98a40810ae55670b060,40,55),(0xd7ce07fdc3ba02a84a0f31,41,62),(0xe36dd675218d5f71625a35,42,52),(0x303087700b8a585f70fa1ea,42,54),(0x25522dad4d06513e8cbaf1,42,59),(0x1131aa7611ffaca44d26068,42,62),(0x5035867cb918e06e52f50fe,43,47),(0x1da83502a0ad1e3cd94ec94,43,50),(0x4d6f4d85ef76a2e1e6d8129,43,52),(0x134d9b7037887bff7c8b0e4,43,54),(0x4e36d563db391981faf9d,43,55),(0x17a4b1679c17cf9ed749510,43,58),(0x2fb81411ad0ffd9b0f36ceb,43,59),(0x60757efd1a408ec720d3645,43,62),(0x252db47bfa230fccba27297d,44,55),(0x3c6c5fd175d264c275b282d4,45,46),(0x26067cc9fb42cf7c803fb6c3,45,59),(0x8892cfa629756dceaa4b1bf,47,57),(0x18f648afa8d1e3ed3539d077,49,57),(0x2ddf166ec4bbab92ccdb35fe,50,50),(0x3a30f06af019ddd7ac7a5fcb,51,51),(0x3d27c685909a462117215804,52,56),(0x461e29f96e2308182bb22eb,52,58),(0x2ff2cb5d3e207f5ad111c353,56,57),(0x2600c05202c3c09545284c28,57,58),(0x5ac3b3acd24a9f63f4a4e294,58,58),(0x8a1698f66d146a7ad138fafa,59,59),(0xdafe2d3f3dcabc2914da744,60,60)]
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
theorem conclusion : AffineWireTree.Solves t4365 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4365

namespace W113Vega13.C08.N4367
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4367
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4367.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xcab336426622f59726d4c3d2,0x1001100111200,[.raw 2 0x1f5f57f 8 0x133020304013b02]⟩,⟨2,0x278acc2c0fd472597e64c86a,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0xd3200bed391334fb7cebf492,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x3b94d949bace57f768e8d84a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013b02]⟩,⟨2,0x5003d51348c5f154308c16ca,0x110012000111,[.raw 2 0x35f7fd5 6 0x13b02013502]⟩,⟨2,0x4e9c1f49a38942359d90d3ca,0x110011001211,[.raw 2 0x35f5f75 8 0x13b020304013302]⟩,⟨2,0x1d7013fa969127efbbd2a3b4,0x1021011000011,[.raw 2 0x1f75ff5 23 0x13a02053f053905360534052d02210220021104100f13]⟩,⟨2,0x2a762ce4639a8324bacf1cde,0x110211001011,[.raw 2 0x35f5f75 10 0x1300224020306013302]⟩,⟨2,0x86b277db5c52f6e55a696a4c,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013d02]⟩,⟨2,0x2b7e372cfe7dd041f94e012,0x1001010110002,[.raw 2 0x1f775ff 23 0xa3f053e0534052d041902180210020e0f110138020104]⟩,⟨2,0x10e9491827f8605275d47e750,0x1001010110012,[.raw 2 0x1f775f7 27 0xa3f053e0534053305320530052d0619021802101e011417013802]⟩,⟨2,0xa741818023a70aa9891f99e4,0x120100111100,[.raw 2 0x37df55f 23 0x53f053905360534052d02210220021104100f13013a02]⟩,⟨2,0x16c44a6145d8fdcf43a01792,0x110010200111,[.raw 2 0x35f7fd5 8 0x13b022204013502]⟩,⟨2,0x29110ba4fbe9a83c8e4d81a,0x1100101211010,[.raw 2 0x17ddd77 36 0x12f02010402ac3f03a93e02ac3c4b3b03a93964384b33122b0d2a281a3211320e05d519]⟩,⟨2,0x11425126bcdf4d3d54a1920c,0x1020100111100,[.raw 2 0x1fdf55f 10 0x1360135013206013002]⟩,⟨2,0x1bd796d273826ba35d0117b8,0x1110010001112,[.raw 2 0x15f7f57 29 0x132020f3f143e05390f3805370a3505331e2d0a23021e08191e012319]⟩,⟨2,0x4e2d354b4015cc58b3924812,0x1101001210011,[.raw 2 0x177ddf5 34 0x2d3f1433412f192e282d012b01b4230a191e130211240e320b01dc0101d21b013d02]⟩,⟨2,0x272c2f13d3886d8578b62102,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x300ca7ed9f176ba4d491213c,0x10110201110,[.raw 2 0x3dd7f57 25 0x12702143f193c1433282f0f2d012b50230a130211100e5515]⟩,⟨2,0x4da5709d55f53d20aef02fdc,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x1ca1dab12d1c2a19c57c508,0x120101010001,[.raw 2 0x37dddfd 39 0x1963a02de3802933701e13603a93403a92f01e12d022b052a0226501d1e0e089a190139020c04]⟩,⟨2,0x63319961d13463808f88deba,0x1001000211001,[.raw 2 0x1f7fd7d 33 0x13f02193e01963b193401af33192f012a042901961e141d14190a100a0e02f719]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4367.length) := [(0x42643278731cb26d0a759d26,1,38),(0x1ec40c333119b613a1d01e74,1,40),(0x8550c2242238ac148510b232,1,42),(0x112c3788c72289695f801878,1,43),(0x292198b0e23f213d274847d82,13,63),(0xb0bcf0278f781da6d2529884,14,14),(0x73fa1b398c85868118b11788,14,55),(0xd58059f1f09a0a4acb1843f2,15,63),(0x2f6089b51e6a4e0fdbf39bcc,16,43),(0x1797edca4f50fd0803702f82a,16,47),(0xf0d5e4c9c86be25dbfe6c81a,16,57),(0x4ef3a4e7f09ccc5eefb54fe4,17,17),(0x12c496e6711d038769fc84c32,17,46),(0x1ae278a8a3d880d0ec6987860,17,51),(0xf405ab71f0e0cd542fca9d44,19,35),(0x1a929283ca7210da2b529d40,19,51),(0x616112c9c993587defacd12e,22,47),(0x11bab9db228155018d91043f6,24,54),(0xf555bd50d2b5b432b943897e,24,55),(0x1e35f97f832beb1b094e9e4ce,24,62),(0x3eefc236338465074c85e0890,24,63),(0x3388f69a4fc7d079c7e9b2efc,25,34),(0x1072e58e7b8dbc1027373c480,25,45),(0x109ce6996877c0d93f5d373a4,25,51),(0x3f797862d54d324ef86209f0,25,62),(0x37f87697729fad3d75e5193de,25,63),(0x6da794c06b5cb38a1c941286,26,47),(0x5eb2724b79f99fc0a74dd65a,27,55),(0xb2fc1299fc8395f08c6e4fc6,28,47),(0x157ab438502876b48e1de6ce,29,43),(0x1c6cb29bd9bcc6c38c2d3b9b4,29,46),(0xf78ff7ee761ca0ff4acd21c,29,58),(0x1b00223499d1cc1a3a3bb9774,30,62),(0x706fab9bc25a4b0cb97b8856,31,50),(0xbaa7ab7f92aca5394db7b58a,31,55),(0x4e3d95ba6cad4b34f341880,32,32),(0xc1ab3a56ef32c6e6f10ec238,32,44),(0x1224c4fe49706420ce7d61484,32,47),(0x18bbacd2a248638757487fd8c,32,52),(0x10348f0bd3a706182072c744,33,33),(0x154a8c54b948bdf6667625eee,33,47),(0x42434dca105fdd51ffa2328,35,41),(0xc31903e96c5b9451a215670,38,55),(0x4d4bfdc8a94137ac9dfa1037,38,63),(0x88a64b12c791eaabcf05380,40,52),(0xb7155af1b63a01c46ae4184,40,55),(0x176498e3596ff1397ef3341,41,63),(0x1da4dbe7ff42c96f55b437ac,42,52),(0xc2fd8ab8e13fb96eb5dfbda,42,57),(0x24edc6530b9ab5334bf3191,42,59),(0x1c8f1d59040a972e6555c552,43,45),(0x2959ea38b0d5539eadc3b0,43,55),(0x46459210b109016df4416b98,43,56),(0x5aa35e1e6d85c21c7e6592bb,43,63),(0xce083bd427d5f541ad4e4224,44,54),(0x35aeeea6b034e4b78ced3ad7,46,46),(0x49352b0bc7a3fe352a93651a,47,57),(0x2a40d338dafdc041bebc837c6,49,57),(0x2fb8ba7d171f793cedc08e1e2,50,50),(0xff18fa22ff38a8a08dc2ddc,50,55),(0x3b3f5ee892e5526c076a7813,51,51),(0xe87dd4f5861e193f72ab410e,52,52),(0x32966a1949b2a00654e77249,52,60),(0x1f0d29c083fe6fb47b8b45074,52,62),(0x1b2f02107921257d38a417bd0,55,60),(0x159f0f23b3e16bf3c3c72adac,57,62),(0x14f30f8a95c928b9e25bb2c48,58,58),(0x1d487013c38d087ef004cc609,59,60),(0x572c98b742e46057283f7700,60,60),(0x119f6cf1c4794cbba7bd59eba,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 120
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
theorem conclusion : AffineWireTree.Solves t4367 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4367

namespace W113Vega13.C08.N4369
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4369
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4369.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0xc753981db4155c9f4ae3a414,0x120101001110,[.raw 2 0x37ddf57 34 0x14002643a03db36643505a33404bf3302292628642301be1903a41601aa0d0cd917]⟩,⟨2,0x7cabb723cd4ee5cf224580c,0x110211000011,[.raw 2 0x35f5ff5 10 0x1300224040133020304]⟩,⟨2,0xaac1fd66144d95ae6551fc1c,0x110011000211,[.raw 2 0x35f5ff5 8 0x13b020133020304]⟩,⟨2,0x7c121008b935669a9e31cab0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13b02013502]⟩,⟨2,0x4c69b5f05ba2d1191a839c9e,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013b02]⟩,⟨2,0xe3efebbf29d95d5860507f42,0x120101010001,[.raw 2 0x37dddfd 46 0x1963a02de3802933701e13603a93403a92f01e12d022b052a0226501d1e0e089a19013a023901330132012f020b]⟩,⟨2,0x41676af4ab9f46ce77ca8214,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0xddd0c0abce4338eae16392a,0x110101021000,[.raw 2 0x35ddf7f 35 0x1400135013406643f64364b344b33012b042a022901c81a1e191e130a11280e03db19]⟩,⟨2,0xc0c04901141066762de31c9c,0x102101010001,[.raw 2 0x37dddfd 15 0x12d02013a023901330132012f020b]⟩,⟨2,0x648a956d8f15ce40bdec488a,0x101201010001,[.raw 2 0x377ddfd 19 0x12d02054005370a31021a021902140410140f]⟩,⟨2,0xa0fb2ccad2e7b2a6b3c430c8,0x120101011000,[.raw 2 0x37ddd7f 32 0x140013501340619394b361933022b042a0329141a0a1950160a10280e02ac17]⟩,⟨2,0x4780e75b7bd0a9e27e9b6db2,0x10110201100,[.raw 2 0x3dd7f5f 19 0x13d02013a01330132012f022d04230401020f]⟩,⟨2,0x47bcfc2b88f01d950530d31c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1db16aa2753d6e83f8b5af94,0x1121001010011,[.raw 2 0x177ddf5 15 0x13a01330132012f022e020b013d02]⟩,⟨2,0x12578a08431119555421617e,0x10110200100,[.raw 2 0x3dd7fdf 14 0x13e0201350132012d022302010a]⟩,⟨2,0x3244c3f799205a69b55acd90,0x110100201110,[.raw 2 0x35dff57 33 0x14002220402ac3c029331192f0d2b012a02260a1a01f0190a170a156e11058a17]⟩,⟨2,0x8ffb7159c99e507b7126fac4,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x1636f15aa0c1df4b93eb10f4,0x120100111100,[.raw 2 0x37df55f 25 0x14400539143614340f2c012b021c06160a110a102d15013a02]⟩,⟨2,0x2b83a2582d8b08e42549b438,0x1100101121000,[.raw 2 0x17dd77f 33 0x12f0228405a3f0f3a01c3390f3428330f2b1a1d2a181414340e140d1e0102841b]⟩,⟨2,0x1690e4348a1fb2228e1524fe,0x111021000001,[.raw 2 0x357dffd 17 0x13c021940012b02210c190c180c101e0d]⟩,⟨2,0x5e3d67559d1f51fd4f202db8,0x1001010110201,[.raw 2 0x1f775fd 21 0xd2b072a012602ac230a1a78183c0e02c50f014002]⟩,⟨2,0x3fb99c40867ed57b8c723a22,0x1001011210001,[.raw 2 0x1f75dfd 33 0x2ac3c029331192f0d2b012a02260a1a01f0190a170a156e11058a170140022204]⟩,⟨2,0x243f6878a6a02c9dd11bafcc,0x1010010101112,[.raw 2 0x1df7757 27 0x14400a3e05380f320a310a2f012b0a230a190e1604102d17012d02]⟩,⟨2,0x3a2689d227e180f3eb551d62,0x111001020001,[.raw 2 0x357dffd 29 0x140013a01340133012d022302030e1940012b02210c190c180c101e0d]⟩,⟨2,0x9fb61033beebc0890278682,0x1020100111100,[.raw 2 0x1fdf55f 10 0x1360135013206013002]⟩,⟨2,0x54f6a6b1cf73e6d491ecf76e,0x11010200111,[.raw 2 0x3d77fd5 11 0x1939012b012a1907012f02]⟩,⟨2,0x166484d42210aafbad932f74,0x1010010020111,[.raw 2 0x1df7fd5 29 0x7d40053f413a4b3637343c33018c32032b34191c18040d018c17012c02]⟩,⟨2,0x4426c34b7845bcd76009edd2,0x101002110001,[.raw 2 0x377f5fd 27 0x12d0223044640053f0f3e2d3a14320a31142f012b0a1912183215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4369.length) := [(0x17c58b52e87254783f34ef50,13,18),(0x3235ff33cf324ec54befd2f2,13,43),(0x6b1dcd792720aa44192d6a30,14,14),(0x6ead4ebd3aaeb5098e8ca9fc,14,22),(0x29a6e45dc6882000e578f0fc,14,25),(0x103b6fec305f13aa7466ba98,14,31),(0xf971f3e256961f7af44928ee,14,50),(0x16c85e538a7e94fbca6894450,16,16),(0x93f7e64562df3c5d1a7ef45c,16,17),(0x3a2049fcc280b9637c3dec30,16,32),(0x205e47e14d0a31ae94e761f4,16,43),(0x1c192daf5ee328a5b90eb3738,17,19),(0x18f13095e5b9b3629add6250,17,43),(0xd1a7c6eab1f853978119e50,18,18),(0x207a552e3accf9a6705d1b68,19,43),(0xe8622531f0d4f84583b056f2,20,62),(0x4d723725a5dd358c6943d6c0,21,52),(0x314fcd7d54327fdbb8f167b8,21,60),(0xbf0d22d2bc7f3f3fe4254ae8,22,22),(0x10c8328323acd3f94382f345c,22,25),(0x130ffdfd99ba29c1ccf65682,22,40),(0x3f1d5e05002ed627925c9e54,22,60),(0xe9cd8ce8c5a464422edf6cc4,23,51),(0x107e4a4cf5fce2250ee122d8e,23,52),(0x6ab1efd90f92c6df8621e51c,24,24),(0x31ca09d25387eb10b5604ea,24,40),(0x4999124728b47e7329ae9de,24,42),(0xf349a5edf51ed6dc544deee,24,43),(0x2ae11340c9f69440b93225a4,24,51),(0x2f8e2df96de87a3566c748da,24,54),(0x505c43c5d75ea01b793285cc,25,29),(0x33e1e7e5fba8b9540df93696,25,41),(0x2e16e0b02f46bb9773873ec4,25,42),(0x10c2f517c3250855c7812158,26,43),(0x1627d147dcc3007238638b10,29,32),(0x1082e1b8ba16d36132e5ed52,30,43),(0x2319ef0fe98c164a222d344e,31,43),(0x3362a3cf20f3c6b3dfc01b534,33,52),(0x219be35bc2efce2cb4356b376,33,64),(0x2a63c41dd5149dd9e8d26e8c,34,38),(0x15f4169e17f8ba8b3a327b9e,35,40),(0x6b7a1ef294d2a17216cd518,35,41),(0x503caa567c7c778416394f8e,36,38),(0x1756091630c41bc5273bdfe7,38,45),(0xdda7684844a7db7beff075d,38,47),(0x9e4ac9bacafc43dd2cfe73b,38,53),(0x5832254c995d594aab6a1c6e,38,64),(0xf079bdc7f61d9f6be66f496,40,50),(0x3a30723ec33778fea12fd81e,40,52),(0x3bfcab8241b1100478387364,40,53),(0xe6f40b233841e753d47f56a,40,60),(0x4a5570519502b7b2405dee74,41,45),(0x2ce4e6973b3c576ea499c502,41,60),(0x91e76226034857580e9bb7e7,41,64),(0x6cce021b3790ad6d79d2cb66,42,52),(0x1a9f1d94b729d458b75a8693,42,57),(0x1664b40b93f0cda800562432,42,59),(0xf8811abace2eeb37b6c638d,42,60),(0xe13bd9389ee0702b68cd0cf,42,62),(0x90774978f717df482abbd601,42,64),(0x403a93ec43cf1c0444eecb69,43,44),(0x61dec289c9ebf6f668c0263,43,47),(0x532aa10f2f7717cc69cdad9e,43,52),(0xcfa5e11fe55b8e498e42c566,62,62)]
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
theorem conclusion : AffineWireTree.Solves t4369 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4369

namespace W113Vega13.C08.N4371
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4371
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4371.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x43962cffbefb27d0c28cac,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0xaa4b3513426d40570b7286,0x110011000211,[.raw 2 0x35f5ff5 8 0x13b020133020304]⟩,⟨2,0x3dfbe145f5c9ae97bfdf9c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13b02013502]⟩,⟨2,0x1e61c1ab12f79f11ffccf8,0x110210000111,[.raw 2 0x35f7fd5 12 0x13e0132012d020108013502]⟩,⟨2,0x85770ed3284a6d8b2254ec,0x112011000001,[.raw 2 0x35f5ffd 10 0x13c0201330203020106]⟩,⟨2,0x6a14830deabd54dbf26482,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x67f16f868d4216d8213a0,0x1120010001111,[.raw 2 0x17f7f55 10 0x13202013a0136012c06]⟩,⟨2,0x315cd52cfc78053cbd3848,0x1101110002,[.raw 2 0x3f5d5ff 31 0x2841283e1939193819352333372d052c012b1e23021a18190212551b013202]⟩,⟨2,0x941e1a7d42a716032851a,0x1001101211000,[.raw 2 0x1f5dd7f 8 0x13502013b022204]⟩,⟨2,0x2b20d42f2ab5c0131ce1c4,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x7517a8af02e97618a86d38,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013d02]⟩,⟨2,0x73ef7c406cc0c03f66312,0x1100101211000,[.raw 2 0x17ddd7f 11 0x12f021939012b012a1907]⟩,⟨2,0x3d5639d1b86c905957c4b0,0x110201001011,[.raw 2 0x35fdf75 30 0x1410203903f01af3404bf33092b102a092909265a1a46190386180adf15]⟩,⟨2,0x367f22ada5ecc0096a6a48,0x110101001012,[.raw 2 0x35ddf77 24 0x1410201964001963e072b012a0126461a3c113c0e02c511]⟩,⟨2,0x8aadba3d00fdbf5a071e4e,0x1001010210001,[.raw 2 0x1f77dfd 19 0x140020241013f01390133012f02230202020f]⟩,⟨2,0x6d0ce73d86c83f57aeec56,0x1001010110002,[.raw 2 0x1f775ff 8 0x140020141020204]⟩,⟨2,0x30b763139fd159c20630f0,0x110101000112,[.raw 2 0x35ddfd7 12 0x141013b0133060140020304]⟩,⟨2,0x36a2a85e2792314b41126,0x110101001112,[.raw 2 0x35ddf57 8 0x141020204014002]⟩,⟨2,0x430b650f7ae40f80a2a36,0x11010200111,[.raw 2 0x3d77fd5 11 0x1939012b012a1907012f02]⟩,⟨2,0x222533df984feeaa82e456,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13d02012d0223020c020108]⟩,⟨2,0x7f9078618ee5ad6399ce2a,0x120101010001,[.raw 2 0x37dddfd 40 0x1963c02de3803a9374b3603a93401963303a92f4b2d022b052a0226501d1e0e089a1b0139020c04]⟩,⟨2,0x8a4dfbb10976efffbacf0,0x1020100111100,[.raw 2 0x1fdf55f 10 0x1360135013206013002]⟩,⟨2,0x17851efc8acc0a4f90283a,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0xbc9ad5059e47dc0646e7be,0x120100111100,[.raw 2 0x37df55f 30 0x5f416e39053864366934052b0620041d021c02145611321001e619013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4371.length) := [(0x1aabaaaa14c95c0fc9502e,1,42),(0x16e20cbeb67263058d4e26,1,43),(0x1543305a937ab3ac3ee3884,3,22),(0xe980503f5446fc260742a,11,43),(0x3a3a7102ca0943dcb486eee,13,65),(0x132976a305f770d4d048998,14,14),(0x1b7a0daf47834566c60ec8,16,32),(0x9318058f0e49080df160ec,16,47),(0x46ec21d0c6a99cfa6cbfd8,17,35),(0x267b4e5cf30ce9416f2b49e,17,46),(0x2dc1997a39245907b8584fc,17,47),(0xe0337e7ee758d00323a1ac,17,51),(0x516c58ec73fd079df1d876,18,57),(0x18a12181c57bb521c8bcb6,19,43),(0x32fbdeacf17b30d43dc88c,19,46),(0x14c9fc0e640502fd1592e8,20,24),(0xb314fc2438753ee95a63b0,21,52),(0xb8e0c9113ecfbcb46eb3c6,22,47),(0x1926f3d3b721d18ec24524c,24,51),(0xe599126cd904e4fa95c7d2,24,57),(0x5f03236eb50e48ba400532,25,46),(0x25e72333f8934307aef013e,25,51),(0x1b925ab69ed158ab725348,25,57),(0x71e42a17d8b0517fbb283e,25,60),(0x143e57f07f4cea6afa8675c,25,65),(0x10d5ce1bcfb556c27db10bc,29,47),(0x3afe058c8e146391ab14b28,30,35),(0x9540030bb003b2734ce9ac,30,54),(0x55a0e9a00ac68a27d156a2,30,65),(0x109965b99147ecad515bbb6,31,54),(0x30b11d61c8fce13c862989a,31,65),(0x3258d8be6d4813d0a4acde,33,50),(0x179db3eaee9a5576a8eb6a8,33,51),(0xfdd1560249301ed3bc2ee,33,65),(0x1bf34b0f2fb2d7d58c6440,34,43),(0x18dad5960cef95e464e12e,35,38),(0x5491ea0765039bc6f4218a,35,41),(0x53af80b0ef44a9ec774c3e,35,43),(0x2c99eeaa7e4219299da2d5,38,51),(0x44b4f91026e2627a38b9cf,38,52),(0x6f83e25cdc7e248123aa05,38,65),(0x703474d704d14c9efad41,40,52),(0x9f665bddcd568ac3d689a,42,52),(0x216b5271768e4d96ea896c,42,57),(0x12c4551bcc66ff91057b55,42,63),(0x2314119cc2b32ec551edc2,43,44),(0x218a991e2d76767c8086a4,43,47),(0x1c79456445831a5e0094cd,43,48),(0x398a240b9ef9544e30a15b,43,50),(0x4e63b4a5e09dcd052d514a,43,52),(0xf47e653a8994ee50d7b0b,43,64),(0x74ee0dc663ee822a86187b,45,46),(0x1cd5ca1d875a15bdc9c3d81,45,54),(0x1f4fafc0093dff0f714bc30,45,55),(0x261b0c6877f3ace1b744c9d,46,46),(0x283036d4517c7893b3e19e2,47,51),(0x51429f283b177bfca84a5a,47,54),(0x133693a35f11618425abf8a,50,50),(0x24ecb8a2b863f13a51c48f5,51,63),(0xeb119b59419d08f90167dd,54,63),(0x18dec1a30cdfe039c3b5b73,55,65),(0x10002c0d678218e377eb973,58,58),(0x2bbffaa00d2e1979626bb5,58,60),(0x4cccd5c1704d958b1e8d399,58,64),(0x38f0eaa3255cdf6c49ceb2,61,61),(0x12d5ed1f4b6337537e7db0c,61,62),(0x808da53a660f5211c17606,62,62),(0x2268d5ddcbda228eb002a85,63,65)]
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
theorem conclusion : AffineWireTree.Solves t4371 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4371

namespace W113Vega13.C08.N4372
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4372
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4372.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x28810,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013b02]⟩,⟨2,96481,0x110101020001,[.raw 2 0x35ddffd 42 0x1963c02de3803a9374b3603a93401963303a92f4b2d022b052a0226501d1e0e089a1b01410203020106]⟩,⟨2,47130,0x110012000111,[.raw 2 0x35f7fd5 6 0x13b02013502]⟩,⟨2,88070,0x110210000111,[.raw 2 0x35f7fd5 12 0x13e0132012d020108013502]⟩,⟨2,0x1e12e,0x120101010001,[.raw 2 0x37dddfd 40 0x1963c02de3803a9374b3603a93401963303a92f4b2d022b052a0226501d1e0e089a1b0139020c04]⟩,⟨2,3474,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,27253,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,7007,0x110011001211,[.raw 2 0x35f5f75 8 0x13b020304013302]⟩,⟨2,529,0x112011001011,[.raw 2 0x35f5f75 8 0x130020304013302]⟩,⟨2,85023,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,37199,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013d02]⟩,⟨2,39830,0x1120010001111,[.raw 2 0x17f7f55 10 0x13202013a0136012c06]⟩,⟨2,6875,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1410224020306013002]⟩,⟨2,10592,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13d02012d0223020c020108]⟩,⟨2,55111,0x120100111100,[.raw 2 0x37df55f 10 0x1360132012c06013a02]⟩,⟨2,7731,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,97006,0x1001010121100,[.raw 2 0x1f7775f 27 0x14102030401963b01963701962f062b01290a21781d3c1003db11]⟩,⟨2,1456,0x1001010121110,[.raw 2 0x1f77757 42 0x141020302010601963c02de3803a9374b3603a93401963303a92f4b2d022b052a0226501d1e0e089a1b]⟩,⟨2,0x18734,0x1001010110002,[.raw 2 0x1f775ff 8 0x140020138020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4372.length) := [(2028,0,0),(4500,0,1),(3930,0,2),(4090,0,3),(4273,0,4),(4900,0,5),(4336,0,6),(5260,0,7),(4727,0,8),(3935,0,9),(4481,0,10),(4039,0,11),(4387,0,12),(2222,1,1),(4436,1,2),(4488,1,3),(4493,1,4),(4431,1,5),(4472,1,6),(4430,1,7),(4460,1,8),(4491,1,9),(4425,1,10),(0xe6ef1,1,11),(4463,1,12),(0x6b19a,1,14),(0x1ebeec,1,34),(0x720989,1,35),(0x137725,1,45),(0x1527a1,1,46),(0xf2471,1,50),(0x35d31,1,51),(0x100b9d,1,52),(0x1059ab,1,56),(58537,1,60),(1242,2,2),(4024,2,3),(4531,2,4),(5455,2,5),(3622,2,6),(5200,2,7),(5216,2,8),(4533,2,9),(4621,2,10),(3325,2,11),(4303,2,12),(1868,3,3),(4491,3,4),(5127,3,5),(3998,3,6),(5506,3,7),(4592,3,8),(4167,3,9),(4133,3,10),(3747,3,11),(4369,3,12),(0x1cb618,3,35),(2772,3,43),(0xc6c0b,3,47),(2043,4,4),(4688,4,5),(4457,4,6),(4375,4,7),(4381,4,8),(4772,4,9),(4884,4,10),(4310,4,11),(4200,4,12),(1895,5,5),(4908,5,6),(3199,5,7),(4121,5,8),(5139,5,9),(4473,5,10),(5331,5,11),(4718,5,12),(1836,6,6),(5540,6,7),(4389,6,8),(4503,6,9),(4213,6,10),(3875,6,11),(4935,6,12),(1397,7,7),(4062,7,8),(4671,7,9),(5173,7,10),(6031,7,11),(4777,7,12),(1880,8,8),(5282,8,9),(4498,8,10),(4964,8,11),(4997,8,12),(2017,9,9),(3946,9,10),(3530,9,11),(3298,9,12),(0x558805,9,35),(1756,10,10),(4394,10,11),(4936,10,12),(1593,11,11),(3868,11,12),(1525,12,12),(0x26ac16,12,35),(0x9b304,12,47),(0x2f2e7,16,55),(57202,18,47),(383,19,52),(0x3b27b,24,35),(19390,25,50),(0x18b7a,29,47),(62180,32,47),(0x208f89,34,47),(0x872c4,34,52),(0x4ee49,34,65),(0x7917f,35,44),(0xe2d49,35,51),(0x29d441,35,52),(0x1a1635,35,53),(0x12bdea,35,57),(0x167247,35,64),(10375,35,65),(0x758d3,36,52),(0x42c7ff,36,57),(5411,43,46),(45869,43,47),(9828,43,50),(9861,43,52),(461,43,57),(0x4f09a,44,51),(0x158516,45,46),(0xd008c,45,52),(0x1a4fc,45,53),(0x14f4c0,45,55),(0xe6191,45,57),(26970,45,58),(0x142e60,45,65),(38056,46,46),(0x2f2d1,46,58),(12166,47,47),(0x88e7e,47,51),(0x1dbe5,47,52),(0xe99ae,47,53),(0x157cf0,47,56),(47811,50,52),(89440,50,55),(0x4170e,50,65),(13532,51,57),(0x19847,52,55),(0x14c784,52,56),(68133,52,58),(0x4039b,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(697,![2,0,-40,7,-8,2,-11,-9,1,21,26,-1,11]),(483,![10,0,30,10,2,-23,5,-27,-27,35,-3,40,40]),(1128,![14,0,-14,-3,20,1,-36,32,-8,4,-40,-14,36]),(590,![25,0,-13,5,-8,-23,11,18,-12,-40,15,17,11]),(2605,![10,0,24,-13,-32,5,-18,27,-40,16,24,-19,-13]),(88918,![2,0,-4,1,2,0,-1,-3,-1,2,2,-3,3]),(26,![27,0,25,32,0,-32,25,-40,-6,-4,14,25,-10]),(72460,![1,0,-2,-4,2,-1,0,-1,1,-2,1,2,-1])]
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
theorem conclusion : AffineWireTree.Solves t4372 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4372

namespace W113Vega13.C08.N4373
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4373
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4373.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x9b88bb7db1122bd453e9a74,0x1001200111000,[.raw 2 0x1f7f57f 27 0x13b020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x4d40ae96efb9d2f4335b884,0x1002100111000,[.raw 2 0x1fdf57f 21 0x13b02143905300f2d012b081e021b0211100e2d11]⟩,⟨2,0x36e2959c87b3fe06fad1d68,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x3279c0c3c202ee60dbbb1dc,0x120100111100,[.raw 2 0x37df55f 27 0xa3b0a3905380f340a33142206210820021104100a0b2817013a02]⟩,⟨2,0x25ad372675d66bb62f606bc,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x1d373f02252a33c9d6c3948,0x110011020111,[.raw 2 0x35f5fd5 12 0x13402060202020108013b02]⟩,⟨2,0x20e942eb5506d1d2abbe044,0x110211000111,[.raw 2 0x35f5fd5 27 0xb2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815013b02]⟩,⟨2,0x27754532d9894d4d3f752a,0x112011001011,[.raw 2 0x35f5f75 8 0x130020304013302]⟩,⟨2,0x2c5f50fce149f8c2fcd10da,0x110011020101,[.raw 2 0x35f5fdd 12 0x1340206020206013b020104]⟩,⟨2,0x26228d9536e19f67a79c4e6,0x1021011000011,[.raw 2 0x1f75ff5 27 0x13a020a3b0a3905380f340a33142206210820021104100a0b2817]⟩,⟨2,0x37ef535565498315db6ba1a,0x1101001210001,[.raw 2 0x177ddfd 34 0x1913b05340a33019b2f052e01962d062b032a03d623021908125e0e02c519012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4373.length) := [(0x25b9faaf402ca9017eed3ef0,1,17),(0x8e50d0b9ae7c25bda0e8d4c,1,19),(0x181ca8bee54185681ba02bb8,1,25),(0x17218e6a0e684f746e321e44,1,30),(0x380aaf9e26055fe8b2f6480,1,33),(0x237d3fc265a5de4bde481708,3,58),(0x193c9cdefc5b54c37ebf4cc,13,35),(0x54b75b1cba653d75676302,13,43),(0x6756f5e83f615cc8205ed3a,13,52),(0x26e4a1af5f4cc877aec849d8,14,35),(0xa1f9fbff8853f22f5729d78,14,52),(0x1a3df53c72a01a9b16fbbf4,16,43),(0x956e57c317f9a60e1a812f0,16,47),(0x1711ca61ad157df82edea272,16,57),(0xc7263ab3e196eb41cfd93a4,17,35),(0x19cc7bc8212880bdb06785d8,18,35),(0x4842dfdb9aa039b0e08d2a6,18,55),(0x18611024b0e8f72501f9a0,23,43),(0xc4bae152a609cd671c4bd34,24,36),(0x985f3ccaf17254f873e460,24,39),(0x489a2f900d87f67acbf0c2,24,43),(0x3d6a639826e7942a1d90a64,24,50),(0x86352c9fac1bbfa69f33612,24,54),(0x111289d41a7b32c6b9c3d114,24,59),(0x2a60aac7be7e6dfdb9d818,25,34),(0x20aea7c8fec7fc1a6ffc4694,25,35),(0x55f26a81285f35d8c939e8e,25,48),(0x287799f80b23959f01294be,25,52),(0x53bc616bb2ced6fd6bc582a,25,56),(0x10f0fa61410bcadb94f5a8b8,25,59),(0x49fb8b7e2ac7469688ebb8,26,43),(0x1d1f7f92e2752332d464174,27,52),(0x1a446ae7944909062a4487f8,29,35),(0x85a06b03b1325af364d4546,29,47),(0x5a8b94c401efeb3074386b0,29,55),(0x8a4ecc86dd7c99fe202ebb4,30,30),(0x2c6cd50d20fd34ad78e30898,30,36),(0x1d4453377dd3134ed642b88,30,43),(0xcbbc291ce3d5ad209b4b5e6,30,52),(0x86827a0d40117ce3c38b64,30,54),(0x1a78a9003eb7ce5b60d0fcc,31,35),(0x71ebee2e9e7485c381efda,31,43),(0xb4602bff03b5316532214e6,31,54),(0x364213851301e3c86c1d310,31,55),(0xb97d89278a0b1e9141443f4,32,35),(0x31bb9d041dabb2362036ad2,32,45),(0x275a660a5e26058bae27384,32,54),(0x11adf0a17f2b7b39e4160b8,32,56),(0xb36c30327ae4c8a2e2b3044,33,35),(0x647f9b6886a457ca28e2560,33,47),(0x417e63360f0b5ac56c596,33,54),(0x2fba560af3ee8f40fccad56,35,38),(0x164b52d16677bedd6997acd4,36,57),(0x164083cf5be948ec4ecff4,38,52),(0xbe0c7cc1cf996a20fc89f9,39,43),(0x11e7aac506ba6636da17b6,40,43),(0x73cea96dcd345c376f3ea9,42,52),(0x2a3c27d7497dfd470e8817,43,43),(0x15635fa8c46ec9e326abae,43,47),(0x14ddd92f3469aa93c97bb01,43,59),(0x1188273d04fb628af9ae47f7,45,45),(0x107767b3bac0e996b16083e4,45,54),(0x956e8f0021ccd6c7ae33143,46,46),(0x4ce7d5775fcbe3fe38d86e5,47,47),(0x2e3bc4c2a7a832b2bd9e9a33,47,50),(0x353fd2dcc105f0fa667a8ccf,47,56),(0x5d8b07aadac2a0bb7e43a0c7,47,59),(0x1280ec4955443d881d51aa9b,48,55),(0x1c34614fc665b4cfc270afcf,49,57),(0x10a505679d8b0a84aa487fdb,50,50),(0x6f578529256ba15f6508644,50,55),(0x646d38781ed6eeb6a345d74,50,58),(0x3da510c3641f0265d0b077b,51,57),(0x1d5c2d218a45e559e9f92c,52,54),(0x67db3cf2efc6663c9c86c69,52,55),(0x135380d8f79d97dc8d7d733a,53,59),(0x19d7cb8c963477886f8610e,54,54),(0x9afae05d62911a56be236d0,54,57),(0x99ca325e121324ad55b923f,58,58),(0x10eedfceeb260969d355f248,58,59),(0x7ae0321232e5929cbdddb4,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4373 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4373

namespace W113Vega13.C08.N4375
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4375
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4375.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x33010,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x24af8,0x100100121100,[.raw 2 0x37df75f 23 0x13a0205390a370a350534053202190218040e020d0f13]⟩,⟨2,81756,0x200100111100,[.raw 2 0x3fdf55f 8 0x13a020130020c04]⟩,⟨2,0x23740,0x1100101211000,[.raw 2 0x17ddd7f 11 0x12f021939012b012a1907]⟩,⟨2,0x254d4,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,34790,0x112011001011,[.raw 2 0x35f5f75 8 0x130020304013302]⟩,⟨2,94859,0x110010020111,[.raw 2 0x35f7fd5 23 0xf3a05390a370a34053202190218060e0a010f13013502]⟩,⟨2,13584,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,52438,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,38742,0x1120010001111,[.raw 2 0x17f7f55 10 0x1320201360135013006]⟩,⟨2,19751,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,6901,0x120101010001,[.raw 2 0x37dddfd 19 0x1380137013401330130012f020d0139020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4375.length) := [(12654,0,0),(24714,0,1),(23966,0,2),(25513,0,3),(25119,0,4),(24165,0,5),(23974,0,6),(24695,0,7),(24347,0,8),(24913,0,9),(25162,0,10),(24340,0,11),(25687,0,12),(12384,1,1),(24754,1,2),(24663,1,3),(24660,1,4),(24724,1,5),(24707,1,6),(24751,1,7),(24717,1,8),(24698,1,9),(24771,1,10),(24733,1,11),(24707,1,12),(0x130752,1,14),(0x2fda3,1,16),(0x94b29,1,24),(0x39078,1,25),(0x150909,1,34),(0x2cce7a,1,35),(0x6a363,1,45),(0x50e38,1,48),(0x332d9,1,50),(0x11224e,1,58),(0x1472a1,1,59),(11982,2,2),(24515,2,3),(25457,2,4),(24183,2,5),(24538,2,6),(24595,2,7),(24395,2,8),(25969,2,9),(25138,2,10),(25288,2,11),(24297,2,12),(12749,3,3),(24634,3,4),(24538,3,5),(24199,3,6),(24800,3,7),(24546,3,8),(24144,3,9),(24813,3,10),(24143,3,11),(25636,3,12),(12049,4,4),(25190,4,5),(25009,4,6),(24802,4,7),(25016,4,8),(23752,4,9),(24273,4,10),(24411,4,11),(24804,4,12),(12186,5,5),(24656,5,6),(24616,5,7),(24512,5,8),(25594,5,9),(24967,5,10),(25109,5,11),(24378,5,12),(12472,6,6),(24595,6,7),(24707,6,8),(25511,6,9),(24796,6,10),(25276,6,11),(24017,6,12),(0x314365,6,34),(12368,7,7),(24656,7,8),(24804,7,9),(24839,7,10),(24685,7,11),(24728,7,12),(12296,8,8),(25280,8,9),(24849,8,10),(24983,8,11),(24478,8,12),(11733,9,9),(23973,9,10),(24521,9,11),(24272,9,12),(12283,10,10),(24430,10,11),(24901,10,12),(12505,11,11),(24001,11,12),(12937,12,12),(0x17f9b0,12,57),(0x6ba22,13,59),(26138,14,29),(0x52755,14,52),(0x25d75,14,53),(0x3b9a9,15,59),(6074,16,50),(0x58a9b,16,55),(0x48895,16,57),(0x6332a,16,58),(0x23f9b,17,59),(0x30036,19,59),(81916,20,25),(12070,20,54),(82157,20,55),(10264,22,24),(0x91932,24,34),(0x799aa,24,35),(0x3494e,24,48),(0x92b5d,24,59),(0x33d1c,25,29),(3917,25,43),(52538,25,51),(0x4aa8c,25,52),(0x52527,25,53),(0x1ebd0,26,59),(0x5f7a8,29,57),(0xa03f0,29,59),(0x8e65e,32,59),(0x1d5a8,34,43),(0xdf834,34,50),(0x14432a,34,55),(0x124be1,34,57),(0x68edf,35,51),(0x6d528,35,52),(0x1cb744,35,53),(0xeff7e,36,50),(20438,36,54),(0x1fc09,36,55),(0x5b1e8,37,55),(0xce035,39,54),(0x1afe7,39,55),(3757,42,55),(31962,42,57),(60563,43,48),(20742,43,52),(40483,43,53),(0x1f444,44,59),(0x46538,45,53),(0xd3078,45,55),(0xb701e,46,46),(0x24390,47,55),(37638,47,57),(0x29f23,47,59),(66790,48,53),(0xd08f3,48,55),(0xdf59c,51,51),(0x34f9e,51,57),(0xc8366,51,59),(0x213a0,52,57),(52784,53,59),(63605,54,55),(0xf69a5,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1316,![15,0,31,-5,-26,21,14,4,13,-40,-17,-12,0]),(1305,![33,0,-13,33,2,-11,-24,2,-8,-16,8,-24,40]),(94597,![2,0,2,-2,1,-1,0,-4,0,3,-2,0,3]),(0x3ff64,![1,0,-1,-2,-1,-1,1,0,-2,-2,2,4,2])]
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
theorem conclusion : AffineWireTree.Solves t4375 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4375

namespace W113Vega13.C08.N4378
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4378
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4378.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x323716a79572a88281be,0x1002101111000,[.raw 2 0x1fdd57f 10 0x13502013d013b012d06]⟩,⟨2,0x1f2bb9050410650a62244,0x110010002111,[.raw 2 0x35f7fd5 6 0x13d02013502]⟩,⟨2,0x1713efa2dbe04bb8f99c4,0x110010001211,[.raw 2 0x35f7f75 8 0x13d020133020604]⟩,⟨2,0x45b8f9a27fae4e42dc30,0x110210000111,[.raw 2 0x35f7fd5 12 0x13d013b012d022408013502]⟩,⟨2,0xf07524cf58626fbb5cbc,0x110010001112,[.raw 2 0x35f7f57 11 0x13d021935012b012a1907]⟩,⟨2,0x18dae7efc889bd8e25260,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x4e6f52720e9fdc928b3a,0x100100121100,[.raw 2 0x37df75f 23 0x13a0205390a370a350534053202190218040e020d0f13]⟩,⟨2,0x12c117fff1153d6be7c92,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x1ff70be944a644d074ba,0x1021101110000,[.raw 2 0x1f5d5ff 19 0x33b0138013702350134012f012d020f013d02]⟩,⟨2,0x250bd3b2df36232165168,0x210010001111,[.raw 2 0x3df7f55 10 0x13d02013b012f012d06]⟩,⟨2,0x39f5a335da6c7ef96f832,0x200100111100,[.raw 2 0x3fdf55f 8 0x13a020130020c04]⟩,⟨2,0x19f23dc3c857597933e72,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x1dfb97d6f70519a416ba6,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x24e14ca257476da4097a,0x110011001211,[.raw 2 0x35f5f75 8 0x13d020604013302]⟩,⟨2,0xa8966ccbfc610ceb9d30,0x1001100110200,[.raw 2 0x1f5f5ff 8 0x13302013d020604]⟩,⟨2,0x2631cc6c8c8875923284c,0x120101010001,[.raw 2 0x37dddfd 24 0x13b013801370134012f012d020d013b0139013501320209]⟩,⟨2,0x1e873c7453286b1ac2fe,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0xc1874f2f6450eb32dbbc,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013b02]⟩,⟨2,0x2b9eb5d453db520b2e38,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4378.length) := [(0x1567140d13fc202983f1c,1,43),(0x20a1e205dddfaa673e592,3,38),(0x71dffbd7746e337e6dac,3,43),(0x2aa3c879980dd16d77f7a,13,47),(0x17de30253cb90afe3f666,13,55),(0x25729b32e7afc5cb7c90,13,61),(0x1810e782923b917d30f28,14,14),(0x15be69e9955f5345f08de,14,47),(0xbd785d92cae71e0b4e500,14,48),(0x28321a9dfaa87b5229ac,16,32),(0x1318a037f87139b410026,16,54),(0x323580fad3ac1545c719c,16,56),(0x25818ac8fa893351c7fe4,16,60),(0x23533188b4ef04882ee30,17,45),(0x1c66020dd74fff2b9110c,17,47),(0x3c3a5a4388f7daf89458,17,58),(0x32b87ba9003f0b2a2c11c,18,35),(0x92dc2a089b33e6e5360a,18,47),(0xede93283f3f827269f16,18,52),(0x2bf709760cc7d16dd9912,19,46),(0x49bf89bf61969b05353aa,19,58),(0x3aa03b6b10fcf7a144de,19,60),(0x17057459aab7a833dd920,20,25),(0xe5ef29216d3c61d26bb4,20,35),(0x6684017b9b1790d0a9dbe,22,52),(0x236a90ba690d0fd465ee,22,60),(0x873aa3fd1582b239b0cc,23,25),(0x243a639d9738b719eb5dc,23,52),(0x18b7ae151afbdbf767d36,23,57),(0x6e27eff5efd16938863c,24,25),(0x866a61a9db1557ca20d00,24,55),(0x4b84ddc02c4dad2e8732a,24,57),(0x4a26647ce967a6318118,25,27),(0x3ee92129671b61de1854,25,43),(0xa7e76db8b3534d2652,25,45),(0x1a2f98a43f092578d211a,25,48),(0x2a846dcddf2993fc20ef8,27,55),(0x1c91e455cc24474750052,28,47),(0x94cdb15de64e8631394,28,60),(0x1d96591b50331cb0524c2,29,45),(0x6012fa8be24033804836c,29,46),(0x7c537fb027cb26885fc2,29,47),(0x12450b33e096552bfe816,29,58),(0x15a2ead75bdd7923b2040,30,30),(0x1f815955e3ef556cc9772,30,55),(0x124346eef9451df74bec2,31,48),(0x400dbd103426c4bec5320,31,52),(0xefb88c7714e50f56c3c6,32,45),(0x3efce695055f646917bf8,32,58),(0x2582496bdf534ca277316,33,47),(0x93aeadc992b7d1a7a564,34,43),(0x1483beb8e04084791ea04,35,42),(0x2d6b6c08f2df0267dccd,38,47),(0xc77da05aaf1def26e9b,38,48),(0xfcc40c4651612106af90,38,53),(0x10e09e14d811a77f5efb,38,56),(0x3f85feb9150d20a945f42,39,39),(0x1c5a9a255149ccd5c4c2f,39,54),(0x480c910003b2e2e51874f,39,57),(0x7a12d536c121e31820f9,41,55),(0x15f42243c3c31b023129,42,57),(0xf8a40eeba44fe6622939,42,60),(0x954b407925e1a3bbe50,43,45),(0x1b93eb5d674ff7ccfc79a,43,47),(0x16c3a9e32f178df4a7766,43,48),(0xdec063407311babe456f,43,52),(0xcd45e914a425d0e5c2,43,61),(0x4d50bd0f79274ddf53803,45,46),(0x4eac7139a992aa4d2d9c2,47,50),(0xb3303f8c61226c859b549,48,55),(0x6b976be64de78ce2f87bf,50,50),(0x4fb61a210510a933457d0,52,55),(0x9ddbf35d4cfd872905bc,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4378 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4378

namespace W113Vega13.C08.N4379
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4379
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4379.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x23082766a2f066e08c652a,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13d02013202]⟩,⟨2,0x51c6f543b25b06b8952644,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x13d020132012d012706]⟩,⟨2,0x62e069667b43f17e04e556,0x110210001111,[.raw 2 0x35f7f55 10 0x132012d012706013d02]⟩,⟨2,0x69d9a4b8b6a780e258877c,0x2110010001111,[.raw 2 0x35f7f55 6 0x13202013d02]⟩,⟨2,0x2ec4bf7065a7dfe6e12ac,0x1200100111100,[.raw 2 0x1fdf55f 13 0x13a01330132012f0209013002]⟩,⟨2,0x339b9a11ab821b0623e4ba,0x100100121100,[.raw 2 0x37df75f 23 0x13a0205390a370a350534053202190218040e020d0f13]⟩,⟨2,0xc328334f67d28f48018300,0x200100111100,[.raw 2 0x3fdf55f 10 0x13a02013d0132013006]⟩,⟨2,0x26cc3a034801b441ffb9b8,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x2177a4246c22841d0407e,0x201101110000,[.raw 2 0x3f5d5ff 10 0x13d013a013006013202]⟩,⟨2,0x254774adf2322b376e8866,0x1210010001111,[.raw 2 0x1df7f55 10 0x13202013d013a013006]⟩,⟨2,0x5ec80d86fc7ad5f845ac8,0x100100211100,[.raw 2 0x37dfd5f 27 0x13a020f3d0537053205311430052f0a240a230219061602151917]⟩,⟨2,0x2893ba91c50bfb1b3a69f8,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x315357caaca96c388f3a4e,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x7445c6e1ddd6d53fd8569a,0x120101010001,[.raw 2 0x37dddfd 42 0x1963d02de380293374b3603a93402932f4b2d022b052a0226501d1e0e078419013b0139013501320209]⟩,⟨2,0x790594e3c5f134115ae9d6,0x1101001210001,[.raw 2 0x177ddfd 12 0x13d0132012d022308012702]⟩,⟨2,0x1035a92f93e8d8bbe9b20c,0x102101010001,[.raw 2 0x37dddfd 13 0x12d02013b0139013501320209]⟩,⟨2,0x7552a185d741707ef158a,0x1021010110010,[.raw 2 0x1f775f7 12 0x13b01350134020108013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4379.length) := [(0x72aad099d54a0c6443554a,1,43),(0x6cc41dbc70f31ee5f1926c,3,13),(0x3620129fa1286e906b5f14,3,25),(0xdd8c333bccdc16d6f6128c,3,38),(0x50411c46b85d9fd8779fc,3,41),(0x22bb8f1ca994e50a685f62,3,43),(0x155caccf88194bd34655024,13,48),(0x12d90678de556e8cf63c4c,13,55),(0x7f3b2672dfd370288eef6e,14,45),(0x313d46cafdf21773c423cc,14,47),(0x2f4719903a79cb98410626,14,50),(0xe19c35b2dc5fb8af481ba0,16,52),(0x4c25416a5a23b56661b2c6,16,57),(0x1d22871e8820b7af3c80d8c,16,60),(0x5b07a7d17689ff7e9cc66,17,45),(0xf67b05b71ef51079c97224,18,35),(0x2a1fff2e733c9c21c253d2,18,60),(0x17dfabf07eae88fce21de9c,20,35),(0x192933a219f5a7c5d10a8,20,55),(0x5e4c73df4d603ff4a24c2c,22,35),(0x7a5f388c1271972d1ce9a,22,43),(0xcf0d8f45096f1b5ee14ada,22,52),(0x3a009a6209a97cfba0214a,23,57),(0x6685fdddf2bb7892444cfc,24,25),(0x11190f1f85a7e1b1fca873a,24,53),(0x1d6a08b3d20dd42567037ee,24,55),(0x2bb928b74b9b565c38378c,24,61),(0x9e7477ab7ca96b755e488,25,31),(0x3a39c3458c0243c3749f4,25,43),(0xc26d8982b6897442f276fe,25,45),(0x94a9a8da827635b64cecc,25,52),(0x6cbd82aab9ac6115a50dfa,28,60),(0x2aaee8e4e1f887108e740c,29,35),(0x13d1e89d0582c85dba5004,29,46),(0x4df7fcb676ec8556ff6616,29,47),(0x603050082f8ff6a44913c4,29,55),(0x38ba9ea960144af7b177ee,29,60),(0x2d29114633bb0eae1f3318,30,31),(0x60801ea9a50cabd82753e2,30,55),(0x15822f66d1bae388bf83b4,30,57),(0x13a20de78f7eccb2458d2b6,31,52),(0xeba3bc6d3f5c1ca7250706,32,45),(0x112853a6a05ed329d5052ee,32,58),(0x5ac8a9ad90e716716618ac,33,45),(0x1083a883665e325bdbfca4c,33,47),(0x3241c145b58b326f35b4054,33,48),(0xa24e402d4845d1b5575008,33,60),(0x427e509a84a1f243a6411a,34,43),(0x4ced4ea7eaa15cb56ddfc,36,38),(0x21c4f0add573abf9d9a71,38,55),(0x16711b726d686e4343a6425,39,39),(0x35d80f8472e7c3e7083cf0,39,54),(0x249e2a0225cbe4ffbdb13dc,39,57),(0xbcd9c85a361fa0b4dc947,40,52),(0x6385b0ae84def12a9cdbb,41,52),(0xfd09541f7cb96a637cc5d,42,57),(0x14533e4f787135c72ca250,42,58),(0x146026f1335e3dd98cc2c1,42,60),(0x76f5d0ca7c687cfdf9cc,43,43),(0x88397fcc0b8efb88b2d32,43,46),(0x5376ee57de11f5374b0f69,43,47),(0x256776b69428443a86bb46,43,48),(0x2fdbb358bf0d5ae17f83a,43,50),(0x2bb14a8ae704211251ccac,43,52),(0x7ca9da195d40d24e1b84a,43,53),(0x2142918a02e8f9c25bc59ae,45,46),(0x9c7d2a446b5572b0f22c0b,46,48),(0x223d20f4002f64fc79fdb3c,50,50),(0x67ebd81bbc595dafdd700b,51,56),(0x95214b6aceda44829fa5a6,52,55),(0x7b1930fb7add3aa16a597e,53,53),(0xf5c65bd0a06696c0e53138,55,55),(0x595a65cc32146c5dddcce6,56,58),(0x85d7bc997bc8fdee6e37d4,56,61),(0x20eb66d9b033e16351bfc81,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4379 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4379

namespace W113Vega13.C08.N4382
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4382
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4382.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3622c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,69793,0x100100121100,[.raw 2 0x37df75f 23 0x13a0205390a370a350534053202190218040e020d0f13]⟩,⟨2,0x3cdc8,0x200100111100,[.raw 2 0x3fdf55f 8 0x13a020130020c04]⟩,⟨2,0x18ee6,0x1100101211000,[.raw 2 0x17ddd7f 11 0x12f021939012b012a1907]⟩,⟨2,73028,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,57861,0x1120010001111,[.raw 2 0x17f7f55 17 0x13202013c013b013701360135012c020d]⟩,⟨2,0x1db3f,0x110010020111,[.raw 2 0x35f7fd5 25 0x53e053b0f3a05390a370a34053202190218060e0f15013502]⟩,⟨2,21885,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,53588,0x120101010001,[.raw 2 0x37dddfd 37 0x323d1e3c0a382337233623340f2f052d012a08200c1d020e018219013b0139013501320209]⟩,⟨2,17484,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,11551,0x101201010011,[.raw 2 0x377ddf5 10 0x13e013b012d06013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4382.length) := [(13203,0,0),(24158,0,1),(24597,0,2),(26477,0,3),(26178,0,4),(25929,0,5),(26566,0,6),(26801,0,7),(25168,0,8),(25499,0,9),(26392,0,10),(26119,0,11),(25805,0,12),(12793,1,1),(26523,1,2),(26295,1,3),(26202,1,4),(27419,1,5),(26930,1,6),(24931,1,7),(27816,1,8),(26535,1,9),(25274,1,10),(24773,1,11),(25105,1,12),(0xe1d4c,1,56),(13803,2,2),(25470,2,3),(25481,2,4),(27022,2,5),(26839,2,6),(25186,2,7),(27543,2,8),(25998,2,9),(25269,2,10),(25748,2,11),(25170,2,12),(12929,3,3),(26355,3,4),(25431,3,5),(25445,3,6),(26014,3,7),(25000,3,8),(26662,3,9),(26243,3,10),(26426,3,11),(26256,3,12),(13351,4,4),(26070,4,5),(25440,4,6),(25665,4,7),(26279,4,8),(26793,4,9),(25612,4,10),(24695,4,11),(26311,4,12),(13119,5,5),(25593,5,6),(25532,5,7),(26635,5,8),(26532,5,9),(25069,5,10),(25380,5,11),(26084,5,12),(12807,6,6),(26359,6,7),(25820,6,8),(25409,6,9),(25892,6,10),(26505,6,11),(26319,6,12),(0x3ab262,6,34),(0xa0fd2,6,60),(13646,7,7),(24745,7,8),(24974,7,9),(26421,7,10),(26862,7,11),(25984,7,12),(13599,8,8),(27377,8,9),(24756,8,10),(25291,8,11),(25549,8,12),(13455,9,9),(25277,9,10),(23968,9,11),(26312,9,12),(0x178070,9,62),(13717,10,10),(27637,10,11),(26215,10,12),(13931,11,11),(26142,11,12),(12872,12,12),(0x97f7d,13,62),(37375,14,35),(69526,14,52),(0x88989,14,60),(0x653b6,16,55),(0x1d037,17,62),(0x383f1,20,55),(0x2398e,23,62),(0x2f65e,24,34),(0x74146,24,35),(0xdaa0a,24,60),(0x2bd13,24,62),(20729,25,46),(81790,25,51),(0x1a200,25,52),(0x3c5e2,25,53),(0x6f3e9,25,55),(0x1abb1,25,57),(63858,25,58),(0x310fd,27,62),(27903,29,43),(46796,29,62),(0x24b19,30,55),(0x311ec,31,59),(0x3bb6e,32,60),(0x69a70,32,62),(50706,33,62),(0x1aaae,34,43),(0x231110,34,57),(12757,35,43),(0x2e3b6,35,52),(0x22962d,35,58),(0xbe607,35,61),(0xa82e4,36,50),(0xacee6,36,54),(0x98fb8,36,57),(0x459768,36,58),(0x27069,39,54),(0x650be,39,57),(0x7d3b0,39,58),(3272,42,55),(20127,42,57),(4594,43,45),(24128,43,47),(45645,43,48),(27492,43,52),(38327,43,53),(12438,43,59),(0x582bd,44,62),(0x5ef78,45,55),(0x595f3,45,57),(0x36926,45,62),(0xeceff,47,60),(28020,48,55),(0x276a9,50,50),(0xc1005,51,53),(0x4d6c1,51,58),(86518,52,60),(0x3c469,52,61),(0x29ca7,53,53),(0xa33af,53,58),(0x7dcbb,53,62),(0x244bcc,55,60),(0x9a27e,56,58),(0x1a772,56,59),(0x94160,57,60),(0x2d710,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(9038,![1,1,4,-1,-2,2,1,2,3,-4,-3,-2,0]),(153,![7,12,36,-10,-23,19,13,21,26,-40,-30,-20,0]),(612,![23,-1,-24,33,1,0,-20,10,-6,-30,12,-22,40]),(44875,![2,3,-1,-2,1,-2,-2,4,-1,3,-3,-2,0]),(868,![4,-18,9,14,24,20,-6,-36,15,24,-26,-40,3]),(2345,![11,6,13,15,-18,6,-5,15,23,-40,-6,-25,20]),(966,![24,40,14,-18,-1,-20,-25,4,-15,6,-3,11,15]),(503,![26,-11,-37,10,28,-1,-12,18,-15,18,-21,-40,10]),(174,![26,-34,-23,6,-15,-21,6,33,-40,-36,28,38,6])]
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
theorem conclusion : AffineWireTree.Solves t4382 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4382

namespace W113Vega13.C08.N4384
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4384.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,67537,0x1201001011011,[.raw 2 0x1f7dd75 12 0x13f02013e013a0130022408]⟩,⟨2,29027,0x1102001011011,[.raw 2 0x17fdd75 10 0x13f02013e012d012706]⟩,⟨2,57905,0x2101001011011,[.raw 2 0x377dd75 8 0x13f02013e022404]⟩,⟨2,0x1ce62,0x1121001010001,[.raw 2 0x177ddfd 10 0x13e013d012e06012702]⟩,⟨2,88663,0x1101001210001,[.raw 2 0x177ddfd 19 0x193f193e192f192d012b012a3223320f012702]⟩,⟨2,0x20c23,0x100100121100,[.raw 2 0x37df75f 23 0x13a0205390a370a350534053202190218040e020d0f13]⟩,⟨2,0x1ac7d,0x120101010001,[.raw 2 0x37dddfd 37 0x323d1e3c0a382337233623340f2f052d012a08200c1d020e018219013b0139013501320209]⟩,⟨2,69226,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13d0139013306013002]⟩,⟨2,0x2bd3c,0x200100111100,[.raw 2 0x3fdf55f 8 0x13a020130020c04]⟩,⟨2,17146,0x1100101211000,[.raw 2 0x17ddd7f 11 0x12f021939012b012a1907]⟩,⟨2,28408,0x1120010001111,[.raw 2 0x17f7f55 10 0x1320201360135013006]⟩,⟨2,0x187e9,0x110010020111,[.raw 2 0x35f7fd5 23 0xf3a05390a370a34053202190218060e0a010f13013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4384.length) := [(5741,0,0),(11926,0,1),(10903,0,2),(12223,0,3),(12172,0,4),(11287,0,5),(11278,0,6),(12581,0,7),(12183,0,8),(11671,0,9),(11865,0,10),(12144,0,11),(11994,0,12),(6295,1,1),(11597,1,2),(12103,1,3),(11828,1,4),(11031,1,5),(11338,1,6),(12513,1,7),(11947,1,8),(11287,1,9),(11839,1,10),(12800,1,11),(12060,1,12),(0xca9e8,1,14),(5219,2,2),(11920,2,3),(12493,2,4),(10842,2,5),(10965,2,6),(12760,2,7),(12588,2,8),(12680,2,9),(11940,2,10),(12003,2,11),(11703,2,12),(6317,3,3),(11695,3,4),(12206,3,5),(11733,3,6),(11582,3,7),(11441,3,8),(10777,3,9),(12328,3,10),(11421,3,11),(12729,3,12),(0x22cea,3,52),(0x280c93,3,62),(5768,4,4),(12150,4,5),(12166,4,6),(11261,4,7),(11535,4,8),(11668,4,9),(11753,4,10),(11854,4,11),(11918,4,12),(6615,5,5),(12315,5,6),(12583,5,7),(11876,5,8),(11592,5,9),(11719,5,10),(10392,5,11),(11208,5,12),(6005,6,6),(12689,6,7),(12105,6,8),(12141,6,9),(11513,6,10),(11272,6,11),(10978,6,12),(0x2ad344,6,34),(0x25e7fa,6,36),(0x32f437,6,45),(0x36517f,6,60),(6098,7,7),(11281,7,8),(10714,7,9),(11212,7,10),(12405,7,11),(11143,7,12),(5800,8,8),(12000,8,9),(11769,8,10),(11994,8,11),(11818,8,12),(6705,9,9),(11742,9,10),(11843,9,11),(11391,9,12),(6236,10,10),(11465,10,11),(12785,10,12),(6743,11,11),(11642,11,12),(6709,12,12),(43398,12,43),(0x3c205,14,36),(0x7ff5c,14,48),(69119,14,56),(22421,16,43),(85647,18,55),(13722,19,43),(15082,20,43),(0x98422,24,34),(0x6ed45,24,35),(0x431ba,24,45),(0x2b91d,24,60),(0xbc46c,24,61),(77663,25,35),(17621,25,43),(0x59d87,25,45),(29812,25,51),(0x275e2,25,53),(0x241b3,25,54),(0x3c7b0,25,55),(79914,25,56),(0x35ca5,25,57),(0x2f34b,25,58),(8256,29,43),(54229,31,52),(0x53a3c,31,55),(0x5d5a1,31,58),(0x20a97e,34,55),(0xbbbe9,34,62),(0x944b5,35,52),(0x1e0159,35,58),(0x364fb3,35,63),(46823,36,43),(86166,36,50),(0x200a91,36,58),(0x2b7de,36,63),(1568,43,47),(25476,43,52),(35766,43,60),(89268,43,62),(0xd304b,44,55),(0x87830,45,54),(60237,45,55),(0x8d4b4,45,62),(0x2630b7,45,63),(0x3bbe8,47,55),(0x8d1d6,47,57),(0x4548d,48,52),(0x7ec86,48,55),(0x1a17c,50,61),(83741,51,53),(0xbeb29,52,55),(0xf2bda,52,60),(0xd32b1,52,61),(0xdc914,52,63),(0x18904,53,53),(0x18ef6,54,60),(0xb057d,54,61),(0x51e18,55,55),(0x126c9b,55,58),(0x8d96a,55,60),(0xc7363,55,61),(0xbdadf,56,58),(49764,57,61),(0x20bca6,58,58),(0x1da944,58,60),(0x69e78,61,62),(0x31d3e7,61,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(877,![23,8,40,-9,-17,15,19,-27,-17,-12,-3,4,2]),(268,![1,-8,-10,35,2,18,-9,-17,-7,-23,27,-37,40]),(1273,![8,17,-8,13,-3,14,6,32,-7,-40,-10,9,-9]),(636,![11,25,6,8,-1,-40,-25,-5,1,-9,10,33,28])]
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
theorem conclusion : AffineWireTree.Solves t4384 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4384

namespace W113Vega13.C08.N4385
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4385
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4385.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x223da,0x1121001010011,[.raw 2 0x177ddf5 12 0x12e020c04013f013d013906]⟩,⟨2,85422,0x1001201111000,[.raw 2 0x1f7d57f 12 0x13502013f0132012d020108]⟩,⟨2,69884,0x100100121100,[.raw 2 0x37df75f 23 0x13a0205390a370a350534053202190218040e020d0f13]⟩,⟨2,0x25af6,0x200100111100,[.raw 2 0x3fdf55f 8 0x13a020130020c04]⟩,⟨2,87117,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13d0139013306013002]⟩,⟨2,57898,0x1120010001111,[.raw 2 0x17f7f55 10 0x1320201360135013006]⟩,⟨2,0x28831,0x110210000111,[.raw 2 0x35f7fd5 12 0x13f0132012d020108013502]⟩,⟨2,50889,0x110210000101,[.raw 2 0x35f7fdd 12 0x13f0132012d060135020104]⟩,⟨2,58790,0x20110101100,[.raw 2 0x3fd775f 12 0x13f013d013906012e020c04]⟩,⟨2,3554,0x110010020101,[.raw 2 0x35f7fdd 10 0x1340202040135020104]⟩,⟨2,3315,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1deda,0x120101010001,[.raw 2 0x37dddfd 37 0x323d1e3c0a382337233623340f2f052d012a08200c1d020e018219013b0139013501320209]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4385.length) := [(1228,0,0),(2915,0,1),(3117,0,2),(2998,0,3),(2512,0,4),(2939,0,5),(3571,0,6),(2747,0,7),(3550,0,8),(2798,0,9),(3221,0,10),(2889,0,11),(2815,0,12),(1480,1,1),(2977,1,2),(3005,1,3),(2891,1,4),(2962,1,5),(2927,1,6),(2904,1,7),(2963,1,8),(2931,1,9),(2915,1,10),(2905,1,11),(2960,1,12),(0x34e5d,1,14),(80309,1,32),(27390,1,42),(75331,1,43),(0x8c593,1,46),(0x2e4598,1,50),(0x9c1e5,1,54),(0xba0e2,1,56),(0x5557c0,1,58),(1520,2,2),(3101,2,3),(2965,2,4),(2905,2,5),(2674,2,6),(2849,2,7),(2768,2,8),(2919,2,9),(2941,2,10),(2903,2,11),(3285,2,12),(1579,3,3),(2870,3,4),(2914,3,5),(2805,3,6),(2674,3,7),(3011,3,8),(2842,3,9),(3010,3,10),(2866,3,11),(3290,3,12),(1555,4,4),(2845,4,5),(3445,4,6),(2411,4,7),(3350,4,8),(3466,4,9),(2977,4,10),(2831,4,11),(2621,4,12),(1508,5,5),(2944,5,6),(3018,5,7),(2988,5,8),(2701,5,9),(2915,5,10),(2929,5,11),(2854,5,12),(1116,6,6),(3348,6,7),(1975,6,8),(3085,6,9),(2440,6,10),(3276,6,11),(2848,6,12),(0x2e94a,6,29),(5176,6,34),(0xb7896,6,45),(0x572bd,6,60),(1702,7,7),(3266,7,8),(2299,7,9),(3165,7,10),(2969,7,11),(2532,7,12),(1104,8,8),(2694,8,9),(2649,8,10),(2861,8,11),(3440,8,12),(2211,9,9),(2665,9,10),(3045,9,11),(2729,9,12),(1458,10,10),(2864,10,11),(3327,10,12),(1619,11,11),(2523,11,12),(1934,12,12),(0x729d6,12,61),(0x521f0,14,48),(0x20166,14,55),(66886,14,57),(0x37953,14,61),(0x2c13c,16,55),(0x6ed68,20,35),(0x4a533,20,55),(34359,24,55),(67355,25,29),(0x4cb28,25,46),(0x2c8e7,25,52),(0x276ad,25,55),(0x4817e,25,57),(52720,25,58),(0x4bfce,31,52),(74444,31,57),(0x2e45d,32,61),(75345,34,43),(0xe45d6,34,50),(0x34726,35,39),(0x145764,35,45),(0x29bd9f,35,57),(0x15c188,35,63),(0x3998d,36,50),(0x2b75a9,36,55),(0x4dd265,36,57),(433,42,55),(21581,42,58),(82514,43,47),(21509,43,48),(50900,43,52),(21583,43,61),(0x4e551,45,52),(0xe9d6b,45,55),(0x5fb46,45,58),(0x4f214,46,61),(0x3134c,47,55),(0x149eda,47,58),(0xe1b0b,47,61),(0x11b0c0,48,50),(48920,48,52),(0xe3c66,48,55),(0xc0356,48,58),(0x78237,50,61),(0x982d0,52,56),(0x1942b,52,60),(0x48c7b,52,63),(60099,53,53),(0x90b06,53,58),(0xfc25a,55,60),(0x7fd74,55,61),(0xcd0f5,56,57),(0x1e57c0,56,58),(0x9586e,57,60),(0xa6c64,57,63),(0x158dda,58,63),(0x243e8,59,61),(0xfdc75,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(85,![13,0,-3,1,1,3,-36,21,4,-40,10,-29,40]),(0x419f8,![2,0,2,-1,-3,0,0,3,1,-4,-1,-1,0]),(29608,![3,-2,-1,4,0,-1,0,1,-2,-1,1,-2,2]),(158,![6,-18,-23,-33,-10,-29,7,40,-20,29,13,13,-18]),(801,![4,0,-8,-9,-17,9,8,30,-1,-40,1,10,-20]),(1489,![26,0,-8,-1,20,2,-40,17,-32,-6,-13,0,16]),(710,![6,0,19,24,-24,-3,-5,-7,6,-25,15,1,40])]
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
theorem conclusion : AffineWireTree.Solves t4385 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4385

namespace W113Vega13.C08.N4386
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4386
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4386.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,91738,0x1002101111000,[.raw 2 0x1fdd57f 10 0x13502013d0132012d06]⟩,⟨2,0x353f3,0x110210000111,[.raw 2 0x35f7fd5 12 0x13d0132012d022408013502]⟩,⟨2,41578,0x201101110000,[.raw 2 0x3f5d5ff 10 0x13d012f012d06013202]⟩,⟨2,53890,0x100100121100,[.raw 2 0x37df75f 23 0x13a0205390a370a350534053202190218040e020d0f13]⟩,⟨2,65317,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,98388,0x1210010001111,[.raw 2 0x1df7f55 10 0x13202013d012f012d06]⟩,⟨2,65401,0x120101010001,[.raw 2 0x37dddfd 45 0x1963c02de3803a9374b3603a93401963303a92f4b2d022b052a0226501d1e0e089a1b013b0139013501320209]⟩,⟨2,0x1c5ac,0x200100111100,[.raw 2 0x3fdf55f 8 0x13a020130020c04]⟩,⟨2,22697,0x1200100111100,[.raw 2 0x1fdf55f 13 0x13a01330132012f0209013002]⟩,⟨2,85314,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,2852,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,88053,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,50532,0x1101001211001,[.raw 2 0x177dd7d 14 0x1350132012d022308013d022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4386.length) := [(2370,0,0),(7066,0,1),(7197,0,2),(7296,0,3),(6767,0,4),(8124,0,5),(6819,0,6),(6851,0,7),(8573,0,8),(6870,0,9),(8396,0,10),(6133,0,11),(5650,0,12),(2976,1,1),(6085,1,2),(8081,1,3),(7138,1,4),(6511,1,5),(7363,1,6),(7671,1,7),(6847,1,8),(7689,1,9),(8080,1,10),(6269,1,11),(6856,1,12),(0x48c6d,1,14),(0x4551c,1,20),(0x18720,1,24),(316,1,25),(0x619b0,1,31),(0x295c49,1,36),(0x24454,1,43),(0xb9988,1,45),(0x45db27,1,50),(0x1d1343,1,55),(0x1bcf09,1,60),(0x20df07,1,61),(2981,2,2),(7648,2,3),(7338,2,4),(6589,2,5),(7254,2,6),(7280,2,7),(6666,2,8),(7873,2,9),(8099,2,10),(6338,2,11),(6925,2,12),(2784,3,3),(7358,3,4),(7495,3,5),(6837,3,6),(6470,3,7),(7210,3,8),(6703,3,9),(6124,3,10),(7489,3,11),(0x3e81c1,3,12),(18264,3,20),(27729,3,24),(0x30232e,3,47),(0xd336b,3,49),(0xf0a9d,3,51),(0x26079,3,54),(0x118874,3,59),(3410,4,4),(7187,4,5),(7050,4,6),(7242,4,7),(7328,4,8),(6797,4,9),(7031,4,10),(7164,4,11),(7091,4,12),(3063,5,5),(7473,5,6),(7967,5,7),(6487,5,8),(7284,5,9),(6794,5,10),(6927,5,11),(7446,5,12),(3420,6,6),(6446,6,7),(7066,6,8),(7085,6,9),(7149,6,10),(7318,6,11),(7147,6,12),(2581,7,7),(6702,7,8),(7329,7,9),(7399,7,10),(7854,7,11),(7407,7,12),(2838,8,8),(7577,8,9),(6737,8,10),(7804,8,11),(8273,8,12),(3214,9,9),(6260,9,10),(7377,9,11),(6964,9,12),(2529,10,10),(8131,10,11),(7844,10,12),(2855,11,11),(5987,11,12),(2869,12,12),(0x20ce1,14,52),(13164,16,43),(75946,16,57),(0x1ce8b,20,55),(0x3af65,20,58),(0x2550c,22,52),(0x6c7bd,24,55),(0x18fff,24,57),(0x3ecb0,25,50),(0x400a1,25,52),(0x4eed6,25,61),(0x89aac,29,35),(0xa61ef,29,47),(0x43602,29,61),(0x2dfed,30,55),(0x2c0c3,31,50),(0x6d477,31,52),(44884,31,55),(90810,34,43),(0xfc74b,34,61),(0x7e214,35,45),(0x52f26,35,53),(0xb590f,35,58),(0xc3db8,36,50),(0xa1dfb,36,55),(0x1577d2,36,58),(0xbeed6,36,61),(57328,39,50),(0x2a61d,39,58),(0xa656d,39,61),(49412,43,45),(44101,43,47),(76331,43,48),(66933,43,52),(65885,43,53),(0xa54c2,45,46),(39311,45,52),(0x131d3b,45,55),(0x526e5,45,61),(0x6d197,46,46),(0xe98ea,47,58),(0xbacb5,48,55),(29479,49,58),(0xde1d7,50,52),(0x57bf5,52,56),(49441,52,60),(0x1bfcc,52,61),(41841,53,53),(0x4e39b,53,55),(0xc0fcc,53,58),(0x52738,56,58),(0x60990,58,58),(0x687e2,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(446,![4,1,10,0,-5,-14,12,40,16,-17,-23,-10,-10]),(0x21cca,![1,0,-1,0,1,2,-4,1,0,-4,1,-4,4]),(937,![39,22,18,-19,1,-5,-3,-10,-24,-9,-40,35,32]),(265,![40,-37,-35,33,5,-37,13,25,-36,24,12,-8,22]),(4,![9,4,-18,-40,18,-4,2,1,-2,10,-2,-17,-10])]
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
theorem conclusion : AffineWireTree.Solves t4386 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4386

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve4386 : AffineWireTree.Solves t4386 goal := N4386.conclusion
theorem solve4385 : AffineWireTree.Solves t4385 goal := N4385.conclusion
theorem solve4384 : AffineWireTree.Solves t4384 goal := N4384.conclusion
theorem solve4383 : AffineWireTree.Solves t4383 goal := AffineWireTree.combine t4383 l4383 goal solve4384 solve4385
theorem solve4382 : AffineWireTree.Solves t4382 goal := N4382.conclusion
theorem solve4381 : AffineWireTree.Solves t4381 goal := AffineWireTree.combine t4381 l4381 goal solve4382 solve4383
theorem solve4380 : AffineWireTree.Solves t4380 goal := AffineWireTree.combine t4380 l4380 goal solve4381 solve4386
theorem solve4379 : AffineWireTree.Solves t4379 goal := N4379.conclusion
theorem solve4378 : AffineWireTree.Solves t4378 goal := N4378.conclusion
theorem solve4377 : AffineWireTree.Solves t4377 goal := AffineWireTree.combine t4377 l4377 goal solve4378 solve4379
theorem solve4376 : AffineWireTree.Solves t4376 goal := AffineWireTree.combine t4376 l4376 goal solve4377 solve4380
theorem solve4375 : AffineWireTree.Solves t4375 goal := N4375.conclusion
theorem solve4374 : AffineWireTree.Solves t4374 goal := AffineWireTree.combine t4374 l4374 goal solve4375 solve4376
theorem solve4373 : AffineWireTree.Solves t4373 goal := N4373.conclusion
theorem solve4372 : AffineWireTree.Solves t4372 goal := N4372.conclusion
theorem solve4371 : AffineWireTree.Solves t4371 goal := N4371.conclusion
theorem solve4370 : AffineWireTree.Solves t4370 goal := AffineWireTree.combine t4370 l4370 goal solve4371 solve4372
theorem solve4369 : AffineWireTree.Solves t4369 goal := N4369.conclusion
theorem solve4368 : AffineWireTree.Solves t4368 goal := AffineWireTree.combine t4368 l4368 goal solve4369 solve4370
theorem solve4367 : AffineWireTree.Solves t4367 goal := N4367.conclusion
theorem solve4366 : AffineWireTree.Solves t4366 goal := AffineWireTree.combine t4366 l4366 goal solve4367 solve4368
theorem solve4365 : AffineWireTree.Solves t4365 goal := N4365.conclusion
theorem solve4364 : AffineWireTree.Solves t4364 goal := AffineWireTree.combine t4364 l4364 goal solve4365 solve4366
theorem solve4363 : AffineWireTree.Solves t4363 goal := N4363.conclusion
theorem solve4362 : AffineWireTree.Solves t4362 goal := AffineWireTree.combine t4362 l4362 goal solve4363 solve4364
theorem solve4361 : AffineWireTree.Solves t4361 goal := N4361.conclusion
theorem solve4360 : AffineWireTree.Solves t4360 goal := AffineWireTree.combine t4360 l4360 goal solve4361 solve4362
theorem solve4359 : AffineWireTree.Solves t4359 goal := AffineWireTree.combine t4359 l4359 goal solve4360 solve4373
theorem solve4358 : AffineWireTree.Solves t4358 goal := AffineWireTree.combine t4358 l4358 goal solve4359 solve4374
theorem solve4357 : AffineWireTree.Solves t4357 goal := N4357.conclusion
theorem solve4356 : AffineWireTree.Solves t4356 goal := N4356.conclusion
theorem solve4355 : AffineWireTree.Solves t4355 goal := N4355.conclusion
theorem solve4354 : AffineWireTree.Solves t4354 goal := N4354.conclusion
theorem solve4353 : AffineWireTree.Solves t4353 goal := N4353.conclusion
theorem solve4352 : AffineWireTree.Solves t4352 goal := AffineWireTree.combine t4352 l4352 goal solve4353 solve4354
theorem solve4351 : AffineWireTree.Solves t4351 goal := N4351.conclusion
theorem solve4350 : AffineWireTree.Solves t4350 goal := AffineWireTree.combine t4350 l4350 goal solve4351 solve4352
theorem solve4349 : AffineWireTree.Solves t4349 goal := AffineWireTree.combine t4349 l4349 goal solve4350 solve4355
theorem solve4348 : AffineWireTree.Solves t4348 goal := AffineWireTree.combine t4348 l4348 goal solve4349 solve4356
theorem solve4347 : AffineWireTree.Solves t4347 goal := AffineWireTree.combine t4347 l4347 goal solve4348 solve4357
theorem solve4346 : AffineWireTree.Solves t4346 goal := N4346.conclusion
theorem solve4345 : AffineWireTree.Solves t4345 goal := AffineWireTree.combine t4345 l4345 goal solve4346 solve4347
theorem solve4344 : AffineWireTree.Solves t4344 goal := N4344.conclusion
theorem solve4343 : AffineWireTree.Solves t4343 goal := N4343.conclusion
theorem solve4342 : AffineWireTree.Solves t4342 goal := AffineWireTree.combine t4342 l4342 goal solve4343 solve4344
theorem solve4341 : AffineWireTree.Solves t4341 goal := N4341.conclusion
theorem solve4340 : AffineWireTree.Solves t4340 goal := N4340.conclusion
theorem solve4339 : AffineWireTree.Solves t4339 goal := AffineWireTree.combine t4339 l4339 goal solve4340 solve4341
theorem solve4338 : AffineWireTree.Solves t4338 goal := AffineWireTree.combine t4338 l4338 goal solve4339 solve4342
theorem solve4337 : AffineWireTree.Solves t4337 goal := N4337.conclusion
theorem solve4336 : AffineWireTree.Solves t4336 goal := AffineWireTree.combine t4336 l4336 goal solve4337 solve4338
theorem solve4335 : AffineWireTree.Solves t4335 goal := AffineWireTree.combine t4335 l4335 goal solve4336 solve4345
theorem solve4334 : AffineWireTree.Solves t4334 goal := N4334.conclusion
theorem solve4333 : AffineWireTree.Solves t4333 goal := N4333.conclusion
theorem solve4332 : AffineWireTree.Solves t4332 goal := AffineWireTree.combine t4332 l4332 goal solve4333 solve4334
theorem solve4331 : AffineWireTree.Solves t4331 goal := N4331.conclusion
theorem solve4330 : AffineWireTree.Solves t4330 goal := AffineWireTree.combine t4330 l4330 goal solve4331 solve4332
theorem solve4329 : AffineWireTree.Solves t4329 goal := AffineWireTree.combine t4329 l4329 goal solve4330 solve4335
theorem solve4328 : AffineWireTree.Solves t4328 goal := AffineWireTree.combine t4328 l4328 goal solve4329 solve4358
theorem solve4327 : AffineWireTree.Solves t4327 goal := N4327.conclusion
theorem solve4326 : AffineWireTree.Solves t4326 goal := N4326.conclusion
theorem solve4325 : AffineWireTree.Solves t4325 goal := N4325.conclusion
theorem solve4324 : AffineWireTree.Solves t4324 goal := N4324.conclusion
theorem solve4323 : AffineWireTree.Solves t4323 goal := AffineWireTree.combine t4323 l4323 goal solve4324 solve4325
theorem solve4322 : AffineWireTree.Solves t4322 goal := N4322.conclusion
theorem solve4321 : AffineWireTree.Solves t4321 goal := AffineWireTree.combine t4321 l4321 goal solve4322 solve4323
theorem solve4320 : AffineWireTree.Solves t4320 goal := AffineWireTree.combine t4320 l4320 goal solve4321 solve4326
theorem solve4319 : AffineWireTree.Solves t4319 goal := AffineWireTree.combine t4319 l4319 goal solve4320 solve4327
theorem solve4318 : AffineWireTree.Solves t4318 goal := N4318.conclusion
theorem solve4317 : AffineWireTree.Solves t4317 goal := N4317.conclusion
theorem solve4316 : AffineWireTree.Solves t4316 goal := AffineWireTree.combine t4316 l4316 goal solve4317 solve4318
theorem solve4315 : AffineWireTree.Solves t4315 goal := N4315.conclusion
theorem solve4314 : AffineWireTree.Solves t4314 goal := N4314.conclusion
theorem solve4313 : AffineWireTree.Solves t4313 goal := AffineWireTree.combine t4313 l4313 goal solve4314 solve4315
theorem solve4312 : AffineWireTree.Solves t4312 goal := AffineWireTree.combine t4312 l4312 goal solve4313 solve4316
theorem solve4311 : AffineWireTree.Solves t4311 goal := AffineWireTree.combine t4311 l4311 goal solve4312 solve4319
theorem solve4310 : AffineWireTree.Solves t4310 goal := AffineWireTree.combine t4310 l4310 goal solve4311 solve4328
theorem solve4309 : AffineWireTree.Solves t4309 goal := N4309.conclusion
theorem solve4308 : AffineWireTree.Solves t4308 goal := N4308.conclusion
theorem solve4307 : AffineWireTree.Solves t4307 goal := AffineWireTree.combine t4307 l4307 goal solve4308 solve4309
theorem solve4306 : AffineWireTree.Solves t4306 goal := N4306.conclusion
theorem solve4305 : AffineWireTree.Solves t4305 goal := AffineWireTree.combine t4305 l4305 goal solve4306 solve4307
theorem solve4304 : AffineWireTree.Solves t4304 goal := N4304.conclusion
theorem solve4303 : AffineWireTree.Solves t4303 goal := N4303.conclusion
theorem solve4302 : AffineWireTree.Solves t4302 goal := N4302.conclusion
theorem solve4301 : AffineWireTree.Solves t4301 goal := AffineWireTree.combine t4301 l4301 goal solve4302 solve4303
theorem solve4300 : AffineWireTree.Solves t4300 goal := AffineWireTree.combine t4300 l4300 goal solve4301 solve4304
theorem solve4299 : AffineWireTree.Solves t4299 goal := N4299.conclusion
theorem solve4298 : AffineWireTree.Solves t4298 goal := N4298.conclusion
theorem solve4297 : AffineWireTree.Solves t4297 goal := N4297.conclusion
theorem solve4296 : AffineWireTree.Solves t4296 goal := N4296.conclusion
theorem solve4295 : AffineWireTree.Solves t4295 goal := N4295.conclusion
theorem solve4294 : AffineWireTree.Solves t4294 goal := AffineWireTree.combine t4294 l4294 goal solve4295 solve4296
theorem solve4293 : AffineWireTree.Solves t4293 goal := AffineWireTree.combine t4293 l4293 goal solve4294 solve4297
theorem solve4292 : AffineWireTree.Solves t4292 goal := AffineWireTree.combine t4292 l4292 goal solve4293 solve4298
theorem solve4291 : AffineWireTree.Solves t4291 goal := N4291.conclusion
theorem solve4290 : AffineWireTree.Solves t4290 goal := AffineWireTree.combine t4290 l4290 goal solve4291 solve4292
theorem solve4289 : AffineWireTree.Solves t4289 goal := AffineWireTree.combine t4289 l4289 goal solve4290 solve4299
theorem solve4288 : AffineWireTree.Solves t4288 goal := N4288.conclusion
theorem solve4287 : AffineWireTree.Solves t4287 goal := AffineWireTree.combine t4287 l4287 goal solve4288 solve4289
theorem solve4286 : AffineWireTree.Solves t4286 goal := AffineWireTree.combine t4286 l4286 goal solve4287 solve4300
theorem solve4285 : AffineWireTree.Solves t4285 goal := AffineWireTree.combine t4285 l4285 goal solve4286 solve4305
theorem solve4284 : AffineWireTree.Solves t4284 goal := N4284.conclusion
theorem solve4283 : AffineWireTree.Solves t4283 goal := N4283.conclusion
theorem solve4282 : AffineWireTree.Solves t4282 goal := AffineWireTree.combine t4282 l4282 goal solve4283 solve4284
theorem solve4281 : AffineWireTree.Solves t4281 goal := N4281.conclusion
theorem solve4280 : AffineWireTree.Solves t4280 goal := AffineWireTree.combine t4280 l4280 goal solve4281 solve4282
theorem solve4279 : AffineWireTree.Solves t4279 goal := N4279.conclusion
theorem solve4278 : AffineWireTree.Solves t4278 goal := AffineWireTree.combine t4278 l4278 goal solve4279 solve4280
theorem solve4277 : AffineWireTree.Solves t4277 goal := AffineWireTree.combine t4277 l4277 goal solve4278 solve4285
theorem solve4276 : AffineWireTree.Solves t4276 goal := N4276.conclusion
theorem solve4275 : AffineWireTree.Solves t4275 goal := N4275.conclusion
theorem solve4274 : AffineWireTree.Solves t4274 goal := AffineWireTree.combine t4274 l4274 goal solve4275 solve4276
theorem solve4273 : AffineWireTree.Solves t4273 goal := N4273.conclusion
theorem solve4272 : AffineWireTree.Solves t4272 goal := AffineWireTree.combine t4272 l4272 goal solve4273 solve4274
theorem solve4271 : AffineWireTree.Solves t4271 goal := N4271.conclusion
theorem solve4270 : AffineWireTree.Solves t4270 goal := N4270.conclusion
theorem solve4269 : AffineWireTree.Solves t4269 goal := AffineWireTree.combine t4269 l4269 goal solve4270 solve4271
theorem solve4268 : AffineWireTree.Solves t4268 goal := N4268.conclusion
theorem solve4267 : AffineWireTree.Solves t4267 goal := AffineWireTree.combine t4267 l4267 goal solve4268 solve4269
theorem solve4266 : AffineWireTree.Solves t4266 goal := AffineWireTree.combine t4266 l4266 goal solve4267 solve4272
theorem solve4265 : AffineWireTree.Solves t4265 goal := AffineWireTree.combine t4265 l4265 goal solve4266 solve4277
theorem solve4264 : AffineWireTree.Solves t4264 goal := AffineWireTree.combine t4264 l4264 goal solve4265 solve4310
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
    have v4117 : Valid t4117 x := by
      refine push_valid 38 t4116 ⟨l4116, false⟩ x v4116 ?_
      change 0 ≤ evalLinear l4116 x
      rw [e4116]
      exact hpos 3217 (by decide)
    have e4117 : evalLinear l4117 x = signedMass w 3207 := eval_mask w 3207 l4117 (by decide +kernel)
    have v4263 : Valid t4263 x := by
      refine push_valid 38 t4117 ⟨negLinear l4117, true⟩ x v4117 ?_
      change 0 < evalLinear (negLinear l4117) x
      rw [evalLinear_neg, e4117]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e4263 : evalLinear l4263 x = signedMass w 1332 := eval_mask w 1332 l4263 (by decide +kernel)
    have v4264 : Valid t4264 x := by
      refine push_valid 38 t4263 ⟨l4263, false⟩ x v4263 ?_
      change 0 ≤ evalLinear l4263 x
      rw [e4263]
      exact hpos 1332 (by decide)
    exact solve4264 x (fun j => hw.nonneg _) (weights_mass w hw) v4264
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
