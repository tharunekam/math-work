import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1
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

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
def t0 := roots 0 true
def l0 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t3089 := AffineClosure.negative t1 l1
def l3089 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t5985 := AffineClosure.negative t3089 l3089
def l5985 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5986 := AffineClosure.positive t5985 l5985
def l5986 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t6680 := AffineClosure.negative t5986 l5986
def l6680 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t6962 := AffineClosure.negative t6680 l6680
def l6962 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7244 := AffineClosure.negative t6962 l6962
def l7244 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7270 := AffineClosure.negative t7244 l7244
def l7270 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t7271 := AffineClosure.positive t7270 l7270
def l7271 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t7272 := AffineClosure.positive t7271 l7271
def l7272 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t7273 := AffineClosure.positive t7272 l7272
def t7274 := AffineClosure.negative t7272 l7272
def l7274 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,-1]
def t7275 := AffineClosure.positive t7274 l7274
def l7275 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t7276 := AffineClosure.positive t7275 l7275
def l7276 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7277 := AffineClosure.positive t7276 l7276
def t7278 := AffineClosure.negative t7276 l7276
def l7278 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t7279 := AffineClosure.positive t7278 l7278
def t7280 := AffineClosure.negative t7278 l7278
def l7280 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t7281 := AffineClosure.positive t7280 l7280
def t7282 := AffineClosure.negative t7280 l7280
def t7283 := AffineClosure.negative t7275 l7275
def t7284 := AffineClosure.negative t7274 l7274
def l7284 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t7285 := AffineClosure.positive t7284 l7284
def t7286 := AffineClosure.negative t7284 l7284
def l7286 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7287 := AffineClosure.positive t7286 l7286
def l7287 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t7288 := AffineClosure.positive t7287 l7287
def l7288 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t7289 := AffineClosure.positive t7288 l7288
def t7290 := AffineClosure.negative t7288 l7288
def t7291 := AffineClosure.negative t7287 l7287
def t7292 := AffineClosure.negative t7286 l7286
def l7292 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t7293 := AffineClosure.positive t7292 l7292
def t7294 := AffineClosure.negative t7292 l7292
def l7294 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t7295 := AffineClosure.positive t7294 l7294
def l7295 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t7296 := AffineClosure.positive t7295 l7295
def t7297 := AffineClosure.negative t7295 l7295
def l7297 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t7298 := AffineClosure.positive t7297 l7297
def t7299 := AffineClosure.negative t7297 l7297
def l7299 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t7300 := AffineClosure.positive t7299 l7299
def l7300 : Linear 13 := ![1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t7301 := AffineClosure.positive t7300 l7300
def t7302 := AffineClosure.negative t7300 l7300
def t7303 := AffineClosure.negative t7299 l7299
def l7303 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t7304 := AffineClosure.positive t7303 l7303
def t7305 := AffineClosure.negative t7303 l7303
def t7306 := AffineClosure.negative t7294 l7294
def t7307 := AffineClosure.negative t7271 l7271
def l7307 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7308 := AffineClosure.positive t7307 l7307
def l7308 : Linear 13 := ![-1,1,-1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t7309 := AffineClosure.positive t7308 l7308
def l7309 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t7310 := AffineClosure.positive t7309 l7309
def t7311 := AffineClosure.negative t7309 l7309
def t7312 := AffineClosure.negative t7308 l7308
def l7312 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t7313 := AffineClosure.positive t7312 l7312
def l7313 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t7314 := AffineClosure.positive t7313 l7313
def t7315 := AffineClosure.negative t7313 l7313
def l7315 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t7316 := AffineClosure.positive t7315 l7315
def t7317 := AffineClosure.negative t7315 l7315
def t7318 := AffineClosure.negative t7312 l7312
def l7318 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t7319 := AffineClosure.positive t7318 l7318
def t7320 := AffineClosure.negative t7318 l7318
def t7321 := AffineClosure.negative t7307 l7307
def l7321 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t7322 := AffineClosure.positive t7321 l7321
def l7322 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,1,1,-1,-1]
def t7323 := AffineClosure.positive t7322 l7322
def l7323 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t7324 := AffineClosure.positive t7323 l7323
def t7325 := AffineClosure.negative t7323 l7323
def l7325 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t7326 := AffineClosure.positive t7325 l7325
def l7326 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t7327 := AffineClosure.positive t7326 l7326
def t7328 := AffineClosure.negative t7326 l7326
def t7329 := AffineClosure.negative t7325 l7325
def t7330 := AffineClosure.negative t7322 l7322
def t7331 := AffineClosure.negative t7321 l7321
def l7331 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t7332 := AffineClosure.positive t7331 l7331
def t7333 := AffineClosure.negative t7331 l7331
def l7333 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,1]
def t7334 := AffineClosure.positive t7333 l7333
def t7335 := AffineClosure.negative t7333 l7333
def l7335 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t7336 := AffineClosure.positive t7335 l7335
def t7337 := AffineClosure.negative t7335 l7335
def l7337 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,1]
def t7338 := AffineClosure.positive t7337 l7337
def t7339 := AffineClosure.negative t7337 l7337
def l7339 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,-1]
def t7340 := AffineClosure.positive t7339 l7339
def l7340 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t7341 := AffineClosure.positive t7340 l7340
def t7342 := AffineClosure.negative t7340 l7340
def t7343 := AffineClosure.negative t7339 l7339
end W113Vega13.C00

namespace W113Vega13.C00.N7273
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7273
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7273.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x213d69f93d316489a,0x1001020100110,[.raw 2 0x1f7f7d7 29 0x132023c352333192f192b02284624062104200a1e0e1d0a0d46035519]⟩,⟨2,0x7bfe07004f4a503a,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13202053505340533052c1e2414230220021d041c02120a031417]⟩,⟨2,0x14cc1515ff902ce7a,0x100100121100,[.raw 2 0x37df75f 10 0x12b020134012e012c06]⟩,⟨2,0x93fe911a4139e084,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x29756dcebdc209960,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x3c8c346d3e7f86d8,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0x934a168def3a884e,0x1001121110000,[.raw 2 0x1f5d5ff 42 0x9e23502f73203903003902f03902b012a2229232706d22401b42001aa1d01be1901c8180dbd1b013302]⟩,⟨2,0x5f3a9128b7fdcb44,0x110101211001,[.raw 2 0x35ddd7d 27 0x53505340533052c1e2414230220021d041c02120a031417013202]⟩,⟨2,0x80e2768b977b8ee4,0x1011011020011,[.raw 2 0x1d75ff5 10 0x134012e012c06012b02]⟩,⟨2,0x1f817a81ef71a9c6,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0xc6b109e29c04325a,0x1001020101110,[.raw 2 0x1f7f757 27 0x131021e350f33052f0a2d142c052b05253c240820081d040f2817]⟩,⟨2,0xe2066095131355b4,0x110010020111,[.raw 2 0x35f7fd5 27 0x14350a3423331932052d0a2b1e240a2306200a1d040d1917013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7273.length) := [(0xf536b39000e6513e,3,38),(0x8318699503621054,3,40),(0x20d8812f14dbe6020,12,13),(0xa646f481e6491c0,12,38),(0x15d3120aa7434822,12,39),(0xa7a790be7333d580,13,29),(0xd83fb15cd4ce9348,13,49),(0xaa5fafdf43f4f05d8,13,51),(0x35c9e648e6630aae6,13,52),(0x2a2da5c139997b142,13,53),(0x1ab33d4a6fdf3754c,14,32),(0x1bde7d57dc69b440,14,39),(0xb05de33ccf6048f4,14,48),(0x168532f25aea29314,14,51),(0x393fd510b5939c228,16,50),(0x1c3fd2c21a366cf70,16,52),(0x472fea1c4cf1f80a,16,53),(0x8048d9eb9758d5664,17,35),(0x48ce96ba5a67bf610,17,36),(0x139026bee665c7018,18,18),(0x3aad3dd9d6477068,18,32),(0x3e77796f8698abb2c,18,35),(0x185188d378a02b3fc,18,43),(0x33883104dceb543b2,18,47),(0x28142ce473cfaf6aa,18,52),(0x9676b749408e9ec0,19,51),(0x9294a6004821ba54,19,52),(0x1dc165d22e8740aca,19,53),(0x16d245c011db08f8,20,29),(0x18dad80a7f33028cc,20,48),(0x2d783722a3f9494c,21,29),(0xcf8f5d67d107f682c,22,36),(0xa8ff129e7076ede,22,40),(0x1d32cd89a73ac726c,22,44),(0x146c9f9c421d16410,22,45),(0x2a40a4a0cfee4057e,22,51),(0xb52d7bf963068220,22,53),(0x3b42dab8a2a59b8e4,24,35),(0x4059df457c05992d8,24,36),(0xee1a4c5b57af5980,25,29),(0x453d346a7bf698272,25,53),(0x177769337445d0b58,26,51),(0x6734eda37f5364514,27,35),(0xbf5a2d1bd226ea0f0,27,36),(0x83825796e2107468,27,48),(0x1a2111183b775f994,28,53),(0x21769a233606b9064,29,29),(0x423727ae20e633f8,29,32),(0x47bc2a04a4d3be8c,29,33),(0x710618af89e24b52,29,39),(0x31b789936d5df478,29,40),(0x24889d9345bf1920c,29,47),(0x2f8fc6d6538b2054,29,48),(0x1c901779c87160c94,29,53),(0x1e199bae102fc858,31,32),(0xa387b6b1a54858ee,31,47),(0x3339003a2627d6d0,32,33),(0xb88301d554880db34,32,36),(0x2ae4620f287efc25c,32,43),(0x3ccd10b284c738482,32,53),(0x50a7c5a0564e92c90,33,36),(0xe8b42bdf40c22476,33,43),(0x35f8ee3c8cb196d1a,33,51),(0x7f67248f98ec1d4b4,35,53),(0x210ea9dabdb72098,36,42),(0x96158efbece78e52a,36,52),(0x1dc361faad7c00c,38,51),(0x1d20dd60237f7d78,39,49),(0x1bfc548d1a87221,39,50),(0x200ced16c866aa78,39,51),(0x7dce6401eb7ac4a5,39,53),(0x933c43609d7baaf,40,51),(0x15a414be782d28dc,41,52),(0x98d54576abc74a54,41,53),(0x45ac395ba70842a0,42,43),(0x21a4e14eb48b0e7a,42,47),(0x474f37a65aa77b09,42,51),(0xc22b70d018f59a979,47,47),(0x65e41e71d6ae357,48,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 89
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
theorem conclusion : AffineWireTree.Solves t7273 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7273

namespace W113Vega13.C00.N7277
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7277
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7277.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2c15a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013702]⟩,⟨2,0x1d5b9,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x1b77c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2c9d3,0x1001010121000,[.raw 2 0x1f7777f 23 0x1380205370534052e0a2b0a240221041d0215020e0f13]⟩,⟨2,0x21b3a,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,22500,0x110012000111,[.raw 2 0x35f7fd5 6 0x13702013002]⟩,⟨2,0x2bd95,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,63786,0x110101020111,[.raw 2 0x35ddfd5 23 0x5370534052e0a2b0a240221041d0215020e0f13013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7277.length) := [(3199,0,0),(6813,0,1),(6397,0,2),(6333,0,3),(7992,0,4),(6222,0,5),(8382,0,6),(7828,0,7),(6102,0,8),(7855,0,9),(7457,0,10),(7074,0,11),(6115,0,12),(0x2a525,0,29),(0xcad9a,0,53),(0x22f43,0,56),(4397,1,1),(7959,1,2),(7331,1,3),(7083,1,4),(6636,1,5),(7985,1,6),(5798,1,7),(6215,1,8),(7646,1,9),(7624,1,10),(7873,1,11),(8825,1,12),(4199,2,2),(8388,2,3),(6256,2,4),(7135,2,5),(6616,2,6),(6287,2,7),(7635,2,8),(6374,2,9),(8075,2,10),(7646,2,11),(9363,2,12),(25311,2,50),(0x23b8fc,2,53),(4180,3,3),(6292,3,4),(7569,3,5),(7246,3,6),(7379,3,7),(7325,3,8),(5938,3,9),(6769,3,10),(7144,3,11),(7685,3,12),(0x3cd14,3,56),(4144,4,4),(6498,4,5),(7422,4,6),(6870,4,7),(6934,4,8),(7834,4,9),(7283,4,10),(7008,4,11),(6425,4,12),(3795,5,5),(7104,5,6),(8142,5,7),(7286,5,8),(6426,5,9),(7030,5,10),(6908,5,11),(6679,5,12),(3653,6,6),(6668,6,7),(6298,6,8),(7510,6,9),(6601,6,10),(7600,6,11),(8109,6,12),(0xcf8cb,6,56),(4551,7,7),(7417,7,8),(6163,7,9),(5558,7,10),(6426,7,11),(5353,7,12),(4429,8,8),(6241,8,9),(8143,8,10),(6386,8,11),(6226,8,12),(4467,9,9),(7492,9,10),(7716,9,11),(7591,9,12),(3940,10,10),(7133,10,11),(7453,10,12),(0x9b1ee,10,54),(3858,11,11),(8239,11,12),(4781,12,12),(0x5a95f,12,29),(0x6803f,12,33),(0x2333c2,12,35),(0x3d79b7,12,56),(0x1f727,13,54),(18111,14,50),(26959,16,54),(21634,17,50),(0xa1a24,18,35),(43222,18,48),(0x28e38,18,50),(0x60657,18,52),(39076,21,50),(0x197c7,22,33),(73836,29,29),(6032,29,33),(0x100932,29,35),(0x5012f,29,36),(20812,29,46),(0x35a1f,29,52),(0x302a4,29,54),(0x3e70f,29,55),(0x55a2d,32,48),(35249,32,54),(0x1b65b,33,53),(0x5b23a7,35,36),(0x1bbfd3,35,43),(0xfb4a2,35,46),(0x11b1aa,35,48),(0x1d3cf9,35,50),(0x2d3bb0,35,54),(0x1d2d3a,35,56),(0x91206,36,36),(0x1bd20d,36,47),(0x44c407,36,48),(0xf279e,36,52),(0x190940,36,53),(0x32ab2d,36,54),(0x6ed8b,37,48),(0x4c4b8,37,54),(31435,39,52),(1694,39,54),(8241,40,52),(2360,40,56),(0x2ce89,43,47),(0x9f739,43,48),(0x32dd6,43,52),(0xeafa8,43,53),(0xb9fc1,44,48),(0x41304,44,54),(0x7bc8a,45,48),(0x4e32d,45,50),(0x310f3,45,53),(0x69fda,45,56),(0x9c615,46,53),(0x2f323,46,56),(0x65e43,47,48),(0x100acc,47,50),(0x26c08,47,52),(0x89d68,47,54),(0x32659,48,48),(0x1225a3,48,56),(0x328c9,50,50),(0x51ac7,50,54),(0x24d23,51,52),(91085,52,56),(0xec97b,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(91,![40,-3,20,-12,-10,24,-25,-24,19,12,-32,0,-7]),(858,![40,8,-38,24,15,-3,-16,9,0,-23,1,1,25]),(413,![4,16,20,5,-1,-13,9,-23,-19,14,0,20,40]),(419,![10,-1,-23,-13,-5,9,19,22,-40,22,-34,9,-8]),(322,![16,40,-26,37,19,-15,23,5,-30,-30,3,7,39]),(12550,![3,3,1,1,1,3,0,-3,0,0,-4,0,-3]),(1319,![18,-29,-23,16,7,5,-11,40,6,-28,-19,-12,-21]),(291,![32,-2,-38,-33,40,-24,6,-10,-9,31,11,-2,-20])]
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
theorem conclusion : AffineWireTree.Solves t7277 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7277

namespace W113Vega13.C00.N7279
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7279
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7279.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x104fc1102819b6ed34f0,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x3893b39b21ba64c69ea,0x100100121100,[.raw 2 0x37df75f 10 0x12b020134012e012c06]⟩,⟨2,0xc387cd9e5ba27162540,0x100100111200,[.raw 2 0x37df57f 14 0x12b020139013801340132012c0a]⟩,⟨2,0xad993786397fca2f9c2,0x1001010100210,[.raw 2 0x1f777f7 34 0x13202018239019b38193641342833192d5a2b022801260e211a20101d0a0e01cd1b]⟩,⟨2,0x90d1df40d6f1fa995f8,0x1001010200110,[.raw 2 0x1f77fd7 31 0x132020a39053805340f33053001285a24502306210420061d0e1c02124b1b]⟩,⟨2,0x1bdfba06d47bc19f6a2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x398f51f8cde81d78fe4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1d0d5a9aaca7e7f3e88,0x1001010111002,[.raw 2 0x1f7757f 8 0x139022204013802]⟩,⟨2,0x9ac05ea7e30f4ceaaa4,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x631206e29d2e6bba044,0x110012000111,[.raw 2 0x35f7fd5 6 0x13702013002]⟩,⟨2,0x620b847572c1d1617f4,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201380133013006]⟩,⟨2,0x4228ae56b782ba9c6a4,0x110100121100,[.raw 2 0x35df75f 10 0x134012c012b06012e02]⟩,⟨2,0x32b6964e9b8631d1a06,0x1011011020011,[.raw 2 0x1d75ff5 10 0x134012e012c06012b02]⟩,⟨2,0x32e4983b23c28442ee,0x101021010011,[.raw 2 0x377ddf5 12 0x12e012c012b06012f020c04]⟩,⟨2,0x53d5ec77c7a214ab8ee,0x110101001112,[.raw 2 0x35ddf57 10 0x1380133013006012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7279.length) := [(0x26d9e264d3122c3373b4,12,15),(0x325d29c6ac7f84214a64,12,17),(0x369063b06617ac2bb6c,13,13),(0x198ddb761ed48926678,13,29),(0x1d8929625f347650c8,13,33),(0x71d51b5c7fcda99e9a2,13,51),(0x134532ebbd14ab41b4e,14,39),(0x2ebcb22ed2058f32479e,14,51),(0x1691cf487531bc7fed1a,14,53),(0x14160a516ccc0c3ee78,16,29),(0x50832147460728ee484,16,33),(0x1e029ea778b3fd57e50,16,43),(0x48bc5acf8359c15dd72,16,51),(0x14f05b459294613f6668,16,52),(0x6be0b11b84b303111c6,16,54),(0x66bef976fc0dbeb5bc2,16,57),(0x255f2205f634f1927688,17,35),(0x5d05bc20f9a01f6962,18,40),(0x7d0be7698d6ec152db8,18,52),(0x95ee63542271e7c06fe,20,51),(0xe2296f07156c8b6c892,20,57),(0x10a79b827e520ba28c74,21,36),(0x46f24e8f061f21186c,21,44),(0x2910d499b951bdf7b58,22,29),(0x3d25eb79a57325bd8340,22,36),(0xd5034a4a710c75fdcea,22,44),(0x7bb8474ae9413120a72,22,45),(0x43c573e97f7812e01c6,22,50),(0xb380607c68e649ac716,22,57),(0xa6a51997da7ba3a94a6,23,47),(0x510ade384ec04526bd0,24,35),(0x4dd6a7e9a8ff4a1396e4,24,53),(0x128dae832b410481ee52,25,45),(0x192f405f62ed696aaac6,25,50),(0xdc43599697a6e55ba3e,26,51),(0xcc34438fca60d081c2,26,57),(0xb6056e8a054d6a9fea4,27,36),(0x1790ffd78eef8b8f110,29,29),(0x1c8ff044a611e6c7160,29,33),(0x1af1a214b68b5c61050,29,39),(0x274222e243b5843e06,29,41),(0xa7d82b128a4de81c632,29,52),(0xb02e1d74b33249bbe46,29,53),(0x1304f9798673d0f876ae,30,57),(0x5b67bf4aad24c34dbea,31,52),(0x8d9bf722a2a29b3a10,32,32),(0x3b8e196f4b61dfd32cf8,32,36),(0x10318b4a34d1362d6fa6,32,43),(0x1ac140060e29f4dddd0,32,57),(0x9fcb556b7194935cfc,33,33),(0x222652f35ea68bd37e70,33,36),(0x297b76f0023c4108314,33,43),(0x2479a0f3ad5a35117abe,33,51),(0x9d193b6d6d76c875fc,36,38),(0x5a41f75dbd5bcdd572c,36,42),(0x3c4fda4da05d98dc951,38,48),(0x1b0d15a6c82ee800ef,38,57),(0x4afd33466a788288e49,39,50),(0x181062193953d8d5abc,39,52),(0x225a1f0e1a3ca09bddf,39,54),(0x3d7da3b41ee04e61fc0,39,56),(0x11001db6a002daa4f28,39,57),(0x17c4cad24db9684268e,40,48),(0x802a6de9a4c34a3a0,40,50),(0xd8d85491087df2d62b,40,54),(0x9f87f0fb4078f8e1dc,40,56),(0x1ad04d97330786523a3,40,57),(0x27e7b38fe733fd0a1f3,41,54),(0x1419065333422348473,41,57),(0x21b01c25e2f09233b61,42,47),(0x54ceabf23756786785,42,50),(0x41d71ae776021abbb7,42,56),(0x307f4436e173ba15d49,43,52),(0x1721f5741333b464a044,45,45),(0x40ac9f4838f06037597f,47,47),(0x228431eadba23ea9d0ec,49,49),(0xa84ac59f7f1b9e1e90b,51,52)]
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
theorem conclusion : AffineWireTree.Solves t7279 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7279

namespace W113Vega13.C00.N7281
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7281
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7281.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1d33734d203e,0x100100121100,[.raw 2 0x37df75f 10 0x12b020134012e012c06]⟩,⟨2,0x2476714c892a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x12e9b276ddbc,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x18cdcecf2170,0x1000120101100,[.raw 2 0x1fdf75f 19 0x13a020533052c0220021d02190218020d0a0f]⟩,⟨2,0x1a516f26f9c8,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201380133013006]⟩,⟨2,0x5787e82a3b6,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0x6c0e2bb2356,0x1001201111000,[.raw 2 0x1f7d57f 21 0x130020f3a053805370a330532052d081d020f0f11]⟩,⟨2,0x6a20d039c8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013702]⟩,⟨2,0x1c4918fc2c50,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x8feccf0db8,0x110101001112,[.raw 2 0x35ddf57 10 0x1380133013006012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7281.length) := [(0x26416046b8318,12,12),(0x6b19abf199bc,12,49),(0x65769765f68a,13,48),(0x5f63bf956c6c,13,51),(0x21da59df3c16,14,51),(0x5d1c3813ef0,14,56),(0x42fe0c0d6a68,15,48),(0x474f20f024e8,16,35),(0x518b868568ae,18,43),(0x46a79bb8c84,18,50),(0x4ffef682f0ce,19,54),(0xedfe1014ee0,22,43),(0x45fa53355e6,22,51),(0x11010f0e5f08,22,52),(0x61f89b52a224,24,35),(0x4e9ba4a79412,24,48),(0x608f50f5c18a,24,58),(0x48a1a2b9abec,25,29),(0xc1fd8f11b814,25,35),(0x5626b358806,25,52),(0xb3e295fb3e62,25,58),(0x2d9459973b80,26,48),(0x33ee612d38da,26,51),(0xd5287d523b6,26,58),(0x19c0e25e0de6,28,54),(0x6852fb8dbb0,29,29),(0x3f7cc3d0c94,29,33),(0x9159307ff2cc,29,35),(0xa4fb6fb88110,29,36),(0x1ef95fa172ce,29,46),(0xdd4c5403b00,29,48),(0xb5373ee2f4c,29,52),(0x9500f870b91a,29,54),(0x3cc8b0b9dbf0,30,54),(0xe8b9678cfd2,31,58),(0x17fccd2cf4,32,39),(0x48e8a746890c,32,48),(0x422eae026a92,32,53),(0x8d4f3771908,32,56),(0x4f96d66132a,32,57),(0x637f4d6534,33,40),(0x2ffc23bc277c,33,58),(0x75c2f833db74,34,46),(0xc97a7884d3ae,35,43),(0x10aaf7e90eece,35,45),(0x29f602622cb26,35,46),(0x1c0b8de9d208e,35,47),(0x8ffc40d46328,35,52),(0x2eeb750bc0a7c,36,36),(0x95e740657cf6,36,45),(0x6e507c257c4,38,48),(0x2c91302e2b4,39,43),(0x5bf4e523fa9,39,50),(0x209653d1c3,39,54),(0xccebf664127,39,56),(0x36f06f6a5f,40,48),(0x25cdce45b9,40,50),(0x19ccea01dd8,41,54),(0x28e757477f2,42,54),(0x6bc817cee8c,43,53),(0x68b6c3901289,43,54),(0xe96af3caa6eb,43,56),(0x14885ae35c8a2,43,57),(0xb0d94bcfa17c,44,52),(0x1524b4f57402,44,54),(0xbb83a7a8dea,44,56),(0x8571c6a863ea,45,52),(0x42ed0b32e6c9,45,53),(0x4f2d7686457d,45,57),(0x596160121239,46,51),(0x8ceb897bc68e,46,53),(0x5f8468693e75,47,54),(0xb7b9281ba38e,47,58),(0x1127252aa320,49,49),(0x50a055a63a7e,49,51),(0xbdc9817797ba,51,51),(0x90fd795cc959,51,52),(0xfa2e614676e5,52,53),(0x4939e4f223a,54,57),(0xe3c7b46fbe03,54,58),(0x35f205c65c50,55,58),(0x24180cffa4cc,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 71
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
theorem conclusion : AffineWireTree.Solves t7281 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7281

namespace W113Vega13.C00.N7282
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7282
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7282.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x14895d26baaf448b332,0x1001010100120,[.raw 2 0x1f777df 10 0x13202013a0224020306]⟩,⟨2,0x12537184725dbcc8982,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xdf27964b39e63e74e0,0x100100121100,[.raw 2 0x37df75f 10 0x12b020134012e012c06]⟩,⟨2,0x7a31899104c2fcff24,0x1001010101120,[.raw 2 0x1f7775f 8 0x13102013a022404]⟩,⟨2,0x9cb9b09e42b76bbb42,0x1100100121100,[.raw 2 0x17df75f 12 0x12b020c04013a012f012e06]⟩,⟨2,0x6bf215333273f1509e,0x20110101100,[.raw 2 0x3fd775f 8 0x12f02013a020c04]⟩,⟨2,0xcb74e36c38ae86b2b8,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013a02]⟩,⟨2,0xa059aea018b8d7ac4c,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x69b8534cacd8a94ae8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013702]⟩,⟨2,0x83c04545fa9bcd7002,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0x17019f9c68d39be686,0x110010001121,[.raw 2 0x35f7f5d 10 0x1330201390130012e06]⟩,⟨2,0x15ad69560709ed4459a,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x4674dd8ba2db0abb66,0x110012000111,[.raw 2 0x35f7fd5 6 0x13702013002]⟩,⟨2,0x88f9beb016743aaec4,0x1001010210001,[.raw 2 0x1f77dfd 8 0x12d020135020604]⟩,⟨2,0xed6cf72d614918db2a,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201380133013006]⟩,⟨2,0x1a03c20cb507c61e,0x110101001112,[.raw 2 0x35ddf57 10 0x1380133013006012d02]⟩,⟨2,0x93e536a017b9329d18,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x726ed5251aac47184c,0x110101010021,[.raw 2 0x35dddfd 8 0x13a022404013102]⟩,⟨2,0x8e6d7944d868f1940,0x1001101110020,[.raw 2 0x1f5d5ff 10 0x1390130012e06013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7282.length) := [(0x5bc0e9ff08dd21d9550,3,26),(0x7890d6cfed4ecab1f88,12,13),(0x19400543be699ba2a48,12,16),(0x1d2c219b62a8f52fe16,13,51),(0x127d37ef6c2fa46051c,13,56),(0x400ebfcf2a06ebeca0,13,58),(0xd8f42627d9372aeaa0,14,36),(0x142174713da120e0e0,14,39),(0x37bd22e0443d27e859e,14,51),(0x105780fe991ce585a84,16,52),(0x31d70cd72458c5a68d6,16,54),(0xfc2c96153e06e5a24,17,35),(0x52495365ae3043b16e,17,49),(0x17350c5bdb1636e46fc,18,35),(0xcd915760a2d4c86ffc,18,43),(0xa52daeb478e9eed6ec,18,45),(0x7895624b7fb692c25e,18,47),(0x29d01e2b0a69e750d04,18,50),(0x17a4f938284a8a7555e,18,52),(0x4fb039be1e12ba36c80,21,36),(0x2ed70ae349c018c8558,21,50),(0x276193d8e7ffffecb1c,22,36),(0xf233da0c27044571f2,22,43),(0x241c28929c17cff1602,22,45),(0x2e6e769ab0b40f4bb00,22,46),(0x438df48e0e480b82cc,23,48),(0xe23043d8a8f58669894,24,35),(0x8cdf069c25d98cc2e94,24,36),(0x2dcd6d8345bc27e18c4,24,53),(0x1181afa994d3939d1c4,25,35),(0x106d476678fe3bfaea0,25,45),(0x4206e3fcb8749b0beb8,25,47),(0x91474aebc52294f1a0,25,48),(0x252376eb96d34c661a0,26,36),(0xbbd95bc63925d2e8e2,26,51),(0x177f69bcf024e03ef24,29,29),(0x5102efb3a524bf87f8e,29,46),(0x1b62ec477df9c054094,29,47),(0x40b9a419d5721758ae,30,54),(0x8f6462f969235e72a,32,39),(0xcad22ec5d194279488,32,57),(0x391ead707e0d845c5dc,33,36),(0x22414367a8b15cd38e6,33,51),(0xbfc0eef6a926b62cfaa,35,50),(0x100439076559672da4c,38,48),(0x22dbf631020ae7d690,38,56),(0x14ec1d64dc0c7924ba,39,46),(0xd4dc4d0471053d9e5,39,52),(0x3b9b355d3fb5545ac5,39,54),(0x1382e989e209324d4,39,55),(0x2803d2568b035e5f1a,39,56),(0x29f511e5eee7648ea7,40,45),(0x10fbd346f3a0c808b,40,46),(0x13814cb76b892a6157,40,48),(0x6d6fa97b87e35e69ca,40,54),(0x29c2d10925c2936cd8,42,47),(0xafd48fb4fa4a3c202c,43,47),(0x203bbaf98064645cab8,43,50),(0xa21d6211f1a6d9e8e18,43,56),(0x41eb839c82b8b8b2624,43,57),(0x4142d130fc7c100b23e,44,46),(0x4045d3d85d738d7924e,44,54),(0xe7b48b56e8d050d835,44,55),(0x195b2c91e91dc613452,45,45),(0x77e245be1d13ef093c,45,47),(0x5eaa73ce4cfaf05e069,47,47),(0x1b845a6d06d521c7eb6,47,56),(0x4afa19fbb6cd0b7d0c5,47,57),(0x3c16097200856baee7,48,48),(0xe89c4df54a4b164294,49,49),(0x16c2cec45c5468d6337,49,52),(0x504867b075a2fe3aa99,50,50),(0x59ebbc1edcdf1bd7837,51,52)]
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
theorem conclusion : AffineWireTree.Solves t7282 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7282

namespace W113Vega13.C00.N7283
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7283
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7283.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2cb88a123490e114,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xe611856aec5a832,0x100100121100,[.raw 2 0x37df75f 10 0x12b020134012e012c06]⟩,⟨2,0x12478cfb42b2d300,0x1001100112000,[.raw 2 0x1f5f5ff 8 0x137020133020604]⟩,⟨2,0x4b129714c968470,0x1002100111000,[.raw 2 0x1fdf57f 19 0x137020536052c052b0220021b0219040e0f0f]⟩,⟨2,0xf10be7f112d2a08,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13702053314240220041b0219020e0f0d]⟩,⟨2,0x76e00bf0a4ac8bc,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0xba5e10b4d060f6e,0x1001100211000,[.raw 2 0x1f5fd7f 23 0x1370205330a2c0a2b14240a23022002190415020e0f13]⟩,⟨2,0x4f615e294bca264,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x2040e9ef9007808,0x112011000111,[.raw 2 0x35f5fd5 19 0x536052c052b0220021b0219040e0f0f013702]⟩,⟨2,0x1dea1b910fd9026,0x1001011020011,[.raw 2 0x1f75ff5 29 0x12e020f370a3414330532052f052d0f2b14220e20081d040f040e3719]⟩,⟨2,0x8d8406e96958bb8,0x110011020111,[.raw 2 0x35f5fd5 21 0xa3305320a2e052d0a240620021d020e0a11013702]⟩,⟨2,0xb2d4b73001c88be,0x1001010210001,[.raw 2 0x1f77dfd 8 0x12d020135020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7283.length) := [(0x1582d371a9e7a5d2a,0,43),(0x1cdd6e5412a7c9ec,0,47),(0x4a70dbfd54e0c336,3,46),(0xa8d39ba5a14a600,6,32),(0x1d9d308fd4ea2ec4,12,13),(0x164d5305cbdb38be,12,46),(0xa780b4d5650414a2,12,52),(0x5ae21492b419198,13,33),(0xb41952f6d223d5e,13,46),(0x54a1c2f644147cc6,13,51),(0x10ece569bd3fc758,13,52),(0x1eb78bec6fdd9de4,13,55),(0xbab99b0e1a13c30,15,36),(0xa611154ac580ad4,16,33),(0x18402e31bf47fc8,18,32),(0x1b69c828e373b64,21,32),(0x62bf07518177a0a,21,43),(0x8499139b5dcbd84,22,46),(0x646fd39994d2c1e,22,54),(0x2531b9686f1666c8,23,35),(0x4848b8d552642be0,23,36),(0x6ba0902b53ef130,24,29),(0xc607c02de44e866c,24,35),(0x335d98a0be0143d8,24,36),(0x37913a226dd4956c,24,55),(0x1d647affb744eb94,25,29),(0x27e6211f80db97cc,25,33),(0x6e7b3e3680b83704,25,35),(0xe2adb0a07d20ec48,25,36),(0x1cdf3a694615024e,25,47),(0x1d638f80e7907770,25,54),(0x8923adea26d40e48,26,35),(0x807fccda79793044,26,36),(0x44f9dc3c0fda5ee2,26,55),(0xfb7d189be502d38,29,29),(0x1191cc3ee13de34,29,30),(0x142c8d788c3930,29,38),(0x4b7f2569a0d77c,29,40),(0x5d6b09f417aaec,29,41),(0x36828ec6ab10cf48,29,43),(0x388880f9d10d8db2,29,47),(0x224334aa12beee6,29,55),(0xf02b8b01c95c25c,31,36),(0x20637ac0e500ef98,31,43),(0x31172425f4b46fa0,31,47),(0x3c9aff1ed7ff1cda,31,50),(0x4063a623fc7dc732,31,51),(0x1ec47d4ac076906,32,42),(0x40105920287c514a,32,48),(0x68f31f9d7d41f69a,32,53),(0x7a3bed349ade60a8,33,36),(0x126d278c48e2092,33,39),(0xbc5f42b3369f36,33,46),(0x13bc1e8df7b8975a,33,48),(0x6c4e133d2d6051e8,33,51),(0x18310359c8bd81c,33,55),(0x3250478f47250d0,35,38),(0x1b4983c1d9d36bc4,36,43),(0x138e3bf1415b0dce4,36,47),(0x56721ccd06b2328,39,46),(0x2172ff549cb3568,39,51),(0x61b30a278a17e82,40,46),(0x1a4cad51e1ae29e,42,43),(0x128073c5d579030,42,50),(0x606473e036902d2,42,54),(0x6fd54b5bcd0f67b1,43,47),(0x3533cfcb57662618,43,48),(0x4ede943258b481c8,43,50),(0x1209db7e88a39c463,44,46),(0xc7a6db4472131da1,44,52),(0x61ad05f3de22e66a,45,54),(0x686ec26b0d74e1c4,46,48),(0x6c7e8850c9f6bd09,47,47),(0x23cd197af9d40a93,48,51),(0x9c7ec94ac65f9ad3,48,52),(0x8bb62f1d8164ad47,50,50),(0x12e3b5c2f0ee1e93,50,54),(0x7ef8dfb3e23a34fd,51,52),(0x313231fc0126d76,54,54),(0x19c97e2f213ae461,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 86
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
theorem conclusion : AffineWireTree.Solves t7283 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7283

namespace W113Vega13.C00.N7285
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7285
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7285.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x36e9e06388,0x1001010100120,[.raw 2 0x1f777df 25 0x13202193714240221021f061d021802170214021202102315]⟩,⟨2,0x134d83c7bb8,0x1001010101120,[.raw 2 0x1f7775f 23 0x131020a3705360532052f052d14240221061d020e1413]⟩,⟨2,0x28b739b76a,0x210010001111,[.raw 2 0x3df7f55 8 0x133020136020904]⟩,⟨2,0x25898dc06a,0x110020001111,[.raw 2 0x35fff55 29 0x13302233619320a30232f232e052d052c01260a1d021b021808174119]⟩,⟨2,0x5a72dcb294,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x34780e7d68,0x1201101110000,[.raw 2 0x1f5d5ff 8 0x136020904013302]⟩,⟨2,0x78928d2138,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xe50c6a4dc0,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x9104c1eb28,0x1001101211000,[.raw 2 0x1f5dd7f 25 0x130020f3619330a320a2f052d052b0a23061d04150a001415]⟩,⟨2,0x757e630500,0x110101011021,[.raw 2 0x35ddd7d 25 0x193714240221021f061d021802170214021202102315013202]⟩,⟨2,0x3930889190,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x766f2d3c8,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x66529db138,0x111021000011,[.raw 2 0x357dff5 12 0x12c02012f012e012b020c08]⟩,⟨2,0x66764dd180,0x110101211000,[.raw 2 0x35ddd7f 34 0x3db3701e13601e1327d3002de2f7d2b01290e28052764205a1d05d5170132020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7285.length) := [(0xd8721e05a0,0,13),(0x34e2766cb78,0,44),(0xcd917e06b20,0,50),(0x11efafbf238,0,54),(0xe12c8843f8,0,55),(0x83d46c1d0,2,39),(0x291fc22f4d0,12,45),(0x95662c8d7fc,12,51),(0xc14d6c7bef0,12,55),(0x11a5076d0ca,13,51),(0x34f4ef0230,14,14),(0x19ea254cb0,14,29),(0xed3005fa0,14,36),(0x970ab6c40,14,39),(0x2b9a9fdd30,14,44),(0x20745c2daa,14,51),(0x176f5a6caf8,14,54),(0x705807bd40,15,51),(0x1568b547346,16,51),(0x15ebeb39980,16,52),(0x19826f55e0,17,47),(0x9cddea18c8,17,50),(0x977f777100,18,35),(0x1b38f92cd10,18,43),(0x18bcc81a1d8,18,45),(0x1b0ac2c3928,18,50),(0xccd6c43698,18,52),(0x12daeee2a78,18,55),(0xa226894478,20,45),(0x21528cc0cb0,22,45),(0x13afa4fb858,22,47),(0x6cfaa533d8,22,51),(0x11e59748740,22,54),(0xb8d481700,24,24),(0xe3cf535afd0,24,36),(0x42e4e453848,24,45),(0x3981f10d0,24,46),(0x3bf31ef7b0,24,47),(0x31178476bc,24,48),(0x10d89e533f4,24,49),(0x1974e3608e4,24,50),(0x31d06fc320,24,52),(0x5dcd4284e0,24,54),(0x5dc33a61fe8,24,55),(0x249ce7862d8,27,47),(0x4ee9c83510,29,29),(0x3c6a1deb40,29,31),(0xf61b8a2b0,29,33),(0xf77ae3b7b0,29,36),(0x264fb0ec150,29,46),(0x25f08e42f00,29,54),(0x1bedf0bff0,31,50),(0x2fa6ebcece0,32,36),(0x83d07af8c90,33,36),(0x1b6d51bc28,33,47),(0x83db49a5fc0,36,45),(0x2a05b23ec38,36,46),(0x1ee80c53be8,36,50),(0x122f584d7f8,36,52),(0x8ac27eb7f4,38,48),(0x1a8ad0ff03,40,51),(0xef7d46fe0c,43,43),(0x2efe9c02cc8,43,47),(0x27968c88,43,52),(0x237c0a8e838,43,53),(0x148585bdf8c,45,48),(0x14be4095a0c,47,47),(0x180482c1130,47,48),(0x2bcfabe51e0,47,49),(0x2383a416fbc,49,49),(0x6cb71555bc,49,50),(0x1ec3df02870,49,52),(0x5b92a1b158c,50,50),(0x1517c8d810e,51,51),(0x955231564f,51,52),(0x43620310376,51,55),(0x193ea0bbb00,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 65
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
theorem conclusion : AffineWireTree.Solves t7285 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7285

namespace W113Vega13.C00.N7289
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7289
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7289.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x9da87b57a5b64,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0x3913597023f4a,0x1201101110000,[.raw 2 0x1f5d5ff 30 0x1af3832370293363232042a01275a1d141c0a124611140e03db17013302]⟩,⟨2,0xaa89ce9f6d004,0x1001201111000,[.raw 2 0x1f7d57f 23 0x1300205390f3705361933052d14240221061d021b1913]⟩,⟨2,0x3f51cbf097150,0x210010001111,[.raw 2 0x3df7f55 30 0x1330201af3832370293363232042a01275a1d141c0a124611140e03db17]⟩,⟨2,0x809e808e3050,0x110020001111,[.raw 2 0x35fff55 37 0x133024b3802933702c5364b3002c52f03902e02270d261e1e01821d64191418321706d21b]⟩,⟨2,0x31185e38c706e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0xb5be53ee055f4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3de8a29d823fa,0x100100121100,[.raw 2 0x37df75f 10 0x12b020134012e012c06]⟩,⟨2,0x10d036a915f30e,0x1001010121000,[.raw 2 0x1f7777f 27 0x138020f390a370a360f2d052b16210220061d041b0219040e2d17]⟩,⟨2,0xb49cb1644264e,0x1001020111000,[.raw 2 0x1f7f57f 17 0x1380205390536052d0221041f041b0f0d]⟩,⟨2,0x227481cbbaaf6,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0xc722647764fe6,0x2011010001111,[.raw 2 0x3d77f55 6 0x13a02013602]⟩,⟨2,0x6cb5c917722b8,0x110101020111,[.raw 2 0x35ddfd5 27 0xf390a370a360f2d052b16210220061d041b0219040e2d17013802]⟩,⟨2,0x16a0563c781ec,0x10120101100,[.raw 2 0x3ddf75f 33 0x12f02233819373c366e3301d22e192c642b02270e1d0a131412180e1a0d01eb1b]⟩,⟨2,0x5b467867a08f6,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f02053605330a32052e14230221041d04120a0c0f13]⟩,⟨2,0x30ca720080376,0x1011011200011,[.raw 2 0x1d75ff5 12 0x1390130012c020008012b02]⟩,⟨2,0xae676a992849c,0x1010010200110,[.raw 2 0x1df7fd7 12 0x139020130012c012b020008]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7289.length) := [(0xb7eb690798ec,14,29),(0x36f3a5c485243a,14,48),(0x170331469f376,14,49),(0x2a845b0194e994,14,50),(0x9cf7a3e6b92ca,14,56),(0x111da10afc402,15,56),(0x83127fd52f478,16,51),(0x18f346a91c66cc,18,36),(0x24ec2cda9e2b1e,18,43),(0x2f10fcd22ba84a,18,45),(0x51b860886bede,20,57),(0x24de281f101b44,21,29),(0x27d29a86b2486c,22,36),(0x1031f0d988726c,22,45),(0x175d0089a4ecd4,22,46),(0x30fc86118f692e,22,57),(0x1f658bec76ad20,24,48),(0xf5b277a81ba26,24,54),(0x2b482fd0d66ca8,25,36),(0xcc5399175b920,25,45),(0xf29b772f87160,25,56),(0x421a281362c7c,26,56),(0x6240f3f1b4d74,26,57),(0xa68a1423b2950,29,29),(0x2966f7cead690,29,33),(0xf2f301dc4b9dc,29,43),(0x64e62b559cb50,29,45),(0xac3e9788cd5d6,29,50),(0xfe3bd407ac056,29,52),(0x89fbd1c5562e4,29,55),(0xa21d5e51926f2,29,57),(0x83ca9159365fe,31,47),(0x1d9899c4d8b9e0,32,48),(0x1505437fd45a3a,32,50),(0x8b0aac762f43c,32,56),(0x1292f4542e566a,32,58),(0x99b8b391106ca,33,53),(0x1612203af69e7e,33,54),(0x420003322f672e,33,57),(0x219abc2f0acba,33,58),(0x3db5c411a673e,34,45),(0x15e690b727312c,35,43),(0x434da733360f4,35,50),(0xc30d170fc2d7dc,35,55),(0x370948c782226,36,40),(0xfd4bd068f87f,38,56),(0x4d7628d4bf75,39,47),(0x3917c93c2c2c6,40,51),(0x160e3bd4d4803,42,50),(0xbc42265097b312,43,53),(0x481fe69ab53ca7,43,54),(0x2e6bffdcbb294,44,55),(0xea33e35ddd1f3,45,50),(0x49632b867ac95d,45,53),(0x78e7240643415f,45,56),(0x865cbcb5834744,46,53),(0x88af9dcc66a1eb,46,56),(0x7b93626dc0060f,47,47),(0x37d8a44fb8c78,48,55),(0x45de2e1398529b,49,54),(0x1b1deab949be2a,49,57),(0x48d462c84b85,50,50),(0x6e7afc9724f04a,50,55),(0x5d31391f6b2e93,51,51),(0xa1193a2fc6be6,51,52),(0x5415e7f25e46f8,51,57),(0x6143cf2f6c1396,51,58),(0x46b87574442959,52,53),(0x422829591e3cd6,52,56),(0x239d370ccfdfdd,52,58),(0x42712ec530095b,53,57),(0x62e704300e98bc,54,58),(0x1cac97bd4146ff,56,56),(0x1dde2a51084b0d,56,57),(0x294cd69d4ea1df,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 77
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
theorem conclusion : AffineWireTree.Solves t7289 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7289

namespace W113Vega13.C00.N7290
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7290
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7290.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x5e05ac8982de23c9ea,0x1011010200111,[.raw 2 0x1d77fd5 33 0x14390a34142d052b012a0220081d041b061a10160215040e4619013a0133013006]⟩,⟨2,0x55c882541c7bce446,0x1211010001111,[.raw 2 0x1d77f55 23 0x538053714330530041d02160211020e140c0f13013a02]⟩,⟨2,0x31ed0f58539043e9b80,0x1001010200110,[.raw 2 0x1f77fd7 16 0x13202013a013401330130012c02000c]⟩,⟨2,0x1a895bba4e65fc40442,0x1001201111000,[.raw 2 0x1f7d57f 23 0x1300205390f3705361933052d14240221061d021b1913]⟩,⟨2,0x2019d6557744753efc6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1ee0de535734eb10ab0,0x1001121110000,[.raw 2 0x1f5d5ff 24 0x323a19373230322f642e012a022902260a18019613013302]⟩,⟨2,0x166a8464804d8ec74aa,0x1201101110000,[.raw 2 0x1f5d5ff 30 0x1af3832370293363232042a01275a1d141c0a124611140e03db17013302]⟩,⟨2,0x195071b9df76b0c48ec,0x210010001111,[.raw 2 0x3df7f55 30 0x1330201af3832370293363232042a01275a1d141c0a124611140e03db17]⟩,⟨2,0x11880ee53ecf41bf4e6,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x61da86ce02fc24d43b4,0x1001010121000,[.raw 2 0x1f7777f 23 0x138021e3a1e3905371e2d012a30210c1d0a180c0e5a13]⟩,⟨2,0x1d992f819696d3faac4,0x201101110000,[.raw 2 0x3f5d5ff 10 0x13a0209040133020c04]⟩,⟨2,0x19647bad54ac6d902f8,0x100101211000,[.raw 2 0x37ddd7f 33 0x13a013301300614390a34142d052b012a0220081d041b061a10160215040e4619]⟩,⟨2,0xd35e0046bac25f48f8,0x1010010201110,[.raw 2 0x1df7f57 14 0x1390133013006013a0209020006]⟩,⟨2,0x24231883205c04f8418,0x110121000111,[.raw 2 0x35ddfd5 28 0x3c3a3c39192e3c2d022a462422213a1f301b0a0f0e0e028917013802]⟩,⟨2,0x138c6b1e2b93bf2ffce,0x110101020111,[.raw 2 0x35ddfd5 23 0x1e3a1e3905371e2d012a30210c1d0a180c0e5a13013802]⟩,⟨2,0xd4e9eb6cdd0d41099a,0x1001120100100,[.raw 2 0x1f5f7df 16 0x13702013a013402330130012e012c0c]⟩,⟨2,0xfab669e3637b21e264,0x1011011200011,[.raw 2 0x1d75ff5 12 0x1390130012c020008012b02]⟩,⟨2,0x9bd2f2770119e232ca,0x10120101100,[.raw 2 0x3ddf75f 33 0x12f02193a2338193723366e3301b92e4b2b02270e1d0a131412180e1a0d01d21b]⟩,⟨2,0xddca4c332001bf4f52,0x110101211001,[.raw 2 0x35ddd7d 16 0x13a013401330130012c02000c013202]⟩,⟨2,0x54d9466d55854944d8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7290.length) := [(0xba2fa5115a3e7379fc,12,26),(0x18217141f814885efa2,13,51),(0x7edfffe42bf6520e94,14,16),(0x159d04925371053a8a0,14,18),(0x358c032f730b3f365c,14,39),(0x211caeea3628b6818,14,40),(0x75a0488ccc023454716,14,51),(0x43547f734e25a90bfa2,14,52),(0x32c70524a3130b74a38,14,53),(0x3c3813ee781bf8cc40e,16,51),(0x1f706a7d50f74c7d314,16,52),(0x31a9cfa93cfb6f98584,17,29),(0xcf7c543aa74192e956,17,43),(0x5a19f88ddd5098f2308,17,52),(0x1b5afb54698d9f77a72,17,54),(0xde1f807edc873c8ce4,18,32),(0x130267bc6cb05b58c9e,18,43),(0x9bbcd9c0504e397561e,18,45),(0x59b26d0c6f3a1c29338,18,58),(0x16a0a7ab32f0aab638c,19,29),(0x8e24560f9be84460262,19,52),(0x9527dc39b23dc0d6884,21,29),(0xaace460abc533f0fd48,22,36),(0xbcb087a76eed156b90a,22,45),(0x22bb91d261c2a4ddeea,22,52),(0x1a5ea36b37f34c8c72c,22,54),(0xc3c34b394e1e3979eb2,22,57),(0xa45ac8e12728782ab4,23,56),(0x4ed50f0e2659995d5c,24,48),(0xc9e9b0cf4c3958a6a10,24,57),(0x1ed88517f4456cab6d2,24,58),(0x24a75e0dbb52fd2fba0,25,29),(0x3bc24ed9a4c7284b28e,25,55),(0x23474fa943f398209d0,25,56),(0x8c1ab8f0ac686a46e9a,26,56),(0x4d3aa9a977084a2eef6,27,48),(0x7da1971bffa6298c68,28,29),(0x8e57ebf9e267bfdbb2,28,45),(0x23e311c18c3cf7c2cc8,28,55),(0x32ea84b99e68cabc142,28,58),(0x2157771355c5ce1268c,29,29),(0x3ec0c42601eb6a68790,29,32),(0x11c2fd792ddba64d9e,29,41),(0x2720d4feae4ca47f02a,29,45),(0x33a3f0d5f946cf03cb6,29,50),(0xb5e35d24342f2fd70c,31,51),(0x1313e492086d98a0dec,32,55),(0x7ad6386053ebe10374,33,52),(0x207477fa5c44233a816,33,53),(0x6fbacd5ecae0d20bb42,33,54),(0x92d0078617bfa800a30,33,57),(0x2c6e9a1f8b7c9982ca8,35,55),(0x1871c8388b4864d2b3c,38,48),(0x27b3a643cce1bcd748,39,45),(0xb90d807da42591a2fb,39,46),(0x566f0524ddefafc6b8,39,55),(0x32d45cc093f1fc2ddb,40,45),(0x7021957120f3c9fd95,40,47),(0xaacc76a94c0eb5e41e,40,51),(0x699d64e5820e366014,40,56),(0x112169aec1dc160682,41,56),(0x596c2e75829a95c83e,43,43),(0x1a9b6690fe35e156e119,43,53),(0x1b47fa9fd76690b45c0,45,48),(0x11700a97dc520c1f5b8b,45,56),(0x19a11e777038b2323ac4,47,47),(0x35e5716ae4fc9c05882,48,55),(0x21581c12c7c47603967a,50,50),(0x21ec005ac801ea5686b,52,52),(0x2e7f4fb237b1e74ed01,52,53),(0x232ff030e4e9912671ad,55,58)]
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
theorem conclusion : AffineWireTree.Solves t7290 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7290

namespace W113Vega13.C00.N7291
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7291
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7291.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3d144b8289ffc1f1a38,0x1002010100110,[.raw 2 0x1ff77d7 10 0x1320201390134012c06]⟩,⟨2,0x33dfc81976c679aa9a2,0x1001010200110,[.raw 2 0x1f77fd7 14 0x1320201390134012c022402230a]⟩,⟨2,0x34c3bbaff7f2117c168,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x32e913b776a3d2253c6,0x100100121100,[.raw 2 0x37df75f 10 0x12b020134012e012c06]⟩,⟨2,0x435a9d17ef0028bc564,0x1001010121000,[.raw 2 0x1f7777f 19 0x1380205360532052f052d0621021d020e0a0f]⟩,⟨2,0x35892372e73286355d2,0x1001020100110,[.raw 2 0x1f7f7d7 18 0x132020139013601340133012f012e012c0e]⟩,⟨2,0x4ede9f05e8471e12a56,0x1001020111000,[.raw 2 0x1f7f57f 21 0x1380205360533052f0a240221041b0219020e0f11]⟩,⟨2,0xdecf67daa2e783034e,0x210010001111,[.raw 2 0x3df7f55 30 0x133024b383237029336019632042801275a1d141c0a124611140e03db17]⟩,⟨2,0x176a3c15614a0fd4bc8,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0x7dfdacaa2cc5154506,0x1001121110000,[.raw 2 0x1f5d5ff 38 0x4b394b3803f43706d2364b30079d2f079d2e0e271f2602b61d02b6196e186e1710821b013302]⟩,⟨2,0x393b76bb646953cfb7e,0x1201101110000,[.raw 2 0x1f5d5ff 30 0x4b383237029336019632042801275a1d141c0a124611140e03db17013302]⟩,⟨2,0x36d4e46524bd5ea212e,0x1001201111000,[.raw 2 0x1f7d57f 25 0x130020a37053614330532052f052d14240221061d020e1415]⟩,⟨2,0x2f9831b8c2794d1554a,0x110101020111,[.raw 2 0x35ddfd5 19 0x5360532052f052d0621021d020e0a0f013802]⟩,⟨2,0xd71764d38650f400b6,0x10210101100,[.raw 2 0x3df775f 25 0x12f020f39053605330f32052e0a240221061d0213280c1915]⟩,⟨2,0x1d036771b2bb8f9b20a,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f02053605330a32052e14230221041d04120a0c0f13]⟩,⟨2,0x1696fadd7703ec07e98,0x1010210101100,[.raw 2 0x1df775f 23 0x12f020c040f39053605330f320a240221061d02191411]⟩,⟨2,0x1537c6b3b8372e5f0ba,0x1010120101100,[.raw 2 0x1ddf75f 12 0x12f020c04012e012c012b06]⟩,⟨2,0x17c16b9acd8266301f6,0x1200101110000,[.raw 2 0x1fdd5ff 35 0x1360201e1394b381937193403a93301c832192f0127042614205a1d46161e0e03a91b]⟩,⟨2,0x9491b8368763e1f980,0x110121011001,[.raw 2 0x35ddd7d 18 0x139013601340133012f012e012c0e013202]⟩,⟨2,0x3a0d3ac16338026ed4,0x1001010210001,[.raw 2 0x1f77dfd 8 0x12d020135020604]⟩,⟨2,0xf1e362eba146c76920,0x101021010011,[.raw 2 0x377ddf5 12 0x12e012c012b06012f020c04]⟩,⟨2,0x592a68179e0f01cc0e,0x110101201110,[.raw 2 0x35ddf57 8 0x135020604012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7291.length) := [(0x2e521dc49560b699d0e,13,52),(0x15afd7c4c760df68cce8,13,56),(0x26b7f4f0a363fc63710,14,22),(0x39686845e333d6fc024,14,29),(0x75a839c4effa32272c,14,39),(0x724cd7b1a59c700b022,14,44),(0x2fc137e87405316567e,14,53),(0x4d377acb8da2808ec62,14,54),(0x68fcd29de1bd2dc9b60,16,51),(0xb8a5ff3fa553720ce8c,16,52),(0x4b8a30a8823f4f0afc2,17,52),(0xa1327c6d142e112d76a,17,54),(0x389589e88601370a80c,18,32),(0x1f40e37d9046a39c01e,18,43),(0xfe58c61c519d98ac280,18,45),(0x18e7aa65716b9f99516,19,50),(0xa79473e97807a321950,19,52),(0xf38bc82cf529974ca6,20,56),(0x6bd7d1c1bc0d6393850,21,29),(0x16c73fcfd24b8b23d02,21,55),(0x158cc533e25a70e1820,22,33),(0xb124be2ba88c8bbc770,22,45),(0x8f30def59f38365db2c,22,46),(0x84c8773f66c364c2df2,22,52),(0xd02d0408166c559c4d2,22,54),(0x238ef4378ae080317c6,23,47),(0x2131880d2718ceb0de5c,24,35),(0x10ac6c13bce4e6b4e0a0,24,48),(0x2d93f914540b4c42214,25,45),(0x1854f203f01a83db524,25,55),(0x5283d14d5eeeaeb3aba,25,57),(0x77cd3af7857520995ec,26,51),(0x2e16fca00a069695f6e,26,52),(0x6d28512dfe0b9936b66,26,54),(0x4f7e19484af8826c3be,27,47),(0x5a9b41c8a846c2f7006,27,54),(0x9c8d572e2b64f8da4c,28,45),(0x5d6b875b4221aa67b98,29,29),(0x46cd1606543efd0e0c4,29,32),(0xfb86839499aae357162,29,48),(0x1f1d28d94bb12778c0a,29,54),(0x559d375fb99b8bf6378,30,57),(0xa29ec68a53fb8cbd42a,31,51),(0x3ab81f1302b8831b9c,32,42),(0x4ebb1b60d444f3d9002,32,52),(0x3adfe7f36dc1c80a7c4,33,35),(0x9d830bd72e00ee8039c,33,49),(0xab18a1acaaf3f9b1e90,33,51),(0x406c4f0f69f02bff86c,33,54),(0x2cf2a27db611ef1001fc,35,55),(0x1977c0eca26a904e8fa,36,38),(0x318f6a7205462f4f43,38,48),(0x189701448b5d503a2bd,39,46),(0x212d006b5a822b3547,39,47),(0x6057f49605c6d2da94,39,57),(0x9cb740565f37ef3b23,40,47),(0x1480e56e8fc3a955b0a,40,56),(0x1afbc0350acaed835cf,41,57),(0x911b72a40567dba7d9,42,47),(0x369f16d0df13801c0a9,43,43),(0x2426d757f1583ce8b57,43,50),(0x4a06f8949fab4beccf6,43,53),(0x4cabadf6218e0b2a92a,45,45),(0x28a4ba6773ea00a03c30,47,47),(0x1870382356a5c23c486a,50,50),(0x14e35a7fc6fe2714c607,50,55),(0x285e6580a51b5baf6c1,52,53),(0x107ee2c0cb2dcb043b10,53,55),(0xa1e100a540283854bbd,54,57),(0x3faa6bdfc9d2418e6e9,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 99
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
theorem conclusion : AffineWireTree.Solves t7291 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7291

namespace W113Vega13.C00.N7293
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7293
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7293.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x4b8cc6eb3892d4ca98,0x1001010200110,[.raw 2 0x1f77fd7 29 0x132020a390538053405330530052f012828243c230621041d021c2819]⟩,⟨2,0x4d8bae02d92fa1c0d4,0x1002010100110,[.raw 2 0x1ff77d7 10 0x1320201390134012c06]⟩,⟨2,0x34f086c84b539b0ce0,0x100100121100,[.raw 2 0x37df75f 10 0x12b020134012e012c06]⟩,⟨2,0x51a2eb2bb96d990e72,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x160dad4419c564baaa,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3c6959a598d7c287e,0x112101011001,[.raw 2 0x35ddd7d 10 0x1390134012c06013202]⟩,⟨2,0x3defce123fa2749912,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013802]⟩,⟨2,0x36f22719e62c43a092,0x10120101100,[.raw 2 0x3ddf75f 30 0x12f023739373650331e32502e192b01270a190a180a130a0e200d01a019]⟩,⟨2,0x2f3953ac7826219354,0x1010210101100,[.raw 2 0x1df775f 29 0x12f020c0414390538053605330f32052e052b0a24081d02190a011e17]⟩,⟨2,0x1310892455367c7ba0,0x1101001210011,[.raw 2 0x177ddf5 23 0x53605330a32052e14230221041d04120a0c0f13012f02]⟩,⟨2,0x77304a381c6527218,0x1101201010011,[.raw 2 0x177ddf5 25 0xf39053605330f32052e0a240221061d0213280c1915012f02]⟩,⟨2,0x17c4f470327f292248,0x110101211001,[.raw 2 0x35ddd7d 29 0xa390538053405330530052f012828243c230621041d021c2819013202]⟩,⟨2,0x356333a0064b195b62,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201380133013006]⟩,⟨2,0x37c9e0bdd5c4723dc4,0x210010001111,[.raw 2 0x3df7f55 30 0x13302643901963632340196320328012701263223281d0a110a0e01e117]⟩,⟨2,0x311ca6579b9e64f012,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x8afe853a27d2c4340,0x110101001112,[.raw 2 0x35ddf57 10 0x1380133013006012d02]⟩,⟨2,0x29f3eecc665805267e,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0x31a0ab99f5339af6a,0x1201101110000,[.raw 2 0x1f5d5ff 30 0x643901963632340196320328012701263223281d0a110a0e01e117013302]⟩,⟨2,0x167ad13ddac70fcbc,0x110121011001,[.raw 2 0x35ddd7d 18 0x139013601340133012f012e012c0e013202]⟩,⟨2,0xfc16f02a121c710fa,0x1101021010011,[.raw 2 0x177ddf5 30 0x3739373650331e32502e192b01270a190a180a130a0e200d01a019012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7293.length) := [(0xb8ff84eaafa620fef62,2,54),(0x8d3c08fc314b28c710,3,24),(0x22ead86c0e218222cc,3,38),(0x9186c4ad1b027b8430,12,13),(0x27f9550d16e0dcfcd0,13,22),(0x2a5ec051ff24c7013c,13,46),(0x586bfa8ef6144bb1b4,14,29),(0x3a3b2b9ec62627354,14,39),(0x4d3b37368e148ebe2e,14,44),(0x156c64032062ef44af6,14,51),(0x69bdc773dcc36e8d92,14,56),(0xe80283f92b757ec710,15,51),(0x1b4b57714e8f9838ea,16,46),(0xee44e62f2e0253f8bc,16,52),(0x9e80ee176c3c07da5a,17,51),(0x307f378f39148abce,18,45),(0x4e810b79a8a64dd368,18,52),(0x60321a1a2f4a953392,19,52),(0x917b3cbbb374552aac,22,24),(0x3775f00c7b5eb314fa,22,43),(0x146f3ff5c15336f7888,22,46),(0x609f12ffdaa33384bc,22,51),(0x21480f4a151afb5a08,22,52),(0x128c9105ce5b971cab0,24,35),(0x40dc645aee1f0e5ad0,24,36),(0x4110fa502e5ebb5fe8,24,51),(0xd7dad11dd6a0dae94a,24,56),(0x6f2f73af9efe717dac,25,45),(0x124fe87b931d3185bc2,25,57),(0x9903060cd03138c16e,27,47),(0x264fc51694470f77f6,28,45),(0x452c3d7cdfcf6a6474,28,47),(0x3c3cc79afae9c0c3a4,29,29),(0x44c2ae66305284fcbc,29,46),(0x2788b43b3c0345a36a,29,48),(0xd0f7cd75e311eb8088,29,57),(0xceca2dfe9a5063ffd2,31,46),(0xc635f26d6cbb2330d2,31,51),(0x20d227c4c9f2be9ab0,32,36),(0x194a45e2b5da41d4aa,32,55),(0x788ed06790ef32f5ae,32,56),(0xc7bc852e9181dde7e4,33,50),(0x108842469f4a0b75434,35,43),(0x3576378f7c1da945d0c,35,45),(0x148ec162226ae5ef248,36,50),(0x53b230199dbcca12d2,38,48),(0x18048c727c72f52cb,38,56),(0x195c8d792645c23273,39,46),(0xf5e2e4b084a87314,39,47),(0xf1309b53302c86818,40,45),(0x19c4d81bcab3033a26,40,51),(0x88e4e8a9442fae862,40,57),(0x8112e1e31e0d6dc57,41,52),(0x1afc61d26f98f27f805,43,49),(0x3bc483a8e2c7127128,43,56),(0x8d04008e46cd9e2f0d,44,52),(0x3785eff38105d1820c,45,45),(0x21457f0cdff02fbb11a,45,48),(0x14290c5a8e4ec50b761,45,54),(0xc9f39a7570d7ffdc8,46,46),(0x4d073c9e6959ada1af,46,56),(0x1fbecf96483858e3b67,47,47),(0x152446db490d655e260,47,55),(0x4411dffdc4cca5710b,47,57),(0xfe86fca590f784783e,49,50),(0x39097d819f44ae8faf1,50,50),(0x59749c9fd8b44c53b4,50,54),(0xf3b5e5f1264aed68a8,50,56),(0xb48b419a9250a31552,51,52),(0x2a3440a5d955448199f,53,57),(0x1e7981457e419e677f7,54,57),(0x9c2c00dbd8a1bbe6ca,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 96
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
theorem conclusion : AffineWireTree.Solves t7293 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7293

namespace W113Vega13.C00.N7296
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7296
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7296.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xf518b8487fcd1b3f29e4,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13202053b05360533052d14240a2302210220061c1413]⟩,⟨2,0xa6f744b1eee35e00892e,0x210010001111,[.raw 2 0x3df7f55 8 0x133020136020904]⟩,⟨2,0x2232ac22041783f15ff8,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13a0136013306013002]⟩,⟨2,0x5eb5de261a4d6bbc29a,0x1210010000111,[.raw 2 0x1df7fd5 14 0x13a01360133060130012c012b06]⟩,⟨2,0x1453446085184bcfff04,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x5b1eb972be707932861a,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13a020130012c012b06]⟩,⟨2,0x27ceae2101c83c241d88,0x110210000111,[.raw 2 0x35f7fd5 29 0xa390a381e3705363733052e0a2d052b32240e1d041b020f3c19013002]⟩,⟨2,0x23327a0312b2322c5252,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x17cce65a94160606738c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x10340f1882c963671084,0x100200111100,[.raw 2 0x37ff55f 37 0x12b0205ee3b323a4b39193803a9373234322f01e12e0a2a0328022607842401e61d07cf1b]⟩,⟨2,0x8ef662806e96d8e5df6a,0x100100121100,[.raw 2 0x37df75f 23 0x12b02053b053a0534052f0a2e0220021d0219040d1413]⟩,⟨2,0x4a4cc973c1fe2aad8b9e,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013a020604]⟩,⟨2,0x3fca6eabe151d6447864,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013802]⟩,⟨2,0xa35cc6e5508e8fe6f8b8,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201380133013006]⟩,⟨2,0xf74e6ee7f928d2646f0,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d02053b0f3805360f350a310a30052c0a2302210420041e2317]⟩,⟨2,0x2312a6d019f93c2f7c18,0x1010010201110,[.raw 2 0x1df7f57 18 0x139013301300601380130012d012c012b0a]⟩,⟨2,0x89065f6452bd549797e,0x2100100110100,[.raw 2 0x37df5df 10 0x13a0136012b06013b02]⟩,⟨2,0xbccc90c6c2f13b663bd6,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0xd5de8da89eed6fd2efc,0x2011011001011,[.raw 2 0x3d75f75 10 0x13b02013a0136012b06]⟩,⟨2,0x66e568863200c1bf9dda,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x16a6bebf1714d0816710,0x110101001112,[.raw 2 0x35ddf57 10 0x1380133013006012d02]⟩,⟨2,0x1c8220527af22605fab6,0x100120110100,[.raw 2 0x37df5df 16 0x13a0136012f012e012c022b0c013b02]⟩,⟨2,0xa9bfe12864b94dd7458,0x110101210001,[.raw 2 0x35dddfd 27 0x53b0a380a360533052f0f2d0a240a230420041d021c1417013102]⟩,⟨2,0x1eb247b7a8026c4c4d20,0x110101211001,[.raw 2 0x35ddd7d 23 0x53b05360533052d14240a2302210220061c1413013202]⟩,⟨2,0x2dc79acdf40689caad44,0x1101001210011,[.raw 2 0x177ddf5 23 0x53605330a32052e14230221041d04120a0c0f13012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7296.length) := [(0x13bcb8d707a74019020,0,40),(0x71d30295a1edf39904a8,3,38),(0x2846efce36ddf81b4558,13,33),(0x132a922c1165c06cbdc5a,13,51),(0x735972f6a5a8058804ee,13,59),(0x542955522b20c62f05cc,14,29),(0x141beca2f2244cd36f464,14,51),(0x142bc782a6d44c81e3c1a,15,43),(0xcdb2437f490096d83fe0,16,33),(0x647310301970e717d3ae,16,51),(0x35651dfd66d83cb997e7e,16,58),(0x1df85ec46f1206b1d176e,17,54),(0x8475d4918af3eb8f408,18,29),(0x8115f269c265bea3c7e2,20,46),(0xfd91cc6a2a1ff2b72fac,21,36),(0x618c2a7ef4f8579f5e08,21,47),(0x51f4c0cdb42400bef654,22,24),(0x977a5a1ad86b5a955fc2,22,45),(0x2c4e6012357957eb4be86,22,46),(0x15ba2c48a3bab984ccf2,22,54),(0x2571fdebd210a96729d0,23,29),(0x19241b1af8a7d94efd80,23,47),(0x197bf6f158c32c51544c,24,25),(0x9ef28bfd1a390e345252,24,48),(0x368be6466c0b57412401e,24,53),(0x7066a79dad488773d7c0,24,56),(0x56debb3581f9372cbc14,25,29),(0x1105c91ddca598f5d1372,25,45),(0x110c5e58180f296d22e98,25,50),(0x4b4d85e5dd23cc32c054,25,57),(0xd36f947177efc5d25cfa,26,46),(0x13fa970102f7eb7777c1e,26,54),(0x67288dbf5abf231d1eaa,26,57),(0x11653b1d68934118bec2a,27,59),(0xa66d210926d3099d1fc,28,45),(0x10574a4fc53760dbd248,28,47),(0x5133776c3ca88df27ef8,29,29),(0x76603a4df4e1fece790,29,42),(0x16bef911243ad2577cc0,29,54),(0x3c9bf1897e4a391fbf26,29,56),(0xc6f0915dc3e9e05278f0,31,51),(0xac62f09bbaf7df97aef4,31,58),(0xe72f5d482fe3e22be4,33,39),(0x2f5ddcd1054414ce4df0,33,54),(0x4a7deddbabcc37c8262,35,40),(0x12772d4d65ea53056c58,36,38),(0x474b6a1a2755d519412a,36,42),(0xd0d251b376f5ebece37,38,48),(0x34b76afb7d74cd4f4b6d,38,56),(0x26391e6f8cd4e80927ee,38,59),(0x16a0bd17c5c1a60b5b21,39,46),(0xc902d620b0be7ab1ce,39,49),(0x27204e703bf6932ed774,39,50),(0x162f94303dd7cb55e30,39,51),(0x41880c28921ed60d9dd,39,56),(0x2d4d02115c6f98e7619,39,58),(0x5202850b9626b0babf1,39,59),(0x34ae2914f2be805f1442,40,43),(0x5177c6cb0490e17cb986,40,45),(0x140002e667c7bd13ae4a,40,47),(0xcb7788fa78ee2469c83,40,48),(0x4cc3fc3e4c87f6cc1bcc,40,59),(0x12e5a03bd1dc399946de,41,58),(0x530791657657abd5d3ff9,47,47),(0x2e498b279c759bb25abfb,49,49),(0x14bd47affc00e54551801,50,50),(0x3f50cefa8db5860423d8,57,57)]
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
theorem conclusion : AffineWireTree.Solves t7296 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7296

namespace W113Vega13.C00.N7298
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7298
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7298.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x343b76d0fb14b88,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013a020604]⟩,⟨2,0x610ea8682c4d1722,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13a0136013306013002]⟩,⟨2,0xaef1a98aef039a6a,0x210010001111,[.raw 2 0x3df7f55 8 0x133020136020904]⟩,⟨2,0x892761728bb5b320,0x110020001111,[.raw 2 0x35fff55 34 0x1330201af3702de364b3002de2f02de2e4b2c04270b266e1d6e194618281706a019]⟩,⟨2,0x1e402306d8b25b5e,0x100100110200,[.raw 2 0x37df5ff 12 0x13b02013a01330130020608]⟩,⟨2,0xacd784a1e5ca90e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x97ffb22169f1a6f8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4803e5416e965038,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13a0130012b06012c02]⟩,⟨2,0x49d0bc4a0299fe44,0x110101000112,[.raw 2 0x35ddfd7 10 0x1380201330130012d06]⟩,⟨2,0x10fe420c1e2bbdce,0x110101001112,[.raw 2 0x35ddf57 10 0x1380133013006012d02]⟩,⟨2,0x7e1c4f5c0acff286,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201380133013006]⟩,⟨2,0x64ad5b5fa05047fa,0x10120101100,[.raw 2 0x3ddf75f 27 0x12f0205370a360f330531142e052c052b021d02120211040d1917]⟩,⟨2,0x3ba0c923c1e5b2dc,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f02053605330a32052e14230221041d04120a0c0f13]⟩,⟨2,0xbd0767986b451ba2,0x1010010201110,[.raw 2 0x1df7f57 16 0x13c020c0401380130012d012c012b0a]⟩,⟨2,0x32e4eb97b93b634,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13a02012b020604]⟩,⟨2,0x8bc10e34fe50cdec,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x7c0e14bcc5be4ca,0x1101001210011,[.raw 2 0x177ddf5 23 0x53605330a32052e14230221041d04120a0c0f13012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7298.length) := [(0xefbb4c1b871761ec,3,38),(0x2c363e6287e6b01dc,6,29),(0x3da3de74c14335514,12,43),(0x31d89873158a9bedc,13,51),(0x17a9e83216fad970,13,60),(0xb330709fe33425ce,15,51),(0x129e3518055b263b4,16,58),(0x1677ce94332824cec,17,50),(0x336dfb7fc8d9fc44,18,45),(0x1466dc953026adce4,18,48),(0xce26adbefd696cca,20,46),(0x795d4c8a8ec1cf32,20,51),(0x15b465d7a05476bfa,20,60),(0x1c318643edbd18250,21,36),(0x33f48203310beee,21,60),(0x1a57e26ee1cd0c810,22,36),(0x1a3939311a99f39a0,22,46),(0x1858c6d9b76b202b8,22,51),(0xf5580d2077fc9b74,23,36),(0x3eb653ba2891430,23,45),(0x7bd0e516a7de870e,23,60),(0x42fd6c3eb790b7d44,24,48),(0x349878686c2803f9c,24,56),(0x2cf1f7e4d9cb4c52c,24,58),(0xb3466bcefb2aa0aa,24,60),(0x3c7e13eeb5d0ddde,25,45),(0x13b41663e256fa0a8,25,48),(0x9de33dd5ced6912,26,60),(0x3484ccc3725f9d10,27,60),(0x83898410a43e090c,29,32),(0x1635229ec4e1de0e6,29,45),(0x3ba1953cafeffd13a,29,46),(0x58080cefeaae5faa,29,47),(0xbd821da7369368c8,29,51),(0x26fb85f9d54fb8dfa,29,52),(0x2805b03f3a99d09da,29,56),(0x1c5e457c7c1ba1a9e,29,58),(0x6acd8f1e35d8e062,29,60),(0x171d9e1571edce50,33,39),(0xc061de7b2a938f36,33,51),(0x1a4ec2a1669d4f7f6,33,54),(0x28d2872fec88efe8,33,57),(0x8f10b0be8e6ce89e,33,60),(0x171520314264e119e,35,49),(0x91a85924d87060fda,35,50),(0x1214267b009df9a,36,40),(0x4b4154766afd7a05c,36,45),(0x35be4190dab050dd8,36,52),(0x2a10581a314a92de,38,48),(0x320f87364adc30bc,38,60),(0x325b2c270827fcf2,39,56),(0xa0532a52403851c5,39,58),(0xab43802f683dbb,39,59),(0x443ca031aa8b5d8,40,48),(0xa4fb3ce926d2b5e,41,60),(0x1731416c092ccae92,43,52),(0x689d4c7a073749ab,43,54),(0xd8404f95c2e2a4b7,43,57),(0x1448abd70c990e0c6,44,45),(0x479b62d9663b6c726,45,45),(0x9b0123021f817d4fd,46,57),(0x2700db3a9acdfe5b0,46,58),(0x2f1ef16aa0ac1e3ab,47,47),(0xc935f18bbe1c099f,47,56),(0x2618c2d76d9751904,47,60),(0x5b757f001f08397ed,49,54),(0x1786a89e8112a6e,49,59),(0x2fdb64890d430c6a4,51,52),(0x36cb41fecf17a3c27,51,58),(0x5855bbc8677203f0,52,52),(0xa83ab5c8a895b3ac,52,54),(0x3efd2d08fea70e598,52,57),(0x69b86e202e6897012,53,59),(0x2e4029a2de75c46c4,54,56),(0x20821428de32b2cd3,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 89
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
theorem conclusion : AffineWireTree.Solves t7298 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7298

namespace W113Vega13.C00.N7301
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7301
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7301.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x7c8f9e10b7d3d0,0x210010001111,[.raw 2 0x3df7f55 32 0x13302193d643c4b3b0293360293324b300a280327022664236e1d4611058a19]⟩,⟨2,0xa44d06c223734,0x1210010000111,[.raw 2 0x1df7fd5 14 0x13c01390133060130012c012b06]⟩,⟨2,0x2e8e61cadb9d0,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13c0139013306013002]⟩,⟨2,0x22536e669e97b0,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013a020604]⟩,⟨2,0x5ab10cddcad938,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13a0130012b06012c02]⟩,⟨2,0x3d3781bca1c720,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4aa2da00f4f50,0x1002100110100,[.raw 2 0x1fdf5df 12 0x13b013a013006012c020304]⟩,⟨2,0xba9616b45a814c,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0x367e5ce108dd4,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0x167fdfac4174b8,0x10210101100,[.raw 2 0x3df775f 29 0x12f021e3d323c1e320f2e28240621021f0e1d02180214081306105f19]⟩,⟨2,0x5257348c3c20c4,0x1101021010011,[.raw 2 0x177ddf5 31 0x643d643c01af3b01af3301e12e032807270a1f32190a18320d02f717012f02]⟩,⟨2,0x51153b97422ccc,0x1101201010011,[.raw 2 0x177ddf5 29 0x1e3d323c1e320f2e28240621021f0e1d02180214081306105f19012f02]⟩,⟨2,0x5957e98acb414,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13a020130012c012b06]⟩,⟨2,0x6482d4c70a1248,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13a02012b020604]⟩,⟨2,0x3fe081ac9824a8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x21dfed3f73bb88,0x110101000112,[.raw 2 0x35ddfd7 8 0x13802012d020304]⟩,⟨2,0x59972e616941e0,0x1010010200110,[.raw 2 0x1df7fd7 12 0x139020130012c012b020008]⟩,⟨2,0x75ea03e67132c0,0x1010010201110,[.raw 2 0x1df7f57 14 0x139020304013b0130012c020008]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7301.length) := [(0xbca983e80604c8,6,29),(0x14d99468872cd40,14,50),(0xc1ca256dd2f16c,14,51),(0x2f835bc5bae978,14,61),(0x4347156b70bac4,15,47),(0xb2be1f43dfb2ce,15,51),(0x82d9c5228b364,16,51),(0xffd51b1d91a4c,17,48),(0x8f5e01cf1d5470,18,46),(0xb5e11e7b6d42d8,18,50),(0xfacde54dee81fc,22,46),(0x47de8778a5eb6e,22,51),(0x26962cb8a06c830,24,48),(0x1fac770c7412a70,24,56),(0x1579952dd3e6418,24,58),(0x172c7c7ac90937c,24,62),(0x18dd740e22720c,25,48),(0x106893544c64094,26,61),(0x61c43435cdb9f8,29,32),(0x12ddc064009a14,29,45),(0x588f485231103c,29,46),(0x293809b979b0250,29,54),(0x7092a3b8698e94,29,57),(0x3da7e4a134e4864,29,58),(0x8feacbaef33ca8,29,62),(0xeec6e31c30207c,31,51),(0x1693b79c6af9ac,32,47),(0x12aed7974ce01e,33,51),(0x54054d1e033620,33,54),(0x191aed770f5ff58,33,57),(0x73cdd7d4cfdb20,35,50),(0x1b7d9e1ac126d78,35,57),(0xd562800c2d395e8,36,58),(0x23c3a9b3f365bc,38,48),(0x22ea70efce1636,39,46),(0x1762871b63d4b0,39,59),(0x26b7ee18feb748,39,62),(0x30acbbc83bf7b0,40,46),(0x8c445cbc16de8,40,47),(0x4800b6bdb003a,40,51),(0x1583f7a445c18,40,62),(0xe53f01bf8ec462,43,43),(0x8f0fd3f9fa1650,43,52),(0x5c5a442f3a170e8,43,54),(0x1886e54b2f9f9da,44,44),(0x17a248fdd897dc8,44,46),(0xaceab3e82608ac,44,62),(0x5e0cb2d81d9bc18,45,45),(0x17cb7fa8ddd542e,45,62),(0x220ee8d64debe82,46,53),(0x4018b4c6d6bc8c2,46,56),(0x2f6b1eaa6684868,46,57),(0x3fa30b93dfd1324,46,61),(0x2c1e958c7315506,47,47),(0x40bbbe743c6976,48,54),(0x21865cd3a46c2d8,48,59),(0xb27ca812c90998,49,52),(0x2ac8ad0bb3b5b80,49,57),(0x6789240958cdbec,49,58),(0x72c0a9219810fe,49,62),(0xfa5194baa7041d,51,51),(0x2e54f625201128d,51,52),(0xb48f2397df9950,51,58),(0xb1c57b34486bc,52,52),(0x3a0461a2b93060,52,57),(0x2066d120800668c,52,61),(0x6cac0971002ee8,53,59),(0x4f6872c2a9eca4a,54,62),(0x5ee6cc6fcfd95c,55,62),(0x366fdccc9e581b8,56,60),(0x35b2bc279a6c154,57,57),(0x3ea6dbd8af461ec,60,61),(0x1dfb0eea2c7a790,60,62),(0xad3c2fc892e8c,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 80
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
theorem conclusion : AffineWireTree.Solves t7301 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7301

namespace W113Vega13.C00.N7302
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7302.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x4285da8145e046f7373b26,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13202013e02240223020302000a]⟩,⟨2,0x158087dbba03b2808e80e8,0x120010001111,[.raw 2 0x37f7f55 31 0x13302323e0a3a3239233814345030052f052e192d01281423081d04155f1b]⟩,⟨2,0x1b946f73f956a6b8ae292c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x28e0fd057e83cd3713680,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13c0139013306013002]⟩,⟨2,0x306abaddc608ef91169b4c,0x1002010100110,[.raw 2 0x1ff77d7 10 0x13202013e0203020006]⟩,⟨2,0x13c5bbcf4a4c9160048a98,0x1210010000111,[.raw 2 0x1df7fd5 14 0x13c01390133060130012c012b06]⟩,⟨2,0xd8d20a8558e5203cd6482,0x210010001111,[.raw 2 0x3df7f55 19 0x133021e3e1e361e3201280a1302120a11550f]⟩,⟨2,0x1ea6649f415eed7321a24c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13a02012b020604]⟩,⟨2,0x3174c5c4ce57d801840e00,0x1001010120001,[.raw 2 0x1f777fd 25 0x12d020f3e0539053605330f31052e0a24082102200a031415]⟩,⟨2,0xf3aa56bfc4fd44350f5f2,0x1001010121001,[.raw 2 0x1f7777d 25 0x12d0203040f3e053b0a39053605320531052e0821021f1413]⟩,⟨2,0x1f6bf3ddb5636047adc8a4,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0xd39a8a26bd092f130a472,0x110201000111,[.raw 2 0x35fdfd5 14 0x13802013e0131012d022402030a]⟩,⟨2,0x22af5e58da6228ad2c9e7c,0x100100121100,[.raw 2 0x37df75f 10 0x12b020134012e012c06]⟩,⟨2,0x7069df8edf44500cb6e66,0x100100110200,[.raw 2 0x37df5ff 10 0x13b02013a0206020306]⟩,⟨2,0x13673955493d92468a1e88,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013a020604]⟩,⟨2,0x18fff18b7a556fca86cce,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13a0130012b06012c02]⟩,⟨2,0x1d7188d0d3080e42e7f710,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x10b0f6fd41007b937d8e26,0x2001101111000,[.raw 2 0x3f5d57f 10 0x13002013c0139013306]⟩,⟨2,0x182cef21116d8126993f8,0x1001101211000,[.raw 2 0x1f5dd7f 35 0x1300201fa3b01e1393238193503f433192f322d192c092a01296423501c5a1904a61b]⟩,⟨2,0x22327d6903695ea64e9de8,0x110210001110,[.raw 2 0x35f7f57 16 0x13e0133013102240801380130012d06]⟩,⟨2,0x25b7b322f599ec9d6aa612,0x1001210110000,[.raw 2 0x1f775ff 14 0x13e0131012d0224080138020304]⟩,⟨2,0x11c84922faa4fda40e6472,0x102101110000,[.raw 2 0x37dd5ff 12 0x13b0130012c06013a020304]⟩,⟨2,0x3518105b6ee308877d292,0x102101111000,[.raw 2 0x37dd57f 10 0x130012c012b06013a02]⟩,⟨2,0x1a905e371dc364183820a4,0x10120101100,[.raw 2 0x3ddf75f 31 0x12f02643d643c01af3b01af3301e12e032807270a1f32190a18320d02f717]⟩,⟨2,0x94cac277668023f9a8ed2,0x1101001021011,[.raw 2 0x177df75 23 0x13d02053e1e3b1e393c2f1e2e1e2d01260c210a1d3c13]⟩,⟨2,0x738d90a3660bd8d866112,0x1101001012011,[.raw 2 0x177ddf5 6 0x13d02012f02]⟩,⟨2,0x11a3f9ec15f0bbba0f3ef2,0x1101021010011,[.raw 2 0x177ddf5 31 0x643d643c01af3b01af3301e12e032807270a1f32190a18320d02f717012f02]⟩,⟨2,0x3e3238f47fedebbd916aa,0x1101001011012,[.raw 2 0x177dd77 10 0x13d020138012f012d06]⟩,⟨2,0xd9b418a16bdfa427066ba,0x1010010200110,[.raw 2 0x1df7fd7 12 0x139020130012c012b020008]⟩,⟨2,0x2cf71d056392629275734,0x1010010201110,[.raw 2 0x1df7f57 14 0x139020304013b0130012c020008]⟩,⟨2,0xba9c915bc0c0a20ee0758,0x112101010001,[.raw 2 0x35dddfd 8 0x13e020004013102]⟩,⟨2,0x767eed9eaa5f730a24b38,0x1020010100110,[.raw 2 0x1ff77d7 10 0x13902013e0203020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7302.length) := [(0xf614572092a71e2e9e8848,13,61),(0x5f28c39c845740614172d2,14,51),(0x36cd62f7878d7c09b44fac,16,33),(0x2088bbd14983402cea5b2c,16,51),(0x23fc61f9ee77aae7c30a68,16,52),(0x5b7c5b9c0a42daa25372c8,16,58),(0x474070ed087a9231cf5fea,16,59),(0x48e26a0ac0bd53a17fffa4,17,43),(0x9e0c0a4edad891dd7c699e,17,54),(0xac9a82906af36e80c7266,18,60),(0x45e863dedb4eaa8d03300e,19,60),(0xc545dd72bda6b95f55e96,19,62),(0x30902df94a00dc52865af4,21,47),(0x1a878955f71f6259622768,22,24),(0x5890c36c0eab662af0539e,22,46),(0x2b36d95388f962869b93dc,24,25),(0x2058891b0366e5050e4bd0,24,35),(0x80db9d678b07de4c17c694,24,49),(0x20a8970a6aef4908c7361e,24,57),(0x14ef3161118782a38b4f0c,25,45),(0x39162326ce6b789a84dd62,25,62),(0x23557cddb60c51ef3efcb6,26,45),(0x3be99ca1cd4f5222f7195e,26,50),(0x9fa91dd3e95f7b67cf8ee0,26,57),(0x228bb13edc96a31cf6098e,26,61),(0x2dbef33ec2d1ded9f60e58,27,57),(0x4a54dc526e62fbf53c5510,28,54),(0xaf08829c5b6b0ff0efc2a0,28,62),(0x1e73a45e5b2e14ff5dcbc,29,33),(0x1c2c16009d639603a1c41e,29,60),(0x2cf34048f00ecac9c1c370,29,62),(0xa0404b07e19d4cbc2024,33,33),(0x30092b4da82815159cb894,33,52),(0x31d847d186f640d523da50,33,54),(0x320468d48d68e0086412c,35,38),(0xdd8a2976b68a21ac1bcc2,36,38),(0xab368c9de2dc1cfa07826,36,42),(0x168fca21cf5bbbe8d4e83e,38,48),(0x7dd7a9d5a8788e412e6a7,38,53),(0xc627c9f1a3e0255755b19,38,57),(0x3bae998f91b2ced491827,38,61),(0xbd592713e05049936c93c,39,46),(0x94ac6551f20b80ab29001,39,47),(0xf81610deaf8e1c937e63e,39,50),(0x3af0aa4fdd8f8613f6215,39,51),(0x13dbca5dc798b7a92d679,39,56),(0x21c8d4eb9be1a37e2c3aa2,40,45),(0xc2d4716996e699c69908b,40,46),(0x48fb812d05c66543e32a42,40,47),(0x53b3b570c543ba1fbf8b9,40,51),(0x833253e539abea5f638c7,40,60),(0x1dbaaa729cfcfcc7974621,40,61),(0x94f503457fdb8ad64998,41,46),(0x1b0e8a451cf545426c1ee3,41,58),(0x12406327401936bc987c5c,42,46),(0x29d71a0c16564a207097a,42,47),(0xd651e8a99c05d5f00e97,42,51),(0x937e6e28cb44fb1279239,42,57),(0x8df9e36bc702c1dd941b0,42,62),(0xd2ffdef4e2f1972d38f807,43,52)]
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
theorem conclusion : AffineWireTree.Solves t7302 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7302

namespace W113Vega13.C00.N7304
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7304.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x157e136b3502d91f893d18,0x210010001111,[.raw 2 0x3df7f55 26 0x13302193e193c193b643664321930042801271e1d1e1101e115]⟩,⟨2,0xac240bc3d9ee24044b6fa,0x110020001111,[.raw 2 0x35fff55 27 0x13302233d23360a30232e0a2c012701260a1d0a190e180a175f17]⟩,⟨2,0xba5980f224ab821134264,0x120010001111,[.raw 2 0x37f7f55 19 0x13302013e013d013a013601340230012c020f]⟩,⟨2,0xb8f3d5a862f73881d0c24,0x110210000111,[.raw 2 0x35f7fd5 36 0x193d01fa3b01e13a02ac3704f133192e022a0829058a24501f01821d0a0d06d219013002]⟩,⟨2,0x8d34c654595ca4109e620,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13c0139013306013002]⟩,⟨2,0x1253c1181aab32dede962a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4f06d084b169f9b28ac0c,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201390130012c020008]⟩,⟨2,0x10d5e7e29e118db88da7bc,0x100100121100,[.raw 2 0x37df75f 10 0x12b020134012e012c06]⟩,⟨2,0xfcebd3cde98b34f4bfec6,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013a020604]⟩,⟨2,0x1754451b71a7ed7a2a16ca,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13202013e0136012f020302000a]⟩,⟨2,0xf7a2c9de01f49951d7370,0x1001010201110,[.raw 2 0x1f77f57 12 0x13102013e0136012f020008]⟩,⟨2,0x43564d54c1f2a63d0f5c4,0x1001010101120,[.raw 2 0x1f7775f 8 0x13102013e022404]⟩,⟨2,0x2ae89844aae333b5d4b9a,0x1200100111100,[.raw 2 0x1fdf55f 17 0x13c0136013401330131012b020d012c02]⟩,⟨2,0x7624201dc9c43938cad56,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0xfe960ca01f4b252cdcb74,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0x6915714f1020a90e45236,0x1001010211001,[.raw 2 0x1f77d7d 31 0x12d020304053d0a3928380f36193519320f30142c0c20021e021d04194119]⟩,⟨2,0x8c354432cbcc0133bf8fa,0x110101010021,[.raw 2 0x35dddfd 8 0x13e022404013102]⟩,⟨2,0xf1b05209b41691a32fea2,0x110101011021,[.raw 2 0x35ddd7d 10 0x13e0224020306013202]⟩,⟨2,0x1de066e54e0a141d0bcf0,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x13b013a0130060133020604]⟩,⟨2,0xdaf55ecefc2dcd2cf6c44,0x10210100100,[.raw 2 0x3df77df 12 0x13d02013c0135012e020308]⟩,⟨2,0x1194c8200c9c1d7c40e18c,0x1001210100100,[.raw 2 0x1f777df 10 0x13702013e0224020306]⟩,⟨2,0x48ceffaf60ff89038eb08,0x1101001211011,[.raw 2 0x177dd75 23 0xa3e0a3605330a3102210219021604120a030f13013d02]⟩,⟨2,0xcb402540ec3ff5d4d9af4,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13a020130012c012b06]⟩,⟨2,0x1f2d754a7dec3d55fe8c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13a02012b020604]⟩,⟨2,0x101668426f20fe86a69f4,0x2100101111000,[.raw 2 0x37dd57f 8 0x136020304013a02]⟩,⟨2,0x40a0556cca83170e42c18,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x54e8794dd620e80e084cc,0x110201010011,[.raw 2 0x35fddf5 10 0x13e0224040137020304]⟩,⟨2,0x1031de7c3d87a117c8beae,0x1010010201110,[.raw 2 0x1df7f57 14 0x139020304013b0130012c020008]⟩,⟨2,0x8202cc0140229bd49ba88,0x1101021010011,[.raw 2 0x177ddf5 27 0x53c193b05361e3305313c2e052c052b01270a120c0d4117012f02]⟩,⟨2,0x30f1ddf83f8e3558fe1c4,0x1001011010021,[.raw 2 0x1f75dfd 6 0x12e02013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7304.length) := [(0x383779c0b49407ed784938,3,38),(0x8669b4f9c2e99c4e7afde,3,40),(0x5217d4cf7925c00e55b48,6,39),(0x128a1f12773d1736c0e944,13,51),(0x5b6aeae868423905ad3676,13,56),(0x357439043bb7d6b2091e,14,39),(0x5b7412ab9e9f600f5f7298,14,51),(0x311fe073b634b8d2ecdd06,15,51),(0x2402d3ee50bf1cc71250ec,16,33),(0x4024bbad8981b6a4a72b6c,16,58),(0x93de97cfc4ca4f6c362052,17,54),(0xe6c197d4cf21df2b1370c,17,59),(0x10474ba009e77894ecb788,18,45),(0x1414acb6045dc6e867a9de,19,59),(0x322ece824271734d1e0872,21,46),(0x31cb589cd82933ef596afc,21,61),(0x79eb06c1a9fbb8b33bbe8,22,45),(0x25939ad500a6c47ca7b618,22,46),(0x29277a3ff0b5ccfd1f600a,22,54),(0x68a99a7e15690aad6f938,24,25),(0x2a8ac2ada751333c1c466,24,54),(0x3c39df0b79948cab5c70e6,24,57),(0x952e18ad2ba869283d01c,25,25),(0x3c3393a3d4863433a5442,25,45),(0x25fa205baa32704e876644,26,45),(0x66dbee2c7b4459b9b9c96,26,50),(0x17e2bc3e72fe4662abf928,26,54),(0x3897fd7ecdd55d0747da02,26,57),(0x12557375781e460f38496a,27,48),(0x7d1360df76a2e518eb7b6,27,54),(0x4c35774ce19c7460cbf8c,28,48),(0x87d8f0e2b86df6426e0b0,29,29),(0x4f01c1c3f3f81d3ff938,29,32),(0x15ec4ddf09005a9cfd0776,29,46),(0x26df8f039ec5f2e4d57814,29,60),(0x3b4543c57300ddd131f090,30,61),(0x5eb0c935629ce5e9cce84,31,31),(0xba5c483c7bc2bde992e84,31,33),(0x3a8b24ef8585fb3800f82,31,57),(0x1407cd4651a84f9a5e944,32,61),(0x29a23b9071e673c647ed50,33,36),(0x35d21723cc903015259286,33,54),(0x41746a633c973a37373bc,36,38),(0x65d954a646c1ca4c36792,38,48),(0x7a31fd589ee7ef91eb52f,38,56),(0xe3e63e459aa79899451b,39,48),(0x728bdc8c4f97546f2d46,39,49),(0xda9e7dbb60bc610297b4a,39,50),(0xd095e30687cd91bd8a7d2,39,58),(0xbb4f552a4b037c2935c59,40,45),(0xd72d5bd0cb4866f002112,40,47),(0x29a6339a6a6d1581e70c4,40,48),(0x356afd724ec1cf2b69cb2,40,60),(0x435c7575bb0050e9bd355,40,62),(0x34004467896804c07b57d,41,46),(0x6a95dad299cb82590145b,41,58),(0x41421a94be01d48556c38,41,60),(0x44eeb381ae84302fafd51,42,46),(0x35dfb979510f90fe88dd9,42,57),(0x2130a7f884fe1385328b98,47,47),(0xbd1b030602f5e8c967129,52,59),(0x5f1526f12a4fdb64b4500f,61,61)]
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
theorem conclusion : AffineWireTree.Solves t7304 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7304

namespace W113Vega13.C00.N7305
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7305
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7305.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1342c8b8e9fcafe966,0x100100110200,[.raw 2 0x37df5ff 10 0x13b02013a0206020306]⟩,⟨2,0x33f94e2f4b1f138ac0,0x100100120100,[.raw 2 0x37df7df 12 0x13b020134012e012c020308]⟩,⟨2,0x2f528cbdbdd460337c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5c54e75c1f0683e46,0x1200100111100,[.raw 2 0x1fdf55f 17 0x13c0136013401330131012b020d012c02]⟩,⟨2,0x1d7ed48e3e55ee88b8,0x110020001111,[.raw 2 0x35fff55 27 0x13302233d23360a30232e0a2c012701260a1d0a190e180a175f17]⟩,⟨2,0xa3463f0af1561d68e,0x110210000111,[.raw 2 0x35f7fd5 35 0x2ac3e193d01fa3b01e13a02c533192e022a08293224501f01821d0a0d04a619013002]⟩,⟨2,0x43bbe045869087d502,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13a020130012c012b06]⟩,⟨2,0x44209a59a565405354,0x1010010201110,[.raw 2 0x1df7f57 14 0x139020304013b0130012c020008]⟩,⟨2,0x1b5b0a5c50316787a,0x1011011000211,[.raw 2 0x1d75ff5 8 0x13a020604012b02]⟩,⟨2,0x66c460e138f9fc328,0x1001201111000,[.raw 2 0x1f7d57f 35 0x1300202ac3e193d01fa3b01e13a02c533192e022a08293224501f01821d0a0d04a619]⟩,⟨2,0x3b29e9ccee38ec289a,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0x5cf0c3efa5128bde4,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0x14047a706a3afc486,0x110101000112,[.raw 2 0x35ddfd7 8 0x13802012d020304]⟩,⟨2,0xcd04b1bd5bd30d776,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304012d02]⟩,⟨2,0xed10a5a11dfa2e48c,0x10210100100,[.raw 2 0x3df77df 12 0x13d02013c0135012e020308]⟩,⟨2,0x16f754b6a3d7aa9540,0x1000210101100,[.raw 2 0x1ff775f 22 0x13e02012a01290128012701261421461d141a01af11]⟩,⟨2,0x18eee66ee28046908,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x402efdd7f396a206c,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13e023235322c012903cc232820661d141c281a141514131e0d02e317]⟩,⟨2,0x483e68ca49a67a268,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013e02]⟩,⟨2,0x17519e049c2f814e1e,0x111001210011,[.raw 2 0x357ddf5 29 0x3235322c012903cc232820661d141c281a141514131e0d02e317013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7305.length) := [(0x4c370c4ac6dc42eae6,3,40),(0xc0a22bb502cdd7a21c,12,33),(0x111e7e95fc0e619b32,13,51),(0x1df2d8d5a06a7323e,14,49),(0xc13f623488a36013aa,14,51),(0x445fbefe9970395e48,14,56),(0x2c84b88746ca373398,15,51),(0x47c19b73da81e848be,16,46),(0x1b1495efadde5dd40a,16,51),(0x339a660b3d359f0e5a,16,58),(0x737dd0b4e0f4c32174,17,50),(0xc6fa6e73264a038842,17,62),(0x7aa6dac5016ca350c8,18,43),(0x67d78b275202da604c,18,46),(0x491dc5a857b4887026,18,59),(0x43931b0f9006695f0e,20,51),(0x38424b0b7183826ff0,21,29),(0x94d0404c5575e46e4,21,46),(0x13b98a3cba1fc49600,22,29),(0x3d314642764cd30a72,22,46),(0x1685cfc528c3cdaf7e,22,47),(0x2cffca3e9ae2ac6b94,22,61),(0x1f33206d5ac41bead2,22,62),(0x1defb69ccf1bc2821a,23,62),(0x3ef365692fadfaba94,24,35),(0x6a26c90cc1d34f69e6,24,53),(0x6d7bb7e744ea192b18,24,56),(0x18a27cdcd8914189c8,25,29),(0xc80e22881e02e4deea,25,45),(0x4439c27eb3249a4746,25,47),(0x70961cbbc00224b782,25,48),(0x1732b0c22155ddf8be,26,48),(0x8c1fef4e4a5383833a,26,57),(0x101d5d7295110f5d48,28,29),(0x72f93d8c8193f68044,29,33),(0x71cef48fa10402980,29,45),(0x29d780c64f8c2ef66,32,39),(0x5ae4eff8aa4156ca2,32,50),(0xbb9bad48e65bb35c6,32,54),(0x8963663648af17f3c,33,33),(0x273478c428f9f2e2a,33,39),(0x77f5cdba25f18384c2,33,51),(0x2318b25d869b6c64da,33,54),(0xe7573e87a08ae25844,33,57),(0x14cc9bcef1d26fad28,33,62),(0x1ee9c4d6a788263ee,35,40),(0x9441fdca8cf29c2d2,38,48),(0x411cd34090dd8ab3c,38,49),(0x897d7ffbc33612703,38,56),(0x28e247943de0f3825,38,62),(0x11b674677a3bda2e6e,39,46),(0xa74019f23b0dddacf,39,50),(0x243572fff2808d927,39,51),(0x67aa6608a343784a6,39,56),(0xbfa9267f95db1c7b1,39,58),(0x38774399d0c4d5dd0,40,46),(0x8af86428484d60333,40,47),(0x53cef6fee47c3d29,40,51),(0x14248338a76249cba,40,62),(0xe3c1d2374b728624a,42,46),(0x1f4308ccc78fb8dc2,42,51),(0x71eeb3f891256d031,42,62),(0x75302c569dfc2c1d8a,45,45),(0x34495e5faf626b0ca4,47,47),(0xb9d9b4d7a42e1fab3d,47,61),(0xd1899db4cda4a7c009,49,52),(0x3c157092f203833a16,51,52),(0x13aef317cde245abb1d,57,57),(0x7218b5e39995e2f2a4,57,61),(0x55bd6fa11b184735b8,59,59),(0x9e2403029b0b72dabc,60,60),(0x80fdfd6f5c1ea4dc1d,61,61)]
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
theorem conclusion : AffineWireTree.Solves t7305 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7305

namespace W113Vega13.C00.N7306
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7306
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7306.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2dbdeb4,0x210010001111,[.raw 2 0x3df7f55 8 0x133020136020904]⟩,⟨2,0x509e129,0x110020001111,[.raw 2 0x35fff55 38 0x133024b3a02de3703db364b3004a62f04f12e03280827132601be1d01be19501832170a941b]⟩,⟨2,0x9293613,0x1001010200110,[.raw 2 0x1f77fd7 27 0x132020f3a05380534052f01280a241e230621041d021614002317]⟩,⟨2,0x465af58,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3e1d03,0x1201101110000,[.raw 2 0x1f5d5ff 8 0x136020904013302]⟩,⟨2,0x27419eb,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0x46f624b,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x6e137ff,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x4aa4e26,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013802]⟩,⟨2,0x36e67e2,0x1010010201110,[.raw 2 0x1df7f57 18 0x139013301300601380130012d012c012b0a]⟩,⟨2,0x195ee93,0x1011010200111,[.raw 2 0x1d77fd5 29 0x14390a34142d052b012a0220081d041b061a10160215040e4619013a02]⟩,⟨2,0x3fae96a,0x110101000112,[.raw 2 0x35ddfd7 10 0x1380201330130012d06]⟩,⟨2,0x5171e59,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x55f0725,0x110101211001,[.raw 2 0x35ddd7d 27 0xf3a05380534052f01280a241e230621041d021614002317013202]⟩,⟨2,0x39ffd,0x110101211000,[.raw 2 0x35ddd7f 14 0x13a0134012c0601380131012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7306.length) := [(0x5fa91,0,0),(0xbfded,0,1),(0xbfaef,0,2),(0xbf726,0,3),(0xbf44e,0,4),(0xbf76b,0,5),(0xbf8c4,0,6),(0xbf975,0,7),(0xbf7f5,0,8),(0xbfb35,0,9),(0xbf669,0,10),(0xbf62c,0,11),(0xbf967,0,12),(0x668acbc,0,29),(0x5f727,1,1),(0xbf236,1,2),(0xbfb9d,1,3),(0xbfb95,1,4),(0xbf90e,1,5),(0xbfab5,1,6),(0xbfa2e,1,7),(0xbfa4c,1,8),(0xbf522,1,9),(0xbf7da,1,10),(0xbfcf5,1,11),(0xbf074,1,12),(0x5fb20,2,2),(0xbfbcc,2,3),(0xbfda6,2,4),(0xbfa3b,2,5),(0xbf655,2,6),(0xbf6b6,2,7),(0xbf9b4,2,8),(0xbf411,2,9),(0xbf8b2,2,10),(0xbfa91,2,11),(0xbf559,2,12),(0x1d1fdb36,2,29),(0x10e7a5eee,2,36),(0x8850c7d4,2,54),(0x16c1bf87,2,57),(0x5f8fd,3,3),(0xbf3b1,3,4),(0xbf7eb,3,5),(0xbf84e,3,6),(0xbf81c,3,7),(0xbf78f,3,8),(0xbfa1e,3,9),(0xbfbd9,3,10),(0xbf67a,3,11),(0xbfcbb,3,12),(0xf53ee31,3,38),(0x7f14f1a7,3,45),(0x49d3e05,3,47),(0x45976689,3,52),(0x395c4723,3,57),(0x5fa00,4,4),(0xbf922,4,5),(0xbf6fc,4,6),(0xbf830,4,7),(0xbf896,4,8),(0xbf998,4,9),(0xbfa33,4,10),(0xbf5ee,4,11),(0xbfbed,4,12),(0x5fc8b,5,5),(0xbf645,5,6),(0xbf6d7,5,7),(0xbf8b6,5,8),(0xbf74b,5,9),(0xbf98e,5,10),(0xbf747,5,11),(0xbfa0e,5,12),(0x5fd9a,6,6),(0xbf9ef,6,7),(0xbf781,6,8),(0xbfb33,6,9),(0xbf63f,6,10),(0xbf896,6,11),(0xbf7d9,6,12),(0xa24e832,6,29),(0x5fc52,7,7),(0xbf70e,7,8),(0xbf9d3,7,9),(0xbf794,7,10),(0xbf879,7,11),(0xbf907,7,12),(0x5fb00,8,8),(0xbf8ac,8,9),(0xbfaf8,8,10),(0xbf6c9,8,11),(0xbfd59,8,12),(0x5fc42,9,9),(0xbf6c4,9,10),(0xbfa8f,9,11),(0xbf490,9,12),(0x83314d4c,9,36),(0x5f986,10,10),(0xbf9eb,10,11),(0xbf358,10,12),(0x4f6721dc,10,51),(0x5fae8,11,11),(0xbfcad,11,12),(0x5f6d2,12,12),(0x47ff038,12,14),(0x111189f,12,24),(0x1c752eec,12,29),(0xe5dc00a,12,45),(0x7918e40c,12,46),(0x79225d98,12,51),(0x100c35b,13,45),(0x64f39d2,13,51),(0x6985fa5,14,29),(0x8ae5d07,14,51),(0xadc0799,16,51),(0x78c8f4,16,52),(0x2426e5c,20,52),(0x1dfce4a,21,51),(0x2b17e98,22,24),(0xb2a68a,22,38),(0xfdf5b8c,22,46),(0x5637801,22,47),(0xbd143aa,22,51),(0xc1b43cf,24,36),(0x5faef12,24,53),(0x1506b444,24,57),(0xbb1944b,29,45),(0xf4a9321,29,46),(0xe9971a9,29,47),(0x9fd4095,29,48),(0xd2d58cb,29,52),(0x6f175cd,32,55),(0x67eb3a,33,54),(0x2795815,34,46),(0x9a618c8,35,55),(0x603a8fb5,36,52),(0x282084c,38,48),(0x2283bbf,38,56),(0xa5b5d1,40,46),(0x21e1ea4,44,45),(0x130eece6,45,45),(0x195a1f8,45,46),(0x47386980,45,48),(0x46a0f3ad,45,49),(0x10381090,45,54),(0x12ed086f,45,57),(0x1dc88fa,46,47),(0x2b85074c,46,57),(0x71ad58,47,47),(0x13169be0,47,55),(0x174361a4,47,56),(0xb604c75,49,52),(0xf383149,51,51),(0x24d26df5,51,57),(0x267dd79,52,53),(0x1b99e488,52,57),(0x3db96d4e,52,58),(0xeb93fdf,55,57),(0x86b976b,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xc88cc,![17,-40,-17,0,-6,3,23,16,-12,-3,28,5,3]),(0x142a87,![2,-2,0,0,2,3,-3,-3,-2,-2,-2,4,1]),(0x5322b,![21,-20,1,-3,19,28,-26,-33,-19,-18,-16,40,6]),(39376,![9,20,-4,5,13,-7,-1,-10,-24,5,19,-12,40]),(0x160a95,![14,-31,-27,40,33,3,1,1,10,-16,-22,18,-37]),(0x256941,![34,-40,-21,-12,15,0,4,-3,7,-16,24,16,-12]),(0x28f374d,![2,0,-1,3,2,0,0,-3,-4,2,-1,4,4]),(0x5f18d,![14,9,-31,0,-17,-23,40,26,-10,28,-10,2,-8])]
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
theorem conclusion : AffineWireTree.Solves t7306 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7306

namespace W113Vega13.C00.N7310
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7310
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7310.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2f5cbac137e38d1e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1a97bc8186de0e76,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x201d52a429fbbc06,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0xb45bfd076ebee74,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0x6a434d69803db32,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3886d81cddc4be4c,0x1001010121000,[.raw 2 0x1f7777f 19 0x135020532052d0a2404210220021d020e0a0f]⟩,⟨2,0x62df9f17a8ee404,0x1001010201011,[.raw 2 0x1f77f75 19 0x1360200040532052d0a240620021d020e0a0d]⟩,⟨2,0x2430c7f9bfdcd10c,0x1001010101020,[.raw 2 0x1f7777f 19 0x136020532052d0a2404210220021d020e0a0f]⟩,⟨2,0xf630237608ad5d8,0x10110201100,[.raw 2 0x3dd7f5f 25 0x12f0205340532052e052b1e230221041d021302121e0c1415]⟩,⟨2,0xbf0a4b2c4f37464,0x10120101100,[.raw 2 0x3ddf75f 19 0x12f0205340f2e0a2b02120210020e040d140f]⟩,⟨2,0xf4da63ba954f38,0x1001010201010,[.raw 2 0x1f77f77 21 0x13602052d052b0a240420021d0215020e0a000a11]⟩,⟨2,0x2287a1a93be67af8,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x2007e674c4d27f0,0x1101001210011,[.raw 2 0x177ddf5 25 0x5340532052e052b1e230221041d021302121e0c1415012f02]⟩,⟨2,0x10b101560d35088a,0x1011020001111,[.raw 2 0x1d7ff55 21 0x137020a350a340532052d1e240620021d020e0a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7310.length) := [(0x7e82646adb55ccb4,2,29),(0x4f2568793b3d8614,12,16),(0x4a67daa4605cfdf0,12,18),(0x6d5e690c130110e0,12,24),(0x12817c48d440f0524,12,33),(0x2a339cf064628046,13,55),(0x1d5c0eae918dd4b2,14,29),(0x18509cf249870ae6,14,48),(0x2c3e8b75073ef950,14,52),(0x5eef047045d95348,14,55),(0x1ed4c2c130d39a80,15,36),(0x2b1922829ab8828c,16,55),(0x3585d892da8746e,17,48),(0x40a136d024783cc0,18,36),(0xf44b94295b8d4e2,18,43),(0x193ec7a094df2588,18,50),(0x142cfb2a7dac4f0c,20,36),(0x162031de380d0740,20,47),(0x1abb22795f456200,21,52),(0x1603200db367909f0,22,36),(0x382c4cbcc75c8c3c,22,43),(0x67eec82d4006809c,22,45),(0x35e8b7b1140e98a4,22,47),(0x23180ba290bc68c,22,50),(0x2bde6b041e4f2940,25,45),(0x3e5c3b59435a25a4,25,47),(0x7fd9c63de1ec06,25,48),(0x5d08f51a2d3dffc,25,54),(0x21936a948dd0c6b8,26,35),(0x4987782b855b40d8,26,36),(0x240166f9ee44522c,26,54),(0x8ce0c47cf8d9fec0,28,36),(0xde58476e64d58f8,28,45),(0x1dc02612c4090b7a,28,47),(0x42a10734ff71d472,29,29),(0x59d6352a9cf8bba,29,32),(0x1cdadcce37f4a50c,29,33),(0x24512db72bc3b772,29,36),(0x84b868cf612373d3,29,45),(0x29a931f7c46ac62c,29,46),(0x45172a89b99aabc2,29,47),(0x3852341f650e1aa3,29,50),(0x30da38cbe506852,30,47),(0x3686528b9980b36,31,47),(0xd5b97da713f97ac,32,33),(0xf41b51b19cdd3cc2,32,48),(0x63da55aaa959b41e,32,53),(0x872b192c78b3ec8,32,54),(0x58b796aa68b05568,33,35),(0x13ae4795ea7154b3c,33,36),(0xcc95ca743db60e34,33,54),(0x893b2a3f9c2f7e50,34,43),(0x1ce9fdb36224f5a6c,35,43),(0x692a9535577a58c2,35,53),(0x297267ba234408fd2,35,55),(0x27f9a905066dc8756,36,53),(0x731f5db0e05ff8f3,37,55),(0x3faa9c21e808b54,38,48),(0x61a45c9e8186fc3,39,47),(0xf927242da94f819,40,46),(0x124b736df68bb44,40,47),(0xde541e5683356a3,40,53),(0xec98258d5c0f9e4,42,43),(0xdcc7d86d2346a9a,42,48),(0x966a4d320f83966,42,50),(0x470aa81e65b89773,43,43),(0xd50b6a0c7d4bd6c7,45,48),(0xac9221e7a8a24be4,45,54),(0x16cf3d0b7360ded9e,46,54),(0xd2cdba610c7fa99f,47,47),(0x557c1bc555aaad27,47,52),(0x25ccef8b0faf5d26,47,54),(0x1265b97f45e30468f,48,50),(0x5166f2bd62b12356,48,52),(0xd4e5f3ae79592988,50,50),(0x34954a9aabbd2c61,53,53),(0x16fb752f1653ef6f8,53,54),(0x15316e00cdda5ca0,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 87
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
theorem conclusion : AffineWireTree.Solves t7310 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7310

namespace W113Vega13.C00.N7311
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7311
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7311.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1a53c24f053e422130ec,0x1011010200111,[.raw 2 0x1d77fd5 29 0x532052f052d0a220221021d02160215020e0a0c0f1501370133013006]⟩,⟨2,0x21750bcd218987a95bac,0x1001010121000,[.raw 2 0x1f7777f 19 0x135020532052d0a2404210220021d020e0a0f]⟩,⟨2,0xdbc005e3b19fd987ca0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa680d68d010bd4bfd38,0x1011010200110,[.raw 2 0x1d77fd7 14 0x132020a04013701330130020008]⟩,⟨2,0x8e1c0d46a6ed93729ec,0x110101010121,[.raw 2 0x35ddddd 19 0x532052d0a2404210220021d020e0a0f013602]⟩,⟨2,0x6dca9763f24408560ec,0x120111100,[.raw 2 0x3fdf55f 12 0x12f012e012b06012c020c04]⟩,⟨2,0xd87c28d9f6592647ccc,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x5cc75969f46c4440fbc,0x211010001111,[.raw 2 0x3d77f55 10 0x1330209040137020c04]⟩,⟨2,0x46b992a72cb1264b6c0,0x1211010001111,[.raw 2 0x1d77f55 10 0x133020c020906013702]⟩,⟨2,0x79f81504ed0097a6812,0x210010001111,[.raw 2 0x3df7f55 23 0x133020a3705350532052f041d02120211020e140c0f13]⟩,⟨2,0x2241e586391ee01bb36,0x110020001111,[.raw 2 0x35fff55 37 0x1330201c8374b3201c83001c82f03902e4b2d052a022908264b250196241e1d321804d81b]⟩,⟨2,0x61899e34510d4143b78,0x10120101100,[.raw 2 0x3ddf75f 19 0x12f0205340f2e0a2b02120210020e040d140f]⟩,⟨2,0xc5bdf562b81c858ae94,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0x8b4759217891356ea00,0x110101020111,[.raw 2 0x35ddfd5 19 0x532052d0a2404210220021d020e0a0f013502]⟩,⟨2,0x2726f55814e5986ea44,0x1201101110000,[.raw 2 0x1f5d5ff 23 0xa3705350532052f041d02120211020e140c0f13013302]⟩,⟨2,0x33c4b221264abe1ab10,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x83cb89b68a08eded5bc,0x110101211000,[.raw 2 0x35ddd7f 14 0x13701330130020a080132020004]⟩,⟨2,0x28290d234ceb7e716a8,0x110101211001,[.raw 2 0x35ddd7d 14 0x13701330130020a02000a013202]⟩,⟨2,0x74b22bab4fcf7fb810,0x111021000111,[.raw 2 0x357dfd5 19 0x534052f0220021d021a040e0a0d0135022404]⟩,⟨2,0x1864c9465a1e414d34c,0x101021010011,[.raw 2 0x377ddf5 25 0xa340533052e052b0220021d02190218020d0f13012f020c04]⟩,⟨2,0x38b1e937fff7928a590,0x110121000111,[.raw 2 0x35ddfd5 29 0x37373733372f012a01dc2420210a1f361b20190a0f2c0e028e17013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7311.length) := [(0xa1929221aa0376b369e0,0,29),(0x42b970d9adafc14738750,0,53),(0x32489d5164943e0fa78,2,29),(0x2383b9065624657328938,2,36),(0x4b48569dc9b1366636c,2,39),(0x13f406581f16f3c5c448c,2,50),(0x16927931f1ee9d7d30774,2,54),(0x14a45e0b7f56db11da18,3,32),(0x2f98b6bfe50f6d9a31b6,3,53),(0xd4dfab6f54292258470,10,24),(0xaf33ed4913d4cef72346,10,51),(0x6663eef371810cf9f4b0,12,14),(0x8d5ca3a717e8b18bd3f0,12,24),(0xf03a1ec0c1a2b53be768,12,26),(0x1d2abf86f40150b462d8,12,32),(0x1460012c472797e62f948,12,33),(0x6c0a504eb9e49314cac,13,47),(0x12c97c83e3eab25f0124,13,48),(0x33eaacff5dd75f9dfc74,13,51),(0x4f5a2c2529ceedeb1c0,14,18),(0x482cc3e9aa197da408,14,22),(0x1b5b66a931ab4d9ddfe0,14,36),(0xe081c2d0f860984e95c,14,43),(0x1da5ac8b27865e94454c,14,48),(0x56dfca13040c321b0818,14,54),(0x150ca7dfc1cf6c41e050,20,47),(0x13aaa1043708db16d460,21,29),(0x18a5882284908b39128,22,29),(0x100de66d75c0e8aeab7e0,22,36),(0x2ebe31500a04170bf7f0,22,46),(0x3877564ccbc6882e1c20,22,47),(0x704b493e29f3724ff150,22,50),(0x1667a1a7c1e492064a14,22,51),(0x53c4bf8ddf03e66fb10,24,29),(0x2911e029239891406f78,24,47),(0x2ef2562491b3077ef198,24,53),(0x397fad481df781ffe728,24,54),(0x78f38155741ac7a7ef4c,24,55),(0x9f526f2e001c6c63bd0,26,29),(0x8cdd7ca2cbd20590358,29,29),(0x241f0b0d05514f4a7128,29,33),(0x15468bd8e0a335fa976c,29,45),(0xf4dbe55b2986fe62f0,29,46),(0x19be6258332afa8dc24c,29,48),(0x61fe40befc65d8019c7c,29,50),(0xeeca988639dc1f35224,31,47),(0x1244c17174057d9744e4,32,48),(0x1ec89bd22767f36aac0,33,33),(0x1327c0208bba9d00b230,33,36),(0x399c4cce8b4a59038264,33,43),(0x67ce10230106b03c38d8,33,47),(0xb9513feb0375e5c4f63c,35,51),(0x1218b16fcdd2242c5139c,36,43),(0x2b6b36e58c008074c9c,38,47),(0x746fc5288d23a6bf0d,40,51),(0x5a58eaaa15c58564b74a,43,43),(0x391ed4dbf4db88bed398,43,50),(0x81f534d038d4822b7a08,45,48),(0x71404b7e17d59760256b,45,51),(0x1d6d3ee5e61603c1c7ea,46,47),(0x2dc05ff6b26f96d9cfae,47,47),(0x32a0f7f171ae9c622559,48,53),(0xfbed3bfa1d82d72425f6,48,55),(0x1fd335b1f5509a3bffb9,51,51),(0xc8c6eac2623369eba7d0,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1ddeef8496e8497c1c60,![3,2,1,-2,-1,-2,2,-2,1,-1,4,2,0]),(0x1e36cc7d9856e83860,![16,-25,-35,25,-14,-19,17,40,10,4,-1,-5,0]),(0x26e668e906eea18d68,![9,-19,-5,-1,-16,18,9,-12,-7,-14,-10,40,0]),(0x3af2ab0d6f0c784608,![40,4,-17,-24,-11,22,-26,4,-9,6,6,-14,0])]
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
theorem conclusion : AffineWireTree.Solves t7311 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7311

namespace W113Vega13.C00.N7314
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7314
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7314.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x6eda65dc8594e1f7c0290,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x557190e2b22d2a232ba40,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x91ae4e1b7446346c04d3a,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x4c49dd1e85fd1a011662c,0x1001010100210,[.raw 2 0x1f777f7 10 0x1320201360133013006]⟩,⟨2,0x6cd3b867cd983aae513e2,0x1001010101210,[.raw 2 0x1f77777 6 0x13102013602]⟩,⟨2,0x681f28ef92e4e5ff94f14,0x1012010000111,[.raw 2 0x1df7fd5 25 0x138022d3719341930192b01270a20081e121d121208117315]⟩,⟨2,0x2de1f71dcf3942832e1e2,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13802012b020604]⟩,⟨2,0x53746d6140154808002bc,0x1001020100110,[.raw 2 0x1f7f7d7 16 0x132020136013501330130012c02240c]⟩,⟨2,0x546818be7bd13df1809f2,0x1001201111000,[.raw 2 0x1f7d57f 27 0x1300207380436063403330132032f022d042b0c24021d02100c17]⟩,⟨2,0x56ae2710975e8bf453158,0x110020001111,[.raw 2 0x35fff55 19 0x133020137013601320130012e01250224020f]⟩,⟨2,0xead42fc2e72b9fd88c4,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x16734d25af9a0a9eeac92,0x10210101100,[.raw 2 0x3df775f 25 0x12f020a380f340a30052e0f2b0a240221061d0213320c1915]⟩,⟨2,0x53a1954d34812c9a5b14a,0x10120101100,[.raw 2 0x3ddf75f 19 0x12f0205340f2e0a2b02120210020e040d140f]⟩,⟨2,0x98de19654f9ef522e3ac,0x1001011200011,[.raw 2 0x1f75ff5 16 0x13801340130022402230a012b020a04]⟩,⟨2,0x82c921b00ad100b46af1e,0x1001010121000,[.raw 2 0x1f7777f 22 0x1350241364132022914240a233021041d020d018211]⟩,⟨2,0x378a21580744c702ef3e4,0x1020111000,[.raw 2 0x3f7f57f 23 0x13702192e022a01aa2414210a170a100a0f2c0e018711]⟩,⟨2,0x3a56c750ec3daea13e350,0x1010210101100,[.raw 2 0x1df775f 25 0x12f020c040a380f340a30052e0f2b0a240221061d02131913]⟩,⟨2,0x19b2fbaa06dad39d6ce7a,0x101201010011,[.raw 2 0x377ddf5 25 0xa380f340a30052e0f2b0a240221061d02131913012f020c04]⟩,⟨2,0xae0c4d86809969bf0a4c,0x1121110000,[.raw 2 0x3f5d5ff 33 0x5f3755363c3455324b303c2f2d2e23250182240c20141d0819018c190133020c04]⟩,⟨2,0xa9fba97fb281b1f305f2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x339f948f92dfcb3c9e018,0x110210000111,[.raw 2 0x35f7fd5 27 0x7380436063403330132032f022d042b0c24021d02100c17013002]⟩,⟨2,0x19c3c10944a92c98a067c,0x1001101211000,[.raw 2 0x1f5dd7f 19 0x13002013601330132012c022402230222020f]⟩,⟨2,0x1d68856fd080a740c1ad0,0x101001210011,[.raw 2 0x377ddf5 23 0x5340532052b14230221041d021902120f11012f020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7314.length) := [(0x293a7064789dad8ffca54,12,18),(0x1bb483f6ccf7a81c8e3c2,12,38),(0x38228a50809494eaa78c2,12,40),(0x304b87c31fa5229c7ca070,13,51),(0x1291e1e72df279a43766fc,14,35),(0xe187fe61a06b0206570e,14,39),(0x727217dd75572d6784fea,15,51),(0xf88cd9eb7d290b56c4e98,16,33),(0x2009d7dc720771a8ac4dbc,16,43),(0x1502f94b77d0448e90e3a0,16,56),(0x9c15a4d5975b45b4f2cce,17,53),(0x186206acf7db218600638,18,19),(0x3b8275dbb96e81a935f2c,18,25),(0xa9d51482f27371826d130,18,35),(0x32ee13d623de5cee62374,19,43),(0x28218515b2472a0a5c5a0,20,36),(0x3b83ea309b0c4a9d8f246,21,47),(0x4f88ec6d631c660fd7c54,21,52),(0x4341a50dc4ec496f17380,22,36),(0x20eda6f13105864ccfd3a2,22,45),(0xde5c104504efcdd2b4ada,22,46),(0x6875af784d9f7d313a60,22,52),(0x41858f809225c2bd7869a,22,56),(0x68b557848812f0f723ca8,23,35),(0x389352c4e96ab16a320a70,24,35),(0x3e7cd120debf75760d7e6,24,48),(0x7fd628b3683ca41a559de,24,50),(0x318a51d1c4220bded5476,24,53),(0x63ee82c5f62f6112c1898,25,29),(0x9879df0a403c1efc2164a,25,47),(0x2a40b5a497632f00798d14,26,36),(0x365f0e8ffea18a0798886,26,53),(0xef426fb697b42ffad739c,27,35),(0x90429251eadad9a4d0bb0,29,29),(0x440aea2bf1b909b786da,29,42),(0xf3ffa1910a586288c90da,29,45),(0x193fe288afa67f9b14cb4,29,48),(0x16776f15a08525dd119316,29,54),(0x698b9a665f534ccae922c,31,35),(0x612cf63597857acb9e4fe,31,47),(0x1506d5cab3dd241b364fc,32,32),(0x1b55d5faaadf423275388,32,33),(0x635275665dc4101ea3fa,32,39),(0x41d61a21c5b9f46c4b95e0,33,36),(0x1d960991862577a8b1c50,35,40),(0x6c3d68917b018a62e8152c,35,54),(0x71bfb338fce1d3307a03a,36,38),(0x9ddd624d135b739486de8,36,40),(0x7a299500a05e3ce3df6a8,36,42),(0x2d1842e2fb384318dd307,38,48),(0x2a003c0e4517d55bfdd93,38,53),(0x1eddbddd6206e6f9b2085,39,48),(0xc19387e93378c9b6647b,39,50),(0x2dd970fb2492992738041,39,52),(0xda4ae4fda711ecd09bdb,39,54),(0x5c2c776e3a9acced991ee,39,56),(0xae6e55240d3200844457,40,46),(0x333532c313a1741859afc,40,51),(0x111691269e2a0f976e0e3,40,53),(0x5f7362ea88ead551ab6c5,41,48),(0x1a0f9845bbc000bdb3d80,41,52),(0x45a4ee284a0e4ad0d3977,41,55),(0x475c818e6aecea1023d3d,41,56),(0x1b795096e53946809794e,42,56),(0x7dd3ff9410b65737fcdf1,43,50),(0x50bf92a99469ab51e7c6b4,47,47),(0x269e816ff49f46d8f6860,50,50),(0x5d4fff900288d924ace57,51,51),(0x94d9f2c0e2da8bc942551,55,55)]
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
theorem conclusion : AffineWireTree.Solves t7314 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7314

namespace W113Vega13.C00.N7316
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7316
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7316.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x7f154dd5a878b7ca4b3c72,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1666d95cbc93e12b666d576,0x1001010200110,[.raw 2 0x1f77fd7 10 0x132020138020a020006]⟩,⟨2,0x5cda854ec2e5cdf908e708,0x11010200111,[.raw 2 0x3d77fd5 25 0x53605340a320a2f052d0a230221041d04160f130138020c04]⟩,⟨2,0x17b667dd8744983a5e162fa,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0xb03b817636f16a434f0380,0x100101211000,[.raw 2 0x37ddd7f 19 0x1380205360532052d021d0416021502100f0f]⟩,⟨2,0xf38c8c6bec4cc349aacf58,0x1001020100110,[.raw 2 0x1f7f7d7 16 0x132020136013501330130012c02240c]⟩,⟨2,0xa3b22139359fa04e543098,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0x23a565660591ada4fd9f3a,0x110101011201,[.raw 2 0x35ddd7d 10 0x1360133013006013202]⟩,⟨2,0x75bac8d9084f4e06de3748,0x1011010001211,[.raw 2 0x1d77f75 10 0x1390201380136013206]⟩,⟨2,0x9a5dc4e3d119b954eae6da,0x10120101100,[.raw 2 0x3ddf75f 19 0x12f0205340f2e0a2b02120210020e040d140f]⟩,⟨2,0x556b6fe4ce626afc8aab3a,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x8770f325aa245a5af4dc94,0x1010121000,[.raw 2 0x3f7777f 25 0x1370241364132022914240a233021041d020d02840c018213]⟩,⟨2,0x6781349cdab3d05eb353ae,0x1001010121000,[.raw 2 0x1f7777f 22 0x1350241364132022914240a233021041d020d018211]⟩,⟨2,0xf5dd9c4f66397c768ba70c,0x1020111000,[.raw 2 0x3f7f57f 23 0x13702192e022a01aa2414210a170a100a0f2c0e018711]⟩,⟨2,0x3cbcbf442bf5335588ac9c,0x1121110000,[.raw 2 0x3f5d5ff 31 0x1e38373741361e3441322d303c2f2d2e19253224101d041964190133020c04]⟩,⟨2,0x337906f00619be5501b09a,0x101001210011,[.raw 2 0x377ddf5 23 0x5340532052b14230221041d021902120f11012f020c04]⟩,⟨2,0xa7543180a71ff0f0f82c34,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x6ee9d41d51d95015de172,0x110101010201,[.raw 2 0x35dddfd 6 0x13602013102]⟩,⟨2,0x280f191e5b7e1cf5dd2caa,0x101021010011,[.raw 2 0x377ddf5 23 0x5370a34052e0a2b0221021b0219040d1411012f020c04]⟩,⟨2,0xa1ef1891614172d5b9386,0x1110101020111,[.raw 2 0x15ddfd5 25 0x41364132022914240a233021041d020d02840c018213013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7316.length) := [(0x690faead68a77f029ba24c,12,28),(0xa4cbd135541c25e55477e6,12,38),(0x39451589d302fca1abb1de,13,51),(0x268b57db257fa0d91549ad4,13,52),(0x19284e6af4e59b508adb1aa,13,55),(0xe73f7d450f835968a5c9a2,13,57),(0xd0a7edca52fba786d13ece,14,56),(0xa81ce84933c90ba3d857a,16,43),(0x55ac502f978277865ab4840,16,57),(0xe93136f33c1004b6a70c78,17,35),(0x456e712252dc0b4f04247a,17,56),(0x76d8c9c5636e9f9eb0f7e,18,45),(0x787ea379e8a762f02dc77c,18,51),(0x7b890e0f3fab1d4dc0fcde,20,50),(0x1fc0851cc05eb3c9f5d57dc,20,55),(0x100e6bd0601f391f510da4c,21,29),(0x210326105b87668693da832,21,47),(0x116988e23d1edad405a5e92,21,48),(0xf92a3f4576f6ad8797d380,21,52),(0x4b6b89945ca9d5e101f78ee,22,45),(0x15dc7337f960aa823edf8d8,22,46),(0x2c9983f8ebba5bfb44c072c,22,54),(0x28198a5300614e505961f76,22,57),(0x29b353fb05009bffb373d4,23,36),(0x33e9ec15e878ec9b3d554c4,24,35),(0x305a1d171b97f73e00986aa,24,56),(0x12462887358a1b013629e2c,25,48),(0x387cf56d60e19b32680ce0,25,52),(0x32660259885d22ea2bca140,25,55),(0x491c53615dc938ddaf5878,25,57),(0x7138a8f387632e92345b9e8,26,36),(0x42ae85e55223eaec23f0d8,26,51),(0x39444b60d6d2988fc8c58,26,53),(0x1dc73e801302f799ef5578c,27,36),(0xf044548bc795ed12270430,27,48),(0x2ea5a3581621251824c9230,28,36),(0x6efbe5f992f8842010977e,28,45),(0x10992c26ffefb753a5f8268,29,29),(0x17432b220fe19e45faaa2c,29,38),(0x10a08cf37c74215c6cad76,29,41),(0x4d596f5aa27006c77f93e,29,42),(0x189d0f30d068d7dac05fe32,29,45),(0x29cf1269502e69b512b7c0e,29,46),(0x1f2daff641e5022df5ba876,29,47),(0x6acfc34d974329521ca61e,29,50),(0xda358bc5876e2e7a9196dc,30,36),(0x9a0e4103c08218d23fbb12,33,51),(0xf4ab6ef062111ccb475440,33,53),(0x9919dd95e7759d146ffec5a,35,54),(0x70b49a7f8264eb78760c02,36,38),(0xce21f84aa2a262fbc9db1a,36,42),(0x4edda9b004630712f0cfa6,38,48),(0x59a96ac5396fc01248d2e0,38,56),(0x1a0a857fec2efd95317c93,39,46),(0x2ee09440602a4ba290b1f2,39,52),(0x12eafe35342cd895e0659b,39,54),(0x40ecb75132ba9eb039ddee,40,45),(0x174360a4e1a165806c17cc,40,52),(0x61f81c5f1a83ed0497fa8,40,53),(0x2a8a59c07f649d67350aa9,40,54),(0x496c949a27279870433c03,40,55),(0x2e879b83bead188878e68c,41,48),(0x762c81a948d6c1c66a69ac,41,57),(0x319bdba6811645cbd95fc9f,43,43),(0x1867a48697fe258e3603b71,43,50),(0x1aea28e849f5da1624400af,46,55),(0x902941567773ca4a9bbe397,47,47),(0x10d9cc8f447bf18d2b3ac0e,47,48),(0x89207d8804e4896dd3ad06c,50,50),(0x22df3fef1d7e2259fc08adf,51,51),(0x1dbc9a33a3d4f3a82a75b39,53,55),(0x671ae12ee23d731432b2ce4,54,56)]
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
theorem conclusion : AffineWireTree.Solves t7316 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7316

namespace W113Vega13.C00.N7317
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7317
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7317.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x34e91f0bdb4318516e61bfabc,0x1001010200110,[.raw 2 0x1f77fd7 10 0x132020138020a020006]⟩,⟨2,0x1030db74c3b5faf5c122336dd4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x13d76f364e9089cd0b36130888,0x211010001111,[.raw 2 0x3d77f55 10 0x1330209040139020c04]⟩,⟨2,0xc0ba8ec1220f1220e1ebb7a4,0x1211010001111,[.raw 2 0x1d77f55 10 0x133020c020906013902]⟩,⟨2,0x1690c8c1805eb3ccbda45a79d4,0x1011010200110,[.raw 2 0x1d77fd7 10 0x132020a040138020004]⟩,⟨2,0xb8e9929549d3ea6f74a0fc61c,0x10120101100,[.raw 2 0x3ddf75f 19 0x12f0205340f2e0a2b02120210020e040d140f]⟩,⟨2,0xb65cc3e20e5fcea54af89a3ac,0x10110201100,[.raw 2 0x3dd7f5f 25 0x12f0205340532052e052b1e230221041d021302121e0c1415]⟩,⟨2,0x106e21818848f42f7a3f03e404,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0x664c31bbe7fd152d8ceb60d8a,0x1201101110000,[.raw 2 0x1f5d5ff 23 0xa3905350532052f041d02120211020e140c0f13013302]⟩,⟨2,0xefb6b9c89ad04e7f1d931e8f8,0x110101011201,[.raw 2 0x35ddd7d 10 0x1360133013006013202]⟩,⟨2,0x3dde9347575093190b420bdf6,0x110101211001,[.raw 2 0x35ddd7d 10 0x138020a020006013202]⟩,⟨2,0x21419c105c9f81524036f71280,0x1001010121000,[.raw 2 0x1f7777f 22 0x1350241364132022914240a233021041d020d018211]⟩,⟨2,0x6eaa6354cbb29b01fb362b95a,0x110101020111,[.raw 2 0x35ddfd5 22 0x41364132022914240a233021041d020d018211013502]⟩,⟨2,0x3009705fc055e2d6d7b85a748,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x6e1776db36cc3c77869238870,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x953c17e75d3733ceea4a292e,0x1121110000,[.raw 2 0x3f5d5ff 36 0x2c53901c8377d3001fa2f02932e032a0226321d461b0a1932181e1503f4190133020c04]⟩,⟨2,0x721997385cc6776d6a548ea4c,0x1001121110000,[.raw 2 0x1f5d5ff 37 0x1c8394b3201c83001c82f03902e4b2d052a022908264b250196241e1d321804d81b013302]⟩,⟨2,0xa08f056865cfa937972ec4cb2,0x110101211000,[.raw 2 0x35ddd7f 10 0x138020a040132020004]⟩,⟨2,0x542537d2883ea03560de21d6e,0x110121000111,[.raw 2 0x35ddfd5 33 0x193901fa36193301fa32192f192e022a0829322401c81f0a1d0a0d04a619013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7317.length) := [(0x2028ce9120fd9a5b3e17a49360,0,29),(0x1889bbdcbe5d9aa06e6d602dc6c,0,53),(0x10e835f778b11cb29f9c09e7928,0,55),(0x7704a4cb6fe1a4a15d0c370d74,0,57),(0x3ec67272a3fae22244d00f4b8,12,17),(0xa05d3df5eda6ff19e218bdc610,12,26),(0x5ae097eeb605f689ee7bbce798,12,33),(0x53f4257434ffb1a830a221f6f4,12,53),(0x2e7aed492c2099ec0581e95cf8,12,55),(0x1b7897c9a6c6a539097d5eed00,13,48),(0x4728122fba32adabde68f8d21e,13,51),(0x3c8ad14018ef64218ffd97996c,14,48),(0x2c6d787a376c5ea902c36ae0c,14,52),(0x272c5456cce35d63e495a8e5be,15,51),(0x3139d4e9c9dd0ec55b506b4900,17,36),(0x36345cfb82008f34426fbd17c,18,52),(0x30911d9d0edf85428c6da3550,21,29),(0x1034481b0b8dc0f23fb75266318,22,36),(0x3cbcf80b49ee7094800b19ddc,22,43),(0x164080971980b0cc78de308798,22,47),(0xb94b228334a7deb3737a44e88,22,54),(0xccc9396f074ac6d815ce782eb8,24,35),(0x5b62cd5f4443591f974fbb18,24,39),(0x38a761df95ffa3c1324927869c,24,48),(0x34e12ddfab02ae0930626834d4,24,53),(0x20bfbc468990457f2ea9b794e2,24,55),(0x1483e8df93805b76bb04d35134,24,57),(0x44fc08360d88b5e26f81ef994,25,29),(0xc0744382b31672262446af2a4,26,29),(0x22259e71277dec61181463d20,29,33),(0x69ca94508bfd4eb9a53e1f7b54,29,35),(0xae23074750772248274d75eec,29,43),(0x685b20565f6052dd6448656176,29,48),(0x63ead4f4e4545e5cfe5ac8f6f8,29,50),(0x37b1006dc329434e36f2999e88,29,52),(0x7575c3b8b6bb67bb693b78df88,29,54),(0x3044c30b67e7c0202acd174150,32,51),(0xceb7984ed69feda80e588e254,33,33),(0x9e28b9289ec229253306a15a,33,39),(0xcb8de933bc2cebf0632573ec8,33,43),(0x7f914d7e9c0747550e6def70c,33,50),(0x3992e83adc43e398ce4a7cb38,35,54),(0x20b15bcedb8e77982150022f03c,36,43),(0x94b5263514b8388d7299bc46b8,36,48),(0x1bea5de3eec3cd6f5603a14d210,36,54),(0x20381fecca82fb9922ef443726,36,55),(0x153609044385e644be7677b0b,38,48),(0x2f3da6d514da803edc5d4614c,39,43),(0x26510b3d224474640ff75d916,39,54),(0x24fe33a2c81948039538c659f,40,51),(0x15496645be3101691bd7af58,40,52),(0xeb8f3307da24f394236b9c970,43,47),(0x986fa90a14691e120ca162bce2,43,50),(0x7414f12057e94c4c97410436fa,45,52),(0x19af92c15884f8d5cbef3779917,48,53),(0xb9157d542d5c9dca09d7de68e5,48,54),(0x2501206c4e45d1a4424dc707eae,48,57),(0xbeb725799226546fa50d383634,49,50),(0x40349ec243664a31c43ee1e120,50,50),(0xbdf2f4912cc7147cde10491547,51,53),(0x52228214394e432939843441eb,51,55),(0x4dd4a5ceb0f5f73d69b3eac01,51,56),(0xa9b7cd287757116a74fe709c6f,51,57),(0x303c719795859e3dbc1589b64,52,52),(0x47ecde44bf494643dce47b8a6c,52,55),(0x91eaf9f7e46d0dd496f87f11ec,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1fb534cdf5013c97577a2eb134,![4,-2,0,-1,2,2,-1,-2,-3,-1,-3,2,0]),(0xbf4a69d49278900e4ae0f9598,![1,-1,2,-2,1,0,2,-4,0,-3,1,4,0]),(0xcc7c2b917d28534a2a2b27878,![1,-3,0,0,-1,-2,4,3,0,0,1,-2,0]),(0x1f870478b241dd30847b8b7c,![10,-4,2,5,12,-10,27,-23,-7,-18,-21,40,4]),(0x163fb76268d8cf1bc2658c64,![13,8,-1,-40,6,-9,6,-18,18,-5,26,2,-25]),(0x2eb6c8a55af8948a439ab100,![12,26,-6,-16,-3,-20,4,2,-16,22,8,4,40])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 126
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
theorem conclusion : AffineWireTree.Solves t7317 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7317

namespace W113Vega13.C00.N7319
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7319
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7319.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x146e14790eebd846401b2f24,0x1001020101100,[.raw 2 0x1f7f75f 19 0x13802052f052b0a24021f021d0219040d0a0f]⟩,⟨2,0x176bf80e571ada6a0df45324,0x1001010100210,[.raw 2 0x1f777f7 10 0x1320201360133013006]⟩,⟨2,0x5490dd01826c07bb9e84d0a,0x10210101100,[.raw 2 0x3df775f 25 0x12f02053814370f35053405310a2e0a2b0a24081d02121415]⟩,⟨2,0x1a94e037da2d9509ac95b13a,0x1000210101100,[.raw 2 0x1ff775f 24 0x138022404012a01290128012701261421461d141a01af11]⟩,⟨2,0x9403567a6ac20088a168c1c,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x3b8d81f9240104459c6a9c4,0x110100121100,[.raw 2 0x35df75f 8 0x12b020a04012e02]⟩,⟨2,0xc82e20f249b277419bdff5c,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x138022404012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x916212683b65d926eac764c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370135012c06]⟩,⟨2,0x11446fd1d70bc10b099025a,0x1001020111000,[.raw 2 0x1f7f57f 35 0x135020f3701cd361934053301c832192f0729282401961f021e041d0219060d03a41b]⟩,⟨2,0xcbf8b73eb7d8c189057670,0x10110201100,[.raw 2 0x3dd7f5f 25 0x12f0205380f370f350534052e052b1e230221041d04131415]⟩,⟨2,0x1dbe9a30e59a7052e576474,0x1001020100110,[.raw 2 0x1f7f7d7 16 0x132020136013501330130012c02240c]⟩,⟨2,0xd85751b2be5bc9b9e2f122,0x110101011201,[.raw 2 0x35ddd7d 10 0x1360133013006013202]⟩,⟨2,0x167b39420646c58bb1b79f6,0x111001210011,[.raw 2 0x357ddf5 29 0x12a02b62314200a1e481d0a1c141a0a160a13140d01cd150138022404]⟩,⟨2,0x56ae1fddf0e70b2d12e147c,0x110020001111,[.raw 2 0x35fff55 29 0x133020b360c3506340d320c30062f0b2e022d082516240220021d1719]⟩,⟨2,0x3445726f66cedb4480f6258,0x111201010011,[.raw 2 0x357ddf5 24 0x12a01290128012701261421461d141a01af110138022404]⟩,⟨2,0x6d04bd16a77e93b7792abe,0x101201010011,[.raw 2 0x377ddf5 27 0x53805370a340530052e0a2b0a24081d021a141301370135012f06]⟩,⟨2,0x9d8590f3f36fdaff9b85e4,0x1101201010011,[.raw 2 0x177ddf5 25 0x53814370f35053405310a2e0a2b0a24081d02121415012f02]⟩,⟨2,0x19ab16662ed58a757432dd4,0x112010000111,[.raw 2 0x35f7fd5 21 0x5380a330532052f052d052b061d040e0f11013002]⟩,⟨2,0x278f3ea225efb56b9d5eedc,0x1121110000,[.raw 2 0x3f5d5ff 33 0xa360d35123410320d30122f0a2e062d012514240620061d171901370135013306]⟩,⟨2,0x2719c1353e1a462199ff0ce,0x102101010011,[.raw 2 0x37dddf5 25 0x53805370a340530052e0a2b0a24081d021a14130138020a04]⟩,⟨2,0x39ab46f6b736a574cc9e2e,0x101001210011,[.raw 2 0x377ddf5 25 0x5380534052b14230221041d021902130f1101370135012f06]⟩,⟨2,0x3f278ecb38e06cece924474,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1370135012c06012b02]⟩,⟨2,0x1572740e538323cd399dcaa,0x110101020111,[.raw 2 0x35ddfd5 22 0x41364132022914240a233021041d020d018211013502]⟩,⟨2,0x2cf83090066330aac1cf58a,0x110121000111,[.raw 2 0x35ddfd5 35 0xf3701cd361934053301c832192f0729282401961f021e041d0219060d03a41b013502]⟩,⟨2,0x2133aa2197f1b3e3f34a12a,0x112101000111,[.raw 2 0x35ddfd5 23 0x28380a370534052f052b012a0c21121d02152813013502]⟩,⟨2,0x7c1514316ebd8014b8268f4,0x1001021010011,[.raw 2 0x1f7ddf5 13 0x12e020133012f012b01250209]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7319.length) := [(0x53d23818960d0e5c5a63432,10,40),(0xff5c6120773bbbb114c7f94,13,13),(0x7fc6775d6974f8770e7744,13,40),(0x2f97df1e5f242d4bd411a40,14,16),(0x1dbc119a22ff0c169fdf6682,14,51),(0xf47a3262e3f8cda50022f48,14,55),(0x166bce675ee20e6b3794b0c,15,22),(0x127c979d77518a7ebc2b39d0,15,51),(0x7a09189f4d0662a58cf17ac,15,55),(0x1912019381817853dc267738,16,33),(0x26c16fd5f25ccecd5e2cdfd6,16,51),(0x23b25f14ba6efef19baab398,16,55),(0x8b5f78a70a123387346c500,17,55),(0x444ee0076cb0d2eb174390,18,19),(0x425402a6383360a054fa44c,18,26),(0x1482dac51db2555e155cc0f4,18,33),(0x5dfb4aa9285c735c477525e,18,45),(0x100e486705010d58d78f6c7a,19,45),(0x398ef4604cd85def47e1d3a,20,47),(0x8ed071d78dff1d7f961a1f8,20,56),(0x75bc4868a4fb01ea76e12b8,21,31),(0x9ae08c9b74e2a87d5880218,22,25),(0x362edbd999da941af8aa60,23,25),(0x3d58fa3ed0a847ba33645230,24,35),(0x5234eb85dadf8629eccf068,25,25),(0x108818567816bb8df8afe24,25,31),(0x26728a7a8abc4f0fbc03ef08,25,33),(0xfa17971747f26c5fa29e606,25,46),(0x19390e93acac4b28661508ac,26,35),(0x7616a697a0a69a898e32aa4,26,45),(0x7149509a0c047d002144e2c,26,55),(0x1863b7c0abebedfc205f08c0,27,35),(0x2922d841047eb9ceaf025ac4,29,29),(0x15de7c3bb9d3bd4346d8e23c,29,32),(0x4a117e9107f03a1f4a8fcd0,29,39),(0xf730c28446b45e2f0005c,29,40),(0x28aaa354dca6c3b41b0060c,29,41),(0x3866fe0b08a472713177e92,29,42),(0x5351f4a49cdd0f7b2978962,29,52),(0xe69a535af6a9d94b8a5ce48,30,33),(0x70f9849221bd16aab905bc4,31,51),(0x1ef5fe719000b91f57753c7c,32,33),(0x1639aa3ecb4fd0803d3fa00,33,40),(0x77623603ec001e09ebbe,33,42),(0xcba266dc286a1c58b5107b6,33,55),(0xffd2b92cf88ffbac2050fe6,35,38),(0xdb89c52560d162b2bf654c6,35,40),(0x103c827baf4a5be89adce0ce,35,42),(0x205030285466f93fc3dd4fb6,36,38),(0xa35bcbb543f23da561c31ae,36,40),(0xf1b0c9acf3fa1ff8b804b9a,36,42),(0x7f88ea84fb3fe74da10cc4,38,48),(0xbb83b30822abca54180b77a,38,56),(0x5b54926f60485976c0ffc86,39,46),(0x2a33350214993a1d1a7612,39,54),(0x13f282fe3b321b95a6aee0b,39,55),(0xf7bc26d0fab4f8be824b038,39,56),(0x3e17c5ada8903abd4b3fe31,40,46),(0x1adb80a99c841e91bdb96e1,40,51),(0xfb5fba78ff2b61c6a23780,40,53),(0x3260cfbb588785851b570a2,41,47),(0x5f574826b833c69489a10fe,41,48),(0x5e0713a68984d3e7e8baff,41,52),(0x13517e25b4d17ed4b58207d4,41,56),(0x1efcb67ac6e1d7430eba8c9,42,43),(0x20a95db3fa07a77e04849471,47,47)]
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
theorem conclusion : AffineWireTree.Solves t7319 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7319

namespace W113Vega13.C00.N7320
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7320.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xb0b62301a1385b08,0x1001010100120,[.raw 2 0x1f777df 10 0x1320201380133013006]⟩,⟨2,0xbfc51f64d5774d10,0x1001010101120,[.raw 2 0x1f7775f 6 0x13102013802]⟩,⟨2,0x76e041fb7ab25980,0x1001010121100,[.raw 2 0x1f7775f 10 0x1360135013106013802]⟩,⟨2,0x6f54c52d58126cc8,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370135012c06]⟩,⟨2,0x47c7c5bce25df2f8,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370135012b06012c02]⟩,⟨2,0x92030953f4d85bea,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0x72d891c60d725098,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x1b5c0a3356468af0,0x1001010121000,[.raw 2 0x1f7777f 15 0x1350205381e361e32012916213c0b]⟩,⟨2,0x771f899014cda408,0x110101010021,[.raw 2 0x35dddfd 6 0x13802013102]⟩,⟨2,0x3cad7f60be675d68,0x110101011021,[.raw 2 0x35ddd7d 10 0x1380133013006013202]⟩,⟨2,0x3acbbb2d7a8d6da8,0x110101011201,[.raw 2 0x35ddd7d 10 0x1360133013006013202]⟩,⟨2,0x3dfc3aa648f9e078,0x1000120111100,[.raw 2 0x1fdf55f 14 0x1370135012f012e012b0a012c02]⟩,⟨2,0x5f10ffb0ffd86170,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x27e1c8adbd9cdda6,0x1001121110000,[.raw 2 0x1f5d5ff 29 0xb360c3506340d320c30062f0b2e022d082516240220021d1719013302]⟩,⟨2,0x528b4e60a95056d0,0x10120101100,[.raw 2 0x3ddf75f 19 0x12f0205340f2e0a2b02120210020e040d140f]⟩,⟨2,0xf5d297d6493f3a8,0x120111100,[.raw 2 0x3fdf55f 14 0x12f012e012b0601370135012c06]⟩,⟨2,0x1ca7b04417247890,0x1001010120100,[.raw 2 0x1f777df 14 0x136013501320601380133013006]⟩,⟨2,0x9fbbcb31d8cd1f0,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x370fd757dd1ccc90,0x110010020111,[.raw 2 0x35f7fd5 14 0x13801360135013301320a013002]⟩,⟨2,0x3014fd91789f5be0,0x110101020111,[.raw 2 0x35ddfd5 15 0x5381e361e32012916213c0b013502]⟩,⟨2,0x8cdcc6422d899110,0x111021000011,[.raw 2 0x357dff5 14 0x12c0201370135012f012e012b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7320.length) := [(0x1bb953d70265f4c10,0,32),(0x2caa211dd9cba8e20,12,22),(0x29a77a2d2a7e18cb0,12,26),(0x2704f3873cf8c0b8,13,48),(0xd88fa3d3e594b78e,13,51),(0x183fca9dbea65e090,13,55),(0x925948e86c73d866,15,51),(0x1066797b0c62647b0,15,55),(0x591c78e72347894a,16,51),(0xae7727a2dc3bcf0,17,35),(0xe2bd5e2d700346b0,17,36),(0x6587d26054c9a580,18,35),(0x2dbfe4ab8c07e018,18,45),(0xdf2da8de8ce7efe8,18,50),(0x10aa63ad2016d500,18,53),(0xf9ad349a6a3071c8,18,54),(0xb991e31aca7a3c8,20,53),(0x13dd03890416d4ed0,21,47),(0x3327d495d4da43250,21,52),(0x863493d50bea8d0,22,32),(0x8cd71411619733cc0,22,35),(0x6cff90d473edae4b0,22,36),(0x24510cbe342754d8,22,45),(0x26abba699bfdc3638,22,55),(0x6fe9865cf771fb90,23,53),(0x8d25316364caf5430,24,35),(0x9a845596c55299340,24,36),(0x2d490f58f65e50d10,24,47),(0x806a9dd7e2ec59d0,25,54),(0x32655ebe5c1952100,26,53),(0x8ba0ff79d77b1858,27,47),(0x9fc1274221a46ea0,29,29),(0x392d14c984944c8d0,29,36),(0x11c2bbecfa1d3798,29,40),(0x1a7edc9a408b454d0,29,46),(0xe2c16819e30cf350,29,47),(0xe6a0be4e1ee630e0,29,48),(0x9a8509267636c700,29,52),(0xdb9f57902b37f490,29,53),(0x69b738359c025172,31,51),(0x1c00960f8753a6da0,31,53),(0xdb151148015cd7a8,32,47),(0x1611080440b6ee618,32,48),(0x183304e74f14717b0,32,52),(0x3d4092df153a6f6c8,32,55),(0x73234228b85ec5360,33,36),(0x3b04f9c818ae48ee,33,51),(0xbd5625033be8a720,33,52),(0xd3372545f6803880,33,53),(0x76725bdf1816ee668,35,43),(0x5aa9783734cb3aaa8,35,54),(0x8173bca4795d91cd0,36,54),(0x4d0fc8371554d4ec,38,48),(0x1c5a9f9e49917a8,39,50),(0xb4482088a700730,39,54),(0x172a3a728aba45dc,40,46),(0x82b5fcffef0efd1,40,51),(0x5cdd0eecc405caa4,40,53),(0xc5742937ff90eb0,40,54),(0x2223093fb190ab04,42,50),(0x2041c76afe63c6a0c,43,43),(0x128b0f7e04886667c,43,50),(0x4a6cfc3745358434,45,55),(0x35c5eea0fa9ad0eec,47,47),(0x14ba7b578350005e4,47,50),(0x15803906a88775828,48,52),(0x5307e62657be1234,48,54),(0x1e331a3bca749dae0,50,50),(0x4c2e965de69287144,51,51),(0x2fb1a1f36d199565d,51,55),(0x397c8ba2b9f0a4040,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 89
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
theorem conclusion : AffineWireTree.Solves t7320 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7320

namespace W113Vega13.C00.N7324
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7324
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7324.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x420cb028487f1d34cce,0x1001010200110,[.raw 2 0x1f77fd7 19 0x132020538053314240a230220061c0219140f]⟩,⟨2,0x2c3aaca5c572da20be0,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380132012c06]⟩,⟨2,0x9675cbb47c5aa07250,0x112010000111,[.raw 2 0x35f7fd5 14 0x13801370134013301320a013002]⟩,⟨2,0x67b0a2a1eab5b848c2,0x1000120111100,[.raw 2 0x1fdf55f 14 0x1380132012f012e012b0a012c02]⟩,⟨2,0x792fa20ddff1384ee6,0x110010001112,[.raw 2 0x35f7f57 10 0x1330201350130012d06]⟩,⟨2,0x1ce4c21f4a37c8056fa,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1380132012c06012b02]⟩,⟨2,0x39790600f46191bc0a,0x112101011001,[.raw 2 0x35ddd7d 14 0x13801370134013301300a013202]⟩,⟨2,0x9f888de3c28a055fde,0x110101211001,[.raw 2 0x35ddd7d 19 0x538053314240a230220061c0219140f013202]⟩,⟨2,0x6fe284186c47bf2f00,0x1002101111000,[.raw 2 0x1fdd57f 14 0x13002013801370134013301320a]⟩,⟨2,0x961ea055c28109cc50,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0x211c72a4796b3598d1a,0x10120101100,[.raw 2 0x3ddf75f 19 0x12f0205340f2e0a2b02120210020e040d140f]⟩,⟨2,0xd16480f80cb212bd0a,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013502]⟩,⟨2,0x140da8437791dc82004,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201350133013006]⟩,⟨2,0x1b08e4f5fa0fda22962,0x112101010001,[.raw 2 0x35dddfd 10 0x1380137013406013102]⟩,⟨2,0x7b03bd7b0eaa306028,0x10110201100,[.raw 2 0x3dd7f5f 25 0x12f020f3805341432052e052b1e230221041d021302121415]⟩,⟨2,0x12a94d83a587aaf4900,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13601350130012d012c0a012b02]⟩,⟨2,0xa0b3f2f7ebea4b7250,0x1001201111000,[.raw 2 0x1f7d57f 16 0x130020138013701340133013202240c]⟩,⟨2,0x1dedfee640b262259e6,0x110101001112,[.raw 2 0x35ddf57 10 0x1350133013006012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7324.length) := [(0x190b0b32e08d46db44,13,22),(0x1540502e7c0aa97c25a,13,51),(0x320b96bc608edf8e9c2,13,56),(0x3cc714742f5f805748c,14,29),(0xdafa495a7028c40a740,14,36),(0xc6ec1f74a83ec01548e,14,51),(0xcecfd80ca36e3c1fc8,14,53),(0x37b169d6adc9f32d80e,14,54),(0x24ce2c47613e20ad978,15,56),(0x761cdf33c0212f9cc0,16,46),(0x33b9b3a8595ca750c3e,16,51),(0x54bffe053ca511465e,18,51),(0xaac09e10dda87182fc,19,46),(0xc8497a86013f0f02d2,21,56),(0x20627dc6dcdaf0ed8e,22,38),(0x154f87993c6c0e288de,22,43),(0x6295f2f71af1cac3c26,22,46),(0x1720296f6b92b4a0be,22,51),(0xd8e64e2842599a0d22,22,52),(0xd28f0152897f65c430,23,52),(0x18050e5d907030308e8,24,29),(0x9f64ec0314beea65c14,24,34),(0x4dced0117e649093a8c,24,36),(0x5529abbbd5aa21843e6,24,48),(0x42201f7fe81a9f6920a,24,52),(0x11093a649ca69eff3954,24,54),(0x5c4e97c9abf5fc0012c,24,56),(0x609cc1f5ce979e251c,25,56),(0x1a1538afbebd2be89d6,26,56),(0x2c1db7d9f9db7885d6c,27,56),(0x16580e0c9f16edc3dd0,28,52),(0xf253edf89c847704cc,29,32),(0xa2dcbe2c56b52e81958,29,46),(0x3c32bb6f7a8842fa0a8,29,47),(0x15b2b455f13c9299e02,29,48),(0x1b8d43f95ce18c8f272,29,55),(0x20491f7cc8e3bcedcd8,31,56),(0x5198329e89ea1e2d198,32,45),(0x18938f95c46b6c38230,32,47),(0x4720380836baf3f5f82,32,53),(0x295a530a73cb4f40ba4,32,55),(0x4bea4257e0f0399cf74,33,36),(0x3a84c753c258eb90de0,33,54),(0x25b4d71e6a30ac8a49e2,35,45),(0x332d4dce43f70580176,35,51),(0x208ae09a64791a720ea2,36,55),(0xd45b29575a7837f81,38,45),(0xdbee87e16f8558c964,38,48),(0xe96dcce6df7303658b,38,52),(0xaef89ffe383fde9406,38,53),(0x2cde8957061348bfc7,38,56),(0x2bfc20190ea8de0982,39,46),(0x638759ff1f6db8336c,39,55),(0x4fb1050e0323dacf43,40,45),(0x4f10382c22a4557af0,40,51),(0x5d26bda00eb838fb71,40,52),(0xafcca89f4bfbf482c6,40,55),(0xedece894088d3ba4fd,40,56),(0x14b7900d9f5696a415,42,46),(0x1653c7f10ccd90318895,43,43),(0x79405360083bcebbc09,45,45),(0x1836d009c953ef61568b,46,50),(0xd445da3cf2fe8268aba,46,52),(0x13627efc511265d46aa7,47,47),(0x8985ddf954e5f27e2de,47,52),(0x5893d781034c7e968b7,47,53),(0x288c08013c4c81b01a4,47,55),(0x53d73d9f5464fac4c32,47,56),(0x220ae043a90079baad6,48,52),(0x14cba32243fb03f7581d,50,50),(0x90dc4680604e54866f0,51,54),(0x99e094b2ab64fd5d88e,52,55),(0x55ecfdc92e222fa0ec7,53,53),(0x6fdc8f2b16e133acc6,53,55)]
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
theorem conclusion : AffineWireTree.Solves t7324 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7324

namespace W113Vega13.C00.N7327
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7327
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7327.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1d34e8feb39ea4a958,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb9a3218061d564b0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x8bb6b774cf0e408ca,0x1010210101100,[.raw 2 0x1df775f 23 0x12f020c04053a05340532052e052b0221061d02120f11]⟩,⟨2,0x69f4bd0ffdf8573c4,0x10210101100,[.raw 2 0x3df775f 23 0x12f02053a05340532052e052b0221061d02121e0c0f13]⟩,⟨2,0x145fcc733dd2b2ed50,0x1010010101120,[.raw 2 0x1df775f 21 0x13602053a05340532052e052b0221061d02120f11]⟩,⟨2,0x8d4c98dac047b9622,0x1000120101100,[.raw 2 0x1fdf75f 24 0x13a0219387d33192e012804260a20321d28190a0d019613]⟩,⟨2,0x4eefc77f6cfd83730,0x1002101111000,[.raw 2 0x1fdd57f 12 0x13002013701340133020c08]⟩,⟨2,0x3c5f812968a535aa8,0x1010010201110,[.raw 2 0x1df7f57 27 0x13602053a1e381e351e343c2d192b012a1820181d0a1718127317]⟩,⟨2,0x6125ceb453abccec6,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13601350130012d012c0a012b02]⟩,⟨2,0x2d2c87ae2782f3dfc,0x110010001112,[.raw 2 0x35f7f57 10 0x1330201350130012d06]⟩,⟨2,0xa6941514257eab920,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x2a488d9d57a15fd5c,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013502]⟩,⟨2,0x24dce1fe29c11ffbe,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13a02053805331e230620081d021c021904160413040d1e15]⟩,⟨2,0x113bed20cbbee3b5ae,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201350133013006]⟩,⟨2,0xcdf2bddca43e2eeb2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1f73427857215364,0x1010010200111,[.raw 2 0x1df7fd5 35 0x1360135012d06193864343233193101af307d2b03280127012632231420281d01e119]⟩,⟨2,0xbafd09f22bf37a02,0x1001010210001,[.raw 2 0x1f77dfd 31 0x12d020a38503637351e341e301e2b012704210a20041e0a1d061c08125a1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7327.length) := [(0xeaf8d75dceb3f373c,12,33),(0xa717b0452a7faf75ea,12,43),(0x39dd677e064e4f02d0,12,56),(0x2e88ff2b9da7f5254,14,33),(0x480802a7eb07ad6e6,14,51),(0x333399bd923f4eae5a,14,52),(0x140d36f3093bb59728,14,53),(0x22ece599e6c4a8fce8,14,57),(0xe844661666479deca,17,53),(0x1aab8527689d32233c,17,58),(0x413a9107fb144ee1c4,18,43),(0x1e7b20d3903f134392,18,45),(0xb49a71908326f500,18,46),(0x50d5bee4295096ce2,18,57),(0x1ee2e263c77a1e3c08,18,58),(0x3768aeacd791b3d58,19,43),(0x16a48beb98f5e7c2d0,19,56),(0x11bfaf584bec25051a,19,58),(0xfbe10d5b670d4e47a,21,48),(0x5eeaef9fcd7f4d6ea,21,52),(0x1336a1957e361508c6,21,58),(0xc54869257208940e0,22,32),(0x6e4bc347457f52d6c,22,33),(0x4164df5851be6296f0,22,43),(0x2a58e2b636fe31ff82,22,45),(0x7f166f199f7b01260e,22,46),(0xf461ee6077e3e8124,22,51),(0x98c9e78ae55c99022,23,48),(0x5944cd32efc48e3cc4,24,35),(0x21a50e091a10d48908,24,53),(0x1410addf1d8cf20ec6,24,54),(0x392346929856c11c8,25,35),(0x43cc42cfed8666c24a,26,54),(0x25608a4b6c166e8e8e,26,58),(0x1396856b73a24d3946,28,45),(0x148434fbdc952e599c,29,32),(0x1c0749562c21588bac,29,33),(0x2292675210f9ac59cc,29,45),(0x4529691ed1403822fc,29,46),(0x161150e43e7aada858,29,55),(0x1b6d5554c373e1e9f2,29,57),(0x1d49d4b1467dc1b7a8,31,57),(0x669508eb4ee9e7c00c,32,35),(0x17a89f8a7eb3944fe6,32,47),(0x216449750933288194,32,48),(0x2d9687673f9343a140,32,51),(0x233fb31677a3e715ca,32,52),(0x1d8628e0b17fc31ac6,32,54),(0xe8c94ee36a4206e2,33,39),(0xac29d6925da0dcc0,33,40),(0x1dbb37dea06feb13f2,33,53),(0x2d96efc6654848922,33,57),(0x243302d28b0b426446,34,45),(0x279076c9cfc537b8,35,40),(0x7d0631ca5e528d376,38,48),(0x720d3d2c3e00dd091,39,57),(0x53c68424c0b1059ee,40,46),(0x2e19bd23d34a4672b,40,51),(0x625efb1c30419470b,40,57),(0x3e02336d7fe19d2eb,41,58),(0x297897acff2ca2bbd,42,56),(0x26569103fe8907a91,42,57),(0xcaad338e56dabf525,43,43),(0x416d4c01aedeb1d9ae,43,55),(0x324b226af475a5d2f4,45,52),(0x4ad0c4324a76f94458,45,54),(0xc75e6fa400895622d2,47,47),(0x6173131d8b2de5273,47,54),(0x15fcb340bbca7ba8b8,48,56),(0x76a79a02e4f3fe0d65,51,54),(0x4edb10cfbfa37c85d1,52,55),(0xe8a72d1bd2e76854,54,54),(0x507f54c51d7160635,54,56),(0x113edd49e3df354d11,55,56),(0x45100c7c24f0b9fa12,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t7327 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7327

namespace W113Vega13.C00.N7328
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7328.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xe332cbb70b5a79cf3d2894,0x1001010101120,[.raw 2 0x1f7775f 8 0x13102013a022404]⟩,⟨2,0x83928416a67444997f194e,0x1001010100120,[.raw 2 0x1f777df 10 0x13202013a0224020306]⟩,⟨2,0x7265fe8d0d63b7f601dfaa,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013601350130012d012c0a]⟩,⟨2,0xdac123dae86d264cc5e788,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x2a00fca17e9d47c596dfac,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x15483ff035e18192754de3e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x187e81eebf58f9885ecc28,0x1002101111000,[.raw 2 0x1fdd57f 12 0x13002013701340133020c08]⟩,⟨2,0x78eee0259867aac7ab76b8,0x1001201111000,[.raw 2 0x1f7d57f 14 0x130020137013401330224020c0a]⟩,⟨2,0x16424cdbbde42e08e12d78,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0x1f0730052ed1c17c3bf3f6,0x11011200011,[.raw 2 0x3d75ff5 20 0x13a0136013501340130012f012d0e012b020c04]⟩,⟨2,0x56ba92665feb8b0379c71a,0x110101011021,[.raw 2 0x35ddd7d 10 0x13a0224020306013202]⟩,⟨2,0x4046c12f8207f7c6bf2410,0x110121100,[.raw 2 0x3fd775f 12 0x12f012e012b06013a020c04]⟩,⟨2,0x4525b120cb82bb0e4c3e80,0x20110101100,[.raw 2 0x3fd775f 8 0x12f02013a020c04]⟩,⟨2,0x4703d9299c063d9ff5a426,0x10120101100,[.raw 2 0x3ddf75f 19 0x12f0205340f2e0a2b02120210020e040d140f]⟩,⟨2,0x1cdb1346d661be1867644,0x1000110121100,[.raw 2 0x1fd775f 12 0x12f012e012b020c08013a02]⟩,⟨2,0x31eed61f65bbc69cf441de,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013502]⟩,⟨2,0xc269b90ddbc0a66265bd54,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x5566499efa688808bdf626,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201350133013006]⟩,⟨2,0xacb3592e9faa8ca64b77ac,0x1010210101100,[.raw 2 0x1df775f 27 0x12f020c04053905350a34053205300a2e0f2b0a24081d02121915]⟩,⟨2,0x9f6419222a373571da842,0x121001010011,[.raw 2 0x377ddf5 8 0x13a02012f020c04]⟩,⟨2,0x85271328520c375472c636,0x1001010210001,[.raw 2 0x1f77dfd 31 0x12d020a38503637351e341e301e2b012704210a20041e0a1d061c08125a1b]⟩,⟨2,0x1d8b892785b042474796d8,0x1010010201110,[.raw 2 0x1df7f57 29 0x136021e3805371e3523343c2d192b012a0a241820161d0a171a127819]⟩,⟨2,0x2644c8e51931a10fff5fd8,0x1101021010011,[.raw 2 0x177ddf5 19 0x5340f2e0a2b02120210020e040d140f012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7328.length) := [(0xc4fc4f0d8207211dbbfa18,13,53),(0xbbc17161258139165f7f9e,14,51),(0x366850bc4a7c33e9914490,14,53),(0x260fa11b6bec3594c981fbe,14,54),(0x13393712261649fdbde2aa0,15,51),(0x144280c314e6540b41c44ba,15,53),(0xc9c55a85a80ecfcd9a2f36,15,54),(0x29a45dda62cecc5a478dc2a,16,57),(0x1829bea883d067e9e6b2ea,17,43),(0x46ebe363b8197bbb9a68c0,17,56),(0x640aa5fb1a3421442943d4,18,24),(0x18b0d06b5442771ef1bf4d2,18,43),(0x26e07ed04ba3ee7270bf362,18,45),(0x22d86dfc4d2a3185eb707ae,18,50),(0x318c72e69ed5aba7bc9a63c,21,36),(0x1f22768e8069b1804f52c40,21,52),(0x32310d5b1e7dacbf34cbd4c,21,56),(0x8aec12b4b1aae33946ce24,22,43),(0x34211271790e8a79ff6252,22,45),(0x24ef581da22b7120347c264,22,46),(0x2b2877b229dc7cbc69dfcc,22,51),(0x28e7e610408c4d3c825e3a,22,52),(0x2dfc1ee2b46ca5c62d9d248,24,35),(0x603f40b84489a4cbcf6044,24,36),(0x1bd8fef417ca24c65e933ba,24,53),(0x2f7a82ef2abf752f06b9e3c,24,54),(0x1999f977c43bc8bf141bd26,25,45),(0x19c30f1e53e2c3f791bed56,25,47),(0x20679d40ce6225576431caa,25,57),(0x1a928b3083033c6953735a4,26,36),(0xca9d8f37426ba414bab6c6,26,51),(0x2e40eb54b847833558d13d4,26,54),(0x63b2e8d5e076ec3cae5010,27,53),(0xce2f4a98370df4936b84c4,29,29),(0x475fa5e103ac6f4015da78,29,32),(0x37c5df6daf9eedb20000d14,29,46),(0xb8a42c686879dc1e336ac,29,48),(0x5ddd8fb7c69456a3234a42,29,53),(0x1b0d0fe5ddecf674983af2,31,54),(0xa55ed9cfe30eb8ec897a2a,31,57),(0x2e023f09821e71882af54,32,39),(0xc2e67b8a924e9dd75f392,32,52),(0x1069453647b3f7ac1da78bc,33,36),(0x1dc85c887114874a9c2d334,33,51),(0x66efdae0fa3ebda7652060,33,52),(0x19394a4b935d8abd18ae20c,33,53),(0x2d4784a6a5d706c03f5046,35,38),(0x216838c47498505d892e66,36,38),(0x21db397c583ecdedfa02a8,36,55),(0xd2fc065456f39f9723b35a,38,48),(0xc26be0b7bcef80f598041,38,52),(0x27c0e86ab0684b6fe1d933,38,53),(0x2dc1f7a218a100b6a9714b,40,45),(0x421b6f242437bc722a36d3,40,46),(0xc24a9cf625c01ecd7fa25,40,47),(0x8b4853618aaf52c0e21e6,40,51),(0x89a034790504e744314e74,40,57),(0xd6164c545527c1b0bcfc1,40,58),(0x2d553abb68c5dac6e9095d,41,47),(0x15cfd7ec8cb851c76a9416,41,57),(0xf7e977f6a70a872d9f275,42,43),(0xae92cd57e740496a52efc,42,45),(0xb7901ae199b029825d713,42,53),(0x52f20ec08c2c51ddd58231c,43,43),(0x1fc171bdffc9bf8021e340,43,50),(0x8d19c158f25a73073a1a37a,47,47),(0x1edb4ce5fece96479a43c70,50,50),(0x11050b3103ba631e5a8ab79,52,55),(0xead00391f10bf4d594f12a,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7328 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7328

namespace W113Vega13.C00.N7329
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7329
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7329.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,13290,0x112010000111,[.raw 2 0x35f7fd5 12 0x13701340133020c08013002]⟩,⟨2,0x29370,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13202013901330130020a02000a]⟩,⟨2,39747,0x1001101110002,[.raw 2 0x1f5d5ff 10 0x1350130012d06013302]⟩,⟨2,0x19e52,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,79411,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,264,0x11010200111,[.raw 2 0x3d77fd5 44 0x2c53802933701af3503a93301962f01af2d042a01293c1d3c1c64197816461507841b013901330130020c08]⟩,⟨2,72463,0x1011010200111,[.raw 2 0x1d77fd5 28 0x3737373641350a32412d042a121a3016160d01e61301390133013006]⟩,⟨2,43938,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,11282,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013502]⟩,⟨2,0x1bcd6,0x10120101100,[.raw 2 0x3ddf75f 19 0x12f0205340f2e0a2b02120210020e040d140f]⟩,⟨2,0x26285,0x110101000112,[.raw 2 0x35ddfd7 10 0x1350201330130012d06]⟩,⟨2,0x240f9,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,8125,0x1101021010011,[.raw 2 0x177ddf5 19 0x5340f2e0a2b02120210020e040d140f012f02]⟩,⟨2,38722,0x110101211001,[.raw 2 0x35ddd7d 14 0x13901330130020a02000a013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7329.length) := [(4318,0,0),(11068,0,1),(10704,0,2),(9246,0,3),(8792,0,4),(9049,0,5),(10719,0,6),(9134,0,7),(10384,0,8),(8899,0,9),(9119,0,10),(9405,0,11),(9999,0,12),(0x332d0,0,51),(99038,0,57),(3205,1,1),(7866,1,2),(10310,1,3),(10448,1,4),(9811,1,5),(9229,1,6),(10764,1,7),(9394,1,8),(10003,1,9),(10921,1,10),(10305,1,11),(9224,1,12),(4236,2,2),(9913,2,3),(10657,2,4),(10356,2,5),(8216,2,6),(10116,2,7),(8615,2,8),(10367,2,9),(10172,2,10),(9970,2,11),(9196,2,12),(0xb387b,2,29),(4718,3,3),(9037,3,4),(9289,3,5),(10252,3,6),(9841,3,7),(9768,3,8),(9694,3,9),(9496,3,10),(9118,3,11),(9624,3,12),(45448,3,29),(0x60490,3,36),(11908,3,40),(0x109c6d,3,45),(0x4dd04,3,46),(0x29589,3,57),(4156,4,4),(8996,4,5),(11210,4,6),(9698,4,7),(10468,4,8),(8829,4,9),(9229,4,10),(9410,4,11),(9795,4,12),(4772,5,5),(10383,5,6),(9296,5,7),(9865,5,8),(9047,5,9),(9423,5,10),(9967,5,11),(9806,5,12),(3768,6,6),(9633,6,7),(8283,6,8),(11093,6,9),(9980,6,10),(9384,6,11),(9275,6,12),(4404,7,7),(10474,7,8),(8951,7,9),(9220,7,10),(9631,7,11),(9948,7,12),(4529,8,8),(10481,8,9),(9791,8,10),(8749,8,11),(9281,8,12),(4405,9,9),(9632,9,10),(10227,9,11),(10048,9,12),(4600,10,10),(9298,10,11),(9667,10,12),(0x158b1d,10,51),(4617,11,11),(9479,11,12),(4728,12,12),(64089,12,18),(0x9853e,12,22),(17485,12,26),(0x329e1,12,35),(0xc0128,12,45),(0x3abff6,12,46),(0x22bee6,12,50),(0x287a3d,12,51),(0x12d052,12,53),(6699,13,22),(0x31ee9,13,45),(0x2531c,13,48),(0x85326,13,51),(0x613d2,14,29),(0x717b3,14,36),(0x19475,14,50),(0x2ec7f,14,54),(8235,14,56),(72577,22,24),(0x1f322,22,46),(26500,24,36),(0x313ff,24,48),(0x32797,24,52),(0xeb5fd,24,54),(0x4a8f5,24,57),(78361,29,32),(97481,29,45),(0xa2955,29,46),(0x4f18a,29,47),(0x6e5c2,29,48),(44160,29,54),(43846,29,55),(68876,32,48),(0x1fb37,33,43),(16030,33,47),(91063,33,51),(87067,33,54),(0x3ab1c,33,57),(0x4e674,35,45),(0x2a9fd,36,47),(0x1cb88d,36,51),(0x3a4b28,36,55),(3146,39,46),(6799,40,46),(29675,40,48),(0x6c037,43,53),(0x769fc,45,54),(0x4bebf,45,57),(0x5956c,46,52),(0x5ae13,46,54),(0x673e5,47,48),(0x17f8ce,47,53),(0x78f73,48,57),(17458,50,50),(0x297e2,50,52),(0x2c5ff,51,51),(0x5b632,51,53),(0x141495,51,54),(0x2b879,54,55),(0x1e942,55,57),(0x50632,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(930,![7,-40,-13,0,-13,-14,27,33,13,-6,20,-3,-2]),(104,![22,-29,-30,16,36,14,-40,3,-22,17,17,6,-1]),(1029,![3,-20,12,-10,9,8,-20,-3,24,-40,-15,16,1]),(299,![7,-8,-20,11,-5,-30,16,39,40,-9,14,-33,-2]),(1555,![17,-40,-11,11,12,5,-6,-7,15,-18,5,30,-3]),(1456,![27,-18,-29,-2,13,15,-28,27,-33,40,3,-19,-18])]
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
theorem conclusion : AffineWireTree.Solves t7329 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7329

namespace W113Vega13.C00.N7330
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7330
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7330.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1f877ce8744625aad62,0x1001010100120,[.raw 2 0x1f777df 23 0x132020a3705360530052f052d052b0421061d0a0a0f13]⟩,⟨2,0x673400d00534921048,0x1001010200110,[.raw 2 0x1f77fd7 23 0x132020a370a3605350f2d142402210620021d0a1c1e13]⟩,⟨2,0xb260ca0e4bcf6fde50,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x20e406f24e5ba9e4c06,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x35ffa6299229fcfd1a,0x101201010011,[.raw 2 0x377ddf5 29 0xa370f350a3405320a30052e052d0f2b0e1d021a04182317012f020c04]⟩,⟨2,0xa27fa8aec10c814f0,0x1010210101100,[.raw 2 0x1df775f 29 0x12f020c040a370f350a3405320a30052e052d0f2b0e1d021a04182317]⟩,⟨2,0xac39fb6a5421201fe,0x1101201010011,[.raw 2 0x177ddf5 23 0x53705350532052e052b061d02180212140c0f13012f02]⟩,⟨2,0x9a51d1aac6e769b9a4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1076f65bb65c746834c,0x110101011021,[.raw 2 0x35ddd7d 23 0xa3705360530052f052d052b0421061d0a0a0f13013202]⟩,⟨2,0x53301d71a3cbd48308,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013502]⟩,⟨2,0x103d41173f949590570,0x111021000011,[.raw 2 0x357dff5 12 0x12c02012f012e012b020c08]⟩,⟨2,0x14d30f08f672c09e74,0x101101210001,[.raw 2 0x375ddfd 32 0x6e356e345a3001a52d01822b032a16201e1d1e1c081908170811028419013602]⟩,⟨2,0x167f0e9395aa33485e,0x1011011200011,[.raw 2 0x1d75ff5 27 0xf37053605320a30142f0a2d052c14230c1d08151e0c1e17012b02]⟩,⟨2,0x67b6f497864b22ce02,0x110101211001,[.raw 2 0x35ddd7d 23 0xa370a3605350f2d142402210620021d0a1c1e13013202]⟩,⟨2,0xa6d2dda0f6bd0ae68,0x110101000112,[.raw 2 0x35ddfd7 10 0x1350201330130012d06]⟩,⟨2,0x26f2d1bfea4bfff394,0x110101001112,[.raw 2 0x35ddf57 10 0x1350133013006012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7330.length) := [(0xfbdfe24bc793d1b5f9a,2,47),(0x10e8429f342d99ca1568,10,53),(0x817d9c8cddefefb05a0,12,33),(0x5e0b71a7090b59ebd8,12,38),(0x41d64b6f8c4b6bdbf86,12,51),(0x7de908034ce04de122,12,55),(0x2fefb55b78a11346908,13,48),(0x47d45bb2524cae3e74,14,22),(0x22f2bba17910b71c918,14,29),(0x5d2345502a9b0dc9e,14,42),(0x6578f353ad473039cc,14,45),(0x19ab31c4b6c15f7c924,14,47),(0x5329ccc41db42e6c8e6,14,53),(0x7d595f1697b8ef36da8,14,55),(0x2a30256326ad7be4782,17,45),(0x1bc472a07df2dbf726c,17,48),(0x1183f5a817e477597bc,17,54),(0x1e38bd8c24947cbb908,18,32),(0xdf01e4840b9e0a51ce,18,46),(0xad0c2b6c1f82905608,18,51),(0xda6bdbeec8aadc5d8c,21,45),(0x4e12c6d7fdc7354944,22,24),(0x990951ceec7b77810,22,32),(0xc3e79c0ed344d1b00,22,38),(0x17fa63a7e7cccbe11d4,22,45),(0x1f042a99d03d90a09ee,22,46),(0x1c1b3666567b0f700bc,22,47),(0x296246e03290267fc6,22,50),(0x6fcab06e6a97e01a4,22,51),(0x1497f73fb052ff91790,22,54),(0x2e40b038dd07debfbec,22,55),(0x2e67aa9d71031710290,24,29),(0x5abe791fc71d23f48d0,24,34),(0x373a2b4e94e601a07f0,24,36),(0x69c6972c2900a638a,24,42),(0x122bcc8e6947b8198b4,24,45),(0x460f29c67ad5728595a,24,47),(0x6db8ee6879058be1672,24,48),(0xcc9958962e61071f5e,24,50),(0x560ef1061dbc0ce3eda,24,53),(0x44ef1fb021b3c47def4,24,54),(0x6fdec9c32b60b1c7970,24,55),(0x14ae16c0fe77f4f3412,26,43),(0xbefd9b953dd313df4,26,45),(0x510f76573c101a624,27,45),(0x123e79776b8ca515c14,28,45),(0x3b4d39ff66fa578215c,29,33),(0xbc9f1e7c662487942,29,40),(0x6854fa5fd8d7199322,29,46),(0x30b610782945647b2d6,29,47),(0x52d068b50a5aebcfa76,29,48),(0x27f6dd7a74dca2d9520,29,52),(0x370e2c02b89ad8625f8,29,55),(0x6b57c65d503c560334e,32,47),(0x39361a413c6f9e70ae8,32,53),(0x2baddbb1dafbcb4cb54,32,55),(0x2b635cd7d36abd5cd8,33,40),(0x2bb66b75afc66ee8c18,33,43),(0x27f61ecd2e4c58de8b4,33,55),(0x4456bbfce0b68d3b7c,38,45),(0x1df54a7d865b23d52e,42,45),(0x1eb3fbc7321369d7917,43,43),(0x389b2d101e895fe65b,43,54),(0x263bf49e769b8685f29,43,55),(0x605b112e3469077d533,45,45),(0x1a9ea845ec3efd5fcf1,45,52),(0x3f632b45fc85001582,46,47),(0x2c0aa061a6dbe385ccf,46,53),(0x2386df5718ef45d45e8,48,49),(0x25026fe902ee32f2a32,48,51),(0x2c52010684e4fd0fc34,51,54),(0x365ad6f41b32888eabc,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x27a26613c66c63d28,![22,3,17,1,29,7,-14,-19,10,-40,-11,-7,0]),(0x15fc3222ab891164c88,![1,-1,-4,4,3,-4,-1,3,1,-1,2,1,1])]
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
theorem conclusion : AffineWireTree.Solves t7330 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7330

namespace W113Vega13.C00.N7332
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7332
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7332.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xe6ebbd89ccc4a4,0x1001010200110,[.raw 2 0x1f77fd7 16 0x1320201360133013002240223020a0c]⟩,⟨2,0xbb321fa2bcea83c,0x1001010100120,[.raw 2 0x1f777df 10 0x1320201370224020a06]⟩,⟨2,0x14ae12db805bf6e,0x1002010100110,[.raw 2 0x1ff77d7 12 0x13202013601330130020a08]⟩,⟨2,0xa83e7e76e3a6538,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x37b5a9b3d8ed1fe,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x443303ce7e8ed14,0x110101211001,[.raw 2 0x35ddd7d 16 0x1360133013002240223020a0c013202]⟩,⟨2,0x321ad4051205aea,0x1002010101110,[.raw 2 0x1ff7757 8 0x131020136020a04]⟩,⟨2,0x1ed324cd22317f6,0x10210101100,[.raw 2 0x3df775f 27 0x12f020f371e360f320a2e14240421061d021404130410500c3217]⟩,⟨2,0x52e547e86f71dac,0x101021010011,[.raw 2 0x377ddf5 25 0xa340533052e052b0220021d02190218020d0f13012f020c04]⟩,⟨2,0x4fca49748185034,0x101201010011,[.raw 2 0x377ddf5 25 0x5370536053405320a240221041d021802131413012f020c04]⟩,⟨2,0x2e0068f3a3562a,0x1101201010011,[.raw 2 0x177ddf5 27 0xf371e360f320a2e14240421061d021404130410500c3217012f02]⟩,⟨2,0x394dce643253fb6,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201350133013006]⟩,⟨2,0x338f90531dbd524,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013502]⟩,⟨2,0x8fc65407fd2e2,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x1eb00f8a82bfe6c,0x112010000111,[.raw 2 0x35f7fd5 12 0x13601330132020a08013002]⟩,⟨2,0x278491b8a79252a,0x120111100,[.raw 2 0x3fdf55f 12 0x12f012e012b06012c020c04]⟩,⟨2,0x356b3ebc937e5d6,0x1002101111000,[.raw 2 0x1fdd57f 12 0x13002013601330132020a08]⟩,⟨2,0x2c97c514e212e7a,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0x872fc0eb174854,0x1001121110000,[.raw 2 0x1f5d5ff 27 0xa3605340f320f300f2f052e052d14240420060d0a0c1417013302]⟩,⟨2,0xe2ecc4e14c38b0,0x110101001112,[.raw 2 0x35ddf57 10 0x1350133013006012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7332.length) := [(0x1355c3400e3651bc,2,35),(0xafc43428639884b8,2,36),(0x68e8bdc99e9707c6,2,52),(0x1ab0887f2009dd8,10,13),(0x49d573e1f09ef06,10,40),(0x31ba6ac6b3d69a54,12,13),(0x5a4edf4094fd16c,12,15),(0x4a0de976a7754a90,12,33),(0x63230a8aeef93c24,12,51),(0xb9ca49f9088c9c,13,22),(0x8c1e2cc81ef3620,13,48),(0x1685b2a2869ba5ce,13,54),(0x46b4c2ed8c9510,14,29),(0x1444a594e38aa2e8,14,36),(0x6506c745031381e,14,45),(0x1813aed943387b0,14,53),(0x8495cd958a1002e,15,51),(0x2cfe454d36ac2e4,15,55),(0x3e2b81d200024f0,16,45),(0x93677b59270bc9c,16,55),(0xecbd817f628c4c,17,45),(0x1cc23e275fbc928,18,43),(0xb46a2306452212c,18,45),(0x1106ee2a442cca76,22,45),(0x16ff916039d51010,22,46),(0x11bfb6ca048da8e6,22,50),(0x5674a032d340c1dc,24,35),(0x6b8fd81233924bb8,24,36),(0x396c474f61048a6,24,47),(0x3351912d8f2c0088,24,48),(0x3410696b754324,24,52),(0x6b24cb233c62196,24,55),(0x21d3f67bae5ec552,25,54),(0xbd1f8b02dbf23dc,29,46),(0x1442f1d48839a616,29,47),(0x2ad636c6ffb5bbe,29,48),(0x16143424ee067482,29,54),(0xca55e199c8cdf96,29,55),(0xf933955228a4c8,30,55),(0x2334f7c9fe68c244,32,35),(0x11f1c3a3e8433ef8,32,45),(0x378353a1229e922,32,52),(0x294ea0d4165bab14,32,53),(0xca6c8d0bb411362,32,55),(0x4252735cf554a7e,33,51),(0x3eb2993fc9ae8a6,33,52),(0x788f2beac635982,33,53),(0x9c9984ef017e26a,33,55),(0x3d72379eac887af2,35,43),(0x6ea7b22e80535ada,35,45),(0x149a28fd1b3d7b0c,35,50),(0x8d9d4ef48004300,35,54),(0x3127b8b202bc172a,36,43),(0x280913b08f20a6e6,36,54),(0x1b0e90cb373f9cd,38,47),(0xc041a49c97435a,38,55),(0x426f4051b45af8,40,46),(0x82ad93dd77e8a8,40,51),(0x32c008d966a80d0,43,43),(0x2e5930417e504a9d,43,45),(0x61d7a1e6f3119f3,43,53),(0x166f6b27711214f,43,55),(0x519bc54736802034,44,46),(0x484cbfc96859700,45,51),(0x25256cef7d4ef529,47,47),(0x2c67824eb0cae99,47,48),(0x1f3962cd933d244b,48,55),(0x2e14948a629236e6,50,50),(0x16880fb227435337,50,53),(0x29868a5b0d6ab812,51,51),(0xd38afcf82086244,51,54),(0x128c6247e550e4ba,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 85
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
theorem conclusion : AffineWireTree.Solves t7332 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7332

namespace W113Vega13.C00.N7334
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7334
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7334.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2f14e,0x1001010200110,[.raw 2 0x1f77fd7 18 0x132020138013601330130012f022402230e]⟩,⟨2,0x36298,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,88407,0x1002010100110,[.raw 2 0x1ff77d7 14 0x132020138013601330130012f0a]⟩,⟨2,18289,0x1210101100,[.raw 2 0x3f7775f 12 0x1360131012f060138022404]⟩,⟨2,7406,0x1101201010011,[.raw 2 0x177ddf5 25 0xa3605340a31052e052b0a240221061d0213320c1915012f02]⟩,⟨2,68234,0x1121001010011,[.raw 2 0x177ddf5 6 0x13802012f02]⟩,⟨2,8622,0x1001101110002,[.raw 2 0x1f5d5ff 10 0x1350130012d06013302]⟩,⟨2,98643,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,12096,0x112101010001,[.raw 2 0x35dddfd 10 0x1380136012f06013102]⟩,⟨2,5774,0x112010000111,[.raw 2 0x35f7fd5 14 0x138013601330132012f0a013002]⟩,⟨2,80171,0x101201010011,[.raw 2 0x377ddf5 27 0xa3605340a31052e052b0a240221061d0213191301370133013006]⟩,⟨2,16842,0x1110201010011,[.raw 2 0x15fddf5 12 0x13802240401360131012f06]⟩,⟨2,87034,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201350133013006]⟩,⟨2,44395,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013502]⟩,⟨2,24399,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,13944,0x110101211001,[.raw 2 0x35ddd7d 18 0x138013601330130012f022402230e013202]⟩,⟨2,11050,0x101021010011,[.raw 2 0x377ddf5 27 0xa340533052e052b0220021d02190218020d0f1301370133013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7334.length) := [(2239,0,0),(3488,0,1),(4052,0,2),(4085,0,3),(4549,0,4),(4406,0,5),(4049,0,6),(4079,0,7),(4091,0,8),(3498,0,9),(4187,0,10),(4351,0,11),(4158,0,12),(0x589ba,0,32),(2684,1,1),(4140,1,2),(4155,1,3),(3339,1,4),(3472,1,5),(4409,1,6),(4143,1,7),(4231,1,8),(5370,1,9),(4053,1,10),(3703,1,11),(4198,1,12),(2050,2,2),(4205,2,3),(4122,2,4),(4121,2,5),(4126,2,6),(4106,2,7),(4048,2,8),(4279,2,9),(4058,2,10),(4120,2,11),(3947,2,12),(1999,3,3),(4046,3,4),(4066,3,5),(4102,3,6),(4151,3,7),(4145,3,8),(4034,3,9),(0x3b5c96,3,10),(4092,3,11),(4280,3,12),(0x383a9,3,13),(0x317bd,3,32),(0x1c54dc,3,45),(0x6618c,3,56),(2307,4,4),(4500,4,5),(3960,4,6),(4097,4,7),(4063,4,8),(3344,4,9),(4184,4,10),(4370,4,11),(4176,4,12),(2228,5,5),(3989,5,6),(4093,5,7),(4086,5,8),(3432,5,9),(4186,5,10),(4339,5,11),(4132,5,12),(2071,6,6),(4169,6,7),(4100,6,8),(4388,6,9),(4074,6,10),(4028,6,11),(4084,6,12),(2033,7,7),(4156,7,8),(4141,7,9),(4101,7,10),(4139,7,11),(4069,7,12),(2017,8,8),(4389,8,9),(3993,8,10),(4072,8,11),(3977,8,12),(2526,9,9),(4226,9,10),(3684,9,11),(4506,9,12),(1985,10,10),(4172,10,11),(3892,10,12),(0x8a549,10,45),(0xe8102,10,48),(2130,11,11),(4146,11,12),(1871,12,12),(0x93286,12,24),(0x8bb50,12,29),(0xf93f4,12,33),(0x6918c,12,43),(0x2397da,12,45),(0x1fd293,12,46),(0x12717d,12,51),(0x96864,12,56),(0x19ac4,13,48),(0x5ffd8,14,36),(10354,14,46),(0x24d85,22,35),(0x529a8,22,43),(0xbc653,22,46),(0x18a83d,24,35),(0x1d62d6,24,36),(0x78c13,24,48),(0x92be1,24,52),(61774,28,45),(37569,29,32),(27477,29,45),(0x3eed0,29,46),(0x1f217,29,48),(0x87eb8,29,54),(0xb52ee,32,35),(0xdb34d,32,36),(6348,32,40),(81065,32,45),(0x47cfc,32,48),(0x5155e,32,54),(0x4cf7d,33,52),(0x104765,34,45),(82519,35,43),(0xc30e5,35,47),(0x719e9,35,51),(0x27a005,35,54),(0x2c001,35,55),(390,36,47),(0x20ea08,36,51),(0x1d1e05,36,54),(25967,39,46),(39699,40,51),(40713,40,54),(33318,43,45),(0x113c8f,45,48),(0x4e323,45,56),(0xd28f1,46,52),(0x1b7426,46,54),(0x19df5,46,55),(3844,46,56),(0x99bb8,47,47),(0x6292b,47,48),(0x30701,47,53),(0xf28eb,47,54),(0x5a962,47,55),(0x658bb,48,48),(0x3a466,51,51),(30825,51,53),(0x2b803,51,55),(66439,54,54),(75897,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1139,![2,20,27,-7,1,10,-15,-19,1,-13,-40,3,2]),(497,![8,3,-15,13,15,-10,-40,-8,7,16,3,13,28]),(1285,![20,-40,-2,0,25,21,-8,-2,-4,-38,2,14,-4]),(998,![9,-5,-17,16,10,7,-4,-2,-18,29,-23,6,-40]),(1802,![11,1,-3,-40,-6,15,-20,18,-25,10,4,-12,5])]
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
theorem conclusion : AffineWireTree.Solves t7334 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7334

namespace W113Vega13.C00.N7336
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7336
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7336.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x436661dd8e59b39ac,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1320205390533052d14240a230420021d021c02120f13]⟩,⟨2,0x8a954c27769206872,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x392c2bdc99d2f27ce,0x1002010100110,[.raw 2 0x1ff77d7 12 0x13202013601330130020a08]⟩,⟨2,0x234dd5d7e1052638,0x120101100,[.raw 2 0x3fdf75f 22 0x13802012a01290128012701261421141a460d01af11]⟩,⟨2,0x42534fe162d00bcd4,0x10210101100,[.raw 2 0x3df775f 25 0x12f020a3605340a31052e052b0a240221061d0213320c1915]⟩,⟨2,0x1998fb24658d9c0a2,0x1010210101100,[.raw 2 0x1df775f 25 0x12f020c040a3605340a31052e052b0a240221061d02131913]⟩,⟨2,0x11ae5628e849aa47c,0x110101211001,[.raw 2 0x35ddd7d 23 0x5390533052d14240a230420021d021c02120f13013202]⟩,⟨2,0x11aae4c2663c40992,0x1001011200011,[.raw 2 0x1f75ff5 23 0x1390135013401320130012d022402230211012b020a04]⟩,⟨2,0x57bf3344746d33280,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x20c5c684629532b8c,0x111021010011,[.raw 2 0x357ddf5 21 0x533052c0220021d02190218020d0a0f0138020c04]⟩,⟨2,0x4982b7a0726cb5b10,0x111201010011,[.raw 2 0x357ddf5 24 0x12a01290128012701261421461d141a01af110138020c04]⟩,⟨2,0x1505f5cca85012e58,0x1012010101110,[.raw 2 0x1df7757 8 0x131020a04013602]⟩,⟨2,0x4162f1f2cb60b99aa,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013502]⟩,⟨2,0xce9926e5917fde26,0x112101011001,[.raw 2 0x35ddd7d 12 0x13601330130020a08013202]⟩,⟨2,0x93a68d56062d141e,0x110010001112,[.raw 2 0x35f7f57 10 0x1330201350130012d06]⟩,⟨2,0xc36acb3ff18433b2,0x101201010011,[.raw 2 0x377ddf5 25 0xa3605340a31052e052b0a240221061d02131913012f020c04]⟩,⟨2,0x19cf16542aa4de15a,0x100101211001,[.raw 2 0x37ddd7d 16 0x13601330130022402230a0132020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7336.length) := [(0x3f8986447f39e3d040,10,56),(0x1414e08141ec192a54,12,15),(0x8e9d47f694f501ac8,12,17),(0x64dc9f6d73af380ec,12,18),(0x9ae0f37595795794c,12,26),(0x181d755f9bf476cec,12,33),(0x567283316a31fa406,13,51),(0x4b33e2e29a7cb1a7a,13,54),(0xcfc9c674a910f9982,13,57),(0x53760f0940f9e8100,14,33),(0xf7fde28f3e99f9aac,14,36),(0x274fc0c6d081c9fae,14,46),(0x1324604f5e25cee298,14,53),(0xdc7a82b942f51baa,15,51),(0x35b31ba9639d17f4e,16,51),(0x7b31fe3591db5d5e0,17,35),(0x714a7bbcad4a55186,17,43),(0x2db183d34b80b20,17,45),(0xbd07e7bde25d44d68,17,48),(0x5ca6b1a7f68f8e2bc,18,33),(0x466c9fe50e2e5900a,18,43),(0xadb65703ef5a4aba6,18,45),(0x36d22528292b0c5d8,19,33),(0x3282b7acadc14118,19,54),(0x4c72fad18b1c8b2a8,20,57),(0x1d290549f2a8986d6,21,54),(0x2a73b6f499443ac1a,22,45),(0x2152739c5bfd408a58,22,46),(0x15ca58068f0ea8baf2,22,56),(0x76b8a2757568f2c2c,24,34),(0x7ab3d0f6ee7d7c06c,24,35),(0x36bc42b922af152f00,24,36),(0xf3578fd940cac0f70,24,52),(0x3a655014338698568,24,56),(0x225e2eb0386a9b3dc,24,57),(0x23f206331316364a52,25,54),(0x27fa6ae9090e494e58,26,35),(0x2ec09fe8a9285c6ae,26,48),(0x585b7a2c90d6bb87a,26,49),(0x97c6e38ee1a4196fc,26,57),(0xabc76a665935256c,28,54),(0x8edc4f2cde576b30,29,29),(0x1e2fbf10db2e32340,29,32),(0x8fc0c6c381daba17c,29,33),(0xd5a56bbe558ac924,29,46),(0xd3c1086c510a686f4,29,48),(0xadb32302b062fec74,29,49),(0x20fecf50e1a4bc9d8,29,50),(0x16ae5f64cbbab24666,29,54),(0x3e07bedc0835d7e7e,29,57),(0x2adcd787a8a25cf574,32,35),(0x1c6b7b18a9afb89858,32,36),(0x967057eb1c2c778a,32,40),(0x5ea871b091e21c8c0,32,45),(0x1989a9d201f3c4ae,32,54),(0x21da639a2d856752d0,32,56),(0x17a13e3eeb35fad7a4,33,35),(0x466f80e1cadbbab6,33,39),(0xdf09871c83a44d792,33,51),(0x11c6210b091b2729a,33,53),(0x29b6da7905cde07f98,35,54),(0x18f66c970ae1f1a5c,38,57),(0xb13418e0baad652f,39,45),(0x36af53b71a76e90d,39,46),(0xcb9768e52b1d82a6,39,54),(0x1a4b552004f691a21,39,57),(0x1d54b9bf2bd9878ae,40,45),(0x1f48549fdf7ec0b3e,40,51),(0x38dc17419e9bf043,40,57),(0xa17d8f7b16c966fb,41,57),(0x32a4bc14c9c30944,46,50),(0x342541e992721f435,48,48),(0x312b8685cfa83b29fb,50,50),(0x4f1e352627f860df9,50,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 91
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
theorem conclusion : AffineWireTree.Solves t7336 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7336

namespace W113Vega13.C00.N7338
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7338
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7338.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x8757de1ef71db6,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13202013a0136012f022402230a]⟩,⟨2,0x1a44c1d2c4af100,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x9e1a4e963ae24a,0x1210100100,[.raw 2 0x3f777df 12 0x1360132012f06013a022404]⟩,⟨2,0xdd5d6b5a995e0e,0x1002010100110,[.raw 2 0x1ff77d7 10 0x13202013a0136012f06]⟩,⟨2,0x9f959b0e86497c,0x1111201010011,[.raw 2 0x157ddf5 27 0x53a0a3706210c1d0218041404130412020e060d280c2d17013802]⟩,⟨2,0x4b1307e2d92466,0x111201010011,[.raw 2 0x357ddf5 24 0x12a01290128012701261421461d141a01af110138020c04]⟩,⟨2,0xf32034ca6e7e1c,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d02013a0138013506]⟩,⟨2,0x2cf1db3de7a232,0x1001010111002,[.raw 2 0x1f7757f 10 0x13a0138012d06013502]⟩,⟨2,0x73f59b4fe7dbfc,0x111021010011,[.raw 2 0x357ddf5 19 0x538052c0220021d021a040d0a0d0138020c04]⟩,⟨2,0x9dff2c8519b50,0x1110201011011,[.raw 2 0x15fdd75 12 0x13a02240401360132012f06]⟩,⟨2,0x23c8095c8970a2,0x1002101111000,[.raw 2 0x1fdd57f 12 0x13002013601330132020a08]⟩,⟨2,0x3cb51e5316373e,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0x83a509f95b70b8,0x100101211001,[.raw 2 0x37ddd7d 16 0x13a01380136022402230a0132020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7338.length) := [(0x2dd9fae51fb5f5c,0,32),(0x1a9e947d5100674,2,29),(0x1ceebed5bc4048c,3,29),(0x1b6617dfc7e4d14,10,35),(0x385391096df8,10,40),(0x25cc0d27a7e9c32,10,52),(0x6c1f300d0f88d9c,10,56),(0x190c356e960fb4dc,12,12),(0x9bf96bb82806b08,12,24),(0x12c0676a0cb77d60,12,33),(0x7c9b24250abcbae,12,45),(0x2c2ce0f5d6b806e,12,46),(0x65ee63aa9888f40,12,57),(0xf7bcb17bb0aaae,13,54),(0x330420dd1f59e8,14,46),(0x9aaf38e29dd0d6,14,52),(0xbcb0a8bebe4ac2,14,53),(0x23a69b7cfff83e,14,55),(0xe483ee01937b34,14,56),(0x225ff12b5f35338,18,45),(0x140c376a073baa6,18,51),(0x44b29f8f98f9ac,22,29),(0x376f64baee35d04,22,46),(0xb7f40e6adb8894,22,50),(0x17edae5d44419ce,22,57),(0x115bf00bcc01500,24,29),(0xb7b8fdffd45a120,24,35),(0x396bed7ef3ddacc,24,36),(0x49f55a4f618bf16,24,48),(0x3d059205c9f7122,24,52),(0x4faca5e9f3c7388,24,56),(0x2ca2fb1e03a3afc,25,54),(0x1d4397e5d9c04c,29,32),(0x32c6a073e1e0062,29,48),(0x337c5d8f1cba596,29,54),(0x9b250f26c1ff66,29,58),(0xa2d19672fecd9ac,32,35),(0x7f0de27dd9c11bc,32,36),(0x9410fb2dfee94,32,40),(0x1e2f7069ce2a7e2,32,48),(0x2ec34bce3143368,32,52),(0x94946d0260382e,32,53),(0x55137c139b505a8,32,54),(0x2be1812ed0b63ae,32,56),(0x55524da293ab344,33,35),(0x1303cbf3043a258,33,51),(0xc02a470ad86fe4,33,57),(0xc357a1f52fd1312,35,45),(0x6736d0ed3bbae4,35,58),(0x7df516ae84b5e34,36,51),(0x1113d65efdd424be,36,54),(0x42a5d6ccaee9194,36,58),(0x19480f6c627ece,38,56),(0x322c98f4f5f0d7,39,46),(0x16947ca29d4503,40,45),(0x1895b1076bad58,40,51),(0x28a0bcad34b952,40,58),(0x18861b87456e718,43,57),(0x2cc1c2cf462253,43,58),(0x35664db8db58dea,45,45),(0x2f06519bb1b1354,45,48),(0x14fa888d21be0d7,45,57),(0x597532fcf9dffaf,46,52),(0x51de7fb9e99b5ac,46,53),(0x5ea9c2077770320,46,54),(0x5098d8501a02cc,46,55),(0x3b71ba2da2a384f,47,47),(0x321e9a5ec0f1e7d,48,58),(0x21f769efa16591e,50,50),(0x16e76429a3ecb6f,51,51),(0x2f5ef10b0d146c6,51,52),(0x100a255c145fcd,51,53),(0x415ee0bda5e03dd,51,54),(0x46355b24ac2da3f,52,54),(0x22a23a624b143e6,54,56),(0x1b63f96e39c95f2,55,55),(0x161790e0daa4bef,55,56),(0x19ff6f42dbeb4fa,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 82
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
theorem conclusion : AffineWireTree.Solves t7338 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7338

namespace W113Vega13.C00.N7341
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7341
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7341.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0xeaf1ba5891324e7e19e6520,0x1002010101100,[.raw 2 0x1ff775f 22 0x13c02012a01290128012701261421461d141a01af11]⟩,⟨2,0x72850f497008d460f6d128c,0x120101100,[.raw 2 0x3fdf75f 22 0x13802012a01290128012701261421141a460d01af11]⟩,⟨2,0x6bc66e78aa36d92346df3e4,0x10120101100,[.raw 2 0x3ddf75f 19 0x12f0205340f2e0a2b02120210020e040d140f]⟩,⟨2,0xf3b2c5d6bb7fbdba0b6ce74,0x1001010101200,[.raw 2 0x1f7777f 26 0x13c0255393c37022a7021181d18190a180a150e0e140d01ff15]⟩,⟨2,0xa76e31f47ba810f8458c9e8,0x2010101110,[.raw 2 0x3ff7757 10 0x13b020136020c020a06]⟩,⟨2,0x58e5ce65aa15792d959b76c,0x10210101110,[.raw 2 0x3df7757 10 0x12f0201040136020c04]⟩,⟨2,0x2b47f7fc10924cbed5bc120,0x12010101110,[.raw 2 0x3df7757 10 0x13b020a040136020c04]⟩,⟨2,0x1787247a6f76a5a6e5d1fbdc,0x1000210100100,[.raw 2 0x1ff77df 19 0x13a020c0405331931053001280a210c1d1e0d]⟩,⟨2,0xa4c78de6b5e5af7848ecbe8,0x1002010100110,[.raw 2 0x1ff77d7 12 0x13202013601330130020a08]⟩,⟨2,0x1a5e78165167af7b3ec20a00,0x1001020101100,[.raw 2 0x1f7f75f 23 0x13c023c3805330229142414210220041d02191a0d4113]⟩,⟨2,0x137ad60cde1c983184070abc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1484bf7074485fc19349aef0,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201350133013006]⟩,⟨2,0x2a554080cfd6689a3d9e314,0x100100120100,[.raw 2 0x37df7df 12 0x1390201330130012e020a08]⟩,⟨2,0xe5647c81704e001863c7010,0x100100111200,[.raw 2 0x37df57f 12 0x12b02013c0135012e020a08]⟩,⟨2,0x58a4601acfccaab2f8426c,0x110100120100,[.raw 2 0x35df7df 12 0x139020a0401330130012e06]⟩,⟨2,0x46b740fc5f2359836211420,0x110100121100,[.raw 2 0x35df75f 8 0x12b020a04012e02]⟩,⟨2,0x1156a07e7b72bdfc84ff96b0,0x1000110200100,[.raw 2 0x1fd7fdf 32 0x13a020c041e3b1e332d30018c231221141d0e1c0219061606120810100d5f19]⟩,⟨2,0xdafc637e7ef9adb3fb2f0,0x110120101100,[.raw 2 0x35df75f 22 0x4b3a19396433192f012804271e1c1e0f01c811012e02]⟩,⟨2,0x55fce537f66166e9fde5d88,0x112101010011,[.raw 2 0x35dddf5 22 0x12a01290128012701261421461d141a01af11013c02]⟩,⟨2,0x14060cf3c494b90c80bbe2c,0x111201011011,[.raw 2 0x357dd75 19 0x5331931053001280a210c1d1e0d013a020c04]⟩,⟨2,0xeb7b9bd8f4580bf554a78cc,0x101201011011,[.raw 2 0x377dd75 27 0x53605340f330a310f30052e052b0a240221061d02121417013702]⟩,⟨2,0x43ad9ac69b9f457a16a93e0,0x111001210011,[.raw 2 0x357ddf5 33 0x193b193301290284231e203e1d0a1c0a1a0a160a151413140d01cd19013c022404]⟩,⟨2,0x5f48280f74cc64a9e0f9ee8,0x110020001111,[.raw 2 0x35fff55 31 0x1330206873a06873006872e032a2529032725263c213c193c181e170def17]⟩,⟨2,0x1122e13c530a43862fdb9c8,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x3149115a855a4999d915ae0,0x112010000111,[.raw 2 0x35f7fd5 27 0x283c0f3a19395a331932192d01262a1d041b0a16100e7317013002]⟩,⟨2,0x8a9747923dbb70591ac6a4c,0x1110010001211,[.raw 2 0x15f7f75 25 0x133020c040a3c053a05390530052e02210220041d02150a13]⟩,⟨2,0x116376e182de9b8a8591164c,0x110101001112,[.raw 2 0x35ddf57 10 0x1350133013006012d02]⟩,⟨2,0x871787d3650524c34cbcc8,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x298846a3e99c39c1a5f1474,0x102101011001,[.raw 2 0x37ddd7d 12 0x13601330130060132020a04]⟩,⟨2,0x1df97123fa962e7fade6a8,0x110101210001,[.raw 2 0x35dddfd 12 0x13602240223020a08013102]⟩,⟨2,0xcc6f884cca0e3e714fded8,0x101001210001,[.raw 2 0x377ddfd 12 0x136022304012f020c020106]⟩,⟨2,0x10be98ba6e0450ce05ff54c,0x1011011000211,[.raw 2 0x1d75ff5 12 0x13c0135012e020a08012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7341.length) := [(0x51b67583c45cde8f160f9f0,3,38),(0x5cd2ecc5a6dc0554e3c054c,10,40),(0x2534cccd9a36f63596b81348,13,14),(0x1c0df4c22023a2d71560230,14,14),(0x24244e5a7e89ab90ee83e720,14,16),(0x7ef67cfb8c4dcd181301fc,14,39),(0x8753cbf180972088a6aab90,15,16),(0x21c5e1f4d9414930d32f320,15,18),(0x57a1fd9f85714407d19cba8,15,22),(0xda5f40ced48d871f9a0e7d0,15,43),(0x48239fac434fe38bad6a538,16,32),(0x34463d428eb12162dec1dad0,16,33),(0x1227dccf81c58fb7dd096e4,18,18),(0x36a29bc6c5087ba92b413a8,18,26),(0x51804ad555f832ef36eda88,18,33),(0x3795246d7ebf0ea9081645c,18,57),(0x3632c9486a4a5d41f1ab274,19,19),(0x49d18ed798c3aa3d882f2d0,19,33),(0xfb7c500e952634ec467ea64,19,57),(0x4770ea5d899591c08992926c,20,58),(0x9963f0674dfa2e88b1697e8,24,32),(0x3a1b62b112610236854b12d0,24,35),(0x65a883fec484348336fd558,25,25),(0xa062fef149630a2555d78,25,26),(0x789a57ed622e065ff65b348,25,29),(0x93369d957d7e99bca8a01bd8,26,35),(0x5df1cf8f0cca142f2753c7b8,27,35),(0x4797705f04cb7c2f027f33a8,29,29),(0x8743c3eeb0372de62eb50c0,29,39),(0x31a5d443c044d8f6ed93f9c,29,40),(0x191ce8366ec40798f9e3c878,30,33),(0x131d1c33293d528f06f40da8,31,51),(0xf2ba26d2580bf63d1fc39a8,32,33),(0x8a442bd7b753bdf0151892,33,39),(0x403bcb111ec027ae76b80a0,33,42),(0x19866fbe71d903bcda2c45bc,35,38),(0x154df78cb6c8e3543b1e641c,35,41),(0x5b8ce09ea19eeb4acd257f0,35,42),(0x1e0cb551e18b166cd103f078,36,38),(0x48b13a1b7ff517614182f90,36,42),(0x4cafa66d2281be932529100,38,48),(0x50d1cc8a21c13f3e198b892,38,56),(0xc0ea39b1d7bf975c429a,39,39),(0x45be8bf20ebe7321dd78bb0,39,46),(0x18d41721cda2c659e6313ca,39,53),(0x97b93b028350196550006f0,39,55),(0x17b089d1397063540833bc3d,39,60),(0x1b4151fb0fb1a0db909d91,40,40),(0x378b9b80c57d55cc95b48a,40,45),(0x2b5e48aee423d327446bf4,40,47),(0x1fc67f4004ad94498d8d050,40,51),(0x19fa05dd0dd5011e24f0fec,40,55),(0x467862858416e07abd86ae7,41,45),(0x6998dfca4117c9eaa6152a6,41,48),(0x1001ea405ae29d401d28e78,41,55),(0x18eb766be7b620cc8ccb2d4,41,58),(0x5c0cfb51f5f738efd8443e1,41,60),(0x9f7efd921ed2b8e16074e1a,42,46),(0x305fb18243a20ede839e790,42,53),(0x50c1f01cdd1de8625482622,42,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t7341 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7341

namespace W113Vega13.C00.N7342
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7342
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7342.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xc90071de4239fb82,0x1001010101120,[.raw 2 0x1f7775f 6 0x13102013c02]⟩,⟨2,0x1209ea526a2c2716,0x1001010100120,[.raw 2 0x1f777df 10 0x13202013c0133013006]⟩,⟨2,0xc967acccc90b863c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x29838c4a6bbb83a,0x10210101100,[.raw 2 0x3df775f 25 0x12f020a3605340a31052e052b0a240221061d0213320c1915]⟩,⟨2,0x12c264102b028fa,0x1010210101100,[.raw 2 0x1df775f 25 0x1370203040a3605340a31052e052b0a240221061d02131913]⟩,⟨2,0x41bd515fce0dbd00,0x120101100,[.raw 2 0x3fdf75f 22 0x13802012a01290128012701261421141a460d01af11]⟩,⟨2,0x142fd3ebdd7597ac,0x10120101100,[.raw 2 0x3ddf75f 19 0x12f0205340f2e0a2b02120210020e040d140f]⟩,⟨2,0x1f7201d90985d590,0x1000210101100,[.raw 2 0x1ff775f 24 0x138020c04012a01290128012701261421461d141a01af11]⟩,⟨2,0x28dc7bb5bcde3d4,0x110101011021,[.raw 2 0x35ddd7d 10 0x13c0133013006013202]⟩,⟨2,0x80bd1d438ad0efc,0x112101011001,[.raw 2 0x35ddd7d 12 0x13601330130020a08013202]⟩,⟨2,0x2099f5d451d2cc0,0x12010101110,[.raw 2 0x3df7757 10 0x13b020a040136020c04]⟩,⟨2,0x168cd67951a9fb62,0x1002010100110,[.raw 2 0x1ff77d7 12 0x13202013601330130020a08]⟩,⟨2,0x273f02c5cfc7225a,0x111021010011,[.raw 2 0x357ddf5 35 0x323b193a039033322e192d192c01280e261e2001aa1d018c19280d03f4190138020c04]⟩,⟨2,0x423c2ac1e60eeef0,0x111201010011,[.raw 2 0x357ddf5 24 0x12a01290128012701261421461d141a01af110138020c04]⟩,⟨2,0x48e9d1b1a7baa0ba,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201350133013006]⟩,⟨2,0x31698efeacb4f77e,0x1001101211000,[.raw 2 0x1f5dd7f 33 0x1300201af3c01af3a03903906a033092a102905bc23142014195a16461507cf17]⟩,⟨2,0x9c78fee4b4bfd4c,0x1002101111000,[.raw 2 0x1fdd57f 12 0x13002013601330132020a08]⟩,⟨2,0x856fc8a0f61ee0e,0x1121110000,[.raw 2 0x3f5d5ff 30 0x193b323a64381930192e012804260a20321d28190a0d0196170133020c04]⟩,⟨2,0x82a37b3636d8ca8,0x110101001112,[.raw 2 0x35ddf57 10 0x1350133013006012d02]⟩,⟨2,0x2847146cdb041dc6,0x110101010021,[.raw 2 0x35dddfd 6 0x13c02013102]⟩,⟨2,0x34e2234a9b9648cc,0x110201010011,[.raw 2 0x35fddf5 10 0x13c020138020c020906]⟩,⟨2,0x1606247a2467f7b6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1a06e120ba5b7ccc,0x111021000011,[.raw 2 0x357dff5 12 0x12c02012f012e012b020c08]⟩,⟨2,0x11414e963aab9e7c,0x100101210001,[.raw 2 0x37dddfd 12 0x13602240223060131020a04]⟩,⟨2,0xefa6f84084c4006,0x100101211001,[.raw 2 0x37ddd7d 16 0x13601330130022402230a0132020a04]⟩,⟨2,0x2bcb7a8fc7cbdf02,0x110101211001,[.raw 2 0x35ddd7d 16 0x1360133013002240223020a0c013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7342.length) := [(0x236777595125be3a,3,38),(0x18b739a703b98e2c,10,40),(0xcca864d25ac04548,12,17),(0x23cc8431cb09c7b80,12,26),(0x1ea7a500480ff0420,12,33),(0x53bae6c43cc8ed9e,12,38),(0xaa0e4258f109acfa,13,51),(0x17ca979d50757e7ca,13,54),(0x5e60cbd7ae893458,14,31),(0x120a738e7aa4cafc,14,36),(0xd2b9e014483a257c,14,46),(0x9c52477769ecf9de,14,51),(0x536d46ac46a03b20,14,52),(0x9eba04f677ffe26a,14,55),(0x10899db7c996375ec,14,60),(0xe6ef64cda3143b0e,15,51),(0x34fb5019cf834488,17,35),(0xd9ce66cdfc9240c,18,24),(0xb66f779bd8e6c36c,18,32),(0x584736fb6455c498,18,33),(0x10cc69c7b7fb87516,18,45),(0x21f793512d49c21e,18,46),(0xc7e2921c78735d9e,18,51),(0x20c5697bbc075814,20,48),(0x1c2d789db989d10,22,39),(0x28a8d3bf33e1a52c,22,48),(0x136214b3f99b1548c,22,58),(0x25da8082c43ffd9ec,24,35),(0x5cc2e097373f489b4,24,36),(0x5e96b02d61946ae,24,40),(0x124ccf07f3b804d6c,24,52),(0x15e734c2c546526e8,24,56),(0x4ada94c978783858,24,58),(0x1d4876439ecda11b8,25,54),(0x5f943b46e907ff440,26,35),(0x1299c94897e31390a,26,48),(0x217b47524264502c,29,29),(0x19e08989735224e,29,45),(0xe6f17a7e47836260,29,46),(0x12070c3f1d38753aa,29,48),(0x7dfda6f32f8040b8,29,50),(0x13b2a2772410246c6,29,54),(0xd31f363fe82203ca,29,58),(0x71ea35a9d066920a,31,46),(0xd3fb529249a67a4,32,40),(0x9fcc4ff634f0d264,32,52),(0x1a6b76d08489fd86a,32,53),(0x960a0b53b0c1fbc4,32,56),(0x24c065a9214293fb0,32,58),(0x114874b91a7d7cbea,32,60),(0x3e0fe850dbc7a0e8,33,33),(0x123c545be31705c5a,33,51),(0x6f20b853b38bbbb4,33,52),(0x9c7723d123c80358,33,60),(0x47a94518361b8c6a,35,38),(0x41824b9ccb116705,38,48),(0xd1e8730ed136692,40,46),(0x1dcbef95845ac979,40,51),(0x9090542b176ba1b3,43,43),(0x27ec91bb345ca9c8,45,45),(0x4a6b46be2f05f313,45,57),(0x8bcdf329be03c99e,50,58),(0x11bd2bc2b0d9b6b06,54,57),(0x25d5897cccf59fd3,58,59),(0xee7d2b5d92e4f273,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 88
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
theorem conclusion : AffineWireTree.Solves t7342 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7342

namespace W113Vega13.C00.N7343
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7343.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x9aed3ab347e436e,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13202053b053805330530012832243c230a21021d0a1c3715]⟩,⟨2,0xdfeb4001c055b54,0x1001010201110,[.raw 2 0x1f77f57 29 0x131025f3b5a3a05330329142401be231e210220061d241c021901b917]⟩,⟨2,0x3c15db39e2f3c2a,0x1002010100110,[.raw 2 0x1ff77d7 12 0x13202013601330130020a08]⟩,⟨2,0x21a84c4656215068,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x946ae5609c67322,0x112101010001,[.raw 2 0x35dddfd 8 0x136020a04013102]⟩,⟨2,0x7775501b97a9552,0x112101011001,[.raw 2 0x35ddd7d 12 0x13601330130020a08013202]⟩,⟨2,0x4f8cb54fcd6c198,0x1010210101100,[.raw 2 0x1df775f 27 0x13701330130060a3605340a31052e052b0a240221061d02131913]⟩,⟨2,0x82949345c933a72,0x1000210101100,[.raw 2 0x1ff775f 24 0x138020c04012a01290128012701261421461d141a01af11]⟩,⟨2,0x54ad04fe7b947fc,0x101201010011,[.raw 2 0x377ddf5 27 0xa3605340a31052e052b0a240221061d0213191301370133013006]⟩,⟨2,0x41b2140b5e8a770,0x1000120110100,[.raw 2 0x1fdf5df 14 0x137012e012b0601330130012c06]⟩,⟨2,0xd15c807379c69a8,0x111021010011,[.raw 2 0x357ddf5 21 0x533052c0220021d02190218020d0a0f0138020c04]⟩,⟨2,0x869a98ec968edcc,0x111201010011,[.raw 2 0x357ddf5 24 0x12a01290128012701261421461d141a01af110138020c04]⟩,⟨2,0x83f4d50bf71959a,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201350133013006]⟩,⟨2,0x430bfa47520caac,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013502]⟩,⟨2,0x66d765b87e8a87e,0x2001101111000,[.raw 2 0x3f5d57f 10 0x13002013b0133013206]⟩,⟨2,0x234da5bc0759b58,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x484d7950a8631d4,0x100101211001,[.raw 2 0x37ddd7d 31 0x143b19380a34143314300a2b0a2428230421061d0419061223190132020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7343.length) := [(0x81b57e411c73c4a,3,38),(0x2cb4b555afc684,10,40),(0xef963974b5715e64,10,56),(0x147de0b627a2d500,13,46),(0x3895b5fc7f530cc8,13,51),(0x52ff0c2dda272de,13,54),(0xdc5bdb0d0fabc4,14,33),(0x264c5aea0344fbaa,14,46),(0x1f77566539b29eaa,14,51),(0x25b0651cdc5d8426,14,53),(0x13aad9801d4358a2,14,58),(0xc5931ddf85f94a8,15,59),(0x7033d08f5cd5128,16,54),(0x90a2995b6de5688,17,33),(0x16ec90ff5bf64700,18,32),(0x2d55323fb01620c,18,33),(0x2dd01cad15096bf4,18,45),(0x1049d8317dd39af6,18,46),(0x1dc656e802074476,18,51),(0x1c12a2bf58a44f32,18,59),(0xca40226f4ea4a98,19,33),(0x17c03752ed3ee2ee,19,46),(0x9fe09aa839103a4,20,48),(0x8ae4e6e9875fd6c,22,29),(0x4eecf022a1be664,22,32),(0x1f6ee708f1984760,22,46),(0x60400bbdfbd4b56,22,48),(0x32ed8123842e808,22,54),(0x2779c7da445c28b2,22,58),(0x11a0b6f429f0af1a,22,59),(0x7dc752405817b4a4,24,35),(0xac952af71cf6b8fc,24,36),(0x16f04be5ae135b46,24,48),(0x4281c256ad441666,24,52),(0x3be22bbac892826e,24,56),(0xf8409876ff07a4c,24,59),(0x3fa708954828790,25,32),(0x65c41ce3aa9694a,25,48),(0x6ba1b773f6040d1a,25,54),(0x96458ba917535e80,26,35),(0x4bb17c104afa1b2,26,43),(0x3ec5d851fe9449d6,26,48),(0x169d71076b957ee,26,51),(0x7c0fa5e3d1f8bb0,29,29),(0x196cb7fd60777414,29,32),(0x6acdefee9ff3640,29,35),(0x4c0a566a3791bc72,29,48),(0x100d2b4daddb4352,29,52),(0x5bb781d1421d9fcc,29,54),(0x765308052bfc3558,32,35),(0x2a294282d6e9a9e,32,40),(0xe2dc0af554bf78,32,41),(0x2c3be57419fdda6a,32,52),(0x3d423a9f1ebe110e,32,53),(0x42935026f68b3056,32,56),(0x26bc63dac3c42b12,32,58),(0x33c19b1e034429cc,32,59),(0x1cae94c9a7a375c,33,33),(0x241ebb1ef4ee9574,33,49),(0x43250ed94b808220,33,51),(0x47b473f82318a66,33,52),(0x20bda07a7a649560,33,59),(0x219f3b8ef53fe6e,35,38),(0x94cf28df45a7eb6,38,48),(0x6dbd97f6d2efc59,38,59),(0x4e77603f4364741,39,46),(0x8546d7489a1381d,40,51),(0x362faae7845b7e9,40,59),(0x4071a2f49034b2ee,43,43),(0x2f192a625030d36d,45,45),(0xab0f55fac54a328,46,52),(0x3141f8da0fd27800,50,50),(0x2868d372becfaadb,51,54),(0x4414265a777652a,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 85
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
theorem conclusion : AffineWireTree.Solves t7343 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7343

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve7343 : AffineWireTree.Solves t7343 goal := N7343.conclusion
theorem solve7342 : AffineWireTree.Solves t7342 goal := N7342.conclusion
theorem solve7341 : AffineWireTree.Solves t7341 goal := N7341.conclusion
theorem solve7340 : AffineWireTree.Solves t7340 goal := AffineWireTree.combine t7340 l7340 goal solve7341 solve7342
theorem solve7339 : AffineWireTree.Solves t7339 goal := AffineWireTree.combine t7339 l7339 goal solve7340 solve7343
theorem solve7338 : AffineWireTree.Solves t7338 goal := N7338.conclusion
theorem solve7337 : AffineWireTree.Solves t7337 goal := AffineWireTree.combine t7337 l7337 goal solve7338 solve7339
theorem solve7336 : AffineWireTree.Solves t7336 goal := N7336.conclusion
theorem solve7335 : AffineWireTree.Solves t7335 goal := AffineWireTree.combine t7335 l7335 goal solve7336 solve7337
theorem solve7334 : AffineWireTree.Solves t7334 goal := N7334.conclusion
theorem solve7333 : AffineWireTree.Solves t7333 goal := AffineWireTree.combine t7333 l7333 goal solve7334 solve7335
theorem solve7332 : AffineWireTree.Solves t7332 goal := N7332.conclusion
theorem solve7331 : AffineWireTree.Solves t7331 goal := AffineWireTree.combine t7331 l7331 goal solve7332 solve7333
theorem solve7330 : AffineWireTree.Solves t7330 goal := N7330.conclusion
theorem solve7329 : AffineWireTree.Solves t7329 goal := N7329.conclusion
theorem solve7328 : AffineWireTree.Solves t7328 goal := N7328.conclusion
theorem solve7327 : AffineWireTree.Solves t7327 goal := N7327.conclusion
theorem solve7326 : AffineWireTree.Solves t7326 goal := AffineWireTree.combine t7326 l7326 goal solve7327 solve7328
theorem solve7325 : AffineWireTree.Solves t7325 goal := AffineWireTree.combine t7325 l7325 goal solve7326 solve7329
theorem solve7324 : AffineWireTree.Solves t7324 goal := N7324.conclusion
theorem solve7323 : AffineWireTree.Solves t7323 goal := AffineWireTree.combine t7323 l7323 goal solve7324 solve7325
theorem solve7322 : AffineWireTree.Solves t7322 goal := AffineWireTree.combine t7322 l7322 goal solve7323 solve7330
theorem solve7321 : AffineWireTree.Solves t7321 goal := AffineWireTree.combine t7321 l7321 goal solve7322 solve7331
theorem solve7320 : AffineWireTree.Solves t7320 goal := N7320.conclusion
theorem solve7319 : AffineWireTree.Solves t7319 goal := N7319.conclusion
theorem solve7318 : AffineWireTree.Solves t7318 goal := AffineWireTree.combine t7318 l7318 goal solve7319 solve7320
theorem solve7317 : AffineWireTree.Solves t7317 goal := N7317.conclusion
theorem solve7316 : AffineWireTree.Solves t7316 goal := N7316.conclusion
theorem solve7315 : AffineWireTree.Solves t7315 goal := AffineWireTree.combine t7315 l7315 goal solve7316 solve7317
theorem solve7314 : AffineWireTree.Solves t7314 goal := N7314.conclusion
theorem solve7313 : AffineWireTree.Solves t7313 goal := AffineWireTree.combine t7313 l7313 goal solve7314 solve7315
theorem solve7312 : AffineWireTree.Solves t7312 goal := AffineWireTree.combine t7312 l7312 goal solve7313 solve7318
theorem solve7311 : AffineWireTree.Solves t7311 goal := N7311.conclusion
theorem solve7310 : AffineWireTree.Solves t7310 goal := N7310.conclusion
theorem solve7309 : AffineWireTree.Solves t7309 goal := AffineWireTree.combine t7309 l7309 goal solve7310 solve7311
theorem solve7308 : AffineWireTree.Solves t7308 goal := AffineWireTree.combine t7308 l7308 goal solve7309 solve7312
theorem solve7307 : AffineWireTree.Solves t7307 goal := AffineWireTree.combine t7307 l7307 goal solve7308 solve7321
theorem solve7306 : AffineWireTree.Solves t7306 goal := N7306.conclusion
theorem solve7305 : AffineWireTree.Solves t7305 goal := N7305.conclusion
theorem solve7304 : AffineWireTree.Solves t7304 goal := N7304.conclusion
theorem solve7303 : AffineWireTree.Solves t7303 goal := AffineWireTree.combine t7303 l7303 goal solve7304 solve7305
theorem solve7302 : AffineWireTree.Solves t7302 goal := N7302.conclusion
theorem solve7301 : AffineWireTree.Solves t7301 goal := N7301.conclusion
theorem solve7300 : AffineWireTree.Solves t7300 goal := AffineWireTree.combine t7300 l7300 goal solve7301 solve7302
theorem solve7299 : AffineWireTree.Solves t7299 goal := AffineWireTree.combine t7299 l7299 goal solve7300 solve7303
theorem solve7298 : AffineWireTree.Solves t7298 goal := N7298.conclusion
theorem solve7297 : AffineWireTree.Solves t7297 goal := AffineWireTree.combine t7297 l7297 goal solve7298 solve7299
theorem solve7296 : AffineWireTree.Solves t7296 goal := N7296.conclusion
theorem solve7295 : AffineWireTree.Solves t7295 goal := AffineWireTree.combine t7295 l7295 goal solve7296 solve7297
theorem solve7294 : AffineWireTree.Solves t7294 goal := AffineWireTree.combine t7294 l7294 goal solve7295 solve7306
theorem solve7293 : AffineWireTree.Solves t7293 goal := N7293.conclusion
theorem solve7292 : AffineWireTree.Solves t7292 goal := AffineWireTree.combine t7292 l7292 goal solve7293 solve7294
theorem solve7291 : AffineWireTree.Solves t7291 goal := N7291.conclusion
theorem solve7290 : AffineWireTree.Solves t7290 goal := N7290.conclusion
theorem solve7289 : AffineWireTree.Solves t7289 goal := N7289.conclusion
theorem solve7288 : AffineWireTree.Solves t7288 goal := AffineWireTree.combine t7288 l7288 goal solve7289 solve7290
theorem solve7287 : AffineWireTree.Solves t7287 goal := AffineWireTree.combine t7287 l7287 goal solve7288 solve7291
theorem solve7286 : AffineWireTree.Solves t7286 goal := AffineWireTree.combine t7286 l7286 goal solve7287 solve7292
theorem solve7285 : AffineWireTree.Solves t7285 goal := N7285.conclusion
theorem solve7284 : AffineWireTree.Solves t7284 goal := AffineWireTree.combine t7284 l7284 goal solve7285 solve7286
theorem solve7283 : AffineWireTree.Solves t7283 goal := N7283.conclusion
theorem solve7282 : AffineWireTree.Solves t7282 goal := N7282.conclusion
theorem solve7281 : AffineWireTree.Solves t7281 goal := N7281.conclusion
theorem solve7280 : AffineWireTree.Solves t7280 goal := AffineWireTree.combine t7280 l7280 goal solve7281 solve7282
theorem solve7279 : AffineWireTree.Solves t7279 goal := N7279.conclusion
theorem solve7278 : AffineWireTree.Solves t7278 goal := AffineWireTree.combine t7278 l7278 goal solve7279 solve7280
theorem solve7277 : AffineWireTree.Solves t7277 goal := N7277.conclusion
theorem solve7276 : AffineWireTree.Solves t7276 goal := AffineWireTree.combine t7276 l7276 goal solve7277 solve7278
theorem solve7275 : AffineWireTree.Solves t7275 goal := AffineWireTree.combine t7275 l7275 goal solve7276 solve7283
theorem solve7274 : AffineWireTree.Solves t7274 goal := AffineWireTree.combine t7274 l7274 goal solve7275 solve7284
theorem solve7273 : AffineWireTree.Solves t7273 goal := N7273.conclusion
theorem solve7272 : AffineWireTree.Solves t7272 goal := AffineWireTree.combine t7272 l7272 goal solve7273 solve7274
theorem solve7271 : AffineWireTree.Solves t7271 goal := AffineWireTree.combine t7271 l7271 goal solve7272 solve7307
end W113Vega13.C00

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C00 FlatVega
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 0 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = false
      rw [pair1]
      exact decide_eq_false (not_le.mpr h1)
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
    have v0 : Valid t0 x := CanonicalCaseTable.valid 0 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 2364 := eval_mask w 2364 l0 (by decide +kernel)
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 2364 (by decide)
    have e1 : evalLinear l1 x = signedMass w 4412 := eval_mask w 4412 l1 (by decide +kernel)
    have v3089 : Valid t3089 x := by
      refine push_valid 38 t1 ⟨negLinear l1, true⟩ x v1 ?_
      change 0 < evalLinear (negLinear l1) x
      rw [evalLinear_neg, e1]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e3089 : evalLinear l3089 x = signedMass w 3406 := eval_mask w 3406 l3089 (by decide +kernel)
    have v5985 : Valid t5985 x := by
      refine push_valid 38 t3089 ⟨negLinear l3089, true⟩ x v3089 ?_
      change 0 < evalLinear (negLinear l3089) x
      rw [evalLinear_neg, e3089]
      exact neg_pos.mpr (hneg 3406 (by decide))
    have e5985 : evalLinear l5985 x = signedMass w 4819 := eval_mask w 4819 l5985 (by decide +kernel)
    have v5986 : Valid t5986 x := by
      refine push_valid 38 t5985 ⟨l5985, false⟩ x v5985 ?_
      change 0 ≤ evalLinear l5985 x
      rw [e5985]
      exact hpos 4819 (by decide)
    have e5986 : evalLinear l5986 x = signedMass w 6739 := eval_mask w 6739 l5986 (by decide +kernel)
    have v6680 : Valid t6680 x := by
      refine push_valid 38 t5986 ⟨negLinear l5986, true⟩ x v5986 ?_
      change 0 < evalLinear (negLinear l5986) x
      rw [evalLinear_neg, e5986]
      exact neg_pos.mpr (hneg 6739 (by decide))
    have e6680 : evalLinear l6680 x = signedMass w 3207 := eval_mask w 3207 l6680 (by decide +kernel)
    have v6962 : Valid t6962 x := by
      refine push_valid 38 t6680 ⟨negLinear l6680, true⟩ x v6680 ?_
      change 0 < evalLinear (negLinear l6680) x
      rw [evalLinear_neg, e6680]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e6962 : evalLinear l6962 x = signedMass w 3409 := eval_mask w 3409 l6962 (by decide +kernel)
    have v7244 : Valid t7244 x := by
      refine push_valid 38 t6962 ⟨negLinear l6962, true⟩ x v6962 ?_
      change 0 < evalLinear (negLinear l6962) x
      rw [evalLinear_neg, e6962]
      exact neg_pos.mpr (hneg 3409 (by decide))
    have e7244 : evalLinear l7244 x = signedMass w 3417 := eval_mask w 3417 l7244 (by decide +kernel)
    have v7270 : Valid t7270 x := by
      refine push_valid 38 t7244 ⟨negLinear l7244, true⟩ x v7244 ?_
      change 0 < evalLinear (negLinear l7244) x
      rw [evalLinear_neg, e7244]
      exact neg_pos.mpr (hneg 3417 (by decide))
    have e7270 : evalLinear l7270 x = signedMass w 3215 := eval_mask w 3215 l7270 (by decide +kernel)
    have v7271 : Valid t7271 x := by
      refine push_valid 38 t7270 ⟨l7270, false⟩ x v7270 ?_
      change 0 ≤ evalLinear l7270 x
      rw [e7270]
      exact hpos 3215 (by decide)
    exact solve7271 x (fun j => hw.nonneg _) (weights_mass w hw) v7271
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
