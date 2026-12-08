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
def t7344 := AffineClosure.negative t7270 l7270
def l7344 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t7345 := AffineClosure.positive t7344 l7344
def l7345 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t7346 := AffineClosure.positive t7345 l7345
def l7346 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t7347 := AffineClosure.positive t7346 l7346
def t7348 := AffineClosure.negative t7346 l7346
def l7348 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t7349 := AffineClosure.positive t7348 l7348
def l7349 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t7350 := AffineClosure.positive t7349 l7349
def l7350 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t7351 := AffineClosure.positive t7350 l7350
def t7352 := AffineClosure.negative t7350 l7350
def t7353 := AffineClosure.negative t7349 l7349
def l7353 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t7354 := AffineClosure.positive t7353 l7353
def l7354 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7355 := AffineClosure.positive t7354 l7354
def t7356 := AffineClosure.negative t7354 l7354
def l7356 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t7357 := AffineClosure.positive t7356 l7356
def t7358 := AffineClosure.negative t7356 l7356
def t7359 := AffineClosure.negative t7353 l7353
def l7359 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t7360 := AffineClosure.positive t7359 l7359
def t7361 := AffineClosure.negative t7359 l7359
def l7361 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t7362 := AffineClosure.positive t7361 l7361
def t7363 := AffineClosure.negative t7361 l7361
def t7364 := AffineClosure.negative t7348 l7348
def l7364 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t7365 := AffineClosure.positive t7364 l7364
def l7365 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t7366 := AffineClosure.positive t7365 l7365
def l7366 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7367 := AffineClosure.positive t7366 l7366
def t7368 := AffineClosure.negative t7366 l7366
def t7369 := AffineClosure.negative t7365 l7365
def l7369 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7370 := AffineClosure.positive t7369 l7369
def t7371 := AffineClosure.negative t7369 l7369
def t7372 := AffineClosure.negative t7364 l7364
def l7372 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t7373 := AffineClosure.positive t7372 l7372
def t7374 := AffineClosure.negative t7372 l7372
def t7375 := AffineClosure.negative t7345 l7345
def l7375 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t7376 := AffineClosure.positive t7375 l7375
def l7376 : Linear 13 := ![-1,1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7377 := AffineClosure.positive t7376 l7376
def l7377 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7378 := AffineClosure.positive t7377 l7377
def l7378 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t7379 := AffineClosure.positive t7378 l7378
def t7380 := AffineClosure.negative t7378 l7378
def t7381 := AffineClosure.negative t7377 l7377
def l7381 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t7382 := AffineClosure.positive t7381 l7381
def l7382 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t7383 := AffineClosure.positive t7382 l7382
def l7383 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t7384 := AffineClosure.positive t7383 l7383
def l7384 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t7385 := AffineClosure.positive t7384 l7384
def t7386 := AffineClosure.negative t7384 l7384
def t7387 := AffineClosure.negative t7383 l7383
def t7388 := AffineClosure.negative t7382 l7382
def l7388 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,1]
def t7389 := AffineClosure.positive t7388 l7388
def l7389 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,1]
def t7390 := AffineClosure.positive t7389 l7389
def l7390 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t7391 := AffineClosure.positive t7390 l7390
def t7392 := AffineClosure.negative t7390 l7390
def l7392 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t7393 := AffineClosure.positive t7392 l7392
def t7394 := AffineClosure.negative t7392 l7392
def t7395 := AffineClosure.negative t7389 l7389
def t7396 := AffineClosure.negative t7388 l7388
def l7396 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7397 := AffineClosure.positive t7396 l7396
def l7397 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t7398 := AffineClosure.positive t7397 l7397
def t7399 := AffineClosure.negative t7397 l7397
def t7400 := AffineClosure.negative t7396 l7396
def t7401 := AffineClosure.negative t7381 l7381
def t7402 := AffineClosure.negative t7376 l7376
def l7402 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t7403 := AffineClosure.positive t7402 l7402
def t7404 := AffineClosure.negative t7402 l7402
def l7404 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t7405 := AffineClosure.positive t7404 l7404
def t7406 := AffineClosure.negative t7404 l7404
def l7406 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7407 := AffineClosure.positive t7406 l7406
def t7408 := AffineClosure.negative t7406 l7406
def l7408 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t7409 := AffineClosure.positive t7408 l7408
def t7410 := AffineClosure.negative t7408 l7408
def l7410 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t7411 := AffineClosure.positive t7410 l7410
def t7412 := AffineClosure.negative t7410 l7410
def t7413 := AffineClosure.negative t7375 l7375
def l7413 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,1,-1,1]
def t7414 := AffineClosure.positive t7413 l7413
def l7414 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7415 := AffineClosure.positive t7414 l7414
def l7415 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t7416 := AffineClosure.positive t7415 l7415
def t7417 := AffineClosure.negative t7415 l7415
def l7417 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t7418 := AffineClosure.positive t7417 l7417
def t7419 := AffineClosure.negative t7417 l7417
def t7420 := AffineClosure.negative t7414 l7414
def l7420 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t7421 := AffineClosure.positive t7420 l7420
def l7421 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t7422 := AffineClosure.positive t7421 l7421
def l7422 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t7423 := AffineClosure.positive t7422 l7422
def t7424 := AffineClosure.negative t7422 l7422
def t7425 := AffineClosure.negative t7421 l7421
def t7426 := AffineClosure.negative t7420 l7420
def l7426 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t7427 := AffineClosure.positive t7426 l7426
def l7427 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t7428 := AffineClosure.positive t7427 l7427
def t7429 := AffineClosure.negative t7427 l7427
def t7430 := AffineClosure.negative t7426 l7426
def t7431 := AffineClosure.negative t7413 l7413
def l7431 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t7432 := AffineClosure.positive t7431 l7431
def l7432 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7433 := AffineClosure.positive t7432 l7432
def l7433 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t7434 := AffineClosure.positive t7433 l7433
def t7435 := AffineClosure.negative t7433 l7433
def t7436 := AffineClosure.negative t7432 l7432
def l7436 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t7437 := AffineClosure.positive t7436 l7436
def t7438 := AffineClosure.negative t7436 l7436
def t7439 := AffineClosure.negative t7431 l7431
def t7440 := AffineClosure.negative t7344 l7344
end W113Vega13.C00

namespace W113Vega13.C00.N7347
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7347
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7347.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,85578,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350131012c06]⟩,⟨2,0x57166,0x1001010200110,[.raw 2 0x1f77fd7 23 0x132020535052d052c1e24142302210220061c14031913]⟩,⟨2,0x24c19,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136020404012c02]⟩,⟨2,96928,0x1000210101100,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩,⟨2,42456,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x1b585,0x1000120110100,[.raw 2 0x1fdf5df 10 0x134022404012c020304]⟩,⟨2,35083,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1350132012b06012c020304]⟩,⟨2,61183,0x110101210001,[.raw 2 0x35dddfd 27 0xf350a330a2f052d052c0a2b0a242823041f061d0a001917013102]⟩,⟨2,59504,0x110101211001,[.raw 2 0x35ddd7d 23 0x535052d052c1e24142302210220061c14031913013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7347.length) := [(4588,0,0),(8635,0,1),(8852,0,2),(8563,0,3),(8182,0,4),(8479,0,5),(8344,0,6),(8562,0,7),(9005,0,8),(8096,0,9),(8478,0,10),(8783,0,11),(8042,0,12),(0x1d537c,0,43),(0x2a089f,0,53),(4795,1,1),(8457,1,2),(8577,1,3),(9937,1,4),(8388,1,5),(8103,1,6),(8505,1,7),(8194,1,8),(8271,1,9),(8067,1,10),(7278,1,11),(9587,1,12),(4491,2,2),(8586,2,3),(7491,2,4),(8766,2,5),(9403,2,6),(8739,2,7),(8185,2,8),(7858,2,9),(9373,2,10),(8258,2,11),(8977,2,12),(0x38714a,2,35),(0x7511d4,2,36),(0xe2185,2,44),(4290,3,3),(8556,3,4),(8567,3,5),(8560,3,6),(8565,3,7),(8562,3,8),(8555,3,9),(8591,3,10),(8581,3,11),(8558,3,12),(3053,3,18),(0x122546,3,21),(0x9d3b8,3,28),(0x6e168,3,32),(66744,3,38),(67687,3,40),(0x135fc2,3,43),(0x10c7e3,3,52),(0x1b18dd,3,53),(5231,4,4),(7797,4,5),(6808,4,6),(8969,4,7),(9164,4,8),(10318,4,9),(6876,4,10),(7727,4,11),(8457,4,12),(0x4728f0,4,54),(4340,5,5),(9140,5,6),(8354,5,7),(8652,5,8),(8647,5,9),(9040,5,10),(8957,5,11),(8178,5,12),(4995,6,6),(7751,6,7),(9285,6,8),(7958,6,9),(9344,6,10),(9205,6,11),(7571,6,12),(0x2037d7,6,53),(4655,7,7),(7966,7,8),(8276,7,9),(8399,7,10),(8544,7,11),(9430,7,12),(4291,8,8),(8214,8,9),(8753,8,10),(8448,8,11),(9052,8,12),(4694,9,9),(7922,9,10),(9025,9,11),(8522,9,12),(0x3a9af8,9,35),(0xa0323,9,36),(0x79a37,9,46),(4861,10,10),(9101,10,11),(7577,10,12),(4953,11,11),(7568,11,12),(4613,12,12),(0xc9f4e,12,54),(826,13,45),(0x29e2a,13,51),(0x4c10c,18,47),(67691,18,53),(0x2cf90,22,36),(0x24cd5,22,44),(0x1cfd1,22,46),(0x64699,24,35),(98453,29,32),(0x3782e,29,33),(0x63a0f,29,43),(0x23437,29,45),(0xd445e,29,47),(0xd8e06,29,51),(0xd8a27,29,52),(0xe7562,32,53),(0x81114,32,54),(0xc1829,33,35),(0x21ef1,33,43),(0x49358,33,44),(0xbd96e,33,54),(0x96461,35,43),(0x598959,35,52),(0x3e5ebe,36,52),(0x1a68d,43,43),(0x23c6d,43,45),(0x4cd26,43,47),(0x1c6d3f,43,48),(0x38b8d,43,53),(0x51c6b,43,54),(0x1b778,44,51),(82037,44,52),(0x344d0,44,53),(11155,45,45),(0x4033d,45,47),(0xe467a,45,48),(0x1899d4,45,53),(0x9de2d,46,48),(0x40742,46,49),(0x1ac0b,46,50),(0x454dc,47,48),(0x203466,47,54),(23780,48,48),(0x93a10,48,54),(0x647eb,49,51),(0x19ef7,50,51),(0x1e1a1a,50,54),(0x1aec59,52,54),(0x3436b,53,53),(0x2f452,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(281,![30,-20,6,0,-3,10,-26,13,-32,-25,40,9,8]),(55088,![2,-4,-2,0,-2,3,2,1,-1,-1,2,0,-4]),(994,![15,-38,-18,0,-18,26,16,13,-7,-8,23,-2,-40]),(398,![5,-33,-24,0,12,-8,-26,31,-21,35,-26,40,13]),(57,![12,-25,0,0,24,5,14,-7,-19,-34,10,0,40]),(822,![22,-7,18,0,-40,9,37,-20,11,-25,9,14,-12]),(146,![40,-13,-7,0,19,-6,-22,6,8,-31,2,-1,-4]),(243,![13,15,15,0,-33,-6,-10,40,-40,-10,23,-17,27]),(790,![1,-40,6,0,-40,18,27,-2,-5,-9,38,30,-30]),(34136,![4,-3,-1,0,2,-1,-1,2,-1,-1,-4,4,0]),(281,![1,14,-13,0,3,-1,-11,-3,0,34,-2,8,-40]),(526,![18,8,-20,0,-20,-11,10,29,-40,29,21,-11,26])]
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
theorem conclusion : AffineWireTree.Solves t7347 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7347

namespace W113Vega13.C00.N7351
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7351
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7351.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x180987135021a70422,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x24121e89482c94412,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380133012c06]⟩,⟨2,0x5ad4464dca53bdfac,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380133012b06012c02]⟩,⟨2,0x710c1d2e4823f09c6,0x2001010100110,[.raw 2 0x3f777d7 8 0x132020135020304]⟩,⟨2,0x1c373f79a6068ae04,0x1001010100120,[.raw 2 0x1f777df 10 0x1320201360224020306]⟩,⟨2,0x6a01805d7de4c2fa,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1390133012b06012c02]⟩,⟨2,0x1f60db7a8eee16e4c8,0x1001010101120,[.raw 2 0x1f7775f 8 0x131020136022404]⟩,⟨2,0x1002587e3b0e0652a,0x110101011021,[.raw 2 0x35ddd7d 10 0x1360224020306013202]⟩,⟨2,0xdafbd99bbad1964f4,0x110101211001,[.raw 2 0x35ddd7d 27 0x5370f35052f052c052b01285a245a230c21141c1e035a17013202]⟩,⟨2,0xc255b00cd1383b7f6,0x1001010121100,[.raw 2 0x1f7775f 10 0x1340203040136022404]⟩,⟨2,0x7f783902ba51b299a,0x1011011200011,[.raw 2 0x1d75ff5 14 0x1390133012c022402230a012b02]⟩,⟨2,0x4f2951891b89984,0x20110101100,[.raw 2 0x3fd775f 10 0x12f0201380136013306]⟩,⟨2,0x277391bdbb6c077e0,0x1020110101100,[.raw 2 0x1fd775f 10 0x1380133012f06013602]⟩,⟨2,0x3528b9ed74d358e32,0x21101110000,[.raw 2 0x3f5d5ff 10 0x1360133012f06013802]⟩,⟨2,0x3e7f99d6acebb5cd6,0x201101110000,[.raw 2 0x3f5d5ff 10 0x133012c012b06013802]⟩,⟨2,0xaa6227d8b50206f18,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13302013802]⟩,⟨2,0x7753db26c9df75aa0,0x1001101210000,[.raw 2 0x1f5ddff 23 0x133020a38052f0a2c052b1e231e220221061f021a1e13]⟩,⟨2,0xa8a14ab8a8caad830,0x110210001111,[.raw 2 0x35f7f55 12 0x139012c012b022408013302]⟩,⟨2,0x4320cf041058f0df6,0x2110010001111,[.raw 2 0x35f7f55 6 0x13802013302]⟩,⟨2,0xdf5721adb137dcf7a,0x1210010001111,[.raw 2 0x1df7f55 10 0x138020133012c012b06]⟩,⟨2,0x2535da4c0e7c00c120,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x102ffbcb554567df70,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1380133012c06012b02]⟩,⟨2,0x12508e21d07009cda,0x1012010001111,[.raw 2 0x1df7f55 10 0x139020133012c012b06]⟩,⟨2,0xca2788d0628638,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x3030b5a707cda43d6,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7351.length) := [(0x2b839741e110ad9ca0,3,24),(0x119ce0e700496745d4,3,38),(0x9bb4766e3d897609c,3,40),(0x10113d2abdbd3fb1ee8,3,52),(0xd60c7199329354c8c,13,53),(0x7f48c4dc1e61059630,13,55),(0x1bfb2947e4c60488c2,13,56),(0x4208f22325956a0b4c,14,35),(0x32e382507d8f84256,14,55),(0x86fd11ea875861430,16,45),(0x59998eff7f0ca21dba,16,57),(0xa67c9689c4a6a35c38,18,35),(0x98cf41335053b727a,18,51),(0xa69b7531143d19598,20,36),(0x163939349524b97064,21,36),(0x92bfb8bad87d3d18e8,22,36),(0x1303df997ac242dc5a,22,47),(0x391a6a82653de88676,22,50),(0x708a8062f6be7c5540,22,55),(0xc6f0bf199eb303cce8,24,35),(0x12a326b154896a4c9e8,24,36),(0x996686fee89644ce6,24,48),(0x57fa5e6332e0899fa,25,45),(0x75be7f363a53a1b40,25,57),(0x55b946e343717ac0e,27,51),(0x433c1dc6610ea2ff1c,29,36),(0x5b07d87cfead8dca7a,29,44),(0x718afd3596aa47da4,29,47),(0x2d483e44acade0aad6,29,53),(0xc24e2778dd47c104,29,55),(0x172aaf31e11d3d2644,31,32),(0x5c2b02fbc0ec8057a4,31,35),(0x33426aead3f00b9fac,31,47),(0x13409869333e67199a,31,51),(0x260d5d80f910562a50,32,43),(0x924da6d1ca1c826308,33,36),(0xa1e95bda37bd8df98,33,55),(0x5d66fe98d71701f4ce,34,45),(0x20b81d56bb9141d446,35,45),(0x1d36a2267f5df04dc8,35,50),(0x75a3c5f1251e3ee25c,35,57),(0x81320afd8c7c82a7c,36,42),(0x25fb2e46f05d7f24,38,55),(0x16f89ad36eec068f0,39,43),(0x9340ccfce88a78f,39,47),(0x4c64231e1feabc461,39,51),(0x3ca07c98daa52de36,39,55),(0x77cd76cf1e3b508c2,39,57),(0x22a5a4cddc14e148f,40,45),(0x6bf7f19acc9cc52c,40,47),(0x740809884f0553d6,40,53),(0x9888b217d1e41e7,40,55),(0xc09fa0992e8334868,40,57),(0x324ae88e2045e2e13,41,47),(0xbb49edcce2cd1a70,42,51),(0x2bf7abca7dfcd72116,43,43),(0x26156c1c62f9813f2e,43,49),(0x83b4812ff0171bb05c,43,50),(0x34206e496e65fa74a1,44,47),(0x2ccf335d955845abf8,45,45),(0xbdfb2f2a4fe884ddc,45,49),(0x3c136da307ca54c662,47,47),(0x4a5e7000fb2e1bc806,49,50),(0x48b21a99a3223e44ae,49,52),(0x1366c1f26bf98e4863,50,50),(0x6102d240a57202ed13,55,57),(0x14e6614d26b78a1eeee,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7351 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7351

namespace W113Vega13.C00.N7352
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7352.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x8e1de82e3dcfefd1598,0x1001010101120,[.raw 2 0x1f7775f 8 0x131020136022404]⟩,⟨2,0x23b95808e00de01ac,0x1001010100120,[.raw 2 0x1f777df 10 0x1320201360224020306]⟩,⟨2,0x33e38a238d0db5cd290,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380133012b06012c02]⟩,⟨2,0x48439da6ab52bbed10,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380133012c06]⟩,⟨2,0x17bbd4deeed736d8acc,0x110101010021,[.raw 2 0x35dddfd 8 0x136022404013102]⟩,⟨2,0x244e51410c2a758f6f6,0x110101011021,[.raw 2 0x35ddd7d 10 0x1360224020306013202]⟩,⟨2,0x15b9f744ae1fd726dec,0x110101211001,[.raw 2 0x35ddd7d 25 0x2d39053805370a35052f01280c21041c101614032d15013202]⟩,⟨2,0x702e9109745c1c46a0,0x110101020011,[.raw 2 0x35ddff5 10 0x1360224040134020304]⟩,⟨2,0x144653bc94997822e26,0x1011010201110,[.raw 2 0x1d77f57 10 0x131020a040139020004]⟩,⟨2,0x351a7d34958e8601744,0x1000120111100,[.raw 2 0x1fdf55f 19 0x13801340130012f012e012b0224020f012c02]⟩,⟨2,0x3d1550f73f1a2f18e88,0x201101110000,[.raw 2 0x3f5d5ff 10 0x133012c012b06013802]⟩,⟨2,0x24d5d62ebbae4dff948,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13302013802]⟩,⟨2,0x1f6f5d5a69efa979124,0x2110010001111,[.raw 2 0x35f7f55 6 0x13802013302]⟩,⟨2,0x87a381e4ec752575ec,0x1210010001111,[.raw 2 0x1df7f55 10 0x138020133012c012b06]⟩,⟨2,0x71545b2ac1a107ad16,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1380133012c06012b02]⟩,⟨2,0x406afd96944bbba5c0,0x111021000011,[.raw 2 0x357dff5 19 0x12c02013801340130012f012e012b0224020f]⟩,⟨2,0x1fd932db26641672aae,0x111001020011,[.raw 2 0x357dff5 19 0x13602013801340130012f012e012b0224020f]⟩,⟨2,0x81dfd5f3610f8e49f4,0x111001021011,[.raw 2 0x357df75 10 0x1360203040134022404]⟩,⟨2,0x3990ae34c8227e3cba,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7352.length) := [(0x1df19565c488be71a366,0,46),(0x4595959fadd37dc5422,0,52),(0x56453a2d2fe554111dc4,0,57),(0x424c07009d1c4c0cc5ec,3,24),(0x2e65c8b96ef069ae5e,3,40),(0xd036f9e704ed449f0fa,3,45),(0x3fc41ef1baa7a00edcee,3,52),(0xa5ab7a981c53c68c8d0,14,35),(0x6795a220420f125e27c,14,36),(0x35d31a08945bd2ab8ea,14,46),(0x1e19a6ca049d00e296,14,47),(0x33d8c701de3c95d8c90,14,48),(0xd3b1de6af00e1618d38,14,55),(0x588e09cadc81abc2118,17,36),(0x288bd77f78bdce10e4a,17,47),(0xba75482a63d6e74f136,17,50),(0x5a01a764ee816acefc6,17,51),(0x1eda5f10ebdb6f54f40,18,32),(0x1a43800c83223b99ca6c,18,35),(0x14ee9d169568e9bbf28,18,47),(0x7bc33c0198de4a14de6,18,52),(0x855b06ebe1297c1f662,18,53),(0x123ddab04b56f92e0e2,18,54),(0x9b4f0f97555f49f2d2,18,55),(0xdcad77a5b431ab7fd8,20,53),(0x84e33c686e018541b3e,22,45),(0xa6dc165461ec19fff00,22,47),(0x3632ba9bcae3bd39f82,22,48),(0x7036adff0f59a79a876,22,49),(0x90cb74e270f83e8b0aa,22,50),(0x2b5a4c878cee0354baa,22,52),(0x26b84904ba9266ab6a,22,53),(0x218bd75e4ea2e6e8ca00,24,35),(0x370eb77265f19859d788,24,36),(0xc47ed5fa668d7ba7872,24,45),(0x80adaa5eb59da3de16a,24,48),(0xbe0e444c124b4836116,24,53),(0xdfb7344baaab95000ac,24,55),(0x1f674f4a370b515ef99e,24,57),(0x5d4075de6f5d3c09ff6,27,47),(0x2b0b8cc836b29266d08,28,47),(0x3a4d3b8ab6449b45158,29,29),(0x3538d8b28541aeb4320,29,36),(0x7fea84fe39a70843f72,29,45),(0x1e8ca30093114dbed08,29,53),(0x91318cdf5791ccb78b0,29,55),(0xa3fca4df23a50e20a0c,29,57),(0x3dab1e8a1b689e50408,31,32),(0x613496490cf450f7474,31,53),(0x20bb12748a357c77fda,32,47),(0x3b61b2faf688cc50122,32,56),(0x1fafd57662016bb4dcfc,33,36),(0x2cad5e4f8361e5a3c0,33,39),(0x736f939cfa179652010,33,50),(0x11ff297d04ccc832ca34,33,53),(0x42f50d730c6b0e69ad0,33,56),(0x6037be13ea61aa9003c,33,57),(0x4061e4ee112f11f622e8,36,52),(0x3f55276cf99a9a6264,42,47),(0x442325ba4bea7e149e1,43,47),(0x40a203e7f3b12b04053,43,48),(0x145d9e260d485f396099,43,49),(0x19cf48b4d08f4b1dc31,45,56),(0x3e59687090498bfa1dd,46,53),(0x1ee425e914d7f48330e,47,47),(0x7d82064c9c137685bab,51,51),(0xc43b5ced78679fd5ed4,52,56),(0x116f6f7b471b6627a8e2,53,56),(0x1ecc60c746e6239b656e,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1d0bf1e24942760ecb4,![1,-3,2,0,1,4,-4,-2,-3,-2,-1,2,2]),(0x15dd989362f0fd2ec,![40,-2,-6,3,38,-26,-6,20,-3,-4,-26,-30,36]),(0x2e3de103245d13fa0c,![7,-3,-3,40,4,-8,4,-5,4,-9,7,10,-5])]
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
theorem conclusion : AffineWireTree.Solves t7352 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7352

namespace W113Vega13.C00.N7355
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7355
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7355.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xaa2e8fb2891112fde29206,0x1001010100120,[.raw 2 0x1f777df 10 0x1320201360224020306]⟩,⟨2,0x813f28e81678ed54403e66,0x1001010101120,[.raw 2 0x1f7775f 8 0x131020136022404]⟩,⟨2,0x257d66de68678866fd34ea,0x1001010200110,[.raw 2 0x1f77fd7 19 0x13202053a0535142414230221021f061c140f]⟩,⟨2,0x70c32703fd44450d9477ba,0x2001010100110,[.raw 2 0x3f777d7 8 0x132020135020304]⟩,⟨2,0x2aedbd3493e7fda81dcc12,0x1001010120100,[.raw 2 0x1f777df 10 0x1340201360224020306]⟩,⟨2,0xc65e4923d6c5c591888f8,0x1010120110,[.raw 2 0x3f777d7 29 0x53a0f370f360a3419320f2f0f2b0421021d021902101e170135020304]⟩,⟨2,0xdacd1cd6c45e348aa385e,0x1001020111000,[.raw 2 0x1f7f57f 27 0x13a02193714350a320f2f052c0f2b012a0621081f0410040e2d17]⟩,⟨2,0xf464a5576c3c0a2326df96,0x1001010121000,[.raw 2 0x1f7777f 33 0x13a0201af3701af3602de35643402de3201af2f01af2b0b2a042902ca2105d515]⟩,⟨2,0x241e99f10e32b2337e3d78,0x1020110101100,[.raw 2 0x1fd775f 10 0x1350131012f06013602]⟩,⟨2,0x1efd7490af346b093d844c,0x120111100,[.raw 2 0x3fdf55f 14 0x12f012e012b0601350131012c06]⟩,⟨2,0x483b524371ef1cfad2866,0x1000120111100,[.raw 2 0x1fdf55f 25 0xf3a053905350f340a31322404210220021f02181e15012c02]⟩,⟨2,0x2f330f056a2b68393d641a,0x110101011021,[.raw 2 0x35ddd7d 10 0x1360224020306013202]⟩,⟨2,0x44630ba0edadbeb266ff52,0x110121010001,[.raw 2 0x35dddfd 30 0x53a5537783505343c2f192d5a2c3c2b01263c240c1f0a0f019119013102]⟩,⟨2,0x73b335c750196a8b83b9e4,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x33a7aab55633fcabc4f8a2,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x488e50a9da94ad6ced3be,0x110120100,[.raw 2 0x3fd77df 20 0x13701350132012f012b0a013601350131020308]⟩,⟨2,0x473f88f318c23c969ca8b4,0x111021000011,[.raw 2 0x357dff5 25 0x12c020f3a053905350f340a31322404210220021f02181e15]⟩,⟨2,0x6e6d4596c93b17b920a34,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7355.length) := [(0x82ea4b5cfae1edac4b5fdc,3,31),(0x3b5672570f6b2e9a0f36648,3,33),(0x1c4d3b6856cbbb6a0ff7382,13,58),(0xb1dfa1fdf559036dc16704,14,18),(0x1ee154ed49415c4b770230,14,25),(0x67a079b90b63f70162a5370,14,35),(0x162f14ea2ffdf835b58f72,14,39),(0x78aee54e289f6aa32ba602,14,44),(0x131bee48891e953cc00e0b6,14,53),(0x13fe87e8a8ac5a8df2d185a,16,57),(0x4caec0683ff7f56e88fec5c,17,35),(0x40c2dcdc1d2d0376cf61698,17,36),(0x8af21c92c67602bdaca8cc,18,24),(0x169607e25f295995a67e22,18,43),(0x763bf5c0aaec965e2273d4,18,53),(0x15bd586bd07bc574197554,18,55),(0x528047e54f167de8b21a8,18,56),(0x1259259adacd802d3c038,19,56),(0xf572095bc408d5fee11a4,20,43),(0x1097cf36fd252e4ca470bee,20,50),(0xc4cb26c122523a814e5c52,20,53),(0x2420640458954ad40724b6,21,50),(0xaf96c3f6e4b9d90d99416c,21,57),(0x3913f386b7c15871be1d10,22,31),(0x5ff74e6b83567425dcc2e3c,22,36),(0x4d09d08b239fbda4e8dbe,22,43),(0x8c9e6c1cc15df374fa29c8,22,50),(0x11a71f83a702e852a5c2f3e,22,58),(0xfa0cb7e41f348f0a12f92c,24,35),(0x5e66bc481ee92731437c5c,25,57),(0x3d39c822669940467939a6,25,58),(0x9e9f4c519daf34e215616c,27,53),(0x3c76ecf891295fab98b7f6,28,56),(0x3ca3a9c1e86a764fc9cef8,29,29),(0x24ee7423d6ac6b7a654dfc,29,39),(0x10872429f28c0741109c8c6,29,44),(0x2680ee7b119d1712fad3368,29,53),(0x91aafefc600fb84cf238e6,29,56),(0x775bee025ba0eee8c7cfda,29,58),(0x5d87c1248d6da6134200c0,30,57),(0xa2d798f39b8c6e679589cc,31,35),(0xc920c75f104c8698af4b8,31,39),(0x62738f7f5a2a67429a73c0,32,35),(0x209f100f922873f49ed0764,32,36),(0x8e27091b73fca53d70e0d6,32,57),(0x15bf2c075c6b59d912f6fda,33,49),(0x43b426784dfcade1be1217c,33,53),(0x3ffdc34c877ab760f07e146,34,56),(0x30b3d7b13eb9ce597da9a0,35,38),(0x50e751fc9993cc59024944,35,55),(0x7f741c202648721a1b634fc,35,57),(0xbc21ac1bf2afb3fef14622,36,38),(0x10e0e0dd6ddb698377809,39,39),(0x3e2c63249f9904ca0d1c,39,43),(0x2ae942fc35595b41ae5bdb,39,47),(0x1b4462aad1dd2c8a604258,39,53),(0xc817876bd14d0284a0a0,39,55),(0x501f3ebf26737690a7bf26,39,58),(0xc866348dd15ac2acacc56,40,53),(0xa19902cce56c01ff9e3e7,40,56),(0x23f6ebe0455e6c1cf134a3,40,57),(0x522ec614afe321f57f859f,40,58),(0x23d046c8ae1a8b1e440e1a,41,57),(0xc341688fdf8b78c9163b4,42,50),(0x14975cda2ca14391107e46,42,53),(0x8bc6617070adf8a73a38f,42,56),(0x5031a4b3f38121a418d2aa,43,43),(0xa164e8a63c0144e6bf8a8,43,48),(0x12d1a965c174d9fd9d61a9b,44,44),(0x41dff744835d03e914e396,44,55),(0x17f35b0287f2bfb0ad41f9,44,56),(0x136797ce281badb3341d123,46,49),(0x265ed8bf8b9989af037c21c,47,57),(0x1b9d2c43aac14adb1d716a1,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7355 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7355

namespace W113Vega13.C00.N7357
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7357
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7357.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 36 → CachedRows.Data := ![⟨2,0x132c6e46d20722c890,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3fdd18e3f24f5a260,0x1002010101110,[.raw 2 0x1ff7757 10 0x13102013b0136013006]⟩,⟨2,0x18574a03d99bfbb25c,0x1001010101120,[.raw 2 0x1f7775f 8 0x131020136022404]⟩,⟨2,0x7a77e3a5a456d3f7a,0x2001010100110,[.raw 2 0x3f777d7 8 0x132020135020304]⟩,⟨2,0x110cf4116c9fe3fd52,0x2001010101110,[.raw 2 0x3f77757 6 0x13102013502]⟩,⟨2,0x3f5578ea2c9242866,0x1001010121100,[.raw 2 0x1f7775f 10 0x1340203040136022404]⟩,⟨2,0x2175306c2dfdbd3cb0,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d02013a020304]⟩,⟨2,0x306c072614c26334a,0x1001210101100,[.raw 2 0x1f7775f 12 0x13b01310130060136022404]⟩,⟨2,0x3bffd00664d58637c,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020136020c04]⟩,⟨2,0x596eb07b9eb35faa,0x1020110100100,[.raw 2 0x1fd77df 12 0x1350132012f060136020304]⟩,⟨2,0x1c10233ce1db1ee3fa,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013602]⟩,⟨2,0xde27aaed69b6842ce,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x2ded4273acd9ffe76,0x1001010110200,[.raw 2 0x1f775ff 8 0x13402013a020304]⟩,⟨2,0x6f0f29bb85f2ba266,0x110101211001,[.raw 2 0x35ddd7d 27 0x5370f35052f052c052b01285a245a230c21141c1e035a17013202]⟩,⟨2,0x4f60bf876ed6857fe,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x62a147e86e1d886aa,0x110101010021,[.raw 2 0x35dddfd 8 0x136022404013102]⟩,⟨2,0x2269a6cf06fb53266,0x1110101020001,[.raw 2 0x15ddffd 17 0x13502013701360231012f012b0204020d]⟩,⟨2,0x15f6b852a362db4f06,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x37baa5a4464236806,0x1110101021001,[.raw 2 0x15ddf7d 21 0x1350203040137013601340132012f012b0201020f]⟩,⟨2,0x28ab4d7e0c8adca74,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x144a22f975f9618b38,0x1101210000,[.raw 2 0x3f5ddff 14 0x13802013b0223020c020302010a]⟩,⟨2,0x7232d1d9be65dfcbc,0x1101211000,[.raw 2 0x3f5dd7f 14 0x138020304013b0223020c020108]⟩,⟨2,0x4627c41a382aa9aae,0x110101001112,[.raw 2 0x35ddf57 8 0x13a020304012d02]⟩,⟨2,0xb901c33336a139cc2,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201340224020306]⟩,⟨2,0x2fa9196de1385f6c,0x111021001011,[.raw 2 0x357df75 10 0x12c0203040134022404]⟩,⟨2,0xa9710b4dd64702c9c,0x121001010011,[.raw 2 0x377ddf5 8 0x13602012f020c04]⟩,⟨2,0xd8311292e68cde98,0x11011021011,[.raw 2 0x3d75f75 16 0x136012f012e02030801350132012b06]⟩,⟨2,0x1c20b4f58f7aeaea4,0x1001011021011,[.raw 2 0x1f75f75 16 0x12e020304013601350132012f012b0a]⟩,⟨2,0x307c71dd48c49e6c0,0x111001021011,[.raw 2 0x357df75 10 0x1360203040134022404]⟩,⟨2,0x3ac2c8c13e8058e08,0x110210001111,[.raw 2 0x35f7f55 10 0x13b0203020106013302]⟩,⟨2,0x4a6d76cb1a5a3fc54,0x1110210001111,[.raw 2 0x15f7f55 12 0x13b020c0203020108013802]⟩,⟨2,0x34a947c0987abea40,0x110100121100,[.raw 2 0x35df75f 8 0x12b020a04012e02]⟩,⟨2,0x3d22f81ae7e3ce3d0,0x2101110000,[.raw 2 0x3fdd5ff 14 0x13802013b01360131020c02030a]⟩,⟨2,0x94fa5cd0970445e4a,0x2101111000,[.raw 2 0x3fdd57f 14 0x138020304013b01360131020c08]⟩,⟨2,0xafb4233f82ef1c60,0x1201111000,[.raw 2 0x3f7d57f 12 0x138020304013b020c020106]⟩,⟨2,0x87058a2caa620d636,0x1001201111000,[.raw 2 0x1f7d57f 8 0x13002013b020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7357.length) := [(0xe1bdfdeae0b18a476,3,38),(0x1c9c1a2b73cf71468e,3,40),(0x13b0bf38db5f14f644,13,44),(0x291c0108930f8f5570,13,54),(0x3a16af56f043938a34,14,55),(0xaa2a81500a9151b6c,16,22),(0x138438b0ba50078fe2,16,45),(0x29a2c25485554ffdae,16,57),(0x7077ad4242be147606,18,52),(0x15fdc696e4fc2e749c,18,53),(0x105ff4e2ef478ab758,19,43),(0x2aaa72b63b5cc66f2,19,52),(0xfc1bb4eef1451e094,19,53),(0xa5d858feb49021ffc8,22,36),(0x1b92b148e6a01c9100,22,43),(0x301e662925f21808a8,22,45),(0x171781ec93313a7cc90,24,35),(0x15675c4c27ca524054c,24,36),(0x426b43ee714c5798d6,25,57),(0x288dafae8bcc1b6608,26,35),(0x427dd7ae80cc290f52,26,49),(0x2b6213fdcadd77ee66,29,53),(0x5f494315c9af9fc750,29,55),(0xd31d4975a296bd950,29,56),(0x11480892006bf4a3c,31,33),(0xa0701f594a524a044,31,53),(0x30a201c55504d764da,31,58),(0x2b62649b3a6be4a5ec,32,36),(0x29f0770651141976c8,32,57),(0x726111ba8ef33c94d0,33,36),(0x2a9d7b626b03bb9770,33,43),(0x368d8751715a7d8d64,33,53),(0x79c8a25a42e69e8c3a,35,45),(0x13e6f9950b375beec9c,35,59),(0x15b42c9aba80d95e0,38,49),(0x3788cd72797918f90,38,58),(0x20df87cd321cc58c4,39,47),(0x8a5686d74b6c71714,39,50),(0x129ff1bef066ae0ab,39,52),(0x658da55bed0b4c63f,39,53),(0x35582e1521a1531d1,39,55),(0xf97563310fa32853,39,56),(0x39729263a357425fe,40,47),(0x41fb4463a743893c0,41,53),(0x487f94694afce378f,42,47),(0x14fe9139c3f8562ad,42,53),(0x3ef2963ed91be262dd,43,43),(0x63e02e2736a4c578d9,43,58),(0x30d40b589372aba13f,44,54),(0x33095bf85a867c67e1,44,55),(0x7f30fb5d9fd4be4790,45,45),(0x259e3bca0c1b03679a,47,47),(0x3fe0e970504dbafaa,48,48),(0xfc00ca1589b37d856,54,55),(0x113e5c44a814c1c10e3,56,56),(0x23f173f27030a62013,58,59)]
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
theorem conclusion : AffineWireTree.Solves t7357 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7357

namespace W113Vega13.C00.N7358
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7358
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7358.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xf8bf4f,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3b44d33,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa138e6,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020306012c02]⟩,⟨2,0x481eb37,0x1000110121100,[.raw 2 0x1fd775f 10 0x1340224020306013602]⟩,⟨2,0x147c9f4,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d02013a020304]⟩,⟨2,0x4c6f264,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013a02]⟩,⟨2,0x30aa6ab,0x110101211001,[.raw 2 0x35ddd7d 27 0x5370f35052f052c052b01285a245a230c21141c1e035a17013202]⟩,⟨2,0x3e3c319,0x1101001210011,[.raw 2 0x177ddf5 12 0x13b013a012d020b08012f02]⟩,⟨2,0xb39f0dd,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020136020c04]⟩,⟨2,0xa534cbb,0x1001010100120,[.raw 2 0x1f777df 10 0x1320201360224020306]⟩,⟨2,0x29d822b,0x1001010101120,[.raw 2 0x1f7775f 8 0x131020136022404]⟩,⟨2,0x2a31a9e,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x81e115a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1e1878a,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7358.length) := [(0x41bce,0,0),(0x838b1,0,1),(0x83999,0,2),(0x83876,0,3),(0x837ac,0,4),(0x8380a,0,5),(0x83876,0,6),(0x83710,0,7),(0x83881,0,8),(0x83769,0,9),(0x837ac,0,10),(0x83925,0,11),(0x838c2,0,12),(0x41cc0,1,1),(0x8380e,1,2),(0x83767,1,3),(0x836eb,1,4),(0x836c5,1,5),(0x83867,1,6),(0x837b7,1,7),(0x83a1e,1,8),(0x83a2a,1,9),(0x83703,1,10),(0x836ce,1,11),(0x83865,1,12),(0x3a46add1,1,53),(0x41bfe,2,2),(0x838ef,2,3),(0x837d1,2,4),(0x83699,2,5),(0x837cd,2,6),(0x8374f,2,7),(0x83a44,2,8),(0x83a10,2,9),(0x836e3,2,10),(0x8381a,2,11),(0x836bf,2,12),(0x41c9a,3,3),(0x83863,3,4),(0x83836,3,5),(0x837bd,3,6),(0x8377e,3,7),(0x837d9,3,8),(0x83740,3,9),(0x8383c,3,10),(0x8397e,3,11),(0x83762,3,12),(0x56ecf329,3,22),(0x6c14ff0f,3,36),(0x11b8683e8,3,44),(0x6a0f8276,3,45),(0x1f6bfee4,3,50),(0x8be11e68,3,53),(0x469642f,3,55),(0x873d4ef4,3,59),(0x41c82,4,4),(0x838e0,4,5),(0x83812,4,6),(0x83836,4,7),(0x8373b,4,8),(0x83705,4,9),(0x83858,4,10),(0x8388d,4,11),(0x83784,4,12),(0x41c42,5,5),(0x837b0,5,6),(0x83904,5,7),(0x83773,5,8),(0x83813,5,9),(0x8389e,5,10),(0x837bf,5,11),(0x836fe,5,12),(0x41c17,6,6),(0x8382c,6,7),(0x83853,6,8),(0x83869,6,9),(0x8380e,6,10),(0x837ad,6,11),(0x83836,6,12),(0x41c8c,7,7),(0x836a1,7,8),(0x8375b,7,9),(0x83934,7,10),(0x837b1,7,11),(0x8385a,7,12),(0x41c45,8,8),(0x837c8,8,9),(0x83750,8,10),(0x838ce,8,11),(0x839ed,8,12),(0x41bab,9,9),(0x837e4,9,10),(0x83854,9,11),(0x83a65,9,12),(0x79ef68e2,9,36),(0x41c8f,10,10),(0x837d1,10,11),(0x8375e,10,12),(0x120ee9445,10,36),(0x41c7c,11,11),(0x8364d,11,12),(0x41bb7,12,12),(0x331e98d,12,53),(0x67099eb2,14,36),(0x19beafaf,14,44),(0xbc6de6,14,59),(0x244484f4,15,57),(0x13ce7e4,17,36),(0x2ae3d6f,20,57),(0x8b83fa5,21,57),(0xee4830,22,39),(0x5416624,22,57),(0x17b76832,24,35),(0xf9d5d38,24,44),(0x290338,24,58),(0x2355e2b8,24,59),(0x17132564,25,57),(0xa9b9901,26,57),(0x171175ce,29,53),(0x9ebbbae,29,57),(0x8c29a29,31,59),(0x20835d1,32,57),(0x49f5500,33,53),(0x3c1667ca,34,46),(0x2a24b48,34,48),(0x40690fd1,34,50),(0x2b63ec65,34,55),(0x6170d495,34,56),(0x190a5ff,34,57),(0x4fc97a,35,39),(0x71cb6c6d,35,50),(0x1343ff16c,36,43),(0x7628a70a,36,47),(0x24687a50,36,49),(0x4ac84aaa,36,52),(0x618eda97,36,57),(0x212ed2,39,47),(0x13d35d2,39,54),(0x5a36c4,39,55),(0xc4b094,39,56),(0x3453f6,39,58),(0x226021f,39,59),(0x456a70fd,43,47),(0x1f1807e7,43,53),(0xaeaeac,43,56),(0x2371b754,43,58),(0x7875dda2,43,59),(0x24be3fd4,44,52),(0x2f87d5e8,44,55),(0x4ac92db8,46,53),(0x174f8918,46,58),(0x2dc7435,46,59),(0xe49026f,47,57),(0x14f858f1,48,58),(0x1ecdddd9,51,57),(0x2e3b092b,52,57),(0x268a3edb,53,54),(0x33789fcf,53,59),(0x27637957,55,58),(0x6d809b87,55,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(21878,![20,20,15,0,-13,-26,0,-22,40,29,-26,-3,0]),(0x7cb8a,![33,31,28,4,-16,-24,26,-31,18,19,-40,12,3]),(0x23c2d70,![2,3,-3,2,3,-4,-2,3,-4,2,0,3,3]),(0x80170,![1,-23,-20,-20,10,9,8,-1,-11,40,-22,11,-37]),(0x204817,![10,-25,23,34,13,6,-9,-15,-9,-24,-1,40,-24]),(0x763586e,![1,4,1,0,0,-3,-1,0,0,1,-2,2,3]),(0x4794b,![20,-8,-24,0,1,-20,-2,1,33,40,-16,-19,-27]),(0x6920c,![23,-12,25,0,-4,2,25,-22,-25,10,-22,40,-36])]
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
theorem conclusion : AffineWireTree.Solves t7358 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7358

namespace W113Vega13.C00.N7360
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7360
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7360.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x728daea298cffec80e6ee,0x100100121100,[.raw 2 0x37df75f 27 0x12b020f3a23390a38283732350a2f322e01260a2302201e165517]⟩,⟨2,0xcb92220d98815039442cb8,0x2101110000,[.raw 2 0x3fdd5ff 8 0x13802013a020004]⟩,⟨2,0x168a04fa790729e59f2e994,0x1201110000,[.raw 2 0x3f7d5ff 10 0x13802013a0224020006]⟩,⟨2,0xb2be641bbeafba729e7a64,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350131012c06]⟩,⟨2,0x9c54d5c64848366d09cc20,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350131012b06012c02]⟩,⟨2,0xe21ff54d830da16bdd616a,0x1101210000,[.raw 2 0x3f5ddff 12 0x13802013a02240223020008]⟩,⟨2,0xca49ffb80cd3fe72a55c22,0x1001010120001,[.raw 2 0x1f777fd 25 0x12d020a3a19390f310530052e0e210820021f0418020e3215]⟩,⟨2,0x59f71ce88c95685f9716e6,0x1001010121001,[.raw 2 0x1f7777d 29 0x12d02030419390538053505340f32052f052b0a2102200218060e2317]⟩,⟨2,0x2db1c3c68d2ce70c405686,0x1001010200110,[.raw 2 0x1f77fd7 31 0x13202053905371435052f052d052b012864246e230c21041f1a1c28036e1b]⟩,⟨2,0x2cf5ea919064dca280954a0,0x1001010100120,[.raw 2 0x1f777df 10 0x1320201390203020006]⟩,⟨2,0x73e6d5fbb0bf544656e1a2,0x1001010101120,[.raw 2 0x1f7775f 8 0x131020139020004]⟩,⟨2,0x18ff5e914ef312cf99cd2e,0x20110101100,[.raw 2 0x3fd775f 10 0x12f0201360135013106]⟩,⟨2,0x7ba9b2fb8b87fa52352074,0x1000110121100,[.raw 2 0x1fd775f 14 0x1350131012f012e012b0a013602]⟩,⟨2,0xbb1c9a526ba133387ce85a,0x110101020110,[.raw 2 0x35ddfd7 29 0x19390538053505340f32052f052b0a2102200218060e2317012d020304]⟩,⟨2,0xa60a891da060eca5322d8a,0x110101021110,[.raw 2 0x35ddf57 25 0xa3a19390f310530052e0e210820021f0418020e3215012d02]⟩,⟨2,0x16c7a9e9827fa4ea98d0b1c,0x110101011021,[.raw 2 0x35ddd7d 10 0x1390203020006013202]⟩,⟨2,0x1d764444d9b7a56ea81ea08,0x1000120111100,[.raw 2 0x1fdf55f 14 0x1350131012f012e012b0a012c02]⟩,⟨2,0xc9231f3e2909a7b119cdc4,0x1121001010011,[.raw 2 0x177ddf5 10 0x1360135013106012f02]⟩,⟨2,0x236c747a7dfab3be91f5f5a,0x1112010001111,[.raw 2 0x15f7f55 8 0x13a020004013802]⟩,⟨2,0x3d4f05f2f7a5c22a66acc6,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7360.length) := [(0x893eaa40f5388eef1124659c,0,35),(0x1a8eab9397595ecf1124799a,0,57),(0x7de24faae19c3fa2c393c8e8,2,36),(0x251e990b005110aa55ce90d4,3,24),(0x71610dd1d115ba398dc1934,3,43),(0x572a85a144859386ae6b5b8,3,53),(0x354932b5225385ac6e91475a,3,58),(0xa9ac3f4c11e316455a339f0,12,58),(0x540ef6cebf61e2316c70494,14,58),(0x3a31935f63b0ed59a9b281e,16,43),(0x3dbe5700c0e8a3e5622402,16,53),(0x765cfbffdf8e23e57c55e2,17,58),(0x118b8fabd766ab07f7f9d4c,18,43),(0xf891cef9be912d97937e30,18,45),(0x25b3128855a741b0b6f0a,18,47),(0x375c40660634fd45cf9f484,18,52),(0x58004fcc9080e5a5d5a8016,18,53),(0x42e8a9604a6571022a137ea,18,55),(0x110ff21929c8a747ed69dca,18,57),(0x724099e7606d3400ba965a,18,58),(0x3e84e19374c1bf4d60e29d8,21,50),(0x58f8130f880c08ad803a848,22,36),(0x2a75406b421da07273c274,22,39),(0x5c96e00dc783cf592294198,22,43),(0xd873e4dba297bcb6c70fd2,22,44),(0x5d70bab5630b25ed910252,22,55),(0x15e5673a5e3a3e3e4c5912a,22,58),(0xe6c7d2f4bef11b9ac2b5be0,24,35),(0xcba55fd29ad59bf089d6a40,24,36),(0x1d75c6891f1e7a9a4149018,24,44),(0x4b86eadc574653441f0ba7a,24,45),(0x70d2daef6eaac9a525238,24,49),(0x42aa74cfcd03428a1a53690,24,53),(0x150bcabc2b24ef8104a3bda,24,57),(0x15581413565cea6b4f5fffe,25,50),(0x8f70e6cadd70085616e45b0,26,53),(0x8f34f171f12b526940cd7c,31,33),(0x15c143ef464c051222a3464,31,47),(0x51f4d58157b60774066390c,32,36),(0x9980bf6228ae304798b8ce,32,50),(0xa41b2c73d1bb948cdcd4360,33,36),(0xd0dc3a68724c4c39d3044,33,39),(0x4532159d43d320b302cce90,33,53),(0xccc60c6c3fe7a8512e709b2,33,58),(0x5f34948e765026feb9a7a4c,34,43),(0x355f1b88c091116213c8c06a,35,58),(0x4f42bcbb4f9ed9d2d18be7c,36,43),(0xefd762fd9e2344c2413d43c,36,47),(0xe26543867cb6d9d120ce1a6,36,52),(0x19a5d4c7f8b417531d1018a6,36,53),(0x464adb920523bf69e98720,39,47),(0x6fde1668ca89f0d51fa4220,43,43),(0x9968b449934fbaf0620f357,43,49),(0x1635a7f9d6870a3938ce5ab,44,47),(0xbf06361d88dba7728b37f55,45,49),(0x261e6b679346caec2fb0db,46,53),(0x67fee31685e8d3cdb691e6b,47,49),(0x4cfb16c948c298c4b611985,47,50),(0x19d09b0219a94919a5da901,48,53),(0x5b85b59db6fd00c36e91e22,49,50),(0x50d000a7235fb1fdf9b814c,49,52),(0x9be1616d74f7d612a843a13,49,53),(0x10c67e316a3939717ce39189,50,50),(0x53ef62c398908748e064f08,53,57),(0x2fbde346f6216f939db7988,53,58),(0x6ba3a87cd09368a8f6ca963,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xd0776a83dcf715c46cff90,![0,3,4,0,0,1,1,-4,-2,-2,-1,3,0]),(0x143ab3a25e07cd2b2819d4,![3,0,-3,1,3,-3,-4,4,1,2,-4,0,1]),(0x6111cd727c4593c8d7318,![40,13,19,9,-30,-21,-7,28,-21,-18,32,8,8]),(0x4503cab1adcf4a0ce3088,![32,-40,-9,3,-8,18,-25,24,-6,0,5,-8,3]),(0x35f0e49b1e0e7d6984e18,![15,7,-28,8,27,-15,17,14,12,16,-40,-36,8])]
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
theorem conclusion : AffineWireTree.Solves t7360 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7360

namespace W113Vega13.C00.N7362
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7362
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7362.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x5c31d2eb8bf0c2cd361e2a,0x1001200111000,[.raw 2 0x1f7f57f 32 0x13b020a3a41392d340a320a2f412d0a2b042a14241621461f041b0c0e01c31b]⟩,⟨2,0x1186554d3d9343c6f692dae,0x1002100111000,[.raw 2 0x1fdf57f 19 0x13b020537052c052b0220021b0216040e0f0f]⟩,⟨2,0x1215b9a1ddff2b02c84ec54,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xe7ac44e1c28450d89ca146,0x1001010120001,[.raw 2 0x1f777fd 19 0x12d020a390531042102200218020e0a030f0f]⟩,⟨2,0x599dfd979d347ddc864d5a,0x1000120110100,[.raw 2 0x1fdf5df 10 0x134022404012c020304]⟩,⟨2,0x14f4c58316c59cfa0bb93e,0x100200111100,[.raw 2 0x37ff55f 25 0x12b020f3b053a0539052f052e052c0a24021f0216060e0a15]⟩,⟨2,0x4dd02cece7ddb595f55e4a,0x1001010120100,[.raw 2 0x1f777df 10 0x1340201360224020306]⟩,⟨2,0x206a4d36443e044d991146,0x110101010021,[.raw 2 0x35dddfd 8 0x136022404013102]⟩,⟨2,0x1e23046a7dab6d22ac6620,0x110101210001,[.raw 2 0x35dddfd 34 0x1fa3a193601af3501af2c032a0229642302ac221e213c201e1c280f03f419013102]⟩,⟨2,0x144f8487712a5843e8f4ee,0x110121010001,[.raw 2 0x35dddfd 17 0x1370235012f012c012b0207020d013102]⟩,⟨2,0x4a8a4bf3dc6daffd06cbe,0x110101011021,[.raw 2 0x35ddd7d 10 0x1360224020306013202]⟩,⟨2,0x4af7bbec4116c5a7b436ba,0x1020110100100,[.raw 2 0x1fd77df 12 0x1350132012f060136020304]⟩,⟨2,0x123d28a563aa6d973e82960,0x1001100211000,[.raw 2 0x1f5fd7f 27 0x13b02143a413941342d2d042a02f223282212214e1f0c0e01c315]⟩,⟨2,0x3f14418ba0ce3b6c930f6c,0x101210001,[.raw 2 0x3fdddfd 31 0x13a020a3b0f360f310a2c192b01270a230a160410060f060e060d0a03321b]⟩,⟨2,0x7f71da762bd8f809d03106,0x1001010100120,[.raw 2 0x1f777df 10 0x1320201360224020306]⟩,⟨2,0x5900f493fed836d87d97a4,0x1001010200110,[.raw 2 0x1f77fd7 33 0x132023c3a0a391435052f052b042801822314222621061f1a1c1210320301be1b]⟩,⟨2,0x6f5cc8e41f2d3d368f78,0x2001010100110,[.raw 2 0x3f777d7 8 0x132020135020304]⟩,⟨2,0x6699f08b2a4930612d7d38,0x101001210011,[.raw 2 0x377ddf5 14 0x13a01360131020b08012f020c04]⟩,⟨2,0x46e8c53a043c055c65ea5c,0x110101210000,[.raw 2 0x35dddff 23 0x33902380335022f012c022b0125062306110131020004]⟩,⟨2,0x30d1137a8ee5b0336ebe4a,0x1011211000011,[.raw 2 0x1d75ff5 25 0xf3b053a0539052f052e052c0a24021f0216060e0a15012b02]⟩,⟨2,0x66f8b995e8bf641d047576,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x99698e7e9a8ece4792a96,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x12e02012f020b04]⟩,⟨2,0x19ae742b5563ccb5df85c0,0x121001010011,[.raw 2 0x377ddf5 8 0x13602012f020c04]⟩,⟨2,0x24bd6690fa6e0d142b7bbe,0x121001011011,[.raw 2 0x377dd75 12 0x13602030401350132012f06]⟩,⟨2,0x1d1e4b16f4a63b6a6dae7e,0x110211000111,[.raw 2 0x35f5fd5 32 0xa3a41392d340a320a2f412d0a2b042a14241621461f041b0c0e01c31b013b02]⟩,⟨2,0x29a2ad7d96eebd739bb8c6,0x1021010011,[.raw 2 0x3f7ddf5 10 0x13702012f020c020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7362.length) := [(0x1143c95bff6e3c1ddbd9798,13,14),(0x172c8ffe4036bea8b7dea00,14,14),(0xb375c470f7f834dc7022,14,39),(0x1cbde8d72c5213ecb653ba4,14,44),(0x9a71b727ac7581e3bacd3c,15,16),(0x29ff2439590d7d1fc72f48,15,31),(0x9d118a67f25a825f332b86,15,43),(0x35e79f502f0f4860f566dc,16,22),(0x265e0d623e0fd3c75f882c,16,24),(0x7231b8df9fc3e5a196261c,16,33),(0x3735b2370627a2e2d282600,17,35),(0xf0a263b6bb55feb5ae3db4,17,57),(0x10f2b6c078246488187a0c8,17,58),(0x144f6cdf3021e2fb950dd34,18,33),(0xe1ab1d8f702134481a71ea,18,46),(0x9fbdfc19a18c6e8df38af2,18,52),(0x5a58dd274b0f2018c8cad6,19,43),(0x1c3ea4726b994b98f33f4,21,22),(0x13032801a8c7593c512738,21,58),(0x53f26e5b4276ef7d2b5648,22,25),(0x9df335a4e75d218bdc4,22,39),(0x96e42ab87ae36b7ee81cae,22,46),(0x164e7c1f7cb44d6ccdaa60,22,53),(0x25b32f633f0d040de080878,24,35),(0x14e6cdee23ec80593890432,24,45),(0x9fad8f16e0b48d7e75ce68,24,58),(0xc944abc8d23966088112b0,25,26),(0xd5fa5b457c471ad1a657c2,25,59),(0xbc518a2ddb641918fe59e8,27,44),(0x695ea8ff26205af240070a,27,57),(0x2d575e24482413051f195d2,27,58),(0x3f95909dc21894161d0168,28,53),(0x2035864ebe3563fdb67ce08,28,57),(0xa6c7026eaf63f6fa17556e,29,55),(0x101d6f720907a7af7956244,29,57),(0x5c5e9bfc775561461628e0,32,33),(0x1701911147a06ee9037c,32,39),(0x9daf4c8b6b2ebbca30b04,32,42),(0xe030e724020381003bce5c,32,58),(0x1c05b4701938370f09f2e40,33,35),(0x50395be3e8c5fc91d9248,33,39),(0x13a262cb4e03d0cdd2f9adc,33,53),(0x1cd727fb3b11ec13aede42e,33,58),(0x688939e6e5bb2ba88ffbce,35,38),(0x8085f72b0d1b6c873c1988,35,42),(0x124394655db3ec00d8119b,38,44),(0x172932cef54109a2b835ca,38,58),(0x2d893ad7259a693e781c9a,38,59),(0x162f54e48227e1971c2527,39,53),(0xa54a4c9297ab56d5a694e,39,57),(0x5433b8bbefcd15f956275a,39,59),(0x66a7569a7fc235200adb65,40,45),(0x256c3fbdeb1a9a09961d0,40,47),(0x2d7c8c00eae6de5150151c,40,53),(0xfab9e6a28ac9f18bd6fb9,41,43),(0x51a7a9c9a829c43bb4f49f,41,55),(0x4ab69971d213ad6b91c89,41,59),(0x37581dc895f3f9cf5e19e7,42,43),(0x49374d353b1ee2e95f3c9f,42,47),(0x5b2617930919a7637c9cf1,42,50),(0xd9021b6859f692406f2cf,42,52),(0x1eb5e513f2733df283063b,42,55),(0x1b92c735ae5abb661c0b21,42,57),(0x4a8a45f2380c592ecb88,42,58),(0x4159d9daca2e52af9039d70,47,47),(0x174eac8627c6a746190932,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7362 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7362

namespace W113Vega13.C00.N7363
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7363
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7363.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x660afe3bdbfec0,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13802013b020c020306]⟩,⟨2,0x820485297363f1c,0x1102111000,[.raw 2 0x3f5f57f 10 0x138020304013b020c04]⟩,⟨2,0x2096e78940f281a,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13302013b020304]⟩,⟨2,0x2512cd0b3f1ee2a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x22b33fb8ca8622a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x40c5d71959f210c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020306012c02]⟩,⟨2,0x4287b7a52e96528,0x110101010021,[.raw 2 0x35dddfd 8 0x136022404013102]⟩,⟨2,0x576957220646f6,0x110101211001,[.raw 2 0x35ddd7d 33 0x3c3a0a391435052f052b042801822314222621061f1a1c1210320301be1b013202]⟩,⟨2,0x37b551c508ed240,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013602]⟩,⟨2,0x2ce121ffec1c40,0x1001010121100,[.raw 2 0x1f7775f 10 0x1340203040136022404]⟩,⟨2,0x3bc179243281e4e,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201340224020306]⟩,⟨2,0x15d278205125c16,0x111021001011,[.raw 2 0x357df75 10 0x12c0203040134022404]⟩,⟨2,0xf8739e6c1efbc8,0x1001010200110,[.raw 2 0x1f77fd7 33 0x132023c3a0a391435052f052b042801822314222621061f1a1c1210320301be1b]⟩,⟨2,0x1e486c34c559502,0x1001010100120,[.raw 2 0x1f777df 10 0x1320201360224020306]⟩,⟨2,0x597e191ee2db762,0x1001010101120,[.raw 2 0x1f7775f 8 0x131020136022404]⟩,⟨2,0x719c12af8dfb24,0x110101020110,[.raw 2 0x35ddfd7 29 0x19390538053505340f32052f052b0a2102200218060e2317012d020304]⟩,⟨2,0x7ff28a1e3ec8ce,0x110101021110,[.raw 2 0x35ddf57 19 0xa390531042102200218020e0a030f0f012d02]⟩,⟨2,0x1a44b441229216e,0x111001020011,[.raw 2 0x357dff5 10 0x1360201340224020306]⟩,⟨2,0x55435e2bcd5042,0x111001021011,[.raw 2 0x357df75 10 0x1360203040134022404]⟩,⟨2,0x8bc5837b0aee48,0x1121001010011,[.raw 2 0x177ddf5 8 0x136020c04012f02]⟩,⟨2,0x89639c291e508e,0x1110010201111,[.raw 2 0x15f7f55 12 0x13b0222020c020308013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7363.length) := [(0x1cd9fb00f5692dc2,0,52),(0x25bb3a495673a09a,0,55),(0xa4653ef5c1e7d10,3,18),(0x29ccba9b7975a3d0,3,24),(0x47f17a6dea95220,3,40),(0x9e4d4310701eb22,9,57),(0x8326416ff16819d2,9,58),(0x3b2a76e8cfaea4e0,12,22),(0x19c1ba95bea46dcc,12,43),(0x4af4c9c02665aa0,12,47),(0x1ce8b0e922377136,12,48),(0x12b1c98a0b4b8656,12,53),(0x6f0406e722d2298,14,14),(0xb7efb31a23af80,14,31),(0x2891b54d1307d12,16,43),(0x3e9f0cbb3b7eaa0,17,43),(0x1ccbbcd211fddb2,17,49),(0x1816542b51af53f8,18,35),(0x10abd973700e8f0c,18,43),(0x397c7f0d746b86c,18,48),(0x1570171af4dfcea,18,49),(0xba335160969cbf4,18,52),(0x3d4728122dc8ae6,18,56),(0xd21644e86a90ad0,18,57),(0xd4d77078f135930,18,58),(0xcc7cd2bd2cdd1de,20,58),(0x39e3f4e2d7d8a2,22,39),(0x526ef74bdefd22,22,40),(0x161848b23347af20,22,43),(0x9fefaa9be19e4aa,22,47),(0x10b6d4602d694c62,22,49),(0x2795007293e3a84c,24,35),(0x19138dffe067f2c4,24,36),(0x15f43c52f3b65d0,24,43),(0x18221680fcd086c6,24,45),(0x55b3999a28816ea,24,53),(0x181854fb5eda6ae0,24,57),(0x511b902da11722,24,59),(0x13fc1a3375fed170,29,35),(0x2543fbe6ce4a190,29,55),(0xaa3f90379b2fa6a,29,57),(0x9bc301eba7c62c0,29,59),(0x21db66323e1e54,31,33),(0x3f3e9f59d1000698,33,36),(0x43898b8c6b43bbd8,36,43),(0x59a167f29eb227fa,36,52),(0x5b803628a1a15230,36,53),(0x12eb5bfe338ada,39,43),(0x17c1044be7da5f6,39,47),(0x230dbe8ac6f23407,43,47),(0x84326cd3b641f7,43,48),(0x1b1c8926e601e6cc,43,49),(0x11fd172007bce88,43,58),(0xb15236983de61c1,47,47),(0x1949e90de1c4940c,47,49),(0x613b1eb79c38e00,47,50),(0x8f9f8a5b85d8479,47,57),(0x3229053263000c2b,47,58),(0x189b5e6112cb3f7e,48,49),(0xe744bf4cc4d409c,49,49),(0xd4c2cd9b6dec284,50,50),(0x1bd4c78429563fcd,50,51),(0x50d1fe16727b788,50,58),(0xb8edb776c33ad39,51,53),(0x5856f595b422f99,53,53),(0x453a9da6e527ac,53,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x31f26d884c23e4,![1,0,4,0,-3,0,-1,1,-1,-3,3,2,2]),(0x648ecd16221d8,![40,-35,-11,0,11,34,-18,5,-12,-6,-13,-34,16])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 84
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
theorem conclusion : AffineWireTree.Solves t7363 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7363

namespace W113Vega13.C00.N7367
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7367
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7367.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x377ae2e645c8392576a,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350131012c06]⟩,⟨2,0x7ac3930ec231762ef8,0x1000120111100,[.raw 2 0x1fdf55f 14 0x1350131012f012e012b0a012c02]⟩,⟨2,0x118a0dc8aec979263b8,0x1001010120100,[.raw 2 0x1f777df 10 0x1340201360224020306]⟩,⟨2,0x1f035a76dd48cf049a4,0x1001010100210,[.raw 2 0x1f777f7 8 0x13202013a020004]⟩,⟨2,0x8511b1b52dbe0a8d1a,0x1001010100120,[.raw 2 0x1f777df 10 0x1320201360224020306]⟩,⟨2,0x36b0e71e8e4171601c,0x110101011021,[.raw 2 0x35ddd7d 10 0x1360224020306013202]⟩,⟨2,0x6c79ea591e1cdf139a,0x110101011201,[.raw 2 0x35ddd7d 8 0x13a020004013202]⟩,⟨2,0x10edf9561fbc78a0000,0x1001010101120,[.raw 2 0x1f7775f 8 0x131020136022404]⟩,⟨2,0x29ad1603f1bc9a54d32,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x12d02013a0131012c022408]⟩,⟨2,0x183a09bba2d8a2c444c,0x110101020110,[.raw 2 0x35ddfd7 14 0x13a01360132022408012d020304]⟩,⟨2,0x3b41968cbb87edd0a6,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d02013a020104]⟩,⟨2,0x15b02dd440f2068918,0x1001010121001,[.raw 2 0x1f7777d 14 0x12d020304013a01360132022408]⟩,⟨2,0x5e131e7cb9edf4529c,0x110101211001,[.raw 2 0x35ddd7d 25 0xa35052f052c052b142414230221061c021914031915013202]⟩,⟨2,0xf48c57b9e5ddee5bf2,0x110121001110,[.raw 2 0x35ddf57 12 0x13a0131012c022408012d02]⟩,⟨2,0x4b3d45391bc94014ba,0x110101210001,[.raw 2 0x35dddfd 27 0x14350a330f2f0a2c0f2b0a242823021f061d021914001e17013102]⟩,⟨2,0xa243f3cfd838351e44,0x110101010021,[.raw 2 0x35dddfd 8 0x136022404013102]⟩,⟨2,0x630fbf8ffa4f154660,0x1000110121100,[.raw 2 0x1fd775f 14 0x1350131012f012e012b0a013602]⟩,⟨2,0x2222ab4259348c4ab36,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13002013802]⟩,⟨2,0x291fb4e4128b94f11dc,0x1020110101100,[.raw 2 0x1fd775f 10 0x1350131012f06013602]⟩,⟨2,0xc6fef6715944d6d4d6,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13802013002]⟩,⟨2,0xc31008655d1e576972,0x110121000110,[.raw 2 0x35ddfd7 14 0x13a0132012c022408012d020304]⟩,⟨2,0xf037323c5bbcb2bfd0,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x21fa98a63ef7b53a96,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0xb4a038a62460f9fb6,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x10b5b9e910868da3de,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x4623f0ba3b57659106,0x1020110100100,[.raw 2 0x1fd77df 12 0x1380133012f060136020304]⟩,⟨2,0x8a5165b1bbcbe40cce,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201350131012b06]⟩,⟨2,0xc64865a5ccadc8c22,0x111012000011,[.raw 2 0x3577ff5 6 0x12c02013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7367.length) := [(0x80f8e930640fc7a4dc,0,16),(0x132b7932215d9c0e740,0,39),(0x102b6f71fa933ebfbf9c,3,13),(0x2c0cfff183496d76b10,3,40),(0x47cc293b1f48d1f420,14,39),(0x5c82bc42a7fb149e008,14,44),(0x1a49fc91d4d0bc3ed2e,14,55),(0x9cc151aabef64b30ac,16,22),(0xf892a120ca734273640,17,36),(0x37df1678268acea210,17,55),(0x16dbd5ae76ac545fe4,18,46),(0x8365cccbc3c4ca4cca,18,47),(0x3d764a98b6284d84b58,18,50),(0x3aece2b2d8ac93963f4,18,58),(0x8d0515027ca1a0998,19,43),(0x7b82bd36f3df4a73ebe,19,58),(0x1e804e65723dfef62ce,20,43),(0x7227d1f57a7b319ca08,22,36),(0x60e45cf3839ac124fe8,22,43),(0x25d87f5533612273418,22,56),(0x19c0ed3521c633a192e,23,51),(0x17808db2e739be24de40,24,35),(0xeaa12b2f3cfce0b18e,24,45),(0x2618de0dc25a0fbf9a4,24,48),(0x5adeaa3f423b81390fe,26,55),(0x236c8e6572570e37478,27,51),(0xc008cfcbe34529463b4,28,36),(0x157213f8200036cc44a,28,50),(0xddf443c6305c2f45a8,29,29),(0x3fc2a3a373bb63ca6,29,39),(0x85ca4e5492d1722a66,29,43),(0x7318c9e6715e288ce68,29,44),(0x4e7bfee49852c7ce670,29,51),(0xac8f8cf24cc237c704,29,58),(0x7433ac6615d0afc4a4,30,47),(0x3ebe39c611a3a06624a,30,51),(0x1d93b72df7ee205ed48,31,47),(0x909bfb03a9e5cf3f40,31,55),(0x91b778bdce3aa10832,32,43),(0xefa71a80d29f2121c8,32,47),(0x3ddac4fa57352a88dae,32,55),(0x18d9a658e6e6186d9d0,33,36),(0x18939adea12ce79c658c,36,57),(0x279e74086bb778ef8426,36,58),(0x3efc0fcc8e0b0c7b95,38,55),(0x5bd5d191b96f244aa6,39,47),(0x12b10126df1b4319090,39,50),(0x31ea6b9c5b58354710,39,51),(0x6a4661a509e9cf819a,42,43),(0x85601f180f7a201920,42,47),(0xc711099250b7f699962,43,43),(0x19303af27b1186554f09,44,58),(0x17ae5f1b7d8d6f6d3c50,45,45),(0x790241f7b1176df8bd4,45,46),(0x3366e0456794b5d3786,45,48),(0xa071ca1997f4f011a1c,47,47),(0x52b745df836fc60c15f,47,51),(0x6075a2ba46a770c918f,49,49),(0x835d02c872132378a79,51,51),(0x222e9efbb93251d6a47,53,53),(0x1c1765ec08f5fd4daae,55,56),(0x3e2efdaac13ee6fcf43,55,57),(0x8c429564b58ce969f9c,55,58),(0xdd6fc7a509dcf00525d,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7367 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7367

namespace W113Vega13.C00.N7368
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7368.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x32b01,0x1000120111100,[.raw 2 0x1fdf55f 14 0x1350131012f012e012b0a012c02]⟩,⟨2,41337,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350131012c06]⟩,⟨2,49996,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350131012b06012c02]⟩,⟨2,0x1cc67,0x1001010100120,[.raw 2 0x1f777df 10 0x1320201360224020306]⟩,⟨2,0x1f060,0x1001010101120,[.raw 2 0x1f7775f 8 0x131020136022404]⟩,⟨2,16399,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,21748,0x110101010021,[.raw 2 0x35dddfd 8 0x136022404013102]⟩,⟨2,14630,0x110101011021,[.raw 2 0x35ddd7d 10 0x1360224020306013202]⟩,⟨2,70525,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b020604013a020a04]⟩,⟨2,40528,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x133020138020304]⟩,⟨2,17299,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13002013802]⟩,⟨2,42365,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13802013002]⟩,⟨2,22158,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013a02]⟩,⟨2,0x20b91,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350131012c06012b02]⟩,⟨2,21554,0x1121001010011,[.raw 2 0x177ddf5 10 0x1360135013106012f02]⟩,⟨2,54876,0x111001020011,[.raw 2 0x357dff5 14 0x1360201350131012f012e012b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7368.length) := [(1207,0,0),(2515,0,1),(4828,0,2),(3953,0,3),(3780,0,4),(4435,0,5),(4143,0,6),(4186,0,7),(5370,0,8),(3365,0,9),(4627,0,10),(3199,0,11),(3240,0,12),(0x6cfcf,0,35),(45862,0,39),(0xaa151,0,47),(1270,1,1),(4789,1,2),(3940,1,3),(4065,1,4),(4471,1,5),(4000,1,6),(3901,1,7),(5408,1,8),(3170,1,9),(4484,1,10),(3396,1,11),(3217,1,12),(1936,2,2),(3957,2,3),(3620,2,4),(3599,2,5),(4215,2,6),(3762,2,7),(2731,2,8),(4208,2,9),(3849,2,10),(4659,2,11),(4618,2,12),(0x765a2,2,58),(1973,3,3),(3917,3,4),(3976,3,5),(3958,3,6),(3975,3,7),(3948,3,8),(3951,3,9),(3948,3,10),(3950,3,11),(3963,3,12),(0x31ca6,3,22),(0x75d28,3,24),(0x12b738,3,26),(55863,3,40),(66711,3,45),(0x17cd35,3,52),(0x17fc8a,3,56),(2074,4,4),(3453,4,5),(3687,4,6),(4456,4,7),(3936,4,8),(4255,4,9),(4315,4,10),(3727,4,11),(4034,4,12),(1576,5,5),(4641,5,6),(4563,5,7),(3447,5,8),(4618,5,9),(4357,5,10),(3925,5,11),(3985,5,12),(2059,6,6),(3371,6,7),(3980,6,8),(3728,6,9),(3258,6,10),(4090,6,11),(3845,6,12),(1672,7,7),(4088,7,8),(3653,7,9),(3199,7,10),(4123,7,11),(3968,7,12),(1541,8,8),(4908,8,9),(3054,8,10),(4158,8,11),(4142,8,12),(1732,9,9),(3726,9,10),(3588,9,11),(3463,9,12),(1655,10,10),(4658,10,11),(4695,10,12),(1905,11,11),(3943,11,12),(2035,12,12),(80063,14,47),(69956,18,47),(6761,18,50),(0x2dea4,22,35),(0xe511e,22,36),(2228,22,39),(6346,22,40),(0x71ff1,22,58),(0x106111,24,35),(0x16ba0e,24,36),(83551,24,43),(0x58986,24,46),(0x46766,24,48),(28956,24,58),(0x3b9df,29,36),(30769,29,43),(54732,29,46),(0x3071b,29,57),(0x40eb0,29,58),(0x4afa5,31,50),(38051,31,52),(17344,31,55),(34075,32,47),(0x1372dd,33,36),(163,33,39),(6242,33,40),(0x1900e,33,53),(0x36e7a,33,58),(2044,35,45),(0x102079,36,45),(0xcf728,43,43),(0x2fc4a,43,47),(0x6ff44,43,51),(0x1242d8,43,53),(0x738fb,43,55),(0x11d367,43,57),(0x4cfc5,43,58),(0x4e590,45,47),(0x8a69b,45,53),(0x2429b,45,56),(0xf6f25,46,48),(0x2aa3e,46,51),(0x153a41,46,53),(0x5bd11,46,55),(27906,47,54),(0x6c119,47,55),(0x2e877,47,57),(0x1ce3d,48,57),(45669,48,58),(0x2c1c0,49,58),(0x6c290,50,57),(0x31e4a,51,51),(18617,51,57),(0x49f18,51,58),(0x30a87c,52,58),(0x63374,54,57),(0xa04e3,55,57),(0x84b28,55,58),(0x48665,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(42658,![1,0,2,0,-4,2,4,-1,0,0,-2,0,-1]),(625,![10,2,16,0,-36,18,40,-10,0,2,-16,0,-13]),(1009,![8,6,-40,0,11,1,1,12,39,21,-31,-28,-36]),(37,![9,-2,3,0,19,40,-27,-39,3,-22,-40,14,5]),(1821,![40,39,-25,0,-2,-14,0,-1,-37,21,-17,16,17])]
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
theorem conclusion : AffineWireTree.Solves t7368 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7368

namespace W113Vega13.C00.N7370
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7370
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7370.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xa73b8b0eed3d3fa46d023c,0x1001020111000,[.raw 2 0x1f7f57f 17 0x13a0205380a240220021f041b02190f0d]⟩,⟨2,0x71322c34a33a02ffb73cbe,0x1001010121000,[.raw 2 0x1f7777f 27 0x13a020a3805340533052b0a2408210220041d021b021902151917]⟩,⟨2,0x6c54a1ab47b6b7014b2e4e,0x1001010100120,[.raw 2 0x1f777df 10 0x1320201360224020306]⟩,⟨2,0x2f6e7c2e936f1df8d7222c,0x1001010200110,[.raw 2 0x1f77fd7 19 0x13202053a0535142414230221021f061c140f]⟩,⟨2,0x8c27a0b9cd3a36ded18230,0x1001201110000,[.raw 2 0x1f7d5ff 19 0x133020a3905370a240221041f021a02180f0f]⟩,⟨2,0x1ff2470dcf6f5aea7472a6,0x1001101210000,[.raw 2 0x1f5ddff 21 0x133020539052d052b14230221041f021602100f11]⟩,⟨2,0x3a91c419ce79c8cf656dc,0x1001101120000,[.raw 2 0x1f5d7ff 27 0x13302233a193919380a34052f052b14210620061f041a04192d17]⟩,⟨2,0x2500655b144ec23e6016c2,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350131012c06]⟩,⟨2,0x419ad4063130c3c27341c0,0x1001010120100,[.raw 2 0x1f777df 10 0x1340201360224020306]⟩,⟨2,0x203255e1cc926dce756f0a,0x110101020111,[.raw 2 0x35ddfd5 27 0xa3805340533052b0a2408210220041d021b021902151917013a02]⟩,⟨2,0xb63dff1b69121aa522a7a,0x110121000111,[.raw 2 0x35ddfd5 17 0x5380a240220021f041b02190f0d013a02]⟩,⟨2,0x14cc45dbe32f2cb6bb9bba,0x110210000111,[.raw 2 0x35f7fd5 10 0x1390224020206013002]⟩,⟨2,0x1e42d8617788b7adb26894,0x112010001111,[.raw 2 0x35f7f55 10 0x1390203020206013302]⟩,⟨2,0x763cc6a42c04b7797fa9c,0x2110010001111,[.raw 2 0x35f7f55 8 0x138020304013302]⟩,⟨2,0x32db526afa3d5a9ec2643c,0x1210010000111,[.raw 2 0x1df7fd5 10 0x138020130012c012b06]⟩,⟨2,0x30776002be21547e981536,0x1020110101100,[.raw 2 0x1fd775f 10 0x1350131012f06013602]⟩,⟨2,0x17d6a67d38758919933c14,0x1000120111100,[.raw 2 0x1fdf55f 14 0x1350131012f012e012b0a012c02]⟩,⟨2,0x87fd191ddb2383ed874fc0,0x110101010021,[.raw 2 0x35dddfd 8 0x136022404013102]⟩,⟨2,0x520af514fc4dc786e0494,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x1e96aa134db601af60e0f6,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7370.length) := [(0x115c28f7a316aa1902f532c,0,32),(0x43da2eef3a623a5be2c16,0,39),(0x8f66046f16fc4d6f9efe6,0,41),(0x3de0e8fa1a16d109ea3b54,2,39),(0xd3edb61caea4a2be84564,3,40),(0x56a18b138634d79d3dc90,3,41),(0x7aa9f29e67d23dddcc852,13,57),(0x935cf9f7d03f5f6d7fa724,14,25),(0xaebed7fb9d2c27d813e48,14,39),(0x1562d62804e4ad14a6a1e,14,42),(0x39ba6ca48c5a795c259fb0,14,56),(0xc198bb6c7d322332d804,14,57),(0xbbfbf95ec8f4a85bad2948,15,55),(0x1603e42a4a116ca0f8f788,16,33),(0x53c37f19e1c235e1680fe0,17,36),(0x42242b4ba985fd256a2d98,17,50),(0x2b17fc1f27c7db5c6f7a2c,17,56),(0x98bd0e405bde5e24989264,18,25),(0x977e3118bb4145d7b7360c,18,32),(0x291193e3d7c1da07e3c998,18,35),(0xb3d822b07b2b248df16582,18,53),(0x31056ba423855cde68dbaa,18,54),(0xa2b96308f52a8446f01394,18,56),(0x16b93bbab627862fee78bc,19,33),(0x49485b43f626232c5aeb90,19,43),(0x67cb4c5e8e47e63fbf9422,19,54),(0x4c9713e1d63aaeaa0cb046,21,57),(0x8c4fa50bb6b96feb381b2c,22,25),(0x465dffce0c3f6143f31eb8,22,30),(0x3035af3068f2729cf3cd660,22,35),(0x1279d3ed2049f9daa60ca58,22,36),(0x2cbb4375f1dbb9cf7b4ba,22,39),(0xa42eee5aa85bc14ba416ea,22,43),(0xce923defb59ce479b34612,22,53),(0xb669eea6c77002072d33da,22,56),(0xd84ceec6f541b768faf0aa,23,58),(0x5e118c67635bcf82cce2cc,24,25),(0x4f43da6c7f3b8f05141c27c,24,35),(0x1787f462e086dddebced2ac,24,36),(0x20d69bd346b46165c4cee40,24,51),(0x14b4dfa1e540b3f691d7e36,24,53),(0x12354dd968335d4303b466a,24,58),(0x96abb9cc87828b3bd3236,25,57),(0x4daef228ed6c898caeaca4,26,43),(0x43c4b8d26ae64c18b7d42,26,53),(0x6ecf09638c20e30e8311fe,26,55),(0x123c840e1f8ff5e85a61e22,26,56),(0x9c8db3084bbf09bc510af2,26,57),(0xbf9849b9d021f1cba35d62,26,58),(0xb39549193f03b4bab6f2d0,27,35),(0xb9792ebad1f0aaa827a36c,27,47),(0xc9587b6f88e88dee0c4b8,29,29),(0x807bee7c14ada8ab73a64,29,32),(0x195dad16ebb70088eb8ee0c,29,51),(0xc335c60a87548d4dcaec0e,29,54),(0x3c8bb06d4826d2773b35dc,31,31),(0xd04998e663fa9394237e20,31,47),(0x37c25b50a97290ad3ed906,32,43),(0x201d6a412232f39ff65128,33,33),(0xefe7884a3d5a22fac330f2,33,53),(0x9731ce356b28149de3eb,39,53),(0x8713de4eca4aba2839a7f,40,53),(0x2534db7f3ee7f18cf1c652,40,57),(0x110469e90cb8d2cb2a208a,42,43),(0xf438b53dabfcf705d3dbd,42,47),(0x139c1f379aff5dd4a51685,42,50),(0x22e8b26a73c57045f2dfa2,42,51),(0xc74c45f1ad0add7403ed0,42,55),(0x1e65f457ddbd030157fab6,42,57),(0x19a1f53d2296e5df3d754b9,43,43),(0xc77c69d7df7ac26a9a93ab,47,47),(0xcce6c79ca66daf5641eb3c,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7370 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7370

namespace W113Vega13.C00.N7371
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7371
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7371.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x798e3fb0a3be5eac1bb9e,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d02013a020304]⟩,⟨2,0x3d916b449f07f5bd19ac8,0x1001010110200,[.raw 2 0x1f775ff 8 0x13402013a020304]⟩,⟨2,0x1c74bf152b052c84a2faa,0x1001010200110,[.raw 2 0x1f77fd7 29 0x1320205390f35052f052b1e241e2302210220021f0a1c04191e032819]⟩,⟨2,0x50dcbe5efe43f51b5f6bc,0x1001010101120,[.raw 2 0x1f7775f 8 0x131020136022404]⟩,⟨2,0x11560ff16ec98c46bfcd8,0x100100211100,[.raw 2 0x37dfd5f 20 0x12b02013a0139013501310130012f012e022310]⟩,⟨2,0x471592c7f49a12f91dd18,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350131012c06]⟩,⟨2,0x31fde5dc702731770b3dc,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x24e1e6f222a2de4ff6e02,0x1011011200011,[.raw 2 0x1d75ff5 20 0x13a0139013501310130012f012e022310012b02]⟩,⟨2,0x138be764175192b32be56,0x110101011021,[.raw 2 0x35ddd7d 10 0x1360224020306013202]⟩,⟨2,0x10abf1fd3ce557e17864a,0x1001010120100,[.raw 2 0x1f777df 10 0x1340201360224020306]⟩,⟨2,0x52871cfabaaa63c1e1914,0x110101001112,[.raw 2 0x35ddf57 8 0x13a020304012d02]⟩,⟨2,0x100f1dddfedcaa477797a,0x110101210001,[.raw 2 0x35dddfd 27 0xf3a0f39193505330f2f0f2b0a2414230420061c0a192817013102]⟩,⟨2,0x9e26783819c9d96f592a,0x20110101100,[.raw 2 0x3fd775f 10 0x12f0201360135013106]⟩,⟨2,0xcf4470d09ef8b3f6817e,0x10210101100,[.raw 2 0x3df775f 18 0x12f02013a0139013501310130012e012b0e]⟩,⟨2,0x7f0680128c883d428d4c,0x110010020111,[.raw 2 0x35f7fd5 14 0x1380136012f012e012b0a013002]⟩,⟨2,0x7b50bc1ee30439100774,0x1020110100100,[.raw 2 0x1fd77df 12 0x1380133012f060136020304]⟩,⟨2,0x14b63a6597a1dc8f99174,0x1020110101100,[.raw 2 0x1fd775f 10 0x1350131012f06013602]⟩,⟨2,0x5916acb1ccf6bd1c76372,0x1001201110000,[.raw 2 0x1f7d5ff 19 0x133020a3905370a240221041f021a02180f0f]⟩,⟨2,0x10930d9cd2104be1086b8,0x1010210100100,[.raw 2 0x1df77df 20 0x1380133012f06013a01390130012e012b02030c]⟩,⟨2,0x3d462bdf9427597bf8f2,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x23d7d663c7d12b0551a58,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350131012c06012b02]⟩,⟨2,0xcb3ddeb02a75369544c6,0x110101010021,[.raw 2 0x35dddfd 8 0x136022404013102]⟩,⟨2,0x108a24a4194689024d04e,0x10110201100,[.raw 2 0x3dd7f5f 20 0x12f02013a0139013501310130012e012b022310]⟩,⟨2,0x189bc66ab13f6ec0c1848,0x110201001111,[.raw 2 0x35fdf55 14 0x13a020304013901340130022408]⟩,⟨2,0x2f4cf72453f41834d68e,0x111021000011,[.raw 2 0x357dff5 14 0x12c0201350131012f012e012b0a]⟩,⟨2,0x6869841693ce000fb128,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x11d609c4ee1ed3c936af6,0x1101001210011,[.raw 2 0x177ddf5 20 0x13a0139013501310130012e012b022310012f02]⟩,⟨2,0x27e45b23877abb1d5bb0,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7371.length) := [(0x3b97e6227defbcb0cf6b4,2,39),(0x78239e83afcd5da3fd72,3,39),(0x23d6907a37ab2345d33be,3,40),(0x1feca342241cf6209ff90,13,22),(0x979347916077c5089520,13,45),(0x2d8c09bc02874d3401e84,13,57),(0xb81f4a8aa090a0b63f98,14,31),(0x273989579fe44afe4e636c,14,36),(0x2e812cea3b1518bbd8fe,14,39),(0x33349806dc18b9c9e4f42,14,56),(0x355931ecd9a16f6220ba8,14,57),(0x79fa3296444616a909a4c,15,55),(0x23d652aee7921ce8e160,16,22),(0x24afd8d978175b53913d8,16,45),(0x454667342bc4fda80377e,16,52),(0x4585a3587fcf81e0366,17,50),(0x93d510f8eea7e671c862,17,56),(0x3e16a93e703a8993d05bc,18,46),(0x814f832dbd9f63c019a2a,18,52),(0xa024d2f7477c798ccf5ea,21,57),(0x2afd1858cf07d190d15fc,22,25),(0x13ed58d41fc503e129bdd0,22,35),(0x1652168adb8e8d60017744,22,36),(0x307576fde69ab6c68bb8,22,39),(0xf894a1abea0801635f0e6,22,46),(0x4ae9f48c06bd30ed39cdc,23,48),(0x24a6bb7b8fa0630ee36248,24,35),(0x348bbed46534ac02f4768,24,51),(0x1bd9b381e61f082d7684e,24,53),(0x13cf3eec1b9e722d59de88,24,55),(0x5fedd8d14d06ad1a48108,25,45),(0x30913097c621cc6147c94,25,48),(0x1a0e658bbf4f0e22e865a4,25,52),(0xbcd6a98a9d37d6cb83b50,25,57),(0xe50e569dd53fc6a996fce,26,55),(0xae0db1fc9ea0b92d99da,28,57),(0x12ee10cafb1ed06e90ed0,29,29),(0x11e7ec925b03eb1ae1ccec,29,46),(0x33de6c08c0f8b30cdd1b0,31,31),(0x3d5065bf1c8a8c46fa4c,31,58),(0x28aa863d5b5f3ab2d37a0,32,45),(0x8d0dca2f985072b23104,32,51),(0x2ceb4b296b5eaea7f3fa,32,57),(0xb36f58aff3c6dbdaac44e,32,58),(0x6d9963b6c9f53c258078,33,33),(0xcda0b61e7346310072e4c,33,53),(0x31eb9ada30f361fa739052,35,45),(0x23f91e98c9f93f061d5c1,38,48),(0x201570a27347bc157ca4,38,51),(0x2b987d725bf8f021f420b,38,57),(0xb65a1141ec06b1171742,39,46),(0x24d7525cf6654cb5992a,39,47),(0x753a43824338ea1bd24f,39,58),(0x6d3417851346fa15406d,40,45),(0x220e9c05a05e04a0c647,40,47),(0x8de23ba1c9d6cad789e0,40,53),(0xb72d6b3146ec173f1613,40,57),(0x14a1a6546c2605ffb63ec,41,51),(0x1f11317979d5a3360a8652,43,43),(0x7d63f0ba94f457122063c,43,50),(0x2d317910b3e34db26636b1,47,47),(0xffd506127e42dd963b259,49,49),(0x14780469e07c1be218feb1,51,51),(0x6ff78bda859559cba6c5d,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7371 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7371

namespace W113Vega13.C00.N7373
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7373
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7373.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x484120ac08d37865a4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1cc367070ee06a1d22,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x4476e6c1b4475e1302,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x317da4dfe126921d38,0x1002100111000,[.raw 2 0x1fdf57f 23 0x13902053805340532052f0f2c052b0421060e0a001413]⟩,⟨2,0x2e6ae93923d5175eda,0x1001200111000,[.raw 2 0x1f7f57f 25 0x139020535053405320a2c052b14240221041f021b02151415]⟩,⟨2,0xbd86046c4f0a65d48,0x1001010120100,[.raw 2 0x1f777df 10 0x1340201360224020306]⟩,⟨2,0x93b4f1ee6e0f6eb80,0x1001010121100,[.raw 2 0x1f7775f 10 0x1340203040136022404]⟩,⟨2,0x5cc7bac5e4fbda76d8,0x1001010100120,[.raw 2 0x1f777df 10 0x1320201360224020306]⟩,⟨2,0x23aed36d69338502a,0x1001010200110,[.raw 2 0x1f77fd7 29 0x1320205380f35052f052d0a2c052b01285a245a230e21121c1e035a19]⟩,⟨2,0xd6eb5148695b159a2,0x110101010021,[.raw 2 0x35dddfd 8 0x136022404013102]⟩,⟨2,0x13fdc30678199a8aa,0x110101011021,[.raw 2 0x35ddd7d 10 0x1360224020306013202]⟩,⟨2,0xbae80f9a98a1054ce,0x110101211001,[.raw 2 0x35ddd7d 29 0x5380f35052f052d0a2c052b01285a245a230e21121c1e035a19013202]⟩,⟨2,0x2c6709a38272b3abc,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x1d912a0286220e28a,0x110121011001,[.raw 2 0x35ddd7d 16 0x135012f012e012c012b02030c013202]⟩,⟨2,0x3368e2be051eba46e4,0x1001100211000,[.raw 2 0x1f5fd7f 25 0x139020535053405320f2c0a2b14241e230221041f04151415]⟩,⟨2,0x234a952f7b41c82e56,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x12e02012f020b04]⟩,⟨2,0x15c980bcca07af8b4,0x1001011020011,[.raw 2 0x1f75ff5 25 0x12e0205390a37143605340f2f0f2b0a2204210220040f2815]⟩,⟨2,0x7de4d66b9ef6c6f36,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x12841b9e2f4523eaa,0x110211000111,[.raw 2 0x35f5fd5 25 0x535053405320a2c052b14240221041f021b02151415013902]⟩,⟨2,0x77cf86f957dbf0514,0x112011000111,[.raw 2 0x35f5fd5 23 0x53805340532052f0f2c052b0421060e0a001413013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7373.length) := [(0x8c48b9471bb14bad0,3,13),(0x26788816cab8b6f8c9c,3,15),(0x7cecc4d08ae9529e3c,3,22),(0x8454f2f75253857118,3,26),(0x6a59353d411ab5a7ac,3,33),(0x1cb46fff021ae3abc8,13,13),(0xad3d6a1ef7d19fd98,13,14),(0x4e97eab45f82bf68e8,13,46),(0x5c363f692a0b4f81c8,13,53),(0x53a432c3443d350eca,13,57),(0x2e14ee2d131bcf4518,14,14),(0x14533aee1c506dbfe04,14,35),(0x4d71b77eba043b896e,15,57),(0xa4643aeda33f2cff6,16,46),(0x75f106fb5e2b11114,16,52),(0x1aff47592dde985e7cc,17,35),(0x3b14a7939ac61de354,18,33),(0x718c1bcc8c52139f92,18,46),(0x487b6a7df5602d0d50,18,52),(0x458f26f280926b38d8,18,53),(0x33e4ab2d33a03d8b5e,20,57),(0x5af55b6a9427ac51e4,21,35),(0x61025a46807fce1b44,21,36),(0x126ab8a945bf0a4d2e0,22,35),(0x187c9b44a09060040a,22,46),(0x160ba85ee4fca106c6,22,53),(0x9c1a1d561c722fa54,23,35),(0x111618ed001f866ae,23,43),(0x211b33e272a91ae5fdc,24,35),(0x2bc64ade29e28f80514,24,36),(0x4d8a54ee30ed7bc210,24,43),(0x542d8da584da92018,24,45),(0x6888e9eb6ff73d79c,25,33),(0x20071ae9bcb213c7c6,25,45),(0x3b0d2b7c6aae39561c,25,47),(0xa0891367f942c0c0c,25,52),(0x5c8c784be8cbe5310a,25,56),(0xcaf879f563a0310bc8,26,35),(0x161374612253aefd228,26,36),(0x829e5c8a056d58ef10,26,46),(0x21b6f7d37336d13f2e,26,53),(0x83d2beb1c5286b3776,26,57),(0x6c8e72d5301fc160a0,27,36),(0xfdae8fa4aa1cdb90,29,47),(0x68c1f217a4234994da,29,56),(0x18d32778338f1bdb72c,32,36),(0x30ca79e1a063962030,32,45),(0xfee5d315ba84e574ac,33,35),(0x30f8d07ed07bbdd2820,33,36),(0x3d1507e083658a38e,33,39),(0x282d1f8db605ea252,33,40),(0x1a707563788b77be6c,35,42),(0x6cd0ec1183030f5052,36,56),(0x19ef38b59c5d9a83f,38,45),(0xc857f7f5505aca4a5,38,57),(0x950d7662502840832,39,46),(0xb7bf6ebf1dc72f442,41,45),(0x18ff2fbcedc4533548,42,43),(0x47c551fc837956cb3,42,45),(0x1e1dbafd23f717be7f,42,47),(0xff021b76508e8aea9,42,50),(0x23cdb939cffbc3a4b,42,56),(0x4ba03fde12f41c9295,43,43),(0x77b54f476d9ab2d1aa,43,45),(0x498f373a5b329a76e9,43,47),(0xda1016cb81cb7e3fcd,45,47),(0x36d9cbb60f1d61030a,45,52),(0x6049bee05c6f495277,47,47),(0x3c646f99708c2b43b3,51,56),(0xade5e15e416e0c0e1c,53,54),(0x661b89b664bf0d7aec,56,56),(0x1447ff89f36f852d05f,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t7373 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7373

namespace W113Vega13.C00.N7374
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7374
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7374.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,80806,0x1001010200110,[.raw 2 0x1f77fd7 29 0x1320205380f35052f052d0a2c052b01285a245a230e21121c1e035a19]⟩,⟨2,57133,0x1001010100120,[.raw 2 0x1f777df 10 0x1320201360224020306]⟩,⟨2,62154,0x1001010101120,[.raw 2 0x1f7775f 8 0x131020136022404]⟩,⟨2,0x19492,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,239,0x110101211001,[.raw 2 0x35ddd7d 29 0x5380f35052f052d0a2c052b01285a245a230e21121c1e035a19013202]⟩,⟨2,35891,0x1102111000,[.raw 2 0x3f5f57f 8 0x138020139020c04]⟩,⟨2,67382,0x1101211000,[.raw 2 0x3f5dd7f 10 0x1380201390222020c06]⟩,⟨2,88134,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013602]⟩,⟨2,30433,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020139020304]⟩,⟨2,67758,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013902]⟩,⟨2,72927,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,83895,0x110101010021,[.raw 2 0x35dddfd 8 0x136022404013102]⟩,⟨2,69735,0x1000110121100,[.raw 2 0x1fd775f 12 0x12f012e012b020c08013602]⟩,⟨2,22514,0x110101201110,[.raw 2 0x35ddf57 12 0x13901380137020108012d02]⟩,⟨2,12406,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1390222020c06013802]⟩,⟨2,7572,0x110012000111,[.raw 2 0x35f7fd5 6 0x13902013002]⟩,⟨2,6687,0x121001010011,[.raw 2 0x377ddf5 8 0x13602012f020c04]⟩,⟨2,36169,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,56632,0x1001010210001,[.raw 2 0x1f77dfd 12 0x12d02013901380137020108]⟩,⟨2,37964,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7374.length) := [(5323,0,0),(9435,0,1),(12256,0,2),(9885,0,3),(9359,0,4),(11849,0,5),(11740,0,6),(9834,0,7),(12177,0,8),(8321,0,9),(10300,0,10),(10759,0,11),(10900,0,12),(0x2998fc,0,35),(0xe8476,0,43),(0x307f7,0,45),(0x5f1e5,0,46),(0xc440a,0,53),(20551,0,57),(5612,1,1),(10427,1,2),(10764,1,3),(11008,1,4),(10526,1,5),(9453,1,6),(9751,1,7),(11034,1,8),(10990,1,9),(11481,1,10),(11372,1,11),(11171,1,12),(5679,2,2),(10895,2,3),(10167,2,4),(11213,2,5),(11648,2,6),(11692,2,7),(9676,2,8),(10304,2,9),(9008,2,10),(9665,2,11),(10650,2,12),(5485,3,3),(10332,3,4),(10922,3,5),(10455,3,6),(10233,3,7),(10767,3,8),(10835,3,9),(10805,3,10),(10820,3,11),(0x5d0779,3,12),(0x3eee2,3,26),(0x6908a,3,43),(0xd357d,3,49),(0xca5e9,3,52),(0x2736f9,3,55),(5747,4,4),(10412,4,5),(9263,4,6),(9211,4,7),(11762,4,8),(10434,4,9),(11693,4,10),(11830,4,11),(10729,4,12),(0x3c231,4,56),(5625,5,5),(11357,5,6),(11283,5,7),(9967,5,8),(10237,5,9),(9037,5,10),(9944,5,11),(10765,5,12),(6316,6,6),(11556,6,7),(10630,6,8),(9754,6,9),(9900,6,10),(9719,6,11),(10616,6,12),(5041,7,7),(11818,7,8),(9598,7,9),(11250,7,10),(10795,7,11),(11136,7,12),(4709,8,8),(11397,8,9),(9879,8,10),(10103,8,11),(9560,8,12),(5786,9,9),(12647,9,10),(11551,9,11),(11462,9,12),(6046,10,10),(10791,10,11),(9786,10,12),(5435,11,11),(10243,11,12),(5611,12,12),(0x845d9,12,43),(0x16e95c,12,46),(0x103749,12,49),(30935,13,56),(35291,14,47),(40472,14,57),(75747,18,46),(0x2862f,18,47),(0x40009,18,52),(0x70093,22,36),(2278,22,40),(63587,22,43),(0x2716f,22,45),(0x1ee338,24,35),(0x13e14f,24,36),(81840,24,45),(0x2c450,29,35),(0x2ba59,29,43),(94557,29,46),(38411,29,53),(0x58412,31,47),(0x159cb0,33,36),(9036,33,39),(41704,33,43),(0x50ca1,34,56),(0xc65d1,35,49),(0x31a3b,35,50),(0x2146d3,35,55),(0xb1c73,35,56),(0x1673af,36,43),(0x21c14b,36,52),(0x12b7c9,36,55),(0x186ad7,36,56),(0x36c67,43,53),(0x812a1,43,55),(0x4b22a,43,56),(18149,45,45),(0x34ab4,45,47),(0x25119,45,51),(73976,45,53),(0xaefcf,45,55),(0x3d78c,46,53),(0x67d58,46,55),(0x2867b,47,47),(0x9cf9c,47,50),(0x2e446,47,55),(79389,49,49),(98471,49,52),(0xd407b,50,50),(0x4c184,50,57),(0x39812,51,56),(46181,54,56),(0xa8db5,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(120,![33,-24,32,-4,-28,26,40,15,-1,-34,-37,-21,2]),(297,![12,17,5,-2,32,16,-36,-24,4,-28,-40,14,3]),(25750,![1,-3,-2,0,2,0,-3,3,3,-1,1,-4,4]),(267,![17,-12,-12,-28,12,-14,4,1,18,-20,14,4,-40]),(1672,![37,15,-20,11,23,-16,0,33,-40,27,-24,-18,-19])]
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
theorem conclusion : AffineWireTree.Solves t7374 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7374

namespace W113Vega13.C00.N7379
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7379
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7379.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x6a5a66326fb592706538460,0x1001020111000,[.raw 2 0x1f7f57f 29 0x1380205361e340532052f232c052b012a50240c210e1f021d040e4619]⟩,⟨2,0x45f65bcefb564c9c57a8a86,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0xfc552b3a9fa26a2340d4ec8,0x1001020110001,[.raw 2 0x1f7f5fd 21 0x12d0205380a3705330532052f052b061f040e0f11]⟩,⟨2,0x990b751247532f52f52f6c8,0x1001010121000,[.raw 2 0x1f7777f 29 0x13802053641340532052f052b012a019624462336211e1d120e018c17]⟩,⟨2,0xe8da990b303cd135cd4783e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x925e9ef948b08373edda324,0x1001200111000,[.raw 2 0x1f7f57f 29 0x1390205361e340532052f232c052b012a50240c210e1f021d040e4619]⟩,⟨2,0xccd6f3c7dc9c2e401604b2,0x1001010120001,[.raw 2 0x1f777fd 17 0x12d020a370532042102200218020e0f0d]⟩,⟨2,0x41528a14365c146a6cf58a2,0x1001010100120,[.raw 2 0x1f777df 8 0x132020137020004]⟩,⟨2,0xb445a319355dd25d79e87fe,0x1001010200110,[.raw 2 0x1f77fd7 14 0x1320201370136012f020b02000a]⟩,⟨2,0x519e63cb1545d2789e03aa8,0x120111100,[.raw 2 0x3fdf55f 12 0x12f012e012b06012c020c04]⟩,⟨2,0x39a5aa0281b677a625d78c8,0x1000120111100,[.raw 2 0x1fdf55f 27 0xf3805360f340531052f052b28240421041f0218140c1e17012c02]⟩,⟨2,0x1cef2dae8593c6607e72406,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020136020b020106]⟩,⟨2,0x37f30c32bcc996a385ce41e,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x99a268c5184bf5b2e5c0bb4,0x1001010120100,[.raw 2 0x1f777df 8 0x134020137020004]⟩,⟨2,0x13d357eafa43e6b355336d8,0x1010120101100,[.raw 2 0x1ddf75f 12 0x12f020c04012e012c012b06]⟩,⟨2,0x310e70d51852655aad4126e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x7946c22003abd41888deb54,0x1001002110001,[.raw 2 0x1f7f5fd 21 0x1360205380a3705330532052f052b061f040e0f11]⟩,⟨2,0x579c814ff77c70dad599f2,0x110101211000,[.raw 2 0x35ddd7f 14 0x1370136012f020b080132020004]⟩,⟨2,0x9ed3481fbf9ebaa8fd1baa,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xb49ff0babd3d6219d048d4,0x100101211001,[.raw 2 0x37ddd7d 16 0x136012c012b022402030a0132020a04]⟩,⟨2,0x6da34d4580e7132a36f63a4,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x12e02012f020b04]⟩,⟨2,0x2f86680966a2dbd1eebbd74,0x101001210011,[.raw 2 0x377ddf5 14 0x136012c012b020108012f020c04]⟩,⟨2,0x8df064b3dbc9d1450197f96,0x1001100211000,[.raw 2 0x1f5fd7f 32 0x139020a3637340a320a2f4b2c0a2b022a01962401fa231a21161f060e018219]⟩,⟨2,0xcdf437bfa7cb634aa7a80c,0x110211000111,[.raw 2 0x35f5fd5 29 0x5361e340532052f232c052b012a50240c210e1f021d040e4619013902]⟩,⟨2,0xa6d09b0abbf7afc800412,0x110121000111,[.raw 2 0x35ddfd5 29 0x5361e340532052f232c052b012a50240c210e1f021d040e4619013802]⟩,⟨2,0x2be143db86f5d023b666a,0x1011200011,[.raw 2 0x3f75ff5 16 0x1360135012c022408012b020c020a06]⟩,⟨2,0xcb88b9348f5262455a93dc,0x110110201110,[.raw 2 0x35d7f57 29 0x19350f2f0f2c192b01290621041f041e041d04161010040f4b19013602]⟩,⟨2,0x3cae456a8c88f0d83e79894,0x110112001110,[.raw 2 0x35d7f57 21 0x5380a3705330532052f052b061f040e0f11013602]⟩,⟨2,0x1cbfecb26360865fc35e84c,0x110011200111,[.raw 2 0x35f5fd5 32 0xa3637340a320a2f4b2c0a2b022a01962401fa231a21161f060e018219013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7379.length) := [(0x968ffb4aa88d3fe90f50bd8,13,13),(0x6bec3472a776142c4a0e34,13,40),(0x919707e0419cff28509fe04,14,14),(0x1a2fb5b5cbe3cd9128b35a4c,14,16),(0x312bbaccb1585725a2025ec,14,40),(0x4fe8478acf24b60c858c9c,14,42),(0x1e391556812d50d0b1cc4bd0,14,44),(0x11462cbae4dd61b773a4e998,15,22),(0x1fe17572f260a767b2b224a8,15,43),(0x3adfbd63ab496aa23663f164,15,57),(0xbfe85943c017b90ae734684,16,26),(0x19ca6b1c901a753222293170,16,33),(0xc47f8c9681f059081b2cfa,17,43),(0x2982741763af2117026ce4fc,17,54),(0x12526ae0ed83b4fd5ee3aa80,18,33),(0x3b2c9ed0eac6fad12e02020,21,29),(0x668f4b6014e5751e468b0ea,21,54),(0x99acee49e63aa5164a3b880,22,33),(0x20fdd9cccedfef5a784169ec,22,46),(0xca5206846c7b6f48c11c080,22,51),(0x53bba899746f6baa92f1a1c,24,34),(0x183a9d630e8245d0b5228c88,24,35),(0xa2e719cd083020d868872ca,25,50),(0x3728783fc46ef5edc8eedb2,25,53),(0xad0a977a7e13b5d7fecc44c,26,36),(0x96e94a759c46f42c671ba34,26,45),(0x106c15fc4f31546236f5ab6c,26,50),(0x29122d59c9e91a4e380df0be,26,54),(0x16f7af538f9ef54a0d8c10cc,26,56),(0x8410d09134eedca49d9e53c,27,47),(0x1ec0fed536dc977b712bec74,28,36),(0xc051878edfb62faf450ec26,28,55),(0x7643fee1744f55acf030038,29,29),(0x18115f4ff2e54e6c5640cb0,29,32),(0x53caf81f438da1e03a87ce,29,40),(0x5751d3552dff0f4d8dc73a,29,41),(0x17066cf17ff672da3b952958,29,54),(0xf2b5ba6d914d1f13438762a,30,43),(0xd52dd6306b8886de164db9c,31,31),(0x2e5a4a0c6b0f3e8f47854f3a,33,54),(0x177459e12f8558c780a81da,34,38),(0x6846bac990c7191bc77fbd4,35,38),(0xb39f5c10cf95743ed1604c4,36,38),(0x2b3a819bfb429269375c08c,36,40),(0x6da3b7b2917bef7be26203,38,43),(0x2971795d50fe1a35d3b3f7c,38,44),(0x85352ff61871051201631,38,47),(0x36242a16a9c64f840207810,38,54),(0x2263d2282a2ac6d3dbe0169,38,57),(0xb99645d0de42ce22c8e27c,39,47),(0x38a52183c1176d83d3ce507,39,50),(0x25610b637b90e2d38d242f8,39,53),(0x139b23c95f83cf6d6ccdb54,39,55),(0x2032d1af0a89e346d26930c,40,47),(0x5baa2608187551096fad57b,40,56),(0x32bf8a55aebd1b68abd2e4d,41,53),(0x4dff9292e5ac9d622068996,41,54),(0x6600a23d6e998adda344aa2,41,57),(0x3fbc136f0e872863674c99e,42,43),(0x35106cc6cd0d24eae8a0942,42,47),(0x27f6f9d957e982ad5517eef,42,50),(0x42a26d595683552313b3a05e,47,47),(0xc1912d23fddd73f8e2365c3,50,53)]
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
theorem conclusion : AffineWireTree.Solves t7379 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7379

namespace W113Vega13.C00.N7380
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7380
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7380.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x50f599c24ac6952,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x195ea529fcdbcd4,0x1000120111100,[.raw 2 0x1fdf55f 27 0xf3805360f340531052f052b28240421041f0218140c1e17012c02]⟩,⟨2,0xa96998568c87102,0x1001010100120,[.raw 2 0x1f777df 8 0x132020137020004]⟩,⟨2,0x67bf7f50913466,0x100100211100,[.raw 2 0x37dfd5f 36 0x12b0201af37048d364b3201af2f02de2c04290b2705bc24281901b4162815460d05d519]⟩,⟨2,0x5a74d69ce9dc0ba,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013902]⟩,⟨2,0x3832352e0a6c750,0x1001120111000,[.raw 2 0x1f5f57f 19 0xa380a24011d011b0118011401120a0f013902]⟩,⟨2,0x14e8442fac027c,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020139020304]⟩,⟨2,0x28b0859c756e3aa,0x1001010200110,[.raw 2 0x1f77fd7 14 0x1320201370136012f020b02000a]⟩,⟨2,0xf588bfdf399e28,0x120111100,[.raw 2 0x3fdf55f 12 0x12f012e012b06012c020c04]⟩,⟨2,0x28f1a4bc8c4682c,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020136020b020106]⟩,⟨2,0x35ca5b9c0da8a2,0x1001010120100,[.raw 2 0x1f777df 8 0x134020137020004]⟩,⟨2,0x111995172677c8e,0x1010120101100,[.raw 2 0x1ddf75f 12 0x12f020c04012e012c012b06]⟩,⟨2,0x15a83913af4e818,0x1111021000011,[.raw 2 0x157dff5 12 0x12c020c04012f012e012b06]⟩,⟨2,0x2369a359b512068,0x110101211001,[.raw 2 0x35ddd7d 14 0x1370136012f020b02000a013202]⟩,⟨2,0x2e809b9759c932,0x100101210001,[.raw 2 0x37dddfd 25 0x136012c012b022408053805370532022004160214020e0f0f]⟩,⟨2,0x79ecbdcd7feed6,0x110101210001,[.raw 2 0x35dddfd 14 0x136012c012b0224020a0a013102]⟩,⟨2,0x193e5f70daeec58,0x110101020111,[.raw 2 0x35ddfd5 30 0x1e391e363c340532012a50240a22322102201a1d0a10040e018219013802]⟩,⟨2,0x2990fa9c1ee39d0,0x110121000111,[.raw 2 0x35ddfd5 21 0x23391934012a012946240a21141f0e1b7811013802]⟩,⟨2,0x5a4e579c675d58,0x110010200111,[.raw 2 0x35f7fd5 8 0x139022204013002]⟩,⟨2,0x8105d134b1ee3c,0x110110200110,[.raw 2 0x35d7fd7 27 0x5390a32052f052d052c052b0a240220041d04100f150136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7380.length) := [(0x4c438c93980b2f0,0,13),(0x8d1a68e46181d98,0,45),(0x6ed60f21c42b612,0,56),(0x8444b81d8aa054,3,15),(0x252fa1bc0a620b30,3,16),(0x840955c75c362c,3,33),(0xa4b0eabb87a8f10,12,17),(0x1f81e201579129b4,12,22),(0x1368b2048f466254,12,33),(0x113df37170d40c,12,38),(0x1583dc2f0b01a36,12,39),(0x82bd7d14bebb2c,13,18),(0x49b37e56b743218,14,16),(0x4391dbd8ae1a8a0,14,31),(0x2aa9c060c90c08,14,39),(0x77fcb3886fa26c,14,40),(0x168dba6ee0c2c4,14,42),(0x9f417672c0f43e6,14,44),(0xa47358b7655613e,14,54),(0x17b54ca374444d6,14,57),(0x1a776856371b92c,16,33),(0x443cd9a6a855ef2,16,43),(0x4783091c702a322,16,54),(0x297178565267a348,17,36),(0x413519a2ad51e0c,18,32),(0x2591a9434068860,18,43),(0x562e82f13544f88,18,52),(0x1d96d29f010130f2,18,54),(0x5a7ad68a9ebde5a,18,55),(0x11c50d2a7afacd9a,18,56),(0x1eadc908f00968,19,43),(0x9cf63007fc6d84,20,33),(0x5f2f2f31fac73aa,20,54),(0x1c87764d6e1d350,20,55),(0xef5819b8eb307b8,22,36),(0xa150611c4710f20,22,43),(0x112209cc9a1e779e,22,56),(0x22403ecb33e53928,24,34),(0x2a7972b48f78cb5c,24,35),(0x3df837534aff3524,24,36),(0x1dba9665a4346304,24,55),(0x1e08bf64984a3336,24,56),(0xeef1584039acdc,25,29),(0xb6deb912ed2cc,26,43),(0x58bd4c51d3ed62,27,53),(0x69857c79f2c30f0,27,54),(0x1893cc0778a4f40,29,31),(0xb17a98a3a7dac4,29,36),(0x912c9875cd06e6,29,39),(0x5184747f1e526e,29,40),(0x22292c3d13497e,29,41),(0x665da0fba7a3cc,29,47),(0x249333522b683c2,29,55),(0x8c86af04b61b6c,31,31),(0x161ef2050f724918,33,36),(0x15fb8933f98d9a6,33,43),(0x21eda0b569570a2,33,47),(0x38b1832b27ce26,39,43),(0x9d661d8f34802c,39,50),(0x31ea07ebc5fb74b,42,43),(0x2766744b364012c,42,47),(0x81db3addbc14f0,42,50),(0x10496d200c0c6a2d,43,43),(0x4e3dbd8d7287313,43,53),(0xaf6259bd9147580,45,54),(0x2a129726e7364741,47,47),(0xf5ef8e2fc20844c,47,51),(0x1da927bac5ad6a83,47,54),(0x3752b0d140542b39,50,50),(0x325541ba1a438864,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 83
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
theorem conclusion : AffineWireTree.Solves t7380 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7380

namespace W113Vega13.C00.N7385
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7385
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7385.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x9f8c8498c4de898ff45e1a,0x1002100111000,[.raw 2 0x1fdf57f 19 0x13c020535052d052c02210220021b040e0f0f]⟩,⟨2,0x1b6dfb8a95c47feba9eee66,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13c021e381e34052c01290a24161f3c0d]⟩,⟨2,0x4eaef30a571d816c9b11366,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0x311073917a5c38ca053aae6,0x120111100,[.raw 2 0x3fdf55f 12 0x12f012e012b06012c020c04]⟩,⟨2,0x1ed076c56dcc6a48107ae18,0x1001010120001,[.raw 2 0x1f777fd 17 0x12d020a370532042102200218020e0f0d]⟩,⟨2,0x180fdd19450de0fff46a950,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x31607b0a2b25578a9fd5280,0x100200111100,[.raw 2 0x37ff55f 27 0x12b021e3c053b053a0f3805330f2f142e142c1e240216080e1917]⟩,⟨2,0x2d3e723cdd95c5822bc0a48,0x1001100211000,[.raw 2 0x1f5fd7f 31 0x13c02143b1438142d052c142b012a0a243c2308200e1f0819060e060d3c1b]⟩,⟨2,0x1e6ee7457578eb2ca170b14,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13202053b053a0536052b0128322432230821021f021d0a1c3717]⟩,⟨2,0x147a147191f0a9c4501b9e,0x1001010100120,[.raw 2 0x1f777df 8 0x132020137020004]⟩,⟨2,0x94521273c441433e56871a,0x1001010110200,[.raw 2 0x1f775ff 8 0x134020138020304]⟩,⟨2,0x124718b59cbf83250ca35a6,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020136020b020106]⟩,⟨2,0xdf412281692c9600a62e12,0x1001010120100,[.raw 2 0x1f777df 8 0x134020137020004]⟩,⟨2,0x18441bfc537fa345c5e100a,0x101201010011,[.raw 2 0x377ddf5 16 0x13c0138012e012c012b0a012f020c04]⟩,⟨2,0x1b082c4bdadfb9e6cca434,0x112011000011,[.raw 2 0x35f5ff5 23 0x12c020f3c0539053805360535052b02210418040e1413]⟩,⟨2,0xcb028e89d86d06b83a27c2,0x1011211000011,[.raw 2 0x1d75ff5 27 0x1e3c053b053a0f3805330f2f142e142c1e240216080e1917012b02]⟩,⟨2,0xa4ea470534cc5932a87830,0x1010102110,[.raw 2 0x3f777d7 6 0x13502013a02]⟩,⟨2,0xf89139db215e028b561fe2,0x2001010100110,[.raw 2 0x3f777d7 6 0x13202013a02]⟩,⟨2,0x625bb358ab176f67b11d28,0x1001001210001,[.raw 2 0x1f7ddfd 30 0x136027d3b7d357d2b0529321f061e1c1d1c1c1c1b061a6a101c0f03cc19]⟩,⟨2,0xf83df4a737388e881d012e,0x101021010011,[.raw 2 0x377ddf5 12 0x12e012c012b06012f020c04]⟩,⟨2,0x4a040dd3cc158d7d43d17e,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x12e02012f020b04]⟩,⟨2,0x5aa6849cbfd4fb91eebb70,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x517b59e31c9ca6a1e54998,0x10010101120,[.raw 2 0x3df775f 12 0x13b02013c0138012e020b08]⟩,⟨2,0x1388f50176f064a7000cbce,0x110201000111,[.raw 2 0x35fdfd5 8 0x13802013c020704]⟩,⟨2,0x1f525560ec1e09bccfc5252,0x20010101110,[.raw 2 0x3ff7757 21 0x13b02053c0a3a0533052f052d052b041d060e0f11]⟩,⟨2,0x1ea7b94958d856660ec296,0x110211000111,[.raw 2 0x35f5fd5 17 0x1e381e34052c01290a24161f3c0d013c02]⟩,⟨2,0xfc3f08cfb7c5a0c11c5068,0x110011020111,[.raw 2 0x35f5fd5 18 0x13b013a01380134012e012c012b0e013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7385.length) := [(0x30e89755516d8ab8602bdb4,13,14),(0x519e657701413788d214248,14,14),(0x10c0bf5fd1b65557d7c3bac,14,16),(0x11ce9a264197a2e6540ada0,14,31),(0x9a159dd11bebaee372349c,14,39),(0x623515b1e7b332b67d8854,14,40),(0x7190a903b0ea534f6fd3c0,15,16),(0x57b80a4215cdac47756ac4,15,22),(0x1bd2a76baa315882a5cfcd0,16,24),(0x1017c8da69b5dd9bf09fda4,16,26),(0x271784d26b1153eeec18510,16,58),(0x9e24d13b715505f93545cc,17,18),(0xb3dec331bac67b1c8b2e00,18,33),(0x562cd22e99ca9c33d4148d4,18,46),(0x1e7e518651edcdacaaf4ae6,19,46),(0xe06c6e4eb998f5d611570,20,59),(0x825fe54f3f208ccba961ea4,22,46),(0x6cb398d846f1dfa331e9ba,22,58),(0x4ce772b7082d7454925f318,22,59),(0x241f51f55199720323117de,23,54),(0x172d352ad03b1c375b2e654,24,35),(0x21e3a4f1f953c187436ba56,24,59),(0x1bed04a49996811a799a4c4,25,29),(0x694063001dda9ddc960f184,25,53),(0x5276590d008b96d13deffdc,26,35),(0x5e086cff7e9a044f9d8b9ac,26,54),(0x68f9d6e47aaa79695f467a,27,44),(0x147ffb27d7d740e55d774a4,27,59),(0x3ca8a0f0c286ee8e01990be,28,46),(0x29a4b6d713e0e7d4b8c0c54,29,29),(0x223c618be4de2f819912954,29,51),(0xa7001383427a7c0981fa8,29,56),(0x1c8384601ae8e63440ab788,31,31),(0xa7f694efc1cb61d29b9724,31,32),(0xbe1e2ae8cce245906db40,31,39),(0x272a983b58810ddf102658,31,40),(0x256642e1f49c72206fa0d0,31,44),(0x7ee76d1b4a4e11389d4e3e,33,55),(0x8301f9d486fbc679c804dd8,33,58),(0x2cfb471fcb0e645c72987c4,36,38),(0x2016844ddb687c94e00f517,38,43),(0x248e565cc2cd3eea14cdcc0,38,44),(0x2a00d395f1b248c5a36b8a2,38,54),(0xd204a13b829a27b5f63f94,38,58),(0x25ba56d73d428a1ae7239eb,38,59),(0x2e493180c048a610e550081,38,60),(0x47aad8d198fd7c8fa7870,39,43),(0x3616a3347eda2b961b2bb1,39,46),(0x4e629056440e93e0d431eb,39,52),(0x3f6f1e76c0354d53a0701,39,58),(0x15c04fd705a99d59ca0eaed,40,45),(0x1c8a35c12bfb1a91b9bc2d,40,47),(0x935176934727a7700d45c9,40,58),(0x797fa10a657ff5fa11bba9,40,59),(0xc5533e4fd1509f00c4b112,41,53),(0xe26b3c9d03065a39911ae9,41,54),(0x14f57abad4125a10db48b90,42,43),(0x14ece6d4b198916f7f84f85,42,46),(0x1646e61db23fde858650577,42,47),(0x445a3f9d3d8de0f58f3a91,42,52),(0xc522e5e4fc27836a2a0d9,42,56),(0x98ddc1349a6e99c08bd533,42,59),(0xed012402aed5a3a4193cac3,47,47),(0xd6696e6b8cbf84d6d9717f,58,58)]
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
theorem conclusion : AffineWireTree.Solves t7385 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7385

namespace W113Vega13.C00.N7386
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7386
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7386.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x68551c3341e8a3f20,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013c02]⟩,⟨2,0x739ce9ca294567c18,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13302013c020304]⟩,⟨2,0xdb8246afc74ce5ac,0x1101001210011,[.raw 2 0x177ddf5 10 0x136020b020106012f02]⟩,⟨2,0x87c7a23a3a0262f26,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5d99eff9b4b06c61a,0x1000120111100,[.raw 2 0x1fdf55f 19 0x13a01340131012f012e012b0224020f012c02]⟩,⟨2,0x95f22d76da54ed3e,0x1001010200110,[.raw 2 0x1f77fd7 21 0x13202053c053b0a3a052b14240a23081c02191911]⟩,⟨2,0xa8b017917e1d0aa8,0x1001010100120,[.raw 2 0x1f777df 8 0x132020137020004]⟩,⟨2,0x9abb29b116dd249c6,0x1001010101120,[.raw 2 0x1f7775f 10 0x1310201380137012d06]⟩,⟨2,0xbd8851d90f5e9423a,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020136020b020106]⟩,⟨2,0x652e37d59e479b6,0x1001010120001,[.raw 2 0x1f777fd 17 0x12d020a370532042102200218020e0f0d]⟩,⟨2,0x11ba6eda3dc162372,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x32f2e075e38eabe58,0x101101210000,[.raw 2 0x375ddff 14 0x133012c012b06013b020c020006]⟩,⟨2,0x3e04852c1526e7b9c,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0x10191f0e87a2e92f2,0x1001010120100,[.raw 2 0x1f777df 8 0x134020137020004]⟩,⟨2,0x56dba0c5a5d679742,0x1001010121100,[.raw 2 0x1f7775f 12 0x13402030401380137012d06]⟩,⟨2,0x5686ec27a2e45222e,0x110101010021,[.raw 2 0x35dddfd 10 0x1380137012d06013102]⟩,⟨2,0x24ac7ab5f6259db80,0x110101211001,[.raw 2 0x35ddd7d 21 0x53c053b0a3a052b14240a23081c02191911013202]⟩,⟨2,0xdcd6f11dab6c34fa,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x74e522f9de5b237c0,0x111021000011,[.raw 2 0x357dff5 19 0x12c02013a01340131012f012e012b0224020f]⟩,⟨2,0xf1f7410d92b7a5a,0x1010010201111,[.raw 2 0x1df7f55 14 0x13b020c0200060133012c012b06]⟩,⟨2,0x196fbddc39e33134,0x1010101210,[.raw 2 0x3f77777 10 0x13502013a0138013406]⟩,⟨2,0x222be5f466f65be2,0x110010201110,[.raw 2 0x35f7f57 27 0x13b020b040a380a360a33052d0a24021d02180217021602121915]⟩,⟨2,0x55a109212dd15f436,0x110012000111,[.raw 2 0x35f7fd5 6 0x13c02013002]⟩,⟨2,0x522139392bf777278,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7386.length) := [(0x1c6a617e1cfdf2cc38,3,26),(0xaffac42389ae2448,13,53),(0xda9315a4d0435d0ac,14,31),(0x193183d85689d50c2e,14,44),(0x114f66d628c5b9deae,15,58),(0x11907b14a24689f98,16,22),(0x105156ed5b7a663818,16,24),(0x2073f0f9aaf15642a6,16,49),(0xbd3928ccce1bf665a,16,53),(0x5bd453d4a12bf448c,16,54),(0xfdad0de5dd240878c,16,57),(0x1208b1be7f2d080d2c,17,36),(0xd3fea256daf41749e,17,50),(0xf983174a1909ed6,18,38),(0x963ade89056cff60,18,40),(0x15b494dea7e3d0eaa8,18,43),(0x158e2359375ab36a8,18,51),(0x3fbe07d43d89e2e4c4,18,54),(0x2bb5caf116d552f06a,18,55),(0x6e4419a4c563fd842,18,59),(0x1165b70e7667ba03be,19,43),(0x5816c9a2441a98498,19,45),(0xff6e1920ddcf70418,19,50),(0x1fc5c0c029b62b23a2,20,54),(0xac350a147adb75034,20,58),(0x6aa29779f5f96b7d4,22,36),(0x32a135c73c472b418,22,55),(0xa2fdcb1bb1ba87b38,22,58),(0x80340f4bfb96d78f6,22,59),(0x78eb8586bb7f401f4,24,34),(0x7ea1d5ae8ea576a10,24,43),(0x321fc6f2d0ee1155ce,24,54),(0xa994ea25451282424,24,58),(0x388e9fcec1dd0ce8f4,24,59),(0xf856c20bdf69c2b8,25,29),(0xc3450e4f6c028c18e,25,45),(0x7546d2cc44723a798,25,53),(0x975bda9bd65233292,26,43),(0xa77393279091e97a8,26,45),(0x381dee4dda8f38a76,26,49),(0x5524556a7e997a426,26,58),(0x59aaa0c087b45b4d4c,29,36),(0x742eee30ac55ff54,29,38),(0x95552b307e483be,29,40),(0x177a6c2d10e97b2634,29,51),(0xcc79c7858737c813e,29,55),(0xf50519676e8c2beb4,29,59),(0xd1dbe0ac01d5e37bc,29,60),(0x1e8f86297b5b2c66c,30,53),(0x14a3e675a2b02622c8,31,43),(0xa3ffda0d816b3753c,31,53),(0x456579cd1768d8cc2,31,58),(0xb8f04ffaa82666fb8,32,36),(0x2f995638b6d9292f10,33,36),(0xe362b3b299be691e,33,58),(0x59e51c28ebaa9316dc,36,57),(0xb85c4f91c37ff94,38,56),(0x67270c835df159ac,39,47),(0x812259eab21c8e42,39,53),(0x1fc94f4302e72ff7f,42,43),(0x100451d3a835e5a7e7,43,43),(0x67079964bcf1206e1,44,46),(0x181bf6eb15830a7298,44,54),(0x1649e9efdf36680bc9,45,45),(0x52c196e5813487a9c4,47,47),(0x4c9ad06971e2140bbb,50,54),(0xf0812be24582cfc8b,58,58)]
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
theorem conclusion : AffineWireTree.Solves t7386 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7386

namespace W113Vega13.C00.N7387
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7387
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7387.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x10932f833add568d4d8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x66d1cf7867a86d0960,0x1000120111100,[.raw 2 0x1fdf55f 19 0x13a01340131012f012e012b0224020f012c02]⟩,⟨2,0x3720bd9f5e285aa6f4,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0139013506012c02]⟩,⟨2,0x8920766713f163e77c,0x100100121100,[.raw 2 0x37df75f 23 0x12b020539053705360a2f0f2e021d0216020e040d1413]⟩,⟨2,0x46cb3716b4b24ed30,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020136020b020106]⟩,⟨2,0x12954df738b25d8610c,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0xdf258eae16fd4d2078,0x10210101100,[.raw 2 0x3df775f 8 0x12f02013b020104]⟩,⟨2,0x3e627ae6837849b92a,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x675a79ad8d960c0886,0x110101011021,[.raw 2 0x35ddd7d 8 0x137020004013202]⟩,⟨2,0xb74da203d3baf1a2,0x110101211001,[.raw 2 0x35ddd7d 31 0xa3a05370536052f052d052b0128462450230a21041f021d101c501b013202]⟩,⟨2,0x8bc60864ea1c9f4c48,0x1001010100120,[.raw 2 0x1f777df 8 0x132020137020004]⟩,⟨2,0xf9a4040cba5d94854c,0x1001010101120,[.raw 2 0x1f7775f 10 0x1310201380137012d06]⟩,⟨2,0xad584327db3b0d620e,0x101201010011,[.raw 2 0x377ddf5 16 0x13b013801370135012d0a012f020c04]⟩,⟨2,0x495cbe3fb6099f49c6,0x110101010021,[.raw 2 0x35dddfd 10 0x1380137012d06013102]⟩,⟨2,0x21613b880eee78466,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c02013b0139013506]⟩,⟨2,0x7c19a831770e4b46bc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xa64f053ae6b861da50,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x4b246ff1168776c40a,0x1101201010001,[.raw 2 0x177ddfd 25 0x13b020537053505320f2f0a240221021d0219021602101415]⟩,⟨2,0x7edd476a851c935122,0x1001001210001,[.raw 2 0x1f7ddfd 29 0x1360219350f2f0f2c192b01290621041f041e041d04161010040f4b19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7387.length) := [(0x44d171c2440c9f45c38,3,26),(0x6cb84624c14168cbf6,3,39),(0x2e78a8e8973471bc244,13,58),(0xc22fda5232a9147ee4,14,31),(0x3c959299fc8a171f92c,14,36),(0x225380ca45c0407e386,14,44),(0x4077c0a0b322f2d0ebc,16,43),(0x17c95e7caae92bebc6e,16,49),(0x3d0e6dd5a7f37826d20,16,52),(0x35de12c394e82882732,17,54),(0x45fd7dda6a3b4acc340,18,46),(0xf1980f3980e63308da,18,52),(0x2251ae5ba242ee8ec64,19,59),(0x539a04912667ad802,21,59),(0x2ad4dfd28491973ea3a,22,49),(0x1b1190936bde04b5a6,22,55),(0x2c8f8d7071154e3b752,22,59),(0x2046d06d624fe3c6306,23,53),(0x333914005597b2144e,25,43),(0x6688d97b15a4d0412c,25,53),(0x1673be4edb5c4f8221c,25,54),(0x242cbbeaa6893c5c612,26,54),(0x19f5df1d2f14320727a,26,58),(0x22092ad4fa60b17215a,27,54),(0x635dd3aedbe9356264,28,54),(0xda11d55f4e408a762c,29,36),(0x143d99e4c3b0a6c24d0,29,51),(0x68c4c30001bbd364c4,29,54),(0x280562dd2ea867a8114,29,55),(0x223fec3a4fc0fcddea6,29,59),(0x14b4361d461c8121160,30,53),(0x4954349b1b17cb9bba2,31,43),(0x1c9d1106ca85a504cce,31,56),(0xb2bcea6c4f6d69400a,31,58),(0x20924f4eaa581d96e4a,32,53),(0x31aaf8cf54aefbb0d8,32,54),(0x1c2179b6d1cda17fc70,32,59),(0x34a80aeaaafbd351f8a,33,53),(0x2c28fd88eb87afa76a4,33,58),(0x168208a7b68035f915a,33,59),(0x69d617df2a4fabef996,34,46),(0x8a9d6b196405557df8,36,38),(0x13ca8758bb6c986fa44,36,52),(0xfe6c4a05186d7d28ba0,36,57),(0x37503510fba8c9e07,38,44),(0x47d40e8a2c610b4d73,38,53),(0x51ab9f5427ea3b28de,38,58),(0x97ab7b6e13f5eeb7,39,46),(0x629f82c9a83f37cfe,39,52),(0xc081e90c37fbdd741,39,53),(0x2b4f4db8ac966def7,39,55),(0x2ebc3c74e4cce8991c,40,45),(0x38f98c9072bd29bf29,40,47),(0xd75cbd1def0559750,40,55),(0x2ccad5c4ec7ec30336,40,58),(0x641617b171a117cf4e,41,53),(0x174627237e18c15942,41,59),(0x8d5ca1a8f47faeee915,43,43),(0x351a6c00c72f0d2273,43,50),(0xddb701ce96cc8d2e3e1,43,54),(0x5ea7f3393f5382b0ecb,44,46),(0x6781fef11e8a664cde5,44,52),(0x381c0d0209838dca233,46,56),(0x461c475faf42dc7399c,47,47),(0x604932a1640e27905c6,47,51),(0x3a4af0ed6d33c0c6b0,47,55),(0xb36fac2ab2d50c8852f,52,54),(0x171679a998949552667,54,54),(0x510821c1d94f5963286,55,59),(0x23940d4ebb72c3d200,56,56),(0x3161bace5a77856f3ab,56,59),(0x33aa920293c1d7b4d99,57,59),(0x19403420092c6eb1796,58,58)]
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
theorem conclusion : AffineWireTree.Solves t7387 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7387

namespace W113Vega13.C00.N7391
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7391.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3410df8c912cb0912,0x1101201010011,[.raw 2 0x177ddf5 14 0x13d013801370132012d0a012f02]⟩,⟨2,0x417bcdf65c9f2f7e1e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2bb97c23b2364ab656,0x1000120110100,[.raw 2 0x1fdf5df 12 0x13b012f012e06012c020304]⟩,⟨2,0x5179c2126a90a1f856,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13d013a013906012c02]⟩,⟨2,0x768192ba778023d934,0x100100121100,[.raw 2 0x37df75f 23 0x12b020539053705360a2f0f2e021d0216020e040d1413]⟩,⟨2,0xe19d888071dfb673c6,0x1001010100120,[.raw 2 0x1f777df 8 0x132020137020004]⟩,⟨2,0x40752df3d496e6a0e,0x1001010101120,[.raw 2 0x1f7775f 10 0x1310201380137012d06]⟩,⟨2,0x7f4efd7fdbc163222,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x11ddddf543b6b493f8,0x10110201100,[.raw 2 0x3dd7f5f 17 0x12f02013d013b0136012c02230401020d]⟩,⟨2,0x6b8b57846349e50a58,0x10210101100,[.raw 2 0x3df775f 14 0x12f02013d013801370132012d0a]⟩,⟨2,0x6cbd7bd4e8788ae1cc,0x101201010011,[.raw 2 0x377ddf5 16 0x13d013a01380137012d0a012f020c04]⟩,⟨2,0x872aff139ba3ad5606,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0x697bf6e4c9ec19b1b6,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x325592b11fbd4e898e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x39bb0b24397a306fe6,0x110101011021,[.raw 2 0x35ddd7d 8 0x137020004013202]⟩,⟨2,0x1ce16e2ffc072631ee,0x110101010021,[.raw 2 0x35dddfd 10 0x1380137012d06013102]⟩,⟨2,0x45ccc5a9f00072faf0,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x136020a3a19350f2f0f2c0f2b01290a21041f041c1410040f4b17]⟩,⟨2,0x12d05cb07c24aaf714,0x1102101011001,[.raw 2 0x17ddd7d 10 0x13d02013a0139012c06]⟩,⟨2,0x6beb2c5b327126abe,0x1101201011001,[.raw 2 0x177dd7d 12 0x13d02013a0139012c022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7391.length) := [(0x53a261637715ff9154,3,13),(0xdfc3f2995b4322341c,3,14),(0x14fa8cfc69768111b94,3,24),(0xa89895c7ee44555ab0,3,26),(0x2d8289a0be8a2ea2e4,3,38),(0xcf8e0a2071980d69a,3,41),(0x18713ed05a363d1ec10,12,22),(0x3ecef2e0fedaec83ef8,14,36),(0x166b29b9976275d4c0a,14,44),(0x40fc99e1d0a35be38e,14,55),(0xaa245fc6e754f1e704,14,60),(0x979c689a322a28bc28,16,49),(0x1557cf3ef3f042e6176,16,52),(0x26a35fde0caf73e9f48,17,36),(0x1e8d6c7965cf10c5ff4,17,54),(0x112362b1efd75a70570,18,46),(0x1e2d993bd9e99412ab6,18,52),(0x121aa1620027b57262,18,58),(0x8440190acfb55c0522,18,61),(0x162e514bfcef4977ce2,19,58),(0xdcd7fd06a0fe109278,19,61),(0x2eab0bf21c7ba8f362,20,55),(0xceb95179c4a727a802,22,50),(0x1c22a065111a4150464,22,61),(0x18a93001c75a84ca76c,24,36),(0x2efde932e08596466,24,39),(0x56bea6938a7403b1de,24,47),(0x104b2d959c193cd01a,24,55),(0x120378643c356fd3838,25,54),(0x11061d77bb0bd97a30e,26,54),(0x1bf7f10a138b083a0ba,27,54),(0x9e3599dcd4dccabcfe,28,58),(0x961d03486e23359d24,28,61),(0x130c3d1a6a376ef3f08,29,36),(0x883babe0a9bdecf524,29,54),(0x15a52f94e47cac6c96c,29,55),(0x8b8d3731739eddebb6,29,61),(0x810456d8f1340e0c1a,30,58),(0x1d428a69065614c600c,31,43),(0x30b4cd286f36a49536,31,56),(0x95d3ab0556320dc490,32,58),(0xcc4ce36f17df912f18,33,36),(0x2d0109641c27854eb6a,33,61),(0x43a48b0855d0147b07e,34,46),(0x9bc04fdcf4258e542,36,38),(0x1129667645f3f031f7e,36,43),(0x485d27741e95ddcc2b8,36,57),(0xba0241630e81a170c,38,44),(0x927027aa97aa41dff,39,45),(0x8cb72a418e4996c72,39,47),(0x927027aa97aa41dff,39,55),(0xeed5828f8c37a4e62,39,58),(0xef24daf07ecaec51c,39,61),(0x298ef12e3dbb5f3c2e,40,45),(0x327c0e98b855b3353,40,47),(0x11424c7ab17f1f0873,40,55),(0x55e4fe26a762c00b75,43,43),(0x239c667edac73e68634,43,54),(0x405baa234ac980ac3d9,43,59),(0x310a1aa2d612b0b5a09,43,60),(0x468aa8315a7d4f43fd6,44,46),(0x10a1d36329f1319819f,46,56),(0x3881ca387789c45b824,47,47),(0x1e1540c9a76496a758c,47,51),(0x3d316b91feeaef36494,52,54),(0xade79a0f1a1bfe6130,53,53),(0x15d3774f5ad3cf9a0b2,53,58),(0x933ff6f7d6a5e3c351,54,54),(0x57bed6f2a831fd8b7a6,55,61),(0x6fd0d2e4b2870c04a9,56,56),(0x1a7cefccf1c63a63056,56,58),(0x1e0bf65b871994731d,56,61),(0xf2a706a7d60791d987,60,60)]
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
theorem conclusion : AffineWireTree.Solves t7391 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7391

namespace W113Vega13.C00.N7393
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7393
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7393.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x9188a42c063ce8cc04,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13302013e020304]⟩,⟨2,0x1bbcd53f88e25912d2,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013e02]⟩,⟨2,0x5db40ac9fc1a484b60,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x544c83b9fe6e0bbde6,0x1001010101120,[.raw 2 0x1f7775f 10 0x1310201380137012d06]⟩,⟨2,0x6635520b428e19a0f4,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020136020b020106]⟩,⟨2,0x3fa2ed759043f097cc,0x1001010120100,[.raw 2 0x1f777df 8 0x134020137020004]⟩,⟨2,0x27c04f5a6ffa09b298,0x1001010121100,[.raw 2 0x1f7775f 12 0x13402030401380137012d06]⟩,⟨2,0xe9ab58f8b6851a55e,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020306012c02]⟩,⟨2,0x1c812a27d2a2604bc2,0x1001010120001,[.raw 2 0x1f777fd 17 0x12d020a370532042102200218020e0f0d]⟩,⟨2,0x14fddee75c25545236,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0x3c74f46be39473b818,0x110101010021,[.raw 2 0x35dddfd 10 0x1380137012d06013102]⟩,⟨2,0x440a148932c3e57f4,0x1101001210011,[.raw 2 0x177ddf5 10 0x136020b020106012f02]⟩,⟨2,0x2c5f67a9e9750b06ac,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201340224020306]⟩,⟨2,0x3f121b16b66f1c0efa,0x1111021000011,[.raw 2 0x157dff5 12 0x12c020c04012f012e012b06]⟩,⟨2,0xbffb1f641ca4582fa,0x110101210001,[.raw 2 0x35dddfd 23 0x323d4b3819373236192d322b012904280a216413013102]⟩,⟨2,0x83d1b9237fc074ab4,0x110101211001,[.raw 2 0x35ddd7d 27 0xf3d05380a370a360a2b01280421021f021604120a001917013202]⟩,⟨2,0x2d8c8455a1a2fd1d8a,0x110101000112,[.raw 2 0x35ddfd7 8 0x13802012d020304]⟩,⟨2,0x18ffacfe693c2a256a,0x1010120101100,[.raw 2 0x1ddf75f 12 0x12f020c04012e012c012b06]⟩,⟨2,0x1bc2eb407f87063590,0x1010010201111,[.raw 2 0x1df7f55 16 0x13d020c02030200080133012c012b06]⟩,⟨2,0x4438d281592bae43e,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x77310052ad81dbc7a,0x110110201110,[.raw 2 0x35d7f57 32 0x7d3d01fa357d2b0529641f101e3a1d3a1c081b101a01a6103a0f05ad19013602]⟩,⟨2,0x22e7e71be890636a88,0x110012000111,[.raw 2 0x35f7fd5 6 0x13e02013002]⟩,⟨2,0x579a706fc1811506c,0x110010201110,[.raw 2 0x35f7f57 29 0x13d020b0203060a380a360a33052d0a24021d02180217021602121915]⟩,⟨2,0x5c11aa58e80f2cde0,0x110010201111,[.raw 2 0x35f7f55 10 0x13e0222020306013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7393.length) := [(0x24f567feefee1610ebc,3,26),(0x4a2e39635ca026d43e,3,40),(0xa568ca7b6d4733c88c,14,31),(0xac95cbd3a1adb6714c,14,44),(0x5de59e541528562ed0,14,45),(0xb405c67182e6b2cf4,16,22),(0x726d55920560c39fec,16,24),(0x7769b2065b5c70e5e4,16,43),(0x11a0463f21ea0276a1c,16,49),(0x84096a6c8514519bba,16,54),(0x4407a7ec089362a13a,16,57),(0xc1538fc43caa71a7aa,18,43),(0x502c1f4db1a115d20e,18,45),(0x140bcb976124ee30858,18,51),(0x181048a4db0cc24be78,18,54),(0x142b04893ed247ca5e2,18,55),(0xa0e275f3451c8d79a,18,58),(0x41943713929cb672d2,18,61),(0x7f55e30858d5f2ab5e,19,43),(0x38badeb04d11b75526,19,58),(0x4477cc464953b846cc,19,59),(0x2b9dc27961ddb6e57e,20,43),(0xe62444e31fe33d2e22,20,54),(0x2f607c3ae375de9780,20,55),(0x1955a817d418c98d74,20,59),(0xac57a6b65855a93008,22,36),(0x9f66e99f315c4f1c4,22,45),(0x930c4856f07863cfb6,22,55),(0x4fdb9a7705d5e7d9e4,22,59),(0x4408cb704b638b0ede,22,60),(0x48deff7d9d2f96d4b4,24,35),(0x5f0e19f409cc7f20,24,40),(0x175ced43bd864870a36,24,54),(0x2087c4f981442c0f0d4,24,61),(0x20450b8f9409c59afc,25,45),(0x56e391172237021ebc,25,58),(0xf0b3c5e0f900077d9a,26,45),(0x3986221f102045a69d4,29,36),(0x291938fdef2380966,29,39),(0x5be6de8cfff64d970,29,40),(0x2a4e76df3a8431ca6c,29,47),(0xa19562cf5b03609984,29,54),(0x1029f64f1b8077864ec,29,55),(0xc7ee1f9b0fa35cb844,29,61),(0xade4d39482d7b964b4,29,62),(0x64d8384fa50b9cc96,30,58),(0xf6403148dab1882448,31,43),(0xe2c0f73d1a9b63964,32,36),(0x28f79508acb5f7608c,32,58),(0x7068de9f73926df83c,33,36),(0xc896b3763f717c1ed0,35,58),(0x596b6f8e4d18642f7ec,36,57),(0x956ce503eb5c3c85b,39,58),(0xf5cf127497a4fa7b6,40,45),(0x333abc84197c1bc9e,42,43),(0x3b5af98b28cd0f715,42,58),(0x23f755d48facde2ee4,43,56),(0x4e6587a98e3f11898a,44,54),(0x9fe77b61ba5a231bd4,45,45),(0x2d6f0c9c0908bd5b59,45,54),(0x3b8d26fbf8dff0eadf3,47,47),(0x4c59c15d3bfed72540,47,57),(0x129ed16c8315b40aec9,49,49),(0x2d5f1cf43e820fd14e4,50,54),(0x514f52560edd94f1e4,54,58),(0xf52d7a1fe075afa19b,56,61),(0x1090c0a2cc451d8f542,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t7393 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7393

namespace W113Vega13.C00.N7394
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7394
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7394.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x235ff3614e5aca1827c9704,0x1002100111000,[.raw 2 0x1fdf57f 19 0x13e020535052d052c02210220021b040e0f0f]⟩,⟨2,0x5f5141c215277794d68272,0x1001200111000,[.raw 2 0x1f7f57f 24 0x13e02193d193b7d386434192e04290128641f0a1b029313]⟩,⟨2,0x257dda5b63436b4098a97b8,0x1001210110000,[.raw 2 0x1f775ff 14 0x13e0134012c0224080138020304]⟩,⟨2,0x5f4fb9d4474b3a08682a588,0x120111100,[.raw 2 0x3fdf55f 12 0x12f012e012b06012c020c04]⟩,⟨2,0x5b9f9104bf6a47add3fe9d8,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0x4082049da985776667df9c0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xfda2a1f297297c9a3c3b80,0x1200100110100,[.raw 2 0x1fdf5df 8 0x13b02012c020304]⟩,⟨2,0xafe6dc1a4c2300750f9c14,0x1001010120001,[.raw 2 0x1f777fd 17 0x12d020a370532042102200218020e0f0d]⟩,⟨2,0x883b6fc2e1d8b03f8b1bfea,0x1001100211000,[.raw 2 0x1f5fd7f 33 0x13e023c3d193b3c2d192c232b052a02ac2318211820481f18190c0e0e0d01f01b]⟩,⟨2,0xb6764a1c1843f33dcd454,0x1001010110200,[.raw 2 0x1f775ff 8 0x134020138020304]⟩,⟨2,0x2ad663985da25d52839701a,0x101201010011,[.raw 2 0x377ddf5 16 0x13e0138012e012c012b0a012f020c04]⟩,⟨2,0x40c0c731cf6748308819bfe,0x1001010100120,[.raw 2 0x1f777df 8 0x132020137020004]⟩,⟨2,0x18005379def1f139c1a6c1e,0x1001010110020,[.raw 2 0x1f775ff 12 0x1370132012d060138020304]⟩,⟨2,0x14c53ac73b4a54122a4b8b0,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020136020b020106]⟩,⟨2,0x2b9e8d8bf82b213cdfe095e,0x100200111100,[.raw 2 0x37ff55f 25 0x12b02193e0a38053705360f2f0f2e0f2c1e240216080e1415]⟩,⟨2,0x2804af06f35e50d92ad371a,0x1001010120100,[.raw 2 0x1f777df 8 0x134020137020004]⟩,⟨2,0x14aaa38bdf7d5a116da243a,0x112011000011,[.raw 2 0x35f5ff5 23 0x12c020f3e0539053805360535052b02210418040e1413]⟩,⟨2,0x4f00b562a48c62c1058d2e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x49db77ac574c5d3f58ae272,0x110201000111,[.raw 2 0x35fdfd5 8 0x13802013e020704]⟩,⟨2,0x1251e597a56a8621819df98,0x110101020110,[.raw 2 0x35ddfd7 12 0x1380137013406012d020304]⟩,⟨2,0xac88e3bef12b502ec4af7c,0x1001001210001,[.raw 2 0x1f7ddfd 32 0x136027d3d01fa357d2b0529641f101e3a1d3a1c081b101a01a6103a0f05ad19]⟩,⟨2,0x11b2eaca7f05e0fc45544ae,0x101021010011,[.raw 2 0x377ddf5 12 0x12e012c012b06012f020c04]⟩,⟨2,0x3e32a9a0ed8e875787d9d94,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x12e02012f020b04]⟩,⟨2,0x29b5ffbed2cfabe6779ecba,0x100101210001,[.raw 2 0x37dddfd 34 0x136012c012b022408193e193d6439193764351931042701263c160a0e280d029317]⟩,⟨2,0x1ea6b69b8cbfa0317f1068a,0x10010101120,[.raw 2 0x3df775f 14 0x13d020304013e0138012e020b08]⟩,⟨2,0x3cd932a55976e941b9df028,0x110211000111,[.raw 2 0x35f5fd5 24 0x193d193b7d386434192e04290128641f0a1b029313013e02]⟩,⟨2,0x186a6809db47e8794231806,0x110100101120,[.raw 2 0x35df75f 14 0x13e013d0138020b02030a012e02]⟩,⟨2,0x1c52831b00eac42b9879ce0,0x1010010100120,[.raw 2 0x1df77df 18 0x13d020c04013e0138012e012c012b02030c]⟩,⟨2,0xaa2a584b5999b05db8a474,0x110110200110,[.raw 2 0x35d7fd7 28 0x7d3d193b193a642b042901280a1f0a1d281b321001fa150136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7394.length) := [(0x5c918875ded4041f0f7806,3,41),(0x1f12ee0fd5328e239b3b964,13,13),(0xa37fae6ccbdf0eb19ac1f40,13,14),(0x20a3e513130ca5da67b1350,13,18),(0x4fd0901c430f6c127eb58a,13,40),(0x39146c50e7bf162c6a8565c,13,44),(0x6fa3ac6801794f6ca22f4e4,14,14),(0xb2721d46564e390d45d1d0,14,39),(0x48ec6441e30d9adb29c36c,14,40),(0x16a6072f46b3d716479e314,14,60),(0x2907771c57bb54516296e7c,15,16),(0x17d8385c114fcdfe59d7414,15,22),(0x86846051f12d7c319b5b9ee,15,43),(0x226e6521a10b3f1622e7348,16,60),(0xc64178e14cfc8db36443ac,17,18),(0x4ae7d36bc5e5f935bac17bc,17,54),(0x4198ea8e4f33edcb8286382,17,62),(0x414dcbc2d8b4711f2dac374,18,33),(0x3bf40605a54d815bc4bf7e,18,38),(0x49aa64d725b0163a6702b8,19,33),(0x161d0b508a7f9d2e158ffb0a,20,61),(0x2f2ac5661be4f2250e5b404,22,52),(0x5bd0e91c5fca123c2605a5c,22,60),(0x101bcaa6e59e1bc3238ee40,22,61),(0xd364b2799421583a2b2fc6a,24,61),(0x9890ea7f77179cc3132cc0a,25,53),(0xb4fe48cf0ea465e47c96970,25,54),(0xf63be105bcd29ccb5328974,26,35),(0x51c0abf3972a472b0eb9bb0,26,54),(0x8f5793a65303f50f466bb30,26,59),(0x9e85a5379e79ede065a5300,27,61),(0xa59dd46cb1e24688c4aa972,28,46),(0x3e93e24542d07caade28768,29,29),(0x2150a285b8a0396d783f93c,31,31),(0xa1e1ffa8b5a167d3d0ca00,31,40),(0xba0b7eca5d6aeb1d87166c,31,42),(0x1355267139ad3e9307c3e438,33,55),(0x51671cd69cf5c436f841b22,33,56),(0x244345f7439ab94f1cc5b5a,36,38),(0x11161708b11d5f00a4f0645,38,43),(0x10770e11a74f45882e2f5c8,38,44),(0x1454e8bf6ac97e40d7efd59,38,54),(0x258a39be75b5852e46fa399,38,61),(0x65de3c5b91af4d74c10d8bd,38,62),(0x83e2f19456739cfc89f52b,39,46),(0x4f1b1eb8a6faf3124cd725,39,52),(0x181de6d30f9aeece127251,39,53),(0x2ed7ee18556fc22e58a896,39,60),(0x104859e3fe93a26f8529bc,39,61),(0xbb3b60623eef30433d148,40,44),(0x2d17ccc0cc42944648f493,40,45),(0x211be694525769ac824aa89,40,47),(0x13f6c94a18e3f904f253358,40,52),(0x623befcebd5ffdba2134f5,41,43),(0x45fa9fcc86fd288c9fe63e,41,44),(0x495cb325948d34c73a4629,41,53),(0x35938c28af636f5d80319ce,41,54),(0x3d363ecbd8a20609c7b1a97,42,43),(0x826a08b055f4d7fde33f6c,42,46),(0x2191dca1a9679b79ef969a,42,47),(0xf9d4a3a25b86701483deae,42,58),(0x12d69d810866971a8669b5a,42,61)]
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
theorem conclusion : AffineWireTree.Solves t7394 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7394

namespace W113Vega13.C00.N7395
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7395
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7395.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x260fe420f4a77c62d83dc0,0x2100111000,[.raw 2 0x3fdf57f 24 0x13c020304022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x192e5ed13f1df1d1572a96,0x1001010120001,[.raw 2 0x1f777fd 17 0x12d020a370532042102200218020e0f0d]⟩,⟨2,0x2a914f5ca36b4259f25d48,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0x4fd011eb0d6019a1f97848,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2ea12ae0f61c22cb13e2d8,0x100100121100,[.raw 2 0x37df75f 23 0x12b020539053705360a2f0f2e021d0216020e040d1413]⟩,⟨2,0x4add8c511bbcbc8bec2338,0x2100110000,[.raw 2 0x3fdf5ff 15 0x13c02193101280a210c0e0a031e0b]⟩,⟨2,0x1195d494b85e7364ede1ae,0x1200110000,[.raw 2 0x3f7f5ff 17 0x13c020121011f01170110010e050c050d]⟩,⟨2,0x4d1a4689280c472ed18234,0x1001200110000,[.raw 2 0x1f7f5ff 24 0x13c020c04012a01290128012701261421461f141a01af11]⟩,⟨2,0x3c3aac3a5c60c4b1472fc6,0x1100210000,[.raw 2 0x3f5fdff 23 0x13c020f360a230220061f021a0610020e020d0a030f13]⟩,⟨2,0x33d0576c7c87e4058905fc,0x1001001210001,[.raw 2 0x1f7ddfd 29 0x1360219350f2f0f2c192b01290621041f041e041d04161010040f4b19]⟩,⟨2,0x1b71ca4c31264a4c1705c,0x1001001211001,[.raw 2 0x1f7dd7d 31 0x1360203040a3b3c3a373805373c2f0a2c322b02290a240a221610160d7819]⟩,⟨2,0x4736efa7747998222f554,0x1001100211000,[.raw 2 0x1f5fd7f 34 0x13c020c020306053b193a3238052f192d012a01a0230a20201f0a19080f0c0d6919]⟩,⟨2,0x221b3a82644a1e287d9120,0x1001010110020,[.raw 2 0x1f775ff 12 0x1370132012d060138020304]⟩,⟨2,0x3052600013002c954bfc78,0x101201010011,[.raw 2 0x377ddf5 16 0x13c0138012e020b02030a012f020c04]⟩,⟨2,0x33e85ae5fa152c0bf829da,0x1001010121100,[.raw 2 0x1f7775f 12 0x13402030401380137012d06]⟩,⟨2,0xefdce59ccb354ca73eeba,0x1001010100120,[.raw 2 0x1f777df 8 0x132020137020004]⟩,⟨2,0x2d546c7c9d14087cfd0192,0x1001010101120,[.raw 2 0x1f7775f 10 0x1310201380137012d06]⟩,⟨2,0x4c8bf039beb52c84ea7848,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304012d02]⟩,⟨2,0xe5ac83bba732bab65326a,0x110201000111,[.raw 2 0x35fdfd5 12 0x13802013c020c0207020308]⟩,⟨2,0x1bf28f849ea0dae6522bb4,0x1011211000011,[.raw 2 0x1d75ff5 25 0xf3c05370536052f052e052c061f0216020e280c0a15012b02]⟩,⟨2,0x1af087b2cb16bf11a1e648,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xbba4a081508de0048374e,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02013902]⟩,⟨2,0x5ef61462d438c991416de,0x112011000011,[.raw 2 0x35f5ff5 27 0x12c020f3c0539053805360531052b02210418040e140c1e031417]⟩,⟨2,0x4aca4cf5ffc62c4b0674e,0x1111021000011,[.raw 2 0x157dff5 12 0x12c020c04012f012e012b06]⟩,⟨2,0x1a373e483e3d185d85a3b8,0x1110101210000,[.raw 2 0x15dddff 18 0x13b01370136012f012c020c0c0135020004]⟩,⟨2,0x1627edce64bb35dda227d6,0x101021010011,[.raw 2 0x377ddf5 12 0x12e012c012b06012f020c04]⟩,⟨2,0x1cdf6771afcec5f304943c,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x12e02012f020b04]⟩,⟨2,0xa5b32f7b011ea889e3c1a,0x110120101100,[.raw 2 0x35df75f 8 0x12f020b04012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7395.length) := [(0x2b32f8e56416df15342820,3,38),(0x4da265554c8d067b1d406,3,40),(0x6cb72452f9f0e41ec1ba,12,40),(0x7f900747e9ceb25577e5d8,13,13),(0x57916741d2aa2979fbbefc,13,14),(0x858a15a2e34d421faaf0dc,13,18),(0x298129a4409fae2601c908,13,22),(0x436d25c27927389c1e10,13,39),(0x908b2cb59cf4e91aca0e,13,40),(0x468fe413ac293955b9ee98,13,44),(0x2d41f2344019672530935c,14,14),(0x21070325e36693dacefa14,14,16),(0x9b44fd39c0cefbf5042ae8,15,16),(0x119bdde3255d718a326210,16,22),(0x3c30f23ada40aa0ba68fc8,16,24),(0x83ebead038b0e8d7e7ee4,17,18),(0x1a771b72e44636d7cf981c,18,33),(0x28317281911d015c094ca6,18,43),(0x2b0ab6167569717ce2957c,18,59),(0x3dc439ec850cf61347adc4,19,33),(0xccc12d1addceeb61b7a398,19,54),(0xfaf4a168002a5c9b5fac,21,60),(0x56eddf3a0ed176d226c140,22,25),(0xa54817aafdd8ccfcd965c,23,54),(0x18e2d150568e0f281190e,24,40),(0x26d98bb12a5d73ae88bab2,24,54),(0x1a1d525737ce579d50f31c,25,25),(0x4d9111b10152edf4f29d88,25,29),(0x662c9f9ea4d4465b34e57c,25,53),(0x2f6cba460937cb9c8db7de,25,60),(0x1a72067ff46e551bf86f91c,26,35),(0x813941d26cde70083c36be,26,49),(0x723fc0257f3393c07627b4,26,54),(0x35d876f525a03a51e19b98,26,60),(0x3f30d7e502cfd9a5e5aed8,27,35),(0xca93a3727c29628605322,28,55),(0xb7dbe09a355afbb269fbc,29,32),(0x92db18098c14d293386454,29,55),(0xf98bc11f3c2e484867f0a,30,60),(0x2c119a05018e2b6ce5c528,31,31),(0x288ba3dd0304b180e04f34,31,32),(0x53a44a2639bc5309759bc0,32,33),(0x1067ee345ec560f6ac9a70,33,55),(0x4c7aa846d93d6e6788e6b6,35,38),(0x29457465a5c0e7f521fc,35,39),(0x1aebc5cad729906b2e66b4,36,38),(0x1003e879c43d82aac1b9e4,36,42),(0x2d4d336845f9eb5b00202,38,47),(0x1ee0e4eb24f0b92ed37774,38,54),(0x261152158b8f226e54f20a,38,60),(0x1a93234bbaacd29a48dd2,39,43),(0x501d50413985b5c5d3895,39,52),(0xd1b9f241f1e8c2ec2d1dc,39,55),(0xde3c6f75978b2af3de297,39,58),(0x1d869647ce7ee6123f06e3,40,46),(0x1eb3a79394a6f519179e84,40,47),(0x2e655ed9d8a80c90d32e0,40,57),(0x732dfbacfc8fa350dc9aa,41,46),(0x142947fcad4438b1203372,41,54),(0x1a8e2cac22f58901f5c89f,41,60),(0x434c68bb48a871cd3ebc8,42,47),(0xbf5ea94b2225db2aba661,42,55),(0x144a0c83c69c096f662370,42,58),(0x11548f5e84aee73fc6a38d,47,47)]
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
theorem conclusion : AffineWireTree.Solves t7395 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7395

namespace W113Vega13.C00.N7398
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7398
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7398.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 36 → CachedRows.Data := ![⟨2,0xa2f3803078b9f18d54,0x101201010011,[.raw 2 0x377ddf5 10 0x13d020104012f020c04]⟩,⟨2,0x6cbca82eedbef29ea6,0x100200111100,[.raw 2 0x37ff55f 27 0x12b02053d0f3b05330532052f052d1e24041d0214040e1e0c1417]⟩,⟨2,0x6338187b5919129c4c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4fcf27e544c5a6c4a2,0x100100121100,[.raw 2 0x37df75f 19 0x12b02053b0a39052f0f2e021d0215060d190f]⟩,⟨2,0xc3d70e46d119998f40,0x1100100121100,[.raw 2 0x17df75f 33 0x12b020c040a3c0f3b0f3a05390a380a3705360a2f0a2e142d0221021d060d1e1b]⟩,⟨2,0xdbbd37dc9e2ebe7ff0,0x1100100111200,[.raw 2 0x17df57f 12 0x12b020c04013b0138013406]⟩,⟨2,0x3c748e96dbfd27a382,0x2100111100,[.raw 2 0x3fdf55f 12 0x13d0139013506012c020c04]⟩,⟨2,0x1581300b2a0fc86956,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13d0139013106012c02]⟩,⟨2,0x2b4f5a9ebf37fe0004,0x112101010001,[.raw 2 0x35dddfd 10 0x13d0139012c06013102]⟩,⟨2,0x1572698e91aa516026,0x112101011001,[.raw 2 0x35ddd7d 12 0x13d0139012c020308013202]⟩,⟨2,0x11b55d3c50d21365ca0,0x10210101100,[.raw 2 0x3df775f 10 0x12f02013d020c020106]⟩,⟨2,0xfe37781bc7b481a6c,0x110101010021,[.raw 2 0x35dddfd 10 0x1380137012d06013102]⟩,⟨2,0x3f56902743cb63a414,0x110101011021,[.raw 2 0x35ddd7d 8 0x137020004013202]⟩,⟨2,0x9ab2fb075f6628b53c,0x1010210101100,[.raw 2 0x1df775f 10 0x12f020c04013d020104]⟩,⟨2,0x15f85ea790cdbfe664,0x1010120101100,[.raw 2 0x1ddf75f 12 0x12f020c04012e012c012b06]⟩,⟨2,0x4368cd75f5dd9114ae,0x1110101010021,[.raw 2 0x15dddfd 12 0x1380137012d020c08013502]⟩,⟨2,0x234dc9496dccbb710c,0x101201010001,[.raw 2 0x377ddfd 21 0x13d02053b0a3905320a24021f0219021404101411]⟩,⟨2,0xe5b0ff5d50f6112fc8,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0x132ac4fcfdcec55ef2,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0x35be6b8dabfc5e99be,0x1010200110,[.raw 2 0x3f77fd7 29 0x13a020539053805370a3601280a241423062102120410140c0a001e19]⟩,⟨2,0x18ade432992f6b9eb82,0x1002010100110,[.raw 2 0x1ff77d7 12 0x13202013d0139012c020308]⟩,⟨2,0x1f2284933dcd146764,0x1002010101110,[.raw 2 0x1ff7757 10 0x13102013d0139012c06]⟩,⟨2,0x15b78c8f48e9f5c0882,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x12d02013c0131012c022408]⟩,⟨2,0x11f00bd8720123d6906,0x102101010001,[.raw 2 0x37dddfd 10 0x13d0201390131012c06]⟩,⟨2,0x561d338abd52bf1c12,0x11211000011,[.raw 2 0x3d75ff5 34 0x413d01a53b233346325f2f192e232d012a028e24341d0c141c0e01e119012b020c04]⟩,⟨2,0x21eae0061a6a8de9a2,0x1011011000211,[.raw 2 0x1d75ff5 23 0xa3b0a390a3805360532052f0a2e0218080e1913012b02]⟩,⟨2,0x4181268555dbf25706,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x613e00ab427096116a,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x572b805bbb39ea53d4,0x110110200110,[.raw 2 0x35d7fd7 25 0xa3a0538052d052c0a240220021d0410020f0f130136020304]⟩,⟨2,0x113a996db5ec7ee698,0x110110201110,[.raw 2 0x35d7f57 27 0xa3a19350f2f0f2c0f2b01290a21041f041c1410040f4b17013602]⟩,⟨2,0x3d81748e15dbe935b0,0x110101200110,[.raw 2 0x35ddfd7 21 0xf3a14380a370f36052504200610190f012d020304]⟩,⟨2,0x44d9378181c194e41a,0x1011021001011,[.raw 2 0x1d7df75 14 0x13b020c040134012c012b022408]⟩,⟨2,0x85cca0907b538412fa,0x1002111001,[.raw 2 0x3f7f57d 18 0x13b0136012b06013c0132012c0224020c0a]⟩,⟨2,0x175282e0e1d18fb84c,0x1001211001,[.raw 2 0x3f7dd7d 23 0x13b0136012b06053a0a380533052d0610020f020d0f0f]⟩,⟨2,0x49755634f2b3eafb2c,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x136020a3a19350f2f0f2c0f2b01290a21041f041c1410040f4b17]⟩,⟨2,0x51f1187c3ed502ebd2,0x1110101010201,[.raw 2 0x15dddfd 12 0x13c0138012d020c08013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7398.length) := [(0xbdc70ad30df3f67c84,14,14),(0x173143e97bcf77cae0,14,16),(0x1b0e8bffc2b5dd81270,14,31),(0x9e02ded5678a99f43c,16,24),(0x1092afe3372d052c66a,16,52),(0x549c6881dba034915f6,16,60),(0x314d38ba6a64106f946,17,54),(0x1764e6ad9c5804e2b5e,18,43),(0x1b57d950d025c0c398a,18,46),(0x406d1c7be10a5a0d62,18,52),(0x71e878966d8a2e6255e,18,60),(0x2b6d259bd1f3b3c27cc,19,61),(0x2d1b68e390ef4b6056c,21,54),(0x82b5ddef4f50dd35c54,22,46),(0xc398e0a73ade34884,23,43),(0x6f2e633622a2437564,23,55),(0x350a4b1c825983c3c0c,24,35),(0x261b276c92f8caeab70,24,43),(0x4f9adc6a1592e7ba58e,24,54),(0x2c298d29c2761520044,25,54),(0x120fc3b67c9c2b8f81a,25,55),(0x1c9ee2d98c46dbef418,26,43),(0x102f35bd712c7e57f82,26,49),(0x1181b4198a01d819dba,26,54),(0x3f648b158915fd72f2,28,58),(0x1ced0de25993961919a,28,59),(0x300c28cae2f6b55636,28,61),(0x1c47a90f7e47e772bf4,29,46),(0x33e1d1520b43bef521c,29,55),(0x5ee6780ea6b57a34f6a,29,61),(0x33864695622e6f37380,30,61),(0x726a10d55a5ab21426,33,54),(0x1639b2010f50c86c3ce,33,55),(0x227efd477c97675620,33,61),(0xfddd7b9e2c6433f4d0,36,38),(0x81068202435236711a,36,39),(0xf5bbd2b5d9da13bfa,38,58),(0x454421f76fd63da36,39,46),(0xfcb946afd0305a428,39,47),(0x33bdf23594c9f51f80,39,50),(0x46d5d795f3a255c0b0,39,57),(0x90aefe39ddd94ef879,39,58),(0xae2467b22f8650d2ee,39,59),(0x14637d5b13df8e8326,39,60),(0xdeb991851afe09fac7,40,45),(0x5424902fabaeb46ee5,40,55),(0x2158b33d004536536c,40,58),(0x6b823870e8b2ad0938,40,59),(0x4a65adec46f848f93c,40,60),(0x9f4da2ba7e7dcbfb4,41,61),(0x41f1502377684545f1,42,58),(0x391ec8fd28c7b23cf5,42,60),(0x150cb359b26d110b6f,42,61),(0x8523e5dfc938e79aa8f,47,47),(0x1031af30b2067f85062,51,51),(0x100b3ad3d0f1078fa91,53,53)]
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
theorem conclusion : AffineWireTree.Solves t7398 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7398

namespace W113Vega13.C00.N7399
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7399
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7399.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0xd7f5da3d731f2168c4,0x100100111200,[.raw 2 0x37df57f 23 0x12b020a3b0a390a3805360532052f0a2e0218080e1913]⟩,⟨2,0x3954ba5eefbaa41ec4,0x1100100111200,[.raw 2 0x17df57f 12 0x12b020c04013b0138013406]⟩,⟨2,0xd04d08a7720ea4748c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1362768acc0539f036,0x1001101210000,[.raw 2 0x1f5ddff 12 0x13302013d012c012b020008]⟩,⟨2,0x15b7665998cc117e3c,0x1001010121100,[.raw 2 0x1f7775f 12 0x13402030401380137012d06]⟩,⟨2,0x487101107f26026b0a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020306012c02]⟩,⟨2,0x8e16de81dbcffd9ab0,0x101101210000,[.raw 2 0x375ddff 12 0x133012c012b06013d020004]⟩,⟨2,0x60577389a48eadf58,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x12d02013c0131012c022408]⟩,⟨2,0x1758a4424922ce04d46,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020136020b020106]⟩,⟨2,0x7a45c5764e5e403d04,0x1101211000,[.raw 2 0x3f5dd7f 16 0x13b0133012b06013d0138012d020b08]⟩,⟨2,0x79defa35f754f97c3c,0x1001020111001,[.raw 2 0x1f7f57d 14 0x12d020304013c0132012c022408]⟩,⟨2,0xb5c48d80f950e8902c,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0x12b4814fc46006da2,0x110101211001,[.raw 2 0x35ddd7d 29 0xa3b0f380a370f36052f0f2b03285a246423142216210e1c7319013202]⟩,⟨2,0x4e879aa093e62bf412,0x1001010100120,[.raw 2 0x1f777df 8 0x132020137020004]⟩,⟨2,0x100ef90e2993f8e7102,0x1001010101120,[.raw 2 0x1f7775f 10 0x1310201380137012d06]⟩,⟨2,0x691e6726f0ef129ab4,0x110101010021,[.raw 2 0x35dddfd 10 0x1380137012d06013102]⟩,⟨2,0x34ab9fc4895284149e,0x110101011021,[.raw 2 0x35ddd7d 8 0x137020004013202]⟩,⟨2,0x237bc115ee99758a26,0x1110101011021,[.raw 2 0x15ddd7d 10 0x137020c020006013a02]⟩,⟨2,0x2984d172d3c5426464,0x101101210001,[.raw 2 0x375ddfd 33 0x323a64361933192d192c01962b022a03281e1f281d0a1b0a19141201c81b013d02]⟩,⟨2,0x1427aa5be09a993401e,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201340224020306]⟩,⟨2,0x5d47737982d5c19738,0x110101210001,[.raw 2 0x35dddfd 14 0x13c0136012c022402220a013102]⟩,⟨2,0x3a92c6e2dbccae3320,0x110110200110,[.raw 2 0x35d7fd7 25 0xa3a0538052d052c0a240220021d0410020f0f130136020304]⟩,⟨2,0x13b59f0681057464da,0x110101000112,[.raw 2 0x35ddfd7 8 0x13802012d020304]⟩,⟨2,0x135dc59d89bb0dbc1a,0x110101020110,[.raw 2 0x35ddfd7 12 0x1380137013406012d020304]⟩,⟨2,0x23b9ca8b187c157430,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304012d02]⟩,⟨2,0x1c57f74a74f1569e04,0x110010200111,[.raw 2 0x35f7fd5 14 0x13d0138012d012c012b0a013002]⟩,⟨2,0x137719108581127a0a,0x1110010200111,[.raw 2 0x15f7fd5 16 0x13d0138012d020b08013b0133012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7399.length) := [(0x148ffcbb134f1edacf0,3,16),(0x76069f19c3603fef68,3,22),(0x3f4c58c5ab580f40468,12,22),(0x17e62592422a239444,14,16),(0x197cb346ba232819e70,14,36),(0x1be7f178922eababb06,14,44),(0x362d6e400d7f0f1f47a,14,56),(0xb7b898b098e8ad724a,15,43),(0x8f290d4022c5053dfc,15,59),(0x26a273c7508b6257e76,16,43),(0x595be0aeb8f34c441a0,17,36),(0x98185f5a0df859fb58,18,43),(0x2a688d6a71831a62400,18,45),(0x5397e1b27f345ab9400,18,46),(0x50e7794bf12fb6eb4fe,18,54),(0x12f2f227e8ce4467e24,18,58),(0x72efd1de8644df8f7ba,18,60),(0xe08c0b7483a3b1088c,19,43),(0xda8dd9ea50a97715c4,20,54),(0x585644fbbadbaecce28,22,36),(0x1e841e251925a771572,22,49),(0x51b2212f78d37d5028,23,58),(0x3565e48a49429b20270,24,34),(0x18c79f87a9149b5ed0c,24,36),(0x1eb4502e7c32af9b6ae,24,43),(0x453dafab3ffa7fd2b6c,24,54),(0x1699434639076faae5e,24,55),(0x6b6e944cafbe2c6310a,24,61),(0x9192f20520b194597e,26,43),(0xbb22d5f68da75fa3ae0,29,36),(0x17b616bc3259f3226c6,29,43),(0x1c0b4efaee076280bf6,29,46),(0x12aaed633c305d7b142,29,54),(0x2681bbff7596f5c4396,29,60),(0x168b36679420ec11fe,33,43),(0x30b89ca8ece2940d204,34,45),(0xab8348b8f5da52eb2,36,38),(0x11bde1d1a2d6ee9c618,36,52),(0x24c5e5d07bcb39bc6ee,36,54),(0x11bcbc33edc4678d4190,36,57),(0x44df362b522399389fc,36,60),(0x24d83fdac0f9e27323,38,59),(0x29523834e808cad5d1,39,56),(0x126753ce1eadd8d94,42,43),(0x263a05a1206b710ae6b,43,43),(0x486e38ad51449371aa,45,45),(0x306c6cb1b570db93a0,45,49),(0x2db9fee7665ed18764a,47,47),(0x9d687a8d95b0ab4ae2,47,53),(0x121686ba18139968ae6,47,54),(0x1ed3b17a32f5c8d1ff1,47,56),(0x2c546abddbfe5fb7038,47,57),(0x278984719faf3ee21ba,47,59),(0x13f4ae73916c7108c7f,49,61),(0x2a9b8d5e011bc66328d,51,58),(0x1158f9ec60006b10e2f,52,59),(0x1c1541cd0400d3bdb4c,53,58),(0xcd21432c358e15c7cf4,54,58),(0xb23a85cd44090ad646,56,60),(0x1b96ffd734bc44e420,57,59),(0x1fa2ca00487c7bef46c,58,58),(0x20204ae7d5d7184e565,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xdf7dc7059b2079d96c,![4,0,1,1,2,0,-4,1,-2,-4,2,-1,1]),(0x22bc9565d2d908530,![15,40,-13,4,16,-9,1,-4,-9,-2,-39,26,4])]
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
theorem conclusion : AffineWireTree.Solves t7399 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7399

namespace W113Vega13.C00.N7400
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7400.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x6caa3679e16b6e9c1969e,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x1231ea09c0f5cdce3c2e42,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x287dc002aa0ad01fc5a1e,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b0202933c193b193801fa374b36322f0928012701be150a10140d04a617]⟩,⟨2,0x15a6f51bcd0aa6e08da11d,0x100200111100,[.raw 2 0x37ff55f 23 0x12b02053c0a3b0533052f1424041d0218040e140c0f13]⟩,⟨2,0x94d8386ff983b702c94ea,0x1011011000211,[.raw 2 0x1d75ff5 23 0xa3b0a390a3805360532052f0a2e0218080e1913012b02]⟩,⟨2,0xebdb32011d8fdb23d790,0x1011211000011,[.raw 2 0x1d75ff5 23 0x53c0a3b0533052f1424041d0218040e140c0f13012b02]⟩,⟨2,0x464fdf0098f5af4ad5072,0x11011020011,[.raw 2 0x3d75ff5 16 0x13b013801370134012d0a012b020c04]⟩,⟨2,0x4b1f3163b59386651e76,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x44ced18948609e0b0ca65,0x111021000011,[.raw 2 0x357dff5 12 0x12c02012f012e012b020c08]⟩,⟨2,0x7d65750c398048ef815eb,0x1111021000011,[.raw 2 0x157dff5 12 0x12c020c04012f012e012b06]⟩,⟨2,0xb20dd9581b2271ed0d87,0x1100100112100,[.raw 2 0x17df5df 8 0x12b020c04013b02]⟩,⟨2,0x461e245f49af58e2396b8,0x1001010120100,[.raw 2 0x1f777df 8 0x134020137020004]⟩,⟨2,0x816905999430a2b2f16a0,0x1001010121100,[.raw 2 0x1f7775f 12 0x13402030401380137012d06]⟩,⟨2,0x3e84551e3a9e9029b3b4b,0x101021010011,[.raw 2 0x377ddf5 12 0x12e012c012b06012f020c04]⟩,⟨2,0x4103b6eb90b737472a799,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x9503890c1a180f12d73b2,0x11021001011,[.raw 2 0x3d7df75 10 0x13b0201340224020b06]⟩,⟨2,0x60e23433bffc458dfc1e0,0x11011001021,[.raw 2 0x3d75f7d 16 0x13b02013c013801370134012b020c0c]⟩,⟨2,0xd8b609f12614c0375ce42,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f020f3c0f3714360a31142b1e2304210a130212080e060d3217]⟩,⟨2,0x134b93de513b1f4a0b3dc8,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0xdabfad224ea156ad81cdc,0x1001010100120,[.raw 2 0x1f777df 8 0x132020137020004]⟩,⟨2,0x4cdda766a0dd5dd7bf374,0x1001010101120,[.raw 2 0x1f7775f 10 0x1310201380137012d06]⟩,⟨2,0x812b0991a635034481424,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x3d03aaaa3eb1c1082a810,0x1010101120,[.raw 2 0x3f7775f 12 0x1350201380137012d020c08]⟩,⟨2,0x8d6b8bf4898fb4c638870,0x110101011021,[.raw 2 0x35ddd7d 8 0x137020004013202]⟩,⟨2,0x47f338bd06fc796d1035e,0x110101010021,[.raw 2 0x35dddfd 10 0x1380137012d06013102]⟩,⟨2,0x35050b079fd49f4bf550e,0x110101211001,[.raw 2 0x35ddd7d 25 0xf3c053805370536052f052b01280a23082104201915013202]⟩,⟨2,0x23bf554d09943d860a276,0x110101210001,[.raw 2 0x35dddfd 14 0x136012c012b0224020a0a013102]⟩,⟨2,0x613acc0070a8427275e,0x1110101000211,[.raw 2 0x15ddff5 12 0x138020c04013b0134012b06]⟩,⟨2,0x1362f0fb511950131432c,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7400.length) := [(0x167ec63e73990cb7ac099e,3,38),(0x334b66e764772194b3206e,12,15),(0x29beed7ba3157fab50c2,13,40),(0x148249db36077cf2044602,13,59),(0x10673fb44660a8c7f7eb08,14,14),(0x2e674b5fb2bdf37e5c196c,14,31),(0x9ad5303d4a9104b00af6,14,40),(0x28d50f61cd6f089997a3ea,14,60),(0x2137df94cb8a36e030fbd0,16,24),(0x74d75533479848b4420ac,18,33),(0x101e0731e67bcd1dabf03c,18,43),(0x4f04616a5b1f54c2f1f1ca,18,46),(0x199d4990a83e2aa59feb0,20,36),(0xe35c5d2b87c8d01703632,20,54),(0xd9b5b0710769a6f84623c,21,47),(0x506dd479fc8b61a9cf3402,21,54),(0x4d13cd5a2c16b89d384fc,22,31),(0xf57fbe99e73e49766b1864,22,36),(0x1410046d29889fb619784e,22,46),(0xf28380375732200af938,22,49),(0x1c93aa1dac143584b585b4,22,59),(0x22cd33784c304c86554cf0,23,43),(0x89881fddd1e0073f887c2,23,57),(0x233ac0e6c1f26310d5966,24,39),(0x2a8e9d33452c92df2f50a4,24,47),(0x596767da36e5321ff5a800,24,54),(0x7d40cf23475d9c6a0620a,24,55),(0x7de89f502a82f277cec94,24,60),(0x16709f5875c4edc87ccb84,25,59),(0x5e6fd5d71db8729b38a860,26,60),(0x1680ca9998c4950a55efe0,29,31),(0x9512c311ddea7f7badb5b6,29,36),(0x22b49f6eb3b18abb2ec97,29,40),(0x3e346093baf73a2543ac97,29,46),(0x3b5e0a571d6b918a8af855,29,51),(0x96847b6502a178ffb26bb,29,55),(0xb04e8960b4f83b5cdb348,31,56),(0x3874f0d32b7168c2a3ed30,31,57),(0x172f5932f2d65d7796aa30,32,54),(0x346210f029cf9f67d9e95e,36,57),(0xab40e103c225cbe9d9dc8,38,60),(0x154b9e06b4177d8e6f9ff,39,46),(0x39d0a43c97cad54aab87,39,50),(0x845ff3af7ca738e0af478,39,56),(0x2d59bc89c198c21c743a,39,57),(0x4449444c6877892ac0d53,39,58),(0x2e425957fc150810d28f7,39,59),(0x816e1dcf0b7632459c06,40,43),(0x15c80561423a9ad3c1e56,40,45),(0xe426d1b5f5bf5d44157e,40,59),(0x134d4c54ad251d04c68b9,41,43),(0x5cfcd2a493129491d0f1,42,43),(0x3f572be7ad824454022b1,42,54),(0x13807398a43168b3b1f67,42,58),(0x931383407196e6e7800def,47,47),(0x1f7dc8fc150df01956c398,51,51),(0x2bc1a7752ecf54ca713712,51,56),(0x2b3b28384d2c4524ea91a2,52,60),(0x4e86b6b12571c5d492d8e9,54,58),(0x17c858ea830ba4548abff6,56,58),(0x25062d58d179ebca43f2a8,58,58),(0x560bbb695c174016e2eb2c,58,60),(0x3ead034d8fcc2df2785006,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t7400 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7400

namespace W113Vega13.C00.N7401
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7401
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7401.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x3c1bd8da6e36710d72dd4,0x1010101120,[.raw 2 0x3f7775f 12 0x1350201380137012d020c08]⟩,⟨2,0x35be894d2c74e2e8b96a40,0x1001010100120,[.raw 2 0x1f777df 8 0x132020137020004]⟩,⟨2,0x246f70e6050675c68e6d36,0x101201010011,[.raw 2 0x377ddf5 25 0xa3905360531052b0a240221061d02180a0c0f13012f020c04]⟩,⟨2,0x2753da99403556b5b4bc46,0x1001010121100,[.raw 2 0x1f7775f 12 0x13402030401380137012d06]⟩,⟨2,0x1ca06164e11aa472b3729e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1774ed360a0d42c447258e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1614e5bfdff0e7e427ade,0x1111021000011,[.raw 2 0x157dff5 12 0x12c020c04012f012e012b06]⟩,⟨2,0x6184919e4a2ad7cd985d2,0x101021010011,[.raw 2 0x377ddf5 33 0x37390a3705350a34052f0f2d0f2b0c210220021d061906180c0d411b012f020c04]⟩,⟨2,0x79aca7b7be7edec7469e2,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0x1ea8ab8f9cffea46c1834,0x1001010120001,[.raw 2 0x1f777fd 17 0x12d020a370532042102200218020e0f0d]⟩,⟨2,0x818826fa142320301efca,0x10210101100,[.raw 2 0x3df775f 23 0x12f020a3905360531052b0a240221061d0218280c0f13]⟩,⟨2,0x1004ae496922064d799f06,0x1010120101100,[.raw 2 0x1ddf75f 33 0x12f020c0437390a3705350a34052f0f2d0f2b0c210220021d061906180c0d411b]⟩,⟨2,0x8a41bdde408ff1d004858,0x1001010120100,[.raw 2 0x1f777df 8 0x134020137020004]⟩,⟨2,0x31511b1ba6d8fd18e34e66,0x120111100,[.raw 2 0x3fdf55f 12 0x12f012e012b06012c020c04]⟩,⟨2,0x1a9b30d8ce16f6a19bfc08,0x100101211000,[.raw 2 0x37ddd7f 29 0x13901370136012f012b020c0c1e3819340532052d012916160a0a3c0f]⟩,⟨2,0xbb120421e4403b2b7bc7c,0x11011200011,[.raw 2 0x3d75ff5 44 0x2ac3902933802c53704d836323208cc2f04a62c0129092703f42301c81d02ac1901dc160ac61b012b020c04]⟩,⟨2,0x253ac73addde39ed1b5b1c,0x110101010021,[.raw 2 0x35dddfd 10 0x1380137012d06013102]⟩,⟨2,0x55605cfab2f18687937c8,0x110101011021,[.raw 2 0x35ddd7d 8 0x137020004013202]⟩,⟨2,0xf8b81936a2affe1bd2ad8,0x1110101010021,[.raw 2 0x15dddfd 12 0x1380137012d020c08013502]⟩,⟨2,0xfc230a2ccb475ab38eb9e,0x110101210001,[.raw 2 0x35dddfd 16 0x13801370136012f012d020b0c013102]⟩,⟨2,0x5f7b73cdb087dd9f0c4b4,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304012d02]⟩,⟨2,0x4a90925ecadba515df35e,0x1001012110000,[.raw 2 0x1f775ff 18 0x139013701360134012f020c0c0138020304]⟩,⟨2,0x1423f8d1922e24c448976,0x110101001211,[.raw 2 0x35ddf75 8 0x138020304013402]⟩,⟨2,0x119af065f3cf363bdce344,0x110101001121,[.raw 2 0x35ddf5d 12 0x13802030401370132012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7401.length) := [(0xe320c1a2e138204b52f538,3,13),(0x5fc2e88c17e0530e55df34,3,16),(0x15b42a490e6a50aa0de7a0,3,40),(0x6268ba36e0ef16600944a0,12,26),(0x2ffaa3a65902a39c4c535a,12,38),(0x6c8460b2d39a6b481086fc,13,57),(0x384f7bdc9ca2d8e87c49cc,14,16),(0x1bb2b659c2c7a9450f5c24,14,36),(0x2aa7420fac1399f5804e2,14,40),(0x4b5fb1f161157d6b9c737e,14,55),(0x3d7af11feb37f651aebc24,14,57),(0x476116245126df35949462,15,43),(0x11cc50d707114142e48800,16,24),(0x2a6569e53e958bedda9e0a,17,43),(0x883a78cdb1c7d3488be2c,18,46),(0x21361a7354c87a02e2d5f0,18,52),(0xac55ab4aafafc20ad04584,18,55),(0x131ed2dc18e7fcd078edea,19,43),(0xb00c99b385785078967a82,20,47),(0x245b6a85569dbc707d812,21,47),(0x577e841368ad473a9e2abe,21,57),(0x11d0574c53cb8b52d9f968,22,22),(0x15a194351d4a3dc01c1570,22,46),(0x67d4a2c44fbfbf09cd6dda,22,57),(0x3ba2d10a2686aa3a0bf522,23,43),(0x7907a79b839d22fbb2554,24,47),(0x6bc7e80f51c8ecd1ab6b1c,24,55),(0x8e11e38b156965f121d768,25,43),(0x2394a3c416a97a1e2172b2,25,54),(0xb72fe039a4ffa1eb7322dc,26,54),(0x32d19ea1d381455572665c,26,57),(0x48b8066c63afcb6f6cd59c,28,57),(0x13a1a1555c3f2759b97bd0,29,29),(0x63c2a03eeaee7b62b85ff8,29,36),(0x493aa6d1844c224b43e92,29,40),(0xa502e94f42902567559ca,29,46),(0x5d9bbb2c0fe23b348aa6,29,47),(0x72e008a45b1e1ab5ce3c38,29,51),(0x54a8b7197d475c7e71283a,29,54),(0xb9cd1b2cc95a209786e02a,29,55),(0x437ed387767136daca7748,29,57),(0x2a1d6a52fe3d6c07c8d698,30,43),(0x2b11f38bab2fe6f646b652,31,43),(0x6c2b0ff412765f5215052e,32,47),(0xe17e9a98cc8548d5c1ed6,32,56),(0x565a4e1c3313d2963c790,33,40),(0x5b0da5fd9e598b7e1376ae,33,56),(0x268c0fec50c94717141186,36,38),(0x17c5cfd1da84f8c5a81442,38,47),(0x1813422cc5ecac81c12dc3,38,54),(0x15c7a8e18d723e59e3da10,38,57),(0x32f7b06aae675104133b1,39,50),(0x1dc94ce2fce4fcc7d0383,39,53),(0x51e7a059b974b6a627c27,39,57),(0x519ecf14ee1bc8b212b07,40,45),(0xec64ef36cac1c2a501c04,40,52),(0x87c7fe88d4fa5092b586d,41,47),(0x2a8c03e6332999e12b476,41,54),(0x1a4d426757e8e7ab2e9ac,41,57),(0x10af0c5d45589d3c9a9de,42,43),(0x1530f4e415cb721e7b8591,42,54),(0x1424ae64977cbd621138591,43,43),(0xa0852157ef9142eabadb76,45,45),(0x2eb4bd808be39ac47c784d,47,52),(0x11805f6fc2e7b0cb8c6699a,50,50),(0x3cb89fa114d5a133909c24,51,51),(0x426f3b8077b7ced101add2,53,54),(0x6ae8fa52c29d9ec309470b,53,57)]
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
theorem conclusion : AffineWireTree.Solves t7401 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7401

namespace W113Vega13.C00.N7403
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7403
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7403.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1c11012,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xecad1ea,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1380134012f022408012c02]⟩,⟨2,0x2b4893c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xbc04469,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x5153237,0x10210101100,[.raw 2 0x3df775f 23 0x12f020f380537053305321e24061d0218020e0a0b1413]⟩,⟨2,0x808a16,0x1101201010011,[.raw 2 0x177ddf5 23 0xf380537053305321e24061d0218020e0a0b1413012f02]⟩,⟨2,0xfddf737,0x1001010200110,[.raw 2 0x1f77fd7 18 0x1320201380136012f012c012b0224020a0e]⟩,⟨2,0x23f1fa,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x251ea09,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x4500b7a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x607f5c,0x1001001210001,[.raw 2 0x1f7ddfd 29 0x1360219350f2f0f2c192b01290621041f041e041d04161010040f4b19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7403.length) := [(0x593bf,0,0),(0xb2b89,0,1),(0xb2846,0,2),(0xb2859,0,3),(0xb2542,0,4),(0xb2736,0,5),(0xb2832,0,6),(0xb2819,0,7),(0xb28f3,0,8),(0xb2945,0,9),(0xb2662,0,10),(0xb2527,0,11),(0xb26b6,0,12),(0x59575,1,1),(0xb2995,1,2),(0xb26ea,1,3),(0xb2153,1,4),(0xb27cb,1,5),(0xb2aff,1,6),(0xb2934,1,7),(0xb2530,1,8),(0xb2958,1,9),(0xb27b3,1,10),(0xb2578,1,11),(0xb26c5,1,12),(0x593d6,2,2),(0xb270b,2,3),(0xb2576,2,4),(0xb273a,2,5),(0xb2868,2,6),(0xb29b3,2,7),(0xb2656,2,8),(0xb28b4,2,9),(0xb27e4,2,10),(0xb2685,2,11),(0xb2982,2,12),(0x15afd9a1d,2,36),(0x5928a,3,3),(0xb288d,3,4),(0xb2863,3,5),(0xb28bf,3,6),(0xb2638,3,7),(0xb282a,3,8),(0xb2796,3,9),(0xb271d,3,10),(0xb2756,3,11),(0xb27e1,3,12),(0x923e2d,3,40),(0x59877,4,4),(0xb289d,4,5),(0xb24d7,4,6),(0xb2407,4,7),(0xb2a97,4,8),(0xb2561,4,9),(0xb27f2,4,10),(0xb2b05,4,11),(0xb2603,4,12),(0x137815313,4,56),(0x593c0,5,5),(0xb2709,5,6),(0xb278b,5,7),(0xb28bf,5,8),(0xb27a8,5,9),(0xb2790,5,10),(0xb277d,5,11),(0xb27fa,5,12),(0x59455,6,6),(0xb2825,6,7),(0xb29d6,6,8),(0xb2967,6,9),(0xb2686,6,10),(0xb240f,6,11),(0xb272e,6,12),(0x5952d,7,7),(0xb2327,7,8),(0xb26c9,7,9),(0xb2941,7,10),(0xb2a74,7,11),(0xb2a42,7,12),(0x59609,8,8),(0xb2855,8,9),(0xb2605,8,10),(0xb267f,8,11),(0xb21e8,8,12),(0x91829949,8,56),(0x59422,9,9),(0xb26c7,9,10),(0xb26cf,9,11),(0xb2536,9,12),(0x59459,10,10),(0xb299b,10,11),(0xb2a6e,10,12),(0x143ca2e7d,10,36),(0x59440,11,11),(0xb2e2a,11,12),(0x59479,12,12),(0x22c4d009,12,22),(0x1217c1cf,12,33),(0x1083976a9,12,36),(0x5095aefb,12,45),(0xb4b82b13,12,53),(0x8ed9162,14,36),(0x772ff42,17,56),(0x73a95ec,19,56),(0xdba1d,22,38),(0x547b2cc,22,51),(0x1643a1b2,22,55),(0x123d08c8,23,47),(0x197e20ee,24,34),(0x34198d8b,24,36),(0x2049f042,24,47),(0x11ad28cd,24,54),(0x106dc19d,27,56),(0x33f7af3,28,47),(0x19d6aff4,29,36),(0x7cc015e,29,43),(0x8c546d4,29,46),(0x3b6a65a1,29,47),(0x8a25df7,29,48),(0x198b17f1,29,54),(0x123277cc,29,55),(0x28ab4b2,29,56),(0x8c4f3a1,31,34),(0x16039271,31,44),(0x169c19a7,31,54),(0x176c784f,32,36),(0xb182c39,32,56),(0x2bd8cd64,33,36),(0x1649b2c,33,39),(0x1237ae,33,40),(0x292e8c3c,33,47),(0xf5198a0,33,54),(0x12f1a264,33,55),(0x1c3c1fa8,33,56),(0x132645e,34,38),(0x46ad4a03,34,46),(0x9b03ae37,35,55),(0x123ed4b33,36,43),(0x28e3f477,36,52),(0xf69248e2,36,55),(0x43f0f93,38,54),(0x26499e,39,46),(0x2f2ad15,39,53),(0x75a1bd,40,46),(0x9714a4,40,47),(0x11d691d,40,54),(0x7f0c0ef,43,43),(0x3a22dca3,43,47),(0x49f6e445,43,54),(0x218b3214,43,56),(0xf01c131,44,46),(0x9dfe8d7,45,47),(0x3cb71e79,45,48),(0x188a9e52,46,55),(0x49e941cb,47,47),(0x86328aa,47,54),(0x126dfc03,47,55),(0x369c38c,51,53),(0x3f1c5d02,53,55),(0x1570be3,54,55),(0x4b6af57c,54,56),(0xe3e2d31,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2271f3a,![3,-4,1,0,1,1,0,-1,-3,-3,2,4,-1]),(21629,![27,-35,13,1,11,8,1,-6,-32,-28,19,40,-14]),(0x2b8d32,![7,-12,-9,-40,13,10,13,-20,6,0,-9,-10,6]),(0x55fb8,![17,33,6,0,-40,-2,30,-8,18,23,-19,-33,-34]),(0x7c702,![4,20,14,0,-40,-6,1,36,-38,1,15,8,27]),(0x1af3f0,![10,-15,9,-3,-9,9,20,-21,-6,-5,-1,32,-40]),(0x136071,![2,-40,-4,0,25,4,-11,-6,-7,-5,4,37,-18]),(0x47c8c,![6,1,-7,0,-28,6,31,17,-31,14,6,7,-40]),(0xf4bf7,![34,-33,-7,0,-5,1,-3,26,-25,7,26,-18,40])]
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
theorem conclusion : AffineWireTree.Solves t7403 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7403

namespace W113Vega13.C00.N7405
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7405
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7405.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,1571,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1e941,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020136020b020106]⟩,⟨2,6083,0x10110200100,[.raw 2 0x3dd7fdf 12 0x138020136020b0203020108]⟩,⟨2,0x2ee4c,0x1001010200110,[.raw 2 0x1f77fd7 31 0x1320205390a36052f052c052b01283c24322308210220041d081c1e03371b]⟩,⟨2,62787,0x1001010201110,[.raw 2 0x1f77f57 39 0x1310202933902933804a63602932b0629132807b62407b6231e216e206e1f028e1d1e1c08cc1b]⟩,⟨2,0x261aa,0x1000120110100,[.raw 2 0x1fdf5df 10 0x134022404012c020304]⟩,⟨2,51633,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,51047,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,3205,0x1011011200011,[.raw 2 0x1d75ff5 14 0x136012f012c020c02010a012b02]⟩,⟨2,91645,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,45924,0x1101001210011,[.raw 2 0x177ddf5 10 0x136020b020106012f02]⟩,⟨2,15793,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,38877,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13902013002]⟩,⟨2,0x1bf2f,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13002013902]⟩,⟨2,34100,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,9458,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7405.length) := [(8981,0,0),(18470,0,1),(18274,0,2),(17118,0,3),(15731,0,4),(15713,0,5),(15653,0,6),(18373,0,7),(15645,0,8),(16055,0,9),(18106,0,10),(18235,0,11),(15838,0,12),(8722,1,1),(18220,1,2),(16913,1,3),(15547,1,4),(15933,1,5),(16803,1,6),(17901,1,7),(15721,1,8),(14921,1,9),(18518,1,10),(18549,1,11),(15826,1,12),(9007,2,2),(16898,2,3),(15729,2,4),(15753,2,5),(16072,2,6),(18245,2,7),(15529,2,8),(15940,2,9),(18082,2,10),(18213,2,11),(15710,2,12),(8469,3,3),(17096,3,4),(16969,3,5),(16986,3,6),(16966,3,7),(16953,3,8),(16990,3,9),(16978,3,10),(16953,3,11),(16980,3,12),(0x1c3fc,3,15),(0x79848,3,18),(81047,3,30),(0x400da,3,31),(0x5c98f,3,32),(44277,3,38),(0x2b4f48,3,45),(0xd9eaa,3,55),(8823,4,4),(18344,4,5),(18821,4,6),(16226,4,7),(17736,4,8),(18283,4,9),(15767,4,10),(15678,4,11),(17383,4,12),(9105,5,5),(17859,5,6),(15778,5,7),(18313,5,8),(18464,5,9),(15623,5,10),(15598,5,11),(18129,5,12),(8253,6,6),(15617,6,7),(18697,6,8),(18685,6,9),(15605,6,10),(15712,6,11),(18744,6,12),(8829,7,7),(16334,7,8),(15207,7,9),(18453,7,10),(18334,7,11),(16639,7,12),(8836,8,8),(18713,8,9),(15571,8,10),(15546,8,11),(17360,8,12),(8542,9,9),(16183,9,10),(15944,9,11),(18453,9,12),(9061,10,10),(18171,10,11),(15834,10,12),(86644,10,46),(9159,11,11),(15785,11,12),(8539,12,12),(0x35ca4,12,45),(0x121583,12,46),(0x39a759,12,53),(0x3bf80,13,57),(0x2dcc1,14,53),(0x3308e,16,57),(0x8c5a9,17,36),(0x58921,18,54),(0x31d87,18,57),(54612,20,57),(0x5f57b,22,36),(62147,23,57),(0x5d873,24,34),(0x7e731,24,35),(0x222461,24,36),(0x223d9,24,50),(0x47c19,24,51),(0x7f479,24,54),(13478,24,57),(0x118e5d,29,36),(21471,29,39),(8876,29,40),(0x61805,29,43),(0x9f969,29,46),(0x539a9,29,53),(0xb7528,29,54),(0x40b30,29,55),(0x499cb,29,56),(1667,29,57),(79011,31,54),(0x143341,33,36),(6078,33,39),(0x8fb41,34,46),(49780,35,46),(0x2b1ee1,35,55),(0x6a584,36,43),(0x198023,36,50),(0xdde64,36,52),(0x2faa0d,36,54),(0x31e5f,36,55),(42804,38,54),(11641,39,46),(5343,39,53),(1562,40,54),(1720,40,57),(0xa49b6,43,43),(0x995b9,43,54),(0xa8e57,44,54),(0x930f2,45,57),(0x1459be,46,49),(0x10c943,46,54),(0x11d4af,47,47),(0xba245,48,53),(0x8c123,49,53),(0xb9f49,49,57),(0x3cdf2,50,53),(0x2889a,51,56),(10991,56,56),(0x3b9f8,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(73322,![2,-1,1,0,-4,1,2,-1,0,0,-1,1,-2]),(122,![10,40,1,0,-18,4,-21,-20,38,8,-13,-31,24]),(1605,![12,-26,7,0,14,6,6,-28,23,-40,13,8,23]),(15289,![1,-3,-3,0,2,-1,-1,3,0,0,4,-2,1]),(850,![8,-33,-26,0,20,-13,-14,35,1,3,40,-18,8]),(595,![3,-22,-6,0,-19,8,40,8,-15,-9,3,1,-22]),(164,![37,39,37,0,-37,-39,-36,37,-39,-37,38,40,-32])]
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
theorem conclusion : AffineWireTree.Solves t7405 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7405

namespace W113Vega13.C00.N7407
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7407
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7407.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x17d6d768,0x1001010200110,[.raw 2 0x1f77fd7 16 0x132020136012c012b0224020a02030c]⟩,⟨2,0x66fe325,0x1000120111100,[.raw 2 0x1fdf55f 25 0xf3a05370a340531282404210220021f02180a0c1915012c02]⟩,⟨2,0x5d35db,0x1000120110100,[.raw 2 0x1fdf5df 10 0x134022404012c020304]⟩,⟨2,0x37c7e9a,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0xdf8aa9,0x120111100,[.raw 2 0x3fdf55f 12 0x12f012e012b06012c020c04]⟩,⟨2,0x4ef485e,0x1001020111000,[.raw 2 0x1f7f57f 27 0x13a022338192e232b012a012914240a211c1f041d0419120e6917]⟩,⟨2,0x661f066,0x1001010121000,[.raw 2 0x1f7777f 27 0x13a020f38053605340532052b0a241021021d0413040e040d2317]⟩,⟨2,0x4a40c91,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020136020b020106]⟩,⟨2,0xbef08d,0x101001210011,[.raw 2 0x377ddf5 14 0x136012c012b020108012f020c04]⟩,⟨2,0xee1a04,0x1101001210011,[.raw 2 0x177ddf5 10 0x136020b020106012f02]⟩,⟨2,0x30df0d9,0x1011011200011,[.raw 2 0x1d75ff5 29 0x53a053823360a2e1e2c01273c240a2302190a16280a14013219012b02]⟩,⟨2,0x12ff172,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x19c3a57,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x11e63cd,0x101021010011,[.raw 2 0x377ddf5 12 0x12e012c012b06012f020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7407.length) := [(0x6f105,0,0),(0xde5fd,0,1),(0xde0b7,0,2),(0xde4c1,0,3),(0xde7e5,0,4),(0xde3f4,0,5),(0xde4da,0,6),(0xde353,0,7),(0xde765,0,8),(0xde674,0,9),(0xde521,0,10),(0xde444,0,11),(0xde443,0,12),(0x6ef2b,1,1),(0xde55b,1,2),(0xde4a7,1,3),(0xde495,1,4),(0xde522,1,5),(0xde41d,1,6),(0xde54f,1,7),(0xde423,1,8),(0xde3a2,1,9),(0xde7dc,1,10),(0xde7f9,1,11),(0xde4d5,1,12),(0x6f0c1,2,2),(0xde4a6,2,3),(0xde6a3,2,4),(0xde360,2,5),(0xde317,2,6),(0xde564,2,7),(0xde7f6,2,8),(0xde583,2,9),(0xde765,2,10),(0xde628,2,11),(0xddfb4,2,12),(0x6f25e,3,3),(0xde4ab,3,4),(0xde4c0,3,5),(0xde499,3,6),(0xde4c2,3,7),(0xde48f,3,8),(0xde4a9,3,9),(0xde496,3,10),(0xde487,3,11),(0xde4c1,3,12),(0x4dab4b49,3,13),(0xf488ae6,3,15),(0x10f1a3c8,3,25),(0x20a78742,3,30),(0x588378ed,3,31),(0x20b65531,3,32),(0x1973bbb,3,38),(0x615bd18,3,40),(0xb8cb25c2,3,43),(0xaa2a8ed5,3,55),(0x5b05670e,3,56),(0x6f217,4,4),(0xde4f4,4,5),(0xde506,4,6),(0xde467,4,7),(0xde1b4,4,8),(0xde45f,4,9),(0xde27f,4,10),(0xde55c,4,11),(0xde7ff,4,12),(0x6f25e,5,5),(0xde579,5,6),(0xde46e,5,7),(0xde5ee,5,8),(0xde548,5,9),(0xde514,5,10),(0xde2fb,5,11),(0xde407,5,12),(0x6f345,6,6),(0xde3b3,6,7),(0xde5d7,6,8),(0xde571,6,9),(0xde44b,6,10),(0xde282,6,11),(0xde56f,6,12),(0x6f29a,7,7),(0xde4cf,7,8),(0xde43a,7,9),(0xde4dd,7,10),(0xde60e,7,11),(0xde361,7,12),(0x6f159,8,8),(0xde36b,8,9),(0xde38f,8,10),(0xde315,8,11),(0xde6e6,8,12),(0x6f22c,9,9),(0xde44e,9,10),(0xde3a6,9,11),(0xde78a,9,12),(0x994af11f,9,36),(0x6f105,10,10),(0xde3eb,10,11),(0xde583,10,12),(0x218946776,10,36),(0x6f34f,11,11),(0xde24a,11,12),(0x6f3c2,12,12),(0xa381d4e,12,26),(0x733718e1,12,33),(0x96855567,12,46),(0x1435b39c,12,50),(0x62c932d2,12,53),(0x20d42924,12,56),(0x147c4bcc,14,16),(0x28354c8b,14,34),(0x14aef50d,14,36),(0x32d0b139,14,44),(0x2502c40a,14,49),(0xa61c454,14,53),(0x51668462,14,54),(0x505c43b,16,24),(0x29f648ef,17,36),(0xe909d1f,18,54),(0xeaeb5ec,19,58),(0x397874e,20,36),(0x1753aeca,22,58),(0x251d58c6,24,34),(0x4044ff9,24,35),(0xe6d8a49,24,54),(0x32201fd,25,58),(0xdf36bd,28,58),(0x9b8498,29,39),(0xac2ecf,29,40),(0x43d9f8a,29,44),(0x1e582a02,29,54),(0x150f70df,29,55),(0x124da06,29,56),(0xca89e9,29,58),(0x1d1129b0,31,54),(0x29ffbf,33,39),(0x2199dd3,33,55),(0x44542060,34,48),(0xeb4d2cb,34,51),(0xc906ce7b,35,55),(0x1f32cca2,35,57),(0x465d30e,36,39),(0xca778b3a,36,43),(0x17e9cd114,36,55),(0x12e72ce,38,54),(0x1d95406,39,58),(0x30bcf4,41,58),(0x63bec1f,43,43),(0x6a696c17,43,54),(0x2ae917ec,44,55),(0x215296bc,44,57),(0x25d2a4ed,45,58),(0x1ad727fc,51,58),(0x293bd5c,54,55),(0x18907d13,54,57),(0x18896fae,54,58),(0x2b458920,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2e3906,![8,-40,-4,0,-6,5,0,4,6,3,19,16,0]),(0x631c5,![3,-2,11,0,16,0,-4,-2,-29,-15,-20,40,0]),(0x1fabff,![7,-40,0,0,10,2,14,-3,-3,-14,28,-11,-1]),(0xc0a8b5,![3,1,-1,0,-1,-1,-1,2,0,1,1,-4,0]),(0xede78,![26,13,-5,0,-10,-13,-6,17,3,10,12,-40,-2]),(34954,![39,-8,40,0,-22,12,7,0,-40,-15,-26,2,40]),(0x2cf4676,![1,-4,-1,0,2,0,0,0,-1,-2,2,3,0]),(0xe62fc,![8,-40,-6,0,19,5,-1,-4,-15,-19,16,29,-1]),(0x607f7,![12,25,6,0,12,-22,-40,13,-19,9,-4,27,28]),(0x28ce67,![20,-8,-11,0,9,6,16,-12,-7,9,-11,-19,40])]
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
theorem conclusion : AffineWireTree.Solves t7407 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7407

namespace W113Vega13.C00.N7409
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7409
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7409.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x628c7df2a51f312cdbde,0x1000210101100,[.raw 2 0x1ff775f 24 0x13b022404012a01290128012701261421461d141a01af11]⟩,⟨2,0x8e844eee547fba5eb6c0,0x1001020101100,[.raw 2 0x1f7f75f 19 0x13b02052f052b0a24021f021d0219040d0a0f]⟩,⟨2,0x1437b22f3af58d51befa,0x1001010101200,[.raw 2 0x1f7777f 27 0x13b023c3a0538053637340532052b02290a243021021d040d7d17]⟩,⟨2,0xa107bafb811826d64b96,0x1002010101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x42d0551cf668c48e6432,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x55f8d19290f606d24764,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13b022404322c012902842328203e1d141a141614130a0d01cd13]⟩,⟨2,0x6c06e8747312d46a1c40,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d02013a020304]⟩,⟨2,0x1ef6cb2389982d4a6d18,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020306012c02]⟩,⟨2,0x3c52ba1b938be09fbe6,0x120111100,[.raw 2 0x3fdf55f 12 0x12f012e012b06012c020c04]⟩,⟨2,0x80d606c9c86c238f762,0x1000120110100,[.raw 2 0x1fdf5df 10 0x134022404012c020304]⟩,⟨2,0xb659d257705bd0478f2,0x1001010110200,[.raw 2 0x1f775ff 8 0x13402013a020304]⟩,⟨2,0x12bc582c33c980a1704,0x11011200011,[.raw 2 0x3d75ff5 14 0x136012f012c020108012b020c04]⟩,⟨2,0x8d3af2c84bc475a9bec,0x111001210011,[.raw 2 0x357ddf5 27 0x322c012902842328203e1d141a141614130a0d01cd13013b022404]⟩,⟨2,0x44471e4e801161278d4c,0x111201010011,[.raw 2 0x357ddf5 24 0x12a01290128012701261421461d141a01af11013b022404]⟩,⟨2,0x59983a38eb2930ebc2b6,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x136020a382335052f0f2c0f2b01290a21041f041c1410040f4b17]⟩,⟨2,0x82c4c3df324f549228c,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x136020104012f020b04]⟩,⟨2,0x27be8b98929ff6b75da8,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x12e02012f020b04]⟩,⟨2,0x97e03f360f0b28d361e,0x1011021010011,[.raw 2 0x1d7ddf5 14 0x12e020a04013b012c012b022408]⟩,⟨2,0x17b864081459b738099e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x40c3d74b1930b484fe2,0x1011200011,[.raw 2 0x3f75ff5 16 0x1360135012c022408012b020c020a06]⟩,⟨2,0x1dafaf5a03900c5878e,0x1011011000211,[.raw 2 0x1d75ff5 12 0x13b013a012e020a08012b02]⟩,⟨2,0x240d3fe65db1c659c2de,0x101001210001,[.raw 2 0x377ddfd 14 0x136012c012b06012f020c020106]⟩,⟨2,0x46f54f5f4da8c8b0a302,0x110101001112,[.raw 2 0x35ddf57 8 0x13a020304012d02]⟩,⟨2,0x1030222b834dba4b6a90,0x110101000112,[.raw 2 0x35ddfd7 8 0x13a02012d020304]⟩,⟨2,0x2c7c2373b300a9969e6,0x110121010011,[.raw 2 0x35dddf5 19 0x52f052b0a24021f021d0219040d0a0f013b02]⟩,⟨2,0x1e5dc9b5764c860442c,0x112101010011,[.raw 2 0x35dddf5 22 0x12a01290128012701261421461d141a01af11013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7409.length) := [(0x3bd4efd39cae681b7740,3,38),(0x61751984787dc758b7e,3,40),(0xb3098c33b5dacbfdc2c,12,42),(0x5cc5b2bb33268142af48,13,13),(0x3dda602831bb60449f9c,13,14),(0x78efce2b665d97ae0818,13,18),(0x1175861b3e7aec0427c,13,25),(0x22b6d58861a203017820,13,31),(0x1a715f66b0a316058cbc,14,14),(0x1b57f6992a2c0520ec58,14,16),(0x20f1b8ff7845221c262c,14,25),(0x35a3b801cfedd0beedc8,14,31),(0xadee7db3f2f676060224,15,16),(0x46f397e5238351b27730,16,16),(0x527f55335cf92b173708,16,22),(0x1ed5a3c83900ed532b40,16,24),(0x430e885f7d352ff90004,16,26),(0xb06b01b0c007407697e4,18,33),(0x46a62ae6a339c0eefdd6,18,46),(0xf9f5ba08eba61e0847c,18,52),(0x981b4c79a73c2ac1134e,19,43),(0x1d167dc99483e2274438,20,56),(0x5255e7b893de13839dac,21,33),(0x1f7b9ea905cb79df728,22,22),(0xc13be5160a9af2ea8ea0,22,46),(0x217585e80a03faa96d90,23,35),(0x6e8b9f5c98864bf959b0,23,54),(0x3567f26df8e34ed3ed5c,24,35),(0x130e38ee7a529aa031c4,25,25),(0x1a46d8ecaa0fba3fdb888,26,35),(0x18c55aacfbcd3dd20b306,26,54),(0x1d167dc99483e2274438,27,54),(0x4f1f989c0252e42dc850,29,29),(0x412e71744415d19cb30c,29,32),(0x1172fc3a1cca2a2eba1c,29,39),(0x29ac6427f4c50dfb5804,29,41),(0x6423aa0ffad9dd73f02,29,43),(0xc0b0f8a3f4b5ab45aa24,29,51),(0xddc7766d89398d6cee5c,29,56),(0x181dd9c0fbf32de669b8,29,57),(0xba298b70834c0dc81b0,31,31),(0x45e65f01a4145acd86,31,39),(0x372fd07641c53164cacc,33,33),(0x51944cc9ddb9fe0d3dc8,35,38),(0x3bdd502dad1d87218854,35,41),(0xbcc802f97b4ba60aba88,36,38),(0x7351e9faf6a6f85270c,38,43),(0x23c8a58f51580aa82260,38,54),(0x3e03b6acb9208150c8ff,38,59),(0x14024df1435cf761bd3,39,43),(0x8c2608687b467e73ca4,39,44),(0x7dee7aa4172de77dca,39,45),(0x12dc631ae31006ff4996,39,46),(0x12cb79bede52f3ee37b2,39,53),(0xe30226dbc46f410d982,39,56),(0xd5d9e5db0cbb9442739,39,59),(0x755df3c8c4d31e54a7e,40,44),(0xfba557c12103ffce21e,40,45),(0x158b69db3c759a0acc6,40,47),(0x16cbaa27f76eee72efd,40,59),(0x9a80f0f947ed3ca1c99,41,43),(0x18a2e6ed7bb379b4ff81,41,53),(0x34f558dd688dbff65854,41,54),(0x1fafbca38422adec51b1,41,59),(0x5b76c5cd525acaecafe,42,54),(0x5b2010346b0fe366139,42,59)]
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
theorem conclusion : AffineWireTree.Solves t7409 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7409

namespace W113Vega13.C00.N7411
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7411
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7411.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x6e2fb86e64a687e740,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x430b5cc4a0c26d1f56,0x10210100100,[.raw 2 0x3df77df 12 0x13802013c020c0203020108]⟩,⟨2,0x8308af0a25982a03a,0x1010210100100,[.raw 2 0x1df77df 12 0x138020c04013c0203020106]⟩,⟨2,0xd30cb2f6ee618a1f7e,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x5db76d73a6a9ef0a0,0x10110200100,[.raw 2 0x3dd7fdf 12 0x138020136020b0203020108]⟩,⟨2,0x31297a67ad41866dcc,0x1000120110100,[.raw 2 0x1fdf5df 10 0x134022404012c020304]⟩,⟨2,0x80b8326fac3dae136c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1ffb110196bb6f86d2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xd871f2c285043b9b36,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d02013a020304]⟩,⟨2,0x6150db1e8f1e78eb80,0x1001010100120,[.raw 2 0x1f777df 8 0x13202013b020304]⟩,⟨2,0x7327e990ee3f577db6,0x1001010101120,[.raw 2 0x1f7775f 6 0x13102013b02]⟩,⟨2,0x15064f4af60900a562,0x1002010100110,[.raw 2 0x1ff77d7 10 0x13202013c020a020306]⟩,⟨2,0x70abb9286def5c50dc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x39dc2d1b084c4166e,0x1101201011011,[.raw 2 0x177dd75 12 0x13c020c0203020108013802]⟩,⟨2,0x2ed45f520d94b22e3e,0x110101210001,[.raw 2 0x35dddfd 24 0x643b193a32383236322b012a042864230a21019613013102]⟩,⟨2,0x98d8096a8e9bdb8b28,0x101201010011,[.raw 2 0x377ddf5 10 0x13c020104012f020c04]⟩,⟨2,0x3b7f40a0d7152a509c,0x11011200011,[.raw 2 0x3d75ff5 14 0x136012f012c020108012b020c04]⟩,⟨2,0x543389d13f5ff7f48c,0x102101011001,[.raw 2 0x37ddd7d 10 0x13c0203040132020a04]⟩,⟨2,0x1d866461f56f3d8b2c,0x1001001211001,[.raw 2 0x1f7dd7d 25 0x1360203041e3b1e3819350532052c1e2b012a0c100a0d3c13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7411.length) := [(0x40e6f5ab3b7e4d3ec54,3,14),(0x9fe97187ed410aac38,3,15),(0x15c138523ad8ab798a4,3,33),(0x64a219456f60aaaee4,3,38),(0x43ad0a3fda140890d2,3,40),(0xf59c312c2b851deca,3,41),(0x371e66f925387581b6,3,42),(0x7bf557c86b2a197630,12,33),(0x9db56804011d1f996e,13,60),(0x2e5208363e30af0b20,14,14),(0x3fa697685e68cb1870,14,31),(0x113ccc9e2842b5f5d6a,14,44),(0x8cf099b50ab16afbde,14,58),(0x2c01980b43ac917e4ee,16,52),(0x3d21d8b79289fcc0334,17,36),(0x6421896b3e6b774cea,17,53),(0x20673f49a5d91938b1e,17,54),(0x701ad8f1cf34e6fc22,18,43),(0xf31ef7204f50e9dd82,18,53),(0xa1180cf3fa8f29847c,19,53),(0x57ffd2d5e0eaf9637c,20,36),(0x128193714148955b024,21,60),(0x3105ee3858a5d67d014,22,36),(0x2cccf7ce47227673768,22,46),(0x1129efe694d137c5bc6,22,53),(0x558ba0b3e82418dd36,22,60),(0x265230d697024139cec,24,36),(0xfefb2c22962aa156e,24,39),(0x1e6ce5287e6957548ee,24,54),(0x214232a9bec820d3ab8,25,54),(0x65a6927d008d301ca,26,54),(0x86a668015ecd6e916a,27,54),(0x3ac9bf50a33d4acf50,29,46),(0x14750cf4f39fcebd672,29,48),(0x48b7cd885571c29fa8,29,57),(0x156df084d7a9b211518,29,60),(0x2a8bbeb3f2cf0b3aac,30,54),(0xe3b793c681c617d412,31,43),(0x9db02913beb325c40,31,54),(0x13eecb5e1186511b1ec,32,36),(0x91af91c76a0ae448,33,39),(0x69a4869e08cb4ff6ee,33,54),(0x4f8f8e8e0495724404,33,60),(0x9f579d46183b5de66f0,34,46),(0x2727b57f58029450f6,35,46),(0x4da4280d945fccfe348,35,55),(0x3616dd482ee03f49aa,36,38),(0x1859ad0eadfe5508c9e,36,43),(0x17e970320764afae8d,39,46),(0x2c61f5688adb8147e,39,53),(0x3740d6e26d6a69f3c,39,55),(0x145d94c11be0bb6769,39,56),(0x51ce1d6f77af49cdb,40,45),(0x18157650920f057f2d,40,55),(0xbcf8a584e747c5bdd,42,53),(0x51077a69071d1ec2e1a,43,43),(0x33a3ed9426d470363b6,43,49),(0xef4c184282c50bd22a,43,54),(0x43a5a7428e58ccbc837,43,55),(0x48107f74956c02720dd,44,46),(0x3a72fa47a0434b66977,44,52),(0x270b4770bdaff49fa7d,46,58),(0x20f2a70f391b9091ecf,49,58),(0x190c86b50559416f69d,50,50),(0x7e7a159b37467cd2700,52,54),(0x233fe5ba75e4cecc6a1,53,53),(0x5f711d6ab050513034,53,54),(0x329b620c9d9b4e52909,53,57),(0x56554fc1caf6458cdc,55,55),(0x4ded3869b72c855dd36,56,56),(0x96656c2ab23e745954,56,57),(0x34119d7112fbcf81781,58,58),(0x48eaf673955d3e3b050,59,60)]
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
theorem conclusion : AffineWireTree.Solves t7411 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7411

namespace W113Vega13.C00.N7412
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7412
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7412.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x6b85194a083576a41c,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0xf382008435582f1b46,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x12f920901faa8626e5a,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x13d1bef936ecdf9f812,0x1001010100120,[.raw 2 0x1f777df 8 0x13202013b020304]⟩,⟨2,0x1067446f6ae3257db9c,0x1001010101120,[.raw 2 0x1f7775f 6 0x13102013b02]⟩,⟨2,0xf4ce0b0acd2cdf0de0,0x1101211000,[.raw 2 0x3f5dd7f 12 0x13902013c013b0137020b08]⟩,⟨2,0x27b4f28cd0763a51c2,0x10110200100,[.raw 2 0x3dd7fdf 12 0x138020136020b0203020108]⟩,⟨2,0x8c89b907dd049fef1c,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020136020b020106]⟩,⟨2,0x72bf43d5aed6df1378,0x111021000011,[.raw 2 0x357dff5 12 0x12c02012f012e012b020c08]⟩,⟨2,0xd756b0fd9e3daa3ed6,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d02013a020304]⟩,⟨2,0x3801f624183bd5d142,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x9eca5e3e5f33f4cb6,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x30861eab153df74a0e,0x101001210011,[.raw 2 0x377ddf5 14 0x136012c012b020108012f020c04]⟩,⟨2,0xb878bc23572597d992,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x434e4e5698d5a30800,0x11011200011,[.raw 2 0x3d75ff5 31 0xa3c0a3b053a0a3905380f3605350f2f1e2c0419041602132319012b020c04]⟩,⟨2,0x233f6497c223d674ac,0x110010200111,[.raw 2 0x35f7fd5 14 0x13c013b0137012c012b0a013002]⟩,⟨2,0x98f4b84b4e6072f5e8,0x110101210001,[.raw 2 0x35dddfd 24 0x643b193a32383236322b012a042864230a21019613013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7412.length) := [(0x461f77525c3b19ebafc,3,13),(0xdd7aae46e5409e7e9c,3,16),(0x18241dda9b0643021c,3,22),(0x49477e5478cd20f1904,3,26),(0xab1f1219220c9e6d944,3,31),(0x8600b4a43cb8384d5a,3,40),(0x2654ba6315315ea0ae,3,41),(0x74360b156f72b99e00,12,22),(0x21530e9f389ba836e18,12,33),(0x4a145482ecce4c18b4,12,41),(0x5ff42920b243c09886,13,49),(0x49fc9cc1b76cdeb52,13,60),(0x2138ddb4746b49854c0,14,36),(0x7228a7d82d46d080c,14,39),(0x2769347c2d88254bcf0,14,44),(0xe81425379ee3e38ad8,14,54),(0x7627c036fa1d24f57a,16,60),(0x5bf09c956dc28daece0,17,36),(0x70646875d99da7a498,17,53),(0x68b00cfe95e48eed26,17,54),(0xe47b0c5cd50f2a4916,18,43),(0x66b229419984d481634,18,52),(0xbaabfabb08710da0fc,18,53),(0x95ffec3c04b340c3bc,18,54),(0xfc708e56d49dabd6c2,18,55),(0x21e97224f3e2a59290a,19,43),(0x3dff0953b364087d6e,19,55),(0x5efc8193599a4455958,22,36),(0x43c04f0c3b21140a530,24,34),(0x6b22f232eae038918,24,35),(0xb39b69959be8613bfb8,24,36),(0x240466578f643de8f64,24,54),(0x74913d9cfdeced47244,24,60),(0x1e6cfa6c22caa3c8e1a,25,50),(0x12789d2154bec06ed8,26,43),(0x120737623695512e0fc,28,55),(0x5d09edb0e5eff87ddec,29,36),(0x3010a42b66768deac,29,38),(0xcb4c9f453e9a06fe4,29,40),(0x2fe51ac1dcdf95d2346,29,46),(0x190badffd52cc8e92d6,30,55),(0x24121d2ad2fee32953a,31,54),(0xb50641fd70281cdfd54,33,36),(0x3f82d4691ef503584,33,39),(0x3ea33cfdfaf5dac19d4,34,45),(0x2266ee073c7e8d981cc,34,46),(0xec9def1fb78f2b3f64,35,49),(0x44438f292a0cc99b07e,35,55),(0x2cdafca73871ffc542c,36,43),(0x325a2c484ad99aa6210,36,52),(0x2122c00fec8b9c0bc2,39,46),(0x26f4619c5b2416a1,39,54),(0x5647654b68cf658cf,39,56),(0x13d2cb3c624f5ac158,39,57),(0x18cc408c29c789d2ba,39,58),(0x15789c0b15848c3654b,43,43),(0x25e16a4e0b07ff45601,43,49),(0x22633ae6989f498863a,43,53),(0x9f8fdaecffdc3707a7,43,55),(0x2066c1b91c52342d448,44,46),(0x642c3759b7e048981,44,60),(0x49e22649d781c358184,45,45),(0x3609713c1574f343e94,45,49),(0x2b5704b7f45ee5393c9,45,60),(0x6512201381e06223595,46,54),(0x3c0c8c4b662d2039ed,49,53),(0x23adfff34756c7d078f,49,60),(0x794b59b00d56864445e,50,53),(0x43ce0803cc29047f0a5,51,57),(0x114d6aada371eb34fbd,53,55),(0x14cdd77047e9f810af5,55,57),(0x3e079961a53cf83e4e8,55,58),(0x22d41bb51eff3ad468c,55,60),(0x611c59798aa7cbc68ce,56,56),(0x623a5f4be20f491f937,57,57)]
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
theorem conclusion : AffineWireTree.Solves t7412 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7412

namespace W113Vega13.C00.N7416
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7416.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1905fffd8dda1f6c185a6,0x1001020111000,[.raw 2 0x1f7f57f 23 0x1380205340a2c052b1e240221021f021b0215020e1413]⟩,⟨2,0x207cecdf78fb10ad304f2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x50ba6f7d0aca2f20fa00,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x51d55187b2f0772780ea,0x1001010121000,[.raw 2 0x1f7777f 21 0x138020a34052b1e240a230821061d0215040e1911]⟩,⟨2,0x2b25820cc937fe40dfd6,0x1001200111000,[.raw 2 0x1f7f57f 23 0x1390205340a2c052b1e240221021f021b0215020e1413]⟩,⟨2,0x1241e5677047fd43c9236,0x1002100111000,[.raw 2 0x1fdf57f 19 0x139020535052d052c02210220021b040e0f0f]⟩,⟨2,0xc3728a52b02312635db6,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x1a95a82b27470808bf32e,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020136020604]⟩,⟨2,0x225bd968497915a97cf0,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0xd5d24f5444ebf84a1f1e,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x133020136020004]⟩,⟨2,0xeb496373c72cd5340d4c,0x1001100211000,[.raw 2 0x1f5fd7f 23 0x1390205340f2c0a2b1e241e230221021f0415020e1413]⟩,⟨2,0xf78fb27e36f8589bb40,0x110010201111,[.raw 2 0x35f7f55 10 0x1360223020006013302]⟩,⟨2,0xbf52ea38d78cf7fca616,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x7018b410bec10f93b12,0x110121001110,[.raw 2 0x35ddf57 8 0x136020604012d02]⟩,⟨2,0x8cc4f40116787b1e984,0x110210001110,[.raw 2 0x35f7f57 8 0x136020133020004]⟩,⟨2,0xa9636fc1a1728838d5a,0x110101020111,[.raw 2 0x35ddfd5 21 0xa34052b1e240a230821061d0215040e1911013802]⟩,⟨2,0x7a50f05ebdb6376a4a6,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7416.length) := [(0x465668f4d3a680fbdf7a,0,38),(0x1fc97c200db8d685d1630,3,16),(0x33fecb6f3ebce6c3e8ea,12,40),(0xaa1487f0dcbc96b38514,13,13),(0xafc3f264905f4e1f0f84,13,22),(0x3e4d42e0cbbe953bfcf08,13,35),(0xfc4e667d57f98027f834,13,45),(0x2714fe99ff02309bddd46,13,56),(0x34ebf4e9215ffed32fef8,14,14),(0x61530742bfac70b4ffe,14,42),(0x1f63859484888c3e4fbd6,14,44),(0x165d01f907d6658d94914,15,35),(0x40269a909e85324e074f0,15,57),(0x191570ea0a50a8621304c,16,33),(0x1b3e489c2f96debbd2bf6,16,56),(0xf4a1e0bd7b6c6ed494c,18,32),(0x1360c578be8a607cbd0a8,18,33),(0x1e49246908985e1ee04e,18,46),(0x3b80dffa8072073deabbe,18,52),(0x14ea6a1f3546a3e01d060,19,33),(0x2f63357d7f2ad02efd758,20,35),(0x4f1b8c6438befa72cc88,21,29),(0x2d16ebd86b85084caba5c,21,57),(0x1843099e49fd183c35028,22,33),(0x700a4ed61fd39dee0ad9c,22,36),(0x9570c2174e67954768ca,22,46),(0x1c69f2034ac24a4e0bd94,22,52),(0x56b80efbf2c6007908038,24,35),(0x73f807ed4b5aa96db41c,25,33),(0x203a4738c614c54d606fe,25,53),(0x20474cd69608c28430848,25,57),(0xb527349309e69714bc8c8,26,35),(0x78d5b1730da8e13b09808,26,36),(0xd1c17b1dcf11750708a,26,45),(0x551fad810973a4441b522,26,57),(0x2ba8d97b670bf7d51577a,27,47),(0x20281ab2ef95c76715080,28,36),(0x1085b9ad04773a9256a80,29,29),(0x4d977a4a310e67e51580,29,32),(0x2338da902126a8b70a8ca,29,45),(0x189eb853c04bb03cecc82,29,51),(0x1823135cb08e83a621020,29,52),(0x135a3c4dae91405f2a444,31,31),(0xd03b9525db6de5bbc48c,31,32),(0x41786c143d0e38e3277d0,31,36),(0x3f4d4747653e03cc4978,31,47),(0x9458b184478655fde10,32,39),(0x181360518427633e3a22,32,42),(0x2dd8f5381886aa7c3b66,32,53),(0xc833aa5b074dd65d34a0,32,57),(0x715a478156565d2b16b9c,33,35),(0x112863016a62f237ec94,33,40),(0x2a9dbbee6b4eda48b09ce,33,57),(0x11c9f8f4f868ff5d7d910,35,38),(0xa52c22bd32b21105942c,36,39),(0x94a4485c6a6aa1a238f8,36,40),(0x92a32bc4082ed4e3317d,38,57),(0x51c1e26ff7a93eb4ca,39,47),(0x15eafffa06a258c7b47d,39,51),(0x4f8769cad3b858da6c08,40,46),(0x218790f27155d2d0483,40,56),(0x3ee228968469b318d4dc,41,57),(0x64771817d29d4048a0c2,42,43),(0x3c10eef34b0bc73173e2,42,47),(0x50e02239244842f92b25,42,50),(0x202263fc6fd035ec6ff4,42,51),(0x8d624c896d30a2e95d0,42,52),(0x603d01d7ff47e6ed6596,42,53),(0xc16843729af20539a4a0,43,43),(0x24d24554ee033b90d945b,43,47),(0x13a7c6761179d4fd6a824,45,52),(0xd4776cb4d40c54252f04,45,54),(0x1eb4b4da649780f1ef9d6,47,47),(0x142714b55ad9a745515f6,50,53),(0x1110b9b4fc9774a7fb1db,52,53)]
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
theorem conclusion : AffineWireTree.Solves t7416 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7416

namespace W113Vega13.C00.N7418
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7418
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7418.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,21433,0x100100111200,[.raw 2 0x37df57f 10 0x12b02013a0139013306]⟩,⟨2,43064,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x22cbc,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013902]⟩,⟨2,0x190c9,0x1002101110000,[.raw 2 0x1fdd5ff 10 0x13302013a012c012b06]⟩,⟨2,18140,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x133020136020004]⟩,⟨2,0x1c1fe,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020136020604]⟩,⟨2,0x203d2,0x1001010121000,[.raw 2 0x1f7777f 19 0x138020532052d0a2404210220021d020e0a0f]⟩,⟨2,7282,0x1001020111000,[.raw 2 0x1f7f57f 21 0x1380223391934012a012946240a21141f0e1b7811]⟩,⟨2,75063,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,26416,0x1012010001111,[.raw 2 0x1df7f55 10 0x13a020133012c012b06]⟩,⟨2,41619,0x1010010201111,[.raw 2 0x1df7f55 14 0x13a02240223060133012c012b06]⟩,⟨2,0x18bd7,0x1011010001211,[.raw 2 0x1d77f75 10 0x13a0201390133012b06]⟩,⟨2,0x26d9e,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,14142,0x1011020101100,[.raw 2 0x1d7f75f 12 0x13702012e012c012b022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7418.length) := [(603,0,0),(1724,0,1),(1805,0,2),(1570,0,3),(1669,0,4),(1932,0,5),(1639,0,6),(1777,0,7),(1887,0,8),(1734,0,9),(1584,0,10),(1756,0,11),(1074,0,12),(0x7cd43,0,36),(1228,1,1),(1369,1,2),(902,1,3),(1839,1,4),(2012,1,5),(1649,1,6),(2127,1,7),(1292,1,8),(1127,1,9),(808,1,10),(2298,1,11),(1902,1,12),(0xa2f4a,1,51),(994,2,2),(2425,2,3),(1658,2,4),(1558,2,5),(2078,2,6),(1516,2,7),(1768,2,8),(1620,2,9),(1953,2,10),(1709,2,11),(2363,2,12),(1432,3,3),(1381,3,4),(1451,3,5),(2391,3,6),(1161,3,7),(1733,3,8),(2235,3,9),(2406,3,10),(1494,3,11),(2160,3,12),(0x2ff31c,3,36),(0x6869f,3,52),(780,4,4),(1833,4,5),(1916,4,6),(1944,4,7),(1402,4,8),(1721,4,9),(1445,4,10),(1867,4,11),(1685,4,12),(870,5,5),(1650,5,6),(1773,5,7),(1506,5,8),(1679,5,9),(1506,5,10),(1874,5,11),(1967,5,12),(866,6,6),(1223,6,7),(2006,6,8),(1556,6,9),(1793,6,10),(1799,6,11),(2146,6,12),(855,7,7),(1722,7,8),(2098,7,9),(1779,7,10),(1607,7,11),(1197,7,12),(756,8,8),(2597,8,9),(2350,8,10),(1339,8,11),(1454,8,12),(506,9,9),(2069,9,10),(1358,9,11),(1507,9,12),(1334,10,10),(1056,10,11),(1096,10,12),(0x5b3a5,10,43),(0xe72a9,10,53),(1135,11,11),(2306,11,12),(1040,12,12),(0x17b75a,12,33),(94157,12,35),(0x23a831,12,43),(0x18e487,12,45),(0x9e6a4,12,50),(0x203093,12,56),(0xbf511,12,58),(0x21307,15,56),(28467,16,51),(30546,18,32),(0x2f208,18,35),(33639,18,47),(0x74ac7,18,50),(0x9b23b,18,56),(0xa5243,22,36),(0x3b07e,22,46),(0x25fa2,22,56),(98996,22,58),(67917,23,56),(87170,25,56),(0x2de80,29,33),(0x121c19,29,35),(0x61c0a,29,36),(0x91bb3,29,45),(0x23941,29,50),(18839,29,51),(6735,29,52),(53512,29,58),(59714,32,43),(19974,32,51),(0x34689,32,53),(0x88fa9,33,34),(0x34f8a,33,48),(0x308da6,34,36),(0x1459ae,34,43),(0x40beb,34,50),(0x210c2e,34,51),(0x21d22,34,52),(0x20867d,34,58),(0x2db237,35,36),(0x3845b8,35,43),(0x906d5,35,46),(0xf5300,35,50),(0x1c04c,35,51),(97813,35,54),(0x2bc1fc,35,56),(0x2ee12a,35,58),(0x222c5c,36,43),(0x27bc6c,36,47),(0x31cd5f,36,48),(0xf1763,36,53),(2526,40,56),(0x5ac39,43,51),(0x6a5fa,44,50),(0x3f38e,45,50),(63999,45,54),(71967,45,56),(0x7ad29,47,53),(0x29cf7,48,51),(0xe20c7,50,50),(0x8388b,51,51),(0x81bd3,52,53),(95759,55,56),(0x31488,55,58),(0xd5ba7,56,56),(0x8f551,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(149,![2,-26,-8,-9,-32,0,38,40,-16,-16,-6,3,2]),(567,![10,-3,-24,-28,0,-1,-23,25,13,12,18,-23,-40]),(299,![2,40,-16,-40,10,12,-11,10,-20,-18,-39,24,5]),(1192,![40,2,-16,0,8,-16,-4,6,-3,-4,14,-7,33]),(362,![4,6,5,-14,-7,-5,11,-10,-30,40,6,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t7418 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7418

namespace W113Vega13.C00.N7419
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7419
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7419.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1ec5ac60b99c79ac4a1b54,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x109a1a6e3824f4f57275b80,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13202013a020a0203020008]⟩,⟨2,0x8c787ad9506d63a5a0cc9c,0x1001010121000,[.raw 2 0x1f7777f 21 0x13802053a0a3414240a220a21041d0215040e1911]⟩,⟨2,0x694b2623b3a45b88229c7c,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020139020304]⟩,⟨2,0xcfcbd5853a833dc9f85298,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013902]⟩,⟨2,0x2e540562920c7d18d79ec8,0x1011010200110,[.raw 2 0x1d77fd7 12 0x132020a04013a0203020006]⟩,⟨2,0x6dae521f0623cebd42d4c,0x1011010200111,[.raw 2 0x1d77fd5 21 0x5340a240a22021d04160215020e0f0f013a020304]⟩,⟨2,0x1c056460ecf7b3eb988358,0x110101211000,[.raw 2 0x35ddd7f 12 0x13a020a0203060132020004]⟩,⟨2,0x37ebfd14637dfdd71e85b8,0x110010201111,[.raw 2 0x35f7f55 10 0x1360223020006013302]⟩,⟨2,0x8953070d279feda456b0f0,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x188635133bfd10b444ee0c,0x110010201110,[.raw 2 0x35f7f57 10 0x1360223040133020004]⟩,⟨2,0x346ccdc6b2835a9fcaf06c,0x110101020111,[.raw 2 0x35ddfd5 21 0x53a0a3414240a220a21041d0215040e1911013802]⟩,⟨2,0x982b512d28cf95da0801f4,0x1011010201100,[.raw 2 0x1d77f5f 10 0x13702013a0201020006]⟩,⟨2,0x3c0648b1b0f2551a3d58d8,0x110121000111,[.raw 2 0x35ddfd5 21 0x23391934012a012946240a21141f0e1b7811013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7419.length) := [(0x9249916d1226494bd2760,0,40),(0x29147dc2d6bfbc12cda49b0,0,44),(0x841c175fa8a7d9a445b222,0,45),(0x3b02ca5d82f3ccff51a6848,2,36),(0x15afc1931e1dc98a2a65fa8,3,13),(0xab003a0aedc8cfd64bc2b4e,3,45),(0x177b4819139f313457e91c0,3,52),(0x1fac1e9f1ed17179ba8edea,3,56),(0x617b4d151af772a3bbc508,12,14),(0x1e6c7fbb8dbf31e5376b60,12,17),(0x4f735a9f43f1babbbcf37d0,12,22),(0x86163455d447a6a8b24788,12,29),(0xa9db418f6886e37a0a0e878,12,33),(0x376b17fb6a709b880cd7e68,12,35),(0xbe0bb1266b1ddac4a2a0980,12,43),(0xc82e28af90e4fd0c682344,12,49),(0xc1b978ea60bf0bc07a05ad8,12,50),(0x21738f2905bd4a7021480f8,12,55),(0x104cdf3d994111c8d8c5c3ba,12,56),(0x665695179e615a4b89890,14,29),(0x64f4357615ef1c12a00720,14,44),(0x158d8d846b709e65b53ee78,14,54),(0x14a3680b497bce9fd61c5d6,14,56),(0x100337b303b333d31aa6e8,16,29),(0xfce7e7bcfe04587a2bf570,17,36),(0x23ae228fa591a14b0e40460,18,36),(0x1b4612d7d2b8dcde0fbb2be,18,56),(0x67ad38b1e1e7044f7e24c8,18,57),(0x296f348a77818c6a1740304,18,58),(0x11bb650846441eefe7580,22,29),(0x57b5ac5419ab11c4c78ca8,22,33),(0x1e6bb547dbf59ac23683ea0,22,43),(0x15f23ee22dbe9a828bc0cc,22,46),(0xfd755cdf60e3e327b942c8,22,50),(0x2063a37eb997119f597161e,22,56),(0x898b70af3ddf5b3f0ecfa58,24,35),(0xca98048e33e054bbe47f720,24,36),(0x308effa7786fd335b1f407a,24,56),(0x26646f9418dcdc98e7ebdbc,24,58),(0x13549cfc6e5b36f53479e0,26,29),(0x313303fda7598da01094a8,27,36),(0x160da3839520e6425bc3968,29,35),(0xff1581a0a801eaa1a02b1c,29,43),(0xa6c02db512641c2a560ef8,29,45),(0x1f8e402ef315b7163653844,29,50),(0x14499b915e4040c59b3463c,29,52),(0x7e88b57b501088a8aed188,29,55),(0xa7d5d5acddba336535ac56,29,56),(0x64dade5b212db3890e2568,29,57),(0xa5e891df77719b6432e4b4,31,47),(0x458386b71e1b86a21031028,33,36),(0xc577477ec95c0b1e2852d8,33,43),(0xbef9490436265a1fb68f38,33,47),(0x6f957f4e4047335a4ee34,33,50),(0x1754406c58de06f1b7b4f88,33,54),(0x635628c05703e0569653f0,34,49),(0xe55ee6ef63097853a10b0,34,53),(0x3cd99d853c3feaa088b0608,35,54),(0x23f7d8ee41e2760f64195f0,36,51),(0x2e80724813902e16ca4b020,36,53),(0xc49441a6b5ebb56c1502890,36,55),(0x12ee48d908567e5d15d2993,43,43),(0x59de3416657c9bc9f0b8e6,43,49),(0xab6a1225ec3662131f9f6a,43,54),(0x9fa6ffaf94e536cf05dac7,47,47),(0x2f810f45dfaa71d9759268,49,50),(0x5357ab88aac51092033b2fa,50,50),(0x1ff99a9b85838bc5d0210a,54,56),(0x72160a1ba976f138ae27b72,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xd5a9f4ebd59fd959faaed4,![1,-4,0,1,-1,2,1,-2,0,0,4,1,0]),(0x489c437052ca90bff52200,![3,-2,-4,1,0,1,-3,3,1,1,-1,-2,-2]),(0xb877115005aad1b57d2f30,![2,-1,-2,1,3,2,1,-3,0,1,-4,0,4]),(0x8c8c77476946e366bc2498,![3,0,1,-4,-2,1,0,1,-2,0,0,0,1]),(0x8ba0590670c2ea79334,![34,4,13,-40,-16,8,-5,9,-19,-1,-3,2,8]),(0x2d39e83bc96059127a419c,![0,1,0,0,-2,1,-1,0,-1,0,-2,4,0]),(0xdd96b31f50ff73a4ed8,![36,-31,37,11,26,-13,-6,-32,-19,-16,38,37,40]),(0x233103fc737c74c05345c,![10,1,-19,-14,-4,-1,7,8,-18,31,-4,-10,40])]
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
theorem conclusion : AffineWireTree.Solves t7419 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7419

namespace W113Vega13.C00.N7423
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7423
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7423.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xd9e281d0aeb80c0,0x1012010001111,[.raw 2 0x1df7f55 10 0x13b020133012c012b06]⟩,⟨2,0x1bddc55f43954bda,0x110210001111,[.raw 2 0x35f7f55 8 0x136020004013302]⟩,⟨2,0x3a8be76345b0d70,0x2110010001111,[.raw 2 0x35f7f55 8 0x139020304013302]⟩,⟨2,0x4ab7fa4d4d4d01a,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13902013002]⟩,⟨2,0xc8feef27095a1e4,0x1210010000111,[.raw 2 0x1df7fd5 10 0x139020130012c012b06]⟩,⟨2,0xbee0e712d51ac6c,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x565f24ccfb6e420,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2788318a01217dc,0x1121110000,[.raw 2 0x3f5d5ff 16 0x133012f012e012c012b0a0139020304]⟩,⟨2,0x87ad59abeb50c48,0x1121111000,[.raw 2 0x3f5d57f 14 0x130012f012e012c012b0a013902]⟩,⟨2,0x8b0037cfbc0dbc4,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0133012b06012c02]⟩,⟨2,0xa54e115a40546e0,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0x4547f80a619c32e,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0x1fac627666071c0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020306012c02]⟩,⟨2,0x1664057e1604b406,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x6dac8067de98ec0,0x1010010200110,[.raw 2 0x1df7fd7 25 0x13a013901330605380535052e052c0a2b041c021704121411]⟩,⟨2,0xe84db9c64f338be,0x1010010201110,[.raw 2 0x1df7f57 27 0x13a020c040f3805350a330f2d0f2c0f2b0220021d021704121915]⟩,⟨2,0x8e563ff49eb1c6e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x5353b4707032c82,0x1001010110200,[.raw 2 0x1f775ff 8 0x134020138020304]⟩,⟨2,0x15f90ad3b2d53606,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020136020604]⟩,⟨2,0x37e71891a2d2d32,0x110101000112,[.raw 2 0x35ddfd7 8 0x13802012d020304]⟩,⟨2,0x231d2d679c9bdac,0x110101000211,[.raw 2 0x35ddff5 8 0x138020134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7423.length) := [(0x4c9d52b9672f2eb8,3,24),(0x7fe335c8b2b6d78,3,40),(0xa0f17014950b480,3,45),(0x156261713fd972ca,13,57),(0x4d258d1d02b611dc,13,58),(0x26ea617585348146,15,59),(0x5b559308a34174a,16,57),(0x2b0ff7f5b9812dba,17,51),(0x15724ef6b3ec5786,17,57),(0x1b257299e08baae2,18,43),(0x2a5e1c8ff4f0252a,18,46),(0x82d521e96f2100c,20,58),(0x1d21413db32df1de,21,53),(0x512f52de3581f240,22,46),(0x2a39f88f14d6c86,22,53),(0x14e9f0ab68108f76,22,54),(0x49299470ac4ad34,23,36),(0x6e018a32e7442938,24,48),(0x71b1265ccf5dfe42,24,58),(0xa8f1394a5a3183d2,26,57),(0x3c58756f566f1db2,26,58),(0x7f4342fcbfe7da4,29,29),(0x224d54ddddbe0a44,29,33),(0x16b3a6a2ea798d32,29,43),(0x88cef4d3003c02d8,29,45),(0xe5e525c5d26c5e6,29,46),(0x40b5e5b295ced0a0,29,52),(0x31b19efc24001822,29,58),(0x1b108043559176ea,31,59),(0x36bd748a695977a,32,53),(0xaeff78f848014ba,32,59),(0x5acd4436c62a9f90,33,48),(0x4d8a1af245d0bc48,33,51),(0x6e080ab24ea5e16,33,55),(0x3673986a9578cc82,33,57),(0x3e83e5fff72dc9dc,33,58),(0xe797b8d33305872,35,43),(0x75ba9295777b790e,35,54),(0x72dc502410bd14a0,36,36),(0x1106f74f9c7ca20ae,36,45),(0x10a7d9c78e13448c2,36,47),(0x39cea0118d73abc,38,59),(0x35509c8dc8530e8,39,56),(0xea0201fe451ae6,39,59),(0x3203c8fa7d08d79,40,45),(0x10851682e48c35d,40,46),(0x3c589069e17d832,40,53),(0x455fcd07f535498,40,59),(0x268a68ce15e3bf0,41,58),(0xdfa0a859d7ac8947,43,43),(0x1eb4e70eeeff7f8c,43,48),(0x59fdff038bfc3ba0,43,49),(0x4b21b97c407af8b8,43,51),(0x494068ea5fdd7e71,43,55),(0x550147bc2471d07b,45,45),(0x220170a693510f72,45,54),(0x5dbc99a0e6bb092d,47,47),(0x8b6aeabfeb6dd9fe,48,52),(0x8e46000393dd6fb5,49,52),(0x26265baf298191da,49,57),(0x40ef33107ff3e7ea,50,50),(0xba04b63fa2506d18,50,51),(0x80a88fb1cab7f68,50,56),(0x707c580542c2b1fe,51,56),(0x1e03dda9d0c9c56f,53,55),(0x1d465f856177c2157,54,56),(0x2c9b04a2ab34f2c3,54,57),(0x29f6ef9e034918f6,54,58),(0xbb7f0a149060ed77,54,59),(0x405471a966a65700,57,57),(0x68f8ae0193031fb1,58,58)]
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
theorem conclusion : AffineWireTree.Solves t7423 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7423

namespace W113Vega13.C00.N7424
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7424
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7424.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x1ce5e52e1f275242,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13902013002]⟩,⟨2,0x160935d3d77e29be,0x1210010000111,[.raw 2 0x1df7fd5 10 0x139020130012c012b06]⟩,⟨2,0x594069050a516838,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13202013b020a0203020008]⟩,⟨2,0x195c7eba46d993c8,0x1001010201110,[.raw 2 0x1f77f57 10 0x13102013b020a020006]⟩,⟨2,0xaddd02d35d2e322,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x165249e8055b3d80,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x178c121807370dc2,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x36c30425f312bfce,0x110210000111,[.raw 2 0x35f7fd5 10 0x1380136012d06013002]⟩,⟨2,0x3ea3ace9003a6bba,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0x6055deb343dbf92,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0x217ebe1778407438,0x110201000111,[.raw 2 0x35fdfd5 10 0x1380201360130012d06]⟩,⟨2,0x19f90d07cccce3de,0x1001010110200,[.raw 2 0x1f775ff 8 0x134020138020304]⟩,⟨2,0xaa0ef920440c7b8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x81c5625d03b267a,0x1001210110000,[.raw 2 0x1f775ff 12 0x1360133012d060138020304]⟩,⟨2,0x1028aed37448c756,0x1001210111000,[.raw 2 0x1f7757f 10 0x1360130012d06013802]⟩,⟨2,0xf0385cf843662b2,0x110101000112,[.raw 2 0x35ddfd7 8 0x13802012d020304]⟩,⟨2,0x118b1399664d1bde,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304012d02]⟩,⟨2,0x2a48e09ec7a4d03e,0x1121111000,[.raw 2 0x3f5d57f 27 0xa3b053505300a2f0a2e0a2c0220021d0418021714031417013902]⟩,⟨2,0x1c63bce54b0e10fc,0x201101110000,[.raw 2 0x3f5d5ff 21 0xf3b05370535041d02180212020e0f0f0139020304]⟩,⟨2,0x18ba2c1d719ccafa,0x10120101100,[.raw 2 0x3ddf75f 23 0x12f02053b0539053605350f2e052b0412020e040d1413]⟩,⟨2,0x27a753e6bc526736,0x10110201100,[.raw 2 0x3dd7f5f 25 0x12f02053b053905320531052e14230221041d04120a0c0f15]⟩,⟨2,0x260b197522ae31c8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020306012c02]⟩,⟨2,0x1cb61a0b1ab8e0b2,0x1010010201110,[.raw 2 0x1df7f57 27 0x13a020c04193b14380f35232d0221041d061c061b081204113715]⟩,⟨2,0x9773e6388b94488,0x1001020111001,[.raw 2 0x1f7f57d 25 0x12d0203040f3b053a0a3819360a330a2f0f2e0220080e1e13]⟩,⟨2,0x27ca8bf687ab40da,0x1011010101200,[.raw 2 0x1d7777f 10 0x137020138012e012b06]⟩,⟨2,0xff922bd5aa04d12,0x110121000110,[.raw 2 0x35ddfd7 25 0xf3b053a0a3819360a330a2f0f2e0220080e1e13012d020304]⟩,⟨2,0xc3b4e0ac0a33638,0x110101210001,[.raw 2 0x35dddfd 10 0x13b020a020006013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7424.length) := [(0x7bee80218373a04,0,40),(0xd9d0068b2d301ae,3,38),(0x46e35659785052fec,12,33),(0x8556f145655f4524,13,53),(0x14426856c958565e,13,55),(0x419ce8e86aa2fe1c,14,54),(0x23b0ea78ef10af78,14,57),(0x9035b2b6e5647232,14,59),(0x241df6ebc0877708,16,46),(0x18c2472bd1accaf0,16,53),(0x45831d24d75b87a4,17,48),(0xccfe40a191709006,17,51),(0x9d9854dd9bfb6478,17,57),(0x2b2616a32788f8c4,18,43),(0x2aa6532ea2bdb2a4,18,45),(0x73bbfd464e6e49ea,18,59),(0x58f49a81caba4fc,21,29),(0xb3265d549940cd2c,22,43),(0x905c38d5d62f465e,22,46),(0xa4baea37d36d7f4,22,54),(0x24b0f8fbadffe020,22,59),(0x2199a722183f2590,24,36),(0x25ca33c6cd099041e,24,48),(0x1536bf8ac1b1faf1a,24,57),(0x1810068807fbdd720,24,58),(0x134d903f2b26aded6,24,59),(0xf9ccc40cb4b8ce4a,26,57),(0x525a5162ea0bb77e,26,58),(0x21c5807911465fe8,29,29),(0x1a66d17757c80da0,29,32),(0x13521f5b02174974,29,33),(0x335ad7be7b49391a,29,45),(0x9a9eb1151889676,29,46),(0xa0af6b931ccfbc8,29,47),(0x116d54f2d868d9f60,29,52),(0x6562e765c7b182b2,29,53),(0x116b381590e2c78c,29,58),(0xd37a479fb97981e8,33,36),(0x3e0189aa4a10f5f0,33,48),(0x987b738f8cdf8330,33,54),(0x6d3db2c4f02c1b3c,33,58),(0x589a86d3c939b6f8,33,59),(0x3221ffca91a8fa606,34,52),(0x813beef0b6e79c,38,57),(0x8e8bdb8af35bb6b,39,46),(0x1e7376a84b7a0add,40,45),(0x2072e641b2a66fea,40,55),(0xda2893a82a1de15,40,56),(0x26f817cfa22153cd6,43,43),(0x96206d845b94a008,43,48),(0x5d9f23e61c051ac7,45,45),(0x4858dfcad53b8c8f,45,53),(0x175738755e92f5089,47,47),(0x1c9e32dde54eabf28,47,56),(0x2b0808cc13f377a33,48,52),(0x602ca2174dcead63,48,53),(0x66367f14c242304,48,56),(0xc1c887e19bc4b898,49,50),(0x1c72b9918220716fc,49,57),(0x2bec5ad80196286e4,50,50),(0x1471cc48686baf5a5,52,58),(0x31fc49eec2aad9aac,54,55),(0x2eac31d483ce72028,54,56),(0x1b262df9a89dcb779,56,59),(0x1fab28258dfc9bc06,57,57)]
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
theorem conclusion : AffineWireTree.Solves t7424 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7424

namespace W113Vega13.C00.N7425
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7425
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7425.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,22287,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201380137012e06]⟩,⟨2,79501,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020136020604]⟩,⟨2,41009,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x205d0,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,2574,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,33297,0x1001010111200,[.raw 2 0x1f7757f 10 0x137012e012b06013802]⟩,⟨2,0x2831d,0x2010101110,[.raw 2 0x3ff7757 8 0x13502013a020a04]⟩,⟨2,31339,0x1010201110,[.raw 2 0x3f77f57 12 0x13502013a02240223020a08]⟩,⟨2,0x1bef9,0x10210101100,[.raw 2 0x3df775f 8 0x12f02013a020104]⟩,⟨2,76303,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,39945,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f02013a0223020106]⟩,⟨2,1988,0x1101001210011,[.raw 2 0x177ddf5 10 0x13a0223020106012f02]⟩,⟨2,0x1c613,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13002013902]⟩,⟨2,28362,0x2110010001111,[.raw 2 0x35f7f55 8 0x139020304013302]⟩,⟨2,15948,0x1210010000111,[.raw 2 0x1df7fd5 10 0x139020130012c012b06]⟩,⟨2,24246,0x110121001110,[.raw 2 0x35ddf57 8 0x136020604012d02]⟩,⟨2,13254,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,6364,0x110101201110,[.raw 2 0x35ddf57 12 0x13801360130022308012d02]⟩,⟨2,16524,0x110201000111,[.raw 2 0x35fdfd5 10 0x1380201360130012d06]⟩,⟨2,15908,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,23287,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1380137012e06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7425.length) := [(6307,0,0),(12654,0,1),(12712,0,2),(12425,0,3),(12683,0,4),(12969,0,5),(12444,0,6),(12832,0,7),(12545,0,8),(12988,0,9),(12860,0,10),(12804,0,11),(12543,0,12),(6865,1,1),(13878,1,2),(12503,1,3),(11793,1,4),(12251,1,5),(13064,1,6),(12918,1,7),(13529,1,8),(12326,1,9),(11750,1,10),(12060,1,11),(13659,1,12),(6931,2,2),(13067,2,3),(12206,2,4),(12057,2,5),(13289,2,6),(12572,2,7),(13904,2,8),(11762,2,9),(11696,2,10),(12101,2,11),(13871,2,12),(0x7b8db,3,3),(12761,3,4),(13132,3,5),(12448,3,6),(12659,3,7),(12797,3,8),(12535,3,9),(12357,3,10),(12774,3,11),(12940,3,12),(0x2807f2,3,43),(0x156ae7,3,45),(0x2da50,3,46),(0xc742a,3,47),(0x11e8d8,3,55),(0x10f7b2,3,57),(6443,4,4),(13363,4,5),(12711,4,6),(12919,4,7),(12386,4,8),(12953,4,9),(13180,4,10),(13145,4,11),(11664,4,12),(6445,5,5),(12794,5,6),(12555,5,7),(12385,5,8),(12817,5,9),(13257,5,10),(13166,5,11),(12318,5,12),(6037,6,6),(12604,6,7),(13037,6,8),(12682,6,9),(12541,6,10),(12540,6,11),(13009,6,12),(0x227de7,6,53),(6394,7,7),(12327,7,8),(13170,7,9),(12920,7,10),(12742,7,11),(13165,7,12),(7161,8,8),(11367,8,9),(11970,8,10),(12225,8,11),(13016,8,12),(7008,9,9),(13404,9,10),(13040,9,11),(12793,9,12),(6830,10,10),(13321,10,11),(11663,10,12),(6595,11,11),(12001,11,12),(7137,12,12),(0xe7cf4,12,43),(57716,16,58),(3399,22,32),(40433,22,43),(0x38231,22,46),(0x40b03,22,52),(0x1b241,22,58),(0x6a28a,24,35),(56198,29,35),(0x1caee,29,46),(0x1d069,29,51),(0x2d01d,29,58),(0x2110d,32,51),(67867,32,53),(0x334f2,33,51),(0x22523,34,43),(0x7bc34,34,45),(0x1758e0,34,52),(0xe3c5a,35,47),(0x17ac14,35,52),(0x3c1e7,35,53),(0x29071f,35,58),(0x2d4c6,36,43),(0x1e1d1c,36,55),(0x141dc5,36,58),(3774,38,53),(2757,39,46),(9370,39,55),(4615,39,58),(8294,40,55),(0x53a9c,43,43),(0xa6516,43,49),(29829,43,57),(0xba404,44,55),(0x3d9eb,44,58),(0x4347d,45,54),(0x421ac,45,57),(0x8fa48,46,48),(0xc0612,46,55),(0x73fe7,46,56),(0xf2cd7,47,47),(0x1897ed,47,48),(0x42d54,47,53),(0x54441,47,58),(0x2b690,48,58),(0x8b810,50,53),(0x97b94,51,51),(0x59f6d,51,52),(0x7343d,51,53),(0x181d3f,51,58),(60804,52,53),(0x378eb,53,57),(0xdf084,54,55),(0x17092f,54,56),(0x880e9,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(665,![7,-17,-6,7,-28,4,40,20,1,-2,-10,-2,-15]),(357,![5,-34,-40,-4,22,17,-9,3,-34,25,33,22,-34]),(14083,![4,-3,-3,0,0,0,-3,3,3,-1,0,-2,2]),(643,![6,12,-3,-40,-6,-14,5,3,8,3,14,-5,-10]),(61532,![0,1,0,0,-1,-1,0,2,-4,4,0,-1,4]),(158,![2,12,-3,-4,-15,-10,0,20,-35,40,-4,-7,36]),(104,![33,18,-30,21,34,-36,40,-17,-3,-13,11,6,20])]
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
theorem conclusion : AffineWireTree.Solves t7425 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7425

namespace W113Vega13.C00.N7428
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7428
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7428.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x6e4415a8429d702c1fd6f4,0x1002010101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x9a964d12768c55072fd7c2,0x1000210101100,[.raw 2 0x1ff775f 24 0x13b022404012a01290128012701261421461d141a01af11]⟩,⟨2,0xdc8c6f9d0b61d4cfbd9d22,0x1001020101100,[.raw 2 0x1f7f75f 21 0x13b020536052d0a240220021f021d0219020d0a11]⟩,⟨2,0x8de3d0ba96d0e243a23e58,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13b022404322c012902842328203e1d141a141614130a0d01cd13]⟩,⟨2,0x674bf875c501bcbbe3c4e2,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0x5c10649ca3390254f8fd0e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x42fd0725700cc43b1be868,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201380137012e06]⟩,⟨2,0x8e6078e5661670cca71f78,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020136020604]⟩,⟨2,0x6b7b3144246b7fdf350ac,0x110100121100,[.raw 2 0x35df75f 8 0x12b020a04012e02]⟩,⟨2,0x18c1292bec263e81b3c58,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013a0130012c020008]⟩,⟨2,0x5cefd8a881858e5ee7f86c,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x133020136020004]⟩,⟨2,0x2de1b084a6f4f541bbf938,0x1010010201110,[.raw 2 0x1df7f57 32 0x13a020304373955381e336e2d552c6e2b012a0a200a1d0a1b0a19201201be19]⟩,⟨2,0x1c8825e789d7b1ca8aee92,0x1010010200110,[.raw 2 0x1df7fd7 27 0x13a0205390535052d052c0a2b0221021f041c021b021908121e17]⟩,⟨2,0x18e0c81a775ce91db7df8e,0x11011200011,[.raw 2 0x3d75ff5 14 0x13a0139012c020008012b020c04]⟩,⟨2,0x6c091f3fb0feb66af128fa,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304012d02]⟩,⟨2,0x1af4af6700c4afcc123e66,0x110121010011,[.raw 2 0x35dddf5 21 0x536052d0a240220021f021d0219020d0a11013b02]⟩,⟨2,0x166afbb4fb75731b96c040,0x110210000111,[.raw 2 0x35f7fd5 10 0x1380136012d06013002]⟩,⟨2,0xe666f8b47fe8d016dea7c,0x110201001111,[.raw 2 0x35fdf55 12 0x13802030401360133012d06]⟩,⟨2,0x2316c1f6846274f804d2ec,0x1101210001,[.raw 2 0x3f5ddfd 14 0x1390138012d06013a020b020306]⟩,⟨2,0x14997c0f6ed51745ca1960,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x1380130012d06013602]⟩,⟨2,0xca7c9b8ddcefc3b24413e,0x101101210000,[.raw 2 0x375ddff 14 0x133012c012b06013a0203020006]⟩,⟨2,0x226849064d89e3fed4902a,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x241a4ecf961ff0f9e4f6c2,0x1001021010011,[.raw 2 0x1f7ddf5 25 0x12e02053b053a05380536232f142c282b01280610060e3c15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7428.length) := [(0xf626f51a93491729636ec,3,38),(0x7459997d18ac74dd09b40,3,40),(0x95a23e85803eda40eb2550,13,13),(0xa3b6fa1dd5965115f4cff0,13,18),(0x4ef14274bf523264bf8688,13,22),(0x44893aaf9e35cee3274f0,14,16),(0xf60bd2b5b8708746e8554,14,31),(0x4c9f003073cbfeec9646b8,15,16),(0x4ebc6c7d66a602a7ddd8fc,15,18),(0x46e27a9f30fc550aea8c40,15,22),(0x1cc9d6c6fb67c123e60c8c,15,33),(0xd24bbe06022a9780a7b71a,15,43),(0x3d46dbda52447943c3a784,16,33),(0x56c6f1cbe57560cf0784b8,17,18),(0x4af74f584ba1b1e9575842,17,43),(0x94563cf27a0f48a1864a9c,18,24),(0x372c73a601291dbeb20c90,18,26),(0x95a1b641e94ec4453cdbd0,18,33),(0x507b903e69809a1dea7ea,18,38),(0x916811060e9c089d20638e,18,46),(0x81114d53e10e0610f6d928,18,52),(0x2da31f93c60cc40a453da8,19,43),(0x3eef83760564b3a57efaa0,20,32),(0xe5ec9ab18852c98907f6f0,20,58),(0x159f8ae77540af5876fcfc,22,31),(0x91aa3ab35ab2bead0958b4,22,33),(0x1eaf741ba96e19d156e80,22,40),(0x198b12c746723364fa5a54,22,46),(0x398a3ee1e603a1751b9e28c,24,35),(0x1ed8b201d950abb4dfa144,25,26),(0xe4fe45e3d37ad84f024684,26,35),(0x26df3d857df2bd41978e844,26,58),(0x45ce5cd999dc68c91e3ac8,29,29),(0xbfc48aadb4d61cf857e768,29,32),(0x183fcc5d14b77c9aff90,29,39),(0x235e5355f4dc1927823a40,29,41),(0xdf184929c5ce368df2fce,29,42),(0xc4d70f39809f06a3aa9e76,29,51),(0x140a1be01bf18bbd71adf0c,29,57),(0xb921af0df22ad0b18a1f60,31,31),(0x514d3bcb3a6d26cc6aa744,32,33),(0x11b3bd05aa4989c52f0678,33,33),(0x1da2bd54d24b8f596278e,33,42),(0x31ac65a00946e5bf5abe4,34,38),(0x2348dbe17f360fdf53025a,35,38),(0x7954ca312f21be92f79692,35,41),(0x5c53e88c881c74ff0f3e06,36,38),(0x74a83c436c524860f0c04,36,42),(0x32c22232f531d23243b87,38,57),(0x2587ce6363be06e9b7acaf,38,58),(0xf11194c64f0a4f923d55b,38,59),(0x6082466f72e0d9b20620c,39,44),(0x5ba434675b734ec61d185,39,46),(0x74b0113cc0c871bf265f7,39,51),(0xce2c9c7236efdcb092e56,39,54),(0x27eed19cc2547c07a7bc95,39,56),(0x183f92ab148a52fe018ee5,39,58),(0x421c2da22fe55354fb37aa,39,59),(0x1587b7a944b6f145d09,40,40),(0x4cafa3fba51f0754f17d7,40,45),(0xcb82d7dd918c5382ef239,40,47),(0xe4ec9073b6a19b7e614e3,40,57),(0x251a686fdc3f2c2a161ea6,40,59),(0xa381a4233dd7722a0776c,41,58),(0x2e3be5753e490ce032280d,41,59),(0x15a0cc726f6b9d6862d592,42,46),(0xb4be0efb6af651068b25a,42,54),(0xdcabb39de1ca536c14b13,42,57),(0xd796e2e396bfc9106ab1fb,57,57)]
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
theorem conclusion : AffineWireTree.Solves t7428 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7428

namespace W113Vega13.C00.N7429
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7429
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7429.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1cd03,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201380137012e06]⟩,⟨2,37471,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,20642,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,75073,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13902013a020b020006]⟩,⟨2,21572,0x1001101210000,[.raw 2 0x1f5ddff 10 0x1330201360223020006]⟩,⟨2,0x394f0,0x1001010100120,[.raw 2 0x1f777df 8 0x13202013b020304]⟩,⟨2,20450,0x1001010101120,[.raw 2 0x1f7775f 6 0x13102013b02]⟩,⟨2,18883,0x1001010121100,[.raw 2 0x1f7775f 8 0x134020304013b02]⟩,⟨2,60284,0x110101000112,[.raw 2 0x35ddfd7 8 0x13802012d020304]⟩,⟨2,41768,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304012d02]⟩,⟨2,92485,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,31871,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020306012c02]⟩,⟨2,0x1933f,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020136020604]⟩,⟨2,5507,0x101101210000,[.raw 2 0x375ddff 14 0x133012c012b06013a0203020006]⟩,⟨2,3631,0x110101011021,[.raw 2 0x35ddd7d 8 0x13b020304013202]⟩,⟨2,43955,0x110210001111,[.raw 2 0x35f7f55 8 0x136020004013302]⟩,⟨2,20805,0x1110210000111,[.raw 2 0x15f7fd5 12 0x1380136012d020c08013902]⟩,⟨2,49619,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201340224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7429.length) := [(1522,0,0),(4188,0,1),(4876,0,2),(4874,0,3),(4727,0,4),(4760,0,5),(4339,0,6),(3453,0,7),(4856,0,8),(4006,0,9),(3635,0,10),(4128,0,11),(0xe1476,0,12),(0x18eb2d,0,54),(1996,1,1),(5394,1,2),(4956,1,3),(4445,1,4),(5286,1,5),(3965,1,6),(3307,1,7),(4622,1,8),(3270,1,9),(3355,1,10),(4544,1,11),(4393,1,12),(2137,2,2),(3670,2,3),(4997,2,4),(4364,2,5),(3419,2,6),(4425,2,7),(2962,2,8),(4148,2,9),(3553,2,10),(4542,2,11),(3992,2,12),(52409,2,54),(1292,3,3),(3729,3,4),(4080,3,5),(4677,3,6),(5135,3,7),(2922,3,8),(5750,3,9),(4003,3,10),(4014,3,11),(0x37e62b,3,12),(51824,3,24),(6546,3,38),(0x231ac1,3,45),(0xc02ea,3,52),(0x3cce5b,3,54),(0x136759,3,55),(1168,4,4),(4415,4,5),(5872,4,6),(4112,4,7),(4333,4,8),(4985,4,9),(3968,4,10),(4679,4,11),(4141,4,12),(2090,5,5),(3909,5,6),(4431,5,7),(3274,5,8),(4232,5,9),(3897,5,10),(4636,5,11),(4495,5,12),(1552,6,6),(4702,6,7),(4183,6,8),(3851,6,9),(4950,6,10),(4007,6,11),(4451,6,12),(1896,7,7),(5733,7,8),(4001,7,9),(4742,7,10),(4053,7,11),(4525,7,12),(1797,8,8),(5268,8,9),(5127,8,10),(4012,8,11),(3656,8,12),(1683,9,9),(5237,9,10),(4216,9,11),(5086,9,12),(2588,10,10),(3599,10,11),(3906,10,12),(2148,11,11),(0x1de7ac,11,12),(0x2a5a2,11,56),(1752,12,12),(0x25ba0,12,14),(62891,12,18),(0x770ff,12,29),(0xd2ebc,12,33),(0x165272,12,35),(0x2f488,12,43),(0xae63c,12,44),(0x6bade,12,56),(0x460a4,14,34),(0x3792e,14,54),(33382,14,56),(0x3b7eb,14,58),(0x5772d,18,46),(0x4011d,18,52),(0x66f75,18,55),(0x4d184,24,35),(0xbcc70,24,36),(4961,24,39),(11115,24,40),(0xbf976,24,58),(2088,29,38),(5202,29,40),(0x40c78,29,43),(38115,29,45),(1168,29,46),(36460,29,58),(40540,31,50),(8349,32,50),(74961,33,54),(77573,34,46),(0x1a125f,34,52),(0x18367e,35,50),(0x413cf,36,50),(0x2ac1d0,36,55),(0x29627d,36,56),(3510,39,55),(6169,40,53),(1829,40,56),(0x657d4,43,43),(0x7185e,43,48),(0x75a0d,43,49),(10643,43,51),(0x322d9,43,54),(0x98bbb,44,55),(33658,44,56),(25821,45,49),(0x346eb,45,58),(82982,46,54),(34005,47,50),(0x4c598,47,53),(0xb3634,50,58),(0xd794f,54,56),(0x867dc,55,58),(0x46d39,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(70,![22,29,31,1,5,22,-19,-18,-30,-26,-40,21,3]),(512,![13,5,-16,-40,3,3,-5,18,-26,24,-11,-11,-30]),(1189,![34,11,-9,10,29,-6,-40,13,-25,-27,8,11,13]),(1688,![19,34,-11,-25,-25,-23,20,22,-40,34,8,7,5]),(679,![26,-9,21,-2,-40,13,20,-6,6,-5,-6,12,0]),(423,![20,27,18,-6,-5,-7,-40,29,-13,-25,-5,11,2]),(379,![11,16,-6,1,-6,-9,14,4,-40,27,7,-1,13])]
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
theorem conclusion : AffineWireTree.Solves t7429 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7429

namespace W113Vega13.C00.N7430
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7430
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7430.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1f492fd7c1e648,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201380137012e06]⟩,⟨2,0x25de224d3c8238,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x1cf2fea3b513f4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x27019165e94b54,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0x391b2cc3a8516a,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0x92c52bce9f1108,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13202013a02240223020a08]⟩,⟨2,0x1eb2aa6d1c566a,0x1002010100110,[.raw 2 0x1ff77d7 8 0x13202013a020a04]⟩,⟨2,0x8e6f109ac62fc,0x1001010111200,[.raw 2 0x1f7757f 10 0x137012e012b06013802]⟩,⟨2,0x1deb6eee9581fc,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1380137012e06012b02]⟩,⟨2,0x82fe9a912588d6,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x1d783f817d5c44,0x1010120101100,[.raw 2 0x1ddf75f 12 0x12f020c04012e012c012b06]⟩,⟨2,0x6eec629969c20,0x1001210111000,[.raw 2 0x1f7757f 10 0x1360130012d06013802]⟩,⟨2,0x2974ae5518aafc,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020136020604]⟩,⟨2,0x2a03f150d6a73e,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x133020136020004]⟩,⟨2,0xb58597b7308ca,0x110101201110,[.raw 2 0x35ddf57 12 0x13801360130022308012d02]⟩,⟨2,0xe06464ebf1c00,0x112101011001,[.raw 2 0x35ddd7d 8 0x13a020a04013202]⟩,⟨2,0x43d85f1bf04a84,0x1101211000,[.raw 2 0x3f5dd7f 14 0x1390201380136012d0223020c0a]⟩,⟨2,0xca43372fa3332,0x110101211001,[.raw 2 0x35ddd7d 12 0x13a02240223020a08013202]⟩,⟨2,0x14db25ad8acd1a,0x101021010011,[.raw 2 0x377ddf5 12 0x12e012c012b06012f020c04]⟩,⟨2,0x12ff46d772768a,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x1780056ea79f78,0x110201000111,[.raw 2 0x35fdfd5 10 0x1380201360130012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7430.length) := [(0x1390c871b4327d4,3,13),(0x31abba00edc76c,3,14),(0xc79bea6f5fbcd0,3,15),(0x3c4857cadd2d58,3,26),(0x4942c067c067880,3,45),(0x2d565ecbb07d88,3,52),(0x313df8a7197ad0,3,55),(0x15943609f8f735a,10,58),(0x1be9e004aac5384,12,13),(0x16fadc120aadb10,12,15),(0x4978de6ca519c50,12,26),(0x91b855562cfb78,12,33),(0x168be2a008fef56,12,43),(0x1034ebde470f806,12,54),(0x5badafcc4492b2,13,58),(0x3f0a4f64ee1824,14,44),(0x3df94a55820768,14,56),(0x1441a4ddebd30,15,22),(0xa333bd776bb03c,18,46),(0x685eec3b9dbb4e,18,47),(0xa89e3ef82479e8,22,43),(0x2de437783b2592,22,45),(0xac84ffa61429f4,22,47),(0x3c81ad0948825c,22,54),(0x1696e72de5aac88,24,36),(0x403a8e1f5b860,24,57),(0x12aa966a3dee14,29,33),(0x58ce012c2b580a,29,45),(0xe25fc5bcba6f48,29,46),(0x76e2b4a1f8c9e2,29,54),(0x98e6b51b65e550,29,55),(0x2468c1611b5080,29,58),(0x15f8222327920c,31,56),(0x1056986dd2e0ada,32,58),(0x157ad2ed1f0d38,33,34),(0x361dcc58f5dfbba,34,52),(0x1e1529f34e7eb3c,35,45),(0x2278fb6ad522476,35,46),(0x82ba0b6818b78ea,35,52),(0x2cf784ac558f89a,35,54),(0x6e1c065b8d3ca2c,35,58),(0x2d9f48ece8e8b3a,36,43),(0x102076cc348088e,36,45),(0x4346b47a612acd2,36,47),(0x11de43e7fba6ede,36,50),(0x81e7a2d86e7d854,36,55),(0x5ba9ebceac89b7c,36,56),(0x4941ba92e126dcc,36,58),(0x9d5615c63d732,39,54),(0xa7e25101cb638,40,45),(0xa536c4aed8618,40,55),(0x1afbceaa113192,40,58),(0x21d7062d88d2168,43,43),(0x813c99c158d6a3,43,49),(0x1073068e77551ab,44,46),(0x2acbf7790be79d3,44,55),(0xc2874c0cca588a,45,45),(0x2e95f73b91703a4,46,53),(0x1d001670d34d20c,46,56),(0x1973fa487f3d34d,47,47),(0x706b3767ae2f7a,47,56),(0x14ff8b9517ce08,47,57),(0x1ab79db0285161,47,58),(0x4c7b7b6fadde66,48,53),(0x1f0505af9ff5f5f,48,55),(0xf2d59af8805127,49,49),(0xf7f144a158fc2b,49,53),(0x10a680a603a763a,50,50),(0x24901cce17805e6,51,51),(0x3c2ea00e13f920,51,57),(0x236ebfbb6f5bd2,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t7430 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7430

namespace W113Vega13.C00.N7434
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7434
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7434.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x31cc01bd2d35d9be74276,0x1001010100120,[.raw 2 0x1f777df 10 0x132020137020a020306]⟩,⟨2,0x4183c62e415fbd24d5146,0x1001010101120,[.raw 2 0x1f7775f 8 0x131020137020a04]⟩,⟨2,0x363d55f60b77f6f3d7b4e,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x36f9cf30128e4f2885d0c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xe1ed2df6c052c3b75358,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201380133012c020008]⟩,⟨2,0x23683fba3758251bbf2f8,0x1001101210000,[.raw 2 0x1f5ddff 12 0x133020138012c012b020008]⟩,⟨2,0x475dea3e0a32fecf23c54,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x133020136020004]⟩,⟨2,0x4ad3bfabcd56e2c22a794,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020136020604]⟩,⟨2,0x560db8f06d657f4a7646a,0x1001010121000,[.raw 2 0x1f7777f 23 0x1390205370a3414240a2208210220041d0215040e1913]⟩,⟨2,0x1e1009f2bd08732be8974,0x10210101100,[.raw 2 0x3df775f 32 0x12f02323a0539019b37323201272a1d14181e120a110c0e080d01d20c01cd19]⟩,⟨2,0xd167e9dcd351f946ca6,0x10120101100,[.raw 2 0x3ddf75f 28 0x12f0250396937192b01270a1f0a1a0a190a180a122a0e1e0d019b17]⟩,⟨2,0x150066f3d6a4232d168bc,0x1001010120100,[.raw 2 0x1f777df 10 0x134020137020a020306]⟩,⟨2,0x35bac616ae72bf90f07cc,0x1010210101100,[.raw 2 0x1df775f 19 0x12f020c040a370535041d02180212020e0f0d]⟩,⟨2,0x8c6a847fffc295a242cc,0x112010001111,[.raw 2 0x35f7f55 10 0x13a012c012b06013302]⟩,⟨2,0x9fbb91c07b4f9d533884,0x1012010001111,[.raw 2 0x1df7f55 10 0x13a020133012c012b06]⟩,⟨2,0x7a9c6108356edbb8db4e,0x1010010101120,[.raw 2 0x1df775f 17 0x138020a370535041d02180212020e0f0d]⟩,⟨2,0x15da19e28f9f661144728,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x269787a2b03369efe2360,0x1100100211100,[.raw 2 0x17dfd5f 18 0x12b020c04013a01370133012f012c02230c]⟩,⟨2,0xb9364ebc5d183040c91c,0x100200111100,[.raw 2 0x37ff55f 12 0x12b02013a0133012c022408]⟩,⟨2,0xda807d1ca40e64309012,0x102101110000,[.raw 2 0x37dd5ff 10 0x133012c012b06013a02]⟩,⟨2,0x19b55317ee02f8572ebcc,0x1010010201110,[.raw 2 0x1df7f57 12 0x138020133012c012b020008]⟩,⟨2,0x35dec348f75836fe36aa8,0x10110201100,[.raw 2 0x3dd7f5f 25 0x12f02053a0a3705321e23021d021302120211020d0a0c1415]⟩,⟨2,0x128dcf5bd60298ab0130c,0x1001021110001,[.raw 2 0x1f7d5fd 8 0x12d020604013602]⟩,⟨2,0x4cf3d9135dd88d0ce5ac,0x1001101210001,[.raw 2 0x1f5ddfd 12 0x1330200040138012c012b06]⟩,⟨2,0x231ad76056353ea6b6dd4,0x110101011021,[.raw 2 0x35ddd7d 10 0x137020a020306013202]⟩,⟨2,0x287f8f8685ba2519d6716,0x110210001111,[.raw 2 0x35f7f55 8 0x136020004013302]⟩,⟨2,0xe4aba2b553d850000f4a,0x100121110000,[.raw 2 0x37dd5ff 23 0x14391e370533142f052b05250a230220080e0f13013a02]⟩,⟨2,0x6bc2c6e5b5ad0e3e3c10,0x101001210011,[.raw 2 0x377ddf5 23 0x5370535052b1423041d02190212020e0f11012f020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7434.length) := [(0x1d2f9880169927f8c8276,6,39),(0x117863106645ad1c5a4e8,12,15),(0x14813961e4d4b17390380,14,14),(0x28bce4866d5e8f0be90d0,14,18),(0x53781fcef50694a2687a,14,39),(0x3f59b8f16201740d9c19e,15,55),(0x18fb314651fcc09fd24314,16,43),(0x344433fd48daf9f48de3a,16,56),(0x473c0239be3a636060934,16,58),(0x61bcf308311419f21464c,17,18),(0x573b2526726225268c304,17,55),(0x2665d1aba856ea0c1c08,18,32),(0x3ab0c3c091d5324cc23b8,18,33),(0x5386fc500f78dd3654354,18,43),(0x151124a6c1168b0a523be6,18,52),(0x4cd2b9abe6e37d961db6a,18,55),(0x11240d721142415019804,19,55),(0xbb3c4462a2dcb4050d48,21,47),(0x72976f8fa06c30845e69e,21,53),(0x5b12626697ab7d6506516,22,50),(0xa6312c6d4c3b48c5124e2,22,52),(0xa1f5f787089ee76af9366,22,55),(0x8d04146e60ba9b32b57e6,23,47),(0x3ad5412ea764b92fb86374,24,35),(0x281d7b02b62840cdf6202,24,51),(0x74ac05b1b86940c10732c,24,56),(0x7f5ff95572b1a92f4f29c,25,57),(0x4d1372634ff81d690eaba,26,45),(0x675f3468cd56173d8e9d2,26,55),(0x6ac838bdc8e4c0983d592,26,56),(0x1fbe70789d89a00ee67c0,27,47),(0x82b5687167c690c7a3050,28,47),(0xbeaaf96e8f182503fa59a,28,55),(0x49a14a5770a2b30d1f844,29,29),(0xc2525117c96c7cfc39f44,29,51),(0x3fccb822894bf2a0ae7a0,30,47),(0x13eef9e1bf4d605df89d8,31,31),(0x1c57199a522787c970764,31,58),(0x1ffc2ddea69ac08f71728,33,36),(0x3b5230ede1e31213462a,33,40),(0xb5c89a5a0b0d3b7063f92,33,58),(0x107a44511cf976ad53d00,38,47),(0x87e3d2b75058528e351,38,48),(0x402fdcd05877e76d3a6d,38,57),(0x7b1b53ff5c607b41d828,39,47),(0x449e9b185d95b04bf3c6,39,51),(0xc93a2ec34d8e75119bd2,39,57),(0xc39e7cbc748948faa4ed,40,46),(0x70b2834a9c68001ffc84,40,54),(0x3006dd12648865223d44d,40,57),(0x36d6884b204b933d39ac0,40,58),(0x65ad8ed8289507003adb,41,45),(0x340c965244581faeb673,41,55),(0x675426cf99d3e3d054ed,41,57),(0x114a5ff777caaa0ab13ca,41,58),(0x557e57c1272a8e7c288d,42,47),(0x41de821d692ddd501453,42,50),(0x36861a68cfe8560746f5f,43,43),(0x3aed9dab4ea6f23ae581a,44,44),(0x12365ceea6a7365b408373,47,47),(0x16edff0b4ebd71f4770b5b,50,50),(0x1c17713a3896c5d6adf9f9,51,51),(0x3c058ab8b2de3e7b02c54,54,56),(0x3c906139c01a84cf77328d,56,58)]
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
theorem conclusion : AffineWireTree.Solves t7434 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7434

namespace W113Vega13.C00.N7435
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7435
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7435.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2526a5aabc1dc,0x1001010100120,[.raw 2 0x1f777df 10 0x132020137020a020306]⟩,⟨2,0x211b2a449308a,0x1001010101120,[.raw 2 0x1f7775f 8 0x131020137020a04]⟩,⟨2,0x10488049502d4,0x1001101210000,[.raw 2 0x1f5ddff 12 0x133020138012c012b020008]⟩,⟨2,0x1db6e8fb56c8,0x1011010200111,[.raw 2 0x1d77fd5 21 0x5340a240a22021d04160215020e0f0f013a020304]⟩,⟨2,0x58717b15fa9c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x90ec7c4d2f98,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xc9d201a02cc,0x1001010120100,[.raw 2 0x1f777df 10 0x134020137020a020306]⟩,⟨2,0x1d87ccf085b3e,0x1001010121100,[.raw 2 0x1f7775f 10 0x1340203040137020a04]⟩,⟨2,0x6cf37cc36314,0x110010201111,[.raw 2 0x35f7f55 12 0x138012c012b020008013302]⟩,⟨2,0x1abc6e7b72bd4,0x100101211000,[.raw 2 0x37ddd7f 21 0x13a02030405340a240a22021d04160215020e0f0f]⟩,⟨2,0x63ec6f41cb7c,0x1001020111000,[.raw 2 0x1f7f57f 21 0x1390223371934232f012a01290a21141f0e0e5511]⟩,⟨2,0x1925a4e76f9c8,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x63e7b5a7f31e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x38f239ae8e8e,0x110101010021,[.raw 2 0x35dddfd 8 0x137020a04013102]⟩,⟨2,0x25a0e1765a88,0x110101011021,[.raw 2 0x35ddd7d 10 0x137020a020306013202]⟩,⟨2,0x2d3b8e9cd374,0x110101211000,[.raw 2 0x35ddd7f 12 0x13a020a0203060132020004]⟩,⟨2,0x7c9033a15424,0x100101210000,[.raw 2 0x37dddff 22 0x13a02012a01290128012701261421141a461601af11]⟩,⟨2,0x9da695ff6e8,0x110101211001,[.raw 2 0x35ddd7d 12 0x13a020a0203020008013202]⟩,⟨2,0x776e3a6dc3c8,0x1111021000011,[.raw 2 0x157dff5 12 0x12c020c04012f012e012b06]⟩,⟨2,0x5fe80c2dc97c,0x101101210001,[.raw 2 0x375ddfd 27 0xa3a05350533052d052b021d021c021b0212020e14001417013802]⟩,⟨2,0x20cf624aade4,0x110101020111,[.raw 2 0x35ddfd5 23 0x5370a3414240a2208210220041d0215040e1913013902]⟩,⟨2,0x21f4822bff600,0x110121000111,[.raw 2 0x35ddfd5 21 0x23371934232f012a01290a21141f0e0e5511013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7435.length) := [(0xa53fd7ad7c9c4,0,45),(0xa2078b96a070,3,13),(0x1b36fe472c244,3,33),(0x16dbcc3ce7964,3,40),(0x49a0641ceabd6,9,58),(0xfae649ef3f78,12,15),(0x15a79bd73893a4,12,22),(0x28355a2806ba0,12,24),(0x200b65cb14008,12,29),(0x2876aa873f6cd8,12,33),(0x7932ae6f726a,12,38),(0xb27a5ba3b78e,12,40),(0x233fb28069ab3c,12,52),(0x11c3b538fa780,14,14),(0x1ab6e10e9fa68,14,16),(0x4e0264da8138c,14,18),(0x4e45a393ec6a,14,39),(0x3da42b06d38b6,14,50),(0x1baba09d216ba,14,54),(0x5ba8581ca9d76,14,55),(0x28381ac1b0fea,14,57),(0x4bfe955b401ce,14,58),(0x1507f1d890fb0,16,43),(0x793b28fa97b44,17,47),(0x9d922337cdcd2,17,55),(0x251ca3417db6a,17,58),(0x57a884438794,18,32),(0x705795c55d160,18,43),(0x28d9d8d29be76,18,57),(0x1d8df87b88d6e,18,58),(0x7d0a0d6b07c4,22,22),(0x2dbffe11a1502,22,43),(0x5992d891f0284,22,45),(0x230d82d9cb408,22,47),(0x739c7dde48dca,22,50),(0x3c1fa677e5bea,22,56),(0x8257f0edfa402,22,57),(0x67f5a867a42c8,24,36),(0x350493cec576a,24,45),(0xd0d2b451171c,24,47),(0x83a40cc4710b8,24,56),(0x8f1353398d598,24,57),(0x8a1640d73608e,24,58),(0x62c24e464dc38,27,47),(0x18abf9e6ea368,29,29),(0x106b12a635488,29,36),(0x10507b42f1ac,29,40),(0x3c40ffd8deb66,29,45),(0x16c2c96970470,29,55),(0x127510ffaaaae,29,57),(0x1a7546239e270,33,36),(0x3449c1e27973a,33,47),(0x74d721cc74ae2,33,54),(0xb6fd78a5905a6,36,43),(0x654ce582c6c4,39,51),(0x89b6ebf7f9e6,42,47),(0x67af0ab58dc99,43,43),(0x3c8a335ce986c,43,47),(0x6469267a11e9a,43,50),(0x11e2619f242ec2,43,56),(0x3de1b8c1ed433,47,47),(0x12d88f046f2b5,47,50),(0x18e06a9cfe9ac,47,51),(0x40bf5dba26fda,48,55),(0x846595ba17603,51,51),(0x27ddacdd869f9,51,58),(0x4990df512b24,52,54),(0x10db2d1eb4483,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 74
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
theorem conclusion : AffineWireTree.Solves t7435 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7435

namespace W113Vega13.C00.N7437
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7437
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7437.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x2e31a47afd4f51d400e02ce,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x5139a622117436c9f812ce0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x19029f04998c871571e1c9e,0x112010001111,[.raw 2 0x35f7f55 10 0x13a012c012b06013302]⟩,⟨2,0x2524860f0400cfc2d893032,0x1012010001111,[.raw 2 0x1df7f55 10 0x13a020133012c012b06]⟩,⟨2,0x3a53e67309a6738f4aca7be,0x1001010100120,[.raw 2 0x1f777df 10 0x132020137020a020306]⟩,⟨2,0x246ea6e4e08e59a627a2be2,0x1001010101120,[.raw 2 0x1f7775f 8 0x131020137020a04]⟩,⟨2,0x87f70d748ae857e1bfc698,0x1001010111200,[.raw 2 0x1f7757f 8 0x134020304013902]⟩,⟨2,0x13b1dff4787299a1bd801e0,0x1011011200011,[.raw 2 0x1d75ff5 12 0x1380133012c020008012b02]⟩,⟨2,0x171358dda66445b4ccb8012,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013902]⟩,⟨2,0xe94d958ae30f457953342c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2639bbbda7d386db6f3b49c,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x1a1bb1c7d76fe76d42cf73c,0x10210101100,[.raw 2 0x3df775f 27 0x12f02053a143705360a32052e081d021806120211020e280c2317]⟩,⟨2,0xe10487a9795ef48c4a20a4,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d020f39143814370a3501270a20021d021c041604122815]⟩,⟨2,0x1ce32073de9222cf356bf7c,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020136020604]⟩,⟨2,0x157af733c7c5692cd4b5f9e,0x1001210111000,[.raw 2 0x1f7757f 10 0x1360130012d06013902]⟩,⟨2,0x16c190eee3a18f720b528aa,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x133020136020004]⟩,⟨2,0xb52c36629f9ce98699eed2,0x10110201100,[.raw 2 0x3dd7f5f 25 0x12f02053a0a3705321e23021d021302120211020d0a0c1415]⟩,⟨2,0x1d67205161f656883cf6e02,0x1010210101100,[.raw 2 0x1df775f 19 0x12f020c040a370535041d02180212020e0f0d]⟩,⟨2,0x1557608cd245d76db51a6ae,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x13f18fefef180a565baebd0,0x1001210110000,[.raw 2 0x1f775ff 12 0x1360133012d060139020304]⟩,⟨2,0x22b6a1514b5a6a47d6de7f8,0x110101011021,[.raw 2 0x35ddd7d 10 0x137020a020306013202]⟩,⟨2,0x21899604d3c05754ab679a0,0x1001101210000,[.raw 2 0x1f5ddff 12 0x133020138012c012b020008]⟩,⟨2,0x2be03501f0e4e2fb9f31726,0x110210001111,[.raw 2 0x35f7f55 8 0x136020004013302]⟩,⟨2,0x936446e9a5b38a3c36c282,0x101101210001,[.raw 2 0x375ddfd 27 0xa39053705350a330f2d0a2c0a2b0220021c021b04121917013802]⟩,⟨2,0x1eb53e7199c7fe1c3006db0,0x102101110000,[.raw 2 0x37dd5ff 10 0x133012c012b06013a02]⟩,⟨2,0x2a7fddf28b8a2e6a4f549e,0x1001021110001,[.raw 2 0x1f7d5fd 8 0x12d020604013602]⟩,⟨2,0x2f3a311365af25e9dc6b1e,0x100101110020,[.raw 2 0x37dd5ff 14 0x13801370133012c012b0a013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7437.length) := [(0x2d5a58da22039a3f1e495d6,3,38),(0x3600efb97458b88f7859b38,3,40),(0x399c3530e5069d5c73c16,13,40),(0x9055b58b217537d4379fc9e,13,58),(0x2c84d86ff9cf04c54c7e484,14,14),(0x3c59c3470f05405fd2543a4,14,44),(0x11a7676f5d5dea8b2e194e4,14,54),(0xa840120c72c85a4ffbdc84c,14,56),(0x4748bb2cff61e3095c4f20,15,36),(0x1cae26a6ee4646f2970fe36,15,43),(0x6cc67f5d538a42932dbb6de,15,55),(0x2f4ce54bfe8f55cf13eb028,15,56),(0xda1d5eb97ce9aa51e47e53e,16,43),(0x1fc426163618fb3e2bf5ae,16,56),(0x5a8757e3396c51360475faa,16,58),(0x26dce8bbba828dffb343b54,17,55),(0xb8b1207e34eae128cf1f200,18,43),(0x15c441892468d110587f5c9a,18,52),(0x3ddf8608ee4bea5c5d464a8,20,47),(0x1df932d0ebe80b1c5a96800,21,47),(0x43b6da1f93fecc9fb480bf4,21,53),(0x1c7f0efec35174ff43d9844,21,54),(0x6097eef6bc61d46b8b0e96c,22,45),(0x507ee67be716693d524669a,22,52),(0xb32bab25d60dba2e1f7e9dc,22,55),(0x1c7a67a34c855019c17c89d8,24,35),(0xbd55c21e9f4db2289fa33bc,24,56),(0x3d839371c8d0e70a6bfaac0,25,53),(0x96fc7dcf03a662cdc6bc0d0,26,56),(0x259a63099fbd8c1defe0a1a,27,47),(0x1be31895f925af20b56fbc,28,46),(0x293030612294dc00692c88e,28,55),(0x22a3197e7e8deb2783769c0,29,29),(0x2367782736d99361ef1bde,29,40),(0x8a2e2bce83e154969cbf80c,29,46),(0x376b4bb166bf6c743d1aaa2,31,56),(0x4512c3e0e2b011e8d2e8aa6,31,58),(0x3aaee25954678ed861c8146,32,54),(0x28e9a5f531b3acec481b2d2,32,55),(0x32f3a0b1dc17d52878d6b0e,33,54),(0xba42bfb7600bb8a75bdbe7a,33,55),(0x9721beb14e2959e7bd9d054,33,58),(0xe4ed8f30da38a81263fef24,34,45),(0x35acc45f6fda548f656f57,38,47),(0x8f3d5f0d32945de48d0e41,39,51),(0x16ca0a793d07339b7c878,40,40),(0x4fbbf1975ab6fe8f0e1ca1,40,45),(0x19df5f1361c98f4685a2877,40,46),(0x6d55fe52c62f354e804e48,40,48),(0xfa9cbb0e2743e2cc9a1bec,40,54),(0x22f418396af50e472145b89,40,58),(0xd86edb526bee3cc808df7f,41,45),(0xcd413d5090a275d0f40666,42,47),(0x489fb15cb31a71fabfd107,42,50),(0x15f8f25dedcddcaad165590,42,55),(0x19b5d73386b99f9c215c9a,42,56),(0x80978c4dfcb739cf9834e6b,43,56),(0x6236ae740c99b403e2cb2fe,45,45),(0x2417c7a438c3a124faccbaf5,47,47),(0x1db7896d178ec01c6a8e2cf,48,48),(0x10e1247ed337cf713d88350b,50,50),(0x6ac91974209717e8e1b41d0,50,53),(0x1b3c53a69f9a25a0dc6ff067,51,51),(0x164522d1b8c2586be0888aa,53,53),(0x33c4df93300026a755fa0438,56,58)]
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
theorem conclusion : AffineWireTree.Solves t7437 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7437

namespace W113Vega13.C00.N7438
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7438
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7438.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x7b91b28d3e43161ceb531aae,0x1001010100120,[.raw 2 0x1f777df 10 0x132020137020a020306]⟩,⟨2,0x851167d8ab0c4ce24f429b2e,0x1001010101120,[.raw 2 0x1f7775f 8 0x131020137020a04]⟩,⟨2,0x59d35d00339ed5fe7d67062a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3da26166a2cba3ef648c8c3e,0x1001010120100,[.raw 2 0x1f777df 10 0x134020137020a020306]⟩,⟨2,0x5f9844aec59c1026c262d454,0x1001010121100,[.raw 2 0x1f7775f 10 0x1340203040137020a04]⟩,⟨2,0x4ad20ad52098cf9c0c9cd2e8,0x110101000112,[.raw 2 0x35ddfd7 8 0x13902012d020304]⟩,⟨2,0x341dbd06dfa6639ba1e445a,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0x435f54f25e23d2c0be19ca3a,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x324cacd7d52ba296ab6f0612,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0xf273537927810ec65cf1020,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,0x3647d5971ca4c7ac1533ea3c,0x1001010111200,[.raw 2 0x1f7757f 8 0x134020304013902]⟩,⟨2,0x5bbb85825ec4caf7913bd602,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x50147e66bb61f4d12d417618,0x111021000011,[.raw 2 0x357dff5 12 0x12c02012f012e012b020c08]⟩,⟨2,0x7708553bc39bd1bdc43dc4b6,0x110101010021,[.raw 2 0x35dddfd 8 0x137020a04013102]⟩,⟨2,0x3db49dcc67ef64d926376f1a,0x10210101100,[.raw 2 0x3df775f 19 0x12f020a370531041d02180212020e140c0f0f]⟩,⟨2,0x30e4c726bb545f15ec5c69f6,0x1010210101100,[.raw 2 0x1df775f 19 0x12f020c040a370535041d02180212020e0f0d]⟩,⟨2,0x1d6417fcd823b84ebeb457b6,0x110010201111,[.raw 2 0x35f7f55 12 0x138012c012b020008013302]⟩,⟨2,0x19c0f95c3a5bd827d46b5a04,0x101101210001,[.raw 2 0x375ddfd 25 0xf3a0f3905370a35192d021d061c041b041204112815013802]⟩,⟨2,0x2a4ac1deab8d5c6f99394cda,0x110201000111,[.raw 2 0x35fdfd5 10 0x1390201360130012d06]⟩,⟨2,0x662d93574740142914952452,0x1001101210000,[.raw 2 0x1f5ddff 12 0x133020138012c012b020008]⟩,⟨2,0x62445728184d5d7fa3ecd76,0x10110201100,[.raw 2 0x3dd7f5f 29 0x12f020f37053205313223061d021a021304120211020e020d1e0c2319]⟩,⟨2,0x38db58e155030ca12d03611a,0x110210001111,[.raw 2 0x35f7f55 8 0x136020004013302]⟩,⟨2,0xc692018f031053d1872e66e2,0x100101210000,[.raw 2 0x37dddff 22 0x13a02012a01290128012701261421141a461601af11]⟩,⟨2,0xa6972440377198b22a9b872,0x100101211000,[.raw 2 0x37ddd7f 24 0x13a0203047d3919387d34192d012a04290a1d6416029311]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7438.length) := [(0x12e26400d01ad8ea108275fa4,3,15),(0xb005069a015bd581fa2f0800,3,16),(0x1bc83331f088548afbdc36488,3,18),(0xaf615c96f34a575dd18e2484,3,26),(0x4294e93ee896489602f37ce4,3,40),(0x4a12e6e57c441a7c021281fda,9,55),(0x767e112873be9ca2172f0fc4,12,14),(0x54fbf3927bd78e7ff8573fa24,12,33),(0x1fa86e29263e69e0575fac98,12,38),(0x4493c7203cd1538cce6fec72,13,45),(0x1bbbbef449f884d6fddf66ec,14,16),(0xe4a434e58a9e8c17c1679a30,14,36),(0x41589e2b3a5f18b04b5024,14,39),(0x1076abb1d168fa26e423ae6ae,14,50),(0x14f21829b372d6bf942e31de,14,51),(0x1d57199c9c190dc7f1400305c,14,54),(0x29d5a0ff50d63f92e46971fc,14,55),(0x4b12af706bb10e8914deda32,14,56),(0x227e21b9b1b2518a3a0d7258a,14,58),(0x3e6cc10ac476c62553dec5d8,18,32),(0x227e7b7653aeea112d7ec9662,18,52),(0x2bf1f88f8804ba29f84d95c84,22,45),(0x9d8cc617a38c3fa5643f6ca,22,46),(0x15d39d1190f5b7293844e8b04,22,50),(0xc7d95d8859c8ab101d15c408,22,54),(0x2087b5b22db49865ecb93a8e0,22,56),(0x31dc91ff014b520b7de2b9a,24,40),(0x143080a4be3f390c6d4c8bac2,24,45),(0x188a938da1dbeadf3080d4d48,24,47),(0x3897539db03e482ebb5248fe2,24,56),(0x2b2c96ff495b5b96ac6924f0a,24,58),(0x914408bbf32c73ecf8da79b6,27,47),(0xc64128d2fd6ebfb3f8d4fd60,28,55),(0x6b0c68fd2660b0d3c28e210,29,40),(0xa788679e2f2982fc7eb51a58,29,45),(0x15f898306b3a0af185c903882,29,55),(0x7b889696f5be258b1f5e2350,29,57),(0x2689e090771f2862ad5084040,32,36),(0x8414006d0438e9cabb07b9be,32,55),(0xdcc8c9f54771ec062c146c1a,33,47),(0x160bcfba153f18b5e1849398e,33,54),(0x1af9a653bbba73ad2e2b73f56,36,43),(0x3999684b4d1f813bd67cabed4,36,52),(0x183ee62d5861976e165498c6,38,45),(0xb9d36f72874964da354813b,40,45),(0x13375566c44669feac426618a,43,47),(0x65746d2ea010ab6f12ba40e3,43,55),(0x303225c09732f3ff310b6325d,43,56),(0x2d027aeb313554e14e3c75f41,43,58),(0xa60ac2331ac201927bf104a9,45,45),(0x109a08f31755b0388c2ee2cd2,45,53),(0x177e6b0a301f1a56ebf9c237f,45,54),(0x2462257a59aa0c4da6f35b6fd,47,47),(0x1fb077a96c8c2136e695a5e0c,47,50),(0x3625b1a527799a9d80625cdf,47,53),(0x13e0ae7361afce0c1307fe86e,47,54),(0x359cf9d2e03edfee281667ac3,47,57),(0x1ba53e823daf6019cbd1bf71d,50,52),(0x200bdb1903dea708ddded49ef,51,51),(0x6367fe49267b8219374d8ad2,51,57),(0x41145e1fbc8ef88236552a60,52,54),(0x10b15054e72c2eec1aaab8b69,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x47e386b6d8eefdb51adbb660,![2,1,-2,0,4,-3,-3,1,2,-2,4,-1,1]),(0x368fecfc5518ec54a98e64,![6,18,1,0,-4,3,-8,7,-4,15,-7,-40,-21]),(0xe5b95ee06d6f9b5d20b398c,![4,2,4,0,0,1,-4,-1,-1,-4,-1,1,2]),(0x156f0e389065d033dea384c,![36,22,37,0,-3,9,-39,-12,-8,-40,-14,12,24]),(0x233d959900ffd307bbe32bc,![27,0,-4,0,-22,-6,-5,40,-27,20,20,-14,18])]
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
theorem conclusion : AffineWireTree.Solves t7438 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7438

namespace W113Vega13.C00.N7439
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7439
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7439.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,47104,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x28330,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,78607,0x1001010100120,[.raw 2 0x1f777df 10 0x132020137020a020306]⟩,⟨2,0x1d20f,0x1001010101120,[.raw 2 0x1f7775f 8 0x131020137020a04]⟩,⟨2,19376,0x1000120110100,[.raw 2 0x1fdf5df 10 0x134022404012c020304]⟩,⟨2,14978,0x110101210001,[.raw 2 0x35dddfd 12 0x13802240223020a08013102]⟩,⟨2,9482,0x110101211001,[.raw 2 0x35ddd7d 14 0x13802240223020a02030a013202]⟩,⟨2,50631,0x10210101100,[.raw 2 0x3df775f 19 0x12f020a370531041d02180212020e140c0f0f]⟩,⟨2,7179,0x10110201100,[.raw 2 0x3dd7f5f 29 0x12f020f37053205313223061d021a021304120211020e020d1e0c2319]⟩,⟨2,93963,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020136020604]⟩,⟨2,31361,0x1010210101100,[.raw 2 0x1df775f 19 0x12f020c041e381e37053101270c1d0a1a3c0d]⟩,⟨2,33792,0x1101201010011,[.raw 2 0x177ddf5 19 0xa370531041d02180212020e140c0f0f012f02]⟩,⟨2,65709,0x110101010021,[.raw 2 0x35dddfd 8 0x137020a04013102]⟩,⟨2,14021,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,61926,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x133020136020004]⟩,⟨2,0x1cd19,0x1001101210000,[.raw 2 0x1f5ddff 10 0x1330201360223020006]⟩,⟨2,33199,0x101021010011,[.raw 2 0x377ddf5 12 0x12e012c012b06012f020c04]⟩,⟨2,36665,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7439.length) := [(6085,0,0),(13507,0,1),(13284,0,2),(13325,0,3),(13176,0,4),(14047,0,5),(13722,0,6),(12603,0,7),(13213,0,8),(14125,0,9),(13403,0,10),(13504,0,11),(13769,0,12),(6797,1,1),(13617,1,2),(13384,1,3),(13173,1,4),(13186,1,5),(13495,1,6),(13358,1,7),(13074,1,8),(13342,1,9),(13692,1,10),(13733,1,11),(13370,1,12),(6792,2,2),(13393,2,3),(13240,2,4),(13345,2,5),(13550,2,6),(13341,2,7),(13331,2,8),(13283,2,9),(13459,2,10),(13272,2,11),(13627,2,12),(6687,3,3),(13374,3,4),(13409,3,5),(13323,3,6),(13395,3,7),(13385,3,8),(13385,3,9),(13367,3,10),(13359,3,11),(13384,3,12),(36379,3,14),(0x3c25f,3,15),(18992,3,16),(0x469c3,3,18),(0x8442d,3,23),(0x22a5d,3,24),(11689,3,40),(0xacb8d,3,45),(0x771ed,3,54),(6726,4,4),(13505,4,5),(13540,4,6),(13165,4,7),(13357,4,8),(13753,4,9),(13305,4,10),(13450,4,11),(12943,4,12),(6468,5,5),(13543,5,6),(13929,5,7),(13565,5,8),(13071,5,9),(13420,5,10),(12991,5,11),(13076,5,12),(6348,6,6),(13197,6,7),(13495,6,8),(12965,6,9),(12839,6,10),(13734,6,11),(13449,6,12),(0x107bbf,6,53),(0x813da,6,54),(6435,7,7),(13129,7,8),(13868,7,9),(13350,7,10),(13887,7,11),(13455,7,12),(6598,8,8),(13853,8,9),(13280,8,10),(13613,8,11),(12545,8,12),(6391,9,9),(12964,9,10),(12939,9,11),(13515,9,12),(6735,10,10),(13749,10,11),(14094,10,12),(0x17333d,10,56),(6297,11,11),(14389,11,12),(6413,12,12),(0x1212f9,12,33),(88633,12,43),(0x27a1d7,12,45),(0x669db,12,46),(0x916e4,12,53),(0x66ba9,12,54),(37600,13,56),(0x3c64b,18,52),(0x50b67,22,43),(0x24814,22,46),(13189,22,55),(0x14ae4e,24,35),(0x2056e,24,55),(0x2d427,29,45),(0x23f09,29,46),(403,29,56),(27130,31,47),(0xb2f8c,32,56),(0x7dd8b,33,35),(0x9591a,33,36),(1776,33,39),(11193,33,40),(20473,33,44),(0x3b70a,33,55),(0x17be35,35,43),(0x6a1d4,35,52),(0xfb13b,35,53),(0x14a035,36,43),(0x105372,36,47),(0x25fc7c,36,52),(0x11f24b,36,54),(4322,39,53),(10116,40,46),(32550,40,52),(0x2cc42,43,49),(0x525ad,43,50),(0x3a9e4,43,55),(0x733a1,44,46),(0x44eeb,45,45),(34266,45,48),(0x6b52e,45,52),(0xdbd7b,46,56),(0xe4e96,47,47),(0x466fe,47,50),(0x2fdd5,47,53),(0x20775,47,54),(0x21f52,47,55),(0x77f16,47,56),(0x3f3be,48,56),(0x459ea,50,53),(0xae6e6,51,51),(0x379e9,51,53),(0x37d15,52,55),(82296,53,56),(0x8d147,54,56),(0x17da87,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(663,![9,14,40,0,-21,7,24,-12,-2,-9,-26,-10,-6]),(634,![5,4,5,0,5,15,-40,-13,4,-15,-25,23,7]),(11,![40,3,0,0,13,-25,-7,30,18,-34,-4,-25,12]),(707,![27,-10,7,0,-3,-13,-2,5,-16,0,9,27,-40]),(306,![2,25,14,0,-22,-10,0,6,-27,-16,36,27,40])]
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
theorem conclusion : AffineWireTree.Solves t7439 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7439

namespace W113Vega13.C00.N7440
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7440
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7440.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xf10f8fba,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc8989c2,0x1001210110100,[.raw 2 0x1f775df 19 0x532052d0a240220021d0418020e0a0f013402]⟩,⟨2,0x32aef0c4,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x60d6c896,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x5abd6924,0x110101011021,[.raw 2 0x35ddd7d 8 0x134020404013202]⟩,⟨2,0x6902d9ba,0x1001010100120,[.raw 2 0x1f777df 8 0x132020134020404]⟩,⟨2,0x85f64afc,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020134020204]⟩,⟨2,0x14f3823e,0x110101001112,[.raw 2 0x35ddf57 8 0x134020204012d02]⟩,⟨2,0x141f275a,0x110101211001,[.raw 2 0x35ddd7d 27 0x18234692d322b012a012904281e213e201419141601cd15013202]⟩,⟨2,0x2e0d953e,0x120111100,[.raw 2 0x3fdf55f 12 0x12f012e012b06012c020c04]⟩,⟨2,0x7939872,0x110101211100,[.raw 2 0x35ddd5f 26 0x12a012901280127012614214620141a01af1101340132012d06]⟩,⟨2,0xd4544be,0x110101201110,[.raw 2 0x35ddf57 21 0x3734373201270a2120200a1e0a160a136911012d02]⟩,⟨2,0x2238c6fc,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7440.length) := [(0x3aba896e4,2,14),(0x98555dfd2,2,47),(0xf6b6f26e,2,50),(0x20bbe1060,2,51),(0x589aeb774,3,13),(0x35120838,3,15),(0x45725778,3,29),(0xb67f9de,3,38),(0x4d677378,6,14),(0x26ddbf50a,9,46),(0x8f9ae072a,10,52),(0x281f52084,12,13),(0x23ab8c900,12,24),(0x10604f40,12,26),(0x413908b90,12,33),(0x2d422ed0,13,24),(0x4865b646,13,43),(0x1076646,13,45),(0x7b7e3580,14,14),(0x2ae57c8c,14,46),(0x20538340,14,47),(0xaebeaf1a,14,49),(0x44a2767a,14,50),(0x3f323644,14,51),(0x1bad7040e,14,52),(0xc33b8b16,15,45),(0x4303ce04,16,24),(0x6686fa4,20,24),(0x799d0cbe,21,45),(0x602b9098,22,35),(0xa6a2db62,22,43),(0x86530b98,22,45),(0x139160802,22,46),(0x151bebe4e,22,47),(0x13c31fa1e,22,49),(0xd5c9c90,22,50),(0x4a8dec7c,24,24),(0x216ea06,24,39),(0x139ac484,24,40),(0x1e87a834,24,46),(0x8eeab256,24,47),(0x3ad0923a,24,48),(0x9696fee2,24,51),(0x57cae9a94,24,52),(0x2a9d6d1f6,26,43),(0x6bdfeb64,26,45),(0x1498e96ae,26,51),(0x50f65c20,29,32),(0x75738b0,29,38),(0x7cf2e86,29,40),(0x41f5aba4,29,43),(0x212ee9cd8,29,46),(0x41f5aba4,29,47),(0x41f5aba4,29,48),(0x13e5c9312,29,52),(0x2bc8876c4,32,43),(0x18c73149a,32,45),(0x1a514e9c4,32,47),(0x304ee2d0a,32,51),(0x28914704a,32,52),(0x16a386268,33,43),(0xacf21ae6,33,45),(0xb5ea40c4,33,48),(0x28b6790d4,33,52),(0x37a8626d0,43,50),(0x16e1fef90,43,51),(0x1a167472c,45,45),(0x36f9f282f,45,51),(0x16e1fef90,46,51),(0x2c279eaf4,47,50),(0x632191323,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 57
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
theorem conclusion : AffineWireTree.Solves t7440 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7440

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve7440 : AffineWireTree.Solves t7440 goal := N7440.conclusion
theorem solve7439 : AffineWireTree.Solves t7439 goal := N7439.conclusion
theorem solve7438 : AffineWireTree.Solves t7438 goal := N7438.conclusion
theorem solve7437 : AffineWireTree.Solves t7437 goal := N7437.conclusion
theorem solve7436 : AffineWireTree.Solves t7436 goal := AffineWireTree.combine t7436 l7436 goal solve7437 solve7438
theorem solve7435 : AffineWireTree.Solves t7435 goal := N7435.conclusion
theorem solve7434 : AffineWireTree.Solves t7434 goal := N7434.conclusion
theorem solve7433 : AffineWireTree.Solves t7433 goal := AffineWireTree.combine t7433 l7433 goal solve7434 solve7435
theorem solve7432 : AffineWireTree.Solves t7432 goal := AffineWireTree.combine t7432 l7432 goal solve7433 solve7436
theorem solve7431 : AffineWireTree.Solves t7431 goal := AffineWireTree.combine t7431 l7431 goal solve7432 solve7439
theorem solve7430 : AffineWireTree.Solves t7430 goal := N7430.conclusion
theorem solve7429 : AffineWireTree.Solves t7429 goal := N7429.conclusion
theorem solve7428 : AffineWireTree.Solves t7428 goal := N7428.conclusion
theorem solve7427 : AffineWireTree.Solves t7427 goal := AffineWireTree.combine t7427 l7427 goal solve7428 solve7429
theorem solve7426 : AffineWireTree.Solves t7426 goal := AffineWireTree.combine t7426 l7426 goal solve7427 solve7430
theorem solve7425 : AffineWireTree.Solves t7425 goal := N7425.conclusion
theorem solve7424 : AffineWireTree.Solves t7424 goal := N7424.conclusion
theorem solve7423 : AffineWireTree.Solves t7423 goal := N7423.conclusion
theorem solve7422 : AffineWireTree.Solves t7422 goal := AffineWireTree.combine t7422 l7422 goal solve7423 solve7424
theorem solve7421 : AffineWireTree.Solves t7421 goal := AffineWireTree.combine t7421 l7421 goal solve7422 solve7425
theorem solve7420 : AffineWireTree.Solves t7420 goal := AffineWireTree.combine t7420 l7420 goal solve7421 solve7426
theorem solve7419 : AffineWireTree.Solves t7419 goal := N7419.conclusion
theorem solve7418 : AffineWireTree.Solves t7418 goal := N7418.conclusion
theorem solve7417 : AffineWireTree.Solves t7417 goal := AffineWireTree.combine t7417 l7417 goal solve7418 solve7419
theorem solve7416 : AffineWireTree.Solves t7416 goal := N7416.conclusion
theorem solve7415 : AffineWireTree.Solves t7415 goal := AffineWireTree.combine t7415 l7415 goal solve7416 solve7417
theorem solve7414 : AffineWireTree.Solves t7414 goal := AffineWireTree.combine t7414 l7414 goal solve7415 solve7420
theorem solve7413 : AffineWireTree.Solves t7413 goal := AffineWireTree.combine t7413 l7413 goal solve7414 solve7431
theorem solve7412 : AffineWireTree.Solves t7412 goal := N7412.conclusion
theorem solve7411 : AffineWireTree.Solves t7411 goal := N7411.conclusion
theorem solve7410 : AffineWireTree.Solves t7410 goal := AffineWireTree.combine t7410 l7410 goal solve7411 solve7412
theorem solve7409 : AffineWireTree.Solves t7409 goal := N7409.conclusion
theorem solve7408 : AffineWireTree.Solves t7408 goal := AffineWireTree.combine t7408 l7408 goal solve7409 solve7410
theorem solve7407 : AffineWireTree.Solves t7407 goal := N7407.conclusion
theorem solve7406 : AffineWireTree.Solves t7406 goal := AffineWireTree.combine t7406 l7406 goal solve7407 solve7408
theorem solve7405 : AffineWireTree.Solves t7405 goal := N7405.conclusion
theorem solve7404 : AffineWireTree.Solves t7404 goal := AffineWireTree.combine t7404 l7404 goal solve7405 solve7406
theorem solve7403 : AffineWireTree.Solves t7403 goal := N7403.conclusion
theorem solve7402 : AffineWireTree.Solves t7402 goal := AffineWireTree.combine t7402 l7402 goal solve7403 solve7404
theorem solve7401 : AffineWireTree.Solves t7401 goal := N7401.conclusion
theorem solve7400 : AffineWireTree.Solves t7400 goal := N7400.conclusion
theorem solve7399 : AffineWireTree.Solves t7399 goal := N7399.conclusion
theorem solve7398 : AffineWireTree.Solves t7398 goal := N7398.conclusion
theorem solve7397 : AffineWireTree.Solves t7397 goal := AffineWireTree.combine t7397 l7397 goal solve7398 solve7399
theorem solve7396 : AffineWireTree.Solves t7396 goal := AffineWireTree.combine t7396 l7396 goal solve7397 solve7400
theorem solve7395 : AffineWireTree.Solves t7395 goal := N7395.conclusion
theorem solve7394 : AffineWireTree.Solves t7394 goal := N7394.conclusion
theorem solve7393 : AffineWireTree.Solves t7393 goal := N7393.conclusion
theorem solve7392 : AffineWireTree.Solves t7392 goal := AffineWireTree.combine t7392 l7392 goal solve7393 solve7394
theorem solve7391 : AffineWireTree.Solves t7391 goal := N7391.conclusion
theorem solve7390 : AffineWireTree.Solves t7390 goal := AffineWireTree.combine t7390 l7390 goal solve7391 solve7392
theorem solve7389 : AffineWireTree.Solves t7389 goal := AffineWireTree.combine t7389 l7389 goal solve7390 solve7395
theorem solve7388 : AffineWireTree.Solves t7388 goal := AffineWireTree.combine t7388 l7388 goal solve7389 solve7396
theorem solve7387 : AffineWireTree.Solves t7387 goal := N7387.conclusion
theorem solve7386 : AffineWireTree.Solves t7386 goal := N7386.conclusion
theorem solve7385 : AffineWireTree.Solves t7385 goal := N7385.conclusion
theorem solve7384 : AffineWireTree.Solves t7384 goal := AffineWireTree.combine t7384 l7384 goal solve7385 solve7386
theorem solve7383 : AffineWireTree.Solves t7383 goal := AffineWireTree.combine t7383 l7383 goal solve7384 solve7387
theorem solve7382 : AffineWireTree.Solves t7382 goal := AffineWireTree.combine t7382 l7382 goal solve7383 solve7388
theorem solve7381 : AffineWireTree.Solves t7381 goal := AffineWireTree.combine t7381 l7381 goal solve7382 solve7401
theorem solve7380 : AffineWireTree.Solves t7380 goal := N7380.conclusion
theorem solve7379 : AffineWireTree.Solves t7379 goal := N7379.conclusion
theorem solve7378 : AffineWireTree.Solves t7378 goal := AffineWireTree.combine t7378 l7378 goal solve7379 solve7380
theorem solve7377 : AffineWireTree.Solves t7377 goal := AffineWireTree.combine t7377 l7377 goal solve7378 solve7381
theorem solve7376 : AffineWireTree.Solves t7376 goal := AffineWireTree.combine t7376 l7376 goal solve7377 solve7402
theorem solve7375 : AffineWireTree.Solves t7375 goal := AffineWireTree.combine t7375 l7375 goal solve7376 solve7413
theorem solve7374 : AffineWireTree.Solves t7374 goal := N7374.conclusion
theorem solve7373 : AffineWireTree.Solves t7373 goal := N7373.conclusion
theorem solve7372 : AffineWireTree.Solves t7372 goal := AffineWireTree.combine t7372 l7372 goal solve7373 solve7374
theorem solve7371 : AffineWireTree.Solves t7371 goal := N7371.conclusion
theorem solve7370 : AffineWireTree.Solves t7370 goal := N7370.conclusion
theorem solve7369 : AffineWireTree.Solves t7369 goal := AffineWireTree.combine t7369 l7369 goal solve7370 solve7371
theorem solve7368 : AffineWireTree.Solves t7368 goal := N7368.conclusion
theorem solve7367 : AffineWireTree.Solves t7367 goal := N7367.conclusion
theorem solve7366 : AffineWireTree.Solves t7366 goal := AffineWireTree.combine t7366 l7366 goal solve7367 solve7368
theorem solve7365 : AffineWireTree.Solves t7365 goal := AffineWireTree.combine t7365 l7365 goal solve7366 solve7369
theorem solve7364 : AffineWireTree.Solves t7364 goal := AffineWireTree.combine t7364 l7364 goal solve7365 solve7372
theorem solve7363 : AffineWireTree.Solves t7363 goal := N7363.conclusion
theorem solve7362 : AffineWireTree.Solves t7362 goal := N7362.conclusion
theorem solve7361 : AffineWireTree.Solves t7361 goal := AffineWireTree.combine t7361 l7361 goal solve7362 solve7363
theorem solve7360 : AffineWireTree.Solves t7360 goal := N7360.conclusion
theorem solve7359 : AffineWireTree.Solves t7359 goal := AffineWireTree.combine t7359 l7359 goal solve7360 solve7361
theorem solve7358 : AffineWireTree.Solves t7358 goal := N7358.conclusion
theorem solve7357 : AffineWireTree.Solves t7357 goal := N7357.conclusion
theorem solve7356 : AffineWireTree.Solves t7356 goal := AffineWireTree.combine t7356 l7356 goal solve7357 solve7358
theorem solve7355 : AffineWireTree.Solves t7355 goal := N7355.conclusion
theorem solve7354 : AffineWireTree.Solves t7354 goal := AffineWireTree.combine t7354 l7354 goal solve7355 solve7356
theorem solve7353 : AffineWireTree.Solves t7353 goal := AffineWireTree.combine t7353 l7353 goal solve7354 solve7359
theorem solve7352 : AffineWireTree.Solves t7352 goal := N7352.conclusion
theorem solve7351 : AffineWireTree.Solves t7351 goal := N7351.conclusion
theorem solve7350 : AffineWireTree.Solves t7350 goal := AffineWireTree.combine t7350 l7350 goal solve7351 solve7352
theorem solve7349 : AffineWireTree.Solves t7349 goal := AffineWireTree.combine t7349 l7349 goal solve7350 solve7353
theorem solve7348 : AffineWireTree.Solves t7348 goal := AffineWireTree.combine t7348 l7348 goal solve7349 solve7364
theorem solve7347 : AffineWireTree.Solves t7347 goal := N7347.conclusion
theorem solve7346 : AffineWireTree.Solves t7346 goal := AffineWireTree.combine t7346 l7346 goal solve7347 solve7348
theorem solve7345 : AffineWireTree.Solves t7345 goal := AffineWireTree.combine t7345 l7345 goal solve7346 solve7375
theorem solve7344 : AffineWireTree.Solves t7344 goal := AffineWireTree.combine t7344 l7344 goal solve7345 solve7440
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
    have v7344 : Valid t7344 x := by
      refine push_valid 38 t7270 ⟨negLinear l7270, true⟩ x v7270 ?_
      change 0 < evalLinear (negLinear l7270) x
      rw [evalLinear_neg, e7270]
      exact neg_pos.mpr (hneg 3215 (by decide))
    exact solve7344 x (fun j => hw.nonneg _) (weights_mass w hw) v7344
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := W113Vega13.PhysicalCase.solution
