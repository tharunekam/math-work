import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1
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
def t8832 := AffineClosure.negative t0 l0
def l8832 : Linear 13 := ![1,1,-1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t11714 := AffineClosure.negative t8832 l8832
def l11714 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t12104 := AffineClosure.negative t11714 l11714
def l12104 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t12105 := AffineClosure.positive t12104 l12104
def l12105 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t12106 := AffineClosure.positive t12105 l12105
def l12106 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t14064 := AffineClosure.negative t12106 l12106
def l14064 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t14354 := AffineClosure.negative t14064 l14064
def l14354 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t14536 := AffineClosure.negative t14354 l14354
def l14536 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t14537 := AffineClosure.positive t14536 l14536
def l14537 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14538 := AffineClosure.positive t14537 l14537
def l14538 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t14539 := AffineClosure.positive t14538 l14538
def l14539 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t14540 := AffineClosure.positive t14539 l14539
def l14540 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t14541 := AffineClosure.positive t14540 l14540
def l14541 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t14542 := AffineClosure.positive t14541 l14541
def l14542 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14543 := AffineClosure.positive t14542 l14542
def t14544 := AffineClosure.negative t14542 l14542
def t14545 := AffineClosure.negative t14541 l14541
def l14545 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14546 := AffineClosure.positive t14545 l14545
def t14547 := AffineClosure.negative t14545 l14545
def t14548 := AffineClosure.negative t14540 l14540
def t14549 := AffineClosure.negative t14539 l14539
def l14549 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t14550 := AffineClosure.positive t14549 l14549
def t14551 := AffineClosure.negative t14549 l14549
def l14551 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t14552 := AffineClosure.positive t14551 l14551
def l14552 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t14553 := AffineClosure.positive t14552 l14552
def l14553 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14554 := AffineClosure.positive t14553 l14553
def t14555 := AffineClosure.negative t14553 l14553
def t14556 := AffineClosure.negative t14552 l14552
def t14557 := AffineClosure.negative t14551 l14551
def l14557 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t14558 := AffineClosure.positive t14557 l14557
def l14558 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t14559 := AffineClosure.positive t14558 l14558
def t14560 := AffineClosure.negative t14558 l14558
def t14561 := AffineClosure.negative t14557 l14557
def l14561 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14562 := AffineClosure.positive t14561 l14561
def t14563 := AffineClosure.negative t14561 l14561
def t14564 := AffineClosure.negative t14538 l14538
def l14564 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t14565 := AffineClosure.positive t14564 l14564
def l14565 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14566 := AffineClosure.positive t14565 l14565
def t14567 := AffineClosure.negative t14565 l14565
def l14567 : Linear 13 := ![1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t14568 := AffineClosure.positive t14567 l14567
def t14569 := AffineClosure.negative t14567 l14567
def l14569 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t14570 := AffineClosure.positive t14569 l14569
def l14570 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,1,-1,1]
def t14571 := AffineClosure.positive t14570 l14570
def t14572 := AffineClosure.negative t14570 l14570
def t14573 := AffineClosure.negative t14569 l14569
def t14574 := AffineClosure.negative t14564 l14564
def l14574 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,-1]
def t14575 := AffineClosure.positive t14574 l14574
def t14576 := AffineClosure.negative t14574 l14574
def l14576 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14577 := AffineClosure.positive t14576 l14576
def t14578 := AffineClosure.negative t14576 l14576
def t14579 := AffineClosure.negative t14537 l14537
def l14579 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t14580 := AffineClosure.positive t14579 l14579
def l14580 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1,1]
def t14581 := AffineClosure.positive t14580 l14580
def l14581 : Linear 13 := ![-1,1,1,-1,-1,1,1,1,-1,-1,-1,-1,1]
def t14582 := AffineClosure.positive t14581 l14581
def l14582 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t14583 := AffineClosure.positive t14582 l14582
def t14584 := AffineClosure.negative t14582 l14582
def l14584 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t14585 := AffineClosure.positive t14584 l14584
def l14585 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14586 := AffineClosure.positive t14585 l14585
def l14586 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14587 := AffineClosure.positive t14586 l14586
def t14588 := AffineClosure.negative t14586 l14586
def t14589 := AffineClosure.negative t14585 l14585
def t14590 := AffineClosure.negative t14584 l14584
def l14590 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14591 := AffineClosure.positive t14590 l14590
def t14592 := AffineClosure.negative t14590 l14590
def t14593 := AffineClosure.negative t14581 l14581
def l14593 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14594 := AffineClosure.positive t14593 l14593
def t14595 := AffineClosure.negative t14593 l14593
def t14596 := AffineClosure.negative t14580 l14580
def l14596 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t14597 := AffineClosure.positive t14596 l14596
def l14597 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t14598 := AffineClosure.positive t14597 l14597
def l14598 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t14599 := AffineClosure.positive t14598 l14598
def t14600 := AffineClosure.negative t14598 l14598
def l14600 : Linear 13 := ![1,-1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t14601 := AffineClosure.positive t14600 l14600
def t14602 := AffineClosure.negative t14600 l14600
def l14602 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t14603 := AffineClosure.positive t14602 l14602
def t14604 := AffineClosure.negative t14602 l14602
def t14605 := AffineClosure.negative t14597 l14597
def l14605 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t14606 := AffineClosure.positive t14605 l14605
def l14606 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t14607 := AffineClosure.positive t14606 l14606
def l14607 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t14608 := AffineClosure.positive t14607 l14607
def t14609 := AffineClosure.negative t14607 l14607
def l14609 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t14610 := AffineClosure.positive t14609 l14609
def t14611 := AffineClosure.negative t14609 l14609
def t14612 := AffineClosure.negative t14606 l14606
def t14613 := AffineClosure.negative t14605 l14605
def l14613 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t14614 := AffineClosure.positive t14613 l14613
def t14615 := AffineClosure.negative t14613 l14613
def t14616 := AffineClosure.negative t14596 l14596
def l14616 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t14617 := AffineClosure.positive t14616 l14616
def t14618 := AffineClosure.negative t14616 l14616
def l14618 : Linear 13 := ![1,1,1,-1,1,-1,-1,1,-1,-1,1,-1,1]
def t14619 := AffineClosure.positive t14618 l14618
def l14619 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t14620 := AffineClosure.positive t14619 l14619
def t14621 := AffineClosure.negative t14619 l14619
def t14622 := AffineClosure.negative t14618 l14618
def t14623 := AffineClosure.negative t14579 l14579
def l14623 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14624 := AffineClosure.positive t14623 l14623
def t14625 := AffineClosure.negative t14623 l14623
def l14625 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t14626 := AffineClosure.positive t14625 l14625
def l14626 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14627 := AffineClosure.positive t14626 l14626
def l14627 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t14628 := AffineClosure.positive t14627 l14627
def t14629 := AffineClosure.negative t14627 l14627
def t14630 := AffineClosure.negative t14626 l14626
def l14630 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t14631 := AffineClosure.positive t14630 l14630
def t14632 := AffineClosure.negative t14630 l14630
def t14633 := AffineClosure.negative t14625 l14625
def l14633 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14634 := AffineClosure.positive t14633 l14633
def l14634 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t14635 := AffineClosure.positive t14634 l14634
def t14636 := AffineClosure.negative t14634 l14634
def t14637 := AffineClosure.negative t14633 l14633
end W113Vega13.C00

namespace W113Vega13.C00.N14543
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14543
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14543.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x21f1bb608b3010b18fa,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x5accaf2e91a31591ba,0x2100100111100,[.raw 2 0x37df55f 10 0x1350133013006012b02]⟩,⟨2,0x645008543828b0cf18,0x211011000011,[.raw 2 0x3d75ff5 10 0x1320201350133013006]⟩,⟨2,0x5ea27a41cc6cdd4910,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x14f830b9fefd96fae94,0x120101010001,[.raw 2 0x37dddfd 23 0x139020538053305310530052b0a230418041602140f13]⟩,⟨2,0x1287c8fa3f6ac6ac2ce,0x110101020001,[.raw 2 0x35ddffd 21 0x139020538053305310530021a0219041802160a11]⟩,⟨2,0xd619369fed9243b9e4,0x210011000111,[.raw 2 0x3df5fd5 10 0x12d0201330130012f06]⟩,⟨2,0xb76bd2f9c1adaea9c,0x1001010121110,[.raw 2 0x1f77757 21 0x538053305310530021a0219041802160a11013902]⟩,⟨2,0x41e33b6fd41340b9b2,0x1021010101110,[.raw 2 0x1f77757 23 0x538053305310530052b0a230418041602140f13013902]⟩,⟨2,0x40a9263f5ed1f6ff98,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1330130012f06012d02]⟩,⟨2,0xb1dc11acbf9bd511e4,0x110210001110,[.raw 2 0x35f7f57 10 0x13302012f012c012b06]⟩,⟨2,0x69e955ceebd8411892,0x1000100111102,[.raw 2 0x1fdf55f 6 0x13502013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14543.length) := [(0x20b204de75eab4029fc,3,31),(0x18bcffb1d7ac91179c,3,42),(0x1c3121a3d84db2aaa88,11,24),(0x18cfe37fe0244080f80,13,48),(0x3c917cb7870d25d233c,14,34),(0x1d6512fa85c6d5373a0,14,47),(0x4d8ae7b0d24e42fc912,14,51),(0x424b7c600beb5ce62e,15,51),(0xffed7e2362b5783582,15,53),(0x125397420e03601ad0,16,22),(0x1fdb169a7dbc130edfa,16,49),(0x18a74468c280a4a8530,16,52),(0x2a9ba7a38a615574ade,17,47),(0x3b32910f8c89e97e686,17,48),(0x1b7ebcebf653fce4104,18,22),(0x2755265a5fe26cf928,18,24),(0x1b605a11fb4a0ce1058,19,48),(0x9e0ff1300eb3c5182c,19,52),(0x13beda70d6059a50d50,21,48),(0x1717375597bf3ad2e28,22,34),(0x77a63e2ec870589c38,22,36),(0xec0d97032f8188b04,22,42),(0x4fde592ebaf5f11cf40,22,45),(0x337ded8d677bcff7b82,22,53),(0x17f8e4ec826f6daa870,24,31),(0x3c6e29de99f00f79cd8,24,36),(0x68ed70a5deeadbaa0,24,40),(0x1cbc7fd1fd1ebf74c8,24,42),(0x92d50cef12d6b110f0,24,44),(0xf297aa8f46465d3e5e,24,50),(0x2ec7eff582da60cd2d2,24,51),(0x1aee0ebbf9b200a26c8,24,57),(0x1891b80f818223592c,25,52),(0x600f14afe0f12799de,26,48),(0x446c65512a6ffea98bc,26,51),(0xfac3fce9bb06aa264,28,50),(0x4266bf32787ed39820,28,57),(0x24d6d2b508b3faf8ea,29,50),(0x2595209f64e138295d8,29,52),(0x59cea695161e4f37e,29,56),(0x1776fb5ea41cdc265e0,31,46),(0x350b89d7a09b1531cc,31,51),(0x7a7ad818c3b65647b92,31,56),(0x973e0ca5ff47a04d0e8,32,36),(0x644a409fd8f4beb70be,32,47),(0x1145f933fd69fdc0790,32,50),(0x10ec32d186b929ac200,32,51),(0x4149573dff8a8be0198,33,48),(0x396773c4ca93799e4d4,33,51),(0x19466fca942daef5834,33,56),(0x7c9de63e5dcb554c1e,34,38),(0x77359f906cc3b28b5a,35,39),(0x33a65f41e2ee22c198,35,40),(0xc605b8450a142eb98,35,41),(0x1eac20fa9ab87142cc,35,42),(0x24207c88ad0ce488f3,38,50),(0x18060e36fbe3c5610f,38,57),(0x31a4f24ff1a4e41f5c,39,43),(0x5daeb9356eacb15c59,39,49),(0x3cd0e28183cc7486cf,39,52),(0x4b776acc89f3634a26,40,43),(0x69e5ad41acd02f13c0,40,54),(0x7bad8cd569f4942c5,40,57),(0x49097511bcd8ae712b,42,51),(0x6138905ba451a5a4a3,42,56),(0x3c941d6d5feaa255e22,43,43),(0x12d2e26a5b81df18eb3,43,50),(0x6a1a6538e5efe9e4174,44,51),(0x460cbe7675871c6d097,44,56),(0x11ff65fe6ac31753484,45,56),(0x14a46951347628de742,46,53),(0x438dae83e04e009405c,48,53),(0x932bcf2e714c9bc8c1,51,53),(0x1486802089fa9b6bb6,52,52),(0x17ff09ee7417a7680aa,52,56),(0x98886967e4d969ab62,53,53),(0x3adbe4e4bc07c0b5090,53,55),(0xf21be7808e5ccf0de9,55,55),(0x397b8250fd6961d228f,55,56),(0x76131023e43d55c9b06,56,56)]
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
theorem conclusion : AffineWireTree.Solves t14543 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14543

namespace W113Vega13.C00.N14544
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14544.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x38babecd3d8fba0f08,0x1001010111021,[.raw 2 0x1f7757d 12 0x1390138012f020708013402]⟩,⟨2,0xc124994201f9f82390,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x3cd6b83f0b35c03dcc,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133013006013202]⟩,⟨2,0x29da5043ed8395f148,0x110101021001,[.raw 2 0x35ddf7d 19 0x1360205390a3805340a2202190618020e0a0f]⟩,⟨2,0x5912ff95e6db09c478,0x211011000011,[.raw 2 0x3d75ff5 10 0x1320201350133013006]⟩,⟨2,0x14b8e75df8a566e3b8,0x2100100111100,[.raw 2 0x37df55f 10 0x1350133013006012b02]⟩,⟨2,0x4b6a79d5c7839688b0,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013902]⟩,⟨2,0x1f431c4625f178556c,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013602]⟩,⟨2,0x1b85bfb043f5f7d24,0x100102111100,[.raw 2 0x37df55f 10 0x1390136012c06012b02]⟩,⟨2,0x765f93d239c0334a14,0x110101010021,[.raw 2 0x35dddfd 15 0x1e3801293c240a210c1d550b013902]⟩,⟨2,0x475371f4793ca1750,0x111011000021,[.raw 2 0x3575ffd 27 0x13202323932380f351e34192f052e2824022002190e1802102d17]⟩,⟨2,0x1d103f8845c6b4cae0,0x110210001110,[.raw 2 0x35f7f57 10 0x13302012f012c012b06]⟩,⟨2,0x5f1cde4b5bb551bb24,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1330130012f06012d02]⟩,⟨2,0x2bb85a78ae66b47b10,0x1001012100110,[.raw 2 0x1f777d7 10 0x139012c012b06013602]⟩,⟨2,0x13c6a38afb529f220,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201390136012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14544.length) := [(0x879a2d3d58838e95a0,13,48),(0x3137803bae7ec01e8,14,14),(0x35d5f44d7f2797f560,14,51),(0x13bd96a29d72d33aa28,14,53),(0x2d97cac9f5fd501ff2,14,56),(0x3d9b35e5a2c69010ac,15,51),(0x1383cdb4c4e951ffac8,15,53),(0x58497edb6758aeeeb0,15,57),(0x85a718ffa9cd24100,16,22),(0x129049fb9ca69acefc,16,46),(0xcc569ce185763ea574,16,57),(0x1c8364b2751fc250f60,17,34),(0x287ba22daeddef4818,17,47),(0xbdbf20e2f1fbfbbb70,17,48),(0xa461f1ad42cac73730,18,24),(0x150b13f56392b71014,18,46),(0xdedaf86e1b22cf4118,18,56),(0xc4c38723a5c0534686,19,56),(0x47df199809da0bb7bc,20,48),(0x676311e03b9bb5520,21,47),(0x4b40b65c5a27d87078,21,50),(0x8eebc8c1d9cf99c3f8,22,35),(0x4d1ce1bdca7091114,22,40),(0x7d2b30859f889c9b14,22,45),(0xe4382750ce6ed911c,22,48),(0x1d21d15ab0fe574724,22,53),(0x1b9ac00c8a2f82efdbc,22,57),(0x39f37c6bbae93ed500,23,24),(0x51124c14f4467e7410,24,24),(0x363b162011e9b99988,24,31),(0x165b62860e1acf42980,24,36),(0x4b8bf20c8bd5431f84,24,44),(0x31bd8f88d6e24e5a53c,24,50),(0xa3f294275909a1c3a4,24,51),(0x1b2d7889e0d5f737070,26,48),(0x9c58f09aab754bfb80,26,51),(0x1882724014fc9bef624,27,50),(0x186155e30574284e0a8,29,36),(0x3475f02a88bdfc5188,29,44),(0x12b816f82cd2f1164c,29,50),(0x1de90ae02aa54b262c,29,52),(0x87d1b2fcab5a4bc864,31,51),(0x2c79cde1cff155a73c0,31,56),(0xe2e65f26105c24f20,32,34),(0x3282712ed7672da5788,32,36),(0xb3cc7303f4a51e84e4,32,47),(0x414f0b4feb4b519ccc,32,51),(0x78af602a484b11074c,33,48),(0x66c395f54dd69196d0,33,56),(0x1f93fe20f1c1e194cc,34,38),(0x4bb43b67c057a37e14,35,40),(0x6fe4f17ff8e5ce1748,36,38),(0x240efa49e366c15004,38,47),(0x1b5409470c704c8566,38,48),(0x29bb139574372db838,38,50),(0x9ace9ec7dc7239aa,38,51),(0x720c36d3d0273eb92,39,46),(0x1362e2cb431eb52d8a,39,48),(0x2cc1d84ef8046a5d70,39,52),(0x672b487282868bc62,39,57),(0x26fe3c268e14d91648,40,43),(0x28260bb72ad2c7eee,40,53),(0x4410a9712bcb5fe4e4,40,54),(0x86c76b2d6176b8b42,41,52),(0x225ce8838d5be9e48,42,43),(0xa1f747d53074a98c6,42,47),(0x6b8ce2aaa6a2e4ee3,42,56),(0xf89d5517e565a7100e,44,47),(0x361a83759ed0b6887ba,45,51),(0x193a7567dff3a9f2abe,46,49),(0x3a74eca570fba2454c,46,53),(0x238cd8d3e2729bd5ece,46,57),(0x690345588d231df4ce,51,51),(0x1c0e052594a4c55d856,53,53),(0x2b165a7fd8b5654dae9,55,56),(0x20674aa87add71d036,56,56),(0x1d48b1355e247cd0c,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t14544 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14544

namespace W113Vega13.C00.N14546
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14546
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14546.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x23b1f47b2e39f9f5a178,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0xdf03a7207fb26b0381a,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x7b19885392c376514e8,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0xbaf52e1b93835eab23c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x15a00b44ca716e9aa2a,0x211011000011,[.raw 2 0x3d75ff5 10 0x1320201350133013006]⟩,⟨2,0xe3fe081120aa90840d2,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133013006013202]⟩,⟨2,0x4f415558f05f9db1056,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12b0201350133013006]⟩,⟨2,0x58aa7a969b26c932cc,0x2100100111100,[.raw 2 0x37df55f 10 0x1350133013006012b02]⟩,⟨2,0xc63e47eeb83bf646fb6,0x110201010011,[.raw 2 0x35fddf5 8 0x139020404013802]⟩,⟨2,0x681f330d0a5e8adc686,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,0xd45b379b75ab5c326,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x58ac0f8b711d76ea2ee,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1c859261d84b9cd15f8,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1330130012f06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14546.length) := [(0x28dccb8d94d1c0c7a42c,3,13),(0xa6050c81848591677f8,3,29),(0x76370a75508c7962ed2c,3,32),(0x6cb1d6bd0bda588bb370,3,45),(0x289995aab640733dbc26,3,52),(0x3d36d1596cfc4b7457e,4,56),(0x83413ff8b9af6ae6c4d8,4,57),(0x11681bd946eb1c555f386,10,56),(0xbfc3f89f02cc0982d4a,13,43),(0xc309f96ee568f217f86,14,50),(0x2ef3565b3116be771bde,14,51),(0x20350d75e6f61e30c38,15,22),(0x1bbda776111a73d914e,15,46),(0x4f3d3002e3f2c4855160,16,35),(0xa6b8a30d5379c28bebc,17,48),(0x163b930b04f008ddf06c,17,51),(0x23dc5ad08c45d2b7a578,18,54),(0x98d9d44c62f9996bba0,19,35),(0x1b3c5125460cfed7e8e8,19,48),(0x2a001f7b9c0e7e775bd0,20,35),(0xcee9eec909902b9502,20,54),(0x1968ba81257248e5a176,21,48),(0x9a1154b5bcfaf693bc0,22,24),(0x7b190b7528c999e12c0,22,25),(0x36f2540d9e45123e3098,22,36),(0x16494e86442274a84e86,22,45),(0x547ac441733c6ae83b6,22,51),(0x2fa273ab63fef333ae22,22,53),(0x16c5a315536f89756b34,22,55),(0x360bb3d344cc6422db0,24,46),(0x70d5917cf8d26e28ee64,24,48),(0x4039b965c295a6a4866a,24,51),(0x6fa1ea3200e8034a1720,24,54),(0x7b12251e4e18faaaa87a,24,56),(0x9a98b3304a9c629208a,25,46),(0x14253ba0316105dbe92e,26,46),(0x29df765a5af1ef74d52c,26,48),(0x812f394d35142195e42,26,51),(0x329126ea815d9997bfec,26,54),(0xb51fa4eb543d122cd86,29,48),(0x845ff4d5f4c5ee5f6d8,30,52),(0x4442c05b7359a575f3e,31,51),(0x48ecbc8d24874c652a8,32,35),(0x6d57c3760561980b7ea,32,48),(0x20f66f7b9cba70333b4,32,49),(0x16de25e47e2771c9708c,32,56),(0x91afb30c3826a743574,32,57),(0xe153946aacff05bac378,33,35),(0x80bacac5a001e3b2e20,33,48),(0x24e168feedd87021dd34,33,51),(0x1c52f41c05a95a0d67bc,33,54),(0x838e67b651e46edd77bc,33,57),(0x4d71d2df03dcaea4102,35,39),(0x403213efbc77fa6649e,35,41),(0x80b9854794593465111a,36,52),(0x166f6f01e31defe6253,38,48),(0x6fdaf4b9525a5e8c28,40,54),(0x6429773e19a15c379c4,41,54),(0x3ec0a7e151b2089644,42,54),(0x13135e0e06b91c32b310,43,43),(0x19d6d03b37b0919e9c40,43,50),(0x175b977b824f3e52b71f,44,52),(0x889e2bb0e6a238e6e712,45,47),(0x2372a4b1ea6784b7cd94,45,50),(0x2ed1d94545ec73023d24,46,46),(0x11816a7ae4c0552bc105,46,47),(0xee16d61246a2216bce,46,53),(0x49ae52d9243206c2b084,48,53),(0x143b5741f5c8ddd63fb0,49,51),(0x79d71f070a63eb414da,49,52),(0x4038767afb8bb4948fa9,50,50),(0x2dbe38b2a5db2ffbb2d3,50,55),(0x12407d12c65eee71ab74,51,51),(0x24f2f428eee1e49d3ddb,52,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xe5f0878b336bda4bc54,![0,4,-2,0,-1,-1,1,-2,-1,0,0,0,1]),(0x11f5e55940dd832b10,![30,9,34,17,6,-23,-7,-13,-22,-20,-29,31,40]),(0xa57caeef1a345112c68,![0,2,2,0,0,1,0,-4,1,0,-2,0,-2]),(0x685bbfdcb1cf78056cc,![1,4,-3,-3,-1,-2,1,-1,-1,1,1,1,0])]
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
theorem conclusion : AffineWireTree.Solves t14546 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14546

namespace W113Vega13.C00.N14547
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14547
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14547.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xc007b8ba63c83d20,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404013202]⟩,⟨2,0x5eea939024b3b1d4,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1390134012f06013202]⟩,⟨2,0x1f8a5cb369369d88e,0x110101000210,[.raw 2 0x35ddff7 10 0x1340201390135013206]⟩,⟨2,0xef4727063819e604,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x1d3b68012da595ee,0x110101000211,[.raw 2 0x35ddff5 10 0x1350134013206013902]⟩,⟨2,0x3292d4bad7f1d104,0x2100100111100,[.raw 2 0x37df55f 10 0x1350133013006012b02]⟩,⟨2,0x46a0b8e4437dfb36,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x11d6210ce40a9828c,0x120101011001,[.raw 2 0x37ddd7d 12 0x1360201390134012b022208]⟩,⟨2,0x3c15478e5564836,0x1001010111200,[.raw 2 0x1f7757f 10 0x1390201350134013206]⟩,⟨2,0xfb453c4d5e537a26,0x111021000011,[.raw 2 0x357dff5 8 0x132020139022404]⟩,⟨2,0xd5be25fb623c8106,0x1021010100110,[.raw 2 0x1f777d7 12 0x1390134012b022208013602]⟩,⟨2,0xf7bd284139d00c0,0x112011000011,[.raw 2 0x35f5ff5 10 0x1320201390134012f06]⟩,⟨2,0x1ac0af7dcb3db934,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201390134012f06]⟩,⟨2,0x4809a3600f4dc930,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1330130012f06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14547.length) := [(0x71d51a841a7fb37e8,3,29),(0x8ba193acec957b314,3,46),(0x170a2685b694125f80,10,36),(0x7da43618d2ab7c850,13,35),(0x4b5a4037bdeb371c,14,14),(0x1f560ce84f7193cbc,14,34),(0x165d5be20f3beec2c,14,43),(0x53ebca245ea997e6,14,45),(0x97c64a4cc5ebf144,14,51),(0x304b33e4852b8762e,14,53),(0x6b0903d62f931d4,16,35),(0x1bdb74bf610b27cd0,17,34),(0x28023929a31f00b50,18,34),(0x245f8a1bcb14205cc,18,52),(0x6fc509a3c8bf881c,20,35),(0x343bd87d74caa4b0,22,22),(0x4d6c6b6375cbde264,22,35),(0x1c2d8160d7f22bcbe,22,48),(0x29bbb4f32400e3290,22,51),(0x26e105faaa5ee8524,23,52),(0xee02ec8b2167fc70,24,36),(0xfc2005f7921c0f0,24,40),(0x28a352beffe58800a,24,47),(0x1b3e14b198bc75a3e,24,56),(0x708f46012c581080,25,29),(0x943e7e321a1951b6,25,43),(0xee3938ecd98ebe9a,25,46),(0xa5671d9f8ddcb066,25,48),(0x8469f521c41cd6fc,25,52),(0x67060ef9239f59c30,26,35),(0x2d477b12ecb8669a2,26,46),(0x2024f96eacb674a8,26,48),(0x38c00ddda77d606e,26,51),(0x1d53332ae0e7f7c74,28,48),(0x10c494c892dea5b6,28,50),(0x1c4377ef819e4496c,29,35),(0x2cf05efde2f6267ac,29,36),(0x98ec0a763f8da8ac,29,48),(0x18410f6ca2e68e478,29,54),(0x81e2691550516e634,31,34),(0x47513120f32ce9c28,32,36),(0x164ccf29fd19fe1c4,32,48),(0xe6ff80c9551c329e,33,51),(0x4407d0281a10525c,34,38),(0x21084ead2cb0af7c,34,42),(0x178eb72fb0962e3744,34,53),(0x70dd78be749d7dfc2,34,56),(0x7a33d42717a76dfc,35,39),(0x360001e280b5d4684,35,49),(0x86d9d55fa087cbf8,36,38),(0x17962e76a9ad13705a,36,54),(0xf908726333e6d06e6,36,57),(0x17e348a36cde65b3,38,50),(0x32a6aea97393392a,39,43),(0x38dace5e1e174a90,39,48),(0x7e6412e0986ec3aa,39,52),(0x4f93ad4469f1c320,40,50),(0xc177b672d1435b23,43,43),(0x44be8333591587ed3,43,56),(0x47b620a4f67fb552,45,46),(0x1a45748de7f5f9292,45,47),(0x6cac57ddee99a38ff,45,51),(0x47d9e1c0e2738741e,45,55),(0x2af14eefba59c1f48,46,46),(0x119572b79abad09a,46,51),(0x218f556605cc17d0c,46,55),(0x18cbc661c6550772f4,47,57),(0x287ff0ddf0faf7f37,48,50),(0x6d301cc532a7d7ff6,48,57),(0x4e6e5139fbaec96fc,49,51),(0x4d038292b0df85fbb,49,52),(0xa9c708e4a6724408,50,50),(0x4417712f78cc0d48,51,51),(0x2db2b7084832f9f4b,51,54),(0x4d04f97b462577416,51,55),(0x195f1be74aa7a92aaf,51,57),(0x3f940d5eb75ea963c,54,54),(0x4d759dabe5defac1e,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 90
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
theorem conclusion : AffineWireTree.Solves t14547 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14547

namespace W113Vega13.C00.N14548
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14548
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14548.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x29326f0da18014fd32601fe,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x40fb89521feb0270c07326,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,0x272f172a80196843d87b24,0x2100100111100,[.raw 2 0x37df55f 10 0x1350133013006012b02]⟩,⟨2,0xaf2b7eb2ea009f0c29496c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x362f265ecd6db0d246cee4,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133013006013202]⟩,⟨2,0x1965b46106ea1b6b326bd6,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13702013501320130020108]⟩,⟨2,0x5c9469cb7c37db6db3a8e,0x211011000011,[.raw 2 0x3d75ff5 10 0x1320201350133013006]⟩,⟨2,0x94c2a3d25337876fa3a42,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x19cbcbb0c9dd79ba86eaae,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1c771cf5482ae8ac913e16,0x1101001210011,[.raw 2 0x177ddf5 12 0x13501320130020108013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14548.length) := [(0x31d853b63c6a574ca40b2dd8,2,34),(0xacbe0b0773b573b4ca83e2a,2,47),(0x178a88463d737258a3b58e4,3,13),(0x1ba8dfa5638f480d550550,3,15),(0x1dc73389532b73db4486e9e,13,43),(0x8194b4de52ab5562bd92a,13,46),(0x111febcbbc64aa3eb81f74,14,24),(0x29f8abde288f90b6d16048,14,25),(0x8b15c8fd1323d9fd1d66fc,14,26),(0x19fd0a6ca4b902a3ad85176,14,47),(0x29e205e24d8548ce663ad74,14,51),(0x514a91b505fe0683489e26,17,54),(0x1f64652e4381388f1ab8f66,19,48),(0x204bce06905abe3a7ca044c,19,54),(0x1bb0a4b80197de3dbfc9d40,20,48),(0x839370b1ce66ee8aaeb9c8,21,51),(0xa32b8b92897adec6292afc,22,25),(0x1f5ea76cee3af47a9779574,22,34),(0x3f62743f0f1e76c6b55bfc,22,36),(0x19ddb70a4abae69850ddcec,22,53),(0xac12a23498963d271f2d8,22,54),(0x7ac604c371b28e6b8b3c02,22,55),(0x148a130ff780f12164c791a,23,48),(0x354feb1e6d9ac3a77297e04,24,34),(0x693f5428fe43688fadd8f06,24,47),(0x1b15efe379c5a6fa5450968,24,50),(0xfc40db69f2d0a37988c134,24,51),(0x4b6e5eb499b5c5015f1008,24,54),(0x13e0c8823c167e9f0fbb4e0,24,55),(0x42c39712535e55aa154800,25,45),(0xd239aec913b33c3b7aa5cc,25,48),(0x62cb64570577e816c160,25,50),(0x578817a3dfae8e0305656c,25,52),(0x21c7fdcce6e75c323b6d514,25,54),(0x1b8d58ced4ef808e2cf2b28,25,55),(0x15aadf99a0f86314b5e59ca,26,45),(0x473cd28d27c56bab6f15a16,26,48),(0x38ce9754ee3d117ae6b6bca,26,51),(0x5bf86ef21efbda8ee37982,26,52),(0x1c3ed8915d2028915ccda02,26,54),(0x51c122e09de30ff127dda8,26,55),(0xdda5a6d4598dffb65a4c8,28,48),(0x131ab13c32e84e3724d22dc,28,54),(0x314719872ada8a603eb8258,29,35),(0x1162111c6d493fa1cb2dad8,29,43),(0x16a33ff7c949d12d5fd6b16,29,45),(0x188b6f8e8f320208cc0f3b8,29,52),(0x2d4ba8ac928869583ff746,29,55),(0x533a3d57edcd574807d5be,30,48),(0x16bde8f99cca86c1b75e6f0,32,34),(0x876384ed8fa4f7fd486c14,32,46),(0xc41410bfe87edd90a6324e,32,48),(0x539c4b8d69c056d1cbbb5e4,32,51),(0x12e926ecd8763a28066ff10,33,34),(0xa6d97a19a31ab7adf5fdd4,33,48),(0x1337207d327e4425b33acf4,33,51),(0x19b284244381afcbbeedfa8,34,49),(0x54cb01fa168f179b474ae,35,39),(0x15363006834ba506bb6c766,35,46),(0x328d5bec8a38a721287f38a,35,49),(0x1328ec483f389f7441c059,38,54),(0x295d0f93238cda519b51ed,40,54),(0x3085d0ca02d60e03484186,40,55),(0xeed60d34ea8b62fb81f25,41,48),(0x2289461ed5417eecbc7d3b2,43,51),(0x905e57538010fa1e3da51b,43,55),(0x175a03a3a86e5f75416276f,45,46),(0x6736815d7afb076cd844e6e,45,47),(0x4350651b30ac07cf34bb084,45,51),(0xca84550b0d24562ea3e36d,46,46),(0x11784549c8002d713b1b093,46,48),(0x983012b8c1ef5ee0730b5f2,47,54),(0x45fa94d5315b47c14ac70f3,47,55),(0x5b379de3b392502df38d23b,49,51),(0x375033d5ddc576a00819e99,51,52),(0xa0dc07d6bd3c42f55d32ce,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xb74dbd7dba6bd53c5730,![23,2,12,-2,12,-19,-40,-19,13,27,-3,23,23]),(0xc4838d4eae74ca675b30,![0,21,-40,-30,-16,-29,12,15,5,27,23,0,0]),(0x1c16b7a48ce0f39cb7d518,![0,2,1,-2,0,-3,1,-1,0,-2,1,0,4]),(0x1856293e4df95935268cb14,![1,-4,0,0,0,-1,-1,4,0,1,0,1,1]),(0x25e32a89314f62a5024348,![3,2,1,0,0,-3,-2,-2,1,4,-2,3,0])]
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
theorem conclusion : AffineWireTree.Solves t14548 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14548

namespace W113Vega13.C00.N14550
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14550
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14550.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1c65eb8e267af74e4,0x110101000120,[.raw 2 0x35ddfdf 14 0x1340201370136012f020702030a]⟩,⟨2,0x747ea68a055bd0f1d6,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x31702b33fdb377cb2e,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133013006013202]⟩,⟨2,0x213af0838515c7b874,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x5819dd617f58c02212,0x211011000011,[.raw 2 0x3d75ff5 10 0x1320201350133013006]⟩,⟨2,0x25db0b2229d147189a,0x110101011021,[.raw 2 0x35ddd7d 19 0x3c371e3305311e2f01270a210c173c0f013602]⟩,⟨2,0xfb4fb2acfbf2bb3fc,0x110101211001,[.raw 2 0x35ddd7d 25 0x19371435052f01280a240a230220021f081e0a1c3715013602]⟩,⟨2,0x20d8d2e36dd599731e,0x2100100111100,[.raw 2 0x37df55f 10 0x1350133013006012b02]⟩,⟨2,0x179c01dd9cbb951a38,0x1001010100120,[.raw 2 0x1f777df 19 0x136023c371e3305311e2f01270a210c173c0f]⟩,⟨2,0x5bb4ad4030bc1d0e8,0x1001010110021,[.raw 2 0x1f775fd 12 0x1370136012f020708013102]⟩,⟨2,0x431f85b6281f5f4872,0x1001010111021,[.raw 2 0x1f7757d 14 0x1370136012f020702030a013402]⟩,⟨2,0x44f0386369a649b566,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1360219371435052f01280a240a230220021f081e0a1c3715]⟩,⟨2,0x11ce2cf780d7dfc8f0,0x210011000111,[.raw 2 0x3df5fd5 10 0x12d0201330130012f06]⟩,⟨2,0x5bd75e56062fe6354e,0x110101010021,[.raw 2 0x35dddfd 17 0x1e3701293c240a210c1d550b0136020304]⟩,⟨2,0x2da208f2e829c1b52e,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1330130012f06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14550.length) := [(0x2758366e90e228d6a0,3,15),(0x3f9159e0857c53d0f4c,3,22),(0x28b0596ba2212bb54,3,38),(0xb2646ae16af6b26f0,3,39),(0xedcf03c29aebece1cc,13,55),(0x154fa73c2efcb70f6b0,14,34),(0x91b874219fa6133bc2,14,51),(0x1972dbc607720bea710,14,53),(0x4b3898a8b2831db334,14,55),(0x716a02c4ec0d0ad222,15,53),(0x1c0ddc177d7813d586,15,55),(0x4dd1d50a776077462a,16,46),(0x6498ccabfe1d2cb460,17,47),(0x8c17ca0b6c986a2fec,17,48),(0x427cfa699ffb85be5c,17,55),(0x6e77c20b150b6e06d0,18,24),(0x11e7fc86063553e659a,18,46),(0x225fdc347dbb0f8c1d8,18,55),(0x314bc1eccce52b8260,20,48),(0xc8236e0a573727784,21,48),(0x12d3668fd6ecf21a10c,22,35),(0x1abb0f0f99077df5ca0,22,36),(0x80c14472eeffebea0,22,40),(0x48a74fe39b194eb74a,22,46),(0x548aecae4cf98571ca,22,48),(0x13cd5df6649aa9153be,22,54),(0x1831a1a0f631827b80,23,24),(0xa08839b6d987b0e1c,23,29),(0x12633a4628959b023ce,23,47),(0x6411b7052b9b93bc2,23,51),(0x9207b206c848a769f4,23,55),(0xcf547e723d1f3bfe2c,24,34),(0x2164deeb22ede954ee4,24,36),(0xb971f384463ab74e6,24,40),(0x1c71774f45837784ad2,24,50),(0x5ce3ca263375cf07f4,24,51),(0xfa90a681b60d5957a,25,52),(0x10702c0c2951ecceb88,26,48),(0x2b29926bc4d7211b48,26,51),(0x1f08c1d18aca6953808,27,50),(0x52437bb9aca256b10,28,40),(0xf5a046175b527bee94,29,36),(0x54594fd84150aae210,29,47),(0x840a0a0ed8213e314,29,52),(0x876cdae78aea33e7e0,31,46),(0x72f74a100eab23a784,31,51),(0x40f71c8fc0755a4b9a,31,55),(0x2fbdad67fec5f08e0c8,32,36),(0xbc99f60d716f2106a,32,40),(0x5ba2f3140cb48e102c,32,47),(0x177939388fd80f8826,32,48),(0x350d0f4a9f20d20694,32,51),(0xd555e82fe3c7d4a9c4,33,51),(0xdc3e0e8f3a273be24a,33,55),(0x2035abed6d99877702e,34,53),(0x1d5aed0a6fc75ef82,35,38),(0x29c5d392d0f66b91ea,36,38),(0x1583d7cab502b772f1,38,47),(0x709c24b2b3baedc04,38,50),(0x2714581e3f81a6690,38,55),(0x19d266aaa4825da56,39,43),(0xd94a75f9ff927d07,39,46),(0x1b67a12a304d71a22f,39,48),(0x45d7d70907632e34d,39,49),(0x8c554fdbb5dd0d1bf,40,43),(0xaa937439a9fcad92f,40,45),(0xe429a939d297d2ab8,40,50),(0x1aa3910b3abbe4d345c,43,43),(0x26a815e5ad1648e2222,44,47),(0xa410a0f634c740126a,46,49),(0xa636a225ce872cdf9e,48,52),(0x5a3c8b65dce5306f7,48,54),(0x20855c9e991ab68a47a,49,54),(0x12ecb1dc5657e5f9cdd,51,53),(0x23851fde0895f0a0e71,52,52),(0x10f3a6bdbc7613c8d1c,52,54),(0x132d1dea5a50d9bb707,53,53)]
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
theorem conclusion : AffineWireTree.Solves t14550 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14550

namespace W113Vega13.C00.N14554
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14554
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14554.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x23a40b938380fb87c,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0xe329363780289652,0x110101000210,[.raw 2 0x35ddff7 12 0x134020138012f012d020308]⟩,⟨2,0xed7ebcc72fba9022,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020306013202]⟩,⟨2,0x9b2fbd0bbfc4bf32,0x110101011201,[.raw 2 0x35ddd7d 12 0x13a012f012d020308013602]⟩,⟨2,0x3716d5faaac47d16,0x1001010111200,[.raw 2 0x1f7757f 12 0x1380203040134012f012d06]⟩,⟨2,0x444485bfafa1ce4,0x1001010111201,[.raw 2 0x1f7757d 12 0x138012f012d020308013402]⟩,⟨2,0x6244e6b9227aea44,0x2100100111100,[.raw 2 0x37df55f 10 0x1350133013006012b02]⟩,⟨2,0xcf329d1b39d1a2d8,0x1002010100110,[.raw 2 0x1ff77d7 12 0x13602013a0132012f020308]⟩,⟨2,0x7094bc474f13892,0x1001010100210,[.raw 2 0x1f777f7 12 0x13602013a012f012d020308]⟩,⟨2,0x11efa7ba86be8586a,0x1001010200110,[.raw 2 0x1f77fd7 16 0x13602013a0132012f0224022302030c]⟩,⟨2,0x584f8e6baf0017e0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380131012f06013202]⟩,⟨2,0x4772aabd56360530,0x211011000011,[.raw 2 0x3d75ff5 10 0x1320201350133013006]⟩,⟨2,0xaab12b9fb360b8f2,0x112101010001,[.raw 2 0x35dddfd 12 0x13a0132012f060136020304]⟩,⟨2,0x2939c89e215a7e06,0x112011000011,[.raw 2 0x35f5ff5 10 0x1320201380131012f06]⟩,⟨2,0x437cc411cca650be,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x12f012c012b06013302]⟩,⟨2,0x3751f9ba75e8466,0x110210001110,[.raw 2 0x35f7f57 10 0x13302012f012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14554.length) := [(0x6c60b72fa2c33fc2c,0,53),(0x67ccdf16b440afa4,3,15),(0xf2d0293ba35d15e4,3,41),(0x8e9aa62fc52769ea6,11,53),(0x2d552cbcf16651b6c,13,45),(0x287a53cc2be2fe1d4,13,48),(0x1852d5584cf432ee,13,53),(0xd178204600dc02548,14,34),(0x59c159b23ed7a1a8,14,35),(0x2f131fc5479c39e8a,14,45),(0x1ea05a7ebc05e0368,14,46),(0xb1d45ee06ff938ca,16,45),(0x5c1c47c62b01c078,17,51),(0x66a4e8de05adda18,22,34),(0x582a09ee4c459bd0,22,36),(0xf59c185b000de138,22,45),(0x12a2fee169f97c30,22,53),(0x29df4ce2361f8fe98,24,34),(0x82b3a9616683406c,24,48),(0x1f6ff53565fe1fba8,24,51),(0x6cd69e9c0e746760,25,46),(0xd4c5971f7813b400,25,48),(0x6225ad5d5728da1d0,26,46),(0x224f6b0dfb4afefbc,26,48),(0x328c49185dd4a5f4e,26,51),(0x25506137d3f9574be,26,53),(0x1625c995a809b21a0,28,36),(0x22b0ecd0fef6517f8,29,48),(0x31703856644cf1190,31,34),(0x140061ea40e8f59f4,31,50),(0x5c6870aff730e9978,32,34),(0x191707a21ccf5466c,32,36),(0xdfa74433cd8f41e,32,40),(0xa69eb69956deb02,32,51),(0x23d45623c39dab18,33,34),(0x9a79d26870388c6c,33,35),(0x1102ea69d2508cdd6,33,46),(0x68fa46b60ef26174,33,48),(0x2ad15114ba89b4d2a,33,50),(0x9183740f84b2858c,33,51),(0x2aa39c19d80b20b90,34,53),(0x474d8725a81f0407a,34,58),(0x16c8e8035f814edc,35,39),(0x4b72a5c4f894da52,35,42),(0x479ca96edcff89f2,36,38),(0x309c3c927b7dc08a70,36,58),(0x2b13683bfc762e4a,39,52),(0x962d5659b0fe816,40,40),(0x73a2a7fde419206c,40,47),(0x1949cf2a1abf4b8d,40,55),(0x56d79c886031df22,40,58),(0x4cc5d440a2f007052,43,43),(0x89bbf853a4f76c10,43,52),(0x1adf56974c7c63172,44,51),(0xb20bd2df64b322d2,45,46),(0x315327745ddf7ab18,45,47),(0x205049a85a60e94a9,45,51),(0x2c54f4d17fb6fdb74,46,48),(0xbe46139758038fe39,46,49),(0x3a16064ebf6f288ce,46,52),(0x8dd50afa6015bbc5,47,53),(0x8997d0b072e6c2d3e,47,56),(0x76c23e95af4aea4d7,47,58),(0x10a0a1b692c10bcae,48,52),(0x4ab0766e5f4793de2,48,58),(0x275a8d3128e408393,49,52),(0x699b87f8b0699138,50,52),(0x6a01ffea883517a6b,50,58),(0x20ed763566e50df74,51,53),(0x3cc30de17c6fda450,51,56),(0x5380d15efd6652ae0,53,53),(0x131b37450e5e7b59f,53,57),(0x3efdea555f7ea6e9b,54,54),(0x1504bbb6274a12bf9,54,56),(0x128672e4d49cf88fc,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 90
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
theorem conclusion : AffineWireTree.Solves t14554 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14554

namespace W113Vega13.C00.N14555
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14555
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14555.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x83bbb7c1ec460,0x1001010111200,[.raw 2 0x1f7757f 12 0x1380203040134012f012d06]⟩,⟨2,0x376dd816489e78,0x1001010111021,[.raw 2 0x1f7757d 8 0x13a020404013402]⟩,⟨2,0x3059ae05662d8,0x1001010111201,[.raw 2 0x1f7757d 12 0x138012f012d020308013402]⟩,⟨2,0x46571545413e58,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020306013202]⟩,⟨2,0x1c57c46b87e8a2,0x1002010111100,[.raw 2 0x1ff755f 12 0x13802030401340132012f06]⟩,⟨2,0x16aba09902db46,0x111021000011,[.raw 2 0x357dff5 10 0x1320201380224020306]⟩,⟨2,0x4f535d3d3b69ac,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x5d605c47b5ec,0x110101000120,[.raw 2 0x35ddfdf 8 0x13402013a020404]⟩,⟨2,0x2bdc99484e2f4a,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133013006013202]⟩,⟨2,0xb4aaf0140569e,0x211011000011,[.raw 2 0x3d75ff5 10 0x1320201350133013006]⟩,⟨2,0x4970b284394e,0x110101210100,[.raw 2 0x35ddddf 30 0x643832354b34322d192c192b012a0329012832225a20141d01fa19013a02]⟩,⟨2,0xb3e22d9cab9f4,0x1001010201011,[.raw 2 0x1f77f75 30 0x13a02643832354b34322d192c192b012a0329012832225a20141d01fa19]⟩,⟨2,0x466026fa6e36cc,0x2001010100110,[.raw 2 0x3f777d7 10 0x13602012f012e012d06]⟩,⟨2,0x227bd70528be18,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3993c8d452dac,0x2110101011001,[.raw 2 0x35ddd7d 10 0x12f012e012d06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14555.length) := [(0xba85fbd34f9fc4,3,25),(0x5b78f4a8b037a24,3,34),(0x1e6694a4bb0d8a8,3,36),(0x80e5a97204dea9a,3,58),(0x236f97d0a5c6340,4,47),(0x48e268ae03038,13,48),(0x6235d9cbedeb34,14,34),(0xba215d9a275ac8,14,45),(0x2aecd07d91586a,14,51),(0x5cf77d15391b56,14,53),(0x7908085550987e,14,58),(0x3041226a1f0bf0,17,34),(0x148219646ab238,22,35),(0x1eb6f3bebcfc94c,22,36),(0xd529def7a8c822,22,45),(0x2ce15e426184e8,22,46),(0x2f574980272310,22,48),(0xa3cae6a4b21c50,22,56),(0xb022faf079bd5a,22,58),(0x2f9869a2f5ac28,24,32),(0x2903dc92fd5f2a,24,57),(0xa9cf8e034ff974,25,47),(0xf2ffb0645e436,25,56),(0x19bf1c9c3c43940,26,35),(0x1b04df8ffa5a814,26,46),(0x9bf5563d764ce,26,47),(0x1e4f2b8c32bf8,28,40),(0x355d183a1044b2,28,58),(0xc7fd86b7c9b7c,29,29),(0x1f2a38dfd6a7ac,29,46),(0x790a5edd658816,29,58),(0x33f89e67e6f61c,32,32),(0x5c07bd63884e04,32,34),(0xbe1abe3bd4c420,32,36),(0x1bfdfdc42ed1c,32,40),(0x553dbdfc541170,32,57),(0x3d83cb502a4afe,32,58),(0x87ce585cf19018,33,34),(0x8ce2fc9875e1d0,33,46),(0x617f0849a88950,33,58),(0xa9b30ea77d19a6,34,53),(0x230517782d2187e,34,56),(0x3cc4fd94590eb22,35,46),(0x2dc6855a53aa42,35,48),(0x3eeb43d09ea8d4,36,55),(0xe96d7ed21c13,40,40),(0x2d3812873caa1,40,47),(0x3376d0400b774,40,55),(0x7309acbc6a6185,43,46),(0x3c516b04a6ceec,43,48),(0xc1d6eb8e58eae,43,56),(0xa273a62d98c3f0,44,47),(0x37168ca98ad7dd,45,47),(0xc9b41ebb489a7e,45,48),(0x3eff10c5b682cb,45,55),(0x1e512051ff6de85,46,46),(0xf50eb5e7295f3,46,49),(0x10790a988b40f08,46,54),(0x195f0bf70efcc63,47,53),(0x1af93a39b51b48f,47,56),(0xb2aba2c508a694,48,48),(0x1218e723d99b041,48,52),(0x7f1acc1000ec51,48,53),(0x1b48c9c7adc597,49,51),(0x800fc3b7c7baa4,49,58),(0x141612995facff0,50,58),(0x57c0e2f4bc9bee,51,52),(0x1c6b70870f3c454,51,53),(0x36b841b7c39299,51,55),(0xcc2388074c82b6,53,53),(0x5e4d3ceb9698ca,53,56),(0x76f30b8406ade3,54,56),(0x76b94ba40ab651,55,55),(0x29e219c70f442e,56,57),(0x412ddf8c68d42e5,56,58)]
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
theorem conclusion : AffineWireTree.Solves t14555 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14555

namespace W113Vega13.C00.N14556
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14556
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14556.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1a05c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020306013202]⟩,⟨2,98889,0x110101000210,[.raw 2 0x35ddff7 12 0x13402013801350132020308]⟩,⟨2,0x2ba90,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,58854,0x1001010111200,[.raw 2 0x1f7757f 12 0x13802030401350134013206]⟩,⟨2,0x1dfb8,0x1001010111201,[.raw 2 0x1f7757d 12 0x13801350132020308013402]⟩,⟨2,70814,0x2100100111100,[.raw 2 0x37df55f 10 0x1350133013006012b02]⟩,⟨2,0x2e150,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133013006013202]⟩,⟨2,91092,0x111021000011,[.raw 2 0x357dff5 10 0x1320201380224020306]⟩,⟨2,10392,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,37387,0x2001010100110,[.raw 2 0x3f777d7 10 0x1360201350132012e06]⟩,⟨2,35593,0x2110101011001,[.raw 2 0x35ddd7d 10 0x1350132012e06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14556.length) := [(9138,0,0),(18271,0,1),(19236,0,2),(18155,0,3),(17044,0,4),(17569,0,5),(18112,0,6),(17823,0,7),(17537,0,8),(17438,0,9),(17061,0,10),(19330,0,11),(19586,0,12),(8755,1,1),(17099,1,2),(18154,1,3),(19085,1,4),(18530,1,5),(18071,1,6),(18522,1,7),(18614,1,8),(18675,1,9),(19070,1,10),(17425,1,11),(17177,1,12),(8956,2,2),(18116,2,3),(18426,2,4),(18008,2,5),(17564,2,6),(18702,2,7),(18115,2,8),(18219,2,9),(18432,2,10),(18713,2,11),(18547,2,12),(9062,3,3),(18105,3,4),(18124,3,5),(18089,3,6),(18160,3,7),(18110,3,8),(18142,3,9),(18105,3,10),(18086,3,11),(18165,3,12),(0x93db2,3,24),(0x1a02b7,3,29),(0x39dab4,3,34),(26769,3,39),(83187,3,40),(0x135326,3,43),(0xe5ad9,3,48),(0x2ec8b9,3,51),(0x160f6b,3,56),(8888,4,4),(18157,4,5),(18636,4,6),(17508,4,7),(18123,4,8),(17916,4,9),(17792,4,10),(17671,4,11),(17839,4,12),(0x16eff0,4,34),(0x93d0ff,4,35),(0x190559,4,46),(0x56c1e9,4,47),(0xe44f0,4,57),(9051,5,5),(18180,5,6),(18122,5,7),(18090,5,8),(18347,5,9),(18340,5,10),(17395,5,11),(18355,5,12),(8892,6,6),(18590,6,7),(18128,6,8),(18714,6,9),(18858,6,10),(17123,6,11),(18193,6,12),(8752,7,7),(18086,7,8),(17555,7,9),(17335,7,10),(18860,7,11),(17827,7,12),(9038,8,8),(18280,8,9),(18289,8,10),(17385,8,11),(18297,8,12),(8953,9,9),(17750,9,10),(18072,9,11),(17360,9,12),(8834,10,10),(17955,10,11),(17078,10,12),(0x20510d,10,57),(9451,11,11),(20403,11,12),(8557,12,12),(0x19103,14,51),(0x182e3a,22,35),(0x6e2ed,22,36),(10976,22,40),(90071,22,51),(0xb8eaf,22,53),(0x245b6,22,55),(84403,24,32),(0x375fe,24,51),(85135,24,56),(1780,25,35),(0x46743,25,46),(0xd0f5a,26,35),(0x241dc,26,46),(1884,28,40),(22959,28,51),(0x28abd,31,51),(0x1559ef,32,34),(70308,32,35),(0x14343e,32,36),(33526,32,40),(0xa1717,32,43),(0x35645,32,46),(0x3c5a7,32,47),(0x21bcf,32,55),(0xc4fd3,32,57),(0x34dcd,33,35),(0x5ee98,33,46),(0x3bd8e,33,51),(0x60d62,34,45),(0x2afb8,34,53),(0x35438b,34,56),(0x1257f6,34,57),(0x3e40ef,35,46),(0x2d916a,35,49),(0x16b1f2,35,52),(0x5e7d6,36,47),(0x2c6d7,36,56),(0x8c314,36,57),(8434,38,51),(77093,40,47),(21638,40,56),(0x32e9e,45,46),(0x59443,45,47),(0x90572,45,50),(0x99664,46,46),(0xa6f39,46,51),(0x97174,46,53),(99455,46,56),(0x37451,46,57),(0x12627b,47,53),(0x10ffb8,47,56),(0xff807,47,57),(62403,50,50),(0x1cddb,51,51),(0xaf575,51,52),(0xedde7,51,53),(47139,51,56),(78932,53,55),(0x797c8,53,57),(0x3e645,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(728,![32,-19,18,0,-14,-11,-13,6,-11,-12,-17,40,30]),(23114,![2,4,-1,0,3,-1,-3,-2,-1,-1,1,1,0]),(2000,![22,-18,-10,0,12,12,1,0,12,-2,-1,19,-40]),(941,![31,-33,-32,0,30,-2,-32,40,-2,32,40,-30,30])]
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
theorem conclusion : AffineWireTree.Solves t14556 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14556

namespace W113Vega13.C00.N14559
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14559
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14559.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x36422d9cad924c36,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a020404013202]⟩,⟨2,0x1c650d09d758acb6,0x1000210111100,[.raw 2 0x1ff755f 12 0x13a02040401340132012f06]⟩,⟨2,0x15b921021ebd9c88,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x38face8ea56dffe8,0x1001010100120,[.raw 2 0x1f777df 8 0x136020138020404]⟩,⟨2,0x19b71a552b9f9a6,0x1001010100210,[.raw 2 0x1f777f7 6 0x13602013902]⟩,⟨2,0x20d1812b29222498,0x111021000011,[.raw 2 0x357dff5 8 0x13202013a020404]⟩,⟨2,0x16652efecbe8e62,0x2100100111100,[.raw 2 0x37df55f 10 0x1350133013006012b02]⟩,⟨2,0xb14e52006f6feb6,0x110101001021,[.raw 2 0x35ddf7d 8 0x138020136020404]⟩,⟨2,0x1038eac985eaffc8,0x110101011021,[.raw 2 0x35ddd7d 8 0x138020404013602]⟩,⟨2,0x1907de47fe9a2c7c,0x110101011201,[.raw 2 0x35ddd7d 6 0x13902013602]⟩,⟨2,0x5ec79a6aa2162fc,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,0x39c9e65f5859f04,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x45578a2732a3996,0x111021010011,[.raw 2 0x357ddf5 8 0x132020404013a02]⟩,⟨2,0x4a800d4d265076e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x44b6c07ab164c20,0x1011010201011,[.raw 2 0x1d77f75 12 0x133012f012b022308012c02]⟩,⟨2,0x7658750a984ca94,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1330130012f06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14559.length) := [(0xa8e84f18603a4a04,3,13),(0xc9cbe47444ae5fa,3,51),(0x3395add179ddb384,10,25),(0x56cb611e1e9185146,10,58),(0x5de4a05e73145352,13,46),(0x4741f946c0afbfac,13,53),(0x18273152b660e93c,13,57),(0xccd589a2bc09a23c,14,35),(0x499297108ed2abd8,14,45),(0x2328cfcc09c165a6,14,50),(0x44fc2d65d504cb36,14,56),(0x5c3cb05266494f56,14,58),(0x45ce5f0b2f969238,15,35),(0x98584a84b8ac080,15,45),(0x152b7c6cb6c19690,15,46),(0x1482f257258355f8,19,48),(0x52066fa6dd71a2e,21,48),(0x8287202551c2f4,22,25),(0x49b74f061e3770d4,22,35),(0x1ef19cc897de0726,22,43),(0x5ea0aba773db144,22,46),(0x11db6d4f5861fe66,22,48),(0x263ef58087566460,22,54),(0x30ad9ff1f9b1158e,22,56),(0x79fee4a215e335c,23,29),(0x8412aea2cecb878,24,24),(0xfafd21d085ae294,24,25),(0x22083bf8531e60a8,24,29),(0x46f2ece0658449e8,24,36),(0x252e0e07020512a,24,40),(0x14057e7571dccb74,24,44),(0x6a0f317b9582faee,24,47),(0x5c899eddfe79ba24,24,56),(0x1024b669f83b00112,24,58),(0x26e3212804d09e48,25,48),(0xe15f87972fe9bda,25,57),(0x1394f73ff8b2e078,26,26),(0xf05b6f16c1c163d8,26,34),(0xbd3b27ec1f60c59e,26,46),(0x5619ad72fd61e28c,29,32),(0xf6f96220af305ac,29,33),(0x6e3a3c6ee851a0e0,29,43),(0x54be1b723410faf2,29,47),(0x443e2df16b5ece48,29,48),(0x493a40b98e58c8a0,29,49),(0x6dec5c7e0371ad4,32,32),(0x13a443542f911774,32,46),(0x3af51cae309e667a,32,47),(0x6a00f947045ac1d4,32,56),(0xa48913e86628f272,32,58),(0x18239acd2ed7ef4,33,33),(0x2147beacb4ca72ee,33,46),(0x1e98493134b507f0,35,38),(0x192f17c465c1e1ce,35,42),(0x399c5e698cef50,38,46),(0x3d3188cda557070,39,48),(0x32c65e2fe5c4b41,40,45),(0x2d91e255d06be2c,40,46),(0x4454de7db0953bf,40,57),(0x5859769a63d021d,41,57),(0x4a28d2215bedb0e,42,54),(0x5192c29afe9ddf33,43,50),(0x1212437482b78e24a,45,53),(0x55adb9b4ceda6a52,46,46),(0x22553fbe32983e5e,46,51),(0x590dc4f93a8558e,49,49),(0xf2ad53e6306ebedb,49,51),(0x1057a6e30e91c4fdb,50,50),(0x117f0cb70f4df3c9,51,51),(0x117f0cb70f4df3c9,51,58),(0x64447cff7fd43e98,52,52),(0x958d70f822b93c38,53,57),(0x2424a138e38ef557,54,54),(0x4864d5797d8dacf6,54,58),(0x71fd53dff7808573,56,57)]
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
theorem conclusion : AffineWireTree.Solves t14559 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14559

namespace W113Vega13.C00.N14560
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14560
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14560.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3a70d4e14d0460,0x2100100111100,[.raw 2 0x37df55f 10 0x1350133013006012b02]⟩,⟨2,0xfce3d20dfecbb4,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x325f82a356e47c,0x211011000011,[.raw 2 0x3d75ff5 10 0x1320201350133013006]⟩,⟨2,0x6d9fc89435fe1c,0x1001010100120,[.raw 2 0x1f777df 8 0x136020138020404]⟩,⟨2,0x57b65bec06fb00,0x1001010101120,[.raw 2 0x1f7775f 10 0x136020304013a022404]⟩,⟨2,0x30b9e2179e14c4,0x112001010011,[.raw 2 0x35fddf5 6 0x13a02013702]⟩,⟨2,0x5ab82015c0db84,0x110101011021,[.raw 2 0x35ddd7d 8 0x138020404013602]⟩,⟨2,0xb699225552cd74,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133013006013202]⟩,⟨2,0x334c601d9a5b8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x793a5f1e94150,0x210011000111,[.raw 2 0x3df5fd5 10 0x12d0201330130012f06]⟩,⟨2,0x2cd0ac1efd1a94,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x16b7d18e82078c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14560.length) := [(0xf37b9b4b3772f0,13,45),(0x134891fd4d47c60,14,35),(0x17fdd2a01487338,14,51),(0x17e2ce790da9b60,14,53),(0x5c06c9c2a3b404,14,56),(0x2ae7ab105d0ea8,15,48),(0x5b4bcb61e6d86c,15,53),(0x5b20a0dc06c3218,22,35),(0x1d613933633e8c0,22,36),(0xed69b35f4207ec,22,46),(0xa5309970163fac,22,53),(0x652214a6df47a0,22,54),(0xacb3e332038ba0,22,56),(0x8039015633c9f0,24,28),(0xdcfd53f710a18,24,32),(0x2f2027cf6d8f4e0,24,34),(0x235a3bad35c428,24,40),(0xd0d6f94b2f12f4,24,50),(0x847aa11f89610,24,51),(0x10c785a7495bb78,24,56),(0x58375e772c6464,25,46),(0x5a346d6ddde30c,25,48),(0x3dcf2e3face8e0,25,57),(0x184aac5c69547de,26,46),(0x11b0aae10ba2a2c,26,51),(0x15b87e78dd26884,29,50),(0x5904046cf29928,32,34),(0x5da6caa98c40d30,32,36),(0x52e3b7d4dea40,32,48),(0x6a085be8d1bf6c,32,54),(0x1923c905104cd18,32,56),(0xcbff370ed1bdc8,33,46),(0x20899d9c8c38200,33,48),(0x380042fdc706b4,33,51),(0x4eb53c1f37c501c,34,45),(0x76ed67132613574,34,48),(0x1addbe5f553a820,34,49),(0x8cf34ceda9010e0,34,57),(0xd3376a7471875e,35,46),(0x4ce90636b5946ec,35,48),(0x11519384cde345c,35,52),(0x4b83979868870c0,35,54),(0x75669e6e1b15eec,35,55),(0x1db818696c39abc,36,57),(0xa633a16970be,38,56),(0x1e94c2bb9ba4,40,40),(0x1821439a0e5c24,40,43),(0x5279ab8d005e6,40,50),(0xb4b27c6e175be,40,57),(0x139ecbba88b72d0,43,43),(0x4df863cf3a3b2,43,56),(0x19217bf7b859e64,44,47),(0x46c2d2720866fc,44,48),(0xcfadcda3ec63e8,44,58),(0x75d1dde0f9000,45,46),(0x116724a038fee8c,45,53),(0x2306fba4499cbb8,45,58),(0x18622c26001a2b7,46,46),(0x4193ef808dd299c,46,48),(0xf239ed4a019a2d,46,49),(0x17100c20a63acce,46,52),(0x13f39b0a07504bb,46,53),(0xe321e7feec8803,46,56),(0x159d2d6e5aedce4,48,48),(0x1694c2686eacd3e,48,53),(0x162ef45421d1b7e,49,51),(0x2fa6f52d1f0c3a6,50,57),(0x49668c956fc058,50,58),(0x1a095a957b743e0,51,51),(0x1080bdc0308d0b0,51,52),(0x26df6d0aeec05fa,51,53),(0x1bf0b4008e0623a,51,57),(0x681ec66e059eaf0,52,54),(0x207d310150a2560,52,56),(0x4084fcf3713a616,53,53),(0x2d5589fed2c9742,53,54),(0x360ad5fc793b5ba,54,54),(0x2bef159616b554,55,55),(0x1109b2b0763d6c8,56,57),(0x3e894c7b4eb0fa8,56,58)]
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
theorem conclusion : AffineWireTree.Solves t14560 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14560

namespace W113Vega13.C00.N14562
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14562
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14562.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x362cbde37b25e3bc34fa4,0x1001010112100,[.raw 2 0x1f775df 6 0x13a02013802]⟩,⟨2,0xeb54574902750118fdc2a,0x1001010111200,[.raw 2 0x1f7757f 10 0x13a020134012f012d06]⟩,⟨2,0x12c9ff51a8322d205eb6d6,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013202]⟩,⟨2,0x4ee98fe69a388e6577f40,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133013006013202]⟩,⟨2,0x7f879f28b6d5329ca9f9a,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x1746af71da14464b4fd388,0x1001010100120,[.raw 2 0x1f777df 8 0x136020138020404]⟩,⟨2,0x138b288bbf5dcbc000252,0x111021000011,[.raw 2 0x357dff5 8 0x13202013a022404]⟩,⟨2,0x913cf1ca17ca75a85ba6a,0x111201000011,[.raw 2 0x357dff5 12 0x1340132012f06013a022404]⟩,⟨2,0x29044afe2885b088a0ca,0x1000200111101,[.raw 2 0x1fff55d 27 0x1350201af3932344b32192e012804260a203c1f3c1d1e1801c815]⟩,⟨2,0x200e2021135ad6d3e10,0x2000100111101,[.raw 2 0x3fdf55d 23 0x13502053a3c39053423321931232e01260c0e0a0d5a13]⟩,⟨2,0x5e04e9c02b76088a5be3c,0x1001010101020,[.raw 2 0x1f7777f 33 0x13a013901380605360f350a340f2d052c08210a1d021902180215040f020d2819]⟩,⟨2,0xea38946ed337462be54,0x2100100111100,[.raw 2 0x37df55f 10 0x1350133013006012b02]⟩,⟨2,0x1c4d64574d2e8ffa8b6b6,0x110101011021,[.raw 2 0x35ddd7d 8 0x138020404013602]⟩,⟨2,0x8e76cd158efb104b840e4,0x1001010110021,[.raw 2 0x1f775fd 12 0x139012f012d020408013102]⟩,⟨2,0x47d50d87e54936c159ffa,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013a0134012f06]⟩,⟨2,0x3b156b0bf421526fb8cd8,0x100102111100,[.raw 2 0x37df55f 10 0x13a0138012c06012b02]⟩,⟨2,0x2269c1fd39c2c9f29ba74,0x110101010121,[.raw 2 0x35ddddd 33 0x5360f350a340f2d052c08210a1d021902180215040f020d2819013a0139013806]⟩,⟨2,0x18042af1105302ce030c2,0x1002100111001,[.raw 2 0x1fdf57d 10 0x12f02013a0134013206]⟩,⟨2,0x16c659c32836e566d2fa6,0x100101210100,[.raw 2 0x37ddddf 12 0x12c020133012f012b022308]⟩,⟨2,0x57ae7bac589e2adf06156,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1330130012f06012d02]⟩,⟨2,0x24917ac538027e5bf2436,0x110101210101,[.raw 2 0x35ddddd 16 0x12f012d012c020a08013a0139013806]⟩,⟨2,0x5314790eb3a1547820df8,0x2001010100010,[.raw 2 0x3f777f7 19 0x139020a350a2e052d0221021c0218040e0f0f]⟩,⟨2,0x117a5905838a87482dd9e,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013a0138012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14562.length) := [(0x1be6701ca08ec396be22fc,13,46),(0x18a9456adce19b2ac9c58e,13,48),(0x10e7ef633fb6b15d0042ea,13,57),(0x5b26ef5dfdef21dd3500,14,18),(0x913af2d5f035b4e770bdc,14,22),(0x7f305ae56521f1a8c1d5c,14,35),(0x23338a53f287779c433f2,14,40),(0x1c2771c326a3ae8ab7f1bc,14,45),(0x15a31ed3f0a8dcdd84aaf4,14,50),(0x14d52aafd761d99cd8a4d2,14,56),(0x30321452848500820ccb0,15,22),(0x1357e2d961e7e29cec1d7e,15,53),(0xbdee2978d016dc3f548c,16,22),(0x4931ae62a20145edb7a4,16,51),(0x1fdd73b30eb2b08dc2da8a,16,53),(0x1c24086362730d2c776c70,16,58),(0x5b7e19fb4a819769258d0,17,34),(0xfba7e2e0a235f5b6f9cfe,17,48),(0x793ffc9dc7a712312944,18,22),(0x68e5e58abcfc30ec9717c,19,48),(0x835ed3116681d40985e12,19,58),(0x1c24086362730d2c776c70,21,57),(0x2d6d6da32452f9e343bfc,22,25),(0xfb9b306f1c303907973b0,22,26),(0x67d7b2edc778ba4fcc36,22,45),(0xdb28ed3cc4cd7c6ae816e,22,48),(0x22f11e8d22b98b79e0c9a,22,53),(0x1835e78ae96813e7aa066,22,57),(0xa44db120efc059552d668,24,24),(0x11fa6881804844fa2f0000,24,28),(0xa002a5158b6b87cf3d3f0,24,32),(0x12f59198cd44969585932,24,40),(0x37f4e930f6aea7bc13ef2,24,47),(0x1cc2c251f8f3b20e42d826,25,47),(0x177b2e6af2be1e56e1338a,26,46),(0x4d742958d48c99acc8894,26,47),(0x21d685a5f8267610116660,26,48),(0x3e5f9c058a00dfeeece58,26,53),(0x3d850da5e4fd94a6cdfc6,26,57),(0xae4734211c1e0b7f8e92,28,40),(0x7db1c93e586ca9e85b818,29,29),(0x2d5ddaccc5535dd3525b80,29,57),(0xb339891e20369c9cc0174,31,31),(0x292bf2177b20b755b74c4,31,51),(0x2538b3b92888d01d98a08,32,38),(0x2a28b3ce089552b9f1998,32,40),(0x22129a19725be5269487c,32,42),(0x6510b2ab3678db84bc11ea,33,46),(0xae61579125a0601f8316,34,42),(0x11cc85d09e9bae60b211,38,40),(0x36e53bd2f810460f76f10,38,46),(0x83c2ff264bebbce03746f,38,53),(0x15a43bdfa5de2eb7dd001,38,56),(0x10a25165b751dd6d03639a,38,57),(0x3356ef78eb7eb9e6f4513,39,45),(0x92390c8455542765a51d,39,46),(0x23004e2f83d1641a811a9,39,51),(0x47a01101b22e3bc04594e,39,57),(0x2d0673d2371e7b7a58ad8,40,43),(0x7755ff881225b7194779,40,46),(0x479a7d81343ba46a763ae,40,50),(0x17743dc8993104b8a6cf2,40,58),(0x50295b3d1eac4ac27bd9c,41,47),(0x40d1943992df526d86512,41,58),(0x4458990ec8a787f2e41b3,42,45),(0x2fd8c0c83f617e8a92cad,42,52),(0x1a980d6ba7fecaa936baa,42,53),(0x81834f44f35ca701b83d,42,55)]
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
theorem conclusion : AffineWireTree.Solves t14562 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14562

namespace W113Vega13.C00.N14563
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14563
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14563.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x188e0d80a3f154,0x1001010111120,[.raw 2 0x1f7755f 17 0x53905310220041a0218020d0a0d013a02]⟩,⟨2,0x1c37cecf90afa0,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x1a61206da3c1a0,0x110101010021,[.raw 2 0x35dddfd 10 0x13a0204040136020304]⟩,⟨2,0x330c6567efdd8,0x110101011021,[.raw 2 0x35ddd7d 8 0x138020404013602]⟩,⟨2,0x90b50c3364ad4,0x110101011120,[.raw 2 0x35ddd5f 21 0x5390531042102200218020d0a0d0139012f012d06]⟩,⟨2,0x2829629fb86de,0x110101211100,[.raw 2 0x35ddd5f 26 0x12a012901280127012614214620141a01af110139012f012d06]⟩,⟨2,0x1fba08b01d5488,0x1001010101120,[.raw 2 0x1f7775f 10 0x136020304013a020404]⟩,⟨2,0x77061cd9838c22,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x3a36d5497e69f6,0x1001010100120,[.raw 2 0x1f777df 8 0x136020138020404]⟩,⟨2,0xebead43b0cf8a,0x211011000011,[.raw 2 0x3d75ff5 10 0x1320201350133013006]⟩,⟨2,0x330c6567efdd8,0x110101210100,[.raw 2 0x35ddddf 14 0x12c020a040139012f012d020308]⟩,⟨2,0x116b3532e2f8b8,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133013006013202]⟩,⟨2,0x8766fe4d42cea,0x1001010200011,[.raw 2 0x1f77ff5 26 0x139012f012d06012a012901280127012614214620141a01af11]⟩,⟨2,0x21821b936726ac,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1330130012f06012d02]⟩,⟨2,0x13ec887229082e,0x1000100111120,[.raw 2 0x1fdf55f 29 0x69391e3637351e2e2e210c20021a02190c180214021302105a19013202]⟩,⟨2,0x4da2de51a1a6ce,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14563.length) := [(0x988f1c9a0d3e8,3,13),(0x602726f7d4f85a,3,22),(0x257a2ca7535638,3,26),(0x21319eb495d5ee,10,40),(0x395bd0c43b384e,13,46),(0xa247b07804e274,13,50),(0x13e1cbe91eb464,14,24),(0x3d35cfdbd62b30,14,31),(0x5dbc46ba4aebe,14,40),(0x75ac6c8481e0d0,14,45),(0x3fab0687d8fc98,14,46),(0xb8e95e76eae7a6,14,53),(0x162ca409296c124,14,57),(0x52681addfc64,15,46),(0x239d3680952f82,16,46),(0xa31789a53792b0,17,35),(0x19bc77852242f0,17,48),(0x220f3cbf0dd8b0,18,48),(0x74777d7e855a74,19,48),(0xc66cd3c5d9c98,21,46),(0x19e2cc508fb556,22,24),(0x35c9e80e69ace4,22,26),(0x5d51352c8fc432,22,31),(0x10d748fce5b1e5a,22,35),(0x49715eca1615f,22,40),(0x5b37fc20d77a62,22,44),(0x15bec17741e193f,22,45),(0x83ffb1f90ba39f,22,46),(0x566efcdd90193e,22,48),(0xf3c7d862bf01cf,22,53),(0x1ef0c2fdc1818b2,22,57),(0x1788d15f158f4e,23,46),(0x157b0ef227f0c4,24,32),(0x84ee3eeeb91d8,24,38),(0x1034819e01f174,24,40),(0xacc9798133344,24,55),(0x17db5f4d599cb64,24,57),(0x1d7d5a87619f14,25,29),(0x4c1e32676db4d4,26,35),(0x10e85ee95bf0d24,26,46),(0x76649bab57244e,26,47),(0x53536313cabeae,26,48),(0x19d32f7e0f59a2,27,45),(0xb701875e11aa,29,40),(0xa1c6f1d63d244,29,45),(0x23fdbdea6f29e8,29,57),(0x82733e2a4fdeb4,29,58),(0x49bf187f8b9fac,32,32),(0x306841b1d09b,32,40),(0x12082ada481ef,32,42),(0x389bfca38048c2,32,53),(0xc8bbffa85b0dd8,32,55),(0x60d543c7f41109,32,57),(0x2a7a5a075cef99,32,58),(0x65e52276ea1f8,33,34),(0x9fbb3b8b9c1950,33,45),(0x5c0afca434f870,33,46),(0x468a393ebcbcb6,33,51),(0x7013848992f5f4,33,53),(0x1223b0be8b746,40,45),(0x9a9ea8132e69,40,50),(0xcef867a1097add,46,46),(0x37972153d49de,48,48),(0xb81d8764a1f1f,48,57),(0x693c1aa48dde9d,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 78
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
theorem conclusion : AffineWireTree.Solves t14563 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14563

namespace W113Vega13.C00.N14566
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14566
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14566.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2f4dd,0x110101000210,[.raw 2 0x35ddff7 10 0x134020137012f012d06]⟩,⟨2,0x2994a,0x1001010111201,[.raw 2 0x1f7757d 10 0x137012f012d06013402]⟩,⟨2,0x2421b,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,73960,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,95553,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1370134012f06013202]⟩,⟨2,44642,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,57462,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1370134012f06012d02]⟩,⟨2,80528,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404013202]⟩,⟨2,0x1f39e,0x111021000011,[.raw 2 0x357dff5 8 0x132020137022404]⟩,⟨2,7887,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14566.length) := [(3846,0,0),(9074,0,1),(8380,0,2),(7245,0,3),(7317,0,4),(8130,0,5),(8390,0,6),(5757,0,7),(8125,0,8),(7829,0,9),(6593,0,10),(8360,0,11),(6330,0,12),(0x2c55d9,0,34),(43447,0,53),(4685,1,1),(8548,1,2),(7873,1,3),(7805,1,4),(6654,1,5),(7416,1,6),(7717,1,7),(6653,1,8),(6911,1,9),(7817,1,10),(9356,1,11),(8468,1,12),(0x4df31c,1,35),(4625,2,2),(8931,2,3),(7489,2,4),(7790,2,5),(6634,2,6),(8468,2,7),(7800,2,8),(5870,2,9),(8450,2,10),(8137,2,11),(7477,2,12),(4497,3,3),(0x57822,3,4),(8013,3,5),(6587,3,6),(8139,3,7),(8021,3,8),(6623,3,9),(8303,3,10),(7730,3,11),(8150,3,12),(0x1b0043,3,34),(0xa02e1,3,44),(0x18b31d,3,46),(0x145998,3,52),(0xb59a0,3,53),(0x29c18a,3,55),(4400,4,4),(7782,4,5),(7138,4,6),(6881,4,7),(7797,4,8),(8683,4,9),(7085,4,10),(7448,4,11),(8952,4,12),(0x546532,4,47),(4282,5,5),(7118,5,6),(8254,5,7),(8567,5,8),(7529,5,9),(8009,5,10),(7175,5,11),(7999,5,12),(4812,6,6),(8577,6,7),(7103,6,8),(8201,6,9),(8260,6,10),(8431,6,11),(7164,6,12),(0x14a880,6,34),(0x1bd18,6,53),(3925,7,7),(8238,7,8),(7570,7,9),(8055,7,10),(7266,7,11),(6225,7,12),(4285,8,8),(7523,8,9),(7997,8,10),(7161,8,11),(7981,8,12),(5133,9,9),(6987,9,10),(6978,9,11),(9281,9,12),(4208,10,10),(7809,10,11),(6608,10,12),(4469,11,11),(6541,11,12),(4163,12,12),(0x4ea17,12,53),(0xd8834,13,35),(0x66611,22,35),(0x105f44,22,36),(11123,22,48),(58063,22,54),(0x455a1,22,55),(0x2093b,23,34),(8785,24,32),(0x7827f,25,46),(0x39469,25,53),(29000,26,35),(0x6adcd,29,35),(49691,29,47),(47834,31,46),(0x869f7,32,34),(0x248dc,32,35),(0x1565f0,32,36),(0x6d074,32,46),(0x543db,32,48),(0x2d45a,32,51),(0x5b954,32,54),(0x8e818,33,35),(0x543ca,33,46),(84884,33,51),(0xad762,34,43),(0x1e847,34,47),(0x51563c,34,55),(0xaf99d,35,45),(0x14bdb0,35,48),(0x1dbdb6,35,49),(0x10941d,35,51),(0x1514c2,35,52),(0x90f6f,35,53),(0x173d15,36,49),(0x6895d,36,52),(0x188af9,36,53),(63377,40,47),(0x43df9,43,46),(43984,43,47),(0xafacb,43,48),(0x5a354,43,50),(0x2be09,43,53),(0x7ef97,44,47),(0x31021,45,46),(0x17c193,45,47),(0x177c4d,45,53),(0x514cd,45,54),(0x75af9,46,49),(0x5859c,46,51),(0x6648b,46,53),(0x2cf8d,46,55),(0x31570,47,48),(0x13127e,47,55),(0xda8f9,48,53),(0xa6ff3,51,52),(0x214b0,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1240,![32,-9,8,-9,-1,-13,-13,17,-13,-5,2,25,40]),(883,![24,14,8,-5,-19,-4,24,-1,-4,-39,14,34,-40]),(438,![20,40,14,5,21,-26,-21,-21,-26,-1,-16,30,32]),(87169,![4,-1,-2,0,0,0,-1,2,0,-2,2,0,1]),(20,![40,-7,-22,-2,4,-2,-6,24,-2,-15,17,1,6]),(25,![5,-5,-34,-33,5,-16,34,-5,-16,40,-13,2,6]),(477,![24,-28,-13,-3,31,35,-34,-40,35,16,-32,-25,23]),(927,![3,-40,1,-8,-5,14,-2,24,14,10,-1,10,-23]),(870,![34,-8,-14,11,20,-23,-13,40,-23,11,15,-10,23]),(3,![40,11,5,-21,-17,1,0,-5,1,-2,-13,15,-2]),(1287,![3,-3,-40,-12,12,3,12,-18,3,20,-1,2,-1])]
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
theorem conclusion : AffineWireTree.Solves t14566 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14566

namespace W113Vega13.C00.N14568
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14568
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14568.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2edc5,0x1001010111120,[.raw 2 0x1f7755f 19 0x5360535052e0220061a02180a010f0f013702]⟩,⟨2,2208,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x31c81,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x317ce,0x110101010021,[.raw 2 0x35dddfd 10 0x1370204040136020304]⟩,⟨2,45860,0x110101011021,[.raw 2 0x35ddd7d 10 0x1370204020306013602]⟩,⟨2,46188,0x1001010100120,[.raw 2 0x1f777df 10 0x1360201370204020306]⟩,⟨2,56311,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,9530,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,49024,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1a3cb,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,40619,0x1002100111101,[.raw 2 0x1fdf55d 10 0x1380131012f06013502]⟩,⟨2,44246,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1330130012f06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14568.length) := [(5373,0,0),(9645,0,1),(9550,0,2),(9391,0,3),(10549,0,4),(10421,0,5),(10577,0,6),(10618,0,7),(11070,0,8),(10728,0,9),(10642,0,10),(9714,0,11),(10181,0,12),(5272,1,1),(10593,1,2),(10756,1,3),(10322,1,4),(10918,1,5),(10460,1,6),(9765,1,7),(10479,1,8),(10159,1,9),(10123,1,10),(10381,1,11),(9920,1,12),(5509,2,2),(11181,2,3),(10079,2,4),(10756,2,5),(10306,2,6),(10290,2,7),(10108,2,8),(10104,2,9),(10216,2,10),(10570,2,11),(10269,2,12),(5836,3,3),(10264,3,4),(10740,3,5),(10186,3,6),(10623,3,7),(9677,3,8),(10193,3,9),(10245,3,10),(10595,3,11),(10174,3,12),(0x3d1e5d,3,34),(0xaf570e,3,35),(0x2c9bed,3,46),(93007,3,54),(0xe026b,3,56),(5631,4,4),(10226,4,5),(10231,4,6),(10579,4,7),(10352,4,8),(10677,4,9),(10447,4,10),(10267,4,11),(9810,4,12),(37192,4,46),(0x8dedd,4,47),(5134,5,5),(10363,5,6),(10119,5,7),(10075,5,8),(10228,5,9),(10228,5,10),(10719,5,11),(10546,5,12),(5257,6,6),(10103,6,7),(10495,6,8),(10341,6,9),(10308,6,10),(10426,6,11),(10398,6,12),(5806,7,7),(10156,7,8),(10710,7,9),(10812,7,10),(10244,7,11),(10911,7,12),(5304,8,8),(10399,8,9),(10362,8,10),(10431,8,11),(10535,8,12),(5302,9,9),(10514,9,10),(10294,9,11),(10485,9,12),(0x3ec831,9,35),(5310,10,10),(10204,10,11),(10657,10,12),(5210,11,11),(9989,11,12),(5527,12,12),(0x686ae,14,34),(0x6bb24,14,51),(0x8f0bb,18,46),(0x3e05f,22,35),(0x4e6e2,22,36),(10509,22,40),(90636,22,48),(0x40fb0,23,46),(52011,23,53),(0x7db90,24,34),(0x1e5a2,24,35),(4256,24,40),(0xa3a6d,24,47),(0x32707,24,48),(0x31717,24,51),(0x17d4c8,24,53),(28958,24,55),(0x3ac90,25,46),(0x246fb,26,48),(0x279fe,29,46),(0xc6036,29,48),(0x848a1,29,55),(0x77e9f,32,34),(0x1ebcf2,32,36),(1046,32,40),(0x346fe,32,47),(0x581ec,32,48),(0x4a421,32,51),(0x42609,33,46),(15803,34,43),(0x1b4d9,34,47),(0x2bca65,34,49),(0x2060b6,34,56),(0x1e7414,35,48),(0x8a3a3,35,49),(0x2c9dd2,35,53),(0x1be495,35,54),(0x18be27,35,56),(14977,36,46),(0x3c3711,36,47),(0x1024ca,36,53),(0x193f36,36,56),(23577,40,47),(4916,40,52),(26730,40,53),(62801,40,56),(0x5e7fd,43,48),(0x54cff,43,51),(0xc5fbd,43,53),(0x83117,43,55),(0x65777,44,46),(35244,44,47),(0xbbe79,45,54),(44499,46,46),(0x6d5a6,46,51),(0xe1da9,46,53),(0x45262,47,47),(0x12efc9,47,53),(0xf7b2c,47,56),(0xca578,48,54),(0x7e350,48,56),(0xde50a,51,52),(0x384965,53,55),(0x2d12c,53,56),(0x11b5ea,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(178,![5,19,-3,4,40,-11,-11,-7,-12,2,-1,5,-20]),(167,![31,-24,-16,-29,18,-25,-9,40,7,13,14,0,19]),(2817,![7,-6,-4,12,31,-1,2,1,1,9,-8,8,-40]),(645,![40,24,8,3,16,-31,-9,0,-20,-3,-1,27,20]),(452,![15,-27,-16,11,11,-4,-6,40,-9,16,25,-24,15]),(526,![29,-5,-26,-40,3,-5,10,-18,22,5,1,-13,-3])]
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
theorem conclusion : AffineWireTree.Solves t14568 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14568

namespace W113Vega13.C00.N14571
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14571
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14571.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3bf9d,0x110101010021,[.raw 2 0x35dddfd 10 0x1370204040136020304]⟩,⟨2,0x361c7,0x1001010111120,[.raw 2 0x1f7755f 17 0x53805360220041a0218020d0a0d013702]⟩,⟨2,44189,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x27f6b,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x19197,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,2641,0x1002100111101,[.raw 2 0x1fdf55d 8 0x12f020204013502]⟩,⟨2,51513,0x112011000010,[.raw 2 0x35f5ff7 8 0x13502012f020204]⟩,⟨2,44277,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,66311,0x210011000111,[.raw 2 0x3df5fd5 10 0x12d0201330130012f06]⟩,⟨2,45663,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,11607,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1330130012f06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14571.length) := [(4908,0,0),(10649,0,1),(11331,0,2),(11158,0,3),(10734,0,4),(10039,0,5),(10924,0,6),(10939,0,7),(10980,0,8),(10540,0,9),(10688,0,10),(11369,0,11),(10854,0,12),(0xcc883,0,35),(0x15d7b4,0,46),(4762,1,1),(10830,1,2),(11189,1,3),(11119,1,4),(11161,1,5),(9843,1,6),(11762,1,7),(11286,1,8),(11631,1,9),(10423,1,10),(9830,1,11),(11101,1,12),(4778,2,2),(9335,2,3),(10569,2,4),(10314,2,5),(11166,2,6),(10742,2,7),(11202,2,8),(10865,2,9),(11309,2,10),(10682,2,11),(10365,2,12),(0x7f90fd,2,34),(0x769e6,2,35),(0xf2f64,2,51),(0x31902,2,56),(4167,3,3),(9614,3,4),(9587,3,5),(11692,3,6),(10839,3,7),(11352,3,8),(10606,3,9),(11926,3,10),(11335,3,11),(10846,3,12),(0x21d0a4,3,34),(0x62a740,3,35),(0x126c99,3,45),(0xe54c4,3,46),(4579,4,4),(10401,4,5),(11094,4,6),(10981,4,7),(10501,4,8),(10545,4,9),(11436,4,10),(11235,4,11),(11842,4,12),(4492,5,5),(11795,5,6),(10728,5,7),(11453,5,8),(10294,5,9),(11443,5,10),(12000,5,11),(10443,5,12),(4827,6,6),(11356,6,7),(10624,6,8),(11429,6,9),(10165,6,10),(9670,6,11),(11231,6,12),(4755,7,7),(10174,7,8),(9927,7,9),(10675,7,10),(11228,7,11),(9875,7,12),(4876,8,8),(10370,8,9),(10441,8,10),(10701,8,11),(10945,8,12),(5000,9,9),(10886,9,10),(11520,9,11),(10360,9,12),(0x10ebdf,9,34),(5050,10,10),(10235,10,11),(10570,10,12),(4682,11,11),(10927,11,12),(4654,12,12),(0x14e437,12,53),(0x8a8f9,14,35),(0xa7e4c,14,36),(36692,14,53),(0x20a6e,15,47),(0x22c8e,22,35),(0x40fd3,22,36),(82229,22,45),(52772,22,48),(0x187e4,22,54),(25157,24,34),(0x145976,24,35),(0x218ed,24,46),(0x24209,24,47),(36340,24,48),(79962,24,53),(0x682b6,26,35),(0x3f926,26,45),(0x59d73,26,46),(0x5d9dd,26,48),(7696,29,40),(0x94d94,29,48),(0x33f91,29,55),(0x39e7a,31,46),(0x3106d,32,34),(0x1925c8,32,36),(0xa7239,32,48),(0x3b1a6,32,51),(0x373f6,32,56),(0x1ada3,33,51),(0x47347,34,43),(0x23886,34,53),(0x54121,34,57),(0x15d094,35,35),(0xfa5de,35,48),(0x1c2e0c,36,47),(0xdc390,36,53),(0x8729f,36,58),(21686,40,53),(43689,40,58),(0x4e219,43,53),(0x7dea6,44,46),(0xa070f,44,47),(0x14ca42,46,47),(18246,46,50),(17172,46,54),(0xb75da,46,57),(0xcba86,47,48),(0x6fc79,47,51),(0x111f24,47,57),(63199,48,48),(56647,48,53),(0x414ea,48,56),(0x3b4d9,48,57),(0x8a041,48,58),(0x3806e,51,58),(88334,52,56),(0x8ea6b,53,54),(0x8334d,53,55),(0x40cc7,55,58),(0xf25e0,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(257,![8,29,1,14,40,-14,-12,-13,-17,1,-9,14,-16]),(783,![40,-14,-13,-12,9,-9,-3,12,2,9,7,9,7]),(17602,![1,1,-1,0,-1,1,1,1,-4,0,2,-1,1]),(4220,![10,-24,13,35,16,40,-33,12,-9,19,-21,-35,10]),(764,![8,-24,-23,-40,-26,-7,-9,36,23,24,19,-13,29]),(1809,![23,-5,-32,-16,33,1,4,-11,18,7,0,-17,-40]),(12352,![4,3,-2,-3,-3,3,1,-3,-4,-1,1,-1,1]),(199,![40,34,-18,-28,-34,30,8,-29,-35,-14,11,-6,10])]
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
theorem conclusion : AffineWireTree.Solves t14571 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14571

namespace W113Vega13.C00.N14572
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14572
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14572.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1f5a56e48f3e9b9be6,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x2a6bdf56ae9fb87d82,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x996ee7315be2b3c40,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x312b443a5a77c562c6,0x1011012000011,[.raw 2 0x1d77ff5 17 0x12b02053a05300420021f021a02180a0d]⟩,⟨2,0xff595b135394a73a0,0x110101010021,[.raw 2 0x35dddfd 10 0x1370204040136020304]⟩,⟨2,0xea9150b474a2cf81c,0x1001010100120,[.raw 2 0x1f777df 12 0x136020138012f012d020408]⟩,⟨2,0x150900991685598af0,0x1001010111120,[.raw 2 0x1f7755f 17 0x53805360220041a0218020d0a0d013702]⟩,⟨2,0x4e3add99dc9484f8c,0x100102111100,[.raw 2 0x37df55f 17 0x53a05300420021f021a02180a0d012b02]⟩,⟨2,0x15404d470e6255f0,0x110101011020,[.raw 2 0x35ddd7f 12 0x1380204040136012f012d06]⟩,⟨2,0x6751b372c5c3697a4,0x1001102111000,[.raw 2 0x1f5f57f 21 0x53a05380530052f0a2b0420021a04180a11012d02]⟩,⟨2,0x6336545aff26ebb4a,0x112011000010,[.raw 2 0x35f5ff7 8 0x13502012f020204]⟩,⟨2,0x7ff0e6c807ac2afb6,0x100101210100,[.raw 2 0x37ddddf 12 0x12c020133012f012b022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14572.length) := [(0x6ff1d4ee1389548050,3,26),(0x62d56f88805f4cbfac,4,29),(0x2b90937bd08439171c,9,15),(0x29e37ccf31accaad50,10,25),(0xc2d95f58c6fb02370,10,40),(0x8559c8a43631f144c,13,13),(0x18cff98a482db5e64,13,40),(0x3eae85adf5fefe4c4,13,43),(0x31f28809485d4f4c04,13,46),(0x7e21c1a58929d7a5a,13,53),(0x17e192ad85aed1a750,14,15),(0x18c7a6418b3cd8e69c,14,24),(0xc3cba7d280d2df568,14,25),(0x5f9dececa979e2f348,14,35),(0x29b1a8e75df011de6,14,40),(0x48389e89b2fa4564,14,43),(0x37067e400cc1f6234e,14,45),(0x17d6f57635b322898e,14,46),(0x56fa6810f20add3b2,14,53),(0x113d4f85839c1bb258,14,54),(0xd1a5056b21ac2f8c34,14,58),(0x28744d9e1e79f68a68,15,22),(0x944e00272d4e59864,15,24),(0xa9b0eb5636464eb9c,15,53),(0x3eae85adf5fefe4c4,16,48),(0xe8d47e8254bd94090,17,35),(0xd0e4ae46189b6de4e,19,48),(0x293400d347ca1d694,21,53),(0x1f2a0dc0bb1aecacc4,22,24),(0x1e82715054caa13f70,22,25),(0x22a630c08868d52168,22,26),(0x1139840686ade97fd8,22,31),(0x2114d86cde9b3821c,22,35),(0xd081fd6ae8e0304182,22,45),(0x394248453ec8301e7e,22,46),(0x6ad3df94ee886f7596,22,54),(0x16b14f4fbf59c7040,22,56),(0x1fb9e8bf41564ddfa,23,46),(0x2ac2899684b1ec020,24,24),(0xf2dfb46592ed80260,24,34),(0x4b06d3f938601b886,24,38),(0x51d0a3a375e70fd34,24,40),(0x4da48764cb6d9c2554,24,48),(0x1bcc3c61701f504406,24,58),(0x3aa3764422a8c11f8e,25,47),(0x21bb00c0f689cf855a,25,53),(0x4120eb6f05c3e0ff44,26,46),(0x871382d58cf5fbb6,26,47),(0x802e94bc579e074b8a,26,48),(0x2db3ed19b3473d303c,26,58),(0x3de939dd695160d94,28,34),(0x95da804e2c6d4e6aa0,28,35),(0x924e0703f3469e780,29,29),(0x3b83a5c505f9093e44,29,35),(0xe754fd9328abcc0,29,40),(0x2524471e58c6c9c0fc,29,45),(0x5df1733b4d3a5430b4,29,58),(0x1138e765523c352cc4,31,46),(0x2cc21c3a8573a741c4,32,32),(0x29fc264943427e5bb0,32,34),(0x3232299d8ef18a4fc,32,55),(0x8df19efbce20026454,32,58),(0x7039194d0d3f4dd58,33,33),(0x3d865b52975753fc54,33,34),(0xa2cb12c980038dc41c,33,35),(0x492ee7c65de447f528,33,46),(0x24c597e2deaed9a5ca,33,58),(0x4de325143c227242,35,39),(0x5c897e5ac7e5eabcf,38,53),(0x1f66e83ac0d21da5b,39,48),(0x3ca938760bf3ac4e3,40,47),(0x3437639cd38f88ee,41,48),(0x3928d56f5c8aa5649,41,53),(0x17d1e262b218adc309,46,46),(0x4350791152263868a0,48,48),(0x41f7a13d7646728d44,48,54),(0x19163c661d1c5f36f5,53,54)]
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
theorem conclusion : AffineWireTree.Solves t14572 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14572

namespace W113Vega13.C00.N14573
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14573
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14573.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x72b71cd100b2766978,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0xa4a6c8b38e7949be,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x3ef4070679cafabcdc,0x110101000021,[.raw 2 0x35ddffd 17 0x13702053805360220041a0218020d0a0d]⟩,⟨2,0x8d6de88dcf0bd9278,0x110101010021,[.raw 2 0x35dddfd 10 0x1370204040136020304]⟩,⟨2,0x163256afd1a27930f2,0x110101001021,[.raw 2 0x35ddf7d 10 0x1380200040136020404]⟩,⟨2,0x26c1d1e27d86b288b0,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x1f4f5b88e15af06ba6,0x1001010100120,[.raw 2 0x1f777df 10 0x1360201380204020006]⟩,⟨2,0x673166d8dd0d1b16c,0x1001010101120,[.raw 2 0x1f7775f 10 0x1360203040137020404]⟩,⟨2,0x1da9f18415ffcc219c,0x120100111100,[.raw 2 0x37df55f 8 0x139020404012b02]⟩,⟨2,0x23c57f748f5aff06d8,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020139020404]⟩,⟨2,0x1f3596a83dc831404a,0x210011000111,[.raw 2 0x3df5fd5 10 0x12d0201330130012f06]⟩,⟨2,0x78f1a1f2c387b9e5c,0x1002100111101,[.raw 2 0x1fdf55d 8 0x12f020204013502]⟩,⟨2,0x10b3489be30d5da122,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013902]⟩,⟨2,0x9cfdb1073fa40f078,0x100101210100,[.raw 2 0x37ddddf 10 0x12c02012b0222020306]⟩,⟨2,0x1660d401ff254d1a4,0x112011000010,[.raw 2 0x35f5ff7 8 0x13502012f020204]⟩,⟨2,0x92e331dd495276112,0x110011000121,[.raw 2 0x35f5fdd 12 0x12d0201380136012f020408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14573.length) := [(0x18e0ef29a2c245e94,0,40),(0x1cb4a625b98cd53968,11,14),(0x1cc9209089898bc348,13,13),(0x15324971898ca5240,13,14),(0x4fea55b8a475cb7fc,13,26),(0x2f920fdb9bf4b1e274,13,33),(0x3343c64bcf6c12ee8,13,40),(0x15abc3bf48f2007a6a,13,50),(0x39a9647f7b44734264,14,26),(0x2ca45ce8d1c06d8a78,14,46),(0x5990dbe730ccc8deda,14,51),(0xff4805bc72de4d174,15,24),(0x11693a3b9997c5ad2,15,45),(0x5aec3126dc3eec0306,15,57),(0x1bf87af1cc9da2a0fe,16,43),(0x1ae1e74e130426462c,16,45),(0x201305c40ffbe620,17,48),(0x21fd254ae2b8794760,18,43),(0x26e16661cac8ec957e,18,46),(0x750a77e1a6100dc5d4,19,48),(0x221e1e4a43844bb23c,20,48),(0x1aae4987c7d1a4078,22,26),(0x3d5fa8382c2284b36,22,45),(0x2d0c97893bf622bce4,22,56),(0xa635f8ff9386fe6a2,23,48),(0x292ae6d7be6430b378,23,53),(0xf8a5298cbfa28695a,23,57),(0x35321b471208f0c380,24,24),(0x25cc4f9e938a9fc2cc,24,32),(0x28508a685114b8f84,24,38),(0x3ba14afe9d5cd048e,24,40),(0x73288fea8d0cfbcbc4,24,46),(0x71d3de58702d9db95c,24,53),(0xeb186224125c78b74,25,28),(0x296ff8ddcf4a7d59cc,25,29),(0x92971999a28e19e5c,25,32),(0x4858ffcca88e8bcf00,25,43),(0x11e98dc544eba8f542,25,53),(0x2441f85d7cf2d8a204,25,57),(0x2cf39edd907f8b46b8,26,26),(0x225534692ac8e286390,26,35),(0xcc2c01f6c2d5f34c72,26,45),(0x11580b81ae28e8af89c,26,46),(0x26da1f487cf44c74c4,26,57),(0x4ff63a170da5b8a3f4,28,35),(0x2702c79c8a0d51584,29,40),(0xae8eb6ffe2b49f480,29,48),(0x27b7614592c3c4f118,29,56),(0x500e2f444295063e6c,30,57),(0x5c87051384aeead5ba,31,57),(0x5738debf8a47d07992,32,44),(0xcd3d3a138b27444408,33,35),(0x49ddb868ca395a004,33,40),(0x441ba893fb7cf81ede,33,46),(0x32d9be5cfdb9a16eca,33,48),(0x18af0b4c23f30642a40,33,55),(0xb7403ae58705f1604a,33,56),(0x370a16059ab77ebea,33,57),(0x8d97bc1168c363eec,38,46),(0x1d2742d671d52c83b,38,53),(0x127e543f31ef67d2a3,38,57),(0xcad5d9a35ee76a1a8,39,43),(0x5a647cb70cf356368,39,48),(0x7351871049b59adc,39,53),(0x88ecda75b13ffac24,40,43),(0x1e6ed94a22ab89f6b,40,46),(0x335de465c3e468645,40,47),(0xa020aec265dc473f,41,43),(0x5b159e4b54b0be0be,41,45),(0x2a171b6129ba1a85f,41,53),(0x10b66b10c2d33c16d9,41,57),(0xcf0dac80286c23926,42,43),(0x68fde8a6b1a9724e2,42,45),(0x542a5ea4f5e22d5e1,42,48)]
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
theorem conclusion : AffineWireTree.Solves t14573 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14573

namespace W113Vega13.C00.N14575
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14575
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14575.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x8d15e,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x28373,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,56257,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1330130012f06012d02]⟩,⟨2,92297,0x120100111100,[.raw 2 0x37df55f 8 0x137020b04012b02]⟩,⟨2,85337,0x121011000011,[.raw 2 0x3775ff5 8 0x132020137020c04]⟩,⟨2,23500,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020137020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14575.length) := [(4022,0,0),(7334,0,1),(7998,0,2),(8625,0,3),(8473,0,4),(8828,0,5),(8435,0,6),(9220,0,7),(9557,0,8),(8760,0,9),(8171,0,10),(7640,0,11),(8465,0,12),(4156,1,1),(7816,1,2),(8891,1,3),(7621,1,4),(9310,1,5),(10477,1,6),(9968,1,7),(7737,1,8),(7084,1,9),(8635,1,10),(7938,1,11),(7739,1,12),(0xd55d1,1,48),(0xffc35,1,52),(4103,2,2),(8983,2,3),(8388,2,4),(9088,2,5),(8860,2,6),(9060,2,7),(8864,2,8),(8124,2,9),(8177,2,10),(7823,2,11),(8325,2,12),(0x1c5c3,2,34),(0x5e22cd,2,51),(4530,3,3),(8749,3,4),(8917,3,5),(8513,3,6),(7917,3,7),(8027,3,8),(7879,3,9),(8222,3,10),(8552,3,11),(8728,3,12),(0x1326b5,3,34),(0x251f2b,3,48),(4293,4,4),(8824,4,5),(7920,4,6),(8580,4,7),(9489,4,8),(9280,4,9),(8028,4,10),(8072,4,11),(8127,4,12),(4286,5,5),(8460,5,6),(7771,5,7),(7564,5,8),(7873,5,9),(8586,5,10),(8950,5,11),(8800,5,12),(5001,6,6),(7781,6,7),(6663,6,8),(6881,6,9),(9015,6,10),(9194,6,11),(8822,6,12),(0x1d0c23,6,51),(3370,7,7),(8220,7,8),(9306,7,9),(8871,7,10),(9381,7,11),(8649,7,12),(4796,8,8),(9500,8,9),(8264,8,10),(8690,8,11),(9917,8,12),(5222,9,9),(8751,9,10),(8415,9,11),(7913,9,12),(4368,10,10),(8605,10,11),(7614,10,12),(3912,11,11),(7706,11,12),(0x69170,11,55),(4708,12,12),(0x4b5b3,14,47),(0x67d62,16,48),(0x3a19c,17,54),(0x75feb,18,48),(0x1e669,21,54),(8401,22,24),(28884,22,26),(0x76edc,22,36),(89876,23,54),(0x1fcc39,24,34),(0x88f71,24,35),(0xaa9f7,24,47),(56475,24,54),(0x48103,25,48),(0x9f574,25,52),(0x363d8,25,53),(0x64bd3,25,54),(13909,25,55),(0x49de9,26,34),(0xed42e,26,35),(0x4c492,26,48),(0x38f06,26,51),(94373,26,52),(0x6d0cc,26,54),(0xf06ff,29,35),(0x1b963,29,46),(0x43c0d,29,52),(53921,30,54),(0x5d660,31,54),(0x19c9d,32,54),(0x3c3fe,33,51),(0x273b8,33,54),(0x1f196,34,44),(0x7fed7a,34,45),(0x8c540,34,46),(0x3c680d,34,49),(24784,34,55),(0x24bdcd,35,36),(0x18af7,35,48),(0x3b4cde,35,55),(0xe93e4,36,46),(0xcd249,36,48),(24026,36,53),(0x105c90,36,54),(0x38ad05,36,55),(7291,38,47),(0x239ad,40,47),(0x61c3e,43,53),(0x3e4ad,44,51),(0x2958d,44,54),(0x126a0f,45,46),(0x1fe029,45,47),(0x21f9a,45,51),(0x11137d,45,53),(42956,46,48),(0xb6607,46,51),(0x1926d7,46,53),(0x8e370,46,54),(0x5ab73,47,48),(0x47e43,47,52),(0x2ac10a,47,55),(0x35907,48,48),(0x1b546e,48,55),(0x10aada,49,51),(0x12f44d,51,55),(0x2d5db,52,53),(0x336bf,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(9672,![3,-3,4,-2,2,-3,-3,1,-1,2,1,4,3]),(0x25620,![1,-3,0,0,0,0,0,4,0,0,-1,0,0]),(1467,![7,-29,-3,-1,4,-1,-1,40,0,-2,-6,5,2]),(103,![21,16,18,-25,40,-30,-34,-8,-29,-4,21,20,22]),(953,![13,28,19,-1,-12,12,0,-40,1,10,-17,18,-26]),(11824,![0,3,0,0,-2,-1,3,-1,-1,-4,0,0,3]),(820,![0,26,1,-2,-19,-5,35,-7,-12,-40,0,3,31]),(1151,![15,-17,19,28,16,15,-22,-21,28,-15,-32,-14,40]),(443,![33,39,25,-5,8,-24,-17,-40,-21,0,6,34,36]),(520,![16,-31,-8,-24,12,-28,-34,14,40,32,-1,-3,26])]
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
theorem conclusion : AffineWireTree.Solves t14575 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14575

namespace W113Vega13.C00.N14577
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14577
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14577.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1bab56a15cb0a9c6,0x110201011001,[.raw 2 0x35fdd7d 19 0x13602053805370a340a220219061802160a0f]⟩,⟨2,0x46788186a7160346,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x40cdb6a5ac05ea8,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x23a129c356a11884,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x10a2b659e64d3218,0x1001010111120,[.raw 2 0x1f7755f 19 0x5350534052e0a23061a04180a010f0f013802]⟩,⟨2,0x1023b8e96ebb8282,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x7afe96489c1ee16,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x51ba77b0ffe14f4,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1330130012f06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14577.length) := [(0x4d90ff7bf650f5f0,3,13),(0x55ab1c3c2176558c,3,29),(0x130f5f359d50d3cee,10,55),(0x36d839c65e51041a,13,55),(0x725ba878cec8e55c,13,56),(0x58d7a822872dc08,14,36),(0x2c04653b1b3e8208,14,55),(0x16d76764727c2190,15,22),(0x25ee37cd914f061e,15,53),(0x1e3b367b914d9abc,15,54),(0x17c74f293969b956,16,46),(0x8ba28c7a434584e,19,48),(0xba2d04bacb08fe4,19,54),(0x2f6ba2fc4e6f670,20,48),(0x28ca69af3b00469a,20,53),(0x9b117576d2483bc,21,35),(0x26f9978eae30a08,22,24),(0x39bb2fe47de3040,22,25),(0x9be402b4f40be498,22,35),(0x111e4c2e7041f7e30,22,36),(0x656e129c0cc088be,22,45),(0x2e986d6543810d9e,22,51),(0x5fb754361dcd378c,23,34),(0x1ab3c130c112bc,23,48),(0x22d396375c19fe22,23,52),(0xa13394df60e0e5e,24,38),(0x38f2a290bed3e8c,24,40),(0x1a6774c3fb1cf830,24,43),(0x2c2137d361afb7b6,24,46),(0xbaa6df276c2eea8,24,48),(0x42894a5f56050868,24,53),(0x565a762b6799fc0,24,56),(0x290f4dc913484808,25,53),(0x128a861581c7ad30,26,26),(0x2c4bfea1fde5c84,26,33),(0x575bc7ae25544540,26,35),(0x4c105499be99652a,26,46),(0x6b98e724c530d8c6,26,48),(0x236927c09eb0ddae,26,51),(0x449709ead14d89a,26,53),(0x7dafed0071ef6bb8,28,35),(0xaadbbeba346f0a2,28,48),(0x3e2437d9e9344bf0,29,35),(0xd9071df2eb1d4c,29,53),(0x88059512946d8e8,29,54),(0x3b7d433b92b93984,29,56),(0x11b3d144afa4125a,30,48),(0x2522aeae91108c00,30,52),(0xf99946d526f055c,31,52),(0x33219c40ba028f3c,32,56),(0xe9c57144fc26bcec,33,35),(0x86cd41396693712,33,48),(0x280e9b5eca04ea8e,33,54),(0x5244a98070fb5f3c,33,56),(0x6112ed8f39c8918,34,39),(0x4e5fa0079713bd06,34,43),(0x539ac471da22c50,34,49),(0x401ae29eab94dc3e,34,53),(0xbc2a91922002be0,35,38),(0x3819ed56bfb914,35,41),(0x538fd31ec5da4644,36,43),(0x9251004db36236,38,48),(0x35646eea7fc94ce,39,48),(0x21f59f317c5c553,40,43),(0x7991440cb9369dd,40,45),(0x62dd15297e5e7f7,40,54),(0x4b42530c4f104cd,41,48),(0x39abdaa553fc5e,41,54),(0x1a920cf4757f350,42,48),(0x46f2a529f5aaa7,42,54),(0x8a1265313c4529cc,43,43),(0xa9259d1f93f6e4b9,44,52),(0x52c9762df33c853a,44,54),(0x26d4e8d797c8c34d,45,45),(0x1bc65a6a35abf5af,45,54),(0x18e61463f06062c6,45,55),(0x78f9577b3a190da0,45,56),(0x200d7d8f885927fd,46,46),(0x6905e02e4401d21,46,51),(0x641e6f13d6f4944,46,55),(0x5506de033697b909,49,51),(0x1b4692c7a872ed2c,49,52),(0x14c2941634853a26,51,51),(0x135364074184eb9,53,53)]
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
theorem conclusion : AffineWireTree.Solves t14577 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14577

namespace W113Vega13.C00.N14578
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14578
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14578.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x8a67a7e57bb0e35bd0,0x110201000111,[.raw 2 0x35fdfd5 16 0x134012f012d0601380135012f022408]⟩,⟨2,0x1163fa9b9152b5a5b4,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x2aefdd1f6819f6d324,0x110101000210,[.raw 2 0x35ddff7 10 0x134020138012f012d06]⟩,⟨2,0xd02906ac9e8e68c6ec,0x210101000110,[.raw 2 0x3dddfd7 12 0x13402013801370136022208]⟩,⟨2,0x5e61c213ddccd7fccc,0x1001010111200,[.raw 2 0x1f7757f 10 0x138020134012f012d06]⟩,⟨2,0x248a2b330022cdefc,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,0x776426ef2b37b6bbd8,0x210101011001,[.raw 2 0x3dddd7d 12 0x13602013801370134022208]⟩,⟨2,0x543dd79319cfd3ff74,0x120101011001,[.raw 2 0x37ddd7d 12 0x1360201380134012b022208]⟩,⟨2,0x4846b1aba50c57c448,0x1021010100110,[.raw 2 0x1f777d7 12 0x1380134012b022208013602]⟩,⟨2,0x68d61cd1187f5dede4,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x15cb42f925afceb550,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013202]⟩,⟨2,0x76c4f5c58a739cf24,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380134012f06013202]⟩,⟨2,0x4b13f6f5cd8e80a384,0x111021000011,[.raw 2 0x357dff5 8 0x132020138022404]⟩,⟨2,0xe57c642b5e2e5c4c,0x111201000011,[.raw 2 0x357dff5 12 0x1340132012f060138022404]⟩,⟨2,0x39b1a9837b749b4d84,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x58f362f785b7dc3114,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013801360134022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14578.length) := [(0x334b35128015cc2e18,3,13),(0x6d67735a62d320ce88,3,29),(0x11fe8b842bc7e499758,13,55),(0x27a412add243077df48,14,34),(0x2d54bbe2edda44f1c48,14,36),(0x1e0f00b84781bb8a9c,14,51),(0x21dee402485828db0c4,14,55),(0x2bf13c8ad7c99d6f90,15,35),(0x107af7a6f3bcca24424,15,47),(0x2bd218fc217ffafca4,16,56),(0x19d25975dfffda2f178,17,34),(0x62f6a749586aef5c4c,20,48),(0x2e2240d8029b0900950,21,34),(0x1766f85acc5c28305f8,22,34),(0xa875887c4bd0ebed00,22,36),(0xbfa0079683a8620460,22,45),(0x7216d353ff10dda7d8,22,46),(0x5be1d228811dc4e68c,22,51),(0x10e1b5f76bc6d58a85c,22,55),(0x15104686274147061fc,23,52),(0x1fc547ca6e3c077021c,23,53),(0xbbe93269e7e1901590,24,24),(0x11f8a2039d036f8668,24,40),(0xdf028f30a8f07265c4,24,43),(0xf086564aee181023f8,24,47),(0x56114bbe2dfb8d398,24,52),(0x6ffeabdc220fde5fa8,24,53),(0xec2b3aeef3cbe2c038,25,47),(0x1288b3d7030d81313dc,25,48),(0x25d31b4076c47e88ce4,25,54),(0xa5e09ec891209a5ac0,26,26),(0x68dfe412395251e454,26,34),(0x2c09c0892bddbb83e48,26,35),(0xe1c833a76d6790c3b0,26,46),(0xb0182f7e219e65dcc8,26,48),(0xb92d0e0a4e261e4650,26,52),(0x75934558f7cac54928,28,36),(0x56bb5516225edbb41c,28,48),(0x19fee441c5e227e1a60,29,35),(0x1eecb62bcc58e67f208,29,55),(0x78d676c637d96e3a118,31,34),(0xc3758288b184166d84,31,52),(0x220e14823dca6436050,32,34),(0x56788df45204f8d8b8,32,48),(0xbe3a3168ab75152580,32,53),(0x3f1f9f6895cfcd705c,33,33),(0xfbab5b9c7ad0c27d20,33,35),(0x3952c412ccc7d09d7c,33,46),(0xf966bb896deb6d0e6c,33,48),(0x1c9c13eb985051b8c80,33,51),(0x18604930a33d856b32,34,38),(0x571798e22089f96b3ea,34,56),(0x2efc2d72310acba9c0,35,41),(0x135806b85e36335264,36,38),(0x32a622b11a37dd8410,36,40),(0x14e94ecf4a68a5032e,39,48),(0x1290f347a49a485b44,39,52),(0x665a9753b5869389a,39,53),(0x3ddb8b748ca26f11,40,40),(0x54c697d511acad2be,40,43),(0xd38b229c35e701e56,42,43),(0x39aad10e0341cb40ba4,43,43),(0xff136886c65e17a1ac,44,47),(0xc90b570f2dcb99267a,44,54),(0x2588f06f213692a853c,45,51),(0x20018ed40e67bdbb78,46,48),(0x846211685a90c2c0ae,46,49),(0x316bd3f5975a7a25ddc,46,51),(0x101f4e1bc8131df2ada,46,55),(0x5793453f4f7a644180a,47,56),(0x116602e5e835276a9e2,49,53),(0x5f96fd3c7887ea3a47e,51,56),(0x9e2ca99353d6ba1d28,53,53),(0x251b265cc67b31fafe2,53,56),(0x47ba4c5148b0438949b,54,54),(0x37ad3a8fa0200a3cf36,55,56)]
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
theorem conclusion : AffineWireTree.Solves t14578 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14578

namespace W113Vega13.C00.N14583
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14583
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14583.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2692d,0x1001020111001,[.raw 2 0x1f7f57d 10 0x134020133012c012b06]⟩,⟨2,0x4bd20,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x23012,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,65394,0x1001120111000,[.raw 2 0x1f5f57f 23 0xf3605340a3205310530052f021d061802141913012d02]⟩,⟨2,26813,0x110210001110,[.raw 2 0x35f7f57 10 0x13302012f012c012b06]⟩,⟨2,5878,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,64384,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136020204013202]⟩,⟨2,0x2e5f1,0x2011010000111,[.raw 2 0x3d77fd5 14 0x13802013601310130012f012d0a]⟩,⟨2,35658,0x101101210001,[.raw 2 0x375ddfd 16 0x132012f012c06013801360131022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14583.length) := [(9090,0,0),(18393,0,1),(18577,0,2),(17538,0,3),(19064,0,4),(18631,0,5),(18866,0,6),(17909,0,7),(19318,0,8),(18817,0,9),(19045,0,10),(17050,0,11),(18101,0,12),(0x1873df,0,51),(8504,1,1),(18584,1,2),(17985,1,3),(17307,1,4),(18674,1,5),(19163,1,6),(19186,1,7),(19631,1,8),(19366,1,9),(18600,1,10),(18267,1,11),(18238,1,12),(9255,2,2),(18831,2,3),(18543,2,4),(18513,2,5),(18414,2,6),(18646,2,7),(18284,2,8),(18425,2,9),(18418,2,10),(18855,2,11),(18596,2,12),(9353,3,3),(18264,3,4),(19028,3,5),(18337,3,6),(18945,3,7),(17933,3,8),(18906,3,9),(19383,3,10),(18398,3,11),(17773,3,12),(8481,4,4),(18350,4,5),(19135,4,6),(19333,4,7),(19649,4,8),(19118,4,9),(17979,4,10),(18988,4,11),(18829,4,12),(9269,5,5),(18314,5,6),(18842,5,7),(18002,5,8),(18401,5,9),(18389,5,10),(19200,5,11),(18684,5,12),(9259,6,6),(18014,6,7),(18688,6,8),(18231,6,9),(18349,6,10),(18258,6,11),(18782,6,12),(9139,7,7),(17417,7,8),(18223,7,9),(19092,7,10),(18491,7,11),(18180,7,12),(9579,8,8),(18027,8,9),(18069,8,10),(17836,8,11),(19057,8,12),(0x1962ea,8,48),(9031,9,9),(18293,9,10),(18824,9,11),(18861,9,12),(0x539b3,9,55),(8917,10,10),(19915,10,11),(19104,10,12),(8793,11,11),(17377,11,12),(9012,12,12),(0xcf717,12,48),(9321,15,48),(0x2b447,17,48),(63194,17,56),(0x63c01,18,54),(0x277d8,19,48),(51090,19,56),(16978,20,48),(0x2217c,20,55),(0x37fbc,21,48),(0x1da31,22,48),(0x154bfd,22,54),(0x11536a,22,56),(0x1a305f,24,34),(0x8bafd,24,36),(0x2ce2b,24,50),(0x312b3,24,54),(0x30e1f,24,55),(0x34097,26,35),(0x2a6e3,26,36),(51071,26,46),(0x87eb4,26,47),(0xd0435,26,48),(0x40ce6,27,56),(18000,28,56),(0xd0f36,29,34),(0x135c0e,29,35),(49968,29,43),(0xdf3c5,29,47),(0x125216,29,49),(19382,29,55),(10014,29,56),(0x55a56,32,48),(56301,32,51),(0x280f0,32,54),(0x27042,32,55),(0x30142,32,56),(0x2bfcb,33,35),(0x4d1df,33,46),(71946,33,48),(59560,33,49),(0xcee08,33,56),(0x3eee77,34,35),(0x19f8b,34,49),(0x419ab,34,50),(0xb178d,34,51),(0x215789,34,53),(0x1ae294,34,55),(0x16456e,34,56),(0x243d9b,35,35),(0x63236a,35,49),(0x111955,35,51),(0x78a7a,35,56),(52259,36,53),(11685,39,50),(504,39,55),(21215,42,48),(63125,42,50),(4071,42,51),(28828,42,54),(3570,42,56),(11371,43,43),(0xe5e21,44,47),(0x1182b3,44,49),(0xce49b,44,54),(0x63223,44,56),(0x2a52c,45,47),(0x111f5f,47,51),(0x1d3b09,47,53),(0x5a51a,47,54),(0x3630f8,49,51),(0x249ef5,49,53),(0x27a7ef,49,54),(0x3ec498,49,55),(0x590c4,49,56),(0x1a051,50,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(407,![27,40,-7,23,19,-13,-13,-10,-21,-26,-26,31,27]),(560,![20,-25,-3,7,-40,-6,10,25,17,9,-23,30,15]),(633,![25,7,-7,-28,10,-15,16,-22,40,-1,-16,-24,14])]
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
theorem conclusion : AffineWireTree.Solves t14583 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14583

namespace W113Vega13.C00.N14587
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14587
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14587.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1cb1d,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13b023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x1b628,0x1001010121000,[.raw 2 0x1f7777f 21 0x13b0205390537052d0a220421041d02180a020f11]⟩,⟨2,0x38989,0x1001010112000,[.raw 2 0x1f775ff 10 0x13b020131012f012d06]⟩,⟨2,9254,0x110101002111,[.raw 2 0x35ddfd5 10 0x131012f012d06013b02]⟩,⟨2,41272,0x110101020111,[.raw 2 0x35ddfd5 21 0x5390537052d0a220421041d02180a020f11013b02]⟩,⟨2,0x24108,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13b0131012f012c012b0a012d02]⟩,⟨2,24974,0x1001120111000,[.raw 2 0x1f5f57f 27 0x1963b643632334b2f022903271e1d0a1b3218141702de15012d02]⟩,⟨2,63880,0x100102111100,[.raw 2 0x37df55f 8 0x138020204012b02]⟩,⟨2,21633,0x100101211000,[.raw 2 0x37ddd7f 10 0x13802012b0222020206]⟩,⟨2,4849,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013b02]⟩,⟨2,73334,0x100120111100,[.raw 2 0x37df55f 10 0x1340133012c06012b02]⟩,⟨2,54411,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,31381,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013802]⟩,⟨2,24288,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013802]⟩,⟨2,41485,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020138020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14587.length) := [(26022,0,0),(52059,0,1),(50904,0,2),(51450,0,3),(50333,0,4),(51255,0,5),(51385,0,6),(52009,0,7),(51438,0,8),(51530,0,9),(52006,0,10),(50308,0,11),(51792,0,12),(26313,1,1),(50961,1,2),(51355,1,3),(50202,1,4),(51142,1,5),(51314,1,6),(51966,1,7),(51387,1,8),(51925,1,9),(52289,1,10),(49681,1,11),(51877,1,12),(25795,2,2),(51184,2,3),(51799,2,4),(51622,2,5),(51522,2,6),(50987,2,7),(51488,2,8),(51550,2,9),(51190,2,10),(51684,2,11),(50878,2,12),(0x730563,2,34),(25725,3,3),(50957,3,4),(51451,3,5),(51411,3,6),(51717,3,7),(51568,3,8),(51448,3,9),(51602,3,10),(50932,3,11),(51342,3,12),(26210,4,4),(52062,4,5),(51770,4,6),(50658,4,7),(51621,4,8),(51393,4,9),(51139,4,10),(51931,4,11),(50182,4,12),(0x165e28,4,47),(25680,5,5),(51305,5,6),(51013,5,7),(51127,5,8),(50943,5,9),(51064,5,10),(52054,5,11),(51288,5,12),(25663,6,6),(51169,6,7),(51181,6,8),(51111,6,9),(51176,6,10),(51892,6,11),(51453,6,12),(25963,7,7),(51333,7,8),(51293,7,9),(51553,7,10),(50943,7,11),(52063,7,12),(25591,8,8),(51194,8,9),(51008,8,10),(51926,8,11),(51695,8,12),(25805,9,9),(51228,9,10),(51494,9,11),(51842,9,12),(25917,10,10),(50686,10,11),(51950,10,12),(26363,11,11),(50261,11,12),(0x5267a,11,57),(25812,12,12),(46125,12,22),(0x8cd8d,12,59),(67532,14,55),(73678,14,57),(0x27dd4,14,59),(0x61a68,15,47),(15660,16,59),(0x2f741,17,34),(95077,17,47),(75817,18,55),(8634,19,47),(0x4ede5,20,34),(0x3c183,22,48),(0x6e0d5,22,55),(0x198c4,22,57),(20476,24,24),(4197,24,42),(26850,24,48),(0x4cc4f,24,51),(0x47484,24,55),(0x87a1f,25,47),(0x101f48,26,34),(90168,26,46),(0x69e8d,26,47),(0x619d5,26,49),(31517,27,34),(0x1d882,27,55),(0xd3ded,28,34),(61356,28,55),(0xc7acd,29,34),(52621,29,43),(0xe5955,29,48),(87170,32,36),(0x6ec36,32,47),(0x86bda,33,35),(0x39454,33,47),(0x11d4e2,33,49),(0xcb8c1,34,49),(0x3e091,34,51),(0xaa444,34,53),(0x1e7d33,35,49),(0x36fcbe,35,54),(25237,39,51),(6850,39,55),(5992,42,51),(0x142102,44,49),(0x3204d,44,56),(0x1b643,45,49),(0x27db8,46,47),(0x5941b,46,51),(0x5f45f,46,52),(0xa3487,47,48),(0x180e90,47,54),(28344,47,55),(0x6a094,47,57),(0x55919,48,48),(0x79e1f,48,53),(0x100bde,48,55),(0x1d372d,48,58),(80081,49,53),(0x1c4eba,49,54),(0x965aa,49,55),(0x1af9f9,49,57),(0x39768,50,55),(0x8b357,51,59),(57887,52,57),(0xb4ae7,54,56),(0x2d542,54,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(423,![21,29,13,21,32,-30,-25,-12,-33,-29,-21,37,40]),(494,![9,-26,-13,9,-40,-8,0,31,22,-3,-25,38,16]),(264,![13,-15,-15,13,6,12,6,7,-6,-40,14,-6,-8]),(1104,![1,2,4,1,-2,4,-4,1,1,-2,-2,-1,-3]),(753,![27,37,-14,8,-33,-13,-8,22,-4,6,20,-40,26])]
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
theorem conclusion : AffineWireTree.Solves t14587 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14587

namespace W113Vega13.C00.N14588
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14588
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14588.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x49005,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013b02]⟩,⟨2,7965,0x1001010111200,[.raw 2 0x1f7757f 6 0x13a02013b02]⟩,⟨2,71771,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136020204013202]⟩,⟨2,0x1d547,0x100102111100,[.raw 2 0x37df55f 8 0x138020204012b02]⟩,⟨2,22192,0x100102111000,[.raw 2 0x37df57f 8 0x13802012b020204]⟩,⟨2,29709,0x110201000111,[.raw 2 0x35fdfd5 21 0x13b020f360a320530052f021d061802140a031911]⟩,⟨2,0x29345,0x110101000211,[.raw 2 0x35ddff5 6 0x13b02013a02]⟩,⟨2,57603,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,28342,0x100120111100,[.raw 2 0x37df55f 10 0x1340133012c06012b02]⟩,⟨2,37204,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013802]⟩,⟨2,6828,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1330130012f06012d02]⟩,⟨2,77894,0x100101211000,[.raw 2 0x37ddd7f 10 0x13802012b0222020206]⟩,⟨2,72571,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14588.length) := [(2932,0,0),(7270,0,1),(8241,0,2),(6818,0,3),(6435,0,4),(7004,0,5),(7225,0,6),(6481,0,7),(7399,0,8),(7366,0,9),(6453,0,10),(7297,0,11),(6973,0,12),(3355,1,1),(6433,1,2),(6902,1,3),(7093,1,4),(7000,1,5),(6969,1,6),(7207,1,7),(6979,1,8),(7028,1,9),(7281,1,10),(6705,1,11),(6891,1,12),(2651,2,2),(6811,2,3),(7647,2,4),(6744,2,5),(6768,2,6),(7631,2,7),(6767,2,8),(6795,2,9),(7679,2,10),(6373,2,11),(7221,2,12),(0x13c049,2,34),(3045,3,3),(7226,3,4),(6120,3,5),(7172,3,6),(6848,3,7),(7680,3,8),(7616,3,9),(6864,3,10),(6644,3,11),(7914,3,12),(0x136e13,3,48),(0x10e910,3,54),(3286,4,4),(7354,4,5),(7048,4,6),(6789,4,7),(7018,4,8),(6933,4,9),(6802,4,10),(7216,4,11),(6473,4,12),(2989,5,5),(7115,5,6),(6862,5,7),(7559,5,8),(7436,5,9),(6795,5,10),(6707,5,11),(8108,5,12),(3446,6,6),(7049,6,7),(6695,6,8),(6789,6,9),(7067,6,10),(7011,6,11),(6829,6,12),(3353,7,7),(7157,7,8),(7149,7,9),(6647,7,10),(7143,7,11),(7194,7,12),(3185,8,8),(6407,8,9),(7136,8,10),(7150,8,11),(6329,8,12),(3209,9,9),(7123,9,10),(7151,9,11),(6385,9,12),(3286,10,10),(7228,10,11),(7229,10,12),(3330,11,11),(7185,11,12),(2790,12,12),(85022,18,54),(0x195b8,22,26),(0xb1451,22,51),(0xa6c10,22,54),(84238,22,55),(25721,24,24),(21597,24,47),(0x80ff1,24,48),(0x4d222,24,51),(0x76e5a,24,54),(4276,24,55),(0x6387f,25,48),(0x5ce09,26,34),(15624,26,35),(0x4f1a4,26,46),(99329,26,47),(0x1f709,26,48),(0x344bf,28,54),(50763,29,32),(0x10e88c,29,34),(1480,29,39),(0x9993f,29,47),(0x4d434,29,49),(0x1ee51,29,59),(11421,31,48),(0x5ddd9,31,51),(0x348b2,32,47),(0x3c26c,32,48),(0x1d8cf,32,51),(0x53e09,32,54),(0x23fc0,33,46),(0x2e632,33,49),(0x65dad,34,43),(0xa42b9,34,47),(0x18a342,34,53),(0x5b8c3,34,55),(0x66b9ff,34,58),(0x213031,35,47),(2753,40,54),(4589,40,55),(0x41bab,43,43),(0x54cf3,43,50),(0x77070,44,47),(0x154eaf,44,49),(41581,45,46),(0xd9d85,45,47),(0x2d676,46,56),(0x15697e,47,52),(0xd8c4c,47,54),(0xb7915,47,58),(0x81788,48,50),(0xc31eb,48,51),(0x99488,48,52),(0x8ff7c,48,53),(0xbc075,48,56),(30159,48,58),(0x1940c,49,51),(0x15865e,49,52),(0x45a31,49,53),(0x65618,49,54),(0xcb41f,49,57),(0x222a89,49,58),(0x475bf,51,55),(0xe6506,51,56),(0x6fffb,52,55),(0xde939,54,56),(0x1d778,57,59),(34436,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(269,![22,40,7,23,28,-23,-18,-15,-34,-31,-28,33,39]),(3550,![2,-3,0,1,-4,-1,1,3,1,1,-2,4,2]),(1094,![20,-5,-15,34,-3,34,-10,13,-30,-26,15,4,-40]),(850,![29,-11,-40,-12,19,-15,-3,13,0,1,14,-16,16]),(810,![7,36,-21,32,25,-3,-4,-8,-40,-8,6,3,-2]),(65797,![1,2,0,-3,-1,1,-1,-3,0,0,4,-1,2]),(0x1dfa0,![2,-1,-2,0,0,-4,0,1,1,1,1,4,2])]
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
theorem conclusion : AffineWireTree.Solves t14588 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14588

namespace W113Vega13.C00.N14589
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14589
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14589.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x570199f0f6405eb2e8,0x120101011100,[.raw 2 0x37ddd5f 8 0x13502012b022204]⟩,⟨2,0x4f353d4185c5d187d0,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0xb924e7895851cc607a,0x110101000012,[.raw 2 0x35ddff7 8 0x13a020134020204]⟩,⟨2,0x36eb08170b33c2bc60,0x1001010111002,[.raw 2 0x1f7757f 8 0x13402013a020204]⟩,⟨2,0x17bd0e17c6223b3c78,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x13024efc66c5d0f8c2,0x210101000011,[.raw 2 0x3dddff5 12 0x13a02013401330130020208]⟩,⟨2,0x962ed045ad2bcb30a,0x1001010211001,[.raw 2 0x1f77d7d 25 0x134020a3a053705310a2c0a230a220220021d0414020e1415]⟩,⟨2,0x72fb2b62c79b0722e,0x111021000011,[.raw 2 0x357dff5 8 0x132020136020204]⟩,⟨2,0xcd1097e3d398af80,0x100101211000,[.raw 2 0x37ddd7f 10 0x13802012b0222020206]⟩,⟨2,0x1d718ea9079261a818,0x110102011001,[.raw 2 0x35dfd7d 12 0x13a01350134060137020904]⟩,⟨2,0x372d001471e524d02c,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,0x6680a9a56160926696,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136020204013202]⟩,⟨2,0x2ff187690df79532f8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x6f38fcc0c49e1fa0d6,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013802]⟩,⟨2,0x259102f9d571d2ba,0x110101200110,[.raw 2 0x35ddfd7 25 0xa3a053705310a2c0a230a220220021d0414020e1415013402]⟩,⟨2,0x18166cdf78dd6a8b3e,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1330130012f06012d02]⟩,⟨2,0x92f7e3f35543ab2fc,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135022204]⟩,⟨2,0x848951deb09c74726,0x110100211100,[.raw 2 0x35dfd5f 12 0x13502220401370132012f06]⟩,⟨2,0x11feb38de971f019f8,0x1000102111100,[.raw 2 0x1fdf55f 10 0x1370135012f06013202]⟩,⟨2,0xdb81ed5bb3db719b8,0x1001011200011,[.raw 2 0x1f75ff5 12 0x1370132012f060135022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14589.length) := [(0x19e75773ad741ff9f8,13,46),(0xc193ad3aa0ac83e0fc,13,48),(0xf0bb78d81865c6e5aa,13,49),(0x18bbbbcd8ac1b4709c8,13,52),(0x9c8b10a039f8354908,13,58),(0x3cc9686e3f32fb185c,14,14),(0x7e69a0ea97fae581c4,14,43),(0x43ca01a48bf9f13b4e,14,45),(0xdbfcf957fdb209b228,14,51),(0x16577be276c7e50c4a,14,55),(0x1e618bfee20e57d780,15,22),(0x1db2ebe7a52072772a,15,46),(0x5905a34cfb54d4cb98,15,49),(0x20bd5c4e5c8accf1ae,15,51),(0x9efb16101ae391c1c,16,22),(0x1acec33a98d2d22506,16,51),(0x1509d2ce823fcce8f0a,17,48),(0xa40a28955029057fe,18,48),(0x2c51c7c90f2d2652f0,18,51),(0x214b6390f038627be8,20,34),(0x3983e5a8c5ce18b8fe,20,58),(0x1e9ddd996ed241bf210,21,58),(0x411d3939cfad5a5868,22,22),(0x4215f961fa465bd56c,22,26),(0x515841373918d0343c,22,34),(0xeee4c567c93ff3b6,22,42),(0x176180b3b302e8f9dda,22,45),(0x1a079cc50a65554d4c,22,55),(0x25c2e0f2193420ca5c,24,24),(0x585cf14e176984aa10,24,32),(0x198d1bcea7ac27031c,24,38),(0x11d783fa8d28b689f4,24,39),(0xa73b36d888a558,24,42),(0x434c328ac7764de416,24,58),(0xd2b412cdfa2298268,25,48),(0x88516f3d3325a97994,26,26),(0x2e80d31438d241561c,26,34),(0x34b8b6170777b2b2214,26,35),(0x2497eefec84d8c4da5c,26,46),(0xbb97a9ed699dfa9186,26,48),(0xf2f0081fb2311eb56,26,51),(0x517f4350137e394e28,28,52),(0x3d358386f6bc19ac8c,29,55),(0x94d36c6760799c8b6c,29,56),(0x8512c0125fc605a97a,29,58),(0x54b70924648c7b0a0,30,35),(0x10cdb2f7d46e4e18a0,30,48),(0xd2df9a8c21a550dd54,31,48),(0x2f3aca36e9f2f5afea,31,51),(0x5e1e47fee592b23834,32,32),(0x6bf6349b4dc380366,32,44),(0x949aea6e2e74b2a6f8,32,54),(0x1219299723efd7d3dac,33,34),(0x79b505b6a8aa4d90ca,33,46),(0x2a23a7b36a747a9a72,33,48),(0x16ae9472b5f35059bf8,33,51),(0xdabeaefea76a046ba,33,52),(0xd6c8e46c77ded31246,33,58),(0x51ba1167c23b6e86a6,35,38),(0x172331ed652de60096,35,39),(0x4d4f8eddd058e99fd,38,51),(0x1310f9fcddbb7fb8a5,38,54),(0x53a1eb5331b5b8caf7,38,58),(0x8cee1ab973907ebbe,39,50),(0xec53e67fea53b4b6f,40,51),(0xd237725194288717e,40,52),(0xe4f46092cf1012dc,40,53),(0x7e2a7a8f39139e0215,43,43),(0x52edf5094f71547c11,45,46),(0xc9f0bccbdd11aac436,46,57),(0x65c582b05503b085db,50,50),(0xc4ce1ff1819e5ff513,53,56)]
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
theorem conclusion : AffineWireTree.Solves t14589 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14589

namespace W113Vega13.C00.N14591
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14591
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14591.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x43d87cef5ca88,0x1001020111000,[.raw 2 0x1f7f57f 17 0x13a0219361e2d012a0a240a210c1b3c0d]⟩,⟨2,0x56b718ce1da9c,0x1001010112000,[.raw 2 0x1f775ff 10 0x13a020131012f012d06]⟩,⟨2,0x11432e46aad26,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x34c585d9af7ee,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,0x3c866c9143f22,0x1001102111000,[.raw 2 0x1f5f57f 14 0x139012f012e012c012b0a012d02]⟩,⟨2,0x10c2c663c2dac,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013802]⟩,⟨2,0xc79904d92b04,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013802]⟩,⟨2,0x9bf88ad865b2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x6dad544732ba,0x111021000011,[.raw 2 0x357dff5 8 0x132020136020204]⟩,⟨2,0x3c1244a01510,0x110102011100,[.raw 2 0x35dfd5f 10 0x1350201370132012f06]⟩,⟨2,0x6e168c4e31cc,0x1110101012001,[.raw 2 0x15dddfd 10 0x12f012e012d06013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14591.length) := [(0x249a2e0325be2c,4,57),(0x32a3e6fd84acc8,12,12),(0xbbf1bd5c81818,12,26),(0x2369376c546de,12,51),(0x7c244d9675f56,12,58),(0x937bfca5a0ac,14,14),(0x3e08509e4e9b4,14,36),(0x2c8aaafc0676c,14,51),(0xb4491d7585e40,15,47),(0x2a71f44cad7e6,15,48),(0x353c1c1bd1fc6,15,57),(0xd722a9d022a0,16,55),(0x4124faef9907a,16,58),(0x537d890be762,17,55),(0xe485fd7e2e824,20,34),(0x8dd20545320a,20,58),(0x56ee666f057d8,21,57),(0x1b637dedbc77a,22,48),(0x26f07d446dbb8,22,54),(0x15c62eb0b8208,22,55),(0x2a2880c6f8360,22,58),(0x11d63b0efe8dc4,24,34),(0x5e73f133385c6,24,43),(0xb151f4ef0edac,24,48),(0x24e194eb8729a,24,57),(0xe8cadbfc51504,25,47),(0x21c4632790fc2,25,48),(0xc0bcd5a68f490,26,34),(0x12cf7bcc8fc9e,26,46),(0x7ffdcf85f7102,26,47),(0x8e01fe9b77784,26,48),(0x8976a47854930,26,49),(0x13f85ead021c8,29,29),(0xc751d2fe113c4,29,34),(0x14a7111b4fb7c,29,35),(0xacf8a7dfc92b6,29,48),(0x8a8d04aff764,29,55),(0x2a6f4e46d98d6,29,57),(0x1fe0b6310fc52,29,58),(0x962d0008ee400,31,36),(0x2c181f2992b7c,32,32),(0xcc728bb1e85b8,32,34),(0xcfe1122d5535c,32,36),(0x5c3eeaa4ea7ac,32,47),(0x4c24379c9b4bc,32,48),(0x2630b5ff8d052,32,55),(0x282dc261c86f8,33,33),(0x292c657c14ad48,33,34),(0xe8b27fec66212,33,46),(0xc16617c2e4348,33,47),(0x60dd01232b54a,33,49),(0x81462f98bb514,33,55),(0x45706c4293986,34,46),(0x93737217985fe,34,47),(0x61409b2bd1854,34,55),(0x167c6e1593a092,34,58),(0x1522300cd3357e,35,47),(0x52b69161df2c,36,38),(0xc05dc017e79e,36,39),(0x1bafd4daec672,36,40),(0x7281f089572,42,42),(0x7c20ea1db040b,43,43),(0x19b0198a5dce2,43,44),(0x5f1b3f67941a3,44,47),(0x37a72970f5839,44,49),(0x12a2bed5c1c7a5,44,57),(0xd849270e15de,45,49),(0xacd00c36d5bdc,45,51),(0x24ee09ec0cf18,45,57),(0xb66c9c96fdc04,46,48),(0xa5e661c6d9396,46,58),(0x21a712a8b05882,47,54),(0x2adaf93ab2c44,47,55),(0x8f2da41e2925,47,58),(0xb38a9a1e0866e,48,48),(0xf5bdbabf1c245,48,58),(0x21a6509f9b6d1c,49,54),(0x9ee504eb3845e,49,55),(0x69890a9b36185,51,52),(0x29e331ff42151,51,55),(0x138574ae7f9912,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 75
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
theorem conclusion : AffineWireTree.Solves t14591 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14591

namespace W113Vega13.C00.N14592
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14592
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14592.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x37ef6,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013a02]⟩,⟨2,89050,0x1001210111000,[.raw 2 0x1f7757f 29 0x4b39019636193319304b2f192b032802271e1d3c18140d02ac17013a02]⟩,⟨2,54638,0x110101000112,[.raw 2 0x35ddfd7 6 0x13a02013402]⟩,⟨2,18220,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136020204013202]⟩,⟨2,51047,0x100120111100,[.raw 2 0x37df55f 10 0x1340133012c06012b02]⟩,⟨2,29141,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,82240,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,0x1ad7d,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,91002,0x1001102111000,[.raw 2 0x1f5f57f 14 0x139012f012e012c012b0a012d02]⟩,⟨2,77389,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013802]⟩,⟨2,37823,0x1001020111001,[.raw 2 0x1f7f57d 10 0x134020133012c012b06]⟩,⟨2,97373,0x111021000011,[.raw 2 0x357dff5 8 0x132020136020204]⟩,⟨2,30408,0x1110101012001,[.raw 2 0x15dddfd 10 0x12f012e012d06013902]⟩,⟨2,2612,0x110102011100,[.raw 2 0x35dfd5f 10 0x1350201370132012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14592.length) := [(19560,0,0),(39265,0,1),(39206,0,2),(39096,0,3),(39350,0,4),(39590,0,5),(39454,0,6),(39013,0,7),(39324,0,8),(39219,0,9),(39688,0,10),(38798,0,11),(39054,0,12),(18765,1,1),(39643,1,2),(39301,1,3),(38283,1,4),(38988,1,5),(39352,1,6),(40190,1,7),(39697,1,8),(40006,1,9),(39365,1,10),(39609,1,11),(39431,1,12),(19583,2,2),(39226,2,3),(39540,2,4),(39441,2,5),(39305,2,6),(38997,2,7),(39242,2,8),(39083,2,9),(39368,2,10),(39064,2,11),(39174,2,12),(19554,3,3),(39370,3,4),(39619,3,5),(39421,3,6),(39011,3,7),(39350,3,8),(39245,3,9),(39652,3,10),(38780,3,11),(39056,3,12),(19320,4,4),(39014,4,5),(39290,4,6),(39871,4,7),(39522,4,8),(39743,4,9),(39178,4,10),(39682,4,11),(39440,4,12),(0x137394,4,34),(0x466c3e,4,47),(0xc4423,4,58),(19381,5,5),(39026,5,6),(39876,5,7),(39271,5,8),(39503,5,9),(38637,5,10),(40123,5,11),(39708,5,12),(19596,6,6),(39416,6,7),(39191,6,8),(39257,6,9),(38997,6,10),(39669,6,11),(39430,6,12),(19225,7,7),(39143,7,8),(38854,7,9),(39781,7,10),(38385,7,11),(38885,7,12),(19594,8,8),(39097,8,9),(39112,8,10),(39360,8,11),(39286,8,12),(19489,9,9),(39309,9,10),(39003,9,11),(39193,9,12),(19236,10,10),(40292,10,11),(39750,10,12),(0x68a87,10,48),(18994,11,11),(38588,11,12),(22238,12,12),(54329,13,46),(0x1f388,13,48),(18704,14,51),(1540,15,34),(0x65f21,15,57),(31672,16,57),(0x2585b,17,48),(29280,17,57),(92204,20,34),(0x5fd70,21,34),(31613,22,51),(0x3088a,22,54),(0x828b6,24,34),(43407,24,43),(0x30e91,24,47),(0x681a8,24,48),(0xb6172,24,57),(0xf045a,24,58),(0x1ba9e,25,48),(0x98957,25,57),(0x1458a2,26,34),(0x10de78,26,46),(75686,26,47),(9685,26,48),(0x3e33b,26,57),(46494,27,34),(0x3d7fc,28,48),(15926,29,32),(0x403e5,29,48),(0x8b3a4,29,58),(17503,30,34),(0x9d206,32,34),(0x510a1,32,54),(0x1dffc,33,34),(0x83d9e,33,35),(945,34,41),(0x1584d2,34,53),(0x1a6dc6,35,46),(0x15133f,35,47),(0x41000,35,52),(5512,35,56),(0x1cb21e,35,57),(0x163335,36,53),(2287,38,48),(14046,38,54),(35521,39,54),(44783,40,54),(0x9c17a,43,43),(42879,43,47),(0x1d276,43,48),(0x60993,45,46),(0x1ad9a,45,51),(0x9ac7a,46,48),(15580,46,52),(0x93e1a,46,53),(0x14b9fd,46,54),(0x1d3dfa,47,54),(0x28aa6,47,55),(0x1f687,48,48),(0x34940,48,57),(0x1228fc,49,53),(0x1e74b,49,54),(0x18aa5,51,51),(0x456e7,52,52),(0x19287,52,56),(0xa1445,53,56),(0x76d47,54,57),(0x1a380,55,57),(0x67e5f,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(821,![11,40,-6,11,20,-11,-11,-5,-13,-15,-25,20,11]),(329,![13,-32,11,13,-24,-27,-8,35,3,17,-25,40,19]),(97412,![0,0,4,0,0,1,0,-2,0,-1,-1,0,2])]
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
theorem conclusion : AffineWireTree.Solves t14592 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14592

namespace W113Vega13.C00.N14594
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14594
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14594.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x32dd2,0x1001020111000,[.raw 2 0x1f7f57f 17 0x1380219361e2d012a0a240a210c1b3c0d]⟩,⟨2,0x36c4f,0x1001010112000,[.raw 2 0x1f775ff 10 0x138020131012f012d06]⟩,⟨2,0x1ca71,0x110101002111,[.raw 2 0x35ddfd5 10 0x131012f012d06013802]⟩,⟨2,465,0x100120111100,[.raw 2 0x37df55f 10 0x1340133012c06012b02]⟩,⟨2,74910,0x100102111100,[.raw 2 0x37df55f 10 0x1340131012c06012b02]⟩,⟨2,0x27ffb,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,2052,0x120101011100,[.raw 2 0x37ddd5f 8 0x13502012b022204]⟩,⟨2,0x28327,0x1001102111000,[.raw 2 0x1f5f57f 14 0x1380131012f012c012b0a012d02]⟩,⟨2,44058,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14594.length) := [(10791,0,0),(22261,0,1),(21518,0,2),(21284,0,3),(21684,0,4),(21647,0,5),(21670,0,6),(21221,0,7),(21518,0,8),(21709,0,9),(21711,0,10),(21360,0,11),(21549,0,12),(10333,1,1),(21973,1,2),(21461,1,3),(20635,1,4),(21360,1,5),(21423,1,6),(22576,1,7),(21544,1,8),(21115,1,9),(21342,1,10),(22769,1,11),(22272,1,12),(19385,1,46),(0x5ce9f,1,47),(0x40c75,1,55),(10792,2,2),(21286,2,3),(21529,2,4),(21683,2,5),(21685,2,6),(21392,2,7),(21628,2,8),(21724,2,9),(21688,2,10),(21427,2,11),(21550,2,12),(0x756697,2,34),(0x144a41,2,47),(0x1fc6d3,2,48),(0x2a9b3e,2,49),(3350,2,55),(0x5aef8,2,56),(11326,3,3),(22735,3,4),(21234,3,5),(21222,3,6),(21178,3,7),(21232,3,8),(21188,3,9),(21242,3,10),(21311,3,11),(21340,3,12),(0x1b189f,3,36),(11029,4,4),(21061,4,5),(21055,4,6),(21974,4,7),(21207,4,8),(20956,4,9),(21095,4,10),(22086,4,11),(21788,4,12),(0x3a31ad,4,47),(0x3c2111,4,49),(10856,5,5),(21712,5,6),(21842,5,7),(21763,5,8),(21735,5,9),(21687,5,10),(21698,5,11),(21650,5,12),(10872,6,6),(21804,6,7),(21771,6,8),(21690,6,9),(21707,6,10),(21682,6,11),(21604,6,12),(10404,7,7),(21636,7,8),(22017,7,9),(21855,7,10),(20790,7,11),(21182,7,12),(10894,8,8),(21775,8,9),(21739,8,10),(21468,8,11),(21493,8,12),(10853,9,9),(21652,9,10),(21783,9,11),(21670,9,12),(0x2acd3,9,34),(10841,10,10),(21721,10,11),(21611,10,12),(10531,11,11),(21418,11,12),(10827,12,12),(0x15711e,12,51),(0x85899,12,55),(10553,14,51),(0xad468,21,34),(37155,21,47),(5091,21,56),(0x24a30,22,48),(0x2d675,22,51),(0x45b27,22,56),(195,24,24),(3872,24,42),(0x71cb4,24,56),(0xacf9b,26,34),(0x20f02,26,35),(0x271ad,26,46),(0x26187,26,47),(0x6eb14,26,48),(0x308b9,28,36),(32859,29,32),(0xda41c,29,34),(38378,29,36),(0x8450f,29,48),(2163,29,55),(0xcc363,31,36),(0x5266d,32,34),(2364,32,44),(9796,32,54),(0x57948,32,56),(0xf544f,33,35),(0x3ae7e,33,47),(0x5360f,33,49),(0x4e195,34,35),(0x29645a,34,44),(0x177a28,34,47),(0x215c1a,34,49),(0x856a8,34,53),(0x6994cd,34,56),(0xf5145,35,35),(0x8239aa,35,36),(0x3e3b8d,35,47),(0x2d79d4,35,49),(0xf34b7,36,43),(0x305806,36,47),(0x377e13,36,49),(0x153230,36,54),(0x20fbfe,36,55),(11147,39,44),(1349,42,42),(1734,42,51),(0xd857e,43,48),(0xceca1,44,44),(0x6604b,44,47),(0xb291a,44,49),(0x81fde,44,56),(0xe9b0a,45,49),(0x1087b7,46,47),(0xc6503,46,48),(0xa24a8,46,49),(0xb9d71,46,56),(0x63031,47,54),(61166,48,48),(0x7e997,48,53),(0x19b981,48,56),(0x31d03,49,53),(0x11f36d,49,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(257,![21,40,4,22,33,-25,-25,-13,-33,-35,-24,37,38]),(257,![16,-40,10,3,-28,-6,-5,34,2,-12,-7,32,16]),(88913,![1,-1,-2,-2,3,-1,-2,1,-3,1,2,3,-4]),(9643,![2,0,3,2,1,2,-1,1,-1,-3,-2,-2,-4])]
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
theorem conclusion : AffineWireTree.Solves t14594 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14594

namespace W113Vega13.C00.N14595
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14595
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14595.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3face,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013802]⟩,⟨2,83579,0x110201000111,[.raw 2 0x35fdfd5 23 0x1380205370f360a3205310530052f0219061802141913]⟩,⟨2,0x1a6f6,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802013402]⟩,⟨2,2890,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x28f34,0x100102111100,[.raw 2 0x37df55f 10 0x1340131012c06012b02]⟩,⟨2,94852,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,95876,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,553,0x110021000111,[.raw 2 0x35fdfd5 23 0x12d0205370f360a3205310530052f0219061802141913]⟩,⟨2,51781,0x111021000011,[.raw 2 0x357dff5 8 0x132020136020204]⟩,⟨2,27761,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,8308,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x12f012c012b06013302]⟩,⟨2,97576,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1330130012f06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14595.length) := [(2273,0,0),(4530,0,1),(4900,0,2),(4651,0,3),(4683,0,4),(4290,0,5),(4377,0,6),(4765,0,7),(4578,0,8),(4606,0,9),(4436,0,10),(4943,0,11),(4873,0,12),(2261,1,1),(5288,1,2),(4655,1,3),(4749,1,4),(3924,1,5),(4114,1,6),(4857,1,7),(4533,1,8),(4640,1,9),(4218,1,10),(5297,1,11),(5283,1,12),(0x28fbc3,1,35),(1997,2,2),(4823,2,3),(4803,2,4),(5046,2,5),(4831,2,6),(4107,2,7),(4318,2,8),(4230,2,9),(4774,2,10),(4239,2,11),(4421,2,12),(0x2b9553,2,34),(2286,3,3),(4680,3,4),(4361,3,5),(4413,3,6),(4638,3,7),(4584,3,8),(4625,3,9),(4473,3,10),(4832,3,11),(4888,3,12),(0x383b89,3,35),(0x231282,3,48),(0x21f6e0,3,54),(2424,4,4),(4268,4,5),(4325,4,6),(4622,4,7),(4463,4,8),(4447,4,9),(4383,4,10),(4982,4,11),(4956,4,12),(0x805e2,4,49),(2184,5,5),(4580,5,6),(5028,5,7),(4994,5,8),(5048,5,9),(4625,5,10),(4711,5,11),(4605,5,12),(2322,6,6),(4897,6,7),(4871,6,8),(4909,6,9),(4649,6,10),(4605,6,11),(4504,6,12),(2171,7,7),(4541,7,8),(4457,7,9),(4815,7,10),(4214,7,11),(4218,7,12),(2347,8,8),(4684,8,9),(4817,8,10),(4216,8,11),(4241,8,12),(2306,9,9),(4876,9,10),(4143,9,11),(4147,9,12),(2321,10,10),(4559,10,11),(4519,10,12),(2301,11,11),(4714,11,12),(0x58299,11,55),(2390,12,12),(0x36f29,15,49),(62658,15,55),(0x5c045,18,54),(42645,18,55),(0x4b9f3,20,48),(0x4c88c,21,34),(0x37e25,22,34),(0x2fc16,22,47),(0x333d1,22,48),(0x736e8,22,54),(0x16d4e0,24,34),(0x3ae6e,24,47),(0x2ee04,24,48),(0x78b64,24,49),(0x8f8c3,24,54),(0x37daf,24,56),(0x511c9,25,48),(69111,25,55),(0xf9099,26,34),(0x4cd3b,26,35),(20044,26,47),(0x3a6f5,26,48),(0xc32c1,26,49),(0x48501,26,55),(44002,27,34),(38651,28,48),(0x5d8fc,29,34),(0x58490,29,46),(0x44aaa,29,47),(0x5b5c9,29,48),(0x777a7,29,56),(56023,30,34),(59852,30,55),(0x462fe,31,54),(0x70542,32,34),(0x6ea3c,32,48),(54510,32,49),(22729,32,51),(0x64633,32,54),(57330,32,55),(0x30a05b,34,53),(0x151eea,35,47),(0xb978d,35,51),(0x3595cf,35,54),(0xaffc5,35,55),(0xfeef9,43,51),(5310,43,56),(0xdba82,44,49),(0x315b5,44,55),(0x19a345,45,49),(0xb2e7d,45,55),(85770,46,48),(0x3388b,46,50),(70754,47,48),(0x64b79,47,51),(0x1a1c8f,47,53),(0x68eda,48,48),(13276,48,54),(0xdf97c,49,51),(0x1ff3e6,49,53),(0x38d2d,49,54),(0x69589,51,56),(0x7a87e,52,55),(0x6fe45,54,54),(0x907fd,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(401,![18,40,5,16,30,-22,-22,-15,-27,-28,-19,28,34]),(813,![16,3,14,-40,-7,-4,-15,-11,23,15,-8,3,17]),(0x22ef0,![0,0,4,0,0,3,-2,-1,-2,0,-1,1,-3]),(55713,![3,0,0,3,0,-1,-1,0,-4,-3,0,3,4]),(804,![18,38,-40,11,12,30,16,-30,-16,-23,11,-25,-18]),(330,![10,-20,-28,-18,21,-18,13,40,-10,-24,1,18,-34]),(582,![14,12,-20,-17,-10,-40,24,-11,10,20,24,2,17])]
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
theorem conclusion : AffineWireTree.Solves t14595 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14595

namespace W113Vega13.C00.N14599
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14599
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14599.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xc8c6ef8308082096,0x110101000112,[.raw 2 0x35ddfd7 8 0x136022404013402]⟩,⟨2,0x692e329f0d93ae1a,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x71c650919eb52e0c,0x1001020111001,[.raw 2 0x1f7f57d 10 0x134020133012c012b06]⟩,⟨2,0xfc39d5c141e703c,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020136022404]⟩,⟨2,0x2caa47e767defe7e,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0xdb2f973e2f08cfa2,0x110101010021,[.raw 2 0x35dddfd 15 0x1e3901293c240a210c1d550b013702]⟩,⟨2,0x120170cf62cb8acc,0x110102001110,[.raw 2 0x35dff57 10 0x131020134012c012b06]⟩,⟨2,0x5d4d8c793bd3b4b2,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x47e458fdd56fac7c,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0x68f4bd20650cd148,0x110210001110,[.raw 2 0x35f7f57 10 0x13302012f012c012b06]⟩,⟨2,0x1071d794fb96cb494,0x2011010000111,[.raw 2 0x3d77fd5 12 0x13802013401310130022408]⟩,⟨2,0x4c53bf3db8505904,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1330130012f06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14599.length) := [(0x4ac7d2df597b5cdc,13,47),(0x123ccae5f7ac6248c,14,51),(0x13d65b61ba83c5460,14,56),(0x277e215be915e9838,14,57),(0xa10c66ba97861576,16,55),(0x5a60171c516724f8,16,56),(0xe81ba23055a53364,17,36),(0x1ab3f41ead8e590d4,17,48),(0x4bbf5f61e078ecc0,18,47),(0x2eeec34dba1a755be,18,48),(0x12687adc2c69a5d04,18,51),(0x16e8a3064c1a369c,19,47),(0x166f1e1fe6ab8426,19,48),(0x5dc8f12573124084,22,36),(0x184aeb98cf43653ac,22,57),(0xa984680dfbbcc10,24,34),(0xa0a99c723457054,24,40),(0x2bcb91d7f725d76e,24,46),(0x55fd8ca55ffa0bd8,24,47),(0x25c01d4a98ed7958,24,49),(0x41aff6a131e7b74ce,24,54),(0xc103bf86bb13ddc0,26,34),(0xe7c0d78b66351570,26,36),(0x10da37f8a58e6262a,26,46),(0x15a92ab895356cea,26,47),(0x2d1db912cba3a8fe0,26,48),(0x2420434ed7747f07c,26,51),(0x1f63614e5a4867ad2,26,57),(0x8c91e90fabaa3f08,27,34),(0x12fe9c87ae02c0fa4,28,36),(0xf84688bbcda07a0,29,29),(0x1c0b2b03056791d18,29,34),(0x179008583895302ac,29,36),(0xc28bcad96812b0c,29,40),(0x24533af178a5ca94c,29,44),(0xd3d6c0e802451fae,29,48),(0x2558f77c23f3fc54,29,50),(0x1d6325bf7bdd669e0,31,46),(0xda2dd2aa89482b50,31,48),(0x13d9cc74663eb4e4c,31,51),(0x812ca3dcba525b78,31,55),(0x2edc6f2280889954,32,32),(0x2ca8ee18e4f7ff68c,32,34),(0x8606ba94e8f58f88,32,43),(0x16b13a5f0029615d2,32,51),(0x4e0125378f75c9328,33,36),(0x1c10b27f5fb14a4d8,33,57),(0x36efc2b1bcb51a7e,34,38),(0x4f1c5112de4ebe9d2,34,56),(0x4fdc6cfd3a43ab5e,35,39),(0x6e0d4b152955c40a4,35,55),(0xb64894e2432d6b14,36,38),(0x532b142f8e6106,36,40),(0xb8747de0948e036,39,43),(0x38d61b6fa738ad6c,40,43),(0x1d078411aa3a976,40,51),(0x12839365aae21d85,40,57),(0x11dbc66764db1f85,42,51),(0xd5f549d6fae5e8e,42,56),(0xfdbf86df0746c0dc,43,50),(0x1e2d638b0fb65724c,43,54),(0x19066dc83213e840f,44,46),(0x7a7f8ff6cd75e8cb,44,51),(0x145463c2676796de,45,51),(0x2e3f462da75141846,45,55),(0x218243ca65b089888,46,55),(0x34dd8e540fc233f8d,47,52),(0x121a3d2a3ee6c5d38,47,57),(0x11dba460da2d1e2b8,48,49),(0x48a3124c81df4cda,48,55),(0x294cae95e4daa306a,50,50),(0x71f0142d418458458,52,52),(0xd37eb3dca0a16890,52,55),(0x3d619bc52165c092d,52,57),(0x590995e5aeb51b97b,54,57),(0x3955b44e895f239a4,55,55),(0x11f6df8249ac1c66e,56,56),(0x502e3a385e9aab88,56,57),(0x1864be93a71d23805,57,57)]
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
theorem conclusion : AffineWireTree.Solves t14599 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14599

namespace W113Vega13.C00.N14601
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14601
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14601.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x228e6,0x110102001110,[.raw 2 0x35dff57 10 0x131020134012c012b06]⟩,⟨2,22568,0x110101000112,[.raw 2 0x35ddfd7 8 0x136022404013402]⟩,⟨2,95275,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x2061b,0x1001010100211,[.raw 2 0x1f777f5 8 0x13a020104013502]⟩,⟨2,81674,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,3782,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020136022404]⟩,⟨2,0x318eb,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,0x26a81,0x1001010201110,[.raw 2 0x1f77f57 21 0x137020a3a05340532052e1e2414230420061d0f11]⟩,⟨2,55633,0x110120001110,[.raw 2 0x35dff57 10 0x133020134012c012b06]⟩,⟨2,30896,0x110210001110,[.raw 2 0x35f7f57 10 0x13302012f012c012b06]⟩,⟨2,20808,0x100120111100,[.raw 2 0x37df55f 10 0x1340133012c06012b02]⟩,⟨2,53863,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14601.length) := [(5451,0,0),(10754,0,1),(10509,0,2),(9488,0,3),(10713,0,4),(8268,0,5),(8185,0,6),(8407,0,7),(8201,0,8),(8250,0,9),(8010,0,10),(10864,0,11),(10685,0,12),(5301,1,1),(10389,1,2),(9472,1,3),(10625,1,4),(8362,1,5),(8317,1,6),(8471,1,7),(8313,1,8),(8350,1,9),(8120,1,10),(10776,1,11),(10625,1,12),(0x293bb4,1,48),(5102,2,2),(9439,2,3),(10372,2,4),(8544,2,5),(8485,2,6),(8704,2,7),(8511,2,8),(8556,2,9),(8361,2,10),(10510,2,11),(10412,2,12),(4689,3,3),(9503,3,4),(9335,3,5),(9286,3,6),(9347,3,7),(9272,3,8),(9317,3,9),(9260,3,10),(9483,3,11),(9513,3,12),(0x41e418,3,46),(0x52572,3,58),(5266,4,4),(8401,4,5),(8302,4,6),(8552,4,7),(8358,4,8),(8381,4,9),(8195,4,10),(10703,4,11),(10522,4,12),(0x1eda70,4,34),(5120,5,5),(10250,5,6),(10110,5,7),(10246,5,8),(10215,5,9),(10390,5,10),(8227,5,11),(8392,5,12),(5172,6,6),(10139,6,7),(10320,6,8),(10273,6,9),(10471,6,10),(8183,6,11),(8321,6,12),(4976,7,7),(10129,7,8),(10076,7,9),(10217,7,10),(8456,7,11),(8530,7,12),(5150,8,8),(10263,8,9),(10441,8,10),(8235,8,11),(8361,8,12),(5099,9,9),(10432,9,10),(8254,9,11),(8358,9,12),(5297,10,10),(8040,10,11),(8207,10,12),(5455,11,11),(10706,11,12),(29461,11,29),(0xf2293,11,51),(5244,12,12),(0x623c6,14,51),(65053,17,51),(29281,18,46),(0x87108,18,58),(0x79758,20,36),(86311,20,51),(0x648e7,22,51),(0x48ff0,22,58),(0x23c7c,23,46),(76207,23,51),(0x23fec,23,58),(0x1188f2,24,34),(0xd131a,24,36),(0x1de7d,24,47),(0x81587,24,48),(0x6b31c,24,50),(52425,24,51),(47670,24,52),(0x501a2,25,58),(0x2ebc2,26,51),(0x40d6b,27,51),(51491,29,34),(0x16e441,29,36),(0x4c9e7,29,45),(0x7e8a2,29,47),(0xba490,29,48),(0x865d9,29,50),(0x9ff4c,29,52),(7775,29,56),(46416,31,46),(87223,31,58),(0x2c0f2,32,32),(0x2227a,32,48),(0x33e5a,32,49),(2719,33,48),(0xb5c94,33,51),(0xdd7b6,34,34),(0x1bc5f8,34,44),(0x320238,34,52),(0x15fee9,34,53),(0x82c0b,35,46),(0x78f79,35,58),(0x45e79,36,43),(0x30cefc,36,46),(0x2eb6b5,36,49),(0x37a613,36,53),(0x261cae,36,56),(36523,36,57),(0x3688b1,36,58),(22997,38,51),(17081,40,46),(46444,40,58),(10548,43,43),(44235,43,47),(0x8143f,43,50),(0xb40fd,44,46),(0xb9ab8,44,48),(0x4573b,44,49),(0x1063a4,46,48),(0x15eacb,46,50),(0x1c2d56,46,52),(0x16ad82,47,53),(0xc6576,47,56),(0xbaaa1,47,58),(3379,48,48),(0x1dac71,48,49),(0x2757fa,48,56),(0x25e238,49,56),(0x113d5a,50,58),(0xd55f5,52,58),(64631,54,56),(0x187a81,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(318,![40,37,30,3,35,-30,-32,-25,-31,-30,-36,40,35])]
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
theorem conclusion : AffineWireTree.Solves t14601 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14601

namespace W113Vega13.C00.N14603
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14603
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14603.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x14e44ca8b48f29e0,0x1001010100120,[.raw 2 0x1f777df 10 0x13b02013a012f012d06]⟩,⟨2,0x3b1589de8aa7510,0x110101000112,[.raw 2 0x35ddfd7 8 0x136022404013402]⟩,⟨2,0xc0746f706f17064,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x18edb7db6118638,0x1001010111200,[.raw 2 0x1f7757f 12 0x13b01350134060136022404]⟩,⟨2,0x153e9c9f25c67b0,0x110102001110,[.raw 2 0x35dff57 10 0x131020134012c012b06]⟩,⟨2,0x1bbde06c0339d18,0x1002010100110,[.raw 2 0x1ff77d7 10 0x13b0201350132012f06]⟩,⟨2,0x422e90a94434f7c,0x1001010100210,[.raw 2 0x1f777f7 10 0x13b020135012f012d06]⟩,⟨2,0xcc225dec9e3160,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0135012f06013202]⟩,⟨2,0x1b2527dcf65c9ec,0x1001010110201,[.raw 2 0x1f775fd 10 0x1380134012c06013102]⟩,⟨2,0x534a39577bad648,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020136022404]⟩,⟨2,0x846112ac25d5e58,0x1001010121001,[.raw 2 0x1f7777d 10 0x13402013a0138012c06]⟩,⟨2,0x8edde92e3d0a7f0,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13b01350134022408013202]⟩,⟨2,0x14d7ecb8c1345dc,0x110101011201,[.raw 2 0x35ddd7d 10 0x135012f012d06013b02]⟩,⟨2,0x2fad0c6bef43a2c,0x111021000011,[.raw 2 0x357dff5 12 0x13202013b01350134022408]⟩,⟨2,0x34ee9ee3c5b7a0,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x12f012c012b06013302]⟩,⟨2,0x4097e37b57bc504,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x185d7e77cda24b0,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14603.length) := [(0x485ff4475c28790,13,46),(0xe9264e53c52c458,13,47),(0xd760d2f305692cc,13,48),(0x48b577e6bc3c8fc,13,49),(0x14f053172dd22598,14,34),(0x48a53338e3a07a98,14,36),(0x10e7fa0c36b0a88,14,51),(0x210bc3f35b83b578,15,35),(0x5567dbaf7a64150,15,46),(0x306f2c06149bbb68,16,45),(0x1001c8ddea78ec70,16,52),(0x1373318575f900f8,16,56),(0x3b43144dd7ec23b0,17,36),(0x3e7c5be7b750e64,18,48),(0x224d3328c6db64c4,18,51),(0x6605c8b88e83da8,19,48),(0x160a9a2cb407ab0c,19,56),(0x533418511a1b28c,21,59),(0x3f70c16257b6d20,22,46),(0xeda01a350e263cc,22,51),(0x119e00424d9696c0,22,59),(0x79488e754ca96b60,24,34),(0x5a27a5988fd19828,24,36),(0x7534b5c54022b40,24,47),(0x1278d26b48d813e4,24,49),(0x6ac4a71fd62c7b4,25,49),(0x9afd89a6bd6d840,25,54),(0x39a2a1b1b60bbf4,25,59),(0x1b4064d5fb420af4,26,46),(0x2818b6d7ae7c8508,26,48),(0xd8a6163e9eefe8,26,51),(0x1932b9a9089e2e40,26,52),(0x1df6ee4d0c0caaec,26,56),(0x1f899b45bee2d0b8,28,48),(0x1d347efbc8d232c,29,48),(0x7575a8f548ff8f8,31,51),(0x29a63f1b1a1c3600,32,34),(0x11a36824ddbac650,32,35),(0x44884eabfcc64a58,32,36),(0x17edb94fd2231460,32,57),(0xba2cbd870383908,32,59),(0x26f7bb63a256bd48,33,36),(0x25d515ad9161c340,33,46),(0x17ee6dfd54c3c3d0,33,56),(0x821ba71dad1de42,33,59),(0x1981e94f7cb8600,34,38),(0x249911ba665311d8,34,53),(0x696ca3e8c7c894,35,38),(0xbb0f7ca0095eb0,36,42),(0x3873fa4acbe0f8f0,36,54),(0x1c4bfb9646c3a394,36,56),(0x1c445a703ca3fa6,38,43),(0x2ed78a40f4bea44,39,48),(0x5bb0934507e09c5,39,59),(0x1a774f71e2dbd0,40,40),(0x3d35af3ef8a79f8,40,43),(0x36f6b667b86b7d4,40,57),(0x154e0b6e92025926,43,50),(0x5eb1114f7b2fb52,43,57),(0x4b3e3092f3af07ea,44,47),(0x724e7d22ec3968d4,45,54),(0xa410d27d24589fc,46,46),(0x9851c4b2d5d4990,46,58),(0x2aa679b3e6965ac0,47,56),(0x1d662bb6b729ed80,48,48),(0x1afff066b2c4b4da,48,54),(0x969a4042a114852,48,58),(0x3594f3ac35431df0,49,53),(0x6e5c56f5a08114d0,49,58),(0x15874b1cf1f8ed0f,49,59),(0x4a0b5aa288b4f34,50,50),(0x19b38465e3b8bf92,50,57),(0x3eaac3f19fe7b308,51,52),(0x2719bec5cef19a94,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t14603 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14603

namespace W113Vega13.C00.N14604
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14604
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14604.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x346d7,0x1001010102110,[.raw 2 0x1f777d7 6 0x13702013b02]⟩,⟨2,0x3a483,0x110101000112,[.raw 2 0x35ddfd7 8 0x136022404013402]⟩,⟨2,24516,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,50558,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,25339,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1380201300224020306]⟩,⟨2,9245,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,61220,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,68606,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020136022404]⟩,⟨2,42622,0x110101012001,[.raw 2 0x35dddfd 6 0x13b02013702]⟩,⟨2,26377,0x210110001110,[.raw 2 0x3dd7f57 10 0x133020130012f012d06]⟩,⟨2,0x19a18,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,36614,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135022204]⟩,⟨2,43917,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,30646,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x12f012c012b06013302]⟩,⟨2,21889,0x100120111100,[.raw 2 0x37df55f 10 0x1340133012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14604.length) := [(8498,0,0),(16922,0,1),(17079,0,2),(16488,0,3),(16766,0,4),(16603,0,5),(17235,0,6),(16609,0,7),(16741,0,8),(16686,0,9),(17104,0,10),(17053,0,11),(16649,0,12),(8559,1,1),(16677,1,2),(16476,1,3),(16610,1,4),(16539,1,5),(17067,1,6),(16905,1,7),(16769,1,8),(16778,1,9),(17148,1,10),(16937,1,11),(17205,1,12),(0x51405,1,48),(0x1dbb4d,1,51),(8689,2,2),(16691,2,3),(17083,2,4),(16780,2,5),(17220,2,6),(16342,2,7),(16750,2,8),(16765,2,9),(16879,2,10),(17066,2,11),(16108,2,12),(8916,3,3),(17188,3,4),(17559,3,5),(15981,3,6),(17135,3,7),(17091,3,8),(17154,3,9),(16114,3,10),(16449,3,11),(16739,3,12),(0xbb146,3,48),(8536,4,4),(17120,4,5),(16644,4,6),(16745,4,7),(16887,4,8),(16892,4,9),(16552,4,10),(16765,4,11),(16439,4,12),(8672,5,5),(16240,5,6),(17043,5,7),(17025,5,8),(17034,5,9),(16316,5,10),(16605,5,11),(16683,5,12),(8858,6,6),(16433,6,7),(16613,6,8),(16548,6,9),(17466,6,10),(17255,6,11),(16629,6,12),(8622,7,7),(16998,7,8),(16987,7,9),(16683,7,10),(16650,7,11),(17438,7,12),(8457,8,8),(16955,8,9),(16679,8,10),(16708,8,11),(16936,8,12),(8450,9,9),(16696,9,10),(16747,9,11),(16859,9,12),(8686,10,10),(17113,10,11),(17099,10,12),(8493,11,11),(16716,11,12),(8935,12,12),(0x7a5fb,14,51),(36746,16,51),(0x2e567,17,48),(0x6c7b9,18,48),(0x1f921,19,51),(0x21e44,20,48),(33529,21,51),(99501,22,51),(0x143a19,24,34),(0x1b624,24,47),(0x725ee,24,48),(0xaa4a4,24,49),(56047,24,50),(0x24fbc,24,54),(0x4639f,24,57),(51865,25,34),(0x46c0f,26,48),(0x30021,26,51),(0x35bf4,27,48),(0xb685e,29,36),(0x76d8a,29,48),(0x3cce4,29,56),(0x59657,32,51),(0x39ec4,33,48),(64917,33,51),(0x253847,34,35),(0x294943,34,44),(0x14213e,34,45),(0x2543c1,34,52),(0x27eb87,34,53),(0x96fc0,34,55),(0xc6c10,35,46),(0x1824d1,35,47),(0x65963,35,59),(0x2cf241,36,44),(0x108cd2,36,46),(0xfea6e,36,47),(0x29d766,36,53),(0x10d6d2,36,54),(0x6e3f11,36,56),(0x488aaa,36,57),(0x27da51,36,59),(4677,40,57),(0xb8570,43,48),(0x8d3e7,43,50),(0x8ed67,43,52),(0x2eb22,43,57),(0xd5b8e,44,49),(0xc04c2,44,54),(0x8201e,45,46),(0x44e53,45,59),(0x3c7cf,46,52),(0x32fc0,46,57),(0x1ac42,47,48),(0x1a1555,47,56),(0xd8a42,48,56),(84481,50,50),(0x9a5b2,50,56),(0xf5dc1,50,57),(0x2592e,51,54),(0xbc8e8,51,56),(0x9ebc7,52,52),(0x1e732f,54,56),(0x1973ab,55,56),(0xc623b,55,58),(0x6ba7e,56,56),(0x58689,57,59),(0x18b76f,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(50457,![2,4,1,2,3,-2,-1,-1,-3,-3,-3,2,3]),(40949,![1,-4,1,2,0,0,0,1,-2,-2,2,1,2]),(472,![5,-15,27,8,16,8,6,-21,-1,-1,-10,5,-40]),(41011,![2,-2,-1,-1,2,-4,-1,2,2,2,-2,2,0]),(1036,![17,12,11,-40,-11,-28,38,-16,-12,-12,29,17,-3])]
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
theorem conclusion : AffineWireTree.Solves t14604 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14604

namespace W113Vega13.C00.N14608
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14608
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14608.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4a449e5b2365acbb8,0x110101000112,[.raw 2 0x35ddfd7 8 0x136022404013402]⟩,⟨2,0x1a71ff993508c6bc8,0x100102111100,[.raw 2 0x37df55f 8 0x138020204012b02]⟩,⟨2,0x26202f90afd6e35d8,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x4b117be88e9739064,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13b0137012f012c012b0a012d02]⟩,⟨2,0x2f449357d18d416c4,0x110101012001,[.raw 2 0x35dddfd 10 0x13b012f012d06013702]⟩,⟨2,0x13507bfea27a3c5f0,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020136022404]⟩,⟨2,0x361c630d9c367024,0x1001010102110,[.raw 2 0x1f777d7 10 0x13702013b012f012d06]⟩,⟨2,0x3d013c6658b30dd32,0x120101011000,[.raw 2 0x37ddd7f 25 0x13b0205390a36052d0f2b0a242822021a04180215020e1915]⟩,⟨2,0x983fbbda0268a350,0x110102011000,[.raw 2 0x35dfd7f 14 0x13b020137012f012d012c012b0a]⟩,⟨2,0x9c62d24a8b2b3ae,0x110101012000,[.raw 2 0x35dddff 10 0x13b020137012f012d06]⟩,⟨2,0xdfc31e966bf2bb3c,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,0x3cca6e43f8d71180,0x110210001110,[.raw 2 0x35f7f57 10 0x13302012f012c012b06]⟩,⟨2,0x1517f375d6ee2a0a4,0x110120001110,[.raw 2 0x35dff57 10 0x133020134012c012b06]⟩,⟨2,0xad44886e88a4a7e4,0x1201010111000,[.raw 2 0x1f7757f 12 0x13401330130060136022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14608.length) := [(0x72c877c7782855c38,13,36),(0x779c0c50d4189e7c,13,49),(0x2562265fed97057e8,13,56),(0xa881f29230acccd6c,14,51),(0x382435587f7d9db52,14,54),(0x37ab1dd1d0ac409d0,15,51),(0x4571161763b51f020,15,59),(0x2865cce32f1ae2932,16,59),(0x860bf0c9d3ff63040,17,34),(0x2dbef46805048828c,17,48),(0xda72c87ca1a2c5090,18,34),(0x38912289a19413884,18,58),(0x111522e99e0d2bd080,18,59),(0xf5cb79aa6f454ebc,20,48),(0x19bec331010cfb66f0,22,34),(0x5e1509adde5c63af0,22,48),(0x2070f0517900c52dc,22,51),(0xbf73d5aa83271f3e8,23,34),(0x8abab84b03d28470a,23,59),(0x6310244af07e0ad10,24,34),(0x6a9da0685254a1100,24,36),(0xdad626943cfa8924,24,42),(0x90dab1737080e0412,24,54),(0x1494830d5f3d1c950,24,56),(0xc595e9501df0c7940,24,59),(0x23f807c3e49b7c10,25,29),(0x82cb6bd24f7d3d528,25,36),(0x22c8029d2f450d60c,25,56),(0x6945025bb2481125e,25,59),(0x2f591736b4056f13c,26,26),(0x989124a3a8012fe90,26,47),(0x24c344722fd0bb7bac,26,48),(0xe17a2965e3d8ac420,26,51),(0xfed86c6b4d24ed78,28,34),(0x39965ecabdc1ce220,29,35),(0x4b317b4824c9a796c,29,44),(0xd9258c204d46ca668,29,45),(0x6478de87c489db290,29,48),(0xe07bf310202f1c232,29,54),(0x7069d31daee205530,29,55),(0x81fe8d855f57091d8,29,56),(0x70278fb1ee24e2388,31,34),(0x173710a216decd97e0,33,36),(0x8c61f1f2276eb7df0,33,51),(0x1fbf0c967d040d680,34,39),(0xcd14133e056120be0,34,55),(0x1ce8ffe2f932cf364,36,38),(0x16e59a7aa90ae8f46c,36,45),(0xef8b51c1d48a1af2,39,48),(0x1381a19d415957955,41,59),(0x906ffebd4667467,42,42),(0xa945f88135e97b74,42,43),(0x922681fd6876f46c,42,44),(0x63b51b72a1d75fc5,42,59),(0x16bd063c998e35305c,43,43),(0xbf6fab17561606f6e,43,48),(0xd1a6dde4b3d275bcc,44,44),(0x44f775875f1cae0ba,44,50),(0x1c1b216309297425f,44,54),(0x1583cde8cf517f58a8,45,47),(0x14504e36706b125231,45,54),(0x1a78d335ba58f91542,46,48),(0xa83b9083d027289c,47,48),(0x22cc64fa68d819c23a,47,57),(0x6c2dfd26ed38f716e,47,58),(0x25dc6997654971b86,48,49),(0x5322d1ebefd040d3c,48,55),(0x18a08c321ee6df3e38,49,57),(0x1e593d1ad6033d9368,51,53),(0x13f2fa543e762114fc,51,55),(0x1e2e81aa36681135c,51,57),(0x19cdcb91f398b2785e,52,52),(0xaa1405562d3dbf796,52,58),(0x497839262e8d75035,54,57),(0x1ed34472be0688a3c0,54,58),(0xa98b75b23d284a2d2,55,57),(0xdec89665b5e148aea,56,57),(0x576a0a9be8038e78,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14608 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14608

namespace W113Vega13.C00.N14610
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14610
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14610.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,59520,0x100102111100,[.raw 2 0x37df55f 10 0x13b0138013506012b02]⟩,⟨2,0x18bfc,0x1001010102110,[.raw 2 0x1f777d7 6 0x13702013c02]⟩,⟨2,0x2b30d,0x110101000112,[.raw 2 0x35ddfd7 8 0x136022404013402]⟩,⟨2,44518,0x1001010100112,[.raw 2 0x1f777d7 6 0x13b02013c02]⟩,⟨2,69603,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,43834,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1330130012f06012d02]⟩,⟨2,54396,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020136022404]⟩,⟨2,0x1ddd5,0x110101012001,[.raw 2 0x35dddfd 6 0x13c02013702]⟩,⟨2,0x1a874,0x100120111100,[.raw 2 0x37df55f 10 0x1340133012c06012b02]⟩,⟨2,69863,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,4244,0x1020100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,45821,0x1011010200111,[.raw 2 0x1d77fd5 25 0x53b0539052d052b1422021d021802160215020e1415013802]⟩,⟨2,13311,0x1011012000111,[.raw 2 0x1d77fd5 10 0x13b0135012b06013802]⟩,⟨2,85623,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013b0138013506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14610.length) := [(7301,0,0),(14895,0,1),(14255,0,2),(14740,0,3),(14794,0,4),(14594,0,5),(15221,0,6),(15291,0,7),(15604,0,8),(15521,0,9),(14844,0,10),(14593,0,11),(14504,0,12),(7779,1,1),(14984,1,2),(15051,1,3),(15151,1,4),(14687,1,5),(14658,1,6),(14674,1,7),(14847,1,8),(14952,1,9),(14583,1,10),(14896,1,11),(15351,1,12),(7532,2,2),(14593,2,3),(14643,2,4),(15030,2,5),(15069,2,6),(14646,2,7),(15650,2,8),(15609,2,9),(14783,2,10),(14256,2,11),(14545,2,12),(0x141941,2,34),(0x408872,2,51),(7571,3,3),(14972,3,4),(15157,3,5),(14970,3,6),(15091,3,7),(14813,3,8),(14764,3,9),(14800,3,10),(14741,3,11),(14836,3,12),(0x30b0bf,3,34),(7549,4,4),(14796,4,5),(14993,4,6),(14925,4,7),(15145,4,8),(15012,4,9),(14634,4,10),(14831,4,11),(14722,4,12),(0x40992,4,47),(7880,5,5),(14984,5,6),(14835,5,7),(14743,5,8),(14547,5,9),(14973,5,10),(14590,5,11),(14472,5,12),(7438,6,6),(14914,6,7),(14707,6,8),(14683,6,9),(14998,6,10),(15191,6,11),(14837,6,12),(7657,7,7),(14460,7,8),(14525,7,9),(15225,7,10),(15292,7,11),(15225,7,12),(7211,8,8),(14537,8,9),(15008,8,10),(15599,8,11),(15179,8,12),(7344,9,9),(15081,9,10),(15482,9,11),(15394,9,12),(7611,10,10),(14777,10,11),(14920,10,12),(7306,11,11),(14553,11,12),(7884,12,12),(0x1f918,13,51),(0x198bd,14,51),(0x24ac1,17,51),(30967,18,48),(58464,23,34),(0x12c80a,24,34),(0x10ed8f,24,36),(0x66084,24,47),(0xfb35b,24,48),(0x6b002,24,49),(71659,24,56),(64633,26,34),(0x4a887,26,48),(0x63c53,26,51),(865,27,48),(0x3ae14,27,51),(0x72b44,29,48),(0x272a1,29,51),(0x3a52e,29,55),(0x62540,29,56),(0x38c26,29,59),(0x21362,31,34),(90306,32,36),(54809,33,51),(0x7d1ed,34,36),(0x90b93,34,45),(0x215ea,34,52),(0xde8b9,34,53),(0x120cac,34,57),(71612,36,38),(1525,36,40),(0x2fda4d,36,44),(0xa953f,36,50),(0x9dc7e,36,53),(0xe57cf,36,54),(0xc4276,36,58),(515,42,58),(0x3178f,43,43),(0x59bdb,43,54),(5713,43,59),(0x417cc,44,51),(0x162bfe,44,54),(0x107c4c,45,47),(0xa1e5c,46,56),(0x3b944,47,57),(0x44b70,48,48),(0xb8816,48,51),(0xc8a1b,48,52),(0xf9cf8,48,54),(0x570e8,48,55),(0x14387d,48,56),(0x122df8,48,59),(0x27ee0,50,58),(0x58faa,51,51),(0x364c6,51,53),(0xa285d,51,55),(0xaba72,52,52),(0xa248d,52,56),(0x123cba,53,56),(0x41a52,54,57),(0x9cc00,54,58),(0xb3149,56,57),(0xdb424,57,59),(0xea019,58,60),(0x460f0,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(14888,![1,4,1,1,3,-2,-2,-2,-2,-2,-2,2,2]),(640,![13,40,5,14,27,-16,-15,-19,-16,-16,-25,17,21]),(99002,![2,-1,-1,1,2,2,-3,0,1,1,-2,1,-4]),(258,![36,9,30,10,19,-3,-17,-21,-40,-35,-1,36,23]),(842,![6,-10,-40,21,5,10,6,33,-18,-23,6,6,-5]),(44313,![1,0,-1,-1,-1,-4,0,2,0,2,1,1,4]),(826,![10,5,-14,-12,-5,-40,-2,19,4,18,10,10,40]),(408,![28,-16,-7,-11,17,-25,13,-4,17,6,-7,28,-40])]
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
theorem conclusion : AffineWireTree.Solves t14610 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14610

namespace W113Vega13.C00.N14611
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14611
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14611.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1b39aea8d318608,0x1001010111200,[.raw 2 0x1f7757f 12 0x13c01350134060136022404]⟩,⟨2,0x6b2ada4d13b7b0,0x110101000112,[.raw 2 0x35ddfd7 8 0x136022404013402]⟩,⟨2,0x1bedf81902b4bc8,0x2001010100110,[.raw 2 0x3f777d7 8 0x13c02012e020004]⟩,⟨2,0x28c19e0717dd810,0x1002010100110,[.raw 2 0x1ff77d7 10 0x13c0201350132012f06]⟩,⟨2,0x74d0f608b45140,0x1001010200110,[.raw 2 0x1f77fd7 19 0x13c020534052e052d1e2414230221081c190f]⟩,⟨2,0x231a3fa1df6698,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c0135012f06013202]⟩,⟨2,0x2daa56b69b14050,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x648e06bc168ae8,0x110102001110,[.raw 2 0x35dff57 10 0x131020134012c012b06]⟩,⟨2,0x1f0aa2e14e5470,0x100101211000,[.raw 2 0x37ddd7f 21 0x13802053c053a052d0a22021d0218041602150f11]⟩,⟨2,0xf0128c00474010,0x110101011201,[.raw 2 0x35ddd7d 8 0x135020004013c02]⟩,⟨2,0xefb622d79e600,0x110121011001,[.raw 2 0x35ddd7d 12 0x13501340132022408013c02]⟩,⟨2,0x16d396ad72be670,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020136022404]⟩,⟨2,0x8994455adff9c8,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,0x1f53eb6f5f5e788,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13c01350134022408013202]⟩,⟨2,0x2d551dbfce5300,0x1011010200111,[.raw 2 0x1d77fd5 21 0x53c053a052d0a22021d0218041602150f11013802]⟩,⟨2,0xf11ebcbe702b0,0x1211010000111,[.raw 2 0x1d77fd5 14 0x13c013a0136013401330a013802]⟩,⟨2,0x1e25dc8742af030,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13c01380135012f012b0a012d02]⟩,⟨2,0x16717ed03a624e8,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135022204]⟩,⟨2,0x14a4fb3ca891dd0,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013b0138013506]⟩,⟨2,0x1822d16b358498,0x111021000011,[.raw 2 0x357dff5 12 0x13202013c01350134022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14611.length) := [(0xa3ca8627acf9e98,4,47),(0x8ecd2ddd5745b0,13,46),(0x6ff0a60cc782c0,13,48),(0x8e846c88f424570,14,34),(0x6a4f14423db3e00,14,51),(0x25efd1bf0444e30,14,60),(0x1d9dd6b8c415b58,15,47),(0x18ce967ee0a4b28,15,54),(0x2ea995a5808aff0,17,34),(0x30c3b683bb42448,17,60),(0x1e646d3ccd564d8,19,46),(0x68883b6eff1a90,22,32),(0xc08fcb78186d40,22,34),(0x32ae8f948fda1f8,22,51),(0x30a315261d0808,22,58),(0x125aaf8d12a15610,24,34),(0xbac76eb11e90810,24,36),(0xec40cd4538ac8,24,60),(0x4629a9a3535d20,25,29),(0x133d8b93cd9b1f8,25,46),(0x2fd0bfd642842a0,25,47),(0x10af218ec82c050,25,51),(0x90fdd30d118a658,25,54),(0x18ee4f888a0c2fc,26,26),(0xfa3395bbc0020,26,29),(0x6183f55b8301ae0,26,34),(0x12da6f264aa899f0,26,46),(0x4dea888144be588,26,51),(0x374556d51bb10bc,26,52),(0x5f1cd52224bd0c8,26,60),(0x290deb8acae0548,27,60),(0x44299d7634a4f0,29,29),(0x40f5101142991f8,29,46),(0x22e9f3a7630dfd8,29,48),(0x5579ead5be9fcd8,29,56),(0x5714d8dda12f2b0,31,34),(0x71db34d03bfbee0,31,36),(0x38b7a13d0fabd0,31,58),(0x16d4a8292470ae0,32,32),(0xf9eaf7aab3a5c40,32,34),(0x10ea6118891a7c20,32,36),(0x37295802bd76b0,33,33),(0xc9215dc1b50838,33,46),(0x49d4f0c89aa128,33,58),(0x3061862de44ec918,34,52),(0x1125e3db9bede3d8,34,53),(0xcd4aa3b04d1a428,36,53),(0x939c61efa4dc84,38,43),(0x8a05cca18455a0,38,56),(0x2f00d532ee80b0,38,60),(0x2c3166cdd93670,39,60),(0xd6060c60250a1,40,40),(0x29b5d3e4f46e0c8,43,43),(0x13a16410d6d19ac,43,50),(0x639bb6df42bde20,44,47),(0x8e32d1e2b4821ac,45,47),(0xc5c2b15f3e27538,45,51),(0xe5ed25fe05bc4d8,45,54),(0x7dabde61ad403b4,45,58),(0x13ce3a00c832e65c,46,46),(0x6690ed768ee1688,46,49),(0xc3ec7c9b6e1b83c,47,52),(0x2cfe48f4011e960,47,57),(0x11f4fa98e9f4c30,48,48),(0x7ea2c22b83299e0,48,52),(0x243c384abec604c,48,54),(0xa6bd6ebf5c7f9c4,48,55),(0x3e24880dcb15a13,52,52),(0x11fca0673998b9b8,53,56),(0x1bb68d694d967c4,54,56),(0x771ac12657a4468,54,58),(0x14cc82bd38cc4d50,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t14611 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14611

namespace W113Vega13.C00.N14612
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14612
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14612.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3d8ca,0x110101000112,[.raw 2 0x35ddfd7 8 0x136022404013402]⟩,⟨2,0x25d57,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,0x42630,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020136022404]⟩,⟨2,83525,0x100102111100,[.raw 2 0x37df55f 17 0x13801370135012f012d012c020d012b02]⟩,⟨2,42428,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13a012f012e012c012b0a012d02]⟩,⟨2,61061,0x1020100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,26992,0x1011010200111,[.raw 2 0x1d77fd5 25 0x5390a36052d0f2b0a242822021a04180215020e1915013802]⟩,⟨2,54640,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135022204]⟩,⟨2,17877,0x1011021000011,[.raw 2 0x1d7dff5 10 0x12b0201340133012c06]⟩,⟨2,23024,0x1011012000011,[.raw 2 0x1d77ff5 17 0x12b02013801370135012f012d012c020d]⟩,⟨2,11460,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14612.length) := [(1409,0,0),(2012,0,1),(1793,0,2),(2226,0,3),(2355,0,4),(2246,0,5),(2429,0,6),(3048,0,7),(2829,0,8),(2896,0,9),(2445,0,10),(2105,0,11),(2561,0,12),(0x13d586,0,58),(1199,1,1),(2269,1,2),(1872,1,3),(1921,1,4),(2054,1,5),(2513,1,6),(3122,1,7),(2991,1,8),(2938,1,9),(2417,1,10),(2537,1,11),(2569,1,12),(1421,2,2),(1107,2,3),(1598,2,4),(1434,2,5),(2561,2,6),(3271,2,7),(3673,2,8),(3512,2,9),(2080,2,10),(3240,2,11),(2324,2,12),(1493,3,3),(2335,3,4),(2819,3,5),(2556,3,6),(3390,3,7),(2743,3,8),(2748,3,9),(2357,3,10),(1375,3,11),(2377,3,12),(0x46451,3,36),(0x1b41d7,3,48),(1094,4,4),(2377,4,5),(2538,4,6),(3285,4,7),(3015,4,8),(2964,4,9),(2346,4,10),(1896,4,11),(2420,4,12),(0x3b1e25,4,34),(0x1b30f8,4,46),(0x9de6a,4,47),(0xc1e3a,4,49),(0xe8d55,4,54),(0xce754,4,56),(0x57fd9,4,58),(1417,5,5),(2570,5,6),(3033,5,7),(2638,5,8),(2539,5,9),(2491,5,10),(1545,5,11),(2404,5,12),(1220,6,6),(2224,6,7),(2299,6,8),(2240,6,9),(2488,6,10),(2442,6,11),(2411,6,12),(495,7,7),(1029,7,8),(1286,7,9),(2671,7,10),(2695,7,11),(2529,7,12),(796,8,8),(1673,8,9),(2475,8,10),(3120,8,11),(2293,8,12),(902,9,9),(2448,9,10),(3113,9,11),(2388,9,12),(1314,10,10),(2150,10,11),(2588,10,12),(1748,11,11),(2410,11,12),(1357,12,12),(0x1e461,13,46),(0x55e0e,13,47),(0x33eb7,13,58),(0x2abf8,15,34),(0x2ba2d,15,46),(0x587bb,15,58),(0x5c049,17,36),(0x1aae7f,24,34),(0x112b4f,24,36),(0x1b505,24,46),(0x472f5,24,47),(0x54858,24,48),(0x5cc8d,24,49),(0x122fca,24,54),(0x8ad8e,25,34),(0x33df0,25,46),(0x25af9,25,47),(29303,25,48),(0x4bb9c,26,34),(56891,26,48),(47310,26,58),(0x26508,28,36),(0x2d0c8,29,35),(0x46eb8,29,54),(0x40ed1,29,56),(0x91396,32,34),(60393,32,36),(0x1deda,32,46),(0x4835e,32,48),(0x22d85,33,36),(0x60dae,33,48),(0x95894,34,44),(0x196ccd,34,45),(0x49224a,34,52),(0x110d79,34,53),(0xbc709,34,57),(0x844e9,34,58),(0x2651f7,36,47),(0x5c3e7d,36,51),(0x43aac6,36,52),(0x30c963,36,53),(0x21f2c2,36,57),(0x1cfec5,36,58),(0xcc444,45,46),(0x109ff5,45,47),(0x2ad69,45,58),(0x49e626,46,52),(0xd192c,46,57),(0x17092d,47,48),(77157,47,52),(0x11bcf5,47,57),(0x547e3,48,52),(56106,48,56),(91711,48,58),(0x4f38c,49,57),(0xa1f83,51,53),(0x2efccb,51,54),(83116,51,56),(0x7bb00,51,57),(0x578699,52,58),(0x697e2,56,57),(0x15d1db,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(893,![14,17,27,18,20,12,-5,-40,-32,-28,5,11,0]),(283,![2,-5,-39,27,8,26,3,7,-14,-15,12,-40,6]),(57635,![0,0,3,0,1,1,-1,-4,0,0,1,0,-2]),(1619,![23,-35,-23,40,24,21,-2,0,6,6,-19,-30,-28]),(6952,![40,-9,-7,-23,9,-10,-1,-7,2,2,13,-2,12]),(92412,![2,3,-1,2,2,1,0,-4,-3,-1,1,0,-2]),(10022,![1,3,3,-2,-1,-2,-1,-2,-1,1,0,1,4]),(1668,![40,-2,-32,27,12,-15,-19,34,-30,15,-7,2,34])]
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
theorem conclusion : AffineWireTree.Solves t14612 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14612

namespace W113Vega13.C00.N14614
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14614
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14614.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2d6ba,0x110101000112,[.raw 2 0x35ddfd7 8 0x136022404013402]⟩,⟨2,0x2e5cb,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020136022404]⟩,⟨2,30030,0x110102011100,[.raw 2 0x35dfd5f 19 0x1350201390137012f012c022b02240223020f]⟩,⟨2,62778,0x100102111100,[.raw 2 0x37df55f 17 0x13801370135012f012d012c020d012b02]⟩,⟨2,49490,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x19bde,0x1011012000011,[.raw 2 0x1d77ff5 17 0x12b02013801370135012f012d012c020d]⟩,⟨2,67553,0x1011021000011,[.raw 2 0x1d7dff5 10 0x12b0201340133012c06]⟩,⟨2,69927,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013802]⟩,⟨2,0x2e3a5,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,9515,0x2001010101110,[.raw 2 0x3f77757 6 0x13702013a02]⟩,⟨2,39979,0x2110101010001,[.raw 2 0x35dddfd 6 0x13a02013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14614.length) := [(3688,0,0),(7954,0,1),(7545,0,2),(7687,0,3),(7848,0,4),(7923,0,5),(7633,0,6),(7447,0,7),(7258,0,8),(7514,0,9),(7461,0,10),(7667,0,11),(7144,0,12),(3065,1,1),(8544,1,2),(6092,1,3),(6632,1,4),(7578,1,5),(7527,1,6),(7752,1,7),(9132,1,8),(8258,1,9),(7507,1,10),(7705,1,11),(7427,1,12),(2763,2,2),(9238,2,3),(8351,2,4),(7567,2,5),(7588,2,6),(8594,2,7),(6532,2,8),(6980,2,9),(8309,2,10),(6642,2,11),(7713,2,12),(0x77ff5,2,51),(2666,3,3),(6235,3,4),(7513,3,5),(7810,3,6),(7294,3,7),(9548,3,8),(8164,3,9),(7357,3,10),(8032,3,11),(7913,3,12),(3189,4,4),(7143,4,5),(7565,4,6),(7801,4,7),(8942,4,8),(7998,4,9),(7567,4,10),(7785,4,11),(8794,4,12),(0x617aaa,4,34),(0x100755,4,47),(0x1af5f4,4,49),(3608,5,5),(7380,5,6),(7873,5,7),(7544,5,8),(7800,5,9),(7795,5,10),(7692,5,11),(8458,5,12),(3668,6,6),(7790,6,7),(7833,6,8),(7619,6,9),(7298,6,10),(7542,6,11),(8329,6,12),(3307,7,7),(7268,7,8),(7708,7,9),(7251,7,10),(8288,7,11),(6823,7,12),(2941,8,8),(6750,8,9),(7799,8,10),(7441,8,11),(7643,8,12),(3722,9,9),(7857,9,10),(7497,9,11),(7183,9,12),(3447,10,10),(7998,10,11),(7620,10,12),(3521,11,11),(7393,11,12),(2484,12,12),(0x4e1ec,13,47),(0x4772e,13,57),(30827,14,29),(0x9991a,14,51),(15501,18,29),(0x19681,22,51),(0x111e16,24,34),(0xcc7fe,24,36),(0x4baf1,24,46),(0x87ae6,24,47),(92107,24,48),(0x92629,24,49),(25408,24,51),(0x48750,24,56),(0x85ffb,24,57),(0x39812,25,34),(0x23d71,25,46),(0xc4e92,26,34),(0x1ca66,26,57),(8481,29,31),(5670,29,32),(0x40459,29,44),(48745,29,45),(0x5acc1,29,49),(72303,29,53),(38593,29,54),(8410,29,57),(0x53cb0,29,58),(8517,31,51),(64376,32,36),(0x265f8,32,46),(0x227fd,32,51),(0x1ed74,33,46),(0x28f09,33,48),(0x2145b8,34,52),(0x36198e,34,53),(0x19f71b,34,56),(0xd0b2f,34,57),(0x2c8ce1,36,46),(0x6727f,36,48),(0x235de6,36,51),(0xcb7bc,36,53),(0x3b9a21,36,54),(0x15dda8,43,57),(0x2ef11,43,58),(0x4c216,44,49),(0x4b464,45,46),(0xee0c4,45,47),(0x9383d,45,51),(0x1d5342,46,52),(0x6465a,46,53),(0x6b644,46,57),(0x6c5ec,47,48),(0x3a259,47,57),(75708,48,49),(0x2fd07,48,55),(0x3f832,49,58),(0x202a6,51,51),(12228,51,53),(0x7ce9d,51,54),(34975,51,58),(0x4c476,52,57),(9375,53,56),(91059,54,57),(0x21146,54,58),(0x4e5be,56,56),(0xbb957,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(375,![7,-20,32,-38,-35,-14,-7,-2,28,15,-9,15,40]),(984,![13,16,11,40,19,-14,-16,-16,-34,6,-13,19,13]),(43077,![0,1,3,-3,-1,-3,-1,-1,2,2,-1,0,4]),(924,![10,2,-40,20,-8,-19,-5,34,-1,-6,20,-22,40]),(567,![3,3,3,-4,0,-21,40,-27,-13,-18,39,5,2]),(616,![11,-40,15,-24,-11,1,4,4,37,12,5,-5,-25]),(0x2a8d9,![0,1,2,-4,-1,-2,0,0,0,1,1,1,3]),(315,![11,15,10,-14,-10,31,-40,13,-35,39,-18,21,-39]),(0x3ac9d,![2,0,0,0,-1,3,-4,1,2,-2,1,-3,2])]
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
theorem conclusion : AffineWireTree.Solves t14614 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14614

namespace W113Vega13.C00.N14615
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14615
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14615.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x29d56,0x110101000112,[.raw 2 0x35ddfd7 8 0x136022404013402]⟩,⟨2,43719,0x1011021000011,[.raw 2 0x1d7dff5 10 0x12b0201340133012c06]⟩,⟨2,10276,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135022204]⟩,⟨2,0x30367,0x1011012000011,[.raw 2 0x1d77ff5 17 0x12b02013801370135012f012d012c020d]⟩,⟨2,62589,0x1001210111000,[.raw 2 0x1f7757f 27 0x53a0539053805340a2e0a2b0a241422021d081814150136022404]⟩,⟨2,0x3446f,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020136022404]⟩,⟨2,38548,0x100102111100,[.raw 2 0x37df55f 17 0x13801370135012f012d012c020d012b02]⟩,⟨2,49341,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x2f73d,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,18204,0x1110101012001,[.raw 2 0x15dddfd 10 0x12f012e012d06013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14615.length) := [(22205,0,0),(45899,0,1),(46343,0,2),(44172,0,3),(45072,0,4),(44859,0,5),(44875,0,6),(44983,0,7),(46601,0,8),(46582,0,9),(44781,0,10),(46353,0,11),(46331,0,12),(23382,1,1),(46074,1,2),(45867,1,3),(46359,1,4),(45342,1,5),(45324,1,6),(44450,1,7),(44644,1,8),(44619,1,9),(44474,1,10),(46034,1,11),(45944,1,12),(22451,2,2),(46529,2,3),(45719,2,4),(45483,2,5),(45503,2,6),(45817,2,7),(44370,2,8),(44377,2,9),(45504,2,10),(45194,2,11),(45975,2,12),(22066,3,3),(45132,3,4),(44814,3,5),(44746,3,6),(44934,3,7),(46787,3,8),(46770,3,9),(44601,3,10),(46421,3,11),(46478,3,12),(22570,4,4),(44802,4,5),(44750,4,6),(45619,4,7),(45765,4,8),(45786,4,9),(44889,4,10),(46007,4,11),(47087,4,12),(0x69480a,4,34),(0x5c65a0,4,46),(0x208c53,4,47),(0x208a0d,4,54),(0xd18cc,4,57),(0x26f575,4,58),(22538,5,5),(45111,5,6),(45866,5,7),(46266,5,8),(46249,5,9),(45539,5,10),(45665,5,11),(46116,5,12),(22527,6,6),(45939,6,7),(46250,6,8),(46259,6,9),(45531,6,10),(45681,6,11),(46177,6,12),(22477,7,7),(46096,7,8),(46047,7,9),(45666,7,10),(45358,7,11),(43996,7,12),(22157,8,8),(44367,8,9),(46455,8,10),(44316,8,11),(44130,8,12),(22160,9,9),(46534,9,10),(44339,9,11),(44063,9,12),(22949,10,10),(45374,10,11),(44930,10,12),(0x32b345,10,36),(22635,11,11),(45480,11,12),(22026,12,12),(66239,15,58),(0xc9281,24,34),(0x13a3d0,24,36),(3190,24,42),(0x576f4,24,43),(0x5f039,24,47),(0x3f064,24,51),(0x61261,24,54),(0x98373,24,57),(0x9e3e4,24,58),(0x24f1a,25,34),(70187,25,46),(0x1dff8,25,47),(0x32a2f,25,58),(0x6ea99,26,34),(0x20a67,26,54),(0x1d822,26,57),(36001,26,58),(37091,29,33),(0xe5969,29,35),(0x13bb19,29,36),(0x291b2,29,48),(58879,29,49),(0x3ba30,29,54),(0x1f6d7,29,56),(0x2386d,29,57),(0x107450,32,36),(53147,32,48),(71653,32,58),(0x13ea13,34,35),(0x366dbb,34,36),(0x1b85da,34,44),(0x1c9c82,34,45),(0x57f985,34,52),(0x22ee73,34,53),(0x224dae,34,58),(0xd2c14,35,46),(0x4276fd,35,58),(0x177fca,36,46),(0x27914,36,47),(0xc1321,36,51),(5449,36,53),(0x197d30,36,54),(0x1825ea,36,58),(0x2d3f8,43,48),(0x1242fd,43,57),(0xb499b,44,46),(0x8db62,44,47),(0xa54c8,45,47),(0x87dd5,45,57),(0x2ce73d,46,52),(0x29882,46,53),(0xec344,46,56),(0x1a5dbc,46,58),(0x818d4,47,48),(0xd4e0c,47,52),(0x49ee0,48,52),(0x1fee0,48,53),(0x7d119,48,54),(0x2991f,51,51),(0x2fda2,51,53),(0x1b6f84,51,54),(0xa362a,52,57),(0xd9707,52,58),(0x372e6,53,57),(0x3b48c,54,57),(0xe5d6f,56,58),(0x46c70,57,57),(0x29165,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(50457,![1,4,2,1,2,-1,-1,-2,-2,-2,-3,2,3]),(197,![8,40,16,9,19,-9,-9,-22,-19,-19,-28,18,26]),(856,![35,-6,-20,40,20,20,20,3,-40,-40,14,-23,-31]),(85336,![1,1,-2,1,-2,-1,-1,4,-1,-1,1,-1,4]),(3261,![9,10,-25,11,-22,-12,-12,36,-6,-6,12,-7,40])]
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
theorem conclusion : AffineWireTree.Solves t14615 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14615

namespace W113Vega13.C00.N14617
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14617
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14617.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x85d06e375726bbb2,0x110101000112,[.raw 2 0x35ddfd7 8 0x136022404013402]⟩,⟨2,0x1421b5c44120dc2,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020136022404]⟩,⟨2,0x546d86b67a17c250,0x1001020111001,[.raw 2 0x1f7f57d 10 0x134020133012c012b06]⟩,⟨2,0x858c959b24c3a294,0x1001010111200,[.raw 2 0x1f7757f 12 0x13801340131060136022404]⟩,⟨2,0x16ca7f77969b3c3c,0x1001012110001,[.raw 2 0x1f775fd 10 0x134012c012b06013102]⟩,⟨2,0x70bb58360fde66f2,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x2584b9835bbc8596,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0xf14290a3aa8585e,0x110102001110,[.raw 2 0x35dff57 10 0x131020134012c012b06]⟩,⟨2,0x75597dd71d4f863e,0x110101001210,[.raw 2 0x35ddf77 10 0x131020138012f012d06]⟩,⟨2,0x89365a768a6ee66e,0x110101020001,[.raw 2 0x35ddffd 12 0x13702013801340131020108]⟩,⟨2,0xbf995e33bae2ffc8,0x120101010001,[.raw 2 0x37dddfd 16 0x13702013801330131012f012b02230c]⟩,⟨2,0x227eed7712cd5fa4,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1380131012f06012d02]⟩,⟨2,0x13d1d57a906d767e,0x100102111100,[.raw 2 0x37df55f 10 0x1340131012c06012b02]⟩,⟨2,0x34e252d504930b0a,0x110210001110,[.raw 2 0x35f7f57 10 0x13302012f012c012b06]⟩,⟨2,0x4c61d30a89bfab56,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x12f012c012b06013302]⟩,⟨2,0x1bf7943ecfbe5e6,0x1001021110001,[.raw 2 0x1f7d5fd 10 0x134012c012b06013302]⟩,⟨2,0x4a0623ac27d52338,0x1021010101110,[.raw 2 0x1f77757 16 0x13801330131012f012b02230c013702]⟩,⟨2,0x5324abe2be9b7c,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1330130012f06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14617.length) := [(0x16df44639876564bc,0,22),(0x9a01689ad345d04f0,0,46),(0x1de88cc489c10bd2c,11,22),(0x16ac32579d5c415e6,11,46),(0xe30f3c4d5e34cf08,12,14),(0x209de191defc980dc,12,26),(0x125ea86b38956fdb8,12,33),(0x69db8b01242d05eec,12,45),(0x684899ce09efc686,12,54),(0x138362caeaf579884,14,34),(0x4a0c71ee663dd71e,14,45),(0x862d6317f0bdd8a4,14,54),(0xa8651673c053072a,15,51),(0x78d1519f78b7f3e6,16,54),(0x224045034b688c6f0,17,34),(0x103fd9be2a2926d0,17,55),(0xe2b533bc3e909130,18,46),(0x97d57c483f52a8c0,18,55),(0xef4466244e085e96,19,48),(0x4f83d09d09db663c,19,54),(0x59fdaf1535540712,21,51),(0x360127f7d00593810,22,34),(0x16621d5c5a5fa1468,22,36),(0x1237e394c1db76c82,22,47),(0x8b541215d4270534,23,34),(0x2ccc15e23f3c0700,24,24),(0x1e8835928973e048,24,29),(0xc14668078e98f2e,24,39),(0x1178da9fd1b41eb38,24,48),(0x35d918725941c0f6,24,50),(0xe90808bf28453544,24,55),(0x5f1b637b3d28d66a,25,48),(0x25685f3f0105602c,26,34),(0xba3eb5757b1e2a18,26,36),(0x34449b60589b8ecc,26,45),(0x5061c59dcbcad3bd4,26,48),(0x27cf7bfce17a4191c,26,51),(0x28a096b810639e922,26,54),(0x166c66bcfe6ce5496,28,55),(0x1cad1a8b2d84b9c0,29,44),(0x11a8616653e4229e8,29,48),(0xf947e27d526e5c14,29,55),(0x7c8f9d33ccd8875a,29,56),(0x23a678d2cce098a90,31,34),(0x1c949b9458e399aee,32,48),(0x61d71c2337d10416,32,51),(0x198ccb286f12cd5d0,33,36),(0x116759bca433f788,33,49),(0xa7e235b4613bdea,34,38),(0x833655950f8bdd2,34,39),(0x1cccbbe168e493d36,36,49),(0x5ed7fa152ae45367e,36,53),(0xfaab0638448395,38,48),(0x6078de56aaef494,39,39),(0xb45d0555862ec79,39,43),(0x83d14f2a590770b,39,50),(0x685360ec438af465,39,55),(0x128fabb121dd8bd6,40,55),(0x22deaa5da1b8c215,41,48),(0xecbe28ee94fc843,42,43),(0x333fec2dd2f5b068,42,56),(0x2a44d3b052e42dc51,43,50),(0x5affb68de3d91a395,44,51),(0x20f4c8c0be9ccb4e,45,45),(0x18bebc66b87605a77,45,51),(0x1622f98f5b2c3c502,46,46),(0x206bf5304ce816c7e,46,47),(0x2f94e74e491115dc,46,52),(0xceba077de424e86bd,47,56),(0xbe8a9b416d26f59b,48,56),(0x438e1b4c114305a18,51,52),(0x2c5d276d9ff34742b,51,56),(0x689fbed29bdc46db8,52,52),(0x375b852e690261c54,54,55)]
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
theorem conclusion : AffineWireTree.Solves t14617 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14617

namespace W113Vega13.C00.N14620
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14620
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14620.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xc41982a559e518357476,0x110101000112,[.raw 2 0x35ddfd7 8 0x136022404013402]⟩,⟨2,0xf4886a05a8b63f087498,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020136022404]⟩,⟨2,0x113d1828abb15dd0ceb34,0x110101021000,[.raw 2 0x35ddf7f 25 0x13a020a390536052c1422021b061a041904180213020e1e15]⟩,⟨2,0xd7348779c4782f9e301c,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x4c8de9bf00a8659e762c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x18608c878c49b66653654,0x120101011000,[.raw 2 0x37ddd7f 25 0x13a021439053605320530012a2822041d06180e1608154615]⟩,⟨2,0x3c0af6da4eb802239dd2,0x110102001110,[.raw 2 0x35dff57 10 0x131020134012c012b06]⟩,⟨2,0x1318d4e421a758b1a4846,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1330130012f06012d02]⟩,⟨2,0xe0957b32be851b816194,0x110210001110,[.raw 2 0x35f7f57 10 0x13302012f012c012b06]⟩,⟨2,0x8a1da8233001b3cafac8,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135022204]⟩,⟨2,0x2e47001574d0c60b05b8,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0x14bd99ce426a7200589e,0x1021010100111,[.raw 2 0x1f777d5 25 0x1439053605320530012a2822041d06180e1608154615013a02]⟩,⟨2,0x61fd4fa04212637a132,0x211010001111,[.raw 2 0x3d77f55 12 0x13601340133060130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14620.length) := [(0x267be2625ae08c7db79c2,13,48),(0x5d5af112b3fe0395a08a,13,56),(0x1136ec8007b6ce45c0a4,14,14),(0x16f8f33cea7b31a843cfe,14,47),(0xde4d8d595730a104245a,14,51),(0x1c433e7ab54c7bd5758e4,14,55),(0x36509453007ba9564b66,15,47),(0xa5e9c35315447f159792,15,51),(0x16fbe2441e1a1dfee32fa,15,56),(0x9b505974991612a13148,16,48),(0x1256490ecaab783fef036,16,49),(0xfff2aae48ee4375e8738,17,36),(0x3ab9d43cde43e07dbbaa0,17,47),(0x12f2fab89d842195cf562,17,48),(0x1cb9b3deac7d44449a1c6,17,57),(0x325a5c0f8dc846bccc690,18,34),(0x302328c0f9e4f2668f4c,18,47),(0x1dd3900996dee45a8322c,18,55),(0x35ed385a80ba48363aec,19,48),(0x14dd175d54796ef401404,19,54),(0xb695c87130689a11ef18,20,35),(0xbc991f9004385957526,20,44),(0x12bdd3925b2daf6b60926,20,48),(0x1e1cdb2c3e608fafd04ec,20,58),(0x28cae9e2722b7da3aec3a,22,47),(0x2848aebc301d5d0984596,22,51),(0x25bcab065fd0ace9ed3c8,23,34),(0x42a9445829e54cec5e58,24,24),(0x2e7ff35c0c1571386af4,24,32),(0x3c8202562b08ef6ea75a,24,42),(0x42b74f15374cad958988,24,54),(0x16216aba1ada991e272b4,24,55),(0x477e4a6d575933968582,24,57),(0x24f885dca32299363600,25,35),(0x7ed4129fc6eaa873c24de,26,48),(0x84168f1f22dcac5d07f92,26,51),(0x2aa04a52f88638c9fb66,26,56),(0x28ffc37471c381e5fdff0,26,57),(0x1ee51b4c5f10594d7b580,27,36),(0xced3889a5a9466526a0a,28,58),(0x40840d55b4f733236348c,29,44),(0x207d1e80b73c446642c4a,29,49),(0x10d46a537b71557e247d0,29,54),(0x191f48fd589b2a771ff04,31,34),(0x3ab0fc30fbd72f86ab422,31,51),(0x3908eed51599399bbf070,32,34),(0x3bd8b0737618bf7805e20,32,36),(0xc246fa4cb319b6d1611c,32,58),(0x238905c0f07f7a81605a2,33,48),(0xaf16505d3d89733b9540,33,51),(0x10fbe88b1aa4824a3a2bc,34,39),(0x13c47f307bd36439753bb2,34,52),(0xcc43d719496311b589c,36,38),(0x2b11a33ec84c09e9cc6c,36,42),(0x4edc6381e2b398ba529,38,58),(0x2b82a3655dbdcb31bff,39,39),(0x5ef434726c6b7f0aa4d2,39,48),(0x12737f879f2ba511ce14,39,58),(0x36c51320263b05c2503e,40,58),(0x1b0c7aab94f168dea6ed,41,56),(0x26e0f10f138e2601b5ec,41,58),(0xd6595c8198597a531c,42,42),(0x5f64c9fbd2d8b73122f6,42,43),(0x43719031bb198e0d6c9d,42,54),(0x153f4f42fc72244908dcd,43,43),(0x34fc3a19586df54bbe2cc,43,50),(0x2b767e8ad0dc5a8f4499d,44,44),(0x540d3a66de1d600356318,44,49),(0x348765735779c7cc09570,45,51),(0x15436b21572ffc0f4e49,46,46),(0x83b6494b99a134e0d277,46,48),(0x86b7edffeef364770bdca,47,52),(0x13cf9c6af6a958b718a93,47,57),(0x4491368fd196d9c55c672,49,57),(0x398bec7edbfd758d713ba,51,53),(0x1cfe6abd29c0ab4f7610b,51,57),(0x2284b4ae7b240326d0eb2,52,52),(0x78f91bb47bccdb02bd70f,56,57),(0x3a33df3c47b31d79bbad3,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14620 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14620

namespace W113Vega13.C00.N14621
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14621
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14621.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xaa751c5d05d789a80c,0x110101010002,[.raw 2 0x35dddff 10 0x13702013a0134013106]⟩,⟨2,0x3af1d0890af10efbfa,0x110101000112,[.raw 2 0x35ddfd7 10 0x13a0137013106013402]⟩,⟨2,0x2c21414825890e33c0,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x7afa812f9652a4e5a2,0x1001010111002,[.raw 2 0x1f7757f 10 0x13402013a0137013106]⟩,⟨2,0x91714b335eb79996ce,0x110201010001,[.raw 2 0x35fddfd 21 0x137020a3a0a380533053105300219061802140f11]⟩,⟨2,0x5a9cffa4148d9b2e08,0x1001020111001,[.raw 2 0x1f7f57d 10 0x134020133012c012b06]⟩,⟨2,0x24d0373ce3ddf17a5a,0x110101011200,[.raw 2 0x35ddd7f 6 0x13502013a02]⟩,⟨2,0x8e7eeffeb60e829266,0x110201001011,[.raw 2 0x35fdf75 27 0x138020f3a05390f370a330a300f2c0f2b0a22021d101802142317]⟩,⟨2,0x4488ea224af10a095e,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x226e0ac3120c930194,0x1001012110001,[.raw 2 0x1f775fd 10 0x134012c012b06013102]⟩,⟨2,0x3b630f0f527bb6823c,0x110102001110,[.raw 2 0x35dff57 10 0x131020134012c012b06]⟩,⟨2,0xcc39868bbf3e143b4,0x1001010101112,[.raw 2 0x1f77757 10 0x13a0134013106013702]⟩,⟨2,0x1a8170723d7ab26854,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135022204]⟩,⟨2,0x39428671e83833a9e8,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0xa9826201de39c1f96,0x211010001111,[.raw 2 0x3d77f55 12 0x13601340133060130022404]⟩,⟨2,0x586a96cdc4a22af1a,0x100120111100,[.raw 2 0x37df55f 10 0x1340133012c06012b02]⟩,⟨2,0xd393b7c22b0e9d5d8,0x110210001110,[.raw 2 0x35f7f57 10 0x13302012f012c012b06]⟩,⟨2,0x271f4f042429964330,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1330130012f06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14621.length) := [(0x2148a047a0e979a6928,13,56),(0xeee4df79901646a3e2,13,58),(0x175fce4579f21aea874,14,51),(0x16de7780e043fe48d4,14,54),(0x1d20f99a81e3a0d26d6,14,55),(0x88e58d4f099f5fb542,14,57),(0x18d26d8b61f0ecffa,15,51),(0xcd261963ec26cbfc2c,16,35),(0x76d54a6ead93cb67fe,16,52),(0x17a9103bbd64603f26c,17,48),(0xf6cbfae534b564ff86,17,51),(0xac0d89c5e6f55f0a38,17,54),(0x1b37198cd25a1923da,18,48),(0x11a0f995c3a4cec2394,18,51),(0x24ea7795a00ab628096,18,55),(0x162ce41e3295eec27d0,18,57),(0x229339f2d5fd9b2a2a,19,48),(0x604d1efde5d219f190,19,54),(0x793013b23796877e8,20,24),(0x67828018a0fefbb874,20,44),(0x18158706be6a0432d6,20,48),(0x1302fe5f06d0a03c9c,22,34),(0x12d722b98a84903dfe4,22,51),(0x1f0b4bc607760b21092,22,52),(0xe919266b16aeacf43c,22,58),(0x12dfdcd0757a564ca3c,23,48),(0x2b98189fc04942a2a4,23,51),(0x71b556fd58718f0364,24,24),(0x9c8710250299e2eec,24,38),(0xe88f452744b71efc2,24,39),(0x136ea836f2763d5dac,24,42),(0x1e8a4ad06ddd14351ec,24,55),(0x93704143e3dcf40472,25,56),(0x615655b2bf525ab0ef6,26,48),(0x1b1951217c027fc8a2e,26,51),(0xb1b843358cc11e15e6,26,57),(0xeb83601c0243c4da5c,27,55),(0xbf94320d94ed15ccf8,28,48),(0x13e40a1e1f5c04d7af6,29,44),(0x62366cba0160240e5c,29,58),(0x20b49aa2f4405edc848,31,34),(0x10ec521873030128ab2,31,51),(0x10822abadf3a90c5c0c,32,34),(0x856999f97b9b8e81b0,32,36),(0x17abda2df747b5aac02,32,56),(0x6e36978d3ea0bcf9a,33,48),(0xb2b14c7981b42aaf02,33,49),(0x1388900fca8f68d5a4,34,38),(0x29feb4309503e8ffda,34,39),(0x2ac619c42797817116,35,39),(0x26fe9af359caa1d2e0,36,38),(0x3893971b3a7ece072,39,39),(0x12cf81f379b565c4ac,39,48),(0x14b7336d3a3d0e4532,39,55),(0xb046c738b13e2d172,40,55),(0x1d4d92d2cf4454817c,41,48),(0x36421fe6859448c32e,42,43),(0x2004a27085046058c5,42,48),(0x19b54aefcd3e7e6be2,42,50),(0x232dc594c5bc7ba0d4,42,55),(0xae2ea2425b08331b6e,43,43),(0x147711c763930111029,43,50),(0x87551088a3454f1f42,44,49),(0x34c9716e9aace91bb7,44,54),(0xc879b40273924a104c,46,46),(0x829ab08f5839668f57,46,47),(0x34b4a67779835244029,49,57),(0x77b8ad4a0d7750fa80,51,58),(0x422a8a9b87059035390,52,52),(0x1dbe84b4b088370846e,53,58),(0x440bd770fdf52a8579,54,57),(0x26d60de6b626356089e,54,58),(0x16f9c5f99a5ea78e42a,56,57),(0x3e54cc0386d43873398,57,58)]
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
theorem conclusion : AffineWireTree.Solves t14621 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14621

namespace W113Vega13.C00.N14622
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14622
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14622.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x13042b7b,0x110101000112,[.raw 2 0x35ddfd7 8 0x136022404013402]⟩,⟨2,0x910288e,0x100102111100,[.raw 2 0x37df55f 10 0x1340131012c06012b02]⟩,⟨2,0xabdd58c,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,0x7672f84,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0xd1c1ca2,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020136022404]⟩,⟨2,0x455445,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14622.length) := [(0x5c05c,0,0),(0xb7f95,0,1),(0xb8198,0,2),(0xb7fb8,0,3),(0xb7f62,0,4),(0xb80f3,0,5),(0xb8137,0,6),(0xb7ffe,0,7),(0xb8190,0,8),(0xb8060,0,9),(0xb805c,0,10),(0xb815b,0,11),(0xb8135,0,12),(0x5c0f2,1,1),(0xb7fa3,1,2),(0xb8149,1,3),(0xb82fb,1,4),(0xb80aa,1,5),(0xb80dc,1,6),(0xb807f,1,7),(0xb7f81,1,8),(0xb80a7,1,9),(0xb80f1,1,10),(0xb8020,1,11),(0xb7eaa,1,12),(0x5c00b,2,2),(0xb7fec,2,3),(0xb7f91,2,4),(0xb7ff4,2,5),(0xb7ffe,2,6),(0xb81e4,2,7),(0xb80f6,2,8),(0xb8160,2,9),(0xb805a,2,10),(0xb81a0,2,11),(0xb8195,2,12),(0x8ba70171,2,49),(0x5c07c,3,3),(0xb8257,3,4),(0xb809c,3,5),(0xb80d6,3,6),(0xb8094,3,7),(0xb7ff0,3,8),(0xb80ba,3,9),(0xb80ce,3,10),(0xb80a8,3,11),(0xb7f03,3,12),(0x2ab5084a,3,34),(0x447f7b29,3,48),(0x5c1f0,4,4),(0xb80d9,4,5),(0xb80d7,4,6),(0xb801f,4,7),(0xb7ee4,4,8),(0xb8069,4,9),(0xb8146,4,10),(0xb7f30,4,11),(0xb7e3e,4,12),(0x5c015,5,5),(0xb8034,5,6),(0xb816e,5,7),(0xb806c,5,8),(0xb811f,5,9),(0xb80ae,5,10),(0xb80e6,5,11),(0xb8085,5,12),(0x5c000,6,6),(0xb816c,6,7),(0xb8039,6,8),(0xb8118,6,9),(0xb80a8,6,10),(0xb8075,6,11),(0xb80f1,6,12),(0x5bfb9,7,7),(0xb8140,7,8),(0xb7fe4,7,9),(0xb809e,7,10),(0xb8056,7,11),(0xb80b5,7,12),(0x5c0b5,8,8),(0xb80f9,8,9),(0xb8046,8,10),(0xb814e,8,11),(0xb822b,8,12),(0x5c014,9,9),(0xb809e,9,10),(0xb8052,9,11),(0xb80c3,9,12),(0x5c057,10,10),(0xb806d,10,11),(0xb802f,10,12),(0x5c027,11,11),(0xb823f,11,12),(0x5c0ec,12,12),(0x107af8fd,14,51),(0x5bf0e60,17,48),(0x21d0c9ab,17,51),(0x2e701b0,20,48),(0x44d5303,20,55),(0x10a1eea6,21,51),(0x9b7a6d9,22,24),(0x219c2ed6,22,51),(0x3b63b9a,24,32),(0x6a19985e,24,34),(0xa800038,24,35),(0x1c7285,24,39),(0x258eec59,24,48),(0x2bcf3415,24,49),(0x59480315,24,54),(0x324c19a3,24,55),(0x199f6958,24,57),(0x219db227,25,34),(0x2ab3d146,25,46),(0x12a0e3c3,25,57),(0x49386565,26,34),(0x1994922,27,48),(0x476db84,28,51),(0x2190a297,29,35),(0x17c30c32,29,36),(0x6e4b271,29,46),(0x9c142a9,29,48),(0x5101e04f,32,34),(0x23cd1c73,33,48),(0x7bbe214,33,51),(0x8d333c0a,34,36),(0x673bc014,34,44),(0x1904fdd7,34,45),(0xf19cd119,34,52),(0x5497e0d6,34,53),(0xad5bce89,35,46),(0x6fe7d472,35,47),(0x7402a830,35,57),(0x1b33bd992,36,53),(0x1b16862b,36,54),(0x26643337,36,55),(0x57a0ee28,36,57),(0x311000,38,57),(0x34f9c011,43,46),(0xc57f404,43,48),(0x36d632be,43,54),(0x41e26fbc,43,55),(0x3f678943,43,57),(0x246bae2d,44,49),(0x17f44ae2,46,46),(0x22a7374e,46,51),(0x5bd5cea3,46,52),(0x78f949e,46,57),(0xfa2c3cc,47,49),(0xa7355cd0,47,53),(0x11c01555,47,54),(0x2b8f311a,47,55),(0x1351146f,48,49),(0x8c72e7ae,48,53),(0x2869cbe6,48,54),(0x59c97a8,48,56),(0xd9e83c8,48,57),(0x886b8f52,49,51),(0xfb112b3,49,53),(0x72a55d60,49,54),(0x5799a4d6,49,55),(0x8766eab8,51,53),(0x176c0fd7,51,54),(0x42efe34e,51,55),(0x89ba92d,51,56),(0x1542527d,52,57),(0x10d485f3,54,54),(0xdb8a313a,54,55),(0x2e3d1c52,55,55),(0x12cbfc10,55,57),(0x5ec6dc,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5bea5,![17,-27,13,-19,-40,-3,-3,6,21,3,-7,17,30]),(0x3269a09,![3,0,0,4,2,-2,-3,-2,-2,1,-2,4,1]),(0x120bd95d,![0,0,1,-4,-2,-1,-1,0,4,1,0,0,3]),(0x10ff67,![23,-5,-32,-7,-2,-25,-24,40,-9,24,-1,17,8]),(0x1b68eea0,![2,4,1,-3,-2,0,1,-2,-4,1,2,2,-1]),(0x8f103,![23,25,7,34,-9,3,-20,3,-8,-7,5,-40,37])]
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
theorem conclusion : AffineWireTree.Solves t14622 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14622

namespace W113Vega13.C00.N14624
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14624
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14624.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1eb4e8b55b81db42d68,0x1001020111000,[.raw 2 0x1f7f57f 21 0x136023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0xf9dcbdbd4d3f5fcb0a,0x1001010211000,[.raw 2 0x1f77d7f 27 0x136020a350a310a2f0a2d052c0a240a220420021d0215020e0f17]⟩,⟨2,0xcf2b1b1454ebd02a5b8,0x1001010112000,[.raw 2 0x1f775ff 10 0x136020131012f012d06]⟩,⟨2,0x565ce8b532605ad3bc4,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0x722e632c84bf8c50dec,0x1001010100021,[.raw 2 0x1f777fd 8 0x135020131020404]⟩,⟨2,0x3860176e72f63f5cd98,0x110101011120,[.raw 2 0x35ddd5f 8 0x131020404013502]⟩,⟨2,0x78789de3f01b4b4eec,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,0x3af0faec361c4ef5448,0x111021000011,[.raw 2 0x357dff5 10 0x1320201360224020206]⟩,⟨2,0x39094bd3db6009341c4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020206013202]⟩,⟨2,0x5d3266d7810f0ea95bc,0x100102111100,[.raw 2 0x37df55f 10 0x1340131012c06012b02]⟩,⟨2,0x483fa473f01d80dfba,0x110101210101,[.raw 2 0x35ddddd 16 0x12f012d012c020a0801360135013106]⟩,⟨2,0x31773956f5012929376,0x1001102111000,[.raw 2 0x1f5f57f 14 0x1360131012f012c012b0a012d02]⟩,⟨2,0x2f8aba2576778c960a,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1330130012f06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14624.length) := [(0x2981a4423905c6e4fc,12,26),(0xb1a04c5c6b26fc92a98,12,33),(0x12f4e2e19d548369000a,13,46),(0x10a74c7f2236ca88756,13,47),(0x15482f338065d5ad02d4,13,53),(0x4803dcc5953826f62d4,14,14),(0x16b902cb832f3f6d44,14,31),(0xd43b173cf4fe89966dc,14,45),(0x570aea1effabcdd3fc0,14,51),(0xae278fdd82494a84842,14,52),(0x47783091c71f28bdfac,15,22),(0x1a4e3d410e40df558dbc,15,47),(0x1ebdef2ed79c3bb3cee2,15,49),(0x141f4e068318892275c,17,24),(0x266da04477a47ab811e,17,48),(0x36f33aa0e423177b9fc,18,51),(0x29abfbb0aa9e72fb90e,19,49),(0x161776142a94b5bcbc0,20,24),(0x7c364b3070628594c4c,20,36),(0x2bd4b606470c0e3834c,20,54),(0x1f5661b94cd5033100,21,29),(0x1789ea7869067b0be318,21,53),(0x1fbc6d29b66466da84c,21,54),(0x1692b56a5674ba5a1e20,22,36),(0x100e5bfc7d72b73621bc,22,44),(0x325c957271accd48a4e,22,51),(0x577d051537fe38641f6,22,53),(0x187da020594bf4938bfa,22,54),(0x636f27ad37167922344,23,34),(0x2d33e6cb353e2a590f0,24,24),(0x2d8ffc33967480dd270,24,29),(0x2382580416714249d2,24,39),(0x1faf72ed5b237f40d2,24,42),(0x9d7ed4167802057d718,24,48),(0x2ba4321e9f0518b5810,25,29),(0x4aa6ac90c8412285c3c,25,34),(0x110f2f914d1fca8406a8,25,47),(0x11d0dfa5550cc02fec82,25,49),(0x10a450f92652f7aeded0,26,34),(0x1d269afd689c296476ca,26,47),(0x142746dddc5a3f21a7ca,26,48),(0x9f35dbd265484f33a06,26,49),(0xa05e189990e7791d540,26,51),(0x18be5e7cf02bac1fa02,26,53),(0x5b4f545d61ff64bcd0,27,42),(0xff7288cbe53cdb1e40,28,36),(0x52cfeb89d7d3d7ba23c,28,44),(0xb4b4ea0b8cff8484ec0,29,43),(0xda6bc7ab7c9b558482e,29,44),(0xbd86ddead95bf53caae,29,48),(0x13b7652686fa865f13ac,29,54),(0x7f2f9819955f5f85160,31,34),(0x1caec4dc7d93f8fbf6a,31,51),(0x5ea5b8b699ac5e07950,32,32),(0x277ba15c9b2a8dda0e,32,38),(0xcd6f8e7cf172fbf20,32,40),(0x6d34b47a92bfbe5e42,32,42),(0x5d9f03cfebb9a6e8578,33,33),(0xbcbddf0006c375e4504,33,46),(0x122e698c6d610a80de46,33,47),(0xedd0c70978caf8cd840,33,49),(0x3c1463d661f4bf5bc0c,33,51),(0x791ceb03482d42be0a,36,39),(0x1e22b6d9092f11e9858,36,40),(0x22e22c72c76718af1a,38,47),(0x26114d06aa33c5231cb,38,53),(0x15b7680ec7a7cfaa7df,38,54),(0x8becfebce87ff1632c,39,44),(0x4f6372b55f68c45bb,40,40),(0x49444e2bdad974a4d5,40,43),(0x13a37236d8997b6877,40,46),(0x51691b6541f03efb8,41,46),(0x5a4fc8ea179028a50f,41,49),(0xd99b494d7f2d8291f60,43,43),(0xf1bbcd80de5ded0f859,44,47),(0x11489cbc132d9d595e67,45,51),(0x13f4f2afede8c11e5d0,46,46),(0x14891057aefa3eb1722b,48,48),(0xc0049d5d5f8ef928175,48,54)]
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
theorem conclusion : AffineWireTree.Solves t14624 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14624

namespace W113Vega13.C00.N14628
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14628
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14628.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1d17b07579dda3344,0x1001010111200,[.raw 2 0x1f7757f 6 0x13802013602]⟩,⟨2,0xb29cb0eeaeb59080,0x110101001120,[.raw 2 0x35ddf5f 8 0x131020135020404]⟩,⟨2,0x218d4f843aa99a1a,0x110101000211,[.raw 2 0x35ddff5 6 0x13602013802]⟩,⟨2,0x9c3b65dceae75c6,0x110101000112,[.raw 2 0x35ddfd7 6 0x13602013402]⟩,⟨2,0xdb05bd60b6ec4d34,0x110102001110,[.raw 2 0x35dff57 10 0x131020134012c012b06]⟩,⟨2,0x12b4c7614862beb6,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0x41750e6ff6ee1e,0x110101200110,[.raw 2 0x35ddfd7 21 0x5390f350a310a2c052b0620021d02100f11013402]⟩,⟨2,0x18fa4fc9652e12f12,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1390201340131012c06]⟩,⟨2,0x5d45db71d0ac58f2,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x1de9e04f6dd6808e,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013602]⟩,⟨2,0x52b15f05ab921508,0x1001010211001,[.raw 2 0x1f77d7d 21 0x1340205390f350a310a2c052b0620021d02100f11]⟩,⟨2,0x18530b30d7671cb18,0x210011000111,[.raw 2 0x3df5fd5 10 0x12d0201330130012f06]⟩,⟨2,0x3b9f0d9a0a046486,0x110101011120,[.raw 2 0x35ddd5f 8 0x131020404013502]⟩,⟨2,0x8f8ab58ad751438c,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,0x20c675443aa91d142,0x1001010100021,[.raw 2 0x1f777fd 8 0x135020131020404]⟩,⟨2,0x21bf5d03b77d478e,0x2001010111100,[.raw 2 0x3f7755f 10 0x1380201360135012e06]⟩,⟨2,0x1c1e64c7e23b84a28,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013202]⟩,⟨2,0x18e3e5f330fffe508,0x2011010000111,[.raw 2 0x3d77fd5 14 0x13902013501340131012e012c0a]⟩,⟨2,0x15dd963202017642,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x730bc96b07a18874,0x111021000011,[.raw 2 0x357dff5 8 0x132020138022404]⟩,⟨2,0x832600041b5eee8a,0x2001010100011,[.raw 2 0x3f777f5 10 0x1350201380136012e06]⟩,⟨2,0x2f56d2c4b0ca4b1a,0x110101200011,[.raw 2 0x35ddff5 17 0x5361435052e0620021f021d0a0d013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14628.length) := [(0x31487a07de04782c0,14,51),(0x246fd0cc903dfc54,15,32),(0x14c3ffb46878a8eae,15,55),(0x755bffee375ccefa6,17,46),(0x2adf50d1e6edcde46,17,48),(0x4afea45bb1615815e,17,51),(0x4bb44b3954173bcbe,17,53),(0x18ed8f83068e69a0c,21,46),(0x194565fd92022e710,21,51),(0x5ec88d99f9a916066,21,53),(0x35cc37b1cacb59840,22,45),(0x4ccd7c2732698713c,22,51),(0x10774a7c5f025498e,22,52),(0x13f5861cea6abbbec,22,57),(0x40f598ab487626c26,23,53),(0x23459f95f1d0be170,24,24),(0x29bf2408af2ce7e8c,24,32),(0x3ad995fe0ffd6c0d8,24,47),(0x42b7d480ca611b654,24,49),(0xd18aea562dba5748,25,29),(0x6336d049d115d1d4,25,32),(0x1524f030dc38b18a4,25,48),(0x1f0e43e8d3bad99bc,25,55),(0x180b055169d4c8b14,26,26),(0x5b8d542df46ff1ac,26,29),(0x63ea41b51d8da06dc,26,46),(0x8664fbd8aea50802,26,47),(0x55c4e32704775b950,26,48),(0x55aced4f91c1a4492,26,51),(0x6c86fed65715ebfde,26,53),(0x2da7cb58abf0bd8e,27,46),(0x1777686653ee2a374,28,46),(0x1f7fa632604400b2e,28,53),(0x2328fa91dcf3d59a0,29,47),(0x349300e88121264a,29,48),(0x4278ffd1cac8e1e2c,29,56),(0x457e1ea39309aa74,31,36),(0x42d56ad501309c5ac,31,46),(0x5255147c626831fda,31,51),(0x1210962e4220cc274,31,54),(0x1cd88152f682c788e,31,57),(0x3044a673617da62e8,32,32),(0x30255fb652df892e0,32,36),(0x66f5709bd78711fcc,32,43),(0xdabaecd73a836186,32,46),(0x5694a7111d1a7d020,32,51),(0xac219da74b63014de,33,46),(0x1672320a11d0fd948,33,47),(0x5bb4384c8f1961d9a,33,53),(0xf13431f21fa54cd6,34,56),(0x25b917712405bd3e,36,42),(0x118bdbf149fe98a9d,38,53),(0x43a1ebb1e9f021b8,39,44),(0x4b783f4be0979998,39,45),(0x2e650de0e6c6b9cb,39,48),(0x38640f351862fec,40,40),(0x286f0995b669e3e8,40,43),(0x326f54cfc172328a,40,45),(0x7c099ea404782e5,40,50),(0x185f78d90db120ca,40,53),(0x338f5e9f5b443b21,42,53),(0x3f2d7ef9ed05741a8,43,43),(0x408ccd96809a2dce3,43,50),(0x80ee962befb994464,44,49),(0x4cfc648e4499bdded,48,48),(0x509937e58ea228c2,48,56),(0x1f85b5861008bc806,51,55),(0xde2bd82a78360dd2,55,55),(0x782ec9bc5856b0aa0,55,56),(0xc099c619e9d99e54,56,56)]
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
theorem conclusion : AffineWireTree.Solves t14628 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14628

namespace W113Vega13.C00.N14629
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14629
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14629.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xcffe5258665de98,0x1001010111200,[.raw 2 0x1f7757f 6 0x13802013602]⟩,⟨2,0x2e72fbad25eb658,0x1001010200111,[.raw 2 0x1f77fd5 25 0x13801360135060f3905340533052e0f2b14220820021d1911]⟩,⟨2,0x48502b6dc73d0cc,0x110201000111,[.raw 2 0x35fdfd5 23 0x136020a39053505340533052e0a2b0a22021d08181413]⟩,⟨2,0x9e8e8e88065bb34,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0xb0229954c63898,0x1011012000111,[.raw 2 0x1d77fd5 10 0x1380136012b06013902]⟩,⟨2,0x526182e9277eb08,0x110101000211,[.raw 2 0x35ddff5 6 0x13602013802]⟩,⟨2,0x128e4590dd5343e4,0x1011010200111,[.raw 2 0x1d77fd5 23 0x5370535052d0a22021d021802160215020e0f13013902]⟩,⟨2,0x14f5d193521f9e60,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013202]⟩,⟨2,0x319f4f88502cea4,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x40fbff20e458c18,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013602]⟩,⟨2,0xf1b8c0641e8f134,0x110101011120,[.raw 2 0x35ddd5f 8 0x131020404013502]⟩,⟨2,0x6c79f6e30b4768,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,0x2807e54a361a3cc,0x110021000111,[.raw 2 0x35fdfd5 23 0x12d020a39053505340533052e0a2b0a22021d08181413]⟩,⟨2,0x31e6abe7e23d004,0x1001010110021,[.raw 2 0x1f775fd 8 0x135020404013102]⟩,⟨2,0x5a719de4a6ccbac,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1330130012f06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14629.length) := [(0x3181b4ebdc9c0ca4,4,47),(0x7b8f28ba977ed30,13,47),(0x237cc1221912252c,13,49),(0x1c90fb3ed4e0831c,14,45),(0x3b9421b0ee68d748,14,46),(0x737764e1f96bccd8,14,53),(0x17782ca0affcca4,15,49),(0x9b28c63b2722ff0,17,48),(0x1b7217ff8424f288,17,51),(0xd0b0c8fd2d79d4,18,46),(0x15ad8fc827b25c2c,20,55),(0x696e827c48d144c,21,51),(0x216f9b6fe4fb6780,21,53),(0x4f1fce4f76a61dac,22,45),(0x32108bd0f5c7c984,22,51),(0x6903a274ea39008,22,52),(0x1b5a482c46c0634c,22,53),(0x131cfb74086cb48c,22,55),(0x1d38025e406befe0,22,56),(0x2a41151984edb48,23,34),(0xf2abcc6ab9a7f38,24,24),(0x4ebf2c634fd7c8,24,32),(0x47cf27b4e6b204,24,39),(0x30def91fb6ce598,24,47),(0x188940e9feb708ac,24,48),(0x2286008f210042c8,24,55),(0x1ec9397684277678,24,57),(0x72885c1bb647698,25,47),(0x12e6087807222f88,25,55),(0xd7561b486fa59dc,26,26),(0x2f68194a3f5b990,26,29),(0x403ee26de528fbc2,26,46),(0x245e1f9bfab87f30,26,47),(0x2f216e01ee4abc40,26,48),(0x6ce2c1c165a234,26,51),(0x4938e7402a4a15e0,26,53),(0x2a297fa9eef2bf0,28,36),(0x1416f43ba88c3400,28,53),(0x288e28a76305278,29,47),(0xdf432ea4ed7d88c,29,52),(0x1a9f2b22ded11344,29,53),(0x49827e6cc6ef4d4,29,55),(0x28cc0ffeb9948ccc,29,56),(0x132c198ca052f2bc,29,57),(0x20b6f77e7c8a9930,31,51),(0x121dfaeb05a8c98,32,40),(0xe7fd8f85541963c,32,43),(0xb0e3b5f00a189a8,32,55),(0x419c8f9f637bc20,33,33),(0x36f8688202c9b44c,33,46),(0x15e5cfe0093208ac,33,51),(0x17d9db4cedb30c20,33,53),(0x2750f35574273834,33,55),(0x5ee49dd8d458a32,38,53),(0x4b1caca272abc50,38,57),(0x12081fd4c0776d,40,40),(0x8323bc928e20c4,40,43),(0xf139a234c1a1f9,40,46),(0x4c2e98de31a5e2,40,57),(0x13c65a0969c344d8,43,43),(0x2178b1dc33f14284,43,50),(0xb6379692eca42b4,44,47),(0x7c0a2525a2e00a2e,44,49),(0xd307a3dfc6d2eea,45,49),(0x26a3355ff12a3ebf,46,52),(0x1f6ab66eeceacc84,46,56),(0xe9838be56189662,47,51),(0x2ccb76016c7f188c,48,48),(0x3e6bd821ab98de98,48,56),(0x1a6038bdfc22f69c,48,57),(0x3a7d0b4202aa4b8a,51,54),(0xdc6634fdde43450,51,55),(0xbec3eff5ad807bc0,51,56),(0x956d92a6ad81c47,52,52),(0x6908317f2e33752,52,55),(0x17411d58ac188ea2,54,54),(0xec7a1ba45c05afe,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t14629 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14629

namespace W113Vega13.C00.N14631
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14631
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14631.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2ed6bafc6645ab50,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x2942cb99affd3d80,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0x15c32d0b0b9fac9c,0x1001010200111,[.raw 2 0x1f77fd5 29 0x13502020405390a380f350a340a3305300a2e0e20021d021902181917]⟩,⟨2,0x298cffebfa194294,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x17f8b8712d0e4b94,0x110101011120,[.raw 2 0x35ddd5f 8 0x131020404013502]⟩,⟨2,0xe6c3647900bcca4,0x100102111100,[.raw 2 0x37df55f 10 0x1340131012c06012b02]⟩,⟨2,0x7991eba6725fef0,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013602]⟩,⟨2,0x1e58e214c3fa63c,0x1001020111001,[.raw 2 0x1f7f57d 10 0x134020133012c012b06]⟩,⟨2,0x3bfc8652c99c588,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1330130012f06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14631.length) := [(0xb0785c92d1de5528,3,55),(0x412f63deeaaf468,10,24),(0x342e1f33fea46a60,13,46),(0x2f05e801b3e34050,13,53),(0x2340d049a1496294,13,56),(0x2de049a8ff0820c8,13,57),(0x2174f7ad6a04f650,14,24),(0x99976b1717cefcc8,14,45),(0x6df5e0fbb748f6f0,14,46),(0x3c480402657fbf1c,14,51),(0xeecc1d2bf5734a7a,14,53),(0x2f70376afad2c814,15,46),(0x9ab1d5f4d762a90,15,51),(0x38e446af50576454,15,57),(0x1b82d1fe961ba8,20,48),(0xf7a0e69a0a938cc,20,52),(0x2d0d67bc6b338eb0,22,35),(0x11d27a9018579a688,22,36),(0x327ef86170e09e50,22,44),(0x95afd1f839029ce0,22,45),(0x17286a901cb63040,22,51),(0x62a89ee740c3392c,22,52),(0x56a0f03ea60a5af6,22,53),(0x11c6f344054a5f28,22,55),(0x8ca2993223d75c08,24,34),(0xadca1850929abf8,24,38),(0x1fb965fb0ddeeb4,24,40),(0x4a6e3dde5f619610,24,43),(0xf61ea2f69e9d4c,24,50),(0x48a6bdd30c2a3f3c,24,56),(0xe65a16098b4def4,25,57),(0x118691c5dc52143c,26,46),(0x7228f233ce3fa798,26,47),(0xe9b3d2ee08de44fc,26,48),(0x2c660f0ee68d8aec,26,49),(0x972642e7dbc59054,26,51),(0xde2cbe6acc2ab9c,27,51),(0x212e608718e86eb8,28,48),(0x1efee66384c1e008,28,51),(0x2ce1b24a31848ba4,29,46),(0x2b09d4832fe0b0bc,29,48),(0x7788eae8967127c,29,52),(0x76c12f0d5c8bc574,29,53),(0x6537f7d8e2bbd690,29,56),(0x23d115efd31ba184,29,57),(0xaca2150f55b0b8,30,51),(0x200f3a4f57bb9d00,31,51),(0x1bafccb3fc1bb1e0,32,32),(0x5e1f12e927f52968,32,34),(0xada223855519534,32,48),(0x46989e3028f6f77c,32,50),(0xa040805cea08976c,32,56),(0x31b6a81830f419dc,32,57),(0x153042ee6b26da7c,33,33),(0x1a729455da084520,33,46),(0x31c7561a91fec4dc,33,48),(0x169b7ce73817fd88,33,51),(0x3763013e9ea357b4,33,52),(0x38a2c6f6896e0ce0,33,56),(0x12509f37376315bc,34,49),(0x111bdab659c73f,38,38),(0xcc3e6ca74531178,38,48),(0x42dd2b303e15ef0,38,51),(0x6d50fe5af18efe,39,48),(0x1b2f1595f0c6152,39,51),(0x3db19dd2453788,39,55),(0x131c20637a31966,40,46),(0x2e17d52a328f5e4,40,52),(0x3811c83e6291886,41,48),(0x3ba4f74076e0590,41,52),(0x51c5e642671479c,42,48),(0x164bded45e0d732,42,51),(0x777f51db4285200d,43,53),(0x5210d3d6896ee308,43,57),(0xdf10a3a44cabc208,44,56),(0xac336c197fe2a61e,45,47),(0x5653ae90ae1517b4,45,49),(0x8514ddc5d03e79c6,45,56),(0x38386341ba010c00,46,47),(0x95690d0a82ce5f2a,49,55),(0x2e4bad0cc1d1cff0,50,57),(0x2f6c1e0a42bfd77b,53,55),(0x2e8397d854d18efb,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t14631 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14631

namespace W113Vega13.C00.N14632
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14632
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14632.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xd07537d97f9b2,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,0xb12d15aad89f4,0x1001010111102,[.raw 2 0x1f7755f 8 0x134020204013802]⟩,⟨2,0x1555676af7b714,0x110101011120,[.raw 2 0x35ddd5f 8 0x131020404013502]⟩,⟨2,0x1c8f5ec5763224,0x110101000012,[.raw 2 0x35ddff7 8 0x138020134020204]⟩,⟨2,0x1c08bbf43d7dce,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x6215327ba8c4c,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013602]⟩,⟨2,0x8348b41c8618,0x110101210100,[.raw 2 0x35ddddf 14 0x1370132012c0601350134013106]⟩,⟨2,0x45c00739586dbc,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1390134013106013202]⟩,⟨2,0x13eb679741e6ba,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x5db67445ee2a,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0xb02fc369fdd4a,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0xa9a82b26eb62e,0x1001010110021,[.raw 2 0x1f775fd 8 0x135020404013102]⟩,⟨2,0x2df2d4f759c0d2,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14632.length) := [(0x666ef5029474ca,2,51),(0xa73c6b3092f46c,3,22),(0xdd727d9626f818,3,26),(0x15fcc6ee76b9300,3,29),(0x1f1973115ebb182,3,51),(0x2b2a91709cabe98,3,55),(0x299f5186fd9f2f6,4,56),(0xa988218774f88,13,46),(0x9079cd8f775bc,13,52),(0x2503ee63304f88,14,51),(0x28ad1f0190f3f8,15,46),(0x22bf41f5de37b2,15,49),(0x62230bf7290a8,17,48),(0xbb0a8188872ce,18,48),(0x2d6d850acc87b8,19,48),(0xe16de30d84fcc,20,24),(0x25fda530b20dc4,21,51),(0x3e933108c78dbc,22,24),(0x1657c55f8b5194,22,26),(0xe602970e48470,22,36),(0xc0f2d44a7d39e4,22,44),(0xcb7dfb37b5c026,22,45),(0x713c22c63a2fa,22,46),(0x15e24795d9c720,22,51),(0x7de132e4fc849e,22,52),(0x252574178ce284,24,24),(0x122500150ee7e0,24,28),(0x5b4cacb63ea774,24,32),(0x239e8e39cd030,24,34),(0x3f93353ed8da88,24,47),(0xb209ded4237bba,24,48),(0x2799b711ea19ae,24,51),(0x536fa0797e147c,24,55),(0xefd26f031c7a52,24,56),(0xeddbbbb7307a4,25,46),(0x359957108f7dee,25,48),(0x4e7af004e82728,26,46),(0x44332cd6eec120,26,47),(0x8e1078a5367d80,26,48),(0x2c53dbc238923a,26,51),(0x5edf9ff9b12a88,26,52),(0x1b3b0e4ce40fe4,29,32),(0x829ad9590037a,29,48),(0x59bb93d1ba2abe,29,52),(0xa253379c263ddc,29,56),(0x488303155b022c,32,32),(0x191ae2bfd3b4ec,32,34),(0x8647a93906b0fc,32,46),(0xa974db76e3150,32,47),(0x13f32015635f1a,32,48),(0x3c55da1a0e7e9c,32,49),(0x2dfc2819a35a82,32,53),(0x24c2bb73bc16a8,32,55),(0x8f699406b403aa,32,56),(0x4dcf1d21cda8a6,33,48),(0x62590586ef7f26,33,56),(0x2d52a88bc5ae6e,35,46),(0x979548468d9cb0,43,43),(0x80d798e3cfef07,43,51),(0x5efa1cf9bd226a,43,56),(0x36ea8bcd674ea7,44,48),(0x4a646d04701019,45,46),(0x1243df89dd0c147,45,47),(0x5af684fb453db0,45,51),(0x2fa49cfc0477bc,45,56),(0x586a3aff57cefa,46,46),(0x10391451d82ebf8,46,52),(0x4cda3e91c89bc7,46,55),(0x6b41433078da73,49,51),(0x43264d024f166e,49,57),(0x3a9f0236d8a24,52,52),(0x46297da872303b,52,55),(0x23479dc66c5170d,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1c829673e28c24,![0,1,1,0,-1,1,-2,-3,-1,-2,1,0,4]),(0x26184c969c38,![15,-40,22,-2,-38,-22,8,11,6,22,-4,18,20]),(0x26858725fa2bcc,![0,1,2,1,-2,2,0,-3,-2,-2,1,-2,4]),(0x5efc209b5ed64,![1,4,-3,3,-2,-2,1,1,-3,2,0,2,1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 79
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
theorem conclusion : AffineWireTree.Solves t14632 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14632

namespace W113Vega13.C00.N14635
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14635
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14635.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xd4f935834a98956,0x1001010111200,[.raw 2 0x1f7757f 6 0x13802013602]⟩,⟨2,0x132299881ce76458,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0xaf80c2e71ea1dfe,0x1001010100112,[.raw 2 0x1f777d7 10 0x1380136013506013902]⟩,⟨2,0x67be0d6a5479780,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013602]⟩,⟨2,0x1d7b542f5cc7a14,0x100120111100,[.raw 2 0x37df55f 10 0x1340133012c06012b02]⟩,⟨2,0x162b7defc8e524a,0x1001010110021,[.raw 2 0x1f775fd 8 0x135020404013102]⟩,⟨2,0xc0d8c9ead856682,0x110101012001,[.raw 2 0x35dddfd 10 0x1390201380135013106]⟩,⟨2,0xb046a590baecf98,0x110101011002,[.raw 2 0x35ddd7f 10 0x1390201380136013506]⟩,⟨2,0x6251d9baa866898,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b02220401340131012c06]⟩,⟨2,0x45a7b839c689f44,0x100102111100,[.raw 2 0x37df55f 10 0x1340131012c06012b02]⟩,⟨2,0xf11c4cab15db3a,0x110101002011,[.raw 2 0x35ddff5 10 0x1390135013106013802]⟩,⟨2,0x9b92de9640ff750,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013202]⟩,⟨2,0x3edd2c0d6c24756,0x110101200011,[.raw 2 0x35ddff5 19 0x5390a361935052e0620021e021d0f0f013802]⟩,⟨2,0x8a1c2ec07e0c8b0,0x111021000011,[.raw 2 0x357dff5 8 0x132020138022404]⟩,⟨2,0x4ac98306b60968,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1330130012f06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14635.length) := [(0x1459fe00b8dda32c,3,29),(0x4594dff4acb51ed0,4,47),(0x2c212edff86154a0,13,46),(0x24a3e57336573544,13,47),(0xe28c3c6b4c23a6,13,49),(0x4631e4fc6fecd786,13,53),(0x1837e87fbf449810,14,36),(0x41f7f214beca6940,14,45),(0xb0b9a23225d776c,14,46),(0x8783a841fef0930,14,53),(0x13869cc3730aa204,14,55),(0x26c850a150082696,15,49),(0x1c6fc20b6b675cfe,15,53),(0x2bf165a251400ee,15,55),(0x22f07ece4c10fc64,17,48),(0x277b83441708dc4,20,24),(0x411811326a4ca2,21,53),(0x36c276d222f16f1c,22,36),(0x19ce8dda3abecbe0,22,44),(0x315dd72695ff91e2,22,45),(0x92fe9ce4d1f68a8,22,46),(0x12946adfef9e90c2,22,51),(0x4f61802ee6603970,22,53),(0xfd55485ca8a8fd4,23,34),(0x1735dd3a2d3a407c,24,24),(0xca46404dad05654,24,32),(0xa87d8214316f32,24,39),(0x102eece90cfae03a,24,46),(0x16d6ef6172db6022,24,48),(0x785ada98cdfcee0,25,29),(0x52b93e8c03146fc,25,47),(0xdba005462fa24b4,26,26),(0x11e86b34431e58e8,26,34),(0x3cef42d2bb40054,26,46),(0x13ca309532b6bf4a,26,47),(0x27077307838a4a04,26,48),(0x17b3ffa154e11bf6,26,51),(0x95d548c4778e5fe,27,46),(0x23cc221eb7bb214,27,48),(0x37481417918977e,27,53),(0x1e2d7abfc22b0a0,28,48),(0x8d298d1da777534,29,35),(0x6d18deed5b513a80,29,36),(0x148e52691e884876,29,44),(0x41e2036fbc508dc4,29,49),(0x23d14cdafe9f686e,29,53),(0x42a8da5d1a35842c,29,55),(0x3cc5b09c54215b94,29,56),(0x48d57ab4405ad6,31,46),(0x132f088b87031f44,31,51),(0x11c096498e9c807c,32,32),(0x183e7dbda0cb4f8,32,34),(0x2f3ae55fd8bbfc,32,38),(0xc1e8414fb862ce,32,40),(0x205094e344e36296,32,50),(0x3844e4b796d10a6a,33,46),(0xf184fb56320e65a,33,47),(0xa27e69a7e898b64,33,53),(0xb56d1930d30f4f2,34,52),(0x1cc205e805cfefa,36,42),(0x6837c5cc771d83,38,43),(0xbeec728e36ed1f6,38,53),(0x37532a7c828bcf,38,55),(0x2d1fb9adf9615aa,39,51),(0x20bed0dfdf9b9bd,40,43),(0x4f7347a79be942e,40,57),(0x1b101f35dbf9b9c,42,43),(0x17fd8f11f83a319,42,44),(0x2ad3036c3da929c3,43,43),(0x44e8bcc9198c6d6b,44,54),(0x43c03f040eb501f3,46,51),(0x22306e106b156e59,48,55),(0x1811c5a0e89f36f2,48,56),(0xae0c39d36e4f205,49,51),(0x424ec743c5b69566,51,52),(0x2a2ab085649c7b71,51,56),(0xb71af504e908ea2,57,57)]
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
theorem conclusion : AffineWireTree.Solves t14635 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14635

namespace W113Vega13.C00.N14636
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14636
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14636.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3710d8fc271f52,0x1001010111200,[.raw 2 0x1f7757f 6 0x13802013602]⟩,⟨2,0xe91e1b1ba5772,0x1001010200110,[.raw 2 0x1f77fd7 19 0x139020534052e052d1e2414230221081c190f]⟩,⟨2,0x25cd3eade3964,0x110101000211,[.raw 2 0x35ddff5 6 0x13602013802]⟩,⟨2,0x53366de7592c2e,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0xf289b3e86e816,0x1001010100021,[.raw 2 0x1f777fd 23 0x135020539053805330531052e04210220021d02190f13]⟩,⟨2,0x1bbb4ca67f64bc,0x1001010110021,[.raw 2 0x1f775fd 8 0x135020404013102]⟩,⟨2,0x97e725388afc6,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x2fb0552cb61146,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013602]⟩,⟨2,0x15ab5c0c88bf28,0x100102111100,[.raw 2 0x37df55f 10 0x1340131012c06012b02]⟩,⟨2,0x1e90798d8e753c,0x110101211001,[.raw 2 0x35ddd7d 19 0x534052e052d1e2414230221081c190f013902]⟩,⟨2,0x402c7b99f7b604,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013202]⟩,⟨2,0x538320e6669d0,0x110101200110,[.raw 2 0x35ddfd7 32 0x1af397d3601c835019631192e192d012a04293224018c20141d02c517013402]⟩,⟨2,0xb061c26b3888c,0x111021000011,[.raw 2 0x357dff5 8 0x132020138022404]⟩,⟨2,0x99f134a02a1fc,0x110101200011,[.raw 2 0x35ddff5 17 0x5361435052e0620021f021d0a0d013802]⟩,⟨2,0x51961fe3cc8c90,0x2001010100110,[.raw 2 0x3f777d7 10 0x1390201360134012e06]⟩,⟨2,0xdb7d3a757657c,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1330130012f06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14636.length) := [(0x10116b506d2bce2,3,51),(0xcc7c05984573d8,10,32),(0x7729deb5936ec8,13,46),(0x979c4a5ab0107a,13,47),(0x88b35434819cf4,13,49),(0x3736d1d1fdc7c4,13,53),(0x15f6d80d4ad7294,14,36),(0xd1ef29e99cdc84,14,45),(0x610acac245d62c,14,46),(0x3033e12ab6ffe8,14,53),(0x18cfac6c775bf4,15,22),(0x4e6eca52514e40,15,47),(0x1b66dbfb44a896,15,55),(0x165d922c9554d4,16,46),(0xc42c0e7506878,18,51),(0x247cf86cab8e56,19,46),(0x5b1969b497b778,20,24),(0x2353987e22f4ba,20,46),(0x62c509837f2218,22,35),(0x106df6d2a78b314,22,36),(0x25750878dd6c68,22,44),(0xbe66518a6a4752,22,45),(0xa7e15dc8b2fc28,22,46),(0x1206002a7cec2e8,22,52),(0x134d825a852c3cc,22,53),(0x7dc7270bc961e4,22,55),(0xae15b649ebe74,22,57),(0xb2ec9164aaa6a,23,51),(0xa6727dd3b43c,24,28),(0x3ad48a096a2760,24,32),(0x3928ed44b748b2,24,47),(0x350a060e8266c8,24,49),(0x1167f9718d638be,24,53),(0x180fef6ce065cc,25,29),(0x3e36b76d575014,25,47),(0x105d3940811fec,26,26),(0x3f6e6b4830d0c,26,34),(0x11d38468fd468b4,26,46),(0x75c3b1bc65afd4,26,47),(0x61d2ff2e3f5612,26,48),(0x4d75d622bb6b54,26,51),(0x46474e03de73ce,26,52),(0x77957a865c7476,26,56),(0x5977c5493fac34,29,46),(0x573f30f19011d2,29,48),(0x8c17856cb05c8,29,49),(0xa131f62763efb6,29,52),(0xd0594f02a70bd6,29,53),(0x59952b6fb6a47a,29,57),(0x22a05313e5bd4c,31,51),(0x648f36557705b8,32,32),(0x3aa585eef37fc,32,40),(0x87333f0a27948,33,33),(0xa05b9e9b2cdb8,33,46),(0xcaee1bd7bbffa6,33,47),(0x48767435bc5b98,34,52),(0x1b39d931aef0ec,34,56),(0x159c4dedda1744,38,53),(0x108c37168026b,40,40),(0x188b003e8fa98,40,43),(0x890db0d69e36,40,55),(0x75702e80af8f7,42,55),(0x1bf4f6b7baaa09,43,43),(0xd63b7ccbebaa32,43,53),(0x235023d3037cac,43,57),(0x2ca0a3ab4089934,44,47),(0x2185fe766b8d4a,45,45),(0xe9f1a4bc332934,45,54),(0x720eaa6f06438a,46,46),(0x3c00e937c6aa45,48,48),(0x13172123d657ad1,48,55),(0x1b9ffc1c70bda3a,48,56),(0xa04f2c7a50864c,49,51),(0x6b8576ae1507be,50,55),(0x1d9b99ff72dc072,53,56),(0xeae849eba349f,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 79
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
theorem conclusion : AffineWireTree.Solves t14636 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14636

namespace W113Vega13.C00.N14637
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14637
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14637.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x1105d7f5f88,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x8f72574768,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x1106d4bdc98,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0x3ff8600ae0,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,0x40f2c80d40,0x110101011120,[.raw 2 0x35ddd5f 8 0x131020404013502]⟩,⟨2,0x1f98fa20,0x100102111100,[.raw 2 0x37df55f 10 0x1340131012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14637.length) := [(0x69726bb5210,2,51),(0x66cebebf268,3,35),(0x26fccd4f380,9,24),(0x1760ab2adf0,10,24),(0x4204bb2381e,10,52),(0x3e37cabf0,12,22),(0x12e275287ca,13,46),(0x2025d7c5b94,13,55),(0xc63daa6e80,14,24),(0x159df904054,14,56),(0x25a4ff9218,15,22),(0x1dd97e13d9c,15,46),(0x1c4f5402c00,15,55),(0x9a149b7798,20,52),(0x13a8a933490,21,48),(0x40bca4043c,21,55),(0x24a7cae8068,22,24),(0xb5ab59270,22,26),(0x62208674af0,22,35),(0x5964e7369c0,22,36),(0xa28fb72c8dc,22,45),(0x3ed753a0adc,22,46),(0x1945b06c5c,22,48),(0x9f4028cce4,22,51),(0x8e43a453e0,22,52),(0x46f70494ab0,22,53),(0x34e20446e0,24,24),(0x2266475d320,24,34),(0x1dbc8663d0,24,38),(0x1e33b030528,24,48),(0x30dc8c0e3f0,24,50),(0x4b9de450,24,51),(0x2080d22b6ec,24,56),(0x7df891041c,25,46),(0x118c777a3fe,26,46),(0x28584c3cc90,26,47),(0x17fcaa84c24,26,48),(0x4efe7150,26,49),(0x127c29ae760,26,51),(0x5350118428,29,29),(0x7f6b6b5bbe8,29,35),(0x1668331ebde,29,46),(0x358b835b704,29,49),(0x1e39c86e49a,29,52),(0x2c0f223444c,29,53),(0x2a56504b4d0,29,56),(0x838ee3d750,32,32),(0x8f3ceba20,32,34),(0xe6a2213a48,32,46),(0x16d81520f90,32,51),(0x8612c77b24,32,52),(0x3b14519964c,32,56),(0x6da77aea62,33,46),(0x117218870c8,33,56),(0x20a8a6eb810,34,48),(0x132e1d15aa0,34,49),(0x4407c5b86bc,35,35),(0xa6ec6f4b9a8,35,49),(0x101a652e4,38,48),(0x76feb186e,42,48),(0x95530a9b80,43,51),(0x214165c3993,43,52),(0x7253188542,43,55),(0xd944ffcb84,44,48),(0x9535dfe8b2,44,55),(0xa36a71b327,45,46),(0x4bd50d72186,45,48),(0x1e0c8c78a8,45,51),(0x2a33466e3ea,45,55),(0x731487e5416,45,56),(0x7fe3db7e0b,46,52),(0xe7c29bfdac,47,49),(0x16010309c71,48,48),(0x3dc41dee308,48,52),(0x6fcc65a1b2,48,53),(0x414f6301e2,48,55),(0xcd5935a517,49,49),(0x4aee45e80c,50,52),(0x1808da4f713,51,52),(0xef2d399aa,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x238696351c,![1,1,2,4,-3,0,-1,-4,-1,1,-3,3,2]),(0x1ce2c71c4,![23,-19,6,6,19,28,5,-28,-3,-14,2,9,-40])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 64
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
theorem conclusion : AffineWireTree.Solves t14637 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14637

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve14637 : AffineWireTree.Solves t14637 goal := N14637.conclusion
theorem solve14636 : AffineWireTree.Solves t14636 goal := N14636.conclusion
theorem solve14635 : AffineWireTree.Solves t14635 goal := N14635.conclusion
theorem solve14634 : AffineWireTree.Solves t14634 goal := AffineWireTree.combine t14634 l14634 goal solve14635 solve14636
theorem solve14633 : AffineWireTree.Solves t14633 goal := AffineWireTree.combine t14633 l14633 goal solve14634 solve14637
theorem solve14632 : AffineWireTree.Solves t14632 goal := N14632.conclusion
theorem solve14631 : AffineWireTree.Solves t14631 goal := N14631.conclusion
theorem solve14630 : AffineWireTree.Solves t14630 goal := AffineWireTree.combine t14630 l14630 goal solve14631 solve14632
theorem solve14629 : AffineWireTree.Solves t14629 goal := N14629.conclusion
theorem solve14628 : AffineWireTree.Solves t14628 goal := N14628.conclusion
theorem solve14627 : AffineWireTree.Solves t14627 goal := AffineWireTree.combine t14627 l14627 goal solve14628 solve14629
theorem solve14626 : AffineWireTree.Solves t14626 goal := AffineWireTree.combine t14626 l14626 goal solve14627 solve14630
theorem solve14625 : AffineWireTree.Solves t14625 goal := AffineWireTree.combine t14625 l14625 goal solve14626 solve14633
theorem solve14624 : AffineWireTree.Solves t14624 goal := N14624.conclusion
theorem solve14623 : AffineWireTree.Solves t14623 goal := AffineWireTree.combine t14623 l14623 goal solve14624 solve14625
theorem solve14622 : AffineWireTree.Solves t14622 goal := N14622.conclusion
theorem solve14621 : AffineWireTree.Solves t14621 goal := N14621.conclusion
theorem solve14620 : AffineWireTree.Solves t14620 goal := N14620.conclusion
theorem solve14619 : AffineWireTree.Solves t14619 goal := AffineWireTree.combine t14619 l14619 goal solve14620 solve14621
theorem solve14618 : AffineWireTree.Solves t14618 goal := AffineWireTree.combine t14618 l14618 goal solve14619 solve14622
theorem solve14617 : AffineWireTree.Solves t14617 goal := N14617.conclusion
theorem solve14616 : AffineWireTree.Solves t14616 goal := AffineWireTree.combine t14616 l14616 goal solve14617 solve14618
theorem solve14615 : AffineWireTree.Solves t14615 goal := N14615.conclusion
theorem solve14614 : AffineWireTree.Solves t14614 goal := N14614.conclusion
theorem solve14613 : AffineWireTree.Solves t14613 goal := AffineWireTree.combine t14613 l14613 goal solve14614 solve14615
theorem solve14612 : AffineWireTree.Solves t14612 goal := N14612.conclusion
theorem solve14611 : AffineWireTree.Solves t14611 goal := N14611.conclusion
theorem solve14610 : AffineWireTree.Solves t14610 goal := N14610.conclusion
theorem solve14609 : AffineWireTree.Solves t14609 goal := AffineWireTree.combine t14609 l14609 goal solve14610 solve14611
theorem solve14608 : AffineWireTree.Solves t14608 goal := N14608.conclusion
theorem solve14607 : AffineWireTree.Solves t14607 goal := AffineWireTree.combine t14607 l14607 goal solve14608 solve14609
theorem solve14606 : AffineWireTree.Solves t14606 goal := AffineWireTree.combine t14606 l14606 goal solve14607 solve14612
theorem solve14605 : AffineWireTree.Solves t14605 goal := AffineWireTree.combine t14605 l14605 goal solve14606 solve14613
theorem solve14604 : AffineWireTree.Solves t14604 goal := N14604.conclusion
theorem solve14603 : AffineWireTree.Solves t14603 goal := N14603.conclusion
theorem solve14602 : AffineWireTree.Solves t14602 goal := AffineWireTree.combine t14602 l14602 goal solve14603 solve14604
theorem solve14601 : AffineWireTree.Solves t14601 goal := N14601.conclusion
theorem solve14600 : AffineWireTree.Solves t14600 goal := AffineWireTree.combine t14600 l14600 goal solve14601 solve14602
theorem solve14599 : AffineWireTree.Solves t14599 goal := N14599.conclusion
theorem solve14598 : AffineWireTree.Solves t14598 goal := AffineWireTree.combine t14598 l14598 goal solve14599 solve14600
theorem solve14597 : AffineWireTree.Solves t14597 goal := AffineWireTree.combine t14597 l14597 goal solve14598 solve14605
theorem solve14596 : AffineWireTree.Solves t14596 goal := AffineWireTree.combine t14596 l14596 goal solve14597 solve14616
theorem solve14595 : AffineWireTree.Solves t14595 goal := N14595.conclusion
theorem solve14594 : AffineWireTree.Solves t14594 goal := N14594.conclusion
theorem solve14593 : AffineWireTree.Solves t14593 goal := AffineWireTree.combine t14593 l14593 goal solve14594 solve14595
theorem solve14592 : AffineWireTree.Solves t14592 goal := N14592.conclusion
theorem solve14591 : AffineWireTree.Solves t14591 goal := N14591.conclusion
theorem solve14590 : AffineWireTree.Solves t14590 goal := AffineWireTree.combine t14590 l14590 goal solve14591 solve14592
theorem solve14589 : AffineWireTree.Solves t14589 goal := N14589.conclusion
theorem solve14588 : AffineWireTree.Solves t14588 goal := N14588.conclusion
theorem solve14587 : AffineWireTree.Solves t14587 goal := N14587.conclusion
theorem solve14586 : AffineWireTree.Solves t14586 goal := AffineWireTree.combine t14586 l14586 goal solve14587 solve14588
theorem solve14585 : AffineWireTree.Solves t14585 goal := AffineWireTree.combine t14585 l14585 goal solve14586 solve14589
theorem solve14584 : AffineWireTree.Solves t14584 goal := AffineWireTree.combine t14584 l14584 goal solve14585 solve14590
theorem solve14583 : AffineWireTree.Solves t14583 goal := N14583.conclusion
theorem solve14582 : AffineWireTree.Solves t14582 goal := AffineWireTree.combine t14582 l14582 goal solve14583 solve14584
theorem solve14581 : AffineWireTree.Solves t14581 goal := AffineWireTree.combine t14581 l14581 goal solve14582 solve14593
theorem solve14580 : AffineWireTree.Solves t14580 goal := AffineWireTree.combine t14580 l14580 goal solve14581 solve14596
theorem solve14579 : AffineWireTree.Solves t14579 goal := AffineWireTree.combine t14579 l14579 goal solve14580 solve14623
theorem solve14578 : AffineWireTree.Solves t14578 goal := N14578.conclusion
theorem solve14577 : AffineWireTree.Solves t14577 goal := N14577.conclusion
theorem solve14576 : AffineWireTree.Solves t14576 goal := AffineWireTree.combine t14576 l14576 goal solve14577 solve14578
theorem solve14575 : AffineWireTree.Solves t14575 goal := N14575.conclusion
theorem solve14574 : AffineWireTree.Solves t14574 goal := AffineWireTree.combine t14574 l14574 goal solve14575 solve14576
theorem solve14573 : AffineWireTree.Solves t14573 goal := N14573.conclusion
theorem solve14572 : AffineWireTree.Solves t14572 goal := N14572.conclusion
theorem solve14571 : AffineWireTree.Solves t14571 goal := N14571.conclusion
theorem solve14570 : AffineWireTree.Solves t14570 goal := AffineWireTree.combine t14570 l14570 goal solve14571 solve14572
theorem solve14569 : AffineWireTree.Solves t14569 goal := AffineWireTree.combine t14569 l14569 goal solve14570 solve14573
theorem solve14568 : AffineWireTree.Solves t14568 goal := N14568.conclusion
theorem solve14567 : AffineWireTree.Solves t14567 goal := AffineWireTree.combine t14567 l14567 goal solve14568 solve14569
theorem solve14566 : AffineWireTree.Solves t14566 goal := N14566.conclusion
theorem solve14565 : AffineWireTree.Solves t14565 goal := AffineWireTree.combine t14565 l14565 goal solve14566 solve14567
theorem solve14564 : AffineWireTree.Solves t14564 goal := AffineWireTree.combine t14564 l14564 goal solve14565 solve14574
theorem solve14563 : AffineWireTree.Solves t14563 goal := N14563.conclusion
theorem solve14562 : AffineWireTree.Solves t14562 goal := N14562.conclusion
theorem solve14561 : AffineWireTree.Solves t14561 goal := AffineWireTree.combine t14561 l14561 goal solve14562 solve14563
theorem solve14560 : AffineWireTree.Solves t14560 goal := N14560.conclusion
theorem solve14559 : AffineWireTree.Solves t14559 goal := N14559.conclusion
theorem solve14558 : AffineWireTree.Solves t14558 goal := AffineWireTree.combine t14558 l14558 goal solve14559 solve14560
theorem solve14557 : AffineWireTree.Solves t14557 goal := AffineWireTree.combine t14557 l14557 goal solve14558 solve14561
theorem solve14556 : AffineWireTree.Solves t14556 goal := N14556.conclusion
theorem solve14555 : AffineWireTree.Solves t14555 goal := N14555.conclusion
theorem solve14554 : AffineWireTree.Solves t14554 goal := N14554.conclusion
theorem solve14553 : AffineWireTree.Solves t14553 goal := AffineWireTree.combine t14553 l14553 goal solve14554 solve14555
theorem solve14552 : AffineWireTree.Solves t14552 goal := AffineWireTree.combine t14552 l14552 goal solve14553 solve14556
theorem solve14551 : AffineWireTree.Solves t14551 goal := AffineWireTree.combine t14551 l14551 goal solve14552 solve14557
theorem solve14550 : AffineWireTree.Solves t14550 goal := N14550.conclusion
theorem solve14549 : AffineWireTree.Solves t14549 goal := AffineWireTree.combine t14549 l14549 goal solve14550 solve14551
theorem solve14548 : AffineWireTree.Solves t14548 goal := N14548.conclusion
theorem solve14547 : AffineWireTree.Solves t14547 goal := N14547.conclusion
theorem solve14546 : AffineWireTree.Solves t14546 goal := N14546.conclusion
theorem solve14545 : AffineWireTree.Solves t14545 goal := AffineWireTree.combine t14545 l14545 goal solve14546 solve14547
theorem solve14544 : AffineWireTree.Solves t14544 goal := N14544.conclusion
theorem solve14543 : AffineWireTree.Solves t14543 goal := N14543.conclusion
theorem solve14542 : AffineWireTree.Solves t14542 goal := AffineWireTree.combine t14542 l14542 goal solve14543 solve14544
theorem solve14541 : AffineWireTree.Solves t14541 goal := AffineWireTree.combine t14541 l14541 goal solve14542 solve14545
theorem solve14540 : AffineWireTree.Solves t14540 goal := AffineWireTree.combine t14540 l14540 goal solve14541 solve14548
theorem solve14539 : AffineWireTree.Solves t14539 goal := AffineWireTree.combine t14539 l14539 goal solve14540 solve14549
theorem solve14538 : AffineWireTree.Solves t14538 goal := AffineWireTree.combine t14538 l14538 goal solve14539 solve14564
theorem solve14537 : AffineWireTree.Solves t14537 goal := AffineWireTree.combine t14537 l14537 goal solve14538 solve14579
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
    have v8832 : Valid t8832 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e8832 : evalLinear l8832 x = signedMass w 5771 := eval_mask w 5771 l8832 (by decide +kernel)
    have v11714 : Valid t11714 x := by
      refine push_valid 38 t8832 ⟨negLinear l8832, true⟩ x v8832 ?_
      change 0 < evalLinear (negLinear l8832) x
      rw [evalLinear_neg, e8832]
      exact neg_pos.mpr (hneg 5771 (by decide))
    have e11714 : evalLinear l11714 x = signedMass w 4920 := eval_mask w 4920 l11714 (by decide +kernel)
    have v12104 : Valid t12104 x := by
      refine push_valid 38 t11714 ⟨negLinear l11714, true⟩ x v11714 ?_
      change 0 < evalLinear (negLinear l11714) x
      rw [evalLinear_neg, e11714]
      exact neg_pos.mpr (hneg 4920 (by decide))
    have e12104 : evalLinear l12104 x = signedMass w 7512 := eval_mask w 7512 l12104 (by decide +kernel)
    have v12105 : Valid t12105 x := by
      refine push_valid 38 t12104 ⟨l12104, false⟩ x v12104 ?_
      change 0 ≤ evalLinear l12104 x
      rw [e12104]
      exact hpos 7512 (by decide)
    have e12105 : evalLinear l12105 x = signedMass w 4921 := eval_mask w 4921 l12105 (by decide +kernel)
    have v12106 : Valid t12106 x := by
      refine push_valid 38 t12105 ⟨l12105, false⟩ x v12105 ?_
      change 0 ≤ evalLinear l12105 x
      rw [e12105]
      exact hpos 4921 (by decide)
    have e12106 : evalLinear l12106 x = signedMass w 1423 := eval_mask w 1423 l12106 (by decide +kernel)
    have v14064 : Valid t14064 x := by
      refine push_valid 38 t12106 ⟨negLinear l12106, true⟩ x v12106 ?_
      change 0 < evalLinear (negLinear l12106) x
      rw [evalLinear_neg, e12106]
      exact neg_pos.mpr (hneg 1423 (by decide))
    have e14064 : evalLinear l14064 x = signedMass w 4785 := eval_mask w 4785 l14064 (by decide +kernel)
    have v14354 : Valid t14354 x := by
      refine push_valid 38 t14064 ⟨negLinear l14064, true⟩ x v14064 ?_
      change 0 < evalLinear (negLinear l14064) x
      rw [evalLinear_neg, e14064]
      exact neg_pos.mpr (hneg 4785 (by decide))
    have e14354 : evalLinear l14354 x = signedMass w 4412 := eval_mask w 4412 l14354 (by decide +kernel)
    have v14536 : Valid t14536 x := by
      refine push_valid 38 t14354 ⟨negLinear l14354, true⟩ x v14354 ?_
      change 0 < evalLinear (negLinear l14354) x
      rw [evalLinear_neg, e14354]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e14536 : evalLinear l14536 x = signedMass w 3470 := eval_mask w 3470 l14536 (by decide +kernel)
    have v14537 : Valid t14537 x := by
      refine push_valid 38 t14536 ⟨l14536, false⟩ x v14536 ?_
      change 0 ≤ evalLinear l14536 x
      rw [e14536]
      exact hpos 3470 (by decide)
    exact solve14537 x (fun j => hw.nonneg _) (weights_mass w hw) v14537
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
