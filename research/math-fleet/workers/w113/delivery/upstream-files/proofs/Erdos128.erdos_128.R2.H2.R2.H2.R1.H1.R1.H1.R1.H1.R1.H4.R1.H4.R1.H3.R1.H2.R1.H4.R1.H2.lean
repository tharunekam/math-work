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
def t14638 := AffineClosure.negative t14536 l14536
def l14638 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14639 := AffineClosure.positive t14638 l14638
def l14639 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t14640 := AffineClosure.positive t14639 l14639
def l14640 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t14641 := AffineClosure.positive t14640 l14640
def l14641 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t14642 := AffineClosure.positive t14641 l14641
def l14642 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t14643 := AffineClosure.positive t14642 l14642
def t14644 := AffineClosure.negative t14642 l14642
def l14644 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14645 := AffineClosure.positive t14644 l14644
def l14645 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t14646 := AffineClosure.positive t14645 l14645
def t14647 := AffineClosure.negative t14645 l14645
def t14648 := AffineClosure.negative t14644 l14644
def t14649 := AffineClosure.negative t14641 l14641
def t14650 := AffineClosure.negative t14640 l14640
def l14650 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t14651 := AffineClosure.positive t14650 l14650
def t14652 := AffineClosure.negative t14650 l14650
def t14653 := AffineClosure.negative t14639 l14639
def l14653 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t14654 := AffineClosure.positive t14653 l14653
def l14654 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,-1,-1]
def t14655 := AffineClosure.positive t14654 l14654
def l14655 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t14656 := AffineClosure.positive t14655 l14655
def l14656 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t14657 := AffineClosure.positive t14656 l14656
def l14657 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t14658 := AffineClosure.positive t14657 l14657
def t14659 := AffineClosure.negative t14657 l14657
def l14659 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14660 := AffineClosure.positive t14659 l14659
def t14661 := AffineClosure.negative t14659 l14659
def t14662 := AffineClosure.negative t14656 l14656
def l14662 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t14663 := AffineClosure.positive t14662 l14662
def t14664 := AffineClosure.negative t14662 l14662
def l14664 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14665 := AffineClosure.positive t14664 l14664
def t14666 := AffineClosure.negative t14664 l14664
def t14667 := AffineClosure.negative t14655 l14655
def l14667 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t14668 := AffineClosure.positive t14667 l14667
def l14668 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t14669 := AffineClosure.positive t14668 l14668
def t14670 := AffineClosure.negative t14668 l14668
def t14671 := AffineClosure.negative t14667 l14667
def l14671 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t14672 := AffineClosure.positive t14671 l14671
def l14672 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14673 := AffineClosure.positive t14672 l14672
def t14674 := AffineClosure.negative t14672 l14672
def t14675 := AffineClosure.negative t14671 l14671
def l14675 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14676 := AffineClosure.positive t14675 l14675
def t14677 := AffineClosure.negative t14675 l14675
def t14678 := AffineClosure.negative t14654 l14654
def l14678 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,1,-1,-1,-1,-1]
def t14679 := AffineClosure.positive t14678 l14678
def l14679 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1]
def t14680 := AffineClosure.positive t14679 l14679
def l14680 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14681 := AffineClosure.positive t14680 l14680
def l14681 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14682 := AffineClosure.positive t14681 l14681
def t14683 := AffineClosure.negative t14681 l14681
def t14684 := AffineClosure.negative t14680 l14680
def l14684 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14685 := AffineClosure.positive t14684 l14684
def t14686 := AffineClosure.negative t14684 l14684
def t14687 := AffineClosure.negative t14679 l14679
def l14687 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t14688 := AffineClosure.positive t14687 l14687
def l14688 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,1,1,-1,-1]
def t14689 := AffineClosure.positive t14688 l14688
def l14689 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14690 := AffineClosure.positive t14689 l14689
def t14691 := AffineClosure.negative t14689 l14689
def t14692 := AffineClosure.negative t14688 l14688
def l14692 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14693 := AffineClosure.positive t14692 l14692
def t14694 := AffineClosure.negative t14692 l14692
def t14695 := AffineClosure.negative t14687 l14687
def l14695 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t14696 := AffineClosure.positive t14695 l14695
def t14697 := AffineClosure.negative t14695 l14695
def l14697 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t14698 := AffineClosure.positive t14697 l14697
def l14698 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14699 := AffineClosure.positive t14698 l14698
def t14700 := AffineClosure.negative t14698 l14698
def t14701 := AffineClosure.negative t14697 l14697
def l14701 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14702 := AffineClosure.positive t14701 l14701
def t14703 := AffineClosure.negative t14701 l14701
def t14704 := AffineClosure.negative t14678 l14678
def l14704 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14705 := AffineClosure.positive t14704 l14704
def t14706 := AffineClosure.negative t14704 l14704
def t14707 := AffineClosure.negative t14653 l14653
def l14707 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t14708 := AffineClosure.positive t14707 l14707
def l14708 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14709 := AffineClosure.positive t14708 l14708
def l14709 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14710 := AffineClosure.positive t14709 l14709
def t14711 := AffineClosure.negative t14709 l14709
def t14712 := AffineClosure.negative t14708 l14708
def l14712 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14713 := AffineClosure.positive t14712 l14712
def t14714 := AffineClosure.negative t14712 l14712
def t14715 := AffineClosure.negative t14707 l14707
def l14715 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t14716 := AffineClosure.positive t14715 l14715
def l14716 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14717 := AffineClosure.positive t14716 l14716
def t14718 := AffineClosure.negative t14716 l14716
def l14718 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t14719 := AffineClosure.positive t14718 l14718
def t14720 := AffineClosure.negative t14718 l14718
def t14721 := AffineClosure.negative t14715 l14715
def l14721 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t14722 := AffineClosure.positive t14721 l14721
def t14723 := AffineClosure.negative t14721 l14721
def l14723 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14724 := AffineClosure.positive t14723 l14723
def t14725 := AffineClosure.negative t14723 l14723
end W113Vega13.C00

namespace W113Vega13.C00.N14643
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14643
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14643.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x17232a0c2f4ec,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013602]⟩,⟨2,0x14a43fe4f93f8,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0xd10f4d7f13c0,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201330207020306]⟩,⟨2,0x533583b4bd6c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x5425975aa108,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0xcad785b39678,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013202]⟩,⟨2,0x39d5e68d76c,0x1001012111001,[.raw 2 0x1f7757d 10 0x1330207020306013402]⟩,⟨2,0x7289d229bf84,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,0x7c88a39d6b60,0x110102001110,[.raw 2 0x35dff57 8 0x131020133020704]⟩,⟨2,0x14894c24a34bc,0x101001010021,[.raw 2 0x377ddfd 23 0x1380205350534052b14240a2304180216021402100f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14643.length) := [(0x3c3c69039120,3,20),(0xede320f0557c,13,55),(0x138f93af83d98,14,22),(0x450e4f930e70,14,34),(0x1dc337596b230,14,36),(0x166b9163d778c,14,45),(0xf3ea1cc1e5a8,14,56),(0xf6b1c9876720,16,22),(0xb532224ba190,18,36),(0xa7015ec4e4b8,18,43),(0x8d1ff97308308,20,35),(0x1fb034e336780,20,51),(0xc1c345063188,22,22),(0x13c36f759e198,22,31),(0x9caf8cf3d80f0,22,36),(0x33f14ffddcec,22,43),(0x24bfd80005368,22,46),(0x17b467d402cf8,22,47),(0x10a8e6e2819d4,22,53),(0x585ad7d2e20ec,22,56),(0x152196625f8,24,34),(0xa842dc2c6a6c8,24,47),(0xd015585bc0f0,24,48),(0x1fb1136d56cc4,24,49),(0xf5ba640ba51fc,24,50),(0x106ea98d84c14,24,52),(0x39110f09f2500,25,50),(0x17d4a7147894,25,52),(0xe3dcd011d140,25,55),(0x2c1513772d994,26,52),(0x12415895b60f8,29,50),(0x107e74a515f60,29,51),(0x16f2971295a44,29,55),(0x21a189af9f28,30,35),(0x6a5c00c44070,30,49),(0x59640c5fbfda0,31,34),(0x4a6f1df1d48,31,43),(0x265519aacc558,31,52),(0x7a46c66331a3e,31,55),(0x18e6b58292978,32,34),(0x2cd087406803c,32,47),(0x52264b3b94030,33,34),(0x494bd6ef82e14,34,44),(0x10b115d6139cc0,34,45),(0xc3ef653560240,34,51),(0x1db9e80d1b90,35,39),(0x1306cdad76e8c,36,46),(0x1ba7e5353b15a4,36,48),(0xb369740959052,36,55),(0x2790aa7922f2,39,51),(0x2edaa6199c04,39,52),(0xf8f17e762,40,43),(0x34f318982c7d,41,55),(0x1ae2ab6bccaf6,43,50),(0xe69b466cde64,43,51),(0x1ff92aa69c3b2,43,55),(0x17b796595acda,44,52),(0x347a0c8b33be4,45,46),(0x7015d34918b76,45,47),(0x5af8557d1dab2,45,56),(0x2774a1f3fdd00,46,51),(0xf6b796cf2f34,46,53),(0x1247d3e397318,46,54),(0x868d9556e1960,47,51),(0x29490ba86a38a,47,55),(0x7d53c58a7082a,48,51),(0x111258fe53703a,48,53),(0x5f1eaf5905bf0,49,49),(0x9156a0b55247a,50,50),(0xa66afe52e3e6,50,53),(0x1cce6c47e1075,50,55),(0x39b865ebedd76,51,56),(0x7fc205751899a,52,52),(0x58a7f2cb8960c,52,56),(0x2812eea18594c,53,53),(0x1a68cb228b5a4,53,55),(0x27682624a8410,53,56),(0x954b5c72affa0,54,54),(0x2c04d8313825e,55,56),(0x4f9f58b400d7e,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t14643 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14643

namespace W113Vega13.C00.N14646
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14646
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14646.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4fca4,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,58216,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201330207020306]⟩,⟨2,25691,0x110102001110,[.raw 2 0x35dff57 8 0x131020133020704]⟩,⟨2,0x32c75,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013202]⟩,⟨2,89575,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013602]⟩,⟨2,39735,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,25550,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,25412,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,57850,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013102]⟩,⟨2,28725,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1bf04,0x101201010011,[.raw 2 0x377ddf5 10 0x13a0134012f06013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14646.length) := [(341,0,0),(1812,0,1),(720,0,2),(1512,0,3),(1124,0,4),(2239,0,5),(2167,0,6),(909,0,7),(1407,0,8),(2190,0,9),(1145,0,10),(906,0,11),(149,0,12),(780,1,1),(1432,1,2),(1368,1,3),(1155,1,4),(1317,1,5),(1180,1,6),(1291,1,7),(1696,1,8),(2080,1,9),(1385,1,10),(1595,1,11),(787,1,12),(0xdbcc7,1,48),(330,2,2),(1585,2,3),(1137,2,4),(2160,2,5),(2051,2,6),(1433,2,7),(1477,2,8),(1851,2,9),(1397,2,10),(901,2,11),(367,2,12),(0xb5f6e,2,47),(0x2c4a8,2,50),(661,3,3),(1495,3,4),(1211,3,5),(1251,3,6),(1443,3,7),(1318,3,8),(1183,3,9),(1399,3,10),(1461,3,11),(1831,3,12),(0x54e73,3,13),(0x973d0,3,33),(16250,3,36),(0x1c1e21,3,54),(780,4,4),(1533,4,5),(1602,4,6),(1634,4,7),(1264,4,8),(972,4,9),(1514,4,10),(1201,4,11),(1494,4,12),(269,5,5),(612,5,6),(1525,5,7),(1464,5,8),(1084,5,9),(1496,5,10),(1984,5,11),(2403,5,12),(333,6,6),(1658,6,7),(1422,6,8),(922,6,9),(1541,6,10),(1900,6,11),(2326,6,12),(680,7,7),(1104,7,8),(738,7,9),(1332,7,10),(1200,7,11),(1962,7,12),(720,8,8),(1810,8,9),(1219,8,10),(1434,8,11),(1220,8,12),(1361,9,9),(1149,9,10),(1921,9,11),(788,9,12),(0x2fb45,9,50),(667,10,10),(1254,10,11),(1650,10,12),(524,11,11),(552,11,12),(0x8a1e6,11,53),(398,12,12),(0x228e4,12,22),(0xa4abd,12,48),(52736,14,53),(0x19043,16,22),(16722,16,53),(0x494da,16,57),(0x245b7,18,53),(0xa04af,22,36),(0x69fb3,22,47),(0x2113e,22,53),(36352,22,54),(0x552d4,22,58),(0x17dcbf,24,34),(0x932a5,24,36),(0x1b4c9,24,46),(0xf48ad,24,47),(0x7f53e,24,48),(0x1a25f3,24,50),(38349,24,52),(0x5b34c,24,55),(0x7a293,24,56),(11322,24,57),(0x23c92,25,48),(0x5b25d,26,48),(0x1e70a,29,52),(0x51a95,29,53),(0x46e1b,32,47),(0x1f378,32,52),(51131,34,36),(0x2aa19e,34,44),(0x4a8569,34,45),(0xb7e47,34,49),(0x34efcb,34,51),(0x1c33c3,34,52),(0x2f6bf,34,53),(0x83689,34,54),(0x4bda0a,35,46),(0x33e177,35,47),(0x2bfcdf,36,48),(0x3345e7,36,55),(8828,39,53),(0xcbaa4,43,57),(23642,46,46),(0x3afb4,46,51),(0x3f203,46,54),(0x863a0,46,56),(0xae88e,46,57),(0x34245,47,48),(0x8f02e,47,53),(0x25476,47,55),(0x13fcfb,47,57),(0x30db8,48,52),(0x55016,48,53),(64835,48,54),(0x1505d4,49,52),(0x19722,49,57),(0xdadb6,49,58),(0x168c31,50,50),(0x1ecc6c,50,51),(0x361ef,50,52),(0x195153,50,53),(0xa9fce,50,58),(0x6af5f,52,53),(0x53b68,52,57),(0x2730c,52,58),(0x1281a9,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(703,![38,0,34,-9,6,-37,-34,1,2,-10,2,26,40]),(95797,![2,2,1,0,-1,0,-1,-2,1,4,-1,1,-2]),(342,![17,20,6,-5,-13,-3,-7,-18,11,40,-8,10,-25]),(1334,![22,-31,-16,11,-5,-6,-15,40,21,2,24,6,-29]),(0x3d5bf,![1,-4,-3,-1,3,-2,3,-2,3,2,-3,0,1])]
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
theorem conclusion : AffineWireTree.Solves t14646 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14646

namespace W113Vega13.C00.N14647
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14647
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14647.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xc34837d55149a,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x8798802d8b5f2,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201330207020306]⟩,⟨2,0x11fd1bb46f3f18,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013202]⟩,⟨2,0x1c253660e593c,0x110102001110,[.raw 2 0x35dff57 8 0x131020133020704]⟩,⟨2,0x44ebd256cad6e,0x121011000011,[.raw 2 0x3775ff5 8 0x13202013a020404]⟩,⟨2,0x7c6d4be4214a2,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013602]⟩,⟨2,0x2e94d39a3a4d8,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,0x10786f3f3e346,0x120001011011,[.raw 2 0x37fdd75 33 0x13502693a4b3950340533693219301e2d502b012a01d222681808150a0e01b41b]⟩,⟨2,0x50f902ed54620,0x110110201110,[.raw 2 0x35d7f57 21 0x535053405321422021f021e041802100f11013302]⟩,⟨2,0x3bacb2aba51de,0x110001021011,[.raw 2 0x35fdf75 17 0x13502053905340a2202190618020e0a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14647.length) := [(0xa048a9f4fa59d8,3,24),(0x5c2952ce121b2c,3,29),(0x8be0e720870dc,14,26),(0xbab29e5b23a8,14,31),(0x2d699df5736d4,14,47),(0x6f360a706f2e6,14,54),(0x65c05b44a65d0,16,26),(0x16e8f925c9ae78,16,35),(0x326c0f7ca1a7e6,16,45),(0xa94f10ef9ac6,16,51),(0x31793163acf366,16,53),(0x24c3030d2b7954,16,58),(0xfc51448de289a,17,47),(0x5490dc69dde34,19,34),(0xda887e7856838,20,34),(0xab2ba3a09018,20,35),(0x2eb7afd62eab6e,23,58),(0x7c7a6855554d0,24,24),(0x34948ec7cee4,24,25),(0x38f4cf8f9ad38c,24,34),(0x100ab0af7a28754,24,36),(0x55a64839eddc,24,40),(0xe2012f803be8c,24,47),(0x1b8aa10ab1c7da,24,48),(0x8f6ddf624836d8,24,50),(0x9a388922c2028,24,58),(0x5eef3f9b81ac,25,25),(0xb8dbdc37ec6dc,25,34),(0x79ae2a0035294,25,36),(0x1fbdfedcd95cd4,25,48),(0x221fc9d1c03690,25,53),(0x1a878d3169ae0,25,58),(0x583edcd385114,26,34),(0x113da341da6d0c,26,58),(0x3eed66471b164,27,50),(0x9962fa45878ac,28,50),(0x14bd131c4a8a84,29,35),(0xd95baf8797920,29,50),(0x8bac14385cb64,30,53),(0x42d141031deaae,31,50),(0x16a879984284e0,31,52),(0x14a659237fa968,31,53),(0x40875851b41f24,33,34),(0x1c23b53b689be,34,39),(0x174ec2af58894,34,41),(0x1fb4e3bb0f230,34,44),(0x366a31a0137c1c,34,52),(0x1054def3068b6b8,35,36),(0x6062d47462a0,35,39),(0x1fb4e3bb0f230,35,46),(0x2715f26e252c20,35,49),(0x9367f5cf7a466,35,52),(0xfc0291a8d488,36,38),(0x6dd54fbb4d64d2,36,51),(0xc85cc74634882e,36,57),(0x1c6790ce05a4a,39,48),(0x91ea017c9b42,41,53),(0x42296eb92f73ba,44,47),(0x372b14ac14faa,44,49),(0x19e248f57ae10,44,52),(0x8d391a28986bc5,45,47),(0x2e6308795475f5,45,52),(0x229663fd52d4dc,45,53),(0x230c048db44a4,46,51),(0x53d9997644355d,46,53),(0x1bb019b96306ca,46,58),(0xb9b389880987e,47,48),(0x14b4f5aa55ff5f,47,51),(0xba5a3962dc27,47,54),(0x55bcd7b873434c,47,55),(0x2a84a3d91df520,48,53),(0x12675e3e8a9f1a,49,52),(0x7502485a4c6822,50,57),(0x81055541921bcb,52,52),(0x51d30b4c9c37a,52,53),(0x2b955c2eb481ab,52,54),(0xd80ceecddaabf,53,53),(0xde6e6a762fcc8,53,57),(0x4d09a5da937d9f,54,54),(0x5e477b07ff2030,54,58),(0x47cee05476926,56,58),(0xcc0e72824396b,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14647 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14647

namespace W113Vega13.C00.N14648
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14648.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xb4255348225892dc,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013202]⟩,⟨2,0xa60afac0fc5777a4,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013602]⟩,⟨2,0xa298f775779b8f28,0x110102000110,[.raw 2 0x35dffd7 12 0x13402013901370133020708]⟩,⟨2,0x84328b93a9a73a08,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x9318f4fa0ae19060,0x110101010021,[.raw 2 0x35dddfd 23 0xa3505340533052d28240a22081d020d0a042313013902]⟩,⟨2,0x1b8a75f1a74be4c0,0x110101012001,[.raw 2 0x35dddfd 6 0x13702013902]⟩,⟨2,0x6350a2e44c1a07ac,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,0x14859e6bab0609d8,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xe02397538c050c0,0x100102111100,[.raw 2 0x37df55f 10 0x1390137012c06012b02]⟩,⟨2,0x2e7bf127d37682d4,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x6914217d9ec83204,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013702]⟩,⟨2,0x14c929acdf6ec114,0x1001010101120,[.raw 2 0x1f7775f 23 0x139020a3505340533052d28240a22081d020d0a042313]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14648.length) := [(0x5775cc16e4b58558,10,18),(0x176b89e5de0b1e1f00,10,36),(0x56c72dcca7faea50,13,51),(0x1b86a347787bef58,14,14),(0x33e6203bcab1cf368,14,34),(0x147b4eec9da2dc900,14,36),(0x85f0bfd225912124,14,43),(0x2534a7e613ca2c068,14,45),(0x703c3389aa170340,14,53),(0x9c6347d3d4d839e4,14,54),(0x711c1c74d13514e4,15,47),(0x9f01beeedeada82c,16,51),(0x145f53167a9a950c8,16,53),(0x473d237478e79278,17,34),(0x17e31eeb43d6feeba,18,53),(0x1bdc5df436c8a343c,20,48),(0x3655e6bbfbc6e948,22,36),(0x4555c3549623f5c,22,43),(0xca2af87d9966ef7c,22,56),(0x26ada4cc28ef0c17c,22,57),(0x32da92ffc5e8b4e8,23,50),(0xa1e86cac59639154,24,34),(0x800491d7cee1651f0,24,36),(0x1205cc5c0557a69a,24,39),(0x27fd20fa5ae633e,24,40),(0x42ab0e0ab4a5a183c,24,47),(0xed5e9a80c7dd2820,24,48),(0x901e695d6b6564820,24,50),(0xb523388f815dcfba,24,57),(0x108b743d772b3e5e0,25,48),(0x6a23e5d66bfcfe44,25,50),(0xb5b559ad06eea2f0,25,53),(0x2ca153b87e3378ce0,26,34),(0x11c38cb52dea2b190,26,46),(0x396a0555c5ff31f6,28,52),(0x89e2829ac7c014e8,29,36),(0xd30c14cafc259d4,29,48),(0x131b5dd3f29f960f4,29,50),(0x4c962754599a8fa,29,52),(0xb842a694f9fd3c68,31,34),(0x835f38eb29cb35d8,31,53),(0x1242a416fe47d4648,32,34),(0x30fe60b78c0406ef0,32,36),(0x8adc99ed58478,32,47),(0x238f0d8b742a2730,32,48),(0xb03353df02d0b042,32,52),(0x17f4a480b0a29f68,32,55),(0x166350ef8bb617c90,33,34),(0x1b35fbca1bc3df02,34,42),(0x2a9fc4a1a5d743e10,34,44),(0x44564e1e507dabac,35,39),(0x18212bd1ef11ec68,36,38),(0x176de3686aa6fa3c,38,47),(0x716af536c0dc546,38,57),(0x4ad8aaf11866c3d0,40,55),(0x1b1005e28cc7da90,40,56),(0xd7c4fa53f337f26,41,51),(0x21aba85505026c30,41,55),(0x1e9da4c6f6bdae2,42,55),(0x1266215735e0e19ea,43,50),(0x25dff6632115018a7,43,53),(0x16216e5a8af001a56,43,57),(0xfc621b50bcefe098,45,46),(0x730980a6d4623befe,45,47),(0x156ade8691d8662ed,45,53),(0x2849b3513c554c614,46,51),(0x112b17a46a864f996,46,53),(0x1d9a745bc6988d89c,46,54),(0x2cc58de06aa01e4ae,46,57),(0x6f028a9c3be9dc2cc,47,51),(0x1d1ab842f124be904,48,49),(0x23e1e88f3b7f3beb0,48,51),(0x12dd71f3a1c867d8,48,53),(0x6d5929eecd411264,48,57),(0x5182cb04f772a32f1,49,52),(0x7b53aa3e15d417ae2,50,50),(0x8d3588d76fc9de24,52,52),(0x125cbfd6ceed09b57,53,53),(0x3d291a3c6fffb87c8,54,54),(0x135fcbc30c9934fba,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t14648 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14648

namespace W113Vega13.C00.N14649
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14649
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14649.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x142523e695f4,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0xc21e7e5cec4,0x1001010111021,[.raw 2 0x1f7757d 12 0x1370135012f020708013402]⟩,⟨2,0x438ed6d930,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,0x10262d0bd2a0,0x110101010021,[.raw 2 0x35dddfd 21 0x5370a350533052d1e24081d020f190f0137020304]⟩,⟨2,0x18db157468a0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013202]⟩,⟨2,0x1409833ca820,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013602]⟩,⟨2,0x35472f6690c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x4e545077a74,0x110101011021,[.raw 2 0x35ddd7d 25 0x23350531052f14240421021f0a1d0218061706103715013702]⟩,⟨2,0xe76b4b15e00,0x1001010200110,[.raw 2 0x1f77fd7 27 0x137024b354b33322f0229032832240196223220321f0a1c01e115]⟩,⟨2,0x68f98e85dc8,0x1001010100120,[.raw 2 0x1f777df 25 0x1370223350531052f14240421021f0a1d0218061706103715]⟩,⟨2,0x4993466cbfc,0x1001012111001,[.raw 2 0x1f7757d 10 0x1330207020306013402]⟩,⟨2,0x8873a932bf4,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201330207020306]⟩,⟨2,0x616c7001d54,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14649.length) := [(0x6e1aea2086e0,3,22),(0xf1836b79d3e0,3,24),(0x8895adb299d8,3,35),(0xa54d58ba0040,3,46),(0xa4bb41c25438,3,55),(0x253a25398e4a0,10,36),(0x12f9702db1e0,13,53),(0x602916c0df38,14,36),(0x5df7136cecc0,14,45),(0x188e02fa5a70,14,53),(0xf863af3eb28,14,54),(0x30fffcf4efe8,15,47),(0x11e04399617a,15,51),(0x796b0b630f2,16,51),(0x838102ea0e,16,53),(0x32b49d824d4c,18,53),(0x480efb72fc0,22,22),(0x5c3d629b0090,22,35),(0x1057c2cfbde8,22,36),(0x3582e8b3a74,22,45),(0x42db76e3b158,22,46),(0xad841b133b0,22,54),(0x61d5182b7d58,22,55),(0x8b7cab516e0,23,46),(0x981c2174b640,24,34),(0x3bd6985f04b0,24,35),(0x1590d4ded4040,24,36),(0x117d0d49d5c,24,40),(0x107691f5a5d8,24,46),(0x644c3d8d3ea0,24,47),(0x67da6c8e8600,24,48),(0x1047d3eb88bf0,24,50),(0x66878033428,25,48),(0x51b681b2a5a,25,53),(0x1420bf72c240,26,46),(0xbef4029a3e8,28,50),(0x3660386bf250,29,47),(0x308ec3881ecc,29,50),(0x61e964959110,31,34),(0x14d600cf2764,31,46),(0x844fc1b0cd78,32,36),(0x21a0a6abbc8,32,40),(0x1fdf51e58620,32,47),(0xce27aa49ee4,32,50),(0x109bba1ff48,34,40),(0xfeddb7647ff0,34,45),(0x2715cad7590e,34,51),(0xfadada9135c4,34,54),(0xdc98daeda4b8,35,35),(0x6e4c6d76d25c,35,46),(0x16f307cd9b1c,35,55),(0x7ada2cca0018,36,48),(0x1563a3c46e9a2,36,53),(0x114bdb87f4,40,40),(0x2fb13b7044c,40,46),(0x55b2b04c456,40,50),(0x804a048bc03,40,51),(0x13465c04d25,40,53),(0xd8db493cea8,43,48),(0x1e8bbb22546a,43,53),(0xed7ee2000560,45,47),(0x2409a40a9f57,46,51),(0x7ce8134a7afe,46,54),(0x10fcf99d31d4,46,55),(0x35f8110b781a,47,48),(0x100237385479b,47,51),(0x262462e851af,48,51),(0xce00b89fce5a,48,52),(0xcfe070974962,48,53),(0xba52fa75f69a,48,55),(0xc46522071b96,50,50),(0x4a5bf8b6e7ea,50,53),(0xe4df095c12,51,51),(0x37a282b541cf,51,54),(0xa517b235b681,51,55),(0x7842cc464a74,52,52),(0x6fe83de6cb8f,53,53),(0x1c5c3d7fac3c,53,55),(0x58a13617540a,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t14649 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14649

namespace W113Vega13.C00.N14651
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14651
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14651.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2415b,0x1001012111001,[.raw 2 0x1f7757d 10 0x1330207020306013402]⟩,⟨2,0x3e139,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x1e4d7,0x21011000011,[.raw 2 0x3f75ff5 10 0x13602012e0222020206]⟩,⟨2,89047,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,87556,0x1001102111000,[.raw 2 0x1f5f57f 27 0xf36053314310f300f2f052e14240a23021908180a031917012d02]⟩,⟨2,77754,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013602]⟩,⟨2,72853,0x110012000111,[.raw 2 0x35f7fd5 27 0x12d020f36053314310f300f2f052e14240a23021908180a031917]⟩,⟨2,97450,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013602]⟩,⟨2,49153,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14651.length) := [(6819,0,0),(12745,0,1),(13413,0,2),(13224,0,3),(12843,0,4),(12445,0,5),(12428,0,6),(13327,0,7),(13496,0,8),(12891,0,9),(13115,0,10),(13451,0,11),(12979,0,12),(72580,0,24),(0x234f9,0,54),(6582,1,1),(13091,1,2),(12984,1,3),(12800,1,4),(13060,1,5),(13089,1,6),(12619,1,7),(12811,1,8),(12913,1,9),(12802,1,10),(12731,1,11),(12891,1,12),(6970,2,2),(0x1b58e4,2,3),(12239,2,4),(12755,2,5),(12754,2,6),(12742,2,7),(13395,2,8),(12555,2,9),(13039,2,10),(13054,2,11),(13085,2,12),(7040,3,3),(11962,3,4),(13039,3,5),(12975,3,6),(12558,3,7),(13409,3,8),(12465,3,9),(13096,3,10),(12766,3,11),(13045,3,12),(0xf8673,3,22),(0x2a04d,3,35),(0xc6f48,3,46),(0x244858,3,51),(6959,4,4),(12794,4,5),(12755,4,6),(13395,4,7),(12648,4,8),(13376,4,9),(12806,4,10),(13232,4,11),(12924,4,12),(6702,5,5),(13326,5,6),(12491,5,7),(12620,5,8),(12819,5,9),(12821,5,10),(12445,5,11),(13013,5,12),(6681,6,6),(12498,6,7),(12589,6,8),(12852,6,9),(12818,6,10),(12469,6,11),(12947,6,12),(6812,7,7),(13198,7,8),(13126,7,9),(13099,7,10),(13498,7,11),(12837,7,12),(6770,8,8),(12872,8,9),(13090,8,10),(13292,8,11),(12799,8,12),(0x95992,8,53),(6634,9,9),(12860,9,10),(13089,9,11),(12729,9,12),(0x2ca9f7,9,36),(0x35554,9,55),(6537,10,10),(13039,10,11),(12993,10,12),(6730,11,11),(12874,11,12),(6650,12,12),(94700,12,53),(0x1ea94,14,55),(65517,16,22),(0x2a0ce,16,24),(0x48380,16,53),(0x3c4cd,18,24),(0x51bd2,19,53),(0x85011,21,34),(0x2f19d,22,24),(0x1c13e,22,26),(0x110cd3,22,36),(0x80181,22,55),(9332,24,31),(0x11f5f5,24,35),(0xa38f7,24,36),(0xa061e,24,46),(0x444b9,24,47),(0x4f298,24,49),(0x26073,24,54),(0x2adea,25,48),(57186,25,53),(0x1a9e39,26,34),(0x1ce63,26,46),(0x424ab,26,48),(2199,26,53),(0x1d37f,30,34),(81244,31,34),(0x2c36b,31,53),(0x1b847e,32,34),(0x3fc03,32,36),(0x5e05e,32,55),(94033,33,53),(0xe6776,34,35),(0x11e5aa,34,36),(79292,34,39),(0x1d8f4f,34,45),(0x29de2,34,49),(0x2710b7,34,51),(0x4c73bf,35,46),(0x259524,36,46),(0x35eb7a,36,47),(0x4c552,36,48),(0xeea62,36,52),(0x132d3d,36,53),(19002,40,47),(57184,43,53),(0x9c969,44,47),(0x713ab,44,52),(0x2df77,44,54),(0xc1755,45,47),(10004,46,46),(0xbfa66,46,47),(0x24e7b,46,49),(0x64c33,46,51),(0x10d66f,46,53),(0x179d4c,47,48),(0x839b3,47,51),(0x37ed4,47,54),(0x119cc8,48,49),(0x2d0e2,48,51),(12472,48,52),(0x10128c,48,55),(0x4d90a,49,51),(0x159a64,49,53),(0x13016d,50,54),(0xdaddc,51,54),(0x188f41,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(771,![39,-16,9,-8,17,-34,-34,40,28,9,10,39,-3]),(1715,![4,-18,-6,1,0,3,3,12,-18,-24,19,-2,40]),(63999,![1,3,4,-2,2,-1,-1,-3,-2,0,-2,0,3]),(248,![12,27,40,-20,23,-10,-10,-25,-17,0,-19,3,28]),(87,![16,3,34,40,-35,-2,-2,-12,19,-17,6,-2,4])]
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
theorem conclusion : AffineWireTree.Solves t14651 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14651

namespace W113Vega13.C00.N14652
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14652
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14652.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4d130,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x2a204,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201330207020306]⟩,⟨2,39191,0x1001102111000,[.raw 2 0x1f5f57f 27 0x5370a36053314310f300f2f052e0a24041906180a031917012d02]⟩,⟨2,0x23a69,0x21011000011,[.raw 2 0x3f75ff5 10 0x13602012e0222020206]⟩,⟨2,0x1de9f,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,42123,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013602]⟩,⟨2,5165,0x10110201100,[.raw 2 0x3dd7f5f 17 0x1370205350a30052d021a02160613140d]⟩,⟨2,0x26435,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14652.length) := [(3490,0,0),(5969,0,1),(6464,0,2),(6094,0,3),(5851,0,4),(5181,0,5),(5318,0,6),(6522,0,7),(6671,0,8),(6516,0,9),(5875,0,10),(6805,0,11),(5548,0,12),(3286,1,1),(6353,1,2),(6479,1,3),(5106,1,4),(6232,1,5),(6189,1,6),(5217,1,7),(5938,1,8),(6377,1,9),(5452,1,10),(6012,1,11),(5689,1,12),(0x32d02b,1,48),(0x1d20d3,1,55),(3244,2,2),(6362,2,3),(5364,2,4),(5750,2,5),(5734,2,6),(5754,2,7),(6328,2,8),(6488,2,9),(5615,2,10),(0xdedce,2,11),(5531,2,12),(0x1a1d74,2,16),(0x49e50b,2,34),(3216,3,3),(5245,3,4),(6108,3,5),(5989,3,6),(5394,3,7),(6060,3,8),(6357,3,9),(5533,3,10),(6161,3,11),(0x22c431,3,12),(0xd56e9,3,14),(14694,3,24),(0x660dcc,3,34),(0x2b5fef,3,46),(3548,4,4),(5684,4,5),(5588,4,6),(6922,4,7),(5856,4,8),(5299,4,9),(6632,4,10),(5802,4,11),(6262,4,12),(3386,5,5),(6314,5,6),(5229,5,7),(5392,5,8),(5652,5,9),(5824,5,10),(5442,5,11),(6028,5,12),(3372,6,6),(5221,6,7),(5505,6,8),(5878,6,9),(5741,6,10),(5281,6,11),(6225,6,12),(0x104439,6,47),(3591,7,7),(6332,7,8),(5724,7,9),(6497,7,10),(6368,7,11),(5985,7,12),(3243,8,8),(6346,8,9),(5888,8,10),(6568,8,11),(5674,8,12),(3292,9,9),(5547,9,10),(6408,9,11),(5646,9,12),(3159,10,10),(5874,10,11),(6135,10,12),(3389,11,11),(5522,11,12),(0x60bdf,11,14),(0x162175,11,24),(0x17f850,11,29),(0x13a768,11,45),(0x5eeab,11,48),(0x58cc3,11,51),(0x219a70,11,55),(3114,12,12),(0xd9b34,12,24),(0x7fc7ee,12,34),(0x1b5720,12,48),(41285,13,48),(34542,14,16),(0x130c13,14,36),(37538,16,22),(0x1c8c3,16,51),(0xaa3f8,16,53),(3576,18,29),(0x8a3ee,19,53),(64206,23,47),(0x100d73,24,34),(0x60327,24,36),(0x3fe88,24,46),(0x91e87,24,47),(51770,24,53),(0x19389,25,53),(0x8ac04,26,34),(22857,26,48),(0x2dd20,26,49),(0xc3bf4,26,52),(0x50e74,26,53),(0x1ba2c,27,47),(65221,29,31),(0x3bb30,29,45),(0x37906,29,55),(0x85818,31,47),(0x18981,32,47),(35042,33,47),(0x2c6db,33,53),(0x6d401b,34,36),(0x7a793,34,44),(0x43ca6,34,45),(0x2d862f,34,51),(0x11b058,34,55),(0x194848,35,46),(0x396cd6,36,46),(0x1ea796,36,48),(0x161989,36,52),(0x826c0,36,53),(0x42018b,36,55),(0x135f5d,44,47),(0x32f7b,44,52),(94981,44,53),(0x6f2ba,45,47),(0x2d14c,46,46),(0x56337,46,47),(34112,46,48),(0x11fd13,46,51),(0xf8ab3,46,53),(0x615e0,46,55),(0x1a0021,47,51),(0x2c461,47,54),(0x5101e,48,48),(0x9c81f,48,52),(0x2b688,51,52),(0x1f50ca,52,52),(0x4ce74,52,53),(0x76783,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(34103,![3,-2,0,-1,3,-3,-3,4,2,0,1,2,0]),(283,![28,-20,2,-12,25,-28,-28,40,20,1,14,23,-4]),(0x2c2b0,![1,2,3,-1,1,-1,-1,-2,-1,-2,0,0,4]),(147,![32,28,34,28,-40,-11,-9,-15,23,36,-23,30,-23]),(1209,![10,-6,-7,-13,-6,-40,39,-1,8,21,-7,-18,19])]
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
theorem conclusion : AffineWireTree.Solves t14652 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14652

namespace W113Vega13.C00.N14658
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14658
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14658.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x153e81d2b343bcf2e00c,0x1001210111000,[.raw 2 0x1f7757f 18 0x13a01360132012f012e0a0134012f012d06]⟩,⟨2,0x2865d558c614125d8ca0,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,0x1b7e1b57f0c918db096d8,0x1000120111100,[.raw 2 0x1fdf55f 15 0x13a01390136012e0207020b013202]⟩,⟨2,0xd6b127c1ce630168a544,0x1001120111000,[.raw 2 0x1f5f57f 14 0x13a01360132012f012e0a012d02]⟩,⟨2,0x3744c543cd709ed30004,0x1000102111100,[.raw 2 0x1fdf55f 25 0x193a0f3914361e331931192e041f0219021502112815013202]⟩,⟨2,0x1b6e8d9c8f19f992c0194,0x1001010100120,[.raw 2 0x1f777df 19 0x1360201380137012e012d022402220201020f]⟩,⟨2,0x389a11e5f76e77400468,0x1001010200110,[.raw 2 0x1f77fd7 31 0x1360205390a380a370a2e0f2d0228018c2478231422102102201a1c018219]⟩,⟨2,0x6a7e88c93675c3f08dbc,0x100102111100,[.raw 2 0x37df55f 27 0xf3a053905380f310f300a2c0a230220041f021a02122317012b02]⟩,⟨2,0x113c2f3ac03405203bf40,0x110101011021,[.raw 2 0x35ddd7d 19 0x1380137012e012d022402220201020f013602]⟩,⟨2,0x3e6be92ae2f05ee83740,0x110101211001,[.raw 2 0x35ddd7d 31 0x5390a380a370a2e0f2d0228018c2478231422102102201a1c018219013602]⟩,⟨2,0x1e1de4c1353928dd57538,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x1694c1e74af4fd6d74170,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13a01310130012f012b0a012d02]⟩,⟨2,0x47931ea116df220ba2c4,0x1001012111001,[.raw 2 0x1f7757d 31 0x143a05380a3619330a30052e142d0f2b0128061a021904175003371b013402]⟩,⟨2,0xddd92bc36357b42426f8,0x111021000011,[.raw 2 0x357dff5 15 0x13202013a01390136012e0207020b]⟩,⟨2,0xee9090a73ef73e359868,0x110102000110,[.raw 2 0x35dffd7 31 0x13402143a05380a3619330a30052e142d0f2b0128061a021904175003371b]⟩,⟨2,0x1e9f3012dcbd8c7098d4,0x102101011001,[.raw 2 0x37ddd7d 8 0x138020136020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14658.length) := [(0x2b9ee26c3c331773bc080,3,13),(0x877816a394871d7f79d48,3,15),(0x346cb321c5d71bf66005c,11,45),(0x2c95e3c7bc189464c3f60,13,35),(0x1b59a0a848e4d11195754,13,56),(0x21ecf3a4e38c8a413464c,13,57),(0x436f314e283d7ccb7a758,14,34),(0x23911a6bae4a9237ebaf8,14,35),(0x834bab14d19a6a109874,14,45),(0x885e2c1cdd1e903c91a80,15,36),(0x26c42867d9bc7954dc5a8,15,46),(0xb87b71233a9a29436c0c,16,45),(0x2af75e5f5115337549b8,16,48),(0x10f74130251aae690f0e8,16,55),(0xbcf059ac3d39061093590,17,34),(0x2a31e71ba9d3d8faac24c,17,46),(0x3369d419f475bb4c89ad8,18,46),(0x5eba022cc46b29fbd808,19,46),(0xf25535f4251b7fb1c9c0,19,48),(0xd24fc0439192d6ce4f98,19,55),(0x7636d1d7c5b5f270b29a0,20,35),(0x1e0dfc8bc1a1ebab15870,20,46),(0x2db2d8f30c776acac60b0,21,34),(0x18624bc94890a543fb800,22,34),(0x3583e816f83fda6005084,22,54),(0xaed0db62f833f94d4688,24,35),(0xb1ae6c32f55a2c8d9e648,24,36),(0x323936a5255b0bad5a19c,25,48),(0x27d0ada9ab5663ce72140,25,55),(0x4eff1b39b215527f7864,25,56),(0x55271538e93716c5d1ec,26,26),(0x6c9e3e82542f7b8913368,26,34),(0x6bf79dff826118024c8e8,26,46),(0x2c938bf6b367a82dbfa08,26,48),(0x12bac3dded89e8f1a5774,26,57),(0x27e37995c22bf466000b0,29,35),(0x1c876e4874ad58725c778,29,36),(0x805cd07a6f98622d43ac,29,51),(0x2c4059a6524bfc8f7a968,29,58),(0x293ef6d00bae5b3d155c8,32,34),(0x8a4c1f893552e05c9fa58,32,36),(0x23f7080d68e5082c4d8d4,32,47),(0x5f586a6d5b8ae8c7f9d0,32,54),(0x15cb1bc87255eb0371ba8,32,56),(0x1a62494f626c7c7b55ad8,33,34),(0x5283dddf0895861e7f28,33,46),(0x2e0837c2f93b7ef523be8,33,56),(0xbd521a0ecec4ead1dd04,34,38),(0x1a79fc78d250301a5e20,34,40),(0xef1cd48c679f5e06b6458,34,57),(0x1a9ad10360055799c5028,35,53),(0xb755cf3662f569037b214,36,55),(0x1b787ef4c32a05adddc3c,36,58),(0x5a57bf5e25302d181a4e,39,48),(0x24b85ab8252137079ee2,39,55),(0x970fb637313a71c4a632,39,58),(0x3477f5be77dd896e701,40,40),(0xd0a1daaebfd1bc4dfb8,40,43),(0x11f821d94abc6e7eb312,40,46),(0x5238fdb394a5fef854d8,40,50),(0x442fe75f90d3698c0ebe,40,51),(0x4dccc3a8d268f9b12518,40,53),(0x356c5e7060c48ad414ed4,45,45),(0x524e2e38f532bb2bd5a8c,46,46),(0xbac63d51139f5ec39ccf4,46,55),(0x3b2086e92183e4039a54e,47,55),(0x12bba47b5326a15de87978,47,58),(0x12eb832b2566bb546c4f6,48,48),(0x76bc73e3d78f1784b5134,51,53),(0x11b87fa36a13cfac916ea,51,56),(0xaeaf7febafdf62833a22f,52,52),(0x5729395469fe3f387948,52,58),(0x595f905ce44efdc16908,53,58),(0x17f22cbbad7d8db1ecdae,54,54),(0x3204017b8245532418ffa,57,57),(0x85d1b3822608201df3004,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14658 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14658

namespace W113Vega13.C00.N14660
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14660
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14660.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x6e1c40d1da81b256503476c,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0134012f06013202]⟩,⟨2,0xc39760368ac70999f730498,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404013202]⟩,⟨2,0x2c4dbbb52b824830a9ed482,0x111021000011,[.raw 2 0x357dff5 8 0x13202013b022404]⟩,⟨2,0x67a98701fbee706bf0a0124,0x112011000011,[.raw 2 0x35f5ff5 10 0x13202013b0134012f06]⟩,⟨2,0x502dbd78a22ed44eec6b39e,0x110101000211,[.raw 2 0x35ddff5 10 0x134012f012d06013b02]⟩,⟨2,0xbc98b1f14bcd0bb8519af30,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201330207020306]⟩,⟨2,0x111ffdb0088d8748b5afb11c,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x711809bf9eca4a5807d8982,0x1001010111200,[.raw 2 0x1f7757f 10 0x13b020134012f012d06]⟩,⟨2,0x11ba3f8ce764fbeca175be4,0x111201000011,[.raw 2 0x357dff5 12 0x1340132012f06013b022404]⟩,⟨2,0x1b54074f82a33f14e6903c2,0x110101011021,[.raw 2 0x35ddd7d 19 0x1380137012e012d022402220201020f013602]⟩,⟨2,0x330d2e52fef76b800be3f8e,0x110101211001,[.raw 2 0x35ddd7d 31 0x5390a380a370a2e0f2d0228018c2478231422102102201a1c018219013602]⟩,⟨2,0x2d4af8eac3eaeb5dc6d5c92,0x112101011001,[.raw 2 0x35ddd7d 8 0x138020a04013602]⟩,⟨2,0x66498ab4d09654025d9af1e,0x1001010100120,[.raw 2 0x1f777df 19 0x1360201380137012e012d022402220201020f]⟩,⟨2,0x3a1834847accb6688d72a48,0x1002010100110,[.raw 2 0x1ff77d7 8 0x136020138020a04]⟩,⟨2,0x5387526b9a5f2f7d82c9846,0x1001010200110,[.raw 2 0x1f77fd7 31 0x1360205390a380a370a2e0f2d0228018c2478231422102102201a1c018219]⟩,⟨2,0x6fea8812321f3afc4a13ede,0x1001012111001,[.raw 2 0x1f7757d 10 0x1330207020306013402]⟩,⟨2,0x214278bca0cc89b88189da,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13b0134012f06012d02]⟩,⟨2,0x30cab943f1297c34da721f2,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13701350130022402030a012d02]⟩,⟨2,0x1df326af69f058af88eb09c,0x102101011001,[.raw 2 0x37ddd7d 8 0x138020136020a04]⟩,⟨2,0x12c079334ee93b5d683e66e,0x101201011001,[.raw 2 0x377dd7d 10 0x1380201360224020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14660.length) := [(0x33383fb543f9dbed44aef49c,3,13),(0x15c2b17aa8231f90d29a43c,3,38),(0x6ddc9fe4f94409a1bacf568,13,35),(0x4268ea4173ff0743d398680,13,56),(0x31ef3c41ff8ff05e8ee059a,13,57),(0x8766fd943b4c5f3a357fa2c,13,58),(0x5e43dad97effccfda09d7930,14,34),(0x1b34dee607792ea0b97327d8,14,36),(0x5eee0861387c01c23bdf4f2,15,57),(0xdaf834fb0a346175ca95978,16,35),(0xdd5c4271eb1da4942cff9fe,16,45),(0x2d63805ac361e2890dd8884e,16,59),(0x2e3819eaa70c75e3ef903730,17,34),(0x17a2ab7405eab94157f98032,18,46),(0x8e8a2c469c38f04ab6cbf78,20,35),(0xc5c2ac64e812bf1cc156cc,20,51),(0x5094ff1ff6e6971c5b37f0,21,34),(0x27c96f8bc42dc6a5a170fee,22,54),(0x284a7f8ffb734b8e2d9bf8,25,55),(0x6f89ae0cb4639a39e8d6fa,25,56),(0x763f3bd4b13214adc6c6278,25,58),(0x19e296e8891a52df690b1bb0,25,59),(0x32d217c6fdeb751e052a564,26,26),(0x3111dc143c83120cc049475c,26,34),(0x178afa64c011ba447496f4d8,26,35),(0x3bf4dc00284dd25ba0edb79a,26,46),(0x924b7c765a4e995157e9244,26,48),(0x284fce8338afc208030f6c,26,58),(0xfe2952f0a1092c563b821a8,27,36),(0xf53bab4aec8f747242f363e,29,46),(0xe8ece177864fe2816e9f916,29,51),(0x3c920f088eb28dd01a114528,31,34),(0x22d9fb4d91100cd3a8e1f932,31,45),(0xd52a0c52fd6b972ff464ae,31,53),(0x2887873c441eabfb7a64472,31,57),(0x38e10d12dd27c8ec0c3c4bc8,32,34),(0x509383ff49ec56840f74a75c,32,36),(0x9b6c17ce74d50a9802caff8,32,53),(0x4ca48a51ac670d60b7e0f8c,32,56),(0x261e68f881ced60d1f55190c,33,34),(0x2b68f02c012fb40509ce1ffa,33,46),(0x314c7e6f85a3556e7a101bc,33,56),(0x31c68d6c4899ab528117e6e,34,38),(0x2199be1edf4ea110521b680,35,39),(0x6f04e7253ac409a44a8570e,35,41),(0x60e8e1a17713da676d68504,36,38),(0x3d796b49ce45293164394ed,39,46),(0xa61006444667ff13cbb04e,39,48),(0x1cf1560897c47f94d1ba4ea,39,55),(0x5efc103fa00b0ca3650e89,40,40),(0x43d834b10e9e6ddcee6362,40,51),(0x2d36cab1be0016d3f7a4da,40,53),(0x10a34d25a39e43a68614ac9,40,55),(0x5b419d83502e6b6a3a815,40,56),(0x15d364c75b0cf49a1e9d90e,41,51),(0x24796e98ca6bfd9aebab90,42,45),(0x2ef0b8a51c74d91edf0e633f,44,56),(0x482a200a02f644c45ae19bc,44,58),(0x3ef14b85b3ff2664d1ec28c,45,45),(0xdd8ad1efc77b2d2a31b8a754,45,58),(0x26ab4817a4b2cb41c963d3d2,46,46),(0xb8af5fa59c6ba7a8208d8ac,46,55),(0x1fce7179a2b38e547c4bc754,47,59),(0xbacf63c10dbf01a4383214a,48,48),(0x2f40626ef9a726022c31b9ed,48,54),(0x2337b8a8228d03efff99e4eb,48,55),(0x2aba4bb034b8217874df080a,48,58),(0x15f1c9fa28aa292957830395,50,51),(0x33fdab8d7710a27796e91ed2,52,52),(0x350a5e935e261119d4c74d63,53,53),(0x1e81f8281370721e12eb682e,54,55),(0x2cb6ea283038cbcccdfb0f2b,57,57)]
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
theorem conclusion : AffineWireTree.Solves t14660 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14660

namespace W113Vega13.C00.N14661
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14661
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14661.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x76ea2e94ef04c8f5132,0x110101010021,[.raw 2 0x35dddfd 10 0x13b0204040136020304]⟩,⟨2,0xd289357762921ab2648,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x69b49964af90862c79e,0x111011000012,[.raw 2 0x3575ff7 6 0x13202013902]⟩,⟨2,0x193058e0482568581f8,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0xafd8af0f093a2aedabc,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x949a1aa19e47de74ea,0x1001010111120,[.raw 2 0x1f7755f 10 0x1360204020306013b02]⟩,⟨2,0x21b18ef41b0d08fd968,0x1001012111001,[.raw 2 0x1f7757d 10 0x1330207020306013402]⟩,⟨2,0x3e70ed7d128273c338,0x110101211001,[.raw 2 0x35ddd7d 31 0x233b05390538053702280a241423142204211020021f0a1a02193c1b013602]⟩,⟨2,0x2f4f438667f7caf6636,0x112101011001,[.raw 2 0x35ddd7d 8 0x138020a04013602]⟩,⟨2,0xd357b3cb4a2468185c,0x1001010200110,[.raw 2 0x1f77fd7 31 0x13602233b05390538053702280a241423142204211020021f0a1a02193c1b]⟩,⟨2,0x24dbbd370eb69274c7e,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d020f3b053705360a330530052e021e081814030f13]⟩,⟨2,0x159100beb00b89cfbf2,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14661.length) := [(0x383b6be30bf0d3965e00,11,57),(0xc94ab4bb091a204f4b2,13,51),(0xa5d3bb64c9edd99e5ae,13,56),(0x69057ad1a78582ae474,14,54),(0x3f090ff73258b3e0e1a,15,35),(0xec770507d40f3f71f5,15,40),(0xeacb73e60875ed76cdd,15,46),(0xd802c942c0cbf6da448,15,56),(0x203caa9d1201440f3a1,15,57),(0x87f78e3027cb4d67ba5,15,59),(0xf5df07650e008656d16,16,45),(0x5938f420fbca67a45e,16,55),(0x113d8c03a6d1dcb32c4c,17,35),(0x44f64ca17bc07a6455c,17,46),(0x1074435bbc831130704,18,34),(0xff7b6f1bec8f9c20b88,18,35),(0x12e7f20bf98c76ed162,18,45),(0xb79947e9d3ab2d01156,18,46),(0x650c23d1934bfaf34b8,19,46),(0x82fefc975b03b994060,20,35),(0x7dddd3e6d82e73dc5b0,20,46),(0x27b7e8b18d7aa4ec5470,22,35),(0xf4b0821d318e80d0ce8,22,45),(0x13cbf02fcbcbf63d97ca,22,46),(0x452fafc0b0afe2b8538,24,32),(0xadd96f97aaf479e460,24,38),(0x87b22672e6388ad908,24,40),(0x43487ecc118a17d611c,24,48),(0x29b1738884a265bc7984,24,53),(0x11729582f3da4c6d4370,25,34),(0x3d88082b58638088a24,25,51),(0x53a0332e562b895bbf2,25,55),(0x21b9785aa17f8d58424,25,56),(0xa28d91f5aaea28567a0,25,58),(0x107dd4789fe3aab568b0,26,34),(0x2db16d8fdc49ea269908,26,35),(0x1dda4c48209014b2531c,26,46),(0x19da61f3f28334f60d8,26,48),(0x2622cb5bf76178aa5c8,27,35),(0x5449d8401ad7eb50a0c,28,35),(0x53df85a1b69fefb516c,29,35),(0xd6e657f9f993201d954,29,48),(0x2b5d1696aadea32de8be,29,59),(0x14fcaeaea5e851b54ca,30,55),(0xf41d22b1a48839d21a8,31,34),(0x13d5cf4f2dea71489f9a,31,45),(0x241aa12641b885666464,32,36),(0x41b0179962cdbb666b4,32,44),(0x189fea6a1909d6a6ee0,32,56),(0x265ad12eca58adb8ef56,32,59),(0x169c63a342fc08ea53c,33,34),(0xb30ca731cdbea6f98d2,33,46),(0xc98e5f5adcb7b1680ee,33,48),(0x63554cc10e228d38dea,33,59),(0x2e61f06ff239c1cfb1a,34,57),(0x28e8b622c5634957ec0,35,38),(0xebb12aa3efca6b4902,35,39),(0x4021bc5c757341802ce,35,42),(0x3c51a350c80da6623df8,36,55),(0x4443a6c9372d92385952,36,58),(0x1abeff350fdb95748a9,38,46),(0xdc2d3268cb8898ab5e,38,53),(0xcef4a631f92c918351,39,46),(0x1dc31b28509a68ec5,40,40),(0x46d70f39e39f9d9411,40,43),(0x73a27705a618af8768,40,53),(0x13b58f9c4fd508cf89c,40,55),(0x42e2c494aadc13a5dc,42,45),(0x10a5e52add3b7a321cad,43,50),(0x229990448b90b9cbcfc6,43,53),(0x124209214c811ed91a88,44,48),(0x30499a27b5b5cceb7684,45,57),(0x1d9a58df39fcd7d7f642,45,58),(0x874c17c4a8383702bc6,50,53),(0x17b47a630e1e626e3989,51,56),(0x11a2939f6171e1c924d,53,53),(0x94ae4a59181b503c42d,54,58),(0x124209214c811ed91a88,55,56),(0x4cd01975bf86d3048d8,57,57),(0x2669a97abbe63689f3a0,57,59)]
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
theorem conclusion : AffineWireTree.Solves t14661 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14661

namespace W113Vega13.C00.N14663
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14663
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14663.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x18069b554885ba97f71fd2,0x101001010021,[.raw 2 0x377ddfd 21 0x13a0205370536052b142402200218021604100f11]⟩,⟨2,0x1be8b9c8741992ceb768ae,0x110101010021,[.raw 2 0x35dddfd 29 0xa3a0a3705340533052e0a2d32241422061d020f020d23170136020304]⟩,⟨2,0x1a6dd5b340b3eda25644ae,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4485cee357afee7acf99bc,0x201001010011,[.raw 2 0x3f7ddf5 14 0x13a020135012e012d022202030a]⟩,⟨2,0x179f43c1aa3c7e89d9f24a,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x578059316b53a732b60b0,0x110101011021,[.raw 2 0x35ddd7d 23 0x1e3a1e37052e01283c240a220a21021f0a103c13013602]⟩,⟨2,0x114503c38c6056ed14d1ee,0x112101011001,[.raw 2 0x35ddd7d 8 0x138020a04013602]⟩,⟨2,0x15645613c7a91c7e373ae6,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1694d1e39be7c7430a5f9a,0x110101211000,[.raw 2 0x35ddd7f 36 0xf3a41390f37282f192e0128018c244623282226200219021828037d1b0136012f012d06]⟩,⟨2,0x7e026a3f9931998dc263e,0x1001200111001,[.raw 2 0x1f7f57d 24 0x12f0237396934372d01293c24141f0a1920180a0f01a013]⟩,⟨2,0x1086ff62d72695a60fd872,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1c01f0bcb5b95057b2bd8,0x1001012111001,[.raw 2 0x1f7757d 10 0x1330207020306013402]⟩,⟨2,0x3381c45b1cc497581f815a,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201330207020306]⟩,⟨2,0x15cfd5f87998cba77f2ae8,0x1001102110000,[.raw 2 0x1f5f5ff 27 0xf3905360f3414330f2f052e14240220021906181915012d020304]⟩,⟨2,0xc28b60948e6202d3e1c5c,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0xa6999227cdbf84b50618a,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13602053a05370a33052e012828241e231e2206210420061f061c3219]⟩,⟨2,0x46b3385f894636ffb8f988,0x1001010100120,[.raw 2 0x1f777df 23 0x136021e3a1e37052e01283c240a220a21021f0a103c13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14663.length) := [(0xac1ae9d8ef363968a997cc,0,15),(0x6d9ec76219cf0b3d7a0442,13,45),(0x48d22a158b186a220aafe8,13,46),(0xc3fa3736c20685192b794,13,51),(0x1d2a376ab59e9c70fe822a,13,56),(0xf3308b321c70c27f08370,14,26),(0xa4ff1cde42fdbc8bb5c804,14,36),(0x154569741a9cb50bc3b0d6,14,58),(0x118935708d24b6a98835dc,15,15),(0x2a13e3b41c2f72c8bc6d50,15,31),(0x7ab73f7f3719a05f19574e,15,45),(0x508872ee07e09f43801e84,15,56),(0x1afc65a4522bfb18b658b0,16,22),(0x1b91cee2337737f2482f0,16,45),(0x292ed9f069df526538f55e,16,46),(0x1ccc2a0b60f511485ec054,17,34),(0x2e32d314c0da3056bda2f8,17,35),(0xccfb5a55af5e280d24976,18,46),(0x13e64c1f875e2ffb4308d4,19,46),(0x14428150376ab7cc74ab80,22,25),(0xc7cca832371b449b586a78,22,35),(0x12dee8d8cbd94a377b429a,22,54),(0xe93a835f7eecf6c69e962c,23,34),(0x2d88891f8ffe5383111566,23,57),(0xd231f3cd4fa3aef64b85c,24,40),(0x45ae637b09c290a57a0c4,24,53),(0x954603bd3f1054d2c6f58a,25,53),(0x6f8af37dec16ac4a519374,25,56),(0x14bc27b468f661d50655c0,26,35),(0x14c04e770ed5ffeb1f3bf4,26,45),(0x3aec6cdbd0f14979de5630,26,46),(0x42b061daf3ad54b064d9a0,26,48),(0x7313617841ea9bd7d48582,26,58),(0x5cbbed805c0d1b1f3edbfc,27,36),(0x6da1e9f20f363d680e8b8,27,45),(0xb01523f0b64c834ad7fdfc,29,45),(0x10b234de443acc01d24f0c,29,51),(0x8974de2a5f63b075b77ec,29,53),(0x8b5427e3f363e39310e0e6,29,56),(0xec27136e8d96ab88c001a,29,57),(0x39a382edeca760f0027870,31,45),(0x23c34db6d3df13b5e13890,32,32),(0x418636345ea7338681785a,32,52),(0x79569dfaf0b72b8eaeae3c,32,53),(0x651ffbc8821b3d9d3b966c,33,46),(0x675d1e33465aca7672a93c,33,56),(0x1a764c622662df2d851b16,34,38),(0x25c5722497e18f3f832f2,34,39),(0xa9955101d1716e97b7036,34,42),(0x3332b8e153afeb43cbb8ae,36,38),(0xf2e2fcbfe78afbe907c60,36,40),(0x39000268ad92d22ea88f8,38,51),(0x11016d15a7ba94c8448656,38,58),(0x8fae6a7c8677ef7fc6c20,39,46),(0x60676d092e217f55ec39,39,55),(0x81e49612e7f1a9f0edfc0,39,57),(0x926a11b0b402b3066b51,40,40),(0x40c909bcbce5ceb01a91d,40,45),(0x115c97c522a390f72f4a74,40,46),(0x115fdb00a5179cec11c6c,40,51),(0xcd58a2f6f65b3f3d64c41,40,55),(0x6e205b31160814e673af6,40,58),(0x2fc9e70516d38620af07,41,45),(0x1174e678aec9d008844b9f,41,51),(0xb5ef9637ec82bed4b2eb18,43,43),(0x375068ddeefd13546769e9,43,57),(0xa417e137418fb3c5b765a,46,46),(0x625eb650c3f60f41833cbd,48,48),(0x75762859edcf6ac981cbb2,51,57),(0x1eaf9422fcc2bb5ae707ac,52,52),(0x49012d3d3d984f04587630,53,55),(0x2ebd6e07c0fe8349ff60a7,53,57),(0x1184e4c88b078ce163627d5,55,56),(0x9484f8c90b4a4c951b8be1,55,57),(0x88ecb14c7d8ff7c99ace59,57,57)]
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
theorem conclusion : AffineWireTree.Solves t14663 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14663

namespace W113Vega13.C00.N14665
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14665
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14665.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xfe13f8f416d8b450636b0,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x1265794ed1f9b79295d2d0,0x110101000210,[.raw 2 0x35ddff7 10 0x13402013b012f012d06]⟩,⟨2,0xd5bdd947884e74f84e3ac,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201330207020306]⟩,⟨2,0x9a4f40698a2d39302d3d8,0x1001010111200,[.raw 2 0x1f7757f 10 0x13b020134012f012d06]⟩,⟨2,0x8b7066617ec6b6d112204,0x110101011021,[.raw 2 0x35ddd7d 19 0x1380137012e012d022402220201020f013602]⟩,⟨2,0x64211d1a7878e7332aa84,0x1001120111000,[.raw 2 0x1f5f57f 12 0x13b0139012f022408012d02]⟩,⟨2,0x9756249731dfa1bbbbe50,0x1001102111000,[.raw 2 0x1f5f57f 32 0x32391e370a3655332d311e302d2f052e012701962402201e185a03731b012d02]⟩,⟨2,0x18b977e63443a230b2ee38,0x1001010100120,[.raw 2 0x1f777df 19 0x1360201380137012e012d022402220201020f]⟩,⟨2,0x71afe6aea5cb593ae04c8,0x110101211001,[.raw 2 0x35ddd7d 31 0x53805370533052e052d01283c243223142208210220021f0a1c3c1b013602]⟩,⟨2,0xdc7d1d069895aba185d44,0x111021000011,[.raw 2 0x357dff5 8 0x13202013b022404]⟩,⟨2,0x557bc1a21ef5d90b8b8b8,0x111201000011,[.raw 2 0x357dff5 12 0x1340132012f06013b022404]⟩,⟨2,0x975031f0be7c7a9fb65f8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404013202]⟩,⟨2,0x7f835bd7a25be317e6e50,0x1001012111001,[.raw 2 0x1f7757d 10 0x1330207020306013402]⟩,⟨2,0x1667fa2d12d1869e72014,0x102101011001,[.raw 2 0x37ddd7d 8 0x138020136020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14665.length) := [(0x24309f83f9612e7c000e60,3,13),(0x2102e89c7cba49205bef70,13,35),(0x32c917aca205b45b8c202c,13,46),(0xfe97960e72ef10e8370,13,48),(0x1ccbac39af8eadf18775e8,13,56),(0x183a78b66dd5d56a61c18,14,25),(0x3cf59fd13a7902d81471c0,14,34),(0x169fd5d55201de6a2707d8,14,35),(0x4e96e850449340ced9691c,14,45),(0x450e240e9af35546af1658,15,47),(0x3577ea5628b0dfceccd358,16,35),(0x5dc7ef11fb34e3e6a20d20,16,45),(0xbb76c8704a0654c845f28,16,46),(0x1bc9e74738e0e0a9c23604,16,59),(0xf5b391603e22017a626e8,17,34),(0x48f729c56787b18376ef0,17,57),(0x3baaaced92050d62f3e08,18,46),(0xc5a1634930177c825fb90,20,46),(0x1353bab82ddc6525ae6c38,22,25),(0x54cd9b194c8ee701504f8,22,26),(0xe0a71fb18d77cc06dd28,22,43),(0x5fc0c27d1050140e18e74,22,54),(0x20d3a76b6400c1db8f99a0,23,57),(0x6cfdcf86505bfdda27af0,24,24),(0x768c2aabd15fd93b08484,24,57),(0x1b7fa6b4864af3204d12c0,25,56),(0x1b19d66bdcc12b85f5f440,25,57),(0x143c79590745eec2322f50,25,59),(0x8270b29978f5d53a35574,26,26),(0xcf8fdc7b6486002928ab60,26,34),(0x621ddd197d444216ceebc8,26,46),(0x11aade318f2991b98d514c,26,48),(0x3254ff0a77855c10d65ac0,29,35),(0x382b4f443a1e0c05f4ae10,29,45),(0x444dcfd4e990d0f86f2f0,29,51),(0xcc578dd8933e3a77b4b64,29,56),(0x7c2f7d956e0a82180c6a8,30,34),(0x29184bd2a17b5e3a47ab20,31,34),(0x46fa5e20dc16fd5580e188,32,36),(0x3c621b93b74e78a8cc0f0,32,53),(0x3e23e27422b74b0fcc668,32,56),(0x4d4acfcae091157ee3e8dc,33,46),(0x164fd22656d71471950e7c,33,56),(0x11b6ec35877a28d6e4dd0c,34,38),(0xaa8af7a31c6040dbb815c,34,39),(0x31587133d4e26a8f82f14,34,42),(0xf8bc033674e3999073d18,36,38),(0xdeecd0b1e6e7308e6902,38,57),(0x7ba60cb97010bfe518aa4,39,46),(0x412e2dcc5fbdf6a2f113c,39,51),(0x43d681a2907d75ac6cde,39,55),(0x76ff0c47795ff29e4141c,39,57),(0x11c459c48edca32f0cb1,40,40),(0x149895adcb06ac170930,40,43),(0x2c8bdd168bb3d7e49bb26,40,46),(0x589b56b3f9006dac876a,40,51),(0x11a20ce940edd877e7d6,40,53),(0x604c9bc0635862e3db94c,40,56),(0x5ce0ffbdb0f069bca0d30,40,58),(0x4a4e1968db2377212c56,41,46),(0x76ea4cedaf018d8c5ec72,41,51),(0x15067f47dd77f5e9b973c,41,56),(0x2308b598d2adbb8587c54,42,51),(0x1639d399a80a3dff40b5e4,45,47),(0x4e306b70d0ce08602e0678,45,50),(0x2285aab574e4bfd25fae8,45,56),(0x91404d489db5fec7dfa8a,46,46),(0x137d2534724acf83754bfe,46,55),(0x3744a36c25b3f5b253fa0e,48,48),(0x22e5672e2cc5b2b44c50d0,48,54),(0x37ee9bf358eebaca993e0a,48,55),(0x25ace81267c24132835e22,49,52),(0xa5dc57b1122d3bb7c50fe,51,53),(0x2d1fa793ce3ee4aec4f383,52,52),(0x2154e09fe8d7be49b32bb2,53,53),(0x26e1f2f5930f057d898846,54,55),(0xff9922b2e0ccac5fd2c12,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t14665 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14665

namespace W113Vega13.C00.N14666
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14666
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14666.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xfd302d0a8dbcaee3acd4,0x110101010021,[.raw 2 0x35dddfd 10 0x13b0204040136020304]⟩,⟨2,0x1e5050022167320c9d3e6,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x548fcc6ce2c318c89232,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0xafbdefa54b912bc1c306,0x110101211000,[.raw 2 0x35ddd7f 38 0x6e391e381e37372f372e012801e62401822364223e2008190218280301d71b0136012f012d06]⟩,⟨2,0x67d20117012645b84d0e,0x101201010011,[.raw 2 0x377ddf5 12 0x13b01380136020408013a02]⟩,⟨2,0x912ccbd9414e7273b490,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x89e2ca7c6429ab1c48cc,0x1001010111120,[.raw 2 0x1f7755f 19 0x5390536052e0220061a02180a010f0f013b02]⟩,⟨2,0x1c3baf035dc5445f099e,0x12011000111,[.raw 2 0x3df5fd5 16 0x1370135012d0601380136012e022208]⟩,⟨2,0x54c987703e82841e0356,0x110012000111,[.raw 2 0x35f7fd5 29 0x12d022d3b05391e370a3628331e30052e01273c2402201e185a034619]⟩,⟨2,0x177030f8fc81c7f6ea36,0x210011000111,[.raw 2 0x3df5fd5 12 0x12d0201380136012e022208]⟩,⟨2,0x955776170a07f2ee57e,0x112011000010,[.raw 2 0x35f5ff7 8 0x13902012f020204]⟩,⟨2,0x79642c350148704aa4cc,0x1001010100120,[.raw 2 0x1f777df 27 0x13602053b0539053805370a2e0a2414220421021f021a02191417]⟩,⟨2,0x4394e96afb1e65e5bdb0,0x1001012111001,[.raw 2 0x1f7757d 10 0x1330207020306013402]⟩,⟨2,0x382f5548e5994a120cb8,0x1001102111000,[.raw 2 0x1f5f57f 29 0x2d3b05391e370a3628331e30052e01273c2402201e185a034619012d02]⟩,⟨2,0x4702ef71bc65d516075e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14666.length) := [(0x27bd604018aa230085474,11,26),(0x18e4d779d5952df36cff4,13,56),(0x34c7a346a45fa2b95c30,14,25),(0x36844de184de8a9bc2ccc,14,36),(0x353d53fd6fdb24b69724,15,15),(0xb1509f373ed7e613698,15,32),(0x1b562b202081952c07c6,15,40),(0x8be8cdeca63d8f4475ee,15,46),(0x223d79d3a3f67e3679558,15,56),(0x203297f05b04f7d4e2a84,16,45),(0xd183d94eb12d56059eb8,17,46),(0xbf21ee6115cbdfbd4d12,20,57),(0x57f631c5dab0db5ca7b8,21,57),(0x1ab26bce0132ec8ae5e0,22,25),(0x1425f9a0f0a452588ff20,22,35),(0x12821bec53b3626ecb902,22,45),(0xce39a17495e85f84430,23,34),(0x715a6ed50120984a80d4,23,46),(0x10c968c64d652c30fdf62,23,57),(0xfac76348552312510448,24,32),(0x18bc263b44d519a67046,24,40),(0x523ad77d2142e0b25dd8,24,51),(0x3946ff8a533968c7b63e8,24,53),(0x1c410caf79a81dcdf07aa,24,57),(0xfd4f09dbe5e93198af84,25,34),(0x1a1a3e177bfbef309a6b6,25,56),(0x23bb610425dc54abd3a54,26,34),(0x54e12bcf02b7ba8857ee4,26,35),(0xcc50fe0b0b972d4883c4,26,45),(0x2d4fa9f238738ae0b7978,26,46),(0x2376192e23328281eae18,26,48),(0x11572e976afcb958543e2,26,56),(0x254fdb981849d953af984,27,57),(0x24ac8a5f02df38b36d0fa,29,48),(0x586ddf88c99aad72ce150,29,59),(0x68c1eca75896ab02cf5c,30,46),(0x784d9e51c5dfae851a74,31,45),(0x2c4ef87ce050b230bbd24,32,36),(0x16ae065f89cdb8b1e7e,32,40),(0x1cbd099e00693d470f432,32,44),(0xc59c2c5ed60406a4704a,32,53),(0x135308413890ef38ffa0a,32,56),(0x27c196d08f3e2b3ab0b48,33,34),(0x1c8e77d141b3e8a9314b8,33,45),(0x1f4dddc4729f67955f5aa,33,46),(0x7be4549f5620e0a75692,33,48),(0xd74d862c77afa80bc19a,33,56),(0x1eae97d74d33a70fdd180,33,59),(0x3f21c8e05d63be168616,34,38),(0xaa258351cf2d42ef4988,34,39),(0x24806a70f50880521b94,34,40),(0x5a919af23cc0bceb3ce,34,41),(0x865d0111395015de72ec,35,39),(0x30d2798020d5a6681d68,35,42),(0x4b22b3fb9daccd84dd3b,38,46),(0x1229ff5423f8b985de54,38,51),(0x27e1f3068cca6cb1ef1f,38,57),(0xa72d17f9d7ce6a4fe6f,38,59),(0x69cbc4ef670c89d42f7e,39,46),(0x119bbcc62ea7303c5493,39,51),(0x6f012fb9d445b7a9e4a,39,57),(0x19608bf344911630f3ab,40,45),(0x2583ab01ed4ed853d2ba,40,51),(0x239980ba8cc9c019b36f,40,55),(0x172ec1990f1c9f8da1b0,40,56),(0xf7e10e2672c255ced22,40,58),(0xf85ddf4297dada3055,41,45),(0x1fafa4bad7e825bdb42e,41,46),(0x4880fcb9975c481f4b07,41,51),(0xb8cc609654cbf361068,41,56),(0x3e36816beb945e58c1e1,42,45),(0x10ca31ec0632daf11010,42,46),(0x1c15296dd6a99495fb78,42,57),(0x8b726b83b282c8aaf916,48,55),(0x2c1bf907329cde34a602f,53,53),(0x2ba5d03bfa098a9dc4f,53,57),(0x1ec5c772dc6a49f4ef14d,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14666 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14666

namespace W113Vega13.C00.N14669
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14669
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14669.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x360d0694c1c7b90,0x1001010200110,[.raw 2 0x1f77fd7 18 0x13602013a012f012e012d012c022202030e]⟩,⟨2,0xd0a3ee107f20efc,0x1001010100120,[.raw 2 0x1f777df 10 0x1360201370224020b06]⟩,⟨2,0xb32409befa2ffd8,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0xddcb77381575ae4,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201330207020306]⟩,⟨2,0x4a8a6ba5e35c850,0x110101011021,[.raw 2 0x35ddd7d 10 0x1370224020b06013602]⟩,⟨2,0xcd5c98d27573e4,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013a02]⟩,⟨2,0x8be212534032d28,0x21011000011,[.raw 2 0x3f75ff5 10 0x13a02012e0222020206]⟩,⟨2,0x48fee190dc3a4b8,0x11012000011,[.raw 2 0x3d77ff5 10 0x13a02012c020c020306]⟩,⟨2,0x130d2ed85b6f3ec,0x110012001111,[.raw 2 0x35f7f55 31 0x12d0203041e3a05381e340a33053123301e2f052e2824022004190e183219]⟩,⟨2,0x7562cfad65da190,0x1001102111000,[.raw 2 0x1f5f57f 32 0x323a1e3705362333323150302d2f052e01270196240a2320185003731b012d02]⟩,⟨2,0xef3feee601bb8c,0x110101211001,[.raw 2 0x35ddd7d 18 0x13a012f012e012d012c022202030e013602]⟩,⟨2,0x16eb9215cf8dc8,0x1001102110000,[.raw 2 0x1f5f5ff 31 0x1e3a05381e340a33053123301e2f052e2824022004190e183219012d020304]⟩,⟨2,0x2e1df4acc788728,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14669.length) := [(0x10475d97b11e9008,3,16),(0x1dc76ba6ff195ea0,3,29),(0x4d78ff3b0879be28,3,56),(0x33a71079f7e5798,7,24),(0x3122ac4d55179e20,11,13),(0x1d3c571e941c4748,11,15),(0xf642e697104e08,11,24),(0x31a599c7c4deed90,11,26),(0xc7f4cc45f18c418,11,32),(0x32c5fa7654a27f20,11,33),(0x32417c10f2977aa0,11,45),(0x3a8381ef265cc60,13,24),(0xc32c448790b810,13,26),(0x2446eb791dcb9f20,14,34),(0xa2cc39d291a1c90,15,36),(0xb39c9e507119aa4,15,45),(0xedfd40257422630,15,47),(0x2649cd6b1944b850,16,35),(0x36ef39608cfa43c0,17,34),(0xd461b846c5b234,18,46),(0xd2ac7724b7f48a8,19,48),(0x110742e1c81a7610,22,34),(0x3a0d3ddfde13568,22,48),(0xdb1f7a901c17684,23,46),(0x600d7e90dd2fce20,24,34),(0x2a60567cb0748390,24,36),(0x2bd99975223834,24,40),(0x26de7b9029a31864,24,50),(0x4c92571ee7bbad0,25,47),(0xa452db71a5ddb0,25,57),(0x1a09ad9788086e8,26,26),(0x256ab0e295a60118,26,46),(0xdc9860259c4a9d8,26,55),(0xa394717ce3cb4f8,26,57),(0x2ea647fb1a9e1b50,29,45),(0x1fc4cb432e25d70,30,46),(0xca02dff028cb488,31,34),(0x187257c479d4e570,32,34),(0x77bda00ee986ba78,32,36),(0x5461cad8ba12bb0,32,46),(0x86fb91c0b3d658,33,33),(0xaf0f25294e2ad04,33,45),(0x12030591420580d2,33,46),(0x505d6c1e106d2c0,33,57),(0x6949aa825d9c9a04,34,45),(0x5806d275dbc60944,34,51),(0x67b0b22ad3260e30,35,54),(0x3146314e0dc0f608,35,56),(0x4d71a6fe404750,36,40),(0x3294ddae4b26b120,36,45),(0xacc8fdee5f19ca0,36,51),(0x10b7db0c8a335306c,36,57),(0x12ee38aa387e33f,39,46),(0x59395f6be6219a,39,48),(0x251fc9bbab0834,40,40),(0x2155ea2f92047e0,40,47),(0x37460ee6977fb6b0,43,48),(0x861b6a84963558,44,57),(0x39eaec6e66260e4,45,47),(0x38e690ca1c7871ac,45,57),(0x2175db80add37444,46,46),(0xc93504658a30a7d,46,49),(0x14e55e36ee3dc462,46,55),(0x21aca026d75da752,47,51),(0x6bda6fa7d0a79c6,47,55),(0x232a9a610f199df0,47,58),(0x186d9cf2e74d3346,48,49),(0x1dd495de1b13e828,48,51),(0x2dd3c3dc9cd42a2c,48,52),(0x15b647ec71f42a9c,48,55),(0xe5ba2cf1064a9f6,48,56),(0xb391e9fbc8fce4c,49,49),(0xc971f9600fa5b6e,49,52),(0x3332d586d71a4804,49,57),(0xaa003631ba32de4,50,50),(0x6ff69968496d4988,50,58),(0x658c3de6faeadf6,51,56),(0x777fc54b4bfab88,55,55),(0x3c8d37c527a3e4f2,56,57)]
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
theorem conclusion : AffineWireTree.Solves t14669 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14669

namespace W113Vega13.C00.N14670
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14670
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14670.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3eec0cbce97e34450,0x1001010100120,[.raw 2 0x1f777df 10 0x1360201370224020b06]⟩,⟨2,0x21616c1be6120a3d0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13a0137013506013202]⟩,⟨2,0xd3d67f12bd08308,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013202]⟩,⟨2,0x5e7b40d8f55528d6,0x1000100111120,[.raw 2 0x1fdf55f 12 0x13a01370136022408013202]⟩,⟨2,0x3b668f104e78842cc,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x16251ef0a35fc0af8,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201330207020306]⟩,⟨2,0x17a8c09e1d58d2cca,0x110101011021,[.raw 2 0x35ddd7d 10 0x1370224020b06013602]⟩,⟨2,0x4c808b48b41c13bc,0x11011000211,[.raw 2 0x3d75ff5 10 0x1370135012d06013a02]⟩,⟨2,0x64468682690db0fa,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013a02]⟩,⟨2,0x979d1c6a6981d7c,0x110012000111,[.raw 2 0x35f7fd5 14 0x12d02013701350130022402030a]⟩,⟨2,0xfedc59f21f3ac30,0x110012001111,[.raw 2 0x35f7f55 14 0x12d020304013701350130022408]⟩,⟨2,0xca297c7e03489642,0x112011000011,[.raw 2 0x35f5ff5 10 0x13202013a0137013506]⟩,⟨2,0x1445c3c629bf545a,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,0x76dc5c4d0cc5583e,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13701350130022402030a012d02]⟩,⟨2,0x10b575f329ed2cce,0x11211000011,[.raw 2 0x3d75ff5 12 0x13701350132022408013a02]⟩,⟨2,0x5bf4dfe7b19d22dc,0x1001012111001,[.raw 2 0x1f7757d 10 0x1330207020306013402]⟩,⟨2,0x3d014230f67fbbb8,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13701350130022408012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14670.length) := [(0xf6d585dab05c410c,3,13),(0xcd63b7e9580087200,3,15),(0x6f33782b84c603c,3,26),(0x14e3870f534e7c33c,3,33),(0x9ce282072f010828,3,38),(0xb8a0a2f32f8a2505e,3,55),(0xee7fdbb321d64bb2c,3,56),(0x21bfc3c9d18b5523c,3,57),(0x76d3dc3178c2f2542,11,55),(0x85dec22d2a03f26c6,13,45),(0x2cc0e81b4691e9c28,13,46),(0x2aad87d71bd17a07a,13,50),(0xf8787dd0b641d79f8,14,34),(0x87fa49d1283dcdc0,14,46),(0x487488c77f31999ae,14,56),(0x12a1e2bdfa3021730,15,47),(0x59a7ff5db8d5a252,16,55),(0x1c1b0b149ff998810,16,57),(0x18c98186b4a2b1224,17,46),(0x1dbb5f2ebe1e659ee,18,46),(0x10113294c3e10e794,18,57),(0x10983ac1e99688962,19,46),(0x27e739b0b5ae65574,22,35),(0xa83e7979484dd830,22,54),(0xa7a427f366824fec,22,56),(0x3963ce66c5b02f470,24,34),(0x1147ed91f51271f16c,24,36),(0x489789d6e2d6e7aa,24,40),(0x6c80749c550796a5a,24,47),(0x22a305d178919b78e,25,46),(0x345f712266e94b5ec,25,48),(0x1fb38d186417062ae,25,50),(0xc7cfb44eecf2d0b4,25,57),(0x65aa6f143131426e4,26,34),(0x39f5270d745786068,26,46),(0xb4c1cf82297183d2,26,47),(0x1ac92d31331b0ca90,26,55),(0xc4c7aa659ec7b042,29,48),(0x2cd3c0120e81c3a2a,29,50),(0x37aaab8f15cd4e282,31,57),(0x82c967dead9bb6e3c,32,34),(0x1c9eba0baaaba8bb10,32,36),(0x1be79ac986504159e,32,50),(0x3b3dafead938d37b4,32,54),(0x2cb0e36f62981045c,33,46),(0x1dcf04a39c89980ac,33,58),(0x11032b62a833b8b82,34,38),(0x61aced7de33face80,34,45),(0xda20298eda77eff6a,34,51),(0x8ef4b2230e4ea11c,35,42),(0x67edc41d72e76a1a8,35,53),(0x2200869e983185e43e,35,54),(0x47e6e0978add2da,36,38),(0x12c47d8aefbecac8d4,36,45),(0x1f6ba818dd7fb4771c,36,57),(0x532b1c8d1abdfdac,39,48),(0xac78ed1a4d89b7e,40,40),(0x180b232fc45b7ad6,40,51),(0x87e68f8abbf730098,43,48),(0xdf97ba1ac19385e7,43,57),(0x5e448a378c52135d6,44,50),(0x1ece38c6d317e4a21,45,45),(0x1142b2eb4570c26f6c,45,47),(0x54108655e64d9db6a,45,57),(0x827ab5f14c0fe8b7f,45,58),(0x664f83cde7ae29958,46,49),(0xc2a50d8fd970707fc,46,55),(0xbfda115f2d7cac742,47,51),(0x2ef0555fed470965b,48,56),(0x477a4a48795ee8400,49,52),(0x263bd3a3c0e19c515,53,53),(0x5139367928a3af31f,53,56),(0x1488fecc53eab5a30,54,56),(0xa388dd50c2445341,55,58),(0x10c4fbe5f77f681077,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14670 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14670

namespace W113Vega13.C00.N14673
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14673
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14673.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x54eb79798e6e2ba3f224,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404013202]⟩,⟨2,0x8a1dec438645cbca6f0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0134012f06013202]⟩,⟨2,0x3f943a0c540f3bc184ec,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x18af00a1fff281663476,0x110101000211,[.raw 2 0x35ddff5 10 0x134012f012d06013b02]⟩,⟨2,0x4a5aa0a358eb36cf4ed2,0x110101011021,[.raw 2 0x35ddd7d 10 0x1370224020b06013602]⟩,⟨2,0x22cf7e62fc08abb74d2,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13b0134012f06012d02]⟩,⟨2,0x3a4d14bfd9860205a340,0x1001010111200,[.raw 2 0x1f7757f 10 0x13b020134012f012d06]⟩,⟨2,0x16841eaa8b62cbeee34e,0x1000102111100,[.raw 2 0x1fdf55f 29 0xa3a0a39053805370a3605340f3305310a2e052d041f06181419013202]⟩,⟨2,0x36871b54fcb6e9baa74e,0x1001102111000,[.raw 2 0x1f5f57f 29 0x23390f3705360f341e330f311e2f0f2e142b0127041912184b19012d02]⟩,⟨2,0x1c1b282322b2faeba7de,0x1001010200110,[.raw 2 0x1f77fd7 31 0x136020a3a14390f3805370a33052e0a2d01281e220621061f021d081c321b]⟩,⟨2,0x45a8fd407fc65e3bbbdc,0x1001010100120,[.raw 2 0x1f777df 10 0x1360201370224020b06]⟩,⟨2,0x4e41158d76dbbffa7a,0x110101211001,[.raw 2 0x35ddd7d 31 0xa3a14390f3805370a33052e0a2d01281e220621061f021d081c321b013602]⟩,⟨2,0xca5d23762dde55a136,0x112011000011,[.raw 2 0x35f5ff5 10 0x13202013b0134012f06]⟩,⟨2,0xb163170c9c9112fc434,0x111021000011,[.raw 2 0x357dff5 8 0x13202013b022404]⟩,⟨2,0x19d73ca3d6e643148f3e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xa2ab9446d38d44dbc8e,0x111201000011,[.raw 2 0x357dff5 12 0x1340132012f06013b022404]⟩,⟨2,0xf7aa10ab55448c7284e,0x1001012111001,[.raw 2 0x1f7757d 10 0x1330207020306013402]⟩,⟨2,0x68d024c968e5b8627f6,0x1001102110000,[.raw 2 0x1f5f5ff 31 0xf3905380a37053619350a340f33052f0f2e041d041902182319012d020304]⟩,⟨2,0x100b75b5ac5d8089cbaa,0x1102111000,[.raw 2 0x3f5f57f 12 0x1390137013506012d020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14673.length) := [(0xdacd33313fa6d041b6a8,3,15),(0xf41169891b93c22e03b4,3,29),(0x144b6052fc8116fad01a,13,46),(0x1feb675d8ea767c22d98,13,48),(0x62ece7cdef0be4fdf3c4,14,45),(0x12dee9da81dfc3f4fe2c,14,48),(0x3e63c3f5208b98c15b84,14,50),(0x66394ec68c05f98573ee,15,47),(0x194475aedda4f739e684,15,58),(0xa1377dfda8a36541a540,16,59),(0x1124474725b57d9837424,17,34),(0x2d32a454957d15b85ada,17,56),(0xd00bd32a71871c1a6be,18,48),(0x1a87196ec974423d956,19,48),(0x5a44c87cbe8f08c3570,20,57),(0x1f39739f4358c3002b28,21,34),(0x68a194de57bbc1d2a224,22,34),(0xc63ba9579c7dbcacd954,22,48),(0x743558c56a0e1a2bfc32,22,56),(0x11a73854b8652ca14578,24,24),(0x132134d6e0cd2d13556,24,40),(0x33aa63eef45b8712aee6,24,55),(0x4b2b30f5420ca3d0b5d6,24,56),(0xc7bf6ab5bf97fe939448,24,57),(0x9616826a5186223b7bb0,25,47),(0x44fbdc10f9f783452462,25,48),(0xa704ec68d600d57e38,25,51),(0x279007755cc40ff550e6,25,59),(0x3d179ede7eb4eedcd680,26,26),(0xd95e09cdfa66d7e63870,26,34),(0x1bafbea7d0865d79dd45a,26,46),(0x71865e86a39ae5c869d6,26,47),(0x7cfecfafb339609b1c,26,48),(0x6695a2a13a57fd978a36,27,56),(0x4b8c911987f8ad25fde,28,56),(0x14fe8996bdcde65c59ea,29,43),(0x12ab641075c0cc2e77d4,29,46),(0x41cf61c6980b44baf1b4,29,51),(0xdb9d98cf8cb2036f496e,29,57),(0x382dd925b13b0e9dad28,31,34),(0x1168a82aa81008302124,32,34),(0x2493bc118ee17c70047e4,32,36),(0xb08afbb360cc2e342c2c,32,47),(0x45e319f1480276e657ae,32,53),(0x373f9924d115289d29f0,33,34),(0xc4945850fe59d4b88cf4,33,46),(0xc6d7378e5c0d3ea19a26,33,57),(0xeeee6f96612b56f896e,34,38),(0x30e5dd73eb312274044,34,39),(0x1232ea0982d2ff88b3f4,38,47),(0x17525108ffd91335525a,38,57),(0x4e7cd37a027fa307718,39,46),(0x22b7d3b1486748af095,39,55),(0x132b9a3e02806118f1af,39,56),(0xc2f92deddad39dbb0bb,39,57),(0x101edb65b1f655cf8d7,40,40),(0x1f69c24fc22ec955636,40,50),(0xa039c2d54dcc53c36bf,40,53),(0x80aab4f538b8a84e6e5,40,55),(0xa8bcce0952abfbf741d,40,59),(0x1c929b1cee75e3ddad2,41,51),(0x109c82e3461d70f34954,42,45),(0x256644380e17f1aa7a66,43,51),(0x1c312725a1f78498c3ea6,46,46),(0x11d31f1941844b34021e,46,55),(0x14d76939c0de0328a415b,48,48),(0x118b906c4570d38b83e10,48,54),(0x350a253f060aa09ce42,50,51),(0xae5693d5552d70128ab1,51,54),(0x74bf0002a52b6b8ebfd0,53,53),(0x6a2e2c92b9e307b7af7e,54,55),(0x25f464ff8d81535a6fff,55,57),(0xe30f991d5105be09c630,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14673 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14673

namespace W113Vega13.C00.N14674
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14674
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14674.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x54cf40816d0858655b90,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x2c91e107c491a67041dc,0x110101010021,[.raw 2 0x35dddfd 10 0x13b0204040136020304]⟩,⟨2,0x708375cf20077b8f3fa,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x1ac0a90cc0cdeca950f4,0x111012000011,[.raw 2 0x3577ff5 29 0x132020a3a0a39053805370a3605340f3305310a2e052d041f06181419]⟩,⟨2,0x1234e48dba91e2088f44,0x1000102111100,[.raw 2 0x1fdf55f 29 0xa3a0a39053805370a3605340f3305310a2e052d041f06181419013202]⟩,⟨2,0x172c270b4deb4833169c,0x110101011021,[.raw 2 0x35ddd7d 21 0xa3b05390537052e021f021d041a020f0f11013602]⟩,⟨2,0xa54ad1e70a72eebb2f0,0x111011000012,[.raw 2 0x3575ff7 6 0x13202013a02]⟩,⟨2,0x13d7fc9d4cc521a4c00a,0x1001010111120,[.raw 2 0x1f7755f 21 0x53905370a360531041a0218020f020d0f11013b02]⟩,⟨2,0x4c2ab2de4303cb2cf53c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x2806251cf25ee96d6a82,0x110012000111,[.raw 2 0x35f7fd5 29 0x12d02233b2339233714363c331931192f232e02270619221804177819]⟩,⟨2,0xc80555d494432a33dca,0x1001010200110,[.raw 2 0x1f77fd7 29 0x136020a3b143a233919380537142d022814220e21101c021902165519]⟩,⟨2,0x1ba5ff2951559fd257e6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x15a928c42f20da250d70,0x1001010100120,[.raw 2 0x1f777df 21 0x136020a3b05390537052e021f021d041a020f0f11]⟩,⟨2,0x1ea6b40dc004e4ec5a9c,0x110101211000,[.raw 2 0x35ddd7f 35 0x53b23390f380f370532052e01280a220c20041d02140210020f411b0136012f012d06]⟩,⟨2,0xea4d1689dcd9cf2f2e8,0x1102111000,[.raw 2 0x3f5f57f 12 0x1390137013506012d020c04]⟩,⟨2,0x2ca65ccb0ef481cea84,0x2000100111101,[.raw 2 0x3fdf55d 10 0x13a0201360132012e06]⟩,⟨2,0xc6219c50dbc087124c8,0x100102111000,[.raw 2 0x37df57f 21 0x13902053a05370534052d0a2b04180215040e1411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14674.length) := [(0x2370532fd2c20d53c128,3,15),(0x1be5d1f19adb45c899e0,3,22),(0x110c7f6bfac29d62d16a8,11,26),(0x1cb698c522d6035f797c,13,46),(0x6f1ecac82df072f7ca36,13,47),(0x7d32031e7ebae70b6584,13,50),(0xcb0801a03857b2f1e20,13,55),(0xb14ceaf2b0b4561bc262,14,45),(0xb9a3273bd90e43bae07e,14,56),(0x731ad4d65c0115bc1e9c,14,57),(0x6a2171663b6d1fb9a84,15,22),(0x88a0e781d50a7a86988,15,31),(0x31eaf4290977e78967c,15,40),(0x6f7a3bc097cb3098ef4e,15,46),(0x58640eb042b59574102c,16,35),(0x3d1c015300c69ccde18,16,45),(0xde60674cd88e892038a,16,46),(0x514670d27030fce94cd8,16,55),(0x235347534de1b957c80e,16,58),(0x7e5c632ef3c98ea43554,17,46),(0x8239286e8f24b1f9364,17,56),(0x212a736ff29219ea0494,18,34),(0x2d09c39e94e08adddf0e,18,48),(0x184c71f2c554025f4a1c,18,56),(0x1491d8917e80ace14f4a,18,58),(0x57eb24fdc383fb5da6a8,19,48),(0x1167adcd55a1f360d6a8,22,26),(0x4a77068a99961f98c1f4,22,35),(0x68c50288879134a712f4,22,45),(0x36b5879c45e9e2c50d7e,22,56),(0xaa382ccd81aa09216602,22,57),(0xbfef0bbcac5318de1f4,22,58),(0x2b230dc83d0625e700c,24,38),(0x42f63c20fc5aa0c50be,24,40),(0x942030d569b529ff8dba,24,50),(0x19ec4b3c6a175e1f415a,24,57),(0x514670d27030fce94cd8,25,55),(0x144f9859f7fd1c27a4a4,26,34),(0x76aa38b9d82722e0e040,26,46),(0x6a29aa7c4d537354ec68,26,48),(0x39450df6a0b0a7bbec68,28,56),(0xd488a887e732b0abf6a,29,45),(0x1780af5b26fd6af51db6,29,50),(0x69fd9621b444b44fa566,29,51),(0xd251271cddc431aac770,29,57),(0xd9cdaab427aabe78357e,29,59),(0x88fb758680e7a6839944,30,34),(0xa7404877e569fe881544,31,34),(0x54a9db7fece117e38e08,31,45),(0x149dc7cdf4f35f519b56,31,56),(0x9fb5b41f1ca6a58b754,32,53),(0x123471500e913992b066c,32,57),(0x756bac31ae47545e109c,32,59),(0x5bc5554d61a62ecb86b8,33,34),(0x620b87dafea4dbfd907c,33,45),(0xf64e85186ef03938e9b2,33,46),(0x244dc7c81a2bbd2d079e,33,58),(0x98e920a645b217c43666,33,59),(0xeadbecb0b143cee1b4,34,39),(0x1f02975bb8b02c2f9be82,35,58),(0x12c889996b59aad29e30,38,53),(0x7c57888ded3f8bd6d7e,39,46),(0x6404a8c5261b40ab358,39,56),(0x582c108c95e79e5162,40,40),(0x313d3aac549007de922,40,45),(0x5e280a3e6f5c95ec650,40,46),(0x70184cf5345a6a41a14,40,50),(0x763b323cf9b03b553ba,40,53),(0xdcf674c50394bde7537,40,55),(0x2ef3c2606735e826a,42,45),(0x10d7871a7c4443d887238,45,59),(0x257a62a46c14d20f38c3,48,48),(0x17ed1aee5ccff903219d,53,53),(0xf1f4519ee9bf7dfec6c3,53,56),(0x716f57a8a4d38b5c706c,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14674 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14674

namespace W113Vega13.C00.N14676
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14676
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14676.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x38227e52eaf6dbe6203d8,0x110101000211,[.raw 2 0x35ddff5 10 0x134012f012d06013b02]⟩,⟨2,0x37803b370dc9b5cc0f0f6,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x21ec4040029afa47b9470,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0134012f06013202]⟩,⟨2,0x34d6690220052394a1042,0x1001102111000,[.raw 2 0x1f5f57f 29 0x23390f3705360f341e330f311e2f0f2e142b0127041912184b19012d02]⟩,⟨2,0x326328dabb361ce274a0,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13b0134012f06012d02]⟩,⟨2,0x13b26cb2a901cd80dcde0,0x1001012111001,[.raw 2 0x1f7757d 10 0x1330207020306013402]⟩,⟨2,0x556d66748473af51a68c0,0x1001010111200,[.raw 2 0x1f7757f 10 0x13b020134012f012d06]⟩,⟨2,0x185df9d46dc69023418a0,0x111201000011,[.raw 2 0x357dff5 12 0x1340132012f06013b022404]⟩,⟨2,0x53f30d7f9eea41ec701ea,0x110101011021,[.raw 2 0x35ddd7d 10 0x1370224020b06013602]⟩,⟨2,0xe1a9fbaf66cf330a13ee,0x110101211000,[.raw 2 0x35ddd7f 33 0x53a3239193819370531052e02280a2414221420081d061069190136012f012d06]⟩,⟨2,0x47c7dc40875c80c164fe,0x1102111000,[.raw 2 0x3f5f57f 12 0x1390137013506012d020c04]⟩,⟨2,0x4082b83dd7b95041a8d4,0x1001102110000,[.raw 2 0x1f5f5ff 31 0xf3905380a37053619350a340f33052f0f2e041d041902182319012d020304]⟩,⟨2,0x1bad06ca5ff759ef90108,0x1001010200110,[.raw 2 0x1f77fd7 31 0x1360219390f380a3723330a2e0a2d022814245a22102104200e1f0a1c5f1b]⟩,⟨2,0x49cd96271a8c54a410e6a,0x1001010100120,[.raw 2 0x1f777df 10 0x1360201370224020b06]⟩,⟨2,0x139b044981a85e2c1f4fc,0x111021000011,[.raw 2 0x357dff5 8 0x13202013b022404]⟩,⟨2,0x54c6955e37462bd0543ca,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404013202]⟩,⟨2,0xada55809f7a28b67b384,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x72c0a1b019ff88bb6db8,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0x23c51c9c9af353194ae4,0x100102111000,[.raw 2 0x37df57f 23 0x139020538053705350533052b0221021f0218040e0f13]⟩,⟨2,0x1bc4f92a800dc317d9f46,0x100101211000,[.raw 2 0x37ddd7f 30 0x139025a385a355533052f5a2d032a0a22441d201a6616200f020e02d919]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14676.length) := [(0x127f38fc62617434974860,3,13),(0x21689603863666bc0cdd18,3,15),(0xb3fc2e6dbc197083ccec8,3,29),(0x23db5236ffd47267dadb4,13,46),(0x3ea40261013e816f83b64,13,48),(0xa54a6ce6f6d3f2bfa1cbe,14,45),(0x2af3f6c8c9020bb088710,14,56),(0xbefcc9b3ff0c8a315bd0,15,31),(0x48acd869efc2294015cc2,15,47),(0xb873a3e6527d42cc72d0,16,33),(0x71cbed5f8836612c2afe,16,45),(0x8d998d2caecf546f979a0,17,34),(0x442f851e6cdec0313f706,17,46),(0x77efb03b57350f71e3f66,17,56),(0x618eaafc70c72d8102f34,17,57),(0x9af1a45cbabf790c83da,20,51),(0xa0f7c1b84627439128154,22,34),(0x4f32615ac89a1cd9fee5c,22,48),(0x61f09cdc6b9bdebb0579a,22,56),(0x3b6f09a5ebfb18daa0df8,24,24),(0x5dc011d502e157283fbc0,24,46),(0x3ee0d7a275bbb6e8f7a7a,24,56),(0x82b183d165bd8129cdf9e,24,57),(0xa44e1c755433836eea2e2,25,47),(0x63ae855710b49a51ee788,25,58),(0x11672a31ccac43031a34a,25,59),(0x4200b4eb96e79c1938c4c,26,26),(0x1cba6b79f5d4969cbb696c,26,34),(0x1906e6aee74fa0d27d2eae,26,46),(0x915da11d5b343d776017a,26,47),(0xc12987d09006268c90b32,26,48),(0x4888cf46527dc9f755744,27,57),(0x806f7451cab9380b7bc,29,45),(0x6f6fd96e8489efba84f14,29,51),(0x7e91169eb23a6b76df8d4,29,57),(0x174d4009b4386ccc4234,31,33),(0x6548c2b006735861bb644,31,34),(0x27d216a9b78b70b4f7338,31,45),(0x2aa381e6dfd1ae25c36afc,32,36),(0x83f75f0b8574abe74d986,32,47),(0x99637b80ab5e070111462,32,53),(0x1525f71443226710aae862,33,46),(0xfe608bbc0ebb424cdef94,33,57),(0x2b1791ff925e703e3b47e,34,38),(0xcd4b935c7bb1b6879678,34,39),(0x14a870f066a96e2a7648c,36,38),(0x1ec5d7ab7783d94ecc30,38,46),(0x2454c5f5ef18154790158,38,47),(0x7a6f6bb7fdd27fe791a7,38,56),(0x14265d66e9c77f079ad45,38,57),(0x129bec15ddc976b89c99c,38,58),(0x5bc115cd3074019a3833,39,46),(0x254b748f399919d88e57,39,51),(0xb1761f8ac14f01750a8c,39,56),(0xd5ed88f182bacfcec5cf,39,58),(0xd60357f77a23e07fa94,40,40),(0xcd256b1b52131bd3c372,40,46),(0x2693aaf23d4ca5793449,40,53),(0x18f0499161c864e3fd0b,40,58),(0x5ae22e442bc836a0433d,40,59),(0x6f21eac2d9a0f4037d33,41,51),(0x199640234a75c7cb539b5,42,45),(0x11fd59c7717dbc78ab65b,42,51),(0xdbb17ffca101df3aa83b5,46,46),(0x1643522ec693a56d1c684d,48,48),(0xc6151f2d03de8d93bfa8d,48,58),(0x23e9c48c8eff4934bf3a0,51,54),(0x15dc7b883bce49c11a198,51,58),(0x94539c5390de68a453e8b,53,53),(0x54e532e2bb302a7e0b01b,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14676 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14676

namespace W113Vega13.C00.N14677
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14677
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14677.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xb2b33731929fdb98f058,0x1001102111000,[.raw 2 0x1f5f57f 29 0x233b2339233714363c331931192f232e02270619221804177819012d02]⟩,⟨2,0x8b3eec58ad2e2c4d65c20,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x5b68ae166d8e708e54186,0x110012000111,[.raw 2 0x35f7fd5 29 0x12d02233b2339233714363c331931192f232e02270619221804177819]⟩,⟨2,0x1ad3bd9661d0234bbb48a,0x112011000010,[.raw 2 0x35f5ff7 8 0x13a02012f020204]⟩,⟨2,0x23e46857ed32092089ec,0x1002100111101,[.raw 2 0x1fdf55d 8 0x12f020204013a02]⟩,⟨2,0x2a286bd7f9801ace844b0,0x1001010111120,[.raw 2 0x1f7755f 33 0x783a3c395538233746363c303c2e022730210a1d018c1a48180e1002e81b013b02]⟩,⟨2,0x6fb40950d8838bd748642,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x47d710381dfe4c8f26e8,0x1001010110120,[.raw 2 0x1f775df 10 0x136020404013b020304]⟩,⟨2,0x4b1005161feaf4050715a,0x110101010021,[.raw 2 0x35dddfd 10 0x13b0204040136020304]⟩,⟨2,0x1634c349a2b53e1f6f6e6,0x110101011021,[.raw 2 0x35ddd7d 21 0xa3b05390537052e021f021d041a020f0f11013602]⟩,⟨2,0x119654d941adae5d271e8,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13602193b0a39053805370f330228282208210c20061f081a3c17]⟩,⟨2,0x4bd5611c159abea88fce,0x1001010100120,[.raw 2 0x1f777df 21 0x136020a3b05390537052e021f021d041a020f0f11]⟩,⟨2,0x16b3b7fe748fc9acb76a6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xef707c0f33e57f6ce4de,0x101101210001,[.raw 2 0x375ddfd 12 0x132012f012c060138020304]⟩,⟨2,0x140bb916c6bef7e9cdab8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xa0df4e93f3d2ae99ad2c,0x111012000010,[.raw 2 0x3577ff7 12 0x13a02013302240203020208]⟩,⟨2,0x4e13a726378b311ed7ae6,0x110101211000,[.raw 2 0x35ddd7f 37 0x143b0a3a019139413846370a2e05281e223620141d04141010060f029d1b0136012f012d06]⟩,⟨2,0x3b37f0e457884c1d1b62,0x101101210000,[.raw 2 0x375ddff 16 0x13a012f012c060138012f012d020308]⟩,⟨2,0x15218c34bc33eef4b20aa,0x1011010200111,[.raw 2 0x1d77fd5 30 0x5a385a355533052f5a2d032a0a22441d201a6616200f020e02d919013902]⟩,⟨2,0x5c4ce941c05bcf2abc2c,0x100101211000,[.raw 2 0x37ddd7f 30 0x139025a385a355533052f5a2d032a0a22441d201a6616200f020e02d919]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14677.length) := [(0x2cd77d88bc853ff28d490,3,22),(0x599459bdc8fdfd20cd84,3,26),(0x4eaa16c446497b0d6a18,10,40),(0x20e060c817b83efb011100,11,26),(0xcbbedf32ea9ad7309442e,13,47),(0x21634179085541add8320,13,58),(0x939d283875cf34edb5c04,14,45),(0x3af1e7b290d20c336c7c8,14,46),(0xa4f5d662ca53acfffdae0,14,56),(0x12d3572f8053cb923b9b26,14,57),(0xabbc87724f0e41b57b410,14,58),(0x1ed0092113a496ee5d8a8,15,31),(0x3aabea5d13ee60351ccc,15,40),(0xf7e72fa3db54452cee94,15,46),(0x7a9700fcf2f7602f4507c,16,55),(0xabb549521d895af25172a,17,46),(0x55f8ad825090ac3c35b4,17,56),(0x73835f8a4085bb97b65c2,19,46),(0x8301aa6c8ddf20a89776c,19,48),(0x19a9ac27e59b1e5fc1800,22,35),(0x33753d83142f9af0b40e,22,40),(0x691571f2426e73e3a2b30,22,45),(0x6a677a93bf5613eb94224,22,56),(0x435322fd3797eb07326e,22,57),(0x1f09d68ea7087271f24ec,24,24),(0x7e21c185111a2554db08,24,40),(0xb93b6b48562f52efc5af6,24,53),(0x112c89214fb0c33c13cc10,24,58),(0x5a3f2e368b914d8439e08,25,47),(0x7a9700fcf2f7602f4507c,25,55),(0xf16d9385d50376b82b54,26,34),(0x302519c8907d52f241624,26,46),(0xd835941633e51231fc200,26,48),(0x10b43b8a68ef3d73b0c1a4,27,45),(0x61e0204812422755d7a0c,27,46),(0xb366a8db856ea955af2e4,29,51),(0xf8689fdd9f3136447435e,29,57),(0xccf8ae4ac78443324dbf4,29,58),(0x1a03df830c8716d8f7594c,29,59),(0x1efce5f47b6a88a59dd28,30,34),(0x4c4f7d5067f704a8e3a4c,31,34),(0x393184cd594c5f1c1d47e,31,45),(0x51a64036e420483c7b53c,31,46),(0x8c60035d1e12fb4c5f15c,31,56),(0xbd4328dfe3e7a228e5b24,32,53),(0x1b8824db55f3f308e17ba0,32,57),(0x58d22e2ccc2b4f1b05a18,32,59),(0x1895fa48cb82a397212e68,33,34),(0x5f3a28cd79f0a07579b34,33,45),(0xee382abd7b3d191d33510,33,46),(0xaa91cf8295f5d7d909512,33,59),(0x13f046e687e057dde8f3e,34,38),(0x3303332d562429723231e,34,39),(0xf3e11f4234aade2553a6,34,40),(0x2719464707deb143a5796,38,46),(0xdcd6a4f0e6b59db3f93d,38,58),(0x357bb496df3c01ee7d2f,39,46),(0x80c8d4af3c310ad7bd52,39,56),(0x7a1a0a7fdcc8813ef7c,40,40),(0xd82bc5b4dec9d340c987,40,55),(0x521564f3e884279f3eff,40,58),(0x67e52d85f23c834a1d45,41,51),(0xa747ca9e06a978f917,41,55),(0x95a174884d91357c7bab,42,45),(0x235ed391d79d8e36beed,42,46),(0xb23ec763d2fafdbcd0d50,43,58),(0x23d51350b8c2a8867b8d4,49,56),(0x11ff795b33cb97524e52f9,51,53),(0x14a8aec33412cc28d3aee5,53,53),(0x6e54f5488552164bfbf51,53,56),(0x135c181acf77c3e46cf3b3,53,58)]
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
theorem conclusion : AffineWireTree.Solves t14677 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14677

namespace W113Vega13.C00.N14682
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14682
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14682.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x6eb37aca071e5f15336a,0x110101010201,[.raw 2 0x35dddfd 8 0x13a020136020304]⟩,⟨2,0x8d01d5add41671367082,0x1001010111200,[.raw 2 0x1f7757f 10 0x13b020134012f012d06]⟩,⟨2,0x528c6632aac7ffb979ec,0x1001010111201,[.raw 2 0x1f7757d 10 0x13b012f012d06013402]⟩,⟨2,0x41af2506a9a5193b2c32,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201330207020306]⟩,⟨2,0x420bb260f1dd0e15e708,0x110102001110,[.raw 2 0x35dff57 8 0x131020133020704]⟩,⟨2,0x1a5710acf0e3781a5932,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0xb59913b08640a86980a6,0x110101000210,[.raw 2 0x35ddff7 10 0x13402013b012f012d06]⟩,⟨2,0xd59ca71b44c8d2bfb4f6,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404013202]⟩,⟨2,0xaea78118b4fa88d11bc,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0134012f06013202]⟩,⟨2,0x324b3c986d387f18773e,0x2001010100110,[.raw 2 0x3f777d7 10 0x13602012f012e012d06]⟩,⟨2,0x1d25169d4b12fa138c66,0x10110200100,[.raw 2 0x3dd7fdf 12 0x139020133020b0203020108]⟩,⟨2,0x567a736f78d83ec2f66e,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1390203040133020b020106]⟩,⟨2,0x5c5a76b66c90eede1940,0x1001010101210,[.raw 2 0x1f77777 8 0x136020304013a02]⟩,⟨2,0x3d858cbd1fba6c472cec,0x1002010111100,[.raw 2 0x1ff755f 10 0x13b0201340132012f06]⟩,⟨2,0x278c7bf8f01d9fd51644,0x112101000011,[.raw 2 0x35ddff5 10 0x1340132012f06013b02]⟩,⟨2,0x3d0f60577ab1edb3602c,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013102]⟩,⟨2,0x482817c349ecfd4c88c6,0x1001102110000,[.raw 2 0x1f5f5ff 29 0x5390a380f3605340a3305300a2f0f2e061d021902181917012d020304]⟩,⟨2,0x2bb5e8437afc5f4f0adc,0x1001102111000,[.raw 2 0x1f5f57f 29 0x5391938283614330530142f232e02200e1d0219021850033219012d02]⟩,⟨2,0x725eec7ca1cdfd22954,0x111021000011,[.raw 2 0x357dff5 8 0x13202013b022404]⟩,⟨2,0x501a6fb1b28dc1da2a4,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x1330201040139020b020306]⟩,⟨2,0x2b72b49b0c371ae57802,0x112011000011,[.raw 2 0x35f5ff5 10 0x13202013b0134012f06]⟩,⟨2,0x7be0743c7642a015954,0x1000102110100,[.raw 2 0x1fdf5df 14 0x13b013401330224080132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14682.length) := [(0x88a66ddba79bf0dd8890,3,38),(0x6100a06074a68c11848,3,39),(0x517b464e14d61fac34f2,3,41),(0x195715d88e0877a9673e,3,42),(0xdd595bf8c76c1a48448,13,13),(0x882f6aebf14252d35f34,13,22),(0x187d5130a5259636e45d0,13,35),(0x636a333709037e66945c,14,22),(0x11ffedd1d128bc6d69dbc,14,35),(0x98a95a5122a0f2ddc5c2,14,45),(0xc1a366a694bce78846c6,14,50),(0x179877ae4e0afd902172a,14,55),(0x1911a78e87e606f65566,15,46),(0x28a6f4e53c3b8032ddf80,15,47),(0xba4c981f20fdf4fb75ee,16,45),(0xbee22979a8fb95687ada,18,45),(0x16354573dc2b7c0de8a68,19,48),(0xa07970077c99534cf9a,20,57),(0x9756d7aa72e3b67783dc,21,46),(0x2e9c9789efd3e2f27c12,22,59),(0x131b0e1d38be25e5fc3e,23,51),(0xdaf9a720fbc411d1683e,23,57),(0xe5d550f428b5f6c13a10,24,47),(0x1580026fa3830cfe7b834,24,48),(0x16c083f117d6aa83311f6,25,46),(0x110e34aa5284348694c48,25,47),(0xdc6b6b11b101ba7ab426,25,48),(0x4b6cc6e2f6c09a5c4373c,26,34),(0xb165800734da6322dfec,26,46),(0x23cbd05711134887aff9a,26,47),(0xed5411b0ab71f45c254,26,48),(0x60d90f837ce3a0fa046,26,59),(0xb9feff4bd26b3fd82bfc,27,35),(0x15dd064c52ec494f851d4,28,36),(0x777fe05dc7658924ecd0,28,55),(0x62444ac4d34a4f004c7c,28,57),(0x29e933c59aa2a8c882914,29,51),(0x88d4c35c746e9181558c,29,57),(0xd1105cc9d63336dd66a,30,46),(0x34f1e53e6737276d95d8,30,48),(0x5c4f1fa0d48178b5886e,31,45),(0x5911211f4b7fe3f9656a,31,51),(0x1cb2a620e1138e39de358,32,36),(0x8ba731cc7b19f629e82c,32,47),(0x27b44dd34bc9816967d0,33,33),(0xc015b2beeb73a1e4aa28,33,34),(0x1c5c963f37132c2e4c4a8,33,35),(0x216e2ed28d9dbc6ce1a66,33,46),(0xfe0654a7a256e374d014,33,55),(0x9f1b38d4aebf53d3b39e,34,38),(0x7b1b9d19b3c3eb9c6b5e2,36,58),(0x3cad9cd839aca40e1d7c,38,46),(0x215840237a1ac15fe548,39,48),(0x351f6eb1814d37c01015,39,57),(0x24c27792cc91bfbfd0a6,40,47),(0x1e14fcefd504fdfa789f,40,50),(0xa6f6121bef840f266f0,40,51),(0x25948ee6278459f00f6a,41,48),(0x9f565ca92a3eb7c0fee,41,51),(0x21a04822dacc1f22e7e3,42,57),(0x88b56a224668e6688b10,44,47),(0x1d840692109e6d0ed5b1,47,57),(0xe2ab4e3df23fe626e03e,47,58),(0x3125007f1b4abd163543a,49,49),(0x3021f66cbd5988cbbbd6c,50,50),(0x1f841a9ae1d99d6b038eb,54,54),(0x27f1b4ce39f68a13cda59,54,59),(0xed103f9c5a360b37a67,56,56),(0x39c69d9c51a25a73dc4,56,57),(0x213e46a03feb8ef490255,57,57)]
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
theorem conclusion : AffineWireTree.Solves t14682 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14682

namespace W113Vega13.C00.N14683
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14683.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x201b2d762a1d68e446,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x15a3eaaec51717e5e2,0x110101000021,[.raw 2 0x35ddffd 10 0x13b0201360204020306]⟩,⟨2,0x134981dba2c73993a,0x110101001021,[.raw 2 0x35ddf7d 10 0x13b0203040136020404]⟩,⟨2,0xc4c5650c124f9a1ac,0x110101010021,[.raw 2 0x35dddfd 10 0x13b0204040136020304]⟩,⟨2,0x11cd7e41de4c283358,0x1001210110100,[.raw 2 0x1f775df 37 0x1963a0f390f3701a0360533052f052e05290a1d0619018018020f040d02ca1b013b020304]⟩,⟨2,0xa0e863d94b3c683a,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x144cfe6db0dd0d7a5e,0x1001010110120,[.raw 2 0x1f775df 10 0x136020404013b020304]⟩,⟨2,0x191609cf60eb3b719a,0x110101210000,[.raw 2 0x35dddff 20 0x13b01390130020402030a0136012f012d020308]⟩,⟨2,0x433267a7fd6cf0624,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201330207020306]⟩,⟨2,0xa4550ada9f74d9100,0x10110200100,[.raw 2 0x3dd7fdf 27 0x13902143b0f3114300a23021c0e1a021906120210040d1e032317]⟩,⟨2,0x3552f4fe90b9beeb8,0x10110201100,[.raw 2 0x3dd7f5f 31 0x139020304693b019b30192d0127642314213e1a0a1632130a12140d029817]⟩,⟨2,0x10b593c6c1110e874,0x110102001110,[.raw 2 0x35dff57 8 0x131020133020704]⟩,⟨2,0x22e14c096510b2d1c,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0xa6d4667465ccff72,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1c857837706623410,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013102]⟩,⟨2,0x80c6ad9bbc5a937fe,0x1001102111000,[.raw 2 0x1f5f57f 29 0x5391938283614330530142f232e02200e1d0219021850033219012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14683.length) := [(0xc79f21fa05133c67c,3,38),(0x251f41c2d50f3cdc,3,40),(0x15f8876656301ab62,3,41),(0x42e2774465eb1e618,13,28),(0xe81dcc305309785a0,13,51),(0x84120ca8b645d1294,14,16),(0x424cc855e03523574,14,25),(0x1bc3336a59602a8bd2,14,45),(0x12bce6d918ee93e270,14,55),(0x5cd8b813546a30240,15,24),(0x1410ea728a76b73464,15,58),(0x88b73d321968cb8,16,22),(0x6c1a3edf8a356d808,17,45),(0xd23a08a211791c04c,17,46),(0x1ffb20c452af98926e,17,48),(0x1b2e4eef5de569b7a,18,45),(0xa9c3697615185706a,20,46),(0x249b22e3de4ee0220a,20,57),(0x42d9bbf3e7f3d578,22,25),(0x65bd8986f1050c1b4,22,26),(0x91c3b451efe935e0,22,55),(0xe6a12ab82b4d470f2,22,59),(0xa6566abe68db59c0,24,38),(0xe8ba3e4a42fb32e2,24,40),(0x5109fe9753c8f78b24,24,48),(0x10aba8491c19ecdd48,24,57),(0x1410ea728a76b73464,25,58),(0x60a57aaca94765a40,26,26),(0x37ccf734e377d3d1c4,26,35),(0x19c508ce3f38ed7c,26,40),(0xf9737bb4a6e61c5f4,26,45),(0x533e6077e4406a9c38,26,48),(0xe81dcc305309785a0,26,55),(0x27eb60d91333a6b68c,27,48),(0x1e33a35d9b7ab1dd6c,27,50),(0x12df5ca3ff6bf476a0,27,57),(0xd2de52d6a37c4cbf8,28,46),(0x7d280414ae511e38,29,29),(0x1a5500321b4470368,29,32),(0x10d448b8b36fe8612,29,40),(0x1e370e56f550cc38f0,29,46),(0xbf86c1c905a145bf0,29,50),(0x132bba9835c58785b6,29,57),(0x152f8a718d88b4f8b0,29,59),(0x593c159621c2e64c2,30,48),(0x770ac698709bed16,30,58),(0xce5306842e523ff52,31,58),(0x1bd1f2a56cc735098,32,33),(0x25c9d5934fb6ba69fa,32,44),(0xe81dcc305309785a0,32,55),(0x301c06148405a0588,32,58),(0xabc66a67bf66e3b88,33,46),(0x293c664597514ed2da,33,48),(0xe81dcc305309785a0,33,55),(0x9a3c7a69f95e0a289c,33,59),(0x3c8f3bfee5fa03fc,35,42),(0x8bf0a302c54317a0e,38,46),(0x1d376b531abb4f2c,38,48),(0x19c0696533111067,38,50),(0x44ee3ca9ef2caf156,38,57),(0x20af2b6ceaccbcdf3,39,50),(0xc9114c45dc9d7323,40,50),(0x31c796ace00aa9c82,40,57),(0x4d56d11fcf8c4a29,40,58),(0xfc33d7cffa1b6c4a6,41,48),(0x2995a337e07a402f5,41,50),(0xb82be3c6c9d61340,41,58),(0xd9cbbf1cab939fb8,42,45),(0x5727e216641f60c1b,42,46),(0x8029aeaf5bf4ecca9,42,57),(0x17779647e0145a98b,52,52)]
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
theorem conclusion : AffineWireTree.Solves t14683 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14683

namespace W113Vega13.C00.N14685
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14685
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14685.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x555769b46be5ab1362fcc6e,0x1001010111200,[.raw 2 0x1f7757f 10 0x13b020134012f012d06]⟩,⟨2,0x214484c72e88ca4b128b32c,0x1002010111100,[.raw 2 0x1ff755f 10 0x13b0201340132012f06]⟩,⟨2,0x46ea3c70d388e485f250ee6,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404013202]⟩,⟨2,0x16e7712707eaf8e4a388c5c,0x110101000211,[.raw 2 0x35ddff5 10 0x134012f012d06013b02]⟩,⟨2,0x897fd1939610678139a960,0x110102001110,[.raw 2 0x35dff57 8 0x131020133020704]⟩,⟨2,0x4db9dbb47dd4f68c55ae02,0x1000210111100,[.raw 2 0x1ff755f 12 0x13b02240401340132012f06]⟩,⟨2,0x13294ea855077882519235c,0x112101000011,[.raw 2 0x35ddff5 10 0x1340132012f06013b02]⟩,⟨2,0x24df36cd4908e97bf5569a,0x111201000011,[.raw 2 0x357dff5 12 0x1340132012f06013b022404]⟩,⟨2,0x36824c419d602645c88f84,0x112011000011,[.raw 2 0x35f5ff5 10 0x13202013b0134012f06]⟩,⟨2,0x421e1fdffa1ed013b9388c2,0x110101210100,[.raw 2 0x35ddddf 35 0xf3905360a340f33232c0a22022114200c1d08150c0f020e040d5a1b013a012f012d06]⟩,⟨2,0x5965745067d0d2b81ea77a,0x110101010121,[.raw 2 0x35ddddd 36 0x191397837019136019133192c032a01290290213a1d0a1a0a180a0f440d03fe1b013a02]⟩,⟨2,0x45fbb0fd5d9a5eaa5e79f1e,0x1001010101020,[.raw 2 0x1f7777f 36 0x13a020191397837019136019133192c032a01290290213a1d0a1a0a180a0f440d03fe1b]⟩,⟨2,0x144a8409b341bfa4f112ea8,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013102]⟩,⟨2,0x99e5f72e686286410c5552,0x11201010011,[.raw 2 0x3d7ddf5 21 0x53a05390533052b0421041d02180a0f0137020304]⟩,⟨2,0x103952f884983e74e078902,0x10110201100,[.raw 2 0x3dd7f5f 31 0x139020304143a0f331e30142d1e220c21041a02160e130212020e040d4119]⟩,⟨2,0x13c95c3e84c2820a6ae03fc,0x110012000111,[.raw 2 0x35f7fd5 31 0x12d02283a19383c332331142f282e0620101d061910180417061406116e1b]⟩,⟨2,0x1d4eca1d94b43b0888f0e48,0x1001102110000,[.raw 2 0x1f5f5ff 40 0x1d73a01aa3964381e35029d34048d330f30028e2e01276c1d1c1901a4183e1305b71b012d020304]⟩,⟨2,0x9331e2f7ebb99acf040786,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x194be0ac48e03f09632b464,0x2001010100110,[.raw 2 0x3f777d7 10 0x13602012f012e012d06]⟩,⟨2,0x1b03809ff2f284525e8d71c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xe7bef086fddd98d0821488,0x1100210100100,[.raw 2 0x17f77df 21 0x13702053a05390533052b0421041d021814030a11]⟩,⟨2,0x4a17adf03e6398999ce9a0,0x1101001210011,[.raw 2 0x177ddf5 31 0x143a0f331e30142d1e220c21041a02160e130212020e040d41190139020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14685.length) := [(0x711e37dcae40a1350db04c,3,40),(0x309586d7f6850f262c60a70,13,14),(0x19f4493dad08c21550241cc,13,48),(0x18e579f37700696fb132d4e,13,58),(0x17b9534b43d0a27adf8ecf8,14,14),(0xce158db43472e19a663c58c,14,45),(0x424f3aa80a68f496acee83a,14,55),(0xbb009863872b49bbc45b84,15,22),(0x1ef247891da9b80481cdf64,15,24),(0x2aa453818e88cc08a43681a,15,47),(0x9c693d6fe43cc7742f643e,17,48),(0x3fe39d9501ab1200b64b85e,17,55),(0x4147598f1f15c7fbc9bf422,19,48),(0x13d7d8bb881c76ead46c35e,21,46),(0x9d40fed454fc9922270114,22,26),(0x22ab85c5748c4e7b5f9d394,22,55),(0x20fd4caab9cf43a14a4aec0,23,46),(0x286b6e39d02f5bf2aa9cc0,23,47),(0x27e405bb16d3d376a55b51c,24,48),(0x10a2d4d41196b8d392ce43c,25,29),(0x4434cca1327339b3dfcdf2e,25,47),(0x9cae40b67498b6a4c0d9768,25,58),(0xd9f493eac06d0c5cd4bdfac,26,47),(0x65701739c7604af10397e4a,26,48),(0x2baaebefe3c341ef8a888f0,26,55),(0xcc427fd8cf8a7cd7fa4617a,26,58),(0x634f38b0c17eb496c3df58,26,59),(0x821a8f6fba5f7a889c3f6a6,27,57),(0xa72868664b52ef9a771660,28,31),(0x3af195e866d805b69a6f08c,28,56),(0x36cd7e199a19e632f4123d8,29,29),(0x114be4a7d52b7334c2392a,29,42),(0xf55439d3f0ff9939a0966d4,29,48),(0x231180256a0b995fa6d32b8,29,56),(0x389005eb8686d2570de17a,30,46),(0x6a74360dad6ea4f536fd5c,31,31),(0x7b32e928e05d87f54840ec,31,32),(0x7e577f2000f258988a25b0,31,57),(0x23af5bf54b44a58064bc7bc,32,33),(0x371c9cd487df3ea73d6206c,32,46),(0x9ed5d83ca4906cc0329c4,33,39),(0x1d815a58f31b818843c836,33,40),(0xeb14969059bb273cdf6339c,33,46),(0x8613011cf9a97d1dc35e2fa,33,55),(0x165d588ce580548f568fb80,34,38),(0xfa8f8f1b4af9fefb05fba8,38,46),(0x1acc63544d3f4aa1bd88697,38,47),(0x218dfb0ee1983fee84fb0b4,38,48),(0x90eef4ee68f96e0297780,38,51),(0x108bc236c3272a6e665522,38,55),(0x1161b0538d0a67a9d593ee1,38,57),(0x23b68fb14c56b60a8310106,38,58),(0x1447fe4c92a57b89f60a110,39,45),(0xdfafc8e97d6b5227394f0,39,52),(0x9c3d4715dc3f92e8333ed9,39,57),(0xeb0fcb09bc2d798dc245,39,58),(0x18dfa5e9debe67c4c9221e9,40,45),(0x2ef98704b3c1c5ed25f864,40,46),(0x6f6f2ade148548d2cd0eb4,40,51),(0x9c3d4715dc3f92e8333ed9,40,57),(0x825ff570b1501b0712a8c9,40,58),(0xbf95f08ec8ed3142c8076d,41,46),(0x16fb58559a6c52ae0acf658,41,47),(0xa828f222558d63140cca39,41,51),(0x1c28a89bc50fbe216a80d7,41,57),(0x3dfa4da10d3053bcbd5f14,42,52),(0x27ed32570882ccd31abf98,42,55),(0xac983f725396b3b87a7437,42,57),(0x304c175b181d908dbc6c4bd,50,50)]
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
theorem conclusion : AffineWireTree.Solves t14685 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14685

namespace W113Vega13.C00.N14686
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14686
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14686.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x29a029f47383a1ac8c,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x7cba7b02e83f1f5ae,0x110101000021,[.raw 2 0x35ddffd 19 0x13b02053a053602210220021a0218020d0a0f]⟩,⟨2,0x4e15743318d0ae58,0x110101001021,[.raw 2 0x35ddf7d 10 0x13b0203040136020404]⟩,⟨2,0x6ebbef51bfb8e63a0,0x110101010021,[.raw 2 0x35dddfd 10 0x13b0204040136020304]⟩,⟨2,0xc93e19c038019a748,0x1001210110100,[.raw 2 0x1f775df 38 0x191397837019136019133192c032a012944213a1d0a1a01d6180a0f440d03fe1b013b020304]⟩,⟨2,0x3a789c03dfba4d610,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x3277f38a75ba94766,0x1001010100120,[.raw 2 0x1f777df 10 0x13602013b0204020306]⟩,⟨2,0x162dd3187552b24a3e,0x1001010110120,[.raw 2 0x1f775df 10 0x136020404013b020304]⟩,⟨2,0xbe98fcaed0622712e,0x110101210100,[.raw 2 0x35ddddf 35 0xf3905360a340f33232c0a22022114200c1d08150c0f020e040d5a1b013a012f012d06]⟩,⟨2,0x2fcb645d14f8ab382,0x1000102111100,[.raw 2 0x1fdf55f 27 0x53a05390538053705360f3305310a2e0621021a02180f17013202]⟩,⟨2,0x60be5b51afa9a24fc,0x110012000111,[.raw 2 0x35f7fd5 31 0x12d02283a19383c332331142f282e0620101d061910180417061406116e1b]⟩,⟨2,0xecc9559c14222038,0x111012000011,[.raw 2 0x3577ff5 27 0x13202053a05390538053705360f3305310a2e0621021a02180f17]⟩,⟨2,0x27afada6826c19900,0x1001010111021,[.raw 2 0x1f7757d 12 0x13a012f012d020408013402]⟩,⟨2,0x9b64bdbc5824c7afa,0x1001010101020,[.raw 2 0x1f7777f 36 0x13a020191397837019136019133192c032a01290290213a1d0a1a0a180a0f440d03fe1b]⟩,⟨2,0x1491315c57c94c14,0x1001010201011,[.raw 2 0x1f77f75 35 0x13a012f012d060f3905360a340f33232c0a22022114200c1d08150c0f020e040d5a1b]⟩,⟨2,0x53bdff075abcc133e,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x8343ee3216cc26c4e,0x10110200100,[.raw 2 0x3dd7fdf 28 0x13902503a3c30192d32232e21041e0e1a0e160c1324120e0d019117]⟩,⟨2,0x462e573415080f2e0,0x1001102110000,[.raw 2 0x1f5f5ff 40 0x1d73a01aa3964381e35029d34048d330f30028e2e01276c1d1c1901a4183e1305b71b012d020304]⟩,⟨2,0xf55666df16b4f1f2e,0x110101210000,[.raw 2 0x35dddff 20 0x13b01390130020402030a0136012f012d020308]⟩,⟨2,0x64c429a379f84ee86,0x110101211000,[.raw 2 0x35ddd7f 18 0x13b01390130020404030a0136012f012d06]⟩,⟨2,0x256bae29bebd9eacc,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14686.length) := [(0x20cd337c46b18f9fe,3,40),(0x149c3351e20d4c188,13,14),(0x2de8a5e038a4e2468,13,28),(0xb02208d75519d568,13,29),(0x76c271f772ed3158,13,50),(0x1c63c99c0935016f3e,13,51),(0x2fd39977e8dca2c54,14,15),(0x9fd9fb1ae9649c74c,14,16),(0x2d8216aef80bb7e6f2,14,45),(0x18547401218fd0fd6c,14,55),(0x15cd8dfb75b3d7eba6,14,59),(0xb5b1d719d4866f94c,15,24),(0x2248688025ad1e96c,15,32),(0x16c4277fcd5c8455c,16,22),(0x79a5b4d0e611fe280,17,46),(0x40677f3bd1fcbe31f2,17,48),(0x1316ec71e0c5e2cb8c,17,57),(0x3c79dd451a387a12c,22,22),(0x6eb9d3d38e8ef9d48,22,25),(0x47a5a36fa0278ba34,22,26),(0xdbe62ed162fe25bce,22,55),(0x74a28a2b443af5604,22,58),(0x23d9129987a0e4428,24,24),(0x1a738b5a9f169d37e,24,38),(0x1d07312abdf9cf88a,24,40),(0x4365637bb3b755c9ac,24,48),(0x26c597204810758360,24,57),(0x2d5b3cd2c8d654457a,24,58),(0x43887ba24524250546,26,48),(0x1108df07dc89a4e19a,26,51),(0x2d6ca8a3e5bea650d8,26,55),(0xb9d992b3011c56314,27,45),(0xaa934ceaaca1ba1c6,27,48),(0xcdb7095e7e00ff472,27,50),(0x2261ae696639626c,28,32),(0xc49083dcb7daefcb6,28,46),(0xa30966bb426e69350,28,57),(0x11cdaee33595ae9d4,29,29),(0x6f1283259d34a3fa,29,40),(0x16d493112f822ec58,29,41),(0x4702793acc5196486,29,46),(0x118b85833ba3e00694,29,50),(0x1865a3e1512d560d2,29,55),(0x62648ea21778001ea,29,56),(0x1a63f97a5af844e482,29,59),(0x4feb2c983aa329b48,30,50),(0x6f66f2d56ca773368,32,32),(0x170879480351f4a7b0,32,55),(0x3e4b8a263c2b9fb16c,33,46),(0x2a9900f2bc56087a54,33,48),(0x2103b8481599ac1056,33,55),(0x5a49585b692f9710e0,33,59),(0x10d15dc43af754156,35,40),(0xa2a43cb0b3577ad66,38,46),(0x1c04cb2b2620b4403,38,48),(0x56b08b8d83d10fb66,38,50),(0x55fc35227a5ff2cf0,38,57),(0xa4b138dd1492f542,39,46),(0xc07862cda3a154ac,39,57),(0xd14ad319a8c11315,40,57),(0xd047b5d4aabb713e1,41,48),(0x156a13516367440ad,41,50),(0x69d49529c04576356,42,46),(0x9f0dfad4278129836,42,57)]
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
theorem conclusion : AffineWireTree.Solves t14686 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14686

namespace W113Vega13.C00.N14690
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14690
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14690.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x24c17,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13c022404013202]⟩,⟨2,30261,0x1001010111200,[.raw 2 0x1f7757f 10 0x13c02013a0134013206]⟩,⟨2,0x3daaa,0x110101000210,[.raw 2 0x35ddff7 10 0x13402013c013a013206]⟩,⟨2,0x31635,0x1001010111201,[.raw 2 0x1f7757d 10 0x13c013a013206013402]⟩,⟨2,99495,0x111021000011,[.raw 2 0x357dff5 8 0x13202013c022404]⟩,⟨2,0x2b556,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c0134012f06013202]⟩,⟨2,23809,0x2001010100110,[.raw 2 0x3f777d7 10 0x13602013a0132012e06]⟩,⟨2,63511,0x2110101011001,[.raw 2 0x35ddd7d 10 0x13a0132012e06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14690.length) := [(9386,0,0),(15974,0,1),(16704,0,2),(16886,0,3),(17082,0,4),(16551,0,5),(16565,0,6),(16823,0,7),(16983,0,8),(16916,0,9),(16219,0,10),(18458,0,11),(17187,0,12),(0x2a14a0,0,34),(9047,1,1),(17802,1,2),(16580,1,3),(16286,1,4),(16768,1,5),(16774,1,6),(16287,1,7),(16731,1,8),(16576,1,9),(16727,1,10),(16160,1,11),(16385,1,12),(0xe2a81,1,46),(9564,2,2),(16596,2,3),(15980,2,4),(16407,2,5),(16424,2,6),(16273,2,7),(15984,2,8),(15958,2,9),(16767,2,10),(17040,2,11),(17663,2,12),(8459,3,3),(0xa5ec10,3,4),(16935,3,5),(16909,3,6),(16907,3,7),(16935,3,8),(16910,3,9),(0x22f5ad,3,10),(16910,3,11),(16915,3,12),(0x56611,3,35),(0x48c214,3,36),(0x23141,3,43),(0x1226e1,3,52),(0xcc5ae,3,54),(8847,4,4),(16747,4,5),(16731,4,6),(17761,4,7),(16807,4,8),(17154,4,9),(16913,4,10),(16780,4,11),(16749,4,12),(0x68cc8c,4,34),(0x26b35b,4,47),(8556,5,5),(17112,5,6),(16637,5,7),(17158,5,8),(17003,5,9),(16960,5,10),(16630,5,11),(16649,5,12),(8554,6,6),(16633,6,7),(17132,6,8),(17013,6,9),(16958,6,10),(16628,6,11),(16641,6,12),(9047,7,7),(16388,7,8),(17001,7,9),(17192,7,10),(16595,7,11),(17118,7,12),(8801,8,8),(17241,8,9),(16594,8,10),(16899,8,11),(16138,8,12),(8614,9,9),(16795,9,10),(16734,9,11),(16367,9,12),(8654,10,10),(16359,10,11),(17148,10,12),(9155,11,11),(17351,11,12),(0xf7545,11,34),(9028,12,12),(0x823b1,13,35),(0x2a6ba,13,46),(0x40e0c,14,46),(0x2243e,19,46),(89468,22,35),(0x22181,22,45),(0x266dd,22,55),(0x3f684,22,58),(0x22012,25,46),(0x7996b,28,34),(0x2c64f,28,46),(66661,28,56),(85078,29,46),(0x11586c,29,51),(24556,29,56),(79218,31,46),(0x95852,32,34),(0x744e0,32,36),(0x20fa1,32,43),(0x92ee7,32,46),(18562,32,47),(0x1ff05,32,54),(0x6a420,32,56),(0x5de26,33,34),(0x3e1ec,33,46),(32546,34,40),(0x9a4a7,34,44),(0x2c6fa,34,56),(0x60ea0,34,58),(0x67427,34,59),(0x609cb,34,60),(0xd3333,35,35),(0x253d2,35,43),(7011,35,45),(0x231741,35,46),(0x1d9710,35,49),(0x29282c,35,50),(0x4eb3eb,35,54),(0x17c9bd,35,57),(0xb3785,36,48),(0x68cfa,36,59),(352,40,40),(4879,40,50),(8578,40,51),(0x514b9,43,60),(0x211bb,45,50),(0x10ad38,45,51),(0x3de11,46,49),(0x43dea,46,57),(0x96ab3,47,56),(0x38e5e,47,58),(0x31453,47,59),(0x2d82fa,47,60),(0x3e56f,48,56),(0xd0c8d,49,52),(10297,49,56),(0xecc03,50,50),(24449,50,51),(0x2e342,50,55),(0x2c350,52,55),(0x131f61,52,56),(80006,53,55),(0x26e37,53,56),(21127,54,58),(0x5fbc6,54,60),(0x613a0,55,59),(0x21653,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(597,![40,-13,26,0,-5,-11,-11,-4,-11,-12,-10,39,26]),(33,![5,-13,-13,0,31,-11,-11,40,-15,4,5,-4,5]),(38927,![3,-2,-2,0,-4,1,1,2,1,0,4,-1,1]),(315,![37,-8,-40,0,12,1,1,-9,32,21,-27,22,-38])]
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
theorem conclusion : AffineWireTree.Solves t14690 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14690

namespace W113Vega13.C00.N14691
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14691
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14691.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2e8fdc9f722ebe6794ec,0x110101010021,[.raw 2 0x35dddfd 10 0x13c0204040136020304]⟩,⟨2,0xd459d4f0e22fd4b2d6a,0x110101011021,[.raw 2 0x35ddd7d 10 0x13c0204020306013602]⟩,⟨2,0xd617905a54c182cb2f2,0x1001010200110,[.raw 2 0x1f77fd7 25 0x136020a3c0538052f012814230f2208210320011905041e15]⟩,⟨2,0x36a88993c2552703ea68,0x1001010100120,[.raw 2 0x1f777df 10 0x13602013c0204020306]⟩,⟨2,0xb356ed15d755c402cd4,0x1001010110120,[.raw 2 0x1f775df 10 0x136020404013c020304]⟩,⟨2,0xb6fe27acfaa194e9ef2,0x1001010111120,[.raw 2 0x1f7755f 10 0x1360204020306013c02]⟩,⟨2,0x2602aa49cceb2e37776c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0x42e0e41124ca29610efa,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x10392c610d7c46a571c4,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d020f3814360a330a2f142e0a23081d02181e031913]⟩,⟨2,0x96d3aff160334ffcf82,0x110101211001,[.raw 2 0x35ddd7d 25 0xa3c0538052f012814230f2208210320011905041e15013602]⟩,⟨2,0x1cda34c6bd83d96231fa,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1150f0c1712ae311696,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x452959376c7b58a3374,0x1000102111100,[.raw 2 0x1fdf55f 25 0xa3a0a380f360a3305310f2e04210220021902181915013202]⟩,⟨2,0x273938455c08e8a89bf4,0x111011000012,[.raw 2 0x3575ff7 6 0x13202013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14691.length) := [(0x501205cdb84d4b010a,13,40),(0x1485459416fd07899d86,13,47),(0x268cfdfc377f94f7c774,13,50),(0xa6c4bf2745208dff4854,14,35),(0xc16a9eee2ef83dcd972c,14,36),(0x608f1e2014cb21343530,14,46),(0x4f1cb1324819e7f3fca8,14,55),(0xb7d82e19aae4f83498a,15,51),(0x1449f3b1f875e97a7b0e,15,58),(0x242802899c628e131b8,15,60),(0xe5edff3a49f48ff8026,16,45),(0x64e7d58de8385e889eb8,17,35),(0x8124f8f7df8365e15424,18,35),(0xcb436465339406848e,18,45),(0x5b5ab208e1fe56dd1bf0,18,46),(0x137ff65b8817f985a074,19,48),(0x7d05c517525a19093290,20,46),(0xc46e3c30451149796a0,22,22),(0x13011e11570f3a7a6f8c0,22,35),(0x71b74c0f7ae4e8ec0564,22,45),(0xa45b54dc14f86264fdc,22,46),(0x494096b2266462455406,22,54),(0x34f86ca02d9ae6b92966,22,55),(0x440012837cc96226d46e,22,56),(0xcc3f60bc71f07f607470,23,34),(0x1bdb82ae46881b6599da,23,46),(0x2c94b3fe10b452b6424,24,24),(0x949d40da2bd4d2ad2c,24,38),(0xae41f9d9a1d62d10dc0,24,40),(0x68eb4776e3c8272ff6c6,24,46),(0x682e969eca529bf59126,24,56),(0x80a4d92322d50aa12eca,25,48),(0x1ca1af78c2bf638c9418,25,50),(0x5173d17a7de7f25a17ca,25,59),(0x1fe9b228fdc62977378e,26,46),(0x14eedd662bf2f710d5f8,26,48),(0x32d6de31257ec11f7164,26,55),(0x653f81ccac89cd21a592,29,60),(0x9a900c271c97f6081f70,31,35),(0x7a348bf73e64835d3786,31,45),(0x1522d58c788185dfa494,32,32),(0x5885225c09ff68aabcac,32,34),(0x1fdb6dff24565f1a94b4,32,44),(0xa09715f76798789be430,32,55),(0x4c342a84363afd43aec,32,56),(0x13cc9e5c2b0f8fb6afe,32,58),(0x26b546a13a1bc7b86c4,32,60),(0x173d6af515695cd1e61c,33,34),(0xcf51d36cf2b43f63e60e,33,46),(0x13c373a8a04d4d532414,33,48),(0x5d0fe95ff9c00aef7ca,33,55),(0x48c03a1fcff0ac7cfbf8,33,57),(0x3fb6c28d9763c403c248,33,58),(0x280a3c5efb682dee3b4a,33,60),(0x7f72b996163d67f05d0,34,42),(0x245e5995fe4d920c7c86,34,59),(0xd7af2adee45b9b67a356,35,58),(0x34ab919ae9f5a04add0,39,54),(0x9678f00ce59634e174b,40,46),(0x2f39fa5afd8e6e91006,40,50),(0x7c61cb247acded2ba49,40,59),(0x7cc7e3949d0486f3540,42,46),(0xb653b5404c51c0ef66a0,43,50),(0x4c3202ad59703df5a8e,45,55),(0x45ce725f265f85d04256,45,57),(0x136b60759305b224e6212,45,58),(0xd8333ada7fd1ead3f4b6,45,60),(0x34f6c765f99958d4f87,46,58),(0x2acf692a854b26b82f1b,48,58),(0x872e95017edb7a33439,49,52),(0x2334be73e18d666107b0,52,55),(0xb2d4aa9ff4486143052e,52,56),(0x1255c33a1ab9f62dc6d2e,53,54),(0x6296a13855835125cc2f,56,59),(0x6f21828c2cc904d68f5,57,57),(0x39ca9f4fc290c8fb7a7,57,58),(0xe86c0bd98af8e23c5866,59,60)]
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
theorem conclusion : AffineWireTree.Solves t14691 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14691

namespace W113Vega13.C00.N14693
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14693
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14693.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x82f1455227f86de054d6,0x1001010111200,[.raw 2 0x1f7757f 10 0x13c02013a0134013206]⟩,⟨2,0x9551bacf9bf52d614dc0,0x1002010111100,[.raw 2 0x1ff755f 10 0x13c0201340132012f06]⟩,⟨2,0x13df3db678872cd5de3be,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13c022404013202]⟩,⟨2,0xa9a06efbfdf2394077e,0x111021000011,[.raw 2 0x357dff5 8 0x13202013c022404]⟩,⟨2,0x10315c8c13dd7e61198e,0x110101000210,[.raw 2 0x35ddff7 10 0x13402013c013a013206]⟩,⟨2,0x7420debbd864454debe4,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x13d801b3ff9e52c07ce8,0x110101000211,[.raw 2 0x35ddff5 10 0x13a0134013206013c02]⟩,⟨2,0x25f8f690c2783f565928,0x111201000011,[.raw 2 0x357dff5 12 0x1340132012f06013c022404]⟩,⟨2,0xf7da14f6cde3ee87c8c,0x110102001110,[.raw 2 0x35dff57 8 0x131020133020704]⟩,⟨2,0x1dd330a02c91b6732ebc,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c0134012f06013202]⟩,⟨2,0x57adefa86569eba4370c,0x1001010111201,[.raw 2 0x1f7757d 10 0x13c013a013206013402]⟩,⟨2,0xa274d48a2379902bf1ba,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x189237befa83b99f8a58,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013102]⟩,⟨2,0x4fef5b63351efec0b554,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d02053b05380f330531052e041d041802140a030f13]⟩,⟨2,0x1a0712f437b5807e4fde,0x110012001111,[.raw 2 0x35f7f55 25 0x12d020304053b05380a340f33052e052b0a22041d06180f13]⟩,⟨2,0x22394965c3e61aa9b7c,0x1000102111100,[.raw 2 0x1fdf55f 25 0xa3a0a380f360a3305310f2e04210220021902181915013202]⟩,⟨2,0x12f0788574f850e26e4fe,0x2001010100110,[.raw 2 0x3f777d7 10 0x13602013a0132012e06]⟩,⟨2,0x33f53a6336f0cb54b19a,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x5f60de1996e426267cc,0x2110101011001,[.raw 2 0x35ddd7d 10 0x13a0132012e06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14693.length) := [(0x315a8cfe06386774d508,10,40),(0x10f65f97facf6f70618a8,13,22),(0xdb74c4b753bff2396796,13,46),(0x170d7cf2c2ac4906ebbde,14,45),(0x18e540a1bd2cf82d856f2,14,51),(0x2f4a0ccaff2623435dd7c,14,59),(0xa544e271f464ebe69730,15,22),(0x31417bc601590f733380,15,32),(0xee9f1763226705bba908,15,46),(0x2a1684ce41a22e65b99fa,15,47),(0xcf166cc44af5a7e887cc,15,58),(0x3283c32e84923b4da630,16,32),(0xf263b9f445b3b75d0b5a,18,51),(0x2634bd417e6768ec9292,20,46),(0x3089aa996724560e32b4,22,24),(0xbdf73788aea8d9fce1fc,22,25),(0x1615e8b5ac8636271440,22,26),(0xee096dd7878193a24c0c,22,31),(0x34c434ae14cc9c4626f1c,22,45),(0xde783168027f85c644c,22,59),(0x66e85e5723215149a79c,22,60),(0x2c9a9e4f67eb41e93d0c,24,32),(0x12b6290d287ae8f050e80,24,46),(0xbc739e8df2037eb2f4d2,24,47),(0x2195d44c2fdf5018ec50a,25,46),(0x92d914de6bf4a16f2cd0,25,60),(0xb71a66d65e09535d2bda,26,46),(0x3b65552962a9f99a284dc,26,47),(0x2c05ef1af8360aa9f000,26,60),(0x922c881393831b30fde,27,56),(0x325f26d8b74f30d38d72,28,51),(0xb77f2428a548c895ad82,28,56),(0x8f6dc679a345554bf052,28,58),(0xc6c389c95a0a9fb1a6a4,29,29),(0x218b92d37e20d62f7c2,29,40),(0x2b2277efd181dd9f1c68a,29,51),(0x26c53d705b07edf0c4326,29,59),(0x262c067a3291271fd550,31,31),(0x92d94d15587e08551f56,31,45),(0x14da0949a398a32029072,31,52),(0xe62db2691163d8df3db0,31,55),(0xec53e03f176effb6554,31,56),(0x2f354dcff8977322396a,31,58),(0xb4c335d3c9160311c630,32,32),(0xef6544ed434ee4201234,32,36),(0x2a93c8bebe5ff19fcbee,32,46),(0x3cb523cd927b53eb8ebe,32,47),(0xee8d2b244602509339ec,32,59),(0x2d7490d3483cb554cd034,33,46),(0x4e52d5a1a711ead2d780,33,58),(0x7e2e1b62fd793f5b940c,33,59),(0x3644a212d8869fffef72,34,38),(0x54dcd4901cbaf83182,34,40),(0xbbf1f5e08766bafb114,38,47),(0x1f4807a3fc532a6fcdb8,38,59),(0xaad60f19c0da4068e04,39,60),(0x241720da235bd0f931a0,40,47),(0x64b0f73cc0ce135a6eeb,40,50),(0x1631cf3751ea748d0555,40,51),(0x103c431272af7518a1e4,40,53),(0xc77cf0f35f975f12d84,40,56),(0xb6ad74aac2d88d3a971,41,47),(0x3cf0029931f309533fd,42,50),(0x1985460fef46d35f16c4e,44,47),(0x369585280187d4833e78d,45,55),(0xbbac04ebe90b856ab724,48,48),(0xa2e97d7a39daddaabfb,51,57),(0x1feb2b97ba00e298b3a6b,53,53),(0x363ced9a4d2b4737a71b,55,58),(0x1f0901ca4861a551eef9f,57,59),(0x6a1ec3549b6c349dafd5,57,60),(0x34ee07739dfb66c6f7a62,59,60)]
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
theorem conclusion : AffineWireTree.Solves t14693 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14693

namespace W113Vega13.C00.N14694
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14694
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14694.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6245c97fdf6552234,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0x3606594c6da3583e3,0x1001010100120,[.raw 2 0x1f777df 10 0x13602013c0204020306]⟩,⟨2,0xc76010d5c832e6c9,0x1001010101120,[.raw 2 0x1f7775f 10 0x136020304013c020404]⟩,⟨2,0x6087b63db9cc7717,0x1001010110120,[.raw 2 0x1f775df 10 0x136020404013c020304]⟩,⟨2,0x111662df65ef598e9,0x1001010111120,[.raw 2 0x1f7755f 10 0x1360204020306013c02]⟩,⟨2,0x5083992f905dac834,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x52a66bf175b2fa482,0x110101010021,[.raw 2 0x35dddfd 10 0x13c0204040136020304]⟩,⟨2,0x1faa1ad444f0930ce,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d02053b05380f330531052e041d041802140a030f13]⟩,⟨2,0x4dba4d39d376a1d5a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x223b2cf00e8d8974,0x1001210101100,[.raw 2 0x1f7775f 10 0x135020304013c020404]⟩,⟨2,0xd71c159cf4ac46f4,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x72bd5e0a702acfd4,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x104fbc9c561a8272a,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xa783fe14e61b9fd4,0x1000100111102,[.raw 2 0x1fdf55f 6 0x13a02013202]⟩,⟨2,0xfae98d6ea85295c0,0x1000102111100,[.raw 2 0x1fdf55f 25 0xa3a0a380f360a3305310f2e04210220021902181915013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14694.length) := [(0x12681e211c9120816,4,40),(0x19c527eff0223d0b4,10,40),(0x16d470e4f22b89e0,13,40),(0xf5733a8a50d70554,13,43),(0x3d11cf53de5885d10,13,46),(0x73d0711746f6a4b82,13,47),(0x7ec446576b3b3e68e,13,50),(0x8b694272c78c0048,14,15),(0x90cb8d186598280,14,24),(0xa9dc9805feb0a9f6e,14,43),(0xa740579a878e064e2,14,45),(0x10d902b571abcd320,14,54),(0x4fd378abfa8f54246,14,55),(0x3db4ecb26a2858c04,14,58),(0xcb2e7022512f6acea,14,59),(0x58541a4153885ebf8,15,22),(0x26d527805fa08eaa,16,46),(0xf564741d020d20774,17,35),(0xc1fd577e09f609de,17,48),(0xe87cab825fbe2b3c0,18,35),(0x6f162ec92ec65ee62,19,48),(0x2c4825c313fc6b874,22,22),(0x37151c10abd3cb938,22,25),(0x1404fdcd7d9cffd7c,22,26),(0xa0d4665783b00a6d8,22,45),(0x7d02ed6e48d14fcb8,22,51),(0x50c6f9ef6bdecc5f6,22,54),(0x3212e00114cc8887c,22,55),(0xb12d20dfdc6b9430a,22,56),(0xb86ecd981f0c1a1cc,22,59),(0x3e448dc6d7fa2a644,23,46),(0x41afc35e44cf30d0,24,38),(0x4c791dc4fc4cbe6a,24,39),(0x10e45cd8e2a98ffa4,24,40),(0x43a0d396c97c69584,24,43),(0x2b324e08bc537080a,24,46),(0xf90c9f21c00655fea,24,48),(0xaf2b4b8aa69553042,24,53),(0x246ad98adafd3fc5c,24,55),(0x79d383c8176be9f7c,24,59),(0x1cdbb39cbbcc27e7c,25,29),(0x15035d8f03aa08aa4,25,48),(0x2c68208a2020f2e34,25,50),(0x7920444c173448b28,26,46),(0x5e7f12a53740de14a,26,48),(0x17e71c0cd1be412,26,51),(0x24c04e301289531a2,27,45),(0x817bf24222184ca9c,28,35),(0x122f3711e8c69892a,28,45),(0x3513eccbe0e5fe05c,29,29),(0x2d05bc49ef8f5d7c,29,40),(0xfe5798b178431264,29,55),(0x28d0acb80c1b0406c,29,59),(0x79a833b22f4b0ddf4,29,60),(0xdc2878f58fd29ae4,31,45),(0x17f172b35f11f2838,31,46),(0x11eff9cce0a528110,32,32),(0x42131a696132a0fe8,32,49),(0x61237c706168e9fd0,32,52),(0x6b2ea48d6321eb442,32,55),(0x26260f1dbbafc240a,32,56),(0x14bc9177e66425f6a,32,58),(0x1b293716d3457175a,32,59),(0xdd6364b37f58822d6,32,60),(0x526473452f66b1df0,33,46),(0xe86743fd7d675b1b4,33,58),(0x459a2c2d2542b7bb0,33,59),(0x307e4fb88c7838b1,39,46),(0x9aa2c4d1b15aee342,46,57),(0x3ebf7ec95a430c74a,57,58),(0x5b1e2cd145d70a219,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t14694 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14694

namespace W113Vega13.C00.N14696
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14696
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14696.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1fc6b0c4a014e13f52404,0x110101011021,[.raw 2 0x35ddd7d 12 0x13b0224020a020308013602]⟩,⟨2,0xc0c2c39dbe58f8e2731a,0x110101010021,[.raw 2 0x35dddfd 12 0x13b0224020a060136020304]⟩,⟨2,0x48f755d38e7b8b8cd19d8,0x1011012000011,[.raw 2 0x1d77ff5 27 0x12b020f3b0a390f380a37052f052c02210c20021a021802102817]⟩,⟨2,0x575553cb7dc67fb246646,0x1001010100120,[.raw 2 0x1f777df 12 0x13602013b0224020a020308]⟩,⟨2,0x53805375235132e247086,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x1d0c8b79abe4788d9a310,0x1001010200110,[.raw 2 0x1f77fd7 18 0x13602013b0138012f012e012d0222020a0e]⟩,⟨2,0x2a7d4cf234838616a08e4,0x100102111100,[.raw 2 0x37df55f 27 0xf3b0a390f380a37052f052c02210c20021a021802102817012b02]⟩,⟨2,0x18d9d59a4be474eea8d7a,0x201001010011,[.raw 2 0x3f7ddf5 25 0x13b02053a14370f2e0a220220041f021c02180816020f1e15]⟩,⟨2,0x32ce025a110b28d40ccb8,0x101002010011,[.raw 2 0x377fdf5 32 0x13b0201d738373501d72e1e2b01286e240a210c202c164a150a14200f02de19]⟩,⟨2,0x44c90b50a4f8213d67c2,0x1001010200111,[.raw 2 0x1f77fd5 31 0xf3b053705360a350533052d1424021a08161913013b0138012e0222020a0a]⟩,⟨2,0xb8f44c66f96495ce29c6,0x1001200111101,[.raw 2 0x1f7f55d 10 0x12f020204013a022404]⟩,⟨2,0x391d8e65198124c7da92,0x100101211001,[.raw 2 0x37ddd7d 18 0x13b0138012f012e012d02220c0136020a04]⟩,⟨2,0xb063684b513dcfd64490,0x110101211000,[.raw 2 0x35ddd7f 31 0x13b0138012e0222020a0a0f3b053705360a350533052d1424021a08161913]⟩,⟨2,0xbb07cd044c73153f0552,0x110101211001,[.raw 2 0x35ddd7d 18 0x13b0138012f012e012d0222020a0e013602]⟩,⟨2,0xea89cf3ea0856340d81a,0x1001012111001,[.raw 2 0x1f7757d 25 0x53b053a0f380f330a2e052d052b01280c1a0a032315013402]⟩,⟨2,0x76f5a270695e36434b8e,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013102]⟩,⟨2,0x655006fa7947056e1cd8,0x1001102110000,[.raw 2 0x1f5f5ff 29 0x53a0a380f3605341433052f0f2e0a240a22061d04181917012d020304]⟩,⟨2,0x7815966f863a616a798a,0x1001102111000,[.raw 2 0x1f5f57f 27 0x1e3b053a19380a361433192f232e0420021902180c143217012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14696.length) := [(0x46c884234c8234d2fc026,0,40),(0x5d6453c92a86d2694b70,4,40),(0xba2a25654ff18311ffa60,10,31),(0x16197239baa01d80e975e,10,40),(0x498c0001ef6f2b990889a,13,59),(0x31a145a2896ec304a34ec,14,26),(0x4d2f557b5bcb2aef2efe8,14,34),(0x3347c9add58e737f285764,14,36),(0x3d10f78589312bc247d24,14,59),(0x8426e7294fef445ffbf0,15,31),(0x10c9ebb18fd5a25f6f5aca,15,45),(0x94d4b3144afa04d71dcde,15,46),(0xf2d3f549b6eab3401127e,15,47),(0x18d2d7b426c3ad707516e,16,59),(0xd53cd1b23dedfe903f4c,17,59),(0x71ea540fc3cef48a6d7f0,18,59),(0x558b49a63d50be73b0e4,22,22),(0x5d24df37939fdf95acef4,22,26),(0x107af26c177aae855453c6,22,54),(0xc38c228b92539967efca6,22,55),(0x1926561ad97ce695bcb24,22,56),(0x4a6245e713662a66c8b70,23,46),(0x39b8a2b191bb551b43684,24,31),(0x500e9c736d7945c2ba7cc,24,36),(0x1373d74746ba09663f52a,24,40),(0x31fbc9a28c3fb0125fc62,24,46),(0x2d6f0437939813d2df1da,24,47),(0x59c72ea5468b847be5666,24,55),(0x8b21a0a24263e87c5b144,24,56),(0x14238caca2dbad2601564,25,47),(0xf56af074b8d1577f56ba4,25,53),(0x731eb115534fb9cd07c92,26,46),(0x19c8489053c7ebe47c5e6,26,55),(0x780c4e323a7efbffc675a,26,59),(0x55dd1bb823cebbc29fc8,29,31),(0x20acc56896371fea57882,29,47),(0x4843d995831e8d08285e6,29,56),(0x78ed6f57ae439ba1c614,30,46),(0x29429675bc967d0b9555c,31,33),(0x58f0072b4c1b6bb1179a8,31,46),(0x43cda77980c595a129f2c,31,59),(0x7102f75c9ce9fefdefdc,32,32),(0x1656e0e76c0cdff324b220,32,34),(0x42b516d05ddfdc0debbbc,32,47),(0x66891eb3b45982a5fcd8,32,55),(0xd9a875f848462d3d56c9a,32,56),(0x480670a88b12fbb7fd86e,34,38),(0x3796e29349a84968a9abe,34,53),(0x2ab0d46b5c3b188137d7c2,34,56),(0x26e6e2e497d721f8ac3ce,35,48),(0xc2407241b5fdf10cd04e0,35,53),(0x4e331ff29fd1baacf16,36,38),(0x1308d792eef4bbe99dab3e,36,53),(0xf1eb7ca84b6e0d8b5005,38,46),(0x1a6f6c415975a5fdad549,38,59),(0xe4b7e9be9c603a0a23fa,39,46),(0x7c111d5e9ce37fc05392,39,58),(0x100278a826aef9f73781,39,59),(0x404d852a2377df25e22,40,40),(0x1a0d6cf04217e1d182276,40,43),(0x159e9740d52352b5dfbfb,40,45),(0x4e00a0520ee23c9722af,40,46),(0x1ca6474e186b9d625e99,41,46),(0x7443e1aa14a6b6af586c,41,59),(0xb5f7b1ebb697c6ba2d819,43,43),(0x1d3e5fa97301d8f05b2212,43,58),(0xe172b3c2c6d11e9006b05,45,45),(0x9f8ef16f2b40fd4f913c8,51,51),(0xd86f7f2b0220dea772033,52,52),(0x13406d0131e73575023e4e,54,55),(0x50c1db151f466d360b1f1,54,56),(0x81ddbfd86f03d682051a9,54,58),(0xad137b32e7c0d3e8176a0,56,58),(0x9e49985a1fdb2698bdd,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14696 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14696

namespace W113Vega13.C00.N14699
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14699
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14699.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1270d56645452d49b7e7c,0x110101000210,[.raw 2 0x35ddff7 10 0x13402013d012f012d06]⟩,⟨2,0x41ac08a24a172c487a30,0x1001010111200,[.raw 2 0x1f7757f 10 0x13d020134012f012d06]⟩,⟨2,0x37deed9b96b94ce9c464,0x1001010111201,[.raw 2 0x1f7757d 10 0x13d012f012d06013402]⟩,⟨2,0x7e5f0127d02b8452a84,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201330207020306]⟩,⟨2,0xb3c60810621fef71c6b2,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13602013c013a012f022402230a]⟩,⟨2,0xf8030f9d32410d8985d8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13d022404013202]⟩,⟨2,0x556714848c7b0f6d415c,0x110101011201,[.raw 2 0x35ddd7d 6 0x13c02013602]⟩,⟨2,0x2f8f64df1ffa1f10c502,0x1002010100110,[.raw 2 0x1ff77d7 10 0x13602013c013a012f06]⟩,⟨2,0x5a81908fdba22aa7b78a,0x1001010100210,[.raw 2 0x1f777f7 6 0x13602013c02]⟩,⟨2,0xc4b3426526702379474,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13d0134012f06013202]⟩,⟨2,0x5c66ec9052cf13365c1c,0x111021000011,[.raw 2 0x357dff5 8 0x13202013d022404]⟩,⟨2,0x9dbbb5aa395d50f9730,0x112101011001,[.raw 2 0x35ddd7d 10 0x13c013a012f06013602]⟩,⟨2,0x4f52be7aa5944ba01c6c,0x1001012111001,[.raw 2 0x1f7757d 10 0x1330207020306013402]⟩,⟨2,0x1b5a4870ff43261e37ea,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x765b268a08f171ba6a08,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013102]⟩,⟨2,0x3f06fc03669627c4bdd4,0x1001102111000,[.raw 2 0x1f5f57f 25 0xa3a053805360a330f31142f0a2e0220041904181915012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14699.length) := [(0x122bf4836eaa5d6dfb1a,0,40),(0xa52c6da2b098ec59ed38,13,22),(0xc176292acfca11a26a2a,13,55),(0x149c5d9ed2299df5ad3cc,13,57),(0x48df958fedbc617421d4,14,34),(0xb0eb982df6394257b190,14,35),(0x91da5943b228734d57a4,14,45),(0x32cffa8cc8ef2d1504ae,14,46),(0x410461b280022a636ec94,15,47),(0x52f5e8246c6d64cbfb7c,15,55),(0x369afdd09d2740a49ee28,16,61),(0x674f57caff11a68f36b8,17,35),(0x560fd2616604aec7a0ee,17,46),(0x93bc2f9c830c13e59250,18,34),(0x46d6ffaedddb73a9a954,21,46),(0x52f5e8246c6d64cbfb7c,21,55),(0x22013dcdc3e92867c238,22,22),(0x55907ab6168ca3f2139c,22,25),(0x7d5405cffa01a853aec,22,26),(0x1703f9b8b54863ed4db54,22,45),(0x89527696896fba0d243c,22,55),(0x2a46bf7ded001e4fded6,23,58),(0x2a1da64fc4e1982fa4514,24,47),(0x19d7536d842fa29a4c8e,24,56),(0x1b0c8b125c2590eb7b7ce,25,46),(0x10e11f8ed4fc13a120d20,25,47),(0x339291d38ce7a2d7fd7e,25,48),(0xb44a44093f7a054738fc,25,58),(0x28a74b497e665d80aff42,25,61),(0x49e8ab7643e6fc7e8ebe4,26,34),(0x131b51ae2549bbe48f9c0,26,46),(0x17f33e46b3dad306ee4b0,26,47),(0x55167de0fbb8d9f172de,26,57),(0x81a001bbb6a4bd345196,26,61),(0x61c18bdbd82ddc815994,27,55),(0x7fd649865eaaaf4ab210,29,35),(0x2271d989512007bfeaea0,29,51),(0x4869b4330d2ba6fdf19c,29,55),(0x1127c167e3e4481c96c42,29,56),(0x225fe98a5ceb21d5c67c,30,46),(0xc776bce4ed8a3ca49342,31,45),(0x26f1fe72cde8253fe25c,32,33),(0x172b3b375ea36f8d25860,32,36),(0x16646a6bd79df9a21f6c8,32,46),(0x254bd7fd49bfed21d4e0,32,47),(0xdca1e300548f3e3ecae,32,49),(0x111b9bce1d98c4004e60e,32,56),(0x154edf7f90c8bbeb2597c,33,35),(0x256f05061149c7ef632a2,33,46),(0x3b73764f1dc2c804dea0,33,55),(0xde4cacd29893cda74b5a,34,38),(0xb7c46a39ebb28e3d5e8,34,40),(0x15fe0c465d5f4296ab20,34,42),(0xfc58963750ac020040c,36,38),(0x59cbd119a2673ac3e24ce,36,60),(0x27e8d3622d255a99d99f,38,46),(0x6f39b2a86cefcf78c6f,38,51),(0xcc27a1aed254f531765,39,46),(0x1006e47648b4f4a990cf,39,51),(0x4449a9e5a5dd0618b748,39,58),(0x2ab6424ce167f8585bc,40,40),(0x2928c7d6abe73b4b20f3,40,45),(0xb6a89cf8d77abf20669,40,50),(0x1325a7d1eb3d2e882c51,40,51),(0x20f54b2eb5af9ca03f7,40,59),(0x16453d480c5495bc0af6,41,51),(0x118c3563eb0c2a1bde37,42,51),(0xbb0646792102f6d3ab3,43,58),(0x3ee1818f466f8f60226d8,45,55),(0x7827cec32fe943d60a2c,48,48),(0x27cee11169d2354d286c,48,51),(0x10978dae611f8c3ee71c4,52,52),(0x3f8e945096235b0c12d1c,53,56),(0xac86e98d23031725de69,54,54),(0x57a82bf104df4bb5571,57,61),(0xda055bca2e4e4cc04742,59,59)]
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
theorem conclusion : AffineWireTree.Solves t14699 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14699

namespace W113Vega13.C00.N14700
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14700
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14700.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xb5b5ce5a6dd8892278,0x110101010021,[.raw 2 0x35dddfd 10 0x13d0204040136020304]⟩,⟨2,0x2b05f252c22491393e,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x1c1c12561c0f4731f64,0x110201000011,[.raw 2 0x35fdff5 22 0x13d02012a01290128012701261421141a461801af11]⟩,⟨2,0x402bab362455a196aa,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013d02]⟩,⟨2,0x621233141aaf4ac65e,0x1001010111120,[.raw 2 0x1f7755f 19 0x53a0536052e0220061a02180a010f0f013d02]⟩,⟨2,0x7178de61381e2b1de4,0x1001010100120,[.raw 2 0x1f777df 10 0x13602013d0204020306]⟩,⟨2,0x7c812d542f22c8daa0,0x1001010200110,[.raw 2 0x1f77fd7 25 0x136020a3d0538052f012814230f2208210320011905041e15]⟩,⟨2,0xe8804cde60c7a7168,0x110102011101,[.raw 2 0x35dfd5d 14 0x13c02013a01360133022402030a]⟩,⟨2,0x87c97e4db1f02ac22,0x110012000111,[.raw 2 0x35f7fd5 25 0x12d020a3a053805360a330f31142f0a2e0220041904181915]⟩,⟨2,0x479ffbcfabf7fe59a,0x112101011001,[.raw 2 0x35ddd7d 10 0x13c013a012f06013602]⟩,⟨2,0x410d8c4a85e960de8c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1f6e71c8b436bae8c4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x88a5926558a28a5f86,0x1001102111000,[.raw 2 0x1f5f57f 25 0xa3a053805360a330f31142f0a2e0220041904181915012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14700.length) := [(0x8e48fb0f1725f0bdba,13,46),(0xac92adaeb57c6dba,13,47),(0x1b3df0866cc20cc7aa,13,50),(0x932ad55be4b081aa4,13,57),(0x1927a6b348d93773c,14,25),(0xb69bd4116f4b0fcb64,14,36),(0x2fdce566703f4d13ba,14,45),(0x15256b379eb54359d2,14,46),(0x2271fa1e3ef88669b8,14,55),(0x6560fde14cb97f2de8,14,58),(0x1b11ceea0a38dd4fa32,14,61),(0x1c372549354fc66d4a4,15,47),(0xb37967cccf6935ca92,15,55),(0xa08453e0510a1d9336,15,57),(0x215ca8cc8fe9f96a390,15,60),(0x49d439ad6a9bfabe2c,16,45),(0x1ab45b99ac0050b5a34,17,35),(0xbd01cae9b5c0a10f56,17,46),(0x16f31f3cebfc2276820,18,35),(0xa987a2ce1de5011e0e,20,46),(0x370ba2cdf983918cde,20,58),(0x17606d5c7f27b7b49ac,21,55),(0x5aef75c1f994086208,22,22),(0x4e404a248be3f8105c,22,25),(0x1b9720bdb5e70b4750,22,26),(0x40fd448fbeba4d35c68,22,35),(0x92b02f630289665498,22,43),(0xa00d3d2f978183f90e,22,45),(0x41bf0724644050b812,22,56),(0xbf081bf28ca0b352d8,23,46),(0xc28d6dfb2312457f1a,23,51),(0x47d8c0728c1aea5eb8,24,24),(0x1438ea02e0085d02480,24,32),(0x1cde6676a5dc9e9d66,24,40),(0x82f3a80f85eaf782aa,24,48),(0xc9123fe110ffe5bdfe,24,55),(0x22cd7af9bc5617a5d0,24,56),(0x348d6d2a6a887da877c,24,58),(0x1c0fd71ca72534b3d60,24,59),(0x1c1481fddfd5f5b4bd0,25,60),(0x1d098bad23a7b880402,26,46),(0x321b341ec57311efe72,26,48),(0x36be2f5679dc588e16,26,55),(0x6a9a000155f42b3702,26,57),(0xe7dbc1bd2d7bb189d8,26,58),(0x13f2c66a08b7db45484,27,35),(0x155ad2c3879b481f68c,27,58),(0x14381aa4b04b507a308,29,46),(0x193c10bdb24b2732576,29,51),(0xc5a4e9ba4468b01e16,29,55),(0x1ccedc8cf01648cee84,29,61),(0x13119c9b1176f21af78,31,34),(0x127b6bb2a93c6f07b2e,31,45),(0x51f92bdd67155bd1b0,32,32),(0x68dbf51a2cc4e92628,32,44),(0xb94c77b6f411bdf77e,32,61),(0x1987d70fdd7d70dbe4a,33,45),(0x12177fab6c6363186,33,46),(0x89280336fb2f33f246,33,60),(0x209cfe4f58d6b87deb8,33,61),(0x25ba0e337e2cf07a42,34,40),(0x1a6ff1b9f7042fd31a,34,41),(0x25d5f857a28243e562,34,42),(0x52ba6a6ba042cdb700,35,39),(0x1a7852d3cf8178bc9,38,46),(0x19bb8ef1cbb2b2d544,38,55),(0x4b39713183e0e94a25,39,46),(0x10c05d9d9cc8b9de68,40,46),(0x19ce411aaa5f2c0da9,40,51),(0x23fe45824e70ca0745,40,58),(0x44fddf5a33731be8bf,40,60),(0x28bbe72c4dce6019dd,41,51),(0x5603ef6b58fdcafa96,41,58),(0x8e0afd52b13ec25dd,42,58),(0xfbd32d206122cdb0f4,45,57),(0x4f94c25314f30fec61,52,55),(0x18bc156aee65a2367c2,53,56),(0x1abab832f7f02fcf94,53,59),(0x3a0854afdad5dbf3ca,54,55)]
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
theorem conclusion : AffineWireTree.Solves t14700 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14700

namespace W113Vega13.C00.N14702
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14702
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14702.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x72de147b755646c6a63b688,0x1001010111200,[.raw 2 0x1f7757f 10 0x13d020134012f012d06]⟩,⟨2,0xe26a4804eda99a07431c1c,0x1001010111201,[.raw 2 0x1f7757d 10 0x13d012f012d06013402]⟩,⟨2,0x1900d344c3e2f53b16c4788,0x1001200111100,[.raw 2 0x1f7f55f 12 0x13d0134012f060132022404]⟩,⟨2,0xcacc17a3b3acf2928defa2,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13d0134012f06013202]⟩,⟨2,0x802b6b3391b32f01ed0a3e,0x1001010110021,[.raw 2 0x1f775fd 12 0x13c012f012d020408013102]⟩,⟨2,0x5cc3cd4eccdfb855eae4a1e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13d022404013202]⟩,⟨2,0x122ef0878ccc4f8be0ebfa0,0x110201000111,[.raw 2 0x35fdfd5 16 0x134012f012d06013d013a012f022408]⟩,⟨2,0x7962b133b9ffc092d076e0,0x1002010111100,[.raw 2 0x1ff755f 10 0x13d0201340132012f06]⟩,⟨2,0x14c4c6c3484ccc3dc8f4454,0x111021000011,[.raw 2 0x357dff5 8 0x13202013d022404]⟩,⟨2,0xa3abc827271dea3218bd71e,0x1001010100020,[.raw 2 0x1f777ff 20 0x13c02012a01290128012701265a21141a01af0f]⟩,⟨2,0x37ec1ae059c94f159a7a9a6,0x1001010200011,[.raw 2 0x1f77ff5 26 0x13c012f012d06012a012901280127012614214620141a01af11]⟩,⟨2,0x21601a426bc92e8a44bcd90,0x112101000011,[.raw 2 0x35ddff5 10 0x1340132012f06013d02]⟩,⟨2,0x25732814a0d3e995f2708cc,0x111201000011,[.raw 2 0x357dff5 12 0x1340132012f06013d022404]⟩,⟨2,0xc5e66f690200e78e1aa4de,0x110012000111,[.raw 2 0x35f7fd5 29 0x12d02193c19392338283305310f2f1e2e08200c1d0a180a140a034b19]⟩,⟨2,0x43c4b87d8f8003e88e11d70,0x2001010111100,[.raw 2 0x3f7755f 14 0x13d02013c0134022f012e022d0a]⟩,⟨2,0x69ad89e57d8f486220d78c,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013d0134012f06]⟩,⟨2,0x28e4562ec453e3ac0531bf0,0x110101010121,[.raw 2 0x35ddddd 23 0xa3605350a330a2d0a240a21061d040f1911013c020304]⟩,⟨2,0x725c94580348c0f2c653ae,0x110101210101,[.raw 2 0x35ddddd 29 0x53b0a33052f0a2d052c0a2202210220021d021b020f0f17013c020304]⟩,⟨2,0x1ba845198fabc1d4509ede0,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13d0134012f06012d02]⟩,⟨2,0x237b2b2d2e929871b4a2732,0x1001102110000,[.raw 2 0x1f5f5ff 38 0x2b63c01e13803813405a333552f02ac2e06291e20781d01d2181a141a13078419012d020304]⟩,⟨2,0x1e3b5410643ce292327bf1a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x14cd4ac5ae09bf7c76bcc4a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x48449a7b4bc1908bcee2f72,0x2001010100010,[.raw 2 0x3f777f7 12 0x13c02012f012e012d020208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14702.length) := [(0x3066ed9f35a098945a7437a,13,48),(0x7a0f57c055a5e3f6d80146e,13,57),(0x2b1f64d8adb4bdb3d2f700c,13,60),(0x19d4eaaa5e1cca2923f10e4,14,14),(0x47393be1a150dad05f1ea78,14,22),(0xa86def9464b533d494ce4e,14,43),(0x963876b5e6c3601b7618168,14,45),(0x23bc4236304f26d81c02ec4,15,22),(0x3d8015794e37976d9e27f5e,15,46),(0xade6c46a5e38e7f9253e38,16,22),(0x1c5ecf27ce88ff0c495f21c,16,46),(0x110a4d0cd9bee23c1b6988ee,18,61),(0x3df771c3405d5e5cb14f46,21,58),(0x5e280ef09acdce3d082c662,21,60),(0x4a1ee9440f58ed29faa285c,22,25),(0x3df04f4d267eea4910b5210,22,26),(0x2819a8ae37db7b4ff0b2e4,22,40),(0x3eeb841d35ea666ade3f2be,22,55),(0xf27231668a11a89ce3e63e,23,46),(0x4924d9f3991cf5aff92ccd8,24,24),(0x23c8dac5b4dccf37a82a8fc,24,32),(0xdc5b15501d3f01b06ded76,25,47),(0x5df0ed4d8f52522e07e1b2,25,48),(0x1a86878265ca6873bc423ec,25,58),(0x200995be59161fe3d2b5d16,25,60),(0xdbc9190fb67e4d336fbc398,26,46),(0x9ed0f6853a119676fa0c5f0,26,47),(0x335036704d440eb07a33730,26,48),(0x1258081dee06ea768fdd61a,26,55),(0x109dfbf1703cff8f8c4e084,26,57),(0xa02e470078d1c805e87cbd4,26,60),(0x513b188c2c3c471258f2aee,27,58),(0xb3adfe7796445a4f06c8d4,28,56),(0x606a965a0f0b3d8cddc7178,29,51),(0x4e5473ccb7444fa73a248e6,29,56),(0x3472c4e7bbe9de6d0eff98a,30,55),(0x5e8143d79bf8070d0f254c0,31,31),(0x99e88fc9c06a6cdde324f74,31,59),(0x11ab1bfc506220ba203ad6e,32,38),(0x9526ec185672ba729f210,32,39),(0x980d39b07d6865ba0fab80,32,40),(0xe889c5f7e5ef35d2f04e5bc,32,53),(0x16f8fd912b4e8feab168c38,32,55),(0x271f9f3e8f7c1e14074a9d40,33,46),(0x935011ad7556ac074a52230,33,55),(0x25eb3eb19a3dec39d2cde12,38,46),(0x34c42acd4dfaa8f000625f4,38,47),(0xd74ccc38dbaa8e6a12c66,38,55),(0x88fa1e5e441d14254b8982,38,59),(0x61f74336f457d6fa713a72f,38,60),(0x28c7abb6663217148836fea,39,45),(0xc5b9e423afdbc504b024ea,39,51),(0xa240af3b7467e67366bba,39,61),(0x1c01e305d7c85625a8fa6,40,40),(0x39acc7653c11fd106d5fb65,40,45),(0x1445a5f99072bebe6dcd599,40,51),(0x10278d3bf6f92872dcc657,40,59),(0xca7f275da948283aeb6cc7,40,61),(0x13f5f283b45d30f359860eb,41,46),(0x5967a712ae2376ab60a64d9,41,47),(0x4c119fc2ce33c6fad28c13,41,51),(0x2ab56b6403d124495dccaf2,41,58),(0x638d2e60793c6cc5300520,42,45),(0x22e853f2e8a24cea037768,42,51),(0x1b3acf792856dc47ea6e8fd,42,55),(0x735144f0523b5278d40da8,42,58),(0x74ee4e3862e94217764f7e9,57,57),(0x285e7c10a3e0bdf3b54e6f2,59,59)]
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
theorem conclusion : AffineWireTree.Solves t14702 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14702

namespace W113Vega13.C00.N14703
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14703
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14703.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1e4e903cf17b47878fab40,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013d02]⟩,⟨2,0x1e4ca9d75585b79cca40c,0x1001010111021,[.raw 2 0x1f7757d 14 0x13c012f012d020402030a013402]⟩,⟨2,0x12a88c2439afddf390858c,0x1001010100120,[.raw 2 0x1f777df 10 0x13602013d0204020306]⟩,⟨2,0x2d97bf082c5609065eab0,0x1001010101120,[.raw 2 0x1f7775f 10 0x136020304013d020404]⟩,⟨2,0x5cd1f4a08b67c4eb05c3c,0x1001010111120,[.raw 2 0x1f7755f 23 0x1e3c053a0536052e01260c210220101a02182813013d02]⟩,⟨2,0x86aa8879f01abfad1deba,0x1001010200110,[.raw 2 0x1f77fd7 25 0x136020a3d0538052f012814230f2208210320011905041e15]⟩,⟨2,0x2cff3d774cda3c5f385cf4,0x110201000011,[.raw 2 0x35fdff5 22 0x13d02012a01290128012701261421141a461801af11]⟩,⟨2,0x75f6bc9bb50ba01445152,0x1001010200011,[.raw 2 0x1f77ff5 26 0x13c012f012d06012a012901280127012614214620141a01af11]⟩,⟨2,0x7207542deec3d2230faac,0x1001010110021,[.raw 2 0x1f775fd 12 0x13c012f012d020408013102]⟩,⟨2,0x660d33de278e48373a3e4,0x110101211100,[.raw 2 0x35ddd5f 26 0x12a012901280127012614214620141a01af11013c012f012d06]⟩,⟨2,0x8fb79bd5bdab6cd6b9540,0x110012000111,[.raw 2 0x35f7fd5 29 0x12d02193c19392338283305310f2f1e2e08200c1d0a180a140a034b19]⟩,⟨2,0xe967c773e948e862e50ec,0x110101010021,[.raw 2 0x35dddfd 10 0x13d0204040136020304]⟩,⟨2,0xacc7d40862ae74b67096c,0x110101210100,[.raw 2 0x35ddddf 27 0x53b05360533052d052c0420041d020f0f11013c012f012d020308]⟩,⟨2,0x5c9dcb044946bb0e7e41e,0x1001102111000,[.raw 2 0x1f5f57f 29 0x193c19392338283305310f2f1e2e08200c1d0a180a140a034b19012d02]⟩,⟨2,0xb827a68b8e6c15798131c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x4714daf3da67917d51a06,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x16ce8f93ce7a47cab2bd54,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14703.length) := [(0x1f482ef23c6b3db1a1152,0,40),(0x80984348507f5aa1428a4,10,40),(0x6894bda6209bf6e83cad28,13,47),(0x2afef3e80ab3f6154eda02,13,57),(0x16fdce12037375267d30b4,14,15),(0x125bd970b669a6bac90de,14,40),(0xaebff6314573c53d14114c,14,45),(0xce5a551741095c790c200,14,46),(0xa7ec2b6eeae16dc4da174,14,55),(0x165aa0355d1935cd336052,14,59),(0x75b99302306d0907e91926,14,60),(0xedcf6415cfc6488cc68d4,15,22),(0x1e0982463438f04185490,15,40),(0x39718c519d9f8c12805c,16,46),(0xa16eb38195049af576fd8,17,34),(0x279a7fd4f3b34d1ebbf5ca,17,48),(0x4c749e3bd38cbecca9befc,19,34),(0x88affad0d88c8a608bf84,19,48),(0x1104e6eb2b290fd00d4ffa,19,51),(0x2eec8a4a29b1d7f7363c2,21,46),(0x3d886e9814847c3cabb1c,22,22),(0x286fda829d5a8d2de7ba38,22,26),(0x129bcf5c54451e64e9e300,22,35),(0x79505f5628396934677e,22,40),(0xbc15f8a04188dc3c451fc,22,45),(0x14f704d2056fdeda4b4bb2,22,46),(0x571d2058bd411f0a803f8,22,48),(0x3450fec4389cb73d97851c,22,55),(0x3f388898d5ce3e25a343be,22,56),(0x2303876ad7ec57c8759688,22,60),(0x15b945aa3f5a157bd0cd32,23,46),(0x3219ca5831e8097795414,24,38),(0x71795417a5aaea537d7aa,24,40),(0x20485d6b9a81ef6b9d9e84,24,48),(0x53b7a7db1ec20cbc522e38,24,55),(0xdec20eaec85700109fc2a,24,56),(0xee6ebb187f4487c66dbee,24,58),(0x7e037e54e42e967c362390,24,60),(0x16f9d02d49f1649311a3e6,25,47),(0x15278f210f038394500d0e,25,58),(0x3b0d37ca2ba703f6013b02,26,46),(0x1b482cf16effac1dc7f56a,26,48),(0x17af4e22ceef0893e9a0a2,26,57),(0x32c4122757d43fb3928f2,26,58),(0xee47398d22a45827304d8,28,32),(0xe196942d26e08d125c234,28,34),(0x4b78ea80f8b32a43432d0,28,35),(0x66bf1cfd3319a64ba72a,29,40),(0x7028786da7187c15f7a6,29,44),(0x274511b441712eb7fbf93a,29,45),(0xa8d33cf3c28b3cf870500,29,51),(0x39718c519d9f8c12805c,29,55),(0x47df155661e92a19f2c08,29,60),(0x219ea6ec70bb356e28811a,29,61),(0x8b049b6f5c686e2cf598e,31,45),(0xd7c71a74c96c539313a74,32,32),(0x1db56290cd8d29aab02666,32,53),(0x247df47ffdc023e4c20984,32,55),(0x93f33beece74806e0440,33,40),(0x5d71b9f65c93480b49fe68,33,46),(0x3d033cd446281c20997cac,33,55),(0x1c75f2c5ed26ea7783b04c,33,61),(0x3f883d4e4bf0d3d1ee842,34,39),(0x4369eccf5305bc77e0691,38,46),(0x4d41edbf4712595c6eef1,38,58),(0x53be0561b2161177b89e2,39,46),(0x140ad2cbcf20a01907dc1,39,51),(0x1d9452a3e930ebec1861a,40,45),(0x47bbff8fa8f86116c6475,40,51),(0x323f6228eb6ac7abbc8ed,41,51),(0x99523fd6cd4ded535d995,41,58),(0x4f3b31e076ef60d133b0,42,46),(0xbb94bdb56d7c9cfef660,42,51)]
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
theorem conclusion : AffineWireTree.Solves t14703 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14703

namespace W113Vega13.C00.N14705
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14705
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14705.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x16fdfdef0abc736a,0x1001010111200,[.raw 2 0x1f7757f 8 0x139020134020004]⟩,⟨2,0x5dedaa3773b47f8c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404013202]⟩,⟨2,0x62aca66333cdd890,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x11bb3ef9d7c94370,0x110101000210,[.raw 2 0x35ddff7 8 0x134020139020004]⟩,⟨2,0x2bacfe0ee26e5130,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201330207020306]⟩,⟨2,0x4313b6c808f0008e,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1390134012f06013202]⟩,⟨2,0x2e1ab49f03880d96,0x110102001110,[.raw 2 0x35dff57 8 0x131020133020704]⟩,⟨2,0x7918587ccb250146,0x1001010111201,[.raw 2 0x1f7757d 8 0x139020004013402]⟩,⟨2,0x6e52092c5cde480,0x112011000011,[.raw 2 0x35f5ff5 10 0x1320201390134012f06]⟩,⟨2,0x70d937118f6ec7fe,0x111021000011,[.raw 2 0x357dff5 8 0x132020139022404]⟩,⟨2,0x427fa6fc8fa8b90,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013102]⟩,⟨2,0x1f4a338f74b61f68,0x1001012111001,[.raw 2 0x1f7757d 10 0x1330207020306013402]⟩,⟨2,0x3136bcee4d6ebee6,0x2001010100110,[.raw 2 0x3f777d7 8 0x13602012e020004]⟩,⟨2,0x8f71a621c4f0044,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2290fa04787389d6,0x2110101011001,[.raw 2 0x35ddd7d 8 0x12e020004013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14705.length) := [(0x24906bce0d7630f8,0,40),(0x23da945d887aac31c,0,56),(0x3c7f26229b7ba8118,3,13),(0xe97ceb5c0a3998fc,3,22),(0x17bf377c51261bda8,3,26),(0x4f54b6985358f9a08,3,32),(0xb0033e8c98d8c6f8,3,48),(0x944cc3351d550322c,3,56),(0x2ecf62bdd9f005e4,13,35),(0x9547bc3caee4c1b6,13,46),(0x9eb44f282fcf54,18,56),(0xa19fde9b6ab2cca,20,46),(0x8f950bd364865188,22,34),(0x1071ae548742ae364,22,35),(0x2af5d4a240b80dcd8,22,36),(0x17699c7ccfbc9fa9e,22,45),(0x199516abc89ffb08,22,46),(0x5578c0daf57a47fc,22,55),(0x499e29b5426d5994,22,57),(0x9e3456b0c6e3dac,24,24),(0xc1531fdcb57a5b2c,24,34),(0x327a6f56cbccae69a,24,47),(0x20a3b1200b183ba84,25,35),(0x48a038272ff9c0a0,25,46),(0x2f0d6fc0e73adf82,25,51),(0x9ee66cf2d5d006aa,26,46),(0x87a797e86f2b6b9a,26,51),(0x5457a2406da7e7d8,26,56),(0x23fa8892b4e80a600,28,36),(0x32b36171f07dd1b6,28,55),(0x250bd651a04de982c,29,34),(0xe3023e137385fa34,29,35),(0x58cb052d8034f072,29,46),(0x1d9e76e957abc4e4a,29,51),(0x8f8819ef082f415c,30,46),(0x11ab33f24c0c9b920,32,34),(0x1e9d27593c8ed5424,32,36),(0x9c329fdd951aec9e,32,46),(0x2201bd35c8379874,32,55),(0xd7583548f33dc6b4,33,34),(0x34637a02bb5de5ec,33,47),(0x1f11bf71635bb96c,33,56),(0x17c3530a797ac1bc,34,38),(0x7c04d8ca7ff568e4,34,43),(0xd2ced8372d6a375c,34,51),(0xbf0a318850d9e5ae4,34,57),(0x2da450a07d51d8cc,35,39),(0x237df4bad7cdb69c2,35,48),(0x43593b9ab045dd0d2,35,49),(0x1f38a785f96d0af50,35,50),(0x26d3319c798c3e3dc,35,56),(0x1c55471be998aa40,36,40),(0x5f85ff01013370c5a,36,56),(0x11d9a699d92baf5,40,40),(0x4e70101d28aa03c,40,43),(0xb93b3bffe7c57e3,40,47),(0x2028a6763262a4c5,40,51),(0x6e27b44a49ef58c5,43,43),(0x1228d670f5133e14,43,50),(0x351871e8ed6deb282,43,57),(0x41915932317246922,45,47),(0x3591e1b415c932735,45,55),(0x1cb49d3a45847b7dd,45,56),(0x169c22d2dfe4cc12a,46,49),(0x4cdfb98ab7e11284,46,54),(0x2b3b6c67cc5ee6b2b,47,57),(0x67862dd91bc25b31,48,48),(0xfbfc2ab3cc4e4d75,48,50),(0x9da0b6001bb0ade1,49,49),(0x42c4eac04bbdfb4e4,50,50),(0x1036f19d5bba65185,50,51),(0x2ed759a5278070d6c,51,56),(0x155c5ad3bb5e47469,52,52),(0x4315a6f49b0e66b,52,55),(0xe94e71f66afe1676,55,56),(0x1c7c7b53057b63f8c,56,56),(0x7a144675dcc04609,57,57)]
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
theorem conclusion : AffineWireTree.Solves t14705 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14705

namespace W113Vega13.C00.N14706
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14706
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14706.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x539c9a0d39d12c,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x5ca9774f8ea3c8,0x1001010100120,[.raw 2 0x1f777df 10 0x1360201390204020306]⟩,⟨2,0x1447ee9a13e080,0x110102001110,[.raw 2 0x35dff57 8 0x131020133020704]⟩,⟨2,0x4ee73ff52e3464,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x27c8fe5e5f3298,0x110101010021,[.raw 2 0x35dddfd 10 0x1390204040136020304]⟩,⟨2,0x13839f81a2b330,0x110101011021,[.raw 2 0x35ddd7d 10 0x1390204020306013602]⟩,⟨2,0xd034c8b42362c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x252535eb123b28,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x2b5710295c5df4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14706.length) := [(0x103a5199524ee30,3,13),(0x107d99034dde608,3,16),(0x4fc14087b9ce58,3,25),(0x6889d3c8f8e358,3,26),(0x5321a65faee1a18,3,45),(0x36b74e1e2f5a7c4,3,56),(0x20faa8705dea24,4,48),(0xb2c30a65dfefb8,7,22),(0x7a608f1234e55b4,7,53),(0x136f0e40687dbc0,7,56),(0xaa00a6550a900,13,46),(0x1ae62eb3e44e648,14,35),(0x3c4b9755ad73d8,14,36),(0xec1e9ed382a3e8,14,46),(0x2c8d785c428c5c,14,55),(0x3083d8b90238c0,17,35),(0x2fcfc09f66e2d4,20,46),(0x151c33beef25798,22,35),(0x32330e7f129628,22,50),(0x35cd457cec34c4,22,54),(0xbf7232c338a5c2,22,55),(0xf73a5cc3cdb20,23,35),(0x4514d828c76780,23,46),(0x19c07d80cfe350,24,32),(0x12e94e7985840,24,34),(0x12411d514051638,24,35),(0x91d66c470faf0,24,40),(0x1a95c25ccb0ef5c,24,46),(0x1339c99781a718c,24,50),(0xb8ce06a4774b7e,24,55),(0x19125c464b8868,25,48),(0x4f5717e0d9f2d0,25,50),(0x6ec507c8ae5520,25,51),(0x980ee7bbdcbb7c,25,56),(0x900abcc683dd8,26,35),(0xa0b4274bd62bb8,26,45),(0x6940644343e7d8,26,46),(0xa9d961d2bfa9c,26,50),(0xb4e152452c8c,28,50),(0x835d9a6c1b690c,29,46),(0x82a8b919d63c80,29,50),(0x12bb11f98787ba8,31,35),(0x97342e97050640,31,46),(0xafa8a7aeae6f8,32,32),(0x9fe55836ef0f38,32,34),(0xffbe9be7a93db8,32,36),(0x1314d768c63678,32,55),(0xce8f7a120837bc,32,57),(0x5ac268f4ae5ef0,33,46),(0x6ed4a31fe8c15e,33,55),(0x3c900f05ff4674,33,57),(0x244a41e580328,34,40),(0xf644cdbdcafdd4,34,48),(0x2fe277b656c628c,34,51),(0x1c73b1c7616ee4,35,38),(0xc4e3813ceed44,35,39),(0x254f89e9a8667fc,36,51),(0x11f2c70f60f9638,36,56),(0x7c7cdce65aa3e,40,46),(0x7bd32f0e54ac6,40,50),(0xcbd2c014240b6,41,50),(0xb301ca7f7d101e,43,43),(0x451b0dcc223857,43,55),(0x7124dd8a082ef8,44,48),(0x1e1603ff079e91a,45,45),(0xa3fb2194f4b014,45,54),(0x583c82c8946a8f,45,55),(0xa514a0eb31b898,45,56),(0x35110886f61bfaa,45,57),(0x1d3cbf7654e914,46,47),(0xf5a98836974830,47,50),(0xff91e4aaaa97a6,48,48),(0x8b09699d534f4e,48,57),(0x151ed973f48aa0,51,55),(0x9ba0072c430e8a,52,55),(0x250ef0c233f0c2,52,57),(0x1d83b59ff7ab070,53,54),(0x5e4f4478771c9d,53,55),(0xdb7a5ec623cf91,55,56),(0xb20a2b8d201474,56,56),(0xf2c26ab2f7d3de,56,57),(0x7cce83b75d23ee,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t14706 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14706

namespace W113Vega13.C00.N14710
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14710
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14710.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x65285321d28deab2,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x43718f38be65df9a8,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x164f185600b0216ae,0x110201010001,[.raw 2 0x35fddfd 10 0x1380201350203020106]⟩,⟨2,0x8a4e555baa624344,0x110102001110,[.raw 2 0x35dff57 8 0x131020133020704]⟩,⟨2,0xe0f1db8daed6133a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x29d8e4b124bc6ac6,0x1001210101110,[.raw 2 0x1f77757 10 0x1350203020106013802]⟩,⟨2,0x7a21b8badef6951c,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0xcac2524e6490f3e8,0x10110201100,[.raw 2 0x3dd7f5f 29 0x137026939019b30192d0127642314213e1a0a1632130a12140d029817]⟩,⟨2,0x2589f51a9fad9d24,0x1001210100110,[.raw 2 0x1f777d7 8 0x135020104013602]⟩,⟨2,0x8ae6cf300724ec76,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013102]⟩,⟨2,0x1a5f1d1638ba2e32,0x1101001210011,[.raw 2 0x177ddf5 29 0x6939019b30192d0127642314213e1a0a1632130a12140d029817013702]⟩,⟨2,0x1045f682ee00c5770,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14710.length) := [(0x1414cc865a44b8e10,3,13),(0x5670f5594a7d6a0a8,3,15),(0x6d04ccf217be7d08,3,38),(0x28ce2af3fd3bd856,3,41),(0x4387ffd24e0942460,11,14),(0x355b26ae8e8a4224c,11,24),(0x107b722de3745cdf4,11,26),(0x2ad136156aa076af0,11,33),(0x17dee551e58bca1e0,13,22),(0x101da0623185ba57c,13,48),(0x12051d451d403be12,13,50),(0x7af9067dc27951d4,13,57),(0x88516ca8a8fcd3c4,14,14),(0x117d8b0ea80ed98d0,14,15),(0x1959e0fe5afaa6d68,14,24),(0x12ceccb311e18e04,14,34),(0x2181cef283611f074,14,45),(0x76c2e37aeb51765a,14,56),(0x83db916f1ba2e6fa,15,55),(0x35993eb860e99ac8,17,46),(0x48bb9d4a781076f6,17,52),(0x4e967249900f1c3a0,18,35),(0x169d3277f1e187812,18,46),(0x3a41f676ee91ecacc,18,56),(0x56957d5419b11fbc0,19,35),(0x8b2ac1711c406960,19,46),(0x2a05eb26cb4a21c44,20,55),(0x44b05cc71ed6f38,21,22),(0xc55d1e79ff8b8c0,22,22),(0xc55d1e79ff8b8c0,22,25),(0xbe04f12d71e337e,22,40),(0xc2c9cff8ad2a74,22,41),(0x5a49762ceee3830e,22,43),(0x1556ce91b4232a744,22,55),(0x22eb4c6e38ff4f820,23,46),(0x40168680aad62e2f0,24,24),(0x4186bc9b2b9dbbe84,24,46),(0xfaeeb393292c47da2,24,48),(0x49a270fdf7615cc8e,24,50),(0x8f37c4f4037acbde2,24,55),(0x2b2905852ab97df1a,25,50),(0x2f43da63757584756,26,46),(0x567a522bbe56db890,26,48),(0xa4178b41d82ed702,26,50),(0x420ddb03ebf361054,26,57),(0x1a6bb96397f9f9540,27,48),(0x166c73c2f8b955b2,29,39),(0x1289cdc18052ff4c6,29,49),(0x23c44c26700af265a,29,53),(0x3970b036eca96ad8e,29,57),(0x26de0bc752dce2098,31,35),(0x83db916f1ba2e6fa,31,48),(0x45d698dc71fe9f040,32,34),(0x11770548952ab58fc,32,46),(0x350a9d2592977bbc,32,49),(0x7ec5cf329f2f177e,32,57),(0x1b0562c7075e28550,33,34),(0x25781fdf353eb605c,33,35),(0x8e2feb381f04ebaa,33,48),(0x2097e8967c9b502f4,33,49),(0x110d7fe65ab916790,33,57),(0x7a136804d5cba3a2,35,42),(0x2b0ba8315cf49374,38,55),(0x51805f87170898c1,39,46),(0x51738c2f368d9b7a,39,48),(0xa3bb4dbdab868c9,39,50),(0x39f10006b24505bd,39,52),(0x250df030730c6d56,40,50),(0x2a08ba9699d22234,40,55),(0x961dea50dd10b1bc,41,48),(0x14f86029c17f5ce22,45,56),(0x5a27337835f19bfc9,53,55),(0x11fb50a707929efae,54,54),(0xa5c0a271d4000f9fc,56,56)]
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
theorem conclusion : AffineWireTree.Solves t14710 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14710

namespace W113Vega13.C00.N14711
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14711.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x10e4b99c4a42a899fba,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201330207020306]⟩,⟨2,0x2e2cecb960b9a403eca,0x110101000210,[.raw 2 0x35ddff7 8 0x134020139020004]⟩,⟨2,0x7db14b4d1308ac4312,0x110101020001,[.raw 2 0x35ddffd 8 0x138020139020104]⟩,⟨2,0x6f63aea6c91711c37e,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x33c143ef234f266ddca,0x120101010001,[.raw 2 0x37dddfd 12 0x1380201390131012b022208]⟩,⟨2,0xf52a02d46ff42baa66,0x110102001110,[.raw 2 0x35dff57 8 0x131020133020704]⟩,⟨2,0x1081fdee6064f185506,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404013202]⟩,⟨2,0x10cc28e8c8ebb9e0584,0x1001010111200,[.raw 2 0x1f7757f 8 0x139020134020004]⟩,⟨2,0x4ee5d8542d86b441e2,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013902]⟩,⟨2,0x403a1c8635e9fead38,0x1001010111201,[.raw 2 0x1f7757d 8 0x139020004013402]⟩,⟨2,0x87cf1c697b31e36f2e,0x1000102111100,[.raw 2 0x1fdf55f 12 0x13901330131022408013202]⟩,⟨2,0x16caa38a5bd6f456238,0x1001010121110,[.raw 2 0x1f77757 8 0x139020104013802]⟩,⟨2,0x1be96024ec0d14705c4,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013102]⟩,⟨2,0x3b9acfd487507d486c,0x1000102110100,[.raw 2 0x1fdf5df 14 0x139013401330224080132020304]⟩,⟨2,0x6c2dd35003718e2f9e,0x111021000011,[.raw 2 0x357dff5 8 0x132020139022404]⟩,⟨2,0xeed73e46e80bc737d2,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1390134012f06012d02]⟩,⟨2,0xcaff8497fb17e3c746,0x112011000011,[.raw 2 0x35f5ff5 10 0x1320201390134012f06]⟩,⟨2,0x18bd1c8e5521b81ff4c,0x10110201100,[.raw 2 0x3dd7f5f 10 0x137020133020b020106]⟩,⟨2,0x7090e6f5de6e9258b4,0x110110201110,[.raw 2 0x35d7f57 10 0x1310222020706013302]⟩,⟨2,0x1ea8d458d04ffcbeee,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1330201310222020706]⟩,⟨2,0x58440c56e2267deafe,0x1021010101110,[.raw 2 0x1f77757 12 0x1390131012b022208013802]⟩,⟨2,0x14a8505f034ca3762,0x10110201110,[.raw 2 0x3dd7f57 10 0x1370201040133020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14711.length) := [(0x3299cc2b383d0495aa,3,41),(0x3a7f0fa104bce322998,11,14),(0x394d2687127506bfcb8,11,26),(0x66d671b3bd337736fe0,11,33),(0x1f62bdf7273a6ac3494,12,26),(0xb227e6da67aa809994,14,22),(0x27003b7028803cabdc,14,26),(0x3813ebd04238d2f4a4c,14,34),(0x247b7919ac928b88b92,14,45),(0xb4b939556b6235363e4,15,47),(0x345291d772b804af38,16,16),(0x210aab08f57c061104c,16,22),(0x16492b62f7c2069da9c,16,26),(0xeecb96d7c067989c740,16,45),(0x1317f5cdc77b56fd764,16,46),(0x8f7492295877fd3a042,16,57),(0x2e4ba79b2710c749870,17,52),(0x18f292015d3d9729bf0,18,46),(0x3547ac3445955027d70,19,48),(0x47d00c269b8429b64b6,20,53),(0x255fa3b1395132fee78,22,31),(0x2eefcf96c311e95bf2,22,43),(0xa7c6f12e116d904ab8,22,45),(0x1fdb1659cc60c0eddd4,23,34),(0xca3501657a1a1eb374,23,48),(0x9132cf4d582b41b24c,24,29),(0x3e15e3af911800b76c,24,47),(0x2a47b8d41aa45ee4112,24,48),(0x7c6c614851abc688bc,24,53),(0xcb65f245497c665dd0,25,43),(0x7f15103a6d7a2f6540,25,50),(0xec01a549bd7eddb770,26,26),(0x663a0836dc31bf3a708,26,47),(0x6e0ec057211c01326e0,26,48),(0x24a491d012f45ddf9dc,27,48),(0x1f3b5d9634415fd66a,29,48),(0x397a1944a31571eb24,29,53),(0x3e720f357d9d6f6eefe,29,55),(0x22725310efaf652a6c8,31,35),(0x1deb7c201ccc0522aea,31,46),(0x203ea5ba96791b6d828,31,48),(0x756b9e667167908e450,32,36),(0x38dc3cb75747810d182,32,46),(0x91c4f48a8a840fb236,32,47),(0x3e5f3ba22114a2571e,32,52),(0xa4058c6f0973ac8588,33,46),(0xac80241ac1e5506032,33,47),(0x55fb7e60c82a6d68c,33,56),(0xe58d419f98b6741884,34,38),(0xb292f14f1e4bc0b3c8,36,38),(0x7799f87bca32403549,38,47),(0x64cd2aedf5f48dc33,38,50),(0x2d28a1098cfa8ad0fd,39,46),(0x98f5404ca167c88e60,39,48),(0x3d5441e04c1f60d87d,39,50),(0x86f48bcbe765098c07,39,55),(0x1eae5c5b3eadaf9b17,40,43),(0x276fea4eb0881669dc,40,46),(0x88ca71ca3f7e01be52,40,50),(0x5b2f96472aaa2cf9e4,40,55),(0xfc9836875b958b3781,41,48),(0x637ec772bbb27f20b0c,43,43),(0x2a8a08a11d9b23a1c9a,46,46),(0x31689ea4a0588d8997d,47,51),(0x4f5a037203689cbe416,49,49),(0xf4aa7a8857cfc817be6,49,52),(0x29f49074b8d67c9f8d3,50,50),(0x6594aebacf6211b7155,53,55),(0x8d2237a79b050c9e7ba,54,56),(0x4636ae7ad3ac27900fe,55,55)]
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
theorem conclusion : AffineWireTree.Solves t14711 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14711

namespace W113Vega13.C00.N14713
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14713
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14713.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4b755643ac502ae250,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x1811a86325c0ac905c,0x110101000021,[.raw 2 0x35ddffd 8 0x139020138020404]⟩,⟨2,0x17121cb9ce623e5c80,0x110101010021,[.raw 2 0x35dddfd 8 0x139020404013802]⟩,⟨2,0x3cc84de4c329dd896,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x3217a0240f1970b30,0x100102111100,[.raw 2 0x37df55f 10 0x1380136012c06012b02]⟩,⟨2,0x39b3b336ea1359144,0x110101210001,[.raw 2 0x35dddfd 31 0xf390f3719361e330f2d0f2c0129282202210220021d021c040f3c1b013802]⟩,⟨2,0x64d3da63b28ba0f0,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380136012c06]⟩,⟨2,0xbe60f1db53e45a12a,0x1001010111120,[.raw 2 0x1f7755f 8 0x138020404013902]⟩,⟨2,0x1c9682104d6e115f02,0x10110201100,[.raw 2 0x3dd7f5f 29 0x137026939019b30192d0127642314213e1a0a1632130a12140d029817]⟩,⟨2,0x78bb31112e3fb076e,0x1001010102110,[.raw 2 0x1f777d7 6 0x13802013602]⟩,⟨2,0xe756b36c2825bbcc8,0x1001012100110,[.raw 2 0x1f777d7 30 0x5a380a370535553446331430412d0a2b0227061f1e191c18019b19013602]⟩,⟨2,0x69e1913e1ddb76b42,0x110101210000,[.raw 2 0x35dddff 14 0x139013701300204080138020004]⟩,⟨2,0xe5eaa6b7d8e24c974,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013102]⟩,⟨2,0x11c8f36bd31120daa,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x149a9bb55a619fc55c,0x1001102111000,[.raw 2 0x1f5f57f 27 0xa390f3805370a360a3305310530052e021d021906180f17012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14713.length) := [(0x14df2d645b9feef540,11,33),(0xc5c7e35c44a745718,13,14),(0xbbe845c96cfe9b9c8,13,18),(0x12763e9970b114bd4c,13,24),(0x108daba441eb9c724,13,39),(0x758dbfd3bd0c5c06,13,40),(0x320e488a24d7b2b9a2,13,50),(0x138875133ebc3a3440,14,15),(0x117223bc68c5d58220,14,25),(0x4702b8f4883373c,14,41),(0x86c8d15b5ce9a2d9c,14,53),(0x42ca2adabecc96440,15,24),(0x537cb5916e7fbbd50,15,48),(0xa6f96b22dcff77aa0,15,54),(0x13638cbc3aa665494c,16,22),(0x537cb5916e7fbbd50,16,49),(0x537cb5916e7fbbd50,16,56),(0x13dda5710fea132b88,17,46),(0x527fd5ed8e6e89d770,18,35),(0x13a54b136e54a0d7d0,18,46),(0x636a91b67c60a25ce,19,46),(0x4b5ac62b5d07f413d8,19,48),(0x11fb6b3cc4590bf8a6,20,46),(0x106464431c35795d66,20,55),(0x24059a7c0adca32ec,22,22),(0x1bd57ba798194048c,22,25),(0x1760e5a142bbc62c6,22,40),(0x26e7b92b4bf40f6e90,22,43),(0x6a8c6945c42607bee,22,55),(0x837e85c5a0e6e87ae,22,56),(0x537cb5916e7fbbd50,23,46),(0x2f4962791f942d160,24,38),(0x413f08af3ca8030120,24,46),(0xbb074a8c6c49ab3a84,24,48),(0x908f49b9bd7bad8ed0,24,55),(0x2165156d5f664b220,25,29),(0x688a9a8437a7b95848,26,35),(0x44e8a0c019a6467ac8,26,45),(0x99e19b40b3ce1d6b2a,26,48),(0x236f07a3570fc10e8c,26,56),(0x2147d4955ae678c97c,27,45),(0x1035f0b5f9f931312c,27,48),(0xd47b6373385757d1c,28,46),(0x5c834fa2061f243a,29,38),(0x806a8112f001e7700,29,50),(0x111f59f61145ce4aec,29,52),(0x1e23fa099e4bb8f892,29,53),(0x1dc0b38c6188c655ea,29,55),(0x544cbc635cbe55f6a0,29,57),(0x2fe2723e1d2518c914,31,35),(0x28624745e49732009e,31,48),(0x20a624df6617d53e8,33,33),(0x28c1927c15cdb83de2,33,45),(0x2623e03a5981f14714,33,46),(0x2262dfce5a2d3a7842,33,48),(0xcef4c1af688538b9e,33,49),(0x5faf139988b2e5ddd6,33,54),(0x813eb7e540b2e4b92,38,48),(0xca11c8b822dd697d7,38,55),(0x3f2a1b7f57c2a5271,39,48),(0x2b962525f73d49b88,39,52),(0x5233e65b3d5b8814d,40,48),(0x4d863a5266967bac2,40,55),(0x778423493c04c5d2a,41,48),(0xeee175cf9aa0ca4d,41,52),(0x8da9b5faaf6aad44c,41,54),(0x53cf5bb34a8d04579,42,45),(0x391cbbac6623c9ec2,42,48),(0x37764bbd5a9f5d894,42,52),(0x5c6db7d4dd1691c04,42,55),(0xd22a35f0b4d598f46,50,50),(0x22f18b4eac47f3fef8,52,52),(0xa438440e1e13d92e1,56,56)]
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
theorem conclusion : AffineWireTree.Solves t14713 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14713

namespace W113Vega13.C00.N14714
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14714
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14714.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x1f2e5494340ab59d38,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013802]⟩,⟨2,0x175c228fd816571bb6,0x120101011001,[.raw 2 0x37ddd7d 12 0x1360201390134012b022208]⟩,⟨2,0x37d2bb8197770d580c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404013202]⟩,⟨2,0x6451148b2055718ac0,0x110101000210,[.raw 2 0x35ddff7 8 0x134020139020004]⟩,⟨2,0x21418ccee6a8db43f6,0x110102000110,[.raw 2 0x35dffd7 12 0x13402013801360133020708]⟩,⟨2,0x13c9e6ede05db468c2,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x229e7b7d9df9a17470,0x1001010111200,[.raw 2 0x1f7757f 8 0x139020134020004]⟩,⟨2,0x572aa9e3c2da32254,0x1001010111201,[.raw 2 0x1f7757d 8 0x139020004013402]⟩,⟨2,0xf1df11f0344a63e4,0x1001012111001,[.raw 2 0x1f7757d 12 0x13801360133020708013402]⟩,⟨2,0xfe737e6dcd7cf53f4,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,0x221d95dad209f73786,0x112101000011,[.raw 2 0x35ddff5 10 0x1340132012f06013902]⟩,⟨2,0x13353a9e4c4c70a33c,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1390134012f06013202]⟩,⟨2,0xf68245183b7825f72,0x110102001110,[.raw 2 0x35dff57 8 0x131020133020704]⟩,⟨2,0x1e6fffd0beba2fc8d6,0x1001010102110,[.raw 2 0x1f777d7 6 0x13802013602]⟩,⟨2,0x1057c8a069562f1c78,0x1001012100110,[.raw 2 0x1f777d7 30 0x5a380a370535553446331430412d0a2b0227061f1e191c18019b19013602]⟩,⟨2,0x17fd8cd15bc2ae9286,0x1021010100110,[.raw 2 0x1f777d7 12 0x1390134012b022208013602]⟩,⟨2,0xc3e5558cf4375b6ce,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1390134012f06012d02]⟩,⟨2,0x325db8782712aa873e,0x10110201100,[.raw 2 0x3dd7f5f 10 0x137020133020b020106]⟩,⟨2,0xca07cbdbc8f507c7c,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013102]⟩,⟨2,0xa29fd3af74e73df98,0x100102111100,[.raw 2 0x37df55f 10 0x1380136012c06012b02]⟩,⟨2,0x985f3dcc268dfc220,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1330201040137020b04]⟩,⟨2,0xc28d640bc1edbe,0x112011000011,[.raw 2 0x35f5ff5 10 0x1320201390134012f06]⟩,⟨2,0x17b6b86a5d09e3c8a4,0x111021000011,[.raw 2 0x357dff5 8 0x132020139022404]⟩,⟨2,0x1743c87462b7446c52,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14714.length) := [(0x3f66c6b415ac1a5f58,11,26),(0x53786918287ed23a4,12,14),(0x64b7e5a0c62ebd28a,13,48),(0x10dc80b7307421ee4a4,13,56),(0x24e145c88afc6b4620,14,14),(0x2215b37da721d407160,14,34),(0xcdc52da0d1e9797648,14,36),(0xdd5c68fd09bbf3a600,14,45),(0x43c959841405e9274,14,47),(0x1449f08f1be152eebd8,15,47),(0x9ff3fc1cfeb2b78e0,16,22),(0x9ec209c215cc2b76a4,16,35),(0xaa8eef3643b273f398,16,45),(0x34bc1c8486e5156b2c,16,51),(0x92924b8bf982bd1cb2,16,57),(0xe0a3655016c50788b4,17,34),(0xc27429d6e5e70e9e30,20,56),(0x35d0f9e12d18669e88,22,34),(0xbb44f73adc55da9558,22,36),(0x6aab7167b347404c20,24,47),(0x2927fba9d0715654fe,24,48),(0x1039c488e6470194a,24,56),(0x42ad664f1865bf91e,25,46),(0x110b0d4fcfc2e0619d6,25,48),(0x2c90fe4bfe185d734,26,26),(0x1582f19d7e05941decc,26,34),(0x4583f1d23a3aad535c,26,46),(0x2051293652843a08ca,26,47),(0x27e48a38f5ab6f5886,26,48),(0x5b946211cd9d45c2f6,26,56),(0x8466ab5bac99c4637c,27,48),(0x766ae3ac12df5ea1c4,29,48),(0xbf2652fdd98dfd0064,29,51),(0x3e4961de68eb1d8e10,29,53),(0xc3c562501a695bc5e2,29,55),(0x71d5b6d073dfad47d4,29,56),(0x62f264f9e58c5e90f4,31,34),(0x2cfc919d1cb540e8fc,31,46),(0x15ff82fd915c95e006,31,48),(0x6da65155a774572afc,31,52),(0x1aa3bd51f16b536e230,32,36),(0x9888b2071c3626fb2e,33,46),(0x698586d8a795e9a1c,33,47),(0x29647716dd4337d638,34,38),(0x179211e420f210d29c,36,38),(0x1694b48b11598686b6,38,46),(0x225d408d80845f9851,39,48),(0xb5c5d4f66a35437ab,39,52),(0xcb0580baf91c45dff,39,55),(0x41656415b7f0639b1,40,43),(0x12e5198999bdcf743d,40,50),(0xb9218c955e16bdf3,40,51),(0x3f2daae77be1ff1d1,40,54),(0x2282d89f08a18016b,40,55),(0x1326224d30fb9b1e7e,41,54),(0xfae0af92cf5ba2867e,43,43),(0x4fd7f94616442f4051,43,50),(0x1cecfd838721d0c25c,43,55),(0x955fdc734255a838ce,44,47),(0x5ac51247ee705f1d50,47,51),(0x1b69882efde4abaa8fb,49,52),(0x39ebf8d86250c4803e,50,55),(0x92ed2c2b81cb13479e,51,53),(0xc7f456c6ab5a715441,53,53),(0x151bbaecc5a0eb685a4,53,55),(0x15dc5d4c791ebe051ad,55,55),(0x162e64fad4e33c86518,56,57)]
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
theorem conclusion : AffineWireTree.Solves t14714 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14714

namespace W113Vega13.C00.N14717
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14717
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14717.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2a800b1ed7e858f8a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404013202]⟩,⟨2,0x208359c7ce6677742,0x110101000210,[.raw 2 0x35ddff7 8 0x134020139020004]⟩,⟨2,0x1527cd0931d1d1cca,0x110102000110,[.raw 2 0x35dffd7 12 0x13402013801360133020708]⟩,⟨2,0x2aa9303915bdd6a26,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x9e606892c8fae3f4,0x110101000211,[.raw 2 0x35ddff5 8 0x134020004013902]⟩,⟨2,0x12668b9485f047b76,0x111021000011,[.raw 2 0x357dff5 8 0x132020139022404]⟩,⟨2,0x65576c0b601654d8,0x1001010111200,[.raw 2 0x1f7757f 8 0x139020134020004]⟩,⟨2,0x705ea0842193288a,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1390134012f06013202]⟩,⟨2,0x4e84543674d4f3c,0x110102011001,[.raw 2 0x35dfd7d 10 0x136020138012c012b06]⟩,⟨2,0x1ba5fda9d5d6dafac,0x112011000011,[.raw 2 0x35f5ff5 10 0x1320201390134012f06]⟩,⟨2,0x1b8f110403f8e2a1e,0x1001010102110,[.raw 2 0x1f777d7 6 0x13802013602]⟩,⟨2,0x24de2845277e8d486,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013802]⟩,⟨2,0x7c6b3a17e1c96c10,0x1001010111201,[.raw 2 0x1f7757d 8 0x139020004013402]⟩,⟨2,0x19c4045283f73cd44,0x1001012111001,[.raw 2 0x1f7757d 12 0x13801360133020708013402]⟩,⟨2,0x15f0edd423d20c098,0x1001012100110,[.raw 2 0x1f777d7 10 0x138012c012b06013602]⟩,⟨2,0xcde76a5b97841670,0x100102111100,[.raw 2 0x37df55f 10 0x1380136012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14717.length) := [(0x1e9211271f390434e,13,46),(0x52a3cf5db5bac838c,13,56),(0x1313e67de1d987c864,14,34),(0xb399ffcfaa00d98d8,14,36),(0xaf1087635457bc9e8,14,45),(0x23dae60e13d011626,14,46),(0x278d9ff8e7b864abc,14,55),(0x286d9c14a4de7f99e,15,47),(0xa0cc23cd363dbf44,16,22),(0x792c87f1909afa9ac,16,35),(0xf7da4d30cfdba950,16,46),(0x5e6ec721b52aa8f26,16,57),(0x7e3e7a607e10c2d8c,17,34),(0x3afed0dfb1837fa0c,18,46),(0x2ff9bff4a8cf05716,20,48),(0x423cfdc2a7538b45e,20,56),(0x481917453cd3ffac8,21,34),(0xf74877e9db59bd624,22,36),(0x6877243b828652cd6,22,45),(0x23a379afd9af59a0a,22,48),(0x16dadb80d8ee85466,22,53),(0x512508fc44355ee8,22,55),(0x12e2699c0e47a5cf1c,24,36),(0xb597d411b980d4d6,24,47),(0x4486a008c9ec34ec,24,52),(0x1c9d8bcdea9966ff2,24,53),(0x35667854759af4d9e,25,46),(0x4a0be33accf8bb600,25,48),(0x1a1af4cd7cb1385e44,26,34),(0x847e0829d36c97346,26,46),(0x23b6939510e61a1e,28,48),(0x3877b7de094ae55d0,29,36),(0x81e98d68064ea0d9c,29,51),(0x2efaa3630a98e3972,29,53),(0x87a7964ea32b40bc2,29,56),(0xb4a836422726d7f00,31,34),(0x841895dfb5227870,31,46),(0x4feb3410ca75886c,31,52),(0x242721a47eef0db54,32,34),(0x19a2cc81a63d957458,32,36),(0x6158eb5ff72735ce0,32,48),(0x43fc638286bd953c,32,50),(0x251092d7706828c8,33,36),(0x3b832fd52932a5860,33,46),(0xfeb97cba7fe2a9b8,34,38),(0x9fc9f35f4bf9f058,34,40),(0x414a59c16b8db278,35,39),(0x429a67a257011b26,35,40),(0x196481fae2c3745bee,35,50),(0x749abb284d0fe4ec2,36,54),(0x8421891dd69a9e1ca,36,57),(0x4cd00095e3f71de8,38,50),(0x141d1710a08e5dd8,39,43),(0x58dce10eb102fd98,39,46),(0x41909de41fa0d425,39,48),(0x908ceb8dd3e9fe52,39,50),(0xab803d056f41b94a,40,43),(0x2f9f8f6886294d26,40,50),(0x376a32f597bd75d0,40,51),(0x83f2d5dcc0ab06fa,40,53),(0x1aaeb39a90bcf216f,40,54),(0x5a1f5d168c08ff97a,43,43),(0x8d8eeec74ab3231a6,43,56),(0x536193ad399105e31,44,47),(0xc92b794867d335259,45,47),(0xbbe5b4fbe37e280a0,45,55),(0xa908f69a0eb05e40,46,46),(0x62c4f54df3d76fc5d,47,51),(0x202c2feda24eb73568,47,57),(0x187fdda26e8407f5d4,49,52),(0x154afa5c4a38465bc,50,50),(0x19cb28ab798ad6a62,52,56),(0xb632100b36bc13de3,53,53),(0x83977c6c24db44e9a,55,55),(0x2ed14875482034e466,56,57)]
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
theorem conclusion : AffineWireTree.Solves t14717 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14717

namespace W113Vega13.C00.N14719
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14719
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14719.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x42aec0ce2d0cb8c4,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x2069239396fd55f8,0x110101010021,[.raw 2 0x35dddfd 8 0x139020404013802]⟩,⟨2,0x67a4b8b41095b08,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x1e5078e952aded0,0x1001010101120,[.raw 2 0x1f7775f 8 0x138020139020404]⟩,⟨2,0x4dad6af97496234,0x1001010111120,[.raw 2 0x1f7755f 8 0x138020404013902]⟩,⟨2,0x223c713d8bc6668,0x1001010102110,[.raw 2 0x1f777d7 6 0x13802013602]⟩,⟨2,0xeda12bba22df09c,0x1001012111001,[.raw 2 0x1f7757d 12 0x13801360133020708013402]⟩,⟨2,0xc5e8815ba62db4,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013802]⟩,⟨2,0x886b5baa9eee514,0x121011000011,[.raw 2 0x3775ff5 6 0x13202013a02]⟩,⟨2,0xf58f8e47d815f84,0x1020100111100,[.raw 2 0x1fdf55f 6 0x13a02013202]⟩,⟨2,0x75d537f353e88f4,0x1001012100110,[.raw 2 0x1f777d7 10 0x138012c012b06013602]⟩,⟨2,0x7b2dc4e293fdde8,0x100102111100,[.raw 2 0x37df55f 10 0x1380136012c06012b02]⟩,⟨2,0x88e7cd1ffd3428c,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380136012c06]⟩,⟨2,0x1388acdcf0f6c3c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14719.length) := [(0x449d932bc222e44,10,53),(0x430f19d9ddea844,13,48),(0x263898ef15131630,13,51),(0x495121ff0f7da5da,13,57),(0x2bf83c28758c0034,14,45),(0x1254310a673553a0,14,53),(0x3a670853791e238e,14,57),(0x10c2ea6eec532e4c,15,54),(0x8467e3d06d647b8,16,35),(0x267e4d86ce3f5588,16,45),(0x2a5bd80d987e3a0c,16,46),(0xb2cbf5dc208ba008,18,35),(0x36aabd4dd0ee7cf0,18,45),(0x32982b51a9034ea4,18,46),(0x131b32563a5d9008,19,48),(0x19fafec46989c0d8,20,48),(0x57d940ee933e4218,22,35),(0x260a9cf48574f670,22,36),(0x6d8aef5a0a7b0d80,22,45),(0x3e416f268aa5270c,22,46),(0x203b89dda5f5f394,22,53),(0x539a1ad7f5e2a6dc,22,56),(0x15191aa602d88326,22,57),(0x79bd3245340a18,23,48),(0x2ca209c0d5e6ca8,24,29),(0x62ce3d704459f2a,24,38),(0x5a4b7b8e48136de,24,40),(0x67f35108eed34944,24,48),(0x3fec8a2ed902ce84,24,50),(0x37e04c751bfffd8a,24,52),(0x346d6405bc98d90c,24,53),(0x3a981ec3e3719c4,25,48),(0x14a074f5b69212d0,25,54),(0x4c7131de2a262c60,26,34),(0x928cda52e47fed48,26,35),(0x11346ae0c6597d2c,26,45),(0x62f3618996539828,26,46),(0x1a804b8f67db764e,26,48),(0x1cb830cad9f7b3a0,26,54),(0x1099c0b762f76d20,29,53),(0x8ce43ea110ae474e,29,57),(0xc358c66ba2854f8,31,52),(0xf06a0a99d5c3d28,32,32),(0x880a020c7a1334c,32,44),(0x53e8ce84afa56592,32,57),(0x3025196a5a01dc80,33,48),(0x42a84ca5752ad9a4,33,54),(0x4332a6726b85c24,35,39),(0xa9449922f4f0a84,35,42),(0xc9ccd96396078784,36,58),(0x1e1d688772f192b,38,46),(0x2563ec99f9bede9,38,48),(0xb0cf30e135cea5,39,46),(0x3c5b6dfeb86665e,39,50),(0x1483c84ab42085a,39,52),(0x2c9b45eeef41b4,39,56),(0x2e64037e7bafe58,40,46),(0x63ed78cd52b4ebc,40,50),(0x2a84f29d66689d4,40,58),(0x1a03a2a23dac324,41,48),(0x4c8c7abe5ab68de,41,54),(0xb066147977a7802,43,50),(0x5c89147ab4f9dfca,44,52),(0x1812ce2e61a8d6de,44,54),(0x4c2e87807ec4512,45,47),(0x4f60ddf089d59780,45,55),(0xb36fd99704dc030,46,46),(0xc533d031baf5e19,46,56),(0x3b9f60ef109f5cfa,48,58),(0x50690058346e445c,50,50),(0xa581dcc488bd9a6,51,58),(0x16536d874765386c,53,58),(0x4ccee002868dd702,55,55)]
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
theorem conclusion : AffineWireTree.Solves t14719 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14719

namespace W113Vega13.C00.N14720
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14720
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14720.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2d41d2b41681c8996,0x110101010021,[.raw 2 0x35dddfd 8 0x139020404013802]⟩,⟨2,0x397d866b5dc8f680a,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x2cbcd5be8cfd427e,0x1001010101120,[.raw 2 0x1f7775f 8 0x138020139020404]⟩,⟨2,0x2225f739bf175ab0,0x1001010102110,[.raw 2 0x1f777d7 6 0x13802013602]⟩,⟨2,0x22a013e7f81a21d4c,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380136012c06]⟩,⟨2,0xc2c5bf8fa2fbba06,0x1001010111120,[.raw 2 0x1f7755f 8 0x138020404013902]⟩,⟨2,0x120efbff889db5c56,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x85238e784ba402b8,0x110201000110,[.raw 2 0x35fdfd7 25 0x13402053a14390536052f052b01280a240a220a1a0c182315]⟩,⟨2,0x4525a01a2d2a9dfe,0x1001012100110,[.raw 2 0x1f777d7 29 0x53a32380a3528342333052e232d052b0127042010190c185019013602]⟩,⟨2,0x53c584d3f55e4694,0x110102011001,[.raw 2 0x35dfd7d 29 0x13602053a32380a3528342333052e232d052b0127042010190c185019]⟩,⟨2,0x213e0fc4de67b1b6,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b02220401380136012c06]⟩,⟨2,0x315e09a45645bc24,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013802]⟩,⟨2,0x8095294a178078c,0x1001012111001,[.raw 2 0x1f7757d 27 0x53a05380a360533052e052d052b1423021a041804171417013402]⟩,⟨2,0xaecc1662c8cf639c,0x1210100111100,[.raw 2 0x1ddf55f 10 0x12e0222020206013a02]⟩,⟨2,0x5b1bc3c0f20a16f6,0x1010102111100,[.raw 2 0x1ddf55f 23 0x5340533052e052b0a240420021a021802160a13013a02]⟩,⟨2,0x85238e784ba402b8,0x101012000011,[.raw 2 0x3777ff5 23 0x13a0205340533052e052b0a240420021a021802160a13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14720.length) := [(0x2d756166e19e57fe,10,39),(0x1a9f7e1173f6a2b8a,10,40),(0x3d619df31b5a18ec,10,41),(0x16c67ed13fe7201a8,13,46),(0x8b1a69cab346878ba,13,57),(0x59914a52ac479e630,13,58),(0x80fc5078d31be15c,14,15),(0x1b6e22b3bb2d5d820,14,16),(0x76f79da2b63712c68,14,36),(0xd8f33f6fd462a02a,14,45),(0xe7de0d8fc17e947c,14,46),(0x58bac35434edc4fb6,14,51),(0x7a9ef81cb0c02ac2,15,46),(0xa329ebafe9595f18,15,55),(0xa1a059b9d0c4cb1c,16,22),(0x1d0890ad8f5007d6c,17,35),(0x3d7285c74c1468f8,17,46),(0x1e1725b636649f7bc,17,52),(0xda8b651cb8a5db95c,18,35),(0x124a86edaf7114aea,18,45),(0x2dc941b0a0921beb0,18,46),(0xe7d7e2051ab12936,18,54),(0x3c15a1e8240bdb14,19,54),(0x17505ccd59b43ab16,20,46),(0xa329ebafe9595f18,21,48),(0x19410e05089ebfbc6,22,43),(0xa843a6395821349a0,22,45),(0x698007597729c1968,22,56),(0x153fe30866e237e54,22,58),(0x7a9ef81cb0c02ac2,23,46),(0x110f5049a1302b698,24,29),(0x7d91d98555f07a82,24,38),(0x4cd3201b2db46e02,24,40),(0x599b1538ab5efc8f4,24,48),(0xeb280e04db355f46,24,50),(0x13924e3ca3b52eec6,24,53),(0x199196e00f7ab300,25,29),(0xf6d63035af5cacb4,25,54),(0x95013f41786bdc5b4,26,35),(0x26c690d150cdb8d7c,26,45),(0x55482a913c689a56c,26,46),(0x7e6c89a362e455e88,26,48),(0x40712b076cef5a3e4,26,54),(0xc7a9a030eba554c8,27,58),(0x1e6e4d45944a361c,29,34),(0x72c6c048f6c424218,29,36),(0x284580983fe8677e2,29,44),(0x268fcf5cc1da66926,29,51),(0x3c680554552a0ef42,29,57),(0x56c4edace62372758,29,58),(0x1ebbddc48534e07b4,31,45),(0x280192d39750b5474,32,32),(0x14653d75fd2b2be30,32,34),(0x188f8362cb721876,32,52),(0xbf65426e540264fb0,32,57),(0x3ed0fb95321b55d00,33,34),(0x1465495590a746c6c,33,35),(0xc879081bce06cbf4,33,48),(0x38265946609e0e018,33,54),(0x25cca918da5dbc5e8,33,55),(0x181bde7d186007dc0,33,57),(0x589272db11149f5c,35,39),(0x6e28b03305e659a4,35,42),(0x37400a516bace0e3,38,46),(0xb1ea0457fec63ee5,38,58),(0x552497777aa208a7,39,52),(0x1029d12f56d9cad9,41,48),(0xbf91f4cb81b03e0,42,46),(0xdd6b3311abbcc3a,42,48),(0x16a9897e633b057c9,46,46),(0x3d445f4c5b6b955c1,50,58),(0x29741dadb5dfa6182,55,55)]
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
theorem conclusion : AffineWireTree.Solves t14720 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14720

namespace W113Vega13.C00.N14722
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14722
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14722.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3f5be,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201330207020306]⟩,⟨2,0x1d565,0x110102001110,[.raw 2 0x35dff57 8 0x131020133020704]⟩,⟨2,0x5e2ac,0x110201010001,[.raw 2 0x35fddfd 10 0x1380201350203020106]⟩,⟨2,8512,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013102]⟩,⟨2,87786,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1330201310222020706]⟩,⟨2,40058,0x1001012111001,[.raw 2 0x1f7757d 10 0x1330207020306013402]⟩,⟨2,23524,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013402]⟩,⟨2,74730,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14722.length) := [(30705,0,0),(61695,0,1),(61429,0,2),(61540,0,3),(61596,0,4),(61632,0,5),(61659,0,6),(62200,0,7),(61713,0,8),(61745,0,9),(61146,0,10),(61444,0,11),(61166,0,12),(0xcee03,0,46),(0x1d0ac,0,56),(30740,1,1),(61438,1,2),(61571,1,3),(61775,1,4),(61549,1,5),(61530,1,6),(61211,1,7),(61488,1,8),(61348,1,9),(61631,1,10),(61655,1,11),(61897,1,12),(31219,2,2),(61557,2,3),(60417,2,4),(61424,2,5),(61402,2,6),(61825,2,7),(61561,2,8),(62074,2,9),(62231,2,10),(61279,2,11),(60937,2,12),(0x11f7c1,2,34),(30779,3,3),(0x242db4,3,4),(61556,3,5),(61554,3,6),(0xe8d230,3,7),(61544,3,8),(61553,3,9),(61568,3,10),(61568,3,11),(61578,3,12),(0x4241a,3,24),(0xf710d0,3,34),(0x2af61,3,44),(0xadd999,3,46),(0x14615b,3,48),(0x1112c6,3,52),(0xe5297,3,56),(0x2598d7,3,57),(31641,4,4),(61770,4,5),(61794,4,6),(60386,4,7),(61288,4,8),(60771,4,9),(60852,4,10),(62128,4,11),(62752,4,12),(0x8b8d7,4,53),(0xa50b0,4,55),(30772,5,5),(61553,5,6),(61354,5,7),(61513,5,8),(61408,5,9),(61555,5,10),(61659,5,11),(61808,5,12),(30790,6,6),(61310,6,7),(61516,6,8),(61406,6,9),(61536,6,10),(61639,6,11),(61782,6,12),(31936,7,7),(62426,7,8),(61891,7,9),(61540,7,10),(60910,7,11),(60492,7,12),(0x2bac6d,7,53),(0x23a657,7,55),(30938,8,8),(61637,8,9),(61401,8,10),(61352,8,11),(61164,8,12),(30927,9,9),(62063,9,10),(61337,9,11),(61251,9,12),(30964,10,10),(61415,10,11),(61038,10,12),(30891,11,11),(61984,11,12),(0x1b130,11,22),(0xe7767,11,26),(0xf0968,11,43),(0x47997d,11,52),(0x220d0,11,57),(31125,12,12),(0x58382,12,36),(0x6add2,13,53),(0x103759,15,34),(0x5cafa,16,50),(0x19d72,16,52),(0x80d6b,22,50),(0x4ab1e,24,34),(0x9c2f1,24,35),(0xbba31,24,48),(0x16618e,24,49),(0xb43be,24,50),(23382,24,51),(0xd4f15,24,53),(0x1b3e5,24,55),(0x35c2f,25,48),(27087,25,53),(0x89a5c,26,36),(0x33ecf,26,55),(0x8ac6c,29,48),(0x386d2,31,57),(0x32c7fd,34,35),(0x19ac93,34,44),(0x15c4f6,34,45),(0x160af4,34,46),(0x3e6d2,34,48),(0x1448bc,34,51),(0x43050a,34,53),(0x2d26ec,35,46),(0x411e20,35,50),(0x39e921,35,55),(63221,36,40),(0x3bf079,36,46),(0x1121da,36,51),(0x59dba1,36,57),(88880,43,46),(0x33b5b,43,48),(0x95b99,43,50),(0x34239,43,53),(0x90690,45,46),(0x144322,45,52),(0x76990,45,55),(0x11a3ff,45,56),(0xc8132,45,57),(0x89250,46,50),(0x2946a2,46,53),(0x1b9c94,46,55),(30318,47,48),(0x12d4d4,47,57),(0x915f6,48,50),(0x1509d3,49,52),(0x1d2ddb,50,57),(0x7303f,52,53),(0x17f73f,53,56),(0x1622a4,53,57),(0x26b85b,54,57),(0x64917,55,56),(0x1cc604,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(455,![40,-23,-1,0,-9,-12,-12,-6,7,-19,26,-1,26]),(0x2300d,![1,2,4,0,2,-3,-3,0,0,0,-1,2,0]),(2645,![17,-2,-28,0,19,1,1,40,20,-14,-27,-3,-1]),(289,![6,-7,22,0,-40,-6,-6,39,12,16,13,-15,-29])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t14722 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14722

namespace W113Vega13.C00.N14724
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14724
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14724.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1e778aa4499efc044fd6,0x110101020001,[.raw 2 0x35ddffd 8 0x13802013a020104]⟩,⟨2,0x10c4a8e9246661d345050,0x120101010001,[.raw 2 0x37dddfd 12 0x13802013a0131012b022208]⟩,⟨2,0x32cb9dc314686f561ccc,0x110101000210,[.raw 2 0x35ddff7 10 0x13402013a012f012d06]⟩,⟨2,0x3eda71d4deb83afc68f2,0x110101000211,[.raw 2 0x35ddff5 10 0x134012f012d06013a02]⟩,⟨2,0x4e28e0be81253744ae4c,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201330207020306]⟩,⟨2,0x39c435da3b5e9ba114ee,0x110102001110,[.raw 2 0x35dff57 8 0x131020133020704]⟩,⟨2,0x735a8f63470abbd8c8cc,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013102]⟩,⟨2,0x31b1c59cd21d2886a4b0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13a0134012f06013202]⟩,⟨2,0x5773a9e51066122f364c,0x110201000110,[.raw 2 0x35fdfd7 8 0x13402012f020704]⟩,⟨2,0x3bcbfa847852f166036c,0x1001010111200,[.raw 2 0x1f7757f 10 0x13a020134012f012d06]⟩,⟨2,0x42f6ee37a9292d13444e,0x1001010111201,[.raw 2 0x1f7757d 10 0x13a012f012d06013402]⟩,⟨2,0x14465ff34dec2197e740,0x111021000011,[.raw 2 0x357dff5 10 0x13202013a0139013806]⟩,⟨2,0x4316acc2b690cd18586,0x1001012101110,[.raw 2 0x1f77757 14 0x13a01390133013201310a013802]⟩,⟨2,0x59ae9e7c0fc9f02a8ff6,0x1001010121110,[.raw 2 0x1f77757 8 0x13a020104013802]⟩,⟨2,0x14c4aef9ffdf5c629176,0x112101000011,[.raw 2 0x35ddff5 10 0x1340132012f06013a02]⟩,⟨2,0x78c2562474e50798b2,0x110121000011,[.raw 2 0x35ddff5 10 0x1390138013206013a02]⟩,⟨2,0x62edb0b1e65d1a801472,0x112011000011,[.raw 2 0x35f5ff5 10 0x13202013a0134012f06]⟩,⟨2,0x2d43bdf0c51b8611b190,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0139013806013202]⟩,⟨2,0xd3b5a22eb1ac80a7bcc,0x1001012100110,[.raw 2 0x1f777d7 14 0x13a01390134013301320a013602]⟩,⟨2,0x1866a93b9da560a16364,0x1021010100110,[.raw 2 0x1f777d7 12 0x13a0134012b022208013602]⟩,⟨2,0x10ff78f1468dd0e113ea,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13a0134012f06012d02]⟩,⟨2,0x3063346d24cb09e60e2,0x110110201110,[.raw 2 0x35d7f57 10 0x1310222020706013302]⟩,⟨2,0x176de93c6f7c665188a8,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1330201310222020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14724.length) := [(0x6f3ad493dde91144f11c,14,22),(0x1344eb46c1f436e63acc0,14,34),(0x437cb7d2f84673c8b570,14,45),(0x84c148144ec6be31ac6a,14,55),(0xa768a3ddad84bc6254,15,34),(0x14bf386bfdd94257a351e,15,47),(0x33b9f4db184818a4e206,15,54),(0x2162d0d10fb9704516cc,15,55),(0x4bf22bd2b9491f4f3368,16,22),(0x2a29916ce3ef7e95e35ba,16,45),(0xa57430aca828b654f38e,16,58),(0x287c56220393beb5a686,17,46),(0x17adab631e66d71689940,18,35),(0x1a0ea06cad46d807c68e6,18,46),(0x1ac618b1a918ac9d00ef4,18,58),(0x7addc289b8805375cbe2,20,48),(0x29e2a59be149bd411bb8,20,53),(0xd7a3b9965ebcb3283e5e,20,57),(0xda31b99cc433e530fe5e,21,50),(0xc1131f99761f7dd726c,21,55),(0x20dbc53f0b3a634e4704,22,22),(0x15fb6f9c54b99b6c4d8ea,22,45),(0x1aba73b2ded53d782d4,22,55),(0xf82e01c825ceb6061544,22,57),(0x1f0fa9edde271c4396,24,40),(0x3df5cc7c4bf10e59f890,24,47),(0x125027b3d1056f3c4d62e,24,53),(0x423ae779d5a71f6d2a66,25,43),(0xd8701a60b86b00a8bb18,25,47),(0x69976044243175ced72,25,48),(0xb40c423a2b1e9fd248a,25,51),(0x31bd4a43ae380167473f8,26,34),(0x240ff53ff3a3ff48fd62c,26,55),(0x9cab9e2dddc9052b54b0,29,48),(0x5144539b2c2d988fdf38,29,53),(0x13a6fcead7b3238647690,31,34),(0x4c755c380952facd347e,31,46),(0x210f1c7f20e2ade6e5a2,32,46),(0x16d58e269d150405bdc2,32,54),(0x104771f7f0345353819d4,33,46),(0x1177423a14beba092a562,33,48),(0x7ae580337f6d7906a84,33,55),(0x1f2c5376c1642f2f61ece,33,56),(0x5b3fa6b6d6a322460d6e,34,38),(0x575a631dd740de5aec6e,34,40),(0x1e56d7aa7b2b8eac2414,35,42),(0x12912e335c63213de52a,38,47),(0x762cc6c776900b0645f,38,50),(0xddf9e2770b6c99875e7,38,53),(0x78a7d121397ae264ea0,38,56),(0x42933445767319d98dff,38,57),(0x7fbf3dc680da469f83d,39,48),(0x29a369ab8d919ce1d45,39,49),(0x13e4146e206870d51cf7,39,50),(0x29f0e0fff56d74c4a140,39,52),(0x3c54c2194c487064d6e8,40,43),(0x3ee76d97cde14838aebf,40,50),(0x5c6288b5bf4c7868a70,40,53),(0x81a8029f6074d965263,40,54),(0x2de1c821b30e591e5601,40,56),(0x2faa3301199b84ae7512,40,58),(0x4cbe03b5cca5b65aa6e2,41,48),(0xb8b79d0eb07acc52834,41,53),(0x512e6d74537b86f1c56,42,46),(0x8824f492345a2141a6fc,43,43),(0x3b85a81c404b3aafc2353,45,55),(0x17b94e16816537bac4299,49,49),(0x1da7062e802031afa1421,57,58)]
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
theorem conclusion : AffineWireTree.Solves t14724 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14724

namespace W113Vega13.C00.N14725
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14725
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14725.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x65d1cfa086c20,0x110201010001,[.raw 2 0x35fddfd 25 0x138021e390f35193219310a300f2f021d081a061804143215]⟩,⟨2,0xa85017d2a5194,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x2808b4181e3b4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x1e14cf88d9adc,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013102]⟩,⟨2,0x8f497542bf64,0x1001012111001,[.raw 2 0x1f7757d 10 0x1330207020306013402]⟩,⟨2,0xcca8922012d4,0x110102000110,[.raw 2 0x35dffd7 10 0x1340201330207020306]⟩,⟨2,0x24e37132a3ec,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x132171d0d6274,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x12fbfadff9b6c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14725.length) := [(0x2b44010ae7f778,3,13),(0x4960a770e1db8,3,15),(0xe031dac915ac0,3,29),(0x1b057bbda84c48,3,32),(0x1a2d18c4734424,10,53),(0x325280b13b680,11,13),(0x4cadc323fda8,11,32),(0x1732514fb53a8,13,14),(0xe1090ecd44b44,13,48),(0xb50d9e1558b8,13,53),(0xcd6bd89759f0c,13,58),(0x29026a18e620,14,14),(0x7d9fcb019b548,14,34),(0xc7d64cf92424,14,43),(0xc05da5244e90c,14,45),(0x3a76656e6069c,14,50),(0xdb2490ea6f2b8,14,56),(0x22f2f0ef79e28,15,48),(0x18a2b96ea1eb8,16,22),(0x67d0012d6d3ce,16,50),(0x15a3cdaa0f0ce0,18,35),(0x7aa1523809c44,18,46),(0x717e25733254,18,52),(0x3ec5057e96f78,18,56),(0xa2662b31ab9b8,19,35),(0x296406aaab1d8,20,48),(0x22f2f0ef79e28,21,48),(0x195fee0324170,21,50),(0x3d96cf9494ccc,22,43),(0x6dc8a1c900298,22,45),(0x8463995b48c38,22,46),(0x1e6d66ac68b0c,22,48),(0x4106b3dfe25c4,22,50),(0x325280b13b680,23,35),(0x325280b13b680,23,46),(0x37594048a2c56,23,50),(0x3c2637e1688c8,24,24),(0x6ce91f55c08c,24,38),(0xa395bf9311e0,24,39),(0xed85dc311a2a8,24,46),(0x18c29e70cf1b58,24,48),(0x1da2a6b3deae1c,24,50),(0x1847d1042f5ac8,24,53),(0x49695392e1c88,25,50),(0x93c9defe72598,26,46),(0x277d4be52514,29,45),(0x95a7b52edb4e0,29,48),(0x1318737d3a0a18,29,58),(0x79ea1bf7a7ef0,31,35),(0xa6462b6faaa0,31,46),(0x5ff1cbed3c3c4,31,56),(0x5fda253036f58,32,34),(0x7805eda0a8924,33,48),(0x11413c8974910,35,39),(0x158c01e75de64,35,41),(0x1c450980dc7b8,35,42),(0x515e632e9d30,39,46),(0xb5839cf516d2,39,50),(0x905f11610fe8,39,52),(0x45b02935b0be,40,45),(0x46b47ca291ae,40,46),(0x202fcc7ead7b,40,50),(0x435b6dd0df20,42,46),(0x487cbdc9aec8,42,50),(0xbdafce2b41c3c,44,52),(0xc5a2f5129ba26,45,47),(0xc3e7466cf8594,45,55),(0x122d6d1e12eae2,46,53),(0x1814a0c4665f30,46,57),(0x11d7e2ef84ffce,49,49),(0x446dd8c78dff2,49,52),(0x7dc20954d4dad,50,57),(0x16b66645021c0,52,57),(0x59055a6446984,52,58),(0x6389d4aa96ab6,53,56),(0x1c783616651aea,54,56),(0x70f1e4bcee3a0,55,55),(0x4bd370e1404a4,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t14725 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14725

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve14725 : AffineWireTree.Solves t14725 goal := N14725.conclusion
theorem solve14724 : AffineWireTree.Solves t14724 goal := N14724.conclusion
theorem solve14723 : AffineWireTree.Solves t14723 goal := AffineWireTree.combine t14723 l14723 goal solve14724 solve14725
theorem solve14722 : AffineWireTree.Solves t14722 goal := N14722.conclusion
theorem solve14721 : AffineWireTree.Solves t14721 goal := AffineWireTree.combine t14721 l14721 goal solve14722 solve14723
theorem solve14720 : AffineWireTree.Solves t14720 goal := N14720.conclusion
theorem solve14719 : AffineWireTree.Solves t14719 goal := N14719.conclusion
theorem solve14718 : AffineWireTree.Solves t14718 goal := AffineWireTree.combine t14718 l14718 goal solve14719 solve14720
theorem solve14717 : AffineWireTree.Solves t14717 goal := N14717.conclusion
theorem solve14716 : AffineWireTree.Solves t14716 goal := AffineWireTree.combine t14716 l14716 goal solve14717 solve14718
theorem solve14715 : AffineWireTree.Solves t14715 goal := AffineWireTree.combine t14715 l14715 goal solve14716 solve14721
theorem solve14714 : AffineWireTree.Solves t14714 goal := N14714.conclusion
theorem solve14713 : AffineWireTree.Solves t14713 goal := N14713.conclusion
theorem solve14712 : AffineWireTree.Solves t14712 goal := AffineWireTree.combine t14712 l14712 goal solve14713 solve14714
theorem solve14711 : AffineWireTree.Solves t14711 goal := N14711.conclusion
theorem solve14710 : AffineWireTree.Solves t14710 goal := N14710.conclusion
theorem solve14709 : AffineWireTree.Solves t14709 goal := AffineWireTree.combine t14709 l14709 goal solve14710 solve14711
theorem solve14708 : AffineWireTree.Solves t14708 goal := AffineWireTree.combine t14708 l14708 goal solve14709 solve14712
theorem solve14707 : AffineWireTree.Solves t14707 goal := AffineWireTree.combine t14707 l14707 goal solve14708 solve14715
theorem solve14706 : AffineWireTree.Solves t14706 goal := N14706.conclusion
theorem solve14705 : AffineWireTree.Solves t14705 goal := N14705.conclusion
theorem solve14704 : AffineWireTree.Solves t14704 goal := AffineWireTree.combine t14704 l14704 goal solve14705 solve14706
theorem solve14703 : AffineWireTree.Solves t14703 goal := N14703.conclusion
theorem solve14702 : AffineWireTree.Solves t14702 goal := N14702.conclusion
theorem solve14701 : AffineWireTree.Solves t14701 goal := AffineWireTree.combine t14701 l14701 goal solve14702 solve14703
theorem solve14700 : AffineWireTree.Solves t14700 goal := N14700.conclusion
theorem solve14699 : AffineWireTree.Solves t14699 goal := N14699.conclusion
theorem solve14698 : AffineWireTree.Solves t14698 goal := AffineWireTree.combine t14698 l14698 goal solve14699 solve14700
theorem solve14697 : AffineWireTree.Solves t14697 goal := AffineWireTree.combine t14697 l14697 goal solve14698 solve14701
theorem solve14696 : AffineWireTree.Solves t14696 goal := N14696.conclusion
theorem solve14695 : AffineWireTree.Solves t14695 goal := AffineWireTree.combine t14695 l14695 goal solve14696 solve14697
theorem solve14694 : AffineWireTree.Solves t14694 goal := N14694.conclusion
theorem solve14693 : AffineWireTree.Solves t14693 goal := N14693.conclusion
theorem solve14692 : AffineWireTree.Solves t14692 goal := AffineWireTree.combine t14692 l14692 goal solve14693 solve14694
theorem solve14691 : AffineWireTree.Solves t14691 goal := N14691.conclusion
theorem solve14690 : AffineWireTree.Solves t14690 goal := N14690.conclusion
theorem solve14689 : AffineWireTree.Solves t14689 goal := AffineWireTree.combine t14689 l14689 goal solve14690 solve14691
theorem solve14688 : AffineWireTree.Solves t14688 goal := AffineWireTree.combine t14688 l14688 goal solve14689 solve14692
theorem solve14687 : AffineWireTree.Solves t14687 goal := AffineWireTree.combine t14687 l14687 goal solve14688 solve14695
theorem solve14686 : AffineWireTree.Solves t14686 goal := N14686.conclusion
theorem solve14685 : AffineWireTree.Solves t14685 goal := N14685.conclusion
theorem solve14684 : AffineWireTree.Solves t14684 goal := AffineWireTree.combine t14684 l14684 goal solve14685 solve14686
theorem solve14683 : AffineWireTree.Solves t14683 goal := N14683.conclusion
theorem solve14682 : AffineWireTree.Solves t14682 goal := N14682.conclusion
theorem solve14681 : AffineWireTree.Solves t14681 goal := AffineWireTree.combine t14681 l14681 goal solve14682 solve14683
theorem solve14680 : AffineWireTree.Solves t14680 goal := AffineWireTree.combine t14680 l14680 goal solve14681 solve14684
theorem solve14679 : AffineWireTree.Solves t14679 goal := AffineWireTree.combine t14679 l14679 goal solve14680 solve14687
theorem solve14678 : AffineWireTree.Solves t14678 goal := AffineWireTree.combine t14678 l14678 goal solve14679 solve14704
theorem solve14677 : AffineWireTree.Solves t14677 goal := N14677.conclusion
theorem solve14676 : AffineWireTree.Solves t14676 goal := N14676.conclusion
theorem solve14675 : AffineWireTree.Solves t14675 goal := AffineWireTree.combine t14675 l14675 goal solve14676 solve14677
theorem solve14674 : AffineWireTree.Solves t14674 goal := N14674.conclusion
theorem solve14673 : AffineWireTree.Solves t14673 goal := N14673.conclusion
theorem solve14672 : AffineWireTree.Solves t14672 goal := AffineWireTree.combine t14672 l14672 goal solve14673 solve14674
theorem solve14671 : AffineWireTree.Solves t14671 goal := AffineWireTree.combine t14671 l14671 goal solve14672 solve14675
theorem solve14670 : AffineWireTree.Solves t14670 goal := N14670.conclusion
theorem solve14669 : AffineWireTree.Solves t14669 goal := N14669.conclusion
theorem solve14668 : AffineWireTree.Solves t14668 goal := AffineWireTree.combine t14668 l14668 goal solve14669 solve14670
theorem solve14667 : AffineWireTree.Solves t14667 goal := AffineWireTree.combine t14667 l14667 goal solve14668 solve14671
theorem solve14666 : AffineWireTree.Solves t14666 goal := N14666.conclusion
theorem solve14665 : AffineWireTree.Solves t14665 goal := N14665.conclusion
theorem solve14664 : AffineWireTree.Solves t14664 goal := AffineWireTree.combine t14664 l14664 goal solve14665 solve14666
theorem solve14663 : AffineWireTree.Solves t14663 goal := N14663.conclusion
theorem solve14662 : AffineWireTree.Solves t14662 goal := AffineWireTree.combine t14662 l14662 goal solve14663 solve14664
theorem solve14661 : AffineWireTree.Solves t14661 goal := N14661.conclusion
theorem solve14660 : AffineWireTree.Solves t14660 goal := N14660.conclusion
theorem solve14659 : AffineWireTree.Solves t14659 goal := AffineWireTree.combine t14659 l14659 goal solve14660 solve14661
theorem solve14658 : AffineWireTree.Solves t14658 goal := N14658.conclusion
theorem solve14657 : AffineWireTree.Solves t14657 goal := AffineWireTree.combine t14657 l14657 goal solve14658 solve14659
theorem solve14656 : AffineWireTree.Solves t14656 goal := AffineWireTree.combine t14656 l14656 goal solve14657 solve14662
theorem solve14655 : AffineWireTree.Solves t14655 goal := AffineWireTree.combine t14655 l14655 goal solve14656 solve14667
theorem solve14654 : AffineWireTree.Solves t14654 goal := AffineWireTree.combine t14654 l14654 goal solve14655 solve14678
theorem solve14653 : AffineWireTree.Solves t14653 goal := AffineWireTree.combine t14653 l14653 goal solve14654 solve14707
theorem solve14652 : AffineWireTree.Solves t14652 goal := N14652.conclusion
theorem solve14651 : AffineWireTree.Solves t14651 goal := N14651.conclusion
theorem solve14650 : AffineWireTree.Solves t14650 goal := AffineWireTree.combine t14650 l14650 goal solve14651 solve14652
theorem solve14649 : AffineWireTree.Solves t14649 goal := N14649.conclusion
theorem solve14648 : AffineWireTree.Solves t14648 goal := N14648.conclusion
theorem solve14647 : AffineWireTree.Solves t14647 goal := N14647.conclusion
theorem solve14646 : AffineWireTree.Solves t14646 goal := N14646.conclusion
theorem solve14645 : AffineWireTree.Solves t14645 goal := AffineWireTree.combine t14645 l14645 goal solve14646 solve14647
theorem solve14644 : AffineWireTree.Solves t14644 goal := AffineWireTree.combine t14644 l14644 goal solve14645 solve14648
theorem solve14643 : AffineWireTree.Solves t14643 goal := N14643.conclusion
theorem solve14642 : AffineWireTree.Solves t14642 goal := AffineWireTree.combine t14642 l14642 goal solve14643 solve14644
theorem solve14641 : AffineWireTree.Solves t14641 goal := AffineWireTree.combine t14641 l14641 goal solve14642 solve14649
theorem solve14640 : AffineWireTree.Solves t14640 goal := AffineWireTree.combine t14640 l14640 goal solve14641 solve14650
theorem solve14639 : AffineWireTree.Solves t14639 goal := AffineWireTree.combine t14639 l14639 goal solve14640 solve14653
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
    have v14638 : Valid t14638 x := by
      refine push_valid 38 t14536 ⟨negLinear l14536, true⟩ x v14536 ?_
      change 0 < evalLinear (negLinear l14536) x
      rw [evalLinear_neg, e14536]
      exact neg_pos.mpr (hneg 3470 (by decide))
    have e14638 : evalLinear l14638 x = signedMass w 3398 := eval_mask w 3398 l14638 (by decide +kernel)
    have v14639 : Valid t14639 x := by
      refine push_valid 38 t14638 ⟨l14638, false⟩ x v14638 ?_
      change 0 ≤ evalLinear l14638 x
      rw [e14638]
      exact hpos 3398 (by decide)
    exact solve14639 x (fun j => hw.nonneg _) (weights_mass w hw) v14639
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H2 := W113Vega13.PhysicalCase.solution
