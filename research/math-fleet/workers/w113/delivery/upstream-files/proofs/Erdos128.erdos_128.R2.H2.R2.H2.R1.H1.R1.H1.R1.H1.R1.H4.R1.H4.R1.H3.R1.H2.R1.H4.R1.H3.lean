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
def t14726 := AffineClosure.negative t14638 l14638
def l14726 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t14727 := AffineClosure.positive t14726 l14726
def l14727 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1]
def t14728 := AffineClosure.positive t14727 l14727
def l14728 : Linear 13 := ![1,1,1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t14729 := AffineClosure.positive t14728 l14728
def l14729 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t14730 := AffineClosure.positive t14729 l14729
def l14730 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t14731 := AffineClosure.positive t14730 l14730
def l14731 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14732 := AffineClosure.positive t14731 l14731
def t14733 := AffineClosure.negative t14731 l14731
def l14733 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t14734 := AffineClosure.positive t14733 l14733
def t14735 := AffineClosure.negative t14733 l14733
def t14736 := AffineClosure.negative t14730 l14730
def l14736 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14737 := AffineClosure.positive t14736 l14736
def t14738 := AffineClosure.negative t14736 l14736
def l14738 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t14739 := AffineClosure.positive t14738 l14738
def l14739 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t14740 := AffineClosure.positive t14739 l14739
def t14741 := AffineClosure.negative t14739 l14739
def l14741 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14742 := AffineClosure.positive t14741 l14741
def t14743 := AffineClosure.negative t14741 l14741
def l14743 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t14744 := AffineClosure.positive t14743 l14743
def t14745 := AffineClosure.negative t14743 l14743
def l14745 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t14746 := AffineClosure.positive t14745 l14745
def t14747 := AffineClosure.negative t14745 l14745
def t14748 := AffineClosure.negative t14738 l14738
def t14749 := AffineClosure.negative t14729 l14729
def l14749 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14750 := AffineClosure.positive t14749 l14749
def l14750 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t14751 := AffineClosure.positive t14750 l14750
def l14751 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t14752 := AffineClosure.positive t14751 l14751
def t14753 := AffineClosure.negative t14751 l14751
def t14754 := AffineClosure.negative t14750 l14750
def l14754 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t14755 := AffineClosure.positive t14754 l14754
def l14755 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14756 := AffineClosure.positive t14755 l14755
def t14757 := AffineClosure.negative t14755 l14755
def t14758 := AffineClosure.negative t14754 l14754
def l14758 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14759 := AffineClosure.positive t14758 l14758
def l14759 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t14760 := AffineClosure.positive t14759 l14759
def t14761 := AffineClosure.negative t14759 l14759
def t14762 := AffineClosure.negative t14758 l14758
def t14763 := AffineClosure.negative t14749 l14749
def l14763 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t14764 := AffineClosure.positive t14763 l14763
def t14765 := AffineClosure.negative t14763 l14763
def t14766 := AffineClosure.negative t14728 l14728
def l14766 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14767 := AffineClosure.positive t14766 l14766
def t14768 := AffineClosure.negative t14766 l14766
def t14769 := AffineClosure.negative t14727 l14727
def l14769 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t14770 := AffineClosure.positive t14769 l14769
def l14770 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t14771 := AffineClosure.positive t14770 l14770
def l14771 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14772 := AffineClosure.positive t14771 l14771
def t14773 := AffineClosure.negative t14771 l14771
def l14773 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t14774 := AffineClosure.positive t14773 l14773
def t14775 := AffineClosure.negative t14773 l14773
def t14776 := AffineClosure.negative t14770 l14770
def l14776 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14777 := AffineClosure.positive t14776 l14776
def l14777 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14778 := AffineClosure.positive t14777 l14777
def t14779 := AffineClosure.negative t14777 l14777
def t14780 := AffineClosure.negative t14776 l14776
def l14780 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14781 := AffineClosure.positive t14780 l14780
def t14782 := AffineClosure.negative t14780 l14780
def t14783 := AffineClosure.negative t14769 l14769
def l14783 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14784 := AffineClosure.positive t14783 l14783
def l14784 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t14785 := AffineClosure.positive t14784 l14784
def l14785 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t14786 := AffineClosure.positive t14785 l14785
def l14786 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14787 := AffineClosure.positive t14786 l14786
def t14788 := AffineClosure.negative t14786 l14786
def t14789 := AffineClosure.negative t14785 l14785
def l14789 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14790 := AffineClosure.positive t14789 l14789
def t14791 := AffineClosure.negative t14789 l14789
def l14791 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14792 := AffineClosure.positive t14791 l14791
def t14793 := AffineClosure.negative t14791 l14791
def t14794 := AffineClosure.negative t14784 l14784
def l14794 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14795 := AffineClosure.positive t14794 l14794
def t14796 := AffineClosure.negative t14794 l14794
def l14796 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t14797 := AffineClosure.positive t14796 l14796
def t14798 := AffineClosure.negative t14796 l14796
def t14799 := AffineClosure.negative t14783 l14783
def l14799 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t14800 := AffineClosure.positive t14799 l14799
def l14800 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14801 := AffineClosure.positive t14800 l14800
def l14801 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t14802 := AffineClosure.positive t14801 l14801
def t14803 := AffineClosure.negative t14801 l14801
def t14804 := AffineClosure.negative t14800 l14800
def t14805 := AffineClosure.negative t14799 l14799
def l14805 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t14806 := AffineClosure.positive t14805 l14805
def t14807 := AffineClosure.negative t14805 l14805
def t14808 := AffineClosure.negative t14726 l14726
def l14808 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t14809 := AffineClosure.positive t14808 l14808
def l14809 : Linear 13 := ![1,1,1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t14810 := AffineClosure.positive t14809 l14809
def l14810 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t14811 := AffineClosure.positive t14810 l14810
def l14811 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14812 := AffineClosure.positive t14811 l14811
def l14812 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t14813 := AffineClosure.positive t14812 l14812
def l14813 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t14814 := AffineClosure.positive t14813 l14813
def l14814 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14815 := AffineClosure.positive t14814 l14814
def l14815 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t14816 := AffineClosure.positive t14815 l14815
def t14817 := AffineClosure.negative t14815 l14815
def t14818 := AffineClosure.negative t14814 l14814
def t14819 := AffineClosure.negative t14813 l14813
def t14820 := AffineClosure.negative t14812 l14812
def l14820 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t14821 := AffineClosure.positive t14820 l14820
def l14821 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t14822 := AffineClosure.positive t14821 l14821
def t14823 := AffineClosure.negative t14821 l14821
def t14824 := AffineClosure.negative t14820 l14820
def l14824 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t14825 := AffineClosure.positive t14824 l14824
def t14826 := AffineClosure.negative t14824 l14824
def t14827 := AffineClosure.negative t14811 l14811
def t14828 := AffineClosure.negative t14810 l14810
def t14829 := AffineClosure.negative t14809 l14809
def l14829 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14830 := AffineClosure.positive t14829 l14829
def l14830 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t14831 := AffineClosure.positive t14830 l14830
def l14831 : Linear 13 := ![-1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14832 := AffineClosure.positive t14831 l14831
def t14833 := AffineClosure.negative t14831 l14831
def t14834 := AffineClosure.negative t14830 l14830
def l14834 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t14835 := AffineClosure.positive t14834 l14834
def t14836 := AffineClosure.negative t14834 l14834
def t14837 := AffineClosure.negative t14829 l14829
def t14838 := AffineClosure.negative t14808 l14808
def l14838 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t14839 := AffineClosure.positive t14838 l14838
def t14840 := AffineClosure.negative t14838 l14838
def l14840 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14841 := AffineClosure.positive t14840 l14840
def l14841 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t14842 := AffineClosure.positive t14841 l14841
def l14842 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t14843 := AffineClosure.positive t14842 l14842
def t14844 := AffineClosure.negative t14842 l14842
def t14845 := AffineClosure.negative t14841 l14841
def t14846 := AffineClosure.negative t14840 l14840
end W113Vega13.C00

namespace W113Vega13.C00.N14732
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14732
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14732.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x78690,0x110101010002,[.raw 2 0x35dddff 8 0x13a020135020104]⟩,⟨2,65980,0x1001012110001,[.raw 2 0x1f775fd 32 0x2d3a0a36233528331430052e412d142b02280a241e232819221801aa1b013102]⟩,⟨2,0x3574e,0x1201001010001,[.raw 2 0x1f7ddfd 10 0x1390201310222020706]⟩,⟨2,80483,0x1001010101112,[.raw 2 0x1f77757 8 0x135020104013a02]⟩,⟨2,72790,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,41380,0x110102001110,[.raw 2 0x35dff57 32 0x131022d3a0a36233528331430052e412d142b02280a241e232819221801aa1b]⟩,⟨2,27209,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14732.length) := [(9363,0,0),(18909,0,1),(18787,0,2),(18527,0,3),(18838,0,4),(18931,0,5),(18951,0,6),(18833,0,7),(18972,0,8),(18839,0,9),(18879,0,10),(18713,0,11),(18798,0,12),(9500,1,1),(18829,1,2),(19227,1,3),(18970,1,4),(18793,1,5),(18790,1,6),(18957,1,7),(18638,1,8),(18735,1,9),(18642,1,10),(19036,1,11),(18726,1,12),(0x9a4848,1,35),(0xd19fa,1,48),(0x970e0,1,58),(9398,2,2),(18689,2,3),(18805,2,4),(18862,2,5),(18886,2,6),(18826,2,7),(18898,2,8),(18842,2,9),(18870,2,10),(18780,2,11),(18835,2,12),(9333,3,3),(19090,3,4),(18931,3,5),(18974,3,6),(18961,3,7),(18941,3,8),(18719,3,9),(18630,3,10),(18916,3,11),(18814,3,12),(9497,4,4),(18845,4,5),(18855,4,6),(18899,4,7),(18727,4,8),(18775,4,9),(18689,4,10),(18975,4,11),(18716,4,12),(0x2a477,4,44),(0x6c395,4,49),(9364,5,5),(18730,5,6),(18820,5,7),(18786,5,8),(18868,5,9),(18824,5,10),(18922,5,11),(18905,5,12),(9362,6,6),(18806,6,7),(18757,6,8),(18870,6,9),(18818,6,10),(18904,6,11),(18877,6,12),(9464,7,7),(18760,7,8),(18798,7,9),(18720,7,10),(18940,7,11),(18831,7,12),(9388,8,8),(18876,8,9),(18915,8,10),(18791,8,11),(18845,8,12),(9440,9,9),(18892,9,10),(18726,9,11),(18875,9,12),(9506,10,10),(18674,10,11),(18903,10,12),(0x1ccd66,10,57),(9442,11,11),(18727,11,12),(9417,12,12),(0x73cb4,13,57),(72584,15,54),(9868,16,50),(0x582cc,19,24),(0x1a45a,19,50),(0x8f9a8,21,50),(25239,23,24),(35365,24,25),(0x27118,24,26),(0x4a2f8,24,31),(0x837d9,24,44),(0x46e69,24,45),(14344,24,46),(0x1f53f,24,51),(0x277b1,24,52),(0x44dbe,24,53),(0x25348,24,57),(0xa1916,24,58),(0x3023c,25,50),(0x3515c,26,35),(42808,26,45),(0x28d6f,27,46),(6036,29,39),(0x19fa2,29,43),(0x40589,29,48),(0x2ced5,29,57),(0xc4422,31,50),(0x32fc6,32,50),(13603,32,54),(0x40835,33,50),(0x1128fa,34,35),(0x1080ac,34,43),(0x4e7845,34,45),(0xf1b23,34,46),(0x19dd8e,34,48),(0x9fc74,34,52),(0x7a199,34,53),(0x2a4b6,34,57),(0x44ade1,34,58),(0x129f71,35,44),(0x82aff,35,49),(0x55ca8e,35,53),(0x1e40a,35,56),(0x31b5c5,36,46),(0x117ae5,36,48),(0xa84a5,36,50),(0x5b5520,36,55),(0x66502f,36,58),(43264,39,46),(25772,39,58),(5609,42,46),(0x41411,43,43),(0x1078bb,43,57),(0x5d4eb,44,46),(0xa8369,44,50),(0x29cf3,44,55),(0x113b8f,45,45),(0xb4e3e,45,54),(0x8d9f7,46,50),(0x1ff435,46,53),(0x1de88,46,54),(0xb9a47,48,54),(0xbacb7,49,54),(0x24c3fa,49,55),(0xd5e97,49,58),(0x626db,50,51),(0x1c674d,50,58),(0xb72fb,52,57),(0x1be7f2,53,55),(0x48c1f,54,55),(0x1bcfbf,54,58),(0x1e2417,55,56),(0xc3337,55,57),(0xf7e63,56,58),(0xda998,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(830,![10,-40,7,-33,-32,-2,-2,-21,16,15,35,-27,12]),(818,![31,-22,10,40,-8,-18,-19,-5,-21,7,3,12,3]),(206,![11,15,-2,-30,26,-34,-29,-11,11,13,-9,21,40])]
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
theorem conclusion : AffineWireTree.Solves t14732 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14732

namespace W113Vega13.C00.N14734
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14734
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14734.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xf922484276482e9093c0aa,0x101001010021,[.raw 2 0x377ddfd 10 0x13b02013a0224020a06]⟩,⟨2,0xbd3e4e3114eb676fde46b0,0x110101010021,[.raw 2 0x35dddfd 10 0x13b0224020a06013a02]⟩,⟨2,0xba8584eb9cc65ec66d41fe,0x101001010012,[.raw 2 0x377ddf7 10 0x13b0201350224020a06]⟩,⟨2,0xbe69f94a6c76b07a3e9f02,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x515c00b39b78680bfb1dd0,0x1001010101120,[.raw 2 0x1f7775f 10 0x13a02013b0224020a06]⟩,⟨2,0xb4c339ead95cf2a6551218,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013102]⟩,⟨2,0x5e5c2058341c0fd62cbb9a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2cfc9971e0b4bf825b82fc,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1330201310222020706]⟩,⟨2,0x9f78e142e7259ac20b4dd8,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x3bb8da18455b0a0404f714,0x100101010012,[.raw 2 0x37dddf7 10 0x13b0224040135020a04]⟩,⟨2,0x17a9fe69117f9d172c21bc,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x11cf411b6184ed968d07d2,0x110012000111,[.raw 2 0x35f7fd5 32 0x12d020f3a0a3864365a334131462f552e052b03271e2418191e18021401ff1b]⟩,⟨2,0x29cb7ca91b370d97a01e84,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩,⟨2,0x5d5c913bc3da8bf338d34,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x656268a553243f878a0eb2,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x52b683f3ced0d55a9b5906,0x1000110101120,[.raw 2 0x1fd775f 10 0x13a022404013b020a04]⟩,⟨2,0xd281ca0dcb5affa14fbc,0x1010110101102,[.raw 2 0x1dd775f 10 0x1350224020a06013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14734.length) := [(0x3bdd86f7cebcd0d7737db6,10,40),(0x21e1996d2369344d6d367ec,13,36),(0x5721ce9157b827a36e7842,13,53),(0x34e283ba1c250c1429af5e8,13,57),(0xdacfff4667212fd81372f8,15,31),(0x650373ebac309d3db32c,15,33),(0x3acc37d04d953f3ded8be28,15,34),(0x1e7a675db05dbdb6b746bda,15,53),(0x2208491874e7d6b2af57fa,15,55),(0x13cff7c48f688d26fc008dc,15,57),(0x2c06db63b32a96393bca80,16,16),(0x11b80093d9a7f0229aef2e,16,46),(0x6d5076ef98b24df292188c,18,36),(0x1c0dd5583020b7563b24f4,18,55),(0x893800a4fb60d43f96e804,19,36),(0xd0f96f4d881343f6209894,20,43),(0x6ded66a2de485657aaf440,20,45),(0x384130f1e3cdcf9eb55fe8,20,54),(0x43f96f2168b449766b2f24,22,25),(0x4513230c5ed7a29227f8c4,23,29),(0x84b9992a5ee75756b989da,23,57),(0x63b03d715927033e527a04,24,28),(0xfe3fe72cf0dc96c48311e0,24,29),(0x228a74f88d3a2f5e631362,24,40),(0x2274d9f546c34af96b6db6,24,42),(0x1e269205104d48981f35e6,24,50),(0x2801301c1a3493f6c0f51c2,24,51),(0x512cc12e748a432492b318,25,29),(0x429e7d259647f7df4c2a208,25,34),(0xc47e3a5069d39b3e824832,25,53),(0x26b70193189454655e86d58,25,57),(0x2779789d9af441d015a60a,26,45),(0x319e0e66d095c99dcd794c0,26,53),(0x922f44eb69af0faf1c4bd8,26,57),(0x696e73d3b4fa5e3072dd7a,27,43),(0x590c4588e798a3f0c1271a,27,45),(0x16dd7f90dd1924b92cbb332,28,55),(0x52d234e840ec45aeb2c808,29,29),(0x237164e0cf6af24b1925c4,29,32),(0x4008d5d784a2841dc30c83c,29,36),(0xe6ad704fb83eee900f06b6,29,44),(0x3dba0f244996aca9b8aa40,31,33),(0xa01c194062f0c88321e9d0,32,32),(0x2b1537453d91285ed092e90,32,59),(0x2cda58eda7bccaaa0a4aac,33,33),(0x9eabf51fc1fcfed0d40790,33,36),(0x7ab89bcc67bb66af4e3c32,33,44),(0x2d7ed1d0b5609c5410cbaec,33,57),(0x4ab15f109a03862e99c3f8,34,38),(0x2b1bb179ed9cc13b085b1c,34,41),(0x9df6bb156fa7e2b2784346,35,39),(0x4c809c5167689e64af9244,36,38),(0xd2b1d8759f9d2085206a60,36,39),(0x5b5020817723cbcf02a520,36,40),(0x14b3dfcf9bbea9aa3446b4,38,54),(0x1070af6d0cbf38e67b4a7,38,59),(0x7ebdaf329f0a9d380566b,39,43),(0xaf9f9581b129f862b2533,39,49),(0x13d5822a03265e6cb2dcd2,39,54),(0x381b5d5e13837929f391c3,39,58),(0xc2898500cde8422a9349b,40,43),(0x3d8f2199b56dd2b8783864,40,52),(0x22927e5cfaa19c4616e36,40,55),(0x1cb93f6467c3eee82d6edd,41,43),(0x29a57f0526d10250a0dde8,41,45),(0x1875dd6306a5ad46e95a75,41,51),(0x10ee008ab48e806dc6f759,41,55),(0x10e2bb31d13dafe1f02e06,41,57),(0xfb6b743446a2c1098aaca,42,43),(0x1b95717ba9f2748c0c0ba8,42,45),(0x174d215247c148074f3e47,42,46),(0x1016461cb8fed9d19e8fc7,42,52),(0xb32bf1c327103257bce8f,42,54),(0x8639d5fa47c13234f0be2c1,43,50),(0x1bb980d8a06ff9b93269086,54,54)]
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
theorem conclusion : AffineWireTree.Solves t14734 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14734

namespace W113Vega13.C00.N14735
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14735.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1c3c2,0x1001010201110,[.raw 2 0x1f77f57 25 0x13a02053b053905340a330a32052d1e2414220620041d1415]⟩,⟨2,0x18e03,0x2010110101100,[.raw 2 0x3dd775f 6 0x13b02013802]⟩,⟨2,0x22d64,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x41c3a,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013b02]⟩,⟨2,11660,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013102]⟩,⟨2,0x22130,0x110102001110,[.raw 2 0x35dff57 8 0x131020133020704]⟩,⟨2,87987,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x19010,0x1000102111100,[.raw 2 0x1fdf55f 16 0x13b013a01390137013602240c013202]⟩,⟨2,28766,0x2110101010001,[.raw 2 0x35dddfd 27 0x63b0739023701340133032e022d012b0a240422021d0917013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14735.length) := [(12180,0,0),(24350,0,1),(24448,0,2),(23564,0,3),(24328,0,4),(24639,0,5),(24626,0,6),(24255,0,7),(24586,0,8),(24571,0,9),(25104,0,10),(23548,0,11),(24818,0,12),(0x556f8,0,34),(12414,1,1),(24386,1,2),(25338,1,3),(24460,1,4),(24414,1,5),(24391,1,6),(24683,1,7),(24203,1,8),(24268,1,9),(23410,1,10),(25612,1,11),(24006,1,12),(0xd9377,1,44),(0x8ef34,1,45),(12439,2,2),(24926,2,3),(24661,2,4),(24157,2,5),(24212,2,6),(23950,2,7),(24300,2,8),(24305,2,9),(24729,2,10),(24402,2,11),(24873,2,12),(11905,3,3),(24243,3,4),(24660,3,5),(24679,3,6),(23234,3,7),(24214,3,8),(24213,3,9),(24613,3,10),(23722,3,11),(25767,3,12),(12235,4,4),(24407,4,5),(24426,4,6),(24116,4,7),(24433,4,8),(24407,4,9),(24776,4,10),(24041,4,11),(24851,4,12),(0x2c6b1e,4,45),(0x11e418,4,51),(0x3dc99a,4,57),(12215,5,5),(24480,5,6),(24906,5,7),(24483,5,8),(24474,5,9),(24069,5,10),(24956,5,11),(23871,5,12),(12228,6,6),(24908,6,7),(24484,6,8),(24477,6,9),(24065,6,10),(24953,6,11),(23923,6,12),(12391,7,7),(24663,7,8),(24666,7,9),(24484,7,10),(23893,7,11),(24291,7,12),(0xe3daa,7,54),(12308,8,8),(24561,8,9),(24643,8,10),(24290,8,11),(24260,8,12),(12267,9,9),(24604,9,10),(24287,9,11),(24263,9,12),(12778,10,10),(23816,10,11),(24513,10,12),(12196,11,11),(25044,11,12),(12194,12,12),(10896,15,54),(0xabd89,20,36),(25369,22,24),(0x3ac17,22,36),(0x27879,23,34),(0x26890,24,29),(0xf54cf,24,34),(0x9ad5c,24,47),(0x60602,24,49),(0x295f1,24,51),(0x250a5,24,53),(0xb770b,24,55),(0x9cbfe,24,59),(97691,25,29),(0x4324b,25,45),(94354,25,57),(83093,25,58),(0x113919,29,34),(0x548e5,29,36),(0x6d647,29,43),(0xba91d,29,45),(0x58f63,29,52),(0xa7563,29,54),(0xb27fa,29,59),(54347,31,55),(0x27810e,32,36),(77505,32,46),(0x58252,32,52),(82437,32,54),(0x35383,32,55),(0x25f74d,34,36),(52929,34,40),(556,34,44),(0xd093f,34,45),(0xea024,34,51),(0x142e2a,34,52),(0x61c5e8,34,55),(0x2a9360,34,57),(0x29f7c,35,49),(0xfb1fd,35,58),(0x491de,36,48),(0x1deb94,36,49),(0xebe01,36,50),(0xb1068,36,53),(0x72287,36,54),(0x802f9b,36,57),(0x8ffb5,36,59),(0x2624d,44,48),(85465,44,54),(0x38203,44,58),(0x71e1e,45,46),(18671,45,48),(0x36236,45,54),(0x4ca0d,46,53),(4236,46,55),(86401,48,49),(0xcb64a,48,58),(0x35fbe8,49,55),(0x3a093,50,54),(0x1a2b0d,50,55),(0x2e35c1,50,57),(0x95236,51,58),(0x4d254,52,54),(0x151423,52,57),(0x2406bf,52,59),(0xf53b5,54,55),(0x29c289,54,57),(0x3e8c96,55,57),(0x16822d,55,59),(0x9e996,56,57),(0x1c80b6,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1404,![19,-32,9,-3,10,-11,-11,-2,6,6,40,-29,7]),(779,![22,-22,-1,40,11,-14,-14,20,0,0,-7,30,-27]),(1217,![12,-10,-31,-38,-11,14,14,40,15,15,-1,-8,-35]),(3506,![40,23,19,-16,-12,-12,-12,26,-21,-21,-7,-3,15])]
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
theorem conclusion : AffineWireTree.Solves t14735 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14735

namespace W113Vega13.C00.N14737
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14737
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14737.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x60c57,0x110101010002,[.raw 2 0x35dddff 8 0x13a020135020104]⟩,⟨2,37930,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,52001,0x110102001110,[.raw 2 0x35dff57 32 0x131022d3a0a36233528331430052e412d142b02280a241e232819221801aa1b]⟩,⟨2,81863,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,16915,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x44ef0,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802013902]⟩,⟨2,0x1fc21,0x1001010101112,[.raw 2 0x1f77757 8 0x135020104013a02]⟩,⟨2,2483,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14737.length) := [(3659,0,0),(6542,0,1),(6929,0,2),(7453,0,3),(6764,0,4),(6625,0,5),(6877,0,6),(6635,0,7),(6706,0,8),(7160,0,9),(7159,0,10),(6659,0,11),(7077,0,12),(0x22f089,0,24),(3567,1,1),(6654,1,2),(6110,1,3),(7063,1,4),(7720,1,5),(6711,1,6),(7232,1,7),(7339,1,8),(6545,1,9),(6819,1,10),(7273,1,11),(6398,1,12),(0x14386c,1,48),(3142,2,2),(6166,2,3),(6990,2,4),(7978,2,5),(6391,2,6),(7117,2,7),(7520,2,8),(6649,2,9),(7149,2,10),(7222,2,11),(6122,2,12),(3397,3,3),(6886,3,4),(7696,3,5),(6323,3,6),(6881,3,7),(7300,3,8),(6885,3,9),(7361,3,10),(7098,3,11),(6204,3,12),(3507,4,4),(6848,4,5),(7032,4,6),(7049,4,7),(6872,4,8),(6811,4,9),(6712,4,10),(7087,4,11),(6952,4,12),(0xc637d,4,48),(2677,5,5),(7776,5,6),(6797,5,7),(6100,5,8),(7126,5,9),(6375,5,10),(6626,5,11),(8048,5,12),(3276,6,6),(7085,6,7),(7399,6,8),(6674,6,9),(7054,6,10),(7214,6,11),(6267,6,12),(3571,7,7),(6825,7,8),(6710,7,9),(6551,7,10),(7160,7,11),(6993,7,12),(3256,8,8),(7080,8,9),(6652,8,10),(6715,8,11),(7548,8,12),(3520,9,9),(7288,9,10),(6717,9,11),(6737,9,12),(3580,10,10),(6444,10,11),(7333,10,12),(3626,11,11),(7054,11,12),(3054,12,12),(0x24619,14,54),(23065,19,24),(0x5119d,21,50),(66583,24,25),(11743,24,29),(0x21df0,24,31),(0x63fd4,24,34),(0xcc8a9,24,36),(0x79308,24,44),(0x498f3,24,45),(0x18ec4,24,49),(0x4b05e,24,51),(0x5e910,24,53),(0x65e1f,24,56),(73293,25,49),(0x7da0b,25,50),(0x2e975,27,46),(0x2a91a,29,43),(7637,29,45),(0x2e148,29,48),(0x6a5e2,31,50),(0x44a6c,32,50),(0x13bdcd,34,35),(0x13e1ce,34,43),(0x32852f,34,45),(0xe214f,34,46),(0x20dab,34,52),(0x1e817,34,54),(0x18b72b,34,58),(0x279489,35,36),(0x16050e,35,44),(0x278cd9,35,49),(0x48ec15,35,53),(0x289c85,35,56),(0x1b1c47,36,46),(0x1a160a,36,50),(0x434aff,36,55),(0x161b97,36,57),(0x5f3996,36,58),(52791,39,57),(41431,43,43),(61048,43,50),(0x1e718,44,46),(23914,44,54),(0x78ba4,44,55),(98191,44,57),(0x1822ab,45,49),(0xa81d1,45,50),(27557,45,54),(0x9f304,45,56),(27816,46,48),(0x86816,46,49),(0x2150ac,46,53),(0x826ab,46,56),(0x7bddd,48,52),(0xbc2a9,48,54),(0x1bf101,48,57),(0x7b7c0,48,58),(0x5b3a9,49,54),(0x5987c,49,55),(0x26d58a,49,57),(0x19489f,49,58),(0x8c147,50,51),(0x177400,50,53),(0xf84ad,50,55),(0x7dbda,50,57),(0x21e2b5,50,58),(0x70a04,52,53),(0x1d716c,53,55),(0x266b90,53,57),(0xa6fee,53,58),(0x104ee5,54,58),(0x24206b,55,56),(0xb4785,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(74329,![1,1,1,4,3,0,0,1,-3,-1,-4,3,-3]),(175,![36,-40,-18,30,-6,0,-14,-12,-5,11,18,-4,-8]),(0x1ef84,![3,3,4,1,-4,3,-3,1,-4,-1,0,-4,0]),(317,![14,-13,-4,-3,-16,-6,-7,-28,4,25,35,-40,11]),(711,![8,-20,-28,-21,2,40,-22,4,21,-7,13,9,-30]),(94297,![3,0,1,1,-2,2,-3,1,-4,-1,0,0,2])]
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
theorem conclusion : AffineWireTree.Solves t14737 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14737

namespace W113Vega13.C00.N14740
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14740
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14740.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x24ddf736995308f142fc04,0x101001010021,[.raw 2 0x377ddfd 27 0x13c02053a0a3905370533052e052b142402180216021404101917]⟩,⟨2,0x55301d911110bd797d4a4c,0x101002010011,[.raw 2 0x377fdf5 14 0x13c0201390135012e012c012b0a]⟩,⟨2,0x319b27f6268196c14a7bb8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1d2ab3bf77965801ecbc02,0x110101010021,[.raw 2 0x35dddfd 27 0x23c0139033701340132022e012b0c2402230222021d0917013a02]⟩,⟨2,0xf5e2dd7eba44f5382b860,0x1001102111000,[.raw 2 0x1f5f57f 32 0xf3a0a3864365a334131462f552e052b03271e2418191e18021401ff1b012d02]⟩,⟨2,0x2a73fb15e72a6cc116a,0x110012000111,[.raw 2 0x35f7fd5 32 0x12d020f3a0a3864365a334131462f552e052b03271e2418191e18021401ff1b]⟩,⟨2,0x1dca2acec7c7d33be6c7cc,0x1001010101120,[.raw 2 0x1f7775f 27 0x13a02023c0139033701340132022e012b0c2402230222021d0917]⟩,⟨2,0x2366e8e26a7ed2687f51ce,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x1109b26533b7f4fc64daa2,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013102]⟩,⟨2,0x1e27b0861b5699d551e1a6,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xe557f78702046f58f78ac,0x1001010102101,[.raw 2 0x1f777dd 10 0x13502013c0139012e06]⟩,⟨2,0x61b9bc875bee53d1701a6,0x1010112101100,[.raw 2 0x1dd775f 14 0x1390135012e012c012b0a013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14740.length) := [(0x2a12026cdff40e7b2d590c,13,36),(0xfd807210b540d2b9fcd86,13,46),(0x438bdea4fbe005bcc5cce,13,51),(0x10fac139d13601a4e3f51e4,14,36),(0x38553789623dfe180b6904,14,43),(0x335d7bcbe299ed05b00878,14,45),(0x135bdf13979272723b3c72,14,51),(0xbd2eb3cdde8e38cf76685c,15,36),(0x1cf282f4ad4196ef9a4c,15,40),(0x7a9ae090e1d2d46f6f57dc,15,45),(0x9cf5e72c11078314310258,15,53),(0x31d73dc95435984ca2b38,16,36),(0x25dc6005ce14b047b47b60,16,46),(0x1728d28cf4a2f07ac0f570,17,36),(0x1edeb5b69540b32fa8760a,18,55),(0x3d9b993a6650aa5c80cb26,20,54),(0x197c89710bd07c48ad9810,21,60),(0x33b4e6a7b77e10dd22034,23,34),(0x6e202ce4a6c22436f57f68,24,29),(0x15fc0367337991b97b4fe8,24,32),(0x7176576147c25f6f1a1d4,24,40),(0x3f3aa8a04189591080968,24,42),(0x6378403faa69073ef35ad4,24,43),(0x129b11e4433170d5ef34dc,24,50),(0x9ad5892be3b85a6e6fd238,24,51),(0x38d35dca4141fb435a7f30,25,29),(0x38455d53adc5f58ef1a420,25,34),(0x480b1fd994feccd808b058,25,48),(0xc45c339d486eee401225aa,25,53),(0x101430d8e330a141704588c,26,36),(0x383dae74eaa4daef087be8,26,46),(0x31a06fdc8c3061b26e9706,26,48),(0x698efe41d2919f45eb2e0,26,51),(0x14271d043b22c86f811e730,26,53),(0x155057447a595189bf58c4,29,29),(0x12425d4c8feb3dfb378309c,29,36),(0x1c7cbdc71a38eee2ca702,29,40),(0xe774bf0b7bd16014c6faaa,29,45),(0x8058c40e0583cd5a8af078,29,51),(0x334ec2a70a8abaa9a3c412,29,52),(0x2d77cbe0df805ac414e0ee,30,53),(0x3950a2d85f66595d9c0794,32,32),(0x7022782e40498f6c928f6,32,44),(0x137ba3c997b10924bc45e0,32,49),(0xe1562b0ba3d99a8975494,32,53),(0x36be98a86cdeefd5ef40a6,32,54),(0x36139b0d06a879294b9342,32,60),(0x217d6e90f2c00b23cda544,33,34),(0x8afcf91de8e37faac69e3c,33,36),(0x2b1a2a5d748bcbefd1bc8e,33,44),(0x27bc78a87c930420a7092a,33,53),(0xdd932cfcec9898b18a9e8,34,38),(0xc73cdaafe3708e58ee998,34,41),(0x197cc72694c2e0e5c0bfa6,35,39),(0x39c4a8083ffe45437261f2,36,39),(0x16521ff6ed96f7fef2093c,36,40),(0x4001c3f79334afcf6b6e,38,51),(0x6dd08c3218c3dc6bf056b,38,53),(0x480daed2698ea48a247c7,39,51),(0x5bcd361685813da062bb5,39,57),(0x1135bc50fe7d8947ea1a46,39,58),(0x72b1e6795275fd453c250,40,43),(0x7193f22cf9c8abc96a54d,40,46),(0xade72fac8f29ee86a28bf,40,52),(0x93a46a9b4f4553a082110,40,55),(0x1aa89aa3bbd98c3bfbe1f,41,46),(0x421f25d2bfb6175fdd68,41,60),(0x87a28dc0a28790afbe42d,42,43),(0x12e6f1a95bc190f660476,42,45),(0x4b54b7633731d5ffd4901,42,52),(0x3fb7579a9d8936b5b1fc28,43,43),(0x187f810fba5d85a7f68e012,43,50),(0x1db33724897750f4a8a08,44,49),(0xe597c484d31b7264a599f2,46,56),(0x255d5cdda878f9abccbf95,46,59),(0x119cdddc017678ac5290a4,48,55),(0x28ab460f5e6a416f1478d,49,58),(0x25a0870ca8d5e080de3f2b,51,60),(0xaa97f131604158e42b941,54,54),(0x7ffc36c84a5fc4628e7ee2,55,60)]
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
theorem conclusion : AffineWireTree.Solves t14740 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14740

namespace W113Vega13.C00.N14742
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14742
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14742.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x26da8761726aac302f32,0x1001010121000,[.raw 2 0x1f7777f 23 0x13d0203c2370b2a042902de24019621461d6e1805d50f]⟩,⟨2,0xdf1254f26539e05d3f0,0x1001010112000,[.raw 2 0x1f775ff 10 0x13d020131012f012d06]⟩,⟨2,0x28743dfc91b6880b82a2,0x1000120111100,[.raw 2 0x1fdf55f 27 0xf3d053c053a0a370535052e052d052c3224021a08182317013202]⟩,⟨2,0x14d10d735cd37031bd0a,0x110101002111,[.raw 2 0x35ddfd5 10 0x131012f012d06013d02]⟩,⟨2,0x1c4d649ca7c0f02d2094,0x1001012110001,[.raw 2 0x1f775fd 21 0x53d233305321e2d01280a240a190c183c11013102]⟩,⟨2,0x172df0d0c371d3b7c6e,0x2010110101100,[.raw 2 0x3dd775f 6 0x13c02013802]⟩,⟨2,0x1342dfcf0b36a8622944,0x1001102111000,[.raw 2 0x1f5f57f 32 0xf3a0a3864365a334131462f552e052b03271e2418191e18021401ff1b012d02]⟩,⟨2,0x1cd29105b1e30eae7fee,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013c02]⟩,⟨2,0xc856886dc6786891cd2,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802013902]⟩,⟨2,0x144adba5ec04382b9b62,0x100102111100,[.raw 2 0x37df55f 27 0x373d053614352831502c0a2414230a220e21081f08126417012b02]⟩,⟨2,0x2e58b3ef44ed3543da,0x110101210010,[.raw 2 0x35dddf7 29 0xa3d23390a3705312330052e052d3c241e23101d021902102d19013502]⟩,⟨2,0xdbe581da2325cd48d44,0x110102001110,[.raw 2 0x35dff57 21 0x13102053d233305321e2d01280a240a190c183c11]⟩,⟨2,0x187cd0d46dc07aaae73a,0x1001010201101,[.raw 2 0x1f77f5d 29 0x135020a3d23390a3705312330052e052d3c241e23101d021902102d19]⟩,⟨2,0xf789807b16ad3c046b4,0x1011012000011,[.raw 2 0x1d77ff5 27 0x12b02373d053614352831502c0a2414230a220e21081f08126417]⟩,⟨2,0x439357f3c09d6839510,0x111010200111,[.raw 2 0x3577fd5 29 0x53a0a3705350f3232220220041b0218020e1913013d01330131022408]⟩,⟨2,0xc9902ca76957bd91dc8,0x10112101100,[.raw 2 0x3dd775f 10 0x13c0136012d06013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14742.length) := [(0x1f10a89e58c1da545392,13,46),(0x8cebe19c356de7b3e76,13,48),(0x5452d7ad0c71627b28,14,14),(0x894cf7f03d3e154d05e,14,48),(0x3095bcbb28ebab0ecccc,15,47),(0x3b50d899cee7704c6178,18,36),(0x37394328c681e82964ec,18,55),(0xda39313d82fca231d2c,19,51),(0x1c793d301c7dcc7dfd70,20,24),(0x178c6c8018534cdbd89e,20,57),(0xbabb474899dea692246,20,60),(0x78c6e65dc45e1fd3aa5c,21,34),(0x339eb4a25f0e9ff44cb0,22,36),(0x552ef397a2aa1025adf2,24,51),(0x5a29630d875d6751ebc8,24,60),(0x22fb69c5205a277d4918,25,34),(0x197527bcba1a9b4336c6,25,48),(0x1c8b9831c28d44dcff9a,25,49),(0x3b645129ada9921a8bf6,25,53),(0x270dea402b36015b81de,25,58),(0x164adedded56cef874b34,26,34),(0x5a4048980118a74d821c,26,36),(0x40a392a4cf1381f8323c,26,46),(0x3738710323a20e3a417c,26,48),(0x20c4471279764bfc9972,26,49),(0x4823e05b28a1eeea9948,26,51),(0x5aecea0ca68e0d63030,26,53),(0xb92f2ee31427b51d99f8,28,36),(0x47ed607c4ec9e60d640,29,29),(0xc1dcf5cd8a71eefbe94,29,32),(0xb92703dcf8d1bc6a52,29,38),(0x1f8a8f763bd606b6ede,29,39),(0x1658eb90d7bcf5bfe38,29,42),(0x8230285deaa31fd7128,29,43),(0x1318a8d6a843f6dccc1e,29,44),(0x50c3d9750b9df424936,29,49),(0xa48b696cac6f73787ab8,29,51),(0x54dded3e6215e970606,29,60),(0x15eb6fc8d0df38a0ed54,30,34),(0x24d184bb1e405496c0ce,30,49),(0x48383cbb7b6d1a163c82,31,53),(0x70c70f5a1bed7dc47066,32,49),(0x9ee0e8a2594026f40400,33,34),(0x19e953e4e91f4766a680,33,46),(0x3ae021588ea14e61bae4,33,47),(0x6f1b7b8ff9c86a8ddff2,33,49),(0x228da7482103b1b3b4a4,34,38),(0x17cd6d70606cf48f12c,34,39),(0x7d2c86aab573887f350,34,41),(0xdc02ea4d99e27f1f32,34,42),(0x12831e2490d4817311b2,36,40),(0x6566508fec6b1b2965c,38,51),(0x64e6b195ca941c2e4d8,39,44),(0x7284076f6d7028c166,39,45),(0x95a6e322df67d0ae939,39,61),(0x3d6e6cac9d85f0b2894,40,51),(0x275490d12685e597738,40,53),(0x1928816ed0e98b718276,40,61),(0x2c04a41927b8382106a,41,49),(0x5c41753542218b2090e,41,51),(0x180b4cbf8338c4a5654,42,45),(0x395a0c40bc035c794e0,42,50),(0xcec9139b0731291bc805,43,43),(0x3adc6f08c83d8a3fa88,43,50),(0x175bdbdb619b57a1809b,44,49),(0xa4dbb4376b32acef293a,44,54),(0x6728835e8f570fa82813,45,50),(0x6fa2a178882907d08aa1,45,53),(0xb901f833225f17990695,46,55),(0x17c89ccf9e042b54af5,46,56),(0x1dacea8a489cd84eb26b,46,61),(0xa46676661305609df84,47,55),(0x6d50f60eb3c77e8eef6,48,55),(0xaff000b6048e078b24e1,50,50),(0x28b4ed47053029762f94,54,54),(0x538e92ebac3af1a4973f,56,56)]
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
theorem conclusion : AffineWireTree.Solves t14742 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14742

namespace W113Vega13.C00.N14744
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14744
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14744.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3799a248b2223f81a62cc,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013d02]⟩,⟨2,0xae1342fb357585f5f28d6,0x1001010111200,[.raw 2 0x1f7757f 10 0x13e0134013106013d02]⟩,⟨2,0x597f55607ffc4aed20f60,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0xb8f0acd32fedf6ed809a8,0x1001012110001,[.raw 2 0x1f775fd 32 0x4b3e0a3b0f360f3505344b33052e462d0a2b032828241c19121701d71b013102]⟩,⟨2,0xf284fc00d946960d55dba,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13e01340131022408013202]⟩,⟨2,0x98c8a5bca622b9c2d14a,0x110102001110,[.raw 2 0x35dff57 32 0x131024b3e0a3b0f360f3505344b33052e462d0a2b032828241c19121701d71b]⟩,⟨2,0xb8acae59ff083e9aaa3a4,0x110101001210,[.raw 2 0x35ddf77 8 0x13102013e020004]⟩,⟨2,0x163f06e855da88504eabc,0x2010110101100,[.raw 2 0x3dd775f 6 0x13c02013802]⟩,⟨2,0xd67f38ca54fa39664b182,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013c02]⟩,⟨2,0x1937de5c20999a317625c,0x112101001011,[.raw 2 0x35ddf75 10 0x1320131012f06013e02]⟩,⟨2,0x2015636ed2e6d7bb7dbde,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802013902]⟩,⟨2,0x60612b76a72ce946d1876,0x100102111100,[.raw 2 0x37df55f 10 0x1340131012c06012b02]⟩,⟨2,0x260fdfbca843fa8523c8c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013602]⟩,⟨2,0x1a5e36f502a07f3447e74,0x10110101120,[.raw 2 0x3dd775f 6 0x13902013802]⟩,⟨2,0x1563ca550c1620df04a86,0x110110201110,[.raw 2 0x35d7f57 23 0x53b05390532053114220220021f021804101413013302]⟩,⟨2,0x16c934106d3c8f3937536,0x112011000011,[.raw 2 0x35f5ff5 10 0x13202013e0131012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14744.length) := [(0x4932eb3f063f947936908,13,46),(0x1a635ae2c69512016bdc60,13,53),(0x1053134e439837681410a0,15,47),(0x1dc988c8ec6057580e166,20,60),(0x22e1294732b64937dfbb4a,20,62),(0x1af4bae10edbc21250bd64,21,34),(0x6469c9dcde52942697436,22,43),(0x354a1b1f297434484e9ac,22,62),(0x23596b9f5816a0ea957f0,23,34),(0xc7f8fa74a579884ae7d2a,24,47),(0x384694cc12e9cce8a035de,24,51),(0x816e5ae6b3ef3259c0250,24,53),(0x29f0f92ce5ab262207430,24,54),(0x14b3006575c5e9f088a098,24,60),(0x2174b00fc6dc17b7ca6da0,25,34),(0x1e5ac39447fd83e07056a,25,43),(0x2022c5b40f523f8fed6bbe,25,48),(0x862a152dabc00bc39364c,25,50),(0x6d35325336c97ea118c8e,25,53),(0x80350de485a2f1eb59ee8c,26,34),(0x1e9ec461a329ab19af2232,26,46),(0x17c7237280e76d0e9e32e,26,48),(0x36391d77214c3adbdcc08,26,53),(0x1fcaa6cc3e24dcd288436,27,53),(0xd1371afc837c7e7745888,28,36),(0xd42c39efec8988fe5948,29,32),(0x101a7e85e676196c1ef710,29,46),(0xeeea3533bf90f200ba4a2,29,51),(0x12adcdfe1179e20516fca2,29,54),(0x146d670cc59c1e458d2858,29,60),(0xbfa49cfcefdf62afe213c,31,36),(0x27fcf980b199b0f584aedc,31,53),(0x4f79758584cb21218d2b0,31,61),(0x117d9d976f5e9b98567320,32,34),(0x14ad97f34f8e719a9903d6,32,46),(0x19f97f2105037a0b448f9a,32,49),(0x49e7cb29dcd616ab21dd6,32,58),(0x2a675141e1bd964f5927ee,33,47),(0x748096818a270e3eefbde,34,38),(0x6483a0c95c6c9c62e6952,34,40),(0x89c59a9399ecba97b1ca,35,39),(0x1b93f0bb144a2418679a30,35,58),(0x2176c785d3e0af32b95f2,36,42),(0x1dd53121af90521a0e028,36,47),(0xa062969d8aff4a27663a,39,54),(0x43e6a97bb86756a7b7d5,39,62),(0x1f241ab258ee6f87edf0,40,43),(0x1152aeb7bbfeef76a607d,40,52),(0x16a02c026711913565143,41,51),(0x441befc7c32ef3415b7e,41,54),(0x37cc1b1b3013d83c5c3612,43,43),(0x12c18e771a67a563784506,43,50),(0x6cd5074f70b7547d32568,43,52),(0x182a063da4a7447e618fcf,44,49),(0x375e7136db4ab24af1deb,45,50),(0x34329c78330a4e93ffef70,45,56),(0x1b28bc9b2d138f911b6e97,46,46),(0x184cae665e133a44082a2d,46,48),(0x4a15293b2533e5eeb928a5,46,52),(0x17fd9015b7e39c388287f2,46,55),(0xb48928385cb0b2b0e79e1,47,47),(0x3047ad4339e502e30b7da5,47,52),(0x697421b7dbdfc958a0e15c,47,62),(0x1be782a902ea89ba0d709,48,48),(0x905df26c58f0a32d480be,48,54),(0x3a9640a5ea9b31b3ae3914,48,55),(0x5eefb2728bf3a4f64bdb4,48,58),(0x507261f73c03137cca9fd2,48,59),(0x1c223f40ba0f275886badf,49,59),(0x1d1ac4c1defeb291eb4837,50,50),(0x8f8354dcfb4d88846a15e,51,56),(0x36736508b48c7e245d955d,53,59),(0x2912011a8617bee5aed263,53,62),(0x22726e7d942569a5c383a1,54,54),(0x1cd1efbceb91489ae8e9a0,55,56),(0x1a9fa79cb184ae36169e14,56,56)]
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
theorem conclusion : AffineWireTree.Solves t14744 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14744

namespace W113Vega13.C00.N14746
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14746
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14746.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x268702d09c19c89ef6,0x121001010011,[.raw 2 0x377ddf5 6 0x13f02013c02]⟩,⟨2,0x2639dd0a93f0ab96ce,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013c02]⟩,⟨2,0x1cb79d922246414f34,0x110101010021,[.raw 2 0x35dddfd 8 0x13f022404013a02]⟩,⟨2,0xc4be2423fdccb6614,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0x50dc29f47bec22a10,0x2010110101100,[.raw 2 0x3dd775f 6 0x13c02013802]⟩,⟨2,0x280b77392f7e9e4474,0x1020110101100,[.raw 2 0x1fd775f 6 0x13c02013f02]⟩,⟨2,0x14e0b2f15365763dc6,0x110101000112,[.raw 2 0x35ddfd7 6 0x13d02013402]⟩,⟨2,0xd18735e8b623f7976,0x1001010101120,[.raw 2 0x1f7775f 8 0x13a02013f022404]⟩,⟨2,0x2dd6168ce8ce4fc34e,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x140817c0f062e299fc,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013d02]⟩,⟨2,0x110ff8c76370a26f96,0x110012000111,[.raw 2 0x35f7fd5 32 0x12d020f3a0a3864365a334131462f552e052b03271e2418191e18021401ff1b]⟩,⟨2,0xcece102cd20c86724,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013102]⟩,⟨2,0x795630c131472bfa,0x110110201110,[.raw 2 0x35d7f57 23 0x53b05390532053114220220021f021804101413013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14746.length) := [(0x3c95de3c80efe7d8d2,11,55),(0xa3630654f9abdf5c26,13,53),(0xabc04d4375371af6b8,14,36),(0xa033e08cb6be072ea,14,45),(0x1b7f8ce13802e67ec,15,44),(0x3663fd98907ad7196a,15,45),(0x2edc6f458144c38e14,15,51),(0x39271d6169029d00ae,15,53),(0x7afedcffdc53f261d4,16,36),(0x2b642531a1a0e38c44,16,48),(0x107ec8b34f6a94b35c,19,46),(0x1856050de834b59378,22,36),(0x50f77c2e5e5a554258,23,34),(0x6a65f57884a14384b0,24,29),(0x3d045ad527da7ba458,24,34),(0xed552d9f1dc2973de,24,50),(0xe910215448b4e8c9fe,24,51),(0x616cf1e50dfc06654e,24,61),(0x3105c6d25cc6b9094,24,62),(0xa016e7fe122f67bb30,25,48),(0x402488190257a96726,25,50),(0xa852b72290ca616b4e,25,53),(0x7176ea417084e62c0c,25,62),(0x35b12ba942ef427d7a,26,45),(0x2bbd8e492d66e0b5f6,26,48),(0x76ef6befe37f24e2ec,26,53),(0x707a049cd0597a412,26,62),(0x26a7aeed51b6163c2c,27,45),(0x44e7453a70f9f13afc,29,29),(0xa1d3e9ca38198c6164,29,45),(0xacd05435712755f128,29,51),(0x27fba0d99381d8fd3a,29,55),(0x2461f1596dc17be68e,29,59),(0x1949d18fa6d1e6d002,31,55),(0x42e953926f6d293f80,32,46),(0x75daeff2de5d86,32,49),(0x432383ce66c2891c0,32,59),(0x19298d9bfbf446c934,33,46),(0x28a9e635448a1b8840,33,48),(0x1823f3df351d3c9ee6,33,55),(0x2e7bbabe2294a9e4e2,33,59),(0x32007da0f398cf2ec,34,38),(0x55876dbbcc0afaef24,34,46),(0x2632fc6e0d24212c90,34,51),(0x7dd60409974ee5b86,34,53),(0x46a5fa543dae131e34,34,60),(0x10e29054e0289c812e,35,39),(0x5e3ee75962b3c2bbba,35,58),(0x3086255aff1566a6,36,38),(0xd8a9c64aba076f826,36,39),(0xa90b6bd9d0d2926c4,39,58),(0xa162fb1303bd70004d,43,43),(0x5859417b4cf8c5c1ec,43,50),(0x32f70a1bfde7a43dd9,44,46),(0x2d6c775e86c19c9002,44,48),(0x4a92cb8ae6b02844eb,44,55),(0x117ba525ed5284e152,44,56),(0x8e034ac1502e6c09af,46,52),(0xb78f5c0a26afa7bdc1,46,56),(0x9a33a0ef428a01508d,46,62),(0x1b0b4a48890e9b9182,48,56),(0xb73dcc74a0a97bbd0a,48,59),(0x18aef5e0f93a1c84fb,49,54),(0x31a7563ee65103faf2,49,59),(0xa4c8b8240f77c1e4b0,52,52),(0x45bcd26717fa6ed707,52,53),(0x245f2bd8aba13b4e47,52,62),(0x48d4ab81dd234f56af,53,55),(0x66abb7ccaa24755e58,53,59),(0x51ffa9ed2ad96db1d0,54,54),(0xb90cb0dd2f02a4d889,55,56),(0x540423fb0d1f6c199,56,56),(0x19682929f69f37de16,57,58),(0x1e0dd244599f8f9d2e,57,60),(0x36d1430958a0714c13,58,58),(0x2aca5e8d084784c82d,59,59),(0x4d0f2c245f1d22bf31,59,62),(0x99b1624e101b2331a7,59,63),(0x1c52aa6585ce2803b6,60,60)]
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
theorem conclusion : AffineWireTree.Solves t14746 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14746

namespace W113Vega13.C00.N14747
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14747
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14747.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x992b2cf08dbf9d470a1e3c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13f020404013202]⟩,⟨2,0x75ef31ec368d7e3df2fa78,0x1000210101100,[.raw 2 0x1ff775f 22 0x13f02012a01290128012701261421461d141a01af11]⟩,⟨2,0x83c1f2286df73d4750a7ae,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013f02]⟩,⟨2,0x1a90b7f71c94a75f79feca,0x2000110101100,[.raw 2 0x3fd775f 21 0x13f02053805370530052e041d0416020d0a0c1411]⟩,⟨2,0xf39458aee0a8906956c6c,0x111021010011,[.raw 2 0x357ddf5 23 0x53b0539053705340a320220021d0218040d1413013f02]⟩,⟨2,0x1390e47107ff3a9c16c074,0x111001010211,[.raw 2 0x357ddf5 21 0xf370535053205310530041d041802160f11013f02]⟩,⟨2,0x208d990adfb340d8a1fbbe,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013c02]⟩,⟨2,0x2611e40ae896798f60a38e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13d02013402]⟩,⟨2,0x103c1e2ecf31736c2282aa,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0x2668f6ed9422a6a0b29168,0x1000110201100,[.raw 2 0x1fd7f5f 23 0x13f021937193001296e230a1e201d0a1c0a1a0a166913]⟩,⟨2,0x84f9317a465212bf95d870,0x1001010201110,[.raw 2 0x1f77f57 25 0x13a020a3f05340a330532052e0a2d0a2414220420061d0f15]⟩,⟨2,0xf9d8b6417ff28867e51c8,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013d02]⟩,⟨2,0x2b90b5238b6e3e239cec90,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x20d135ff70219d469b3dda,0x1001210110100,[.raw 2 0x1f775df 21 0xa3f05370530052d052b0a22041d06180a11013e02]⟩,⟨2,0x546f708a90ce6dbe56b04,0x10102111100,[.raw 2 0x3ddf55f 14 0x13c0137013606013f0138013206]⟩,⟨2,0x59e3f7fa5a9ad20504953c,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013102]⟩,⟨2,0x35c2e284a4819b9036ecd0,0x110201001011,[.raw 2 0x35fdf75 21 0x13e020a3f05370530052d052b0a22041d06180a11]⟩,⟨2,0x3c2edfa9cc4f6bf24c7b6,0x1011010201011,[.raw 2 0x1d77f75 27 0xf3e0a3a0a391434053205300a2e142b2822021d08162d17012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14747.length) := [(0x40e7930d6e65415d2939e4,13,22),(0x177da59a60fe4601158574c,13,48),(0x150d507d15aa9d21b06b34,14,43),(0x108b769fce1b7f6cdd213ee,14,50),(0xb704670bcecec208e15a50,14,55),(0xa3311c367541afa473e3c6,15,46),(0x40b9c06b8d0c3073553d78,15,51),(0x1fa9ee4ef2c026b101ae0,16,46),(0x7d0c1fd7a19e791620ead6,16,55),(0x21b4e8d418bc90350897c8,17,29),(0x17149e09a00d73dfceda96,17,54),(0x2cf2896ce2683211a477c2,18,52),(0x1706eeffe1baf85c24cd7c2,18,55),(0xbeceb2f8db11d74ad0b18,21,50),(0x402ae5234fa450ae84ac7c,22,25),(0x3ab87d917aeb706cb5256c,22,26),(0x5014cc5f8c39e38c1d17b4,22,55),(0x2b90b2596d01eba643f774,23,34),(0x95ddd6e2ed2285b44ffb2e,24,44),(0x30d42da68568e573c68a7a,24,47),(0xd5f9493e0de2956b6c1450,24,51),(0x93469c7bccfd2d4aa7d30,24,54),(0x3c77e8c3debde6b25cf22e,24,63),(0x132cc1a4c6d3c817b6ed568,25,48),(0xcb466c1a8062e807fc5538,25,53),(0x60a0f9d403c80dd7f49658,25,58),(0x40b355f4e3cd9cab1cdea4,26,47),(0x43dcecaed389bbfda3a3e,26,48),(0xda17e858dc90513580ff76,26,56),(0x8fc87b449a6ae2156afc10,29,29),(0x34bd8c7bf121fde7a93970,29,32),(0x7edeece42971cf18fd52,29,39),(0x9da72a5ab529a8a4161de,29,42),(0x351565f764d5a48e2ef864,29,48),(0xa64f16d03a00e1b3aebe90,29,51),(0x2d309fa1f8c63d6cb4d6e86,29,54),(0x339117df8522df86ad2b44,32,33),(0x77a661eb8b85514f5e8fc,32,40),(0xe25a1d6c079ab0cf025722,33,48),(0x71ff5ab2ecaf2f7d843b32,33,53),(0x1509c1c6e668097d1b0ef50,33,55),(0x3a0ff23b67dd9f4b767d14,34,38),(0x1fdae28b206c960453de48,34,41),(0x3050f86d4b3367351ef8,34,42),(0x1450bafebcc53a54e47f4e,35,38),(0x2d8c82903259f2c3cd3728,35,39),(0x1712008428a214c3b8380,35,40),(0xf99537b70efed8ee5a40d,38,48),(0x2459537dafa04ea85058a8,38,51),(0xc63be139a390f55d4d509,38,54),(0xe165e280092f9396e61b0,38,62),(0x8442e2cf2433ee0b2f0d30,38,63),(0x1609880e7b16da532d819,39,43),(0xdb82dac1056c3870c1c9,39,48),(0x73756a6cb26f4688ec1f7,39,50),(0xa2f05d5136578bc20212,39,54),(0xd76422b377a285e199c67,39,58),(0x503bcfdd6e9a0081f557d,39,59),(0xfab8ea4462ac695b29228,40,45),(0x3c1af8b14ffd891e54a614,40,52),(0xa35111ab12ad859cde0d8,40,53),(0x28307ba88fa7434836ce89,40,55),(0x919a52d66a1f32258f364,40,62),(0x9a13001abeb694b37a415,40,63),(0x14e0fc24f5e155d51958f7,41,48),(0x306aa51c315945ef3c025f,41,53),(0xe7b3e9d717790a057d873,41,63),(0x1b5d9aea06e411fa3f5661,42,55),(0x120be6fa30bfa7bd886932,42,57),(0xd3d2da5d37baf690ae80fa,43,43),(0xdc23cc0ee34d65794a85f4,43,50),(0xf21bbd675c23c058860a30,48,59),(0xf21bbd675c23c058860a30,50,50),(0x472659f7125e91f7b8e03,54,54)]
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
theorem conclusion : AffineWireTree.Solves t14747 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14747

namespace W113Vega13.C00.N14748
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14748
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14748.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xed8700d01fd61d032e0,0x1002100111100,[.raw 2 0x1fdf55f 23 0xa3b0a3805370536053505310a22021d08181413013202]⟩,⟨2,0x13523f470b1e6e7d1878,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x11baa525a6391f9614be,0x1020100111100,[.raw 2 0x1fdf55f 23 0x143b05390f3705340a2e0a22021d021906181913013202]⟩,⟨2,0x9f5193a235b37f0a13a,0x110102001110,[.raw 2 0x35dff57 8 0x131020133020704]⟩,⟨2,0x2090b3080149dc5d082,0x110211000011,[.raw 2 0x35f5ff5 25 0x1320224040a3b0a3805370536053505310a22021d08181413]⟩,⟨2,0x13c541468bee027b9a98,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0xd2c29a58f8361d6b994,0x2101001010011,[.raw 2 0x377ddf5 8 0x13802013b020704]⟩,⟨2,0x67b4310de3c6539c0de,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013102]⟩,⟨2,0x210492258117b8e9b9c,0x110011000211,[.raw 2 0x35f5ff5 23 0x12d020a3b0a3805370536053505310a22021d08181413]⟩,⟨2,0xad6232a661b08eafff2,0x10110101120,[.raw 2 0x3dd775f 6 0x13902013802]⟩,⟨2,0x4a54a7794716eb4ea46,0x1001010201110,[.raw 2 0x1f77f57 27 0x13a020a3b0f340a330f32052e0a2d0a2c1e2414220420061d1917]⟩,⟨2,0x13f20eca96a56eeb272a,0x112011000011,[.raw 2 0x35f5ff5 23 0x132020a3b0a3805370536053505310a22021d08181413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14748.length) := [(0x4363cd764b4c55cd6efa,3,46),(0x2305fad355a18d08b580,15,52),(0x285f833977458321992,15,59),(0x9b60d3acbc66a3f5df0,16,35),(0x47d84abbb4ad5a2c92f4,16,55),(0x171ccb8a34148080bb8a,16,59),(0x12b12fb21423203dd0b8,17,34),(0x4cb4db8bbcc73b71ce38,17,36),(0x2fc8e0309d7de747e1ca,18,55),(0x88de65550bdbcdea3cc,19,55),(0xc6ac33d6d0aaf53cef8,22,36),(0x97212218d502cf2cd22,22,55),(0x1e0685a9535a95449558,23,34),(0xe28f6c436a2344774c,24,26),(0x11f33b5f4975d7c01e34,24,29),(0x3602e186d8e316051ec,24,31),(0x76ed832611f309bc708,24,33),(0x6899a00ea691e35e4512,24,47),(0x275e5d1f9dda0d4ad242,24,51),(0x16848fe9313a8049472e,24,53),(0x1fbd4fd15ec86ea580a0,24,57),(0x1b80ca3e6085a993f6f0,24,59),(0x2c54b110c057c511b604,25,48),(0xcd45b0d37bf273e17de,25,58),(0x3fb69cb185fb56065830,25,59),(0x1f7e3f532ac66e7d5174,26,55),(0x516c5fc180b698a74aa,26,56),(0x1d85965cad6057985134,26,59),(0x6128619944e168dd910,27,36),(0x35b20d86fe7aaefb7f4,27,45),(0xc5c4d785986a96007cc,28,36),(0xb8413406e06e3a369a,29,40),(0x45ed31cd3562cee20d4,29,43),(0x65dd9c4bb1eafbaa7490,29,45),(0x33f79c0181814384111a,29,51),(0x30b00e933d0e6f0dd864,29,52),(0x37757ec6ab2e0a8e655e,29,54),(0x8bccb7205b1f7ccac2,30,59),(0x10fb4ad0a051f419e96c,31,34),(0x4a0ed83d25eaea965550,32,36),(0x186843e047fe3dcbad4a,32,49),(0xb8d1e4b9785fd3ed614,32,56),(0x62b115df37268199b32,33,46),(0x4bb335f1896cd9f0dd2c,33,59),(0x418190334718dc1b72e,34,38),(0x39aff5b8db06309a1b0,34,40),(0x1e594665da927cbcc94,34,41),(0x337a5080620c8e34fdc,34,42),(0x7abd63f09009b151ae0a,35,46),(0x8de54329895429ea88,36,39),(0x83faf973b7eb2f466644,36,53),(0x69878cf368143770dc1,38,59),(0xd28a67a5ff11b52b03,39,54),(0xb7d93eef9ff4fe7dc,39,57),(0x443b9fc596ec0019f83,40,52),(0x25882713a8313a95baae,43,43),(0xd7bca1a87e2b783a7fe,43,50),(0x667b5f5cf4920921295,44,44),(0x4014d78225815ed6007,44,49),(0x52cbad7d5ad12a1d3aea,44,54),(0x22797601f885856b2a3,44,57),(0x620999a8e64fe114c8df,44,58),(0x4fff7080a3976853e42,46,46),(0xbb31767cedcb7dbd52b,46,49),(0x211ff5e033e7eab84ad0,46,54),(0x2a1d1e935bc170dfd690,46,56),(0x1a44a602941ba8e27dbd,48,48),(0x3b8ddba02a1697611f26,48,49),(0xdc729447a9db4518ea7,48,56),(0x2b22d26de16299ad7dff,48,58),(0x4e667522edca4f73fa6a,49,49),(0x12b91d1b6053d72b5d60,49,54),(0x460af15a07f936cd56b7,50,50),(0x907589bdde7541abc92,52,52),(0x4f67a069d3fcbace3046,52,53),(0x43338b3e874993b72321,53,53),(0x8479ec1c418df7a7d122,55,56),(0x984bd68562aa626e67c,56,56),(0x494f363cc51440d0023a,57,57),(0x83a34d05a15e8a1fe9cf,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14748 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14748

namespace W113Vega13.C00.N14752
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14752.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x38805,0x110101010002,[.raw 2 0x35dddff 8 0x139020135020104]⟩,⟨2,0x3cbe5,0x10110201100,[.raw 2 0x3dd7f5f 10 0x138020133020b020106]⟩,⟨2,0x25666,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x22656,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x1d17d,0x1000100111102,[.raw 2 0x1fdf55f 10 0x13a0139013506013202]⟩,⟨2,47600,0x1001012110001,[.raw 2 0x1f775fd 29 0xa390538053505341e330a30232d052b012810190e1802175019013102]⟩,⟨2,48479,0x110012000111,[.raw 2 0x35f7fd5 31 0x12d021e3a41360535193305310a30052f1e2e232b01270a240c180a127d1b]⟩,⟨2,4565,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013602]⟩,⟨2,5881,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14752.length) := [(5615,0,0),(11259,0,1),(11236,0,2),(11241,0,3),(11226,0,4),(11241,0,5),(11257,0,6),(11251,0,7),(11225,0,8),(11224,0,9),(11253,0,10),(11258,0,11),(11224,0,12),(5756,1,1),(11502,1,2),(11037,1,3),(11318,1,4),(11235,1,5),(11234,1,6),(11199,1,7),(11165,1,8),(11232,1,9),(11066,1,10),(11197,1,11),(11270,1,12),(0x15d74f,1,58),(5753,2,2),(11022,2,3),(11307,2,4),(11237,2,5),(11245,2,6),(11191,2,7),(11165,2,8),(11224,2,9),(11080,2,10),(11195,2,11),(11284,2,12),(5719,3,3),(11220,3,4),(11229,3,5),(11240,3,6),(11265,3,7),(11282,3,8),(11263,3,9),(11337,3,10),(11294,3,11),(11198,3,12),(0x4f077,3,29),(5626,4,4),(11270,4,5),(11225,4,6),(11268,4,7),(11210,4,8),(11239,4,9),(11148,4,10),(11214,4,11),(11241,4,12),(5630,5,5),(11222,5,6),(11242,5,7),(11230,5,8),(11237,5,9),(11221,5,10),(11200,5,11),(11267,5,12),(5617,6,6),(11234,6,7),(11234,6,8),(11247,6,9),(11250,6,10),(11243,6,11),(11227,6,12),(5631,7,7),(11226,7,8),(11229,7,9),(11251,7,10),(11240,7,11),(11259,7,12),(5653,8,8),(11243,8,9),(11293,8,10),(11247,8,11),(11211,8,12),(0x9c3ad,8,49),(5608,9,9),(11260,9,10),(11234,9,11),(11234,9,12),(5677,10,10),(11285,10,11),(11210,10,12),(5639,11,11),(11193,11,12),(0x4e769,11,29),(0x1b835,11,44),(47329,11,53),(0x3d9cef,11,58),(5650,12,12),(0x1c7b0,13,53),(97150,14,24),(0x4cdce,14,34),(80902,14,53),(81091,15,48),(38781,15,49),(0x74c39,15,53),(4825,16,48),(0x394ab,18,48),(0x1a9e4,19,48),(0x1d613,20,24),(0x4caa5,21,49),(41612,23,48),(82680,24,29),(0x12793c,24,34),(0x40de6,24,47),(0x4d6f1,24,48),(0x68fca,24,49),(51773,24,51),(0x3b7c1,24,53),(0xd37b4,24,57),(0x62953,24,58),(0x2fae3,26,48),(0xc2d02,26,53),(27375,26,58),(0x23788,27,48),(3767,27,49),(7889,28,48),(67102,29,46),(81150,29,50),(11863,29,52),(0x35f7a,29,53),(0x250ff,29,55),(0x90219,29,57),(0x5da76,30,48),(0x4db28,31,48),(28930,31,58),(0x41704,33,49),(0x3a884,34,44),(13638,34,45),(0xddeef,34,57),(0x11cad1,36,46),(0x2842ca,36,55),(0x186013,36,57),(18806,39,46),(45106,43,43),(0x889d8,43,56),(48226,43,59),(0x20d7c,44,49),(0x720d9,46,47),(0x3039a,46,49),(0xc6e6c,46,59),(0x3ee6b,47,53),(0xaae5c,47,56),(0xc6ccc,47,57),(0x116955,49,56),(0x47a2f,49,57),(0xcab01,49,58),(0x681b8,50,55),(0x16a94d,50,59),(0xaeded,52,53),(0x47de2,53,55),(0x15de25,53,57),(0x111303,53,59),(0xadc26,54,57),(0x8c57f,54,58),(0x19cac,54,59),(0x13f1ec,55,59),(0x13f60b,56,56),(0x12c087,56,59),(0x74db7,57,59),(0xb9aca,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(5231,![1,2,-1,4,3,-1,-1,1,-2,0,-3,3,-2]),(283,![8,17,-6,40,34,-11,-7,14,-22,-3,-29,28,-21]),(73,![2,-40,-39,30,-9,-2,0,6,9,2,24,8,-6])]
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
theorem conclusion : AffineWireTree.Solves t14752 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14752

namespace W113Vega13.C00.N14753
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14753
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14753.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3ad1d01e004c2de,0x1000102111100,[.raw 2 0x1fdf55f 29 0xa3b0f3a05380a350f33143105300f2e0f2d1424021908181e19013202]⟩,⟨2,0x79cd25db323b2c2,0x10110201100,[.raw 2 0x3dd7f5f 10 0x138020133020b020106]⟩,⟨2,0xb9edf0cf7b9cd52,0x110101010002,[.raw 2 0x35dddff 8 0x139020135020104]⟩,⟨2,0x19af8167abc726e,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x17f6f8d1f323080,0x1001012110001,[.raw 2 0x1f775fd 30 0x53b0f3905380f352d330a30052e372d052b02281e191818018219013102]⟩,⟨2,0x6f403a91fc5edaa,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x149c5e2866cc608,0x110110201100,[.raw 2 0x35d7f5f 10 0x138020b040133020104]⟩,⟨2,0x8a17ec7f2db7ae4,0x111012000011,[.raw 2 0x3577ff5 29 0x132020a3b0f3a05380a350f33143105300f2e0f2d1424021908181e19]⟩,⟨2,0x602954879889cbe,0x1001102111000,[.raw 2 0x1f5f57f 31 0x1e3a41360535193305310a30052f1e2e232b01270a240c180a127d1b012d02]⟩,⟨2,0x30429a9e24871c,0x110110201110,[.raw 2 0x35d7f57 10 0x138020b020106013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14753.length) := [(0x2f31155aa4100940,11,26),(0xeecda87ab367910,11,29),(0x52cf21ccc0c5fd2,11,55),(0x6e0c1fd3a081c,11,58),(0xdae7ac909d801c2,11,59),(0x433b7d2e31c67e0,14,48),(0x90e35e465629e04,14,53),(0x94e0ecb0e20e24a,15,53),(0x14e0a081fbb70ef4,16,34),(0x1c8bd38fb5664ea8,16,46),(0x7efd21da92040b4,16,56),(0x3e06c8b28bfc5c6,16,59),(0xb044b8617ad1590,18,48),(0x176dfa5488d1ef0,19,48),(0xb269f4ad7654cd8,19,58),(0x94a4bc9d0d168dc,20,56),(0x21f5bf85ca7d218,21,49),(0x1d13d6fed1eb1f4,23,49),(0x215e00b98c6957b0,24,34),(0x9aa9b31361c8368,24,43),(0x8ff8726f0749aae,24,47),(0x603f5d4be9e34f4,24,49),(0x4f64e136f914418,24,51),(0x82e6916af6f78d0,24,53),(0x5753ced620a646c,24,56),(0x19d39feb149fa542,24,57),(0x929f9a05f0807ba,24,58),(0x6ab6ab061bdd69c,24,59),(0x319362ceff4214,26,29),(0x6b38c790270bb12,26,50),(0x1e9ea984bd020b7c,26,58),(0x82a9489f493abc,29,31),(0x421384c0bc8394e0,29,36),(0xfa21258ce5fe8ae,29,44),(0x9cc2c8d465fe918,29,45),(0x2f13f609a57a8ae,29,50),(0x3a17e0647ef158a,29,59),(0x3e010246c034e48,32,47),(0xee98ccfd4b1bdee,32,49),(0x113141fddb7376e,33,47),(0x268c52581339d08,33,49),(0x109a2f142d1852a98,34,36),(0x8c3fdb5a46576,34,42),(0x7bb7f33c783f36ea,34,53),(0x11c9dc74727dc1c2,34,57),(0x716ec8771920fcea,36,46),(0x2dc49a8ced016a2e,36,48),(0x69c02104c784ec4a,36,55),(0x4403326ad31ad4e0,36,56),(0x342b0a0f231ade2a,36,57),(0x383a8dfe1df37ea8,36,59),(0x4691b36681f19f,39,46),(0x67c1c5850ad303,39,56),(0x9cd4a8a698a579,39,58),(0x1dce686e5eb94bc,39,59),(0x1fb59e70e56fa2b,42,49),(0x8e4ee3a393ee0e1,43,43),(0x8e4ee3a393ee0e1,43,56),(0x919ef2eca68c733,44,48),(0x5590902d2fabb1c,45,48),(0x4d9c1c6d3073efe9,46,47),(0x2885b2492b09202f,46,49),(0x1f01062fae2cf4e4,46,53),(0xb8040976563ab91,47,52),(0x1543da28daa31278,47,55),(0x42ea543141f25c8,47,57),(0x2357bbc8ca8a5ba,47,58),(0x445985f580f2a078,47,59),(0xdd6d08b07baa81e,48,48),(0x63b6b3599cb0a9,48,53),(0x43a757091fa2f0d9,48,58),(0x24407c488757d22,49,56),(0x2ef45ff9cb08b153,49,57),(0x67b47086c02f4828,49,58),(0x7167b664204eb5b,50,50),(0x7eb23bd2a6798a7,50,59),(0x747c72e33f71e45,52,52),(0x2565be92e88fa231,53,53),(0xedaa8a185cf0905,53,55),(0x2df8e14bf75a8bd8,53,57),(0x513a2db9a974655f,53,58),(0x6d5391bdc8b890b,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14753 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14753

namespace W113Vega13.C00.N14756
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14756
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14756.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x9196b9d3b162eb37cbe930b4,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13c021937232d012a01294624141f0e1b0a187811]⟩,⟨2,0x20ee3d0bb003f4701a9939c,0x1001010112000,[.raw 2 0x1f775ff 8 0x13c020131020004]⟩,⟨2,0x13d33ee32da51eba812ceec2,0x110101020001,[.raw 2 0x35ddffd 23 0x139020f3c05370531052c041a02180214020e14011413]⟩,⟨2,0x4d6421a5656ff5acf719e14,0x110101020011,[.raw 2 0x35ddff5 21 0x1390201040f3c0a37053505310a230818020e190f]⟩,⟨2,0x1bd08f66f992e25a2f8a235e,0x1000120111100,[.raw 2 0x1fdf55f 23 0xf3c0a37053505330531052d2824081802101913013202]⟩,⟨2,0x47f0d207f726724d8e2e454,0x1001010211000,[.raw 2 0x1f77d7f 33 0x13c021e3823377d337d311e2c072a3c24322302b6222021261f0c1d0c1901f01b]⟩,⟨2,0xa6fd0df4c425403e023c0288,0x120101010001,[.raw 2 0x37dddfd 19 0x139020a3c053705310a2302160614020e140f]⟩,⟨2,0x10d244c631e6dd2bd7e0ab14,0x10110201100,[.raw 2 0x3dd7f5f 10 0x138020133020b020106]⟩,⟨2,0x65ecc1a898a1c26670cc250,0x120101011000,[.raw 2 0x37ddd7f 10 0x13b02012b0222020206]⟩,⟨2,0x4cccbbd0cc6933950ce0030c,0x1001012110001,[.raw 2 0x1f775fd 19 0x53a0a33052d041902180217020f140f013102]⟩,⟨2,0x245c7c24b2ecaa55b4c83028,0x110101010002,[.raw 2 0x35dddff 8 0x139020135020104]⟩,⟨2,0x2cb0050e46d59de162a09e32,0x110102001110,[.raw 2 0x35dff57 19 0x13102053a0a33052d041902180217020f140f]⟩,⟨2,0x30770f44faea33aabbdb0cc,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x34055f3cc2caeb585d291be4,0x1102111000,[.raw 2 0x3f5f57f 8 0x13602012d020c04]⟩,⟨2,0x19f7bf71bac9a8f3c8178be,0x120100111100,[.raw 2 0x37df55f 23 0xf3b05390a3705350a31322202200618020e1913012b02]⟩,⟨2,0x139d81412ef9a4e0840d098,0x1001010101112,[.raw 2 0x1f77757 8 0x135020104013902]⟩,⟨2,0x17abade0dd607db8ac2dbbd6,0x1001101210001,[.raw 2 0x1f5ddfd 40 0xf3604dd335531732f0f2e0b2a03cc2412215c1d621834170614061305ee1b013c0131012d022208]⟩,⟨2,0x972df4b42490bedb9c94fac,0x1000102111100,[.raw 2 0x1fdf55f 23 0xf3c0a3705351e331e31052d2824081802101913013202]⟩,⟨2,0xf2424e0eb5ffae93806ac66,0x110101210010,[.raw 2 0x35dddf7 27 0x53b0a38053705310a300a240a22041d041902100a010f17013502]⟩,⟨2,0xc18a983e917c94c38c37af8,0x110121000011,[.raw 2 0x35ddff5 21 0x1320224040f3c0a37053505310a230818020e190f]⟩,⟨2,0xfffedf5338e3147777ba80a,0x1000110121000,[.raw 2 0x1fd777f 27 0x13c0224040a3a233705350f310f300a1d021b041a081806162815]⟩,⟨2,0x11d976df13cd42113ef1088e,0x1001010102101,[.raw 2 0x1f777dd 8 0x13502013b020104]⟩,⟨2,0x12c125023a1c35c6c36b8ca6,0x1001010102111,[.raw 2 0x1f777d5 8 0x135020104013b02]⟩,⟨2,0x39a45d578c9842a8f001728,0x110010201110,[.raw 2 0x35f7f57 40 0x13c0131012d0222080f3604dd335531732f0f2e0b2a03cc2412215c1d621834170614061305ee1b]⟩,⟨2,0x12d1a9482bd03c87a77a6b1e,0x10110201110,[.raw 2 0x3dd7f57 10 0x1380201040133020b04]⟩,⟨2,0x447232af6d2cd49b2d120aa,0x1001100112001,[.raw 2 0x1f5f5fd 10 0x12f02013c0131012d06]⟩,⟨2,0x1abc837f1067dc5f8ba5e5e2,0x110112001110,[.raw 2 0x35d7f57 23 0x53c053b0a31052d021f021b0219021802100f13013302]⟩,⟨2,0x38b916309a75c8535e7dac4,0x11010201111,[.raw 2 0x3d77f55 23 0xa380535053205310a23041d041a02160f110130022404]⟩,⟨2,0x1258a879d5f90442aef7c582,0x111021000011,[.raw 2 0x357dff5 23 0x132020f3c0a37053505330531052d2824081802101913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14756.length) := [(0x5fc0e09f198d11954b315a54,14,14),(0x1518c3b61f3f451d932a83d8,14,16),(0x6eceff09d610c52a8a31e988,14,58),(0x2f6c421d2af761ec724f3dcc,15,53),(0x11e94aa8f0cfc03055041254,16,16),(0x6bcfe12e83bbbb9dd7f57858,16,26),(0x296929be9249a11d806d7230,16,33),(0x2c200cdf91f73544c4e2e0a,17,44),(0x6a5140da865f0bc0ba74bc54,17,48),(0x377fea15473da01e3c3877a6,18,46),(0x3c7b46eade4ab9a18b96a5a2,18,48),(0x1a5b3bd86590767602a9725d4,18,55),(0x13a060210065e5ca338c8920,19,25),(0x1541ee04324f1cb19fb89204,19,26),(0x3acf8f4cd1f6e506f0af2cc,19,51),(0x9dee12b8485d6804147c69a,20,42),(0xc469ce83e6dc7acd87501b8,21,29),(0x11479d31486476750d7b76d2,21,47),(0x460586789682a33efd65c06e,21,58),(0xaa53abc1c72a30b49824a4c,24,24),(0x89d69c7cf9bd7752beb0eeba,24,44),(0x7ffccede7364f2d6da6904f0,24,48),(0x9a611fbb0ac19e44f2e592be,24,51),(0x1a163ae8abe4a10757c251bc,25,25),(0xf1193c94fd56674f8f793af8,26,48),(0xe9cc95cb1201b65358752d98,26,53),(0x64a670cc721f078364060004,27,48),(0x2d2003e9d68f21c0fb4a616c,29,32),(0x1577dc0a179e63cccdcefc2,29,41),(0x934ad2673590c4575d9397e6,29,44),(0x13d12bbb9a1bb288041ce65a,29,51),(0x3522d21ea526e209017eded8,30,58),(0x25c62cc78d580878dc4fc270,33,36),(0x7b773473501b6e95a397ee9e,33,46),(0x62a3f2414bde76a1712d7f38,33,57),(0x1f466eb8714087abca1de89a,34,38),(0x19a16519ae3f4866bd7cb0f8,34,39),(0xf8dd237565ef8e18cc98c14,34,42),(0x51cbbbb377be2cc08aa412dc,36,38),(0x9eef327c1f7bb3e2bb9b53a,36,39),(0x37c14bf81bdbb4e86066a378,36,40),(0x1b38709dec1be3de7167034d,38,47),(0x90c91d0bed02b877e0464b4,38,48),(0x1b0625f4b3d4c78ee406e9d9,38,49),(0x1132ef1c2933d89f577a59,39,42),(0xf9c21dd0bf843dee2d2c923,39,44),(0x18dd61284e3623ea94f2dc5c,39,49),(0x1ad4a8e172e8d60318237ff5,39,56),(0xa77d6a476778a76bb93cf22,39,58),(0x12ec3c60235be90471c6852b,40,53),(0xab61516f03d1a0afbd714c5,40,58),(0x2fe3c00cdd81acb901300a56,40,60),(0x1d740ed703b7e69ce1ec733,41,43),(0xbb30b27eae3f574e9dd0423,41,47),(0x2f65029a975d25ada5017a6d,41,48),(0x397701f652c8c2075459641,41,60),(0x11f6dc9b6568013d79a8873d,42,43),(0x572de9c36dbff50008dd3d0,42,49),(0x7a51a4a16063128e029e8b8,42,50),(0xd94ce3ae216bd0c8d226c4e,42,58),(0x7b740b49e6b71976d75a5ba,42,60),(0x41ed639921a5b7fc6be4dc03,43,43),(0x629d48cdb7ea3ed7efaf159,46,46)]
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
theorem conclusion : AffineWireTree.Solves t14756 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14756

namespace W113Vega13.C00.N14757
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14757
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14757.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x50c0f,0x10110201100,[.raw 2 0x3dd7f5f 10 0x138020133020b020106]⟩,⟨2,0x308b2,0x110101010002,[.raw 2 0x35dddff 8 0x139020135020104]⟩,⟨2,0x34dd5,0x1001102111000,[.raw 2 0x1f5f57f 29 0x1e3605350f331e310f30142f0f2e0f2b0a2406190a1804104119012d02]⟩,⟨2,36004,0x110102001110,[.raw 2 0x35dff57 19 0x13102053a0a33052d041902180217020f140f]⟩,⟨2,76400,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x22896,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14757.length) := [(1825,0,0),(3565,0,1),(2824,0,2),(4360,0,3),(3586,0,4),(3602,0,5),(2780,0,6),(3161,0,7),(2614,0,8),(2768,0,9),(3437,0,10),(3292,0,11),(3692,0,12),(1466,1,1),(2667,1,2),(4505,1,3),(3299,1,4),(3355,1,5),(2614,1,6),(3736,1,7),(2560,1,8),(2805,1,9),(4103,1,10),(3186,1,11),(3399,1,12),(0xedcb6,1,26),(0x1b43b,1,34),(0x118804,1,35),(0x5c1e7,1,44),(0x41c04c,1,48),(0x6c3cd,1,49),(0x31f8e8,1,53),(53469,1,58),(0x311bf2,1,59),(1545,2,2),(3019,2,3),(2740,2,4),(2980,2,5),(3639,2,6),(3974,2,7),(3051,2,8),(3714,2,9),(3722,2,10),(3049,2,11),(2993,2,12),(2580,3,3),(4417,3,4),(3835,3,5),(1973,3,6),(2457,3,7),(2942,3,8),(1919,3,9),(3128,3,10),(3245,3,11),(3854,3,12),(1709,4,4),(3273,4,5),(2643,4,6),(3702,4,7),(2842,4,8),(2696,4,9),(4019,4,10),(2918,4,11),(3193,4,12),(1692,5,5),(2615,5,6),(3226,5,7),(3372,5,8),(2986,5,9),(3855,5,10),(2972,5,11),(3161,5,12),(1892,6,6),(3970,6,7),(3828,6,8),(4082,6,9),(3563,6,10),(2980,6,11),(2497,6,12),(1523,7,7),(2895,7,8),(3730,7,9),(1941,7,10),(3822,7,11),(3433,7,12),(2150,8,8),(2832,8,9),(3402,8,10),(3488,8,11),(3418,8,12),(2296,9,9),(2914,9,10),(3526,9,11),(3071,9,12),(870,10,10),(4053,10,11),(4128,10,12),(1227,11,11),(2715,11,12),(20848,11,26),(0x131acc,11,48),(0x538b7,11,51),(0x61ccd,11,54),(0x3a373,11,56),(0x6629a,11,59),(1540,12,12),(0x22a8b,16,24),(0x29d41,16,26),(0x538e7,16,34),(0x3aa3e,16,49),(56989,16,51),(0x5e2bc,16,53),(73389,16,55),(0x2373b,16,56),(0x312c8,16,59),(14897,20,49),(0x4f4b0,22,24),(0x56247,22,36),(25531,24,28),(0x2720b,24,32),(0x123160,24,35),(0x318be,24,46),(0x30ba0,24,47),(0x7ec90,24,48),(0xb6417,24,49),(0x395bc,24,51),(97968,24,55),(0x8a3ef,24,57),(0x3c107,24,59),(0x1b83b,26,36),(0x34efb,26,47),(0x156bd9,29,36),(0x45002,29,49),(0x19928,29,58),(0x1ec437,34,36),(0x12fa20,34,43),(0xdbb9f,34,47),(0x4832f4,34,49),(0x129ed1,34,50),(0x1053c8,34,59),(0x189875,35,47),(0x200d0,36,46),(0x14e871,36,47),(0x119be4,36,48),(0x1eccda,36,49),(0x40cc55,36,59),(0x281a4f,43,49),(0x693a4,43,58),(0x3d51c,46,47),(0x59b64,46,49),(0x1b91a,46,53),(0x179189,47,48),(0x82f03,47,51),(0xd8e17,47,53),(0x841a6,47,55),(0xef93e,47,59),(0x13b0cb,48,50),(0xa7f0a,48,59),(0x201d34,49,55),(0x28b8a1,49,59),(0x67883,50,55),(0x32e50,50,59),(0xa2a07,52,52),(0x18a239,53,59),(0x4db11,54,59),(0x14f561,55,58),(0x77d4e,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(41314,![1,0,0,2,3,0,2,1,-2,-2,-4,3,0]),(266,![19,6,-18,40,2,14,-32,-10,-13,-13,22,-4,16]),(803,![28,0,40,-28,13,-13,-33,-5,19,13,-5,18,-27]),(1661,![6,-5,-13,10,-13,-10,-21,20,11,1,40,-31,-22]),(268,![24,33,-4,40,35,9,-25,-5,-13,-33,-10,-6,-6]),(88970,![2,0,2,-1,1,-4,-2,1,2,1,2,-2,0]),(393,![10,18,-3,40,23,-11,0,11,-25,-26,-5,0,24]),(1855,![9,40,20,-18,23,1,4,-20,16,-2,-36,-7,-7]),(1422,![4,3,12,-12,1,-5,4,19,-40,33,-13,6,-3])]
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
theorem conclusion : AffineWireTree.Solves t14757 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14757

namespace W113Vega13.C00.N14760
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14760
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14760.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x847b2e9a736f7c343a682c,0x110101010002,[.raw 2 0x35dddff 8 0x13902013b020304]⟩,⟨2,0x454a88848f2c0da61f8b4,0x110101011200,[.raw 2 0x35ddd7f 8 0x13c020304013b02]⟩,⟨2,0xbda39b4bde145264721f0,0x110101000112,[.raw 2 0x35ddfd7 10 0x13b0139013106013402]⟩,⟨2,0x2f416b38381374f6a7b45e,0x10110201100,[.raw 2 0x3dd7f5f 10 0x138020133020b020106]⟩,⟨2,0x26836a690f6920ca42a3f0,0x110101001210,[.raw 2 0x35ddf77 10 0x13102013c013b013406]⟩,⟨2,0x46bc40e680309d0400284,0x120101001110,[.raw 2 0x37ddf57 12 0x13102013c0134012b022208]⟩,⟨2,0x4052de1f186f6c7ffded2,0x1101201010011,[.raw 2 0x177ddf5 10 0x13d013b012e06013802]⟩,⟨2,0x322caf6bd7fd12f074bf62,0x1001010110201,[.raw 2 0x1f775fd 10 0x13c013b013406013102]⟩,⟨2,0x5887d562f25360a024b52,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x1d143dddb4def89108195a,0x1001012110001,[.raw 2 0x1f775fd 19 0x53a0a33052d041902180217020f140f013102]⟩,⟨2,0x1d8c9fb39203f98177e52,0x1001010111002,[.raw 2 0x1f7757f 10 0x13402013b0139013106]⟩,⟨2,0xa4db01b9f80da8f52041a,0x120100111100,[.raw 2 0x37df55f 10 0x13c0222020306012b02]⟩,⟨2,0x6371236409d160a711396,0x1021010110001,[.raw 2 0x1f775fd 12 0x13c0134012b022208013102]⟩,⟨2,0x5e6eefed8659927f5631a,0x110110201100,[.raw 2 0x35d7f5f 10 0x138020b040133020104]⟩,⟨2,0xabe2ae464fa19af34bc7c,0x1001102111000,[.raw 2 0x1f5f57f 29 0x1e3605350f331e310f30142f0f2e0f2b0a2406190a1804104119012d02]⟩,⟨2,0x27b2d709367dc6fd896e32,0x101201010011,[.raw 2 0x377ddf5 10 0x13d02013b0138012e06]⟩,⟨2,0x1042bd320735b677d7cfb0,0x110110201110,[.raw 2 0x35d7f57 10 0x138020b020106013302]⟩,⟨2,0x828c33890a2552ae43dde,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b02013c0222020306]⟩,⟨2,0xf5b153c2282f61e53c6c,0x1001010101112,[.raw 2 0x1f77757 8 0x13b020304013902]⟩,⟨2,0x2e35a9a2d78ee2f2a2f30,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14760.length) := [(0xf276a5c7a6a931fd9753a,1,39),(0xa1d63036088d2beba7b760,11,26),(0xbcd915eaaedc18daf3678,11,33),(0x2bfce50707a416a4945700,13,16),(0xfc8a9c487d21ae2b239076,13,53),(0x524a01b1eedf9b276c3a8c,13,59),(0xabeca6dc05204882b9e1bc,13,61),(0x2dc6cbf22367f887c9b38,14,29),(0x2272ff83aa8a9a6384b07a,14,49),(0x1af4b13930d144f2f2eadc,15,16),(0x54dac0e94eaff5ffb6e40,15,24),(0x163b797602b4762d318c10,15,36),(0xa99a84e0d62637dd0a102,15,46),(0x5eed70d470ac6c07963012,15,53),(0x679569ea9b4a95d7325f9c,16,55),(0x4bf2267ff4c0440cc0dd5e,18,46),(0x40713f1662c4516df335ee,18,61),(0x1f73782e547b07b10daf2c,19,48),(0x2613c353430b2dd513d8c2,20,58),(0x1f4ca6c14a2e94fd55e306,21,58),(0x61dfe4d4c9377f760c0d86,22,58),(0x43714229b103b133fc29d4,23,34),(0x3e48d4ca5fa21f226f81b4,23,48),(0x1d1ad4fb83d2a953651c38,24,28),(0x12c3ab06116ac07d767e90,24,29),(0x3797b874f2227ed9145118,24,34),(0x1d69d8f06b071ea270a8e,24,42),(0x7d2a925768b7561f5213fa,24,47),(0x1680dd216497bac44ec8d2,24,48),(0x6125e4926bc7c88863f858,24,51),(0xbf8b402a5af6369207c8f6,24,57),(0x4caeb1f2e874399a9db07c,24,60),(0x121c2d4769a834cbac46f8,25,48),(0x479866ca4e41d261a5d60e,25,61),(0x2da92898f428a57f417318,26,26),(0x1211e40bdfcbe477ea584b6,26,48),(0x64fa28b795d4a1c4f6d032,26,52),(0xf898c36cc278ace2178130,26,53),(0x8c633c20756dbb646474a,27,58),(0x1307a1a8fda7aad6ea9abc,28,61),(0x9981124d291d91d5245b44,29,36),(0x12c3299689d0071d941e2,29,42),(0x601cdfd73496624fb59df6,29,53),(0x6ca01eba480d2d4006f83a,29,61),(0x483f88a621c81ea1cea440,30,48),(0x13d13601cd74e39b7fef3a,31,46),(0x1a31ae38eaa5cb2c60d8a2,31,55),(0x5b00b5f4fcfee5cdd6a7bc,32,36),(0x253bb0d315abfd56f3a15c,32,49),(0xb64bd6c71d6008a72c146,33,46),(0xc4cb0388b18c20af15dae,33,49),(0x475e361d8c6cd13a629794,33,58),(0xd7397c00275898b0fa24a,36,38),(0x98b21c1ff9f07080c2952,36,40),(0xe65675329ac90979ee800,39,48),(0x3b5ea613ba4c95bd503f9,39,49),(0x17c53786ef4a7df1846ab8,39,56),(0x1060f7b2480711e652ca1f,40,58),(0xa3a56e662e8902c7addce,41,48),(0x6dbe094ca89a40ca15bc9,42,46),(0x2fc6665e8d097fd223a9,42,58),(0x8f489d25182cc3985b631,42,60),(0xc0dd2771973e11e011f347,43,43),(0x7c46243a45f870c921f46e,46,46),(0x4a503429dbf2d0559632cc,46,57),(0x8f88c242ce58450f2ea075,47,57),(0x3d05453dda64caf19eeaba,47,60),(0x5c0c8bcf39dc3f8bfd9bd,48,54),(0x9e18caa15b96c55d9c1e8f,48,61),(0x604dcb72f41b775bc631a7,53,55),(0x230026ed537a1b29ae35113,55,61),(0x9f9acd0c36930e165b4da5,57,57)]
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
theorem conclusion : AffineWireTree.Solves t14760 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14760

namespace W113Vega13.C00.N14761
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14761
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14761.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x69cfcb9f91958ecdc44,0x120101010001,[.raw 2 0x37dddfd 19 0x139020a3d053205310530021d041a04140f0f]⟩,⟨2,0x10af4f85426bce96260,0x110101000112,[.raw 2 0x35ddfd7 10 0x13b0139013106013402]⟩,⟨2,0x4eaa09bd18c803739bc,0x110101010002,[.raw 2 0x35dddff 8 0x13902013b020304]⟩,⟨2,0x2aada27b33a918eb92,0x120101001110,[.raw 2 0x37ddf57 31 0x13102553d143b0f3a233914340f33012928221c1d0a1a02190e18080d551b]⟩,⟨2,0x10a9a0aaac8b250dfcc,0x110102001110,[.raw 2 0x35dff57 19 0x13102053a0a33052d041902180217020f140f]⟩,⟨2,0x4985888c8a1527c41ee,0x110101001210,[.raw 2 0x35ddf77 21 0x13102053d0f3b053a0f3905370530041a06181411]⟩,⟨2,0x3efb477d6a660fad12c,0x10110201100,[.raw 2 0x3dd7f5f 10 0x138020133020b020106]⟩,⟨2,0x2be54071ca2cc653586,0x1020100111100,[.raw 2 0x1fdf55f 12 0x13d013c012f020108013202]⟩,⟨2,0x132ff24abde310454ee,0x1001010111002,[.raw 2 0x1f7757f 10 0x13402013b0139013106]⟩,⟨2,0x3017e1cdeea0d227e8,0x10110201110,[.raw 2 0x3dd7f57 10 0x1380201040133020b04]⟩,⟨2,0x1a357983e6b27f234be,0x110110201110,[.raw 2 0x35d7f57 10 0x138020b020106013302]⟩,⟨2,0x250d3198dcaa7377ffa,0x1001010110201,[.raw 2 0x1f775fd 21 0x53d0f3b053a0f3905370530041a06181411013102]⟩,⟨2,0x63828b283b66c7ba6,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x19ce3ef2d63301d8e4,0x1001012110001,[.raw 2 0x1f775fd 19 0x53a0a33052d041902180217020f140f013102]⟩,⟨2,0x1383468fcfae3902f2,0x121011000011,[.raw 2 0x3775ff5 12 0x13202013d013c012f020108]⟩,⟨2,0x1db0642d1ff2f4e2f16,0x1001102111000,[.raw 2 0x1f5f57f 32 0xa3d5a3605353733643123305a2f412e192b02271e241e19221801f51b012d02]⟩,⟨2,0x1a137c1379408c0980a,0x111012000001,[.raw 2 0x3577ffd 25 0x13a02053d0f331431052e052c1424041a021904181e011415]⟩,⟨2,0x64923d56c0e01dd3d8,0x110112001110,[.raw 2 0x35d7f57 8 0x131020704013302]⟩,⟨2,0x19f1fda17f0bf37ca28,0x101101210001,[.raw 2 0x375ddfd 29 0x53b0a3a05360534052f0f2c0a22021f041d021302121917013d020104]⟩,⟨2,0x12a6861abb9b26f2fa4,0x1001010101112,[.raw 2 0x1f77757 8 0x13b020304013902]⟩,⟨2,0x26a66dda42900b0440,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xd2ec86612f36fabab0,0x1021010101110,[.raw 2 0x1f77757 19 0xa3d053205310530021d041a04140f0f013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14761.length) := [(0x15d855e7f59511aef98,1,42),(0xedeeba7e995ef07e4ec,11,15),(0x1c86d656f8f5027de1f8,11,26),(0x23e2ffc375c89d4518c0,11,33),(0xce95fb8389bb0addc60,11,55),(0x567f3decf81f2e63bdc,13,36),(0x3cef917895e2016392,13,48),(0x90519f0145f25cc64,14,29),(0x3b51f02c112216280da,14,59),(0x8a7c8571c81dcd9e226,15,53),(0x11599c01f5767a29268,16,24),(0x41da76ec76bf80ea48,16,44),(0x17daddd26a39dc07e54,16,59),(0x851a334ae53277b7cda,16,61),(0x636358547b8e753c8a,18,46),(0x1fa3b5be6e17b11101c,18,48),(0x61cafb96383005215bc,18,52),(0x1a703831e13291cb7002,19,48),(0x55bde71fce307ddd91e,20,59),(0x33aed0f6edfa86f979a,22,53),(0x4a331d28e1f8b4b9b0c,22,58),(0x3000ab9b6b61a939bb4,24,28),(0x497df4673900b7e2798,24,29),(0x25928cba96aff42c3dc,24,32),(0x2d3ba78f6234b79e6,24,40),(0x39ed3b6ac03cafbb2a,24,41),(0x5ef608bc7840a6748e,24,42),(0x547289ef7fba96f227c,24,47),(0xfb64327eff9dd21b1f8,24,48),(0x1c58a9bc718b9dce7a0,24,56),(0x4d0f762893073141660,24,61),(0xaa0811f196c8728fd4,26,36),(0x734ef1cbcdcb94d37cc,26,48),(0xfe77d86422d17406bd2,26,53),(0x22fa1b65f0a0123c168,26,59),(0x12abfc26826c1ba39d6,28,58),(0x39b428be71a3d9f4114,29,31),(0x8cc4ba86bcd653d91d8,29,36),(0x7ef4866e12b6b92888,29,42),(0x527826658d679814cba,29,44),(0xb3286c8167ce9f4382e,31,48),(0x298d8871d9dc5d49fb0,31,55),(0xa79a74b0623942c77a,31,61),(0x119d8437b49fce1f60c0,32,36),(0x8b997477f12e128008c,32,47),(0x38c4d1eb197cacae626,32,49),(0xf874afb9533cc4d020c,33,36),(0x77e5bb2eb3fce2eca92,33,46),(0xe42366d7043df06b30,34,39),(0x4050150c7c5f414c51c,36,38),(0x25531280c96c2c9d02c,36,55),(0xe22d19340b18fd6413,38,49),(0x9a913fe3e7e5c77e01,39,48),(0x1b9e4189a25b40a92f5,39,49),(0x3d5256db5aa3c7f19a,39,54),(0x156204b10743cadb929,39,58),(0x2cc099f99c80603b2a6,39,61),(0xbd61cb3c1a5af5ff1e,40,58),(0x18ac2abe338e8df7ffb,42,49),(0xc867a44055cc944823,43,43),(0x11544b8438a2b569e081,46,47),(0x47c17fc492a8ed0b623,47,52),(0x1c22c052e919d3f0a690,47,61),(0x87547865c765535c6e0,53,55),(0x22b04070d1d280e2867,53,61),(0x11ab8b8e7ea3bf56cfd,54,54),(0x1e102a8d07bfa10d649,55,59),(0x156cb1bad23cb84b0275,58,58),(0xe71d9858563ac35628,59,59)]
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
theorem conclusion : AffineWireTree.Solves t14761 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14761

namespace W113Vega13.C00.N14762
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14762
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14762.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x8cea80da7b4f0365e0,0x110101010002,[.raw 2 0x35dddff 19 0x139021e3c1e3b1e35053101270a210c1a5a0f]⟩,⟨2,0x2414bf981f7e381e3a,0x110201010001,[.raw 2 0x35fddfd 29 0x13902283c283b373101271424021f0a1d061922180214021306106419]⟩,⟨2,0x21f3a6cdfc7bbd2de,0x110102010001,[.raw 2 0x35dfdfd 23 0x13902053c053514310530052d052b0a23041906180f13]⟩,⟨2,0x3327f168b955438f28,0x110101000112,[.raw 2 0x35ddfd7 10 0x13b0139013106013402]⟩,⟨2,0x13d0aca6bd3dfdde28,0x110102001110,[.raw 2 0x35dff57 19 0x13102053a0a33052d041902180217020f140f]⟩,⟨2,0x56ca5bcc7eba6780b8,0x10110201100,[.raw 2 0x3dd7f5f 23 0x138020f3c14371430021e021a02160a130212020d2d13]⟩,⟨2,0x521d18e5b4e705283c,0x1001012110001,[.raw 2 0x1f775fd 19 0x53a0a33052d041902180217020f140f013102]⟩,⟨2,0x204afdc5224f363608,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x2371d128a70c58ed5e,0x1001210101110,[.raw 2 0x1f77757 29 0x283c283b373101271424021f0a1d061922180214021306106419013902]⟩,⟨2,0x1ef5dd552afb6cfeea,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2ae8bc140aafa5c24a,0x1001102111000,[.raw 2 0x1f5f57f 32 0x143c3c3641332d310f2f372e052b01270a24081918180414061301961b012d02]⟩,⟨2,0x52967e9af7efff16a,0x1001010101112,[.raw 2 0x1f77757 19 0x1e3c1e3b1e35053101270a210c1a5a0f013902]⟩,⟨2,0x1de75a88b5fb7f05a,0x10110201110,[.raw 2 0x3dd7f57 24 0x1380201041e3c373b3c3937371e3573300128161201aa11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14762.length) := [(0x20304916b0b94ed4914,11,26),(0x18b21093fb2730aa48,11,33),(0x1efc3145666d5bb19c,13,14),(0x5f05c6763d0411224a,13,24),(0x37e51f6bda1717ab8,13,27),(0x52f6d966d1ffac341e,13,48),(0x5ab350893eb7e05672,13,49),(0x1b742951561bdd868ae,13,59),(0x11a41be9cc59f974146,13,60),(0x13f066ffaf8028e37c,14,16),(0x106ecd334c364b965e,14,24),(0x2327099c815785eef4,14,29),(0x25bf86bb2ce405064e,14,55),(0x4f62c0fc8b4434a8c,14,59),(0x6158cd97cb15d07e06,15,53),(0x4583dab290d12db8c,16,20),(0x26637cdd8cfef3a934,16,24),(0x7e70f8b8391a92c4,16,38),(0x31d9017f36c06638b6,16,43),(0x31d9017f36c06638b6,16,46),(0x9331cf1701d636b6bc,16,49),(0x31d9017f36c06638b6,16,56),(0x5eef18167a79645864,17,55),(0x5d30dbf353bae4b540,18,46),(0x7e70eae417f94c2312,19,24),(0x10162ff55d379398774,19,48),(0x457c69c8c9ecab505e,19,55),(0xadc9a2be6a0af24de,20,43),(0x609a403ff5ba5752b2,20,56),(0x26637cdd8cfef3a934,21,24),(0x3d09ce1794be81903c,22,36),(0x472a493b74c87d5acc,22,58),(0x430cf2e7094694782,24,26),(0x751e0020d9afd16ed4,24,32),(0x2ec1e41f84d956a1e,24,42),(0x3cda7ac3ef9be8b959,24,48),(0x3869854728871aeb45,24,55),(0x91773d6d1ab611ddfa,25,60),(0x18bedf869e492ef5c,26,26),(0xdf72f46f430dbfd748,26,48),(0xdb521602405c839040,26,60),(0x5a631ce8d9924aa4,27,29),(0x1c917a5dfd1e43b9c,27,58),(0xec822df8d4ee33730,29,29),(0x113ea43a88798e51590,29,36),(0xb214f3a280ebc6ac36,29,44),(0x1925c5ee549925d164,29,46),(0x1238f8fd4a4f88d9914,29,49),(0x3913676b370e19e7a4,29,57),(0xd8139e5edbab7639a8,30,48),(0x538900184538890cc,31,46),(0x11a56dcdec1e448b88,31,48),(0x14b2fa818f033e2ecde,31,55),(0x26cf2314af7c392fc,32,36),(0x83129ed56d9895339a,32,60),(0x1f6e3001916e3af58e,33,46),(0x16101852e730d995f6,34,42),(0x51f04d982da2baffc,36,38),(0x10da7883f136ff6374,36,40),(0x173215244b1ba0baa2,36,41),(0x979958996a4a345bc,38,60),(0x665ec4dab4dee3862,39,49),(0xb54ebb86b89ae2bc8,39,56),(0x8dcc19259dcb4b828,39,58),(0xe1d34aa3d5384a7a2,40,46),(0xd4c935b0f61fc06a3,40,58),(0x6b5c75a64ada5b2cb,40,60),(0xc2eddda8e2e8bb8cf,41,48),(0x12f03fbc2ab3f63bff,41,58),(0x73bcdff1c73613dee,42,56),(0x7c9e83be08e0ff8dc7,43,43),(0x2c47f1bed9893ab79,44,48),(0x4686cb00c5413538c0,52,52),(0xc36ebec5d33358d767,52,60),(0x3f846f82942e6ffd3d,53,56),(0x317fed81705bc30604,55,59),(0x44ba96f8d03a55ce97,56,56),(0x1907792cd4bb0a38f2b,57,57),(0xb8163f1fe213645834,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14762 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14762

namespace W113Vega13.C00.N14764
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14764
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14764.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x12ca93b5085dde,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013202]⟩,⟨2,0x1337050e5f2696,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x1a31c93bf4ac6e,0x10110201100,[.raw 2 0x3dd7f5f 10 0x138020133020b020106]⟩,⟨2,0x1279de0e2c37c,0x110012000111,[.raw 2 0x35f7fd5 29 0x12d020a39283623331931192f232e052b01270a2408190c1802136419]⟩,⟨2,0x4adc42351418a,0x1001012110001,[.raw 2 0x1f775fd 27 0x5380a3432330f320530052e282d012814240e1912185517013102]⟩,⟨2,0x9d7d8b3595b2a,0x110102001110,[.raw 2 0x35dff57 27 0x1310205380a3432330f320530052e282d012814240e1912185517]⟩,⟨2,0x51fa967806086,0x110101210001,[.raw 2 0x35dddfd 27 0xa3805340f3305300a2e142d052c1e241e22061d041c1e17013902]⟩,⟨2,0x6e13feec292fa,0x1001010201110,[.raw 2 0x1f77f57 27 0x139020a3805340f3305300a2e142d052c1e241e22061d041c1e17]⟩,⟨2,0x8af74e742b46a,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013a02]⟩,⟨2,0x2db1779dd3444,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,0xb132fc5aad8a,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14764.length) := [(0x12bb3bf184800a,13,52),(0xc666682f619bc,13,53),(0x1738898991909e,14,53),(0x103da4ae3dca48,14,56),(0x672b238045304,15,53),(0x1f85c358010eda,16,55),(0x2b0224eed418,17,36),(0x427c5a21a5426,18,58),(0x3c8a133478db2,20,51),(0x2e6a958f3a918,20,55),(0x5fa44fbcef1568,22,36),(0x23d25afc4484da,22,46),(0x13404bae9edbec,22,55),(0xcbd311f6d1cac,22,56),(0x84ad331d342d4,24,29),(0xe42fde261bd0a0,24,34),(0x8181057d590f8,24,36),(0x375a047539d4,24,42),(0x3a01e7f284fd6c,24,43),(0x6b404c842a54,24,46),(0x2e249a91fd8b02,24,47),(0x4f8f09ca21b594,24,49),(0x24e44837d20dce,24,50),(0x374ce52e91e140,24,51),(0x1a346f7444cc76,24,53),(0xd45d08d3681c,25,29),(0x278fa3ec0f5aa4,25,48),(0x4d37c921ee95c,25,55),(0x13709859d08836,25,58),(0x54ad0d51ffc10,27,29),(0x51c042fc765f4,29,29),(0x87a5d64133a30,29,31),(0xcede10db2988,29,44),(0x248f4b11d7223c,29,45),(0x196e9ceda84ad2,29,50),(0x10960a6a360130,29,51),(0x328836244e3f58,29,52),(0x1acabbf05c01c0,29,53),(0xfb6ae9d6b193c,29,54),(0xa059c1c56891c,31,46),(0x3aaee950e1de8,31,48),(0xb1429e0074120,33,46),(0x10e0d9d6224128,33,58),(0x853fe54019b44c,36,47),(0x864e8e003a25b0,36,48),(0x21d2af6f843c9a,36,49),(0x7b23279d8e2c14,36,51),(0x86f322597a24b6,36,55),(0xa6b3d1ab774692,36,57),(0x44b28ca08f272,36,58),(0x3052c797ccf6,38,46),(0x1259ed7756de4,40,53),(0xd8ddd75b90a3,43,46),(0x4e9e78505ca930,43,55),(0x18b006f994adb3,43,56),(0x102c9fa02a1611,44,48),(0x33bef82749fd7e,44,49),(0x804083a4e6b1b,45,52),(0x8b3b0b4b4993d8,45,53),(0x373d2a3d6975c2,46,46),(0x7822eb91378cc4,46,56),(0x3ce6027c6e5734,47,51),(0x26b3ccbb0aea67,47,55),(0x1344c3f952165,47,58),(0x10ad707172ff57,48,54),(0xf6418e49b2efc,49,49),(0x1f50b4b33f8edc,49,51),(0x3e25af6a096e88,49,55),(0x190bcda23480e3,49,56),(0x2ca15583dff0c9,49,58),(0x1b22f52fa6665e,50,52),(0x234bbe4341e6e9,51,51),(0x266fbc3e2c858b,51,57),(0x453258b4515bdd,51,58),(0x5e9e033026b4e,52,52),(0xa3e1619e8f877c,52,53),(0x17d72922391d10,54,58),(0x23dc2a6ccd6c2,55,57),(0x89fe037c0f2703,56,56),(0x9f63895b342190,57,57),(0x8e09e5e71ef3dd,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14764 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14764

namespace W113Vega13.C00.N14765
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14765
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14765.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,92633,0x1120100111100,[.raw 2 0x17df55f 27 0x5380f3705350a31052f192e052c3c220618040e0a0c1e17013a02]⟩,⟨2,0x2eb77,0x10110201100,[.raw 2 0x3dd7f5f 10 0x138020133020b020106]⟩,⟨2,0x3ae9f,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x3bbe9,0x11012000011,[.raw 2 0x3d77ff5 21 0x13a020f350a31142e142c041a0219021302101911]⟩,⟨2,29493,0x1001010201110,[.raw 2 0x1f77f57 27 0x139020a3805340f3305300a2e142d052c1e241e22061d041c1e17]⟩,⟨2,0x1fc0a,0x110101210001,[.raw 2 0x35dddfd 27 0xa3805340f3305300a2e142d052c1e241e22061d041c1e17013902]⟩,⟨2,17137,0x1001102111000,[.raw 2 0x1f5f57f 29 0xa39283623331931192f232e052b01270a2408190c1802136419012d02]⟩,⟨2,53304,0x1001010201101,[.raw 2 0x1f77f5d 14 0x13502013a012e012c022202010a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14765.length) := [(6142,0,0),(9650,0,1),(10928,0,2),(10111,0,3),(10637,0,4),(9853,0,5),(10171,0,6),(11773,0,7),(9909,0,8),(10726,0,9),(10240,0,10),(10593,0,11),(11767,0,12),(5832,1,1),(10750,1,2),(11571,1,3),(11279,1,4),(10865,1,5),(10225,1,6),(9705,1,7),(10535,1,8),(10072,1,9),(9930,1,10),(10535,1,11),(10841,1,12),(5241,2,2),(9417,2,3),(10565,2,4),(10499,2,5),(10939,2,6),(10359,2,7),(10464,2,8),(11281,2,9),(9830,2,10),(10375,2,11),(10375,2,12),(5426,3,3),(9550,3,4),(8924,3,5),(10962,3,6),(10922,3,7),(12111,3,8),(11446,3,9),(10925,3,10),(10166,3,11),(9482,3,12),(5316,4,4),(10495,4,5),(10677,4,6),(10566,4,7),(10319,4,8),(11376,4,9),(9557,4,10),(10746,4,11),(10432,4,12),(5766,5,5),(11094,5,6),(9686,5,7),(10186,5,8),(11175,5,9),(9949,5,10),(10696,5,11),(9528,5,12),(5112,6,6),(10312,6,7),(10041,6,8),(9788,6,9),(10787,6,10),(10488,6,11),(10834,6,12),(5630,7,7),(10707,7,8),(10452,7,9),(10753,7,10),(10460,7,11),(11144,7,12),(5436,8,8),(9621,8,9),(11409,8,10),(10430,8,11),(10721,8,12),(4724,9,9),(10382,9,10),(10801,9,11),(11692,9,12),(5867,10,10),(10093,10,11),(9767,10,12),(5479,11,11),(10324,11,12),(0x48eb8,11,29),(0xa8219,11,47),(0x10aa29,11,48),(0x666b8,11,51),(0x9c141,11,55),(0x115734,11,58),(5400,12,12),(0xd2dfc,12,44),(0xc1acb,12,56),(0x31e6b,13,53),(76313,14,46),(0x2c4dc,14,52),(37729,14,55),(28713,14,56),(4411,14,58),(0xdeafa,22,36),(37973,22,46),(0x1a6167,24,34),(0x452d3,24,36),(0x36e2c,24,43),(0xdc030,24,47),(0xb5ec3,24,48),(0xefef3,24,49),(73371,24,51),(0x3f2e5,24,55),(0x2cc28,24,58),(38065,25,53),(36870,26,34),(0x73b45,26,53),(53994,29,29),(0x2cb99,29,34),(0x1de25a,29,36),(3189,29,44),(0x95af5,29,45),(0x5b901,29,48),(0xbff7a,29,52),(0x308eb,29,53),(0x799c9,29,55),(0x36214,31,34),(0x5a520,33,34),(0x1d148a,34,36),(0x1d6322,34,46),(0x24a9d,34,57),(0x3372c,34,58),(0x523c3d,36,46),(0x2bc8b9,36,47),(0x4930fd,36,48),(0x3b5061,36,49),(0x22e21f,36,53),(0x4838fd,36,55),(0x1dbc2f,36,56),(0x1d9fb8,36,57),(0x18bc6,44,48),(0x1a831,45,46),(0x140c39,46,49),(0x7fd38,46,53),(0x1ab074,46,55),(0xa8a73,46,56),(0x12a31f,46,57),(0xf5bb6,46,58),(0x1bc2fb,47,48),(49297,47,52),(0xe1a50,47,55),(0xc899d,48,48),(0x1ad46c,48,49),(0x6d66c,48,53),(0x20c733,48,55),(0x13f7c8,48,57),(92498,49,52),(0x1ababc,49,55),(0xae129,49,56),(0x21c30,49,57),(0xacea6,52,53),(0x13d312,53,55),(0x59611,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(19,![2,-40,8,-26,-28,18,16,-14,0,-11,40,-31,-3]),(712,![40,-34,-6,-14,-5,-16,-11,39,-6,11,4,29,12]),(530,![25,6,-24,-33,-3,-13,29,-18,30,40,-32,-20,-16]),(328,![38,-16,3,27,40,-13,0,-24,8,-19,-1,-28,27]),(216,![7,-6,22,-35,23,40,0,-16,-37,1,-32,11,12]),(2955,![10,-40,-3,-9,-16,3,5,13,-6,-10,27,-4,-11]),(1302,![40,-6,7,-1,9,-23,-1,15,-2,6,-11,-14,29]),(539,![3,20,-25,-28,-25,-36,19,14,30,40,3,-6,-32]),(0x6e9c7,![0,3,4,-1,-3,1,-2,3,-1,-1,0,-2,-2])]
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
theorem conclusion : AffineWireTree.Solves t14765 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14765

namespace W113Vega13.C00.N14767
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14767
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14767.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3eaea,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013202]⟩,⟨2,0x27576,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,95812,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,57972,0x111021000011,[.raw 2 0x357dff5 8 0x132020138022404]⟩,⟨2,96032,0x1001020111100,[.raw 2 0x1f7f55f 8 0x138020132022404]⟩,⟨2,0x1f66e,0x1001012110001,[.raw 2 0x1f775fd 27 0xf370a360a342333232d0a24021d04190618040f040d2d17013102]⟩,⟨2,0x23dbd,0x100102111100,[.raw 2 0x37df55f 10 0x1340131012c06012b02]⟩,⟨2,2688,0x110102001110,[.raw 2 0x35dff57 27 0x131020f370a360a342333232d0a24021d04190618040f040d2d17]⟩,⟨2,54111,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14767.length) := [(3868,0,0),(7639,0,1),(7474,0,2),(7546,0,3),(7464,0,4),(7618,0,5),(7644,0,6),(7751,0,7),(7590,0,8),(7671,0,9),(7768,0,10),(7792,0,11),(7701,0,12),(3774,1,1),(7611,1,2),(7701,1,3),(7657,1,4),(7615,1,5),(7669,1,6),(7628,1,7),(7715,1,8),(7712,1,9),(7595,1,10),(7633,1,11),(7504,1,12),(29533,1,49),(4279,2,2),(8148,2,3),(8596,2,4),(7632,2,5),(7574,2,6),(7177,2,7),(7839,2,8),(7594,2,9),(6956,2,10),(6988,2,11),(7499,2,12),(3946,3,3),(8188,3,4),(7664,3,5),(7592,3,6),(7393,3,7),(7709,3,8),(7566,3,9),(7298,3,10),(7288,3,11),(7649,3,12),(4339,4,4),(7628,4,5),(7574,4,6),(7133,4,7),(7819,4,8),(7592,4,9),(6954,4,10),(6934,4,11),(7569,4,12),(0x75315,4,34),(0xabf02,4,48),(0x2d0ad9,4,49),(0x140370,4,51),(3842,5,5),(7613,5,6),(7666,5,7),(7649,5,8),(7651,5,9),(7659,5,10),(7635,5,11),(7640,5,12),(3853,6,6),(7642,6,7),(7644,6,8),(7648,6,9),(7699,6,10),(7715,6,11),(7610,6,12),(3944,7,7),(7550,7,8),(7685,7,9),(7979,7,10),(7953,7,11),(7712,7,12),(0xedd9e,7,51),(3833,8,8),(7585,8,9),(7550,8,10),(7528,8,11),(7674,8,12),(3807,9,9),(7695,9,10),(7677,9,11),(7739,9,12),(4047,10,10),(8110,10,11),(7653,10,12),(4086,11,11),(7687,11,12),(3783,12,12),(0x28700,12,35),(0x1cb3ee,12,45),(0x1faf4,12,50),(0x6a2eb,12,52),(1515,12,56),(0x44f28,13,51),(22096,13,53),(0xb1294,15,34),(91519,15,51),(0x87d3e,20,34),(69958,21,55),(0x1d0fd,22,48),(0x1a3c57,24,34),(0xf3b59,24,36),(0x583e2,24,46),(0x2c111,24,47),(0x8e7f8,24,51),(0x41537,24,53),(0xecebb,24,55),(0x9f071,25,34),(0x82330,26,34),(0x8266b,26,46),(8842,26,47),(0x23c4c,26,48),(0x18792,26,53),(0xb25ba,29,36),(94371,29,46),(26575,29,48),(0x74b0e,29,51),(0x1f34e,29,53),(0x3e0e9,29,55),(0xb5c00,32,36),(0x28d1c,32,55),(0x1ab8ca,33,34),(0x49978,33,46),(17420,34,41),(0x162da1,34,44),(0xf40ab,34,46),(0xd676a,34,51),(0x148081,34,54),(0x228c91,34,56),(0x103d9d,35,48),(0x1e288,36,46),(0x22cfb7,36,49),(0x79b4c,36,51),(0x4f2fc,36,53),(0x92ee8,36,56),(0x9beb4,43,48),(40580,43,55),(0x1543e1,44,49),(0xbb807,44,51),(56177,44,55),(0xaa76e,45,49),(0x171404,45,53),(0x2100ee,45,55),(0xaf3e5,46,46),(36439,46,47),(0x62a6e,46,48),(0x56d91,46,54),(13287,47,47),(0xb2040,47,52),(0x69c0d,47,56),(0x3ba2b,48,54),(2428,48,56),(0x9441a,49,49),(0xaa028,49,54),(0xa79fa,49,56),(0x783e6,51,55),(0x2d141,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(34820,![3,0,0,1,0,-2,-2,0,0,1,-2,4,2]),(4314,![1,-4,-2,-1,-4,1,1,1,0,0,2,1,-1]),(310,![1,-39,4,26,19,-4,-4,-7,23,24,-30,-15,-40]),(88821,![3,-2,-2,-1,2,0,0,1,1,-1,-1,-4,3]),(63823,![4,-4,2,0,0,-1,-1,0,1,0,-1,3,0]),(2007,![7,1,-37,-21,-40,2,2,19,-8,1,28,27,6]),(23791,![4,2,-2,2,3,-2,-2,1,-2,-1,3,-2,3])]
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
theorem conclusion : AffineWireTree.Solves t14767 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14767

namespace W113Vega13.C00.N14768
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14768.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2aca3861d240,0x110201010011,[.raw 2 0x35fddf5 23 0x13802040405380a370a350531052c06180214020e1911]⟩,⟨2,0x1571edb4b21e,0x110101000012,[.raw 2 0x35ddff7 8 0x138020135020404]⟩,⟨2,0x27e9b7221e92,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x363d29305df4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x2012ead412c4,0x1001010111102,[.raw 2 0x1f7755f 8 0x135020404013802]⟩,⟨2,0x1560e4e4d9fa,0x110101010012,[.raw 2 0x35dddf7 8 0x138020404013502]⟩,⟨2,0x1b1555b8228,0x1001012110001,[.raw 2 0x1f775fd 27 0xf370a360a342333232d0a24021d04190618040f040d2d17013102]⟩,⟨2,0x63c37bffbec,0x100102111100,[.raw 2 0x37df55f 10 0x1340131012c06012b02]⟩,⟨2,0x1bc333671ff8,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14768.length) := [(0x620cbff62e70,1,53),(0x4f434b29c9e8,3,26),(0x338a4c349e00,4,29),(0x132de3f032590,4,53),(0x262d4b2e6d00c,4,56),(0x8368c554a18,10,15),(0xaf5868ff0f08,10,24),(0x6d292b943178,10,43),(0x4a37bf5d5ff3e,10,55),(0x21a0528050e8,11,52),(0x2e5f7deb5fc,13,13),(0xc6cc2769b84,13,22),(0x3e5a2d7fd738,13,34),(0x7c35bbd34ec,13,46),(0x5d3232b24712,13,48),(0x6671756bf4c,13,50),(0xf81ae82d324,13,56),(0x2b9801605c54,14,24),(0x6ba965058d66,14,45),(0xced7e5a4aec,14,46),(0x18736ca641d4,14,55),(0x582f34b2ea6,15,46),(0x45a1cb652ffe,15,50),(0x7c67bb543c16,15,53),(0x125ec2bdb328,16,22),(0x2141a7097dba,16,46),(0x385bba266c24,16,49),(0x8e2dc25fdc54,18,35),(0x4e0f6557f482,18,45),(0x211bdb045b10,18,46),(0x9761c3e3cc10,19,35),(0x15d508b73d18,20,48),(0xe8a3f2429c8,22,25),(0xc162cacd31d0,22,35),(0xd471843dee36,22,45),(0x165a91b17194,23,46),(0x826798cc09c,23,48),(0x104cf3198138,24,34),(0x51f8d4cf796,24,38),(0xe4a7423507cc,24,48),(0xc1210c1c752,24,50),(0x4587239a9d28,24,53),(0x132c0b86c37f0,24,55),(0x4087126de30,25,29),(0x1723b2bce494,25,46),(0x1a9b72d9975c,25,49),(0x5481ef0b9a62,25,50),(0x65611e211116,25,53),(0x5f8535bc2dec,26,35),(0x961144881ec2,26,46),(0x6a47cb08f638,26,48),(0x5a5d322687c2,26,52),(0x6d8f02f77d4,27,48),(0x341ef58ef7ae,28,45),(0x247728dbd828,29,34),(0x5cbad5f3f9c,29,44),(0x6d3f11745e88,29,48),(0x4ff0e6de8024,29,52),(0xf9dff6952448,29,56),(0x14ef49728da8,31,45),(0x25d603f84f24,32,32),(0x30e6d94c83a8,32,34),(0x1752c11ba4f6,32,44),(0x13ab4acb06fc,32,55),(0x921fff91d08c,33,35),(0x4f40efc1f686,33,46),(0x214495ee74f6,33,52),(0x3d7a718a72c,35,39),(0xc7ea9813e28c,36,49),(0xc3fc3894347,39,45),(0x7d7302c2fb5,39,48),(0x3d04048309e,40,46),(0x3f19664d7fd,40,48),(0x100b482af5f,41,48),(0x674d32bd44a,42,46),(0x4d28faa9490b,46,46),(0x3859599eb598,48,55),(0x5bdef164f722,49,52),(0x27c178fcd10c,49,55),(0xec71c8f75365,50,55)]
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
theorem conclusion : AffineWireTree.Solves t14768 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14768

namespace W113Vega13.C00.N14772
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14772
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14772.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x1ee58efa688d6b6f0bc0aa,0x110101020011,[.raw 2 0x35ddff5 12 0x13902010401380134013106]⟩,⟨2,0x7a3d0113119f7910f70a0,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x33e71d982664359c714324,0x1001012110001,[.raw 2 0x1f775fd 27 0xa390a380535053405330530052d052b021e041904171e17013102]⟩,⟨2,0x64a1ec0c8f967fad38a29a,0x1001020111001,[.raw 2 0x1f7f57d 12 0x13402013801320131022408]⟩,⟨2,0x127cf7a6e56a4127d31bd2,0x110101020001,[.raw 2 0x35ddffd 12 0x13902013801340131020108]⟩,⟨2,0x4120c7d18b1af28d315f2e,0x1001010121110,[.raw 2 0x1f77757 12 0x13801340131020108013902]⟩,⟨2,0x1cd3d6479d6c85994c822,0x1001010121100,[.raw 2 0x1f7775f 12 0x13801340131060139020104]⟩,⟨2,0x52c941acbabb7f0ddae7ca,0x110102001110,[.raw 2 0x35dff57 27 0x131020a390a380535053405330530052d052b021e041904171e17]⟩,⟨2,0x907d333d94c97668e647a6,0x120101010001,[.raw 2 0x37dddfd 14 0x13902013801340231012b02220a]⟩,⟨2,0x39ee46e32e047ac8858fd8,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x42cc1c932682e32c446cbe,0x110121000011,[.raw 2 0x35ddff5 12 0x13202240401380134013106]⟩,⟨2,0x8e5345464dc51a95eba62,0x110101020110,[.raw 2 0x35ddfd7 12 0x13901380131020108013402]⟩,⟨2,0x325b088f38d8a2dce72884,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13801340131022408013202]⟩,⟨2,0x8393b788709aa6b0ae0fc,0x111201001011,[.raw 2 0x357df75 12 0x1320131012f060138022404]⟩,⟨2,0x30af706548481999dcae0,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x133020131020704]⟩,⟨2,0x4831e8625e37259bed320,0x110110201110,[.raw 2 0x35d7f57 10 0x1310222020706013302]⟩,⟨2,0xc3d4132098f136998d4e2,0x110112001110,[.raw 2 0x35d7f57 8 0x131020704013302]⟩,⟨2,0x12c337a4d7240f29e33c5e,0x110101001201,[.raw 2 0x35ddf7d 12 0x13901350131060138020104]⟩,⟨2,0x27e0a8a8d5ae2afcf2d024,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1330201310222020706]⟩,⟨2,0x1295d2a7807d5b154cafb6,0x1000102111100,[.raw 2 0x1fdf55f 14 0x13801340133023102240a013202]⟩,⟨2,0x7d5ef568167d299d4cf50,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0x11eed66576788352768b96,0x1021010100110,[.raw 2 0x1f777d7 16 0x1380131012b02220801390134013106]⟩,⟨2,0x201c2c36f001ee1ca467b4,0x1021010101110,[.raw 2 0x1f77757 14 0x13801340231012b02220a013902]⟩,⟨2,0x8e9bddf7fcf1a64614ad2,0x2011010000111,[.raw 2 0x3d77fd5 12 0x13702013401310130022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14772.length) := [(0x7d6d21700787cf9c807d94,13,53),(0xda5bb5d34914007d5b564,13,54),(0x337bd5f566930bd8b6a032,14,50),(0x10df8378d6dcb30c8c942a,14,54),(0xe7b9613bebde9a597cc2a,15,47),(0x45756056c3f550c74bbd90,15,53),(0x21b928a3c9b8188c758f8c,16,49),(0x3e481755bdb3fa3d0227ee,16,54),(0xb7c4b69f2cbe67effd2054,18,46),(0xa0ba1bd7a68e1ab65c4f8c,18,56),(0xcb82d837bf9b232daedac,19,29),(0x485b6ffbdee7cf7a8eaee8,19,54),(0x6cbe9bd0134ab976d457ea,19,56),(0x1d03a15120802daa108d2c,20,24),(0x288885c1efc2f65076211c,20,36),(0x1d5f5b8658572b2cbc2a4,21,48),(0x3966a8e4a113c43b9a934,22,53),(0xa352d06f42844a19275dc0,22,54),(0x15c5bd52f8089d7c2ca05a,23,56),(0x1330055fcc7e640ec054cc,24,24),(0x6bd86381cedaaa708d861c,24,34),(0x1d00b26561dc47ed259b5a,24,47),(0xfd919c53876de03e70d14,25,25),(0x31012bb2000c47b0513dbc,25,29),(0x49a561123a69f6c2022ef6,25,51),(0x117df5a33a026782beaeb98,26,34),(0x11465dc30ee28c07876e38c,26,48),(0x18f7dab52853a50fa07bacc,26,54),(0x25be3d3b68f7ccbbec75bc,28,46),(0x2e6e07e965229111646f24,29,29),(0x4fea4e32a25751ab2e1b50,29,44),(0x691a741abef7caadaf492,29,54),(0x669c508ea15f39c3cff32a,29,57),(0x16b75e89fb6c9f56b112f0,31,34),(0xe6e803fd3e9b7756c92fc,31,48),(0xb241c2af39d1ae814142c6,32,47),(0x5d8b0789e66707ecc5cf0e,32,49),(0xbb9121d0048805ae546346,33,46),(0x127385d643f4c9d968ffeee,33,48),(0x1692cebf560661b98f35ad2,33,49),(0xe80621319f7a2c84c078ec,33,54),(0x51e4714394183dd1a07fdc,34,38),(0x17218e53736c5106746616,34,39),(0x1ad6cefd2f07eff3ee9bbe,34,42),(0x72fb6495754ada218f572e,36,38),(0xdc766c8b0b1b81dbb59e4,38,53),(0x1e75fcd19445e0b18925a,39,39),(0x11308e264d23ca93686fb2,39,49),(0x167ad90ea8a0f2f6e5949f,39,50),(0x3b4387bda285623c6a37,39,54),(0x2df87ada503deca935792d,39,56),(0x3b393129483c9dbc0e445,39,57),(0x4700a349f453e85413966,40,43),(0x83242f699b028bb8e8e08,40,46),(0xf72ebb3455a1407a5c09a,40,50),(0xb0ac4fd20108d554784a3,40,52),(0x10dd7ac477ac59be1c090,40,56),(0x19e01d0192c25857fbe06d,40,57),(0x2f68395d4b7f661d9adb76,41,48),(0xc035dc437c7b6a7db4217,41,55),(0x15cfaf9c77a74d173c6f54,42,43),(0xdd6d0a748adab525928,42,46),(0x8cfea12f158ce82f75709,42,48),(0x222baa70a729da7867f9f1,42,49),(0x127e521c84d316e652f4fa,42,50),(0x36141ad061560fbd80960,42,56),(0x7400abb6bb6a68a5bd8ddb,43,43),(0x23646a3c6810678529b3224,47,56)]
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
theorem conclusion : AffineWireTree.Solves t14772 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14772

namespace W113Vega13.C00.N14774
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14774
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14774.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x141255a2ce7c7feda690a6,0x1001012110001,[.raw 2 0x1f775fd 27 0xf380a340f330a3205300a2d052b14240220021906172817013102]⟩,⟨2,0x719d01026ef9faf2536fc,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0xb3506680e17488692a21e,0x1001010200110,[.raw 2 0x1f77fd7 19 0x13a020534052e052d1e2414230221081c190f]⟩,⟨2,0xf181df75f25d7dbc43c26,0x1001020111001,[.raw 2 0x1f7f57d 12 0x13402013801320131022408]⟩,⟨2,0x463218bbd91f2b278a858,0x1001010110200,[.raw 2 0x1f775ff 23 0x13802053605350a331431052f0a220221061f021d1913]⟩,⟨2,0x49f7fa5c21223927e874c,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13801340131022408013202]⟩,⟨2,0x21eb6887441f35035e2c64,0x2001010100110,[.raw 2 0x3f777d7 21 0x13a020a3605340a330a2f142e0220061f021d1911]⟩,⟨2,0x10db2b82184b14b3e5a96,0x2110101000110,[.raw 2 0x35ddfd7 12 0x13701310130022408013402]⟩,⟨2,0xcfb4e23e781bbfd8d5e86,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380131012f06013202]⟩,⟨2,0x9acecece37997e7668408,0x111021000011,[.raw 2 0x357dff5 12 0x13202013801340131022408]⟩,⟨2,0x416b9532946ce42fdc08a,0x110101001210,[.raw 2 0x35ddf77 10 0x131020138012f012d06]⟩,⟨2,0xd4eb73c625a240077c6b4,0x110102001110,[.raw 2 0x35dff57 27 0x131020f380a340f330a3205300a2d052b14240220021906172817]⟩,⟨2,0x95d41a6a6e5410f593be0,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x3990ef4c766c213472068,0x110101211001,[.raw 2 0x35ddd7d 19 0x534052e052d1e2414230221081c190f013a02]⟩,⟨2,0x40f629d5b50ba9db913d0,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1370201340131012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14774.length) := [(0x5cfaf6aca05fa2cd10c8c,13,29),(0x37b24c71b842f675181b40,13,34),(0x5ddc4fd156d1b2c8405ac,13,47),(0x3be2a0aca23c0e8bfc69d8,13,48),(0x2a60f4577c395ca666023a,15,47),(0x12d8f59e3a8a5c8e2b08fc,15,51),(0xac21198b8ab020f91e7ea,15,53),(0x2a962a56937b558f3681f4,16,56),(0x39b7b983efcd96d4d4da8,17,46),(0x10fab0f7a9ea2ab85e3690,18,56),(0x12915646c3779aab1c660c,21,46),(0xa7dd97dde73afb2a1174,22,44),(0x832a217298641cef2a824,22,46),(0x1115146c098ea165c757b4,22,54),(0x34176212dbb36d06154f74,22,56),(0x3050c87a5442591df2292c,24,35),(0x52c601b8293fe292f04820,24,47),(0x2af2bf52d1028eb2495a4,24,51),(0xc18cd5d61a600069a3410,25,29),(0x40b5daf8222f7aa5daed6,25,46),(0x19d94913020d009ba0b302,25,48),(0x35fa5b78b3f0b847c118be,25,55),(0xfc61d5aa8a070d7d8f494,25,56),(0x2e9a9ce08762fdfde623b0,26,46),(0x205ef40d807eb6fab5406a,26,54),(0x5af7f7d2df070f56d253c,27,34),(0x38a2740375f8b32ffff818,27,36),(0x92c1d893435875751d56e,28,46),(0x964ce09ba9e7b6f6ebbec,29,29),(0xf6fffa68a9bdeefa9b2,29,40),(0x106d36d42ba7666a9d4640,29,43),(0xd2887a51186af81557794,29,51),(0x463bd54b00fcdab3cd5c2,29,52),(0x4d7a12b9de4b0356e0d50,29,54),(0x9ec2d2dd823edc8bfb0b4,31,54),(0x235d09df2f55304d2951c4,31,55),(0x9f2a50832f60f2d0e1b2c,32,32),(0x6b24e70a99a7fecf069dc,32,46),(0xff76cb07ebe4105655836,32,49),(0x14e266996bb4de1e3f7794,33,34),(0x5a76b4ee9a273ce733bb84,33,46),(0x312705174aec5eb43b54d4,33,47),(0x43259f2c8940b1482dbdc2,33,54),(0xfb5bd43130ad0e7c213de,34,38),(0x3a786fd5694a4030b46a6,35,38),(0x1909bfccd0119da971c1a4,36,38),(0x7cb1cac121304857faedc,36,42),(0x4af1ba2305bdd62cb60bf4,36,53),(0xcf3a39e9157a5b4e9653,38,46),(0x6d220c5f358070ea1b358,39,46),(0x2a60784d5ddcc5b4c4c2,39,48),(0x2305703a40a60c9b9ef96,39,49),(0x95444cfffd48b1f9904da,39,50),(0x635c36b67e782be714850,39,56),(0x48c1f74d72f85dad64f2,40,40),(0x63012ad7ba63055f6169b,40,50),(0x2ed7f5ad0e8951b91c150,40,51),(0x12a9bb1f78a5318d95aa1,40,53),(0x274b07cadd9f071202735,40,54),(0x7f422999fd120fefdd52,40,55),(0x1d7fba3c4ae86897e84bf,40,56),(0x2e008b1ed1d05b75269c6,41,51),(0x4092321e166d9b0771cca,41,52),(0x2fd62a4eddd1d3c20cf02,41,53),(0x93403474cb46af36306,41,54),(0xb2c3122663c11028ab84,41,55),(0xf91027dddd8b894e5a37,41,56),(0x24722d2b4e92c62560ce6,42,45),(0x1325b01b3c08890d86be9,42,50),(0x1b9dfaf024d4b7afdea314,44,51),(0x220ae21388721b0580ab2d,47,56),(0x1a3a9fbaac21373e92ba2,48,48),(0xaa85ef8483a33052a6dc6,48,50),(0x2c338c7608fcd645cf6367,49,49),(0x3dcd69cf826481865446c8,52,55),(0x2f1e660b9259e7636b9676,54,54),(0xbf82ba0c2a32a048da4e1,57,57)]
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
theorem conclusion : AffineWireTree.Solves t14774 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14774

namespace W113Vega13.C00.N14775
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14775
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14775.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x403b970124c4efd5261f6,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x2fce97cd3042c0dbd062e,0x1001012110001,[.raw 2 0x1f775fd 27 0xf380a340f330a3205300a2d052b14240220021906172817013102]⟩,⟨2,0x52460d3cedda9bed8cf0c,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013a02]⟩,⟨2,0x1e73075545fbbdc29589e,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02013902]⟩,⟨2,0x22bd2a9db9845adba5274,0x120101011001,[.raw 2 0x37ddd7d 12 0x13a0201380131012b022208]⟩,⟨2,0x159ed4af193c2408a2b76,0x1021010110001,[.raw 2 0x1f775fd 12 0x13a0138012b022208013102]⟩,⟨2,0x269b3ac274235995dce8a,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13801340131022408013202]⟩,⟨2,0x1670fc3b02a0c27a14a1a,0x1021010100110,[.raw 2 0x1f777d7 12 0x1380131012b022208013a02]⟩,⟨2,0x4635a85b488aa829f8ef0,0x111021000011,[.raw 2 0x357dff5 12 0x13202013801340131022408]⟩,⟨2,0x24e7d8302010e4e10bf88,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380131012f06013202]⟩,⟨2,0x120d2f18c78426c512f7a,0x110102001110,[.raw 2 0x35dff57 27 0x131020f380a340f330a3205300a2d052b14240220021906172817]⟩,⟨2,0x108f09ecb1d58e00587ac,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x25da1134464d4651b14e6,0x110101001210,[.raw 2 0x35ddf77 10 0x131020138012f012d06]⟩,⟨2,0x61335d97a86edd4318fe,0x110110201110,[.raw 2 0x35d7f57 10 0x1310222020706013302]⟩,⟨2,0x16261fa4f92aeb169ff22,0x110112001110,[.raw 2 0x35d7f57 8 0x131020704013302]⟩,⟨2,0x33e9372c1030d0591276,0x120100111100,[.raw 2 0x37df55f 12 0x13a01380131022208012b02]⟩,⟨2,0x3800d5156217cd53bc0c,0x100102111100,[.raw 2 0x37df55f 10 0x1340131012c06012b02]⟩,⟨2,0x969e3feaf04892c3a69c,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013a01380131022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14775.length) := [(0x560ab8b5d1dda29c09354,13,47),(0x100ac21354f824388d1ad2,13,48),(0x11679d5c9b490c6ac9932,18,46),(0x13bb0e2bb88fe253fb668,18,54),(0x393a2801d5fdc33704c16,18,56),(0x75a9f3eaf74977ceb388,19,29),(0x24920dfbb1db2ffb49020,19,48),(0x22947776a222b368eb980,19,54),(0x2f2cf3673f76227fad80a,19,56),(0x45b59e0080e623533bac,20,24),(0x5fbf1a010487d48dfbf54,20,57),(0xac62f2219b63572f2bae0,21,36),(0x2ed33a4cde6b0fe8364be,22,46),(0x52027f9f4dfc43d425f14,22,48),(0x9d7ccf4b46beb8f495640,22,54),(0xe475def5995743d53560e,22,56),(0x746d1d07978452aeed1c0,23,34),(0xabf147eb39ffd5b6b9578,24,47),(0x32099b14875168d0e390c,24,57),(0x204055110cf5768200fe8,25,29),(0x84367c61407fa318a4e34,25,48),(0x12c457d915dc27fdc23746,25,55),(0x25d6de6c3e31ab37687c4,25,56),(0xf7306b914ef931f289350,26,34),(0x895dc01bdfac06731f590,26,47),(0x840ffd6ce8606817301ee,26,54),(0xead0e2e19d2e0cbd86ce8,28,36),(0xd89572676b365de62ce6,28,46),(0x3ad8352a2de988419a5e4,28,48),(0x1079a324a31eb111472540,29,36),(0x2fbb430acadab5514cb64,29,47),(0xd6930d6ea205c43853068,29,51),(0x12b47d9cb81a41962443bc,29,57),(0x413b0571f26a94921c30a,30,48),(0x899029e124fce7f8dd1e,30,56),(0x17782b5a85c0eef98afa4,31,34),(0x8fe83d8b821b4ad0efa0c,31,55),(0x3db996284fe21417483ec,31,56),(0xa9a1f1c50a6103a69c4c,32,32),(0x14c3fa95a483320cef618,32,46),(0x6c955f814bcfac0040df8,33,36),(0x81b7179435ec2443e33dc,33,46),(0x2d9a8f7c51f180f67b8a2,33,48),(0xa09dbf9c876eadb3873ce,33,54),(0x37574317370d8dd75b220,34,38),(0x1eda869d502f170d2b340,34,40),(0x465dde15ca5cdeedfe72,34,42),(0x1537606bba4856a608170,35,39),(0x4e84ab40a95798a2171b2,36,38),(0x334b89bc893a27abd590,36,41),(0xbfb8bb9713c49a338ab8,39,43),(0x1bdae818d168934b6959,39,48),(0x107840e7f11e6f07468ca,39,49),(0xaa0e85b6309437a534b0,39,50),(0x212db3c1119553a08494b,39,56),(0x19aa76f189124d6909843,40,43),(0x3a1e0822556b844c796d,40,51),(0x1cdada3a8330c4ea68550,40,53),(0x2f66c30c136a3ef9fdeb,40,58),(0x15d4d55dcf828c1f3b81,41,51),(0x46f6426942d0609c7f98,42,50),(0x1dd348ff80b57e08fad52,43,50),(0xa2344ad1fb08cfdd886d1,44,51),(0x4c98b41f59439b6b7375b,45,51),(0x6a26f4d6138d1ae19fc2e,46,53),(0x28a2b7d3330c0f7a16302c,47,56),(0x71991c190652b19e28562,48,48),(0xa7652a1a57ea9ee5280ec,48,50),(0x9b2d1317107b424e4225c,49,49),(0x1b364aeeef2a3dfbb5a85a,50,50),(0x3d676feec564d2fa773c6,50,53),(0xdd788567f8fc043713e97,54,54),(0x14ca97abcf1e648511eb2c,57,57),(0x1d5ad0b3290d9f12843ca1,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14775 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14775

namespace W113Vega13.C00.N14778
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14778
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14778.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xe6bd84d384f414d945fb0,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0xb30828c4612ffee410c58,0x110102001110,[.raw 2 0x35dff57 25 0x1310214390f3505340a30052d0a2b0220021e0a1906182315]⟩,⟨2,0xade923b3e45e074a54b8e,0x110101000211,[.raw 2 0x35ddff5 10 0x1380137012c06013a02]⟩,⟨2,0x90147484c16d06f01660c,0x110101020001,[.raw 2 0x35ddffd 8 0x13902013a020104]⟩,⟨2,0x1301d632d9ee59bd14ecde,0x120101010001,[.raw 2 0x37dddfd 12 0x13902013a0131012b022208]⟩,⟨2,0x35a344d29ba5d15bead4a,0x110101010002,[.raw 2 0x35dddff 8 0x139020135020104]⟩,⟨2,0x2defb2775ec7af6712e1a,0x1001010121110,[.raw 2 0x1f77757 8 0x13a020104013902]⟩,⟨2,0x2a5c84df54f6c0d9418a4,0x1001010111200,[.raw 2 0x1f7757f 10 0x13a0201380137012c06]⟩,⟨2,0x4e96d793c267be212bc3c,0x1001012110001,[.raw 2 0x1f775fd 25 0x14390f3505340a30052d0a2b0220021e0a1906182315013102]⟩,⟨2,0x903b590d8affe08a41f0a,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013a02]⟩,⟨2,0x2acd0b90b78e2f4bb24b8,0x111021000011,[.raw 2 0x357dff5 8 0x13202013a022404]⟩,⟨2,0xcbea1ee9ddd70a83e7aca,0x1001010121100,[.raw 2 0x1f7775f 8 0x13a020139020104]⟩,⟨2,0x2ff14614c16675a7bdc16,0x1001010110201,[.raw 2 0x1f775fd 10 0x1370134012c06013102]⟩,⟨2,0xc2068bab64c558105982a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013202]⟩,⟨2,0x2945e070544c13474a474,0x1021010110001,[.raw 2 0x1f775fd 12 0x13a0139012b022208013102]⟩,⟨2,0x2c7b2ec159da0054a7b5a,0x110101001012,[.raw 2 0x35ddf77 10 0x1380201370134012c06]⟩,⟨2,0x773ad3d35e53994861480,0x2111001000011,[.raw 2 0x357dff5 12 0x1380137013006013a022404]⟩,⟨2,0x153aba6463505aaf0117c,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013a01390131022208]⟩,⟨2,0x90b981df124a9ec54b6ce,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1330201310222020706]⟩,⟨2,0x31023e4dce9efb00e23f6,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x133020131020704]⟩,⟨2,0x1b6fdbd3af58ac3fe7378,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013a0138012c06]⟩,⟨2,0x917358ce902385e6cfb6,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13702013a0138012c06]⟩,⟨2,0xa9c2cde61e3dd0661cfd0,0x1021010101110,[.raw 2 0x1f77757 12 0x13a0131012b022208013902]⟩,⟨2,0x811ad8861a9e96d87792,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b022204013a0138012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14778.length) := [(0x17dd5e4118904b85e71586,13,53),(0x318e2cd6bbf67f680fef8a,13,56),(0x65efaabab20272ba19afe,14,50),(0xf354ef185d4d22aa898c4,14,54),(0x2c5323ff2d372b1c096430,15,34),(0x6f4430e10c6c3635c1954,16,54),(0x12000554887fe31ad542bc,18,35),(0xbd743664d10a32aecafec,18,46),(0x979c948af4bdc55966f2e,18,54),(0xacd62787b8c649109490c,18,58),(0x285863a9e8518f23a55da,19,48),(0xa160e19db2f17723b32d4,20,36),(0xe1c72cb27b77b3753b53e,22,52),(0xee4555d10f0ad6ccf91f6,22,53),(0x979c948af4bdc55966f2e,22,54),(0x2192dfa212543bd5b6b2c0,24,24),(0xac5a094da350fc0e9748,24,32),(0x2c5323ff2d372b1c096430,24,34),(0x180b8e90168dd7f999c24,24,39),(0x89991b055461baeb006c,24,41),(0x3307c54970027711ad90a,24,48),(0x1a91e036a7c58cebf3a784,25,29),(0x101c23880e54f8ac46c69a,25,51),(0x7b06db59b74b743a09ac0,26,34),(0x5643bfda808a5236a46100,26,35),(0x3ed4fedf63639e732376fa,26,48),(0x55360da8c57259f7529ed0,26,54),(0x2f29432bbf954abacb5e0,27,48),(0x16f56fb9fad735c4404b04,29,44),(0xadac11831bc0a62287d3c,29,46),(0x12edfb0835a7b5061015f2,29,57),(0x2fe92a4251c5dd39d8c4e,30,53),(0x16095cca4196b1e72e95c,31,35),(0xb8e51c5cd85cc90188f92,32,49),(0x46ca69c289aa9c78557a5e,32,56),(0x17405da556ddbfc5f8cf3c,33,46),(0x207f0be37601188b8a96f8,33,48),(0x1170b97cfe4f11301f7970,33,49),(0x1c71f49a0eee6da6f14ad6,33,54),(0xe70190ca246427ab5f362,33,56),(0xb1bbb77f67620df3da812,34,38),(0x173e06bbd8b0ff19d06ec,35,39),(0xa7019e6b911b0fd2b2bce,35,42),(0x113da9e61ff70f874195ce,36,38),(0x37625f02f1f9df72896cd,38,48),(0xb2b348cb316612c803f1,38,56),(0xae7a771eff1b5703805a,38,57),(0x3083d63e3ded20e9b815,39,39),(0x2cf040f4f8ac32d018e7,39,44),(0xdf73b19add94887cddfb,39,45),(0x1bbbbbf30d5fb4331529a,39,48),(0x5ff89596cc7486dc4944d,39,50),(0x2a2a5b5fad49c1b2ed1e1,39,55),(0x79cf6f969b72e622e216,40,43),(0x29bfc45ff3c1f1144c0f4,40,50),(0x28883d74aabba72daa34b,40,52),(0x29f5655c1d8119ef6c13c,40,53),(0x2230d2c5fad2adc47e4d9,40,55),(0x512ae24727b15785672fe,40,57),(0x94e6e1ebe9e40aad93fdd,41,48),(0x3247788ff7e759bf6e6d4,41,55),(0x322702b1ef23bd4d32674,42,43),(0xc37e1cca258213ed6352,42,46),(0x58eaad75d38396a7eda5c,42,49),(0x19c29fcb39534b1f95bb2,42,50),(0x4964743c43a6a344f7843,46,57),(0x9c03b195265317cfef9c4,50,50),(0x30d66aee97473f02bc09f,50,53)]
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
theorem conclusion : AffineWireTree.Solves t14778 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14778

namespace W113Vega13.C00.N14779
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14779
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14779.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1a3182433070b10663b96,0x110101010002,[.raw 2 0x35dddff 8 0x139020135020104]⟩,⟨2,0x30a8e931428f222d0db6e,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0xf1540ed5e20020672820,0x110102001110,[.raw 2 0x35dff57 25 0x1310214390f3505340a30052d0a2b0220021e0a1906182315]⟩,⟨2,0x1d8fc848a21e340b78ce,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x6ce9c8530f987514e4b8,0x110101001210,[.raw 2 0x35ddf77 10 0x1310201370134012c06]⟩,⟨2,0x1553dd2b37ba22e1929c,0x110201001110,[.raw 2 0x35fdf57 30 0x13102693a3c392336323523340a330a32022946220a1d18195018019b19]⟩,⟨2,0xeaa710152d669a3f8820,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x1bde25672be615928b8e,0x1001010110201,[.raw 2 0x1f775fd 10 0x1370134012c06013102]⟩,⟨2,0x64833ee442ab714ca210,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x9c10385a48289ea5f732,0x1001012110001,[.raw 2 0x1f775fd 25 0x14390f3505340a30052d0a2b0220021e0a1906182315013102]⟩,⟨2,0x373fd016577fdb99b3c,0x110101200110,[.raw 2 0x35ddfd7 29 0x1e3a0a370f310530052d232c28230220021d02190c1402103219013402]⟩,⟨2,0x130605d9227c8f91fd900,0x1001010101112,[.raw 2 0x1f77757 8 0x135020104013902]⟩,⟨2,0x32f8a7db6140334e9476,0x100102111100,[.raw 2 0x37df55f 10 0x1340131012c06012b02]⟩,⟨2,0x57cfc27e0111c6f01d56,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1330201310222020706]⟩,⟨2,0xb85dc5f796ce7c68e150,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14779.length) := [(0xd32deefe3d244b94fd2c,13,50),(0x172af31602ba1b74f4faa,14,46),(0x5339d958425ef02df348,14,54),(0xf5c8bbd9f32b256f578c,15,53),(0x4fb208dc9244446561f0,16,32),(0x1274af84275f15b2a5c,16,38),(0x7001f6edba742b7f7b22,16,54),(0x3de58cf30e94ae8a110c4,16,55),(0x506d6a4bdfc7599f1748,17,35),(0x434bd9ecf7a9c283fe3e8,18,35),(0x17fb323150659f27dc09e,18,45),(0x238753b9db01744429c32,18,46),(0x7be9e8683a2c8898533c,18,54),(0xc1caf243d432a87962b6,19,50),(0x199055be075b8a3b7720,19,57),(0x12833ad13b1340759ba0,21,58),(0x3ca77974f4acc7bc6ebfc,22,45),(0x16a2b5a6fc9ac1ba176b4,22,52),(0x4b532dbf337e2265219c,23,50),(0x10f3e8adc17671e5dab40,23,57),(0x242d535cde0a1fbdb088,24,24),(0xa9f9c650e72b0ef2cfa6,24,38),(0x6ac2c9d15948eaf7a6ce,24,39),(0x36ac24a5c7f57606c284,24,40),(0x13585eaff771e68b8082c,24,48),(0x37e3138af1fa9084fdec,25,29),(0x1470cd5884ae4b731178c,25,43),(0x77e8a286c954f9484cce,25,48),(0x2934ab3c72d8ea21ff2ca,25,55),(0x13fcb34c51b279c1ac220,25,57),(0x768eb6cf845fbd907e794,26,35),(0x66f0b056cf1f7bca6d432,26,48),(0x12fe036fa605cafcb0c7e,26,50),(0x4569a743600a8dceef1d6,26,54),(0x7001f6edba742b7f7b22,28,46),(0x1ae1040671ecea9cce284,29,48),(0x1c8a4cf5d66c227cf23b2,29,58),(0xb60ba868f104d7eb10b8,30,32),(0x21c433e04485c9439e7ac,30,35),(0x71c99f783d120beb71d6,30,48),(0x26b39dc21ffaa9f88d968,31,46),(0x2e60c555567320228d260,31,50),(0x4f5473a0a455b1b5280a,31,54),(0x4a2fbfba0ec354e5738c,31,55),(0xdb149a974c05195dced8,32,35),(0x3ffa8e902d2e33b8c35c8,32,56),(0xaac6ed477cc2b02a30f0,33,35),(0x457792c32ee31608f242,33,46),(0x28438f6184725dfebb47c,33,48),(0x2825f239e0f8432180392,33,49),(0x376fe1ca38d47b6c86d2e,33,54),(0x9847fa54e53826124c92,34,38),(0x1d32c1491f4f04b8be552,35,39),(0x151d4dce6e897f94e880,35,40),(0x5592b2a0d9359258334c,38,48),(0xc97ac97bc47f70b7e6cd,38,58),(0x1d3fbbc43c116ebcb9d2,39,43),(0x68de1479c2b5ed451c59,39,45),(0x5c3a1a57349a0c69fa63,39,46),(0x105481f821ca255616cb,39,48),(0x30453d22ae395fadf75c,39,50),(0x34ffcf8cc49e3f36da52,39,54),(0x1755c1f55734b2af1303,40,46),(0x2554f20323e9cceebfe9,40,50),(0x4d71216062a1998a29f5,40,52),(0x2682cea00d1ab07f04e6,40,54),(0x42ea0ae664de8421cc90,40,55),(0xf7c49191ce7b8cc8ea4,41,43),(0x8d26c9d5ef5605d5c1b0,41,48),(0x1dcfe0120073278841bb,41,50),(0x88472a505375ba6ad92,41,55),(0x45d6c127c90afff8a9b1,41,57),(0x51e9782ab930571e225a,41,58),(0xe978712740b37342056,42,46),(0x53ffe4c1d6583c45953d,42,50),(0x2ff8535ffae9ba45a06f8,52,52)]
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
theorem conclusion : AffineWireTree.Solves t14779 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14779

namespace W113Vega13.C00.N14781
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14781.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2e1dd,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013202]⟩,⟨2,0x2e250,0x110101000211,[.raw 2 0x35ddff5 10 0x1380137012c06013a02]⟩,⟨2,0x29fcd,0x111021000011,[.raw 2 0x357dff5 8 0x13202013a022404]⟩,⟨2,73759,0x110102001110,[.raw 2 0x35dff57 8 0x131020133020704]⟩,⟨2,14085,0x1001010110201,[.raw 2 0x1f775fd 10 0x1370134012c06013102]⟩,⟨2,0x38c7c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,67563,0x100102111100,[.raw 2 0x37df55f 10 0x13a0138012c06012b02]⟩,⟨2,62139,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13702013a0138012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14781.length) := [(23346,0,0),(47145,0,1),(47997,0,2),(48397,0,3),(48089,0,4),(47919,0,5),(47632,0,6),(47066,0,7),(48798,0,8),(46555,0,9),(48295,0,10),(49082,0,11),(47790,0,12),(23889,1,1),(47836,1,2),(48566,1,3),(48658,1,4),(47694,1,5),(47543,1,6),(46999,1,7),(48209,1,8),(46826,1,9),(47928,1,10),(48665,1,11),(48019,1,12),(0x104e37,1,49),(23407,2,2),(48370,2,3),(48282,2,4),(47772,2,5),(48041,2,6),(47801,2,7),(47843,2,8),(47988,2,9),(47306,2,10),(47455,2,11),(48177,2,12),(23583,3,3),(47770,3,4),(47581,3,5),(47624,3,6),(48007,3,7),(46911,3,8),(48284,3,9),(47800,3,10),(47301,3,11),(47699,3,12),(0x2a1313,3,34),(24195,4,4),(47484,4,5),(47473,4,6),(47543,4,7),(47053,4,8),(47782,4,9),(47706,4,10),(47641,4,11),(47917,4,12),(0x6a1d48,4,34),(0x7c040,4,56),(23928,5,5),(47903,5,6),(48044,5,7),(47793,5,8),(48048,5,9),(47804,5,10),(47631,5,11),(47723,5,12),(23904,6,6),(47865,6,7),(48004,6,8),(47709,6,9),(48001,6,10),(47986,6,11),(47646,6,12),(0x71296,6,48),(23800,7,7),(48676,7,8),(47205,7,9),(48147,7,10),(48542,7,11),(47674,7,12),(0x1881d,7,34),(0x6b9c0,7,56),(23498,8,8),(49033,8,9),(47539,8,10),(46618,8,11),(47590,8,12),(23301,9,9),(48372,9,10),(49137,9,11),(47697,9,12),(23717,10,10),(47191,10,11),(47901,10,12),(23162,11,11),(47906,11,12),(23877,12,12),(0x29d38,20,36),(81724,24,51),(0x6ec8e,24,57),(0x58fb0,25,34),(0x71ac7,25,48),(0x41e7f,25,55),(0x632ff,25,56),(0x1f268,25,57),(29345,26,46),(96690,29,36),(0x38636,29,46),(42549,29,49),(0xf8798,29,51),(0x20a8c,29,53),(0x295de,29,57),(0x3fa6c,30,34),(0x20f76,30,48),(0x19032,32,34),(0x1b1a24,32,36),(0x2dfe9,32,57),(0x635bd,33,46),(0x37fa2,34,35),(0xa96de,34,44),(0x5b287,34,46),(61835,34,50),(0x17605e,34,52),(0x218911,34,58),(0x1ab29e,35,48),(0x40f0bc,35,49),(0x6b404,35,50),(0x130854,35,54),(0x8d616,35,57),(0x5e30e,36,43),(0x2e74b,36,48),(0x42e22,36,49),(3953,36,50),(0xd2641,36,51),(0x115d2f,36,55),(6233,38,48),(0xa1cf5,43,45),(0x73705,43,50),(0x32e38,43,53),(48220,43,57),(0x12b40c,44,55),(0xb1253,44,56),(0x18f51b,45,48),(0x73ca9,45,55),(0x1d8c2e,45,56),(0x95629,46,46),(0x79d44,46,47),(0x34018,46,48),(0xca157,46,57),(0x3c37f,48,48),(34154,48,53),(17622,48,57),(94330,48,58),(0xb2d09,49,49),(19229,49,54),(0x1f3b6,50,50),(0x736ac,50,53),(0x39818,50,54),(0xf6703,50,56),(0x18c50e,51,52),(0x3ec80,51,54),(0x37e93,51,57),(0x1ac4eb,52,55),(0x103d49,52,56),(0x292e0,53,54),(0x115633,54,55),(0x10e118,54,56),(0xa0cb2,55,57),(0x6c79d,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(826,![4,33,9,15,40,-14,-14,-22,-23,-13,-6,4,11]),(57823,![2,-2,1,1,-1,-2,-2,0,0,2,-4,4,1]),(468,![3,-7,-40,25,13,2,11,1,10,5,-18,-10,13]),(153,![36,24,-3,-19,-9,-5,4,22,-34,38,-14,-40,0])]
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
theorem conclusion : AffineWireTree.Solves t14781 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14781

namespace W113Vega13.C00.N14782
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14782
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14782.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x177c1770867db8d5bc36,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x11126327426d1351701e,0x110101010021,[.raw 2 0x35dddfd 8 0x13a020404013902]⟩,⟨2,0x9ee8236731071232d28,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x102e497ca54d8e89605e,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0xb2e6df2d35c419fec90,0x1001010101120,[.raw 2 0x1f7775f 8 0x13902013a020404]⟩,⟨2,0x2cc602fb81048b8f5a0,0x110102001110,[.raw 2 0x35dff57 8 0x131020133020704]⟩,⟨2,0x3692433d7c10f4f6ce6,0x110101200110,[.raw 2 0x35ddfd7 29 0x1e3a0a370f310530052d232c28230220021d02190c1402103219013402]⟩,⟨2,0x5e449f5ad4d1f659e90,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013102]⟩,⟨2,0x7079cd60521c3c3f31e,0x110101000112,[.raw 2 0x35ddfd7 20 0x5a3a3c371e351e313c2c012a162101910f013402]⟩,⟨2,0x1350ae698e3051657346,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0x541fde9c7f334931692,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1330201310222020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14782.length) := [(0x165011475616e8d86db4,7,22),(0x15e47c60e82afcb710fd8,7,55),(0x171ca46898eda4628188,13,46),(0xac733152562273db9c2,13,48),(0x1a69b1c6986b3984d81e,13,52),(0x149e8c14661811033dbe,14,54),(0xc8bb2ac1439d3ec2a44,15,53),(0x10f1df0208018d7c6332,15,54),(0x80478171bec1771ba,15,55),(0x56a5beaca31e5a64108,16,55),(0x62eedeb3d311764ceca,17,46),(0x10305a79a656c4d5950a,17,54),(0xb673563d4d95d0927cc,20,50),(0x4e1ab9c9087d87e5b52,21,46),(0x1328d9978bf501329c2,21,48),(0x72a3a8e0d5c825ad97c,21,58),(0x26664cae0ed2ac5208a4,22,35),(0x91589d151c88f83c25a,22,45),(0x1251929fc42d472f359a,22,54),(0x6bbaa4b53d32df097b6,23,46),(0xa813a1ec7325c558a78,24,38),(0x16006c870aa7027bbdc,24,39),(0x2ab9eab51ad17375480,24,40),(0x111f13129b84df571bd8,24,43),(0x13fe89c5b6a0db37cfb4,24,48),(0x115dce4333624dff1aa,25,46),(0xe36200510107fb6d01a,25,48),(0x2746d08a80ceae0cc2ec,25,50),(0x82588f566ff294fe3e6,25,51),(0xe75055a842e55134b48,25,53),(0x14972af4967583baf9aa,25,55),(0x2d712c81c85d33fec23e,25,58),(0x22d8dcd57dfe8d314158,26,35),(0x4666c8c4091e7829eeb8,26,48),(0x1aaf5b6b9f5774d83d34,26,54),(0xf47e9d4ace9c49d47a,27,46),(0x53a6f4df2627b1afa50,27,48),(0x1335c1a41fc54e799582,27,54),(0x163540a86316f7bc0368,28,35),(0xd38154c4b4e05989a82,28,45),(0x7237b9246c5d26804fe,28,54),(0xa534257219f0f7f00f0,29,29),(0x3bbfd98a15419b60f2d8,29,44),(0x7a0200cffc00118dd4c,29,46),(0x19e0f778750de91e844,29,48),(0x7d428fb2af575f59944,29,54),(0x35ad4d59ea939dff6946,29,58),(0x42b5b04081c5b899960,30,32),(0x14a204b039c8358401c8,30,35),(0x5fade6d2389d4a39a8,32,34),(0x3339e057ff6cf00ea388,32,36),(0x1ac14861ca1f99cd3d78,32,44),(0x1c1c0523886263697ffe,32,56),(0x1b994f5de91df58759ca,32,58),(0x3a5a9cd7ebead4b9d00c,33,35),(0xe4a428ccf9463ea27e,33,45),(0x2bfdd5e1c35617eb6786,33,46),(0xf5f488425700214d0f2,33,58),(0xe7d6737af95aa80e0a2,35,38),(0x80e97eae5b9f30f167c,35,39),(0xaf8baa90a3c690dc7e74,36,55),(0x1bc94a051f03affe91,38,46),(0x399858f9d1ada5a8d65,38,48),(0x5a43de063e92100bf28,38,50),(0xb261f90f33c73af8e6,38,54),(0x14206c116eb702fe1a76,38,58),(0x383d0529892ff8bd6af,39,45),(0x2e77b59a914febd1c1e,39,46),(0x8aa2caadd1ca2a39b4,39,48),(0x27e798de7ff3b4ee841,39,50),(0x367000edfb95442a48f,39,57),(0x6d0dd128a1b1cd2e55,40,50),(0x5d7b1afded49ffbe5cd,40,52),(0x1955570528238fa1478,41,46),(0x2143e057421b5263181,41,48),(0x1d45ebe873dbe719afa,41,50),(0x9be72311b70d5bc508,42,48),(0x80446177178df301af,42,54),(0x2fe61ffadde482fe865,43,43),(0x7b04a20501580b8a5e22,45,56),(0x1612a7a4ebdfcab9cd4,52,52)]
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
theorem conclusion : AffineWireTree.Solves t14782 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14782

namespace W113Vega13.C00.N14787
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14787
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14787.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xdecffc07acfe624,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404013202]⟩,⟨2,0x1136389224bf2992,0x100102111100,[.raw 2 0x37df55f 25 0x53b0f37053505310f2c02210220021f021a02112315012b02]⟩,⟨2,0x2251357dec708b6,0x111201000011,[.raw 2 0x357dff5 14 0x13a0131012b022208013b022404]⟩,⟨2,0xda967e2a8ecbb0e,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0xcf3f81fc34f91d4,0x111021000011,[.raw 2 0x357dff5 8 0x13202013b022404]⟩,⟨2,0x1eab0627c89feb0,0x110012000111,[.raw 2 0x35f7fd5 25 0x12d02053a05380f3714330f31052f052e0a2b061804141e15]⟩,⟨2,0x1a1f372faadbe412,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x11e932ff25d3b06,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5360a22021d0218021604150f0d013702]⟩,⟨2,0x8abf970ebeed78a,0x102101010001,[.raw 2 0x37dddfd 12 0x13a02013b0131012b022208]⟩,⟨2,0x14393a34c43b042,0x201101010001,[.raw 2 0x3f5ddfd 25 0x13a02053b0a380f36053505320a31052e1e23022008102315]⟩,⟨2,0x1443401b9e672b0,0x1010210101110,[.raw 2 0x1df7757 25 0x53b053805360531052b28240a230220021606141915013a02]⟩,⟨2,0x233d71d41345a60,0x1211010000111,[.raw 2 0x1d77fd5 8 0x136020904013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14787.length) := [(0x58c44644b1c3e520,4,47),(0x3577547047ceb18,15,51),(0x162085782f0db2b4,18,54),(0x16248a87ed1632a,19,51),(0x2660faf95b89f0b8,20,36),(0x72f6f0f31c4ae6,22,54),(0xdaafb8d3e876cb4,22,55),(0x73df35d547fdb64,24,24),(0x5aa3bbcceaac39d0,24,34),(0x4685e14fbde51b30,24,36),(0x25ff0704ad971f8e,24,51),(0x4728671506c20e10,25,34),(0x586a47aa2753d0,25,46),(0x1583ca97af11dfdc,25,48),(0x2677211e9e9ba02,25,54),(0x1b8edbf6b4dffe4,25,58),(0xb34951ce0d30de8,26,51),(0x5efddc2e839f7f0,28,55),(0x257641fddf47a7c,29,33),(0x403e42cb93b207a8,29,36),(0x4e8bd950c0a468d8,29,51),(0x16948d1ef9514a00,29,54),(0xad08c1515e2d0d8,29,55),(0x2c1edd49b6a20436,29,56),(0x107e581edc15b080,31,58),(0x3636641d3ce3351c,32,34),(0x36365e518be68c08,32,36),(0xf622f2ec8eb76a6,32,47),(0x1086b6562c15566,32,49),(0x1740b8111f121de,32,56),(0x742daec19f9856c8,33,34),(0x25c174b6cf42fd06,33,46),(0x10839e104fba1968,33,47),(0x1cec5cb9c1a0c8e2,33,49),(0x13448a3c42240a08,33,54),(0x1e27e3c4332bfd6,33,56),(0x479614fea066f490,34,44),(0xacfeee1543f63fe,34,45),(0x442c6137ea39dcdc,34,52),(0x21c45d1478d0dab6,34,55),(0xf09f4b18f853f772,34,59),(0x137dffbb16ed1838,36,46),(0x782a6bd4c6a3bc,38,43),(0xbdcafb7b5d7608,38,55),(0x6c346e5bdd0fdb,40,55),(0x2e2eeace82ff975c,43,43),(0x942f26d1120d20f,43,45),(0x1fe2ffbdac31347e,43,50),(0xeed017d599bc6b5,43,54),(0x1288747e56c8b15c4,44,49),(0x2b43b88161c0fa5d,44,51),(0x4afaa99d9b05faa0,45,48),(0xa0f0313b803235f6,45,49),(0x2b7887f37cddce12,45,53),(0xff1fd01a13ea705,46,46),(0x39c2c6f9982da8f7,46,49),(0x38a33a7f7f708c02,46,51),(0x29b6dfb9d3ce4751,46,55),(0xb72d68bcb0180d2,46,56),(0xf5586bb077e260d,47,54),(0x3d04e2bc854d50e2,47,58),(0x947d4e062f096cf4,47,59),(0x13f81be399181d30,48,48),(0xda0c71672ff5610,49,49),(0x1217a8fee97494091,49,56),(0x441efab6b8d0045e,49,59),(0x2ed3d62b8f02218,50,50),(0x21047cfa7914c2db,50,58),(0x5f1f855c42a396cd,51,56),(0x2eed803214d7d6fa,52,52),(0x442becd4ab064848,52,54),(0x24a2c9afc83effdb,52,58),(0x46270429a61173df,53,58),(0x48f16d2af1d6d779,53,59),(0x480dd9e7730f5dae,54,54),(0x15d080fb312eaaa2,54,56),(0x1ce6f788970ad4ba,54,57),(0x342d7921d25da498,56,59),(0x1145e0f1f08d9b5d,57,58),(0x49226b17ea6427e1,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14787 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14787

namespace W113Vega13.C00.N14788
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14788
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14788.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x213d711459114760,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x1345544dfcbc0e2,0x1001010111120,[.raw 2 0x1f7755f 8 0x138020204013b02]⟩,⟨2,0x2bdfc046d19e42f4,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x5130c818fef67be,0x110101000021,[.raw 2 0x35ddffd 8 0x13b020138020204]⟩,⟨2,0x9434fdbfe09b3ea,0x110101000112,[.raw 2 0x35ddfd7 8 0x13b020204013402]⟩,⟨2,0x15e5a8a5e3f6cfb6,0x110101010012,[.raw 2 0x35dddf7 8 0x13b020404013502]⟩,⟨2,0x16fccf56e30ca022,0x100102111100,[.raw 2 0x37df55f 25 0xf3705350531052d0a2c02210220021a021802111e15012b02]⟩,⟨2,0x19521ecea36d8624,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5360a22021d0218021604150f0d013702]⟩,⟨2,0x1073ae2f91e255c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x16565e74e41364d2,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b020f3705350531052d0a2c02210220021a021802111e15]⟩,⟨2,0x26008e9bb8b763e,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013702]⟩,⟨2,0x45d400fdd6e86c2,0x1211010000111,[.raw 2 0x1d77fd5 8 0x136020904013702]⟩,⟨2,0x1dea2d50d188322a,0x1001010111002,[.raw 2 0x1f7757f 8 0x13402013b020204]⟩,⟨2,0x2960648882289f8,0x2110010000111,[.raw 2 0x35f7fd5 25 0x13602053b053905380a3714330a31052e052b061804141915]⟩,⟨2,0xbdb6893f3270f0c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x136020137020904]⟩,⟨2,0xb3a2e555dfe8500,0x101201010001,[.raw 2 0x377ddfd 25 0x13a02053805360531052b1e240a2302200218021604141415]⟩,⟨2,0x2457d2fc5ac329e,0x110101200110,[.raw 2 0x35ddfd7 21 0xf3b05360a31192c052b1e23021d08141e11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14788.length) := [(0x79d63063586c52dc,13,59),(0x55912672bde3d98c,14,54),(0x26cc30de1d1761e,15,46),(0xcee1f6aa8acb1d8,16,54),(0x3966db654d7446a8,17,48),(0x16030e0566ab2204,17,54),(0x53ee981f113fec,17,56),(0x2892ed3cef6058cc,18,54),(0xc0745346a7a5a0c,18,56),(0x5aaaba33551b344,20,43),(0x59a5de81a28a0c44,22,36),(0xb27bc84dc0ce4280,22,45),(0xf4ac356f6ebaf90,22,52),(0x2da39272fd49e7c8,22,55),(0x824f7c1aea0a023c,22,56),(0x27ed834779d39998,24,34),(0x55f145405a60e30,24,38),(0x6d004bfd6da3340,24,39),(0x37000c29cd7c866,24,40),(0x343b5288dec313c8,24,43),(0x5569af99af6a6596,24,48),(0x1c8b3daace157210,25,46),(0x4501f7258b3d605a,25,48),(0x2f261e077f8c9732,25,49),(0x29904c6ae124c19a,25,50),(0x31282aa5019dc702,25,53),(0x48c62bd1c5b6f1bc,26,46),(0x2560f9b749257dc8,26,48),(0x3ab2f5e8b60f7530,26,54),(0x458510002c233a28,26,56),(0x38d3d87ea213564,26,57),(0x522420e3d1a3e5de,26,59),(0x39ea79fff2287248,28,35),(0x2129e794ee1e0360,29,35),(0xe49b7767a4adee,29,50),(0x2e6c4efa744d82a,29,51),(0x61b5d5e11547836a,29,59),(0x6344326da5366518,31,46),(0x15b53842a808a9e2,31,54),(0x1d2996501d2130,32,32),(0xaa205b30c54cb26c,32,34),(0x5871f9c1e01639b8,32,55),(0x3485e6719f892180,32,59),(0x5b541ecaf72d450c,33,35),(0xb12d8c898aeb6f2,33,48),(0xc38b6c52e4694c2,33,53),(0x5be932f16e06c52,33,54),(0x63456c75b83f23a,35,40),(0xb09cefc634e0181,39,45),(0x334ac8265c86fab,39,54),(0x41d2c79d6f81112,40,50),(0x7d49e6a5dab201f,41,43),(0x32d91ff04bff02a,41,50),(0xdc4a2bd8359cd78,44,46),(0x3a6075b09a144f0f,44,49),(0x2d8515eff7a403c1,45,49),(0x451698303c9b6c88,45,53),(0x48b8b428d9e53163,46,46),(0x1fb675dbc4e0786a,46,54),(0xc71be566fb8354c,46,55),(0x4f8e6869b97e603,48,55),(0xd6c16d68beb56d0a,48,56),(0x5a2f59f9c0d60ba8,48,57),(0x5ebb86ee64f503e,48,58),(0xf7d057fb9333aac2,49,55),(0x1ff0a56c01801ab5,50,50),(0x3c78beda8b1f5ec6,51,59),(0xe40a11fc4f3f818e,52,52),(0x3da9d5bee5417ae2,53,55),(0x4d381cc7dc223963,53,56),(0x1e3489fffb07daf,54,57),(0x3a6907f5f1fc4076,55,57),(0x349c24d7f985f9e1,56,57),(0x71729cbbf8695d09,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14788 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14788

namespace W113Vega13.C00.N14790
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14790
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14790.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xde3d5edad4af8acf650,0x120101010001,[.raw 2 0x37dddfd 19 0x13b020a3a053205310530021d041804160f0f]⟩,⟨2,0x6d87ee554b735144f4a,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x1b63859a4b6d679d148,0x1001010121110,[.raw 2 0x1f77757 21 0x53a053805310530052d021d041a04180f11013b02]⟩,⟨2,0x3b59d795f701b822326,0x1001012110001,[.raw 2 0x1f775fd 29 0xf3b053a05370a351e33053205301e2d052b0128101910184b19013102]⟩,⟨2,0x250240a38738fa05052,0x110101010002,[.raw 2 0x35dddff 8 0x13b020135020104]⟩,⟨2,0x2a0daf48cfdeea1b6b6,0x1021010101110,[.raw 2 0x1f77757 19 0xa3a053205310530021d041804160f0f013b02]⟩,⟨2,0x1af5abe406b1998ef6c,0x1001010101112,[.raw 2 0x1f77757 8 0x135020104013b02]⟩,⟨2,0x2558f6cdf6682900d2e,0x100102111100,[.raw 2 0x37df55f 25 0xf3705350531052d0a2c02210220021a021802111e15012b02]⟩,⟨2,0x3de7a7ab0b370b511d2,0x110102001110,[.raw 2 0x35dff57 29 0x131020f3b053a05370a351e33053205301e2d052b0128101910184b19]⟩,⟨2,0xafa1c577df929e0e2e,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x44302f05380d026528e,0x110012000111,[.raw 2 0x35f7fd5 27 0x12d0205381e371e331e3105300f2f052e192b021d0e1804143717]⟩,⟨2,0xef9c85b0174f0f9fda,0x1001010121010,[.raw 2 0x1f77777 8 0x13802013b020204]⟩,⟨2,0x20c8a89010b4a8779a4,0x1001102111000,[.raw 2 0x1f5f57f 27 0x5381e371e331e3105300f2f052e192b021d0e1804143717012d02]⟩,⟨2,0x278745f5eea3242e38,0x110101002101,[.raw 2 0x35ddfdd 10 0x13b0135013106013802]⟩,⟨2,0x17b6d4e69daa750d466,0x101101210001,[.raw 2 0x375ddfd 38 0x323b01af3901af3701fa353233323201fa2c072a032802de2201961d3219141804d81b013a02]⟩,⟨2,0x1c86779a96aad84653e,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013702]⟩,⟨2,0x21fb8f690c004405292,0x1010010201110,[.raw 2 0x1df7f57 38 0x13a02323b01af3901af3701fa353233323201fa2c072a032802de2201961d3219141804d81b]⟩,⟨2,0x1f7132a3e18befab14,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xc5a914f46cd06e50e,0x1210010000111,[.raw 2 0x1df7fd5 8 0x136020137020904]⟩,⟨2,0x290bda8213570e6a00,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b020f3705350531052d0a2c02210220021a021802111e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14790.length) := [(0x2b886f140f951b61e68,13,29),(0x224597ea13372771a5d8,13,36),(0x8bb63aeae521ffa33b8,13,54),(0x1bd398cabd9283b8166,13,55),(0x14b4d06875f270af917a,13,57),(0x4fac10f0f2eb622fd0,14,29),(0x787354f4f918052b60,14,34),(0xc2d15229b880e753008,14,54),(0x9b5a7d85daadd885200,14,55),(0x33789c0331e91532db8,16,24),(0x987a9dd367f4b55c3a,16,48),(0x3dc4d68c6201227946,16,58),(0x320a00c9bc1b6baaff2,17,54),(0xbcd62a78dadfd66aaa,18,48),(0x37da01ef531cd8f933a,18,56),(0xb36c89bd32c81472604,19,24),(0x1257d0f70d209239f8e0,19,48),(0x21b6ce1581de29af376,19,54),(0x26139f222ffdb58bc0,20,24),(0xc055ec1a1a6e927f26e,21,54),(0x10ce7c8a0f6183aa0b2,22,48),(0x3694df3bd185e66e18a,22,50),(0x63c95621d6b73f81d68,22,53),(0x6d14a80ac0a78a9a860,24,30),(0x2de6241d3d2b319ef54,24,34),(0x1ac0b12f669e073f1b8,24,42),(0x270d99a64b4144aea20,24,44),(0x88f52cb8fa1bde3274,25,26),(0x7c5cd50adf8124b3cf8,25,29),(0x66e9c0c66c15c3f6c12,25,43),(0x5d4878bc7478e0affa2,25,51),(0x3dc4d68c6201227946,25,54),(0x8a4fdccc8eb9bf77e1c,26,48),(0x179c72c02d11673fd630,26,54),(0x2d4285cc13e287cd0de,26,56),(0x37be9349a7569d4e58e,26,57),(0x68b81ef4d7064e731c6,28,48),(0x13b1ea578fe257906d4,29,48),(0x230c23dacc9ddeae51c,31,48),(0xb7877d160b848c5dcb6,32,47),(0x272f2d72f8c73e821aa,32,54),(0xfef15b9c32ced6aa54e,32,55),(0x3f8765957b345a9f5b2,32,57),(0xf0fdd6b30ccbd19ed86,33,44),(0x41a24d230f084cf2014,33,48),(0x99cb9b586e3a2bff7bc,33,49),(0x175ef50e6d2632e7c806,33,54),(0x5c68e324d800321467c,33,55),(0xb6c7a28bc253b750d0,38,53),(0xa66771bc8275718985,39,49),(0xa7862b90d1f7c58c3,39,54),(0x3a3801c5b9f1d2d28bf,39,58),(0xa12a045861281effb7,40,50),(0x20cdca98a0350d2b0f,40,53),(0xe842b4cf3bee271711,40,59),(0x86f326396e26f7fb89,41,43),(0x1349e858ab917f44d5,41,54),(0x161483f88daab7a45,41,59),(0x25035aac457e021c823,42,48),(0x47ae75afb0c0b450398,42,50),(0x5c126d38c2eb954b48,42,56),(0x210794ddb1c917819dc,42,58),(0x211e7c2b49c6f9097a86,46,47),(0x5d22b645d3bdd6b10dd,46,49),(0x2b3b31578939b62c94e,46,55),(0x62ea9ebf6ecc0ac3d70,47,48),(0x2a479e43ed85e96fb98,47,50),(0x16d8cbd3bbb3aa89c8d2,51,56),(0x1eee0bd51bf7c5b4616e,52,52),(0x3104889bf069f0cab0a8,52,53),(0x7d467326a4b613826c9,53,56)]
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
theorem conclusion : AffineWireTree.Solves t14790 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14790

namespace W113Vega13.C00.N14792
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14792
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14792.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x46bc8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13c022404013202]⟩,⟨2,0x3b962,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,25399,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13c020132022404]⟩,⟨2,8258,0x1010010201110,[.raw 2 0x1df7f57 34 0x13a0264394b377d353233323201962c032a0228322401c822501d14190a1802c51b]⟩,⟨2,34398,0x100102111100,[.raw 2 0x37df55f 23 0x53c053b0f3705350f2c04210220021f02112313012b02]⟩,⟨2,0x1d958,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x1eee4,0x101101012001,[.raw 2 0x375ddfd 6 0x13902013a02]⟩,⟨2,12552,0x1211010000111,[.raw 2 0x1d77fd5 8 0x136020904013702]⟩,⟨2,90081,0x111021000011,[.raw 2 0x357dff5 8 0x13202013c022404]⟩,⟨2,47642,0x1210010000111,[.raw 2 0x1df7fd5 23 0x13602053b0f370535053205310530041d021c04181413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14792.length) := [(2686,0,0),(5145,0,1),(5325,0,2),(5057,0,3),(4947,0,4),(4879,0,5),(4783,0,6),(5420,0,7),(4761,0,8),(5222,0,9),(5036,0,10),(5021,0,11),(5472,0,12),(0x81917,0,54),(2641,1,1),(5170,1,2),(4980,1,3),(4908,1,4),(4966,1,5),(4962,1,6),(5413,1,7),(4710,1,8),(5295,1,9),(5013,1,10),(5082,1,11),(5349,1,12),(2714,2,2),(4926,2,3),(4892,2,4),(4896,2,5),(4800,2,6),(5473,2,7),(4789,2,8),(5218,2,9),(4983,2,10),(4926,2,11),(5509,2,12),(2610,3,3),(5232,3,4),(5154,3,5),(5186,3,6),(4875,3,7),(5275,3,8),(4958,3,9),(5147,3,10),(5164,3,11),(4911,3,12),(2652,4,4),(5271,4,5),(5281,4,6),(4709,4,7),(5465,4,8),(4906,4,9),(5155,4,10),(5132,4,11),(4765,4,12),(0x3cc3f5,4,34),(0x15df96,4,47),(2647,5,5),(5373,5,6),(4694,5,7),(5514,5,8),(4888,5,9),(5175,5,10),(5138,5,11),(4692,5,12),(2726,6,6),(4622,6,7),(5555,6,8),(4889,6,9),(5179,6,10),(5164,6,11),(4584,6,12),(2933,7,7),(4270,7,8),(5483,7,9),(4926,7,10),(5007,7,11),(5832,7,12),(3006,8,8),(4657,8,9),(5230,8,10),(5105,8,11),(4330,8,12),(2652,9,9),(5023,9,10),(5080,9,11),(5433,9,12),(2562,10,10),(5123,10,11),(4950,10,12),(2583,11,11),(4993,11,12),(2916,12,12),(46960,22,54),(42262,24,24),(0xc0cec,24,36),(49479,24,46),(40002,24,49),(0x8c201,24,51),(39216,24,55),(0x22054,24,58),(0x2618d,29,43),(0x37e00,29,47),(72168,29,49),(0xc8532,29,51),(0x34721,29,53),(0x32a29,29,54),(0x945a6,29,55),(0xb7ff9,32,36),(61839,32,48),(0x743f3,33,34),(0x84cc1,33,36),(0x54212,33,46),(0x2f77a,34,36),(0xb9be0,34,44),(0xd5e65,34,55),(0xcabd8,34,56),(0xd1e1e,34,58),(0x1b3343,34,60),(0x1cb31e,35,43),(0x92c5f,36,36),(0x106b77,36,51),(0xfd781,36,58),(0x19054,43,45),(0x63aef,43,51),(0xb28fa,43,54),(0x5fc50,43,57),(0xe735d,44,47),(0x689bf,44,48),(0x1e6d9f,44,49),(0x586f7,44,59),(0x1b17d3,45,48),(0x229d9f,45,49),(0x6765f,45,53),(0x5ee8b,45,59),(0xcd068,46,49),(0x366a9,46,51),(0x4ca91,46,55),(0x726ef,46,56),(0x5dec3,46,58),(75598,47,51),(54359,47,52),(0x56d88,47,54),(0x6a30b,47,55),(0x22f7d1,47,60),(0x11b391,48,51),(0x7e135,48,55),(0x13d9d3,48,58),(0x6ecae,48,60),(0x2223a7,49,56),(0x2dab4,49,58),(63640,49,60),(0x7b05d,50,51),(0x635c6,50,53),(0x1a2c4,50,54),(0x2cdb2,51,52),(0xde542,51,54),(0x93d9e,51,56),(0x191916,51,57),(0x8646a,52,53),(0x9e704,52,54),(0x2198c,53,55),(0xecb6c,54,54),(0x1223bb,54,55),(0x4f303,54,57),(0x6ad21,57,57),(0x22ed7,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(84343,![2,-4,-1,0,-4,1,2,3,0,1,-1,2,-3]),(391,![28,-16,-27,40,17,-16,-17,-7,-15,-5,12,26,7]),(385,![31,-33,40,2,7,-1,-25,-8,33,-19,-2,-27,13]),(830,![18,15,20,-10,-18,-20,-25,39,-40,19,-8,-5,38])]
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
theorem conclusion : AffineWireTree.Solves t14792 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14792

namespace W113Vega13.C00.N14793
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14793
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14793.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x6b61842662f960c60000,0x110201010011,[.raw 2 0x35fddf5 21 0x13c020404033c013a02350132013101300218030f]⟩,⟨2,0x20976e9a5510321b5227e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0x1517ac0c094e2227c3d72,0x110101010021,[.raw 2 0x35dddfd 8 0x13c020404013b02]⟩,⟨2,0x14f551aba7c0a71dcc6a8,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0xeeae0d4c4bfd8d41de30,0x1001010101120,[.raw 2 0x1f7775f 8 0x13b02013c020404]⟩,⟨2,0x3c8bbb829e67d01d1ce4,0x2110001000111,[.raw 2 0x35fdfd5 27 0x1360133013106023c0138013701340132012e012b022202180413]⟩,⟨2,0xe20b6b46d762808c06b8,0x110012000111,[.raw 2 0x35f7fd5 25 0x12d02053b0f370f330a31052f052e0a2b021d061802141915]⟩,⟨2,0x46cebacb6c2a5562936e,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5360a22021d0218021604150f0d013702]⟩,⟨2,0x8640f8ddf91d5166b128,0x100102111100,[.raw 2 0x37df55f 23 0x53b0f370535052d0a2c04210220021802111e13012b02]⟩,⟨2,0x26d2b2d07812d3499820,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x451ecd3679e8539202b2,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x353341627c11042165ae,0x110101210100,[.raw 2 0x35ddddf 12 0x12c020a04013c013b013406]⟩,⟨2,0x535cbed441125cd89d96,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013102]⟩,⟨2,0x1fa635f8f4e983ebb9fe,0x2110010000111,[.raw 2 0x35f7fd5 25 0x13602053b0f370f330a31052f052e0a2b021d061802141915]⟩,⟨2,0xf10f4786d791e6c96516,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b02053b0f370535052d0a2c04210220021802111e13]⟩,⟨2,0x631fdeea6049b10d8e30,0x200101111000,[.raw 2 0x3fdd57f 8 0x137020136020904]⟩,⟨2,0x138f730ec269dbaabdde,0x2010010101110,[.raw 2 0x3df7757 27 0x13a02193c143914360f3305310a30052e021d02190e18020e1e17]⟩,⟨2,0xb389befb39b211b75058,0x1010010201110,[.raw 2 0x1df7f57 31 0x13a020a3c2339193732350a330a323c2c012a012846221e1d0a190418781b]⟩,⟨2,0x386a8996aac3d2c94894,0x101101012001,[.raw 2 0x375ddfd 6 0x13902013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14793.length) := [(0x22011d7971ac205786aac,13,43),(0x24c51c944941224d4b39a,13,60),(0x5afb9396db57d06e26be,14,50),(0x30a2e47fd0c6b3796c9b6,14,54),(0x3151b65b3d42264299896,14,55),(0x34ae9f896c305de8d400,14,56),(0x5261ab539f75f516e4e2,16,54),(0x134dec708eaa90a6e7d8c,17,48),(0xfde71080a1c366e24842,17,56),(0x25bb3442c4330924969c,18,35),(0x1b828313b424da162d5d4,18,48),(0x1725102d7093e5d744314,18,52),(0x188dd70a4a414f8a4e4c,19,46),(0x1ae185c167255b3d5237e,19,48),(0xc2fd81216c791a20fe14,20,58),(0x54129c2ee69f6e83beca4,22,45),(0x1324cecc959c370e24e4c,22,52),(0x44bfbcf73a0b20c909096,22,55),(0x39786d22cc9bdc84e8d22,22,58),(0xeb6a5e8a7bcad4a54f88,23,46),(0x40da0ae71b4461be29cc,24,38),(0x391010e94c1c999238f2,24,39),(0x49d0f49a7b75debbaff6,24,40),(0x353e590d561ab6d2b38,24,42),(0x19830242a072c63d8be0a,24,48),(0xdb0f460c2c8be95a2b50,24,60),(0x6ca997756558af2264e8,25,29),(0x235383f19e6f753bc2e2,25,51),(0x16b286d206b27707e5f48,25,57),(0xee5208d333ab442b885c,26,46),(0x158d519e6c3f7f25405b4,26,48),(0x2968e6ac9bd0106397978,26,52),(0x53907f8805389cec59e90,26,54),(0xdfd696af9e617e6f7dba,27,45),(0xae499bf68eecdbdfc708,28,32),(0x4fe1350be28ba9efcf34,29,29),(0xf99229024cde6c92c12,29,41),(0x192c277cf35637ccf6180,29,60),(0x90ca32f49b2d7d26e7e2,30,53),(0x5757246a3a5f8e8f47b4,31,32),(0x6a81bd2565f67ded00a0,31,45),(0x193cc66d7b8f928d121ec,31,51),(0x850e845b9ebedef00f82,31,54),(0x2543405a352d67788d64,32,32),(0x1136e5134d7b62252fdba,32,44),(0x9fb4ad301784ce70a3a4,32,53),(0x3e2338c15552fc156cf60,32,55),(0x523783fd0e2c63baa5768,32,60),(0xedbf39b382fc1234ae0,33,33),(0x26eae5678974d7c68774e,33,46),(0x5e571a369e43acc982b8c,33,54),(0x53f285236f3bbedfe154a,33,55),(0x3b024915b962bca43bd8,33,58),(0x3b3d50acab61db546b26c,33,60),(0x1b29c51a129d71f05ac4,38,50),(0x5facc31f6972dd568e36,38,54),(0x58452c84ad04ee0a0200,39,45),(0x201502d9facc46178fe4,39,48),(0x136c551f1d6bac91288b,39,54),(0x5218dae5b1d2ad2acf71,39,58),(0x410a04a2b5975da2cef6,40,50),(0x36d2b5ee40e0b2228aa9,40,52),(0x13ffd22b153a503688ae,40,53),(0x2ed6e62c96890cc33478,40,54),(0x23d4df5dedee592cbacb,41,43),(0x13d738b3541bf6614d82,41,51),(0x12619a825daac4c387fc,42,45),(0x17e3c467ad575fd46413,42,50),(0xa0fabe418881f21cd70,42,54),(0x6558ac7adaa96733f17d,43,43),(0x12056c76bb8b9d598574a,48,57),(0x2a38f29faf00a07f47df0,51,56)]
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
theorem conclusion : AffineWireTree.Solves t14793 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14793

namespace W113Vega13.C00.N14795
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14795
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14795.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x10248ba881882145688de,0x2001010111000,[.raw 2 0x3f7757f 36 0x13a0201913601873301b4312d2f0a2e0a2b032a01a0240c210e1d161804130e0e01c81b]⟩,⟨2,0x1ad954c79b54ab382344,0x1001010121000,[.raw 2 0x1f7777f 29 0x13a02553955365533052d552c03290a24018421261d201b221802d417]⟩,⟨2,0x1ea356fb92a1c713fc12,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13a023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x8e894091d69ca03749e,0x1001012110001,[.raw 2 0x1f775fd 21 0x53a233305321e2d01280a240a190c183c11013102]⟩,⟨2,0xb9d4b23e32f016fcd56,0x110101002111,[.raw 2 0x35ddfd5 23 0x53605350a331431052f0a220221061f021d1913013a02]⟩,⟨2,0x3283328cec343249c74,0x2001010101101,[.raw 2 0x3f7775d 27 0x135020a3a05390a3605330f310530052e1424061d021902180f17]⟩,⟨2,0x2375ef5105a3e9767fac,0x1001010102101,[.raw 2 0x1f777dd 23 0x13502143a05390a3705360f31052b0a240421061d1413]⟩,⟨2,0x17b241d986a9104c3a36,0x1002010101101,[.raw 2 0x1ff775d 25 0x135023c3a1939053637311e2c052b0127361d0a18080d6915]⟩,⟨2,0x59d5de34d21d15616d08,0x1001010101102,[.raw 2 0x1f7775f 27 0x13502053a0a390f370a3605340533052d052b1e2406210e1d2817]⟩,⟨2,0x6cb2386be8a63c6e74c0,0x110101020011,[.raw 2 0x35ddff5 29 0x53a0a390f370a3605340533052d052b1e2406210e1d2817013a020204]⟩,⟨2,0x24ff1de4ca9d33b56e1a,0x1001100112001,[.raw 2 0x1f5f5fd 10 0x12f02013a0131012d06]⟩,⟨2,0xf654e61547c53bb7072,0x2100100111100,[.raw 2 0x37df55f 14 0x13a01360131012f012c0a012b02]⟩,⟨2,0x53e4029bcfe05366d508,0x110012000111,[.raw 2 0x35f7fd5 32 0x12d02193a053946375a335f31322f142e322b01270a1d08192618061401a01b]⟩,⟨2,0x1c76fc215588146cb4be,0x110101010012,[.raw 2 0x35dddf7 27 0x53a0a390f370a3605340533052d052b1e2406210e1d2817013502]⟩,⟨2,0x1a322ab1c099ebaf1be4,0x110121010010,[.raw 2 0x35dddf7 23 0x193a05390a310a2d052c1e24061d021b020d0f13013502]⟩,⟨2,0x4beb7a313b290031956,0x121101011001,[.raw 2 0x375dd7d 17 0x53a0a35052e0220021f061d0a0d013902]⟩,⟨2,0xd59264b6e29251b6ce8,0x110102001110,[.raw 2 0x35dff57 21 0x13102053a233305321e2d01280a240a190c183c11]⟩,⟨2,0x1e4df2cffd0d16f8a332,0x100101211000,[.raw 2 0x37ddd7f 17 0x1370205360a22021d0218021604150f0d]⟩,⟨2,0x1a236c21c14b79b41972,0x2110010001110,[.raw 2 0x35f7f57 42 0x13a013601310609883301be3101dc2f0f2e142a06f0241821062001b61d01bc186a170c140c130b911b]⟩,⟨2,0x50c381e61aca5dc54c16,0x101101210001,[.raw 2 0x375ddfd 39 0x643a03c237193606d2353233323203c22c032a0c29019624322202fc1d07841901390134013106]⟩,⟨2,0x3a84c8ddb55560a48dca,0x1001002110001,[.raw 2 0x1f7f5fd 21 0x13302053a053905370a31041f021b0218020d0f11]⟩,⟨2,0x657bce81f091d157b342,0x210101001110,[.raw 2 0x3dddf57 37 0x1310207e83a03c237079d3606d2353233323203c22c032a0c29019624322202fc1d078419]⟩,⟨2,0x1935a6c5eb9a654839a,0x1210010001110,[.raw 2 0x1df7f57 39 0x13a0136013106643a03c237193606d2353233323203c22c032a0c29019624322202fc1d078419]⟩,⟨2,0x53d43742db0afa6d2072,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5360a22021d0218021604150f0d013702]⟩,⟨2,0x1ec76c7932ebcf96f0dc,0x1011012000111,[.raw 2 0x1d77fd5 25 0x539053505330531052d0a2b0221021d0418020e0f15013702]⟩,⟨2,0x297588f4133e14afd06c,0x1020010100110,[.raw 2 0x1ff77d7 17 0x13902053a0a35052e0220021f061d0a0d]⟩,⟨2,0x12446a428565a97b883c,0x111021000011,[.raw 2 0x357dff5 25 0x132020a3a05390535052e052d052c1e240221021a06181915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14795.length) := [(0x1c0a97525708e5dc7968,14,14),(0x8a726db4f344acc920f8,16,54),(0x15e0315fb70372ea6542,17,44),(0xfe3c9c3041e7af4381c8,17,48),(0x38ac35883c1dce3f70a8,18,46),(0x167231538502b88d864e,19,46),(0x973a53631eb616be75f8,19,48),(0x7f030993cf3f6d0dfd90,19,51),(0x22e26a0be2912c95b5ee,19,54),(0x2e51ce2d06966c50d956,20,55),(0x100d4c85edb17b4bc7510,20,57),(0x3bf17cd0467bbdb6d77c,21,29),(0x2b0e1a401c1b8a009e0c,22,25),(0x1586391c3ff14f6c3f7a4,22,57),(0x2ffa88fd64ffbfef539c,24,24),(0x1c80270cbe7f3cad4504,24,32),(0x594b9cf8fd1a19aa5a4,24,42),(0x42ef8f6057ea3e3f3d4,24,44),(0x1ffa5f2e0b601170a7dc,24,47),(0x7aefcb9c99ae143fdd7c,24,51),(0x7a72e77bba764db24818,26,47),(0x1105c33f782f530315150,26,48),(0x468bac1816ea2c7d2d3c,26,51),(0xbc18018ba9ac252d3b1a,26,53),(0x1ef3bbc7518fb83941722,26,54),(0xd34103056ae1f53b171c,26,57),(0x2e8c163db97172e56504,26,58),(0x14496dd7ee3d50fa5178,27,42),(0x5c209f87ecae407847a2,27,43),(0x6473995ca90eca5c01d4,27,50),(0x3155235eaae87392cc64,29,32),(0x1a902eeb0fd91473aec,29,38),(0x25f025fb65c12574435c,29,41),(0x334f32a61b19174eb20,29,42),(0x8fa7a2168677d0568ec,32,32),(0x75360f97e92675ed40a4,32,49),(0xaff180340a2a48b0b4a4,33,46),(0x28eebbe6735a056fa22e6,33,54),(0x47efa36ab4994e27336e,34,38),(0x5db387e66ff22b11776a,36,38),(0x4ec0e04af6fddee00e8a,36,39),(0x4ac23a93831bacd9cada,36,40),(0xba6905475fbac48f6a2,38,44),(0xaa8c2fc5612894c5cac,38,49),(0x22b6f08489cd5989d439,39,44),(0x1fdba3ea886962e09c59,39,45),(0x994e789373510690ca9,39,54),(0x11994e060f57e576ea30,39,57),(0x1e9053697f7a085eba15,39,58),(0x917c7252471adb1f206,40,43),(0xd3c417a6aa1c1d5a06b,40,49),(0x1732c81fb99875c67809,40,50),(0x2e905a2c07b3a15e1441,40,53),(0x137336c92cee45bb7542,40,54),(0x2f8545905c847e871439,40,58),(0x41196983b2c0f89287f0,41,49),(0x4a3cc4ccc8032bef7d51,41,51),(0x9ca7a558a0b2d4dfbfa,41,53),(0x1716b3cf07d2556e5aed,41,54),(0x5ce13520977170652e5,42,43),(0x445069fc3b6dec9e620,42,45),(0x23f36739240e940a1972,42,54),(0x8ce3334894e1677e71a,42,57),(0x532802e1c1d562bb17fb,42,58),(0xad0f09223015d7fb6936,43,43)]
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
theorem conclusion : AffineWireTree.Solves t14795 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14795

namespace W113Vega13.C00.N14797
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14797
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14797.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x343ecdc72cc8b95a1c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x1bebb9f2639a501cd5c,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013a02]⟩,⟨2,0x6a0fae5ee02304c344,0x1001010110021,[.raw 2 0x1f775fd 23 0xa3b0539053705360f340a24061d021a02191413013102]⟩,⟨2,0x12fb807f3494a8581ae,0x110101000112,[.raw 2 0x35ddfd7 6 0x13a02013402]⟩,⟨2,0x1f271d02e9ab2cae84,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13b02143914370a360f340a33052e052d1e240621041f141c3717]⟩,⟨2,0x3c642aa4762b25151a4,0x1001010100120,[.raw 2 0x1f777df 23 0x13b0205390a3705360534052b0a240421061d1e031413]⟩,⟨2,0x6b7b3817f6a22469de,0x2001010100110,[.raw 2 0x3f777d7 21 0x13b020a3605340a330a2f142e0220061f021d1911]⟩,⟨2,0x119f5d464073d293ab4,0x100102111100,[.raw 2 0x37df55f 25 0xf3705350531052d0a2c02210220021a021802111e15012b02]⟩,⟨2,0xf38eb3fb8b878596f8,0x110101211001,[.raw 2 0x35ddd7d 27 0x143914370a360f340a33052e052d1e240621041f141c3717013b02]⟩,⟨2,0x8b27037312b61389da,0x2110010000111,[.raw 2 0x35f7fd5 27 0x1360205381e371e331e3105300f2f052e192b021d0e1804143717]⟩,⟨2,0x10a7a946f5559fbecfc,0x110012000111,[.raw 2 0x35f7fd5 27 0x12d0205381e371e331e3105300f2f052e192b021d0e1804143717]⟩,⟨2,0x99de75a3db1be31c86,0x1211010000111,[.raw 2 0x1d77fd5 8 0x136020904013702]⟩,⟨2,0x2a7596d5bd87c55caa,0x1210010000111,[.raw 2 0x1df7fd5 25 0x13602053b05381e370f350a320f310a30081d041c08182815]⟩,⟨2,0xd19229414de3b43408,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x661dc6d4e6e38d64f6,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b020f3705350531052d0a2c02210220021a021802111e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14797.length) := [(0x1df93c0c46664a13258,13,29),(0x25b3df7c80ec4a250c,14,29),(0x40b9b5e2e512662f1c,14,36),(0xa8ea773e0f45dc7b0a0,14,54),(0xba6a09e688ff5198b5e,14,55),(0x175ee46bc4f68b99a7c,16,24),(0x262d7bcb750062be38,16,46),(0xcca089d885c5cbe998,18,24),(0x41148a6d94444f1b4f2,18,46),(0xdb4e4057402003731c,19,24),(0x1a8d794d619b37117cc,21,54),(0xa429a6ed85b2c36e6,21,59),(0x27cf64d75deac734934,22,24),(0x84b2c12b934331296e,22,50),(0x56892983f769dfcff08,22,52),(0x53d199cab983de4a20e,22,54),(0x5abc47cd414c648ae94,22,55),(0xf29a579194c8cf82ca,22,56),(0x720cedb4af05b1e8f8,22,57),(0x79c9bdfcc38b567d84,23,29),(0x713c16f64b266babda,23,46),(0x1b513bb122f411e7078,24,31),(0x16b97a337267bd25b74,24,33),(0x2338947a87df37da4c,24,40),(0x43126ce2862a9b1862,24,42),(0xa1afb67fa847ce2a62,24,47),(0x4fcf75f5a3af83de740,24,55),(0x20964d7e032889d4a80,24,57),(0x435741c4042ab78f594,24,58),(0xa429a6ed85b2c36e6,25,51),(0x39ebe81a18340d8b836,26,56),(0xb0d4f97ac9442daeee,27,45),(0xd1676eba5c9c5f8a60,29,29),(0xdf1cb89daf548160b8,29,31),(0xa94f62aa0ff210e250,29,33),(0x223da36554539f8d9e,29,39),(0x2c6b97b8ffe560108e,29,40),(0x2df14926ffa90512f8,29,42),(0xc36dd50906fd21cba4,29,43),(0x15d641e70a8e076c8d6,29,46),(0x48a1db85dfeeb6ebca,31,43),(0x594d4310237969037e6,31,46),(0x23da9a36d865be9328,31,54),(0x3a5123e3544725811c,32,32),(0x3cab40d51f316697a7c,32,34),(0x5a08284fc52497444d4,32,55),(0x467572c1aa6c36cfe4e,33,46),(0x95b6f62fa9d60892cc0,33,54),(0xf2b1c57542d92ffb7e,34,48),(0x1a7ea4e38dbeafbec9,38,54),(0xe06067d8d98261248d,38,57),(0xa1b9a17794688fad6,39,59),(0x1b8be9241f9eeb5f60,40,46),(0x6aa3b365685a983abb,40,50),(0x48480a61fd96a7cf07,40,52),(0x81ec3855d42a5af668,40,53),(0x189a129adcf95d576f,41,46),(0x22cf66c8b678ab9820,41,51),(0x56bc940733e88f0852,41,53),(0x4bce549b83b94a0dca,42,50),(0x67accdf9961161246,42,54),(0x845743fb29991a43c4,42,57),(0x21f68572f5a49a8c4c,42,59),(0xad7dc1d208d40a06d64,43,43),(0x4ea3621377f128287e6,44,51),(0x7974d7dda9ec2a949b2,45,58),(0x4f6e63a2e40f7c1a89a,46,56),(0xcd955e07522e58ea3bb,47,48),(0x2386ec8adf120d880a2,48,48),(0x4cb3a2669cb8277aee2,48,56),(0x644bce4873e22e676ce,50,53),(0xfacf225f994ed09169,52,52),(0x7ee43a9c1dc7f9380bd,53,55),(0xaf66fb7aad0d266968c,53,57),(0x2dd458f62cae113471e,56,56),(0x25980365081ac9e4234,59,59)]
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
theorem conclusion : AffineWireTree.Solves t14797 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14797

namespace W113Vega13.C00.N14798
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14798
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14798.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2826f56992e97c8,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x149d4051e048b6f4,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013a02]⟩,⟨2,0xce7d3097d765ba0,0x120101011001,[.raw 2 0x37ddd7d 8 0x13b020139020904]⟩,⟨2,0x272ae5b781fc878,0x110101000112,[.raw 2 0x35ddfd7 6 0x13a02013402]⟩,⟨2,0x9112ccf12903c5c,0x110012000111,[.raw 2 0x35f7fd5 27 0x12d0205381e371e331e3105300f2f052e192b021d0e1804143717]⟩,⟨2,0xab27f1ab40358,0x100102111100,[.raw 2 0x37df55f 25 0xf3705350531052d0a2c02210220021a021802111e15012b02]⟩,⟨2,0x732af2e7b66f40c,0x110101010012,[.raw 2 0x35dddf7 21 0x53b0539053705360a240221061d02191411013502]⟩,⟨2,0x522becfe95b89b4,0x2110010000111,[.raw 2 0x35f7fd5 27 0x1360205381e371e331e3105300f2f052e192b021d0e1804143717]⟩,⟨2,0x1f4ad5ddb018f8c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x136020137020904]⟩,⟨2,0x2f1ee8af76fe188,0x1021010100110,[.raw 2 0x1f777d7 8 0x139020904013b02]⟩,⟨2,0x2c851d089f812e4,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b020f3705350531052d0a2c02210220021a021802111e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14798.length) := [(0x6a0ca284f6e310e0,3,56),(0xe6b9582994da500,13,49),(0xaaeece3f769c30,14,29),(0x14f0a2d9b5817f4,14,48),(0x14b6538254045020,14,54),(0xa2ce27838c03cc0,17,48),(0x574bca78c6ce46c,18,57),(0x152a23f8d5e55c14,19,48),(0x4a1eb80e9d3fdb4,20,54),(0x63a2789a1ce2d94,21,48),(0x4f72fbcc24163d8,22,48),(0x8ed4c7c2068c4e4,22,50),(0x12a0e68ceefcc820,22,54),(0x18e6a4ce6b9a32a0,22,55),(0x16ac052cb7c5efbc,22,56),(0x415daba6ce95b0,24,24),(0x37a21a4597e7830,24,29),(0xe9d60a4e055dc0,24,34),(0x2821e085deabf68,24,42),(0x212e108e8dfc021c,24,47),(0x469fe0121951c614,24,49),(0x1141b0dc63161294,24,53),(0x315e8422b992578,24,55),(0x1b645675d363c134,24,58),(0x5b631222559b3dc,25,43),(0xab4b47b1e08ae0,26,46),(0x16ab5d859a7974f0,26,48),(0x98bd1042c0f0190,27,48),(0xa9a1b54258ebdd4,28,50),(0x4766cac4fa9fd0,29,29),(0xd033b31c4e6ae8,29,42),(0xd08dacc1a97922c,29,43),(0x39f0e51e48919d0,29,44),(0x52edea7f3f1daf8,29,48),(0xb47ccae3f43d78c,29,49),(0x29ef4796dc894f8,29,54),(0x6fd8db7c1b9a1e4,29,57),(0x2d3e23a0b856d438,29,58),(0xca9615d52f7fd48,31,57),(0x15aab7e641eb4c28,32,34),(0x46641d70c0cb518,32,55),(0x61ee46f97110c,33,46),(0x4b7b285dc14339c,33,48),(0x28a5f522f6637612,33,54),(0x2a60541d2b0a7c34,34,46),(0x73834e195a35468,34,50),(0x66d89037efc9f9cc,34,52),(0x529a0fdcf475fbc,34,56),(0x9fae483ed428adbc,36,43),(0x29755b42424e744,39,50),(0x1939d79982a8236,39,54),(0x64d39373e89c9da,39,57),(0x515048b73be5a,40,50),(0x3537007e1f827b4,42,50),(0x2328a379623e1b,42,54),(0x97420b32cbd562,42,57),(0x21eab769139277c4,43,43),(0x86479acd1f7d0aa,43,48),(0x24185cb0faac15cc,46,47),(0x1223847667f7e224,46,49),(0x16889f0bbe52b70c,46,53),(0x43a16e207504a36,46,54),(0x3f11716b7ff917ba,46,55),(0x1292d55f05f1f2d2,46,58),(0x32365af13a693db0,47,48),(0x1b740d160382db28,47,50),(0x227b60514776480,47,54),(0x3a12f7b190fa699c,47,56),(0xd4ef2204f88218e,47,57),(0x136b55770f30e62a,48,58),(0x345bdd9d8692c714,49,55),(0x1b6548885f74063e,49,56),(0x5478a9b2b82527a4,50,53),(0x4efbfbc67ab8d724,52,52),(0xd28408398e33db6,53,56),(0x880ba5345f1681aa,53,57),(0x10001ee874057fe0,54,54),(0x292cbfc70670bd35,54,58),(0x2370da0e2dfaeae8,55,56),(0x1ac3c333cb15b30,56,56)]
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
theorem conclusion : AffineWireTree.Solves t14798 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14798

namespace W113Vega13.C00.N14802
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14802
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14802.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xee6559bf5ebea34626,0x110101010002,[.raw 2 0x35dddff 8 0x13a020135020104]⟩,⟨2,0x1028b316757806638a,0x110101010012,[.raw 2 0x35dddf7 8 0x13b022404013502]⟩,⟨2,0x4d3421d940705b5288,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x268696fd6a421c82aa,0x1001012110001,[.raw 2 0x1f775fd 29 0x53a0a3805370a34193305301e2d0a2b01280a23101910184b19013102]⟩,⟨2,0x4f49a22737d89c5d54,0x110102001110,[.raw 2 0x35dff57 29 0x13102053a0a3805370a34193305301e2d0a2b01280a23101910184b19]⟩,⟨2,0x87f23e71249de7c04e,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0xe95fdc6dbcdc637c2,0x100102111100,[.raw 2 0x37df55f 25 0xf3705350531052d0a2c02210220021a021802111e15012b02]⟩,⟨2,0x4fbf69bb2ad3426398,0x111001010012,[.raw 2 0x357ddf7 8 0x13b020135022404]⟩,⟨2,0x17efc4e659f9750c2c,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1330201310222020706]⟩,⟨2,0x2cfe944645fc3b1232,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b020f3705350531052d0a2c02210220021a021802111e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14802.length) := [(0x1f1688027d176fa1c34,1,44),(0x3eacdc4ed8f5e2628d2,1,45),(0x45fe1de3e411e2c31ea,1,48),(0x6c3bbbe5cacb4ce4bc,13,54),(0x14bdf9455e40d7ba0c2,13,57),(0x459d601e854fb82b4,14,24),(0x8649c81695e153f75c,15,53),(0x44c1147832a5fd0b52,16,48),(0x8d8dd2e7791c4adbfa,16,54),(0x1c6bb2ca5afbd6cf48,17,24),(0x25923e17052269b5c0,18,24),(0xacd8a34d5b07dd93c4,18,54),(0x8ba3afdc56438f3f8,19,24),(0x28a32f93e4c3a70274,19,48),(0x24ee594b755896dd9c,19,54),(0x35132961ebecc00ae8,20,48),(0x449de86b7ccc354f24,21,34),(0x54a1f9dcc1bbae4628,22,24),(0x17991c4420ca8f1e6c,24,26),(0x11da45bfaa80bff148,24,39),(0x2d04ff0e7ae3cf8210,24,47),(0x89bbba4b8693a7d1ee,24,49),(0x10b2b1453ec0056db7e,24,53),(0x3356bfe866110530b48,24,57),(0x938c4d5bcbaaa9f76c,25,29),(0x10d19107752f288e608,25,48),(0x74155c2235ea95187a,25,50),(0x178e81c558d16f009e0,26,48),(0x1620772ffd72968a71c,26,49),(0xc3baec30b3808c2c90,26,54),(0x3ae09367d3aef47caa,27,54),(0x87c264ca4c32ec562e,28,54),(0x17fe05ae4af7b39b42,29,48),(0x3700e1fced6c5db950,29,54),(0x170c9df8d4d3321a22c,29,55),(0xd014cff500ddb1066,31,48),(0xf6ec55394f91280264,32,34),(0x1814a58ba72fba5022,32,39),(0x7cb246230486b6b7f0,32,47),(0xde713ecdfe4f5e7e96,32,49),(0x11a5f4b1d85e24b48d0,32,55),(0x1de7d4303af0001d15c,32,57),(0xfba21234077a1be87c,33,54),(0x2dd41cc3fb4a6c1f6,33,55),(0x441d0f239ff679af48,34,38),(0x14d32eea45b8dadfc62,34,45),(0x5a3b01f2543087fe16,34,56),(0x55a72c582ebd73380,35,39),(0x989ea7153a56080ea6,35,53),(0x80ff19be849257bf6a,36,38),(0x34dcddef504540fc6c,36,46),(0x1345777dd01188a2f64,36,50),(0x5170bc2a3381ea7d3aa,36,58),(0x10e013f5001885aaa0,38,54),(0xb7542a27878469d61,38,55),(0x4529cc7b1026fa6496,39,43),(0x14f2dcc93ef9ed791c,39,46),(0xb87108c6341f634e6,39,48),(0x27fc5088bf36ef3ead,39,50),(0x1ac355e6d6d780727,39,54),(0x237305a6be3a964840,39,58),(0x114fdb1caf38020d6,40,54),(0x56ea44644c82f99fc,41,43),(0x891a3238d7e18f25a,42,50),(0x1f17f08311e6be9522,43,43),(0x583ddb04b49a3af2d97,43,58),(0x13a8013af5a9b21bca8,46,53),(0xe81bcef51a31ce1620,46,55),(0x12455a888eebf550550,46,57),(0x4514b67373c67ddd23,47,50),(0x262c3a07ec7f4b2f5f8,47,58),(0x8be049f0b10996932e,48,49),(0x310f252167c3386c3f1,49,49),(0x44e14604b7f46da07f5,49,59),(0x2160e47c7b70623940f,50,53),(0x1a3431b1f48734aaffa,52,52),(0x32ac5e6b3ecf45d30c1,52,53),(0x604ec2cea998276f505,53,59),(0x6ef61acf45413145cc,55,59),(0x4c81169c16e0948f735,57,58),(0x2b24a07b2b9a5dad73f,57,59)]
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
theorem conclusion : AffineWireTree.Solves t14802 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14802

namespace W113Vega13.C00.N14803
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14803
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14803.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xca6280d5b7b3d273aa,0x110201010011,[.raw 2 0x35fddf5 23 0x13a0201040f3b0a390a35053205310530041806141e11]⟩,⟨2,0xbb2424df561b6d7a8e,0x110101010002,[.raw 2 0x35dddff 8 0x13a020135020104]⟩,⟨2,0x1f604fe3798a18c7b2,0x1001210101110,[.raw 2 0x1f77757 21 0xf3b0a39053205310530041a061414011411013a02]⟩,⟨2,0xaa53ed9cd4533063f2,0x1001010101112,[.raw 2 0x1f77757 8 0x135020104013a02]⟩,⟨2,0x44df26347cf80670d4,0x110102001110,[.raw 2 0x35dff57 27 0x13102193b193a193401963319327d2d042801263c19321802ac15]⟩,⟨2,0xbf09b77b9894075b58,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x57021de31a49eaba0a,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0xff08117c11c3b8f6b6,0x210101001110,[.raw 2 0x3dddf57 38 0x13102053b0f3a01be39643702fc3602e83401c33201c330502c03290390220619501804b51b]⟩,⟨2,0x10c3ad2c92a0512a090,0x1001010101102,[.raw 2 0x1f7775f 8 0x13502013a020104]⟩,⟨2,0x13ee8667b131b41e28,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0xe916559f0d0141904e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b020404013202]⟩,⟨2,0x1c99df75f89451d68f4,0x2000110101100,[.raw 2 0x3fd775f 23 0x13b020536053305310530052e041d021a0216020d0f13]⟩,⟨2,0x990daa0d789b08bdb2,0x1001012110001,[.raw 2 0x1f775fd 27 0x193b193a193401963319327d2d042801263c19321802ac15013102]⟩,⟨2,0xab95bd481e5b98c67c,0x2111001010011,[.raw 2 0x357ddf5 23 0x536053305310530052e041d021a0216020d0f13013b02]⟩,⟨2,0x12eb09d340a98f441c,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020138020104]⟩,⟨2,0x5bb32308c18b3605d4,0x101201010011,[.raw 2 0x377ddf5 10 0x139020104013b020a04]⟩,⟨2,0x4ade27e210c1e2668,0x101201010001,[.raw 2 0x377ddfd 10 0x13902013b020a020106]⟩,⟨2,0x38f75a6e5227577c54,0x200101111000,[.raw 2 0x3fdd57f 8 0x137020136020904]⟩,⟨2,0x4c41a82af745f4ccf4,0x100102111000,[.raw 2 0x37df57f 8 0x13702012b020204]⟩,⟨2,0x925d402f207331afa6,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b020f3705350531052d0a2c02210220021a021802111e15]⟩,⟨2,0x2ec7e630a2d8668bf0,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013702]⟩,⟨2,0xf2219160fa0bc658a,0x1000102111100,[.raw 2 0x1fdf55f 12 0x13b01330131020408013202]⟩,⟨2,0x15b57198c8d20d850,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14803.length) := [(0x34c19d3878db4892320,13,48),(0x7ae03fb318490d32c0,13,51),(0x234b9487a5b1e396896,13,53),(0x306079d0dd60ae0b820,13,54),(0x73f5fa79837dd480e8,14,25),(0x1959dd946db2d7baf4,14,46),(0xbb5377f8bb33f7530,14,54),(0x11eaab3d2b39af4e09a,14,55),(0x2aa8a8eae5426891e3c,15,53),(0xa7824ded5d058d18f0,16,32),(0xdc31e384ebf36b0566,16,48),(0x831c14f9108e6f9928,16,54),(0x72371e49f17561574c,18,54),(0x54b5cd7e15084548a0,19,32),(0x9bc771e6e2ece785e8,20,24),(0x2e351ff444418f1e,21,50),(0x166b87ec3aef2dea74,22,30),(0x394476a7007a1690a3e,22,45),(0x4ebc56de7c0b8577f4,22,59),(0xe0ffb4109f346339b8,24,32),(0x4c41e39463021b864,24,39),(0x48ed2e9eb7b4cc94de,24,42),(0x2fd5959ca68fb5ed1de,24,47),(0x31cb4f9b3ea3afd0862,24,55),(0x5f6cf94c0f76b8bcda4,24,59),(0x169a93b6a986fe0b228,25,29),(0x14e6901cedd68cc5cb2,25,48),(0x102904f409b00dcd1e2,25,50),(0x831c14f9108e6f9928,25,54),(0x1630e78b01cc75a30dc,26,26),(0x5f50908d8d45a43ae0,26,32),(0x14f77a294e7c84a1ac8,26,35),(0x5911f26cfb06a13e59a,26,48),(0x319e42118d13778608e,26,52),(0x26bfea260039f4d0cf8,26,53),(0x1c6cafee639dcdf4b8c,26,54),(0x1a6add1fda9c7228c92,29,55),(0x31ee6cdf17c545f1138,29,57),(0x13e9ac9fa43a55840c6,29,59),(0x4baa7d6e4e23adfbb2,31,50),(0x1308ea48777187f670c,31,54),(0x27c0608fd414c03d190,32,47),(0x4259aae673bf3128aa0,32,55),(0x1ba7495055931264f8,32,57),(0x4aef3841e43591fe7e,33,46),(0x179dbb04f313d2612bc,33,48),(0x4f8f83eb047d6b259be,33,54),(0xa017d860367a3891c6,33,55),(0x15bc99167d7f7b4cc18,35,39),(0x1e789dddd1ff6fcc26,35,40),(0x31a0ae09fabc8731ac,35,41),(0x41b628e896256316ba,35,42),(0x334e7a837d21041c8a,38,49),(0x12c10c6ae62f67e5ee,39,43),(0x35466edfd32601c701,39,50),(0x35f244c390f3335561,39,54),(0x972f8823671ed7b43,40,45),(0x15ce7936b84eeffe67,40,50),(0x8b45511327cdc94652,40,52),(0xc21b8171901015008,40,54),(0x11c7b2ccfeec4b3b6c,40,58),(0x39f07d8781b6199a1a,41,43),(0x3224eee123e873389e,41,48),(0x35296e2dde7f6a51f5,41,56),(0x9fa9e58a99a456436,42,43),(0x13ff8a4f17ca839c6f,42,50),(0x728850614390728f1e,46,54)]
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
theorem conclusion : AffineWireTree.Solves t14803 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14803

namespace W113Vega13.C00.N14804
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14804
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14804.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x20afcf713b94d96,0x1002010101110,[.raw 2 0x1ff7757 23 0x13a0214380f340a320530052e02200c1d06180a0a2313]⟩,⟨2,0xbb8c7f0aecebbe,0x100102111100,[.raw 2 0x37df55f 25 0xf3705350531052d0a2c02210220021a021802111e15012b02]⟩,⟨2,0x4971db2548c65c,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0xc7b12e11c01388,0x110101010201,[.raw 2 0x35dddfd 8 0x138020404013a02]⟩,⟨2,0x3ef03be7acd1e0,0x1000210101110,[.raw 2 0x1ff7757 25 0x13a02240414380f340a320530052e02200c1d06180a0a2313]⟩,⟨2,0xfd539270946c0e,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x19c4ed4018f06f0,0x110101000112,[.raw 2 0x35ddfd7 8 0x138020104013402]⟩,⟨2,0x26087c2ff242c12,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b020f3705350531052d0a2c02210220021a021802111e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14804.length) := [(0xfcae5ef1f0bf44,13,36),(0x3746e5d113c4aca,13,54),(0xaccfbd496d4b3c,15,43),(0x37fc0a8ad82908,16,57),(0x224cc1bbae33956,19,54),(0x34a16fa8c347d18,20,54),(0x172d019219c41d0,22,44),(0x71f2f917caabd52,22,55),(0x151f0c6f8312d2c,24,29),(0xc9603b9048bbf24,24,34),(0xe104fd3f31f0e34,24,36),(0x28c87aca6f8b0e,24,42),(0x33a7b91e2afd5d4,24,43),(0x23e20001b1327a4,24,47),(0x3cdc442126f2da6,24,49),(0x32af3cc73e2a7c8,24,50),(0x132e74f6e0be770,24,55),(0x1485aa04c4ac622,24,56),(0x77d55c22a8e64a0,24,58),(0x1b47ddca0d721bc,25,29),(0x96de9c6f97dade,25,46),(0x114436d3861e380,25,48),(0xea7fb4f95d4bb6,25,56),(0x2696c71181ee9fa,26,54),(0xc57c7567047240,29,29),(0x3199714dc70f5f4,29,36),(0x42c1dd3d94758ec,29,44),(0xa8e5b93479c562,29,45),(0x312ebd172f379b6,29,54),(0x29dca8762354d38,29,55),(0x18fedccd1fb968c,29,57),(0x2e9d421125a5f34,31,54),(0xcb74efe4434e734,32,34),(0x40de982909f5db8,32,36),(0xab61149eadca7c,32,45),(0x42dc2ba287c8e5a,32,55),(0xe26da0d8902904,32,56),(0x13690dcd74511096,34,43),(0xd317e4274190eec,34,45),(0x64cbff08ed318a,34,48),(0xb697a97dbe416a2,34,50),(0x2a54e09f692ca8e,34,51),(0x10d72d777968614e,34,56),(0x19bcef9da90570e6,36,43),(0xd5574d7b2318470,36,46),(0xc9cce86708fc42e,36,48),(0xb73bdbc06413c38,36,50),(0x11e0ac4021bcbbd2,36,56),(0xb16fba644c50,39,54),(0x3ab356b8be43f4,39,57),(0x5c8af291314d19,40,50),(0x1b0de99334710,40,56),(0xe0a517c1e2abf,40,57),(0x11f5b901f39197,41,50),(0x901924322d141ea,43,43),(0x490cdb74cec253c,43,46),(0x110f8eccf28c43d,43,48),(0xfb90bfc8ab3645f,43,50),(0xbc15b54c13186a,43,54),(0x7b1d74f144337af,44,49),(0x6ffd8da28d92957,45,49),(0x543f7444145b986,45,56),(0xe31a4c6c9bea1d,46,50),(0x52747be7fa78da0,46,55),(0xa8831576902196,46,57),(0x7aa63b1fa25d1b,47,48),(0x6c99335b83a546b,47,54),(0x20cf8e46fe1c13d,47,57),(0x2b38c05dfcdb0ff,48,52),(0x13039e1379f920e,48,55),(0xa17b7d8494a4c5f,48,57),(0x8adb5f8e8ef25ac,48,58),(0x4f34e409e8a240e,49,49),(0x75c66ce3d1952fa,49,58),(0x6874114cf98d02,50,50),(0xb930295acf10dd2,52,52),(0x18c39b21d16daf0,52,55),(0xebc3d9dd5ae558,52,56),(0x471b8b716450028,54,54),(0xca911fd556fabc0,54,58),(0x54224fdd8d0fb,56,56),(0x234741ab71f21bb,57,57),(0x4708cc44511f7cd,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14804 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14804

namespace W113Vega13.C00.N14806
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14806
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14806.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x320a016fce67212b65b9c9f4,0x1002010101110,[.raw 2 0x1ff7757 23 0x13a0214380f340a320530052e02200c1d06180a0a2313]⟩,⟨2,0x802f97f946f637d7e1c73fa,0x1000210101110,[.raw 2 0x1ff7757 25 0x13a02240414380f340a320530052e02200c1d06180a0a2313]⟩,⟨2,0x1d768d151ec5d182da9ff62a,0x110101000112,[.raw 2 0x35ddfd7 8 0x138020104013402]⟩,⟨2,0x664ce913a1d845988ab7510,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0xd1e75261c74fbbee58c3088,0x110101010201,[.raw 2 0x35dddfd 8 0x138020404013a02]⟩,⟨2,0x13d465f95c62e0a6cd5eedc6,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x8232bcf1c8ae9966836fb88,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020138020104]⟩,⟨2,0x13d0dcb966024d0611c6798c,0x100102111100,[.raw 2 0x37df55f 25 0xf3705350531052d0a2c02210220021a021802111e15012b02]⟩,⟨2,0x27e80923821970291ce2809e,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b020f3705350531052d0a2c02210220021a021802111e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14806.length) := [(0x4b9168818a4e0fcc9f01b72c,13,34),(0x8a0e2f860b3213fb58b37b10,13,36),(0x7b8a5bcc6c1dfa58ddcfcb8,13,54),(0x3ba636fcbe5432115baa96ac,14,54),(0x14a154694bc4ac4848ba60ce,18,54),(0x13aa9985af94ea83062e9d04,19,24),(0xeb0eb4a71b6567b9eb89d26,19,54),(0x25bf7fba06014fe5b21cea5e,20,54),(0x1c6c9cd2f4ca94ef304854d8,22,24),(0x1dc6f28b3d05f82e32f0c410,22,54),(0x8bdd05de9a9ac0108d1d0b38,22,55),(0x89500601bc8dc8678d6e148,22,56),(0x10264e3d6d13820e3972afac,24,29),(0xe31178ceb2abe8a9541b2980,24,34),(0xec45c21c1fd579778ece806c,24,36),(0x3d0df26729ddc6170b2428e,24,42),(0x1616725a09ae823398cfacfc,24,43),(0x3421c11cde0d6410c35a93b0,24,47),(0x6df11af96d236ba6b20263c2,24,49),(0x201ab081c732a5771a6f5a3e,24,50),(0x1f55d072c957a64301231626,24,55),(0x8fa9f81e638a1c88ff66c442,24,58),(0x1a7fb64d26d69c3ff2ed9568,25,29),(0x24e1fdae2e79bf13884a3912,25,46),(0x2403673940179c10e06b9d04,25,48),(0x33656e7d900aec3e2022c0e4,25,56),(0x2d882717d9fd0b64b348311a,26,54),(0x2e7a926faf87fbfd9fa200a,26,57),(0x4716ae54e1eea4610cfd2bc,29,29),(0x4a76fd8c2d550afec1aa90b8,29,36),(0x903f088eda23b907b7a47ae,29,43),(0x50ff613aeb2dd8227e2dd81c,29,44),(0x72416b784f3d334ec1151c12,29,48),(0x49afdab568ed8b111e77d25c,29,50),(0xf318200e90f5f971c84fdae,29,54),(0xadfd636553b5baa68c843f8,30,56),(0x15aba384dbf8d19e53567ecc,31,57),(0x283b3d53c48141f5d9043a94,32,34),(0xb7f458a11f3c179547e6dfc,32,36),(0xa35126ec77f108d396cd344c,32,55),(0x3c892d5a80cedf429aea5b2e,32,56),(0x1314e98300c3c8d62a38abe0,32,58),(0x6389029f4ffb56c7bb7f72fa,33,54),(0x8835773e00a6c39428ac6da,33,55),(0x12ee29e11b4dcb0e572ff134,33,56),(0x15dd82e8b0727dd578b43b8b0,34,45),(0x5838cbeef9b6b10d4b34cd0c,34,51),(0x47d82152c7d3269ccce74460,34,52),(0x170615d9e0fc9638f40d01eae,34,56),(0x1a99e6f57001bd3a8ed482e3a,36,43),(0x102d1b880fcdc0a368035ea3c,36,46),(0xc248a0a65cccf41997851044,36,48),(0x137a2c672d8e178ca84067930,36,50),(0x1692748159dd1680cc8f365ce,36,56),(0x5669e3de3246ee15bda0f57,39,54),(0x5203a18c5322654726b6af2,40,50),(0x34c13e5bc72e19b610500f7,41,50),(0x34fc312caf6dc15e3627405,41,56),(0x3e89e2a779590bb7f4359c51,43,43),(0xdbe21d8c6f92cdf31183a38c,43,50),(0x2b68c3a0cee4d9c97606310d,43,54),(0x7a6b4f13f389fa86534f1e25,44,49),(0x1fc93f7378c898be901d1941,45,47),(0xd8203a723b1c7ced579d12a,45,49),(0x156c4b93ec29e5651be0cf860,45,58),(0x38d48f8b5e3d303a3bb03637,46,50),(0x28707cb056ab9a03e4b14b77,46,54),(0x7fb4752eb1967031ea8b8d3a,46,55),(0x60a26fe4309de4a689107a18,46,58),(0x2e4e81de5146cb986cc7a6bf,47,48),(0x9176338ae0e7e0fe84adaf87,48,52),(0xe1d56405553034b692c00d6d,48,58),(0xe26af161bddbc071190b100,49,49),(0x23ba0ee72ad725dbd4b530b4,50,52),(0x109ef2f0fa0428f219f8d8ee6,52,52),(0x592e488acb7d88bcb7752d17,53,55),(0x3603d6e82006eca7a4cb58fb,53,57),(0xc355d106b0d5aaa699a92dee,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2188dae31732ea359e1d6bc,![3,-4,-1,0,-1,1,1,0,-2,-1,-2,0,2]),(0x1aa01476a56a52f61b3214,![3,24,-34,6,27,-27,7,3,-3,1,-7,-17,40]),(0x49e3c16b5a669537f481ec,![7,-20,-18,-7,14,14,-6,10,-2,-8,40,-17,2]),(0x2ffb99e663fb48c140800c,![10,-38,-22,-24,-14,-13,22,25,-18,40,-14,18,25])]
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
theorem conclusion : AffineWireTree.Solves t14806 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14806

namespace W113Vega13.C00.N14807
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14807
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14807.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x372ee09612736106c,0x120101010001,[.raw 2 0x37dddfd 19 0x13a020a39053205310530021d041804160f0f]⟩,⟨2,0x60578f70cb257a64,0x110101010002,[.raw 2 0x35dddff 8 0x13a020135020104]⟩,⟨2,0x19c5be22ea04c9d62,0x110102001110,[.raw 2 0x35dff57 29 0x13102053a0a3805370a34193305301e2d0a2b01280a23101910184b19]⟩,⟨2,0x718ad61da9b6e620,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x11f88a17c5a29bb48,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x180b073397aef3d28,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020138020104]⟩,⟨2,0x75d09b017326208a,0x1001012110001,[.raw 2 0x1f775fd 29 0x53a0a3805370a34193305301e2d0a2b01280a23101910184b19013102]⟩,⟨2,0xeb52b3cdc6a70e5a,0x1021010101110,[.raw 2 0x1f77757 19 0xa39053205310530021d041804160f0f013a02]⟩,⟨2,0xae0edb7889d9d144,0x1001010101102,[.raw 2 0x1f7775f 21 0x13502053a0539053705360a240221061d02191411]⟩,⟨2,0x6bf7a14ed8f9d0,0x1001010101112,[.raw 2 0x1f77757 8 0x135020104013a02]⟩,⟨2,0x220f2b2d11847742,0x110101000102,[.raw 2 0x35ddfdf 8 0x138020134020104]⟩,⟨2,0xf0cb7dbc38cde59e,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d0205390f370a330f3105300a2f0f2b021d08181913]⟩,⟨2,0x3bf1b640ff928d4c,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013702]⟩,⟨2,0x40572fd840ff5564,0x1210010000111,[.raw 2 0x1df7fd5 8 0x136020137020904]⟩,⟨2,0x75198a095ffd2660,0x101101210001,[.raw 2 0x375ddfd 32 0x193850377d3505340f3205303c2c02291e22381d061908180413019b1b013902]⟩,⟨2,0x5211e79d32c52fc2,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b020f3705350531052d0a2c02210220021a021802111e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14807.length) := [(0x11b3f08dd72b63fd4,13,29),(0x6dafb8f8a91779420,13,36),(0xfbe81692ce4d1910,13,54),(0x3c2cecc86413cc052,13,55),(0x3b406701ec424246a,13,56),(0x12575562bf2adcab0,14,29),(0x317b296122166ed60,14,54),(0x35a69441afcf81b06,14,55),(0xde9680145d58f7a8,16,24),(0x22aae9e0718467ec,16,48),(0x12976089f5d950772,16,53),(0x366168640a56f6f8,16,56),(0x4a98ccefdec314f4,17,24),(0xfe38f506bbd85734,18,24),(0x10df9e69931bfab08,18,48),(0x246e70f9f4810fed8,18,50),(0x648feeaf8a13872a,18,57),(0xdf72f9176afa1190,19,24),(0xf98e9e6a58a91b42,19,46),(0x61d0b6677a9e2d05a,19,48),(0x198edc358f884184e,21,54),(0x12714f9b3e1b4a5ac,22,34),(0x47cf5ac32719d3458,22,48),(0x3e1b3e151cbe2aabc,22,50),(0x649dbcc5bf2682c6,24,28),(0x7b8754b2daff8f7a,24,29),(0xbf614e8b6ae8140e,24,32),(0x79bad2ea3270e44,24,33),(0xa27899297316e591,24,42),(0x162b3ea361c35657a,24,47),(0x113b458ec6d8192b1,24,49),(0xfbeebcea2623ca72,24,56),(0x19618dd84276a6c8c,25,29),(0x209cd565277da0338,25,43),(0x70df92f97f55eaea,25,54),(0x84244bfbcd8166,25,58),(0x64078115bb62a510,26,26),(0x20d53130886d9eb0,26,29),(0x3dbbf095d105ea69a,26,48),(0x491205912f65be240,26,54),(0xbbeb43d39f069650,27,48),(0x22aae9e0718467ec,27,54),(0x8e8c56d715cd3ac0,29,29),(0x38ccf56d73c3eb8e4,29,44),(0x7eb9c89766c61ba6,29,51),(0x14d60d1b828c093e0,31,46),(0x17a9748edda4c77cc,31,48),(0x269b766e526644476,32,47),(0x71163688c8f343122,32,55),(0x549778573864f0ec,33,33),(0x143d37c9e62f1686a,33,49),(0x856855e41aeff735a,33,54),(0x552fe7c02e16672d,38,49),(0x46a221c364bb0870,38,54),(0x15a37cfc7d3eccf6,39,43),(0x3b5dc19568a8da0,39,49),(0xdf07248c204b71a,39,50),(0xecf4edc11c568723,39,57),(0x439d3819ae228043,40,50),(0xed9fab9d2aa7165,40,52),(0x38d57e2c1f5ebf0d,41,43),(0x265a95d58cb3aa65,41,48),(0x2e2ccfba7b7625c7,42,48),(0x113bea50e11ce2d36,42,50),(0x3ca3cbeb555e57e7,42,54),(0x7b0e6f1274d148f3,42,57),(0x730834a3084005c80,46,47),(0x1e37f52e0784f03e8,47,48),(0x3328ab2d5efa310b9,47,50),(0x49c0b5a4add56c9de,47,57),(0x324b3021e26cdecf6,50,53),(0x10e39797944b55983c,52,52),(0x3eaff4c84edbb5bff,52,53),(0xb286966ebcb60976b,53,57),(0x45e451a39da69da4,56,57)]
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
theorem conclusion : AffineWireTree.Solves t14807 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14807

namespace W113Vega13.C00.N14816
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14816
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14816.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x693a737,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x833741c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0xae695e2,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013102]⟩,⟨2,0x988528f,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013602]⟩,⟨2,0x45abd21,0x110110201110,[.raw 2 0x35d7f57 21 0x53d053205311422021f021e041802100f11013302]⟩,⟨2,0x6ce4f12,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013202]⟩,⟨2,0x5d19a02,0x2100101111000,[.raw 2 0x37dd57f 10 0x1300224020306013a02]⟩,⟨2,0x196450e,0x2011010000111,[.raw 2 0x3d77fd5 10 0x13a0201300224020306]⟩,⟨2,0x6ed9b9,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x13302053d053205311422021f021e041802100f11]⟩,⟨2,0x5650141,0x110001020011,[.raw 2 0x35fdff5 22 0x13d02012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14816.length) := [(0x33dc7,0,0),(0x68155,0,1),(0x67f42,0,2),(0x67cdb,0,3),(0x67ec9,0,4),(0x6819f,0,5),(0x67ce7,0,6),(0x67f8c,0,7),(0x67b0a,0,8),(0x67bd2,0,9),(0x68107,0,10),(0x67fd8,0,11),(0x67cc7,0,12),(0x33f76,1,1),(0x67ba5,1,2),(0x67f8a,1,3),(0x68604,1,4),(0x67d64,1,5),(0x67b56,1,6),(0x67c73,1,7),(0x67def,1,8),(0x67a35,1,9),(0x67f44,1,10),(0x681b5,1,11),(0x67ba6,1,12),(0x14738457,1,57),(0x33e6e,2,2),(0x67e6f,2,3),(0x67e53,2,4),(0x67d16,2,5),(0x6803e,2,6),(0x68180,2,7),(0x681fc,2,8),(0x6809c,2,9),(0x67d49,2,10),(0x67f42,2,11),(0x67ce3,2,12),(0x33eb7,3,3),(0x67fb2,3,4),(0x68083,3,5),(0x67db9,3,6),(0x67f9d,3,7),(0x67cd3,3,8),(0x67b97,3,9),(0x67ffe,3,10),(0x67f17,3,11),(0x67daa,3,12),(0x15fa303d6,3,34),(0x10654228,3,47),(0x117e54d8,3,48),(0x2062c46b,3,57),(0x641ea14e,3,59),(0x33ea0,4,4),(0x680a2,4,5),(0x67c74,4,6),(0x67c63,4,7),(0x6774f,4,8),(0x68279,4,9),(0x6827a,4,10),(0x67f89,4,11),(0x67d24,4,12),(0x33e00,5,5),(0x67ed1,5,6),(0x67d99,5,7),(0x68062,5,8),(0x67fb0,5,9),(0x67d7d,5,10),(0x67f28,5,11),(0x67edc,5,12),(0x340b3,6,6),(0x68065,6,7),(0x6822c,6,8),(0x67d7e,6,9),(0x67cd9,6,10),(0x67c48,6,11),(0x6810a,6,12),(0x33e63,7,7),(0x681d6,7,8),(0x67fd6,7,9),(0x67c67,7,10),(0x67bb6,7,11),(0x68385,7,12),(0x33fb3,8,8),(0x68210,8,9),(0x67e13,8,10),(0x67c18,8,11),(0x68139,8,12),(0x339fc,9,9),(0x67d41,9,10),(0x67f66,9,11),(0x6801d,9,12),(0x33f71,10,10),(0x67fd3,10,11),(0x67de2,10,12),(0x34008,11,11),(0x67ea1,11,12),(0x33dab,12,12),(0x9f17bf0,16,34),(0x80e00696,24,34),(0x22689b41,24,43),(0x2725fb29,24,47),(0x1900931,24,48),(0x1df14dc0,24,49),(0x1a3a04fa,24,59),(0xed4f3ef,24,61),(0x1dbd36f,25,34),(0x4e311b8,25,48),(0x25c5c6f,25,58),(0x78d82ff,26,48),(0x18d7d4,31,48),(0xaf0a9821,34,35),(0xcc4bf875,34,36),(0x3fc85370,34,43),(0x5d3833f7,34,52),(0x1061091b4,34,53),(0x8a07066e,34,59),(0x112d0277,35,47),(0x145db742,35,48),(0x4741eeb0,35,58),(0x1f3ceb15,36,46),(0x33d5b806,36,47),(0x8e972838,36,48),(0x566bd356,36,49),(0x7e7675cc,36,57),(0xa836ed2f,36,58),(0x67db8,39,48),(0x475748,39,51),(0xa72e7b,39,61),(0x736d1cc0,43,52),(0x14764fd1,43,54),(0x4d8848a8,44,47),(0x383d15bd,44,48),(0x3a37c087,45,47),(0x26c2f8c3,46,49),(0xaa1141a,46,51),(0x2399b63,46,52),(0x7f0e181,46,59),(0xca05a22,46,61),(0x3f2ad97,47,51),(0xa65f2de4,47,52),(0x15076e57,47,54),(0x26c8ed8e,47,60),(0x408fd4d8,47,61),(0x177fab3d,48,51),(0x5edcc8ce,48,52),(0x2429d093,48,54),(0x208660f4,49,52),(0xb885029a,49,53),(0x4327a3ce,49,54),(0x75c04013,49,61),(0x2dcde80e,50,50),(0x60bf7ad2,50,53),(0x441304c,50,55),(0x4db325da,50,58),(0xb8beb667,51,53),(0x4bf75fb7,51,58),(0x5608a6e0,52,57),(0x1ec35b09,52,59),(0x27c98288,53,61),(0xbd75eca,54,59),(0x2bbf51cf,58,59),(0x1cb79027,58,61),(0xc9f41a2,59,60),(0x600bdb9e,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(82154,![20,-21,6,-10,-13,-26,-5,7,35,40,-20,36,-7]),(0xae5c3,![2,15,-20,-17,11,-4,3,12,-12,6,10,8,-40]),(0x710c7,![24,-11,-27,13,12,-40,8,22,6,32,-10,34,-28]),(0x413f4,![17,37,-7,12,32,2,-33,-33,-40,-8,18,21,-11]),(0x3e4da,![12,23,5,4,-33,-9,7,-8,-14,40,7,-5,28]),(0x6cd31,![2,-26,-32,-9,-9,-9,20,40,32,33,-7,5,-39]),(0x1c527a,![26,7,-1,21,-4,-13,-1,-24,2,40,-6,-4,6]),(0x27246,![25,-35,-6,6,38,-25,-6,-14,40,-34,-21,6,16])]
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
theorem conclusion : AffineWireTree.Solves t14816 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14816

namespace W113Vega13.C00.N14817
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14817
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14817.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x103f2a0673c5eb75f5c162,0x110102001110,[.raw 2 0x35dff57 25 0x13102053d0a390a340a3305300a2d052b021e041904181915]⟩,⟨2,0x2107629ec20e6fb7185c40,0x1001020111001,[.raw 2 0x1f7f57d 10 0x13402013d0135012d06]⟩,⟨2,0x5f48c8638217ae9bedd96,0x1001010121001,[.raw 2 0x1f7777d 19 0x13402053a37373c351e31052c012a16205a0f]⟩,⟨2,0xf6ef1973beb896f189b20,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x21839ca1faaa40259e1d6,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0xd19ec50105fba981607ba,0x1001012110001,[.raw 2 0x1f775fd 25 0x53d0a390a340a3305300a2d052b021e041904181915013102]⟩,⟨2,0xd81cbebd0c477d9841460,0x110121000110,[.raw 2 0x35ddfd7 10 0x13d0135012d06013402]⟩,⟨2,0x3240913e12efba40ee9d5a,0x120101010001,[.raw 2 0x37dddfd 14 0x13902013d013a0135022302030a]⟩,⟨2,0x23cd13f2a2ec461d427e2,0x110201010001,[.raw 2 0x35fddfd 8 0x13902013d020104]⟩,⟨2,0x292486f5b7ec0b89974c6,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013d01350133020308]⟩,⟨2,0x1e0fe1ab5d4fc5a853932,0x110012001111,[.raw 2 0x35f7f55 12 0x12d020304013d0135013306]⟩,⟨2,0x42c608f41558df3a5b2b8,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013602]⟩,⟨2,0x48f0e8ea82731bb067b74,0x2110010000111,[.raw 2 0x35f7fd5 12 0x13b02013d01350133020308]⟩,⟨2,0xe7582cd08cf1f30e2c1a8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013202]⟩,⟨2,0x2748b7ffeab5e6f11d926,0x1001010120110,[.raw 2 0x1f777d7 12 0x13d01370135022308013802]⟩,⟨2,0x4ba2995c6076cad2b9476,0x1001010121110,[.raw 2 0x1f77757 14 0x13d01370135022302030a013902]⟩,⟨2,0xb059258742c509e01ad2,0x1001120111000,[.raw 2 0x1f5f57f 10 0x13d0135013406012d02]⟩,⟨2,0x36fa644198ba392c8afd6,0x110110201110,[.raw 2 0x35d7f57 23 0x53b0535053205311e22021f041e04180a031413013302]⟩,⟨2,0x590bdd6851cd78c0ff142,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x13302053b0535053205311e22021f041e04180a031413]⟩,⟨2,0x36f36f84509e2e37d818,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13d01350133020308012d02]⟩,⟨2,0xca5babcfaf50e2e161d94,0x2011010000111,[.raw 2 0x3d77fd5 10 0x13a0201300224020306]⟩,⟨2,0x555f2780c5b15b02c967a,0x1021010000111,[.raw 2 0x1f77fd5 12 0x13a02013d01380135022308]⟩,⟨2,0x1b42a78a1e5f0c419bc0c,0x1021010101110,[.raw 2 0x1f77757 14 0x13d013a0135022302030a013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14817.length) := [(0x2f71559ef89da718d1d874,14,59),(0x664e85456bdd8bd3d1060,15,59),(0x15cffa2b58602a2c81a49c,16,45),(0x14eb7021d88b6f89a501f6,16,48),(0x2533d5641597ca5df7f942,17,53),(0x13047715c5aa6482428830,17,59),(0x880fe1b72d366bf74e6ea,18,46),(0x384deee1ebc2f496971d6,18,48),(0x180babe4fd7c06340eec2e,18,53),(0x40a2f8a57c37fee64dc338,18,55),(0x42976b05dcf299a7f18aa0,18,60),(0x303e5a4252c00164ba8bb8,19,35),(0x2abc3e455d71c94800e588,19,48),(0xcf007819db8608866474c,19,55),(0x1c7226ae7ed413c5ee400,21,48),(0x3045fb6dab232af2a67104,22,36),(0x99305652442b2c49f5d14,22,48),(0x50f94837290e29fe0e33c2,22,59),(0x15344f1a0b8bd54050e916,23,48),(0xed73b79b99d16667e678,24,27),(0x561f5e65f0ef106697c08,24,34),(0x2a87334bc621d901275da,24,42),(0x2112a4ac9485452e1c00c2,25,43),(0x1198c7e1b7c5f60b25c2ae,25,47),(0x19b932c303ca5d6b4a8544,25,48),(0x32dfa5ef0132f5c65dd9a4,26,34),(0x18aad44f006c6b2b44af86,26,54),(0x24b7911c518c2631601c6a,26,59),(0x4f3271726004814b5d9ff8,27,50),(0x19c3e53b85dfcf8544ee78,28,53),(0x14c39946bad63aa7f2e812,28,59),(0xc4f0b65d9af0a862918b0,29,55),(0x2dcdaa6166e3f8f4e477aa,31,46),(0x14f2ba7791228c95ec04b4,31,53),(0x87de17d8462c4984acbb6,31,59),(0x1e42461dca1392d0fbbc6,31,60),(0x176ae8107fdcffb37155f4,32,49),(0x3bc76f3e166d83e54fecee,33,48),(0x265b9d1020c5b69064aef4,33,49),(0x2f01f0793edb20956d1342,33,53),(0x75d7984aec01538c27198,33,54),(0x1f17d42569609592d3c59e,33,59),(0xe96d7ed5faa61a6c50672,34,38),(0x1619cadce285fc5c615fce,35,39),(0x1d3b63bda1fd0e3ae4dd0,35,41),(0xf8f33cd7240a4dc9d144a,36,38),(0x8b3fda18e0ed865dba422,38,47),(0x4372b7d5d6b8b5420e3a9,38,50),(0x166e45fd9f19e60ae6acf,38,57),(0xb6d782826e8b6af9925b,38,59),(0x20660e95c837acbd57efa,38,61),(0x437ad228142d9778b2ee5,39,45),(0xf0476c004d26731898ce,39,48),(0xdc67734df20010d49f27b,39,49),(0x17806efa58954256a6d6d,39,51),(0x102567e5bf302c856348b3,39,61),(0x312072f268a77cf98117f,40,51),(0x6aef9594289358f3f7a9f,40,52),(0x120b0007f2c2b7de1689,40,58),(0x2de22f6e5a775decd2e84,41,48),(0x347cc41afad172538f7b,41,58),(0x3adbc7cadd9bfb85423a,41,61),(0xeff88e45232642c1fa92,42,49),(0x33e3c4a0299d5137abecb,42,50),(0xd6eaad06374cb29d3da54,42,53),(0x4b7773db3465ba38e75e9,42,58),(0x562f98992561a896891f7,42,61),(0x46d638c1a8fc25d7063a01,54,54),(0x1663776fc7d5821af7b9a9,56,56)]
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
theorem conclusion : AffineWireTree.Solves t14817 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14817

namespace W113Vega13.C00.N14818
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14818
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14818.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x384e608f8032911d1fb4f4,0x1001010110021,[.raw 2 0x1f775fd 34 0x503c053b053a0f390182374b353c340532053002290298223a19061802d41b013102]⟩,⟨2,0x68834907eb46e4d10ee15e,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x7f17eb9561a5dde3c5fc5c,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013102]⟩,⟨2,0x2dcdb48e1a37a89dc14e60,0x1001010111002,[.raw 2 0x1f7757f 14 0x13402013c013a01390131012c0a]⟩,⟨2,0x2a3b16e9239b3c72fbd790,0x1001010121001,[.raw 2 0x1f7777d 19 0x13402053a37373c351e31052c012a16205a0f]⟩,⟨2,0x8253916c01f5766c23b4b6,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d020f3c0a3905350a330f310530052b022008180f13]⟩,⟨2,0xaf0eb60c2f942339b81e4c,0x110101000112,[.raw 2 0x35ddfd7 14 0x13c013a01390131012c0a013402]⟩,⟨2,0x32d56483ca317a808d432,0x110102001110,[.raw 2 0x35dff57 8 0x131020133020704]⟩,⟨2,0x504470fd0e7dfe34f0ae94,0x110101001120,[.raw 2 0x35ddf5f 34 0x13102503c053b053a0f390182374b353c340532053002290298223a19061802d41b]⟩,⟨2,0x28e49a6c302d43df9cd594,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0xfbd76b25f8535a18fa5848,0x120101010001,[.raw 2 0x37dddfd 25 0x13902053c0a3a053505320a31052e1e230618021602141415]⟩,⟨2,0x2461fce317f6895f8d2e8c,0x110101020001,[.raw 2 0x35ddffd 21 0x13902053c053705350a311423021a0618020d0f11]⟩,⟨2,0x456ab657d73e4fd6fe5fac,0x110101010002,[.raw 2 0x35dddff 8 0x13902013c020204]⟩,⟨2,0xd8353cd94080c7fb5e7bd2,0x110201001011,[.raw 2 0x35fdf75 37 0x13c0139013106193b02933a4b394b351932193001fa2c042a062964221e1902a218058a19]⟩,⟨2,0x5f91a6b3d0155b50d81a80,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13a02012c020304]⟩,⟨2,0x25be5c90ea940bf0a84e44,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x37ddf4fec8b6723d67bf82,0x1001210101110,[.raw 2 0x1f77757 30 0x1fa3c4b37323501af314b2c042a01270a1f641828140a1302de17013902]⟩,⟨2,0x6003a44a8809112f2ac99c,0x1001010101112,[.raw 2 0x1f77757 8 0x13c020204013902]⟩,⟨2,0x22cff87456e3d05ca21eb4,0x1001010121110,[.raw 2 0x1f77757 21 0x53c053705350a311423021a0618020d0f11013902]⟩,⟨2,0x135ccd125d98cac1d96a76,0x1021010101110,[.raw 2 0x1f77757 25 0x53c0a3a053505320a31052e1e230618021602141415013902]⟩,⟨2,0x733594cd80f388582b93b8,0x2011010000111,[.raw 2 0x3d77fd5 10 0x13a02013c012e012c06]⟩,⟨2,0x629ac2896925352dadd60,0x1011010021011,[.raw 2 0x1d77f75 12 0x13a01350134020308012c02]⟩,⟨2,0x1d0ae99f712f38c19ea548,0x110101020110,[.raw 2 0x35ddfd7 19 0x53a37373c351e31052c012a16205a0f013402]⟩,⟨2,0x37b0a6c16862eb74a2f960,0x1001102111000,[.raw 2 0x1f5f57f 23 0xf3c0a3905350a330f310530052b022008180f13012d02]⟩,⟨2,0x26c9b77d807cc44c6b25be,0x2110010000111,[.raw 2 0x35f7fd5 23 0x13b020f3c0a3905350a330f310530052b022008180f13]⟩,⟨2,0xb4c5f014283a582991c266,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013202]⟩,⟨2,0x26fbb7098cac90aedadc7e,0x110101020010,[.raw 2 0x35ddff7 8 0x135020134020204]⟩,⟨2,0x5f03b4af7dbbc83830fb14,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x13302053c053505320a31052d1e22021f021e0418020f1415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14818.length) := [(0x17675f7b86ea84691d9e95a,14,59),(0x413706c5168dcb7acaf34a,15,54),(0x961ea16120264324024dc8,16,22),(0x440839ba7d98255f1ecc94,16,32),(0x1ad6665d2c6ec8d4ab2024,16,35),(0x138e34815f9519566223c44,17,59),(0x161225b9cbbcc18567f15e8,18,46),(0x239759fa30aa8e645cf7ec,18,48),(0x4db467466f5e29b90a5388,18,53),(0x25e926a113dd10e23d04be4,19,48),(0xbfae632c2266322383f21c,20,35),(0xb61a01b0ccf47ce997a112,20,44),(0x3b2876310b53d9a8db45e8,20,45),(0x1985ba7dcfb17e5924edae,20,48),(0x18b67a10bd5b9a189d00c4,22,25),(0x19b741e39c754969fd686a6,22,59),(0xda4ed70e4f4771a1509e8,22,60),(0x4147c5ccc939ae3e94cf2c,23,53),(0x15b4e53df7ce0a9ad61296,24,38),(0x1ef241bb99a53c3a29d5dc,24,39),(0x1cb08d0e22633a65b59b88,24,42),(0x9b73cf74179a2ef7fa3e0a,24,44),(0xb8b7b1f3ad622505bf6e4,25,25),(0x239b7c466e08a380796d2,25,43),(0x190636d97c2cd6a09a4b05c,25,51),(0x34a90b036b6d73d536cb32e,26,48),(0x33eb94397d5c9d85a1bfa,26,54),(0x37fcfe5f3f5758eda2fe274,26,59),(0x3ab0ca65fd2fdd12a0ba918,26,60),(0x29a546cae0ece44435e584c,27,50),(0xc09cb6d4bf9c5a7fc61e06,27,53),(0xefae06c584b122382a13d6,29,55),(0x861205367c0e15fdc3e1de,30,58),(0x1425b5b2694a148faa78002,31,59),(0x33ac23ad5db5f4e0cc8028,32,46),(0xbcbc7c733793fa81afc304,32,54),(0xefbbd262ba27cc63e77afa,33,48),(0x45370122baf8423671cbccc,33,53),(0x80907a5369442413ba86,33,54),(0x14818619655ac22a8358484,33,59),(0x7bd6fe38a4866f98bbef7e,34,38),(0x2e8eeecb7b366df51e5d16,35,39),(0x1dcf77ce2fab630f909d7e,35,41),(0x1235525c00fc49db9a3cb6,35,42),(0x7b4da7c80faa5721991388,36,38),(0x37d02d7e25314aac01aad5,38,44),(0x3539a65f2cf00cd51ab7d3,38,60),(0x2c5d27b70c5919ce45b19,39,39),(0x84a3598d575910cc25a20,39,49),(0x116208085ddb2759be8173,40,43),(0x2b48ca2b045af558de914c,40,50),(0x17ac9b76553b38f3ef451f,40,51),(0x58be45454427b7fd29c085,40,52),(0x17d5d9a5bba4d9c24ae0de,40,57),(0x25763812240f5a2339ec7f,40,58),(0x909977e2ce71cebf7a483,40,60),(0x1ab0d4349dec0ab1d3a7f1,41,48),(0xc8a8c46f428bdd70a2db1,41,50),(0x1d5eb43e7f04efd15ef061,42,45),(0x31cf11c8a7b7ab8e160c0,42,48),(0x669ff36fadb58fd0cfa32d,42,53),(0x3782fe880f333f2806772e,42,58),(0x1aecd985c197326ac36c104,54,54)]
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
theorem conclusion : AffineWireTree.Solves t14818 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14818

namespace W113Vega13.C00.N14819
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14819
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14819.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xabf3c64,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x6d59c3f,0x1001012110001,[.raw 2 0x1f775fd 31 0x53b05390f342d330a320a302d2d0a2b01281e240a230c1914185a1b013102]⟩,⟨2,0x7db8652,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x72bcf74,0x1102111000,[.raw 2 0x3f5f57f 8 0x13b02012d020c04]⟩,⟨2,0x1fbb27b,0x110101001210,[.raw 2 0x35ddf77 10 0x13102013a0134012c06]⟩,⟨2,0x7ae617e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013202]⟩,⟨2,0x1f6fd1,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13b020c04012d02]⟩,⟨2,0xed615d,0x1110210000111,[.raw 2 0x15f7fd5 10 0x13a0224020b06013b02]⟩,⟨2,0xa2012f0,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013602]⟩,⟨2,0x37ae501,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013b02]⟩,⟨2,0x2acbe7e,0x110110201110,[.raw 2 0x35d7f57 25 0x53505320531052d1e22021f021e041802100a031415013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14819.length) := [(0xae193,0,0),(0x15bef6,0,1),(0x15c45d,0,2),(0x15be92,0,3),(0x15c304,0,4),(0x15c0f6,0,5),(0x15c09e,0,6),(0x15c202,0,7),(0x15c365,0,8),(0x15be69,0,9),(0x15c01c,0,10),(0x15c282,0,11),(0x15c362,0,12),(0xae312,1,1),(0x15be47,1,2),(0x15c682,1,3),(0x15bf7a,1,4),(0x15c346,1,5),(0x15c354,1,6),(0x15c08a,1,7),(0x15bfb9,1,8),(0x15c7a5,1,9),(0x15c386,1,10),(0x15bfc0,1,11),(0x15be60,1,12),(0xc90ebf6,1,53),(0xadebe,2,2),(0x15c08f,2,3),(0x15c183,2,4),(0x15c1a2,2,5),(0x15c1a6,2,6),(0x15c755,2,7),(0x15bf75,2,8),(0x15bf37,2,9),(0x15c45d,2,10),(0x15c48b,2,11),(0x15c12b,2,12),(0xae268,3,3),(0x15bf8a,3,4),(0x15c32b,3,5),(0x15c365,3,6),(0x15becc,3,7),(0x15c1bc,3,8),(0x15c96c,3,9),(0x15c17c,3,10),(0x15bddc,3,11),(0x15bcc4,3,12),(0xae0f4,4,4),(0x15c16e,4,5),(0x15c152,4,6),(0x15c3d0,4,7),(0x15c21e,4,8),(0x15c038,4,9),(0x15c1c0,4,10),(0x15c2ae,4,11),(0x15c134,4,12),(0xae0d1,5,5),(0x15c1d1,5,6),(0x15c0cc,5,7),(0x15c103,5,8),(0x15c24f,5,9),(0x15c22d,5,10),(0x15c18d,5,11),(0x15c251,5,12),(0xae0f8,6,6),(0x15c09c,6,7),(0x15c148,6,8),(0x15c240,6,9),(0x15c22f,6,10),(0x15c19b,6,11),(0x15c269,6,12),(0xadf00,7,7),(0x15c4ea,7,8),(0x15bf4c,7,9),(0x15bdda,7,10),(0x15c0b6,7,11),(0x15c46c,7,12),(0x1d81cbc6,7,58),(0xadfdc,8,8),(0x15be54,8,9),(0x15c3d3,8,10),(0x15c47b,8,11),(0x15c3e2,8,12),(0xae235,9,9),(0x15c4cf,9,10),(0x15c1a9,9,11),(0x15c39a,9,12),(0xadf8a,10,10),(0x15beb6,10,11),(0x15c03c,10,12),(0xae024,11,11),(0x15c09a,11,12),(0x240649e5,11,58),(0xade45,12,12),(0x179400cf,13,58),(0x3fae867,15,34),(0x231496ed,16,34),(0x829ccd,16,49),(0x22d7229,16,51),(0x126c7c9e,16,57),(0x189ce30,18,58),(0x10ea0b4,19,58),(0x338c21b,21,53),(0x747634c,22,53),(0x99ad0a01,24,34),(0x5cc4ae7,24,36),(0x40ec734f,24,43),(0x11b5b4b6,24,47),(0x25021587,24,49),(0x1ab0599,24,57),(0x1e3ed433,25,34),(0xc848e28,25,58),(0x1afff4bf,26,34),(0x2125849,26,49),(0x95c120c,26,58),(0xf84a7d1,29,53),(0x10754cd,30,34),(0x7f77213,31,58),(0x174c95b4,32,34),(0x11020748b,34,35),(0x3db67ac,34,39),(0x4d923c9e,34,46),(0x621f5ff3,34,55),(0x41e3adb1,35,46),(0xd4f0d241,35,47),(0x578b9e48,35,48),(0x5f1715f5,35,49),(0xa8cdc9cd,35,53),(0x4c66363b,36,46),(0x360ba03e,36,48),(0x15023eb,36,49),(0x3589deac,36,53),(0x2407509,36,54),(0x4e0b90c2,36,58),(0x323a456,39,51),(0xb27255f,44,48),(0x497dbbc,45,47),(0x4d1d03b7,45,53),(0x8b32ea51,45,58),(0x5cff029,46,46),(0xd06e270,46,51),(0xaa3c16d,46,59),(0x60f565f,47,50),(0x2c050dd5,47,52),(0x67271742,47,55),(0xac1a29b2,47,57),(0x9176928,47,59),(0x12c30aa3,48,51),(0x6be24a90,48,55),(0x10628081,48,57),(0x1ddaf732,48,59),(0x9abc7a8f,49,53),(0x41536f36,49,54),(0xec76e22,49,55),(0x362073e8,50,50),(0x13d87173,50,52),(0x17782e2e,50,53),(0x2e0bddd5,51,53),(0x1f66e052,52,57),(0x14aa790e,52,58),(0x7823611,53,53),(0x19663efe,53,57),(0x8caec5f,53,59),(0x14f13cc5,55,57),(0x16929c73,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x79359,![24,-15,-20,-3,8,-11,-11,20,-3,32,1,23,-40]),(0x2d64030,![2,-4,2,-4,1,-1,-1,2,1,-4,-1,2,2]),(39521,![23,-37,15,-37,14,-9,-9,17,11,-40,-10,15,16]),(0x824451a,![1,-1,-2,-2,-1,1,1,2,0,2,0,-1,-4]),(0xb9efb,![5,-10,-19,-15,-10,8,8,21,3,25,1,-8,-40]),(0x1c015,![10,-7,-40,20,-5,-1,-1,37,-32,-21,35,29,14])]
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
theorem conclusion : AffineWireTree.Solves t14819 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14819

namespace W113Vega13.C00.N14822
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14822
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14822.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1fb35,0x1001102111000,[.raw 2 0x1f5f57f 25 0x53c0a3a0a330f3105300a2f0a2b0219061802141915012d02]⟩,⟨2,0x1e32e,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,33952,0x1001012110001,[.raw 2 0x1f775fd 31 0x53a05390a342d330a320530282d0a2b012814240a230c191418551b013102]⟩,⟨2,4084,0x110101021000,[.raw 2 0x35ddf7f 26 0x13c0203c23701af2c042a0b2902de22282001dc1a4615078411]⟩,⟨2,0x3be85,0x120101011000,[.raw 2 0x37ddd7f 19 0x13c02053905371422021604150214020e140f]⟩,⟨2,0x294f7,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013202]⟩,⟨2,64079,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x216ea,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013602]⟩,⟨2,92822,0x110110201110,[.raw 2 0x35d7f57 23 0x53c0537053205311e22021f041e021802101413013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14822.length) := [(2477,0,0),(5276,0,1),(5166,0,2),(4626,0,3),(4817,0,4),(5335,0,5),(5740,0,6),(5017,0,7),(5425,0,8),(5495,0,9),(4850,0,10),(4726,0,11),(5013,0,12),(2700,1,1),(4706,1,2),(4930,1,3),(5255,1,4),(4903,1,5),(5108,1,6),(5237,1,7),(5161,1,8),(5227,1,9),(5468,1,10),(5154,1,11),(4767,1,12),(0x6ada2,1,55),(2910,2,2),(5682,2,3),(4773,2,4),(5377,2,5),(4786,2,6),(5353,2,7),(5279,2,8),(5063,2,9),(4764,2,10),(5368,2,11),(5390,2,12),(2714,3,3),(4981,3,4),(5463,3,5),(5242,3,6),(4977,3,7),(4855,3,8),(4967,3,9),(4848,3,10),(4994,3,11),(5854,3,12),(0x216768,3,53),(2832,4,4),(5014,4,5),(5441,4,6),(4556,4,7),(4643,4,8),(4805,4,9),(5405,4,10),(5065,4,11),(5569,4,12),(2600,5,5),(4781,5,6),(5388,5,7),(5324,5,8),(5128,5,9),(5019,5,10),(5335,5,11),(5083,5,12),(2336,6,6),(5325,6,7),(5264,6,8),(5078,6,9),(5396,6,10),(5504,6,11),(4615,6,12),(2746,7,7),(5428,7,8),(5554,7,9),(4889,7,10),(4809,7,11),(4967,7,12),(2898,8,8),(5601,8,9),(4791,8,10),(5018,8,11),(4543,8,12),(2757,9,9),(5067,9,10),(5112,9,11),(4543,9,12),(2714,10,10),(4908,10,11),(5281,10,12),(2443,11,11),(5503,11,12),(0x78cd6,11,49),(0xfa362,11,55),(2917,12,12),(0x83e6b,12,24),(5663,13,47),(0x4c987,14,49),(0x6a7b2,16,34),(0x255f7,16,49),(0x46d91,16,55),(0x19e1c,16,59),(0x577f1,16,60),(0x29ac1,19,49),(0x2cc6b,19,60),(0x5494c,20,36),(24255,20,60),(0xa9697,22,36),(1477,22,39),(0x3ce35,22,47),(0x424a8,24,36),(0xa45a2,24,43),(0x2896e,24,48),(0x83790,24,49),(19163,24,51),(0xa1b8d,24,58),(72771,26,47),(5403,26,48),(0x1bd56,26,53),(66878,27,60),(0x32297,29,50),(88368,29,60),(0x22bbf,31,53),(0x6e19a,32,47),(36674,33,47),(0x47a49c,34,36),(0x2f83c,34,39),(0x6d734,34,48),(0xc9743,34,54),(0x1f67c3,34,55),(0x31581a,34,58),(0x104460,34,60),(0x2c42c,35,39),(0x2659d1,35,47),(0x48047,36,36),(0x26016f,36,49),(0x437011,36,51),(0xd91e0,36,53),(0x1ad470,36,54),(0x1739b9,36,60),(53035,37,49),(24996,39,51),(25048,39,59),(11881,39,60),(0x3beec,46,47),(0x48052,46,49),(0x2e529,47,48),(0x4398b,47,51),(0x1bee21,47,52),(0x105372,47,54),(0x142900,47,55),(0x41095,47,59),(0x99175,48,49),(0x142fb5,48,51),(0xcf34d,48,55),(0x81477,48,58),(0xc2ac1,49,53),(0x11b22a,49,54),(0x113952,50,55),(0xf7eba,50,60),(0x5a83b,51,53),(87208,53,55),(0x1403f8,53,58),(74569,54,54),(0x7c60e,54,58),(0xca882,55,58),(0x7e74d,57,58),(0x9e750,58,59),(0x149a51,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(441,![4,-17,22,-13,5,13,21,-40,7,-7,-29,2,18]),(1751,![20,7,-2,-21,-27,5,8,21,38,30,-13,-8,-40]),(585,![30,-8,-11,25,13,-19,-40,22,3,-9,18,29,-21]),(897,![4,23,-40,-28,23,-17,14,-15,-8,0,25,-5,-15])]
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
theorem conclusion : AffineWireTree.Solves t14822 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14822

namespace W113Vega13.C00.N14823
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14823
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14823.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x195e5,0x1001010111002,[.raw 2 0x1f7757f 10 0x13402013c0139013106]⟩,⟨2,0x1e45c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013202]⟩,⟨2,0x40ffc,0x110101010002,[.raw 2 0x35dddff 10 0x13902013c013b013a06]⟩,⟨2,0x201cc,0x1001102111000,[.raw 2 0x1f5f57f 25 0x53b143a05350f330f3105300a2f0f2b081802141e15012d02]⟩,⟨2,67861,0x110102001110,[.raw 2 0x35dff57 31 0x13102053a05390a342d330a320530282d0a2b012814240a230c191418551b]⟩,⟨2,84520,0x110101001120,[.raw 2 0x35ddf5f 10 0x13102013c0135013406]⟩,⟨2,38157,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x28f31,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013602]⟩,⟨2,16061,0x110110201110,[.raw 2 0x35d7f57 27 0x53b053a053505320531052d1e22021f021e041802101417013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14823.length) := [(16467,0,0),(31337,0,1),(32614,0,2),(31394,0,3),(32103,0,4),(31100,0,5),(31132,0,6),(31255,0,7),(31648,0,8),(31832,0,9),(31200,0,10),(33050,0,11),(31413,0,12),(16000,1,1),(31309,1,2),(32019,1,3),(31734,1,4),(31788,1,5),(31725,1,6),(31768,1,7),(31446,1,8),(31251,1,9),(32033,1,10),(31407,1,11),(32286,1,12),(16257,2,2),(31288,2,3),(31889,2,4),(31268,2,5),(31327,2,6),(31383,2,7),(31825,2,8),(32028,2,9),(31282,2,10),(32692,2,11),(31195,2,12),(16044,3,3),(31761,3,4),(31818,3,5),(31747,3,6),(31765,3,7),(31429,3,8),(31278,3,9),(31930,3,10),(31428,3,11),(32215,3,12),(15949,4,4),(31516,4,5),(31526,4,6),(31560,4,7),(31537,4,8),(31605,4,9),(31521,4,10),(32133,4,11),(31716,4,12),(15973,5,5),(31899,5,6),(31871,5,7),(31774,5,8),(31588,5,9),(32011,5,10),(31087,5,11),(31959,5,12),(15922,6,6),(31840,6,7),(31804,6,8),(31562,6,9),(32052,6,10),(31110,6,11),(32010,6,12),(15915,7,7),(31728,7,8),(31607,7,9),(31967,7,10),(31233,7,11),(31916,7,12),(15981,8,8),(32044,8,9),(31607,8,10),(31579,8,11),(31276,8,12),(15982,9,9),(31728,9,10),(31866,9,11),(31529,9,12),(15854,10,10),(31102,10,11),(31555,10,12),(16580,11,11),(31305,11,12),(15850,12,12),(0x156eb7,12,49),(16122,13,49),(0x3ed27,14,53),(0x5f0e3,15,49),(0x158b3f,16,35),(0x32779,16,51),(0x9e968,16,59),(0x21818,17,49),(4142,20,58),(0xfe8ad,24,34),(0x20e2b4,24,36),(64950,24,43),(0x45262,24,47),(0x89e79,24,48),(0x11ef5a,24,50),(0x35695,24,58),(0x1d80c,27,53),(0x2f5e1,29,50),(0x4397f,29,60),(0x584d8,32,36),(0x8ada0,32,47),(0x2c2f5,32,50),(0x2b6a8,32,60),(0x5a2495,34,36),(0x9f517,34,46),(0x113693,34,50),(0x1b1355,34,55),(0x34d1ea,34,58),(9604,35,39),(0x2ef101,35,47),(0x33d3df,35,48),(0x182446,35,60),(0x254296,36,48),(6432,36,51),(0x1c6b9a,36,53),(0x404585,36,57),(11176,39,57),(36771,43,43),(50926,44,48),(0xebc14,44,49),(78373,44,50),(0x78b0d,45,47),(0x2d845,46,46),(0x188b23,46,47),(0x28e2f,46,49),(0xef20e,46,58),(0x10a2da,47,51),(0x2e054,47,54),(0x6ec01,47,55),(0x1db7f,47,58),(0x24b84,48,48),(0x3a97f,48,49),(0xc3e0c,48,51),(0x7843a,48,53),(21798,48,54),(0xe46d1,48,55),(0x38ff1,48,60),(0x125b18,49,53),(0x41761,49,54),(6677,49,55),(0x9a310,49,57),(0x18956f,50,50),(0x95287,50,51),(0xc1255,50,53),(0x1a5737,50,57),(0x54568,51,53),(0x6442d,51,55),(0x38a65,51,58),(0x3bec8,53,55),(0x479f2,53,57),(0x148bcb,53,58),(0xd0dc9,53,60),(0x5a8ab,55,55),(64325,55,59),(0x3d4e7,57,58),(0xf1b0f,57,60),(0xea425,58,59),(0xdd809,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(551,![18,34,-12,36,23,-7,-8,-5,-40,-35,-6,21,31]),(22343,![4,-1,3,-1,1,-2,-2,-1,0,1,-2,4,-1]),(313,![37,-14,30,-13,10,-17,-16,-13,2,9,-16,40,-14]),(893,![5,23,-5,13,-1,10,19,10,-15,16,-31,-4,-40])]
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
theorem conclusion : AffineWireTree.Solves t14823 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14823

namespace W113Vega13.C00.N14825
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14825
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14825.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x19c826a42eade6231a008a,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x124dac3e5d78c2a9d1e9698,0x110101020001,[.raw 2 0x35ddffd 25 0x13902053c053705350531052b1423021a061802100a030f15]⟩,⟨2,0x363a92aade32ac9c6d7b64,0x100101211000,[.raw 2 0x37ddd7f 19 0x13a02053905371422021604150214020e140f]⟩,⟨2,0x7664ad303526f5465396fc,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x444ccfe33c9abcd7ccce,0x1001010121001,[.raw 2 0x1f7777d 23 0x1340205390f3714350a310a2c042002160214020e1e13]⟩,⟨2,0x238340a0f7cf6b4e7f6882,0x1001010110021,[.raw 2 0x1f775fd 25 0xa3c0a3705350a340a2b0a2428220619021802102315013102]⟩,⟨2,0x9ab1178fdd20bbe059150e,0x100101210000,[.raw 2 0x37dddff 22 0x13b02012a01290128012701261421141a461601af11]⟩,⟨2,0x5f5d743e9ee3aa8cb4a8a6,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d02053c0f3a0f330a31052f052e0a2b061804141913]⟩,⟨2,0x3d18bbd0ce2a569e29e74c,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b02053c053a053605330531052c0a230220041f04181415]⟩,⟨2,0x1ed1daa9fcbb87172a28f0,0x1001102111000,[.raw 2 0x1f5f57f 23 0x53c0f3a0f330a31052f052e0a2b061804141913012d02]⟩,⟨2,0x2efbf836e22f4af1e11962,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013602]⟩,⟨2,0x32c28fbd72cd3ff53011ac,0x110102001110,[.raw 2 0x35dff57 21 0x13102053b05341e331e2d052b01280a190c183c11]⟩,⟨2,0x4144cbaa8efbbcfcb33a2c,0x110101001120,[.raw 2 0x35ddf5f 25 0x131020a3c0a3705350a340a2b0a2428220619021802102315]⟩,⟨2,0x49fac48c9266f99dd00a7c,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x13302053505320531052d1e22021f021e041802100a031415]⟩,⟨2,0x3a7dc9d54c203885866e98,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013202]⟩,⟨2,0x1ee18b4328c517596b68fe,0x1001010121110,[.raw 2 0x1f77757 25 0x53c053705350531052b1423021a061802100a030f15013902]⟩,⟨2,0xa5535615f0f5e7ffda8bb6,0x101001020011,[.raw 2 0x377dff5 21 0x13c0205390535052e052d0a240a23061804160a11]⟩,⟨2,0x247b2e7f93eb8e344624b0,0x101001010021,[.raw 2 0x377ddfd 21 0x13c0205350531052b14240a230418041602100f11]⟩,⟨2,0x87734473b17d7ba4aff1c,0x1011010021111,[.raw 2 0x1d77f55 23 0x5380f3705350532052e0220021806160a030f13013b02]⟩,⟨2,0x33cda4474c6f474c350c,0x110110201110,[.raw 2 0x35d7f57 25 0x53505320531052d1e22021f021e041802100a031415013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14825.length) := [(0x5d6184c5cd07856e8bfd36,13,60),(0x1253e89975e314d592cf2c,14,16),(0x4cc2606b7492a4f3f6c140,14,31),(0x5e6c08768c755d688d8cac,14,45),(0xdb526f6f7f56dccb1d97f6,14,55),(0x424f62c2a547f5924bf290,15,31),(0x18010e964e03f04fd81a2c,16,31),(0x5624811ee941ae88010a00,16,45),(0xb5d98fd6de7492b5274b6a,16,54),(0x9dd093c5919f109b75f9e6,17,60),(0x1ac0e7451edb981e90f8900,18,46),(0x8f011517fb0868f64d2e5a,18,53),(0x5b704dd348bf6909e34d62,18,55),(0x15ab0a2507ab52c096782f2,19,60),(0x30ca36da185797e24ceec4,20,22),(0x3606969b18682a42d21f3a,21,57),(0x367a71b1c883b7ee513d50,22,22),(0x11aa2bb86e41738bf260874,22,24),(0x1a32b3e2e91c5dd24bbffa,22,40),(0x12115f101a777838746212,22,42),(0x22e9a5405c3195f59bbcc4,22,43),(0x4f787a074eb609fe8702ac,22,46),(0x5834627550c719248af160,22,47),(0x6e9cf376277b87d817bdee,23,24),(0xc8911970a6c35a55da6774,23,34),(0x9bfae9552ca7fdf559c6b0,23,48),(0x33c914c0e61c44fb96fffe,24,24),(0x373936a73aa315c7f251b2,24,25),(0x5252e006586bfa880d0bba,24,26),(0x9769efb9a2caf6f8fcc83c,24,27),(0x1e5088e13ea30d3d508593,24,39),(0x13db511ef4256ba6685d2d,24,42),(0x11a9304a70af6836a20f19a,24,50),(0x9ed38aff0814fadd85902a,24,58),(0x9b3eb3c9c3d9e188d3ac66,24,60),(0x151687db734fe4960fbdb06,25,47),(0x3627241953beae1476187a,25,48),(0xcc84811231e1a09ce7f10,25,59),(0x23c888f4301fdb075caf5e4,25,60),(0x102423d8b408659d95fc1a4,26,54),(0xd5f2022dbb0d2344b91f18,26,60),(0x2713326f3eb672b8bdc45e,29,49),(0xae261c8a80e60285a4d606,29,57),(0x1539b8d5a3b615522b15b70,30,60),(0x180b7a60ffad708ff71da58,31,50),(0x76a534e5aefb7005dd293e,31,53),(0x281a3a5dc3072ae1b41468,31,55),(0xf8d670a85cc72a36fc6e0e,32,47),(0x21dbce5c04f1192dc7dc54c,32,57),(0x6c779b66d89507e676c9be,33,49),(0x52fa5d96b4da487e7e7b1e,33,60),(0x1b6c712331850af184412,34,38),(0x5ae080c8f41cdc71d88fe,34,42),(0x6d6ffc5f5bdf9f8a3ffb12,35,42),(0x45785cf757eda2ce346b60,36,38),(0x2b373f0c45e2649536598c,36,39),(0xecf226e830b01a64b7059,38,47),(0x2063cd618736aea679ab79,38,57),(0x2742f78a398980999ee1c0,38,59),(0x462c84af1f8627460046d7,39,49),(0x4f9b4200536c43754092e6,39,59),(0x1ae1c30bf740dffa1b70f0,40,43),(0xbe05e4dfd88fbc76a0e50,40,55),(0x37dac9256230d12ea843f3,40,57),(0x2e0ff571b6b1e161201787,42,43),(0xa4d166e481e4a427ef314,42,52),(0x3f3bcb2066da99281a9c44,42,53),(0x138fdae6827fbaafb96bbe,42,55),(0xfebe4ab858ca596e8e4cb,42,57),(0xc69b40db64855a1d5566e6,43,43),(0x10cbd43fee32b89fec6869,46,46),(0x34f063dbf288bc3efbf7ec3,54,54)]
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
theorem conclusion : AffineWireTree.Solves t14825 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14825

namespace W113Vega13.C00.N14826
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14826
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14826.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2a0e5082330,0x1001020111001,[.raw 2 0x1f7f57d 14 0x13402013c013b0137013201310a]⟩,⟨2,0x149dec72994,0x1001010110021,[.raw 2 0x1f775fd 17 0x13b01370134012b02220201020d013102]⟩,⟨2,0x21e523b7130,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x22a624d8590,0x100102111100,[.raw 2 0x37df55f 8 0x13a020204012b02]⟩,⟨2,0xdfe5c3152,0x100101211000,[.raw 2 0x37ddd7f 19 0x13a02053c05371422021d02160415020e140f]⟩,⟨2,0x15331cc572a,0x1001102111000,[.raw 2 0x1f5f57f 25 0xf3a05350f330f3105300a2f0f2b081802140a031e15012d02]⟩,⟨2,0xd486790e40,0x110102001110,[.raw 2 0x35dff57 21 0x13102053b05341e331e2d052b01280a190c183c11]⟩,⟨2,0x211f71031cc,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x19a840b0ba8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013202]⟩,⟨2,0x282c7456f68,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c013a013706013202]⟩,⟨2,0x11f7252d86,0x110101020110,[.raw 2 0x35ddfd7 23 0x53c0f3714350a310a2c0420021d0216020e1e13013402]⟩,⟨2,0x178ca6b2556,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013b02]⟩,⟨2,0x6a4be85f8,0x1011012001111,[.raw 2 0x1d77f55 29 0x5381e37233328310a2d282b01260a1f06180e16020e50034b19013b02]⟩,⟨2,0x9363b8a4f0,0x111021000011,[.raw 2 0x357dff5 10 0x13202013c013a013706]⟩,⟨2,0x3ad2cdd26f2,0x101201010011,[.raw 2 0x377ddf5 14 0x13b013701320131012f0a013c02]⟩,⟨2,0x79195f054,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02013a020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14826.length) := [(0x28a964e0778,3,16),(0x74587069de2,3,55),(0x10417139bbd4,9,59),(0x973b05ae1a,14,55),(0x4b4e981e654,16,49),(0x3c13671555c,19,49),(0x42cfacdec9c,20,35),(0x7795f9ff9ec,22,24),(0x85285e6f9a8,22,34),(0x61b4325498c,22,48),(0x301c7e344b6,22,53),(0x4974fde7d5e,22,55),(0x4b38331fc1e,24,47),(0x33abf437e0,24,51),(0x183c3d0a852,24,56),(0x245e3cb8a24,24,58),(0x1e4a3f24b998,24,59),(0xd7400b509ec,24,60),(0xb79f8199ab0,25,34),(0x94720928bb2,25,48),(0x49800982b68,26,34),(0x61017e138d6,26,48),(0xac60511c0b2,26,49),(0x1b3cd9d0c1a,27,50),(0x9740c9beff4,29,47),(0x2ed36cc3974,29,49),(0x29ce753d410,29,51),(0xc921f001c30,32,34),(0x1aa022acb98,32,46),(0xc19503b06b2,32,47),(0x1a25be2b73f4,34,35),(0x5fd6bf2ae0e,34,46),(0x70fa019d4f6,34,51),(0x221d0c857dfc,34,52),(0x107fb7a683fc,34,53),(0x25dcaa083d2c,35,46),(0x974236b2754,35,47),(0x9c538efc868,35,53),(0xb1e2fdc052,36,48),(0x844b61109ec,36,57),(0xf9a8b8189b,39,49),(0xa1999cc850,39,51),(0xb10438d32,39,59),(0xb847c25396d,45,54),(0xce0807d614f,46,46),(0x1ac12de128a1,46,52),(0x1611a24bd5b,46,54),(0x56a9fc5ee1e,46,56),(0x8188adae80f,46,60),(0x1206a9479ceb,47,50),(0xd48bbed73d3,47,51),(0x1b776192ee8a,47,52),(0x5882b9c5c85,47,53),(0x4e1fa71ebae4,47,55),(0xa8017dfdef9,47,58),(0x102920111210,47,59),(0x6ae616eba70,48,49),(0x227938ac25f,48,51),(0x125815f0a4c7,48,55),(0xfc5be70607d,48,59),(0x15acce8d69be,49,53),(0x9041a4816c0,49,55),(0x6a8a31a660a,49,58),(0x130687ecce71,49,59),(0x14d144a840f6,50,50),(0x67e7086f651,50,51),(0x2c531f4142ce,50,55),(0x3a6722a7517,50,57),(0x1bbf7832362b,50,59),(0x16cf1930aad0,51,53),(0x137432e2d92,53,57),(0x11e0462cebd7,54,54),(0x113ed9faaa0e,55,55),(0x289cab31e73,55,56),(0x7607d46e80f,57,59),(0xb2f0fba6be,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t14826 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14826

namespace W113Vega13.C00.N14827
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14827
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14827.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x187a0,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x287b0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013202]⟩,⟨2,0x1e5b1,0x110101010021,[.raw 2 0x35dddfd 8 0x135020004013902]⟩,⟨2,63108,0x110101012001,[.raw 2 0x35dddfd 6 0x13802013902]⟩,⟨2,64771,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,56192,0x1001010121001,[.raw 2 0x1f7777d 15 0x13402013701350131012c020a020b]⟩,⟨2,0x18cb8,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,88509,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013802]⟩,⟨2,65607,0x1001010101120,[.raw 2 0x1f7775f 8 0x139020135020004]⟩,⟨2,13031,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013602]⟩,⟨2,26942,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,45888,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,83990,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14827.length) := [(16610,0,0),(30925,0,1),(31941,0,2),(32572,0,3),(32565,0,4),(33027,0,5),(32155,0,6),(32114,0,7),(32581,0,8),(32563,0,9),(32100,0,10),(31082,0,11),(31846,0,12),(16795,1,1),(32172,1,2),(31185,1,3),(32478,1,4),(32052,1,5),(32348,1,6),(32193,1,7),(32826,1,8),(32592,1,9),(31637,1,10),(31773,1,11),(31077,1,12),(16107,2,2),(32189,2,3),(32082,2,4),(32303,2,5),(32397,2,6),(32325,2,7),(32325,2,8),(32329,2,9),(32317,2,10),(32151,2,11),(32007,2,12),(16454,3,3),(31821,3,4),(32606,3,5),(32451,3,6),(32406,3,7),(32057,3,8),(32128,3,9),(32772,3,10),(32314,3,11),(32584,3,12),(0xe221b,3,34),(16443,4,4),(32382,4,5),(31983,4,6),(31899,4,7),(32672,4,8),(32531,4,9),(31643,4,10),(31405,4,11),(31645,4,12),(16199,5,5),(32073,5,6),(31706,5,7),(31914,5,8),(31874,5,9),(32373,5,10),(32007,5,11),(33004,5,12),(16107,6,6),(32260,6,7),(31876,6,8),(31970,6,9),(32471,6,10),(32723,6,11),(32782,6,12),(16346,7,7),(31855,7,8),(32051,7,9),(32494,7,10),(33364,7,11),(32690,7,12),(16071,8,8),(32061,8,9),(31904,8,10),(32358,8,11),(32567,8,12),(16019,9,9),(32054,9,10),(32558,9,11),(32593,9,12),(16408,10,10),(32692,10,11),(32676,10,12),(16614,11,11),(31596,11,12),(15772,12,12),(28569,14,35),(0x3210b,14,51),(98151,14,52),(44684,14,57),(0x4472e,18,34),(84546,18,55),(0x57704,22,36),(441,22,39),(0x23292,22,45),(0x13a965,24,34),(0x1a37e4,24,36),(55416,24,43),(0xebec3,24,47),(0x73ea6,24,48),(0x739b9,24,49),(0xdb490,24,50),(47712,24,51),(0x4fe1a,24,57),(0x1212b6,29,36),(0x55c92,29,48),(0x32195,29,50),(0x1b07e,31,34),(0x330d6,31,46),(8315,31,55),(0x1afb4d,32,36),(0x78fec,32,48),(65326,32,49),(31331,34,48),(0x37466,34,51),(0x66efc,34,52),(0x4ac2e,34,57),(95913,35,39),(0x248c16,35,47),(0x8eae3,35,54),(0x2b3f09,36,46),(0xac08d,36,49),(11959,36,53),(0x1c0314,36,55),(0x1c5eb,43,50),(0x61891,43,52),(0xba13e,44,47),(7134,44,48),(0x3ed1a,44,49),(0x2105d,45,55),(0x732cf,46,51),(0xc1ccb,46,52),(0x15d7e4,46,57),(0x20581,47,51),(0x9b8dc,47,52),(0x171597,47,53),(0x1d9bd,48,48),(0xa2bf5,48,49),(0x32e3c,48,50),(33333,48,52),(0x766c7,48,53),(0xa1a68,48,55),(0x361a3,48,56),(0xc6130,49,53),(0x23d27,50,50),(0xf3e54,50,53),(0xb3098,50,55),(0x3ddf9,51,51),(0x88cbd,51,52),(0x27863,51,54),(0x5846e,51,55),(0x1ae08,51,56),(62400,52,52),(63755,52,55),(0x312f9,54,54),(0x57916,54,57),(54525,55,57),(0xba9fd,56,56),(0xb8349,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1186,![23,23,9,3,10,-20,-15,-16,-21,-19,-2,24,40]),(782,![11,-40,0,27,-20,10,8,12,-11,-5,23,13,17]),(540,![37,-30,-14,-8,29,-33,-21,37,14,22,-26,40,-26]),(40,![40,-18,-4,6,21,19,-10,-23,5,0,-10,-39,4])]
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
theorem conclusion : AffineWireTree.Solves t14827 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14827

namespace W113Vega13.C00.N14828
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14828
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14828.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xc37bb34e596f0,0x1001010121001,[.raw 2 0x1f7777d 21 0x1340205380a370a3505310a240620021d020e1411]⟩,⟨2,0x5515a7c41b34c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x3c3da29fb6b78,0x1001010110021,[.raw 2 0x1f775fd 23 0x138013701350234013301320224022202010313013102]⟩,⟨2,0x79550c2729962,0x1001010200110,[.raw 2 0x1f77fd7 19 0x138020534052e052d1e2414230221081c190f]⟩,⟨2,0x33a4727ffd196,0x1001010100120,[.raw 2 0x1f777df 14 0x13802013501340131012f012d0a]⟩,⟨2,0x43d66fb8ea172,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x8f3aca396aea,0x1001012110001,[.raw 2 0x1f775fd 10 0x134012c012b06013102]⟩,⟨2,0x9540edc0f89ce,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013202]⟩,⟨2,0x7333e8999f0d2,0x110101011021,[.raw 2 0x35ddd7d 14 0x13501340131012f012d0a013802]⟩,⟨2,0x31556e115a3ba,0x110101010021,[.raw 2 0x35dddfd 14 0x135012f012d0601380134013106]⟩,⟨2,0x862042281818,0x2001010100110,[.raw 2 0x3f777d7 10 0x13802012f012e012d06]⟩,⟨2,0x40968a559d9c,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0x30109fc95540c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x7527e1cad2de,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14828.length) := [(0xe49cdbe0b264a,0,55),(0xd024f439d0b60,10,51),(0x509f5b90f72bc4,11,55),(0x304046da1b4e,13,46),(0x16200f9439f920,14,34),(0x23f21660abc69c,14,45),(0x2227f00ea16f38,14,51),(0x64212164d52fe,14,52),(0x124c8d0eb6fc5c,15,47),(0x2df002997687c,15,48),(0x1620c106152c8e,15,49),(0x117326da1bcea4,16,52),(0xc6b2e9b3c1d74,17,34),(0x140d269b8d6714,18,46),(0x2af03b4b412778,22,36),(0x1d4e0a0fe887ec,22,46),(0x5c94bed8901a4,22,51),(0x16658fdf657c10,22,56),(0x1befa07b1438f0,24,35),(0x6d52fd16c8453c,24,36),(0xddf34a1a856,24,39),(0x190e2dae40014,24,40),(0x19ba0524149fea,24,47),(0x12de748644b470,24,48),(0x2ef12c33defc0e,24,49),(0x3ace3cdc5542a0,24,50),(0x1c0b17972e2e5a,24,51),(0x9b8324c33934e,24,52),(0xc0bb65e219a04,25,46),(0x4e5ccb06e9ddc,25,48),(0xb497d3b7f97a4,26,46),(0xaa225062cbae6,26,48),(0xf017af5e17370,26,56),(0x60df99fe4366,28,56),(0x1f576ce2f23300,29,36),(0x220aff148d2df0,29,50),(0x184bebb877077e,29,51),(0x26e2c1386eaac,31,46),(0xa4bfaeeed51a4,32,34),(0x2cf6dabc8e6b64,32,36),(0x69f3f8ab9b48,32,39),(0x26678f87148e,32,40),(0x106278625cb384,32,47),(0x3bb2e698a1b5e,32,48),(0x1517f2ee996a8e,32,51),(0x4a8afc8aa053a,32,56),(0x215aa2f4d736c,33,46),(0x22ff464c10a54,33,48),(0x4b064cb856e9a,34,38),(0x3a29d098e0a1ce,35,46),(0x13d81b7dbdf694,35,47),(0x343a36d75e0c,35,54),(0x61af4a4ff635b0,35,56),(0x2d346d8b278e54,36,48),(0x419e704a5db1ce,36,55),(0x49111754fe4f0,39,56),(0x1d9aad9ba7ed,40,40),(0x4c01b9f5eaa3a1,45,46),(0x74e9d3facc0ce,45,54),(0x17be40bf59e351,46,46),(0x5d1e92264bf017,46,49),(0x1689323c46c720,47,48),(0xc734a294ac88b,47,52),(0x82777e1e6e5c58,47,53),(0x55597571f6b545,47,55),(0x32d88c39b8f3,48,51),(0x39c18d03592c71,48,53),(0x1f3a87d85c7038,48,54),(0x54e791fdc4ddbe,49,53),(0x2e5440f12f459f,50,50),(0x941648556c3bb,50,53),(0x1f3a87d85c7038,51,51),(0x1c67b079ded453,51,56),(0x3509bffff1302b,52,52),(0x35bdf02d37f76,52,56),(0x65274fcee2a5e,54,54),(0x7c6963fb8547c,54,55),(0x16ce7a6bc32ccc,55,55)]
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
theorem conclusion : AffineWireTree.Solves t14828 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14828

namespace W113Vega13.C00.N14832
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14832.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1e4618a452e00,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x1dae7853c33c8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013202]⟩,⟨2,0x1accc901728dc,0x110102001110,[.raw 2 0x35dff57 33 0x131024b3a19377d3402c533193002de2d192b022a08287819018218141705bc19]⟩,⟨2,0x1c37f20fdbff8,0x1001102111000,[.raw 2 0x1f5f57f 23 0x539053705330f3105300a2f052b041906181413012d02]⟩,⟨2,0xb87df81d7d30,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x3b3f59934f88,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x19290ff714e58,0x120101010000,[.raw 2 0x37dddff 22 0x13a02012a01290128012701261421141a461601af11]⟩,⟨2,0x8b54307286e4,0x110101020000,[.raw 2 0x35ddfff 20 0x13a02012a012901280127012614215a1a01af0f]⟩,⟨2,0x163d5a95cffc8,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013602]⟩,⟨2,0xdd15809ed7a0,0x110110201110,[.raw 2 0x35d7f57 27 0x53905350a320a31052d3222041f041e021a061804102317013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14832.length) := [(0x4c1302bc72678,1,44),(0x8da088f6805cc,1,48),(0xe7b3766088dac,1,51),(0x1be766ac4ec8,14,52),(0x2a4bcce887308,16,22),(0x2b15c2dfcad00,16,26),(0x566d19b096ea0,16,35),(0xfa74bf3d6858,16,49),(0xd96181f4d0c8,16,54),(0xc9c2db4ddd990,16,57),(0x1943edd156e34,16,58),(0x37cecd589d90,18,34),(0x41365a67da0a0,19,34),(0x1c88a402b3682,19,49),(0x3a14fd4b101c,20,48),(0xf62702c01bdd8,22,36),(0x20ef06526c40,22,39),(0x3cbc39773ed74,22,54),(0xb23fb4d658a8,24,24),(0x38bb1482e868,24,25),(0x12d9e16ec85c8,24,27),(0x383fcead7ad0,24,31),(0x214b3b82229c8,24,34),(0xb0f2b244c0770,24,36),(0x6bbfc1aa14,24,42),(0x16196d1bb3904,24,44),(0x87c6765be9230,24,50),(0x4c88b6e70b7d4,24,55),(0x566d19b096ea0,25,34),(0x871b1eb51970,25,53),(0x59d5bf9069260,25,58),(0xac1530d98488,26,29),(0x1a52038edbe0,26,39),(0x3a6e8058e5278,26,50),(0x5c928fa61aed0,26,53),(0xf163c51edb4c8,27,34),(0x3c4d28ca9dce8,27,50),(0x180a29f506808,29,31),(0x11dc9fd04a00c,29,44),(0x4536341839a7c,29,45),(0x5799319aa5f70,29,58),(0x4a612366dc5ac,30,58),(0x21778b7dd82b0,31,47),(0x2bd2d73b169de,31,49),(0x617c9e1e69e48,31,50),(0x59aaca6e9fc08,31,58),(0x9b83b128f0598,32,47),(0x4edfd1824b30c,33,49),(0xa9a685130ad0,34,39),(0xa86d09b2a2388,35,36),(0x3cf6f111d1ac,35,39),(0x1fec04c812fd8,35,53),(0x291d08568fda00,36,36),(0x125c13c993d398,36,44),(0x97c73d355bdd4,36,51),(0x313d85422d60,36,54),(0x62c00a328ea44,36,55),(0xa0e7a55195df,39,49),(0xc48d4c7a33c2,39,51),(0x2a7b769b7d76,40,58),(0x393bc9c46294,41,58),(0x6af91eb7d1ea,42,49),(0x55e0190cbcdbc,43,48),(0x4a714481c5a27,44,49),(0x4a428a945f63a,45,50),(0xcf0695e7042e2,47,51),(0x195cd428f3c29a,47,52),(0x3915e557430d6,47,55),(0x1e754ef4320f6,47,56),(0x2656bbc1b4df8,47,57),(0x6f5acc8bff8a8,48,51),(0xcbe4f13c73a58,48,53),(0x28462b95d4d03,49,49),(0x2ca246ad501a,49,54),(0x1d3af3900ab2d,49,55),(0x53a2e54e9b58,50,50),(0x3ff7999084dee,50,58),(0x125136e45aa9c8,54,54),(0x29a2f9fb9f81e,55,58),(0xe16c4173ecb6e,57,58)]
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
theorem conclusion : AffineWireTree.Solves t14832 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14832

namespace W113Vega13.C00.N14833
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14833
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14833.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x32497,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013202]⟩,⟨2,23092,0x110102001110,[.raw 2 0x35dff57 29 0x13102053805370a34283305320530282d052b01280a240e1912185019]⟩,⟨2,0x23ba9,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x1d05f,0x1001102111000,[.raw 2 0x1f5f57f 23 0x539053705330f3105300a2f052b041906181413012d02]⟩,⟨2,19551,0x1001010121001,[.raw 2 0x1f7777d 8 0x134020135020204]⟩,⟨2,0x1c597,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,66968,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,71650,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013602]⟩,⟨2,0x2c0cd,0x110101010002,[.raw 2 0x35dddff 6 0x13802013a02]⟩,⟨2,50993,0x110110201110,[.raw 2 0x35d7f57 27 0x53905350a320a31052d3222041f041e021a061804102317013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14833.length) := [(1409,0,0),(3603,0,1),(3471,0,2),(3319,0,3),(2368,0,4),(3346,0,5),(2950,0,6),(3266,0,7),(2542,0,8),(3060,0,9),(3527,0,10),(3097,0,11),(3437,0,12),(850,1,1),(2294,1,2),(2242,1,3),(4519,1,4),(2869,1,5),(3566,1,6),(2405,1,7),(4488,1,8),(2585,1,9),(2369,1,10),(2877,1,11),(3190,1,12),(0x4ed5b,1,53),(924,2,2),(2246,2,3),(4727,2,4),(2652,2,5),(3747,2,6),(2245,2,7),(4181,2,8),(2704,2,9),(2629,2,10),(2991,2,11),(3138,2,12),(0x1441d8,2,36),(0x1b1c4,2,39),(0x3bf501,2,47),(0xfde2e,2,48),(0x1a1a7,2,58),(1217,3,3),(4449,3,4),(2976,3,5),(3527,3,6),(2237,3,7),(4051,3,8),(2528,3,9),(2613,3,10),(2933,3,11),(3402,3,12),(451,4,4),(3785,4,5),(2461,4,6),(3746,4,7),(1254,4,8),(2976,4,9),(4075,4,10),(3145,4,11),(4077,4,12),(1262,5,5),(3450,5,6),(3099,5,7),(3590,5,8),(3230,5,9),(2867,5,10),(3232,5,11),(2612,5,12),(1284,6,6),(3590,6,7),(2592,6,8),(3550,6,9),(3209,6,10),(3248,6,11),(2885,6,12),(1321,7,7),(3974,7,8),(3013,7,9),(2922,7,10),(2890,7,11),(3051,7,12),(797,8,8),(3705,8,9),(3937,8,10),(3240,8,11),(3165,8,12),(1555,9,9),(3175,9,10),(2828,9,11),(3148,9,12),(1303,10,10),(3124,10,11),(2671,10,12),(1464,11,11),(3503,11,12),(0x9a805,11,53),(1307,12,12),(30324,14,34),(0x26709,14,58),(53718,16,22),(23924,16,24),(60785,16,26),(0x659c6,16,35),(60781,16,49),(14670,16,51),(0x78866,16,57),(0x4009b,19,34),(0x9f20f,22,36),(0x1e60a,22,48),(0x4201b,22,58),(0x137426,24,34),(0x1aeba9,24,36),(0x5d08c,24,43),(36452,24,47),(0x46b04,24,48),(0x53e50,24,49),(0x58b59,24,50),(0x6fcd5,24,55),(0x65f13,24,58),(0x3f500,25,53),(10739,26,39),(0x59164,26,47),(0x43687,26,48),(0x27fd7,26,53),(16644,29,52),(63449,31,34),(0x5a9580,34,36),(22301,34,39),(34656,34,42),(0x1a495c,34,43),(0x164ca1,34,49),(0xe494e,34,54),(0x63f69,34,58),(8561,35,39),(0x2ebe48,35,47),(0x5802c,35,53),(0x374435,36,49),(0x1baac1,36,51),(0x1c8af1,36,56),(0x1ca32f,36,57),(40913,39,49),(62077,39,51),(86170,39,57),(99102,43,57),(30135,44,49),(0x9acc5,44,53),(0x1c9b5,45,47),(0x24f62f,45,49),(0xc117a,47,51),(0x87e62,47,54),(0x31f09,47,56),(0x317691,47,57),(0x6a9d0,48,49),(0x19989,48,51),(0x5bdb2,48,53),(22651,48,54),(0x1c7067,49,53),(0x40d1d,50,53),(0x1020e4,50,56),(0x4980e,50,57),(0xb221e,53,55),(0x7d944,53,58),(0xdf41b,54,54),(0x3a80f,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(475,![11,-2,6,2,12,-12,-12,17,10,22,-11,14,-40]),(683,![2,16,1,20,21,-6,-4,-20,-27,-30,0,1,40]),(1063,![13,-19,-32,-14,40,-34,30,-14,28,-15,-9,0,-8]),(1228,![27,1,1,-10,8,-24,-23,31,6,21,8,21,-40]),(303,![3,36,-30,4,40,-11,-4,-18,-29,3,3,11,8]),(208,![35,-28,8,39,16,-14,-22,20,-10,-5,-24,-6,40]),(850,![11,-37,-28,-31,39,2,8,-20,40,-5,-20,-6,-4])]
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
theorem conclusion : AffineWireTree.Solves t14833 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14833

namespace W113Vega13.C00.N14835
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14835
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14835.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3c0b8d8291bd4,0x110101000112,[.raw 2 0x35ddfd7 10 0x1390138013106013402]⟩,⟨2,0xb844fd2a52362,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x1119a2469fd0c2,0x1001010110021,[.raw 2 0x1f775fd 10 0x1390135013406013102]⟩,⟨2,0x6dcb2b083593c,0x110101001120,[.raw 2 0x35ddf5f 10 0x1310201390135013406]⟩,⟨2,0x11d62c906ee642,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x14b72cef00d6,0x1001010111002,[.raw 2 0x1f7757f 10 0x1340201390138013106]⟩,⟨2,0x3a10f08b782b86,0x110101010002,[.raw 2 0x35dddff 10 0x1380201390134013106]⟩,⟨2,0x685d7e740e688,0x1001010121001,[.raw 2 0x1f7777d 8 0x134020135020204]⟩,⟨2,0x6da362dfbc5c2,0x110101211000,[.raw 2 0x35ddd7f 17 0x1e371e35053401280c200a1a3c0d013902]⟩,⟨2,0x1a744c7bb9e9ba,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013202]⟩,⟨2,0x139c07b7d8464,0x110012000111,[.raw 2 0x35f7fd5 25 0x12d02053a0a37053505340a330f31052f052b021908181415]⟩,⟨2,0xa660766f6a2c4,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013602]⟩,⟨2,0x12cfb6f85a87fa,0x1001102111000,[.raw 2 0x1f5f57f 25 0x53a0a37053505340a330f31052f052b021908181415012d02]⟩,⟨2,0x32c2724bc9074,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14835.length) := [(0xcdf2bf6fe2e2e,13,49),(0x2761f5b3c69b66,13,55),(0x5041a17c152d72,13,58),(0xc9a13b20e21fa,14,49),(0x114745ea75f818,16,32),(0x78e8c52827138,16,35),(0x5612ade0e096a,16,45),(0x1659e272a0e14a,18,53),(0xa752d18c35c98,19,24),(0x1aad87b2ffb2f0,19,53),(0x81d12a217fa78,22,24),(0x2431c3f980655c,22,36),(0x281bad9148cae2,22,43),(0x32c8298ed206f6,22,49),(0x38e8a491118346,22,52),(0xebb5002f41c28,22,54),(0x565dc64de96e80,22,55),(0x7e2a8d6d89f992,22,57),(0x19605d8e54aeba,22,58),(0x171f2b712b1e5c,23,53),(0x25ca0711426e10,24,28),(0x1892fea0e5a05c,24,30),(0xb41bc28fdba5c,24,32),(0x25a27da42b6a8,24,33),(0x251a64d0b6d4e,24,41),(0x28b762f9d6318,24,42),(0x28407334a81884,24,55),(0x19605d8e54aeba,25,48),(0x2d7360e7507c9a,25,53),(0x2ee43d20bafe6c,26,34),(0x42b9852d3191de,26,54),(0x4f466dad92d23a,26,58),(0x2378d56dd685b0,27,50),(0x6b44167fb9858a,27,56),(0x2f5d2a54091a2c,29,36),(0x1e0206ab62a846,29,44),(0x1ef6407d0240e,29,53),(0x72040524c6ac6,31,46),(0x1fb9a06369cc9c,31,50),(0x47297c39916768,32,36),(0x967663a723e7a0,32,55),(0x62b1e19068174a,32,57),(0x941cd19dc9472e,32,58),(0x6a2f0ef0284c70,34,45),(0xb5688e93a033a,35,39),(0xebc7fe2500f9f6,35,47),(0x81ec616181d1b2,36,56),(0x202ab2f399917,39,45),(0x80e89849a22b,39,46),(0x153a7b6eef80b0,44,53),(0x6ab7499f095627,45,47),(0x79fde527a61ace,46,46),(0x513ab875351baf,46,47),(0x3e63e29312fa53,46,49),(0x756fa460845c1c,46,54),(0xbe651668980b5f,46,55),(0xe6769de45b80a3,46,57),(0xa7cab964929637,47,48),(0x7d56e790f52f39,47,52),(0x4d8b7256290c83,47,53),(0x8e6ad69acf67a4,47,56),(0xf274b4297c85d1,48,57),(0x15e5bd5fcab2d8,49,49),(0x7c6999f1b70ab8,49,53),(0xbfc1ee5fe777bc,50,50),(0xc8bb826869676,50,51),(0x124c066ece680f,50,56),(0x1b78791424c91e,51,52),(0x749b9954b66699,52,52),(0x112bed63263156b,53,55),(0x7a63877e62d42b,53,57),(0x1ce972244d827f,53,58),(0x42a4ed44f5b44b,55,56),(0x143cf1125a9651,56,58)]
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
theorem conclusion : AffineWireTree.Solves t14835 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14835

namespace W113Vega13.C00.N14836
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14836
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14836.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xa7dca2318655d3ab3a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013202]⟩,⟨2,0x66894bcdf8db436cbe,0x110101010002,[.raw 2 0x35dddff 10 0x1380201390134013106]⟩,⟨2,0x48b1a46ab5d7da03c8,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x225cb0de7a252ba7be,0x110102001110,[.raw 2 0x35dff57 32 0x13102323a4b38643401c833643001fa2d322b012a04285a195a181e1704a619]⟩,⟨2,0x2798c5ef012d8caab6,0x110101001120,[.raw 2 0x35ddf5f 10 0x1310201390135013406]⟩,⟨2,0xa2775b1d651f9be1e8,0x1001010111002,[.raw 2 0x1f7757f 10 0x1340201390138013106]⟩,⟨2,0x10d2c1357e92b4af72,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13a020133020b020106]⟩,⟨2,0x1eb705b0130c052f24,0x1101001210011,[.raw 2 0x177ddf5 10 0x133020b020106013a02]⟩,⟨2,0x12e2b795ca738361ec,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0x1f75069b448a42c75c,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14836.length) := [(0x692f192118fd4a106c,2,47),(0x35a2f2b893b2acbce1e,2,57),(0xe49e57657127c7d278,11,14),(0x22c199e32c3d5bd428,11,26),(0x3da7201cbe874503f0,11,45),(0x160612ad782f1d375be,13,49),(0x22d8b54d403c723d60,14,24),(0xe294d279d03f0a478,14,54),(0x3c95eb4bfc8cebbc60,14,57),(0x1d45eea78586653e16,15,49),(0x57fc2cb7c15cd80f30,16,24),(0xa2e7e627c4d3cc3560,16,26),(0x5b3a8c45f912f9f9d0,16,32),(0xc774c126489240830,16,33),(0xa31d14299886360a8e,16,48),(0x2933330b7c34df9210,16,52),(0x6f23f2fce824af6736,16,56),(0x6da95d87798f6907a8,18,53),(0x347f4dbcdeebd955a2,19,46),(0x95db1334aef65286a0,19,48),(0x193b8105de62757c7e,20,48),(0x1cf6abe982aa19ff14,22,24),(0x23e684dd9cadfb91f48,22,36),(0x574545ced962f4fba4,22,43),(0x8dede6ffa8e079f388,22,57),(0x9c46e0358e4a884290,24,34),(0xf4920cd4eea3d94e00,24,43),(0x1647b2cb3d881c00aa6,24,47),(0x3c81d25f02bd0a27b0,24,49),(0x36c20c3a5676bd9a6e,24,50),(0x26267cc00bcd81185f4,24,55),(0x326da27b5dbd4733b6,24,57),(0x4528215e6f7820a60,25,46),(0xfa6259f871e92b0632,25,48),(0x20436d2f8cbdeb68462,26,47),(0x1191c878803d9eff2f4,26,48),(0x213e9bcf3694a3ee46,26,49),(0xe2bab2b6dbb904b0e,26,54),(0x2b7fd264132c937184,29,36),(0xd34257a41cd7cb6dac,29,43),(0x710d8bbe6073a29260,29,49),(0x4808e615dbc6deb072,31,46),(0xc2f60d8a5a76a6f6c2,31,49),(0x33b54418ec34cf7f86,31,53),(0x1b3836aa8e2e0c4e7a8,32,47),(0x4a898a6851500d783a,32,48),(0x5d5770e1daa8f298c6,33,48),(0xe1126caf208bd8a188,33,50),(0x7a7bf98a7545c8eb3e,33,54),(0xd96fd4841d1cb93bb6,34,46),(0x121563c6b27fcebcd2,35,39),(0x254c9ce7028a7807c74,36,53),(0x21308c29da64744558c,36,56),(0x17dcc421015ea2b5eb,39,56),(0x11240b34960d797535,39,58),(0x55b03631f62824252,42,48),(0x1018c807b3d5b02ae81,44,49),(0x7321f65bd2d8c05ce1,44,53),(0x26231ef40fb43f3c0d2,45,47),(0x6f51ed2c28f18480e2,45,50),(0x2c36e3e394c6df234a,46,52),(0x9717198831976f7327,46,54),(0x1c5852fa798aceea69d,46,55),(0x121103c9426ce90d5ec,46,57),(0x213e6f3a6c00114ec5b,47,48),(0x44f42a1d04aa0496e32,47,56),(0x39b80d387a0271f242,48,58),(0xed43b3571689aecffa,49,53),(0x24392b0643a7bcc3ac4,50,50),(0x47b03575e002583b3c,50,52),(0xc70c0fe03f362f85c1,50,58),(0x259017cc3b3fa3cdb4c,51,53),(0x30beda35cc2b612ee61,52,52),(0x2d2e9f148af830a10f,53,55),(0x193c02d85d03b1169d,53,56),(0xcecf87e13f97a5a805,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x13247f1f093cd0f50,![0,3,-14,40,-10,19,-2,-3,-33,-29,15,-2,32]),(0x39bc17be1041d7b4c4,![1,-2,2,-2,-1,-2,0,-1,1,-1,1,0,4]),(0x55594df10e498b0a84,![3,-2,-3,-4,1,-3,2,1,2,0,1,2,-4])]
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
theorem conclusion : AffineWireTree.Solves t14836 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14836

namespace W113Vega13.C00.N14837
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14837
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14837.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x340159a4be3c1f3ab0da0,0x110101010021,[.raw 2 0x35dddfd 10 0x135012f012d06013802]⟩,⟨2,0x1d1821ac86a107cecc78a,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x379ce0aea717e896a5d26,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013202]⟩,⟨2,0x13a5ca71f0bd62f8b96b6,0x1001010101120,[.raw 2 0x1f7775f 10 0x138020135012f012d06]⟩,⟨2,0x2a04e4b188d599b0319ce,0x1001010121001,[.raw 2 0x1f7777d 8 0x134020135020204]⟩,⟨2,0x6a73e3e89dbe561d8764,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013602]⟩,⟨2,0x314d7fcf7958f62a738e,0x100102111100,[.raw 2 0x37df55f 10 0x1340131012c06012b02]⟩,⟨2,0x1ae75b89c1e4a3a90c98,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x8c40aadc59ad1b54e604,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x20c4db11ad26daa3c4f5a,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14837.length) := [(0x7471e3362d3e22badf1fe,0,46),(0x616232ce19369d8e43d06,2,36),(0x25e5084f092e146f2854c,2,48),(0x129bfb9908bbb029f2edb6,2,51),(0x1790beff29953946088ae6,2,54),(0x4f1a8c2a77392bce2d2b0,2,56),(0x1e7188bc0c73754bf99d8,10,34),(0x19cc37f6fd89c0fceb2b12,10,36),(0x11bb8d9c7280621dd1d80,14,34),(0x205a3dfe141b6697cba32,14,45),(0xd5e1e0153755959c7956,14,56),(0x117d7669f55bc0eba5f70,19,24),(0x75311715ce48f45fb55c,22,34),(0x112e8e563a60500fd9da78,22,36),(0x5a6e36389ab11efeff6a4,22,51),(0x3aff8158156e309ed44ca,22,54),(0x278758c72738711ef2f04,22,55),(0x56bca7c1c56dec17dcff6,22,56),(0x1020d907aaaf6f0361470,24,29),(0x3680629fefd4a32fa9e34,24,34),(0xe3043e965a1fae1f19e02,24,36),(0x17bf2cf45943ce785616,24,42),(0x42ec21aa71e42bca7912,24,44),(0xe34b9291f13fbed583298,24,47),(0x12a7a7fb61bbed25c534aa,24,50),(0x3d6db5ab6911410af2180,24,51),(0x9c151f23c0badef2a9a88,24,55),(0x2d646c4d67d80c0607ef2,24,56),(0xe98df4b0cda4b66a4fe56,26,36),(0x629e15f6ceca8d52a64a6,26,48),(0x18b9d1aea25eb49bfae30,26,54),(0x19cfbe7220972a80373b2,27,53),(0x2ec6c14af473a050ff9a4,29,29),(0x8abe42abe2d5c8f3661fa,29,36),(0xb02670ed1410d42af22ee,29,45),(0x28f9f12de80372578f72c,29,48),(0x5bc8a2856915c187c6de,29,50),(0x1adbdf0516f532334a9ba,29,51),(0x765e216500296ee25f1f6,29,52),(0xed6420d1db015378c886,29,53),(0x1e8c3e03a72cf389b13f4,32,34),(0xc420945a12a3db1cb6716,32,36),(0x34d85873fe038403dbf8,32,47),(0x4e0a26b04b5f4ce37b390,32,55),(0x2df9f6ad87d91f8556aa0,33,51),(0x26a851572da76245841f4,33,54),(0x3194cbe858ffaadff9bde,34,46),(0x1832dfcdecb21396edeca2,34,48),(0x25ef3ba5a9c32449999a46,35,49),(0x3524248d383a9671f7780,35,55),(0x27c540f459e3406b36dc3c,35,56),(0x106a70ee6768856343f5a7,36,46),(0x9bce09cc920764dc01985,36,48),(0x1eff7f18df3ac5438fec,42,48),(0x1d1ac9f81f7d0722171a,42,53),(0x2dcbafb394150dbf1bf67,43,45),(0xab7d84fea426d2db8db05,44,46),(0x22bfa22159ec707a70fc2,44,48),(0x9f86027abb5a0c3793507,45,46),(0x12ae5795be5e8ea45c6860,45,47),(0xd8f27bcc2899f52190b63,45,50),(0x7dd4b2f93884b37709876,45,56),(0x7c058ad6b835b488663ab,46,51),(0x734001638d8d94df409cd,46,54),(0x20798c83ffc3f77af16389,46,56),(0xad432ace59b4d6b9fdace,47,48),(0x618c02c49a75d98e28348,47,52),(0x263f5f4d58957da6a60bac,47,53),(0xff678aa3fb7d603d629c9,48,51),(0x1504bf839f7a9fdc11d6c,49,51),(0x7fdb48d5a0979e1d02bd5,49,53),(0xa6c310833338ebad016d7,50,50),(0xaf6c03e430eb14575a19b,52,52),(0xd1ed6b2494b12f1176095,53,55),(0xaa11d454092c6c98a5b12,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1c384c156e601ae95fcc,![4,-2,1,0,-4,1,-1,2,-3,2,2,-1,2]),(0x721b81b9303a73a0b1c,![34,-9,-40,13,4,-23,5,16,-20,-6,25,5,35]),(0x15946fb057b9235889c,![35,-7,11,-15,38,2,-10,-40,7,3,-14,-10,14]),(0x944cf8b6db3ecc7eeb0,![29,-7,27,7,-23,30,-39,40,-30,33,-18,-39,16])]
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
theorem conclusion : AffineWireTree.Solves t14837 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14837

namespace W113Vega13.C00.N14839
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14839
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14839.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,17946,0x1001010121001,[.raw 2 0x1f7777d 23 0x134020a37143505310a2c02210220021a0218020e1913]⟩,⟨2,0x57391,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x31639,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,11314,0x1001012110001,[.raw 2 0x1f775fd 23 0x53605341e3305301e2d01280a240a190c183c13013102]⟩,⟨2,0x3e30f,0x11012000011,[.raw 2 0x3d77ff5 12 0x1360201340131012c020c08]⟩,⟨2,39101,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013602]⟩,⟨2,85806,0x1001102111000,[.raw 2 0x1f5f57f 27 0xf360534053319310f300f2f052e14240a23021908181917012d02]⟩,⟨2,31536,0x110110201110,[.raw 2 0x35d7f57 25 0x535053405320a31052d1e22021f021e041802101415013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14839.length) := [(6446,0,0),(12068,0,1),(11698,0,2),(13011,0,3),(13185,0,4),(12529,0,5),(12509,0,6),(12575,0,7),(12743,0,8),(12388,0,9),(13024,0,10),(11457,0,11),(13367,0,12),(0x3eaa3a,0,55),(6501,1,1),(13365,1,2),(12796,1,3),(12464,1,4),(12618,1,5),(12628,1,6),(12041,1,7),(12418,1,8),(12580,1,9),(12921,1,10),(12986,1,11),(12641,1,12),(67724,1,24),(0x1105ef,1,54),(6898,2,2),(12653,2,3),(12428,2,4),(12686,2,5),(12677,2,6),(11602,2,7),(12300,2,8),(12463,2,9),(13018,2,10),(13082,2,11),(12466,2,12),(6052,3,3),(12789,3,4),(12585,3,5),(12620,3,6),(12843,3,7),(12720,3,8),(12701,3,9),(12171,3,10),(12867,3,11),(12145,3,12),(0x206537,3,36),(6917,4,4),(12199,4,5),(12186,4,6),(12071,4,7),(12778,4,8),(12438,4,9),(12642,4,10),(11903,4,11),(13125,4,12),(6370,5,5),(12757,5,6),(12913,5,7),(12580,5,8),(12718,5,9),(12571,5,10),(12928,5,11),(12455,5,12),(6379,6,6),(12901,6,7),(12601,6,8),(12744,6,9),(12576,6,10),(12924,6,11),(12465,6,12),(6686,7,7),(12639,7,8),(12615,7,9),(12940,7,10),(12010,7,11),(12940,7,12),(0x180835,7,34),(6338,8,8),(12582,8,9),(12744,8,10),(12271,8,11),(12839,8,12),(6260,9,9),(12865,9,10),(12352,9,11),(12723,9,12),(5975,10,10),(13441,10,11),(12016,10,12),(6256,11,11),(12720,11,12),(74741,11,29),(0x461cb7,11,34),(0x345e14,11,46),(0x305879,11,54),(6149,12,12),(0x26a356,12,34),(0x3e94d,13,55),(0x1ae87,15,55),(59633,16,32),(0xca4d0,16,34),(0x4b81a,16,48),(0x2704f,16,49),(0x390a9,16,51),(0x38a81,16,54),(0x73607,17,48),(0x429e2,18,55),(46793,19,48),(0x365a6,19,55),(0x3801e,20,48),(436,23,48),(0x20767,23,55),(0x21029f,24,34),(0xdeb40,24,36),(0x41792,24,43),(15996,24,45),(0x29e71,24,48),(0xb9705,24,49),(0x39dd2,24,50),(0x2fa9f,24,51),(0x303de,24,54),(0x5fd93,24,55),(0x551c7,25,48),(0x1a7a36,26,34),(0x5c7bb,26,46),(50948,26,47),(0x39510,26,48),(0x1a9019,26,49),(0x5dcc4,26,55),(0x98c6c,29,36),(0x36097,29,52),(2963,29,53),(0x2ee7f,31,34),(0x49459,32,36),(0xb4b29,33,48),(0x29cae,33,55),(0x1fec08,34,36),(0x43cab,34,44),(0x15859a,34,45),(0x24bfae,34,46),(0x4462e9,34,53),(0x63e6f,35,47),(0x16dc0e,35,49),(0x282aa0,36,46),(0x21175,36,47),(0x807452,36,49),(0x18fc50,36,54),(0x1ebdb8,36,55),(5630,39,54),(0x3270f5,44,47),(25079,44,55),(0x28370,45,47),(0x12c7d8,45,53),(0x65e92,46,47),(0x986a7,46,48),(0x2c9c78,46,49),(0x6a9c8,47,48),(0x3ea682,47,52),(0x246c9,48,51),(0x3386a7,49,53),(0x80843,50,54),(0x2a067b,51,53),(0xf319d,52,55),(0x8671e,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(14824,![4,-2,2,-2,4,-2,-2,0,0,0,-1,3,-2]),(150,![17,-29,-14,40,23,-15,-15,-4,6,6,10,-13,40]),(24364,![3,0,1,-2,1,-1,-1,2,1,2,-4,4,-2]),(884,![34,5,12,-18,11,-8,-8,21,10,16,-40,38,-24]),(1329,![4,14,28,4,38,-16,-16,-40,-1,-5,1,0,8]),(1981,![39,-30,-40,13,35,-13,-13,14,13,2,-6,-31,25])]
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
theorem conclusion : AffineWireTree.Solves t14839 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14839

namespace W113Vega13.C00.N14843
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14843
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14843.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xcec78831f05073ff02bc,0x120101011000,[.raw 2 0x37ddd7f 23 0x139020536053505330a24142202180416040e0a020f13]⟩,⟨2,0xd6bdc136cea79c8fab70,0x101201010001,[.raw 2 0x377ddfd 21 0x13a0205350531052b14240a230418041602100f11]⟩,⟨2,0x52660edf4a170fa6a95c,0x110101020010,[.raw 2 0x35ddff7 8 0x135020134020204]⟩,⟨2,0x300fc5ad29f8fa0a6e6c,0x110101020110,[.raw 2 0x35ddfd7 8 0x135020204013402]⟩,⟨2,0x20cb59501953ab0e81e0,0x1001102111000,[.raw 2 0x1f5f57f 27 0xa3705360a330f3105300a2f052e052b0219061802141917012d02]⟩,⟨2,0x15eb58bc7f6addcce86c,0x100101211000,[.raw 2 0x37ddd7f 23 0x137020536053505330a24142202180416040e0a020f13]⟩,⟨2,0x4b8d9c16bf50b3e79470,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x519261cb869336c98cc,0x1001012110001,[.raw 2 0x1f775fd 23 0x53605341e3305301e2d01280a240a190c183c13013102]⟩,⟨2,0x365334bf19e155afd1b0,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x4bd9f836a722a7bfabec,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x237f15938babb8184bac,0x11012000011,[.raw 2 0x3d77ff5 12 0x1360201340131012c020c08]⟩,⟨2,0x1c5138fa513ab47edffc,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201390222020206]⟩,⟨2,0x11fd1b1e1f0f2af69fc8,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0x16f9a611af420b4e9638,0x110012000111,[.raw 2 0x35f7fd5 27 0x12d020a3705360a330f3105300a2f052e052b0219061802141917]⟩,⟨2,0x233c392e3e2f246eb088,0x11010200111,[.raw 2 0x3d77fd5 12 0x13602220202060137020c04]⟩,⟨2,0x248faa0a428fcf790b8,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x13302053905350a320a31052d3222041f041e021a061804102317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14843.length) := [(0x2bc2a4fdff26ca9b1bce8,11,26),(0x5e539aaf4960f75f52b0,13,46),(0x458ccce225548a3c91ac,13,57),(0xcf3cc1485f1ec30ece8,14,14),(0x24869475cd74cd536d98,14,31),(0x22634f758a9080dae04,14,42),(0x276fa332db001df4da70,14,44),(0x1af28805135f5df6b7b54,14,45),(0x9c6540b2e6afe04f227c,14,58),(0x11fb976264329ab30f050,15,36),(0x10e4ec2fb1e60f6ee8ef0,15,55),(0x55a786c643fa65aad8e8,15,57),(0x4a42adb4ad388830b7d8,16,16),(0x86bbf11cefe8c796a50,16,25),(0x15db9591bf107c752db84,16,45),(0xee1866dedc8de3b93b70,16,46),(0x20203cd8bba4e2aa8960,16,49),(0xbef1b8c3b09c98994c70,16,51),(0x466383bab475624a6608,17,48),(0x5bfc3c6ec067df648da8,18,56),(0xdf09b2ceddc7997444ac,19,48),(0x448644e33a6fdc56a65c,20,48),(0x11386a5d909cc19f42f0,21,24),(0xf899d9fbd564d12a9a6c,21,48),(0xac2964073337c2921f58,22,36),(0xca6ddd08cc1d59bd2480,22,48),(0x9f31e8273ffafbb34ec8,23,34),(0x3a393fd39cde3d2dc0,24,31),(0x1eb9c24ca6272500ff80,24,32),(0x104511487c758742c74,24,38),(0xc28f72eabc336d69890,24,39),(0x2008c36a14cfb231894,24,42),(0x7b63b1e5c8fc25200ccc,24,45),(0x4f49261cbc67793bb71c,24,54),(0x1916ef53da1a9e16f6ec0,25,53),(0xb6da47c21b977410168,26,26),(0x19e2fb0f57d6335ca928,26,33),(0xa8c89ad49603b270056c,26,46),(0x16c37d00f07625e74774,26,48),(0x2057052ad24a98695a58,26,49),(0x229d0dac220b8c5778df4,26,58),(0x1830cdcb26d2dd94ed40c,29,45),(0xc2467982f9bfade40d38,29,51),(0x870cbba0eae4451c456c,29,57),(0x8b72a2c107333e9d3660,30,53),(0x19e13086a211f1c98fa18,31,34),(0x5ec52feebc54d548a7c8,32,34),(0xb518b4de0b53dc006468,32,53),(0x5d279ffb08059ddabd24,32,58),(0xc7ac262ce9f81c44500,33,33),(0x2bd53102bc822e52a23c,33,44),(0x161f785276272177f90c,33,48),(0x26fa3802ddaed6744e6a,33,53),(0x332688a1f3e9add62d38,33,58),(0x2742caff628debc33380,34,39),(0x46b0cd8f6f29b63b32d0,36,38),(0x2331e697d0087cabaf40,36,42),(0x122ead7f8f85f3c23dd4,38,58),(0x20dc6ea4127d308f0fbe,39,51),(0x844ca8dfabd6907a3c5,39,53),(0xe70065d3a6f402170c,40,56),(0x14ec88c061ec87b3b9e0,40,58),(0x1f4502078a266fd8d14,41,48),(0xaee187870419d39418e,41,57),(0x5eb1e3a6906a94eebcc,42,49),(0x2e70196f004373f081be,42,54),(0x805894e56814f8838fba,44,44),(0x17cb6c567e9072decf96c,44,49),(0x71d6642a4f0242626654,46,46),(0x80ca08ea7a9c9f5007937,49,53),(0x2811b796ef7a4b8627f42,51,58),(0x15700b6d24f8d9c443d6e,52,52),(0x3e6edf4c901dbb5fd2392,52,58),(0x1256b997860972cfc4dfc,54,54),(0x2f5f92389ef3def361c6a,56,58),(0x359fc5f04319d93286ca6,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t14843 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14843

namespace W113Vega13.C00.N14844
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14844
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14844.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x84b06eb58df39fc,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x216401079c3f772e,0x1001102111000,[.raw 2 0x1f5f57f 31 0x53a0539143719360535283332310a302d2f142e01270a1916185a1b012d02]⟩,⟨2,0x9e4971d340e1f90,0x110102001110,[.raw 2 0x35dff57 23 0x13102053605341e3305301e2d01280a240a190c183c13]⟩,⟨2,0x1a6d62ce2d8df5ee,0x110101020001,[.raw 2 0x35ddffd 19 0x13802053a0535053205310530061a04180f0f]⟩,⟨2,0xeea370038bcc380,0x120101010001,[.raw 2 0x37dddfd 19 0x13802053a0535053205310530041806160f0f]⟩,⟨2,0x8798cd8093081e,0x1001010121001,[.raw 2 0x1f7777d 8 0x134020135020204]⟩,⟨2,0x5490e0802a6002,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013602]⟩,⟨2,0x795d4802615d862,0x101101210001,[.raw 2 0x375ddfd 10 0x132012f012c06013a02]⟩,⟨2,0x7e394096b370d94,0x21011000011,[.raw 2 0x3f75ff5 10 0x13602012e0222020206]⟩,⟨2,0xef35dc3b6630456,0x11012000011,[.raw 2 0x3d77ff5 12 0x1360201340131012c020c08]⟩,⟨2,0x1a6f9edb9a7af60,0x1001012110001,[.raw 2 0x1f775fd 23 0x53605341e3305301e2d01280a240a190c183c13013102]⟩,⟨2,0x72a1058f6c47396,0x110110201110,[.raw 2 0x35d7f57 27 0x53905350a320a31052d3222041f041e021a061804102317013302]⟩,⟨2,0x167fb2a5f65c55c,0x1010010201110,[.raw 2 0x1df7f57 10 0x13a020132012f012c06]⟩,⟨2,0x1b5eac52e9e94dc,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013702]⟩,⟨2,0x6ea7c6856665358,0x1001010121101,[.raw 2 0x1f7775d 8 0x134020204013502]⟩,⟨2,0x2c3b71ba2188ef4,0x10110201111,[.raw 2 0x3dd7f55 23 0x5370f36052c1e241e220421041f041808161913013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14844.length) := [(0xbb38917e183fa68,11,22),(0xc0ad5e6143d85eac,11,26),(0x608ff9069315634,11,32),(0xa3b97d970f57e8c,14,14),(0x220ecb8b6299a824,14,34),(0x3331a6d5943cc6e6,14,45),(0x1ac10a038c8a5dc,14,51),(0x8d91bd57c98f5ea,16,49),(0x493f0025d4b211a,16,54),(0x4b915a676d48cc02,16,57),(0x1986f2ff1631e162,16,58),(0xab7b0d3944c4b4c,17,49),(0xfab6adfac6d5cde,18,47),(0x1c149eb60f0d4b9a,18,48),(0x30e9df512008078,18,57),(0x3023342f220e848,19,24),(0x1dc824da7a575d78,19,48),(0x2891d2d719bbe3a6,19,53),(0x29e391d35d7293e8,20,36),(0x1c322a255d81787e,21,48),(0x7f354c5406b8a8c0,22,36),(0x1e61c53aef3ba67c,22,47),(0xb363d0bf82496f4,23,48),(0xa91dcb3eb5c0458,24,25),(0x4bbb0be1c6f8de4,24,31),(0x222c1bc1c7f67b2,24,42),(0x99f8268981d165a,24,44),(0x25cfcc5b0c651eda,24,45),(0x2b5114881f6f1b92,24,55),(0x19ae766a31f1fd4,25,53),(0x79ccfe58f153be0,26,26),(0x679e28ba2dc4650,26,29),(0x2381cb7e8e66e590,26,36),(0xc1737b90e1b6c6a,26,44),(0x1b92618a31089196,26,47),(0x104c4fe103eafa34,27,34),(0x250c116f83be18a8,29,36),(0x185c59f78ce4a55a,29,44),(0x71a364dda6d0fc5c,29,45),(0x175cbeab97918ad2,29,55),(0x16e6db4ba46ca610,31,34),(0x1675d4e44e229d66,31,56),(0x59cd6b849b1b724c,32,36),(0xffb3c84315a2e7a,32,47),(0x234409576a1a5fe,33,44),(0xcb121dff3a8fe14,33,56),(0x111c7bb5a06547e,34,39),(0x588f11490d6a31a,34,40),(0xe2731eceb726c92,34,42),(0x2f306da4e10837e,36,57),(0x5140d3c81b3ac,39,48),(0x363bcf82ff6a355,40,57),(0x27e7eae7b7c0331,42,48),(0x40d6428f4c88498,42,54),(0x457013be5de0964,42,57),(0xd96a3df1aea4953,43,48),(0x60b646a976c9d92,43,54),(0x4406be6bf33ad6c2,44,49),(0x68c500a00e879a6a,45,56),(0x52692864f7b86880,46,47),(0xa64fecb20c09c8a,46,49),(0x18cdb0fe92602a34,46,51),(0x79bdf4eb9e0d3a89,47,48),(0x62ee95bc879f4405,47,51),(0x8d5ad97ee30f33f3,47,57),(0x89eacc48ddfe2b23,47,58),(0x6f71a84c8a6a39c4,48,49),(0x86c445030fbb4ee4,49,49),(0x2626593c061bf07a,49,51),(0x68fbc95842b126dc,49,58),(0x1b91bcc3647bdef,50,54),(0x1ed22a6d8672ea34,50,56),(0x16e4533ba569c3b2,53,55),(0x5ef43ff35e66da02,54,54),(0x11e217d3d4090cd7,56,56),(0xb423b3a5f80acbc3,56,57)]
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
theorem conclusion : AffineWireTree.Solves t14844 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14844

namespace W113Vega13.C00.N14845
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14845
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14845.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x610bb36d551cfddcc6e83c,0x1001010111002,[.raw 2 0x1f7757f 10 0x1340201390138013106]⟩,⟨2,0x79c08cfcacbea3c79d70a,0x110101000112,[.raw 2 0x35ddfd7 10 0x1390138013106013402]⟩,⟨2,0x1213e8a5a8a1ea966daf1ea,0x110101010002,[.raw 2 0x35dddff 10 0x1380201390134013106]⟩,⟨2,0x1e449fd3f49e40c361f5de,0x110102001110,[.raw 2 0x35dff57 23 0x13102053605341e3305301e2d01280a240a190c183c13]⟩,⟨2,0x25b6ece807e440ea6f8602,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x6c255d0abd91e5412505ec,0x110101001120,[.raw 2 0x35ddf5f 10 0x1310201390135013406]⟩,⟨2,0x156e40798da805db8b3d8c,0x100102111100,[.raw 2 0x37df55f 10 0x1340131012c06012b02]⟩,⟨2,0x39e56ab315831e50e47b40,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013602]⟩,⟨2,0x8a62affc0e4d17b04376ca,0x1001102111000,[.raw 2 0x1f5f57f 27 0xa3705360a330f3105300a2f052e052b0219061802141917012d02]⟩,⟨2,0x36a1d85aaba2450fc94168,0x21011000011,[.raw 2 0x3f75ff5 10 0x13602012e0222020206]⟩,⟨2,0x9e7e08cf1c9debfdc8e158,0x11012000011,[.raw 2 0x3d77ff5 12 0x1360201340131012c020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14845.length) := [(0x355351f33436da6d4188d1c,11,14),(0x52b936208523ea2ef404d8,11,15),(0xf68b7e3a46365e1efa2dbc,11,24),(0x1bc57e60230a8074d7e7540,11,26),(0xd887747314ada422c529f4,11,29),(0x2729f7552c5bda4d1bb198c,11,32),(0xb0df5e5feba6bc998765b8,11,33),(0x1114153136cdc7034c9ab88,14,53),(0x14232150c5e3a695faef18,15,48),(0x17394bb337da790aa5f9da0,15,49),(0x3711d8dde4e8f2c4781ee2c,16,35),(0x17de8e9fe429870b82eb46e,16,46),(0x8e952b95ff45f8053daba8,16,52),(0x9b67c7751c270cbb871158,20,48),(0x3176a60c879907981a28ac,21,48),(0x2a688293031e6c88b0802f4,22,36),(0x4c3e32cbe021f0de8d345c,22,55),(0x33417e0a19520e1301f9404,22,57),(0x360e63d0d8b94128c69280c,24,34),(0x12c02ce3b337cd170ddac2c,24,35),(0x70ea65476b0b803d3caf424,24,36),(0xfdae9002fae86e0a748c4,24,45),(0x5fce1a029ea61775fde3c0,24,48),(0x85ce9ec0cf75d11b6ae844,24,49),(0x20306236c36d72d2ef28a74,24,50),(0x7d07e181d4e1552a66f472,24,55),(0x5b5836fa1817dd4e972ecc,24,57),(0x17cb787401e07e6070960e0,25,34),(0xca3bbba1db7cb9fe385ec2,25,49),(0x133f1f58d39453977ff836c,26,47),(0x2174e8e9cb5a9737d62f3d0,26,48),(0x16b473cf170fc8fda1b8c8,26,52),(0xf2bca0c6a33c0cf389dae,26,57),(0x485cd360c72180302a3ca2c,29,36),(0x93add1556cec98eb434d24,29,45),(0x4ab61f54eb6b62c78b7c16,29,48),(0x4932d4b8a59f6cdbec136e,29,50),(0x5d09b85a229cf34b9b4d04,29,55),(0xad20e33c1ab12ee89e1954,29,57),(0x2db7ccfe0e5463d81fd8310,31,34),(0x277c394b16881c5921ae7c4,32,36),(0x35399b1278a00c499af556c,32,47),(0x147d2a8be527a44d2861a8,32,48),(0x1ba31643a9bc8e043219206,32,49),(0xa07ea281b774da1e7ac0d4,32,57),(0x4a43550ee17eb7bcf0fc4c,33,49),(0x27356b5576a787af19d6bf6,34,52),(0x4fabe7168dd1e8c00a215b4,34,55),(0x2e4c1168b668b559a386856,35,47),(0x15d6a3ce45df687ce18bc1e,36,54),(0xca22a8f8516a9ba22d6896a,36,56),(0x8ccf1caac6f89a300f45d,39,46),(0x1b7b3e98e0ff937bcd5449,39,54),(0xff8ad1fdcf204ebb7342a,39,56),(0xfecfa68426ea1fa197e8e,41,48),(0x1a7bde08e92f384b4c91e0,42,53),(0x2076f850feb57ac8f0791d5,44,48),(0x62a8a4cf166826d06f3930,44,53),(0x116a01ee1287759e59ef27d,45,47),(0x6053576c9a127a084d3761,45,53),(0x6745429f77efb043e2917ef,46,47),(0x2fe5f28545300779b319a87,46,49),(0x2f1a628da3a42c49d67b1d3,46,55),(0x1f251e06b3fb1c104f17cad,46,57),(0x33401b4dd9c1aa14b5d3171,47,48),(0x39d737076796a8ee7d34050,48,51),(0x7189e5514591e23ae55864,48,53),(0x82ccc2426bf74e5a94d553,49,55),(0xcfb211b0b9d01355838489,50,50),(0x2dc5e840f84e304ac8db7a3,50,54),(0x534a96d55f1e34bc3806f62,50,56),(0x2faf7ec2902689c8bc2c5d9,52,52),(0x4066b641a5f7b91cc12fea3,53,55),(0x2e724b5084b1badc9fd6f8e,53,57),(0x286c36b71bae4a25ee9129e,54,55),(0x2ae4e226e17255cb857d1b9,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4dfa42fe8bb813c1d24a4,![4,-2,-2,-3,1,-4,1,0,1,-2,3,3,2]),(0xa7162e8e04faafa90eec,![8,40,-15,33,21,4,2,-14,-37,-30,1,-8,28]),(0x4911a7932df83648ddbe38,![2,3,2,-1,4,-2,0,-1,1,2,-4,1,-2]),(0x88692250a8eb7ee9948c,![14,-28,-40,-12,34,-39,23,-18,30,-22,25,-27,4])]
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
theorem conclusion : AffineWireTree.Solves t14845 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14845

namespace W113Vega13.C00.N14846
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14846
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14846.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x10491120045716f9dda065b74ccc,0x110101010021,[.raw 2 0x35dddfd 10 0x135012f012d06013802]⟩,⟨2,0xc9ce3f961ccffdafbe8fc45f1d8,0x1001102111000,[.raw 2 0x1f5f57f 32 0x1938413732360a3573335a314b2f412e0227061d10192e18061401cd1b012d02]⟩,⟨2,0x23c359ea7d2eac184dd00083bfc,0x1001010101120,[.raw 2 0x1f7775f 10 0x138020135012f012d06]⟩,⟨2,0xf39f7f15b7765fbe6e2125ab914,0x1001010121001,[.raw 2 0x1f7777d 8 0x134020135020204]⟩,⟨2,0x2e2a31adf87eb7adad9fe80055c,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013602]⟩,⟨2,0x10f83523e0603d81840eda970fc,0x21011000011,[.raw 2 0x3f75ff5 10 0x13602012e0222020206]⟩,⟨2,0xaf92aa534f4d04119527747ced4,0x11012000011,[.raw 2 0x3d77ff5 14 0x136020138012f012e012d012c0a]⟩,⟨2,0x40cd58280c396df72ac426a500,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0xa175196e31c2598989c5c8d1b4,0x110101210001,[.raw 2 0x35dddfd 16 0x136012f012e012d012c02220c013802]⟩,⟨2,0x23ff8093a317f271402618d5114,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x3fa8176bca5558b83ce3db493b8,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14846.length) := [(0x45057e8886da2565b6e729acf738,0,24),(0x2222ec2bcd083ff18c2de757c3a8,11,45),(0x2c4e44feb26077e2b32ab44be098,11,52),(0xa1250597500fb2ff816ba0660cf8,11,53),(0x79405c70150aceeb8bc92ddfac4,14,45),(0x7c00d64260e8f313649a9fc9ee4,14,48),(0x4eb94baeb0e1c80b6b4868d19c8,14,54),(0xa149449914b94734ea443cdf0c,16,56),(0x81bd461348594fd38ec4dd72158,17,34),(0xe6ac2edaaf3704bbbbc99f93d88,18,34),(0xe6a28f736be67764f23cacebdf2,18,48),(0x94bb4209bc7939986ef6dd2cba0,19,48),(0x5197a6cce3c08e77d0a8ee8d36e,20,48),(0xeaafd9bc8a6ddb2a42c4843b000,22,34),(0x5caaa25021f52f96b9512f7d5940,22,36),(0x1d7b1cf3b177d1b284a9f40aca20,22,48),(0xc3be650f9b7bb6b5f906a54bfe4,22,51),(0x18dea73f3c5226c06aa50a1d2604,22,56),(0xbcd1dc2170ad3972bed27b1c940,23,34),(0x4e6a677cc2948fd580c0f5733f8,24,34),(0x62287b9f37e6e54a40dba76ed810,24,36),(0x1677d13139845f968beb44b17ca4,24,47),(0x281762b206261c13b2b05a7cfe1c,24,48),(0x5839e0c1aaa96f3f22997ac502c,24,49),(0x2996a00ee5dc406385934854f6b0,24,50),(0xa8508c74401e2545f788cad61b0,24,51),(0xebe2abbaac6144cac5f64d1188,24,55),(0x409fe1252ada7975c4ce07514d0,25,48),(0x108d33451d7dfe52570bf7f929a8,26,36),(0xde4d2c6f414d4f87a575e7f5a84,26,46),(0x12f4403158e33b271cc825a81f44,26,48),(0x2f3635734a44a9a932acd9f5f84,27,54),(0x3d9233f4b7fcd5927b01b039120,29,29),(0x4551fca7befb6d37e774604d4660,29,36),(0x176bbcd22931430b6b8bab02efec,29,44),(0x5005ec781343df6b858c86409cd8,29,45),(0x13cccbda0969ff81a20ac4ceb918,29,48),(0xa398fee07fc6528d851b203b774,29,51),(0x5341c5e603028ed74cc2e19dab0,29,53),(0x1917d335b5f34bbc830a99486dd8,31,34),(0x17134fdfebdf9534d6c07d3817e8,32,34),(0x45f5779576b8b731fa9531ff0510,32,36),(0x5783a8d6c929d0d2538b09ae00,32,47),(0x672bee1b7998ab968128e9759c0,32,51),(0x2246cef857c7f73caceaaa9d5470,33,36),(0x21be6425dbdf8217cf9b8c94dc,33,46),(0x496d43bb9e4cb9e76f1583ddcbc,34,39),(0x5a2c678ddb4a70202b0eb359fe38,34,46),(0x8d755479570978c153d99f2e47c,34,55),(0x24f0c2e9aff119647f9b4ceb4bf8,35,46),(0x1d274758f6b1c083bf5f09a3f504,35,47),(0xd68b13c0b0a422c943f4e8489fc,35,49),(0x61e5c86510ec43a6d1655a2e5f70,35,56),(0x9e34dd775a35ad2db44aef7bc54c,36,46),(0x3aa77eb8784c1b4da27a78bfe72c,36,52),(0xa1d0dc8472391942aff335acb3f0,36,54),(0x1b084ee0653ad3dd5a035647d9,39,48),(0x3aae9efaa25ac9c3f0d8f5b316,42,54),(0x2359791e6920d1d00d8ebc93a056,44,46),(0xb4ed4f0930b590482392b5930286,46,49),(0x477e1523d85e8e4805c1221c2358,46,51),(0x168a244597825b3de4cc7286ea26,46,53),(0x142bad7534ea568a4f43e2b54a82,46,55),(0x196ef73c4144ef6c274e83e730f1,47,48),(0x490b926e0164cf9ab65f86d0cf34,47,52),(0xec765a61b7ac4a7ec6fba1a792a6,47,53),(0x32a713bf0318f1809b750d923b0c,48,51),(0x5cb68808f88c11ccb970038e71a8,49,51),(0x17c435059adf8165c07d879c4a72,49,53),(0x62dfdea58228eadab465e73ea90c,49,56),(0x2f793df19834a26b63c8593550e2,50,53),(0x332ea3bfdb9965144aa0b0c22406,50,54),(0xb84f78eb815f240dd123048c61e,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xaef52f0ccb5d8d7452ad085498,![3,-4,2,-3,1,-1,-1,2,2,2,0,2,-1]),(0x22377d075b72006908cc4c31548,![1,-1,-1,-4,0,-1,-1,1,2,2,1,0,-1]),(0x580b49143bfeb7f5c039b335498,![3,1,4,-1,1,-1,-1,-3,0,0,1,1,3]),(0x11413e11585b65308d28fe740,![26,8,40,-14,7,-8,-8,-35,1,4,13,13,31]),(0x2ec73087ae77d804813dabda00,![40,-14,-23,13,5,-12,-12,34,-25,18,2,-9,38]),(0xa854bad761bc6debe71e983c0,![37,17,31,-16,38,-10,0,-40,10,-9,-29,6,-14]),(0xf2eefa768a8b0d879fb412d70,![32,1,-9,3,-1,13,-19,7,-17,40,-16,-39,6])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t14846 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14846

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve14846 : AffineWireTree.Solves t14846 goal := N14846.conclusion
theorem solve14845 : AffineWireTree.Solves t14845 goal := N14845.conclusion
theorem solve14844 : AffineWireTree.Solves t14844 goal := N14844.conclusion
theorem solve14843 : AffineWireTree.Solves t14843 goal := N14843.conclusion
theorem solve14842 : AffineWireTree.Solves t14842 goal := AffineWireTree.combine t14842 l14842 goal solve14843 solve14844
theorem solve14841 : AffineWireTree.Solves t14841 goal := AffineWireTree.combine t14841 l14841 goal solve14842 solve14845
theorem solve14840 : AffineWireTree.Solves t14840 goal := AffineWireTree.combine t14840 l14840 goal solve14841 solve14846
theorem solve14839 : AffineWireTree.Solves t14839 goal := N14839.conclusion
theorem solve14838 : AffineWireTree.Solves t14838 goal := AffineWireTree.combine t14838 l14838 goal solve14839 solve14840
theorem solve14837 : AffineWireTree.Solves t14837 goal := N14837.conclusion
theorem solve14836 : AffineWireTree.Solves t14836 goal := N14836.conclusion
theorem solve14835 : AffineWireTree.Solves t14835 goal := N14835.conclusion
theorem solve14834 : AffineWireTree.Solves t14834 goal := AffineWireTree.combine t14834 l14834 goal solve14835 solve14836
theorem solve14833 : AffineWireTree.Solves t14833 goal := N14833.conclusion
theorem solve14832 : AffineWireTree.Solves t14832 goal := N14832.conclusion
theorem solve14831 : AffineWireTree.Solves t14831 goal := AffineWireTree.combine t14831 l14831 goal solve14832 solve14833
theorem solve14830 : AffineWireTree.Solves t14830 goal := AffineWireTree.combine t14830 l14830 goal solve14831 solve14834
theorem solve14829 : AffineWireTree.Solves t14829 goal := AffineWireTree.combine t14829 l14829 goal solve14830 solve14837
theorem solve14828 : AffineWireTree.Solves t14828 goal := N14828.conclusion
theorem solve14827 : AffineWireTree.Solves t14827 goal := N14827.conclusion
theorem solve14826 : AffineWireTree.Solves t14826 goal := N14826.conclusion
theorem solve14825 : AffineWireTree.Solves t14825 goal := N14825.conclusion
theorem solve14824 : AffineWireTree.Solves t14824 goal := AffineWireTree.combine t14824 l14824 goal solve14825 solve14826
theorem solve14823 : AffineWireTree.Solves t14823 goal := N14823.conclusion
theorem solve14822 : AffineWireTree.Solves t14822 goal := N14822.conclusion
theorem solve14821 : AffineWireTree.Solves t14821 goal := AffineWireTree.combine t14821 l14821 goal solve14822 solve14823
theorem solve14820 : AffineWireTree.Solves t14820 goal := AffineWireTree.combine t14820 l14820 goal solve14821 solve14824
theorem solve14819 : AffineWireTree.Solves t14819 goal := N14819.conclusion
theorem solve14818 : AffineWireTree.Solves t14818 goal := N14818.conclusion
theorem solve14817 : AffineWireTree.Solves t14817 goal := N14817.conclusion
theorem solve14816 : AffineWireTree.Solves t14816 goal := N14816.conclusion
theorem solve14815 : AffineWireTree.Solves t14815 goal := AffineWireTree.combine t14815 l14815 goal solve14816 solve14817
theorem solve14814 : AffineWireTree.Solves t14814 goal := AffineWireTree.combine t14814 l14814 goal solve14815 solve14818
theorem solve14813 : AffineWireTree.Solves t14813 goal := AffineWireTree.combine t14813 l14813 goal solve14814 solve14819
theorem solve14812 : AffineWireTree.Solves t14812 goal := AffineWireTree.combine t14812 l14812 goal solve14813 solve14820
theorem solve14811 : AffineWireTree.Solves t14811 goal := AffineWireTree.combine t14811 l14811 goal solve14812 solve14827
theorem solve14810 : AffineWireTree.Solves t14810 goal := AffineWireTree.combine t14810 l14810 goal solve14811 solve14828
theorem solve14809 : AffineWireTree.Solves t14809 goal := AffineWireTree.combine t14809 l14809 goal solve14810 solve14829
theorem solve14808 : AffineWireTree.Solves t14808 goal := AffineWireTree.combine t14808 l14808 goal solve14809 solve14838
theorem solve14807 : AffineWireTree.Solves t14807 goal := N14807.conclusion
theorem solve14806 : AffineWireTree.Solves t14806 goal := N14806.conclusion
theorem solve14805 : AffineWireTree.Solves t14805 goal := AffineWireTree.combine t14805 l14805 goal solve14806 solve14807
theorem solve14804 : AffineWireTree.Solves t14804 goal := N14804.conclusion
theorem solve14803 : AffineWireTree.Solves t14803 goal := N14803.conclusion
theorem solve14802 : AffineWireTree.Solves t14802 goal := N14802.conclusion
theorem solve14801 : AffineWireTree.Solves t14801 goal := AffineWireTree.combine t14801 l14801 goal solve14802 solve14803
theorem solve14800 : AffineWireTree.Solves t14800 goal := AffineWireTree.combine t14800 l14800 goal solve14801 solve14804
theorem solve14799 : AffineWireTree.Solves t14799 goal := AffineWireTree.combine t14799 l14799 goal solve14800 solve14805
theorem solve14798 : AffineWireTree.Solves t14798 goal := N14798.conclusion
theorem solve14797 : AffineWireTree.Solves t14797 goal := N14797.conclusion
theorem solve14796 : AffineWireTree.Solves t14796 goal := AffineWireTree.combine t14796 l14796 goal solve14797 solve14798
theorem solve14795 : AffineWireTree.Solves t14795 goal := N14795.conclusion
theorem solve14794 : AffineWireTree.Solves t14794 goal := AffineWireTree.combine t14794 l14794 goal solve14795 solve14796
theorem solve14793 : AffineWireTree.Solves t14793 goal := N14793.conclusion
theorem solve14792 : AffineWireTree.Solves t14792 goal := N14792.conclusion
theorem solve14791 : AffineWireTree.Solves t14791 goal := AffineWireTree.combine t14791 l14791 goal solve14792 solve14793
theorem solve14790 : AffineWireTree.Solves t14790 goal := N14790.conclusion
theorem solve14789 : AffineWireTree.Solves t14789 goal := AffineWireTree.combine t14789 l14789 goal solve14790 solve14791
theorem solve14788 : AffineWireTree.Solves t14788 goal := N14788.conclusion
theorem solve14787 : AffineWireTree.Solves t14787 goal := N14787.conclusion
theorem solve14786 : AffineWireTree.Solves t14786 goal := AffineWireTree.combine t14786 l14786 goal solve14787 solve14788
theorem solve14785 : AffineWireTree.Solves t14785 goal := AffineWireTree.combine t14785 l14785 goal solve14786 solve14789
theorem solve14784 : AffineWireTree.Solves t14784 goal := AffineWireTree.combine t14784 l14784 goal solve14785 solve14794
theorem solve14783 : AffineWireTree.Solves t14783 goal := AffineWireTree.combine t14783 l14783 goal solve14784 solve14799
theorem solve14782 : AffineWireTree.Solves t14782 goal := N14782.conclusion
theorem solve14781 : AffineWireTree.Solves t14781 goal := N14781.conclusion
theorem solve14780 : AffineWireTree.Solves t14780 goal := AffineWireTree.combine t14780 l14780 goal solve14781 solve14782
theorem solve14779 : AffineWireTree.Solves t14779 goal := N14779.conclusion
theorem solve14778 : AffineWireTree.Solves t14778 goal := N14778.conclusion
theorem solve14777 : AffineWireTree.Solves t14777 goal := AffineWireTree.combine t14777 l14777 goal solve14778 solve14779
theorem solve14776 : AffineWireTree.Solves t14776 goal := AffineWireTree.combine t14776 l14776 goal solve14777 solve14780
theorem solve14775 : AffineWireTree.Solves t14775 goal := N14775.conclusion
theorem solve14774 : AffineWireTree.Solves t14774 goal := N14774.conclusion
theorem solve14773 : AffineWireTree.Solves t14773 goal := AffineWireTree.combine t14773 l14773 goal solve14774 solve14775
theorem solve14772 : AffineWireTree.Solves t14772 goal := N14772.conclusion
theorem solve14771 : AffineWireTree.Solves t14771 goal := AffineWireTree.combine t14771 l14771 goal solve14772 solve14773
theorem solve14770 : AffineWireTree.Solves t14770 goal := AffineWireTree.combine t14770 l14770 goal solve14771 solve14776
theorem solve14769 : AffineWireTree.Solves t14769 goal := AffineWireTree.combine t14769 l14769 goal solve14770 solve14783
theorem solve14768 : AffineWireTree.Solves t14768 goal := N14768.conclusion
theorem solve14767 : AffineWireTree.Solves t14767 goal := N14767.conclusion
theorem solve14766 : AffineWireTree.Solves t14766 goal := AffineWireTree.combine t14766 l14766 goal solve14767 solve14768
theorem solve14765 : AffineWireTree.Solves t14765 goal := N14765.conclusion
theorem solve14764 : AffineWireTree.Solves t14764 goal := N14764.conclusion
theorem solve14763 : AffineWireTree.Solves t14763 goal := AffineWireTree.combine t14763 l14763 goal solve14764 solve14765
theorem solve14762 : AffineWireTree.Solves t14762 goal := N14762.conclusion
theorem solve14761 : AffineWireTree.Solves t14761 goal := N14761.conclusion
theorem solve14760 : AffineWireTree.Solves t14760 goal := N14760.conclusion
theorem solve14759 : AffineWireTree.Solves t14759 goal := AffineWireTree.combine t14759 l14759 goal solve14760 solve14761
theorem solve14758 : AffineWireTree.Solves t14758 goal := AffineWireTree.combine t14758 l14758 goal solve14759 solve14762
theorem solve14757 : AffineWireTree.Solves t14757 goal := N14757.conclusion
theorem solve14756 : AffineWireTree.Solves t14756 goal := N14756.conclusion
theorem solve14755 : AffineWireTree.Solves t14755 goal := AffineWireTree.combine t14755 l14755 goal solve14756 solve14757
theorem solve14754 : AffineWireTree.Solves t14754 goal := AffineWireTree.combine t14754 l14754 goal solve14755 solve14758
theorem solve14753 : AffineWireTree.Solves t14753 goal := N14753.conclusion
theorem solve14752 : AffineWireTree.Solves t14752 goal := N14752.conclusion
theorem solve14751 : AffineWireTree.Solves t14751 goal := AffineWireTree.combine t14751 l14751 goal solve14752 solve14753
theorem solve14750 : AffineWireTree.Solves t14750 goal := AffineWireTree.combine t14750 l14750 goal solve14751 solve14754
theorem solve14749 : AffineWireTree.Solves t14749 goal := AffineWireTree.combine t14749 l14749 goal solve14750 solve14763
theorem solve14748 : AffineWireTree.Solves t14748 goal := N14748.conclusion
theorem solve14747 : AffineWireTree.Solves t14747 goal := N14747.conclusion
theorem solve14746 : AffineWireTree.Solves t14746 goal := N14746.conclusion
theorem solve14745 : AffineWireTree.Solves t14745 goal := AffineWireTree.combine t14745 l14745 goal solve14746 solve14747
theorem solve14744 : AffineWireTree.Solves t14744 goal := N14744.conclusion
theorem solve14743 : AffineWireTree.Solves t14743 goal := AffineWireTree.combine t14743 l14743 goal solve14744 solve14745
theorem solve14742 : AffineWireTree.Solves t14742 goal := N14742.conclusion
theorem solve14741 : AffineWireTree.Solves t14741 goal := AffineWireTree.combine t14741 l14741 goal solve14742 solve14743
theorem solve14740 : AffineWireTree.Solves t14740 goal := N14740.conclusion
theorem solve14739 : AffineWireTree.Solves t14739 goal := AffineWireTree.combine t14739 l14739 goal solve14740 solve14741
theorem solve14738 : AffineWireTree.Solves t14738 goal := AffineWireTree.combine t14738 l14738 goal solve14739 solve14748
theorem solve14737 : AffineWireTree.Solves t14737 goal := N14737.conclusion
theorem solve14736 : AffineWireTree.Solves t14736 goal := AffineWireTree.combine t14736 l14736 goal solve14737 solve14738
theorem solve14735 : AffineWireTree.Solves t14735 goal := N14735.conclusion
theorem solve14734 : AffineWireTree.Solves t14734 goal := N14734.conclusion
theorem solve14733 : AffineWireTree.Solves t14733 goal := AffineWireTree.combine t14733 l14733 goal solve14734 solve14735
theorem solve14732 : AffineWireTree.Solves t14732 goal := N14732.conclusion
theorem solve14731 : AffineWireTree.Solves t14731 goal := AffineWireTree.combine t14731 l14731 goal solve14732 solve14733
theorem solve14730 : AffineWireTree.Solves t14730 goal := AffineWireTree.combine t14730 l14730 goal solve14731 solve14736
theorem solve14729 : AffineWireTree.Solves t14729 goal := AffineWireTree.combine t14729 l14729 goal solve14730 solve14749
theorem solve14728 : AffineWireTree.Solves t14728 goal := AffineWireTree.combine t14728 l14728 goal solve14729 solve14766
theorem solve14727 : AffineWireTree.Solves t14727 goal := AffineWireTree.combine t14727 l14727 goal solve14728 solve14769
theorem solve14726 : AffineWireTree.Solves t14726 goal := AffineWireTree.combine t14726 l14726 goal solve14727 solve14808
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
    have v14726 : Valid t14726 x := by
      refine push_valid 38 t14638 ⟨negLinear l14638, true⟩ x v14638 ?_
      change 0 < evalLinear (negLinear l14638) x
      rw [evalLinear_neg, e14638]
      exact neg_pos.mpr (hneg 3398 (by decide))
    exact solve14726 x (fun j => hw.nonneg _) (weights_mass w hw) v14726
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H3 := W113Vega13.PhysicalCase.solution
