import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
def t15748 := AffineClosure.negative t12104 l12104
def l15748 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t17512 := AffineClosure.negative t15748 l15748
def l17512 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t17513 := AffineClosure.positive t17512 l17512
def l17513 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t17625 := AffineClosure.negative t17513 l17513
def l17625 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t17626 := AffineClosure.positive t17625 l17625
def l17626 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t18176 := AffineClosure.negative t17626 l17626
def l18176 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t18302 := AffineClosure.negative t18176 l18176
def l18302 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t18303 := AffineClosure.positive t18302 l18302
def l18303 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t18304 := AffineClosure.positive t18303 l18303
def l18304 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t18305 := AffineClosure.positive t18304 l18304
def l18305 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t18306 := AffineClosure.positive t18305 l18305
def l18306 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t18307 := AffineClosure.positive t18306 l18306
def t18308 := AffineClosure.negative t18306 l18306
def t18309 := AffineClosure.negative t18305 l18305
def t18310 := AffineClosure.negative t18304 l18304
def l18310 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t18311 := AffineClosure.positive t18310 l18310
def l18311 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t18312 := AffineClosure.positive t18311 l18311
def t18313 := AffineClosure.negative t18311 l18311
def t18314 := AffineClosure.negative t18310 l18310
def t18315 := AffineClosure.negative t18303 l18303
def l18315 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t18316 := AffineClosure.positive t18315 l18315
def t18317 := AffineClosure.negative t18315 l18315
def l18317 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18318 := AffineClosure.positive t18317 l18317
def t18319 := AffineClosure.negative t18317 l18317
def t18320 := AffineClosure.negative t18302 l18302
def l18320 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t18321 := AffineClosure.positive t18320 l18320
def l18321 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,-1,1,-1,-1,1]
def t18322 := AffineClosure.positive t18321 l18321
def l18322 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t18323 := AffineClosure.positive t18322 l18322
def l18323 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t18324 := AffineClosure.positive t18323 l18323
def t18325 := AffineClosure.negative t18323 l18323
def t18326 := AffineClosure.negative t18322 l18322
def l18326 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t18327 := AffineClosure.positive t18326 l18326
def t18328 := AffineClosure.negative t18326 l18326
def t18329 := AffineClosure.negative t18321 l18321
def t18330 := AffineClosure.negative t18320 l18320
def l18330 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t18331 := AffineClosure.positive t18330 l18330
def l18331 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t18332 := AffineClosure.positive t18331 l18331
def t18333 := AffineClosure.negative t18331 l18331
def l18333 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t18334 := AffineClosure.positive t18333 l18333
def t18335 := AffineClosure.negative t18333 l18333
def t18336 := AffineClosure.negative t18330 l18330
def l18336 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t18337 := AffineClosure.positive t18336 l18336
def t18338 := AffineClosure.negative t18336 l18336
end W113Vega13.C00

namespace W113Vega13.C00.N18307
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18307
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18307.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x55e8f,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x30714,0x110101000210,[.raw 2 0x35ddff7 10 0x1360201370203020006]⟩,⟨2,0x230b9,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,9704,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,5095,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,22048,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013402]⟩,⟨2,3364,0x1110210000111,[.raw 2 0x15f7fd5 12 0x13301320130022408013402]⟩,⟨2,45216,0x1112010000111,[.raw 2 0x15f7fd5 10 0x1330132013006013402]⟩,⟨2,93009,0x1000110121100,[.raw 2 0x1fd775f 10 0x1370224020306013002]⟩,⟨2,0x1f2e0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18307.length) := [(1032,0,0),(2215,0,1),(1229,0,2),(2337,0,3),(1973,0,4),(1608,0,5),(1367,0,6),(2787,0,7),(2162,0,8),(3073,0,9),(1766,0,10),(1328,0,11),(2508,0,12),(0x1ad131,0,34),(0xcd8d3,0,57),(848,1,1),(2770,1,2),(3530,1,3),(1672,1,4),(2384,1,5),(1109,1,6),(2526,1,7),(1683,1,8),(1716,1,9),(2023,1,10),(1885,1,11),(2685,1,12),(1801,2,2),(1972,2,3),(1616,2,4),(2635,2,5),(2115,2,6),(1848,2,7),(1216,2,8),(1342,2,9),(451,2,10),(1247,2,11),(2233,2,12),(1975,3,3),(1444,3,4),(767,3,5),(1521,3,6),(3000,3,7),(1191,3,8),(2901,3,9),(2305,3,10),(271,3,11),(2769,3,12),(0x247020,3,34),(0xe2f534,3,35),(0x8392ad,3,36),(0x2b892,3,46),(0x4735c,3,47),(0xaa3fe,3,50),(0x4e50f4,3,51),(0x25a570,3,55),(0x823a9,3,57),(1215,4,4),(2007,4,5),(1799,4,6),(2064,4,7),(2398,4,8),(2178,4,9),(1733,4,10),(2179,4,11),(2019,4,12),(0x8bf35,4,51),(1187,5,5),(2900,5,6),(1054,5,7),(1559,5,8),(1384,5,9),(1642,5,10),(2098,5,11),(1235,5,12),(1337,6,6),(1323,6,7),(2907,6,8),(963,6,9),(1252,6,10),(2892,6,11),(2082,6,12),(1294,7,7),(1305,7,8),(2660,7,9),(3331,7,10),(1539,7,11),(1873,7,12),(1292,8,8),(1745,8,9),(2659,8,10),(2695,8,11),(1338,8,12),(1405,9,9),(3759,9,10),(2101,9,11),(1965,9,12),(667,10,10),(1204,10,11),(3016,10,12),(1217,11,11),(1576,11,12),(844,12,12),(0x8e9ed,12,45),(0xaad04,12,46),(18639,12,50),(0x25b458,12,56),(0x23517,12,57),(0x25207,13,43),(0x395f8,13,50),(41770,14,34),(0x43ef8,14,35),(0x4def6,14,36),(0x1a30a,14,57),(1836,18,40),(0x311c6,18,57),(31110,25,43),(0x2581d,32,35),(0x14baae,32,36),(0x41068,32,51),(17633,32,57),(0x2ac4f,33,51),(28421,34,40),(0x257ff,34,43),(0x117999,34,45),(0xab405,34,46),(40115,34,50),(0x7756f,34,52),(0x4958ca,34,55),(0x1b49e2,35,35),(8814,35,45),(0x77ea7,35,46),(0x34b0b7,35,50),(0x2e4d10,35,51),(0x1cd1c8,35,52),(0x210d7a,35,53),(0x1f11a1,35,55),(26777,36,40),(0x9c7cc,36,45),(0x572f41,36,50),(0x1f32b7,36,51),(0xefc75,36,52),(0x18770f,36,55),(13781,40,46),(6964,40,54),(12707,40,56),(0x913ee,43,43),(0xf0788,43,55),(0x12baf0,45,57),(10738,46,49),(22821,46,55),(0x2cb52a,50,51),(0x1614de,51,52),(0x64e22,51,53),(0x2151c,51,55),(0x221db,51,57),(83205,55,56),(0xa6177,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(476,![36,-20,-25,17,11,40,-27,2,-17,32,-6,-29,21]),(562,![19,5,40,29,22,-12,-22,-3,-19,-22,15,-13,0]),(74928,![1,0,-1,-1,0,-2,1,3,-1,-1,1,0,4]),(31,![9,-21,-17,30,9,-13,35,-26,37,-40,15,23,5]),(2086,![14,33,-13,-31,16,-40,29,-20,-19,10,36,-7,-39]),(66410,![3,0,-1,-2,0,-1,0,-1,0,0,-1,4,2]),(24512,![1,1,-2,0,1,-2,-2,4,-1,3,-1,-1,2]),(308,![6,10,-18,-4,12,-21,-25,40,-5,28,-11,-14,21]),(909,![13,14,33,40,7,-6,-22,8,-23,-20,4,7,1]),(0x1c5bd,![1,1,0,-2,1,-1,-1,-1,-1,0,0,2,4]),(186,![23,-16,22,26,11,-2,-3,-17,-6,-33,40,22,-12]),(19139,![2,1,-2,4,-1,-3,-2,3,-1,3,3,-2,1]),(848,![19,12,-21,40,-6,-27,-21,27,-6,31,29,-20,13]),(627,![13,-16,-40,-36,26,-16,3,-5,19,19,23,21,-21])]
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
theorem conclusion : AffineWireTree.Solves t18307 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18307

namespace W113Vega13.C00.N18308
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18308
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18308.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x112b7bc9,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x8b23cff,0x1000110121100,[.raw 2 0x1fd775f 10 0x1370224020306013002]⟩,⟨2,0x7390214,0x110101000210,[.raw 2 0x35ddff7 10 0x1360201370203020006]⟩,⟨2,0x3603afe,0x1001010111201,[.raw 2 0x1f7757d 10 0x1370203020006013602]⟩,⟨2,0x30c988e,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x289537b,0x111001020011,[.raw 2 0x357dff5 10 0x1300201370224020306]⟩,⟨2,0x5d13103,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x37b9ea2,0x1112010000111,[.raw 2 0x15f7fd5 10 0x1330132013006013402]⟩,⟨2,0x8411877,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18308.length) := [(0x3a85e,0,0),(0x750e7,0,1),(0x74c63,0,2),(0x74f17,0,3),(0x74c4c,0,4),(0x74a8c,0,5),(0x74abf,0,6),(0x757d6,0,7),(0x749f9,0,8),(0x74f6c,0,9),(0x7514d,0,10),(0x74e4e,0,11),(0x75194,0,12),(0x3a766,1,1),(0x74fc0,1,2),(0x751d4,1,3),(0x74f3d,1,4),(0x74c71,1,5),(0x74b76,1,6),(0x74f29,1,7),(0x74e69,1,8),(0x74f6a,1,9),(0x74c30,1,10),(0x749a9,1,11),(0x74f63,1,12),(0x3a607,2,2),(0x74a68,2,3),(0x74c39,2,4),(0x74e8f,2,5),(0x74fce,2,6),(0x7503f,2,7),(0x74aea,2,8),(0x75149,2,9),(0x74bfa,2,10),(0x75099,2,11),(0x751dd,2,12),(0x1497f65d,3,3),(0x74ae9,3,4),(0x74cc7,3,5),(0x74ad2,3,6),(0x754bf,3,7),(0x74983,3,8),(0x7533c,3,9),(0x74e72,3,10),(0x754f3,3,11),(0x753dd,3,12),(0x20ea206d0,3,35),(0x151a2fe77,3,36),(0x2bfaa72d,3,43),(0x13b2d42a,3,47),(0x22aa6315,3,50),(0x21194efc4,3,51),(0x5a6df476,3,55),(0x413c826e,3,57),(0x3a6c0,4,4),(0x74d86,4,5),(0x74fa3,4,6),(0x753b6,4,7),(0x74b49,4,8),(0x74e0a,4,9),(0x74e7f,4,10),(0x75046,4,11),(0x74f1a,4,12),(0x3a940,5,5),(0x7514d,5,6),(0x746ce,5,7),(0x75003,5,8),(0x74e5c,5,9),(0x74c89,5,10),(0x74e4a,5,11),(0x74b9e,5,12),(0x3aa89,6,6),(0x7450f,6,7),(0x74f65,6,8),(0x74936,6,9),(0x74d76,6,10),(0x753f9,6,11),(0x74b5d,6,12),(0x3a9d0,7,7),(0x74f02,7,8),(0x74ceb,7,9),(0x74f09,7,10),(0x74aea,7,11),(0x75088,7,12),(0x3a6f8,8,8),(0x7505b,8,9),(0x74fb5,8,10),(0x75130,8,11),(0x74e44,8,12),(0x3a824,9,9),(0x74cd4,9,10),(0x745fd,9,11),(0x74bad,9,12),(0x3a8a8,10,10),(0x751af,10,11),(0x74ef1,10,12),(0x3a50c,11,11),(0x74832,11,12),(0x3a605,12,12),(0x65c62b6,12,45),(0x5c6437a,12,46),(0x52dd4a7f,12,56),(0xe2f796,13,43),(0x19c789,13,48),(0xaf2b2c,14,35),(0x20157f89,14,36),(0xa501380,15,46),(0x13b8b6ef,28,36),(0x26f38a,31,55),(0x3ee2b00b,32,36),(0x224a19fe,32,51),(0x2a46240,34,40),(0x554ad1a8,34,45),(0x39c22b82,34,46),(0x43a53794,34,48),(0x201de22c,34,51),(0x2afe22fa,34,52),(0x28f7ca1,34,54),(0xaabaea2e,34,55),(0x7f7c644c,34,57),(0x151b2bc2,35,35),(0x883789,35,38),(0x11b0b548,35,43),(0xcb9d328,35,47),(0xe16f85c8,35,50),(0x7c86e36c,35,51),(0x689b68c6,35,52),(0x9abe36d5,35,53),(0x51779db6,35,55),(0xf977fb5,36,46),(0xdfcb7b75,36,50),(0xed05998d,36,51),(0x1d2669dc,36,52),(0x35e1c693,36,53),(0x72d64792,36,55),(0x42de523f,36,57),(0x6305e5,40,47),(0x7c0e81,40,55),(0x4f329,40,56),(0x16773a6f,43,43),(0xf7b34a5,43,50),(0x2f694541,43,55),(0x18c7df74,43,56),(0x51301a06,46,51),(0x17af959c,46,55),(0x1b44b69,47,50),(0x644c1ad,47,51),(0x392b4c8,47,57),(0x54768c2c,50,51),(0x67a7242,51,51),(0x3e298745,51,53),(0x7906dd02,51,55),(0x1ae89326,51,57),(0xe1ac6d4,52,52),(0x631cf91,52,57),(0x280d6a83,55,57),(0x137038e0,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1a2e2,![3,11,-1,16,2,4,-27,20,-10,34,-24,-40,10]),(0x649e9,![2,-7,1,-4,9,-24,5,-4,40,2,-20,-11,-9]),(0x812c2,![16,-9,-15,-25,15,-6,-8,-7,5,10,-9,40,22]),(0x88943,![14,9,29,35,31,-9,-20,-16,-40,-23,25,14,23]),(0x21c3a,![10,-11,-1,17,17,14,-36,-40,39,11,6,-7,-26]),(0x201c770,![2,1,-1,1,-1,-2,-4,4,1,2,2,-1,1]),(0x80648,![22,11,-11,5,-14,-22,-40,40,9,17,21,-11,8]),(0x1ef00,![4,-23,-30,40,17,-6,19,1,2,19,-20,-24,34]),(0x25fd4,![36,12,20,19,37,-40,-23,29,-11,-24,-5,-1,15]),(0x97eb143,![1,-1,-3,-2,0,-1,0,1,1,2,-1,1,4]),(0x8e9b0,![1,-35,-18,-10,40,0,5,-6,35,-19,-2,11,-21]),(0xfc82f,![6,-10,-11,40,29,36,-20,-13,-16,28,-29,-31,-3]),(0x4d619,![40,-13,-16,25,14,-21,-12,35,-19,-10,29,23,23]),(0x97067,![7,17,10,-22,11,-11,-19,-23,5,-9,-5,40,3]),(0x27132,![29,-20,26,40,40,-14,-10,-32,37,-31,-7,-29,-26])]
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
theorem conclusion : AffineWireTree.Solves t18308 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18308

namespace W113Vega13.C00.N18309
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18309
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18309.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x45638,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x465ae,0x1000110121100,[.raw 2 0x1fd775f 10 0x1370224020306013002]⟩,⟨2,0x1dc0a,0x110101000210,[.raw 2 0x35ddff7 10 0x1360201370203020006]⟩,⟨2,31934,0x110101020011,[.raw 2 0x35ddff5 10 0x1300224040137020304]⟩,⟨2,21955,0x1020110101100,[.raw 2 0x1fd775f 8 0x138020704013002]⟩,⟨2,31174,0x1001010111201,[.raw 2 0x1f7757d 10 0x1370203020006013602]⟩,⟨2,0x19a01,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,33695,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013402]⟩,⟨2,27858,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04013402]⟩,⟨2,54167,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18309.length) := [(2566,0,0),(4630,0,1),(5287,0,2),(4451,0,3),(4861,0,4),(4302,0,5),(3358,0,6),(4326,0,7),(4635,0,8),(4331,0,9),(4493,0,10),(4534,0,11),(3726,0,12),(1507,1,1),(2975,1,2),(4915,1,3),(4757,1,4),(5008,1,5),(5296,1,6),(4944,1,7),(4805,1,8),(4807,1,9),(4763,1,10),(4738,1,11),(4924,1,12),(1927,2,2),(5082,2,3),(5126,2,4),(5245,2,5),(4911,2,6),(5101,2,7),(4765,2,8),(4259,2,9),(4628,2,10),(4427,2,11),(3673,2,12),(0x2218dd,2,51),(2185,3,3),(4368,3,4),(4424,3,5),(4360,3,6),(4417,3,7),(4315,3,8),(4239,3,9),(4316,3,10),(4249,3,11),(4125,3,12),(0x3a038,3,25),(0x497e6,3,26),(0x4e21b7,3,34),(0x9369a7,3,35),(0xe812c2,3,36),(0x8acbb,3,44),(0xfb3a7,3,46),(0x97569,3,47),(0x5e5aa1,3,51),(0x349b56,3,52),(0x23667c,3,55),(0x1ec225,3,56),(2343,4,4),(4244,4,5),(3655,4,6),(4323,4,7),(4540,4,8),(4377,4,9),(4484,4,10),(4513,4,11),(4001,4,12),(2265,5,5),(4672,5,6),(4514,5,7),(4170,5,8),(4059,5,9),(4191,5,10),(4067,5,11),(4000,5,12),(3018,6,6),(4530,6,7),(3832,6,8),(3938,6,9),(3937,6,10),(3726,6,11),(4472,6,12),(0x69e90,6,51),(2220,7,7),(4241,7,8),(4171,7,9),(4251,7,10),(4174,7,11),(4096,7,12),(0x88bde,7,45),(0x1cd4eb,7,46),(0x7de3b,7,52),(0xab78e,7,56),(2261,8,8),(4601,8,9),(4528,8,10),(4617,8,11),(4502,8,12),(2450,9,9),(4634,9,10),(4832,9,11),(5196,9,12),(0x365e51,9,35),(2255,10,10),(4625,10,11),(4671,10,12),(2403,11,11),(4916,11,12),(0x232d91,11,35),(3028,12,12),(0x45411,14,35),(0x31d7e,14,36),(79865,14,47),(0x3a091,17,36),(0xb20e0,18,34),(0x24576,18,36),(2151,18,47),(0x19321,23,51),(0x82227,24,51),(0x3610c,25,55),(0x1de9a,26,51),(0x1c811,32,56),(0x80996,34,45),(0xcc7c1,34,46),(0x1c2d79,34,55),(0x1c2293,34,56),(0x9cce8,35,43),(0xb6276,35,45),(0x13d227,35,47),(0x36f46,35,48),(0x46e2d,35,50),(0xb71f9,35,53),(0x2e4233,35,55),(0x4d1969,36,45),(0x115e1e,36,46),(0x192b1c,36,48),(0x1fd9b,36,52),(0x5aacfe,36,55),(0x397fbb,36,56),(148,40,40),(5631,40,43),(12490,40,55),(0x47b9f,43,43),(0x2fe36,43,51),(0x4055e,43,55),(0x65ddb,44,53),(0x27400,44,56),(0x859db,45,47),(0x1ed3c3,45,51),(82753,45,52),(0xea4da,45,56),(17335,46,47),(0x43891,46,52),(0xb21e4,46,55),(0xbb85b,46,56),(0x2b0ac,47,51),(0x1d365,51,52),(0xe1ec1,51,55),(0x96a0b,51,56),(0x3aabf,52,52),(0x418a5,52,55),(0xc5d4a,52,56),(0x6a205,53,56),(51774,54,54),(0x741a8,55,55),(0xdbe73,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(33919,![2,2,2,0,2,0,0,-4,-1,-2,-3,1,3]),(601,![30,-10,13,3,20,-3,-40,-1,10,1,6,8,-21]),(40163,![0,1,3,1,0,1,2,1,-1,-3,-1,-2,-4]),(212,![2,5,30,6,-1,14,19,9,-11,-26,-13,-22,-40]),(0x3973c,![1,1,2,4,0,-2,-1,3,-4,0,2,-1,3])]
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
theorem conclusion : AffineWireTree.Solves t18309 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18309

namespace W113Vega13.C00.N18312
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18312
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18312.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3aa23,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,0x2b9ee,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x23058,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x2b6f7,0x110101000120,[.raw 2 0x35ddfdf 10 0x1360201390222020306]⟩,⟨2,9851,0x1002110101100,[.raw 2 0x1fd775f 10 0x1340133013206013002]⟩,⟨2,28916,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380134012d06]⟩,⟨2,38886,0x112001010011,[.raw 2 0x35fddf5 10 0x1300201340133013206]⟩,⟨2,62785,0x110201010011,[.raw 2 0x35fddf5 12 0x13002240401340133013206]⟩,⟨2,22689,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013402]⟩,⟨2,5131,0x1110210000111,[.raw 2 0x15f7fd5 23 0xa38053714331e320a2d28240a22061d040d2313013402]⟩,⟨2,1878,0x1001010110021,[.raw 2 0x1f775fd 8 0x139022204013502]⟩,⟨2,83165,0x100102111100,[.raw 2 0x37df55f 10 0x1380134012d06012b02]⟩,⟨2,6507,0x1200110101100,[.raw 2 0x1fd775f 6 0x13302013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18312.length) := [(11185,0,0),(22745,0,1),(22824,0,2),(23748,0,3),(22922,0,4),(24017,0,5),(23492,0,6),(22774,0,7),(23448,0,8),(23836,0,9),(22550,0,10),(21695,0,11),(22967,0,12),(0x2cccc3,0,34),(0x5f958,0,36),(0x7b81d,0,52),(11494,1,1),(22549,1,2),(23051,1,3),(23529,1,4),(23927,1,5),(23474,1,6),(22743,1,7),(22727,1,8),(23699,1,9),(22473,1,10),(22306,1,11),(23328,1,12),(11208,2,2),(22416,2,3),(24014,2,4),(23956,2,5),(23561,2,6),(23096,2,7),(22571,2,8),(23733,2,9),(22924,2,10),(22607,2,11),(23045,2,12),(11019,3,3),(24182,3,4),(23603,3,5),(23527,3,6),(22804,3,7),(21827,3,8),(22738,3,9),(23614,3,10),(23467,3,11),(23587,3,12),(0x1eee90,3,34),(0x7e86b5,3,35),(7832,3,40),(0x7406c,3,51),(10323,4,4),(22754,4,5),(23155,4,6),(23144,4,7),(24083,4,8),(22181,4,9),(24420,4,10),(22345,4,11),(23205,4,12),(10909,5,5),(22351,5,6),(23384,5,7),(23318,5,8),(22166,5,9),(23388,5,10),(24647,5,11),(23411,5,12),(11282,6,6),(23305,6,7),(23483,6,8),(22945,6,9),(22723,6,10),(24086,6,11),(23150,6,12),(11471,7,7),(23389,7,8),(23503,7,9),(23030,7,10),(22895,7,11),(22839,7,12),(0xaccbb,7,50),(11151,8,8),(22961,8,9),(23920,8,10),(23559,8,11),(23020,8,12),(10862,9,9),(24770,9,10),(24021,9,11),(23334,9,12),(10458,10,10),(23193,10,11),(22551,10,12),(10309,11,11),(22694,11,12),(11635,12,12),(24987,14,36),(0x3a7c9,14,55),(81046,18,52),(0x421e8,24,34),(0x33ed2,24,46),(0xb16dc,24,51),(0x8a555,24,55),(0x22705,25,52),(58378,28,36),(0x18e7f,29,36),(0x21d78,29,44),(36754,29,45),(97704,29,52),(0x1b4b3,29,54),(0x6dc24,32,36),(0x28825,32,46),(32,33,40),(0x6d19b,33,51),(0x5823e,33,55),(0x21ddf8,34,45),(0xafddc,34,51),(0x2d8fe,35,35),(16072,35,40),(0xf4c10,35,43),(0x24099d,35,46),(0xd38e5,35,50),(0x10d5ec,35,57),(8926,36,40),(0x5f325,36,44),(73058,36,45),(0x111449,36,48),(0x29504b,36,50),(23836,38,46),(7362,40,50),(3115,40,52),(15788,40,53),(18859,40,55),(30057,40,57),(0x5f34f,43,43),(0x73f1b,43,45),(60392,43,52),(87853,44,46),(0x5953f,44,55),(0xec58a,45,50),(0x1aca3f,45,55),(0x24f12,45,57),(70886,46,49),(0xfadb8,46,50),(0x551d0,46,51),(0xa0adf,46,52),(0x91963,46,54),(0xdf857,46,56),(0x7f6cd,48,57),(0xb179c,50,55),(0x153899,50,57),(0x3d32f,51,53),(0xf024d,51,56),(40058,52,52),(0xc9df4,52,55),(0x55ee3,52,57),(0x780ca,54,55),(3410,54,57),(77905,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1155,![19,9,2,4,37,-23,-21,15,-7,2,-23,40,0]),(42606,![1,0,-1,4,1,1,0,4,-3,-2,3,-2,0]),(641,![2,40,2,37,-16,4,-2,-26,-15,-12,-33,-10,32]),(1434,![12,2,7,-7,18,-15,-15,-16,9,9,-33,40,3]),(284,![36,7,-7,40,18,11,-13,-11,-25,-11,-6,-15,23]),(282,![13,-7,-17,-40,27,7,11,1,-30,-8,22,12,3]),(112,![23,22,22,2,-32,-32,-11,8,1,-40,37,29,10])]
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
theorem conclusion : AffineWireTree.Solves t18312 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18312

namespace W113Vega13.C00.N18313
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18313.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x21fd2,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,89042,0x120100111100,[.raw 2 0x37df55f 8 0x139020404012b02]⟩,⟨2,0x24ce8,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x396a1,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,41504,0x1002110101100,[.raw 2 0x1fd775f 10 0x1340133013206013002]⟩,⟨2,25244,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020139020404]⟩,⟨2,0x1c297,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,22344,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201380134013206]⟩,⟨2,51953,0x100102111100,[.raw 2 0x37df55f 10 0x1380134012d06012b02]⟩,⟨2,40012,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013902]⟩,⟨2,89404,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18313.length) := [(547,0,0),(2062,0,1),(4105,0,2),(2666,0,3),(3334,0,4),(4701,0,5),(2700,0,6),(0x861bd,0,7),(2197,0,8),(1537,0,9),(1230,0,10),(2040,0,11),(2809,0,12),(0x51f71,0,25),(0x1c4a61,0,35),(0x26f36,0,36),(0xfdcb2,0,47),(0x8486d,0,54),(0x31bc3,0,55),(567,1,1),(3402,1,2),(2107,1,3),(4670,1,4),(3898,1,5),(1612,1,6),(2895,1,7),(2995,1,8),(1741,1,9),(1717,1,10),(2777,1,11),(2465,1,12),(1092,2,2),(2679,2,3),(2732,2,4),(2076,2,5),(2800,2,6),(2512,2,7),(1399,2,8),(2291,2,9),(2677,2,10),(4371,2,11),(2582,2,12),(1085,3,3),(3443,3,4),(3292,3,5),(2075,3,6),(73459,3,7),(2359,3,8),(2442,3,9),(2106,3,10),(3134,3,11),(3035,3,12),(0x497d25,3,35),(0x3d68d,3,45),(0xc2459,3,46),(448,4,4),(1247,4,5),(4602,4,6),(2807,4,7),(1295,4,8),(2164,4,9),(4057,4,10),(2279,4,11),(1955,4,12),(1616,5,5),(4068,5,6),(2406,5,7),(162,5,8),(1398,5,9),(3672,5,10),(3048,5,11),(2284,5,12),(1247,6,6),(3453,6,7),(2501,6,8),(1321,6,9),(2465,6,10),(963,6,11),(2577,6,12),(894,7,7),(2254,7,8),(2874,7,9),(2637,7,10),(2837,7,11),(2798,7,12),(0x20fb95,7,50),(2278,8,8),(5271,8,9),(3198,8,10),(2636,8,11),(2654,8,12),(2193,9,9),(2895,9,10),(1895,9,11),(2386,9,12),(841,10,10),(846,10,11),(3433,10,12),(2346,11,11),(2845,11,12),(1248,12,12),(45627,12,46),(0x2a319,13,52),(13509,15,46),(15522,24,25),(0x30b8e,24,34),(0x1a36ab,24,35),(0x133f13,24,36),(0x28cf6,24,46),(0x73456,24,51),(0x186c1,24,52),(0xb280c,24,55),(0x60379,24,57),(0x1bf1d,25,33),(0x5db3e,25,50),(0x4390d,25,52),(21078,25,57),(0xbce21,26,51),(0x66d98,29,36),(0x1ca74,29,52),(0x2f784,32,46),(0x2d0c2,32,55),(0x71455,33,36),(0x498d8,33,51),(96329,33,55),(0xcecb3,34,52),(93120,35,45),(0x139f3d,35,46),(42882,36,40),(0xc04dc,36,45),(0x1ac67c,36,48),(0x6e7ee,36,50),(0x628bd,36,52),(0x18ab72,36,57),(12251,38,46),(391,40,46),(2528,40,52),(1370,40,55),(0x3fe75,43,46),(0x18d83,44,54),(0xada67,44,55),(0x1a3b9,45,47),(30956,45,50),(0xc44fd,45,55),(0xfb1ef,45,57),(89646,46,57),(0x22a6b,47,51),(0xb1758,50,55),(3194,51,52),(0x9b9f0,51,54),(54098,51,56),(0x1f2fb,51,57),(0x52b95,52,52),(0x29f84,52,56),(0xab3a6,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1653,![14,12,-3,-17,40,-30,-13,1,20,11,-26,21,-10]),(269,![27,-2,7,8,21,17,-19,20,-14,-40,4,1,0]),(1663,![40,30,-35,-1,-7,-23,23,11,-24,10,17,-13,8]),(1367,![9,-19,-12,-28,40,-10,-13,-12,8,8,-6,38,0]),(48,![19,17,26,8,6,29,-2,-6,-40,-38,-18,31,-11]),(195,![26,7,-8,1,40,-30,23,35,-20,-25,39,-20,-7]),(258,![17,-28,-11,-7,29,-34,-10,40,27,-1,30,-2,-23]),(263,![19,5,-1,40,-26,9,-21,25,-24,-1,28,-33,15]),(0x4dcf3,![2,3,0,-4,-1,-1,2,0,-3,1,1,-1,-1]),(202,![18,12,-6,9,-4,40,25,2,-39,-31,4,-37,10]),(556,![20,-9,-5,-24,40,-13,17,16,4,-19,6,2,-23]),(814,![4,-11,-40,33,25,6,22,-36,-2,12,-14,19,3]),(1203,![25,24,-7,13,-35,-34,22,-6,-16,-3,40,25,-18]),(723,![6,-4,16,7,5,8,-16,2,-15,-28,-8,40,11])]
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
theorem conclusion : AffineWireTree.Solves t18313 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18313

namespace W113Vega13.C00.N18314
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18314
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18314.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4186208,0x11012000011,[.raw 2 0x3d77ff5 10 0x13802012c020c020306]⟩,⟨2,0x8bf2d68,0x11021000011,[.raw 2 0x3d7dff5 8 0x138020133020404]⟩,⟨2,0x101d5b90,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x89772d9,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x5b30cfb,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1cdb27b,0x1002110101100,[.raw 2 0x1fd775f 10 0x1340133013206013002]⟩,⟨2,0x176adcc,0x110201010011,[.raw 2 0x35fddf5 12 0x13002240401340133013206]⟩,⟨2,0x1401d76,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013802]⟩,⟨2,0x3794660,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x6afe9b6,0x1100120111100,[.raw 2 0x17df55f 8 0x133020404013802]⟩,⟨2,0x10a08f3,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013402]⟩,⟨2,0x478950,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1320224020b06013402]⟩,⟨2,0x5c1f17,0x1200110101100,[.raw 2 0x1fd775f 6 0x13302013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18314.length) := [(56202,0,0),(0x1b0da,0,1),(0x1b0d2,0,2),(0xff5fb12,0,3),(0x1b6d8,0,4),(0x1bc11,0,5),(0x1b207,0,6),(0x1b999,0,7),(0x1b623,0,8),(0x1b65c,0,9),(0x1b09b,0,10),(0x1ae3d,0,11),(0x1b33c,0,12),(0x2d2732a0,0,13),(0x52302b7,0,15),(0x33978922,0,36),(0x6b98389,0,47),(0x439d8f64,0,53),(55777,1,1),(0x1b90d,1,2),(0x1b95d,1,3),(0x1b1d7,1,4),(0x1b4ae,1,5),(0x1b39b,1,6),(0x1b39a,1,7),(0x1b662,1,8),(0x1b5ea,1,9),(0x1b59a,1,10),(0x1b7ca,1,11),(0x1b4fd,1,12),(56255,2,2),(0x1b67a,2,3),(0x1b18c,2,4),(0x1b128,2,5),(0x1b946,2,6),(0x1b0c3,2,7),(0x1b677,2,8),(0x1b584,2,9),(0x1b65b,2,10),(0x1b925,2,11),(0x1b67a,2,12),(55717,3,3),(0x1b594,3,4),(0x1b434,3,5),(0x1b964,3,6),(0x1b359,3,7),(0x1b2fd,3,8),(0x1b30a,3,9),(0x1b4cf,3,10),(0x1b759,3,11),(0x1b746,3,12),(0x2d2004294,3,35),(0x2d63600,3,36),(0x19cdd5fa,3,46),(0x13414b27,3,50),(0x8e1e138d,3,51),(56129,4,4),(0x1baa8,4,5),(0x1b092,4,6),(0x1ba03,4,7),(0x1b617,4,8),(0x1b678,4,9),(0x1b165,4,10),(0x1af43,4,11),(0x65484e0,4,12),(56176,5,5),(0x1b352,5,6),(0x1b959,5,7),(0x1b3b7,5,8),(0x1b3d9,5,9),(0x1b2a5,5,10),(0x1b2e1,5,11),(0x1b698,5,12),(55471,6,6),(0x1b6a7,6,7),(0x1b69b,6,8),(0x1b6fe,6,9),(0x1b54d,6,10),(0x1b7c7,6,11),(0x1b3ba,6,12),(56058,7,7),(0x1b3a0,7,8),(0x1b377,7,9),(0x1b50a,7,10),(0x1af38,7,11),(0x1b417,7,12),(55734,8,8),(0x1b386,8,9),(0x1b84b,8,10),(0x1b64d,8,11),(0x1b595,8,12),(55746,9,9),(0x1b87e,9,10),(0x1b650,9,11),(0x1b606,9,12),(55772,10,10),(0x1b784,10,11),(0x1b293,10,12),(56418,11,11),(0x1b7b9,11,12),(56291,12,12),(0x26ceab6,12,26),(0x8878a38,12,48),(0xa34ad86,13,50),(0x22eceff4,14,36),(0x2a174aa3,15,36),(0x5b8ef0,18,25),(0x155c6e5a,18,35),(0xc19ee14,18,36),(0x1ed956d,18,47),(0x40afda1,18,52),(0x2165a5d6,24,34),(0x263d5935,24,35),(0x38a8061d,24,36),(0x14a9769,24,51),(0x12f43eeb,24,55),(0x10f84b,25,40),(0x97eba4e,25,48),(0xba67ef2,25,50),(0x8d96225,25,52),(0x1318414,26,32),(0x738f2fd,26,35),(0x191190ca,26,51),(0x1e8bb2a7,32,36),(0x2cc15792,32,51),(0x2cf600b7,33,36),(0x1a20943,33,51),(0x7186c68a,34,44),(0x196acd75,34,45),(0x3407fc60,34,51),(0x4b4121a9,35,35),(0x4a64b49,35,43),(0xfce8a33,35,47),(0x12b3321e0,35,50),(0x330f415a,35,56),(0xbd5f7f,36,40),(0x5f48bf0d,36,48),(0x91f5e269,36,50),(0x19f91fa1,36,51),(0x1ca4e6,38,55),(0x2e36551a,44,48),(0x3a55637,44,54),(0xb3356b1,45,50),(0x3160d61b,45,54),(0x24fcb2,45,55),(0xe8b0ad8,46,51),(0x956a9c,46,56),(0x10d73549,47,50),(0x2fd68e31,47,51),(0x8ef999a,47,56),(0x613f97d3,50,51),(0x29aa3e7c,50,56),(0x157cf0d8,51,52),(0x11d246d,55,56),(0x13268e07,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4052d,![12,20,40,30,17,-13,-3,10,-25,-35,15,-7,-7]),(44019,![21,-19,-40,17,34,0,13,-22,4,-22,25,-3,28]),(0x4459ab9,![1,2,-1,-2,0,-4,1,0,1,1,2,-2,-1]),(0x1b1065,![19,-2,7,-7,31,-27,-16,10,0,0,-7,40,-1]),(0x333c9,![15,-8,40,23,5,11,-7,-7,-37,-37,37,-2,8]),(0x15766c,![4,0,5,-15,-24,-3,-11,40,-6,-6,3,-4,-16]),(0x672f3,![36,-19,-30,1,37,40,-17,22,-9,-9,-25,-32,11]),(0x1679758,![1,1,2,2,-4,2,2,1,-3,-3,1,-3,-1]),(0xab02a,![8,5,24,25,-40,23,21,14,-29,-29,9,-27,-12]),(0x56be6,![21,-14,-28,-29,8,2,-6,36,6,6,5,-37,-40]),(0x159949,![20,18,3,20,-6,-40,-20,19,2,2,19,1,7]),(0x34d95,![23,32,-8,-35,21,-14,40,-15,-21,-21,17,2,10])]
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
theorem conclusion : AffineWireTree.Solves t18314 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18314

namespace W113Vega13.C00.N18316
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18316
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18316.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x410a9,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x19881,0x1100120111100,[.raw 2 0x17df55f 8 0x133020404013702]⟩,⟨2,7496,0x1001010112001,[.raw 2 0x1f775fd 6 0x13602013502]⟩,⟨2,0x194c5,0x11021000011,[.raw 2 0x3d7dff5 8 0x137020133020404]⟩,⟨2,0x1a8bb,0x11012000011,[.raw 2 0x3d77ff5 12 0x1370201360135012c020c08]⟩,⟨2,26144,0x1001210101100,[.raw 2 0x1f7775f 12 0x13401330132060130022404]⟩,⟨2,63503,0x1002110101100,[.raw 2 0x1fd775f 10 0x1340133013206013002]⟩,⟨2,95245,0x100102111100,[.raw 2 0x37df55f 10 0x1360135012c06012b02]⟩,⟨2,66681,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x19f25,0x110101002110,[.raw 2 0x35ddfd7 6 0x13502013602]⟩,⟨2,20618,0x110201010011,[.raw 2 0x35fddf5 12 0x13002240401340133013206]⟩,⟨2,26603,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,4096,0x1200110101100,[.raw 2 0x1fd775f 6 0x13302013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18316.length) := [(2992,0,0),(6829,0,1),(6166,0,2),(5342,0,3),(6518,0,4),(6079,0,5),(5974,0,6),(6247,0,7),(6490,0,8),(6482,0,9),(5746,0,10),(7183,0,11),(6107,0,12),(70833,0,15),(3396,1,1),(6541,1,2),(7403,1,3),(7143,1,4),(5978,1,5),(5455,1,6),(6484,1,7),(5545,1,8),(5418,1,9),(6692,1,10),(6407,1,11),(6038,1,12),(3264,2,2),(6971,2,3),(6185,2,4),(6492,2,5),(5940,2,6),(6463,2,7),(6020,2,8),(6044,2,9),(6601,2,10),(5091,2,11),(6254,2,12),(0x125b74,2,51),(3040,3,3),(6366,3,4),(7310,3,5),(6665,3,6),(5246,3,7),(5920,3,8),(5642,3,9),(5933,3,10),(6035,3,11),(6311,3,12),(0x3f115,3,34),(0x5cb0a4,3,35),(0xfce5f,3,50),(0x628370,3,51),(3800,4,4),(4993,4,5),(4562,4,6),(7328,4,7),(5760,4,8),(5924,4,9),(6575,4,10),(7937,4,11),(0x3082d,4,12),(3644,5,5),(6978,5,6),(5990,5,7),(6282,5,8),(6392,5,9),(6448,5,10),(3447,5,11),(6475,5,12),(3536,6,6),(6399,6,7),(6812,6,8),(7124,6,9),(6317,6,10),(3474,6,11),(6487,6,12),(2794,7,7),(6088,7,8),(5759,7,9),(5912,7,10),(8922,7,11),(6266,7,12),(3305,8,8),(6608,8,9),(6039,8,10),(6291,8,11),(6385,8,12),(3262,9,9),(5940,9,10),(6761,9,11),(6462,9,12),(3165,10,10),(6697,10,11),(6316,10,12),(4590,11,11),(5610,11,12),(0x24ce4a,12,12),(85925,12,33),(0x13145e,12,34),(0x265cdf,12,48),(73104,12,53),(14634,13,45),(0x747bf,14,36),(58155,17,35),(0x2db83,17,36),(0x22b31,18,24),(0x20b0a,18,44),(61075,22,51),(0x10d0bb,24,34),(0x800a7,24,36),(0x420dc,24,51),(82867,25,55),(1736,26,51),(0x26845,26,53),(28530,32,35),(0x1ad9dc,32,36),(45524,32,46),(77461,32,47),(0x4f529,32,51),(0x30f6b,32,54),(0x7d0a3,33,36),(0x24bf1d,34,44),(0x10129d,34,45),(0x169a97,34,54),(0x288938,35,35),(0x3d657,35,47),(0x539fe8,35,50),(0x266af9,35,51),(0x262a9e,35,52),(0x12328f,35,53),(0xc6dd7,36,48),(0x404c90,36,50),(0x2279d2,36,51),(12702,36,54),(776,40,47),(1967,40,54),(0x1c93f,43,44),(0x19aa6,43,50),(0x64801,44,48),(0xd2574,44,53),(0x4660c,44,55),(0x285b0,45,48),(0x1e938,45,55),(0x735fb,46,51),(0x67789,47,50),(0x362df,47,51),(0x2b988,47,53),(10004,47,55),(0x19d786,50,51),(43674,50,53),(0xe8c9c,50,55),(0x52d1f,51,52),(0x689f4,53,53),(0x4ad55,54,54),(46558,54,55),(0x69835,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1711,![1,2,-1,0,3,-2,-3,2,0,0,-1,4,-1]),(238,![8,22,-8,1,28,-23,-34,20,-5,-5,-5,40,-12]),(270,![23,-15,13,40,12,-6,-1,-1,-22,-25,27,-8,4]),(446,![5,-6,2,4,28,-26,-17,15,-14,-13,24,40,1]),(667,![2,18,26,40,11,15,-4,-13,-27,-32,19,-29,1]),(2937,![0,0,1,2,2,-2,-3,-4,4,2,-1,0,1]),(554,![6,-2,-17,20,-9,-18,-28,40,6,17,9,-32,-7]),(40838,![3,-1,2,4,1,1,-1,-2,-1,-1,0,-2,0]),(1382,![21,4,16,-20,23,-21,-25,-1,-2,-3,-4,40,0]),(17669,![1,3,2,-1,-4,-2,-1,3,-3,0,4,-1,0]),(23407,![2,0,-2,0,1,-3,-1,1,4,-1,1,-2,0])]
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
theorem conclusion : AffineWireTree.Solves t18316 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18316

namespace W113Vega13.C00.N18318
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18318
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18318.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4822e,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,73063,0x110101002110,[.raw 2 0x35ddfd7 6 0x13502013602]⟩,⟨2,0x1cafc,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,13909,0x1001010112001,[.raw 2 0x1f775fd 6 0x13602013502]⟩,⟨2,46958,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,80317,0x100102111100,[.raw 2 0x37df55f 10 0x1370134012d06012b02]⟩,⟨2,0x1d260,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013702]⟩,⟨2,0x216e7,0x1000110121100,[.raw 2 0x1fd775f 8 0x138022404013002]⟩,⟨2,657,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370134012d06]⟩,⟨2,21741,0x1001012110001,[.raw 2 0x1f775fd 10 0x136012c012b06013502]⟩,⟨2,16314,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04013402]⟩,⟨2,6977,0x111001020011,[.raw 2 0x357dff5 8 0x130020138022404]⟩,⟨2,27259,0x1110012000111,[.raw 2 0x15f7fd5 10 0x137012d012b06013402]⟩,⟨2,20346,0x102101111000,[.raw 2 0x37dd57f 8 0x134020b04013202]⟩,⟨2,23161,0x1100100111200,[.raw 2 0x17df57f 10 0x1370201340132012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18318.length) := [(3786,0,0),(8628,0,1),(7791,0,2),(6230,0,3),(5892,0,4),(8013,0,5),(8945,0,6),(8177,0,7),(9697,0,8),(8691,0,9),(8622,0,10),(5908,0,11),(5693,0,12),(0xaedbe,0,51),(2523,1,1),(6849,1,2),(9270,1,3),(10994,1,4),(9124,1,5),(6087,1,6),(7947,1,7),(7630,1,8),(7809,1,9),(6226,1,10),(8614,1,11),(8889,1,12),(3225,2,2),(8219,2,3),(9709,2,4),(9202,2,5),(8198,2,6),(7252,2,7),(6909,2,8),(9087,2,9),(6739,2,10),(7443,2,11),(8422,2,12),(3556,3,3),(6714,3,4),(7654,3,5),(9431,3,6),(6711,3,7),(8159,3,8),(9152,3,9),(7522,3,10),(8054,3,11),(7767,3,12),(0x198055,3,35),(0xaf61b,3,50),(0x2fe8c9,3,51),(1701,4,4),(7114,4,5),(10409,4,6),(7777,4,7),(8859,4,8),(8206,4,9),(9268,4,10),(6754,4,11),(6353,4,12),(2683,5,5),(7148,5,6),(7925,5,7),(8686,5,8),(6660,5,9),(8986,5,10),(10073,5,11),(8540,5,12),(2558,6,6),(8155,6,7),(7501,6,8),(6665,6,9),(7057,6,10),(10611,6,11),(9880,6,12),(3837,7,7),(9142,7,8),(8488,7,9),(8091,7,10),(6915,7,11),(6534,7,12),(0x4f341,7,34),(2425,8,8),(7734,8,9),(8532,8,10),(6973,8,11),(9135,8,12),(2706,9,9),(8667,9,10),(9723,9,11),(8821,9,12),(3513,10,10),(6958,10,11),(7205,10,12),(2837,11,11),(7113,11,12),(14984,11,55),(3289,12,12),(0x5f15a,12,46),(0x7e9db,14,36),(0x3d898,15,36),(1640,15,53),(0x1b838,15,54),(0x2fbfb,17,36),(78350,18,47),(93401,18,52),(61619,20,35),(40349,21,36),(0x793f9,24,35),(0xc581c,24,36),(70909,24,46),(0x935ac,24,53),(0x5cc96,24,54),(16078,25,52),(57274,25,55),(59348,26,36),(0x48dbe,27,36),(0x1e4f4,28,36),(0x1c7a8,29,35),(0xc6172,32,36),(63756,32,46),(0x67110,32,51),(93973,32,53),(0x390bc,32,54),(0x24ebc,33,36),(0x1699d0,34,45),(0x6b5b9,34,46),(0x1fe87c,34,52),(0x1ef7d,34,54),(0x275b2a,34,56),(7389,35,40),(0x5429d0,35,50),(0x152574,35,51),(0x10091a,35,52),(0x27c982,35,53),(0x8670b,35,55),(9763,36,44),(0x32e47a,36,50),(0xedc50,36,55),(0x2e4e8,43,43),(0xbd1d0,43,45),(0xc7556,43,50),(0x49925,43,52),(0x14a9c9,43,56),(0x2f31b,44,52),(0x4945c,44,53),(0x28176,45,51),(0x3060d,46,50),(0x102783,46,51),(0xf5046,46,55),(0x51e44,50,51),(0x4d7e9,50,54),(34872,51,51),(0x94774,51,54),(0xa1d82,51,55),(0x1a5a04,51,56),(0x35543,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3948,![0,2,0,-4,2,-1,-1,-4,1,1,-4,4,3]),(54,![29,-39,-10,22,38,-1,-40,26,-21,-21,0,24,35]),(707,![3,3,-3,40,37,-4,8,-19,-31,-33,3,23,24]),(27,![20,34,20,-11,-30,-40,-13,26,-17,-16,35,15,19]),(1154,![8,0,21,40,-16,9,-2,19,-15,-15,-3,-25,-8]),(152,![13,-11,-7,-8,-10,-12,-40,25,33,26,12,-20,-19]),(521,![16,-29,5,21,39,1,-40,-2,2,-17,-21,28,14]),(2429,![15,-18,-39,-6,28,40,6,5,-40,38,-16,-39,6]),(185,![34,20,3,-20,-4,-20,-16,18,-40,-5,25,9,21]),(1097,![10,-10,-22,-27,40,-35,-23,-20,29,23,-11,36,10]),(285,![39,-4,-15,-40,-16,-7,-22,37,13,11,27,-34,-23])]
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
theorem conclusion : AffineWireTree.Solves t18318 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18318

namespace W113Vega13.C00.N18319
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18319
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18319.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2025fa1256930,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013702]⟩,⟨2,0x1480d31d69d54,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020138020404]⟩,⟨2,0x22782f594f6be,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x11522eb1d1f9a,0x1001012110001,[.raw 2 0x1f775fd 10 0x136012c012b06013502]⟩,⟨2,0x140fbd384e732,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370134012d06]⟩,⟨2,0x20c3429d52756,0x110101010021,[.raw 2 0x35dddfd 8 0x138020404012f02]⟩,⟨2,0x642ef4827a1c,0x1001010111002,[.raw 2 0x1f7757f 15 0x13602013801350132012c0200020b]⟩,⟨2,0x2221c0e366642,0x110101002110,[.raw 2 0x35ddfd7 6 0x13502013602]⟩,⟨2,0x4a0f5474a33a,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013802]⟩,⟨2,0xd8b2e8b40e0a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x26cc2a03c894,0x1001200111100,[.raw 2 0x1f7f55f 12 0x13701340132060138020704]⟩,⟨2,0xf14026d528b8,0x100102111100,[.raw 2 0x37df55f 10 0x1370134012d06012b02]⟩,⟨2,0x1741d150a4a18,0x1002110101100,[.raw 2 0x1fd775f 10 0x1340133013206013002]⟩,⟨2,0x8827899bad8c,0x110211000011,[.raw 2 0x35f5ff5 12 0x13802070401370134013206]⟩,⟨2,0x2d1ba98fe372,0x110101000112,[.raw 2 0x35ddfd7 15 0x13801350132012c0200020b013602]⟩,⟨2,0x197847eeb1266,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201370134013206]⟩,⟨2,0x1320b00c95de0,0x112001010011,[.raw 2 0x35fddf5 10 0x1300201340133013206]⟩,⟨2,0x21499d392184,0x110101210001,[.raw 2 0x35dddfd 23 0x1438143605320f2c0a2b0a220620021d020f1413012f02]⟩,⟨2,0x3c6e6560b430,0x11011000211,[.raw 2 0x3d75ff5 10 0x1340132012d06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18319.length) := [(0x3c05a45ad9388,3,45),(0x69d8c1b1f9e6,7,40),(0x13ca8147ca85c2,7,50),(0x2a190543b704ea,11,55),(0x5f18e6c869614,13,48),(0x315698eb85d34,13,54),(0x175c3a810d6b8,13,56),(0xa8260427207f2,15,54),(0x68d4ad983c130,15,56),(0x45bbde2daad4,16,45),(0x1be2103e831c,20,43),(0x6f6c1f3dc610,20,52),(0x1cd0a5d31d90,21,47),(0x1d274cc881764,21,52),(0xdd098c8140354,22,35),(0x977fc2d733bc4,22,45),(0x90de5788f3f80,24,34),(0xcfb5812546b0,24,35),(0x1451765da996,24,38),(0x1613dbe6ed02,24,40),(0x36256c16d1942,24,46),(0x1382a3cff7c7a,24,50),(0x945ea3da061dc,24,51),(0x18d2dd3f1100a,24,52),(0x79595377ac86c,24,56),(0x20567b916ae7c,25,35),(0x1193a09a731b0,25,52),(0x90e259448fe92,25,56),(0x60d9c4be0182a,29,56),(0x1257da438aea8,30,32),(0x3d801e60c2010,30,35),(0x361389e6bfa36,30,50),(0x3d84d8f82293c,31,35),(0x443df8ba67900,31,54),(0x66172c1243240,31,56),(0x60cfbad70c90,32,34),(0x21ea46779788c,32,35),(0x14e2b64bcc3bb8,32,36),(0x4639a6adee376,32,52),(0xb1f56273a03c,32,54),(0x54d1151c0272c,32,56),(0x6c414e6623d18,33,51),(0x4e63f7beaf330,33,54),(0x674075fb85e76,33,56),(0x833dcc533d1a4,34,45),(0xe13da1e9577ec,34,52),(0x28c76322543e2a,35,43),(0x5a37d6889d346,35,47),(0x109ab6d18af88,36,38),(0x23c4cd754da1fe,36,50),(0x1dcc096f9a30,38,46),(0x11ceaeaa0ca1f5,43,43),(0x336d95fddbb3,44,44),(0x67b41c99a76d,44,47),(0x19d8874a721b18,44,48),(0x161614ad255b5,44,51),(0xa35cbacb8869,44,55),(0x4a0c6be0aad2d,44,56),(0x22a263c273911,45,51),(0xb32c7d7e97244,45,53),(0xd813652eb51e2,45,56),(0xd7184b6709d33,46,51),(0x48905193031a2,47,47),(0x759392ce4c54e,47,49),(0xb8c7c29d92820,47,55),(0x91f3653b96a52,48,48),(0x89ac8a54edd18,48,51),(0x53b3242ab1c38,48,54),(0x2279806b0448e,51,55),(0x52dfcaf455333,52,52),(0xf9c6630f488c2,53,53),(0x8250b94cd66c7,54,54),(0x88ae645494490,55,55)]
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
theorem conclusion : AffineWireTree.Solves t18319 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18319

namespace W113Vega13.C00.N18324
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18324
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18324.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x112ce5ef,0x1001010100120,[.raw 2 0x1f777df 10 0x1380201300224020306]⟩,⟨2,0x6d50598,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xb73c05c,0x1000110121100,[.raw 2 0x1fd775f 10 0x1360224020306013002]⟩,⟨2,0x6f3e02c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x4e9d875,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xdfac83,0x110101011021,[.raw 2 0x35ddd7d 10 0x1300224020306013802]⟩,⟨2,0x7f28fb1,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xae7216,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x12fafff,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12d0222020c06013402]⟩,⟨2,0x1970732,0x1112010000111,[.raw 2 0x15f7fd5 10 0x1330132013006013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18324.length) := [(0xabc9a,0,0),(0x15793a,0,1),(0x157980,0,2),(0x15797a,0,3),(0x15765f,0,4),(0x157603,0,5),(0x1577ff,0,6),(0x157711,0,7),(0x157498,0,8),(0x157578,0,9),(0x1579a3,0,10),(0x157882,0,11),(0x157a54,0,12),(0xabc97,1,1),(0x15784e,1,2),(0x157822,1,3),(0x15792b,1,4),(0x1576ad,1,5),(0x1576c9,1,6),(0x157459,1,7),(0x157758,1,8),(0x157658,1,9),(0x157597,1,10),(0x1579c8,1,11),(0x157960,1,12),(0xab84e,2,2),(0x1577e2,2,3),(0x157717,2,4),(0x157465,2,5),(0x1574bf,2,6),(0x15799d,2,7),(0x157990,2,8),(0x157c90,2,9),(0x157645,2,10),(0x157c78,2,11),(0x157afa,2,12),(0x230d8ed79,3,3),(0x157693,3,4),(0x157649,3,5),(0x157761,3,6),(0x15780f,3,7),(0x157600,3,8),(0x1575e6,3,9),(0x157a3d,3,10),(0x157940,3,11),(0x11c1420b8,3,12),(0x8502d66,3,26),(0xe7169b2b,3,36),(0xc915b90e,3,45),(0x234fd979,3,53),(0xbf1a85fd,3,54),(0x6cc65dc,3,57),(0xabb67,4,4),(0x1577ae,4,5),(0x157740,4,6),(0x157646,4,7),(0x157624,4,8),(0x157a4c,4,9),(0x157572,4,10),(0x15782b,4,11),(0x157acb,4,12),(0xabcbd,5,5),(0x1576ec,5,6),(0x157734,5,7),(0x157934,5,8),(0x157ac6,5,9),(0x15754c,5,10),(0x157897,5,11),(0x15756f,5,12),(0xabac5,6,6),(0x157954,6,7),(0x1578b6,6,8),(0x157a28,6,9),(0x1577a4,6,10),(0x1578e5,6,11),(0x1576f5,6,12),(0xabe4c,7,7),(0x1577fa,7,8),(0x1573c6,7,9),(0x157ce2,7,10),(0x15727f,7,11),(0x157369,7,12),(0xabb48,8,8),(0x157856,8,9),(0x157768,8,10),(0x157407,8,11),(0x1576ed,8,12),(0xab98b,9,9),(0x15753e,9,10),(0x157321,9,11),(0x1573b7,9,12),(0xabefb,10,10),(0x157789,10,11),(0x15759f,10,12),(0xabc34,11,11),(0x157894,11,12),(0xabd68,12,12),(0x35d2013,12,53),(0x695cdb92,12,57),(0x5708b58,13,53),(0xd665133,14,36),(0x5546480,14,53),(0x9114dc,15,45),(0x449b4e3,15,55),(0x600b52b,16,45),(0x12ea2d7,16,46),(0x20932d06,17,36),(0x3059a38,17,53),(0xb5f3965,21,51),(0x1714a146,22,51),(0x382e0b2d,24,36),(0x8ab3826,24,53),(0x72c6752,26,51),(0x14aa284,29,53),(0x739b13a,31,51),(0x13e1cf40,32,35),(0x2eeab8ad,32,36),(0x8c18a60,32,46),(0x2bf20182,32,51),(0x35bf36f3,34,52),(0x140b7f31,34,55),(0x12b55011,35,44),(0x54aab20f,35,46),(0x141af47e8,35,50),(0x6879355f,35,51),(0x7c0e3c39,35,52),(0xb60d9883,35,54),(0x374e2831,35,55),(0xb83480b1,36,45),(0x16bd23a7a,36,50),(0x5a1fc039,36,51),(0x59c0a218,36,52),(0x7a4d6be7,36,54),(0x20d220,38,53),(0x3d3d06,39,53),(0x11f8478,40,56),(0x1698266b,43,43),(0x1376e55c,43,50),(0x2e40cd4e,43,53),(0x1ab31a2a,43,54),(0xb5cf4a0,43,56),(0x1346f8a6,43,57),(0x2c943ef6,46,51),(0x962eeae,46,52),(0x1864791b,46,54),(0x938212b,46,56),(0x160896ab,47,50),(0x30d96580,47,51),(0x1f488f85,50,56),(0xc17135e,50,57),(0x6e99143,51,51),(0x3cf62f1a,51,54),(0x1ae3e947,51,55),(0x122dd6bf,51,56),(0x29f60f8a,52,52),(0xc481ac6,52,55),(0x12955c20,52,56),(0xa61a57,54,55),(0x6a2f48b,54,57),(0x376fb71,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1483ced,![1,2,0,0,2,-1,0,-4,0,0,-3,3,4]),(0x2588d,![12,25,5,0,17,-10,-3,-40,-4,-3,-33,25,38]),(0x2e71b,![30,8,5,31,-12,-18,-3,8,-22,-25,40,26,8]),(0x9c287,![2,13,-40,0,-4,-12,2,-3,12,24,-20,31,28]),(0x4f2d0,![16,-10,-2,0,2,-37,-13,40,7,-2,23,-16,23]),(0x103515,![26,-14,-7,0,40,-11,-9,-13,36,-29,-16,11,-20]),(0x1a0174f,![1,-1,1,0,1,0,1,-1,-3,-3,2,4,2]),(0xb3a0c,![12,-7,-40,0,-6,-19,-31,33,11,40,7,20,9]),(0x1be10,![5,-3,-12,0,31,-23,13,-16,18,-11,-22,6,40]),(7438,![10,18,13,0,-23,-40,13,38,20,-27,19,-27,7])]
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
theorem conclusion : AffineWireTree.Solves t18324 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18324

namespace W113Vega13.C00.N18325
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18325
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18325.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x64cebfde9806b3e,0x1000110121100,[.raw 2 0x1fd775f 10 0x1360224020306013002]⟩,⟨2,0x10b0d195ad11048e,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020704013002]⟩,⟨2,0xd0bdee67df037d8,0x1001010210001,[.raw 2 0x1f77dfd 16 0x135020139013401330130012d02010c]⟩,⟨2,0xd0e35dfd082f2ea,0x1001010100120,[.raw 2 0x1f777df 10 0x1380201300224020306]⟩,⟨2,0x1db39c6b85b2598,0x1001010121100,[.raw 2 0x1f7775f 10 0x1360203040130022404]⟩,⟨2,0x8795a8aa025fdba,0x1001010120100,[.raw 2 0x1f777df 10 0x1360201300224020306]⟩,⟨2,0x3605511c294790c,0x110101011021,[.raw 2 0x35ddd7d 10 0x1300224020306013802]⟩,⟨2,0x5a1bf0322568ec2,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x70cba0bf0eda1aa,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x14c7dfd151d4eac,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13402012d0222020c06]⟩,⟨2,0x8c00b6778e2394,0x121001010011,[.raw 2 0x377ddf5 8 0x130020139020704]⟩,⟨2,0x2924132f6925228,0x112001010011,[.raw 2 0x35fddf5 10 0x1300201340133013206]⟩,⟨2,0x24a0b8fe6c38fd0,0x1112010000111,[.raw 2 0x15f7fd5 10 0x1330132013006013402]⟩,⟨2,0xce5f68068b64c0,0x110101210001,[.raw 2 0x35dddfd 18 0x1390135013401330230012d02240e012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18325.length) := [(0x2c33c1b27ab569c4,3,13),(0x7eed3f13da79c40,3,15),(0x1f31533901ee60f0,3,18),(0x8b0d83dfd233378,3,19),(0x286ab844438d55f4,3,21),(0xa8a986beb6398c,3,41),(0x600e993c9eb7bc8,7,45),(0xb5280845374e8a6,12,55),(0x627cb13afa1c1d6,13,47),(0xf512f5a4d2d3f48,14,35),(0x28f1911ec34cbcb4,14,36),(0xcbbb059a5b41528,14,47),(0x281b87507ea28f2,14,51),(0x1f0774c3d10984b0,14,53),(0x7f08d3fa19f5d60,15,46),(0xdcee84304199626,15,51),(0x93c93240e7f3716,16,47),(0x2bb5e87bf05733f8,17,36),(0x3caff10456ba12,17,47),(0x1b6e8f101604bc00,21,51),(0x3b2a2eba19f78f98,24,35),(0x327e25fbf18d77a,24,46),(0x5db95266ee8b3e4,25,47),(0xc136cdaa5d5da70,25,54),(0xc834cf0787c93fa,26,47),(0x2e0185b820814452,26,51),(0xb18750abe077b9e,26,55),(0xa9ed1545c0de7d0,29,48),(0x100cd633d9e790e6,29,52),(0x725c8cdc76fee1c,30,52),(0x41d9b57373042a6,30,56),(0x19fbf2e8b17a44bc,30,57),(0x182cb2e83c083074,31,35),(0x5da8cdc6bfe0f9c,31,57),(0x5d1808ba196dae6,32,47),(0x7062890ab817ebc,33,33),(0x83e62c1e36d15c,33,44),(0x549a86cfdbdef0a,33,47),(0x22b45d241fd5e9d2,34,46),(0x17a32641758db99e,34,52),(0x29c020f47f0798a,35,38),(0x6c8b4e325970e32,35,43),(0x1ec0749041c95e58,35,54),(0x55045e1c926bc4aa,35,57),(0x956e6606a1ebbc54,36,46),(0x6291a22d712b11d4,36,54),(0x96e35e68aa567b6a,36,55),(0x10176d92b8bad6f02,36,57),(0x1e754aa79309c90,38,45),(0x2ec21d3c925d556,38,51),(0x2e28a5c69fc0811,39,52),(0x32495c4df1f496d,39,56),(0x14fad4380b08df0,40,45),(0x411b83df3ccd86,40,51),(0x2f499aa85894f8,42,51),(0x294db8a1509e4221,43,43),(0xb3bb8d1642cadcd,43,45),(0x360fcc628f4ef5bc,43,53),(0x1299eedb9bc42dbf,44,44),(0x1d3f31388e4699da,44,56),(0x4feb877817db51cb,45,45),(0xfa4c3400f3b95b3,45,54),(0x89f225cee15278b5,45,56),(0x19e8adddda4d69cc,45,57),(0x32489bbc1f152704,46,52),(0x49f1d652ac6575c8,46,53),(0x21a171068de51c27,46,54),(0x1eea75286e80b6f9,47,57),(0x2e04c9e6be892e1,50,53),(0x8acbe2b4aa96620,51,51),(0x17d443f09b573797,52,52),(0x2ae990fad48641f,52,57),(0xed23aa15c7c156e,53,53),(0xf75023ae2cb8141,53,57),(0x71dc180d25f7a781,54,55),(0x69c3245738c3aa4c,54,57),(0x10ebb0c67d6eb8a6,55,55),(0x1d760affa5d97b5d,56,56)]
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
theorem conclusion : AffineWireTree.Solves t18325 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18325

namespace W113Vega13.C00.N18327
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18327
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18327.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1ddfb,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x27102,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013802]⟩,⟨2,37433,0x1001010100112,[.raw 2 0x1f777d7 8 0x12e020c04013802]⟩,⟨2,0x23a5d,0x1000110121100,[.raw 2 0x1fd775f 12 0x1380136012f022408013002]⟩,⟨2,92933,0x110101012001,[.raw 2 0x35dddfd 6 0x13802012f02]⟩,⟨2,7354,0x110101011002,[.raw 2 0x35ddd7f 8 0x13802012e020c04]⟩,⟨2,82050,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,53731,0x11021000011,[.raw 2 0x3d7dff5 8 0x139020133020404]⟩,⟨2,0x1a3aa,0x11012000011,[.raw 2 0x3d77ff5 12 0x139020138012f012c020c08]⟩,⟨2,34362,0x1000120111100,[.raw 2 0x1fdf55f 16 0x1380136012f02240801390133013006]⟩,⟨2,34204,0x1100120111100,[.raw 2 0x17df55f 8 0x133020404013902]⟩,⟨2,87289,0x1100102111100,[.raw 2 0x17df55f 12 0x138012f012c020c08013902]⟩,⟨2,29228,0x100102111100,[.raw 2 0x37df55f 10 0x138012f012c06012b02]⟩,⟨2,4027,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12d0222020c06013402]⟩,⟨2,1577,0x1110210000111,[.raw 2 0x15f7fd5 12 0x13301320130022408013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18327.length) := [(28163,0,0),(55164,0,1),(55775,0,2),(56363,0,3),(56101,0,4),(54464,0,5),(54763,0,6),(55576,0,7),(54492,0,8),(54488,0,9),(55057,0,10),(55243,0,11),(55246,0,12),(27760,1,1),(54745,1,2),(55185,1,3),(55563,1,4),(55042,1,5),(54783,1,6),(55510,1,7),(55400,1,8),(55416,1,9),(54869,1,10),(55555,1,11),(55172,1,12),(0x16589a,1,54),(28058,2,2),(55814,2,3),(55140,2,4),(55057,2,5),(55506,2,6),(55007,2,7),(54542,2,8),(54598,2,9),(55646,2,10),(54702,2,11),(55227,2,12),(0xe1f8d,2,35),(0x6abacf,2,36),(28194,3,3),(55978,3,4),(54400,3,5),(54764,3,6),(55543,3,7),(54444,3,8),(54447,3,9),(55148,3,10),(55156,3,11),(55287,3,12),(0x28f7ac,3,36),(0x43520,3,51),(0x4dfd7,3,55),(28111,4,4),(54419,4,5),(54452,4,6),(55801,4,7),(54853,4,8),(54869,4,9),(54682,4,10),(55560,4,11),(55223,4,12),(0x64349,4,55),(27901,5,5),(55744,5,6),(54794,5,7),(55533,5,8),(55591,5,9),(55484,5,10),(55024,5,11),(55207,5,12),(27965,6,6),(54683,6,7),(55326,6,8),(55277,6,9),(55702,6,10),(54790,6,11),(55193,6,12),(27787,7,7),(55120,7,8),(55142,7,9),(54863,7,10),(55503,7,11),(55188,7,12),(27880,8,8),(55759,8,9),(55144,8,10),(55396,8,11),(55167,8,12),(27891,9,9),(55073,9,10),(55387,9,11),(55180,9,12),(27802,10,10),(54884,10,11),(55207,10,12),(27761,11,11),(55189,11,12),(0x4c8f5,11,55),(27619,12,12),(0xa8f96,12,33),(0x2006c2,12,47),(0x928fd,12,48),(16498,13,53),(69225,13,55),(4758,15,51),(69555,15,55),(58878,19,52),(42569,19,54),(14247,20,47),(0x8961f,22,51),(90341,24,51),(50943,25,50),(50269,25,53),(0x64d66,26,51),(67364,28,51),(0x3458d,31,35),(0x7efdf,32,35),(0x126908,32,36),(0x24e08,32,47),(0xc8146,32,51),(0x4373c,32,55),(0x519ac,33,36),(53442,33,51),(25329,33,55),(0xaaa51,34,44),(0x10a8de,34,47),(81538,34,49),(0xfabca,34,52),(0xdeda0,34,54),(0x4cb77e,35,50),(0x36621,35,52),(0x50de3,35,54),(0x1e2f3e,35,55),(0x21033b,35,56),(4957,36,38),(1720,36,45),(0x1d944,36,46),(7524,36,48),(0x257147,36,50),(0x1e7a1f,36,54),(0x23a084,36,56),(0xba12d,36,57),(24454,38,51),(5539,39,44),(9485,39,47),(0x5a149,44,52),(0xe7f8b,45,51),(0x450dc,46,52),(34411,46,57),(0x14b711,47,47),(39835,47,49),(0x26bd3,47,54),(0x55256,48,55),(0x110d11,51,53),(0x358eb,52,52),(0x20f42,53,54),(84001,53,56),(0x431bb,53,57),(0xbda1c,54,55),(0x6b4e8,54,57),(0x997e6,55,56),(17422,56,56),(0xcb0e1,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(734,![9,-26,40,13,-21,8,28,-19,-20,-20,26,-26,1]),(468,![40,4,14,40,34,-29,-22,17,-23,-23,-9,4,2]),(54019,![0,3,4,-2,1,0,1,-4,0,0,-3,3,2]),(1347,![12,-18,-22,6,18,14,12,-14,4,4,-17,-18,40])]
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
theorem conclusion : AffineWireTree.Solves t18327 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18327

namespace W113Vega13.C00.N18328
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18328.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,84727,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x3b780,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013802]⟩,⟨2,0x1ef5a,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,2068,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,7810,0x1001010101210,[.raw 2 0x1f77777 10 0x12f0201380132012c06]⟩,⟨2,70476,0x100102111100,[.raw 2 0x37df55f 10 0x138012f012c06012b02]⟩,⟨2,53686,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020138012f012c06]⟩,⟨2,0x2a5a6,0x1000110121100,[.raw 2 0x1fd775f 12 0x1380136012f022408013002]⟩,⟨2,0x1c114,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,31827,0x110101012001,[.raw 2 0x35dddfd 6 0x13802012f02]⟩,⟨2,10714,0x110101011002,[.raw 2 0x35ddd7f 8 0x13802012e020c04]⟩,⟨2,47624,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,14814,0x11011000211,[.raw 2 0x3d75ff5 10 0x1340132012d06013902]⟩,⟨2,17417,0x1112010000111,[.raw 2 0x15f7fd5 10 0x1330132013006013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18328.length) := [(1964,0,0),(4132,0,1),(4037,0,2),(3856,0,3),(3838,0,4),(4267,0,5),(3924,0,6),(3896,0,7),(4186,0,8),(4156,0,9),(4172,0,10),(4121,0,11),(3853,0,12),(2129,1,1),(3979,1,2),(4176,1,3),(4466,1,4),(3785,1,5),(4120,1,6),(4166,1,7),(4016,1,8),(3982,1,9),(3668,1,10),(4283,1,11),(4205,1,12),(1636,2,2),(3753,2,3),(3423,2,4),(4288,2,5),(3557,2,6),(4301,2,7),(4574,2,8),(4586,2,9),(4607,2,10),(3990,2,11),(3936,2,12),(0x21c535,2,36),(0x1cd229,2,51),(1850,3,3),(3602,3,4),(4445,3,5),(3748,3,6),(3930,3,7),(4362,3,8),(4354,3,9),(4314,3,10),(4185,3,11),(3855,3,12),(0xf4d3c,3,35),(0x293ca,3,51),(0x199487,3,54),(0x54420,3,55),(1825,4,4),(4363,4,5),(3582,4,6),(4068,4,7),(4510,4,8),(4524,4,9),(4180,4,10),(4445,4,11),(3891,4,12),(1904,5,5),(4331,5,6),(4227,5,7),(3844,5,8),(3844,5,9),(3985,5,10),(3808,5,11),(4326,5,12),(1825,6,6),(4148,6,7),(4464,6,8),(4442,6,9),(4368,6,10),(4135,6,11),(3903,6,12),(0x71702,6,47),(1865,7,7),(4013,7,8),(3989,7,9),(3976,7,10),(4199,7,11),(3843,7,12),(1837,8,8),(3679,8,9),(3766,8,10),(3987,8,11),(4230,8,12),(1843,9,9),(3786,9,10),(4001,9,11),(4224,9,12),(2092,10,10),(3673,10,11),(4095,10,12),(2131,11,11),(4234,11,12),(1944,12,12),(0x2cdc7,13,53),(53486,13,55),(81683,14,47),(0x652b6,15,51),(41864,16,46),(51933,18,54),(0x1f96f,21,47),(40977,22,51),(0x7033f,24,51),(22292,25,54),(0x370d8,25,57),(0x26b95,29,52),(0x43611,29,54),(0x7d910,31,36),(0x3d3fa,32,35),(0x104bb4,32,36),(77204,32,43),(58899,32,45),(26540,32,46),(0x51412,32,51),(20959,32,52),(0x52c33,32,56),(0x3bdcd,33,36),(0x42d95,33,51),(0x17c41a,34,52),(0xd2fcf,35,35),(0x339f3,35,43),(0xb806c,35,45),(0x677846,35,50),(0x380b01,35,51),(0x3a3782,35,52),(0x286eb9,35,54),(0x19fd1f,35,55),(0x34f7da,35,56),(0x192c4d,36,45),(0x98436,36,46),(0x9497d,36,47),(0x3d6974,36,50),(0x2aaa78,36,52),(0x334437,36,54),(0x105416,36,55),(0x339572,36,56),(4961,39,46),(10266,39,47),(808,39,52),(2132,41,52),(12632,42,52),(0x87e5c,43,43),(0x4f974,43,45),(0x57313,43,47),(0x3f876,43,52),(0x112546,43,54),(79157,45,55),(0x875a5,46,51),(0x97244,46,54),(0x13577e,47,47),(0x31481,49,52),(0x973ee,51,56),(0x3b3c9,51,57),(0x74d37,52,52),(0xc25a0,52,54),(97865,53,57),(0xd7a24,55,56),(16468,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(423,![5,-37,19,4,-27,11,6,-3,-4,-4,40,-37,-7]),(3988,![1,-1,4,3,4,-2,3,0,-3,-3,-2,-1,1]),(105,![12,-10,40,27,36,-22,31,-1,-30,-30,-21,-10,14]),(948,![21,-14,-32,19,6,-25,-7,40,8,8,5,-14,24]),(43733,![3,-4,2,3,-2,1,2,3,-2,-2,1,-3,-4]),(23556,![1,0,-1,3,3,-2,2,1,-2,-2,-1,0,4])]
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
theorem conclusion : AffineWireTree.Solves t18328 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18328

namespace W113Vega13.C00.N18329
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18329
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18329.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x53e79,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,27788,0x100120111100,[.raw 2 0x37df55f 12 0x1370135012c040308012b02]⟩,⟨2,24532,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1320201340133013006]⟩,⟨2,33280,0x1002110101100,[.raw 2 0x1fd775f 10 0x1340133013206013002]⟩,⟨2,0x1c4a5,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1350201370206020306]⟩,⟨2,19386,0x1112010000111,[.raw 2 0x15f7fd5 10 0x1330132013006013402]⟩,⟨2,58795,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x22149,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,24855,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,95616,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,27066,0x110210000111,[.raw 2 0x35f7fd5 8 0x137020004013102]⟩,⟨2,8965,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,6570,0x1000110121100,[.raw 2 0x1fd775f 10 0x1360224020306013002]⟩,⟨2,56284,0x110121001110,[.raw 2 0x35ddf57 10 0x1370206020306013502]⟩,⟨2,8086,0x110120001110,[.raw 2 0x35dff57 10 0x1370203040135020604]⟩,⟨2,9634,0x111001020011,[.raw 2 0x357dff5 10 0x1300201360224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18329.length) := [(5741,0,0),(12281,0,1),(11056,0,2),(11381,0,3),(11249,0,4),(11869,0,5),(11905,0,6),(12269,0,7),(12603,0,8),(12924,0,9),(11388,0,10),(11602,0,11),(12345,0,12),(0xb750a,0,55),(5910,1,1),(12121,1,2),(11962,1,3),(12692,1,4),(11636,1,5),(11818,1,6),(11556,1,7),(11690,1,8),(11601,1,9),(11863,1,10),(12961,1,11),(11917,1,12),(6210,2,2),(11217,2,3),(10993,2,4),(12934,2,5),(13233,2,6),(10905,2,7),(11868,2,8),(12186,2,9),(11424,2,10),(12580,2,11),(11367,2,12),(0x1a6bf0,2,36),(5572,3,3),(10759,3,4),(12462,3,5),(12785,3,6),(11810,3,7),(12584,3,8),(12734,3,9),(11295,3,10),(11902,3,11),(11784,3,12),(0xdca1b,3,22),(0x1eb34,3,34),(0x9c4a6f,3,35),(0x69e86c,3,36),(0x3bd463,3,50),(0x52f7ac,3,51),(0x12524b,3,52),(0x1fa65c,3,53),(5801,4,4),(11923,4,5),(12312,4,6),(11432,4,7),(12676,4,8),(13404,4,9),(10577,4,10),(13373,4,11),(12569,4,12),(6229,5,5),(12245,5,6),(11518,5,7),(11255,5,8),(11058,5,9),(12478,5,10),(11482,5,11),(11325,5,12),(5885,6,6),(11622,6,7),(10953,6,8),(10865,6,9),(12691,6,10),(11193,6,11),(11498,6,12),(6452,7,7),(12616,7,8),(12237,7,9),(12013,7,10),(11099,7,11),(12043,7,12),(5873,8,8),(11376,8,9),(12470,8,10),(11328,8,11),(12146,8,12),(5494,9,9),(12526,9,10),(12186,9,11),(12123,9,12),(5813,10,10),(11370,10,11),(11611,10,12),(6731,11,11),(12804,11,12),(6154,12,12),(0x51db1,12,14),(0x29f0f,12,18),(5480,12,19),(0x55955,12,25),(0x157c58,12,29),(0x6138a,12,46),(0x2e2ee,12,53),(0x216d8,13,53),(94257,14,36),(0x1a269,14,55),(46174,17,36),(61320,21,55),(0x47cc8,24,36),(0x28cd2,25,50),(31026,26,53),(0x2308b,28,55),(0x4b5de,29,53),(0x82725,29,55),(0xb943f,32,35),(0xe73b0,32,36),(0x2fe6c,32,47),(0xa0b65,32,51),(0x20d95,32,55),(33465,33,51),(87223,33,55),(0x389bf,34,44),(23521,34,45),(0xcb713,34,51),(0x1e76af,34,52),(0x32a277,34,54),(58978,35,45),(0xa6493,35,46),(0x1108fd,35,47),(0x463b00,35,50),(0x77b17,35,51),(0x1bda0c,35,52),(0x1793ff,35,54),(0x90bb2,36,46),(0x360936,36,50),(0x23a8d2,36,51),(0x166a44,36,54),(515,42,55),(0xc211c,43,43),(0x4e6d6,43,47),(0x2fb66,43,49),(0x3ccb3,43,52),(0x9f004,43,53),(0x9d1e0,43,54),(0x105d17,43,55),(0x8828b,45,55),(0x82ef0,46,55),(0x1e499b,47,51),(0x49fca,47,53),(70128,47,54),(0x118769,50,51),(0x69b01,50,53),(0xf8164,50,55),(0x30fff,51,51),(0xac125,52,52),(0x22d2d,52,55),(0x52dc3,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(486,![24,-10,26,34,40,-16,-28,6,-26,-38,28,-9,-1]),(513,![4,16,-9,-7,30,-20,-18,-6,2,14,-17,40,23]),(464,![20,-12,-40,1,-5,-24,-22,40,24,10,5,-27,11]),(307,![34,-40,-18,-11,1,-4,25,-2,11,-21,3,40,-29])]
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
theorem conclusion : AffineWireTree.Solves t18329 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18329

namespace W113Vega13.C00.N18332
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18332
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18332.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x6a363ff341cc5ac317070a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13802012b020b04]⟩,⟨2,0x2866d9defa1db1cbc54d88,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x3b07d6acbab853d53f13e6,0x1000100211100,[.raw 2 0x1fdfd5f 25 0x13802193619353230322e192d01290228022732230a1e6415]⟩,⟨2,0x1cae788f9292d0a127d37c,0x1001010210001,[.raw 2 0x1f77dfd 31 0x13502143819360f2e052c022728230a210820021e061d021902150410411b]⟩,⟨2,0x4600672862f1df6f60878a,0x1001010110002,[.raw 2 0x1f775ff 23 0x1350205380f360532052e02210220021f0211020e1413]⟩,⟨2,0x15dbd471adbf6ccf51bfe,0x2100100111100,[.raw 2 0x37df55f 8 0x138020b04012b02]⟩,⟨2,0x28278e3a06e2ca4fa68c3e,0x1001010201110,[.raw 2 0x1f77f57 21 0x12f020f36143505320a2c052b0620021d02100f11]⟩,⟨2,0x5cdfb643b6b2d17d0ff34,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x19ffeb932f07cbae9090d6,0x111001020011,[.raw 2 0x357dff5 8 0x130020138020704]⟩,⟨2,0x9c95e80f1a41ea6d8b154,0x112001010011,[.raw 2 0x35fddf5 10 0x1300201340133013206]⟩,⟨2,0x277cfff6c74f45dcdefe94,0x1200110101100,[.raw 2 0x1fd775f 6 0x13302013002]⟩,⟨2,0x1dede9daecdfb4da32d508,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x136274d94b4dfdb646094,0x1100210101100,[.raw 2 0x17f775f 12 0x13302013401320130022408]⟩,⟨2,0x2848ceb7a3785c6515756e,0x110101001112,[.raw 2 0x35ddf57 23 0x5380f360532052e02210220021f0211020e1413013502]⟩,⟨2,0x11a6bb8c9466c97a0bbee2,0x1111010000211,[.raw 2 0x1577ff5 12 0x132020b0401380134012d06]⟩,⟨2,0x69a2cb4315f6dbdfbd4ec,0x110101201110,[.raw 2 0x35ddf57 31 0x143819360f2e052c022728230a210820021e061d021902150410411b013502]⟩,⟨2,0x135a2f32b5407b77856a1c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x212175bc7a61209f3f560,0x101111200,[.raw 2 0x3fdd57f 12 0x1380134012d060132020b04]⟩,⟨2,0x2a9691e1c2ca65eaa4594,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1f308195b2a5e3f200da8,0x111011200011,[.raw 2 0x3575ff5 25 0x193619353230322e192d01290228022732230a1e6415013802]⟩,⟨2,0x15513180acb35739dbfa48,0x1102111000,[.raw 2 0x3f5f57f 29 0x134022d3819370f3605350a33462d232b05250a230210080f0a0e5019]⟩,⟨2,0x2799a6310b6283764b7c4c,0x110101210001,[.raw 2 0x35dddfd 21 0xf36143505320a2c052b0620021d02100f11012f02]⟩,⟨2,0xa8a3d5d5a40609f23c94e,0x11001010211,[.raw 2 0x3d7ddf5 14 0x138013401320130012d0a013302]⟩,⟨2,0x67549ed4c1e010f882e30,0x100101210001,[.raw 2 0x37dddfd 12 0x1360135012c06012f020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18332.length) := [(0x121eb7a0246ff8c9861cd8,3,40),(0x3179533640dd3dc3b6da2,10,40),(0x3bfc855995271c475089a8,13,14),(0x2e8a3f01dea4574b741df4,13,22),(0x1073b4aaf7c35689032a608,13,35),(0x389f300dc77fd682aeef1a,13,43),(0xa726c03942bc346f681540,13,55),(0xd8e4fc4d23df3da5338c,15,42),(0x4c9ad1a60ed11778d61a72,15,51),(0xe97c6b1daa695566481de,15,54),(0x2b02fdb8c6869aaa2553c,16,21),(0x168b42959943679fdb2c4,16,22),(0x1903338b4405b8466f6fd0,17,44),(0x19e710107689b7ea820118,17,56),(0xccfa353921cdc7fbe5158,18,24),(0x3c59d52a5b127ef84ffb62,18,53),(0xacdc4a4b99b84220ff284,20,30),(0x68005a01d06bae66518df2,20,46),(0x429e243e662d7a7c3f56c4,22,53),(0x7e4b15b62d37dfabaf062,24,39),(0x1372971a9802b1383a108,24,42),(0x332fb37da89a39cc961838,24,44),(0xafd1ffaae7e9de4d2ea02,24,51),(0x7ee59d58147167db811aa0,24,52),(0x1cd5ff4743bb041bf1f6ce,25,47),(0x7e88b19fd6093dac52464,26,35),(0x58a0f9151f99ef04be01c2,26,51),(0x7ade1018de393d14cc9350,26,53),(0x3d6d493acae436a3ebe260,26,54),(0x106a2385634e03e5e8d312,26,55),(0x7d1015f08a13ecbad70158,26,56),(0x51f45b4731f2df797614,27,29),(0x435b93334a43a95795abc0,29,29),(0x77270d1541c411f2a9d7ea,29,44),(0xa66529e14df81b287db4a,29,52),(0x1ab3f2f4a886971931a84a,30,56),(0x191967de37bdf2e371310,31,32),(0x939372e98c9dd11356b2fa,31,50),(0x5c863fdb2b2854627bec80,31,54),(0x792c4bd71b5b4feffbed0,32,38),(0x562834ad6048ac8f2f192,32,40),(0x50c216802aec878c3f4e,32,42),(0x1993b52d36f9b99695e86c,32,51),(0x4b35744662f110b944a850,33,51),(0x163f0af72da5311c8448c8c,33,54),(0x856d3c57ed525cd8ef1c2,34,41),(0xf6427f743684d247303c0,35,38),(0x62be93235c0364c668ada,35,39),(0xc40ff0aece2ce64c08c9a,35,41),(0x3591ff4b5e049baffb6b60,36,38),(0x17cb9e47974c2974b67b,38,39),(0x5d2b223dae22e50743c5b,38,43),(0x4d87b38b012c16124f006,38,44),(0x1958a701d176419643d2a,38,51),(0x385f3ddfe62601ca5c6164,38,54),(0x206b5a7634fe13372c112,38,56),(0x3b00ac41461f77d16aacc,39,44),(0x1aa4081f2b224c63d9f20,39,45),(0x1c4216f96f5f10aba8381c,39,47),(0xe0fa4990186145058bc44,39,53),(0x1221847d7afe94d5b33242,40,45),(0x65a52d88f367b7b78e5cc,40,50),(0x25d0b28d05690fb740445b,40,53),(0x16b636049f69e802e4bb19,41,52),(0x1b69c8d55c6d12b8ac2990,42,45),(0x99fdb2d48336b288ca0cb,42,56),(0x2345d932dd264d940787b7,55,55)]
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
theorem conclusion : AffineWireTree.Solves t18332 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18332

namespace W113Vega13.C00.N18334
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18334
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18334.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2dce954f0526f1888be,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xfd757c3a974af96a7c,0x1001010201110,[.raw 2 0x1f77f57 21 0x12f020f36143505320a2c052b0620021d02100f11]⟩,⟨2,0x7f20d16ef4d530da78,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x2bd5ba39602b3f3fde,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2dcf703954716654d2,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0xb3e648a8040c747694,0x1001010110002,[.raw 2 0x1f775ff 8 0x135020136020204]⟩,⟨2,0x6b5676f7786b4a875c,0x1001010210001,[.raw 2 0x1f77dfd 19 0x135020a360a2f052c0420021d021502100f0f]⟩,⟨2,0x525434f33e154c156,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x1985f1d1ddbd15e4fa,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x491cf1230986048f1c,0x1002110101100,[.raw 2 0x1fd775f 10 0x1340133013206013002]⟩,⟨2,0xcebdc81e9e234cf738,0x201001010011,[.raw 2 0x3f7ddf5 8 0x139020133020a04]⟩,⟨2,0xdfada90debf385e21a,0x102001010011,[.raw 2 0x37fddf5 12 0x13902013401330132020a08]⟩,⟨2,0x2c226228a6a7603aec,0x101001010021,[.raw 2 0x377ddfd 10 0x13902012f0224020a06]⟩,⟨2,0x974841117863330bc8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x9219aa8eb1c34e0bc4,0x110201001011,[.raw 2 0x35fdf75 19 0x13602053505320a2c052b021d061802100f0f]⟩,⟨2,0x3321d50cf201c01a7c,0x110101201110,[.raw 2 0x35ddf57 19 0xa360a2f052c0420021d021502100f0f013502]⟩,⟨2,0x2876bb5a2d01abaff0,0x110101210001,[.raw 2 0x35dddfd 21 0xf36143505320a2c052b0620021d02100f11012f02]⟩,⟨2,0x9ba55e13a2812d8398,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18334.length) := [(0x1f74109aaddc176222,3,40),(0x24667bbb5fbd7c2d89c,10,31),(0x1fc542915c469f3958,13,14),(0x1acf0a7e7671382be20,13,45),(0x11095edc8c576398af2,13,51),(0x14e8420a9b541e268c0,13,54),(0xa8b11aae1cb32a8288,14,15),(0x433fde88b03c4fb738,14,16),(0x316546427c95f492c0,15,22),(0x113acb40353fa59210a,15,50),(0x38d81f86563d23cf806,15,54),(0xb02257738c0a637cfa,16,51),(0x19842ed98d51f34928c,17,36),(0x3a9d540eb7d9fc03b6,17,55),(0x388ed90a1c798aef266,17,57),(0xbb844150e8007baea0,18,24),(0xa4bcc8c3b15bae5416,18,55),(0x27d38bea18fa7ef2d70,18,57),(0x16f71d55f0b8dd88baa,20,51),(0x29d378b9c642557b18,22,26),(0x3896f358373255bb9ac,22,36),(0x1fd9bf757e7c8aa6672,22,51),(0x50081a784829e64d8d0,22,53),(0x1ce78fbc7adc572bcec,23,54),(0x1dd106b3478d53ab90,24,29),(0xc390260b65f6381c6,24,42),(0x14944736f10eff0c0a,24,49),(0x11300987b0e11b3a7c6,24,50),(0x3bb162d83088852c8c4,25,34),(0x5a03ecfd061f915dd96,25,50),(0x4d4a258c0cc2215fc6,25,54),(0x10c9556b8ed6322d744,26,53),(0x631bbb48f34f1007f0,26,54),(0x14403c0a21bae8c248e,29,44),(0x2542bf6446672768f78,29,45),(0x12b4aa5e14f6d0f31f0,29,52),(0x7ff75128fbd67f7cb8,30,35),(0x2e1d0a0e46f1b12a14,31,32),(0x2901dadc6fbef390fac,31,35),(0x570b869200f4e63fdc,31,48),(0x75c590c0ad4104dc256,31,50),(0x1880a7f77fbe2dc4632,31,54),(0x34cca1893b89ca19020,32,32),(0x21135cf4ac2f773d40,32,40),(0x42f44819e809e0fa1f2,32,46),(0x232a4f5cdc561f42bee,33,51),(0x36612c23a377b20dd4,33,53),(0x1df204ec62a560f61c6,33,54),(0x105067aac6b6234fa3a,36,38),(0x4a42d54aac4340490,36,39),(0x122b359059e7e97cc04,36,40),(0x122c298b6170d575298,36,42),(0x9d7502d492858e5029,38,53),(0x4e06dc3544d6cda214,39,43),(0x56cc0308ea1884c26f,39,47),(0x286a7a8699782a5f66,39,52),(0x4015b8a6cf262533d0,40,43),(0x10794746c4ef916ecf,40,45),(0x8b663ec3ad44531bb3,40,53),(0x415d926d0f688b241e,40,57),(0x23147a8ae472c958e5,41,43),(0x5527fc16a6576307b2,41,50),(0x2ab5500d0bb80286b3,41,52),(0x10d2b15f598435299,41,53),(0x31cdc37d8b7db9e05f,41,57),(0x1b5453460b2fe1e156,42,43),(0x42a3ffe5ea6a80af85,42,47),(0x6cce54300525d791cb,42,57),(0x12d5b8dfc58fd57ed0a,45,48),(0x3349fb45a53e60702e,45,56),(0x2f185de42ec906ec284,52,52),(0x27f2dfc1f0d153f2d29,55,55),(0x2822dede7a77e349a6f,56,56)]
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
theorem conclusion : AffineWireTree.Solves t18334 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18334

namespace W113Vega13.C00.N18335
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18335
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18335.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x33082,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,35676,0x1001010201110,[.raw 2 0x1f77f57 21 0x12f020f36143505320a2c052b0620021d02100f11]⟩,⟨2,73328,0x1001010210001,[.raw 2 0x1f77dfd 19 0x135020a360a2f052c0420021d021502100f0f]⟩,⟨2,55256,0x1001010110002,[.raw 2 0x1f775ff 8 0x135020136020204]⟩,⟨2,29394,0x2010110101100,[.raw 2 0x3dd775f 6 0x13902013702]⟩,⟨2,7903,0x1002110101100,[.raw 2 0x1fd775f 10 0x1340133013206013002]⟩,⟨2,88395,0x1020110101100,[.raw 2 0x1fd775f 6 0x13902013002]⟩,⟨2,0x384e4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,72738,0x110101001112,[.raw 2 0x35ddf57 8 0x136020204013502]⟩,⟨2,96015,0x2101001010011,[.raw 2 0x377ddf5 6 0x13702013902]⟩,⟨2,1261,0x110101000112,[.raw 2 0x35ddfd7 12 0x1360132012c060135020304]⟩,⟨2,10074,0x1001210110100,[.raw 2 0x1f775df 19 0x53505320a2c052b021d061802100f0f013602]⟩,⟨2,45691,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,44615,0x110101210001,[.raw 2 0x35dddfd 21 0xf36143505320a2c052b0620021d02100f11012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18335.length) := [(2979,0,0),(4781,0,1),(4482,0,2),(5116,0,3),(4960,0,4),(4681,0,5),(5527,0,6),(6217,0,7),(5639,0,8),(5008,0,9),(5776,0,10),(5797,0,11),(5376,0,12),(2611,1,1),(5829,1,2),(5385,1,3),(5839,1,4),(5768,1,5),(5046,1,6),(4586,1,7),(5416,1,8),(5405,1,9),(5059,1,10),(4796,1,11),(5027,1,12),(0x158b4c,1,51),(0x1e4de2,1,52),(2719,2,2),(5704,2,3),(5452,2,4),(6069,2,5),(5193,2,6),(4441,2,7),(5203,2,8),(5358,2,9),(5110,2,10),(4341,2,11),(5474,2,12),(2636,3,3),(5456,3,4),(5395,3,5),(5185,3,6),(5036,3,7),(5202,3,8),(5457,3,9),(5116,3,10),(5269,3,11),(5198,3,12),(0x22296,3,32),(0x62589,3,43),(0x12e4ec,3,51),(0x8c4a9,3,54),(0xbf212,3,57),(2646,4,4),(5625,4,5),(5375,4,6),(4838,4,7),(4862,4,8),(5517,4,9),(4896,4,10),(5161,4,11),(5634,4,12),(0x1728c8,4,50),(2956,5,5),(5004,5,6),(4495,5,7),(4893,5,8),(5588,5,9),(4883,5,10),(4728,5,11),(5235,5,12),(2724,6,6),(5456,6,7),(5458,6,8),(5281,6,9),(5251,6,10),(5758,6,11),(5263,6,12),(3230,7,7),(5857,7,8),(4841,7,9),(6047,7,10),(5860,7,11),(5095,7,12),(0x5fc47,7,14),(0x3babc5,7,50),(2516,8,8),(5318,8,9),(5403,8,10),(5844,8,11),(5481,8,12),(2667,9,9),(5132,9,10),(5003,9,11),(5330,9,12),(2906,10,10),(5537,10,11),(5146,10,12),(2959,11,11),(5463,11,12),(0x1a4fc,11,44),(0xdcab6,11,52),(2521,12,12),(0x11542d,14,36),(99448,15,51),(30132,15,52),(34142,16,52),(0x2ed58,22,53),(0x10d962,24,35),(0x1fa1e,24,44),(0x7a499,24,54),(0x2c45c,26,51),(0x383f4,27,55),(0x269eb,29,44),(29134,31,55),(0x5cca4,32,36),(0x670f9,32,45),(30457,32,51),(0x18a5d,34,43),(0x16872d,34,45),(0xcbb3c,34,51),(0x8634f,34,52),(87709,34,53),(0x13e1eb,35,45),(0x1619ae,35,47),(0x16a7a2,35,51),(0xc709a,35,52),(0xdc7ae,35,53),(5283,36,38),(0x4b3e35,36,50),(0x1ba1a9,36,51),(0xfbbf1,36,52),(20629,38,46),(12287,38,54),(17006,39,53),(29840,40,53),(0xca275,43,47),(0xa548b,43,53),(0xeea68,43,56),(0x18e76,44,48),(0x1ec7d,44,52),(14859,44,55),(0x27a82,44,56),(0x1076b8,45,48),(0x103301,45,54),(0x3cd33,45,55),(6044,46,55),(0x16ed91,47,50),(0xc0aff,47,51),(12126,47,53),(0x1db03,49,51),(0x19594,49,53),(52037,50,53),(0x39633,50,55),(0x96050,51,52),(0x41c24,51,55),(0xb2d59,52,52),(37745,52,54),(0x30be0,52,55),(0x653d4,53,53),(0x9f4b6,53,55),(0x256de,54,55),(0xdedd0,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(75768,![3,-1,1,4,2,0,0,-1,-3,-3,1,0,1]),(502,![13,-13,40,-17,14,-12,-14,2,-6,11,-8,21,-24]),(768,![31,-20,-28,-9,-16,-30,9,40,14,-12,20,27,-1]),(1285,![3,34,11,-2,-29,-6,4,16,-40,12,-7,17,21]),(153,![1,5,17,-3,-22,10,-28,24,-5,-10,38,-40,-19])]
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
theorem conclusion : AffineWireTree.Solves t18335 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18335

namespace W113Vega13.C00.N18337
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18337
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18337.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x35cb9529eabafc40,0x11012000011,[.raw 2 0x3d77ff5 10 0x13802012c020c020306]⟩,⟨2,0x2628320b86cd8f48,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x732e06ceba7a240,0x11021000011,[.raw 2 0x3d7dff5 8 0x138020133020404]⟩,⟨2,0x247cb2fd7c31abdc,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xfe8b17b7d135ab0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x8effcb874f246bc,0x1001210101100,[.raw 2 0x1f7775f 12 0x13401330132060130022404]⟩,⟨2,0x23c511408e4e820,0x1001010210001,[.raw 2 0x1f77dfd 19 0x135020a360a2f052c0420021d021502100f0f]⟩,⟨2,0x242e571b0ad59e74,0x1001010110002,[.raw 2 0x1f775ff 8 0x135020136020204]⟩,⟨2,0x2564953b2371d280,0x20110101100,[.raw 2 0x3fd775f 8 0x137020130020c04]⟩,⟨2,0x27d9096466fca3e4,0x1002110101100,[.raw 2 0x1fd775f 10 0x1340133013206013002]⟩,⟨2,0x1bb4ae851c79711c,0x110101210001,[.raw 2 0x35dddfd 21 0xf36143505320a2c052b0620021d02100f11012f02]⟩,⟨2,0x96fefe9275e35ec,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04013402]⟩,⟨2,0x2c688dd300cbf464,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3ce43c36a467f9c,0x2101111000,[.raw 2 0x3fdd57f 8 0x134020132020b04]⟩,⟨2,0x10f201c3dbbe388c,0x110101000112,[.raw 2 0x35ddfd7 12 0x1360132012c060135020304]⟩,⟨2,0xd1035bbd5742000,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x62ee20d1b8c8104,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013202]⟩,⟨2,0x503f42ee386ffdc,0x1100120111100,[.raw 2 0x17df55f 8 0x133020404013802]⟩,⟨2,0x152008a2cc71bc7c,0x110101201110,[.raw 2 0x35ddf57 19 0xa360a2f052c0420021d021502100f0f013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18337.length) := [(0x6b1ae549469af88,3,22),(0x109eec86f883bd3d2,3,53),(0x161bdfb61556ae78,12,25),(0x49945e718cb703b0,12,33),(0x11ae7f73ef41405b8,12,49),(0x9dbdda99988cb690,12,52),(0x9ce03f13988afe8,13,14),(0x60675f60a77f5538,13,48),(0xb391c7c0a27adf80,13,50),(0x5651757256ac3664,13,53),(0x8820dc320b40375c,13,54),(0xb7642360ceb5ea0,14,36),(0xb43b73458e4c39ac,15,45),(0x5cf4fd6117cf4dc,15,46),(0x4e4e910cdf091aa4,15,54),(0x4279a868cd017d14,16,56),(0x404176ff259044e0,17,36),(0x4c13397f8a116dc,17,44),(0x1c8ea6a90213f3b0,18,36),(0x1e9dd61ba36fea54,20,51),(0x94bef1ec48d77b50,22,51),(0x124eb777f4058668,23,35),(0xa6c51f837f85eb0,23,54),(0xb7f42b80b5b96c80,24,34),(0x1ba7ecea77dbe298,25,35),(0xcb1c9269c0449f68,26,35),(0xfc8e4b442fada1c,26,51),(0x84636f17b50ba62,26,53),(0xb0e61192c2ceeac,27,51),(0x59c4be78038be80,29,29),(0x183dae1b43efa8c8,29,36),(0x100fc801383305934,29,44),(0x2aa59f9d8cf0087c,30,54),(0x18d07ce90d6688,31,50),(0x1e529e802cbe5968,31,54),(0xda30e47871129218,32,35),(0x21db1077e21f68020,32,36),(0x5ac4d2cabe6cf54,32,44),(0x171ff4e056f8f8c0,33,33),(0x4ed753f1d08d82a4,33,50),(0x1d5c496f17755528,33,51),(0x2f2e13e80239e774,33,54),(0xb75ffdc80e551504,34,56),(0x1949b7be1177b735c,35,45),(0x4c17ed63f45faec,35,53),(0xff661118d112a8d4,35,55),(0x39dbbeefe429cf4,36,39),(0x49d533dd052b7dd9c,36,50),(0x308adcd898cdae2,38,44),(0x91e45349183b4e0,38,51),(0x96252f246c0000,38,53),(0x731c64cf17706de,38,54),(0x85064a27e5fa07c,39,44),(0x9bdfa6b00c72efa,39,47),(0x846184523bed2fb,40,53),(0x76b762453721b1e,40,54),(0x36e54d15f05f3cf4,43,54),(0x8c95b769e0a1c0c4,45,48),(0x165dbe0e799b14b40,45,50),(0x9815cd827a7b94e,46,47),(0x380107e5f697826e,46,51),(0xaec73fd9381f2ad0,47,47),(0x829b284fab6a9f3c,47,50),(0xc4d6b11a7ba1e54a,47,53),(0xb74019795977e456,48,51),(0x6ce0f24a703afac,49,49),(0xc7107e471d3362a0,50,51),(0x18c48aa6561ae65e,51,56),(0xd1fe84fb01159909,53,53),(0x560bf41d403f8320,53,55),(0x59a58dc0e7ebeee0,53,56),(0xb0903065afdf85e6,55,55),(0x2227b37e9c0a6064a,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t18337 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18337

namespace W113Vega13.C00.N18338
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18338
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18338.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x9f6f9edaa806a806,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x6b27df2dea2959ea,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,0xfd41c37c93327f06,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x2a01f89239175f1e,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201380137013006]⟩,⟨2,0x67ac912da78e6abc,0x120100111100,[.raw 2 0x37df55f 10 0x1380137013006012b02]⟩,⟨2,0xfa1ff76ef4e05cc6,0x1001010110002,[.raw 2 0x1f775ff 8 0x135020136020204]⟩,⟨2,0x524c4dc665207fd6,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x3c7fb46670590872,0x20110101100,[.raw 2 0x3fd775f 10 0x1370201380130012b06]⟩,⟨2,0x9613c4a9ff3d7e7c,0x1002110101100,[.raw 2 0x1fd775f 10 0x1340133013206013002]⟩,⟨2,0x1dc58971643d1436,0x1020110101100,[.raw 2 0x1fd775f 10 0x1380137012b06013002]⟩,⟨2,0xc0c2b214e6b874ea,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380134012d06]⟩,⟨2,0x44d6bd9f9fefd1c2,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x3d4b7be8770d19ca,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1380134013206012d02]⟩,⟨2,0x435a4481140b4550,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201380134013206]⟩,⟨2,0x1186181987108928,0x1001011200011,[.raw 2 0x1f75ff5 18 0x1360135012f012c012b0a01380137013006]⟩,⟨2,0x556d400bd4463ec8,0x110101210001,[.raw 2 0x35dddfd 21 0xf36143505320a2c052b0620021d02100f11012f02]⟩,⟨2,0x1184f80ec3755f1e,0x2101111000,[.raw 2 0x3fdd57f 8 0x134020132020b04]⟩,⟨2,0x2e9a3aa4853f9b96,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x2aff9e0306e21b0,0x121001010011,[.raw 2 0x377ddf5 10 0x1300201380137012b06]⟩,⟨2,0x15281a93a849f4a,0x110101000112,[.raw 2 0x35ddfd7 12 0x1360132012c060135020304]⟩,⟨2,0x7c3e945e7166b59c,0x110101201110,[.raw 2 0x35ddf57 19 0xa360a2f052c0420021d021502100f0f013502]⟩,⟨2,0x5b17dee72d204f7e,0x1101001210011,[.raw 2 0x177ddf5 18 0x138013601350130012f012c012b0e013702]⟩,⟨2,0x2c82e80b5af886cc,0x110101001112,[.raw 2 0x35ddf57 8 0x136020204013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18338.length) := [(0x9f02f9fed6da7e30,3,22),(0x379bc4f8894ea452,3,40),(0x20986d5abbca8b9a,3,42),(0x18dbf5b56e5358c4e,3,53),(0x746c4e7f8b72cb38,13,29),(0x5c25dac5135184f4,13,46),(0x195b11fdd6e2886de,13,48),(0x2807caedff0adb4c4,13,50),(0x2f55176a39f25654a,13,54),(0x1086901c4c79979c4,13,56),(0x34ecb1665545515d0,14,36),(0x216366280b39e40d2,14,45),(0x15c85f38cf5f3076,15,56),(0x75865b3c4b6b49bc,17,36),(0xbda11f6a4d6aa730,17,47),(0x27c22314730c1e82,17,51),(0x1f810554d44896e8,19,52),(0x634615e7eaecfe8c,21,47),(0xbd8f17587ab1ef2c,21,55),(0xc772c97f569350a6,22,45),(0xbda11f6a4d6aa730,22,47),(0x62137cfe7609ac920,24,34),(0x16a952cb2cb365b72,24,54),(0xd1130e2b0e126282,24,56),(0x4fd0c26f543183ae0,25,35),(0x2a76173eaa4e9dbc2,25,50),(0x19c8421083933fb38,25,52),(0x1b00a464893ab8a,25,55),(0x45c31ba50912db26,26,51),(0x1299ac4bb53f0a382,26,53),(0x2cb396633b4b1952c,26,56),(0xc68c2bcfd5d9fd18,28,36),(0x2fdc21332be0b4d4,28,45),(0x29992985119a58a0,29,29),(0x12a1f70c128a8954,29,36),(0x5f5c1adbf68714c50,29,44),(0x634615e7eaecfe8c,30,56),(0x214bc0066719b014,31,46),(0xe89e47a5c90627bc,31,50),(0x16b3d90bed16a160,31,54),(0x4f589cab0f565744,31,56),(0x14267611e79e7b438,32,35),(0x16d765550f614e778,32,36),(0x83a57058c53ee10a,32,44),(0x1b91bd9ee438b51a,32,51),(0x1183a84536975a668,32,55),(0x1465eb08056bc80d6,33,51),(0x43fc6ff87407f9f96,33,54),(0xf2bf1a3b82258da4,33,56),(0x6fcd9f37048279d3e,36,50),(0x327586d3d6adb226,38,54),(0x199e8fe4eae32661,38,56),(0x205c9ce949e81741,39,47),(0x3e1f4a2f38b35ace,40,53),(0x59bb942082dc134,41,52),(0x106f87858b2b9558,42,47),(0x119b180656591d73,42,52),(0x2c8d1da5c500fa86f,43,43),(0x1b9986c56f78f26aa,44,56),(0xa3f888658ea298c4,45,45),(0x1cc2c3580f431b60,45,54),(0xabf3441d803e7615,45,55),(0x246de5eb79a00ca80,46,51),(0x102ca4dcba5c3cb6b,47,47),(0x147503d8881323117,48,51),(0x1dfedb9ea4a8d12c0,49,52),(0x4f8f2ffc10b9a224a,51,56),(0x5be67b13031d7e649,55,55)]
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
theorem conclusion : AffineWireTree.Solves t18338 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18338

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve18338 : AffineWireTree.Solves t18338 goal := N18338.conclusion
theorem solve18337 : AffineWireTree.Solves t18337 goal := N18337.conclusion
theorem solve18336 : AffineWireTree.Solves t18336 goal := AffineWireTree.combine t18336 l18336 goal solve18337 solve18338
theorem solve18335 : AffineWireTree.Solves t18335 goal := N18335.conclusion
theorem solve18334 : AffineWireTree.Solves t18334 goal := N18334.conclusion
theorem solve18333 : AffineWireTree.Solves t18333 goal := AffineWireTree.combine t18333 l18333 goal solve18334 solve18335
theorem solve18332 : AffineWireTree.Solves t18332 goal := N18332.conclusion
theorem solve18331 : AffineWireTree.Solves t18331 goal := AffineWireTree.combine t18331 l18331 goal solve18332 solve18333
theorem solve18330 : AffineWireTree.Solves t18330 goal := AffineWireTree.combine t18330 l18330 goal solve18331 solve18336
theorem solve18329 : AffineWireTree.Solves t18329 goal := N18329.conclusion
theorem solve18328 : AffineWireTree.Solves t18328 goal := N18328.conclusion
theorem solve18327 : AffineWireTree.Solves t18327 goal := N18327.conclusion
theorem solve18326 : AffineWireTree.Solves t18326 goal := AffineWireTree.combine t18326 l18326 goal solve18327 solve18328
theorem solve18325 : AffineWireTree.Solves t18325 goal := N18325.conclusion
theorem solve18324 : AffineWireTree.Solves t18324 goal := N18324.conclusion
theorem solve18323 : AffineWireTree.Solves t18323 goal := AffineWireTree.combine t18323 l18323 goal solve18324 solve18325
theorem solve18322 : AffineWireTree.Solves t18322 goal := AffineWireTree.combine t18322 l18322 goal solve18323 solve18326
theorem solve18321 : AffineWireTree.Solves t18321 goal := AffineWireTree.combine t18321 l18321 goal solve18322 solve18329
theorem solve18320 : AffineWireTree.Solves t18320 goal := AffineWireTree.combine t18320 l18320 goal solve18321 solve18330
theorem solve18319 : AffineWireTree.Solves t18319 goal := N18319.conclusion
theorem solve18318 : AffineWireTree.Solves t18318 goal := N18318.conclusion
theorem solve18317 : AffineWireTree.Solves t18317 goal := AffineWireTree.combine t18317 l18317 goal solve18318 solve18319
theorem solve18316 : AffineWireTree.Solves t18316 goal := N18316.conclusion
theorem solve18315 : AffineWireTree.Solves t18315 goal := AffineWireTree.combine t18315 l18315 goal solve18316 solve18317
theorem solve18314 : AffineWireTree.Solves t18314 goal := N18314.conclusion
theorem solve18313 : AffineWireTree.Solves t18313 goal := N18313.conclusion
theorem solve18312 : AffineWireTree.Solves t18312 goal := N18312.conclusion
theorem solve18311 : AffineWireTree.Solves t18311 goal := AffineWireTree.combine t18311 l18311 goal solve18312 solve18313
theorem solve18310 : AffineWireTree.Solves t18310 goal := AffineWireTree.combine t18310 l18310 goal solve18311 solve18314
theorem solve18309 : AffineWireTree.Solves t18309 goal := N18309.conclusion
theorem solve18308 : AffineWireTree.Solves t18308 goal := N18308.conclusion
theorem solve18307 : AffineWireTree.Solves t18307 goal := N18307.conclusion
theorem solve18306 : AffineWireTree.Solves t18306 goal := AffineWireTree.combine t18306 l18306 goal solve18307 solve18308
theorem solve18305 : AffineWireTree.Solves t18305 goal := AffineWireTree.combine t18305 l18305 goal solve18306 solve18309
theorem solve18304 : AffineWireTree.Solves t18304 goal := AffineWireTree.combine t18304 l18304 goal solve18305 solve18310
theorem solve18303 : AffineWireTree.Solves t18303 goal := AffineWireTree.combine t18303 l18303 goal solve18304 solve18315
theorem solve18302 : AffineWireTree.Solves t18302 goal := AffineWireTree.combine t18302 l18302 goal solve18303 solve18320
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H4 := by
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
    have v15748 : Valid t15748 x := by
      refine push_valid 38 t12104 ⟨negLinear l12104, true⟩ x v12104 ?_
      change 0 < evalLinear (negLinear l12104) x
      rw [evalLinear_neg, e12104]
      exact neg_pos.mpr (hneg 7512 (by decide))
    have e15748 : evalLinear l15748 x = signedMass w 3409 := eval_mask w 3409 l15748 (by decide +kernel)
    have v17512 : Valid t17512 x := by
      refine push_valid 38 t15748 ⟨negLinear l15748, true⟩ x v15748 ?_
      change 0 < evalLinear (negLinear l15748) x
      rw [evalLinear_neg, e15748]
      exact neg_pos.mpr (hneg 3409 (by decide))
    have e17512 : evalLinear l17512 x = signedMass w 3667 := eval_mask w 3667 l17512 (by decide +kernel)
    have v17513 : Valid t17513 x := by
      refine push_valid 38 t17512 ⟨l17512, false⟩ x v17512 ?_
      change 0 ≤ evalLinear l17512 x
      rw [e17512]
      exact hpos 3667 (by decide)
    have e17513 : evalLinear l17513 x = signedMass w 3207 := eval_mask w 3207 l17513 (by decide +kernel)
    have v17625 : Valid t17625 x := by
      refine push_valid 38 t17513 ⟨negLinear l17513, true⟩ x v17513 ?_
      change 0 < evalLinear (negLinear l17513) x
      rw [evalLinear_neg, e17513]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e17625 : evalLinear l17625 x = signedMass w 5767 := eval_mask w 5767 l17625 (by decide +kernel)
    have v17626 : Valid t17626 x := by
      refine push_valid 38 t17625 ⟨l17625, false⟩ x v17625 ?_
      change 0 ≤ evalLinear l17625 x
      rw [e17625]
      exact hpos 5767 (by decide)
    have e17626 : evalLinear l17626 x = signedMass w 1619 := eval_mask w 1619 l17626 (by decide +kernel)
    have v18176 : Valid t18176 x := by
      refine push_valid 38 t17626 ⟨negLinear l17626, true⟩ x v17626 ?_
      change 0 < evalLinear (negLinear l17626) x
      rw [evalLinear_neg, e17626]
      exact neg_pos.mpr (hneg 1619 (by decide))
    have e18176 : evalLinear l18176 x = signedMass w 7303 := eval_mask w 7303 l18176 (by decide +kernel)
    have v18302 : Valid t18302 x := by
      refine push_valid 38 t18176 ⟨negLinear l18176, true⟩ x v18176 ?_
      change 0 < evalLinear (negLinear l18176) x
      rw [evalLinear_neg, e18176]
      exact neg_pos.mpr (hneg 7303 (by decide))
    exact solve18302 x (fun j => hw.nonneg _) (weights_mass w hw) v18302
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H4 := W113Vega13.PhysicalCase.solution
