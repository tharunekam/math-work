import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
def t3799 := AffineClosure.positive t3798 l3798
def l3799 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t3800 := AffineClosure.positive t3799 l3799
def l3800 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,1,-1,-1,-1]
def t3914 := AffineClosure.negative t3800 l3800
def l3914 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3915 := AffineClosure.positive t3914 l3914
def t3916 := AffineClosure.negative t3914 l3914
def l3916 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3917 := AffineClosure.positive t3916 l3916
def t3918 := AffineClosure.negative t3916 l3916
def l3918 : Linear 13 := ![-1,1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t3919 := AffineClosure.positive t3918 l3918
def l3919 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t3920 := AffineClosure.positive t3919 l3919
def l3920 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t3921 := AffineClosure.positive t3920 l3920
def l3921 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3922 := AffineClosure.positive t3921 l3921
def t3923 := AffineClosure.negative t3921 l3921
def t3924 := AffineClosure.negative t3920 l3920
def l3924 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t3925 := AffineClosure.positive t3924 l3924
def l3925 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3926 := AffineClosure.positive t3925 l3925
def t3927 := AffineClosure.negative t3925 l3925
def t3928 := AffineClosure.negative t3924 l3924
def l3928 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3929 := AffineClosure.positive t3928 l3928
def l3929 : Linear 13 := ![1,-1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t3930 := AffineClosure.positive t3929 l3929
def l3930 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1,-1]
def t3931 := AffineClosure.positive t3930 l3930
def t3932 := AffineClosure.negative t3930 l3930
def t3933 := AffineClosure.negative t3929 l3929
def t3934 := AffineClosure.negative t3928 l3928
def t3935 := AffineClosure.negative t3919 l3919
def l3935 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t3936 := AffineClosure.positive t3935 l3935
def l3936 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3937 := AffineClosure.positive t3936 l3936
def l3937 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t3938 := AffineClosure.positive t3937 l3937
def t3939 := AffineClosure.negative t3937 l3937
def l3939 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t3940 := AffineClosure.positive t3939 l3939
def t3941 := AffineClosure.negative t3939 l3939
def t3942 := AffineClosure.negative t3936 l3936
def l3942 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3943 := AffineClosure.positive t3942 l3942
def l3943 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3944 := AffineClosure.positive t3943 l3943
def t3945 := AffineClosure.negative t3943 l3943
def t3946 := AffineClosure.negative t3942 l3942
def t3947 := AffineClosure.negative t3935 l3935
def l3947 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3948 := AffineClosure.positive t3947 l3947
def l3948 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3949 := AffineClosure.positive t3948 l3948
def l3949 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t3950 := AffineClosure.positive t3949 l3949
def l3950 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t3951 := AffineClosure.positive t3950 l3950
def l3951 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t3952 := AffineClosure.positive t3951 l3951
def l3952 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3953 := AffineClosure.positive t3952 l3952
def t3954 := AffineClosure.negative t3952 l3952
def t3955 := AffineClosure.negative t3951 l3951
def t3956 := AffineClosure.negative t3950 l3950
def l3956 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3957 := AffineClosure.positive t3956 l3956
def t3958 := AffineClosure.negative t3956 l3956
def l3958 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t3959 := AffineClosure.positive t3958 l3958
def t3960 := AffineClosure.negative t3958 l3958
def t3961 := AffineClosure.negative t3949 l3949
def t3962 := AffineClosure.negative t3948 l3948
def l3962 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t3963 := AffineClosure.positive t3962 l3962
def l3963 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t3964 := AffineClosure.positive t3963 l3963
def t3965 := AffineClosure.negative t3963 l3963
def l3965 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3966 := AffineClosure.positive t3965 l3965
def t3967 := AffineClosure.negative t3965 l3965
def t3968 := AffineClosure.negative t3962 l3962
def l3968 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3969 := AffineClosure.positive t3968 l3968
def t3970 := AffineClosure.negative t3968 l3968
def t3971 := AffineClosure.negative t3947 l3947
def l3971 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t3972 := AffineClosure.positive t3971 l3971
def l3972 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3973 := AffineClosure.positive t3972 l3972
def l3973 : Linear 13 := ![1,-1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t3974 := AffineClosure.positive t3973 l3973
def l3974 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t3975 := AffineClosure.positive t3974 l3974
def t3976 := AffineClosure.negative t3974 l3974
def t3977 := AffineClosure.negative t3973 l3973
def l3977 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3978 := AffineClosure.positive t3977 l3977
def t3979 := AffineClosure.negative t3977 l3977
def t3980 := AffineClosure.negative t3972 l3972
def t3981 := AffineClosure.negative t3971 l3971
def l3981 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3982 := AffineClosure.positive t3981 l3981
def l3982 : Linear 13 := ![-1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3983 := AffineClosure.positive t3982 l3982
def l3983 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t3984 := AffineClosure.positive t3983 l3983
def t3985 := AffineClosure.negative t3983 l3983
def t3986 := AffineClosure.negative t3982 l3982
def t3987 := AffineClosure.negative t3981 l3981
def t3988 := AffineClosure.negative t3918 l3918
def l3988 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3989 := AffineClosure.positive t3988 l3988
def l3989 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3990 := AffineClosure.positive t3989 l3989
def l3990 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3991 := AffineClosure.positive t3990 l3990
def t3992 := AffineClosure.negative t3990 l3990
def l3992 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t3993 := AffineClosure.positive t3992 l3992
def t3994 := AffineClosure.negative t3992 l3992
def t3995 := AffineClosure.negative t3989 l3989
def l3995 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3996 := AffineClosure.positive t3995 l3995
def t3997 := AffineClosure.negative t3995 l3995
def l3997 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t3998 := AffineClosure.positive t3997 l3997
def t3999 := AffineClosure.negative t3997 l3997
def t4000 := AffineClosure.negative t3988 l3988
end W113Vega13.C08

namespace W113Vega13.C08.N3915
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3915
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3915.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x28afb,0x1121001010001,[.raw 2 0x177ddfd 25 0x5f3632352d2e022b1420021d02160211260e020d6415012702]⟩,⟨2,0x43ed5,0x1002100111100,[.raw 2 0x1fdf55f 8 0x136020204013002]⟩,⟨2,10871,0x1001200111000,[.raw 2 0x1f7f57f 25 0x1360219340b2b012903c2240a1f641e6e1b0a10640e048d13]⟩,⟨2,23244,0x1001100112000,[.raw 2 0x1f5f5ff 8 0x136020133020204]⟩,⟨2,0x2344b,0x2001100111000,[.raw 2 0x3f5f57f 10 0x1360201350202020106]⟩,⟨2,0x192fa,0x1101001210001,[.raw 2 0x177ddfd 30 0x1fa3601fa3501fa2d0b2b0126089a236e130a1264116e0e06a015012702]⟩,⟨2,54775,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x20b26,0x110011002011,[.raw 2 0x35f5ff5 8 0x133020136020204]⟩,⟨2,43187,0x2110011000111,[.raw 2 0x35f5fd5 10 0x1350202020106013602]⟩,⟨2,41495,0x10210101110,[.raw 2 0x3df7757 25 0x1270237360535192f372d012b3224022102180213200e5515]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3915.length) := [(985,0,0),(2168,0,1),(2259,0,2),(2556,0,3),(2356,0,4),(2299,0,5),(2406,0,6),(2310,0,7),(2293,0,8),(2359,0,9),(2580,0,10),(2287,0,11),(2544,0,12),(1169,1,1),(2420,1,2),(0x2a43f,1,3),(2287,1,4),(2109,1,5),(2497,1,6),(2337,1,7),(2166,1,8),(2546,1,9),(2523,1,10),(2350,1,11),(2569,1,12),(0x804b5,1,24),(0x31a6b,1,26),(0x174741,1,39),(99072,1,44),(87049,1,45),(0x458c4a,1,46),(0x2b9dd0,1,51),(0x2eab4,1,52),(1071,2,2),(2128,2,3),(2234,2,4),(2298,2,5),(2921,2,6),(2344,2,7),(2284,2,8),(2676,2,9),(2237,2,10),(2298,2,11),(2445,2,12),(0x24fe5b,2,52),(984,3,3),(2303,3,4),(2475,3,5),(2630,3,6),(2399,3,7),(2478,3,8),(2415,3,9),(2021,3,10),(2174,3,11),(2146,3,12),(0x4111d,3,52),(1143,4,4),(2746,4,5),(2029,4,6),(2340,4,7),(2691,4,8),(1960,4,9),(2144,4,10),(2317,4,11),(2025,4,12),(815,5,5),(2728,5,6),(2359,5,7),(1627,5,8),(2702,5,9),(2717,5,10),(2147,5,11),(2968,5,12),(611,6,6),(2350,6,7),(2732,6,8),(1797,6,9),(2306,6,10),(2581,6,11),(1967,6,12),(1084,7,7),(2355,7,8),(2326,7,9),(2296,7,10),(2735,7,11),(2196,7,12),(38906,7,43),(812,8,8),(2712,8,9),(2735,8,10),(2157,8,11),(2984,8,12),(1024,9,9),(2221,9,10),(2594,9,11),(2000,9,12),(908,10,10),(2499,10,11),(1999,10,12),(0x633ae,10,54),(772,11,11),(2534,11,12),(763,12,12),(0xc8141,13,35),(13561,13,43),(99017,14,25),(0x15a84c,14,35),(1928,14,43),(28042,14,47),(0x3d13b,14,53),(0x24e30,15,54),(22580,16,43),(0x1fba9,16,51),(0x33a17,17,35),(66350,17,53),(30870,18,43),(4163,20,43),(46365,23,35),(0x1d365,24,29),(79943,24,33),(7837,24,43),(0x3ba96,24,53),(0x2e8c9,24,54),(0x21396,25,46),(0x2d368,25,51),(0x7030c,25,54),(0x1bc7e,26,35),(14214,26,43),(0x3ac44,26,53),(0x3a915,26,54),(666,27,43),(0x64b41,28,35),(19465,29,51),(0xf6e15,30,35),(0x29475,31,32),(0x18db8,31,52),(0xc3167,32,36),(0x18b13,32,45),(0x2513d,32,51),(0x4868c,32,54),(0x1bc7e,33,35),(3664,33,47),(0x40564,33,52),(0x125ea0,34,52),(29942,35,38),(0x10851a,35,46),(0x9c149,35,51),(0x202cea,35,52),(0x750ce,36,39),(0x28d5e0,36,51),(41266,38,54),(20333,39,39),(1089,40,43),(52337,43,48),(1900,43,50),(0x23514c,45,46),(0x3abbb,45,47),(0x1d313e,45,52),(96628,45,53),(0xed4eb,46,46),(0x2250c8,46,53),(0x13654c,50,52),(0xd1a2a,51,53),(2134,51,54),(0x127ce9,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(92629,![1,0,1,1,0,0,-2,-2,0,-1,-1,4,2]),(199,![9,4,12,9,-2,-1,-20,-16,-1,-8,-14,40,18]),(682,![8,10,-5,-16,-16,36,-12,3,36,-18,-26,4,-40]),(1211,![6,1,17,13,5,-23,-4,-17,-23,13,12,11,40]),(1303,![1,0,21,17,-3,6,-40,-2,6,-19,11,5,-11]),(455,![7,5,9,-9,-9,-3,-12,30,-3,-2,-5,-40,21])]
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
theorem conclusion : AffineWireTree.Solves t3915 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3915

namespace W113Vega13.C08.N3917
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3917
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3917.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,42687,0x1101001010021,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,0x74f26,0x2101001010011,[.raw 2 0x377ddf5 6 0x13702013102]⟩,⟨2,98042,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x23f12,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,91789,0x101201010001,[.raw 2 0x377ddfd 23 0x12d0219351934012b19270221021916140c1028015013]⟩,⟨2,0x225ee,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,469,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3917.length) := [(8740,0,0),(17773,0,1),(17385,0,2),(17098,0,3),(16613,0,4),(17309,0,5),(16945,0,6),(16717,0,7),(17178,0,8),(17018,0,9),(16396,0,10),(16679,0,11),(16438,0,12),(9358,1,1),(17948,1,2),(17251,1,3),(15914,1,4),(17282,1,5),(17028,1,6),(16790,1,7),(17619,1,8),(17911,1,9),(16147,1,10),(16210,1,11),(16243,1,12),(0x8f2ec,1,22),(0x1fbd5a,1,35),(0x65c29b,1,45),(0x2b925a,1,51),(0x247a77,1,53),(8722,2,2),(16976,2,3),(16132,2,4),(17404,2,5),(17003,2,6),(16886,2,7),(17491,2,8),(17382,2,9),(16177,2,10),(16871,2,11),(16343,2,12),(0x26892,2,21),(0x4c480,2,25),(0xd3d1f,2,39),(0x81877,2,46),(0x3c987a,2,52),(8713,3,3),(17473,3,4),(17067,3,5),(16192,3,6),(16317,3,7),(16843,3,8),(16359,3,9),(17013,3,10),(16619,3,11),(17432,3,12),(0x5c975,3,25),(0x2481a,3,43),(0x1b5dc3,3,52),(0x21ab8f,3,55),(9172,4,4),(16416,4,5),(16228,4,6),(16399,4,7),(16485,4,8),(16165,4,9),(17748,4,10),(16715,4,11),(17802,4,12),(8665,5,5),(16992,5,6),(16930,5,7),(17213,5,8),(17141,5,9),(16085,5,10),(17302,5,11),(16365,5,12),(9085,6,6),(17576,6,7),(16958,6,8),(17737,6,9),(16918,6,10),(16491,6,11),(16287,6,12),(24032,6,55),(8660,7,7),(17040,7,8),(16992,7,9),(16895,7,10),(17356,7,11),(16545,7,12),(8414,8,8),(17347,8,9),(16733,8,10),(16531,8,11),(16853,8,12),(8522,9,9),(16892,9,10),(16615,9,11),(16415,9,12),(0x3edd3,9,43),(0x14cbba,9,52),(9072,10,10),(16258,10,11),(17676,10,12),(9166,11,11),(16901,11,12),(0xd6168,11,52),(8879,12,12),(9390,14,46),(0x6d3f1,14,55),(82470,16,51),(25948,17,43),(0x5f198,17,52),(39836,21,24),(98768,21,46),(1329,22,25),(9024,22,29),(36405,22,39),(984,22,43),(18052,22,46),(61041,24,29),(0x13692d,24,35),(32069,24,43),(0xf5e4f,24,45),(78272,24,46),(0x747d6,24,51),(0x5bab3,24,52),(0x34abf,24,53),(0x8f994,25,45),(0x163ca5,29,35),(0x85742,30,35),(17037,32,32),(27484,32,43),(0x22e15,32,45),(0xb9fdc,32,51),(0x1f5aa,32,53),(0x2f951,34,43),(0x10af39,34,51),(0x472a52,34,52),(0xbe9ab,35,44),(66223,35,46),(0x1d1b1a,35,48),(0x190437,35,51),(0x2b88e,35,52),(0x4bf3d,35,54),(0x2eb182,35,55),(0x1138b1,36,51),(80115,39,54),(69615,43,45),(55757,43,49),(32238,43,50),(0x2b01c,43,53),(0x67870,44,52),(0x3f9a2,44,53),(0x41203,44,54),(0x452124,45,46),(0xdebf7,45,52),(0x2c1f54,45,54),(0x1c01de,45,55),(0xab2ae,46,52),(0x1c617,46,55),(0x1af3c4,51,54),(0x240960,51,55),(0x171ce5,52,55),(0x81bcd,53,55),(39959,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1125,![5,7,10,-2,-8,19,-21,-6,2,-24,-28,40,-6]),(185,![37,40,28,14,-20,21,16,-3,8,29,-33,-33,-30]),(762,![9,-11,14,19,1,-17,17,10,-9,40,4,-30,-5]),(5528,![1,16,19,-10,1,20,-15,6,-40,-6,8,-19,26]),(82264,![2,1,0,1,-1,0,0,-1,1,3,1,-4,1]),(2857,![2,-8,-16,11,1,-3,2,15,-4,40,3,-32,3]),(131,![2,-13,-13,28,40,-7,-34,-22,-12,-22,13,-13,28]),(1125,![9,40,17,8,-8,-1,-15,-13,14,6,1,-16,4])]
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
theorem conclusion : AffineWireTree.Solves t3917 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3917

namespace W113Vega13.C08.N3922
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3922
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3922.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x19220,0x1121001010011,[.raw 2 0x177ddf5 23 0xf3b053a0f390a350a2e04140213020e020d1913013702]⟩,⟨2,13607,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013702]⟩,⟨2,0x1ba2c,0x1101001210011,[.raw 2 0x177ddf5 21 0x53a05390a230a22021904130211020e1411013702]⟩,⟨2,58178,0x101201010001,[.raw 2 0x377ddfd 28 0x12d021439143528340f32012b23271e24021f081928141210018717]⟩,⟨2,0x37e44,0x101101010002,[.raw 2 0x375ddff 32 0x12d020f3905360f35233405332332012b19275024322306192e160610018c1b]⟩,⟨2,28147,0x110001020011,[.raw 2 0x35fdff5 26 0x13902012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,67225,0x1101001012011,[.raw 2 0x177ddf5 6 0x13a02013702]⟩,⟨2,0x41d20,0x110011000211,[.raw 2 0x35f5ff5 6 0x13602013b02]⟩,⟨2,65236,0x10110201100,[.raw 2 0x3dd7f5f 21 0x13702053a05390a230a22021904130211020e1411]⟩,⟨2,52934,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13b02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3922.length) := [(11493,0,0),(23160,0,1),(23169,0,2),(23284,0,3),(23140,0,4),(23226,0,5),(23181,0,6),(23220,0,7),(23284,0,8),(23194,0,9),(23365,0,10),(22974,0,11),(23160,0,12),(11550,1,1),(23175,1,2),(23186,1,3),(23266,1,4),(23156,1,5),(23267,1,6),(23250,1,7),(23158,1,8),(23266,1,9),(23299,1,10),(23016,1,11),(23156,1,12),(0xaa8ee,1,25),(0x281d3,1,45),(0xd48ce,1,51),(0x15ffaa,1,52),(0x1b5547,1,53),(0x237dc4,1,58),(11414,2,2),(23154,2,3),(23459,2,4),(23020,2,5),(23303,2,6),(23265,2,7),(23113,2,8),(23363,2,9),(23372,2,10),(22860,2,11),(23195,2,12),(11578,3,3),(23259,3,4),(23175,3,5),(23207,3,6),(23202,3,7),(23152,3,8),(23238,3,9),(23154,3,10),(23201,3,11),(23204,3,12),(11500,4,4),(23348,4,5),(23103,4,6),(23135,4,7),(23283,4,8),(23057,4,9),(23122,4,10),(23361,4,11),(23187,4,12),(11545,5,5),(23327,5,6),(23226,5,7),(23095,5,8),(23332,5,9),(23296,5,10),(22963,5,11),(23182,5,12),(11443,6,6),(23198,6,7),(23377,6,8),(22956,6,9),(22988,6,10),(23565,6,11),(23280,6,12),(0xf347a,6,45),(11596,7,7),(23207,7,8),(23168,7,9),(23141,7,10),(23369,7,11),(23218,7,12),(11541,8,8),(23319,8,9),(23272,8,10),(23071,8,11),(23163,8,12),(11477,9,9),(22975,9,10),(23649,9,11),(23208,9,12),(11477,10,10),(23635,10,11),(23221,10,12),(11219,11,11),(23217,11,12),(0x38802e,11,52),(0x148257,11,57),(11592,12,12),(10809,13,43),(0x434ad,14,22),(0x1de71,14,25),(0x3c79b,14,57),(43341,14,58),(0x3ff7f,15,57),(9015,16,43),(0x54bc4,17,57),(4631,18,54),(0x8dc26,18,57),(77309,19,58),(4696,20,43),(65372,20,53),(0x3a890,21,45),(0x270bc,21,58),(0x40041,22,24),(0x2fd9e,22,25),(0x79e54,22,35),(0x66275,22,54),(0x94c90,22,57),(0x451af,22,58),(38658,24,43),(806,24,52),(0x58803,24,53),(0xb5066,24,59),(0x6675a,25,35),(0xb915c,25,45),(0x9b7e5,27,57),(77529,28,57),(0x4c196,29,58),(0x1c370,30,45),(0x4fc1e,31,45),(2363,34,43),(0x5906e,35,35),(57105,35,45),(0x228262,35,51),(0x13ade5,35,52),(0x57170,35,55),(0x761f8,35,57),(0xadbad,36,47),(37683,36,53),(0x11228e,36,54),(0x2cc63,36,58),(15496,42,51),(30312,42,57),(22298,42,58),(38649,43,44),(5345,43,47),(10352,43,48),(69339,43,53),(82604,43,57),(25076,43,58),(0xa037d,45,45),(17606,45,52),(0xc6d27,45,54),(0x56f52,45,58),(0xc56e1,48,52),(76587,50,53),(0x53821,51,51),(0x29f6f,51,53),(0x7f7d6,51,54),(0x315bb,52,54),(0x6a4b7,52,56),(0x573e3,52,58),(97048,53,53),(38122,53,56),(0xad03c,54,57),(0xcafc0,58,58),(0x28f7f,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1883,![11,8,18,-1,-9,12,-21,-7,8,-23,-23,40,1]),(347,![15,-9,40,1,-22,4,32,-4,-19,13,4,4,-10]),(0x1f380,![1,-3,0,4,1,-1,-1,0,-1,-2,1,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t3922 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3922

namespace W113Vega13.C08.N3923
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3923
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3923.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,60044,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013702]⟩,⟨2,72751,0x101201010001,[.raw 2 0x377ddfd 23 0x12d02143b05351934012b05270221021916140c103c13]⟩,⟨2,0x561e3,0x101101010002,[.raw 2 0x375ddff 19 0x12d020f3b14340533012b101602150a102d0f]⟩,⟨2,13998,0x1101021010011,[.raw 2 0x177ddf5 17 0xa3b053a053906180213020e0a0d013702]⟩,⟨2,92759,0x120001010011,[.raw 2 0x37fddf5 21 0x1390219371935192d012b01260a161e140a114b11]⟩,⟨2,3107,0x110001020011,[.raw 2 0x35fdff5 26 0x13902012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x1a8f1,0x110012000011,[.raw 2 0x35f7ff5 8 0x13b020134020904]⟩,⟨2,15512,0x1101001012011,[.raw 2 0x177ddf5 6 0x13a02013702]⟩,⟨2,56966,0x1101001210011,[.raw 2 0x177ddf5 21 0x53a05390a230a22021904130211020e1411013702]⟩,⟨2,0x2c9ed,0x110021000011,[.raw 2 0x35fdff5 26 0x13b02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,40575,0x1001120111100,[.raw 2 0x1f5f55f 26 0x12a02290128022614210a1f1e1a66180a140a11029815013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3923.length) := [(31663,0,0),(64291,0,1),(64171,0,2),(63283,0,3),(63735,0,4),(64303,0,5),(64689,0,6),(63893,0,7),(63731,0,8),(64751,0,9),(64134,0,10),(63933,0,11),(64704,0,12),(0x26b94f,0,57),(31843,1,1),(63678,1,2),(64660,1,3),(64272,1,4),(63590,1,5),(63852,1,6),(64358,1,7),(64086,1,8),(63814,1,9),(64289,1,10),(63464,1,11),(63549,1,12),(91648,1,25),(0x6ef17,1,45),(0x9f531,1,52),(0xdf04d,1,53),(0x1f627d,1,58),(0x40b89,1,59),(32081,2,2),(64303,2,3),(64010,2,4),(63847,2,5),(64270,2,6),(63932,2,7),(63819,2,8),(64267,2,9),(64403,2,10),(63792,2,11),(63753,2,12),(0x9ef20,2,22),(31309,3,3),(63581,3,4),(64588,3,5),(64829,3,6),(63448,3,7),(63672,3,8),(64817,3,9),(63824,3,10),(64564,3,11),(64987,3,12),(0x46d560,3,35),(26162,3,59),(31986,4,4),(64260,4,5),(63975,4,6),(63985,4,7),(64063,4,8),(64016,4,9),(63680,4,10),(64197,4,11),(64424,4,12),(31831,5,5),(63953,5,6),(64203,5,7),(63989,5,8),(63954,5,9),(64341,5,10),(63495,5,11),(63574,5,12),(31630,6,6),(64008,6,7),(64334,6,8),(63243,6,9),(63765,6,10),(64602,6,11),(63389,6,12),(0xb0bef,6,45),(31958,7,7),(64013,7,8),(64000,7,9),(63743,7,10),(64239,7,11),(64337,7,12),(31944,8,8),(64341,8,9),(64140,8,10),(63730,8,11),(64243,8,12),(31605,9,9),(63755,9,10),(64558,9,11),(63360,9,12),(0xe0a78,9,52),(31827,10,10),(64856,10,11),(64098,10,12),(31517,11,11),(63638,11,12),(9021,11,43),(0x3d9745,11,52),(0x43d90c,11,57),(0x27c024,11,59),(31617,12,12),(37392,13,59),(0x30d37,14,22),(77468,14,58),(76640,15,57),(0x77eaa,16,59),(0xd74e5,17,36),(0x2d743,17,52),(10213,18,57),(0x3f04b,19,57),(84173,21,25),(0x923e9,21,35),(64413,21,45),(0x6d60b,21,57),(0x28bb8,21,58),(0x562fd,22,24),(63212,22,25),(0x7f286,22,35),(51573,22,52),(85153,22,54),(0x9cc3f,22,58),(0x27871,24,34),(0xe7bb8,24,36),(34515,24,43),(3375,25,25),(0x6b4ab,25,45),(0x8b12e,26,57),(0x25fbd,27,45),(0x2c270,27,52),(0x343e2,28,57),(0x3a1d9,29,45),(0x3ac70,29,52),(8845,29,59),(62912,30,59),(0x2748e,31,45),(18664,31,57),(0x668aa,31,59),(12638,32,57),(0x1d72b,33,52),(0x3a818,33,57),(4794,33,59),(0x7040b,34,53),(0xafb61,35,55),(0xa8264,36,56),(873,38,43),(6271,42,58),(39270,43,44),(13354,43,45),(1669,43,46),(35479,43,50),(39899,43,53),(798,43,58),(0x23efb,45,45),(0xbf762,45,58),(0x55072,47,47),(0x7993b,47,50),(98563,50,53),(0x3aa76,52,58),(0x3056f,53,54),(0x586a1,53,57),(67207,56,59),(0x37a02,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1433,![10,14,13,-5,-9,15,-24,-9,12,-24,-26,40,2]),(409,![11,-17,40,19,-21,5,18,-21,-14,18,20,21,-14]),(63,![24,-19,-4,40,11,-15,-23,11,9,-23,4,-9,-29])]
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
theorem conclusion : AffineWireTree.Solves t3923 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3923

namespace W113Vega13.C08.N3926
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3926
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3926.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,30585,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013702]⟩,⟨2,0x1a8a6,0x101101010002,[.raw 2 0x375ddff 29 0x12d02053c0f3a0f39233414331932012b28241423081926160c106e19]⟩,⟨2,0x2d6a0,0x101201010001,[.raw 2 0x377ddfd 28 0x12d021439143528340f32012b23271e24021f081928141210018717]⟩,⟨2,19654,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0x23326,0x110001020011,[.raw 2 0x35fdff5 26 0x13902012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,83194,0x120001010001,[.raw 2 0x37fddfd 22 0x13b02012902260a210a1f0a1a0a1642140a1301a511]⟩,⟨2,0x46469,0x110021001011,[.raw 2 0x35fdf75 15 0x13302053a053906180213020e0a0b]⟩,⟨2,0x192d8,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13702012d0223020c020108]⟩,⟨2,36698,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3926.length) := [(4365,0,0),(8717,0,1),(9096,0,2),(10035,0,3),(9612,0,4),(9523,0,5),(8920,0,6),(9421,0,7),(9462,0,8),(8691,0,9),(9242,0,10),(9388,0,11),(9328,0,12),(0x277995,0,35),(4253,1,1),(9345,1,2),(10050,1,3),(9939,1,4),(9263,1,5),(8999,1,6),(9162,1,7),(9292,1,8),(8700,1,9),(9413,1,10),(8955,1,11),(9527,1,12),(0x3bc0e,1,19),(0x15ae7c,1,25),(26608,1,42),(0x179964,1,47),(0x225026,1,56),(4367,2,2),(9767,2,3),(8901,2,4),(9444,2,5),(9291,2,6),(9689,2,7),(9486,2,8),(9011,2,9),(9360,2,10),(9769,2,11),(8702,2,12),(0x26476,2,47),(4000,3,3),(8949,3,4),(9268,3,5),(9277,3,6),(8956,3,7),(9265,3,8),(9954,3,9),(9261,3,10),(9265,3,11),(9431,3,12),(0x3245a,3,17),(0xd2952,3,35),(0x52bd1,3,56),(4303,4,4),(9505,4,5),(9468,4,6),(9702,4,7),(9430,4,8),(9596,4,9),(9086,4,10),(9882,4,11),(8829,4,12),(4598,5,5),(9085,5,6),(9147,5,7),(9220,5,8),(9158,5,9),(9195,5,10),(9348,5,11),(9503,5,12),(4992,6,6),(9220,6,7),(9020,6,8),(9728,6,9),(9568,6,10),(8378,6,11),(9227,6,12),(4454,7,7),(9133,7,8),(9428,7,9),(9341,7,10),(8784,7,11),(9659,7,12),(4659,8,8),(9100,8,9),(9220,8,10),(9443,8,11),(9523,8,12),(4611,9,9),(9545,9,10),(8658,9,11),(9077,9,12),(0x4051b,9,52),(4669,10,10),(9248,10,11),(9326,10,12),(4672,11,11),(9855,11,12),(0x4c845b,11,51),(0x2f0f67,11,52),(0x340a1,11,59),(4289,12,12),(10242,12,35),(0x2d7c9,14,22),(18762,14,43),(0x44ed5,14,51),(72693,14,52),(3353,14,53),(0x48c7b,14,57),(21889,16,51),(49404,17,22),(2448,17,43),(16347,17,47),(0x2b0ca,17,52),(0x3091a,17,57),(0x1ae17,18,59),(14064,19,35),(0x3dddf,19,54),(0x420a5,19,57),(53111,20,35),(56521,20,52),(34222,20,54),(10501,22,24),(14852,22,25),(0x2eb48,22,35),(0xfe7dc,22,45),(0x51363,22,54),(0x31491,22,59),(16967,23,35),(0x24596,23,59),(41794,24,43),(87803,24,52),(34955,25,25),(8875,25,43),(0x29e28,25,45),(0x4adb1,25,60),(0x43177,26,35),(0x260ce,26,59),(0x376ad,27,59),(0x52614,29,59),(90679,31,35),(91679,31,59),(34255,33,35),(0x1326b1,34,52),(0x18d7c9,34,59),(25378,35,43),(12947,43,45),(35436,43,56),(24833,43,59),(0x7651e,44,52),(0x1f0f34,45,45),(0x4ec4e,45,52),(0x20e23,47,50),(52388,47,54),(0xd5cde,47,57),(0x690f8,47,60),(8021,48,51),(0x69312,48,57),(0xbc93b,51,56),(0x8dc02,51,58),(0x1c67cf,51,59),(0xf54af,52,53),(0x32dbd,52,58),(0x1c4248,56,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(44,![21,3,34,-19,18,-19,8,-19,-19,20,-10,-18,40]),(13277,![0,0,0,4,-1,-2,1,0,-2,2,0,4,1]),(655,![27,40,-5,-37,-36,2,14,9,2,27,-5,21,-16]),(1481,![11,1,2,2,5,10,-40,-5,14,-30,-8,31,5]),(670,![11,2,24,-40,15,4,-16,-25,2,9,5,-25,14]),(0x18e4c,![3,0,-1,-1,0,-1,2,-1,1,3,-4,3,2])]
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
theorem conclusion : AffineWireTree.Solves t3926 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3926

namespace W113Vega13.C08.N3927
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3927
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3927.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5942c176ed5144d4fa8,0x101201010001,[.raw 2 0x377ddfd 28 0x12d021439143528340f32012b23271e24021f081928141210018717]⟩,⟨2,0x10100e8248c7173cec,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0x1973e155c9ba6b37a6,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xc094b8757a7ddc8dc,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013702]⟩,⟨2,0x5a54783e5920fb209ae,0x101101020001,[.raw 2 0x375dffd 27 0x12d025a3c143b143a2d3814342d321931012b0a2008160a155a17]⟩,⟨2,0x2a212a02981724cf46,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x494337a04bebb803dfa,0x110101020001,[.raw 2 0x35ddffd 23 0xf3b19351431142d012b28240a20121d5511013c020204]⟩,⟨2,0x1d7e5b5ba243b20d914,0x1101201011011,[.raw 2 0x177dd75 12 0x12d020c0203020108013a02]⟩,⟨2,0x4fb84bf4a9c9763952,0x110001020011,[.raw 2 0x35fdff5 26 0x13902012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x291ef4664c495101e1c,0x110021000111,[.raw 2 0x35fdfd5 32 0x1360203903c01af3701af3501af2f02f72d072b022832245a1801961404f115]⟩,⟨2,0x3839a4cf85110630e96,0x1001120111000,[.raw 2 0x1f5f57f 32 0x3903c01af3701af3501af2f02f72d072b022832245a1801961404f115013602]⟩,⟨2,0x41daa1eef438a3d3ad2,0x110021001011,[.raw 2 0x35fdf75 23 0x13302193c193b323a1938012b012a3c181413140e7d13]⟩,⟨2,0x98a43d137dc2f4737c,0x120001010001,[.raw 2 0x37fddfd 22 0x13b02012902260a210a1f0a1a0a1642140a1301a511]⟩,⟨2,0x59250d9d3cdf9989e4,0x110121000101,[.raw 2 0x35ddfdd 24 0x1963a019635072b012a0126461f3c1b3c1102c511013c02]⟩,⟨2,0x3de7b520c552ae8df2,0x111010200011,[.raw 2 0x3577ff5 8 0x130022204013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3927.length) := [(0xa9a61aa1f02fc3c9b54,1,14),(0x1dcd2bd65c30bf3f350,1,38),(0x12e270d25ca1419182,1,42),(0xe73852dd0fed500eca,14,19),(0x595e82a1f8d53f1012,14,21),(0x85f52d5430c112ff750,14,22),(0x1d2bf9be86fc627417e,14,25),(0x68d75eb29266900dc75,14,51),(0x41afc8d9d360705427b,14,57),(0x3355a4af86234cceb98,16,16),(0x49cae036a171f5b17a8,16,31),(0x7b33da07ff4f5326f74,16,36),(0x2d7fa586b140d4968c,16,43),(0x8686f7faf72ae81aab2,16,47),(0x4090b57fac1f4bc180,16,51),(0x98700d7f61da8d76d36,16,52),(0x4e0bd0ece4f6c98e88e,16,57),(0x107e05b97a5b0d05d80,17,19),(0x6cbdd6990f3910c8978,17,22),(0x23e29aefa976e4a5f44,17,31),(0x16a64ea1124634e9cbc,17,35),(0x9ae66f8d4feec1c51e,17,43),(0xe71959ab43f9c23628,17,51),(0x5ecc932aaefa0cdb9cc,17,52),(0x93ea9b61dc69bd7651e,18,60),(0xd160d3344b240f3378,19,51),(0xc35402bb011baed0016,19,57),(0x36e559ea5fa24411656,19,60),(0x76d6ff56abb62a9dd20,20,20),(0x40829c4ec7fab8cc074,20,25),(0x164a4648db8e219e686,20,45),(0x5b9323eed7dca1c3bc,20,52),(0x30aa2ce0de8ff137f8,20,53),(0xaea989ea2d3c381cbd8,20,58),(0x8bb56c1d859a1606076,20,59),(0x1460d57844a54184e444,20,60),(0x1416b6716b0d84936dd2,21,45),(0x2de083b43615ef2566c,22,25),(0x1320a451f4804554bc10,22,59),(0x31a3dea47848a010f04,23,60),(0xbd24e98ab289588cc54,24,36),(0x561fa047b5dcd8ef10,25,29),(0x182a98dc28d89e6e3bf4,26,35),(0x5a310934f642f104832,27,45),(0x466f443174fccbe2708,28,59),(0xac88bd8226b3ce0c88,29,29),(0x166e010b833cbdf448a,29,45),(0xc8c03faf1123bed2fd0,29,52),(0x7dac4ea5d44fc13fee,29,53),(0x2ed24728670aaebe68c,29,60),(0x4f09efdb43134be8bfa,30,47),(0x67799e7dd5f2a2e71c2,30,51),(0x7b822017b0f69dd55a0,30,57),(0x790c3b8246482dfe14c,31,35),(0x5ddbccf5a05952523bc,31,57),(0x6e54cfd42eb0fc1834c,31,60),(0x13a2b9de7264359953e,33,47),(0x13078659f48cd3983b50,33,59),(0x2a870c8c72cb550e23a,35,42),(0x1ac1a3767f345f4b4ffc,35,51),(0x397601a8a22d2ac88,38,45),(0x117c3819c9311d39da3,38,52),(0x2b0cd92bd12e5635f57,40,59),(0x802c39ce0aad49e2c,41,52),(0x9b52d789ad444c9a0f,42,51),(0x13a1d3f4788793c17b9,42,52),(0x21b9fc1f37b9eca1100,42,57),(0xfb87583364772cb2b,42,60),(0x83769416e05dee968,43,43),(0x3a2be40c8493b45277,43,45),(0x1456ba2df8951ecf5e,43,50),(0x339aee63cf2f204c11b,43,60),(0x6c9de1f7086e59fbee2,50,50),(0x91f8815c52f625b3ac,50,54),(0x8ef90b78998cbc309,51,51),(0x13907cde979164a7bf61,52,60),(0x121575f0f25f4a0b60f1,55,58)]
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
theorem conclusion : AffineWireTree.Solves t3927 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3927

namespace W113Vega13.C08.N3931
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3931
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3931.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xab630119e07fda776960,0x110201010001,[.raw 2 0x35fddfd 33 0x4bf3e04bf3504bf31182b012a012901280126142101e62003cc1d0def17013b02]⟩,⟨2,0x2597d3a7ea135e6e9b3fe,0x110001010012,[.raw 2 0x35fddf7 25 0x13902463e0f3d0f3b012a041f141820160614041206114115]⟩,⟨2,0xdbcc6cd426827fa9d96a,0x110001020011,[.raw 2 0x35fdff5 26 0x13902012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x423b3b2df54f4f430074,0x111001020011,[.raw 2 0x357dff5 32 0x12e020f3e143c0f3a0a390a380f353c341933022b0a240c1938181c1001961b]⟩,⟨2,0x39dcfbe4a0fe723a7559c,0x110001010021,[.raw 2 0x35fddfd 6 0x13902013b02]⟩,⟨2,0x52a509ab175edb352a2,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x39e392b9734ce26c15d6,0x111021000011,[.raw 2 0x357dff5 32 0x130020f3e143c0f3a0a390a380f353c341933022b0a240c1938181c1001961b]⟩,⟨2,0x218be72e656f8f86f823e,0x100201010001,[.raw 2 0x37fddfd 22 0x13e02022901260a210a1f0a1a0a1642140a1101a511]⟩,⟨2,0x30d44d72507067f093c0,0x100101010002,[.raw 2 0x37dddff 20 0x13e02022901260a210a1f0a1a4c160a1101a50f]⟩,⟨2,0x1fa8b56fcdeb6e8da512,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩,⟨2,0x5f0ec0c45d832b7af6da,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x67728d39f97968afe41c,0x1000120111100,[.raw 2 0x1fdf55f 32 0xf3e143c0f3a0a390a380f353c341933022b0a240c1938181c1001961b013002]⟩,⟨2,0x2a757f8fd54ca819c37a2,0x100101020001,[.raw 2 0x37ddffd 21 0x13e02283901260a230a1a06180e14020e0a032311]⟩,⟨2,0x32af3da78708ae067a16,0x10210100110,[.raw 2 0x3df77d7 14 0x13b013a013906012d020c020306]⟩,⟨2,0x1d2bad96d308c905dfb6,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x34056c506c36dae2fb62,0x1000101211100,[.raw 2 0x1fddd5f 8 0x134020130022204]⟩,⟨2,0x1cbde247d21ee096c80b6,0x110021001001,[.raw 2 0x35fdf7d 17 0x13d020a3b053a0f3906180213020e0a0d]⟩,⟨2,0xf1ab4958372b021c1828,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x2b095473f14c5097fb78,0x111010200011,[.raw 2 0x3577ff5 8 0x130022204013402]⟩,⟨2,0x362079e7bd542088ad80,0x1011110021110,[.raw 2 0x1d57f57 19 0x53e0a3904180414020e0a03050d013e022304]⟩,⟨2,0x13ccc016f508df9ae81c8,0x100001120001,[.raw 2 0x37fd7fd 19 0x13e022304053e0a3904180414020e0a03050d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3931.length) := [(0x1325f979eb70b3f4fb80,13,17),(0x655302c7fec55950f9f6,13,61),(0x155f940f648b32028654c,14,14),(0xfde656c4046cce61d1c4,14,18),(0x134683942ce068f537500,14,21),(0x127a18ff96d1dd06483a0,14,26),(0x61ef08e5880803de1ac0,14,28),(0xf6c3b666cdc033867f74,14,30),(0x9b0126df0b480a3ae364,14,33),(0x210fa7068fad012d6bf8,14,40),(0x3c089555d26a50d151ba,14,43),(0xbf25fc34793f14ab2038,15,17),(0x2bd0df391a2c525fc2e4,15,61),(0xae76ab4b753a3afd4afc,16,22),(0xbf82cc68bf79de333238,17,18),(0x18c14e7f2b96cd16a93b0,17,26),(0x1c8870c8b0564c9918e50,17,33),(0x361d565f0ae7375088fc,17,38),(0x1cb0b9f7727829d93d82,17,40),(0x1a2a66b18f53417ac470,17,41),(0x24f0e981f3c288a71fbc,17,43),(0x56ac913bd7e8ad86904b0,20,58),(0x29b64a468a0c20329516,21,62),(0xcde9be23e95b422b540,22,30),(0x2d404e45a9a0c14d6e02,22,38),(0xc704944aed87c9613250,22,62),(0x1037d5b0f09d2eae3f2d0,24,24),(0xbad6a0f184ba5233fd14,24,25),(0x6e46716364740af4e4e0,24,43),(0x1786f1c811b91f21dce,25,38),(0x5c1d7470f55a3f3d02c,25,42),(0x2b4014485eb937295ab6,25,43),(0x7dbb5403a91660c1c3d8,26,26),(0xcf385ba55f58e895970,26,43),(0x63b4fd708758eb7d81c2,26,53),(0xfdb2f8e97b226f811168,26,60),(0x22234883adceee1a1228c,26,61),(0x52276b040af1f9ff0bac,31,32),(0xff86d7c5097ebc2708a4,31,35),(0x2a2d0fb9097c77a45d036,31,46),(0x31824027267b6abed9770,31,57),(0x1b20e174a14f1614c0da8,31,60),(0x1baa674f93b8d7acfb0d4,32,50),(0x107177c74977e2e52b0d0,32,52),(0x2568ba90783c7b71eb62,33,60),(0x312cdcc06ee988a7e90f6,33,61),(0x1aa12e788ec8cbb89492e,33,62),(0x2d7c61a449bb6946b0f4,35,38),(0x7144590fb8fe8a95a546,35,40),(0x1e4c2f5c78f095fd71c8a,35,43),(0x3a64c7f115aa1bfe9358,38,52),(0xc7b7e3672191ad1b2b16,38,59),(0xe82bce6c1b13c1418194,38,61),(0x15f4dbc045fd1b74cfd86,38,62),(0x17f88ac42589a52e4835,40,46),(0x37c2485614d7e9b91aef,40,57),(0x411a2dd651b950ec4c1b,40,60),(0x85646943c2f2876b7857,41,61),(0xabd8e645c76810cc330,42,44),(0x355216341407d590cc53,42,46),(0x29947cb65e0c42b7a5af,42,51),(0x44f48bf9c92e543d2e48,42,52),(0x3c5626073f220f66fb59,42,56),(0xa24c221975891bc4655,42,59),(0xa6b82eb46678a37a994,43,52),(0x2a48f583bd9220c1be91,43,53),(0x7ef39eb4e93eca5ec1f4,43,57),(0x353bac180646d7c7d545,43,60),(0x1862e3458e3d81cc9eee,43,61),(0x1ddcd60c34ff00a97515b,43,62),(0x4a438699690e79f810da5,50,50)]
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
theorem conclusion : AffineWireTree.Solves t3931 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3931

namespace W113Vega13.C08.N3932
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3932
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3932.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,40201,0x1101201010011,[.raw 2 0x177ddf5 12 0x13b0139012d020c08013702]⟩,⟨2,0x5fda7,0x120101010001,[.raw 2 0x37dddfd 10 0x1390131012d06013e02]⟩,⟨2,81404,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,34032,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x23a75,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13702013b0139012d0223020c0a]⟩,⟨2,0x3208e,0x110021001011,[.raw 2 0x35fdf75 15 0x13302053a053906180213020e0a0b]⟩,⟨2,26405,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩,⟨2,74365,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3932.length) := [(3917,0,0),(7188,0,1),(7534,0,2),(7283,0,3),(7595,0,4),(6360,0,5),(6449,0,6),(7068,0,7),(6293,0,8),(7614,0,9),(6527,0,10),(6817,0,11),(7823,0,12),(2911,1,1),(6993,1,2),(6412,1,3),(6900,1,4),(6897,1,5),(7242,1,6),(7144,1,7),(6576,1,8),(6747,1,9),(7597,1,10),(6382,1,11),(7374,1,12),(0x5599a,1,45),(0xeaa58,1,53),(3478,2,2),(6861,2,3),(7224,2,4),(6810,2,5),(6841,2,6),(7169,2,7),(6608,2,8),(7093,2,9),(6790,2,10),(6907,2,11),(7458,2,12),(3660,3,3),(7404,3,4),(6592,3,5),(6289,3,6),(7055,3,7),(6891,3,8),(6726,3,9),(7270,3,10),(7005,3,11),(6906,3,12),(0x826ec,3,17),(0x1b3d0a,3,53),(3819,4,4),(6512,4,5),(6267,4,6),(7050,4,7),(6673,4,8),(7255,4,9),(6680,4,10),(6935,4,11),(7323,4,12),(3685,5,5),(7778,5,6),(6956,5,7),(7545,5,8),(6755,5,9),(7471,5,10),(6904,5,11),(6559,5,12),(4073,6,6),(7061,6,7),(7324,6,8),(6967,6,9),(7149,6,10),(6936,6,11),(6843,6,12),(3465,7,7),(6943,7,8),(7100,7,9),(7011,7,10),(7021,7,11),(7036,7,12),(3784,8,8),(6477,8,9),(7494,8,10),(7154,8,11),(6363,8,12),(3528,9,9),(6850,9,10),(6741,9,11),(7647,9,12),(3442,10,10),(7611,10,11),(6701,10,12),(3385,11,11),(6613,11,12),(0x2a6cfc,11,52),(0x6978c,11,61),(3652,12,12),(0x1c5b1,13,45),(54811,14,19),(66186,14,22),(84781,14,36),(0x3cfc6,14,45),(0x3c664,14,51),(0x1cb3a,14,52),(0x30ba1,14,59),(0x3d9a5,15,57),(25951,17,18),(0x35578,17,22),(0xb0d05,17,36),(6344,17,43),(0xa4222,17,45),(0x5e99f,17,51),(0x454fc,17,52),(2761,17,61),(0x37204,18,57),(0x2a692,19,35),(0x39c60,19,57),(0x19b1b,22,24),(0x5c612,22,54),(0x2cfff,22,56),(0x37f69,23,57),(0x1b3835,24,36),(9542,24,43),(0x18a742,24,45),(0x413c3,24,52),(91963,24,57),(0x3fe78,24,61),(36298,25,34),(8056,25,43),(0x5f658,25,45),(0x1b056,26,53),(0x81163,31,57),(0x4a79a,35,35),(0x2170b,35,43),(0xbe4b7,35,45),(0x778ce,35,51),(0xdeffa,35,52),(0x1b1b8a,35,53),(0x3e476a,35,59),(52482,35,60),(0x1447d9,36,56),(47543,43,57),(0xb0bfe,44,60),(0xa42c2,44,61),(0x87fb1,45,48),(0x36d94,45,51),(0xcaee4,45,56),(0x35a87f,45,57),(22121,45,60),(0x3deca,45,62),(0x24321,46,61),(0x1600b7,47,57),(0x59e9e,48,60),(0x3d439,51,53),(0x3d096,51,60),(52356,52,53),(0x4f2f7,52,57),(0xaa337,52,58),(0x4bca4,52,62),(0x79c01,53,57),(0xaac11,53,60),(0x230a5d,54,57),(0x410fa,57,58),(0x105466,58,60),(0xc792f,58,61),(0x4bfd0,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(446,![25,6,-9,5,15,-4,-18,8,-18,-5,-29,16,40]),(31315,![2,-1,4,-3,-1,1,1,-1,-3,2,0,0,0]),(747,![3,-40,3,15,21,-14,-9,-9,-9,-16,15,-17,3]),(915,![17,-5,-29,-33,-19,-26,4,37,-4,12,14,-40,14]),(1419,![40,3,9,10,26,-26,-30,5,-31,12,-22,-2,35]),(565,![8,16,8,-37,-17,11,40,6,-15,19,-11,-18,24]),(232,![18,-4,-17,-7,-2,40,-17,13,-25,6,-15,-3,-33]),(1409,![3,-40,-4,-14,1,-3,0,3,-9,-13,17,-15,7])]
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
theorem conclusion : AffineWireTree.Solves t3932 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3932

namespace W113Vega13.C08.N3933
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3933
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3933.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x6afc9b075cc7e179a6cca,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0x3245d3966afe548d787902,0x101201010001,[.raw 2 0x377ddfd 28 0x12d021439143528340f32012b23271e24021f081928141210018717]⟩,⟨2,0xc202de015692d9c323418,0x101101010002,[.raw 2 0x375ddff 40 0x12d0202de3c7d3a02ac3901af3505a33401c833122b032a04a62464237819058a1601fa100dd61b]⟩,⟨2,0x78170cdc4cc0c096c6f4a,0x201101111000,[.raw 2 0x3f5d57f 10 0x12c02013d013c013506]⟩,⟨2,0x3da62b0b8813e0b191f348,0x210010001111,[.raw 2 0x3df7f55 10 0x13c02013d0135012c06]⟩,⟨2,0x5641b5be11912a130e45a,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13d013c013506012c02]⟩,⟨2,0xed4addacbf96fd92fcb4,0x110001020011,[.raw 2 0x35fdff5 24 0x13902012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x14b78817a7a8dc4f40c054,0x110201010001,[.raw 2 0x35fddfd 10 0x1390131012d06013b02]⟩,⟨2,0x2c0b1c46626c61a521e30e,0x120001010011,[.raw 2 0x37fddf5 21 0x1390219371935192d012b01260a161e140a114b11]⟩,⟨2,0x6a8d843d4bf4bd1dd6230,0x110021001011,[.raw 2 0x35fdf75 19 0x13302053d053a052d02190418020f020e0f0f]⟩,⟨2,0x1edb0a75016fbb21cf89a,0x10210101100,[.raw 2 0x3df775f 12 0x13702013b0139012d020c08]⟩,⟨2,0x3605779665dd39029b05c,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13702013b0139012d0223020c0a]⟩,⟨2,0x9563675d3c299a2aa0f4,0x20110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0x1de291904306a89858454,0x1001120110100,[.raw 2 0x1f5f5df 19 0x53d053a052d02190418020f020e0f0f013302]⟩,⟨2,0x9b7b9d715e0b6e4511ef6,0x1000120111100,[.raw 2 0x1fdf55f 32 0x283c0f3a143905380f352d3405330f2f012b32240c1934180e1001871b013002]⟩,⟨2,0x1e0c62251f41168154c208,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x19ad2ed5222a46c47510a,0x1010210101100,[.raw 2 0x1df775f 10 0x13102013b0139012d06]⟩,⟨2,0xa57dd4e5b6aa3222a0c08,0x1101001211011,[.raw 2 0x177dd75 16 0x13b0139012d0223020c02030c013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3933.length) := [(0xc9704a62f030ef55daab4,13,51),(0x186586818d4167266ec8c8,13,52),(0x9773e12f4106b81f7a8b8,14,25),(0x6ede25e42b957da12b2118,16,36),(0xdfdf07e69f14221e5112a,16,47),(0x5781b4a0ae1381a8a8dc42,16,52),(0x6f7463825906606e797f32,16,60),(0x2dfad4f384fb4093544e72,17,52),(0x41582381198313841662ce,17,61),(0xc4d95ba95183b8eee29544,18,35),(0x30d061eb0a5fca3483dc16,18,57),(0xc71770edb2bdfcfeeb43e,19,47),(0x2a86e6738497a049c106f4,19,52),(0x17c4f0ce62de1ab4a4f168,19,53),(0x28f6c3a928a586cd6de134,19,57),(0x2551eeaa4bd946b566ba3a,19,61),(0x5e5937d1748dfb12f497e8,20,35),(0x2d738d4cdbd7dcd14e8240,22,24),(0x1234c87e84077909dcdd40,22,25),(0x5d742ffd339ee361662504,22,44),(0x639d931410442ddd8e47e,22,46),(0x9bdc0a631ba2c7213ec34e,22,53),(0x4d2f88a17855cad1f55a8a,23,45),(0x991f6ec667b5381979f32,24,43),(0x2bf9f77c7fe18f41f693d6,24,51),(0x6d801f8f373c2495b3724c,24,60),(0xd00636d5ddfcc54cd3614,25,31),(0x357d80153aa6dddbd2702,25,43),(0xbd4df53df8538fecff7b0,25,51),(0x2374e989bbd583ff57ed22,25,54),(0x64c2a68ab4144858faca3c,25,59),(0x17f2aee1aaf2dec5d0a2f0,25,60),(0x6d58d823cba84c6ffcdf22,26,57),(0x5149b3ddaccd41291ca5a0,27,45),(0x1e6866d6f9b39727a5f5fc,28,35),(0x5b25b02869b78bcba8ae90,28,45),(0x2f78db4ac783fafa062b74,29,35),(0x37ff27550ef3658cfec1e2,29,45),(0xfe56522431c9cc8600090,31,53),(0x2a3217326891f773c15984,33,35),(0xd38a7ed7751f70ae1046a,33,57),(0x8f4048f8af3881db94682,35,43),(0xc42ca7817641a3dddc850e,36,47),(0xa3d67e57cb898b9d5f7ce,38,51),(0x14955c76c3dffa5538b6dc,38,52),(0xcc35a035dec617f8156467,39,58),(0x6f3999cabf2732f37297e,41,57),(0x5171b2d53f118d01b01e,42,53),(0x11be79004898728f6bd927,42,57),(0x65d974d1bc1417c5b4bad,42,61),(0x980fb024e0666d4e75c68,43,45),(0xc0efe3ffcfe5764729006,43,47),(0x665a1d7a3a57d93b4af60,43,51),(0x887950543989999f00e02,43,53),(0x121e529bbd6cf56461682,43,54),(0x14399b33eef219fb8c5819,43,57),(0x1c0a1ca1dbedc5030f7fa,43,58),(0x303b50c1197b5be8cef1c,43,60),(0x37e4e4d6f4332d21d699f5,44,52),(0x7928fb4121ad824f46d00,44,55),(0xb162519306be14cda0556a,47,47),(0x1415b509976ef0085104014,47,60),(0x7fa12aa7cc8a22037b5f56,48,51),(0x24b5b3bbe9ac274347c67,50,53),(0x349b1e07a34e6225c89411,51,51),(0x38da0df12064fe5732742b,51,54),(0xfaaf5ce89053537f32d420,51,56),(0x614ba692aab509abe4d6ad,51,58),(0x97faacee5c39e4ffb3ad5f,52,61),(0x3df6d427a3bc323655be16,53,60),(0xb6920bfb1abaa43eca3629,54,60),(0x51b863bf7342d386573b80,56,60),(0x81fc62898dde5695378e59,58,59),(0xfb3db49fb817f69f6d198,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3933 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3933

namespace W113Vega13.C08.N3934
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3934
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3934.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x16316bd4aa9247311f6c,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0xb1ef5f0e0ce1ab31f9e,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013702]⟩,⟨2,0x3b748f39583173ea32b8,0x110012001111,[.raw 2 0x35f7f55 8 0x133020204013c02]⟩,⟨2,0xf274d9b0cec6bca0822,0x2110010001111,[.raw 2 0x35f7f55 6 0x13202013c02]⟩,⟨2,0x6466e14ae75806414064,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304013602]⟩,⟨2,0x1e48b2e9321f5730c19e,0x110012000111,[.raw 2 0x35f7fd5 8 0x13602013c020304]⟩,⟨2,0x735ea707da3b3717035e,0x101101010002,[.raw 2 0x375ddff 32 0x12d02193a1e390a360535463423332d32022b6e2432230c195216161001e61b]⟩,⟨2,0x76bbf19a366809c8f166,0x101201010001,[.raw 2 0x377ddfd 28 0x12d021439143528340f32012b23271e24021f081928141210018717]⟩,⟨2,0x1a6206f5433281296958,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13c020133020204]⟩,⟨2,0x551cb43456e1658117d8,0x120001010011,[.raw 2 0x37fddf5 21 0x1390219371935192d012b01260a161e140a114b11]⟩,⟨2,0x15e6b8b07b4c7532f8dc,0x110201010001,[.raw 2 0x35fddfd 10 0x1390131012d06013b02]⟩,⟨2,0x3bbc6d8ce5971552453e,0x110001020011,[.raw 2 0x35fdff5 26 0x13902012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x2e079868bcea92a62d8e,0x1001120110100,[.raw 2 0x1f5f5df 15 0x53a053906180213020e0a0b013302]⟩,⟨2,0x802dfc69c3a0ad81c416,0x110021001011,[.raw 2 0x35fdf75 15 0x13302053a053906180213020e0a0b]⟩,⟨2,0x1465bcaa994a67570bf8,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x1841251a62ca5b7028,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13702012d0223020c020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3934.length) := [(0x9f53fc56c25df3300084,3,17),(0x1605ebdcc9a3aef1ddbde,3,53),(0x3cad8b0deba650a78702,11,43),(0x748e722f949bc50faa57e,11,52),(0x35071baf46dfb012e05c,14,22),(0xad053ec6f4960db2a5c,14,25),(0x34204bce9ba45914ad68,14,26),(0xd04e97cea645c3a24470,16,36),(0xbf417a5a0d20de7e3c6,16,43),(0x1e3e4fe9ef69104b58116,16,47),(0x45df5a13e7afc3b6bf1e,16,52),(0x7cb3c064537671938ee8,16,59),(0x35556f637cb6846416ac,17,22),(0x1d3706b518b92876414e4,18,35),(0x1827e23363d0fe6d80cf0,20,35),(0xdb82a3a445f07ede6ba,21,45),(0x5f5ab8cd572599f13cbc,21,57),(0x102bbaf80481b0cdfeea0,22,24),(0x33a3a022fdcf4b8fb943c,22,35),(0x1787d3224218af08e2ecc,22,53),(0xde431bdf163370e83196,22,60),(0x12a018859eacac96c7f68,23,45),(0x679bd714e97921b5442e,23,57),(0x57bc4cb5c4c8765d315c,24,31),(0x250bc5038bca4aaedd04,24,43),(0x12ac181b67e7bb74f020,24,51),(0xfd33e760f3050433216c,24,52),(0x140d6e8b368ef9b9d320,24,58),(0xefe2591b5e282c980cc,25,25),(0x834da201b072a379a60,25,43),(0x15872c888e37d2658828,25,58),(0x9308b51b94dfd0fbbbbe,25,59),(0xc90b98ddd4d1fddf580,26,53),(0x1904ca70a8dc4803c1c04,26,57),(0x25685eac3b4a7c570bc6,28,45),(0x1f2715adca7513fb15e70,29,35),(0x115f10a41bbb965cc424a,31,45),(0xa7b82a937d6d399e24c8,31,57),(0x12426ba1b84f10268f684,31,58),(0x81df37a57448488f3232,32,47),(0x3428ccc6f080efbd33e,32,51),(0x34a3a21fb08c0aad4284,33,35),(0x1eb11ff730c1b8863913a,33,57),(0x1b0a05cf8143304b8eb4,34,43),(0x24c611b8c99cc4aa82de,34,47),(0xcf8ce6b771890fb3060,35,40),(0xe0229a9af2fea6441c24,35,50),(0x2f31801d56e118193234,35,53),(0x148473138393a70b2a1a,38,51),(0x17936a7bfa23768bc822,40,57),(0xed8faff09decad3f7a4,41,57),(0x259fcb7add3015f2724e,42,45),(0x6ed8bc1b85201e3400de,42,57),(0x1f87ed4505b4c69dafee,42,59),(0xe8bb3a967f5b584cdc6,43,44),(0x1fa4cf285bb5d9367864,43,45),(0x3452b8b438bbfaf6cf1,43,47),(0x9d8886cb516d249ef38,43,53),(0x2304ee8502292f451618,43,57),(0x74cb51660dad1fccbec,43,58),(0x1f46250ed12181df82ef,43,60),(0x7dd56a7dcd7e627e026d,44,52),(0x8f46a11ffad9c1ac2763,47,47),(0x5043f93d528b84aaf74e,47,55),(0x109e3c7618d83991595c,48,52),(0xba07e7faf9c6b95b9a18,51,51),(0x1fbe193118e2e86473a8,53,55),(0x21899124d13418f458ff7,54,54),(0xd2be62dd66b9bf6f1c0e,54,56),(0x5bdd98add152d5e3985f,54,58),(0xa8fd18cc1b3f20df6c7b,54,59),(0x143d3b286c6e2ef7efa0,56,58),(0x1bcd1ea6f91f74179239a,58,58),(0x405eda9e61be06765bee6,58,59),(0x13d81667c9cbe8e862c9d,59,59),(0x4b2d8d1f1d8d923b83138,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3934 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3934

namespace W113Vega13.C08.N3938
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3938
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3938.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,90736,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0x27a3f,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013702]⟩,⟨2,0x47647,0x110201010001,[.raw 2 0x35fddfd 10 0x13b0224040139020104]⟩,⟨2,18070,0x110201010011,[.raw 2 0x35fddf5 34 0x4b3837354b345533062b01f0246e23018a1d04190415041326104601039a1b013902]⟩,⟨2,5003,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013902]⟩,⟨2,2252,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0x444b2,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,40957,0x101101010002,[.raw 2 0x375ddff 29 0x12d0205360f35143405330532012b0a2714241423161606101e014119]⟩,⟨2,9513,0x1101001210011,[.raw 2 0x177ddf5 23 0xa3a0538052d1e230a2202190613020e0a0c1e13013702]⟩,⟨2,94114,0x10110201100,[.raw 2 0x3dd7f5f 23 0x137020a3a0538052d1e230a2202190613020e0a0c1e13]⟩,⟨2,4835,0x100101011002,[.raw 2 0x37ddd7f 31 0x13c0219380e2b032a0126058a220a1a1e16018215018214780e0a0d05d517]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3938.length) := [(4589,0,0),(8152,0,1),(8526,0,2),(7885,0,3),(7920,0,4),(7663,0,5),(6668,0,6),(6887,0,7),(7669,0,8),(7403,0,9),(8023,0,10),(9362,0,11),(9780,0,12),(4626,1,1),(7476,1,2),(7803,1,3),(8588,1,4),(7824,1,5),(7352,1,6),(8633,1,7),(7856,1,8),(8179,1,9),(6211,1,10),(8834,1,11),(8298,1,12),(0x68a1f,1,53),(0x32e6d,1,56),(0x6254f,1,59),(4642,2,2),(8433,2,3),(7885,2,4),(7990,2,5),(6155,2,6),(6123,2,7),(7963,2,8),(7704,2,9),(7988,2,10),(9694,2,11),(9627,2,12),(0x2429cd,2,52),(3951,3,3),(7814,3,4),(7841,3,5),(8346,3,6),(7368,3,7),(7780,3,8),(9217,3,9),(7699,3,10),(7431,3,11),(8264,3,12),(3816,4,4),(7993,4,5),(7794,4,6),(8257,4,7),(7980,4,8),(8553,4,9),(7042,4,10),(8697,4,11),(9208,4,12),(4135,5,5),(7396,5,6),(8042,5,7),(8290,5,8),(7295,5,9),(7836,5,10),(8165,5,11),(7431,5,12),(5278,6,6),(9351,6,7),(7405,6,8),(8827,6,9),(8358,6,10),(5643,6,11),(6172,6,12),(5290,7,7),(8086,7,8),(8028,7,9),(6616,7,10),(6703,7,11),(5937,7,12),(0x20c15,7,35),(4141,8,8),(7302,8,9),(7840,8,10),(8170,8,11),(7434,8,12),(3920,9,9),(7769,9,10),(6778,9,11),(8579,9,12),(5345,10,10),(6868,10,11),(6152,10,12),(4958,11,11),(9283,11,12),(5666,12,12),(9289,14,43),(0x34413,15,35),(0x4e4f5,15,60),(0xd759a,16,35),(45007,17,25),(5723,17,43),(0x2b606,17,57),(10366,17,60),(10330,19,43),(0x82007,19,58),(11109,22,45),(0x3f19b,22,52),(31996,22,56),(0xb607f,24,35),(28397,24,57),(92605,25,35),(0x901bd,25,45),(92233,25,56),(0x251f0,25,58),(0x3dccb,25,59),(22319,29,45),(0x32636,29,60),(0xa58cd,30,35),(0x214cc,32,52),(0x4fccb,32,60),(0x1c47e,34,43),(0x435661,34,52),(0xefbbd,34,60),(0x26a904,35,36),(82554,35,42),(0x1e181,35,43),(69489,35,52),(0x31aa3,35,53),(0x12bea1,35,55),(0x6e5e7,35,56),(0x18ba59,36,56),(0x17791a,39,45),(3479,41,60),(262,42,43),(50969,42,56),(273,43,43),(36636,43,45),(0x19a41,43,53),(35193,43,57),(0x1d03b,43,58),(0x7a0e9,45,45),(0xc33d6,45,46),(0x33f1f,45,55),(0xdff72,45,60),(0x3db3c,47,54),(0xe9449,47,57),(0x5b695,47,58),(0x1beed,50,52),(0x801a3,52,52),(0x1d11f4,52,58),(0x81518,53,57),(0x44c2b,53,60),(0x5f807,54,59),(0x120e6f,54,60),(0x2354e3,55,60),(0x1bbf68,56,57),(0x17e2e0,56,60),(0x84f0d,57,58),(0xd3448,58,58),(0x85567,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(20,![14,8,24,-9,4,8,-31,-3,8,-16,-28,40,32]),(591,![5,22,3,-6,-11,-2,-6,7,-2,-40,28,12,-26]),(723,![24,-7,18,-2,1,3,-40,-36,3,-10,15,21,23]),(204,![34,-14,25,-40,11,-1,17,-20,-1,18,3,-36,-25]),(427,![21,12,-6,9,12,-22,12,-1,-22,19,-17,-8,40]),(1014,![7,-36,16,-4,-15,-4,16,-27,-4,3,40,-19,-9]),(43569,![1,1,4,2,1,-1,-2,-4,-1,1,0,3,4]),(25,![10,10,35,21,7,-8,-17,-40,-8,8,-4,26,38]),(857,![2,-19,-12,-10,-3,4,-1,-4,4,40,-15,6,4]),(2865,![23,40,-18,-28,-18,-26,21,-6,-26,14,26,40,-18])]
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
theorem conclusion : AffineWireTree.Solves t3938 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3938

namespace W113Vega13.C08.N3940
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3940
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3940.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xdbc969ad81b6bef888a0,0x1121001010011,[.raw 2 0x177ddf5 27 0x283c283a19350534012b0620101d0214021102100a0c3717013702]⟩,⟨2,0x58faf3506fd360530380,0x1101001210011,[.raw 2 0x177ddf5 33 0x143c373a0f380535052d012b01aa23061930130411080e020d1e0b01b91b013702]⟩,⟨2,0xe5034c3cbcdb14262920,0x120101010001,[.raw 2 0x37dddfd 12 0x13b022404013c013a013706]⟩,⟨2,0x44d96a9c50d4e5a219e0,0x110201010001,[.raw 2 0x35fddfd 10 0x13b0224040139020104]⟩,⟨2,0x657d3e89cdd761a760a0,0x110101011002,[.raw 2 0x35ddd7f 12 0x13b013a0137022408013d02]⟩,⟨2,0x5ba880e5b1674d499670,0x1001010101112,[.raw 2 0x1f77757 12 0x13d013a013706013b022404]⟩,⟨2,0x1348a1d471d33933af60,0x110101211000,[.raw 2 0x35ddd7f 10 0x137012f012e06013d02]⟩,⟨2,0x5636c114b657065a2d50,0x10110201100,[.raw 2 0x3dd7f5f 33 0x13702143c373a0f380535052d012b01aa23061930130411080e020d1e0b01b91b]⟩,⟨2,0x1caaa89909ebdc5a940,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩,⟨2,0x21b5170eca723d45a5b0,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x1a8b54cf7f797ca979d0,0x1001010200111,[.raw 2 0x1f77fd5 10 0x13d020137012f012e06]⟩,⟨2,0x91cdcdc4fcefc86d6228,0x110012001011,[.raw 2 0x35f7f75 10 0x13302013c0134012d06]⟩,⟨2,0x46e38325f44e74a37268,0x110021001011,[.raw 2 0x35fdf75 38 0x13302323d01fa3c02f738193701c835192f01fa2d072b0c2a322402de22461903b81807b61b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3940.length) := [(0x1145afa63e9f7f71447c0,1,25),(0x37e3e9156ae8c600f710,11,43),(0x378cb73d797c1e1ffcda0,11,51),(0x15c9abe3fb11273a630b0,11,52),(0x4e7699ed6a8e465f33a0,13,45),(0x467a9877cbcbdf68ce8,13,58),(0x36d249d05161e449b9e70,14,58),(0xe02bbb2350f88cd6a9a0,16,54),(0x705f40641ebaa3a1e140,16,58),(0xcb9059220aaebd4c860,17,43),(0x13a30a4122edc43afbc50,17,47),(0x273ff344f7b5cb80ccb8,17,58),(0x2d4bcbad727197b141978,19,58),(0x57898975422be96c2dc0,20,45),(0x1f946efa0c1bf9022b148,20,53),(0x9cb25bd23bf2635f2260,20,58),(0x479e9eaa5c79019848f0,21,45),(0x2f2dc3827401df1defa0,21,53),(0x9eaa8bb7a73e42df1c4,22,53),(0x4a995ff0b02fe5c93a20,24,36),(0x1aa012747b0473cdac00,24,43),(0xcc0d20b1200065fb1680,24,51),(0x393597c8eef27018d050,24,52),(0x1a245743fa719f816dab8,24,58),(0x1be36b61415da2da1860,25,25),(0x49dcd31a1f05fa95bb490,25,45),(0x8307b8cdd0a3b1f00050,25,53),(0xc8fc3328265e2beb3f40,25,61),(0x304613bd98cabefc3686,26,53),(0x5b51d61c43d3fcc7f930,27,53),(0x1c5b1660d09a2daacfef0,29,45),(0x17f990ac90c788c0e8108,29,53),(0xa06a6245e72c126b9850,29,58),(0x5f6b04a8fb7ee66f4e0,29,59),(0x4dfffc246360439ea4650,29,60),(0x1fd63933bf71d51787ac0,31,35),(0xcf74690fe4d747a5de60,31,56),(0x1852eba865ed9cf23da40,32,35),(0x2c39cc36782c1ae7d78c0,32,45),(0x1a1c8dff3e6b029bd1460,33,45),(0x4e6eb8ea2866a28b909d0,35,47),(0x1492f2b9cbd96a31c4970,35,52),(0x812cabdf53e6a8f259c40,35,54),(0x829b0b39d9eb9e8442ae0,35,61),(0xa5eeb0956a3f05ec855e0,36,56),(0x2cb83b998e806173272c,38,51),(0x17029149cd97b1814b64,39,53),(0x82416093c8be8ad9550,41,45),(0x20e89c483b26a963249,42,53),(0x17c4c951450e972e61b8,42,56),(0x21f5b858b93c7cd6694,43,43),(0x17aec46c12ee12847888,43,45),(0x30c7454419b2c291ac48,43,47),(0x25db8e523a45e7fcc8,43,50),(0x6c816e4688da8b412802,43,53),(0x29d38e42309c5dc03440,43,54),(0x88ba011affe2a956958,43,56),(0x629852835d42c6f5ba18,43,58),(0x1f43bb37a4a56816c198,43,61),(0x2c79cdd6082c1c95f0c0,44,51),(0x59166288facac5b19a5f0,45,56),(0x17bf62c4f380131b0413c,47,47),(0x225978da9f0f27e30c368,47,50),(0x1cb29e887a11970dfca0,47,54),(0x53adb8341f4c4df461f6c,51,51),(0x627aca91f43671a8ccf0,51,56),(0x9c3754e1246820bdaaa4,51,59),(0x20c081a3c6958a71c3a10,52,56),(0x1d60f1f5dfd0352941d88,52,59),(0x9ad55393a5ae1cdef9b90,52,60),(0x27291258e541a194270de,53,60),(0x66c84998bcca52291a45,53,61),(0x2240fa9cfef444fa99d2c,54,54),(0x3380c357f55c261621aa4,56,58),(0x35265c7efbea4f65f08f8,56,61),(0x4fff20bb3d503b49ba08,58,58),(0xafd701b137f1ff37b0b4,58,60),(0x87f5972ce0db46aae68b8,60,61),(0x18fc51710adb4c5c47e80,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3940 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3940

namespace W113Vega13.C08.N3941
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3941
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3941.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xbac731bf1168bd8d1f28,0x1121001010011,[.raw 2 0x177ddf5 34 0x283d039f3c02f73a01fa3555340a2b222001a81d121622112210020d04a119013702]⟩,⟨2,0x608820f955bc0345e26e,0x1101001210011,[.raw 2 0x177ddf5 33 0x143c373a0f380535052d012b01aa23061930130411080e020d1e0b01b91b013702]⟩,⟨2,0x201a2c3979eaa2ac9902,0x1101001210001,[.raw 2 0x177ddfd 19 0x13c013a01350134022d02230222020f012702]⟩,⟨2,0x14896496f8ea04e46c9fe,0x120101010001,[.raw 2 0x37dddfd 15 0x193d012b012a1907013c013a013706]⟩,⟨2,0x479fe340e335bfc54fc,0x110101021000,[.raw 2 0x35ddf7f 21 0x13d02193c1938022b022a1e1a0a190a18320b6411]⟩,⟨2,0xafd2f26b09f9268ded9a,0x120101011000,[.raw 2 0x37ddd7f 24 0x13d0202c53c7d38122b172a05290526321a029816088111]⟩,⟨2,0xa8e5e45f824294f0974a,0x110012001011,[.raw 2 0x35f7f75 10 0x13302013c0134012d06]⟩,⟨2,0x58ad92c95d24aba2f820,0x10110201100,[.raw 2 0x3dd7f5f 33 0x13702143c373a0f380535052d012b01aa23061930130411080e020d1e0b01b91b]⟩,⟨2,0x4704bf7de528f090284e,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x4a1bc1ab7990d208c8ec,0x1001010120111,[.raw 2 0x1f777d5 21 0x193c1938022b022a1e1a0a190a18320b6411013d02]⟩,⟨2,0x2a9eb3a26c265acd618,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3941.length) := [(0x20e565be4b0f124ba788c,1,25),(0x266cf6d1f943fd2fcf6a,11,43),(0x2aeb08a7dade2053d87b4,11,47),(0xc9fa0928925215eb09de,11,51),(0x1b5da4020649f79baa67a,11,52),(0x5cc08a5ba4b855d84cc0,13,45),(0x1b7ca351dbe61f00a28a,13,58),(0x1eddf2a1c2c94782ea68,14,29),(0x150b8aae99ce1cbb36ee,14,52),(0x33895f69aa63290995144,14,58),(0xdbb325a45c38c03c42c8,16,47),(0xb9c561c0d323008c440a,16,51),(0xeb09228b15d1a9ed35ae,16,54),(0x9e2761333ef86f7311b6,16,58),(0x201809c58baa2fcdb038,16,61),(0xdccf1a2ef34c3fddf36,17,43),(0x17b128bc20c122c1edb16,17,47),(0x8d8f5c6fff12cd6baed6,17,52),(0x8e19f9dc7aee1735ac6,18,56),(0x28b044eb5170568422a88,19,58),(0x1433fb1f299bb6e7d0168,20,53),(0x830ce223f08383b1023c,20,58),(0xe640b045f7e55a3bcca2,21,45),(0x27bbc05ed658156de534,21,53),(0xe6260846e7dc5d796490,21,60),(0x54696e11999d333da912,22,53),(0x3326bf1104f0663350268,24,36),(0x1e5ad16b8490652e86c0,24,43),(0x2c1d4f114958ff8db69b2,24,51),(0x1966ce465a20ef000347c,24,58),(0x2307385482ee09bd0314,25,25),(0x44b5376f1513cdd61a000,25,45),(0xd04b9c2cb7be245d1f4a,25,53),(0xf31f0e839474394eca78,26,45),(0xdaca594016cbb7a68cc6,29,45),(0xbe33acfc0197d503f0e8,29,60),(0x15e960ef69b00deaf1200,30,35),(0x1943c010fe8497162f36,30,45),(0xb0991d8881a0934fb924,30,54),(0x26bcef61377e4466fada4,31,35),(0x11b886a5863d838f011e,31,56),(0x25caf01ae8687943093ae,32,45),(0x5573859d1c12f3b3c384,33,45),(0x1368f35b3a3b912f93638,33,58),(0x47caa111a0f93900dd20,35,43),(0x5bdde5e335e2b0df50a4a,35,47),(0x22a999e228c9b835fd08e,35,52),(0x385199e30f601ea842ea4,35,54),(0x93037c246ad0fc525e9cc,36,56),(0x2e4d54445f67e88a64f0,38,45),(0xe9b025af2d618bf7b28f,39,53),(0xeaca5a27269d22d2f21,41,58),(0x221d3f9226786d5ad382,42,56),(0x2aacf1b51b526140182d,42,60),(0x1ad123734df52da5d7e,43,43),(0x147771fe429ba42ab635,43,45),(0x4cb892a3ca6eba570506,43,47),(0x5d6351768ad77831ecec,43,53),(0x47ded578c28d98bcf68a,43,54),(0x102a5448ce6a3a212f97,43,56),(0x5186b651aa2dff95a0aa,43,58),(0x358b06908a128c081639,43,61),(0xb27cb39bd738a475d6a8,45,46),(0x7a9505982ebeb9ff70176,45,56),(0x1602587e12a93207383ef,46,53),(0x7db7e1bf02a0c75b5c66,47,47),(0x21bdbae23079fe3a9263f,47,54),(0xa5db1de0cbdebaf1b2b7,47,56),(0x130e4da5059d732f8fe9f,47,61),(0x4d2100600bdcfd760d03b,48,51),(0x15b17818e949cd1d3877d,51,51),(0x2a38fc3d7f6954136c10a,51,61),(0x16588e77f2377393220d3,52,56),(0xa08d710f1e51b80abe33,52,59),(0x7f16c3e27484165ef856c,52,60),(0x45070b1805c515aabfb4,53,61),(0x33d58dc3863f24b7034b1,54,54),(0x189b1845871a9edf566e,55,61),(0xaaea94061c8a6d4923a4,56,58),(0x1c8c3727163b93e2ee303,57,61),(0x4c42630cb527dc091859a,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3941 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3941

namespace W113Vega13.C08.N3944
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3944
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3944.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1a2c69d1829545e1f0948a70,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0xae46a0216690b879a5ddf88,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x165c933b390d60965b819e60,0x110201010011,[.raw 2 0x35fddf5 30 0x3c3b193823350a3419330f2f032b14230a203a1d06150a10018719013902]⟩,⟨2,0x2dc72d4b28b69646ee70054,0x101201010001,[.raw 2 0x377ddfd 32 0x12d02233b1938323541341933032b282714230a1d061906163c14201001cd1b]⟩,⟨2,0xa6248cb258623ee4a2493b0,0x1101201010001,[.raw 2 0x177ddfd 25 0x53d193c0a3b0a3a05381e351e2d041d021804132d15012702]⟩,⟨2,0x5471c63c9e7108c47d0514,0x110101211000,[.raw 2 0x35ddd7f 16 0x137012f012e06013d013b012d022308]⟩,⟨2,0x45d2c2ebe9fb184aeb7d1cc,0x120101111000,[.raw 2 0x37dd57f 10 0x137012f012e06013d02]⟩,⟨2,0xa73c3d6c478ea0c7640e7d8,0x1101001012011,[.raw 2 0x177ddf5 6 0x13a02013702]⟩,⟨2,0x10433a094a350e7ff18036e0,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13c02013002]⟩,⟨2,0x2fc9d4898a7f23415a5850b4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13d02012c02]⟩,⟨2,0x1951ee9ac6b349e9b1904d24,0x1000120111100,[.raw 2 0x1fdf55f 11 0x193b012b01261907013002]⟩,⟨2,0x807e06781f6f18692312e5c,0x110011000211,[.raw 2 0x35f5ff5 6 0x13602013c02]⟩,⟨2,0x113deb905689211ebbb7e4f4,0x1010210101110,[.raw 2 0x1df7757 32 0x233b1938323541341933032b282714230a1d061906163c14201001cd1b012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3944.length) := [(0x5cc72e141830cbca2c61be,13,43),(0x1a51f5ecefdc04eee2ab0928,13,58),(0x19bf2e6ea13ce70b725bcc10,14,35),(0x7a0b2fa0f677827f76733ac,14,56),(0x49e653ea63588e1ac19e90,14,58),(0x41c497d9d739f7a75305390,15,43),(0x19387fc156e7f29bc0c0b528,15,59),(0x1a063e0a0b51731262b8504,16,43),(0xd5a8ff8bc9259fd447fe920,16,51),(0x17432aa7fc1b48b8779003f0,16,52),(0x150a9213bf79f6dd284efd40,16,58),(0x6219ca86971b16dac6fc137c,16,59),(0x1cbc5801bf0e3d0ae8e7cf4,18,43),(0x4777f54587c92e82d21b9f8,19,35),(0x11985ad09b6bfa76d5e511e,19,43),(0x2b9bf08268ee04c699d1ea20,19,58),(0x3551dfb95acf8d481e40cd54,20,45),(0x1db3198611c65cbcb5d63dac,20,59),(0x138aa6527e274d0b91f9e220,21,29),(0x16b62cbdb89755c149d58c2c,21,46),(0x811a93c52c01cb9ea766e52,22,51),(0x1b59daf591a983f5aa8edd08,22,56),(0x186b0a128ef8f50039b3f938,22,58),(0x2638fce84bad4247817f248c,22,59),(0xfb120a5c9ab8e12d6c19e90,24,24),(0x3cd6a560ce81915455a3abac,24,47),(0x129bdb736d442fa9ee3e9718,24,52),(0x219b9bc9bfd06bda0c4fa9c,24,53),(0x94e110ffe715049c96cce60,25,25),(0x6f2144360c6c0cc89ccc688,25,35),(0x3ba55c8dcdfede8f63059ca4,25,45),(0x38db8581db3b3c1278fb7ff4,25,57),(0x3cec6bb53c6f95ee60cd1f24,25,58),(0x12937f766e6c9850a2fd4074,25,61),(0x7207e313e6f1a0b1f4a0f6,26,43),(0x39c28f3ce465d363bed0b760,26,52),(0x5576dd4cef443ad4f273edb8,26,53),(0x2c1f4eda112b1a8e02ca51ec,26,58),(0x11ddcdc5f0e2d5b8911f67a8,27,52),(0x211884dcb64464af34c7000,28,43),(0x26e44956c63a6209c0e6d07a,28,51),(0x26478042dce0771b8a93d72,29,43),(0x9d350803b9b3a9b66dd7d91c,29,45),(0x1c86743c692de340139fcfba,29,51),(0x2069fe90459005a517d8ba70,29,59),(0x1fd664c18fd0f96388c0d6d8,29,61),(0x653d85482b0b3e6eee0e0280,31,35),(0xc7d97d1e03c03bffa7c664,31,43),(0xf9344fbfa030f4db6326eac,32,51),(0x1c8253b47e3ec6a8482a2298,32,53),(0x5ee5afcf1b67036d485b6310,32,59),(0x31ad15aaaf802e55795e8de8,33,56),(0x211bfed499e8c10d3ab4e09c,33,59),(0x174525944d439edad8926578,35,41),(0x4e48459392fc1d654cc4504,35,42),(0x2967585deaaa2210e80aec,40,43),(0x4c54c2f85bd2f54c80824db,41,51),(0x63486e0b381c3cbac636222,41,59),(0x606a30e996c893ea36a25dc,42,51),(0x3db879b51ab3e961e16bd58,42,56),(0x1ef5a12f61f3116fdcc0dfe,42,59),(0x45492e5fc2297c70352f8,43,43),(0xf9c1106f7cacadf2f3e8b9,43,44),(0xf98d27f3af03db7d0e4f58,43,58),(0x2105656437c760c47d81d0c6,44,44),(0x165e544214a955a16a3079266,45,47),(0x7d87a7f815c3a7aa69b515b4,45,55),(0x4e89ee3c8b01fb85596e14cc,50,53),(0x26132affd546af1eee1a9410,50,56),(0x55ad243b28737f03d9418c91,51,51),(0x9f44e6d3596a34e8f4b4c9c1,51,55),(0x3c1fb37d14a8f5c6be127e,52,56),(0x47ba38d18f6c4fac2724e926,52,61),(0x36df38cd22b379ca2efa1bbc,53,54),(0x4a08023415caa4bdbc758bf4,53,56),(0x1163bb6f949cf98a2ba210c2,56,59),(0x93aa56c0875d011afa555c12,58,58),(0x9ccf1cbc612e0e8c586bcac,58,61),(0x1176ce96cd7743f1259042afa,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3944 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3944

namespace W113Vega13.C08.N3945
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3945
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3945.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x7f5acc4087b9db636f3c68c,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0x192e05f11cdd213f7feb3986,0x110201010011,[.raw 2 0x35fddf5 30 0x3c3b193823350a3419330f2f032b14230a203a1d06150a10018719013902]⟩,⟨2,0x199e85d67addd1a7e5e4d9a2,0x101201010001,[.raw 2 0x377ddfd 32 0x12d02233b1938323541341933032b282714230a1d061906163c14201001cd1b]⟩,⟨2,0xd70eac40617a198f9dae2,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x14b6be3f19d54c11d0dfcaf6,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x188b82d4bd9b199c91ec1fb2,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13c02013002]⟩,⟨2,0x17490c0aab97a8afdc733f4,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13c02013602]⟩,⟨2,0x29ca0e6d4b6b8b57ab8dfae,0x101101010002,[.raw 2 0x375ddff 32 0x12d022d3b0f382d3532342333042b0f273c230621061d401608151c1001c31b]⟩,⟨2,0x858d1800619b9ec484637b2,0x1000120111100,[.raw 2 0x1fdf55f 11 0x193b012b01261907013002]⟩,⟨2,0x19af333b90149bdcf4707daa,0x100101211000,[.raw 2 0x37ddd7f 32 0x13d0219380e2b022a01290126058a220a1a1e1601821501821401820e05d517]⟩,⟨2,0x7d28f19056bf3e674707a,0x10210101100,[.raw 2 0x3df775f 23 0x137020f3b0a3a0538142d0a22061d0219020e280c1e13]⟩,⟨2,0x3011b7b3b7e35c31d9f3d5e,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x5c9401836f96885506075ee,0x110011000211,[.raw 2 0x35f5ff5 6 0x13602013c02]⟩,⟨2,0xe95ef08bcd8f280ab74a9fa,0x1011010200111,[.raw 2 0x1d77fd5 32 0x19380e2b022a01290126058a220a1a1e1601821501821401820e05d517013d02]⟩,⟨2,0x16af0def4d60c31145bf484,0x1010010101112,[.raw 2 0x1df7757 32 0x2d3b0f382d3532342333042b0f273c230621061d401608151c1001c31b012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3945.length) := [(0x6b7c0481653e6c6fb5b154,13,43),(0x331764692b57d8683144db0,13,51),(0x25b257269561158fe9c6f81a,13,58),(0x32e460a878cd0abc574a568,14,20),(0x26274529c10bb78867055188,14,52),(0x81491aa34c34c3fd4c9302,15,43),(0x279ceb3d5db6ed7efb80ef44,15,53),(0x3d80010f25c03c023128bf4,15,59),(0x15ac2d5cc38772ec117d45ae,15,61),(0x1910455af95a70d2f59225c,16,43),(0xfbf075d5c68680f0aeb112,16,50),(0x2343e0cbe294c5cd42742fce,16,51),(0x21e8bc276f7eb5c38efd22ec,16,52),(0x150e92968cf7935b695031a,16,58),(0x659de7e6db70311dbe013c6a,16,59),(0x1e520834d24335ce7639fe6,17,43),(0x116a0b4f63c119d258363960,17,52),(0x1d97a53097a9f0e5ce17002c,17,58),(0x4f15face5814496db7eb2900,17,61),(0x2777dc9b6d01dce7a02704,18,43),(0xa45f9d84ec6890556dcba88,18,46),(0x216a9a74ae0b6c81f67e9738,18,56),(0x258772ef6602d16c8f199e4,19,43),(0x106a8e68b345c35ebc99b17a,19,58),(0xb412b22e2a3b6fe960a7334,20,21),(0x7622c83851e873d631ad0e4,21,22),(0x75f6d0bc36c69600a1b18f8,22,22),(0x18e1ede99a59c8cbaf43c10,22,29),(0x1767c8fccf8a3fe7c56e5ad8,24,24),(0x2ab84f3a872be095e8badb54,24,52),(0xbb6cde0d6df9d0b97604bec,24,60),(0x65da7de1f7ec03fcf2cc46c,25,25),(0x342b6656cbfb6de55eb939a4,25,45),(0x26a1a3873ad6a7e4034bb7b4,25,48),(0x8d427a4236355334f3e5bc8,26,29),(0x2afff17fa52fb4247fe8fa0,26,43),(0x8e3c509e659151e8fdf56de,26,52),(0x227ff19063e2b88fc6d7dcc2,26,53),(0x1e5341957933b5659fa859c6,26,58),(0x6e8d082e7ab67eab746e38c,26,59),(0x95c89c751c49d87beb7fda8,27,29),(0x7c0e3bc4610135ce3aed91a,27,52),(0x1cef516da875db869a07186,28,43),(0x6890c68ce14a8c8b51aaab4,28,45),(0x7558fe4039b03051c4b8e1a,29,45),(0x7d6d20fa7b34a5eed38b4a,30,43),(0x1546148b156bee2202d4eac,30,53),(0x6c9c850be6c69947ea5b910,31,35),(0x1f456d8e849cbbc7b8efa86,31,43),(0xe09bc730f0a23343e9c15d0,31,46),(0x1012b886f0737923b04cd4da,31,56),(0x46055d94c3bd3cdd3d3ec072,31,61),(0x83f3a78ee1c70baf6b88630,32,33),(0x1546bdf30161251f2db3e486,32,50),(0x86ff847f477e1ae4c11f228,32,53),(0x55550d16c63c79564f669e38,32,59),(0x1d1aa55485bf5ac5989b620,33,33),(0x16a45ca298179526b9bfa80,33,43),(0xbece69c16c58cb2ee5db8a,33,50),(0xe6c9875945e606a2123b2e,33,56),(0x2d62e918301e001555757fc,35,40),(0x7c1955ae82d2be0e662fd1a,35,41),(0x2580a17730925fe674d30c2,38,45),(0x8c75e1326149b8b8b18e7b3,38,61),(0x28a55daa80a8b9017201f8,40,43),(0x3433bcb917ded7f6df962c6,40,45),(0x2fe859c6d803c62623e7549,41,51),(0x354a2b4d0af42addeb05e4d,42,51),(0x26d1664f9098e3fa4e594e9,42,52),(0x632e2ca8e375ae11a693541,42,56),(0x18345d4cf5c495a4766c1e,43,44),(0x103c2af4eb59af8180a90b07,47,54),(0x2a86a40fbb744497bcec50fe,50,50),(0xcebc4e8d139ecbb8ec3fac2,50,53),(0x4738cbc3d073afc3b06448bd,53,54),(0xf265990028a9ce9dcad3d24,58,58),(0xcec116919a144dbb72b4a1b,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3945 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3945

namespace W113Vega13.C08.N3946
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3946
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3946.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x35600,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0x2feb5,0x101201010001,[.raw 2 0x377ddfd 21 0x12d02193c19340531012b0221021916140c103c11]⟩,⟨2,0x31fc0,0x110201010011,[.raw 2 0x35fddf5 22 0x1963c019634062b01290a21781d3c1002c50f013902]⟩,⟨2,0x30c37,0x1001102111100,[.raw 2 0x1f5f55f 10 0x1390134012e06013c02]⟩,⟨2,4424,0x101101010002,[.raw 2 0x375ddff 19 0x12d020f3c14340533012b101602150a102d0f]⟩,⟨2,90819,0x110012000011,[.raw 2 0x35f7ff5 10 0x13c0201390134012e06]⟩,⟨2,85386,0x1010010101112,[.raw 2 0x1df7757 19 0xf3c14340533012b101602150a102d0f012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3946.length) := [(6066,0,0),(12152,0,1),(12457,0,2),(11956,0,3),(11483,0,4),(12383,0,5),(11850,0,6),(11365,0,7),(12437,0,8),(11679,0,9),(11831,0,10),(12831,0,11),(12380,0,12),(6184,1,1),(12223,1,2),(11616,1,3),(11725,1,4),(12148,1,5),(11670,1,6),(11737,1,7),(12190,1,8),(11803,1,9),(11863,1,10),(12395,1,11),(12240,1,12),(6328,2,2),(11883,2,3),(11575,2,4),(12257,2,5),(11587,2,6),(11293,2,7),(12230,2,8),(11450,2,9),(11960,2,10),(12824,2,11),(12200,2,12),(0x19331,2,29),(59236,2,43),(0x634cd,2,47),(0x345ca,2,52),(6225,3,3),(12312,3,4),(11758,3,5),(12310,3,6),(12260,3,7),(11739,3,8),(12085,3,9),(12279,3,10),(11633,3,11),(11643,3,12),(6086,4,4),(11947,4,5),(12487,4,6),(12473,4,7),(11952,4,8),(12492,4,9),(12032,4,10),(11488,4,11),(11950,4,12),(6050,5,5),(11665,5,6),(11626,5,7),(12082,5,8),(11690,5,9),(11883,5,10),(12370,5,11),(12102,5,12),(6191,6,6),(12535,6,7),(11641,6,8),(12329,6,9),(12223,6,10),(11287,6,11),(11624,6,12),(0x38d24,6,45),(6507,7,7),(11620,7,8),(12662,7,9),(12238,7,10),(10910,7,11),(11651,7,12),(6028,8,8),(11700,8,9),(11881,8,10),(12342,8,11),(12100,8,12),(6238,9,9),(12108,9,10),(11180,9,11),(11723,9,12),(0x16a54c,9,52),(6100,10,10),(11786,10,11),(11823,10,12),(0x5f866,10,58),(6610,11,11),(12345,11,12),(0x29b9c,11,43),(6069,12,12),(0x2b47cc,12,58),(0xa4897,13,35),(0x5843b,13,58),(61317,14,29),(19036,14,35),(0x3d8c5,14,52),(3352,15,43),(0x1cf94,15,58),(0x7a7bf,17,35),(3131,17,43),(0x18e52,17,52),(7365,17,53),(0x83e33,17,59),(24451,18,43),(0x38cfc,19,58),(0x6b117,20,35),(14886,20,58),(61678,21,58),(0x17c30f,22,35),(0x57c55,22,52),(0x5f0a3,22,56),(0x269a9,22,58),(0x556b3,22,60),(6322,23,43),(87484,24,35),(0x2ecf3,24,45),(0xec60f,24,53),(19653,24,58),(0x7e4c8,24,59),(0xb3db8,25,45),(56777,25,57),(6243,26,43),(0x40907,26,52),(51620,29,52),(0x3296d,29,54),(94544,29,56),(35,31,43),(0x4861d,32,32),(0xc37a3,32,45),(0x33f9b,32,47),(0x3a34c,32,53),(0x19f174,32,59),(0x4fa30,33,60),(0x17fe9a,34,52),(0x283a08,34,60),(0x19cef,35,38),(0x3fdc9,35,45),(0xe49c8,35,46),(0x3f3ba,35,50),(61053,35,56),(0x112ddc,36,60),(46066,38,45),(558,43,43),(7740,43,47),(6455,43,53),(19354,43,59),(0x2ca47a,45,46),(0x8dbf7,45,51),(0x72828,45,55),(0x1fe7e,45,56),(0x7af77,45,60),(0xc229e,46,52),(0x39b70,47,59),(0x2cb43,52,58),(0x113bd4,53,56),(79683,55,55),(0xab33e,55,60),(0x456d9,56,58),(0x81fa8,56,59),(0xb3c85,59,59),(0x17484b,59,60),(0x2ae0c4,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(65140,![2,1,3,-1,-2,1,-2,-3,1,-2,-1,4,1]),(71,![23,14,26,-14,-19,14,-23,-35,14,-25,-9,40,14]),(18443,![2,1,4,-2,0,-1,2,-2,-1,3,2,-3,0]),(1544,![8,-27,18,40,-1,-5,17,-12,-5,-14,19,11,-18])]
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
theorem conclusion : AffineWireTree.Solves t3946 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3946

namespace W113Vega13.C08.N3953
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3953
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3953.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x58b41ba0a64c5699b520e8e,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013902]⟩,⟨2,0x7bd012d25b11a09d9c30638,0x110201010001,[.raw 2 0x35fddfd 13 0x1940012b012619070139020104]⟩,⟨2,0xf1b9b82566f19ad8a325a,0x110101010002,[.raw 2 0x35dddff 13 0x1940012b01261907013f020304]⟩,⟨2,0x8120ac520a35052a2e4b40,0x112001010001,[.raw 2 0x35fddfd 8 0x13c020139020104]⟩,⟨2,0x6825618bd97d639f1e4dba0,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩,⟨2,0x6f395164b3039f358bcdd0,0x110101011002,[.raw 2 0x35ddd7f 10 0x13e0131012d06013f02]⟩,⟨2,0x3202bbad03fc18f52ca7da0,0x101201010001,[.raw 2 0x377ddfd 29 0x12d020a40053e053b05380f351e340a32012b1e2706191a1410105f19]⟩,⟨2,0x7736bf05a95d034f757e464,0x110201000011,[.raw 2 0x35fdff5 26 0x14002012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0xcbd78a7f7ca18f8bf5c260,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x168d9f7e131bf968e1777fc,0x110101001112,[.raw 2 0x35ddf57 12 0x1400203020206013b022204]⟩,⟨2,0x2ce7407a21ee0b0b9fc6342,0x110101211000,[.raw 2 0x35ddd7f 24 0x783e233c5f3a5f2f3c2c012901281420181401cd13013f02]⟩,⟨2,0x3f21d7cc4b79ebf4444385c,0x110021001011,[.raw 2 0x35fdf75 21 0x133020a3f053c0a3a0a3805350e180413020d1e11]⟩,⟨2,0xdd553a02b717e7e0e574b2,0x1101001210001,[.raw 2 0x177ddfd 10 0x13f013c012f06012702]⟩,⟨2,0x22517a9ceda8cf98503001e,0x1001120110100,[.raw 2 0x1f5f5df 21 0xa3f053c0a3a0a3805350e180413020d1e11013302]⟩,⟨2,0x132af1832521c76595b9f8,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13702013f012f012e06]⟩,⟨2,0x107fbc4ffa77f59571aeadc,0x20110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0xd690aadec77a1ddf31013e,0x1010010200111,[.raw 2 0x1df7fd5 12 0x13f013e013a020c08012c02]⟩,⟨2,0x7f966c63d08e79ab07a4300,0x120101000011,[.raw 2 0x37ddff5 21 0x14002053e053c053805350a230618021602140a11]⟩,⟨2,0x5eee915595c7ce2d71d0ab2,0x1001010110002,[.raw 2 0x1f775ff 12 0x13b02220401400203020206]⟩,⟨2,0x207525df979917aaaa75c3c,0x1100101211000,[.raw 2 0x17ddd7f 10 0x12f02013f013c012706]⟩,⟨2,0x1fe8eda9c71865a0a5f6862,0x11010200111,[.raw 2 0x3d77fd5 10 0x13f013c012706012f02]⟩,⟨2,0x341c8c328298ca5c1276f30,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x13b020104013a0132012c06]⟩,⟨2,0x5225ad495755dfa403ec2a,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x13b020127020b04]⟩,⟨2,0x9629ffe1d024d1e7481304,0x1001012010001,[.raw 2 0x1f77dfd 14 0x13b02014001390138022302030a]⟩,⟨2,0x117da4da29791ccaa4f328c,0x1010210101110,[.raw 2 0x1df7757 29 0xa40053e053b05380f351e340a32012b1e2706191a1410105f19012d02]⟩,⟨2,0x14bd366a59f5312b93e1ee,0x1000101211100,[.raw 2 0x1fddd5f 8 0x134020130022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3953.length) := [(0x81e5b8d7e539c52e4f8ed00,13,17),(0x3a520e2064d382a59cf4bd4,13,51),(0x653e7dc0f4c22754f8072c0,13,64),(0x153bacd97c9382561905e78,14,14),(0x4ec08ec0bbf9314e59acc14,14,21),(0x1772286f809fe481fb03a90,14,22),(0x1d3025bcbb86ce7ffdd59e0,14,25),(0x199d3e1500d1e27df6f6cc22,14,62),(0x1df80b4f7dcd877c52832f4,16,32),(0x53990aebe383a2548f3c188,16,50),(0xf145959918c65f9a0537200,16,53),(0xc7ad14b1bf1d235cd46bf82,16,62),(0x4efd1fdc4eca3d088bb665c,17,17),(0x548a0ee3e6cbf9e696b3844,17,32),(0x1132043991a823913a6a0f2,17,43),(0x8564cd1be04ee5457db4cb2,17,47),(0x6fe3c5cdc413ce935f39e6,17,52),(0x1019197b47fe38d3474c124,17,56),(0xfc44027afc480c0fcafc272,17,62),(0x870ab58978b06221e4e0ff8,18,56),(0x44d8a6bdbd88e4beb981680,18,60),(0x25ee2d98bed99b8d8d7b7a4,19,62),(0x852e07eba75724b97cefa06,20,58),(0x6fe3c5cdc413ce935f39e6,20,59),(0x1689128226048399f8fe76c,21,56),(0x478a62baff073d6ffa27018,22,53),(0x14e3bb80b192e6c9b318f60,22,56),(0x128ca6a4febe6d06ceff5c46,23,60),(0x9cfd5047bb4be5556853c50,24,24),(0x627d8620bc67f7628e7d3a,24,58),(0x174c6e226a1e4405f017a67c,24,59),(0x84c5fbd212ed3f0c6c267ac,25,59),(0x97865c81343ed232b6480d8,25,63),(0xf5687b23b4ab7657f016258,26,35),(0x6fe3c5cdc413ce935f39e6,27,59),(0xa0a5a44543758a2815da88a,27,64),(0x4cd011b5dadc21902f7fcfc,29,51),(0x105402a758102f01991b30d8,29,59),(0x475183494b7c93a6625388,31,53),(0x26dee75fbe11d8812352bb8,31,58),(0x12888bf8ad1627a5b2d8e48a,31,60),(0x8ca3e124cfcad959328de56,33,53),(0x70bfd0432a9e5767872794a,33,56),(0x970e63ab225d559b6f47e70,33,62),(0x2628f80db0e5f1395fd7ddc,35,40),(0x487e50644de430418550538,35,41),(0x46eaaae6a79b081ff053066,35,43),(0x4777b47fd67e2c25eaf58,38,52),(0x267930833326b5b515d8932,38,57),(0x353b7dd764e0e73767b7dea,38,64),(0xa5ca84d79cdcb12de20629,40,51),(0xbeef3eb9b9ea6e53bc8dc1,40,53),(0x44f4b005c392b08fee42da,41,59),(0x8833651ba2b136550988e8,41,64),(0x1897537949b3c2eeb975974,42,56),(0x8aa0fb031a8788cb1935fa,42,59),(0x43d7fb308ded0804b8f7ad,42,62),(0x29bde39a707d530e8c1478,42,64),(0xad3e364d5272dc608830c,43,43),(0x3049178ac615097f1485ff,43,45),(0x19b44c6da651baf1107148f,43,50),(0x17652bc10a891e311ea5e87,43,53),(0x311377aef46d17c62a82b34,43,60),(0x30ee52a3683ca2190d2492d,43,64),(0x20740c64998f8a53d5023979,48,51),(0xbed88980dade532ea0f1702,50,50)]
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
theorem conclusion : AffineWireTree.Solves t3953 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3953

namespace W113Vega13.C08.N3954
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3954
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3954.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,35839,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,56083,0x110201010001,[.raw 2 0x35fddfd 10 0x13c0224040139020104]⟩,⟨2,89391,0x110101011002,[.raw 2 0x35ddd7f 10 0x13e0131012d06013f02]⟩,⟨2,69293,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,53131,0x101201010001,[.raw 2 0x377ddfd 32 0x12d020a3e05382d3537340a32022b37271e240619021534141a103c0101be1b]⟩,⟨2,0x287b3,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0224040140020104]⟩,⟨2,54036,0x1001010121100,[.raw 2 0x1f7775f 34 0x1400203903e193a01c8381935082b072a062906a02401b41d0a190a130a10088119]⟩,⟨2,49408,0x1001010121110,[.raw 2 0x1f77757 10 0x140020104013c022404]⟩,⟨2,33388,0x1101021010011,[.raw 2 0x177ddf5 10 0x13b020b020106013702]⟩,⟨2,57131,0x1010010200111,[.raw 2 0x1df7fd5 12 0x13f013e013a020c08012c02]⟩,⟨2,4324,0x1001010101112,[.raw 2 0x1f77757 10 0x13f020304013c022404]⟩,⟨2,66049,0x10210101100,[.raw 2 0x3df775f 10 0x13702012d020c020106]⟩,⟨2,0x1b59c,0x110021001011,[.raw 2 0x35fdf75 21 0x133020a3f053c0a3a0a3805350e180413020d1e11]⟩,⟨2,28557,0x1100101211000,[.raw 2 0x17ddd7f 10 0x12f02013f013c012706]⟩,⟨2,61409,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩,⟨2,25162,0x1000120111100,[.raw 2 0x1fdf55f 8 0x140022404013002]⟩,⟨2,5419,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,33540,0x1001010120001,[.raw 2 0x1f777fd 10 0x13b0222040138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3954.length) := [(7746,0,0),(16253,0,1),(15342,0,2),(14377,0,3),(15896,0,4),(15329,0,5),(14495,0,6),(14049,0,7),(14853,0,8),(15071,0,9),(14825,0,10),(14668,0,11),(16034,0,12),(0x13b666,1,1),(14403,1,2),(14770,1,3),(15449,1,4),(13770,1,5),(14858,1,6),(15000,1,7),(14402,1,8),(14598,1,9),(15998,1,10),(15185,1,11),(15393,1,12),(0x271bc,1,14),(0x76f98,1,45),(0x9a9d9,1,63),(7258,2,2),(14839,2,3),(15394,2,4),(14645,2,5),(15385,2,6),(15001,2,7),(15115,2,8),(15175,2,9),(14827,2,10),(15120,2,11),(15486,2,12),(7054,3,3),(13923,3,4),(15398,3,5),(16670,3,6),(14634,3,7),(15886,3,8),(15528,3,9),(15884,3,10),(14819,3,11),(14711,3,12),(0x8f4a4,3,53),(7632,4,4),(14849,4,5),(14697,4,6),(13683,4,7),(14509,4,8),(14839,4,9),(16605,4,10),(14324,4,11),(15506,4,12),(7144,5,5),(15096,5,6),(15732,5,7),(14775,5,8),(14783,5,9),(15486,5,10),(15461,5,11),(14657,5,12),(7065,6,6),(16734,6,7),(14860,6,8),(14518,6,9),(14278,6,10),(16019,6,11),(13975,6,12),(7519,7,7),(15936,7,8),(15710,7,9),(15524,7,10),(14693,7,11),(14467,7,12),(7426,8,8),(14799,8,9),(15450,8,10),(15343,8,11),(14175,8,12),(7285,9,9),(15272,9,10),(15597,9,11),(14547,9,12),(6034,10,10),(15669,10,11),(16005,10,12),(7105,11,11),(14914,11,12),(0x898f7,11,51),(0x1eab90,11,52),(7698,12,12),(0xf8247,12,45),(0x962e6,12,62),(97625,14,63),(84799,16,51),(14807,16,56),(0x1910a,16,62),(5125,17,43),(16683,17,62),(77217,18,62),(0x1aa20,20,45),(0x70180,22,53),(0x91b09,29,53),(0x2f3a9,29,62),(0x3fcb3,34,59),(0x45f53,34,62),(0x112a19,35,36),(16976,35,43),(0x191dcd,35,45),(13170,35,47),(0x2689dd,35,51),(0x45d88,35,52),(0x40ca3,35,61),(0x1f1bd4,35,63),(0x57d51,36,56),(0x42691,36,60),(27336,43,57),(0x298f4,44,53),(0x267923,45,46),(0x6f1ba,45,47),(0x297ff,45,53),(0x1e620,45,59),(0x3afe3,45,62),(0xebc85,46,63),(13669,47,51),(0x43135,47,52),(0x1d852,47,56),(11423,47,59),(0x24997,47,62),(0x8c63f,47,64),(33013,48,53),(15213,50,56),(0x8b734,50,62),(0xd381a,51,53),(0x150036,51,56),(0x43113,51,58),(0x58355,51,60),(0x5caea,51,64),(0x8f934,52,56),(0x10706d,52,60),(0x5b348,53,55),(0x4d072,53,62),(0xb523c,53,63),(0x4fbfc,56,61),(0xe684b,56,63),(0x5f525,59,61),(0x109830,59,63),(0xb4d39,60,62),(0x13a8a1,63,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(82,![1,4,2,23,23,-6,-38,27,-6,-17,-40,36,0]),(452,![37,15,2,-27,40,-14,-30,-38,-20,-7,10,-11,37]),(237,![15,-23,6,11,-12,-20,-18,12,-23,-17,40,3,-21]),(1787,![3,-7,-7,40,18,-5,-14,24,-8,3,-36,-3,2]),(738,![3,-34,12,15,-36,21,-21,13,2,-37,9,40,-21]),(1641,![21,12,8,-7,-1,7,-5,-7,-22,-13,-10,16,40]),(46968,![4,0,0,-2,-1,-1,-3,2,-3,3,1,-2,-3]),(2632,![15,-40,-24,-11,9,-24,13,0,1,-2,3,7,12])]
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
theorem conclusion : AffineWireTree.Solves t3954 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3954

namespace W113Vega13.C08.N3955
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3955
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3955.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,21761,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,33200,0x110201010001,[.raw 2 0x35fddfd 13 0x193f012b012a19070139020104]⟩,⟨2,0x29bb4,0x120101011000,[.raw 2 0x37ddd7f 32 0x13f0219380e2b022a01290126058a220a1a1e1601821501821401820e05d517]⟩,⟨2,35835,0x110101021000,[.raw 2 0x35ddf7f 21 0x13f021938012b012a3222141a0a190a180a0e4b11]⟩,⟨2,12299,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,38132,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013702]⟩,⟨2,0x1ba29,0x101201010001,[.raw 2 0x377ddfd 32 0x12d020a3e05382d3537340a32022b37271e240619021534141a103c0101be1b]⟩,⟨2,59976,0x101101010002,[.raw 2 0x375ddff 27 0x12d02053a05360a3514340a33012b0a240a23141608101e013717]⟩,⟨2,32533,0x1001010101112,[.raw 2 0x1f77757 13 0x13d020104193f012b012a1907]⟩,⟨2,32846,0x1001010120001,[.raw 2 0x1f777fd 10 0x13b0222040138020304]⟩,⟨2,78350,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13702012d0223020c020108]⟩,⟨2,79177,0x110021000111,[.raw 2 0x35fdfd5 14 0x13602013f013b0139022202010a]⟩,⟨2,55841,0x110021001011,[.raw 2 0x35fdf75 19 0x13302053b053a05380a2206180213020e0f0f]⟩,⟨2,66639,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩,⟨2,70265,0x1001120111000,[.raw 2 0x1f5f57f 14 0x13f013b0139022202010a013602]⟩,⟨2,62886,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,14715,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,6332,0x11010200111,[.raw 2 0x3d77fd5 12 0x13d013a012e020108012f02]⟩,⟨2,15088,0x1110020001111,[.raw 2 0x15fff55 12 0x13202013b013a012c020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3955.length) := [(1672,0,0),(2998,0,1),(3398,0,2),(3523,0,3),(4065,0,4),(4360,0,5),(3137,0,6),(3999,0,7),(4101,0,8),(4290,0,9),(2387,0,10),(2832,0,11),(3524,0,12),(1711,1,1),(3722,1,2),(3666,1,3),(3912,1,4),(4257,1,5),(3595,1,6),(3411,1,7),(4278,1,8),(3604,1,9),(2897,1,10),(3344,1,11),(4108,1,12),(0x6802d,1,14),(25552,1,25),(11462,1,43),(0x104ef5,1,47),(0xb7b87,1,54),(0x75c4b,1,56),(0xed9dd,1,59),(0x13d6c4,1,62),(1326,2,2),(3835,2,3),(3513,2,4),(3374,2,5),(3519,2,6),(4423,2,7),(3153,2,8),(4068,2,9),(4001,2,10),(3340,2,11),(3022,2,12),(2291,3,3),(3498,3,4),(2629,3,5),(3004,3,6),(3496,3,7),(3924,3,8),(2571,3,9),(4686,3,10),(4167,3,11),(3387,3,12),(0x18707,3,63),(1891,4,4),(3835,4,5),(3420,4,6),(3450,4,7),(3144,4,8),(3467,4,9),(3462,4,10),(3827,4,11),(3801,4,12),(2546,5,5),(4013,5,6),(3257,5,7),(2503,5,8),(4666,5,9),(2227,5,10),(4038,5,11),(4222,5,12),(2203,6,6),(3656,6,7),(3772,6,8),(3813,6,9),(3430,6,10),(3095,6,11),(3851,6,12),(1542,7,7),(3872,7,8),(3295,7,9),(3630,7,10),(3877,7,11),(3835,7,12),(1370,8,8),(3215,8,9),(4914,8,10),(4309,8,11),(3471,8,12),(1985,9,9),(2677,9,10),(3852,9,11),(3592,9,12),(2572,10,10),(3099,10,11),(2885,10,12),(1807,11,11),(3486,11,12),(0x2a5c9b,11,52),(0x2158a9,11,62),(2369,12,12),(16588,12,43),(0x110b07,12,52),(34517,14,45),(0x41097,14,51),(9182,16,63),(74748,17,47),(90656,21,45),(3841,24,43),(0x468b0,25,45),(0x4b613,29,45),(15056,34,43),(0x290058,34,51),(0xa8cbf,34,52),(0x1defc,34,59),(15032,35,43),(0x150bfa,35,51),(0x355a2,35,52),(0x118235,35,54),(0x1dd1a2,35,57),(0x107554,36,63),(24128,43,44),(27382,43,47),(34683,43,57),(7178,43,59),(16497,43,63),(0x686b6,45,45),(0x57287,45,53),(0x5311f,45,59),(0x7725f,45,60),(0xc67e5,45,62),(73510,46,51),(0xdcc5f,46,52),(13785,47,56),(22006,47,59),(0x24edb,48,51),(16852,50,53),(0x3a9f9,50,59),(0x8d6b4,50,63),(0x6e822,51,53),(0xaa905,51,56),(0x43217,51,58),(80852,52,60),(0x5d8a6,52,63),(78672,53,53),(46499,53,62),(0x140a44,55,63),(75490,56,62),(0xa69b4,59,61),(0x8dd0d,59,62),(0x24822,61,63),(0x5fd51,62,63),(8219,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(7647,![0,0,0,3,3,0,-4,2,-1,-1,-3,3,-1]),(1022,![13,0,40,-13,-19,11,3,-24,13,-26,-4,34,5]),(6,![22,0,18,13,35,-31,1,-40,-14,16,-1,-9,29]),(583,![40,0,-3,-15,-18,-21,-1,17,-26,8,7,10,-13]),(356,![11,0,0,-24,9,40,3,-7,-15,29,-37,-4,-2]),(1587,![15,1,-1,29,20,-3,-40,-6,-2,-5,-12,19,3]),(791,![6,-1,-19,4,28,-19,2,1,-15,12,2,-40,15]),(430,![11,15,-7,-16,1,22,10,0,-5,1,-33,9,40]),(2066,![39,18,-10,-11,-18,-23,6,11,-40,0,21,22,-5])]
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
theorem conclusion : AffineWireTree.Solves t3955 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3955

namespace W113Vega13.C08.N3957
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3957
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3957.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x77360c5e39b6939bf50,0x1121001011001,[.raw 2 0x177dd7d 12 0x13c020c020306013a020104]⟩,⟨2,0x31104c513944ddcad25c,0x110201010001,[.raw 2 0x35fddfd 10 0x13c0224040139020104]⟩,⟨2,0x350b86fcc05edafbbb94,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x12c071ef11dca3f4c114,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0x253634d6a9d3bae0efb0,0x101101010002,[.raw 2 0x375ddff 19 0x12d020f3f14340533012b101602150a102d0f]⟩,⟨2,0xa2a3e2a84aadd263f670,0x101201010001,[.raw 2 0x377ddfd 21 0x12d02193f19340531012b0221021916140c103c11]⟩,⟨2,0x3491ffd943c521054d90,0x110201010011,[.raw 2 0x35fddf5 22 0x1963f019634062b01290a21781d3c1002c50f013902]⟩,⟨2,0x79420e2af21572ef690,0x1001120111100,[.raw 2 0x1f5f55f 26 0x12a02290128022614210a1f1e1a66180a140a11029815013f02]⟩,⟨2,0x1db1d91393ad1558fbd8,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013902]⟩,⟨2,0x3ff9bd024db9fb77bb4,0x112001011011,[.raw 2 0x35fdd75 8 0x12e020304013e02]⟩,⟨2,0x451945d1fd9dec5769f8,0x110101010210,[.raw 2 0x35dddf7 6 0x13802013d02]⟩,⟨2,0x98d424e78ffafaedadc,0x1110020001111,[.raw 2 0x15fff55 12 0x13202013b013a012c020108]⟩,⟨2,0x2fc732392183b3a6a14,0x20110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0x867af543fd38577de1d8,0x110012000011,[.raw 2 0x35f7ff5 10 0x13f0201390134012e06]⟩,⟨2,0x56d63728d99ec852fe48,0x110021000011,[.raw 2 0x35fdff5 26 0x13f02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0xb0c4cb79f524fcf2186c,0x1001010101102,[.raw 2 0x1f7775f 22 0x13d0201963f019634062b01290a21781d3c1002c50f]⟩,⟨2,0x351a08c604dc70d75fa8,0x1100101211000,[.raw 2 0x17ddd7f 12 0x12f02013d013a012e020108]⟩,⟨2,0x5800623adefad6fdc,0x1010010101112,[.raw 2 0x1df7757 19 0xf3f14340533012b101602150a102d0f012d02]⟩,⟨2,0xe13b4c2a5a1c51e7bb8,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,0x1d4b0608ec11ce441a6c,0x11010200111,[.raw 2 0x3d77fd5 12 0x13d013a012e020108012f02]⟩,⟨2,0x86717200a0551987f38,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13b02220401390138013306]⟩,⟨2,0x7b5ced2c4d17a9816c8,0x1001010101201,[.raw 2 0x1f7777d 6 0x13d02013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3957.length) := [(0x3c047e1b46c1c495aca8,1,14),(0x37527e2e5481dbfd46a4c,11,52),(0x584608f4dcaf257c27dc,13,63),(0x2f0c3652e219944dcd0,14,14),(0x153230a756d2cf556380,14,19),(0x8bfbdd7482ee13a5036c,14,52),(0x8f089d56e151ff33feb4,15,52),(0x1ace629fd01ffddb3a9e4,15,63),(0x1068f30a00d58558b5c,16,43),(0x10018f059f4b0c5fa2020,16,47),(0x3aa07adf33e8746728c8,16,62),(0x296d5197df4c7bdfa8,17,17),(0x8658fa1a0ff8bff0bc4,17,43),(0x2d5562e0e4b5c67bf454,17,45),(0xad109b2a176e3b8f2ca0,17,47),(0x6d64c6d3579f5ff8b188,17,50),(0x178ccf609614c61d96700,17,52),(0x43ee8d8e3b89165802a4,18,45),(0x581fddbfcf5bdf8f4718,18,60),(0x7d3d2d25814be3f08fa8,19,45),(0x1b1814f9b230332ebf2a4,19,46),(0xb7d88e741fa1f2c1eb4c,19,63),(0x466ab2c56e0bbd13c2c4,20,59),(0xc5fa51d3af201e4ae18c,20,62),(0x95573343f423fd8aa600,22,59),(0x1118048fcc4e888cf9a00,22,60),(0x4152ca5935e6c4281f20,22,61),(0x264b6e6f784feea76d56,24,43),(0x45a15cbbae01f9902510,24,47),(0x26bb5f3206ee013d3344,24,51),(0x4a6b5f04b1728bac5468,24,52),(0x184dc8f33fe56af9f2084,24,57),(0x12834ae499b8817527c0,25,45),(0x39486b8640349c8a8138,25,51),(0xb7373d2b248c759bae60,25,59),(0x185f2f0abe8e3ce7e5a20,26,35),(0x5617c5b5dff82f799104,27,63),(0x4d8e72e9e4e764f608ec,29,45),(0x1e3c5d294506189275158,29,59),(0x43852c140333cdd595b4,29,60),(0x171c424d8ca2a48d630,31,43),(0x124f9c4f0aa798939b34,31,47),(0x171352a6a935a769b9de4,31,63),(0x5ebc47ed6fd0dbaaf4,32,43),(0x7aa1fc4d73fd5f810128,33,35),(0x2e88a5e71382ba88d3b4,33,53),(0x86bb2db102d7834f7954,33,63),(0x1721c639837fd415b20b4,35,50),(0x68036acf2adc5a69ed63c,35,61),(0x404a99539ec3f0a5e5e,38,52),(0x1d8ed8cd98a91e7e895e,38,63),(0x9d80b297f7926513b6a,41,63),(0x3c777da1993976330c09,43,45),(0x8f5e5f9a2167c3ac281,43,47),(0x2a5830296b3b9c00fc70,43,50),(0xe9401796e34e2d4a63c,43,53),(0x583c6dede5af118480f,43,56),(0x94a8bd01b05b4dd11d2,43,62),(0x19a3f89cc6fc7cf90c2f,43,63),(0x336d23831a96aa49f19c8,45,60),(0x57234791cbd77acd37b6,47,50),(0x21388d5a65a382bde9f22,50,50),(0x4603b6f175bf5fedf16c,50,52),(0x1638ba4a0b29e7ce91f8,50,56),(0x931aef6b62790e47b24,51,61),(0x5b858eda29dab610c214,52,56),(0x65d4487826bd4e4e0b6,55,57),(0x40f936d29d0d0c2ff9d2,55,62),(0x1f9a56716c674e872636,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3957 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3957

namespace W113Vega13.C08.N3959
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3959
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3959.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,47765,0x110201010001,[.raw 2 0x35fddfd 35 0x4bf4004bf3a04bf35182b012a012901280126142101e62003cc1d0def170139020104]⟩,⟨2,63079,0x110201010011,[.raw 2 0x35fddf5 34 0x4b3837354b345533062b01f0246e23018a1d04190415041326104601039a1b013902]⟩,⟨2,0x1e9e5,0x110101010002,[.raw 2 0x35dddff 35 0x4bf4004bf3a04bf35182b012a012901280126142101e62003cc1d0def17013d020104]⟩,⟨2,0x191fb,0x101201010001,[.raw 2 0x377ddfd 30 0x12d02053823352d340a33022b23270a2402190215281416103c01018c19]⟩,⟨2,9965,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013702]⟩,⟨2,72621,0x1101021010011,[.raw 2 0x177ddf5 10 0x13b020b020106013702]⟩,⟨2,15356,0x110012001011,[.raw 2 0x35f7f75 10 0x13302013e0134012e06]⟩,⟨2,52348,0x110101021110,[.raw 2 0x35ddf57 10 0x138020304013b022204]⟩,⟨2,50887,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13702012d0223020c020108]⟩,⟨2,27407,0x10210101100,[.raw 2 0x3df775f 10 0x13702012d020c020106]⟩,⟨2,0x23ea6,0x1001010101112,[.raw 2 0x1f77757 35 0x13d02010404bf4004bf3a04bf35182b012a012901280126142101e62003cc1d0def17]⟩,⟨2,5605,0x1110020001111,[.raw 2 0x15fff55 12 0x13202013b013a012c020108]⟩,⟨2,83660,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13f02013002]⟩,⟨2,87189,0x110011000211,[.raw 2 0x35f5ff5 6 0x13602013f02]⟩,⟨2,54612,0x112011000011,[.raw 2 0x35f5ff5 6 0x13002013f02]⟩,⟨2,54076,0x1100101211000,[.raw 2 0x17ddd7f 12 0x12f02013d013a012e020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3959.length) := [(230,0,0),(887,0,1),(1042,0,2),(2084,0,3),(1414,0,4),(2138,0,5),(1543,0,6),(1667,0,7),(2210,0,8),(1463,0,9),(1242,0,10),(1159,0,11),(255,0,12),(132,1,1),(1143,1,2),(1801,1,3),(1291,1,4),(1942,1,5),(1908,1,6),(1100,1,7),(1614,1,8),(1236,1,9),(1519,1,10),(2006,1,11),(734,1,12),(0x107812,1,14),(0x784309,1,35),(0x260fb6,1,45),(0x4d57c,1,53),(0x493442,1,56),(0x20e20a,1,59),(0xa68fa,1,60),(1283,2,2),(1876,2,3),(524,2,4),(1215,2,5),(931,2,6),(1775,2,7),(1865,2,8),(667,2,9),(1850,2,10),(1421,2,11),(1653,2,12),(472,3,3),(1454,3,4),(973,3,5),(1055,3,6),(1227,3,7),(1041,3,8),(1033,3,9),(1478,3,10),(1679,3,11),(2125,3,12),(1290,4,4),(2223,4,5),(2019,4,6),(407,4,7),(1429,4,8),(1509,4,9),(906,4,10),(1899,4,11),(451,4,12),(701,5,5),(1784,5,6),(375,5,7),(726,5,8),(1466,5,9),(1226,5,10),(2022,5,11),(1804,5,12),(958,6,6),(562,6,7),(1078,6,8),(1584,6,9),(1225,6,10),(1970,6,11),(1332,6,12),(1536,7,7),(1405,7,8),(1664,7,9),(1707,7,10),(248,7,11),(2180,7,12),(427,8,8),(1358,8,9),(1474,8,10),(1318,8,11),(2378,8,12),(905,9,9),(1303,9,10),(1230,9,11),(1108,9,12),(821,10,10),(1321,10,11),(1735,10,12),(1131,11,11),(1168,11,12),(3491,11,43),(0x1c5b8a,11,52),(0xd6883,11,64),(261,12,12),(0x73209,12,51),(55546,14,35),(0x5d159,17,35),(7630,17,43),(0x2f3f7,22,51),(1080,24,43),(0x1990b,24,62),(0x4a160,24,64),(0x6d4e9,29,45),(0x4a108,29,51),(0x61591,29,53),(0x2b4c8,33,51),(0x7aa32,34,51),(0x84c00,34,53),(30092,34,56),(0x29c58,34,62),(0xad82f,35,35),(0x1a7f33,35,45),(0x2457fb,35,50),(0x20d110,35,51),(0x3f9f8,35,54),(0x244ec4,35,59),(0x1b7cac,35,61),(0x19a0cf,35,62),(68914,35,64),(8448,42,51),(485,43,43),(30571,43,45),(6049,43,50),(32489,43,51),(13070,43,56),(23699,43,62),(0x2ff1e,44,52),(0x27c2c,44,62),(0x3c6b7,45,45),(0x130343,45,46),(0x539f4,45,52),(0x12dcb9,45,53),(0x28554,45,54),(50875,47,50),(0x44b7f,47,61),(983,47,63),(28247,47,64),(0x44ad4,50,51),(0x1714dd,51,53),(0xf8607,51,56),(0x98476,51,63),(0x1c1f8,53,53),(97789,53,64),(0x464ff,56,61),(0x13d28b,56,62),(0x116fee,56,64),(0x26218,59,59),(0x9370b,59,61),(0x324c6,59,63),(0xab00f,59,64),(0xc2c9a,60,62),(0x53276,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(305,![24,1,-12,-40,5,-8,-11,4,-8,-4,-2,5,7]),(152,![4,-40,-4,3,-3,-3,3,3,-3,-3,3,4,-5]),(1631,![14,4,-6,40,13,4,-28,13,2,3,-38,9,-2]),(74678,![1,-1,-4,-2,1,0,0,2,-1,3,-1,-2,-1]),(1361,![8,-8,-40,-21,7,-3,4,21,-6,27,-9,-19,-9]),(699,![38,15,10,-17,16,-25,-7,-12,-30,4,-3,0,40]),(2069,![1,14,-20,-3,30,22,24,-40,-8,3,-10,26,-15])]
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
theorem conclusion : AffineWireTree.Solves t3959 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3959

namespace W113Vega13.C08.N3960
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3960.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x1605a14d0f2024edc864,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0x8a8045cf780f592a7190,0x120101010001,[.raw 2 0x37dddfd 12 0x13c0224040140020c020306]⟩,⟨2,0x14c93eb815eacaa81e6c,0x110201010011,[.raw 2 0x35fddf5 34 0x4b3837354b345533062b01f0246e23018a1d04190415041326104601039a1b013902]⟩,⟨2,0x3148ba6c924709138e08,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x60638b0ce262c5210bf4,0x1210010001111,[.raw 2 0x1df7f55 10 0x132020140012f012d06]⟩,⟨2,0x332ff8bddc00804e8024,0x101201010001,[.raw 2 0x377ddfd 30 0x12d02053823352d340a33022b23270a2402190215281416103c01018c19]⟩,⟨2,0xa85a09a02ced775db86,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0x6894bc065325d16676a,0x112001010001,[.raw 2 0x35fddfd 8 0x13c020139020104]⟩,⟨2,0x2c74bc9e0843d7a342be,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013902]⟩,⟨2,0x5c64aa18c49bd0a9c0e,0x110101010210,[.raw 2 0x35dddf7 6 0x13802013d02]⟩,⟨2,0x2dfe124770dba0adb908,0x110101021110,[.raw 2 0x35ddf57 10 0x138020304013b022204]⟩,⟨2,0xd9a3660e55500b166aa,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13702012d0223020c020108]⟩,⟨2,0x3992893a328634c43afc,0x20110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0x15fc75c2f504908d6cd6,0x1001010101102,[.raw 2 0x1f7775f 34 0x13d024b3837354b345533062b01f0246e23018a1d04190415041326104601039a1b]⟩,⟨2,0x2fd39bb8771e649e6b2c,0x1001010101112,[.raw 2 0x1f77757 10 0x13d020104013c022404]⟩,⟨2,0xe8809894c9548a6976e,0x1101021010001,[.raw 2 0x177ddfd 8 0x13b020b04012702]⟩,⟨2,0xf432d204540d6be8538,0x1101021010011,[.raw 2 0x177ddf5 10 0x13b020b020106013702]⟩,⟨2,0x4dfc226bb92cee5f9fea,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13f02013002]⟩,⟨2,0xec2ab550447fba0d084,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13f02013602]⟩,⟨2,0x46cbf6f48ef97f5dec82,0x1010010201111,[.raw 2 0x1df7f55 31 0x54005360a3514340a33012b14240a2314160810140137170140012f012d06]⟩,⟨2,0x62e650d6b158ead8a8be,0x1200101111000,[.raw 2 0x1fdd57f 10 0x12f0201400132012d06]⟩,⟨2,0x53cb395406e32518be7c,0x110011000211,[.raw 2 0x35f5ff5 6 0x13602013f02]⟩,⟨2,0x1c2d45c65f2d89d1656c,0x112011000011,[.raw 2 0x35f5ff5 6 0x13002013f02]⟩,⟨2,0x1c1c68d76080bd15f484,0x1001010120001,[.raw 2 0x1f777fd 10 0x13b0222040138020304]⟩,⟨2,0xe55e14246225ad9a78e,0x1001010101201,[.raw 2 0x1f7777d 6 0x13d02013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3960.length) := [(0x4ef7a93c711d7c9af4e94,1,14),(0x60b6e26b01290fb36386,1,42),(0xd5bea4d1337bbb619b0,13,43),(0xaf6ea5a0eb56bf9a9faa,14,53),(0xb0cebca502ea1d781388,14,59),(0x16affe98ec63fb8708e,15,43),(0x9c7bafd0ba1e0b86166e,15,51),(0x17e0192e93331614bd6c,16,43),(0xca436727ab4dd1e4e456,16,47),(0xd1a2f8268af992890530,16,52),(0xead643dd206362983488,17,35),(0x158700d1d8ae6c1bdc,17,43),(0x17a9b6a248cf91a84f9c2,17,47),(0x18936f70c3feb9ff7e4c,17,63),(0xfb7e2d0676ec9fe8576,18,43),(0x3605bd212c353151bd44,18,47),(0xd06c844b1126c8aacd3e,18,64),(0xd895df9b79c31fd74ca4,19,47),(0xb71fb0f4df7ad57a1c9e,19,59),(0xc0d183d715ec211cfca8,20,51),(0x1871b1cd0ca1576646ea,20,62),(0x290e3f6bf19964a7c296,21,51),(0x3658a37ec72fd2996b26,22,51),(0x9fe5dffb8990dc654584,22,53),(0x534418036b2270daeb10,22,59),(0x1f14d832e6d8f032e850,22,64),(0xe1b996ea2ee56dc2108,24,43),(0x4db8cdc58c4c031bb4d8,24,52),(0x40e5ad39a2916f5e6450,24,61),(0x93bf69cc103a33d07f4e,24,62),(0x1b06c50778af7f6593b0c,24,63),(0x1128063b46f3fedfb1aa,25,43),(0x591b0b4690fed65c1b2,29,56),(0x9bbbef4f19db4ca448e,29,59),(0x283c1a259220cacc880,31,43),(0xb36b0be982de42efea04,31,47),(0xa55b26ecdcc32a991af4,31,64),(0x4499c9f14ae311c4a472,33,53),(0x151f2b5bd2a46fc9b6aa6,33,56),(0x659fc549e0cb338b4748,33,64),(0x1a4707d08eb06762028e,38,51),(0x5f1add911a8313ba74a,38,52),(0x1c9a42868c136a11e525,40,51),(0xb8debdd24a10af083e0,41,51),(0x979e9f5fcac84d86fbd,42,47),(0x1438663aed22601272b4,42,51),(0x1c54b46449277bcac4be,42,64),(0x950fea1d82639f5a12,43,43),(0x2659c421ddf9638a5c64,43,45),(0x181a105754533b90de37,43,47),(0x37d93bd2ccc3dbfabd6b,43,51),(0x131caeb89de2de4e3829,43,53),(0xf03bccafbe453f0b1c56,45,46),(0x2950db8bb3e0d4874f67e,45,56),(0x1000383878965912e3ef4,45,59),(0x4155c68352bac16bb3d8d,45,60),(0x878733280f84c05a9f1a,45,64),(0x295ef95d89a7641b13b7,47,61),(0x1362864c6c830301939db,47,62),(0x2e24ea68fea1e34fc6bd2,50,50),(0x19bd749874caa50c62aa0,50,52),(0xc0404364aff2df8af464,51,53),(0xe3810d4c8450bb45e4a4,52,53),(0x10961850fe3b60b03f9e4,55,58),(0x75e0ad1562ff8e7ece21,58,58),(0xc5a00f57bdfc0a204bc6,59,59),(0x4e1686e14198ba6276a7,61,64)]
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
theorem conclusion : AffineWireTree.Solves t3960 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3960

namespace W113Vega13.C08.N3961
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3961
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3961.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x124f045124772750e62f00,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0x290ad8ad76a44499214f0e,0x201101110000,[.raw 2 0x3f5d5ff 12 0x13d0139012d022308013202]⟩,⟨2,0x1c4b4b3ad505afa02f658c,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0x6e7c6c67904c627f0c2fda,0x120101010010,[.raw 2 0x37dddf7 33 0x13d0201c83c02933901c837029335112b032a09261e1f1e1c03a4166e1107cf17]⟩,⟨2,0x26b7e514b707e05789102e,0x101101010002,[.raw 2 0x375ddff 27 0x12d02053a05360a3514340a33012b0a240a23141608101e013717]⟩,⟨2,0x5ce6bd497615f0941a27d2,0x101201010001,[.raw 2 0x377ddfd 30 0x12d02143d143528340f32012b23271e24021f0819081620141210018719]⟩,⟨2,0x374de091d4597b54ea5a4,0x1101201011001,[.raw 2 0x177dd7d 12 0x12d020c020306013a020104]⟩,⟨2,0x36b92e84b48c632111a118,0x1210010001111,[.raw 2 0x1df7f55 12 0x13202013d0139012d022308]⟩,⟨2,0x15adb53d5a262e022f16c0,0x110101021010,[.raw 2 0x35ddf77 23 0x13d0203040d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x576ff618e84b31e00e6c00,0x1010010201111,[.raw 2 0x1df7f55 33 0x53a05360a3514340a33012b0a240a23141608101e013717013d0139012d022308]⟩,⟨2,0x28a245a8bb114764b82114,0x110021000111,[.raw 2 0x35fdfd5 14 0x13602013d013b0139022202030a]⟩,⟨2,0x3e7cc38b5df34225ea1f88,0x110021001011,[.raw 2 0x35fdf75 23 0x13302323d193a022b022a32220a193c180a11140e7d13]⟩,⟨2,0x388d98db6694ba1ffe0048,0x110201010001,[.raw 2 0x35fddfd 10 0x13c0224040139020104]⟩,⟨2,0xe6f1bab2508218b039b88,0x1001010120001,[.raw 2 0x1f777fd 10 0x13b0222040138020304]⟩,⟨2,0xedd145365c68393a625a2,0x1021010101101,[.raw 2 0x1f7775d 33 0x1c83c02933901c837029335112b032a09261e1f1e1c03a4166e1107cf17013d02]⟩,⟨2,0x5ffb7d377a94bfc0d47264,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13b02220401390138013306]⟩,⟨2,0x149a8236dde7ca3373140c,0x1001120111000,[.raw 2 0x1f5f57f 14 0x13d013b0139022202030a013602]⟩,⟨2,0x25fa391e34d9409eae3644,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3961.length) := [(0x3b3c24d7708f4fdb8c079ec,1,14),(0x1236055c71656f8f058d1c,1,42),(0x1cbb998e640862eaa7d5d8,1,43),(0xe3ccc269ea9044eb387902,11,52),(0x17967d128feeba0a2b087e,12,43),(0xf0d0f7d4acef73a36ee0c,14,25),(0x191595e8090e870410ff6,14,42),(0x2a10b24aa69b3fc5287fc,16,35),(0x1090ddc9e926980e493f712,16,47),(0x1353779b4425c0b09fb786,16,50),(0x85d7df960f42d1befbeaf4,16,51),(0x6c3c7e543d99cf138b8b18,16,52),(0x10792d4f462dae5ebc78e40,17,35),(0xa46b5da224a8b0858a0f6c,17,52),(0xd50acbdd78141972019284,18,59),(0x593c49b2c131597c50cc60,18,61),(0xba36ff3b256489043481c0,19,35),(0x40dff21d382ea8462d3c48,19,53),(0x596d41ca07cd84283b922e,19,54),(0x6160f83fa76f61aec0ee70,19,59),(0x42bdcdd7d1b09fd9e28910,20,51),(0x5e2850705d2765721f7734,20,58),(0xc1ed9498ff211d14a7bdc,20,59),(0x11cc6f4defcec1aa901319a,22,59),(0xb2a28d10855e04c65ede4e,22,60),(0x737a0354e935d9750e052,22,61),(0x17e5a27178ec391e303996,23,61),(0x50cbb1a7c353031204d890,24,47),(0x8f8a499f556032ece26940,24,52),(0xccd7b37bfc01024dbdf2f6,24,57),(0x7c9748411dc27087f09c70,26,35),(0x3530f951d320e97dcd233a,26,53),(0xbc28cf64a32904d3f352f6,26,61),(0x6e89da561825213ee91676,29,45),(0x2f0f8e924ab697c8a406b2,29,59),(0xc570319f0b9d66f0d534ee,30,61),(0x1cae183d29e314b74fb0516,31,53),(0x2cf428724471f7de99a0dc,31,61),(0x25a5d99c88436e550e332a,32,44),(0x5cba72a2a1b29394af4454,32,45),(0x1f94692c63d0e85a1b04c0,32,51),(0x17f9c7a140f0cb44a4ec8a,33,45),(0x7887352cd68a7f644c5e5e,34,43),(0x6eee0a58a03fd053b1e36,35,42),(0x31296ae1042f269c585a92,36,50),(0x94722f6ca0a6266ffc0af,38,57),(0x519e2db448f618f2775da,42,51),(0xbb514a0406064631c36b2,42,61),(0x1918d2f3779556fa25e517,43,45),(0x146c095037fcb6758fac98,43,47),(0x2141f5d357037987d1ef7a,43,50),(0x29193c20d66e3a0138fe80,43,57),(0x3ca0fe395d5317051a8533,43,59),(0x48ac70e3d72f3dca1d8079,43,61),(0x4df432038687435bfd3c92,44,44),(0x18e1195eb703102bebc001e,45,45),(0x848752377bbe6f94acfedf,45,52),(0x221fbe0232020d0952cc2bf,45,60),(0x5987324e6089daf765f095,47,47),(0x1ca65cd8cd41cdbcd988fc,47,50),(0x1cb10933d6987b12ec15312,50,50),(0x1bdeee1e88603415e70a96c,50,52),(0xdeee808373f2d4a7cf79cf,50,53),(0x27cf901b71ac8a2aba5f7f,51,55),(0x89f08e7a987156c06b106c,51,58),(0x2ec4a80d251be83af1d14f9,51,60),(0x1d260ed22968948dcb1cde7,52,60),(0x1a40731016b881a282135c1,52,61),(0x12405c0e1178750c1466eb9,55,55),(0x79c2fce516e7624f7f464d,55,60),(0x3adcdf4212ec40bc7d55ac,57,59),(0x1ddee7762833710f016351,57,61),(0x1430b40ae8165d69c9923c8,59,59),(0xeb0ebb2ed49f4cab7caf15,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3961 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3961

namespace W113Vega13.C08.N3964
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3964
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3964.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x45ca1591c62cee7d3030688,0x110201010001,[.raw 2 0x35fddfd 29 0xf3e0f3a193505340531012b0620121d021102100a0c3c17013c020904]⟩,⟨2,0x1dac90178ef001495f44c06,0x110201010011,[.raw 2 0x35fddf5 30 0x3c3c193823350a3419330f2f032b14230a203a1d06150a10018719013902]⟩,⟨2,0x124ef5fb06cc45b660fe98,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0x1556a2fb834ae088fedeb58,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013902]⟩,⟨2,0x35dd0641b0ba41671bcd2e2,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xe38e785d1e0149e86e0a20,0x111001020011,[.raw 2 0x357dff5 11 0x12e02193c012b01261907]⟩,⟨2,0x41f6620eb275f2e1cf544,0x110021010011,[.raw 2 0x35fddf5 12 0x13b01380133022208013902]⟩,⟨2,0x5429a65505aa76449b5ec2,0x110101021110,[.raw 2 0x35ddf57 10 0x138020304013b022204]⟩,⟨2,0x158351b1579c66702615c70,0x10210101100,[.raw 2 0x3df775f 12 0x13702013c012e012d020c08]⟩,⟨2,0x10b1c53f23bfec22976022,0x20110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0x1ca8c945bafe7017687256,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x5f37c9337bce474004cbe1c,0x1000120111100,[.raw 2 0x1fdf55f 11 0x193c012b01261907013002]⟩,⟨2,0x2a9e8d866f2d1c57429e384,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩,⟨2,0x13c5079c8607152084dd4a,0x111021000011,[.raw 2 0x357dff5 11 0x13002193c012b01261907]⟩,⟨2,0xf082f9cade45bd8499ee06,0x100201011001,[.raw 2 0x37fdd7d 25 0x13e020a3a05380a22021d0219021808140213040e0a0c1915]⟩,⟨2,0x4303ef681648d3eec2af21c,0x100101011002,[.raw 2 0x37ddd7f 31 0x13e0219380e2b032a0126058a220a1a1e16018215018214780e0a0d05d517]⟩,⟨2,0xfcfa71fb642cb8f2a02c46,0x1010210101110,[.raw 2 0x1df7757 32 0x233c1938323541341933032b282714230a1d061906163c14201001cd1b012d02]⟩,⟨2,0xc3cce15a5d21414de8132a,0x1010010101112,[.raw 2 0x1df7757 32 0x2d3c0f382d3532342333042b0f273c230621061d401608151c1001c31b012d02]⟩,⟨2,0x562591d471af43e145098e,0x1001010120001,[.raw 2 0x1f777fd 10 0x13b0222040138020304]⟩,⟨2,0x6372fe040d30216b399a2,0x1110020001111,[.raw 2 0x15fff55 14 0x13202013c013b013a012e012c0a]⟩,⟨2,0xaa39e705d109ace4fb83fc,0x111010200011,[.raw 2 0x3577ff5 8 0x130022204013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3964.length) := [(0x325f2fd30a3f8ae79166ae4,14,21),(0x1f41f618f124053491b0540,14,29),(0x1898a4f3eb9c149b33acc9d4,14,35),(0x1b66968e815fc79f1681c6,14,42),(0x5d109bcc30a35b44fd10b4,14,43),(0x5ec9208006e3c1d4b01cd14,14,46),(0x5f1702319d7dde4cfbbe33e,14,51),(0x470f3136b9e6edd8575f1dc,14,53),(0xfab2fc3b7d707da2923dec4,15,62),(0x5c51a726004d3c6653cc68c,16,35),(0xa050c38d0955827063a17b0,16,50),(0x692d6c6523c08bc1bce839a,16,52),(0x39de57fe1aa5813d0731b16,16,56),(0x4ce6254be0d30bbefc95a0,16,62),(0x1a3c0b2ff60f71af45603cc,17,17),(0x6fc169f2356141d02b91e4,17,20),(0x8231cbd5718a20f9cf39e2,17,43),(0x87448f8d5e216c291e59422,17,52),(0x669ea2866bdaacd75b83b7c,18,56),(0x4140c64d922c9d6c8ba570,19,35),(0x17efb1604c505be5882de8,19,43),(0x3194d5f0279e516144462c8,19,56),(0x685cd154bd2f84b9f29320c,20,45),(0x11e81005ee1f44d4ba00ce4,20,58),(0x5db146e8467e5e45d7921c,20,59),(0x439b21cd2043439139e326c,21,45),(0xaef777af7a19b5ecbed922,21,58),(0x500fb96b8d9bd94d4efb1da,22,53),(0x7bc5618da169e2bcde5a65e,22,54),(0x1f4544fdc2836fc22c68754,22,56),(0xa302a5112898132f04efd4,24,24),(0x29e3157693165e455d4ae3c,24,44),(0xb09f6d92b170e5d7885cb6c,24,59),(0x1ada1501fd5174282828de2,25,45),(0x28ff0e91bb4043600f4259c,25,57),(0x1248d853e7a9af3961c8e904,26,35),(0x306d1ff39f9c16146ce3fc0,26,60),(0x73091f41096eaef58876e36,27,62),(0xb419d7889b0f6e7b2d8b3c2,28,62),(0x42d047c4cdf2db5b2af4632,29,59),(0x320b3de502fc025ef172a36,29,62),(0x28c932544ee55099d78c230,31,58),(0x65a11e58dfa9049bbcface,32,50),(0x4e7698a193304661648eb4c,33,35),(0x652b7f5b270ad0140892c0,33,56),(0x88802d88e658a40341f391c,33,62),(0x2ba112c715be7581bce9cfe,35,40),(0x292b605c54089a12c4a8e1a,35,41),(0x24b60daa99a979b15afdeca,35,42),(0x11e7c1d013a4d596ddb0846,35,43),(0x17c0450df9e9c69c3a1e531,38,60),(0xa4a0dd2ecf3e536f2e69a5,41,60),(0x104cf8b50233a842180cd58,41,62),(0x4bbf0ccf65084205735843,42,52),(0x18e1c7c74c7bc4957fc6810,42,56),(0xec81c7a016e2e2015d8e6,42,59),(0x37c08d4cfe16f8da6acc27,42,61),(0x10fee2083f00f7052370bf,43,43),(0xd053a1f288b7a3d53ab0f2,43,47),(0x6a22f40dee45e9b54b15dd,43,53),(0x2692a4d334950bef8f3720,43,56),(0xf70ce59e517e02cb449a0,43,60),(0x84ff7e3232b751b0dfb495,43,62),(0x95756a1309c3f051a50e613,45,59),(0x2ca121abba73d382ffdc9cd,47,50),(0xeb7897af48bf4c71e36c84,50,53),(0x3420b856c6a591275ec0b2,52,58),(0xaa3e317be1bafdd142d501d,53,53),(0x40f6687730dcf4d45a27e19,53,58),(0x3455cc4043edff51aec2660,55,58),(0xb92b884902483c1750fcdd3,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3964 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3964

namespace W113Vega13.C08.N3966
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3966
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3966.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xe7c2a664f06ea3fab333a92,0x11012000011,[.raw 2 0x3d77ff5 21 0x13f020f361434142f012b021e10110810020e3c11]⟩,⟨2,0x80e02a2d3bd6dceb5affada,0x110201011001,[.raw 2 0x35fdd7d 12 0x13d022404013e013c012d06]⟩,⟨2,0xf35e56ba333c486e9cd46ae,0x11021000011,[.raw 2 0x3d7dff5 27 0x13f022d360533282f052d022b0219241804111610020f500b5f17]⟩,⟨2,0x60242cb617a24197f8300aa,0x110201010011,[.raw 2 0x35fddf5 30 0x283f2d3c19382335192f032b14230a210a202a1d06131010018719013902]⟩,⟨2,0x635bcd5b8e63234d9a62be4,0x102101010001,[.raw 2 0x37dddfd 10 0x12d02013e013d013c06]⟩,⟨2,0xca74e05173d9e2f947683ca,0x101201010001,[.raw 2 0x377ddfd 21 0x12d02193f19340531012b022102190c1416103c11]⟩,⟨2,0x29c93a42aa4059aa31fb5e2,0x101101010002,[.raw 2 0x375ddff 27 0x12d020f3f0f3c0f3519340a33022b1e2306211a16041514105a17]⟩,⟨2,0x9976e9e3a187d34cad2f0b0,0x1110010001112,[.raw 2 0x15f7f57 12 0x13202013f0134012d022208]⟩,⟨2,0xc5434f2226993dde8f5a380,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013902]⟩,⟨2,0x60fe8847098c6748a37d466,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x6c13ae60a7ffba24c9b280c,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0x687f9946c23495da1fa7230,0x1100102111100,[.raw 2 0x17df55f 21 0xf361434142f012b021e10110810020e3c11013f02]⟩,⟨2,0x1455f4d49f36b3ca063303a,0x1100120111100,[.raw 2 0x17df55f 27 0x2d360533282f052d022b0219241804111610020f500b5f17013f02]⟩,⟨2,0x3c5e64dbea7db556ad9005e,0x11012000111,[.raw 2 0x3d77fd5 8 0x13f020204012f02]⟩,⟨2,0x978438b58f33441b0492394,0x1000120111100,[.raw 2 0x1fdf55f 11 0x193c012b01261907013002]⟩,⟨2,0x5aff529102ff405a2ae31d4,0x1110020001111,[.raw 2 0x15fff55 14 0x13202013c013b013a012e012c0a]⟩,⟨2,0x10bd8143a8b626155c03fc94,0x11010200111,[.raw 2 0x3d77fd5 10 0x13f0222020206012f02]⟩,⟨2,0x7c53d0926703bfc38f5b63e,0x1010210101110,[.raw 2 0x1df7757 21 0x193f19340531012b022102190c1416103c11012d02]⟩,⟨2,0x70b68302f523c63774560d0,0x1001010120001,[.raw 2 0x1f777fd 12 0x13b022204013d013c013806]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3966.length) := [(0x6924ba464436f097b52f1e2,1,42),(0x1022fc26ce16880f573e96ac,13,60),(0x6d3eb71c3a2f3a30569fac,14,26),(0x4bf29a83c58f08d32587834c,14,35),(0x5881aaa8e593c94167d174,15,43),(0x4c4e5269ed32262148e91e6,16,43),(0x489fc2274ed6256d9313845a,16,51),(0x8cda916c87c3efb418ea1e2,16,56),(0xa61048ac3107a33a5e9eb68,17,46),(0xfd058578bcd1c1c2452f69e,17,47),(0xb05b5799a3cb87fb0f79636,18,56),(0x25395095f5f0e85fc766af4,19,35),(0x47350a3c59c8e3ba1464f0cc,20,60),(0x70d9de9839c1c2f1fa439ec,21,35),(0x58ca0da2cc9d9a569a2c6d2,21,46),(0x181f8bab310803ed60bfd29c,22,35),(0x42660775005b0f6d62c7f6,22,43),(0x3eef31d5b482212c960dba1a,22,51),(0x793f606c433f6edfc5df478,22,54),(0x2bc2179c1ef85289667cb154,22,56),(0x2430033bb7409e9a55ce21a6,22,59),(0x1f20018b31f4cbef503978,24,43),(0x156bee5520448b2f726a53d2,24,45),(0x14d801e75436452ea35666f8,24,51),(0x1b13dd5cd1c366b1655dae6e,25,63),(0xfaaf32a7051fd138ab714cc,26,26),(0x7bc73c423fa3b3938ffdf4,26,43),(0x3086976d1ce6237e96336c3c,26,45),(0x6ff37015c12205b571be5c,27,43),(0x175ef5a3c0aa5a21cd1900dc,27,51),(0x138f42397e4773d57b68b02,29,43),(0x49fb6f3a1d56c8b841c17b34,29,45),(0x53b0f5eed5fdd476c11cf150,29,54),(0x17401df1f57b6eac84b4bf8c,29,60),(0x235cbe67551b350f983fee2a,29,63),(0x4c6da54422a78edb58294c0,31,46),(0x45b60a42a24dded4210d9a0,32,32),(0x710f28fdb14a3d8b7bfc1b6,32,47),(0x77d8dd6e536350680d26e6c,32,53),(0x3f4876b79623e7a913ed990,32,56),(0x2da093cf87fd5081018bb080,33,35),(0x1e5740c6e6d878709845098,33,46),(0x22e658fcfeee04117c0db42e,33,53),(0x25b0dc814ac6fc10d129fb34,33,56),(0x1371ab3cf5d1a11cc137844,34,43),(0x1e4003498040b7d965b4df54,34,51),(0x1ce6ed39d9045038887f33c,35,38),(0x6ce72789f318450cdfaa23e,35,40),(0x4eb2798558acba0a07fddce,35,41),(0x32f2401f076bbbf05c07c6a,35,42),(0x9296c0edd919ce865cedf0e,38,60),(0x486ee404cfabf8058312aa,40,43),(0x511ca01f2b82dafead38673,40,45),(0x2b52fbc7b605711bd562b0b,40,63),(0x12503fd2ec254d395ed974,41,43),(0x1186da1b5fa018288fad293,41,60),(0x277345514dd18ad6e656c,42,43),(0x2f691b0b110ebc27d656a07,42,56),(0x33ac5456cfa3c7a7e7d905d,42,60),(0x3163653d22adb4e4d3ec265,42,63),(0x1295586600a24352a6f3bb,43,43),(0x958e1ad0c5afad129c1ed8,43,48),(0x59529310b9b1f44c68442433,44,45),(0x136a7998af8936aff16a5531,50,50),(0x5377c4223308295cad45adfb,50,54),(0x7a6e5e396d848b292dc5b602,51,58),(0x60e535fb96b36b3067e755b2,51,61),(0x8fc67d622bf722b58b1e48,54,61),(0x552a1f0f20c9f55caf44222d,58,58),(0x4248cf4f9f8081ed70f3253d,59,59),(0x22f940afdac6a9d3cfc868e7,59,63),(0x425a81723227e829b1045977,60,62),(0x58be2088a8885c26014f25c6,63,63)]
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
theorem conclusion : AffineWireTree.Solves t3966 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3966

namespace W113Vega13.C08.N3967
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3967
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3967.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x20701,0x110201011001,[.raw 2 0x35fdd7d 12 0x13d022404013e013c012d06]⟩,⟨2,53222,0x102101010001,[.raw 2 0x37dddfd 10 0x12d02013e013d013c06]⟩,⟨2,58607,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0x3fbf3,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13f02013002]⟩,⟨2,0x2432f,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013f02]⟩,⟨2,0x28b1c,0x110201010011,[.raw 2 0x35fddf5 30 0x3c3c193823350a3419330f2f032b14230a203a1d06150a10018719013902]⟩,⟨2,0x25860,0x120101011001,[.raw 2 0x37ddd7d 8 0x13d022404013e02]⟩,⟨2,25547,0x1012010101110,[.raw 2 0x1df7757 10 0x13e013d013c06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3967.length) := [(10455,0,0),(22349,0,1),(21803,0,2),(21606,0,3),(22283,0,4),(21926,0,5),(23327,0,6),(21376,0,7),(22897,0,8),(21812,0,9),(22902,0,10),(22133,0,11),(21698,0,12),(10082,1,1),(22256,1,2),(22187,1,3),(23302,1,4),(23561,1,5),(20958,1,6),(21439,1,7),(21292,1,8),(21895,1,9),(21325,1,10),(21700,1,11),(22817,1,12),(34903,1,43),(11061,2,2),(22149,2,3),(21810,2,4),(21996,2,5),(22206,2,6),(22173,2,7),(22209,2,8),(22079,2,9),(22187,2,10),(22168,2,11),(22021,2,12),(10882,3,3),(21729,3,4),(22137,3,5),(22521,3,6),(22240,3,7),(22170,3,8),(22542,3,9),(22116,3,10),(21591,3,11),(22284,3,12),(10766,4,4),(20935,4,5),(22788,4,6),(22391,4,7),(22472,4,8),(22269,4,9),(22441,4,10),(22164,4,11),(21527,4,12),(0x106fda,4,45),(10470,5,5),(22731,5,6),(22731,5,7),(22563,5,8),(22220,5,9),(22573,5,10),(22463,5,11),(21534,5,12),(10268,6,6),(22025,6,7),(21146,6,8),(21861,6,9),(21165,6,10),(22100,6,11),(22463,6,12),(10805,7,7),(22202,7,8),(21720,7,9),(22194,7,10),(22223,7,11),(22228,7,12),(10670,8,8),(22277,8,9),(21362,8,10),(21670,8,11),(22519,8,12),(10703,9,9),(22266,9,10),(22741,9,11),(21858,9,12),(10677,10,10),(21711,10,11),(22516,10,12),(10548,11,11),(22577,11,12),(0xbf287,11,51),(10840,12,12),(66475,13,45),(20380,13,51),(74301,15,51),(0x200e7,16,51),(0x5546d,17,53),(0x83a41,19,35),(19795,19,43),(0x1fbf2,20,35),(0xc84ee,22,56),(0x279ff,22,59),(0x2f580,23,35),(0x11dca7,24,45),(0x6b7d5,24,51),(0x4f224,24,60),(0x1d676,25,45),(0x66dc4,27,35),(0x3dd29,27,51),(1205,29,43),(0x9dd47,29,45),(0xca03e,29,51),(0x77498,29,52),(0x3c064,29,54),(0x44e23,29,56),(0x6bc10,29,63),(3681,32,58),(0x142132,33,35),(34640,33,56),(2154,34,43),(0x137abf,34,52),(0xd846e,35,37),(12412,35,42),(0x792ff,35,50),(0xf1986,35,52),(0x12feb7,35,59),(0x7fa58,35,60),(32433,38,60),(778,43,43),(48975,43,47),(87290,43,51),(42837,43,53),(3788,43,63),(0x5b813,44,44),(0x102ba2,44,60),(0x5a4cc,44,61),(0x18b9ee,45,46),(0x15dea6,45,48),(0x381098,45,56),(0x11e3f6,45,58),(0xd7701,45,59),(39649,45,61),(49702,45,62),(0x3f9e9,46,52),(0x9e350,46,60),(0xab8fc,47,60),(0x2fc33,47,61),(0x95bb0,47,63),(0xb8c3b,48,51),(0x702fd,50,51),(0x7e38f,51,56),(0xba3e6,51,58),(0x589bb,51,62),(0xb2fe0,52,53),(0xc3361,52,56),(0x40266,52,58),(0x173db4,52,63),(0x488bb,53,54),(0xc82da,53,56),(0x1fedf,55,58),(0x247690,56,60),(0x5b6bc,58,58),(0x33047,58,60),(0x4ddae,59,59),(0x19394d,59,60),(0x10d9fb,59,61),(38392,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(89914,![2,1,4,-1,-2,1,2,-3,0,-1,0,1,1]),(62886,![0,3,-2,0,2,0,1,-2,-1,0,-1,1,4]),(1711,![9,2,-1,27,3,-6,-20,-7,5,-31,5,40,-15]),(487,![40,21,-1,1,-16,-24,-15,26,-14,14,-14,-3,-3]),(1826,![23,-40,4,3,26,28,-34,-7,-24,0,-24,-10,17])]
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
theorem conclusion : AffineWireTree.Solves t3967 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3967

namespace W113Vega13.C08.N3969
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3969
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3969.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2954dd3b29658076ecc978,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0x81fa4b6b3ccae32c5dbdb8,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x11710083188b03317852c3c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13e02012c02]⟩,⟨2,0x6943eea3130d0e7533c740,0x110201010011,[.raw 2 0x35fddf5 27 0xa3d053805350a340f33052f012b0220121d021506102d17013902]⟩,⟨2,0xb14113ddc51b4a45c67344,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013902]⟩,⟨2,0x30f33246793bffb1da5dc4,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13e02012f02]⟩,⟨2,0x18774b8e59a72d88364294,0x1021010000111,[.raw 2 0x1f77fd5 10 0x13e020137012f012e06]⟩,⟨2,0x1268085124c4c2240b25fa4,0x101201010001,[.raw 2 0x377ddfd 32 0x12d020f3d0a38193532341933052e022b1927041d041904162814181001871b]⟩,⟨2,0x185389b6e27fe55ec71030,0x1021010001111,[.raw 2 0x1f77f55 12 0x13e020304013a012f012e06]⟩,⟨2,0x14314eff42cc04638417f0,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013e02]⟩,⟨2,0x478966b522c151e3fb0c10,0x110021001011,[.raw 2 0x35fdf75 21 0x13302193d193a192e012b012a1e180a110a0d4b11]⟩,⟨2,0x1cbd5f0c179ad88af31998,0x120101110000,[.raw 2 0x37dd5ff 12 0x13a012f012e06013e020304]⟩,⟨2,0x4bcb792e407c9b8bcb0f28,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x1bd215d64094c7198d6244,0x11210000111,[.raw 2 0x3d77fd5 10 0x13e012d012706012f02]⟩,⟨2,0x923f43ab763a85c471e808,0x1001010120001,[.raw 2 0x1f777fd 10 0x13b0222040138020304]⟩,⟨2,0x4f94387a1c2033e17efa08,0x1000120111100,[.raw 2 0x1fdf55f 11 0x193c012b01261907013002]⟩,⟨2,0x1ebdd86a20701c5a5ecc90,0x1010210101110,[.raw 2 0x1df7757 32 0xf3d0a38193532341933052e022b1927041d041904162814181001871b012d02]⟩,⟨2,0x4fd64992637875adc4aa80,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x68ef435c27b88eb103b340,0x110011001012,[.raw 2 0x35f5f77 12 0x13302013e0134012d022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3969.length) := [(0x3939ff3394ddd98be0b6e,11,43),(0x259ada7414f331082a042e8,11,47),(0x3abb91be24251b18b000668,13,35),(0x12ae9f1c45e87250cf81de,13,43),(0x1c1f3153f6e4b4951b96e3c,14,46),(0x16c1b6402e00876cfc8a078,14,52),(0x12f909dc224dbc850b13fd4,14,62),(0x236cab834dc7fb31aa277a,15,43),(0x6adff2976c945801d762be,15,61),(0x300da5b2c3b2aacc50adaec,16,51),(0x1f1461489f5d012f2ee9e0c,16,52),(0x319eca31f6a8afd4ba56b9e,16,61),(0xcddb1d14c43db19e08184,17,43),(0x4633cbc63edf835613426a0,17,47),(0xe3b8cd7e73687b2272edc4,17,60),(0x152a5b04b0e9e5fd3c165c,18,43),(0xcc42d7b9d0850cb4dd1078,18,46),(0x4e47b5d71a66f46072cb0,19,43),(0x9a3474866500410b9f2088,19,61),(0xe0f69b5bbf3edf566a740,20,35),(0x10314f73a2487e0ddf57288,20,45),(0x18fba88c2b1ba1b2a86bf8,20,61),(0x7cf6e1cac0d65bb763c188,21,46),(0x11f4eba4739c31384813058,21,61),(0x14b515c467e6ec206d0d2c0,22,56),(0x29bfd42fdeebda0c9c78cb8,22,59),(0x27fb41fdda946f9ffd6480,23,35),(0x972fe3aa3624264a941284,24,52),(0x6b28882f00c01e9a5525c,24,59),(0x20d60c8438f83e076808604,25,45),(0x17cd8be3a104eed4bd5d93c,25,59),(0x3d3cf92ce8f5d0c01117b8,26,60),(0x189459eb4319372303f798,26,61),(0x1013153e09b4ae30c3aa600,28,51),(0x539836cd9269dcf5076ca0,29,35),(0x38049a9cc9b7386c29734d4,29,45),(0xd697ca6c7afb894f54b0d8,31,46),(0x1f034b9e8205b1a1299c6,32,43),(0x49cbad584cc16452520730,32,51),(0xe5fd39b7e22fed8312269c,32,53),(0x16edf0aab61c5e285825b9c,32,61),(0x1b6de5f0a583e96fcf320d0,33,35),(0x10d99ce9d20cc68fa127334,33,46),(0x10e81de3d7967bfd064f794,33,53),(0x1e2df10955d278facb4b160,33,56),(0x34d4b0d65cbd940ee9aba4,33,61),(0x3eb995c07bc8aa2fc99ffc,35,41),(0x1a3a6793dfe0d3d8bf5e57,38,61),(0x11e5ddc34d2a9fa01c2b86,40,45),(0x36fed140fdd3c14695c9ca,40,51),(0x6736982a089604588cbb,41,43),(0x2910a4de5c68fd049bba08,41,51),(0x2ff8e7853ea3ff4683544c,41,61),(0x322f4daa59796f8e9ce77e,42,46),(0x4c50572d9c7d84925ada,43,43),(0x2a0c526d13206a0a0edea7,43,44),(0x2353603aa93ff6675c51ae,43,45),(0x1665e579ea3dacafe5a259,43,53),(0x22cd42b2ea28a26ce2ebe94,44,44),(0x22e0f400ab73c2eac8c2a96,45,47),(0x40b79e3679b72e15d7828f2,45,59),(0x11d392c82dfabf1aa30f0b0,47,54),(0x1231157c7bdc2de21bdec08,50,50),(0x35429b69686523a2d9d23d6,50,53),(0x308daa5199a7a10887b55a,51,53),(0x1751f4ff61dd5e7c0498226,52,56),(0x17a1bdcf505c8f84bf676bc,52,58),(0x6b8eef646018115737beda,52,61),(0x30339e27a88448a04908240,53,56),(0x2990a133fc0b83a60a0ba3e,55,58),(0x399e71d4cfe7b3dc22ace62,56,62),(0x7ec6fec64980e79947418a0,57,59),(0x6f68f750a14dc64c54e120,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3969 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3969

namespace W113Vega13.C08.N3970
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3970
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3970.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2de97299f404958ff8dce44,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1af81ff8e9e2adf792523c,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0x59962107a2bf61f292b6dc6,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013902]⟩,⟨2,0x80c75e32352b54acb9cbcac,0x110201010011,[.raw 2 0x35fddf5 27 0xa3d053805350a340f33052f012b0220121d021506102d17013902]⟩,⟨2,0xe353809411c44a163420d94,0x101201010001,[.raw 2 0x377ddfd 32 0x12d020f3d0a38193532341933052e022b1927041d041904162814181001871b]⟩,⟨2,0x183846c955a5bc52a80150,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x997a330ad3f2ff3308f4f08,0x100101211000,[.raw 2 0x37ddd7f 25 0x13e02193d192e022b012a0126322214160a150a140a0e6415]⟩,⟨2,0x18d384876ba40e04d387224,0x1001120110100,[.raw 2 0x1f5f5df 21 0x193d193a192e012b012a1e180a110a0d4b11013302]⟩,⟨2,0x174ebcac592316f44992d16,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩,⟨2,0x106fe68c46827174afb65a2,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x2915c19f2b9ca9fbc2342ea,0x1001010120001,[.raw 2 0x1f777fd 10 0x13b0222040138020304]⟩,⟨2,0xa5eeea988cb510813036684,0x1011010200111,[.raw 2 0x1d77fd5 25 0x193d192e022b012a0126322214160a150a140a0e6415013e02]⟩,⟨2,0x81ba193266b79e0165a28,0x1110020001111,[.raw 2 0x15fff55 17 0x13202013d023b013a012e022c0127020d]⟩,⟨2,0x697d9ac24ecbae334169592,0x1000120111100,[.raw 2 0x1fdf55f 11 0x193c012b01261907013002]⟩,⟨2,0x24ce24c16a3d551876fe93e,0x1121110000,[.raw 2 0x3f5d5ff 17 0x13d023b013a012e022c0127020d013202]⟩,⟨2,0x32342af2a7f96450cb5f5a,0x1000101211100,[.raw 2 0x1fddd5f 8 0x134020130022204]⟩,⟨2,0x162bb29e432ca455c89332c,0x10210100110,[.raw 2 0x3df77d7 17 0x13d013a012e01270209012d020c020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3970.length) := [(0x1d821c6e7d1dcb5c9d6d008,3,38),(0x499571b8427d38ba7a3329e,3,42),(0x1349d221e1f3c649432e54cc,13,35),(0x5affde0e3f94f5aab53f4c8,13,51),(0x15085ad95a691743ea907f4,14,22),(0x713b4e2e3158a8149fadaac,14,29),(0xca67f23edd3cc3c4bb890a,14,43),(0x77baef6e160c70e20a5a072,14,47),(0x86145561068739884305ef4,14,52),(0x43a9749483de78b5ff76d82,14,53),(0x10ce6744aa84b2a4d1d17da,15,43),(0x1577f95bca7e20398acf0d00,15,62),(0x6869090304e1b0b04ed6d30,16,35),(0x601f86e88722192d1833d0,16,43),(0x10d750b995b543cf66a2dce2,16,50),(0x65703b4febe054240de62b4,16,51),(0xdefc11fa7c8d79e5a010c74,16,52),(0x194499dcc2c3ecc214c82e0e,16,61),(0xf2fe04c55eb43147cf553b8,17,47),(0x220535fe34a4652ae38e29a,17,59),(0xa79d7e054db53d8cbee2cd0,17,60),(0x1a3b5dc4a19ecd9f6b7e533e,17,62),(0x146069ed1ba05dd17afb104,18,43),(0x17e25af850ea87d73684469e,18,46),(0x5a85ec79b2e2890135d6d76,18,51),(0x5786a0ac5c08c096ae9c726,18,59),(0x14a3264104dd63249b4b36,19,51),(0x26ed51795fa314e81a435c8,19,61),(0x129831ebfa77e8c543ad80,20,22),(0xc37fbf565703c7a0b53c24a,20,58),(0x4c9bc0fe030e691ca6ca6f4,21,29),(0x110a2774b0dd827ef578870,21,61),(0x5349a6d24722c59acc7ee1c,22,22),(0x1667c877fb983004796bcb64,22,46),(0xc92953a52273d7611eaeb5e,22,61),(0x121b69d7245d571d2fdf454c,24,52),(0x117f35f62f8aac6033e20e8,24,57),(0x20a96e163c2d6706377dbdcc,24,59),(0x669343ee7d93244a54efd58,24,62),(0xb7c676218ccf5ba3deb2f7a,25,45),(0x51f2536d2744d740674ba6,26,43),(0x10bd3c164c12de69ab752f34,26,59),(0x3a8d041399f6c69dc2eadc6,26,60),(0x72d7f39e12cf9006998824,26,61),(0x71eb172b63ae9797f9758c,28,43),(0x135102f89f593a16c48c434,29,43),(0x12bf2a51df312ab586a801d2,31,46),(0xea19c2bbbfe3e421b91a2ee,31,62),(0x5552d6887742311b48a75b2,32,50),(0x973ff635ae0b36eb69bc640,32,53),(0xab2f4d18e3977d288e859e,32,56),(0x18e0f9b2a97bc738ff055396,32,61),(0x1b19fbe7dbcd1ae3066822,33,43),(0xa713b78ee29c7468806fd96,33,56),(0x4c21ff92cdb24c3f8a8f84,35,41),(0x29ed9b5b8d2acfd10240245,38,62),(0x254886c20cb6ee50420f4,40,43),(0x547137aafe0b8e93f913,41,43),(0xf37f4723644d3c5d1e69b8,41,51),(0x1c9604dbc092d93fb6ed9a3,41,61),(0x4c380808d1c4a1e8bd97d,42,43),(0x3ddd16873e8aaee74f9c60,42,46),(0x254a3d8afe762d3590f8e13,42,56),(0x34b14c266140bab9f5ef7fe,42,59),(0x9da96c913870481ad1ba7,43,43),(0x3886eedf1fbb4a3e98dc0ce2,44,45),(0x591ba01e63f9ce4904b9a7b,45,59),(0x2987754882580aa07cd2571,45,62),(0x5098ba0faad230dc0dce640,48,51),(0x18570b32d0c4c8d9e067e94d,50,50),(0x553e2c09a75afcced9a81cc,50,53),(0x1548be7bf72dc6836ff0af5c,52,56),(0x25887114530b818016588a05,53,54),(0x163638873254a044b9f8d41a,55,58),(0x11f72faba351d8547ccc33a,62,62)]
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
theorem conclusion : AffineWireTree.Solves t3970 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3970

namespace W113Vega13.C08.N3975
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3975
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3975.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1ea41639576646132b520,0x110201010001,[.raw 2 0x35fddfd 34 0x323f053b323a0538643514341e31052f042b1220441d0a11061001e11b0139020104]⟩,⟨2,0x18bbe2e160def46cf160c,0x110201010011,[.raw 2 0x35fddf5 22 0x1963c062b012902ac240a213c1e781d03db0f013902]⟩,⟨2,0x6ea9f0b8782cf1f818e4,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013702]⟩,⟨2,0xe63f301707c34619242c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xb9228a0426a937a7129c,0x110021001011,[.raw 2 0x35fdf75 23 0x13302053c0a3a0538052d0a2202190c180213040e1913]⟩,⟨2,0x88a4d9489c674d51a944,0x1000120111100,[.raw 2 0x1fdf55f 23 0x23f013c023a0135013401320223021806010413013002]⟩,⟨2,0x1042441381ececc558810,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13702012d0223020c020108]⟩,⟨2,0x284bb4eb9971980e3d624,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x94dc9c3f1d7b6ede72c,0x10210101100,[.raw 2 0x3df775f 10 0x13702012d020c020106]⟩,⟨2,0x931203fabc1abeebf354,0x100201011001,[.raw 2 0x37fdd7d 25 0x13f02053c0f3a05380a22021d021904180c140413060e2315]⟩,⟨2,0x60507885e45d1daf697c,0x100101011002,[.raw 2 0x37ddd7f 32 0x13f0219380e2b022a01290126058a220a1a1e1601821501821401820e05d517]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3975.length) := [(0x15d2a6a2cef0e986548ccc,1,45),(0x2585de0fe5ea835069a4,3,53),(0x13be04f26263379786428,14,14),(0x1d6a3ad1b74db3549784,14,43),(0x1fa1d211ba6b66586fc8c,14,52),(0x6bc23cd5e5aa923ce08e,14,59),(0x2e9c39fcae1d8882571fc,14,60),(0x18256ee9da8cffa24bd94,14,61),(0x58b975517fcd2f2e3176c,16,35),(0x39cebf34ee8ac52cc1cc,17,43),(0x5a252aa1717e0c1fd4b8c,17,52),(0x3a5cd5d8699488a468144,17,57),(0x461eebdd675c101c68d08,17,59),(0x3d9a651d7903d6cc4084c,17,63),(0x402f3368ea7e804e11fd8,18,35),(0x69146590a637b668d5ca8,19,35),(0x9286131fca24a7fab54,19,43),(0x19f7d8a79c3c38af5c538,19,60),(0x58136da302798f5764d50,20,35),(0x32d3bc42cae78f9c37c4c,21,45),(0x3aeada1c49565d6659874,21,58),(0x4646f8c5ca0f465aa9108,22,52),(0x136f5eb2bc1fed978828,22,53),(0xfbeb0c35073a78e13e0c,22,60),(0x203c8d491450e48dd360,24,24),(0x37534b7ed2108b0b0abf4,24,35),(0x352aa1423a24147dc695c,24,47),(0xa3352e21ccdc41c8662e8,24,57),(0x6af54750c7ff43d53f98,25,25),(0xbb815b26bc879e74e502c,25,35),(0x175dd65f377149f121230,25,45),(0x25cfa5c63df386c2577c,25,46),(0xa89f4a24151c0b9a901f4,25,56),(0x1ec4feb82145b667ec2ec,25,63),(0x251c96e7e7be90c84b43c,26,35),(0x457e45d846de9a8daabac,26,60),(0x19a315880bad979669cd0,26,63),(0x2487ed8598fb65f7d3bc4,27,63),(0x2d647fc08db3f28040c64,30,63),(0x126c6a5c3d524072891c,32,59),(0x728f0e6f0ddd843914afa,33,59),(0x22f226973c783b4b1e48,35,40),(0x7984d9f358c2705581f0,35,43),(0x132f3942f76819315ad832,35,50),(0x14b54e384278be559cecc0,35,57),(0x8d15fc9da7edae8edaf2,38,63),(0x9d13fe14b32bc15a617a,41,63),(0xaa6ba0043d125b6c9f2,42,56),(0x6c1cfeda476064fdf9c,42,59),(0x860e25bbf2b77dd15a0,43,43),(0x6fb13af674b63a9f4766,43,52),(0x7e96adfb1013844b7dbc,43,53),(0x863b86255fffd586d254,43,57),(0x5e71e844696efbfa1875,43,59),(0x12c8bfa92ee516712ac4e,43,63),(0x10da1236cc0fa5f17c26de,45,46),(0x516eca6ab7058a3856e72,45,51),(0x4854e0b0f08c2aeba1182,47,50),(0x8ee160de3bc06bd1c8b2,50,50),(0x1d1e1b1d183a75c9eb49c,50,60),(0x2720cdde334de372314aa,51,53),(0x56c74ae5e8d409652f42a,52,52),(0xa0915de44676c2b95dda6,52,53),(0x5b2ebbbbf5d891c61861e,52,57),(0xbade9f1d2de21230b98b8,52,59),(0x812521e1545aad32cc5f0,52,60),(0x2ebb443ae0b76135ba030,52,61),(0x52c260775aa6330072ddc,53,56),(0xb94dcb75aa08dffe0b7dc,53,59),(0x1a3108a6544ea33067456,53,61),(0x3db18d15f3cf58c1fb62a,53,62),(0x148dfd1712a2a3bd751c6,54,58),(0x13b2e9e4b6f5ce6543e750,56,57),(0xc64fc89ab4729a5c8d9c7,56,59),(0x80a6b9ea1e29938cd1118,56,63),(0x52fb3dd3df1bec00cb420,57,60),(0x1d008b8a6d72f42adc9a6,58,58),(0x52d9679aaea8e6606d16a,58,59),(0x595dc44ee0fa6ff0b2434,58,61),(0x29a86192d149961f6761a,58,62),(0x31616e4dd3324b8f20e66,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3975 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3975

namespace W113Vega13.C08.N3976
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3976
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3976.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x5ae31,0x120101010001,[.raw 2 0x37dddfd 31 0x53d0f3b0f381e3732350f340a310f2f192d022b0220181d6419013f020304]⟩,⟨2,6847,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013702]⟩,⟨2,22887,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x19959,0x110201010011,[.raw 2 0x35fddf5 22 0x1963c062b012902ac240a213c1e781d03db0f013902]⟩,⟨2,39214,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013902]⟩,⟨2,0x25ed3,0x110021001011,[.raw 2 0x35fdf75 29 0x13302193f283a19380a350f2d012b061934181013020f0c0e140b7819]⟩,⟨2,0x2093e,0x110012001011,[.raw 2 0x35f7f75 10 0x13302013f0134012d06]⟩,⟨2,97297,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13702012d0223020c020108]⟩,⟨2,67904,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3976.length) := [(3348,0,0),(7139,0,1),(8327,0,2),(7765,0,3),(6876,0,4),(6909,0,5),(8793,0,6),(7456,0,7),(8248,0,8),(7998,0,9),(8351,0,10),(8300,0,11),(9304,0,12),(4256,1,1),(7794,1,2),(8524,1,3),(6631,1,4),(7756,1,5),(7356,1,6),(7583,1,7),(8519,1,8),(8717,1,9),(7996,1,10),(8591,1,11),(7029,1,12),(0xff5e82,1,35),(36336,1,43),(0x2780b2,1,45),(0x13ff8d,1,48),(0xb6bef,1,53),(0x3c2d94,1,56),(0x6d317,1,61),(3804,2,2),(7657,2,3),(8200,2,4),(8019,2,5),(7362,2,6),(7743,2,7),(7250,2,8),(7523,2,9),(7334,2,10),(7551,2,11),(7303,2,12),(4147,3,3),(7312,3,4),(7989,3,5),(7116,3,6),(7637,3,7),(7931,3,8),(8131,3,9),(7631,3,10),(8286,3,11),(6977,3,12),(0x4ad8a,3,47),(0x42ffa,3,59),(3709,4,4),(6846,4,5),(8983,4,6),(7648,4,7),(7976,4,8),(7506,4,9),(8234,4,10),(7693,4,11),(9616,4,12),(3603,5,5),(8167,5,6),(7505,5,7),(8417,5,8),(8439,5,9),(8229,5,10),(8347,5,11),(8233,5,12),(3702,6,6),(7955,6,7),(6804,6,8),(6903,6,9),(7126,6,10),(6733,6,11),(7273,6,12),(3837,7,7),(7946,7,8),(7810,7,9),(7879,7,10),(7712,7,11),(7994,7,12),(3743,8,8),(7600,8,9),(7380,8,10),(7550,8,11),(6356,8,12),(3961,9,9),(7503,9,10),(7954,9,11),(6460,9,12),(3682,10,10),(7297,10,11),(6697,10,12),(4043,11,11),(6476,11,12),(0x1aacc,11,43),(0x232a48,11,51),(0x2123e7,11,52),(0x444e3,11,62),(3715,12,12),(92875,13,62),(0x1bfb0,14,22),(75347,14,25),(0x269c7,14,53),(20999,14,57),(46302,16,62),(21742,17,45),(61758,17,52),(0x973eb,17,59),(0x11fbbd,22,35),(0x9099e,22,56),(9417,24,43),(0xe6bee,24,45),(0x25d39,24,52),(0x40048,24,59),(0x6e8f3,24,62),(1967,25,43),(0x471a1,26,53),(0x4d627,29,54),(0x141006,34,62),(0x292f2,35,43),(0x5899e1,35,45),(0x2a23f7,35,52),(0x2ee492,35,53),(0x12dc53,35,57),(0xdbbd4,35,59),(0x13689a,36,56),(1638,43,43),(17987,43,47),(5585,43,53),(61589,43,56),(9519,43,60),(71643,45,45),(0x22060d,45,46),(0x37546,45,47),(0x2830af,45,56),(0x207238,45,60),(0x21f635,46,53),(0x2481d,47,47),(0x32b41,47,52),(0x4392f,47,59),(0x1dd5e,47,60),(79799,47,62),(0x237fb,50,60),(29104,51,51),(0xf0ba1,51,56),(0xadd20,51,60),(0xdd9f8,52,53),(0x136ba0,52,56),(0x789af,52,61),(0x76a8c,52,63),(0xd49aa,53,56),(0x80a4c,53,63),(34117,54,60),(0xf2f36,56,59),(0x179bfe,57,60),(0x334c9,57,61),(0xd5a17,59,60),(0x92aa0,59,61),(0x133810,59,62),(0x23c903,59,63),(0x1f812,60,62),(0x1bd435,62,62),(0x4b7f7,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(467,![30,-2,26,28,3,-2,-15,-19,-22,4,-28,40,28]),(495,![7,-7,31,-29,-25,27,28,-9,-40,29,8,-5,-16]),(363,![32,13,-14,-3,26,28,-28,9,-25,-18,-21,-18,-40]),(938,![14,-40,1,-28,35,-14,22,1,-19,-27,-6,-28,38]),(2429,![0,40,-3,-14,-2,2,7,-5,-13,-25,17,9,16])]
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
theorem conclusion : AffineWireTree.Solves t3976 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3976

namespace W113Vega13.C08.N3978
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3978
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3978.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x8d4bc7d7294c617b3f096e0,0x110021001011,[.raw 2 0x35fdf75 19 0x13302053e053a052d02190418020f020e0f0f]⟩,⟨2,0x30756687d1459b14fe4b79ab2,0x110201000011,[.raw 2 0x35fdff5 26 0x13f02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x156a4989f4a9f79a05e6abdbe,0x110101000012,[.raw 2 0x35ddff7 34 0x13f0204bf3901c8367d33292b0828122601fa2302841a018216018211320e09c917]⟩,⟨2,0x29b1cf9bb06a2bca6390d234a,0x110201010001,[.raw 2 0x35fddfd 13 0x193f012b012619070139020104]⟩,⟨2,0x87fd4ae51fb76e4580018cba,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013902]⟩,⟨2,0x61b8dc912dd658c2edf6f6c2,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0x1478cd350b9189b4de71b6f82,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩,⟨2,0xc1973b635cd5707fca521cd8,0x110011001021,[.raw 2 0x35f5f7d 6 0x13302013e02]⟩,⟨2,0xd1d17a23a12498399f63e934,0x120011001011,[.raw 2 0x37f5f75 10 0x13302013e013d013106]⟩,⟨2,0x84996ebfb6a59501ef8cd92c,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x3a19667ff1a58dfc0d5a620e,0x1001120110100,[.raw 2 0x1f5f5df 19 0x53e053a052d02190418020f020e0f0f013302]⟩,⟨2,0xb4e54f76cdd31b48f3109da,0x1001210111100,[.raw 2 0x1f7755f 26 0x12a02290128022614210a1f1e1a66180a140a11029815013f02]⟩,⟨2,0x1ac08286aaedabe8af187c3a,0x1021100110100,[.raw 2 0x1f5f5df 10 0x13e013d013106013302]⟩,⟨2,0x67e5fa04173a07bf89bb678e,0x20110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0x10ca79816e1b72d048cabbde,0x1001010110102,[.raw 2 0x1f775df 23 0xd2b072a012602ac230a1a78183c0e02c50f013f020304]⟩,⟨2,0x43e0e203ea3a51fbf8c8b984,0x1001010111102,[.raw 2 0x1f7755f 34 0x4bf3901c8367d33292b0828122601fa2302841a018216018211320e09c917013f02]⟩,⟨2,0x542accda7da18ffc2e483c52,0x1001011210001,[.raw 2 0x1f75dfd 30 0x2ac39193602933502932c182b02280c2601fa1978150a11079d15013b02]⟩,⟨2,0x65e8e53533e85693ce1ecfee,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x38736fb4d35e30e7c77be00e,0x1120011000011,[.raw 2 0x17f5ff5 14 0x135020104013e013d0137020308]⟩,⟨2,0x5cc03badcb39a20531dd4e62,0x1000101211100,[.raw 2 0x1fddd5f 8 0x134020130022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3978.length) := [(0x94ac50445ded47eb7a4c9de4,14,14),(0x5d776fb4f78daef76e075980,14,19),(0x672be1d433fc478e7ba44464,14,21),(0x480514e17045765bf321c438,14,60),(0x3809cccfaf8819b50af6584e,15,53),(0x17dd91616bf2325790f2db7c4,16,51),(0x108739c8ceff23ad38c8b57e0,16,53),(0x31d9488c8b6ec9517fbb9f134,16,59),(0x107cddcdac8f36d204491972c,17,17),(0x4b1c6cec2e6ccd7ae3be6678,17,22),(0x19875ed364b62026d3e82d11c,17,32),(0x478a34167648531540f766f8,17,43),(0x129317a4a7ce785991ff9223a,17,52),(0x3ee460cd3c854ff05683f36ec,17,60),(0x1f9878023ab55d177483fc8,18,43),(0xe773ddeee04c66bfb2611b14,18,56),(0x2bce2b60ec999ecd78ddf96ae,18,60),(0x1e544a93a0eda09b82f347464,18,61),(0xdd705e43e41ae4dcec88aaac,19,60),(0x17a5f56fe978935c33aadec90,19,61),(0x2029b50e175bec54b6e55ccf8,20,53),(0xa15574cb763e35a55153f7cc,22,32),(0x34f8b4a56d6cf518c2a686c94,22,53),(0x1f8623aeb461f6edf3051f214,22,54),(0x154de47eae923eaa598fe3d22,23,58),(0x2503b29b11745f57d5a0c7a5a,23,61),(0x1c888805b2a3d5edf4a6acab0,24,24),(0x2a80e28e62a18aa00d5c689c,24,58),(0x1314ffcaa62eda276556e4a0,25,25),(0xff7b2c60632e7b5bb8b30618,25,29),(0x2baccda06c3c650c79051ae8,25,45),(0x11e96a673bfb1c89b65815118,25,62),(0x93299d4a368fb2625566dba0c,26,35),(0x2359f583fcc486045e6a77e06,26,60),(0x12464ce7eb050adda1694e26c,26,61),(0x668ef2e8d40c654b93f3a99cc,31,61),(0x326022c23d9b1f0217f7ed12c,31,63),(0x1c26080378295e3a9189623c,32,32),(0x60c431eb9f81f005d327d04,32,43),(0x6a145281dc016b21c425743a,32,50),(0x868f01514a6eb0208f98a194,32,52),(0x1031711a5d0c0c538c6c86c70,32,59),(0x5c936951492d0f2c048f0f394,33,35),(0xc5b478e1e110e3c3c6433340,33,53),(0x7b3693372d262c92d2bfab1a,33,59),(0x5be04f4fd3b3df4e57dac0f4,33,60),(0x443d6961b43a98ca7dc66d690,33,63),(0x9d447e519ba9c0123ef70944,35,40),(0x108b3cf09ad83fe32f92bb830,35,42),(0x4a8a96f045b246e0b93b75c8,35,43),(0xaece200ebccf19130266456b,38,57),(0x5da1536ba852dbc77d44dd78,38,63),(0x1139860ce78dd50ea381a30e,40,53),(0x3380ae0c27572f6920b77cf2,41,61),(0x5486eb4f52dc06ed0458f417,41,63),(0x4f658ce7d415d97254f2832a,42,52),(0x489d66a7f3223f13c220bceb,42,56),(0x1384590dd78333261f6c9c0,42,58),(0x12078b8e0227eb29452769e3,42,61),(0x15d87543de02b9e02d7666f3,42,62),(0xa1bcee21c4c7522fd15876c6,42,63),(0x3abe2192b84a0cdcda2f29d,43,43),(0x1934d6b8d7c9e7998db8cd89,43,45),(0x92e7fbeca635ae3a9e8377f,43,51),(0xe52aef3a7b2407724189375e,43,53),(0x60f63b6b06a0fe0afb49adf4,43,54),(0x522982b1932d67873d6f4398,43,59),(0x35fab08ba62665d810b4ec38,43,61),(0x659df9855fd6a3778f36ade4,43,63),(0x624355ff36bfa8df032555e0,50,59),(0x619e755492e7d5693f528d2e2,50,60),(0x5e8a3585c30ed46df35936ba,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3978 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3978

namespace W113Vega13.C08.N3979
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3979
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3979.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x178798b,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013702]⟩,⟨2,0x83e1b21,0x101201010001,[.raw 2 0x377ddfd 28 0x12d02143c143528340f32012b37271e24021f081928141210019b17]⟩,⟨2,0xf342be3,0x110101020001,[.raw 2 0x35ddffd 31 0x53d0f3b0f381e3732350f340a310f2f192d022b0220181d6419013f020104]⟩,⟨2,0x475efb,0x1121001011011,[.raw 2 0x177dd75 10 0x12e020c020306013a02]⟩,⟨2,0x9f1bcf4,0x110021001011,[.raw 2 0x35fdf75 19 0x13302053e053a052d02190418020f020e0f0f]⟩,⟨2,0x5da9852,0x210011001011,[.raw 2 0x3df5f75 14 0x13302013f013e013b0135012d0a]⟩,⟨2,0x57337f5,0x110201010001,[.raw 2 0x35fddfd 31 0x53d0f3b0f381e3732350f340a310f2f192d022b0220181d64190139020104]⟩,⟨2,0x4d8e72f,0x1001010121100,[.raw 2 0x1f7775f 22 0x13f0201963c062b012902ac240a213c1e781d03db0f]⟩,⟨2,0x5ba68f4,0x10210101100,[.raw 2 0x3df775f 10 0x13702012d020c020106]⟩,⟨2,0x295cd19,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3979.length) := [(0x7ab6b,0,0),(0xf4fb1,0,1),(0xf5d4a,0,2),(0xf5322,0,3),(0xf50c8,0,4),(0xf5bbe,0,5),(0xf4fc8,0,6),(0xf5023,0,7),(0xf4e5b,0,8),(0xf54ca,0,9),(0xf4fd5,0,10),(0xf5587,0,11),(0xf56fe,0,12),(0x7abd5,1,1),(0xf594b,1,2),(0xf4bc1,1,3),(0xf52a7,1,4),(0xf5ab2,1,5),(0xf58bd,1,6),(0xf4fce,1,7),(0xf5547,1,8),(0xf5203,1,9),(0xf50f4,1,10),(0xf5384,1,11),(0xf56fb,1,12),(0x28495bcc7,1,35),(0x35051f83,1,61),(0x7abd2,2,2),(0xf5060,2,3),(0xf5125,2,4),(0xf5267,2,5),(0xf5bb5,2,6),(0xf52ed,2,7),(0xf4bff,2,8),(0xf5a71,2,9),(0xf4f3a,2,10),(0xf5693,2,11),(0xf4e0b,2,12),(0x7afaa,3,3),(0xf56f9,3,4),(0xf53d5,3,5),(0xf4ab7,3,6),(0xf535f,3,7),(0xf5377,3,8),(0xf5277,3,9),(0xf5178,3,10),(0xf5677,3,11),(0xf5b5f,3,12),(0x7a980,4,4),(0xf52ce,4,5),(0xf4e42,4,6),(0xf556f,4,7),(0xf561c,4,8),(0xf4f42,4,9),(0xf57b8,4,10),(0xf550e,4,11),(0xf5496,4,12),(0x7a900,5,5),(0xf5a4a,5,6),(0xf53f9,5,7),(0xf4d7c,5,8),(0xf574e,5,9),(0xf4e36,5,10),(0xf5924,5,11),(0xf5082,5,12),(0x7ad71,6,6),(0xf4ee9,6,7),(0xf5584,6,8),(0xf52c0,6,9),(0xf55da,6,10),(0xf5352,6,11),(0xf53fc,6,12),(0x7aac7,7,7),(0xf56ce,7,8),(0xf50cf,7,9),(0xf55ec,7,10),(0xf5020,7,11),(0xf53ff,7,12),(0x7adce,8,8),(0xf4fc8,8,9),(0xf5963,8,10),(0xf4ff8,8,11),(0xf50f6,8,12),(0x7abbb,9,9),(0xf55b2,9,10),(0xf54b8,9,11),(0xf5464,9,12),(0x7abe8,10,10),(0xf4b6d,10,11),(0xf50b6,10,12),(0x7ac4d,11,11),(0xf5aec,11,12),(0x531839ed,11,51),(0x7ab4c,12,12),(0x177bd3a,14,25),(0x9ea380,14,43),(0x59843b,17,25),(0x1341cd,17,43),(0x193aa6a,17,52),(0x1c608e8,17,62),(0xaeef6a7,20,53),(0x8ce723b,20,59),(0x375b75,21,45),(0x34502a,21,60),(0x57217afc,22,35),(0x14a5958a,22,45),(0x268e8cf2,22,53),(0x2ac7af1d,22,56),(0x3f660d9,22,60),(0x130460f6,22,61),(0x5c235bb,25,45),(0xabe728c,25,56),(0xdeb1015,25,60),(0x5fa250b,29,60),(0x867daa3,35,43),(0x77e7a46f,35,45),(0x374af4a4,35,51),(0x50eb470c,35,52),(0x44f1f617,35,53),(0x8b6c6b3a,35,57),(0x163b522d,35,59),(0x2444fa31,36,56),(0x68c992,43,53),(0x10a4d2a,43,56),(0x20b952b,43,63),(0x19d7c20f,44,51),(0x88a7a649,45,46),(0x11d85926,45,51),(0x6baade64,45,52),(0x2f7e2ca9,45,58),(0x5b729284,45,60),(0x7288325d,45,61),(0x192bb931,46,53),(0x3039f49,47,51),(0x5d2a940,47,52),(0x386d540d,47,59),(0x90dee501,51,53),(0x5969e9fb,51,56),(0x1527aeac,51,58),(0x2228d1ec,51,59),(0x18145c3b,51,62),(0x41740960,51,63),(0x8ab6add7,52,53),(0x32ba2893,52,56),(0x4d9863da,52,59),(0x1f3b6fdd,52,60),(0x271c6109,52,61),(0x2cb85d45,52,62),(0x5bc10070,52,63),(0x108fb373,53,56),(0x238f551e,53,58),(0x2820a537,53,59),(0x2d9101d4,53,60),(0x7b21e156,53,61),(0x1488fd49,56,57),(0x55fc2779,56,59),(0x1d899f9e,57,63),(0xe4938d8,58,59),(0x1da8600a,59,60),(0x6c03d468,59,61),(0x3e3ecf4,59,63),(0x1e9a330,60,60),(0xfdd89f6,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x96e47,![18,5,16,10,12,-4,-30,11,-13,-21,-40,29,12]),(56655,![27,10,40,-22,-20,19,31,-17,-18,10,-14,2,-14]),(0x39ded,![5,-24,14,40,-14,-11,-6,-19,-17,39,14,15,23]),(0x5cd9f51,![0,4,1,-3,1,-3,0,-3,2,1,1,1,4]),(0x4150f,![32,32,-31,15,-8,-40,17,19,-17,11,9,21,-34]),(0x77b2a,![28,0,9,28,-2,25,-15,-11,-38,7,-40,39,27]),(0xed1b4,![6,-40,-21,40,15,-16,-39,13,9,-13,6,-11,1]),(0x3b550,![32,-21,29,-21,-12,-4,-24,15,-37,35,11,-20,-40]),(0x3b496,![21,3,-29,-2,40,-25,32,8,-2,26,-40,-18,-6])]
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
theorem conclusion : AffineWireTree.Solves t3979 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3979

namespace W113Vega13.C08.N3980
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3980.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x53e6ae190bf6fe7d43fb4,0x110201010001,[.raw 2 0x35fddfd 29 0xa3b05380f371e350a34052f0a2d012b02200e1d021832170139020104]⟩,⟨2,0xe81b69177f18ef1ad108,0x110021001011,[.raw 2 0x35fdf75 23 0x13302053c0a3a0538052d0a2202190c180213040e1913]⟩,⟨2,0x36269d1a7e7b7df79fdc,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩,⟨2,0xebc6cac3b3268fd8bbc,0x1101201010011,[.raw 2 0x177ddf5 12 0x13c0139012d020108013702]⟩,⟨2,0x3a05b2307932fb452cc4,0x101201010001,[.raw 2 0x377ddfd 26 0x12d02283d2d3c05342d31022b021f121e021928140410019115]⟩,⟨2,0x10b20e27266b5faefe294,0x1000120111100,[.raw 2 0x1fdf55f 11 0x193d012b01261907013002]⟩,⟨2,0x1db7bc677ec989cbf5b2c,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x1967d1aaffbcd4ff9ed20,0x1010010200111,[.raw 2 0x1df7fd5 30 0x1c83d01c83c01c83a092b042a01c82350160a150a10280e03a915012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3980.length) := [(0x16e0adcc9e5750c0d0f5c0,3,17),(0xee77189e4db183b88d1a0,3,56),(0x7c5240eac2d249372eeb8,13,35),(0x2281b653a5e3b79310ec8,14,52),(0x203ebf72988776af099f8,14,59),(0x75e4c6373d1d77a1b2c0c,14,60),(0x321a49a127fbc4f6c920,16,35),(0x2a61b3415dd893dc25734,16,51),(0x7ed0545b728ff6c02720,17,35),(0x7903f7a852d53917f6730,17,47),(0x73f9df47cffb9e658426,18,43),(0x1a6b9d9cfbac1d73c97cc,18,53),(0x1a329d8f87c8eaedc8e90,19,35),(0x165b3eb79b8aee49a594,20,51),(0x15811614cc9673018e588,21,46),(0x1fa81617109fd73c97eec,21,52),(0x293016283dd3e85e52fcc,21,53),(0x271a8554ca337d0003264,21,58),(0x185fe8a270d752c4ffdcc,21,60),(0x3433ee9c1ff2290039980,22,52),(0x2f9cfe6aa90e072101698,22,53),(0x35c9dd7313b0dff4f89d8,22,54),(0x10952ad6163c6cf053560,22,56),(0x27f440c738f703257a888,22,58),(0x548e294734ae62f9228ac,22,59),(0x688948d288fd90b352aa8,24,35),(0x4d8826a3f00c43c33428,24,45),(0x39418870b01a9418e430,24,47),(0x120599eaa5c00671a439a8,24,61),(0xc3f50937b8d302591e0,25,25),(0xdb92ae3a90037857f450,25,51),(0xc061f3512a38e574fae0,25,60),(0x7a2a15c55330560dbca,28,43),(0x68c69320558d58b586a50,29,51),(0x3f682a2db947fb601390,29,54),(0x1b8dc6a8c4403bd41a388,31,53),(0x17c93780f3d977dbd7ed8,32,53),(0x2eb4a0ebebbb381cfbed0,33,35),(0x625b442a6918bb5d462,33,43),(0x2e4e32a383e2c197f6768,34,51),(0xc47c22cfdf8719d37d500,35,45),(0x9ad732ae3d9a7d17db398,35,47),(0x7123a13a7c4309bf35a68,35,56),(0x356b39caa50cd04303a74,35,60),(0x7078e57fde8e86017b2bc,35,61),(0xdbfe6d2dfd3ebfddde5e,36,43),(0x92c5ea22922f1c6dd07e,38,45),(0x24b90a5eba70013754,40,43),(0x4ad1f2c1ff26887010,41,51),(0x72485e2b7bfbd1c793,42,43),(0x76d518379f0caf00b1c,43,43),(0x2ddb1d7d8f74e763c5a1,43,47),(0x63c946e57c8cca337980,43,51),(0x3ba02ad9dc9a05bbd26f,43,52),(0x68e4eaaaca9b35494291,43,53),(0x3d047401e4d2cb347477,43,59),(0x84446fd4ef7c8c667c17,43,60),(0x53d88ca9ec0500817cecc,44,45),(0x169ccae7509ebd5a34c09e,45,46),(0xb6a35a1bd58e5e8147c3e,45,53),(0x1cf0f85f5c47219654c228,45,56),(0x10a75aa3b464be91fde002,45,58),(0x766250d567fbed96e8102,46,52),(0x9e3a2c79153c5664779d6,46,59),(0x1d18a5d65afc1cf129b30c,46,61),(0x2876d6ff0e9c70610b42c,47,51),(0x19dd16133a5557f3c1ec56,47,61),(0x68d383259e7107bc1650e,51,51),(0x9ee62fde2533b3d9380e4,51,53),(0x7bd11b297fb56ec0e2e64,51,58),(0x8c8ceb5de0057bc3b126a,51,61),(0x3db0f23b02a129d96517c,52,52),(0x7b6dfeb4cc1e434b59702,52,53),(0x7f1e91feef5927cc31e28,52,58),(0x11d9460a9ef813345098fc,52,59),(0x18bbf1775b1f9635afebe,53,53),(0x1d4c58490a0e89b2a738c,53,55),(0xda921a983870b170997b0,53,59),(0x20333f677ac5081743b4ae,56,61),(0xdf2383e0de92e9756f382,58,59),(0x6ac4db15d4d190568ac70,58,61),(0x8bf67bbba70d48857ba7a,59,59),(0x64ffe16a83cb3e19d3746,59,60),(0x720bafe0b7add132ff088,60,61)]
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
theorem conclusion : AffineWireTree.Solves t3980 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3980

namespace W113Vega13.C08.N3984
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3984.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x860be61c707ee2dd17d79690,0x110201010001,[.raw 2 0x35fddfd 37 0x7d3f643e193b01963a02f7357d346431642f122b032a502002981d0a11079d1b0139020104]⟩,⟨2,0x60cd4516d7f317be06300a30,0x110201010011,[.raw 2 0x35fddf5 31 0x4b3b4b384b354b344b33062b01290196240a21781d1e191e10039019013902]⟩,⟨2,0x4993072f7289c3707fb2b48,0x112001010001,[.raw 2 0x35fddfd 8 0x13d020139020104]⟩,⟨2,0x1de50c1b32cb5734f4b878da,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x20ff86c663da9b4d69d22d8e,0x10210101100,[.raw 2 0x3df775f 10 0x13702012d020c020106]⟩,⟨2,0x456449e66e3682fd827c456c,0x100101011002,[.raw 2 0x37ddd7f 32 0x13f0219380e2b022a01290126058a220a1a1e1601821501821401820e05d517]⟩,⟨2,0x81be2da4658ae2819e78f28,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013702]⟩,⟨2,0xd85d7d0e28d34f1044d03b6,0x1110012000011,[.raw 2 0x15f7ff5 12 0x135020104013c0134012e06]⟩,⟨2,0x330868959693411450a18ad4,0x1102111100,[.raw 2 0x3f5f55f 12 0x13c0134012e060135020104]⟩,⟨2,0x126286af93fb29897aee31aa,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x7016dd8e49e9ae12800f39a,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13702012d0223020c020108]⟩,⟨2,0x140e8e875cf38e16ce550f72,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x84c2afa25a8831074f70e0a,0x1120111100,[.raw 2 0x3f5f55f 25 0x1963c7d2e062b01263c1e0a1d0a1a6e1802ac110135020104]⟩,⟨2,0x4f413d107dc933b5478b72de,0x1000120111100,[.raw 2 0x1fdf55f 21 0x2d3e3234022b021f141916181410020f6911013002]⟩,⟨2,0x2835a9e4812fd8ec15ba6af4,0x1110021000001,[.raw 2 0x15fdffd 25 0x13502053e053c0538052c0527021d041a021902180a010f15]⟩,⟨2,0x403ce2597e20bb6058e306b8,0x1100101211000,[.raw 2 0x17ddd7f 34 0x12f0201963c01963b01af3a193001af2e062b012a141a32193c160a15320e02de19]⟩,⟨2,0xae94a83320187fd5c4b100,0x1000101211100,[.raw 2 0x1fddd5f 8 0x134020130022204]⟩,⟨2,0xbecdf6d885a938c62ec4b4a,0x110120001100,[.raw 2 0x35dff5f 23 0x13e0201290521051e0a1a2019051705150511050d6913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3984.length) := [(0xa7a0c21e9c056bc2af08540,1,41),(0x9a55c2a3ef1d3459d504dac8,13,35),(0x351448757bf1394ecc7c9c,14,22),(0x795fb31ad8447418165b5c0,14,43),(0x558192c49c3dd7dca55707b2,14,51),(0x7c2fc101eb14d9002df0bf70,14,52),(0xa30328e7de389e1a41fb17d4,14,53),(0x170c2a2be806704af5d2f22c,14,59),(0x8b6142388f19267c4fdcf418,14,61),(0x60aa1088b114f7eb465e7da4,15,35),(0xb3ba1b1226ab9f34df4383e,15,52),(0x41b3b0ece486671def98284a,16,52),(0xa4129904027a2f90b04bfe9c,16,62),(0xcedc430c35f6e93d2a9cc84,17,17),(0x43c6e6a14ff657532835d58,17,43),(0x5ac66b713f5c2b184097f8c,17,47),(0x7a1c142ec00f3d7e0fc2e214,17,52),(0x3a35e3ff697525d1bbe777de,17,59),(0xe895761726a8a259052286f8,18,35),(0x1a9c9b8c0f72d3bdba45fbc,18,43),(0x3f2cb8ca3fbf40f23cff532,19,43),(0x394cfcc20749ac891d4b1a02,19,56),(0xac3dc9ea64143900a053cd70,20,35),(0xd204c3599e137e82262fa72,20,58),(0x663388addaa0474754f3e084,21,58),(0x8a9a404f38232bd99360f96,22,43),(0x470448f33c2c842f91bd92fc,22,56),(0x8d16fb6cadc4c86b10e518ee,22,58),(0x63574c383286857003c7806c,22,61),(0x79e7565db76765ae92afd66c,24,24),(0xf3fdc965568df7c53c529578,24,35),(0x75688bcfa80ce9ca25770c14,24,47),(0x1e8f17453bcbf32d766b7e72,24,52),(0x147a145f12e3c7f5fda6d926,24,62),(0x1f807802c4003fb02a08ede,25,43),(0xf2ade211ca304afc96f9e382,25,56),(0x181a01f95223b242574ab0a2,25,62),(0x2007020f1c153c157f536fd8c,26,35),(0x2ac5c92addd53f5f23bc6dea,26,47),(0x7914cae015b8898985f6a03c,29,60),(0xbc67da2ec73614874f4e3160,30,63),(0x543a2cc6ec7314f0c8fef4c,31,53),(0x8b41efde424cd43f773045f2,32,60),(0xd5b2fc281a578cee1b1f5d0a,32,63),(0x45110d5ff13e841be7ffabfc,33,35),(0x1e8d7e8397e87c21d1c5360,33,43),(0x187528bdf6da1e4bed9eeade0,33,59),(0x1171c9ff170486fb5296ffb2c,33,63),(0x11b04d920f9528caa905e1a4,35,40),(0x196c3388bf4611e4fe3e0170,35,41),(0x3bf07a651dbb9152c7b840ee,35,42),(0x78e625afd7e17969ad72a19,38,59),(0xff9306925d866db5d38bf90,38,60),(0x3b4a18d54f33f8da3cc2073a,38,63),(0x1fa417b65b18851857725705,39,58),(0x2bcec1b6b6269b98b314186f,41,63),(0x8b641119a8972d607d7f0d4,42,51),(0xe89f53d2ec7fe085fa7809c,42,52),(0x1cfc29936ff686554b062b3e,42,56),(0x1f801296c38752a9f7f12615,42,61),(0xf4a03c234fb50c80434589,43,43),(0x5c03bca76569ba7bc12a11d,43,51),(0xf012c2249681ce90857c8df,43,52),(0x4608ec5f898b3bbdfc952f9f,43,63),(0x91b5dd1f5c4c4358b4e10d2e,45,46),(0x42ea614cbc9125140dab0b2a,47,47),(0x40dd2c726410cc217e126793,50,53),(0x387b51166be84f05a4cb616,51,53),(0x88642367f11323df01aa480,52,54),(0x8203645bf79f59bfc2c79373,52,56),(0x354f8b9cde5cbd5751cc855a,52,58),(0x1a92dd3d2e55930c25f8a1997,56,57),(0x36bfb44d466cacf4eafe32dd,56,63),(0x132aa534bf7e7ef4975d8b912,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3984 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3984

namespace W113Vega13.C08.N3985
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3985
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3985.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xeaa4b90c27c066988eee,0x110201010001,[.raw 2 0x35fddfd 35 0x413e193b553a053701b4355a342d2f052d082b1a20081f7c1d101203901b0139020104]⟩,⟨2,0x51ba99d5223caa968550,0x110201010011,[.raw 2 0x35fddf5 31 0x4b3b4b384b354b344b33062b01290196240a21781d1e191e10039019013902]⟩,⟨2,0x3515d39e41723ded8c28,0x20110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0xa9edd22f33981f227476,0x10210101100,[.raw 2 0x3df775f 10 0x13702012d020c020106]⟩,⟨2,0x2c4d428a194197e4844,0x1010210101110,[.raw 2 0x1df7757 30 0x1e3f053805352d342833022b052746240219021528141610018c19012d02]⟩,⟨2,0x9ba04fe569009e76395e,0x110021001011,[.raw 2 0x35fdf75 29 0x13302193f283a19380a350f2d012b061934181013020f0c0e140b7819]⟩,⟨2,0x1d9a5839802a85713475c,0x120101010001,[.raw 2 0x37dddfd 35 0x413e193b553a053701b4355a342d2f052d082b1a20081f7c1d101203901b013f020304]⟩,⟨2,0x108d6d71ea5236aca2f66,0x110012001011,[.raw 2 0x35f7f75 10 0x13302013f0134012d06]⟩,⟨2,0x1b2a9a6e3ef0089d9aba,0x1000120111100,[.raw 2 0x1fdf55f 21 0x2d3e3234022b021f141916181410020f6911013002]⟩,⟨2,0x9c7d3c9fb24601fcf2c0,0x1100101211000,[.raw 2 0x17ddd7f 26 0x12f024b3f4b3c323b3230192e062b012a0a1e0a161415019615]⟩,⟨2,0x7afa7ffee8932c2db346,0x1102111100,[.raw 2 0x3f5f55f 12 0x13c0134012e060135020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3985.length) := [(0x24b83dfb95e14351d82e4,1,25),(0x89c6cec7037530e7ecac8,1,32),(0x1b5100ce2fb7639b55caa,1,54),(0xb2f2cb58657d1530d5a74,1,56),(0x3653bdca0a399303e0628,1,61),(0xb921e4225ddce34ab7184,3,45),(0x2361b3cc1b8ee45f4d8c6,3,47),(0x196806f1532c4d74795b66,3,62),(0x17b2972f768bcef53f14,11,52),(0xcd122745e7fc89c17a90,13,51),(0x10a83f15f27eff6fde20e,14,46),(0x197e589997a66a98cda94,14,52),(0xa93d19742d6f9e6d5ce,14,53),(0x395d3fca54ed3aa69c86,14,59),(0x25baead49d68915d8987a,15,51),(0x2749b7b73bdb6fa0f1ac,17,43),(0x11709c51d020fba243806,17,47),(0xcd479c37499eaca31740,17,52),(0x5d761698c988e3204406,17,59),(0x8f33dd94770d47b82b02,18,62),(0x1f3663e00d92c4e6f3310,19,35),(0x11a44476cf194a87b6460,19,56),(0x86d60b13e203416ef9644,22,35),(0x1c3844f607445789c0f06,22,53),(0x19f181635e082a41a98be,22,56),(0x155168555fd2659a44c04,24,60),(0x128b07ed98a32d735c34,25,25),(0x466ebcf69b6753eeaf5c,25,43),(0x3656eaa3e6d94c71a4756,25,51),(0x7f433b24addd2213d42,25,58),(0x1df76987706174fb36a22,25,60),(0x14454ddf33cc1afd83c4,26,51),(0x38ef596f78400d49407c2,26,59),(0x944034e505b2615029b0,29,35),(0x59062589ccd1b301684,29,53),(0x87abd43bf5ab64f47b0,30,43),(0x38baaeaf444a38ded2270,31,35),(0x4cef55e9891032df38a0,33,53),(0x1720bb29a7739f1daec434,35,45),(0x4bbc3b57e27de895f0c8e,35,51),(0x116d79771fd9eea7a0174e,35,52),(0x53da2bdabe49c54a800f6,35,59),(0x1101529c1b584011a6c6fe,36,56),(0x2049ad018a046cabb29,38,43),(0x9851d278f61a011b737,38,51),(0x77bb8f0a28812a841ae,43,43),(0x3b72875e0b81b82fb9de,43,45),(0x2de35a3a34cc203bf12a,43,47),(0x13eb4dcff852a458e943,43,52),(0x1c107570daee5e97cda1,43,53),(0x1b22432e5ee2aa915dee,43,54),(0x7d22655cfdde4149fdf2,43,62),(0xf3e20c1f1e39cf370847,44,51),(0x15c6870cc5f1fd014d1f2c,45,46),(0x2e1bd4213c7b6a1eaa70b,45,47),(0x840eefa3d3b81d9a807f4,45,52),(0x8958e6541851d63af5ec8,45,56),(0x3e4bf0551e22e056b1a6b,45,62),(0x5020a347bff2cf94b5442,45,63),(0x65181b94d9f9b253bc76c,47,47),(0x6862b707f36654337ac0e,47,60),(0x9f647626cdad196e7604,47,62),(0x49cfd40d4c12d38121f03,50,61),(0x3d4bbdb132ecfa5cde049,51,51),(0x7fe72d4e4bb37399b18cf,51,62),(0x56460eb8696b34ac83586,52,56),(0x1ae5cb43b4ea87d382960,52,58),(0x599fb7c83c311b030857a,52,61),(0x38bfaf187f61aeb227158,52,62),(0x1b7efb8fc53aedc387916,52,63),(0x4679b7090605e698129c,53,53),(0x7eafacc914506463f59df,53,56),(0x837f4d4be5564f8de6f19,53,61),(0x43e722a47bbc63fbb0737,56,59),(0x42d0a2f0cf7592a733f60,56,60),(0xb950421e471ef9a4341c,58,58),(0x56f2850aefb0845a3c278,58,60),(0x8468055c66ade902b38f5,59,61),(0x323ef4b92b764f68c109d,59,62),(0x7e9c813a3e75f956d350b,60,61),(0x5f88f0b43fea1ef7c2b46,60,62)]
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
theorem conclusion : AffineWireTree.Solves t3985 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3985

namespace W113Vega13.C08.N3986
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3986
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3986.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x14fdccf9ea6233402c1e80,0x110201010001,[.raw 2 0x35fddfd 29 0xa3b05380f371e350a34052f0a2d012b02200e1d021832170139020104]⟩,⟨2,0x4cb0768f91f727d483ef4,0x110201010011,[.raw 2 0x35fddf5 35 0x643e323b01963864356433322f082b0329322702ac241e21018c1d141004f11b013902]⟩,⟨2,0x427b2f7fe8d1a7d5b2af8,0x1120111100,[.raw 2 0x3f5f55f 25 0x1963c7d2e062b01263c1e0a1d0a1a6e1802ac110135020104]⟩,⟨2,0x2d7e6e1e8c671b6be24ac,0x1110010001112,[.raw 2 0x15f7f57 10 0x13202013e0137012d06]⟩,⟨2,0x2137e6083dc7a61f2b810,0x10110201100,[.raw 2 0x3dd7f5f 8 0x13702013e020b04]⟩,⟨2,0x40cc901b72cbd9db13054,0x10210101100,[.raw 2 0x3df775f 10 0x13702012d020c020106]⟩,⟨2,0x6b707f7b6a33fabff8eb0,0x1102111100,[.raw 2 0x3f5f55f 12 0x13c0134012e060135020104]⟩,⟨2,0xe9671010fa38287b482a4,0x110021001011,[.raw 2 0x35fdf75 21 0x13302053a0538052d0a2202190618020e0a0c0f11]⟩,⟨2,0x27a4e93fa0e6ec611b4d4,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013702]⟩,⟨2,0x56a2f1d7eb252b22e3000,0x1001010101112,[.raw 2 0x1f77757 31 0x13e013c0132060a3b05380f371e350a34052f0a2d012b02200e1d02183217]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3986.length) := [(0x2c7825c04673bb77171a20,1,29),(0x65182598b24a06caba3368,1,56),(0xddf098c5d17be3f3a4a798,3,35),(0x83041d09e23f8cd051c8f4,3,47),(0x569e0d341375b4b7b6e100,11,51),(0x260b0894b53a534f1d3e9e,13,60),(0x49376c46bfe958c80a372,13,62),(0x6b46f186a2738c91d4c20,14,51),(0x10a62e8c461fdc942c2b74,14,52),(0x25dab8af01b66fc2d84ee0,14,59),(0xa4bd6bddc4bb3a8f51932,14,62),(0x8085640064175330b086,16,43),(0xba6359626869084ac37a,16,45),(0x153026507c5a648bf0c4e,17,43),(0x35ab808a439f522318314,17,47),(0x1e2389d1ea6e65b52cab8,17,50),(0x8e535286ada1ed6be82c0,17,51),(0x714d836c9e102190f242c,17,52),(0xf15e6cf5ab1312ab23e4,17,59),(0x480ebd38245290216ef4,18,43),(0x4f30fc55bcfdea1d5020,19,43),(0x11f664eaea48d248f0616c,19,62),(0x7a7a4b32002a0bdcf7e20,20,45),(0x168d82df1f520ea059ed88,21,53),(0x486edcaf58cc6b60cb3b6,25,60),(0x5d101814e359dd8d80736,25,62),(0x426c4bdadecef894f4e9ac,29,53),(0x1f3b8dc5a500e054b78698,29,59),(0x13db8365ed65f7f186df2,31,43),(0x39aee7aafbbc99fb2e1e4,31,53),(0xcce930655139d64ba90d0,31,56),(0xb442e8442a236bc0bdc2,32,43),(0x123db6716cc85090ad1154,32,53),(0x315d6a40e9c3b355904e22,32,59),(0x392516d0f638f2a289bdcc,32,60),(0x86ebb37baac0d61481e,33,43),(0x2c7ed153a2cc61947d101a,33,53),(0x457c3da49e9c67661485e6,35,45),(0xf8f0624c6210a2072a48c4,35,50),(0x7f79767605c71e09fb7424,35,51),(0x1b6b059411c45748df8334,35,52),(0x30c2ea1985d303519f1ed4,35,57),(0x3ee3c4b9bbf3fdbb831a3a,35,60),(0xfb92eff5c821771d456134,35,62),(0x2342cc381a18fbfa068360,36,56),(0xbe0ca91d5ddd324c21a7,38,59),(0xfaae2095885e0372aabc,41,62),(0x17ee7e8fb3ffdc2af35,42,43),(0xc594d9cbd5c9ef8f39c,42,53),(0x10edaccb5e16530920a39,42,59),(0x32c358bec7f2f139208c,43,43),(0x2573ad7e87f72186e5e52,43,45),(0x165d4fe274dee686beea4,43,47),(0x2492935300ca3c9f62793,43,58),(0x5ef3b829c4f694ce3eaf,43,59),(0x8b61620b729468f3c21560,45,46),(0x35ac9dbb5fd9f04675b24,45,47),(0x1733fabbfa0e2cfe65af6f,45,50),(0x197a2f63b13d7b9a0415b6,45,51),(0xdd0b0c0461bbea9e7cf11,45,52),(0x229bc9de6aaaf4842d656e,45,56),(0x195897362fe6f705ec9517,45,59),(0x448b8daffdb95583e10d5f,45,62),(0x21593184efbc07c8fd9542,47,47),(0x38a5db67d037e38c06637a,47,60),(0x3753f0b9f170433355e50c,50,56),(0x1c24346430e72b52049b7e,51,54),(0x23f001f16d796c2a136774,51,56),(0x1203f3f7391928be45387a,51,58),(0x113e5929292bd6e34cf05a,51,61),(0x2662b0a65590f911ca5596,52,56),(0xe8a83c343860a9e1c1207,52,59),(0x5011055f518b35735271b4,53,53),(0x93afd733f661683623d8,53,58),(0x1ecf0759ac4ec27b915d1b,53,61),(0x167cf1d6f89d641f6028b1,56,59),(0x3186822bf9fd68ec817489,56,60),(0x90a7fafe0c05371b2d991c,56,62),(0x61841bab7f7d94d6e48495,58,60),(0x5788d359b3768cf6bfa8af,58,62),(0x2ae9752c61dcfe8d59aec2,60,61),(0x480b2f7075924baa48a9bd,61,62)]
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
theorem conclusion : AffineWireTree.Solves t3986 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3986

namespace W113Vega13.C08.N3987
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3987
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3987.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x7bca1,0x110201010001,[.raw 2 0x35fddfd 29 0xa3b05380f371e350a34052f0a2d012b02200e1d021832170139020104]⟩,⟨2,15216,0x110021001011,[.raw 2 0x35fdf75 21 0x13302053a0538052d0a2202190618020e0a0c0f11]⟩,⟨2,0x2804e,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x1caa5,0x1000120111100,[.raw 2 0x1fdf55f 11 0x193d012b01261907013002]⟩,⟨2,48138,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013702]⟩,⟨2,0x24332,0x11010200111,[.raw 2 0x3d77fd5 34 0x1963c01963b01af3a193001af2e062b012a141a32193c160a15320e02de19012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3987.length) := [(3240,0,0),(8545,0,1),(8185,0,2),(8553,0,3),(6635,0,4),(8159,0,5),(7753,0,6),(8450,0,7),(8194,0,8),(7989,0,9),(8222,0,10),(8848,0,11),(8154,0,12),(4724,1,1),(7732,1,2),(7476,1,3),(8604,1,4),(7275,1,5),(8042,1,6),(7201,1,7),(7272,1,8),(7880,1,9),(8497,1,10),(8007,1,11),(7761,1,12),(3798,2,2),(8092,2,3),(8442,2,4),(7699,2,5),(7274,2,6),(8037,2,7),(7702,2,8),(7614,2,9),(7511,2,10),(8265,2,11),(7811,2,12),(3913,3,3),(7766,3,4),(7983,3,5),(7718,3,6),(7699,3,7),(7986,3,8),(7518,3,9),(8189,3,10),(7315,3,11),(7379,3,12),(0xae206,3,17),(0x3b78f6,3,52),(3281,4,4),(8250,4,5),(8998,4,6),(7863,4,7),(8245,4,8),(8550,4,9),(8599,4,10),(7751,4,11),(8331,4,12),(3953,5,5),(7508,5,6),(8056,5,7),(7871,5,8),(7715,5,9),(7442,5,10),(7899,5,11),(7842,5,12),(3974,6,6),(7947,6,7),(7513,6,8),(8276,6,9),(7045,6,10),(8423,6,11),(8493,6,12),(97533,6,43),(3858,7,7),(8061,7,8),(7719,7,9),(7956,7,10),(7176,7,11),(7530,7,12),(3922,8,8),(7712,8,9),(7449,8,10),(7908,8,11),(7831,8,12),(4132,9,9),(7475,9,10),(7739,9,11),(8259,9,12),(3890,10,10),(8718,10,11),(7722,10,12),(3361,11,11),(7292,11,12),(4048,12,12),(0x51f4c0,12,35),(4614,14,29),(30323,14,47),(13268,14,51),(27343,14,58),(0x21143,14,59),(0x6795c,17,35),(1736,17,43),(0xc35e1,17,47),(23774,18,43),(0x252b0,19,35),(5979,19,43),(0x28a69,20,35),(0x3a91c,21,35),(0x1f915,21,53),(6733,22,53),(0x609b2,22,56),(0xef560,24,35),(0x13c46a,24,45),(0x7627b,24,51),(0xf33c2,24,61),(0x45e24,25,51),(0x20390,29,35),(3620,29,43),(34670,29,53),(0x39013,29,60),(3188,32,43),(0x1a51c,32,45),(0xb86e2,32,61),(10261,33,43),(0x3adfb,33,53),(0x155bd5,34,51),(26370,35,41),(0x19d34,35,43),(0x14ab94,35,46),(0x85d1f,35,52),(0x112556,35,56),(0xd67a5,35,58),(1625,43,43),(31226,43,45),(42112,43,47),(55565,43,52),(68856,43,53),(52902,44,45),(0x583554,45,46),(0x4de58,45,47),(0xf4f6b,45,51),(0xf5b80,45,53),(0x1c1fb4,45,56),(0x199ec9,45,58),(0x1a149d,46,51),(0x281d52,46,52),(0x258c62,46,53),(0x50d706,46,59),(0x19b520,46,61),(1222,47,50),(0x147ac1,47,60),(0x22e651,47,61),(0x1bf3c2,48,51),(0x41cc9,50,52),(0x901b1,51,53),(0x44125,51,58),(0x8a038,51,60),(0x388043,52,53),(0x26658,52,55),(0x12c525,52,56),(0x2c061f,52,59),(0x1f2d26,52,60),(0x1f1544,53,53),(0x39410d,53,59),(0x12933c,53,60),(82239,56,59),(0x2ad336,56,61),(0x4fcde,58,59),(0xac0d9,58,60),(42146,58,61),(0x5d000,59,59),(0x26e534,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(800,![16,-4,17,-17,-18,8,25,-18,8,2,25,-40,-13]),(1277,![1,-40,3,9,-11,12,-12,13,12,-8,-12,-7,-6]),(0x4afbb,![2,2,1,2,-2,0,-4,0,0,-4,3,1,-3]),(2,![19,22,11,22,-22,-2,-40,1,-2,-35,34,14,-34])]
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
theorem conclusion : AffineWireTree.Solves t3987 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3987

namespace W113Vega13.C08.N3991
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3991
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3991.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,13401,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,892,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x38206,0x110101020001,[.raw 2 0x35ddffd 12 0x139022404013b0202020106]⟩,⟨2,14120,0x110101020011,[.raw 2 0x35ddff5 25 0x1935012b322402210a20161d021902105a015013013b020204]⟩,⟨2,89053,0x1101021010011,[.raw 2 0x177ddf5 32 0x373b193a1e3605321e2f3c2d012b021902180a10160e020d01aa015a1b013702]⟩,⟨2,40302,0x110101010002,[.raw 2 0x35dddff 12 0x13902240401380202020106]⟩,⟨2,61255,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13b0232361934012b012932240a1f1e1b0a107d11]⟩,⟨2,38551,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,36457,0x1000120111100,[.raw 2 0x1fdf55f 23 0xf3b053a0f361434012b1e24021e10180a103c13013002]⟩,⟨2,16102,0x101201010001,[.raw 2 0x377ddfd 23 0x12d0219351934012b19270221021916140c1028015013]⟩,⟨2,0x1afa4,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,23737,0x110021000111,[.raw 2 0x35fdfd5 21 0x136020f3b052d0a24021d02180217021402101411]⟩,⟨2,0x197fa,0x1001010101112,[.raw 2 0x1f77757 12 0x13802020201060139022404]⟩,⟨2,18268,0x1001010101002,[.raw 2 0x1f7777f 34 0x1380201fa3601fa340b2b012a14210a2001d21d0a190a186e100a0e03f40204a619]⟩,⟨2,64926,0x10210101100,[.raw 2 0x3df775f 10 0x13702012d020c020106]⟩,⟨2,75504,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩,⟨2,38674,0x1110021000011,[.raw 2 0x15fdff5 14 0x135020104013b012d0127020208]⟩,⟨2,10394,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,4151,0x1010010101112,[.raw 2 0x1df7757 29 0x5360f35143405330532012b0a2714241423161606101e014119012d02]⟩,⟨2,9377,0x1010210101110,[.raw 2 0x1df7757 23 0x19351934012b19270221021916140c1028015013012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3991.length) := [(4420,0,0),(9813,0,1),(9468,0,2),(10397,0,3),(9271,0,4),(10477,0,5),(8701,0,6),(10014,0,7),(10868,0,8),(9328,0,9),(10118,0,10),(10579,0,11),(9471,0,12),(0x4739e0,1,1),(9832,1,2),(9849,1,3),(9805,1,4),(9842,1,5),(9839,1,6),(9843,1,7),(9861,1,8),(9822,1,9),(9817,1,10),(9827,1,11),(9833,1,12),(0x18064a,1,14),(0x1ee7d5,1,17),(0x34a12d,1,35),(0x293de,1,43),(0x983a7,1,51),(0xe67e1,1,54),(60275,1,58),(0x2a59f8,1,59),(4632,2,2),(9903,2,3),(9859,2,4),(9939,2,5),(9171,2,6),(9604,2,7),(10902,2,8),(10212,2,9),(9630,2,10),(10185,2,11),(9631,2,12),(0x379fb3,2,56),(4684,3,3),(10330,3,4),(9333,3,5),(10486,3,6),(9539,3,7),(9566,3,8),(10609,3,9),(9399,3,10),(9422,3,11),(10078,3,12),(8698,3,43),(0x480a3,3,53),(4699,4,4),(10381,4,5),(9232,4,6),(10139,4,7),(9988,4,8),(8983,4,9),(10291,4,10),(10224,4,11),(9640,4,12),(4647,5,5),(10560,5,6),(9519,5,7),(9477,5,8),(10611,5,9),(9363,5,10),(9366,5,11),(10096,5,12),(4151,6,6),(9981,6,7),(11303,6,8),(9257,6,9),(10165,6,10),(10688,6,11),(9352,6,12),(4762,7,7),(10154,7,8),(10590,7,9),(9434,7,10),(9739,7,11),(9893,7,12),(3848,8,8),(9316,8,9),(10126,8,10),(8923,8,11),(10279,8,12),(3962,9,9),(10904,9,10),(10177,9,11),(9547,9,12),(4610,10,10),(9627,10,11),(9985,10,12),(4597,11,11),(10154,11,12),(4810,12,12),(0x87ab9,12,52),(0x53521,14,35),(9923,14,43),(0x1b1c4,16,51),(0x966e2,17,35),(11770,17,43),(0xdaf6f,17,52),(45727,17,54),(63102,17,56),(81601,17,58),(41824,19,59),(341,20,43),(37446,20,45),(48521,24,59),(86699,25,59),(41384,29,52),(0x4bc72,29,53),(7407,32,56),(0x1bdda3,34,52),(0x30a78,34,53),(0x1201b0,35,35),(25207,35,43),(0x17aaf7,35,45),(0x124491,35,50),(0x1f479,35,54),(0x179c91,35,56),(13837,36,51),(0xe6511,36,57),(0x12141b,36,59),(4199,43,46),(6027,43,47),(16908,43,51),(17350,43,52),(6805,43,56),(41130,43,59),(0x205f57,45,46),(0x346da,45,52),(0x205ce,45,57),(0xc91b3,45,59),(0x678be,46,47),(95721,47,50),(0x49b51,47,51),(0x25f0e,47,52),(30265,50,50),(0x2e11f,50,51),(0x139602,50,52),(0x67f82,50,53),(0x54661,50,56),(0x5145f,51,54),(0x21e37,52,56),(0x339cf,52,59),(0x139ebf,53,57),(0x6b9c8,54,56),(0x178de2,56,59),(0x48ade,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1e08d,![1,0,3,0,2,-1,-3,-1,-1,-1,-2,4,2]),(53157,![3,0,-3,1,3,-1,-3,-4,0,-2,4,-2,1]),(592,![32,0,14,-21,20,-23,40,-8,-34,24,-14,-25,14]),(435,![3,0,21,11,-14,10,9,18,-37,-40,23,-5,1])]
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
theorem conclusion : AffineWireTree.Solves t3991 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3991

namespace W113Vega13.C08.N3993
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3993
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3993.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x10a7b59457b066c790e2,0x121001010001,[.raw 2 0x377ddfd 23 0x1390219351934012b19270221021916140c1028015013]⟩,⟨2,0x2310d0863adf135212e,0x111001020011,[.raw 2 0x357dff5 10 0x12e02013c013a012706]⟩,⟨2,0xc7544a629c830874336,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13c02013002]⟩,⟨2,0x4a6b1e9ab41d3f1bc26,0x11011020011,[.raw 2 0x3d75ff5 10 0x13a012e012706013c02]⟩,⟨2,0xd29475257ebd3a823e,0x110101010002,[.raw 2 0x35dddff 12 0x13902240401380202020106]⟩,⟨2,0x77aeb8fbec6064e84c0,0x110101010012,[.raw 2 0x35dddf7 25 0x1935012b322402210a20161d021902105a0150130138020204]⟩,⟨2,0x1f3582d2fdfe2597918,0x1101021010011,[.raw 2 0x177ddf5 12 0x13c013a0130020108013702]⟩,⟨2,0x40e975bb90f42fa7ff2,0x1101021010001,[.raw 2 0x177ddfd 10 0x13c013a013006012702]⟩,⟨2,0x69c0820d80a11242782,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013c02]⟩,⟨2,0xb593dc0c21a55027bf2,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c013a012706013002]⟩,⟨2,0xb2ac128a403088b1e30,0x1001010111002,[.raw 2 0x1f7757f 35 0x4d8387d337d2f01af2c1d2b09260196235a1a14193c187814140f640d08811b013b02]⟩,⟨2,0x19fade34cb04483e9ce,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x78b4cacd3fd7bacbd8,0x1001010110002,[.raw 2 0x1f775ff 10 0x13a022204013b020304]⟩,⟨2,0x62b40a5eba0a9ba690,0x20110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0x33bada35e5c171f9a,0x10210101100,[.raw 2 0x3df775f 10 0x13702012d020c020106]⟩,⟨2,0x336432ffcf973350556,0x110101001112,[.raw 2 0x35ddf57 10 0x13b020304013a022204]⟩,⟨2,0xc2afa90705052408b2a,0x1001010101102,[.raw 2 0x1f7775f 25 0x1380202041935012b322402210a20161d021902105a015013]⟩,⟨2,0x210bf555b9a650d3618,0x1001010101112,[.raw 2 0x1f77757 12 0x13802020201060139022404]⟩,⟨2,0x1960c9d48a270d58a84,0x1001011020011,[.raw 2 0x1f75ff5 12 0x13a020104013c0137012e06]⟩,⟨2,0xbae7e84315c5a7622,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x13a020104013c0137013006]⟩,⟨2,0x43bb0166bb9b23ecc40,0x1001011020001,[.raw 2 0x1f75ffd 10 0x13a02013c012e012706]⟩,⟨2,0x4e77c300351f6f2096,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩,⟨2,0x4a2c049e07481e4114a,0x1010010101102,[.raw 2 0x1df775f 34 0x233c0a3b053919385a37553537341432032b282304203616060e01be1b012d020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3993.length) := [(0x1c1095fd70388405b350,1,17),(0x15da4e3cf30038422f6,1,38),(0xf6f1ae6d4c1df51671a,3,53),(0xaffbdca749d2a7331aa,12,43),(0x61dea4edde0e5a218b8,14,14),(0x23975a61861175b70c4,14,35),(0x98c9a780aa0a6ab528,14,52),(0x9febf14086d1eb77ee6,14,54),(0x5fb7701dd4cf92952c8,14,59),(0x653e3a8f9fdb86818a2,15,56),(0x10e018333c36c900802,16,51),(0x5d4653bf7c32ac9d9f6,16,52),(0x8554f599ddf8125b598,16,56),(0x64ca3df576ff51dc6340,17,35),(0x25c3c0a973040430704a,17,52),(0x12a663219300b908ed16,17,54),(0x23300cc361939f04c20,20,25),(0x13a2b98e3dc099536980,20,35),(0x464bc45b62850ed0550,20,47),(0x8011648fc7479cffad8,20,51),(0x1bd38906863e31ba3da2,20,52),(0x4e65520093ee0077802,20,53),(0x11822e2bb0e028a71d30,22,35),(0x20f27dc7cc07605ecd9c,22,52),(0x18328684a0ec0c49c73c,24,45),(0x23e4ce0dd57c043f4,24,52),(0x820052d39f7e3e7ed74,24,56),(0x2ffc0d429dda46225bfc,24,59),(0xfabbd3345a390cf36de,25,46),(0x870d7d13e0eaf57b142,25,56),(0x24acf6b3a03c6b6ee664,26,35),(0x508b57e1d576c4805f22,26,56),(0x19261000b895e35df0b2,26,58),(0x237d8939b49b588262a0,29,45),(0xd1018e075ee0f974d32,31,59),(0x263e7000ddaf7e4f0c,32,45),(0xa4791f8bb2659f20b86,32,51),(0x2f331cf635fa10226d6,33,59),(0x38137b2729fe778eb696,35,50),(0x2698dc961398400784c4,35,56),(0x3b3a6e04919dec71bc,38,51),(0x192b869abf3c7c94c86,38,52),(0x70aca7625840542fb61,38,56),(0x2d621310ff5ccd76365d,39,45),(0x5211c1e11f789374ac61,39,56),(0x57abe3ca2445d692274,43,47),(0x2a3a20a69498678eea3,43,57),(0xd81769f23fb8ce9c23,43,60),(0x21a84e0412afb064f8a5,44,44),(0x5a30a10ce7731947f2c3,44,58),(0x2a7057cf7a810618e3e,45,55),(0x293d17647608323b94a2,45,57),(0x499d0352c1065841dcc1,45,58),(0xc8ee1cc2b531a2df6e5,46,46),(0x424e36af4db9a98be1e3,46,58),(0x377f3da361230f5fab92,47,47),(0x26bc99bd9e8a81068f21,47,57),(0x14300dc7961dedca89ff,49,52),(0x129ecf351a2322a5caf2,49,56),(0x4682c126c3dd164dd16e,50,51),(0x1cd8b76c7330246b3808,50,52),(0x110a8af313cd3ce03173,50,53),(0x17e2f7e91d17da937093,50,60),(0x392182bb0ee4e2f409c,51,51),(0x426456b1e5e6871fcb99,52,60),(0x472122390bbbb96c2520,54,56),(0x27d16d3e4011bf5c12f4,54,59),(0x24e62acda9c6ae60f875,55,55),(0x567f18789bcfbe5af89e,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3993 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3993

namespace W113Vega13.C08.N3994
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3994
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3994.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x10e309ef8cce29ef806ad966,0x11012000011,[.raw 2 0x3d77ff5 21 0x13c020f361434142f012b021e10110810020e3c11]⟩,⟨2,0xeceef4aa14e793c5a78e026,0x121001010001,[.raw 2 0x377ddfd 21 0x13902193c19340531012b022102190c1416103c11]⟩,⟨2,0x30cb8d0453af1fd31b85b9e,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x609b34583d9c20c71e288bc,0x110101010012,[.raw 2 0x35dddf7 25 0x1935012b322402210a20161d021902105a0150130138020204]⟩,⟨2,0xaedef3ca52e97793aabf34,0x1101021010011,[.raw 2 0x177ddf5 10 0x13a020b020106013702]⟩,⟨2,0x77b3320c51ed1cfbc438d12,0x1100120111100,[.raw 2 0x17df55f 27 0x2d360533282f052d022b0219241804111610020f500b5f17013c02]⟩,⟨2,0x2fcf8b65409ffb8c5de6234,0x1100102111100,[.raw 2 0x17df55f 21 0xf361434142f012b021e10110810020e3c11013c02]⟩,⟨2,0x8205446e87ac6688307b704,0x1001010101102,[.raw 2 0x1f7775f 25 0x1380202041935012b322402210a20161d021902105a015013]⟩,⟨2,0xa2d55226b383af4990bd626,0x1001010111002,[.raw 2 0x1f7757f 35 0x4d8387d337d2f01af2c1d2b09260196235a1a14193c187814140f640d08811b013b02]⟩,⟨2,0x2c987e7893d88755cea3f6,0x101201010001,[.raw 2 0x377ddfd 21 0x12d02193c19340531012b022102190c1416103c11]⟩,⟨2,0x1f6eeeedad5264a92b85f4a,0x1110010001112,[.raw 2 0x15f7f57 12 0x13202013c0134012d022208]⟩,⟨2,0x1b8120aed7a276665176462,0x20110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0x5b2d257ebd38686f7d7e69a,0x110101001112,[.raw 2 0x35ddf57 10 0x13b020304013a022204]⟩,⟨2,0x3538ca4585f0e1763787e46,0x110101000112,[.raw 2 0x35ddfd7 35 0x13b0204d8387d337d2f01af2c1d2b09260196235a1a14193c187814140f640d08811b]⟩,⟨2,0x210a84f663d334b152199e,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x64edcfc7988cedd4d9487f0,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x340b1bc81cbd5f7256ef680,0x11010200111,[.raw 2 0x3d77fd5 10 0x13c0222020206012f02]⟩,⟨2,0x8053c55db9f24980bf4bf8c,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13a0201040137020b04]⟩,⟨2,0x2aca1118e30061ecf5030a2,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3994.length) := [(0x136291a139a254dd83c38950,1,14),(0x689aca5abee795c6b7d708d8,1,17),(0x84f0753f08db5cc60b5d5c,1,38),(0x157381b8b5c012e15473f74,1,42),(0xa9438004432212161a64d70,12,43),(0x7cf1caf2661582111a09eec6,12,52),(0x593bf596f5a70f69dea494,13,43),(0x89cef7d332427e7561cff6,13,45),(0x47266b6dde0faaf2b3900e4,14,14),(0x38c07a51c35dc14b9e69a14,14,25),(0x1475dfacb8126ad1925b8768,14,59),(0xab01a62ba507c3c3319cb06,15,56),(0x6da8e0ed596093b7893b948,16,16),(0x244b92dc498f0cfbd177074,16,32),(0xda7fff869be4ec312c04c4,16,43),(0xc3676235f928bdaa6f98a0,16,47),(0x125c06f5aeb61c04a3094686,16,59),(0x18f274c1b4ed5194dd1033b0,17,17),(0x30e454f9fc1c856d2bd1bd2,17,43),(0xe253dfaf63a30acaf7d7a98,17,46),(0x1e97dcecf618e5dd47cdba6,17,47),(0x116897f1ca20e2f8e93f4810,17,50),(0x228a59e994a1494b63a306,19,43),(0x6ce10ee9f63333430f916a4,19,58),(0x102b222a64fb751d64a0b804,20,52),(0x16c9b5c0deaf08a6991102ba,20,53),(0x80520cf11edd12bca54c536,21,52),(0x78882c0548c6730cc07aab8,22,53),(0x1fcd70a0676919dd6eeb90b8,24,35),(0x287fd9460563abf2d89154e,24,46),(0x1f25a8f21229686b193bc42,24,51),(0xe1f2f474ef65d19cdbf8eca,24,56),(0xd6406986ea948d3fbd56322,24,59),(0xe48fba69f2cdacd3422050,25,25),(0x2dddbff3940f073bc510cb32,25,46),(0x2a1d2345a8008f682b9e6f58,25,56),(0xfe7fd6f38bb3ccd705f5c62,25,60),(0x2be09ee258cca7a8f35ec288,26,35),(0x1d18994bb65f737d92a094a8,26,56),(0x130231e499508f9121474346,27,45),(0x103ae83ff163982513e1682,29,43),(0x19e176034a45271d45d16fcc,29,45),(0xc728d7e3c94339759d7579c,29,54),(0x35cfd7345990f6c9be92b4c,29,58),(0x47e430e1ef492606e0e6030,30,56),(0x2dd5abd5174258906c35f74,31,57),(0x5144194a0b4a0fed0122154,32,47),(0x74181b8f4c0e88f216a1004,32,50),(0x91b0d3d3b0932860b712124,32,51),(0x2717877b2c4e20dae5a7caa,38,45),(0x43d3808510461146189ec4f,38,56),(0x4f3a849035cbb7f78c3698,38,59),(0xaa4c8a6c7dacfecab3837,43,43),(0x2bf33ce639d08b85811b308,43,45),(0x1c6a93dd5267c0b4715dbef,43,47),(0x31e85c75613c4e63819bd45,43,50),(0x358e3febe7a0569652c37b,43,56),(0x38571c04e68eff57ea5a7d2,43,57),(0xc89cdb4ba1fcf26b2aef3ae,44,51),(0xb408cc8cb8982f2834608e0,45,48),(0x43960b2263a6c7b42a482850,46,58),(0x236e511b0a94d335709b0c51,47,47),(0x570004fd7e78ef49b0754501,47,57),(0xe93b6c7dc1308f8330c50a,49,53),(0x31f4aa0b72fbe3fbe289c279,50,50),(0x26c1c5541249358bfbb4731d,50,51),(0x17efe4817c9d13b3d6fea18,51,51),(0x1cd418cd37b41fd9b9e79864,51,56),(0x2a3ecf8524a66083552db15,52,52),(0x2327a62a69169d7cdf29b98d,54,57),(0xb8e1f28c1c453d1fdcb84b6,56,56),(0x7829fd301669f99a6d24ad0,58,60),(0x196ef4ae8adbbc589b55f167,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3994 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3994

namespace W113Vega13.C08.N3996
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3996
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3996.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xb4bf910534742906132c,0x121001010001,[.raw 2 0x377ddfd 23 0x1390219351934012b19270221021916140c1028015013]⟩,⟨2,0x7b98d38e3f431e4f8e60,0x1000120111100,[.raw 2 0x1fdf55f 33 0x283b05364b3532340533022b28270a24021938180610020d018c0101911b013002]⟩,⟨2,0xb49c4b2ade1e508651ac,0x200100111100,[.raw 2 0x3fdf55f 23 0x13b02053805350530052f021d0214040e020d0a011413]⟩,⟨2,0x1dd5981e430302001f0c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13b020c04013002]⟩,⟨2,0x772c18ff2b55bc840904,0x110101010002,[.raw 2 0x35dddff 29 0xf3b0f3728350f340531052d012b0a240420181d461501380202020106]⟩,⟨2,0x4db1cbba44f6ff37b5cc,0x110101010012,[.raw 2 0x35dddf7 25 0x1935012b322402210a20161d021902105a0150130138020204]⟩,⟨2,0x56da85dc993f3c772d18,0x1211011000011,[.raw 2 0x1d75ff5 23 0x53805350530052f021d0214040e020d0a011413013b02]⟩,⟨2,0x44cd4152203702cda900,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x5fdf2c442c7a07889428,0x1000110121100,[.raw 2 0x1fd775f 33 0x283b05364b3532340533022b28270a24021938180610020d018c0101911b012e02]⟩,⟨2,0x81c96c312321ce2443c,0x1000110121110,[.raw 2 0x1fd7757 33 0x283b05364b3532340533022b28270a24021938180610020d03ae0101911b013902]⟩,⟨2,0xddd9447b33e08517298,0x1001011210001,[.raw 2 0x1f75dfd 39 0x6eb3801e13601e13501c83403a92d362b122a47265a2006fa19641701b4150a1118b51b013a02]⟩,⟨2,0x1d2d69db757def8c5bb4,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x5164197d8c7019f626c,0x1020110101110,[.raw 2 0x1fd7757 23 0x19351934012b19270221021916140c1028015013013902]⟩,⟨2,0x24715fe37a4e3d8deca8,0x1001010101102,[.raw 2 0x1f7775f 25 0x1380202041935012b322402210a20161d021902105a015013]⟩,⟨2,0x7bc392845772b7126d8,0x1011011200001,[.raw 2 0x1d75ffd 33 0xa3a41392d38233737352334052c012a0220081d16190a151414691b013b020104]⟩,⟨2,0x50508a9610a4c28099a8,0x1001010101002,[.raw 2 0x1f7777f 27 0x13802193b23363234022b0f270421221d041804150e10100e5517]⟩,⟨2,0x159a0998e46d22482590,0x1001100111002,[.raw 2 0x1f5f57f 27 0xa3a19380a34052f052d012b081d021806140211140c1e17013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3996.length) := [(0x32d9690bdb935d69c0a8,1,38),(0x1ef44d3764bd195ccefe,1,43),(0x155c864327cb8ce99a548,3,25),(0x5056b61dc8c44e9da8fe,12,43),(0xd83cda8bace8aa7f9ac,13,47),(0x14247993c45837ca05370,13,51),(0x19c53f254f40f0f31ed4,13,56),(0xbe0bfe38c0645f11b298,14,14),(0x5f6826be903f1e3a5dc0,14,26),(0x8607914bc48f2cc8a63c,14,52),(0xad94266f58727a02360,14,56),(0x50ea58c4f4fa3695dfc,15,59),(0xacb097cc9932eb6e6a94,16,53),(0x20b3522d467b9a0fc24fc,16,59),(0x61d5ce05e8ab21b5c974,17,46),(0xdf36beea83fe04ae2e3c,17,51),(0xaf181bd7686bf9ec86f4,17,52),(0x37fabbbbe884add3029c,17,59),(0x84340ee576519c1b8224,18,51),(0x26fe40eb21b56fec2074,20,53),(0x86444c8b9f0d05568fd4,21,45),(0xd7216ab0691a52ea9c34,21,56),(0x2c193a3656b95b75c2b0,21,58),(0xa6fcfeb9f6ba09e15b10,22,52),(0x8eb003519c61489a47f8,22,56),(0xb3b8dfb239356c5bace0,24,25),(0x2d9b485326306c41f6a,24,43),(0x20eafc7492c4755d31f64,24,45),(0xec4bcd07da104b9bbd68,24,47),(0xd6188b5675609e40a228,24,53),(0xf495c1558719f90dc20,25,26),(0x17026e852500082eb46b4,25,46),(0xb8122b3051f8ec9f2754,25,59),(0x17d298de20ba29f0ed82c,26,52),(0x2e4a947b3810c12564408,26,56),(0x149a2a12a5a92f991db34,26,59),(0x9dab3a586c3573061350,27,45),(0x202f28883971a04304e0,27,52),(0x9f5e9202baa870e87f54,28,52),(0x38821bacb298a5aaf1f8,29,29),(0x10ac0bd1778f4e2532ab4,29,45),(0x3506ca2e1906195c52bc,29,52),(0xe511edf7d2c2d2fcda38,30,52),(0x712d00b2e62c3ffa05e8,30,58),(0x236c624857137166fa81c,32,45),(0xcc8a99d3667892ee37e4,32,56),(0x2cb0d8bcad8b233817a0,32,58),(0x7abecd6a0bb20fd4b550,32,59),(0x33cfadbf17330ace9ff4,33,51),(0x183717aed3c90a284918,33,52),(0x16c7530d9e096bac66dc,36,43),(0x2ae936361e40b670aa36,38,52),(0x3615f3de3dd0b8a590a8,38,56),(0x775fa39ae964efe031e,40,51),(0x27005f44b592f88199ce,42,52),(0x40ac36c6f62cda152b0,42,55),(0x7bfff3b3d1d5f1ceb9c,42,59),(0x1fc736081cca5ccf0ee1,43,45),(0x3c35a17cd70147a410eb,43,47),(0x1bd6baa652d5d18f145,43,53),(0x154d43f29cdca27398d,43,56),(0x13552a8f4f9469269d82,43,59),(0xadc2836c00139ddb83a8,45,46),(0x3a03fa2a36bd205f03da6,45,57),(0x364f9777a2f62c72373d0,46,56),(0x19e451c74a7a62a66c432,47,47),(0x114e755080f9f55040b7e,50,51),(0x135cdd7989cd0cf31c25a,50,53),(0x14cbf5d952481237733a,51,51),(0x2215e3e7d66f198ed1be6,52,58),(0x12fa507cd3f43ab389f0e,54,54),(0x25ca1b6d83c2b98f050ca,54,56),(0x2e229488c97aff27342e6,55,55),(0x154dfafb176a485d7e484,55,58),(0x4123cf03e7f129241b7c,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3996 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3996

namespace W113Vega13.C08.N3998
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3998
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3998.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x864febec31dd41a0d7c84c,0x110001020011,[.raw 2 0x35fdff5 26 0x13c02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x10a9c7f5e714b55fc06e40a8,0x120001010011,[.raw 2 0x37fddf5 25 0x13c020a3905382831192d0126021b02180a16101402114b15]⟩,⟨2,0x110824017be7ddf22c372708,0x110001010012,[.raw 2 0x35fddf7 27 0x13c02143a46381434142d032b022a141f121814140c11080e5f17]⟩,⟨2,0x436652dc9addd2b9837f3da,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x8500929e5974d1e7ccb94,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013702]⟩,⟨2,0x2738d54c285a475567c8746,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x7a9044d61896c0c32766fc8,0x1000120111100,[.raw 2 0x1fdf55f 19 0xa3c0538053605340a24081802100f0f013002]⟩,⟨2,0xad05200ac54cd34c8b205e,0x1021011000011,[.raw 2 0x1f75ff5 11 0x13b02193a012b01261907]⟩,⟨2,0x4594c9daa2f792b7f686f24,0x101101010002,[.raw 2 0x375ddff 27 0x12d020a3c053b0a380a3614340533012b05270e1602150c103217]⟩,⟨2,0x5471829c5b5664beba77e2e,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13402013002]⟩,⟨2,0x10a1fb210152166c7157ad8,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x10748f4e0c5122187193ff6,0x100100111102,[.raw 2 0x37df55f 37 0x7e83a04d838048d3603902d492b032a01fa241e1f6e1e01a01802de116e1009fb19013b02]⟩,⟨2,0x52380963b80cafba936749e,0x1000010111002,[.raw 2 0x1ff757f 25 0x193c1438053605340a24081802100f0f013b013a012d020208]⟩,⟨2,0x3d848b56082ac1b5c04caa,0x20110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0x3dd55eb660f70abf865584,0x1000110121110,[.raw 2 0x1fd7757 21 0xa3c0538053605340a24081802101e010f11013902]⟩,⟨2,0x5dfeb849bb9bcefc07ef546,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x865a3f29df6656bdf59c704,0x110011000112,[.raw 2 0x35f5fd7 27 0x136020a3a19380a34052f052d012b081d021806140211140c1e17]⟩,⟨2,0x65621d533cf116e3baea1c6,0x1001100111002,[.raw 2 0x1f5f57f 27 0xa3a19380a34052f052d012b081d021806140211140c1e17013602]⟩,⟨2,0x3ef3fe17e976516cb51c2e8,0x1001211010001,[.raw 2 0x1f75dfd 39 0x10b43b048d3504a634109b2d162b02290fd02401e61f01c81908a4180a1301d20d18ce19013a02]⟩,⟨2,0xcb6d064ee7fd539ffd5050,0x1000101211100,[.raw 2 0x1fddd5f 8 0x134020130022204]⟩,⟨2,0x3d65a3db64290e6a1528338,0x111010200011,[.raw 2 0x3577ff5 8 0x130022204013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3998.length) := [(0x348548c920e748637402d02,1,42),(0x1e6541d33d949821c3950,2,42),(0x64388f4c2f0bcdd4f4227b4,11,43),(0x2d80d67fe2bf6fac87a4683a,13,56),(0x1593835988af63a0b1ceb076,13,60),(0x161dbed0108ce022fc7ce23c,14,14),(0x51e244df59f36ad97d3584c,14,35),(0x18dbf6366d9bf4f1384ad6,14,43),(0x745537a147d87853c7265e2,14,57),(0x3fab102aa40f1f1e6be7a28,16,17),(0x2154bb771b464f3a53b19f4,16,32),(0xad804244eefe9f8ff84eb72,16,50),(0xc50e02fcae4dd2a470a3636,16,58),(0xb664a43097a16444d1965a2,16,60),(0x3432e970f70111f492fdfdc,17,17),(0xdcffcb2a885b30df261544,17,19),(0xdeab9d0cb831846b1a22d80,17,26),(0xaceef1c81414ddabe07bbc,17,43),(0x254c8eee0d7f370ec6f64f3c,17,47),(0xe745cc7a1be6b4bfd383a9a,18,60),(0x1517ba19882a69f8d95b704,20,30),(0x2e16557dbed7fd595a1ea78,20,31),(0xc5a9cbcb3e6f91285e6f91a,20,52),(0x74a11ffe3ca08ac7db0cadc,20,53),(0x2582ad78cac818ce9da5f420,20,56),(0xd0acad24361ee2685e70376,21,45),(0xd40e95d00aacfe65c96a85a,23,45),(0x10b5448db556df7a172f7b4,24,42),(0x16dec8d60d6abf8e3413256,24,43),(0x883f38011f6ec984c8520e,25,43),(0x11edcb4aa7a028e312335ede,26,52),(0xb5513c29bb004e05bf42492,26,53),(0x24c744b5ca32d1b725985dbe,26,56),(0x8ca7d9bc4159434d6cfa872,28,52),(0x2a7df86fc80a77222bf8168,29,31),(0x1e562427a2be815d1fb34f24,29,45),(0x581bbfa3ec512590971ff6,29,52),(0x770e0c5ac55f6c5f6e13966,29,59),(0x2d30af17c4c727563e6452a,31,44),(0x11523112c600451adb4e548c,31,58),(0x4b7b3e1e4d4ec4f695ec490,32,50),(0x25c3a0398064a8af1a794f4,33,47),(0xd464ad9245fb2c74b28fa26,33,56),(0x2ba4e6f6631e087ae4a067c,36,38),(0x3bd55b8ccb670655723439c,38,45),(0xab0c0fff6dd4e33d954861,38,47),(0xa69f76c6c93bb573068702,38,52),(0x1452e47661b47a8c5006101,38,53),(0xdefd4b5e279fd8219f6b58,38,56),(0xa36718cf247e26d7fa5c0b,38,58),(0x904b229b746bcebaf84c80,40,51),(0x39a9444156984c0c2b2ef0b,40,52),(0x3d6f52e5871906ea6f9ccfd,40,56),(0x1730b2fb07ee1ce31a5a9a5,40,58),(0x51ea4468b0194703ef1c0b,40,60),(0x119cd80949bb0f170a43052,41,45),(0x4ca6791701327d61e02361,41,52),(0x3118afcc642172cb00f82ee,41,56),(0x1098e7da19b22c7284b22cd,41,58),(0x18821bb4eb2941da20899c0,41,60),(0x750b660795db93a5b26b8,42,46),(0x19078d353e858277250b3cc,42,58),(0x10ff6c9eb6b1806964b1a2,43,43),(0x4bf5775c98ed0260485258f,43,45),(0x4939057679683619700aeb1,43,47),(0x3f22a1aad5b52b84a4dab28,43,50),(0x2f21a5922eeec2ee4316086,43,54),(0x727ca4c7a7b317060391f6,43,56),(0x9fbe84dc048844a0552434d,47,50),(0x68447068e6a333069e4636a,50,53)]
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
theorem conclusion : AffineWireTree.Solves t3998 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3998

namespace W113Vega13.C08.N3999
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3999
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3999.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x32019,0x110201010001,[.raw 2 0x35fddfd 10 0x139022404013c020104]⟩,⟨2,0x2c4cd,0x110201010011,[.raw 2 0x35fddf5 23 0x1935012b322402210a20161d021902105a015013013c02]⟩,⟨2,23567,0x1121001010001,[.raw 2 0x177ddfd 8 0x139020c04012702]⟩,⟨2,0x290c0,0x1021011000011,[.raw 2 0x1f75ff5 11 0x13b02193a012b01261907]⟩,⟨2,0x1efe2,0x120100111100,[.raw 2 0x37df55f 11 0x193a012b01261907013b02]⟩,⟨2,3466,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13702012d0223020c020108]⟩,⟨2,27063,0x1001010101112,[.raw 2 0x1f77757 12 0x13802020201060139022404]⟩,⟨2,74318,0x1001011210001,[.raw 2 0x1f75dfd 39 0x6eb3801e13601e13501c83403a92d362b122a47265a2006fa19641701b4150a1118b51b013a02]⟩,⟨2,4680,0x1021011010001,[.raw 2 0x1f75dfd 11 0x193b012b01261907013a02]⟩,⟨2,0x22c8d,0x110011000112,[.raw 2 0x35f5fd7 27 0x13602053c0a3a19380a34052f012b0a1d021804140211140c1e17]⟩,⟨2,43076,0x1001100111002,[.raw 2 0x1f5f57f 27 0x53c0a3a19380a34052f012b0a1d021804140211140c1e17013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3999.length) := [(6763,0,0),(13461,0,1),(13714,0,2),(13517,0,3),(13706,0,4),(13523,0,5),(13450,0,6),(13547,0,7),(13309,0,8),(13497,0,9),(13499,0,10),(13247,0,11),(13230,0,12),(6759,1,1),(13464,1,2),(13531,1,3),(13420,1,4),(13551,1,5),(13558,1,6),(13506,1,7),(13549,1,8),(13497,1,9),(13524,1,10),(13545,1,11),(13506,1,12),(0x124225,1,17),(0x3c420,1,33),(8169,1,40),(0x693c1c,1,46),(0x158659,1,47),(0xec568,1,50),(0x360aa,1,57),(0x310641,1,59),(5907,2,2),(13593,2,3),(13253,2,4),(13402,2,5),(13030,2,6),(13296,2,7),(14805,2,8),(13180,2,9),(13280,2,10),(13832,2,11),(14411,2,12),(6706,3,3),(13474,3,4),(13443,3,5),(13601,3,6),(13451,3,7),(13364,3,8),(13551,3,9),(13561,3,10),(13617,3,11),(13506,3,12),(0x1e36fe,3,53),(6839,4,4),(13419,4,5),(13272,4,6),(13477,4,7),(13552,4,8),(13427,4,9),(13388,4,10),(13340,4,11),(13582,4,12),(6709,5,5),(13567,5,6),(13538,5,7),(13583,5,8),(13452,5,9),(13541,5,10),(13549,5,11),(13457,5,12),(6659,6,6),(13357,6,7),(13925,6,8),(13435,6,9),(13487,6,10),(13803,6,11),(13994,6,12),(6534,7,7),(13429,7,8),(13550,7,9),(13561,7,10),(14057,7,11),(14199,7,12),(6187,8,8),(13827,8,9),(13765,8,10),(13647,8,11),(13186,8,12),(6712,9,9),(13437,9,10),(13497,9,11),(13595,9,12),(6719,10,10),(13468,10,11),(13508,10,12),(6478,11,11),(12678,11,12),(6075,12,12),(0x59f35,12,51),(0x804e4,12,54),(0x7fb1a,13,45),(0x453f3,13,56),(0x8ed40,13,58),(90478,14,50),(0x1893a,14,53),(0x301b0,15,58),(0x5fe97,17,53),(791,19,43),(0x5d4bc,20,45),(29973,24,25),(0x529e7,24,47),(42389,24,52),(25571,24,54),(0xae16d,24,56),(0x2680a,25,58),(24917,29,45),(80556,29,51),(86614,29,56),(0xb887c,30,58),(17109,31,43),(0xb4fb1,32,45),(57541,32,52),(0x63f45,32,58),(1551,33,43),(0x2470e,34,43),(0x34807,35,50),(91245,35,51),(0xbd1dc,35,52),(0x512d0,35,58),(0x40cf5,36,47),(16344,39,52),(1574,41,58),(1886,43,43),(33975,43,45),(0x1dd92,43,47),(1445,43,50),(26531,43,51),(27690,43,53),(82608,43,54),(5512,43,58),(0xe4800,44,52),(0x206091,45,46),(0xc59a8,45,47),(36739,45,53),(0x7b6c5,45,57),(0xfdf38,45,59),(0x1e47b,46,51),(0x1a5ded,46,52),(0x35a914,46,56),(0x4aa02,47,52),(0x17944d,47,56),(0x3bd56,47,58),(0x5afa0,47,60),(0x75308,50,59),(0xaa55d,51,52),(0x4a755,51,56),(0x3a6b0,51,57),(0x110170,51,58),(0x475cb,51,59),(0xae124,53,58),(0x1c76e2,53,59),(0x165b81,54,57),(0x133d68,55,56),(0x47046,56,57),(0x7acd0,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(950,![15,0,-20,-7,-24,17,29,-40,-7,4,32,-36,-4]),(414,![5,0,22,-8,6,4,-2,-32,-40,11,10,36,37]),(13023,![1,0,-4,0,-1,0,-1,-1,3,-1,0,1,3]),(644,![6,0,-40,2,-6,-1,-15,-11,27,-7,-4,15,32])]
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
theorem conclusion : AffineWireTree.Solves t3999 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3999

namespace W113Vega13.C08.N4000
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4000.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,63010,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,89093,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,74331,0x110101010012,[.raw 2 0x35dddf7 25 0x2d391935142e012b02210a20161d0219021037130138020204]⟩,⟨2,57380,0x111001020011,[.raw 2 0x357dff5 11 0x12e021939012b01261907]⟩,⟨2,0x296f5,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013402]⟩,⟨2,0x441ae,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1939012b01261907013002]⟩,⟨2,0x3ff94,0x1001010101102,[.raw 2 0x1f7775f 25 0x1380202042d391935142e012b02210a20161d021902103713]⟩,⟨2,5474,0x1101001210011,[.raw 2 0x177ddf5 14 0x139012e012d0223020c0a013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4000.length) := [(5850,0,0),(12115,0,1),(11871,0,2),(11835,0,3),(11086,0,4),(12040,0,5),(13170,0,6),(12202,0,7),(12257,0,8),(12404,0,9),(11808,0,10),(11395,0,11),(11704,0,12),(6179,1,1),(12210,1,2),(11884,1,3),(12135,1,4),(11762,1,5),(11831,1,6),(11653,1,7),(11603,1,8),(11991,1,9),(11693,1,10),(12104,1,11),(12691,1,12),(6056,2,2),(10934,2,3),(11090,2,4),(12495,2,5),(13345,2,6),(12325,2,7),(12869,2,8),(13474,2,9),(11237,2,10),(10304,2,11),(10195,2,12),(0x198dc0,2,35),(0x9124d,2,51),(0x1635a4,2,53),(0xef238,2,57),(6213,3,3),(12204,3,4),(11628,3,5),(11773,3,6),(12099,3,7),(11714,3,8),(10836,3,9),(12585,3,10),(12476,3,11),(12657,3,12),(0x21c251,3,35),(0x55b19,3,52),(6368,4,4),(11806,4,5),(11338,4,6),(11957,4,7),(11758,4,8),(11730,4,9),(12196,4,10),(12523,4,11),(12903,4,12),(6066,5,5),(11807,5,6),(11891,5,7),(12158,5,8),(12428,5,9),(11679,5,10),(11606,5,11),(11078,5,12),(6051,6,6),(11362,6,7),(11596,6,8),(11898,6,9),(11500,6,10),(11959,6,11),(11868,6,12),(0x3c1c9,6,56),(5820,7,7),(11721,7,8),(11487,7,9),(12044,7,10),(12399,7,11),(12062,7,12),(6034,8,8),(12304,8,9),(11634,8,10),(11741,8,11),(11086,8,12),(6804,9,9),(10846,9,10),(11049,9,11),(10485,9,12),(0x336e8b,9,35),(0x2949d6,9,52),(0x1f4163,9,57),(6273,10,10),(12569,10,11),(12662,10,12),(6082,11,11),(12883,11,12),(7202,12,12),(74960,12,43),(0xc7f48,14,35),(54563,14,53),(0x73cf2,14,56),(0x35afd,14,57),(1242,16,43),(0xa7fb3,17,35),(7189,17,43),(32537,17,47),(0x87919,17,52),(0x46d62,17,57),(0x57989,20,35),(0x43c8c,20,45),(27311,20,52),(0x25e7a,22,52),(0x1c5b5,22,53),(87406,22,57),(72005,24,29),(34342,24,35),(33278,24,43),(0x1a8cb,24,45),(0x1e778,24,47),(0x276ec,24,52),(0xad5e2,24,56),(0x1f092,24,57),(49430,25,29),(0x28a8b,25,56),(0x3efda,26,56),(14233,29,43),(6576,29,53),(5422,32,43),(617,32,52),(0x2cad1,32,53),(0x6df00,32,57),(5318,33,51),(35975,33,53),(17079,34,43),(0xfa5b6,34,52),(0x92db0,34,57),(0x1d2d23,35,35),(0xf69ca,35,50),(0x914d8,35,55),(0x17559f,35,56),(0x4c2ea,35,57),(0xede31,39,56),(5357,42,51),(952,43,43),(67955,43,47),(11263,43,53),(34903,45,46),(3128,45,51),(51087,46,47),(0xcbb37,46,53),(0xe7b7b,46,56),(0x86df0,47,47),(0x3be07,48,56),(0x71527,50,52),(0x2d597,50,53),(0x1256b0,50,57),(0x33f53,51,54),(86383,51,55),(0xa182a,51,56),(0xe169d,52,55),(0x45932,53,55),(0x1beda,54,55),(0x36e69,54,56),(0x15a63d,55,57),(0x2732a,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(201,![24,-3,40,-11,-35,5,29,-4,7,20,-15,-20,-31]),(295,![26,-17,40,8,-5,-3,-32,-23,-15,-22,2,31,10]),(1222,![17,-2,40,15,-9,-15,5,-2,-15,6,-4,2,-5]),(2008,![2,40,-3,-15,12,-10,22,-6,-10,25,-19,-9,36]),(1084,![10,1,-15,22,-4,-16,6,0,-16,-40,19,23,38])]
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
theorem conclusion : AffineWireTree.Solves t4000 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4000

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve4000 : AffineWireTree.Solves t4000 goal := N4000.conclusion
theorem solve3999 : AffineWireTree.Solves t3999 goal := N3999.conclusion
theorem solve3998 : AffineWireTree.Solves t3998 goal := N3998.conclusion
theorem solve3997 : AffineWireTree.Solves t3997 goal := AffineWireTree.combine t3997 l3997 goal solve3998 solve3999
theorem solve3996 : AffineWireTree.Solves t3996 goal := N3996.conclusion
theorem solve3995 : AffineWireTree.Solves t3995 goal := AffineWireTree.combine t3995 l3995 goal solve3996 solve3997
theorem solve3994 : AffineWireTree.Solves t3994 goal := N3994.conclusion
theorem solve3993 : AffineWireTree.Solves t3993 goal := N3993.conclusion
theorem solve3992 : AffineWireTree.Solves t3992 goal := AffineWireTree.combine t3992 l3992 goal solve3993 solve3994
theorem solve3991 : AffineWireTree.Solves t3991 goal := N3991.conclusion
theorem solve3990 : AffineWireTree.Solves t3990 goal := AffineWireTree.combine t3990 l3990 goal solve3991 solve3992
theorem solve3989 : AffineWireTree.Solves t3989 goal := AffineWireTree.combine t3989 l3989 goal solve3990 solve3995
theorem solve3988 : AffineWireTree.Solves t3988 goal := AffineWireTree.combine t3988 l3988 goal solve3989 solve4000
theorem solve3987 : AffineWireTree.Solves t3987 goal := N3987.conclusion
theorem solve3986 : AffineWireTree.Solves t3986 goal := N3986.conclusion
theorem solve3985 : AffineWireTree.Solves t3985 goal := N3985.conclusion
theorem solve3984 : AffineWireTree.Solves t3984 goal := N3984.conclusion
theorem solve3983 : AffineWireTree.Solves t3983 goal := AffineWireTree.combine t3983 l3983 goal solve3984 solve3985
theorem solve3982 : AffineWireTree.Solves t3982 goal := AffineWireTree.combine t3982 l3982 goal solve3983 solve3986
theorem solve3981 : AffineWireTree.Solves t3981 goal := AffineWireTree.combine t3981 l3981 goal solve3982 solve3987
theorem solve3980 : AffineWireTree.Solves t3980 goal := N3980.conclusion
theorem solve3979 : AffineWireTree.Solves t3979 goal := N3979.conclusion
theorem solve3978 : AffineWireTree.Solves t3978 goal := N3978.conclusion
theorem solve3977 : AffineWireTree.Solves t3977 goal := AffineWireTree.combine t3977 l3977 goal solve3978 solve3979
theorem solve3976 : AffineWireTree.Solves t3976 goal := N3976.conclusion
theorem solve3975 : AffineWireTree.Solves t3975 goal := N3975.conclusion
theorem solve3974 : AffineWireTree.Solves t3974 goal := AffineWireTree.combine t3974 l3974 goal solve3975 solve3976
theorem solve3973 : AffineWireTree.Solves t3973 goal := AffineWireTree.combine t3973 l3973 goal solve3974 solve3977
theorem solve3972 : AffineWireTree.Solves t3972 goal := AffineWireTree.combine t3972 l3972 goal solve3973 solve3980
theorem solve3971 : AffineWireTree.Solves t3971 goal := AffineWireTree.combine t3971 l3971 goal solve3972 solve3981
theorem solve3970 : AffineWireTree.Solves t3970 goal := N3970.conclusion
theorem solve3969 : AffineWireTree.Solves t3969 goal := N3969.conclusion
theorem solve3968 : AffineWireTree.Solves t3968 goal := AffineWireTree.combine t3968 l3968 goal solve3969 solve3970
theorem solve3967 : AffineWireTree.Solves t3967 goal := N3967.conclusion
theorem solve3966 : AffineWireTree.Solves t3966 goal := N3966.conclusion
theorem solve3965 : AffineWireTree.Solves t3965 goal := AffineWireTree.combine t3965 l3965 goal solve3966 solve3967
theorem solve3964 : AffineWireTree.Solves t3964 goal := N3964.conclusion
theorem solve3963 : AffineWireTree.Solves t3963 goal := AffineWireTree.combine t3963 l3963 goal solve3964 solve3965
theorem solve3962 : AffineWireTree.Solves t3962 goal := AffineWireTree.combine t3962 l3962 goal solve3963 solve3968
theorem solve3961 : AffineWireTree.Solves t3961 goal := N3961.conclusion
theorem solve3960 : AffineWireTree.Solves t3960 goal := N3960.conclusion
theorem solve3959 : AffineWireTree.Solves t3959 goal := N3959.conclusion
theorem solve3958 : AffineWireTree.Solves t3958 goal := AffineWireTree.combine t3958 l3958 goal solve3959 solve3960
theorem solve3957 : AffineWireTree.Solves t3957 goal := N3957.conclusion
theorem solve3956 : AffineWireTree.Solves t3956 goal := AffineWireTree.combine t3956 l3956 goal solve3957 solve3958
theorem solve3955 : AffineWireTree.Solves t3955 goal := N3955.conclusion
theorem solve3954 : AffineWireTree.Solves t3954 goal := N3954.conclusion
theorem solve3953 : AffineWireTree.Solves t3953 goal := N3953.conclusion
theorem solve3952 : AffineWireTree.Solves t3952 goal := AffineWireTree.combine t3952 l3952 goal solve3953 solve3954
theorem solve3951 : AffineWireTree.Solves t3951 goal := AffineWireTree.combine t3951 l3951 goal solve3952 solve3955
theorem solve3950 : AffineWireTree.Solves t3950 goal := AffineWireTree.combine t3950 l3950 goal solve3951 solve3956
theorem solve3949 : AffineWireTree.Solves t3949 goal := AffineWireTree.combine t3949 l3949 goal solve3950 solve3961
theorem solve3948 : AffineWireTree.Solves t3948 goal := AffineWireTree.combine t3948 l3948 goal solve3949 solve3962
theorem solve3947 : AffineWireTree.Solves t3947 goal := AffineWireTree.combine t3947 l3947 goal solve3948 solve3971
theorem solve3946 : AffineWireTree.Solves t3946 goal := N3946.conclusion
theorem solve3945 : AffineWireTree.Solves t3945 goal := N3945.conclusion
theorem solve3944 : AffineWireTree.Solves t3944 goal := N3944.conclusion
theorem solve3943 : AffineWireTree.Solves t3943 goal := AffineWireTree.combine t3943 l3943 goal solve3944 solve3945
theorem solve3942 : AffineWireTree.Solves t3942 goal := AffineWireTree.combine t3942 l3942 goal solve3943 solve3946
theorem solve3941 : AffineWireTree.Solves t3941 goal := N3941.conclusion
theorem solve3940 : AffineWireTree.Solves t3940 goal := N3940.conclusion
theorem solve3939 : AffineWireTree.Solves t3939 goal := AffineWireTree.combine t3939 l3939 goal solve3940 solve3941
theorem solve3938 : AffineWireTree.Solves t3938 goal := N3938.conclusion
theorem solve3937 : AffineWireTree.Solves t3937 goal := AffineWireTree.combine t3937 l3937 goal solve3938 solve3939
theorem solve3936 : AffineWireTree.Solves t3936 goal := AffineWireTree.combine t3936 l3936 goal solve3937 solve3942
theorem solve3935 : AffineWireTree.Solves t3935 goal := AffineWireTree.combine t3935 l3935 goal solve3936 solve3947
theorem solve3934 : AffineWireTree.Solves t3934 goal := N3934.conclusion
theorem solve3933 : AffineWireTree.Solves t3933 goal := N3933.conclusion
theorem solve3932 : AffineWireTree.Solves t3932 goal := N3932.conclusion
theorem solve3931 : AffineWireTree.Solves t3931 goal := N3931.conclusion
theorem solve3930 : AffineWireTree.Solves t3930 goal := AffineWireTree.combine t3930 l3930 goal solve3931 solve3932
theorem solve3929 : AffineWireTree.Solves t3929 goal := AffineWireTree.combine t3929 l3929 goal solve3930 solve3933
theorem solve3928 : AffineWireTree.Solves t3928 goal := AffineWireTree.combine t3928 l3928 goal solve3929 solve3934
theorem solve3927 : AffineWireTree.Solves t3927 goal := N3927.conclusion
theorem solve3926 : AffineWireTree.Solves t3926 goal := N3926.conclusion
theorem solve3925 : AffineWireTree.Solves t3925 goal := AffineWireTree.combine t3925 l3925 goal solve3926 solve3927
theorem solve3924 : AffineWireTree.Solves t3924 goal := AffineWireTree.combine t3924 l3924 goal solve3925 solve3928
theorem solve3923 : AffineWireTree.Solves t3923 goal := N3923.conclusion
theorem solve3922 : AffineWireTree.Solves t3922 goal := N3922.conclusion
theorem solve3921 : AffineWireTree.Solves t3921 goal := AffineWireTree.combine t3921 l3921 goal solve3922 solve3923
theorem solve3920 : AffineWireTree.Solves t3920 goal := AffineWireTree.combine t3920 l3920 goal solve3921 solve3924
theorem solve3919 : AffineWireTree.Solves t3919 goal := AffineWireTree.combine t3919 l3919 goal solve3920 solve3935
theorem solve3918 : AffineWireTree.Solves t3918 goal := AffineWireTree.combine t3918 l3918 goal solve3919 solve3988
theorem solve3917 : AffineWireTree.Solves t3917 goal := N3917.conclusion
theorem solve3916 : AffineWireTree.Solves t3916 goal := AffineWireTree.combine t3916 l3916 goal solve3917 solve3918
theorem solve3915 : AffineWireTree.Solves t3915 goal := N3915.conclusion
theorem solve3914 : AffineWireTree.Solves t3914 goal := AffineWireTree.combine t3914 l3914 goal solve3915 solve3916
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
    have v3799 : Valid t3799 x := by
      refine push_valid 38 t3798 ⟨l3798, false⟩ x v3798 ?_
      change 0 ≤ evalLinear l3798 x
      rw [e3798]
      exact hpos 3275 (by decide)
    have e3799 : evalLinear l3799 x = signedMass w 4476 := eval_mask w 4476 l3799 (by decide +kernel)
    have v3800 : Valid t3800 x := by
      refine push_valid 38 t3799 ⟨l3799, false⟩ x v3799 ?_
      change 0 ≤ evalLinear l3799 x
      rw [e3799]
      exact hpos 4476 (by decide)
    have e3800 : evalLinear l3800 x = signedMass w 830 := eval_mask w 830 l3800 (by decide +kernel)
    have v3914 : Valid t3914 x := by
      refine push_valid 38 t3800 ⟨negLinear l3800, true⟩ x v3800 ?_
      change 0 < evalLinear (negLinear l3800) x
      rw [evalLinear_neg, e3800]
      exact neg_pos.mpr (hneg 830 (by decide))
    exact solve3914 x (fun j => hw.nonneg _) (weights_mass w hw) v3914
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
