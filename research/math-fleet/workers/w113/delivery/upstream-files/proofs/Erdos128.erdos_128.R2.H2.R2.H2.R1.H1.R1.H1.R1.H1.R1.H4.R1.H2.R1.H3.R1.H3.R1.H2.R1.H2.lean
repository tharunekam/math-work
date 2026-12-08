import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
def t6681 := AffineClosure.positive t6680 l6680
def l6681 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t6682 := AffineClosure.positive t6681 l6681
def l6682 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6686 := AffineClosure.negative t6682 l6682
def l6686 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t6784 := AffineClosure.negative t6686 l6686
def l6784 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t6785 := AffineClosure.positive t6784 l6784
def l6785 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t6786 := AffineClosure.positive t6785 l6785
def l6786 : Linear 13 := ![1,-1,1,1,1,1,1,-1,-1,-1,-1,-1,1]
def t6787 := AffineClosure.positive t6786 l6786
def l6787 : Linear 13 := ![1,-1,-1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t6788 := AffineClosure.positive t6787 l6787
def t6789 := AffineClosure.negative t6787 l6787
def l6789 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t6790 := AffineClosure.positive t6789 l6789
def t6791 := AffineClosure.negative t6789 l6789
def t6792 := AffineClosure.negative t6786 l6786
def l6792 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t6793 := AffineClosure.positive t6792 l6792
def l6793 : Linear 13 := ![-1,1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6794 := AffineClosure.positive t6793 l6793
def t6795 := AffineClosure.negative t6793 l6793
def l6795 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t6796 := AffineClosure.positive t6795 l6795
def t6797 := AffineClosure.negative t6795 l6795
def t6798 := AffineClosure.negative t6792 l6792
def l6798 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6799 := AffineClosure.positive t6798 l6798
def t6800 := AffineClosure.negative t6798 l6798
def t6801 := AffineClosure.negative t6785 l6785
def l6801 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t6802 := AffineClosure.positive t6801 l6801
def l6802 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,1]
def t6803 := AffineClosure.positive t6802 l6802
def l6803 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t6804 := AffineClosure.positive t6803 l6803
def l6804 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6805 := AffineClosure.positive t6804 l6804
def t6806 := AffineClosure.negative t6804 l6804
def t6807 := AffineClosure.negative t6803 l6803
def t6808 := AffineClosure.negative t6802 l6802
def l6808 : Linear 13 := ![-1,1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t6809 := AffineClosure.positive t6808 l6808
def t6810 := AffineClosure.negative t6808 l6808
def t6811 := AffineClosure.negative t6801 l6801
def l6811 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t6812 := AffineClosure.positive t6811 l6811
def t6813 := AffineClosure.negative t6811 l6811
def t6814 := AffineClosure.negative t6784 l6784
def l6814 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t6815 := AffineClosure.positive t6814 l6814
def l6815 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t6816 := AffineClosure.positive t6815 l6815
def l6816 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6817 := AffineClosure.positive t6816 l6816
def l6817 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t6818 := AffineClosure.positive t6817 l6817
def t6819 := AffineClosure.negative t6817 l6817
def t6820 := AffineClosure.negative t6816 l6816
def l6820 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t6821 := AffineClosure.positive t6820 l6820
def t6822 := AffineClosure.negative t6820 l6820
def l6822 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t6823 := AffineClosure.positive t6822 l6822
def t6824 := AffineClosure.negative t6822 l6822
def t6825 := AffineClosure.negative t6815 l6815
def l6825 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t6826 := AffineClosure.positive t6825 l6825
def l6826 : Linear 13 := ![-1,-1,-1,-1,1,1,1,1,-1,1,-1,-1,1]
def t6827 := AffineClosure.positive t6826 l6826
def t6828 := AffineClosure.negative t6826 l6826
def t6829 := AffineClosure.negative t6825 l6825
def t6830 := AffineClosure.negative t6814 l6814
def l6830 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t6831 := AffineClosure.positive t6830 l6830
def l6831 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t6832 := AffineClosure.positive t6831 l6831
def l6832 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,1,-1,1]
def t6833 := AffineClosure.positive t6832 l6832
def t6834 := AffineClosure.negative t6832 l6832
def t6835 := AffineClosure.negative t6831 l6831
def t6836 := AffineClosure.negative t6830 l6830
def l6836 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t6837 := AffineClosure.positive t6836 l6836
def t6838 := AffineClosure.negative t6836 l6836
end W113Vega13.C00

namespace W113Vega13.C00.N6788
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6788
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6788.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x88f5920da8d50b66b2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x53382b81105fa258a6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8b9488b7ed1f101162,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x3752ecb8b866259698,0x1011011200011,[.raw 2 0x1d75ff5 25 0x14330f310530052f052528230c1d04190415140c1e15012b02]⟩,⟨2,0xc5ee8bd7dd7dd8233c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x2cba9f58446f222c4c,0x1000120101100,[.raw 2 0x1fdf75f 21 0x13302052f052e0a2c052b0220021d021a040d0f11]⟩,⟨2,0x35d308d63e41339f30,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x787c5afe331a293f2c,0x110020000111,[.raw 2 0x35fffd5 23 0x130020a3719340a33232e02270e200e1d0a1806173213]⟩,⟨2,0x10e0721fea3b17ab4c2,0x1001010101002,[.raw 2 0x1f7777f 23 0x1370205320530052e0a2402210420041d0a0c0a020f13]⟩,⟨2,0x7f0217b2577826d41e,0x111021010011,[.raw 2 0x357ddf5 21 0x52f052e0a2c052b0220021d021a040d0f11013302]⟩,⟨2,0x49bd1cd13a7cfa4950,0x110101010112,[.raw 2 0x35dddd7 23 0x5320530052e0a2402210420041d0a0c0a020f13013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6788.length) := [(0x13d6b2c4c5e5bfade18,1,32),(0x13f62daa424426c91c,1,38),(0x34c3db217dddacdfea,1,39),(0x305c0ba6e0ab88a66,1,40),(0x14efa05f232eecb940,12,13),(0x6fedd03c1a62c1faac,12,16),(0x5f1094247558d4ce16,12,43),(0x688eabdc89f64fd09d6,12,48),(0xca3e52dd09bcc242ce,13,48),(0xa21d12d6efc779540e,13,49),(0x3f9aa212ae63699b5a,14,43),(0xefadb98f5d171f6250,14,46),(0x49ebbe1a3dfd9e57b6,14,48),(0x2e2f0cff601f97f2a6e,14,51),(0x405764d5eec8a596da,14,53),(0x31eb46ee03f17f2744,16,43),(0x5e1a72f271fcb1cf82,17,54),(0x3f7dc7b714501f48a2,19,43),(0x182fec59db7d799f6e0,19,53),(0x498e8337346322188c,20,25),(0x9ea6c1ddf27cf9aa2,20,46),(0x48ef4afebf57aea6ab2,20,51),(0xb1b205b84d80bde882,20,54),(0x1e1d0f6e4d05009ebdc,20,55),(0xe6b270d043c81679a8,21,29),(0x65102dbb4ea7ef2e2,21,39),(0xe209e6347e845701b6,21,46),(0xb52665ebdf712f0b4c,21,54),(0xb2b981bcd9d1eadbec,22,46),(0xc5779ddcc21e6aee00,24,25),(0x5ab50417c45e3766d2,24,46),(0xb232cc693acee8490e,24,51),(0x2d4ace7b86480cdd8a,24,54),(0x6e9dbb7062f2c7db88,24,55),(0x5aff25d84d76bb2f04,25,29),(0x23354975b357a9b5268,25,35),(0x1f3fc29f65c4e422b8,25,47),(0x665f04d4720cf08846,25,49),(0x1617b62a537858c739e,25,55),(0x48b490b25af31b3d98,26,29),(0x96fc595308df508732,26,55),(0x7c3700a9ad1c089d10,27,29),(0xfbfbbddfe973806bb0,29,29),(0x86d9f1c2c5c7975b4,29,33),(0x26f1cad1112a9dd6a8,29,39),(0x91d621f2c4058ef0bc,29,44),(0x357c5a74f24f661902c,29,46),(0x316de10ecddb19047da,29,47),(0x8bc6fcec403c39f3e2,29,49),(0x16b99c652fa32eb211a,29,54),(0x134c279894744291c34,30,35),(0x75c7779038d468877c,31,53),(0x4ae1dfd65e2812586,32,39),(0x68a8687d8fa0eb5e66,32,49),(0x15ec49a3ba46d6537b6,32,55),(0xbd95a266242f8ce24,33,48),(0x73662b68da127ce0fc,35,39),(0x1cabb42867e1da7053a,35,47),(0xad6a411e248d30da94,35,49),(0x32edf0e14876b91e7a6,35,55),(0x11105f930142971d4b,38,46),(0x14403c53fe4763eb58,38,48),(0x66afc8f5aee5365d,39,39),(0x2e2621f9193f8e0a8e,39,46),(0x2a633520bfdfd75dd9,39,47),(0x49ce5a1ce0adb4197,39,48),(0x293709d9ef1e24d523,39,49),(0x50de324c0b260ecebc,39,53),(0x16251ca98a0cf969aa,39,54),(0x8f47bb14b9e6cf34f,42,43),(0x284de54e0724164fd18,44,53),(0xf1b4e6eab48d2aec0b,46,55),(0x4a4cbd733afb9dd5c96,47,47),(0x19233fb5cf69c5dffdb,47,54),(0x1e769522583cc47e743,48,48),(0x38fea9c4707c3797c4c,48,53),(0x137833291ea15ab3171,49,49),(0x84124bee37c1fc8ecbc,49,52),(0x4ead7c64c2c7f3dd62,51,53),(0x4b0367249d448ee872a,52,52),(0x81b55e255bbad8775c,54,55)]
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
theorem conclusion : AffineWireTree.Solves t6788 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6788

namespace W113Vega13.C00.N6790
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6790
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6790.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x113cfd196a1251c8abeaa,0x1000120101100,[.raw 2 0x1fdf75f 21 0x13302052f052e0a2c052b0220021d021a040d0f11]⟩,⟨2,0x454cad40fcb2389173188,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x4d424a2293fc49feb67e,0x100200111100,[.raw 2 0x37ff55f 15 0x12b020f330531061d0215020d0a0b]⟩,⟨2,0x2884cdec8f638bc381e80,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x283add49ed3c5ae51e98,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xbb34da8d109c24b03f46,0x1011011200011,[.raw 2 0x1d75ff5 25 0x19330f310530052528230c1d041904150a0c0a0a1e15012b02]⟩,⟨2,0xedeffc89691e901cbac,0x1000110201100,[.raw 2 0x1fd7f5f 34 0x1330232300129022706f0233c20141e01ce1d281c3c1a141614152813320d04e71b]⟩,⟨2,0x2615a261fe8f0b0bda320,0x1001010201110,[.raw 2 0x1f77f57 21 0x13802053605340a33053005250a230220081d0a11]⟩,⟨2,0x335a9731e33643344730,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x286514c73184516579cc2,0x110010000112,[.raw 2 0x35f7fd7 21 0x13002053805360a330531052d0220061d02120a11]⟩,⟨2,0x80a4c972de8dc7436c1a,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d0201370131012b06]⟩,⟨2,0x8a80d5bb27677c3467b2,0x1001010121001,[.raw 2 0x1f7777d 10 0x131012d012b06013702]⟩,⟨2,0x2e5a81661be17b5b5192,0x1000120111100,[.raw 2 0x1fdf55f 19 0x53705340a33022102190418020f140f012c02]⟩,⟨2,0x124259ab1441fe45f5f8a,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x3923acf0de08ec230244,0x110101021110,[.raw 2 0x35ddf57 10 0x1370131012b06012d02]⟩,⟨2,0xa1435237f519e6b50aea,0x110101210001,[.raw 2 0x35dddfd 21 0x53605340a33053005250a230220081d0a11013802]⟩,⟨2,0x73cf4e0264992f555620,0x110121001110,[.raw 2 0x35ddf57 14 0x13701330131012c012b0a012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6790.length) := [(0xde9c8bfa09ae6ae78686,13,49),(0x2473348f02979fdc9c010,13,54),(0x108b4758b5e09c45c39ac,14,14),(0x2160227d38e9e71b0d4a,14,39),(0x294b6175c9c87e499db70,14,48),(0x18c94aeb0236f946637d2,14,49),(0x110c4c998475b7aa1f504,15,48),(0x11f2f9ce46b27e4b6a3a8,16,17),(0x39bdc5f9f3c41deae5c82,16,43),(0x71bcc00e7114b67c2d676,16,53),(0x23d0be94e315f05994414,16,54),(0x19feba6450f04bf272e64,16,56),(0xc579506ff5353fce00a4,17,32),(0x1135f465ec5bf8aaa79e,17,39),(0x5d97285e855dbeef3310,17,43),(0x1a486fef551119e5cf694,18,32),(0x162c09f6985a75eff708,18,38),(0x1c95498b4b8b6ee50a274,19,43),(0xb880bb4a45c62651dca6,19,56),(0x2853f1e7141daeae5f4c2,20,47),(0xf78741abb4eadaeef4f8,20,56),(0xe895966a8102faa2b90,21,29),(0x18d54f0bb3b7bbb70c0a4,22,25),(0x5c2f8c31b3b269c29ad4,22,31),(0x95570a9fb401d0b735dc,22,33),(0xd6487cbc95f2a0b370b4,23,47),(0x2d8d48a9ab9dec0a47ba,24,39),(0x39b3e4d29a4f941852ea0,24,52),(0x33f084399029ca745034,25,25),(0x1d184b3cc998f5854f174,25,29),(0x36a125e8dcc1fd283d40,25,47),(0x80540f8d870b36b5d85a,25,49),(0x6a65d231b2216722b10b8,25,56),(0x327d701015648f26e78c4,26,51),(0x1d665cf21f99522b4e5bc,26,54),(0x89cec0fd9bcd3a7ee6bc,27,29),(0x8da1398c24fd562273e8,27,47),(0x59c7ef1ea60886fd6f0ec,28,29),(0x84c841805abe49f0c62c,28,32),(0x1ee85b8df60aa81cbe090,29,29),(0x45edcfcf212663883970,29,38),(0x49df640be9464762a4ea,29,39),(0x132ee998613f7549ffce,29,42),(0xf48f800c2d8b03cce58,30,47),(0xb099cb972e1a3a5f7c8,31,39),(0x1236b5381f69ebbae391c,31,49),(0x44e179f13dc0a222c6b02,31,54),(0xa5152dfa2a2e81dbb1c4,32,32),(0x2b66c727dd2ad63f96ea8,33,35),(0xe165a11f56264255cb2,33,39),(0x4580abab7d5b9b575e66c,33,48),(0x2b93f95a042ede158b842,33,54),(0x1574d58f2d2452dd3c076,35,38),(0x4244a116220cb02489c6,38,48),(0x301a9302aa05a22796bf,38,49),(0x4bb788bec70f01615108,38,51),(0xaac2fc435b23c0396f24,38,52),(0x11b870862a761313a825,39,46),(0x12b72bdbbb0e4946454a,39,49),(0xabd3fa9ff3d830d18f87,39,51),(0x128f51709994b4b5385d,39,53),(0xb3d41331f252dea8ccb2,39,55),(0x5c4ee3c0401ff18c727e,40,49),(0xa2da9ad4b6090c58a562,40,51),(0x8203622b651c39874597,40,52),(0x5efed09d2b25cdf4af8a,40,54),(0x1bba0ad4cb520768f306,41,51),(0x82178909a0de743f3a2f,41,54),(0x5bb60fc6e7469de86373,41,56),(0x49e94f401f4dffe87158,42,43),(0x90ae63ff510d743fe0bf,42,47),(0x2d22760c18ba1e54fb6,42,48),(0x124113e57dcee077bc6b,42,54),(0xb31d15fed77f4b5b0e451,47,47),(0x87ae2ad26b62bf33e328,49,49)]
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
theorem conclusion : AffineWireTree.Solves t6790 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6790

namespace W113Vega13.C00.N6791
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6791
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6791.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1096853ed78f2c14ae2b0,0x100200111100,[.raw 2 0x37ff55f 32 0x12b027d3801e13301963119307d2e192d032a0227641d14152814320c02ac19]⟩,⟨2,0x593cc9650e13a2c36ce2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3b949929f1865a275f32,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201370131012d06]⟩,⟨2,0x16fa7dac7f066ff9cbca8,0x1001010101112,[.raw 2 0x1f77757 10 0x1320131012b06013802]⟩,⟨2,0x42009492c921edc7730a,0x1001010100112,[.raw 2 0x1f777d7 10 0x1320201380131012b06]⟩,⟨2,0x841499a0caf6ff80d498,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2d5392e7bdf06bcc1de2,0x110101010002,[.raw 2 0x35dddff 10 0x1380201320131012b06]⟩,⟨2,0x6eecb3e86a7390b8aa18,0x110201010001,[.raw 2 0x35fddfd 10 0x1380201330209020106]⟩,⟨2,0x1ee7fa493aeaba044dd4a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x22d39e64e6b2157b11e4,0x1000210101110,[.raw 2 0x1ff7757 10 0x1330201040138020904]⟩,⟨2,0x1a16bd2633e9299029a,0x1001210101100,[.raw 2 0x1f7775f 10 0x1330209040138020104]⟩,⟨2,0x1377e2bf5f010b562463c,0x110201010011,[.raw 2 0x35fddf5 10 0x1380201040133020904]⟩,⟨2,0x19b1cd27a515702c14430,0x110010000112,[.raw 2 0x35f7fd7 19 0x1300205360a3305310a23061d021802120a0f]⟩,⟨2,0xb2fc7a74daa9cf84ed7c,0x110101020110,[.raw 2 0x35ddfd7 10 0x137020131012d012b06]⟩,⟨2,0x169e8b1fee8ef3212be2,0x1011011020011,[.raw 2 0x1d75ff5 10 0x1370131012d06012b02]⟩,⟨2,0x145097b3a2af12b5bfda,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x331f0461c64cf7778900,0x110101021110,[.raw 2 0x35ddf57 10 0x1370131012b06012d02]⟩,⟨2,0x4540d56fa6988e2a7892,0x111021000011,[.raw 2 0x357dff5 19 0x12c02053705340a33022102190418020f140f]⟩,⟨2,0x905441fa7ab85dc324c,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d0201370131012b06]⟩,⟨2,0xe8306b1440302c5520a,0x1011211000011,[.raw 2 0x1d75ff5 32 0x7d3801e13301963119307d2e192d032a0227641d14152814320c02ac19012b02]⟩,⟨2,0x495f71da0d634bb8f82,0x100120110100,[.raw 2 0x37df5df 14 0x1370133012d012c012b0a013102]⟩,⟨2,0x1f5541dbfe70ae5d7c30,0x110121001110,[.raw 2 0x35ddf57 14 0x13701330131012c012b0a012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6791.length) := [(0x12b67a7175d60b49098bc,1,14),(0x4f3420503a8aef5deddcc,1,33),(0x90d1df8263c40342a186,3,38),(0x846aaf6b8bb02b617936,9,39),(0x107cfa3d075b26846c2f6,14,48),(0x16f24c4ce2ceb41dbe5c6,15,51),(0x1401d5b137738d5adff8c,16,53),(0x4dbae970116f4245873d8,16,54),(0x185e65094bca0ee84378c,17,29),(0x40ba5fd4af910bd226e50,17,35),(0x20d59c14e5431808fd98,17,39),(0x363bea5e8672575f27d84,17,52),(0x1081c08747e5b8109154,18,38),(0xb9c1909d4397b96da220,18,52),(0x6bd6829ffd2fa09e4ddc,19,53),(0x1d702828aa04a7dddb29c,20,44),(0x6ec86b1f9be37007e638,20,50),(0x4c8dbc9edf0d9332a39c0,20,51),(0x562462ed9871321daa5b8,21,35),(0xb7244fe438cd75816362,22,43),(0x2e114fde122f722c338e,22,48),(0x347b757f63294b483880,23,29),(0x2b17e9f89e13ababdad6c,23,35),(0x946d2962f239e960871a,23,49),(0x5d17e57e20834825bdd0,24,25),(0x22d4d7709f467628dfa20,24,35),(0xe0b76a2c0c70bfe38e5e,24,44),(0x161db40f9f4838fcbd6a,25,46),(0x304f1a6ecc4fcefb28548,25,47),(0x27bbf36bef33e816f5348,25,49),(0x44c5faf623a34678bae6,25,54),(0x25c6f5fc8624af4337b28,26,35),(0xedabf46c416ed5bebef2,26,43),(0xd2419938c5caf000d6da,26,54),(0x1a774de8b0beab3c1529c,27,35),(0x6713cd67acfe735711dc,28,29),(0x2619110efa5a2f06a4cfc,29,29),(0x2e9e88a1cb7c670911eb8,29,32),(0x35fa014c12cf34fa5cb4,29,39),(0x131251f44fc2dc90ed13a,29,47),(0x7beed625e164b1968bf2,29,51),(0x14c7d58f8c967fbce1c6c,29,56),(0x1bea782d1c60a332c7a26,30,51),(0x134a2fab9917185e0c814,32,49),(0xd1f8ddadfbdd92779350,32,51),(0x3e754259de555c8a02b2e,33,48),(0x1807588d01a8e36058d7a,33,49),(0x2d2f5917cd1ddf472a75e,33,54),(0x1a42c5c794ae3d53c14e,35,38),(0xbe80e67b2806a08cfd78,35,39),(0x4cf4b568faa109375d16,38,43),(0x118619de43f29be7b17c1,38,51),(0x32ef592ec61e7a876ca,39,39),(0x2025de83fcc8a56e6ba9,39,43),(0x40d6b99bd0321f8df174,39,48),(0x13face6f432da0c206b1,39,50),(0xec7a541a27ef763f2119,39,53),(0x46116ca944cd9aed75b9,39,54),(0x11859fdf96bc619ef9498,39,55),(0x8610e28d43d42b38512c,40,49),(0x35b804b5c4aa250046e97,44,47),(0x4e6e119e057da2428c360,46,46),(0x42b836a4c07692996617d,47,47),(0x9fd69163d4d78765190,47,50),(0xe9caa6a9602dd1e82c54,48,48),(0x84a18b19a69b903714eb8,48,53),(0x1fdccdbf7c929d1b89afc,48,54),(0x755dacab073295cc08e9b,48,55),(0x47aab7d755ed9772717f9,50,55),(0x605089b3f97f66a67c37,52,52)]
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
theorem conclusion : AffineWireTree.Solves t6791 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6791

namespace W113Vega13.C00.N6794
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6794
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6794.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1481c4f771db9e80e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3714267471bbc282,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x8d4840fa574a56b8,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x4bfdb1ab99ef8e6,0x1011011200011,[.raw 2 0x1d75ff5 27 0x53605340f330f3105250a2428230a1d021908150a0c2317012b02]⟩,⟨2,0x7056b8995b38ff38,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1581369b2029eb9c,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x14742c4f36383cf48,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x21be8059272b098da,0x1001010100121,[.raw 2 0x1f777dd 6 0x13202013802]⟩,⟨2,0x4016d89f368335a8,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x279c9f0a8b38cb76,0x110121001110,[.raw 2 0x35ddf57 28 0x4b38193732333230322e042701260a210a201e1f0a1b01af17012d02]⟩,⟨2,0x72d564dc1b66c94a,0x110020000111,[.raw 2 0x35fffd5 29 0x130027d383237019633323103270726281d46191e183c17141202f717]⟩,⟨2,0x1d4c2398d35ae768,0x111021010011,[.raw 2 0x357ddf5 21 0xa370530021f021e041d021c0219080d1911013302]⟩,⟨2,0x6fe9059226b2d222,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6794.length) := [(0x60c0d168f0fe3778,2,39),(0x1924a5207fb3e39dc,12,14),(0x49b6fd3362b14a5ac,12,46),(0x566c2bf7fda99751c,12,48),(0x1e239d4b8284ac356,14,48),(0x188afb38b66e66674,14,49),(0x3587309fafd6192e,14,53),(0x472fbe2f8e8ea5560,14,56),(0x1ddd9753d33863fa,15,51),(0x7fcd3a94d158f2cc,17,19),(0x10cd35d91049be960,17,35),(0x1b96c4f67185a0be,17,52),(0x1352859a1becca688,17,56),(0x16ee1dde7eafd6a0,18,29),(0x121fb2c8c708c816e,18,46),(0x1c8dc54825f766f24,18,53),(0x8e79a871b3e58dc0,20,25),(0x16d2b48f90bd863bc,20,29),(0x9b54a54a31042e44,20,35),(0x8309c1001520c25a,20,50),(0x596664174983a61e6,20,51),(0x9349171b8d37e7d8c,21,35),(0x37f2bf66cc6641df6,21,51),(0x1e5972569b1fe9f2,23,49),(0x5612c90c4ef959d4,24,25),(0x9638143d477fae81c,24,35),(0x1e3b561801ee9af58,24,49),(0x15afd8f9b4e79c2aa,24,52),(0x8a0c970d1e47cb5c,25,29),(0x11e0843e2e1bd71c4,25,55),(0x4719b7ec75fa22ea,26,51),(0x1204a92d34a5cfb0c,28,29),(0x4dc04997863dfb6,28,55),(0x10d21efde61532494,29,29),(0x5b25140ff81da12,29,39),(0x144fe69d770c6c406,29,47),(0x49d051808295d74ca,29,49),(0x45c7cf14eea72f152,29,55),(0x4fa0ec710d0a1c24,31,52),(0x2d9ef1a7063a4d210,32,35),(0x12b672746305a68c,32,43),(0x6c24c600d5ec7e8a,32,51),(0x1425b587592510be,32,54),(0x280a2e831ba506a00,32,56),(0xef09bed60e3f377e,33,49),(0x380366fa0f57160f0,33,51),(0xd852dd3d340f4540,33,54),(0x2e12bf1096c6c77c8,33,56),(0x13ce4f85459c65bb,38,48),(0xc39d1be187aac600,38,51),(0xee6a351fda5dcb8,38,52),(0x7ac5fb3ac59b309d,39,53),(0x4455e5cbe7d56304,39,55),(0x2c6158893cdd62e1,40,49),(0x13bfc98ab464ff1d,41,51),(0x30e527f8c2170fc,42,55),(0x1947649e81f7afe29,43,43),(0x121cb46bade9e35f4,43,52),(0x9bef311f8b8b3f37,43,56),(0x2033a911f6c0de8cb,44,53),(0xec68ad9b68acb5eb,44,55),(0x40d720ab5c1b61b6,45,46),(0x325a797ab2d2a6ab7,45,56),(0x5585f657e56af1cd8,46,49),(0x35329e81087c12e5b,46,54),(0x2738f5633af409d11,47,55),(0xda9e55ac1a671f93,48,48),(0x7493ea1ad90fb82e,48,52),(0x35ed4403cf0698342,48,53),(0x1169fe4b2da282642,48,54),(0x10b1b389cd510528f,49,53),(0x155596ea8fc23f02d,49,55),(0x53830b5adac091500,52,52),(0x8fb38cc76eadacabd,52,53),(0x212891e027edeaa49,52,54),(0x1bdc3e71e12c33d64,52,55),(0x76d249edf36ae3baf,53,56),(0x1501e7e57b77524f,54,55)]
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
theorem conclusion : AffineWireTree.Solves t6794 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6794

namespace W113Vega13.C00.N6796
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6796
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6796.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1553dd733b083abf95d624,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xe89ef3ff1c72c1dae8a02,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x6439f24016b7f3e8af796,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x3580e68349e0cea4c6b70,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x34d6ee9a6e371938e4e540,0x1001010200110,[.raw 2 0x1f77fd7 32 0x139026e3423310a30022a5a2446230a2130200a1f221d261c0e120a1001d71b]⟩,⟨2,0x3aa0e0158e025c9357db30,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x49cdcad5f20a6a5c690d4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x39a7812ae7b03803f6b7a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x95e658dae15f5d1150f32,0x110020000111,[.raw 2 0x35fffd5 31 0x1300219374b344b331931322e042701261420321d0a190a180a170a117d1b]⟩,⟨2,0x1244087a9724b70e60400,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x4c5051ce667799c9d3574,0x110021000111,[.raw 2 0x35fdfd5 25 0x130020604053905360a34053305310220041d021802110a13]⟩,⟨2,0xc8b43b0a414e39dbabf6,0x1011021001011,[.raw 2 0x1d7df75 29 0x131020539143819360a3319302d2e0a2d322b0a251e24122002193219]⟩,⟨2,0x3c072a92c55d2891cc358,0x111001210011,[.raw 2 0x357ddf5 25 0x322c012902842328203e1d141a141614130a0d01cd13013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6796.length) := [(0xb6e7d5f31e327013e90e,14,39),(0x3f3e67b9af844ff2f42a1c,14,48),(0x2bf44eae4e49f3ef59437a,15,48),(0x2773b00761171f03abec98,15,51),(0x579089f0c58418c899948,16,17),(0x1037ff93cced8b4a25f290,16,33),(0x6cf323d4b6a60475a644e,16,43),(0x20555a76c20b232865a496,16,53),(0xbe8678e19e9fe7bed1e3c,16,57),(0x2d62e4a28f9295c8f56bc,17,19),(0xfad7fd2cee159f17137b0,17,33),(0x22622e216d2b1743f2784,17,39),(0xd30085b0b18175bd97872,17,52),(0x46afe81f2cf31a6f69f58,18,18),(0x8638b1e36e5e4b7851e70,18,32),(0x59af9028534e2f4ec2610,19,33),(0xcbac580c6e21615141252,19,53),(0x8ad7c1ad92cb8c42b0eba,19,55),(0x383bf8b041b2d6944dbeea,19,56),(0x97a3f4989a6d34d88664,20,33),(0x219e2567eacbc86743a52a,20,46),(0x43e5045b43ce3b60a1078a,20,57),(0xbf7113018ebe6fb9293b8,21,29),(0x11926892fe72893c671274,21,33),(0x329c086f30bf6b2c35c3c,22,25),(0x149b054bccdb0dbf22f270,22,31),(0x12dd32e7d565cf9a835522,22,51),(0x493e63bd8ac39c5c1a178e,22,52),(0x199500b57d16edcd510a0,23,32),(0xf5a687f754ea636251c68,23,35),(0xff05be48d793c6a5b1600,24,36),(0x4778df8b7a3d5597b846e,24,52),(0x10e71786949ec9ae14c44,25,29),(0x439c7b393465803af92d4,25,33),(0x3466a8922e283e4af1b30a,25,53),(0x54dda98447067bca229982,25,57),(0x15344adbc9158135947d98,26,33),(0x1c98517aed16e877eea3e2,26,49),(0xf595dc619b587134d7cd6,26,51),(0x4bd28a659218c4d5975a2e,26,52),(0x3d97d4d4b686cc48b81a34,27,49),(0x1b7bbd795dddaf782fd88,28,28),(0x3d70e9e7161076865a42d4,28,29),(0x17a371df57f1edac2853d0,28,32),(0x7ef1d44112d9ea2fbb88c,28,47),(0x2980759fd089758af3f8a4,28,56),(0xec0f11135e74c392baac4,29,29),(0x4fa7b5ea9687c61856cb6,29,39),(0x63fd5f1cf468f85192fd0e,29,55),(0x1b3d822a90bee1ee62d264,30,56),(0xfb41280e3ea065c5d54e4,31,32),(0x1e8de4d57508b5a514b650,32,32),(0x28c2be57d9f59c32cff7c,32,42),(0x781f1dc54acbb094db0e,33,39),(0x1279c2bf5650bac9b3d2d6,33,57),(0x16182e9b62f94d21dd828c,35,38),(0xb09399ca13a10a44109e,35,40),(0x1370763f99fa95a029258,35,42),(0xa4a159ef195ead181bcc,36,38),(0x1012f09021346c8548a68,38,48),(0x6a107ca192f73e5ab2668,38,49),(0xc63a116d417f52debe2c3,38,51),(0xe3e816ff2ef1821cf25cf,38,52),(0x3bbbd08e904af503325da,39,43),(0x56a578a0c4371bba96bbd,39,46),(0xbc1e5b318b92a2711b348,39,53),(0x11b5d25f1a6f50f30e832,39,55),(0xbf3bd64d88c6733dcdb67,39,57),(0x886d03f36fc002400a9b5,40,49),(0x4e02df2a43521e00fe426,40,51),(0x655f96ceecb8137a3f90,40,56),(0xa4780fc4e2ac72e8461,41,43),(0xb9b12a333ef82f89cb3,41,51),(0x7e6e7cdc622f41605671,41,56),(0x2f32920de270b66db7f20,42,43),(0x4669f848f79aedb5a68a2,42,51),(0x28c4cc7308f43cd189e0d,42,52),(0x4f0e01a81b6563efb134a3,47,47),(0x4e48d6dae6dc1cc2653cfa,52,56)]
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
theorem conclusion : AffineWireTree.Solves t6796 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6796

namespace W113Vega13.C00.N6797
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6797
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6797.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x24062f296cd4a715c,0x1001010100112,[.raw 2 0x1f777d7 6 0x13202013902]⟩,⟨2,0x22d69725f0426e83a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x188f42cca53c04306,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x244141b41e12923d2,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x26e2bad6aaf58874c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x48333c3cb3c569b4,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x63d8b66137358d3b6,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x1084c691c011274ae,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x5d01fea7c246437ac,0x1001010100102,[.raw 2 0x1f777df 8 0x138020139020104]⟩,⟨2,0x178b0b0f08368765a,0x110101011002,[.raw 2 0x35ddd7f 6 0x13902013202]⟩,⟨2,0x11d1cc0253cfbe7ae,0x111021010011,[.raw 2 0x357ddf5 21 0xa370530021f021e041d021c0219080d1911013302]⟩,⟨2,0x2a799ed9a666b104,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩,⟨2,0x215241d549cd2cc7a,0x110020000111,[.raw 2 0x35fffd5 31 0x1300219374b344b331931322e042701261420321d0a190a180a170a117d1b]⟩,⟨2,0xda18592c17b4cc80,0x110121000011,[.raw 2 0x35ddff5 10 0x12c0224040137020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6797.length) := [(0x10cad5ace28bb0efc,1,14),(0xf031c5d9ab1d4cd94,1,17),(0x4a4779340b6a6018,1,22),(0x730eb38373f86a70,1,38),(0x3ad589f06d0257964,12,14),(0x3285fa4ee55bfeec4,12,18),(0x5b5a3c57378b5a29c,12,19),(0x311ee1538863c66f5e,12,48),(0x3dc171c097af4bbf4,12,52),(0x45e0825ad1d799ac8,13,46),(0x84b76192058ef6248,13,49),(0x3db174e68f48340cc,14,35),(0x7a4f84797f387416,14,46),(0x1cb9c46c0ee832ec6,14,48),(0x1f9a9d85351d933bc,16,43),(0x2f37a6380c5486ed4,17,35),(0x330c67aaa421efc68,18,29),(0x9b3c2982d7f2323e,19,53),(0x30f10f895cb4a41dc,20,25),(0x264d9ba57da317162,20,48),(0x1928d7f2a5251d84,20,50),(0xaa8edeb004e96ad54,20,51),(0x1c336089e1dee38434,21,35),(0x31e3fb36a690cf62,21,39),(0x60990f3b010cce0f8,21,50),(0x100a26fd44a107a75a,21,51),(0x3c32d7c8a5ee438ca,21,56),(0x5a059b1a3a4354a14,22,46),(0x2b7f4adc18a25d1808,24,35),(0xe64e198ed88557fe,24,48),(0x94ba62f2f891e9550,24,49),(0x10ac3bb313e3b65cb8,24,51),(0xd12e6ce0e2439060,25,53),(0x43bb29c7f52441b36,25,55),(0x1c1cd64fec8e6bc7c,25,56),(0x9231b7a32ec96ddc4,29,29),(0x871caf1d40e172c2,29,39),(0xf561739ccad77c682,29,47),(0xc6b5366ead1a324fe,29,49),(0x1bde4f440b92144da,29,51),(0x11266d352676c8dcc0,29,55),(0x153429c9e200ced80c,32,35),(0x29c8f7e1a660e9548,32,48),(0x2a1560848bd2a0e9c,32,49),(0xe9fa7bd6dbceaf82,32,51),(0x6f41965373276bc1c,33,49),(0x72a355facece453a4,33,51),(0x2ad2d3fe85a224700,33,54),(0x67d44cc3418f13a6,35,38),(0x5e9d43c644888da,35,39),(0x2772b0fdae6a9bf7b,38,51),(0xc337a301f10fb405,39,48),(0x21aa539f1f4bc5598,39,53),(0x289902e15e728711,39,56),(0x3ea8dc231f580eca,42,55),(0xa752e206c970c6fbc,43,52),(0x1413df51a6db5a408a,43,53),(0x4c2a2a43801b68db,43,57),(0x9ed099de9f900fb05,44,55),(0x5bbff62f865489cb7,45,46),(0x1a5ca79880611b6ff,46,52),(0x59e37c3eb29a13278,47,47),(0x16274b7e9358cff759,48,48),(0x2da232b43d9c8a76f,48,51),(0x2fc7131607eaef616,48,53),(0x13803e667994ba34f7,49,49),(0x74f08f65450949a81,49,52),(0x148f6f133b91de31b1,49,54),(0x102a3eb3086d638e1c,49,57),(0x590bc0f2f24c8d89f,50,56),(0x38db89a2a666840e2,51,55),(0xf1a4a888c822e32a8,52,52),(0x245a264f662aca9d7c,52,53),(0xebb883f1b25975299,52,54),(0x46a497f9179a4f2c1,52,57),(0x7df06d62098a8156b,54,55),(0xd21a81009d0ca227,54,57),(0x47a92fa3e4c689813,55,56)]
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
theorem conclusion : AffineWireTree.Solves t6797 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6797

namespace W113Vega13.C00.N6799
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6799
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6799.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xdfb13f646b2a8f096e5d8,0x200100111100,[.raw 2 0x3fdf55f 30 0x12b022d3719361e3419310f2d322c0227142302160c12220e1a0d01d219]⟩,⟨2,0x2a72bde36f201270e6da2,0x1011011200011,[.raw 2 0x1d75ff5 38 0x1fa374b3601af3101af2f01290a28042703f423461d01aa19281601aa151e1407b61b012b02]⟩,⟨2,0x1c14cbfad843c9ecbd6ae,0x110101011200,[.raw 2 0x35ddd7f 6 0x13802013202]⟩,⟨2,0x3265b8478256fc9069caa,0x110101021100,[.raw 2 0x35ddf5f 8 0x13802012d020104]⟩,⟨2,0x1956123a51a717ab1db42,0x1011211000011,[.raw 2 0x1d75ff5 38 0x2ac37193601af3302c53102932f02ac2e192d092a012601b41d64181e150a0e05a31b012b02]⟩,⟨2,0x6ea314e6eaddba4f02b22,0x1001010100211,[.raw 2 0x1f777f5 6 0x13202013802]⟩,⟨2,0x2f162f9b9ab24b8eab5ae,0x1001010120011,[.raw 2 0x1f777f5 8 0x12d020104013802]⟩,⟨2,0xdc6a44c6c916e733a60c,0x111021000011,[.raw 2 0x357dff5 8 0x12c020133020404]⟩,⟨2,0x1cb68a7da721ed6e88932,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133020404012c02]⟩,⟨2,0x58d1b31f4403706ee97a,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020138020104]⟩,⟨2,0x1fcd6eef3d23b5b8a39d4,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x17de50aa4902f98195f08,0x110101021110,[.raw 2 0x35ddf57 8 0x138020104012d02]⟩,⟨2,0x43babab7f8b3bc0e003ba,0x110121001110,[.raw 2 0x35ddf57 12 0x1380133012c020108012d02]⟩,⟨2,0xe95214c7f914d20a03c2,0x10210101100,[.raw 2 0x3df775f 23 0x12f020f37053605350532142e0f2b041d021204111913]⟩,⟨2,0x2ce2269626c52b3bd7992,0x1001210101100,[.raw 2 0x1f7775f 25 0x13302090405380537053405300a240220061d02190a011413]⟩,⟨2,0x65036ffab394666622456,0x110020000111,[.raw 2 0x35fffd5 21 0x13002053805360533053102200419021802120a11]⟩,⟨2,0x5b16045e97402f235700a,0x110201010011,[.raw 2 0x35fddf5 25 0x5380537053405300a240220061d02190a0114130133020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6799.length) := [(0xdd05a95bfcb39e87a55b4,3,22),(0xe8719e9329cc5297dc138,3,33),(0x1a0c51007054eaf46e7910,13,49),(0xc8ba28686566c9e88c22,13,55),(0x23743208f18deb4ef3ee,14,39),(0xfb786ce8e16acd7305512,14,43),(0x69d29830b0720ab723ea8,14,48),(0x16f9ae15e56ccece2022e,14,53),(0x14eb8393a70f8e394b46b0,14,54),(0x14c1c623fea5f660dc7f1a,14,55),(0x1d7e6ff60ec8799d64b4e2,15,43),(0x11b9a1b87a29ecafdb3624,15,49),(0x3b1011daf642b173dbdc2,16,43),(0x1abbe7118c57aeb00f854,17,22),(0x468b3b2c096b001ae3e28,17,35),(0x8fc7e86ad4cf00fe57f3c,17,50),(0x333a01d99406482cfcdf8,18,24),(0x1ffd1c7ea97ed904b6626,18,43),(0x159a74e33e1358af1356b2,18,53),(0x14d9c00a7bd3c5f806461a,20,51),(0x5705352f91136b281cc2,21,39),(0x1aa08161926d3dd423056e,21,49),(0xc9db9f558761165166914,21,51),(0x251c72ef6226726ca3a06,22,43),(0x3da7647a533e3479d7ade,22,46),(0xd5d9eb22709d20dee2f3e,22,51),(0x7eea077cfa404f66c5c78,23,29),(0x1612f895a97a299b56aa,23,54),(0x3254a12705f54493786b4,24,35),(0x1dad3df3293fa276a1c0c,24,45),(0x163d838794cd79f5680558,24,49),(0x5427fe1d7db8cf1dd34cc,24,51),(0x2dce3b53d91941261d486,24,54),(0x6faf81c361e7eb6e967f0,25,29),(0x3e36eb601317392703ae8,25,45),(0x651c949c82b50fa0c8308,25,47),(0x20ad1dcaa0cacf8006696,25,51),(0x29a22f7a74ba62478833a,26,49),(0x78029f0bee69451ac8e74,26,54),(0xe82d53705dcbf56c95dd4,27,35),(0xd69ed9e59595d1cc4cdc,27,54),(0x2385056bf2e72d0c9a150,28,29),(0x80b2bb8feffe4eb0de3c,28,51),(0x386142847c311759be540,29,30),(0xd7dfd3de742544f7fc02,29,39),(0x5928b395b0a6626fed98,29,40),(0x96d343b9a00227d6cb00e,29,47),(0xb770cc20dfac470726b84,29,52),(0xbeeef7dea96bc955067d0,32,32),(0x40a55635986cc8913a784,33,48),(0xc74266464634d09783e8e,33,49),(0x43b173107222b317ef56a,33,52),(0xeb9c081028a4cca63bd86,33,54),(0x212edd856a8845f72f7186,33,55),(0x3a98b93eacb4776bf078,35,42),(0x31a571a3204ad8a719f5b,38,51),(0x8c6f63e3acf691a93b89,39,48),(0x3ce9567f8a4debf661c9,39,53),(0x18a02ae7f33876a5da3eb,39,56),(0x6428299f173c1d2329ca,40,46),(0x2a9c7bf995993d92ae25,40,49),(0x1382c807bdab154b6a55c,40,51),(0x6ab571b595819b3b2893,40,54),(0x5948e4c2c2a85bcc776,42,43),(0x2b296387705c6a23c02864,44,53),(0x982c398ceeadc32a4a7f8,45,54),(0x4da509f92a7e95309a21d,46,55),(0x1b27d79f72324efca058c6,47,47),(0x713b96ae92cc931b9d472,48,48),(0x323c2da61cb2ca340607bf,48,53),(0x171d7c6de7a4811beb8b,48,55),(0x26cb5a2609b688b0ad1ae0,52,52),(0x4b0f942e16a72c3efee8a,53,53),(0xf0a0e0a41bfcd85398b1,53,54),(0x1df004ce20cff83f957d48,55,56)]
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
theorem conclusion : AffineWireTree.Solves t6799 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6799

namespace W113Vega13.C00.N6800
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6800
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6800.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3924bdf394240b7c43a,0x1211011000011,[.raw 2 0x1d75ff5 40 0x643801fa3701963601963401af31193001fa2c04280b27019623461201e60e01b40d0adf1b012b02]⟩,⟨2,0x6539ace8a5e2e70d210,0x1011011200011,[.raw 2 0x1d75ff5 23 0x2338053705362331052d0129102002190e154613012b02]⟩,⟨2,0xe8c85ddc07eb581cece,0x200100111100,[.raw 2 0x3fdf55f 40 0x12b02643801fa3701963601963401af31193001fa2c04280b27019623461201e60e01b40d0adf1b]⟩,⟨2,0x10e9d070a50a3d25a8b8,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13802012a012901280127012614214620141a01af11]⟩,⟨2,0x7da64637954d3bfc3c4,0x111021000011,[.raw 2 0x357dff5 8 0x12c020133020404]⟩,⟨2,0x21f95cfec8cd0711626,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013802]⟩,⟨2,0xc34f4fe4ac0cfcc072,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133020404012c02]⟩,⟨2,0x134a6f2717b1ea69904,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xdc8aaa2d8b124ca21c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0xc414ec974b76f2ac4b2,0x1001210101100,[.raw 2 0x1f7775f 23 0x133020904053705340530052e0a240420061d0a011411]⟩,⟨2,0x602084a4e29c0b23c1e,0x110020000111,[.raw 2 0x35fffd5 21 0x13002053605330531052e04200219021802120a11]⟩,⟨2,0x226a97a656e065488a2,0x110021010011,[.raw 2 0x35fddf5 25 0x5370a360a340a30142e052c0a230221082014130133020904]⟩,⟨2,0x38902d64d28721bbbd2,0x110201010011,[.raw 2 0x35fddf5 23 0x53705340530052e0a240420061d0a0114110133020904]⟩,⟨2,0x13b1f127d900a135bba,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6800.length) := [(0x2d20ccf1e1b11168dac,2,39),(0x33de7d50c7bccec454e0,3,13),(0xf1352dfcfa1dc272ac,9,39),(0x49a00087198d0c716fa,13,43),(0x361b7859f0751590d3c,13,48),(0x1587581e6ac4572fd89a,13,53),(0x376fae85f1f7140327c,14,14),(0x2338a19367f10b59fd8,14,17),(0x37595cfd0f63e15f7c,14,39),(0x1018e584b930b910dca,14,54),(0x32b4a768be013c06124,15,43),(0x39820469940593bb6f6,15,52),(0x86363ad0c9b9a5b8998,16,43),(0xa16ff914f532dad0ee0,16,52),(0x5dfbd8ddea9dd1cfb6,16,53),(0x24a4418854f3747ac84,17,17),(0x502e535a5b6d519acd6,18,46),(0x2380ae3c0d7c1310f6a,18,48),(0x3c7d0217dd358576e88,18,53),(0x3b741f54d9c0c80cf9a,19,56),(0x18cc0d3d9654554e3a44,20,51),(0x5143f299b0ffe020b04,20,56),(0x1b26858c6f94a111ae38,21,49),(0x4061dc2c0fdb5ec9ba0,21,56),(0xd61e4cfe33d484551a0,22,46),(0x2ae166ff5bbec9b556ac,22,51),(0x30c685bca3c36a61cb4,23,29),(0x5dce12b0f2a61e9cb0c,24,24),(0x1339ba3cd7dd3ed8ef78,24,45),(0x30f274d2817549ac9ea,24,47),(0xe8bac993ff342a4236a,24,49),(0xfde8359325d841c60e0,24,51),(0x124d23c99dd92a64e798,24,56),(0xb2ed9eedf80f525d878,25,29),(0xcc6139ac62394542c62,25,47),(0xa1aee5d46e27c772bec,25,49),(0x2181b152df2ad0b7af8,26,49),(0x1fc802d4fbd60c25286,26,52),(0x279951e0931cdc219290,26,56),(0x360c46a41022001840c,27,35),(0x42cca877bd0486bda48,28,46),(0x1a6d261cd6ccc2473c0,29,30),(0x15a5b52bc88662e49fc,29,31),(0x91c96213066268ea8ac,29,33),(0x100a8e2a4e3a4eb276aa,29,47),(0xe70fc15605c015f7cb2,29,49),(0x71666dd0e8923a53108,29,51),(0x78bbf67ced93b7bffa,29,52),(0x1dbe3c8c67ed83b16598,29,56),(0x1f809fedbc66eb4f59de,31,53),(0x11d8c42261be00624a8,31,54),(0xcdea34a655e0d653564,32,32),(0x2448602f1cfb569d044e,32,47),(0xcef1092242c258e5c6a,33,43),(0x1955700c7b2083572f06,33,49),(0x46cb0c597a77c5fa33c,33,52),(0x10a92f9023e042622d74,33,55),(0x21f00f2403b3b3fd64de,33,56),(0x122d54a9190473dfcdc,38,44),(0xde21d4e05711a3bba,38,47),(0x193afdb61102981c13e,38,51),(0x8ca82b2691c1ba94fa,39,46),(0x2afd9500f95fb3bded2,39,53),(0x459dd6569fd33bf78e,40,46),(0x70f1563731dca67db,40,54),(0x12f81d58c34d273f4a9,41,49),(0x1d8ea2b7e35c8e5c8f3,42,56),(0x7280ae4a1814279dc53,43,55),(0x6581ff12406f530ac57,47,47),(0x1b471e6a5f1695a5d561,48,48),(0x16c4d803519fec50066,48,52),(0x2bb3d647f935eb9d365,48,53),(0x4df032aee2d9a746fae,48,54),(0x22fa07b525218cbd2408,48,55),(0x19e9f801fc8ddaf4c993,52,52),(0x3112e25a9f575f2960f9,52,53),(0xb67b56f48fcaa838380,53,54),(0x2a3b996617d880e4789,53,55)]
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
theorem conclusion : AffineWireTree.Solves t6800 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6800

namespace W113Vega13.C00.N6805
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6805
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6805.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1cae6802fbeca2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x11825d36e5596,0x100101211000,[.raw 2 0x37ddd7f 27 0x1350131012b06053805320530052d0a22021d0216041502141413]⟩,⟨2,0x753facf831278,0x1011010200111,[.raw 2 0x1d77fd5 27 0x53805320530052d0a22021d021604150214141301350131012b06]⟩,⟨2,0x154e4725c16c6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x103296bb236d4,0x110101210000,[.raw 2 0x35dddff 14 0x1370135012f0601360133013206]⟩,⟨2,0x1be60232813a6,0x1000120111100,[.raw 2 0x1fdf55f 23 0x538053505340533053002210219041802140f13012c02]⟩,⟨2,0x1e184eb154896,0x210010001111,[.raw 2 0x3df7f55 14 0x1310130012b060135020c020906]⟩,⟨2,0x670e809696a,0x1001120110100,[.raw 2 0x1f5f5df 25 0x5350530021d061802150a0c0a0d013601350133013101300a]⟩,⟨2,0x48e6683a8754c,0x2000110101100,[.raw 2 0x3fd775f 6 0x13302013702]⟩,⟨2,0xc1751fef6eeae,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x4915715427d54,0x1001010201111,[.raw 2 0x1f77f55 14 0x136013301320601370135012f06]⟩,⟨2,0xe03f2d6409800,0x110101011200,[.raw 2 0x35ddd7f 6 0x13902013202]⟩,⟨2,0x2fc2924ca4c0,0x111021000011,[.raw 2 0x357dff5 23 0x12c020538053505340533053002210219041802140f13]⟩,⟨2,0x7898fd530dbce,0x1001010100211,[.raw 2 0x1f777f5 6 0x13202013902]⟩,⟨2,0x13e4eac3e9104,0x1001010120011,[.raw 2 0x1f777f5 8 0x12e022204013902]⟩,⟨2,0x1514ea426732a,0x1111001020011,[.raw 2 0x157dff5 10 0x13702012f012e012b06]⟩,⟨2,0x5283401cc190,0x210010000111,[.raw 2 0x3df7fd5 14 0x1300201350131012b020c02090a]⟩,⟨2,0x677200a47c2f8,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩,⟨2,0xfc4442cb42aa,0x1201101110000,[.raw 2 0x1f5d5ff 14 0x135020c02090601310130012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6805.length) := [(0x18365241c86838,0,20),(0x19a8fdce9a4488,1,18),(0xd4717b9c484a,11,46),(0x45b86c4ae0c7c,12,14),(0x21c5b8a81e04e,13,46),(0x16d6bfa8883f2e,13,49),(0x20f45e617a05d8,13,54),(0xf64db0ebb07da,14,48),(0x3ac55714de3b20,14,51),(0x2861d84fe53222,15,43),(0x180fc3d5a657a,15,49),(0x3e9f505bec749c,15,51),(0x23a7d005d6160e,16,57),(0x75282da8584a8,17,55),(0x6d908371b7d0,18,20),(0xda1edddc25aea,18,52),(0x16b7595a49e54,20,43),(0x447a522712e2,20,51),(0x79527831f6cb4,21,49),(0x267ab077114a18,21,51),(0xd97b17482b094,22,22),(0x18a3a327e6a614,22,47),(0x768f3d2516478,23,29),(0x2bcf1b41cfdddc,24,43),(0xcb8e24e6763a8,24,48),(0x8947e507e0c0dc,24,49),(0x81a0df9586cf8,24,51),(0x4d8ab6323c3d02,24,53),(0xf10deaa200ed4,26,29),(0x5881afd5929d16,26,43),(0x4ce5870dadedc0,26,51),(0xe3e53f9db824e,27,43),(0x54e8400854590,28,29),(0x31ab5c274b9d0,29,29),(0x3fd0a36930980,29,31),(0xaebe4e58d0be0,29,33),(0xbf5ed95c145ec,29,47),(0x4df7871e1cbd0e,29,50),(0x9bcbb16365d02,29,54),(0x191efd6bc4cd04,32,35),(0xfd81b1c977e02,32,53),(0x861e72f02b16,33,39),(0x3c68b637e2c06,33,48),(0x5b09f5fbc80374,33,49),(0xae07d5950bec,33,56),(0x2029c68091bb4,33,57),(0x4ddbcc396bba6,38,49),(0x10f9d424c69a4,38,54),(0x57d3ad698fa33,39,46),(0x33d00c96a045f,39,50),(0xd9e5ebe21bdd,39,57),(0xd3d8e94131b4,40,43),(0x1b09ea0a401f3,41,43),(0x25a540407969d,42,43),(0x10a90be6f4239,42,51),(0x1d8038fe6ce385,44,46),(0xfcd25367ef058,44,52),(0x4c3ba8d3299e20,45,46),(0x335a2efec19e1c,46,48),(0x4e229ef3091f9d,46,52),(0x3757a1676e07ca,46,55),(0x1f6a6b036b1e6a,47,47),(0x556b75a6bf3fa6,47,53),(0x42c26bd074a20c,48,48),(0x83250d0a0e6f31,48,49),(0x14288aed6d4b7e,48,54),(0x3bfa3b01d02f47,48,56),(0x2f816510110e74,49,56),(0x110869b927ec05,50,55),(0x1eef189f9c317b,52,52),(0x10785703e09f8d,52,53),(0x1306e61466aeb53,53,57),(0x35e0b2b195c23c,56,57)]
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
theorem conclusion : AffineWireTree.Solves t6805 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6805

namespace W113Vega13.C00.N6806
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6806
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6806.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1d82a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,18147,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b02053905371e351e31052f01290a160c153c11]⟩,⟨2,0x1f86e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,19349,0x1011012001011,[.raw 2 0x1d77f75 8 0x131020135020204]⟩,⟨2,28713,0x1011011002011,[.raw 2 0x1d75ff5 6 0x13102012b02]⟩,⟨2,0x18c2b,0x1011010200111,[.raw 2 0x1d77fd5 27 0x53805320530052d0a22021d021604150214141301350131012b06]⟩,⟨2,14429,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1c208,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013902]⟩,⟨2,29746,0x2000110101100,[.raw 2 0x3fd775f 6 0x13302013702]⟩,⟨2,0x1dfb5,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩,⟨2,49757,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,88948,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013502]⟩,⟨2,86274,0x1000120111100,[.raw 2 0x1fdf55f 23 0x538053505340533053002210219041802140f13012c02]⟩,⟨2,59480,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13902012a012901280127012614214620141a01af11]⟩,⟨2,15718,0x1011021001011,[.raw 2 0x1d7df75 19 0x131020a350a30052b021b02190418020f0f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6806.length) := [(2741,0,0),(5251,0,1),(5541,0,2),(5787,0,3),(6090,0,4),(5510,0,5),(5910,0,6),(6384,0,7),(5711,0,8),(5732,0,9),(5845,0,10),(5732,0,11),(5393,0,12),(0x4bdd6,0,20),(0xbeacc,0,29),(2389,1,1),(5308,1,2),(5790,1,3),(6245,1,4),(5421,1,5),(6115,1,6),(6783,1,7),(5618,1,8),(0x58ad29,1,9),(6120,1,10),(5569,1,11),(4976,1,12),(20253,1,45),(2778,2,2),(5784,2,3),(5981,2,4),(5590,2,5),(5961,2,6),(6280,2,7),(5712,2,8),(5690,2,9),(5964,2,10),(5699,2,11),(5389,2,12),(0x223fe,2,29),(0xc9579,2,56),(2904,3,3),(5783,3,4),(5784,3,5),(5795,3,6),(5814,3,7),(5788,3,8),(5784,3,9),(5810,3,10),(5789,3,11),(5809,3,12),(0x204695,3,56),(2750,4,4),(6186,4,5),(5738,4,6),(5144,4,7),(5875,4,8),(5752,4,9),(5849,4,10),(5754,4,11),(6069,4,12),(2619,5,5),(5743,5,6),(6489,5,7),(5753,5,8),(6008,5,9),(5503,5,10),(5954,5,11),(5584,5,12),(2778,6,6),(5617,6,7),(5865,6,8),(6023,6,9),(5445,6,10),(5986,6,11),(6120,6,12),(0x449b5,6,56),(2260,7,7),(5955,7,8),(5771,7,9),(5807,7,10),(5812,7,11),(6549,7,12),(2871,8,8),(5727,8,9),(5890,8,10),(5725,8,11),(5610,8,12),(2744,9,9),(6207,9,10),(5534,9,11),(5494,9,12),(2586,10,10),(6149,10,11),(6216,10,12),(0x2b3eae,10,49),(0xed20d,10,51),(2788,11,11),(5505,11,12),(2575,12,12),(0x3384c5,12,46),(0x187f19,12,48),(0x169ad8,12,52),(0x46ace,13,48),(0x3317e,13,49),(0x73c18,14,49),(0x1f0bc,18,46),(48242,20,33),(0x7485b,20,51),(43829,20,52),(48824,21,48),(75665,21,51),(0x5da19,22,46),(0xb1ebf,22,48),(0x3b321,22,51),(42266,22,53),(0xdaba8,22,57),(52466,24,29),(0x80727,24,49),(0x4fc88,24,52),(0x6fdf7,24,53),(0x11d658,24,57),(78374,26,29),(28217,26,48),(0x2bfea,26,51),(0x2f3c1,29,33),(0x6be3e,29,45),(0x7bcbf,29,46),(0x32f23,29,49),(0x31188,29,50),(61727,32,47),(33284,32,56),(0xf98c7,33,34),(13554,33,39),(0x7efab,33,47),(6577,33,48),(0x87b8a,33,49),(0x76f48,33,55),(0x4e769,33,57),(0x20867a,36,48),(0x96112,43,47),(0x69ffa,43,52),(0x1d3796,43,56),(0x1d13c,45,48),(0x5fa61,45,49),(0x1d8f5e,45,51),(0xbd65f,45,53),(0x10c547,45,54),(0x1093c0,46,51),(0x5b1f9,46,54),(2310,46,57),(0xde3d5,47,47),(0x493fc,47,54),(0x5df5e,47,56),(0x4c18b,48,48),(0x603e2,48,52),(0x5adaf,48,56),(0x37fcc,49,49),(0x22185,49,54),(0x60ff7,51,55),(0x183826,51,56),(0x6ef99,52,52),(0x810c6,52,54),(36144,52,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(745,![4,-7,-2,0,-15,32,19,-22,-3,-29,40,-23,-16]),(430,![20,37,18,0,-18,17,-11,-40,7,7,-10,7,29])]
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
theorem conclusion : AffineWireTree.Solves t6806 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6806

namespace W113Vega13.C00.N6807
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6807
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6807.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x52ea801ba37f766,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370133012c06]⟩,⟨2,0x7f402313a7d46c8,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1370133012c06012b02]⟩,⟨2,0x40fc4fd868b59a,0x1011011002011,[.raw 2 0x1d75ff5 6 0x13102012b02]⟩,⟨2,0x44b5b4ef7f52210,0x1011010200111,[.raw 2 0x1d77fd5 27 0x53705330530052d052b021d0216041502140f1301350131012b06]⟩,⟨2,0x5d9f9c3f8a60aa,0x2000110101100,[.raw 2 0x3fd775f 6 0x13302013702]⟩,⟨2,0x80a3d12c433f6d2,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x101b94d2fe64b54,0x100101211000,[.raw 2 0x37ddd7f 27 0x1350131012b06053705330530052d052b021d0216041502140f13]⟩,⟨2,0x5576f70454d99ec,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩,⟨2,0x51c1bcd54d1ecba,0x110101211100,[.raw 2 0x35ddd5f 26 0x12a012901280127012614214620141a01af1101380137013306]⟩,⟨2,0x2a0cc5326754566,0x1011010200011,[.raw 2 0x1d77ff5 14 0x13802370133012f08012b020604]⟩,⟨2,0x39191e49c81d1a,0x1011010201011,[.raw 2 0x1d77f75 10 0x1310222040135020204]⟩,⟨2,0xbd65f53cdf2b36,0x1001120111100,[.raw 2 0x1f5f55f 26 0x12a01290128012701261421141a461801af1101350131013006]⟩,⟨2,0x6e79726f5e316,0x1001121111000,[.raw 2 0x1f5d57f 25 0x283519342831022701260a210a1d0a191a180a175a15013002]⟩,⟨2,0x2bcb2b80b40a62,0x1011021001011,[.raw 2 0x1d7df75 19 0x131020a350a30052b021b02190418020f0f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6807.length) := [(0xb3b58c4a077c320,0,20),(0x29a94040404a9802,0,55),(0x561a2150a2d9b0,1,22),(0x141acdf4a1ad973c,2,29),(0x2f45de038c95a14,2,39),(0x3a96af77034812be,2,55),(0x5418f755c5c90eb2,9,46),(0x2d152d598dde7654,12,22),(0x2dc501f9a75c0a18,12,24),(0x12db885049b1baa6,13,49),(0x24cd84302c582dc,13,52),(0x16e98d5fe4b61d0,14,49),(0xbfd91060e22390,14,56),(0xf246aba00bcb292,15,48),(0x8497c7d2b00511a,15,49),(0xd928e90155113ae,15,51),(0x579de117fb7a1cc,15,52),(0x16b3b79603e1e54,17,29),(0xd291e1e72d9648c,17,43),(0x7ae49a0a03023f8,17,54),(0x10a2ddbb45c0648,18,24),(0x28cf570c2b25d2e,18,43),(0xd50ca7a87cafb64,18,46),(0x1802e18ede4ac40,18,54),(0x47ffcc85b0da51c,20,48),(0x20fd4c424d5acb8,20,49),(0x104f23a48c5d2ec,21,29),(0x2b60ef329b8a162,21,48),(0xa103e8d7f5804ac,21,51),(0x9f9af67434d424,22,29),(0x143ad55127eca224,22,33),(0x4daa0dcc2c026e0,22,48),(0x10fea677db6c9932,22,49),(0x12fb6802c109441e,22,51),(0x3cf633488162658,22,53),(0x2e2af2c5e92dfd48,22,56),(0x273efb3d4ffdd8e,23,43),(0x3486c6602a75ec,24,29),(0x100f1289b1bb3138,24,49),(0xf125e581058e250,24,51),(0x512a8f555e5a3c0,24,52),(0xb19387ed8ca2dfe,24,53),(0x280d7b4a851a0588,24,56),(0xc34c1362cc92f2,25,43),(0x1fc829ece6be99e,26,49),(0x1cecba8b7390354,28,29),(0x6fd4a5a54ffcab0,29,32),(0x101f15b392b35da0,29,33),(0x391f29c1735bd2c,29,45),(0xd6f39ae3ed4038a,29,49),(0xdb9e6a96760f72,29,52),(0x267df3975d71963e,29,56),(0x1f9333d33998e9ee,32,43),(0xfbfe37f5e016fa4,32,47),(0x70fc79cf5a0946,33,39),(0xa727146d8d6b42,33,40),(0x8b2da0b28ca440,33,47),(0x9409fb0ca0debfc,33,48),(0x87d4fdf5edbf494,33,51),(0x907d5dc5d393daa,33,55),(0x19c710ebd784a3a,38,49),(0xe38840ecf6725c,38,51),(0xc01fd745a7646d7,43,46),(0xf8fd07d8c70136c,43,52),(0x6d3ed5e5d2a576e,46,48),(0xc262f35089216bd,47,48),(0xa575dec16982e2c,48,48),(0xe01440c6e03ee7c,48,49),(0x1124f2c1b8000cec,48,52),(0xdfbe0f932ce2da2,51,55),(0xa1e6d6e7d3fcebb,52,52),(0xce16f4ce733bcb,52,55),(0x9a848afb1225104,53,54),(0x2701e4acb75d8452,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3eb76348409accc,![0,2,1,0,2,-3,-3,0,1,2,-3,2,4]),(0x12d4b1d30e184,![11,10,24,-25,-12,2,-27,24,-40,-17,10,7,-3])]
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
theorem conclusion : AffineWireTree.Solves t6807 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6807

namespace W113Vega13.C00.N6809
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6809.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1fdd6b2e792fa2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x19b970c6f0899e,0x1011010200111,[.raw 2 0x1d77fd5 25 0x530052d052b021d0216041502140a0c0f1101350131012b06]⟩,⟨2,0x1e0920154dc8,0x1001210101100,[.raw 2 0x1f7775f 23 0x13302090405380535053405300a240221061d02151411]⟩,⟨2,0x1a12302a4b546a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x26dc121390156e,0x110201010011,[.raw 2 0x35fddf5 23 0x5380535053405300a240221061d021514110133020904]⟩,⟨2,0x10a5350e347d10,0x100101211000,[.raw 2 0x37ddd7f 25 0x1350131012b060530052d052b021d0216041502140a0c0f11]⟩,⟨2,0xa548885efc66,0x1100101211000,[.raw 2 0x17ddd7f 25 0x1350131012b020c08053705300a23041d0218021602150a0f]⟩,⟨2,0x114ee7ed80c952,0x210101100,[.raw 2 0x3ff775f 33 0x137027d384b2d032a1e216a1d1e1814160a150a1314120a0f1e0e01e60c02bb1b]⟩,⟨2,0x173de0128a980a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x58edd86f3cb34,0x1000120111100,[.raw 2 0x1fdf55f 21 0x5380a330530052d02210220021904180f11012c02]⟩,⟨2,0x85f44619e9f6,0x120101100,[.raw 2 0x3fdf75f 22 0x1370202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,0x288d86b79ab10,0x1120111100,[.raw 2 0x3f5f55f 23 0x537052c0220021d021a04180a0d013501310130020c08]⟩,⟨2,0x1b76ad7aa093a,0x1001120111100,[.raw 2 0x1f5f55f 26 0x12a01290128012701261421141a461801af1101350131013006]⟩,⟨2,0xd4dfaa2dd0e28,0x1011010201011,[.raw 2 0x1d77f75 10 0x1310222040135020204]⟩,⟨2,0x3f254e9c0a4ba,0x1001010200111,[.raw 2 0x1f77fd5 12 0x1320201350131012b020a08]⟩,⟨2,0x3f254e9c0a4ba,0x110121001110,[.raw 2 0x35ddf57 23 0x193864371930192e192c042701262821140d7d13012d02]⟩,⟨2,0x8602b55aa203c,0x210010000111,[.raw 2 0x3df7fd5 14 0x1300201350131012b020c02090a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6809.length) := [(0x21450eae1528e,2,39),(0x2399a538ab79de2,2,53),(0x14dd7f07630966a,10,55),(0xf1de5627cf802,12,24),(0x34a253c41d775e,12,33),(0x16b7b683beaf20,13,52),(0x41924bd4da699a,13,55),(0x129b5ab0f2a800,14,14),(0x152ec4615c472a,14,46),(0x369c658c3d10ac,14,48),(0x3144baa4094c80,14,49),(0x6e4711cec11dc2,14,56),(0x346ae480a663ec,15,52),(0x16ce7af45c6964,17,17),(0x12488cc02a281a,17,46),(0x1ec28530561332,17,54),(0xf564283fc8098,17,56),(0xd49567dd00e98,18,24),(0x1a0f2be713768,18,32),(0x17ce076cde4226,18,46),(0x23acf5ddb04d4,18,52),(0xb311efc3b3ec,18,54),(0x17352adf237a66,18,56),(0x1dcbd5b128774,20,55),(0x28a5629af99610,21,22),(0x19865c535d5a78,21,29),(0x1d2b03e3f3f546,21,55),(0x2a04dae68a64f8,22,22),(0x261b52c3ef0b4,22,25),(0x2be7cd3f583e94,22,29),(0x3c92af278e82e0,22,33),(0xb4594589e2e03c,22,36),(0x21830c32e91582,22,46),(0x72f7c815d45538,22,48),(0x29cd9bd58ed254,22,52),(0x3a62914a1090dc,22,56),(0x125c3668813c6,24,39),(0x276efb0a0018b,24,46),(0x5428baa5fffea1,24,48),(0x51b1caf55ffd16,24,49),(0x25006170e66db9,24,50),(0x56c71078b2deb3,24,51),(0x2796bca7aea52,26,45),(0x25d7410710aa,26,52),(0x75b8c1009db8a,27,49),(0x25496d00c3952c,29,29),(0x1f1fd785ff52e4,29,33),(0x6c499725f0470,29,49),(0x36d1a8c45f1584,29,52),(0x6a7632d7f43fe,29,53),(0x2b9b65e8298f14,31,48),(0x7e4a9d3814974,32,32),(0x69b17464f70046,32,55),(0x76aff9b586d76,33,33),(0x4173c03f6694d2,33,36),(0x465fff0746dbfe,33,48),(0x27cd6c8f7b0782,33,49),(0xdce51419fa08d,33,52),(0x81a1eaf5b077ce,33,53),(0x3d9b50edb6040b,33,56),(0x1ac1e8c11d9fd,38,49),(0xb5b72aae039da,38,55),(0x251c61a8e7f4,40,48),(0x53a1aecc321ed,40,54),(0x4b27ee3af2fb43,45,46),(0x159b948c304022,45,52),(0x52fc95c84286ac,46,49),(0x2ccd5fa402e3cb,47,49),(0x4dd6c1943052d,48,48),(0x57da01e1858bd9,48,49),(0x872edf2f0fbda,51,56),(0x1ed6503704e5cb,52,52),(0x1832342255e281,54,54),(0x1fbc8c0524099c,55,56)]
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
theorem conclusion : AffineWireTree.Solves t6809 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6809

namespace W113Vega13.C00.N6810
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6810
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6810.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x77270f99135a3917190,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5a4dbcb6c3e8561ab94,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x5487b5ccffecbc77d32,0x210101100,[.raw 2 0x3ff775f 31 0x1370201291e21521d0a180a1514140a1314120a0f0a0e140d02e80c01ff19]⟩,⟨2,0x12183f5771333b8304,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x2976e22613c7e0ad084,0x120101100,[.raw 2 0x3fdf75f 22 0x1370202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,0x5af6740bc80dbb9350,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x4b4e633ee983cd45e72,0x1001010100102,[.raw 2 0x1f777df 21 0x138020c04053505340a31052b0421041d02100f0f]⟩,⟨2,0x1d1252c21e0af95617e,0x1011010200111,[.raw 2 0x1d77fd5 25 0x530052d052b021d0216041502140a0c0f1101350131012b06]⟩,⟨2,0x337d056ba64c62cf64,0x1011010201011,[.raw 2 0x1d77f75 10 0x1310222040135020204]⟩,⟨2,0xab8369a4862175f1a4,0x111021010011,[.raw 2 0x357ddf5 21 0x5380a3705360220021e041d021a0a0d1411013302]⟩,⟨2,0x58339b558821c8c22a6,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩,⟨2,0x42a9a112cd7c39c620,0x110101011012,[.raw 2 0x35ddd77 21 0x53505340a31052b0421041d02100f0f0138020c04]⟩,⟨2,0x199cd105213bcac0d6a,0x1110101011012,[.raw 2 0x15ddd77 21 0x53505340a31052b0421041d02101e0c0f11013802]⟩,⟨2,0x376753bed7b3c0a3410,0x1010200101,[.raw 2 0x3f77fdd 25 0x1380205360a35053405310420021d021402101e0c14010f15]⟩,⟨2,0x42748071002c5be94,0x1001010200101,[.raw 2 0x1f77fdd 25 0x138020c0405360a35053405310420021d0214021014010f13]⟩,⟨2,0x20602b97f1aa9df85c0,0x1001010200111,[.raw 2 0x1f77fd5 12 0x1320201350131012b020a08]⟩,⟨2,0x674e433a741ef76d0c,0x100101211000,[.raw 2 0x37ddd7f 25 0x1350131012b060530052d052b021d0216041502140a0c0f11]⟩,⟨2,0xd4a0a17601023cca4a,0x1100101211000,[.raw 2 0x17ddd7f 25 0x1350131012b020c08053805300220021d0219021602140a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6810.length) := [(0x5ddd716ab384f5ffc90,1,17),(0x2524479ae8851fd652,1,39),(0x23db46f6edeba817ac,12,41),(0x42b3c9fc67528a2eeea,13,54),(0x54012cddbff843b3bcc,14,35),(0xb30d28879f40707c266,14,46),(0x339b9c20cd75b9437a0,15,49),(0x558ed5cf4c156ecf22,17,46),(0x1356bdb48b5ca879d58,18,24),(0x24e5985718c951f02ec,18,29),(0x26706fab4c770fbdc3e,18,46),(0x8672598fb03d48a56,18,52),(0x6bfe54d20b1fae69a54,18,54),(0x2030f81487b5ac55144,19,24),(0xfb4499e8762e43e394,20,22),(0x27fbf17bb6891895ec8,20,35),(0x72f98219b5dda1d2f4,20,39),(0x5856222c870989d84e8,20,50),(0x3c8760e709bdd5df964,21,22),(0xafe2e40ec1a4beadfc,21,35),(0x269c2f5fa2f25e144c,22,29),(0x14803897c707c4f2e2,22,39),(0x1a97f74316b43d91196,22,48),(0x992f91efa2b1ca16ee,22,53),(0x10f616b370d3c0103616,22,55),(0x1bf8278881e670b2444e,24,49),(0x19cc6020c0bf6af282ac,24,52),(0x1d88f4c622e4f726c6bc,24,53),(0x10d76cede38f5e1e264,25,29),(0x12d1c047017e31c0d68a,25,56),(0x2fb453a65425c1e7b9c,26,29),(0x7d2c4d04064f9c9af1e,26,43),(0x53711ceced2823be9ae,26,50),(0x160fcbbe599f23b6b5e,26,56),(0x7774aca88d86886c954,29,29),(0x11e0385ad63b74338f0,29,33),(0x18c38a86e87079127ae0,29,49),(0x97220e0bfa6f3f75b8a,29,52),(0xc823531f2f2acc7a09c,29,54),(0x12d1a419013f309a369a,29,55),(0x8862f73bf0c35fa6d74,29,56),(0x72afd1b5edf25d7c64,30,48),(0x8a7f49b54562321193a,31,48),(0x1b3239b78bc65131d1c,32,32),(0x16b9b7a378817c0a96a4,32,35),(0x2127a79336846b928c,32,39),(0x27190c576baa53255a,32,48),(0x122c9b0a5a9b33b64b8c,32,53),(0x98b6ebb0336ee468f20,32,55),(0x4923dac32c44a1876c,33,39),(0x876aff8f4d3ee130c,33,40),(0x78bf2f6435e07eef726,33,49),(0x76f22b8cb4b7f9a29e,33,53),(0x1273399525a1a28577e,33,56),(0x1307533695faa002759,38,48),(0xb29953193660e2b99b,38,49),(0x14b1846d586f748d24a,38,51),(0x2a97de69669db6d512d,38,55),(0x3067eb865048934f11f,39,46),(0x1f7b0069fb229786092,39,54),(0xae5ad4694015f467ca,40,54),(0x1aa782746c671b13bcbf,45,46),(0x1a1d6fdfd258e1cc9be,46,46),(0x232a1a2470df99d3b047,46,54),(0xbaf56eb18366b819870,47,48),(0x13e4d7606025bd4b4759,47,55),(0xbb33cac15ea94b4471d,48,48),(0x11a3812ba42b1e4f30cc,48,49),(0x252725fb07c472c49fe5,48,52),(0xc5ebde6b1356070ab01,49,49),(0x1ff559d7ea4dc91af93f,49,52),(0xd8572d11b17eb840798,52,52),(0x1a5bbd3e8a2036df74c7,52,54),(0x6ff8e01d1454e55db60,54,54)]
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
theorem conclusion : AffineWireTree.Solves t6810 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6810

namespace W113Vega13.C00.N6812
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6812
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6812.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x52bade0dbf30006,0x1001010101120,[.raw 2 0x1f7775f 25 0x1370205360a350534053105300421061d0a0c0a0a0a011415]⟩,⟨2,0x1dab32febf0c5d2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x31fa369b41b35e8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4d6048a29954308,0x110101010021,[.raw 2 0x35dddfd 25 0x5360a350534053105300421061d0a0c0a0a0a011415013702]⟩,⟨2,0x91cd3da9504e4e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x8c0a1c7095fbfc,0x1001010200111,[.raw 2 0x1f77fd5 12 0x1320201350131012b020a08]⟩,⟨2,0x188b9dc6961437a,0x1211010000111,[.raw 2 0x1d77fd5 14 0x130020c02090601350131012b06]⟩,⟨2,0x22ba473f5e8b38c,0x1000120111100,[.raw 2 0x1fdf55f 19 0x5360534052e02210220041802100f0f012c02]⟩,⟨2,0x130c124573e8b54,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x1ec754bea24a5d6,0x1001210101100,[.raw 2 0x1f7775f 27 0x13302090405360a350534053105300421061d0a0c0a0a0a011415]⟩,⟨2,0x43f9cd7de3cf178,0x1000120101100,[.raw 2 0x1fdf75f 21 0x13302052f052e0a2c052b0220021d021a040d0f11]⟩,⟨2,0x28dde88deb10354,0x1011010201011,[.raw 2 0x1d77f75 10 0x1310222040135020204]⟩,⟨2,0x8d9858e069da52,0x110101210001,[.raw 2 0x35dddfd 23 0xa361e3405310530012a0a230e20101d02122313013702]⟩,⟨2,0x160a407a9a3fed2,0x100101210001,[.raw 2 0x37dddfd 10 0x1350200040137020a04]⟩,⟨2,0x1c660f1e7dbfe14,0x110021000011,[.raw 2 0x35fdff5 26 0x1350131013006012a01290128012701261421141a461801af11]⟩,⟨2,0xb6cc70c8e141bc,0x1200101110000,[.raw 2 0x1fdd5ff 14 0x135020c0401310130012b020908]⟩,⟨2,0x196cea15d1dcf36,0x100101211000,[.raw 2 0x37ddd7f 21 0x1350131012b06053605320220021d0416020d0a0d]⟩,⟨2,0x2393d20e008b8,0x110101210000,[.raw 2 0x35dddff 12 0x135020a0401320131012b06]⟩,⟨2,0xf3e01b70d1529c,0x110101211000,[.raw 2 0x35ddd7f 12 0x1350131012b020a08013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6812.length) := [(0x3c3e604922a79a4,2,25),(0x191a5ad67508a36,2,39),(0xdcf154a64e4b52,2,41),(0xc33d88f2517bac,3,13),(0x41b94dd2f0075b0,3,38),(0x591b2f3115b95fc,12,18),(0x33235218302c100,12,33),(0x2757b17d3fee84,13,17),(0x5f0ff7e85a453a4,13,43),(0x36af3450eeaf858,14,14),(0x6f05add14fab4c,14,18),(0xc91b324db48c48,14,19),(0x95facea8c4eb2e0,14,46),(0x36ead6c06aa5f3c,14,48),(0x7c9bd1e280def38,14,52),(0x3199582615ef6b0,14,53),(0x3478636e6cf057c,15,33),(0x9bf6314fb783ac,15,52),(0x3cb8d74e4af950,16,22),(0xbe31a24272dcac,16,24),(0x1740f92adb73548,17,17),(0x2f0067b78b997d0,17,43),(0x40b52c41e268d80,17,52),(0x728dc45ab09a8f6,17,53),(0x98526f4ff63840a,17,55),(0x17a474267d13c54,18,32),(0x46d3ce73dd5d068,18,45),(0x2f0067b78b997d0,18,46),(0x4fb65a62470d1c,20,22),(0x2c19346efb91d94,20,24),(0x97ce1a43bb6f48,20,49),(0xbe2a8a70c32f7c,21,29),(0x12ccf6496b0a320,22,22),(0x9906fd1f30a28f4,22,47),(0x648b55dd890f54e,22,51),(0x4f8ea17937669d8,22,52),(0x2d7fd9ae014c8ac,22,54),(0x11d505975a1d04d8,22,55),(0xcb12f53f18f8c8,23,29),(0x34acf5e91642108,24,29),(0x61b736821df4ae,24,41),(0x143adfb6263b866,24,49),(0xc9e02317f368a,24,52),(0x10fbf759e3682658,24,53),(0x161a2d6aa8c3996e,24,54),(0x1edc666082261e8,25,29),(0x1aa7e809e69beac,26,49),(0x1237cf411c346900,26,52),(0x41f779bc5626344,28,32),(0x397f2530b11d5ac,29,29),(0x29b2b7fec9106,29,38),(0x88b266d5cf6ab34,29,45),(0x601d492cf1b47e6,29,47),(0x33a4860dbf5fb84,31,32),(0x1902591fc5d354,32,33),(0xd602f3277156e72,32,53),(0x12267700b06676a4,32,54),(0x62b862ff1c04de8,33,33),(0x62336cb8ead30d6,33,52),(0x758371d2b545eb4,33,54),(0x91136b9a9035a7,38,48),(0x17460d167333399,38,49),(0xfcc6fb897d48a4,38,52),(0x8c3a20f2aaf3fe,39,48),(0x16494b48979b61,40,45),(0xb8a725bccb9e14,40,48),(0x22151ba38d8151,40,52),(0x7375d0ad43cf8a,41,49),(0x9e451f09f7ae66,45,52),(0x6f15d48897f1576,52,52)]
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
theorem conclusion : AffineWireTree.Solves t6812 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6812

namespace W113Vega13.C00.N6813
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6813
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6813.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x10aae74f7a62,0x110101010002,[.raw 2 0x35dddff 10 0x1370201320131012b06]⟩,⟨2,0x16f5c5a1d8e,0x110101011002,[.raw 2 0x35ddd7f 10 0x1370131012b06013202]⟩,⟨2,0x6ba5627878,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x12bebd3c4dd2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1ab4dfc5518,0x1011011200011,[.raw 2 0x1d75ff5 21 0x53619351e3101290a23021d0a160a153711012b02]⟩,⟨2,0x7f0db1eb9dc,0x1001010101112,[.raw 2 0x1f77757 10 0x1320131012b06013702]⟩,⟨2,0x1b57da42ad2,0x1011010200111,[.raw 2 0x1d77fd5 21 0x53605320220021d0416020d0a0d01350131012b06]⟩,⟨2,0xf5700228ac,0x210010001111,[.raw 2 0x3df7f55 14 0x1310130012b060135020c020906]⟩,⟨2,0x22ca43b7566,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x6eb23c1e32,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1360204040131012c012b06]⟩,⟨2,0x11701ee7114,0x1000120111100,[.raw 2 0x1fdf55f 19 0x5360534052e02210220041802100f0f012c02]⟩,⟨2,0x3f6cdfe6df2,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x1b42839a696,0x1001210101100,[.raw 2 0x1f7775f 10 0x1330209040137020104]⟩,⟨2,0xda4d91baa8e,0x1000120101100,[.raw 2 0x1fdf75f 21 0x13302052f052e0a2c052b0220021d021a040d0f11]⟩,⟨2,0x8ff671c02fa,0x1001010200111,[.raw 2 0x1f77fd5 12 0x1320201350131012b020a08]⟩,⟨2,0x44d90077bf8,0x1011010201011,[.raw 2 0x1d77f75 10 0x1310222040135020204]⟩,⟨2,0x3fa07cc835c,0x111021000011,[.raw 2 0x357dff5 19 0x12c0205360534052e02210220041802100f0f]⟩,⟨2,0x3eb86ce5e4,0x110201010011,[.raw 2 0x35fddf5 10 0x1370201040133020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6813.length) := [(0x1e2c481ae478,1,14),(0x1ef775525b8,1,17),(0x18950e53d688,1,33),(0x114b870b7e10,2,39),(0x4b43727a2f50,3,13),(0x95b658c7f98,3,15),(0x10c3f6a920c0,3,38),(0x8d3c29140062,10,51),(0x1758c29d7b14,12,14),(0x1f54ca682cb4,12,17),(0x1953a6aa650,13,14),(0x744ebf806e2,13,43),(0xb3f48522078,13,46),(0x6f638ea03dc,13,48),(0x4ab2acef214,13,52),(0x4d05cb10b80,14,35),(0x1714cbf77dde,14,46),(0x1307b61a0664,14,48),(0x7f1243a9e64,14,52),(0x59791ad7f22,14,53),(0x7474ca01c44,15,43),(0x2944c66b934,16,48),(0x225af09a84b4,17,35),(0x577befdf7ba,17,43),(0x4694c59077c,18,43),(0x8cfd2097202,18,46),(0x124c43cc8a8,19,24),(0x182efd888b8,20,24),(0x2b61b94fac,22,22),(0x554ca56fad0,22,26),(0xfc70d5fed10,22,32),(0x13c1c4b3fb8e,22,47),(0x85885eda978,22,49),(0x2424b5e4c052,22,51),(0x11ce251ae138,24,29),(0x1a4e7424d20,24,39),(0x20cf60c5ef4a,24,51),(0x25fecbb9f4ac,24,52),(0x5f38f1fcba14,24,53),(0x1ac501933d12,24,54),(0x18313192c00,25,48),(0x14c7f0746d74,26,26),(0x1936a7fc2e74,26,35),(0xc570607f56c,26,49),(0x14cd5f54c40,28,49),(0xd686ea29ec8,29,29),(0x636d159280c,29,32),(0x506f09678a4,29,46),(0x1003a65081b0,29,47),(0x6ca337ab166,29,49),(0x1e203ab798a,29,51),(0x28a97441bf4,29,53),(0xf1d5c9a2b2,29,54),(0x10e5da1c05ea,32,44),(0x70baff85d38,32,49),(0x6f6d59702c0,32,50),(0x230e86c91d66,32,51),(0x457b97629906,32,53),(0x4793189a180,33,33),(0x35632f850044,33,51),(0x56765cd0204,33,52),(0xb05022e420,35,39),(0x188c4d95719,38,48),(0x24bc4bd5915,38,49),(0xe19500f1cd,39,46),(0x93139b1d0d,39,48),(0x36df78ea70,40,49),(0x669e355999,41,49),(0x126453fc3621,48,52)]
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
theorem conclusion : AffineWireTree.Solves t6813 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6813

namespace W113Vega13.C00.N6818
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6818
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6818.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x19e802b9a0e8afebc,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380132012c06]⟩,⟨2,0xdf1925da6daa15a0,0x110121001110,[.raw 2 0x35ddf57 31 0xf38143714350a330f30232e052c142b0227121f041e081d0418501b012d02]⟩,⟨2,0x1326d974dd7f04ec8,0x110101021100,[.raw 2 0x35ddf5f 8 0x13702012d020104]⟩,⟨2,0x7c0f8f573db5cde4,0x1001010200111,[.raw 2 0x1f77fd5 27 0x132020a3805350533052f052c052b0a230220041d021902120f17]⟩,⟨2,0xd98d1e1e0e271740,0x1001010100211,[.raw 2 0x1f777f5 6 0x13202013702]⟩,⟨2,0x169693652305f7edc,0x110020000111,[.raw 2 0x35fffd5 25 0x130020f380a350a3405330a2c052b06190618061702121915]⟩,⟨2,0xa922b43f6aae7b60,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201380132012b06]⟩,⟨2,0x3b4a5019cd9eec38,0x110101011200,[.raw 2 0x35ddd7f 6 0x13702013202]⟩,⟨2,0xe020fbb851ca158,0x1011211000011,[.raw 2 0x1d75ff5 29 0xf382d33193105300a2f192e052d012a181d0216041502143719012b02]⟩,⟨2,0x845239bcddd706a0,0x1001020111001,[.raw 2 0x1f7f57d 39 0x131012d012b06553855371e35018c3401e13301a530192e3c2c1e2b0126141e2c1d441901dc1b]⟩,⟨2,0x41d9c8e4e4a78c9c,0x20010101110,[.raw 2 0x3ff7757 12 0x1350201380134012d020008]⟩,⟨2,0xcef327f4adf519cc,0x10010201110,[.raw 2 0x3df7f57 19 0x135020533052d0220021d02130212020e0a0f]⟩,⟨2,0x3f59993a6403aa38,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13302012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x5329b723bcd83ab8,0x1001210101100,[.raw 2 0x1f7775f 21 0x1330209040538053014240a230221061d0219140f]⟩,⟨2,0x2ff82e9f6dfb20e8,0x110121000110,[.raw 2 0x35ddfd7 39 0x553855371e35018c3401e13301a530192e3c2c1e2b0126141e2c1d441901dc1b0131012d012b06]⟩,⟨2,0x7022016d2d382978,0x110201010011,[.raw 2 0x35fddf5 21 0x538053014240a230221061d0219140f0133020904]⟩,⟨2,0x1e0f86aecab40c40,0x111021000011,[.raw 2 0x357dff5 29 0x12c020538053605350f330530052d052b0a24042106190818020f2319]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6818.length) := [(0x177177854eea62840,2,39),(0xd468ede48b72feb74,3,22),(0x1cf8b7ccc69dc2f8,3,42),(0x3d557d52970347174,13,49),(0xf936e82f49e55a70,14,18),(0x127938970e8b6b420,14,29),(0x35639614c76d71034,14,48),(0x4d3594083f20682d0,14,56),(0x331b2c26229a4bd54,15,43),(0x4dbcfc68d91a7cd4,16,52),(0x1d9bcc698f627050,17,29),(0x7e345419346b0180,17,43),(0x7417ffc72341bd94,17,51),(0x6c824611bdce6338,17,56),(0x2a1382598ef456db4,18,45),(0x16df7108d18f0a1b0,18,48),(0x69cea446c1021018,18,55),(0x2aad1f38d3a6d3960,19,43),(0x185a8248065727764,19,46),(0x14eda83e09f1913c8,19,52),(0x17705ea3b5330407a,20,49),(0x2f228d266d0e49ae0,21,51),(0xf3bb03f5a86f0288,21,53),(0xb71eb5126aebda4,21,56),(0x2387797e7896c70,22,24),(0x2771688cf528c625e,22,43),(0x1624f9c5a6ab63960,22,46),(0x2a9c728355ecb517c,22,48),(0xfed2cf8c91a10828,22,51),(0xe3fb3e5d89c7bf00,22,52),(0x9ffd35712b9a9790,22,56),(0x10f3a50e9108e27e8,23,29),(0x345672b41acc297c8,24,45),(0x371e56c7e73aaf6be,24,49),(0x31b67019756b6470,25,25),(0x21fd33ffef0e48f44,25,53),(0x1c53f20469b90f450,26,29),(0x3b0f6d1dd168ff708,26,48),(0x9421d564932ddf60,26,51),(0x1a46850a3861a1d0,27,29),(0x1927ba82da4ef34c,28,45),(0xa52470d55c1a91b0,28,51),(0x13ad3eed29b7a8f40,29,31),(0x37bd30f2e71df5138,29,32),(0x3fedea5e1bda962dc,29,44),(0xf4e3c52cf1c436ac,29,46),(0x20d5dc48381c60134,29,55),(0x495efb532d02c320,32,32),(0x54392000e8b703c70,32,35),(0x25fc811997873411c,32,51),(0x324a75404c28c46c,32,53),(0x2d1c027442897fa54,32,56),(0x54a8721dfb2297a4,33,43),(0x3931db134db18d8a8,33,48),(0x5ff079e6ece6983f8,33,51),(0x61f37a4cae832d624,33,56),(0x574d301b3b2bd126,38,51),(0x5de0a63d09e7ff92,38,53),(0x83f95bcef0b0606,39,46),(0x6a3c1f0f9e4160e0,39,48),(0x3eae1e63df9e8c98,39,51),(0x19dd1786ad1c4384,39,52),(0x689a54105926fb96,39,55),(0x152e409c26247fc4,40,49),(0x5a9fef4269ab1004,40,51),(0x3186e16a32a03bba,40,55),(0x505b4464770ca139,41,49),(0xe1bb44336b34554,41,51),(0x2f3feb2e1a780128,42,49),(0x5c3451209fb8c7e4,42,52),(0x1a5c42a0538e93a0e,43,54),(0x287d5ed7f99019067,45,49),(0x25325c2de42abfdac,47,47),(0x872b0046ed6aea4b0,48,48),(0x640235b417c0a3c82,53,55)]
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
theorem conclusion : AffineWireTree.Solves t6818 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6818

namespace W113Vega13.C00.N6819
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6819
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6819.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1e706,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2e594,0x10010201110,[.raw 2 0x3df7f57 19 0x135020533052d0220021d02130212020e0a0f]⟩,⟨2,0x26f3d,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,43318,0x1000120101100,[.raw 2 0x1fdf75f 32 0x13302283719351930552c192b01280820041f181d0e1a14190e181c0d01911b]⟩,⟨2,73276,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,76818,0x110121001110,[.raw 2 0x35ddf57 31 0xf370a350a33053105300f2e052c0f2b01270a24061f041d020d231b012d02]⟩,⟨2,3030,0x110101021110,[.raw 2 0x35ddf57 8 0x137020104012d02]⟩,⟨2,31591,0x110101021100,[.raw 2 0x35ddf5f 8 0x13702012d020104]⟩,⟨2,35147,0x1011011200011,[.raw 2 0x1d75ff5 29 0x5351e3319310530052d0a250a243c23121d04190815140c3219012b02]⟩,⟨2,30665,0x1011211000011,[.raw 2 0x1d75ff5 15 0xf330531061d0215020d0a0b012b02]⟩,⟨2,61976,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,89609,0x110101011200,[.raw 2 0x35ddd7f 6 0x13702013202]⟩,⟨2,26634,0x1000120111100,[.raw 2 0x1fdf55f 27 0x53605350a33052e052d052b0a24022102190418020f1917012c02]⟩,⟨2,53865,0x1001010100211,[.raw 2 0x1f777f5 6 0x13202013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6819.length) := [(1353,0,0),(1151,0,1),(976,0,2),(1637,0,3),(1123,0,4),(2208,0,5),(1855,0,6),(1573,0,7),(2661,0,8),(1817,0,9),(1818,0,10),(604,0,11),(248,0,12),(1272,1,1),(1999,1,2),(1690,1,3),(1742,1,4),(1621,1,5),(1128,1,6),(1598,1,7),(1114,1,8),(2366,1,9),(915,1,10),(2333,1,11),(2467,1,12),(939,2,2),(1708,2,3),(1729,2,4),(974,2,5),(1739,2,6),(1761,2,7),(1975,2,8),(1523,2,9),(1806,2,10),(2004,2,11),(1966,2,12),(808,3,3),(1646,3,4),(1646,3,5),(1642,3,6),(1669,3,7),(1688,3,8),(1668,3,9),(1661,3,10),(1689,3,11),(1654,3,12),(0xef8d9,3,29),(54990,3,40),(19121,3,42),(0x3909a9,3,45),(0x86944,3,48),(0x168a91,3,54),(1187,4,4),(1607,4,5),(1436,4,6),(1876,4,7),(664,4,8),(1404,4,9),(1543,4,10),(2081,4,11),(2661,4,12),(1133,5,5),(1421,5,6),(1665,5,7),(2019,5,8),(2073,5,9),(1354,5,10),(996,5,11),(930,5,12),(1091,6,6),(1686,6,7),(2040,6,8),(1176,6,9),(2263,6,10),(1511,6,11),(1291,6,12),(798,7,7),(1334,7,8),(1440,7,9),(1733,7,10),(1843,7,11),(1969,7,12),(1199,8,8),(1880,8,9),(1903,8,10),(1333,8,11),(635,8,12),(1199,9,9),(1033,9,10),(1525,9,11),(1467,9,12),(1178,10,10),(1584,10,11),(1426,10,12),(0x12b130,10,43),(1150,11,11),(2604,11,12),(1563,12,12),(0x7af82,13,49),(0x2144a,14,48),(0x284c2,15,43),(11299,15,49),(0x4ab93,15,51),(35243,16,48),(0x2bc1f,16,49),(0x51ff5,17,51),(19144,18,52),(0x12e083,18,55),(0x34f86,18,56),(4743,19,49),(528,19,52),(97655,20,48),(0x4b619,22,43),(0x1b9cc,22,48),(0xab297,22,49),(0xbefc9,22,51),(31451,22,53),(0x4dd15,23,43),(0x446be,24,35),(0x328c6,24,48),(0x3f2d2,24,49),(0x26a3e,24,51),(62250,25,52),(0x2699a,26,48),(1432,26,49),(14733,26,51),(0x58389,27,49),(0x24360,27,51),(47338,28,51),(2764,29,46),(0x2ac1b,29,52),(0xb5494,29,53),(0x12fbc9,29,55),(0x8a81f,29,56),(0x2f7ff,30,51),(69126,31,48),(42574,31,52),(86233,32,51),(0x2c903,32,53),(96877,32,55),(24317,33,43),(35880,33,53),(0x1bf2f8,34,56),(0x9f909,36,52),(0x58cf4,36,55),(87186,39,55),(35647,39,56),(12660,40,43),(416,40,46),(15887,40,56),(0x2ac1d,43,48),(0x87623,43,51),(0x528be,43,54),(0xb267b,46,47),(0x6d5ce,48,48),(0x5daf4,48,53),(0x10cddd,48,55),(0x2b7cd,51,53),(0x2d719,52,53),(0x54a07,52,56),(0x177403,53,53),(0x14bdba,53,54),(0x14427d,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(121,![40,-7,7,0,-25,25,11,-32,13,-12,12,-15,-8]),(795,![4,30,23,0,-26,9,-17,-12,-3,40,-28,18,5]),(676,![37,-18,-8,0,-25,19,9,-10,28,5,6,-25,-40]),(345,![21,6,40,0,-35,17,-8,-15,-22,36,-20,28,8]),(861,![8,12,-39,0,26,40,-30,4,-22,22,-34,-21,0])]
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
theorem conclusion : AffineWireTree.Solves t6819 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6819

namespace W113Vega13.C00.N6821
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6821
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6821.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x1504e51c27630dcabd7a,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b02373837371931502c01290a120a102a0e0a0d01d213]⟩,⟨2,0x1db5dc7d1a09906a9c8,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b0219387d3719356431012a0329012828200a1d0a19321501fa17]⟩,⟨2,0xdc946a44107e9f3818a,0x1011010200011,[.raw 2 0x1d77ff5 31 0x283832371e3505340530052f232d012a02200e1d0e1602154b19012b020604]⟩,⟨2,0x4716f5b3bae40acd9a,0x1011011200011,[.raw 2 0x1d75ff5 28 0x19387d3719356431012a0329012828200a1d0a19321501fa17012b02]⟩,⟨2,0x703bf2e94f591a8ba44,0x1211011000011,[.raw 2 0x1d75ff5 24 0x373837371931502c01290a120a102a0e0a0d01d213012b02]⟩,⟨2,0xd6426d1db34c5bad6d6,0x210010001111,[.raw 2 0x3df7f55 20 0x1310130012b06013801370134012d012b02060c]⟩,⟨2,0xaa2a84ad712feb21fa8,0x110121001110,[.raw 2 0x35ddf57 30 0x55383c353c340a331930552e232c3c2b0227361f141e141801dc19012d02]⟩,⟨2,0x478b74501724657f1d4,0x1001010200111,[.raw 2 0x1f77fd5 21 0x132020a380a370535052c052b0620021d02170f11]⟩,⟨2,0x447f4d81d0f21807d06,0x110101011120,[.raw 2 0x35ddd5f 26 0x3738373537341e2e372b01272a210a190a180a0d018715013702]⟩,⟨2,0x345ce120531396d9ed0,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0x19d821389e6fbdd1e51e,0x1001010100021,[.raw 2 0x1f777fd 26 0x137023738373537341e2e372b01272a210a190a180a0d018715]⟩,⟨2,0xaa4d88d7d568968908e,0x210010000111,[.raw 2 0x3df7fd5 21 0x130020a380a370535052c052b021d021706110f11]⟩,⟨2,0x7b0399db6f13521cc80,0x1000120111100,[.raw 2 0x1fdf55f 29 0x538053605350f330530052d052b0a24042106190818020f2319012c02]⟩,⟨2,0x1f1ff68b63c93825214,0x111021000011,[.raw 2 0x357dff5 29 0x12c020538053605350f330530052d052b0a24042106190818020f2319]⟩,⟨2,0x28b83a6d258931281e8,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩,⟨2,0x56d065169502627cf4,0x1001010201011,[.raw 2 0x1f77f75 27 0x1370131012b0605380a3405300a2d052b0a240620021902150f13]⟩,⟨2,0x13c518a873b4c3846e8,0x1001010211001,[.raw 2 0x1f77d7d 25 0x131012d012b0605380f370a34053305300221062002190a11]⟩,⟨2,0x4fd604a5b0090762656,0x1001210100100,[.raw 2 0x1f777df 31 0x1340133012d06193814370a350a31052d142b0a21061f081d021c04192817]⟩,⟨2,0x34a10a4ccfe28585568,0x1001210101100,[.raw 2 0x1f7775f 23 0x1330209040538053705300a2402210220041d02190f11]⟩,⟨2,0x28bfde6ea89f4a9f85e,0x1000120101100,[.raw 2 0x1fdf75f 32 0x1330219351930282e552c192b01281820041f181d0e1a04190e181c0d01911b]⟩,⟨2,0xe11e8c0c542eeaa05a,0x1000210111000,[.raw 2 0x1ff757f 16 0x1380137012f012e012b0a0134020004]⟩,⟨2,0x48b7a708b63a693483e,0x1100101211001,[.raw 2 0x17ddd7d 25 0x53805370533053002210220021904120a1101350134012d06]⟩,⟨2,0x95574a5810157d40efe,0x1001120111000,[.raw 2 0x1f5f57f 23 0xa380a370535052c052b021d061802170f110130020604]⟩,⟨2,0x12c60a67df29f3d823a4,0x110201010011,[.raw 2 0x35fddf5 23 0x538053705300a2402210220041d02190f110133020904]⟩,⟨2,0x92f60e48a95a572b59a,0x112101000110,[.raw 2 0x35ddfd7 10 0x134020131012d012b06]⟩,⟨2,0x10acb9e79a341517f38,0x111201000111,[.raw 2 0x357dfd5 16 0x13402000401380137012f012e012b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6821.length) := [(0x15b05cdac2fbc5eb4cd6,2,39),(0x18c1b2cea8b2de938fb0,3,14),(0x98f10418fdc698c7d3e,3,38),(0x335e04db646ce6fe2bf2,13,49),(0x5325b48435f9de5ab88,14,29),(0x403c901cb9debfaed64e,14,48),(0x15df14eee7f2710c7274,14,49),(0x5d2706a61ee57e641e6,14,52),(0xaac47b39ac9715754ea,16,48),(0x44d8c7bb8d3b432ab2c,17,17),(0x1be09f911e59d964fc84,17,43),(0x9970cdc7605909540a8,17,52),(0x1000df236899f17b594c,17,56),(0x2042cd3116da0e1cc4,18,24),(0xea9359acdf5332d6792,18,46),(0x8486219ddd1315e504,18,52),(0xf93dfb95ce4c25aef3e,18,56),(0x1c465b07112822866954,20,48),(0xbbd440fd6ce72301160,21,29),(0x10672283ad91c85281de,21,51),(0xc162449e6711c618bc8,21,53),(0x3d1d9b2329fb43836c3e,21,55),(0x3159a9c53f08405c3b0,21,56),(0xe6f3246b64819fd7bc,22,26),(0x5ce53431b2e7183eb52,22,43),(0x1e1faf712b13b41fddc0,22,46),(0x3934d46957442ed418c,22,53),(0x413af464d04617d0160c,22,55),(0x290f95f1d84cc2d6a324,22,56),(0xc5893a5a9cf4745679c,23,29),(0x467306b21769093f1fa,23,45),(0x71be1e6b60f07496ef0,24,24),(0x7d87620af5d5e7c3ce0,24,26),(0x34768c36bb28de58eb4,24,45),(0x137c4f6473707e59ab8c,24,49),(0x2f7d48b199edda211d4a,26,48),(0x83684d98286fe4f30cc,26,51),(0x1cd64f7d13178fecb96c,26,55),(0x1dcae2042d1589d2a22c,26,56),(0x3d7d4550beee0783f24,27,29),(0x53cab0e3bd76ac4cb94,28,32),(0x1b4e40177a08423097c,29,31),(0x40c1a497a8fe7523b04,29,32),(0x1ff757eda59835579f9c,29,33),(0x114821d0ca2ff8a632,29,42),(0x30ac9fc63b20756958a2,31,48),(0x2520f3d5f304a82d5082,31,49),(0x18acb1035fb91a580384,31,56),(0x18a8804608387f62ee6,32,39),(0x129987cd8cf725ecb5ee,32,55),(0x34873ffaf293e5da87cc,33,48),(0x3b5b4e7877089071873a,33,51),(0x3d734edc27c6d5a55cf4,33,56),(0x260de49830912e0c62,35,39),(0x10ddf2eec694a22daba,38,49),(0x792fba8ec581e808ebd,38,51),(0x8ff1af9ac61b81a377,38,56),(0xe0e04868f73997f79a,39,45),(0x4b1aa55b87ee69c0e1c,39,52),(0xd751299b739fd4c44f,39,54),(0x3ae12ca5e91c4d4ec,40,47),(0x1505b7d869459c4836e,40,53),(0x5afac5d9d91a1a20b0,42,43),(0x2e142851b5748612f0a,42,52),(0x310da30dd82191ad7e2,42,56),(0x869818137d6311bad46b,47,47)]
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
theorem conclusion : AffineWireTree.Solves t6821 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6821

namespace W113Vega13.C00.N6823
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6823
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6823.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1cbdadbfe3ac,0x1011011200011,[.raw 2 0x1d75ff5 25 0x19370f3105250a240820021d02190615020d0a0a2315012b02]⟩,⟨2,0x781cc93d48f6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x472301995868,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x932875546524,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x29992b8cfb36,0x1000120101100,[.raw 2 0x1fdf75f 32 0x13302193519301e2e5f2c192b012808211420141d0a1a081912181c0d01911b]⟩,⟨2,0x24817241203c,0x10010201110,[.raw 2 0x3df7f57 19 0x135020533052d0220021d02130212020e0a0f]⟩,⟨2,0xb9c3b49b348,0x1000120111100,[.raw 2 0x1fdf55f 27 0x53605350a33052e052d052b0a24022102190418020f1917012c02]⟩,⟨2,0x15a689693156,0x110121001110,[.raw 2 0x35ddf57 23 0x1360135013401330131012e022c022b02240213012d02]⟩,⟨2,0x246f027c5db6,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩,⟨2,0x726ca9826a3a,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6823.length) := [(0x1f9d10ce9e034,3,22),(0x743458e29cc,9,33),(0x59cde04b79376,9,46),(0xa6989ee448180,12,48),(0x645cd6f1ed6,13,48),(0x860b47b69314,13,49),(0x7159b806649e,14,43),(0x138ae184fff24,14,49),(0xae5c6905284,15,43),(0x120d5e402ab8,16,43),(0x18c00f08ccac,17,52),(0x862aaf3b24cc,17,54),(0x8fe48d4a01d,17,57),(0x1c57046bb832,18,52),(0x111c751f5bf6,18,54),(0x4f3fb99c15f6,18,57),(0x3cabaeec1323,19,57),(0xceaeaa394c52,20,49),(0x14208d2dbac54,20,51),(0x627e1b6d7166,21,53),(0x3b8acc844b98,22,43),(0x13fd9fd211c82,22,46),(0x19684a424214,22,48),(0x9846027b1a02,22,51),(0x1c53ceae5d92,23,57),(0xadab1e3855c8,24,35),(0x126bd1727bd6,24,46),(0x10b16cce38dcc,24,48),(0x4c4e6c291948,24,49),(0x1d1892c2e850,24,51),(0xcab85300a38,25,52),(0x2e6fbe8587dc,25,53),(0x4744bba3a47a,25,57),(0xe020ac8790f8,26,43),(0x192b291d53c2,26,48),(0xcca87074d16a,26,49),(0x1507a3e8c39c6,26,55),(0x896355881f1b,27,57),(0x7873dceac289,28,57),(0x49bc2c978914,29,29),(0x100744e4445c0,29,32),(0x83f36e44f304,29,33),(0xec1542fc33fe,29,49),(0x749eb1f7abec,29,55),(0xacea51704c5a,29,56),(0xcd7fd14361,30,57),(0xedc6e350ebc,32,32),(0x1cea18aad11ea,32,53),(0x1149be5260eb2,32,57),(0x3352584ad0c0,33,49),(0xadb6f1fc06e2,33,52),(0x668a24486f06,33,55),(0x504974774675,33,57),(0x18cbea41142e8,35,52),(0x386ae6d17a5e8,35,54),(0x651fec98a87,38,46),(0x87097ea70d,38,53),(0x53e05588ade,40,51),(0xf9c7d01ecb7,40,53),(0xb39fcbac146,41,53),(0x7f2cbaa3382,41,57),(0x36065c0b95d,42,43),(0xcb46bcce037,42,57),(0x115b7e79a3f0c,43,54),(0x161f2936909cc,44,54),(0x52d0748d994b,45,46),(0x1040bf15ef65d,45,51),(0x2b6acbc07784,45,53),(0x803071ccc7da,46,49),(0x2c3174320dcd8,46,54),(0x3611924cf6407,46,55),(0x76586664b830,47,53),(0x290686bd8922e,48,48),(0x244dd78a1d08c,48,49),(0x215c4dd6bbe49,48,53),(0x1418e4cd7a4e8,48,55),(0x5327bad1db54,49,49),(0x425dbf1020872,51,54),(0x188cde2b21616,52,52),(0x25ecef83fc1f9,52,55),(0x12d0c371a974b,52,56),(0x1f03af9b4034f,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6823 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6823

namespace W113Vega13.C00.N6824
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6824
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6824.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x464829741880df2,0x1011011200011,[.raw 2 0x1d75ff5 21 0xf3914370a350f3101280220101504133711012b02]⟩,⟨2,0x12e1de0ac0ac4722,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x33e3ecb0ea24f6a0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x49008a4c2d05a1a,0x1001210101100,[.raw 2 0x1f7775f 10 0x1330209040139020004]⟩,⟨2,0x305b54b343afe26,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x749e2a4aafd17c8,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x21b5871c46d3252a,0x110020000111,[.raw 2 0x35fffd5 21 0x130020a3905330531052c0a230418041702110f11]⟩,⟨2,0xcb14d4591ff2056,0x1011010200011,[.raw 2 0x1d77ff5 10 0x137020a04012b020604]⟩,⟨2,0x6391e8def6a568a,0x110101011120,[.raw 2 0x35ddd5f 30 0x37391e3637351e341e311e2e3c2b01272a210a180a110a0d01a519013702]⟩,⟨2,0x16891ce57365177a,0x111021000011,[.raw 2 0x357dff5 27 0x12c020539053605351933052e0a2d052b062104190618040f2817]⟩,⟨2,0x9ed4716ff58d3c0,0x110101020110,[.raw 2 0x35ddfd7 14 0x13901380136060131012d012b06]⟩,⟨2,0x1554e71caf9d203e,0x10010201110,[.raw 2 0x3df7f57 19 0x135020533052d0220021d02130212020e0a0f]⟩,⟨2,0x84c0609360d974c,0x110121001110,[.raw 2 0x35ddf57 41 0x3db39193601fa3501c83401af3303a93101e13003db2e05a32b16271226039a1f14180bc31b012d02]⟩,⟨2,0x6374948f087d036,0x1000120111100,[.raw 2 0x1fdf55f 27 0x539053605351933052e0a2d052b062104190618040f2817012c02]⟩,⟨2,0xf9096de83ef51e4,0x1001010100121,[.raw 2 0x1f777dd 10 0x1320201390131012b06]⟩,⟨2,0x626d34a8f8aaefc,0x1001010101121,[.raw 2 0x1f7775d 25 0x5380a3705330a310530052b0221021a021604111415013902]⟩,⟨2,0x188c81b843e8422c,0x1001010121101,[.raw 2 0x1f7775d 14 0x13801360131012d012b0a013902]⟩,⟨2,0x209b1e66efeb8f02,0x110201010011,[.raw 2 0x35fddf5 10 0x1390200040133020904]⟩,⟨2,0xb7cd82c6251c57a,0x1001010101021,[.raw 2 0x1f7777d 14 0x1370131012b0601390138013606]⟩,⟨2,0x493e0e7adae388e,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6824.length) := [(0x123df6bdf69c6a58,2,39),(0x15dfd244de20df970,2,55),(0xa686e423854d16,6,52),(0x2ec8bfc32dbd6468,13,49),(0x6496ffb4831f7f6,13,51),(0x77edc2407d781ff0,14,43),(0xbc7b4aed9a66a75a,14,49),(0x624f9afa1c4b15a0,14,52),(0x609d34ffbe29e96,14,55),(0x257db9bd654985f2,15,49),(0x360d4777144a20f2,18,43),(0x33bbae2bb5cf6aa6,18,45),(0x57bbdd435265d62e,18,48),(0x616d45a3a904b53a,18,54),(0x3dbd7eb4d07a0a4,20,51),(0xc3401fd98a8cf78,21,49),(0x1a58209565dfcc02,21,52),(0xa0936d0429c5f200,22,35),(0x42bb48b2bccbb794,22,43),(0x225870c7a844f24,22,44),(0x519df6bd5b56a6fe,22,46),(0x3f083cb3c6588a1a,22,48),(0x4ea10d50fb7622fa,22,49),(0x10110cf4fe1a68df4,22,51),(0x3853fb15dbc37e04,22,53),(0xa9b0509673a51e32,22,57),(0x220a83f002b07596,23,45),(0x44b6f10fd21bbaa6,24,45),(0xd8bc6ad054790d4,24,48),(0x2d35d0ccd43ad7b4,24,49),(0x5cb6e1695c336fe8,24,51),(0x3182405d0015ab7a,25,52),(0x18e1c7e547c17f8e,26,48),(0x18215efd8217f86c,29,29),(0x668a71f4b4ba960,29,31),(0x128fe5e27377d38,29,40),(0x99639655cb0348a,29,44),(0xf0f0274703f0b4c,29,47),(0x38682abfe8efcdba,29,48),(0x215631965ce40b10,29,49),(0x5387f92ab43e84a2,29,51),(0x117fdae83003bc84,31,54),(0x87a4002a702d3f40,32,43),(0x1ce54ee20a1c64ec,32,47),(0x23baaf447cb3cfb0,32,52),(0x23bc41cde5a2b438,32,53),(0x3466c61856d4e54,33,40),(0x829f1a7b734484f2,33,49),(0x2f528a36ab77fcca,33,51),(0x267f6ff75437d122,33,55),(0x8432dff338f492c4,33,57),(0x10fdc3b3ad945cd6,38,51),(0x2074aa6453e2a12,39,56),(0x57c9a2dc8fb191f,40,45),(0xe3eef6c1e281187,40,49),(0x719e284e07d3d37,40,56),(0x5025a1a8fde34069,43,48),(0x1444e74345b45b68,43,54),(0x672c663b18bd5eeb,45,46),(0x3512e5edcdc3efc2,46,47),(0x81902c7bc6da469a,47,47),(0xe722bcd2df96e5f,47,53),(0x1cb5822faaa2286a6,48,48),(0x23b073e9b3df818bb,48,54),(0x16d3f1ab52bd45e92,48,55),(0xec385f268b8ef27,51,52),(0x10ad6d2a19f5edfd,51,53),(0xc3ca046d9a887684,51,54),(0x2720b5c81d3d454a,52,52),(0x18f83bd74b5f6fa3,53,56),(0x6a6157de2ceedfc1,54,57),(0x1ccc9336d9dda739,55,56)]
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
theorem conclusion : AffineWireTree.Solves t6824 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6824

namespace W113Vega13.C00.N6827
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6827
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6827.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3dda780254ec8054bcea7ca074,0x1011011200011,[.raw 2 0x1d75ff5 33 0x19381936193564337d31012a03290128322401fa233c1d3215640c02931b012b02]⟩,⟨2,0x1c17150171d9310e459770d9f50,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x72a310d99c03293b3bc40bbf130,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x312c44af55f888c0c196e87eac,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x193f89e272bc4405c9e5674550c,0x1010010201110,[.raw 2 0x1df7f57 27 0x135020c0405380a360a33052d052b02210420061d0412040e0f15]⟩,⟨2,0x3366883b7b150164db362de7814,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x2c35374b0ae3b8e15dee5a70acc,0x110020000111,[.raw 2 0x35fffd5 25 0x1300232382831282b01271e2404210a1d0a180e1704104b15]⟩,⟨2,0x1da4e19da47f4568eff0c9cbf08,0x110121001110,[.raw 2 0x35ddf57 16 0x138013402310130022b02240c012d02]⟩,⟨2,0x2558738ca43b4197a7b4402371c,0x1011010200011,[.raw 2 0x1d77ff5 12 0x136020c020a06012b020604]⟩,⟨2,0xb2ffd3d68c1e02e786498b6908,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110136020c04]⟩,⟨2,0x30b6a5f5f08d55bf96658f304e8,0x1001010200011,[.raw 2 0x1f77ff5 24 0x136020c04012a012901280127012614214620141a01af11]⟩,⟨2,0xb039074c34335dfe0ca0f57a0,0x1001020110100,[.raw 2 0x1f7f5df 12 0x137020131012c012b022408]⟩,⟨2,0x43a5e3a2745e59fb62d5c4f188,0x111021010011,[.raw 2 0x357ddf5 17 0x536052c022102200218040d0a0d013302]⟩,⟨2,0x3cd0b554e135472cdd6f98bf4f0,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩,⟨2,0x1311c4584c0e1056a674c5645e0,0x110121001011,[.raw 2 0x35ddf75 12 0x131012c012b022408013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6827.length) := [(0xd5e9255a64b385c62a0710d6710,3,14),(0xa0c448a2fe59b88c904a186ff0,3,22),(0x2678cde863b6105ee0b001cad79c,3,45),(0x1ba0e0f302f2772fae998428f84,10,51),(0x146de5c9c80ef4809d5e81135f38,12,24),(0x2aeb96e87e4776ec9882a28940,12,26),(0x29c45f5d11c9d3fb8e65f91205c8,12,33),(0xb83901766b133a527b833844718,12,46),(0x84a3c08229404c3ec495c1c3c67c,12,48),(0x6c10de8d84c1de1144d9b1dd3f8,12,51),(0x8bc30fbfca5c4fb788ba485398,12,53),(0x144962dab768ea7159089fdfc2f4,12,54),(0x4949bfe88b89cfaef9d1a3aae40,14,29),(0xf76fd0cc741e159ebc0e26f076c,14,49),(0x40dc72b2575c4b4c6c5c8b72358,14,52),(0x91dd6384cc03ae942b73ad633c4,15,49),(0x290f1572de38e21581a68c89674,16,48),(0x11c9004396e87cbd09ad34620f8,17,29),(0x4ee7ed9cac7c76bd99f889856a8,17,52),(0x10ecb0efbdee4ddfccc82206250,18,29),(0xd0ba70f7328e41cce82b97c058,18,33),(0x2f56fa1e4e8ef2f57a0c4d021d8,18,43),(0x73075c24f5c31b35fcd8887eca8,18,55),(0xfeba6dd7ce0b55b8918e37c10,22,29),(0x42892f5c04f18ff5e75ef627fdc,22,46),(0x13d17a34e1dbe683894e9d6f6e0,22,49),(0xc53ed958b317d0544bd7ec7f054,22,51),(0x46a347e929cbdeb0e1acb6d8de4,22,53),(0xe9d5137005541aba60bad829a58,22,54),(0x12ad48a1f18f41b325bd79da814,24,45),(0xd439ce6d4b182238c16d2164ac,24,49),(0x843b3a7249da90ce9af525d6c04,26,49),(0x68bb35b167e9b451d3a32f3508,29,32),(0x4a5c4b642cadd0634b606384be8,29,33),(0x1cae41ee1a5194cc7dd5fbaa2f0,29,35),(0x1181e848a9347f03898ce0ae1c38,29,49),(0x1827a0799adf641efdc66278bf68,29,54),(0x168acf5c3026d47c520b38423c4,32,32),(0xc70380c64222c1e0159c34ed590,32,43),(0x614d50f27cd0223fea93740a5d0,32,47),(0x60ba4a7940af682ccb4aa7275a8,32,51),(0x7b4dc7652151372820d27850db0,32,52),(0x8493d9b7bee22aace47768ebac8,33,34),(0x121bea5d17aee1115603d748350,33,35),(0x5aab64c35b4d1703111ef24b40,33,39),(0xea23b56a7a908f3a9cc8df4678,33,40),(0xb19231dc6200387e33c5c259318,33,43),(0x504957ce77ac630a887f9b61a90,33,48),(0x9da3354f2efc973d960f43dff30,33,49),(0x10eba8ad9fdfeb6d413627134a9c,33,52),(0xf9211ce0fe2768f02ec74b39db8,33,54),(0x2bbdcfb7be6425f07b694d81ca,38,51),(0x175600d9d8f829ac905f0e803a8,39,51),(0x1a65d4f0d10d2c241b753c1270,39,55),(0x6c3c3f892cc6e481d4b14c8604,40,49),(0xfe06d32fae709f89bf04f0fce4,40,51),(0x1452e5de28ec67b23d3be1abea,41,49),(0x1d9ba7fc851cae936c733ced6e,42,49),(0x14b5db2a3953b9d0b7c4e9b043d2,43,45),(0x157c567b3b313e45e5d02ebce87c,43,48),(0x11bfe2010ebd376d56caac2dfd0,46,52),(0x17926444a70608ad975e8af9dd83,48,48),(0x3039e3bf89587bf9ce58076a2ce,48,53),(0x1be4ecf6528be959244a4612ae8,51,51),(0xc6d1ebf6bcd86635b56a83e78ce,51,56),(0x223d46393b69105b66d5b8425ed,52,52),(0xe1e9ed76b1de321d3e429c6ae32,52,54),(0x267ba4421d241831fa1da04f293e,54,55),(0x5b7caf255c77e26b82bc57e208,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x25ba66255dabb67962a2c174ac,![1,0,-3,-4,-2,0,0,1,4,1,-1,-4,-3]),(0x20c6e829fdad90bd0e3ae59a6e8,![1,0,1,0,-1,-1,0,1,0,3,-4,1,0]),(0x9fec48fc1906fc5b997b2e8624,![1,0,-1,-4,-3,-1,-1,2,3,-1,0,-1,-1]),(0x85bfbefbb124069c0584305a0,![21,6,-12,21,1,-7,0,-8,2,-8,8,15,-40]),(0x69cb32af0838a40a101cddd24,![3,26,21,1,-14,-2,-1,-30,1,13,-20,26,40]),(0x2e3bf6564067d20e8a24efc2f0,![0,2,0,1,-1,4,0,-4,0,-2,4,-3,0]),(0x6f914cea0f6b761991dd0afa8,![26,-15,-40,9,35,26,-3,-20,0,17,-25,-14,17])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6827 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6827

namespace W113Vega13.C00.N6828
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6828
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6828.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3c18ebbc1467ac300,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xec50ae26cddf6dec,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b02053605330a3105250a241423041d021904150a0c0a0a1917]⟩,⟨2,0x20bfe9cfb5bbd1ae0,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x55fae3f0b3661eb08,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x6bb16832ef05b270,0x1010010201110,[.raw 2 0x1df7f57 25 0x135020c040a360a33052e052d052b0620061d0412040e0f13]⟩,⟨2,0x533b9c900357bdba,0x1011010200011,[.raw 2 0x1d77ff5 12 0x136020c020a06012b020604]⟩,⟨2,0x46ed61e66fc826fa2,0x1001010200011,[.raw 2 0x1f77ff5 24 0x136020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x5bd3eed557a001008,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x6375e1b0b6fe93c0,0x1000120101100,[.raw 2 0x1fdf75f 17 0x133020536052c022102200218040d0a0d]⟩,⟨2,0x94bf68f07959f1d8,0x1001010110200,[.raw 2 0x1f775ff 8 0x137020138020604]⟩,⟨2,0x15f54b00f221380a6,0x10010201110,[.raw 2 0x3df7f57 19 0x135020533052d0220021d02130212020e0a0f]⟩,⟨2,0x1c4efd42f16d3e40e,0x110101001112,[.raw 2 0x35ddf57 8 0x138020604012d02]⟩,⟨2,0x602739279ae3a96c,0x1011021001011,[.raw 2 0x1d7df75 25 0x13102053705360f330a300a2e0f2b05250420041d020d0f15]⟩,⟨2,0x23ab9b9d69d06a4a0,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6828.length) := [(0xb530789b2b4f498d0,12,26),(0x3326476b63be19e64,12,33),(0x6cc55dc0117142022,13,48),(0x6c58223a83148ed10,13,49),(0x16757a4938b88166a,13,55),(0x2ce467a083f429b9c,14,17),(0x159745e5c061952fa,14,52),(0x465ea98714efebd64,14,56),(0x1bcfdd2aebec6ee26,15,48),(0x3e4651b73acd5a4fc,16,48),(0x602f6e5d79cc41946,16,51),(0x214cdca1686f8ac0a,16,53),(0x2d8697c00b69c76c0,17,18),(0x7e33d78aa815a0f6a,17,52),(0xb3782f4e693875ea4,17,54),(0xf4004670abc27770,18,24),(0x6277447b31285cb18,18,33),(0x282f9dd12e9554a8a,18,55),(0x3929c995f75bae320,19,55),(0x2a07feff51d00eb62,21,49),(0xdfffe49a80c88246c,21,54),(0x255f4673c7e88c516,21,56),(0x2c81c98b27d277fc4,22,33),(0x9b3442f05daf17966,22,46),(0x62efcfbc2442afcf4,22,51),(0x15cd90a00bb098fa6,22,53),(0x3a919dbb41d468d68,22,54),(0x92690dad01babb4a,23,49),(0x9b610e71b08367ac4,24,35),(0x22aa65b062653c5b4,24,54),(0x58e9c52901904e148,25,55),(0x543c416175eaf1f84,26,45),(0x2ca02babdb2dd0e7e,26,49),(0x48d290cabffc0e334,26,56),(0x918ffbcd50430fa36,27,49),(0xfa049b5fccc3578c,28,32),(0x9c735138b2056b02,28,49),(0x2434e51a56e15676c,28,54),(0xd547d72963e7c18c,29,29),(0x43c610031757d9410,29,32),(0x25080081793871634,29,33),(0x6f9e04f4ef12ec96,29,44),(0x48b00ce7f5c5de758,29,46),(0x181e04cf2faa4e5938,29,54),(0x38580130982f1a6ce,30,56),(0x447fddeb9f884eb5a,31,45),(0xb3bcc2f021bc7d670,31,55),(0xbdd4d3b3a9b3238a8,31,56),(0x86bc3c6f1aaff1e04,32,32),(0x7927b36c4c2e1e8ee,32,47),(0x35d772cce0a1cfa34,32,51),(0x60360069f15f9e8c6,32,52),(0x20e68567449ae3814,32,54),(0x4c6e8215eb8f73e6,33,39),(0x6be4208f0b7260aae,33,49),(0x86b4c64713d9b992a,33,52),(0x4b6b6cf8cd827cb2a,33,54),(0x948b1dd2cd44312d,38,45),(0x325bcd5991134bbf,38,48),(0xa5baf48eba9bc702,38,49),(0x135a2175ed461c74e,38,51),(0x37176b006e8fd321,39,45),(0xfce6aad06a36d76d,39,46),(0x14054fa4aaa1083c1,39,49),(0x71d09802c63011c8,39,51),(0x1041a383436f1b905,39,55),(0x491c3772851f3e58,39,56),(0x5b84bd0cbc48e79b,40,43),(0x754de471fa65a01e,40,46),(0xc8fb23ea5ffe9483,40,49),(0x4886aacdcc3b2a74,40,51),(0x257e8ad5dcdfb2c3,40,55),(0x9e07731a805c75d9,41,49),(0xdb546a1c1ce2eab0,42,51),(0x9dab85916088da5,42,55),(0x30f0487b146bf0d8,42,56),(0xc54df0bd054d86849,52,52),(0xa42341d3bfb80866a,53,53)]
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
theorem conclusion : AffineWireTree.Solves t6828 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6828

namespace W113Vega13.C00.N6829
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6829
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6829.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x7d6ea176b0fe,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x7b0dfea92756,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2efb33dab760,0x1011010200110,[.raw 2 0x1d77fd7 29 0x1350134012d020c080a370536053305300a2e052d052b062004120f13]⟩,⟨2,0x33fad8cde7be,0x110101001112,[.raw 2 0x35ddf57 8 0x137020204012d02]⟩,⟨2,0x1cbcd412da26,0x1010010101120,[.raw 2 0x1df775f 25 0x135020c04053705360a3405330530142e0f2b061d04121913]⟩,⟨2,0x12619560dca8,0x11010200110,[.raw 2 0x3d77fd7 29 0x1350134012d060a3705330530052e052d052b042002190412140c0f15]⟩,⟨2,0x1015fd57ada0,0x10210101100,[.raw 2 0x3df775f 25 0x12f02053705360a3405330530142e0f2b061d0412320c1915]⟩,⟨2,0xc37c0063f6,0x1011011002011,[.raw 2 0x1d75ff5 6 0x13102012b02]⟩,⟨2,0x273e27b7d0a4,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110136020c04]⟩,⟨2,0xb7f0c670dce,0x1001210100100,[.raw 2 0x1f777df 12 0x1340133012d060137020404]⟩,⟨2,0x851e56d642a,0x110121001110,[.raw 2 0x35ddf57 36 0x2933701af35643401af3301af3002de2e01af2b06270e261e211e1f1e1d03a919012d02]⟩,⟨2,0x1b7f21498e90,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020137020204]⟩,⟨2,0x69a1c976081e,0x1000120111100,[.raw 2 0x1fdf55f 27 0x5350a330a2e052d052b0a24022102200418020f0a0c1917012c02]⟩,⟨2,0x28b90f1a4c4e,0x1011010200011,[.raw 2 0x1d77ff5 12 0x136020c020a06012b020604]⟩,⟨2,0x29723cdee0f8,0x1001010201011,[.raw 2 0x1f77f75 25 0x1360131012b020c080a3405300a2d0a24082002190a0c0f0f]⟩,⟨2,0x30d1f64b7d8e,0x110201011011,[.raw 2 0x35fdd75 12 0x13702040401340133012d06]⟩,⟨2,0xc71c39fa074,0x111021010011,[.raw 2 0x357ddf5 17 0x536052c022102200218040d0a0d013302]⟩,⟨2,0x58da7898f098,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6829.length) := [(0x337f92776d1de,9,46),(0xac64735f1f1ce,10,51),(0x3515d7562bfac,12,26),(0xc2675429f88c,12,33),(0x2e8114a0e84f4,12,46),(0x3996fd6388762,12,48),(0x1429a1350f58c,12,51),(0x1117bec9203b8,13,49),(0x1aff9d912954,14,14),(0x11ebd7ea2868,14,17),(0xb24298e73e1a,14,48),(0x8b3dc23a51ac,14,49),(0xb766c80b5b08,14,51),(0x8518e1957d86,14,52),(0x185c4a725b410,14,55),(0xe03a5402e120,15,48),(0x69e3019528a4,17,17),(0x3cdbb288462,17,52),(0x4b72b698ff7a,18,45),(0x351304911666,18,46),(0x596d2cc63ebc,20,49),(0x83e866234ea2,21,52),(0x38ca9e692994,22,33),(0xc5f4cfcad3f4,22,46),(0x8abb34ea9e24,22,48),(0x11713bf04912,22,49),(0x2fa1f804ba5e,22,53),(0x1abe5a5e3f02a,22,54),(0x25a5c88a04ec,22,55),(0xcb5493eaa9d0,23,45),(0xa2a39e7454de,24,49),(0x21006e6a58076,24,51),(0x67f3c5fb79dc,24,52),(0x6b5225cd810,24,54),(0x1e2c5c494c44c,24,55),(0x5247a9c4d7f2,26,43),(0x347e84f3b13c,27,52),(0x2119a850f178,29,32),(0x2d33c7a11238,29,43),(0x11958b4bf8f16,29,46),(0x851f8d2de6b4,29,49),(0x359d31391760,29,54),(0xec3e4b109c,31,45),(0x3d8be6af693c,32,32),(0xa49b46ee9d24,32,45),(0x157d8bd0907a6,32,47),(0x85ca5cd93b98,32,51),(0x5e4486ce16b0,32,54),(0xd1dcbb4dbeac,32,55),(0x40ad75a2471c,33,34),(0x1081f29c51ce0,33,35),(0x5addca41dc2,33,40),(0x113748a851d5e,33,43),(0x1b9b3dde10cc0,33,45),(0x382053515562,33,48),(0x1d251e28b5a12,33,52),(0x3060ab88c6312,33,55),(0x24b757f6dc2,39,49),(0x787001c6e5,40,48),(0x54df110ce74,40,49),(0x2f1c6b43f9b0b,43,45),(0xe079811e7879,43,46),(0x1864d4939d8ca,44,45),(0x475a79775b8f5,45,46),(0x129e4a1fcc4bf,45,54),(0x21b091229a20b,46,52),(0x25c92175ce998,48,49),(0x11605547910c4,49,49),(0x39ab881f4ed9,51,52),(0x1174c16eb9a4,51,53),(0x7815991f932b,52,52),(0x26dae815f0ace,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6829 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6829

namespace W113Vega13.C00.N6833
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6833
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6833.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x136750f5cd6151b38,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x313ab376bebdc47ac,0x1001010201110,[.raw 2 0x1f77f57 23 0x13702053605310530052d0a240a230420041d02120a13]⟩,⟨2,0x6f6530aacfb86fb8,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x2c97e856c7b69888,0x1011011200011,[.raw 2 0x1d75ff5 22 0x23365531192f022978230e1d14150a13018711012b02]⟩,⟨2,0x11baa991c2f14c256,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xf13fb34028c03b5c,0x1001010210001,[.raw 2 0x1f77dfd 14 0x12d0201340131012b022402230a]⟩,⟨2,0x3c3c88f77a513d3a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x39c4b53ae939dcc6,0x10210101100,[.raw 2 0x3df775f 8 0x12f020135020104]⟩,⟨2,0xeb6577d441b0b668,0x1000120101100,[.raw 2 0x1fdf75f 21 0x13302052f052e0a2c052b0220021d021a040d0f11]⟩,⟨2,0xdda457f1f2ecd7e2,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x3294c67897b1821c,0x110101201110,[.raw 2 0x35ddf57 14 0x1340131012b022402230a012d02]⟩,⟨2,0x4983519d17f8c064,0x110101210001,[.raw 2 0x35dddfd 23 0x53605310530052d0a240a230420041d02120a13013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6833.length) := [(0x42a856f24b94ddcb6,1,52),(0x2ce6e14bb203cd1e,3,38),(0x23824e7939a2db8,12,33),(0x82d7f9d41d7459e92,12,46),(0x1da15b1eeb9c27bfd0,12,55),(0x1584958adaf560b28,13,48),(0x1d87173cd4786e22c,13,49),(0x1749f3e645ccda17c,14,48),(0x3b3c554f6c3601f4,14,49),(0x235da740708c02110,15,48),(0x20eeb39276531bd4,15,51),(0xe290742685487b12,16,43),(0x113c621b35a76d810,16,46),(0x19e224c4f9f921b14,16,53),(0x10abae002cb7a7e56,16,54),(0x327f67cc4d8977ad0,16,55),(0xbdeb460c0373a740,17,48),(0x1931da11d2ddd41f4,18,32),(0x1c32c3c0103a4e424,18,33),(0x5c32957560fd1b812,18,45),(0x30bf17d07f52b2940,18,53),(0xda1dde4bc6c4b39e,19,46),(0x102bafbbdae29f8da,19,54),(0x7051e95be31243d8,20,54),(0x4b29e8c98911197d2,22,46),(0x227f57f7c4fc4abca,22,48),(0x19784fad389434388,24,29),(0x9ced4105a4c08a558,24,35),(0xa7ed1b696284846b0,24,36),(0x103c203996b1dcee0,24,54),(0x4894b7cf9140d1a0,25,29),(0x54ce9915388ccaf8,25,52),(0x1c3ef785195771e6,25,53),(0x1915dcb8d0bd2b4ba,26,48),(0x316018c3bce9cf346,26,49),(0x20702f4f3c9bafbfe,26,54),(0x4678167b77e78708c,27,35),(0x17e8dc9ee76b96a72,27,49),(0x2b329d05237d705bc,27,54),(0x20f52e51fccb09908,28,35),(0x51f250f392ce5ba1a,28,47),(0x1d6a4f0648dd6329c,28,53),(0x4f51e08716d174b8,28,54),(0x337b724e911c0296e,29,44),(0x3e21c9fcf8fe72222,29,46),(0x4207f5cea1d512068,29,52),(0x3e953f5e8cad653a0,29,55),(0xb540437c1c4260ae,30,54),(0x1bdefbdda82ece87e,31,49),(0x289ae02d45a5a213c,31,54),(0x272ea99a50bf52ac,32,32),(0xdb6596c52a3d682c,32,33),(0x848cee142d81db4e4,32,35),(0x88936b84a35e586c,33,33),(0x88ab98f5873f75088,33,35),(0xfb06f6e929db76380,33,36),(0xda8578d43896f3e,33,39),(0x3d557db2f71bbb974,33,48),(0x171d2066c6e49bf1c,33,49),(0x160305829d2655be,33,51),(0x24fdc12ca523b95c2,33,53),(0x1345c1c871c358f08,34,53),(0x3870d4c9f6552d2f6,35,53),(0x10bcd65e13093b0100,35,56),(0x6e628baaf7f2568a0,36,53),(0x313db19cd0b7883818,36,56),(0x471bede5c075bbe,38,48),(0x761360bb0fd32363,38,49),(0x1a6867e931df1c86,39,43),(0x1f82f775fc657ee2,39,52),(0x7b1f83e617e2fab,39,54),(0x59262055664729df,40,48),(0x403fbe847816dd67,40,49),(0x3ed08f0bdbc4c207,40,53),(0x47d85bb1e8f8c189,40,56),(0x18a5c1c0d0ddd4f00,43,54),(0x331c9ba38e7573dfb,45,45),(0x7cc1a9dcede0d2684,46,55),(0x2de3117f4c081f789,48,49),(0xb587f28f137b900e4,55,55)]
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
theorem conclusion : AffineWireTree.Solves t6833 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6833

namespace W113Vega13.C00.N6834
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6834
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6834.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x6b9788d20b4cf34,0x1001010101120,[.raw 2 0x1f7775f 8 0x137020138020a04]⟩,⟨2,0x36df750952fc8dc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xf0a39efc8e298a,0x1001010201110,[.raw 2 0x1f77f57 25 0x1370214380f36053505310530052d14230420061c280a1915]⟩,⟨2,0x13e48aaf0d0017a,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x71565cc4a852104,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5a7b96cd8d3d566,0x110101010021,[.raw 2 0x35dddfd 8 0x138020a04013702]⟩,⟨2,0x20fab9d6f529b4c,0x111021000011,[.raw 2 0x357dff5 8 0x12c020133020404]⟩,⟨2,0x8ccb3ce4bb929a,0x110101210001,[.raw 2 0x35dddfd 25 0x14380f36053505310530052d14230420061c280a1915013702]⟩,⟨2,0x8d819c55eb2c44,0x10210101100,[.raw 2 0x3df775f 23 0x12f020a380a370f350221021d02140213020d0a0c1913]⟩,⟨2,0x2bebeddd9020b50,0x110201010011,[.raw 2 0x35fddf5 12 0x138020a0401370135012f06]⟩,⟨2,0x611d599bc73ef06,0x1000120101100,[.raw 2 0x1fdf75f 21 0x13302052f052e0a2c052b0220021d021a040d0f11]⟩,⟨2,0x69ecd97e39b20e,0x1001011200011,[.raw 2 0x1f75ff5 25 0x23801370136013501340231012f012d04230213012b020a04]⟩,⟨2,0x1be8094892b17c,0x1101201010011,[.raw 2 0x177ddf5 23 0xa380a370f350221021d02140213020d0a0c1913012f02]⟩,⟨2,0x526fedf2db10d8,0x100101210001,[.raw 2 0x37dddfd 14 0x1380135012f0223080137020a04]⟩,⟨2,0x1d627db2877068e,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d020a380a340a330a31052b14230420021d021602100f15]⟩,⟨2,0x10e9322665f867c,0x1002010110001,[.raw 2 0x1ff75fd 10 0x12d0201340131012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6834.length) := [(0x5bb64d9c05947cc,6,22),(0x13df0e8b80280c,12,15),(0xe063850a41d14b0,12,33),(0x12e857095efd318a,13,48),(0xabaae80690e957c,13,49),(0xa23b0507aabda26,13,51),(0xf5a3de3b4664fa6,13,53),(0x30e37b3062c7ee8,14,18),(0x1e66729f358efa4,14,22),(0x4c010b410f33bb4,14,48),(0x71f34dd36a9a29a,14,49),(0x5d46bf090a91f2,14,54),(0xe251f8499ab0a52,14,56),(0x5fe635930f71a48,15,43),(0x4d2eaf3bf206c26,15,48),(0x27737fbac64ea8,16,24),(0x1f405e1479af12ac,17,35),(0x3cba434b82505ac,17,43),(0x5fbd36006b1dd34,18,24),(0x845d5851db0364,18,26),(0x1d8b95aa70d5fa4,18,32),(0xa944702c725e08,18,33),(0x2df1f52ddedb86e,18,46),(0x34f103c187554c0,19,53),(0x786be9b71335c6c,21,48),(0x5198b4fdf876da,21,52),(0x351f5a690bec5b8,22,31),(0x4c696116144d864,22,44),(0x33ca8be982b5734,22,46),(0xb8e68ba1bd012e,22,49),(0x198aa5ecc39786ce,22,51),(0x1f775864cdc4970,22,54),(0x145f4ff9da09d3c,23,32),(0x2fe410d86e3a104,24,34),(0xbc6aae320e4e3c,24,35),(0x1c5615676f2c94,24,39),(0x708c48dcb3bda4,24,40),(0x1bde4abd07add992,24,54),(0x127ddf08dc9c271a,24,56),(0x1af8eba00e7aef0,25,29),(0x138ef7207c3afbc,25,48),(0x2d53651265c5f64,25,52),(0x32add34aaf40b3e0,26,35),(0x143262a6f8f4e01e,26,49),(0x15433d3da42061c,27,49),(0x37dba6ee5b76a58,28,32),(0x3282d95bb38445c,28,45),(0x32e7649c4fd4f66,28,46),(0x2377866723c59f8,29,29),(0x63c0c9fe940697e,29,45),(0xd8d26a1b0eaf250,29,46),(0x4c8fb6c79605820,29,47),(0x28f71853b0f78e6,29,52),(0x2ec5d085d4fde20,29,54),(0x1406f2763f3556c,31,32),(0x1eb48b39ce1e4fc,32,33),(0xad93f397037952,32,42),(0xe5c5cb1fbfa469a,32,47),(0x9d7e5c42cd8e2aa,32,56),(0x1e908d3c081f028,33,33),(0x3f917fc17b233c4,33,48),(0x706aa2aa4f5f9de,33,51),(0xa44612b6742675a,33,53),(0x9f9b76c88f24cf2,33,56),(0x906ea6159de6f2,35,38),(0x2358e6eef652447,38,49),(0xa1ad94ffaac599,39,49),(0x1347292110cc6de,39,52),(0x4dbf64a7551c11,39,55),(0x54b4d2cf3eeee0,40,48),(0xcf70349d9152d,40,49),(0x7a4234f0207c0a,41,49),(0x582df055d07b4c,41,53),(0x124ca0679bb8a2,42,52),(0xd0b3a8aa2b8674c,52,54)]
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
theorem conclusion : AffineWireTree.Solves t6834 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6834

namespace W113Vega13.C00.N6835
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6835
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6835.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x36f6c8729ae8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x42007f8271e4,0x1001010101112,[.raw 2 0x1f77757 10 0x1320131012b06013702]⟩,⟨2,0xe89e3515f6a,0x1001010100112,[.raw 2 0x1f777d7 10 0x1320201370131012b06]⟩,⟨2,0x5d0c2b7c65e,0x110201010001,[.raw 2 0x35fddfd 10 0x1370201330209020106]⟩,⟨2,0x378703e32426,0x110101010002,[.raw 2 0x35dddff 10 0x1370201320131012b06]⟩,⟨2,0x16ac3f574342,0x110101011002,[.raw 2 0x35ddd7f 10 0x1370131012b06013202]⟩,⟨2,0x199479aad226,0x10210101100,[.raw 2 0x3df775f 8 0x12f020135020104]⟩,⟨2,0x1d1ad0d4a90,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2b5c5bcf9880,0x1000120101100,[.raw 2 0x1fdf75f 21 0x13302052f052e0a2c052b0220021d021a040d0f11]⟩,⟨2,0x13491d6e8caa,0x1011011200011,[.raw 2 0x1d75ff5 21 0x19370536053101270a23021d0a190a161e11012b02]⟩,⟨2,0x5718b7148da,0x1011010201011,[.raw 2 0x1d77f75 21 0x131022204013701360134012e022b02230206020f]⟩,⟨2,0x881c330a368,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1af47fb1cc42,0x111021000011,[.raw 2 0x357dff5 8 0x12c020133020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6835.length) := [(0x130631bc5565c,1,14),(0x18d9f632c53f8,1,24),(0x1bbb911e4c00,1,32),(0xef3bae6af700,1,33),(0x27f39cf81008,2,19),(0xfefde9c870d0,3,13),(0xa0148e29f520,3,26),(0x3e7c7d7b04fc,3,38),(0xa0db2851a00,12,33),(0x26afeaa6d252,12,46),(0x2cfc04052436,12,48),(0x32eb5ce7a136c,12,53),(0x3903d6f1acd0,13,46),(0x3e520e225bfc,13,48),(0x4e0a894ae6ce,13,49),(0x6c39d8a3dabc,13,51),(0x1420a9e7c3814,14,35),(0x1e23df8e0884,14,46),(0x8938d8d73918,14,48),(0x4e98c98f6c62,14,49),(0x173346e96ca0,14,50),(0x739ac536fc26,14,51),(0x4f3999ddc544,14,52),(0x309a75c5929e,15,43),(0xe9ec42d4e54,16,46),(0x46b3f6d8b8d2,16,48),(0xb6f8fbbe5234,17,35),(0x75fe37245580,17,43),(0x10f333b206b0,17,48),(0xcab41611fe0,17,50),(0xefac9c04a68,17,52),(0x13a7f96ff618,19,24),(0x195bf2caa94c,19,32),(0x1e45c47ea680,19,46),(0x3212722ca964,19,52),(0x114c688641fb8,21,35),(0x84215483dca,21,48),(0x44f5cb1d2396,21,52),(0x1be3c9a49d90,22,35),(0x95f904fca916,22,43),(0x6b827524698c,22,46),(0x9ba01a377f2a,22,49),(0x188b54da6a45a,22,51),(0x3013cecd9ce8,24,25),(0x2cd9ad762858,24,35),(0x833ff0ff4548,24,44),(0x93bbd24c4556,24,51),(0xdcc9a69831ac,24,54),(0x385a61a14232,25,52),(0x1da58a3d7d37c,26,35),(0x531df55e8d4e,26,43),(0x2efde30b26be,26,46),(0x15d63aa24d44,27,49),(0x3e88f302fca,28,49),(0x5621d0acaa8,29,32),(0x421879b0784,29,38),(0x10bbd719ca1e,29,49),(0x5e790d8bdba4,29,55),(0x4fa651c9c74,32,35),(0xc9efff70b98a,32,44),(0x1c637eb579b7c,32,51),(0x18cf64d50722,33,46),(0x19711739fc5a,33,48),(0x74faf42f678c,33,49),(0x5ba6912968ee,33,51),(0x1778ad484012,33,52),(0x26c1541eed8,38,49),(0x1fac438d85b,39,52),(0x14728b1d742,39,55),(0x6ee5ab56dce,42,49),(0x142a263464f7b,44,45),(0x62d9574426ca,44,55),(0xa34e0b36fcc0,46,53),(0x372751ca1426,52,52),(0x206a5ea3f01e,52,54),(0x7aee06adb898,54,55)]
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
theorem conclusion : AffineWireTree.Solves t6835 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6835

namespace W113Vega13.C00.N6837
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6837
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6837.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x40b7a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,31564,0x1011011200011,[.raw 2 0x1d75ff5 25 0x14330f310530052f052528230c1d04190415140c1e15012b02]⟩,⟨2,90863,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x480f3,0x1001010201110,[.raw 2 0x1f77f57 23 0x137020f35053105300a2f052d1e2428230420061d1413]⟩,⟨2,31038,0x10210101100,[.raw 2 0x3df775f 8 0x12f020135020104]⟩,⟨2,53599,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,5461,0x1101001210011,[.raw 2 0x177ddf5 10 0x1350223020106012f02]⟩,⟨2,0x1cef6,0x1001010210001,[.raw 2 0x1f77dfd 14 0x12d02013601340133022402230a]⟩,⟨2,33436,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,75284,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6837.length) := [(845,0,0),(3898,0,1),(4076,0,2),(1107,0,3),(794,0,4),(2875,0,5),(3950,0,6),(2047,0,7),(3162,0,8),(4155,0,9),(1776,0,10),(2195,0,11),(2440,0,12),(0x275f9,0,53),(396,1,1),(1704,1,2),(4685,1,3),(4086,1,4),(2277,1,5),(1632,1,6),(3457,1,7),(2686,1,8),(635,1,9),(3534,1,10),(2989,1,11),(2964,1,12),(759,2,2),(4213,2,3),(4548,2,4),(2706,2,5),(1751,2,6),(2740,2,7),(2007,2,8),(1376,2,9),(3395,2,10),(2870,2,11),(2257,2,12),(0x26e666,2,29),(0x70f36b,2,35),(0x1cdb8c,2,36),(0xa99fd,2,44),(0x5ca649,2,51),(1020,3,3),(2047,3,4),(2312,3,5),(3542,3,6),(1503,3,7),(2349,3,8),(3547,3,9),(2032,3,10),(3255,3,11),(0x66cc70,3,12),(0x1ca5fc,3,46),(558,4,4),(1965,4,5),(3904,4,6),(1975,4,7),(3202,4,8),(3271,4,9),(2044,4,10),(3239,4,11),(3904,4,12),(1320,5,5),(2658,5,6),(3155,5,7),(3287,5,8),(2849,5,9),(2316,5,10),(2117,5,11),(2337,5,12),(450,6,6),(3700,6,7),(2452,6,8),(1915,6,9),(2272,6,10),(2163,6,11),(2837,6,12),(940,7,7),(2437,7,8),(3675,7,9),(2964,7,10),(2721,7,11),(1948,7,12),(1005,8,8),(2955,8,9),(2878,8,10),(2467,8,11),(1994,8,12),(738,9,9),(3333,9,10),(2264,9,11),(2049,9,12),(780,10,10),(2523,10,11),(3573,10,12),(0x27e50,10,51),(1563,11,11),(3594,11,12),(1336,12,12),(98505,12,33),(0xdd6b3,12,46),(0x2620fd,12,48),(0x230601,12,51),(33032,12,55),(0x288ad,13,49),(0x4f684,13,53),(77968,14,48),(0x36ccf,14,49),(58172,15,49),(23055,15,53),(0x2d32d,20,48),(0x19eaf,21,49),(50821,21,54),(0x3b286,22,35),(0x6ae2c,22,36),(0x5a323,22,46),(0x96553,24,29),(0x2c2aa0,24,35),(0x13f0f0,24,36),(0x5f924,24,48),(0xd9f1f,24,49),(0x1b4faa,24,51),(0x4b8ae,24,53),(0x33804,25,53),(14353,26,48),(19705,26,53),(0x19e9b,27,49),(85218,27,53),(53225,28,53),(33827,29,32),(0x4013a,29,49),(0x48ad5,29,53),(0x42b8f,31,48),(0x534bb,32,43),(0x9c209,32,51),(0x2fcaf,32,53),(0x213d5,32,54),(0x1102ba,33,35),(0x20a77,33,48),(59085,33,49),(59353,33,51),(65274,33,52),(0x90bad,33,53),(0x8cd2f,35,45),(0xae362,35,47),(0x18c11f,36,49),(0x19eed0,36,52),(0x49862,45,51),(0x17ec2f,45,53),(0x4307c,46,48),(0x6d2a6,46,52),(0x74c7d,46,54),(0xc3a16,46,55),(23660,47,53),(0x6d479,47,54),(0x4f1ce,48,48),(0x278c9,48,49),(0x50aeb,48,51),(98356,48,55),(0x6285d,49,52),(0x4a520,51,54),(87651,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(11,![40,-27,-1,0,-13,20,16,-3,8,-4,4,-21,-33]),(722,![29,-40,-17,3,3,15,3,8,5,-16,25,-11,-19]),(169,![11,-4,35,35,-13,6,40,-40,-9,-31,17,30,21]),(83630,![2,-4,0,2,-1,1,4,-1,0,-4,3,1,-2]),(284,![27,-19,-31,13,34,6,-40,19,-13,-11,0,-8,-2]),(751,![2,17,-25,-26,16,27,14,-25,-28,26,21,-1,-40]),(1028,![35,-40,-25,39,23,-1,-1,6,3,-37,25,3,-23]),(298,![7,-13,-36,-40,-4,21,-14,21,1,27,4,-26,-35]),(258,![23,-14,4,-6,9,21,-28,18,-30,-11,-28,-8,40])]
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
theorem conclusion : AffineWireTree.Solves t6837 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6837

namespace W113Vega13.C00.N6838
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6838
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6838.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xd993300beb052,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x6d5192a1a00e,0x100100211100,[.raw 2 0x37dfd5f 35 0x12b02323701af330196311930192d0329022702de23501d141932150a14320c02ac1b]⟩,⟨2,0x15a95400e003b0,0x1001010101112,[.raw 2 0x1f77757 10 0x1360133013206013702]⟩,⟨2,0x5f6f728077fb6,0x110101010002,[.raw 2 0x35dddff 10 0x1370201360133013206]⟩,⟨2,0xbdd8ff63bf0a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xfaa6c98d29698,0x110101011002,[.raw 2 0x35ddd7f 10 0x1370136013306013202]⟩,⟨2,0x30029d22fb5ce,0x1011011200011,[.raw 2 0x1d75ff5 35 0x323701af330196311930192d0329022702de23501d141932150a14320c02ac1b012b02]⟩,⟨2,0x47f130326dfd8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x56ad20fdea1e8,0x10210101100,[.raw 2 0x3df775f 8 0x12f020135020104]⟩,⟨2,0x57050bc5abd1a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x65d3b56631ffa,0x1000120101100,[.raw 2 0x1fdf75f 27 0x133020a360a30052f0f2c052b0420021f041d06190618080d2317]⟩,⟨2,0x35f8fa8474e0,0x1001010210011,[.raw 2 0x1f77df5 16 0x12d020104013701360134023302230a]⟩,⟨2,0x7e763c84960ee,0x111021000011,[.raw 2 0x357dff5 8 0x12c020133020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6838.length) := [(0x59ebc456f535c4,1,14),(0x5f3fd83d829fb0,1,24),(0x29c0c93235655c,1,32),(0x3e29e3c9c4f74c,1,33),(0x94338d2ce2c30,2,19),(0x162f4525dc25bc,3,13),(0x6d516b087c4d4,12,33),(0xaf1c7e123a44c,12,48),(0xd4d58996fe3e16,12,53),(0xebb5be6cf68a2,13,48),(0xfee1a6d8bf94,13,49),(0x122a82fe76943c,13,51),(0x5315f145640ed4,14,35),(0x13d9303d7a9dd8,14,46),(0x23ed442e52a5ac,14,48),(0x2d47d007c8f202,14,49),(0x2d36891d3afd4,14,50),(0xd99fe4aea719a,14,52),(0x2e8d3c5e6437fe,15,43),(0x289a45c1f21e7a,15,49),(0x52bdd55cb17e6,15,51),(0x58935625488ac,16,46),(0x10b9a7bdf91c74,16,48),(0x4f13ac1396fb0,16,54),(0x3741197caddadc,17,35),(0x1cb0304e2d9498,17,43),(0x9d90ff22d26f4,17,48),(0x3059e0603bbda,17,50),(0x43a6e6e6ecec,17,53),(0x611f335594f20,18,32),(0x3d6d7c407e790,18,52),(0x69cdd07838324,19,24),(0x13996d74fa5e0,19,32),(0xf2fe61db6ea62,19,46),(0xf7c40020f2b02,19,52),(0x4a08025311f498,21,35),(0x2900b77d2ac34,21,51),(0x1a13d90de338c0,21,52),(0x29ac2312679f20,22,35),(0xbd06e3cfdd438,22,43),(0x1c3dbdcb69a860,22,46),(0x2a2c0cba28eac,22,48),(0x9b102fe8f6b12a,22,51),(0x1e269f8aec9adc,22,54),(0xe391db1c6e480,24,25),(0x22295cf76bede8,24,44),(0xc280fda7f8942,24,51),(0x13f1940c96f6e,25,52),(0x5d2edaf6fed4b0,26,35),(0x962c75dd90b44,26,43),(0x9ce547a412f5c,26,46),(0xd45185a1899fc,27,35),(0x3b269cfa1ee64,29,32),(0xe4f364beda42,29,38),(0x20afd583965e8c,29,49),(0x21b74cd5527844,29,55),(0x31679266386a8,31,52),(0xe834bb3c6739e,32,43),(0x26744df11ec61e,32,44),(0x292b5871eba870,32,51),(0x4aea1a2abc466,33,46),(0x966bb872bf1c6,33,48),(0x1600cad5a68efa,33,49),(0x38dc0b009976d4,33,51),(0x25a0265bb332f,38,49),(0xb70fe9376a9ae,38,51),(0x7cdd1dd1df9,39,48),(0x5e5b774a458,39,52),(0x234434fb4bd8a,39,54),(0xc67fa65ffcde,39,55),(0xb3a404ab81e9,40,49),(0x121f7a436651c,40,54),(0x41ba6c77293922,44,45),(0x2b5529dfdd0ce1,44,55),(0x160821ec3c95ed,46,53),(0x1c6823bf0f67fe,52,52),(0x30464f7851833d,54,54)]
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
theorem conclusion : AffineWireTree.Solves t6838 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6838

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve6838 : AffineWireTree.Solves t6838 goal := N6838.conclusion
theorem solve6837 : AffineWireTree.Solves t6837 goal := N6837.conclusion
theorem solve6836 : AffineWireTree.Solves t6836 goal := AffineWireTree.combine t6836 l6836 goal solve6837 solve6838
theorem solve6835 : AffineWireTree.Solves t6835 goal := N6835.conclusion
theorem solve6834 : AffineWireTree.Solves t6834 goal := N6834.conclusion
theorem solve6833 : AffineWireTree.Solves t6833 goal := N6833.conclusion
theorem solve6832 : AffineWireTree.Solves t6832 goal := AffineWireTree.combine t6832 l6832 goal solve6833 solve6834
theorem solve6831 : AffineWireTree.Solves t6831 goal := AffineWireTree.combine t6831 l6831 goal solve6832 solve6835
theorem solve6830 : AffineWireTree.Solves t6830 goal := AffineWireTree.combine t6830 l6830 goal solve6831 solve6836
theorem solve6829 : AffineWireTree.Solves t6829 goal := N6829.conclusion
theorem solve6828 : AffineWireTree.Solves t6828 goal := N6828.conclusion
theorem solve6827 : AffineWireTree.Solves t6827 goal := N6827.conclusion
theorem solve6826 : AffineWireTree.Solves t6826 goal := AffineWireTree.combine t6826 l6826 goal solve6827 solve6828
theorem solve6825 : AffineWireTree.Solves t6825 goal := AffineWireTree.combine t6825 l6825 goal solve6826 solve6829
theorem solve6824 : AffineWireTree.Solves t6824 goal := N6824.conclusion
theorem solve6823 : AffineWireTree.Solves t6823 goal := N6823.conclusion
theorem solve6822 : AffineWireTree.Solves t6822 goal := AffineWireTree.combine t6822 l6822 goal solve6823 solve6824
theorem solve6821 : AffineWireTree.Solves t6821 goal := N6821.conclusion
theorem solve6820 : AffineWireTree.Solves t6820 goal := AffineWireTree.combine t6820 l6820 goal solve6821 solve6822
theorem solve6819 : AffineWireTree.Solves t6819 goal := N6819.conclusion
theorem solve6818 : AffineWireTree.Solves t6818 goal := N6818.conclusion
theorem solve6817 : AffineWireTree.Solves t6817 goal := AffineWireTree.combine t6817 l6817 goal solve6818 solve6819
theorem solve6816 : AffineWireTree.Solves t6816 goal := AffineWireTree.combine t6816 l6816 goal solve6817 solve6820
theorem solve6815 : AffineWireTree.Solves t6815 goal := AffineWireTree.combine t6815 l6815 goal solve6816 solve6825
theorem solve6814 : AffineWireTree.Solves t6814 goal := AffineWireTree.combine t6814 l6814 goal solve6815 solve6830
theorem solve6813 : AffineWireTree.Solves t6813 goal := N6813.conclusion
theorem solve6812 : AffineWireTree.Solves t6812 goal := N6812.conclusion
theorem solve6811 : AffineWireTree.Solves t6811 goal := AffineWireTree.combine t6811 l6811 goal solve6812 solve6813
theorem solve6810 : AffineWireTree.Solves t6810 goal := N6810.conclusion
theorem solve6809 : AffineWireTree.Solves t6809 goal := N6809.conclusion
theorem solve6808 : AffineWireTree.Solves t6808 goal := AffineWireTree.combine t6808 l6808 goal solve6809 solve6810
theorem solve6807 : AffineWireTree.Solves t6807 goal := N6807.conclusion
theorem solve6806 : AffineWireTree.Solves t6806 goal := N6806.conclusion
theorem solve6805 : AffineWireTree.Solves t6805 goal := N6805.conclusion
theorem solve6804 : AffineWireTree.Solves t6804 goal := AffineWireTree.combine t6804 l6804 goal solve6805 solve6806
theorem solve6803 : AffineWireTree.Solves t6803 goal := AffineWireTree.combine t6803 l6803 goal solve6804 solve6807
theorem solve6802 : AffineWireTree.Solves t6802 goal := AffineWireTree.combine t6802 l6802 goal solve6803 solve6808
theorem solve6801 : AffineWireTree.Solves t6801 goal := AffineWireTree.combine t6801 l6801 goal solve6802 solve6811
theorem solve6800 : AffineWireTree.Solves t6800 goal := N6800.conclusion
theorem solve6799 : AffineWireTree.Solves t6799 goal := N6799.conclusion
theorem solve6798 : AffineWireTree.Solves t6798 goal := AffineWireTree.combine t6798 l6798 goal solve6799 solve6800
theorem solve6797 : AffineWireTree.Solves t6797 goal := N6797.conclusion
theorem solve6796 : AffineWireTree.Solves t6796 goal := N6796.conclusion
theorem solve6795 : AffineWireTree.Solves t6795 goal := AffineWireTree.combine t6795 l6795 goal solve6796 solve6797
theorem solve6794 : AffineWireTree.Solves t6794 goal := N6794.conclusion
theorem solve6793 : AffineWireTree.Solves t6793 goal := AffineWireTree.combine t6793 l6793 goal solve6794 solve6795
theorem solve6792 : AffineWireTree.Solves t6792 goal := AffineWireTree.combine t6792 l6792 goal solve6793 solve6798
theorem solve6791 : AffineWireTree.Solves t6791 goal := N6791.conclusion
theorem solve6790 : AffineWireTree.Solves t6790 goal := N6790.conclusion
theorem solve6789 : AffineWireTree.Solves t6789 goal := AffineWireTree.combine t6789 l6789 goal solve6790 solve6791
theorem solve6788 : AffineWireTree.Solves t6788 goal := N6788.conclusion
theorem solve6787 : AffineWireTree.Solves t6787 goal := AffineWireTree.combine t6787 l6787 goal solve6788 solve6789
theorem solve6786 : AffineWireTree.Solves t6786 goal := AffineWireTree.combine t6786 l6786 goal solve6787 solve6792
theorem solve6785 : AffineWireTree.Solves t6785 goal := AffineWireTree.combine t6785 l6785 goal solve6786 solve6801
theorem solve6784 : AffineWireTree.Solves t6784 goal := AffineWireTree.combine t6784 l6784 goal solve6785 solve6814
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
    have v6681 : Valid t6681 x := by
      refine push_valid 38 t6680 ⟨l6680, false⟩ x v6680 ?_
      change 0 ≤ evalLinear l6680 x
      rw [e6680]
      exact hpos 3207 (by decide)
    have e6681 : evalLinear l6681 x = signedMass w 5835 := eval_mask w 5835 l6681 (by decide +kernel)
    have v6682 : Valid t6682 x := by
      refine push_valid 38 t6681 ⟨l6681, false⟩ x v6681 ?_
      change 0 ≤ evalLinear l6681 x
      rw [e6681]
      exact hpos 5835 (by decide)
    have e6682 : evalLinear l6682 x = signedMass w 3416 := eval_mask w 3416 l6682 (by decide +kernel)
    have v6686 : Valid t6686 x := by
      refine push_valid 38 t6682 ⟨negLinear l6682, true⟩ x v6682 ?_
      change 0 < evalLinear (negLinear l6682) x
      rw [evalLinear_neg, e6682]
      exact neg_pos.mpr (hneg 3416 (by decide))
    have e6686 : evalLinear l6686 x = signedMass w 3667 := eval_mask w 3667 l6686 (by decide +kernel)
    have v6784 : Valid t6784 x := by
      refine push_valid 38 t6686 ⟨negLinear l6686, true⟩ x v6686 ?_
      change 0 < evalLinear (negLinear l6686) x
      rw [evalLinear_neg, e6686]
      exact neg_pos.mpr (hneg 3667 (by decide))
    exact solve6784 x (fun j => hw.nonneg _) (weights_mass w hw) v6784
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
