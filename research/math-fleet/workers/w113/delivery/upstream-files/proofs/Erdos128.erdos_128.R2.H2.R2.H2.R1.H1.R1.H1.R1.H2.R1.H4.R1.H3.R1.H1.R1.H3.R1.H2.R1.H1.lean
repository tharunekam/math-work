import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
def t0 := roots 4 true
def l0 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1792 := AffineClosure.negative t0 l0
def l1792 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1793 := AffineClosure.positive t1792 l1792
def l1793 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1794 := AffineClosure.positive t1793 l1793
def l1794 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1795 := AffineClosure.positive t1794 l1794
def l1795 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1871 := AffineClosure.negative t1795 l1795
def l1871 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t1959 := AffineClosure.negative t1871 l1871
def l1959 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2025 := AffineClosure.negative t1959 l1959
def l2025 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2026 := AffineClosure.positive t2025 l2025
def l2026 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2027 := AffineClosure.positive t2026 l2026
def l2027 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t2028 := AffineClosure.positive t2027 l2027
def l2028 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2029 := AffineClosure.positive t2028 l2028
def l2029 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t2030 := AffineClosure.positive t2029 l2029
def t2031 := AffineClosure.negative t2029 l2029
def t2032 := AffineClosure.negative t2028 l2028
def l2032 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t2033 := AffineClosure.positive t2032 l2032
def t2034 := AffineClosure.negative t2032 l2032
def t2035 := AffineClosure.negative t2027 l2027
def l2035 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2036 := AffineClosure.positive t2035 l2035
def l2036 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t2037 := AffineClosure.positive t2036 l2036
def l2037 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2038 := AffineClosure.positive t2037 l2037
def t2039 := AffineClosure.negative t2037 l2037
def t2040 := AffineClosure.negative t2036 l2036
def l2040 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t2041 := AffineClosure.positive t2040 l2040
def t2042 := AffineClosure.negative t2040 l2040
def l2042 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t2043 := AffineClosure.positive t2042 l2042
def l2043 : Linear 13 := ![-1,-1,1,-1,1,1,1,-1,1,-1,-1,-1,-1]
def t2044 := AffineClosure.positive t2043 l2043
def t2045 := AffineClosure.negative t2043 l2043
def l2045 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,1,-1,-1,-1]
def t2046 := AffineClosure.positive t2045 l2045
def l2046 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t2047 := AffineClosure.positive t2046 l2046
def t2048 := AffineClosure.negative t2046 l2046
def t2049 := AffineClosure.negative t2045 l2045
def t2050 := AffineClosure.negative t2042 l2042
def l2050 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t2051 := AffineClosure.positive t2050 l2050
def t2052 := AffineClosure.negative t2050 l2050
def l2052 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,-1,-1,1]
def t2053 := AffineClosure.positive t2052 l2052
def l2053 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t2054 := AffineClosure.positive t2053 l2053
def t2055 := AffineClosure.negative t2053 l2053
def t2056 := AffineClosure.negative t2052 l2052
def l2056 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t2057 := AffineClosure.positive t2056 l2056
def t2058 := AffineClosure.negative t2056 l2056
def t2059 := AffineClosure.negative t2035 l2035
def l2059 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t2060 := AffineClosure.positive t2059 l2059
def l2060 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2061 := AffineClosure.positive t2060 l2060
def t2062 := AffineClosure.negative t2060 l2060
def t2063 := AffineClosure.negative t2059 l2059
def l2063 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,1,-1,1]
def t2064 := AffineClosure.positive t2063 l2063
def l2064 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2065 := AffineClosure.positive t2064 l2064
def l2065 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2066 := AffineClosure.positive t2065 l2065
def l2066 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t2067 := AffineClosure.positive t2066 l2066
def t2068 := AffineClosure.negative t2066 l2066
def t2069 := AffineClosure.negative t2065 l2065
def t2070 := AffineClosure.negative t2064 l2064
def t2071 := AffineClosure.negative t2063 l2063
def l2071 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2072 := AffineClosure.positive t2071 l2071
def t2073 := AffineClosure.negative t2071 l2071
end W113Vega13.C04

namespace W113Vega13.C04.N2030
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2030
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2030.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,91727,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x22ee4,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x1f0b1,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013202]⟩,⟨2,0x1f2ae,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1340201370132012c06]⟩,⟨2,53865,0x100100111200,[.raw 2 0x37df57f 10 0x1370201330132012e06]⟩,⟨2,404,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370134013206012c02]⟩,⟨2,73725,0x200100111100,[.raw 2 0x3fdf55f 10 0x1370201340132012c06]⟩,⟨2,13555,0x1012010000111,[.raw 2 0x1df7fd5 10 0x12e0201370132012c06]⟩,⟨2,0x1fa67,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1370132012e06012c02]⟩,⟨2,2897,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1350131012f06012802]⟩,⟨2,99486,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,0x2166a,0x1010010201110,[.raw 2 0x1df7f57 10 0x135020131012f012806]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2030.length) := [(7560,0,0),(14612,0,1),(14208,0,2),(15207,0,3),(15830,0,4),(15376,0,5),(14707,0,6),(14960,0,7),(14973,0,8),(14951,0,9),(15475,0,10),(15104,0,11),(14515,0,12),(8889,1,1),(16234,1,2),(14611,1,3),(14022,1,4),(15550,1,5),(13789,1,6),(13960,1,7),(14341,1,8),(14393,1,9),(14413,1,10),(14308,1,11),(14447,1,12),(8814,2,2),(14577,2,3),(13432,2,4),(14061,2,5),(14344,2,6),(15664,2,7),(15332,2,8),(13540,2,9),(14767,2,10),(14658,2,11),(14713,2,12),(0x5825d,3,3),(15337,3,4),(14833,3,5),(14876,3,6),(15199,3,7),(15161,3,8),(14803,3,9),(15164,3,10),(15117,3,11),(14944,3,12),(0x2adf6d,3,34),(0x213446,3,36),(0x190769,3,47),(0x1b30a5,3,50),(25962,3,52),(0x10bf60,3,53),(0x35df8,3,55),(7308,4,4),(15585,4,5),(15194,4,6),(13858,4,7),(14979,4,8),(15867,4,9),(14585,4,10),(15892,4,11),(16201,4,12),(0x1a2a85,4,36),(0x98234,4,44),(0x7c490,4,49),(0x1f678f,4,53),(7073,5,5),(15121,5,6),(14814,5,7),(14837,5,8),(15472,5,9),(15122,5,10),(15195,5,11),(14769,5,12),(8222,6,6),(15297,6,7),(14611,6,8),(16226,6,9),(14569,6,10),(14372,6,11),(15490,6,12),(7105,7,7),(15044,7,8),(15118,7,9),(0x22af33,7,10),(15946,7,11),(15791,7,12),(0xc62bc,7,36),(7625,8,8),(14348,8,9),(15380,8,10),(15571,8,11),(14771,8,12),(8222,9,9),(14650,9,10),(14033,9,11),(15165,9,12),(7429,10,10),(15671,10,11),(15656,10,12),(0x2afa18,10,44),(0x286675,10,54),(0x947f2,10,55),(7431,11,11),(14515,11,12),(6961,12,12),(0x292f0,12,43),(12132,13,28),(0x2cddc,13,40),(0x58b6f,13,46),(62563,18,47),(60228,22,24),(0x5eb9d,24,36),(245,24,39),(4883,24,43),(63494,24,46),(70508,24,50),(0x2d468,24,53),(0x95884,25,36),(0x7152c,25,46),(0x4fe92,29,35),(60135,29,40),(73626,29,48),(0x2e1d0,29,55),(0x231c9,32,34),(26143,32,49),(0x5de8c,32,54),(0x27609,32,55),(27350,33,54),(0x2e383,34,40),(0xc6c91,34,45),(0x1af660,36,40),(0x1391c1,36,44),(0x12f99a,36,53),(0x91765,36,54),(688,38,43),(2991,39,43),(0xa87ee,40,44),(0x6118e,40,49),(0xd947a,40,53),(0x56b8f,40,54),(252,43,43),(39550,43,47),(69668,43,49),(31196,43,50),(34689,43,54),(0x2bba6,45,47),(0x1aca1b,45,50),(0xba641,45,54),(92456,45,55),(0x1aa3d,46,47),(0x408bf,46,50),(0xeafd8,46,53),(0x17ebb1,46,54),(0x60fb3,47,47),(0x35490,49,51),(0x23bb3,50,50),(0x1875e6,51,53),(0x522ec,51,54),(0xcdfaf,52,52),(0x3dac9,52,55),(0x7891c,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(390,![11,-2,6,4,-40,4,-1,-38,-1,9,-22,26,34]),(249,![23,35,-32,5,18,18,-40,-25,0,-13,10,12,-11]),(660,![30,11,-26,-14,-1,-25,-4,32,29,-9,-19,-17,40]),(69815,![0,1,-3,0,1,1,3,-1,-2,4,-1,-2,0]),(1016,![0,8,-31,-5,12,10,26,-11,-21,40,-12,-19,4]),(1360,![1,-26,-6,4,1,40,-7,6,4,-10,-4,-13,11])]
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
theorem conclusion : AffineWireTree.Solves t2030 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2030

namespace W113Vega13.C04.N2031
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2031
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2031.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x34a93,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x2a7ac,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x2709a,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013202]⟩,⟨2,91448,0x100102111100,[.raw 2 0x37df55f 11 0x1930012b01261907013702]⟩,⟨2,13312,0x1011012000011,[.raw 2 0x1d77ff5 11 0x137021930012b01261907]⟩,⟨2,65421,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,89143,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,0x2b779,0x1010010201110,[.raw 2 0x1df7f57 10 0x135020131012f012806]⟩,⟨2,13042,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2031.length) := [(1153,0,0),(2985,0,1),(5049,0,2),(2570,0,3),(3509,0,4),(3271,0,5),(2896,0,6),(2873,0,7),(2306,0,8),(3576,0,9),(3656,0,10),(3827,0,11),(2662,0,12),(2004,1,1),(6236,1,2),(1517,1,3),(3236,1,4),(2546,1,5),(2127,1,6),(2004,1,7),(927,1,8),(3149,1,9),(4141,1,10),(4852,1,11),(2115,1,12),(1190,2,2),(3095,2,3),(2000,2,4),(2297,2,5),(2923,2,6),(3066,2,7),(3531,2,8),(1707,2,9),(2595,2,10),(2129,2,11),(4035,2,12),(1713,3,3),(3772,3,4),(4211,3,5),(3403,3,6),(3764,3,7),(3363,3,8),(4043,3,9),(3841,3,10),(3591,3,11),(2519,3,12),(0x10b1b5,3,13),(0x3e0a9,3,15),(0x2bc34f,3,34),(0x37154d,3,36),(0xac1f7,3,47),(0x3cb66,3,49),(0x6f42c,3,53),(1368,4,4),(3821,4,5),(3275,4,6),(3638,4,7),(4477,4,8),(3193,4,9),(2675,4,10),(2771,4,11),(3231,4,12),(0xda55b,4,49),(0xf6b48,4,54),(1355,5,5),(3968,5,6),(2872,5,7),(3824,5,8),(3841,5,9),(2462,5,10),(3506,5,11),(4243,5,12),(1570,6,6),(3259,6,7),(3684,6,8),(3874,6,9),(3157,6,10),(3790,6,11),(2776,6,12),(927,7,7),(3567,7,8),(4621,7,9),(2014,7,10),(4762,7,11),(3801,7,12),(1448,8,8),(4398,8,9),(3824,8,10),(3830,8,11),(2966,8,12),(1337,9,9),(3499,9,10),(1975,9,11),(3390,9,12),(739,10,10),(3555,10,11),(4479,10,12),(0x59aaf,10,24),(0xc3b8f,10,52),(0x111c14,10,54),(349,11,11),(3989,11,12),(999,12,12),(50593,12,43),(22323,13,32),(0x4fe68,13,46),(0x54cb8,13,55),(3934,24,24),(13462,24,32),(0xb9c7c,24,36),(46130,24,40),(0x37e53,24,45),(0x3ab33,24,50),(0x42119,24,53),(0x35be5,24,55),(2635,25,32),(0x8d83a,25,46),(0x1f672,25,55),(64558,26,49),(0x3ece1,29,47),(0x1f1ad,29,48),(1566,32,34),(0x53c8a,32,35),(0x6161a,32,44),(0x25db2,32,48),(0x3e803,32,52),(0xe0f01,32,54),(0x19a48,34,45),(6721,34,48),(0xe0a4b,34,51),(0x20b963,35,45),(0x9ea2b,35,46),(0x749a3,35,51),(0x1b38f4,35,54),(0x354e0,36,40),(92031,36,43),(4990,38,43),(1259,39,43),(0x6e4f5,40,47),(0xf5049,40,53),(0xe48cf,40,54),(0x22ad7,43,47),(75507,43,49),(15098,43,52),(97977,43,53),(41526,43,54),(21507,43,55),(0x13c73f,45,47),(0x3bd7a,45,49),(0xc8ce3,45,54),(0x3e0306,46,54),(0x723ed,48,49),(0xd0803,48,50),(0x38e29,48,53),(0x1c2f3,49,51),(0x52a4e,49,52),(26048,49,54),(69585,51,52),(3497,51,53),(0xf9c17,51,54),(0x2aad8,52,52),(0x437a7,52,55),(0x89aaf,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(672,![23,36,-40,17,-22,-1,3,9,32,-19,-28,-34,19]),(28687,![0,0,1,1,0,-2,-1,-4,0,2,-3,4,2]),(1491,![0,4,-6,-6,-1,22,5,40,3,-19,33,-37,-16]),(21642,![0,0,1,0,1,1,-2,0,-2,0,3,4,-3]),(25320,![3,1,0,-4,-1,-3,2,1,-3,0,1,0,3]),(644,![4,16,-16,2,-19,-6,-11,-40,24,22,-31,4,8]),(377,![6,18,-9,18,20,-31,27,1,-7,-7,-5,-27,40]),(730,![17,-11,-1,-40,-3,0,-11,13,20,-11,-7,-11,23]),(271,![4,40,40,-25,-15,-23,-16,-20,-31,-18,10,16,4]),(610,![30,11,-31,14,-15,-26,11,6,34,-40,29,39,-14])]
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
theorem conclusion : AffineWireTree.Solves t2031 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2031

namespace W113Vega13.C04.N2033
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2033
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2033.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,38612,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013202]⟩,⟨2,0x58f2a,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,80758,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,99963,0x111012000011,[.raw 2 0x3577ff5 15 0x12c021936012b012632243203190b]⟩,⟨2,8331,0x111012001011,[.raw 2 0x3577f75 15 0x12c0203041936012b012632241909]⟩,⟨2,91042,0x1000010101120,[.raw 2 0x1ff775f 24 0x137020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x1e950,0x1000010201110,[.raw 2 0x1ff7f57 26 0x1370237361e31012a01290a20161d201c0a1b0a1a0a0f018715]⟩,⟨2,0x1cdb9,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,73499,0x1000100111120,[.raw 2 0x1fdf55f 31 0x5d53703903202f72d102b01290a2102a21d0a1a0a1001960f068715012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2033.length) := [(19936,0,0),(42990,0,1),(44016,0,2),(41911,0,3),(41235,0,4),(43097,0,5),(39785,0,6),(42610,0,7),(40516,0,8),(40482,0,9),(40534,0,10),(40360,0,11),(42818,0,12),(20884,1,1),(40922,1,2),(41629,1,3),(41919,1,4),(40319,1,5),(43393,1,6),(40538,1,7),(42784,1,8),(42860,1,9),(43076,1,10),(43228,1,11),(40452,1,12),(19401,2,2),(41734,2,3),(41780,2,4),(40949,2,5),(43729,2,6),(41006,2,7),(43565,2,8),(43635,2,9),(43036,2,10),(42768,2,11),(40824,2,12),(20882,3,3),(42055,3,4),(41757,3,5),(41766,3,6),(41789,3,7),(41795,3,8),(41810,3,9),(41783,3,10),(41775,3,11),(41777,3,12),(0x8c6d9,3,13),(0xc5d6a,3,15),(0x12b086,3,29),(0x43c36,3,33),(0x2a5d10,3,36),(83672,3,43),(0x229fb,3,45),(98070,3,46),(0x24d573,3,47),(0x2f7472,3,50),(0x2c7291,3,53),(20194,4,4),(43675,4,5),(40974,4,6),(43934,4,7),(40442,4,8),(40364,4,9),(40719,4,10),(40823,4,11),(43784,4,12),(0xb4b83,4,49),(0xfbdf7,4,50),(20247,5,5),(42698,5,6),(39835,5,7),(42858,5,8),(42864,5,9),(43895,5,10),(43553,5,11),(39865,5,12),(20148,6,6),(43033,6,7),(40933,6,8),(40909,6,9),(39559,6,10),(39813,6,11),(43213,6,12),(19978,7,7),(43526,7,8),(43544,7,9),(0xbc05a,7,10),(43032,7,11),(40038,7,12),(0xe2615,7,36),(0xe4874,7,46),(19812,8,8),(39622,8,9),(40754,8,10),(41418,8,11),(43511,8,12),(19790,9,9),(40732,9,10),(41390,9,11),(43471,9,12),(20124,10,10),(39496,10,11),(43038,10,12),(0xa0fc0,10,24),(0xbeb23,10,44),(0x12676b,10,48),(0xc7455,10,49),(0x2ac373,10,51),(19462,11,11),(43162,11,12),(20017,12,12),(0x1977c,12,43),(0x14f625,12,45),(0x361706,12,54),(9808,13,31),(0x6017a,13,36),(0x20c4d,13,40),(0xdfcf1,13,46),(64194,13,49),(0x27cd9,13,54),(1976,15,43),(0x36518,15,54),(0x69240,20,36),(0x83ba4,23,36),(24395,24,24),(28943,24,29),(0x124cd1,24,36),(9997,24,43),(0xd1175,24,46),(0x25274,24,50),(0x8da91,24,53),(0x30b1d,24,54),(0x20d219,29,36),(18176,29,38),(60870,29,43),(28931,29,45),(0x130e49,29,54),(0x4ec09,31,53),(0x31643,31,55),(0x57863,32,49),(0x90fac,32,52),(0x755f3,32,55),(0x53bb3,33,49),(0x31ad9,34,46),(0x994b3,36,36),(0x1abbb2,36,44),(0x1c79d4,36,46),(0x39330,36,52),(0x1fd501,36,55),(4100,38,43),(12671,38,54),(3605,39,43),(17306,39,54),(84812,40,53),(0x166514,40,55),(40363,43,47),(0x2b97e,43,52),(45443,43,55),(0x4c19f,44,44),(0x245fa9,44,46),(17580,44,51),(0xe2e0e,45,52),(0x1a8dd4,46,55),(7463,47,50),(0x4aa2c,49,53),(0x6238d,50,54),(0x1ae333,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(70178,![1,0,0,0,-3,0,-2,-4,1,1,-2,3,2]),(327,![17,-7,-4,0,1,40,-38,-20,-11,-11,36,-5,-19]),(722,![28,-10,-40,0,-23,18,14,24,-1,-1,-3,-6,17]),(278,![4,-6,13,0,-9,-9,17,9,-31,-31,21,40,6]),(1163,![37,-37,-39,0,37,-38,39,-38,38,38,40,39,-40])]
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
theorem conclusion : AffineWireTree.Solves t2033 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2033

namespace W113Vega13.C04.N2034
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2034
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2034.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x25248,0x111012000011,[.raw 2 0x3577ff5 15 0x12c021936012b012632243203190b]⟩,⟨2,0x4c441,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x2b474,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,44256,0x1000102110100,[.raw 2 0x1fdf5df 15 0x1936012b012632241909012c020304]⟩,⟨2,9201,0x1000102111100,[.raw 2 0x1fdf55f 15 0x1936012b012632243203190b012c02]⟩,⟨2,63615,0x110110200110,[.raw 2 0x35d7fd7 29 0x2ac310b2b062901fa223c1e3c1d0a1a3c1001fa0704bf130136020304]⟩,⟨2,61710,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013202]⟩,⟨2,7117,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,3783,0x1010010201110,[.raw 2 0x1df7f57 27 0x135020a3723362d312830282c022b0e1d021c0419101814125a17]⟩,⟨2,0x29250,0x1020010101110,[.raw 2 0x1ff7757 6 0x13502013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2034.length) := [(3318,0,0),(6644,0,1),(6646,0,2),(6778,0,3),(7148,0,4),(6528,0,5),(7177,0,6),(7160,0,7),(6982,0,8),(6914,0,9),(6908,0,10),(6443,0,11),(6553,0,12),(4295,1,1),(7776,1,2),(6649,1,3),(6176,1,4),(5900,1,5),(6257,1,6),(5894,1,7),(7051,1,8),(6983,1,9),(5668,1,10),(6147,1,11),(7455,1,12),(3416,2,2),(6908,2,3),(5172,2,4),(7644,2,5),(6782,2,6),(7395,2,7),(6258,2,8),(6233,2,9),(7505,2,10),(6806,2,11),(6034,2,12),(3364,3,3),(7060,3,4),(6749,3,5),(6758,3,6),(6739,3,7),(6744,3,8),(6756,3,9),(6746,3,10),(6775,3,11),(6762,3,12),(0x142fb3,3,13),(23711,3,23),(0x74a78,3,24),(0x33885,3,37),(0x1964c,3,39),(0xaedb5,3,46),(0x17e7b9,3,47),(0x1d6a9,3,50),(0x1263d3,3,52),(0x484c5,3,55),(3399,4,4),(7429,4,5),(7801,4,6),(7649,4,7),(7028,4,8),(7005,4,9),(7063,4,10),(6168,4,11),(6680,4,12),(0x2cce4,4,49),(0x33da0,4,50),(3224,5,5),(6267,5,6),(6171,5,7),(6587,5,8),(6609,5,9),(7379,5,10),(8490,5,11),(6163,5,12),(3170,6,6),(5472,6,7),(7191,6,8),(7220,6,9),(5483,6,10),(6720,6,11),(8488,6,12),(2497,7,7),(7056,7,8),(7055,7,9),(0x5e879,7,10),(8362,7,11),(7963,7,12),(0x16a51d,7,36),(0x371547,7,46),(0x434b5,7,54),(0x3be798,7,55),(3571,8,8),(7173,8,9),(6171,8,10),(5695,8,11),(7197,8,12),(3600,9,9),(6227,9,10),(5753,9,11),(7230,9,12),(3495,10,10),(8121,10,11),(7636,10,12),(0x3d632,10,48),(0x77bb0,10,52),(3205,11,11),(6433,11,12),(0x42a85d,11,36),(2431,11,43),(2075,12,12),(0x48719,12,43),(5342,13,43),(0xc37f8,13,46),(0x61953,13,49),(16066,13,54),(2350,14,43),(72145,15,36),(31355,15,54),(0x387a1,16,54),(0x1c37d,18,36),(14429,20,43),(0x211a5,22,36),(12015,24,32),(19432,24,43),(0x1f7f1,24,46),(0x225ab,24,50),(0x100841,24,53),(0xa260f,24,54),(63,25,50),(0x194c8,26,36),(0xe39ee,28,36),(31858,29,31),(19529,29,43),(0x22d39,29,44),(42433,29,49),(0x6a429,31,34),(72404,31,53),(13548,32,43),(0x3a979,32,52),(19137,34,38),(16736,34,39),(84862,36,38),(0x149ce4,36,52),(0x2164f,36,55),(609,38,43),(4082,39,43),(36533,39,54),(0x395c0,40,52),(39990,43,47),(70211,43,49),(0x271ec,43,52),(0x18a38,44,53),(0x1b2e3,46,47),(0x37be4,46,48),(0x24aba9,47,54),(0x12fc8a,48,53),(38835,49,54),(0x55dd7,50,52),(0x1a572b,51,53),(85160,52,55),(0x2a738,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1013,![14,-12,8,0,-1,3,-39,-38,-2,-2,-12,25,40]),(17875,![1,2,-2,0,0,0,0,1,1,1,-4,-4,4]),(1249,![10,19,-19,0,-5,-3,3,14,10,10,-36,-40,37]),(318,![5,19,-21,0,-29,21,22,23,-11,-11,25,-9,-40]),(841,![8,16,-13,0,-21,8,-22,30,8,8,-8,-39,40]),(569,![12,26,-27,0,15,-33,40,-16,23,23,-28,-25,-13]),(249,![21,-1,-3,0,-7,14,-18,-40,-6,-6,-23,25,25]),(641,![5,-3,1,0,-23,30,-4,2,-27,-27,40,30,-33]),(2935,![3,2,-2,0,18,-33,21,-28,13,13,-2,34,-40])]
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
theorem conclusion : AffineWireTree.Solves t2034 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2034

namespace W113Vega13.C04.N2038
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2038
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2038.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3fa62,0x201001010011,[.raw 2 0x3f7ddf5 12 0x13802013601320131020c08]⟩,⟨2,40297,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f0201360132013106]⟩,⟨2,0x1d099,0x102001010011,[.raw 2 0x37fddf5 12 0x13802013602320131012e08]⟩,⟨2,0x1a2d5,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,5887,0x102001011011,[.raw 2 0x37fdd75 14 0x138013601320601320131012e06]⟩,⟨2,98773,0x1210110101100,[.raw 2 0x1dd775f 12 0x13601320131020c08013802]⟩,⟨2,43520,0x210110101100,[.raw 2 0x3dd775f 10 0x1360132013106012f02]⟩,⟨2,55777,0x110001001211,[.raw 2 0x35fdf75 31 0x1370136013206193519323231192e192d022b012901260a191e180a0d6417]⟩,⟨2,35761,0x210010001111,[.raw 2 0x3df7f55 10 0x1360201320131012f06]⟩,⟨2,71707,0x110010200111,[.raw 2 0x35f7fd5 28 0x553755366e311930012b032932234622141a0e190a1601c317013202]⟩,⟨2,31314,0x112010000111,[.raw 2 0x35f7fd5 15 0x13801360131012e0209020b013202]⟩,⟨2,70752,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013202]⟩,⟨2,36386,0x110010001112,[.raw 2 0x35f7f57 14 0x1360201350132012e022402230a]⟩,⟨2,22963,0x111011000012,[.raw 2 0x3575ff7 6 0x12c02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2038.length) := [(11448,0,0),(24186,0,1),(23340,0,2),(23033,0,3),(22460,0,4),(23196,0,5),(22507,0,6),(22502,0,7),(23315,0,8),(23245,0,9),(22922,0,10),(23395,0,11),(22978,0,12),(11844,1,1),(21558,1,2),(22983,1,3),(23012,1,4),(23427,1,5),(21623,1,6),(21614,1,7),(23919,1,8),(23892,1,9),(22972,1,10),(23985,1,11),(22958,1,12),(11945,2,2),(22975,2,3),(24639,2,4),(22542,2,5),(24282,2,6),(24318,2,7),(22275,2,8),(22309,2,9),(23337,2,10),(22127,2,11),(23038,2,12),(11662,3,3),(23006,3,4),(23146,3,5),(23173,3,6),(23199,3,7),(23158,3,8),(23171,3,9),(23202,3,10),(23232,3,11),(23167,3,12),(16137,3,41),(0x32fbb,3,43),(0x3e11b,3,55),(11626,4,4),(22765,4,5),(24037,4,6),(24088,4,7),(22368,4,8),(22347,4,9),(23016,4,10),(22351,4,11),(23054,4,12),(11626,5,5),(22653,5,6),(22564,5,7),(23531,5,8),(23573,5,9),(23286,5,10),(23564,5,11),(23151,5,12),(12269,6,6),(24573,6,7),(22442,6,8),(22529,6,9),(23794,6,10),(22285,6,11),(23237,6,12),(12250,7,7),(22467,7,8),(22536,7,9),(23809,7,10),(22246,7,11),(23204,7,12),(11798,8,8),(23575,8,9),(22779,8,10),(23689,8,11),(23234,8,12),(11789,9,9),(22765,9,10),(23699,9,11),(23254,9,12),(11390,10,10),(22872,10,11),(23305,10,12),(0x17c050,10,23),(0x695a0,10,24),(74280,10,38),(0x153ff5,10,46),(0x566acc,10,49),(0x2ebb30,10,53),(0x40a5a4,10,54),(0x3d8b63,10,55),(11928,11,11),(23162,11,12),(11592,12,12),(49955,12,43),(0x217f0,13,40),(0xb717f,13,46),(0x27299,13,49),(0x69b6a,13,50),(0x4374f,13,54),(0x46502,13,55),(39839,15,24),(0x5bafc,15,54),(0x357d9,16,40),(0x119c7f,16,55),(0x187fb,18,35),(0x70774,18,36),(96527,19,50),(0x34ced,20,50),(0x902c8,21,50),(0x3a02f,22,25),(0x69cd5,22,36),(0x50d51,22,44),(0x69d7a,22,54),(0xfaf67,23,36),(184,23,43),(0xb811b,24,35),(8668,25,39),(0x7a5e0,25,49),(0x1eeed,25,50),(70656,26,50),(25500,29,44),(0x32a02,29,50),(0x32de4,30,54),(5497,32,38),(41110,32,49),(0x1b0fb,32,50),(0x38885,32,54),(0xec986,34,53),(0x103648,35,36),(39027,35,39),(0x23ad2,35,48),(0x76a66,35,49),(0x1ed23a,35,52),(22374,35,53),(0xf44a2,35,55),(0x1996b,36,39),(0xe8c26,36,46),(0x29e040,36,49),(0x262a12,36,52),(32526,36,53),(0x130131,36,55),(3340,37,43),(2591,39,43),(0xedce7,40,44),(37551,42,54),(0x21c21,43,46),(0x21037,43,49),(63095,43,50),(47860,43,53),(20759,43,55),(0x1ba34,44,44),(0x557d5,44,46),(0x32e2f,49,56),(0x181865,53,56),(0x3a0fdc,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(599,![14,37,-36,0,-27,14,-40,-40,23,22,-11,27,-1]),(57070,![1,1,-2,0,-2,1,2,1,2,2,2,-4,-4]),(266,![0,21,-2,0,-19,16,16,17,-12,-16,-40,-4,7]),(0x1b63b,![0,1,0,0,0,-2,0,1,-2,4,-1,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t2038 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2038

namespace W113Vega13.C04.N2039
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2039
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2039.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xba367c12483900a179c,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013802]⟩,⟨2,0x566d572f5073c1268d4,0x1010210101100,[.raw 2 0x1df775f 31 0x138027d3601fa3564321930192f062b0127461d32190a180a17321002ac19]⟩,⟨2,0x49296db37b172c49834,0x101201010011,[.raw 2 0x377ddf5 31 0x7d3601fa3564321930192f062b0127461d32190a180a17321002ac19013802]⟩,⟨2,0x62b008cacf263fe737c,0x210110101100,[.raw 2 0x3dd775f 10 0x1360132013106012f02]⟩,⟨2,0x35c7010ed4e1f7b2060,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x5c4e67aa0f242223070,0x110001000211,[.raw 2 0x35fdff5 24 0x13702012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x3055d3fdb509702d768,0x1010210101110,[.raw 2 0x1df7757 23 0x373819361932012b02210a1d0c1902140c103c13013502]⟩,⟨2,0x12da804969c942476d6,0x110010001211,[.raw 2 0x35f7f75 29 0x13602643764350293327d31642e642d082b0129072628190a0d01fa17]⟩,⟨2,0x29be146906ecf1f21b2,0x210010001111,[.raw 2 0x3df7f55 10 0x1360201320131012f06]⟩,⟨2,0x17f77c8d5b0be07b678,0x110002000111,[.raw 2 0x35fffd5 8 0x137020132020704]⟩,⟨2,0x44f02aa12cffedfa94,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013202]⟩,⟨2,0x2b5850dd9c98cdf22ec,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2039.length) := [(0x130cc860fefcbbe66cc0,3,13),(0x35e3ab54de69d7b3c66,3,39),(0x15c672acb571c7a2a0,3,41),(0x226165d74a56d071e120,4,24),(0x40a6f0d076bdcc230ad8,10,24),(0x4fa82aa6c05c86ffd40,13,24),(0x13e77dd93f678ff1a08,13,25),(0x3681af12638215a76b0,13,32),(0xde2bbc5170c4d996646,13,54),(0x2ac99fc90613a2fb750c,13,55),(0x16d7657a4c8b01bc2180,14,50),(0x147e0f747d02fdea2c,17,43),(0x3465bf84ace4695fc20,18,34),(0xbbf4bd26bf303a39f30,18,36),(0x11bdd47dd39b53a77f4,18,43),(0x5740b1d3b3e7a6ada84,18,48),(0x3326fdbb7082fb75d80,19,50),(0x15e1ddc43263b21df330,21,54),(0x6a9b70eed2357ace670,22,36),(0x19c381c56c38a91fa0,22,43),(0x4b035230c1feb09eb0,22,44),(0x2d01666b0e1ddddb0534,23,35),(0x15444c38b77245f3f8e8,23,50),(0xa35e53d3462d993f620,24,35),(0xaf72cce48aabedc72e8,24,50),(0xc83a37f0ca84d90d9a4,24,56),(0x3f07049793c4dd9750,25,25),(0x19a258e4c5feef1c29bc,25,35),(0x5f4b85789bc792393c,25,38),(0x4742b791c9b77cb204,25,39),(0x17864f93e4486056a7f8,25,44),(0x2edf78a59c548c4960c,25,46),(0x170531e0fbcafbcdbf2c,25,56),(0x9984d931bbf66e0bdc,28,43),(0x89d642195586f82836c,28,54),(0xaf02e62db6e81393e40,29,40),(0x27a11df52507208f8e78,29,44),(0xb777c3333d6057d4c40,29,46),(0x2d94695eabfc80ff8e64,29,50),(0x229126988adaa98b90f8,29,53),(0x2d7df28fead12cd9cb8,29,54),(0x13e1272c111eb09132c8,29,55),(0x19cb0c67334db9a42b0c,29,56),(0xe88a784b7a5dfbd2a04,30,55),(0xcac77cb0e847473cc26,31,54),(0x4bb7fe0461f83bc2358,32,32),(0x2ea787b9204e03bf44,32,38),(0x960eb124a8a4dc927d0,32,53),(0x6cb61349220d9dd32e2,33,54),(0x22ec70470892d8a3bfd0,34,36),(0x24049a721439e478fac,34,43),(0x4cc4306e75d0b6cc688c,34,48),(0x9a70a1d6dd3423b5c08,34,53),(0x5341ed7d98645732c68,35,39),(0x174c15ddb0132ef9568,35,43),(0x624689e8dc9c8aceeae,35,47),(0x184a936d7ef057f3659a,35,52),(0x8227e4a2dc01072d8672,35,53),(0x1f8c51952230454f6bc,36,39),(0x1bb4191a313eae3d240,36,42),(0x216c3730dafe3d836b0,38,54),(0x95f6dbe34bb927b0e,39,40),(0x18c4534017aef8df38,39,43),(0x5480ad9d6ba33ee174,39,45),(0x1810d6ce6a7ad27e9d9,39,50),(0xe165718086d7cea92de,40,44),(0x10f2f4c647720b3b163,41,54),(0x1ec7e4a62f742a90c4,42,43),(0x2070874168f1696130,43,43),(0x2dd036767d81081bba,43,47),(0x1492cdbfd7b100153d4,43,53),(0x10e6fd8534bf7e81f5a,44,55),(0x31467841e496e570aec6,47,47),(0x24306403ffa64e6d1784,47,48),(0x14c24b6dacc87f1531da,47,50),(0xdd1f7467f1f49a4b37a,47,53),(0x34546d3bae9d5eafd2e2,47,55),(0x208fa198d0f3d8f08b10,48,48),(0x1d15767a2ef5fa3150be,48,55),(0x1cb86a4b30e64c82b6ec,50,53)]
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
theorem conclusion : AffineWireTree.Solves t2039 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2039

namespace W113Vega13.C04.N2041
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2041.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x97a95163a1f8ec564ab4,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x44a0fc6b350e5d4a776e,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013202]⟩,⟨2,0x3bdde861aa167d62937c,0x1210010000111,[.raw 2 0x1df7fd5 23 0x1340219381937193519321930192c012b012632233213]⟩,⟨2,0x529a8cd3933b7bb820bc,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x71e91e45462d9616d898,0x110021000111,[.raw 2 0x35fdfd5 6 0x13302013702]⟩,⟨2,0x1867e39aff9d82379e110,0x110200001110,[.raw 2 0x35fff57 36 0x1380202ac35193301963101962e01af2d082b0f290d2601fa246e19028e173c1507b619]⟩,⟨2,0x80e5ff6c834158efc618,0x110100001120,[.raw 2 0x35dff5f 24 0x1380203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x5079f59ae83f6fcf6c86,0x1110010000121,[.raw 2 0x15f7fdd 27 0x1340255382d372d32282c022b2d281020021e021c2219020d5a17]⟩,⟨2,0xafdf2f6b94264fca8daa,0x1002100111100,[.raw 2 0x1fdf55f 30 0x4b3832356432192f4b2e322d012b0126642332220a20281801af19012c02]⟩,⟨2,0x7a82f7d8404279e2f580,0x210100001110,[.raw 2 0x3ddff57 29 0x13802193719366435643419300127042601962328190a170a12019617]⟩,⟨2,0x9943fb7c490b9b09814e,0x1012010000111,[.raw 2 0x1df7fd5 23 0x12e0219381937193519321930192c012b012632233213]⟩,⟨2,0x2fc7b349aae2fd91ab70,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x32a12743b3bc78aafcd6,0x210110101100,[.raw 2 0x3dd775f 10 0x1360132013106012f02]⟩,⟨2,0x3f049bfaff78eec8749a,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0xc9077fb44b5ca588fe62,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f0201360132013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2041.length) := [(0x554f21435ab6da425670c,10,26),(0x38841df170e259ae859f4,10,27),(0x3a61022763d9226810b8,10,28),(0x355f04208f7cb51512824,10,31),(0x6620d4a3eb8bae15abd8,10,41),(0x6b1e88e37a17fef80a08,13,21),(0x132ce3b51b1882bab239c,13,32),(0x8468484a6fecef09e734,13,35),(0x2c81d9e885dd4cf5630d6,13,46),(0x6f19648150315f4aefa8,13,51),(0xdbf369eb1c53cca98024,15,32),(0x102f20ee8a0a057d0ed5c,15,45),(0x71cb528864f455e37cec,15,46),(0xb68b2e74e8759b1d43d4,15,49),(0x1136a8e8365511745e03a,15,54),(0x15b490df56231355591ca,15,56),(0x240d4a8f90ef55e4cc540,16,46),(0x919274f13ffebf78360,16,56),(0x76c6d27d3945d332831a,17,50),(0xecf00242b19f9da938ee,18,45),(0x1675538c27bc55ac804ac,18,50),(0x11a61ff36423c951844be,18,52),(0x2f24ca76d791110396df4,18,56),(0x1de6bb7cc127bc18ab0c8,19,35),(0x8350854d7af6ec911acc,19,56),(0xafae5574a9c0ec94ba4,21,25),(0x471cf6266282e96117a6,22,52),(0x370aa02316d418836ae6,23,45),(0xf1c7ea4c0b8c7a6188a4,24,36),(0x1012423ba50d91cf4430,24,38),(0x1b06297247cfa43e62a1e,24,46),(0x88c5160e9bb09e306292,24,50),(0x4fb177860e09833a680,25,43),(0x4d1260130e8bedbd3f76,25,46),(0x2020798872c49c44ef20e,25,49),(0xea6575e298ebf5b0d470,26,35),(0x15216a90340a785ce18a4,26,52),(0x1e3e4bfac53ab62f47274,28,35),(0xb9a41ee187d43bceaf40,28,54),(0x1974bc209190d0d154540,28,56),(0x28637affb1d01b1bf410,29,44),(0x72bf73c14ca537a02068,29,49),(0x17ea549e1bcd4a206ccee,29,56),(0xfaf9e296d1c782017838,30,32),(0x31ce113c8b1134ab962c,31,32),(0x126babf233966dc6e3a3e,31,49),(0x18f41312360ffb525aeea,31,52),(0x1134c2c519c0a70bfd34,32,32),(0xb80d9fc16f138570899a,32,44),(0x135b6ecac5397b4c8d68,32,54),(0xb3ac69d072790fdb6006,32,55),(0xada38b11661986b792da,33,49),(0x49e0c7e41b27ca265bea,35,39),(0x97f3162f905a1c324b0a,35,41),(0x77e9892d986f4df44e04,35,43),(0x2b7ebb51ecabb6dc795da,36,49),(0x43d0b1b24af9bc6c6d2,38,43),(0x15a1dd35c5e4cdc6b78f,38,45),(0x276b1648a1d2e31031d,39,43),(0x125d5d1cfed54315e540,39,52),(0x1a04a85648a35787f699,39,53),(0x1af0f8f3f32281c12237,41,46),(0x4ee45d01c85e22030d1f,41,53),(0xe923b835f0b8e77ea18,41,54),(0xd845dcaaa8de92f06a8,42,56),(0x3ed2bdb101db17715a2,43,43),(0xc3b4ef356ee9a8cc92c,43,46),(0x2a18de05cad314295003,43,49),(0x511596b55271c4315a07,43,50),(0x86570bf0cae7cc88f33e,43,52),(0x93906d252e609e2b8a7a,43,56),(0x232ca7fb5327342571c25,45,50),(0x30884d51c5ba8f8934206,45,55),(0x1ebe2d7904da4eb9e8d04,46,55),(0x77bd1c791911111f6d04f,47,47),(0x2673599489b10b458a35,49,54),(0x365671ceadb14c76636ac,50,53)]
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
theorem conclusion : AffineWireTree.Solves t2041 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2041

namespace W113Vega13.C04.N2044
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2044
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2044.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xa7e4669,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x48afefc,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013202]⟩,⟨2,0x76bab0c,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13a01370134020308012c02]⟩,⟨2,0x2404e2a,0x110120101100,[.raw 2 0x35df75f 10 0x1310203040139020c04]⟩,⟨2,0x12ee258,0x1101001020011,[.raw 2 0x177dff5 12 0x12f02013a01370136020a08]⟩,⟨2,0xff5307,0x102101010001,[.raw 2 0x37dddfd 19 0x135021937192e012b01273223320a3203320f]⟩,⟨2,0x3008b3f,0x1010210101110,[.raw 2 0x1df7757 21 0x1937192e012b012764243223320a32033211013502]⟩,⟨2,0x6f2f3e5,0x1012010101110,[.raw 2 0x1df7757 19 0x1937192e012b01273223320a3203320f013502]⟩,⟨2,0x1aa0ce5,0x1011010201110,[.raw 2 0x1d77f57 23 0x1937192e012b01273223320a3203320f01350224022306]⟩,⟨2,0x1f5e203,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13202013402]⟩,⟨2,0x37659d3,0x1111001020011,[.raw 2 0x157dff5 12 0x12f020a04013a0137013606]⟩,⟨2,0x72c84ef,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0x87e04f0,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,0x30448,0x100101210001,[.raw 2 0x37dddfd 23 0x13502240223061937192e012b01273223320a3203320f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2044.length) := [(78785,0,0),(0x2633d,0,1),(0x255d6,0,2),(0x25c64,0,3),(0x25c34,0,4),(0x25bc5,0,5),(0x25c55,0,6),(0x25a68,0,7),(0x25cf9,0,8),(0x25d6a,0,9),(0x2581f,0,10),(0x26357,0,11),(0x2632a,0,12),(78034,1,1),(0x2585b,1,2),(0x25cf7,1,3),(0x25b17,1,4),(0x25c82,1,5),(0x26052,1,6),(0x25c1d,1,7),(0x25fb2,1,8),(0x25eb7,1,9),(0x25c74,1,10),(0x25c44,1,11),(0x25d71,1,12),(78925,2,2),(0x25e12,2,3),(0x26314,2,4),(0x25d78,2,5),(0x25b5f,2,6),(0x25d26,2,7),(0x25b8f,2,8),(0x25b4d,2,9),(0x25ef7,2,10),(0x25a5d,2,11),(0x25c26,2,12),(0x3ff3bead,2,36),(77574,3,3),(0x25cf4,3,4),(0x25e3e,3,5),(0x25d59,3,6),(0x25efa,3,7),(0x25d98,3,8),(0x25dde,3,9),(0x25e7f,3,10),(0x25ceb,3,11),(0x25e5c,3,12),(0x515b65a,3,38),(0x144d9f1,3,43),(0x2d8cb63b,3,52),(0xc687eb75,3,54),(0xdc12dff1,3,55),(0x1175dc,3,57),(0x8fd09e8,3,58),(78309,4,4),(0x25b5e,4,5),(0x25935,4,6),(0x2592c,4,7),(0x259f0,4,8),(0x25b54,4,9),(0x25abb,4,10),(0x2630f,4,11),(0x25f1a,4,12),(77855,5,5),(0x25dea,5,6),(0x2625e,5,7),(0x25da5,5,8),(0x25d93,5,9),(0x25f40,5,10),(0x25a9c,5,11),(0x25e50,5,12),(78295,6,6),(0x25cc7,6,7),(0x2607c,6,8),(0x25fe3,6,9),(0x25fa4,6,10),(0x25bfa,6,11),(0x2560d,6,12),(78953,7,7),(0x25e53,7,8),(0x25de9,7,9),(0x262b5,7,10),(0x25585,7,11),(0x2608a,7,12),(77802,8,8),(0x25f9f,8,9),(0x25fa4,8,10),(0x25c14,8,11),(0x25aa7,8,12),(77747,9,9),(0x25f5b,9,10),(0x25c8d,9,11),(0x25b2f,9,12),(78251,10,10),(0x25842,10,11),(0x25985,10,12),(0x311aa43,10,38),(0x16604e4d1,10,54),(0x2df2af5,10,55),(78881,11,11),(0x25ee9,11,12),(79521,12,12),(0x1245de40,12,43),(0x4f67ecf9,12,55),(0x793077f,13,46),(0x13655329,13,50),(0x123104ca,13,58),(0xf143fcf,15,50),(0x223a9ec1,16,54),(0x160f2b,18,43),(0x1812f423,24,35),(0x45537a66,24,36),(0xcfca226,25,50),(0xf3fe75f,25,54),(0x161a15a7,26,50),(0x95788b2,28,36),(0x219fb0,31,43),(0x543ccb6,31,57),(0x56c17296,32,36),(0xc688ec,32,43),(0x35d5730,32,57),(0x7747265,33,36),(0x1416995,35,38),(0x91eac5f7,35,46),(0x6b6e3942,35,50),(0x36542d5a,35,53),(0xafe79a06,35,54),(0xb4877a16,35,58),(0x12ddb57,36,38),(0x358f0bf1,36,40),(0x1ceebe7,36,43),(0x1531cb4e,36,46),(0x41cdcfbe,36,53),(0x63cb5a3,36,57),(0x73233780,36,58),(0x536769,38,54),(0x1daf2a,39,43),(0x351deb,39,45),(0x1718dd2,39,46),(0xde1b97,39,54),(0x77a5d3,39,57),(0x2a4a0e6,39,58),(0x4b93d48,43,46),(0x1109ec1,43,49),(0x1653b4a,43,52),(0x1c07c4a,43,53),(0x1cbd472c,45,52),(0x22614146,45,55),(0x1502dcb4,46,52),(0x543f5047,46,55),(0x606f7b1,46,57),(0xf56fb68,47,50),(0xbac4293,50,50),(0x46eadff3,52,54),(0x1eacbaa9,52,57),(0xc80cba,53,57),(0x54ff376,54,54),(0x4982d833,54,58),(0x6aa19713,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xe5b6c2,![2,3,-2,0,-2,1,-1,-4,1,1,-1,1,-1]),(0x54e77,![12,-20,9,0,40,-15,-29,-25,-15,-9,-16,37,25]),(0x89e88,![40,29,-34,-6,-8,-16,15,-38,7,7,-25,28,1]),(0x8a7a4,![9,-22,-2,0,14,19,-40,3,-12,-12,-31,26,15]),(0x2ee8c8,![18,14,-19,3,-17,2,-14,27,6,6,7,-21,40]),(0x194be79,![1,-3,-4,-2,2,0,0,1,1,1,4,2,-1]),(0x2b910,![3,-25,11,0,7,11,28,40,-16,-16,9,-28,-5]),(0xd54c2,![26,-3,-15,0,3,12,-17,13,-14,-14,-21,10,40]),(0x880f7,![20,-6,-40,0,-3,4,9,9,8,8,10,13,-21])]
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
theorem conclusion : AffineWireTree.Solves t2044 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2044

namespace W113Vega13.C04.N2047
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2047
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2047.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0xa57bbfc6473e67ef2bb3e98,0x11011000021,[.raw 2 0x3d75ffd 32 0x13c02373a143755325f303c2f0a2d0b2b2822081d0e1308121810400f01d21b]⟩,⟨2,0x17512ae91d1c8f013070a0a,0x1101001010021,[.raw 2 0x177ddfd 32 0x12f02018c3c0f3b6e372836052b192801aa243c223220161626100a0301c319]⟩,⟨2,0x17ae81feca7c0d019315bba,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,0x4b5ea30e7c064757fe7dd72,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x2b13fe3dd838b8900a5bf3e,0x1102001010011,[.raw 2 0x17fddf5 19 0x12f020a3c0a3b0a3a052d0620021802140f0f]⟩,⟨2,0x40aee449fee4b640fdee804,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x139020c040131020304]⟩,⟨2,0x500c6e45de40227bff5ec3c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0xa47e6c74cb202d00b95d30,0x1021010011,[.raw 2 0x3f7ddf5 10 0x139020131020c020306]⟩,⟨2,0x767e3835e6cf0161b3bc47e,0x1101001010012,[.raw 2 0x177ddf7 12 0x12f02013c0131012d020308]⟩,⟨2,0x7341d031d631f383714e3c,0x100120111100,[.raw 2 0x37df55f 21 0x193719361935012b012632243223190f013c020c04]⟩,⟨2,0x151853cc2c8abfcf33f5610,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x1fc05b46696e6d245fedc66,0x100102111100,[.raw 2 0x37df55f 13 0x1930012b01261907013c020c04]⟩,⟨2,0x323a9276e9e4e771c0e6218,0x1100102111100,[.raw 2 0x17df55f 13 0x1930012b0126320c1909013c02]⟩,⟨2,0xf911cd747525be6dc66826,0x1110210001110,[.raw 2 0x15f7f57 32 0x193a012b012632241909143c0f3b14350f32142d142428230220061d02192815]⟩,⟨2,0x2390a87eb71378ef4bf10a,0x1011010201011,[.raw 2 0x1d77f75 44 0x693c01873a19375032192d012b01a0240196236e22022002192216320a01d71b1935012b012632243223190b]⟩,⟨2,0x1d51fa3699ffebc013a3414,0x100102110100,[.raw 2 0x37df5df 19 0x1935012b012632243223190b013c020c020306]⟩,⟨2,0x1211fab9f43ab9b639c4c10,0x210010001111,[.raw 2 0x3df7f55 10 0x1360201320131012f06]⟩,⟨2,0x21de70edb5080d370438d24,0x1001001210011,[.raw 2 0x1f7ddf5 21 0x193c1932192f192d012b01293223320f0131020304]⟩,⟨2,0x6fd3e726ba331837e62b1e,0x110020001111,[.raw 2 0x35fff55 23 0x13602193c1938193719321931192f012b012632243213]⟩,⟨2,0x4fb0712244a5f397e7839b4,0x110010001121,[.raw 2 0x35f7f5d 11 0x136021932012b01291907]⟩,⟨2,0x154bd0fda9c90f52f884a24,0x1011010201110,[.raw 2 0x1d77f57 37 0x7d3c7d3a19377d320b2b0127052601fa230a2046163214320f0a0d03a91b01350224022306]⟩,⟨2,0x2a43ea34a55887f1268bd92,0x110201000111,[.raw 2 0x35fdfd5 36 0x2f73c7d3a0196357d347d31642d112b022702ac2478200a1d5a1202de0c02c51b013702]⟩,⟨2,0xecf91d548b7ec64fded4e2,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0x10845d250bc0cc488080ea8,0x1012010101110,[.raw 2 0x1df7757 33 0x7d3c7d3a19377d320b2b0127052601fa230a2046163214320f0a0d03a91b013502]⟩,⟨2,0x2c459d4c475eb375bd0928a,0x100100111120,[.raw 2 0x37df55f 35 0x7d3a01e137193101e130192f162b022964224620141d140f01960b02c519013c020c04]⟩,⟨2,0x147caef3fc57fa7b6229e72,0x101201010001,[.raw 2 0x377ddfd 31 0x135027d3c7d32052b01fa240421021902173216021504143610340f028919]⟩,⟨2,0x2367c0c6f0bc4187c4ae4a,0x10110201110,[.raw 2 0x3dd7f57 36 0x18c3c0f3b6e372836052b192801aa243c223220161626100a0301c31901350223020c06]⟩,⟨2,0x3d5d5b44409855c69b7cbbc,0x1201110001,[.raw 2 0x3f7d5fd 32 0x143c0f3b14350f32142d142428230220061d02192815193a012b012632241909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2047.length) := [(0x32d180c70522e21bea378,14,29),(0x52ee570d7f12ac97480dcf0,15,15),(0x99a1adfeaad2ecb01263b90,15,16),(0x3c7247ec07294bea123c234,15,22),(0x1a6509e86646bb62e88d584,15,26),(0x2e15c105992d135586aa810,15,32),(0x6c16942f13b8398d3b9f358,15,45),(0x38cbbf62ab536884c359742,15,48),(0x97d29dce96494c02bf7ee4,16,16),(0x145acfd53256ec6c40270b6,17,43),(0xb754147f65fb10f5bd93d40,18,18),(0x1bb8b70a54a4d20996cdf4,18,19),(0x213b7256c785839ec8c60e0,18,29),(0x192be1e03b2173a64980496,18,43),(0xaea4a0fda19fb0e01dfc8,20,23),(0x2b7e66dbde5a634dffdbae4,22,23),(0x446e66d7bb3b9ad18184820,22,24),(0x16d1237ca2a73f78756bf18,22,25),(0x1a161d6c27428a2957edc3c,22,54),(0x441f5251da827aca3252108,23,24),(0x1f54826daf93b9abff0d3e8,24,24),(0x6712dd81dd66edbd90349dc,25,29),(0x19d74d7bd3814ce2f35a14,25,43),(0xc93e14cdded165de49943cc,25,46),(0x1462664a022d3498370a46a,26,45),(0x10225e7283be2cf3d86c8d04,28,48),(0x4a3fb127799dff4fe98b440,29,31),(0x123a8876c51fb9ba97b71128,29,51),(0xf05162a62d43564fb1984a,29,53),(0xa48e2dca88f79da0deec540,30,32),(0x66b9df130d92baa3ef0c3b8,31,54),(0xdaf1471ada0429cd6db8bde,31,58),(0x39f08c25350b9475ed54ec,32,32),(0x8724e53f71ed5ff35122e,32,38),(0x36c6950e7033499b214520,32,42),(0x4c1bb50a6cdc946dd489f2,32,43),(0x2c5ee8946c71a1caff43402,32,49),(0xabecc4b085c77e0c309ef0,34,38),(0x1d17f9d6e066916cba77790,34,39),(0x3d7062c6330994cad0e2cfa,34,42),(0x91296ea8f1997ca72df178,35,38),(0x1f6615a7e742c4c0cdeb2ac,35,41),(0x282cbed987e5232e4bd8990,36,39),(0x355ca2326c1bda83d82063c,36,42),(0x74ebc769e44cc78cd3dc6a,36,43),(0x4d18371f9065aad9f57a5,38,43),(0x44aaf76b7b98d84ba568f3,38,45),(0xf08493520ef8221aab5f60,38,48),(0x1666e197c3f8b3fa8d3eb6d,38,50),(0x30af099a250f6f404846663,38,53),(0x33ce1ec4ef5fdc469f3c3f,39,43),(0x1409817dd7a86359c621e51,39,55),(0x20bff446b01943c4df7f65d,39,60),(0x3daf08a065612f7adf2aeb4,41,45),(0x1adfa478ff347e7cd639400,41,50),(0x39178c78268d490c01b493d,41,53),(0x2fc31b8fbe3081ca7fc3539,41,60),(0x3b1d388c6a52a98ff82420,42,43),(0x188205029c5c1682dd892f9,42,55),(0x1814bd8f34fbed8b8e4da7e,42,58),(0x22c9befe3231f8b6d2eccd1,42,60),(0x9ece716c3368d4d4e5cc17,43,45),(0x1579f7cc047609cb617ea69,43,48),(0x22368899dcd07a7dd1939fd,43,52)]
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
theorem conclusion : AffineWireTree.Solves t2047 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2047

namespace W113Vega13.C04.N2048
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2048
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2048.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x972f9e99d05c5305148,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13c02012c02]⟩,⟨2,0xd2211c53b4fd1e67c8,0x1100100121100,[.raw 2 0x17df75f 8 0x13c020139020a04]⟩,⟨2,0x13acf3004d36338dbd4,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013202]⟩,⟨2,0x6c176e85889378af972,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013202]⟩,⟨2,0x2988709aa22cd1f877a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0xa6f70fcf42d5db1808,0x1110100121100,[.raw 2 0x15df75f 8 0x13c020a04013902]⟩,⟨2,0x168055ef9fd7b3fc060,0x1011010201110,[.raw 2 0x1d77f57 23 0x1937192e012b01273223320a3203320f01350224022306]⟩,⟨2,0x1f1e5825828a6323098,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x80cbb1d417bbf98cd8,0x1010210101110,[.raw 2 0x1df7757 21 0x1937192e012b012764243223320a32033211013502]⟩,⟨2,0x342a430aa7bf204e948,0x1012010101110,[.raw 2 0x1df7757 19 0x1937192e012b01273223320a3203320f013502]⟩,⟨2,0x2e25e06af0993da7dd0,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0x72c1a94778ac0669190,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2048.length) := [(0x1c0b46a538058cff910,3,39),(0x3846f92487b86894cfd8,3,57),(0x177fe067739cf4e61fc0,10,10),(0x101ec0f7546017be6290,10,20),(0x1440db2d075bf007a4d0,10,22),(0x108cfe61bff468c70690,10,32),(0x3bcdb64a1acbfa745f0,10,39),(0x406b77f4af8d2bc4a10,10,44),(0xdbbd59364dbfa98d0420,10,54),(0x74e6bce266db72007828,10,57),(0x68cfd093f9e5e3359c0,12,43),(0x32059aa0c0df7a204080,15,36),(0xcfe28422da1f1b24400,17,50),(0x61fcc0262000ad5420,18,43),(0x1a3810a425b040684440,22,36),(0xc59c0ca2ef4505c1bb0,23,36),(0x2100f37dca93b6c9958,23,57),(0x2aebc09eb75de9cf4990,24,35),(0xb1e05392887ae29e760,24,36),(0x123065a4bc9d963face0,24,50),(0x15ff94bee3086f259b8,25,46),(0x1d3d0398bedf7213f7e8,25,50),(0x547396d9e7f8e15ed80,26,36),(0xb027c8952888163ff50,29,44),(0x8b46febfd18d50bac80,29,53),(0x36f2305d15b4851d488,31,57),(0x54ab1bd5a0a78c38110,31,59),(0x3791b19db1cc469da30,32,32),(0x67dfb2b01c5f4412f10,32,35),(0x1b442e4f9ba215168070,32,36),(0xb500296468c03f79850,32,54),(0x1e420da27d631117780,32,55),(0x84deb2e24ab4d2ce6d8,32,59),(0x79ebe0f9ff487ca370,33,35),(0x1992ce7ba1cc4c3efac0,33,36),(0x99840f6bc80dccd530,35,38),(0x7104b4da556c54cd3870,35,45),(0x2372ee6fbd9ae18c1f08,35,46),(0xd2aaf9fdcc37c9691e8,35,53),(0x2c0e1a20317d995a0840,35,54),(0x78308fbb7077f57986b0,36,40),(0x1e93ac8ad0d04a4428,36,41),(0x154fe5d29b18479c6e78,36,45),(0x395c9dc719fe7fab2128,36,57),(0x5196bd707e199ad90060,36,59),(0x6ffe6acfeb3d0d16c9,38,50),(0x1f44165251ea44401c,39,43),(0xb46a34a3b56be4b548,39,46),(0x49fea327e1cba1a87d4,39,54),(0x10d7a9651f888f474540,40,50),(0xbc3dfa0cc095ab19f34,40,58),(0x14aa1d70b086f2225fbc,40,59),(0xd884d4adf6cd07bb4,42,43),(0x59c114411416bbf54,43,43),(0xc9e8701e0c20d30e88,43,45),(0xcb2f1a7f07b9fddc5c,43,46),(0x3dac73d4598a18dbc8,43,52),(0xe69b04cb48860eea7c,43,53),(0xeeb254c34074e00aec,43,59),(0x236be8799b701590d12c,44,57),(0xe4b7afded3b15913ba0,44,59),(0xf08ceee86232cc66088,45,52),(0x4d31f9d1deed80e2ebbc,45,58),(0x6fdcc3c385b8ee9378c,46,46),(0x425a714d87234e5ec348,46,55),(0x1208fbfd6050da624b94,46,58),(0x464e56e380bb9a42928,46,59),(0xea63aa824011329f6d8,47,58),(0x19a256373c4b89737a85,50,50),(0xcba183ba6c7e18f1f00,50,59),(0x2ffd4c9b1724bdbd520,52,52),(0x27a4dd4da3a244809360,53,58),(0x46c6c4e5039269e63f0,53,59),(0x1a3ccc22cf2d635e9e1c,54,54),(0x18da54419c732c2fc320,54,55),(0x3a646ab34050cf18b970,54,57),(0x4a34919fdc3e65ce894,57,57),(0x18699a106292ad47939c,57,59),(0x99d641fe32ab1d2f4f8,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2048 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2048

namespace W113Vega13.C04.N2049
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2049.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,60324,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x40eda,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013202]⟩,⟨2,55398,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,23027,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13702013302]⟩,⟨2,16102,0x1011010201110,[.raw 2 0x1d77f57 23 0x1937192e012b01273223320a3203320f01350224022306]⟩,⟨2,2828,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,10416,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x25d28,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,93325,0x1010210101110,[.raw 2 0x1df7757 21 0x1937192e012b012764243223320a32033211013502]⟩,⟨2,52732,0x1012010101110,[.raw 2 0x1df7757 19 0x1937192e012b01273223320a3203320f013502]⟩,⟨2,0x40b14,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2049.length) := [(1136,0,0),(1935,0,1),(2434,0,2),(1366,0,3),(1891,0,4),(2928,0,5),(1831,0,6),(1906,0,7),(3229,0,8),(2741,0,9),(2345,0,10),(1624,0,11),(1862,0,12),(334,1,1),(2431,1,2),(1967,1,3),(3668,1,4),(2519,1,5),(3096,1,6),(1437,1,7),(1562,1,8),(2260,1,9),(3588,1,10),(3457,1,11),(2379,1,12),(815,2,2),(3310,2,3),(2573,2,4),(1968,2,5),(2879,2,6),(2930,2,7),(1445,2,8),(1953,2,9),(2519,2,10),(2868,2,11),(3326,2,12),(1977,3,3),(2987,3,4),(2374,3,5),(2069,3,6),(1420,3,7),(1037,3,8),(1759,3,9),(2603,3,10),(3348,3,11),(1792,3,12),(0x2cdebe,3,36),(57354,3,43),(0x1b286,3,55),(0x5a3b37,3,59),(184,4,4),(2235,4,5),(1056,4,6),(3317,4,7),(3547,4,8),(2635,4,9),(751,4,10),(1039,4,11),(2437,4,12),(1336,5,5),(2015,5,6),(1568,5,7),(1868,5,8),(2172,5,9),(2532,5,10),(2588,5,11),(2694,5,12),(811,6,6),(2723,6,7),(3491,6,8),(2689,6,9),(1092,6,10),(1491,6,11),(1625,6,12),(0x17c7fa,6,55),(1828,7,7),(1957,7,8),(1911,7,9),(1965,7,10),(1734,7,11),(2566,7,12),(867,8,8),(2225,8,9),(3078,8,10),(2953,8,11),(2203,8,12),(1127,9,9),(2583,9,10),(2455,9,11),(1917,9,12),(633,10,10),(1705,10,11),(2388,10,12),(0xa948f,10,31),(0x44a67,10,46),(0x3ca1f4,10,51),(0x1a195e,10,54),(994,11,11),(992,11,12),(1312,12,12),(0x45ffd,12,43),(0x418db,13,50),(34447,14,43),(35823,14,59),(0x3dc6e,15,36),(0x1d6da,15,50),(44865,16,36),(0x1fcc7,20,36),(0x1f83f,21,57),(68035,22,36),(0x320eb,22,50),(51352,22,57),(0x314a1,24,50),(3984,25,50),(44998,29,50),(0x524b4,30,36),(0x18da7,31,57),(1632,32,32),(30399,32,43),(0xbd4b4,32,49),(96232,32,50),(0x694d9,32,55),(0x4ad96,32,57),(13144,32,59),(0x2da0e,34,36),(0x21fc2d,35,36),(19125,35,38),(0x166f72,35,46),(0x10186e,35,58),(16999,36,39),(0x3d567,36,49),(0x47523,36,55),(0x9691e,36,58),(5,38,43),(1593,39,43),(1896,39,45),(1416,39,46),(40142,39,57),(3919,39,59),(85595,40,49),(0x2efc7,40,58),(79176,43,46),(1680,43,49),(41065,43,54),(0x1fa15,44,45),(0xdcf9f,44,46),(0xba609,44,53),(0x5473f,45,49),(0x47a28,45,50),(0xec4c0,45,55),(0x776f4,45,57),(0x38ef5,45,59),(0x1cc114,46,49),(0x730c2,46,50),(0x2dc888,46,55),(0x208f62,46,58),(0x19eaff,46,59),(51072,49,53),(0x269af4,49,54),(0x12c1ae,49,59),(3088,50,57),(0x2355f,50,59),(0xc43ad,52,59),(0x1dfc5c,53,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(211,![23,12,-15,-13,-24,18,-14,-40,14,14,3,11,0]),(1100,![16,-3,-1,-30,-10,-8,-13,-40,10,18,-9,28,23]),(449,![26,39,-33,27,-40,5,-18,19,10,2,-23,-13,29]),(1996,![3,-6,-2,-40,-9,-5,7,24,30,11,-13,-24,-13]),(1683,![8,-1,2,-40,4,-12,-1,-22,11,12,1,3,16]),(1692,![15,8,-5,-4,-4,12,-15,20,-8,-9,-1,-26,40]),(584,![21,-16,-25,9,39,-8,26,-6,-40,-14,26,30,20])]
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
theorem conclusion : AffineWireTree.Solves t2049 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2049

namespace W113Vega13.C04.N2051
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2051
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2051.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x24b830e1c6fecb742d6,0x1010210101100,[.raw 2 0x1df775f 27 0x13a02233728350f30142f0f2c022b081f021e101d021a08135f17]⟩,⟨2,0xa01b1532836394633c,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,0xba0eb0f731f7892dea,0x210010001111,[.raw 2 0x3df7f55 10 0x1360201320131012f06]⟩,⟨2,0x63f8b50854ed43bd5c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013202]⟩,⟨2,0xdd8710544dfd418f24,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0xa0a3cbd1e496178d08,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013202]⟩,⟨2,0x9e2e06bc7bcd03bbe0,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013a02]⟩,⟨2,0x15ae24ece29d012a02,0x110010001121,[.raw 2 0x35f7f5d 11 0x136021932012b01291907]⟩,⟨2,0x4e7adc34d9f83b7412,0x101001010211,[.raw 2 0x377ddf5 29 0x4b384b3601af357d2f322c0d2b032628201e1c281a140e02ac17013a02]⟩,⟨2,0x7ecbc307d7e25a7db2,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0xc94757573f88b9f816,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x199eefdfba85aa036c,0x1010210101110,[.raw 2 0x1df7757 21 0x373a012b02210a1d0c1902140c1032033c11013502]⟩,⟨2,0x68f8eb9b6035463ce,0x1012010101110,[.raw 2 0x1df7757 19 0x1937192e012b01273223320a3203320f013502]⟩,⟨2,0x2b456c806ce17ef38c,0x110021000111,[.raw 2 0x35fdfd5 6 0x13302013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2051.length) := [(0xf74464098719da828,10,32),(0x530c90318ef0313594,10,38),(0x183028b80e5926c7280e,10,44),(0xbbbdb16aa705c896ec8,10,55),(0x1aa84614b4f4b75953c,13,32),(0x123877b278125e98b22,13,54),(0x18588795e6c914af45e,13,56),(0x219e666642b4c430262,13,58),(0x6f6fcbed555053b392,14,50),(0x384a53377e95b04bdd0,15,54),(0x327204147b56a892068,16,35),(0xe356e7f6ea7241d72,16,43),(0x2bfb0d34f952d82930,17,43),(0x45ba559e9c64d7a2d7e,17,50),(0xb3ee6a7d3657c5b5670,18,35),(0xac3182fbec02a2f71a,18,50),(0xe6c63d372c9bb5f06,19,43),(0x32efad7cdffaa44003a,21,54),(0x442e0f1a85f51a79b7c,22,36),(0x372d5c301ca2c03488,22,43),(0x399bf46a409d051fac4,22,54),(0x3009f73c37bc1f572e4,23,35),(0x2928b79600761fba880,24,35),(0xc5e5aa85550ee7d26,24,43),(0x191539232a3c8678ce,24,58),(0x2e9a3ba144eeba210,25,32),(0x90158470a0b92a4184c,25,35),(0x93b00450f8f294b1bc,25,51),(0x80d16e8acc37f1843fa,25,58),(0x668fe5de9e509c384,26,43),(0x1b3a720765b286ba50,28,36),(0x13408198de3910a100,28,43),(0x6b670e05dcc26334d8,29,29),(0x3e7cd820fa16aef5690,29,40),(0x727ebc196d5c9edf0c8,29,53),(0x25df8b120bfd7aef62,31,50),(0x15f7b89fa40bd43d420,32,32),(0x6fa67ff71fa43490b2,32,40),(0x6552bf01bf31e0538a,32,43),(0x299e043c0c49885239c,32,54),(0x2f0231525cdcf557c4a,32,55),(0x1310d22c1690883025e,32,56),(0x1c61d473816ceb8f634,33,54),(0x10bb9fde29a9fe3b74c,34,36),(0x8eb4112cc45aebd53a,34,57),(0x53d9ea0d90e0233908,35,39),(0x1f1047dcf1cd953beb8,35,48),(0x256fe67fabb9584eb0ca,35,53),(0x650af0bc9809f269922,35,55),(0x1022bec87c4ffebc4006,36,40),(0x5b53aab46b0547d04e2,36,45),(0x9ba2a7d49728491afae,36,48),(0x52b47522f591b7ad0f6,36,49),(0x9a94183d7ee9199f032,36,57),(0x538f6e68b4409ec731,38,54),(0xc5612bd6f090458ee5,38,58),(0x2616911621067217a,39,43),(0x30f4e658f217ff7724,39,45),(0x14e0d836ab6a2ee65d,39,50),(0x49b6c7e211317abedd6,40,44),(0xc9a8b74a2222962a6b2,40,55),(0x6f289faa56916d6ee,41,43),(0x44572f6e44c94684cf,41,54),(0x20c49f2992de2b0ea,42,43),(0x983117e9b505d1cb,43,43),(0x257cfc57aeff4f5f16,43,49),(0x6e4ce4af4f55aa586da,45,55),(0x326cc9b290094d21d7,45,57),(0x7cadcd7902e034d68cf,46,55),(0x796a74be0a7ce488644,47,47),(0xffa89102533dab482b,47,50),(0x5623571aa5843ed5635,48,57),(0x6c90afef224b6e5dcc8,50,53),(0x7fa2f8c60e7cebfc8e3,53,57),(0x1bebabd6fb5a184ffa4,55,57),(0x806b80ac3394fe2d697,55,58),(0x6ba7b86007eecce9e50,57,57),(0x749a8064c6de0505bb,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2051 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2051

namespace W113Vega13.C04.N2054
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2054
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2054.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1af09a4da305fd65dde9e8,0x101001010021,[.raw 2 0x377ddfd 25 0x13a02193c012b64242823022002190216141402100a0f5015]⟩,⟨2,0x1a79b948e30686941fac6c,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,0x81065fb43a0c32f3adcd4,0x102001010011,[.raw 2 0x37fddf5 28 0x13a024b3c323919324b31322e012b192801260a1c1e180a14019617]⟩,⟨2,0x108c1edc3de2510f997e48,0x201001010011,[.raw 2 0x3f7ddf5 28 0x13a027d39193819374b36323432310427012632241e171e0f029317]⟩,⟨2,0xdbdb7876cdad0de54eba0,0x100100110120,[.raw 2 0x37df5df 41 0x5d53a02ac3903db3701af3502ac3101e1303d2b102903f42404d82278203219018c0f08e51b013c02]⟩,⟨2,0x14c653ed825f0a110825dc,0x100102110100,[.raw 2 0x37df5df 15 0x1935012b012632243223190b013c02]⟩,⟨2,0x1b5b3c9bc6d8d3b4cc19bc,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x9edc095a34ba901e7df9c,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013202]⟩,⟨2,0x696f68d6bd43f82d403c8,0x1012110101100,[.raw 2 0x1dd775f 28 0x4b3c323919324b31322e012b192801260a1c1e180a14019617013a02]⟩,⟨2,0xb00a7180a7d7237513410,0x1210100101100,[.raw 2 0x1ddf75f 8 0x13902013a020704]⟩,⟨2,0x2b9df5ec37d1942594ebc,0x1011012001011,[.raw 2 0x1d77f75 15 0x13c021935012b012632243223190b]⟩,⟨2,0x158a0c20bcd92e20ed41c,0x1002010101110,[.raw 2 0x1ff7757 19 0x193b1937012b012732233203320d0135020a04]⟩,⟨2,0x63b7469f8acc2e02bc308,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013202]⟩,⟨2,0xa481cc653172e822aaa1c,0x110010001112,[.raw 2 0x35f7f57 14 0x1360201350132012e022402230a]⟩,⟨2,0x324bd880e7e9bb1414c8,0x1001010000211,[.raw 2 0x1f77ff5 24 0x13b02012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0x1a6254a1c06df8463eb270,0x1001010000112,[.raw 2 0x1f77fd7 8 0x13b020130020a04]⟩,⟨2,0xc0c7ea2a59cdc47550754,0x1000210101110,[.raw 2 0x1ff7757 21 0x193b1937012b0127642432233203320f0135020a04]⟩,⟨2,0x6409936e9484fd4e0ec20,0x110021000111,[.raw 2 0x35fdfd5 6 0x13302013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2054.length) := [(0x1dd87431378b724a8ccec,10,39),(0x179c07329412efd9580fb8,13,32),(0x273dda2d24fd83c14c9108,13,59),(0x17f046e20a666f1d7d47f8,13,60),(0x2894389dcf2f976528f80,14,43),(0x10c20d8f9d8f2d2912f438,15,32),(0xf85917cbde24ef17523e8,15,36),(0xc82345a5e92ad0ba4f8c8,15,51),(0x2aac51ba197640fe9338,15,53),(0x178aa6d0c35ca0d9e694f8,16,36),(0x2f047b5fa1fe8b8329b234,16,45),(0x22ba29a7557bb632ec380,17,43),(0x11c453dbd9c32548c779e,18,43),(0x194d9638e6299debae000,18,47),(0x2802c65852c0fd9215418,18,50),(0x208d9aa73ea9c2b40ecadc,18,57),(0x239ab9a516f29eea44d4,19,57),(0x24e55fca315bb43017348c,20,49),(0x2ecd8bb93d2046a566294,21,44),(0x4c1bcb46b5211a81cbac14,21,55),(0x39950052b888dd2b4aab8,22,25),(0x1166526781050b409fa148,22,44),(0x970d861a240f11df80c50,23,55),(0x4eaf1feaf874326b9b970,25,35),(0x8c8633894c5a9c7081bc70,26,36),(0x715cd37c9bf1f9b5b6cf0,26,56),(0x18a666d6270e6d6638b6fc,26,59),(0x239ca852bd53d4ae22d52c,27,60),(0x7a091e576cd861ba52e90,29,29),(0x2bd1a90ea3f76c2f091654,29,44),(0x4be1eaa71cd5ae5e32adc,29,49),(0x1d6c5464ba7a0b5abf9eb0,29,53),(0x15fa3a2de2060b6acc2808,30,32),(0x2c4892d400d66b9e8e9b78,30,36),(0x18aa2bdb92b5c8f16f3e8,31,36),(0x1c0213650f59ced00c02bc,31,54),(0x157770686bd8c9b3ec014,32,38),(0x2ec127fce99193fe62a8,32,41),(0x947f9d36a591f0a6b2aadc,32,49),(0x748ad75e8918b94456488c,32,58),(0x1ede3c2c7b9e0bd85700e0,33,49),(0xa51b5003ecdb2f10601c8,35,41),(0x13273bb8068b1dcc72ecb0,35,42),(0x8d9ed11e827e639041cf6,35,43),(0x10bbdcf7f8a40d3b1f5ff0,36,39),(0x1cfa6baf2e854daad09e8,36,41),(0x18f15f756831be245d77e8,36,42),(0x2afe49f40dc3e104ca2,38,38),(0x34992e81280ab5fd48fb,38,43),(0xcb3020ea5097d7eeeb90,38,53),(0x59efaa60449b8e4a06e48,38,56),(0xb13490ff07bb9702beaf0,38,59),(0x8a3924efa04c9810af77,39,43),(0x137604812b833cfae076e,39,46),(0xa8b8ed778e8d0b4beef6e,39,60),(0x91f06f5a51c8f24662d6e,40,41),(0x929b8d38038b179f27388,41,49),(0xb9ae5e4357bc70ad6004a,41,53),(0xb932b08037e5a43209e14,41,59),(0x121af24f097dfabf41f50,41,60),(0x7760c3bb569848914931,42,43),(0x186235689afc3cbedd9ff,43,47),(0xad33815d5eec6083f2cc6,43,49),(0x3c10f5f53663deacc69d2,43,57),(0x32145b1d74fbed9e53d70,43,58),(0x119632ea797ca405df58cc,43,59),(0x1992e5b8646a2e0649ce40,44,46),(0x55a1d7413a16032f53c194,44,60),(0x18c7c5ef6c68a71deba8,45,48),(0x995c81c59af898f654514a,47,47),(0x2af02a011666fe7173ef0a,47,57),(0x6e38448f56eb1be4078570,51,54),(0x624083e066ea38893ff4ca,52,52),(0x19db636e1247880e927654,60,60)]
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
theorem conclusion : AffineWireTree.Solves t2054 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2054

namespace W113Vega13.C04.N2055
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2055
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2055.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x34d22d83def27fa25e0,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13c020c020306012c02]⟩,⟨2,0xd8030806767feb2e9c0,0x100100211100,[.raw 2 0x37dfd5f 16 0x13c0203040132012e012c022402230a]⟩,⟨2,0x1814fb9f16573d92fcd0,0x110100211100,[.raw 2 0x35dfd5f 18 0x13c020a020306013b0132012c022402230a]⟩,⟨2,0x16ea7e32a41fc7695888,0x200100111100,[.raw 2 0x3fdf55f 10 0x13c020304012c020c04]⟩,⟨2,0x63493e2c5050ee935e8,0x1200100110100,[.raw 2 0x1fdf5df 10 0x13c020c04012c020304]⟩,⟨2,0xc79cd5c5443735f8b78,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13c0132012e020308012c02]⟩,⟨2,0x489db30d7940379bba8,0x1001010101120,[.raw 2 0x1f7775f 21 0x193b1937012b012732233203320d013a0224020a06]⟩,⟨2,0xbb526ed44f2736916d8,0x1001010201110,[.raw 2 0x1f77f57 23 0x193b1937012b012732233203320d013502240223020a08]⟩,⟨2,0x157c732503fad563c380,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x1967a356959be2ebaf8,0x1210100101100,[.raw 2 0x1ddf75f 8 0x13902013a020704]⟩,⟨2,0x26853a64ced2075d33b8,0x201001010011,[.raw 2 0x3f7ddf5 28 0x13a027d39193819374b36323432310427012632241e171e0f029317]⟩,⟨2,0x8326dcf82a2632c7e28,0x101001010021,[.raw 2 0x377ddfd 21 0x13a021937192e012b012764243223320a32033211]⟩,⟨2,0xb9891cc171cdaa47b48,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,0x1715e2f482e3cc727b76,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x596388aa3b2f201afc0,0x1001011200011,[.raw 2 0x1f75ff5 18 0x13b0132012c022402230a013c020a020306]⟩,⟨2,0x34818109ae1f4ee1030,0x1011011200011,[.raw 2 0x1d75ff5 16 0x132012e012c022402230a013c020304]⟩,⟨2,0x3a271a1d4bcee2f7158,0x110010001211,[.raw 2 0x35f7f75 37 0x13602643c643902c53801e13503f43202c52e192d172b052a03290a2601c8245a2004f11b]⟩,⟨2,0x453b90d58aa5ab25428,0x210010001111,[.raw 2 0x3df7f55 13 0x13602013c0132012f01250209]⟩,⟨2,0xbd0c050a0aa940252a2,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013202]⟩,⟨2,0x4d0ea0f38337f2f8a00,0x1012010101110,[.raw 2 0x1df7757 19 0x1937192e012b01273223320a3203320f013502]⟩,⟨2,0x2c6296b01e818107048,0x1010210101110,[.raw 2 0x1df7757 21 0x1937192e012b012764243223320a32033211013502]⟩,⟨2,0x8fd4c02591dc6d6ab0,0x201001011011,[.raw 2 0x3f7dd75 10 0x13a0203040131020c04]⟩,⟨2,0x842040ec9023d408688,0x1000210101110,[.raw 2 0x1ff7757 21 0x193b1937012b0127642432233203320f0135020a04]⟩,⟨2,0x2c8c7af9f6aee065c80,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13202013402]⟩,⟨2,0x2318ed1b2d06b833718,0x1002101111000,[.raw 2 0x1fdd57f 32 0x132024b3c193b193a19394b364b2e7d2c012b01260a1d0a1c14180a1601af1b]⟩,⟨2,0x58c61adbbe4fde78b70,0x110101210001,[.raw 2 0x35dddfd 23 0x13502240223020a08193b1937012b012732233203320d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2055.length) := [(0xb367c5d7f873d4338548,3,14),(0x5a419dfab1e2be3c960,3,43),(0x17d5075a5dfb4bc3dd20,10,23),(0x1ba7ac3b351ac4957b8,10,38),(0x26fd0659169a507c8024,13,50),(0x11f23722fdc9d90ee300,13,54),(0x5556d898b0b682166d98,13,59),(0x285ac2c048dc7be9586c,14,54),(0x3241759d9a767e7c5cc0,15,54),(0x37448a6001120a9bdda8,16,54),(0x267f6c018bfede6cf350,20,36),(0x24549fa1b6efd23f8a8,20,40),(0xaf1fda592f912a1f6b0,21,35),(0x5193e962967d055ae1b0,21,36),(0x16ad7c487c7d473439c8,21,44),(0x9518e3ded6d43895200,22,22),(0x17b376256284fb6295f0,22,23),(0x159d17e3ee73fec72568,22,59),(0x308c046bb9bd503a3b0,23,25),(0x733d31386d7dc2833890,23,35),(0x9c59f3d1688bd13f7650,23,36),(0x502aec99a86ead068612,23,50),(0x6d3fe5798295e2096a30,24,35),(0x22e7ae35535460c499b0,25,44),(0x75382422c3040b34de58,25,59),(0xca641dad70bd7065a980,26,36),(0x40fd622e638294b31a20,27,36),(0x2c965f0629c4e07a2f0,29,29),(0x1cdde3321c1875410870,29,44),(0x38220941d6a20ebfb928,29,53),(0x5d8ad3e7aeb38a758150,30,36),(0x45ae6213ac19e9369d40,31,36),(0x1c73c5c58c13452fa20,31,43),(0x198de49b0f9cc13d1230,31,54),(0x50fb0c0ef2bb4def3780,32,35),(0x27fc84ac652e23f0340,32,39),(0x96573a8d000d937cb2c0,32,44),(0x1292522500a3c3f47828,32,49),(0x4595e6caa8a59eb82990,32,57),(0x604e84973657b0c6ba70,35,40),(0x16f712f9745e1b1eb9e8,35,43),(0xa9c5f26e34f6bdfd908,36,38),(0x5d0c2753e28334c4e18,36,42),(0xb648e10759ac8e82d30,36,43),(0x95d6e6d7443171f4d0,39,43),(0xb239570c9ed1ac6068c,39,46),(0x85c140c026feb7837d2,39,50),(0x19c5f562b9c78394c,39,59),(0x43008136a33de61c80,40,43),(0x110fe6d3918742ef03f90,40,44),(0x9c8eddb376663886f034,40,55),(0xc3e1083446096b07250,43,44),(0x92a8f3cba8a7c07d634,43,49),(0x132fb9fd74962a9bc263,43,50),(0xa770782cf787f9d16ec,43,57),(0x1bd88cb85ce81df80da4,43,59),(0x18478d40d6222caca9a84,44,46),(0xc0e43bc95fb54692c3f8,45,57),(0x819068d20dacbdc50da4,47,50),(0xb2ee957237b710b0b80c,47,57),(0x6da71dafffb00e2beb7,50,50),(0x362938df570c14b24ec4,51,51),(0x163e4bb79e7e40c336b0,52,52),(0x53702c928f7ca1f14304,57,58),(0x6727986a9de31b248fdc,57,60),(0xd3bd3fcfcf35351430b8,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2055 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2055

namespace W113Vega13.C04.N2057
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2057
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2057.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x29289555cfe5bfdc3121a10,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,0x8f0c7878bf8f05049f62398,0x101001010021,[.raw 2 0x377ddfd 33 0x13a02373c233b143905371431032b018c240e1906180e16141406100e0f018c1b]⟩,⟨2,0x17dadcc223099770b80748,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x441b517484cf8d546100ac0,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13402012b192801261907]⟩,⟨2,0x29b939466b78d114ac95d20,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013202]⟩,⟨2,0x6f4ff9a45062915ed64ff98,0x201001010011,[.raw 2 0x3f7ddf5 28 0x13a027d39193819374b36323432310427012632241e171e0f029317]⟩,⟨2,0x171353eac570917f4dc4520,0x102001010011,[.raw 2 0x37fddf5 28 0x13a024b3c323919324b31322e012b192801260a1c1e180a14019617]⟩,⟨2,0x2139d02052504a452073058,0x110010001112,[.raw 2 0x35f7f57 14 0x1360201350132012e022402230a]⟩,⟨2,0x9ad326a913cef1da58a2e28,0x100102110100,[.raw 2 0x37df5df 15 0x1935012b012632243223190b013c02]⟩,⟨2,0xccdfa5a708d8f7f9cf68,0x100100110120,[.raw 2 0x37df5df 33 0x4b3b7d3a4b39643764354b314b30132b042932240196221419320f02ac1b013c02]⟩,⟨2,0x513aff896dc6ad586db5880,0x110100201110,[.raw 2 0x35dff57 36 0x193c01963b01fa397d374b36193001af2c102b4b280127642401c822141d02c51b013802]⟩,⟨2,0x43f85e39b8059d443df1468,0x1012010000111,[.raw 2 0x1df7fd5 19 0x12e02193b19373235012b012732233203320f]⟩,⟨2,0x2d904eb6db612991f5a1800,0x110021000111,[.raw 2 0x35fdfd5 6 0x13302013702]⟩,⟨2,0xcd73e7bd0746899afa5d90,0x110201000111,[.raw 2 0x35fdfd5 31 0x193c2839283523330531052e022b0a284624142302200a1d0415461b013702]⟩,⟨2,0x169709f4a68ac62f2fe79d0,0x1001011210001,[.raw 2 0x1f75dfd 36 0x13802193c01963b01fa397d374b36193001af2c102b4b280127642401c822141d02c51b]⟩,⟨2,0xd931fa8ca88318e5ae6570,0x1000100111120,[.raw 2 0x1fdf55f 39 0x1c83c03f43b01c83904d8374b3401c82f03a92d312b042901c82428190a100a0d06b91b012c02]⟩,⟨2,0x89fb7e109b250c5bcba1b0,0x102100110100,[.raw 2 0x37df5df 13 0x1935012b012632221909013c02]⟩,⟨2,0xe8b793f36cf6019ac4348,0x1012110101100,[.raw 2 0x1dd775f 28 0x4b3c323919324b31322e012b192801260a1c1e180a14019617013a02]⟩,⟨2,0x7ad578f463b23411f93c10,0x1011010000112,[.raw 2 0x1d77fd7 6 0x12e02013002]⟩,⟨2,0x2c85c4217aef3f3eb2677f0,0x1021010000111,[.raw 2 0x1f77fd5 6 0x12e02013b02]⟩,⟨2,0x2835b2552a3bad994ff23f8,0x1010210101110,[.raw 2 0x1df7757 33 0x373c233b143905371431032b018c240e1906180e16141406100e0f018c1b013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2057.length) := [(0x9b6c5cc6df62c3b991c0658,13,53),(0x933270bf880f04203eaaa88,13,54),(0x2422c09cbd271db83121dce,13,57),(0xc6bd2cc75a9063f3ee50b28,13,60),(0xfb62424912c512a41430c0,14,54),(0x39189406e626a9b4b915f70,15,32),(0x26ded54801c962a257c6f8,15,53),(0x12266697e101dceb1b96a238,15,57),(0x1581dd638a372b2343faf980,16,36),(0x7bd0f448b4c28aaa8f5fa58,16,57),(0x2a3e7c8ca7d5ff347e1b4ee,18,57),(0xa3bb5a02507abe129326300,19,53),(0xd9583821ef5272801c19d20,20,46),(0x103714f9ead13eb064e15c20,20,49),(0x261a5460b59b9c71d473068,21,49),(0xcc8f3df56a4d849a8c720b8,21,55),(0x8a212f10a7f20d13e2f17d8,22,49),(0x413aa076772c7f70f318af0,22,60),(0x733298edab45dbfc9f33b18,24,50),(0x7240e371dc43a18de31c1c0,25,45),(0x692fff541f5e786c1ed7e70,25,56),(0x1ae8006d53ce0545e69a3b70,26,36),(0x460c5816363dc6630e9e888,26,53),(0x480b5811e21fc9a8db70320,29,29),(0x3bc357c21b3c2920ec98750,29,44),(0x1f7e665e05abbb7393f98c8,29,46),(0x7824c4fc029db4dab124b28,29,54),(0xfb11aec7bbffd034a1b6360,29,60),(0xdff305ab710d649156e0638,31,52),(0x1477b87540e7c519a7fc9c08,31,59),(0x6a6ef5fd0dafcaf14f60a0,32,32),(0x13781c767b87de08beebe8,32,38),(0x27ea6058a5c9d9b0866b9680,32,49),(0x17166181f71203d5f3ddae0,32,54),(0x1819fdb1df8daed7f26e59e8,32,58),(0x68394bbec60ffa722cb42b0,32,59),(0xc14a6cfbf9a6f2b4ca94e8,33,52),(0x71ad7b8fa893dfd69031238,33,54),(0x3197994734b574c33499f98,34,43),(0x56ac0d350b461cedbb90ae0,35,41),(0x2028360d38edaa2e38a4fe8,35,42),(0x2eac791a92c721c2f9173a8,35,43),(0x3df67fd58127bdea5870e8,36,38),(0x32a150b10cbeaccae9e65d0,36,39),(0x688c1743920e76c93621578,36,42),(0x425f3cc28e63eede25f790,38,43),(0x1f7ff7240f3cb45c57ce158,38,53),(0x1842b311ad4cf88ffcfad54,38,56),(0x236e7ab1c4629fbd02971c,39,43),(0x7b81ea33d16c46aecffc08,39,45),(0x39546aca6a8981d5232e67c,39,60),(0x3cb01e01ecd68ec5df484,41,43),(0x6212135357fffab024d208,41,45),(0x1005ff54067612a45d83e4c,41,46),(0x8f05f39e4d3026aa84bca8,41,49),(0x39b5728815b381c04693f68,41,53),(0x2bb5e82d650a9d42878e0c,42,43),(0xf99312d80f7d417144ef0,43,43),(0xe4a4830e827439b27a3408,43,46),(0x24f6c35f93755b896666ac,43,47),(0xb2f05bf7717ac6e48e8224,43,49),(0x33f391b3593ed34331fd69b,43,57),(0x574ffc37fdf01dc6845eeac,43,58),(0x31e264251a82e1408b6272c,44,46),(0xafd9d771df128b8be5ad04,44,60),(0x8d78257bb2dc053f022b198,47,47),(0x10b66edd55044dafe28b4fdd,47,57),(0x19fecbd4b09de0e2b90232ec,48,57),(0x1d5e0179244308d61a1c7a2c,52,52),(0xfdf88fb17dccb88f44d7168,52,54),(0x27b25589d490c54341663150,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2057 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2057

namespace W113Vega13.C04.N2058
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2058
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2058.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x7ee86d39232f90c76c5f8,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013202]⟩,⟨2,0x38c976594c9ef4f7a24c8,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013202]⟩,⟨2,0x35fd74f5ceb3976b8b146,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0xb430817521206e2b0a21a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x2bf20101dadf0a1afd30,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,0x68751a8a654cd15c36134,0x101001010021,[.raw 2 0x377ddfd 21 0x13a02193b1937322e012b01276424322332033211]⟩,⟨2,0x43bec3a9b6754784ca99c,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13c020c020306012c02]⟩,⟨2,0x8386160fcf4e789661452,0x200100111100,[.raw 2 0x3fdf55f 10 0x13c020304012c020c04]⟩,⟨2,0x9dc5c5cca36dd001e3962,0x100100211100,[.raw 2 0x37dfd5f 16 0x13c0203040132012e012c022402230a]⟩,⟨2,0x54ca21ade18f5c81f1d1e,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13c0132012e020308012c02]⟩,⟨2,0x64007f2c88bf64975aa9c,0x110100201110,[.raw 2 0x35dff57 36 0x1963b01fa396437323601c82c102b4b28012701962401fa22141d01960302de19013802]⟩,⟨2,0xfb6bbc8bb124c9541539e,0x201001010011,[.raw 2 0x3f7ddf5 28 0x13a027d39193819374b36323432310427012632241e171e0f029317]⟩,⟨2,0x273ac2170eeaf31286d50,0x1011011200011,[.raw 2 0x1d75ff5 16 0x132012e012c022402230a013c020304]⟩,⟨2,0x387ed055278584ef2c86e,0x210010001111,[.raw 2 0x3df7f55 13 0x13602013c0132012f01250209]⟩,⟨2,0x8d91e77057f4326ed4da,0x1012010101110,[.raw 2 0x1df7757 19 0x193b1937322e012b012732233203320f013502]⟩,⟨2,0x263f82c362432b6f5514a,0x1010210101110,[.raw 2 0x1df7757 21 0x193b1937322e012b01276424322332033211013502]⟩,⟨2,0x26eacf232a33548131830,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13202013402]⟩,⟨2,0x1b55fdc235b2ba10cd12,0x100100111200,[.raw 2 0x37df57f 10 0x13c020304012e020604]⟩,⟨2,0x167404ce9dba072565432,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0x28475ef57e3941bdfac38,0x1002101111000,[.raw 2 0x1fdd57f 30 0x132024b3c193a19394b3619354b2e7d2c012b01260a1d1418141601af19]⟩,⟨2,0x436e490cff02a5dab93a,0x1011011000211,[.raw 2 0x1d75ff5 10 0x12e020604013c020304]⟩,⟨2,0x22e7277bd4d1c7bca1b1c,0x100101210001,[.raw 2 0x37dddfd 23 0x1350224022306193b1937322e012b012732233203320f]⟩,⟨2,0x5e7cd286afd210bab373c,0x1011010101120,[.raw 2 0x1d7775f 21 0x193b1937322e012b012732233203320f013a022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2058.length) := [(0x1ba55254749ae1fc8da518,3,21),(0xff0c6be05fc9c707a640,3,39),(0x4421cca0ee0db52bdcdf34,3,57),(0x15f7c6c84a6106010d882,10,38),(0x1ed0e634a2752bbdc374a8,13,54),(0x1cf040a96812fcb7e5391a,14,50),(0x15ba1d39a2e37002b67f0a,15,54),(0x71f51788d0ab0d7ce7b82,15,59),(0x174db7edbaddfe6e1e9384,16,54),(0x2fb5a123286c4513ada48,20,59),(0x15da13e31a2a3895e3d3cc,21,36),(0x6fe17cff27d7578b4a0f6,21,54),(0x52218f4e88605a82935c8,22,22),(0x22c17d11f16a190b6dc3cc,22,35),(0x1b58496e5f854ecf238fb0,22,36),(0x61527347a5283ebe50602,22,40),(0x17b5109cf1f16b483033e,22,43),(0x2e39a517548558d03596a8,24,35),(0x7810df1f2a013a7b17382,24,57),(0x2bbfe6d0a9a259dc4fcd4,24,59),(0x23121ca54eb63bc0ae6990,25,46),(0x379b3053bf490f488b6a08,26,36),(0xd23dd6f6719bc10a26442,27,59),(0x20fd6a849ab5b69df2c57c,28,36),(0x108292b43bd79ed670618a,28,59),(0x590499f56fb740eadd5b0,29,29),(0x1e06581b03b25ac5e99590,30,36),(0x1b02ca24abc55ca3860588,31,36),(0x15c9eaa0544d9db6460dd8,31,46),(0x1e1db80757b4a0f71a956,31,59),(0x1547eafc5ecc0947fab86,32,39),(0x1ce4fa4264cb8b4c099b10,32,44),(0xdd9e00b9abaf1d5ae2f64,33,36),(0x14d0c0fa2ccae676fb7382,33,54),(0x388740af3c1dc2dcc4a27c,35,40),(0x19b60f117c887b1170130,35,43),(0x3cbd65dd3943b2483070a,36,38),(0x1d03449cc8254942cef70,36,41),(0x41dc5f3f39c0ab621b5e8,36,42),(0x7001e08c490748e3c73c,38,46),(0x6fb9fc70188386fb98e9,39,43),(0x12458d02a51ce72bc9df9,39,46),(0xdbf6e9348721233c6a1a,39,54),(0x62fe3b398aeb16988147dc,40,44),(0x1e3b48dc055bef28999a2f,40,49),(0x55738cb69f94d81dde708e,40,55),(0xc74fadadda0dcb211,42,43),(0x3e74750f1f98ddca0ad4c,43,46),(0x284e5394983362b2d0fd6,43,49),(0x18d56ff3664e15197f59c,43,52),(0x42ee41c2b22c81e74f4a7,43,53),(0x1510c3f69436d52026e99,43,56),(0x1ded24ba19de9591f1776,43,57),(0x11b6c48ccd86959b3f8ec,43,60),(0xeb09568ee39a0c65075c19,44,46),(0x11f24664c84975a9a6ece6,45,55),(0x21444247b6854cb98ad357,45,57),(0x4a89004f72695edf09770b,46,55),(0x6c4f1112a031ba13310483,47,57),(0x520ba52b81f5484b87b93,49,59),(0x5cd9990cfe6d0cdd55c3c3,50,50),(0x115436b25970f36bd27838,51,51),(0x10c258d490071d1a959529,53,58),(0x3718ffdd357bb77c641c77,54,57),(0xfa66730eebb66e0fadf2c,55,57),(0x2b532e92bd63da310a613c,57,57),(0x2de56594affedd0fb572c0,57,58),(0x35f5ae6395582baf49ba7d,57,60),(0x8b3f2c006097e87423b5e9,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2058 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2058

namespace W113Vega13.C04.N2061
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2061
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2061.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x38d74,0x201001010011,[.raw 2 0x3f7ddf5 10 0x138020131020c020306]⟩,⟨2,63103,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,6752,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,85894,0x102001010011,[.raw 2 0x37fddf5 12 0x1380201320131012e020308]⟩,⟨2,19024,0x201001011011,[.raw 2 0x3f7dd75 10 0x1380203040131020c04]⟩,⟨2,30620,0x102001011011,[.raw 2 0x37fdd75 12 0x13802030401320131012e06]⟩,⟨2,0x1a39d,0x1210110100100,[.raw 2 0x1dd77df 10 0x131020c040138020304]⟩,⟨2,15416,0x1210110101100,[.raw 2 0x1dd775f 10 0x131020c020306013802]⟩,⟨2,0x19173,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,23914,0x111011000012,[.raw 2 0x3575ff7 6 0x12c02012d02]⟩,⟨2,64581,0x110001001211,[.raw 2 0x35fdf75 35 0x137020304323601af3501e13101af2e01af2d0e2b0c290c26461901e618140d05ee17]⟩,⟨2,0x31e2a,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013202]⟩,⟨2,43353,0x110012001111,[.raw 2 0x35f7f55 8 0x133020304013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2061.length) := [(7448,0,0),(14380,0,1),(15448,0,2),(15909,0,3),(15971,0,4),(15911,0,5),(16130,0,6),(15823,0,7),(15653,0,8),(15499,0,9),(15238,0,10),(15951,0,11),(16377,0,12),(7641,1,1),(15990,1,2),(15921,1,3),(15091,1,4),(15855,1,5),(15696,1,6),(15997,1,7),(15900,1,8),(16020,1,9),(16038,1,10),(15717,1,11),(15783,1,12),(7771,2,2),(15639,2,3),(14945,2,4),(15612,2,5),(15310,2,6),(15743,2,7),(15835,2,8),(16013,2,9),(16209,2,10),(15444,2,11),(15181,2,12),(7681,3,3),(15662,3,4),(15424,3,5),(15474,3,6),(15374,3,7),(15416,3,8),(15415,3,9),(0xa7b0ab,3,10),(15407,3,11),(15406,3,12),(0x66d71,3,15),(0x70069,3,22),(0x9509d,3,29),(0x2e91cf,3,35),(7526,3,38),(0x2afe6,3,43),(0x65da1,3,47),(0x1309d0,3,55),(7905,4,4),(15647,4,5),(15749,4,6),(15586,4,7),(15616,4,8),(15520,4,9),(15536,4,10),(15699,4,11),(15728,4,12),(0x35a2b,4,50),(7702,5,5),(15361,5,6),(15391,5,7),(15470,5,8),(15476,5,9),(15540,5,10),(15419,5,11),(15261,5,12),(7560,6,6),(15457,6,7),(15670,6,8),(15786,6,9),(15966,6,10),(15317,6,11),(15043,6,12),(7648,7,7),(15347,7,8),(15327,7,9),(15362,7,10),(15455,7,11),(15322,7,12),(7625,8,8),(15141,8,9),(14963,8,10),(15533,8,11),(15733,8,12),(7496,9,9),(14711,9,10),(15559,9,11),(15917,9,12),(7100,10,10),(15615,10,11),(16380,10,12),(0x18eb70,10,23),(0x414a4,10,44),(0x1cc5d2,10,46),(0x7513c6,10,49),(0x2e5b3b,10,53),(0x2e0828,10,55),(7691,11,11),(15355,11,12),(7273,12,12),(0xdae4f,13,46),(0x4d7de,13,49),(0x1bb6e,13,53),(0x70c40,13,55),(62861,15,24),(0x3b93e,15,55),(0x26ef0,16,40),(1661,16,45),(0xe87aa,16,55),(0x90620,18,36),(616,18,43),(0x3064c,22,25),(0x7dd5b,22,36),(6396,22,43),(0x350ce,23,35),(0xba687,23,36),(1214,23,43),(0x2e9c5,24,35),(0x22250,24,36),(12430,25,39),(0x46321,25,49),(0x76989,25,50),(0x48a9f,25,54),(41875,29,44),(1307,32,38),(0x1c464,34,44),(0xdbf16,34,53),(0x14788d,34,56),(17764,35,38),(0x217fa4,35,49),(0x438544,35,52),(0x60b41,35,53),(73420,36,39),(0x1b266,36,45),(0x3442f0,36,49),(0x3ab8e6,36,52),(0x5463a,36,53),(0xee184,36,55),(22506,37,43),(136,38,38),(1966,39,43),(8400,39,56),(0x173fad,40,44),(0x66c1d,40,54),(0x20a15,43,46),(0x21178,43,49),(96050,43,50),(34536,43,53),(41419,43,55),(0xb304d,44,46),(0x804c6,45,54),(0x804a9,46,50),(0x7d4c5,50,55),(0xe9221,50,56),(0x14e9af,53,56),(0x44dad,54,54),(0x372776,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(52245,![1,3,-3,0,-4,2,-2,-3,2,2,-2,1,1]),(304,![13,31,-26,0,-40,16,-18,-31,21,15,-23,13,9]),(219,![21,-6,-20,0,5,-5,-19,1,15,23,40,-6,-32]),(50183,![1,1,-2,0,-3,3,4,3,1,-1,1,-4,-1]),(826,![5,-8,-14,0,14,3,-27,31,8,19,-12,-21,40])]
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
theorem conclusion : AffineWireTree.Solves t2061 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2061

namespace W113Vega13.C04.N2062
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2062
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2062.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,31612,0x210110100100,[.raw 2 0x3dd77df 8 0x13102012f020304]⟩,⟨2,94516,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,0x330b5,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013802]⟩,⟨2,74121,0x101201010011,[.raw 2 0x377ddf5 27 0x23350530052f052c012b0a1d06190218021708101e032d17013802]⟩,⟨2,72469,0x2010110101100,[.raw 2 0x3dd775f 6 0x13802012f02]⟩,⟨2,0x26d31,0x1010210101100,[.raw 2 0x1df775f 27 0x1380223350530052f052c012b0a1d06190218021708101e032d17]⟩,⟨2,0x1dac5,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,77042,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013202]⟩,⟨2,39098,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,63155,0x110001000211,[.raw 2 0x35fdff5 24 0x13702012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,58342,0x110001001211,[.raw 2 0x35fdf75 35 0x137020304323601af3501e13101af2e01af2d0e2b0c290c26461901e618140d05ee17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2062.length) := [(17063,0,0),(33122,0,1),(33253,0,2),(34001,0,3),(34458,0,4),(33706,0,5),(33737,0,6),(34122,0,7),(33798,0,8),(34121,0,9),(34001,0,10),(33723,0,11),(33948,0,12),(17235,1,1),(34295,1,2),(33698,1,3),(33138,1,4),(33776,1,5),(33743,1,6),(34326,1,7),(34008,1,8),(34705,1,9),(34647,1,10),(33465,1,11),(33556,1,12),(17040,2,2),(33714,2,3),(32601,2,4),(34054,2,5),(34196,2,6),(33535,2,7),(33986,2,8),(33786,2,9),(33265,2,10),(34524,2,11),(34803,2,12),(16916,3,3),(34050,3,4),(33734,3,5),(33748,3,6),(33747,3,7),(33699,3,8),(33744,3,9),(33718,3,10),(33731,3,11),(33754,3,12),(0x8d24d,3,19),(0x93837,3,21),(0xa3859,3,28),(0x8f906,3,29),(0x8c3e8,3,32),(0x1504ca,3,33),(44568,3,38),(0x4e72df,3,47),(0xc0d8d,3,54),(16725,4,4),(34007,4,5),(34083,4,6),(33212,4,7),(33925,4,8),(33761,4,9),(32538,4,10),(34585,4,11),(35628,4,12),(0x139f8d,4,44),(0x54854,4,46),(0xf03a4,4,49),(0x79f25,4,52),(0x40281e,4,56),(17092,5,5),(33985,5,6),(33716,5,7),(33992,5,8),(32974,5,9),(34312,5,10),(33713,5,11),(32431,5,12),(16938,6,6),(33617,6,7),(33777,6,8),(32884,6,9),(33686,6,10),(33962,6,11),(33231,6,12),(16643,7,7),(33854,7,8),(34141,7,9),(33216,7,10),(33597,7,11),(34352,7,12),(0x4da50,7,34),(0x58d62f,7,35),(16982,8,8),(33552,8,9),(34412,8,10),(33349,8,11),(32509,8,12),(17873,9,9),(34277,9,10),(32324,9,11),(33897,9,12),(17008,10,10),(33106,10,11),(33170,10,12),(0x34e37,10,24),(47205,10,43),(0xb6202,10,44),(0x13ea32,10,49),(0x1248e6,10,53),(17278,11,11),(33877,11,12),(241,11,43),(0x8ddb7,11,55),(17438,12,12),(0xd08b3,13,55),(0x24f98,16,35),(4893,16,43),(59707,16,55),(10579,17,43),(0x10eebc,18,36),(7536,18,43),(29443,19,43),(0x393ce,22,36),(0x453b1,24,35),(1821,25,39),(0x3201b,25,47),(0x7625c,25,50),(2797,28,43),(5975,29,43),(0xea3e8,29,53),(13512,32,43),(0x957c1,32,53),(18592,32,55),(0xb9a23,34,40),(59698,34,43),(0x1df9bf,34,48),(0xe61c7,34,53),(0xde3d4,34,56),(33265,35,39),(13940,35,42),(0xa4192,35,44),(0x3debf6,35,47),(0x1a9f3d,35,48),(0x27e31,35,49),(0x6dab3,35,52),(0x2e5ab4,35,53),(10892,36,39),(0x1e28ec,36,44),(0x292a2d,36,53),(0x16ca78,36,55),(0x117e1a,36,56),(9406,39,40),(848,39,43),(0x16c313,40,44),(0x76c08,40,56),(1690,42,43),(60213,43,55),(0x6c193,44,44),(0x6b918,44,46),(0xe99ff,44,55),(26005,45,50),(0x33646,45,54),(0x2ffd8e,47,53),(0x717dc,47,55),(0x92c6e,48,55),(0xf5db0,50,53),(37522,50,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1a030,![1,1,-2,0,-4,1,0,-2,1,0,-2,1,2]),(119,![6,14,-18,0,-40,12,4,-24,12,3,-24,6,25]),(472,![1,18,-19,0,-28,13,-6,4,23,36,39,-36,-40]),(1416,![6,11,2,0,7,-26,-18,9,-15,40,-6,-17,31])]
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
theorem conclusion : AffineWireTree.Solves t2062 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2062

namespace W113Vega13.C04.N2067
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2067
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2067.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,51795,0x1001010120001,[.raw 2 0x1f777fd 28 0x13b0219370b2b0127052601fa2414213c20321d3c0d03f40302ac15]⟩,⟨2,74813,0x1001020110001,[.raw 2 0x1f7f5fd 15 0x13b02192c012b012632243203190b]⟩,⟨2,52013,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,45941,0x1001201110000,[.raw 2 0x1f7d5ff 32 0x13602193b0a37193523343231192e0f2c022b502414220c1f0e1d02ac035f1b]⟩,⟨2,78001,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x136020133020304]⟩,⟨2,13795,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x136020134020304]⟩,⟨2,19071,0x1000120110100,[.raw 2 0x1fdf5df 15 0x193b012b012632241909012c020304]⟩,⟨2,85926,0x1000120111100,[.raw 2 0x1fdf55f 15 0x193b012b012632243203190b012c02]⟩,⟨2,83136,0x1002010100110,[.raw 2 0x1ff77d7 15 0x193b012b012719070135020a020306]⟩,⟨2,12038,0x1002010101110,[.raw 2 0x1ff7757 15 0x193b012b0127320319090135020a04]⟩,⟨2,62810,0x1011010200110,[.raw 2 0x1d77fd7 11 0x1938012b01271907013002]⟩,⟨2,86156,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013202]⟩,⟨2,95393,0x101001020011,[.raw 2 0x377dff5 15 0x13a021938012b012632243203190b]⟩,⟨2,92308,0x201001010011,[.raw 2 0x3f7ddf5 10 0x13a020131020c020306]⟩,⟨2,12064,0x110120100100,[.raw 2 0x35df7df 8 0x131020139020304]⟩,⟨2,14035,0x1001101210000,[.raw 2 0x1f5ddff 29 0x13602193b053a1934192c012b3c236e220a20181f0216020f64035519]⟩,⟨2,20644,0x110121000110,[.raw 2 0x35ddfd7 15 0x192c012b012632241909013b020304]⟩,⟨2,65104,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,34955,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x139020131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2067.length) := [(7968,0,0),(15018,0,1),(15087,0,2),(15554,0,3),(16020,0,4),(14995,0,5),(16191,0,6),(15350,0,7),(15377,0,8),(15400,0,9),(15455,0,10),(15826,0,11),(15904,0,12),(6842,1,1),(15061,1,2),(15808,1,3),(15298,1,4),(16495,1,5),(14519,1,6),(16786,1,7),(15866,1,8),(15811,1,9),(16105,1,10),(15654,1,11),(15708,1,12),(7484,2,2),(15815,2,3),(15071,2,4),(15382,2,5),(16468,2,6),(15753,2,7),(15671,2,8),(15788,2,9),(15930,2,10),(16093,2,11),(16063,2,12),(7643,3,3),(15589,3,4),(15304,3,5),(15327,3,6),(15236,3,7),(15359,3,8),(15303,3,9),(15283,3,10),(15324,3,11),(15279,3,12),(0x3fb99,3,31),(0x1f6628,3,36),(0x9a9fb,3,47),(0xd7c18,3,48),(0x9afba,3,51),(0xb6af7,3,53),(8064,4,4),(14567,4,5),(16935,4,6),(15024,4,7),(15287,4,8),(15222,4,9),(15389,4,10),(16110,4,11),(16204,4,12),(8284,5,5),(14080,5,6),(15253,5,7),(15860,5,8),(15925,5,9),(15361,5,10),(14473,5,11),(14195,5,12),(8118,6,6),(15605,6,7),(14737,6,8),(14360,6,9),(15186,6,10),(16217,6,11),(16655,6,12),(7407,7,7),(15316,7,8),(15521,7,9),(15167,7,10),(15182,7,11),(15016,7,12),(7696,8,8),(15624,8,9),(15387,8,10),(14997,8,11),(14832,8,12),(7703,9,9),(15265,9,10),(14888,9,11),(14873,9,12),(7565,10,10),(15105,10,11),(15241,10,12),(0x8766d,10,35),(2993,10,39),(0x33f74,10,44),(0x11c5e4,10,46),(0x6c425,10,51),(7866,11,11),(16040,11,12),(8041,12,12),(8361,12,43),(0x545ee,12,52),(0xb9a35,12,59),(0x408a6,13,45),(0x45ace,13,53),(13435,14,43),(0x69cd3,15,50),(0x1b430,17,54),(754,18,43),(70117,18,59),(0x20b2a,22,55),(0x3613b,23,36),(0x865f1,24,36),(99057,24,54),(0x3703b,25,54),(55604,31,36),(67486,32,32),(0x757c6,32,34),(0x6b397,32,36),(0x5a1f5,32,52),(0x33f6b,32,54),(81436,32,59),(57467,35,38),(47425,35,43),(0x1c9e58,35,46),(0x13e2f5,35,52),(0x11521a,35,53),(0x29954a,35,55),(0xa0978,36,36),(0x39a7e,36,45),(0x15aee3,36,46),(0x208efd,36,49),(0x232f06,36,53),(2556,39,43),(4145,40,55),(12,43,43),(46153,43,45),(18267,43,46),(24239,43,52),(27532,43,53),(4079,43,54),(0x8371d,44,44),(0x8b6e1,44,46),(0xcec70,45,55),(17348,45,59),(0x161b26,46,55),(0x2632a,46,57),(22445,47,47),(0x23477,48,50),(0x48b15,50,53),(0x1efe8,50,54),(0xb7238,50,57),(0xec57a,52,52),(386,52,59),(0x20fd3,53,59),(0x60789,54,58),(80491,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(72542,![2,1,-1,0,2,1,-3,-4,-1,-1,0,2,1]),(139,![13,-11,10,0,25,-36,40,-4,-14,-17,-3,23,30]),(1326,![6,-40,6,0,19,8,-25,22,-1,-8,3,1,6]),(42,![5,19,9,0,-12,-9,-16,11,40,-39,-32,-17,30])]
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
theorem conclusion : AffineWireTree.Solves t2067 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2067

namespace W113Vega13.C04.N2068
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2068
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2068.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x4545793a51aa5c51ae,0x1001010110021,[.raw 2 0x1f775fd 27 0x323a193837371e34012b32243c22021d021a18190a167317013b02]⟩,⟨2,0x1b991682ddad28b156,0x1001210110001,[.raw 2 0x1f775fd 14 0x1370135012e022402230a013b02]⟩,⟨2,0x46efe2eabe0a1c78ae,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013202]⟩,⟨2,0x1f0207e60980e608b8,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x17f1f58ebf50d6addc,0x1210010000111,[.raw 2 0x1df7fd5 12 0x13402013a01320131020308]⟩,⟨2,0x858431667a94366f8,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x136020134020304]⟩,⟨2,0x120ada95edad653cb0,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13202013402]⟩,⟨2,0x1978b3222a17b68b42,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x136020133020304]⟩,⟨2,0x16971100b55e9e8caa,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x8d269e423cdf63efa2,0x101001020011,[.raw 2 0x377dff5 15 0x13a021938012b012632243203190b]⟩,⟨2,0x260cfb21b86262e878,0x101001010021,[.raw 2 0x377ddfd 15 0x13a021938012b012732243203190b]⟩,⟨2,0x6512060752a6b47a10,0x110201001110,[.raw 2 0x35fdf57 14 0x13b0201370135012e022402230a]⟩,⟨2,0x46d8b3489eed0270,0x110101001120,[.raw 2 0x35ddf5f 27 0x13b02323a193837371e34012b32243c22021d021a18190a167317]⟩,⟨2,0x30e71131a4ff013b98,0x1011010200110,[.raw 2 0x1d77fd7 11 0x1938012b01271907013002]⟩,⟨2,0x30adae4f3f8536c42,0x111011000012,[.raw 2 0x3575ff7 6 0x12c02012d02]⟩,⟨2,0x4794ca68306e8658c,0x110012001111,[.raw 2 0x35f7f55 8 0x133020304013602]⟩,⟨2,0x1c4c161d3617eec602,0x110120101100,[.raw 2 0x35df75f 8 0x131020304013902]⟩,⟨2,0x4f89d1371dc476c94,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x20a5128db5865005c4,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0xae3f25b2a4aabdbde,0x1010110101120,[.raw 2 0x1dd775f 15 0x1938012b012732243203190b013a02]⟩,⟨2,0x26d4410273deafd2e,0x1001011010021,[.raw 2 0x1f75dfd 8 0x13902013b022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2068.length) := [(0x124d53d63bd6e647e0,3,13),(0xe11bf86dc9b22468c,3,29),(0x450c00aff7ddc80d8,3,33),(0xc268698309e062d282,3,45),(0x302c7f4b0982abe29e2,3,52),(0x4e307b23a9a4385c4ba,3,53),(0xaf2581ce4eff640e4,10,43),(0x15feaea15b680a4e764,13,35),(0xdae692f1934f9067de,13,46),(0xb2f42d1a7d5dcf3b94,13,53),(0x108c8ba12123918c0ec,14,36),(0x1f498d3c934a91ff86,14,56),(0x15f76a20443c31ee4,14,57),(0x56f56e74d992241a3c,15,32),(0x1a53f647435e5e0a7c,15,35),(0xecb30552c70345d16c,16,35),(0x131e56119dfcfdb8dfe,22,56),(0x6ec39a1bd2e4759adc,24,54),(0x1868f15f7a6a6804636,25,54),(0xd79159bc53ab2c4128,29,35),(0xad9aab17096bfb12e0,29,59),(0xd21ad74b3d54a0180,32,49),(0x912ed8572d12935da8,32,52),(0x106964f1e2a1cfffdec,32,53),(0x239d3a88b50a2f9c32,32,55),(0x1292f5074027ac791fc,32,56),(0x11fa00a119b50254c,34,43),(0xc0f1db5ead64b1d9e,35,41),(0x97dc3419c529f6cdf6,35,43),(0x1a38743588a02dbb01a,35,47),(0x3eca8adf1c2c7ed7f2,35,52),(0x7e616875f96912caeb2,35,55),(0x115f673db601dbda982,35,56),(0x92c583323d3345e90,36,38),(0x2a209f1fdede1bed24,36,39),(0x316dc4195abede426e8,36,44),(0x82a7b7e697f27f37a0,36,51),(0x98f1061996d14e6f54e,36,53),(0x461bc02bf0a09142d,38,57),(0x410877ebe9345bd01,39,54),(0xb949a1ea83cb88782f,40,55),(0x14cb5c563ec6a39e4a,43,44),(0x34a066dfa32b8252c9,43,46),(0x50f2b067ee6763482,43,49),(0x1d3f5ed7b183c655ac,43,52),(0x35e5addadddf81dc9a,43,53),(0x14c4d1ac13ece92f92,43,54),(0x5b00f3f95cdaf35d38,43,59),(0x290b151d54f1d80a05c,44,44),(0x20b049d9e9bf830e9d6,44,46),(0x7b1963555fae26c0e5,44,57),(0x1efe9a78d40ea8ca470,44,59),(0x270f73d10b54404a8e2,45,52),(0x35e23e7afc01bfdc5e9,45,55),(0x12c24ed143ad1c5c01f,45,58),(0x66b4ebd1e08f8117fe6,46,55),(0x1408e1c714766e91af5,46,56),(0x4c1f8b675eb677594d,46,59),(0xd535a5386abe4e8df3,47,52),(0x1db11e21076e32e3e80,47,58),(0x2f43ada65daef8f3b8,48,52),(0x1bd7d6e20af046ba07,49,59),(0x13ad1a65d0151071ea4,50,53),(0xce8decf59e8951163b,51,55),(0x36014a7ac448ecaf8ac,51,56),(0xf1f714ca0efc6b7cd,51,57),(0x251dee4e275c487ddc5,52,52),(0x4eb05b75fec0f18d96,52,59),(0x46ad8de6126d0764fc,53,55),(0x50bf962b183fdc677f9,53,56),(0x156e4485ba49f99a475,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2068 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2068

namespace W113Vega13.C04.N2069
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2069
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2069.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x21f9f0,0x210110100100,[.raw 2 0x3dd77df 8 0x13102012f020304]⟩,⟨2,0xa815eb9,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,0xa89497a,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x5bd0959,0x1010210101100,[.raw 2 0x1df775f 27 0x13a02233728350f30142f0f2c022b081f021e101d021a08135f17]⟩,⟨2,0x3ee2ea0,0x1011010001211,[.raw 2 0x1d77f75 17 0x12e0203041935012b012632243223190b]⟩,⟨2,0x3022320,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x53b682c,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013202]⟩,⟨2,0x27cd63d,0x110012001111,[.raw 2 0x35f7f55 8 0x133020304013602]⟩,⟨2,0xc548c5,0x1201001011011,[.raw 2 0x1f7dd75 8 0x12f020304013102]⟩,⟨2,0x6d0a176,0x1010210100110,[.raw 2 0x1df77d7 13 0x193a012b012919070135020304]⟩,⟨2,0x500ed83,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x571b69e,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x139020131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2069.length) := [(74809,0,0),(0x248af,0,1),(0x249a6,0,2),(0x248d4,0,3),(0x24ac2,0,4),(0x24874,0,5),(0x24870,0,6),(0x2481e,0,7),(0x248c3,0,8),(0x2485a,0,9),(0x2497d,0,10),(0x248fb,0,11),(0x24874,0,12),(74660,1,1),(0x24b19,1,2),(0x248d3,1,3),(0x24bd3,1,4),(0x24841,1,5),(0x247e1,1,6),(0x246ff,1,7),(0x24820,1,8),(0x247f9,1,9),(0x2496a,1,10),(0x249c4,1,11),(0x248c1,1,12),(74710,2,2),(0x248d9,2,3),(0x2449e,2,4),(0x24a1c,2,5),(0x24a86,2,6),(0x24a34,2,7),(0x24a39,2,8),(0x2498e,2,9),(0x24841,2,10),(0x247cb,2,11),(0x24772,2,12),(74873,3,3),(0x24910,3,4),(0x2490e,3,5),(0x248e1,3,6),(0x248f0,3,7),(0x24908,3,8),(0x248ef,3,9),(0x17503a4e0,3,10),(0x248f2,3,11),(0x24927,3,12),(0x2f0c55cc,3,20),(0xd90dc66,3,22),(0x60740b8,3,28),(0x926feb9,3,31),(0x3f25a4ab,3,32),(0x261501a2,3,37),(0x2481e041,3,44),(0xec7b45f5,3,52),(74071,4,4),(0x24c8f,4,5),(0x24abc,4,6),(0x24958,4,7),(0x24cce,4,8),(0x248fa,4,9),(0x2460b,4,10),(0x24801,4,11),(0x2476e,4,12),(0xc99c152,4,35),(74577,5,5),(0x24774,5,6),(0x2498c,5,7),(0x2474b,5,8),(0x24924,5,9),(0x24a39,5,10),(0x24836,5,11),(0x24b79,5,12),(74786,6,6),(0x248d4,6,7),(0x2473f,6,8),(0x24916,6,9),(0x249f1,6,10),(0x249d3,6,11),(0x24992,6,12),(74777,7,7),(0x24835,7,8),(0x248a4,7,9),(0x53e71773,7,10),(0x24aa5,7,11),(0x247f2,7,12),(0x21325b5f8,7,35),(0x17ae85675,7,58),(74651,8,8),(0x24929,8,9),(0x24824,8,10),(0x247fb,8,11),(0x24d5e,8,12),(74784,9,9),(0x24ac7,9,10),(0x24ac7,9,11),(0x2459c,9,12),(74192,10,10),(0x24752,10,11),(0x24df5,10,12),(0x31802f4d,10,48),(0x4bfe3c8,10,49),(0xca53dea8,10,52),(0x1b5452347,10,53),(0x48870b4e,10,55),(74616,11,11),(0x24c7b,11,12),(73422,12,12),(0x13103c23,12,56),(0x26f309c,13,35),(0x130ab4e,13,43),(0xc1cb3a,13,51),(0x7272b2c,13,53),(0x1a3f7a68,13,58),(0x180502d,14,43),(0x14c2fbff,15,35),(0x29bea95,15,43),(0x91a9a1d,15,58),(0x27a65b2,16,43),(0x6dc8487,16,45),(0x1e933cfd,16,53),(0x23f17d4b,16,58),(0x36a7347,19,35),(0x21aeff4,21,43),(0x578527c,25,35),(0x15958bb,29,43),(0x20d400,30,43),(0x91a4366,30,58),(0x3ed2bb,31,43),(0xa3582de,32,36),(0x1a0241,32,43),(0x3283edb,32,56),(0x1393f410,35,36),(0x17cfff3e,35,45),(0x20c08b09,35,50),(0x2d4e43c5,35,55),(0x82a95517,35,58),(0x466c7d2e,36,40),(0xc1804f,36,43),(0x28b02c9c,36,53),(0xca0a609,36,54),(0x48df791c,36,56),(0x3289b63e,36,58),(0x5022aa,37,43),(0x35174b,39,56),(0x22bd0c10,40,55),(0x9111b9,43,49),(0x1fecfba,43,58),(0x545397e,44,48),(0x1172a7f5,44,52),(0x7c2b681,44,53),(0x69e67ae9,44,56),(0x9ab4dee,44,58),(0x375d2200,45,55),(0x117be050,46,52),(0x40fa9402,46,55),(0x1167b328,49,58),(0x2be21fe8,51,52),(0x15523aa5,52,56),(0xb0340da,55,58),(0x2e9253b7,56,58),(0x2ba17205,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2a25e58,![1,2,-1,0,4,-2,1,3,-1,-2,2,-4,2]),(17347,![15,-21,27,0,27,-28,-40,-10,-25,-5,28,38,20]),(0x4d72f,![13,10,-13,0,4,18,-11,-23,18,-9,-40,-15,31]),(0xca282b6,![0,2,-1,0,0,-1,2,3,-1,1,0,-4,2]),(0x3c51ad,![5,-6,3,0,4,14,-6,-20,0,-1,-40,-5,35]),(0xd422e,![7,10,-16,0,-38,28,8,-7,28,-11,-5,12,-40]),(0x18c8d,![14,24,-21,0,-28,4,5,12,4,15,-31,-25,40])]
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
theorem conclusion : AffineWireTree.Solves t2069 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2069

namespace W113Vega13.C04.N2070
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2070
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2070.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x17f15afbd4dc8851bca1d4,0x1002100110100,[.raw 2 0x1fdf5df 36 0x1a0397d3801f53650355534232f282e282d0a2b121d52180212121102f21b012c020304]⟩,⟨2,0x163015589938ba0900be34,0x1002100111100,[.raw 2 0x1fdf55f 29 0x41391438053541322d2f1e2e0f2d022b0621041c24180a037d19012c02]⟩,⟨2,0x169206ce1785cdbcfe58f4,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013202]⟩,⟨2,0x22a6a62bd97d68327aba2,0x2110010001111,[.raw 2 0x35f7f55 8 0x134020304013602]⟩,⟨2,0x12d54eafa0f577f6299100,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x15525e70f33877371cce22,0x110012001111,[.raw 2 0x35f7f55 8 0x133020304013602]⟩,⟨2,0xff5cdd5106a883a6708c8,0x210100101100,[.raw 2 0x3ddf75f 10 0x1390201370133012f06]⟩,⟨2,0x821797d479f7b281ae5dc,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f0201390137013306]⟩,⟨2,0x100ea2929c63263bdd52c,0x1201001011011,[.raw 2 0x1f7dd75 8 0x12f020304013102]⟩,⟨2,0x3cac1be00a0bc312a94a0,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907013402]⟩,⟨2,0xe75c879360b74518377b0,0x1001011210011,[.raw 2 0x1f75df5 24 0x3290127022614210a1f1e1a66190a150a12029813013902]⟩,⟨2,0x31ed7950ba2551bd59b78,0x1201011010011,[.raw 2 0x1f75df5 10 0x1370133012f06013902]⟩,⟨2,0x36f9ffeee155e139d2ef8,0x1011010200110,[.raw 2 0x1d77fd7 11 0x1938012b01271907013002]⟩,⟨2,0x18f70154a9d8a9d00c6c70,0x110200101100,[.raw 2 0x35ff75f 35 0x1390201af3764364b35322f7d2e322c102b0127039024281f1e1d018c176e0d03c21b]⟩,⟨2,0x3ad3653eaef5173f8708,0x1001211010011,[.raw 2 0x1f75df5 35 0x1af3764364b35322f7d2e322c102b0127039024281f1e1d018c176e0d03c21b013902]⟩,⟨2,0x393f83e8ab0de0ab52560,0x100101200110,[.raw 2 0x37ddfd7 17 0x1935012b012732243223190b0138020304]⟩,⟨2,0x2933f1d0aa11b50452be0,0x1011010210001,[.raw 2 0x1d77dfd 11 0x138021930012b01271907]⟩,⟨2,0x129547de684da8e0eec70,0x102101000110,[.raw 2 0x37ddfd7 13 0x1935012b012719070138020304]⟩,⟨2,0xe8b34cf51015da221df0,0x102101001110,[.raw 2 0x37ddf57 13 0x1935012b012732031909013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2070.length) := [(0xa33c19f28032229574d898,3,13),(0x2487e159a03af630229a0,3,17),(0x80f4496b60a4d1652996e8,3,26),(0x16cae6a8714c6566923f8e,3,38),(0x57b1129fe082907498314,3,39),(0x14ec8becf8a4bd61a34130,13,32),(0x48a3a7d07de3c2bc8ab070,13,46),(0x60923ff902c545cccfc348,15,46),(0xea5da525c53414b321a0,15,52),(0x21b9234f6341e5071d1648,15,57),(0x1c7ce23e7c92ba9199574,16,43),(0xe7e0fc486dff7c6edc080,16,45),(0x1f8b1f095ddcc73b4f820,17,43),(0x13176389307e67394477ce,17,50),(0x6548605dc1bcc2f55ea6d0,17,57),(0x33a165dfcf4dec42b280c,18,45),(0x20687ca3e03d078cf02742,18,50),(0x1aeccc775331e255b73010,20,53),(0x2f722b11c64a7eb7821c0,21,44),(0x163de77923e022c57c4750,21,55),(0x24d4ba8535ca7efb153430,22,25),(0x11cd7c8adca8c5f627aad8,22,44),(0xa380545c41c8c0a9281d8,23,25),(0x74842cc83ccb518291dda8,23,36),(0x24c8a289dde380493e716,23,43),(0xc8ee122677264be9a5d6c,23,55),(0x39a478b057cb581dfa1a0,24,43),(0x94d82c8361c2d3eb99290,24,46),(0x131336123418029c33a0,25,25),(0x7879d1169f2d7db7787e0,25,36),(0x1c12880e29ac7f86efb640,25,40),(0x298668a022bdf1bb682040,25,44),(0x431b6dcae0ba717d5d3150,25,54),(0xb246b175fe284ae8b3fd10,26,36),(0x24bc4e61698c4439576710,26,46),(0x5ce8ec935f5b78c060c340,27,36),(0x130efcfc40bffb1550ede0,28,36),(0x14c5ecbe4dfa5ff4b5fa0,29,29),(0xcef22d8d8cbc718d0a298,29,56),(0x1450e93235d31b044b516,31,43),(0x130ded8976b76b2890250,31,56),(0xadeee829e84057857b4f80,32,36),(0x2bc30e2109529de71e268,32,43),(0x8d07775491d49d647f120,32,52),(0x1e8d61c50d91f6e0ff5408,32,53),(0x18c9347247d4aade61e5a8,32,55),(0xf480dd53236572bea22a,33,43),(0xe0008a17fce233e8047d0,36,41),(0x45da975e95d496b647c,38,38),(0x16f9e22ecc9d0f1b34ce,38,43),(0xadaca9a95946e8009534,38,46),(0x6411b44de5a7063f9403,39,43),(0x56ce14f94458fd44fc3c0,39,56),(0x3a717ca9b3b76520792508,40,55),(0x35e5229d37365ae2477a4,41,46),(0x4da3243def7092d4a9924,41,53),(0xa705e760305e4b60111c,42,43),(0xa803757c0e94390a2d04,42,56),(0xe19f41cc5e67b50c4990,42,57),(0x302df8329ddf49188d36,43,43),(0x199c331c4ebbf56aeed12,43,45),(0x4c8b757f0d68ec71f6144,43,54),(0x583a975c6d2d855596b968,44,44),(0x14550d6cb5bfb6378f278a,45,47),(0x3e85ac067ed894f5adcc,45,52),(0x9fb478017dee335d6b009c,45,55),(0x580c9c5923f046906a0686,45,57),(0x11284dab5ef7bc8e8be0b00,47,47),(0x3440daaf963c68267cad0c,52,52),(0x7d31f96fa8fb5ae2f79974,53,54),(0x3d75f6387c2d9115a94e6c,53,56),(0x25da2c8b9df95a623669cc,53,57),(0x603869dd111360ba316955,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2070 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2070

namespace W113Vega13.C04.N2072
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2072.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5ad3d83,0x1001010201110,[.raw 2 0x1f77f57 18 0x1380137012e022308013502240223020a08]⟩,⟨2,0x2342334,0x1002010101110,[.raw 2 0x1ff7757 14 0x1380137012e0223080135020a04]⟩,⟨2,0x7f02871,0x1210010000111,[.raw 2 0x1df7fd5 14 0x134020138013701350223020a0a]⟩,⟨2,0x9ec2f7b,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013202]⟩,⟨2,0x11f1845,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x14c1209,0x1011010201110,[.raw 2 0x1d77f57 23 0x1937192e012b01273223320a3203320f01350224022306]⟩,⟨2,0x8ed05c1,0x110120101100,[.raw 2 0x35df75f 8 0x131020304013902]⟩,⟨2,0x1b22170,0x110201001110,[.raw 2 0x35fdf57 16 0x138020a0401370135012e022402230a]⟩,⟨2,0x6f34384,0x1001010110021,[.raw 2 0x1f775fd 10 0x1390222040138020a04]⟩,⟨2,0x7c9807,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x70260d,0x1001210110001,[.raw 2 0x1f775fd 16 0x1370135012e022402230a0138020a04]⟩,⟨2,0x2a24018,0x101201010001,[.raw 2 0x377ddfd 21 0x135021937192e012b012764243223320a32033211]⟩,⟨2,0x130b49e,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0x42a3a9,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x136020134020304]⟩,⟨2,0x8dd25e5,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2072.length) := [(0x6c167,0,0),(0xd83c3,0,1),(0xd83f3,0,2),(0xd82f3,0,3),(0xd7ee5,0,4),(0xd81f2,0,5),(0xd7fb7,0,6),(0xd8537,0,7),(0xd8065,0,8),(0xd8128,0,9),(0xd82d6,0,10),(0xd80fa,0,11),(0xd8393,0,12),(0x6c3f4,1,1),(0xd8406,1,2),(0xd7fb4,1,3),(0xd7b4a,1,4),(0xd7c61,1,5),(0xd827c,1,6),(0xd8346,1,7),(0xd8190,1,8),(0xd8375,1,9),(0xd8435,1,10),(0xd8409,1,11),(0xd7f46,1,12),(0x6c441,2,2),(0xd84da,2,3),(0xd81c6,2,4),(0xd7f2c,2,5),(0xd8088,2,6),(0xd8434,2,7),(0xd7c7d,2,8),(0xd7b87,2,9),(0xd87f7,2,10),(0xd85e7,2,11),(0xd833a,2,12),(0x6c1ac,3,3),(0xd854e,3,4),(0xd854a,3,5),(0xd7f88,3,6),(0xd820a,3,7),(0xd7deb,3,8),(0xd7bef,3,9),(0x5afe8e21,3,10),(0xd8681,3,11),(0xd7fee,3,12),(0x210d7e2a,3,13),(0x3d66860,3,32),(0x1365332ce,3,36),(0x16455292,3,52),(0x52b78387,3,54),(0x163c7585,3,56),(0x6c4c3,4,4),(0xd8876,4,5),(0xd82ea,4,6),(0xd82a0,4,7),(0xd812f,4,8),(0xd7f31,4,9),(0xd8223,4,10),(0xd7f43,4,11),(0xd8416,4,12),(0x6c6e5,5,5),(0xd8002,5,6),(0xd8479,5,7),(0xd8357,5,8),(0xd7c48,5,9),(0xd7cc6,5,10),(0xd7975,5,11),(0xd86f3,5,12),(0x6c32f,6,6),(0xd7df0,6,7),(0xd8423,6,8),(0xd86c9,6,9),(0xd821f,6,10),(0xd81e3,6,11),(0xd7c50,6,12),(0x6c11a,7,7),(0xd8240,7,8),(0xd7aa9,7,9),(0xd82bb,7,10),(0xd8161,7,11),(0xd80f0,7,12),(0x6c42b,8,8),(0xd8637,8,9),(0xd7e3b,8,10),(0xd7e88,8,11),(0xd800a,8,12),(0x6c7b8,9,9),(0xd7daa,9,10),(0xd85da,9,11),(0xd7e13,9,12),(0x6c523,10,10),(0xd8580,10,11),(0xd8081,10,12),(0x4252efc,10,24),(0x3dcad11b,10,35),(0xbfc2ecf,10,45),(0x6839bc82,10,46),(0xcec810ed,10,49),(0x6d1853c,10,52),(0x10366ef36,10,53),(0x71c578c6,10,56),(0x6c4a1,11,11),(0xd8505,11,12),(0x6c1db,12,12),(0x7fe6ed7,12,43),(0x313e148,13,32),(0xa7a49ff,13,45),(0x5250dfdb,13,46),(0x4ecc8b9,13,53),(0x2424b,14,43),(0xd022e03,32,35),(0x5528f1,32,43),(0x4e491e6,32,52),(0x17a78076,32,55),(0x25c56cda,34,56),(0x8bc38f18,35,36),(0x4230e5c,35,38),(0x527f5b6,35,43),(0xb55849dc,35,46),(0x29d72b5,35,49),(0x9f26c1a,35,53),(0x226490e1,35,54),(0xa5e27dfa,35,55),(0x5f51719e,35,57),(0x7c56ba1,36,38),(0xeacefe64,36,46),(0x3c92d801,36,49),(0x6b229957,36,52),(0xd147a,38,43),(0x6f7e34,40,55),(0x4a1e0a7,43,46),(0x3c87691,43,49),(0x36ff601,43,50),(0x2435995,43,54),(0x4548e98,43,56),(0x3a8f76a1,45,55),(0xcd6cd52b,46,55),(0xf39e3a9,46,56),(0xe165311,49,56),(0x3870775,50,52),(0x12564b5c,50,57),(0xbfd7cc,51,55),(0x1ab1df38,52,56),(0x44ff4f54,53,54),(0x5cf949,53,55),(0x15f47d6c,53,56),(0x2bc212a6,54,55),(0x2ebdab2f,54,57),(0x1b085adc,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xe6d1a4,![1,-2,1,1,4,-1,0,-1,-2,-1,0,1,1]),(0xfb0ba,![17,18,-7,21,0,-16,5,-6,6,4,-17,-25,40]),(0x14d362,![16,7,-8,-29,1,18,-1,6,-40,18,5,-10,12]),(0x1103ba,![2,-17,6,-3,16,-9,-16,-25,-7,4,-6,40,18]),(0x193280,![1,-1,-2,-1,0,1,0,0,0,1,1,2,-4]),(0x5a8b3,![10,-20,-8,3,14,40,-22,14,0,-28,-12,-7,8]),(0x1380aa,![21,-12,-13,-17,14,7,-16,-31,6,-11,-12,40,-8]),(0x520a0,![21,18,-15,-25,-26,4,-29,13,28,-4,-30,-22,40]),(0x118ac8,![5,27,10,-1,-34,-40,-3,6,13,-2,10,26,-20]),(0x3447a,![14,6,24,25,-2,10,-22,13,-27,-40,6,11,16]),(0x27dee,![8,2,-18,7,-7,9,16,40,9,-23,-4,-21,13]),(0x1fa4a64,![1,2,-2,-2,-1,0,1,-1,0,3,-4,-2,0]),(0x23ffd,![7,16,-19,-18,-15,4,5,-11,4,30,-40,-16,5]),(0x5a903,![3,-7,-15,-5,-6,-9,-5,-26,-2,34,-6,40,-6]),(0x664d4,![2,-16,-1,16,16,14,6,9,-22,-19,29,24,-40]),(0x3b90e5,![16,31,27,-10,-20,-24,-9,5,-40,7,26,3,6])]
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
theorem conclusion : AffineWireTree.Solves t2072 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2072

namespace W113Vega13.C04.N2073
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2073
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2073.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x9fa07004293bdb646a,0x210100101100,[.raw 2 0x3ddf75f 21 0x13902053805340530052f052c02190418040d0f11]⟩,⟨2,0xceb004e42844977c3a,0x110100201100,[.raw 2 0x35dff5f 24 0x1390203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x113a73cdbf215953eb4,0x110201001110,[.raw 2 0x35fdf57 16 0x138020a0401370135012e022402230a]⟩,⟨2,0x5f7aca85285c2081b4,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013202]⟩,⟨2,0x3d340cfa95823a6052,0x2110010001111,[.raw 2 0x35f7f55 8 0x134020304013602]⟩,⟨2,0xafc25e2cd54e56a5e2,0x1210010000111,[.raw 2 0x1df7fd5 34 0x13402193964380196374b351932192f322c012b012601c82314200a1d141c01c81b]⟩,⟨2,0x4ac6b6602f759afb10,0x110012001111,[.raw 2 0x35f7f55 8 0x133020304013602]⟩,⟨2,0x830d85379e72d4528e,0x1001010201110,[.raw 2 0x1f77f57 18 0x1380137012e022308013502240223020a08]⟩,⟨2,0x23c975f52c3e99c70e,0x1001011210011,[.raw 2 0x1f75df5 24 0x3290127022614210a1f1e1a66190a150a12029813013902]⟩,⟨2,0xbe2b3431980d663268,0x1201011010011,[.raw 2 0x1f75df5 21 0x53805340530052f052c02190418040d0f11013902]⟩,⟨2,0x3ec7c570ed68fdbc62,0x1002010101110,[.raw 2 0x1ff7757 14 0x1380137012e0223080135020a04]⟩,⟨2,0x6cac172af255767634,0x110200101100,[.raw 2 0x35ff75f 33 0x139021e383c371e361e353c2e052c062b01290182240a1f0c1d3c17300d01b41b]⟩,⟨2,0x28a9aef66bad0767e2,0x1001210110001,[.raw 2 0x1f775fd 16 0x1370135012e022402230a0138020a04]⟩,⟨2,0x1e43f8d5cacb74b1cc,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2073.length) := [(0x2bb8e71fa4fc962fa30,3,15),(0x15a47583fa88fc60be8,3,16),(0xfebd6b398496ba2738,3,17),(0x77270316d0816b333e,3,38),(0x6651846f8ff2418e84,10,38),(0x4e615ac6a34b2a15ec,12,43),(0x17018ea8d390230484,13,13),(0xb09bb26646cb137eb0,13,32),(0x89b60b6399a96c150,13,38),(0x54d8fd7da34abe3eb7a,13,46),(0x1a44b3a536febbe5f62,13,53),(0x394ae3083d9968f9c14,13,56),(0x398fa07eb97c9d02218,14,55),(0x10de58de72f9b93acea,15,45),(0xa9d69e2f8744db1d10,15,46),(0x662366ed8721762fd8,16,46),(0xd366590044ab80ec50,16,53),(0xf4e31519ec13cd54cc,17,57),(0x10ae91b209e26d5dc30,21,36),(0x1235d86f52518b2486,21,43),(0xabc152413bdda9a8f2,21,44),(0x33e31ed08b31eb761c,22,31),(0xb786f17fc29325200,22,53),(0xb0e0818ac910817f64,22,56),(0xf8ae57e83b42175d08,23,25),(0x1fb25c51682dd89390c,23,36),(0x5b645fafbb66e54e8,23,55),(0x17770fe1152d70eaf56,24,45),(0x2227b8efb8d612aa1c,25,40),(0x3d695bd83f5223a2d0c,25,54),(0x8241726a9a1f913dae,25,56),(0x2a04095f2b7b1931140,26,46),(0x5e9315e1214c5a608,27,36),(0x168af197786bce640a0,29,32),(0x4f028565a7db9bc368,29,46),(0x159ffab2960ea2e2,29,51),(0x176da512ced1406fd52,29,53),(0x135484e47d749b52856,29,56),(0xf28937d6da04beb4f0,31,36),(0x404d6a1be39eda5e22,31,44),(0x118abeb4fd48f814ef8,31,46),(0x55bfcb1e0271347d2c,31,55),(0x11514696d9984e68d08,32,34),(0x832a7f476aff83822,32,43),(0xf77af7997bab14eda,32,55),(0x2a1f0564c1301e26062,32,57),(0x22b5e9cec4b9ff20a62,33,52),(0x46ce97008f005086984,34,56),(0x1cb55ce6ad73b4b23a,35,43),(0x186a7e6d55e1115f44,36,38),(0x4e29f381c91ca8f854,36,39),(0x1912096c0c4321c1dc,36,42),(0x139884d3f4832e9ac4,36,43),(0x375c9076914ab9361,38,43),(0x1c6daa6631ba44819a,38,52),(0x346c01837f442e5e12,38,55),(0x1c69365efd673855c,38,57),(0x41de69d93c643538d,39,43),(0x825dd5a9a9208a72d4,41,46),(0x139bf9b888e869215c,41,53),(0x192fc3ae6c9229a289,41,56),(0x10115da3cc773c9144,42,57),(0x38286a7d3bc8069cb,43,43),(0x1f23fe9460c0f212d6,43,50),(0x86c605fc020d2c7f0,43,54),(0x362862711c66c17d02,43,56),(0x552b568e3d19baac,43,57),(0xe3a48fe7a4696c1b4c,44,44),(0x2d4478465688b86d0d4,44,46),(0x4b6f74ee06b741b02d,45,47),(0x28c2382dec056c3af4e,45,55),(0x4867f8d5f4f8f680e6d,46,55),(0x1d6de5996ed10418b7a,47,47),(0x2e41d74a409f4f6c5fa,47,52),(0x616e3dc2879822d153,48,54),(0x703fc81d9a0e862eddc,50,53),(0x37d5cb7ccc07985b2f9,52,52),(0x1c3b5aa8551f97d7c24,53,57)]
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
theorem conclusion : AffineWireTree.Solves t2073 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2073

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve2073 : AffineWireTree.Solves t2073 goal := N2073.conclusion
theorem solve2072 : AffineWireTree.Solves t2072 goal := N2072.conclusion
theorem solve2071 : AffineWireTree.Solves t2071 goal := AffineWireTree.combine t2071 l2071 goal solve2072 solve2073
theorem solve2070 : AffineWireTree.Solves t2070 goal := N2070.conclusion
theorem solve2069 : AffineWireTree.Solves t2069 goal := N2069.conclusion
theorem solve2068 : AffineWireTree.Solves t2068 goal := N2068.conclusion
theorem solve2067 : AffineWireTree.Solves t2067 goal := N2067.conclusion
theorem solve2066 : AffineWireTree.Solves t2066 goal := AffineWireTree.combine t2066 l2066 goal solve2067 solve2068
theorem solve2065 : AffineWireTree.Solves t2065 goal := AffineWireTree.combine t2065 l2065 goal solve2066 solve2069
theorem solve2064 : AffineWireTree.Solves t2064 goal := AffineWireTree.combine t2064 l2064 goal solve2065 solve2070
theorem solve2063 : AffineWireTree.Solves t2063 goal := AffineWireTree.combine t2063 l2063 goal solve2064 solve2071
theorem solve2062 : AffineWireTree.Solves t2062 goal := N2062.conclusion
theorem solve2061 : AffineWireTree.Solves t2061 goal := N2061.conclusion
theorem solve2060 : AffineWireTree.Solves t2060 goal := AffineWireTree.combine t2060 l2060 goal solve2061 solve2062
theorem solve2059 : AffineWireTree.Solves t2059 goal := AffineWireTree.combine t2059 l2059 goal solve2060 solve2063
theorem solve2058 : AffineWireTree.Solves t2058 goal := N2058.conclusion
theorem solve2057 : AffineWireTree.Solves t2057 goal := N2057.conclusion
theorem solve2056 : AffineWireTree.Solves t2056 goal := AffineWireTree.combine t2056 l2056 goal solve2057 solve2058
theorem solve2055 : AffineWireTree.Solves t2055 goal := N2055.conclusion
theorem solve2054 : AffineWireTree.Solves t2054 goal := N2054.conclusion
theorem solve2053 : AffineWireTree.Solves t2053 goal := AffineWireTree.combine t2053 l2053 goal solve2054 solve2055
theorem solve2052 : AffineWireTree.Solves t2052 goal := AffineWireTree.combine t2052 l2052 goal solve2053 solve2056
theorem solve2051 : AffineWireTree.Solves t2051 goal := N2051.conclusion
theorem solve2050 : AffineWireTree.Solves t2050 goal := AffineWireTree.combine t2050 l2050 goal solve2051 solve2052
theorem solve2049 : AffineWireTree.Solves t2049 goal := N2049.conclusion
theorem solve2048 : AffineWireTree.Solves t2048 goal := N2048.conclusion
theorem solve2047 : AffineWireTree.Solves t2047 goal := N2047.conclusion
theorem solve2046 : AffineWireTree.Solves t2046 goal := AffineWireTree.combine t2046 l2046 goal solve2047 solve2048
theorem solve2045 : AffineWireTree.Solves t2045 goal := AffineWireTree.combine t2045 l2045 goal solve2046 solve2049
theorem solve2044 : AffineWireTree.Solves t2044 goal := N2044.conclusion
theorem solve2043 : AffineWireTree.Solves t2043 goal := AffineWireTree.combine t2043 l2043 goal solve2044 solve2045
theorem solve2042 : AffineWireTree.Solves t2042 goal := AffineWireTree.combine t2042 l2042 goal solve2043 solve2050
theorem solve2041 : AffineWireTree.Solves t2041 goal := N2041.conclusion
theorem solve2040 : AffineWireTree.Solves t2040 goal := AffineWireTree.combine t2040 l2040 goal solve2041 solve2042
theorem solve2039 : AffineWireTree.Solves t2039 goal := N2039.conclusion
theorem solve2038 : AffineWireTree.Solves t2038 goal := N2038.conclusion
theorem solve2037 : AffineWireTree.Solves t2037 goal := AffineWireTree.combine t2037 l2037 goal solve2038 solve2039
theorem solve2036 : AffineWireTree.Solves t2036 goal := AffineWireTree.combine t2036 l2036 goal solve2037 solve2040
theorem solve2035 : AffineWireTree.Solves t2035 goal := AffineWireTree.combine t2035 l2035 goal solve2036 solve2059
theorem solve2034 : AffineWireTree.Solves t2034 goal := N2034.conclusion
theorem solve2033 : AffineWireTree.Solves t2033 goal := N2033.conclusion
theorem solve2032 : AffineWireTree.Solves t2032 goal := AffineWireTree.combine t2032 l2032 goal solve2033 solve2034
theorem solve2031 : AffineWireTree.Solves t2031 goal := N2031.conclusion
theorem solve2030 : AffineWireTree.Solves t2030 goal := N2030.conclusion
theorem solve2029 : AffineWireTree.Solves t2029 goal := AffineWireTree.combine t2029 l2029 goal solve2030 solve2031
theorem solve2028 : AffineWireTree.Solves t2028 goal := AffineWireTree.combine t2028 l2028 goal solve2029 solve2032
theorem solve2027 : AffineWireTree.Solves t2027 goal := AffineWireTree.combine t2027 l2027 goal solve2028 solve2035
end W113Vega13.C04

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C04 FlatVega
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 4 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = false
      rw [pair1]
      exact decide_eq_false (not_le.mpr h1)
    · change decide (11 / 50 ≤ pairMass w 2) = true
      rw [pair2]
      exact decide_eq_true h2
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
    have v0 : Valid t0 x := CanonicalCaseTable.valid 4 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 4412 := eval_mask w 4412 l0 (by decide +kernel)
    have v1792 : Valid t1792 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e1792 : evalLinear l1792 x = signedMass w 4413 := eval_mask w 4413 l1792 (by decide +kernel)
    have v1793 : Valid t1793 x := by
      refine push_valid 38 t1792 ⟨l1792, false⟩ x v1792 ?_
      change 0 ≤ evalLinear l1792 x
      rw [e1792]
      exact hpos 4413 (by decide)
    have e1793 : evalLinear l1793 x = signedMass w 5767 := eval_mask w 5767 l1793 (by decide +kernel)
    have v1794 : Valid t1794 x := by
      refine push_valid 38 t1793 ⟨l1793, false⟩ x v1793 ?_
      change 0 ≤ evalLinear l1793 x
      rw [e1793]
      exact hpos 5767 (by decide)
    have e1794 : evalLinear l1794 x = signedMass w 6739 := eval_mask w 6739 l1794 (by decide +kernel)
    have v1795 : Valid t1795 x := by
      refine push_valid 38 t1794 ⟨l1794, false⟩ x v1794 ?_
      change 0 ≤ evalLinear l1794 x
      rw [e1794]
      exact hpos 6739 (by decide)
    have e1795 : evalLinear l1795 x = signedMass w 5766 := eval_mask w 5766 l1795 (by decide +kernel)
    have v1871 : Valid t1871 x := by
      refine push_valid 38 t1795 ⟨negLinear l1795, true⟩ x v1795 ?_
      change 0 < evalLinear (negLinear l1795) x
      rw [evalLinear_neg, e1795]
      exact neg_pos.mpr (hneg 5766 (by decide))
    have e1871 : evalLinear l1871 x = signedMass w 4699 := eval_mask w 4699 l1871 (by decide +kernel)
    have v1959 : Valid t1959 x := by
      refine push_valid 38 t1871 ⟨negLinear l1871, true⟩ x v1871 ?_
      change 0 < evalLinear (negLinear l1871) x
      rw [evalLinear_neg, e1871]
      exact neg_pos.mpr (hneg 4699 (by decide))
    have e1959 : evalLinear l1959 x = signedMass w 3207 := eval_mask w 3207 l1959 (by decide +kernel)
    have v2025 : Valid t2025 x := by
      refine push_valid 38 t1959 ⟨negLinear l1959, true⟩ x v1959 ?_
      change 0 < evalLinear (negLinear l1959) x
      rw [evalLinear_neg, e1959]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e2025 : evalLinear l2025 x = signedMass w 3271 := eval_mask w 3271 l2025 (by decide +kernel)
    have v2026 : Valid t2026 x := by
      refine push_valid 38 t2025 ⟨l2025, false⟩ x v2025 ?_
      change 0 ≤ evalLinear l2025 x
      rw [e2025]
      exact hpos 3271 (by decide)
    have e2026 : evalLinear l2026 x = signedMass w 7303 := eval_mask w 7303 l2026 (by decide +kernel)
    have v2027 : Valid t2027 x := by
      refine push_valid 38 t2026 ⟨l2026, false⟩ x v2026 ?_
      change 0 ≤ evalLinear l2026 x
      rw [e2026]
      exact hpos 7303 (by decide)
    exact solve2027 x (fun j => hw.nonneg _) (weights_mass w hw) v2027
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
