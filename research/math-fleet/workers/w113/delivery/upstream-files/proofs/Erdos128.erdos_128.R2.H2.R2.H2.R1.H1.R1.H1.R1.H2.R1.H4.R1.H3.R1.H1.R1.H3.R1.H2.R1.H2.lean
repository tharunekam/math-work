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
def t2074 := AffineClosure.negative t2026 l2026
def l2074 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2075 := AffineClosure.positive t2074 l2074
def t2076 := AffineClosure.negative t2074 l2074
def l2076 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2077 := AffineClosure.positive t2076 l2076
def l2077 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2078 := AffineClosure.positive t2077 l2077
def l2078 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t2079 := AffineClosure.positive t2078 l2078
def t2080 := AffineClosure.negative t2078 l2078
def l2080 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2081 := AffineClosure.positive t2080 l2080
def l2081 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t2082 := AffineClosure.positive t2081 l2081
def t2083 := AffineClosure.negative t2081 l2081
def l2083 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t2084 := AffineClosure.positive t2083 l2083
def l2084 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t2085 := AffineClosure.positive t2084 l2084
def t2086 := AffineClosure.negative t2084 l2084
def t2087 := AffineClosure.negative t2083 l2083
def t2088 := AffineClosure.negative t2080 l2080
def l2088 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t2089 := AffineClosure.positive t2088 l2088
def t2090 := AffineClosure.negative t2088 l2088
def l2090 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1]
def t2091 := AffineClosure.positive t2090 l2090
def t2092 := AffineClosure.negative t2090 l2090
def l2092 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t2093 := AffineClosure.positive t2092 l2092
def t2094 := AffineClosure.negative t2092 l2092
def t2095 := AffineClosure.negative t2077 l2077
def l2095 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t2096 := AffineClosure.positive t2095 l2095
def t2097 := AffineClosure.negative t2095 l2095
def l2097 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2098 := AffineClosure.positive t2097 l2097
def l2098 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t2099 := AffineClosure.positive t2098 l2098
def l2099 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2100 := AffineClosure.positive t2099 l2099
def l2100 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t2101 := AffineClosure.positive t2100 l2100
def l2101 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,-1,1,-1]
def t2102 := AffineClosure.positive t2101 l2101
def l2102 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t2103 := AffineClosure.positive t2102 l2102
def t2104 := AffineClosure.negative t2102 l2102
def t2105 := AffineClosure.negative t2101 l2101
def t2106 := AffineClosure.negative t2100 l2100
def l2106 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t2107 := AffineClosure.positive t2106 l2106
def t2108 := AffineClosure.negative t2106 l2106
def l2108 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t2109 := AffineClosure.positive t2108 l2108
def t2110 := AffineClosure.negative t2108 l2108
def t2111 := AffineClosure.negative t2099 l2099
def l2111 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t2112 := AffineClosure.positive t2111 l2111
def t2113 := AffineClosure.negative t2111 l2111
def l2113 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t2114 := AffineClosure.positive t2113 l2113
def t2115 := AffineClosure.negative t2113 l2113
def t2116 := AffineClosure.negative t2098 l2098
def l2116 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,1]
def t2117 := AffineClosure.positive t2116 l2116
def t2118 := AffineClosure.negative t2116 l2116
def l2118 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t2119 := AffineClosure.positive t2118 l2118
def t2120 := AffineClosure.negative t2118 l2118
def t2121 := AffineClosure.negative t2097 l2097
def l2121 : Linear 13 := ![1,1,-1,1,1,-1,-1,1,-1,1,1,-1,1]
def t2122 := AffineClosure.positive t2121 l2121
def l2122 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1]
def t2123 := AffineClosure.positive t2122 l2122
def t2124 := AffineClosure.negative t2122 l2122
def l2124 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2125 := AffineClosure.positive t2124 l2124
def l2125 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t2126 := AffineClosure.positive t2125 l2125
def t2127 := AffineClosure.negative t2125 l2125
def t2128 := AffineClosure.negative t2124 l2124
def t2129 := AffineClosure.negative t2121 l2121
def l2129 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t2130 := AffineClosure.positive t2129 l2129
def t2131 := AffineClosure.negative t2129 l2129
def l2131 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2132 := AffineClosure.positive t2131 l2131
def l2132 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,1,-1,-1]
def t2133 := AffineClosure.positive t2132 l2132
def t2134 := AffineClosure.negative t2132 l2132
def l2134 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2135 := AffineClosure.positive t2134 l2134
def t2136 := AffineClosure.negative t2134 l2134
def t2137 := AffineClosure.negative t2131 l2131
def t2138 := AffineClosure.negative t2076 l2076
def l2138 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2139 := AffineClosure.positive t2138 l2138
def l2139 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t2140 := AffineClosure.positive t2139 l2139
def t2141 := AffineClosure.negative t2139 l2139
def l2141 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2142 := AffineClosure.positive t2141 l2141
def t2143 := AffineClosure.negative t2141 l2141
def t2144 := AffineClosure.negative t2138 l2138
def l2144 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,1,-1,1,1,-1]
def t2145 := AffineClosure.positive t2144 l2144
def l2145 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t2146 := AffineClosure.positive t2145 l2145
def l2146 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2147 := AffineClosure.positive t2146 l2146
def l2147 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2148 := AffineClosure.positive t2147 l2147
def l2148 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t2149 := AffineClosure.positive t2148 l2148
def t2150 := AffineClosure.negative t2148 l2148
def l2150 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,-1,-1,1]
def t2151 := AffineClosure.positive t2150 l2150
def t2152 := AffineClosure.negative t2150 l2150
def l2152 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t2153 := AffineClosure.positive t2152 l2152
def t2154 := AffineClosure.negative t2152 l2152
def t2155 := AffineClosure.negative t2147 l2147
def t2156 := AffineClosure.negative t2146 l2146
def l2156 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t2157 := AffineClosure.positive t2156 l2156
def t2158 := AffineClosure.negative t2156 l2156
def t2159 := AffineClosure.negative t2145 l2145
def l2159 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t2160 := AffineClosure.positive t2159 l2159
def t2161 := AffineClosure.negative t2159 l2159
def l2161 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,-1,1,1,-1,1]
def t2162 := AffineClosure.positive t2161 l2161
def l2162 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2163 := AffineClosure.positive t2162 l2162
def t2164 := AffineClosure.negative t2162 l2162
def t2165 := AffineClosure.negative t2161 l2161
def l2165 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,-1]
def t2166 := AffineClosure.positive t2165 l2165
def t2167 := AffineClosure.negative t2165 l2165
def l2167 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t2168 := AffineClosure.positive t2167 l2167
def t2169 := AffineClosure.negative t2167 l2167
def t2170 := AffineClosure.negative t2144 l2144
def l2170 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t2171 := AffineClosure.positive t2170 l2170
def t2172 := AffineClosure.negative t2170 l2170
end W113Vega13.C04

namespace W113Vega13.C04.N2075
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2075
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2075.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x72df78da958475cb23e,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13502012802]⟩,⟨2,0x2f35ae13a5d4be76dae,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x134867dc028c0a008ec,0x1210010001110,[.raw 2 0x1df7f57 10 0x135020131012f012806]⟩,⟨2,0x63651406653f87f32,0x1110010001120,[.raw 2 0x15f7f5f 11 0x13502012b012919281907]⟩,⟨2,0x3162ce11a73e509a520,0x1110210000111,[.raw 2 0x15f7fd5 34 0x5a357831782f01b42e1e2d052c012902b6243c22221f0c1d0c18181201f01b013402]⟩,⟨2,0x34e5a3905b8dfea46e2,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x545dba6684e3a854b8,0x1110010001210,[.raw 2 0x15f7f77 16 0x13502023401330131012f012e012d0c]⟩,⟨2,0x1ece53f32139fce6be6,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020134020b04]⟩,⟨2,0x5101d81a3150a27ab02,0x1002100111100,[.raw 2 0x1fdf55f 16 0x13502340131012f012e012d0c012c02]⟩,⟨2,0x676ab3946426dd5aa96,0x1200100111100,[.raw 2 0x1fdf55f 14 0x13501340131012f012d0a012c02]⟩,⟨2,0x16ae252f514ec31bbb2,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0xfacd3f04cccabffe7a,0x1210010001111,[.raw 2 0x1df7f55 14 0x135012d012c0601340131012f06]⟩,⟨2,0x21ba2fa328aec17c28,0x1000100111120,[.raw 2 0x1fdf55f 15 0x19351934192d012b0129190b012c02]⟩,⟨2,0x1959d0b686c4d97a6a6,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,0xcf32cb1bcc2b153642,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x134012f012e022402230a0131020304]⟩,⟨2,0xb0ba7ce9d2a00ded7e,0x1101001010021,[.raw 2 0x177ddfd 16 0x12f02013502340133012e022402220c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2075.length) := [(0x15866ec7382edb7247b4,4,29),(0xf2660254592284ae844,10,26),(0x9331414416756a83e95c,10,51),(0x4fba0c194dafb0b8e8e,12,43),(0x26e0e81e311a19e57c8,13,40),(0x2c2d04c811dac61c240,13,44),(0x357993b19c2eb251d44,13,46),(0x6e983c0d7af2401a61e,13,53),(0x3268243ac3ac0e7f9a,14,43),(0x372d6eeb837f99964af0,15,36),(0xe6b0680f518be15f802,15,46),(0x58bb83fa20c5ca8e812,15,52),(0x23d082d0adac37b72fe,16,45),(0x10e0126d68f4307943e,17,53),(0x1e6fd9dabcc9d8066d4,18,18),(0x1e4622e34c020514c2e8,18,35),(0x12b62235bea7df598d8,18,43),(0x15850615cbbed190925c,18,45),(0xccce7ec5ce98183f430,19,53),(0x8864819e1d8f06a6724,21,53),(0x5d1af47f2eef2d8db94,22,24),(0xd1784f26701299123dc,22,49),(0xe172d9871fcef2a7e54,23,35),(0x355c402b154a3d82c46,23,45),(0xa7716327026bdd7e308,23,52),(0x4a5b55d0cfd6dd4437c,24,36),(0x98af68f46110b4501c4,24,46),(0x31529b9a3b302d6a2a0,25,25),(0x4c09b1a33544e0c583c,25,35),(0xe02fb3fe490134982c4,25,36),(0x162dea7a0a7a1385fa94,25,46),(0xe00317a8420731b18,25,53),(0xd7ce56295c794742c,26,29),(0x33c8d9a158d72f4a7294,26,35),(0x4fd5b0a9460c730d6f70,26,36),(0x1ab086cfb7525f521590,26,46),(0x1ff8e764425ae908e6ee,26,53),(0x30dc85202d663d87982,28,44),(0x60cb4745a56bdddf442,28,48),(0x8e7e144a74231f19a74,28,49),(0x328c302e7dbc18977d58,29,34),(0x1345d8d7277c5955dede,29,40),(0x1d7b3ce560f03bd6aa,29,43),(0x12e7295b5646d09dae18,29,44),(0xb47f84fb79733ae318,29,46),(0x55f316e0635945af7c,31,36),(0x1944484068ae3bbe8ad8,31,46),(0x129a527d9616107e07a,31,49),(0x64e224aed21d714aa30,31,52),(0x24757fc04b37b2c71168,32,34),(0x91d5ac77a996100704,32,43),(0x73e01ba3e14534b7f3e,32,44),(0x8154d47f84e7883e91c,32,49),(0xd5b23aea505a02f03ca,32,52),(0x12497a8714ccb329c614,32,53),(0x32b6b3b46bd2ef536e,33,46),(0xeea78dc42887a882de8,33,52),(0xc94af18a1bde9251032,33,53),(0x137198191f9fcc48bfe,35,38),(0x4f2c1cf6123cad714adc,36,36),(0x1678d9fea040eefe056,36,49),(0x89fd143925a8d4b47612,36,51),(0x659ee7d2249c35c7dd,38,48),(0x273608b7af73955bb4b,38,52),(0x153513e94a05cacc36,39,43),(0x9712913565b1e83d43,39,45),(0x92760592ef7870b6e3,41,45),(0x145b5cd73e7102c79f7,41,52),(0x59b70509770382fa6,42,43),(0x114f3a66fc28f91ccc,43,43),(0xf5c9fb3318b6479d49,43,47),(0x305549a1f5ba22d86fb,43,49),(0xa0fab5c30f90a8e382,43,50),(0x2cc0a9f191de6194fe26,45,50),(0xc2d807c80367531c20e,47,47),(0x10666781ae6ae8208b7f,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2075 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2075

namespace W113Vega13.C04.N2079
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2079
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2079.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2d9cc5513b02e23aec0,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,0xee865a6cab43c9a4cd2,0x1011010000112,[.raw 2 0x1d77fd7 6 0x12e02013002]⟩,⟨2,0x6b9fbbb7ed9fc524eba,0x1011010200110,[.raw 2 0x1d77fd7 12 0x1370132012e022208013002]⟩,⟨2,0x45b55c6b34a3a76a62,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,0x10cf6aaf429a517d8fc,0x1210110101100,[.raw 2 0x1dd775f 10 0x131020c020306013602]⟩,⟨2,0xb9a3c9d7cfd010d5f2,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1330222020c06013402]⟩,⟨2,0x17eb38ef752921831f4,0x1110010201110,[.raw 2 0x15f7f57 10 0x138020b020a06013502]⟩,⟨2,0x14c482b34ab3d379410,0x1001010100120,[.raw 2 0x1f777df 20 0x13801340131012f012e0a01360224020a020308]⟩,⟨2,0x962248713dc8be9e3f4,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0xa67e553ebb1eba412a6,0x101001010021,[.raw 2 0x377ddfd 17 0x1360205381424022002160414020d0f0d]⟩,⟨2,0x5007c821670aac302c8,0x201001010011,[.raw 2 0x3f7ddf5 10 0x136020131020c020306]⟩,⟨2,0x1cfaf969b773e5e5bec,0x102111100,[.raw 2 0x3fdf55f 12 0x1370134012d06012c020c04]⟩,⟨2,0x1c9ab17340c98ada9b0,0x1000102111100,[.raw 2 0x1fdf55f 10 0x1370132012d06012c02]⟩,⟨2,0x744d5b637be56c2460,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x1380135012f020a080131020304]⟩,⟨2,0x34ddff5c044ad5b9d60,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0x75eba32c5c038409a78,0x1000100111120,[.raw 2 0x1fdf55f 31 0x5d53803903202f72d102b01290a2102a21d0a1a0a1001960f068715012c02]⟩,⟨2,0x641f7f09576d35acc64,0x1000010201110,[.raw 2 0x1ff7f57 31 0x138027d357d314b2f4b2e322d042b022a052902261e20018c1c280d03a919]⟩,⟨2,0x37d863ac66338c3dba8,0x1101001010021,[.raw 2 0x177ddfd 16 0x12f0201370134012e0224022202030c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2079.length) := [(0x7377014098b3c244724,3,13),(0x11d529aab070655ffa0,3,15),(0x6f0a614030dfc3eef4,3,33),(0x1bd7e6d894fca8d8ddd4,3,45),(0x197f8f881b98d24ab118,10,24),(0x340db52227ec65cc4d58,10,31),(0x15d8301193d3833f16e,10,38),(0x2b25674ac738d175c528,10,49),(0x830ad027908618f3818,12,43),(0xdb38c1e97cdb0acdc4,13,13),(0x661de2a32bc9b72c428,13,15),(0x5337c83fbdb6b6ff0b0,13,23),(0x1dc887422d075439f02,13,44),(0xf414a6e441592902fd2,13,45),(0x2caf196737eed66ff46,13,46),(0xdc898afec6cb786857e,13,51),(0x3567bffdb3fafd478220,15,45),(0x490e271863a787bf616,15,48),(0x297d4b9730aa96f4c54a,15,55),(0x740c96fea9999c43d6e,16,45),(0xa8aaec37b6b152c6d68,16,56),(0x2dbc126d583bf8460884,17,36),(0xd55634733dad6019e8c,17,56),(0x1b7ef10666bc4d979d78,18,36),(0x4a7e08a92afe4b5d3e2,18,45),(0x6928e3c976c929ff5c0,18,47),(0x9b58fcde2b3fe77c962,18,50),(0xa686f8906013d9db39a,18,56),(0x146b9ec9d52f1bf82d90,20,56),(0x645e3a7673fc233ecd6,21,49),(0x1884f3e92c3661410ad0,22,36),(0x55416558f26db1cdea4,23,23),(0x3a33c4f4cfe4704a2d0,23,34),(0xb7d268dbe9e3df90340,23,56),(0xc47b3e2bd1156007e4,24,25),(0x41baede0fad14b7212c,24,29),(0x55fe45dc6957b3e4e0e,24,46),(0x1179dd36f89ef5cea5a,24,47),(0x6e305230134e9d3f26c,24,50),(0x10dce9c1f95a2dd35f30,24,56),(0x1f8b003c33d60dd2348c,25,46),(0x4bd036f824f9aa696a4,26,36),(0x4cd948934ba8c72ad984,27,36),(0x621db6eef35a8287b22,27,46),(0x1ec63308ec6ac6634924,28,36),(0x381cdb57d8d75e50596,29,49),(0x6887f191e5be9137f24,31,36),(0x146b1dfb155e2d6abbbe,31,46),(0x95526aeabb74bd83d3a,31,55),(0x3feffdff937b0b0b814,32,49),(0x125c6bc5ae6ff752e76,33,55),(0x14927f51d6672815774a,33,56),(0x16366941f2c825ec9d2,35,38),(0x310f784599ef543cd8,36,39),(0x119754a2251ba17078e,36,43),(0x2f5b5d1da6605dec22a,38,46),(0x1fcc323aed466dc9064,38,54),(0xb9ce7bec392198bfb,39,43),(0x14ae8feda00c3a30f62,39,56),(0x2baf23b7acfe2c0a9c3,42,56),(0x3537fc27d0edef880,43,43),(0x5ef8f7504b53c5a716c,43,46),(0x218b583f354f2b70532,43,55),(0x5e0b1cfc3df093e3dc,43,56),(0xcf8107764f16fa9630,44,45),(0x3dc86ad1b2812d7816a5,44,46),(0x26aef7ba1635f94041ac,45,56),(0x1c5d0d4ebf51613879fc,47,47),(0x274959c177c4023c77b9,47,54),(0x2754ec37de26698fca4c,50,52),(0x1cbe6267b4ab855b4075,50,54),(0x3e9bfd456d7394cee3b,52,52),(0xcbf11d69d81817d255e,52,53),(0x27d094cd289e98b6afe4,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2079 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2079

namespace W113Vega13.C04.N2082
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2082
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2082.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x5c3e02003e207063f2c,0x1112010000111,[.raw 2 0x15f7fd5 30 0x4139323637311e2f642e012701261422061d061802160a12018219013402]⟩,⟨2,0x10a039c2f57b6a9c5c4c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x66cf5351452fe0ecfb0,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x6cf6f47dab0320194c0,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0x627483803bbaff2ddf4,0x1110010001112,[.raw 2 0x15f7f57 6 0x13902013502]⟩,⟨2,0x18f057e781ea5fa5d84,0x1110010201110,[.raw 2 0x15f7f57 10 0x13a020c020b06013502]⟩,⟨2,0x29922189c90839a5e30,0x1210110101100,[.raw 2 0x1dd775f 10 0x1390132013106013602]⟩,⟨2,0x74c2457ed76f10b47ec,0x1010010201110,[.raw 2 0x1df7f57 24 0x13a020c0450365035503101290a200a1b0a1a2a1201b911]⟩,⟨2,0xb3e065370780ebf97b4,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,0xe5437bc0339c2485968,0x1000102111100,[.raw 2 0x1fdf55f 10 0x1370132012d06012c02]⟩,⟨2,0x6e47b06e4b89c1bc2f8,0x1011010200110,[.raw 2 0x1d77fd7 14 0x13a01320131012f012e0a013002]⟩,⟨2,0x65b47b4a924c9aca18,0x10110101120,[.raw 2 0x3dd775f 21 0xf3a05350a24021f021d0218021402101411012f02]⟩,⟨2,0x1b6429a0d34f42e9670,0x111012000011,[.raw 2 0x3577ff5 10 0x12c0201370132012d06]⟩,⟨2,0x567c8b57aeebdab7568,0x101001010021,[.raw 2 0x377ddfd 37 0x1360202a73a01913901dc324b2d032b06f024022102173c1501b2143e101e0f3c0d06fa1b]⟩,⟨2,0xd49b37f9d132eaf70cc,0x1101001010021,[.raw 2 0x177ddfd 21 0x12f020f3a05350a24021f021d0218021402101411]⟩,⟨2,0xeb1d121adda46e5b268,0x201001010011,[.raw 2 0x3f7ddf5 10 0x1360201390132013106]⟩,⟨2,0x12e74a48f895f23a774,0x1020010101110,[.raw 2 0x1ff7757 8 0x13a020c04013802]⟩,⟨2,0xed8e4988d91dbe3da78,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020134020b04]⟩,⟨2,0x437ebcd16076cae6004,0x110012001110,[.raw 2 0x35f7f57 10 0x1370203040135020c04]⟩,⟨2,0x48998873e76a6aa44f8,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0x78064da0e6a3fdf8698,0x1101210001,[.raw 2 0x3f5ddfd 10 0x13502013a020c020b06]⟩,⟨2,0x163438c0e7babde0a1c,0x1101110002,[.raw 2 0x3f5d5ff 6 0x13502013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2082.length) := [(0x62aee5c081638d02194c,10,24),(0x430d632da386d4c82f0,12,18),(0x12d4e520c2cef512b8fc,12,24),(0x2b8e805467e1d63660d8,12,43),(0xf6419d32dd24d6702e8,13,23),(0x2112d11380d3583b1090,13,45),(0x697aab37c1b9c77dcad0,13,46),(0x17921c59fbefd2731224,13,51),(0xfc90b221f112edcb220,13,55),(0x749852774145e5274c8,13,56),(0x336e9d9270ce13056170,15,45),(0x27a63fd471af16a57db4,15,55),(0x3090e76a799d74e2644c,15,57),(0x1ce756e930844dc1983c,16,45),(0x523e528abfa0b8d65ac,16,57),(0x1fcefe03ecb65a35e88,18,18),(0x16533fdb1a99e404c398,18,47),(0xde0a4c8116df385e8f0,18,50),(0x8e27a451970ffa4631e,20,58),(0xb0a562e75b488e0640,22,36),(0x365af847eb326f5ab5a,22,58),(0x534e09b889b5c4c4650,23,23),(0x50db428d790f80de6890,23,36),(0x3d940361c3c3f450c488,24,35),(0x27e4e55c2ccfae36a648,24,45),(0x2ad7fb504e628d9ac2d4,24,46),(0x2a875e6d557f4e48fecc,24,50),(0x4fff88eec6e9b44d8fec,24,55),(0x169dfa8baf7a582550d2,24,56),(0x1abf0e3d9d01d1490404,25,46),(0x31233672466500e8fcb2,27,58),(0x493e065a795cae419f58,28,36),(0x8c4ec13baa9bd8cdb94,29,44),(0x1dfc7877935728fceeec,29,54),(0x3af13be71aa7b7e7adb0,29,56),(0x4c0fa4a9004116aa55e,29,58),(0x2c10ab34fb55007b8398,31,36),(0x4b498eff20464169bcf0,31,46),(0x3ad4712eb1a90d8d41c4,31,58),(0x192c966413aee2a73534,32,54),(0x2a0d681163853c5ca0f0,32,57),(0x1c140434707706a03bf0,33,55),(0x1b716427cc14d3a95d18,33,57),(0x12bb1ba4bdf668f71d4,34,42),(0x2e7b18893329086b3320,35,49),(0x7144587e4d91dec75c0,36,38),(0x4ad82ebea1301950b4,36,39),(0xf9dc3d87e321a9caa2c,36,42),(0x469541473e47d4b900,38,52),(0x6a666ecd6abca224b7c,38,58),(0x45f2e96becfcc535b4,39,43),(0x1f42eb2363c11c3492,39,45),(0x59a546f74eabdf7a6f4,41,58),(0x3f445cda27d9db7236,43,43),(0x28c7f13eb3a46905d5c,43,47),(0x66cb2dfaad260801f5a,43,49),(0x2372e16197f186a8dca,43,57),(0x5fe1b80d4f81505cfbc,44,46),(0x867ffdc68caf9681266,44,49),(0x4433509d9f45d7c226ae,46,46),(0x6d514a9f0852519e44e1,46,58),(0x7eef884b755e5b790d8,49,49),(0x2094a9d0f389cd2162fc,49,53),(0x202c07a5dcf1aa67c3b2,49,58),(0x2b2858f30aa6b6675ac8,50,52),(0xd6da5ef3076243eda5c,51,55),(0x29058556b91076d6fde,54,56),(0x4b0fbf337c23d1cce584,55,55),(0xbc09d1c7eddd716876fc,55,56),(0x5680f3023e0721ddab75,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2082 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2082

namespace W113Vega13.C04.N2085
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2085
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2085.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2f457afd6b2a,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0x57f1caa78ff0,0x1112010000111,[.raw 2 0x15f7fd5 30 0x4b3b7d397d363231192f01fa2e012704260196222812140e02c517013402]⟩,⟨2,0x1f13f9f1e9c0,0x1110010001112,[.raw 2 0x15f7f57 6 0x13902013502]⟩,⟨2,0xede2cd2a1e0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x34afbd8b7d14,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x3ba0f9bd1e8,0x1110010201110,[.raw 2 0x15f7f57 8 0x13c020b04013502]⟩,⟨2,0x5ebdf07ddf4,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13b0132012e022308013002]⟩,⟨2,0x17e0f38ca262,0x1210010001111,[.raw 2 0x1df7f55 10 0x1390201360132013106]⟩,⟨2,0x1ccfde407750,0x1020010101110,[.raw 2 0x1ff7757 6 0x13c02013802]⟩,⟨2,0x1c3fbaa4dba0,0x1000102111100,[.raw 2 0x1fdf55f 10 0x1370132012d06012c02]⟩,⟨2,0x16673e44c94,0x101001010021,[.raw 2 0x377ddfd 28 0x1360201963c012b012901fa24142114170a15461414100a0f02de15]⟩,⟨2,0x27bb20eb66c8,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,0x1dc3465dd7f8,0x201001010011,[.raw 2 0x3f7ddf5 10 0x1360201390132013106]⟩,⟨2,0x26fc062e364,0x1000100111120,[.raw 2 0x1fdf55f 14 0x13c013b01360132012d0a012c02]⟩,⟨2,0x17ae160bd3f4,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f02013c013b012806]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2085.length) := [(0x24621767c6c0,3,46),(0xd717676aa148,7,46),(0x319b040ec1a3c,10,54),(0x70bc4f181074,13,40),(0x100d21b779900,13,45),(0x26c5e7629a980,13,46),(0xececa1dcffe8,13,52),(0x16bbee226632c,13,55),(0x311c4152df08,13,57),(0x211d4f66f278,14,57),(0x10879db78e5ac,15,45),(0x912e05ef2a1c,15,46),(0x79a2c48a9ff4,15,52),(0x121a4ee905e88,15,55),(0x1a5aa480a9af8,23,36),(0x10729973921a0,23,46),(0x1e2e496b6648,24,36),(0xf32766979d8,24,46),(0x1749ea10e0dfc,24,60),(0xbf3ff1104b68,25,36),(0xf1a42def35f8,26,60),(0x75de04781330,28,49),(0x21f17a643daf8,29,35),(0x2ed085ad30c,29,54),(0x198feaa21012c,29,57),(0x15f8b1ba89470,31,60),(0x1699c464279a6,32,57),(0x25f9ae94152e0,34,35),(0x176938340e528,34,36),(0x9408857f1760,35,47),(0x2f18099404418,35,49),(0x11eed6bb6a120,35,54),(0xaf2ca0155370,35,57),(0x17ecdc70f89c,36,41),(0x68a9fb575e4ec,36,44),(0x81567135cf84,36,49),(0xaba438006c10,36,59),(0xa5ab7e3e966,38,55),(0x17c5085475c,39,43),(0x142b154a7ebaa,40,56),(0xfd94fd6bbee,40,59),(0x1979e777cd0,43,43),(0x2ab00029c662,43,49),(0x5a64fa2774a,43,57),(0x4841c8fae5a4,43,58),(0x1a37893f4ed8,43,59),(0x35eaf2760986,43,60),(0x2398729b6b7f0,44,46),(0xeab000d1b2e4,44,49),(0x468c35b2be194,45,58),(0x1ffb72c57f0dc,45,59),(0x2c455fd9982f6,45,60),(0x1554b93fefe8b,46,57),(0xc97b6773bf52,46,59),(0x165df42faf7de,47,54),(0x20cf8a942a6d9,47,57),(0x6ccd5c0a82,48,56),(0x5a7c249fb960,49,49),(0x22ff71c40cd16,49,56),(0x303b1845b97f3,49,57),(0x2462d0430617c,49,60),(0x17d48ac21d0c2,51,60),(0xacc4b6105e3c,52,55),(0x5628ca6a00d26,52,56),(0x18f7a2a5b9de,53,59),(0x15cadb00028ee,53,60),(0x70fd415d6baa,54,54),(0x3b31c8d926516,54,56),(0x5d60948ec888,55,55),(0xd3dfb2ab45ee,56,57),(0x7bb5f4e7b364c,56,59),(0x2749e5d25fb67,57,57),(0x2ba744d89b38,59,60)]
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
theorem conclusion : AffineWireTree.Solves t2085 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2085

namespace W113Vega13.C04.N2086
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2086
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2086.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2b08b43,0x1012010100110,[.raw 2 0x1df77d7 14 0x13b0132012e022308013c020304]⟩,⟨2,0x84b3c0d,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0xb4f0d6e,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0x2a18739,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x1906dab,0x1110010001112,[.raw 2 0x15f7f57 6 0x13902013502]⟩,⟨2,0x831cb4c,0x1010210101110,[.raw 2 0x1df7757 16 0x13b0132012e0224022302030c013c02]⟩,⟨2,0x4868200,0x1012010101110,[.raw 2 0x1df7757 14 0x13b0132012e022302030a013c02]⟩,⟨2,0x3d7cfec,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,0x7a2a5a9,0x101001010021,[.raw 2 0x377ddfd 16 0x13602013b0132012e0224022302030c]⟩,⟨2,0xe21a80,0x110210001110,[.raw 2 0x35f7f57 10 0x13b0203040135020c04]⟩,⟨2,0x145ceb3,0x100101211001,[.raw 2 0x37ddd7d 12 0x13002013b0132012e022308]⟩,⟨2,0x96d00f,0x100101011201,[.raw 2 0x37ddd7d 18 0x13c0137012d020308013b0132012e022308]⟩,⟨2,0xdcdecd,0x201001010011,[.raw 2 0x3f7ddf5 10 0x1360201390132013106]⟩,⟨2,0x54fa56e,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2086.length) := [(0xbb391,0,0),(0x176538,0,1),(0x175f9d,0,2),(0x176452,0,3),(0x1764f3,0,4),(0x1762a9,0,5),(0x1765ba,0,6),(0x176292,0,7),(0x1764f0,0,8),(0x1762d8,0,9),(0x176335,0,10),(0x1765ec,0,11),(0x176203,0,12),(0xbb32d,1,1),(0x1760af,1,2),(0x1767e8,1,3),(0x1764c3,1,4),(0x175f2f,1,5),(0x1762ca,1,6),(0x175ccc,1,7),(0x1766ba,1,8),(0x17651c,1,9),(0x176487,1,10),(0x176c0e,1,11),(0x175cfd,1,12),(0xbb3c1,2,2),(0x1764e3,2,3),(0x176254,2,4),(0x1765d2,2,5),(0x1762c3,2,6),(0x17666d,2,7),(0x176351,2,8),(0x176471,2,9),(0x1765f6,2,10),(0x176195,2,11),(0x176508,2,12),(0xbaff9,3,3),(0x1761f7,3,4),(0x1761f0,3,5),(0x176112,3,6),(0x17606e,3,7),(0x176426,3,8),(0x17666f,3,9),(0x176137,3,10),(0x176354,3,11),(0x1764af,3,12),(0x10f33a117,3,35),(0x69f2c94d,3,36),(0xbb165,4,4),(0x1764ac,4,5),(0x176633,4,6),(0x17679d,4,7),(0x176389,4,8),(0x1763e1,4,9),(0x176354,4,10),(0x175eab,4,11),(0x17671a,4,12),(0x106f8989b,4,55),(0xbb2b9,5,5),(0x1763d9,5,6),(0x17682d,5,7),(0x176185,5,8),(0x1763b7,5,9),(0x176584,5,10),(0x17617f,5,11),(0x176676,5,12),(0xbb336,6,6),(0x17670e,6,7),(0x1760c0,6,8),(0x1762c2,6,9),(0x176347,6,10),(0x17620c,6,11),(0x1766b3,6,12),(0xbb4f8,7,7),(0x175dcf,7,8),(0x175edb,7,9),(0x17617d,7,10),(0x176290,7,11),(0x176b0d,7,12),(0x4dffdb1,7,36),(0xbb295,8,8),(0x176580,8,9),(0x17630f,8,10),(0x1767fa,8,11),(0x175fd7,8,12),(0xbb0ac,9,9),(0x1760bb,9,10),(0x176806,9,11),(0x176195,9,12),(0xbaf4e,10,10),(0x17657d,10,11),(0x1766b2,10,12),(0x2a8a04b6,10,23),(0x14f443be,10,24),(0x3489224,10,43),(0x2a5a6580,10,44),(0xfc1fb60,10,49),(0x92d5f748,10,55),(0xe30e9513,10,57),(0x1027279bb,10,60),(0xbaf23,11,11),(0x1760d5,11,12),(0xbb35f,12,12),(0xfa1f1fb,12,43),(0x5c53c7f,12,45),(0x3ab0090c,12,52),(0x2adb1335,13,45),(0x297a6d17,13,46),(0xf4513e,15,36),(0x14ee8ad,15,46),(0x4c49f5c6,15,52),(0x14098ad0,15,57),(0x2146a8c4,16,57),(0x440072e,21,57),(0x1b998b5d,22,57),(0x2c1a25de,23,35),(0x131f359c,23,36),(0x204fe4c4,24,35),(0x20b79890,24,36),(0x113b3cd7,24,45),(0x1b86e995,24,46),(0x94fcd4d,24,55),(0x9507ac2,25,45),(0x2c58955e,25,46),(0x198d2cf6,25,57),(0x12f369f,32,43),(0x305d2729,34,45),(0xc1cb975c,34,46),(0x125b202c7,34,55),(0xe748d70,35,35),(0x12df613,35,43),(0xa0c62d4a,35,49),(0x71a7284b,35,60),(0xb7f870fb,36,44),(0xe168099e,36,49),(0x5b8a0c3a,36,57),(0x35a2ae3,36,60),(0xa53c7,39,43),(0x193682,43,46),(0x23cfdbd,43,49),(0x233736,43,57),(0x2b2766c,43,58),(0x335f450d,44,55),(0x813d3025,45,57),(0x71287309,45,59),(0xac5d959,46,50),(0xec602484,46,52),(0xb9fa5895,46,55),(0xd2cdfc93,46,57),(0x7f8b6b4f,46,59),(0x219bf44c,49,52),(0x1ff52f3,49,55),(0x1158797f,49,57),(0xd77b8552,52,55),(0x24035edb,54,55),(0x814819c1,55,55),(0xdd46dcba,55,57),(0x59e8b345,55,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x23d20,![5,3,7,-3,-8,9,-38,-31,9,10,19,22,-40]),(0x56803,![37,27,-40,-3,10,-34,12,-23,9,9,-2,31,-23]),(0x4162a,![3,-16,15,-24,19,14,-13,-25,-21,-21,-25,40,8]),(0x17c66c,![11,-17,-5,3,14,8,-18,0,-12,13,40,10,-36]),(0x21a030,![25,-2,-18,-24,18,-9,5,-16,-6,-13,-15,40,3]),(0x20959,![7,-33,3,-21,17,33,17,40,-29,-26,6,-15,24]),(0xb1e70,![15,15,-22,-4,5,-4,40,7,-14,-14,-31,3,29]),(0x9e160,![10,-23,-18,2,8,-13,17,40,13,4,35,-21,5]),(0x23ac72,![10,-10,-18,15,18,-29,7,-16,5,6,4,40,-18]),(0x12ed5c,![20,28,-11,-35,-12,-29,-12,-8,2,40,3,-11,4])]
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
theorem conclusion : AffineWireTree.Solves t2086 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2086

namespace W113Vega13.C04.N2087
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2087
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2087.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x7f5c232ca153126749ca2,0x101001010021,[.raw 2 0x377ddfd 16 0x1360201370132012e0224022202030c]⟩,⟨2,0x111a1fd0e0868c829b1130,0x201001010011,[.raw 2 0x3f7ddf5 10 0x1360201390132013106]⟩,⟨2,0x1202a35144e4911d6d98a,0x111012000011,[.raw 2 0x3577ff5 10 0x12c0201370132012d06]⟩,⟨2,0x6acb3421a641078f0f32,0x102001011011,[.raw 2 0x37fdd75 12 0x13602030401320131012e06]⟩,⟨2,0x5bff6d646ef55b85fc2de,0x1112010000111,[.raw 2 0x15f7fd5 28 0x193a7d3901c836643102ac2e0427012632221e121e0f02c515013402]⟩,⟨2,0x1afef000adc801a9453be,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x32cd996dc0221ef929ed0,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0x4d2c74e0eb7dc5ae6f4c6,0x1110010001112,[.raw 2 0x15f7f57 6 0x13902013502]⟩,⟨2,0x926ece6303988de11a20,0x110110200110,[.raw 2 0x35d7fd7 27 0x2ac310b2b062901fa223c1e3c1d0a1a3c1001fa0704bf13013b02]⟩,⟨2,0x3dc76b6a94ed4ba52bc3e,0x1011010200110,[.raw 2 0x1d77fd7 12 0x1370132012e022208013002]⟩,⟨2,0x9b1d514d461c07d40368e,0x1000102111100,[.raw 2 0x1fdf55f 10 0x1370132012d06012c02]⟩,⟨2,0x58bb9dc12f9d4462b1b2,0x110112000110,[.raw 2 0x35d7fd7 28 0x1e137022b02290327022602ac24141f1e1d1e1b1e1802de15013b02]⟩,⟨2,0x3accfc93c4af971640c5e,0x1102111000,[.raw 2 0x3f5f57f 25 0x13402193b053a19393237052e142d012a2824040e080d4115]⟩,⟨2,0xad9d5e129ba2d1a889c0,0x100101211001,[.raw 2 0x37ddd7d 12 0x1300201370132012e022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2087.length) := [(0x19b56e624ad7efdf8f79d8,10,31),(0x55ff3a163c8b819c17da0,12,43),(0x5686cb597acda27b2d6dc,13,31),(0x1c5a08bcdb06b27717e57a,13,46),(0xb1f38c9bb3360c364618c,13,49),(0x4f95e28a71d1425a772ea,13,56),(0x1528dbc0be08bc22353a02,13,58),(0x60fc4b0435913bfba988,15,32),(0x23ce1f2bf752530bcd75b4,15,45),(0x1c14e4b5a1bb2f904106a8,15,49),(0x1015fa68de420792129db2,15,57),(0x20de74f8a91ccf0d642ee,15,58),(0x1bdf642ddad089af3a81be,15,59),(0xdb76dd68b814bd69639c0,16,57),(0x144662ba98b9c9e310d39a,17,59),(0x20b50c5348c3fc3d92aad8,18,36),(0x13ed8e6650c52f49f2b3c,18,57),(0x29e0d333ebbe416bf8c470,19,59),(0xc942048a32428100e45c6,20,46),(0x1195750921614a1b297db0,20,52),(0x7fec53d16c81b12da1d02,20,55),(0x19913702110ae1594f49a,21,52),(0x3eb14c2c622bfe2b4ac7a,22,44),(0xc343c23b0af72d1a5642a,22,46),(0x45b88e2037958457c5184,22,52),(0x7ac38520f3f7d0db81fd4,23,36),(0x4706e92ffeb4a805fd71a,23,46),(0xd21a6541ec1795df0a778,24,36),(0x8366b5384fdd933f211b0,24,46),(0xadd0abc55b599f2ed35aa,24,50),(0xd9a6c72f3391620b7f996,24,52),(0xbd125f4b6be9cb0a8ad40,24,55),(0xff8dcfffabb724f1ee8a,24,58),(0x14bd52f80643e4491cab4e,24,59),(0x9180415c16047343788c2,25,44),(0x19c54ea83168a7cd087494,25,46),(0x20f271ec6dbf68a6a62194,26,36),(0x2fbb61583169e96176450,26,46),(0xc5bacd8fa342b291f8450,27,52),(0x21e1b980334b7573cd39e,27,55),(0x5330ec254fbeef1fdd592,28,55),(0x36a19f7e6b30dcc08825a,29,44),(0x9e6712185ac845a09fc16,29,46),(0x26e7627b41db304228e1ca,29,49),(0xd363c9057248ce89ddd60,29,52),(0x2596178a468a48cb960982,29,54),(0x20f271ec6dbf68a6a62194,31,36),(0x6996d7dc3804a6dfe9a30,31,46),(0x32693e3f704a90444454,32,43),(0x2a88567ac20758a22ac18,32,49),(0xf7b830696abb65d5ac5d4,32,57),(0x63c0daa189da4d0748fe,33,55),(0xd39adab31e3f77f290b22,33,57),(0x279ab2ea98e779b6c14de,34,39),(0x2bef294640004bb743d8c,34,42),(0x1e21fbae43fce99516d56,34,43),(0x318e54a6030e56d9fb6de,36,38),(0x672781e93b4ad41e6da66,36,39),(0x947d0d99aee2a87837076,36,42),(0x5d53b4ec4ac626a57e5,38,43),(0x3d4377469849cafa29ac3,38,55),(0x16fbb582d09083bd1acd3,38,59),(0x5155a98554bdd06bd535,39,43),(0x16b6f54533cdfe7374ad8,39,59),(0x1e8a4e4c2bc37c19e34e1,41,49),(0x2976608d4b7176f1a4c65,41,52),(0x11a8332e9dd27364082dd,41,55),(0x1fbe64bc7f0c42e07d2c8,42,57),(0x290bf91e4dec29796995,43,43),(0x1d2d28643a9031b2d9997,43,46),(0x61d8183550b74d9708ba0,43,49),(0x41ad04884b96b1782eacc,43,57),(0x51ce954dacaa58dc0f0c5,43,58),(0x3248106b72ba9e8c5f066,43,59),(0x20f67e65c16f0b164545e1,44,46),(0x4835f5e262a7db3a76e0a,45,57),(0x11f98de0eea0d27d56ffeb,46,52)]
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
theorem conclusion : AffineWireTree.Solves t2087 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2087

namespace W113Vega13.C04.N2089
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2089
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2089.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x24b3c,0x101001010021,[.raw 2 0x377ddfd 16 0x1360201370132012e0224022202030c]⟩,⟨2,0x39746,0x201001010011,[.raw 2 0x3f7ddf5 10 0x136020131020c020306]⟩,⟨2,0x211ce,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,19904,0x1210110101100,[.raw 2 0x1dd775f 10 0x131020c020306013602]⟩,⟨2,77067,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,36573,0x110012001111,[.raw 2 0x35f7f55 10 0x1330203040139020c04]⟩,⟨2,33783,0x110210001111,[.raw 2 0x35f7f55 16 0x1360131012e022404030a0139020c04]⟩,⟨2,0x331ec,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,9383,0x1112010001111,[.raw 2 0x15f7f55 10 0x12e020b020306013902]⟩,⟨2,4143,0x1110010201110,[.raw 2 0x15f7f57 12 0x1370222020c020308013502]⟩,⟨2,57163,0x1110010201111,[.raw 2 0x15f7f55 12 0x13a0222020c020708013902]⟩,⟨2,31300,0x1000102111100,[.raw 2 0x1fdf55f 10 0x1370132012d06012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2089.length) := [(17692,0,0),(35671,0,1),(35184,0,2),(35162,0,3),(34754,0,4),(35528,0,5),(34972,0,6),(35787,0,7),(35186,0,8),(35111,0,9),(35338,0,10),(35182,0,11),(34453,0,12),(17402,1,1),(35142,1,2),(35108,1,3),(36041,1,4),(34924,1,5),(35141,1,6),(35316,1,7),(34998,1,8),(35008,1,9),(35190,1,10),(35263,1,11),(35216,1,12),(17791,2,2),(35131,2,3),(35760,2,4),(34764,2,5),(35363,2,6),(34196,2,7),(35169,2,8),(35217,2,9),(34829,2,10),(34974,2,11),(35957,2,12),(17656,3,3),(35168,3,4),(35310,3,5),(35281,3,6),(35316,3,7),(35294,3,8),(35314,3,9),(35282,3,10),(35282,3,11),(0x42ee3,3,12),(0x272088,3,23),(0x2e10b7,3,35),(0xfe267,3,36),(36592,3,43),(0x4b94b,3,46),(0x39c6bd,3,49),(0x17e8e5,3,55),(0x3d6d1,3,57),(0x25899e,3,58),(17279,4,4),(35246,4,5),(35255,4,6),(34493,4,7),(35347,4,8),(35281,4,9),(34977,4,10),(34930,4,11),(35381,4,12),(17755,5,5),(35113,5,6),(36129,5,7),(35216,5,8),(35193,5,9),(35554,5,10),(35488,5,11),(34719,5,12),(17692,6,6),(34944,6,7),(35273,6,8),(35298,6,9),(35176,6,10),(35246,6,11),(35626,6,12),(18203,7,7),(35420,7,8),(35364,7,9),(35656,7,10),(35317,7,11),(34094,7,12),(0x51ecb9,7,36),(0x759890,7,46),(17617,8,8),(35266,8,9),(35336,8,10),(35369,8,11),(35284,8,12),(17622,9,9),(35350,9,10),(35392,9,11),(35342,9,12),(17697,10,10),(35289,10,11),(34886,10,12),(0x18f50,10,18),(0x7782f,10,23),(0x16f403,10,24),(0x19642,10,31),(0x49dd7f,10,44),(0x1a74be,10,49),(0x5af85,10,54),(17608,11,11),(35123,11,12),(18241,12,12),(63940,12,43),(0x2a2c0f,12,45),(0x29677,13,18),(0x1d171,13,45),(0x19d43,13,46),(0x6d142,13,49),(0xa942b,13,58),(0x1d653,15,45),(0x98e15,15,58),(0xada86,16,36),(0x76ab6,16,46),(0xb3aea,16,58),(0x8179e,18,34),(0xb29ed,18,36),(28491,18,43),(0x45f1a,22,36),(80128,22,58),(0x1dc85,23,36),(0x226021,24,34),(0x12c4ba,24,55),(0x5d251,25,46),(54375,26,58),(0x4f8a8,29,54),(0x571df,29,58),(69517,30,58),(0x49257,31,35),(0x2927b,33,58),(73076,34,46),(0x16e4ab,34,58),(0x1d288a,35,44),(0x4586ce,35,49),(0xccb1c,36,37),(927,36,39),(0x14eac6,36,44),(0x16bb3a,36,46),(0x6422c1,36,49),(1507,39,43),(4648,39,58),(16951,43,44),(34877,43,46),(62100,43,49),(64840,43,58),(0x7cccd,44,57),(0xf0e9d,44,58),(0x9ded8,45,55),(0x9b66d,46,46),(0x7bc16,46,47),(0x1a653,46,54),(0xc6a91,46,55),(0x4b6cc,49,54),(0x55713,49,55),(0x8e597,52,57),(0x2f553,54,55),(50713,54,56),(0x21971,54,57),(0xe2530,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(54765,![0,3,-1,0,-4,2,0,-3,2,1,-1,-2,0]),(920,![5,-26,13,0,40,-23,-1,26,-16,-14,8,16,4]),(0x1ac65,![0,2,-1,0,-1,3,2,3,-3,-4,-3,0,4]),(1088,![22,-2,-28,0,-10,21,-11,40,1,-1,13,5,-38])]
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
theorem conclusion : AffineWireTree.Solves t2089 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2089

namespace W113Vega13.C04.N2091
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2091
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2091.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 34 → CachedRows.Data := ![⟨2,0x256445ed4404cb6a538,0x1000120110100,[.raw 2 0x1fdf5df 12 0x13a0137012d06012c020304]⟩,⟨2,0x1050f967675aea98a4cc,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13a0137012d020308012c02]⟩,⟨2,0x8070e468955bf60163c,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020134020b04]⟩,⟨2,0x7e8453c330734a8cd4,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,0x24a82265daa38976fb4,0x1112010001111,[.raw 2 0x15f7f55 10 0x12e020b020306013902]⟩,⟨2,0x5574018ab7bcfecd30c,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x1597339049ae7c94e168,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x27435cc0b16ce07aaf4,0x110012001111,[.raw 2 0x35f7f55 10 0x1330203040139020c04]⟩,⟨2,0x88db5d7ca9051fda3e8,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x13d6a04848288391ccda,0x1102110000,[.raw 2 0x3f5f5ff 10 0x139020133020c020306]⟩,⟨2,0xc4794d35a2984fb1bca,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0x419382872f96e844bc8,0x1101210000,[.raw 2 0x3f5ddff 12 0x1390201330222020c020308]⟩,⟨2,0x61e4c21e9c0d2eba76c,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x139020c040133020304]⟩,⟨2,0x2a67e494fd4abbea9c0,0x1110010201111,[.raw 2 0x15f7f55 12 0x1330222020c020308013902]⟩,⟨2,0x1c7c9962051068e929bc,0x1010010200110,[.raw 2 0x1df7fd7 30 0x13b020c04193601c83001962c062b0127501c0a1b0a1a46184612039015]⟩,⟨2,0x65b3cc7280a6f336038,0x1000110121100,[.raw 2 0x1fd775f 14 0x13a0137012d0203080136020a04]⟩,⟨2,0x4323d42cd5faa228570,0x1012110100100,[.raw 2 0x1dd77df 12 0x1320131012e060136020304]⟩,⟨2,0x9bd806abefb18d9902,0x1000102110100,[.raw 2 0x1fdf5df 14 0x1390137012d020c08012c020304]⟩,⟨2,0xb55bb75c0aa5696ac5a,0x1000102111100,[.raw 2 0x1fdf55f 10 0x1370132012d06012c02]⟩,⟨2,0x53138f3c9e37c84a990,0x1210110100100,[.raw 2 0x1dd77df 10 0x131020c040136020304]⟩,⟨2,0x392c177be4069afd84,0x1210110101100,[.raw 2 0x1dd775f 10 0x131020c020306013602]⟩,⟨2,0x6dffe3e19ff1d80254c,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013a0137012d020308]⟩,⟨2,0x2d3b1ec164931a32244,0x111021001011,[.raw 2 0x357df75 12 0x12c020304013a0137012d06]⟩,⟨2,0x8b5591d8e5b2b0edadc,0x1101001010021,[.raw 2 0x177ddfd 21 0x12f020f3b05300a24021f021d0218041414031411]⟩,⟨2,0x5397f9fcc5d5098e900,0x111001020011,[.raw 2 0x357dff5 14 0x136020a04013a0137012d020308]⟩,⟨2,0x2c56b11504790dff9c8,0x1001120110000,[.raw 2 0x1f5f5ff 8 0x13a020133020304]⟩,⟨2,0x1b3a7e10bf6a5a1c6c,0x101001020011,[.raw 2 0x377dff5 14 0x13602013a0137012d020a02030a]⟩,⟨2,0xdc5eade3c744d3b98dc,0x101001010021,[.raw 2 0x377ddfd 31 0x136022d3b3232012b018c240a1f141612140a100a0f0a0d280c2803018c19]⟩,⟨2,0xe0383389cb535a95c,0x101001011021,[.raw 2 0x377dd7d 31 0x136020304373b053a1432192e012b012a01296e2402200c14080f460c6e19]⟩,⟨2,0x838cbec19aa9f008c8,0x110011000210,[.raw 2 0x35f5ff7 23 0x13702142e1e2d012b021d0a1c0c1802160a12020e3713]⟩,⟨2,0x4896e436eacea69414c,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0x58ef8b2b479bff48828,0x110021001111,[.raw 2 0x35fdf55 8 0x133020304013a02]⟩,⟨2,0x11509e2352bf2de0e1bc,0x201001010011,[.raw 2 0x3f7ddf5 10 0x136020131020c020306]⟩,⟨2,0x103a4bf4976c5929850,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x13b012f0128020c080131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2091.length) := [(0xddb2b6499806e2eb890,3,38),(0x2021f317b735f5c94e4,3,39),(0x4b0564eb2e710dee4ec,12,39),(0x26ab57920eea1634ffc4,12,43),(0x14c907fa6fb19b8e27bc,13,13),(0x14eccdfce4aa6165fca4,13,46),(0x2d4d836ebe0b2b9675ec,14,46),(0x39db8b4aa60054d409b4,14,55),(0x56f84c370af57a0a648,15,15),(0x105c7f643faafdb8ae60,15,36),(0x592dafcb30e8b407239c,15,45),(0x563027234d11d2f360f4,15,55),(0x4cfc770aabdcc9a6fc6c,16,45),(0x18f0e2ffde133e14a656,16,59),(0x23504d888bb15452f384,18,18),(0x619ae495e5c386ac7f0,18,25),(0x397f258271a98302464,18,43),(0x186e4af13f86d7e2bc78,18,54),(0xf096c0f7809cc17a930,18,57),(0x5a8f2d2b2a367af35a1c,20,59),(0x17a688ffcd361acc3f08,21,58),(0x2446d0f219446c8628a4,23,46),(0x115ee3d059a6ffad1ca8,23,58),(0x570bf652a5d3c8ba6a60,24,45),(0x1a90d91162fd1accca1c,24,59),(0x6380feb610745febb40,25,34),(0x1071cac7f07ff4cc80c0,25,58),(0x2b70935a206c7629eb7c,26,46),(0x3b1bb41ca5a8b23d0892,27,59),(0x35ac1fe2c8424603e758,28,36),(0xf94e1592d64ddf4b96c,28,54),(0x26e4d8dae989507ee79e,28,59),(0x2cda9af498add661414,29,45),(0x37fa088736bcf42cf4da,29,59),(0x1045fe0a84789936e6c0,31,31),(0x451f51cfe174ac302a68,31,36),(0x16f10d74deb2cef34438,31,46),(0x1f0cafc399021e4d4038,32,54),(0x19482282e834c78af210,33,36),(0x1816ff6a7bdfca83d0b0,33,56),(0xa35c30b61108be244cd0,35,58),(0x47978c98cb5dcc3f684,36,38),(0x6f04bbeb2503670a1e0,36,41),(0x53f5715498e1437a388,36,42),(0x24ba1414e77e9aa2ca,39,43),(0x7cb0a383fb88bc13430,41,45),(0x2018e9fab7b8cbd1d04,42,54),(0x205f6946bf7263e1d97,42,59),(0x3cc5b75a0afb50eca5,43,43),(0x4ea55e013667d8d617c,43,55),(0x22d6fe6abddd342dd516,45,49),(0x12b127eb41bbf456c502,45,58),(0x47958c5cd1596b6c95ec,46,51),(0xb21ca189bb28257929,47,47),(0x50f4b1b08a7491552f34,49,55),(0x954a5b741938768ed65,49,59),(0x69a7dafc6d0b86489c7e,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2091 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2091

namespace W113Vega13.C04.N2093
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2093
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2093.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x373707eaeefdbc54dbf7be,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013a0137012d020308]⟩,⟨2,0x2ef7e53de01761a0e975e4,0x100120110100,[.raw 2 0x37df5df 18 0x13a013701360131012d02030c013c020304]⟩,⟨2,0x31c35356181683a78ee61a,0x100120111100,[.raw 2 0x37df55f 16 0x13a013701360131012d04030c013c02]⟩,⟨2,0x9a1caa3033fef5186c963a,0x100102110100,[.raw 2 0x37df5df 23 0x1939193719311930192f192d012b01263211013c020304]⟩,⟨2,0x2b4d314b17c55e8ee0470a,0x100102111100,[.raw 2 0x37df55f 11 0x1930012b01261907013c02]⟩,⟨2,0x1f6d41023950fb970cb704,0x1000120110100,[.raw 2 0x1fdf5df 12 0x13a0137012d06012c020304]⟩,⟨2,0xd559023b438f727f026c60,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13a0137012d020308012c02]⟩,⟨2,0x64033df2ad3b6b240cf30e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x63d57e153dbd56d1e9c7f4,0x110012001111,[.raw 2 0x35f7f55 10 0x1330203040139020c04]⟩,⟨2,0x26bf831322d7b55b976260,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020134020b04]⟩,⟨2,0x1341bcce1bf983711f6ec4,0x1012010001111,[.raw 2 0x1df7f55 12 0x12e02030401360132013106]⟩,⟨2,0x5456ed39be4256b5966408,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x1be00b9097f86230d335f0,0x1110010201110,[.raw 2 0x15f7f57 12 0x1370222020c020308013502]⟩,⟨2,0x3cc5b955a74fd88b947fca,0x1110010201111,[.raw 2 0x15f7f55 12 0x1330222020c020308013902]⟩,⟨2,0x3fea8d17bd1df0232c3ce8,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x63bb63a594a70a1a7e74a2,0x1011010000112,[.raw 2 0x1d77fd7 6 0x12e02013002]⟩,⟨2,0x7fcc9243bd244f84ce04a,0x1011010200110,[.raw 2 0x1d77fd7 17 0x193a192e012b01273223320a320d013002]⟩,⟨2,0x11f3fc28b631c11c12b9242,0x201001010011,[.raw 2 0x3f7ddf5 10 0x136020131020c020306]⟩,⟨2,0x97dfe58e1aacb1729562f4,0x101001020011,[.raw 2 0x377dff5 14 0x13602013a0137012d020a02030a]⟩,⟨2,0x2339198860709857ece67c,0x101001010021,[.raw 2 0x377ddfd 31 0x136024b3c4634032b01962402210220021902171e16041420101e0f01a019]⟩,⟨2,0x1bcbd56f8ad4eaa7631398,0x101001011021,[.raw 2 0x377dd7d 31 0x13602030401af3c64393231322d062b0129642432220a162810280f01c817]⟩,⟨2,0x4f422eb137b8ec49d0ab64,0x1001001210011,[.raw 2 0x1f7ddf5 36 0x1963c19397d321930642f7d2d062b012902de233222281d28190a1302f71b0131020304]⟩,⟨2,0x8ad92e7d6216142293a2ce,0x1001021010011,[.raw 2 0x1f7ddf5 18 0x13c013a01370136012d02030c0131020304]⟩,⟨2,0xa099380dd5b58438ae6ce,0x1001021011011,[.raw 2 0x1f7dd75 16 0x13c013a01370136012d04030c013102]⟩,⟨2,0x2ed8046dc07e047014b546,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13902012e020b020306]⟩,⟨2,0xc26f7dba9c924c7938d88,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0x5c8530bd307e42a631fb5c,0x1101210000,[.raw 2 0x3f5ddff 12 0x1390201330222020c020308]⟩,⟨2,0x212ef6d254842c6b933b3e,0x1001120110000,[.raw 2 0x1f5f5ff 8 0x13a020133020304]⟩,⟨2,0x173b2b883564ab07ec6858,0x100100110102,[.raw 2 0x37df5df 12 0x1360131012d06013c020304]⟩,⟨2,0x221a156762759a1388f9a8,0x1110210001111,[.raw 2 0x15f7f55 12 0x12e0224020b020308013902]⟩,⟨2,0x2c960a376eaa363c86605c,0x1101210001,[.raw 2 0x3f5ddfd 12 0x1350201370222020c020308]⟩,⟨2,0x13a66204d296ce19b720f2,0x1101001010021,[.raw 2 0x177ddfd 16 0x12f0201370134012e0224022202030c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2093.length) := [(0x1e271300d90e0c42a60cfa,3,39),(0xb864fdbac5b37b2e2532a,14,43),(0xfdb814997a138f8c4a5570,14,55),(0x324d5cad356818a43a6a8f6,15,45),(0x3eceae3191ba860bbf6164a,15,49),(0x117647a2cc0d6e7d4374584,16,48),(0x4f9aedb1c7a179c69d74ce,18,43),(0x1b19287301f9e86b9634cfa,18,48),(0x4667a2d2655911979e8e84,20,48),(0xb9e441be0a53f355431454,22,34),(0x12ff342cf9e5aa0d6b6520,22,43),(0x3af541d570607c1c1bba286,22,44),(0x323b6529bb8218ab377fd2,22,49),(0x2dc19ed8c4a6a1d16763fe,22,57),(0x16573bc382effed255d93e,22,58),(0x75a37c172f57acbf83ed94,23,45),(0x1f015e056c0a9f299bfd3be,24,45),(0xbe58f6b9ab6c3aa6273588,24,60),(0xf13c83259bb1d93d82df26,25,46),(0x15dd41b623686ed6e0b8e6,25,59),(0x235f8615b74b0131e4bd226,25,60),(0x2bba836c46d0ddadc171cc,26,36),(0x10c2ef31a0f88aeead75864,26,45),(0x6fa1bb57e0216388fa1b8c,27,35),(0x3404241213a20e314f53f72,27,60),(0xf3f41abf0f1ff6ea40b0,29,35),(0x3549a5e16489427a3a94eea,29,48),(0x822858e958b5fd979a1196,29,54),(0x6b4da71ac5bbb0bb4d2048,30,36),(0x1eb038f038f73b786f396c,31,31),(0x8efb181679332ba88bd4c,31,32),(0x1876257f2f5b3acfb317e,31,43),(0x13b12c50c00ea727fe48e80,31,49),(0x8fd9abb33e054cc4529b9a,31,55),(0x822858e958b5fd979a1196,32,49),(0x7d96f772df6e007fa81208,33,45),(0x30f987207f961563cdc3e,34,41),(0x8a1889e3779596bb9931d4,34,42),(0x216236ddb1eeb0e92c7d38,35,59),(0x1486a6eeebf79b3ad44538,36,38),(0x8362ba2bc8a8d261a449be,36,42),(0x30ace553966b51bafd2c39,38,54),(0x38fb9a65e627e283669a3,39,43),(0x666364094785bbc5f18f17,41,45),(0x23a72f155c6cb107d775a9,41,54),(0xaa05af14ff0b429c5c091,42,48),(0x21d05196ef7e9018014442,42,54),(0xf782fe43214ef4e680ef0,42,60),(0x8dbbe77f6918b5591579a,43,43),(0xd9d8c71aa0939d25fe2c62,43,49),(0x3a759e27234e3bb69f9993,43,59),(0x4224150b29636a8714f4ce,43,60),(0x3bc0bab711ef711cad45358,47,47),(0xaa14cda2aa949f894e7847,47,59),(0xde000f82a9a35e27f3c46d,49,49),(0x17cb28f04eda8c96ca873f8,53,57),(0x27a55cd8fe40bb516e6f9ac,55,56),(0xbd27d7eefb6a28d4cb7e97,55,59),(0x930f3b84fcc2682afde70fb,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2093 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2093

namespace W113Vega13.C04.N2094
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2094
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2094.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,40732,0x100100111200,[.raw 2 0x37df57f 8 0x13c02012e020604]⟩,⟨2,0x36ac9,0x200100111100,[.raw 2 0x3fdf55f 8 0x13c02012c020c04]⟩,⟨2,13965,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13a0137012d020308012c02]⟩,⟨2,8730,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1330222020c06013402]⟩,⟨2,61838,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,69382,0x1011010200110,[.raw 2 0x1d77fd7 17 0x193a192e012b01273223320a320d013002]⟩,⟨2,21362,0x101001020011,[.raw 2 0x377dff5 14 0x13602013a0137012d020a02030a]⟩,⟨2,92873,0x101001010021,[.raw 2 0x377ddfd 29 0x13602143a19371932012b6e240219141604140a10020f320a32035519]⟩,⟨2,27001,0x101001011021,[.raw 2 0x377dd7d 32 0x136020304193a28391437282e012b0182242823081602151210280c320a5a19]⟩,⟨2,65457,0x2101111000,[.raw 2 0x3fdd57f 8 0x13402012e020b04]⟩,⟨2,97596,0x1102110000,[.raw 2 0x3f5f5ff 10 0x139020133020c020306]⟩,⟨2,2719,0x1101210000,[.raw 2 0x3f5ddff 12 0x1390201330222020c020308]⟩,⟨2,32841,0x1000110121100,[.raw 2 0x1fd775f 14 0x13a0137012d0203080136020a04]⟩,⟨2,63238,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,88189,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12e0224020b06013402]⟩,⟨2,10929,0x1012010000111,[.raw 2 0x1df7fd5 15 0x12e02013c0136013401250203020b]⟩,⟨2,79203,0x201001010011,[.raw 2 0x3f7ddf5 10 0x136020131020c020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2094.length) := [(6927,0,0),(14351,0,1),(14323,0,2),(0x23bf5a,0,3),(13815,0,4),(13598,0,5),(14125,0,6),(13754,0,7),(13622,0,8),(13579,0,9),(13522,0,10),(13895,0,11),(14344,0,12),(0x181b56,0,36),(7017,1,1),(14244,1,2),(13819,1,3),(14250,1,4),(13607,1,5),(13582,1,6),(13519,1,7),(13514,1,8),(13611,1,9),(13891,1,10),(14288,1,11),(13753,1,12),(7405,2,2),(13831,2,3),(14224,2,4),(13397,2,5),(13354,2,6),(13067,2,7),(13310,2,8),(13453,2,9),(13899,2,10),(14770,2,11),(13443,2,12),(6986,3,3),(13894,3,4),(13922,3,5),(13939,3,6),(13910,3,7),(13952,3,8),(13912,3,9),(13910,3,10),(13942,3,11),(13892,3,12),(0xd9d42,3,13),(0x367ce,3,15),(0x800dd,3,21),(0x91d0c,3,22),(0x47fee,3,23),(0x2c5aa,3,28),(0x268518,3,35),(0x17c3d5,3,49),(6832,4,4),(13663,4,5),(14278,4,6),(13781,4,7),(13700,4,8),(13697,4,9),(13395,4,10),(13798,4,11),(14369,4,12),(7168,5,5),(13816,5,6),(14286,5,7),(14361,5,8),(14335,5,9),(14223,5,10),(13525,5,11),(13514,5,12),(7123,6,6),(14307,6,7),(13876,6,8),(13828,6,9),(13879,6,10),(13804,6,11),(14715,6,12),(7345,7,7),(14275,7,8),(14248,7,9),(13822,7,10),(13073,7,11),(14512,7,12),(0xe2533,7,46),(7193,8,8),(14339,8,9),(14214,8,10),(13519,8,11),(13547,8,12),(7140,9,9),(14188,9,10),(13488,9,11),(13534,9,12),(6948,10,10),(13725,10,11),(13370,10,12),(0x1d0da0,10,34),(0x1fc8b,10,35),(0x169787,10,44),(0x6bcef,10,54),(0x31c55,10,55),(0x8a920,10,60),(7361,11,11),(13631,11,12),(0x305a2,11,36),(7864,12,12),(0x2030e,12,43),(0x2f3161,12,45),(0x39c41d,12,46),(0x81146,12,54),(0x20175,12,55),(0xa6f55,13,44),(79935,14,55),(0x102f8c,15,36),(62761,15,44),(85737,16,36),(4219,18,43),(0x1daf2,18,55),(0x2125b,22,36),(32780,22,43),(0x2e807,22,52),(9143,22,55),(61562,23,46),(0x45246,26,36),(0xe09a6,27,36),(1788,32,43),(21049,32,55),(0x8c30d,34,35),(0xfb31f,34,36),(0x2472f0,34,45),(0x10a7e1,34,52),(0x1e7d87,34,54),(0x1cee4,35,45),(0x224425,35,46),(0x2f3996,35,49),(0xa0518,35,56),(0x1e156f,35,58),(0x129ffa,35,60),(57867,36,42),(3365,36,43),(0x984dc,36,46),(0x9b7b6,36,49),(0xb0af8,36,60),(1180,39,43),(41023,43,44),(16329,43,49),(33420,43,55),(0x14e530,44,45),(0x1b38a7,44,46),(92657,44,60),(0x6b45c,45,58),(0x8df8f,46,46),(0x11f748,46,49),(0x848d3,46,55),(0x8e2e3,46,58),(0x79418,47,54),(0xae3c9,49,55),(0x5907b,55,59),(0xbf323,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(447,![18,-16,-16,0,40,-5,-22,10,-4,-4,36,20,-3]),(731,![2,18,40,0,1,-17,-13,-35,-17,-17,-2,35,-20]),(1677,![14,3,1,0,13,-16,16,3,-15,-15,-15,4,40])]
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
theorem conclusion : AffineWireTree.Solves t2094 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2094

namespace W113Vega13.C04.N2096
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2096
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2096.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x556d5650475bc73c0,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,0x6bc6611a808adce28,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0x5559be79f2f5cc0a0,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021937012b01261907]⟩,⟨2,0x32630b71d94003980,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x4bd9fe2a769d527d8,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x4d4242698420e9e50,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,0xe565b7b51b9d59b98,0x201001010011,[.raw 2 0x3f7ddf5 10 0x136020131020c020306]⟩,⟨2,0x140382367c3dc6dc8,0x102001011011,[.raw 2 0x37fdd75 12 0x13602030401320131012e06]⟩,⟨2,0x1bf61eae74821b4b0,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0x6851ab3d253b6670,0x201001011011,[.raw 2 0x3f7dd75 10 0x1360203040131020c04]⟩,⟨2,0xdf06c72191f9b418,0x110001000211,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2096.length) := [(0x12bd441fc5c96e330,3,13),(0x25789ea344fe0539d0,3,15),(0x3c205dcfe58135a1b0,3,16),(0x1246019f6c275e7db0,3,18),(0xa8f1ddcf1a94a87e0,3,21),(0x162def9411a01a07b0,3,22),(0x1dfd6f8709ec9d1b80,3,25),(0x15af4fa9fad76a5870,3,45),(0x2ab1587511b8beac80,10,23),(0x42fcfd41ffa20e6c0,10,24),(0x2d6bb10697a3170120,10,31),(0x46b56d73f2e9b838,10,38),(0x1a829b91cb45c79950,10,44),(0x5e870d8ca0cb315010,10,49),(0x1114a58f4163d55530,12,12),(0xd5bac9bfa6eb8d570,12,25),(0x10230bc357b2b01010,12,45),(0x1b5980532dcb9b6108,12,47),(0x184311e567ec0af0,13,38),(0xb80d5014fdd790ec0,13,46),(0xc5bfa9b963dad51c0,13,49),(0x56f40fbefcdf0fe7e,13,56),(0x6c0ceac96dd48bfa0,14,35),(0x32dfc6c9d12274340,15,15),(0x123b58737481efd9e0,15,45),(0x98b0fdfdd93861830,15,46),(0x159af83daf6c880c0,16,35),(0x1675f92a19a7b511f0,16,36),(0x5ed2ce22d139596a0,16,55),(0x2eb3f5732b632f2cc0,16,56),(0x29456fedcbd64692e,17,56),(0xe48b35d9b4a82cd30,18,36),(0x62605e07fbd9ea530,18,55),(0x4b8333b6b87290b70,22,25),(0x1003a60045c3109e70,22,36),(0x28e187c132e7127e20,23,35),(0x37705664752ee1fa40,23,36),(0xa86c6a4364efca10,23,43),(0x607d18ae5287bcb78,23,46),(0x236fe6b27a664dc490,24,36),(0x1658954cadfc9da40,24,43),(0xeaeadde992778adc0,24,46),(0x8149138ca11d9f58,25,39),(0xbbf403711a83a59e8,25,46),(0xa4a73400feae35b28,25,55),(0x791890293b172b0,26,46),(0x163a3630485fcd67f8,29,44),(0x54d11cde5b2808a8,29,52),(0xcf1879be9056f17f0,29,55),(0x5fe7e495c4c7ddbf0,29,56),(0xe6df511fedb8eb450,31,35),(0x15468ffb29d660cde0,31,36),(0x117215db3c8cf1edb0,33,56),(0x4d382ba0ff21cf7d18,34,44),(0x1282abe2ef9d688e8,35,39),(0x255918ba8046e5e6c0,35,44),(0xa8b7c19c143c2e93c0,35,49),(0x2f4162c1e32df49e0,36,39),(0xc996ea3118d6d8f0,36,42),(0x13194c89aca0f0a8d0,36,45),(0xa4e3c840ed472295b8,36,49),(0xba78f58bdbfa5635,38,56),(0x41a10c4c5d2e05a8,39,43),(0x1d63619e6306aa84,39,54),(0x1c7ce79a96beec4b4,39,55),(0x23a37eff90257520,39,56),(0x2d2d4f8884c4c7634,43,49),(0x4e3d6b5e093df1a38,43,55),(0x38dbdaf785aa43dcc,43,56),(0x1e5c8bb8c327b012fc,44,52),(0xfa2bdba9110435c44,46,46),(0x327ae2a8dfa6d1a7f4,46,51),(0x27a3f80296559a00a4,47,50),(0x6049a1cd22b77946c5,47,56),(0x1604f5d6ef473e5c38,48,55),(0x287c5a3b9988415698,52,52),(0xe8b6f77d8130fb24,52,54),(0x24c33027e63163e62c,52,55),(0x21ebea6ddc167f8200,54,55),(0x145882e17413600e98,54,56),(0x1914563cc0b1f4ca2c,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2096 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2096

namespace W113Vega13.C04.N2103
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2103.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x907821f45c8a4fed1fbdd0,0x1011012000011,[.raw 2 0x1d77ff5 11 0x13e021930012b01261907]⟩,⟨2,0x26773569d746271835656c0,0x1012011000011,[.raw 2 0x1df5ff5 21 0x13e02193b3237193619341931022b0226320b3211]⟩,⟨2,0xc8d0cdda169b7400613b3c,0x1011021000011,[.raw 2 0x1d7dff5 36 0x13e027d3d01873b7838018c367834018231018c30052b061e021d021940186a0f03951b]⟩,⟨2,0x27d96a22b87fc7eed8baae0,0x1011011000021,[.raw 2 0x1d75ffd 32 0x13e02143b37381e377d363c340a315f300b2b1422041d121c2e10320f01dc1b]⟩,⟨2,0x6c22c4756117ee9771445b4,0x1110010001112,[.raw 2 0x15f7f57 6 0x13902013502]⟩,⟨2,0x181244189e01bab50569104,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x2709f1129ffe2303e697d1c,0x1011010200110,[.raw 2 0x1d77fd7 13 0x193e012b012632221909013002]⟩,⟨2,0x4eb5ad921e07dd4327254d4,0x1101001010021,[.raw 2 0x177ddfd 32 0x12f02323e6e3c373b01a034022b01d2245a230420041902162e10140f01a519]⟩,⟨2,0x31df59b66ce2ce8d26492a8,0x101001010021,[.raw 2 0x377ddfd 33 0x136024b3e053a46340532032b01b424022102200419221608142010200f01b41b]⟩,⟨2,0x3f42135ecd89ca38b7e077c,0x11010000211,[.raw 2 0x3d77ff5 23 0x13c020a3d0a32052f052d042002110210020f0a0c1413]⟩,⟨2,0x2ea3f930a94efb50003164c,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020134020b04]⟩,⟨2,0x2cdc9840fc1be6dde75412c,0x1110010201110,[.raw 2 0x15f7f57 10 0x13a0222020c06013502]⟩,⟨2,0xaacfdd0b8478c3921c9b78,0x110010001211,[.raw 2 0x35f7f75 13 0x13b021935012b0126320c1909]⟩,⟨2,0x3f6a8195ef901361f3a60a0,0x210010001111,[.raw 2 0x3df7f55 10 0x13b0201320131012f06]⟩,⟨2,0x632eae251dfa35f47a868a4,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0x9d7fd719954c7c06a7e2b98,0x100102111100,[.raw 2 0x37df55f 11 0x1930012b01261907013e02]⟩,⟨2,0x9254a7bbdf8089e3a3770a4,0x201001010011,[.raw 2 0x3f7ddf5 10 0x1360201390132013106]⟩,⟨2,0x1bcae1d666a8d435c632388,0x102001010011,[.raw 2 0x37fddf5 12 0x13602013b02320131012e08]⟩,⟨2,0x2aacece7ea7f3b2dc7834c8,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f02013b0132013106]⟩,⟨2,0x100ac779f7704e33d3d65d8,0x110211000110,[.raw 2 0x35f5fd7 35 0x1963e01963d01963a4b380196310b2b022903270b2603c224141f5a1d03f419013702]⟩,⟨2,0x656ca6b8f644a9be83d11d4,0x1001001210011,[.raw 2 0x1f7ddf5 37 0x5a3e4b37143523320f304b2f0f2d052b02290a240196231620161901c81b013b0132013106]⟩,⟨2,0x10bea39dbf186ad71f71acc,0x11011001021,[.raw 2 0x3d75f7d 25 0x13e013b0134060a320a31142f012b142414220213060f1911]⟩,⟨2,0x36ca37617eae278fd53ec08,0x1100100110102,[.raw 2 0x17df5df 14 0x131012f012d06013e013b013406]⟩,⟨2,0xd7eba7c740f9d5397a7020,0x1101210001,[.raw 2 0x3f5ddfd 10 0x13502013a0222020c06]⟩,⟨2,0x1fb15aa46ea6fb7d792a1c0,0x110021000111,[.raw 2 0x35fdfd5 6 0x13302013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2103.length) := [(0x1e5a38e81827edd829db7ae,12,43),(0x745645fef20ab7ece3e6160,13,14),(0x29721700c3f3acd168b95cc,13,61),(0x141edab34b22782056c59a0,14,43),(0x44dedfd40dcc8e7a3202c00,15,15),(0x8ea465da12f6116ce29a588,15,16),(0x77a92ec3480793af74076b0,15,18),(0x1bbcfcb3b76f31c32efd750,15,31),(0xe42fce9445fbec609905bf0,15,45),(0x3261852b1d6c10e8b54f5c,15,48),(0x5c34c9e6d088095b48aae50,15,49),(0xf0ac278a04d2e0d3302bda8,15,59),(0xf67c88a9b74a7896a96954,15,61),(0x2e532ce11929aa5967e4920,16,32),(0x59a2b16edd93b6cc85fc594,16,45),(0x581152d093309c416052e2,17,43),(0xe68113e48fec8f372c64a30,18,18),(0x336243eb7cc517de59c0606,18,43),(0xaff55b43b9cb2819ee9cd98,18,54),(0x4c56decfdb5d22f7705aa2c,21,60),(0x58ffb763899ea4e981ca20,22,24),(0x2a06866872309ed8a64bd40,22,31),(0x44dee43d58cb30f1e20eccc,22,61),(0x19c0cfa7196552297b4f07ec,23,55),(0x2498ad37f575d933dfe7af0,24,24),(0xb5d11ce90ff364611ee66f8,24,45),(0x1ecc80bd923d6ec3839c474,25,55),(0x2dc17db651d4d3d003e2b94,26,45),(0x11a2b7dedb34988bb89329c,27,62),(0x2a06866872309ed8a64bd40,29,29),(0x6046a949ce43e481566d228,29,54),(0x124e778ef213f14f19dd185c,29,61),(0x9ac3b096c5b74f50f7103dc,31,59),(0x268a2ff27272c3875286b28,32,32),(0x6266fdce5fe97b5e9bec78,32,41),(0x1bef13cc111f24905fca5b8c,32,48),(0xd3e2fb074eb9cf57c233c10,32,49),(0x266f4336259f182e9b998bc,34,42),(0x31e12bcf6958e34eb3cc618,35,42),(0x16d1c251b72831ccb708b42,35,43),(0x48dd635074ff86b97aca2c,36,38),(0x1e53eb590d7fefe252f801c,36,39),(0x942247bee6c39f3cae42d78,36,42),(0x1403c6f809787acf7253ff6,38,48),(0x2ed1fca983e29d588589516,38,52),(0x34c79b6c3924ecbba5488,38,55),(0xd6c629059ccea493968790,38,59),(0x52162e32edb6bf831fb75e,39,43),(0x7312bfa7d9e7a28613a204,39,52),(0xb54402f29f556f0f9d456,39,55),(0x43d3fe52da105f00f344ba,39,59),(0xcadd753fd1d948fee47604,39,60),(0x41a5bb9e3b09835ec25b2a,39,62),(0xbb288096888d22fec6d96e,41,45),(0x2f1079ff601d795655c9774,41,53),(0x1d4f97fe9983fb8ae262096,41,54),(0x168bf96a7b152f18cdf53f6,41,55),(0x19e56a4e103b224ba0676cc,41,60),(0x4caa1f8d6165b9413e236e2,41,62),(0x19dd7e327739329cd09739,42,43),(0x1e578800e2d3707054ecd4e,42,52),(0x1b496f4b4d21c68d88d2bda,42,56),(0x10dcd9d6ebefbe84499d430,42,59),(0x17c3c2eb9e4e2a409fb460,43,43),(0x32217e06a707e8295640963,43,45),(0x2a24372f3fdc2690a8cad8e,43,49),(0x133e305768a867de47f016e,43,55)]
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
theorem conclusion : AffineWireTree.Solves t2103 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2103

namespace W113Vega13.C04.N2104
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2104.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1b1c534434d94df0bab510,0x100100111200,[.raw 2 0x37df57f 10 0x13e0201330132012e06]⟩,⟨2,0x56af7448ae49c501d57556,0x1100100111200,[.raw 2 0x17df57f 12 0x13e020c0401340133012e06]⟩,⟨2,0x7bf0f189ad0fec9c80bf00,0x200100111100,[.raw 2 0x3fdf55f 8 0x13e02012c020c04]⟩,⟨2,0x15090f564844fe1447fd6a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13e020c04012c02]⟩,⟨2,0xfbd2e26ccac059a25c242,0x1110010201110,[.raw 2 0x15f7f57 10 0x13a0222020c06013502]⟩,⟨2,0x4a0cc5145441dfafd68436,0x110010001112,[.raw 2 0x35f7f57 8 0x13b020135020c04]⟩,⟨2,0x3627a9d4f8c3119f879440,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x38b637de96a1cf95df8bc4,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0x1747b7fc4fb477d4b17fde,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0x140f708acf910702153f5a,0x1011011200011,[.raw 2 0x1d75ff5 14 0x132012e012c022402230a013e02]⟩,⟨2,0x3efc8b052ab8dcca5d0754,0x101001010021,[.raw 2 0x377ddfd 32 0x13602193a14381932142e012b019624282302190c160c140a10020f320a691b]⟩,⟨2,0x5f37911f38f9e13684f44a,0x1101001010021,[.raw 2 0x177ddfd 32 0x12f02503c0f3b193a14385534012b01b4244623021906161c10020f320a781b]⟩,⟨2,0x4144b87c4592d29e75de2,0x1010110101120,[.raw 2 0x1dd775f 32 0x193a14381932142e012b019624282302190c160c140a10020f320a691b013602]⟩,⟨2,0x2bee66670f41870dd274e6,0x210110101100,[.raw 2 0x3dd775f 10 0x13b0132013106012f02]⟩,⟨2,0x1511b6e2b4a5c22e0e9cd6,0x1210110101100,[.raw 2 0x1dd775f 10 0x1390132013106013602]⟩,⟨2,0x1d1f91f85ee63c7cdaa33a,0x1100010200111,[.raw 2 0x17f7fd5 12 0x13d0222020c060134020a04]⟩,⟨2,0x7e15a8693584117d2a7fe,0x102101111000,[.raw 2 0x37dd57f 17 0x13e013b0136013401320125020d012e02]⟩,⟨2,0x8a0115d8097cf211f5872,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x2e23ff26db4a8ba931252c,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13402013902]⟩,⟨2,0x1b3e6b5be5c3d9d3d8f49c,0x1201111000,[.raw 2 0x3f7d57f 35 0x13402193d04a639193702de3102c52f02f72e082a022709e2246e1d64180a12078419]⟩,⟨2,0x49a33654474c75dc3eafa,0x1001101110002,[.raw 2 0x1f5d5ff 8 0x135020c04013b02]⟩,⟨2,0x1b0e40c61a6d144a01deaa,0x1001101110020,[.raw 2 0x1f5d5ff 11 0x1932012b01291907013b02]⟩,⟨2,0x31013a06152b527551663c,0x201001010011,[.raw 2 0x3f7ddf5 10 0x1360201390132013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2104.length) := [(0x1b19858b29f6d8dd50d50cc,10,23),(0xc8951d9cae53632e5fdb8c,10,31),(0x357d172ce71def45651794,10,38),(0x45dc3cba738dd73c0609b8,13,13),(0x18415e1e2e274fcb29a86,13,57),(0xa0aae348c249c571252a1e,14,46),(0xb23065881026ac8dc6f91c,15,59),(0x48ad7173d4b15a03b742ec,16,32),(0x1a23ae19efc28f52c207ad8,16,35),(0x15174decfa9b378efe54260,16,45),(0x22f23d7f29da1523ff11e0,18,32),(0xc85139ebc088c1e800f9c,18,43),(0x8e1fde1f5c85fceba381a,21,44),(0x31ff9c0c1f1c7782020878,22,22),(0x1daf72fbaf2fd818081f00,23,23),(0x15b1b72ab30b4ddc6c1b00,23,25),(0x8e3b162c88b870ddc5ab98,23,36),(0xd35b8c9ac03dfe0e52e322,23,52),(0x356175a15d6eef58e0a60c,23,60),(0x2a341ce3e86c10bd9701900,24,35),(0x18005e074035e9d5e1c62c,25,55),(0x1050f3bc6043c322914d34c,25,60),(0x138d9a08740c86120c44cd8,26,36),(0x51b9033a97620512a0e6ec,26,55),(0x796bbda6982ee562d0479e,28,52),(0x236beb6d70b269f3c46c0c,29,32),(0xd8a03c2712c331bd977ea2,29,54),(0xbb4c2449661e46f8c906ec,30,36),(0x3edb944aa53a0b96ba2280,31,36),(0x54a0e4b9fb3d265ed4b7e,31,58),(0x16b79f1b69888943009f9f6,31,59),(0x1eae5fdaa88ab6e58882f0,32,44),(0xb7768a6c69e67df3fbba76,32,49),(0x188bfd4be8a86dc99dacf46,32,54),(0xa6672b806236dc15ba2f4a,32,55),(0x3489983f9b20da06f6b8,32,56),(0x12097e81f6638249f1a270,33,44),(0xe0d6e924852fe05318fde,33,55),(0x7366bd6db85e6fc8ac7610,33,59),(0x776faf12bb78febb61458,35,39),(0xf34c8c59ed776b696ce2,35,41),(0x2aad1f394146de9bda0840,35,42),(0x195d143e540d87813ebce,35,43),(0x25bfff9bba4a9dcad274e8,36,38),(0x430001f2a81dd19da46d4a,36,39),(0x3fd9d8caa4669dafd99f62,36,41),(0x7e858044d2a6d400ad73d6,36,42),(0x3eff383bd1d98ed84366e1,38,52),(0x10389eef5dc16dbf6750f7,38,58),(0x220d54e6d72734d608f70,39,43),(0x56fcbb2ab862f5186061e,39,46),(0x1ae0cdb3587dc191b0b91d,39,50),(0x1793d9ad522470e7a11ea3,39,58),(0x42034ce4de03ff494f678e,39,60),(0xa33c90f7f72989c5c877,41,45),(0x221d49abf6ccd7996ed34,41,52),(0x23ccf5c215174af570df86,41,55),(0x2deae7284d2ff0456b2cbf,42,52),(0x151bae297d1c3f68e7b3ac,42,58),(0x2ea96da3916e8d8729c419,42,60),(0x7ca4192cf6601aca1435,43,44),(0x7cd7198f0ddd13a193827,43,47),(0x146b26d255b718d3343a11,43,49),(0xb4a5fdfed86bc4ac0ccbc,43,55),(0x55465bf17acd340f1b9da,43,61),(0x1121ce801f23a6aab93e6c4,44,60),(0x13c5352a98c4e82628215df,45,56),(0x190cefbae34300e6ff30f33,47,47),(0x5d4d30eb896f8bbe5dcbfe,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2104 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2104

namespace W113Vega13.C04.N2105
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2105.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2a28f6a3e80de90c45bf1bff2,0x1110010001112,[.raw 2 0x15f7f57 6 0x13902013502]⟩,⟨2,0xa71aa6a43c7756a328a0b2592,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0x80f049e3a21b4e8a24e37e288,0x110010001112,[.raw 2 0x35f7f57 8 0x13b020135020c04]⟩,⟨2,0x10c7f7a7ab9f33d34789ab387c,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0x11948e4ffe19694bba0a627fe,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0xa3d36037d4074fe7aa2877cdc,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x1e0932db6088235b448464e32,0x1110010201110,[.raw 2 0x15f7f57 38 0x1963d02ac3a02de390196387d3101962f072b0226089a2301e6100a0d01fa0c089a19013502]⟩,⟨2,0x14d7346e8e185ff131e2a7b62,0x110011002110,[.raw 2 0x35f5fd7 6 0x13a02013702]⟩,⟨2,0x1fd2bfaf0596e7054c4fecc5e,0x1000100111120,[.raw 2 0x1fdf55f 29 0x193d0f390a3814321430052f052d032b1e2406190210060f3719012c02]⟩,⟨2,0xee01368b9bd94835a5cfff086,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0x481f166e7d108b6ad3aa2db2a,0x210010001111,[.raw 2 0x3df7f55 10 0x13b0201320131012f06]⟩,⟨2,0xc3e30b6f3db398f01eee9cf6e,0x1101001010021,[.raw 2 0x177ddfd 33 0x12f024b3d413c463b3c3a0a3878344131032b028e240a1e1a191c16141001d21b]⟩,⟨2,0x9a44b46af7a41bc14a4478e96,0x210110101100,[.raw 2 0x3dd775f 10 0x13a0137013106012f02]⟩,⟨2,0x1dcd99b4b32218a92588c27ee,0x1210110101100,[.raw 2 0x1dd775f 10 0x1390132013106013602]⟩,⟨2,0x3795484d45ac2acc2c4eb49b8,0x101001010021,[.raw 2 0x377ddfd 30 0x13602283d283a012b01a024081906180217101608150a141010020f7d19]⟩,⟨2,0x9d666ee83bfb6b16c60443f6,0x1012110101100,[.raw 2 0x1dd775f 14 0x13a013701320131012e0a013602]⟩,⟨2,0x49c99510ed1502b7da554a380,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x21c2dc2afb445e63e10e8d9e6,0x1012010000111,[.raw 2 0x1df7fd5 25 0x12e020a3d053b143a0a382336283419310c12041104104115]⟩,⟨2,0x3a1fa317332d41a26c3b64a14,0x11010000211,[.raw 2 0x3d77ff5 13 0x13c021930012b0126320c1909]⟩,⟨2,0x4837b5ab459e1b03a251b2e40,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13402013902]⟩,⟨2,0x1d3a5a45b61e85efb29604a1c,0x1001101110020,[.raw 2 0x1f5d5ff 11 0x1932012b01291907013b02]⟩,⟨2,0x9fd4f469ab4ad70eb92404cb8,0x201001010011,[.raw 2 0x3f7ddf5 10 0x1360201390132013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2105.length) := [(0xa9b68f921a8356565e6f919c,12,43),(0x39f62d42de0ecd2233210cb7c,13,13),(0xa5272e5ccd9223ffe47e1c550,13,59),(0x8dcbf87581e13f6b93cb4f3a,14,43),(0x893266bfe62ba9a70d172c678,15,32),(0x386d18d8d744295301c61665a6,15,45),(0x385d845bbe98897d74460c4b88,15,58),(0xbc9671dfc5b9d53278772e114,15,59),(0x273edd771492e8474655d0e116,16,45),(0xbc64df24438c7433fbfcec14,17,43),(0x75a679f66fcc92d5c58f8544,18,43),(0x443a5bd691d87f8bf7e019ce8c,18,61),(0x97f4402f5078a619b669671f2,20,60),(0xd43e0beb21417c4d208a0fa10,21,49),(0x1a567ab1f4a1d3f61299068264,21,56),(0x6df9ac847538cb952a8ddf584,22,49),(0x43fb83905c6f7989d4d0afb938,22,59),(0x118abe7f34545da4587a93517a,22,60),(0xc679cd610f7072fed4b35e180,23,25),(0x14cb2bb5dbda2f1a7ee97abefc,23,35),(0x1418cd9308261af335cda07fb8,23,36),(0x22bfcc7cb4a430722f16e4f40,24,45),(0x1786b662beef7cda53b6e3618a,24,61),(0x10c0aedc8722b98ce987c53c4,25,44),(0xdbe9e0bb523377735b12ef62e,25,60),(0x1f25f1452396cb931b1f44b690,26,36),(0xcb2f41dd93b248f7b6228e30e,26,61),(0x113bf0fc146d9e4373718adc84,27,35),(0x7eb57965a670037eedc3b0772,27,58),(0x904b443e5b2a0aa6466acf55e,27,61),(0x4f16f0a28ab822088a9d524958,28,36),(0x6af8a0d5d20fc585f5bd00cac,28,58),(0xb00a0c4a9d504c37b0c5057a0,28,61),(0x2142c451b15bfb613aed96d5aa,29,54),(0x3ddd8b1f314e68a5e6735d8060,30,36),(0x4deb1ae1d3c141b520132d49bc,32,54),(0x5c9fe5b3c13f5517d2f4ac6c8,32,56),(0x419dd33d4c72081a02025a6f98,33,36),(0x834fb5c79b58d520e2c0179ca,33,49),(0x32794cd507e6d2058288e2dd0,33,58),(0x67491bc0b45ead12b8f12a256,33,59),(0x27c1302bb6f29144a9254eeca,35,38),(0x812605732ee66fb3854c3f848,35,39),(0x9c3542b8431167f7923e48b42,35,41),(0xb2df3d1912444d6b2d3cde240,36,38),(0x74cbf5a18fc8d1ce839d4bca2,36,39),(0xb03fe38748d58b7a4debfbd52,36,41),(0x5a4f2e3de84dcd24c860cd256,36,42),(0x1b32197706b6c213e73cf41,38,43),(0x831a842c73f9582f2adb17df1,38,52),(0x6df45beae89a9bbf0d4c81ee9,38,58),(0x1a5de0c99241ad153118add39,38,60),(0x2e0dcb049dd4bc6d69ae4b39c,38,61),(0x850d7d1c985080f0e2f19bbf,39,43),(0x88728bb49c3b26a0e30da17,39,52),(0x3ec845eaf820d94b9fe0535d9,39,60),(0x1ea7a4e0c800b0b6e8b8333f2,39,61),(0x764c96e0a2bf70bec3d33cdbc,41,60),(0x249eb306b3b13246f41918bd3,41,61),(0xb52947914d8b6df4dcbe5d50,42,52),(0x5dd42c2c5dce3d0495d150b9,42,58),(0x8cdfa6c3d2a13513f4b6897d,42,61),(0x5a956a5bb27c2314843828586,43,45),(0xbcaf1b290d1b031437f53b75,43,49),(0x15a08faba834d4f9a6b9b8315,43,57),(0x42155c5027caf61cf3fa180487,45,56),(0x67bf454d6e08ac175a6410cfe0,47,47),(0xe87dd2ba913ae758be3e48f6,49,52),(0x6f5cf53c8a460d21c4263599d,57,57),(0x214956718269ff305417db412e,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2105 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2105

namespace W113Vega13.C04.N2107
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2107.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x1994f804600bf4775b4,0x110101001120,[.raw 2 0x35ddf5f 24 0x13d013a01360132012e02240c01380136012e022402230a]⟩,⟨2,0x324f5155d3a519bdb68,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0x7b902185b5f1f99b9c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13b02013202]⟩,⟨2,0x1d885cb4d3de9d3fb22,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0xec1155292a0e0434ae,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0x44e22c06f16af71ad8,0x1110012000111,[.raw 2 0x15f7fd5 10 0x13c0133012e06013402]⟩,⟨2,0x71c9323b1badf568d0,0x110210001110,[.raw 2 0x35f7f57 20 0x13d013a01380136012e02240c013c0135012e06]⟩,⟨2,0x6e0c7c00f33cbd5f70,0x1110210001110,[.raw 2 0x15f7f57 16 0x13d013a0138012f012e02240c013502]⟩,⟨2,0x30c0b349f66e5f73a2,0x110010001211,[.raw 2 0x35f7f75 15 0x13b02193c1935192e012b0126190b]⟩,⟨2,0x82f4af907c3966bbf2,0x210100101100,[.raw 2 0x3ddf75f 25 0x13d02053c05390a380f3605330a2402190218040e020d1415]⟩,⟨2,0x12cbe910011c97d18a8,0x110100201100,[.raw 2 0x35dff5f 24 0x13d0203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x259778d027d75d95fe4,0x110200101100,[.raw 2 0x35ff75f 25 0x13d0214380f360f340f2e012b4624021d0a17080e080d2815]⟩,⟨2,0x147a86d73cc95883f04,0x1001010110021,[.raw 2 0x1f775fd 24 0x1380136012e022402230a013d013a01360132012e02240c]⟩,⟨2,0x1f75d1ba2425d686ce,0x101001010021,[.raw 2 0x377ddfd 30 0x13602193c193a1438142e012b019624282302190c161614020f320a6919]⟩,⟨2,0x44720fb475b747ade0,0x1101001010021,[.raw 2 0x177ddfd 31 0x12f02233d193b0f3a14381e340531142e052c012b46240e190414280a321b]⟩,⟨2,0x1dda8c0cdeff117305c,0x201001010011,[.raw 2 0x3f7ddf5 30 0x13602643d7d3c7d3919387d31642e0127042632241e170a16141002c519]⟩,⟨2,0x54a351db3f92dc9d5c,0x102001010011,[.raw 2 0x37fddf5 23 0x13602233d053a05380a320531282e01260c170a144113]⟩,⟨2,0x3ce4301e7057d26694,0x1102001010011,[.raw 2 0x17fddf5 27 0x12f02233d1e3b053a1e3878343c315f2e01260a1f02170a167817]⟩,⟨2,0x133526dac3281e71e,0x1001210111000,[.raw 2 0x1f7757f 16 0x13802013d013601330132012e02240c]⟩,⟨2,0x8389c5131e2f45f2b2,0x2011010000111,[.raw 2 0x3d77fd5 6 0x12e02013c02]⟩,⟨2,0x5efb2393b4e7ba7644,0x1012010000111,[.raw 2 0x1df7fd5 31 0x12e0201af3d01fa3803f43601af3401fa300d2707261e201e1c1e1805ee15]⟩,⟨2,0xb81dfe5d64893492e6,0x1102111000,[.raw 2 0x3f5f57f 10 0x13402013c0133012e06]⟩,⟨2,0x21ac354a29f96ec2fe,0x1001101110002,[.raw 2 0x1f5d5ff 10 0x13c0135012e06013b02]⟩,⟨2,0x5d878d8e89eb854302,0x1001011210011,[.raw 2 0x1f75df5 24 0x3290127022614210a1f1e1a66190a150a12029813013d02]⟩,⟨2,0x890243143d590a87e,0x1001211010011,[.raw 2 0x1f75df5 25 0x14380f360f340f2e012b4624021d0a17080e080d2815013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2107.length) := [(0x805e7e99162b84d0e0,3,38),(0x3f6d137da97d5869f48,10,24),(0xb2962b79ea90eb25238,10,31),(0x6715ca692569302ac0,10,38),(0xd5374ad9b16ba4314,12,43),(0x2f1a0198f3d49f3523c,13,14),(0x52a4db12614a2724e2,14,43),(0x21667d5fc9953a664e2,15,45),(0x258cf8a5ed9e7171aa4,15,59),(0x40535c44c975c7340ea,16,45),(0x50c2a1a68c946bb9b8,17,50),(0x29e48008185eb1ad71e,17,55),(0x7443e15228f086d207e,17,60),(0x140423c5f1e6efb4266,18,50),(0x71c167ad404a0c7448,19,61),(0x4c8c15af1f20bbb7320,21,36),(0xe875596f9d82772fbc,21,56),(0x195f6cce38a85e8a49c,22,23),(0x9f704f3953577a2626,22,56),(0x53696b8b362ad6bf28,23,43),(0x4978f2f649337a70204,23,56),(0x39dd3b4f0460758f414,24,32),(0x53b2a54ba09cf517dc,24,43),(0x20a211fa8de2c738822,24,45),(0x5495fd369d600928c6,24,50),(0x2c99de33ea277f2a33c,25,25),(0x41242cc8f7a906bd2e8,25,49),(0x57803a3b9d45192d2be,26,46),(0x76d5c7be5481ad80ba,27,61),(0x235f73f8cbde090f3a0,29,32),(0x442904f06e1455ec4e8,29,54),(0x26bbd161f009ec40528,30,36),(0x13a25b33facb041b5224,31,36),(0x1b602e5cd96bd2e14d8,31,46),(0x108917b49b0a6633970,31,61),(0xe478e6d90c4a59f118,32,54),(0xb7f03aad14c8ca022,33,46),(0x64c6c4e0a9961da09c8,33,55),(0x406ef522862253c9262,33,57),(0x1b498c1909b92003e0c,36,38),(0x227aa3a3e33eb1b128,36,42),(0x39875a26d95a56e256,36,43),(0x13cfb8091c4013062de,38,46),(0x78b94974a9bba7a4ae,38,52),(0x65fdb1234c2701acab,38,58),(0x152ec0de8b3ffc668f,38,59),(0x928bd67801eed45a9b,38,61),(0x8cf35a654dd0225ad,39,43),(0x1a2fb489101f393ddc,39,46),(0x5d13568f9f743aefed,39,52),(0xb5eda17d76dd6ee35,39,58),(0x5891acc6487aeeccab,39,59),(0x65fda320e1dec316c,39,61),(0xbbd1ed53f941b52fcf,41,46),(0x1c7269bfcb4237925c,41,52),(0xfa50c042fcc1bffd3,41,59),(0x25a6da077d83a12c3d,41,61),(0x5d4649b23449763ad,42,43),(0x3bf1be12fd4001fbb2,42,52),(0x77b91ccdb75da4b1b,42,58),(0x2827500b86ae1e9067,42,59),(0x7aba49e6a604403d3,43,43),(0x846cb6fab8457d5c8,43,46),(0xbe268c3e0e2c102ce3,43,57),(0xe4633d78e9c57bbd7d,43,61),(0x61c33c84b6416c1a1ae,45,56),(0x623f1d728b49044ca40,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2107 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2107

namespace W113Vega13.C04.N2109
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2109.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x159de1b848461fa094ce254,0x1011011000021,[.raw 2 0x1d75ffd 32 0x13e02143b37381e377d363c340a315f300b2b1422041d121c2e10320f01dc1b]⟩,⟨2,0xaebf64e50001cbadc72e72a,0x100102111100,[.raw 2 0x37df55f 11 0x1930012b01261907013e02]⟩,⟨2,0x972fea46dbaced703a285a,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0x4ffe01f0cc991429cbdf1ce,0x1110010001112,[.raw 2 0x15f7f57 6 0x13902013502]⟩,⟨2,0x47d440e50947194502d00a0,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0xb966445ff2d2bc5abb329e,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x4909415e93c9e2e5c2cf87a,0x210010001111,[.raw 2 0x3df7f55 10 0x13b0201320131012f06]⟩,⟨2,0x15a277123a9dee936e01d88,0x110020001111,[.raw 2 0x35fff55 10 0x13b02013d0132013106]⟩,⟨2,0x64b32c24aee471fd6509dc8,0x1012010000111,[.raw 2 0x1df7fd5 28 0x12e02323c7d3b323702c5360390347d31082702263c123c0f048d15]⟩,⟨2,0x3fd8ab555dc7d47db2c3986,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x2c5b1bda1431d383b16f128,0x1011010200110,[.raw 2 0x1d77fd7 13 0x193e012b012632221909013002]⟩,⟨2,0x857425d1780c7c54672712,0x11011001021,[.raw 2 0x3d75f7d 25 0x13e013b013406323c32373231322f072b02290a131e0f7d11]⟩,⟨2,0x22d79904aa4574b3f2aed6,0x210110101100,[.raw 2 0x3dd775f 10 0x13b0132013106012f02]⟩,⟨2,0x2dd537052d398fb723861f4,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f02013b0132013106]⟩,⟨2,0x213dae3ccf41c85e670e4c8,0x1100100110102,[.raw 2 0x17df5df 14 0x131012f012d06013e013b013406]⟩,⟨2,0x5877ee6eff6844781a3f8ec,0x101001010021,[.raw 2 0x377ddfd 33 0x136024b3e053a46340532032b01b424022102200419221608142010200f01b41b]⟩,⟨2,0x83ff551dfb2772f33b377de,0x201001010011,[.raw 2 0x3f7ddf5 10 0x1360201390132013106]⟩,⟨2,0x2e8b7a4431c04f17be13c10,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13802013302]⟩,⟨2,0x37c75d1eb2f02b7c1e52092,0x101002010011,[.raw 2 0x377fdf5 14 0x13602013e013a01320131012d0a]⟩,⟨2,0x269e428ddf9c11077938fde,0x1100100110120,[.raw 2 0x17df5df 25 0x323c32373231322f072b02290a131e0f7d11013e013b013406]⟩,⟨2,0x6741328a3f8f0d2359e4f12,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13d02013b0132013106]⟩,⟨2,0x3834509b455126a637ca8da,0x11010002111,[.raw 2 0x3d77fd5 10 0x13b0134012e06013c02]⟩,⟨2,0x32d981a3abc3fd095e501f8,0x110021000111,[.raw 2 0x35fdfd5 6 0x13302013802]⟩,⟨2,0x406c41e2841ae2a0a6701a4,0x1001001210011,[.raw 2 0x1f7ddf5 35 0x643e323c7d3719354b2f062b01290196231e200a1d28190a1501fa19013b0132013106]⟩,⟨2,0x26bd4770afd74ec7c25ef64,0x1101210001,[.raw 2 0x3f5ddfd 19 0x13502193e193c193a1939012b01266422320f]⟩,⟨2,0x554b90a982e3d7b8aefd9a,0x1001200111001,[.raw 2 0x1f7f57d 35 0x1370201af3e643d01963a01af360293310b2b05270b2604d824321f321d0a1804a619]⟩,⟨2,0xe92437b8a239465ff9e564,0x10110101201,[.raw 2 0x3dd777d 19 0x13e013b01340131012d0a192f012b01261907]⟩,⟨2,0x142228acbeb4964b61262c,0x1100101112000,[.raw 2 0x17dd5ff 10 0x13c02013b0134012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2109.length) := [(0x102c23ce13e669d232813f80,13,14),(0x5c1d6b3a6963151f875c790,15,15),(0x11206fe06951534b0a9713c,15,16),(0x28c6fe020fab80fa4392cc0,15,31),(0x548575820ab7f0b7f0dc,15,32),(0x1148da5b7c460b1d7589d600,15,45),(0x8cb9be540c8b4e048593ea4,15,49),(0xddd584bc2d607f6e7edfb8,16,16),(0x770066da4debeb6ab237a0,16,32),(0x9f94c2d7cf0d5eb7147118a,16,45),(0x1342ae8579eac89615a7bc02,16,49),(0x4e2259b0b49dc6fb7dff2,16,57),(0x11a3607b4ee286d8d6945906,16,59),(0x1623a07a5f23ed620770a84,17,43),(0x1d9a803037a910472840e41c,17,60),(0x7167b390b6a6152c1ba204,18,29),(0xfb9f64f654de5712ec4e694,18,60),(0xa45d3ade3a3ad9d9d7a7402,19,55),(0x42fef42f531faec4fb250e8,22,24),(0x182f547d932eed23f57a26,22,43),(0x65152d73a6ace5edfe06342,23,52),(0x2333b8df641d609c2c7514,23,55),(0xcc1c8226ee1f5f101d0d5da,24,55),(0x85e44001f33dc02ce0cd0,25,38),(0x65e1a6a5297d39e997ad4cc,25,46),(0x2f67e53bea56fda8b729cd2,26,45),(0x96f80b36599c4758d136db6,26,55),(0x354c5cb3465a4e18a000ae4,27,62),(0x84ec5caafe55a78501253dc,28,48),(0x1d9fe00cab30b020efe0d62,28,60),(0xe26d9141338ee8d715aac34,29,54),(0x3d7a0ccbfe6b1607a800342,31,59),(0x3679ba83cf63affd55810,32,41),(0x21be94c4580f2f42d9edb2,32,43),(0x67956ab00e4054562bef83a,32,48),(0xe6630bd62ec7f8bdc016cee,32,49),(0x32e703722d98508053771a4,33,49),(0x4932031ee4ada359124068,33,59),(0x222036e057c32a08f57c92e,34,38),(0x3a5c8ac2357a3e9a8aae258,34,42),(0x1d3c47ae86b520546884d6a,35,43),(0x1de5cdb05d20a739eceffac,36,39),(0x3d642caaf54cf826b89d926,36,42),(0xdaa925da2d4d494643be1,38,43),(0x2ce6a8688e3a7b481c275cf,38,52),(0x64459451550c576eb69e9e,38,59),(0x4779b35698a4501727de59,39,43),(0xfef26000f4ae2fc5776cdb,39,49),(0x154b170576910e117e9acb9,39,55),(0x1247b2217faf9568a4c240d,39,59),(0x2078dab1486388d4f25d176,39,62),(0xda8d5f85a4845e124dd61d,41,45),(0x508c848015a8d3aa50db858,41,53),(0x16d2fb56cdc480e27b275f4,41,55),(0x4d2d1210fb1a0125f6a1386,41,62),(0x4becaa98cb2153a097e002,42,43),(0x242b2aa381dc92c1e10fb0c,42,52),(0xf52de5b6e08b82ac39d9,42,56),(0x1f26004946d3751333dde28,42,59),(0x104dc5cc795de3c43b71881,43,45),(0x179ad3b32ca7a3180d659f7,43,55),(0x77ae32e160f8d0e4e0afc6,43,60)]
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
theorem conclusion : AffineWireTree.Solves t2109 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2109

namespace W113Vega13.C04.N2110
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2110.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x7baeccd2369fdc7128dd7a0,0x200100111100,[.raw 2 0x3fdf55f 8 0x13e02012c020c04]⟩,⟨2,0x79e00e5ec3435fac759d96e,0x100100121100,[.raw 2 0x37df75f 8 0x13e02013d020a04]⟩,⟨2,0x26eeab5dca6c10ab5718796,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13e020c04012c02]⟩,⟨2,0x2cd6534a18403f11f988250,0x100100111200,[.raw 2 0x37df57f 10 0x13e0201330132012e06]⟩,⟨2,0x23f8ddfc619bf2adb05e8f4,0x1100100111200,[.raw 2 0x17df57f 12 0x13e020c0401340133012e06]⟩,⟨2,0x6a236eb21912d72c700494,0x1110010001112,[.raw 2 0x15f7f57 6 0x13902013502]⟩,⟨2,0x3448ae2db87d08787bbdc4c,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0x167deecf106194eea5d926e,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0x3e86931a5e74dc91afc0c98,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x3e5c386d5efddd771564f94,0x1110010201110,[.raw 2 0x15f7f57 10 0x13a0222020c06013502]⟩,⟨2,0x90268f21c5f6fb9c33ca40,0x1011011200011,[.raw 2 0x1d75ff5 14 0x132012e012c022402230a013e02]⟩,⟨2,0x117a9dd73e6891b63e235ae,0x11011000211,[.raw 2 0x3d75ff5 12 0x1340133012e06013e020c04]⟩,⟨2,0x48bec0916e994d8466d144a,0x110020001111,[.raw 2 0x35fff55 10 0x13b02013d0132013106]⟩,⟨2,0x2735fcb5b5933830d0396fc,0x110120101100,[.raw 2 0x35df75f 10 0x13b0132013106013d02]⟩,⟨2,0x239ec01f94dbf03a4bcab24,0x110100121100,[.raw 2 0x35df75f 8 0x13e020a04013d02]⟩,⟨2,0xca60231816a67e39ec44fe4,0x101001010021,[.raw 2 0x377ddfd 32 0x13602193a14381932142e012b019624282302190c160c140a10020f320a691b]⟩,⟨2,0x6a4af7de9f3bcf54258136c,0x1012010000111,[.raw 2 0x1df7fd5 28 0x12e02373e0f3c1938323637340a301e2c022701260a1c0612019117]⟩,⟨2,0x2c16c43959cb5b3be0baaea,0x11010101120,[.raw 2 0x3d7775f 14 0x13a0134012e022208012f022404]⟩,⟨2,0x9abfd558db632ed029f4d4,0x1001101110002,[.raw 2 0x1f5d5ff 8 0x135020c04013b02]⟩,⟨2,0x29685c54091379c8d2037c8,0x2101111000,[.raw 2 0x3fdd57f 28 0x134027d39193701c8367d31192f02ac2e042701261e121e0f02c515]⟩,⟨2,0xc116ece526845840663008,0x1201111000,[.raw 2 0x3f7d57f 33 0x1340202ac39193701c83101c82f01c82e042a012705bc24321d0a1b321803f417]⟩,⟨2,0x164d514b2d00c85345b3e6e,0x1101210001,[.raw 2 0x3f5ddfd 10 0x13502013a0222020c06]⟩,⟨2,0x27070f338fc255c88c29e38,0x1001121110000,[.raw 2 0x1f5d5ff 10 0x13d0132013106013b02]⟩,⟨2,0x194e00b726cd9cc47ff340a,0x102001010011,[.raw 2 0x37fddf5 12 0x13602013b02320131012e08]⟩,⟨2,0x2cad35a8fb1c65cf4b48e0e,0x201001010011,[.raw 2 0x3f7ddf5 10 0x1360201390132013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2110.length) := [(0x1acd055328d92b1ded3ed5a0,10,31),(0x8498fe45e5ae3253aabeb38,13,13),(0x41569eacf3e97a6ba2ccbc,13,29),(0x7674965363ce04f8f2aced0,13,44),(0x42dcdcf18be383954b0b3b2,15,55),(0xb91db2f57798ec962717ff4,15,59),(0x77c7b8859e768daed343e8e,15,60),(0xb085a51303f24645e5ab60c,16,45),(0x7c21df7093897e544a3b862,17,60),(0xf5a6bba25dae29480dda9a,18,43),(0xaee741994302ca6e2cf71ae,18,60),(0xa29e4dadf293902856c8e52,20,52),(0x360725e4952da1d92e397ca,20,59),(0xcbd3fcf884f88067840ff12,21,52),(0x1d6244ebf36bef30d2ad316,21,56),(0x7d4a7d94b8ab21fe66e57f8,22,22),(0x255ee9321ca1910cf1b3334,22,23),(0x10b9e55639ec9469c94afcf6,22,49),(0xc4012a6a680293a971b5e0,23,25),(0x1ea4e936a149e8ad33a26ec0,23,36),(0x23d9786cdb23313a5238182a,23,52),(0x1a8b50807d127c98bee16afc,24,35),(0x2f1e9b423460e338085dc1c,25,25),(0x1abaf5521b8bc90a4a79c08e,25,46),(0x5a5e63767622a4b5d5a6530,25,53),(0xdb36205f7cedd54ad73a626,25,55),(0x1a529d1f51f4a89b96505740,26,36),(0xada09347b2c2830e84e90fc,28,36),(0x49426ca804f2338a43326f2,28,52),(0x6096e47c00c16cfee4a7f16,28,56),(0x349229c49d00d9cc5af6100,29,32),(0xadb09fca2452f56f5d749e4,29,54),(0xbbc380d9f868eb6cdf44c,30,36),(0x1b24c02dd0c1d7a4ada2172,31,58),(0x5a56ca775d42546c6a646d2,31,59),(0xe9fddc4289ac6e86c37fb52,32,49),(0x7cfe7ccfb91cfabea054338,32,55),(0x5297617c2a7a17b12788ac,32,56),(0x147a7edc35ab5ab567143e98,33,59),(0x90ff4106aa901977fa875c,35,42),(0x18e32599a9d71790b32c618,35,43),(0x3cff069566c442a64e7e68c,36,38),(0x17f07ccb15e41ef531a8fd6,36,39),(0x68285337f9418dd87e9fd22,36,41),(0xa0bd4938bfbb3baf7925a84,36,42),(0x233b6b94753e629b191ce7a,38,52),(0xaa137d06528cb397bcba18,38,59),(0x24d92a55efe0289812dc6e,39,43),(0x1ead9fe9af8472a421c370a,39,45),(0x38f252b637fd0c20efc90e7,39,46),(0x11207f21348753efc739cd6,39,52),(0x316167f6f0100c02484dde4,39,58),(0x111af129c25a6820f70e68,41,46),(0x363f0ca934cb22db205e0c1,41,52),(0x7841ce835ecd1fe3f3900e,41,55),(0x2c28ab8b77f68150f93eb73,41,59),(0x47ea191e8076054c32f35f0,42,46),(0x1f93e25299ce0df19dfe712,42,52),(0x1c7bfe5bec0d8f0591b2824,42,58),(0x13a15e73dfbdf32ef04a31,43,43),(0xfcdaf03f20b00013648a7,43,47),(0x3a1b362a7df0990de94b0af,43,49),(0xb15f79b5abc2e7b1382316,43,50),(0x89574b2a31e4798e195711,43,55),(0x227685a305c551b6e7c4bf4,43,60),(0xe2eddfa873927169ef8ce6d,47,47),(0x1115ac9e8d99c76d38c7bd88,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2110 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2110

namespace W113Vega13.C04.N2112
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2112.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x57e29cd1b45d1fa3a,0x1110010001121,[.raw 2 0x15f7f5d 11 0x139021934012b01291907]⟩,⟨2,0x5f8f55d426562a590,0x1210010001111,[.raw 2 0x1df7f55 15 0x13902013b013601340131020b020b]⟩,⟨2,0x77f1def7491eec138,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0x6b901282cb3c3e6dc,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0x44c12ed9228079814,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x20cf1893593ec83f6,0x1011010200110,[.raw 2 0x1d77fd7 30 0x733c0f3b413614340f31372e0227022628220c1d0c18181601a519013002]⟩,⟨2,0x23bbd0c5f79db4e78,0x1000100111120,[.raw 2 0x1fdf55f 32 0x4b3c1439553841371e321430372f062b5a240c2116200410320301961b012c02]⟩,⟨2,0x8861891f7835a894,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,0x33c5751a7c31c591e,0x101001010021,[.raw 2 0x377ddfd 23 0x136020a3c053805320a240221021f0216021402101413]⟩,⟨2,0x95ca751f3512b946,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0xe47d68c5f614f140,0x1101110200,[.raw 2 0x3f5d5ff 11 0x1935012b01261907013902]⟩,⟨2,0x1ae49f17d8c9e24fc,0x1010010101120,[.raw 2 0x1df775f 27 0x13c02030419383736012b3224021f0c1d0a1b021802130a125515]⟩,⟨2,0xea7e991a2f32c7e6,0x201001010011,[.raw 2 0x3f7ddf5 10 0x1360201390132013106]⟩,⟨2,0x26a3a3b58d01ea054,0x1101001010021,[.raw 2 0x177ddfd 14 0x12f02013a0134012e022402220a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2112.length) := [(0x61b013fa3d1d16e2,3,38),(0x988fe25d52bd59f358,4,10),(0x540bb8be36e1bf72ac,10,34),(0x254984a6a11d031350,10,49),(0x1fbeb2d971d21c43ba,10,58),(0x2acbdf07ca5dff6810,13,36),(0xbbe09138b99381a16,13,45),(0x1d8ed894c1b5e96f66,13,46),(0xcbe7040154d0b41f8,13,52),(0x261ca771146d58ed5a,13,54),(0xe45efa04a194685b0,13,58),(0x4bb956c49548ad086,13,60),(0x476730bddce68b640,15,57),(0x15332e71cd63068e2,15,60),(0x2f0aa915da424edda,17,57),(0x6f91961fa6f20e830,18,35),(0x268642bfaaf47e1fa,22,57),(0x1df6e6cb72f784cc,22,60),(0x1b20e3994dfa0b5f44,23,36),(0x1e1575e2e2ee678c22,23,60),(0x10060dfd069d49d51c,24,36),(0xbb6de194197f289c8,26,36),(0x5115a03120a9a4a4,26,57),(0xe4cf2e02e85bdc810,26,60),(0xfa080bcb56729ec4e,27,60),(0xdeb62f480863f8d68,28,36),(0xc7b6eadff24668aa6,28,49),(0x3f205fba548ca1bd0,28,54),(0x72a2bd7374244248,28,60),(0x4eb643937609d0e5c,29,45),(0xf1c8c05d4b59c094,29,46),(0x1aeaad09aa72654cfc,29,49),(0x1a020782995cb4ec86,29,52),(0xd454177ed9f5ed15a,29,53),(0x18a75c60b0828611fe,29,54),(0x6d64b4b41aa2b1e0c,30,55),(0x178032cd8094e813ac,31,36),(0xa1834de110bfc98c8,32,34),(0x1630db1b89b5245b4,32,43),(0xdc09aca5c33e6a2cc,32,49),(0x15da166db905440bf6,32,57),(0x770bca61f5e2126d8,33,36),(0x6ca52cee8fca4a2fe,33,57),(0x1c3b4b6084b09e64ce,35,47),(0x5ee90a8c2dfbad40a,35,59),(0x3fc7888b1e0e6a789e,36,46),(0x27753d20b4791ea870,36,51),(0x89344c57b63286142,38,52),(0x28679f6ca58b271f6,38,58),(0x1bae4247d0afd4f1,39,43),(0x155f7b7a2dfb9770f,39,45),(0x6d8b2a7918fd51bf,39,55),(0x4992b42bb3b519099,40,56),(0x9348ee214a51e97a,41,60),(0x23984c90eb74b29,42,55),(0x2ad465b6268deda6,43,43),(0x3b09eb2edd62b0e39,43,49),(0x5c2329872de244b7,43,55),(0x59d6e9a0d54a10db7,43,57),(0x6605a427e93b5bc19,43,59),(0x151f93646217247895,44,44),(0x25704f28f5ed17a2fa,44,46),(0x43b165214b5228f019,44,60),(0x13704f9c749aefa29e,45,47),(0x62fb52729c5d1ea858,45,56),(0x1d8dde9b8faff9057e,45,57),(0x311927c87cdfac60f2,45,59),(0x1956e1f22119a1a585,46,46),(0x5cc971475a5640b570,46,56),(0x31792af367bc32ed7a,46,58),(0xbcbbe32148349654c,48,49),(0xc319ec183155708d3,49,55),(0x2255d3e8ecbf47e96b,49,60),(0x59931ea35e9d27c27,51,56),(0x20a707c46452e1a394,54,55),(0xb089139301dc28b5e,54,59),(0x192fd6899d340f91ad,56,58)]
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
theorem conclusion : AffineWireTree.Solves t2112 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2112

namespace W113Vega13.C04.N2114
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2114.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x142dd8b62139d469ff92b8,0x101001010021,[.raw 2 0x377ddfd 33 0x136024b3d053a46380532032b01b42402211e200419221608142010040f01b41b]⟩,⟨2,0x7354fb76da084592bbe852,0x100102111100,[.raw 2 0x37df55f 11 0x1930012b01261907013d02]⟩,⟨2,0x2f7b370dcb1a42721be4e4,0x100120111100,[.raw 2 0x37df55f 14 0x13a013801360131012d0a013d02]⟩,⟨2,0xd5fb2c660a783c3b48bbc,0x1011011000021,[.raw 2 0x1d75ffd 27 0x13d020a3c233823361930032b282204210820021c0e10060f4617]⟩,⟨2,0x3bc512539f265c9e1467bc,0x1011012000011,[.raw 2 0x1d77ff5 11 0x13d021930012b01261907]⟩,⟨2,0x20c7ae00957451b8d58bc6,0x1011010200110,[.raw 2 0x1d77fd7 13 0x193d012b012632221909013002]⟩,⟨2,0x2e62bd1ca6f70ae590987e,0x110012001111,[.raw 2 0x35f7f55 13 0x13a0139013301280209013b02]⟩,⟨2,0x75af963e659a6ca11c6472,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0x118adbbab2014780e949268,0x201001010011,[.raw 2 0x3f7ddf5 10 0x1360201390132013106]⟩,⟨2,0xa652f3d521012b60cea3e,0x102001010011,[.raw 2 0x37fddf5 14 0x13602013a013701320131012e0a]⟩,⟨2,0x25bd2f42d8c006407f601e,0x100102110100,[.raw 2 0x37df5df 18 0x13b013a01360131012d0a013d013a013706]⟩,⟨2,0x1934b1128524a79842ef46,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x28eff5571d700a3b3a8cc4,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020134020b04]⟩,⟨2,0x79f0780db1b08940e0f936,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0x51cca40cd092791b2555dc,0x1001001210011,[.raw 2 0x1f7ddf5 33 0x7d3d193b7d3719304b2f062b0129019623282028190a1301fa17013a0137013106]⟩,⟨2,0xae06f249af399d767538a,0x101001011021,[.raw 2 0x377dd7d 41 0x13a013701360603f43d01e13b01e131152b012905ee240390221e201e1928163c141e10780f05ee1b]⟩,⟨2,0x329dda24ee16c669f0592,0x110120100100,[.raw 2 0x35df7df 14 0x13102013d013a01380136012d0a]⟩,⟨2,0x2cab9cf0662d06af7affe,0x1012110100100,[.raw 2 0x1dd77df 14 0x1320131012e06013a0137013606]⟩,⟨2,0x49e9fe32143961821d990e,0x1001021011011,[.raw 2 0x1f7dd75 14 0x13d013a01380136012d0a013102]⟩,⟨2,0x15975b5410a7916f83c52e,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13b02013902]⟩,⟨2,0x1bd5752372035bc753fbc0,0x1012010100110,[.raw 2 0x1df77d7 13 0x193d012b012632221909013c02]⟩,⟨2,0x1a530acab480840d3fce20,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0x497b91912e6ca6ebe94034,0x110021000111,[.raw 2 0x35fdfd5 6 0x13302013802]⟩,⟨2,0x324ae7b591cbc10595ef50,0x1101001010021,[.raw 2 0x177ddfd 14 0x12f02013a0134012e022402220a]⟩,⟨2,0xfd8696cd8946e6316b974,0x1000100211101,[.raw 2 0x1fdfd5d 12 0x12d02013b013a012c022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2114.length) := [(0x16ee307b22c4bd897f0948,13,14),(0x6340590cd7256bf43c182c,13,61),(0x8f790b3befddc9d9ab10d8,14,57),(0x11f5243aa33209ab06d2ad2,15,45),(0x8f50f62488b3acae4ba66c,15,48),(0x1014d04047ea48dde468cfa,15,49),(0x13028a69bf0ee5ee93fba9c,15,57),(0x17c4ee3032ae8f83229598c,16,45),(0xd37e23643daacaa2297a50,16,57),(0x1e8debfef8423f034a394,17,43),(0x15524b08c05549c58456fae,17,54),(0xbe5a0ab82fc67730100bc,18,43),(0x96bf6bf54d45d73b7508e8,18,45),(0x4b8012e6a625210fb78c32,18,48),(0x10b35500560d38c12c03780,18,54),(0x7b904b2bfb8b9f86185de6,19,45),(0x34e94e7d27e32bbc402fe,19,55),(0x2ee82c8f9cc036160970aa,19,60),(0xda112b7230e8ff9b7fe3c2,20,49),(0x6b1fe110667368fca3a816,20,52),(0x4b9fcc212d30aa6c4bcb0,22,25),(0x543bb012c8d854ec498e2,22,43),(0x1e696725b2209adfa00d974,23,55),(0x231e3f505e60d3d41f44f0,24,32),(0x2741b4c5040012badf558,24,43),(0xec1a4b910ac7b406f7493a,24,45),(0x280c87ad52ccf60bc84c4c,24,55),(0x4b9fcc212d30aa6c4bcb0,25,29),(0x16ecb8d4a9fedcf11d856e0,25,61),(0x248a20c6e04711b1b91cc2,26,45),(0xa06a583f026f44bc636ee6,27,61),(0xe72bf83769c8bc0d488c0,28,32),(0x81a0c11d4e7f172902cb0,28,43),(0x2ea20bd96d678163b28efe,28,53),(0x59981ae8f75f4c53c1f32c,29,51),(0xad7aadd0a65c1a773493c0,29,54),(0x76f9c7921cad6998903986,31,57),(0x22d1bf055ce2cdd1ddacb0,31,61),(0x19657c8efa9752ba0f78e0,32,32),(0x134899ae4126742bb447950,32,48),(0xe5083bf79faef746e8673e,32,49),(0x475ee25283b9fad0ceef58,32,60),(0xaec0d21d82e560d7e80030,33,48),(0x3178c363b88e27dc42266c,34,42),(0x4eeb5de6346ef22d55b8ce,35,41),(0x1fd1b2866fa7a79d6b9a82,35,42),(0x455b50c38aef0103b369a0,36,39),(0x546791e1b6ab84fcd3f820,36,42),(0x29c3418d4cec8bc8455b,38,43),(0x549571a8bbed709bffd27d,38,52),(0x72665aea905ccc7264515,38,58),(0x3abc281545d604e045c43,39,43),(0x62983d291b3d77562ed1,39,52),(0xb660580c7dcbf73e41bae,39,55),(0x14b0067572dcf75583abe9,41,45),(0x48a9c598f04d0176b6eff3,41,49),(0x2296dded9ca25a3033b785,41,55),(0x5f6200d5920254616d0bdc,41,60),(0x82598ac36ceda88d5f4b22,41,61),(0x5071dc4e0ac700bf2b7aa,42,43),(0x1351ae875f0f2afe6f20f2,42,52),(0xa33e94ad8a803d956ee68,42,54),(0x111776d025ac3d90b70ef8,42,58),(0x415fc7a1bc6caa3a5b659,43,53),(0x21ac990f42be87cf871b89,43,55),(0x638aaa1f32f0290f3aad0,43,60),(0xc8d92336e3130f6b889894,47,47)]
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
theorem conclusion : AffineWireTree.Solves t2114 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2114

namespace W113Vega13.C04.N2115
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2115.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x55a4d1345096a,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0xe873bf67a4cd0,0x1110012000111,[.raw 2 0x15f7fd5 10 0x13b0139013306013402]⟩,⟨2,0x6923b499cb5e,0x1110010001112,[.raw 2 0x15f7f57 6 0x13902013502]⟩,⟨2,0x16f17a1c4ad30,0x100100111200,[.raw 2 0x37df57f 10 0x13d0201330132012e06]⟩,⟨2,0x1276b9329c9b70,0x200100111100,[.raw 2 0x3fdf55f 10 0x13d02013b0139012c06]⟩,⟨2,0x1deda308f90,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13b013a012e022208013002]⟩,⟨2,0x4b38c279c6d40,0x1110010201110,[.raw 2 0x15f7f57 12 0x13b013a0139022208013502]⟩,⟨2,0x4ab6d52162a50,0x101001010021,[.raw 2 0x377ddfd 29 0x13602143b193a14380532012b6e240219141604140a10020f320a5519]⟩,⟨2,0xce3ade7517e0,0x1210110101100,[.raw 2 0x1dd775f 10 0x1390132013106013602]⟩,⟨2,0x1e2ddc2042f38,0x1010210100110,[.raw 2 0x1df77d7 14 0x13b013a012e022402220a013c02]⟩,⟨2,0x11bd6ac262730,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x3a22c036e9bb2,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13b02013902]⟩,⟨2,0x6e3a72ec1228,0x1001102110000,[.raw 2 0x1f5f5ff 13 0x13b02013a0139013301280209]⟩,⟨2,0x1c8a44479b592,0x1101110020,[.raw 2 0x3f5d5ff 11 0x1934012b01291907013902]⟩,⟨2,0x17fc58d130c74,0x1101110200,[.raw 2 0x3f5d5ff 11 0x1935012b01261907013902]⟩,⟨2,0xec9086030668,0x100101211001,[.raw 2 0x37ddd7d 12 0x13002013b013a012e022208]⟩,⟨2,0x9b714d067db78,0x201001010011,[.raw 2 0x3f7ddf5 10 0x1360201390132013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2115.length) := [(0xfbfa1d40fb190,4,10),(0x914aca1a55eb8,4,44),(0x9ce277e0ad0c50,10,34),(0xfc1419fc24b18,10,40),(0x1f06bf6f57b2dd0,10,44),(0x7d21d883dc3098,10,46),(0x176ff975e43b580,10,52),(0x2143713f7c68d8,10,54),(0xd1fb1860d13f8,10,56),(0x9e2a721ea00d94,10,58),(0x1e34c456f6e19d8,10,61),(0x2037dd90640292,12,45),(0x104af0758b993a8,12,46),(0xff09a42e8e47da,12,58),(0x258d09ccf24bc0,13,46),(0x3262384b8f828,13,58),(0x7b45d4ca63f26c,15,36),(0xdd471f4f97e94,15,57),(0x278e8ee52b2d0,16,36),(0x18df60b306ef08,16,60),(0x7c04200dfd68,18,43),(0x60ffe0613df1b0,22,36),(0x3ee0c547b5794,23,36),(0x7dc86971a4300,23,46),(0xe5eadda738954,23,58),(0x78fa0b36ab6f8,23,59),(0x10cc6859aa570,25,25),(0x3aafd1c0bc35a0,25,36),(0x10b830a4c40f20,25,57),(0xe5a1d39538ec8,25,59),(0x2f4c519ede9c,26,36),(0x228565146b4dbc,31,36),(0x122404de7e53880,34,35),(0x239ef6b8225a08,35,45),(0x18af570d93ef528,35,46),(0x39b37647d38ba0,35,52),(0xabe4c91e822738,35,56),(0x8bfb5fdfb17134,35,58),(0xbbfee8f14f2618,35,61),(0x5e4373484b398,36,41),(0xa2411493b116,36,42),(0x2156a4774faa,36,43),(0xee12d6dd035ab0,36,46),(0x1a597f59efee52,36,49),(0x8edfd6e7f9100,37,58),(0x588510994ccc,39,43),(0x2af4ee23e3d24,39,45),(0x17c7eaf6bd8c,43,43),(0x43dee74f67968,43,49),(0x3472b38657fbd,43,57),(0x1b1e8066501c0,43,60),(0x26f2f4891fd834,44,45),(0x63067bff0d82a4,44,46),(0x52eefcd8076f1d,44,52),(0x55726315b3e5c1,44,58),(0x32a34e1a87b37c,44,60),(0x19abf8de4b7494,44,61),(0x1cbe2bde072dd7,45,55),(0x1fcbddcb8026d3,45,59),(0x954c4aa3a738dc,46,46),(0x7c0a0116bb1528,46,56),(0x3d6158dc537fc2,46,58),(0x3a891f78c52a0,46,59),(0xed3323d58f254,48,55),(0x62f3391a68052,49,52),(0xf2ecb8c06f7bc,49,58),(0x4df9cab5ca22c8,52,56),(0x256dbe2e13fd1,53,55),(0x3a0f14a464c2cc,54,54),(0x22a2ddbc8ae6a2,54,55),(0xbc8f2deff84b2,55,55),(0x134d1ff5324036,55,61),(0x391058cd9c47f7,57,57),(0x154724b3c3640d,58,59),(0x11eca7661a74d8,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2115 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2115

namespace W113Vega13.C04.N2117
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2117.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x34ec4,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,27011,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0x33c67,0x1112010000111,[.raw 2 0x15f7fd5 32 0x4b3a0196390196364b317d2e032702260a1d0a180a160a0f140e01fa19013402]⟩,⟨2,48097,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,1873,0x1110010001211,[.raw 2 0x15f7f75 11 0x139021935012b01261907]⟩,⟨2,30682,0x1110010001112,[.raw 2 0x15f7f57 6 0x13902013502]⟩,⟨2,15373,0x1210010001111,[.raw 2 0x1df7f55 10 0x1390201360132013106]⟩,⟨2,69147,0x1110010001121,[.raw 2 0x15f7f5d 11 0x139021934012b01291907]⟩,⟨2,9575,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,31950,0x1210110101100,[.raw 2 0x1dd775f 10 0x1390132013106013602]⟩,⟨2,45130,0x201001010011,[.raw 2 0x3f7ddf5 10 0x1360201390132013106]⟩,⟨2,0x22935,0x101001010021,[.raw 2 0x377ddfd 21 0x136021938192e012b012764243223320a32033211]⟩,⟨2,0x23309,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,6561,0x1101110002,[.raw 2 0x3f5d5ff 6 0x13502013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2117.length) := [(1467,0,0),(2509,0,1),(2483,0,2),(2974,0,3),(3329,0,4),(2786,0,5),(2673,0,6),(2692,0,7),(2779,0,8),(2758,0,9),(2527,0,10),(2962,0,11),(2831,0,12),(1620,1,1),(3638,1,2),(2277,1,3),(2062,1,4),(2784,1,5),(2680,1,6),(2509,1,7),(2839,1,8),(2875,1,9),(3235,1,10),(3477,1,11),(2550,1,12),(1612,2,2),(2311,2,3),(1332,2,4),(2911,2,5),(3452,2,6),(3317,2,7),(2945,2,8),(2838,2,9),(3097,2,10),(2639,2,11),(2982,2,12),(1529,3,3),(3187,3,4),(2858,3,5),(2811,3,6),(2868,3,7),(2834,3,8),(2869,3,9),(2835,3,10),(2824,3,11),(2881,3,12),(0xd2af9,3,36),(96594,3,50),(0x1625a9,3,59),(1766,4,4),(3029,4,5),(3100,4,6),(3171,4,7),(2994,4,8),(2735,4,9),(2128,4,10),(3203,4,11),(3360,4,12),(1359,5,5),(2643,5,6),(2664,5,7),(2718,5,8),(2787,5,9),(2806,5,10),(2592,5,11),(2661,5,12),(1110,6,6),(2271,6,7),(2648,6,8),(2911,6,9),(3226,6,10),(2749,6,11),(2324,6,12),(1147,7,7),(2687,7,8),(2924,7,9),(3275,7,10),(2812,7,11),(2333,7,12),(1355,8,8),(2743,8,9),(2769,8,10),(2596,8,11),(2695,8,12),(1434,9,9),(2843,9,10),(2273,9,11),(2834,9,12),(1509,10,10),(1584,10,11),(2894,10,12),(0x7c15d,10,23),(0x42528d,10,44),(0x3aa1df,10,48),(0x296485,10,49),(0x35320d,10,51),(0x8b549,10,54),(0xed7a0,10,58),(1445,11,11),(3005,11,12),(0x1160cc,11,35),(1254,12,12),(0x570df0,12,46),(0x320da,13,46),(0x2cf2c,14,35),(0x65bc1,14,36),(70425,15,52),(0x62ef8,15,57),(0x4641d,16,45),(0x42a78,16,52),(0x21e28,16,57),(51379,17,59),(0x493b7,18,35),(0x150e7f,18,36),(0x23b74,18,52),(0x2a4ae,18,59),(17447,20,43),(0x39420,22,57),(0x1ca1a,23,35),(0x1ec11,23,36),(0x47e1d,24,35),(0x1af25,24,36),(1028,24,43),(0x6f826,24,59),(0x21f31,25,44),(97611,25,46),(277,27,35),(0x22f3c,30,57),(31030,31,43),(15952,32,43),(0x2198e,32,57),(92782,35,42),(0xfd6c3,35,44),(0x3f5c6,35,49),(51609,35,56),(0x21130c,36,40),(0xcf730,36,44),(0x158ff0,36,46),(0x437a52,36,49),(1981,38,43),(2001,39,43),(578,42,43),(24185,43,46),(37844,43,49),(11430,43,55),(61922,43,58),(80398,43,59),(0x8e415,44,46),(0xdc1b5,44,54),(0xc92bd,44,58),(0xa8800,45,50),(0x27a45a,45,56),(0x35fe4,45,57),(0xca500,45,59),(0x27d707,46,56),(0xe7090,47,52),(0x2f026,47,59),(26270,48,57),(0x38169,50,52),(0xf33c6,51,56),(0x3a859a,52,56),(0x119166,54,58),(0x12165f,54,59),(0x55db8,55,59),(0x7ef9c,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(832,![3,34,-28,0,-27,4,40,40,3,-13,-40,-32,30]),(296,![34,39,-40,0,-37,19,-22,-22,20,19,10,11,-32]),(1646,![12,7,-15,0,28,-5,-10,-10,-4,-16,-40,33,5])]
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
theorem conclusion : AffineWireTree.Solves t2117 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2117

namespace W113Vega13.C04.N2119
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2119.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1249e0766184f95eabf68,0x1012011000011,[.raw 2 0x1df5ff5 17 0x13c02193719361931012b01263203190d]⟩,⟨2,0x1e941c193de9306d1428e4,0x1011012000011,[.raw 2 0x1d77ff5 11 0x13c021930012b01261907]⟩,⟨2,0xccaee92f70559128ad0ac,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x15d095e355a943c6474628,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0x368903e1c04993aceb93d2,0x100102111100,[.raw 2 0x37df55f 11 0x1930012b01261907013c02]⟩,⟨2,0x4b7126553094a2cbb4756,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0x59f5c214f214b0f104ae0,0x1110010001211,[.raw 2 0x15f7f75 11 0x139021935012b01261907]⟩,⟨2,0x19ecd9f4294603a2d0ed84,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x11cecb8bc89b17bf0cae0,0x1002100110100,[.raw 2 0x1fdf5df 13 0x193a012b01261907012c020304]⟩,⟨2,0x50bb37b67e7c0c0c97d76,0x1101110002,[.raw 2 0x3f5d5ff 6 0x13502013902]⟩,⟨2,0x1770f1d734245e04d6f45a,0x1101001010021,[.raw 2 0x177ddfd 27 0x12f02323c233b0f31022b322432220e20041f041604103c033c17]⟩,⟨2,0x23b94dcffae7d45a90270,0x1012010001111,[.raw 2 0x1df7f55 12 0x12e02030401360132013106]⟩,⟨2,0x17a8ffa4fec93f69055d18,0x1011010200110,[.raw 2 0x1d77fd7 13 0x193c012b012632221909013002]⟩,⟨2,0x4a28ce8d4223aa4216672,0x100100110120,[.raw 2 0x37df5df 39 0x323b02933a7d3804a63601e1314b301a2b012901c8246e202819018210460f04f11b013c020304]⟩,⟨2,0x19c3510e118af31207b858,0x1110010001121,[.raw 2 0x15f7f5d 11 0x139021934012b01291907]⟩,⟨2,0x115cf33fbbb8e4ef009328,0x1001001210011,[.raw 2 0x1f7ddf5 33 0x7d3c193a6437193219304b2f062b0129019623282028190a1301fa190131020304]⟩,⟨2,0x1ebfd049ed72fe4bec9ae4,0x201001010011,[.raw 2 0x3f7ddf5 10 0x1360201390132013106]⟩,⟨2,0x8cc716da5c42c9e31066c,0x102001010011,[.raw 2 0x37fddf5 12 0x1360201320131012e020308]⟩,⟨2,0x13bc7d5882a744524c34c8,0x101001020011,[.raw 2 0x377dff5 29 0x1360201d23c693b692d042b04212a200219021802150214580f01dc17]⟩,⟨2,0x297f776cd46014eed466a,0x201001011011,[.raw 2 0x3f7dd75 10 0x1360203040131020c04]⟩,⟨2,0xf3ffbda88c4c7f5c132e,0x100101211001,[.raw 2 0x37ddd7d 13 0x13002193c012b012632221909]⟩,⟨2,0xe808560552e4c780d4eec,0x1001200110001,[.raw 2 0x1f7f5fd 15 0x13a02192c012b012632243203190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2119.length) := [(0x6db7fe688bc2dd1995e08,13,31),(0x2f21b89a47f3fbb7c4ae68,13,44),(0x390bbbb4c821a1e175ae8,14,43),(0x771f42bc864085eba5dac,15,31),(0x1c1b232db559ece55eb2b2,15,45),(0x46b63e8e04b473f6dec370,15,48),(0xbae2f9c016cd4454573c6,15,49),(0x1436a04629839cb5965a02,15,57),(0x4b38f2282ea0dbc5fc95b8,16,45),(0x119525b411163cc53932f4,16,49),(0x2556caa86e95caeaeddf0c,16,57),(0x3ca776a8ca693a58bc768,17,48),(0x20839935375945c833c9b0,17,55),(0x31c38c2fcf85dd0649aa90,18,18),(0xd38f96fb4f72c03979b44,18,43),(0x2d3664f9ba1da22e6b3a18,18,55),(0x2ecf78350b3c9f31e605aa,19,54),(0x4afd90d23362cd202d161a,20,59),(0x1980a1985293931a9b87e8,21,59),(0x392282cf3137fce3ba7b0,22,22),(0x213191dae9a7c43429582,22,43),(0x2eafca3834c1a89e268e00,22,49),(0x8bff05d7ed82c4c3b2604,23,55),(0x210b183b023c8c51a1e118,24,45),(0x13f1f394a2eeebb02e1cf4,24,55),(0x19aed8f36b5ba1abd2a7b4,25,46),(0x399210729a261f4a3df4a0,25,55),(0x1fbeae7a33ab8ad3ed553c,26,45),(0x14a1d123f9fd5da9aa7b6c,27,60),(0xb9b2cae4bff178f6c54f8,28,32),(0x2e2726953fe506ac99716,28,43),(0x823d4c3c0ff1912a7c9afc,28,48),(0x1a9fea213ecf445fb2ee5a,29,51),(0xcc77eeeadfed1240f7a6,29,53),(0x508ee903ea8e0a820ed68,29,54),(0x23444f84901047e1d7a032,31,57),(0x14bd7a1e42d952bcd3e038,32,32),(0x264cf70ab49987e12e2c2,32,39),(0x5780e3192ccced6357fa0,32,43),(0x426449514fbafcc4637c04,32,48),(0x842f4777ec2befa57a66d6,32,49),(0x404a63d7723a36279a2048,32,59),(0x8ed64705fb0bf83952338,33,35),(0xc2f207c31b8f7fc20039e,33,49),(0x10933d27f2e2d3970664b0,33,59),(0x9f10655eeb4123c4d92e6,35,38),(0xb1fdb65806abb4167e848,35,42),(0x3aa484f2efc5c3f70f8da,35,43),(0x65d560c0c294abc16fe7a,36,38),(0x227a52725be8bda1334e42,36,42),(0x67b4d60371f1a6ca7428c,38,48),(0x41f4f081d7209590be598,38,52),(0x2cb2da4448a2f189f1e4b,38,59),(0x1279e4f8b5900963fc88e,39,43),(0x38027a79647736a92668a,39,52),(0xcac38c82ac31bf8bb3a8,39,57),(0x23760a176190c7f02dd60,40,43),(0x613fc0a64a1a45e6f2d26,41,46),(0x11b66d189faa5160f66a,41,52),(0x97e3b6f18e7b4b68c31c7,41,53),(0x60c239837d8565ef921f2,41,54),(0x336dc9029b6d0e3e6c9d7,41,59),(0xfa64ad53a5ecec4e28135,41,60),(0x8a7c5a6fff67b9e44b7e,42,43),(0x1ebc3f0fc118b8375f521,42,58),(0xbf8f26f6bd1aca3ef65d4,42,59),(0x7467892a5177823538ca6,42,60),(0xc9732a3cf6f7bce62fe5,43,43),(0x9d6c5a67b90ae669e49f5,43,48),(0x764ba249d57599210cdf1,43,49)]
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
theorem conclusion : AffineWireTree.Solves t2119 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2119

namespace W113Vega13.C04.N2120
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2120.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x85fed5fe32482acfc,0x200100111100,[.raw 2 0x3fdf55f 8 0x13c02012c020c04]⟩,⟨2,0x4fdab906da967d42,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0x396459b7af2c4fc9a,0x100100111200,[.raw 2 0x37df57f 8 0x13c02012e020604]⟩,⟨2,0x24f8e273aacdb7ba6,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0x1c0191d273d9ebf7a,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x34c0c6fe2f5a89e22,0x1110010001211,[.raw 2 0x15f7f75 11 0x139021935012b01261907]⟩,⟨2,0x25be3d25a7ddc3722,0x2101111000,[.raw 2 0x3fdd57f 33 0x13402193c4b3a0196397d364b317d2e032702260a1d0a180a16140e0a0d01fa1b]⟩,⟨2,0x14377cce2bf26fcb4,0x1201111000,[.raw 2 0x3f7d57f 29 0x134021e3a373914381931012b6e240a1d021b02180210140e020d5519]⟩,⟨2,0x64ac894d0e5388ae,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0xf8e58a4a51b304c2,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13402013902]⟩,⟨2,0x173f143c2b09afe00,0x201101110000,[.raw 2 0x3f5d5ff 10 0x1360132013106013902]⟩,⟨2,0xb66ea13eff9cafc,0x1101110200,[.raw 2 0x3f5d5ff 11 0x1935012b01261907013902]⟩,⟨2,0x213ff8475f726d818,0x1010110101120,[.raw 2 0x1dd775f 21 0x1938192e012b012764243223320a32033211013602]⟩,⟨2,0x2615ebfc180a8bf6,0x1210110100100,[.raw 2 0x1dd77df 10 0x131020c040136020304]⟩,⟨2,0x1cd867509ec9363c4,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x11ba3a9980465c1bc,0x101001010021,[.raw 2 0x377ddfd 21 0x136021938192e012b012764243223320a32033211]⟩,⟨2,0x4f085954ef0bfe9a,0x1011011200011,[.raw 2 0x1d75ff5 14 0x132012e012c022402230a013c02]⟩,⟨2,0x478754d5474ff552e,0x201001010011,[.raw 2 0x3f7ddf5 10 0x1360201390132013106]⟩,⟨2,0xad7b5ddf23fe2fa0,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,0xbd76d9a9c53a2b3e,0x1011010101120,[.raw 2 0x1d7775f 21 0x1938192e012b01273223320a3203320f0136022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2120.length) := [(0x1efa59516902b16398,10,28),(0x19d8f891451a8ec9f8,10,31),(0x9569f6933f4980162,10,48),(0x3eec4559ef022edc20,10,49),(0x495d71b3551d5d7648,10,59),(0x19248d43cd56b33aa8,10,60),(0x2c3466ccc89a64ea0,13,44),(0x84bdb1c31667962e6,13,57),(0x2239ee03b9b209b28,15,35),(0xd9facda7918036e78,15,36),(0x449d0a300b226eac,15,57),(0x16af3cf7de1bf80810,16,45),(0x17ee952f6d3b62b88,17,52),(0xb3e64b45ed4c7d54,18,52),(0x80a81066302b537d2,19,52),(0x9d4eac6b0e9bf188a,20,52),(0x10997c20d15d7042,20,57),(0xc3db48be600a64a1c,22,35),(0x1569f955fd5db32774,22,36),(0x85decafba99c71126,22,46),(0x2ffff5ab800f23b3a,22,57),(0x9be61af20339bf74,22,59),(0x143673210ba00cc648,23,36),(0x2d98b89b12d92b0a6,23,46),(0x85888fda7e7326740,24,35),(0x27cd47dc8381c8230,24,44),(0x9d81cf021827e620,24,52),(0x8487c141e2663d98,25,25),(0x1552bd94c0b3c15326,25,46),(0x166b70b8e981a63d6,25,50),(0x293c637c1f8969fd0,26,35),(0xf6d56fbac0b1aa690,26,36),(0xabd5349f1c6520e8c,28,35),(0x9f93bbe10d5d70e28,28,36),(0x4e27abd6b880baa8,28,43),(0x93bbf9f7ed9dcaad6,28,59),(0xe2e6917d51b3f7c3c,29,54),(0x141198c136e94c68b0,30,36),(0xc045884b1be9a76a0,31,36),(0x76134bc1325c62852,31,57),(0x577b5d21fb68ee59c,32,34),(0xc07ca14eea5aa3c,32,43),(0xcb86b72ee53206b3a,32,44),(0xe6faba6ea434cc4,32,58),(0xaa64307df08a1080,33,58),(0x14e73617c733210a4,35,43),(0x141f8a6ae4992ceb96,35,55),(0x50136165048a152bde,35,59),(0x3e57d943b6a808347a,35,60),(0x15a72c30a281634ce,36,41),(0x18b9ff5301eab2230a,36,49),(0x21fe6682ebe9fcfdd0,36,59),(0x1cd104b4e17c4ce10,38,52),(0x222c242055a5bc24,39,43),(0x13f783b9d92d8da0f,39,46),(0x1250da5a1a8b8c2a7,39,51),(0x117b3f9eb79f6c1a7,39,52),(0x2103823b2008e044d,43,49),(0x8e399d659f48f363,43,57),(0x127cc3dd4651cbc06,43,58),(0x2242c4c78429ec127b,44,46),(0x5fa3169e7d081b188,44,51),(0x4cffb7f69749fabd7,44,59),(0x1f874030aa7a6a9d2,45,58),(0xdecf6e9d97f72d623,48,58),(0x185ba7f3f123d998,48,59),(0x929015d0781ef0411,50,52),(0x2eaefbd3d149e1ab,54,54),(0x56467765b58f85534,54,58),(0x189145229cd520b74,55,55),(0x3d1767756231c2375,55,58),(0x11ced7cac8a4f9a8c7,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2120 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2120

namespace W113Vega13.C04.N2123
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2123.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x13ca62afeaa91c2add67432,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0xb95aab39dc101fb0ae8228,0x1001100111200,[.raw 2 0x1f5f57f 11 0x1937012b01261907013302]⟩,⟨2,0xb23043856c1c635fbe6f94,0x1102110000,[.raw 2 0x3f5f5ff 10 0x139020133020c020306]⟩,⟨2,0x33d112b77ae4b139f9074,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0xd736bfe8c6defbca047ee6,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x139020c040133020304]⟩,⟨2,0x2eb198effaa3208cbc7b78,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13802013302]⟩,⟨2,0x4474610ceb0e92d4fd938c,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0x48940c17cc1938061f6872,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,0x421d0ee72e36db7bd923d8,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020134020b04]⟩,⟨2,0x2e46775ea440df08805e8c,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x35d90236af2f5d3b6dee76,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,0x1d1c2b94d67b40d6ae18ea,0x1011010000112,[.raw 2 0x1d77fd7 6 0x12e02013002]⟩,⟨2,0xce69ce0d4a06ecab2db98,0x1210110101100,[.raw 2 0x1dd775f 10 0x131020c020306013602]⟩,⟨2,0x928c4727d7bc9f07f1bd0a,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021937012b01261907]⟩,⟨2,0x45e7dc2f6e489256db2e86,0x101001010021,[.raw 2 0x377ddfd 31 0x136027d3b7d3a4b32642d012b062701fa24141f1415141428100a0f02de19]⟩,⟨2,0xd064dae21870cdf9140a12,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x297190c7c59eaa8a13f786,0x110012001111,[.raw 2 0x35f7f55 10 0x1330203040139020c04]⟩,⟨2,0x607e5a02377215416a14a,0x110011000211,[.raw 2 0x35f5ff5 11 0x133021937012b01261907]⟩,⟨2,0x12e2b3d321ffe03ec461ebe,0x1101001010021,[.raw 2 0x177ddfd 21 0x12f020f3b0538053705340221041f021402101411]⟩,⟨2,0x5d1c025d4fe448c94d2aa,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0xd5ddbff410cfa32086a18,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12e0224020b06013402]⟩,⟨2,0x585ac28219484d7fab95c,0x101001020011,[.raw 2 0x377dff5 34 0x1360201fa3b01fa3a01fa2d012b0129142603c224142114170a150a141e0f04a619]⟩,⟨2,0x1be1c1b66627710835a152,0x10110101120,[.raw 2 0x3dd775f 21 0xf3b0538053705340221041f021402101411012f02]⟩,⟨2,0x2285b717493705d4a64318,0x1110010201111,[.raw 2 0x15f7f55 12 0x1330222020c020308013902]⟩,⟨2,0x74b73cd089cdcff92f9a2c,0x110021000111,[.raw 2 0x35fdfd5 6 0x13302013802]⟩,⟨2,0x4ca7a44d67b531c952c60c,0x1012110100100,[.raw 2 0x1dd77df 12 0x1320131012e060136020304]⟩,⟨2,0x47a36a59e91acbfb5da780,0x1011010200110,[.raw 2 0x1d77fd7 23 0x643b3237322f322e012b0129022703260a167d13013002]⟩,⟨2,0xa5357db9d62b3d3e62ed0c,0x1010010200110,[.raw 2 0x1df7fd7 30 0x13b020c04193601c83001962c062b0127501c0a1b0a1a46184612039015]⟩,⟨2,0x542eac9cd8e123add78fa,0x1010010201110,[.raw 2 0x1df7f57 26 0x13b020c02030650365035503101290a200a1b0a1a2a1201b911]⟩,⟨2,0x77ef9460523c66c253fe8,0x10010101120,[.raw 2 0x3df775f 32 0x13b020304233701fa2f0f2d022a022701aa24141f2e1d28180617061001fa17]⟩,⟨2,0x691e284d8d44a13eb6307e,0x201001010011,[.raw 2 0x3f7ddf5 10 0x136020131020c020306]⟩,⟨2,0x317b213bde1b77408d42a2,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x13b012f0128020c080131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2123.length) := [(0x52ec6f3d53c41fc2f7a8d8,3,38),(0x5442c703169d742211a976,3,39),(0x3a7e594ea230f064aa5324,3,43),(0x15cb4d7e50d07a78141bf60,12,43),(0x1ad5e67408b67fe540ffbb8,13,13),(0x30eee1ad3f3b11880fd5bc,13,14),(0xe16a1e6d15d71499caa90,13,44),(0x9adadd18babd2f32829372,13,51),(0x69518055471f6d1de70104,13,54),(0x1cdeda0f2fde08b62fe138,15,15),(0x39142bdbd86c87bc62d6c0,15,31),(0x6b383790d2fc253a718b54,15,32),(0xab25e981ca0e0dd650a53e,15,45),(0x5143007ca6fa3d43eba37b8,16,45),(0xc01ecf0b1b2be23509214a,17,47),(0xdaa07f457534abbea27ffc,18,18),(0x22db9a959f13b0e51968070,18,47),(0x2020411b715c4aee07aa65e,18,57),(0x22ed8c1f0a5ca3517d6052e,22,58),(0x1125bb848f8fd916bb9290,23,55),(0x68b53885b97a00ebcb344a,23,58),(0x4308f3f0c501cfcbbb9058,23,59),(0x50b7730c74584cfffc5de9c,24,45),(0x2bddbbe9da5472c700d9144,24,50),(0x6dbb369bec7e498917e25e,24,58),(0x362ea199314226ddf8b428e,24,59),(0x4009ac570083eca0bde74c,25,44),(0x4907f011cccfdc0bbb1f6f2,25,55),(0xb2fba6d5c483a28d7c704c,27,45),(0x496e6204fbacaa3129428a8,27,59),(0x5f4dc36b1a5184f2fe05114,28,36),(0x1183fb18768597dc26c2f76,29,45),(0x345e1009a070251d6a2224,29,48),(0xd1bb619662112322b2a938,29,52),(0x1482442b97bc927a636613c,30,36),(0xc2cf1d9070ff0fd26bd888,31,31),(0x3c831d2cdf43d00e065a968,31,36),(0x5b33e3a18d08e855dfaab0,31,45),(0x7b86551a61537841532b2e,32,49),(0x1b3b1f75c8de01e78ec7d76,32,54),(0x1e28496bb7fc2b6621bec50,33,36),(0x2a8884b8d9226b135388,36,38),(0x9d9bde5c0bc3e3e064e3,38,43),(0xd629ef0aae4e6d80cf6a9,38,45),(0x1c6dd52c03ce8238ec3ead,38,58),(0x23e30b5b2df8b04396c2f,39,43),(0x161a410fd081a577b3b8d,39,55),(0x78ed47ef49613e9b65d458,39,59),(0xb0c3d20cc27541e4ad811,41,48),(0xfbdc76e27ac9a0322c91d,41,54),(0x2cf2488408183e0aa38e5b,41,55),(0x692bd26ea8de7d9efb300f,41,59),(0x38a312e5e1ba5d9c24b4fd,42,59),(0x1080d79138bb3b0384e72,43,43),(0x34a0ec8e98bee4528b58bf,43,47),(0x1020fdb5f1f64248369375,43,50),(0x48498191724fba9734f7881,50,57),(0x1821a3fc4e92fc909e77439,52,57),(0xacd05e9a585ded9ebed382,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2123 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2123

namespace W113Vega13.C04.N2126
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2126.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 36 → CachedRows.Data := ![⟨2,0x1cfaf0b8a3e381f9457b80a,0x1011012000011,[.raw 2 0x1d77ff5 13 0x13d020c041930012b01261907]⟩,⟨2,0xa117ea91d747d3a308d2c32c,0x11011000021,[.raw 2 0x3d75ffd 28 0x13d020f3a1937283628322830192f062b06130c122010260f018717]⟩,⟨2,0x171f38f5d87347a01218a498,0x101001010021,[.raw 2 0x377ddfd 29 0x136022d3d053a2d32022b6424022002171216021502141610120f6919]⟩,⟨2,0x610d7d3f85db82c7886d128,0x1101001010021,[.raw 2 0x177ddfd 31 0x12f023c3d0f3a28380f3423310f30032b50240a2210200e160e1032035f1b]⟩,⟨2,0x56c1cde6bcef052aad99a06a,0x101001020011,[.raw 2 0x377dff5 36 0x1360207e83d4b3a193903db32048d2d162b022664241420141714150a1405800f08fe1b]⟩,⟨2,0x64e9e95a7f4275ababa438b6,0x100102111100,[.raw 2 0x37df55f 13 0x1930012b01261907013d020c04]⟩,⟨2,0x1992438fb46c2b48c44fde40,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13902012e020b020306]⟩,⟨2,0x3573d97c2cf9ae1cbb9eda30,0x1102110000,[.raw 2 0x3f5f5ff 10 0x139020133020c020306]⟩,⟨2,0xd8b5dd3c7a72065d6f39a0ae,0x201001010011,[.raw 2 0x3f7ddf5 10 0x136020131020c020306]⟩,⟨2,0x1a6cd2fb558ef1d53f31b808,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13c020131020304]⟩,⟨2,0xff0488dea81f3c15d98ddde,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,0x66091d6af2c7eef78706981e,0x1001001210011,[.raw 2 0x1f7ddf5 21 0x193d1932192f192d012b01293223320f0131020304]⟩,⟨2,0x26ae5c7e25624d0cf8094f0a,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x139020c040133020304]⟩,⟨2,0x2da03f17e832662e8f6a5096,0x1100100110120,[.raw 2 0x17df5df 27 0x28391431502f142d032b2824282206131010160f5f15013d020304]⟩,⟨2,0x64d1d95eb6ae3ee7305acd6c,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0x395ffa73902a674954a86c88,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0x2982f3700e3813b050cbfd44,0x1102001010011,[.raw 2 0x17fddf5 12 0x12f0201340131012e020308]⟩,⟨2,0xeac4123992e3cf40cb0d032,0x1010110101120,[.raw 2 0x1dd775f 29 0x2d3d053a2d32022b6424022002171216021502141610120f6919013602]⟩,⟨2,0xa996d4b893b80551c847a8e,0x1002101110000,[.raw 2 0x1fdd5ff 14 0x139020c0401360131012e040308]⟩,⟨2,0x13fb430f5bb2a13f10d46a24,0x110120100100,[.raw 2 0x35df7df 8 0x13102013c020304]⟩,⟨2,0x239f2ca16b3a3cba18373acb,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x1e80fa3c3da6b5eb235aae69,0x110012001111,[.raw 2 0x35f7f55 10 0x1330203040139020c04]⟩,⟨2,0x225e69af53883a98b8c389e8,0x110011000211,[.raw 2 0x35f5ff5 11 0x133021937012b01261907]⟩,⟨2,0x3e9a2a7e4955ea01268921c3,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x1f707a2aef68459be9fca1,0x1110012001111,[.raw 2 0x15f7f55 10 0x133020c020306013902]⟩,⟨2,0x34b4b5709ffb9fadb2c697ba,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020134020b04]⟩,⟨2,0x3ed8fbb90cde199d158ecd8e,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,0x3d42d489569a8f8e9210aca,0x1112010001111,[.raw 2 0x15f7f55 10 0x12e020b020306013902]⟩,⟨2,0x12c613a681c23cc458ddedf4,0x1101001010012,[.raw 2 0x177ddf7 12 0x12f02013d0131012d020308]⟩,⟨2,0x11242e3431a7027ccf6908ca,0x110021000111,[.raw 2 0x35fdfd5 6 0x13302013802]⟩,⟨2,0x101292dc6583562e2d91b30c,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x477cb51035891b5f61ebf9a,0x1001200111001,[.raw 2 0x1f7f57d 13 0x13702192c012b012632241909]⟩,⟨2,0x1e74e485d3e5957a7180f308,0x110211000110,[.raw 2 0x35f5fd7 13 0x192c012b012632241909013702]⟩,⟨2,0x542a8d0361cf5debd772f20c,0x1011010200110,[.raw 2 0x1d77fd7 21 0x193a19391931192e012b01273223320c3211013002]⟩,⟨2,0x947e2ab0fd5ecf5de19d540,0x10210100110,[.raw 2 0x3df77d7 29 0x2d3d1e3a37394131032b6e240a22062006190e160e10040f6e19013b02]⟩,⟨2,0x4a1064027b5c84c79ddc1cc,0x100100110201,[.raw 2 0x37df5fd 19 0x1360131012d06193d012b0126320c3203190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2126.length) := [(0x15fbf1449161ba25108853158,13,14),(0x1019e88207b9be2bd5a656c0,14,43),(0x9f875312da46402ed988c070,15,15),(0x33457e7f06078deac7cdbacc,15,31),(0x2c809bdea6de234166b51942e,15,45),(0x18674333623e3d00a9fa0b5fe,15,49),(0x2741002a8d0f11a33ac6d22,16,43),(0x105668ae71bca64916cec67c0,18,18),(0x448031f023e82aa240eed43c,18,19),(0x3595c3bf06a19504b12aac9c,18,43),(0x1051634d888e250c7d5ed814,22,22),(0x822fb6284aa565f9c29f101c,22,24),(0x4d63f39bbecf46269e795700,22,31),(0x7c980df504004f21ae48c20,22,43),(0x1a5ebd185b6d93d0db0a710a,22,58),(0xb47bc46f49f2a2a148399cf2,23,55),(0x14972c3b40c1843e40d7e660,23,58),(0xf84aafe6e0b5a6ff53d50b0,24,24),(0xf84aafe6e0b5a6ff53d50b0,25,29),(0x2661ee6419770f6a0cac24868,25,55),(0x25872eadd9fe5244687d432,26,43),(0x2ccfe01d83e495a0ee2c0c68,26,55),(0x1515090abd7f9d1ae25fc02,27,43),(0x885ace519002d3c87bca28a,28,48),(0x14b0248567336acd875636f32,29,48),(0x4c973b4ca44c7b8a1657cf9c,31,33),(0x2533c99952ff9e6f9bec308,31,43),(0xcb2e9e390528e5e134e5ba,33,43),(0x420e95f698ae588f6f114542,33,45),(0xace37703b6e350bd08a48038,33,48),(0x34b3415c637ef0dbdfe820e2,34,42),(0x2d0ff16714f2950103eab0ec,35,38),(0x265109f4c694f5f46771700,35,39),(0xba67179ecda058db3b041e0,35,41),(0x3840f37d46e0123104aa53fe,35,42),(0x6baf0af2bb3279557162fcbe,36,38),(0xf7989110a3aca766a946af2,36,39),(0xb1638f68f3ede62195b1e518,36,42),(0x117f72530bacb02373f39053,38,48),(0x2569edee0fc0f5d072126aaf,38,54),(0xde67bbaec08f896b8b9dd0b,38,57),(0x362b59056e723b63ffe812f,39,43),(0x159465bc4791e85426bd8046,39,55),(0x91f42f470d48a348f22908c,39,57),(0x7951979549da5378c8c694d,39,61),(0x1c7c2fe5ef52fd5530e8ede7,41,45),(0x1eae88dc1aceba3e84090cb1,41,54),(0x6ade0fcf5a75f769f1353d1,41,55),(0x4896f6695aee02c77528d828,41,61),(0x3701faf78dbc3276fbad0c6,42,43),(0xb95be1a58307c762fe1fdb,42,45),(0x510cb59467f133b51078907,42,49),(0x1b0a218bee4e52d4b7eec77e,42,58),(0xc5d5c7d8d840162c981bba9,42,61),(0x1e178fe043b4f6a42678c3f,43,43),(0x2cbcb3c95c10740a7910caf32,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t2126 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2126

namespace W113Vega13.C04.N2127
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2127.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3565e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13d02012c02]⟩,⟨2,40845,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,34448,0x1112010001111,[.raw 2 0x15f7f55 12 0x13d012e012c020308013902]⟩,⟨2,42667,0x1112010000111,[.raw 2 0x15f7fd5 10 0x13d012e012c06013402]⟩,⟨2,21292,0x1110010201111,[.raw 2 0x15f7f55 12 0x1330222020c020308013902]⟩,⟨2,70054,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13902013d012e012c020308]⟩,⟨2,0x217e5,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13902013d012e012c022402030a]⟩,⟨2,68339,0x1102110000,[.raw 2 0x3f5f5ff 10 0x139020133020c020306]⟩,⟨2,3753,0x1101210000,[.raw 2 0x3f5ddff 12 0x1390201330222020c020308]⟩,⟨2,37691,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,12170,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,55446,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,53112,0x1110210001111,[.raw 2 0x15f7f55 14 0x13d012e012c022402030a013902]⟩,⟨2,0x2d31c,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,19160,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13c020131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2127.length) := [(7905,0,0),(16758,0,1),(16636,0,2),(15981,0,3),(15795,0,4),(15973,0,5),(15905,0,6),(15928,0,7),(15957,0,8),(15962,0,9),(15945,0,10),(16155,0,11),(16121,0,12),(7799,1,1),(15620,1,2),(16038,1,3),(16721,1,4),(16023,1,5),(15955,1,6),(16102,1,7),(16091,1,8),(15974,1,9),(16195,1,10),(16157,1,11),(15933,1,12),(7864,2,2),(15983,2,3),(16633,2,4),(15897,2,5),(16307,2,6),(16314,2,7),(16046,2,8),(15969,2,9),(16198,2,10),(15805,2,11),(15991,2,12),(8068,3,3),(15981,3,4),(16176,3,5),(16174,3,6),(16154,3,7),(16155,3,8),(16210,3,9),(16135,3,10),(16164,3,11),(16178,3,12),(0x6635a,3,13),(0x40fd3,3,30),(67814,3,31),(0x123fb3,3,32),(64157,3,43),(0x1d5002,3,44),(0x116e7c,3,49),(40271,3,51),(0x1a0713,3,58),(7932,4,4),(16062,4,5),(15710,4,6),(15769,4,7),(15961,4,8),(15984,4,9),(15919,4,10),(16260,4,11),(15946,4,12),(8119,5,5),(16034,5,6),(15983,5,7),(16121,5,8),(16166,5,9),(16093,5,10),(16440,5,11),(16244,5,12),(8394,6,6),(16645,6,7),(16218,6,8),(16243,6,9),(16222,6,10),(15264,6,11),(16116,6,12),(8263,7,7),(16142,7,8),(16151,7,9),(16184,7,10),(15537,7,11),(16293,7,12),(8043,8,8),(16163,8,9),(16103,8,10),(16156,8,11),(16287,8,12),(8084,9,9),(16124,9,10),(16185,9,11),(16306,9,12),(8055,10,10),(16126,10,11),(16275,10,12),(60613,10,24),(0x796a7,10,48),(0x3a123d,10,49),(0x28409e,10,54),(0x172dd5,10,58),(8569,11,11),(15946,11,12),(7939,12,12),(0x371c2,12,43),(0x4a6ea9,12,45),(0x127819,12,54),(0x2f062a,12,58),(0xb5018,12,60),(0x9ae01,16,45),(615,16,54),(12057,18,43),(8259,22,43),(0x396ea,22,58),(0x40df2,23,58),(0x3c9d5,24,36),(39273,24,44),(0x201ab,29,54),(0xd23b4,31,36),(562,31,43),(5935,32,43),(0x2461d,32,44),(21852,35,39),(75585,35,43),(0x8d486,35,46),(0x3dc1aa,35,49),(0x2d197a,35,55),(0x4286e,35,56),(0x1977e1,35,58),(0x1257ee,35,59),(0x1a5d11,35,61),(0x93150,36,40),(63728,36,43),(92074,36,45),(0x17f78f,36,48),(0x57dc09,36,49),(0x9a67c,36,52),(0xc7ec1,36,54),(0x11f804,36,55),(0x2a8176,36,58),(0x3c312,37,58),(1375,39,43),(1503,43,43),(78133,43,44),(53342,43,49),(55864,44,48),(0xbab86,44,49),(0xafb65,44,51),(0xf5e1c,44,54),(0x8e1d2,44,58),(0x4390a,46,56),(0x84f90,46,60),(0x3f689,48,58),(0x2be33,49,54),(91670,49,58),(0x760ec,51,58),(0x82713,52,57),(0x127be6,54,55),(0x344dd,55,55),(85265,55,56),(0x798d0,55,57),(0x3168b,56,57),(0x67007,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1721,![11,-6,2,0,-1,9,-15,6,10,10,13,-13,-40]),(381,![4,3,-12,0,12,10,-33,-24,-1,-1,-3,40,-4]),(50581,![3,-1,1,0,-1,-4,2,2,-1,-1,3,4,-1])]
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
theorem conclusion : AffineWireTree.Solves t2127 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2127

namespace W113Vega13.C04.N2128
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2128.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0xa769810cc79f782b203cf13a,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0x631022d62e47462ebb746f0,0x210100101100,[.raw 2 0x3ddf75f 8 0x13c02012f020704]⟩,⟨2,0xa765442a5838114fcd027c2e,0x110100201100,[.raw 2 0x35dff5f 24 0x13c0203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0xa1b2bfec598c4482e121450,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x845ba32d4237be8dfd251236,0x110012001111,[.raw 2 0x35f7f55 10 0x1330203040139020c04]⟩,⟨2,0x3a53aecf2a0679663c4dfc30,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x34745fda260df74c5bc0913e,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13902012e020b020306]⟩,⟨2,0x74169bf37324b2a2c08ae7fc,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13902012e0224020b020308]⟩,⟨2,0x3febbc53a1a20c833a1131f6,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x139020c040133020304]⟩,⟨2,0x5852d003c06b0f9712d2f3e4,0x110011000211,[.raw 2 0x35f5ff5 11 0x133021937012b01261907]⟩,⟨2,0x35f9c2ec91c4114c5ad7a4d2,0x110011000112,[.raw 2 0x35f5fd7 6 0x13302013702]⟩,⟨2,0x148d9ee02d9f31516f9209fc,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12e0224020b06013402]⟩,⟨2,0xad3fa0632ded1bb3e0b53cc,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0x2fca95ddf1da058bfd710de0,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13802013302]⟩,⟨2,0x170f8cf152f46b36e6ada4fc,0x110211000110,[.raw 2 0x35f5fd7 13 0x192c012b012632241909013702]⟩,⟨2,0x381780db3194e7d76ac0382,0x110021000111,[.raw 2 0x35fdfd5 6 0x13302013802]⟩,⟨2,0x326cfe6ab112cf1a82cf1e5c,0x110201000111,[.raw 2 0x35fdfd5 14 0x13c0136012e022402060a013802]⟩,⟨2,0xdb96d808109e17e61f1a6bf6,0x110200101100,[.raw 2 0x35ff75f 40 0x13c0204a63b03db3904f13804a62e03902c512b0329032712ae243c1d3c1b04ec1704b00d0fe91b]⟩,⟨2,0x94a902765b6ea4ec982f8be,0x201001010011,[.raw 2 0x3f7ddf5 10 0x13602013c020c020706]⟩,⟨2,0x4c347cf3bf6303a70d57c404,0x102001010011,[.raw 2 0x37fddf5 26 0x13602643c193819347d2e0127042632241e170a16141401c815]⟩,⟨2,0x113abf87b2aaadc9e7b5ca62,0x101001010021,[.raw 2 0x377ddfd 32 0x13602193c7d3a19391938192e052b06270426058a2401c82332160a1402ac19]⟩,⟨2,0x6a72db483f78b5b577e6bdba,0x1021011010011,[.raw 2 0x1f75df5 12 0x13a01390133020c08013c02]⟩,⟨2,0x6af800826200d370064be50,0x201001011011,[.raw 2 0x3f7dd75 10 0x1360203040131020c04]⟩,⟨2,0x163ef749d4e029ee1623d916,0x102001011011,[.raw 2 0x37fdd75 12 0x13602030401320131012e06]⟩,⟨2,0x11370e006e133c3e052e17a4,0x1001200111001,[.raw 2 0x1f7f57d 13 0x13702192c012b012632241909]⟩,⟨2,0x51739897f1f0c6de6490074,0x100101211001,[.raw 2 0x37ddd7d 21 0x13002193a19391931192e012b01273223320c3211]⟩,⟨2,0x3be6c9acdb914892c8a13d4,0x1001211010011,[.raw 2 0x1f75df5 40 0x4a63b03db3904f13804a62e03902c512b0329032712ae243c1d3c1b04ec1704b00d0fe91b013c02]⟩,⟨2,0x1947ff0833fae923d105ffee,0x1011010200110,[.raw 2 0x1d77fd7 21 0x193a19391931192e012b01273223320c3211013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2128.length) := [(0x3e6bc06652d611681deb3ee,12,38),(0x24a001f08c0a933d51847648c,13,46),(0x20da9ca76b8c9924e8bf7b8c,15,31),(0x166535ff00603af8df02bff6,15,46),(0x1e52b56cbcfae63ffdc8a385e,16,45),(0x62d29e24a914e219e7735ac,20,43),(0x23fe3eeb5a9b87cb483dd6e,21,43),(0x23edd92b839b698cf7de9e32,21,44),(0x952c6b82b32a393a314490da,21,54),(0x53e67e40a4b53e5be11a3fa,22,43),(0x4edb62c77ce3fdee412e833e,22,56),(0x9b7588c280ec486e36acb1f4,23,25),(0x40152465db41678b964b1e2,23,43),(0x71a78d1e16e4fc3169c7ecbc,23,56),(0x85296c2d104c95214565fea0,23,58),(0x49862aacc947c3984c5e8ac,24,24),(0x19efa8b4cc68b67342efbb380,24,45),(0x43dd65458b17add68fded85c,25,31),(0x1dc8598698a33aa534612c0b6,25,46),(0x1a532a3d25a43d38e4196eeee,25,55),(0x1bfbc1746a947a96bb86591b0,26,36),(0x12b80dc6b796722b97fa1c94,26,43),(0x4db60b0ca351a419019a6e46,26,55),(0xf5e03849366f0afb7227126e,26,58),(0x4e82218d3e76a2a87d2776ba,26,60),(0x54d0d53a816a3af5713fdba4,27,35),(0xd6fc158683a5c6b6f0697ff6,27,58),(0x10d7f179039ce9ec88568a090,27,60),(0x4bb5e5987aed726b7631218,28,43),(0x5f232330083155ecc43e2180,28,54),(0x24752d891e4b3e1260c37408,29,32),(0x354fc19de95e2ea5351d5d0,29,45),(0xa6fc5f12f37143c3a5f4d3a6,29,48),(0x1d6be44c41132fe349ca05fc,29,54),(0x12b2cbb109380b1929aff85e,30,43),(0xa0324ada781d8752420767c4,31,36),(0x88ea27689574d8a289aa048,31,49),(0x1af755231730fdb80f5e024fe,31,51),(0xde6fa509e3ae2bbf178face6,31,58),(0x3534c72c668c32f8edbb51f84,32,59),(0x31c7e713ceb74fd3528381b00,33,36),(0xfc9dec3060b3a677b91549d0,33,58),(0x1494549e0d7c95ce2ac973564,33,60),(0x63170f5f9b95dd1610ecd1a,35,39),(0x1185fa6784c6fe827cedc4b0,35,42),(0x3a7ef4371c3a96e67ae1ecda,36,41),(0x478731ef321f1db47e2641c0,36,42),(0x16216fb55710f7c05990e8c,38,38),(0x5573439a8281b02f0438f72,38,43),(0x684dadb1a9af36969bf6c17f,38,58),(0x30327fce350578c49a8069f8,38,60),(0x2a2d7110bd7892f87a43a9,39,43),(0x21d74cfee422548bc84a49a,39,50),(0xeb73a5ca903bf61e2159a43,39,57),(0x85d6d6abdfa77cb232a892c,41,45),(0x265d3672b8fd5c609555cabe,41,46),(0x241b7b6fcd4bbf8a7c59b3a7,41,52),(0x209894655dfb293b7b7e147c,41,57),(0x21a9825ddf36bd5589d36a9,42,43),(0x69c97da7fd0f98b728db2c1,42,58),(0x19339b673a945d6759e5eb3,43,43),(0xa5d5f65bd8fa6a82a21f9268,45,56),(0x7bf387ce5bbf5c6772a101aaf,47,47),(0x460d33d51a8f813b4ace7b80a,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t2128 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2128

namespace W113Vega13.C04.N2130
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2130.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x6970124ab4270a06506fb40,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0x25530008a897a51ded3cac0,0x1210110101100,[.raw 2 0x1dd775f 10 0x131020c020306013602]⟩,⟨2,0x2144e16fb725ad944544870,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x21bc424225466b2cd83181a,0x110012001111,[.raw 2 0x35f7f55 10 0x1330203040139020c04]⟩,⟨2,0x140f2711c0506fe2bfbbbba,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x1450eb6f33ec73069e17eec,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021937012b01261907]⟩,⟨2,0x9b36394c6827267a136a0,0x1012110101100,[.raw 2 0x1dd775f 12 0x1320131012e020308013602]⟩,⟨2,0x2af8c27f657dc89c07bd358,0x1000100111120,[.raw 2 0x1fdf55f 31 0x323b19382d37233214301e2f052b462402210420061d0219100f6e1b012c02]⟩,⟨2,0x30a3f3fa3f3c82e78908c,0x1011010000112,[.raw 2 0x1d77fd7 6 0x12e02013002]⟩,⟨2,0x46e8a7b8ceaa4b0c3da23a8,0x1001010200110,[.raw 2 0x1f77fd7 16 0x13b013a01380136012e0a0130020a04]⟩,⟨2,0x4e5c494536b2e14936e9ce,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020134020b04]⟩,⟨2,0x122c146181dd7ff013d58f4,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,0x12a8cc645c75fa6992c2dd0,0x201001010011,[.raw 2 0x3f7ddf5 10 0x136020131020c020306]⟩,⟨2,0x3187fdb709596f1b96ad844,0x1102110000,[.raw 2 0x3f5f5ff 10 0x139020133020c020306]⟩,⟨2,0x1ede4406285db75209c67c,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0x7697b433f3a118433c8638,0x1101210000,[.raw 2 0x3f5ddff 12 0x13902013b0130012e020b08]⟩,⟨2,0x6e4b050107689b710e1ca9e,0x101001010021,[.raw 2 0x377ddfd 28 0x1360201963b012b012901fa24142114170a15461414100a0f02de15]⟩,⟨2,0x11cff8f95f7d0aa931db714,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,0x80e557d7368bad958db180,0x1001210111000,[.raw 2 0x1f7757f 16 0x13802013a0136012e0224020a02030c]⟩,⟨2,0x16a9cb65531032b55673e50,0x1001010100120,[.raw 2 0x1f777df 20 0x13b013a01380136012e0a01360224020a020308]⟩,⟨2,0x11b57a62bc3505d075b272e,0x1001010101120,[.raw 2 0x1f7775f 20 0x13b013a01380136012e02030c01360224020a06]⟩,⟨2,0x236dbcb2949a39f08d3b6,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x13b0135012f060131020304]⟩,⟨2,0x1ba72cacd2b052dc0c1019e,0x110201000111,[.raw 2 0x35fdfd5 16 0x13a0136012e0224020a02030c013802]⟩,⟨2,0x3d2309ba4354ebef2a7d2,0x1101001010021,[.raw 2 0x177ddfd 18 0x12f02013b013601340131012e022402030e]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2130.length) := [(0x4f4134725d0ff997c009f4c,3,38),(0x46776a6e1cd3dc903a9adc0,3,43),(0xcf815bf8a0224147b68a5a,12,43),(0x1839a5aad7ecfba1130b858,13,13),(0x13b00952c93e4316ee2d74c6,14,59),(0xe9a6318c9a37780f763c7a8,15,45),(0x5233ea7c37329ea6a4ae4a8,15,51),(0x19085ff4b04211bc3ec5f8,16,43),(0x97ceda705e3987804f719b2,16,45),(0x2ac06a7175340de0bce5734,16,59),(0x1561263ff0b2b22e76dadeb0,18,45),(0xac8014645f08a8b14f94f0a,18,59),(0x1f16553cc064a8d08646f78,19,58),(0x140e69853a878b1fc0c13778,22,36),(0x79606eb82e59aeedd2ef7c0,22,55),(0x93f71b9e75eb88e24774104,22,59),(0x12f2c2518960cca6fb663420,24,36),(0x2849d3f5cdaa34b71c89d12,24,45),(0x1fe8af47dfa855c5f98b1518,24,59),(0x36e7501eaee407e78ac06d6,25,44),(0xae40c5fa0901fc0c3e669f8,25,46),(0x6e0bdaeca08e2c0ce1fe2d8,25,55),(0x2426d82b3a2c78255c29bb8,26,36),(0x4204ca01d25af13e7ca55dc,26,59),(0x280d4835a2e6fb45bd1bd10,27,36),(0x10bf920557111856d7b11d5c,28,36),(0x101caafae6d175b2b1b6300,29,29),(0x5b102213911b64bb9fb81c,29,49),(0x240c0a92f293afc8d684362,29,58),(0x18e9726c10de642bcb597c2c,31,36),(0x9bb7b17ce9b267bfef21c48,31,45),(0x5d32b367240c0fb308dc5f0,31,59),(0x11475483c653a1cccb8fe6,32,38),(0x19c6d251958f223500f921a,35,41),(0x169b5af478177cc8232ecf4,36,38),(0x3aeb1e8d1a409e1e09d8f76,36,43),(0x743da7cb5b0e8724a0a741,37,57),(0xf391e6bcc9612faac2701c,38,45),(0xfb6da9adb5130826bd4969,38,54),(0x62b902bacb939bf39d5969,39,57),(0x3af85cb4f2a3507c02bb9f,39,58),(0x188702727227658c81b1d2f,39,59),(0x8729b38f844cad586537a2,41,58),(0x20ee462b323cada43c0aaa,42,58),(0x12b3f2c7dcf6421cbfcffb,43,43),(0xf4cc03d28d0da8b083ba13,43,46),(0x1e46b9325c8b9f0b8a73ce5,43,55),(0x1b90fbf0902399e68913311,43,58),(0x19436dc0491513809f4a1052,44,46),(0x39ef7a289e70a44a2f7ef60,44,53),(0x66c2e6adb176e5a34ada73c,44,57),(0x113a5375f124b946dc402377,44,59),(0xb334f683555326083698de5,45,56),(0x15348d32fa45a2e057a02e8,46,49),(0x14c29b78dd2f3d3f09ee7050,47,47),(0x9e48f5d8bc97dd8f2049466,49,49),(0x503d1ed4a26c8810b8b6996,49,51),(0x740b7ec9a0686667b190bb9,49,53),(0x8722da98f53f77e485f63ea,50,54),(0xac697d0981fdb8a7e62c818,50,58),(0x229e4c03cf7b1eafac8c07a5,52,55),(0x1aca0befb4400d007b669d8,53,55),(0x17a35bdbe73c2d3dab352e7,55,55),(0xad7b009a38bfeae71f0a2b4,55,57),(0x1b81378329ff536b49ee638e,56,57),(0x1174ae83309b8aada4f6335c,57,57),(0x64a9c683ccff5b561f71a66,58,58),(0x17c68a6306c545c6850de8f4,58,59)]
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
theorem conclusion : AffineWireTree.Solves t2130 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2130

namespace W113Vega13.C04.N2133
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2133.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1b74d,0x1010110121100,[.raw 2 0x1dd775f 15 0x193d012b01263224320c190b013602]⟩,⟨2,58503,0x110120101100,[.raw 2 0x35df75f 8 0x131020304013c02]⟩,⟨2,0x3f35c,0x1102110000,[.raw 2 0x3f5f5ff 10 0x139020133020c020306]⟩,⟨2,15392,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,9819,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x139020c040133020304]⟩,⟨2,11485,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,48410,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13902012e020b020306]⟩,⟨2,74988,0x201001010011,[.raw 2 0x3f7ddf5 10 0x136020131020c020306]⟩,⟨2,32389,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13c020131020304]⟩,⟨2,0x1d431,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,48672,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,38786,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,31168,0x1110210001111,[.raw 2 0x15f7f55 12 0x12e0224020b020308013902]⟩,⟨2,92027,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,14467,0x110102101100,[.raw 2 0x35df75f 10 0x13a020a020306013c02]⟩,⟨2,32667,0x1011010111002,[.raw 2 0x1d7757f 16 0x13d020c04013a0136012e022402030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2133.length) := [(2220,0,0),(6397,0,1),(5707,0,2),(6112,0,3),(6217,0,4),(7428,0,5),(6949,0,6),(6062,0,7),(6381,0,8),(7239,0,9),(5298,0,10),(5015,0,11),(6031,0,12),(3537,1,1),(5220,1,2),(6345,1,3),(6720,1,4),(6627,1,5),(6214,1,6),(5453,1,7),(6506,1,8),(7098,1,9),(5113,1,10),(5192,1,11),(6180,1,12),(3653,2,2),(6158,2,3),(6182,2,4),(5841,2,5),(6526,2,6),(7379,2,7),(5757,2,8),(5583,2,9),(7269,2,10),(6988,2,11),(6292,2,12),(0xcf4c8,3,3),(7175,3,4),(6541,3,5),(5993,3,6),(8112,3,7),(6287,3,8),(6152,3,9),(0x319e5a,3,10),(3565,3,11),(6709,3,12),(0xcfecf,3,13),(0x3ba86,3,15),(0x1d544,3,32),(51226,3,36),(14886,3,38),(0x25604,3,43),(0x3e3da,3,51),(0xfb457,3,60),(0x23fb26,3,61),(3465,4,4),(5423,4,5),(6194,4,6),(6737,4,7),(6839,4,8),(6547,4,9),(5943,4,10),(4770,4,11),(6984,4,12),(3246,5,5),(5531,5,6),(5368,5,7),(6283,5,8),(6041,5,9),(6868,5,10),(7469,5,11),(5469,5,12),(3221,6,6),(6061,6,7),(6128,6,8),(5962,6,9),(6407,6,10),(7260,6,11),(6784,6,12),(3124,7,7),(5157,7,8),(6123,7,9),(8308,7,10),(8009,7,11),(3887,7,12),(4095,8,8),(5653,8,9),(5040,8,10),(5566,8,11),(6519,8,12),(3673,9,9),(5742,9,10),(5424,9,11),(6919,9,12),(3764,10,10),(6251,10,11),(5801,10,12),(0x22e9e,10,43),(0x902f2,10,54),(0x2ed2be,10,58),(67781,10,59),(0xd8d6c,10,60),(0x53f637,10,61),(3355,11,11),(7794,11,12),(40159,11,43),(2760,12,12),(0x28f97,12,43),(0x33728,12,45),(0x330d7b,12,58),(0xa123d,12,61),(0x475b4,13,45),(0x2d3a1,13,46),(0x3831e,14,36),(6390,14,43),(3716,15,36),(88194,15,45),(0x43bda,15,46),(0x2e9c1,16,61),(0x5d29b,22,36),(29522,22,43),(33786,22,61),(85,28,43),(0xb6125,31,36),(0x4b7bf,32,36),(2545,32,43),(67675,35,43),(0xb182c,35,45),(69010,35,54),(0x54710,35,55),(0x5c940e,35,56),(9379,35,58),(0x32d614,35,59),(98248,36,38),(0x1e47f,36,45),(0xebf61,36,46),(0x1edec7,36,49),(0x379cd,36,51),(0x14d985,36,61),(9748,43,46),(33141,43,49),(4762,43,51),(0x201a8,43,58),(0x1f20f,44,61),(15850,45,47),(0x125728,45,56),(0x1a9895,46,60),(0x107bda,46,61),(0x116130,54,57),(98294,55,57),(74402,55,61),(0x30a5e,56,57),(0x57e07,57,57),(0x2596cf,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(36480,![4,3,-2,0,2,-4,3,-2,-1,-1,-2,3,3]),(364,![10,-21,20,-32,-25,9,-6,-5,-11,-11,14,40,15]),(119,![17,6,-6,-31,-6,12,-9,37,-4,-4,-12,-39,40]),(345,![12,30,-40,-8,-32,33,7,-5,8,10,-38,-21,-2]),(317,![40,2,-5,-9,12,1,-20,-25,-4,-5,-1,17,-15]),(1249,![14,13,-3,15,20,-38,3,-15,18,16,-20,-15,40]),(7734,![13,9,-3,-2,-5,-5,-3,16,-40,27,11,-2,9]),(1142,![30,26,-36,-19,-1,23,-16,-40,15,15,-35,-15,6]),(717,![39,15,2,25,-6,-40,-13,-7,3,3,15,19,25]),(1671,![11,3,-1,22,15,5,-25,20,2,2,9,-40,-12])]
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
theorem conclusion : AffineWireTree.Solves t2133 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2133

namespace W113Vega13.C04.N2135
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2135
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2135.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 35 → CachedRows.Data := ![⟨2,0x4e3bf5568066bd3a1798cab02,0x201001010011,[.raw 2 0x3f7ddf5 10 0x136020131020c020306]⟩,⟨2,0x1ec01b68a3eccbed5c3c2fdb0,0x102001010011,[.raw 2 0x37fddf5 12 0x1360201320131012e020308]⟩,⟨2,0x2af8c25a91465c121700ca506,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,0x2a628352b0def9c3ce0e4a542,0x210101011001,[.raw 2 0x3dddd7d 18 0x13e02013d013801360131012e022302030e]⟩,⟨2,0x3ecb6d26d20d73173ef316208,0x110101021001,[.raw 2 0x35ddf7d 21 0x13e020d2b0729012602ac230a1a78183c0d02c50f]⟩,⟨2,0x4f58256f3f0cf9cdb03beb57e,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13c020131020304]⟩,⟨2,0x20670c240792688f561132a9a,0x110100121100,[.raw 2 0x35df75f 13 0x193e012b012632221909013c02]⟩,⟨2,0x11847c489f1282b4b649793a4,0x1200101111000,[.raw 2 0x1fdd57f 18 0x13e013d013802230801360131012e020308]⟩,⟨2,0x6c50c11451de1b7f0b80c4de,0x1102110000,[.raw 2 0x3f5f5ff 10 0x139020133020c020306]⟩,⟨2,0x46b9763d96a4cd551abed0742,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0x6dc44150adddf30eabe89aca,0x110120100100,[.raw 2 0x35df7df 8 0x13102013c020304]⟩,⟨2,0x760ca92f1d92a6c31a6c02e8,0x110120101100,[.raw 2 0x35df75f 8 0x131020304013c02]⟩,⟨2,0x205a8ab0128b6e3b8461c02a,0x111011000021,[.raw 2 0x3575ffd 29 0x12c02233e143823372332052b2824282306190a100a0f040d140c5019]⟩,⟨2,0x74c65c27321cb298bcc6b10e,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021937012b01261907]⟩,⟨2,0xfca57190f5a744362fd51a60,0x101201010001,[.raw 2 0x377ddfd 21 0x13b021938192e012b012764243223320a32033211]⟩,⟨2,0x2c9e5405b51812366ecb0806,0x2101111000,[.raw 2 0x3fdd57f 8 0x13402012e020b04]⟩,⟨2,0x122da3739dc3dd3a59de0a57a,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0xf5cd0b96db43e660477d94ee,0x100101110200,[.raw 2 0x37dd5ff 28 0x2933b01fa3a19300c2b012a01266e206e196e0f04a613012e020304]⟩,⟨2,0x3bca2f6b751d79aef0f1bbbaa,0x102101010001,[.raw 2 0x37dddfd 19 0x13b021938192e012b01273223320a3203320f]⟩,⟨2,0x21a8738492a8cfee3a91731c2,0x110012001111,[.raw 2 0x35f7f55 10 0x1330203040139020c04]⟩,⟨2,0xee24eb394c7257241a3baec,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x528023ddfb20c7d22535d6bc,0x110210001111,[.raw 2 0x35f7f55 16 0x1360131012e022404030a0139020c04]⟩,⟨2,0x2baf812ed98175215862f4d26,0x110102001110,[.raw 2 0x35dff57 21 0x193e012b01271907013e013c013a0138012e02230c]⟩,⟨2,0x2f5e5bb0da018281eed57d8,0x110102100100,[.raw 2 0x35df7df 10 0x13a020a04013c020304]⟩,⟨2,0x1aae5d1f96dbd0ce468739650,0x1001010100112,[.raw 2 0x1f777d7 14 0x13c013a012e022202030a013e02]⟩,⟨2,0x139063e859b3f4068e35a94dc,0x1000100111120,[.raw 2 0x1fdf55f 29 0x233e143823372332052b2824282306190a100a0f040d140c5019012c02]⟩,⟨2,0x190d2c70aa9d7d38c3e3d3000,0x110100201110,[.raw 2 0x35dff57 23 0x193e012b012732221909013e013c013a0138012e02230c]⟩,⟨2,0x236e15b1867acf7118476d020,0x110011000211,[.raw 2 0x35f5ff5 11 0x133021937012b01261907]⟩,⟨2,0xb0dee798d1988218517bc62,0x1100101000210,[.raw 2 0x17ddff7 27 0x13d02463e0f390f311e2e1e2c012b50230220081a161806162d17]⟩,⟨2,0xfc7d9b553a21fbd5e9d5df9a,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,0x1c1863b7019cb471b5a2ed394,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x269aedb7825d0ffa153f4cfa,0x211010000111,[.raw 2 0x3d77fd5 18 0x1360131012e020308013e013d0138022308]⟩,⟨2,0x156002ed436bec66a4d3dd70e,0x1210001000111,[.raw 2 0x1dfdfd5 18 0x13e013d012e022308013801360131020308]⟩,⟨2,0x6c212bd76d49a35d6ec619a0,0x110021000111,[.raw 2 0x35fdfd5 6 0x13302013802]⟩,⟨2,0x1eb045f5e97d818e6106bde,0x1110001000211,[.raw 2 0x15fdff5 31 0x13e013d012e022308323e37343731372c022b0220021f021d181a2e187315]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2135.length) := [(0x9c80e1157c547543a420e759c,13,14),(0x3b437da6418a5d92e919e9cf8,13,44),(0xeb4e7ded7b2b532b3a3cea9c,14,43),(0xb4de58c3b23fd1eb1369bf78,15,15),(0x2c6def389d6014a2bbfca0328,15,16),(0x4198c24da7645ffa367eb7610,15,18),(0xc9e29ead84fe9619f7f759b20,15,45),(0x2f2d483de2f0fb025c38cea70,15,61),(0x3f2fc2a8b3fda17d9ea9e88e4,16,16),(0x91ddf11cae1c2efbef1b7116,17,43),(0x2517febaa50c5ebdd864424e,18,43),(0x132ce6e464479a3afde57a24ba,18,47),(0x24da2053be0b1943a85b92134,19,55),(0x1c8940bc7ac9c65c3c64af564,20,22),(0x4085c7d87ea11b4836b0b146,20,39),(0x226cf2dddb40548950da0792,21,46),(0x1cf60923a99ee7ac2fcea6b98,22,22),(0xe264b9afbe19af0faf6ce20,22,39),(0x24e9d3ed493f03814e97600a,23,43),(0x83d0ce5a4f6ca8e5f2a2f7550,23,57),(0x2a53915f8a9f78bcf1807cdcc,24,24),(0x3630aa250f878bb3812c7731c,24,25),(0x429ceb74b4e5961dd6bd46ba,24,43),(0x180789db6c4200b902039b072,24,45),(0x4aba2bad7338e08f6b2dd1104,25,25),(0x444b1765432d5e8d58182ae80,25,46),(0x4a2595f2f9745f45d1de61d9e,29,54),(0x8a9764c3cdf937fb100d38d8,31,32),(0x32a356623c0509a2c83d78ce,31,43),(0x1147328e5f354d9ba5f8275a9e,31,49),(0xad223aac73c2ffdd11e59e25c,33,62),(0x39601e3f9f20512168db836a4,35,42),(0x68c5156ef0c290d0c5f8cdfc,36,39),(0x975ec43cc18b96aab6aea2b,38,43),(0x1e5e582a530f3f0f450e389c,38,52),(0x13a644612273c3485baeaf1cb,38,55),(0x19a7824d023b453a21e7ae9bf,38,56),(0x13e1f4592f3cddd5848a3e77b,38,58),(0x2bdd9cd79c059f35bccd9761b,38,62),(0x32042875f936fae3df3f5fe2,39,43),(0xb8e33066b2d960bceefb4782,39,46),(0x176ef08f24ef729dec4167db5,39,57),(0x18ae3d501717d670d63f32228,39,62),(0x80078bdf72efd0aebbc2dab3,41,44),(0x1fcbfaedde7354c6c7bc1fca5,41,46),(0x10ef1a9ffbec8cfc940362f43,41,52),(0xdf306c504802b60c1337bab2,41,55),(0x3f12f049497def70b6f95e13d,41,58),(0x2e9dec14fdaac76217d0618f,41,59),(0x205efc3d2237286b1798bb21a,41,60),(0x20248fb3b3afc8a0aed38bd40,41,62),(0x1217e9304140dc54f7e2a79e7,42,62),(0x1d9edb81c5535d36cbaa97b53,43,45),(0x1738e40795f0872169e31b43d,43,58),(0x1377cab14a56f4834ba935a15,43,59),(0x1b99715eacb6b9c2211c7822,43,61),(0x8c59d0b2d04f92b2669212b43,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2135 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2135

namespace W113Vega13.C04.N2136
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2136.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,96879,0x110120101100,[.raw 2 0x35df75f 8 0x131020304013c02]⟩,⟨2,3031,0x1210110101100,[.raw 2 0x1dd775f 10 0x131020c020306013602]⟩,⟨2,0x24438,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x1b2f4,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0x1bffd,0x201001010011,[.raw 2 0x3f7ddf5 10 0x136020131020c020306]⟩,⟨2,23158,0x101001010021,[.raw 2 0x377ddfd 21 0x136021938192e012b012764243223320a32033211]⟩,⟨2,0x1b581,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,32632,0x1001010200110,[.raw 2 0x1f77fd7 8 0x13e020130020a04]⟩,⟨2,0x1c715,0x1102110000,[.raw 2 0x3f5f5ff 10 0x139020133020c020306]⟩,⟨2,0x2f449,0x1001010100120,[.raw 2 0x1f777df 12 0x13e0201360224020a020308]⟩,⟨2,33181,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,6592,0x110012001111,[.raw 2 0x35f7f55 10 0x1330203040139020c04]⟩,⟨2,4511,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12e0224020b06013402]⟩,⟨2,3336,0x110101211001,[.raw 2 0x35ddd7d 8 0x130020a04013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2136.length) := [(1754,0,0),(3021,0,1),(2683,0,2),(3156,0,3),(3442,0,4),(3275,0,5),(3370,0,6),(2852,0,7),(3286,0,8),(3245,0,9),(2898,0,10),(3300,0,11),(3309,0,12),(0x169d93,0,35),(2413,1,1),(3128,1,2),(3135,1,3),(2029,1,4),(2972,1,5),(3389,1,6),(4245,1,7),(2992,1,8),(2973,1,9),(3337,1,10),(1983,1,11),(3306,1,12),(2209,2,2),(3166,2,3),(2895,2,4),(2772,2,5),(2731,2,6),(3649,2,7),(2766,2,8),(2793,2,9),(3672,2,10),(3409,2,11),(3448,2,12),(1589,3,3),(3165,3,4),(3173,3,5),(3168,3,6),(3189,3,7),(3155,3,8),(3173,3,9),(3182,3,10),(3176,3,11),(0xe77e6,3,12),(0x1488a7,3,15),(0x1def9,3,16),(0x187ed,3,20),(0xe2e24,3,33),(0x5b6d1d,3,36),(0x20a63,3,43),(0xbc3c7,3,45),(0x267d3b,3,46),(0xbad71,3,60),(0xd6e9f,3,61),(2074,4,4),(3199,4,5),(3376,4,6),(2588,4,7),(3194,4,8),(3219,4,9),(3063,4,10),(4072,4,11),(3097,4,12),(1770,5,5),(2967,5,6),(2566,5,7),(3540,5,8),(3543,5,9),(2842,5,10),(3026,5,11),(2879,5,12),(1906,6,6),(3622,6,7),(2968,6,8),(2963,6,9),(3300,6,10),(3172,6,11),(3165,6,12),(2295,7,7),(2571,7,8),(2563,7,9),(3817,7,10),(2726,7,11),(3337,7,12),(1760,8,8),(3564,8,9),(2832,8,10),(3012,8,11),(2880,8,12),(1777,9,9),(2825,9,10),(3006,9,11),(2870,9,12),(1870,10,10),(3170,10,11),(2904,10,12),(0x3e3a1,10,24),(16178,10,43),(0x8f1a1,10,44),(0x30aba,10,49),(0x27422,10,51),(72908,10,52),(0x1d3919,10,59),(2150,11,11),(3515,11,12),(2240,12,12),(0x2621d,12,43),(0x159ba7,12,45),(0xc982e,12,52),(0x15f489,12,54),(39924,13,45),(0x18d5f,13,46),(14520,13,57),(0x3c97a,13,58),(0x31e32,14,35),(0x193ab6,15,36),(0xb9958,15,46),(12327,15,51),(98870,15,58),(0x45823,16,46),(93659,22,35),(0x95327,23,35),(0x213dd,23,36),(0xe13a6,24,35),(0xf1516,24,36),(0xaaed5,34,58),(0x5bd54,35,35),(69168,35,38),(0x283a79,35,46),(0x18b6b9,35,49),(0xaa083,35,55),(0xd6736,35,58),(97388,35,59),(0x1802f1,35,62),(47783,36,38),(0x148687,36,45),(0x46127d,36,46),(0x12d646,36,49),(0x2767a5,36,51),(0x381f4f,36,58),(0xa2e2d,36,59),(26069,43,46),(26619,43,49),(88493,43,58),(0x44970,44,45),(81563,44,55),(0xc0d7a,45,56),(0xe03ae,46,46),(0x38744,46,51),(0x250d17,46,60),(0x71302,46,61),(84704,50,60),(28999,52,60),(0x23344,55,55),(0x49180,55,57),(0x4c57d,55,61),(0x4bcb7,56,57),(84595,56,58),(0x1b70c,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(348,![10,-37,27,0,12,8,-29,-40,8,8,8,16,-18]),(1374,![6,27,-34,0,-21,22,-3,-15,22,22,-17,-40,-24]),(1398,![19,12,-19,0,1,-4,14,1,-4,-4,-17,2,40]),(601,![12,0,-30,0,24,-8,40,19,-8,-8,16,2,-31]),(362,![11,-40,-19,0,29,14,-4,-40,14,14,-18,24,-4])]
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
theorem conclusion : AffineWireTree.Solves t2136 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2136

namespace W113Vega13.C04.N2137
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2137.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x16091f6e8e12be70d4c7e6,0x210100101100,[.raw 2 0x3ddf75f 8 0x13c02012f020704]⟩,⟨2,0x40669a56b39e7245f7660,0x110100201100,[.raw 2 0x35dff5f 24 0x13c0203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x15a007ba105840d1259652,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0x4bfc9376d431ecc7aee36,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x9a59222a6286d60b946,0x1110012001111,[.raw 2 0x15f7f55 10 0x133020c020306013902]⟩,⟨2,0x974bf8f641ff1de982620,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12e0224020b06013402]⟩,⟨2,0x69eb74f5b62a58b2a3704,0x110012001111,[.raw 2 0x35f7f55 10 0x1330203040139020c04]⟩,⟨2,0x698cd68e3bf01d4d1c11e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x3bc8a6b08c6904efd920c,0x1002110101100,[.raw 2 0x1fd775f 14 0x13a0138012e0203080136020a04]⟩,⟨2,0x432746a9a3c1f4cdd26a4,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x139020c040133020304]⟩,⟨2,0x6b8ff94fe0acee0daa078,0x201001011011,[.raw 2 0x3f7dd75 10 0x1360203040131020c04]⟩,⟨2,0x2f6b2aaf95296919fd0c4,0x1101211000,[.raw 2 0x3f5dd7f 10 0x1340201330222020c06]⟩,⟨2,0x37c2a322ac79c268decf4,0x102001010011,[.raw 2 0x37fddf5 26 0x13602643c193819347d2e0127042632241e170a16141401c815]⟩,⟨2,0xc9fb4a3fcf8502a4f5be,0x102001011011,[.raw 2 0x37fdd75 12 0x13602030401320131012e06]⟩,⟨2,0x3c6c73b7148489172909c,0x101001010021,[.raw 2 0x377ddfd 21 0x136021938192e012b012764243223320a32033211]⟩,⟨2,0x120431a26456c8a8ff09e,0x1102001010011,[.raw 2 0x17fddf5 12 0x12f02013c0134012e020708]⟩,⟨2,0x28633e27b471bda7a2e00,0x1001011210011,[.raw 2 0x1f75df5 24 0x3290127022614210a1f1e1a66190a150a12029813013c02]⟩,⟨2,0x79d2aab013f35dadc4e0a,0x1201011010011,[.raw 2 0x1f75df5 8 0x12f020704013c02]⟩,⟨2,0x5e0bd9c5e056b2e10189a,0x110021000111,[.raw 2 0x35fdfd5 6 0x13302013802]⟩,⟨2,0xb27988669b7807aa16e82,0x110200101100,[.raw 2 0x35ff75f 31 0x13c027d3b7d3832327d2e322c122b032703f4241e1d01a01701820d03c217]⟩,⟨2,0x15ae6c66007ce249b42be,0x1001211010011,[.raw 2 0x1f75df5 31 0x7d3b7d3832327d2e322c122b032703f4241e1d01a01701820d03c217013c02]⟩,⟨2,0x2dfee95d7609142ea4062,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1330222020c06013402]⟩,⟨2,0x1549be53dc56e3647dd5c,0x1011010201110,[.raw 2 0x1d77f57 23 0x1938192e012b01273223320a3203320f013b0224022306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2137.length) := [(0x646b02886c989d5e9bc444,3,26),(0x19febe9766a6c75c2946f0,3,38),(0xaf5143d52bffb4c3bc454,3,41),(0x46eacef513b19febf4c400,10,59),(0x2b17a53e9cd17abb9e762,12,38),(0x55e4efa306d8405d0e6f38,13,46),(0x186275aedaf85792130c84,13,51),(0x2c62d5e587d044709fc246,13,59),(0xb4118b3b97447df68a98,14,43),(0x3582ad56bf954f67d793cc,16,45),(0x10e8c830a4d977b0efe492,16,46),(0x13049e460eac9a2ecd9e14,16,51),(0x888c1eb953f8909ce216,17,43),(0x1482436b819ec972ed106,17,45),(0x1372445823c1ddcfc4e50,18,43),(0xc96d656994172b963b312,18,45),(0xdc1a4d3f75686e4bbb092,18,60),(0x1eae81cfad17286d9a2c2,22,43),(0x7bcbb9b85f73008693f86,22,44),(0x1f582cfbafad91c5f4368,23,25),(0x184d3191adbc9044223244,23,35),(0x561c93e7ca80c74418822,23,56),(0x203a0a03f3637785278498,24,45),(0x36f5a868a6c70b543ab406,24,46),(0x23c4cb1cb6191e8b2b6b2,24,52),(0x38cb151d34cf16cf39268,25,25),(0x27577d081f406007877f2e,25,44),(0x31b692c6e99128266c3256,25,46),(0x27630ba965bacc62153824,25,55),(0x2304cf94713812c91c5e74,25,58),(0x81201c8c6129fbaf5a84a0,26,36),(0x159bbedbf0b72be997f46,26,43),(0x286b3284c121ebb5306a96,26,46),(0x23cc92e336ed13adafd430,27,36),(0x5b85a07931285eb98fa4,27,43),(0xe221e522869af17132dc6,27,60),(0x3010c13b235295f2c75c,28,43),(0x285465510345571709b25a,28,60),(0x22935aac36ddf22463288c,30,36),(0xb72a8266012e84513bf40,30,46),(0x1cf384b91de0f38aeb1534,31,36),(0xbf400b17e59f20ead32e,31,43),(0x1978946b2c120df19cc9ca,31,46),(0x1397a54b7699d044e9b4a,32,38),(0x67e0d9878ad3619bafaaa,32,50),(0x246597b1fa70430503afc6,32,59),(0x231e29f7127e3ed09ede8,33,33),(0x23a72139b613c9b4cc19ac,33,36),(0x4d4b17872f5b1fb87c8366,34,58),(0x32db2a15a4cdad16a3f7e,35,39),(0xc83fce6aee6ca44b1360,36,38),(0x18e113a411900c8754448,36,41),(0x681aa608bff75cd573314,36,42),(0x3c1d3bd004c294814875,38,43),(0x283e7ebaa239d1296aae7,38,46),(0x4055f60dba247e4b5c50,39,43),(0xd7c54d329393d1b4280d,39,45),(0xad0d573e56472eba6eba,39,46),(0x25cc0c123209b2e98d5a3,39,57),(0x3c51abae3ef3ecf0657e24,40,55),(0x2bf4cf99a3e905b4dc61f,41,46),(0x5e380e5308b6b335107,42,43),(0x2fc0c661821067daf7043,43,58),(0x5d9787d970754ceec7cff,43,60),(0x349ff9663ee21049bc9301,44,44),(0xac81ee5f20c17f9ef2108,45,50),(0x77971f8620c19ce3800266,47,47),(0xa50637b4dc4e79e38d71e,48,55),(0x786acafb38cb657818a4b7,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2137 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2137

namespace W113Vega13.C04.N2140
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2140
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2140.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x24882,0x210110101100,[.raw 2 0x3dd775f 10 0x1370134013106012f02]⟩,⟨2,0x33101,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602012f02]⟩,⟨2,0x28a66,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1360133012f06013402]⟩,⟨2,0x1abac,0x1112010000111,[.raw 2 0x15f7fd5 33 0x196380196377d3101c82f7d2e0227032632220a1d0a181e120a1002c519013402]⟩,⟨2,30498,0x1210010001111,[.raw 2 0x1df7f55 10 0x1370201340131012f06]⟩,⟨2,1121,0x1110010001121,[.raw 2 0x15f7f5d 11 0x137021934012b01291907]⟩,⟨2,94409,0x1110010001211,[.raw 2 0x15f7f75 11 0x137021935012b01261907]⟩,⟨2,15545,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013602]⟩,⟨2,91204,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f0201370134013106]⟩,⟨2,63390,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,2587,0x1102111000,[.raw 2 0x3f5f57f 10 0x1340201360133012f06]⟩,⟨2,3948,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13402013702]⟩,⟨2,1802,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,7851,0x1201111000,[.raw 2 0x3f7d57f 33 0x13402193802933701af3101af2f01af2e042a0127058a24321d32180a1203c217]⟩,⟨2,4566,0x1201001011011,[.raw 2 0x1f7dd75 10 0x1370134012f06013102]⟩,⟨2,48305,0x1101110200,[.raw 2 0x3f5d5ff 11 0x1935012b01261907013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2140.length) := [(3317,0,0),(7166,0,1),(6006,0,2),(6337,0,3),(5434,0,4),(7428,0,5),(5764,0,6),(6156,0,7),(5952,0,8),(5704,0,9),(4980,0,10),(6089,0,11),(6337,0,12),(3999,1,1),(6894,1,2),(5011,1,3),(4988,1,4),(6992,1,5),(5888,1,6),(6208,1,7),(5860,1,8),(5724,1,9),(5124,1,10),(5851,1,11),(6183,1,12),(3878,2,2),(5082,2,3),(6272,2,4),(4910,2,5),(6364,2,6),(5950,2,7),(6219,2,8),(6401,2,9),(7139,2,10),(6233,2,11),(5725,2,12),(3394,3,3),(6676,3,4),(6522,3,5),(6547,3,6),(6538,3,7),(6505,3,8),(6562,3,9),(0x4e92ed,3,10),(6569,3,11),(6549,3,12),(0x32293,3,15),(0x53256,3,49),(0xbf9eb,3,51),(0x141619,3,54),(3695,4,4),(5139,4,5),(6842,4,6),(6162,4,7),(6526,4,8),(6503,4,9),(7567,4,10),(6867,4,11),(5997,4,12),(4136,5,5),(5876,5,6),(6742,5,7),(5912,5,8),(5786,5,9),(4271,5,10),(5591,5,11),(6882,5,12),(3360,6,6),(6494,6,7),(6035,6,8),(6131,6,9),(6328,6,10),(6203,6,11),(6451,6,12),(3403,7,7),(5918,7,8),(6016,7,9),(5673,7,10),(5927,7,11),(6543,7,12),(0x290219,7,54),(3218,8,8),(6570,8,9),(6691,8,10),(6530,8,11),(6167,8,12),(3218,9,9),(7121,9,10),(6612,9,11),(5770,9,12),(4028,10,10),(6651,10,11),(6076,10,12),(0x113f47,10,24),(0x7cc7e,10,31),(0x2b625f,10,49),(3087,11,11),(6472,11,12),(2864,12,12),(80552,13,31),(0x2eb25,13,45),(0x66808,13,51),(17503,13,54),(0xd55bb,13,56),(0x26900,14,55),(26703,15,43),(0x1d7b8,15,51),(8778,15,54),(75254,15,56),(0x9a39e,16,45),(0x1c419,16,48),(0x5158e,16,56),(7422,17,43),(0x20a5d,18,36),(0x2b504,20,52),(70357,21,55),(0x1f3b02,24,35),(4838,24,43),(0x3b419,24,45),(0x2f381,24,50),(0x97da4,24,54),(15988,27,43),(0x376e5,28,36),(3889,28,52),(0x2baf4,29,48),(0x7458d,29,52),(1098,30,43),(57163,30,52),(53184,31,34),(0x575bd,31,35),(191,31,43),(0xe55b9,32,36),(2618,32,43),(0x449e8,32,44),(0x5d952,32,49),(0x643da,32,52),(0x6159b,32,55),(80559,33,55),(0xcb8d0,34,48),(0x135471,34,51),(0x24182,34,56),(0x9d93a,35,36),(0x16c214,35,44),(32625,35,49),(0x3e45d,36,40),(0x46249,36,45),(0x3bfc6,36,50),(0x4f6c38,36,54),(0x23dc6a,36,56),(477,38,43),(2016,39,43),(2428,42,43),(736,43,43),(2316,43,49),(5498,43,56),(0x1b07a5,44,54),(0xac375,52,52),(0xe42db,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(530,![15,15,-16,0,-13,31,13,27,-18,-17,-40,-21,16]),(741,![26,17,-22,0,-32,40,-21,-2,4,-4,-25,-4,-2]),(3918,![5,5,-1,0,13,-6,5,-5,-3,1,-24,-11,40]),(1469,![12,3,-3,0,-4,-11,-2,24,2,14,9,-40,-5]),(714,![15,1,-2,0,-11,-17,-32,-33,40,20,6,17,-6]),(345,![15,16,-21,0,-31,28,9,4,14,-32,8,6,-40]),(521,![12,13,-10,0,12,16,8,-31,-5,-24,-40,32,30])]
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
theorem conclusion : AffineWireTree.Solves t2140 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2140

namespace W113Vega13.C04.N2142
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2142
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2142.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x135668d,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1390138012e022208012802]⟩,⟨2,0xa5c52f6,0x1000102111100,[.raw 2 0x1fdf55f 10 0x1390132012d06012c02]⟩,⟨2,0x6fac97a,0x1110010001121,[.raw 2 0x15f7f5d 11 0x137021934012b01291907]⟩,⟨2,0x1479b7e,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13702013402]⟩,⟨2,0x4bb3535,0x1110010200111,[.raw 2 0x15f7fd5 32 0x4b3905ee370390317d2f7d2e02de2d0b2b0b2a1929642409b02308fe17013402]⟩,⟨2,0x183582e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x35cc509,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1380133012e06013402]⟩,⟨2,0x6b9fd15,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,0x6117ceb,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602012f02]⟩,⟨2,0x39f5650,0x1011010200110,[.raw 2 0x1d77fd7 12 0x1390132012e022208013002]⟩,⟨2,0x65e148a,0x210110101100,[.raw 2 0x3dd775f 10 0x1370134013106012f02]⟩,⟨2,0x7627440,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2142.length) := [(0x156769,0,0),(0x2acfb2,0,1),(0x2acc9a,0,2),(0x2ace7b,0,3),(0x2acbea,0,4),(0x2ad4af,0,5),(0x2accce,0,6),(0x2ace2e,0,7),(0x2acb1a,0,8),(0x2acd57,0,9),(0x2acd49,0,10),(0x2acf23,0,11),(0x2acd25,0,12),(0x156745,1,1),(0x2acdf6,1,2),(0x2acd35,1,3),(0x2acb68,1,4),(0x2ad251,1,5),(0x2acbc4,1,6),(0x2ace1a,1,7),(0x2acc34,1,8),(0x2ad153,1,9),(0x2accfb,1,10),(0x2acead,1,11),(0x2ad02d,1,12),(0x1567c8,2,2),(0x2acd53,2,3),(0x2ace62,2,4),(0x2accd7,2,5),(0x2acfbe,2,6),(0x2acff0,2,7),(0x2ad182,2,8),(0x2acb8b,2,9),(0x2ad006,2,10),(0x2ace73,2,11),(0x2acdc7,2,12),(0x156779,3,3),(0x2aceeb,3,4),(0x2ace8a,3,5),(0x2acea1,3,6),(0x2ace4b,3,7),(0x2ace6f,3,8),(0x2ace86,3,9),(0x2ace69,3,10),(0x2ace64,3,11),(0x2ace6e,3,12),(0xa24eab,3,41),(0x19e55d45,3,49),(0xe32c5f3b,3,54),(0x1566cf,4,4),(0x2ad02d,4,5),(0x2acdc8,4,6),(0x2acc58,4,7),(0x2acf54,4,8),(0x2acc27,4,9),(0x2acfde,4,10),(0x2ad3bb,4,11),(0x2acb8d,4,12),(0x1bfa517e,4,44),(0x1681b63a,4,46),(0x18e37d11,4,57),(0x1566be,5,5),(0x2accd9,5,6),(0x2ace83,5,7),(0x2acb45,5,8),(0x2ad30a,5,9),(0x2ac9b9,5,10),(0x2ac6ea,5,11),(0x2ad30a,5,12),(0x15663d,6,6),(0x2acd4a,6,7),(0x2ad10a,6,8),(0x2acf09,6,9),(0x2ad23f,6,10),(0x2ad00b,6,11),(0x2acab3,6,12),(0x15680b,7,7),(0x2acbc8,7,8),(0x2ad267,7,9),(0x2acdd8,7,10),(0x2ac921,7,11),(0x2ad0eb,7,12),(0x3b50324,7,54),(0x1564e6,8,8),(0x2acff1,8,9),(0x2acb08,8,10),(0x2ad28f,8,11),(0x2ad0bd,8,12),(0x156475,9,9),(0x2ad0a5,9,10),(0x2acab2,9,11),(0x2acbb4,9,12),(0x156523,10,10),(0x2ace48,10,11),(0x2ad38b,10,12),(0x474bebeb,10,24),(0x57fb2fb2,10,44),(0xbad156ec,10,49),(0x7fb709e0,10,55),(0xc0618389,10,57),(0x156af3,11,11),(0x2acaec,11,12),(0x273b270,11,43),(0x156478,12,12),(0x8b4952a,12,43),(0x27f05497,12,52),(0x1a12f7d2,12,55),(0x284285a,13,40),(0x14bc5d63,13,45),(0x8ca5476,13,48),(0xea53385,13,55),(0x83759d,15,43),(0xc97cc16,15,52),(0xb9c6b3b,15,55),(0x16fddf0,16,43),(0x13acac36,16,45),(0x23f50ca,17,43),(0x221cef8,19,52),(0x4a3441,21,43),(0x3f6c27,23,43),(0x5e3aa6e2,24,35),(0x1e1e1d,24,43),(0x21ff651,24,45),(0x7568ced,24,46),(0x1a4f5ab1,24,52),(0x29984fa3,24,54),(0xb4474e5,25,46),(0xd261d84,26,54),(0x10be8eb0,29,52),(0x45343e,31,43),(0x195ccf3b,33,55),(0x1363f6c1,34,40),(0x6447f8c2,34,45),(0x774dfe1a,34,46),(0x759686d8,34,51),(0x363f3bb6,34,57),(0x8eb74714,35,36),(0x4b80de25,35,44),(0x503e40c5,36,40),(0x1f3fabd0,36,44),(0x15a6f6ed8,36,46),(0xde6fc0b4,36,49),(0xa8a6d434,36,52),(0xb2bc04,36,54),(0x3fba5b1b,36,57),(0x66b86eb,37,52),(0x3f9f1d5,40,54),(0x9f253,42,43),(0x609097,43,45),(0x888975,43,51),(0x5db839,43,55),(0x27b91e3d,45,54),(0x7cd6302e,45,56),(0x1b9b0aa2,46,55),(0x5512263,48,54),(0x4858f3c3,48,56),(0xda6ce1e,52,54),(0x87743f9,55,55),(0x25534e2b,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4cfde,![10,25,-20,0,9,1,21,30,-1,-18,-3,-40,11]),(0xf55cc,![10,-1,2,0,-1,-4,-30,-9,24,11,37,2,-40]),(0xc706a,![6,4,-1,0,-8,7,5,26,-3,5,12,-40,0]),(0x29bb8fc,![0,0,1,0,1,-1,1,2,-1,1,-1,-4,3]),(0x187aba,![4,4,-7,0,-6,12,-10,-23,7,-8,10,40,-34]),(0x2bcfe,![9,16,-11,0,7,-3,-7,22,40,-26,36,-26,-36]),(0x22416,![26,21,-20,0,-7,40,-16,2,-13,-3,-16,-17,5]),(0x2fbb0,![31,8,0,0,18,-40,0,-3,21,16,-20,-34,34]),(0x4a47a89,![1,1,0,0,1,-3,1,1,2,0,4,-2,-3]),(0x62362,![5,20,-18,0,-15,17,1,25,-9,11,-2,-40,15]),(0x71b42,![5,-9,13,0,22,-40,12,-2,-19,34,-15,-11,27])]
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
theorem conclusion : AffineWireTree.Solves t2142 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2142

namespace W113Vega13.C04.N2143
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2143.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1aaf8,0x210110101100,[.raw 2 0x3dd775f 10 0x1370134013106012f02]⟩,⟨2,0x452d6,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1939012b01261907012c02]⟩,⟨2,45347,0x1000100111120,[.raw 2 0x1fdf55f 32 0x55393c38283723365034092b50241e220a190210120f160d320a01911b012c02]⟩,⟨2,19750,0x1110010001112,[.raw 2 0x15f7f57 6 0x13702013502]⟩,⟨2,47312,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13702013402]⟩,⟨2,0x26d65,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,65479,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602012f02]⟩,⟨2,69067,0x1210010001111,[.raw 2 0x1df7f55 10 0x1370201340131012f06]⟩,⟨2,13356,0x1110010001121,[.raw 2 0x15f7f5d 11 0x137021934012b01291907]⟩,⟨2,8712,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x1e40c,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013602]⟩,⟨2,5568,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020134020b04]⟩,⟨2,49764,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2143.length) := [(3639,0,0),(7299,0,1),(6982,0,2),(7168,0,3),(6980,0,4),(7223,0,5),(6903,0,6),(7185,0,7),(7544,0,8),(6959,0,9),(7562,0,10),(7162,0,11),(6457,0,12),(3543,1,1),(7075,1,2),(6855,1,3),(7111,1,4),(7314,1,5),(6750,1,6),(7082,1,7),(7121,1,8),(7302,1,9),(7065,1,10),(6923,1,11),(7118,1,12),(3551,2,2),(6884,2,3),(7300,2,4),(6792,2,5),(7463,2,6),(7085,2,7),(6771,2,8),(7291,2,9),(7040,2,10),(7252,2,11),(7363,2,12),(3652,3,3),(7182,3,4),(7226,3,5),(7179,3,6),(7219,3,7),(7259,3,8),(7137,3,9),(7216,3,10),(7208,3,11),(7211,3,12),(0x1f1cbe,3,36),(0x41e9d1,3,54),(53469,3,57),(3560,4,4),(7185,4,5),(7173,4,6),(7057,4,7),(6992,4,8),(7085,4,9),(6850,4,10),(7200,4,11),(7401,4,12),(0x13d6d6,4,36),(0x1dfd85,4,55),(3432,5,5),(7486,5,6),(7270,5,7),(7429,5,8),(6959,5,9),(7632,5,10),(7220,5,11),(6511,5,12),(3507,6,6),(7006,6,7),(6583,6,8),(7320,6,9),(6191,6,10),(7091,6,11),(8412,6,12),(3597,7,7),(7267,7,8),(7020,7,9),(7185,7,10),(7171,7,11),(7096,7,12),(3886,8,8),(7074,8,9),(7707,8,10),(6887,8,11),(6422,8,12),(3504,9,9),(7107,9,10),(7359,9,11),(6964,9,12),(3804,10,10),(6872,10,11),(6565,10,12),(0x6ca64,10,24),(0x8a984,10,36),(0xefb4f,10,48),(0x3dd2a8,10,49),(0xb5d58,10,55),(3420,11,11),(7793,11,12),(3897,12,12),(0xa8321,12,35),(0x9b868,12,52),(0x4646fa,12,55),(14390,13,44),(0x247ed,13,48),(0x3dc37,14,57),(15682,15,48),(0x8354f,15,52),(0x68297,15,55),(19524,16,43),(0x92ac6,16,45),(40357,17,43),(12073,18,43),(5983,21,43),(8433,22,43),(10383,23,43),(0x4f886,23,57),(0x14ee38,24,35),(0x9316a,24,52),(0x138521,24,54),(0x2de9c,24,57),(0x35ef7,25,35),(19408,25,46),(24930,26,54),(0xb14e3,29,52),(0x4f418,29,55),(15077,30,43),(1679,31,43),(2153,32,43),(0x31731,32,55),(0x9472e,34,36),(0xd3bf9,34,45),(0x4edc2,34,48),(0x80fdb,34,51),(0x1151b3,35,36),(10259,35,43),(0x7661cb,35,44),(0x1ec5d7,35,54),(0x166e39,35,56),(0x7e785,35,57),(0x15d20a,36,44),(0x21134e,36,46),(0x362161,36,49),(0x22725b,36,52),(0xa7500,40,54),(34115,43,45),(21899,43,49),(25671,43,54),(82228,44,54),(0x1a2322,45,56),(0xaf032,45,57),(0x1c904,46,54),(67653,47,54),(0xb6ec5,48,56),(23699,49,52),(0x1a2b66,51,54),(0x10c3f5,51,56),(0x7b1c2,51,57),(0xa08a8,52,54),(0x23966d,52,56),(0xdd0d1,52,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23543,![2,1,-1,0,3,0,-2,0,1,-1,4,-2,-4]),(231,![6,22,-18,0,7,-3,30,36,-5,-18,-12,-40,17]),(70250,![2,1,-1,0,-1,1,-3,0,3,0,3,-1,-4]),(352,![19,9,-10,0,-9,11,-29,4,28,-4,28,-13,-40]),(7268,![1,1,-1,0,1,-1,1,2,0,1,1,-4,1]),(2642,![11,12,-6,0,7,-11,13,19,-4,7,6,-40,11]),(139,![9,-13,10,0,-6,28,-40,-4,-2,12,-18,-20,29])]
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
theorem conclusion : AffineWireTree.Solves t2143 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2143

namespace W113Vega13.C04.N2149
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2149.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xe1ac0b75c6e37f597c,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,0xcd42aed69bb489df06,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602012f02]⟩,⟨2,0xd642b2b7d064ffbabe,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0xa3fff51cc5ed2a238,0x110012001111,[.raw 2 0x35f7f55 10 0x1330203040137020c04]⟩,⟨2,0x56b936f218aba124f6,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x4d4c60659ca7645282,0x1112010001111,[.raw 2 0x15f7f55 10 0x12e020b020306013702]⟩,⟨2,0x826ddfb00407904184,0x1000102111100,[.raw 2 0x1fdf55f 10 0x13a0132012d06012c02]⟩,⟨2,0x1c75caf8b6ddd351f0,0x1110010201111,[.raw 2 0x15f7f55 14 0x13b0130012e0223020c0a013702]⟩,⟨2,0x911bda63f85db27ed8,0x1102110000,[.raw 2 0x3f5f5ff 10 0x137020133020c020306]⟩,⟨2,0x2f26a53be85079a256,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0xa6cfcc7af131267dc6,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13a0132012e022208013002]⟩,⟨2,0x7980c1746f29f1ec12,0x101001010211,[.raw 2 0x377ddf5 23 0x193c3239193519331931322f192d022b02264b13013602]⟩,⟨2,0xbba08bdbef9313b4a0,0x101201010011,[.raw 2 0x377ddf5 10 0x13b0135012f06013602]⟩,⟨2,0x2d9f64d1d81afc9d88,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013602]⟩,⟨2,0x6e26b56192cc7ce6a,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,0xa34c689de4982899c,0x1101001010021,[.raw 2 0x177ddfd 37 0x12f024b3c01e63b019636019634032b02ac240298230a220420021e1e1d2219221602b61b]⟩,⟨2,0x259d033cd2da0e769e,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2149.length) := [(0x35ceb2adfa713d382,3,43),(0xf0eb33973e7f061048,10,18),(0x397ac7b0df37ebd118,10,24),(0x397ac7b0df37ebd118,10,31),(0x2cdad76b2bb8ad33cf8,10,59),(0x382a21a33c4165224c,11,43),(0x25ecac7ff05ffb876d8,12,24),(0x91e9f5da82c5bfa920,13,18),(0x46f99948b5304540dc4,13,54),(0x361479ffc2ae10259d2,13,57),(0x50624f9fa0dd3fea0ce,13,58),(0x421f128ff51d584200e,13,60),(0x302043b38e51d8fe8bc,15,45),(0x19097e16dfb3489f532,15,54),(0x34591e72e09e72b6624,15,58),(0x5507f9d66e885b3ea4c,18,35),(0x2f479e1178278c6b330,18,36),(0x581039f7202c9714a0,18,43),(0xbf1b0b9858da14b08e,19,57),(0x1677097d3e02e7825c8,20,60),(0x6ceaf596ec3690d754,22,36),(0x71114001891e3636e88,23,35),(0x341d7a02ab2518b74c4,23,36),(0xe7e0f0f9a3726e6e22,23,57),(0x8b572e974bfabdc0e5c,24,35),(0x3975ac22d2e27b66f40,24,36),(0x54fd9ed6277d6844,24,43),(0x1f68e5deda56a6f1422,24,46),(0x295a90536f19e480bb8,24,54),(0x51915d52791e2fa380,24,57),(0xb7ef4bcf971959038,25,25),(0x200ede04073b7cd8c82,25,60),(0x19e2f874a39f45329aa,26,57),(0xbe475e4d070eeb2be,29,55),(0x2567a812053f2012b0,30,36),(0x1aa380c8ebc64915740,30,60),(0x11d9f55e0f8144b1328,31,35),(0x13339e5e0bfa61f9a9c,31,36),(0x147fcc4cc4d523bd1b8,31,57),(0x312e032df55caca274,32,56),(0x364764825dbb7d1db82,32,59),(0xfe3fcb048ba5564d86,33,57),(0x398e6cf08cf7cd1aa0,34,43),(0x679774c5d656981161c,34,44),(0x5525afacdf42b40bcf4,34,48),(0xb460ed65127dea0586,35,43),(0x10f2727b1e1c599533bc,35,49),(0xbe70d5631008707878,36,39),(0x6d686a85a57ef26afe,36,42),(0x7d810b9a3cda157e812,36,49),(0x114a999e2fa39e2efe,38,45),(0x561a986f3f097f4376,38,57),(0x8961dfa14d20de93d,39,57),(0x1f13084df1d991f7e,41,57),(0x1497c9e22135c35f33,41,60),(0x389b764faf4b1089cb,42,57),(0x843c7b03b457c7e0c,43,43),(0x49f6084474801f3a57,43,44),(0x44ca9e28fdd4b319df,43,46),(0xdef0d95741bf0e8e7,43,49),(0xb13d8ea4c6a9e940ba,43,54),(0x880d860bbe403ebc430,45,47),(0x7ed4eecdc6042f17b83,45,56),(0x49589e04b169ec76033,45,58),(0x3e59dd4138eacc54492,45,59),(0x2f42c9f0e2e40fd05f9,46,58),(0x7f1c4b1671b3529d665,47,47),(0x103f22639fd3b19ce8d,52,59),(0x603f8768a760e7e72b4,54,54),(0x5e613cab7fa366a90c0,55,55),(0x18a5230b90ce162766c,56,56),(0x634076c8dcc920b25bc,56,60),(0x87b27b45ea54b8ca4c5,58,58),(0x60644d6db1e869badd2,59,60),(0x23c3b31b75cce316c84,60,60)]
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
theorem conclusion : AffineWireTree.Solves t2149 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2149

namespace W113Vega13.C04.N2151
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2151.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x71d16b27bad1c7cef80130,0x1010210101100,[.raw 2 0x1df775f 29 0x136021e3d143b0f3919381e370a3105300f2f012b0c1d0a1306124b19]⟩,⟨2,0xc60f79acd00e5e396fef9c,0x1010120101100,[.raw 2 0x1ddf75f 29 0x136020f3d053b0a3a19390f380a370f310a2f0a2206190218020d2319]⟩,⟨2,0x2725fbc55ffed084de3124,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602012f02]⟩,⟨2,0xe819e2386518a4a55d5540,0x1001010100120,[.raw 2 0x1f777df 20 0x13d013c013a0137012e02220c01390224020a06]⟩,⟨2,0x15fe5e24f02baa189e71782,0x1001010200110,[.raw 2 0x1f77fd7 18 0x13d013c013a0137012e02220c0130020a04]⟩,⟨2,0x66e268b1a2167baa95def8,0x1110012000111,[.raw 2 0x15f7fd5 10 0x13c0133012e06013402]⟩,⟨2,0x61a8e25c34168583c4b1ce,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,0xe70a57458f1828db9792dc,0x1000102111100,[.raw 2 0x1fdf55f 10 0x13a0132012d06012c02]⟩,⟨2,0x11620268d49728d5b61f988,0x210110101100,[.raw 2 0x3dd775f 10 0x1390136013106012f02]⟩,⟨2,0x659e3f92d2340be54221ba,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x8b197ff76539f89c366190,0x1002110100100,[.raw 2 0x1fd77df 16 0x13d013c01370131012e0a0139020a04]⟩,⟨2,0x875fc3a19503e5d3440c66,0x1010010201111,[.raw 2 0x1df7f55 46 0x1390136012e022402230a02ac3c079d390d8b370bf53107842f01290c270c2602ac223c1d3c1878120a1113921b]⟩,⟨2,0xa65d559c5b295e55f3fe3e,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013602]⟩,⟨2,0x1f58a63f49cba4f11dc582,0x101021010011,[.raw 2 0x377ddf5 29 0xf3d053b0a3a19390f380a370f310a2f0a2206190218020d2319013602]⟩,⟨2,0x156581e32b853cfc583111a,0x101201010011,[.raw 2 0x377ddf5 29 0x1e3d143b0f3919381e370a3105300f2f012b0c1d0a1306124b19013602]⟩,⟨2,0x3eec271932d1ce6b4465e8,0x1110210001110,[.raw 2 0x15f7f57 10 0x13c013b012e06013502]⟩,⟨2,0x84bf2328aa9a042c62cab4,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x4b99d1647f5bf29f851c6c,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0x162c011dbfefac342e6ee,0x102101111000,[.raw 2 0x37dd57f 31 0x4b3c193b01c839643732346431032702263222141c1418141202c519012e02]⟩,⟨2,0x102c63c84770c5bea03b7a,0x1001001210011,[.raw 2 0x1f7ddf5 23 0x13901370132012f022e04240423020f01390136013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2151.length) := [(0xbc9dc26db5472a29ae5c4c,3,38),(0x5212e39371781501632370,13,32),(0x376ddaca54f6a7c87c992,13,38),(0x12cfc2f10a003e7e340f88e,13,56),(0x3dc8f52526a5959295382fc,13,58),(0x31a7a62ac749ae93cf57f7c,13,61),(0xdaa4440dadbcc7f3e27740,14,60),(0x5f8cc89011eec3fb93a4360,15,45),(0x6abd26bbdee49d493fc30ca,15,58),(0x29011f7b143246b5c036ebc,17,35),(0x2ab71f68c19f37caad0c9e8,17,60),(0x48ad331080b8fd72f72230,18,43),(0x129a9b46e90cc4afa3df5b0,18,45),(0x89fb5979904c7f7365a090,18,57),(0x6ad705ced857c7492b19e6,18,60),(0xb565e5a6b1ad0b3d81e65c,20,55),(0x14e333c2ba43e5e51404bf2,21,56),(0x22e976c564939bf3ab03f18,21,61),(0x3ee92a672a7fa85839e0d88,22,56),(0x228793c43e27de28accf1d2,22,59),(0x3986c382ddf5c7861e4f2ea,22,61),(0x6ea66dc749acbeae2c63734,24,35),(0x59983efa36bb02bf8e6f9ec,24,54),(0xa4d671e356b378c1f1fad0,25,32),(0x54aaa0f4a40a64602090a24,25,35),(0xca4fde461fdb06414a142,25,38),(0x9b2d596ed4e0c9767e5e88,25,45),(0x15b741d9eee47387fcefe12,25,61),(0x15131e4ad0655b31e0bf7dc,26,35),(0x5887d405ca0d9d03ba41e,26,58),(0xc6cd0ea89f9e70089fa464,28,59),(0x194e4a363d5d8e24fce333c,29,29),(0x210f5098e164d56aa2f310,29,49),(0x1f50ce7739b4eda909ebf70,29,55),(0xf2bfe8e913f28b578bd404,30,35),(0x46cdd30f1f3d2930c4280c,30,58),(0x3110f6548759eba4c7274,31,43),(0x28f50673eb71f62ff495ac8,32,36),(0x39bf1b7458cd3005835ffe8,32,56),(0xe9c7150e2c244da3dceb44,32,58),(0x301eabaadbaceb09f57ff4,33,56),(0xaf2b7b19a4d581f090996a,33,58),(0x3b39799602c24c062758b20,33,61),(0x379aedc88bc444d0ee636,34,42),(0x3c8cc6173e373ae5b570b6,35,38),(0x9b3ebf41e1f53bbd5e758,35,39),(0x66b4ee6081408f304c6454,35,41),(0x102585bf9c951cca5fec3e0,35,42),(0xc56299acfbad99ba3f1f08,36,38),(0x156d37851cbf76dfed2a0b2,36,42),(0x1b2d5dd75d0b9c8441d997,38,54),(0x441043999838eb56bf55b,38,61),(0xbed5fa06cccb1d6dd533,39,43),(0x2b3e8f56c54ff4dac4653d,39,55),(0x2e9342439cf78a666c2290,41,49),(0x470727f8830b47196fd143,41,55),(0x17bb0c8e583d2cc0d518ae,41,56),(0x4de2acb618509c027e8cf,41,58),(0x1389ee7e8ca2d593dbf75c0,41,61),(0x4a5aaae79ed46ef498241,42,43),(0x7b70d1f63160976406f59,43,43),(0x2de2af48f933ef20c37d47,43,49),(0x9f87eb3b6883def182e514,43,54),(0x755b1049cca7154d4bd9f7,43,58),(0x47e6039b6a765793a48970,43,60),(0xb9f16d825acf0b91196245,43,61),(0x147d26a17cd148374c9c559,45,45),(0x51aad9003e20c8b2bf2caaf,45,60),(0x92d922f0c7c10664c5a8bd1,47,47),(0x75796de662b0f46118607bf,50,61),(0x58ee9ecc8081b2cbded9604,55,55),(0x2f1d9ccb1154b392657e0c5,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2151 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2151

namespace W113Vega13.C04.N2153
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2153
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2153.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6de7146d1a0a20637a4,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0xbf6fe8e0431aafeef94,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013602]⟩,⟨2,0x2fa578cc30bfcbe74ac,0x101201010011,[.raw 2 0x377ddf5 10 0x13b0135012f06013602]⟩,⟨2,0xf2ffade89933d34c630,0x121001010011,[.raw 2 0x377ddf5 10 0x13d0139012e06013602]⟩,⟨2,0x93679e101b467f88854,0x210110100100,[.raw 2 0x3dd77df 8 0x131020139020c04]⟩,⟨2,0x6d2ea18d28bf4f6d50,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,0x153319624c56fdbb566,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x499ce905b310e918d76,0x1020110101100,[.raw 2 0x1fd775f 10 0x13602013d0139012e06]⟩,⟨2,0x534800c7da675b31914,0x1000102111100,[.raw 2 0x1fdf55f 10 0x13a0132012d06012c02]⟩,⟨2,0x63bad4397e43ae5644c,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,0x309dd476ad1c174bac0,0x110002000111,[.raw 2 0x35fffd5 30 0x13e02193c7d3b193a193632347d3201270426321914184617140d02de19]⟩,⟨2,0x466063f691360439a2c,0x110001000211,[.raw 2 0x35fdff5 24 0x13e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x6fcb6f8d41fed31ecbe,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0x89fa103f50a3563c3c0,0x110210001110,[.raw 2 0x35f7f57 8 0x13b020135020c04]⟩,⟨2,0x221f73e9d31422c3a4,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13a0132012e022208013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2153.length) := [(0x289fac1f5db31c7aaefc,10,24),(0x37f70da6023ac410dc98,10,49),(0x2818bc189ad90dbe1d24,13,24),(0x798ab1f0e8d6d4140f9c,13,62),(0xbeee81bc70b13b12aa4,14,35),(0x5e9d43db1c1099ff70,14,43),(0xa80a869a44361e093c,15,15),(0x76cc28ad00cc5a46722,15,45),(0x16017b3c9e10f79113fe,15,56),(0x467e7d11a1cfc0d10e4,16,62),(0x6f79b53bf664ba6a26c,17,57),(0x403a30e65bf8b6ee19e,18,43),(0x2b977b9001127bf7c440,18,45),(0x32858ef507402c5b7f34,18,61),(0x3a43a9c8b3080526434,19,57),(0x19a0c7d0506dd81e9af4,19,62),(0x30956401a0276f9f7ba,20,54),(0x44e0a4b9800cd92b2c0,21,54),(0x1a5e39336a5a52a81c1c,22,34),(0x2687a74b9952e1916694,22,36),(0x26842273be9e48e7b43c,22,44),(0x59bac7f1008a63a5f76,22,59),(0x10a0fc8d8b4496dcb526,23,46),(0x5c69ad87c83568f8320,23,54),(0x581f416f4b2d0826a2d4,24,35),(0x1d96c5ce814d9335ba8,24,43),(0x16fbf4e563e64f388ca,24,46),(0x35deaf5fcfffc91de72,24,54),(0xbd7ba1f2c2869b8fd74,24,61),(0x10eec51c59d8bddfc73c,25,34),(0x27f3ef1f90f440c6a53a,25,44),(0x1fc80977b253d0e48f6,27,57),(0x302c0571393a3e3b5ea,28,56),(0x20481c21ea61196d1108,29,44),(0x20465eef3c79dfe42e02,29,46),(0x11016e4855c2a1552724,29,55),(0x36369bd76d7f314021aa,29,57),(0x14cb27e6b30540f4bc76,30,57),(0x3b582be5860111f6c858,31,34),(0x367cbe98436a3550f54,31,54),(0xaa5b239bddf178e8db6,31,62),(0x63be8de44e0e3398bce,32,46),(0x1768a0767c269ac5ea6c,32,57),(0x2027902edb01f7f654f2,33,62),(0xa43168cacc3ecc6712,34,42),(0x47a91a7e55c23f848628,35,49),(0x99f80aa4e5097fc7848,36,39),(0x9701b3b6b039371fdc,36,42),(0x16af1885c2358d41915,38,45),(0x535a969e7d1810f38ff,38,46),(0x38693e33a64f9e53d05,38,57),(0x9b56c708de94f37edb,38,62),(0x10e1625141da837b6f9,39,62),(0x256ac3663b9cd1d70f,41,46),(0xa930ca46546bae68ad,41,62),(0x14cda4232161ba63d2a,42,54),(0x426ee144b32546d9ab,43,43),(0xcf1f4d19b71c541949,43,44),(0x539fd4ed4bc649e4adf,43,46),(0x9373208bcc25d6bbab6,43,49),(0x7e312ea9e552e8fee23,43,54),(0x288f699207618d815a9,43,57),(0x12922e13b8dcef5556,43,59),(0x20958ce2936b1a4fe40,43,62),(0x17d6708b7b71a39059cd,44,52),(0x12df783bab3b26218119,45,49),(0x8306954deae156f3487,46,55),(0x20d67cd87d177b6e245c,46,56),(0x4c0bee3cdb8fbeaedddf,47,47),(0x7d875d3bb827359d46a5,49,61),(0x5ec237944b12e6b8b268,52,55),(0x169f01117967aa8c0859,54,54),(0x37f2d2cbb69496b2a2,55,55),(0x3246ff5cb37b22f3ffbd,56,56),(0x1ff5b9faa683985e4d63,56,59),(0x7aeff93d2c2c29c1f43,57,57),(0x3d855f41d20f32108dd1,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2153 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2153

namespace W113Vega13.C04.N2154
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2154
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2154.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,66904,0x1000110121100,[.raw 2 0x1fd775f 14 0x13e013a012d06013d0139012e06]⟩,⟨2,0x3df2c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13e013a012d06012c02]⟩,⟨2,75214,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,18626,0x1110012001111,[.raw 2 0x15f7f55 10 0x133020c020306013702]⟩,⟨2,7849,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,20863,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13702012e020b020306]⟩,⟨2,50159,0x1102110000,[.raw 2 0x3f5f5ff 10 0x137020133020c020306]⟩,⟨2,0x19054,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,56190,0x1101210000,[.raw 2 0x3f5ddff 12 0x1370201330222020c020308]⟩,⟨2,18431,0x1110210000111,[.raw 2 0x15f7fd5 19 0x13b0131012f012e0224020c0200020f013402]⟩,⟨2,68226,0x1110010201111,[.raw 2 0x15f7f55 12 0x1330222020c020308013702]⟩,⟨2,40136,0x1020110101100,[.raw 2 0x1fd775f 10 0x13602013d0139012e06]⟩,⟨2,4291,0x101001012011,[.raw 2 0x377ddf5 6 0x13902013602]⟩,⟨2,11866,0x101201010011,[.raw 2 0x377ddf5 10 0x13b0135012f06013602]⟩,⟨2,0x28d1c,0x121001010011,[.raw 2 0x377ddf5 10 0x13d0139012e06013602]⟩,⟨2,19134,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013602]⟩,⟨2,177,0x201001011011,[.raw 2 0x3f7dd75 8 0x139020131020c04]⟩,⟨2,18513,0x1012010001111,[.raw 2 0x1df7f55 38 0x12e020304323e193d323c01fa3903c23703a93101fa2f0327022632220a1d1e12141105a31b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2154.length) := [(2625,0,0),(6818,0,1),(8243,0,2),(6583,0,3),(7254,0,4),(5744,0,5),(6408,0,6),(6199,0,7),(6771,0,8),(6676,0,9),(6717,0,10),(6775,0,11),(5923,0,12),(0x122cab,0,36),(3368,1,1),(5717,1,2),(6252,1,3),(7532,1,4),(6929,1,5),(6630,1,6),(6653,1,7),(6948,1,8),(7246,1,9),(6015,1,10),(5957,1,11),(6811,1,12),(3624,2,2),(6265,2,3),(7133,2,4),(6094,2,5),(7055,2,6),(6432,2,7),(6543,2,8),(6103,2,9),(7176,2,10),(7710,2,11),(6440,2,12),(3470,3,3),(6699,3,4),(6896,3,5),(6839,3,6),(6893,3,7),(6878,3,8),(6850,3,9),(6929,3,10),(6853,3,11),(6879,3,12),(0x6504f,3,16),(0x137001,3,56),(0x11516a,3,59),(0x18862e,3,60),(2497,4,4),(6942,4,5),(7322,4,6),(6457,4,7),(6466,4,8),(6139,4,9),(6353,4,10),(7163,4,11),(7745,4,12),(3534,5,5),(6401,5,6),(6731,5,7),(7018,5,8),(7496,5,9),(6410,5,10),(5918,5,11),(6468,5,12),(3180,6,6),(6987,6,7),(6505,6,8),(6467,6,9),(7264,6,10),(6851,6,11),(6433,6,12),(3181,7,7),(7010,7,8),(6783,7,9),(6626,7,10),(6934,7,11),(7142,7,12),(0xbe41d,7,46),(3316,8,8),(6932,8,9),(6729,8,10),(6396,8,11),(6553,8,12),(3626,9,9),(6504,9,10),(6086,9,11),(6469,9,12),(3423,10,10),(7464,10,11),(6974,10,12),(0x17d687,10,34),(0x1507bc,10,48),(3813,11,11),(6538,11,12),(3392,12,12),(0xc6495,12,45),(35959,15,57),(12609,16,43),(0x499e9,16,57),(14800,17,43),(0x1c4c25,18,35),(799,18,43),(26428,18,45),(92942,18,57),(0x2cdea,18,58),(0x2ba62,22,58),(4241,23,54),(0xbf6a5,24,35),(27582,24,54),(0x487eb,28,36),(0x38fc6,29,45),(0x7fd16,29,57),(0x322aa,30,54),(3849,31,43),(0x26317,31,54),(25159,32,35),(1029,32,43),(34592,33,57),(0x2cdd86,34,35),(0x7544a,34,36),(69884,34,58),(0xc6df4,34,61),(17319,35,38),(0x208f3f,35,46),(0x18b49,35,47),(0x1c5305,35,59),(44419,36,43),(0x20bfe7,36,45),(0x2114a1,36,46),(0x43a1dc,36,49),(69916,36,56),(70418,36,57),(14837,37,43),(89,39,43),(17124,39,54),(830,42,43),(18283,42,57),(27822,43,48),(4898,43,49),(33312,43,60),(0x920b7,45,45),(0x78d87,45,46),(0xfa1f9,45,47),(0x113407,45,50),(0x154b9a,45,59),(0x1c6a5b,45,62),(0x66b04,46,46),(81410,46,47),(0x54c35,46,51),(0x13c6d0,46,58),(0xb784f,52,52),(0x47513,52,56),(0x69433,55,55),(0x1a40cd,56,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(177,![23,3,-1,0,-40,16,2,-25,13,4,8,13,-6]),(913,![5,-4,1,0,18,4,-27,-4,6,6,27,-4,-40]),(576,![16,-27,36,0,7,-30,13,0,-11,-28,22,40,2]),(1556,![40,7,6,0,-7,-7,-22,21,-29,23,13,-13,24]),(993,![19,-10,8,0,-18,12,-15,-20,15,14,21,6,-40]),(1011,![40,15,-5,0,-19,14,2,19,-16,-15,4,1,7])]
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
theorem conclusion : AffineWireTree.Solves t2154 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2154

namespace W113Vega13.C04.N2155
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2155.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,22309,0x111012000011,[.raw 2 0x3577ff5 10 0x12c02013a0132012d06]⟩,⟨2,36382,0x1010210101100,[.raw 2 0x1df775f 29 0x136021e390a3705350f31142f0a2e192c012b46240a1d0a1808123c19]⟩,⟨2,0x5dd2d,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013602]⟩,⟨2,86121,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,83522,0x1110012001111,[.raw 2 0x15f7f55 10 0x133020c020306013702]⟩,⟨2,25844,0x101201010011,[.raw 2 0x377ddf5 29 0x1e390a3705350f31142f0a2e192c012b46240a1d0a1808123c19013602]⟩,⟨2,17998,0x110012001111,[.raw 2 0x35f7f55 10 0x1330203040137020c04]⟩,⟨2,0x246d8,0x1000102111100,[.raw 2 0x1fdf55f 10 0x13a0132012d06012c02]⟩,⟨2,78019,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x137020c040133020304]⟩,⟨2,6627,0x1110210001111,[.raw 2 0x15f7f55 12 0x12e0224020b020308013702]⟩,⟨2,71657,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,38012,0x1110010201111,[.raw 2 0x15f7f55 12 0x1330222020c020308013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2155.length) := [(9328,0,0),(19674,0,1),(19660,0,2),(18814,0,3),(18690,0,4),(18976,0,5),(18618,0,6),(18697,0,7),(18953,0,8),(18776,0,9),(18691,0,10),(18621,0,11),(18457,0,12),(8713,1,1),(17596,1,2),(19244,1,3),(19732,1,4),(19283,1,5),(19331,1,6),(19199,1,7),(19788,1,8),(19599,1,9),(19375,1,10),(17901,1,11),(17601,1,12),(8813,2,2),(19174,2,3),(19580,2,4),(18703,2,5),(19441,2,6),(19419,2,7),(18558,2,8),(18961,2,9),(19419,2,10),(20295,2,11),(20721,2,12),(9429,3,3),(18768,3,4),(18888,3,5),(18922,3,6),(18899,3,7),(18913,3,8),(18926,3,9),(18909,3,10),(18909,3,11),(18873,3,12),(0xb18b0,3,24),(0x9671c,3,33),(0x3e5b8,3,50),(9210,4,4),(18294,4,5),(19140,4,6),(19155,4,7),(18260,4,8),(18685,4,9),(19060,4,10),(19405,4,11),(20009,4,12),(9177,5,5),(19722,5,6),(19652,5,7),(19048,5,8),(19515,5,9),(19633,5,10),(17719,5,11),(18351,5,12),(8989,6,6),(18218,6,7),(18943,6,8),(18408,6,9),(18064,6,10),(19817,6,11),(19203,6,12),(9140,7,7),(19321,7,8),(18754,7,9),(18314,7,10),(18862,7,11),(18126,7,12),(9483,8,8),(19048,8,9),(18963,8,10),(18596,8,11),(19049,8,12),(9394,9,9),(18483,9,10),(18995,9,11),(18880,9,12),(9112,10,10),(19674,10,11),(19077,10,12),(60152,10,24),(0x4774f,10,31),(50209,10,46),(0x3fd022,10,49),(0x1766e2,10,54),(9482,11,11),(18814,11,12),(8884,12,12),(0xd7f7b,12,45),(0x98716,12,57),(0x8c030,12,59),(0x22956,13,31),(0x854bf,13,45),(0x6a4d0,13,46),(0x65b38,13,49),(0x1bcf6,13,57),(0x152880,14,36),(0xc9e34,14,57),(0x3bbb7,15,45),(6053,15,57),(0x92c41,17,57),(0x1f1ab9,18,34),(0x19930f,18,36),(98337,18,43),(0x4ecc5,18,56),(0x9d57f,18,59),(0x6ca25,23,57),(0x166d7e,24,54),(5119,24,56),(0x2c3aa,24,58),(0x9c38c,24,59),(0x5896c,25,46),(2437,29,43),(97040,29,44),(0x63b7b,29,54),(0x94798,29,57),(0x6c611,29,59),(0x490f6,31,34),(0x5a229,31,36),(0x2daa9,31,56),(0x1fb84,33,46),(0x21797,33,57),(0x532c2,34,45),(0x10034f,34,59),(2300,36,43),(0xa90b5,36,46),(0x108c28,36,55),(38523,38,57),(54705,38,59),(242,39,43),(18555,39,59),(6248,43,43),(33759,43,44),(13440,43,46),(0x24d59,43,49),(37175,43,52),(0x199dd,43,54),(0xf602f,44,55),(55407,44,59),(0xd775a,45,54),(92554,45,57),(0x17859c,46,46),(84575,46,50),(0xf8fe3,46,52),(0xa4b0f,46,54),(0x10552b,46,58),(0x8da86,46,59),(0x2491aa,47,58),(0x13aeec,47,59),(0x15188b,49,56),(0xa8f54,50,59),(96846,52,52),(0x5f822,52,54),(0xcccaf,55,55),(0xba57a,55,56),(0xc840f,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(800,![8,32,-35,0,-22,25,-10,11,20,13,-7,-40,-33]),(114,![3,30,-20,0,-14,21,-22,1,-8,-12,-18,31,40]),(13,![9,12,-22,0,-29,-36,38,40,-17,14,34,-12,34])]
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
theorem conclusion : AffineWireTree.Solves t2155 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2155

namespace W113Vega13.C04.N2157
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2157.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1c869895742721bb57a,0x1002100111100,[.raw 2 0x1fdf55f 11 0x193a012b01261907012c02]⟩,⟨2,0x298e7ad6cbdab494c,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c02193a012b01261907]⟩,⟨2,0x53e7cf01cc76db4382,0x1110012001111,[.raw 2 0x15f7f55 10 0x133020c020306013702]⟩,⟨2,0x5627388c9346ae882,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602012f02]⟩,⟨2,0x279924ec54d50bc9f2,0x1010210101100,[.raw 2 0x1df775f 29 0x13602053a0a390538053705310a2f142c012b1e24061d061806122319]⟩,⟨2,0x3e12bb7d4a4c0a2a9c,0x1110210001111,[.raw 2 0x15f7f55 12 0x12e0224020b020308013702]⟩,⟨2,0x68b120a1d75ff74b86,0x1102110000,[.raw 2 0x3f5f5ff 10 0x137020133020c020306]⟩,⟨2,0x4229030f41ff2c844,0x1101210000,[.raw 2 0x3f5ddff 12 0x1370201330222020c020308]⟩,⟨2,0x12f9e0d02b8868e339e,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,0x117718673228e86287c,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013602]⟩,⟨2,0xe892eb4935a94ecf2,0x101201010011,[.raw 2 0x377ddf5 29 0x53a0a390538053705310a2f142c012b1e24061d061806122319013602]⟩,⟨2,0x9aeecbcfcecdf499d2,0x100100110120,[.raw 2 0x37df5df 29 0xf3a3c39373741310f30322f062b01295024502202101c0f7d19013b02]⟩,⟨2,0x779a1f897548a73a0a,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,0x2f91c3597a2023e8a8,0x1110010201111,[.raw 2 0x15f7f55 12 0x1330222020c020308013702]⟩,⟨2,0x11ec39d0f8b9f478a0,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x137020c040133020304]⟩,⟨2,0x12cd782a38fdf29bfe,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x3296fb223f1134e626,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020134020b04]⟩,⟨2,0x236475b3db957c9cb0,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x6b2cc939f34c97376a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2157.length) := [(0x45c5f2c1bbc7595d308,3,32),(0x938197b9e30d695157a,10,49),(0x1fbaac0a2005510c61e,13,44),(0x4f24b60e4ff424c92c,13,49),(0x2b1f8c81ec5ac2047b0,13,51),(0x13edff7efc56b880bc,14,43),(0x39e7f9e7ad39ea233aa,15,45),(0xb16d5d4d499351b44e,15,48),(0x5f45b16b1fb3a1b618,16,35),(0x29740817f51d8fe231a,16,45),(0x587faaaedfd1b077ae,16,48),(0x110cd5cb0479faef04c,17,45),(0x4e215071528fadfbf2,18,43),(0x1378230447f7a68d034,18,57),(0x59a11119ea4d80c304,19,58),(0x1acf7165d3e46429d14,20,35),(0x17b5d7f263db244231a,21,58),(0x32583ef0f7e7d67dd00,22,36),(0xd18a81213b75e6823c,23,35),(0x7ceb872484d236522a,23,58),(0xf0497371f0e8bc764c,24,35),(0xfdacc1fda0c71d1a,24,43),(0xb0f64c8349eb6f0f70,24,45),(0x4c54cf0bba78bb6ec02,24,54),(0xa3f9c6202a3716a0f4,25,44),(0x6a417ecb3cbc7543c6,25,58),(0x16163c2871c6d74e9d0,27,36),(0x15b5132309ea075ef0,27,43),(0xfdacc1fda0c71d1a,29,43),(0xbdf2d2e6699fc77dec,29,48),(0x3a7324b06a930ceb4f6,29,49),(0x1f995e2350101b93840,31,35),(0x5b74bf0f264136563b0,31,36),(0x1087f791d73ef693b4c,32,49),(0x26d7b63136caf5cd622,32,57),(0xda307f8ca1da532774,33,58),(0x1942308cafe5a087606,34,44),(0xf22cc88a6d51845c8e,34,49),(0x12e375b1ec675d9528,35,41),(0x7193fd7f3211e49ab0,35,42),(0xc1c7bad3996f149925c,35,44),(0xf6ce0901e048f00041c,35,49),(0xa97b3f35aede8d66698,36,40),(0xb382746376125538e,36,43),(0x16f9e7bdf6b7fe96e1b0,36,49),(0x9b5fd531daa51345cf0,36,57),(0x991a729be82cbdd0e,38,45),(0x3b86ac197a586ba68,39,43),(0xf99a1025dedcdf5a4,39,56),(0x369f14c506d7eb9cd,39,57),(0x40a1363dd00a40f1f2,41,58),(0x15f9b07bab3406a06,42,43),(0x18dbba502a14685618,42,57),(0x5c8e9b47f412318c4,43,43),(0x8482374528bee73384,43,49),(0xa9f046b3be244bb1cc,43,54),(0xa014580f6bdfb7716,43,58),(0x1fe34a8639fd8377eb4,45,47),(0x257f57ff57581e1e23e,45,58),(0x10f7815860ce1ecf47a,45,59),(0xa5a6fbcc2e72e8a0de,46,46),(0x61bb3ae6ad52bdaae91,46,59),(0x7278e3668a7d2c3acdc,47,47),(0x131aaf9ddcdea7ddb7a,47,57),(0x2d531c2961879b203ce,48,55),(0x6d22c357f174c47ed85,49,56),(0x14345c1fc0bc3638dfc,50,57),(0x225a18ed2be5153e5a0,53,58),(0x1dc512824cc42042bfa,54,56),(0x1c4a05b2fa0b2304f05,54,57),(0x7e43e3a33658483cabc,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2157 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2157

namespace W113Vega13.C04.N2158
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2158
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2158.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xf645cb249880730d5894c,0x200100111100,[.raw 2 0x3fdf55f 10 0x13b020304012c020c04]⟩,⟨2,0x6624354e96ee3297e274,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13b020c020306012c02]⟩,⟨2,0x34d553a34ce69b40ca264,0x100100110200,[.raw 2 0x37df5ff 10 0x13b02012e0206020306]⟩,⟨2,0x6d22f0340d2d733099952,0x1002100111100,[.raw 2 0x1fdf55f 11 0x193a012b01261907012c02]⟩,⟨2,0x41c4f3e52b70e4b42a6f6,0x100100211100,[.raw 2 0x37dfd5f 16 0x13b0203040132012e012c022402230a]⟩,⟨2,0x2dbffceb53551a82a29c0,0x1010210101100,[.raw 2 0x1df775f 31 0x136020a3b053a0a3905370f2f1e2c012b2824021f0a1d081802170612321b]⟩,⟨2,0x11edfb8b732aab329f3ec,0x1012110100100,[.raw 2 0x1dd77df 33 0x7d3b01c83a02c53702c53601c831058a2e032a032908270b26322506d217013902]⟩,⟨2,0x40facc643e0c69a60732,0x1210110100100,[.raw 2 0x1dd77df 8 0x131020c04013902]⟩,⟨2,0x21db3d3bcdbb030e80ace,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13702012e0224020b020308]⟩,⟨2,0x1cdd4532ff7d1ef61078a,0x1110210001111,[.raw 2 0x15f7f55 12 0x12e0224020b020308013702]⟩,⟨2,0x44a404d3d467f4eea2ce8,0x101001010211,[.raw 2 0x377ddf5 35 0x1af3b02de39193801af3532334b2e4b2d0b2b06260a200a1a5a0e1e0d03c21b013602]⟩,⟨2,0xaff0eb8cbbb342bec100a,0x101201010011,[.raw 2 0x377ddf5 31 0xa3b053a0a3905370f2f1e2c012b2824021f0a1d081802170612321b013602]⟩,⟨2,0x4fd03664ff8b514c8c526,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x137020c040133020304]⟩,⟨2,0x7bdeabfa467d64ba9627e,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x4e38a151eac217df7fecc,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1330222020c06013402]⟩,⟨2,0x4bfe9e1d1edeb6318a094,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x34a96738068ba30e27dc4,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020134020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2158.length) := [(0x16562041858e15ed7c954,3,41),(0x1a202e28d1d98a3e89aea4,10,49),(0x991530073b8f3f7f512ba,13,57),(0x778c3ab21d03d831c3e220,15,36),(0x1768b8d909dd17ef24270,15,54),(0x34c1307875174cd556cadc,16,35),(0x7ae0fc2dcc1c924fcf58,16,43),(0x92434ac28345b3e431580,16,45),(0x83b15e78181061656adec,16,56),(0x2ab3985f94910801df8d6,18,43),(0x160e674260134dc8adb0a4,18,57),(0x14119beb75988c4c923644,20,35),(0x94488807392c4dde0953a,20,54),(0xe39288ff76e152adda9e2,22,44),(0xac1f5ca369ba905e7d800,22,57),(0x2fb6cda0bf7fc8fb4fc6dc,23,36),(0x279eb3eee95863eb2886c,23,55),(0x41a3cc0b6dbd22e727c5bc,24,35),(0x190054bda3404c2501d44,24,36),(0x18dd0ef7a7c309e0d6c076,24,54),(0x1a58054f9028ff8b1570d8,25,46),(0xd8f352e34fbf7d284d942,25,55),(0x318c3973267e3763532c4,25,58),(0x20797efdc89bc8fce80cc,26,36),(0x173cc94a0c645b9efe52be,26,57),(0x16fa902115a843c6a9d3c,26,58),(0x48bca113eb10bd738f408,28,57),(0x552a5fb152fa7965dcd40,28,58),(0x68595086791717a96beb0,29,34),(0x8e07af1ce097377785aec,29,35),(0x15133772d9ba6608ddf3e,29,43),(0x9b5081abbf9f3d366d54c,29,44),(0x342ca8433c8b8bd4b5f58,29,48),(0x8c1b9506e666c80ecd6d8,29,49),(0xe7d361ef5b026261897aa,29,56),(0x3e4019f76cbe670774f80,30,36),(0x9d52ec106d96e19515000,30,55),(0x2a664555d9a03cdce37970,31,36),(0xf9c1dbc76338ff624d2c6,32,49),(0xe63cc9e794d20a6b8d8cc,32,58),(0x8bbc869c28925745b6018,33,44),(0xef1200a6e0fc59598ccec,33,57),(0x7eaa762d643047f85b7bfa,34,56),(0x68a1c293bc3d82a7e55c20,34,58),(0x349ff9c67f3ac79a0e276,35,41),(0x2fa64e849a89da0be6ec9c,35,59),(0x6765cc7fd2d860eb3ee2,36,41),(0x539a637d3a493b5f87c98,36,43),(0x12ad9b9ecc09a1151eaa,39,43),(0xa3bd6c4dc63cf4d7fc59,39,45),(0xf672ebee84996798d5b3,39,57),(0x73ff2dc30eb473ff227a,41,52),(0x38e03e633b7e85b88bb98,41,57),(0x48c3ffdd4f79c0e689b93,41,58),(0x6a4c2a19c6f328f4bd7,42,55),(0x64e7a9e6d65f3b083460,43,43),(0xd05aeb27b901810dc13d6,43,44),(0x26b13a6543aa6de5f99e9,43,48),(0x4d2b85aae0f53fa84fef9,43,49),(0x4905c6be96c564e14ca83,43,54),(0x5222bb516a6d286ccda17,43,58),(0x2187b76721dc98a71c8e36,44,46),(0x15c211c22ef1148b85b6d,44,51),(0xb34f31a1bc452766d32092,44,56),(0x580a47603e531b001d248,45,47),(0x9fbfa3bfcc27250ad6e67,46,46),(0x1638d20f6e2624114a6d53,47,47),(0x16e8e67acd84015bc4c5b6,48,48),(0x31db8abbc6999734fe2291,48,58),(0x8197f075fe2ccd35a3c1b,49,56),(0x2565c5cee70203d49d0f8b,52,52),(0x1b4027382931034289ff71,53,55),(0x7c15e7b203913112b94ca,55,55),(0x6fe08b0d41112c07f5db1,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2158 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2158

namespace W113Vega13.C04.N2160
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2160.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x432eccc,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,0xc8a6e5b,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013602]⟩,⟨2,0x7792fee,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x1a53385,0x2010110100100,[.raw 2 0x3dd77df 8 0x13902012f020304]⟩,⟨2,0xb9befaf,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602012f02]⟩,⟨2,0x32cdcc6,0x1112010001111,[.raw 2 0x15f7f55 10 0x12e020b020306013702]⟩,⟨2,0x79f6b3e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x25bf1f9,0x110012001111,[.raw 2 0x35f7f55 15 0x133020304013901370132012f0209]⟩,⟨2,0x1d04827,0x111011000012,[.raw 2 0x3575ff7 6 0x12c02012d02]⟩,⟨2,0x50ee062,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x21bb932,0x110001001211,[.raw 2 0x35fdf75 28 0x13a02193932353231192f192d032b0229012646180a0e140d01af17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2160.length) := [(0xfa55c,0,0),(0x1f467b,0,1),(0x1f4766,0,2),(0x1f4845,0,3),(0x1f4b90,0,4),(0x1f42a4,0,5),(0x1f4a42,0,6),(0x1f4a50,0,7),(0x1f48fe,0,8),(0x1f48ef,0,9),(0x1f48b7,0,10),(0x1f4688,0,11),(0x1f4933,0,12),(0x47b23807,0,13),(0xfa51c,1,1),(0x1f46ae,1,2),(0x1f4841,1,3),(0x1f46e3,1,4),(0x1f46a6,1,5),(0x1f4999,1,6),(0x1f4543,1,7),(0x1f4cc1,1,8),(0x1f4c5f,1,9),(0x1f48ce,1,10),(0x1f448f,1,11),(0x1f43c0,1,12),(0xfa63a,2,2),(0x1f489e,2,3),(0x1f4908,2,4),(0x1f46b3,2,5),(0x1f4864,2,6),(0x1f4dcc,2,7),(0x1f42f0,2,8),(0x1f4249,2,9),(0x1f478c,2,10),(0x1f4e71,2,11),(0x1f4deb,2,12),(0xfa409,3,3),(0x1f4850,3,4),(0x1f4811,3,5),(0x1f47a4,3,6),(0x1f47ed,3,7),(0x1f47f1,3,8),(0x1f47d9,3,9),(0x1f47f8,3,10),(0x1f47cb,3,11),(0x1f480e,3,12),(0x1e09e0cc,3,13),(0x8273614,3,21),(0x38bfc589,3,32),(0x104862f27,3,46),(0x324be4ea,3,50),(0x75ada9b2,3,52),(0x20be665a0,3,54),(0x765bdf81,3,55),(0x5ee7f9f7,3,56),(0x1c23b29fb,3,58),(0xfa42b,4,4),(0x1f4583,4,5),(0x1f465f,4,6),(0x1f541a,4,7),(0x1f4308,4,8),(0x1f4347,4,9),(0x1f48ed,4,10),(0x1f49c4,4,11),(0x1f513f,4,12),(0xfa449,5,5),(0x1f47f2,5,6),(0x1f3fe1,5,7),(0x1f50c3,5,8),(0x1f50a8,5,9),(0x1f4cbc,5,10),(0x1f41f5,5,11),(0x1f3df6,5,12),(0xfa403,6,6),(0x1f4ce1,6,7),(0x1f464f,6,8),(0x1f46ab,6,9),(0x1f46f5,6,10),(0x1f44a6,6,11),(0x1f4a28,6,12),(0xfa7bd,7,7),(0x1f3e02,7,8),(0x1f3da7,7,9),(0x1f4015,7,10),(0x1f5220,7,11),(0x1f5159,7,12),(0x3233657,7,43),(0xfa572,8,8),(0x1f4b41,8,9),(0x1f464c,8,10),(0x1f45f5,8,11),(0x1f4545,8,12),(0xfa5e4,9,9),(0x1f4672,9,10),(0x1f45ef,9,11),(0x1f44ba,9,12),(0xfa2f2,10,10),(0x1f4d8b,10,11),(0x1f4888,10,12),(0x2db24598,10,44),(0x103c0133f,10,49),(0xfa450,11,11),(0x1f4923,11,12),(0xd0aacb20,11,58),(0xfa2c5,12,12),(0x11b5b533,13,24),(0x17984445,13,44),(0x541c9bd,13,48),(0x2286a3c,14,43),(0x86cbf8,15,43),(0x20edd9ff,16,45),(0x5f0aab,22,43),(0xc5a73463,24,34),(0x6a12dd2,24,35),(0x24115130,24,36),(0x29a1838a,24,58),(0x1a23e11,25,45),(0x4169a1a,25,56),(0x534d419,28,36),(0x15a5637d,29,36),(0x58367e7,29,58),(0x317561d2,31,34),(0xd42781,31,43),(0x16ea76f05,34,36),(0x21ea6372,34,48),(0xee35c4f3,34,58),(0xa55cb03f,35,44),(0x33b591a,35,45),(0xa543d209,35,46),(0x19c35e51,35,49),(0x5b33e5e,35,56),(0x3dce9279,36,44),(0xa7628f44,36,46),(0x5d5d1e8c,36,49),(0x1755a728,36,53),(0x9ee2f7c5,36,55),(0x175aaa84,36,56),(0xddef7e56,36,58),(0x1e87e6,38,43),(0x1b5c13,39,43),(0x470a70,39,45),(48471,43,44),(0x157abfa,43,46),(0x90c78c,43,49),(0x14da60e,43,51),(0x4fef247,43,54),(0x27e14bb,43,58),(0x15e89c78,44,56),(0x29d8cf51,44,58),(0x135e4c4d,45,50),(0x1ad27035,45,55),(0x14764121,45,57),(0x20b9a1d,46,52),(0x12a39ea8,46,54),(0x9084c1,47,57),(0x7d2c5ba7,47,58),(0x5e7c530,49,55),(0x639de13a,54,56),(0x6a9f9be6,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6b8a1f,![1,0,0,0,1,2,1,4,-4,-4,-2,1,1]),(0xc95a5,![5,8,-16,0,-25,14,8,-40,26,26,6,-33,-18]),(0x3102d,![40,37,-26,0,9,-20,7,11,1,1,-25,-20,34]),(0xb5b36cb,![0,1,-1,0,2,1,2,-4,-1,-1,-3,3,-1]),(0xe2779,![2,-7,11,0,-20,-11,-18,40,9,9,29,-33,5]),(0x100d20,![22,21,-16,0,-18,40,-10,15,-29,-26,-25,13,35]),(0x11beb0,![15,-16,30,0,11,-40,-6,40,-17,-20,24,11,33]),(0x60cad,![3,-3,4,0,38,-13,9,-19,0,7,-40,-9,28]),(0x3da8d,![9,-5,9,0,15,-11,21,40,-27,-27,-28,1,20]),(0xf0897,![4,10,-6,0,-11,-2,2,-18,1,1,-5,4,40]),(0x1d8991,![3,1,8,0,-25,-21,-16,38,6,6,40,-17,16])]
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
theorem conclusion : AffineWireTree.Solves t2160 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2160

namespace W113Vega13.C04.N2163
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2163.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x403e4,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13c013a012d020308012c02]⟩,⟨2,17524,0x1000102110100,[.raw 2 0x1fdf5df 19 0x23c013901370132012f022d020d012c020304]⟩,⟨2,6947,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,13170,0x110012001111,[.raw 2 0x35f7f55 15 0x133020304013901370132012f0209]⟩,⟨2,0x21ae1,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,98912,0x1102110000,[.raw 2 0x3f5f5ff 10 0x137020133020c020306]⟩,⟨2,9291,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,17421,0x1101210000,[.raw 2 0x3f5ddff 12 0x1370201330222020c020308]⟩,⟨2,4333,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,60898,0x210110100100,[.raw 2 0x3dd77df 8 0x13102012f020304]⟩,⟨2,22389,0x1110010200110,[.raw 2 0x15f7fd7 10 0x13c0222020c06012802]⟩,⟨2,41577,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,1827,0x1011010200110,[.raw 2 0x1d77fd7 19 0x193c193b193a192e012b01273222320f013002]⟩,⟨2,39553,0x1010010200111,[.raw 2 0x1df7fd5 12 0x12e02240223060134020b04]⟩,⟨2,15391,0x2010110100100,[.raw 2 0x3dd77df 8 0x13902012f020304]⟩,⟨2,4380,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602012f02]⟩,⟨2,0x36e4b,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013602]⟩,⟨2,20450,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020134020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2163.length) := [(746,0,0),(1894,0,1),(1909,0,2),(1744,0,3),(1767,0,4),(1994,0,5),(1756,0,6),(1907,0,7),(1349,0,8),(1604,0,9),(1478,0,10),(1757,0,11),(2144,0,12),(0x91f57,0,60),(1073,1,1),(1847,1,2),(1563,1,3),(1341,1,4),(1730,1,5),(1714,1,6),(1959,1,7),(1531,1,8),(1880,1,9),(1610,1,10),(1415,1,11),(1666,1,12),(846,2,2),(1676,2,3),(2030,2,4),(1235,2,5),(1861,2,6),(1754,2,7),(1569,2,8),(1634,2,9),(1867,2,10),(1976,2,11),(1683,2,12),(914,3,3),(1799,3,4),(1841,3,5),(1784,3,6),(1780,3,7),(1823,3,8),(1773,3,9),(1805,3,10),(1848,3,11),(1835,3,12),(33195,3,16),(0x2e0ec,3,21),(0xe0d0c,3,22),(0x36f417,3,45),(72924,3,51),(0x29705e,3,54),(0x3a278,3,59),(1036,4,4),(2119,4,5),(949,4,6),(1474,4,7),(1875,4,8),(1606,4,9),(2821,4,10),(2266,4,11),(925,4,12),(472,5,5),(2258,5,6),(1363,5,7),(2484,5,8),(2149,5,9),(1676,5,10),(1505,5,11),(1784,5,12),(1196,6,6),(2475,6,7),(1311,6,8),(1314,6,9),(750,6,10),(1955,6,11),(2666,6,12),(944,7,7),(1889,7,8),(1568,7,9),(945,7,10),(1762,7,11),(2303,7,12),(731,8,8),(2043,8,9),(2023,8,10),(1518,8,11),(1802,8,12),(1185,9,9),(2036,9,10),(1063,9,11),(1337,9,12),(1537,10,10),(1803,10,11),(796,10,12),(0x73a91,10,45),(1334,11,11),(2103,11,12),(1223,12,12),(0x12b0a2,12,45),(0x1b0f39,12,46),(0x166fa6,12,56),(0x2972c,14,35),(2826,15,43),(31064,16,43),(677,17,43),(0x81312,18,35),(35597,18,43),(0xec849,24,36),(64003,24,57),(0x34898,24,59),(0xb6524,29,48),(7480,30,43),(0x3b0c8,31,35),(11838,31,43),(14207,32,43),(0x198131,34,45),(0x7acdd,34,49),(0x2f7eac,34,54),(0xb98b8,34,56),(0xf2550,34,57),(0x567f4,34,59),(0x4611e,34,60),(33687,35,43),(0x274683,35,44),(0xd4b74,35,45),(0xc4c91,35,46),(0xe1088,35,47),(0x1207ca,35,49),(0x98f5a,35,54),(0x2639e8,35,58),(0xd06f5,36,45),(0x330e1c,36,46),(0x1f33a6,36,48),(0xb9b1a,36,49),(0xa9042,36,56),(968,42,43),(14589,43,45),(4131,43,49),(28264,43,54),(58431,43,57),(0x51670,44,44),(0xd6f8f,44,48),(0xc8291,45,47),(0x5d965,45,50),(0x19e53a,45,58),(0x2132e,45,60),(0x20715f,46,46),(0x86771,46,54),(0x19c5ab,46,60),(0x1af11,47,47),(0x77dea,47,60),(0x5918c,48,59),(28032,49,59),(0x11f32a,52,57),(0x2c0b5b,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(393,![1,5,-4,0,-20,0,30,20,-10,-8,-40,-2,34]),(2660,![6,-9,14,0,16,-19,8,-2,-6,-32,4,40,4]),(37903,![4,1,0,0,-2,0,2,0,-2,-2,-1,3,3]),(687,![40,7,5,0,-22,0,17,-3,-22,-18,-6,31,27]),(2293,![2,-1,1,0,-2,1,-2,-1,2,-1,3,2,-4]),(420,![23,-11,13,0,-21,9,-18,-6,21,-6,29,17,-40]),(198,![12,4,-3,0,15,-40,17,-17,24,-2,-2,4,-5])]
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
theorem conclusion : AffineWireTree.Solves t2163 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2163

namespace W113Vega13.C04.N2164
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2164
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2164.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x13ad09be,0x1002100111100,[.raw 2 0x1fdf55f 11 0x193c012b01261907012c02]⟩,⟨2,0x340006e,0x2010110100100,[.raw 2 0x3dd77df 8 0x13902012f020304]⟩,⟨2,0x1d9901b,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,0x81cff0b,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013602]⟩,⟨2,0x16ab08f,0x2101001011011,[.raw 2 0x377dd75 8 0x12f020304013902]⟩,⟨2,0x5ce4b88,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,0x1c2a95d,0x1112010001111,[.raw 2 0x15f7f55 10 0x12e020b020306013702]⟩,⟨2,0x6aee31b,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x6249abf,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,0x49e1905,0x1102110000,[.raw 2 0x3f5f5ff 10 0x137020133020c020306]⟩,⟨2,0x49f45b,0x1011010200110,[.raw 2 0x1d77fd7 17 0x193a192e012b01273223320a320d013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2164.length) := [(66836,0,0),(0x20a86,0,1),(0x20f52,0,2),(0x20b66,0,3),(0x209e5,0,4),(0x20c65,0,5),(0x20798,0,6),(0x20d07,0,7),(0x20bf4,0,8),(0x20b9a,0,9),(0x20f7c,0,10),(0x20a75,0,11),(0x20c6c,0,12),(66697,1,1),(0x2092c,1,2),(0x20c0c,1,3),(0x209f7,1,4),(0x20d99,1,5),(0x20cae,1,6),(0x20ef7,1,7),(0x20bc0,1,8),(0x20eb0,1,9),(0x20dc2,1,10),(0x208d7,1,11),(0x20e6e,1,12),(66685,2,2),(0x20c3f,2,3),(0x20def,2,4),(0x20bd9,2,5),(0x20c26,2,6),(0x20a2f,2,7),(0x20dbb,2,8),(0x20aad,2,9),(0x20bda,2,10),(0x210eb,2,11),(0x20a64,2,12),(67040,3,3),(0x20bcc,3,4),(0x20bae,3,5),(0x20b77,3,6),(0x20b85,3,7),(0x20bb7,3,8),(0x20b6c,3,9),(0x20b81,3,10),(0x20b88,3,11),(0x20ba4,3,12),(0x3462cf60,3,15),(0xd7d892e,3,16),(0x5fafdd9,3,32),(0x1bcda7f1d,3,45),(0xba1e991d,3,54),(0xab807ba0,3,57),(0x4569222a,3,59),(66800,4,4),(0x20cd8,4,5),(0x20873,4,6),(0x20da4,4,7),(0x20bed,4,8),(0x20c79,4,9),(0x20f65,4,10),(0x209aa,4,11),(0x20ccf,4,12),(66910,5,5),(0x20c89,5,6),(0x20a2a,5,7),(0x20b11,5,8),(0x20b2d,5,9),(0x20aa3,5,10),(0x20c44,5,11),(0x20ab0,5,12),(67289,6,6),(0x20f99,6,7),(0x20a88,6,8),(0x20d8e,6,9),(0x20930,6,10),(0x20613,6,11),(0x20f82,6,12),(0x1162248e,6,60),(66744,7,7),(0x20b48,7,8),(0x20a54,7,9),(0x20629,7,10),(0x20d76,7,11),(0x20a53,7,12),(66961,8,8),(0x20b11,8,9),(0x20ce6,8,10),(0x20c2b,8,11),(0x20ca0,8,12),(67093,9,9),(0x209e2,9,10),(0x20ac9,9,11),(0x20973,9,12),(67268,10,10),(0x210d1,10,11),(0x20462,10,12),(0x2ff0800a,10,48),(67005,11,11),(0x20dff,11,12),(66823,12,12),(0x2e1bb145,12,35),(0x122eecceb,12,45),(0x1de7feb7,13,44),(0xc433033,13,46),(0x24c20a1c,14,35),(0x4c431d5,14,36),(0x8e61a28,15,44),(0x6ae5b47,15,48),(0x85ac969,15,54),(0xce1d1,16,43),(0x1c3b25c,16,45),(0x14151ad,17,43),(0x143591f,18,43),(0x3a3790,22,43),(0x234260e,23,35),(0x9536f26,23,60),(0x1b847283,24,36),(0x103b0755,24,54),(0xd81603d,24,59),(0xc593bf,28,43),(0x5c5d1c6,31,35),(0x2081510d,32,48),(0x1474143,32,54),(0x102b09e,34,43),(0x5b114de0,34,45),(0x397667c9,34,48),(0x1d5cb4ef,35,37),(0x122eee9,35,39),(0x57c0a6,35,42),(0x11c250e8b,35,44),(0x85a0cb3,35,46),(0x47354fd2,35,54),(0x3273a9c1,35,57),(0x62f500eb,35,58),(0x2d0faa72,35,60),(0x677ef58f,36,40),(0xbad3dd09,36,44),(0x82067ba5,36,46),(0x9cd60a50,36,49),(0x26f2328b,36,51),(0x50cb2fbf,36,52),(0x29a671,42,43),(0x1aef29,43,43),(0x1a7bce0,43,45),(0x831c3a,43,46),(0x2b81b74,43,49),(0x1200e779,43,54),(0xc4d45b8,44,56),(0x1ef4464d,44,59),(0x64e16e3b,44,60),(0x4fe84004,45,47),(0x3f5be37f,45,58),(0x250189c2,46,47),(0x572e393,48,58),(0x21a375af,48,60),(0x42abd5a7,49,57),(0x2c87b797,49,59),(0x12c535e9,51,60),(0x139efbc8,52,55),(0x864e60d,52,56),(0x7552d2fb,52,60),(0x7b09681b,54,56),(0x50372561,54,60),(0x609c4f52,56,57),(0x364930b,56,59),(0x92448e41,57,60),(0xc5ff35a,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x44818,![6,-1,-1,0,6,7,-30,-14,9,8,39,3,-40]),(0x1a93c3,![7,0,8,0,6,-14,20,0,-20,-7,-9,5,40]),(0x14e986,![18,-22,29,0,7,-6,-32,-10,10,-26,21,40,4]),(0x21088e,![30,25,-27,0,32,-14,30,-37,5,-16,-40,40,-38])]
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
theorem conclusion : AffineWireTree.Solves t2164 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2164

namespace W113Vega13.C04.N2166
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2166
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2166.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1b20f,0x210110100100,[.raw 2 0x3dd77df 8 0x13102012f020304]⟩,⟨2,8652,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,0x2d14c,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602012f02]⟩,⟨2,9238,0x1010120100100,[.raw 2 0x1ddf7df 30 0x139023c3c413b283823341430462f012650230a1902170a0d01c8035f19]⟩,⟨2,79939,0x1010120101100,[.raw 2 0x1ddf75f 29 0x136023c3c413b283823341430462f012650230a1902170a0d0a035f19]⟩,⟨2,0x19190,0x1010210101100,[.raw 2 0x1df775f 32 0x13602693b32343230642f022b021f561d141b161a021914171612021102bb1b]⟩,⟨2,74970,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1330222020c06013402]⟩,⟨2,0x1871a,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,32714,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13b0132012e0223080130020a04]⟩,⟨2,81428,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,7631,0x1011010200110,[.raw 2 0x1d77fd7 17 0x193a192e012b01273223320a320d013002]⟩,⟨2,1612,0x101201010011,[.raw 2 0x377ddf5 32 0x693b32343230642f022b021f561d141b161a021914171612021102bb1b013602]⟩,⟨2,27715,0x101201011011,[.raw 2 0x377dd75 21 0x53b0534052f021f041d021a021214030f11013902]⟩,⟨2,2838,0x1201001011011,[.raw 2 0x1f7dd75 8 0x12f020304013102]⟩,⟨2,57703,0x100101110200,[.raw 2 0x37dd5ff 33 0x323b143941372d330f311e303c2f2d2d012b02263223142002117d1b013c020c04]⟩,⟨2,0x1c882,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2166.length) := [(23083,0,0),(46274,0,1),(46337,0,2),(46222,0,3),(46277,0,4),(46203,0,5),(46202,0,6),(46303,0,7),(46196,0,8),(46185,0,9),(46180,0,10),(46154,0,11),(46237,0,12),(0x195fc5,0,59),(22751,1,1),(45707,1,2),(46482,1,3),(46509,1,4),(46420,1,5),(46530,1,6),(46453,1,7),(46469,1,8),(46315,1,9),(46310,1,10),(46408,1,11),(46363,1,12),(22879,2,2),(0x11ee90,2,3),(46259,2,4),(46419,2,5),(46418,2,6),(46184,2,7),(46474,2,8),(46350,2,9),(46537,2,10),(46590,2,11),(46252,2,12),(23079,3,3),(46171,3,4),(46166,3,5),(46134,3,6),(46191,3,7),(46155,3,8),(46207,3,9),(46173,3,10),(46146,3,11),(46197,3,12),(0x679e8,3,17),(0x639a1,3,32),(0x23bf0,3,33),(43509,3,43),(0x98127,3,45),(22982,4,4),(46309,4,5),(46105,4,6),(45970,4,7),(46308,4,8),(46244,4,9),(46316,4,10),(46263,4,11),(46146,4,12),(23048,5,5),(46198,5,6),(46309,5,7),(46073,5,8),(46203,5,9),(46136,5,10),(46103,5,11),(46247,5,12),(23063,6,6),(46131,6,7),(46191,6,8),(46193,6,9),(46169,6,10),(46140,6,11),(46175,6,12),(23072,7,7),(46322,7,8),(46304,7,9),(46099,7,10),(46111,7,11),(46244,7,12),(0x2bfc3f,7,35),(0x1b92c6,7,57),(23023,8,8),(46190,8,9),(46093,8,10),(46102,8,11),(46228,8,12),(23098,9,9),(46123,9,10),(46111,9,11),(46264,9,12),(23218,10,10),(46403,10,11),(46149,10,12),(0x528fd,10,32),(0x11ca4e,10,45),(0x434968,10,51),(0xf8bca,10,55),(0x5696d1,10,59),(0x2b0ed2,10,60),(23157,11,11),(46107,11,12),(0xd49db,11,59),(23126,12,12),(0x2492d,12,43),(0x2b25b8,12,45),(0x1f9330,12,59),(82321,13,32),(0x1a022,13,45),(0x7745e,13,51),(0x820fa,13,60),(0x5c84b,14,35),(6893,15,43),(0x511d5,16,60),(25626,17,43),(0x1ab64,20,57),(0x2fcc2,22,60),(0x287a2,23,35),(20389,23,43),(0xd5853,24,35),(1110,24,43),(0x62fb8,24,54),(0x67f49,25,35),(4531,25,57),(0x38d1d,26,35),(0x2d0af,28,59),(0x574c0,29,60),(0x3c135,30,35),(34611,30,57),(0x3d61f,31,54),(0x146aa0,32,36),(5704,32,43),(0x2ae300,34,45),(0x36fb4,34,51),(19167,35,43),(0x255685,35,51),(0x1922c9,35,59),(0x193ee5,36,45),(0x908cd,36,51),(0x1d3dd7,36,55),(0x242e96,36,60),(646,43,43),(20172,43,45),(18064,43,51),(12525,43,54),(0x1f543,43,59),(0x19e264,44,45),(0x906d2,44,59),(0x518ca,44,60),(27644,46,60),(0x26f73,48,59),(0x9b7f7,49,59),(0x94b26,51,59),(0x8e76e,52,57),(0xe9e59,54,54),(0x137494,54,56),(15541,54,60),(22856,56,60),(0x4e58d,57,60),(0xb9e5c,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1062,![11,17,-20,0,-40,21,-10,-32,22,10,8,7,-6]),(2820,![3,10,-15,0,-9,6,2,18,5,12,-40,-30,13]),(0x4d8b8,![2,1,0,0,-1,-1,0,1,-1,-1,0,2,4])]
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
theorem conclusion : AffineWireTree.Solves t2166 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2166

namespace W113Vega13.C04.N2168
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2168.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x20da04ce7efcba927f1e,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,0x252884c126b86d21eb16,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1360133012f022208013402]⟩,⟨2,0x3aa9a42146151c90ba0c,0x1011010000112,[.raw 2 0x1d77fd7 6 0x12e02013002]⟩,⟨2,0xc439eb6057f14a31b7f2,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020134020b04]⟩,⟨2,0x1739ed34cb06379a8c6ce,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13b0132012e0223080130020a04]⟩,⟨2,0x9749f189a8b1c8c2dcb8,0x210110100100,[.raw 2 0x3dd77df 8 0x13102012f020304]⟩,⟨2,0x5933ef98c58715ed9824,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,0xe956a4ddf059aea3028a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0xa747ba9ae9a1defdb9b0,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12e0224020b06013402]⟩,⟨2,0x32d4846275baf7dfe6e0,0x1000100110120,[.raw 2 0x1fdf5df 29 0x143d143c143a0532192d022b0a1d02190210020f1e033217012c020304]⟩,⟨2,0x47fc7216a3db1c774890,0x1000100111120,[.raw 2 0x1fdf55f 28 0x143d143c143a0532192d022b0a1d02190210020f0182033217012c02]⟩,⟨2,0x5905e3db9b40e152bb0e,0x1102111000,[.raw 2 0x3f5f57f 10 0x1340201360133012f06]⟩,⟨2,0x741c78b1a4770a59ed2e,0x1101001010021,[.raw 2 0x177ddfd 27 0x12f020f3d0a3b053805360f340a220221021f021d041614031417]⟩,⟨2,0x90150eb8527f42f5866e,0x1010210100100,[.raw 2 0x1df77df 21 0x13902053b0534052f021f041d021a021214030f11]⟩,⟨2,0x325a681fab18731b8970,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0xcdaf1021629f1395f08,0x2101001011011,[.raw 2 0x377dd75 8 0x12f020304013902]⟩,⟨2,0x282a168c7f9d1135e5a2,0x1010010201110,[.raw 2 0x1df7f57 27 0x13d020304053b14350f3105300f2f052c041c021a021202112315]⟩,⟨2,0x25db038c2109a0765f1a,0x101201010011,[.raw 2 0x377ddf5 32 0x693b32343230642f022b021f561d141b161a021914171612021102bb1b013602]⟩,⟨2,0x841c53ceb79a8953ac4,0x1000100211101,[.raw 2 0x1fdfd5d 37 0x12d0201af3d323c7d3b02933403c22c0927012602de2302ac2228200a1d460d3203048d1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2168.length) := [(0x3ecc382a9e509c67f80c4,3,14),(0x177416303459ff411e99c,3,26),(0x10079b6414efc106d7a66,3,38),(0xacafac22591f4871eba,3,41),(0x3c77a111f11ae918240c,3,42),(0x11ac7ea79c5a539ffd5fc,3,43),(0x9abd053e64de59af4ed8,10,43),(0xe3a9063f7ca2e39c314,13,43),(0x143d126fec47a18381336,13,45),(0x4a9636c78b5b2cb533af2,13,46),(0x28b7b0c7f0d874cb5624,14,59),(0x3d6a2b527a5800b9140da,14,61),(0x112f7b393a37e3eb922e,15,43),(0x11beaf0add0745dbaff84,15,45),(0x362a895f4f050c7f72456,15,56),(0xb946bdf1e047c5354344,16,35),(0x30e5309f2db772c8fbf9e,16,45),(0x1bbdf757d3d9a9020d486,18,45),(0x3f810e325e3d31c7bef6,19,59),(0x109c3ef172597f5f76fd4,21,59),(0x1aa891964ae03011660c4,21,61),(0x123cacac3f229fac6fc20,22,36),(0x8d1ac6fe47377299d64a,22,48),(0x7f7836500ec2a17ee1f4,22,56),(0x197489f23ac3755601756,22,59),(0x37b1d952ea0b40c7614aa,22,61),(0x26d2fee398e27cefa0bc,23,25),(0x181fa1e84adc2a2c52974,23,45),(0x28065f9d6baf6ebcd6bc,24,56),(0xa447448ee15f81a9667f8,24,61),(0x8ee0437091ad474da022,25,45),(0x190428c467c5e1eef8d9c,25,46),(0x28216209d4decc93869c,25,54),(0x7c1276336bc4f4397274,26,45),(0xc398b73a2e81c3870606,26,59),(0x801f180b7c5e20a2a7a2,27,61),(0x59f00ad150c00d75dfac,28,34),(0x9e95fed9286290965122,28,59),(0x140aaf31a2cf49ef04470,29,46),(0x314ca707145de15f5850,29,54),(0x711f34b055e907898328,30,35),(0x52cd526b155cdad58bec,31,35),(0x1fe038877720a3f236766,31,46),(0x2745fafa4696c2eea058,32,32),(0x270ffd6370c328e05b04,32,43),(0x8d54474ad812447bedc6,32,56),(0xe841290bb4ce529c5796,32,59),(0x1999b5b003bdf5523b5a2,33,46),(0x160d62266efbe14beb148,34,34),(0x2624994621b33b40f75e,35,41),(0xac8c19d5a53297e6a42,35,42),(0x65ca441754dc6626de2ee,36,46),(0x522120ceb7e1858f7c9,38,45),(0x25fd22af09d6a817aae3,38,56),(0x114d5b3eee5b67ac607c,39,59),(0x2d6e5f8368258f89e0e6,41,59),(0x2067a290945536c293f1,42,59),(0x1f15a583c68bd88dd40,43,43),(0xe46e276a51e688e618a1,43,47),(0xd5522704402b89298ad6,43,54),(0x59a0be4542e9ded9b30,43,56),(0xa0db5ad9f62f0ea3fb55,43,59),(0x1c36a5eff5cf81be57bf,43,60),(0x58155e512548288f62cd6,47,47),(0x14f6028a80c95752679e,48,49),(0x285c2abb6b596f2d2eaa1,48,57),(0x1ab04ff1ced552c2f07ba,51,51),(0x8991b042aa324614d6ff2,51,56),(0xc51c729e671f52015e65b,51,61),(0x184911f4d537250ee0c52,52,55),(0x19003796140a00e724bd4,54,56),(0x3341c2c47ea6af44261e1,55,55),(0x3a67ea06f8ac26441fa11,60,60)]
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
theorem conclusion : AffineWireTree.Solves t2168 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2168

namespace W113Vega13.C04.N2169
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2169
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2169.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,41097,0x1010120100100,[.raw 2 0x1ddf7df 32 0x13902283d233b14380f340a2e0a2c012b4623021a08190218100d01a003411b]⟩,⟨2,0x2ff63,0x1010120101100,[.raw 2 0x1ddf75f 31 0x13602283d233b14380f340a2e0a2c012b4623021a08190218100d1e03411b]⟩,⟨2,79067,0x2010110100100,[.raw 2 0x3dd77df 8 0x13902012f020304]⟩,⟨2,49317,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1360133012f022208013402]⟩,⟨2,0x2a62a,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13b0132012e0223080130020a04]⟩,⟨2,84013,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,18836,0x101201010011,[.raw 2 0x377ddf5 11 0x193d012b01291907013602]⟩,⟨2,17343,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013602]⟩,⟨2,2927,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,73668,0x1102111000,[.raw 2 0x3f5f57f 10 0x1340201360133012f06]⟩,⟨2,0x285b3,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,27732,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12e0224020b06013402]⟩,⟨2,70640,0x1002010100110,[.raw 2 0x1ff77d7 14 0x13b0132012e022308013d020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2169.length) := [(3545,0,0),(6584,0,1),(7441,0,2),(7486,0,3),(8310,0,4),(6964,0,5),(7831,0,6),(7846,0,7),(6968,0,8),(7149,0,9),(7354,0,10),(7836,0,11),(8098,0,12),(0x311a8a,0,59),(4331,1,1),(9243,1,2),(6934,1,3),(7714,1,4),(6520,1,5),(7375,1,6),(7402,1,7),(6376,1,8),(6479,1,9),(6546,1,10),(7202,1,11),(7866,1,12),(4019,2,2),(6950,2,3),(5877,2,4),(7672,2,5),(6586,2,6),(6445,2,7),(7584,2,8),(7290,2,9),(6897,2,10),(6413,2,11),(6263,2,12),(3724,3,3),(7458,3,4),(7423,3,5),(7468,3,6),(7491,3,7),(7458,3,8),(7445,3,9),(7494,3,10),(7470,3,11),(7453,3,12),(0x88e45,3,14),(0x4cae3,3,15),(0xe7fa7,3,26),(0x115e21,3,45),(0x789a4,3,46),(0x2335c3,3,56),(3056,4,4),(8246,4,5),(7465,4,6),(7178,4,7),(8280,4,8),(7449,4,9),(7152,4,10),(6712,4,11),(7062,4,12),(3454,5,5),(7426,5,6),(7632,5,7),(6957,5,8),(7457,5,9),(7694,5,10),(7920,5,11),(7624,5,12),(4118,6,6),(8013,6,7),(7448,6,8),(6626,6,9),(6729,6,10),(7241,6,11),(8461,6,12),(3875,7,7),(7658,7,8),(6827,7,9),(6826,7,10),(7122,7,11),(8074,7,12),(0x7f85fd,7,35),(3499,8,8),(7509,8,9),(7740,8,10),(7938,8,11),(7656,8,12),(4229,9,9),(8379,9,10),(7737,9,11),(6225,9,12),(4108,10,10),(7558,10,11),(6274,10,12),(0x175967,10,45),(0x2e4a9e,10,51),(0x2f4a49,10,61),(3564,11,11),(6876,11,12),(4355,12,12),(1171,13,43),(0x98d00,13,46),(0x3beff,13,51),(0x5792b,13,59),(1417,14,43),(27729,15,43),(0x19aaa,15,51),(1304,16,43),(0x207c0,16,46),(47887,16,59),(0x3c0a7,17,35),(0xbc1d7,18,35),(1926,20,43),(61694,22,46),(24648,22,59),(0x2fdc3,23,35),(0x248b5,24,56),(14718,25,43),(0x7a4b6,25,46),(15489,26,46),(22641,30,43),(0x8610b,31,35),(3518,31,43),(0x477d9,31,46),(45952,32,36),(38649,32,51),(0x46418,32,56),(0x26706,33,46),(0x4092c,33,59),(0x204d43,34,54),(0x1b44d9,34,57),(0x4fe7c,34,61),(0x2dd0d8,35,45),(0x2913e3,35,47),(0xf9e40,35,48),(0x6df87,35,51),(0x2f33fe,35,56),(0x1796f8,35,59),(0xd0991,35,61),(0x778de,36,46),(0x3182ad,36,54),(0x407635,36,57),(0x51fb0,36,59),(0x9af295,36,61),(7842,38,56),(630,43,43),(24967,43,51),(67164,43,54),(77987,43,57),(35373,43,59),(0x85c7c,45,46),(0x1881df,45,47),(0x68f4c,45,59),(0x14033e,46,56),(0xe43c4,47,47),(0xee370,47,59),(0xad2ae,51,59),(0x22430,52,56),(0x885f6,54,54),(0x15d14a,54,56),(0x3ccd9,54,58),(88802,55,55),(0x10fb1f,56,56),(0x3b950,57,58),(72678,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(339,![23,23,-30,0,-40,24,-3,-11,24,2,-8,-22,-15]),(940,![10,16,-9,0,3,-3,28,21,-3,-33,-29,-8,40])]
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
theorem conclusion : AffineWireTree.Solves t2169 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2169

namespace W113Vega13.C04.N2171
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2171
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2171.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6b269,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224020306012c02]⟩,⟨2,29202,0x1000120110100,[.raw 2 0x1fdf5df 10 0x139022404012c020304]⟩,⟨2,42597,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,79834,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,51836,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020134020b04]⟩,⟨2,9603,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,0x23d23,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013602]⟩,⟨2,39292,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,83466,0x1001010200110,[.raw 2 0x1f77fd7 14 0x1390138012c0224080130020a04]⟩,⟨2,5047,0x1010010200111,[.raw 2 0x1df7fd5 12 0x12e02240223060134020b04]⟩,⟨2,41028,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,32483,0x110012001111,[.raw 2 0x35f7f55 10 0x1330203040137020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2171.length) := [(8177,0,0),(17125,0,1),(15391,0,2),(15994,0,3),(16376,0,4),(15731,0,5),(16016,0,6),(16163,0,7),(15754,0,8),(15875,0,9),(15563,0,10),(15887,0,11),(16372,0,12),(0xc3602,0,54),(8579,1,1),(15526,1,2),(16085,1,3),(15303,1,4),(15711,1,5),(15341,1,6),(15554,1,7),(16770,1,8),(16840,1,9),(16252,1,10),(15702,1,11),(14989,1,12),(0x73a55,1,45),(8654,2,2),(16058,2,3),(15749,2,4),(15335,2,5),(17667,2,6),(16362,2,7),(14792,2,8),(14750,2,9),(15603,2,10),(17000,2,11),(17415,2,12),(7992,3,3),(15998,3,4),(15978,3,5),(16009,3,6),(16041,3,7),(15988,3,8),(15997,3,9),(15991,3,10),(15999,3,11),(15986,3,12),(0xc5a52,3,15),(0x56911,3,21),(0x1c5fd,3,32),(91046,3,38),(0x10a509,3,45),(0x9bd14,3,54),(45283,3,57),(7907,4,4),(16699,4,5),(15064,4,6),(14973,4,7),(17124,4,8),(17185,4,9),(16510,4,10),(15795,4,11),(14544,4,12),(8327,5,5),(15325,5,6),(16293,5,7),(16384,5,8),(16261,5,9),(16164,5,10),(15463,5,11),(15863,5,12),(8758,6,6),(14917,6,7),(15396,6,8),(15489,6,9),(15619,6,10),(17413,6,11),(16198,6,12),(8072,7,7),(17037,7,8),(16945,7,9),(17303,7,10),(15336,7,11),(14597,7,12),(7660,8,8),(16398,8,9),(15759,8,10),(15168,8,11),(16667,8,12),(7659,9,9),(15677,9,10),(15270,9,11),(16644,9,12),(8143,10,10),(15342,10,11),(16594,10,12),(0x45141,10,24),(0x549f5,10,57),(8599,11,11),(16713,11,12),(0x3bc211,11,35),(7317,12,12),(0x4ad36,13,45),(0x37131,13,56),(0x500f2,15,45),(0x240d3,16,45),(0x7cb47,18,35),(21600,18,43),(4808,18,48),(0x1f89f,23,45),(0x2ffa7,23,46),(0x66dad,23,56),(0x2d426,24,34),(0x103398,24,36),(0x2b721,24,45),(9804,29,45),(18214,29,48),(0x1f15e,29,56),(4982,30,45),(0x3228b,31,48),(0x80a50,31,56),(0x58292,32,36),(0x206b53,33,36),(71895,33,45),(0x4a63f,33,56),(0xc8019,34,48),(1429,34,49),(0x238b9a,34,52),(0x3afb5d,34,54),(9023,34,55),(0x63f2e,35,44),(0x185d37,35,46),(0x221c09,35,47),(0x2c0b86,35,54),(0xc8b8d,35,57),(0x1c198a,36,45),(0x13ad89,36,48),(0x133e28,36,49),(0x87f7c,36,51),(0x115048,36,52),(5862,36,53),(0x65954,36,55),(0x41d887,36,57),(0x92fa5,40,54),(1337,42,48),(29933,43,47),(91772,43,49),(0x1bebd,43,54),(0x1ee62,43,56),(0x238dc0,44,48),(0x2f04c3,44,51),(0x1e0aab,44,54),(0x22fbb6,44,56),(0x5b194,45,50),(0x4d2f7,46,54),(0xa1923,47,56),(0x4a190,48,48),(0x23451,48,53),(0x77aac,48,56),(0x2b93f,51,51),(79044,51,56),(0x119b07,52,52),(0x31bb3,54,54),(0x95d83,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(619,![13,-18,19,0,-31,2,-10,-30,24,24,18,6,-40]),(431,![5,16,-38,0,17,17,-40,17,21,20,11,-33,-15]),(2959,![3,-19,-24,0,35,20,6,-40,5,7,-25,17,0]),(1572,![25,40,-10,0,-8,-18,5,-14,-1,3,-15,6,-4]),(231,![2,1,-2,0,2,-3,2,0,40,-40,0,2,-2])]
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
theorem conclusion : AffineWireTree.Solves t2171 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2171

namespace W113Vega13.C04.N2172
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2172.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,79644,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,94061,0x1110012001111,[.raw 2 0x15f7f55 10 0x133020c020306013702]⟩,⟨2,64126,0x210110101100,[.raw 2 0x3dd775f 8 0x131020304012f02]⟩,⟨2,82603,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602012f02]⟩,⟨2,0x23e5b,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013602]⟩,⟨2,91425,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020131020304]⟩,⟨2,0x19c6b,0x1000100111120,[.raw 2 0x1fdf55f 10 0x1380224020406012c02]⟩,⟨2,0x1c25e,0x1001210110100,[.raw 2 0x1f775df 19 0x19371931192d012b012a1e18140d4b0f013902]⟩,⟨2,55045,0x111011000021,[.raw 2 0x3575ffd 10 0x12c0201380224020406]⟩,⟨2,9247,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020134020b04]⟩,⟨2,3586,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,0x21640,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,7918,0x110012001111,[.raw 2 0x35f7f55 10 0x1330203040137020c04]⟩,⟨2,7668,0x110201001011,[.raw 2 0x35fdf75 19 0x1390219371931192d012b012a1e18140d4b0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2172.length) := [(1869,0,0),(3079,0,1),(2867,0,2),(3185,0,3),(3079,0,4),(3479,0,5),(3160,0,6),(3416,0,7),(2999,0,8),(3044,0,9),(2888,0,10),(3665,0,11),(3290,0,12),(1325,1,1),(2726,1,2),(3416,1,3),(3256,1,4),(3508,1,5),(3455,1,6),(3475,1,7),(3462,1,8),(3415,1,9),(3163,1,10),(3258,1,11),(3409,1,12),(1859,2,2),(3387,2,3),(3466,2,4),(3063,2,5),(3333,2,6),(2996,2,7),(2974,2,8),(3319,2,9),(3393,2,10),(3886,2,11),(3386,2,12),(1554,3,3),(3175,3,4),(3054,3,5),(3116,3,6),(3068,3,7),(3117,3,8),(3137,3,9),(3240,3,10),(3129,3,11),(3108,3,12),(0x52c88,3,15),(0x1dc87,3,32),(0x442b0,3,36),(0x1ad7f,3,43),(0x97f90,3,49),(0x514e5d,3,54),(0x3a69e,3,56),(1677,4,4),(2906,4,5),(3159,4,6),(2838,4,7),(3091,4,8),(3307,4,9),(3467,4,10),(3244,4,11),(3152,4,12),(0x23bbe,4,49),(1690,5,5),(3104,5,6),(3468,5,7),(3144,5,8),(2998,5,9),(2876,5,10),(3088,5,11),(3109,5,12),(1557,6,6),(3095,6,7),(3207,6,8),(3152,6,9),(3228,6,10),(2999,6,11),(3083,6,12),(1865,7,7),(3330,7,8),(2846,7,9),(2857,7,10),(2914,7,11),(3134,7,12),(0x4c973a,7,46),(1798,8,8),(3214,8,9),(3293,8,10),(2339,8,11),(3041,8,12),(1681,9,9),(3338,9,10),(2955,9,11),(3126,9,12),(0x1b2e9,9,57),(1802,10,10),(2989,10,11),(3129,10,12),(2257,11,11),(3254,11,12),(0x21e671,11,35),(41552,11,43),(0xfcef8,11,57),(1598,12,12),(82285,13,44),(0xe1104,13,45),(4229,13,48),(0x1d53c,13,49),(0x3db4c,13,51),(0x7bcd8,13,56),(26346,14,43),(6413,15,32),(72312,15,45),(0x40621,15,48),(0x1d466,15,51),(0x2e126,16,45),(75574,18,35),(13127,18,43),(0x20215,18,45),(55320,18,57),(0x161204,24,35),(0x54034,24,45),(0x1af20,24,57),(68023,25,45),(0x5168a,25,56),(0x614a9,28,57),(0x6610d,31,35),(8571,31,43),(0x45b33,32,34),(0x148f23,34,45),(46163,34,51),(0x3e7c67,34,54),(0x2bd84f,34,55),(0x2a2f1,34,57),(0x2d6898,35,44),(0xfce98,35,47),(0x14f99f,35,48),(0x7035b,35,49),(0x1ad3a0,35,51),(0x206879,36,45),(0x239cfd,36,46),(0xfe0e7,36,49),(0x2f4ada,36,51),(0x12400c,36,52),(26318,37,45),(951,38,43),(98836,43,49),(14258,43,51),(45678,43,54),(87079,43,56),(86789,43,57),(0x12a2d6,44,46),(0x27675,44,57),(55560,45,54),(0x13d907,45,56),(0x133264,46,54),(0xb247e,47,47),(0x705ac,47,56),(0x16269a,48,57),(1323,49,57),(0x48751,52,54),(0x31446,52,57),(0xe1e09,55,55),(0xa2dbb,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(426,![30,16,-18,-8,-28,29,-6,36,-5,-22,-40,5,-1]),(957,![11,-5,17,0,4,-3,-3,-9,-23,-4,-3,40,4]),(1436,![14,16,-25,-2,3,5,4,-40,-9,34,-26,-4,5]),(541,![16,11,-12,-3,-11,-31,15,40,-39,35,26,-9,28])]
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
theorem conclusion : AffineWireTree.Solves t2172 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2172

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve2172 : AffineWireTree.Solves t2172 goal := N2172.conclusion
theorem solve2171 : AffineWireTree.Solves t2171 goal := N2171.conclusion
theorem solve2170 : AffineWireTree.Solves t2170 goal := AffineWireTree.combine t2170 l2170 goal solve2171 solve2172
theorem solve2169 : AffineWireTree.Solves t2169 goal := N2169.conclusion
theorem solve2168 : AffineWireTree.Solves t2168 goal := N2168.conclusion
theorem solve2167 : AffineWireTree.Solves t2167 goal := AffineWireTree.combine t2167 l2167 goal solve2168 solve2169
theorem solve2166 : AffineWireTree.Solves t2166 goal := N2166.conclusion
theorem solve2165 : AffineWireTree.Solves t2165 goal := AffineWireTree.combine t2165 l2165 goal solve2166 solve2167
theorem solve2164 : AffineWireTree.Solves t2164 goal := N2164.conclusion
theorem solve2163 : AffineWireTree.Solves t2163 goal := N2163.conclusion
theorem solve2162 : AffineWireTree.Solves t2162 goal := AffineWireTree.combine t2162 l2162 goal solve2163 solve2164
theorem solve2161 : AffineWireTree.Solves t2161 goal := AffineWireTree.combine t2161 l2161 goal solve2162 solve2165
theorem solve2160 : AffineWireTree.Solves t2160 goal := N2160.conclusion
theorem solve2159 : AffineWireTree.Solves t2159 goal := AffineWireTree.combine t2159 l2159 goal solve2160 solve2161
theorem solve2158 : AffineWireTree.Solves t2158 goal := N2158.conclusion
theorem solve2157 : AffineWireTree.Solves t2157 goal := N2157.conclusion
theorem solve2156 : AffineWireTree.Solves t2156 goal := AffineWireTree.combine t2156 l2156 goal solve2157 solve2158
theorem solve2155 : AffineWireTree.Solves t2155 goal := N2155.conclusion
theorem solve2154 : AffineWireTree.Solves t2154 goal := N2154.conclusion
theorem solve2153 : AffineWireTree.Solves t2153 goal := N2153.conclusion
theorem solve2152 : AffineWireTree.Solves t2152 goal := AffineWireTree.combine t2152 l2152 goal solve2153 solve2154
theorem solve2151 : AffineWireTree.Solves t2151 goal := N2151.conclusion
theorem solve2150 : AffineWireTree.Solves t2150 goal := AffineWireTree.combine t2150 l2150 goal solve2151 solve2152
theorem solve2149 : AffineWireTree.Solves t2149 goal := N2149.conclusion
theorem solve2148 : AffineWireTree.Solves t2148 goal := AffineWireTree.combine t2148 l2148 goal solve2149 solve2150
theorem solve2147 : AffineWireTree.Solves t2147 goal := AffineWireTree.combine t2147 l2147 goal solve2148 solve2155
theorem solve2146 : AffineWireTree.Solves t2146 goal := AffineWireTree.combine t2146 l2146 goal solve2147 solve2156
theorem solve2145 : AffineWireTree.Solves t2145 goal := AffineWireTree.combine t2145 l2145 goal solve2146 solve2159
theorem solve2144 : AffineWireTree.Solves t2144 goal := AffineWireTree.combine t2144 l2144 goal solve2145 solve2170
theorem solve2143 : AffineWireTree.Solves t2143 goal := N2143.conclusion
theorem solve2142 : AffineWireTree.Solves t2142 goal := N2142.conclusion
theorem solve2141 : AffineWireTree.Solves t2141 goal := AffineWireTree.combine t2141 l2141 goal solve2142 solve2143
theorem solve2140 : AffineWireTree.Solves t2140 goal := N2140.conclusion
theorem solve2139 : AffineWireTree.Solves t2139 goal := AffineWireTree.combine t2139 l2139 goal solve2140 solve2141
theorem solve2138 : AffineWireTree.Solves t2138 goal := AffineWireTree.combine t2138 l2138 goal solve2139 solve2144
theorem solve2137 : AffineWireTree.Solves t2137 goal := N2137.conclusion
theorem solve2136 : AffineWireTree.Solves t2136 goal := N2136.conclusion
theorem solve2135 : AffineWireTree.Solves t2135 goal := N2135.conclusion
theorem solve2134 : AffineWireTree.Solves t2134 goal := AffineWireTree.combine t2134 l2134 goal solve2135 solve2136
theorem solve2133 : AffineWireTree.Solves t2133 goal := N2133.conclusion
theorem solve2132 : AffineWireTree.Solves t2132 goal := AffineWireTree.combine t2132 l2132 goal solve2133 solve2134
theorem solve2131 : AffineWireTree.Solves t2131 goal := AffineWireTree.combine t2131 l2131 goal solve2132 solve2137
theorem solve2130 : AffineWireTree.Solves t2130 goal := N2130.conclusion
theorem solve2129 : AffineWireTree.Solves t2129 goal := AffineWireTree.combine t2129 l2129 goal solve2130 solve2131
theorem solve2128 : AffineWireTree.Solves t2128 goal := N2128.conclusion
theorem solve2127 : AffineWireTree.Solves t2127 goal := N2127.conclusion
theorem solve2126 : AffineWireTree.Solves t2126 goal := N2126.conclusion
theorem solve2125 : AffineWireTree.Solves t2125 goal := AffineWireTree.combine t2125 l2125 goal solve2126 solve2127
theorem solve2124 : AffineWireTree.Solves t2124 goal := AffineWireTree.combine t2124 l2124 goal solve2125 solve2128
theorem solve2123 : AffineWireTree.Solves t2123 goal := N2123.conclusion
theorem solve2122 : AffineWireTree.Solves t2122 goal := AffineWireTree.combine t2122 l2122 goal solve2123 solve2124
theorem solve2121 : AffineWireTree.Solves t2121 goal := AffineWireTree.combine t2121 l2121 goal solve2122 solve2129
theorem solve2120 : AffineWireTree.Solves t2120 goal := N2120.conclusion
theorem solve2119 : AffineWireTree.Solves t2119 goal := N2119.conclusion
theorem solve2118 : AffineWireTree.Solves t2118 goal := AffineWireTree.combine t2118 l2118 goal solve2119 solve2120
theorem solve2117 : AffineWireTree.Solves t2117 goal := N2117.conclusion
theorem solve2116 : AffineWireTree.Solves t2116 goal := AffineWireTree.combine t2116 l2116 goal solve2117 solve2118
theorem solve2115 : AffineWireTree.Solves t2115 goal := N2115.conclusion
theorem solve2114 : AffineWireTree.Solves t2114 goal := N2114.conclusion
theorem solve2113 : AffineWireTree.Solves t2113 goal := AffineWireTree.combine t2113 l2113 goal solve2114 solve2115
theorem solve2112 : AffineWireTree.Solves t2112 goal := N2112.conclusion
theorem solve2111 : AffineWireTree.Solves t2111 goal := AffineWireTree.combine t2111 l2111 goal solve2112 solve2113
theorem solve2110 : AffineWireTree.Solves t2110 goal := N2110.conclusion
theorem solve2109 : AffineWireTree.Solves t2109 goal := N2109.conclusion
theorem solve2108 : AffineWireTree.Solves t2108 goal := AffineWireTree.combine t2108 l2108 goal solve2109 solve2110
theorem solve2107 : AffineWireTree.Solves t2107 goal := N2107.conclusion
theorem solve2106 : AffineWireTree.Solves t2106 goal := AffineWireTree.combine t2106 l2106 goal solve2107 solve2108
theorem solve2105 : AffineWireTree.Solves t2105 goal := N2105.conclusion
theorem solve2104 : AffineWireTree.Solves t2104 goal := N2104.conclusion
theorem solve2103 : AffineWireTree.Solves t2103 goal := N2103.conclusion
theorem solve2102 : AffineWireTree.Solves t2102 goal := AffineWireTree.combine t2102 l2102 goal solve2103 solve2104
theorem solve2101 : AffineWireTree.Solves t2101 goal := AffineWireTree.combine t2101 l2101 goal solve2102 solve2105
theorem solve2100 : AffineWireTree.Solves t2100 goal := AffineWireTree.combine t2100 l2100 goal solve2101 solve2106
theorem solve2099 : AffineWireTree.Solves t2099 goal := AffineWireTree.combine t2099 l2099 goal solve2100 solve2111
theorem solve2098 : AffineWireTree.Solves t2098 goal := AffineWireTree.combine t2098 l2098 goal solve2099 solve2116
theorem solve2097 : AffineWireTree.Solves t2097 goal := AffineWireTree.combine t2097 l2097 goal solve2098 solve2121
theorem solve2096 : AffineWireTree.Solves t2096 goal := N2096.conclusion
theorem solve2095 : AffineWireTree.Solves t2095 goal := AffineWireTree.combine t2095 l2095 goal solve2096 solve2097
theorem solve2094 : AffineWireTree.Solves t2094 goal := N2094.conclusion
theorem solve2093 : AffineWireTree.Solves t2093 goal := N2093.conclusion
theorem solve2092 : AffineWireTree.Solves t2092 goal := AffineWireTree.combine t2092 l2092 goal solve2093 solve2094
theorem solve2091 : AffineWireTree.Solves t2091 goal := N2091.conclusion
theorem solve2090 : AffineWireTree.Solves t2090 goal := AffineWireTree.combine t2090 l2090 goal solve2091 solve2092
theorem solve2089 : AffineWireTree.Solves t2089 goal := N2089.conclusion
theorem solve2088 : AffineWireTree.Solves t2088 goal := AffineWireTree.combine t2088 l2088 goal solve2089 solve2090
theorem solve2087 : AffineWireTree.Solves t2087 goal := N2087.conclusion
theorem solve2086 : AffineWireTree.Solves t2086 goal := N2086.conclusion
theorem solve2085 : AffineWireTree.Solves t2085 goal := N2085.conclusion
theorem solve2084 : AffineWireTree.Solves t2084 goal := AffineWireTree.combine t2084 l2084 goal solve2085 solve2086
theorem solve2083 : AffineWireTree.Solves t2083 goal := AffineWireTree.combine t2083 l2083 goal solve2084 solve2087
theorem solve2082 : AffineWireTree.Solves t2082 goal := N2082.conclusion
theorem solve2081 : AffineWireTree.Solves t2081 goal := AffineWireTree.combine t2081 l2081 goal solve2082 solve2083
theorem solve2080 : AffineWireTree.Solves t2080 goal := AffineWireTree.combine t2080 l2080 goal solve2081 solve2088
theorem solve2079 : AffineWireTree.Solves t2079 goal := N2079.conclusion
theorem solve2078 : AffineWireTree.Solves t2078 goal := AffineWireTree.combine t2078 l2078 goal solve2079 solve2080
theorem solve2077 : AffineWireTree.Solves t2077 goal := AffineWireTree.combine t2077 l2077 goal solve2078 solve2095
theorem solve2076 : AffineWireTree.Solves t2076 goal := AffineWireTree.combine t2076 l2076 goal solve2077 solve2138
theorem solve2075 : AffineWireTree.Solves t2075 goal := N2075.conclusion
theorem solve2074 : AffineWireTree.Solves t2074 goal := AffineWireTree.combine t2074 l2074 goal solve2075 solve2076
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
    have v2074 : Valid t2074 x := by
      refine push_valid 38 t2026 ⟨negLinear l2026, true⟩ x v2026 ?_
      change 0 < evalLinear (negLinear l2026) x
      rw [evalLinear_neg, e2026]
      exact neg_pos.mpr (hneg 7303 (by decide))
    exact solve2074 x (fun j => hw.nonneg _) (weights_mass w hw) v2074
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
