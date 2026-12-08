import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
def t1213 := AffineClosure.positive t1212 l1212
def l1213 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t1214 := AffineClosure.positive t1213 l1213
def l1214 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1215 := AffineClosure.positive t1214 l1214
def l1215 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1216 := AffineClosure.positive t1215 l1215
def l1216 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1472 := AffineClosure.negative t1216 l1216
def l1472 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t1473 := AffineClosure.positive t1472 l1472
def l1473 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1635 := AffineClosure.negative t1473 l1473
def l1635 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,1,1,1,-1]
def t1636 := AffineClosure.positive t1635 l1635
def l1636 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1637 := AffineClosure.positive t1636 l1636
def l1637 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t1638 := AffineClosure.positive t1637 l1637
def l1638 : Linear 13 := ![-1,-1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t1639 := AffineClosure.positive t1638 l1638
def l1639 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1640 := AffineClosure.positive t1639 l1639
def l1640 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1641 := AffineClosure.positive t1640 l1640
def t1642 := AffineClosure.negative t1640 l1640
def l1642 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t1643 := AffineClosure.positive t1642 l1642
def t1644 := AffineClosure.negative t1642 l1642
def l1644 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t1645 := AffineClosure.positive t1644 l1644
def t1646 := AffineClosure.negative t1644 l1644
def t1647 := AffineClosure.negative t1639 l1639
def t1648 := AffineClosure.negative t1638 l1638
def l1648 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1649 := AffineClosure.positive t1648 l1648
def l1649 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t1650 := AffineClosure.positive t1649 l1649
def l1650 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1651 := AffineClosure.positive t1650 l1650
def t1652 := AffineClosure.negative t1650 l1650
def l1652 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t1653 := AffineClosure.positive t1652 l1652
def t1654 := AffineClosure.negative t1652 l1652
def l1654 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1655 := AffineClosure.positive t1654 l1654
def t1656 := AffineClosure.negative t1654 l1654
def l1656 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1657 := AffineClosure.positive t1656 l1656
def l1657 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t1658 := AffineClosure.positive t1657 l1657
def t1659 := AffineClosure.negative t1657 l1657
def t1660 := AffineClosure.negative t1656 l1656
def t1661 := AffineClosure.negative t1649 l1649
def t1662 := AffineClosure.negative t1648 l1648
def l1662 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1663 := AffineClosure.positive t1662 l1662
def t1664 := AffineClosure.negative t1662 l1662
def l1664 : Linear 13 := ![-1,1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t1665 := AffineClosure.positive t1664 l1664
def l1665 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t1666 := AffineClosure.positive t1665 l1665
def t1667 := AffineClosure.negative t1665 l1665
def l1667 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t1668 := AffineClosure.positive t1667 l1667
def l1668 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t1669 := AffineClosure.positive t1668 l1668
def l1669 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t1670 := AffineClosure.positive t1669 l1669
def l1670 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1671 := AffineClosure.positive t1670 l1670
def t1672 := AffineClosure.negative t1670 l1670
def t1673 := AffineClosure.negative t1669 l1669
def t1674 := AffineClosure.negative t1668 l1668
def t1675 := AffineClosure.negative t1667 l1667
def t1676 := AffineClosure.negative t1664 l1664
def t1677 := AffineClosure.negative t1637 l1637
def l1677 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t1678 := AffineClosure.positive t1677 l1677
def l1678 : Linear 13 := ![-1,-1,1,1,-1,-1,1,1,1,-1,1,1,-1]
def t1679 := AffineClosure.positive t1678 l1678
def l1679 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1680 := AffineClosure.positive t1679 l1679
def l1680 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1681 := AffineClosure.positive t1680 l1680
def t1682 := AffineClosure.negative t1680 l1680
def t1683 := AffineClosure.negative t1679 l1679
def l1683 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t1684 := AffineClosure.positive t1683 l1683
def t1685 := AffineClosure.negative t1683 l1683
def t1686 := AffineClosure.negative t1678 l1678
def l1686 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t1687 := AffineClosure.positive t1686 l1686
def l1687 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1688 := AffineClosure.positive t1687 l1687
def l1688 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t1689 := AffineClosure.positive t1688 l1688
def t1690 := AffineClosure.negative t1688 l1688
def t1691 := AffineClosure.negative t1687 l1687
def l1691 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t1692 := AffineClosure.positive t1691 l1691
def t1693 := AffineClosure.negative t1691 l1691
def t1694 := AffineClosure.negative t1686 l1686
def t1695 := AffineClosure.negative t1677 l1677
def l1695 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t1696 := AffineClosure.positive t1695 l1695
def l1696 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t1697 := AffineClosure.positive t1696 l1696
def t1698 := AffineClosure.negative t1696 l1696
def l1698 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1699 := AffineClosure.positive t1698 l1698
def t1700 := AffineClosure.negative t1698 l1698
def t1701 := AffineClosure.negative t1695 l1695
def t1702 := AffineClosure.negative t1636 l1636
end W113Vega13.C08

namespace W113Vega13.C08.N1641
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1641
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1641.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x9054b47ea58f30d51dda,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802013302]⟩,⟨2,0x2d2e694de9a7fbea9c56,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0x4507877370ec5da45432,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0xcd256ea5d6cb11dfc72,0x110210000111,[.raw 2 0x35f7fd5 12 0x131012f012e022408013302]⟩,⟨2,0x23939b2622073e618fe8,0x110010001112,[.raw 2 0x35f7f57 11 0x138021933012b012a1907]⟩,⟨2,0x10e9a5656dc2c1b0af6c,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13302013502]⟩,⟨2,0xa0177b6ecec9bcadd8,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x794837083bdb85f31144,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x1112ed6ce2d8aea58d12,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013502]⟩,⟨2,0x2c5fc25501295bbd9146,0x1001100111200,[.raw 2 0x1f5f57f 10 0x133012f012e06013002]⟩,⟨2,0xda97fa5270fdacce02b8,0x1101001010021,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,0x3f97eb376ddd7bb61d02,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩,⟨2,0x3dafb2281cdff5b2d7c,0x1101001020011,[.raw 2 0x177dff5 11 0x13902012b192701261907]⟩,⟨2,0x48cf4b534512482dcf8e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x100e91c08fe2e7b7aa32,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x5b8e62873ccf605cd722,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0xadaa0f7ccbdf1ba9060,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x17b5c251dc693943d482,0x100100211100,[.raw 2 0x37dfd5f 15 0x12e0219331931192d012b012a190b]⟩,⟨2,0xecb5a5aeab4626bdbe6,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013902]⟩,⟨2,0x131aa73a1cc6ae821900,0x1020010101110,[.raw 2 0x1ff7757 11 0x12d021934012b012a1907]⟩,⟨2,0x2999deae5531d52bf0aa,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1641.length) := [(0x4e6e22928e73e5d5f4e0,13,29),(0x5c32e98373491b43300e,13,52),(0x8fb6e47046e0a126d4be,13,57),(0x1dbb1da912ca7d885c9e,14,55),(0x8e52eda8a012e921a48,16,33),(0x28ee4f2d9364e9daaf1e,16,43),(0x212da5ced5f3af4567e36,16,45),(0xf3aec9d7e02b401afbc2,16,50),(0x133bb9aff83f832307e72,16,55),(0x79497a1a7f2ba02b22e2,16,56),(0xfaa118e6c25c057a35a4,16,57),(0x3a13abf93167d8f7242,18,43),(0x1d15501c3457d6d0b6e0,18,57),(0xb6343bb721303950ed5e,19,46),(0x1842c71624df3ae28bfc,19,55),(0x1146896eebc13d24a7c2,19,57),(0x33d79788c94daa15f81e,20,45),(0x166aa094d329bbdf38290,21,49),(0x1141f116f8fc357e610e,21,52),(0x2bdb1ed4c56b5a7fa2ee,22,45),(0x38907e3827baaef7c4b0,22,47),(0x34ae8f93f2b26a857eae,22,55),(0x16b8a67ffe59e21d49afa,23,39),(0xccf27f0bb519747e44,24,24),(0xbe726e3251c7570aa0e,24,43),(0x14cf74f3db0e4ff554e90,24,51),(0x13be3a6df857341150dc,25,27),(0x3d22e5fd5e34b10c2830,25,29),(0x4aa5161fccac81436c8,25,42),(0x7573f856391061c4346,25,43),(0x657d3a18b0d0a0f03028,26,36),(0xd977ab8d195532a6ce,26,43),(0x1416663af839818acf338,26,45),(0x7443f110b5247f0daa8a,26,51),(0x26c184e5ab236b2dcf6c,28,36),(0x746c28d88fb83ac2d09e,28,51),(0x2004abe0e46635a67cb0,29,32),(0x46cb3309933f74daf116,29,52),(0x20f9c7f0a31b2b5f16dc,30,30),(0x12a83361b62c124b53180,30,36),(0x234b054f5fd9a46ec79c,31,34),(0x35ca8164c61a40e58ec,31,40),(0xaa8e4f1926d812d1a332,31,49),(0xbe2f9419f876bd2d2b34,31,56),(0x92734867894edf7c4a6c,32,44),(0x99e9b43f1f3341daa786,32,46),(0x9cc6bf85083d6a8b2a10,32,54),(0xe96b424daadfc703611e,33,46),(0xe3a773570d75402158a4,33,56),(0x86d258e01fcb5672cda,34,43),(0x100255f072331ad33e58,36,41),(0x2f55eebfb279146d56a,36,42),(0x20ba314d8a9bc5174bfd,38,51),(0xc3dde398a23919dcd0d,38,54),(0x10defb7fc5b43b6f26db,39,40),(0x40543436d4a8b00c0b0c,39,42),(0x40285efd5689e0f9033,40,43),(0x2e0027738bc94e5c841c,40,45),(0x70b7f0256ff627e9de7,40,49),(0x15f8d40462c62ed78afa,40,51),(0x2a050886036cc4093f7,40,52),(0x1dbe1257ec9481472c80,41,54),(0x9c657e7a5f03ffe1cc8,41,57),(0x17258a33f0ec6d87e822,42,45),(0x27c6df7dc643009f61e,42,46),(0x1f0e8c47dc52cd3ce56,43,43),(0x16892bc44341cdfa50ff,43,44),(0x37ef4a53a040199afbcd,43,49),(0x36b79687aaf3adfd301,43,54),(0x50f1f2f51dbcabe55dc,43,56),(0x4509c72ecae6b936a141,43,57)]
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
theorem conclusion : AffineWireTree.Solves t1641 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1641

namespace W113Vega13.C08.N1643
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1643
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1643.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x32439846ce32deafc0,0x110010001112,[.raw 2 0x35f7f57 11 0x138021933012b012a1907]⟩,⟨2,0x31616225a8ac9a3a92,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x450fb1710cf3abd3ac,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x45198b0a4ed609ddd0,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802013302]⟩,⟨2,0x1fd06bc3c899b93516,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0xc1600594ddcb56bf4,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x2511e4525beec17a00,0x110210000111,[.raw 2 0x35f7fd5 12 0x131012f012e022408013302]⟩,⟨2,0x162d8d3180b8bdc384,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13302013502]⟩,⟨2,0x3dd59ebb861321ddc,0x1001100111200,[.raw 2 0x1f5f57f 10 0x133012f012e06013002]⟩,⟨2,0x12a20ce028a04e2b58,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020133012f012e06]⟩,⟨2,0x7f14e207bce109f68,0x1001101211000,[.raw 2 0x1f5dd7f 8 0x133020130022204]⟩,⟨2,0x2b5539824830f57fb0,0x121001010011,[.raw 2 0x377ddf5 14 0x13a012f012c0601390135013306]⟩,⟨2,0x221be2454970472fe4,0x1121001010011,[.raw 2 0x177ddf5 14 0x13a01350133012f012c0a013902]⟩,⟨2,0x2e1cd9d8cf529f058c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e0201350133013106]⟩,⟨2,0x13ec8b883d77123b64,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020133012f012e06]⟩,⟨2,0x68c340b992033524f4,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x4b0a24fc698231358,0x1011011020011,[.raw 2 0x1d75ff5 21 0x53a053905370a330a2f021f0419040d0f11012e02]⟩,⟨2,0x3d138f488e825fa240,0x20110101100,[.raw 2 0x3fd775f 14 0x13902013a01350133012f012c0a]⟩,⟨2,0x17c2f4bfb50b3498e0,0x100100211100,[.raw 2 0x37dfd5f 15 0x12e0219331931192d012b012a190b]⟩,⟨2,0x10f154a2883bef7890,0x101101011002,[.raw 2 0x375dd7f 11 0x13602192d012b012a1907]⟩,⟨2,0x4d9bcc1078147dfbb0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x32ea9bb81d865252c4,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩,⟨2,0x5b7b7d53a278cbcc,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x18e4618874868e8df6,0x110001020011,[.raw 2 0x35fdff5 24 0x13a02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x1644fcdda483f7a76a,0x120001010011,[.raw 2 0x37fddf5 25 0x13a020a3905370533052f05250218021602140212020e1415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1643.length) := [(0x61033aa19e093ca798,1,17),(0x1a313269e18d27ae9c,1,38),(0x4d581b42cfa587d5fc,13,54),(0xd3edbf5f0ca52ba3f8,13,56),(0x10ec90c6a4d8309d484,13,58),(0x3472e5a405ae57d85c,14,14),(0x2688c8ce8e3f000320,14,45),(0x32d0edd27ab0d3ad88,16,18),(0x2b41be8ed129f6dcb0,16,31),(0x36f7f969038b2ddf58,16,33),(0x184503e8d5fd425814,16,43),(0x1a1a1bb1cecb2733960,16,45),(0x2a199702b0400c44f0,16,46),(0xd4c0d62e83e41177d8,16,50),(0x89d99932a3a8469044,16,56),(0x3df65ccd207145a64,17,17),(0x17d412a3479b9bff8,17,50),(0x6b29298dee57c1e74c,18,51),(0x9b163e7a6f231348de,18,58),(0x7509798003fb91fe34,19,46),(0x70e8a4ace455a9a80,19,51),(0x708ee94cfb941dc968,20,25),(0x156d88b0a83a6e0a750,21,49),(0x14d1a2ddbe22d2db00,22,45),(0xb2d908bed5ff5511c,22,49),(0x5433362493e2731970,22,56),(0x456c8d5e8935f155c0,24,58),(0x471200f0e968c943a8,25,25),(0xa12eb6b43fee56338,25,27),(0x2e65bb0dae27435d10,25,29),(0x53d0a152d1c3b22ec,25,42),(0x16d6b51d9f35c20d44,25,43),(0xb22977edb4d0e2ee1c,25,54),(0x176d35b38612b995f28,25,57),(0xb40c51374073338766,27,58),(0x63a0e16ee1f123f0dc,29,49),(0x8433c650bbb2eb5b12,29,58),(0x2529a8174333723c8,30,31),(0x90fac22698a3ec9a04,30,39),(0xb68f865eb3ef3d3a8c,30,50),(0x5bda2cf3d9fe548628,32,46),(0xacefce4695c4f433bc,32,54),(0xd22016f143ccf8dff8,33,46),(0xcd8f1a10b5b32c257c,33,54),(0x10b37288ddfae9daf4,36,38),(0xb0f4f3bd9457b0b4,36,40),(0x186f051749e17b1a8c,36,41),(0x4d39afbda50559784,36,42),(0x280822c740ddb9c373,38,51),(0x1632a721f13d39bb0,40,43),(0x7e442b106dfdf315e,40,54),(0x69d3d0e8790f21654,40,56),(0xd8bf76a33c02ebef4,40,58),(0xf3634c266a47a0eee,41,51),(0xd02c97386cf6eaaf4,41,58),(0xe5e2d60ce60e822e2,42,46),(0xd84250fee2475b080,42,58),(0x13d37ad500dfc01e56,43,44),(0x24fe645d6f07720f2,43,46),(0xd658cf3ba0231a140,43,49),(0xd586a19548aa06454,43,54),(0x2549cdf101da35ea08,43,56),(0x14b225338d67ffba28,43,58),(0x8d19072cb26e13c4af,46,46),(0x240a6658c020e3a27e,53,53),(0x33446d456c382858da8,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1643 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1643

namespace W113Vega13.C08.N1645
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1645
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1645.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x12d06c8101b099d40,0x110010001112,[.raw 2 0x35f7f57 11 0x138021933012b012a1907]⟩,⟨2,0x35ff7c52c13248740,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201330130012f06]⟩,⟨2,0xc2ae61921564c47a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0xd6ab7a44f49db9fe,0x110210000111,[.raw 2 0x35f7fd5 12 0x131012f012e022408013302]⟩,⟨2,0x1c00876db3ca281b0,0x1110010000112,[.raw 2 0x15f7fd7 15 0x13502193b19361933012b012a190b]⟩,⟨2,0x8ffcbab9be401e32,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13302013802]⟩,⟨2,0xc933ed40e94f2ff8,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013502]⟩,⟨2,0xaa7a7fd9c193d1be,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13302013502]⟩,⟨2,0x1cfc68d56d767aa68,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x11fbc88c26849b3b8,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x16ce5f2082f17b5b0,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020133012f012e06]⟩,⟨2,0xbc40b0c68f2c85b8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xc7a0dea1871ed9b0,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩,⟨2,0xe72dffe1471b0128,0x1101101012001,[.raw 2 0x175ddfd 8 0x136020c04013b02]⟩,⟨2,0x1256100275fc28c48,0x20010101110,[.raw 2 0x3ff7757 13 0x13b021934012b012a320c1909]⟩,⟨2,0x12630c648db3b5c8,0x10010102110,[.raw 2 0x3df77d7 8 0x13b020136020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1645.length) := [(0x6c2d3953a00e0d960,1,17),(0x14fea21cdd5410000,13,54),(0x1da82a03d96bc30b8,14,49),(0x12fc8612843d24090,16,17),(0x1de9275571253e430,16,25),(0x9c489678c3f3ca20,16,31),(0x1f77d8b438845f1a0,16,33),(0x1124d1c418bd07368,16,43),(0x596f75f5b2b725168,16,45),(0x405c144970d46330,16,48),(0x7aa0de41eabeea7b0,16,55),(0x1e39fc49044103f60,16,56),(0x513765406ec02ed30,18,51),(0x1fe56347988f822f8,19,46),(0x1bf9d34c2b601610,20,25),(0x20385f9cf8cc77668,20,46),(0x41880650591d1af04,20,59),(0x10fa3cd98c374a710,24,25),(0xcc9decbb61935aa70,24,36),(0x1dae590513ec006ca,24,51),(0x11bdab14587ac9138,24,58),(0x8d98711d9bf1aae28,24,59),(0x575333c49395fa7a0,25,29),(0x54e3303fbd1474350,25,34),(0x783f72599139b4e8,25,43),(0x509585886f6d01b50,25,58),(0x60e3f3ff0045d0fc0,27,36),(0x265710765d1303bc8,27,49),(0xcaf69bf976940ea80,29,36),(0x35d66597e80a53d8,29,38),(0x2c96648d1f79c9fa2,29,44),(0x5a503daf86ba28306,29,46),(0xe84acbec2766c818,29,48),(0xea5a44b8078eaf8b6,29,49),(0x4d8b38aeca84ed4e0,29,55),(0x85275e81d3cd8b230,30,36),(0x352d559be6e8d930,30,55),(0x698480cbcd51ca6e4,30,59),(0x23fb3810dcd03d5d0,31,36),(0x189e1357eb852ccd0,31,49),(0x5b8c898cdcb71f58,31,55),(0x1da09e4162d988340,32,54),(0x21a09de8fab9a6f20,33,46),(0x255ff006038089748,33,54),(0x4df6e8fd0edb900,36,40),(0x148c021f3715230d8,36,41),(0x195a678dcded4f6e,38,51),(0x6bc452e5621f31e4,38,54),(0x4a6540acea3bb758,38,58),(0x7deb4ec14e96694,40,43),(0x4378206a566500d0,40,49),(0x3e321751ba387929,40,51),(0x4a29190bbd086a24,40,54),(0xb9984968d0fcc8e2,40,59),(0x133644e0a291fbe62,41,51),(0x128b4e2bd6f14d9e2,41,59),(0xe47b046e57ec488,43,43),(0x2ae3662749f85941,43,44),(0x26a100953829c0df,43,46),(0x77f395a03a9f6957,43,49),(0xa79f4212a2512154,43,52),(0xc82362b432c96960,43,54),(0x78f3d74d09a37362,43,59),(0x9754631649365e0a8,44,55),(0x348545f1fd3f203cc,45,54),(0x2dcd1da7f00f8c86a,45,56),(0x17988462578c7f362,46,51),(0x234e0d6b47aba1c5c,46,55),(0x9c867abe29c23f898,47,49),(0x5605e06248dfd6990,53,53),(0x258849b27f591f86a,53,56),(0x1553826fdd87fd0ec,56,56),(0x31b51c18573812598,57,58),(0x24933719aee98a656,57,59)]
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
theorem conclusion : AffineWireTree.Solves t1645 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1645

namespace W113Vega13.C08.N1646
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1646
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1646.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x260e331,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802013302]⟩,⟨2,0x2550791,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x68ec472,0x110210000111,[.raw 2 0x35f7fd5 12 0x131012f012e022408013302]⟩,⟨2,0x90db8a,0x110010001112,[.raw 2 0x35f7f57 11 0x138021933012b012a1907]⟩,⟨2,0x1d12324,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201330130012f06]⟩,⟨2,0x2bda8ce,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0xe1121d,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x76b71c1,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0xa7e14bd,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x5680b0,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13302013802]⟩,⟨2,0x362f231,0x1001101211000,[.raw 2 0x1f5dd7f 8 0x133020130022204]⟩,⟨2,0x6826587,0x1101001210001,[.raw 2 0x177ddfd 8 0x13b022304012702]⟩,⟨2,0x1727a3d,0x1101201010011,[.raw 2 0x177ddf5 8 0x13b020104013902]⟩,⟨2,0x405fd14,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13902013b0223020106]⟩,⟨2,0x2f80463,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702013b022304]⟩,⟨2,0xec98e0,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1330130012f06012e02]⟩,⟨2,0x400d104,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩,⟨2,0xd21cb5,0x1020010101110,[.raw 2 0x1ff7757 11 0x12d021934012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1646.length) := [(0x44d9c,0,0),(0x89b2d,0,1),(0x89a9d,0,2),(0x89b3e,0,3),(0x89aa1,0,4),(0x89b6d,0,5),(0x89b87,0,6),(0x89a46,0,7),(0x89a83,0,8),(0x89ac7,0,9),(0x89a84,0,10),(0x89c4e,0,11),(0x89d2b,0,12),(0x44d92,1,1),(0x89b14,1,2),(0x89af7,1,3),(0x89b22,1,4),(0x89ae4,1,5),(0x89aef,1,6),(0x89ae9,1,7),(0x89b04,1,8),(0x89af3,1,9),(0x89b11,1,10),(0x89b0f,1,11),(0x89b18,1,12),(0x2fce5c04,1,16),(0x508ba33,1,34),(0x6dd5ceb1,1,36),(0x2b7913,1,42),(0x364d0e5b,1,44),(0x8b565ae8,1,49),(0x4789ca91,1,50),(0x4ae10b6e,1,58),(0x44dc1,2,2),(0x89ad9,2,3),(0x89b22,2,4),(0x89ae0,2,5),(0x89aea,2,6),(0x89bde,2,7),(0x89b5c,2,8),(0x89b90,2,9),(0x89b58,2,10),(0x899e4,2,11),(0x8996f,2,12),(0x44d9e,3,3),(0x89acb,3,4),(0x89b05,3,5),(0x89afb,3,6),(0x89aa3,3,7),(0x89acd,3,8),(0x89a6f,3,9),(0x89b2f,3,10),(0x89c07,3,11),(0x89bd6,3,12),(0x44d5b,4,4),(0x89b42,4,5),(0x89b80,4,6),(0x89b9b,4,7),(0x89b10,4,8),(0x89bf8,4,9),(0x89acf,4,10),(0x89a3f,4,11),(0x89ad4,4,12),(0x44d75,5,5),(0x89ad4,5,6),(0x89aca,5,7),(0x89add,5,8),(0x89a9a,5,9),(0x89b0f,5,10),(0x89b67,5,11),(0x89b35,5,12),(0x44d6b,6,6),(0x89acb,6,7),(0x89b00,6,8),(0x89ada,6,9),(0x89b03,6,10),(0x89b3b,6,11),(0x89af0,6,12),(0x142fd6d3,6,54),(0x44e3c,7,7),(0x89bd7,7,8),(0x89c5f,7,9),(0x89b49,7,10),(0x8985b,7,11),(0x897d1,7,12),(0x44db3,8,8),(0x89ba0,8,9),(0x89b54,8,10),(0x899ee,8,11),(0x89982,8,12),(0x44e28,9,9),(0x89b33,9,10),(0x89863,9,11),(0x897f4,9,12),(0x44d99,10,10),(0x89abc,10,11),(0x89a9e,10,12),(0x44fed,11,11),(0x8a046,11,12),(0x45067,12,12),(0x897e7a33,12,54),(0x7d7b6c85,12,56),(0x1159d0fc,13,45),(0x9dcc0cb,16,35),(0x4566710,16,43),(0x193de484,16,45),(0xb63024b,16,50),(0xa629fdd,20,45),(0xc3a098f,22,55),(0x2ecc576,23,51),(0x2ee706c,24,29),(0x1ac738bc,24,45),(0xa7b71a3,24,51),(0xd52a9e3,25,29),(0x178ebbf,25,43),(0x7905690,25,49),(0x8266a46,25,56),(0xc78ab68,25,57),(0x25f13f1,26,45),(0x2eda14e,26,51),(0x14228e5,29,45),(0x211ffb85,29,55),(0xcb3e572,31,49),(0xfe04b02,32,51),(0xb653cd0,34,50),(0xa50cd03,34,55),(0x5505a23a,35,36),(0x3cf6463b,35,46),(0x52749371,35,54),(0x30a43a99,35,56),(0x31195b,36,43),(0xbb97d77a,36,55),(0x95bac,38,45),(0x1a0275f1,39,39),(0x4292d42,39,49),(0x96de24e,39,57),(0x482be9,43,43),(0xd67e9e,43,44),(0x8908b8b,43,49),(0x5b7fca4,43,51),(0x6fd99,43,52),(0x10080c1,43,54),(0x2181ac3,43,56),(0x17d7625,43,58),(0x8ee656b,44,51),(0x2ffd0407,46,46),(0x1a930f3c,46,50),(0x18aa2b89,46,51),(0x5241833,47,55),(0x158ab452,48,49),(0x28e7dad3,49,49),(0x2c0e2767,49,55),(0x9ae01bc,50,54),(0x3ca6b20,50,58),(0x14e6cba0,52,52),(0xf89b789,52,57),(0x1ca2ea0d,53,56),(0x24923c1d,54,55),(0xcaee0ef,54,59),(0x289aec36,55,56),(0x17a9a838,55,57),(0x274ccaac,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4e6df,![12,0,-10,6,-4,2,1,-21,-10,-20,-3,36,40]),(0x7609bd,![1,0,2,0,-1,0,-4,-2,0,4,-1,0,1])]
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
theorem conclusion : AffineWireTree.Solves t1646 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1646

namespace W113Vega13.C08.N1647
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1647
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1647.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,53705,0x110210001111,[.raw 2 0x35f7f55 10 0x1360135012706013802]⟩,⟨2,23657,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1380201360130012d06]⟩,⟨2,41700,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013002]⟩,⟨2,51853,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x24f73,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,17187,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133012e06013102]⟩,⟨2,9959,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1330130012f06012e02]⟩,⟨2,89509,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e0201350133013106]⟩,⟨2,0x1dbef,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201330130012f06]⟩,⟨2,0x18e12,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,51383,0x1101201010001,[.raw 2 0x177ddfd 10 0x1380136013506012702]⟩,⟨2,59184,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩,⟨2,0x1dc59,0x1101001210001,[.raw 2 0x177ddfd 12 0x13801360135022308012702]⟩,⟨2,86443,0x10110201110,[.raw 2 0x3dd7f57 12 0x12702013801360135022308]⟩,⟨2,18318,0x1020010101110,[.raw 2 0x1ff7757 11 0x12d021934012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1647.length) := [(4274,0,0),(7724,0,1),(8095,0,2),(7372,0,3),(8501,0,4),(7366,0,5),(7231,0,6),(7528,0,7),(7546,0,8),(7706,0,9),(7476,0,10),(7047,0,11),(7629,0,12),(4371,1,1),(6727,1,2),(7850,1,3),(8419,1,4),(8853,1,5),(9077,1,6),(8502,1,7),(6846,1,8),(6519,1,9),(7354,1,10),(9155,1,11),(6645,1,12),(0x2e89cf,1,36),(0x7241e,1,39),(0x21f929,1,46),(0x291391,1,49),(0xc3389,1,55),(4110,2,2),(7839,2,3),(7600,2,4),(7360,2,5),(7048,2,6),(7412,2,7),(8524,2,8),(8671,2,9),(7812,2,10),(6899,2,11),(8363,2,12),(3988,3,3),(7395,3,4),(7963,3,5),(7947,3,6),(7929,3,7),(7987,3,8),(7946,3,9),(7955,3,10),(7954,3,11),(7934,3,12),(0x18b28,3,43),(0x81794,3,52),(0x29881,3,55),(4388,4,4),(7879,4,5),(7908,4,6),(7743,4,7),(6919,4,8),(6963,4,9),(7265,4,10),(7956,4,11),(7246,4,12),(3548,5,5),(8301,5,6),(7897,5,7),(7736,5,8),(7546,5,9),(9041,5,10),(8396,5,11),(7440,5,12),(4469,6,6),(8369,6,7),(7151,6,8),(6843,6,9),(8121,6,10),(9126,6,11),(7064,6,12),(3873,7,7),(7468,7,8),(7342,7,9),(8119,7,10),(8784,7,11),(7897,7,12),(0x1c991d,7,45),(4289,8,8),(8778,8,9),(7734,8,10),(7199,8,11),(8837,8,12),(4482,9,9),(7744,9,10),(6847,9,11),(8917,9,12),(3434,10,10),(8185,10,11),(8000,10,12),(4467,11,11),(6525,11,12),(4015,12,12),(0x24555a,12,54),(3518,13,43),(33387,13,54),(0x2f5a7,16,35),(63191,16,43),(0xd123d,16,45),(0x23d41,16,50),(0x454f5,17,54),(0x34306,20,45),(0x27de7,20,56),(39725,22,51),(0x1d442,24,29),(0x7ac4b,24,45),(0x41005,24,54),(0x2896f,25,29),(0x5f75b,25,35),(11229,25,43),(0x3884e,25,54),(75741,26,45),(0x31346,27,45),(10331,28,45),(10,29,43),(28700,29,45),(62255,30,45),(0x19a83,30,46),(23972,31,45),(0x40552,31,46),(0x2c892,31,49),(0x3789c,32,54),(18411,34,43),(0x3d008,34,48),(0x1240ab,34,55),(0x4be5f,36,39),(0x12b523,36,49),(46815,36,50),(0x1db9c,36,52),(0x1d1a7b,36,55),(0x649d8,36,56),(0x6bfc8,39,39),(0xcebbf,39,51),(0x3578c,39,55),(0x97f47,39,56),(1580,40,43),(24903,40,54),(2786,43,43),(23721,43,44),(56262,43,49),(32140,43,51),(5821,43,52),(7124,43,54),(0x94b09,45,52),(0x1eafb,46,50),(5144,46,52),(0x19fce1,46,55),(0x14da86,46,56),(0x16a2ef,49,49),(0xdfb7f,49,50),(0x274d9,49,53),(0x25e65a,49,55),(0xa40d3,50,55),(83817,50,56),(0x400a1,51,51),(0x39617,53,55),(0x36824,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1413,![10,8,4,0,-4,-4,-2,-31,-12,-7,-3,30,40]),(66,![7,-40,26,0,-15,-15,-34,-16,27,35,-3,-38,29]),(1111,![3,-20,3,0,-6,38,3,7,-6,-4,-40,3,3])]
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
theorem conclusion : AffineWireTree.Solves t1647 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1647

namespace W113Vega13.C08.N1651
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1651
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1651.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x39f52bf125ab45b2f095a,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0xcc380ba6e7042b450f1a0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x1640de51bfc8c088ef91bc,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133012e06013102]⟩,⟨2,0x46014ba8d671cb24f3b9c,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x77c9a12152c3961cf969c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e0201350133013106]⟩,⟨2,0x11650c048fe277b1ecd476,0x100100121100,[.raw 2 0x37df75f 27 0x12e0205393734322f192d012b3224021f161902150c0d1e065017]⟩,⟨2,0x8379e2114fda25c9120d4,0x1001100111200,[.raw 2 0x1f5f57f 10 0x133012f012e06013002]⟩,⟨2,0x284726636de1c82755d182,0x1101001010021,[.raw 2 0x177ddfd 6 0x13a02012702]⟩,⟨2,0x6d462d497e9c0e1dfca6a,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0xbe09cd3cc11247622978,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02012f02]⟩,⟨2,0x70cba6d3458b6bd5929aa,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x1548b73d9b959a20567fa,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020133012f012e06]⟩,⟨2,0x15ff6ec5e138b6c467d160,0x110210000111,[.raw 2 0x35f7fd5 12 0x131012f012e022408013302]⟩,⟨2,0x6008e61a207afd0711a18,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x7b919dcd3fc46c47e2470,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13302013502]⟩,⟨2,0x41f1177d2a01af1da3e16,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xc93416a65cad6114b2b26,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩,⟨2,0x58e3813604e1857b22198,0x1020010101110,[.raw 2 0x1ff7757 11 0x12d021934012b012a1907]⟩,⟨2,0x36425082e3732c7c64f32,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x2f86ed38a5ef8c91d176a,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1651.length) := [(0x923bf9e602cc4bf5ef06,3,40),(0x1634f687782410101d0864,13,52),(0x2723a5cd4484be6289d562,13,58),(0x1c521c06e4e81377bc7dbe,14,45),(0x114d7603ef9f8706ce564,14,49),(0x27cd273f55e2cef5d2b45c,16,31),(0x98cbd0cef8f4407c3ddac,16,43),(0x7066622583745f0696418a,16,45),(0x33ff5afecdfdc4b20b9724,16,46),(0x39ebbdf6987a06e2c186,16,53),(0x5b7e94490d374d7407464,16,56),(0x39b3bb3dc8c2d202e74cee,16,58),(0x176f0bec2edb934f05da,18,43),(0x156d2f71202517a504b45e,18,45),(0xa9cec06cb72b1e2d890c0,18,51),(0x1b3233f307c090ede5c314,18,56),(0x88f1fe2f046bf5d4f924e,19,46),(0x1f1ab775a7a942a593ae0,19,52),(0x32cf795488629c4c60efde,20,45),(0x1e31301ab7484be226828,20,47),(0x6c42bb9fe612dd07a5c2a,21,49),(0x366bd19965ddc67b1797a,21,55),(0x1c4caba0383ef9e509425e,22,45),(0x5b7e94490d374d7407464,22,52),(0x1c656b89a5c0de535500c8,23,39),(0x118ba5ab99a214ee3048,23,55),(0x326de025ba6a4de21d6,24,42),(0x8e7cae76aba161c3a9cd4,24,47),(0x1463019a18d5bb10e2e9c,24,50),(0x17b351d2eecc0485c1b716,24,51),(0x10e5324b65d02d49bf05c0,25,29),(0x77255deb97b7558ed4a8,25,42),(0x131342f45926720b755b2,25,43),(0x840f007afe8601116914a,25,51),(0x3f9b26b9c30dc3e75f366,25,55),(0x33ea57b1fe43d704c8286,26,43),(0x3f8da173ed7d6f8a008902,27,49),(0x384fbf5bef880a55027892,28,51),(0xaf3ba1f3c3fd0c2dcc6c,28,54),(0x2fb8a7c6d3160c33815ae,29,49),(0x2777efc4d84b4e9607994e,29,52),(0xbe4e85bbeca82dba91d68,30,31),(0x60337d3a9d2d6473d3caa,30,50),(0x3c61c978b6f2a859c0e0,31,31),(0x1b42b1a212bba64fd5a578,31,39),(0x2c3a492ce69116a307d1a,31,43),(0x573c3cd1fc7df559d12c0,31,46),(0x7cda2893cd7b47e29fcb0e,31,49),(0x211a7d1e4b80af1f311854,32,46),(0x39e8b8b959fa1358dec246,32,54),(0x8ca1497e381d52a9c46ac,33,46),(0x124c840e9c3e42b0ce414,36,38),(0x1a2e9e953deb9c458889c,38,55),(0x39880e589f67862915534,39,40),(0xa8b9257ea72283ed4e868,39,42),(0xcd4f6fec1220802e0741,40,43),(0x4b5192af3aa57e1063d15,40,45),(0x3ddb1cc8fa1175ad87a5,40,49),(0x14e4ace56be5c9707717f,40,52),(0xa511afc107c326cba80,41,43),(0x1c40978272b0aa5f688dc,41,52),(0x2d47790059fe5ca1a86a3,42,45),(0x2bbc713d7654ecc772dce,42,46),(0x3c9b9346b3e91bdcdea0,43,43),(0xf6088a06cb921d221ec5d,43,49),(0x7a19aaca78f4fe77b54e,43,54),(0xb6f683c019fedd9d50147,43,58),(0x7b97cd657cdc6cf33976a0,46,50),(0x3a542ef2ab301b3d564580,46,57),(0x4b43a4540e3f9dbe99134,47,47),(0x1e56ffb91bcdee7c88b017,53,53),(0x32f784013e1653aa37486,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1651 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1651

namespace W113Vega13.C08.N1653
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1653
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1653.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x112789fa8f59813fe7b60,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201330130012f06]⟩,⟨2,0x856fc5c7b15f0359a538,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x49603ffd93aec2b991a0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x1d468a899aa2de1a2172,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0x36b33d60cf6debb49ec4,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0x818d3a2ee15b88396772,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x9fe79bfa8fd35ee2bf32,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x11ca5148bf1d79b3b5b88,0x110010002111,[.raw 2 0x35f7fd5 10 0x13b012f012e06013302]⟩,⟨2,0xd47a87791336e4092300,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0xb02e5c208872ef794fb4,0x111021000011,[.raw 2 0x357dff5 25 0x13102193b19391935192e192d012b012664240a1928187d15]⟩,⟨2,0x97881cab5e070f7f2d60,0x1000120111100,[.raw 2 0x1fdf55f 25 0x193b19391935192e192d012b012664240a1928187d15013102]⟩,⟨2,0x2594cb3e120cfe9364e0,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13302013502]⟩,⟨2,0x343337598ecb71d7bb8,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02012f02]⟩,⟨2,0x32856466242392ee2f4e,0x1011011200011,[.raw 2 0x1d75ff5 34 0x323b193a01af374b3319324b2f01962d032b03284b2564233c1d281502de1b012e02]⟩,⟨2,0x8049587c93f7336b175c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x241bda564d8f149d8d00,0x100101111200,[.raw 2 0x37dd57f 13 0x1390130012e012c0209012f02]⟩,⟨2,0x3a72ff282f0b5c2a6672,0x1020010101110,[.raw 2 0x1ff7757 11 0x12d021934012b012a1907]⟩,⟨2,0x9ffdcf98add49573e9fc,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x9e4348bd2400ba36b4c6,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩,⟨2,0xb7a9c2b79c3262cac738,0x101101012001,[.raw 2 0x375ddfd 6 0x13602012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1653.length) := [(0xbb1a8699cce39d0163fc,13,36),(0x384d7ca784851a0b838,13,59),(0x25bf8388c912688b52f6,14,50),(0xa51d5892713fef6b2b52,14,53),(0x18adc53ec98ea16b5dfb4,14,55),(0x245c6051c2f887990f366,14,59),(0xee7f9826998f72ee6254,15,59),(0x2d760db66daf2d834404,16,33),(0x6bb0c63277a76d4fcb20,16,43),(0x399f0f0003fec16684276,16,45),(0x192f0110e3ce59bc11c52,16,48),(0x6cf1268c42567cf2a710c,16,56),(0x4c781cb5f8e5282d6688,17,51),(0x13f58a094b1642f8b39dc,18,46),(0x87d8b4630a472b22e882,18,51),(0x1943239b5ad2f89c30de4,20,24),(0xd34be2465ed1e0806840,20,25),(0x5315334e15296c324bc,20,38),(0x1add3dfd9d1764fed0c50,20,45),(0x2ccb9a478d219f9cfdf2e,20,48),(0x716c73f040ab092c3382,21,55),(0x28301eac3be52547ac5e8,22,59),(0x103aec82bb436100a5a18,24,29),(0x196386df6469b710cc72c,24,36),(0x3a8f897d1928bf9ec7b8,24,43),(0x1aeda6d107fe4b33c8dca,24,51),(0xafc1bdbf42facc7c47c,24,56),(0x6bff3f5ce2352be7ee20,24,58),(0x49405b17cff9a2569010,25,29),(0x126d52e37c0fa765fe6fc,25,36),(0x357971e3a19db8cf5fe8,25,43),(0x791c247869d6bd3e6b62,25,47),(0x32a3542b531729edf48e,25,51),(0x1baff15570dd88ffdb0ea,25,55),(0x1ec6daf81651081d69c86,25,58),(0x153c234f303d468bd1210,26,36),(0x502736ef1c4b53c1578e,27,45),(0x9bbc4ded7ea5df2ea364,29,29),(0x221a798afaaaac92b541c,29,30),(0x3ccc2e37143ebecefe30,29,43),(0xa69ea2c5970ea5457196,29,48),(0x2d7f7a6ca83252f6b0164,30,36),(0x48ef84101946a1224070,31,45),(0xa9a3b7cd94485cb2bd7e,31,56),(0x32057bfbedbbc3a2cb98,32,54),(0x3595421fb07f9da74ab4,33,46),(0x21acac0b546e632262f48,33,59),(0xb490bb0c5e8b44d5b840,34,43),(0x4a845f098b4ac22270f2,36,38),(0xb57a531a0111a846b8d,38,55),(0x4596c3e207ebd903f585,38,56),(0x1aee30314200586bcb37,38,58),(0xfbf2fef8243ba603c7c,38,59),(0x3a13b8eaa5ae5ab5fcbc0,39,58),(0xe9c5a1f6305076f69f2,40,45),(0xeea23c20b298f589a56,40,46),(0x3993325a276f184f9270,40,59),(0x10fb9826091d9787939,41,43),(0x1f4a31619277d4e67564,41,52),(0x2337617d47ad45f5c6fc,41,56),(0x1345c091e7d57089e413,41,58),(0x4e3b3c6ae2df8c3b262e,41,59),(0x5d8e2d4133c4e7187df,43,43),(0x4416e108e205e8aec8f,43,46),(0x8d7f5dfc98d66690afb9,43,51),(0x23e73953e91ad0641317,43,52),(0x85d541a26c557faa1fe7,43,59),(0x61f4c03f73b17ebb3b2df,44,51),(0x3d0c67eb4bb1cfd0585c2,46,57),(0x3046da3e908f7e615ed4b,51,51),(0x1d7bb83ebe45f4c5976d7,53,53),(0x5c19a0f85cfb70268ef69,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1653 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1653

namespace W113Vega13.C08.N1655
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1655
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1655.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x355c1,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0x20f53,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,17249,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13302013502]⟩,⟨2,0x1e13b,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013002]⟩,⟨2,37737,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x36200,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,66503,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,66788,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩,⟨2,91695,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,13849,0x1001010111020,[.raw 2 0x1f7757f 6 0x13c02013202]⟩,⟨2,7734,0x1010010101210,[.raw 2 0x1df7777 10 0x12d02013b0136013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1655.length) := [(5868,0,0),(12679,0,1),(12657,0,2),(11966,0,3),(11749,0,4),(11846,0,5),(11991,0,6),(11974,0,7),(11927,0,8),(11994,0,9),(12007,0,10),(11980,0,11),(11890,0,12),(5895,1,1),(11776,1,2),(11883,1,3),(12666,1,4),(11989,1,5),(11926,1,6),(11931,1,7),(11922,1,8),(11941,1,9),(11882,1,10),(11913,1,11),(12003,1,12),(0x23fea8,1,36),(5717,2,2),(12131,2,3),(12860,2,4),(11571,2,5),(11856,2,6),(12267,2,7),(11930,2,8),(11947,2,9),(12338,2,10),(11963,2,11),(11727,2,12),(5999,3,3),(11837,3,4),(12478,3,5),(12203,3,6),(11916,3,7),(12206,3,8),(12143,3,9),(11851,3,10),(12150,3,11),(12346,3,12),(0x1ed81e,3,35),(0x2731a9,3,36),(0x281b9,3,37),(0x1c6f6e,3,51),(0x42660,3,60),(5818,4,4),(12179,4,5),(12040,4,6),(11733,4,7),(11952,4,8),(11997,4,9),(11694,4,10),(11975,4,11),(12089,4,12),(5802,5,5),(12003,5,6),(12596,5,7),(12169,5,8),(12118,5,9),(12749,5,10),(12152,5,11),(11834,5,12),(6067,6,6),(12233,6,7),(12156,6,8),(12145,6,9),(12270,6,10),(12149,6,11),(12047,6,12),(0x134c97,6,58),(0x4a77e,6,60),(5917,7,7),(12187,7,8),(12154,7,9),(11723,7,10),(12150,7,11),(12420,7,12),(6079,8,8),(12103,8,9),(12182,8,10),(12157,8,11),(12135,8,12),(6070,9,9),(12163,9,10),(12138,9,11),(12118,9,12),(5773,10,10),(12119,10,11),(12489,10,12),(6065,11,11),(12150,11,12),(5992,12,12),(0x1aa3a,13,60),(5952,16,43),(0x7f1ec,16,45),(0x7face,16,46),(99968,19,45),(0x4e783,20,45),(0x73a25,20,46),(23850,21,60),(11122,25,29),(0x63ff1,25,58),(0x5ac38,26,45),(0x92fde,29,46),(0x4e5f8,29,48),(0xe10f7,29,49),(0x403ce,29,58),(84586,29,59),(8477,31,58),(0x3bb4a,33,60),(0x2ab1b,34,43),(0x60d4f,34,45),(0x170c27,34,46),(0x16f3bf,35,54),(0x228401,36,39),(0x30bdc,36,43),(0x1149e4,36,47),(0x21b930,36,48),(0x1aea8d,36,54),(0x19893a,36,55),(0x54443,36,56),(0xa674c,37,56),(0x17adfa,39,52),(107,40,43),(8249,40,54),(8112,40,60),(10578,41,45),(45702,43,49),(96895,43,51),(46543,43,52),(62246,43,53),(20253,43,54),(77081,43,60),(5178,44,47),(0x18fd02,45,53),(0x4ad2f,45,59),(0x1e16d,45,60),(0x3bc82,46,51),(0x92d50,46,52),(7913,46,53),(0x35d76,46,59),(0x186500,47,49),(0x40aeb,47,52),(0x47f14,47,58),(0xc0de9,47,60),(0x3dcb1,48,49),(0x7b60b,49,49),(0x29628,49,58),(0x8e753,50,60),(0x71172,51,54),(0xf2364,51,55),(0x154454,51,56),(0x31d8f,51,59),(0x6bc44,51,60),(0x262e2,52,55),(33293,52,56),(0x6ffb3,52,58),(0x6b49e,52,60),(0x134664,55,58),(0xd49cc,55,59),(0x1be22b,55,60),(0x121468,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(51788,![4,-3,-3,3,0,1,-1,-1,-2,-2,0,2,2]),(659,![2,-4,26,-19,-17,40,8,-29,2,2,-40,-1,24])]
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
theorem conclusion : AffineWireTree.Solves t1655 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1655

namespace W113Vega13.C08.N1658
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1658
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1658.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,39811,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,78507,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,17986,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,18022,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e0201350133013106]⟩,⟨2,0x1d5b4,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201390131012f06]⟩,⟨2,659,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013002]⟩,⟨2,17141,0x110010002111,[.raw 2 0x35f7fd5 6 0x13d02013302]⟩,⟨2,0x1d449,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13b020304013102]⟩,⟨2,65005,0x110010001112,[.raw 2 0x35f7f57 11 0x13d021933012b012a1907]⟩,⟨2,11691,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13302013502]⟩,⟨2,29222,0x110210000111,[.raw 2 0x35f7fd5 12 0x131012f012e022408013302]⟩,⟨2,0x18e98,0x1001021010011,[.raw 2 0x1f7ddf5 13 0x13e02013d013a012e01250209]⟩,⟨2,30164,0x101101012001,[.raw 2 0x375ddfd 6 0x13602012d02]⟩,⟨2,0x24001,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩,⟨2,0x1bcdd,0x10120101100,[.raw 2 0x3ddf75f 10 0x13a02013e0135012c06]⟩,⟨2,17517,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,70768,0x1001010120011,[.raw 2 0x1f777f5 16 0x13e022204013e013c0134012e012d0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1658.length) := [(6593,0,0),(14985,0,1),(14787,0,2),(14589,0,3),(13251,0,4),(14540,0,5),(14433,0,6),(14528,0,7),(14551,0,8),(14518,0,9),(14570,0,10),(14584,0,11),(14607,0,12),(7020,1,1),(14060,1,2),(14198,1,3),(15012,1,4),(14181,1,5),(14176,1,6),(14179,1,7),(14190,1,8),(14203,1,9),(14153,1,10),(14167,1,11),(14190,1,12),(54864,1,55),(0x3b1e4,1,60),(7307,2,2),(14114,2,3),(14804,2,4),(14005,2,5),(14630,2,6),(14193,2,7),(14194,2,8),(14363,2,9),(14031,2,10),(13987,2,11),(13960,2,12),(7140,3,3),(14554,3,4),(14329,3,5),(14330,3,6),(14293,3,7),(14308,3,8),(14327,3,9),(14281,3,10),(14293,3,11),(14314,3,12),(21520,3,43),(6623,4,4),(14569,4,5),(14392,4,6),(14523,4,7),(14488,4,8),(14481,4,9),(14577,4,10),(14549,4,11),(14592,4,12),(7202,5,5),(14185,5,6),(14310,5,7),(14337,5,8),(14270,5,9),(14330,5,10),(14380,5,11),(14389,5,12),(7288,6,6),(14313,6,7),(14320,6,8),(14391,6,9),(14189,6,10),(14133,6,11),(14136,6,12),(7172,7,7),(14299,7,8),(14320,7,9),(14320,7,10),(14326,7,11),(14329,7,12),(7148,8,8),(14305,8,9),(14325,8,10),(14289,8,11),(14292,8,12),(7158,9,9),(14262,9,10),(14240,9,11),(14251,9,12),(7193,10,10),(14422,10,11),(14355,10,12),(7220,11,11),(14373,11,12),(0x1b95b,11,43),(7208,12,12),(4505,12,43),(0x14666b,12,52),(0x744fa,12,62),(0x4d1dc,16,35),(0x765d4,16,45),(0x376ee,16,56),(0x418bd,16,60),(0x1d21c,17,54),(2019,18,62),(75000,20,45),(94669,20,60),(14265,22,61),(41895,22,62),(32829,23,45),(0x26d2a,24,45),(0x1ff4f,24,54),(14982,24,61),(0x21e0d,26,54),(0x289d3,29,44),(0x4b0e0,29,46),(0x1b8bc,29,49),(98945,29,52),(0x539a0,29,62),(29312,31,55),(79046,31,56),(0x41584,32,54),(0x9d89e,34,62),(0x9a5b3,35,54),(0x124828,35,62),(45729,36,43),(82798,36,45),(0x20968,36,49),(0x52401,36,52),(0x133444,36,56),(27181,38,56),(45637,39,55),(936,40,43),(807,43,43),(5594,43,51),(50082,43,52),(28505,43,55),(25753,43,62),(0x2532b,45,47),(0x1a0c65,45,54),(0x9b711,45,55),(0x3ffa2,45,61),(0x5caf5,46,47),(0x6d6b6,46,51),(0x6c968,46,54),(0x2c8be,46,56),(0x4c277,47,52),(0x5e4bf,47,62),(0x80cda,49,55),(0x8085a,49,60),(18982,49,62),(12774,51,61),(0x5d42e,52,53),(0x153156,52,54),(0x7488a,52,55),(0x4f7d5,52,60),(0x15f830,53,61),(0x3f8f5,53,62),(0x76913,54,62),(0xfdbd1,55,62),(0x64a60,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(559,![12,-1,-40,0,12,12,-29,0,-1,-11,12,16,15]),(0x3f48f,![0,0,1,0,0,0,1,-2,-2,0,0,2,2]),(31644,![0,1,-1,0,-2,-1,2,0,4,-2,0,1,2]),(0x1df5e,![2,-1,2,0,0,2,-2,-1,1,-2,-4,0,0]),(22343,![4,1,-2,4,-1,-1,2,1,-1,2,-2,1,-1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1658 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1658

namespace W113Vega13.C08.N1659
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1659
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1659.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1d862,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,45082,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0x2922f,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133012e06013102]⟩,⟨2,0x2803b,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13b020304013102]⟩,⟨2,68475,0x110010002111,[.raw 2 0x35f7fd5 6 0x13d02013302]⟩,⟨2,41998,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13302013502]⟩,⟨2,24470,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013002]⟩,⟨2,0x26ee1,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩,⟨2,5199,0x1021011010011,[.raw 2 0x1f75df5 31 0xa3c053a0f39413405333c2f232d012b2824061f021d2019120d641b013e02]⟩,⟨2,99399,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013e02]⟩,⟨2,57546,0x110100201100,[.raw 2 0x35dff5f 23 0x13e0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,259,0x110100201110,[.raw 2 0x35dff57 15 0x13e01380131061937012b01261907]⟩,⟨2,44791,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1659.length) := [(1040,0,0),(1242,0,1),(1381,0,2),(1960,0,3),(2916,0,4),(1845,0,5),(1555,0,6),(1551,0,7),(1987,0,8),(1670,0,9),(1588,0,10),(1471,0,11),(1726,0,12),(1032,1,1),(1933,1,2),(2040,1,3),(1608,1,4),(1910,1,5),(2061,1,6),(1555,1,7),(2148,1,8),(1958,1,9),(1872,1,10),(1967,1,11),(2074,1,12),(0x25d9e8,1,36),(1218,2,2),(1935,2,3),(1407,2,4),(1658,2,5),(2242,2,6),(1995,2,7),(2260,2,8),(2183,2,9),(1748,2,10),(1139,2,11),(1250,2,12),(827,3,3),(1470,3,4),(1749,3,5),(1823,3,6),(2034,3,7),(1639,3,8),(1814,3,9),(1877,3,10),(1952,3,11),(1769,3,12),(0x1cec5,3,43),(1318,4,4),(1655,4,5),(1333,4,6),(1659,4,7),(1307,4,8),(1450,4,9),(1598,4,10),(1937,4,11),(1834,4,12),(946,5,5),(1732,5,6),(1989,5,7),(1675,5,8),(1729,5,9),(1903,5,10),(2064,5,11),(1956,5,12),(1041,6,6),(2056,6,7),(2006,6,8),(2029,6,9),(1795,6,10),(1542,6,11),(1549,6,12),(439,7,7),(1492,7,8),(1925,7,9),(2130,7,10),(2315,7,11),(2547,7,12),(0xbe465,7,62),(728,8,8),(1919,8,9),(1932,8,10),(2135,8,11),(2063,8,12),(986,9,9),(1818,9,10),(1601,9,11),(1602,9,12),(956,10,10),(1885,10,11),(1765,10,12),(1105,11,11),(2004,11,12),(876,12,12),(37706,12,43),(0x2d4eb7,12,46),(13596,13,43),(34310,13,54),(0x2be69,16,35),(48944,16,43),(0x291bd,20,57),(38241,20,61),(15459,24,43),(0x66be3,24,45),(0x6c99b,24,55),(0x58aee,24,62),(0x44ba5,25,29),(0x2f46d,25,51),(0xc49e5,25,54),(0x2c1c0,25,55),(0x5051e,25,62),(0x39eb4,29,46),(0x1de6d,29,52),(67851,31,55),(0x102e52,36,39),(36429,36,43),(0x204ffa,36,45),(0x2088be,36,46),(0x67342,36,48),(0xdf7f9,36,49),(0x1736e7,36,52),(0x35a94,36,54),(0x4cf13,36,61),(0xc54fe,36,62),(39084,38,56),(3555,43,43),(3713,43,45),(15827,43,51),(75459,43,52),(0x1874e,43,55),(0x49d76,45,45),(0x37fdf,45,47),(0x223ec5,45,53),(0xdd29e,45,54),(0x432659,45,55),(0x82867,45,56),(0xa2854,45,61),(0x12f8f7,45,62),(0xe6081,46,47),(0x128076,46,51),(0x100881,46,54),(0x4825d,46,56),(0x1f2755,46,62),(0x4045b,47,49),(0x11e51a,47,52),(0x10e587,49,52),(0x1f9cf4,51,53),(0x1152da,51,54),(0x123775,51,55),(0xd9a5c,51,61),(0x1cc100,52,55),(0x2f6134,52,61),(0x178e14,52,62),(0x3baa4,53,56),(0x1397c4,53,61),(0x8d5fb,54,57),(0xe95e2,55,56),(0x6e473,55,57),(0x58320,56,57),(0x1135a4,56,61),(97464,57,62),(0x3080e,59,61),(63163,60,61),(0x842d4,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(106,![7,-2,-31,0,12,12,-16,-11,-16,-15,8,40,35]),(20082,![0,2,-2,-1,-1,0,2,1,4,-4,1,0,0]),(11966,![40,24,9,-27,-25,-12,-9,25,-28,-7,-2,11,-10]),(1306,![8,-5,0,0,-2,5,0,-40,-27,-4,12,35,38]),(950,![15,-40,-9,0,8,9,-11,9,-24,-4,9,-13,-8])]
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
theorem conclusion : AffineWireTree.Solves t1659 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1659

namespace W113Vega13.C08.N1660
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1660
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1660.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x168a768f395e58,0x110012001111,[.raw 2 0x35f7f55 8 0x130020304013d02]⟩,⟨2,0x58efb7ec22a14,0x2110010001111,[.raw 2 0x35f7f55 8 0x135020304013d02]⟩,⟨2,0xeecee4e77f9ec,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0x1f9af211324c00,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x58a883f40fe00,0x100100111200,[.raw 2 0x37df57f 15 0x12e020139013701340130022f020b]⟩,⟨2,0x361e38b4782f80,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133012e06013102]⟩,⟨2,0x15e812a265d800,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13d020130020304]⟩,⟨2,0x353a0f6d288980,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13b020304013102]⟩,⟨2,0xc7051a61f69a8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x155ce576571e80,0x1101001210011,[.raw 2 0x177ddf5 14 0x13d01360135022302010a013a02]⟩,⟨2,0x73b6ac3290480,0x1101201010011,[.raw 2 0x177ddf5 12 0x13d01360135020108013a02]⟩,⟨2,0xf4c0c421dfb6,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩,⟨2,0x133a60e937dcd6,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2c524aeeaf0200,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13a02013d01360135022302010a]⟩,⟨2,0x1d839840cc974,0x101201011001,[.raw 2 0x377dd7d 10 0x13602013d0135012706]⟩,⟨2,0x3e8c0c4007000,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1660.length) := [(0xd4f8fe7e968520,3,13),(0x48fba12caad108,3,18),(0x296a7c31b6440,3,43),(0x7e6c352c884810,13,45),(0x89c42f5ff4637a,14,45),(0x249b20d4e8d280,14,46),(0x169b05362992c00,16,35),(0x147978d6424dc0,16,43),(0x425c4ff5d52800,16,48),(0x35163a7297d180,16,52),(0xc722cf9443aa00,16,56),(0x4e7805514c000,16,60),(0x239435c203a5fc,17,45),(0xba40ca5b0f5160,17,54),(0x9dfe1411cd480,18,45),(0x97770dc7940f0,18,46),(0x55abdcd5b17c00,18,56),(0x4b1c3b4d06ae10,19,46),(0x8016c59d265440,20,56),(0x227965bf491400,24,35),(0x3b518c15de980,24,43),(0x14ff33f4ea6dfd4,24,45),(0x1e429e3c447100,24,60),(0x224157eba0f400,25,29),(0x4bea844244a00,25,43),(0x60d08239c51c40,25,49),(0x48537413390490,25,54),(0x4350b6c6d797e8,26,54),(0x3c5843897b5780,29,46),(0x45e5bc45f22ec0,29,49),(0x6d30c5a8aa3280,29,52),(0x4c3f9b6e7ecd00,29,61),(0x9217ba26877500,30,56),(0xd3acb00f167840,31,49),(0x746fcd7dc0c40,31,56),(0x4827e5a63a5a24,32,54),(0x465188422d7780,34,52),(0x452c6483f1e880,35,46),(0xf9adada6b50918,35,51),(0x1124417ea5b3c00,35,55),(0x32011b445ebce8,35,61),(0x94eb78bffe480,36,43),(0x4f701291877e00,36,48),(0x2bbe95b154ee40,36,49),(0x47dd049bceb700,36,50),(0x514b0d92e11e0,39,39),(0x18f7a9c4f04c80,39,52),(0xaf2ab74abf65e0,39,58),(0x1c0758d82ee0,40,43),(0x18b8b8d605ee0,43,43),(0x3334d34396900,43,44),(0x3dfba2f2e7cc9,43,45),(0x1f099927cb1680,43,49),(0x2318b34369e920,43,51),(0x2150875387680,43,52),(0x200be43a7a8d5d,44,51),(0xabab6ba75a9cd,44,54),(0x196c32b00838e3,44,61),(0x4c536804d0efa6,45,51),(0x195f68cad6f14,45,54),(0x3d19605c3e5342,45,57),(0x7fa0848d7347b8,46,50),(0x6044a7b0a981c8,46,60),(0x6e953dae3dc6c0,46,61),(0x15fb521e5f88d20,49,49),(0x94694e8932e260,51,56),(0x10c502f1af9140,52,52),(0x217792bd65a3680,52,58),(0x4b5d53e135b00,53,53),(0x7fd9ba42b1d64e,54,56),(0x9aed2574ece4c0,55,56),(0x96875900859540,55,59),(0x169ec52f5812dc0,55,61),(0x9926ab956b1380,56,60),(0x1656feacec1b580,58,58),(0x5035d0be581dc0,59,61)]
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
theorem conclusion : AffineWireTree.Solves t1660 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1660

namespace W113Vega13.C08.N1661
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1661
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1661.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3c3c12a7aa0838a48f66c,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0x4a220db45322411073cf4,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0xd9a9025168938056dd78,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x4ecb20a80a9f06e29fbbc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x52b5d6495adbb15058e5c,0x110210000111,[.raw 2 0x35f7fd5 25 0x283928351432142e012b14275024121b081802106915013302]⟩,⟨2,0x7b560fc30f3a2421cfb38,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x448ab53996dd2515082c,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x7646d56b972c4309f3648,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x95e1b045f17d902381c0,0x1011011020011,[.raw 2 0x1d75ff5 38 0x4a634193304a62f02932d0b2b012604a6240a210a1f01e6190a15780d03c20606d21b012e02]⟩,⟨2,0x10ce08df250cfcd291b8c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x30ce94a09b2506011e4,0x1001100111200,[.raw 2 0x1f5f57f 10 0x133012f012e06013002]⟩,⟨2,0x1cf57a8cad914f823aed8,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f02012e020604]⟩,⟨2,0x14764e72df17027e21350,0x1001011210001,[.raw 2 0x1f75dfd 19 0x1937012b01261907013901330132012e012d0a]⟩,⟨2,0x3ed4f37045b91ceace7c0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x34f4ca688fb030a821244,0x1001201111000,[.raw 2 0x1f7d57f 25 0x13302283928351432142e012b14275024121b081802106915]⟩,⟨2,0x210b915610fc4f5ed79b4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x80ec38e8b903a2dcef54,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1661.length) := [(0x12116262c840daa2142bc,3,40),(0xc9bee28d0754f19a5678,13,31),(0x6bddb6d673330483a7af8,13,45),(0x9b36d53a95e1a002c3a40,13,54),(0x6da9e7199f57f06f906f4,13,56),(0x15107da4129d838fce674c,13,57),(0x4508669e267c6ca02c284,15,45),(0x1cb33236db7b1a15bcac0,16,33),(0x14306721d58ccea370c6a,16,43),(0x7a6cc378141e2f5091cd8,16,46),(0x1055fa2f4133a431d9344,16,56),(0x14db5bd38128ee04adce4,17,46),(0x6e25c5fc78d2ffedb6168,17,56),(0x3184e17da91d13af3c55c,18,51),(0x4ff2202b45cdfdd5df5d8,18,52),(0x8bd038db0abb7e6c6e0fc,18,54),(0x1d7fb984d78d8baf3b57c4,18,56),(0xc00f3c9797fc593af9b5c,19,52),(0x70026a4fb78c89e2d4cb0,21,36),(0x161bafe615c9a005416e4,21,55),(0x4dc60e2a11edcb68b706,23,43),(0x5c81f41064b7bd8831b9c,23,55),(0x5e391c09893acabcf4d0,24,24),(0x57c960b8348a14ebf51c4,24,39),(0x6a97420e5716483c7c058,25,29),(0x4a60988d7d45206fd7bcc,25,51),(0x15e4a1bcf00fb89bc092a0,26,36),(0x1e78dc3dab16c0b91f9428,26,45),(0xbf0036b626bd2c8a79df0,26,57),(0xf6eda2c5d39be6e93a150,27,36),(0x7bf9847dc7570db6e7414,27,55),(0x3a9ca43cb9556bfc4e708,28,36),(0x8c2bc93ed9e17bf2cb248,29,30),(0x935434b91dc0f1bb2d72,29,43),(0x94463dfafcaf4b9e0cd60,29,46),(0x2341dc4d0ab69c9153e378,30,36),(0x3e0dc700c37b8a550ba4,30,39),(0x15cb3031da723462f6614,30,43),(0x7345850130e732a1ac3c,30,50),(0x5aca12846d423543f94c8,31,45),(0xadfb9ea9640dd2fab938,31,48),(0x73cd8bbbcd5ea4c9556f4,31,53),(0xf2a58027f619ed3c30c8,32,32),(0x31158841f2d2d751a6fb4,32,52),(0x1282367af6b3720a2499f8,33,36),(0x8d0dda2fc25210f9e66e0,33,45),(0x483fe069c647e2fe6f790,33,52),(0x8c82f72dbb886f328f100,33,53),(0x172f32c0a8fe622f7c131c,33,57),(0x239ae7a2842304c7d1720,36,38),(0x645a49d061ce7fef3908,36,42),(0x48b00854fbe76044efbd6,36,43),(0x12c97f93eb03bdd792590,38,39),(0xbfa7a11b06a43a6f1bc6,38,50),(0xd7742727db039fa6e00,38,57),(0x391e1d9b182cad31993d5a,39,39),(0x172e219356ce3f94a816,40,43),(0xd24697758945abaac1e8,40,45),(0x175065c60bf70d71470d0,40,51),(0x199b207a9ddd618f716cc,40,57),(0x8044aaa03543ba489c2,41,43),(0x1edd47bb5d76d953bf810,41,45),(0x5437a70c5fd52dfe4966,41,54),(0xbca889b68fec9f991e40,41,57),(0xfdbe4e88eaa6d4962734,42,45),(0xf08a544bf2e684bd244a,42,55),(0x20960a78894774df664be,42,57),(0x339812f5b4a55c044dc4,43,43),(0x11ec5660acaab6b6da1f0,43,44),(0x2e4e6fb4bb3fb082fc38b,43,51),(0x1455549a276b5630fa3c2,43,55),(0x39c4971066111a1ef27d3,43,57),(0x1396cbde6adcb270f31790,46,56),(0xe62a3dd5944ab1eef7dd4,53,53),(0x106a79cc680c5a41bcbc42,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1661 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1661

namespace W113Vega13.C08.N1663
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1663
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1663.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2e550be21e698140ea,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x3a36e7b80e69804dac,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0x24dd196b403e014a6a,0x110210000111,[.raw 2 0x35f7fd5 12 0x131012f012e022408013302]⟩,⟨2,0x29149fc51ce6191baa,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x1fce2c548afa7904d6,0x100101111200,[.raw 2 0x37dd57f 8 0x12e020604012f02]⟩,⟨2,0xf4a0227de18dd5286,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x202c39768a34e1ba48,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x2bf13f9ac3574bc6ae,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x2c5e0b2b40d464d766,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x57b49cd4a7590fc78,0x1001201111000,[.raw 2 0x1f7d57f 12 0x133020131012f012e022408]⟩,⟨2,0xac566856ba07fa9c0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013002]⟩,⟨2,0x2d70c86b95b0406d8e,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩,⟨2,0x1d1d83659c4e5ffbd8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2f3fae1876ee3a27a0,0x1001210111000,[.raw 2 0x1f7757f 16 0x13901380133012f012e02240c013202]⟩,⟨2,0x1669f69989090d104c,0x1020010101110,[.raw 2 0x1ff7757 11 0x12d021934012b012a1907]⟩,⟨2,0x1f5adf057070dbc060,0x1001010210011,[.raw 2 0x1f77df5 19 0x1939012b012a1907013801330132012e012d0a]⟩,⟨2,0xbf10b68e909a3244a,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x18a7dd3d2015080e70,0x1010010102110,[.raw 2 0x1df77d7 6 0x12d02013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1663.length) := [(0x33ffc4ba7adf032e1c,3,43),(0x416303897126d412eba,12,54),(0x96ed02d2d4fd69e4ee,13,45),(0x266d3597c407680566,13,54),(0x1a009c323ed91d4dee,14,45),(0x31cad50afa2a51ecde,15,45),(0x33c0bd5c6598fcd54,16,43),(0x1c60852fc2c9214177e,16,45),(0x88fe4bcff09b547b10,16,46),(0x658bc7adc02666c658,17,45),(0x950415c02c90e44c66,17,46),(0xa9133844a5a281190,18,43),(0x236f27ac3c3c4bed7e,18,46),(0x97a3b1590bf786aad0,18,57),(0x240cb863643a4357d4,19,36),(0x51379dcb2bda6a550c,19,57),(0x4484753804c5c2d356,20,46),(0x474e34e97fe0d8c7d2,21,56),(0x2684ba44d2d9573cca,22,45),(0x276478162631b93ab8,23,57),(0x88aa96516f3366aa5e,24,39),(0x412eff0c4b023e1160,24,56),(0x58f946c5d201ea5ac4,25,36),(0x60545d62ca7274a7c8,25,47),(0x7bd33f081ab9230b94,26,36),(0x39630f5daecbe00fe6,26,45),(0x3999c63e25172c66d4,29,29),(0x24a889d611a0c9b7cc,29,39),(0x880e48e1b6541ab28,29,43),(0xb5538acd299e508bfa,29,46),(0x1182c9cb6b390df507a,29,48),(0x4b86f6513f06552706,29,52),(0x3beb5d666f9e668854,29,57),(0x190d0a866785e7180d4,31,36),(0x3886fb1d0c3391048,31,52),(0x5d6ad3cc535909e5ce,31,56),(0x65c20eab7e481a876a,31,57),(0x4d48d7b61fc6049eda,32,46),(0xe7ecd5784b036cd6f0,33,36),(0x32fee5dd9a24814d50,34,43),(0x38982f1a8369c4cad7a,35,54),(0x3daf223c10eb24b4ee,36,39),(0x4c74af9568649477da,36,43),(0x13f106eee656b2cb87e,36,51),(0x1753391ac57a4583624,36,55),(0xa5c9229f179abe73ea,36,57),(0x17cf2a618d9fa3c6929,39,39),(0x64c6e942c0c3b9b0d7,39,52),(0x1f1c616e3f0a77529d8,39,56),(0x74f05c51cc4cf89,43,43),(0xb000cb780b492be00,43,44),(0x194d0ebbb5188260bf,43,45),(0x837beeac60892c7b6,43,46),(0x3b1bab284ea3591c5,43,52),(0x2bc86fb2e28683e413,43,56),(0x236468e5b055e9a5e9,43,57),(0x15a639628821e5bc31d,46,50),(0x254e34e5646b5213943,46,51),(0x8637534ee204a9187,46,53),(0x8522e0aa35283fde51,47,56),(0x2e7a27343c3df55d755,47,57),(0xb5dbc37dadda05a96e,49,52),(0x1a2bb272d38f71bc8b,50,52),(0xd28218c82d5190d878,50,53),(0x365061813753debe50,50,57),(0x26479cf5546b9328c1e,51,51),(0xb534d827ef5d2a54e,51,55),(0x14e2144d3e5b59882c,51,57),(0x1bbec6197916617ae09,52,54),(0x15de54f3e6d88420d8e,53,53),(0x2415af790a27be49eb0,53,54),(0x9fb58d06e072cbd324,54,56),(0x793f6db964954acedf,55,57),(0x43a56b8eab4b664133,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1663 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1663

namespace W113Vega13.C08.N1666
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1666
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1666.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x5d4a3d3b1b0f3c2c6f4a6,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x9529834faf7b142906d82,0x110210000111,[.raw 2 0x35f7fd5 12 0x131012f012e022408013302]⟩,⟨2,0x39609ae14dc79ef9b5e2e,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0x67172d3980a0c5597101c,0x110101020001,[.raw 2 0x35ddffd 20 0x13b01380133012f012e02240c013a012f012e06]⟩,⟨2,0xcbea8eec0064d26161f0,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x77ccaecd90d75664938fa,0x120101010001,[.raw 2 0x37dddfd 20 0x13b01380133012f012e02240c012f012d012c06]⟩,⟨2,0xbf8e8a28163faf31bd20c,0x120001010011,[.raw 2 0x37fddf5 33 0x13b0202f739643832343233642d0b280926642201aa186e16028414640c088119]⟩,⟨2,0x579b036c48f7c043a2ae,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013002]⟩,⟨2,0x739f375ed4aba3cc4691a,0x121001010011,[.raw 2 0x377ddf5 20 0x13b012f012c0601380133012f012e012d02240c]⟩,⟨2,0x76b36e077bf5cb9a7e0be,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x6f3a56bc9c683d25b236,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020133012f012e06]⟩,⟨2,0x457b6d43eabb5587c4ec2,0x1001100111200,[.raw 2 0x1f5f57f 10 0x133012f012e06013002]⟩,⟨2,0x6be6f4cc299d42b4f1dc6,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x44d6a0cc950abe8b9161c,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020133012f012e06]⟩,⟨2,0x226987f8c8a5c07fe99f2,0x100100211100,[.raw 2 0x37dfd5f 32 0x12e0202933b1939323802ac373233322d012b022909280a1664156e1404d819]⟩,⟨2,0x295f9a11a5f33ec72e4d6,0x110101000201,[.raw 2 0x35ddffd 10 0x13902013a012f012e06]⟩,⟨2,0x3d47fd855fd6d433bf5f2,0x110001010012,[.raw 2 0x35fddf7 18 0x13b02013801370133022f022e022402030e]⟩,⟨2,0x4a85e073714e92925a5f0,0x100200111100,[.raw 2 0x37ff55f 12 0x12e0201330131012f022408]⟩,⟨2,0x2404ab97ac2fbe1b9ea5e,0x110110001102,[.raw 2 0x35d7f5f 22 0x138012f012e022402030a013b01370133012f012e0a]⟩,⟨2,0x7001b21f962b6532449d6,0x1001001210011,[.raw 2 0x1f7ddf5 44 0x13b01370133012f012e0a01e13906873805a32e7d2d042b092803c2272820281e01821828160284100aad19]⟩,⟨2,0x6e7f0db4a780fcb96581e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x441243f76a99f0cef8212,0x10110201110,[.raw 2 0x3dd7f57 18 0x12702013b013801370133012f022e020c0e]⟩,⟨2,0x39b1e7b9abbf21213b754,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x5d693a32a067d149d9aba,0x101101011002,[.raw 2 0x375dd7f 11 0x13602192d012b012a1907]⟩,⟨2,0x16143f674cc678b305dcc,0x1001010111210,[.raw 2 0x1f77577 10 0x13a012f012e06013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1666.length) := [(0x54222da84e2fdc5c6756c,3,40),(0xd87d9122bc819a359406,3,43),(0x19c4ab9c7260164f53d816,13,54),(0x221f44e840ea561ed97098,13,59),(0x8d9aa6d82a8b7a2b11088,14,14),(0x40ae56f6e67c19940625a,14,59),(0x10675bc6bd7521567c6ade,15,46),(0xaf345479b62e6c9b3b4b0,16,31),(0x1b0becefe47b1f4273e52,16,43),(0x7d70c8cfd5dac72a06508,16,45),(0x164a27dd6e84de4c00608,16,46),(0x8c46f1c5d578a9a606706,16,53),(0x796bfa55f11a4ffb3119c,17,17),(0x1aa2fcfad43ca0af23780,17,18),(0x133b382786a0bacb8c900,17,19),(0x86d5297df0c3f217c990c,17,46),(0x14911583a1c44185da97cc,17,54),(0x75cc4fbab5fcddd0485e8,18,18),(0x327b2aa7932f331bd7e5c,18,53),(0x112f6efe736b59cf61124,18,54),(0x37c08255f828a22b05109a,18,59),(0x2475590e9e71c780e4dd2,19,51),(0x2a95a8b2d026d5cba656e,19,59),(0x16a08677b6d18c4dcfb93c,20,56),(0x23f5392780fbfac2a2e00,21,55),(0x1910dd4bbdc9ab47708664,21,56),(0x9f9198229b28505b51b48,22,45),(0x77c7f94fc61844b74d9a4,25,25),(0x4277dc5524244d47a2a68,25,29),(0x70e0b07aa3008fb3153c,26,45),(0x151098b44253c0f63318d6,26,53),(0x17e2b99acee41f02809a76,26,55),(0x17e9f9602593f884b760f6,27,55),(0x75927c8be8b2b0770075c,27,56),(0xfeece7fb3f67199c4def0,27,59),(0x42d9938a2cafd16f55f1c,29,30),(0x2caca7506e1c36e27804a,30,39),(0x846feb3588fc72156b734,30,50),(0x86a7bc9c324ab26deac26,30,57),(0x7cb1bb68391875c5c848c,31,31),(0x4ff4fca7ea3aec8fe5e4,31,53),(0x107a2458c29fd14837b4e,31,56),(0x1ae098958f27aaed1e96c8,31,59),(0x212be520dada407e643a4,33,53),(0x975f82798da513cee69f8,36,38),(0x1fd8bea269bcc1b51cf2,36,42),(0x625fb94356b1e93ccd8e8,36,43),(0xc5bcc9d01053123f1a0f,38,55),(0x33beae978311d06b2b460,38,56),(0x1dd2d01347026e1f68951,40,45),(0xaa25c966f9c7195a3f49,41,51),(0xa89bf8970fdf6576f77b,41,56),(0x1e5ef9662edc5f2bf72b6,41,57),(0x30074fac4919815be0609,42,45),(0xe4debf1e46e2a2d9569c,42,46),(0x481a4a91b4f27e332449,42,51),(0x3b6cc8f02aceb174c9441,42,59),(0x2c401c7c165c63023a1c,43,43),(0x43f9fc73e4558de555714,43,46),(0x1c063ef0f55a721539d3f,43,51),(0x1afd31e58b2143f0d0731,43,53),(0x20895e88869cda215f4a4,43,54),(0x7f2a9c6bb713e7c928a4,43,55),(0xbea9065e6e1c633e710dc,43,56),(0x53703b5b2951c6c225d97,43,58),(0x53187e05c293b5bf5d0cc,43,59),(0x2865be9f5d0a0f0a3e5974,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1666 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1666

namespace W113Vega13.C08.N1671
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1671
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1671.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x4dcf31a5702353e08,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x4c0dc0bf6103aaa1c,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0x11b62b7f582b8a55c,0x100100211100,[.raw 2 0x37dfd5f 30 0x12e021939323802ac37323302c52d012b022909286e1d0a16641504d817]⟩,⟨2,0x5e81a216866987950,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0xc0edc094c4c98074,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0xfbd57d4504284644,0x100100121100,[.raw 2 0x37df75f 30 0x12e02323f193e0f395a34412f412d022b0a1f141d2a1904151e0d018c19]⟩,⟨2,0x19167e3e1ea34ac74,0x100100111200,[.raw 2 0x37df57f 15 0x12e02013e013701340130022f020b]⟩,⟨2,0x1947e69987358d728,0x100200111100,[.raw 2 0x37ff55f 25 0x12e020a3f053805370a330a2f052d0a24021f061d020d0f15]⟩,⟨2,0x5dc4675bf2ca2d0a8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x29a60ec1d7d6feee0,0x110210000111,[.raw 2 0x35f7fd5 23 0x283f28351431142e012b1427101d0a1b02104113013302]⟩,⟨2,0x19b3612958a394c0c,0x200100111110,[.raw 2 0x3fdf557 10 0x12e0201040138020c04]⟩,⟨2,0xb89190e102b9cb4e4,0x1000120111100,[.raw 2 0x1fdf55f 26 0x2d3f323e2d3d2d3c022b021f141916180210140f01c315013102]⟩,⟨2,0x361365d4667769134,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013002]⟩,⟨2,0x84fad5e6d86ac830,0x1001201111000,[.raw 2 0x1f7d57f 23 0x13302283f28351431142e012b1427101d0a1b02104113]⟩,⟨2,0x9548d73721ba4f9c,0x1011211000001,[.raw 2 0x1d75ffd 14 0x1380133012f022408012e020104]⟩,⟨2,0x41d7ac52d41333b1c,0x1000210101100,[.raw 2 0x1ff775f 23 0x13f0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x166a84f4d6e3c5724,0x1020010101110,[.raw 2 0x1ff7757 21 0x12d0219391938022b012801261e1d0a140a116411]⟩,⟨2,0x4a9871e099f02a64c,0x1010020101110,[.raw 2 0x1dff757 23 0x12d020a3f053805360530052e041d02190218020d0a13]⟩,⟨2,0x22e0732d26e1c8d24,0x111021010001,[.raw 2 0x357ddfd 13 0x1931012b01261907013f020104]⟩,⟨2,0x1292d9fe17e56d5b8,0x110210000101,[.raw 2 0x35f7fdd 32 0x503f283c2d3955382835282f282e022b201d021b021814100182190133020104]⟩,⟨2,0xf5e4beceee991590,0x110010200101,[.raw 2 0x35f7fdd 17 0x1938192e192d012b012a190b0133020104]⟩,⟨2,0x8d81a29887650c44,0x111001210001,[.raw 2 0x357ddfd 40 0x3c23903c23801af33212b042a0b2821261cc22302de2204ec1d281c6e166e1110b41b013f020104]⟩,⟨2,0x3422d3772a3e3bb64,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x764e1b0011404070,0x1001010200111,[.raw 2 0x1f77fd5 14 0x137012f012e0601340224022306]⟩,⟨2,0x244ec0ae04484d7c8,0x1001010111210,[.raw 2 0x1f77577 10 0x13a012f012e06013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1671.length) := [(0x13632d3c85c276ebc,1,42),(0x847363b74138e6c08,3,40),(0x2f4edb2d61a3c1a6c,14,45),(0x17479edf5033f325a4,14,49),(0x32587e0aa6223684,15,45),(0x445c67a061e10530c,15,46),(0x62e2f42c50421804,16,43),(0x9faa6db5595b5054c,17,46),(0x3c7c595cbfa24cb50,18,54),(0x5429f946472763a48,19,46),(0x4771c3aeaf5328658,19,54),(0x5a2ad9c0dc30e9530,20,25),(0x7b95370f4c3886778,21,29),(0x117f80e7609ac265d4,21,56),(0x1439de14f517afb598,21,63),(0x768ef763a920b0b1a,23,63),(0x2be7d4cc3e9e1de70,24,29),(0x4ccece00862c85a4c,24,55),(0x1ce5e804e1e15fa1e2,24,63),(0x292ed491cb77ca70,25,29),(0x1aed0ed022306da6d0,25,51),(0xe8c2a269058de7fa,25,63),(0x14f052990e9faf6678,26,45),(0xc5e195c79d28e59a,26,63),(0xf546bfea0f2016a24,27,56),(0x12290fecccfec9588,29,29),(0xe1cfed10e248fdf18,29,32),(0x336921f9d8ec738e8,29,52),(0x1d1e645c77dde9b80c,29,60),(0x106414add05201bc,30,43),(0x829474c25f148de0c,30,56),(0x99324a530b48b68c0,30,57),(0x136c1a094d96ac5004,30,63),(0x8a0786fcce2ae8e28,31,45),(0x295f8aadd319b92f0,31,56),(0x1c5779130a20cce28,31,57),(0xcd5f57eb5b403030c,32,44),(0x3993adba4927b7d2c,32,54),(0x18676183eb5ca4ee38,32,63),(0xdd5ba7f59e3a36dd0,33,53),(0x3d6b9a6de6365f960,33,54),(0x2be873c6533a3e1e4,33,61),(0x7e9441186564c720,35,38),(0x173cb746a9cf2b1e0,36,43),(0x5dd06e1d6bddcc756,38,45),(0x1a2bfe02972bbe88a,38,63),(0x451c934f5125cf7e7e,39,39),(0x11a79d0749dbb426c,39,43),(0x24ec4b78eda73220,40,43),(0x131103a17b17783ce,40,46),(0x2b1efccf4954952,40,52),(0x2895f786784e63d2,41,43),(0xf0657afc4cc25b7c,41,54),(0x260ac8234aa597c6e,42,45),(0x1eeb10e58ac7be166,42,46),(0xba2e9d59d62cd2fe,42,55),(0x2a549063a4c2c911,42,63),(0x261a0b13e172512c,43,43),(0x43a4cf2217bd881c2,43,44),(0x53da9284ba2512942,43,45),(0x1cfaac65464f42914,43,49),(0x19a426e614751a55a,43,56),(0x8c1fbca7e115634a,43,58),(0x384989b6981013613,43,63),(0x37d5dc25a1ff5264b6,44,51),(0x743a6a8b68f1ffe3e,51,51),(0x186defa80a37f7a350,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1671 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1671

namespace W113Vega13.C08.N1672
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1672.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x98932df60735d670,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x13d23078483bfa7a,0x100100111200,[.raw 2 0x37df57f 15 0x12e02013e013701340130022f020b]⟩,⟨2,0xd94d6c89e7239722,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0x50a2ccd3306258ca,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x5940a71426fa8ada,0x110210000111,[.raw 2 0x35f7fd5 12 0x131012f012e022408013302]⟩,⟨2,0x5ccfddbdc3a27754,0x100100211100,[.raw 2 0x37dfd5f 30 0x12e021939323802ac37323302c52d012b022909286e1d0a16641504d817]⟩,⟨2,0x47979bfe76f4b46,0x100200111100,[.raw 2 0x37ff55f 12 0x12e0201370134012f022408]⟩,⟨2,0x74ecb1f913203f56,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x88d0d75243bcfcba,0x1000120111100,[.raw 2 0x1fdf55f 37 0x1e13e01c83d4b3c019638323501af2e01af2d072b022802de24501901a01805a319013102]⟩,⟨2,0xa24702707ae95d94,0x120101010011,[.raw 2 0x37dddf5 16 0x13f02240401380133012f012e012d0a]⟩,⟨2,0x177834841451a2a,0x121001010011,[.raw 2 0x377ddf5 16 0x13f0201380133012f012e012d02240c]⟩,⟨2,0x6c52d2f6eef320fa,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xf5a7ed3adb013eb2,0x1020110101100,[.raw 2 0x1fd775f 16 0x1380133012f012e012d02240c013f02]⟩,⟨2,0x3736203baca911c4,0x1001201111000,[.raw 2 0x1f7d57f 12 0x133020131012f012e022408]⟩,⟨2,0x2ab1a8f6c0632824,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x5227e2352c37d2f8,0x1001010111210,[.raw 2 0x1f77577 10 0x13a012f012e06013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1672.length) := [(0x8856324064e7f544,13,45),(0x1fe51663c8e5a9d44,13,54),(0x3c126cae342ff9f2,16,43),(0xc6c8ac83820ae4e2,16,45),(0x135bf159cf00f734e,16,46),(0x19e3338d0e8cb91b0,16,57),(0x1111e81f047032782,18,45),(0x2bfcd91ef46ed5f4c,18,46),(0x1fe51663c8e5a9d44,18,54),(0xe3a6b3c34fb0b6c4,19,54),(0xb3b756d738869300,20,46),(0xc9a3fd839ac4390,20,56),(0x1c282a352ac9b473e,21,55),(0xb0ed0b7b545d527c,21,56),(0xfab7ea15b810e314,22,36),(0x13d223e3c9c8f1282,22,56),(0x44a912e0fe1279da,23,55),(0xdb63f8bb855e8f02,23,56),(0x76a93b5b2c2de3ac,24,45),(0x16ecc390a0a5f59d6,24,46),(0x48fb5372d579c8ec,26,36),(0x4876d66753c19166a,26,45),(0x15818e167b8936de,28,56),(0x12e7f24dcba68e0,29,29),(0xba64b9a48c694344,29,39),(0x8befece0b9ba9da,29,43),(0x1ebd7e8eac1605d06,29,49),(0xb03090cdba0a7c0c,29,60),(0xe295df862b4943a,30,39),(0x1043fc373dcbf69b0,30,57),(0xa7b98f4649cc2056,31,45),(0x18293386a15770e6,31,46),(0x8cd91461421bcea2,31,52),(0x684d93fb8a57696a,31,56),(0x5bd90a1985fbe298,32,54),(0x1b7b77e45eefc599a,33,46),(0xdb1903c2a17b18d8,35,54),(0x648eb5b3b4b44adec,35,61),(0x73d607473d922130,36,43),(0x7346e2424a9d341ae,36,62),(0x23f86d0fbff8ff784,39,39),(0x2f80a4d89a94fe135,39,51),(0x1313e452f7ed7be2e,39,52),(0x139dfc59b39446a47,39,56),(0x3d94f488c2f11f2d5,39,60),(0x5e878aff52d0416d,40,45),(0xc3a96b93bbe52b8,40,46),(0xa41c1fc0d764faf,40,55),(0x6e9bafeb8da8c04,41,45),(0x5d23df28fd42d4a5,42,45),(0x5967b3813caa5b7a,42,46),(0xf096f1921115016,42,56),(0x7926b4d47924092,43,43),(0x58ed3c4cd4c52998,43,44),(0x2c3a91a2d5c14f22,43,45),(0x3c45cfe1245feaab,43,49),(0x6640179d0e11ff64,43,51),(0xd21ecff6fc9830a,43,55),(0x6b4223c410793981,43,56),(0x1978a4e8105a6241,43,58),(0x101f3cd4015db45cf,44,57),(0x80fb149f0d3ebd5f3,45,61),(0x2ceed37951271446b,48,49),(0x19ad4e544835e1a00,48,61),(0x73631e78dfdf3edf,50,56),(0x62f3a53d88df86c3f,51,51),(0x3fc7a25ebf39a5bad,51,59),(0xd82b29785d0a4fe9,53,53),(0x38e0d7124dee9070b,53,54),(0x4bda5a568cff59c,55,55),(0x7f59c8dd37b2898f,55,56),(0x18df65cb4acb0055c,55,59),(0x14544319cea9952df,56,57),(0x8d43e230a32104f3,57,59),(0x1468e905672b1d0c1,57,61),(0x3deb509620677a651,61,63)]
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
theorem conclusion : AffineWireTree.Solves t1672 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1672

namespace W113Vega13.C08.N1673
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1673
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1673.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x172b0bb50c9d637b0038aa,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0135013306013102]⟩,⟨2,0x3d227d5d0866ca59fae1ba,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x3fba903144fd49c5ed148c,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0x381b6def8aa744688c1196,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0xddbfe920911c294a7b296,0x112010000111,[.raw 2 0x35f7fd5 10 0x131012f012e06013302]⟩,⟨2,0xdfedf8792781fdae867334,0x110210000111,[.raw 2 0x35f7fd5 17 0x193e193d193c1932012b012a320d013302]⟩,⟨2,0x4a64db0671a8d1203c903c,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133012e06013102]⟩,⟨2,0xbc82cc8b704ec4381d3dc,0x1001210111000,[.raw 2 0x1f7757f 29 0x283e0f3d053a14383c330f2e0f2d012b28240619121804104119013202]⟩,⟨2,0x28f4f1b12ccde1ee053ae4,0x1001010111002,[.raw 2 0x1f7757f 27 0x193e233b193a19380a3514330a2e282d032b02180c124117013202]⟩,⟨2,0x1f3b19ea0ccc321e9ed234,0x100100121100,[.raw 2 0x37df75f 37 0x12e02643a7d3902c534193302c52f01af2d062b012602ac240a210a1f019619460d03f41b]⟩,⟨2,0x8750bac828c4ef94a28182,0x100100111200,[.raw 2 0x37df57f 10 0x12e02013a0139012f06]⟩,⟨2,0x8c9c3d8915ec2488489916,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e0201370135013406]⟩,⟨2,0x4013d793381dbd58c80d3c,0x100100211100,[.raw 2 0x37dfd5f 30 0x12e02193e1939193802ac37323302c52d012b01290a286e1d6e1504d817]⟩,⟨2,0x457d9e6ec81ddc09d3c228,0x1001010111210,[.raw 2 0x1f77577 10 0x13a012f012e06013902]⟩,⟨2,0x12d8418bbba15229ed0888,0x1001210111010,[.raw 2 0x1f77577 29 0x2d3e143d1e3a2833142e012b322406190a180a14021328014619013902]⟩,⟨2,0x48eed31fc3269ec9002d4c,0x1001201111000,[.raw 2 0x1f7d57f 17 0x13302193e193d193c1932012b012a320d]⟩,⟨2,0x48d0641bf1348ec7afff2c,0x1001010110012,[.raw 2 0x1f775f7 26 0x1963e01962d062b01290a1a3c193c183c1302c5110139020304]⟩,⟨2,0x34878acf02f2a3abbcaf16,0x112011000001,[.raw 2 0x35f5ffd 12 0x138020133012f012e020108]⟩,⟨2,0x43fab9916b141cc8711b30,0x1021011010011,[.raw 2 0x1f75df5 45 0x643a7d3902c534193302c52f01af2d062b012602ac240a210a1f019619460d03f41b013e01390133012e012d0a]⟩,⟨2,0x26fc3b6dd8b1d431e37914,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x14e966a5c49cdf78d679fa,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x4ae3ea77b87f32012f0e9e,0x1020010101110,[.raw 2 0x1ff7757 21 0x12d0219391938022b012801261e1d0a140a116411]⟩,⟨2,0x51f006443f6839a25a3024,0x121101010001,[.raw 2 0x375ddfd 21 0x19391938022b012801261e1d0a140a116411012d02]⟩,⟨2,0x2014312124b5c653b91778,0x110101000112,[.raw 2 0x35ddfd7 27 0x13202193e233b193a19380a3514330a2e282d032b02180c124117]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1673.length) := [(0x144f4a571e03d2a291d4e4,1,40),(0xa6d0311cc33ebc0e1f734,1,41),(0x310e37a6c542ae24659f3a,3,40),(0x5b8798c6edfbb6fa34200,13,43),(0x104e59c9f648d7027a259e4,13,54),(0x96637a858f92cf500e383c,13,62),(0x176f1405abc0b1413319db6,14,53),(0x6c14dc7c0337ae8f1c3962,14,61),(0xfb5ca69d310ea7b7cd27fc,15,45),(0x19a876588982b1c7d3eacec,15,46),(0x143661400e84357510f788,16,43),(0x15dba19b7a9e9d7b73a9280,16,61),(0x3e32245561bbe9fabccaa0,17,17),(0x108e6336014c48ebb60b9e4,17,46),(0x164a357599dbe925e0db9dc,17,51),(0x7d7dcd0ed4d3de3c4184e,18,43),(0x5eca7606e3d6f1718cb6d0,18,54),(0x65c2a30677c2a4746f0f2,19,43),(0x174bfd75ef6a5d1cfe97e2,19,52),(0x68b15c05be2cebf1c4962e,19,54),(0xb005170d273d20e6fd9fe0,20,25),(0x1e272535e24dad93de0650,20,30),(0x56542607472e2b65dc2bc4,20,55),(0x7fe5b80105114dc164625e,20,56),(0xc96d2a87408c1131074480,20,60),(0x39935288fabfc7eb5c70ea,21,62),(0xf3b7f3e5aafe9fe3c4e6b0,22,36),(0x5a5d2f9578ac437b35754,23,55),(0xfb0d88175f00d4ba5e43bc,24,55),(0x7dd0cfefb6f9d706664f44,24,57),(0x3748afa3f7cc1b4f8e1d70,25,29),(0x1841cad9f2c888e121f38,25,43),(0x688b43af247fbe991234d6,25,47),(0x26953338644048432b91d84,26,45),(0x1d52f8756dc25b3e85f4a6,26,53),(0xcdb0e7e6b7afdbb1c74c4a,26,62),(0xbe6a6412df2e95b23a0e8,27,36),(0x26dea0f5da1c3e8ef19366,27,55),(0x7ca0119c01c7d98f56706e,27,56),(0x11ed2e23d7dbfcf68478f4c,27,62),(0x15df73c1b9c27cc9325518,28,36),(0x402eee3faa117dcc275180,29,29),(0x56aeb6de4eb9d57bb6934e,30,39),(0x32a693b5c9b6632cbdf7c98,30,57),(0xfff00d40127b88e9b11550,31,36),(0x11fa5ecedd6aacbeebd38,31,45),(0x14ce3c6ea373cfc137780c4,31,56),(0x1406d4329f443f5b43e686a,31,62),(0x36cd0f2e946df6b7d2ad9c,33,53),(0x1ec0f4e07639e12f53329ec,33,61),(0x581c9befa5b5d9adb1ffc,35,43),(0xcba4ffe7034d8b614480,36,42),(0x53c73365d38c2f7fab541a,36,43),(0x6b5588df8caa6960aacd8,38,45),(0xc62b179037ceb0a8532494,38,51),(0x302bf17e5309ba589da23e,38,57),(0x85256c1905215f408e928e,38,62),(0x49f1aff86a98bb42606436c,39,60),(0x4f141e683e282efc35ec5,40,43),(0x711a8dc47150ef13cc982a,40,45),(0x12b23c149ccc10469d84ae,41,51),(0x13e49eff7e41e9177b004b,41,62),(0x1e113debe9040fc94c2682,42,45),(0x1995288f173b68ad50e055,42,60),(0x22c7cbbcd45d9867a8546,43,43),(0x68a60122608790ac6ea071,43,44),(0x30d2005afab5e9e0ed680d,43,56),(0x1688481c636ebe26a45ed9,43,62)]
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
theorem conclusion : AffineWireTree.Solves t1673 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1673

namespace W113Vega13.C08.N1674
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1674
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1674.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 35 → CachedRows.Data := ![⟨2,0x32f77b3a554b7a97a2676,0x1000110121100,[.raw 2 0x1fd775f 16 0x13c0135013306013d01350134020108]⟩,⟨2,0xc13c464482c71248e876,0x110110001112,[.raw 2 0x35d7f57 14 0x1360135012706013d0135013306]⟩,⟨2,0x1654ea991950ad029d120,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0x1eaae6a1459ee5e26b64c,0x1110010000112,[.raw 2 0x15f7fd7 25 0x135023c3d1e361933012b1e2702210a1f02170c140c125a15]⟩,⟨2,0x7fc3c2be51554651507d6,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x568e0b37a0da6dc0142e0,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e0201350133013106]⟩,⟨2,0x35881b8d87d7cde220b66,0x1020110101100,[.raw 2 0x1fd775f 22 0x1380133012f012e012d02240c013d01350134020108]⟩,⟨2,0x19c47cd7eb384a17e9500,0x110210000111,[.raw 2 0x35f7fd5 12 0x131012f012e022408013302]⟩,⟨2,0x5f8677acf51c5165f9e10,0x1001100111200,[.raw 2 0x1f5f57f 10 0x133012f012e06013002]⟩,⟨2,0x17a29c88468b0fee189e,0x211011000011,[.raw 2 0x3d75ff5 10 0x1310201350133012e06]⟩,⟨2,0x21898d38e7fec95dae876,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13302013502]⟩,⟨2,0xadb4b9067df7296be86a,0x1101111002,[.raw 2 0x3f5d57f 25 0x3c3d1e361933012b1e2702210a1f02170c140c125a15013502]⟩,⟨2,0x656a7bccd9c5a9fc9f20,0x100100211100,[.raw 2 0x37dfd5f 32 0x12e02193d193919380390371933192f03a92d01290e2801961d018215068717]⟩,⟨2,0x21621fe21584440d8d10c,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x297c417f08374a2e451f0,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020133012f012e06]⟩,⟨2,0xab9e1e362e436c4b77fe,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020133012f012e06]⟩,⟨2,0x2fd2d8a6e837bfd97d3b4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0135013306013102]⟩,⟨2,0x3ed58dec6fc834706152,0x1001010121110,[.raw 2 0x1f77757 16 0x13a012f012e06013d01350134022408]⟩,⟨2,0x2d2b3898ed401721a21dc,0x100200111100,[.raw 2 0x37ff55f 12 0x12e0201330131012f022408]⟩,⟨2,0x828ad6b26181ea3b183a8,0x120101010001,[.raw 2 0x37dddfd 16 0x13d01350134022408012f012d012c06]⟩,⟨2,0x15385096539a1bba9d000,0x121001010001,[.raw 2 0x377ddfd 27 0x13d0135013406192d322404210219021702150e140410020f4113]⟩,⟨2,0x7d03394180d8b63d689fc,0x121001010011,[.raw 2 0x377ddf5 22 0x13d0135013402010801380133012f012e012d02240c]⟩,⟨2,0x5e8963781d0b12feb5c6,0x110201010001,[.raw 2 0x35fddfd 14 0x13d01350134022408013b020104]⟩,⟨2,0x10bd1fc93c78737dce29c,0x110201010011,[.raw 2 0x35fddf5 14 0x13d01350134022402010a013b02]⟩,⟨2,0x270c6a6b6636ef9c5d48,0x110101020001,[.raw 2 0x35ddffd 16 0x13d01350134022408013a012f012e06]⟩,⟨2,0x2fee0eaf7a672779623e4,0x10110201110,[.raw 2 0x3dd7f57 12 0x12702013d02350133012c08]⟩,⟨2,0x5c01a6a2666856b586d66,0x20110101110,[.raw 2 0x3fd7757 12 0x12702013d02350134013308]⟩,⟨2,0x1a510f0f601d39fbdc5a8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x7dce1ea2c5ab18f9277dc,0x1001001210001,[.raw 2 0x1f7ddfd 32 0x13d01350133067d317d2e052b361e021d021c021b041a32143610020f028917]⟩,⟨2,0x38bc8faded81198157b8,0x1001001210011,[.raw 2 0x1f7ddf5 37 0x13d01350133020108193c323b193901af387d2e012b0128642714200a163c100a0f02ac19]⟩,⟨2,0x2594a2ce7a98357c83086,0x1001001110012,[.raw 2 0x1f7d5f7 20 0x13d013501330201080138012f012e022402030a]⟩,⟨2,0x14e0d60d3f065b769d410,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xc6cbb5b3736ed2e7d98,0x1001010111210,[.raw 2 0x1f77577 10 0x13a012f012e06013902]⟩,⟨2,0x400e0be41b88efc36568,0x1001012111010,[.raw 2 0x1f77577 6 0x13a02013902]⟩,⟨2,0x6f43d3ef18488649adf0,0x101101011012,[.raw 2 0x375dd77 22 0x136020104013d013801350133012f012e012d022410]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1674.length) := [(0x5e9da7ae4bc4a832ac04,13,43),(0x25c18ae9c5f6fbba0ffb58,13,54),(0x66b69b6da609d727ec7f4,14,14),(0x90d7d22ed5fd4b64e028a,14,53),(0x88c53d4614695b18e21e,14,54),(0x12f9f4bb10fa3610a36e8a,14,58),(0x3b3975c159ad0c3fc4d44,15,46),(0xd0da23de4f60d7021100,16,43),(0x881d4798119b1eeb5b4b4,16,45),(0x1615054b31efeb40888e52,16,46),(0xc251d40c4a3b942b38b5a,17,46),(0x1225677e7e4e954743bc4,18,43),(0x1684536bf7e03e0437499c,18,51),(0x165199c1de591f2e499dee,18,54),(0x56158644e8c52d3fa110c,19,46),(0x2bea6e109f248a351650e,19,54),(0x48b086787224394b4ccb2,20,46),(0x6569d45ac1cf8f7f00304,21,54),(0x28ee41c52001d083d8d4a,21,55),(0x39f2e532136cf634c3ec6,21,56),(0x41c80325e56cc45689310,23,61),(0x12a83fbacd7b8e19f3c0,24,45),(0x132e870705a2a50dfd9a7e,24,61),(0x6f24204e0e1d16261da10,25,61),(0x140bf0c421da7900d8418c,26,45),(0x30fb6dcaf0af30eefcafc,26,53),(0x74691d2fcace08b96a9a2,27,61),(0x7aacf6fc28c7f7a9494f0,29,29),(0x18abe4bc6784c62ab61c,29,30),(0x310666637d89f454cbd44,29,49),(0x4690e312eea60e8e8f29c,29,61),(0x19f05180599b102dda02ba,31,45),(0xc4b72ff7c529b75dd3016,31,56),(0xe2faaec73142fdcf56262,31,57),(0x26852172e1001aa494ffb8,32,36),(0x18d25bbbddf3b04f217608,32,54),(0x1fd3fc4b33beb8da36dba,33,53),(0x876ab55567f3e8b35924,36,38),(0x3ea2ed21ba937619f0216,36,43),(0x4f4f4402e1c01ec70b29,38,56),(0x2212724564414368222bed,39,60),(0x4d637b74879301b097465,40,45),(0x135fe5abec21a098112fe,41,45),(0xb1920dfda07585fcd787,41,52),(0xe22420921197c722860b,41,61),(0x295e02876691a43be6618,42,45),(0x18e2d63dd34300b890883,42,46),(0x1898944b9827c557e4e9e,42,61),(0x28ed5b07aacd1cd78218,43,43),(0x2c9dccef529cf8f85312b,43,46),(0x2ac9be78374a199b662bd,43,51),(0x1534dfdaea4eca65f7dc,43,52),(0x275dab131b9c5d75a2175,43,53),(0x181bbde122135c2f697d8,43,54),(0x5a1c892b2a4183b2aec7e,43,56),(0x432fe8038ab5c27cacf84,43,58),(0x332816279c460bc628609d,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1674 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1674

namespace W113Vega13.C08.N1675
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1675
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1675.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x641f1938e13cffb7f49520,0x110201010011,[.raw 2 0x35fddf5 31 0x143c053a0a340f300f2e0f2d012b50240220021e121d0419020d411b013b02]⟩,⟨2,0x7f267d9115ba16de61a91c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x95cda4af8632b6ce3371b0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x209a74c5a81b02d0587574,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020133012f012e06]⟩,⟨2,0x91ce8d773fe05c8b135b9c,0x1001011210001,[.raw 2 0x1f75dfd 15 0x1937012b01261907013c012e012706]⟩,⟨2,0x2cd4d078ecd9e54d7f88e0,0x200100111100,[.raw 2 0x3fdf55f 19 0x12e020a3c053b05380537021f0210060d190f]⟩,⟨2,0x28d6e834898730b2fa40c8,0x110101011002,[.raw 2 0x35ddd7f 30 0x4b3c32384b34062b012801fa241e200a1f01fa0301e1130137012f012e06]⟩,⟨2,0x76cfb34df42d66c28c4424,0x1001010111210,[.raw 2 0x1f77577 10 0x13a012f012e06013902]⟩,⟨2,0x1a2d22b51341fa5c658d10,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020133012f012e06]⟩,⟨2,0xa265ed1c4afdcd4565cbfc,0x1121001010001,[.raw 2 0x177ddfd 11 0x193c012b01261907012702]⟩,⟨2,0x3bbb03e1b4993564a32e38,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0x141de19e3c1b7eeb11511b0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x134868d220829248ba11c0,0x110101000201,[.raw 2 0x35ddffd 10 0x13902013a012f012e06]⟩,⟨2,0xf5969e42751b21a3c059a0,0x100200111100,[.raw 2 0x37ff55f 12 0x12e0201330131012f022408]⟩,⟨2,0xf38ad218c0c5364b3eb68,0x110210000111,[.raw 2 0x35f7fd5 12 0x131012f012e022408013302]⟩,⟨2,0x1a7a6f3d17571a1a561628,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013502]⟩,⟨2,0x6c5063d27cb69037015750,0x120101010011,[.raw 2 0x37dddf5 39 0x143c053a0a340f300f2e0f2d012b50240220021e121d0419020d411b01380133012f012e012d0a]⟩,⟨2,0xaa30a307124431c34fd50,0x10110201110,[.raw 2 0x3dd7f57 15 0x12702193c1937192e012b0126190b]⟩,⟨2,0x473a90a4b666836490c188,0x1101001210001,[.raw 2 0x177ddfd 15 0x193c1937192e012b0126190b012702]⟩,⟨2,0x4b1017677c1acc37d46560,0x121101010001,[.raw 2 0x375ddfd 30 0x193c0196394b38322f062b0528062601aa1d1e1c2818141104bf17012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1675.length) := [(0x28997dfbabf11051ad3b78,3,40),(0x180212998d177077871288,13,43),(0x28359538327c8df0f9a4a7c,13,54),(0x31e10847d9f7a32f1d21c90,13,60),(0x9826b19554e13326154d1c,14,45),(0x186492d16c3b401a639704,15,46),(0x56a04f00d2b3762e25ebf0,16,33),(0x147c3508b826bb4a0e89cc,16,43),(0x23e79602d10f386ee462d8,16,47),(0x5f2a14d9e7b92c969a8e64,16,53),(0x8fefd7e9716d7e6d415c2,17,43),(0x848f08828b14ea50d3506c,17,46),(0x331e1f41576d4f61f7aa4f0,17,60),(0x3a2b1b6997f85a80fb47b0,18,43),(0xe8f894319c74d41cdd460,18,46),(0x210916d5a2afa1788ead80c,18,51),(0x48372eafb263f5dd2a688,18,58),(0xe23336f969b6f14f089088,18,60),(0x60ec9d79ec30728d049968,19,51),(0x1c5adc9f04904fc79ca510,21,25),(0xfb87dbe9a9c039c3844184,21,55),(0x19c7ecbf997ddc48e589af8,21,56),(0x1158ca8c824604691387370,22,36),(0x10635746420d9a8f13b956c,22,45),(0xabfaebb39d1f88ff15e0d8,22,58),(0x92765e316a8b3a8d2306f8,24,24),(0x389f04f3fece5de713be50,24,25),(0x172213f64714d0bb42e9c,24,43),(0x81678ece3f1b097e5421bc,24,45),(0x1704067e827c77adb3f218,25,25),(0x2902b0ede587fca29c5a78,25,27),(0xdd8bd618a3af9d2cc2f360,25,29),(0x1edb42bca823fcbf989ba4,25,43),(0x9db2bfc00a9b74246dd5d0,25,55),(0x23c6cc3405be6db1abcc,26,43),(0x4d285a497ce7ac9edc5c1c,26,53),(0x1c12dce4e05557bc0850928,26,60),(0x34fb0dc4000debae3f4976c,27,56),(0x1f7b9f1c25c5b80db198478,28,36),(0x17c514805241aea66f870e0,28,51),(0x20cbe6e242cd98fbc156d8,29,29),(0x26c0315dc23dadb424e74,29,41),(0x7bb55ef07c579e8618e498,30,31),(0x449d5973797eebf4c2f290,30,57),(0x1301e8945b20930291ed10,31,31),(0x11cf2a62e81b07601c371c,31,43),(0x65fd8b38b5e9292b6f7104,31,45),(0xc8b3b125a39f946770a250,31,48),(0x3a6e0268b18b827a4f4e24,31,56),(0xa03823eac50fb392a54dec,32,54),(0x191385eeec316085f7e34f8,33,46),(0xc61b5c7c1f57e9c1d0703c,33,60),(0x225905114fda75673ab70c,36,38),(0x241122986eebb85b171444,36,42),(0x42611ce23da72edb581d44,38,46),(0x92c8b2d2ac0eb895cb766,38,54),(0x3630b01052449618748602,38,55),(0x3657ea9c69b58451e587c4,38,59),(0x44e878848129371eb92cae,38,60),(0x1007fd0b9e789251cfc84c,39,41),(0x445de5007cfd93232d127,40,43),(0x65c0e58fa6dcd9ca27f81c,40,45),(0x20aa9b43e3c91fc2fc8db4,40,52),(0x261901965f6a82dbad4fcc,41,52),(0x3dd42d80994a33d49a2a08,42,45),(0x168c8fa156032086e6edfc,42,46),(0x4d3f6ae0bb8bcea5b52,42,56),(0x8f1887aa36076b551a8f1,43,46),(0x2cf0e86564d7df9f8f8c53,43,53),(0x4a4483b4726bb64c698915,43,56),(0x2ac136e8a1f95b0cc8e64c,43,58),(0x39e2f650acf177f18d9724a,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1675 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1675

namespace W113Vega13.C08.N1676
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1676
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1676.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x25f32,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x2187a,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133012e06013102]⟩,⟨2,0x2ace6,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,5525,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020133012f012e06]⟩,⟨2,5147,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,99421,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,10351,0x200100111110,[.raw 2 0x3fdf557 12 0x12e02010401380135013306]⟩,⟨2,2780,0x1002100111110,[.raw 2 0x1fdf557 12 0x133012f012e020108013802]⟩,⟨2,3890,0x1200100111110,[.raw 2 0x1fdf557 12 0x1350133012e020108013802]⟩,⟨2,21892,0x1021011010011,[.raw 2 0x1f75df5 42 0x193902c534193302c52f01af2d062b012602ac240a210a1f019619460d01c80603f41b013a012d012c06]⟩,⟨2,3510,0x100100211110,[.raw 2 0x37dfd57 21 0x12e0201041e3a1e381e331e2d01280c190a15370f]⟩,⟨2,0x18c6b,0x1001011210001,[.raw 2 0x1f75dfd 17 0x1937012b01261907013a012d012c020108]⟩,⟨2,20635,0x1001011210011,[.raw 2 0x1f75df5 27 0x1290521051e0a1a2019051705150511050d6913013a012d012c06]⟩,⟨2,77964,0x110100201100,[.raw 2 0x35dff5f 27 0x13a012d012c0601290521051e0a1a2019051705150511050d6913]⟩,⟨2,19182,0x110100201110,[.raw 2 0x35dff57 17 0x13a012d012c0201081937012b01261907]⟩,⟨2,45663,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1bf0c,0x121101010001,[.raw 2 0x375ddfd 26 0x1963a19387d361933062b05280b2601aa1d321504bf13012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1676.length) := [(15038,0,0),(28679,0,1),(28597,0,2),(28615,0,3),(30085,0,4),(28753,0,5),(28761,0,6),(28707,0,7),(28612,0,8),(28760,0,9),(28549,0,10),(28502,0,11),(28727,0,12),(14548,1,1),(29081,1,2),(29057,1,3),(28662,1,4),(29030,1,5),(29031,1,6),(29053,1,7),(29063,1,8),(29008,1,9),(29068,1,10),(29105,1,11),(29026,1,12),(0x18f063,1,13),(62630,1,19),(0x439b7,1,25),(0x3115f,1,30),(62037,1,36),(7628,1,38),(0x4afa63,1,46),(0x23f138,1,51),(14561,2,2),(29114,2,3),(28584,2,4),(29050,2,5),(29034,2,6),(29102,2,7),(29143,2,8),(29063,2,9),(29108,2,10),(29091,2,11),(29040,2,12),(14549,3,3),(28648,3,4),(29044,3,5),(29036,3,6),(29064,3,7),(29101,3,8),(29047,3,9),(29110,3,10),(29127,3,11),(29068,3,12),(5344,3,18),(0x1b794,3,43),(0x1c5a5a,3,51),(0x1a15f9,3,53),(0x26c47,3,54),(15081,4,4),(28740,4,5),(28754,4,6),(28546,4,7),(28577,4,8),(28717,4,9),(28576,4,10),(28677,4,11),(28758,4,12),(14498,5,5),(29034,5,6),(29050,5,7),(29027,5,8),(29041,5,9),(29064,5,10),(29073,5,11),(29046,5,12),(14531,6,6),(28980,6,7),(28949,6,8),(28999,6,9),(29060,6,10),(29099,6,11),(29136,6,12),(0x535d1,6,51),(0xfc0d8,6,58),(14669,7,7),(29319,7,8),(29101,7,9),(28976,7,10),(28683,7,11),(28704,7,12),(14675,8,8),(29148,8,9),(29035,8,10),(28736,8,11),(28723,8,12),(0x13208a,8,45),(14516,9,9),(29013,9,10),(28928,9,11),(28897,9,12),(14591,10,10),(29283,10,11),(29200,10,12),(14846,11,11),(29603,11,12),(14747,12,12),(859,12,43),(0x493f6,12,46),(0x240538,12,51),(0x27987,12,58),(9759,13,43),(0x391bf,13,54),(0xb811f,13,58),(0x2dccd,14,45),(60507,15,45),(7910,15,54),(61402,16,43),(0xd3bce,16,45),(0x5fd8e,16,46),(0x2e7b0,17,45),(0x2c3e0,17,46),(0x2484a,17,54),(0x232e3,18,45),(0x19aeb,22,45),(32644,23,54),(2270,24,36),(0x4eebb,24,45),(0x23163,24,46),(0x28deb,24,55),(19603,24,56),(0x372c0,24,58),(29117,25,43),(87344,25,51),(80198,25,54),(0x1e73b,25,55),(0x27244,26,54),(8164,27,46),(10619,30,46),(0x350c7,32,54),(8929,34,43),(20576,34,48),(0x1622c4,34,52),(0x38b25,35,35),(0x13cb90,36,39),(0x101154,36,44),(0x1f787,36,46),(0x7eab4,36,49),(0x5f580,36,52),(0xc3081,36,58),(52378,39,39),(0x1b397,39,52),(3223,43,43),(0x1d84d,43,51),(10101,43,54),(73106,43,56),(0x50048,45,58),(0x1e6227,46,51),(0x2c34e8,46,58),(0xa92d0,49,52),(0x143b35,51,51),(0x7408c,52,52),(0x20c0a,52,58),(0x44506,53,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1284,![1,0,3,0,-8,-2,-7,28,27,9,-9,-40,-38])]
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
theorem conclusion : AffineWireTree.Solves t1676 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1676

namespace W113Vega13.C08.N1681
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1681
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1681.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3b47fde237aec4f72372,0x110010200111,[.raw 2 0x35f7fd5 34 0x48d397d3702933601963103902e132b182a0a29058a23019622501e07e817013302]⟩,⟨2,0x109e9ab8cc237b0d6fd7c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x1abc9165531479564e110,0x110210000111,[.raw 2 0x35f7fd5 11 0x193a012b012a1907013302]⟩,⟨2,0x42204ae8065241cee8dc,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13302013502]⟩,⟨2,0x452313d388ad5ce6dc0,0x1100100111200,[.raw 2 0x17df57f 12 0x1350133012e060137020604]⟩,⟨2,0x1334af24f289871ef6f62,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0xdac00f475aba1dc0d202,0x110210001110,[.raw 2 0x35f7f57 11 0x13a021933012b012a1907]⟩,⟨2,0x68c221f98ebcdef960c6,0x100100121100,[.raw 2 0x37df75f 28 0x12e0246384633412f412d032b02211a1d1c1902150414200d019117]⟩,⟨2,0x1558849fcb1e2716ca798,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e0201350133013106]⟩,⟨2,0xdf5ac8f991622ee9905c,0x100100111200,[.raw 2 0x37df57f 27 0x12e0205381937193637330a2f012b02210a1f02190215160e4117]⟩,⟨2,0x1c3ea1d2bdcad8596976,0x100100211100,[.raw 2 0x37dfd5f 25 0x12e0264364b3332326431012b01280a190a1714160a127d15]⟩,⟨2,0x56f7d52efa1d5f6f39ce,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x6f5ac0014a2aad7e4f02,0x1000120111100,[.raw 2 0x1fdf55f 27 0x14380f350f330f2e142d012b282408191018021102103c17013102]⟩,⟨2,0xe55ce96e2379b49b49de,0x1020010100110,[.raw 2 0x1ff77d7 27 0x1360202ac347d2f062b01280a21321f321c0a1b0a163c1203c215]⟩,⟨2,0x92e7b7faf8d49b66d032,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x15ba828d7763fc64ceb8c,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x1933012b012a1907013a02]⟩,⟨2,0x3376ed2b664b68907806,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xaa728db4b3bbae25a7e2,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1681.length) := [(0xa82ee09b2966647854938,1,13),(0x3bad592e34073518e99a,3,40),(0x675b6c8bb850ae5ed2c0,13,29),(0x5d4f58d910729911062,13,50),(0x904964c3485af1b7c9b0,13,57),(0x3c5f02837ae8946176d48,14,53),(0x320957ceb83dea776167a,14,57),(0xb12a79ef0a4999eb028,15,43),(0xa7a0a39f843044d2170,16,43),(0x3f2af2351be41a8bd3ae0,16,45),(0x22eff550c51dabe78e6f6,16,46),(0x4d58dc1fdd0828aae2a4,17,29),(0xa3397c261dc126a4a1ee,17,46),(0x27593b127b7bdf1f5370,18,18),(0x28723f220319208699aca,18,51),(0x378746b026e7dde5d660a,19,46),(0xe140711acd2ce356c9d6,19,53),(0x56e17b7a358676ed76a4,20,25),(0x3fa35062b0045baa38eb4,20,54),(0x2f882a8f9aca0f00bf06e,20,57),(0x140a02fad165a29dda6dc,21,49),(0xedc669db2754c345cac,21,55),(0x5445dcebe40277e64fe,22,54),(0x2abf26a67e2ddd3e66ac,24,31),(0x1e1252e280e146e4cc0cc,24,45),(0xc5f3f6ae23e65c0cbc80,24,50),(0x1809e3aadeab7721fe60a,24,54),(0x2b49992e4d90951d00b28,24,58),(0x91d192c102d8998e428,25,31),(0xf3d6f3544931c5156f78,25,36),(0x2406dfd4e8c64ce11eac,25,43),(0xb2455e6898b984187280,25,47),(0x1c684e99f8a1b7440b42a,25,55),(0xca83f624d85b05ec6376,25,56),(0xfa49da2232cbe1e559a4,25,58),(0x407eb5c5a7db06f7eea,26,43),(0x19529d7279ecaa491ed4a,26,54),(0x8d7c5ea2b24b47ea2d74,27,54),(0xc5f3f6ae23e65c0cbc80,29,52),(0x2afd997ae1d0f9ac92e6,30,43),(0x36ea0434d05de275684e0,30,51),(0x767351203992267104e20,30,54),(0x33b8e99e7f164954b57aa,30,55),(0x1c982fce74020e2ac8210,30,56),(0xaeb9daec1cef1de708fd4,30,58),(0x5635e1ec5764dbf55a360,31,49),(0x1115f54c00d977dbf4c1e,32,46),(0xbb6b2e3dc88024599f5c,33,53),(0x432e8d4df62914343dbc6,33,58),(0x9c0e2911f434f6e02f81,38,51),(0x4bac65503b6527bc14d7,38,55),(0x1e67a930dba5687bea5f,38,58),(0x1600230a5b6d629d00a8,39,39),(0x7d323c061eb5ebfd2b48,39,43),(0x2d4cf0e1df900c6f98f11,39,56),(0xa0e466151c80c89cb2d,40,43),(0x33ac6f0c412d504a5145,40,45),(0x353e326413d70a4f2e38,40,49),(0x74ccbf120baa965d7f,40,50),(0x444dbd5cc151e0678451,40,51),(0x3d5079c02f0f246cf5b9,40,55),(0x625d3b26e12aecb2c0d,41,43),(0x13d7b705bf39c38fac05,41,55),(0x399a3c87d80d3383571a,41,58),(0x79d6c0f3340de129dfb0,42,51),(0x5c19ab43cf74e67a8e76,42,54),(0x15936201e8d090b26b7,43,43),(0x6a7e62f5deeaaf477173,43,45),(0x5f9a1d7d83a80f98c5f4,43,57),(0xa85fdb9521871554ff42,43,58),(0x47ce0c160fdcf3d985ec5,53,53),(0x49cdfbb698ca43ca3f64d,55,55),(0x1fa49e75c1ce38ecef8a7,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1681 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1681

namespace W113Vega13.C08.N1682
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1682
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1682.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xa5c412c061e0768db0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x3efbd05e916e7ce8d0,0x110210000111,[.raw 2 0x35f7fd5 25 0x14370f350f310f2e3224021d021b0218021202102315013302]⟩,⟨2,0x3e28f637d09591dac0,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0xfe19c42250aab20d0,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x12c27352bff2652540,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013002]⟩,⟨2,0x131d02c3413d98d6a0,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13302013502]⟩,⟨2,0x286e1036a3eeb04e0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x419010ca0caf30b690,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350133013106012e02]⟩,⟨2,0x77c4af65c0daa3930,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020133012f012e06]⟩,⟨2,0x3dbc0f5c919020c4f0,0x100100111200,[.raw 2 0x37df57f 27 0x12e0205381937193637330a2f012b02210a1f02190215160e4117]⟩,⟨2,0xb579da9347deacef0,0x1001100111200,[.raw 2 0x1f5f57f 10 0x133012f012e06013002]⟩,⟨2,0x7aa977b7615a30d7a0,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702013a0135012c06]⟩,⟨2,0x2f3ef1cefc28aa30e0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x3f9efed0f79fce9fe0,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133012e06013102]⟩,⟨2,0x1ea896e6841b557510,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e0201350133013106]⟩,⟨2,0x15c4054e1e655b8270,0x20110101110,[.raw 2 0x3fd7757 10 0x12702013a0135013406]⟩,⟨2,0xc7453ad65709dac30,0x1020110100110,[.raw 2 0x1fd77d7 28 0x5d5360b2a04290784242821461d6e186e1407e811013a0139013406]⟩,⟨2,0x3d81e32dca54ffe7c0,0x120101011001,[.raw 2 0x37ddd7d 16 0x13a013901340224080136012f012c06]⟩,⟨2,0x37d5ce5c48b0642830,0x1000120111100,[.raw 2 0x1fdf55f 27 0x14380f350f330f2e142d012b282408191018021102103c17013102]⟩,⟨2,0x3a02958c32197fd10,0x1021101110000,[.raw 2 0x1f5d5ff 15 0x193619341933012b012a190b013902]⟩,⟨2,0x56d39cf83f4d74e0e0,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩,⟨2,0x42dbbb218edb731280,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x13a02193905311e2e012905270a1e0a1402103c11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1682.length) := [(0x6e133d3b2facc0e9c0,1,13),(0x675314be909aed180,1,14),(0x20f3bc3c8264b553760,1,33),(0x4fd31e41cdfc0aa328,3,40),(0x2d54d728398b01cdb6,3,43),(0x90319434ac7f2e9698,13,57),(0xc189dcbb412a8500,14,14),(0xa3b8a166df2871a536,14,57),(0xcbfc865722010e53e8,15,57),(0x664d65168e3af058c0,16,29),(0x1ad92fad967e3e7290,16,43),(0x11f14ec14eb54aaab70,16,45),(0x2e4a89098a5d57740,16,46),(0x13461a33d027b42db06,16,57),(0xaf29f9e0098ddc34e0,17,46),(0xa78d252941cccefb30,20,46),(0x10d629b491fbe76de90,20,54),(0xc6bda8834d24683400,21,49),(0x1da18fdf0f0d53da00,23,54),(0x67a9d0a832dd891260,24,29),(0x1535f2220d477958a0,24,43),(0x17ea5355f69f624da50,24,45),(0x6c846c5bedc7aecf40,24,54),(0x11274ba69a39110000,24,55),(0x3c9fc44aaffb6cc4c0,25,29),(0x29da125a2f841a120,25,49),(0x37099e9d97d66074e0,25,50),(0xc2efba5aaf9c1d3760,25,55),(0x649f47adddba28eb0,27,54),(0x1cb014e6a624503240,29,44),(0x9d252c82e0a9ec5ee0,29,46),(0x1d1c192fccef4c70eb0,29,52),(0x475583f93fbd3edc0,29,56),(0xd62eaea4c03ee1a80,30,49),(0x2bb84c06d69ef03bf0,30,52),(0x3930cc5abaa36c9960,30,56),(0x10cc2ddcbc7d639c930,31,49),(0x195ae7c3ac434bf4150,31,52),(0x2970269a3f97ec74e50,31,54),(0x2f5752e876b7825bbe0,32,36),(0xf69c10c9fe27b043a0,32,46),(0x9ab505fb7f4facc90,34,43),(0x86364f685d52424450,36,43),(0x2d9e749d21a14a73998,39,39),(0x97e7c68b7a2525f280,39,52),(0x4d73c59454d0fe2aa0,39,55),(0x910da268b9d8bfb0,40,43),(0x2d78af637d3d5562fc,40,51),(0x24dba49229fdc3d80,41,52),(0x24139089ef705e46a0,41,54),(0xfa2fb11f7decc098,41,55),(0x23b072fdf4fdd7c30,42,46),(0x4314fc86baa7f78b8,43,43),(0x2592d2a356a6020e88,43,44),(0x26fac41db9a08d4008,43,45),(0x9785e52de7371b5c98,43,49),(0x13b6fd01d34ee4311d,43,51),(0x2007d331bd29866d8,43,52),(0x75bd16ea2009c91a0,44,56),(0x4102adb8bf556ca368,46,46),(0x1a5b7d1c3001a318db0,46,50),(0x18b19b59af028b07160,48,49),(0xd5d7ca6c431bfb6f10,49,54),(0x37cbdf181f1829b26c8,49,55),(0x10130d482f5b749d4a0,53,53),(0xf14abbce4aa49cf8f5,53,57),(0x3dee783698a57720f90,55,56)]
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
theorem conclusion : AffineWireTree.Solves t1682 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1682

namespace W113Vega13.C08.N1684
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1684
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1684.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x770a3c1feae48,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x139020130020304]⟩,⟨2,0x2525a0d0a0d78,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013002]⟩,⟨2,0xcec448d106358,0x110210000111,[.raw 2 0x35f7fd5 31 0x193a7d374b356431642e012b012a02ac240a1d0a1b0a18141001e119013302]⟩,⟨2,0x8b14f61092030,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x11be4f33a43a38,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0x3c36769a2638,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350133013106012e02]⟩,⟨2,0x1e7a33e7e6d70,0x1011011000211,[.raw 2 0x1d75ff5 29 0x1939053819371e330a2f192d012b02210a1f02190215160e4119012e02]⟩,⟨2,0xb4f5c9f227e30,0x100100111200,[.raw 2 0x37df57f 29 0x12e021939053819371e330a2f192d012b02210a1f02190215160e4119]⟩,⟨2,0x64ccab57c8558,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133012e06013102]⟩,⟨2,0x16e7f46b282860,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x4cd41efefa900,0x1011011020011,[.raw 2 0x1d75ff5 28 0x46384633412f412d032b02211a1d1c1902150414200d019117012e02]⟩,⟨2,0x3cc1aa26627a0,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e0201350133013106]⟩,⟨2,0x1658c9e88ce698,0x10110200110,[.raw 2 0x3dd7fd7 21 0x139013701360131012e01270224020f013a022304]⟩,⟨2,0xadef7e9f79fe8,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩,⟨2,0xf979d88907c08,0x1101001211001,[.raw 2 0x177dd7d 21 0x13a0223040139013701360131012e01270224020f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1684.length) := [(0x11bd7b9bd01a980,1,1),(0x28a9ce8fb410b0,1,29),(0x8a702cc90b2bd8,1,49),(0xe837d2bf586b98,1,52),(0x14f65743c6be368,1,54),(0x1df74af6b7db70,3,13),(0x10c13783e7a180,3,24),(0x3aa029a924e200,3,25),(0x2684ffe6da930,3,38),(0xa2c4005e24642,16,43),(0x23564f92ee9f70,16,45),(0xe9081197fbd20,16,50),(0x2feb40e3dfe3c0,16,54),(0x14c62ff6539fc0,18,46),(0x13b58e95fcb4e8,20,46),(0x35c5bf6a0b6d8,23,57),(0x2f82dace031a0,24,35),(0x29634e29ad2e2,24,43),(0x62436f08484870,24,45),(0x10931a5687d228,24,50),(0xe1cbeaf4c0138,24,51),(0x7e3f7e09b6838,24,55),(0x14a65c6576e590,25,35),(0xd10a7e67a818,25,43),(0x1be1c2478909c0,25,55),(0x10b5d3e42bb0f0,29,36),(0x102987cde340c,29,43),(0x451ad47f0be858,29,46),(0x23acec0b0f5ee8,29,49),(0x44058294d5fd8,29,52),(0x119501c157cd8,29,54),(0x20242c510593f0,29,56),(0x7458049530960,32,46),(0x118b5023526358,33,46),(0xbdf5cde8ee2158,36,39),(0xafd7c1d1ae072,36,43),(0x9b1b21154fbe50,36,44),(0x2218f0769bec300,36,45),(0x615b73cc89fad8,36,50),(0x18941fdb3d07fc8,36,52),(0x36ef124fe6a1e0,36,54),(0x555630a65bbe18,36,55),(0x25993f810cd328,39,39),(0x38e4e982246394,39,52),(0x70f052f0b41834,39,54),(0xb3596da9b3e998,39,55),(0x68581142d51f60,39,57),(0xd2f8414cc59,40,43),(0x8db3b2ad0328,40,46),(0xaa2af208cd08,40,57),(0xc40f94d8a1ae,43,43),(0x977d666482e2,43,44),(0x1d645c727575a7,43,49),(0xbdb93f97d5dac,43,51),(0x153ce3c5aeecf,43,52),(0x59785b84077bd,43,57),(0x12f093e94a9e,43,58),(0xb07742b7728cc0,44,51),(0x57798d03754034,44,56),(0x238d2f176a308c,45,49),(0x25b8fa31eea534,45,52),(0x557a3140aa140,45,56),(0x5abab690fea220,46,46),(0x454c66045dd51c,46,51),(0x2cdb699adf1d60,46,52),(0xd25b9d0f79b3e8,49,49),(0x9217cd299999a4,49,52),(0x115649e64e28970,49,54),(0x1ecee571121dc8,52,52),(0x6be43c54469444,52,54),(0xc1e6a07d318fb4,52,55),(0xe57157f59ada4,52,56),(0xc8e9f2c1ad2ac,53,53),(0x5f48468c1e64a8,54,55),(0xfb33493b7ea78,55,55),(0xb3914b20b27b30,55,57),(0xcb3680f163c6e8,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1684 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1684

namespace W113Vega13.C08.N1685
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1685
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1685.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x5740fa50ce0bf978,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13302013502]⟩,⟨2,0x35426259ace174a4,0x1001201110000,[.raw 2 0x1f7d5ff 27 0x139020f370a350a310a2e1e24021f021d02180212021028031917]⟩,⟨2,0x34af754f56afab88,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x139020130020304]⟩,⟨2,0x1d244cabe8290b7c,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x4b0f8e710b7e26dc,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0x5fddb937db7fca3e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0xbf1f49e50c62ed84,0x110210000111,[.raw 2 0x35f7fd5 25 0x14370f350f310f2e3224021d021b0218021202102315013302]⟩,⟨2,0x2a6cecf4915ecaac,0x1011011000211,[.raw 2 0x1d75ff5 25 0x193a05383733232f012b02210a1f02190215160e4115012e02]⟩,⟨2,0xadf58f5159c188ac,0x1100100121100,[.raw 2 0x17df75f 36 0x1350133012e060a3a3c3841375034372d032b0221041f161d381902150414040d01911b]⟩,⟨2,0x2a96452bcd981cf4,0x1100100110200,[.raw 2 0x17df5ff 14 0x1390135012e0601370206020306]⟩,⟨2,0x353cf1515818638c,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1390135012e060131020304]⟩,⟨2,0x11e09900e3a40046,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133012e06013102]⟩,⟨2,0x231dbb13a5ebed4c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e0201350133013106]⟩,⟨2,0x17a0a2b58abfbc9a,0x100100111200,[.raw 2 0x37df57f 25 0x12e02193a05383733232f012b02210a1f02190215160e4115]⟩,⟨2,0x2c3ccb555cf09ab4,0x1002100110100,[.raw 2 0x1fdf5df 12 0x139012f012e060131020304]⟩,⟨2,0x1fe38ad52556b872,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020133012f012e06]⟩,⟨2,0x4613a230acf29144,0x111021000011,[.raw 2 0x357dff5 27 0x1310214380f350f330f2e142d012b282408191018021102103c17]⟩,⟨2,0x13f9f627385f633a,0x111021001011,[.raw 2 0x357df75 39 0x13102030401e13a048d3901fa38323603f435323002932e0b2b012904a624641901e61806b919]⟩,⟨2,0x38d0b2748e60b5dc,0x1000120110100,[.raw 2 0x1fdf5df 39 0x1e13a048d3901fa38323603f435323002932e0b2b012904a624641901e61806b9190131020304]⟩,⟨2,0x4b08d023d4df253e,0x1000120111100,[.raw 2 0x1fdf55f 27 0x14380f350f330f2e142d012b282408191018021102103c17013102]⟩,⟨2,0x1021fa11ad14ece6,0x110211000011,[.raw 2 0x35f5ff5 12 0x1310224040133012f012e06]⟩,⟨2,0x2dab4345b10892fe,0x10010200110,[.raw 2 0x3df7fd7 22 0x13a02022901260a210a1f0a1a0a1642120a1101a511]⟩,⟨2,0x7f90ccaec0d0e8f0,0x10010201110,[.raw 2 0x3df7f57 23 0x13a0203040539052e012b012a01290c120811020e3711]⟩,⟨2,0xaf1d463080161e0c,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩,⟨2,0x2bfcf9ab9d0fdba4,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013602]⟩,⟨2,0x17b4f21fb9d3d558,0x1121101010001,[.raw 2 0x175ddfd 35 0x3db3903db3502de3401af3202ac2f072b0c2805263221321d7812068717013a020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1685.length) := [(0x58bcc4b1c6193b9b4,1,16),(0x7e6b3bda82fdf3e0,1,19),(0x73bae6a6f7da4d9c,1,27),(0x18bd6e9e71fad7a74,1,29),(0x15128637298fc0a9c,1,33),(0xe5cfa97eb79843ec,3,40),(0xf872326588538a0,13,19),(0x26b247d6f2dd720c,14,49),(0x3b6ada646fcd48b0,16,33),(0x81194c673592f04c,16,43),(0x791d51540a096f64,16,45),(0x202c7d594d70d26aa,16,58),(0x9a13f4cb4be797c6,17,46),(0x24dd57ca611f7d5c,18,25),(0x17bd31a3448cf448c,18,57),(0x1464359cd58fff34,19,25),(0x723023f55766f7f2,19,52),(0x6e3eada08d470be0,20,25),(0x1f4e58aab891b7952,20,56),(0x3a45ba434ac0b5954,20,58),(0x687b90599e3c37b6,21,49),(0x118352dcf0d1c183c,23,58),(0x3d33fe5548480234,24,24),(0x4de896539e337e0bc,24,36),(0x153136bf608fa0f2,24,43),(0x13fb9352af07ab558,24,46),(0x148971ab787e221e4,24,51),(0x784c4a45a557668e,24,55),(0xb82082814f672d26,24,58),(0x10512a85f6d72ac40,25,29),(0x79b140b683ca9838,25,34),(0x3082fa1a9bb8d9e,25,43),(0x2c2c1d7688c7cc632,25,55),(0x8b75969d584f49ac,25,57),(0x64e5f3323cd8217c,27,46),(0xa00431308cd988ec,27,49),(0x12ee8f432703d4bb8,29,46),(0x3d8390803f8f33cc,29,49),(0x1f3aca9195ceaa91e,29,52),(0x246b7406f5287c1fa,29,56),(0x1894f8e8c0ef81102,29,58),(0x67b56c9717502dd24,30,36),(0x377c87e49761cc63c,31,49),(0x156944b4d5d7c0362,31,58),(0x1a4f27bd304f3f3e,36,38),(0x55dd740aed9bc0fea,36,39),(0xb4d6a2bd5ad5049e,36,43),(0x4317d469a5d3a9c9c,36,52),(0x993081d9e26c9e74,36,56),(0x25fc7da9606cbe22,40,58),(0x16fbd30b9568d003,41,58),(0xac831f7c4328711,43,43),(0x1246e6d9c264de1d,43,44),(0x11cda10e36cb5003d,43,49),(0x672e27eb88b0eba7,43,51),(0x4fa3cc505d7f592b,43,57),(0x24ed7d2fd5da97e9,44,55),(0x2ac1788a61485f10c,45,53),(0x215cccbf1d7110df4,46,46),(0x65e929676ec55cdc8,46,50),(0x1f1ad54f132b10a2b,46,55),(0x17b8cdc9bde0e7440,49,49),(0xcec2efe1bbc1a051,49,55),(0x235c267752bcd029c,53,53),(0x179ed2c8b1cbe997,55,56),(0x4ef28a45bfd786f08,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1685 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1685

namespace W113Vega13.C08.N1689
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1689
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1689.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x140c3d90cce93a8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013002]⟩,⟨2,0x5998290085f3358,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13302013502]⟩,⟨2,0x544b51aee93fd14,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13302013a02]⟩,⟨2,0xd9b2ecda895764,0x1001101211000,[.raw 2 0x1f5dd7f 34 0x13302048d3a7d3702933601963103902e132b182a0a29058a23019622501e07e817]⟩,⟨2,0x2b40cb05238a58c,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020133012f012e06]⟩,⟨2,0x1232c5bd2f51e94,0x110010001112,[.raw 2 0x35f7f57 11 0x13a021933012b012a1907]⟩,⟨2,0xa7d10411ca25f98,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0x834fcf3690d0980,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x123d613111963428,0x110210000111,[.raw 2 0x35f7fd5 31 0x193b7d374b356431642e012b012a02ac240a1d0a1b0a18141001e119013302]⟩,⟨2,0x858e58b94f79104,0x100100111200,[.raw 2 0x37df57f 25 0x12e0205391e3719363733052f012b0c1f0215160e020d4115]⟩,⟨2,0xf92f013e951448,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020133012f012e06]⟩,⟨2,0x35d33cdcb765cc,0x1100100111200,[.raw 2 0x17df57f 12 0x12e020c0401370133013006]⟩,⟨2,0x754b6e8fa7145d4,0x1011011000211,[.raw 2 0x1d75ff5 25 0x5391e3719363733052f012b0c1f0215160e020d4115012e02]⟩,⟨2,0xee09c738a1b62e0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x50d585d87ef3588,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0xc229fad9cc0cae0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0xbe3d186502b6820,0x1101001211001,[.raw 2 0x177dd7d 14 0x13b02230401370136012c022408]⟩,⟨2,0x9fdd7f8c59b726c,0x10110200110,[.raw 2 0x3dd7fd7 14 0x1370136012c022408013b022304]⟩,⟨2,0x434aba9af04d438,0x1011011200011,[.raw 2 0x1d75ff5 28 0x193832364b337d31192d012b012864240a161e150a12019617012e02]⟩,⟨2,0x5fb9761671510ac,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩,⟨2,0xb14f9894f546a4,0x1021101110000,[.raw 2 0x1f5d5ff 15 0x193619341933012b012a190b013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1689.length) := [(0x4d6a24b37952a658,1,29),(0xe3fbab8087dfed8,1,30),(0x2b0b874a00abb14,3,40),(0xa53a8e320f4ce50,13,56),(0x353f17b913df7a20,13,58),(0x26b51259bca9532c,15,56),(0x6cbf2f1759d162,16,43),(0x28961670a3ca2c20,16,45),(0x1323337401c842ac,16,46),(0x346e82d5c572450,16,56),(0x4855fa5791686b8c,16,58),(0x8afca342482870c,17,46),(0x271dfd87032e8de0,17,56),(0x11082940af3a57f0,18,56),(0xa2c4230d51a42e8,18,58),(0x212276670e158950,20,36),(0x1f12db4c016500f4,20,54),(0xcdbb1becb8ec9b0,21,36),(0x33db8484bfcc44bc,21,49),(0x2076457f7b0fab50,24,39),(0x36be77c5410a00a,24,43),(0x11398272560d5864,24,51),(0xb4025821f5fe8f0,24,52),(0x1d9f3b411e8f8fd4,24,54),(0x1abfbe994476f658,24,55),(0xec5219ea9c3c98,25,39),(0x19bafffa382ce0dc,25,45),(0x1fb02619aabc68a8,25,49),(0x1d7ed4b38f9fc85c,25,55),(0x11f4a5dfada57290,25,56),(0x32c3707816b07350,26,36),(0x10f37fc1857a5a9c,27,52),(0x21fa09e01c111c74,27,54),(0x1ffe65fc1ba8a750,28,36),(0x267e2de710d1ae88,29,36),(0x2e7fbfcacc59c734,29,49),(0xb4025821f5fe8f0,29,52),(0x15db7ec51d238154,29,54),(0x3e891fa132460950,30,36),(0x376773701d34eff0,30,52),(0xd8320c4366854c4,30,55),(0x156eea65b95e4664,31,49),(0x37d485068c131f4,31,54),(0x14cdacd14229c2f8,32,36),(0xea2b6b62cad551c,33,46),(0x326ef95e21765c4,36,38),(0x25d4c9d86be98a8,36,41),(0x22cf7e58beb0c27a,36,43),(0x139ea158b9a5eec,38,51),(0x2133e0c34b39676,38,52),(0x67d8208193ed7b6c,39,39),(0x47eae136d2fddd70,39,54),(0x46d43f01e9ecc7,40,43),(0x3f1c51b0f00ade,40,51),(0x617f1fd007304,41,49),(0x292703c5e4e8ce8,41,52),(0x20a580ea4f9b90e,41,54),(0x4333497cbbb0f2a,43,44),(0x84b0bf9f48c8fec,43,45),(0x13edb68b3a47364d,43,49),(0x647f54d0ed194df,43,52),(0x187a9d8d7e3b344,43,54),(0x9a8eef250f4e6d6,43,56),(0x65ada28cbba8e13,43,58),(0x2fd8ab78937c6c84,46,46),(0x4db281fbc6874daa,49,55),(0x20cfed76ee01a67e,51,59),(0x9143f1cb6350721a,53,58),(0x1aee87d05bc3160,54,55),(0x165f50f3d0b3dd2,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1689 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1689

namespace W113Vega13.C08.N1690
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1690
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1690.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x82ffe327765d7b7839a8,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13302013502]⟩,⟨2,0x1797aecc3e19bb7f73ffc,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0xed206f83d079515a64b94,0x110210000111,[.raw 2 0x35f7fd5 25 0x14370f350f310f2e3224021d021b0218021202102315013302]⟩,⟨2,0x1ce85063a2841f0e50610,0x1110010000211,[.raw 2 0x15f7ff5 10 0x1350201390137012c06]⟩,⟨2,0x60a18052a859207fadb44,0x110010001112,[.raw 2 0x35f7f57 11 0x13a021933012b012a1907]⟩,⟨2,0xa7ac1f51f18691ba66380,0x1100100111200,[.raw 2 0x17df57f 12 0x12e020c0401370133013006]⟩,⟨2,0x6ebcc7aa460a2ca9296d0,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020133012f012e06]⟩,⟨2,0x16de6cbd423d760c8476c,0x100100111200,[.raw 2 0x37df57f 25 0x12e0205391e3719363733052f012b0c1f0215160e020d4115]⟩,⟨2,0x3a1356921d6ea8083f634,0x120010001111,[.raw 2 0x37f7f55 15 0x13a02193619341933012b012a190b]⟩,⟨2,0x1f04b612a8b86f46c1798,0x1001100111200,[.raw 2 0x1f5f57f 10 0x133012f012e06013002]⟩,⟨2,0x2c8379ba8ea2bcc9294,0x1100111200,[.raw 2 0x3f5f57f 12 0x1370133012e060130020c04]⟩,⟨2,0xa10b59ac34dd120ab0d98,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0xe93ccb62b71423f64c88,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0xb42c4f90b765e385007c0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x2b7a8400edb9ad0076870,0x100100211100,[.raw 2 0x37dfd5f 28 0x12e02193832364b337d31192d012b012864240a161e150a12019617]⟩,⟨2,0x657d4b605c937ae656948,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x9112d9b76f1a76262d90,0x1011011020011,[.raw 2 0x1d75ff5 27 0x53b053941373c36018733032b1c1f021504143c0d019115012e02]⟩,⟨2,0x20a396216a9c1b27988cc,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xadf379d2bac835015e338,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩,⟨2,0x1075839da6c44452d8ce0,0x1010010200110,[.raw 2 0x1df7fd7 23 0x1360203a92c0b2b062a3c1f0a1c0a1a32163c1203c211]⟩,⟨2,0x7eb7896397244fa297d08,0x1021101110000,[.raw 2 0x1f5d5ff 15 0x193619341933012b012a190b013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1690.length) := [(0x826186b8de1c1f1cf5aec,3,40),(0x11f6ca2bd2cd0c8a262ac,3,43),(0x42d800a4876f573047138,13,14),(0x79f33df7f68a62fa7066c,13,52),(0x29bd61b3a0f965b9c85e28,14,49),(0x11ea0b72c677442c8db8dc,14,53),(0x1e7bf81b152d9c09571d0,15,56),(0x166292ffb82050773f2568,16,33),(0x15029af07e1c746c70c1a,16,43),(0x4755dfb7d3d72451e1820,16,45),(0xf38f7b220a84f662f3f80,17,51),(0x1c04c3148491eab2cd1ea4,17,56),(0x1711e278355d3882f5e5f8,18,51),(0xbba593a97e0a4d3303898,20,25),(0x965fc27ab3f2154cd097c,20,58),(0x2687190ba93675c8ebd9f4,20,59),(0x99022b62baf75e6ba017c,21,49),(0x8ce455ef9016f5ab86458,22,45),(0xa03cabf0ca10722aecd60,23,24),(0x11c78bc6c51eee6c80f970,23,59),(0x317aab1a7d55693320608,24,24),(0x2f9d2088e312b3b763d68,24,31),(0x32aac5a20c864cbd3836,24,43),(0x18bbbc607a39897bc41338,24,59),(0xd2e8f0a54162bcb19ae70,25,29),(0x4f2aab5d9555751e9a34,25,40),(0x13ceb458ec66ffddcc240,25,43),(0x2c428d5483d6e82a36368,25,55),(0x1d8ba37052bc6d33329314,25,56),(0x3ffd341f2b7bc18a1ad640,26,36),(0x1c0cd7b11f80ea1182a238,27,36),(0x14eae1fe6a95c89c409cb0,27,52),(0x86d756bf04a15801f274c,27,59),(0xfc3be481593c692c80c90,28,36),(0x37803a2384f5a590026e38,29,44),(0x19f846dbc3f11c1402f98,29,46),(0x3455c34584fb1de03a6c70,30,36),(0x35db90c6ffd8235dd12d8,30,59),(0x7cfeeb2b5d36560db9cd8,31,31),(0x85c1d9b4c7872bd6bd8e0,31,52),(0x1bfe73eb0fed29d69f2344,31,59),(0x274bebcd54d1027e332c0,32,46),(0x43f57fcd46462576ef5e8,32,56),(0x26bf618603424a1fe44a4,33,46),(0x2fc0000f0f83350e2394,33,52),(0x6e4ae1446f758a9c56be0,36,38),(0xc206e1bdda4b6a167ed60,36,41),(0x10a59292223519e82dbb92,36,43),(0x9a58f7a73a0b87579dfe2,38,51),(0x18526e370d6ebfc4ac03e,38,52),(0x29930ec9b2bc0de50dfa6,38,56),(0x3d994fe1517ee803dad9,40,43),(0xff9dedc398233cb4d042,40,45),(0x309ce493d6118787ea290,40,49),(0x2ed9d201e87aa207d6e0,40,55),(0x7ce615cd03272f18636c,40,56),(0x2a472f672a835f93b0e02,40,59),(0x359339410d2ae3b3bf510,41,52),(0x335539dbf20e66385a0f4,41,56),(0x22093c28b765f7627c3b0,41,58),(0x29dbc43325e855ab7628a,41,59),(0x105fc5653d6fb6600eb1a,42,49),(0x214662453108af5a734ea,42,51),(0x443913076f7b9aae8a90,42,52),(0x3ef3bd9a6eaa9fb959388,42,59),(0x6a2db9b9caa2a80258fc,43,45),(0x938f3745eba26fe96eb77,43,49),(0x4c3e2c8954abbf0c59a81,43,52),(0x5b7440fea0f5bc9755f06,43,56),(0xc12f8e83b0c9cbac55f5,43,58),(0x285d35b827009fafbb6a2c,46,46)]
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
theorem conclusion : AffineWireTree.Solves t1690 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1690

namespace W113Vega13.C08.N1692
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1692
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1692.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2b613ca4ae5719038d60,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13a020130020304]⟩,⟨2,0x239faa411e7415bdb36a,0x1001201110000,[.raw 2 0x1f7d5ff 31 0x13a02283b55372831282e022b4624161f021d02180212261001a003018719]⟩,⟨2,0x2a5794b24c377bfe0afc,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0x16b8807568418f2b14b8,0x2110010001111,[.raw 2 0x35f7f55 8 0x135020304013a02]⟩,⟨2,0x726b152b2c4d1d4b9b0,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x2e48ae77f1497c5a4d90,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x15ebb793c061aac264c4,0x110210000111,[.raw 2 0x35f7fd5 23 0x143b3c3714352831282e012b78240a1b12106913013302]⟩,⟨2,0x213fca1ae879b3572550,0x110210001111,[.raw 2 0x35f7f55 31 0x283b55372831282e022b4624161f021d02180212261001a003018719013a02]⟩,⟨2,0x144e59ff3106a1ffcd0c,0x1100100110200,[.raw 2 0x17df5ff 16 0x13b0136012e06013701330130020308]⟩,⟨2,0x1f430295164b29cff844,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x10cdbf27fcd1a1fc5690,0x100100111200,[.raw 2 0x37df57f 25 0x12e0205391e3719363733052f012b0c1f0215160e020d4115]⟩,⟨2,0x28ff6f8835c313a4e2ce,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13b0136012e060131020304]⟩,⟨2,0x5295bb9e5f6cd71ef7e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x6052462a9fdb9d413e76,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x1078101263961ae717a6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x3236a7a465f79b7aae24,0x1101001210001,[.raw 2 0x177ddfd 8 0x13b022304012702]⟩,⟨2,0x1224eb58708dbbec82c0,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702013b022304]⟩,⟨2,0xa25ab444638adbe5d7a,0x10110200110,[.raw 2 0x3dd7fd7 23 0x13a013701360131012e01270224020f013b0223020306]⟩,⟨2,0x27ad1edffc48fc778f20,0x1011011200011,[.raw 2 0x1d75ff5 28 0x193832364b337d31192d012b012864240a161e150a12019617012e02]⟩,⟨2,0x1569f55d6310d105807c,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩,⟨2,0x1cd7d5e2a2855c2dea48,0x1101201010001,[.raw 2 0x177ddfd 6 0x13b02012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1692.length) := [(0x805f551bab87cf0b6500,1,29),(0x94107fa6c8185271978,1,33),(0x1b8c7f936f7d6d67be0b0,3,13),(0x227db4518a86b1e4bbce,3,38),(0x694c2e6724e16ab62c2,3,43),(0xa5ad144c043a0491b25c,13,45),(0xfe156b076e124197c0dc,13,49),(0xd3c373d47d279ca53158,13,56),(0x467f5277744f2d68268c,15,56),(0x1c9c1dee05f9cf18f478,16,43),(0x25a61f462350a7f65134,16,45),(0x810784981752d5e215fa,16,46),(0xf6cd2033857fb9edd22c,16,54),(0x13a94c5eb52fcf065b1e,16,56),(0x74f67b1c94f719484574,17,46),(0xea357061da0a12e40ed8,18,56),(0x1e6c98eac8d5596b2ed8,19,46),(0x552330f71bf9aabef77a,20,54),(0x22fc1d866c91028fc448,21,49),(0xee2b26762de38018a90,24,36),(0x6eda5c4f432edfe12864,24,39),(0x736910e8a1f361d7f88,24,43),(0xbf0c0dbae22c9f7e76fa,24,45),(0x5c66fcab3b467524cf18,24,51),(0x300d55ea176cb729490c,24,52),(0x9acba9e8e271311b0e8,25,29),(0x6bab8cc9d6633028cf8,25,36),(0x9ea383fb39cb2dcccb0,25,43),(0x27a54c816f4f22f800a4,25,49),(0x1af23ec684a834ee750,25,50),(0x13f3cdf626cb8e312be9e,25,55),(0x5a6d4bf7fe11268d8ce0,25,56),(0x1766297fcc16786960ff0,26,36),(0x2c43c53484a620cae0fe,27,54),(0x6de856516ab405003a80,29,36),(0xa345d0da4a9b60b7741c,29,46),(0xabd1d36c776b83652eac,29,49),(0x49ec4c62e318ea246aa0,29,52),(0x8f0575e010f21f6516ae,29,54),(0x2b13e9d39b66c9d8a5938,30,36),(0xc631a43f03d4edb5e02c,30,49),(0x691d7b91969c57addc8e,30,52),(0x98fec4412ec84343e20c,31,49),(0xffedb122384b0def28f4,31,52),(0x47849ab3be23d129d600,31,54),(0x103531cecf9a5dc9ae84,32,36),(0x1893cb37b79483aa7dae,32,56),(0x6e96b3b8188d2511e662,36,43),(0x2b826fe61d7874a06b847,39,39),(0x88831736789fa8e8c253,39,52),(0x1b97cd9815271fac8,40,40),(0x18c36c4f2896461b258,40,43),(0x4bde2de08d9a523801,40,52),(0x563aa986de5410290eb,40,58),(0x4ed83f30c34a2fcd3bf,41,49),(0xe115b8d2c6a8f777d78,41,52),(0xf8c8aea67b5d5625481,41,54),(0xbac482b37213a3cb75,43,43),(0x15f03eb69882a3fd971,43,44),(0x3d965dfc75bedfedf93a,43,49),(0x2357f561cd99e0254ba2,43,52),(0xc749b9724116e150174,43,56),(0x34b22869248d2ea354a,43,59),(0xb9b44bf44d34d1cbb98c,44,58),(0xc7cce13fb0e100872af1,46,46),(0x3c2773612b2b58244a64,46,50),(0x3f8ffe0f8954c1e7932b,49,55),(0x131a867e774b2169d775b,51,51),(0x969c23a69536cf836551,53,53),(0x14dc8a9c22f3e42c14e58,56,57),(0x14a98d2162c6061fb4acc,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1692 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1692

namespace W113Vega13.C08.N1693
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1693
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1693.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x26a41a2869f1ce192be8,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13a020130020304]⟩,⟨2,0x730cb2ad4fc2eb77ce4,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013502]⟩,⟨2,0xc97e1f113a8bf2da33c,0x1001201110000,[.raw 2 0x1f7d5ff 27 0x13a020f370a350a310a2e1e24021f021d02180212021028031917]⟩,⟨2,0x9b228b1c0697c507d0,0x1001101210000,[.raw 2 0x1f5ddff 25 0x13a02323b32313730322e022b021c021a1416141216106915]⟩,⟨2,0x1cd66248082dcd8b4d04,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020133012f012e06]⟩,⟨2,0x22b7992f26f235a21e58,0x111012000011,[.raw 2 0x3577ff5 6 0x13102013902]⟩,⟨2,0x14958665ead0b3dd03b0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x17057103e4480cd409d0,0x110012001111,[.raw 2 0x35f7f55 8 0x130020304013a02]⟩,⟨2,0x108273b2cf62b580ca14,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0x1020b42a320a389a38b8,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x227c23b1465ef2388ec4,0x1110010000211,[.raw 2 0x15f7ff5 10 0x1350201390137012c06]⟩,⟨2,0x2da2a1d4d738de50a0d4,0x100100111200,[.raw 2 0x37df57f 25 0x12e0205391e3719363733052f012b0c1f0215160e020d4115]⟩,⟨2,0x2194b49c2462d8a5a2ec,0x1100100110200,[.raw 2 0x17df5ff 16 0x13a0135012e06013701330130020308]⟩,⟨2,0x1554d40e5e24e496f7f4,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x13a012f012e060130020304]⟩,⟨2,0x20ee212f54f199c79770,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0xaa37a01335dc85f5564,0x1011011020011,[.raw 2 0x1d75ff5 29 0x53b053a053941373c36018233032b1c1f021504143c0d019117012e02]⟩,⟨2,0x30944775eba78bec734,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x1203fa6bbfecdd6bc460,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13a0135012e060131020304]⟩,⟨2,0x5a803705a0b0c8fb938,0x100100211100,[.raw 2 0x37dfd5f 28 0x12e02193832364b337d31192d012b012864240a161e150a12019617]⟩,⟨2,0x7954f7792d8d4484a4c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x258eb6064b7d758e3268,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xb00adc208357ae6f7c0,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1693.length) := [(0x49109a5bade4cd9e778,13,18),(0x21ec2cbec3ad76ff6bf4,13,52),(0x9b5ba18340725a4ef920,13,56),(0xd47e19864c39838f7a04,14,49),(0x4cbd68d8dc5aa6db0be0,14,53),(0x4552b8491ac659a73b8,16,16),(0x20c59381d6f969705898,16,33),(0xc01ccb8e8920da81680,16,43),(0xf49f4053ea6f7321a3b8,17,56),(0x64dcbc7232df211c3768,17,58),(0x747eb41d51529efd7e18,18,51),(0x14724eafc04a65f0db84,18,58),(0x10d434c82a4a2ecba6a4,19,58),(0x455af3fd3e4caf0d3678,20,25),(0x18df7faafdbdadc8934,20,54),(0x1250fe69214c6efc1b014,20,59),(0x30c525ec8ad8f23d190,22,25),(0x8b53b42bd53cf9a6b24,22,53),(0x24d5206f0cf2ac4aacb0,23,59),(0x23416d7d1982bd26ea00,24,24),(0xe03bfbaf62f8cd699c4,24,39),(0x203999d2e69067b99ca,24,43),(0x7a8777c64cd3eb25fa84,24,59),(0x3b3ed412b39ab398f28,25,29),(0x2c39b58dbcbe350eb4c,25,40),(0x2486a657c0e279eea14,25,43),(0x5a77637b98fdf3ec16f8,25,51),(0x4ee1c095d3b6acd1631c,25,52),(0x8222031de6c7a5aa4a9c,25,55),(0x50c3dc78c9f45e4aad68,25,56),(0x11b842918435b829116f0,26,36),(0x1fd4a99aa6e4a943d678,27,36),(0x4850ee642df43ce8e794,27,49),(0x45f2b8e043e35af03310,29,30),(0x94e80cfd3171648248c4,29,44),(0x8bc46d2174d2c42f180,29,46),(0x2d8b322e93a9736ad244,29,49),(0x4658b4be875568c73844,30,52),(0x2c51d6e7c03fdba1e290,31,31),(0x14cfe78aafcedd30d920,31,52),(0x377de7941a123b274370,31,59),(0x2a78ba04ca50ea39e4e8,32,46),(0x62f41bafafff748ac7a8,33,36),(0x94dd120e249c2f2581cc,33,46),(0x268a5b9f32e49a1954d0,36,38),(0x4de09bf172595e60cd00,36,41),(0x94f960f432fd6adf920,36,42),(0x3055390fdc174bc1d48e,36,43),(0xd490149e198105807fc,38,52),(0x8d05b5f4660af49ba80,38,56),(0xdcc6a34f8c5e7708f7,40,43),(0xbd7d632f808e2bdbbf2,40,49),(0x240287671a692497754,40,52),(0x77d8d39ea965532de22,40,55),(0x7334560c13f275dca34,40,59),(0x566b155912f2ecf313,41,43),(0x4f75d7a6f9165648126,41,52),(0x1acca0e830bf77a98e4,41,55),(0xc86439099acbf42bea6,41,56),(0x192625c803617873190a,41,59),(0x10d3829e42a9d2a9a1a,42,49),(0x113f949024df5ed9ff80,42,58),(0xd480e2de01ff454c542,42,59),(0x68c5dcf0ae3190f489,43,43),(0x4fbf8fbee434e5728e2,43,44),(0x2b69b722d4336e73c0f0,43,49),(0xd70abb5cde1d8a4bfcf,43,52),(0x1bbcc481dc9b3654e602,43,56),(0x2a8296b69b028ed9da2,43,59),(0x1f673850d73e0619be34,46,46)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1693 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1693

namespace W113Vega13.C08.N1694
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1694
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1694.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x28b5c41be53b9845562e,0x1001101121000,[.raw 2 0x1f5d77f 27 0x133022d3723360a30502e022b02210c1f021e02180410220d5a17]⟩,⟨2,0x29e5acbb0be20d9ed1bf8,0x1001201111000,[.raw 2 0x1f7d57f 21 0x13302143914371435142e012b5024121b0a105511]⟩,⟨2,0x486fe27561aa5920bea6,0x110010200111,[.raw 2 0x35f7fd5 38 0x79d3902f736058a3005ee2e3f2b302a0a9423462002841e461a01961601dc1011b119013302]⟩,⟨2,0x7da50f6f9176a0d3b924e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x8aa4734fcb91d97e457a2,0x110210000111,[.raw 2 0x35f7fd5 21 0x143914371435142e012b5024121b0a105511013302]⟩,⟨2,0x2954414cd57084f352458,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0x557126049f8fee5f7acd8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x5c5f88f0646a68079a952,0x100100111200,[.raw 2 0x37df57f 32 0x12e0202933702933604bf33322f0b2b01260a21781f0a190a1501e60e04f117]⟩,⟨2,0x1aeaf5d6b9d670151e3a6,0x100100121100,[.raw 2 0x37df75f 37 0x12e0203db3603db3403f43303db2f152b01260a2101c81f01c8190a15141401dc0d088119]⟩,⟨2,0x4a66c2f818d8a4fc84c52,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x13a6d6704761efbcbec8e,0x100200111100,[.raw 2 0x37ff55f 12 0x12e0201330131012f022408]⟩,⟨2,0x2c936c6c59c0ea746c1b2,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x97465f1a80569c0a1bce,0x1100111200,[.raw 2 0x3f5f57f 12 0x1370133012e060130020c04]⟩,⟨2,0xebe10bbf012d7681074e,0x2100111100,[.raw 2 0x3fdf55f 12 0x1370133012e060131020c04]⟩,⟨2,0xc7f3bf8d72c7be0dc1ca,0x1011011200011,[.raw 2 0x1d75ff5 30 0x193864364b3332327d31192d012b012814170a160a150a12019619012e02]⟩,⟨2,0x7c06383117cb95128c52,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩,⟨2,0x1f1cf6c0cd11c23b8ca62,0x1021010110000,[.raw 2 0x1f775ff 17 0x193919361933012b0126190b0132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1694.length) := [(0x3f26c950076bf6d285e6,1,40),(0xd2b964ad263533cae9e6,1,41),(0x60a9556e62587abb13d80,3,41),(0x26d57f74b97051d012034,13,33),(0x3e016266eac5a023ef818,13,53),(0x15c8636c00dcefbec6b928,14,57),(0x7a25482279cb44ecd8786,15,57),(0xb415e7f7bc209f0cccc2c,16,33),(0x1185193be0958d9cb7f30,16,43),(0xf8de2c389d4911c149804,16,45),(0xa99f20fe93cafb124b062,16,46),(0x109bb7d30f86d10a23fade,16,56),(0x11308bbe9df75d435909d6,17,46),(0x1e1acb66843d0df6f06ba,17,52),(0xd156dee5cb0a817a0320,17,56),(0x65d490b405c3f2bea220c,18,51),(0x61f350f2366378e525e64,19,52),(0xba3c8efa00b0f78ee810e,20,46),(0x617d64474dab7555f7820,21,54),(0xa45bb9d62d82d154afa94,22,57),(0x7e4d92a00ed7eda50bcc,24,24),(0x91a8eef643383bb1d31d4,24,39),(0x6c9c7908605a2494d4ad2,24,55),(0x36f7d2b4e4692e104a3c0,25,29),(0x7020283a41c0bfc762634,25,39),(0x87fe88f546911eea8e5e,25,42),(0x9c20efb03f68e22c2c24,25,43),(0xabfdf40b36509fc6e6f0a,25,54),(0x7c538b69b8f43cee976ec,26,36),(0xcf617df2530a425f4cdce,26,45),(0x21b26ae81c12bd6db74a0,26,54),(0x51643a75d354d83b52fca,26,57),(0x1f243c99455253398b8016,27,54),(0x5f2be35883fd3f955e606,27,57),(0x257a98f7654fdef8c5014,28,36),(0x8431aa0b1a39425fcacb4,28,51),(0x174f46588efed3f7e4472,28,52),(0x165d4f79070ddf20c5b5ca,29,44),(0x1b3496f789784762b3b508,30,36),(0xd133beb22ded64e6ee458,30,39),(0x22463de5790722998e356,30,43),(0x1b79995ac5f7d2310d134,30,54),(0x15cae0d7256a83172711d2,30,55),(0x892445db645bfe303d94c,31,31),(0x14105d7dd5e748dc8aec6a,31,57),(0x16c52817b1f72edb7fae8,32,32),(0x257345476ccc6cea4c42c,32,52),(0xb19275d291eb5536a7c66,33,53),(0x38d05c588c0afd5a44712,33,57),(0x45ce984369e44f51097ac,36,38),(0xe730777108216f64593a,36,40),(0x57bf3526999999999b842,36,42),(0x69642067ac0895269442e,36,43),(0x14233f6580e9f6e59a137,38,54),(0x4f88d8dead25af81c952,38,55),(0x11eb489eaaa846985c13c,38,57),(0xf7b14de6f47eb2327694a,39,39),(0xe4d9e153ee68db2e127f,39,43),(0x584ebfb8e9e07a11e8a,40,43),(0x238b04b7d401898550380,40,45),(0x1edbc5783480f36f61fb2,40,51),(0x5f373b54f475343abed3,40,54),(0x13b3b5fd0b2b1996b068e,40,55),(0x70da75a7a44603dc797,41,43),(0xa108248a77bc639aa59d,41,45),(0xe10b9e76186f2bafc503,41,51),(0x365755efc56fdf984c1f,41,52),(0x28398aa7b4815cb0dd17c,41,57),(0x5676f569fd405f173175,42,52),(0x1a8e37bfa3759d9742a25,42,57),(0x4e20537e0dbbb8238949,43,43),(0x1e6df74fdfd04c373889,43,45),(0x5412d75bd3f165e0a2bc0,43,51),(0x12e15538212f780bf96,43,56),(0x8d3ddf08a21897e1fd683,43,57)]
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
theorem conclusion : AffineWireTree.Solves t1694 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1694

namespace W113Vega13.C08.N1697
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1697
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1697.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x2a70a5e3904468b203d4,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0xcdfb93ce3a255db5d04,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x4fbbae5f803d43754b7a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x544996f31bbdea334abe,0x110210000111,[.raw 2 0x35f7fd5 12 0x131012f012e022408013302]⟩,⟨2,0x77c9724da7f738ef1b8,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13302013502]⟩,⟨2,0x307948528f58f604c40,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02012f02]⟩,⟨2,0x1cba1e27d0e9e13fcd30,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xa0a3b4715e80c7d834dc,0x1101001010021,[.raw 2 0x177ddfd 8 0x139020c04012702]⟩,⟨2,0x17247c5da6b6709d9864,0x100101111200,[.raw 2 0x37dd57f 13 0x1380130012e012c0209012f02]⟩,⟨2,0x2f193ae1de14b6f8f9e,0x100100121100,[.raw 2 0x37df75f 28 0x12e020538413646344133412f032b1c1f1c1902150414200d019117]⟩,⟨2,0x4ac3329629ef22faf78c,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x2c50962b8b59069c5b7a,0x1001100111200,[.raw 2 0x1f5f57f 10 0x133012f012e06013002]⟩,⟨2,0x548da988be7925594be4,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x3851b40e7eaddc041bcc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x2f3f68fafb06263795ca,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x17bf9f4b39c1b1917f8a,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩,⟨2,0x335860f51ead6abba892,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020133012f012e06]⟩,⟨2,0x33e279abda0578757ac2,0x101001020011,[.raw 2 0x377dff5 23 0x139021938322d052b0129042632240a1f1e140a0f7d13]⟩,⟨2,0x22d33e9f7175648fe96c,0x101001010021,[.raw 2 0x377ddfd 21 0x139021938322d012b012932240a1f1e140a107d11]⟩,⟨2,0x27d706a50648bf9bfe2,0x110101020010,[.raw 2 0x35ddff7 37 0x13901360134022408122b032804a623461f1e1a01dc18461628121e116e0e01c80304f117]⟩,⟨2,0x480f52afff009fd29990,0x1010010200110,[.raw 2 0x1df7fd7 23 0x1360203a92c0b2b062a3c1f0a1c0a1a32163c1203c211]⟩,⟨2,0x33416d485446297279da,0x100101010021,[.raw 2 0x37dddfd 25 0x13902240405390536053405310a2d02180416021402111413]⟩,⟨2,0x1f63ef53d4b518000c2c,0x1110010000121,[.raw 2 0x15f7fdd 10 0x1350201390133012706]⟩,⟨2,0x46d6410342639657b5a,0x1001000111120,[.raw 2 0x1f7f55f 16 0x1390133012f012e012d0a0131022404]⟩,⟨2,0x36bf58745da007d33f2,0x1101111020,[.raw 2 0x3f5d57f 10 0x1390133012706013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1697.length) := [(0xfa7b8e0e9b7454730f6,3,41),(0x1fc2a23551a875afae46,13,57),(0x38683379c181fa71bc0,14,43),(0x45000f5f8da95c13302,15,43),(0x24c6297c498e49e66610,16,16),(0x520ccab464ef7e187f94,16,31),(0x5f267b29b09a204a0390,16,33),(0x16229a8822f887832518,16,43),(0xc82ffa899d17cf1e63c8,16,45),(0x7678423ce995c1daebd0,17,55),(0x27898e1853bcd6abc5be,18,45),(0x348c374aa9a42a203a22,18,55),(0x8f4595c070d9fb2b46e0,19,55),(0x18418019b0224f511ef8,19,57),(0x4d6d7f518ab8e3fefc10,20,24),(0x16a3a6c3d6d6667fba2b8,21,49),(0x8a0c3fcf4650cfe5536,21,52),(0x164b0b31f3ab2489bbed2,22,45),(0x245ece0e2bdf2833594,24,42),(0xb15469ba6e78532756,24,43),(0xa7b55d1fdb840e2bd034,24,51),(0x8ac5c565c588b81789b4,24,56),(0xae54d76e9e40061300a,26,43),(0x1aa4fad3fa297d443ae8,27,31),(0x45c23c43db937286ed4,27,43),(0xe48afbae1fad09d882d2,27,54),(0xd1ac199c515a98a71e4e,28,51),(0x262a755d0049ed6a5dec,28,55),(0x86e626d028b1d260840,29,31),(0x822138c96216b99a6438,30,31),(0x1b9dba60002d0276752,30,42),(0x823c4e626b81219a2c70,30,50),(0x1c7b7da804b0e42a17bc,31,31),(0xa63b045e8e334500d2a,31,40),(0xfd5ce27baed0238e34,31,41),(0x13253c9197ff93977562,31,43),(0x2aac10279579398eb920,31,49),(0x4fae0d4a0c917f37fc4,32,32),(0x12acc7c3ccb546e717c,32,40),(0xc0ecf29658ecab69d3cc,32,46),(0x3e5ebc1bdc7a7233a00c,33,53),(0x1e55488ff5c9dcad15c30,33,57),(0x14e08528752bb0ecf2ea,36,38),(0xfa59fcbfc711843615,38,43),(0xc550479c8e549aca072,38,50),(0x19ce3d79773dcd862e66,38,52),(0xf8369b671c9bb9e9680,38,54),(0x1e4918b7e23c3e136593,39,40),(0x2d8dfa90523146aa64d1,39,42),(0x503f4ba1d8e469d1ff9,40,43),(0x1f053bba04502c6d04da,40,49),(0x4e43b2c2f3d5e7bf082,40,50),(0x1262e1077adadaede049,40,51),(0x1887593181a5f1ee46,40,52),(0xd62095066007948a636,40,54),(0x68c329e40bb8b70113e,40,57),(0x1c848ced86aa85c0c8d,41,43),(0x1eeb5f36a4c323c55a0f,41,57),(0x31211de8183ad733ce8,42,44),(0x526534c5fb160da65a6,42,49),(0x243ce18ef2678afda6f,42,51),(0x6ed88675f0d2444e5e3,42,52),(0xaf8ce0a206217837e10,42,54),(0xba3d9748b840de390df,43,46),(0x2cb7fbf624774f1207de,43,57),(0xf90ea045e4d0864dc1b2,46,55),(0x18a3ef7a06ad6f34bff72,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1697 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1697

namespace W113Vega13.C08.N1699
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1699
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1699.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3cf40a26ae4a61a3000,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x25d29992a5eafebae38,0x110210000111,[.raw 2 0x35f7fd5 11 0x193a012b012a1907013302]⟩,⟨2,0x619d6193e1f1e5dc48,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0x182d15aa1f6642b2490,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x381d9f7844665f34f4,0x100101111200,[.raw 2 0x37dd57f 13 0x1380130012e012c0209012f02]⟩,⟨2,0x1e542d4805b2bd7a8c,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133012e06013102]⟩,⟨2,0x177f8e70f79c8190532,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x2e9c71816c51e275306,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x1edb8d1c9e3bfc9f888,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201380131012f06]⟩,⟨2,0x1a7d9d147ac9f20e1d4,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e0201350133013106]⟩,⟨2,0x6f84cdf1be10399a04,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x49231c5c7c6a76db96,0x1000120111100,[.raw 2 0x1fdf55f 23 0x5382d372d36022b141f021928180210020f6913013102]⟩,⟨2,0x3ce86e7df467f8c628,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x2735cb8dee474d6cdca,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩,⟨2,0x183615b35678335ed80,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x1933012b012a1907013a02]⟩,⟨2,0xc140cf746e6e14dc8c,0x1020010100110,[.raw 2 0x1ff77d7 27 0x1360202ac347d2f062b01280a21321f321c0a1b0a163c1203c215]⟩,⟨2,0x3a73addb530d7babaa,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1699.length) := [(0x71ac349451494e86734,1,13),(0x30765f6a0d8783d26f8,1,18),(0x68b675765fde09116dc,1,19),(0x2cbb91525599fcf09ca6,1,53),(0x14c6591358f9002ba54,3,16),(0xb27d5c329f2a381f50c,3,18),(0x2bfcbc18b7b47c15320,3,19),(0xa7a4871370c041aa6,13,43),(0x2b9079f14890631b73e,13,50),(0x4f4cfbe2a17ff070b2,16,43),(0x9ea79b44a053345b31c,16,45),(0x6794537b5c55c6fb3a4,18,45),(0xc5f177758929b6e584,19,52),(0x3530e404c864f123ede,19,55),(0x7a4e6b3e63b10e2518,20,49),(0x793e2d2a58caf9fe78c,21,49),(0x3769a106f8663291d0,21,58),(0x474dca71c39ae4b6da,22,43),(0x1a7ca0082c2c4824a6,22,45),(0x289b0e417bb035feaf0,22,52),(0x3fc5b8d238127d083d8,22,54),(0x193654873cd79754246,22,55),(0x7a43dba836a8a9d0c8,24,25),(0x20a35c293b5ae725a0,24,31),(0x938857d71fd13cf622,24,39),(0x27712e5e21a1d410ede,24,50),(0x5237d1c82de2ae9ee70,24,54),(0x17a2e088dd13549e8,25,31),(0x308aa0346d59539eb84,25,39),(0xa99a3045e96ee4bfb2,25,43),(0x20eff80061b28e02700,25,47),(0x27fc2343d75c691a5ea,25,57),(0x4abee0bc46a9c38d3c4,25,58),(0xa720f61c62713899ce6,27,54),(0x579a77fb95c7da0cb5a,27,58),(0x1108fb7093061b6584e,28,51),(0x822a19e56d6309cec4,29,29),(0x5708a232246edb5a4e,29,43),(0xd40d7298c138d0b8cba,29,44),(0x3fe70dfd21a7dca3c28,29,46),(0x9c0cc4b5a5c3a3c294,29,55),(0x30874253c6abfaf1800,30,36),(0x3b4a22d4d4219b34d6,30,43),(0x1adcd71675fa01b5396,30,51),(0x7aa4fe775611e173d00,30,54),(0x5ca802138ecdc38253e,30,58),(0x19a5e9f2761c6ddea8,31,43),(0x3b42eb062081e63f460,31,49),(0x17d52eceeef752a6a86,31,54),(0x7f3ee64b358a923e5e8,31,58),(0x1177ad78113889d6048,32,36),(0x45c890d9dcb4d7700c6,33,58),(0x353433db0bd4433359,38,50),(0x1dcdec625ce24cef63,38,54),(0x11451a735bbccef9dc9,38,58),(0x118812a518b369f6e4a7,39,39),(0x557cff3d494d6953895,39,52),(0x1780bedfa2c39dcf77,40,43),(0x2a61000d137a0d077,40,45),(0x502a8be5277b0d0e51,40,49),(0x5a3c89eecc7484ac10,40,51),(0x2a579b30669835e29b,40,54),(0x76990bec072660cb3,41,43),(0xc985fdf2f552fb4c7,42,49),(0x4a670af484db37a1b,43,43),(0x482288ef45070e1409,43,45),(0xb561a03eaa792a5a52,43,49),(0x216e78a5f39983901b4,43,58),(0x12b37d37effea452342a,44,51),(0xdb07a428df1e11294a0,46,46),(0x1f9415eba7a294490af,46,51),(0x3177d2d604840351b16,46,56),(0x129caca180e162d9c247,49,49),(0x87bb1014aef1632f592,50,55),(0x85ccebd41d05e2cd69b,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1699 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1699

namespace W113Vega13.C08.N1700
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1700
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1700.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2aabee16d1bd10,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x25671d1e686da4,0x110210000111,[.raw 2 0x35f7fd5 12 0x131012f012e022408013302]⟩,⟨2,0x162c89c4c79156,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0x5e12bbd29eaa8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013002]⟩,⟨2,0x33d494e1e5072a,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x12e55bb458f46,0x1001100111200,[.raw 2 0x1f5f57f 10 0x133012f012e06013002]⟩,⟨2,0x140697e5298c6e,0x1000120111100,[.raw 2 0x1fdf55f 23 0x5382d372d36022b141f021928180210020f6913013102]⟩,⟨2,0x553a61d9d91736,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x339d46445fb352,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133012e06013102]⟩,⟨2,0x28129f9f85860,0x1121001010001,[.raw 2 0x177ddfd 10 0x13a0135013406012702]⟩,⟨2,0x166a674909a78,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201380131012f06]⟩,⟨2,0x1f79f92c95ce16,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702013a0135012c06]⟩,⟨2,0x2ddc928c0548b4,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩,⟨2,0xe24168742fe4c,0x121101011001,[.raw 2 0x375dd7d 27 0x2ac347d2f062b01280a21321f321c0a1b0a163c1203c215013602]⟩,⟨2,0x16089279d6b12,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350133013106012e02]⟩,⟨2,0x1164dd9d2642c2,0x20110101110,[.raw 2 0x3fd7757 10 0x12702013a0135013406]⟩,⟨2,0x2390e21faa5444,0x1001001210001,[.raw 2 0x1f7ddfd 28 0x13a027d317d2e052b361e021d021c021b041a32143610020f028917]⟩,⟨2,0x35417e27ba6da,0x1101001210001,[.raw 2 0x177ddfd 10 0x13a0135012c06012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1700.length) := [(0x3619af43cea828,1,16),(0x7b725876f29b00,1,29),(0x27f579fad2b246c,1,53),(0x5ac3020e6a9fcc,1,54),(0x532cf526c14be8,1,55),(0x146d4d5c66001f4,3,13),(0x1388a99d29db04,3,17),(0xb989951a764dbc,3,18),(0x1a44d2dbc3837e,3,40),(0x11bb94a439fc6fe,3,56),(0x3777b6b29cc60,16,43),(0x9c10a15b8aa10c,16,45),(0x2b083a43148d9e,16,46),(0x9ad059d170378,16,52),(0x664e0eae9b9b7a,18,45),(0x7eac635e483810,18,46),(0x3bc438483af838,19,54),(0x182bc25973f258,20,43),(0xf88ed473a7f704,20,46),(0x37dfff1d590bda,20,52),(0x47a8d1096837e0,20,54),(0x4d4242241aec62,20,56),(0xa0cacc9deb262,24,43),(0x710213a5dac2c2,24,45),(0x3db92c3b794d80,24,50),(0x1ed33447196f5a,24,52),(0x938a2ac0dbc28a,24,54),(0x17ac454c19c4b0,25,29),(0xe0eaa68362df4,25,36),(0x19634c5f632af4,25,45),(0x68c9d056c84fd4,29,44),(0x585277a4ea0602,29,46),(0x4a5b3da9da0778,29,49),(0x97bb0dc0d32892,29,52),(0x154b7d396aea2a,29,55),(0x41ea0f3b70b388,31,52),(0x9c943f780b89e6,31,54),(0x9a2005637f2cc2,34,52),(0x1349ddd295e8380,34,58),(0x272ac9a35b1724,36,43),(0x12069540dde4ed2,36,46),(0x1695d215ad488a0,36,48),(0x8e16567317c0c8,36,49),(0x19accbe3a3046aa,36,52),(0x29a815b364f81b6,36,54),(0x23ef57de167c191,39,39),(0x14ae9eab3aa3a1,39,49),(0x81e721a20aa9d3,39,51),(0xacacfc9e0567cb,39,52),(0x2b493ca43f89e,43,43),(0x5fd1cfe8a65349,43,49),(0x6d2a44862ee2,43,52),(0x654ce174d6963,43,53),(0x36a5b830f3e3e,43,54),(0x3edc262d3beaf2,43,55),(0xfd0bcdb46381df,45,51),(0x2d906482bc1a59d,45,53),(0xc90486c36a3df9,45,55),(0xd13683b2b8726e,46,46),(0x11c90412bd80d14,46,50),(0x5faf285084038c,46,52),(0x1b01e4501dc05d5,46,55),(0x3178290f348334,47,55),(0x24cc9b4b3b8dd02,49,49),(0x5faf285084038c,49,52),(0x3decab6992d1976,49,54),(0xe7015bf5a24e84,50,55),(0x1226922bb6e79bc,51,51),(0x8b332662a7b678,51,58),(0x81a754c3bcf318,53,53),(0x5cfb75bcaab772,53,55),(0x10ac63124c8d49a,55,58)]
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
theorem conclusion : AffineWireTree.Solves t1700 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1700

namespace W113Vega13.C08.N1701
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1701
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1701.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x13f9129ddd738110c112,0x110010020111,[.raw 2 0x35f7fd5 39 0x7cf3807e83607b63007e82e292b01260390210a1e1e1b1e1a02f218140f039a0d0fe91b013302]⟩,⟨2,0x2b584bbb1d42d86d5d40,0x110210000111,[.raw 2 0x35f7fd5 27 0x1e380a360a3514320a2e012b2824041f0a1b081806104117013302]⟩,⟨2,0x12c40ace362dd348e036,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0x14b7d960786d2dcd302a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0xbd17385632566fd934,0x1001201111000,[.raw 2 0x1f7d57f 27 0x133021e380a360a3514320a2e012b2824041f0a1b081806104117]⟩,⟨2,0x221a2dcbc1f35063bf92,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201330130012f06]⟩,⟨2,0x1dcf842b898cc3181f16,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e0201370131012f06]⟩,⟨2,0x6250dc605d6b0815a98,0x1001120111000,[.raw 2 0x1f5f57f 28 0x73383237193441332d2d012b5a240a1938180a17021401a517013002]⟩,⟨2,0x6a82a8a205306eaf6fa,0x100101111200,[.raw 2 0x37dd57f 10 0x1330130012e06012f02]⟩,⟨2,0x3090b83ecbf82f8a5452,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x80f020e9e168194298,0x110201000111,[.raw 2 0x35fdfd5 28 0x1320273383237193441332d2d012b5a240a1938180a17021401a517]⟩,⟨2,0x467f1acbd90ff8c86c6,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020133012f012e06]⟩,⟨2,0x25fdfe7c45083751deac,0x1001210111000,[.raw 2 0x1f7757f 28 0x73383237193441332d2d012b5a240a1938180a17021401a517013202]⟩,⟨2,0x148c6eb071d6b4df9f1e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0xe17e7dc4570bf69654,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f0201330130012e06]⟩,⟨2,0x11a8fa45a56ebc35e09c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x15f5ab11214dec8f5c1e,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩,⟨2,0x70a4e9a436252ca6498,0x1021010110000,[.raw 2 0x1f775ff 17 0x193819361933012b0126190b0132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1701.length) := [(0x495e37510e12ee26b864,1,19),(0x11cbd45c93132a4bd78,1,41),(0x1c771855c93cc1f70490,3,41),(0x45fc8e41aac023d0f4b2,13,45),(0x789594bb38e67aa1b10,13,56),(0x244c806b554094fb780,14,53),(0xc3cb760df9be950e5d2e,14,56),(0x14783875f2d2e7f5cf52,15,45),(0x89c03184c013e1f7192,16,43),(0x8ddd94fed0374c229c3e,16,45),(0x3045e781b84c24384606,16,46),(0x2bc4c07d867fbcdfa89a,17,46),(0x82ed6d44f9294606f9ce,17,55),(0xb74469ee9bef3b042c,18,43),(0x24af1ba8870977135c32,19,52),(0x2d1d0942692c1b336832,19,55),(0x1181f463e0c0a8d6f698,20,25),(0x6a9fef4c2283fb0383c8,20,46),(0x85f8f80a9846aac5bf6,22,52),(0x4aa3cd4ac8c10f21346,22,55),(0x9aace44523a2ac5f5d0,23,25),(0x1ff59023d568b4b9ff44,24,24),(0x171be24cf9e7124cc7c8,25,29),(0x49a9e226f9e22a17a72,25,42),(0x60d904285d39e3703c4,25,43),(0x837c38291e12bc028336,26,45),(0x4677874d5b33bd0efa4,26,53),(0x14163139c39603bb133a,26,55),(0x34147e828a33d922f610,26,56),(0x65474f9ae7e5621eee22,27,54),(0x1e18953c16f528f9dd0,28,43),(0x724689844b366c85d68,28,54),(0x4561a34b9a538b9d4a4,29,29),(0x1b1ba53d705446f5a4dc,29,32),(0x1a05c16b325b21c1168c,29,33),(0x1607e73b005ef012be4,29,43),(0x17a7b5b5b6ef9485e476,29,44),(0x6d5d51a06d7c2c91a064,29,46),(0x7a6b88a8374ebe581064,30,36),(0x2adf800e16ce119ca458,30,39),(0x1ebadb6129fbe6df8f0,30,43),(0x37129cd819cfc6eccef8,30,50),(0x44a51a3f21171481f8,30,54),(0x16a7a3be59d934c49104,31,31),(0x35981b85797e9af3f10,31,40),(0xbec90bcae11d9b311c,31,42),(0x2a661ab2d2f2cc65d7fa,31,54),(0x41cc78dd3a54ba9e4a78,31,56),(0x12febe02a6a8bd3c2d3a,33,45),(0x53bea362aaf7487d8d9c,33,46),(0x95a56c3d28dc6d4ea438,33,53),(0x3b30e164fb4fe9ed0f3a,33,55),(0xab00d456541d0a4c156,33,56),(0x4d9f8a61cb0bcf8371e,36,38),(0xca5cd461ec3144d2fea,38,51),(0x94e1ee43e99fc5f1d8b,38,54),(0xaa2c2f4a77f20c0a647,38,56),(0xce4f04c9e27758319bb7,39,39),(0xea58432a64fcee8855d,39,43),(0x7bdb1754d437a3ce9b,40,43),(0x86043a98dbbb8a42f93,40,45),(0x70bca9d540acad201c4,40,51),(0x635a289ed5cfb4561e,41,43),(0xb770786ff5d617476f0,41,51),(0x1c6cfc9bcd914c4c5a73,41,56),(0x792f96e1167047aaa25,42,46),(0x171a8171c426d7c7556,42,48),(0x6c09bc183a60bf3e4cd,42,52),(0x111a5700e0a65ceca967,42,54),(0x8ac42f71e86718dd04,43,43),(0x9b86f2ddad6b0f08555,43,44),(0xd995ec7c2ab3d55654a,43,55),(0x146e82b6bb9ffcef20a9,43,56),(0x35783b225692eb2d0340,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1701 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1701

namespace W113Vega13.C08.N1702
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1702
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1702.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,29983,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201330130012f06]⟩,⟨2,0x18964,0x1100100111200,[.raw 2 0x17df57f 12 0x12e020c0401350130012f06]⟩,⟨2,0x235ab,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x199a4,0x1110012000111,[.raw 2 0x15f7fd5 8 0x130020c04013502]⟩,⟨2,55433,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013002]⟩,⟨2,0x1fb74,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,29405,0x2101111000,[.raw 2 0x3fdd57f 8 0x13502012f020b04]⟩,⟨2,49539,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117013502]⟩,⟨2,29898,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020133012f012e06]⟩,⟨2,31610,0x110210000111,[.raw 2 0x35f7fd5 12 0x131012f012e022408013302]⟩,⟨2,98694,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12f0224020b06013502]⟩,⟨2,29470,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x28728,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1702.length) := [(6672,0,0),(10425,0,1),(11631,0,2),(9925,0,3),(14026,0,4),(10711,0,5),(9250,0,6),(11316,0,7),(10732,0,8),(10566,0,9),(9749,0,10),(9005,0,11),(11870,0,12),(5847,1,1),(10362,1,2),(11886,1,3),(10634,1,4),(11668,1,5),(12621,1,6),(10752,1,7),(11867,1,8),(11880,1,9),(11982,1,10),(11704,1,11),(0x8fbb78,1,12),(0x22b5d,1,13),(20331,1,24),(0x3cb6e,1,36),(0x32334,1,37),(4375,1,40),(0x2a39d,1,49),(5031,2,2),(11329,2,3),(12419,2,4),(11665,2,5),(11765,2,6),(10957,2,7),(11689,2,8),(11753,2,9),(10799,2,10),(9931,2,11),(11281,2,12),(5530,3,3),(10251,3,4),(11365,3,5),(11135,3,6),(11917,3,7),(11879,3,8),(11987,3,9),(12413,3,10),(12065,3,11),(0x224c41,3,12),(0x62ef3,3,13),(0x81e63,3,35),(19685,3,41),(14691,3,43),(0x12a4f9,3,45),(0x35848e,3,46),(0x4fd1b,3,52),(6838,4,4),(10340,4,5),(9267,4,6),(11140,4,7),(9877,4,8),(9737,4,9),(9563,4,10),(10069,4,11),(12462,4,12),(5617,5,5),(11304,5,6),(11693,5,7),(11280,5,8),(11359,5,9),(11868,5,10),(12236,5,11),(11285,5,12),(5538,6,6),(12127,6,7),(11955,6,8),(11974,6,9),(13114,6,10),(13094,6,11),(9923,6,12),(5542,7,7),(11317,7,8),(11337,7,9),(10822,7,10),(10942,7,11),(12218,7,12),(5550,8,8),(11208,8,9),(11861,8,10),(12735,8,11),(11413,8,12),(5588,9,9),(11883,9,10),(12763,9,11),(11441,9,12),(6055,10,10),(12258,10,11),(10636,10,12),(5550,11,11),(9910,11,12),(0x4b2a30,12,12),(93670,12,25),(0x3126f,12,43),(0x27fdef,12,46),(0x78120,12,51),(48893,13,29),(0x451a8,13,36),(22356,16,31),(74195,16,43),(0x85dda,16,45),(0xcc6e3,16,48),(4067,18,43),(0xb3c49,18,45),(9684,18,46),(10948,19,25),(0x4b1e8,20,45),(95207,24,34),(71865,24,36),(2180,24,43),(48358,24,45),(20903,25,29),(0x2f089,25,34),(0xac76d,25,36),(0x22acd,25,47),(0x2c27f,26,36),(97286,27,36),(0x138988,29,46),(0xe81c7,29,49),(0x106cb3,34,45),(0x1c7730,34,46),(0x3fa8f,34,48),(0x5e374,34,52),(0x27b404,34,53),(0x3cefa,35,53),(0x369dbe,36,39),(0x140254,36,45),(0x21f12d,36,46),(0x45eb5,36,47),(0x3df2e,36,48),(0xc7311,36,49),(0x2536e1,36,52),(469,40,43),(1539,41,53),(6188,43,43),(0x34256,43,49),(99235,43,51),(0x12f521,45,47),(0x17bbcf,45,49),(0x1a402,45,52),(0x548e4,46,46),(0x77922,46,47),(0x41cce,46,51),(78753,46,52),(0x16e97f,47,49),(0x1130e9,49,49),(0xd970d,49,52),(27846,50,52),(0x184fd5,52,53),(0x1f892,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(327,![21,-2,3,33,-12,2,40,-26,-21,-21,-19,16,27]),(6697,![0,4,-3,-1,3,0,0,-1,1,1,-2,3,1]),(234,![38,-30,7,-16,40,-6,-32,10,-13,-13,-30,-32,37]),(831,![11,16,34,-10,-15,-18,-28,15,-19,-19,11,40,6])]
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
theorem conclusion : AffineWireTree.Solves t1702 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1702

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve1702 : AffineWireTree.Solves t1702 goal := N1702.conclusion
theorem solve1701 : AffineWireTree.Solves t1701 goal := N1701.conclusion
theorem solve1700 : AffineWireTree.Solves t1700 goal := N1700.conclusion
theorem solve1699 : AffineWireTree.Solves t1699 goal := N1699.conclusion
theorem solve1698 : AffineWireTree.Solves t1698 goal := AffineWireTree.combine t1698 l1698 goal solve1699 solve1700
theorem solve1697 : AffineWireTree.Solves t1697 goal := N1697.conclusion
theorem solve1696 : AffineWireTree.Solves t1696 goal := AffineWireTree.combine t1696 l1696 goal solve1697 solve1698
theorem solve1695 : AffineWireTree.Solves t1695 goal := AffineWireTree.combine t1695 l1695 goal solve1696 solve1701
theorem solve1694 : AffineWireTree.Solves t1694 goal := N1694.conclusion
theorem solve1693 : AffineWireTree.Solves t1693 goal := N1693.conclusion
theorem solve1692 : AffineWireTree.Solves t1692 goal := N1692.conclusion
theorem solve1691 : AffineWireTree.Solves t1691 goal := AffineWireTree.combine t1691 l1691 goal solve1692 solve1693
theorem solve1690 : AffineWireTree.Solves t1690 goal := N1690.conclusion
theorem solve1689 : AffineWireTree.Solves t1689 goal := N1689.conclusion
theorem solve1688 : AffineWireTree.Solves t1688 goal := AffineWireTree.combine t1688 l1688 goal solve1689 solve1690
theorem solve1687 : AffineWireTree.Solves t1687 goal := AffineWireTree.combine t1687 l1687 goal solve1688 solve1691
theorem solve1686 : AffineWireTree.Solves t1686 goal := AffineWireTree.combine t1686 l1686 goal solve1687 solve1694
theorem solve1685 : AffineWireTree.Solves t1685 goal := N1685.conclusion
theorem solve1684 : AffineWireTree.Solves t1684 goal := N1684.conclusion
theorem solve1683 : AffineWireTree.Solves t1683 goal := AffineWireTree.combine t1683 l1683 goal solve1684 solve1685
theorem solve1682 : AffineWireTree.Solves t1682 goal := N1682.conclusion
theorem solve1681 : AffineWireTree.Solves t1681 goal := N1681.conclusion
theorem solve1680 : AffineWireTree.Solves t1680 goal := AffineWireTree.combine t1680 l1680 goal solve1681 solve1682
theorem solve1679 : AffineWireTree.Solves t1679 goal := AffineWireTree.combine t1679 l1679 goal solve1680 solve1683
theorem solve1678 : AffineWireTree.Solves t1678 goal := AffineWireTree.combine t1678 l1678 goal solve1679 solve1686
theorem solve1677 : AffineWireTree.Solves t1677 goal := AffineWireTree.combine t1677 l1677 goal solve1678 solve1695
theorem solve1676 : AffineWireTree.Solves t1676 goal := N1676.conclusion
theorem solve1675 : AffineWireTree.Solves t1675 goal := N1675.conclusion
theorem solve1674 : AffineWireTree.Solves t1674 goal := N1674.conclusion
theorem solve1673 : AffineWireTree.Solves t1673 goal := N1673.conclusion
theorem solve1672 : AffineWireTree.Solves t1672 goal := N1672.conclusion
theorem solve1671 : AffineWireTree.Solves t1671 goal := N1671.conclusion
theorem solve1670 : AffineWireTree.Solves t1670 goal := AffineWireTree.combine t1670 l1670 goal solve1671 solve1672
theorem solve1669 : AffineWireTree.Solves t1669 goal := AffineWireTree.combine t1669 l1669 goal solve1670 solve1673
theorem solve1668 : AffineWireTree.Solves t1668 goal := AffineWireTree.combine t1668 l1668 goal solve1669 solve1674
theorem solve1667 : AffineWireTree.Solves t1667 goal := AffineWireTree.combine t1667 l1667 goal solve1668 solve1675
theorem solve1666 : AffineWireTree.Solves t1666 goal := N1666.conclusion
theorem solve1665 : AffineWireTree.Solves t1665 goal := AffineWireTree.combine t1665 l1665 goal solve1666 solve1667
theorem solve1664 : AffineWireTree.Solves t1664 goal := AffineWireTree.combine t1664 l1664 goal solve1665 solve1676
theorem solve1663 : AffineWireTree.Solves t1663 goal := N1663.conclusion
theorem solve1662 : AffineWireTree.Solves t1662 goal := AffineWireTree.combine t1662 l1662 goal solve1663 solve1664
theorem solve1661 : AffineWireTree.Solves t1661 goal := N1661.conclusion
theorem solve1660 : AffineWireTree.Solves t1660 goal := N1660.conclusion
theorem solve1659 : AffineWireTree.Solves t1659 goal := N1659.conclusion
theorem solve1658 : AffineWireTree.Solves t1658 goal := N1658.conclusion
theorem solve1657 : AffineWireTree.Solves t1657 goal := AffineWireTree.combine t1657 l1657 goal solve1658 solve1659
theorem solve1656 : AffineWireTree.Solves t1656 goal := AffineWireTree.combine t1656 l1656 goal solve1657 solve1660
theorem solve1655 : AffineWireTree.Solves t1655 goal := N1655.conclusion
theorem solve1654 : AffineWireTree.Solves t1654 goal := AffineWireTree.combine t1654 l1654 goal solve1655 solve1656
theorem solve1653 : AffineWireTree.Solves t1653 goal := N1653.conclusion
theorem solve1652 : AffineWireTree.Solves t1652 goal := AffineWireTree.combine t1652 l1652 goal solve1653 solve1654
theorem solve1651 : AffineWireTree.Solves t1651 goal := N1651.conclusion
theorem solve1650 : AffineWireTree.Solves t1650 goal := AffineWireTree.combine t1650 l1650 goal solve1651 solve1652
theorem solve1649 : AffineWireTree.Solves t1649 goal := AffineWireTree.combine t1649 l1649 goal solve1650 solve1661
theorem solve1648 : AffineWireTree.Solves t1648 goal := AffineWireTree.combine t1648 l1648 goal solve1649 solve1662
theorem solve1647 : AffineWireTree.Solves t1647 goal := N1647.conclusion
theorem solve1646 : AffineWireTree.Solves t1646 goal := N1646.conclusion
theorem solve1645 : AffineWireTree.Solves t1645 goal := N1645.conclusion
theorem solve1644 : AffineWireTree.Solves t1644 goal := AffineWireTree.combine t1644 l1644 goal solve1645 solve1646
theorem solve1643 : AffineWireTree.Solves t1643 goal := N1643.conclusion
theorem solve1642 : AffineWireTree.Solves t1642 goal := AffineWireTree.combine t1642 l1642 goal solve1643 solve1644
theorem solve1641 : AffineWireTree.Solves t1641 goal := N1641.conclusion
theorem solve1640 : AffineWireTree.Solves t1640 goal := AffineWireTree.combine t1640 l1640 goal solve1641 solve1642
theorem solve1639 : AffineWireTree.Solves t1639 goal := AffineWireTree.combine t1639 l1639 goal solve1640 solve1647
theorem solve1638 : AffineWireTree.Solves t1638 goal := AffineWireTree.combine t1638 l1638 goal solve1639 solve1648
theorem solve1637 : AffineWireTree.Solves t1637 goal := AffineWireTree.combine t1637 l1637 goal solve1638 solve1677
theorem solve1636 : AffineWireTree.Solves t1636 goal := AffineWireTree.combine t1636 l1636 goal solve1637 solve1702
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
    have v1213 : Valid t1213 x := by
      refine push_valid 38 t1212 ⟨l1212, false⟩ x v1212 ?_
      change 0 ≤ evalLinear l1212 x
      rw [e1212]
      exact hpos 5294 (by decide)
    have e1213 : evalLinear l1213 x = signedMass w 2364 := eval_mask w 2364 l1213 (by decide +kernel)
    have v1214 : Valid t1214 x := by
      refine push_valid 38 t1213 ⟨l1213, false⟩ x v1213 ?_
      change 0 ≤ evalLinear l1213 x
      rw [e1213]
      exact hpos 2364 (by decide)
    have e1214 : evalLinear l1214 x = signedMass w 5767 := eval_mask w 5767 l1214 (by decide +kernel)
    have v1215 : Valid t1215 x := by
      refine push_valid 38 t1214 ⟨l1214, false⟩ x v1214 ?_
      change 0 ≤ evalLinear l1214 x
      rw [e1214]
      exact hpos 5767 (by decide)
    have e1215 : evalLinear l1215 x = signedMass w 3271 := eval_mask w 3271 l1215 (by decide +kernel)
    have v1216 : Valid t1216 x := by
      refine push_valid 38 t1215 ⟨l1215, false⟩ x v1215 ?_
      change 0 ≤ evalLinear l1215 x
      rw [e1215]
      exact hpos 3271 (by decide)
    have e1216 : evalLinear l1216 x = signedMass w 4412 := eval_mask w 4412 l1216 (by decide +kernel)
    have v1472 : Valid t1472 x := by
      refine push_valid 38 t1216 ⟨negLinear l1216, true⟩ x v1216 ?_
      change 0 < evalLinear (negLinear l1216) x
      rw [evalLinear_neg, e1216]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e1472 : evalLinear l1472 x = signedMass w 3399 := eval_mask w 3399 l1472 (by decide +kernel)
    have v1473 : Valid t1473 x := by
      refine push_valid 38 t1472 ⟨l1472, false⟩ x v1472 ?_
      change 0 ≤ evalLinear l1472 x
      rw [e1472]
      exact hpos 3399 (by decide)
    have e1473 : evalLinear l1473 x = signedMass w 3207 := eval_mask w 3207 l1473 (by decide +kernel)
    have v1635 : Valid t1635 x := by
      refine push_valid 38 t1473 ⟨negLinear l1473, true⟩ x v1473 ?_
      change 0 < evalLinear (negLinear l1473) x
      rw [evalLinear_neg, e1473]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e1635 : evalLinear l1635 x = signedMass w 3928 := eval_mask w 3928 l1635 (by decide +kernel)
    have v1636 : Valid t1636 x := by
      refine push_valid 38 t1635 ⟨l1635, false⟩ x v1635 ?_
      change 0 ≤ evalLinear l1635 x
      rw [e1635]
      exact hpos 3928 (by decide)
    exact solve1636 x (fun j => hw.nonneg _) (weights_mass w hw) v1636
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
