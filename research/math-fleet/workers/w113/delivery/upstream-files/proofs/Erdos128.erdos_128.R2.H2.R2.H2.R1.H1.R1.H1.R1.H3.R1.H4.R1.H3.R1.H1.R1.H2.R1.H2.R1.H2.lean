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
def t1703 := AffineClosure.negative t1635 l1635
def l1703 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1704 := AffineClosure.positive t1703 l1703
def l1704 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1705 := AffineClosure.positive t1704 l1704
def l1705 : Linear 13 := ![-1,1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1706 := AffineClosure.positive t1705 l1705
def l1706 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t1707 := AffineClosure.positive t1706 l1706
def t1708 := AffineClosure.negative t1706 l1706
def l1708 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1709 := AffineClosure.positive t1708 l1708
def t1710 := AffineClosure.negative t1708 l1708
def l1710 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t1711 := AffineClosure.positive t1710 l1710
def l1711 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t1712 := AffineClosure.positive t1711 l1711
def t1713 := AffineClosure.negative t1711 l1711
def t1714 := AffineClosure.negative t1710 l1710
def l1714 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t1715 := AffineClosure.positive t1714 l1714
def l1715 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1716 := AffineClosure.positive t1715 l1715
def t1717 := AffineClosure.negative t1715 l1715
def t1718 := AffineClosure.negative t1714 l1714
def l1718 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1719 := AffineClosure.positive t1718 l1718
def l1719 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t1720 := AffineClosure.positive t1719 l1719
def t1721 := AffineClosure.negative t1719 l1719
def t1722 := AffineClosure.negative t1718 l1718
def t1723 := AffineClosure.negative t1705 l1705
def l1723 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1724 := AffineClosure.positive t1723 l1723
def l1724 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t1725 := AffineClosure.positive t1724 l1724
def t1726 := AffineClosure.negative t1724 l1724
def t1727 := AffineClosure.negative t1723 l1723
def l1727 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t1728 := AffineClosure.positive t1727 l1727
def l1728 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t1729 := AffineClosure.positive t1728 l1728
def t1730 := AffineClosure.negative t1728 l1728
def t1731 := AffineClosure.negative t1727 l1727
def t1732 := AffineClosure.negative t1704 l1704
def t1733 := AffineClosure.negative t1703 l1703
def l1733 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t1734 := AffineClosure.positive t1733 l1733
def l1734 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t1735 := AffineClosure.positive t1734 l1734
def l1735 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t1736 := AffineClosure.positive t1735 l1735
def l1736 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t1737 := AffineClosure.positive t1736 l1736
def t1738 := AffineClosure.negative t1736 l1736
def l1738 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t1739 := AffineClosure.positive t1738 l1738
def t1740 := AffineClosure.negative t1738 l1738
def t1741 := AffineClosure.negative t1735 l1735
def l1741 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1742 := AffineClosure.positive t1741 l1741
def l1742 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t1743 := AffineClosure.positive t1742 l1742
def l1743 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t1744 := AffineClosure.positive t1743 l1743
def t1745 := AffineClosure.negative t1743 l1743
def t1746 := AffineClosure.negative t1742 l1742
def t1747 := AffineClosure.negative t1741 l1741
def l1747 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1748 := AffineClosure.positive t1747 l1747
def l1748 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1749 := AffineClosure.positive t1748 l1748
def l1749 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1750 := AffineClosure.positive t1749 l1749
def l1750 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1751 := AffineClosure.positive t1750 l1750
def t1752 := AffineClosure.negative t1750 l1750
def t1753 := AffineClosure.negative t1749 l1749
def t1754 := AffineClosure.negative t1748 l1748
def l1754 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t1755 := AffineClosure.positive t1754 l1754
def t1756 := AffineClosure.negative t1754 l1754
def t1757 := AffineClosure.negative t1747 l1747
def t1758 := AffineClosure.negative t1734 l1734
def l1758 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,-1,1]
def t1759 := AffineClosure.positive t1758 l1758
def t1760 := AffineClosure.negative t1758 l1758
def t1761 := AffineClosure.negative t1733 l1733
def l1761 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t1762 := AffineClosure.positive t1761 l1761
def l1762 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t1763 := AffineClosure.positive t1762 l1762
def t1764 := AffineClosure.negative t1762 l1762
def l1764 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1765 := AffineClosure.positive t1764 l1764
def t1766 := AffineClosure.negative t1764 l1764
def t1767 := AffineClosure.negative t1761 l1761
def l1767 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t1768 := AffineClosure.positive t1767 l1767
def t1769 := AffineClosure.negative t1767 l1767
end W113Vega13.C08

namespace W113Vega13.C08.N1707
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1707
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1707.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x4360c2d6b5b387822ab1e6,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x1b6a8b329dae35bafffc7e,0x1011011200011,[.raw 2 0x1d75ff5 15 0x19331931192d012b012a190b012e02]⟩,⟨2,0xad55f4fae79e2e5d812f4,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020133012f012e06]⟩,⟨2,0x5b7a6957283beac5bb5454,0x1101001010021,[.raw 2 0x177ddfd 8 0x138020c04012702]⟩,⟨2,0x16cc141e6c119929da9256,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201330130012f06]⟩,⟨2,0x2e29256328006a9a89041a,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e0201380135012506]⟩,⟨2,0x30c6af6fbbffd50da0db10,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x1f109564fac67072ec02c,0x1101001020011,[.raw 2 0x177dff5 13 0x138020c04012b192701261907]⟩,⟨2,0xde7b16d52d0260ae16704,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x188c790e94b7756208728,0x1001101211000,[.raw 2 0x1f5dd7f 8 0x133020130022204]⟩,⟨2,0xa7bb99a6714f2fc6ccfc4,0x1001101210001,[.raw 2 0x1f5ddfd 15 0x1933012b012a19070131012e012d06]⟩,⟨2,0x22c20cd39110731baa62bc,0x110010002111,[.raw 2 0x35f7fd5 10 0x1350131012e06013302]⟩,⟨2,0x121401bd7a2e9303ebd15a,0x110010001112,[.raw 2 0x35f7f57 15 0x1350131012e061933012b012a1907]⟩,⟨2,0xe0323f8d401490a029ee0,0x1010010001121,[.raw 2 0x1df7f5d 15 0x1350202380137012c01270125020b]⟩,⟨2,0x16159a7ddac07262904eb8,0x100101111200,[.raw 2 0x37dd57f 10 0x1330130012e06012f02]⟩,⟨2,0x1ffb0cd561f1c23637d55e,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x959ea47cb582d847f5f8e,0x1000101111200,[.raw 2 0x1fdd57f 14 0x13601340133060131012f012e06]⟩,⟨2,0x859638b3ccb658f436578,0x100101010021,[.raw 2 0x37dddfd 12 0x138022404012f012d012c06]⟩,⟨2,0x3f4cd9ada8b5d0c6f7e5c8,0x201001010011,[.raw 2 0x3f7ddf5 10 0x138020135012e012506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1707.length) := [(0xc6abe0a4980318d72c8e8,13,14),(0x224e0b4e8d577842e6db6,13,40),(0x378345e718b1a9f7dc4c6,13,43),(0x5eff178540b14913e32198,13,53),(0x22299fc6e5043a1a3527cc,13,56),(0x21bb28bc55512af7f85aa4,14,29),(0x4ab16b3d083f8d4974b676,15,46),(0x77c2462f1f5f4c6a5c3f2,15,53),(0x43b15bffd5e762a0511cf4,16,16),(0x1c50c3ed0848a3a559c7b8,16,18),(0x9a3dc338756e389a58e8c,16,31),(0x138fd5dea77d21ca99a198,16,32),(0xc529dba97c61fc8bd9b2c,16,43),(0x93b770e34b0abd65c30de4,16,53),(0xadcf8aefa9214ae7c741c,17,18),(0x3e1c064e6a60ba9cd1506c,17,46),(0x2b20469dff6b7dd01660a,18,43),(0x40aed9b7c65a495f28f1b4,18,55),(0x1f7ee36c78736023070730,20,23),(0x3db4beb4b596505126acfc,20,39),(0x209c6cdfeb963e325f1904,21,39),(0xb0f06ee588493406b46ad4,21,49),(0xa9f379cca2fbf86471b8aa,22,53),(0x14bf7097222aecafb43d8,24,42),(0x9c5a1370511b1cde3fb6,24,43),(0x7644062791cc0e32caf176,24,51),(0x52858a29a5e326b2381c5e,24,52),(0x2e5c78218055bb82f59dc,25,28),(0x1e1c6fc1c3ef1a28b3e4b0,25,29),(0x1fbac4e7fdc61496aee66,25,40),(0x3647d0ca1ecde592c6f2,25,42),(0x29251eb191e59a78fb088,25,43),(0x39deadb668064eaf061d8,26,36),(0x3a51bc3c29398f2ba922a6,26,51),(0x4df3bf50f9730284f8aa94,26,53),(0x34c5087e443431b726ef8,28,31),(0x98f2f60ba86e45d6cce438,28,51),(0xd430eebeebe08872a8528,29,31),(0x106634178db8fdf79c2e0,29,40),(0x2d6a6290345f1bd90146,29,49),(0x81c2544186a73f6351e96,29,53),(0x24b760f7bb55ac8b11ed74,30,32),(0x51d7edbb3440dee568df6,30,40),(0x224556e4fce18a88a6a470,31,31),(0xe463f469f077c4ead6a88,31,32),(0x3563769f7fc9b127a56d3a,31,39),(0x5b4503def266a5ac107a6,31,43),(0x2f2350aba242218c78702c,33,56),(0xf9d1d0ae0cb61e5ba5028,36,38),(0xd47f8c29fab441287e464,36,42),(0x2295cda1a69a71bbe20a0,38,45),(0x392dd3077948844825ea7,38,51),(0x46660fb50b93798d8dc86,38,53),(0x206f56bdb41151c0bb6b8a,39,39),(0x842a7b6b3ca9d3ef0d22a,39,40),(0x1ee143312d53b3eee70544,39,42),(0x2a0dab6d29f489cbee530,40,43),(0x2546df05a4c87b554662a,40,45),(0xa3770e8223ff774a676c5,40,49),(0xb051c9729455ea636f5f1,40,51),(0x7d563c57489ff6b5934e4,40,54),(0x12e3e75870b81c22aaa58,40,56),(0x9a6b75dd5c3d2eb31056,41,43),(0xec6f31eb65d8172e6f58e,41,49),(0xd05050eff43e83cfbbc05,41,51),(0x48bedd0a5c149ccce5b9b,41,53),(0x8f2dd0e92fe806f105d5c,41,56),(0x5ac33611310bfe0d5fa84,42,45),(0xb7e77689453d273acf93f,42,52),(0xbe0fa5e0e63c7e95852fb,42,56),(0xcc4b1958275f79e23751b,43,46),(0x68d7ed83bd0fe97d261bb,43,52),(0x6a6304834eef52ab9a871,43,56)]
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
theorem conclusion : AffineWireTree.Solves t1707 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1707

namespace W113Vega13.C08.N1709
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1709
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1709.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2aa3fd2d42d66955b3490a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x5f55113dc60ef746777e1c,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x1da97b64208c69a4f6737a,0x112010000111,[.raw 2 0x35f7fd5 10 0x131012f012e06013302]⟩,⟨2,0x51bb93853efebe2f5ce3a0,0x110010002111,[.raw 2 0x35f7fd5 10 0x1350131012e06013302]⟩,⟨2,0x3f52e4f3d876ecb8c9b3dc,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0xe63e4a5b2aaeae88e922a,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020133012f012e06]⟩,⟨2,0xd18939b522c86cf22efbe6,0x1101001010021,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,0x13ed6dfd8be6827f4017ea,0x110010001112,[.raw 2 0x35f7f57 15 0x1350131012e061933012b012a1907]⟩,⟨2,0x19452ab7a69f3177edf83a,0x1011011200011,[.raw 2 0x1d75ff5 15 0x19331931192d012b012a190b012e02]⟩,⟨2,0x35498338431e19081827f4,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x45d2731f95273f2dff0ae0,0x200100111100,[.raw 2 0x3fdf55f 13 0x12e0201390135013101250209]⟩,⟨2,0x3a55a14eff9b4d7442324,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x17f21054f11e68cb0fc21c,0x1010010001121,[.raw 2 0x1df7f5d 10 0x1350201370131012c06]⟩,⟨2,0x2736d67eab04f6bf1c2e38,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x210c8c84d31ad50e8c5748,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x132b4b3cfd31abdb5c2192,0x1001010100211,[.raw 2 0x1f777f5 8 0x134020904013602]⟩,⟨2,0x14a59ee99d6cfca174c6c0,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x1390201380131012e06]⟩,⟨2,0x19f1729133d00f411d570a,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404012c02]⟩,⟨2,0x6c71f4b88d045b323314e,0x1001101210001,[.raw 2 0x1f5ddfd 15 0x1933012b012a19070131012e012d06]⟩,⟨2,0x6b357c3f8e2d23e75c90e,0x110101011200,[.raw 2 0x35ddd7f 8 0x136020134020904]⟩,⟨2,0x468970074031f5e8bc984,0x2010110101100,[.raw 2 0x3dd775f 6 0x13802013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1709.length) := [(0x3b06408d0a52f7f0205acc,13,29),(0x92777b211ade7b880ce42,13,43),(0xaf47e861a1dd04a065b8ea,13,57),(0x289157ac1eab9e50444a,14,43),(0xc5d78f5dbb2863eebed410,15,53),(0x2dde6693d9e12fa0ad2960,16,16),(0xdb8407907f320c85a54c0,16,32),(0x2bd99a727c04a9b744e154,16,33),(0x1042e419ecb1c4b25902ac,16,43),(0xc1e0da92ef386cfe75299a,16,46),(0x83a5329db99c8848a25fe2,16,53),(0x2e48bb029cbf3a81a0910e,16,54),(0x885d80326d10fa28c67b0c,16,57),(0x8e1f847e21882ed128fb2c,18,55),(0xfcf0e2b707d49ea00cb4a,19,57),(0x1a858ee1f279bd9e5bcbdc,20,20),(0x491d06c683ace5fde15fb8,20,25),(0xe6bedee851b1e58726b4f6,20,53),(0x1bbe2fe9806bfdfcb134978,21,49),(0x7a9cb21d06594ead74aa08,22,36),(0x45298172518334c4bdd244,22,51),(0xd714a7ca0b4b8debf31604,22,53),(0x3416658fd31472a70b3dd0,22,55),(0x1ad04a444c63b88f2c6598,24,25),(0x13c432af105bc3fa831ff9c,24,51),(0x44b601cc5005a318827966,24,52),(0x592ab9a43f4ee31d637156,24,56),(0x364c4afc6c65f9cc2d62f4,25,29),(0x59b8a2362581c6c00d1a6,25,43),(0x2c5b9c7521585dedde1b02,26,45),(0x2ab103ab975ac36b302f18,26,51),(0x71ba2a14ae0e667e08d35e,26,53),(0x2a7da82dd800f42ebf8,26,55),(0x9e6f62800a7bab1e500ec,27,39),(0x25ec1d86d7aa66599911d0,28,36),(0xaee286224a2f1dd25896b8,28,51),(0x157762eb875671614c0aa0,28,53),(0x19b04e020777007b038130,29,31),(0x404057f927d9c589a6668,29,38),(0x2eee039d8050f99ccf38,29,40),(0x3cd02205d10be3c8e66776,29,53),(0x16374720a4836a4d4c2a18,30,31),(0x23637b9e25aa49e181f8f8,31,31),(0x14ea7ae5961c6ff3e19310,31,32),(0x4888697dcadf5141aa7c34,31,39),(0xacdcd05efce513805fb66,31,43),(0xf8adac0944a4d64bfc3700,31,49),(0x11a1f55188c189bfd0b9c90,32,44),(0x921fbc7559564816b08078,32,46),(0x4306b6041a6d1af332959e,33,46),(0x706981b195f01021ab3212,33,49),(0xc44ffa2bfd0d08b10ff15,38,45),(0x1a187a809d44e2be701db7,39,40),(0x35f3df4c0e89572be314a2,39,42),(0x4625f407a9eb4263bc9dc,40,43),(0x98330ef28f10b3bd7741a,40,44),(0x738fab3df28f720605ae1,40,45),(0x2023b2e60c0894772ebaf1,40,49),(0x193353bf1645c6975b5013,40,51),(0x9f52e60812151658b8d5,40,54),(0x38e21ee54ba28028df3e,41,43),(0xd38c042a310959557a81,41,45),(0x61343be15af0d91935958,41,49),(0x1565c7cbd95e4420f3f1ec,42,46),(0x2c33b16b7141418c99d43,42,51),(0xa38ac100471f96e7b23de,42,52),(0x2de3431b0a5e9be4c4ae7,42,55),(0x21521b9c05584866e80dcd,43,46),(0x12d589bf54e193cb0e6c32,43,49),(0x10dd778f9195fcf2d6b896,43,52),(0x396c3ef18a1b2a513b38a4,43,57)]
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
theorem conclusion : AffineWireTree.Solves t1709 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1709

namespace W113Vega13.C08.N1712
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1712.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2b6c5,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13902013b0223020106]⟩,⟨2,44279,0x1011011200011,[.raw 2 0x1d75ff5 15 0x19331931192d012b012a190b012e02]⟩,⟨2,20519,0x1011011000211,[.raw 2 0x1d75ff5 21 0xa3a053605350a330a2402190215060e1411012e02]⟩,⟨2,55513,0x112010000111,[.raw 2 0x35f7fd5 8 0x13a020b04013302]⟩,⟨2,79163,0x1000100111120,[.raw 2 0x1fdf55f 8 0x137020304013102]⟩,⟨2,72865,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x23c18,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,34528,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,22088,0x1001101211000,[.raw 2 0x1f5dd7f 30 0x133027d3a4b3401c83119307d2e0b2b062a02ac231e200a1e641002f717]⟩,⟨2,0x1a58f,0x110210000111,[.raw 2 0x35f7fd5 23 0x283b503a28311430282e012b7824021b1a106913013302]⟩,⟨2,33914,0x110010001121,[.raw 2 0x35f7f5d 14 0x1350131012e0601370133013106]⟩,⟨2,43463,0x1101201010001,[.raw 2 0x177ddfd 6 0x13b02012702]⟩,⟨2,90845,0x1101001210001,[.raw 2 0x177ddfd 8 0x13b022304012702]⟩,⟨2,70587,0x2010010101110,[.raw 2 0x3df7757 6 0x12d02013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1712.length) := [(10852,0,0),(20717,0,1),(20658,0,2),(20242,0,3),(21560,0,4),(20228,0,5),(20423,0,6),(20291,0,7),(20216,0,8),(20370,0,9),(20352,0,10),(20363,0,11),(20390,0,12),(10260,1,1),(20327,1,2),(20679,1,3),(20841,1,4),(20727,1,5),(20592,1,6),(20840,1,7),(20731,1,8),(20589,1,9),(20765,1,10),(20524,1,11),(20541,1,12),(0xcbff1,1,52),(0xc39a0,1,55),(0x528c0,1,58),(9807,2,2),(20734,2,3),(21201,2,4),(20885,2,5),(20119,2,6),(21359,2,7),(20861,2,8),(20220,2,9),(21052,2,10),(20139,2,11),(20168,2,12),(10411,3,3),(20277,3,4),(20811,3,5),(20777,3,6),(20783,3,7),(20817,3,8),(20798,3,9),(20778,3,10),(20787,3,11),(20796,3,12),(1985,3,42),(14178,3,43),(0x1a5641,3,59),(10596,4,4),(20170,4,5),(20633,4,6),(19968,4,7),(20165,4,8),(20582,4,9),(20162,4,10),(20681,4,11),(20669,4,12),(10392,5,5),(20873,5,6),(20686,5,7),(20794,5,8),(20861,5,9),(20722,5,10),(20865,5,11),(20875,5,12),(10243,6,6),(21142,6,7),(20839,6,8),(20561,6,9),(21029,6,10),(20476,6,11),(20473,6,12),(10158,7,7),(20720,7,8),(21089,7,9),(20501,7,10),(21130,7,11),(21107,7,12),(10395,8,8),(20873,8,9),(20732,8,10),(20867,8,11),(20897,8,12),(0xbee73,8,51),(10314,9,9),(20926,9,10),(20541,9,11),(20550,9,12),(10299,10,10),(20939,10,11),(20948,10,12),(10224,11,11),(20491,11,12),(7586,11,55),(10244,12,12),(0x2d3ab,12,46),(6289,13,43),(35976,13,49),(0xa123b,13,53),(65777,15,46),(0x267f7,15,51),(95451,15,53),(9079,16,43),(0xc582b,16,46),(2281,16,50),(0x24a94,16,53),(0x48f13,16,54),(0x21114,16,58),(29377,19,46),(36607,19,51),(0x23523,21,46),(0x8ec18,22,53),(0x19213,23,44),(0x55961,23,46),(0x3a919,23,51),(0x2ba41,24,29),(0x8b6d5,24,35),(11784,24,43),(0x7be6e,24,45),(0x1ff21,24,51),(0x761a5,24,58),(83453,25,44),(0x88882,25,45),(0x3787f,25,49),(5115,25,52),(55708,28,53),(28480,29,29),(0xdb291,29,36),(0x69e58,29,49),(46160,29,54),(7873,29,59),(0x2bfbd,32,44),(0x50d1f,32,53),(74836,33,44),(0x333b4,34,53),(0x5483b,34,54),(0x4b998,34,55),(0x38459,35,53),(0x207ba,36,43),(0x3cb17f,36,45),(0x49cf5,36,54),(0x275bc7,36,58),(0x3973a,39,45),(695,40,43),(871,43,43),(35937,43,44),(43002,43,49),(23194,43,59),(99123,44,52),(0x99ad6,44,55),(0xb46f1,44,59),(0xbd7fc,45,57),(0x6f62c,45,58),(0x6a90f,46,50),(0x3696f,46,52),(0x20ee9,47,55),(0x152018,48,49),(0x12fc19,49,58),(0x8b893,51,59),(0x8b03d,52,52),(0x232e0c,52,59),(0x52625,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(544,![4,-10,-40,0,24,6,-22,26,5,-18,15,-21,-21]),(0x186eb,![2,1,-2,0,2,2,-2,0,-4,0,-3,3,3])]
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
theorem conclusion : AffineWireTree.Solves t1712 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1712

namespace W113Vega13.C08.N1713
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1713
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1713.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,99831,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,71448,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020133012f012e06]⟩,⟨2,0x45e49,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,5464,0x110010002111,[.raw 2 0x35f7fd5 10 0x1350131012e06013302]⟩,⟨2,0x1f3ae,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x1a636,0x110010001112,[.raw 2 0x35f7f57 15 0x1350131012e061933012b012a1907]⟩,⟨2,49516,0x1002101111000,[.raw 2 0x1fdd57f 8 0x13302013a020b04]⟩,⟨2,55672,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013002]⟩,⟨2,84499,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a012919250a13141214117d0f013b02]⟩,⟨2,11292,0x10010201110,[.raw 2 0x3df7f57 19 0x13b02032b022a012919250a13141214117d0f]⟩,⟨2,99993,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1713.length) := [(7057,0,0),(15108,0,1),(15531,0,2),(14841,0,3),(14728,0,4),(14724,0,5),(14415,0,6),(15340,0,7),(14836,0,8),(14903,0,9),(14645,0,10),(14349,0,11),(14419,0,12),(7679,1,1),(14957,1,2),(14693,1,3),(14450,1,4),(14729,1,5),(15335,1,6),(13780,1,7),(14815,1,8),(14663,1,9),(14991,1,10),(15367,1,11),(15345,1,12),(3536,1,40),(7334,2,2),(14618,2,3),(14971,2,4),(14828,2,5),(15172,2,6),(13785,2,7),(14585,2,8),(14507,2,9),(14906,2,10),(15268,2,11),(15306,2,12),(7432,3,3),(14803,3,4),(14922,3,5),(14918,3,6),(14875,3,7),(14900,3,8),(14900,3,9),(14886,3,10),(14900,3,11),(14914,3,12),(0x895c7,3,53),(7791,4,4),(14718,4,5),(13977,4,6),(15832,4,7),(14586,4,8),(14779,4,9),(14503,4,10),(13949,4,11),(14049,4,12),(7386,5,5),(14987,5,6),(14948,5,7),(15100,5,8),(15037,5,9),(14782,5,10),(14864,5,11),(14844,5,12),(7721,6,6),(14104,6,7),(15073,6,8),(14864,6,9),(14996,6,10),(15480,6,11),(15426,6,12),(0x350c9,6,51),(8026,7,7),(14524,7,8),(14862,7,9),(14839,7,10),(14223,7,11),(14163,7,12),(0x239ca1,7,34),(0xd2817,7,36),(7394,8,8),(14735,8,9),(15021,8,10),(15201,8,11),(15174,8,12),(7384,9,9),(14987,9,10),(14989,9,11),(14954,9,12),(7410,10,10),(14884,10,11),(14882,10,12),(7687,11,11),(15358,11,12),(0x1423c6,11,53),(7673,12,12),(0x1e258,12,43),(0x1d0ae6,12,46),(0xcfe24,12,52),(0x12090d,12,55),(0x2a34a,13,29),(0x73465,13,49),(0x53a99,13,51),(65884,13,52),(0xa9bbc,13,53),(44193,13,55),(55548,16,25),(0x50d25,16,35),(0x1ee4f,16,46),(0x5a5c8,16,54),(89703,16,59),(0x34691,18,46),(0x54fe2,20,59),(14400,21,51),(18305,22,53),(10462,24,43),(0x38b55,24,52),(0x18f5d,24,58),(0xf0a52,24,59),(0x37c30,25,29),(0xcb87e,25,34),(0x48d3d,25,36),(0x2ca43,25,51),(30349,27,36),(0x57062,28,53),(0x1196dc,29,36),(8190,29,38),(0xec408,29,46),(0x63626,29,51),(0x84c1e,29,59),(2499,30,53),(46423,31,36),(99286,32,53),(0x162f2d,35,46),(0x509b8,35,53),(0x15e4a9,36,39),(97046,36,43),(0x3485e2,36,49),(0x64769,36,54),(0x18cfaa,36,57),(0x161ceb,36,58),(0xf2639,37,49),(0x8ec78,37,51),(442,38,43),(5796,38,49),(11606,38,53),(141,40,43),(0x195ef,40,46),(0x199b4,40,51),(51181,40,53),(15922,40,55),(0x1b3b2,43,49),(26059,43,51),(0x10a5a6,45,53),(0x103353,45,55),(0x1695b0,46,50),(0x1c2c88,49,49),(0xfa1d8,49,51),(0x218502,49,54),(0x4fa22,49,57),(0x3ae7cd,49,58),(0x3e1be,51,51),(0x1b7ba,52,52),(0x619df,53,59),(0x24184,54,55),(0xb027e,54,59),(69243,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(47322,![1,-2,-4,0,1,4,-1,-2,-4,-3,3,3,3]),(95,![14,-16,-40,0,6,40,-7,-21,-39,-33,30,27,27]),(778,![18,-30,-26,0,35,-2,-26,40,-9,1,-4,-26,-26])]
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
theorem conclusion : AffineWireTree.Solves t1713 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1713

namespace W113Vega13.C08.N1716
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1716
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1716.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,41410,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,73521,0x1011011200011,[.raw 2 0x1d75ff5 37 0x193c03903b0293390390337d31192d072a032902ac23781d7819019616501507841b012e02]⟩,⟨2,24733,0x1211011000011,[.raw 2 0x1d75ff5 8 0x13b020904012e02]⟩,⟨2,74591,0x110010002111,[.raw 2 0x35f7fd5 10 0x1350131012e06013302]⟩,⟨2,75871,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13b012f012e06013302]⟩,⟨2,0x2af62,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,93018,0x1000120111100,[.raw 2 0x1fdf55f 35 0x1fa3b02c53a7d3901c83732367d3401c82d152b06266e1f321e039a1808cc19013102]⟩,⟨2,0x2110b,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x369b2,0x120101010011,[.raw 2 0x37dddf5 33 0x1963b323a3237062b0129322764241e211420141e781d03a917013c012d012c06]⟩,⟨2,11234,0x210010001111,[.raw 2 0x3df7f55 16 0x1350131012e06013c013b0137022c08]⟩,⟨2,1881,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,36922,0x1020010101110,[.raw 2 0x1ff7757 21 0x12d02323c193a192c012b01280a201e1d0a1b6411]⟩,⟨2,31746,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1716.length) := [(2326,0,0),(5193,0,1),(5551,0,2),(5132,0,3),(5179,0,4),(4544,0,5),(5556,0,6),(5497,0,7),(5767,0,8),(4922,0,9),(5262,0,10),(4946,0,11),(4951,0,12),(2575,1,1),(5140,1,2),(5171,1,3),(5110,1,4),(5214,1,5),(5101,1,6),(5070,1,7),(5071,1,8),(5173,1,9),(5133,1,10),(5167,1,11),(5162,1,12),(0xfdf12,1,35),(2069,2,2),(5105,2,3),(5903,2,4),(5419,2,5),(4395,2,6),(5847,2,7),(4891,2,8),(4886,2,9),(4956,2,10),(4890,2,11),(4845,2,12),(30987,2,59),(2578,3,3),(5120,3,4),(5134,3,5),(5166,3,6),(5118,3,7),(5134,3,8),(5169,3,9),(5161,3,10),(5171,3,11),(5136,3,12),(5940,3,43),(0xf7feb,3,51),(0xce87b,3,53),(0x2638cb,3,60),(2289,4,4),(5106,4,5),(5505,4,6),(4423,4,7),(4996,4,8),(5379,4,9),(5219,4,10),(5397,4,11),(5387,4,12),(0x8130a,4,59),(2258,5,5),(5670,5,6),(5494,5,7),(5781,5,8),(5039,5,9),(5344,5,10),(5042,5,11),(4968,5,12),(2260,6,6),(5389,6,7),(4751,6,8),(5096,6,9),(4958,6,10),(5112,6,11),(5121,6,12),(1920,7,7),(4585,7,8),(5618,7,9),(5134,7,10),(5636,7,11),(5602,7,12),(2194,8,8),(5405,8,9),(4998,8,10),(5408,8,11),(5433,8,12),(2488,9,9),(5172,9,10),(4998,9,11),(4994,9,12),(2538,10,10),(5126,10,11),(5194,10,12),(2482,11,11),(5018,11,12),(2460,12,12),(0x9c6e3,13,53),(0x47799,16,35),(0x2275d,16,46),(0xccae4,17,46),(0x1fe0b,18,44),(0x6ee7c,18,45),(0x34c67,18,46),(45519,18,58),(69196,19,45),(0x54c08,20,35),(88301,20,46),(0x641bf,21,49),(72980,21,59),(0x2da55,22,58),(0x205f0,23,51),(0x39fe9,24,29),(0x7e98d,24,52),(17479,24,53),(0x8108d,24,57),(0x18989,25,29),(90542,26,45),(6505,26,51),(0x31bcf,26,59),(47209,28,44),(0x1a74d,28,45),(0x6bb2d,28,49),(0x230a4,28,59),(0x38787,29,44),(0x75e36,29,46),(19106,29,49),(0x33ca6,29,54),(0x1c48f,29,57),(0x62c57,29,59),(0x77895,31,45),(0x288e0,33,45),(0x55bb6,34,35),(70881,34,43),(0x6c3c1,34,53),(0x2a33a,34,58),(0x621d9,35,51),(0x18a33e,35,59),(0x1c8b7,36,43),(0x1fec18,36,54),(10535,39,43),(0x555f5,39,45),(0x4caa1,39,57),(3128,43,43),(99611,43,44),(36526,43,49),(22610,43,51),(4241,43,52),(10375,43,57),(50254,43,59),(0x9a2e6,44,53),(0x816d4,45,50),(0x11530e,45,52),(0x8ce71,46,53),(41310,49,49),(0xe3ced,49,50),(0x11ca62,51,51),(0x3d6ab,51,58),(0x42b79,52,60),(0x4634e,53,60),(0x4c697,54,55),(0x5c47e,54,57),(28187,55,57),(0x37baa,55,59),(0x3c63c,55,60),(0x759b4,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(684,![9,-2,25,0,-25,9,10,-40,-16,15,1,15,15]),(28,![38,-4,-37,0,15,38,-40,-6,-38,3,-13,3,3])]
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
theorem conclusion : AffineWireTree.Solves t1716 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1716

namespace W113Vega13.C08.N1717
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1717
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1717.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xd7984dbb099c98b08a8,0x1011011200011,[.raw 2 0x1d75ff5 35 0x3a93b02ac3903a9337d31322f072a032902de23781d78190196165015079d19012e02]⟩,⟨2,0xa2f13232ac1c8bd9c54,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0x15661a92aa5af2b94acc,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020133012f012e06]⟩,⟨2,0x410ab74379963a33a924,0x111021000011,[.raw 2 0x357dff5 35 0x1310201fa3b02c53a7d3901c83732367d3401c82d152b06266e1f321e039a1808cc19]⟩,⟨2,0x5602f1e5337738c8b35c,0x1000120111100,[.raw 2 0x1fdf55f 35 0x1fa3b02c53a7d3901c83732367d3401c82d152b06266e1f321e039a1808cc19013102]⟩,⟨2,0x2900aacbb9f84e20a288,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x30bc78abe4aef1545f38,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x286df97ef9cb839ab3dc,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x71a41b6ff10f6bcdbc4,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13b012f012e06013302]⟩,⟨2,0x32f612b290bb7eca3ba0,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13b012f012e06012c02]⟩,⟨2,0x20162363c713f9e3a198,0x110010002111,[.raw 2 0x35f7fd5 10 0x1350131012e06013302]⟩,⟨2,0x55f3d30850099565ff40,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x1eb8c3495ffa5d909778,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x29ec50e42802dd5512cc,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x1fcb139a6bf2940b3fd4,0x110010001112,[.raw 2 0x35f7f57 15 0x1350131012e061933012b012a1907]⟩,⟨2,0x6d99fe6a61b6c5a7a85c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xaf11bde84943500bab0,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xaf11bde84943500bab0,0x110101011200,[.raw 2 0x35ddd7f 8 0x136020134020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1717.length) := [(0x1534d743004baf9f3864,13,49),(0xd62e1a71d3c449e1b438,13,53),(0x8f8c59a23057d4d41c4,14,49),(0xb574e314818513f8ffc,15,53),(0x102acca4ebe507c61bae4,15,60),(0x13e942f66c9c42c129250,16,53),(0xbedac8571b5fc51f210c,16,54),(0x9a73edab97ed32531ac4,16,55),(0x4518168c98b0055471b4,17,51),(0x362a7d2438dd66f15364,17,58),(0x5dd06ff0f167eb0900dc,18,58),(0x32af8dee27c1dcaa7ed0,20,24),(0xa561f16f4f80162b4280,20,25),(0x91717dd0a1be8536fe98,20,39),(0x15e0e1443f64e14c0508,20,43),(0xca1d46cbc0eb2582fc78,20,45),(0x215fed14f14c1f4c8b20,20,54),(0xb8aaff635056fa38c666,20,57),(0xe5ee97d81a729c74be2c,21,49),(0xb8e992b57f36a83f9a0,22,60),(0x1017f7efdada317ec444,24,43),(0x2e0fdf1347ba36f34838,24,51),(0x6d85c3106f8956fb2a8c,24,53),(0xe38d31ad8c2a9b0857bc,24,55),(0x741ea6d731d3e0ce9c98,24,57),(0x3788a670236b4b8d25d8,25,29),(0x66e2e0dd6e55c167761c,25,51),(0xbe0998dc91ded9c307d0,26,53),(0x26c03c117710ec255064,26,55),(0x8951851d42bdf1ad2e14,26,59),(0x5f73b390f97c4fc38ac,27,59),(0xa37093b9dd91d2383918,29,30),(0x2d472890d69e18c94a90,29,31),(0x2d472890d69e18c94a90,29,32),(0xa417ddf4ccd32c3db48,29,33),(0xad513cb687e81ac60f8,29,43),(0x1cc6216a9c0cd8d68950,29,48),(0xe22e530e5929badf2b54,30,53),(0x15dbd3aa599d6a945aa4,30,55),(0x3264f45a2bc441bca112,30,57),(0xd6c6aad5cc50b1357b8,30,59),(0x1916b97ac55cb7d95d68,31,57),(0x4ac938303d0697dc641c,32,60),(0x1609110525b239e75f68,33,60),(0x2f1f29dbeaae9216cba8,34,43),(0x606307eab7131a8ba02,38,51),(0x2c5ad1a04aafbc4f6c8,38,52),(0x3a634f40c0e6a24cd8e,38,55),(0x1b8a301d06535333759e,38,57),(0x19d8c26245a01938b6a,38,60),(0x768ae9c517c5c2f06a4f,39,57),(0x17d109101de2084122a,40,43),(0x105f656431aac1b531d8,40,49),(0x7e52d593466dd785a14,40,60),(0x654fd2073c605e75a60,41,45),(0x8db7842e597b964a3e,41,52),(0x4ac4abf6baed936cf0a,41,57),(0xc4604595033fcb5ea16,41,60),(0xa1006aa6995c2aa0028,42,46),(0x83e3b0946f516455420,42,52),(0x2229e0c56fb7dac4c662,42,59),(0xae18fc0e6218e323c6e,42,60),(0x283df159bbdf6bf9aa2,43,43),(0x49f1624a8ef1582d4d6,43,45),(0x6d94a43297fd4090f7a,43,49),(0x1797fee3f3cabd1dbab0,43,51),(0x16e6998314d0d5454ef1,43,57),(0x54576726c3c31babab68,43,59),(0x2018081d3e5cfafbcc80,43,60),(0x159ed32eca345cc4e6872,44,51),(0xb17fc539d0abfc1a26ac,55,55),(0x10d1528d1a8d1041af720,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1717 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1717

namespace W113Vega13.C08.N1720
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1720
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1720.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x22fa5ebe47406f6f83c98,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201330130012f06]⟩,⟨2,0xc3f5df4461d72f651eedc0,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e02013c0133013106]⟩,⟨2,0x15b26041276ef7b3068826,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13c0133012e06013102]⟩,⟨2,0xc29d2543c890e8ef22013c,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c013b013306013102]⟩,⟨2,0x8e502a90868fc063ba6dea,0x1000120111100,[.raw 2 0x1fdf55f 35 0x2933a1937193401e13002932d0c2b022603f4241e1f0a1902ca180a0f06eb19013102]⟩,⟨2,0x26d217b1238febda93a054,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x562d7e287ad0a55c96810c,0x110010001112,[.raw 2 0x35f7f57 15 0x1350131012e061933012b012a1907]⟩,⟨2,0x483cba9152ea46ceeced0c,0x20110101100,[.raw 2 0x3fd775f 10 0x13902013d013c013306]⟩,⟨2,0x5f784df30bb7de2d9c8d0c,0x1121001010011,[.raw 2 0x177ddf5 10 0x13d013c013306013902]⟩,⟨2,0x648d779ec40b8bbb39dc98,0x110210000111,[.raw 2 0x35f7fd5 12 0x13c013b0131022408013302]⟩,⟨2,0x24ff845defcfa7904b4828,0x1000110121100,[.raw 2 0x1fd775f 35 0x2933a1937193401e13002932d0c2b022603f4241e1f0a1902ca180a0f06eb19013d02]⟩,⟨2,0x1e3c53796e9c90a876fc58,0x110010020111,[.raw 2 0x35f7fd5 29 0xf3c053b0a370a361e3105300f2e0a2d012b05270418040d1e19013302]⟩,⟨2,0x8431d4b31c7d08c320634c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x26123727a8b76830040ecc,0x1011011001021,[.raw 2 0x1d75f7d 14 0x135013301310601370131012e06]⟩,⟨2,0x7f2fb73f262db6e436641c,0x110010001121,[.raw 2 0x35f7f5d 14 0x1350131012e0601370133013106]⟩,⟨2,0x4d6f0793670283f333d974,0x1010010001121,[.raw 2 0x1df7f5d 10 0x1350201370131012c06]⟩,⟨2,0x4c1c9b44c82d948cd76590,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xbe5b00acece8ca931e168,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x224efc6265da9cb2bd01a0,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x8e0560a411a54d81cdafa0,0x121001010011,[.raw 2 0x377ddf5 6 0x13d02013802]⟩,⟨2,0x28bf795432a9c6c6e693e8,0x111011001021,[.raw 2 0x3575f7d 8 0x131020304013702]⟩,⟨2,0x8cd1b8e653e34a9d717e20,0x1001001210011,[.raw 2 0x1f7ddf5 21 0x13d0134013306013c02390131022e01250203030d]⟩,⟨2,0x3beeeceaf283c03299297c,0x1101001210011,[.raw 2 0x177ddf5 14 0x13d013c01340133012c0a013902]⟩,⟨2,0x9ec02282c83fbd389511c,0x110101011200,[.raw 2 0x35ddd7f 10 0x136020134012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1720.length) := [(0xd8e04a3bbbf2441b665a88,1,28),(0x3b09b4caaf32bfa53b9088,1,42),(0x8e5d68a2971443a81c1ec8,13,53),(0x24a85b550f848dc7ab65164,14,53),(0xe49d26eccb00b8a16fbefc,15,53),(0x68e5678a40d56166492f14,15,58),(0x21a4e4aa7f20e58a751510,16,43),(0x12b24843b4450b6dc3baa3c,16,45),(0x20e0fd5654e7bea22b4e890,16,46),(0x1e6321b965683acc4019390,16,53),(0x10cc5f1b6a67bb65db1ce,16,55),(0xb6639a53c93abbe497e8dc,16,58),(0x2be76499e11a6d7465d940,17,46),(0x25f1ddb441cc83d8375af0,17,53),(0x13fec7340e8edb025e8b8d0,17,58),(0x4c7f2b51404cbf42c13d70,18,55),(0x1a1eb0af705451b57e8510,19,45),(0xd2d9b6303ec8ff90fe864,20,55),(0x381fd60f5d86e35696cd4,21,44),(0x39a85fdddc24f48627dff80,21,49),(0x2aa987fabaa3c6a2b23270,22,29),(0xba857981e62542bbd84e98,22,53),(0x31648bf7b52258475a5ab0,22,55),(0xc4f906243820c3dee9cada,23,55),(0x14a5d6f8f163f9c31385958,24,35),(0x16617c4c778dddd4e5c9d0,24,43),(0x13b25f5fdabe1c96c95e8e0,24,45),(0x2cd91d6c847dcbdef2a4450,24,51),(0x3bbac02b7eeb067057cb38,24,52),(0x8450063c1c6a46274c993c,24,55),(0x4736b60a8861d12d0105a0,25,25),(0xa362b64c796cecc6fb5278,25,29),(0x966c6a17817b762c7b10,25,42),(0x907e6e2f8f8424ac7a224,25,57),(0x22ab56a1fafa2b4feb3828,26,29),(0x138dbf09861a8289dd575b4,26,51),(0x17702ba3244b439b65965c8,26,53),(0x1a825edbc050af7a5f0994,26,58),(0x445a7c52e6b1fd148ff6c,27,45),(0x2a09639b382256dc28ea5a0,28,58),(0x4787e560fceb015995eef0,29,29),(0x63ae6fcc891c18ed1efb78,29,33),(0xc024bff9d27b55c9db2c0,29,39),(0xe5559f22f1eaef91a200c,29,61),(0x3882d49524a5bf5e39e4c,30,50),(0x33fe3296ad619e939bc4fe,30,55),(0x912c78b699347d4c5401a8,32,36),(0x847a2e6b836c05c5d82176,32,55),(0x5880e63034e60b30d4e5f4,34,43),(0x16c24ff5a294deca78f510,36,43),(0x1aa1703e02750ba69c6344,38,59),(0x2f4e69a0716e994a705d0,39,42),(0x1fc2505da9ee11d7ac31c,40,43),(0x53c9734cf614b14d6a4cfd,40,49),(0x160ac0e615bbe73f1cb05,40,55),(0x253f1b774890f50323a0c,41,43),(0xd8bd02a3c65103169458,41,59),(0x3faf30a423a3b8e7d5d74a,42,44),(0x24261ac295a8d49c7d775c,42,49),(0x1b73c045fda97991104158,42,52),(0x8a1579e9972b6511b5fa40,42,55),(0x1fc627b5023d31f935b2b8,42,59),(0x3b58b5e65aaefddc39316,43,43),(0x579c8a096d55b183c962cc,43,49),(0x508d3c5a743e82e48d666e,43,51),(0x62e117dcc5a2f87f04b82,43,57),(0x2da84a3ac5d0ad50c08a70,43,58),(0xaa3a0866c7f83ce6daaf99e,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1720 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1720

namespace W113Vega13.C08.N1721
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1721
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1721.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xd7e7dd71cce9f7eed280,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e02013c0133013106]⟩,⟨2,0x4659ec9cc2f4fa1ff352,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c013b013306013102]⟩,⟨2,0x1f4d3e72c950c4b4b18e,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201330130012f06]⟩,⟨2,0x78aa57fcc4c6e0914946,0x1000120111100,[.raw 2 0x1fdf55f 30 0x7d3d4b3a4b374b2d082b0326281f141e0a195a180a0f140d02f719013102]⟩,⟨2,0x94614a38d971d9ad9344,0x1000210101100,[.raw 2 0x1ff775f 23 0x13d0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x77f11d2b8a00ccc2f66a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0xb459648f88da9aa2d50,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13c02013302]⟩,⟨2,0x487510d53cb851a0224e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x19b2539a963b3d35a3d6,0x111011000021,[.raw 2 0x3575ffd 8 0x131020137020304]⟩,⟨2,0x3418d543da1c979fd9ce,0x111012000011,[.raw 2 0x3577ff5 10 0x1310201360134013306]⟩,⟨2,0x57fe7b9b7d53bf9b05c,0x112011000011,[.raw 2 0x35f5ff5 10 0x13102013c013b013306]⟩,⟨2,0x37878159fb59dcac9826,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13d02012902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17]⟩,⟨2,0x4ddfd1ffd64f4a9ed94,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13302013c02]⟩,⟨2,0xc4ff3c4bf91209bf2596,0x110201010011,[.raw 2 0x35fddf5 27 0x143a05320f30142d012b2824021e181d020d4113013d012f012c06]⟩,⟨2,0x7285120503c88b7fce8c,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x3354e69c9a13dfbf35cc,0x110010001121,[.raw 2 0x35f7f5d 14 0x1350131012e0601370133013106]⟩,⟨2,0x15a858b08471309a8296,0x110020001111,[.raw 2 0x35fff55 21 0x1350131012e06193d193719333231012b0126190d]⟩,⟨2,0x1b048ad384f35ddd2cc,0x111001210011,[.raw 2 0x357ddf5 29 0x12902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17013d02]⟩,⟨2,0x27602e36a16e79a494d8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x4638086d5028e274aeba,0x1010020001111,[.raw 2 0x1dfff55 17 0x13502193d19373231192c012b0126190d]⟩,⟨2,0x9589fc94e92eb6f274fa,0x1001010100211,[.raw 2 0x1f777f5 10 0x134012f012c06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1721.length) := [(0x361ad1e5ee3ade2019c0,1,40),(0x6ade9d7fcbf2defddbe0,3,40),(0x1cb61e59527025f4bf690,13,53),(0x871b092e39801fbce370,14,14),(0x108e3c91e07760f36c96c,14,49),(0xb4d829dde18c9ed91baa,15,45),(0x236c254bb768fff5fc4c,15,58),(0x8a382af35b3c4e4f82bc,16,33),(0x62243f8362ce5e0fc8e,16,43),(0xf5d98903dddae6b28e90,16,52),(0x9c82383dee93d78777c6,16,53),(0x1441735a9dc68ce374d4,17,18),(0xc1bcd522b3d032e59ee4,17,46),(0x25949abb88f90133a4af8,17,58),(0x5697a7a6647215d09bac,20,25),(0x1002c1c7b47e580969fc,20,52),(0xc0599febaca89b8b4e9e,20,59),(0x5eaf3db4b88e29fd8fd4,22,52),(0x4b97d832f4c79ddd3af4,23,25),(0x62e7716ddb9983bc72f4,24,59),(0x5129602f627a7ebe27e6,26,45),(0x1b71a6301933f80e7bb4,26,53),(0x2557cbcb14dea3b8dad0,29,29),(0x6f9abf347a52f5597c50,29,30),(0xbb3381ce19dbdd80b65c,29,32),(0x1deae53525a84a0c9f00,29,44),(0x2ababa8776669e1baa38,30,33),(0x1f0bdccd057278783c4,30,43),(0x98774736b15f960d7106,30,45),(0xa0b4363d191a7e6c3d86,30,50),(0x7bb675978b3fb7f1ddaa,30,53),(0x6ddaac862a64f2679394,30,55),(0x10d341b5fcf354209dac2,31,45),(0x2005a881691b6964a716,31,48),(0x4b94f4156be648bf4418,32,39),(0x2c69e41bcd4c8cba785e,32,57),(0x9ce42c7ddb71005e7928,33,58),(0x21959fdde0cc82d7c3c8,35,38),(0xaf065d72a1b42ed0e12,35,40),(0x2d2bd41f581b139f1fff,38,44),(0x4c8be4a329195ade72a2,38,45),(0xb5295fe88779e093c93,38,46),(0x35937e7834d5ef38a194,38,49),(0x32513432282f614177e,38,58),(0xa8a371dc3b1ff1c9b4c2,38,61),(0x68e4ea0077a32dac45b,39,43),(0x95f91cc3e505a3fc0f69,39,57),(0x19455b32bbad3ec2c7e,40,43),(0xedd1b5decf98cf5823c,40,44),(0x25dc0b0dace3e09e1430,40,49),(0xe19466ef40f846cdf68,40,59),(0x2b7c411dcb4ac335a91,41,43),(0x219916eba8e4831a7287,41,44),(0x58bbf8465eff3a2d041,41,48),(0xf9cd85135935b86eda,41,49),(0x7a05fc3c4a43dcd216d,41,51),(0xcdf5d05da0aaac9c05b,41,52),(0x1c8d62a199eb5980219,41,59),(0x9e8e40cd286838a91a1,41,61),(0x12ab2bb170f5ba47f737,42,44),(0xfaa57c9ea4d08e15846,42,49),(0x752e35cddf1a39f5382,42,52),(0x57832eb950da1768709,42,55),(0x14081b532ff82123bd1e,42,59),(0xaffff24a31b2523329d,42,61),(0x299d8048b83c3d6023b,43,43),(0x2a6c4da01b2019e944d5,43,44),(0x34cbe30a8982f97ccc0e,43,49),(0x30d543da18a096cad569,43,58),(0x485085420a9778ffdf82,43,61),(0x235468574a0a078bf14f5,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1721 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1721

namespace W113Vega13.C08.N1722
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1722
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1722.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x47aca0248b2f8a9ddc,0x111021000011,[.raw 2 0x357dff5 35 0x1310202933a1937193401e13002932d0c2b022603f4241e1f0a1902ca180a0f06eb19]⟩,⟨2,0x4fc44765dfa0b16106,0x111012000011,[.raw 2 0x3577ff5 10 0x1310201360134013306]⟩,⟨2,0x2cd4c6e6e8fb6e53c8,0x1110012000111,[.raw 2 0x15f7fd5 24 0x4b3a1938193732356430012b012a280e0a0d01af13013c02]⟩,⟨2,0x190143ccfffef1c60,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12f020b04013c02]⟩,⟨2,0x1bcc9264ce9a97d5c2,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x2407dd93b1fd10210a,0x1100100121100,[.raw 2 0x17df75f 19 0x12e020c04193c193719353231012b0126190d]⟩,⟨2,0x60a35cf70680c536e8,0x100100111200,[.raw 2 0x37df57f 21 0x12e020a3c05380536053505320a2f0419060e1411]⟩,⟨2,0x460055e17468d56ccc,0x1100100111200,[.raw 2 0x17df57f 12 0x12e020c04013c0130012f06]⟩,⟨2,0x31db2130fcb55f3794,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x93e39337e25e3a7518,0x1000120111100,[.raw 2 0x1fdf55f 35 0x2933a1937193401e13002932d0c2b022603f4241e1f0a1902ca180a0f06eb19013102]⟩,⟨2,0x1c8975fe21a31d5c5c,0x1011011200011,[.raw 2 0x1d75ff5 15 0x19331931192d012b012a190b012e02]⟩,⟨2,0x6039e227809afcd9a6,0x1101112000,[.raw 2 0x3f5d5ff 8 0x13c020135020b04]⟩,⟨2,0x1544dfa2a0892dcc78,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013002]⟩,⟨2,0x92e2244ebd3bdf8dde,0x1110010002111,[.raw 2 0x15f7fd5 8 0x135020b04013c02]⟩,⟨2,0x37233586e5af05f838,0x110010001112,[.raw 2 0x35f7f57 15 0x1350131012e061933012b012a1907]⟩,⟨2,0xd2d524fb4a096266c,0x110010002111,[.raw 2 0x35f7fd5 10 0x1350131012e06013302]⟩,⟨2,0x1ca6684bb3f6855cc,0x100100211100,[.raw 2 0x37dfd5f 15 0x12e0219331931192d012b012a190b]⟩,⟨2,0x27b64bcf6a9ae23148,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x39576f22b990b2b4fe,0x1010010001112,[.raw 2 0x1df7f57 11 0x13502192c012b012a1907]⟩,⟨2,0x7ad56b2faae3c8edc,0x1011011002011,[.raw 2 0x1d75ff5 10 0x1350133013106012e02]⟩,⟨2,0x6e0ed01f5946dc09c2,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x547fbe3d620f75fee,0x1110010020111,[.raw 2 0x15f7fd5 32 0x233723362330232f412e1e2d082b021a0c183610020f280e360d01cd1b013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1722.length) := [(0x416b8dc2f9fcdef0,13,16),(0x13338a8602021f93c4,13,43),(0xcc1d27e343e6a59668,13,49),(0x5d76b2ca6efc307354,13,53),(0x10f96533450575c6e14,15,16),(0x1cb179619d68788ee0,16,24),(0x5b9dc7d96b3058a058,16,30),(0x5feeabcc0502a79766,16,33),(0x2dcb38abc0d70962b,16,38),(0x404adfe273d076912a,16,43),(0x11399233a36a08ce5d8,16,45),(0xbedd7e61aff20bf66b,16,54),(0x14ae14268d76534ac0a,17,58),(0xe0c2e13a0e499853c,18,46),(0xbd28a20bda6826f4fe,18,55),(0x11161335aea6264b678,20,25),(0x18efaa8cb80de67b9bc,20,45),(0x6aa4a8145c9e75875a,20,46),(0x63fbeb85bce6d210e4,24,39),(0x489ffb0ca8d2473a4,24,43),(0x11b3f0c88621cd74b32,24,55),(0xff0fdd08498ea2bbd4,24,57),(0x19f8516e1771806d4c2,26,53),(0x313ae96c9bc4732ef0,28,46),(0x19f6111a8616f8b1f14,29,30),(0x7232fcc218a385bb8,29,38),(0x9d36d555b886f38b6,29,43),(0x182135f497fdf4d3962,29,46),(0x9aa75dcb09c3038f26,29,48),(0xf3a51ab95e5630f3aa,30,53),(0x3de1f800593321b5fc,30,57),(0x1071f3c6a9395ed49c2,31,53),(0x304eff9de7151e90ce,31,57),(0x4065cd2c2e7c866b0,34,38),(0x1ae7ed2540580d3d62,34,43),(0x23afeefca7b319ca98,36,42),(0x23851e0fa1750994c,38,49),(0x14a97c3e564e2bc06f,38,52),(0x1737f0f601188ce07f,38,53),(0x4908a638fb8604fdf,38,57),(0x47510b5d9b4273251,38,58),(0x6fb8a50d29484603c4,38,60),(0x2da99f963a0676cd5,40,43),(0x28e56d90fc3d96497,40,46),(0x5dd7b4eb203f083722,40,49),(0x1bd9dc6308545c4194,40,53),(0xa3998a5ad5829af45,40,55),(0x93340aabb08e31972,40,58),(0x4351ac7c5a1d19e292,40,60),(0x1e8c496b81d9dd8ad,41,43),(0x11fd2c40b015f0c5bc,41,49),(0xa68af7c193e191905,41,52),(0x40b8243a47bd3d5afc,41,53),(0x3d902ffa379abf509e,41,55),(0x985981a61ac6fe52e,41,58),(0x56d405c7193ce4f6f4,41,60),(0x1940bb2b919d1f44,42,46),(0x5eb43a2cfaef018dc1,42,49),(0x16acaaa7b7c20ff3c7,42,52),(0x13ae6406d7656bbbab,42,58),(0x41f349fda526fdfe9,43,43),(0x2791d44229c8ebc29e,43,49),(0x21af999661e072cad9,43,51),(0x333571e9b5a87478b4,43,58),(0x180602b2dd33a461d9,43,60),(0x2920f868b523cf01bcd,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1722 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1722

namespace W113Vega13.C08.N1725
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1725
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1725.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x640d2ba50dbbc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x23c714973f50e,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x4deaa3335f840,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x1f50139cb93f4,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020133012f012e06]⟩,⟨2,0x11766ce26d510,0x1001101112000,[.raw 2 0x1f5d5ff 10 0x1330201350131012e06]⟩,⟨2,0xbd8a3d54fc8c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0xf139d145c444,0x1002101111000,[.raw 2 0x1fdd57f 10 0x133020131012f012e06]⟩,⟨2,0xa970d467b15ea,0x110010002111,[.raw 2 0x35f7fd5 10 0x1350131012e06013302]⟩,⟨2,0x486a5bdf7dcfe,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a0128192514130a1214117d0f013902]⟩,⟨2,0xea5810311930,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1c37b18e3e23e,0x10010201110,[.raw 2 0x3df7f57 19 0x13902032b022a0128192514130a1214117d0f]⟩,⟨2,0xf5c5ee3ce9da,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1725.length) := [(0xa1bead25144a,1,38),(0xd9a600ebb55ba,11,53),(0x6f5fd0a60f42cc,12,46),(0x16d06032527816,12,53),(0x2eca8e3448d80,13,16),(0xa79e91ce0a300,13,29),(0xb212d2b6f0098,13,34),(0x776fbbed263e,13,43),(0x769f4e7195df0,13,51),(0x3e5498f9743b8,13,52),(0xa1d58a5b27bac,13,53),(0xcae2c6a43034,13,55),(0x248cff8beb9e2,14,53),(0x380766b2388954,16,35),(0x1f756508aebfe,16,43),(0x809c71926d44a,16,46),(0x18c65bba01d002,16,53),(0xb10dc3ed53280,16,54),(0x5b0a5ed86c682,16,56),(0x3a8fa55502ef8,16,57),(0xfa9373255cc0c,18,46),(0x4bf89d0f30e58,20,57),(0x2cafb57eb96b2,21,49),(0x3c8c00eec4e68,24,24),(0x1443bda693c4c,24,29),(0x119a02015af48,24,31),(0x2c3cc71887da00,24,36),(0x29797509ebe8a,24,51),(0x32256bd6c6a9aa,24,57),(0x357b112fbb96c,25,29),(0xa0804cee4ef64,25,34),(0x7f5d0a7f40ea,25,43),(0xa0da59db7656,25,49),(0x13f1dc33a0144,25,52),(0x7bf82489bf528,27,36),(0x824bd53499278,27,49),(0x2db5014ae2c178,29,36),(0x241c1005e39108,29,46),(0x1c31da2386ef8e,29,49),(0xb5a530c67bafa,29,53),(0xd0d268f3a104,29,54),(0x4aff8d631b7b6,29,55),(0x2564505e99ed9a,29,57),(0xf15fa380d91b4,31,36),(0x470bf3052cccc,31,49),(0x2e4029085b9ce,32,46),(0x5c33e9dbf44c,32,55),(0x344bbac994f31e,35,53),(0x4ea7e20f6ddf5c,36,36),(0x2f1aa91d0461e4,36,39),(0xb3e90bb067a8,36,43),(0x1e87b6b753d81a,36,44),(0xf0d435aacfa3a,36,46),(0x2d87ae799fe070,36,49),(0x4d6be191516aea,36,57),(0x174759e39ba7e,38,49),(0x53fb5ecae4d7a,38,51),(0x2b72496c8c93,38,57),(0x7ef2bcb8689e,40,51),(0x884d770f5db6,42,46),(0x240877cfe6a0,43,43),(0xdb32a7923f34,43,44),(0xc81b060d6d4f,43,49),(0x30d77c279a0ee,43,51),(0xcaa91bdc62b8,43,52),(0x3020acc407848,43,55),(0x4c15b04f39b05,44,51),(0xbb9bcc9b73c0c,45,53),(0x7655b0e5e8e24,45,55),(0x1011c9e7168e1a,46,46),(0x1f0b24e38beb33,46,50),(0x9fbb092740e4e,46,51),(0x1e9c4a1c70c08,47,49),(0xb0607872cab6f,47,56),(0x3e8423cfe7909,48,49),(0x135db84fb4fa0a,49,57),(0x13d833a2da496,51,57),(0x69c89b682b373,53,55),(0x3e183439897b5,55,55),(0x1e0bd83873bb28,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1725 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1725

namespace W113Vega13.C08.N1726
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1726
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1726.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2bab4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,33040,0x100100211100,[.raw 2 0x37dfd5f 28 0x12e027d3701af347d3301af2d012b01284b255a1d14192815029315]⟩,⟨2,50364,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,92109,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,7114,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12f020604012e02]⟩,⟨2,32384,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,95171,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,65424,0x110010002111,[.raw 2 0x35f7fd5 10 0x1350131012e06013302]⟩,⟨2,45616,0x112010000111,[.raw 2 0x35f7fd5 10 0x131012f012e06013302]⟩,⟨2,39508,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,91955,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020139022304]⟩,⟨2,29953,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,46243,0x2101101010001,[.raw 2 0x375ddfd 6 0x13902012d02]⟩,⟨2,0x1bdd8,0x1101201010001,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,78116,0x1101001210001,[.raw 2 0x177ddfd 8 0x139022304012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1726.length) := [(685,0,0),(2045,0,1),(2496,0,2),(1742,0,3),(1041,0,4),(2044,0,5),(2532,0,6),(2320,0,7),(2709,0,8),(2118,0,9),(2322,0,10),(1819,0,11),(1842,0,12),(847,1,1),(2151,1,2),(1771,1,3),(1942,1,4),(1973,1,5),(2257,1,6),(2165,1,7),(2448,1,8),(2049,1,9),(2085,1,10),(1624,1,11),(1533,1,12),(61238,1,39),(21970,1,43),(802,2,2),(2360,2,3),(2862,2,4),(2023,2,5),(1628,2,6),(1821,2,7),(1312,2,8),(2089,2,9),(1840,2,10),(2415,2,11),(2335,2,12),(833,3,3),(1506,3,4),(2027,3,5),(2428,3,6),(2189,3,7),(2796,3,8),(1935,3,9),(2198,3,10),(1563,3,11),(1627,3,12),(184,4,4),(2030,4,5),(2879,4,6),(2322,4,7),(3404,4,8),(1917,4,9),(2469,4,10),(1658,4,11),(1802,4,12),(1013,5,5),(2102,5,6),(1973,5,7),(2153,5,8),(1991,5,9),(2032,5,10),(2067,5,11),(2069,5,12),(741,6,6),(1938,6,7),(1123,6,8),(2134,6,9),(1828,6,10),(2303,6,11),(2290,6,12),(834,7,7),(1751,7,8),(1949,7,9),(1874,7,10),(2609,7,11),(2592,7,12),(248,8,8),(2169,8,9),(1691,8,10),(2814,8,11),(2751,8,12),(970,9,9),(2004,9,10),(2083,9,11),(2167,9,12),(943,10,10),(2253,10,11),(2202,10,12),(345,11,11),(767,11,12),(448,12,12),(7710,12,43),(0x1add37,12,53),(3207,13,29),(0x6eaed,13,35),(0x37d5e,13,52),(79134,13,55),(38671,15,51),(62869,16,43),(9521,18,43),(94007,24,29),(0x682e0,24,45),(0x24763,24,49),(50178,24,50),(0x24595,24,51),(97322,25,29),(0x25bab,25,52),(0x44652,25,55),(0xae580,29,36),(0x21e8e,29,45),(0x61c6d,29,49),(0x2f209,29,54),(96422,29,56),(39355,31,45),(0x6698a,32,46),(0x2df86,32,53),(1270,34,43),(0xec99c,34,54),(0x15f32a,35,36),(0xb8549,35,51),(0xc72ff,36,44),(0xf867a,36,45),(0x2e2417,36,46),(0x81aca,36,47),(0x175f89,36,49),(0x12d70f,36,54),(0xb34ce,36,56),(0x3c40b,37,46),(0x413a3,37,51),(0x46f30,37,53),(20355,38,53),(20946,38,56),(0x184d34,39,45),(0xe9ce9,39,49),(29157,40,51),(3264,41,51),(3752,43,43),(0x1b3da,43,49),(0x1a78e,43,51),(6878,43,52),(33246,43,53),(5613,43,55),(42268,43,57),(0x3260f,45,53),(70376,45,54),(0x5dc35,45,56),(0x1c098,46,48),(52131,46,50),(0x8a72d,46,51),(0x1e46e,46,52),(0x45667,46,54),(0x40415,47,53),(0xc4f56,49,49),(0x1c6f7e,49,54),(0x428a2,49,55),(0xeed91,51,51),(0x490f3,51,57),(0x23d99,53,55),(0x875d3,54,55),(0x41626,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(480,![9,13,-11,13,11,-1,-8,-19,-22,-4,-7,40,38]),(94327,![3,-4,0,-1,-1,2,-1,1,-2,0,-3,0,1]),(0x1c1c4,![1,0,2,1,-2,0,1,-3,-2,1,-2,4,4]),(804,![16,7,-18,18,38,4,-25,3,-40,9,-7,3,2]),(210,![12,-40,-38,18,18,-22,38,-20,22,35,-7,10,-10])]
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
theorem conclusion : AffineWireTree.Solves t1726 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1726

namespace W113Vega13.C08.N1729
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1729
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1729.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x16fb7bbd6e9a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x7ae4ced9550,0x1000120111100,[.raw 2 0x1fdf55f 28 0x323a37390535322d022b6e240221162004192e18020f01aa17013102]⟩,⟨2,0x5cbd20c844a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x719130a85c0,0x110010002111,[.raw 2 0x35f7fd5 10 0x1350131012e06013302]⟩,⟨2,0xd260932f152,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x64abf84559c,0x112010000111,[.raw 2 0x35f7fd5 10 0x131012f012e06013302]⟩,⟨2,0x3facbbdebec,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x33846ff66e8,0x110210000111,[.raw 2 0x35f7fd5 12 0x131012f012e022408013302]⟩,⟨2,0x24ee5098e5c,0x1001100111200,[.raw 2 0x1f5f57f 10 0x133012f012e06013002]⟩,⟨2,0x32721d8fcc,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x1fd65def5f6,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xeb30cf9b38a,0x121101010001,[.raw 2 0x375ddfd 27 0x1939323832331932322f192e022b012801260a20281d7d17012d02]⟩,⟨2,0x16597c40b15e,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xc395b211202,0x1001021010011,[.raw 2 0x1f7ddf5 39 0x13a0202c53905bc3803902e0c2b012a012802f7270182200a1f0a16018214018210140f08cc1b]⟩,⟨2,0xd62a89c90,0x1101021010001,[.raw 2 0x177ddfd 12 0x13a0138012e020c08012702]⟩,⟨2,0x1a7d2996828,0x1001010111002,[.raw 2 0x1f7757f 16 0x13a013801350133012e02220c013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1729.length) := [(0x8202f4ff1c9c,1,14),(0x536a8e6f462,1,38),(0x1369774ad70,1,40),(0x3933df7a742,1,41),(0x3295616bcd2,1,42),(0x470e359139c,1,43),(0x157ac9d558e6,12,44),(0x76d41a86578,13,44),(0x197bd635ed44,13,51),(0x4882e9d8dbe6,13,53),(0xb671904d586,14,44),(0x2b568c3bda4a,14,49),(0x2e1f4baaed92,14,52),(0x9deb88efd78,16,36),(0x1dffca1cdd6,16,43),(0x8acb62f2798,16,45),(0x2fc22f6b7b3e,16,46),(0x478e1c9a6284,16,53),(0x258ef0803c8,17,17),(0x1e02b8a6aa6c,17,53),(0x82e3e301e1a,18,44),(0x22a8e954b0a,18,45),(0x5518b657d11c,18,46),(0x27b6ee063c1e,18,51),(0x25ebe1c8d352,19,45),(0x31844161c8c,19,53),(0x27a945cd81ae,20,56),(0x172956e65aa0,20,58),(0x2adb88dc1dd6,22,53),(0x122609233606,23,56),(0x150e03da482,23,58),(0x60829e2f2b6,24,39),(0x10b6a1ea44e,24,56),(0x48ea86ed69d0,25,51),(0x8b0cf5a2426,25,56),(0x20996d42c7b0,25,57),(0x3305be74436,25,58),(0xe63ab68c686,26,51),(0x140e118ee94,26,53),(0x17ad73e9f312,26,56),(0x25cc966a7218,27,56),(0x15b24eb2c562,27,58),(0x7bbab308ef0,29,29),(0x21453d09b930,29,36),(0x2d6eee9bdbd0,29,45),(0x5b71afed5ebe,29,46),(0x23a807b17ce,29,49),(0x26bebcc04b66,29,56),(0x62c090a89a90,29,58),(0x17b6396b75e0,30,53),(0x3f6b7a2f684,31,31),(0x14663089968a,32,53),(0x41158aa6c102,35,53),(0x297b1745f086,35,57),(0x1050ccf3bb14,36,36),(0x113c7058b5f,38,46),(0xb1c5ea28e166,39,39),(0x24386890cd0a,39,58),(0x3120f310e9,40,46),(0x1aa9694363b,40,51),(0xb9de1b84ed8,42,46),(0xba91d35fb9,43,43),(0x375b221ff5b,43,44),(0x7619e262a99,43,45),(0xf75ce7a4ebe,43,49),(0x7b562b7a146,43,51),(0x8ea3921d717,43,57),(0x277b0984b97,43,58),(0x23f92c85f04f,44,54),(0x2ce70d0a8bb2,45,57),(0x63998aeb2193,49,50),(0x13c5425ff594,49,54),(0xf8173d02326,52,52),(0x21635b9759d4,52,57),(0x38e504cb4f0e,52,58),(0x50e1ee460412,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1729 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1729

namespace W113Vega13.C08.N1730
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1730
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1730.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,59854,0x1000120111100,[.raw 2 0x1fdf55f 28 0x373932360535322d022b6e240221022018192e18020f01aa17013102]⟩,⟨2,0x24e1e,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x1d13c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,32496,0x110012000101,[.raw 2 0x35f7fdd 12 0x13801360134060133020104]⟩,⟨2,0x2f02c,0x110010002111,[.raw 2 0x35f7fd5 10 0x1350131012e06013302]⟩,⟨2,9128,0x110010001102,[.raw 2 0x35f7f5f 27 0x1380135012e060196337d32062b012a0a213c193c143c1302ac11]⟩,⟨2,48301,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,3278,0x1001101112000,[.raw 2 0x1f5d5ff 10 0x1330201350131012e06]⟩,⟨2,62604,0x1021011010011,[.raw 2 0x1f75df5 35 0x64387d3601fa356433642f7d2d012b0626642401821d0196191e18320d03db1b013a02]⟩,⟨2,34926,0x1001011210001,[.raw 2 0x1f75dfd 30 0x29338029334019633102b152601d219321732153212079d13013a020104]⟩,⟨2,15404,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013a02]⟩,⟨2,97968,0x110100201100,[.raw 2 0x35dff5f 23 0x13a0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,4512,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1cbcb,0x121101010001,[.raw 2 0x375ddfd 36 0x1af3a193902de3801c83302c53201af2f152b0628142602d41d3c183c12099719012d02]⟩,⟨2,51097,0x1020010101110,[.raw 2 0x1ff7757 36 0x12d0201af3a193902de3801c83302c53201af2f152b0628142602d41d3c183c12099719]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1730.length) := [(4004,0,0),(7686,0,1),(7734,0,2),(7728,0,3),(7919,0,4),(7757,0,5),(7717,0,6),(7743,0,7),(7681,0,8),(7653,0,9),(7682,0,10),(7677,0,11),(7756,0,12),(3895,1,1),(7774,1,2),(7806,1,3),(7707,1,4),(7783,1,5),(7827,1,6),(7783,1,7),(7769,1,8),(7841,1,9),(7760,1,10),(7765,1,11),(7802,1,12),(0x7a672,1,14),(0x23c50,1,21),(0x1fe6c6,1,36),(22226,1,41),(41171,1,43),(0x86471,1,50),(0x53323,1,54),(3893,2,2),(7776,2,3),(7757,2,4),(7769,2,5),(7759,2,6),(7767,2,7),(7812,2,8),(7796,2,9),(7786,2,10),(7787,2,11),(7794,2,12),(3895,3,3),(7821,3,4),(7789,3,5),(7769,3,6),(7743,3,7),(7828,3,8),(7802,3,9),(7768,3,10),(7781,3,11),(7794,3,12),(44890,3,43),(0x381a25,3,45),(0x32ec5,3,53),(3920,4,4),(7810,4,5),(7696,4,6),(7698,4,7),(7766,4,8),(7624,4,9),(7717,4,10),(7712,4,11),(7761,4,12),(3883,5,5),(7784,5,6),(7760,5,7),(7817,5,8),(7811,5,9),(7765,5,10),(7766,5,11),(7771,5,12),(3923,6,6),(7784,6,7),(7758,6,8),(7838,6,9),(7779,6,10),(7768,6,11),(7787,6,12),(3898,7,7),(7749,7,8),(7811,7,9),(7793,7,10),(7814,7,11),(7781,7,12),(3921,8,8),(7806,8,9),(7781,8,10),(7788,8,11),(7774,8,12),(3915,9,9),(7815,9,10),(7816,9,11),(7814,9,12),(3904,10,10),(7803,10,11),(7786,10,12),(3890,11,11),(7773,11,12),(3887,12,12),(0x1c8763,12,46),(0x9543e,12,53),(4052,13,43),(0xae612,13,51),(0x33920,13,53),(0x2c6e3,15,53),(14701,16,43),(0x4cfe5,16,53),(0x3329a,17,46),(0x4bd09,17,53),(0x671f5,19,46),(0x58d55,20,46),(54054,21,49),(1294,22,56),(0x30f9e,23,53),(0x5af31,24,39),(6625,24,43),(0xc7f93,24,51),(25458,24,52),(29308,24,58),(0x6ae06,25,51),(0x3ae12,25,52),(72171,25,53),(0x464d4,25,58),(10306,26,51),(49516,26,53),(0x21689,29,36),(19557,29,43),(93505,29,44),(0x10e889,29,45),(0x548b8,29,46),(0xb978b,29,49),(48237,31,53),(0xca2c7,32,51),(0x221d7,35,51),(0x102ae8,35,53),(17185,35,55),(0x102bde,35,56),(0x1b76ab,35,57),(0x1eebeb,36,39),(39930,36,43),(0x1b4070,36,46),(20470,36,47),(0xa5950,36,58),(0x2f1a3,39,39),(0xe9dba,39,56),(4088,40,51),(5555,42,46),(4278,43,43),(6948,43,44),(0x1937b,43,49),(43992,43,51),(38773,43,57),(0x198a7,44,51),(0x255153,45,52),(0x12dae0,45,58),(0x10f78f,46,58),(0x1b2fa,51,51),(9236,52,54),(0x188b0,53,57),(0x2dd47,54,57),(0x1317d4,54,58),(0x611d6,55,58),(15014,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(47088,![0,0,2,0,-2,-1,1,3,3,1,-2,-4,-4]),(10235,![1,0,-4,0,4,-1,-3,2,1,-1,1,-2,-2])]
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
theorem conclusion : AffineWireTree.Solves t1730 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1730

namespace W113Vega13.C08.N1731
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1731
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1731.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x142bbdee19a58525877e,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0x9c29c6b87dcaed6828e,0x1000110121100,[.raw 2 0x1fd775f 29 0x53805360535053405330a2e052d142402190618020d14170139020b04]⟩,⟨2,0x11dadfe3fe5081bb96e2,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020133012f012e06]⟩,⟨2,0xe420023e7ce9195e1a0,0x1100100121100,[.raw 2 0x17df75f 10 0x12e020c040139020704]⟩,⟨2,0xb983d1485fc7166d12c6,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x6ad61750de66c71fad0,0x1001100111200,[.raw 2 0x1f5f57f 10 0x133012f012e06013002]⟩,⟨2,0x30c32bf2053b0ea29af4,0x1000120111100,[.raw 2 0x1fdf55f 27 0x53805360535053405330a2e052d142402190618020d1417013102]⟩,⟨2,0x440f2e9d89765cc33574,0x111001020001,[.raw 2 0x357dffd 27 0x1390138012e020c0805360535052e0a2404190418021014010f11]⟩,⟨2,0xee509868cc31f7f5dd9e,0x110010002111,[.raw 2 0x35f7fd5 10 0x1350131012e06013302]⟩,⟨2,0x1b56622b919fe7d799c4,0x1011211000011,[.raw 2 0x1d75ff5 12 0x1330131012f022408012e02]⟩,⟨2,0x165d026387acec859ea08,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0xebcd586ac643707ecf28,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x1efb1e37aaaf500d8d82,0x110110001102,[.raw 2 0x35d7f5f 31 0x14380f35052f142e1424021f021d021802140212141501390134012c020c08]⟩,⟨2,0x2cae3805dd48a16603d2,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013002]⟩,⟨2,0x1ebcbe9e7f3df29ba00c,0x1001101211000,[.raw 2 0x1f5dd7f 8 0x133020130022204]⟩,⟨2,0x15b184de19ba262b3c30,0x1002101111000,[.raw 2 0x1fdd57f 10 0x133020131012f012e06]⟩,⟨2,0xf5a682c7cc6375c37ce,0x112011000001,[.raw 2 0x35f5ffd 12 0x138020133012f012e020108]⟩,⟨2,0x38440e23ee94af61ff46,0x111021000001,[.raw 2 0x357dffd 21 0x1380205360535052e0a2404190418021014010f11]⟩,⟨2,0x38fd57e85590d3532a34,0x112010000101,[.raw 2 0x35f7fdd 12 0x138012f012e060133020104]⟩,⟨2,0x7801b5510e28b6177b9a,0x121001010001,[.raw 2 0x377ddfd 29 0x1390138012e020c08192d322404210219021702150e140410020f4113]⟩,⟨2,0x6dd521e301760b2d752e,0x121001010011,[.raw 2 0x377ddf5 18 0x139020b0401380133012f012e012d02240c]⟩,⟨2,0x192e61c6fdae84321b80,0x1121001010001,[.raw 2 0x177ddfd 12 0x1390138012e040c08012702]⟩,⟨2,0xaea8467ec1c5b470ea1e,0x1020110101100,[.raw 2 0x1fd775f 18 0x1380133012f012e012d02240c0139020b04]⟩,⟨2,0x915e0135e18afb47578c,0x120101010001,[.raw 2 0x37dddfd 16 0x1390138012e0224020c0a012d020904]⟩,⟨2,0xb7589c17f291cb0f6b2c,0x10110201110,[.raw 2 0x3dd7f57 16 0x12702013901380134012e012c040c0c]⟩,⟨2,0x3743c54fb49a8e36d1d8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x13beb480b1394a3f434ea,0x1001001210001,[.raw 2 0x1f7ddfd 38 0x139013801340133012e020c0c7d317d2e052b361e021d021c021b041a32143610020f028917]⟩,⟨2,0xa67b36754f71f4993be,0x110111001012,[.raw 2 0x35d5f77 24 0x1350131012c0224080139013801340133012f022e020c0e]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1731.length) := [(0x15513420430a13ac6bbc,1,43),(0x492221fdf72164780c50,13,29),(0x1d792c43b8487821f4c6,13,43),(0x397b5692c63c33014d54c,13,49),(0x1589a5a95ac1b6529530e,13,53),(0x40bd2c49f8b2cb57a484,14,31),(0x45fd58ed79bd061300e86,14,53),(0x1b0a33ed8b0b9657aac00,16,16),(0x5ec32cf6dfa3285c9fe6,16,43),(0x5f76e0b50955d15ba8fa,16,45),(0x2baa700e2410dce7b9af8,16,46),(0x29a916d15883a6a4cccb8,16,53),(0xb5d3844a1dd44d570318,17,17),(0x475b4efa7e4c9da217ce,17,44),(0x242865991107004a5b4c,18,18),(0xa7bda161a3960ef0d9c,18,53),(0x8c58d165891434bdfbfc,20,30),(0x10c72f7d819815a833c82,21,56),(0xd854498d5f5408806e10,22,36),(0x305a6f9835e2216a79c8,22,52),(0x530ebb539e48a0af7934,23,52),(0x3f614ce850826d2cdaba,23,57),(0xc96b9529990a17e9b476,24,39),(0x184155dc0bfcf9949e846,24,45),(0xd68be9d656d492e63350,24,51),(0x1ba4bc07d456994afccbe,24,52),(0x28f2893efe98b137182be,24,57),(0x45d75f2d4c3a233b2340,25,25),(0x1bdaae405a49f98d3df4,25,43),(0x7ff80f072297003e0f2e,26,52),(0xb2340d22c058b312880,26,53),(0x201593ccb8d3642ece40,28,51),(0x6fe2594b5187452be9b4,29,29),(0xfbe1df8881ed78156638,30,56),(0x13b8a8eeb34f275b64c10,31,45),(0xf51c1f1244a88e6cc0be,31,56),(0x467b78782ba3268557b52,31,57),(0x48b62ee0386de5dfe0af0,32,36),(0x2867d7f0607171650ac66,33,46),(0x3a3217f991c82040bb84,33,49),(0x451f148fa8bf2b6c8914,33,55),(0x1f8826cdb45e844b7cca,36,42),(0x4cd63a590a6351b29a3a,36,43),(0x21a3b0bed5e6507e3b8a,38,46),(0x32005412bdd2936f12ce,38,49),(0x33537958e1409dbc5bc2,38,56),(0x5bc0da788ca9f9efdd344,39,39),(0x6a3793606be664d833f4,40,46),(0xc1da213438d743680195,40,51),(0xfbb32602ed7ec7042e8,40,52),(0x8ad231fcc191e76c4a66,40,53),(0x459571471c6c6650226,40,56),(0x1b051dcefc79f8fa7e05,41,46),(0x2db93a6f2a4806505e28,41,56),(0x462d10cb28f5a389908e,41,57),(0x57f0ff51aa78e14ae651,42,46),(0x1e5ad5170a18984124ac,42,52),(0x2208c6213b00a0ef375e,42,53),(0x2e897a65e6fde360fe9f,42,56),(0x64fba49342f0f8e6bec,43,43),(0x4356366dcca8893e4f1d,43,44),(0x4a23fa231aefb9a9cfe,43,49),(0x1b42e4eb945b07906a9a,43,51),(0x8bb245cb6b33d83afc13,43,55)]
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
theorem conclusion : AffineWireTree.Solves t1731 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1731

namespace W113Vega13.C08.N1732
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1732
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1732.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1b16c,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x41b30,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x23f75,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,13237,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x18f24,0x112010000111,[.raw 2 0x35f7fd5 10 0x131012f012e06013302]⟩,⟨2,20672,0x110010002111,[.raw 2 0x35f7fd5 10 0x1350131012e06013302]⟩,⟨2,57418,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f02012e020604]⟩,⟨2,7908,0x110010001112,[.raw 2 0x35f7f57 15 0x1350131012e061933012b012a1907]⟩,⟨2,94991,0x1001101112000,[.raw 2 0x1f5d5ff 10 0x1330201350131012e06]⟩,⟨2,50913,0x1011011200011,[.raw 2 0x1d75ff5 28 0x32364b3332324b31642d022b022819250a1d0a191e1501af17012e02]⟩,⟨2,4256,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,34864,0x1001010210001,[.raw 2 0x1f77dfd 15 0x1936012b012619070132012d012c06]⟩,⟨2,14091,0x1001010110002,[.raw 2 0x1f775ff 15 0x1936012b0126190701350132012c06]⟩,⟨2,72091,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1732.length) := [(18566,0,0),(36894,0,1),(36782,0,2),(37435,0,3),(37476,0,4),(37408,0,5),(37231,0,6),(37359,0,7),(37187,0,8),(37137,0,9),(37543,0,10),(37466,0,11),(37465,0,12),(18417,1,1),(37097,1,2),(37356,1,3),(36957,1,4),(37286,1,5),(37182,1,6),(38038,1,7),(37698,1,8),(37196,1,9),(37549,1,10),(36577,1,11),(36494,1,12),(0x492fd,1,29),(76410,1,40),(18037,2,2),(37307,2,3),(38280,2,4),(37233,2,5),(36511,2,6),(38064,2,7),(36859,2,8),(36786,2,9),(38012,2,10),(37456,2,11),(37274,2,12),(18528,3,3),(37201,3,4),(37094,3,5),(37206,3,6),(37087,3,7),(37137,3,8),(37236,3,9),(37019,3,10),(37111,3,11),(37107,3,12),(58179,3,36),(21436,3,43),(17984,4,4),(37311,4,5),(37989,4,6),(36752,4,7),(37793,4,8),(37700,4,9),(36521,4,10),(36765,4,11),(36926,4,12),(0x164796,4,51),(18548,5,5),(37186,5,6),(37110,5,7),(37141,5,8),(37199,5,9),(37100,5,10),(37161,5,11),(37122,5,12),(18373,6,6),(37627,6,7),(36942,6,8),(36897,6,9),(37618,6,10),(37204,6,11),(37183,6,12),(17936,7,7),(36852,7,8),(37469,7,9),(36619,7,10),(38089,7,11),(38116,7,12),(18290,8,8),(37104,8,9),(37315,8,10),(37958,8,11),(37990,8,12),(18509,9,9),(37467,9,10),(37260,9,11),(37213,9,12),(18337,10,10),(37138,10,11),(37189,10,12),(17879,11,11),(35795,11,12),(17880,12,12),(0x2b9287,12,45),(0x381f7b,12,46),(0x1fd0bc,12,54),(32118,13,44),(0x277a8,13,45),(35560,13,49),(48777,13,51),(0x74a6e,13,53),(0x1e332,13,54),(0x4cfc3,14,54),(31865,15,51),(27243,16,43),(0x1e142,16,45),(35541,17,51),(0x1c792,17,54),(17422,18,51),(0x61318,19,46),(13035,19,53),(33016,20,25),(48253,20,30),(48203,20,31),(0xcc0ab,20,36),(5200,22,53),(23084,24,32),(0x9a73c,24,49),(0x41866,24,51),(0xc835a,24,54),(0x721e9,25,29),(45279,25,32),(0x408d4,25,51),(54222,25,53),(0x80bfc,25,54),(0x2d62a,26,51),(0x764f3,26,53),(42237,27,53),(0x356fc,29,36),(7073,29,43),(93656,29,45),(0x90aad,29,46),(0x129088,29,49),(0x31808,29,53),(0x6ff16,32,36),(0x1e204,32,39),(8941,32,43),(48630,32,54),(86590,33,53),(0xc497f,34,45),(0x174f9b,34,46),(0x135179,35,54),(0x19b1f,36,39),(87131,36,43),(0xdfbf7,36,44),(0x100c36,36,46),(0x12f1d0,36,49),(25237,38,45),(12167,38,49),(6576,38,54),(0xe1028,39,39),(3864,40,43),(20622,40,49),(1657,40,54),(23348,41,53),(2252,43,46),(21381,43,54),(31406,44,51),(0xeede2,45,46),(0x5990e,46,46),(0x8c63b,49,49),(0x1167e1,51,51),(0x116b03,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(552,![1,24,28,-2,-21,-1,16,-40,-9,10,-18,27,29]),(318,![8,-11,33,-3,-40,-1,18,3,27,12,-18,-36,-33])]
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
theorem conclusion : AffineWireTree.Solves t1732 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1732

namespace W113Vega13.C08.N1737
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1737
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1737.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1b28cbd9884affa8dd4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0xb3c4bdedc360346a58c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x56fc2ab9337b35aeb44,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x14805d9cb01f93624fc0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0xadaf75be51b853887a4,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020133012f012e06]⟩,⟨2,0x2afa06e3e45011ce5cc,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x5c2b0f8f4b523bdc100,0x1012010001111,[.raw 2 0x1df7f55 10 0x138012f012d06013502]⟩,⟨2,0x42afb85f922424efd28,0x110010200111,[.raw 2 0x35f7fd5 8 0x130022204013302]⟩,⟨2,0x13e49b21198aecbb7b9c,0x110210000111,[.raw 2 0x35f7fd5 12 0x131012f012e022408013302]⟩,⟨2,0xfabdddb8ed05c3a7db8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013002]⟩,⟨2,0xa3538b222fa522654f0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x80f3691ba550b990094,0x1001100111200,[.raw 2 0x1f5f57f 10 0x133012f012e06013002]⟩,⟨2,0x8853ddb91b0c7ec38d4,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x448ec9d43a37645bdb4,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f02012e020604]⟩,⟨2,0x16f2e2b7e6c46de3a424,0x101101012001,[.raw 2 0x375ddfd 6 0x13802012d02]⟩,⟨2,0x1654ae0294dafc2583c,0x1011001020011,[.raw 2 0x1d7dff5 12 0x1390133012f06012e020704]⟩,⟨2,0x1a472235a32005985cd4,0x110001020011,[.raw 2 0x35fdff5 26 0x13902012a01290128032614210a1f1e1a66180a140a13029815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1737.length) := [(0x35fd0d2129bea254d08,3,40),(0x117b617b409c1ee5f718,3,43),(0x5dcb98fda744072a7814,12,55),(0x6fef59f017b824a43da8,12,56),(0x2afbc6c4921b6492b8,13,52),(0x678bef2ab3d47e49e44,15,45),(0xa72f0b485e80ee836ac4,16,45),(0x19eec6b870cda3709108,16,46),(0x439e3122bbe801962118,16,52),(0x5a27e6fc99313ac59fbc,16,56),(0x885dd52cf6d7cfc03178,16,57),(0x69f84e285c4a6b192f4,17,52),(0x1398dd37d18d71141428,18,52),(0x1ed239a9ffb604191f5c,18,55),(0x19ff37069d4352dcfd28,19,46),(0x10179f6c594d2f140ce0,19,52),(0x227dd88883a0d8582390,20,45),(0x62fb75a43704f91aabdc,20,46),(0x17c6b302be6f85f3cab8,22,57),(0xa33f6d0850c397690ec,24,39),(0x3ad7c09fca99e5293d0,24,43),(0x12967089355b942e3188,25,34),(0x36fe429e388c6a63c208,27,36),(0x646056f0906a825e87b8,27,49),(0x193563d350037ede8788,28,36),(0x3cb93e127bd61266e4dc,28,57),(0x28de2d464028f1f70588,29,49),(0x193c75101fb123a21a88,29,52),(0x3e7b593c45198b7022d4,29,57),(0x31121c4fc298f9fd64f8,30,36),(0x2a2c8deb65771e93588,30,57),(0xeb94cf2d33b23a0e608,31,54),(0x36c0f4fcd26c629c704,31,57),(0x1c0f9ed97d46ddc4c558,32,36),(0x1966591dce7ce64fa9c,34,38),(0xb4bb7a58cee19be2768,34,40),(0x5f85aa8e772fb47d568,34,43),(0x11bc08ed8eae1c2041144,34,51),(0x9936125055b58682168,36,38),(0x1cf8f4c873f33d2795314,36,39),(0x1c703bfcc87e47a81968,36,43),(0x149a7d4f97ccf41a41d81,39,49),(0x14e398f2986cab3c646c,39,53),(0x45be23978f7a88108,40,40),(0x45057dcd3d329d140,40,43),(0x6f3b0147ef38b7334,40,54),(0x208ef6f3f57e75d0178,40,55),(0x25a8d8c44bfe79a8280,40,56),(0x49617f08e56a9af461a,42,57),(0x5e00630c045833d7c2,43,43),(0x2ca48d1ce08d07d5256,43,44),(0xae2926d78fd5127f588,43,45),(0x6fcbf9b7c15a67e05e,43,46),(0x18ffabd79ed33ba78af7,43,49),(0x5653ed29089ead22fe6,43,52),(0x146c641b639721eaaee,43,54),(0x343d0e22c28b9c739f6,45,45),(0x93b4a8b52ac176c03970,45,47),(0x1d190f0aa6a2bf95913a,46,46),(0x5b399626c869bbad67ce,46,50),(0x54266ee7529da928c1b0,46,52),(0x7b593d96ffe94bac804,46,54),(0xd39ce1d27892259ae543,47,49),(0x9c9471a768cba89c260c,47,52),(0x15261b7268342bb0cc65,48,49),(0x13032f681e6a2f612aa,48,50),(0x3929ebc5b6b9ef02d4aa,48,54),(0x33d94052fc4c2e14a5c,49,50),(0x7392087171ac2a2d5f2e,51,51),(0x8f0381e7dcde06f4de0,51,53),(0x75bea541b67bb8ff44e2,52,53),(0x44f5cc8a3663b7faa72a,52,54),(0x4d0d9028ff470a3ece66,53,56),(0x80f30514c59d4a9e1a02,55,57),(0x64fefdf3e83f29698664,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1737 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1737

namespace W113Vega13.C08.N1739
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1739
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1739.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x19f7c77e30aa106fdde8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x5b1e6d882e1f103314a0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x2d93fd6d404bd1adb1a8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x29cc33065de3363a47f0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x106be7ca90119fdfeef8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013002]⟩,⟨2,0x29ac9725c54e3ec2f6c0,0x112010000111,[.raw 2 0x35f7fd5 10 0x131012f012e06013302]⟩,⟨2,0x3c2ad7b9b35fc44ea668,0x110210000111,[.raw 2 0x35f7fd5 12 0x131012f012e022408013302]⟩,⟨2,0xfe4ba811f6620b277a0,0x1001101211000,[.raw 2 0x1f5dd7f 8 0x133020130022204]⟩,⟨2,0x16502d4b18368339ae58,0x10110201100,[.raw 2 0x3dd7f5f 29 0x13a021e371435052e192d012b5023021d02191c1302110c0e020d6919]⟩,⟨2,0x3264ef6bb69f33daf90,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f02012e020604]⟩,⟨2,0x11b7d6f6bdb71cc6fdb8,0x1101001012011,[.raw 2 0x177ddf5 6 0x13702013a02]⟩,⟨2,0x10da97a174da8a13bca0,0x1011011200011,[.raw 2 0x1d75ff5 15 0x19331931192d012b012a190b012e02]⟩,⟨2,0x358430ee896f66501620,0x1101001210011,[.raw 2 0x177ddf5 29 0x1e371435052e192d012b5023021d02191c1302110c0e020d6919013a02]⟩,⟨2,0x197c94601d41359d4248,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x14ecc2e9a7a417f5fc88,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x11222624332e91fc65c8,0x101201011001,[.raw 2 0x377dd7d 12 0x138020135012f012d022408]⟩,⟨2,0x938312e842fde748b90,0x1010010102110,[.raw 2 0x1df77d7 6 0x12d02013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1739.length) := [(0x17c9bd93909e00abce88,1,41),(0x155cf47c5d9c49f810f8,1,42),(0x2083b03a982b7078e6b0,3,13),(0x98a0cb519632e2c4804,3,43),(0xc696a3542fd58bf4f548,13,49),(0xad132a938ce72e72a08,13,55),(0xd544db7ba53431cd5b0,13,56),(0x50b29658081f6945a600,14,52),(0x7c7dbf3566eca0f01738,14,55),(0x36fc7f44ccbf1ec89528,15,45),(0x1831aa871a442d2a9f84,16,43),(0x148f848a913dbac2a0d8,16,45),(0xa5b976cb48105af2e9b0,16,46),(0x3d3718a86465236a1400,16,55),(0x5d51d05480a2ba44f0f0,17,52),(0x61eeaa1a6f3225eb5150,17,55),(0xa71e80dcb080bc17e588,18,46),(0x9fed464bf8b98087058,18,53),(0x1ca679d8019e972f3a68,19,46),(0xc6d4d94520ff59383d38,19,55),(0x2958c333983ca88a62e,20,43),(0x9e7b132bb7388c410a30,20,45),(0x16e50c50b8eb872d7970,21,29),(0xb1dd901eea524b962a0,22,36),(0xe33cc8571351cdf58a8,22,54),(0x16b43fe058087a1c6ce8,22,55),(0x11d76caea85d7941522,24,43),(0xbac48d120f657ef8bcd8,24,58),(0x29bcfdec8b14e73a2f20,25,29),(0x46b53797741b6a31906,25,43),(0x2e59cd8b5ba36fe45a08,25,49),(0x4b478c2a49d927e5b558,25,52),(0x3c875716f89d487de190,25,58),(0x19a7d755636523716900,26,36),(0x67ed252ade44f19adb48,26,45),(0x1f28e5987774f7a310e8,26,52),(0x42098adb19381fd67e38,27,52),(0x3ee047bd64267ba4f810,29,31),(0x36fe67f9ea5ccb23b28,29,38),(0x13be6dba17fdc9ef578,29,40),(0x79ca4b24dd18470348,29,42),(0x1e98ea44c5b477fa61a8,29,48),(0x91d7e9d1bcbbf9ed9210,29,49),(0x5f8afba9f75d6f0eebe8,29,58),(0x28ba43a43c305f030d40,32,36),(0x473d4d5b2303cf5a00f0,32,46),(0x2a32423dea541d88e4c8,33,52),(0x7785785aa3b2a7156710,33,54),(0x6bdaa68b4461b6581a40,35,54),(0x11d56dbf126f24c391960,36,39),(0x1381dd5f6f5ad6221a060,36,46),(0x1c27aa90c1d5193f66788,36,49),(0xd4be4b5a1d046361158,38,58),(0x633894f277bad5c157c0,39,54),(0x15cbf11512e46b9d43d,40,43),(0x1241fbf7b54e2b825df4,40,45),(0xc0346bb53793c7b31fc,42,46),(0x1fdc242079fdc604f0b,43,43),(0xad4df87c44832c67435,43,44),(0x24f287e598ca0a800948,43,49),(0x1bf1611a4644e80cd00e,43,51),(0x87c82f07c990f9a119b,43,54),(0xe089b3f078e63fe3da2,43,55),(0x5c39906a59d19ae4060,43,56),(0xdbb8bc2d79a72532660c,44,51),(0x1d0e889723cb7ca20d364,45,54),(0x47e9369a2aa563cb93e8,45,55),(0x15c89fd938c4c4e7e3930,46,50),(0x226d22ec01fcc3f4c080,47,47),(0x1d4feceedf493d23595fc,48,49),(0xad2e9a70e9bfcd18818,50,54),(0x203f53b0c2b5183d35148,51,51),(0x6441bc3a4bd1a02bf2dc,52,52),(0x3795d484a5d77c66d9e0,53,56),(0x7cd2a50b46a9dad60220,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1739 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1739

namespace W113Vega13.C08.N1740
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1740
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1740.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x33229f5a177a45bfc4564,0x1101001010021,[.raw 2 0x177ddfd 6 0x13a02012702]⟩,⟨2,0x1ac7a389067bc9407b788,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x2966de541da14e767454,0x112010000111,[.raw 2 0x35f7fd5 10 0x131012f012e06013302]⟩,⟨2,0xf8ed460c1c01693a4214,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0xc107e610dd7cc4ff94b4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x12a34fa6d73d248796b6a,0x1001101211000,[.raw 2 0x1f5dd7f 8 0x133020130022204]⟩,⟨2,0x7ec7c55f5f530f7aeffe,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x13996e9034347dc9563a,0x1001100111200,[.raw 2 0x1f5f57f 10 0x133012f012e06013002]⟩,⟨2,0xc49edb31344f60fd4108,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020133012f012e06]⟩,⟨2,0x103478c3a1a52079fbe58,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x104299ec86b89000b80f8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0xa00e204ce9e0592bacc,0x1011011200011,[.raw 2 0x1d75ff5 15 0x19331931192d012b012a190b012e02]⟩,⟨2,0x1dc23485bb6974476106,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f02012e020604]⟩,⟨2,0x2961372a458f13443eb8,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013a02]⟩,⟨2,0x17d4ec89e5737fc19cfa2,0x110210000111,[.raw 2 0x35f7fd5 12 0x131012f012e022408013302]⟩,⟨2,0x8cb6b711bcc63ed11d16,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x81e33262f3de3d22df80,0x1010010102110,[.raw 2 0x1df77d7 6 0x12d02013802]⟩,⟨2,0xa0db0e2a6a11b9d995b0,0x101201011001,[.raw 2 0x377dd7d 12 0x138020135012f012d022408]⟩,⟨2,0x19b90154e9311dffdbb4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x9fa65bd8e6f66b0e2d4c,0x110201010011,[.raw 2 0x35fddf5 33 0x1fa3a193201c83101fa2d0b2b012807b6245a20141e01d21d0a0d068717013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1740.length) := [(0x2588a553de66b7d0921c,3,40),(0x9529b72a53ef8d2e06a,13,43),(0x2b83895ea87bf6070e6b0,13,49),(0x10dca6701293a2c812b8c,13,55),(0x25b5057f989b19eba7b0,14,43),(0x1ac44f8644e8fe81bd22e,14,45),(0x10a8cd635f33ffc548f48,16,31),(0x3ae4931961890267a170,16,33),(0xbcdac6835d2b8e7f4aec,16,43),(0xa14d1253b834c6475eb74,16,45),(0x5582b7a1e32fcaac9bf12,16,46),(0x3159e85c7b10c790f7ea,16,48),(0x69d51bbe69526eebbdc2,16,54),(0x27c2bfe1d44683e8d2e2a,16,55),(0x4055fc53edc2e7796b6c8,16,58),(0x1a4160ed2f5827c4bfca8,18,45),(0x2aa3a96eeca59ec32e83a,18,46),(0x159a4f705a8f60222ff4,19,43),(0x3d28898885dccbd5e7a38,20,45),(0x35fab15de574ad4176e2,20,52),(0x16a2fbb079126d0bb4c58,22,36),(0x392f893118a70dee93ba,22,54),(0xbd8ff9b055e55c6ed04,24,40),(0x1a668f225cfc33ebf9d8,24,52),(0x2497f35e369e62749c72,24,57),(0x19329a99d4a43c26a284,25,29),(0x207b49c5edd8979eeed2,25,43),(0x22b3c13cb9f24d40afc68,25,53),(0xa0eb3e232f80d216d08,26,43),(0x1daa20a032cbe8aec7c2c,26,45),(0x1846970b51e737d70ebc0,27,36),(0x1d0562ee84ea67ad0e6c6,27,49),(0x20cd2fcf40127fd7a9ec0,27,52),(0xa3ac79ac722c3b40fbdc,28,36),(0x8c114bb563e4e935536a,29,48),(0x200f5cb953196cf2cf718,29,49),(0x169d419b12d7afac298d4,30,36),(0x1b7303a19135944468f6,30,43),(0x282ef2d9402803ea42710,30,50),(0x117b473dc5a7befb3c9cc,31,34),(0x3ecc412dfa1f062024bb2,31,39),(0x8122383657ec1925840,31,43),(0x8025e923c029a12c5068,31,46),(0x9fdc9c594126e39d9065e,31,49),(0xd5864566719f7681d438,31,50),(0xfbe42a4d2e667add0826,32,46),(0x59e9cce179fee598df82,32,53),(0x395a70a286edac999d3da,32,56),(0x1d176e1bac5fb546520a6,32,58),(0x16ed758e291cf484273b4a,36,46),(0xaf4a5ab0e370cb2fdb7,38,49),(0x9036313fb23cca688e1d,39,40),(0xa1bcef47d057a2e75742,39,42),(0xc248502619e1463e35e,40,43),(0x2ff2cfab67aa13a6695,40,45),(0x78c66f49880462982d3,40,46),(0x21ebe0598439d54b1362,40,51),(0x25335d28477d31a53f2e,41,49),(0x31e59838172769679082,41,56),(0x191bd80fbaa2ee4a94b,42,43),(0x30c64a15cb8a16872130,42,45),(0x2a51e0d2e44e60361407,42,46),(0xb347646fb3686216b0a,43,43),(0x9ef40dda4b33003e0545,43,49),(0xf23d9f8fce5046879d02,43,55),(0x420ae9b0209a605666bb8,44,51),(0x375d171f6d43ec01af5a,46,52),(0x4a82dc51b03ed0a43c0d7,47,47),(0x1dc2e6b3783fe3f7871be,51,51),(0xd0f73cd0a61824a261ed,54,54),(0x1ad84583c881478e16ef,55,58),(0x470d0eecf26730b6ebab0,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1740 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1740

namespace W113Vega13.C08.N1744
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1744
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1744.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,45250,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,90873,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x1ed67,0x110210000111,[.raw 2 0x35f7fd5 12 0x131012f012e022408013302]⟩,⟨2,26631,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x1e0a2,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013002]⟩,⟨2,16283,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013502]⟩,⟨2,52063,0x1011011020011,[.raw 2 0x1d75ff5 34 0x1963b4b3a01e13801af3301af2f082b01280226461f5a1d0a15460d03a919012e02]⟩,⟨2,37484,0x1000120111100,[.raw 2 0x1fdf55f 23 0x193b053a19361e34012b3c240c201818020f5a13013102]⟩,⟨2,0x23bf5,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,77110,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,64482,0x1001010111200,[.raw 2 0x1f7757f 10 0x13b012f012e06013202]⟩,⟨2,37273,0x1001010121100,[.raw 2 0x1f7775f 37 0x13b012f012e0601fa3801fa37193201c8310b2b012807b6245a20141e01d21d0a0d068717]⟩,⟨2,0x26469,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1744.length) := [(8010,0,0),(14730,0,1),(14586,0,2),(15142,0,3),(15508,0,4),(15750,0,5),(15210,0,6),(14721,0,7),(14866,0,8),(14715,0,9),(15571,0,10),(15117,0,11),(14896,0,12),(7816,1,1),(15610,1,2),(15224,1,3),(15462,1,4),(14628,1,5),(14992,1,6),(15153,1,7),(15236,1,8),(15517,1,9),(14953,1,10),(15323,1,11),(15484,1,12),(7807,2,2),(15354,2,3),(15638,2,4),(14402,2,5),(14978,2,6),(15725,2,7),(15533,2,8),(15582,2,9),(15297,2,10),(14579,2,11),(14728,2,12),(7582,3,3),(14858,3,4),(15356,3,5),(15278,3,6),(15119,3,7),(15223,3,8),(15222,3,9),(14883,3,10),(15593,3,11),(15638,3,12),(52437,3,40),(42244,3,43),(0xcc8f8,3,51),(0x98e1b,3,53),(0x4c9f45,3,54),(0x2fc5d9,3,56),(8017,4,4),(14294,4,5),(14718,4,6),(15171,4,7),(15184,4,8),(15325,4,9),(14649,4,10),(15043,4,11),(15152,4,12),(8376,5,5),(15700,5,6),(14385,5,7),(14775,5,8),(14578,5,9),(15543,5,10),(16179,5,11),(15920,5,12),(7729,6,6),(15265,6,7),(15230,6,8),(15093,6,9),(15415,6,10),(15245,6,11),(15168,6,12),(8354,7,7),(16018,7,8),(15767,7,9),(14964,7,10),(14002,7,11),(14147,7,12),(7859,8,8),(15499,8,9),(15101,8,10),(14517,8,11),(14575,8,12),(7805,9,9),(15110,9,10),(14774,9,11),(14970,9,12),(7238,10,10),(15928,10,11),(15873,10,12),(8038,11,11),(15979,11,12),(8014,12,12),(1341,15,46),(51651,16,46),(18613,18,43),(23670,18,57),(7786,20,43),(48617,20,46),(0x2bcfb,20,59),(12285,22,43),(50601,22,57),(9728,23,43),(1475,24,43),(0x91314,24,56),(23882,27,46),(0x22e15,27,49),(0x14101d,29,36),(595,29,43),(0x2e60f,29,45),(0x22479,29,49),(0x78e2e,29,56),(0x3ba1e,29,59),(19096,31,43),(59561,31,46),(0x39c48,31,54),(0x2d240,31,56),(47445,32,57),(42072,34,43),(0xb6bb2,34,53),(0xd020c,34,55),(0xc5f43,34,59),(0x11ccdf,35,57),(0xc52f6,36,39),(7430,36,40),(0x1d9745,36,45),(0x173f68,36,46),(0x290d09,36,49),(23848,36,54),(0x4ebe5,36,56),(0x9a062,39,46),(0x4180e,39,54),(0xd5b13,39,56),(24323,40,46),(10116,40,51),(13922,40,55),(30069,40,57),(13352,42,46),(2431,43,43),(93395,43,49),(65878,43,54),(14057,43,57),(0x4c21c,45,54),(0x96fdf,46,47),(0x8cc7f,46,50),(0x1d97c5,47,49),(0x2afb19,47,56),(0x85527,47,57),(0x3bcd7,47,59),(0x20020c,49,49),(0x4c4a1,49,50),(3021,49,53),(0xe5130,49,56),(72055,50,57),(0x3df75,51,54),(0x2dd02,51,57),(55621,52,53),(0xe8c7b,52,54),(0x2b769,52,57),(0x994ef,53,55),(0x58e61,55,55),(0x7bb49,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(587,![16,-9,-24,5,-13,40,7,-39,-22,-20,13,34,27]),(1024,![16,-6,17,-20,-17,-7,4,6,4,3,-40,18,19]),(669,![27,-40,-18,-6,-33,31,25,33,18,-11,3,-22,-34])]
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
theorem conclusion : AffineWireTree.Solves t1744 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1744

namespace W113Vega13.C08.N1745
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1745
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1745.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x823aef4f90585ce84534c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x37a0007478415b3d3ede30,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x1573fd3b60cb5932b74818,0x112010000111,[.raw 2 0x35f7fd5 10 0x131012f012e06013302]⟩,⟨2,0x30e9645947569d42f39148,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x26f2923266f63f11cd8d28,0x110210000111,[.raw 2 0x35f7fd5 21 0x283b28311430012b2824021b10180a104111013302]⟩,⟨2,0x26db957726f3d513c6e640,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x1c69b330e5ab1c670c1cf4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x11c85a80b0e43663d2ba84,0x1001100111200,[.raw 2 0x1f5f57f 10 0x133012f012e06013002]⟩,⟨2,0x23413126f4435502079ff4,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201330130012f06]⟩,⟨2,0x78de85979ca4b4166da44,0x1011011200011,[.raw 2 0x1d75ff5 28 0x1af38193401c83301963201c831012b062832193c1602c513012e02]⟩,⟨2,0x936d4ec710abbd659b460,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013002]⟩,⟨2,0x2977c1a86d2d93fbc3430,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020133012f012e06]⟩,⟨2,0xdf8272ed42ad79f22587c,0x101101010021,[.raw 2 0x375ddfd 10 0x13b013a013506012d02]⟩,⟨2,0x27a5a8f6fc7a0a3b3b83cc,0x121101010001,[.raw 2 0x375ddfd 15 0x193b19331931012b0126190b012d02]⟩,⟨2,0xb930c556c04db3b66df14,0x1001011021011,[.raw 2 0x1f75f75 19 0x13a02193b19381935192e012b0126320a320f]⟩,⟨2,0x123e7f20a582d6cd9eee88,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xd963a3b9bdebc5908fcec,0x1001011210001,[.raw 2 0x1f75dfd 19 0x193419331931012b0126190b013b012d012c06]⟩,⟨2,0xeabf441e1d8fdbf99772c,0x1020010101110,[.raw 2 0x1ff7757 15 0x12d02193b19331931012b0126190b]⟩,⟨2,0x20432f6429033e0b3668a4,0x1001011011021,[.raw 2 0x1f75d7d 10 0x13a02013b0138012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1745.length) := [(0x24282ad78c60fb3f0de870,3,38),(0xefcc5ca518c6c2938cd7c,3,40),(0x70435b31e6e4fb7a8840,13,45),(0x50e068dbc91b15ac5bcb30,13,49),(0x7c06af1e4073092f10e67c,13,59),(0x20211f6227df3f979566cc,15,59),(0x7d6ba61681fb9550e552a0,16,36),(0x1566ea1753efb0bd30b4,16,45),(0x43c3fb13f000a7d654d2d0,16,46),(0x4f56ce70d0761db270a5c,16,54),(0x3e1c91c4a7b4e62bfa9168,16,55),(0x8e1afecd4d2449d7c02f8,17,46),(0x6ec1c3724c49de93493c20,17,59),(0x81b160ecab1ea011f54a0,18,43),(0x4c88caadf8924604281bbc,18,46),(0x5f22f3a11872b3ff905ed4,18,56),(0xf55112040ac52bd4e51a,19,43),(0x90acda14d7c16e09f16368,20,36),(0x5bc073d89efb843511d9e4,20,57),(0x498182de637017ad1431c8,21,49),(0x8b2d16bb454fd25a3c87f4,22,56),(0x14a594523ece09990e7324,22,57),(0x1ff34f4afba3628e91e44c,23,57),(0xd8630aa1a8f3a3b73cfc0,24,24),(0x2f9ffcb3da2622a04444c,24,43),(0x25b7192a54c353b13a8d0,24,52),(0x2674a2008cad5d4566e6d4,25,49),(0x2ca521ac3ccf17fcea730,25,57),(0x4d9365aa440b2e4baff64,25,59),(0x6385ce5df21145c4609fc8,26,56),(0xa60c8ac0461f424074aab4,27,49),(0x43f55ceae4ee34006c9c14,27,56),(0x7d0d40ca1b045452b76960,28,36),(0x20c73f77ef562bb5abc7e4,28,56),(0x74f4d680d93e874633d0,29,36),(0xac4029728c267630b2408,29,43),(0x42be15c2d649e4f16b04ac,29,51),(0x75cff120fa820a396e3404,29,53),(0xcf5f75d468bb6572dbd5b0,30,36),(0x11aea575d02c6071feaaac,30,57),(0x771b898ba95b760ee7fa14,30,59),(0x6bfe5d33ee9ad06e8bb348,31,39),(0xe31f618dbb72fa4f76cd6,31,43),(0x6b0c02ca6bac4dc2dc7a0,31,56),(0x3b379799bbb5b21bc91e30,31,57),(0xcc15a718f89f3b600afc0,32,51),(0x2c0ded2443116b92e6ff6c,32,53),(0x1f62a84b7cfa1b9a15c280,33,56),(0xbbece20e855789651a01c,33,57),(0x5520e6ea4ed6e633a4228,38,59),(0x1de6e29293cc3b49db3a2,40,43),(0x1136b0a6044242062bb452,40,45),(0x10a52555062431e817cebe,40,49),(0x681904697bdaa7d0434be,40,51),(0x8848c43ebbe04a31a276a,40,55),(0x136ad95840d41fc0d0e36,41,49),(0x46c4cc5020031e6dd32a8,41,57),(0x312e30ec445e5122f7dc,43,43),(0x135d4588de4427d0a420a,43,46),(0x31dc41c6e6b27e3886130,43,49),(0x58b0a73d2301025d97051,43,53),(0x6503d4400b81650e6d583,43,54),(0x21b86d8aa0980703f247ab,43,57),(0xb91835dd28dbf3455f8b7,43,59),(0x204637c28dd749ad0c0a62c,44,51),(0xc3f8956ee0db7a777067e,46,55),(0x1029fb00f32a136b436450e,48,59),(0x33f6849a961c3ad55ee046,49,49),(0x8697ed220f6c55ea4f821c,51,51),(0x79ead6662cffd643e9f38a,51,53),(0x8e4c5cc83dd9deeef1e0c,52,52),(0x93d2560577a1ec1f41d976,54,54),(0x155c139be5e6d2ea59ffdd0,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1745 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1745

namespace W113Vega13.C08.N1746
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1746
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1746.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x18d0d28d8481a3c12931eec,0x1001100111200,[.raw 2 0x1f5f57f 10 0x133012f012e06013002]⟩,⟨2,0x3b0209326d276302f7d3da0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x1ad3bd07115579a7af148cc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x770a09ef178283f332cbbfc,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x26b1898bf95ff0527596e34,0x110210000111,[.raw 2 0x35f7fd5 25 0x143a143614341431012b081f081d021b081802102d15013302]⟩,⟨2,0x27592b80fdbbc76e2de3c94,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020133012f012e06]⟩,⟨2,0x18a5f067ea0dac2ada7d6bc,0x110010200111,[.raw 2 0x35f7fd5 32 0x4f13a4b3404f131029330212b082a04a6236e1e01dc1a01dc10099715013302]⟩,⟨2,0x1d2927bca08fb10d63ba99c,0x1201001011011,[.raw 2 0x1f7dd75 8 0x13702013a020704]⟩,⟨2,0x2beff8d05c7252e7cea93dc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x3384f9d2d7ed26a4f12423c,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x4ef891afdf9b7cecd4a89c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x13c0ffe7bafca5545559afc,0x1001011210011,[.raw 2 0x1f75df5 25 0x1290521051e0a1a2019051705150511050d6913013a020304]⟩,⟨2,0x8b7867e804f4c9f84a7418,0x110101020101,[.raw 2 0x35ddfdd 11 0x1932012b01261907013902]⟩,⟨2,0x27b74d5eb1dc7941c7e38a0,0x1101001210001,[.raw 2 0x177ddfd 19 0x193a1937193419331931012b0126190f012702]⟩,⟨2,0xcc572b030f34fe21304084,0x1001010210011,[.raw 2 0x1f77df5 15 0x1939012b012a1907013a0206020306]⟩,⟨2,0x1fb8f39016c6d6cc0950d80,0x10110201110,[.raw 2 0x3dd7f57 19 0x12702193a1937193419331931012b0126190f]⟩,⟨2,0x2ad584c58b62e8933537a84,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1ae6977d1815455fc00980,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x1f3907504f4e4778b2aa978,0x1001010121010,[.raw 2 0x1f77777 11 0x139021932012b01261907]⟩,⟨2,0xfaa998619b5531d96ca440,0x1001010111020,[.raw 2 0x1f7757f 6 0x13902013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1746.length) := [(0x7222a9069db8e66f550d138,3,38),(0x26facefdf38ce7541bd508c,3,41),(0x5547c635d0c6620c4efb06c,13,55),(0x380f2eba5eaecec0b008020,14,47),(0x46ec01866d6e64db9dbfff8,14,55),(0xdb25306f212f5e05a41e84,15,58),(0xc2ffb72663d6b7549d0648,16,43),(0x222a05d7656e876acf6bb34,16,45),(0x2dae3f4f3e5c2b394f2610c,16,54),(0x9330aac56e5dbe5fe3ce70,17,51),(0x7b54672ef568de73a225874,17,55),(0xf9fc078f1018315f8227808,17,58),(0x6be839f9cd98e0de69872,18,43),(0xbe629052907fbd0e3764520,18,55),(0x4b53237ce45818c2bacbf0,19,43),(0x19a9dd9fdb6e880b24835a8,20,24),(0x8c8f7a47909625dc49fae4c,20,56),(0xf5e289fdbbe372cd7278958,20,57),(0x11386b3e5e1ab183ee823d9c,21,49),(0xce9ef70b53c3ce0eb47ee64,22,54),(0x53b1aa3ea6c282490a29f7c,24,39),(0x340d6fa2de93b0aad2264dc,24,56),(0x6c8f37a8ab20d4872661d8,25,29),(0x2475c782aef5b479b97d80,25,31),(0xbf45d46dfedd364c10c5a6,26,43),(0xc390ccbb6c89337ad7bf8d0,26,56),(0x3398e033e142677402befc8,26,58),(0xa537b58685078fea66b5a8c,27,49),(0x57d7eed7e0339de7214c698,27,56),(0x4e2355a65aa735aa2391448,28,36),(0x8bf20797ca515c8401652a,28,43),(0xe4ab7985a477738234f1998,28,51),(0x30e84afb91ee7a274210f4,28,58),(0xd95a838b4840b0e58aa3d8,29,29),(0x5bad5f9146b4f024fea330,29,32),(0x3102e7952e9f790d180c68,29,38),(0x2746c38bd970bb7849d50,29,40),(0x47e936b7793d70edfd8548,29,41),(0x11f9d46c87e9c52fc4753b0,29,56),(0x1497ba2716418f583e0c2a0,30,36),(0xc22a34d8824ca37529a2c,30,43),(0x1a1f30037464918ac3604d0,31,31),(0x911334c461863cf4d9bb5e,31,43),(0xca5c62aa25489ad75031178,31,49),(0x3dcb42c308bd53cf9f847b4,31,52),(0xf537ee1f3bced17b52a48dc,33,54),(0x40d312e10360e283a1cb354,33,57),(0x119bd58a51dff06d9bd8e900,33,58),(0x9fd24ee490082dc97c9a68,36,38),(0xc36aff22947cb6e6b9d2d8,38,47),(0x8b95966ea14a9d22d48d8a,38,51),(0x2b4729ebcd8c7942d27948,38,52),(0x1d77b4eb7779d9d17d3a012,38,58),(0x1034b9f08891746b6f1d6d4a,39,39),(0x271cb4b3e132a40a11f821,40,43),(0x129246170fad5c5d6a58fd8,40,45),(0x94532ff88b33c328ea0230,40,49),(0x3a9d2992d6ca6b2e36058c,40,51),(0x485bf9032165c78d9de974,40,56),(0x84f03b5f5930b06fc4b670,40,58),(0x537c615f82e3f117ac9d2e,41,49),(0x1c781c5eaba68b8fdae644,41,57),(0x52cccf9f58565fa9c9e62c,41,58),(0x3bb12178f17bfef99ece5a,42,52),(0x9cf36a1874f72521f5b692,42,58),(0xecd10ab002b5339ba07b,43,43),(0x25e316895b281aafdda4f0,43,44),(0x195db287f46433b25daf3b9,43,49),(0x2efd170c6bb7983d5e2287,43,55),(0xd6eae5cace76897ba624aa,43,57),(0x196954e0c15eb27f5ae7ce94,51,51),(0x7422c3f9fa7bb18659cef66,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1746 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1746

namespace W113Vega13.C08.N1751
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1751
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1751.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xc7c9f23608c1bec3eb58,0x1101001010021,[.raw 2 0x177ddfd 6 0x13d02012702]⟩,⟨2,0x75aed4d606410b906664,0x110010002111,[.raw 2 0x35f7fd5 6 0x13b02013302]⟩,⟨2,0x81bde569d0546798a650,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x80846bac68cce724ed4,0x210010001111,[.raw 2 0x3df7f55 8 0x13b020135020c04]⟩,⟨2,0x1ee1741702bb35cacdfc,0x1210010001111,[.raw 2 0x1df7f55 8 0x13b020c04013502]⟩,⟨2,0x18ae2dc8b2ed35e3b920,0x1001101211000,[.raw 2 0x1f5dd7f 33 0x1330202ac3b02ac3802ac3103a92e122b122a052902ac2332223c1e321605ee17]⟩,⟨2,0xc3dc6482ccb483c0558,0x1001121110000,[.raw 2 0x1f5d5ff 12 0x13c01330131022408013b02]⟩,⟨2,0x14b0a4a484837188b8a0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013102]⟩,⟨2,0x4279ce7e07363a8fcb60,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x112964558f6c8c4ad298,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x83ae22eb15f2ff0af1c,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020133012f012e06]⟩,⟨2,0x113a2137f05720cf67f8,0x1001100111200,[.raw 2 0x1f5f57f 10 0x133012f012e06013002]⟩,⟨2,0x1a2e24346e23e5395ea0,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013a02]⟩,⟨2,0x263f087e38629bacecf8,0x110101020011,[.raw 2 0x35ddff5 30 0x193d0196387d376431062b012803f42432200a1f0a1e781d03a917013a02]⟩,⟨2,0x6a2af5dea8cf9f2e11d0,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201330130012f06]⟩,⟨2,0x3bc35ead98d3931b0afc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x9c7491bb9188a4e58cc,0x1011011200011,[.raw 2 0x1d75ff5 28 0x4b3919381934643364317d2d022a03281e1d32191e1601e117012e02]⟩,⟨2,0x9f18455bab84387f7cc,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x184ddacf8fa922e53614,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013802]⟩,⟨2,0x5572d8b14505cb371244,0x1010010200110,[.raw 2 0x1df7fd7 23 0x1380203a92c0b2b062a3c1f0a1c0a1a32163c1203c211]⟩,⟨2,0x638a339e17a52cb20f4,0x110101000201,[.raw 2 0x35ddffd 8 0x13902013a020104]⟩,⟨2,0x374ac6abc2dea4a6b78,0x1001010111200,[.raw 2 0x1f7757f 6 0x13a02013202]⟩,⟨2,0x9275894757324d01dec,0x1001010110210,[.raw 2 0x1f775f7 12 0x13c020104013b0139013306]⟩,⟨2,0x2f794037d8d96440d94,0x1001010111210,[.raw 2 0x1f77577 8 0x13a020104013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1751.length) := [(0x4d9a3a3fdfc5ba0e300,3,40),(0x8657c795c821aa90fd60,13,29),(0x5b9961411b7cd76df0e,13,43),(0x3167424d3c33e427da2c,13,45),(0x888e9b591b9fd809e044,13,55),(0x4abac2093d7f4cd4ba,14,43),(0xcad1d6e65fba32b95cc,14,54),(0x95d2912bdb788e32a84,14,59),(0x4525a726c916bd04619c,15,45),(0x13d962f98e65d010b75c,15,54),(0xc44e4be3fa233bc84e98,15,59),(0x35b400cdc128caa1beb0,16,33),(0x175be67406622feac3c8,16,43),(0xb2f76c3ffc80361d4200,16,45),(0x1111f9cfd95c68f3a06a8,16,55),(0x59271163c329918db30,16,56),(0x8c581774af08a9b8e44,17,46),(0x85c38553ca39dfa80dd0,19,46),(0x1f084a8ef8db0afcd1674,20,56),(0x1bbc1e317444b1aee7b54,21,49),(0xeaf12d4bbce5408afd8,23,39),(0x39e078e2ddbeb95ba6c8,24,24),(0xe091af868a4e9f52f488,24,51),(0x404dccb91c831a493c70,24,52),(0x6f03466fb04d8ebc5c0,25,25),(0x2c849f20c43580491570,25,29),(0x99b6eec140be059b0fa,25,43),(0x234fd089aa41cd33ae60,25,44),(0x9f93658f9d77855128,26,36),(0x203c25cb11eb3cefb830,26,45),(0xb460e12f11c34509dcc,26,52),(0xaec11a31bfb2156407c4,26,56),(0x1f635358f9bf6bca3c14,27,56),(0x118116a5f2a3b46162994,28,51),(0x19f6de81bd2a9f845ec0,29,32),(0x2d7ee0803b67b31d84a0,29,56),(0x8028d6a838a922733008,30,57),(0x13bb5baf77e822224d1ec,31,39),(0x1401eb1de70e1354ddfb0,31,49),(0x8287908c087de28deae8,31,59),(0x6af89a4020f981cda058,32,36),(0x61fabf9febbac11a45cc,32,46),(0xfae23dc0a17e1876f46c,32,53),(0x1042073ca06215ab6744,32,54),(0x24f066152c4be44a5654,32,61),(0xd43ae1ba0a9014310e34,33,46),(0x38ebf31cf0b7c87ffd0,33,56),(0x2638273f27eca94f35bc,33,61),(0x1d20d5ea4c03051cd4d0,36,42),(0xb23a07cdcc907a78048,38,51),(0x62d5011982f284a969a,38,54),(0x24fbf49e8cb917ae34ca,39,40),(0x246672b46a4629d78a80,39,42),(0x401ab36d70bd59d0638,40,43),(0x4e01afe6f81ccbd5fd6,40,49),(0x18cd8384543740d7622a,40,51),(0x4e9d71f447560ca9bb,41,43),(0x5452abae46108e11bd0,41,57),(0x5aa5b7f4a31be633ab6,42,56),(0x14eddfa222a85a2ffe46,42,59),(0x10a2eb23f69c04b76034,43,46),(0x12a8a83043f2b3aa5983,43,49),(0xb05f318057b53c31e1f,43,52),(0x1cec9616354294f3189b,43,59),(0x2b85188d0532a45ce946,43,61),(0x6ce6d043bf5c6095b198,45,54),(0x4fc7ec6be25e089a9bc0,53,57),(0x14cc9481f318ec2eb964,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1751 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1751

namespace W113Vega13.C08.N1752
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1752.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x124dd1edc17c52a24d70ae,0x1101021010011,[.raw 2 0x177ddf5 12 0x13c01370131022408013d02]⟩,⟨2,0x40db75bf1835c471eaafc2,0x110010002111,[.raw 2 0x35f7fd5 6 0x13b02013302]⟩,⟨2,0x2844b03c64c532ff7c9592,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x2c8fe31a38882ff794c54,0x110010001112,[.raw 2 0x35f7f57 11 0x13b021933012b012a1907]⟩,⟨2,0xfcb4c97fd8ea6e6c8d95c,0x1101001012011,[.raw 2 0x177ddf5 6 0x13702013d02]⟩,⟨2,0x1747ce8f075457d31525a0,0x1101001021011,[.raw 2 0x177df75 27 0x137022d3d55382335042b02260a240a1f061e121d041b12185f17]⟩,⟨2,0xcf3a7fea491c42979c7da,0x112010000111,[.raw 2 0x35f7fd5 10 0x131012f012e06013302]⟩,⟨2,0x57f9289f47507fde10c70,0x1101201010011,[.raw 2 0x177ddf5 12 0x1370135012f022408013d02]⟩,⟨2,0x5a08469d4d0fcabda6826,0x1101001010211,[.raw 2 0x177ddf5 10 0x13c0137013206013d02]⟩,⟨2,0x18314711ceda2c83f26426,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013102]⟩,⟨2,0x203d359444213fa6f427c6,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0xcafba5e272907bd6324fc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x3849301987d10b6b23164,0x100101111200,[.raw 2 0x37dd57f 10 0x1330130012e06012f02]⟩,⟨2,0x211d0615ce926056a48f46,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201330130012f06]⟩,⟨2,0x15d50277a72def230459ba,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x16e75fc2230e34e6e86784,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13d02193841371935012b01a0230620061a3613100e060d01c815]⟩,⟨2,0x1bda714a69fb7de6d2ce10,0x110101020011,[.raw 2 0x35ddff5 33 0x193901fa3801fa3701af310b2b012807842450201e1e01d21d0a0d05ee17013a02]⟩,⟨2,0x371ed49e02e517ca90aa0,0x201101110000,[.raw 2 0x3f5d5ff 8 0x13502013b020c04]⟩,⟨2,0x5710f1e134ad28fce76c0,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02012f02]⟩,⟨2,0x9a74222b9473ec6e44696,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1e63d147b18ff1d7b00b9e,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x3adcb4e8eb3b7a3b70c10,0x1001010121100,[.raw 2 0x1f7775f 33 0x13a02193901fa3801fa3701af310b2b012807842450201e1e01d21d0a0d05ee17]⟩,⟨2,0x64e64894c518122d77c64,0x110101000201,[.raw 2 0x35ddffd 8 0x13902013a020104]⟩,⟨2,0x3bc32b7da1de81ca2a3f4,0x1001010110210,[.raw 2 0x1f775f7 12 0x13c020104013b0139013306]⟩,⟨2,0xf3cc0ca529f52addfc712,0x1001010111210,[.raw 2 0x1f77577 8 0x13a020104013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1752.length) := [(0x3dc158e7a7e622b4fc4e6,3,40),(0x520df3103baf242cf60b14,13,55),(0x47d1b837f60d4cc53a2a72,13,59),(0x17ef0120d1e24881d03742,14,55),(0xc007e946d855a53654d74,14,59),(0x4ebea2c236df1282d8b5a4,16,33),(0x70728f614dee445dcb8de,16,43),(0x3839fc35240c449ab08c88,16,45),(0x2e19ccde2f2ddbffd8c0d6,16,46),(0x126c2c32c40bb7b72f4f24,16,59),(0x29bad7528fb24449d96e52,17,46),(0x39c38fd45f6bcfada321aa,18,46),(0x319b28fc2a19602cc30a2,19,53),(0x8dade644a1cc949e5edf78,19,55),(0xc241440f51c813bd6b7f28,20,56),(0xb25d28e46e493772029cb0,21,49),(0x1ec3855ba5607735fe630,22,25),(0x6919588da74ec02cdf4f12,22,54),(0x5109ef0b7f59cc017f980,22,55),(0x2322d500a609193faedb02,23,53),(0xd0096f77806af261c3f64,24,24),(0x12d806419a95e26272568,24,45),(0x72993ecb785af95004a064,24,51),(0x13c46d05c65f2b22639af8,24,56),(0x6585eda8c79fcbdab3dd2a,24,61),(0x181f901b0c8070238950,25,25),(0x45feb1dea0f24ed98333e,25,43),(0x1010fdfcdfdca8ec3f43c4,25,49),(0x336d3f92b4984d3029466c,25,53),(0x2a8a1f516e4e0991d9d682,26,52),(0x21c70c761bfe3de7815b8c,26,56),(0x1b1c4096266f6938bbe654,27,56),(0x644d08f0d79604f726cea,28,51),(0x149dd11076098de6834ff0,29,29),(0xbc09247a5c5e575e29048,29,31),(0x3fc72b14f3a7bc8e05a96,29,40),(0x20914fe7720c5a27de182,29,41),(0x1ed6bcaf5656286aefae84,29,57),(0x5b5ee329babf1f78038382,30,57),(0x6a30d846f5c4afc2998716,31,49),(0x3ce9236dede13a9e76f278,31,56),(0x2c65332aea5f0944cb7c68,31,59),(0x28367559e1d653b9e4b414,32,36),(0x36565fe3977afb86ccb406,32,46),(0x14ec89bc4415b29900a4f0,32,53),(0x1b5f52577e0bafbacb675a,32,54),(0x30d387ca09fd146d86897a,33,46),(0x66c15684ee35c1bb4c1e,34,43),(0x93efcf574b377048bdb6a,35,43),(0xc16e67ebeab2ce6740d74,38,51),(0x925553d2a5f58a884355,38,54),(0x1c16948c46e85bc0d75a7,39,40),(0x180962f2c699c18821b46,40,43),(0xf657520bd43c90f05f085,40,45),(0xe77f9057f807f4715ea2d,40,51),(0xf4afe4685d3baae785e8b,40,61),(0x57c1729d7569536aa42d4,42,46),(0x9d7400deca298db72bfb9,42,52),(0x178700477f03936bbf7ef,42,53),(0xd9da9d89d29eeccf271,42,55),(0x2333f14e6f18578c233c8,42,56),(0x2d5811246ee8a28876b2,43,43),(0xf8cb2aff03e61cccaa39,43,44),(0x14e193ec9cbd3ffa738a1,43,46),(0x1fe262c262cf57558605a,43,52),(0x1b88e2209606649ab9ff4,43,55),(0xa1a1e074295c8c4079668,43,59)]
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
theorem conclusion : AffineWireTree.Solves t1752 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1752

namespace W113Vega13.C08.N1753
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1753
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1753.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x29384d044a6a55d52288e,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020133012f012e06]⟩,⟨2,0x3b90b79effca34740471e,0x111021000011,[.raw 2 0x357dff5 8 0x13102013a022404]⟩,⟨2,0x76beb49ebd5dc4835f636,0x210010001111,[.raw 2 0x3df7f55 8 0x13b020135020c04]⟩,⟨2,0x946e153ac964fba0b9100,0x110010001112,[.raw 2 0x35f7f57 11 0x13b021933012b012a1907]⟩,⟨2,0x7dc788ad54dd03e9a4958,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x7581ab733d2268108dfd4,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x1023bbdac3fb323975e492,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x13b9923884e9d3d2f706,0x100100211100,[.raw 2 0x37dfd5f 29 0x12e027d3c01af387d337d31022a01290728141d46193216501503f417]⟩,⟨2,0x15dd2f22fc1b2bc99311a,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x7d773616ef75cad24d4c4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013102]⟩,⟨2,0x4a7d7175b0e9649103bbc,0x100200111100,[.raw 2 0x37ff55f 12 0x12e0201330131012f022408]⟩,⟨2,0x8d7f3746143bc504e76dc,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0xdaec8131f2d61822df1a,0x1012010001111,[.raw 2 0x1df7f55 10 0x13b0133012f06013502]⟩,⟨2,0x1e17ca38385bf6c4a0898,0x1101001011012,[.raw 2 0x177dd77 37 0x13702048d3c03903903db3801c8354b3402de31112b0228192702ac2302d4181e1602f719]⟩,⟨2,0x70cfc566c2d3cf103aeca,0x120101011001,[.raw 2 0x37ddd7d 13 0x193c012b012619070138020904]⟩,⟨2,0x54f1a804aab241eb6a5c2,0x110101011002,[.raw 2 0x35ddd7f 13 0x193c012b012619070134020904]⟩,⟨2,0x4e54b5060e8c918a1756,0x100101111200,[.raw 2 0x37dd57f 8 0x12e020604012f02]⟩,⟨2,0x3870346d5af773ba8319c,0x111201000011,[.raw 2 0x357dff5 12 0x13c0135012f06013a022404]⟩,⟨2,0x5199d6011792a581d294a,0x110121000011,[.raw 2 0x35ddff5 8 0x131022404013a02]⟩,⟨2,0x868d4f39801c0605b3382,0x110101020011,[.raw 2 0x35ddff5 28 0x2d3c2d382835022b642412210220021e161d0213140d019617013a02]⟩,⟨2,0x26d16956ffc7ccabc1b86,0x1010010201111,[.raw 2 0x1df7f55 35 0x4b3c4b390196340c8e2d352b032801fa1f02b61601dc1501fa1201dc1011ca17013502]⟩,⟨2,0x17747df68999205aaf33c,0x1011011200011,[.raw 2 0x1d75ff5 29 0x7d3c01af387d337d31022a01290728141d46193216501503f417012e02]⟩,⟨2,0x15a37a7deb0bfecbdbb60,0x102101110000,[.raw 2 0x37dd5ff 10 0x13502013b0133012f06]⟩,⟨2,0x2b57a934ba1b4a5765f9a,0x1001011210001,[.raw 2 0x1f75dfd 21 0x193419331931012b0126190b013c0138012e020908]⟩,⟨2,0x1e715662e085acfb77d74,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x4f450677585fdb173753e,0x1000210111100,[.raw 2 0x1ff755f 12 0x13a022404013c0135012f06]⟩,⟨2,0x9be06cdd74e51385c04e,0x1001010210011,[.raw 2 0x1f77df5 36 0x4b3c019638643732354b343233019631062b012964220a1d501801af190139012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1753.length) := [(0x1219c505a31d7758ee0f8,13,14),(0x1ae0afcdc7912d3197ea2,13,55),(0x13f7d75e7f1cad4b77abd4,14,14),(0xb784aece3806c3559c12e,15,54),(0x5c28188c83046246247bc,15,60),(0xdccb0f3e9e291a798e534,16,33),(0xfeca33edb21cf2fb728a,16,43),(0x1c5cd34a5457006c3cd1c,16,54),(0xacde784d6eb0008edb192,16,55),(0x80453f716fb163ea7e302,16,59),(0xb2f63be5656bf78df5296,17,46),(0x2f1f4711d366aa7532e1c2,17,53),(0x4c10513a9848a741d94de,18,55),(0xaa63680c956c2c6c0f9c,19,46),(0xb8306f472532e16e266c8,20,30),(0x12dd73dce4d23e600dd978,21,49),(0x1294db19845c4580a0cde,22,54),(0x20ec4c8fe82704e314042,22,60),(0x552f9b8904f2e6c13f450,23,24),(0xd4e3cb1b35900f41ac20,23,53),(0x784e2354ae5eb31258f28,24,24),(0x25fd01e5f6058ba314f98,24,38),(0x76e556cc260eeca3af8e,24,40),(0x8bcd4ecad1851919c078c,25,29),(0x1445e647a3aea38ef0a1c,25,43),(0x4e3ab5630f8370208beca4,26,56),(0x1d2a8a45ef456c656cb3f8,27,49),(0x152e98d2ba458239bf71be,28,60),(0x4a3a8c5e5ed67a7c0424,29,30),(0x64c978291f9c98312e68,29,40),(0x561b92a42ccc00a9c8a32,30,39),(0x127e7c01cbbe185451144,30,43),(0x3b24a9ec0a0ea1a8d7a3e,30,57),(0x3b2c0adbd08881be00be,31,43),(0x103964ba54bdcb5ee35cb6,31,49),(0x1ef258210bbefbb105bbce,31,56),(0x45162930eed15e281f9e,33,40),(0x58c2f8785a32b8d61e9d0,33,56),(0x235f907196194002402434,33,60),(0x802f63df3ce2ccc79591a,36,38),(0xc01f1240caada08af183,38,52),(0x72a75f2ef177dfa6b748e,38,56),(0x37a12974bca64fd50925,38,57),(0xd9d2e6d4f25a3a55bcdaf,38,60),(0x427ffc13e0aeb9df97ad,40,43),(0x115768bc514fc3905114e,40,48),(0x33a6dfc5868a51fd269e6,40,49),(0x1404c11ba8db5c8a185af,40,55),(0x209bfceccefade2a0c085,40,56),(0x99cabfabbb50e6e1e409e,40,58),(0x666e9863319d0b6e2a5d,41,43),(0x580c2fa5d9602ae9b2c00,41,51),(0x499481016ae71385bb6bb,41,53),(0x5349c80326c8ae59b8641,41,56),(0xb5790092fd0ae7f0e39bb,41,60),(0x18882f655d23ab3c6a42b,42,51),(0x28b8d7f1d17c6e633a9bf,42,53),(0x81c3a82a9745ce2b7012c,42,56),(0x26ef1eb327b853cb8e035,42,60),(0x620d0e16cea49bd655d,43,43),(0x58f654921a4252ef1395,43,49),(0x46173a9a9b56632b87f7,43,54),(0x521fd27041087eeab20e,43,56),(0x28f2f5e5b488c3fc608f2,43,60),(0x34382ec7f56aa6ed91a314,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1753 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1753

namespace W113Vega13.C08.N1755
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1755
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1755.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x6ff5c49ad525cd890d4,0x111001020011,[.raw 2 0x357dff5 12 0x13c0135012f06013a022404]⟩,⟨2,0x97e61091354836037b8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x12c1194d4dbb7c8aef2,0x110010201111,[.raw 2 0x35f7f55 25 0x193c1934323119304b2e012b01280a1e1e160a106415013b02]⟩,⟨2,0x31e58dcb4dd71d3e802,0x110210000111,[.raw 2 0x35f7fd5 12 0x131012f012e022408013302]⟩,⟨2,0x15f70348cf979b76cae,0x110210001111,[.raw 2 0x35f7f55 14 0x131012f012e022402030a013b02]⟩,⟨2,0xc88eabcc5646e4725a,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020133012f012e06]⟩,⟨2,0x2f111caca0333decd64,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013102]⟩,⟨2,0x6327254cf68e0c09122,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x2284f30f479662e9d2e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0xecd1eb5d46d4a2c4ca,0x1001100111200,[.raw 2 0x1f5f57f 10 0x133012f012e06013002]⟩,⟨2,0x3a5b42c3ad6eef7408e,0x110101020011,[.raw 2 0x35ddff5 27 0x1e3c0f3805350f32012b6e240420041e1a1d04130a0d7817013a02]⟩,⟨2,0x126758a45ddcd112458,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13b020130020304]⟩,⟨2,0x996229594e34bb7154,0x1000110121100,[.raw 2 0x1fd775f 12 0x13a022404013c0135012f06]⟩,⟨2,0x4a9b642d787036df386,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x8537a85a6f41c9e3b54,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2e4a859d5d739edb802,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013802]⟩,⟨2,0x3ceb88e9092efb9367a,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x3603b90eef9ca875a4,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013502]⟩,⟨2,0x14e1aa6781345e3e64a,0x1011011200011,[.raw 2 0x1d75ff5 27 0x4b3c01af3b4b3819346431022a03281e1f14193c1601e115012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1755.length) := [(0x99412fbd7c174845ee,3,38),(0x24116127ae2df8d62a8,3,40),(0x4bef64e1b90b66c900c,3,43),(0x17429ef5a500680d3f8,13,60),(0xcd22bd6c2ae7b45af06,14,52),(0x2ba6ec6cf85c51e08fe,14,55),(0x2e2fcb4f8244a1493fa,14,57),(0x1402fc315ba53bed7788,14,60),(0x1d27e524da604c6a84e,15,46),(0x841b72ac81263cd4948,15,52),(0x25aa5a40800ffd09db0,16,46),(0x1394b84c64a89d93f902,16,52),(0x835b9322b03efc7a42e,16,54),(0x1c160d42b0feea422a4,16,55),(0x5627abcafe84b4fbcee,16,57),(0x184a7c0fd68ca213547c,16,60),(0x2ed8bdee9228c5bf610,17,46),(0x9189e8d232df8e83d34,17,52),(0xb6a0696d626958fb052,17,57),(0x11bf996646a809e8f742,18,46),(0x94a0807c10c63a60d4,18,52),(0x9427dcc17929b863834,18,55),(0x368388949214a161ad4,18,56),(0x136aabb8ef23a2377fa2,18,59),(0xbe198c5e19a841e3880,18,60),(0x71c4981f019a56eaf8a,19,46),(0x35794326ccc224ddf6,19,57),(0x1c7a1d5e296aaaa29e6e,20,56),(0x19c23a83a3f919855aca,21,49),(0x86de5a4722c91fdb85a,22,56),(0x10df8264299d3eb83a40,22,60),(0x2fca55c754857c59dcc,24,24),(0x472d5d0dcfe55bf234c,24,39),(0x43ddfcf248666c2ed2,24,43),(0x1688ff08a105229380a4,27,36),(0x121a3a47fb9263e84c9e,27,49),(0x42b5cef0d8a459a7114,27,56),(0xb72a8cabe43a6c7e2d4,28,59),(0x48558d546aa84b0e550,28,60),(0x84078598f0c90f7e798,29,52),(0x13ac822f9fd8ee4c0832,29,56),(0xab7da95ef9766c47f0a,29,59),(0x347bbf396a82b3914558,29,60),(0x2c6d394a29946a3f08,30,36),(0x11817db1da67de1231c,31,31),(0xec99a4a5d37841cd11e,31,46),(0x15812654616b8930e85c,31,49),(0x9a9b6abafa066e4106c,31,54),(0x1e40ab60ca89d00c9858,32,36),(0xbd08c29c2e5ec92f118,32,46),(0x6ac5008fc8165d9f988,32,54),(0x82c528348e420d7eae,33,46),(0x1f9c2b2661e7693c482,36,38),(0x2322d63d592e61496f0,36,41),(0x669cc79c7784a68a700,36,43),(0x1c3e1d9e91e5be705f52,39,39),(0x46bdf1af81fd22395,40,40),(0x203c53ba25af1b27c0,40,43),(0x1383b31d25351d28427,40,60),(0xc07a12a4ec64ccf07c,41,60),(0x64ee8e992b87d15a4b,42,46),(0x23d6639c3b6f3beacd8,42,49),(0xdf60d6b536bfc7884,43,43),(0x246ab7f5ed5cf895b3f,43,45),(0x1ac7ffc9734efefe323,43,46),(0x91debe8fa7100e176bd,43,49),(0x4431aacb03429b57202,43,52),(0xfa08dab7ae3ec72bb2,43,54),(0x320995c01c90c89516c,44,59),(0x12caaa346525d2743966,48,54),(0xe841ebbd0fe3fcc6c7d,53,57),(0xa5e9d61fd682ed48356,55,55),(0x830d216295f6774056b,55,56)]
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
theorem conclusion : AffineWireTree.Solves t1755 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1755

namespace W113Vega13.C08.N1756
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1756
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1756.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5cb802863e0dfd8828cc00,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x50b020a30bd259a7a465c0,0x110210001111,[.raw 2 0x35f7f55 31 0xf3c0f3928360f342831192e022b052714220c1f061d08145a034b1b013b02]⟩,⟨2,0x45899b20208c8dadf88be0,0x1101001011012,[.raw 2 0x177dd77 31 0x13702643c733919380f3405332831062b0328018c273c230a22041601af19]⟩,⟨2,0xcfcab3830c58236b05a40,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013002]⟩,⟨2,0x3c3884e8125d4f7d15e280,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013102]⟩,⟨2,0x281aba156072f54782c5e0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x56336798dedcae38d77e00,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x30f81aa76ae0857fdd3200,0x110201010011,[.raw 2 0x35fddf5 35 0x193901fa3801fa3701af310b2b012807842450201e1e01d21d0a0d05ee17013c020304]⟩,⟨2,0x9bd9159a598eed4265940,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x59b8a6ad78a260bfc75280,0x1101001210001,[.raw 2 0x177ddfd 21 0x193c1939193832371935012b012832233211012702]⟩,⟨2,0x1315f09a706550f3512fc0,0x1011011200011,[.raw 2 0x1d75ff5 28 0x4b3919381934643364317d2d022a03281e1d32191e1601e117012e02]⟩,⟨2,0x2490dccffaacf65d3c1f60,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2ba501e5e6b490a00fc9c0,0x1010010200110,[.raw 2 0x1df7fd7 23 0x1380203a92c0b2b062a3c1f0a1c0a1a32163c1203c211]⟩,⟨2,0x75ffb6e867479c9c9bd00,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1756.length) := [(0x1c15584c703dba91e89a980,3,13),(0x43702beac2650d3a512140,3,38),(0x26518f4e44720b01ed4500,3,40),(0x2abb5205de545c7fb61ba,13,43),(0x7b449eed55ca6c84be0fc0,13,46),(0x121bf20890f2f3806242e0,13,52),(0x33b955bca756f16408a9a0,13,57),(0xcad40a06af7d8366bac680,14,49),(0x1ba4900aece34f44c7d440,16,36),(0x962f8c217b6644c1f17ba,16,43),(0x5f6db30431fa94c095eec0,16,46),(0xccbcdb9a24e6dcad62df00,17,57),(0x111cba428b8c533f49be960,18,46),(0x13172aae54ff72e366ee340,18,55),(0x319f607d5b8fb4cd3171a0,19,46),(0x67957da530615d03e882a0,19,57),(0x205e30a95a937ddc3affc0,20,36),(0x9cdef1696393568cfa2d40,20,51),(0x297561fef5b972c17382e0,20,56),(0x5c4a6cdf72df64916ee3e0,20,59),(0xca7f13273f6d9804be6680,21,49),(0xe0c3d42f343c6fcbd620,23,56),(0xd382da15376b639c170fa0,24,39),(0x767aaf97655f7f9fb89e0,24,43),(0x24f381660e8e93871664a0,24,57),(0x5ec9c970adfce53f9b6720,24,60),(0x2fcd2e9d1a6f79c23ca6c0,25,49),(0x2e84b7572f2cfcd86cf140,25,56),(0x39d6480a9f6e51b8850280,25,57),(0x5acbcdb3bc35501e8ceda,26,43),(0x1350bab95a905f98d5d1520,26,56),(0x2e6bafbe3a4cffe2eda00,27,43),(0x70d210936cc682d493b040,27,49),(0x36b816e6312ae3f54d9e20,28,36),(0x7d9035859e795a78302e20,28,56),(0xbf8284fe268e8774c85fc0,28,59),(0x12a203929b11c83143d1fe0,29,36),(0xad6af584893ecbb11c03e0,29,45),(0xdb1cb642e1b673a36afea0,29,49),(0x37fb4a874f091e36e02c0,30,36),(0x1144824bb5c6be2a3d7920,30,56),(0x12336d4d7349925310192a,31,43),(0x179e90c4c1f042225b812e0,31,46),(0x3180c6123e6e86260755380,31,49),(0x48a102b0a7a5fa1559ffc0,31,54),(0x4aa589d668b2e581cc1fa0,31,57),(0xd040f76ea1ecc1c36d62e0,31,60),(0x8f406c4bbd31c617fac720,32,36),(0x602c3979a2d680eb3a2b20,32,46),(0x25285ad05c083af30ab760,33,36),(0x670a3ed5493f9cee9300,34,40),(0x1bda7c7d3acddd30555180,35,40),(0x1e62e6224d7b739547350,36,42),(0x292f2e747d86bc88ff2500,36,46),(0xc4436bcd2bface5198ee0,38,60),(0xedd7bf60cad166cb8a9df0,39,39),(0x191d3c9862b5bbfeffab8f0,39,54),(0x28a9662cc310c7fa3af40,40,43),(0xa6e79e6b44530db91d6e0,40,51),(0x303398c1a06bed3d37c40,40,55),(0x17670b7cec14cac498088,41,43),(0x195f5cfbffdb9539f7280,41,57),(0x6f357e04f03437f6b179,42,43),(0x28a9b155b0fc8fe3d693f0,42,56),(0x41b085ff15360e3a41770,42,57),(0x147beeec55536385e41027,43,49),(0xe03b0588c861732f40a3f,43,52),(0xa5dd047611ba36622802f,43,54),(0xc6b3484c01b325dc98600,43,55),(0x3eb6d6125172009415755d0,45,54),(0x1349180bb8c287fb49a4e80,46,52),(0x5de2bef40888142db2e2e0,46,55),(0xfb3e05de475b2fd891f370,46,57),(0x5ea3948f58fab1b80845b0,52,54),(0x14f11f1151740cf97485180,52,55),(0x12f9143ca437cdbbe5b7780,53,53),(0x8fcc1bd0faef07ef709d90,55,55),(0x39c2013d7bc2f6765300d0,59,60)]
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
theorem conclusion : AffineWireTree.Solves t1756 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1756

namespace W113Vega13.C08.N1757
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1757
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1757.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x42c2555a55ae6489e297c,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020133012f012e06]⟩,⟨2,0x647a9fb60cdb18d8f8d8c,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020133012f012e06]⟩,⟨2,0xabddefbcc7c36c861dc0e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0xa5cc5e3829bc610920996,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x9d33b6ce0fe27ea3b094,0x1001100111200,[.raw 2 0x1f5f57f 10 0x133012f012e06013002]⟩,⟨2,0xd75918137e51802af0aec,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x69383978898b4e0731822,0x1101001021011,[.raw 2 0x177df75 29 0x13702193a053923380a3514310530022b142701260620021d14182d19]⟩,⟨2,0x684e92869a66e648904c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f02012e020604]⟩,⟨2,0x51948f00bdc7f24df8c9c,0x120101010001,[.raw 2 0x37dddfd 15 0x193a012b01261907012f012d012c06]⟩,⟨2,0x9abc31a26687de027e370,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x321676cf6b4124850cabe,0x110101010002,[.raw 2 0x35dddff 17 0x193a012b012619070134012f012c020308]⟩,⟨2,0x5c150d2a6cf6fe7f2c4ea,0x110101011002,[.raw 2 0x35ddd7f 17 0x193a012b0126320319090134012f012c06]⟩,⟨2,0x5fccea09d534eff9e9ac,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x1617323ad835a4cce02ea,0x100101111200,[.raw 2 0x37dd57f 8 0x12e020604012f02]⟩,⟨2,0xc1ba707c8fd6eff287fca,0x120101000011,[.raw 2 0x37ddff5 15 0x13a02192f192d192c012b0126190b]⟩,⟨2,0x23dcf70c24a09e4fe414,0x110101001012,[.raw 2 0x35ddf77 23 0x13a0203040d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x1d0bcfb6d7955607e1a7c,0x110201000011,[.raw 2 0x35fdff5 24 0x13a02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x4fb278051bce8cd1bde8a,0x100200111100,[.raw 2 0x37ff55f 23 0x12e020f3a05380a3305310a2f021f04180217020d0f13]⟩,⟨2,0x113853de83fd875463e6,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404012c02]⟩,⟨2,0x7d82823f3a0b4ec33796,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x16ca0bcd0f038ba7d7c5e,0x102101110000,[.raw 2 0x37dd5ff 8 0x13502012f020304]⟩,⟨2,0x5c89551d4661f90cef6e,0x101201110000,[.raw 2 0x377d5ff 31 0x13502193a0539143605340f33142f0f2d012b061f0818021702161403281b]⟩,⟨2,0x317bf116d71b25b4b7986,0x110100200110,[.raw 2 0x35dffd7 25 0x13a0135012f012e012d0a193419331931012b01263203190d]⟩,⟨2,0x6e1f958dd8e762cec4dea,0x1001010210011,[.raw 2 0x1f77df5 31 0x283a28382d370a362d31052f022b7822021d1c19241873170139012d012c06]⟩,⟨2,0x4c814e50934e1119e114,0x1110001000112,[.raw 2 0x15fdfd7 36 0x139013801370601c83a19347d31322c062b012819270196230182180a1601c803019617]⟩,⟨2,0x2a56d63bab58af803d42,0x110100001112,[.raw 2 0x35dff57 21 0x13a012f012e020308193419331931012b0126190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1757.length) := [(0x556cd1e8c99c1ae017e84,3,41),(0x22c752bb8e84539466218,13,14),(0x9c582607f6dcadf9e1e90,13,55),(0xba9154e144bb06c77d848,14,14),(0xb1e396bc9332ada69df64,14,49),(0x102dced18a2df57512e714,16,33),(0x4004d618391a524977b4c,16,46),(0xb766df59fa6d6a3e1e452,16,54),(0x41971eb4fa1c802413904,16,55),(0x1e190c16c85965c26d3230,17,46),(0xeba652c270b4ffe3dc4,18,43),(0xc6897ceda6801089884ac,18,51),(0x3a13551c91c8ad1114758,18,55),(0x6b119dacdee74847948,19,46),(0xb4700106f2322d7e36b80,19,51),(0xc4209e25971e76d9f3f1c,19,55),(0x41fe8d565f8e21fe2501c,22,45),(0x7425fa67e5d4bfcb95636,22,48),(0x6798e15135f6eae8ae1cc,22,54),(0x2dc586ae847c4f3a57d48,23,32),(0x23cfe7a47df43dc12bf2,23,43),(0x7d8728b684fd6aa562e8c,23,53),(0x9f4f3e0a7c59775d667b0,24,24),(0x32c8c842d680167f22824,24,38),(0x2811c72414d716ccf3284,24,40),(0x57c9c8f6d6749e08ff1e,24,42),(0xf27a20ec1f67143f83b4,25,29),(0x1c937e5ee830c3d1d9a248,26,45),(0x2538a5cd35e09a3528ee00,26,56),(0x1b3bb8bb771c6384c909a,27,49),(0x489407a4728e626ff4f14,27,56),(0x11e8d0c91eab47247070,29,31),(0x48b8be16d1fbd55b24ca,29,40),(0x67c20ba24fbd933488534,29,52),(0xdff1f015e4e52796330f8,30,57),(0x534734033c160b048d4a4,30,58),(0x107163ea45e8217efa102,31,43),(0x4a42dc7f5b29498e9d220,31,49),(0xada9eec6a2b1b8fd26940,31,56),(0xb486f473510d8f4c694a,32,40),(0x628ccdc0babd257bef1a,33,40),(0x69388bd37c84868e66410,33,58),(0x8c63facce97262e27e73,38,39),(0x3ed2e2a6646416b3b7877,38,45),(0x6a6ab96928dca9611907,38,56),(0x34804cae6d188c2dd35fb,38,57),(0xb9cf873f06d971831dafe,38,58),(0x4580a6212b03bb603e1b,40,43),(0x5b9315bf2af355097e2a3,40,45),(0x377bb5e76d487a8f579e9,40,49),(0x51db59a718af93238262,40,55),(0x337c75377621fa6b41b8,41,43),(0x3de7314f9c9e10c20fe89,41,44),(0x3ecbfbf2cfd6cbfb59ecc,41,49),(0x176b07943f1d3905a3364,41,51),(0x21f9ea861218998a45efe,41,58),(0x1056eda838a7ed5a1f4a,42,43),(0x26669e382e7a3b75f0944,42,49),(0x73b5d8053dac5a579b7ba,42,56),(0x112e717e3104ff623743,43,43),(0x30c816788646a732e5d1b,43,49),(0x2b0f09c254e9d83143cf8,43,52),(0x130c267a3e9ebcac96ecd,43,54),(0xdc60b318e0799091c410,43,55),(0x17183602275273645433b,43,58),(0x137a8249bcf5d26fd01f4e,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1757 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1757

namespace W113Vega13.C08.N1759
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1759
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1759.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2a9f7a625b73a8323e8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x13b73afd0284e2d3b0,0x1001100111200,[.raw 2 0x1f5f57f 10 0x133012f012e06013002]⟩,⟨2,0x1eedd673e554eab6a3c,0x110210000111,[.raw 2 0x35f7fd5 12 0x131012f012e022408013302]⟩,⟨2,0x1b24717927773aca44c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x4757bfe4097a226bdbc,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x1fa57df4d2b6d74d920,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0xb01467802bb8ac608,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x134b09ed91d8bf59324,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013002]⟩,⟨2,0x2aa2f2e46bf129992c,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013502]⟩,⟨2,0x1dca642f6f484c61808,0x110010200111,[.raw 2 0x35f7fd5 32 0x23371e3446312830462e032b012a6e230e1d021a0e161e10060e01911b013302]⟩,⟨2,0x1d976a2adfe9f49f6e8,0x1020110100100,[.raw 2 0x1fd77df 12 0x137020c0401380131012e06]⟩,⟨2,0x18efd2b5fc2e59dfb0,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f0201330130012e06]⟩,⟨2,0xd563a2db95dfc3e9ac,0x10110201100,[.raw 2 0x3dd7f5f 14 0x137020304013801350134020b08]⟩,⟨2,0x13e18bd5232d0d4b970,0x1121001011011,[.raw 2 0x177dd75 8 0x138020b04013702]⟩,⟨2,0xe99fa0b55b535fa314,0x1101001210011,[.raw 2 0x177ddf5 14 0x13801350134020b080137020304]⟩,⟨2,0x189b454a16ffd5f637c,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x45509aaf6da33789a8,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x13801350134060137020b020306]⟩,⟨2,0x1690e1527cee2bd9078,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1759.length) := [(0x3640edf553ed19df368,1,16),(0x3575fa4b21b796ced00,1,20),(0x109af5716aa5a7372a98,1,31),(0x82b236cc8bfff22038,1,42),(0x2cb752a62bf1106fe0,3,25),(0x14d002749d1bfbb7b00,3,38),(0x3200736420333d59e58,3,43),(0x3fa02072dac9a347904,13,45),(0x4055ca84da432be74b8,13,49),(0x5053e0c743b0aaed18,13,52),(0x421b8ae1353fb22010c,14,52),(0x114f92a46ac0ae6b320,16,43),(0x69979454599fbad418c,16,45),(0x4d743bdd9016acfaa18,16,46),(0x463a87e1202ff3bb5e4,17,52),(0xc31a55f3a436e8f6b4,18,45),(0x9c8534f789bc50ec13c,18,46),(0x5d4e6901828607e7ad8,19,46),(0x53b5152ad7e6d3638c8,19,52),(0x38ec384d4a4d3512058,19,56),(0x4cd73387aa84b48d460,20,45),(0x17a44e420e54a027c14,20,46),(0x9549be7351800383f0,22,45),(0x146acb21bee004ecbf8,22,51),(0x2cf00f64cf738c3ab0,24,43),(0xa22c08a4c91360131d8,24,45),(0x2dbbdaaa77cc92bdad4,24,46),(0x120ce071497e1343a94,24,55),(0x13f2c192b78926728f0,25,29),(0x2613b5623e853c0360,25,43),(0x7f0882748d8b3fa6550,25,49),(0x1f7b3061a0efb14de54,25,52),(0xf13502b4b26ae6fa50,26,29),(0x466d5d3a00c98bc9b6c,26,45),(0x2f2119f9d32f6c7f80,29,29),(0x1efc749d77bc3e6d98,29,33),(0x1e58aecdb21af875d4c,29,44),(0x1ccd6d1006f10416fa4,29,48),(0xa7e38f1ba22c3f5a64c,29,49),(0x262c124c936221a448,31,31),(0x7cdace4da4a96e928bc,31,55),(0x68f251a09d1252189c6,33,46),(0x41e047645dd9150b74c,36,39),(0xc67e16949f6bbf42a8,36,43),(0x130ac1c81fd54c842324,36,46),(0x8170c052c9558fec0c8,36,49),(0x1a43473eede39fc2d144,39,55),(0x46f948a1d1abb7ee0,40,43),(0x5cfd33ea1849d4214e,40,45),(0xb9111cc36d56deccd1,42,46),(0x1cead88fe13ec57c22,43,43),(0x4557b2fb6023489e68,43,44),(0x64c60446e5b80b6e90,43,45),(0x33797181128b30fc4be,43,49),(0x1d1ba0a856b65c4a1ba,43,51),(0x26767cb298cef22b72,43,52),(0x3af3f70b1cd1e3445e,43,55),(0x56358bc4b04e922e712,44,55),(0x6f3c7945eac3fbe7af8,45,54),(0x96ff52216a44d424a2b,46,50),(0xcea18cfa63a990033a0,46,51),(0x1f64b6c116f2ad8b9a72,46,54),(0x13f94b8ded69b247f6e,47,47),(0x1d97e3772e95e5d447c,47,52),(0x1340f095d109b0818e6c,48,49),(0x71fc2380471e63879ee,48,54),(0x1a0bda6a38ec8bbf4990,49,54),(0x65aa2baaac6d73806d8,50,54),(0x21403a3160dd5b445884,51,51),(0x672eee94277738b6176,52,52),(0xc63c5cb574373af97d6,52,54),(0x25946b6554298df108ac,54,56),(0xc39e92ef487f2b7cd8,55,55),(0x67f7ba83db86fc8532,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1759 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1759

namespace W113Vega13.C08.N1760
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1760
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1760.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x25899,0x110010200111,[.raw 2 0x35f7fd5 23 0x14380f30012b2823021e081d08160810020e2813013302]⟩,⟨2,0x271d0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x2c6f9,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x1e524,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,24399,0x1000120111100,[.raw 2 0x1fdf55f 32 0x7d3801af36323401fa334b307d2d0c2b02261420141f1419461802de19013102]⟩,⟨2,20587,0x110210000111,[.raw 2 0x35f7fd5 19 0x1438142f012b081f081d021b0a102d0f013302]⟩,⟨2,0x1a322,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013002]⟩,⟨2,2449,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f0201330130012e06]⟩,⟨2,26162,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013502]⟩,⟨2,13439,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x1b45d,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,73792,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1760.length) := [(2213,0,0),(7417,0,1),(7716,0,2),(7087,0,3),(6143,0,4),(7235,0,5),(6755,0,6),(5953,0,7),(7918,0,8),(6567,0,9),(8049,0,10),(7304,0,11),(6606,0,12),(3243,1,1),(6393,1,2),(6626,1,3),(7612,1,4),(6756,1,5),(6514,1,6),(6614,1,7),(6589,1,8),(6624,1,9),(6872,1,10),(6651,1,11),(0x1c5a4f,1,12),(9796,1,29),(0x195f0a,1,34),(0x2f8954,1,36),(0x3dff9,1,47),(0x9977c,1,54),(0x120db8,1,55),(2990,2,2),(6699,2,3),(7188,2,4),(6873,2,5),(6719,2,6),(7317,2,7),(6195,2,8),(7034,2,9),(6597,2,10),(6594,2,11),(6596,2,12),(3390,3,3),(7088,3,4),(6798,3,5),(6742,3,6),(6822,3,7),(6778,3,8),(6790,3,9),(6777,3,10),(6736,3,11),(6807,3,12),(0x3056b,3,15),(27422,3,20),(0x63562,3,24),(0x1038ed,3,29),(0x19445c,3,32),(0x892f9,3,36),(0x8afd1,3,39),(70815,3,40),(0xfdd98,3,54),(0x1e68a9,3,55),(2329,4,4),(6917,4,5),(7608,4,6),(7987,4,7),(6441,4,8),(7648,4,9),(6340,4,10),(7139,4,11),(7388,4,12),(3310,5,5),(6902,5,6),(7012,5,7),(6836,5,8),(6767,5,9),(6488,5,10),(6625,5,11),(6937,5,12),(3225,6,6),(6182,6,7),(7043,6,8),(6490,6,9),(7196,6,10),(6825,6,11),(6557,6,12),(0x1c9d27,6,56),(2580,7,7),(7740,7,8),(6015,7,9),(7702,7,10),(7007,7,11),(6587,7,12),(2904,8,8),(7375,8,9),(6047,8,10),(6800,8,11),(7059,8,12),(3144,9,9),(7224,9,10),(6747,9,11),(6582,9,12),(2917,10,10),(6657,10,11),(7281,10,12),(3287,11,11),(6702,11,12),(3240,12,12),(0xc3712,12,46),(0xcf274,13,45),(16745,20,43),(0x9e063,20,45),(26082,20,49),(0x2ee95,21,45),(6286,22,45),(0x5bd7e,23,45),(0x33951,24,29),(10888,25,43),(0x21ee8,25,45),(74980,29,39),(11425,29,43),(72021,29,45),(0xde584,29,48),(0x178f5e,29,49),(0x5e0bc,29,51),(89245,29,56),(0x5fcb7,31,45),(3414,31,47),(45196,31,55),(0x6cd62,32,56),(0x1a8cd,34,43),(0x23717d,34,46),(0x11bfe8,34,51),(0xbc0db,35,54),(0x258a1,36,43),(0x83454,36,45),(0x147afc,36,46),(0x2eae1,39,54),(0x72596,39,55),(3178,40,43),(348,43,43),(0x22915,43,49),(37018,43,51),(19459,43,52),(27152,43,54),(14275,44,51),(0x2d7fc,45,45),(0x1da902,45,47),(0x13aa61,45,49),(0xe3562,45,51),(0x33274,46,51),(0x20ff5f,46,52),(0x1d0384,46,54),(64319,47,48),(0x9c145,47,49),(45270,47,50),(0x15c71a,47,56),(0x42d94,49,52),(0xedf15,49,54),(0x249c79,49,56),(0x696ac,50,54),(0x4335c,50,56),(0x1d8bf1,51,51),(0x224f62,51,56),(0x8d5c7,52,54),(0x15147f,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(991,![4,-7,2,0,-5,25,-13,-38,-38,10,-6,40,23]),(33,![12,16,40,0,-5,-20,9,-16,15,-12,-27,-2,24]),(2251,![31,3,-13,0,-28,-5,16,40,-29,21,-29,-3,12])]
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
theorem conclusion : AffineWireTree.Solves t1760 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1760

namespace W113Vega13.C08.N1763
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1763
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1763.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xc5c795a7ca9b030cc8b0,0x101001010021,[.raw 2 0x377ddfd 23 0x13802192d322404210219021702150e140410020f4113]⟩,⟨2,0x102d6edbcdd96654b9f52,0x1101001010021,[.raw 2 0x177ddfd 8 0x138020c04012702]⟩,⟨2,0x8917dd0009ea35391dca,0x101001020011,[.raw 2 0x377dff5 27 0x138027d2d0b2b0b2601fa2414210a190a170a1546141e0f02c515]⟩,⟨2,0x822d752cd636fec440de,0x1101001020011,[.raw 2 0x177dff5 13 0x138020c04012b192701261907]⟩,⟨2,0x29a0d8d0f9f9dcd47756,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0xbd11b5d3c40e14b61b80,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020133012f012e06]⟩,⟨2,0x5d1f94f821e1d596720a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0xb78b786247f83b3b0f8a,0x1001100111200,[.raw 2 0x1f5f57f 10 0x133012f012e06013002]⟩,⟨2,0xa9ca227be5aa4b9e2080,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0xe28838d4b76fd1a05a20,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x282979f651d8b2be8c66,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201330130012f06]⟩,⟨2,0x488e0356fd7cef71b296,0x112010000111,[.raw 2 0x35f7fd5 10 0x131012f012e06013302]⟩,⟨2,0x7ebbaab078dfc290b7de,0x1001101211000,[.raw 2 0x1f5dd7f 8 0x133020130022204]⟩,⟨2,0x9483e5ace09c89f13428,0x1011010000112,[.raw 2 0x1d77fd7 10 0x12f0201370224022306]⟩,⟨2,0xbee7aede877c9a35f69c,0x101201011001,[.raw 2 0x377dd7d 12 0x137020135012f012d022408]⟩,⟨2,0x147cd40b3a8d5661457a0,0x1001001210001,[.raw 2 0x1f7ddfd 30 0x136020c047d317d2e052b361e021d021c021b041a32143610020f028917]⟩,⟨2,0xa656df085ba661fdbdd8,0x10110101120,[.raw 2 0x3dd775f 8 0x127020138020c04]⟩,⟨2,0x1c45b74fc25a5eb06574,0x1011010000121,[.raw 2 0x1d77fdd 12 0x12f020138012d012c022408]⟩,⟨2,0x49904b9cb9a8fcacc4d6,0x110010200111,[.raw 2 0x35f7fd5 8 0x130022204013302]⟩,⟨2,0x5c72d1f3cde22b6e83ca,0x100101010021,[.raw 2 0x37dddfd 12 0x138022404012f012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1763.length) := [(0x26d56f09e4ed12a8d4ce,3,40),(0x1125fb8620113add6bf6,3,43),(0x9461060677f8a1e94184,13,13),(0x1f6f180f527e21cad94,13,29),(0xd597512f88c6c541a48,13,43),(0x4682ba402b49986c1d00,13,47),(0x8c5b0651fbefe2bae948,14,14),(0x3487901fdec6e8ae9f30,14,43),(0x164d8c121e9dff5654e20,14,47),(0x33f0ccf7ee581a67d6b8,15,43),(0x2adcaac271615a5f6dd48,16,16),(0x3f2a689e2e172e44c8c8,16,31),(0x3e89565b59010b8d43c8,16,43),(0x1e3b4c70da6db48bd0392,16,46),(0x38257c05a59e363a378a,18,43),(0x2afa5cb443caa4756a528,18,45),(0x344de402a822c7ab60d32,19,56),(0x1226322472958d8228874,20,24),(0x290b965c2696e99e2348,20,47),(0x1435d28620f47994ff4a4,21,49),(0xbe440b426c191cfd8b52,21,56),(0x69b6281ed6613d5f8da,22,43),(0x2f1232e41f4fda9a6386c,23,54),(0x32590a2f0469b54a981c,24,24),(0x816946ce20d654dcabe,24,42),(0xafb0ede8ef43392edd0,24,43),(0x34590045346255378706e,24,51),(0x486edee3efd157a48f2a,24,54),(0x6226246f973584578b50,25,29),(0x33f18005e93856853d60,25,54),(0x3f0612e3963118834c6,26,43),(0x2277f065709605fe3260e,26,45),(0x27cdd9940faf92eb0f44c,27,36),(0xe9e945785bf7a9a3f6ae,27,39),(0x1209cc0a5b39a750340fc,27,45),(0x30be56a4c3838c1ea8ad0,27,54),(0x349e06739f972a4714bdc,28,36),(0x12fb9b15d3a4e2f0b2d3a,28,45),(0x1779f3e006ccd559a864e,28,51),(0x4ed4d5b790c2a7510864,29,31),(0x5feae8f562bd672912a,29,38),(0xb1217d4775d4fc57196,29,40),(0x8115a64d90cae0f2a320,29,51),(0xaff0596212ededc77014,31,31),(0x4d67908f0df1ee66b0d0,31,32),(0x17a12bac324c8fd5d70e,31,40),(0x1443b03811f7e7ebd76,31,42),(0xd953570e61f518733046,31,50),(0x2fcd1a4092cbcf0cf334,32,32),(0x107192bb2272ae2f44ce,32,42),(0x1f02fc36b0aec8f503a8a,32,46),(0xc7795805ae9613ba072e,32,53),(0x2a84bf6b6835b9004ddce,33,56),(0xda19691b99a1ec345c6,36,40),(0x413721a58663aefd06ec,36,42),(0x3b6ac9e34af7985a032,38,40),(0x1a00a4adf480286a4555,38,50),(0x4135d2d02b299e1f2667,39,40),(0x16fb8d501a0702e93695,39,42),(0x5d4b97554a55f24bd68,40,43),(0x454321f35d52bf81b426,40,45),(0x36d74c244d3010e366e0,40,56),(0x70b953d2c09500d527c,41,49),(0x27995e6e3d5c0ac717b8,41,54),(0x59657e6c92b93813451f,41,55),(0x68195d4f2e4a3b0f5cd,41,56),(0x2c83dce10afa9b99b17d,42,45),(0x3c8dd2dfc1dff09d819,42,54),(0x1ace9100740f954a262,43,43),(0x4a8458f648b17a36b739,43,55),(0x37404a4798867f578e18,43,56),(0x2dd99d57c12e56d5eaca0,51,55)]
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
theorem conclusion : AffineWireTree.Solves t1763 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1763

namespace W113Vega13.C08.N1765
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1765
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1765.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xb31aa7917def3c0ec657a,0x2101001010011,[.raw 2 0x377ddf5 6 0x13902013802]⟩,⟨2,0x2dad5beae55cf36baa68c,0x1101001020011,[.raw 2 0x177dff5 11 0x13902012b192701261907]⟩,⟨2,0x19c3be85db890968a6698e,0x1101001010021,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,0x1445d326430d735a3c4c1a,0x1101001010012,[.raw 2 0x177ddf7 20 0x139020138013701360131012f012e012d022410]⟩,⟨2,0xe85f5003db50fd505338e,0x1001100111200,[.raw 2 0x1f5f57f 10 0x133012f012e06013002]⟩,⟨2,0xe11832b6958a8fd0c68a,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020133012f012e06]⟩,⟨2,0x8e55b5a5e268422e62d2c,0x112010000111,[.raw 2 0x35f7fd5 10 0x131012f012e06013302]⟩,⟨2,0x281d9d214c87ca01e973e,0x1001101211000,[.raw 2 0x1f5dd7f 8 0x133020130022204]⟩,⟨2,0xe6c2844c5550d89873bea,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x3f8ea3bd32f30902c7be,0x1001001210011,[.raw 2 0x1f7ddf5 34 0x5f395f362d3446335f2d012b0a21121d0a190a150a14141301d71901380131012e06]⟩,⟨2,0xb00d0becfa7e6d93fd0f4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x20071e527dc8a3f54b6c30,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x96a5654fcc6ccabcce71e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0xce39fb16e247bdb9ffee0,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020133012f012e06]⟩,⟨2,0x280e7a536cda3db64990,0x210110101100,[.raw 2 0x3dd775f 10 0x1380131012e06013902]⟩,⟨2,0xe13a231b37354d1c8e69a,0x110010200111,[.raw 2 0x35f7fd5 8 0x130022204013302]⟩,⟨2,0xc2f4a1530e467cf381d82,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f02012e020604]⟩,⟨2,0x87d66ad763590331bb756,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013902]⟩,⟨2,0x17078a4d56d46e4f7db37c,0x1001001210001,[.raw 2 0x1f7ddfd 30 0x136020c047d317d2e052b361e021d021c021b041a32143610020f028917]⟩,⟨2,0x1862236330e4b73e034948,0x101201011001,[.raw 2 0x377dd7d 12 0x137020135012f012d022408]⟩,⟨2,0x38bb941a635e7471f0ef2,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020136020c020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1765.length) := [(0x3497a92b8b7df40af07dc,3,40),(0x33adf6e4fd5a51dc907d4,13,43),(0x1310643111222b51f818e0,13,49),(0x4593218890c8867d6d206,14,43),(0x311c1837c4c1812250fd68,14,45),(0x7fc8005c413aa512a3de,15,43),(0x96a023681d0fc73b4f4ce,15,45),(0xa70ca1210fbd473850452,15,46),(0x70180ced29d585675221a,15,57),(0xae6f7655ba6a1092d5ac8,16,16),(0x88bca34a515d61e503c90,16,31),(0xe94bff9a55a6dcecb161c,16,33),(0x705a630870341ab3ce7cc,16,43),(0x57350357b583f816605ade,16,45),(0x7114ba2945b1b1b86066aa,16,46),(0x1376275a46714abfb2eea,17,46),(0x94487c59044b5677e9a14,17,57),(0x2e9ca1eca2cc68b399108,18,43),(0x9c92f240a359065bbd7de,19,46),(0x1a99e4c1632f8c198f0984,20,20),(0xdb106e8a9a693d59a9fe0,20,24),(0xd60c7deb470dc918826e,20,43),(0x7f33fdb6be2b782e2e322,20,51),(0x84bb6fa0d33f3f2d62244,21,29),(0x27e7d065101ec4a90b2afc,22,57),(0xc38da5512ba8824ccaff4,23,29),(0x3b47ddce496ade8e93b84a,23,54),(0x1c49239fd5366d58f64ba,24,43),(0x72410e1ddbb57f0133e334,24,51),(0x87d15ac3ab6d077929e9e0,24,56),(0x17f5b0b215ed94ba27d536,25,54),(0x2d2f0391271e0842b4796,26,43),(0x2a7d85dbf26d1d361fbf64,26,45),(0x405266c1172832937390,27,29),(0x3f680c94b147505ea88834,27,54),(0x39603cb6aa0e5e08069b08,28,36),(0x5caf6df418964fcfa726,29,38),(0x2ea92e2105a06575de2cc,29,40),(0x5d5d2845b1aef1d63466,29,41),(0x1a316ceceb4c64bc1cae,29,42),(0xb9ed10b4fd004ee7c59e,29,43),(0x2cdea0cd613644b5a661ec,30,36),(0x2eb3edb25b76ee33ae83c,31,31),(0x40dd30727496dda8acdbc,31,32),(0x2c2134fa39bcd5f0b596ac,31,39),(0x1a41ece70867cd2499462,31,42),(0x3b46e780c35f65aeeca9a2,31,49),(0xc1f11b924fc432218ffc0,31,56),(0x9022f7df81d416edcea38,32,32),(0x271fc4aaf991992e13337e,32,46),(0x808ab19c28930c6d76e56,32,50),(0xbca2262100b28d22da6c,33,43),(0x7f311852dd511ccef77d0,33,46),(0x1f63cf7067772807ac024e,36,46),(0x1da9c735373651c77977,38,43),(0x8e06b606c85dbfa841bfb,38,49),(0xfa1ed51a7dcd757ed6c7,38,54),(0xbacfb6c96ddbb8ceba0f,38,55),(0x14802721baf42096d8926,39,40),(0x645f1888aff021d4a56e,39,42),(0xd235b67d69d7e4247000,40,43),(0x1185d1d83dfd5220a266ad,40,45),(0x63915b1b0ea7ed88d24ff,41,49),(0x57ab9a4ad72c150e2a120,42,45),(0x6149eac8b3c446b785dd9,42,46),(0x20bf173b291703ef7f3d6,42,48),(0x41458fe7f2c43a7d8bca0,42,49),(0xb1da1f5beb306f81d194d,43,55),(0x84258a5a9f2530602de252,44,51),(0x4314527427350fbc670d1d,47,47),(0x186d02cf9649107962f96f,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1765 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1765

namespace W113Vega13.C08.N1766
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1766
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1766.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,92173,0x110010200111,[.raw 2 0x35f7fd5 8 0x130022204013302]⟩,⟨2,0x1fa5a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013002]⟩,⟨2,52059,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020133012f012e06]⟩,⟨2,0x26000,0x10110201100,[.raw 2 0x3dd7f5f 12 0x139020136020c020b020108]⟩,⟨2,0x1f6b4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x2e384,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,0x1a09a,0x110210000111,[.raw 2 0x35f7fd5 12 0x131012f012e022408013302]⟩,⟨2,34318,0x1101001210001,[.raw 2 0x177ddfd 10 0x136020c020b06012702]⟩,⟨2,5168,0x1101001210011,[.raw 2 0x177ddf5 12 0x136020c020b020108013902]⟩,⟨2,0x19f6e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1766.length) := [(2992,0,0),(5300,0,1),(6175,0,2),(5452,0,3),(5461,0,4),(5246,0,5),(5332,0,6),(5470,0,7),(5355,0,8),(5036,0,9),(5151,0,10),(5170,0,11),(5577,0,12),(49054,1,1),(5081,1,2),(5506,1,3),(5879,1,4),(5594,1,5),(5760,1,6),(5244,1,7),(5663,1,8),(5562,1,9),(6001,1,10),(5880,1,11),(5339,1,12),(0x1a6df,1,43),(0xdda99,1,49),(0x1fc384,1,52),(0x7940b,1,54),(70448,1,55),(2681,2,2),(5445,2,3),(5665,2,4),(5574,2,5),(5677,2,6),(5572,2,7),(5681,2,8),(5242,2,9),(4982,2,10),(5327,2,11),(5960,2,12),(2799,3,3),(5420,3,4),(5625,3,5),(5638,3,6),(5655,3,7),(5603,3,8),(5624,3,9),(5661,3,10),(5634,3,11),(5633,3,12),(0x158a69,3,36),(66333,3,43),(0x1da420,3,45),(2975,4,4),(5184,4,5),(5225,4,6),(5294,4,7),(4978,4,8),(5209,4,9),(6298,4,10),(5801,4,11),(4879,4,12),(2841,5,5),(5858,5,6),(5516,5,7),(5854,5,8),(5683,5,9),(5579,5,10),(5614,5,11),(5762,5,12),(2792,6,6),(5704,6,7),(5881,6,8),(6064,6,9),(4859,6,10),(5324,6,11),(5909,6,12),(0x4f864,6,55),(2850,7,7),(5655,7,8),(5440,7,9),(5809,7,10),(5550,7,11),(5586,7,12),(3115,8,8),(5892,8,9),(4796,8,10),(5131,8,11),(6014,8,12),(2681,9,9),(6013,9,10),(5948,9,11),(5737,9,12),(3291,10,10),(6133,10,11),(4674,10,12),(3046,11,11),(5265,11,12),(3160,12,12),(0x21486a,12,45),(0x8da48,12,46),(0x695ec,12,51),(0x60f57,12,54),(0x2283b0,12,55),(72493,13,29),(54579,13,36),(0x4aec3,13,45),(99339,13,52),(49497,13,54),(0x36539,13,55),(11675,14,46),(59464,16,33),(23219,16,43),(0x1025d3,16,45),(0x3e9cc,16,54),(0x265ee,17,46),(0x1d54c,17,55),(6023,18,43),(94768,18,46),(0x62ff0,19,46),(78442,20,33),(0x9898c,20,46),(0x1fa1a,24,29),(0x1387a7,24,45),(55254,24,52),(0x4e10a,24,54),(49311,24,57),(2209,25,43),(1138,26,43),(94995,29,31),(0xca5c7,29,36),(0xc4b1a,29,45),(0x3177c,29,46),(75001,29,48),(0xc8969,29,49),(440,31,43),(0x1dd4d,31,46),(59270,32,55),(0x4bbba,33,36),(15049,34,43),(11249,36,38),(0x38a95,36,45),(0x330031,36,46),(0x4b852,36,47),(0xbaad5,36,49),(2695,40,43),(1155,43,43),(39007,43,49),(30520,43,55),(52179,45,47),(0xdefcd,45,55),(0xbca20,45,56),(5594,46,47),(0xa9ad6,46,50),(0xe3408,46,51),(0x1484f9,46,55),(0x89f6d,47,51),(0x930ba,49,49),(0x1c7397,51,51),(0x1c353,51,55),(0x357fa,52,54),(0x493ad,53,55),(0x4c687,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(51787,![1,0,2,0,-2,1,1,-4,-2,0,-1,2,4]),(220,![1,5,-40,0,21,16,-11,12,-24,-13,-4,31,15]),(185,![12,13,11,0,12,7,-26,10,-12,32,-40,-15,1]),(13808,![4,-1,2,0,-3,-2,0,4,-2,-3,-2,3,-3]),(1125,![7,11,-2,0,6,11,-5,-7,-33,8,-25,40,35]),(492,![9,-9,19,0,-22,4,11,1,22,2,-40,-23,24]),(35,![40,-38,8,0,12,-14,-22,17,-26,-23,-2,-11,-2])]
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
theorem conclusion : AffineWireTree.Solves t1766 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1766

namespace W113Vega13.C08.N1768
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1768.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,87593,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x19892,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013002]⟩,⟨2,49298,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,8428,0x112010000111,[.raw 2 0x35f7fd5 10 0x131012f012e06013302]⟩,⟨2,67880,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,538,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x27f92,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,22221,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1330130012f06012e02]⟩,⟨2,59084,0x110210000111,[.raw 2 0x35f7fd5 12 0x131012f012e022408013302]⟩,⟨2,42210,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020133012f012e06]⟩,⟨2,36796,0x1000120111100,[.raw 2 0x1fdf55f 27 0x143805370f2e0f2d012b4624021f101802110210060e3c17013102]⟩,⟨2,60570,0x1101001210001,[.raw 2 0x177ddfd 10 0x136020c020b06012702]⟩,⟨2,58213,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020136020c020b06]⟩,⟨2,0x1b43a,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,18720,0x1010010200110,[.raw 2 0x1df7fd7 23 0x1370203a92c0b2b062a3c1f0a1c0a1a32163c1203c211]⟩,⟨2,75285,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,33166,0x1001010111200,[.raw 2 0x1f7757f 10 0x138012f012e06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1768.length) := [(74,0,0),(4975,0,1),(3652,0,2),(3582,0,3),(1585,0,4),(4009,0,5),(2966,0,6),(2320,0,7),(3416,0,8),(3877,0,9),(4359,0,10),(3936,0,11),(3423,0,12),(628,1,1),(3254,1,2),(2924,1,3),(3042,1,4),(2079,1,5),(3301,1,6),(4250,1,7),(3559,1,8),(2785,1,9),(1969,1,10),(2094,1,11),(2007,1,12),(0x6a2ff,1,16),(3512,1,40),(0x1bd648,1,47),(0x27307,1,55),(1801,2,2),(3018,2,3),(3343,2,4),(2511,2,5),(2048,2,6),(3740,2,7),(3440,2,8),(2935,2,9),(3087,2,10),(1790,2,11),(1775,2,12),(933,3,3),(2865,3,4),(2971,3,5),(2882,3,6),(3678,3,7),(2340,3,8),(2833,3,9),(3029,3,10),(3178,3,11),(0x2b7741,3,12),(0xc989e,3,15),(0x19a4a,3,18),(13162,3,38),(20220,3,40),(93430,3,43),(0x99682,3,45),(0x2c4fe,3,46),(0x37dedd,3,51),(0x21e932,3,55),(544,4,4),(3640,4,5),(3967,4,6),(3633,4,7),(3135,4,8),(3618,4,9),(3226,4,10),(3939,4,11),(3482,4,12),(1444,5,5),(3469,5,6),(2901,5,7),(2543,5,8),(2832,5,9),(2290,5,10),(3067,5,11),(3876,5,12),(1735,6,6),(1612,6,7),(2270,6,8),(2701,6,9),(3073,6,10),(4266,6,11),(4253,6,12),(1536,7,7),(3510,7,8),(3453,7,9),(3765,7,10),(1298,7,11),(2143,7,12),(1530,8,8),(2571,8,9),(3602,8,10),(2924,8,11),(1737,8,12),(1549,9,9),(2529,9,10),(2115,9,11),(3380,9,12),(1295,10,10),(2481,10,11),(1882,10,12),(2548,11,11),(3959,11,12),(19303,11,43),(2662,12,12),(0x195aa,12,43),(0x10a180,12,54),(15801,16,43),(17334,16,54),(24823,16,55),(21865,18,43),(0x43766,18,46),(81195,18,54),(0x1f27d,20,36),(0x416be,20,55),(0x2248c,24,36),(13080,24,43),(0x81e8b,24,45),(0x52a9f,24,54),(33364,24,55),(0x11d1b9,29,36),(9374,29,46),(0x39291,29,48),(70413,29,52),(0x5904b,29,54),(0x26a85,29,55),(0x89b4e,29,56),(0x26c2e,34,46),(0x184e46,34,56),(0x9837e,36,36),(27513,36,38),(50915,36,43),(0x2090d3,36,45),(0x3826f5,36,46),(0xbca87,36,47),(0x5a515,36,51),(0x3adae,36,55),(13266,38,52),(4360,40,54),(1108,43,43),(3963,43,44),(0x1ba8f,43,49),(21758,43,52),(0x654a0,45,47),(0x88ba1,46,46),(0xcb6cc,46,47),(0x5aea5,46,50),(0x11f95a,46,51),(0x3bcbe,46,52),(0x5de2f,47,56),(0xc5988,49,49),(0xaa0f3,51,51),(0x1c171,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(226,![24,-34,-40,-6,14,13,21,27,2,-8,-39,-7,-5]),(1210,![1,-5,-4,40,23,-6,2,-27,24,-2,-6,-10,6]),(97,![14,-8,-6,0,-8,11,9,-34,-19,-3,-6,40,39]),(67514,![2,-4,1,0,-2,-1,3,1,1,1,-3,0,-1]),(216,![20,-40,10,-3,-25,-5,26,11,13,13,-29,0,-12]),(1761,![4,6,7,4,-3,-15,4,-22,29,-25,17,39,-40]),(22693,![0,0,0,0,1,0,2,-2,-2,0,-2,4,4]),(19890,![1,-3,-3,0,-2,2,4,0,4,-1,-2,-2,0]),(1532,![12,-14,0,-6,-7,10,26,-27,-6,23,-40,20,30]),(773,![4,16,34,-1,-13,-15,-32,28,15,9,9,-39,-40]),(16,![40,-34,-5,-3,6,-19,7,25,-2,-15,-18,-9,4])]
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
theorem conclusion : AffineWireTree.Solves t1768 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1768

namespace W113Vega13.C08.N1769
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1769
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1769.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,61332,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0x3326e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,81488,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x4ac40,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013102]⟩,⟨2,11483,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,19557,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013002]⟩,⟨2,6164,0x110210000111,[.raw 2 0x35f7fd5 21 0x283828311430012b2824021b10180a104111013302]⟩,⟨2,15118,0x112010000111,[.raw 2 0x35f7fd5 10 0x131012f012e06013302]⟩,⟨2,74035,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020136020c020b06]⟩,⟨2,18861,0x1001011210001,[.raw 2 0x1f75dfd 19 0x193419331931012b0126190b0138012d012c06]⟩,⟨2,27587,0x1101001210001,[.raw 2 0x177ddfd 10 0x136020c020b06012702]⟩,⟨2,69830,0x110110201110,[.raw 2 0x35d7f57 30 0x7d317d2e052b361e021d021c021b041a32143610020f0289170136020c04]⟩,⟨2,63872,0x121101010001,[.raw 2 0x375ddfd 15 0x193819331931012b0126190b012d02]⟩,⟨2,34914,0x121101011001,[.raw 2 0x375dd7d 17 0x193819331931012b01263203190d013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1769.length) := [(13615,0,0),(26622,0,1),(26745,0,2),(26896,0,3),(27368,0,4),(26797,0,5),(26819,0,6),(26757,0,7),(26865,0,8),(26857,0,9),(26766,0,10),(26886,0,11),(26865,0,12),(13686,1,1),(27427,1,2),(26976,1,3),(26670,1,4),(26673,1,5),(26631,1,6),(26859,1,7),(26985,1,8),(27705,1,9),(26634,1,10),(26770,1,11),(27117,1,12),(26580,1,38),(10103,1,40),(0x1af33,1,51),(13688,2,2),(26881,2,3),(26759,2,4),(26586,2,5),(26598,2,6),(26830,2,7),(26967,2,8),(27723,2,9),(26613,2,10),(26787,2,11),(27066,2,12),(13420,3,3),(26875,3,4),(26872,3,5),(26905,3,6),(26919,3,7),(26910,3,8),(26955,3,9),(26904,3,10),(26903,3,11),(26890,3,12),(0x192305,3,15),(0x6da6f,3,19),(0xad6e9,3,36),(0x1b803,3,43),(0x2e312,3,47),(0x5768f,3,50),(0x570056,3,51),(0x2011c,3,55),(13726,4,4),(26739,4,5),(26731,4,6),(26781,4,7),(26827,4,8),(26859,4,9),(26714,4,10),(26828,4,11),(26855,4,12),(13603,5,5),(27220,5,6),(27020,5,7),(26905,5,8),(26345,5,9),(27219,5,10),(27025,5,11),(26792,5,12),(13618,6,6),(27030,6,7),(26868,6,8),(26258,6,9),(27225,6,10),(27055,6,11),(26780,6,12),(0x2ea839,6,56),(13472,7,7),(26954,7,8),(26768,7,9),(27005,7,10),(26979,7,11),(26902,7,12),(13427,8,8),(26899,8,9),(26911,8,10),(26863,8,11),(26946,8,12),(0x2f8f9b,8,45),(13991,9,9),(26419,9,10),(26661,9,11),(27132,9,12),(13588,10,10),(27012,10,11),(26849,10,12),(13457,11,11),(26851,11,12),(13467,12,12),(30203,12,43),(0xbda1d,12,54),(11643,13,36),(0x1b3bc,13,45),(0x2ba71,13,54),(31685,16,43),(0x3a136,16,45),(0x55a14,16,55),(4972,20,43),(50352,24,39),(15501,24,43),(0x38c5c,24,45),(0x32743,24,54),(0x59c21,24,56),(0x3bb8c,25,54),(25374,26,45),(84967,26,55),(187,27,45),(42953,29,29),(0x17e874,29,36),(0x2e35a,29,44),(97954,29,45),(0x9ecc1,29,49),(0x2011e,29,51),(36084,30,55),(86028,31,34),(0xb260d,31,45),(0x63c2a,31,46),(96064,31,56),(0x30121,32,46),(49666,32,56),(0x225a5,33,45),(0x19d98,33,46),(54535,33,56),(57791,36,38),(17097,36,40),(77226,36,43),(0x1b0afe,36,46),(0x15dce4,36,47),(0xfdfc4,36,51),(0xdfc95,36,54),(82116,39,49),(0x78dbd,39,55),(311,40,43),(13778,40,54),(6404,41,45),(2754,43,43),(0x21ff5,43,49),(20861,43,51),(4316,43,52),(0x2b180,46,46),(0x1d0b50,46,51),(0x906a3,46,54),(0x34dad,46,55),(0x26b631,46,56),(0xef8ee,49,49),(0x102679,49,55),(0xb514b,51,51),(0xe6c36,51,54),(0x73632,51,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1e718,![1,1,0,0,0,1,0,-3,-3,-1,-1,4,4]),(62774,![2,-3,3,0,-4,0,2,0,0,0,-2,-2,0]),(657,![2,25,26,0,4,-21,-23,-6,0,40,-19,-9,8]),(77743,![0,0,1,0,1,-1,-1,-3,4,-3,0,-1,2])]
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
theorem conclusion : AffineWireTree.Solves t1769 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1769

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve1769 : AffineWireTree.Solves t1769 goal := N1769.conclusion
theorem solve1768 : AffineWireTree.Solves t1768 goal := N1768.conclusion
theorem solve1767 : AffineWireTree.Solves t1767 goal := AffineWireTree.combine t1767 l1767 goal solve1768 solve1769
theorem solve1766 : AffineWireTree.Solves t1766 goal := N1766.conclusion
theorem solve1765 : AffineWireTree.Solves t1765 goal := N1765.conclusion
theorem solve1764 : AffineWireTree.Solves t1764 goal := AffineWireTree.combine t1764 l1764 goal solve1765 solve1766
theorem solve1763 : AffineWireTree.Solves t1763 goal := N1763.conclusion
theorem solve1762 : AffineWireTree.Solves t1762 goal := AffineWireTree.combine t1762 l1762 goal solve1763 solve1764
theorem solve1761 : AffineWireTree.Solves t1761 goal := AffineWireTree.combine t1761 l1761 goal solve1762 solve1767
theorem solve1760 : AffineWireTree.Solves t1760 goal := N1760.conclusion
theorem solve1759 : AffineWireTree.Solves t1759 goal := N1759.conclusion
theorem solve1758 : AffineWireTree.Solves t1758 goal := AffineWireTree.combine t1758 l1758 goal solve1759 solve1760
theorem solve1757 : AffineWireTree.Solves t1757 goal := N1757.conclusion
theorem solve1756 : AffineWireTree.Solves t1756 goal := N1756.conclusion
theorem solve1755 : AffineWireTree.Solves t1755 goal := N1755.conclusion
theorem solve1754 : AffineWireTree.Solves t1754 goal := AffineWireTree.combine t1754 l1754 goal solve1755 solve1756
theorem solve1753 : AffineWireTree.Solves t1753 goal := N1753.conclusion
theorem solve1752 : AffineWireTree.Solves t1752 goal := N1752.conclusion
theorem solve1751 : AffineWireTree.Solves t1751 goal := N1751.conclusion
theorem solve1750 : AffineWireTree.Solves t1750 goal := AffineWireTree.combine t1750 l1750 goal solve1751 solve1752
theorem solve1749 : AffineWireTree.Solves t1749 goal := AffineWireTree.combine t1749 l1749 goal solve1750 solve1753
theorem solve1748 : AffineWireTree.Solves t1748 goal := AffineWireTree.combine t1748 l1748 goal solve1749 solve1754
theorem solve1747 : AffineWireTree.Solves t1747 goal := AffineWireTree.combine t1747 l1747 goal solve1748 solve1757
theorem solve1746 : AffineWireTree.Solves t1746 goal := N1746.conclusion
theorem solve1745 : AffineWireTree.Solves t1745 goal := N1745.conclusion
theorem solve1744 : AffineWireTree.Solves t1744 goal := N1744.conclusion
theorem solve1743 : AffineWireTree.Solves t1743 goal := AffineWireTree.combine t1743 l1743 goal solve1744 solve1745
theorem solve1742 : AffineWireTree.Solves t1742 goal := AffineWireTree.combine t1742 l1742 goal solve1743 solve1746
theorem solve1741 : AffineWireTree.Solves t1741 goal := AffineWireTree.combine t1741 l1741 goal solve1742 solve1747
theorem solve1740 : AffineWireTree.Solves t1740 goal := N1740.conclusion
theorem solve1739 : AffineWireTree.Solves t1739 goal := N1739.conclusion
theorem solve1738 : AffineWireTree.Solves t1738 goal := AffineWireTree.combine t1738 l1738 goal solve1739 solve1740
theorem solve1737 : AffineWireTree.Solves t1737 goal := N1737.conclusion
theorem solve1736 : AffineWireTree.Solves t1736 goal := AffineWireTree.combine t1736 l1736 goal solve1737 solve1738
theorem solve1735 : AffineWireTree.Solves t1735 goal := AffineWireTree.combine t1735 l1735 goal solve1736 solve1741
theorem solve1734 : AffineWireTree.Solves t1734 goal := AffineWireTree.combine t1734 l1734 goal solve1735 solve1758
theorem solve1733 : AffineWireTree.Solves t1733 goal := AffineWireTree.combine t1733 l1733 goal solve1734 solve1761
theorem solve1732 : AffineWireTree.Solves t1732 goal := N1732.conclusion
theorem solve1731 : AffineWireTree.Solves t1731 goal := N1731.conclusion
theorem solve1730 : AffineWireTree.Solves t1730 goal := N1730.conclusion
theorem solve1729 : AffineWireTree.Solves t1729 goal := N1729.conclusion
theorem solve1728 : AffineWireTree.Solves t1728 goal := AffineWireTree.combine t1728 l1728 goal solve1729 solve1730
theorem solve1727 : AffineWireTree.Solves t1727 goal := AffineWireTree.combine t1727 l1727 goal solve1728 solve1731
theorem solve1726 : AffineWireTree.Solves t1726 goal := N1726.conclusion
theorem solve1725 : AffineWireTree.Solves t1725 goal := N1725.conclusion
theorem solve1724 : AffineWireTree.Solves t1724 goal := AffineWireTree.combine t1724 l1724 goal solve1725 solve1726
theorem solve1723 : AffineWireTree.Solves t1723 goal := AffineWireTree.combine t1723 l1723 goal solve1724 solve1727
theorem solve1722 : AffineWireTree.Solves t1722 goal := N1722.conclusion
theorem solve1721 : AffineWireTree.Solves t1721 goal := N1721.conclusion
theorem solve1720 : AffineWireTree.Solves t1720 goal := N1720.conclusion
theorem solve1719 : AffineWireTree.Solves t1719 goal := AffineWireTree.combine t1719 l1719 goal solve1720 solve1721
theorem solve1718 : AffineWireTree.Solves t1718 goal := AffineWireTree.combine t1718 l1718 goal solve1719 solve1722
theorem solve1717 : AffineWireTree.Solves t1717 goal := N1717.conclusion
theorem solve1716 : AffineWireTree.Solves t1716 goal := N1716.conclusion
theorem solve1715 : AffineWireTree.Solves t1715 goal := AffineWireTree.combine t1715 l1715 goal solve1716 solve1717
theorem solve1714 : AffineWireTree.Solves t1714 goal := AffineWireTree.combine t1714 l1714 goal solve1715 solve1718
theorem solve1713 : AffineWireTree.Solves t1713 goal := N1713.conclusion
theorem solve1712 : AffineWireTree.Solves t1712 goal := N1712.conclusion
theorem solve1711 : AffineWireTree.Solves t1711 goal := AffineWireTree.combine t1711 l1711 goal solve1712 solve1713
theorem solve1710 : AffineWireTree.Solves t1710 goal := AffineWireTree.combine t1710 l1710 goal solve1711 solve1714
theorem solve1709 : AffineWireTree.Solves t1709 goal := N1709.conclusion
theorem solve1708 : AffineWireTree.Solves t1708 goal := AffineWireTree.combine t1708 l1708 goal solve1709 solve1710
theorem solve1707 : AffineWireTree.Solves t1707 goal := N1707.conclusion
theorem solve1706 : AffineWireTree.Solves t1706 goal := AffineWireTree.combine t1706 l1706 goal solve1707 solve1708
theorem solve1705 : AffineWireTree.Solves t1705 goal := AffineWireTree.combine t1705 l1705 goal solve1706 solve1723
theorem solve1704 : AffineWireTree.Solves t1704 goal := AffineWireTree.combine t1704 l1704 goal solve1705 solve1732
theorem solve1703 : AffineWireTree.Solves t1703 goal := AffineWireTree.combine t1703 l1703 goal solve1704 solve1733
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
    have v1703 : Valid t1703 x := by
      refine push_valid 38 t1635 ⟨negLinear l1635, true⟩ x v1635 ?_
      change 0 < evalLinear (negLinear l1635) x
      rw [evalLinear_neg, e1635]
      exact neg_pos.mpr (hneg 3928 (by decide))
    exact solve1703 x (fun j => hw.nonneg _) (weights_mass w hw) v1703
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
