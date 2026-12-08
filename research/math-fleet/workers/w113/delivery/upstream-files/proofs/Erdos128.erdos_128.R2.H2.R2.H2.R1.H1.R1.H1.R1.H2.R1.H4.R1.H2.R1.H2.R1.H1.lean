import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1039 := AffineClosure.negative t1 l1
def l1039 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t1040 := AffineClosure.positive t1039 l1039
def l1040 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1212 := AffineClosure.negative t1040 l1040
def l1212 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1213 := AffineClosure.positive t1212 l1212
def l1213 : Linear 13 := ![1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1214 := AffineClosure.positive t1213 l1213
def l1214 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t1215 := AffineClosure.positive t1214 l1214
def l1215 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t1216 := AffineClosure.positive t1215 l1215
def l1216 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1217 := AffineClosure.positive t1216 l1216
def l1217 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t1218 := AffineClosure.positive t1217 l1217
def t1219 := AffineClosure.negative t1217 l1217
def l1219 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1220 := AffineClosure.positive t1219 l1219
def l1220 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,-1]
def t1221 := AffineClosure.positive t1220 l1220
def l1221 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t1222 := AffineClosure.positive t1221 l1221
def t1223 := AffineClosure.negative t1221 l1221
def t1224 := AffineClosure.negative t1220 l1220
def t1225 := AffineClosure.negative t1219 l1219
def t1226 := AffineClosure.negative t1216 l1216
def l1226 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t1227 := AffineClosure.positive t1226 l1226
def l1227 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t1228 := AffineClosure.positive t1227 l1227
def t1229 := AffineClosure.negative t1227 l1227
def l1229 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t1230 := AffineClosure.positive t1229 l1229
def l1230 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t1231 := AffineClosure.positive t1230 l1230
def t1232 := AffineClosure.negative t1230 l1230
def t1233 := AffineClosure.negative t1229 l1229
def l1233 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1234 := AffineClosure.positive t1233 l1233
def t1235 := AffineClosure.negative t1233 l1233
def t1236 := AffineClosure.negative t1226 l1226
def l1236 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t1237 := AffineClosure.positive t1236 l1236
def t1238 := AffineClosure.negative t1236 l1236
def l1238 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t1239 := AffineClosure.positive t1238 l1238
def l1239 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t1240 := AffineClosure.positive t1239 l1239
def t1241 := AffineClosure.negative t1239 l1239
def t1242 := AffineClosure.negative t1238 l1238
def l1242 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1243 := AffineClosure.positive t1242 l1242
def l1243 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t1244 := AffineClosure.positive t1243 l1243
def t1245 := AffineClosure.negative t1243 l1243
def t1246 := AffineClosure.negative t1242 l1242
def t1247 := AffineClosure.negative t1215 l1215
def l1247 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1248 := AffineClosure.positive t1247 l1247
def l1248 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1249 := AffineClosure.positive t1248 l1248
def t1250 := AffineClosure.negative t1248 l1248
def l1250 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t1251 := AffineClosure.positive t1250 l1250
def t1252 := AffineClosure.negative t1250 l1250
def l1252 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t1253 := AffineClosure.positive t1252 l1252
def t1254 := AffineClosure.negative t1252 l1252
def l1254 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,-1]
def t1255 := AffineClosure.positive t1254 l1254
def t1256 := AffineClosure.negative t1254 l1254
def t1257 := AffineClosure.negative t1247 l1247
def t1258 := AffineClosure.negative t1214 l1214
def l1258 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t1259 := AffineClosure.positive t1258 l1258
def l1259 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1260 := AffineClosure.positive t1259 l1259
def l1260 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1261 := AffineClosure.positive t1260 l1260
def t1262 := AffineClosure.negative t1260 l1260
def t1263 := AffineClosure.negative t1259 l1259
def t1264 := AffineClosure.negative t1258 l1258
def l1264 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1265 := AffineClosure.positive t1264 l1264
def l1265 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1266 := AffineClosure.positive t1265 l1265
def l1266 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1267 := AffineClosure.positive t1266 l1266
def t1268 := AffineClosure.negative t1266 l1266
def t1269 := AffineClosure.negative t1265 l1265
def l1269 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1270 := AffineClosure.positive t1269 l1269
def t1271 := AffineClosure.negative t1269 l1269
def t1272 := AffineClosure.negative t1264 l1264
def l1272 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1273 := AffineClosure.positive t1272 l1272
def l1273 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t1274 := AffineClosure.positive t1273 l1273
def l1274 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1275 := AffineClosure.positive t1274 l1274
def t1276 := AffineClosure.negative t1274 l1274
def t1277 := AffineClosure.negative t1273 l1273
def l1277 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1278 := AffineClosure.positive t1277 l1277
def t1279 := AffineClosure.negative t1277 l1277
def t1280 := AffineClosure.negative t1272 l1272
def t1281 := AffineClosure.negative t1213 l1213
def l1281 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t1282 := AffineClosure.positive t1281 l1281
def l1282 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1283 := AffineClosure.positive t1282 l1282
def l1283 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t1284 := AffineClosure.positive t1283 l1283
def l1284 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1285 := AffineClosure.positive t1284 l1284
def l1285 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t1286 := AffineClosure.positive t1285 l1285
def t1287 := AffineClosure.negative t1285 l1285
def t1288 := AffineClosure.negative t1284 l1284
def t1289 := AffineClosure.negative t1283 l1283
def l1289 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1290 := AffineClosure.positive t1289 l1289
def t1291 := AffineClosure.negative t1289 l1289
def t1292 := AffineClosure.negative t1282 l1282
def l1292 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t1293 := AffineClosure.positive t1292 l1292
def l1293 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1294 := AffineClosure.positive t1293 l1293
def l1294 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t1295 := AffineClosure.positive t1294 l1294
def l1295 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t1296 := AffineClosure.positive t1295 l1295
def t1297 := AffineClosure.negative t1295 l1295
def t1298 := AffineClosure.negative t1294 l1294
def t1299 := AffineClosure.negative t1293 l1293
def t1300 := AffineClosure.negative t1292 l1292
def t1301 := AffineClosure.negative t1281 l1281
def l1301 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1302 := AffineClosure.positive t1301 l1301
def l1302 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1303 := AffineClosure.positive t1302 l1302
def l1303 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t1304 := AffineClosure.positive t1303 l1303
def t1305 := AffineClosure.negative t1303 l1303
def t1306 := AffineClosure.negative t1302 l1302
def l1306 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,-1,1,1]
def t1307 := AffineClosure.positive t1306 l1306
def l1307 : Linear 13 := ![1,-1,1,1,1,-1,-1,1,1,-1,1,1,-1]
def t1308 := AffineClosure.positive t1307 l1307
def t1309 := AffineClosure.negative t1307 l1307
def t1310 := AffineClosure.negative t1306 l1306
def t1311 := AffineClosure.negative t1301 l1301
def l1311 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t1312 := AffineClosure.positive t1311 l1311
def l1312 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t1313 := AffineClosure.positive t1312 l1312
def t1314 := AffineClosure.negative t1312 l1312
def l1314 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t1315 := AffineClosure.positive t1314 l1314
def t1316 := AffineClosure.negative t1314 l1314
def l1316 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1317 := AffineClosure.positive t1316 l1316
def t1318 := AffineClosure.negative t1316 l1316
def l1318 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t1319 := AffineClosure.positive t1318 l1318
def l1319 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t1320 := AffineClosure.positive t1319 l1319
def t1321 := AffineClosure.negative t1319 l1319
def l1321 : Linear 13 := ![1,-1,1,-1,-1,1,-1,1,1,1,-1,-1,1]
def t1322 := AffineClosure.positive t1321 l1321
def t1323 := AffineClosure.negative t1321 l1321
def t1324 := AffineClosure.negative t1318 l1318
def l1324 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t1325 := AffineClosure.positive t1324 l1324
def l1325 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1326 := AffineClosure.positive t1325 l1325
def t1327 := AffineClosure.negative t1325 l1325
def t1328 := AffineClosure.negative t1324 l1324
def t1329 := AffineClosure.negative t1311 l1311
def l1329 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t1330 := AffineClosure.positive t1329 l1329
def t1331 := AffineClosure.negative t1329 l1329
def l1331 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t1332 := AffineClosure.positive t1331 l1331
def t1333 := AffineClosure.negative t1331 l1331
end W113Vega13.C04

namespace W113Vega13.C04.N1218
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1218
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1218.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x9c15b79dea672acd4d484b0,0x1002100111000,[.raw 2 0x1fdf57f 17 0x134020a35052d0a23041b040e020d0f0d]⟩,⟨2,0x1b85e6c0b3be5617726569a,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13402053514240a23021f041b020e020d0f0f]⟩,⟨2,0x205fad3464ea36787ce36a8,0x100111200,[.raw 2 0x3fdf57f 27 0x13502012a0329012703261e210a1f1e1a0a160a1201880e02d415]⟩,⟨2,0xc00014ad9940808549fd4e8,0x100121100,[.raw 2 0x3fdf75f 26 0x135020429012703261e210a1f1e1a0a160a120a0e7e0d02d415]⟩,⟨2,0x110b2993449820895eb9cb94,0x1020110101100,[.raw 2 0x1fd775f 6 0x13202013302]⟩,⟨2,0x4643324c60b8d547b07a5aa,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013302]⟩,⟨2,0x13b8f5b59699b4db1149e1a4,0x200111100,[.raw 2 0x3fff55f 27 0x135027d341930322d012a0429019624141f0a1d0a17460e01af15]⟩,⟨2,0x11bb8478f2c331a2983b49c,0x110121100,[.raw 2 0x3fd775f 10 0x1350207040133020c04]⟩,⟨2,0xce9831089dda59308ec9762,0x100101211000,[.raw 2 0x37ddd7f 19 0x12f02053505320a22021d02190216040e0a0f]⟩,⟨2,0x62516241cbaead59b748e96,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x13402053514242823021f041b020e020d0f0f]⟩,⟨2,0xe3bf70651bda3133da2220,0x1111001020011,[.raw 2 0x157dff5 10 0x133020c040135020704]⟩,⟨2,0x55ee0a862cb1c794c18f978,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013202]⟩,⟨2,0xd4f549b3531050caab1e2c,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53505320a22021d02190216040e0a0f012f02]⟩,⟨2,0x298a2e6cd52fab9cb50228c,0x110011020111,[.raw 2 0x35f5fd5 19 0x19350a241423041f021b040e0a0d0f0f013402]⟩,⟨2,0x368b05bdb4beda956c941fe,0x110211000111,[.raw 2 0x35f5fd5 19 0x53514240a23021f041b020e020d0f0f013402]⟩,⟨2,0x1cf4a40d0b5832cd86f114c,0x112011000111,[.raw 2 0x35f5fd5 17 0xa35052d0a23041b040e020d0f0d013402]⟩,⟨2,0x328a7e74dee2b68746b03ec,0x110110001120,[.raw 2 0x35d7f5f 31 0x1300219343231192f642e022b012a01291925019623141d14190a1501af19]⟩,⟨2,0xa58be9f0f3ee7bda9fa601a,0x1001001110021,[.raw 2 0x1f7d5fd 31 0x19343231192f642e022b012a01291925019623141d14190a1501af19013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1218.length) := [(0x466b539c5ae0abb7120a4c2,0,41),(0x348a569856038c86ab003dc,13,13),(0xf945a37e5b1ed4d8833078,13,18),(0x530fbf9f20a32ad1b832ad4,13,25),(0x2203796a1463298cfbbe17c,13,35),(0x17a0053a18e080dc43a784d4,13,45),(0xe4b0378f99ae95145b431d0,14,35),(0x1908e4fbe04b14235bcd954,14,42),(0xae7943b0ba61d023b354bc,15,16),(0x198fe4f77843b82f1c88adc,15,18),(0x7c20ed9682f546a1c847348,15,22),(0x14b6c8fd5b29579aad752168,15,36),(0x11f92fb830df1c9f9aa25e00,15,46),(0x1433f04213ca5a01052a3380,15,47),(0x83a258b1e7e6be6a005bc02,15,49),(0x3e8a7c29947f2ad895bb42,15,50),(0x4be3f61393382e0f3d5ab0c,16,16),(0xba08fac71baa90770fde960,16,18),(0x9c37cb7e36a715e94f7f590,16,22),(0x1a06df96939361e7ecf8540,16,31),(0xa036c186d0df7eb6682f018,16,49),(0x1f69603dac6bce9994b669a4,17,47),(0x3743b3b4287cf902d16ecbc,18,18),(0xbd8eb457d891df0a1fd426c,18,46),(0xcae89ad7973a09ed22e836c,20,53),(0x20bf6194c8ee3b9751699cc,21,27),(0xb782893bfae7cc6d835edb8,22,22),(0x10d662ed07c2f48e4131248,22,23),(0x6053d54b45b5288643fbf38,22,24),(0x67fd2caf7e2a1c9c205b44c,22,31),(0xe55530fb3b7e10a0c861536,22,49),(0x401c3b18346cfb87f58f948,23,25),(0x6a7f302b9ba3191b5a1d73c,23,28),(0x193e56fc366b09d68ac85030,23,34),(0x25ade49120b841eef5badee6,23,53),(0x6b5efb0eb28f5d60baeeaf0,24,28),(0x4128e3c5c24364277d5e190c,24,35),(0x2ce74f27e06bf678f870960,25,25),(0xc3b266c605852f2d793102,25,41),(0xd8081b470adbd787dc8854e,26,46),(0x406644ff1b0e9d442df7580,26,49),(0x4227ceb92c89f4826803df4,26,50),(0x1f2c13983bad476e899a1fe,28,49),(0x1354ffc9183ccd87633bb850,29,29),(0x174926b2608ab92cd5f2b6ee,29,40),(0x25fa7120712875c3bb3cce,29,42),(0xfc5e6e359526225bed07adc,29,53),(0x9796dc8aae8f3004ad771cc,31,31),(0x27fe88d92f314b1dfe856c4,31,32),(0x646748ddaf7eb1a68c13b0,31,33),(0x143d0de024be02fe42ac11f0,32,36),(0x122ffa827f7871edca42c80,32,49),(0x298bb8a6b50e13ebbeb3f444,33,34),(0x1f56a77565405f2546a5a84,33,36),(0x1aab7c8b5c7161f8855d1c6a,33,45),(0x1871bdbf0b3efa7cd6d7d59a,33,47),(0x29e105439882655bff1d3ec,34,38),(0x2f53347c286e7319908e8a,35,38),(0x8ab565c8c4c84530fe99154,35,41),(0x12ae3e264795bcd4d7507a1,37,42),(0x1133022c8ed9290e8cd3065,38,45),(0x7337ccfa744d155fc4e886,38,47),(0x91e22ee03d3eef1b207a79,38,50),(0x491488186cac8241741b8,39,42),(0x3347a7cfd26308fb58c476e,41,45),(0x304b69f6341157cce08343e,41,50),(0x360393d5dcad7677920c4a,42,43),(0x136a83e6fc985dd732e5eea,42,45),(0x7ce0240f5f2c6ad1ca0271,42,52),(0x95842ca55a16a7e57d57483,42,53),(0x2d746c0bf1d30891e14d03a,43,45),(0x6f6f5ffb9b2edbc121cd47,43,50),(0x197bd73df5dc45f165bac2f,43,52),(0x3dc8805cdf3c7f9de92b3cb,43,53)]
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
theorem conclusion : AffineWireTree.Solves t1218 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1218

namespace W113Vega13.C04.N1222
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1222
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1222.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x282f32502100b6efa5dd08,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020a380533052d0a23021d021b060d140f]⟩,⟨2,0xa13a77e3a9ba3f0c3969d0,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013502]⟩,⟨2,0x8b2400548b7237becbfcf8,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13402053805331e240a23021f041b040e140f]⟩,⟨2,0x4a48711679af566a2fb850,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x13402053805331e243223021f041b040e140f]⟩,⟨2,0x15dc10ce88dae598d29300,0x110211000111,[.raw 2 0x35f5fd5 19 0x53805331e240a23021f041b040e140f013402]⟩,⟨2,0x3aec08f1dc71eacced130,0x1001001110021,[.raw 2 0x1f7d5fd 32 0x1935323419333231322f4b2e022b012a012964230a1d1419141501af1b013002]⟩,⟨2,0x39462b2e2244f3a0d2a478,0x1020110101100,[.raw 2 0x1fd775f 6 0x13202013302]⟩,⟨2,0x1e1968f71dddeb34982f08,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1222.length) := [(0x248b3f6dd7d1ddb9f24de0,13,13),(0x2f2d3b2a852812f896647c4,13,35),(0x102cc1970446e00fdf60450,13,45),(0x34baa34586bd99d7799090,14,14),(0x13e4448d1bdd4e16eaf32ac,14,35),(0x2dd60b06262b1a45664700,14,47),(0xcee195a8faeb71b4ba41ee,15,35),(0x318a5fce7246bec1a1b8a0,15,36),(0x5bba26c28759f719981ca0,15,45),(0xf3983cb00fe4a4a8220460,15,46),(0x1f5e2741da28cbfb1af3a0,15,47),(0x254b6ccfe7bdc0b92e2ad0,15,50),(0x288a8692f11d6e485dfcf0,15,53),(0x10c9de5458ef93cd84cb562,16,35),(0xda55edb3896c3762542318,16,44),(0xa1e249b06d65e8daa66c0,16,46),(0x2c02ae3955b45e9879e728,16,49),(0x1c1517523c14aa97d9f46da,18,35),(0x6e985dce2e94e93732c78,18,49),(0x14f082db05998d7e647905a,20,35),(0x7e95bfab7e0102a0077c8,21,45),(0x1fa2fbf6fddfc4a1375480,23,34),(0x19015100cdf808952b92360,23,35),(0x69ed859d9ba4e0657a6c86,24,35),(0x61c7387576d7eb9de494c8,24,47),(0x1a29f2eacb9818f464d7e0,25,34),(0x1ea1813aaafc9a575db7a8,25,52),(0x59fcee90e2b5716596150,25,55),(0x9ce9946885ad03cb897e90,26,34),(0x165f53183f970b788308de,26,35),(0x31f336564b3a1d0b544db8,26,47),(0x804d4de3a176f0201fdf88,26,49),(0x3a8be9598433f2dac6f7a8,26,50),(0x3fdba18e019c3443047d0,27,43),(0x93312ee8c9e07a71a42f0,27,47),(0x5dfbd92a83732d611bc5c8,28,49),(0x52dc8431b4816f22132de0,29,29),(0xdac13a61abea0faa8e51d8,29,56),(0x7f96ed2ab7148aa1064160,31,31),(0x29ac6e1f9bf1571a7ac6a7a,31,35),(0x8718351a6ec55454dc908,31,45),(0x8a2eb082c8689dff943148,31,47),(0xc521fe8d624bb302a18868,31,50),(0x2367422ccc04664029e5a8,31,55),(0xfc86d0aa6fb25a77b6b410,31,56),(0x1af2d265610873bff7d78,32,50),(0xe2910e666a4ecadd4c1950,33,34),(0x22081e8ae9a86d7f6aaa34,33,35),(0x180ef30b4fb30a76b1ada20,33,36),(0x9a43548b53ad191898c458,33,45),(0xe4a293a95de9b6a464def0,33,47),(0x61c468c54537050f277330,33,50),(0xc7091f22b87a124ddec20,34,38),(0x718ee8079990dbb476660,34,41),(0x3ade59184574070d0e6e8,34,43),(0x2f2017de6a24c665836b1b,35,39),(0x4fae6901aface6440032b,35,42),(0x194c614035fd07f5c5389d0,36,56),(0x26d1253e7c904ec4d23ec8,38,52),(0x97600cd798aeb2039120c,39,49),(0xe38873d194877ed5807f9c,40,40),(0x360a0eee24f4d0d191ae8,40,42),(0xd0c31689443cd9ee4a768,40,43),(0xc1a89c7e880a235096b0,40,55),(0x226b23528849a19fc46b64,41,45),(0xb3db10ed4fd36cd2362b4,41,47),(0x8bead44d07e248c7aea78,41,49),(0x68bf34a44b534b0ac3e5c,41,55),(0x1edcfc4c286423f6e3421c,41,56),(0xf1c245586237bdefd42c,42,43),(0xa43dcf57d0787a955d8c4,42,47),(0x11f1372001e0b5fc469508,42,55),(0x18df5c4063fca293e5878,42,56),(0x4f0a208ab15d15e296bc,43,43),(0x19c7cf3d941ea3911b3624,43,45),(0xa934b8c9f32b4ac5bbdc,43,47),(0xd3bbcb98b05068409a2fc,43,52),(0x366cc9b9ca903b5876d30,43,56),(0x1deffaa046021de2c01c3ac,46,46),(0x650c61072f9669f7dcdca4,46,53),(0x87e13bcdb2d880cd0c0f5c,50,54),(0x174ce4448c8128165ea244,55,56),(0x425d4148b58db263aa0370,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1222 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1222

namespace W113Vega13.C04.N1223
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1223.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 3 → CachedRows.Data := ![⟨2,0x40141,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020704]⟩,⟨2,0x8c171,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013502]⟩,⟨2,0x27f8e,0x110110001120,[.raw 2 0x35d7f5f 29 0x1300219380f3705340531052e012b0420021c16190216021306123c19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1223.length) := [(4761,0,0),(9223,0,1),(9110,0,2),(9456,0,3),(9567,0,4),(9494,0,5),(9487,0,6),(9508,0,7),(9478,0,8),(9427,0,9),(9538,0,10),(9453,0,11),(9501,0,12),(0x1e7d6,0,43),(4948,1,1),(11147,1,2),(9287,1,3),(8482,1,4),(9347,1,5),(9364,1,6),(9021,1,7),(9342,1,8),(9853,1,9),(8781,1,10),(9656,1,11),(9184,1,12),(4426,2,2),(8840,2,3),(10481,2,4),(8809,2,5),(8848,2,6),(9666,2,7),(8830,2,8),(7941,2,9),(10004,2,10),(8371,2,11),(9281,2,12),(4768,3,3),(9757,3,4),(9427,3,5),(9440,3,6),(9590,3,7),(9445,3,8),(9276,3,9),(9666,3,10),(9359,3,11),(9485,3,12),(0x18cc48,3,56),(4146,4,4),(9803,4,5),(9840,4,6),(9151,4,7),(9803,4,8),(10644,4,9),(8833,4,10),(10276,4,11),(9420,4,12),(4718,5,5),(9417,5,6),(9586,5,7),(9431,5,8),(9208,5,9),(9696,5,10),(9297,5,11),(9523,5,12),(4700,6,6),(9563,6,7),(9402,6,8),(9188,6,9),(9664,6,10),(9281,6,11),(9506,6,12),(4667,7,7),(9567,7,8),(9814,7,9),(9240,7,10),(9673,7,11),(9453,7,12),(0x3c1704,7,34),(0x89b72,7,52),(4733,8,8),(9186,8,9),(9685,8,10),(9296,8,11),(9534,8,12),(4204,9,9),(10151,9,10),(8764,9,11),(9543,9,12),(4518,10,10),(9911,10,11),(9453,10,12),(0x126ffd,10,45),(4495,11,11),(9526,11,12),(0x16a18a,11,35),(0x122148,11,36),(0x20cdc,11,43),(0x1dad02,11,50),(0x1bee10,11,56),(4738,12,12),(0xccb59,13,35),(42035,13,36),(53443,13,45),(0xd3bc2,14,35),(1337,14,43),(0x1cd40,14,50),(0xc44b4,15,45),(0x2c9ce,17,49),(0x13e64e,18,35),(0x35aaf,18,49),(54155,19,47),(0x4dd9d,20,45),(0x417db,22,45),(10081,24,43),(0xaf9fc,24,50),(7491,25,25),(0x253fb,25,34),(0xd7c49,25,35),(0x3cfc9,26,47),(38313,27,43),(0x12ef1f,27,45),(0x73948,27,47),(0x4b0b6,27,49),(0x9af83,27,52),(53623,27,55),(0x14a33d,28,36),(25366,28,49),(0x215e3,28,50),(0x4be8a,30,47),(13800,31,47),(0x80ac1,31,49),(0xe2542,31,50),(0x35cc2,31,52),(0x90029,32,50),(19794,32,52),(0xa2c79,33,45),(0x53a54,33,47),(0x26cbd,34,40),(33221,34,43),(0x35008,34,46),(0x21589,34,47),(0xaa3f1,34,49),(0x9440a,34,51),(0x2f6b80,34,55),(0x26981b,35,53),(0x1f26fa,35,54),(0x19562a,35,56),(0x276ff3,36,51),(0x4a8646,36,54),(0x3d1b4,40,40),(0x55b9d,40,47),(0x34113,40,55),(33073,42,49),(87398,42,55),(3768,43,43),(37989,43,47),(0x2e54a,43,50),(0xaab8a,44,49),(0x8a8a2,44,56),(0x11f69e,45,48),(0x226aa6,45,54),(0x1f5f33,47,48),(0x1a1a18,47,52),(0x8de78,47,55),(0x1cdb0b,48,49),(0x20c505,48,52),(0xa9814,48,56),(0xf39da,49,50),(0x1bf147,49,52),(0x80473,50,50),(0x11c680,50,54),(0x20e30f,51,52),(0x356540,52,54),(0x11a239,52,55),(0x143675,54,56),(0x64f9f,55,56),(0xc7355,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1932,![2,-20,40,7,-35,9,9,-11,9,33,-21,22,-2])]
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
theorem conclusion : AffineWireTree.Solves t1223 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1223

namespace W113Vega13.C04.N1224
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1224.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x9d5446feb944ea5b0,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013502]⟩,⟨2,0x4ea8fddb6a1136a88,0x1001010101120,[.raw 2 0x1f7775f 39 0x2c537643602933401e1323230642f01e12d182b042703c22314196e18501605ee1b0133022404]⟩,⟨2,0xec58bfe7170df9b8,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020133022404]⟩,⟨2,0x11b904ef68b7f2808,0x1000110121100,[.raw 2 0x1fd775f 8 0x136022404013302]⟩,⟨2,0x388c3308c144ee8,0x110101010021,[.raw 2 0x35dddfd 39 0x13302240402c537643602933401e1323230642f01e12d182b042703c22314196e18501605ee1b]⟩,⟨2,0x11dc4a291689221f0,0x2101001010011,[.raw 2 0x377ddf5 10 0x1370133012c06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1224.length) := [(0x2128670a1585117ec,0,43),(0x6f4bbe7494f598ea4,0,46),(0x2d1d7a609a1010980,7,25),(0xf2b3c52c56596b70,13,13),(0x461d5f57c11653c0,13,25),(0xc7b0b28c4c5b98620,13,35),(0x8dbffbd5d8dce88d0,13,36),(0x65dec6c184082da60,13,52),(0x43b79dfb4784d33c8,14,45),(0x28545a34553a55c4,14,50),(0x516c2762e10e044c0,14,55),(0x45364fd1092ebef40,15,35),(0xb55c846219bed6d00,15,36),(0x88b90e209634ec80c,15,45),(0x587e74df004bd9cd0,15,52),(0x2c63f4ea39957432c,16,49),(0xed368e8d8657b568,17,47),(0xf081cf7a894460a38,18,35),(0x5773e1d23cd153e5c,18,45),(0x40cfc039f6092ad28,18,47),(0x8f796a6225b60d104,18,49),(0xaf0e6085e1234b138,18,50),(0x4cb23a6192eb04628,18,55),(0x219e5c9c21a47a6448,22,35),(0x9c8451e8e7925700,22,49),(0x80a19f9e4648faa84,22,50),(0x47044071fc8ef30b0,22,55),(0x267015d2874473e8e,23,47),(0xf35759400e822bd70,24,34),(0x65c455f3791c606cc,24,40),(0x3b25cce565aae8e4,24,43),(0x4be4c30b11510cfb0,24,47),(0x948d838a80aae37e6,24,50),(0x955ae6030c383da7c,24,52),(0xff95f59e117bdbb8,25,34),(0x54e360883cda78e14,25,52),(0x72ed2037800f30d8,26,35),(0x7b11f9430abe37cfc,26,45),(0x3b732d7523de218b0,26,47),(0x22438a7dd8c5687c,26,52),(0x4b464ecb3aae240b0,27,34),(0x739e9c972440226f0,27,40),(0x66a59f561d923f0,27,43),(0x83b43169dac05abe0,28,36),(0xa0dfbd93deb1ad38,28,43),(0x924d8a5f6212b6b96,28,47),(0x93f3bafa9a82f1c3e,28,50),(0x17ef0a75f7c9a78f8,28,52),(0x4d203df280ad5f98,29,34),(0x1ee7ec9cb7e345698,29,52),(0x7bece3284cf054cc0,31,47),(0x40eb5b8494e3659d0,31,49),(0x165acd583c52380f2a,31,50),(0xbd02828b0ba537c98,31,55),(0x15a3c066e97b44850,32,45),(0x935bb59f427f530a6,32,50),(0x34f589bc8a5b87d9c,32,52),(0xaac91edc05f591220,32,55),(0x10e848469abfedcdbc,34,40),(0xd9af03ec1dcd05b4,34,43),(0x34201a0aba6f5bc28,35,38),(0xc153b561adb9fe6d0,35,45),(0x135230dabbeb424dbc,35,54),(0x289dd00ab6b980b6a8,35,55),(0x4bb594a80de321fdc0,36,54),(0x4df31595ee1e4fa44,40,40),(0x56a43cc7d1f24218,40,43),(0x3cdbdc797b723c85,40,47),(0x6b34a665f3fa183fe,40,50),(0x74eb2100a17d2b16,40,55),(0x18bc7c11d0b9352c,43,43),(0x23453178d4a1e49a7,43,47),(0x6039a6f42b4b307e,43,49),(0x421d8fcad0a7e3e72,43,50),(0x2208898fed7a1c10a,43,55),(0x7d0555d8ef961497e,45,46),(0xe1c1bd235c4a83f6,45,47),(0x88e3f41034e9c97ea,45,54),(0x4d46e3cf413ecbf40,46,46),(0x32686fee979bd2628,47,47),(0x24b24ea3c0e2ef88c,49,49),(0xa6882bce7c331aa7b,49,50),(0x4b9e39a8093d566be,50,50),(0x31f933202271d19883,50,54),(0x214ab2c99b7108396,52,52),(0x308c007ca755018750,54,55)]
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
theorem conclusion : AffineWireTree.Solves t1224 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1224

namespace W113Vega13.C04.N1225
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1225
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1225.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x139eab8cfb037def0ea159a0,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013502]⟩,⟨2,0x2ca28e2d76e2dee68b9a5b2,0x110211000111,[.raw 2 0x35f5fd5 26 0x32361931012b0a20161f161b0c190c0f0a0e5a07018215013402]⟩,⟨2,0x618ae9427e90b7e1c431fc6,0x2111011000011,[.raw 2 0x3575ff5 6 0x13502012c02]⟩,⟨2,0x4c44d040273eed617afb45c,0x110201000110,[.raw 2 0x35fdfd7 17 0x1936012b0126190701340131012d020708]⟩,⟨2,0x350256812955253ff7bd4b8,0x110201000111,[.raw 2 0x35fdfd5 28 0x2ac360196310c2b012a06260a213c1f3c1c3c0e03db130134020704]⟩,⟨2,0x1c2d0b71c0f4c4c04368f58,0x111001020011,[.raw 2 0x357dff5 8 0x13302012c020704]⟩,⟨2,0x3705beb006aab09e8e67504,0x1001200111000,[.raw 2 0x1f7f57f 26 0x1340232361931012b0a20161f161b0c190c0f0a0e5a07018215]⟩,⟨2,0x285147866c3284c96c162e2,0x1001210111001,[.raw 2 0x1f7757d 17 0x1340131012d0207081936012b01261907]⟩,⟨2,0x1f6cb0d5a967af49a3fd254,0x1001010111021,[.raw 2 0x1f7757d 15 0x12e02220207061936012b01261907]⟩,⟨2,0x209353266025695c7696a02,0x1001010110120,[.raw 2 0x1f775df 27 0xd2b0129072602ac220a1a3c193c183c0d02c5110136012d012c06]⟩,⟨2,0x58125c0b2deba5f3e8d3f14,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1225.length) := [(0x16b0950a39d38818117029dc,11,33),(0x3f76c8342dbe68bbd5ad85c,13,13),(0x4c91592bcd216c0ebefb35a8,13,35),(0x7aa0e41ab90af1e4cf1acb4,13,45),(0xd09066250852045a9dc5b5a,13,46),(0x4d843512f8cfae72d0ea924,13,51),(0x36b6faabb08d6d349158930,14,14),(0x3eba6ff92707b93f4cee568,14,15),(0x4342214f0604de87df73b68,14,35),(0xf90c922b32ba49f93b4f9a,14,43),(0x15ac81a09799f4df1d5c1f5a,14,45),(0x261b33ff9ef015a0ee053a4,15,15),(0x6b2a6bba2e72e24aeab094,15,22),(0xe7e30de73b35c3ba1fc660,15,46),(0x48c677603601f6d91200414,16,31),(0x22f8034e8a3f5610458174,16,32),(0x9685ae5225a0a1a39c69cc0,16,35),(0x231c46923df743a938b85b6,16,46),(0x718e55f471f228e65e1cb58,16,49),(0x3de216aa2d4f894d30afa0,18,18),(0xe6fc903c84f8af6f32e54,18,22),(0x72eae0fce5911bb3537f10,18,26),(0x2318d9c2ae4c30cf9b5ee98,18,35),(0xefa21e396759cd089fb5084,18,44),(0x32629968818156adab9fdb4,18,46),(0x3a868135141765f1ee77522,18,49),(0x2ef2b0033b989c8f38a1d3a,21,45),(0x1cb144ffd9fe31ce139e856,21,48),(0x12b720986887c731d7c798c,22,23),(0xaf7427cbe6986ede002ccc,22,26),(0x12793553731712c19723b18,22,31),(0x769dc21ffc7ffbd799c33e,22,47),(0x5391fc556941952c2a77844,22,49),(0x8d15329b81bb2f562f619ec,23,48),(0x3108adc06d6e09dad876f9e,23,50),(0x4c589cd751a9eeab0965858,23,52),(0x680ded9656982c43f721494,24,24),(0xaff36b99cff867b4331bae2,24,40),(0x106f86438e3be8bbc36948,24,42),(0x1ff8758c894136256351862,24,43),(0x7492dc4bf18ce5d09b071c,24,50),(0xc24a65ff8177c03fff54d24,25,28),(0x174306914bdc0703bf9b0e4,25,45),(0x1d9b1f48b88932e1bef89be,25,54),(0x1c0b6f5fd7a47e4f534efcbc,26,35),(0xa9b6461a332e0268f1400d2,27,40),(0x39abc72d409a250ab5504d0,28,47),(0x74573b31f0c13802a4f0e8c,28,49),(0x1020026bf83556f26ef1c88,29,29),(0x89da634e375dbb06794e558,29,40),(0x2e3db1e131244a35e14dfa2,29,47),(0x19be5e9d6f11ca12b5f4880,29,52),(0x200b756c9ee7e12a2214db8,29,54),(0x116bbe841676e7075dc3b2a,30,50),(0xff606e4dfb10b866df8de6,31,48),(0x121963029d4ed2bf3529417e,31,50),(0x3ebaf54089e87164f2e956,32,39),(0x8f8312c41b9427e4b557cb4,32,45),(0x9aa2b671f6157f168d3629c,32,48),(0x609f895032db970033018b2,32,52),(0x279fa78908a7bb7b37b98be,32,53),(0x22966529eb612e1c11e9a79c,33,34),(0x18492676dfe7156a3b34459c,33,35),(0x1646399c01e6f9dc3c33c9a8,33,45),(0xac02da843c1bfaf3f33bc52,33,47),(0x513f8f3f7ef6d3667c62206,33,52),(0x20d4e6fadfa0f5a000983d3c,33,54),(0x8e5cb013e99b185311e5b5e,35,39),(0x2c6299fd4ddcd52e78ce24e,35,42),(0x9f7559c87110c314a0ffa,38,43),(0x4b272297db1cecb1d75bb9,38,45),(0x554e30d69aa6c6d4bf07a57,38,52),(0x4f643dcb1c5deb5f5ba70e4,38,54),(0xddab178da260b17ebe737,39,43),(0xbde08656fb11ff04512c14,39,45),(0x7a8a1c42bfb12a05cdfb55,39,46),(0x1700a789c18569f3e2f314,42,49),(0x1bf0a17091f1fd96d371ff,43,43),(0x27f63bf4d0dc9476f121ced,43,52),(0x7638115d2a8d8137ca54bc5,43,54),(0x1364850a0801d7b68faa391b,46,46)]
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
theorem conclusion : AffineWireTree.Solves t1225 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1225

namespace W113Vega13.C04.N1228
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1228
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1228.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x94f1c3f5be1c1c58d13000,0x1020110101100,[.raw 2 0x1fd775f 6 0x13202013302]⟩,⟨2,0x17e9b96b621b46c63528dd0,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c0205360f3505340a33052f0a2d0a22041b02190818060d1e17]⟩,⟨2,0x9f551dacee36896d07026c,0x20110101100,[.raw 2 0x3fd775f 8 0x136020133020c04]⟩,⟨2,0xfc97b727abf48fd64534fc,0x10110201100,[.raw 2 0x3dd7f5f 30 0x136021935102b012706d2230a20141a01be1301aa120a0e01aa0d078415]⟩,⟨2,0xeef4c41263e4b5d08b25fc,0x100102111000,[.raw 2 0x37df57f 23 0x12f026436193219314b2e012b0126141d14193c0e7d13]⟩,⟨2,0x95f69f7169aec308a8ef40,0x100101211000,[.raw 2 0x37ddd7f 28 0x12f0219361931012b012a64220a1d0a181e1614150a0e140d019617]⟩,⟨2,0x671bed43f0ee5ef9e5e6d8,0x111011000211,[.raw 2 0x3575ff5 8 0x134020904012c02]⟩,⟨2,0x1add251d197e3f7a7883dd4,0x110011000211,[.raw 2 0x35f5ff5 8 0x13402012c020904]⟩,⟨2,0xc2b5522d7c48c83075d0cc,0x10110102100,[.raw 2 0x3dd77df 8 0x13602012e020b04]⟩,⟨2,0x4730d98f09fa2c8ab20bd8,0x111011020011,[.raw 2 0x3575ff5 27 0x5360f3505340a33052f0a2d0a22041b02190818060d1e17012c02]⟩,⟨2,0x47d0b00fe35610f792238,0x1011012000111,[.raw 2 0x1d77fd5 23 0x6436193219314b2e012b0126141d14193c0e7d13012f02]⟩,⟨2,0x6649826056129493316eec,0x1011010200111,[.raw 2 0x1d77fd5 28 0x19361931012b012a64220a1d0a181e1614150a0e140d019617012f02]⟩,⟨2,0x22e50703f8ba6a67dc20fc,0x1101001010211,[.raw 2 0x177ddf5 29 0x5035053405330531042b0221021a221826120411240e060d6919013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1228.length) := [(0xa3ef70116bbb87e9955d64,0,41),(0xa0368352777386de7f16b8,11,16),(0xcda2284a0ca6e5b91f3d0,13,14),(0x250b9ec294088973708a3b8,13,46),(0xe6319202cee166e8e284f0,14,14),(0x4098fca968eb989bd513be0,14,36),(0x1c9aa10cfe69cc660d7c5bc,14,46),(0x15530a92eccadb0b908c92c,14,49),(0x70aaa18ffea584f3387dcc,14,53),(0x38c5a4956c5940dd3627568,15,44),(0x10691dc8ca80c88e9a33094,15,46),(0x266b02a48a996b5f75a0ea0,15,48),(0xf6d76b6bf733f9f1715e00,15,53),(0xe0298c53fddafc10131e40,16,49),(0x10eb03a0a667df7b8720bd0,16,53),(0x5e35c2ba768666ddfd5230,17,18),(0x65edb4f359b1ae59472e94,17,48),(0x1d06ca8e316783fd1f61458,18,18),(0x2132b2c81856651deb6f80,18,27),(0x2c788b31b7223fc7e3020,18,28),(0x39d9216cf9a1a028a81f38,18,29),(0x949bc8e7eaa4a56cce90f0,18,31),(0x1b1942b3eb5dc909612254,18,39),(0x4ea662919e439a107d261e,18,43),(0x3aef8a3e92b3fede3d27ffc,18,47),(0x1080dcc46af5cbe6b85ed00,20,24),(0x6208444b4b09fbb3a7b180,21,49),(0x43b6fb7bda2ee4fb84c438,22,23),(0x108fd3ba8a4151bb4dd3870,22,31),(0x4f5e1c37497ae3aeaea160c,22,48),(0xf1779853c80f533695b1c,22,49),(0x51558c674a6de1b190a9d78,23,34),(0x171ffadea7df93f59d1af40,23,35),(0x1017707009f1489897c0898,23,45),(0x31a42b71eb5050d9994e724,23,53),(0x2e816350e852978a64acca4,23,54),(0x6f44927ee5f9dce82d69b8,24,29),(0x40545042a21fdcffeab6ea8,24,34),(0xd00c50b0c0ae266aaccfa,24,43),(0xc26774d8086949c21d6a74,24,46),(0x64b8c7ace847ec84659518,25,25),(0x42b63eb65d116476de1ed0,25,34),(0x6fa71936e8505b7384907c,25,49),(0x6b111e7caf71d6c7a1b1760,26,34),(0x2ee9ba5f385f26a0fa3c54c,26,46),(0x747588345493efe7eb6930,26,48),(0x2298dce0c35d8719cb00b8,27,29),(0x32ffcfce8c3fd66e8399b00,27,46),(0x616bb73cfdfccb332cc3be0,28,36),(0x362fd63f0b993eb2b337a18,28,48),(0xab38d389c46f381f49fe54,28,54),(0x148401411794d8f6e036448,29,29),(0x7d1aa3c0fef6c7e9d69e0,29,39),(0x12cbecd762a2ef3cf8f10a,29,43),(0xff65f694581f41e103cb3c,29,54),(0x2432d53c270a3d4bfb590d8,31,45),(0xf76039ecfa1ae725ca0b48,31,49),(0x4d998e07a46f1131310595c,31,53),(0xcfacd4c612b5cd73e34448,32,36),(0x84c72d4fe9152c4903f45c,32,48),(0x2849c38890048c895a6df2,34,43),(0x110ec87f1ed444feb8ea8b6,36,43),(0xd65c9b917ab90f5066302,38,44),(0xc34cca37c478fa86caafa,38,46),(0x361417b9b67f168fd5bd34,38,48),(0x2162cf3d7ec9be6c0ef02,38,54),(0x4678cbdd6611f4463dda2,39,43),(0x147f2b2cff309b993034dc,39,47),(0x6827969ac4d96ea2ce7dac,41,45),(0x230026e04c7458aa6e76e,42,43),(0x157d6f3741efdacedacfb4,42,49),(0xd325f7cda886178d92d46,42,52),(0x69632b72c678f0bf81fab0,42,54),(0x351bee7c2beec362e258c,43,43),(0x4b20989569cde3080487df,43,47),(0x3f972c099d02d6f45363bd,43,48),(0x25ac6afb6e3720128761ca,43,54),(0x1cda55dce250a688d4b2eac,47,47),(0x4a8424afe9a966087941dc,50,53)]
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
theorem conclusion : AffineWireTree.Solves t1228 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1228

namespace W113Vega13.C04.N1231
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1231.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x7ad95f4e684bf050ffb7600,0x110011000211,[.raw 2 0x35f5ff5 8 0x13402012c020904]⟩,⟨2,0x2449841de63322beadc23834,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020134020904]⟩,⟨2,0x1400c8d239b4e92857922,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c021e37053505330f2d05250a220a1d061b0219020d1e15]⟩,⟨2,0xc543a7abeab4492290ba872,0x111011000211,[.raw 2 0x3575ff5 8 0x134020904012c02]⟩,⟨2,0x1b74a4cf950449fdf06823f8,0x1020110101100,[.raw 2 0x1fd775f 6 0x13202013302]⟩,⟨2,0x807fc9f917ebec12c90a3e0,0x2010110101100,[.raw 2 0x3dd775f 6 0x13202013602]⟩,⟨2,0x38df84dad0254527a07d210,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3501293c240a210c1d550b0137020904]⟩,⟨2,0x14d500c7a38d08d211154716,0x110200001110,[.raw 2 0x35fff57 19 0x13802053705310525021d021b021904170f0f]⟩,⟨2,0x3e3d8c864295684e0abaf0,0x111101200011,[.raw 2 0x355dff5 29 0x7d381935192e192d072a03297d2819250196233222141d01c817013702]⟩,⟨2,0x14159413fbec57fea6cb136,0x1001010121100,[.raw 2 0x1f7775f 17 0x1370209041e3501293c240a210c1d550b]⟩,⟨2,0x815eb30fa69192b4c02386,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1231.length) := [(0x544e4ee7c1695112c568790,13,53),(0x1353aa53daf77b916d53d480,14,18),(0x2f89e4c350ec716f43993f0,14,21),(0xcf7146e203d82cc12d768c,14,22),(0x162cc4fd2aaa16e2ecfc908,14,39),(0xbef658101f5eb6cd80bb4e,14,42),(0x488fca4d463429ec8b8bd5a6,14,45),(0xa8b2d6fb4e19bc6e3f7fd78,14,52),(0xee3a2e3cbcae442d4a4109a,15,49),(0x16e9cb0bf799acd2e80de244,15,50),(0x197d844428089005eb3b5fe0,15,53),(0x159b4ae2fbb0c0c1ce11953c,15,55),(0x3639a119a7782620704c92c,16,22),(0x357315b2dbea1bcf811f68d4,16,35),(0x40b0c15fb894ebc8e14e2b36,16,55),(0xda4b88254bbf61029621038,18,18),(0x310233fc4cffa39d3788d88,18,32),(0x1ff79be1d45694d12ad5c35c,18,35),(0x1b5dff555ffbaeada452808,18,43),(0x4cdeb9fa419e3ddad8788fe2,18,55),(0x32ee1ad1b61804c1b8d71810,19,35),(0x1f62cc37f9c472c7f999d932,19,56),(0x28e5e2b52e326355fa640c98,21,55),(0x26b40bcce4187722fbf3788,22,22),(0x113ae58a1160cf05ad0e2b44,22,31),(0x1e00fb49a8a1556be0470,22,39),(0x4f0d81841401d05f409b0e,22,42),(0x173e035d107048002a2fe1f0,22,55),(0x334ea8ca3d3e0d27089ad984,23,28),(0x322194fd63cf51490117250,23,32),(0x7a5b7016cab90265e0733998,23,35),(0x52f1dcbe8aa59ae7ae0fbcc,24,24),(0x39c70855b157036254ad539c,24,34),(0x12d19e9ae409f23932bf1bc,24,43),(0xa87ece56522e84d890907ee,26,50),(0x11d3fd883323e418f25a0904,26,56),(0x5b782beb851be7287c6b2c96,27,40),(0x12a7f84ff6c8e04345b537d8,27,50),(0x101ce299df03cde0b726bb22,27,56),(0xa9d0de5efdb52da5180048c,28,31),(0x62a2af686a121cce2065aa,28,41),(0x7c93f50e27e27e99c54d6fe2,28,56),(0x1d09cdb9113be768e7e6974,29,29),(0x1127e1de89f9bcf9d858a758,30,49),(0xa3e309747831797b6b3d680,30,50),(0x268c91a67b93888d057b443a,30,56),(0x10eb8092733dabecc76c3642,31,53),(0x37aa6f921ab5f16b3ca4a6bc,33,35),(0x5430c373976f8707cbda8f0,33,47),(0xb632e575d5be7c7677bb0d8,33,53),(0x1133a33404d0cda117c81960,33,55),(0x2aeedb7e722100b6c015792a,33,56),(0x28cbb5711f8b6062665e648,34,38),(0x17b088e91cbbcb822545332,35,39),(0x43c4b80d2c5b0763b343b02,35,41),(0x6677d31c442da37273e768a,35,42),(0x6f20405967f3d41dd7d9aa,37,43),(0x5188fd0f50a01409012364,38,40),(0x156b517763a73776c2e2b89,38,46),(0x2907e61a526b5140115d51b,38,47),(0x29108e319f696bf1bb9405,38,49),(0x48cd70a2355e638639aa7b4,38,50),(0x209701b6f1c2a8c34953d7,38,53),(0x16b1e6ba0a37bc4b1b23ffa,39,40),(0xb2e6714cd20f84fcbc701,39,43),(0x2d9205a534ed88c3334732c,39,56),(0x714f328e749b55a6266c0fd,40,41),(0xa43b3ba8206f9bae4aacc0,41,49),(0x2389720f97a42d73becef49,41,55),(0x854195774551428b7abbc8f,41,56),(0x30c5a14e644bd660efc2fa,42,42),(0x17300b4ddf54097be6fa570,42,45),(0x5a4fbd17ac2d8612104df16,42,52),(0x1dd4f93835a574a6147f6ce,42,56),(0x5acfa90ed30486a90d8998,43,45),(0x14c00443878586c60896126,43,47),(0x64054e3b567d3c620872665,43,56),(0x2a61cc8238a6697465c74302,46,52),(0x580a153a81595d196cd8244d,46,55)]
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
theorem conclusion : AffineWireTree.Solves t1231 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1231

namespace W113Vega13.C04.N1232
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1232.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,92106,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013402]⟩,⟨2,0x39cbe,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020134020904]⟩,⟨2,26459,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201380133013006]⟩,⟨2,51531,0x111011000211,[.raw 2 0x3575ff5 8 0x134020904012c02]⟩,⟨2,0x20c77,0x1020110101100,[.raw 2 0x1fd775f 6 0x13202013302]⟩,⟨2,0x2a98f,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f02143819320531012b46220a1d021b02180e1606150a0e040d4b19]⟩,⟨2,993,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3501293c240a210c1d550b0137020904]⟩,⟨2,57371,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013202]⟩,⟨2,0x1bfc1,0x1011010200111,[.raw 2 0x1d77fd5 29 0x143819320531012b46220a1d021b02180e1606150a0e040d4b19012f02]⟩,⟨2,0x1b34f,0x110120001110,[.raw 2 0x35dff57 6 0x13002013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1232.length) := [(7880,0,0),(16652,0,1),(17054,0,2),(16550,0,3),(16783,0,4),(16445,0,5),(16650,0,6),(16431,0,7),(16311,0,8),(16102,0,9),(16074,0,10),(16811,0,11),(16525,0,12),(0x2596a9,0,34),(7524,1,1),(15243,1,2),(17119,1,3),(17228,1,4),(16961,1,5),(16875,1,6),(16972,1,7),(16844,1,8),(16815,1,9),(16772,1,10),(16883,1,11),(16928,1,12),(7704,2,2),(17073,2,3),(16635,2,4),(17036,2,5),(17003,2,6),(16871,2,7),(16819,2,8),(16881,2,9),(16754,2,10),(17194,2,11),(17123,2,12),(8213,3,3),(16336,3,4),(16381,3,5),(16447,3,6),(16400,3,7),(16416,3,8),(16442,3,9),(16470,3,10),(16516,3,11),(16418,3,12),(8303,4,4),(16355,4,5),(16159,4,6),(16640,4,7),(16654,4,8),(16811,4,9),(17017,4,10),(15788,4,11),(16172,4,12),(8238,5,5),(16565,5,6),(16375,5,7),(16449,5,8),(16409,5,9),(16360,5,10),(16662,5,11),(16535,5,12),(8305,6,6),(16360,6,7),(16489,6,8),(16446,6,9),(16355,6,10),(16716,6,11),(16642,6,12),(8249,7,7),(16548,7,8),(16500,7,9),(16571,7,10),(16233,7,11),(16304,7,12),(8253,8,8),(16439,8,9),(16491,8,10),(16450,8,11),(16420,8,12),(8171,9,9),(16408,9,10),(16397,9,11),(16370,9,12),(0x1db807,9,46),(8269,10,10),(16217,10,11),(16259,10,12),(8527,11,11),(16875,11,12),(0x1ec61b,11,47),(8346,12,12),(3431,12,43),(0x350c52,12,55),(43370,13,50),(0x6e534,14,34),(0x42675,14,46),(42550,14,47),(0x522b1,14,48),(0x29867,14,50),(0x202dc,18,47),(0x493fa,18,48),(0x3b4bc,18,53),(37844,22,25),(48117,22,29),(0xf3300,22,34),(0x2f459,22,46),(0x245d4,22,48),(0x30f19,22,50),(18827,24,28),(0x25fc6f,24,34),(0x5e941,24,40),(0x6402b,24,44),(63865,24,47),(0x23bd8,24,53),(0x16f518,28,36),(95237,28,46),(0x35a84,28,48),(0x2dd09,29,40),(4751,29,43),(15684,29,55),(22556,34,43),(0x31ae5,34,46),(0x3d4ab,34,48),(22300,34,49),(0x1bc0be,34,50),(0x33deae,34,53),(0x1a914,34,55),(0x234e7,36,43),(0x164d5f,36,45),(0x127009,36,53),(0x1744df,36,55),(0x397ce,37,40),(15112,37,43),(0x945a5,37,44),(0x44301,37,45),(49603,37,55),(44140,38,47),(7945,39,49),(8459,39,55),(2851,41,45),(1399,42,43),(14179,42,45),(234,43,43),(6165,43,50),(0x8ac57,44,47),(0x1b05cf,44,48),(0x7c7f6,45,45),(0x31707,45,54),(0xcfb55,46,49),(0x110761,46,51),(0x21a7c,46,52),(0x2195bc,46,55),(0x1d51b,47,47),(0x5c536,47,49),(50331,47,55),(0xf8e41,48,48),(67680,48,49),(0x9bd55,48,53),(0xb19ca,49,50),(0xa7df6,49,53),(0x547a6,50,50),(0x196bba,50,52),(86136,50,53),(0x68a0d,50,55),(0xb2245,50,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(901,![9,-3,21,4,-36,11,17,-13,-7,-10,-23,40,25]),(24401,![1,-1,-1,3,3,-2,-3,-3,-1,-1,4,3,3]),(1753,![40,12,-5,-3,-26,4,-6,0,9,19,19,-11,3]),(55639,![1,1,1,-2,0,1,-1,2,-4,-2,0,-1,2])]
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
theorem conclusion : AffineWireTree.Solves t1232 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1232

namespace W113Vega13.C04.N1234
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1234
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1234.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x670ff,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020134020904]⟩,⟨2,0x2266e,0x110011000211,[.raw 2 0x35f5ff5 11 0x134021938012b01261907]⟩,⟨2,0x25a16,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13802013402]⟩,⟨2,23547,0x1020110101100,[.raw 2 0x1fd775f 6 0x13202013302]⟩,⟨2,0x2eba4,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013202]⟩,⟨2,67870,0x2101001010011,[.raw 2 0x377ddf5 6 0x13602013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1234.length) := [(15479,0,0),(30468,0,1),(31105,0,2),(30352,0,3),(29271,0,4),(30242,0,5),(30211,0,6),(29912,0,7),(30297,0,8),(29655,0,9),(29540,0,10),(31110,0,11),(30628,0,12),(15329,1,1),(30654,1,2),(29995,1,3),(30677,1,4),(29819,1,5),(29959,1,6),(29966,1,7),(29839,1,8),(29969,1,9),(29999,1,10),(29725,1,11),(29882,1,12),(15520,2,2),(30112,2,3),(30022,2,4),(29881,2,5),(30145,2,6),(29860,2,7),(29842,2,8),(29734,2,9),(29588,2,10),(30256,2,11),(30174,2,12),(15114,3,3),(30255,3,4),(30331,3,5),(29956,3,6),(30237,3,7),(30378,3,8),(29968,3,9),(30146,3,10),(30792,3,11),(30609,3,12),(0x7d837,3,36),(0x306198,3,46),(0x72fb3,3,54),(15325,4,4),(29954,4,5),(30209,4,6),(30275,4,7),(29932,4,8),(30530,4,9),(30891,4,10),(29683,4,11),(30039,4,12),(15278,5,5),(30561,5,6),(30429,5,7),(30510,5,8),(30543,5,9),(30262,5,10),(30233,5,11),(30245,5,12),(15002,6,6),(30327,6,7),(30659,6,8),(30240,6,9),(30042,6,10),(30260,6,11),(30009,6,12),(15214,7,7),(30399,7,8),(30505,7,9),(30439,7,10),(30103,7,11),(30158,7,12),(0x94f86,7,56),(15220,8,8),(30556,8,9),(30306,8,10),(30215,8,11),(30231,8,12),(15356,9,9),(30509,9,10),(29651,9,11),(29723,9,12),(15369,10,10),(29928,10,11),(30083,10,12),(0x20641,10,56),(15812,11,11),(31341,11,12),(15584,12,12),(41622,12,32),(0xad672f,12,35),(0x21ff8,14,46),(0x42d9c,14,55),(0x45b2f,15,56),(0x938b3,18,35),(0x92c59,18,53),(0x4a920,20,47),(0x8b33c,24,35),(7437,24,43),(0x1929c,24,46),(0xbcd63,24,47),(54842,24,53),(64091,24,55),(0x119473,24,56),(16985,25,28),(17259,25,40),(0x482d1,25,56),(7873,28,39),(34306,28,55),(0x260f2,28,56),(0x2adc0,29,47),(0x60bb9,29,56),(0x33e94,30,56),(0x3229f,32,34),(0x1c982,32,46),(0x56b1f,32,47),(51560,32,54),(38946,32,55),(30198,32,56),(0x1bd22f,34,40),(0x1fac8,34,43),(0x1a79a,34,44),(0x2a63c6,34,50),(0xe9d1a,34,53),(0xf66ac,34,56),(0x738b4,35,37),(3263,35,38),(22512,35,39),(0x3a5803,35,45),(43390,35,46),(7287,35,48),(0xbf85f,35,54),(0x52c36,36,40),(0x4276db,36,45),(30928,37,43),(3596,38,56),(403,39,43),(0x1bb5c,40,47),(3793,40,50),(0xd923a,40,55),(30112,41,47),(24206,41,56),(1214,42,43),(17800,42,45),(357,43,43),(6103,43,44),(15334,43,48),(29284,43,55),(0xb188c,44,46),(0x4d496,44,47),(0x24d2f,44,54),(0x25512,45,45),(0x118c6d,45,55),(0x1d4d9,46,52),(0x59f4c,47,47),(0x1373f1,47,48),(0x11ebec,47,49),(0x5656b,47,50),(0x11ae0c,47,53),(0xcd6ea,48,50),(0x9a935,48,56),(0xde8ff,49,50),(0x12b2be,49,53),(0xca81e,50,50),(0xba064,50,52),(48463,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(779,![35,-4,18,11,-24,-1,-1,-9,-1,-23,-21,40,27]),(755,![18,-3,18,-15,-40,24,23,5,24,18,-26,-22,-35]),(360,![5,-13,-20,28,-17,-4,40,8,-13,19,19,-2,15])]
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
theorem conclusion : AffineWireTree.Solves t1234 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1234

namespace W113Vega13.C04.N1235
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1235
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1235.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5d3c10660d7db6f9e6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020134020904]⟩,⟨2,0x36b1d8c062d5480178,0x100101211000,[.raw 2 0x37ddd7f 23 0x12f020a380a3105250a22041d021902180a16020e1913]⟩,⟨2,0x16ade196e51f9868b6,0x1110012000110,[.raw 2 0x15f7fd7 10 0x1380136013206012802]⟩,⟨2,0xe79b1df0d276960e4,0x110101000120,[.raw 2 0x35ddfdf 14 0x1380137012c06012e0222020706]⟩,⟨2,0x24843c38c810708ca4,0x110012000110,[.raw 2 0x35f7fd7 19 0x138020537052e0a2c021c041702150212140f]⟩,⟨2,0xefc328aed97e8301e,0x1101211001,[.raw 2 0x3f5dd7d 12 0x12802013801360132022208]⟩,⟨2,0x6f07044e702b2b79c,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13801360132022208012802]⟩,⟨2,0x14eb2ba88bae871852,0x111001020011,[.raw 2 0x357dff5 8 0x13302012c020704]⟩,⟨2,0x22a4ed6e9956cb8d0,0x2010110101100,[.raw 2 0x3dd775f 6 0x13202013602]⟩,⟨2,0x678964cf42caf2b40,0x1020110101100,[.raw 2 0x1fd775f 6 0x13202013302]⟩,⟨2,0x47c786b2250dfb018,0x1011010200111,[.raw 2 0x1d77fd5 23 0xa380a3105250a22041d021902180a16020e1913012f02]⟩,⟨2,0x3e885dd2f418e2790,0x1001102111001,[.raw 2 0x1f5f57d 19 0x537052e0a2c021c041702150212140f013802]⟩,⟨2,0x2c49b3edcfd850c348,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013202]⟩,⟨2,0x1cf98bae7b7fd17ab2,0x2101001010011,[.raw 2 0x377ddf5 6 0x13602013202]⟩,⟨2,0x35d555ec26a83174e,0x110110001120,[.raw 2 0x35d7f5f 21 0x130020a370536052e0f2c1423021d061902151911]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1235.length) := [(0x8796bf42383b920192,0,49),(0x700005a1df9e4bc7c0,3,18),(0x520970115404609ee68,11,11),(0x6cbeac9283d3d5d4c,11,18),(0x2396cb21740b9d1b1c,11,43),(0x13377d064b331263c6e,11,47),(0x26093626b3ccf55ca6,13,46),(0xec604cc056ec71c,14,43),(0x1716a2dd2c73794490,14,48),(0x262d511e0fa6ace824,14,54),(0x55581751798a6865b8,16,45),(0xd88fb218e10ba3f6c,18,18),(0x137eea77180a13e7c6,18,44),(0x4ad2917396febd940,18,46),(0x4b0b3cc015e6598e78,18,47),(0x135064b46a0f06fa7de,18,53),(0x10bf91bacdc3b7baeb8,22,34),(0x2e692af14288ddb110,22,46),(0x59f3936009de8f754,23,53),(0x1be790ade78b69dc4c,24,24),(0x3b0279cf4b396e40c8,24,34),(0xc7d5955e8e29af23de,24,40),(0x210da3764b3f2a79b6,24,46),(0x6b457d8c6f06f6a9fc,24,47),(0xf6c75f33250b8162fe,24,53),(0xa2e84d5ea41248560,25,35),(0x275ca69747a5dda74e,25,55),(0x977c19c911191b33cc,28,36),(0x6c80351fa86efc0af0,28,53),(0x840c8f702a0c142c6c,29,34),(0x2567a99552e4fa6e66,29,47),(0x5ddd82eeb85e53278,29,53),(0x187151fdf84f98da48,31,45),(0x9439ad5f555af9724,32,34),(0xd1a5857f527a5cf21c,34,40),(0xd0e0612c4bb750e1e,34,43),(0x38a1826b9f0daf14428,34,50),(0xa71f164b7fdb3e53fe,34,53),(0x55f33a4328aa4bae94,34,56),(0x16960f742d0a3bf8384,35,36),(0x18d0ef2543ac62fd7be,35,46),(0x4f1063b69bb4b4f1f8,35,54),(0xe51e0360beb19e2,36,43),(0x2b6cf466253e7423b2,36,45),(0x3afd813d31e5b779ac,36,50),(0x2b4384956c125c3b5d4,36,56),(0x2314f8c40bc86beef,37,43),(0x510a8f29ed727d153,38,47),(0x2c9a26fecc45111f608,40,55),(0x2fb07281279bcda9,42,43),(0xf94cc2995bfead14,43,45),(0x1935daae9d60f4a4e,43,54),(0xc16713e63c68d3ca3,43,55),(0x29451085c5d13d16cff,44,48),(0x4b204b930522ab99b2,44,49),(0x1683486fe38faddf61b,44,54),(0xce2915e5e4e54d11de,45,48),(0xbdbb5f9689ba5a5f56,45,55),(0x449629ff1c8905d9e,46,46),(0x8913a48ab6ba07287,46,50),(0xf19bf81ce72e65fa7d,47,47),(0x9213560f73b49d65c4,47,49),(0x4e0d1278e0287bf71b,47,54),(0x2e71930048efabf06b,48,48),(0x5e2c52621ce1d28bbe,48,49),(0x8f6a172d227a4e9b9f,48,50),(0x9147d5cbbff20be767,48,52),(0xac892af6493360f175,48,53),(0x646fe0845497d20b48,48,55),(0x408f82047425bf299,49,49),(0xaa879ce8ae93c69e78,49,50),(0x49c6eb99781ae3c8b7,50,53),(0x172b6cdff921548e33e,53,53),(0x2ec550289df0897eca,54,54),(0x9fda87b8f82afb1674,55,55),(0x131075868e282148944,55,56),(0xa55c39349a3605ec23,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1235 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1235

namespace W113Vega13.C04.N1237
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1237
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1237.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x19677963250dabb05b01abc,0x1020110101100,[.raw 2 0x1fd775f 6 0x13202013302]⟩,⟨2,0x3521d1aca0b99562fe710e,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013402]⟩,⟨2,0x10a9b005e04e1eaece07cbc,0x100211100,[.raw 2 0x3fdfd5f 27 0x136021932192e642d062a042901fa2314151e121e10280d02ac15]⟩,⟨2,0x8be153a8fe9d7ba116d208,0x100111200,[.raw 2 0x3fdf57f 27 0x13602012a0329012703261e210a1f1e1a0a160a1201880e02d415]⟩,⟨2,0x616447df6dc08af8246b0e,0x1001102111000,[.raw 2 0x1f5f57f 10 0x136012e012506013402]⟩,⟨2,0x355188cf75524df5cf90ba,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013302]⟩,⟨2,0xc69ec4778a37c1033a79b0,0x100101211000,[.raw 2 0x37ddd7f 19 0x12f02053605320a22021d02190216040e0a0f]⟩,⟨2,0x99fb33191883d3fa4b4604,0x110012000111,[.raw 2 0x35f7fd5 10 0x134020136012e012506]⟩,⟨2,0x52ce83256d2c18150c403c,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013202]⟩,⟨2,0x27c08f8b63a0917b95d256,0x1111011002011,[.raw 2 0x1575ff5 8 0x12d020c04013602]⟩,⟨2,0x1b9c2f1ea84794cfcab8,0x1111001020011,[.raw 2 0x157dff5 10 0x133020c040136020704]⟩,⟨2,0x2abf173e380c97f352c308,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53605320a22021d02190216040e0a0f012f02]⟩,⟨2,0xe613df13ab6bb9612bec0,0x110110100120,[.raw 2 0x35d77df 19 0x193619341930012b012919253222320f012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1237.length) := [(0x1cc27be2756d772c257d80,13,13),(0x3fa812ad2cd3c16a2ba54c,13,25),(0xfde946b4a9cb7c6ff59fd0,13,45),(0x32bf8274088c3609442dc,14,39),(0x6ecc5eb193318cfbe9576c,14,45),(0x37860a48e6b23c0344aadc,15,34),(0x109e39558a231076b77a37c,15,45),(0x1195f998f0c077aeb078ca,15,50),(0x7076d280cddf589d978aa0,16,16),(0x783818f1880bc554bd834c,16,18),(0x89fd0fee93165da36a0bdc,16,35),(0x18a5dffc710791815600e70,16,44),(0x8a7daa9d3e22e37c553e4c,16,47),(0x11eed4ca1cf0177dbc2c206,16,49),(0x9b485cfb7160a0c171906,16,50),(0x8fcbfc2313ad016d143f02,17,47),(0x4bf73343c1544bcdef8344,18,18),(0x1da633398153153b1f04168,18,46),(0x183cb56db8d99c0a6a0d014,18,47),(0x1391cc86550f27d72040030,18,50),(0x148de999c3a4e30bb3636c,20,22),(0x715424f5e59810f36bb02c,20,34),(0x34ffd0c93dd78267a5a528,20,49),(0x136957902cb19b5e6fd49d0,21,36),(0x5c31bad9090aa18de11540,22,22),(0x7c470193dd56df983cc648,22,23),(0x64f230f9d66e7b7e6ce82,22,41),(0x1e841915fa63d9104023c22,22,48),(0x20491a4ab17f7ef2c472ada,22,50),(0xdabc13e79cee2978d58ddc,22,53),(0x3a912903ca528fc35ddeb0,23,25),(0x3b5a76c3cdb263ab84d3fc0,23,34),(0x3c6b4aa4a5922b6219b156,23,49),(0x44c0ded148bf0c247f80ef4,24,35),(0x5cab81b1d493c17bfe40a,25,41),(0x137cbc2e7dbd3a681ec32a,25,46),(0x128dde9f09a77ef1da8f132,25,50),(0x1f9e84e3d53a674f577c544,26,34),(0x1a96e38e0597abbd2cec34c,26,36),(0x573bb249bed5caed048bd0,26,45),(0x12f3c09b49eabb5a82d08d4,26,46),(0xa536225a6d70c1bd503e48,26,48),(0xcc3c40449d95b96bfe3928,27,45),(0x18fd077e684207d68c589de,28,53),(0x156380fad9abe7fe2ce50d8,29,29),(0x5d220354f509c7d86fd08a,29,40),(0x60585972d34e08434605c,29,43),(0x23998cf3038d7f6bfce59b0,29,45),(0x3d33f92e57094e0085614fa,29,54),(0x14177b9e8b8fefaa332d5e,30,49),(0xfe3114e28353eae1596a8a,31,47),(0x13ea8e92861776d569dda6e,31,52),(0x51630166b285aabc9e885e0,32,36),(0xd6cb1bccf5493259c94294,32,48),(0x14f04dcdc14a53e018c23bc,32,53),(0x1c75913bf344734402bc624,33,34),(0x1ed3e5e8015a314b4ccef4c,33,45),(0x16595abdeb6790c462ae7b2,33,54),(0x64bc941caa0b093dc3e6a,34,41),(0xe0985b3a07f2c4d759fa92,35,48),(0x90b06023e8a9803ae2a1a,36,42),(0x539445969b507d58a90c6,38,45),(0x458155abeab58dceebb8f,38,46),(0x27db365a383fee32ec4b91,38,47),(0x842b8369dc1bb71d3961,39,43),(0x17ca6eaa82cdaa596fb374,39,46),(0x141cd1a07b3ac178525b74,39,47),(0x53cd2f9960f8f975d52b6a,41,45),(0xd50e376c1a0c67a90cabc,41,46),(0x4b264b0a4d8a6b5e61e50,41,49),(0x1272b2ea9c2870b70dc168,41,50),(0x6a504a57cebc2d2030422b,41,54),(0x279835db47c9277cfa959,42,42),(0x11406364a4207b3f03e91,42,43),(0x6764088c81dbbd607a8b,42,50),(0x7887e35204cd2b75046c5,42,54),(0x1eccc2116f0e8201767617,43,45),(0x474f5c9a9a519fff3cf4b5,43,53),(0xe0664d3ac0536e157c4de8,48,52)]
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
theorem conclusion : AffineWireTree.Solves t1237 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1237

namespace W113Vega13.C04.N1240
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1240.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2068c,0x1020110101100,[.raw 2 0x1fd775f 6 0x13202013302]⟩,⟨2,47422,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,0x2f741,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c021e37053423330f2d05250a22041b02190e0d3c13]⟩,⟨2,0x24402,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1350133012c06013402]⟩,⟨2,0x2a167,0x100101112000,[.raw 2 0x37dd5ff 6 0x12f02013802]⟩,⟨2,63631,0x110011000211,[.raw 2 0x35f5ff5 10 0x1340201350133012c06]⟩,⟨2,0x18f8e,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13802012f02]⟩,⟨2,0x21daf,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1240.length) := [(2917,0,0),(4832,0,1),(4499,0,2),(5317,0,3),(5827,0,4),(5249,0,5),(5085,0,6),(5924,0,7),(4729,0,8),(5898,0,9),(5155,0,10),(5312,0,11),(5885,0,12),(0x6e611,0,29),(0x655690,0,36),(354,0,41),(0xe4eef,0,46),(0x150839,0,48),(0x5d5c7,0,54),(3095,1,1),(6020,1,2),(5178,1,3),(5281,1,4),(4711,1,5),(4910,1,6),(3943,1,7),(5264,1,8),(5531,1,9),(4751,1,10),(5726,1,11),(4966,1,12),(3839,2,2),(4528,2,3),(4181,2,4),(5385,2,5),(5014,2,6),(3929,2,7),(5322,2,8),(4469,2,9),(4477,2,10),(4492,2,11),(6058,2,12),(2974,3,3),(5563,3,4),(5114,3,5),(5559,3,6),(5223,3,7),(5417,3,8),(5006,3,9),(5763,3,10),(6134,3,11),(4396,3,12),(2270,4,4),(5825,4,5),(5864,4,6),(7110,4,7),(4402,4,8),(5105,4,9),(6306,4,10),(4847,4,11),(5049,4,12),(2635,5,5),(5089,5,6),(5257,5,7),(5411,5,8),(5242,5,9),(4845,5,10),(5071,5,11),(5802,5,12),(2636,6,6),(5170,6,7),(5500,6,8),(4969,6,9),(5162,6,10),(5712,6,11),(5095,6,12),(2965,7,7),(5943,7,8),(5792,7,9),(4864,7,10),(4715,7,11),(5043,7,12),(2515,8,8),(4807,8,9),(5930,8,10),(5655,8,11),(5504,8,12),(3291,9,9),(5497,9,10),(5200,9,11),(5415,9,12),(2653,10,10),(6279,10,11),(4619,10,12),(0xc0909,10,34),(3299,11,11),(3700,11,12),(3060,12,12),(0x14e5d6,12,55),(29194,13,34),(0x1e4fa,13,46),(0x6df10,13,47),(97588,13,53),(0x657a9,14,46),(39372,15,47),(10405,18,43),(0x3eada,18,55),(0x2af00,21,34),(0x3cb79,23,34),(0x1a705,23,46),(0xd0352,24,34),(0x6b259,24,46),(16997,24,53),(0x52386,25,34),(0x46e15,28,36),(0x26f48,29,45),(0x5db2f,29,47),(0x57dff,29,55),(0x1d9d3,32,47),(0x1d837a,34,35),(14699,34,38),(0x592cb,34,49),(0x23fe1b,34,51),(0x64e77,34,55),(0x4b1f98,34,56),(0x5bfd6a,35,36),(0x10e86f,35,46),(0x2832ef,35,53),(0x4a9c8,36,40),(0x21d96,36,43),(0x34b1a3,36,45),(0xb91d5,36,47),(0xa6389,36,50),(33031,38,46),(3581,38,47),(6200,41,49),(28201,43,48),(5938,43,50),(20081,43,53),(0xafeec,44,44),(0x96bcc,44,47),(405,44,48),(0x6259e,44,50),(0x1e6c0,44,53),(0x37fc5,45,46),(49858,46,46),(0xe869d,46,51),(0x3e49e,46,55),(0xc3165,46,56),(0x38183,47,47),(0x12573b,47,50),(0x9bc78,47,55),(64671,48,49),(0xf4739,48,50),(12519,48,52),(0x41b00,48,56),(0xbd7bf,49,50),(0x1bb66,49,54),(41800,50,50),(0x160149,50,52),(0x87d86,50,53),(0x55148,50,55),(0x91a3c,53,55),(0x2eb6b,54,55),(0x73a8b,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(61317,![1,1,2,0,-4,1,2,-2,-1,-1,-2,2,2]),(88830,![1,-1,1,2,-1,1,1,1,-4,-4,0,2,4]),(339,![9,-13,13,24,-7,10,10,10,-40,-40,4,23,38]),(915,![22,-20,-40,5,2,3,-1,25,-1,26,22,16,6]),(580,![18,14,-5,-11,-21,14,13,-6,24,6,12,-37,-40]),(317,![16,-24,-33,1,31,6,5,40,-6,3,-2,-22,0]),(1040,![2,11,-1,6,-40,12,11,32,-31,-11,26,3,13]),(576,![22,28,-12,-2,3,-9,-11,-7,-28,40,-7,4,-2]),(281,![7,-5,29,-28,-9,11,-11,1,-4,7,-22,-40,40])]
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
theorem conclusion : AffineWireTree.Solves t1240 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1240

namespace W113Vega13.C04.N1241
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1241.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1205abbd7b086b04d356,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c0205380a370a33052d021b0216060d140f]⟩,⟨2,0x37b4f476e98329ccfdc,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,0x126c99fad98c2e814cde,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013602]⟩,⟨2,0xf0456e286d0aa501326,0x1020110101100,[.raw 2 0x1fd775f 6 0x13202013302]⟩,⟨2,0xac48c75debe73091410,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1380135012e020a08013402]⟩,⟨2,0xbf178a3191f9eed2918,0x110012000111,[.raw 2 0x35f7fd5 12 0x1340201380135012e020a08]⟩,⟨2,0x56d7a53f57fb58732d8,0x100102110000,[.raw 2 0x37df5ff 29 0x13802193719344b32642e192d012b192801260a1b0a161e0e320a7d19]⟩,⟨2,0xb2a542b451bde5565d6,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013202]⟩,⟨2,0x6d6d452f6c491e9e38,0x1111001020011,[.raw 2 0x157dff5 10 0x1360133012c06013702]⟩,⟨2,0x86494195924d031cda2,0x101101210000,[.raw 2 0x375ddff 16 0x138013501330601340132012e022208]⟩,⟨2,0x712f72fc8b22fc14e92,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013802]⟩,⟨2,0x615dff689946246a276,0x110101210000,[.raw 2 0x35dddff 14 0x138020a0401350134012e022208]⟩,⟨2,0x370d6d17ade0b0343e2,0x1001010201111,[.raw 2 0x1f77f55 14 0x1350134012e0222080138020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1241.length) := [(0x6f79da52ddbdd1b3ace,0,43),(0x1f7f8b16baba88e36028,11,44),(0x30ace00ee9536f01af8,13,13),(0x2cfb3ec7a2081651628,13,45),(0x1ba1edd75555efe2fcc6,13,46),(0x659c4f23cbfdda45856c,16,44),(0x1640c7e2d1f7d127583e,16,45),(0xb03c3bb335c5a3ac72c,16,46),(0x149f001776537203f5dc,17,56),(0x153922d9ed815bd50678,18,44),(0x93e6b0826ef1c113130,18,46),(0x19dac07a60936ea787da,18,47),(0x1e70105ac78941ee2830,22,34),(0x341fdc4a93011945e9f8,22,36),(0x2176ce6bb1045f15f1ee,22,46),(0x1d82e7636f1848abf8aa,22,50),(0x16fc25613b844556ebd8,22,53),(0xda3eb048d0272327984,23,55),(0xd32499c0bb6740f856,23,56),(0x2721b50433ce8cb696ea,24,45),(0x385bca7841fb1fc89c8,25,34),(0x8bb04b8d30b21eeaff4,25,49),(0x456610891c092b2223c,25,55),(0x36e00359b30b641bb0c,26,34),(0x124b75d1cdeaf08c87d4,26,46),(0xf9fc819a054adffb904,27,50),(0x9f71c5dba2cae15df3c,27,56),(0x8290122c115c1fb2ba0,28,36),(0x17ce6a5abd706a29908,28,46),(0x24e8a0873065be270b6c,28,48),(0x23da3b3faa7d0498afd6,28,50),(0x6e60572698bd201d398,29,29),(0x1a0b03639961f8cb021c,29,34),(0x237beb31e804ed8294fc,29,40),(0x2ff839d9aaedbb0dcf8,29,43),(0x31308b58d5a0b840992a,29,45),(0x31921131ba5824274d8,29,55),(0x215c76b8c4217e7360de,29,56),(0x96f67f7f75774322f44,31,50),(0xccf13105b946ad5db4,32,48),(0x123d7a6402718c8fb208,32,50),(0xb4351ef89bbb3a66a34,32,56),(0x2df7ab5aa62b6049ffe,33,45),(0x27996aee3bd8bd439dd8,34,34),(0xa0390256af6d77d35ce,34,41),(0x4009aed4f1b48ec20cfc,34,46),(0x3233421467468de06e6e,34,49),(0xb62c8663e0100f2d63c0,34,55),(0x20b25b2cbb44dfeb318,35,48),(0xdd01387f19dc7f8e149c,35,53),(0x114234c31c79b4e330498,35,54),(0x522a14cb19ab21a44e02,36,40),(0xb000ce0dd673f488bb86,36,55),(0x31b67ee84e0c38c1719,38,46),(0x6147cecb4d1234ffabc,38,56),(0x16dd67486c18ac967b,39,46),(0x15e1c1c378e3e95cf1c,39,50),(0x360f11d44f72981ebd30,40,40),(0x62a150c279565cf7d8,40,43),(0x6b175a2b3b38b851c04,41,45),(0x29d3fc32cf3ec71dc7f,41,55),(0x187ca26e0a692a1fa4b,42,49),(0x1746d89d5a7320ea874,42,56),(0x3744ff284d43605355,43,43),(0x276a29ba178dfa3bf38,43,45),(0x49e0079fd250cec2119,43,50),(0x9bdbb07c9362b698c46,43,53),(0x490872a059c1c468fc9,43,56),(0x31c060829f149c192bff,44,47),(0xc6fb6a275564c6a48d3,44,54),(0x2103c8aac0453b13b635,46,47),(0x194d19550de87c6a2772,46,51),(0x35ea92cf8019804389a,47,47),(0xc92c023c2502813f36d,47,48),(0xcfb85d02e73eb4c67150,48,52),(0x17cacac257439e130a08,50,53),(0x118b7ee6d14b750dcc5,52,53),(0x3dac58bb18ef15025f51,52,54),(0x118b7ee6d14b750dcc5,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1241 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1241

namespace W113Vega13.C04.N1244
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1244
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1244.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3a11e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020704]⟩,⟨2,0x2d465,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020134020904]⟩,⟨2,57587,0x110011000211,[.raw 2 0x35f5ff5 21 0x1340219371e2c012b021d0a1c1618021602113c11]⟩,⟨2,34304,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013802]⟩,⟨2,87787,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013202]⟩,⟨2,14776,0x1001100111200,[.raw 2 0x1f5f57f 21 0x19371e2c012b021d0a1c1618021602113c11013402]⟩,⟨2,85220,0x110110001120,[.raw 2 0x35d7f5f 34 0x13002048d371931322e03f42c162b01290126142001d21c03b8191416141308fe19]⟩,⟨2,75435,0x1011010002111,[.raw 2 0x1d77fd5 10 0x1390131012d06012f02]⟩,⟨2,71737,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53905311422021b02160415020d140f012f02]⟩,⟨2,7813,0x1011010002110,[.raw 2 0x1d77fd7 10 0x139020131012f012d06]⟩,⟨2,16685,0x100101211000,[.raw 2 0x37ddd7f 19 0x12f02053905311422021b02160415020d140f]⟩,⟨2,0x1e9ad,0x100101112000,[.raw 2 0x37dd5ff 10 0x12f0201390131012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1244.length) := [(14707,0,0),(29951,0,1),(29647,0,2),(29190,0,3),(29450,0,4),(29786,0,5),(30022,0,6),(29584,0,7),(29929,0,8),(29785,0,9),(29820,0,10),(29102,0,11),(29106,0,12),(0x1a1a0a,0,34),(26066,0,43),(0x2e9f8,0,55),(14648,1,1),(30182,1,2),(30201,1,3),(29165,1,4),(29777,1,5),(29325,1,6),(29533,1,7),(29690,1,8),(29968,1,9),(29329,1,10),(30185,1,11),(30115,1,12),(14635,2,2),(29551,2,3),(30175,2,4),(29916,2,5),(29668,2,6),(30263,2,7),(29846,2,8),(29136,2,9),(30093,2,10),(28613,2,11),(29031,2,12),(14316,3,3),(29652,3,4),(29449,3,5),(30459,3,6),(29160,3,7),(29635,3,8),(29757,3,9),(29822,3,10),(29384,3,11),(29078,3,12),(0x2cb188,3,55),(14132,4,4),(29908,4,5),(29854,4,6),(28780,4,7),(30257,4,8),(31039,4,9),(29374,4,10),(30182,4,11),(29674,4,12),(14776,5,5),(30052,5,6),(29911,5,7),(29263,5,8),(28936,5,9),(29603,5,10),(29817,5,11),(29722,5,12),(14660,6,6),(30529,6,7),(29760,6,8),(29209,6,9),(29731,6,10),(29409,6,11),(29774,6,12),(14752,7,7),(29739,7,8),(29565,7,9),(29478,7,10),(29670,7,11),(29220,7,12),(0x458dd7,7,34),(0x113c29,7,46),(0xa292d,7,50),(14476,8,8),(29003,8,9),(29433,8,10),(30413,8,11),(30291,8,12),(14636,9,9),(29691,9,10),(30367,9,11),(30479,9,12),(14658,10,10),(30340,10,11),(30102,10,12),(14205,11,11),(28916,11,12),(10656,11,43),(14499,12,12),(17882,13,34),(0x2d8cf,13,46),(0x18a4c,23,34),(0x1e176,24,34),(78007,24,49),(0x56b41,25,34),(54894,25,45),(9656,28,43),(24229,28,48),(3498,29,34),(0x76a05,29,45),(0x24016,29,49),(0x4cac5,34,46),(0x2fb542,34,49),(0x42bec3,34,51),(0x153d16,34,52),(0x2fa224,34,57),(0x23e37c,35,35),(0x3e8b15,35,36),(0xdd899,35,53),(0x161d8d,35,55),(0x150a80,35,57),(0x1c20c3,36,40),(0x13f4bf,36,45),(0x24ee74,36,49),(0x3ff5dc,36,51),(0x2bc1dd,36,52),(0x653d9,36,56),(0x19c630,36,57),(0x23845,37,45),(50176,38,47),(0x5a3f9,40,48),(73139,40,55),(24134,42,45),(36,43,43),(63458,43,48),(55730,43,49),(14078,43,52),(82702,43,53),(37518,43,55),(5757,43,57),(0x5fcee,44,44),(0x189320,44,47),(0xad271,45,48),(0x514d9,45,50),(0xda30e,46,51),(0x124b6e,46,52),(0x188553,46,56),(0x5b328,46,57),(0x16c8a5,47,48),(0xf79ad,47,49),(0x53eb2,47,50),(0x27f12,47,52),(0x1cbb89,48,50),(0xf0f3f,48,57),(0x18ecf8,49,50),(92170,49,53),(0xc2246,49,55),(0x12bfb2,49,57),(0x187a6,50,50),(0x1a7f30,50,52),(0xd0625,50,56),(0xc9450,52,55),(71894,52,57),(0xb45d6,55,57),(0x43894,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(886,![20,-16,18,22,7,-9,-9,8,-25,-22,-16,40,35]),(326,![2,15,-22,2,40,-7,-10,19,-9,-23,12,-15,0]),(311,![12,-6,26,1,-21,21,25,34,-4,-40,-3,-21,-21]),(34623,![1,-3,-2,-1,1,3,3,0,-4,3,-1,-2,2]),(2846,![10,-19,-9,40,-7,21,-30,22,22,17,6,-14,4])]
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
theorem conclusion : AffineWireTree.Solves t1244 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1244

namespace W113Vega13.C04.N1245
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1245.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x28fad,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020704]⟩,⟨2,0x4ca23,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020134020904]⟩,⟨2,49608,0x110011000211,[.raw 2 0x35f5ff5 21 0x1340219371e2c012b021d0a1c1618021602113c11]⟩,⟨2,0x32695,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013202]⟩,⟨2,0x1b0f0,0x1211010001110,[.raw 2 0x1d77f57 10 0x1380137013006013902]⟩,⟨2,67863,0x110110001120,[.raw 2 0x35d7f5f 34 0x13002048d371931322e03f42c162b01290126142001d21c03b8191416141308fe19]⟩,⟨2,83468,0x200101110001,[.raw 2 0x3fdd5fd 10 0x1390201380137013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1245.length) := [(5147,0,0),(10159,0,1),(9363,0,2),(9818,0,3),(10733,0,4),(9398,0,5),(9450,0,6),(9472,0,7),(9790,0,8),(9864,0,9),(9475,0,10),(9461,0,11),(9681,0,12),(32518,0,43),(4806,1,1),(9148,1,2),(9905,1,3),(10448,1,4),(9853,1,5),(9397,1,6),(10093,1,7),(9947,1,8),(10059,1,9),(9594,1,10),(9736,1,11),(9644,1,12),(5088,2,2),(9923,2,3),(8884,2,4),(10417,2,5),(10093,2,6),(10175,2,7),(9675,2,8),(9407,2,9),(10440,2,10),(10156,2,11),(9880,2,12),(4934,3,3),(9733,3,4),(9930,3,5),(9494,3,6),(9976,3,7),(9843,3,8),(9541,3,9),(9929,3,10),(9715,3,11),(9411,3,12),(0x2b239d,3,36),(0x1dd41e,3,50),(0x188fd,3,55),(5709,4,4),(9131,4,5),(8965,4,6),(9651,4,7),(10007,4,8),(10221,4,9),(9146,4,10),(9218,4,11),(9356,4,12),(5209,5,5),(9313,5,6),(10494,5,7),(9761,5,8),(9277,5,9),(10076,5,10),(9952,5,11),(9111,5,12),(5591,6,6),(8756,6,7),(9436,6,8),(9856,6,9),(9878,6,10),(10070,6,11),(11025,6,12),(0x2b42e,6,45),(5379,7,7),(9992,7,8),(9442,7,9),(9929,7,10),(9645,7,11),(8607,7,12),(4908,8,8),(9877,8,9),(9557,8,10),(9753,8,11),(9601,8,12),(5190,9,9),(9255,9,10),(9535,9,11),(9991,9,12),(5013,10,10),(10116,10,11),(9856,10,12),(0xedd9e,10,34),(4896,11,11),(9744,11,12),(0x19ec42,11,50),(5400,12,12),(0x545dd,13,34),(10352,14,43),(298,24,43),(14666,24,47),(27065,25,34),(36016,25,35),(19281,25,40),(16007,27,43),(0x7e6a4,27,45),(0x2b78c,28,53),(0x55607,28,57),(49158,29,34),(7135,29,40),(91822,29,45),(49521,29,47),(3489,32,46),(39587,32,55),(17773,33,47),(48842,34,38),(15866,34,43),(0x244549,34,51),(1402,34,52),(0x1ff15,34,56),(0x2edd74,35,35),(0x62da83,35,36),(0x16ff04,35,46),(0x2b97b0,35,53),(0x148985,35,55),(0xb0957,35,57),(0x1c1949,36,40),(0x193e2d,36,45),(22294,38,46),(27983,38,47),(0x1e6d3,40,45),(0x6415d,40,48),(0x663e2,40,53),(0x3bae2,40,57),(212,43,43),(55945,43,48),(49524,43,49),(74152,43,53),(52195,43,55),(64124,43,57),(0x114a7c,44,47),(0x36680,44,48),(0x465c7,44,50),(0x51741,45,45),(54691,45,46),(0x83801,45,53),(0x8290b,45,55),(0x5248d,46,47),(0x70b41,46,48),(0x16c19b,46,51),(0xa5492,46,52),(0xd00ce,46,55),(0x1fe09f,46,56),(0x15f70f,47,48),(0x103aea,47,49),(0x175f56,47,51),(0x11dff5,47,52),(0xebc01,48,50),(0x4f652,48,55),(0xa3576,49,50),(0x264c5e,50,52),(0x37992,50,53),(0x3fe41,50,55),(0x8bee5,50,56),(0xbedde,51,57),(0x193c90,52,55),(0x1a756,55,55),(0x658bd,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(721,![25,-16,20,19,6,-9,-9,12,-23,-24,-22,40,31]),(33877,![0,3,1,-3,0,2,1,0,-3,-4,0,1,-3]),(934,![35,-6,13,16,17,-6,-6,-8,-17,-40,14,12,9]),(639,![26,-8,11,-13,-12,-9,11,-15,40,0,16,-13,-26]),(398,![18,18,-20,4,40,-1,-39,18,10,8,-14,-14,-29]),(635,![20,2,-29,-11,30,-38,26,-40,-1,26,-18,-9,35])]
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
theorem conclusion : AffineWireTree.Solves t1245 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1245

namespace W113Vega13.C04.N1246
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1246
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1246.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x262d0fd198e55134cf5f66,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013602]⟩,⟨2,0x886b3e3046fdb0828dcc8,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,0xdd25bb8775cae31c17e18,0x110011000211,[.raw 2 0x35f5ff5 21 0x1340219371e2c012b021d0a1c1618021602113c11]⟩,⟨2,0xc109be03eec098456f01c,0x2111011000011,[.raw 2 0x3575ff5 6 0x13602012c02]⟩,⟨2,0x7451c6729af4e07c738fc,0x110101000120,[.raw 2 0x35ddfdf 15 0x1938012b01261907012e0222020706]⟩,⟨2,0x3d6cfba10389bacc6e1f8,0x111001020011,[.raw 2 0x357dff5 8 0x13302012c020704]⟩,⟨2,0x419ddf191430a8d3b5412,0x110201000011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x4ae245affa9528962e5e2,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013502]⟩,⟨2,0xd7f94c8c033ae81511252,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013202]⟩,⟨2,0x509f712322673c6fb60e4,0x1001010110120,[.raw 2 0x1f775df 25 0xd2b0729012602ac230a1a78183c0d02c50f0138012d012c06]⟩,⟨2,0x11e21c057b44b30b022ea,0x110101001021,[.raw 2 0x35ddf7d 25 0x138012d012c060d2b0729012602ac230a1a78183c0d02c50f]⟩,⟨2,0xd550b32022a5a3e8aebc,0x1001001011021,[.raw 2 0x1f7dd7d 15 0x12e021938012b012632223207190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1246.length) := [(0x4f7e18b340ad8c0d11ea4c,13,35),(0xe48caafaeea8634a9208e,13,45),(0x1e070a4e43ed44f689efec,13,46),(0x14b1bd72d042dc87ba569a,13,51),(0x419346f89823ce591c14,14,32),(0x4fbdf6d996e630e967d66,14,45),(0x2f794b04a0b6ad5d44de,14,47),(0x29e7b265ab3b793081826a,14,52),(0x1d60e220df306ed7732f36,14,55),(0x2e7d8951d9cf8c992433c,15,15),(0x1644ea80be1fd07526680,16,22),(0x7e3f7d9b636f68dd347de,16,44),(0xfec31cbe72551c11526d8,16,49),(0x383fa5bdd776d9effaf1c,17,55),(0x226fdccb3e3de3a12dd828,18,35),(0xe83627e967d6d2391976a,18,44),(0x138923c041d3233a21b81a,18,45),(0xa8fdc9933202f57c03dd6,18,55),(0x99b2f8b1832454c2df6c8,19,35),(0x6e20d69cad67e97fe06c,20,40),(0x1d27286a54c37d28a1c3d8,21,45),(0x138418566cfd376b8d988,22,25),(0x1926bda8aa1f8c574bf854,22,31),(0x1e9d48dd0fb5a91c69050c,22,35),(0x617daa1373d4f9bc293ce,22,45),(0xa611fabc5b2ef2824aa10,22,52),(0x7b813928800de83b31744,23,28),(0x83b24abaf07f0a457c970,23,34),(0x11fc5cd1af4d1c16a0c1a0,23,56),(0x1b86e4fa70d1b690dcc534,24,24),(0x6e51bd09955a4ffc39cfc,24,29),(0x365daa873b4d3e1f8ea232,24,40),(0x9074cbc391c9b4e271b74,25,28),(0x64c163de508eb4b8386bc,25,34),(0x541ad03aaa0f53fd175dc,25,51),(0xdfe114bd9584e54dba924,26,35),(0x7579bfc1e23e00c1f7c12,26,45),(0x1acc09c9493729935eaafa,26,55),(0x17df3e0ca9ee08b1978b30,27,40),(0x4ea50f8068a5e3549df444,27,56),(0x38ac27f12fe7bf81fd02,28,41),(0x7fa8f5a0e887ba523ad4a,28,47),(0xdb7fbff645b3c5f55ed0,29,29),(0xa662364c801681f424c96,29,40),(0x148df0b7e0cd3286e675c,29,43),(0x65a6da196d8ebca90e10c,31,31),(0x1c8059ca04f15f5768dc7a,31,49),(0xbdfc36b2f2714e7836c3a,31,50),(0x916b52db9ca4bb2a75f2e,32,48),(0xa0041937276f3ad078cda,32,53),(0x20a9c1312d9faae32e3a52,32,55),(0x61249987cccbf8fd9d2a34,33,34),(0x20bd7830662e1225df0078,33,45),(0x5521bd3c9e28e2e9e6031c,33,47),(0x1b034be62c70c19cf03ce6,33,55),(0x1f1b47006b5aac58880c92,33,56),(0x1c37abbf4ad398703f832,34,41),(0x7b30a4af4cb81d7a48c0,35,38),(0x5422b73c2d506f72396a6,35,39),(0x4178a99bd602e36d72eb0,35,41),(0xa9b691a5d342225a9c912,35,42),(0x3396373a877412cce9b,38,43),(0x1e1aaa28267f3e0a372dc,38,45),(0x3f4e6fe5a0072f04ccd09,38,53),(0x96d154afc6fa6b941e4d2,38,56),(0x32c4a22b3b8d4ab6be283,39,45),(0xe881e089f9dc0906da7e,40,42),(0x223dac7a7251974c9a848,40,43),(0x4c93b49924d8ba82450e8,42,44),(0xe64c8e43e1a429c752a9,42,50),(0x12e611ec40c83d617ed9,43,43),(0x11a51ea5b28013afe9483,43,47),(0xd609c9dbc28c27fd1bfc2,43,53),(0x304e761a88f0ca86d5bd6,43,55),(0x45bb59ccad78454b4f983,43,56),(0x5b7d71483a660ab88e945,45,46),(0xea0541b24114c238e1346,46,55)]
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
theorem conclusion : AffineWireTree.Solves t1246 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1246

namespace W113Vega13.C04.N1249
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1249
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1249.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x8cc65ad18e038f1a516aa2,0x1000210101100,[.raw 2 0x1ff775f 24 0x133020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x24baff7e4625a9c2d98dae,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13302482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117]⟩,⟨2,0x156ad8b2b8068bf65d5510,0x1000200111100,[.raw 2 0x1fff55f 17 0x12c020f33052d0a23061d021b020d0a0d]⟩,⟨2,0x1946bfe98cf5d6726072a8,0x1001000112100,[.raw 2 0x1f7f5df 8 0x13502012d022404]⟩,⟨2,0x1abde017ffb24aa62d212,0x111001210011,[.raw 2 0x357ddf5 31 0x482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117013302]⟩,⟨2,0x48d95be7300118316709a,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0xa57a761fdb35a5327e4d4,0x1000100110201,[.raw 2 0x1fdf5fd 11 0x13102192d012b01261907]⟩,⟨2,0xfc1e369f55abd8ed4e0da,0x1001001110021,[.raw 2 0x1f7d5fd 26 0x193319314b2e192c012b012a19250196231e1d14197d15013002]⟩,⟨2,0x1e6b6bd9ad0bd3c5e52a6,0x111011200011,[.raw 2 0x3575ff5 17 0xf33052d1e23061d021b020d0a0d012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1249.length) := [(0x31dca963356f5df9569e8,0,39),(0x10c81a72da9c8035e6ad6,0,42),(0xdccde3883fad62bc82c1c,13,14),(0x22d5055760183c33af94c,13,53),(0x40d04a73ffbec90242460,14,14),(0x1340a3d1d94e72f96f6dac,14,31),(0x169550b5346524821ac6b4,14,32),(0x1bf8c6bd58f8ec1c17c8a,14,52),(0x60ad261b9c94078616408c,14,53),(0x68ec65f2508a38d2d0140,15,31),(0x15dc9b6e2b16393808b354,15,33),(0x28fcb3eef11b9d1628b4f4,15,46),(0x37b387f572ef4294555cc,16,31),(0x4e817d0f1ed5986f65c2d4,16,35),(0x27dc2171356e2b8ee9f61c,16,48),(0x2981e38306c5af46305f1a,16,49),(0x3d3ff83d3edd8e44d71fee,16,53),(0x13fd5cbe4bbbd6bf4f0320,17,35),(0x270c1f5d715ee979efeee8,18,31),(0xcbd83d7bded505449c51c,18,32),(0x200bc6ba75b037886d2ed6,18,49),(0x1feaee55829feb8ff99cfa,18,53),(0x20a8e170c0b98ccc2065ea,19,53),(0x1416ecd3ed4e024b5944c,20,28),(0xcb49ee26ae5b45b830994,20,32),(0xa40ea72c1352e97af3ae8,20,35),(0x1d0e089f7c229a5fac632,20,47),(0xb9f36a631a770f311c14,22,22),(0x2471b4b98b872d330181ec,22,31),(0x1cfe6e1ea82f0d1a9810ec,22,49),(0x3892019f6101f3ec842c0a,22,53),(0x35eb0e40785113ee43130,23,32),(0x1ca48711579cf82a878c8,23,43),(0x3e1150e122bd4e41f985a8,24,28),(0xbf0305e69f8c862bb7c0,24,32),(0x1249308f34b3a612b64d748,26,35),(0x4dc46beb9a55c34f4d71c0,26,46),(0x556984fec2b86292fd4622,26,51),(0x2869d81218c0a8fa7fa4ce,26,53),(0x3afe28da650e8e099312e,27,43),(0x4f4758b14d65a01c0b8f0,27,50),(0x12160ad5bc2b49ed11c4d0,27,51),(0xc3d028bfa6d8ea01ac4724,28,29),(0x2689ce465e29ebd4180062,28,40),(0x18913e215ef1029f97b6c,28,42),(0x6320b483e5551b940c929c,29,29),(0x4c63ccf34a0ea2485b8034,29,32),(0xf7a1486302410aa66fd86,29,40),(0x1b8d4e5b6deb87f9928fd8,29,43),(0xb256327ff6bb4cb5bc998,29,47),(0x2b3b948f6434ee3e748524,31,31),(0x9cc1c633e97f3e44d935c,31,32),(0x260d64e45a740188bd68,31,33),(0xd5c1f4eba6ca97d0e8eac,32,33),(0x169d3d2128603d0c4ba3a,32,39),(0x1bd5ce2e80c368ebe297ae,32,46),(0x23420f3a4ff713d25b681b4,33,35),(0x2a258549e42f41d3c72184,33,46),(0x1698727d42927d050f190,33,47),(0xa972d4b1bc315d0db7c7b2,33,51),(0xd9ef2d48871805b195872,33,53),(0x789d65bdc7c1dee526098,34,42),(0x2b783a62f3e3cc85da360c,35,38),(0x3e5a1cc9cbefa87e338e0,35,39),(0x313ec852e6db0f24525fa0,35,41),(0xba284f8aa7e2f7a0570d2,35,42),(0x96db51d5e55b7cbe1a52,37,43),(0x21c9cf65dbea7656e431db,38,51),(0x51476881973e9e9eed94,39,43),(0xb08e89491382aef7b8e45,39,45),(0x1d6c5e0d6acc48fdc04a,39,47),(0x9e26255da812dfedee5b4,39,53),(0x2d16e3a55319bd21cdd1c,40,40),(0x36cd3289cdf0518c6ecc4,40,43),(0x915816f486acf17c97162,41,45),(0x1d503615ad75e13943b871,41,51),(0x7471f6ec5e38c0e5cacfe,41,53),(0x1e3f46aa314eb6370ed2,42,43),(0x1d2d70c701bc6ef467f1d,42,45),(0x6223d4f250134b2a5034,43,45),(0x4e2275faf3510afbb631,43,50),(0x1c9016bb220849a517eb5b,43,51)]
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
theorem conclusion : AffineWireTree.Solves t1249 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1249

namespace W113Vega13.C04.N1251
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1251
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1251.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1d30f8d4103bff40f3c194,0x2000110101100,[.raw 2 0x3fd775f 26 0x133027d3632317d2e022b012a012619253223141d500d01af15]⟩,⟨2,0x2db2f42c6e3b593803372,0x1000200111100,[.raw 2 0x1fff55f 25 0x12c020a350f330f2d05250a220a1d041b02190218020e2315]⟩,⟨2,0xa0123709152b9d8c99630,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13302482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117]⟩,⟨2,0x7ff22fc85edad3fc695e0,0x1000100211100,[.raw 2 0x1fdfd5f 23 0x12c02053605350a2d05251e230a22021d041b04191913]⟩,⟨2,0x15c872b8c52255dece660,0x1001200111100,[.raw 2 0x1f7f55f 27 0x323619341931322e052c012b19250c1d1618021602115517013502]⟩,⟨2,0x2028c4c8230d8838758dea,0x110100201100,[.raw 2 0x35dff5f 24 0x1360203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x57fca1b24cb09fe78541c,0x1001010112100,[.raw 2 0x1f775df 10 0x1340201360135012e06]⟩,⟨2,0x7ef9b2f635e42d9c352c2,0x1001010211100,[.raw 2 0x1f77d5f 35 0x1340204a6360293354b31322f01c82e032b022a012919251e1d781914151e0d02c51b]⟩,⟨2,0x71f85d4af1483cc9e5f40,0x1110210000110,[.raw 2 0x15f7fd7 21 0x2d366433022b161d0210020f020e260d3711012802]⟩,⟨2,0x8bcf51ab9cc81d43b4f0,0x110111000120,[.raw 2 0x35d5fdf 13 0x1935012b01261907012e022204]⟩,⟨2,0xdeb4ae80c4b2dbf27b06c,0x110200101100,[.raw 2 0x35ff75f 32 0x136020390331931192e122b02290127141f01aa1d141801b41701b40d03db17]⟩,⟨2,0x2257ed2913d47b837b526,0x110101001021,[.raw 2 0x35ddf7d 15 0x1360135012e061934012b01291907]⟩,⟨2,0xffce2e98c44239325d9a,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013302]⟩,⟨2,0x24e3e17bb7d3f33aefa8c,0x111001210011,[.raw 2 0x357ddf5 31 0x482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117013302]⟩,⟨2,0xc341a2c9892a6621ad79e,0x1001211010011,[.raw 2 0x1f75df5 32 0x390331931192e122b02290127141f01aa1d141801b41701b40d03db17013602]⟩,⟨2,0x2193a3a9c8b0ada9a710c,0x1001201010011,[.raw 2 0x1f7ddf5 35 0x293334b3101c82e032b012902261925018c1d1e19140e0a0d02931701360135013406]⟩,⟨2,0x2b915f09dbdb2fe0a273c,0x1000100110201,[.raw 2 0x1fdf5fd 11 0x13102192d012b01261907]⟩,⟨2,0x110c81f1113dfc42aad84,0x1201111001,[.raw 2 0x3f7d57d 21 0x128022d366433022b161d0210020f020e260d3711]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1251.length) := [(0x283e82a3ad3a114c7b619c,13,14),(0x8ba91c00cdf94fa017814,13,22),(0x1afbd2043a6b6a8d635490,13,46),(0xbaf4def6e706d98747584,14,14),(0xf5023b79a43d56cd8cbc4,14,15),(0x10137a9693f8bd3abd494,14,16),(0x45f7b6d24d992584ce0ac,14,25),(0x9241ff26b6846251ac934,14,26),(0x20f7dc6cabc42ff85e5fc,14,30),(0x4b3efe0dad661b0502ac,14,32),(0xf8491556c38254aad474,15,22),(0x6ce815a1f8acec82c0c6c,15,46),(0x27a162c72a3803eb0902ce,15,54),(0x518b0f542fd7f18cb12a4,16,31),(0x9b2dad563a3174eac4c88,17,46),(0xb7585f75a548e8118d690,18,33),(0x16eeb8610557fd92bcdc,20,43),(0xc1f918abc8bdd22575faa,21,40),(0x38c09e50883e449daaa6,21,43),(0x3e124555b0e0952ab51d0,22,24),(0xf56aa4cb56297d3c42860,22,31),(0x2c7533f9d42ae82502b8,22,43),(0x1f057557d3db516568e26c,23,25),(0x1ba9892b3573fb0ad612d0,23,40),(0x13f0dc7e0a3f2ec91fff4,23,43),(0xe9ca8e8dfe72f38c56c8,24,25),(0xd181cd469e5827edb6a8,25,27),(0xaa2366a20f2504cbb26a8,25,40),(0x2a5cd81815e5f17c343f6,25,43),(0x4350700419d4a196e882c,26,26),(0x533f106e1f8cd34286abbe,26,46),(0xddd6690ab19efd99df4de,26,49),(0x22b7622458e26d4e91623c,26,51),(0x227f11a6ccd406b8d1a4a2,27,40),(0x166e71cbd6c8d8e7b852,27,43),(0x9b2dad563a3174eac4c88,27,47),(0x1b170b4614a5f220b34d54,27,54),(0x576f7b8184b57b63c335c,28,29),(0x48edefc3ca48a1c60a324,29,29),(0x3358ec7514934bee5f9f4,29,32),(0xaace8ffde60d8c10582e,29,40),(0x2d4fdd57fad2bb2b120,30,43),(0xbccc043a9b8660e9e561c,30,46),(0xd7909e461f0b7e4d64cc4,31,31),(0xe45cdc35b3c6c3ff8e44,31,43),(0x59e774526e050c6130758,31,54),(0x78017a01900eb3b9e7698,32,33),(0x1ffe8018c3da11ca1f0b0e,32,46),(0xac48a5e3a6eaa22ff8520,32,49),(0x1bd62bc0a39b721f7ec30,33,35),(0x14bfbe800a1e76702427ce,33,46),(0x3870c51403f60f19dee91a,33,54),(0x233827df6ab07efffc63d,38,40),(0x317ea749a5e7617496c1d,38,45),(0xede4f13ee304067f461c,38,46),(0x43686628f11a961c5ff11,38,51),(0x814d5d80ce894a2fd3cbf,38,54),(0x38dedf3fbb7468435844,39,43),(0x9a3e2cb0ce8a78b3c874,39,45),(0x16c71228ef14334021dab,39,52),(0x6c157d35063361c6c6e2c,40,42),(0x13a7b9783266b8acd729,41,43),(0x30ae5a2d5f29bf4fab86c,41,45),(0x13d85239404b0d8096b91,41,46),(0x31f137b0360b70624cf49,41,51),(0x3a078afeb2b2f6c95c823,41,52),(0x6794d76191ad8a4d399e,42,43),(0x32e3082b2488117006154,42,51),(0xf258f619de451c827cec,42,52),(0x1a33e6825f8955e8f344d,43,53)]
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
theorem conclusion : AffineWireTree.Solves t1251 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1251

namespace W113Vega13.C04.N1253
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1253
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1253.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xc5b5e8995769e2c115474,0x1000200111100,[.raw 2 0x1fff55f 25 0x12c020a350f330f2d05250a220a1d041b02190218020e2315]⟩,⟨2,0xf9460acfe2e62c7c1d4c,0x1000100211100,[.raw 2 0x1fdfd5f 23 0x12c02053505330a2d052528230a22041d041b02191913]⟩,⟨2,0x4e80d0cc683453544d6ba,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13302482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x1e653806321eee09ba3fd8,0x1000210101100,[.raw 2 0x1ff775f 24 0x133020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0xb0bcd50135d153dd5ca90,0x1011010200110,[.raw 2 0x1d77fd7 13 0x1937012b012a1907012f020004]⟩,⟨2,0xbc1ce1094b82803a6b6ec,0x100101211000,[.raw 2 0x37ddd7f 23 0x12f0219371931012b012a32220a1b14160a150a0d6413]⟩,⟨2,0x7b6d78de27737d3843054,0x1001020111100,[.raw 2 0x1f7f55f 6 0x13402013502]⟩,⟨2,0x1c80ce9f25384149d2c1a,0x1011210000111,[.raw 2 0x1d77fd5 29 0x1e37053646330a310530012b021f201d02180616100e28002d19012f02]⟩,⟨2,0x13211a74ea9ba47ec474,0x1011210000110,[.raw 2 0x1d77fd7 25 0x2d375f330532022b281d02180214140e020d3713012f020004]⟩,⟨2,0x236497947259d610f4fa4,0x1000100110102,[.raw 2 0x1fdf5df 6 0x13102012d02]⟩,⟨2,0x1e4ef7618f8e23ee97ad6,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1253.length) := [(0x2234806e5b7614aa3d70f4,0,16),(0x2540db74806a03defded78,11,18),(0x208a5a4ec22ac0bb0d360,13,14),(0x5eb7af66720276e30ccc4,13,32),(0x43c4a20fbad46a4022698,14,14),(0x1a9eae37420c3d0e4fde8,14,16),(0xb1d77990f1646f84f13a0,14,31),(0x193aa22f995f69c9b759c,14,33),(0x63ce4375edbd65284ca8,14,35),(0x104f19b7fb8b01d3a89c88,14,46),(0x159a6da96acac02924e2a4,14,47),(0x138f705b0c28d75165024,15,15),(0xd700d69ac86e0f8ac584,15,35),(0x2586a54ba04d8e356b97b8,15,44),(0x10f3e6b0a69c21268e768e,15,46),(0x1a69b48ba0c93bf3c8426,16,43),(0x16622109657c4b9844963a,16,45),(0x1b9bebb4a236ad8ac066a2,16,52),(0x1522fdc0f85f9156551cc6,17,47),(0x9d78a4b6cb961384ee6a4,18,46),(0x14fab5351fe1f8d1e43570,18,47),(0x1b02e27541f4bfd45e0c6e,18,49),(0xd61c07ef560f5d4c1010a,18,52),(0xabc8060fbce688cbb411e,20,55),(0xad81ea9200d3bc02431e,21,43),(0x9c0aa7c3ace9035873e2a,21,49),(0x4361709e5d2e8bf7e023c,22,22),(0x6e401c017962f4d52716,22,43),(0x5605587bd69879b20cb3c,22,45),(0x8c8e36ed37ba0b7301018,22,48),(0x257e3344f8333c6e763198,22,49),(0x20022e393595f7c43ff7c6,22,55),(0xe627fe4287c4b88a08e24,24,34),(0x5e7b7a3bb8b8d2b70711c,24,35),(0x709fb35f2d8e7c79c1ffa,24,47),(0x91473efa056aad6159e08,25,49),(0x2eeda4bce90c88e8b84784,26,35),(0x1d5015404b94d04d369b04,26,45),(0x32bb5495e544116c04fe46,26,51),(0xbb1162b549d2030e4878,27,28),(0xbb63f43f045016d50e018,27,29),(0xdb1ee27660531f82cf014,27,34),(0x62530f50666e0b02a0d38,27,40),(0x40af4415446d7ac733418,27,45),(0x16a12784093ae358b1e396,27,51),(0x5d2d10ae80a4535f0567e,27,53),(0x43b6671880cb77f433b454,28,29),(0x23ee5758879707a15cfa56,28,53),(0x8b25cb0c6e8948ca2484a,29,43),(0xedba5c433a385347e9818,29,55),(0x5db1963f0fc34348df320,31,32),(0x8c8e36ed37ba0b7301018,31,48),(0x70e053a26117000b1ec60,32,48),(0xaabbb0140bd68c6c588ee,32,50),(0x101feb73f5d6ed2308bd28,32,51),(0x6bace27d8b329826ebe8cc,33,35),(0x167c9b1d9247523ef3e624,33,44),(0x4d00391d3f02704932d54,33,48),(0x33e952c036cf29fada44b8,33,51),(0xb308c0174f7d2a143c908,35,38),(0x202d08a90f649e2ec94c0,35,41),(0x51ef0846d323927d8f62e,35,42),(0xf45e11beafcf3724557,38,47),(0x37e49b9322725abab9dc6,38,51),(0xd47fa25b36c6f75bfb43,38,53),(0x34c973b6b55c11442906,39,49),(0x130a50d39faed23d617638,40,40),(0x2bfcb6cfa78f382d800a,41,43),(0x197512fdb42fa19b0b1ed,41,51),(0xf48e872a8b64a080b162,41,52),(0x44978f835df26a2dd36cc,41,55),(0x2181d7384f0f57ea3037,42,43),(0x6556875fe4d95d1d36e03,42,51),(0x8e18bedb3782086bf36,43,43),(0xad1bd2f609a51ccc74bb,43,44),(0x34017486d152317265c14,43,46),(0xfaed08486917b6b7ea47,43,49),(0x32742f9fef93411813360,43,50),(0x1450e4757ec0d8be7ed4d,43,55),(0xfb3680270178c87373d4a,46,46),(0x3955d722d72016b87cf200,46,52)]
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
theorem conclusion : AffineWireTree.Solves t1253 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1253

namespace W113Vega13.C04.N1255
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1255
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1255.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x187386e061c29eef18659c9a,0x1000210101100,[.raw 2 0x1ff775f 24 0x133020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x386f956c61dab9981132a20,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13302482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x5edbc7964be2b16da2e869c,0x1000200111100,[.raw 2 0x1fff55f 23 0x12c02053514330f2d05250a220a1d061b0219020d2313]⟩,⟨2,0x2578c86cf362410a7f392c6,0x1000100211100,[.raw 2 0x1fdfd5f 23 0x12c02053505330a2d052528230a22041d041b02191913]⟩,⟨2,0x16f80838c92d42b2574399e,0x10100121100,[.raw 2 0x3ddf75f 8 0x138020136020b04]⟩,⟨2,0x2863b483ba6dc3beba64fe,0x110100121100,[.raw 2 0x35df75f 8 0x138020b04013602]⟩,⟨2,0x50db452ed784dc63b3fb38e,0x1011010200111,[.raw 2 0x1d77fd5 21 0x538053605331422021d02160215040e0f11012f02]⟩,⟨2,0x7cab8840338d717a68c11f0,0x100101211000,[.raw 2 0x37ddd7f 21 0x12f020538053605331422021d02160215040e0f11]⟩,⟨2,0x29f005a425c603a3b97ad04,0x1001010111200,[.raw 2 0x1f7757f 8 0x134020137020a04]⟩,⟨2,0x25961fc500ee9a5bd22a67c,0x1101011020011,[.raw 2 0x1775ff5 8 0x136020b04013802]⟩,⟨2,0x4a0db8b7525109cee6454e6,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0x65b37dd5e1ea3378606186,0x1000100110201,[.raw 2 0x1fdf5fd 11 0x13102192d012b01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1255.length) := [(0x11b7670553fad1c4178e872c,0,16),(0x881a047d8fad8133bfd07c,11,18),(0x8faf6dcbfdd3f8d9b2ec48,13,22),(0x20bbc1c302b2e563f7d24770,13,35),(0x2786b35d9b75df5d840c184,14,16),(0x140b9a48b7edf7ede81db84,14,31),(0xac401b5015cd3ce5ef88ac,14,32),(0xd29c2e4961fc0da267e796c,14,46),(0x28ce2815b4fef276b1c72b0,14,47),(0x1ad6bd014f86807784efe744,15,44),(0xb2cd3eddd141266c3cec2ce,15,45),(0x1543eea69ef64c3d04ece08,15,46),(0x38ea35995135204a7f6dda,16,43),(0x9e9da38e96f56e8f2c1ee36,16,45),(0xe78c5f3dd1248f2105c9cae,16,52),(0xadb8108048f07fdc6e341e8,17,47),(0x3a732097e5c7927e5a601ac,17,55),(0x26a57b941ce409ee14ff62,18,43),(0x10dff88d16bfb935383e134,18,46),(0x10d23082d016895d6d32ca8c,18,47),(0xc5457d44deccfddc88813fe,18,52),(0x1ba047e5d9869aef9b52818,18,55),(0xa6bd2c2a6556f5b22adbe18,19,35),(0xd1a9bb1d704442cf3684c,19,43),(0xf03328a26ad871e3006a630,20,35),(0xa78802647bf7bdfd818ce,20,43),(0x72ec9d03ba3d833ccb4e0ec,20,56),(0x26c7c88a58066db1fecc336,21,49),(0x962813eb038a32c778b3700,22,22),(0x2408bd36577303bf4de6b04,22,26),(0xffd8dba0666ddb6b8ac1f98,22,49),(0x19122e00d68b531240c2f98c,23,35),(0x156912243fae206fc9e51e,23,49),(0x4bb6fe759214e6827954f88,24,25),(0x77fbf4621d6044a2e52e0bc,24,34),(0xb40142804edf6de148dc1b6,24,40),(0x151fe3fb54ff587e2a960a,24,43),(0xa1cb4fcda608f2d2cda862,24,47),(0x36f2ad6cd87c8eb888d0828,25,49),(0x12d181d0988e4de0407ce4a0,26,34),(0x6121540a29c79f6683e564,26,45),(0xc5363f95efcb1eb13c2056a,26,46),(0x1718edf02d44e2cd6a9a1f24,26,51),(0x31518e8febece28b0fe929a,27,40),(0x1317a8ccc51ffa000f7f8bac,27,45),(0x2caa0bc8aeac75999e12666,27,51),(0x7635de2ef3a4dce02c69efc,27,56),(0x2164bdf29e2c7e3755bbac04,28,29),(0x616ac864cbb9386ad2fbc36,28,48),(0xa7555e0c3afc620a2311c8c,29,29),(0x1045be0c567b811dc811b24c,29,40),(0x39547560c93d7a67f97f95e,29,43),(0xb06ac5fbcacf6c3d5d243d2,29,56),(0x9d4ac8cf1125b1fb4717a7e,30,55),(0x3efd8d753b36ba810c6060,31,31),(0x5ea360c0ad64848dbc9499a,31,45),(0xc5e5e0f3e67dd2dd275160,31,48),(0x468fb19c828aa9d345dbbf84,33,35),(0x23c4d2b9aa622bd808951400,33,44),(0x79d7bb363f43da669ee9ed0,33,45),(0x3325aa813ea97a391056074,33,48),(0x150d02fd8191f5f66dfd2962,33,51),(0x18e0df47bfcc5a4f72fbb1c,34,41),(0x4d2a5d613f04c59d138c2b8,35,38),(0xc9c595cf20b1242f663360,35,39),(0x3daafebe65d3c3a7a0f0092,35,41),(0x38e66e8ac7675e37d4d9dbc,38,51),(0xc225ba8f942c094563fa2,39,43),(0x245edecc044e13b52ecd76d,39,52),(0x8beceb26c2c2339dd7311b,39,55),(0x114818c8868817363e3955,41,43),(0x2fe3557aca37852ece0cc80,41,51),(0xd74ba8e7216eb16233eaad,41,52),(0x14dfd39802467e5f0c5d579,42,51),(0x23b1cc8e85ab918e7191319,42,55),(0x33b8c9e03edcc8e7c2a79a7,42,56),(0x9631157caacfe8875e47b1,43,51),(0x3529d4a08d67be988c50314,48,48),(0x228fb48d08ab370b2112191,49,49),(0x129711e664e0553abe6adea9,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1255 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1255

namespace W113Vega13.C04.N1256
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1256.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x295f309b6a0d63ed6,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020138020a04]⟩,⟨2,0xae7a752731b2e80e,0x1000210101100,[.raw 2 0x1ff775f 24 0x133020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0xca38ec6d3e6db320,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013302]⟩,⟨2,0x47d1000b27fcfc6,0x1001020111100,[.raw 2 0x1f7f55f 6 0x13402013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1256.length) := [(0x12c1ecd0ca358f5c,0,39),(0xcfbc0ba1ed4e03a,3,39),(0x545e0bd21bdf76490,4,34),(0x8f963746d0c217052,4,47),(0x76d64a448fb59800,9,43),(0x7ca2f486dea89124,9,52),(0x1f92d8a1bc8c60390,13,35),(0x59314e5427e0932b2,13,45),(0x35facffe5020432f0,14,35),(0x2565f0d02be0bca4,14,43),(0x62be8e12c72ae368,14,45),(0xc8911922e0e626e0,14,46),(0xdb5d291ce61446b8,14,55),(0x197d50f67cec70020,17,35),(0x12751a9de5edf9764,18,46),(0x15e5dbc55f4e27fc0,20,35),(0x487ac4df65c57278,21,28),(0x1427c2f80fb30f1a4,21,51),(0x115be5c9f72c0fc2c,22,28),(0x31c1e6485bae424c4,22,35),(0xc3740ae071213ba,22,43),(0x10997537ffd53734e,22,55),(0x152e6d6eca6469f34,23,51),(0x1769dc7ac89b3a0ac,24,28),(0x2f165133ebf9e6a0a,24,51),(0x55d5a0299f1778e,25,45),(0x45c4cbf23dca8c3a4,26,35),(0xd27ffc546c4bfa86,26,46),(0xb050e094c815de0e,26,51),(0x4ec62729a72e7d24,27,28),(0x26657c9584d65cb4,27,45),(0xec3bb804d402277c,28,31),(0x9b01857e05a624e4,28,32),(0xc17b352c7256930,28,33),(0x4604a4865253710,28,43),(0x8f5969849d18839a,28,52),(0x1c0d447ab9d6c300,28,54),(0x102de8202b0b4d90,29,32),(0x6a866afd6f33b2dda,29,40),(0x72f6d536717fdd02,29,43),(0x1ce401c8d3cd01cfe,29,44),(0xbf9574a46bb33880,29,47),(0x21609ba9e3b9f71de,29,48),(0x291c543512b8d82fe,29,49),(0x4af478336cc36ef80,29,52),(0x1c858d5248866f8b0,31,45),(0x69c06cc31d368e82,31,46),(0x42bf09f8c8897bfd8,31,51),(0x159f46d49ef1e9e16,32,46),(0x4493d3bff00ee6e00,32,50),(0x4618826cbc8516c8a,32,55),(0x260632bede81e7888,32,56),(0x5afbcf79c47e6cec0,33,34),(0x68653765ffe3ebac,33,35),(0x17a874916249bda3a,33,46),(0xea333f0aff017950,33,51),(0x30628ccaf701489d0,34,40),(0x70f71edf6901b944e,34,47),(0x21f13e256ac190c52,34,48),(0x4066706e5103c40a2,34,49),(0x11d815d84846316a8,34,53),(0x500e48c1dbd57ca8,35,38),(0x175c5649cd9ebb36,35,39),(0x402ce58183e240b8,35,41),(0x37c2560b57c48cee,35,43),(0x27dd907275351d44a,37,44),(0xef07df5a3600fbb,39,45),(0x58948e09d5bfb84b,40,40),(0x77f9f893591b097,40,43),(0x29b83bf5a90fda4c8,40,47),(0x4af910044dd433f2,42,45),(0xf891e8bf44ae7a,43,43),(0x3b187f4de2934f6a,43,45),(0x18d0b00e23d72b87,43,46),(0x132969b6988eda4cf,43,51),(0x5d830302d6b8fb84a,44,50),(0x52c3829ba059708bd,44,53),(0x19d84a27dcbe6e966,45,46),(0x1af5e7228c3e0674,46,46),(0x4ecda6a3c8cb916d1,46,52),(0x26efd83ba9f8d29d4,47,47),(0x1f616f10b361ed51b,47,48),(0x432b61160bc23ca9c,49,50),(0x8329c8e91685c0fd,49,55),(0x89b8741045a1d9c8a,49,56),(0x13c481943bf4e6663a,51,52),(0x2a5fa41d76eb5df86,52,56),(0x28fccd0559c3766f,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1256 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1256

namespace W113Vega13.C04.N1257
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1257
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1257.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x51f466ce2e4ba17a94,0x1000200111100,[.raw 2 0x1fff55f 25 0x12c0219340f2d05250a22021d061b02190818020d0a072315]⟩,⟨2,0x22f62ad988bf3add3c,0x1001200111100,[.raw 2 0x1f7f55f 10 0x12c0209040134020704]⟩,⟨2,0x1d367e1bdc269bf934,0x1000210101100,[.raw 2 0x1ff775f 24 0x133020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x4ed10a47476d19714,0x1001210101100,[.raw 2 0x1f7775f 10 0x1330209040134020404]⟩,⟨2,0x180f0d602ef4accb84,0x1001010111120,[.raw 2 0x1f7755f 23 0x1962f062b0126141a321832160a143c0d01af11013402]⟩,⟨2,0xc3dc8259384dce5e8,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013402]⟩,⟨2,0xdede49d1198ee15fc,0x111211000011,[.raw 2 0x3575ff5 25 0x19340f2d05250a22021d061b02190818020d0a072315012c02]⟩,⟨2,0x3b8d1242044d4d92c,0x111201000011,[.raw 2 0x357dff5 10 0x134020904012c020704]⟩,⟨2,0x18b720419030ed1fb0,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1257.length) := [(0x35a294500842e96af7c,0,52),(0x31450898a644fcb85e8,4,34),(0x15d42d89fabdb1f7ac0,9,24),(0x1fe14cbd2b2e8fbdd0,9,43),(0xe4d3c1d673a74f8488,10,51),(0x8d56c96ebb0af82c8,11,32),(0x4f48e890d530b805bc,11,44),(0xb3584e227d2b61234c,11,46),(0x1b099e0abf647ee140,13,28),(0x199d99bb0bc0cad6b8,13,34),(0x298b7a5975c831a828,13,35),(0x64c74f65c819378792,13,44),(0x24028ae297da8cfe00,13,47),(0x2d9c18269d6db084bc,13,51),(0x2b0ac51fb1f16608b0,14,14),(0x72b0c87f3a55f4768,14,22),(0x237ac51545083e2bf8,14,28),(0x9573bf9244f527f48,14,32),(0x21cbe5dab607e8c4a0,14,35),(0x257582c57200f8b20,14,43),(0xa64ffb257d7cf3c0f8,14,44),(0x5491e4a082a36a8600,14,46),(0x588a73326cb962b3cc,14,51),(0x14bc50989e169e3a086,15,44),(0xfa03fabd3020efb80,16,45),(0xb0f203f023a8887fd0,17,35),(0xca321d60d9a7bb1d8,18,32),(0xc1bf3edc1f3463b268,18,35),(0x1c06fd797927d38044,18,49),(0xf10e68950b4eda7364,20,35),(0x5dbd2cd12e1dfa7c24,21,35),(0x171796d8552afc4,22,38),(0x17da4c20ea0d5f7e30,22,51),(0x5483be7bba1addb42c,23,35),(0x42593800629f7e7d74,23,45),(0x1632f770b7579dd658,24,25),(0x31baee028cfd8b788,24,37),(0x189b3b46380ba50a8,24,39),(0x70b4b99f7b7aca1614,24,40),(0x24028ae297da8cfe00,24,47),(0xf38024231567deabc4,24,51),(0xf158cfb328a6ded7fc,24,52),(0x1172c2cd2d1efbc9454,26,35),(0x24a334603c4e1b9f4,27,40),(0xb42b5d48665ae100,27,43),(0xde5f9d9b7bf96d028,28,32),(0x187adb9ce0e4e6398,28,43),(0x10f71e895a2abf13d0,28,49),(0x3a320302a63d6e2648,29,29),(0x2d6595302cb0944d48,29,35),(0xaff6b806e473f6765c,29,40),(0x7375f239a9d6ed4,29,47),(0x1084c01e632126cd438,31,45),(0x69bcce3300e6f86290,31,51),(0x6afbb04518b940e10,32,34),(0x146eeef1bca14ade6a0,32,51),(0x16eb6ddf9e70034e2bc,32,52),(0x160b58919882f562950,33,35),(0x3470882668c2f31b54,33,45),(0x81ce4232eeb3c078,34,43),(0xa8027962d8a6c1ea48,34,49),(0x16affeac13bd8853fa,35,38),(0x5c490e9b069b52f8a,35,41),(0xa23bb495b56c185c,37,43),(0x7a7f650dfe5b14,38,43),(0xec61634d1117d8d20,38,44),(0x100b1c15ad5069010,38,46),(0x23a44892b4415724a,39,49),(0x26d5553af7d5cd07a4,40,40),(0x194573d944d5cdec16,41,45),(0x32eb84323b32aa36,43,45),(0x1210427a43f6866c12,43,51),(0x280bfe7d4d573d2d8c,43,52),(0xb0638ba528f70e1bd5,44,45),(0x43198b939ac002a9cb7,44,46),(0x2b49b77e29db3e81a4,45,49),(0x2ccd0e51b2c9937e4a,45,50),(0x32d6d1d646bfe38a02,46,46),(0x59ac27113e95b091a6,47,48),(0x139aad618fb21fd0fc,47,49),(0x24b85116573eae921de,49,51),(0x1551fa01f26895cffe6,49,52)]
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
theorem conclusion : AffineWireTree.Solves t1257 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1257

namespace W113Vega13.C04.N1261
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1261
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1261.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x16c113c4ccd14c7695692ca,0x1002100111000,[.raw 2 0x1fdf57f 17 0x135020a33052d0a23041b040e020d0f0d]⟩,⟨2,0x2fcbb7f7b9a526312f74ed8,0x100111200,[.raw 2 0x3fdf57f 27 0x13302012a0329012703261e210a1f1e1a0a160a1201880e02d415]⟩,⟨2,0x28de6ec49a7d4e2854fa2b8,0x200111100,[.raw 2 0x3fff55f 27 0x133027d351930322d012a0429019624141f0a1d0a17460e01af15]⟩,⟨2,0x2003efe8572cceca74b21dc,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x13502053314242823021f041b020e020d0f0f]⟩,⟨2,0x156eaca9238cb48091dc88e,0x110110001120,[.raw 2 0x35d7f5f 31 0x1300219353231192f642e022b012a01291925019623141d14190a1501af19]⟩,⟨2,0xc290f95aed68809daf6646,0x1101001020011,[.raw 2 0x177dff5 12 0x132020c040133020a020706]⟩,⟨2,0xa3f5045fe5b0bc8a2c1e26,0x110201000111,[.raw 2 0x35fdfd5 13 0x1934012b012a19070135020704]⟩,⟨2,0x18cce9096233098fccea042,0x110101021001,[.raw 2 0x35ddf7d 23 0x134020d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x506f76e387e512b175be8,0x110211000111,[.raw 2 0x35f5fd5 19 0x53314240a23021f041b020e020d0f0f013502]⟩,⟨2,0x2160865ef10b63e2bb93b6,0x112011000111,[.raw 2 0x35f5fd5 17 0xa33052d0a23041b040e020d0f0d013502]⟩,⟨2,0x9fa45e02447131a40c4678,0x101001020011,[.raw 2 0x377dff5 10 0x13202012c020a020706]⟩,⟨2,0xb5f4fb92aaaedd4a3d3816,0x110201011001,[.raw 2 0x35fdd7d 13 0x134021935012b012a32071909]⟩,⟨2,0x8a6c326b1a2a7e22ab6048,0x1001001110021,[.raw 2 0x1f7d5fd 31 0x19353231192f642e022b012a01291925019623141d14190a1501af19013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1261.length) := [(0x5dac574712bdd3783f7982,10,42),(0x1c8de73f737de819c842590,13,18),(0x10ba597b17b5a3247681114,13,22),(0xdf9caf2f560b51444b8708,13,25),(0xc446833257dac4bac09a,13,42),(0x37cb9971584d48b99359bc,13,45),(0x30c77914136cdb13bdd96a,14,39),(0x5cdbdf1bcfa9836dfdfdac,14,42),(0x7d3861f17bff021c0d9164,15,22),(0x4ff221267b0e5a4b605f0,15,23),(0x8151963220ae22d6b3343c,15,31),(0x18d3cdc3332070d472c66,15,47),(0x15a994eaaad7eff9d6fe9f8,16,16),(0x146b1d8fcab1a638afc79c0,16,18),(0xda9fb615a231cb085b43a0,16,22),(0x222672203a68eff77246bfe,16,46),(0x44bb6eeddd433555b5a9174,16,52),(0x83292220f28150abee5d464,17,35),(0x17905fd3c6ca857691d1e8,18,43),(0x3d5b09174d85a7283039388,19,34),(0x1ceeb0e5092182b631b730,21,27),(0x2db0f3c7442bf1abce3532,21,42),(0x2ff337c8cabe8325f08ce24,21,45),(0x162a2e6351680bf79cd2480,23,34),(0x12ec4f9063bd32897ea7dc,23,41),(0x8248da5e7cb3e1b9c5bbd6,23,48),(0x210f959cbdb5369b151e124,23,51),(0x7ab6c241e4fbc6415a884,24,25),(0x15531c0d4144fabb56fbd0,24,39),(0x2f323bb293f6d1955304f44,24,47),(0x57a73da1d830026117585a0,24,51),(0x385470375c248129c58398,25,26),(0x2186677ecab979bca8ab86,25,38),(0x2ff5a3263e497795ae876e,25,41),(0x7e97f3249464d2fea6240,25,43),(0x1634793af79c4c31778909e,25,50),(0x7a3a79bfc6dd1f3c138e0ac,26,35),(0x93e981d86bdf84661af44c,26,36),(0xf78479c3133055cc56a26,26,49),(0x5867a93c5897ef14ffdcd90,27,36),(0x138e79935be630e3cda65b8,28,36),(0x2ce2e2d0dcc7f432baf48,28,49),(0x528f5957bfad8e017a267a0,28,52),(0x3c8fbff5c6400f79ca7d06,29,42),(0xeb8dfca1282f3416ef8256,30,49),(0x104b0d1c842a6c9ee644dde,31,48),(0x43fe81801e4e8025316e8c,31,52),(0x60def037f41a1f104138ff4,33,34),(0x13386fa64f0781c037cbff8,33,35),(0xbf600a22d5c039112fa972,33,45),(0x408fde5c6f4e7d0ef535774,33,47),(0x1f713968e02f782f5c2cb64,33,52),(0x187cbd0798812e454849438,35,42),(0xf95593a302c412dac5a654,36,38),(0x18b2f900d39721ca775a86e,36,43),(0x16022bb3b24c6b129dcf38,37,38),(0xfa34300e2a57e6ac22dad,37,42),(0x54b804ae4cd331e6d463d,38,42),(0xab2a28bd1968b4e0442c62,38,45),(0x51f42df052885098562999,38,51),(0xa7b5eaded9d120b6ad14e4,38,53),(0x89cddb183eadb90ee387b3,39,48),(0x3115a0df7137b8ecf360fa,39,50),(0x9c44617f6576fd16deb41f,39,51),(0x82b52299d04990d6a7c135,41,45),(0xcdee36fc8de26dd000d8e2,41,47),(0x913dd191ced210c71850c8,41,51),(0x381716c9098d513eb5ad6a,41,52),(0x40c3ad975e8f939269aae8,41,53),(0x5fb68ddfa9bb9dae71e99,42,43),(0x3de056c9aeb31b2535eecd,42,51),(0xd9faf454b310063b0fca,43,43),(0x8fa08b3b3e43f784dc7239,43,45),(0x2361c50cbfd2cf206c3af3,43,47),(0xcd1d15c2464629c8d0b047,43,50),(0x8ee6be12048bca4f2e2544,43,53),(0xeb9bd2c08eb6250b63c375,46,50)]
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
theorem conclusion : AffineWireTree.Solves t1261 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1261

namespace W113Vega13.C04.N1262
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1262.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x22f5a,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c0205350533052d0a23021d021b0218040e0f11]⟩,⟨2,86799,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c0205350533052d0a23041d0218040d0a070f11]⟩,⟨2,0x3232b,0x1001102111000,[.raw 2 0x1f5f57f 10 0x133012e012506013502]⟩,⟨2,0x1b3ce,0x110101021001,[.raw 2 0x35ddf7d 23 0x134020d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x27108,0x110012000111,[.raw 2 0x35f7fd5 10 0x135020133012e012506]⟩,⟨2,0x25b09,0x101001020011,[.raw 2 0x377dff5 10 0x13202012c020a020706]⟩,⟨2,72557,0x111001020011,[.raw 2 0x357dff5 10 0x132020a04012c020704]⟩,⟨2,55865,0x1010110121100,[.raw 2 0x1dd775f 10 0x12c020a020706013202]⟩,⟨2,10024,0x1111011000211,[.raw 2 0x1575ff5 27 0x12a0329012703261e210a1f1e1a0a160a1201880e02d415013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1262.length) := [(13622,0,0),(27035,0,1),(27073,0,2),(26926,0,3),(26814,0,4),(27377,0,5),(27415,0,6),(26741,0,7),(27110,0,8),(27349,0,9),(27477,0,10),(27070,0,11),(27136,0,12),(13409,1,1),(26763,1,2),(27981,1,3),(28291,1,4),(26534,1,5),(26572,1,6),(27912,1,7),(26863,1,8),(26791,1,9),(26260,1,10),(27211,1,11),(27170,1,12),(13425,2,2),(27433,2,3),(27276,2,4),(27368,2,5),(27422,2,6),(26291,2,7),(27144,2,8),(27210,2,9),(27647,2,10),(27012,2,11),(26852,2,12),(13239,3,3),(26551,3,4),(27329,3,5),(27245,3,6),(26649,3,7),(27290,3,8),(27379,3,9),(27117,3,10),(27027,3,11),(26896,3,12),(13417,4,4),(27115,4,5),(27074,4,6),(26921,4,7),(27197,4,8),(27361,4,9),(26557,4,10),(27074,4,11),(26886,4,12),(13523,5,5),(27046,5,6),(27595,5,7),(27060,5,8),(26775,5,9),(27466,5,10),(27227,5,11),(27425,5,12),(13511,6,6),(27610,6,7),(27059,6,8),(26761,6,9),(27502,6,10),(27210,6,11),(27418,6,12),(12999,7,7),(27539,7,8),(28158,7,9),(26748,7,10),(27041,7,11),(26610,7,12),(13549,8,8),(27108,8,9),(27041,8,10),(27169,8,11),(27356,8,12),(13338,9,9),(26937,9,10),(27433,9,11),(27444,9,12),(14201,10,10),(26957,10,11),(27356,10,12),(0x38388,10,18),(74877,10,45),(0x13a08d,10,52),(13510,11,11),(27138,11,12),(13494,12,12),(0x12a7e8,12,35),(0x2141d,12,44),(0x580de,12,47),(80075,13,18),(65025,13,22),(4555,13,42),(0xdd0c1,14,36),(6897,18,20),(0x24187,18,34),(0x128e1c,18,35),(18095,18,37),(1759,18,39),(8695,18,41),(44890,18,46),(0x3bf1d,18,51),(59892,19,51),(98841,20,45),(64365,20,51),(0x2ecf8,20,52),(76342,22,34),(0x94b6b,22,37),(0x68a31,22,48),(0x6f4c7,23,34),(73581,24,34),(0x7d1be,24,35),(0x9041f,24,36),(6064,24,39),(70383,24,51),(0x2054c,25,34),(0x19881,27,51),(84541,29,35),(3261,29,42),(0x3fbea,29,45),(0x55333,29,47),(37760,29,51),(0x2869aa,34,35),(22320,34,39),(0x83f35,34,40),(32406,34,43),(0xc9ec9,34,44),(0x3cc2dd,34,46),(0x45be7,34,47),(0xb5230,34,51),(0x24233,35,37),(0x285d9d,35,48),(0x1609ea,35,49),(0x1c3066,36,37),(13049,36,38),(0x22105c,36,45),(0x2055d9,36,48),(0x39be28,36,50),(0x42d268,36,51),(0x165277,36,52),(20920,37,43),(0x32e31,37,45),(0x146296,37,47),(0x4fb03,37,52),(16291,39,50),(7934,39,52),(24429,40,51),(1494,41,42),(7226,41,45),(2944,42,43),(17980,42,48),(14137,42,51),(48845,43,45),(49297,43,50),(0x156e77,44,44),(0x948b6,44,47),(0x1306bf,46,46),(0x134f13,46,47),(0x28daf,48,49),(0x1bc3bd,48,51),(0x5b893,48,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(87628,![3,-1,0,-4,0,1,1,3,2,0,0,-4,-4]),(1257,![9,-19,15,13,9,-15,-15,40,-8,-24,0,7,15]),(723,![9,-22,19,0,-17,10,10,-16,-4,-10,40,-6,4]),(61983,![1,-2,-4,2,2,1,1,0,1,2,1,-2,2]),(1565,![18,3,-31,-1,14,-7,-7,-10,28,-35,21,40,-28])]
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
theorem conclusion : AffineWireTree.Solves t1262 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1262

namespace W113Vega13.C04.N1263
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1263.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2512e,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020a33052d0a23021d021b060d0a070f0f]⟩,⟨2,10694,0x1000100111200,[.raw 2 0x1fdf57f 17 0x12c020a33052d0a23041b040e020d0f0d]⟩,⟨2,65989,0x1111011000211,[.raw 2 0x1575ff5 27 0x12a0329012703261e210a1f1e1a0a160a1201880e02d415013302]⟩,⟨2,0x27948,0x100101211000,[.raw 2 0x37ddd7f 21 0x12f02053405310a22021b04160215020d0a0a1411]⟩,⟨2,18139,0x110101211001,[.raw 2 0x35ddd7d 10 0x12f020a020006013402]⟩,⟨2,74857,0x111011000211,[.raw 2 0x3575ff5 17 0xa33052d0a23041b040e020d0f0d012c02]⟩,⟨2,95393,0x100101211001,[.raw 2 0x37ddd7d 10 0x12f0200040134020a04]⟩,⟨2,45380,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040132020a04]⟩,⟨2,28827,0x101001020011,[.raw 2 0x377dff5 10 0x13202012c020a020706]⟩,⟨2,60935,0x111001020011,[.raw 2 0x357dff5 10 0x132020a04012c020704]⟩,⟨2,39626,0x1001010200110,[.raw 2 0x1f77fd7 10 0x13402012f020a020006]⟩,⟨2,73257,0x1011010200111,[.raw 2 0x1d77fd5 21 0x53405310a22021b04160215020d0a0a1411012f02]⟩,⟨2,0x1aef6,0x1010110101120,[.raw 2 0x1dd775f 12 0x1340224020a020308013202]⟩,⟨2,62602,0x110110001120,[.raw 2 0x35d7f5f 29 0x130021934193332317d2e012b012a3225322401c8231e1d141901af17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1263.length) := [(4349,0,0),(9253,0,1),(9306,0,2),(8827,0,3),(9693,0,4),(9287,0,5),(9845,0,6),(8818,0,7),(9398,0,8),(9407,0,9),(9348,0,10),(9935,0,11),(8453,0,12),(0x29842,0,37),(4640,1,1),(9277,1,2),(9092,1,3),(9432,1,4),(9416,1,5),(9894,1,6),(9131,1,7),(9831,1,8),(9762,1,9),(9147,1,10),(8912,1,11),(9226,1,12),(4640,2,2),(9585,2,3),(9574,2,4),(9398,2,5),(9508,2,6),(9366,2,7),(9494,2,8),(9557,2,9),(9128,2,10),(9162,2,11),(9562,2,12),(4742,3,3),(9721,3,4),(9065,3,5),(9769,3,6),(8771,3,7),(8959,3,8),(8972,3,9),(9547,3,10),(10867,3,11),(8749,3,12),(4672,4,4),(9394,4,5),(8857,4,6),(9696,4,7),(8885,4,8),(8868,4,9),(9799,4,10),(10119,4,11),(9573,4,12),(4657,5,5),(9661,5,6),(9170,5,7),(9476,5,8),(9463,5,9),(9467,5,10),(9511,5,11),(9041,5,12),(4297,6,6),(10034,6,7),(9402,6,8),(9415,6,9),(9597,6,10),(8698,6,11),(10089,6,12),(4409,7,7),(9418,7,8),(9369,7,9),(9482,7,10),(10076,7,11),(0x79bf1,7,12),(4864,8,8),(9742,8,9),(9691,8,10),(8745,8,11),(9206,8,12),(4857,9,9),(9674,9,10),(8784,9,11),(9232,9,12),(4449,10,10),(8703,10,11),(9682,10,12),(0x236abc,10,36),(0x84a97,10,45),(0x1cbec,10,50),(4963,11,11),(10752,11,12),(0x58945c,11,36),(3991,12,12),(0x303f1,12,25),(0x10e706,12,35),(0x3193c9,12,51),(0x534fe,12,52),(3547,13,37),(0x253e3,13,46),(35744,13,47),(29412,14,22),(0x4934e,14,34),(0x2296a4,14,36),(0x4faf7,14,37),(0x8638b,14,46),(0x4fdff,15,36),(22679,15,45),(21214,15,47),(31850,16,51),(1463,18,38),(0x21ef7,18,47),(18992,18,51),(55230,22,22),(0x265eb,22,24),(0x41516,22,48),(50360,22,52),(39196,23,23),(38339,24,35),(24145,24,46),(0x53baf,24,51),(0x105bc2,28,36),(0x5f503,28,45),(94921,29,36),(0x28844,29,45),(65942,29,46),(99777,29,47),(1384,31,51),(0x7f226,32,36),(0xf2951,34,46),(0x9e610,35,49),(0x12bcc3,36,48),(0x79003,36,49),(0x5c629,36,50),(0x227fca,36,51),(0x798b6,37,45),(0x3f090,37,46),(82156,37,48),(0x2ff05,37,50),(0x176e5c,37,51),(14462,38,45),(15358,38,47),(36955,39,48),(18043,39,49),(0x114f16,44,51),(0x3c069,44,52),(0xabfe7,45,48),(0x8e583,45,49),(0xed28e,46,48),(0x2cc13,46,49),(0xbf2e1,46,50),(0x3938f,46,52),(0x6b85e,47,51),(0x1ee64a,48,51),(0x7ecd0,49,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(280,![17,-20,-10,23,32,2,-23,23,-31,-31,-9,40,18]),(8517,![1,-1,4,1,-2,-2,2,-3,0,0,-2,4,1]),(8784,![3,-4,-2,-3,3,2,1,2,0,0,4,-3,-2]),(1019,![3,7,16,22,-9,-4,-31,22,-11,-11,40,2,4]),(2265,![1,14,-6,-26,-9,9,-9,14,14,14,10,-40,-11]),(998,![28,-2,-3,25,1,6,-17,24,-3,-3,-9,-19,40]),(124,![12,18,21,0,-30,-3,-22,10,-13,-13,40,19,-4]),(167,![11,-28,-19,21,40,-5,8,32,-25,-26,4,-3,13]),(1785,![1,-21,3,-5,10,-13,40,-30,1,-3,-13,33,-9]),(0x29388,![4,1,1,-1,1,-1,-1,-2,-1,-1,2,-1,-2])]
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
theorem conclusion : AffineWireTree.Solves t1263 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1263

namespace W113Vega13.C04.N1267
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1267
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1267.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4a972e1eab145054d397c0,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1360133012c06012802]⟩,⟨2,0x526f9ba30795afc681a402,0x100101211000,[.raw 2 0x37ddd7f 33 0x12f024b364b31032b012a0129012632250196221e1d1e1864163c151e0d03901b]⟩,⟨2,0x1a958e5674b06eb571f8a8,0x1000100111200,[.raw 2 0x1fdf57f 26 0x12c02323664357d32192d012b19280626321b32150a0e02ac15]⟩,⟨2,0x7f0da06d2b5933e8053c6,0x110010000112,[.raw 2 0x35f7fd7 27 0x1360205341e31232e052c0f2801270a25081c0a17021602124b17]⟩,⟨2,0x49450d37a2db875d3cade4,0x210010000111,[.raw 2 0x3df7fd5 34 0x13602643219307d2f642e01962c092706263225019622141d14186412280d03db1b]⟩,⟨2,0x4750734c8cc329331f41e6,0x110101021001,[.raw 2 0x35ddf7d 23 0x134020d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x31e844c27f7c2a8255fc70,0x200100111100,[.raw 2 0x3fdf55f 12 0x136012f012c020908013302]⟩,⟨2,0x43602a07416261f6101e1a,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013302]⟩,⟨2,0x162859c35250852585b206,0x1211011000011,[.raw 2 0x1d75ff5 12 0x133020136012f012c020908]⟩,⟨2,0x229392239b05bca86db9e4,0x111001020011,[.raw 2 0x357dff5 10 0x132020a04012c020704]⟩,⟨2,0x3887f4cc570ac98e5dfd46,0x101001020011,[.raw 2 0x377dff5 10 0x13202012c020a020706]⟩,⟨2,0x1222c88c56364a5d36d72,0x111011200011,[.raw 2 0x3575ff5 26 0x7d36192d012932280427192564230a1d141c1e19019615012c02]⟩,⟨2,0x483b9d84da04e673dbbbd4,0x201001010011,[.raw 2 0x3f7ddf5 10 0x132020135012c012506]⟩,⟨2,0x1603a51491f6554f0ca63e,0x1001010120110,[.raw 2 0x1f777d7 23 0xd2b0129072602ac220a1a3c193c183c0d02c511013402]⟩,⟨2,0x682ba7954ced2e45a6896,0x1210110101100,[.raw 2 0x1dd775f 10 0x135012c012506013202]⟩,⟨2,0xe884d47f9fb765a3ff15a,0x100101121000,[.raw 2 0x37dd77f 27 0x12f02373605341431232e012b081d201802160815120d6e0a5017]⟩,⟨2,0x864df46d942e9d44b3184,0x2001001011011,[.raw 2 0x3f7dd75 10 0x12e020136012c012506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1267.length) := [(0x12b53f375c3c5702feb3fe,10,42),(0xf2e4bdba1429da811ba28,13,14),(0x2a796427f855c59c1aeb88,13,23),(0x3660c071f6f9bd6aec8ec,13,42),(0x5544725112a39be7667ac4,13,46),(0x1959aab6fbca8bd3df2024,14,14),(0x2b9c8fb83fb3001b7f9928,14,25),(0x605240957297489d0b61c,14,39),(0x2e64bfe7f9520313e0e808,15,44),(0x12525452c3bac4eb3b9ab8,15,47),(0x2a63c2a3ff0b9a2cd19d70,16,16),(0x2e555f5c434f009371b0b4,16,18),(0x1c8c470d8c4951742eb9c,16,44),(0x36263e44f4f1428a7d958c,16,47),(0x292fbcc32f959a466d8282,16,52),(0x5bc6fbb906e5492c4fe6ae,16,53),(0x49a466caebc2bb5592d4a,17,44),(0xa20e6b50625e2066cc5d4,17,46),(0x1bb649ed58da07602823ac,17,47),(0x1629669c5749c3ffeb1684,18,32),(0x40094b0c9d381946681e94,18,35),(0x776d2af210ac4adafda6e,18,43),(0x96d4bbd8ee04d7f9f5af9a,18,44),(0xacec95565c031522394204,18,46),(0x4772c8ecac4bbee01fe0c6,18,47),(0x1bdcc3c52f5fa9fa3a80b8,19,46),(0x6d99793a76320026ff374e,19,47),(0x515e327111084363b39684,20,22),(0x5171a12bee125ee0344c8c,20,23),(0xabe80c66759085f3e66550,20,40),(0x56a151726778679bada072,20,53),(0x363a2531c32daaf37278fa,21,37),(0x8197bfc01ee5fd5f7e1c56,21,54),(0x26ba72b2000fb4b755f52e,22,48),(0x15ee6ab6c7e5b6044c64bc,23,24),(0x31fb0a47f3a0598c73462,23,38),(0x1a304630a74dbc1765dc5c,23,54),(0xbf379b7bcf186bfe8e6d8,24,24),(0x4d3cab7bd4da188d5cf1d8,24,25),(0xc9cbc984116f1a7d7bd3a,24,43),(0x90a9b97c890c962059e68,25,27),(0x2ea514c277d1d56b1ff6,25,39),(0x786f5e411b77c084e01c8,25,42),(0x749e47e7d78428e5a36b8,26,46),(0x18b81d6dc4659faaf88188,28,28),(0x2e9304b4e3fc83e8d23b20,28,29),(0x3c1b6cfab8f07377901868,28,47),(0x16b7d70d179b561367e976,28,52),(0x188863122efd7811c19a14,29,29),(0x10415a8f3fda89dc7d9806,29,39),(0x81b69cae7e7e92e962af6e,29,46),(0x33d3075059cc68070c6f90,32,47),(0x637148bc8e767757cbce4e,32,52),(0x1b9d8bbc3ab91628a8bcc6,33,47),(0x11029b2da65d05fa07d13bc,33,54),(0x4c663f9d374ff42943286a,36,38),(0x1e435766a266252009fc96,36,41),(0x17d00145cadeb4152b826a,36,42),(0x22a7381354ebc9aed06830,36,43),(0xfd0a63c79dfc04d9fcd3b,37,38),(0xf1d7a12d3c2235755168,38,39),(0xad994f61157fbb7c3d2a6,38,52),(0x308268ace0cb76e69e7e1,39,43),(0x62b08e1bf9e7df9f2c9e8,39,49),(0xb863ad7622faf8b6176df,39,50),(0x5c179189a65d17031ee77,39,52),(0x33df3ad15d2284f0a485b7,40,41),(0x12246be8a3f1319684737a,41,46),(0x34feaf5fd87b7ca5dc367,41,52),(0x287407ccf166213552e7d8,41,54),(0xf8620bc053d43bf951b8,42,43),(0xe692097717b04f03b6f5d,42,44),(0x8e6890b8c329facfe4f4b,42,47),(0x108ef391414d809405ebb5,43,50),(0xf4e2e789ec4f230566d273,46,50)]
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
theorem conclusion : AffineWireTree.Solves t1267 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1267

namespace W113Vega13.C04.N1268
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1268
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1268.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x26f7b70,0x2111011000011,[.raw 2 0x3575ff5 6 0x13302012c02]⟩,⟨2,0xd993672,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020132020a020706]⟩,⟨2,0x4abe6ad,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013302]⟩,⟨2,0x9fbc39,0x111001020011,[.raw 2 0x357dff5 10 0x132020a04012c020704]⟩,⟨2,0x9a9b0d4,0x1210110101100,[.raw 2 0x1dd775f 10 0x135012c012506013202]⟩,⟨2,0x5949012,0x101001020011,[.raw 2 0x377dff5 10 0x13202012c020a020706]⟩,⟨2,0x905dca2,0x110101021001,[.raw 2 0x35ddf7d 23 0x134020d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0xca72216,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013602]⟩,⟨2,0x15b3599,0x1201101110000,[.raw 2 0x1f5d5ff 10 0x132012c012506013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1268.length) := [(0x2c4e4,0,0),(0x58f5c,0,1),(0x58730,0,2),(0x58101,0,3),(0x585d0,0,4),(0x58310,0,5),(0x5847c,0,6),(0x581ff,0,7),(0x587bf,0,8),(0x58558,0,9),(0x5847d,0,10),(0x58618,0,11),(0x58159,0,12),(0x2c567,1,1),(0x57fb4,1,2),(0x57de3,1,3),(0x58a10,1,4),(0x58289,1,5),(0x5857d,1,6),(0x57ff3,1,7),(0x58e8f,1,8),(0x58956,1,9),(0x587ef,1,10),(0x585f4,1,11),(0x57d67,1,12),(0x2c0b7,2,2),(0x588ab,2,3),(0x589af,2,4),(0x58645,2,5),(0x589b0,2,6),(0x58b9d,2,7),(0x58464,2,8),(0x5880a,2,9),(0x58799,2,10),(0x585df,2,11),(0x5889d,2,12),(0x2c4f8,3,3),(0x58485,3,4),(0x58bae,3,5),(0x587e6,3,6),(0x589f8,3,7),(0x5855d,3,8),(0x5867a,3,9),(0x5874c,3,10),(0x5854b,3,11),(0x58dd0,3,12),(0x2c171,4,4),(0x58652,4,5),(0x585fa,4,6),(0x5855e,4,7),(0x584a9,4,8),(0x585fc,4,9),(0x586a5,4,10),(0x586d2,4,11),(0x586d5,4,12),(0x2c33a,5,5),(0x58702,5,6),(0x585d5,5,7),(0x583f7,5,8),(0x587fb,5,9),(0x58830,5,10),(0x5899d,5,11),(0x587eb,5,12),(0x2c358,6,6),(0x58926,6,7),(0x583de,6,8),(0x582b6,6,9),(0x58418,6,10),(0x5853f,6,11),(0x58963,6,12),(0x2bfb4,7,7),(0x58261,7,8),(0x584c1,7,9),(0x587d6,7,10),(0x58d82,7,11),(0x58c18,7,12),(0x2cc0d810,7,22),(0x17b68e6,7,39),(0x2c1bb,8,8),(0x5881f,8,9),(0x5876a,8,10),(0x58bf6,8,11),(0x581df,8,12),(0x2c2a6,9,9),(0x58499,9,10),(0x5853d,9,11),(0x584aa,9,12),(0x2c1c1,10,10),(0x583df,10,11),(0x58652,10,12),(0xf5ac833,10,40),(0x1a30dec,10,42),(0x4432a8f2,10,47),(0x10856127e,10,53),(0x2bee9,11,11),(0x58619,11,12),(0x2c6a3,12,12),(0x68c415e,12,53),(0x1d74b33,13,47),(0x877076,14,47),(0x3b6caf30,18,35),(0x15d6575,18,43),(0xd36317,22,24),(0x17d8f7d,22,27),(0x6113e8f,22,37),(0x10ac479,22,38),(0x4b86487,22,49),(0x4fdbce6,22,50),(0x1194fcc5,23,34),(0x181b3810,23,35),(0x1c411c70,24,35),(0x1ffc3280,24,44),(0x5505038,24,47),(0xb7c6a5,27,34),(0x1b54b193,27,36),(0x6986db,27,39),(0x6059cf,27,44),(0x496def6,29,36),(0x1b19f300,29,47),(0x889236d,29,52),(0xb05b71,29,53),(0x8230ae5,31,34),(0x1f415b7,34,39),(0x21158343,34,40),(0x32fa105,34,42),(0x26b931ef,34,45),(0x1ad6a93a,34,50),(0xd11af574,34,53),(0x14ec05573,35,36),(0x21ae3d7,35,42),(0x4fd6a813,35,51),(0x5db2173e,36,37),(0x86e8d12,36,38),(0xf7aa27d,36,50),(0x1188c2e76,36,53),(0x2803f643,37,40),(0x264a985b,37,46),(0x986cc6d,37,47),(0x4409a6,38,39),(0x17cf409,38,40),(0x32b534,38,47),(0x2673b8,39,43),(0x1879fdb,39,49),(0xa6a64a,39,50),(0x10f599e,39,53),(0xd320b,40,43),(0x3ae44f5e,40,48),(0x2509cb,42,43),(0x6626e5,42,44),(0x1bbbef6,42,52),(0x2af830b,43,45),(96681,43,47),(0x216e34e,43,53),(0x257ccc26,44,47),(0xbf46a9b,44,49),(0x7a83767,45,48),(0x13daffbb,46,50),(0x4bb4549f,46,53),(0x2146656a,47,48),(0x185e73de,47,49),(0x1251bda5,50,52),(0x234035b6,51,53),(0x2ec74c,52,52),(0x1682f03,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68039,![7,36,-13,-13,-2,2,-29,-40,27,22,6,10,-39]),(0xaebd5,![4,-6,18,-10,-12,-5,3,-40,2,4,18,22,1]),(0x7395f8c,![1,2,-1,-1,1,-1,0,-2,2,2,0,-2,-4]),(0xd3588,![10,25,4,27,3,-28,-9,3,-40,-7,2,19,-21]),(0x2e2704,![8,-17,-40,1,-2,-11,29,16,-6,33,29,18,1]),(0x12fcca,![10,-6,1,-8,-1,7,2,37,18,-5,-2,-40,-1]),(0x17b75e,![30,40,-15,-35,0,-22,3,-12,17,-1,-1,1,-30]),(0x9b868,![32,-16,-29,-1,-6,2,7,18,-9,-17,40,25,13]),(0x147e41,![0,36,15,-19,-28,18,-13,18,-40,-7,-5,2,17])]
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
theorem conclusion : AffineWireTree.Solves t1268 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1268

namespace W113Vega13.C04.N1270
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1270
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1270.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x78c5ca4464b8966ff2ba,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013302]⟩,⟨2,0x10ee6e863fec143c2880,0x1001200111000,[.raw 2 0x1f7f57f 27 0x1360214340531012b78243c230220061f1a1b0a0e040d32076417]⟩,⟨2,0x37c183c2f56504bdbe8,0x1001210111000,[.raw 2 0x1f7757f 13 0x1360207041934012b012a1907]⟩,⟨2,0x2b0a64dba4bc6712da20,0x1001100211000,[.raw 2 0x1f5fd7f 28 0x1360214340531012b78240284230220061f1a1b0a0e040d32076417]⟩,⟨2,0x1bdb2342bc33e5fb4b4,0x2111011000011,[.raw 2 0x3575ff5 6 0x13302012c02]⟩,⟨2,0x272eb14b5cc7923cc8ce,0x110101021001,[.raw 2 0x35ddf7d 23 0x134020d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x2f8642a882c507d8f5d2,0x110201000111,[.raw 2 0x35fdfd5 13 0x1934012b012a19070136020704]⟩,⟨2,0xb108593e7135210ee16,0x1001201110001,[.raw 2 0x1f7d5fd 13 0x1350133013101280209013002]⟩,⟨2,0x257717d6ec88e640db8e,0x101001020011,[.raw 2 0x377dff5 10 0x13202012c020a020706]⟩,⟨2,0x128d3b99d88aa01d4944,0x110110001120,[.raw 2 0x35d7f5f 32 0x1300219367d3519347d3102f72e0a2b062a092904a6230a1d281c3c19058a19]⟩,⟨2,0x13862ebda36c7f1ca0ba,0x1001001110021,[.raw 2 0x1f7d5fd 32 0x19367d3519347d3102f72e0a2b062a092904a6230a1d281c3c19058a19013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1270.length) := [(0x2daafc38d8ac8f0dcb0,7,23),(0x6524be51d2c516c9d414,7,25),(0xfdd426337a5853e0e28,10,42),(0xd92050e18d0030bf1dc,13,34),(0x256cad817ee2af5e19a20,13,35),(0x3c7562c66255aa7c3656,13,45),(0x2f636ccafa0effef92fa,13,47),(0xe3617c076c9d798476e,13,50),(0xb6107bd2347d72c37394,13,51),(0x43af85587e7d96a45cdc,13,54),(0x17e8870df3b54e4d14d0,14,14),(0x7d6fab8767188d767c8,14,16),(0x1534287df6053df10630,14,22),(0x61b0901f94f2cd7cdd98,14,51),(0x47561ceaf42cdaa07fa8,15,45),(0x7463c04dff439b8b13f6,15,54),(0x69e97bacbf4fa4257964,16,35),(0x8ed9c698646506aa07fc,16,44),(0x5cb20b09a81a7edc5f64,16,49),(0x80e0a1a659f8fbe3d6c0,16,50),(0x9a96a3a03f20006201f4,16,52),(0x1aed7432d61769a268d78,18,35),(0x55b92e141398b44216,18,43),(0xb061e1daf2419901f44,19,52),(0xc25d6de6e9552cde35fc,20,35),(0x4f43030cdfa740fd2d84,21,34),(0x2f3b863f06d75967944c,22,35),(0xb17766f643ffb0921b0,22,52),(0x3a7110f4c119314e3c4,23,48),(0x78c0ed7016de8d440a9c,24,36),(0x8a7cd987c422ecad30f4,24,37),(0x42e1876a4cecf16202,24,42),(0x3026287aebf11af13696,24,47),(0x2e3b50a619538654bd2c,25,50),(0x14fd964503fb812cf808,26,34),(0x8db7a74cba0cce6c100,27,27),(0x9b3b42ae3623c6d5f6b4,27,36),(0x6686005a253dd78354f6,27,53),(0x1bf79d5d0559d578fa2c,29,35),(0x4e96b1aea459b7887ae8,29,40),(0x1e855871b3597f0ac57c,31,32),(0x11b448b474cebb3c8cf48,31,35),(0xcd1c972e1154d131804e,31,48),(0x19cd20fa8c7d470da0e,32,42),(0x3ddacbdfa8aa888c3eea,32,45),(0x535e49ec41655a9a70c0,33,34),(0x92d1e6ceb831e6e2eec,33,35),(0x5dcd308115f871811a8,34,38),(0x6c706645a8d76889fa,34,41),(0xb68b9eee1fb5664346c,34,42),(0xe3322e00d0ff69965f4,34,43),(0x10a59d6c91c655c3158c,35,39),(0xad673dc047694aa90de,35,41),(0x1f8b9a986e5cb7905582,35,42),(0x100d50bcdf944045bb70,36,38),(0x1e3842da4e82948a82d8,36,43),(0x1e1bb9a2ee33049c93a,38,47),(0x1086d794f2821f156971,38,54),(0xd4909ff10447a8a0155,39,48),(0x6c356e7655bd00f0b24f,40,53),(0xe4ba6bae85bab3c5fe6,41,47),(0x18e310207243a25e5b8,41,50),(0x14bf60a35e786fb1d532,41,52),(0x13d413f2295570708e7,42,43),(0x12428889c8298161989,42,48),(0xd2c77c394b590d9ac61,42,52),(0x4b30bae59265b6865a,43,43),(0xee21d933b1b17c64a7b,43,45),(0xbd5e7bfb69388ef07e9,43,47),(0x1299f706a7a6c6271ad7,43,50),(0xdfbdfef752755c22d18,43,51),(0x54c79cc1ebf806b1345,43,52),(0x186c81f2f87eddfd7cbe,43,54),(0x6b8986b08a0c94a9470d,46,50),(0x231cba774f196cfd516a,46,51),(0x9cf0f35e77271c6fb83d,46,52),(0x921f15deabc0c8711f8f,49,50),(0x876c9ff53819b41f8b2,50,51),(0x193578d839f11b802adee,52,52),(0x261eb4db20920dedf7b7,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1270 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1270

namespace W113Vega13.C04.N1271
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1271.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1a850,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,76756,0x2111011000011,[.raw 2 0x3575ff5 6 0x13302012c02]⟩,⟨2,0x1ddc5,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020132020a020706]⟩,⟨2,72299,0x110012000111,[.raw 2 0x35f7fd5 10 0x136020135012d012c06]⟩,⟨2,0x2339b,0x1001102111000,[.raw 2 0x1f5f57f 10 0x135012d012c06013602]⟩,⟨2,0x2661b,0x110101021001,[.raw 2 0x35ddf7d 23 0x134020d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,35348,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013602]⟩,⟨2,16575,0x110012001111,[.raw 2 0x35f7f55 10 0x136012d012c06013502]⟩,⟨2,3278,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x135020136012d012c06]⟩,⟨2,14955,0x1010110121100,[.raw 2 0x1dd775f 10 0x12c020a020706013202]⟩,⟨2,12228,0x110010201110,[.raw 2 0x35f7f57 15 0x13002230401350133013101280209]⟩,⟨2,82541,0x110210001110,[.raw 2 0x35f7f57 13 0x1300201350133013101280209]⟩,⟨2,0x257f9,0x101001020011,[.raw 2 0x377dff5 10 0x13202012c020a020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1271.length) := [(20827,0,0),(42802,0,1),(44365,0,2),(43803,0,3),(42921,0,4),(42907,0,5),(42883,0,6),(42681,0,7),(43578,0,8),(42467,0,9),(42735,0,10),(42376,0,11),(42912,0,12),(0x1972b,0,48),(21536,1,1),(43851,1,2),(42091,1,3),(41881,1,4),(43569,1,5),(43520,1,6),(42553,1,7),(43333,1,8),(42869,1,9),(43664,1,10),(43178,1,11),(43074,1,12),(0x72419,1,34),(20886,2,2),(42434,2,3),(43158,2,4),(42701,2,5),(42730,2,6),(43876,2,7),(42402,2,8),(43538,2,9),(42785,2,10),(43601,2,11),(43153,2,12),(20838,3,3),(42226,3,4),(44191,3,5),(44169,3,6),(42040,3,7),(42991,3,8),(43258,3,9),(44460,3,10),(43671,3,11),(43095,3,12),(0x26ea25,3,34),(21049,4,4),(44132,4,5),(44106,4,6),(41966,4,7),(43443,4,8),(42948,4,9),(44322,4,10),(43311,4,11),(43123,4,12),(21015,5,5),(42080,5,6),(43941,5,7),(42748,5,8),(43037,5,9),(41883,5,10),(42657,5,11),(42947,5,12),(21043,6,6),(43940,6,7),(42772,6,8),(43051,6,9),(41874,6,10),(42667,6,11),(42983,6,12),(20787,7,7),(43314,7,8),(42756,7,9),(44129,7,10),(43043,7,11),(42861,7,12),(21325,8,8),(43263,8,9),(42786,8,10),(43150,8,11),(42948,8,12),(21427,9,9),(42982,9,10),(42777,9,11),(42967,9,12),(20775,10,10),(42513,10,11),(42995,10,12),(0xab18d,10,18),(0x99bd2,10,45),(0x85a31,10,47),(21288,11,11),(42930,11,12),(3906,11,43),(21457,12,12),(0x3feb5,12,46),(0xde33d,12,47),(0x5a73a,12,50),(75342,13,22),(61573,13,45),(15369,13,47),(0x19be21,18,35),(0x27ea7,18,53),(0x28fd2,20,34),(6544,22,38),(0x336db,22,48),(0x1ed6e,22,53),(0x397e8,24,34),(13362,24,39),(2213,24,43),(0x6189b,24,44),(15346,24,47),(0x81786,25,34),(4854,27,43),(76813,27,52),(9240,29,42),(0x6c17a,29,47),(0x1df5b,29,52),(0x54e06,33,34),(0xa664b,34,36),(0xcf329,34,40),(12582,34,43),(0x254ac,34,44),(0x35782,34,46),(0xa5f90,34,47),(0x1aa4e,34,52),(0xca321,35,44),(0x2c837a,35,48),(0x396fc,35,49),(0x2b5f58,35,51),(20073,35,53),(96494,36,38),(0x3fba6,36,45),(0x26631b,36,48),(0x247560,36,50),(0xb0213,36,52),(12366,37,43),(0xc0b94,37,52),(4426,38,46),(12175,39,50),(2415,42,43),(16984,42,54),(19564,43,45),(24333,43,47),(27855,43,48),(17483,43,50),(10041,43,54),(0x122ab5,44,44),(57275,44,46),(0x9711a,44,47),(0x6e291,44,50),(0x18ee89,45,48),(0x1c3a57,45,53),(0x1ce64,46,46),(38005,46,47),(0x1101f2,46,50),(0x2ac37,47,48),(0x215f1,47,53),(0xb90fa,48,52),(0x3d8f1,51,52),(0x5d2e3,52,52),(0x7cc18,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1f7b7,![1,-1,0,-2,0,1,1,3,2,0,0,-3,-4]),(485,![1,16,-19,39,37,-32,-32,40,-8,4,-39,-8,2]),(0x18f3b,![2,-3,0,4,0,0,0,1,-1,-1,4,-2,2]),(507,![40,9,-37,-23,4,2,2,7,-19,14,9,18,0])]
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
theorem conclusion : AffineWireTree.Solves t1271 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1271

namespace W113Vega13.C04.N1275
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1275
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1275.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1d0749a4baf4c0,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020132020a020706]⟩,⟨2,0x65b21e998a1a9c,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013302]⟩,⟨2,0x1b7553bd6df068,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040132020a04]⟩,⟨2,0xec2f080809fc4,0x2111011000011,[.raw 2 0x3575ff5 6 0x13302012c02]⟩,⟨2,0x26d0292d5dcf08,0x1001010200110,[.raw 2 0x1f77fd7 10 0x13402012f020a020006]⟩,⟨2,0xc76a855b888c8,0x110101011200,[.raw 2 0x35ddd7f 8 0x135020134020004]⟩,⟨2,0x26eca6552febf4,0x110101011201,[.raw 2 0x35ddd7d 8 0x135020004013402]⟩,⟨2,0x448e399c8ce26c,0x100101211000,[.raw 2 0x37ddd7f 21 0x12f02053405310a22021b04160215020d0a0a1411]⟩,⟨2,0x1f64292c9f7a20,0x1001010200111,[.raw 2 0x1f77fd5 10 0x134020004012f020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1275.length) := [(0x398c53b95fc45e,0,54),(0x6652a212c3085bc,4,36),(0x27a58352ed386b8,4,55),(0x3389c14d17888,7,23),(0x1f0a7158d93030,7,34),(0x55d93aa20d2dc8,7,55),(0x607921688d4218,10,10),(0x802a7f48d6dd88,10,23),(0x14cc3273f7d3864,10,45),(0xca2db34f3e3fa0,10,54),(0x19e0941fbdaaad0,10,55),(0x1a6c869817b80,13,13),(0x190f8110954217c,13,36),(0x1044f486f0df55a,13,45),(0xe43fbac735cd4,14,31),(0xa9901543f0b864,14,44),(0x52dda81e09f4ce,14,47),(0x1fd5fd6b474c7c,18,48),(0x4e3f26c5b8094,22,22),(0x11899376f61d88,22,45),(0x109c1e23c8916f2,22,48),(0xc091012886f210,22,49),(0x928f7766aeec28,23,34),(0x4b9e09c6d1202c,23,40),(0x319a77711b7400c,24,36),(0x2183674439f9e,24,37),(0xc01833d54986e4,24,45),(0x7fcb340dd3ab94,24,55),(0x8fa8d5b5ef7cfc,27,47),(0x9872819c49b14,29,36),(0x29b68228c988be,29,45),(0x135c1a79435424,29,55),(0x25557b15469068,31,31),(0x6b32b54b944f0,31,32),(0x39bf2adaeb51c,31,43),(0x2dea9ecb716b8c,31,44),(0x29a1950465ad42,31,47),(0x8f69d1305c2e98,31,48),(0x392b22954ba4f8,31,49),(0x3315371237ef9c,31,53),(0xf8c18d19b539f0,32,36),(0x64e637dabba5f0,32,55),(0x10699e77c9f71bc,34,36),(0x395fed3f43381ae,34,45),(0x26d8912066d53d8,34,55),(0x1a13bb0a74a014c,35,36),(0x11a953285421888,35,49),(0x369e76ed4001a62,35,51),(0x77a0afa6aa096,36,43),(0x1b3cad0c93b382c,36,49),(0x4d462ab70641d9a,36,50),(0x35095221fcafb,37,40),(0x74b4582ff575b1,37,53),(0x8e61c1fbf4c6a,38,47),(0x14744481bafa2cc,40,55),(0x79abc06300b,43,43),(0x2dac512659cfd,43,45),(0x58817f5b6c39f,43,48),(0x1206e59b4d811,43,51),(0x24f2a3afac0b88,43,55),(0x5f6459f560dc28,44,48),(0xd813f0031b4dee,44,49),(0x49ff4327343925,45,49),(0x19e3649189da71,46,46),(0xa759fe245fdc54,46,50),(0x10b6d66cf9cf883,46,51),(0x159c0f26a279700,46,54),(0x1547aabc088da60,47,47),(0x147bd7f23a40f67,47,48),(0x10f33b424090dbe,47,49),(0x1e4b1ce117c3928,47,53),(0x470db1053851d4,47,54),(0x3572586bd081ab,48,49),(0x18fc5ef751a2bae,48,52),(0xe6c630fb0d8d09,48,55),(0x54958718249765,49,54),(0xa5d7ed31eb49ec,50,50),(0x1fbdf3aca9af3d,50,51),(0xbf3a1ad86f080,50,54),(0x17b64056ecfbaa8,51,53),(0x167154fe7d500b1,52,52),(0x60b9968161c966,53,54),(0x13a05caa7ed9353,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1275 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1275

namespace W113Vega13.C04.N1276
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1276
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1276.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,34320,0x2111011000011,[.raw 2 0x3575ff5 6 0x13302012c02]⟩,⟨2,13816,0x111011000211,[.raw 2 0x3575ff5 8 0x137020904012c02]⟩,⟨2,4002,0x111011020011,[.raw 2 0x3575ff5 10 0x132020a020706012c02]⟩,⟨2,0x308be,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020137020904]⟩,⟨2,3704,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013302]⟩,⟨2,7677,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040132020a04]⟩,⟨2,0x2e5df,0x100101211000,[.raw 2 0x37ddd7f 21 0x12f02053405310a22021b04160215020d0a0a1411]⟩,⟨2,73377,0x111001020011,[.raw 2 0x357dff5 10 0x132020a04012c020704]⟩,⟨2,19707,0x100101211001,[.raw 2 0x37ddd7d 10 0x12f0200040134020a04]⟩,⟨2,32019,0x110101011021,[.raw 2 0x35ddd7d 19 0x1320130012f012e0224040a0200020f013402]⟩,⟨2,85251,0x110110001120,[.raw 2 0x35d7f5f 25 0x130020a340a31052f142e05250a241e23061d021902151e15]⟩,⟨2,57829,0x1001010200110,[.raw 2 0x1f77fd7 10 0x13402012f020a020006]⟩,⟨2,57096,0x1001010101120,[.raw 2 0x1f7775f 14 0x134012d012c0601320224020a06]⟩,⟨2,20684,0x1011010200110,[.raw 2 0x1d77fd7 10 0x134020a04012f020004]⟩,⟨2,34914,0x110011000211,[.raw 2 0x35f5ff5 8 0x13702012c020904]⟩,⟨2,73824,0x1011010200111,[.raw 2 0x1d77fd5 21 0x53405310a22021b04160215020d0a0a1411012f02]⟩,⟨2,70192,0x101001010021,[.raw 2 0x377ddfd 14 0x132020134012d012c0224020a0a]⟩,⟨2,22825,0x1010110101120,[.raw 2 0x1dd775f 14 0x134012d012c0224020a0a013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1276.length) := [(4387,0,0),(9880,0,1),(8053,0,2),(8080,0,3),(8495,0,4),(7644,0,5),(7844,0,6),(7460,0,7),(7084,0,8),(8374,0,9),(7403,0,10),(9596,0,11),(8882,0,12),(0x2dde24,0,36),(3513,1,1),(7593,1,2),(7894,1,3),(9929,1,4),(7884,1,5),(9460,1,6),(7916,1,7),(7717,1,8),(9219,1,9),(9979,1,10),(8244,1,11),(8532,1,12),(3641,2,2),(8173,2,3),(10260,2,4),(8593,2,5),(8791,2,6),(7553,2,7),(8570,2,8),(9056,2,9),(7422,2,10),(7415,2,11),(8795,2,12),(4392,3,3),(8341,3,4),(8658,3,5),(8260,3,6),(8552,3,7),(10112,3,8),(7402,3,9),(8221,3,10),(8618,3,11),(7342,3,12),(0x1bc4d7,3,48),(55687,3,54),(3261,4,4),(8467,4,5),(6861,4,6),(8455,4,7),(8261,4,8),(6833,4,9),(8462,4,10),(8707,4,11),(8395,4,12),(4529,5,5),(8014,5,6),(8606,5,7),(8684,5,8),(7766,5,9),(6635,5,10),(8350,5,11),(9014,5,12),(4362,6,6),(8818,6,7),(7698,6,8),(8942,6,9),(9649,6,10),(8454,6,11),(7980,6,12),(4534,7,7),(9037,7,8),(8711,7,9),(7031,7,10),(8540,7,11),(8302,7,12),(4569,8,8),(8703,8,9),(7911,8,10),(8330,8,11),(8193,8,12),(3612,9,9),(8875,9,10),(9534,9,11),(7627,9,12),(0x5642ff,9,36),(4015,10,10),(9973,10,11),(7697,10,12),(0x2bcc4,10,46),(0x5f000,10,49),(0x94e40,10,50),(3894,11,11),(7542,11,12),(4609,12,12),(0x233411,12,55),(0x5dd4e,14,36),(0x333f8,14,46),(35408,14,47),(99602,18,48),(35906,18,55),(53990,22,24),(17712,22,48),(37157,23,54),(0x4c9b6,24,34),(47426,24,36),(0x29630,24,46),(0x42225,24,47),(63495,28,36),(0x1bfe3,28,45),(34339,28,54),(0x21893,29,46),(0x2df72,34,46),(76615,34,53),(0x86f33,35,49),(0xd1822,35,51),(28528,36,43),(0xd6e6e,36,49),(0xeae4b,36,50),(0x3bd937,36,53),(0xb03dc,36,54),(0x282c4,37,45),(16796,38,46),(26486,40,54),(2790,43,46),(14463,43,51),(14903,44,48),(67257,44,49),(0x16dd27,44,54),(0x5fab0,44,55),(0x2fde9,45,45),(0x59999,45,51),(0xb625b,46,49),(0x69c0b,46,50),(83041,46,53),(0xb1288,46,54),(12167,46,55),(0x3c223,47,48),(0x116395,47,49),(0x109785,47,51),(0x8a62a,47,53),(0x4debb,47,54),(0x7486a,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23,![15,-16,20,13,1,-10,1,-7,-22,-22,-3,40,18]),(359,![3,-1,-2,2,4,0,-4,1,0,0,4,-1,0]),(30323,![3,-4,0,1,3,0,1,2,-3,-3,2,2,2]),(117,![11,-22,-8,-9,-21,40,20,23,5,3,-17,-23,-4]),(0x253b1,![3,3,1,-1,-2,0,-4,3,-1,1,3,-4,3]),(1086,![27,30,14,-7,-19,-3,-40,30,-15,7,26,-35,30]),(642,![7,8,14,-25,-33,-5,11,13,22,-40,33,23,-27]),(14133,![4,-2,-1,3,2,0,-3,0,0,-1,0,4,-1]),(27,![37,-20,-12,31,19,-4,-25,1,-1,-10,1,40,-5]),(13,![36,-36,-4,-12,18,16,14,7,5,13,37,-40,-1]),(374,![16,23,17,-7,1,-19,7,-40,-24,-14,34,7,1]),(737,![5,9,40,26,-40,15,-38,24,9,-14,25,-17,-5]),(246,![11,-1,16,-3,20,16,-28,-15,-24,-3,-32,-23,40]),(829,![20,-40,-24,18,30,0,2,10,9,8,12,15,-6]),(1296,![8,-8,-5,-29,10,13,-1,8,9,21,-12,-40,-2]),(202,![3,-26,3,-10,-9,31,16,24,-25,-31,-30,12,40]),(510,![26,17,-21,-39,9,-24,28,-15,-40,18,9,22,7]),(76,![5,2,11,19,5,7,-38,8,-40,24,25,-14,28])]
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
theorem conclusion : AffineWireTree.Solves t1276 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1276

namespace W113Vega13.C04.N1278
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1278
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1278.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x38a65d4949f6e7cb2,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013302]⟩,⟨2,0xfc9387d9c713dd86,0x2111011000011,[.raw 2 0x3575ff5 6 0x13302012c02]⟩,⟨2,0x9f4c5a2121c965e6,0x110211000111,[.raw 2 0x35f5fd5 27 0x53605310530052f0a240a23021f041b020e020d0a071417013702]⟩,⟨2,0x656df3f79ca161e6,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040132020a04]⟩,⟨2,0xe858e013e6351002,0x100101211000,[.raw 2 0x37ddd7f 21 0x12f02053405310a22021b04160215020d0a0a1411]⟩,⟨2,0x31fca655a1eac628,0x110101211000,[.raw 2 0x35ddd7f 10 0x12f020a040134020004]⟩,⟨2,0x11d0af744f066d964,0x1001200111000,[.raw 2 0x1f7f57f 27 0x13702053605310530052f0a240a23021f041b020e020d0a071417]⟩,⟨2,0xa85b7da442a6abb0,0x1001210111000,[.raw 2 0x1f7757f 10 0x1370207040136020b04]⟩,⟨2,0x14b6e9c2340f28eb8,0x1001010200110,[.raw 2 0x1f77fd7 10 0x13402012f020a020006]⟩,⟨2,0x74b2e59d6a869f08,0x110101011021,[.raw 2 0x35ddd7d 19 0x1320130012f012e0224040a0200020f013402]⟩,⟨2,0x81f68d08f66b53ce,0x110101011200,[.raw 2 0x35ddd7f 8 0x135020134020004]⟩,⟨2,0xb0c120fc9e48bbd4,0x101001010021,[.raw 2 0x377ddfd 31 0x132020a370536143419300f2e142c012764241e2302190a16500a2807461b]⟩,⟨2,0x258db6233dca193a,0x110201000111,[.raw 2 0x35fdfd5 10 0x136020b040137020704]⟩,⟨2,0x60f4d57561d5d7ae,0x1010110101120,[.raw 2 0x1dd775f 31 0xa370536143419300f2e142c012764241e2302190a16500a2807461b013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1278.length) := [(0x70d59bcd6c7f58c0,3,14),(0x17f237793148cf45c,3,18),(0x833bceff603a235a0,7,23),(0x14f6efb6c7a7fb7b8,7,24),(0x21ebd2390cfd532f0,10,28),(0xc9491f442e667488,13,13),(0x4c5711ee12b6f6fc4,13,35),(0x1df37c11bb9d0db5e,13,45),(0xfa02881cb5e83918,13,47),(0x894cf737d617c02e,13,50),(0x7ff20a8f519f5896,13,55),(0xa12bbd1caaff5651c,14,35),(0x129cfd5080db7ec4e,14,48),(0x29f9bb60143e27eac,15,36),(0x5acca0987c8fb2a2c,15,45),(0x8b632b6292795342,15,47),(0x12b55a24a63e0ccbc,15,49),(0x21dcfcfc64b597b64,16,44),(0xce07581ec162079c,16,48),(0x5671841fa4de486e,16,49),(0x45f05e57b21c14c98,18,35),(0x5f0980e1e93dc88ec,18,44),(0x11c830e0f846a602,21,45),(0x9d5651558e062ba4,22,22),(0x213668a4c5bb219ea,22,48),(0x81078c98dc6976f7c,23,34),(0x1fddb3d365df4e588,24,54),(0x77e1941a00e3df5e8,24,55),(0x1ce34a6fa5e2aae3c,25,55),(0x46e53635fa2917834,26,34),(0xa12c63a235077d388,26,36),(0x3193b636382dd0c52,26,45),(0x3c36fe0c2afea96ea,27,47),(0x4d93b94bb6d981f58,27,54),(0x230da480cf9060d0,28,28),(0xfdc5e86ae90cccd0,28,34),(0x1290ce73e040f74e4,28,36),(0xb5acb23890868106,28,45),(0xcc2e5ba0471df8f6,28,47),(0x16c63b1d89c8772b8,29,35),(0x15797763d8d07c020,29,47),(0x33df916bdc8d530f0,29,55),(0x354f0cbc173abe994,31,48),(0x7288fb1c544fa832,31,49),(0x113e5243d814f63fe8,32,36),(0x23f28f9def2e08776,32,45),(0x26672a88a9f6eaeda,32,55),(0x318fbcf617403c4d0,33,34),(0xf68b247968156e6c,33,36),(0x41d0fff6f1e1b54a,33,45),(0x252539c6ddf026e94,33,47),(0xc06cda44284b4d2,34,41),(0x422498b01f5a1d6,35,38),(0x93bf213e0152c0d6,35,39),(0x9c64082b5b1c556a,35,42),(0x6950a0e472e9143c,36,43),(0x3f0e9dca7aa84ab72,36,50),(0x2138823a7c6c53cb,38,45),(0x1dc7f1bbf37e60c7,38,47),(0x6b4eb2317e3eb651,38,55),(0x48887d25a933daf84,40,54),(0x32e0a61eb1f0f7ee,41,45),(0x2bfc997e74e9500,42,45),(0x2e14907fc37171cf,43,48),(0x1f22f68e8bf36423,43,52),(0x5dad207c8d47ef69,43,55),(0x2ed8221eacba68476,46,46),(0x1eb74bbd007f7c796,46,50),(0x910f2d00e44fa708d,46,51),(0x44183aebb20f24916,47,50),(0x7d7ec9f2e2397b22b,47,53),(0x34abe55582859671c,48,49),(0x5524fec69a988749d,48,52),(0x2a3fd1a87ef1a69e7,50,50),(0x39003a5ee06dff945,50,51),(0xaf142e36550788066,51,53),(0x496dd021e91404ad2,52,52),(0x9b7aab5ef5e4045b,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1278 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1278

namespace W113Vega13.C04.N1279
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1279
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1279.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x46b6d73,0x111011000211,[.raw 2 0x3575ff5 8 0x137020904012c02]⟩,⟨2,0x2908abb,0x2111011000011,[.raw 2 0x3575ff5 6 0x13302012c02]⟩,⟨2,0xb26a126,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020137020904]⟩,⟨2,0xb71194,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020132020a020706]⟩,⟨2,0x3294c82,0x111001020011,[.raw 2 0x357dff5 10 0x132020a04012c020704]⟩,⟨2,0x3b912f1,0x1001010200110,[.raw 2 0x1f77fd7 10 0x13402012f020a020006]⟩,⟨2,0x139d57b,0x110011000211,[.raw 2 0x35f5ff5 8 0x13702012c020904]⟩,⟨2,0x2979725,0x110101010021,[.raw 2 0x35dddfd 14 0x1320224020a060134012d012c06]⟩,⟨2,0x32aaf06,0x1011010200110,[.raw 2 0x1d77fd7 10 0x134020a04012f020004]⟩,⟨2,0x8d9e17a,0x100101211000,[.raw 2 0x37ddd7f 21 0x12f02053405310a22021b04160215020d0a0a1411]⟩,⟨2,0x293e9bc,0x100101211001,[.raw 2 0x37ddd7d 10 0x12f0200040134020a04]⟩,⟨2,0x37cbb92,0x1010110101120,[.raw 2 0x1dd775f 14 0x134012d012c0224020a0a013202]⟩,⟨2,0x1d6fdb7,0x101001020011,[.raw 2 0x377dff5 10 0x13202012c020a020706]⟩,⟨2,0x3e92f9b,0x101001010021,[.raw 2 0x377ddfd 14 0x132020134012d012c0224020a0a]⟩,⟨2,0x5318cdd,0x110110001120,[.raw 2 0x35d7f5f 25 0x130020536053405310f2e052c05251e23041d041902131e15]⟩,⟨2,0xc958da,0x1001010200111,[.raw 2 0x1f77fd5 10 0x134020004012f020a04]⟩,⟨2,0x3d0a2d,0x1011010200111,[.raw 2 0x1d77fd5 21 0x53405310a22021b04160215020d0a0a1411012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1279.length) := [(0xd6613,0,0),(0x1ac2f6,0,1),(0x1ac676,0,2),(0x1ace78,0,3),(0x1aca70,0,4),(0x1ac3b8,0,5),(0x1ac6dc,0,6),(0x1aca4b,0,7),(0x1acaed,0,8),(0x1ac820,0,9),(0x1ac9b0,0,10),(0x1ac7e4,0,11),(0x1ac4e8,0,12),(0xd655a,1,1),(0x1aca0c,1,2),(0x1ac2b6,1,3),(0x1ac51e,1,4),(0x1acb79,1,5),(0x1ac4e4,1,6),(0x1ac64b,1,7),(0x1ac3d0,1,8),(0x1ac4d6,1,9),(0x1ac4d6,1,10),(0x1ac504,1,11),(0x1acb0a,1,12),(0xd6553,2,2),(0x1ac5d2,2,3),(0x1ac519,2,4),(0x1ac6af,2,5),(0x1ac731,2,6),(0x1ac595,2,7),(0x1ac553,2,8),(0x1ac482,2,9),(0x1ac6ee,2,10),(0x1ac961,2,11),(0x1ac8b0,2,12),(0xd60e4,3,3),(0x1acb4f,3,4),(0x1aca48,3,5),(0x1ac9dd,3,6),(0x1ac3cf,3,7),(0x1ac52a,3,8),(0x1ac69c,3,9),(0x1ac586,3,10),(0x1ac5d3,3,11),(0x1acba4,3,12),(0x5721972,3,48),(0xd65e0,4,4),(0x1ac5f3,4,5),(0x1ac4a7,4,6),(0x1ac908,4,7),(0x1ac69f,4,8),(0x1ac839,4,9),(0x1ac82e,4,10),(0x1aca17,4,11),(0x1ac823,4,12),(0xd61d4,5,5),(0x1ac539,5,6),(0x1aca04,5,7),(0x1aca68,5,8),(0x1acccc,5,9),(0x1ac903,5,10),(0x1ac38f,5,11),(0x1ac286,5,12),(0xd6545,6,6),(0x1ac834,6,7),(0x1acd52,6,8),(0x1ac8fd,6,9),(0x1ac7ac,6,10),(0x1aca4c,6,11),(0x1ac345,6,12),(0xd63b8,7,7),(0x1ac6c8,7,8),(0x1ac8d5,7,9),(0x1ac7e7,7,10),(0x1ac082,7,11),(0x1ac843,7,12),(0xd6353,8,8),(0x1ac396,8,9),(0x1aca9c,8,10),(0x1ac7b6,8,11),(0x1ac646,8,12),(0xd62d6,9,9),(0x1ac8b6,9,10),(0x1ac5c3,9,11),(0x1aca02,9,12),(0x32e4800,9,45),(0x9b4e4d8,9,54),(0xd6388,10,10),(0x1ac122,10,11),(0x1ac66a,10,12),(0x1264e00,10,49),(0xd67ee,11,11),(0x1aca15,11,12),(0xf3723f6,11,46),(0x229ede77,11,47),(0xd6416,12,12),(0x1ce3e22d,12,50),(0x1be08ac6,14,36),(0x14d24270,14,46),(0x125ada87,14,47),(0x17f3e574,14,54),(0x2c6270f,18,35),(0xe1578b,18,45),(0x11dfe2df,18,47),(0xd4ede85,18,48),(0x88133e,18,50),(0xf4ebeff,18,55),(0x1ff0617,22,24),(0xcde503a,22,45),(0x14830483,22,48),(0x12e7498,22,52),(0x1f589f84,23,34),(0xe1e8559,23,49),(0x508e6a4,24,34),(0xf3097d2,24,36),(0x11782acb,24,46),(0x7de59e3,24,54),(0xb00fa8,28,45),(0xe6e8dd,28,48),(0xcfcaa12,29,36),(0xaa22d05,29,45),(0xfc997a,29,46),(0x61718ac8,34,36),(0x694f27f6,34,44),(0x1b7c20d5,34,46),(0x29aebfef,34,48),(0x4f1a4104,34,54),(0x46bbcdd9,35,49),(0x74bab566,35,51),(0x1a3a4ff,36,48),(0x7e524e5,36,49),(0x3eee7e48,36,50),(0xe283f290,36,53),(0xa966423,37,45),(0x3ef21db,37,50),(0x92df12,38,46),(0xc33910d,44,48),(0x1b354127,45,49),(0x1b5b4055,45,51),(0x13b351c,46,49),(0x1eb352cd,46,50),(0x8f155df,46,51),(0x141f016d,47,50),(0x3291084f,47,53),(0x149fa9f1,48,54),(0x19f255b,49,54),(0x1efd34dc,50,51),(0xe521ec4,50,54),(0x26c2a8e2,51,54),(0x79ea5f6,51,55),(0x28f348a,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4a5fd,![21,-12,0,7,40,-15,-12,0,-23,-26,32,17,21]),(0x1b08f,![0,1,25,6,-25,-4,14,-16,-13,-12,-24,40,26]),(0x2a25d,![35,24,17,-40,-38,20,-33,13,-7,-10,24,-6,8]),(0x84571,![14,-26,-9,-40,28,34,5,-25,-7,2,-39,-27,35]),(0x6a44ca6,![1,0,2,0,1,-1,-1,-2,-2,-3,0,4,2]),(0x36e44,![12,-1,16,5,12,-14,-6,-16,-21,-26,-3,40,17]),(0x496c8,![40,-16,-8,15,16,-8,-14,14,15,0,8,-7,0]),(0xfb671,![8,-6,-13,-20,26,0,15,-40,22,-4,-17,6,-34]),(0x26cc6,![12,-10,2,-10,-1,24,18,-7,-40,-40,13,21,22]),(0x7d74b,![40,-15,-2,10,6,10,-7,20,-5,5,27,-35,-3]),(0x139e6c,![14,-40,-19,21,20,-13,38,-7,19,6,-3,25,-11]),(0xefbdf,![16,15,-6,-40,15,-18,22,-34,-11,12,6,-18,-12]),(0x19e77a,![4,10,18,-3,-40,-10,18,5,20,-19,29,9,-31])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1279 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1279

namespace W113Vega13.C04.N1280
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1280.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,39131,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020132020a020706]⟩,⟨2,0x4efa7,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013302]⟩,⟨2,0x1c231,0x2111011000011,[.raw 2 0x3575ff5 6 0x13302012c02]⟩,⟨2,52070,0x1001010200110,[.raw 2 0x1f77fd7 10 0x13402012f020a020006]⟩,⟨2,10274,0x1001010101120,[.raw 2 0x1f7775f 12 0x13402030401320224020a06]⟩,⟨2,8904,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040132020a04]⟩,⟨2,90430,0x1001010200111,[.raw 2 0x1f77fd5 38 0xbdc3504d831242b012a0bdc23781f01f01b461a02e8187816781202ac0e148f19012f020a04]⟩,⟨2,0x1b4fa,0x1011010200111,[.raw 2 0x1d77fd5 21 0x53405310a22021b04160215020d0a0a1411012f02]⟩,⟨2,0x1893a,0x101001010021,[.raw 2 0x377ddfd 21 0x132021935192c012b01273224640a320732033211]⟩,⟨2,1402,0x100101211000,[.raw 2 0x37ddd7f 21 0x12f02053405310a22021b04160215020d0a0a1411]⟩,⟨2,52440,0x110101211000,[.raw 2 0x35ddd7f 38 0x12f020a040bdc3504d831242b012a0bdc23781f01f01b461a02e8187816781202ac0e148f19]⟩,⟨2,31165,0x110101211001,[.raw 2 0x35ddd7d 10 0x12f020a020006013402]⟩,⟨2,62906,0x110110001120,[.raw 2 0x35d7f5f 29 0x1300219351931372e052c012b19253c230a200c1d0c19021502135a19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1280.length) := [(12078,0,0),(23154,0,1),(23401,0,2),(23164,0,3),(22224,0,4),(23198,0,5),(22436,0,6),(22852,0,7),(22321,0,8),(21880,0,9),(23402,0,10),(22349,0,11),(23249,0,12),(0x675ab,0,36),(0xadcd9,0,45),(0x7bd51,0,46),(0x41bb8a,0,53),(11332,1,1),(22707,1,2),(22870,1,3),(23076,1,4),(22857,1,5),(22752,1,6),(22753,1,7),(22830,1,8),(22832,1,9),(22728,1,10),(22507,1,11),(22705,1,12),(12015,2,2),(22620,2,3),(21709,2,4),(22986,2,5),(23803,2,6),(22024,2,7),(22727,2,8),(22783,2,9),(22527,2,10),(22508,2,11),(22658,2,12),(11521,3,3),(22852,3,4),(22941,3,5),(22524,3,6),(23043,3,7),(22731,3,8),(22672,3,9),(23059,3,10),(22657,3,11),(23043,3,12),(0x1f8a7,3,24),(11982,4,4),(22502,4,5),(21875,4,6),(23438,4,7),(22762,4,8),(22832,4,9),(22931,4,10),(23258,4,11),(22915,4,12),(11500,5,5),(22853,5,6),(22817,5,7),(22813,5,8),(22719,5,9),(23020,5,10),(22526,5,11),(22892,5,12),(11950,6,6),(22104,6,7),(22981,6,8),(23229,6,9),(22326,6,10),(22791,6,11),(22500,6,12),(11739,7,7),(22941,7,8),(22731,7,9),(23340,7,10),(22797,7,11),(22900,7,12),(62105,7,28),(14033,7,39),(11880,8,8),(23683,8,9),(23154,8,10),(21874,8,11),(21853,8,12),(12086,9,9),(22543,9,10),(21844,9,11),(21834,9,12),(0x115cca,10,10),(22361,10,11),(22625,10,12),(0x9f75b,10,14),(0x64e06,10,23),(0x122322,10,31),(0x606b7,10,36),(0xbc92a,10,46),(0x6864a,10,49),(0x2d8ab6,10,53),(12583,11,11),(23995,11,12),(12039,12,12),(0x31951,13,45),(0x20b7c,13,46),(33414,13,53),(33937,14,31),(0x5dd17,14,35),(0x15a7bb,14,36),(568,14,43),(0x9c3f3,14,46),(0x2a3b4,14,48),(52817,18,35),(54307,18,45),(27275,22,31),(0x44b6d,22,48),(30047,22,53),(0x45896,23,45),(0x13c24f,24,36),(6416,24,39),(0x2edab,24,40),(0x1ea22,24,44),(0x60421,24,46),(0x36639,24,47),(0x10d914,24,53),(22853,27,48),(0x871a1,28,36),(0x2623a,28,47),(0x34d88,29,45),(8824,29,48),(872,31,31),(11362,31,39),(0x4d897,31,44),(0x7fab5,31,48),(4543,32,36),(9812,32,37),(0x8f6db,34,46),(0x9b8f4,35,37),(0x3e0d2a,35,51),(25882,36,43),(0x1fb725,36,49),(0x2c2cc8,36,50),(2512,37,43),(7244,38,40),(4522,38,44),(1173,39,43),(26114,39,44),(6490,39,48),(0xed95c,40,44),(0x2cb3d,40,47),(0x32d76,40,48),(0x192ee,43,53),(0xaf35d,44,44),(0x165b56,44,48),(0x30c3a,45,49),(0x46bf2,45,51),(0x3e5fa,46,48),(0x37507,46,49),(0xe7604,46,50),(0x6ee58,46,53),(32515,49,53),(56253,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(742,![9,-3,-15,5,16,-2,-18,9,-26,-31,0,40,33]),(890,![10,-1,40,-5,-37,5,30,-26,-16,-14,-16,14,13]),(914,![40,4,7,12,-12,13,-14,8,-2,-16,24,-28,4]),(386,![8,14,-7,13,8,3,-8,-7,-23,24,-40,-26,23])]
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
theorem conclusion : AffineWireTree.Solves t1280 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1280

namespace W113Vega13.C04.N1286
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1286
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1286.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x49cbffff4dda3949900,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c020a36052d0a23041d020e040d0f0d]⟩,⟨2,0x4aa14e4b12370877d4a,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13302053614240a23021f021d021b040e0f0f]⟩,⟨2,0x99cf0ffcd423272410,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012d02]⟩,⟨2,0x2979a7d36a2b680c,0x110211000111,[.raw 2 0x35f5fd5 19 0x53614240a23021f021d021b040e0f0f013302]⟩,⟨2,0xaab633bc2b76543e3e,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x13302053614242823021f021d021b040e0f0f]⟩,⟨2,0x2a5fb4453092d8d60,0x1000100112101,[.raw 2 0x1fdf5dd 8 0x12c020004013102]⟩,⟨2,0x17630ef86c54e128572,0x1000010101120,[.raw 2 0x1ff775f 24 0x132020329012702261e21661d0a1b141a0a160a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1286.length) := [(0xda801c768a8a62658,0,18),(0x1a7bd0ab3e5bc785c0,0,26),(0xdd0dbf2535e179669d0,0,33),(0x1389191c9c5b8416e24,10,13),(0x25fe8669038d3a8d084,13,13),(0x65701a77186bd5aeba8,13,34),(0x4d39b651b4a08ea9660,13,35),(0x220eaafe3450f61ee88,13,36),(0x92583c1c46ae8416eba,13,45),(0x42652afea11564b3d94,13,46),(0x335627ed8c0aef5c20e,13,47),(0x443f85d5b1df18a929e,13,51),(0x28a960790df16306b22,13,52),(0x3765cc2110766506ec,14,14),(0x35913642301da5afb4,14,18),(0x2b845ef3afc1097cd4,14,22),(0x413534b0889c5320d4,14,32),(0x896b80ca7a3a451a768,14,35),(0x1e476a34027039168,14,43),(0x82465cf67c07683941a,14,44),(0x1acfadf3a8731fcec18,14,51),(0x643eb9635d4a7ea268,15,15),(0x3099a0da51ccdf3984e,15,44),(0xfa9ccf78693a3c9604,15,46),(0x34c85f7a2da374d52c,15,50),(0x115a5dec4f76438222b0,16,35),(0x7ff12524de5bd9eb004,18,35),(0x2ec8ca81b70d7b001f8,18,44),(0x3cdd7d7e58b5857e46,18,51),(0x27d1ef9a5bdf4ab21c,18,53),(0x77c8f60ce68b2b8b548,20,35),(0x2ee0f530704499f3a06,22,44),(0xdb35bb56803de59ee,22,50),(0x1159f3d2ddacc8bfbf38,23,35),(0xfa2de36a2ddcce73d8,23,45),(0x1a865c725eb098de0,24,34),(0x4d866f5d9f1014e4c3c,24,35),(0x8054b2531c5b137f82c,24,51),(0xd432e392f584c6f0,25,51),(0x48073bbeb3a17a9e91c,26,35),(0x3ec6192f70a5d535b4,26,52),(0xae5650c68d69910614,28,36),(0x1eabadba1018335a40,28,42),(0x350c2061fa9ac6ae1b8,29,29),(0x5aa6e2ebe1b9a918500,29,36),(0x14a26444028efb9a24,29,41),(0x490ae66693e9bd780d8,29,54),(0xaac2b74a8f1f048d50,31,31),(0x2b6d10b96236508bc4,31,47),(0x95b4892017f25e3191e,31,54),(0x2e10aea65b4d3782bb8,32,44),(0x37f2184bbc51822288,32,52),(0x35641531f78db30a370,33,35),(0x6ebcc4ab57367979d9a,33,47),(0x6db9286de4d2887ab46,33,50),(0x6c6c1dc0e1ba2a79a04,33,52),(0xb9311115335c9b0,34,41),(0x153849f5188d4718,34,43),(0x77c76cea9898f4e71a,35,38),(0x4decc989fd9d7aaca,35,39),(0x2ef9dc2a91dd3b81f072,36,45),(0x65855077ff22479aa8,36,49),(0x2ab4230c62d7d15efa28,36,54),(0x832ac443a3daeb981,38,51),(0x1093f9c77b2e5f8ac,40,54),(0x87919750fa74b3d989,41,54),(0x36341666cdcfbfdee,42,43),(0xa3fa7ea01c8f9ab942,42,54),(0x6914f4dbd494862,43,43),(0x4ae49f3dd553ab42f0,43,44),(0x20d894282d59e8ae9,43,47),(0x2edbfc7d60d08eafcdc,44,44),(0xc7af2a1b6ca09969cbd,44,46),(0x19c491f8790bb405d9c,44,53),(0x2704d1819fc9111a7f9,45,50),(0x2607109274a681ecf6,45,52),(0x84fe2e4de9cb8a0d9a,46,50),(0x4bd30480199891aa82,47,54),(0x658c3db7f69bb1450d,50,53),(0x1059667049c8d124e5b8,51,53),(0x2179d012afad1762a6,52,53),(0x770596d350259a0a680,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1286 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1286

namespace W113Vega13.C04.N1287
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1287.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 3 → CachedRows.Data := ![⟨2,0xc32ad,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020136020704]⟩,⟨2,0x211bc,0x1000010101120,[.raw 2 0x1ff775f 24 0x132020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,64983,0x110110001120,[.raw 2 0x35d7f5f 28 0x130025f36052e642c042b0220281c5019021602150413020d01d217]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1287.length) := [(1787,0,0),(3691,0,1),(3696,0,2),(3604,0,3),(3596,0,4),(3600,0,5),(3561,0,6),(3612,0,7),(3576,0,8),(3595,0,9),(3585,0,10),(3564,0,11),(3618,0,12),(0x338ea,0,16),(0x4c71d,0,18),(0xba349,0,22),(0x29bb8,0,31),(0x802c5,0,33),(0x26531,0,39),(90085,0,49),(0x1d73a4,0,50),(0x12213d,0,52),(1785,1,1),(4929,1,2),(3166,1,3),(1587,1,4),(3403,1,5),(5384,1,6),(4144,1,7),(2157,1,8),(3050,1,9),(5028,1,10),(4833,1,11),(3581,1,12),(1588,2,2),(3231,2,3),(3900,2,4),(3159,2,5),(2238,2,6),(3039,2,7),(4590,2,8),(4049,2,9),(3225,2,10),(4208,2,11),(2946,2,12),(1875,3,3),(3945,3,4),(3820,3,5),(3387,3,6),(3872,3,7),(3681,3,8),(3780,3,9),(3954,3,10),(3759,3,11),(3633,3,12),(0x91b90,3,54),(1780,4,4),(4864,4,5),(4469,4,6),(4437,4,7),(2854,4,8),(3715,4,9),(4163,4,10),(3058,4,11),(4350,4,12),(0x56d41,4,34),(0x3e6d9,4,47),(0x52af3,4,49),(2145,5,5),(2052,5,6),(3165,5,7),(4715,5,8),(4402,5,9),(2352,5,10),(2687,5,11),(3559,5,12),(1946,6,6),(3227,6,7),(3760,6,8),(2519,6,9),(3149,6,10),(3490,6,11),(3804,6,12),(1412,7,7),(4700,7,8),(3502,7,9),(2380,7,10),(2795,7,11),(3621,7,12),(0x200b03,7,35),(0x3b4c5f,7,40),(0x1a0a8,7,47),(1238,8,8),(4135,8,9),(4923,8,10),(3752,8,11),(3828,8,12),(2169,9,9),(3518,9,10),(3609,9,11),(3309,9,12),(1113,10,10),(3209,10,11),(3037,10,12),(0x1e3df5,10,47),(0x485b8,10,51),(2091,11,11),(2714,11,12),(7978,11,52),(2082,12,12),(0x1ac48,13,34),(0x51948,13,45),(79892,13,49),(394,13,51),(0x73b32,14,45),(3873,14,49),(0x5355a,14,52),(0x4254d,15,45),(0x3dd4c,21,49),(0x163c9c,23,35),(0x95a7e,23,44),(0x2c208,23,48),(45843,23,53),(98776,25,49),(0x316a3,29,50),(58751,29,52),(0x34a06,31,34),(10818,31,47),(0x2d928,31,51),(0x20c1f,32,34),(0x141d00,32,36),(17764,32,42),(0x7b7ad,32,45),(17572,32,49),(0x1b6eb,32,50),(0x12668e,32,51),(67656,32,52),(48386,32,54),(0x7041d,33,34),(0x1aadb,33,45),(80091,34,43),(0x22afd5,34,53),(0x46d472,35,36),(76194,35,42),(0x54234,35,47),(0xd7a5d,35,49),(0x3eacd5,35,54),(0x164451,36,40),(5632,36,43),(0xcd7e0,36,44),(0x334411,36,53),(0x64d8e,40,47),(0x51297,40,48),(1954,42,43),(0x1b7b8,42,44),(19361,42,48),(61618,43,47),(14273,43,49),(0x1ca1d,43,52),(17602,43,54),(0xc4b25,44,49),(0x9b3cd,45,53),(0x20c37c,47,48),(0xdde6f,47,53),(0x5b554,48,50),(0x236653,48,52),(0x12d2bc,49,53),(0x22b56d,50,53),(0x10f625,51,53),(0xcaafd,52,53),(0x22c748,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(982,![0,9,-40,-15,30,-2,-10,18,-3,-16,12,6,18]),(3015,![0,33,8,-20,-20,-16,-2,23,-40,20,15,11,-10]),(5995,![0,6,-20,-3,13,1,-9,4,-2,-5,7,-3,4]),(2371,![0,0,2,-13,-3,19,9,7,-40,-9,-1,21,5]),(481,![0,1,40,8,-25,8,-29,-18,15,33,-7,17,-34]),(1109,![0,6,-40,-8,23,-5,-7,-1,-19,-15,12,15,31]),(1538,![0,35,-19,4,23,-25,-25,-29,40,4,-37,-12,-13]),(4004,![0,39,8,-5,-26,-40,25,-8,-15,-17,11,26,-14])]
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
theorem conclusion : AffineWireTree.Solves t1287 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1287

namespace W113Vega13.C04.N1288
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1288.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x352e2186936ecdac,0x1000200111100,[.raw 2 0x1fff55f 19 0x12c020a3505310a22041b02180217020d0f0f]⟩,⟨2,0x12b33a9255cf5f2,0x1000210111100,[.raw 2 0x1ff755f 10 0x12c0207040135020904]⟩,⟨2,0x68f4c43d69eeeb2,0x111211000011,[.raw 2 0x3575ff5 19 0xa3505310a22041b02180217020d0f0f012c02]⟩,⟨2,0x1e99fd2e1c8a214,0x111201000011,[.raw 2 0x357dff5 10 0x135020904012c020704]⟩,⟨2,0xe8c38f196639844,0x1001010111120,[.raw 2 0x1f7755f 28 0x32334b31192f192e072b022905265a1a14190a141e0f029317013502]⟩,⟨2,0x38a2e32ac2fe50,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013502]⟩,⟨2,0x4c2f47cd5d54ec8,0x110201000111,[.raw 2 0x35fdfd5 29 0x2ac3501962c062b012a0a213c203c1b3c0e02ac0003db130133020704]⟩,⟨2,0x1fd0029317d4ac14,0x110201000110,[.raw 2 0x35fdfd7 15 0x1935012b0126190701330207020006]⟩,⟨2,0x2e73b2416734db2,0x1001200111000,[.raw 2 0x1f7f57f 27 0x133021935012b32240a20021f0c1b0219020f0a0e5a0732005017]⟩,⟨2,0xb1538e2d58f277e,0x1001210111000,[.raw 2 0x1f7757f 29 0x13302070402ac3501962c062b012a0a213c203c1b3c0e02ac0003db13]⟩,⟨2,0x54731ba0da73b96,0x1001210111001,[.raw 2 0x1f7757d 15 0x13302070200061935012b01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1288.length) := [(0x87f3361924167a8,0,16),(0x16a818027b5cd290,0,18),(0x16a818027b5cd290,0,22),(0xc3d20d3260acbb2,0,42),(0x4bcdb8c7ff82188,3,14),(0x95f17987de610924,7,28),(0xa3fe729ff5854f62,7,52),(0x25d468e629f4638,13,13),(0xda0ee18375d35b80,13,35),(0x153a44c3dc0d0a,13,38),(0x3a01c2309dabfda8,13,46),(0x4a7a6f3f53337342,13,49),(0x718d24ee899ac522,13,51),(0x67ab34d98e940d68,13,53),(0x133da8fc568564c4,14,15),(0x1bb83cee19bfc4e,14,43),(0x89b3d0f651988f5e,14,44),(0x14d73d485c2d7756,14,46),(0x1ceb98f679ecadf4,14,48),(0x1cd2277d8adfaa84,15,15),(0x3891a3f5121ff20,15,31),(0x173b1b4cd2c687ac,15,32),(0x154c2941aaa015e2,15,45),(0x480d62b9db2f2a4a,15,46),(0x38aa89ce3b24feac,17,35),(0x1ffba628393491d0,18,35),(0x4241d507be0ad24,18,45),(0x30990daaa1f2b28c,20,35),(0x280d224bd266ddf0,22,35),(0x6a56c52559e7ab80,23,49),(0x1ddaf33ecc694258,24,24),(0x6f5d19de07ca7e90,24,34),(0x3b018dc5af37278,24,38),(0xf766571993a0d72,24,51),(0x82183361dc74bdd0,24,53),(0x18e5c955b92348e,25,49),(0x7f69f2d8cfb7d3b8,26,35),(0x6126750879578a4,27,27),(0xa7c68fa14a8fb44,27,29),(0x8b4cb408d6d8f16,27,49),(0xdc566292cd8075a,28,40),(0x124d43c9cddf8ad8,28,45),(0xbe4c4d97cd1ce54,29,29),(0xe0ba0893d832ca2,29,40),(0x69abbbe7e518454,29,49),(0x2525799e1dc62990,31,45),(0x5b4d420e4d5a212,31,48),(0x14ffb5773b5403b8,32,34),(0xf6be9dbb3cd917a,32,48),(0x398cf2d22267b7ce,32,50),(0x9ac2b5b4a3914cac,32,51),(0xf6ffdc8937a90530,32,53),(0xab8fc167d5aafffc,33,35),(0xb10c09fc0ff47ae,33,49),(0x5a10a1d9fa3bc46,34,38),(0x13acaaa6dd26e8e8,34,43),(0x15d74766f141319a,35,38),(0x979f30fdf0c403e,35,39),(0x4cb1d7d8c8c6f98,35,41),(0x1e3ebe48d9c7d74,35,42),(0x429842e5437cec,38,43),(0x55ee5cb46a50b30,38,49),(0x13fe506dd62a020,40,53),(0x26334e87a86653,43,43),(0x14a4b507260e34fe,43,49),(0x2b86085594abf01,43,50),(0x14f6e11e0dc9b52c,43,53),(0x10a48d716fc954663,44,44),(0x16842eda147ebd372,44,46),(0x470da2a080222ac3,44,50),(0xa5a494935b1b0da,45,52),(0x537baffbab11c918,45,53)]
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
theorem conclusion : AffineWireTree.Solves t1288 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1288

namespace W113Vega13.C04.N1290
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1290
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1290.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1742ad03870e240b8d6b74,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020134020a020706]⟩,⟨2,0x1243f0bc0822b92f06a368,0x1001210111000,[.raw 2 0x1f7757f 13 0x1330207041935012b012a1907]⟩,⟨2,0x90da0df56111247cd6ac0,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012d02]⟩,⟨2,0xa4a10e6ee49c2bad5ee1c,0x110101012001,[.raw 2 0x35dddfd 31 0x135024b34323301af326431042b032a012732234618321614120a0e02de19]⟩,⟨2,0x9ba3b15570dceec815626,0x110211000111,[.raw 2 0x35f5fd5 13 0x1935012b012a32071909013302]⟩,⟨2,0xbba0c860ff6bca5decaa4,0x110101021001,[.raw 2 0x35ddf7d 23 0x135020d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x7731cf59b656b7f50ccc4,0x111001020011,[.raw 2 0x357dff5 10 0x134020a04012c020704]⟩,⟨2,0x6e978266c378813364b6a,0x1001010102110,[.raw 2 0x1f777d7 31 0x4b34323301af326431042b032a012732234618321614120a0e02de19013502]⟩,⟨2,0x2002c468e808c04255e90,0x1001010120110,[.raw 2 0x1f777d7 23 0xd2b0129072602ac220a1a3c193c183c0d02c511013502]⟩,⟨2,0x2ef17a7f5f5dd1b9f190c,0x110201000111,[.raw 2 0x35fdfd5 13 0x1935012b012a19070133020704]⟩,⟨2,0x8224f055ec50fe92ad46,0x111011002011,[.raw 2 0x3575ff5 6 0x12d02012c02]⟩,⟨2,0x18e62b0e7fe6b40e29ac,0x1001001110021,[.raw 2 0x1f7d5fd 29 0x323519343233192e192c022b022a64230a1d1e190a15320c7d19013002]⟩,⟨2,0x1890e18cea7999eaea42a,0x1001100211000,[.raw 2 0x1f5fd7f 15 0x133021935012b012a32233207190b]⟩,⟨2,0x108c329baed00db6be340,0x101001010021,[.raw 2 0x377ddfd 21 0x1340232353232012b012932240a151e140a0f6411]⟩,⟨2,0x3defb6d0c801f8f35652a,0x101001020011,[.raw 2 0x377dff5 10 0x13402012c020a020706]⟩,⟨2,0x696b3fcc52a0f32b923e0,0x1010110101120,[.raw 2 0x1dd775f 21 0x32353232012b012932240a151e140a0f6411013402]⟩,⟨2,0x8cb2259a39cd5200224e,0x1001010101120,[.raw 2 0x1f7775f 36 0x4b34323301af326431042b032a012732234618321614120a0e02de191935012b01291907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1290.length) := [(0xf55e3f139bf92fbe12a0,7,41),(0x451f31232a3244c4a9b82,7,42),(0xc4e3413e6a54f247efe90,11,15),(0xa17d6193d71ec63ee739c,13,14),(0x14076cbe6bffe3c24c4674,13,18),(0x1924e0734cde0a67cebc28,13,35),(0xcbcd74019ef69e4a31122,13,49),(0xd27682d6677e8e41cba54,13,50),(0x2371f8bfdf6e31797138ce,13,52),(0xc9f4dfed3cbcc516b7b54,14,15),(0x80c3812199545569db48c,14,22),(0x2c215a2589c1a5fd9c0c0,14,32),(0xb87e1df2b4f0fac98c224,14,35),(0x29d67fc1517762f0147a,14,43),(0x16def5144bdc8f121e06e0,14,44),(0x1dde654bb4a04fdf8449ec,14,50),(0x6bce599826bb17f6f005c,15,18),(0x3818393b9d317dbe4953ac,15,50),(0x3ab7986c8f734d812c402,15,52),(0x45372fffcab1abb8fde4f4,16,35),(0x2915edff91e82c1fcc08e8,16,53),(0x763e941eabfb1363df6cc4,18,35),(0x130e2cb8a676062449e10,18,43),(0x154db807f8cb2ddfe207b8,18,44),(0x3555a32104ae3051cf8860,20,34),(0x21955af481b322291210de,20,49),(0x6b39810c4e55dd2bfa1c,21,42),(0xc4e3413e6a54f247efe90,23,34),(0xab7e89a9a836ea9fbe02,23,41),(0x8c46039ca4a768f45f00c,23,49),(0xfdb2c671bd7fccf42d98c,24,24),(0x49e1b6d641931f819c31e0,24,34),(0xe0a94934aa063a6cb73cc,24,37),(0x68ad0a5888f8f75653be,24,38),(0xa1bc5e4eebe81b078fa0,24,42),(0x2cb3ef4df7ea292289e3ec,24,47),(0x3fe3227e2c9e01421e2ea,24,49),(0xfe9fb9da244bafe9e574,25,42),(0x2642cbed87d69e2ac64bcc,26,50),(0x1570d8b3f44756c3a18d7c,27,37),(0x3c5018c64aa8d278e6e2,27,42),(0x4c008b2203f40eded68ce,27,49),(0x52f04d28f784aafb94ab34,28,36),(0x42f28a80966a56297309e,28,51),(0x5de1e6139432dc656957c,30,36),(0x29d462fd6f7cefd0670c4,30,48),(0x13f82080c342ccd3b0cd74,31,48),(0x8c0c5d1eb7a7eafa4d09a,31,50),(0x665d76ab6546a06c12c20,32,36),(0x4a60d14df36c3e7940af6,32,42),(0x6c494de05f8459e0aa2222,32,53),(0xd4fd85cefe97696ba78e0,33,34),(0x329c9882390fdf8d600168,33,35),(0xb0657a79d0632a8327114,33,53),(0x5aacca0ec7d15e2158900,34,42),(0xd333d4c8fb2b6d5de06a,36,42),(0x67992e5d5f1650b5e1629,38,50),(0xcd044d3c583db2338ef0e,38,51),(0xb10dbd3322cdccd107ab,39,52),(0x174fe10d951c515d52ca,40,41),(0x593e6d86b3617067eec0,40,42),(0x495dbe101d4d49261f9c4,41,45),(0x1a2efffa80ff8efedcb58,41,49),(0x399dadee731add0374ea0,41,52),(0x56240231876d9ff14df7,42,43),(0x68d2a3a63698c45bb3e2,43,43),(0x77cfb8b27a81928f5b9f7,43,47),(0x3e45dc760a6b179c94f1b,43,48),(0xb30c6eb3b6a48c2e446e,43,50),(0x8d0995591a4a509339b39,43,51),(0xe2593b9a6e1fe00edb13,43,53),(0x20e8c6d1fbc00e69b6a140,44,52),(0x282e03d564c876746b8c7f,51,52)]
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
theorem conclusion : AffineWireTree.Solves t1290 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1290

namespace W113Vega13.C04.N1291
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1291
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1291.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x59fd8,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020134020a020706]⟩,⟨2,20160,0x1001010200111,[.raw 2 0x1f77fd5 10 0x135020004012f020a04]⟩,⟨2,0x3408d,0x1001010200110,[.raw 2 0x1f77fd7 10 0x13502012f020a020006]⟩,⟨2,0x1b918,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040134020a04]⟩,⟨2,11561,0x111001020011,[.raw 2 0x357dff5 10 0x134020a04012c020704]⟩,⟨2,0x28024,0x100101211000,[.raw 2 0x37ddd7f 10 0x12f020135020a020006]⟩,⟨2,68244,0x111011020011,[.raw 2 0x3575ff5 10 0x134020a020706012c02]⟩,⟨2,41506,0x110101011020,[.raw 2 0x35ddd7f 16 0x1340131012c0224020a0a0135020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1291.length) := [(0x137689,0,0),(4625,0,1),(4394,0,2),(5007,0,3),(0x3b65a2,0,4),(4919,0,5),(4014,0,6),(0x2ac6f,0,7),(4271,0,8),(4678,0,9),(0x23896e,0,10),(4263,0,11),(4704,0,12),(0x686309,0,35),(0x5836d2,0,36),(0x9fe5d,0,44),(0x2cb19d,0,51),(2387,1,1),(3982,1,2),(3737,1,3),(4756,1,4),(4474,1,5),(4916,1,6),(4836,1,7),(4712,1,8),(4341,1,9),(4784,1,10),(4025,1,11),(4361,1,12),(2770,2,2),(5761,2,3),(4133,2,4),(4495,2,5),(4099,2,6),(3953,2,7),(4802,2,8),(4771,2,9),(4324,2,10),(5171,2,11),(4289,2,12),(1993,3,3),(4317,3,4),(3269,3,5),(5862,3,6),(3427,3,7),(5264,3,8),(4238,3,9),(5077,3,10),(6266,3,11),(4141,3,12),(2534,4,4),(4466,4,5),(4718,4,6),(4920,4,7),(3720,4,8),(4093,4,9),(4427,4,10),(4584,4,11),(5247,4,12),(1978,5,5),(5522,5,6),(4258,5,7),(5281,5,8),(4462,5,9),(5142,5,10),(4762,5,11),(4048,5,12),(1532,6,6),(5217,6,7),(3484,6,8),(4722,6,9),(3860,6,10),(3820,6,11),(5311,6,12),(2404,7,7),(4345,7,8),(4152,7,9),(4729,7,10),(4356,7,11),(4743,7,12),(0xecb4f,7,14),(0x4e7e40,7,34),(0x42767,7,37),(8868,7,42),(0x2826b1,7,45),(0x20f6ab,7,51),(2748,8,8),(5468,8,9),(4470,8,10),(3754,8,11),(3571,8,12),(2449,9,9),(4849,9,10),(4519,9,11),(3794,9,12),(2038,10,10),(3879,10,11),(4483,10,12),(33964,10,22),(0x10d1df,10,34),(0x2ee323,10,36),(0x8e2a0,10,50),(0x37fd67,10,51),(2645,11,11),(5228,11,12),(2744,12,12),(0x251bd,12,35),(22054,13,13),(32265,13,45),(0xa9f3c,13,49),(0x1bb6b,14,32),(0x14780c,14,35),(0xaa5cb,14,36),(0x42e19,14,40),(9423,14,43),(0x530d6,14,44),(0x6d70f,14,46),(0x40a75,14,50),(0x2050b,15,50),(0x2262d,21,48),(8245,23,32),(0x28c3e,23,52),(0x2490bf,24,36),(0x3a8eb,24,40),(19103,24,47),(0xa224d,24,50),(0xabe27,24,51),(2627,25,45),(79282,25,49),(27913,27,31),(0x2a167,29,49),(91333,31,31),(56159,31,32),(0x46295,31,48),(0xbed77,32,36),(65100,32,37),(0x856de,32,47),(0x2c984,32,50),(0x7191f,32,51),(35864,34,45),(0xe6962,34,46),(0x11dfc5,34,49),(0x2e7af5,35,36),(0x2189e8,35,51),(8156,36,43),(0xfb734,36,45),(0x96d8e,36,48),(0x5f9238,36,52),(0x31659,37,52),(32398,38,44),(23421,38,47),(0x4021c,40,48),(1141,42,43),(1560,42,52),(70696,43,50),(62335,43,51),(0x703ff,44,44),(0x1ef4ca,45,51),(92555,48,50),(71026,49,49),(0xb31bf,49,52),(0x4af21,50,52),(0x26f834,51,52),(0xc4ca3,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1452,![0,20,-21,-28,-9,13,-5,10,25,14,9,-40,-25]),(42298,![0,2,-4,-3,3,0,2,3,-4,-2,0,-1,3]),(295,![2,16,-37,-28,31,-2,15,29,-40,-24,-2,-11,35]),(896,![1,-40,-4,15,3,22,24,30,17,-7,3,-9,0]),(1020,![3,4,-4,5,7,2,20,-13,-1,-3,-40,-7,-15]),(747,![14,-9,5,-38,2,-27,40,-13,18,-10,18,21,-10])]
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
theorem conclusion : AffineWireTree.Solves t1291 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1291

namespace W113Vega13.C04.N1296
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1296
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1296.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x43ffd,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020133020904]⟩,⟨2,95729,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c021937053505330a310a220a1d041c061b0419060d2315]⟩,⟨2,0x33da1,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13402012f02]⟩,⟨2,43591,0x110011000211,[.raw 2 0x35f5ff5 8 0x13302012c020904]⟩,⟨2,0x21965,0x1000010101120,[.raw 2 0x1ff775f 24 0x132020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,43805,0x200101111000,[.raw 2 0x3fdd57f 6 0x12f02013402]⟩,⟨2,0x2dfe9,0x111101010021,[.raw 2 0x355ddfd 24 0x329012702261e21661d0a1b141a0a160a12029813013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1296.length) := [(3629,0,0),(6787,0,1),(7039,0,2),(6837,0,3),(6747,0,4),(6721,0,5),(6707,0,6),(7909,0,7),(7206,0,8),(7261,0,9),(7207,0,10),(6741,0,11),(7413,0,12),(0x116fd7,0,34),(0x5ac1a,0,36),(0xb4404,0,37),(0xf222f,0,49),(3572,1,1),(7016,1,2),(7118,1,3),(6913,1,4),(7339,1,5),(7417,1,6),(5868,1,7),(6580,1,8),(6563,1,9),(6818,1,10),(7304,1,11),(6638,1,12),(3225,2,2),(6650,2,3),(7619,2,4),(6391,2,5),(6201,2,6),(8006,2,7),(7450,2,8),(7427,2,9),(6812,2,10),(6922,2,11),(7360,2,12),(3359,3,3),(7570,3,4),(6505,3,5),(6429,3,6),(7290,3,7),(7312,3,8),(7315,3,9),(6716,3,10),(6948,3,11),(7122,3,12),(3048,4,4),(8101,4,5),(8425,4,6),(4760,4,7),(6073,4,8),(6042,4,9),(7025,4,10),(7195,4,11),(6066,4,12),(3090,5,5),(5864,5,6),(7481,5,7),(7390,5,8),(7381,5,9),(6619,5,10),(7135,5,11),(7193,5,12),(2752,6,6),(7909,6,7),(7541,6,8),(7548,6,9),(6533,6,10),(7149,6,11),(7281,6,12),(4407,7,7),(7188,7,8),(7261,7,9),(8082,7,10),(5724,7,11),(7422,7,12),(3392,8,8),(6749,8,9),(7362,8,10),(6626,8,11),(6818,8,12),(3404,9,9),(7351,9,10),(6597,9,11),(6873,9,12),(3589,10,10),(6724,10,11),(7338,10,12),(0x10e6c7,10,36),(0xa7e35,10,47),(3751,11,11),(6932,11,12),(3723,12,12),(0xc633e,12,14),(0x2685c,12,24),(0x8d590,12,25),(68667,12,42),(1343,12,43),(0x26a334,12,53),(0x232f05,12,55),(64582,13,34),(58142,13,46),(0x3695f,14,44),(0x1b13d,14,50),(12132,18,25),(0x39084,18,29),(0x40aaa,18,35),(40,18,43),(0x2191b,18,46),(0x2b563,18,51),(0x5494b,18,55),(0x1b631,20,55),(25319,21,36),(0x1bdb5,22,47),(0x5b34b,22,50),(0x190da,22,53),(0x219a5,22,55),(47738,23,23),(29151,23,24),(0x21a55,23,29),(0x81cf8,23,34),(2933,23,41),(0x1c0f7,23,46),(69014,23,52),(0x65054,24,36),(6528,25,44),(97946,25,46),(42647,25,49),(55580,27,50),(0x1362a0,28,36),(2477,28,47),(67741,28,50),(0x2c9d05,29,36),(0x54a90,31,50),(0x12b383,32,36),(0x5bfea,34,36),(63782,34,51),(0x26e82,34,53),(0x129166,34,55),(65033,35,37),(26540,36,43),(0x304d1f,36,51),(0x86332,36,52),(0x97e7a,36,53),(0x39d969,36,55),(52766,37,40),(13400,37,43),(0x85070,37,50),(0x85610,37,51),(0x1d38b,37,53),(0x5fd47,40,49),(0x37664,40,50),(5839,42,49),(31585,42,50),(0x256d81,44,47),(0xc5e86,44,50),(13957,44,53),(0x103454,44,55),(0x9e8ce,46,52),(0xb9d50,46,55),(0x2deac,47,49),(0x69be3,49,51),(0x34ef4,49,53),(0x48d3c,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(344,![5,-11,23,14,-40,27,39,-25,-14,-14,11,-8,-9]),(667,![5,-13,7,-1,-15,-2,3,40,15,15,12,-30,-7]),(66999,![2,-1,0,3,-2,3,2,0,-4,-4,1,3,-2]),(365,![20,-13,0,33,-22,30,18,-4,-40,-40,13,27,-15]),(440,![25,-15,-28,-20,40,17,-30,11,-3,-3,24,8,-10]),(1576,![20,-14,8,0,-24,-2,-1,40,6,7,15,-7,25]),(31091,![3,1,0,2,3,-4,0,-1,-2,-1,-1,-1,3])]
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
theorem conclusion : AffineWireTree.Solves t1296 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1296

namespace W113Vega13.C04.N1297
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1297.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,31675,0x111011000211,[.raw 2 0x3575ff5 8 0x133020904012c02]⟩,⟨2,0x24c21,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020137020704]⟩,⟨2,0x1f80d,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13402012f02]⟩,⟨2,0x40724,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020133020904]⟩,⟨2,0x1c92e,0x110010001121,[.raw 2 0x35f7f5d 21 0x1350219371931642c012b01271925141d1e194b11]⟩,⟨2,86729,0x200101111000,[.raw 2 0x3fdd57f 6 0x12f02013402]⟩,⟨2,0x190b1,0x111101010021,[.raw 2 0x355ddfd 24 0x329012702261e21661d0a1b141a0a160a12029813013202]⟩,⟨2,30703,0x110110001120,[.raw 2 0x35d7f5f 19 0x130020a37052e0f2c1423021d0619020e140f]⟩,⟨2,87707,0x1000010101120,[.raw 2 0x1ff775f 24 0x132020329012702261e21661d0a1b141a0a160a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1297.length) := [(7088,0,0),(14103,0,1),(14191,0,2),(14332,0,3),(14021,0,4),(13895,0,5),(14075,0,6),(13857,0,7),(13727,0,8),(14567,0,9),(13926,0,10),(14762,0,11),(14625,0,12),(0x11b929,0,34),(0xe8d8d,0,49),(7194,1,1),(13946,1,2),(14063,1,3),(14283,1,4),(14421,1,5),(14231,1,6),(14156,1,7),(14500,1,8),(13908,1,9),(14287,1,10),(13809,1,11),(13276,1,12),(7154,2,2),(14393,2,3),(14075,2,4),(14126,2,5),(14034,2,6),(14332,2,7),(13900,2,8),(14274,2,9),(14248,2,10),(14173,2,11),(14465,2,12),(6848,3,3),(14183,3,4),(13913,3,5),(14483,3,6),(13765,3,7),(14169,3,8),(13473,3,9),(13649,3,10),(14480,3,11),(15022,3,12),(7058,4,4),(14183,4,5),(14057,4,6),(14302,4,7),(14221,4,8),(14445,4,9),(14265,4,10),(13974,4,11),(13858,4,12),(7017,5,5),(14203,5,6),(13919,5,7),(14392,5,8),(14229,5,9),(13791,5,10),(14052,5,11),(13940,5,12),(7014,6,6),(13973,6,7),(13901,6,8),(14464,6,9),(14064,6,10),(14460,6,11),(13937,6,12),(7420,7,7),(14576,7,8),(14582,7,9),(14444,7,10),(13287,7,11),(14298,7,12),(0x6ca42,7,23),(7254,8,8),(14747,8,9),(14382,8,10),(13367,8,11),(13161,8,12),(6598,9,9),(14586,9,10),(13569,9,11),(14542,9,12),(7030,10,10),(13738,10,11),(14612,10,12),(0x3579a,10,18),(0x2fb03,10,24),(0x4b914,10,34),(0xe9134,10,36),(0x16e104,10,37),(0x2b87cb,10,47),(0x1d06f0,10,53),(7828,11,11),(15109,11,12),(7750,12,12),(0x37b97,12,13),(0x3859ac,12,35),(0x117ff9,12,51),(11636,13,23),(0x68503,13,34),(0xed974,13,44),(0x54a91,13,46),(0x2c3aa,14,49),(0x3433d,14,50),(58479,14,55),(45224,15,44),(0x53963,22,50),(0x2ab45,22,53),(81951,23,24),(26588,23,25),(1175,23,29),(0x8279a,23,34),(81531,23,51),(0xea18c,24,36),(0x264bf,24,44),(8655,24,46),(0x3118d,24,49),(0x3e933,24,50),(0xb0d86,24,55),(39110,25,37),(6570,25,41),(0x5d5cd,28,36),(0x20b83,28,47),(0x145f9b,29,36),(12716,29,41),(10649,29,55),(0xe3c01,32,36),(0x151e4e,34,35),(0x45bf4,34,40),(0x53e90,34,44),(2105,34,51),(0x24707e,35,36),(0x40c8c,35,37),(0x5058b,35,50),(0x87fde,36,51),(0x278dfb,36,53),(43159,36,54),(0x3dc1f,37,40),(47284,37,43),(0x93862,37,51),(31166,38,50),(0x478fc,40,49),(3933,42,49),(7609,43,44),(3392,43,50),(13187,43,55),(0xa3dc9,44,44),(0xbab90,44,47),(0x1cd51f,44,50),(0x117a42,44,54),(95107,46,51),(94546,46,52),(12833,46,54),(0x55241,49,51),(0x9ac64,49,53),(0x5d6f6,49,54),(0x11fae5,50,51),(0x4fb53,50,53),(0x1782e7,51,55),(65703,52,55),(93458,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(991,![16,-15,5,14,-7,-6,4,-17,-26,-7,-6,40,35]),(55144,![1,1,-3,0,4,-1,-3,1,0,-1,0,1,0]),(280,![26,-23,-5,27,0,29,3,16,-5,-32,40,-1,-21]),(1968,![3,-18,13,-5,2,-13,-10,37,-1,21,25,-21,40]),(892,![12,-2,5,-31,9,-3,17,-3,20,-40,-5,-8,19]),(4576,![4,0,-3,-2,0,0,3,1,-1,3,-1,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t1297 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1297

namespace W113Vega13.C04.N1298
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1298
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1298.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x392b327e989757792e694e4,0x2111011000011,[.raw 2 0x3575ff5 10 0x1360134012f06012c02]⟩,⟨2,0x664fc37c49a7e06c364d84a,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201360134012f06]⟩,⟨2,0x182ab5ebafb2e27850eb1a8,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02053605350533052f0a23041d0418020d0a11]⟩,⟨2,0x15b555a370ad12e2c4f49c,0x1011012000011,[.raw 2 0x1d77ff5 28 0x1360246334b2f032b1e20021b021a1a1802171c120211020f019617]⟩,⟨2,0x18d31828d30152486a7fdf4,0x111011020011,[.raw 2 0x3575ff5 21 0x53605350533052f0a23041d0418020d0a11012c02]⟩,⟨2,0x32528f03b042028f5106558,0x1011010200111,[.raw 2 0x1d77fd5 21 0x53605350534052c1422021d021806151411012f02]⟩,⟨2,0x357b70f212e4441e58b1600,0x110012000111,[.raw 2 0x35f7fd5 12 0x133020136012f012c020908]⟩,⟨2,0x3576565ec92236e4ea185c2,0x100102111100,[.raw 2 0x37df55f 28 0x46334b2f032b1e20021b021a1a1802171c120211020f019617013602]⟩,⟨2,0x21b1781963884fe1c1845f6,0x100101211001,[.raw 2 0x37ddd7d 15 0x12f0200041936012b012632221909]⟩,⟨2,0xc938d877c5cb8f83d11cc0,0x100100111120,[.raw 2 0x37df55f 26 0x37305f2f062b5022101d061c161a06131012160f019615013602]⟩,⟨2,0x3ace3d9a23efaf41bd9f946,0x1000010101120,[.raw 2 0x1ff775f 24 0x132020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x1c78b1ba7cc64a66858cae4,0x1001010101120,[.raw 2 0x1f7775f 25 0x132020904053605350533052f0a2c14240a23081d020d1413]⟩,⟨2,0x661110837684bc4a1b3f0c,0x1001001110021,[.raw 2 0x1f7d5fd 25 0x1936052e1e2c012b3c230c1d0c19021502130a124115013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1298.length) := [(0x3494f05a91007ddbebb45ec,13,13),(0x7310c5c04a53ea7d71272a,13,46),(0x7328fe38318a81c384f35e,13,47),(0x2bd318aee8cf6b35d757a98,14,14),(0x4d3d4b74f018125b514178c,14,18),(0x7d84bb3a2868fae810722fa,14,49),(0x856e13ebddcbb897a7d1b7a,15,53),(0x68e932a4024fa352b375372,16,44),(0x3b8c202067c232fa1aa388,17,47),(0x4fb8c9d912108dabce65d44,18,18),(0x787ad5ff0fa649c73e20f8,18,43),(0x571ab2eb0a68a3a65446b88,18,47),(0x2e41f5d7d88925626720d8a,18,50),(0x8623f9512bddaae90b4683c,19,44),(0x7bead307e20544fda5e34d4,20,24),(0x132aa27c9e32c845712cbe4,20,40),(0x3a5a8a7d118593c41bd1f14,20,51),(0xc28e8e40f1be0784fe2a778,21,34),(0x26263c7d14df3c133c6d468,21,53),(0x81f2b605a4e57331e2c604c,21,54),(0x8ed0856412b0fbec14b0e6,22,50),(0x13d26a23f777ef8da2e14a30,22,53),(0xef30231669759cea97530,23,28),(0x1ba432a1aceb726e5f455f8,23,29),(0xe435f9bde7860379e94fab4,23,34),(0x22b51f965a2e32e931b3cc8,23,53),(0x118c8a21b1c0138d33720bc,24,24),(0x53dd57a7bf19cec4ee2db0,24,28),(0x97189ac36e5ef6f33c857b2,24,40),(0x586a76742a9e9470185c4c,24,41),(0xc83fe1f08c95b3b79fcf4,24,42),(0x1ea5264bf7bee32430a76ec,25,29),(0x1314e8267888282a8b72feb0,25,34),(0x3e7fdfdb51dd57e5c6f02,25,41),(0xad8417551d3f8a06b2de5d8,25,54),(0x5674e79b4d5a69a82c5d85c,26,34),(0xfc2d4957576275be43f68dc,26,36),(0x8fa6b785b3287d38cae7606,26,47),(0x9e05f5395ebbb44d50869b8,26,50),(0x9311c034c5f72f07fe9ccc,27,27),(0xf4808940bf6c450682f9ff4,27,36),(0x16aacfebe6fe64b1afa7c74,27,54),(0x5c79a53b7850250130af070,28,36),(0x5ff78b323c9c68009afde80,28,47),(0x6a61e4113edb2eef69ae016,28,50),(0x1a41cd8cabb85269066b194,29,29),(0xf25907bd80c5b0da55946c,29,41),(0xc33d811b888602b5934d8,29,43),(0x515680c36c2e5340c0390e6,29,49),(0xa873c18dfffa350defd9c4,30,53),(0x6529369489b0994ec3b880,31,32),(0x396216be19c02f4d89c397e,31,53),(0x6334eaa87ce11c988f2ea68,32,36),(0x7d64d1349d4f1b97705652,32,37),(0x9a663fd07d7c07c5cb10f4,32,42),(0xd4b12922d1792d3a597318,32,48),(0x22417c9c55fa22d5049a2cc,33,47),(0x9ad76375d3db12f7b571a38,33,53),(0x400291eb599922e63506568,34,38),(0x1290b5104c7f4a92c19095c,34,41),(0x192db136dc3681172bd260e,35,39),(0x21ddbd51b2db7c0ed636788,36,38),(0xc3e0024883ca0098810cce,36,41),(0x5f2a305f0f88be8bc96332,37,43),(0x345d4677dec04423ebed2d7,38,47),(0xedfed8c720127bff3908d3,38,53),(0x2a63ae619f706bbaad21896,38,54),(0xa3cbb6d6d4adc9d78bf7d,39,43),(0x6080fc77ea00501c834ba2,39,44),(0x2196701175a0d10fa714af,39,53),(0x715b810d1593f3d66088c0,40,41),(0x14c564c4faa70460ae0236f,41,44),(0x34626208d973f1cb554dd67,41,53),(0x29e568f6ba73a195960f13a,41,54),(0xc8d4b71902ec4962f4cb9,42,43),(0x2cf54ce522179df2d55930,42,51),(0x6677eee14eb81dce47e83d,43,44),(0x10b149c64cae93321af2cef,43,48),(0x52016935728fe59f039d635,46,49)]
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
theorem conclusion : AffineWireTree.Solves t1298 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1298

namespace W113Vega13.C04.N1299
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1299
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1299.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x6408f,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020133020904]⟩,⟨2,0x1ebc5,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13402012f02]⟩,⟨2,0x27f3a,0x110012000111,[.raw 2 0x35f7fd5 23 0x1330219350f31052e142c021f021c0217021602122313]⟩,⟨2,10979,0x1001102111000,[.raw 2 0x1f5f57f 23 0x19350f31052e142c021f021c0217021602122313013302]⟩,⟨2,0x22f63,0x111101010021,[.raw 2 0x355ddfd 24 0x329012702261e21661d0a1b141a0a160a12029813013202]⟩,⟨2,0x23c6c,0x1000010101120,[.raw 2 0x1ff775f 24 0x132020329012702261e21661d0a1b141a0a160a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1299.length) := [(4652,0,0),(10543,0,1),(10195,0,2),(10395,0,3),(11002,0,4),(9522,0,5),(9932,0,6),(9732,0,7),(10311,0,8),(9861,0,9),(0x459d4,0,10),(9498,0,11),(10487,0,12),(0xa1f43,0,34),(0x1556a2,0,49),(0x4cf28,0,53),(4950,1,1),(9942,1,2),(10158,1,3),(9931,1,4),(10213,1,5),(10116,1,6),(10609,1,7),(10172,1,8),(10349,1,9),(10388,1,10),(10077,1,11),(10066,1,12),(4934,2,2),(10966,2,3),(8474,2,4),(11301,2,5),(11562,2,6),(8939,2,7),(9317,2,8),(10566,2,9),(9386,2,10),(11239,2,11),(8606,2,12),(4241,3,3),(9922,3,4),(10524,3,5),(9602,3,6),(10697,3,7),(10913,3,8),(9301,3,9),(11319,3,10),(9767,3,11),(9192,3,12),(0xf56d4,3,50),(5793,4,4),(9753,4,5),(9395,4,6),(12321,4,7),(11046,4,8),(10577,4,9),(11150,4,10),(8830,4,11),(10230,4,12),(0x50a328,4,36),(5025,5,5),(10423,5,6),(8817,5,7),(9195,5,8),(9493,5,9),(9561,5,10),(10808,5,11),(10931,5,12),(5073,6,6),(9000,6,7),(9599,6,8),(9197,6,9),(10286,6,10),(11181,6,11),(10349,6,12),(5123,7,7),(10844,7,8),(9879,7,9),(9818,7,10),(9840,7,11),(11185,7,12),(0x2c674,7,22),(5110,8,8),(10733,8,9),(9914,8,10),(9812,8,11),(11166,8,12),(4934,9,9),(10247,9,10),(10509,9,11),(10766,9,12),(4608,10,10),(9543,10,11),(10705,10,12),(18570,10,18),(99391,10,23),(6024,10,24),(0x8472f,10,34),(0x13c3cf,10,47),(4563,11,11),(9319,11,12),(4169,12,12),(0x284658,12,35),(0x19873,12,46),(39856,13,18),(0x35102,13,34),(0x9b7b9,13,44),(0x58d40,13,46),(25225,14,49),(4823,14,52),(0x1d4e7,15,34),(12391,15,44),(60799,15,46),(0xa8137,18,35),(0x41b20,18,46),(43757,18,49),(44167,18,51),(55232,22,23),(89523,22,35),(17404,22,37),(67364,22,49),(0x6d679,22,50),(0x26bb8,22,51),(0x9d9fb,23,34),(73297,24,29),(0x2d2e5,24,34),(0xd5daa,24,36),(0x29961,24,46),(0x4503f,28,34),(0x1821ef,28,36),(0x2243d,28,49),(0x74a2c,29,36),(23680,29,47),(0x25405,31,49),(99585,32,49),(93046,32,50),(95074,34,35),(24826,34,38),(0xd7793,34,44),(0xaf57c,34,51),(0x3fb2b,35,36),(0x127375,35,44),(0x3f78f,35,48),(0xc1d7c,35,50),(0x86208,35,52),(9454,36,43),(73256,36,46),(0x1d49d,36,49),(0x512387,36,51),(28971,37,43),(0x784f3,37,51),(20416,39,51),(25513,42,49),(2721,43,49),(13522,43,50),(0x12c6b2,44,44),(0x16176b,44,47),(0x14a1aa,44,48),(0x29eac,44,50),(49246,46,47),(0x6678b,48,51),(0x5cce6,50,51),(0x64633,50,52),(0xad4c7,51,52),(0x853f9,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(20,![9,-3,-4,28,13,-10,-8,-19,-23,-18,1,40,34]),(167,![13,4,-33,16,40,-15,-19,30,15,-7,14,-17,0]),(550,![30,-25,18,3,-21,5,8,40,-25,18,20,-18,37]),(27254,![0,0,3,2,-3,3,3,-4,-4,-3,0,3,-2]),(291,![1,-2,33,24,-33,25,26,-40,-37,-35,-2,34,-21]),(729,![14,-16,-18,8,26,10,5,5,-26,-20,21,9,40]),(0x2b0d3,![1,0,-2,-1,3,0,0,-4,2,-1,-1,1,-1]),(229,![9,-2,-17,-10,28,3,0,-40,23,-8,-12,10,-10]),(173,![15,-6,-40,25,-6,15,19,12,-5,21,-4,1,-26]),(342,![27,-7,0,-36,-12,18,-13,18,15,-13,40,19,-25])]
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
theorem conclusion : AffineWireTree.Solves t1299 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1299

namespace W113Vega13.C04.N1300
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1300
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1300.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x6cd91,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020133020904]⟩,⟨2,0x1c7ff,0x1111012000111,[.raw 2 0x1577fd5 27 0x12a0329012703261e210a1f1e1a0a160a1201880e02d415013402]⟩,⟨2,22332,0x1001102111000,[.raw 2 0x1f5f57f 15 0x134012e012c01250209020b013302]⟩,⟨2,0x25263,0x110012000111,[.raw 2 0x35f7fd5 15 0x133020134012e012c01250209020b]⟩,⟨2,49623,0x1111010200111,[.raw 2 0x1577fd5 25 0x12b012a012901d222141c141a0a100a0f3e0e019b13013402]⟩,⟨2,0x2d0d7,0x111101010021,[.raw 2 0x355ddfd 24 0x329012702261e21661d0a1b141a0a160a12029813013202]⟩,⟨2,28771,0x1000010101120,[.raw 2 0x1ff775f 24 0x132020329012702261e21661d0a1b141a0a160a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1300.length) := [(3553,0,0),(8458,0,1),(9116,0,2),(8367,0,3),(8170,0,4),(7558,0,5),(7565,0,6),(8421,0,7),(8619,0,8),(7246,0,9),(8313,0,10),(8185,0,11),(7998,0,12),(0x9b3f6,0,13),(67328,0,22),(50325,0,29),(0xcf1c2,0,34),(0x2a6dd3,0,36),(0x1d40e7,0,37),(0x193b06,0,49),(4217,1,1),(8135,1,2),(7536,1,3),(7826,1,4),(8229,1,5),(8214,1,6),(8332,1,7),(8432,1,8),(8440,1,9),(8201,1,10),(8299,1,11),(8519,1,12),(4268,2,2),(7101,2,3),(6746,2,4),(9282,2,5),(9240,2,6),(7392,2,7),(7445,2,8),(8951,2,9),(8002,2,10),(8189,2,11),(8003,2,12),(4478,3,3),(9006,3,4),(8061,3,5),(8065,3,6),(8455,3,7),(8295,3,8),(8129,3,9),(8333,3,10),(8583,3,11),(8592,3,12),(4785,4,4),(7489,4,5),(7544,4,6),(8992,4,7),(8842,4,8),(8072,4,9),(8415,4,10),(8526,4,11),(0xee1f9,4,12),(0x50d6a7,4,36),(4149,5,5),(8228,5,6),(7890,5,7),(8006,5,8),(7670,5,9),(8171,5,10),(8034,5,11),(7687,5,12),(4112,6,6),(7864,6,7),(7993,6,8),(7656,6,9),(8188,6,10),(8034,6,11),(7633,6,12),(4157,7,7),(8185,7,8),(8514,7,9),(7919,7,10),(7857,7,11),(8327,7,12),(3997,8,8),(8645,8,9),(7838,8,10),(7795,8,11),(8272,8,12),(3818,9,9),(8292,9,10),(7896,9,11),(7879,9,12),(3987,10,10),(0x1344ae,10,11),(8084,10,12),(0x42108,10,18),(0x8a358,10,34),(0x3194c6,10,36),(52844,10,48),(0xc1873,10,50),(4160,11,11),(8224,11,12),(0x38ca4,11,52),(4207,12,12),(0x3c34a,12,24),(0xab7e4f,12,35),(73986,12,43),(61336,13,18),(0x256f9,13,22),(0x21437,13,29),(0x85f23,13,44),(11981,14,22),(0x766ac,14,48),(0x84740,14,49),(3551,15,52),(67620,18,29),(0x4f371,18,35),(15118,18,43),(0x1e326,18,46),(16282,18,49),(56210,22,24),(0x1f416,22,34),(0x62a68,22,45),(8084,22,48),(0x1b3d3,22,50),(0x45e72,22,51),(37608,24,29),(0x10aac0,24,34),(0x87206,24,36),(0x541be,24,46),(0x50a7e,24,52),(30781,27,49),(0xf3b19,28,34),(0x13d9d5,28,36),(0x671cd,28,48),(0x209a2,28,50),(0x5df3e,28,52),(0x19066,29,29),(75269,29,44),(50579,29,46),(0x77fad,29,47),(0x62067,29,52),(43245,31,49),(0x5f959,34,34),(0xaa258,34,35),(79568,34,43),(0x40765,34,44),(0x157639,34,48),(0x15dbfb,34,51),(0x1c3b4b,34,52),(8299,36,43),(0x25cb6f,36,51),(1017,42,43),(2626,42,48),(29353,42,49),(42554,42,51),(40452,43,48),(2924,43,49),(25008,43,50),(0x37391,44,46),(0xcf5dc,44,47),(0xcbef2,44,52),(80117,45,49),(20102,46,46),(0x7c8ae,48,51),(0x4de5c,48,52),(0x38bc3,49,50),(0x21f917,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1e0ff,![1,0,1,3,1,0,0,-2,-2,-3,0,4,2]),(358,![7,-2,6,27,9,2,2,-23,-23,-29,3,40,16]),(1183,![3,9,-32,15,40,-23,-23,20,17,1,-1,3,21]),(2621,![40,-3,-34,-2,8,18,18,-16,-25,32,-12,-5,4])]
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
theorem conclusion : AffineWireTree.Solves t1300 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1300

namespace W113Vega13.C04.N1304
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1304.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x7ceb9,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x2086e,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013402]⟩,⟨2,97038,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c021e3419320531142d012b3223021c0c1b021a0a180c0e5517]⟩,⟨2,0x29018,0x111001020011,[.raw 2 0x357dff5 25 0xa351e320a310a2e012b14231422021c060d2d13012c020704]⟩,⟨2,90098,0x111101020001,[.raw 2 0x355dffd 29 0x1320228350f3428330f30282f232c012b021f181918181016020f5019]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1304.length) := [(11314,0,0),(23045,0,1),(22376,0,2),(22845,0,3),(22935,0,4),(22961,0,5),(22551,0,6),(22591,0,7),(22651,0,8),(22667,0,9),(0x1327dd,0,10),(23137,0,11),(23107,0,12),(0x17481e,0,35),(0x3b9b0f,0,44),(11559,1,1),(24159,1,2),(22413,1,3),(22273,1,4),(22562,1,5),(23152,1,6),(22946,1,7),(23073,1,8),(23032,1,9),(23102,1,10),(22149,1,11),(22156,1,12),(11500,2,2),(22149,2,3),(22333,2,4),(22928,2,5),(22252,2,6),(22501,2,7),(22294,2,8),(22404,2,9),(22293,2,10),(23333,2,11),(23319,2,12),(11534,3,3),(23051,3,4),(23006,3,5),(22768,3,6),(22866,3,7),(22805,3,8),(22839,3,9),(22850,3,10),(23099,3,11),(23066,3,12),(11515,4,4),(22926,4,5),(22922,4,6),(22956,4,7),(22968,4,8),(22955,4,9),(22988,4,10),(22874,4,11),(22910,4,12),(11320,5,5),(23026,5,6),(22942,5,7),(22909,5,8),(22873,5,9),(22920,5,10),(22556,5,11),(22660,5,12),(11200,6,6),(22548,6,7),(22536,6,8),(22572,6,9),(22502,6,10),(23354,6,11),(23202,6,12),(11322,7,7),(22689,7,8),(22695,7,9),(22728,7,10),(23110,7,11),(22930,7,12),(0x66cee,7,36),(11281,8,8),(22624,8,9),(22514,8,10),(23169,8,11),(23233,8,12),(11303,9,9),(22582,9,10),(23138,9,11),(23099,9,12),(11210,10,10),(23190,10,11),(23344,10,12),(0x72af7,10,34),(0x134f05,10,47),(0x121c96,10,52),(11109,11,11),(22330,11,12),(0x67bae,11,35),(0x20797,11,43),(0xa47da,11,44),(11052,12,12),(0x1d1cc,12,43),(13980,13,43),(28778,14,22),(1459,14,43),(26321,14,49),(0xb5412,18,35),(9033,21,23),(98818,21,24),(52567,21,25),(0x510f9,21,34),(0x26ce6,22,24),(16326,22,34),(0x1b728,22,37),(0x1dd17,22,51),(0x92df5,22,52),(0x2ed51,23,37),(0x2b649,24,36),(3980,24,39),(0xb6cf7,24,44),(72981,24,49),(65882,25,25),(0x9f653,25,44),(0x37a87,25,46),(35866,27,35),(5137,32,34),(0x2bd44,34,35),(0x28b04a,34,36),(11633,34,39),(75510,34,43),(0x166257,34,44),(0x1cd8f2,34,49),(0x93a95,34,51),(0x27343e,34,53),(20285,35,42),(0xef470,35,45),(51294,35,47),(0x1ee3e7,35,50),(0x1640c6,35,52),(0x173e00,36,37),(0x2151b,36,48),(0x19b252,36,50),(0x2e78bf,36,51),(0x563435,36,52),(79098,37,43),(0x118a6c,37,49),(14810,38,40),(50738,39,52),(0x20ecf6,40,50),(0x1d7366,40,51),(0x21d493,40,52),(1420,42,43),(4371,42,51),(71728,42,53),(2341,43,43),(5656,43,44),(5759,43,50),(0x21c90,43,51),(33879,43,53),(0xe4568,44,45),(0x2d8358,44,47),(13547,44,52),(0x97529,46,51),(0x88bf5,47,50),(0x53fed,48,53),(7313,49,50),(0xd39c5,49,51),(0x80ba4,49,52),(0xf3ce0,49,53),(0x11d8b9,50,53),(0x2723fc,51,53),(0x70b2c,52,53),(0x51e6f,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(38274,![3,-2,3,3,-4,1,3,-3,-2,-1,-2,4,1]),(1174,![8,4,-1,9,6,-31,28,33,-14,-7,-31,-28,40]),(222,![23,-37,40,10,-3,-14,32,16,26,21,30,-39,-39]),(86325,![1,-1,-3,1,-3,3,-1,4,-1,2,2,1,2])]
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
theorem conclusion : AffineWireTree.Solves t1304 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1304

namespace W113Vega13.C04.N1305
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1305
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1305.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x525d4,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x61559,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c021e3419320531142d012b3223021c0c1b021a0a180c0e5517]⟩,⟨2,26253,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x12c024b3419324b31192d032a0229322864230196220a1901af15]⟩,⟨2,0x196e0,0x112101010001,[.raw 2 0x35dddfd 38 0x1320204f13501fa3301fa31192f01af2e152b01270390230390226e191e1828161e1207cf1b]⟩,⟨2,20197,0x110101010201,[.raw 2 0x35dddfd 42 0x1340132012c0604f13501fa3301fa31192f01af2e152b01270390230390226e191e1828161e1207cf1b]⟩,⟨2,0x1bac1,0x1002010101110,[.raw 2 0x1ff7757 38 0x4f13501fa3301fa31192f01af2e152b01270390230390226e191e1828161e1207cf1b013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1305.length) := [(17163,0,0),(33250,0,1),(32233,0,2),(33508,0,3),(33817,0,4),(32956,0,5),(34602,0,6),(33534,0,7),(32926,0,8),(33241,0,9),(33979,0,10),(33758,0,11),(33334,0,12),(0x150384,0,35),(17998,1,1),(34313,1,2),(32564,1,3),(33371,1,4),(32328,1,5),(33260,1,6),(32058,1,7),(32472,1,8),(33011,1,9),(32113,1,10),(33970,1,11),(33344,1,12),(17816,2,2),(32639,2,3),(32301,2,4),(33898,2,5),(31986,2,6),(33325,2,7),(33994,2,8),(33597,2,9),(32982,2,10),(32836,2,11),(33137,2,12),(17390,3,3),(34230,3,4),(34007,3,5),(33867,3,6),(33384,3,7),(33201,3,8),(32162,3,9),(33235,3,10),(33261,3,11),(34450,3,12),(17167,4,4),(33220,4,5),(34025,4,6),(32916,4,7),(32837,4,8),(32676,4,9),(32948,4,10),(33752,4,11),(34120,4,12),(0x44b44e,4,36),(17219,5,5),(33014,5,6),(34079,5,7),(34010,5,8),(33032,5,9),(33848,5,10),(32635,5,11),(33634,5,12),(17506,6,6),(33630,6,7),(32587,6,8),(32707,6,9),(34016,6,10),(33581,6,11),(33650,6,12),(17350,7,7),(34072,7,8),(34072,7,9),(34537,7,10),(32657,7,11),(33160,7,12),(17177,8,8),(34257,8,9),(33919,8,10),(33022,8,11),(32935,8,12),(18079,9,9),(33570,9,10),(33256,9,11),(32484,9,12),(17595,10,10),(33381,10,11),(32737,10,12),(0x550e8,10,18),(0x4e8870,10,34),(0x14b346,10,47),(0x5d392,10,51),(17329,11,11),(32997,11,12),(0x13aa45,11,44),(17172,12,12),(15620,13,29),(89650,15,49),(0x106ba3,18,35),(7544,19,44),(0x2478b,22,24),(3906,22,38),(0xce87d,22,52),(86928,22,53),(0x3b13d,23,35),(0x4bcf3,23,44),(0x2faab,24,34),(0x8a15b,24,35),(0x1c14af,24,36),(0x330ce,24,37),(474,24,39),(0xaf59b,24,44),(0x5a935,24,46),(0x4c09e,24,49),(24715,25,25),(33697,25,34),(0x4b45e,25,44),(0x1c963,25,46),(0x1d8d6,26,36),(0x52e10,26,44),(57543,29,50),(0x3b716,29,51),(91570,32,34),(22628,34,43),(0x8d842,34,49),(0xea3e8,34,50),(0xaa10d,34,52),(6328,35,43),(0x118de5,35,46),(0x10549a,35,47),(0xfb107,35,51),(0x467cb,35,52),(0x162dac,35,53),(47888,36,46),(0x146b7b,36,47),(0x4c279,36,48),(0x1190ca,36,49),(0x233ff0,36,50),(0x8ce86,36,51),(0x317847,36,52),(0x38a6f,37,40),(31991,37,43),(0x889e6,37,49),(5011,38,46),(22237,39,50),(98759,39,52),(0x477d6,40,47),(0x23f533,40,50),(0x16ee40,40,51),(0x109e13,40,52),(0x196f00,40,53),(653,41,43),(1797,42,43),(5343,42,50),(13698,42,52),(130,43,43),(21715,43,44),(33071,43,47),(97797,43,51),(0x23595,44,46),(0xb43da,44,47),(0x54f42,44,48),(0x29f94,44,49),(0xdf50b,46,51),(0x8088d,46,52),(0x168b39,47,50),(0x19c0a,49,50),(0x9db65,49,51),(0xc0f94,49,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(49762,![3,-3,4,3,-4,-1,2,-2,-1,2,-2,2,0]),(623,![20,-33,-15,20,0,24,35,31,-2,-36,40,-21,9]),(610,![14,28,-23,20,28,-18,24,-29,-33,-40,-22,17,20]),(2062,![7,1,-12,3,8,-7,14,15,-10,33,-26,-40,23]),(812,![40,11,-37,-39,-8,-37,38,9,-11,38,33,30,-33])]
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
theorem conclusion : AffineWireTree.Solves t1305 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1305

namespace W113Vega13.C04.N1308
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1308
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1308.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1a3912999e0595048905dd2e60,0x1000100121100,[.raw 2 0x1fdf75f 33 0x12c0202c53601fa3202ac310b2b0529012602de231e1d0a1b018219460d058a17]⟩,⟨2,0x839bb90633a9784b471bd6d1c,0x110211000111,[.raw 2 0x35f5fd5 30 0x5361432012b0182243c2302200c1f121b02190c0e020d28076419013402]⟩,⟨2,0x2dccd2eddb68a8ea23e8b39a4,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012d02]⟩,⟨2,0x7fc9b861e095e56d34504700c,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0xad4373dae425531808bff56b4,0x1001200111000,[.raw 2 0x1f7f57f 30 0x1340205361432012b0182243c2302200c1f121b02190c0e020d28076419]⟩,⟨2,0x55dfce8241df11f8c269d24,0x110101210001,[.raw 2 0x35dddfd 28 0x1320224022306019635019631062b01270a1a3c193c183c1602c511]⟩,⟨2,0xaec1878e70e65d3f4d4f39d2,0x1001001110021,[.raw 2 0x1f7d5fd 19 0x535052e052c0a23041d041902150f0f013002]⟩,⟨2,0x5b487dbc47f3da54add83ed40,0x1001010201110,[.raw 2 0x1f77f57 28 0x19635019631062b01270a1a3c193c183c1602c51101320224022306]⟩,⟨2,0x1150c5acc05a10e5eb8ef7f8,0x111201010001,[.raw 2 0x357ddfd 23 0x1320214351431012b5024081908180217081602102d13]⟩,⟨2,0x1277e580ee08562ae13e03b2e,0x111101020001,[.raw 2 0x355dffd 27 0x132021436143314310f30052f372c012b1e2318190216020f3c17]⟩,⟨2,0x2371a321f0819d0daa0df900,0x112101010001,[.raw 2 0x35dddfd 24 0x13202019635019631062b01270a1a3c193c183c1602c511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1308.length) := [(0x12ed1515ae76758a96902ea6f0,10,25),(0xebd2e1ce93c53443f59c176c4,10,30),(0x12c8b253ecfcc4eac3b322f898,10,31),(0x1f6c9f6da206d90c8a8923308,13,35),(0x149876e9ff15a1054c4dd2f5c,13,36),(0xa70d1787fb4f64e0283e1869c,13,46),(0x9ed027932034f713159c42604,13,51),(0x1ef3a4a5b462ef8c1a6c806f8,14,22),(0x5bb0c1ffeb137714866b455cb4,14,35),(0x1d9e3e632523885f7e99c26e74,14,52),(0x21b16d11af16a575596c66fec,14,53),(0x26631cfc73c34352d2f8cc95d0,15,35),(0x3800526ad8c50bb09399e19a98,16,35),(0x351f8c1b67f5047499de7a07c,16,54),(0x13985089da0105ca56d4ba0f84,18,35),(0x42d0daee07ab8b6c26e0e9438,18,44),(0x2bfadd3d5e56ee6f8dc9c10790,19,35),(0x2b80ad4a27e1f360fc7ceb5440,20,35),(0x5fc22e755440031552ff810,20,43),(0x2176a40d381a0459120b4d42,20,54),(0x738968524ee3f03be2356e90,21,22),(0x6b2a9a145f13838c617c382a8,22,24),(0x6c9b99742942d96c613d4a810,22,25),(0x8bf1e506e3629bf7feab1926,22,38),(0x899c0ec4c80a00ceb781cec92,22,53),(0x14e377a2d759314f6c2e8171cc,22,54),(0x1a99917198ac42e666aea8e99c,23,35),(0x3c5b69e7c9e932e2ad4a53a30,24,40),(0x188b91416ba55126038b8a718,24,43),(0xa35ab2024b24bc0ef6467ce28,24,52),(0x3d6c3f57a8d236f68f2d4fbc8,25,25),(0x934bbfd545b82604a7790ab64,25,29),(0x41fb14e7d8b10626e300cdbfbc,25,36),(0x6c1ec21fde5da61822c0b8bec,25,46),(0x4c5d10164083c2a01f646b06,25,51),(0x842d92653ca69d2ccd0aed64c,25,52),(0x2a31c582b988474117979f69c,26,35),(0x3456aae6ef300d4f85d621e068,26,36),(0x40fe49dc25d596c51e110a5d98,27,36),(0x74e871435e7e6cb6b26a33318,28,50),(0x8db62277f7397368b597a2c00,29,29),(0x19ed2c6fdba6e87aa19efeeb60,29,34),(0x4afbcfecac1392d8d31f8f482,29,54),(0xef5effddaf3e055e1a8f04d2c,30,36),(0x1abbe8062eb3619ee1aaf504,30,54),(0x9888c7e5a11b9cbf8c328c298,31,31),(0x8dc3baa82284558759ca66d6c,31,32),(0x199b6a0f1529863febc1710964,32,44),(0x77d318cbafce5bde80da0c934,32,53),(0x23172c2a42dd1585caaee8e198,33,35),(0x3c58b488eeb394cb5494c220,34,41),(0x27c556e79bd6cd76088bda82,34,43),(0x2f5978519ff0026d82e1ec1b0a,35,46),(0x31338807b0abea83455bd80ae,36,38),(0x59a492d4ea4072098cbcecab8,36,43),(0x1b1c2ba662b610c5fab5c915d2,36,49),(0x9e6f3b7e9949592a633feee4d8,36,54),(0x5c4f0b70a799a559b1b32bf4e,38,52),(0x12088a808cde25a86daa9731c,39,50),(0x355c080a3a17963e297f2955,39,54),(0x1062c806109d2d489577b6fa,40,42),(0x46dc32d442894210477d11c08,41,49),(0x24dc74ff04845d2f890b14310,41,54),(0x4009d8e27eba13cbc3242b30,42,43),(0x479ad46dd759387bc2ecdf17,42,49),(0xf4ad91fff33348052fb53d4,43,43),(0x18c31b143f34099bb8aceb66c,43,49),(0x44008acb1d7bf7e4662371892,43,51),(0x37d7ce51cd6757de88b96428a,43,52),(0x1bba0bf93d1780eacdae8ccd2,43,53),(0xeb778b8bd8cae0d4fddf5267d,44,46),(0x31afaf51216936f0add1e31dd7,44,53),(0xee7a6568cc25fac2d4f2ff30d,46,46),(0x4aebf2ea7d69d0fb3550755e93,46,51),(0x2037161dfb9b730cfb7545e9d6,46,53),(0xf35c8c06183727519f5bca490,47,50),(0x191bfedfe620a6216ff7f8efdc,48,48),(0xc954a1fdcba5a126385e78ae0,49,54),(0x2df6c043c31a456532e4c8ee9e,50,52),(0x2e590a2ff1897dd85a17847179,50,53),(0x12ae4782bcd47f82d6667a5c69,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1308 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1308

namespace W113Vega13.C04.N1309
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1309
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1309.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x770825dca2e49934a1bdf6,0x1000200111100,[.raw 2 0x1fff55f 14 0x12c02013601320130020702000a]⟩,⟨2,0x667bb1fef91d7b70fbec720,0x2000100111100,[.raw 2 0x3fdf55f 14 0x12c02013601330132020702000a]⟩,⟨2,0x108f723c5d773c89edf9764,0x1000210111100,[.raw 2 0x1ff755f 14 0x12c020704013601320130020008]⟩,⟨2,0x13727eea5ed8750e1e2f64e,0x110100211100,[.raw 2 0x35dfd5f 16 0x1320130012c02230801360207020006]⟩,⟨2,0x23c3f1777627d1ef2eb7290,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x257229bcf7ce634659a96ea,0x110211000111,[.raw 2 0x35f5fd5 30 0x293320b2b062a03f42401fa23781f0a190a0f320e03f40704a615013402]⟩,⟨2,0x17f4e95e062d77249edc2,0x1110010001120,[.raw 2 0x15f7f5f 11 0x13302012b012919281907]⟩,⟨2,0x30ba4b6f7360d366a954b2,0x2000100111101,[.raw 2 0x3fdf55d 14 0x12c020004013601330132020708]⟩,⟨2,0x2564014d2a3c36de35b724,0x2111001000010,[.raw 2 0x357dff7 14 0x1360133013206012c0207020006]⟩,⟨2,0x535f6a64ba36c228050570,0x111201000011,[.raw 2 0x357dff5 14 0x13601320130020008012c020704]⟩,⟨2,0x89c99721b6d11027c74860,0x1001200111000,[.raw 2 0x1f7f57f 30 0x134020293320b2b062a03f42401fa23781f0a190a0f320e03f40704a615]⟩,⟨2,0x9400f88cb3cb094ccd4b66,0x111201000010,[.raw 2 0x357dff7 14 0x1360132013006012c0207020006]⟩,⟨2,0x640a058a85f723bb6ad07e,0x1001001110021,[.raw 2 0x1f7d5fd 31 0x3236372e692c012b01a0232a1d2a1916150c130a120a0d6400028919013002]⟩,⟨2,0x331a779be85fe0834e8a70e,0x1001010201110,[.raw 2 0x1f77f57 28 0x19635019631062b01270a1a3c193c183c1602c51101320224022306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1309.length) := [(0x3b22613513cab7fe6f054d6,0,43),(0xa3c2289b8550728a96f76a0,7,22),(0x3e55e71e203917271f9eb60,7,43),(0x966a28ac2d335a51145e9d4,13,34),(0xb1caf344453fc66e82e5ab0,13,35),(0x77cacff32faff2801a07a4,13,45),(0x52efc75bed6506a2f519f08,13,46),(0x5fc962c950669ac6e81077e,13,49),(0x4106087ac0a3c5ab48c49ae,13,51),(0x5f06fb982f36e5ea7cac10,14,22),(0x6146a625b32169f0ed27084,14,35),(0x5cd535835226fb79c95724,15,22),(0x55b081c52e8581784599940,15,34),(0xed2e6a09cd39bf31d688320,15,36),(0x4d01a46e3c1d1f81b63bada,15,49),(0x217c1325eeac86ea226f392,16,50),(0xa25844665a520f0dd44fbf8,18,35),(0x18824f3b03ae3d43d6311ea,19,51),(0x19917cf536dd81fd5cc77b0,21,31),(0xa15c1f95845f05613353f4,21,49),(0x18f84b42cced345adb41488,22,24),(0x20e9d1b732aed3ddaa5020,22,27),(0x1c6d519bee90505fe6e4124,22,31),(0x10c24675a9e898679db7f9d0,22,35),(0x27fc7ee8033062fff6ee5a,22,38),(0x643509acce755e6164b76,22,43),(0x39a966d091365f4c93dd920,22,53),(0xaa2243958960c5e71f9c214,23,36),(0x44631d253ff639bbf420a8,23,44),(0x54ff373650a2e37a4d52ac,24,24),(0x89dbb2bf603c9218781aabc,24,36),(0x54c7803bc483b0e1c159118,24,48),(0x3df1ff6049370179dfa3aa6,24,52),(0xab61c979257f10ca1231fba,24,54),(0xe4f1e48f3ad92b3a496d98,25,25),(0x138ce78a381831273702d18,25,36),(0x3091899711adb6f0565b672,25,46),(0x10b6f76fdfed7924bfca608,25,51),(0x1342e653fab03fb6b4f77548,26,36),(0x8eab49d2ecf5e6d17607784,28,50),(0x3826fad9ba3bf2b35ec034,28,51),(0x1b4a50819f51131cad00a00,29,34),(0x1b32d46be684d5c03fd0a10,31,31),(0x1093e2564a5db6f0538b8b0,31,36),(0x1074cc298b46d635102dc4dc,32,36),(0x325a4588842ea7757d0c11e,32,45),(0x391688cd2c7143d6afe49e6,32,49),(0x124eb9baa2eef01f20e13ac,32,52),(0x8239af146e77ea5298e73de,32,53),(0x21ee22f2ed4ca12f831a7da,32,54),(0x1e01faa4a1296594bfca308,33,34),(0x31be193fa1b5d87c52edaac,33,36),(0x29459da20d709d1f9215c90,33,51),(0x699ece2a7cde1116b3cde6,34,38),(0x2219980f2678c60cdc6f622,34,43),(0x19772a4def9f35318faafb8,35,39),(0xc73b681c171c3ee10b8170,35,41),(0x14ff218b920dc1eae954b18,36,38),(0x1399618afe218d022f5dbca,36,43),(0x8a750e63e900c4aab4b737,38,52),(0x19d79232e58979d6d94b06,38,54),(0x3c80836267bda4530bc493,39,50),(0x4692b1d93e0ed8f99ec1cb,41,50),(0xa53b84b1ae75c8119d02,42,43),(0x25180be4e5bed77958ecb4b,43,48),(0x2a67aa819352d0d38affc3a,43,50),(0x16ab901a2d7a0195abd65ff,43,51),(0x8bc582c6652fe6b026e839,43,53),(0x399903d537fde686b8da8ac,43,54),(0x16c1518ce5988073a01ea87,44,53),(0xaaba423500fd0c8511a7d05,46,51),(0xa929fe35a8244d2d767eaf8,46,53),(0xa2a664f27626d16d7bb3a6d,46,54),(0xafb11be3964083d7fdf7608,47,50),(0xb28d9537958fffc887e6f19,50,52),(0x364beeb9e3f76d62df32621,50,53),(0x66e87691284b4043ef5cb37,50,54),(0x902781096b07ee3f71a9ed0,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1309 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1309

namespace W113Vega13.C04.N1310
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1310
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1310.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xab778ef53c90e3e7a808,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020135020b04]⟩,⟨2,0x266796510a868e3150e4,0x110211000111,[.raw 2 0x35f5fd5 30 0x293320b2b062a03f42401fa23781f0a190a0f320e03f40704a615013402]⟩,⟨2,0xbf67fbeac67cc0fff02,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012d02]⟩,⟨2,0x3dd7098a8080d963b95a,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x712e472e3eeb015e10d8,0x1001200111000,[.raw 2 0x1f7f57f 30 0x134020293320b2b062a03f42401fa23781f0a190a0f320e03f40704a615]⟩,⟨2,0x29dfb79aba0bb2c7a26c,0x1110010001120,[.raw 2 0x15f7f5f 11 0x13302012b012919281907]⟩,⟨2,0x3a6116187d85d08a49c,0x1000010121110,[.raw 2 0x1ff7757 31 0x193532331930192f462c012b3223021f0a1a16190218020f1e07641b013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1310.length) := [(0x42ab9f1cfb5bf3004d7c,0,21),(0x2535f08f8e8175c7f384,0,22),(0xb26356a41d5520d9b450,0,33),(0x16b6f4e2681e27ad5aa0,0,42),(0xff17d8fe7efc38045d88,7,22),(0x2d2927cc62514602af50,13,35),(0x8d6dc172d3c84aef2c,13,45),(0x2be238a1691c410d14b2,13,49),(0x5b29f595a75b49476588,13,52),(0x17e223822fcac12961e20,14,35),(0xabf20dca337043f92178,14,40),(0x3539b862ad61c0101a4,14,43),(0x1543bb2191ec2e0c58de8,14,52),(0x5004493e7f9169464708,15,35),(0x40db3a5fa83ee44e0396,15,49),(0x2912131774e1b8ba7f9ac,16,35),(0x2c8d8e25ddd45a6a1e98,17,44),(0x198c1ab7bd5a66457723c,18,35),(0xab76fe67f8841e20544e,18,44),(0x1ebddaa282c1e4808ea0,19,51),(0x19c1aa265edfd9d79437c,20,35),(0xebad746b66d3e9c2cfc,21,47),(0x95353ede7dbcdca13340,22,24),(0x4fb9ffcbd73d9f3ece00,22,35),(0x129af847c740bae3f9c2,22,47),(0x554555c9e5817442fb5e,22,50),(0x699d258bf83a4a3104fe,22,51),(0xb06d73366c365ebccec4,23,35),(0x41fa576a907db796f050,24,32),(0x1f62b8aac5ce3b392ae48,24,36),(0x5f21cd3031dc5d63d3c,24,43),(0x15a2532faf6e590c69b00,24,52),(0x4bf809e73973e0fb835e,25,53),(0x685e979b87cfd411f14,26,35),(0x1a9be7f0b20e71720d9c0,26,36),(0x254fbc994dccea0c6bf40,29,34),(0xdb53f7868b96d381a86e,29,47),(0xb730317210741c248fd4,29,50),(0x59569bc7e56bec76d83c,29,51),(0x15c1cdf87efaa3c8c9bc,31,31),(0x53634517c5e7e1861c24,31,32),(0x2cab81f37d45dba6506e4,31,36),(0x90adc87eb97113f5181a,31,48),(0xe0da035eede6c63f1f7a,31,50),(0x6467f86690dd9547a12e,31,53),(0x29fcfbc83bea0e06f364,32,36),(0x85bbbe3e24902f49392e,32,44),(0x1626f2e488baaaff07a6,32,48),(0x413c90b81d79e8080ffc,33,34),(0x273c78b6efa0714bdc584,33,35),(0x3aec13c0a30a6beb79e,35,42),(0x1f8613e9099e12526d66,36,43),(0x5a4f0a76bba4e7ac29bc,36,45),(0x27e1c59353f57da429c5c,36,48),(0x2139ba1d39649c2b3434a,36,53),(0xacc0a26d923af68a66,37,43),(0x7641e0b1aede9e0e49,38,43),(0x10312a660b3f34c5d4b0,38,52),(0xb9d09a612d16e619d6f,39,50),(0x30ac285984c1cd7b5df,40,44),(0x46197599bf4c6d65cf1,41,45),(0x988cb606fd9a13551d5,41,47),(0xc1b5f4656c521189c0,41,49),(0x1da5ac6f4f2d53e92295,41,53),(0x1bee6b0f17848ddb601,42,43),(0x748574db775c48b304,42,45),(0x78f117136e22fe4a73f,42,47),(0x50a7527160c878f5192,42,48),(0x1c7b4e5380eb07c8319,42,50),(0xc626f93ac8433a1a64,43,43),(0xd0a3f5ec3de401346c8,43,50),(0x1c08da5e031f03bd1366,43,51),(0x1dc6f83fe6f3f4ea52ef,43,52),(0xee21304467c1ed8c00,43,53),(0x5168335e03c440d49943,44,47),(0x1bfa54f7370558a37446,45,51),(0xc16c887a3f0dede7e931,46,46),(0x28aafc8274310ae9b1d4b,46,51),(0x11de1176cb038c9687a78,47,52),(0xc4b967559b40d9892e98,48,48),(0x8497d11216497735f1c0,48,53),(0x4248f8c041e7e2506fcc,49,50),(0x307519d3a475e246d2f34,50,52),(0x77df09c33536bc2acdfc,51,51),(0x535686e43a32efc060db,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1310 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1310

namespace W113Vega13.C04.N1313
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1313.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x75a502a65dc9a0ab3d4,0x100111200,[.raw 2 0x3fdf57f 27 0x13502012a0329012703261e210a1f1e1a0a160a1201880e02d415]⟩,⟨2,0xf208e8047cb171ef9c,0x1000100111200,[.raw 2 0x1fdf57f 17 0x12c020a35052d0a23041b040e020d0f0d]⟩,⟨2,0x11c4588c446b0a06e9a,0x100121100,[.raw 2 0x3fdf75f 26 0x135020429012703261e210a1f1e1a0a160a120a0e7e0d02d415]⟩,⟨2,0x249e394b34b256ac1a0,0x100211100,[.raw 2 0x3fdfd5f 27 0x135021934192e642d022a082901fa2314151e121e10280e02ac15]⟩,⟨2,0xb6c7e7c7bc7e0d447c,0x1101210001,[.raw 2 0x3f5ddfd 10 0x1330201300223020c06]⟩,⟨2,0x22bfe1b94f06cad1338,0x100101211000,[.raw 2 0x37ddd7f 23 0x12f02193519341932012b012932220a191416140e4b13]⟩,⟨2,0x15cfee4be74b0a6921a,0x1011010200111,[.raw 2 0x1d77fd5 23 0x193519341932012b012932220a191416140e4b13012f02]⟩,⟨2,0x1c7fc27260319388450,0x110210001110,[.raw 2 0x35f7f57 8 0x130020133020c04]⟩,⟨2,0x1361759d452ebd9b0a6,0x1110010201110,[.raw 2 0x15f7f57 10 0x1300223020c06013302]⟩,⟨2,0x267ee55545a1dca0750,0x1110210001110,[.raw 2 0x15f7f57 8 0x130020c04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1313.length) := [(0xf293ac7d42468eb2e68,0,22),(0x60bc7e31d1a4c5c115c,0,29),(0x2d8ee63bf1f0e724c4,0,42),(0x4a04e145c0337a27fe,11,43),(0xb81b6c26d42082057c,13,13),(0xb3dc7f1c2aa41e4bf0,13,24),(0xe3dbb9f4d81057e8bd0,13,34),(0xe63e522edc1eab8ab8c,13,36),(0x570c364a1f13ecbd3aa,13,46),(0x2832690caa96056d306,13,49),(0x55196f917d052100b6e,13,52),(0x5a87b8efc2fc8166eec,14,18),(0xf20730812e9adfe69c,14,39),(0x265a5e896384ac2380,14,42),(0x1a97cdca121280fc6f4,14,46),(0x3f746653c3d4d8ed272,14,52),(0x216db400cdf4490a7324,15,34),(0x160b72ab45ee3fd844f8,15,36),(0xb2fdd6a5cd24d31aa2,15,44),(0x96ac7122c2fc75b0de0,15,46),(0xe5e66fa2de87c01b0a2,15,49),(0xf4bbd45a378e59739c,15,52),(0x2379fa047b7b2d4af32,16,44),(0x28307975604062cd6dc,16,48),(0x11e33c0f3d6992d0cea,16,49),(0x22279bb5fd60cddd07e,17,49),(0x3ba8088f3dd610d46bc,18,18),(0x1425c01da8f98f8cc,18,32),(0x611a39ef43ec9779d8,18,43),(0x8187274d68078396b20,18,47),(0x29a41c0aaec2110d7b6,18,50),(0x47e7b0c2d8388137976,18,53),(0xf7b77bfcc792564364c,20,34),(0x1a7ee290530fe972a8,22,22),(0xd243965859d9a5d72c,22,45),(0x7b6c35abdb7e981a0c,22,48),(0x92de3e9ec4f9fa3a8ce,23,52),(0x482ccb89bda8473800a,23,53),(0x1d1a90f256e9c0ebbc0,24,35),(0x7666facd0c428e4a150,24,46),(0x1d128637cb9cf255f80,25,29),(0x59e526b9906043afd18,25,46),(0x8d71ee75a385482ecdc,26,34),(0x6244e3710083f540860,26,36),(0x3887c83dc6618b5437a,26,49),(0xa0247b695072ec78768,26,52),(0x4df33ba0c9fe2a244a4,27,52),(0x48ae4f8b7d085dd6ec0,28,50),(0x7bfe474e174617e2c1e,28,53),(0x5b7fae7334bc9cf4c9c,29,34),(0xc74105f01dca988258,29,35),(0x59fcf426543e496922e,29,45),(0x20ad80e687a72df3728,31,48),(0x307a4baf6e5960fd5b6,31,52),(0x8778f2c98d6647ee28,31,53),(0x1a378bd34a9da685388,32,53),(0x3a45804c194f36ebcf4,33,34),(0x6a9823baab0a80f2514,33,36),(0x3807cef827fb4673558,33,48),(0x1a0848f5fbc1b6e230e,33,52),(0x139d8961fa3be700280,34,38),(0x932f3552fc2f2d2dde,34,41),(0x26990ecfa3286c3fa40,34,43),(0x3ae9980c9c8f0367cf8,36,38),(0x1c9d60003abc760d9c6,36,41),(0x30bd7ef49c6f835c562,36,43),(0x14b6077792ca19de7c8,38,49),(0x12edf29e65e7a19125,38,52),(0x23fe1dfbb994da319ed,38,53),(0x10c31b6ab930d488839,41,49),(0xffb36a4c2a72dc15ed,41,53),(0x2cce2ba9d5b583d25,42,43),(0x6fd107d030e14bc88e,42,45),(0x4dfbf953129ccb1fed,42,50),(0xb1c29a1958a75aefd8,42,52),(0x7c05201f1d8e6c9c5,43,43),(0x530947e2f02bf33372,43,48),(0xd099cdd1e9a66ff843,43,49),(0xfd9831608d6cdfba859,45,45),(0x10a842543772b04fad31,46,48),(0x501a660868dfcf202b,50,51),(0x22798ad6da05929a63b,51,51)]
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
theorem conclusion : AffineWireTree.Solves t1313 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1313

namespace W113Vega13.C04.N1315
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1315
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1315.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1ede0,0x1000100111200,[.raw 2 0x1fdf57f 31 0x12c0201c8367d3201af31062b012602de235a1b01820e140d01fa07048d15]⟩,⟨2,0x1ab74,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c02373605332d323731022b01293223021b020f220d5a076917]⟩,⟨2,0x368c4,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013502]⟩,⟨2,33902,0x111011000211,[.raw 2 0x3575ff5 31 0x1c8367d3201af31062b012602de235a1b01820e140d01fa07048d15012c02]⟩,⟨2,0x29b98,0x100101211000,[.raw 2 0x37ddd7f 32 0x12f0219360196347d331932072b022a02de220a1850161415320e500d039019]⟩,⟨2,33040,0x1011010200111,[.raw 2 0x1d77fd5 32 0x19360196347d331932072b022a02de220a1850161415320e500d039019012f02]⟩,⟨2,33738,0x111211000011,[.raw 2 0x3575ff5 10 0x1350133013006012c02]⟩,⟨2,0x2ab6d,0x1110010201110,[.raw 2 0x15f7f57 12 0x1350130012c022308013302]⟩,⟨2,9507,0x1101210001,[.raw 2 0x3f5ddfd 12 0x1330201350130012c022308]⟩,⟨2,5314,0x110210001110,[.raw 2 0x35f7f57 10 0x1300201350133012c06]⟩,⟨2,79349,0x1110210001110,[.raw 2 0x15f7f57 10 0x1350130012c06013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1315.length) := [(23284,0,0),(45950,0,1),(46326,0,2),(46404,0,3),(46193,0,4),(46089,0,5),(46008,0,6),(46433,0,7),(45751,0,8),(46869,0,9),(46223,0,10),(45923,0,11),(46891,0,12),(0x2713bd,0,48),(0x1a27b,0,49),(23597,1,1),(47214,1,2),(45893,1,3),(45972,1,4),(45824,1,5),(45888,1,6),(45941,1,7),(45838,1,8),(45957,1,9),(45945,1,10),(45947,1,11),(45965,1,12),(23681,2,2),(45929,2,3),(45926,2,4),(45669,2,5),(45771,2,6),(46104,2,7),(45421,2,8),(46502,2,9),(45983,2,10),(45779,2,11),(46463,2,12),(23191,3,3),(46311,3,4),(46168,3,5),(46241,3,6),(46273,3,7),(45998,3,8),(46392,3,9),(46490,3,10),(46469,3,11),(46665,3,12),(23162,4,4),(46247,4,5),(46274,4,6),(46107,4,7),(46200,4,8),(45994,4,9),(46523,4,10),(46666,4,11),(46450,4,12),(23277,5,5),(46513,5,6),(46266,5,7),(46801,5,8),(45973,5,9),(46179,5,10),(46341,5,11),(45760,5,12),(23212,6,6),(46231,6,7),(46751,6,8),(45913,6,9),(46155,6,10),(46276,6,11),(45721,6,12),(23382,7,7),(46299,7,8),(47050,7,9),(45812,7,10),(45318,7,11),(46083,7,12),(0xb1735,7,29),(0x2ad862,7,46),(0x14b71a,7,52),(23724,8,8),(45663,8,9),(45945,8,10),(46226,8,11),(44942,8,12),(23983,9,9),(45684,9,10),(44736,9,11),(46712,9,12),(23382,10,10),(47122,10,11),(46858,10,12),(6232,10,43),(55146,10,48),(23973,11,11),(46694,11,12),(16576,11,43),(0x574d79,11,44),(0x2e4455,11,49),(24038,12,12),(0x316ce,12,43),(0x11958b,12,49),(0x27ff0f,13,34),(0x8e01d,13,36),(0xbd009,13,46),(0xde301,13,52),(0x1e5d9,14,18),(0xa914a,14,36),(0x245fb,14,49),(62818,14,53),(0x7f2ea,15,34),(0x1f34ac,15,36),(0xd4814,15,49),(0x47a3c,15,53),(12460,16,43),(0x6d8bc,16,49),(11550,18,35),(0xab37f,18,54),(0x25b84,20,49),(89177,22,34),(0x33457,22,52),(0x5601e,24,34),(0x39815,24,44),(79039,24,46),(0x80648,24,52),(27059,25,44),(53771,25,52),(3886,28,43),(0x2297d,29,48),(0x6fa71,29,54),(0x1f4ecf,34,34),(0x1f0cb,34,43),(0xe6b57,34,44),(0x8b014,34,48),(0x101048,34,49),(0x74990,34,50),(0x195767,34,52),(0x35f1d0,34,54),(0x18f6f2,35,48),(0x372096,35,53),(49636,36,38),(0x18923,36,43),(0x473c8,36,47),(0x46f3b,36,50),(553,42,49),(2181,42,50),(15995,42,54),(1419,43,43),(1293,43,47),(64662,43,48),(4206,43,50),(70158,43,52),(0x9dd2c,44,44),(0x1262dd,44,47),(0x837ec,44,49),(0xd893d,45,48),(33803,46,48),(0x2b5fc,46,54),(0x71ed5,47,47),(0xb9c39,47,50),(0xc784c,48,50),(0xa77ec,48,53),(0xd92fc,49,50),(0x257c8,49,52),(0x32034,51,52),(0x11eb6e,52,52),(0x31e33b,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(66165,![1,-2,3,1,-4,2,2,-3,0,2,-1,3,-1]),(1703,![6,1,7,9,9,-10,-10,-18,-27,-15,24,34,40]),(689,![18,1,14,4,-5,-11,-11,16,-24,40,-7,-28,23])]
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
theorem conclusion : AffineWireTree.Solves t1315 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1315

namespace W113Vega13.C04.N1317
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1317
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1317.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x6a6dd,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013502]⟩,⟨2,0x5b08b,0x1110010001112,[.raw 2 0x15f7f57 6 0x13702013302]⟩,⟨2,39843,0x1110010002111,[.raw 2 0x15f7fd5 10 0x1370201330131012c06]⟩,⟨2,27327,0x2111011000011,[.raw 2 0x3575ff5 6 0x13502012c02]⟩,⟨2,0x18ce9,0x1011010200111,[.raw 2 0x1d77fd5 26 0x7d34019632062b012a01fa223c1946160a0f320e02ac13012f02]⟩,⟨2,22413,0x111211000011,[.raw 2 0x3575ff5 10 0x1350133013006012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1317.length) := [(1863,0,0),(1944,0,1),(2813,0,2),(1786,0,3),(2404,0,4),(2128,0,5),(2928,0,6),(1475,0,7),(2280,0,8),(2131,0,9),(3380,0,10),(1994,0,11),(3327,0,12),(0x150efc,0,54),(991,1,1),(1699,1,2),(3240,1,3),(3534,1,4),(2020,1,5),(2204,1,6),(2641,1,7),(2362,1,8),(2501,1,9),(2196,1,10),(1846,1,11),(2445,1,12),(985,2,2),(3189,2,3),(2789,2,4),(2829,2,5),(2393,2,6),(1490,2,7),(2177,2,8),(1822,2,9),(2491,2,10),(3063,2,11),(2080,2,12),(1059,3,3),(1804,3,4),(2216,3,5),(2116,3,6),(2561,3,7),(2290,3,8),(2419,3,9),(1876,3,10),(2340,3,11),(2021,3,12),(0x200ce7,3,52),(1192,4,4),(2398,4,5),(1982,4,6),(2272,4,7),(2190,4,8),(1691,4,9),(2660,4,10),(2120,4,11),(1867,4,12),(0x49a9a,4,34),(532,5,5),(2870,5,6),(3163,5,7),(2547,5,8),(3744,5,9),(2152,5,10),(1094,5,11),(3791,5,12),(1268,6,6),(1883,6,7),(2380,6,8),(2047,6,9),(2698,6,10),(2976,6,11),(2273,6,12),(1666,7,7),(2648,7,8),(2367,7,9),(1902,7,10),(3033,7,11),(1393,7,12),(0x2a9fff,7,22),(0x46235,7,25),(0xf06a9,7,29),(0x504a13,7,34),(0xcfbeb5,7,36),(0x326baa,7,46),(0x19fdf4,7,52),(0x23dc3f,7,54),(1243,8,8),(2500,8,9),(2308,8,10),(2546,8,11),(2277,8,12),(906,9,9),(2105,9,10),(3925,9,11),(1090,9,12),(1675,10,10),(1886,10,11),(3089,10,12),(0x361bca,10,34),(655,11,11),(3797,11,12),(0x2ec824,11,49),(715,12,12),(20182,14,31),(0x84907,14,49),(53048,14,51),(93585,15,49),(71023,16,43),(1323,18,43),(0x2f8c7,18,44),(0xd047b,18,55),(19241,22,46),(8041,22,55),(0x464f8,24,36),(0x6719f,24,47),(0x5aca5,24,52),(41534,25,25),(0x27e97,25,46),(543,26,43),(88414,26,52),(4958,28,43),(11285,29,43),(2738,31,43),(0x5bddf,31,50),(0x41ecbe,34,35),(13389,34,43),(0x1cd2f,34,46),(0x3e68b,34,49),(0x4451b2,34,50),(0x6195ea,34,51),(82068,35,35),(0x60bf37,35,36),(90588,35,42),(0x1a82e9,35,45),(0x21c7a4,35,49),(0x248ba0,35,50),(0x1ee29e,35,54),(0x4203b4,35,55),(0x675f60,36,50),(0x230de4,36,51),(56127,38,49),(1648,42,43),(0x2005a,42,44),(1817,42,50),(52707,42,51),(34360,42,55),(12912,43,47),(15917,43,49),(23231,43,50),(63093,43,53),(0x1a96e,43,55),(0xae5c3,44,47),(0x833fa,44,49),(0x107806,44,51),(0x801d6,44,52),(0x2a8d1d,45,50),(0x2ccc4,45,54),(0x3ee44,46,52),(0x2b3ce,46,55),(0xbc466,47,47),(0x10908d,47,52),(0x61fe9,48,48),(0x16aab3,48,52),(0x7be2c,49,50),(0x2b501,49,52),(0x113873,49,55),(0x43059,50,50),(35461,50,51),(0x37596e,51,54),(0x29fd7a,52,55),(0xcd483,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(723,![0,25,-26,-8,40,-4,-17,19,-1,-21,25,-30,-8]),(362,![7,9,-15,0,-8,40,-12,-16,-2,-34,6,40,-39]),(0x2151f,![0,0,1,-3,-4,1,4,4,-1,0,3,-2,-2]),(247,![40,-7,14,-13,3,-4,12,-34,-7,-17,30,-6,19])]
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
theorem conclusion : AffineWireTree.Solves t1317 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1317

namespace W113Vega13.C04.N1320
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1320.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x115a0bc5848520f5c44e9a8,0x1000100111200,[.raw 2 0x1fdf57f 24 0x12c02323928322d2d022b5a23041c141b280e020d019113]⟩,⟨2,0xa32e6c34d83fdc244720de,0x1000100121100,[.raw 2 0x1fdf75f 24 0x12c02463914322d2d012b5a23121d021c0a1b300d018c13]⟩,⟨2,0x1bc46ee3d19263b525974a4,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013502]⟩,⟨2,0x7b43aaeb456e29b44b5d1e,0x1101210000,[.raw 2 0x3f5ddff 12 0x1370201300223020c020008]⟩,⟨2,0x45d4b4f54c6e540289a6aa,0x2101110000,[.raw 2 0x3fdd5ff 8 0x137020138020b04]⟩,⟨2,0x40e85540cc9e0532ca476e,0x1110210001110,[.raw 2 0x15f7f57 8 0x130020c04013302]⟩,⟨2,0x3af2fa12b945b66e3c4eec,0x1110210001111,[.raw 2 0x15f7f55 10 0x1380224020b06013702]⟩,⟨2,0x67d9d4695c83df91ffc530,0x2111011000011,[.raw 2 0x3575ff5 6 0x13502012c02]⟩,⟨2,0x8f05ff437b354f73dc1676,0x1101210001,[.raw 2 0x3f5ddfd 10 0x1330201300223020c06]⟩,⟨2,0x48bfcf901c42c249e151b0,0x100101112000,[.raw 2 0x37dd5ff 6 0x12f02013802]⟩,⟨2,0x313a7e01666d14ad2ae5f6,0x100101211001,[.raw 2 0x37ddd7d 31 0x12f0200040a381e37193628340a32022b1e233c2204180616060e0a0d4119]⟩,⟨2,0x86d9f814191a88f2187ea8,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13802012f02]⟩,⟨2,0x1f15ede0d0a5792f2e328c,0x1012010001111,[.raw 2 0x1df7f55 8 0x138020137020b04]⟩,⟨2,0x17c4af3db969d278901318,0x1112010001111,[.raw 2 0x15f7f55 8 0x138020b04013702]⟩,⟨2,0xc35b20e9c4dd3214e74f0,0x1110010201110,[.raw 2 0x15f7f57 10 0x1300223020c06013302]⟩,⟨2,0x46617eb441598ecd0f50ee,0x1110010201111,[.raw 2 0x15f7f55 12 0x1300223020c020008013702]⟩,⟨2,0x4659c45ce44ee15e842f20,0x1001001110021,[.raw 2 0x1f7d5fd 17 0x1933192e012b01293223320c320d013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1320.length) := [(0x8f4b5264cc886cc5866874,13,13),(0xc4dcd2c5ce94052704c236c,13,34),(0xbdc920ce8c85d3fbddd9194,13,36),(0x70f0cd6fc774a39efe145ac,13,46),(0x9a1f91fb353aa4130199d8,13,49),(0x130cd552eccf5911cef2570,13,52),(0x5cfd8ba34ff073bae89140,14,14),(0x112f742d714f740355afdba,14,52),(0x6d8aa7d858a67b47a295f10,15,34),(0x16d30f6e235a9a32353aba6,15,46),(0x18ce9141b7146bd0c1b9176,15,49),(0x390a748eac19183fbaee66,15,52),(0x8f053a1bbf8303d31edce2,16,48),(0xd07582b544976a1a785d70,18,31),(0x4e8f57eeff03fac15505cc4,18,35),(0x31ddf66651f143d56126d0,18,43),(0x3e10de1668af9f54a83d412,18,44),(0x6b2cce8c8198c6f9d724cc,18,57),(0x60e68746e291fd79906c444,22,34),(0x191921b6b135cc54dbd7a8a,22,56),(0x5df04e39e6c635a441f12e,23,57),(0x14c35f4311fafb659ff1be4,24,44),(0x1b73b2ffec6adb494fce592,24,46),(0x1ad754549a0b6d60f0a71d0,24,47),(0x1d47fa0f5335b389ad7b818,25,56),(0x93f37016e29229a43c70ac,26,34),(0x4ffced307a955edd73c9c,26,46),(0x6ace6175797978dbc378da,26,48),(0x6be0d9f17e8a347b58363c,26,49),(0x842815a45d72aeb01173ae,27,49),(0x1c5afa4930a8166421ed1b4,28,36),(0xdf48ca81a5221364480158,28,46),(0x52f58e507255110fe5c5bbc,29,35),(0x74d088586ee95539c0f4b14,29,36),(0xf6717e50f1c6461cd97734,29,45),(0xe1956a94d54c1d58b3d22,29,46),(0x124a83209595e390842a692,29,57),(0xfcaca9a1ce0ccb0706c334,30,56),(0x472ad97993b7eb1e04a7b2,31,45),(0x9b7e56f3acf0b395c2165e,31,56),(0x7d86cb5f35b240b1c7dafcc,32,36),(0x41571aa1ffeadd2910a77a0,33,34),(0x104b169fa89309e2740a5ac,33,49),(0x195d5f814bd7f10c9446160,33,52),(0xf37509126b829344a75a220,34,34),(0x2d0eacb107ed7ae93b1ce2,34,43),(0xbeb04fba26e86aa25290bc2,34,57),(0x9e4b06f69431dea83557f8,35,48),(0x11d7c30b51778980de255e22,35,54),(0x9b8aec9deb7017507c587a,36,43),(0x137c4726299bf8c3c3ee27f2,36,57),(0x42b53b8a150cafedc9f057,38,49),(0xd3952c83b1e4887518d5b,39,56),(0x2e41f70885aca5903b2987,41,57),(0xc8e601a8a8cb74dbb85c3,42,56),(0x41503f6d8889e54860414,43,43),(0x3f7445d8fdd06a684d5f58,43,48),(0x118c87ea1212c96612ab21,43,49),(0x4c5ef9cd229f3dc2994bcd,43,52),(0x23e2157fb050b04b849d73,43,54),(0x38b7218c34cf775262daca,43,55),(0x20dbacd01d99d20990cf7a,43,56),(0xc318d34a38dcdf2224cd34,45,45),(0x477b07d761bc54ef4a9df41,45,50),(0x1d3a8fd5b21f979f161799,46,50),(0x64f3c67493e87fc499b7fd7,46,57),(0x35ce13bd6a4a3b874b89840,47,50),(0x2a4d7198f1156b9b2993cde,49,50),(0x1f0cbb9869e7c087a01c57a,50,50),(0xce7d48b6313d3fabf48946,50,52),(0x340d590d04ed058168a73f4,51,51),(0x10ddcba98bfa0be4782aa92a,52,57),(0x3bfc6dad62026ec2cbc9879,54,57),(0x4c003c53f05d6c10332ae57,55,55),(0x3dfa8c3d4d1761e21895ee4,55,57)]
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
theorem conclusion : AffineWireTree.Solves t1320 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1320

namespace W113Vega13.C04.N1322
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1322
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1322.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x89581,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013502]⟩,⟨2,17562,0x2000100111101,[.raw 2 0x3fdf55d 8 0x12c020004013602]⟩,⟨2,0x21e68,0x1112010001111,[.raw 2 0x15f7f55 8 0x138020b04013702]⟩,⟨2,43892,0x2111011000011,[.raw 2 0x3575ff5 6 0x13502012c02]⟩,⟨2,44523,0x111211000011,[.raw 2 0x3575ff5 10 0x1350133013006012c02]⟩,⟨2,8081,0x100101211000,[.raw 2 0x37ddd7f 27 0x12f024b3a32344b32062b012901fa2246163c150a0f320d02f715]⟩,⟨2,0x1a080,0x1110210001110,[.raw 2 0x15f7f57 10 0x1350130012c06013302]⟩,⟨2,17546,0x1110210001111,[.raw 2 0x15f7f55 12 0x1350130012c020008013702]⟩,⟨2,60355,0x1001001011021,[.raw 2 0x1f7dd7d 39 0x12e0203903a02933703c23604bf32079d301c2b03290baa240eec23058a22320f02de0708cc19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1322.length) := [(1410,0,0),(2663,0,1),(2709,0,2),(2699,0,3),(2717,0,4),(2814,0,5),(2840,0,6),(2829,0,7),(2836,0,8),(2825,0,9),(2833,0,10),(2817,0,11),(2769,0,12),(0xd8e07,0,16),(0x19ee2,0,18),(0x4fb9d,0,19),(16244,0,39),(0xcade6,0,49),(0x22c3d4,0,57),(753,1,1),(3809,1,2),(3345,1,3),(1831,1,4),(3091,1,5),(3004,1,6),(2521,1,7),(3049,1,8),(3809,1,9),(1953,1,10),(3026,1,11),(2436,1,12),(594,2,2),(2860,2,3),(4512,2,4),(2443,2,5),(2278,2,6),(2826,2,7),(2379,2,8),(1605,2,9),(3426,2,10),(2261,2,11),(3027,2,12),(1275,3,3),(2882,3,4),(2507,3,5),(2668,3,6),(2652,3,7),(2511,3,8),(2381,3,9),(2826,3,10),(2825,3,11),(2927,3,12),(0x52c90,3,46),(586,4,4),(3037,4,5),(3118,4,6),(2548,4,7),(3045,4,8),(3877,4,9),(1942,4,10),(3091,4,11),(2369,4,12),(1085,5,5),(2978,5,6),(2432,5,7),(2173,5,8),(2263,5,9),(2710,5,10),(3809,5,11),(3818,5,12),(1295,6,6),(3087,6,7),(2996,6,8),(2606,6,9),(3185,6,10),(2154,6,11),(2427,6,12),(1254,7,7),(2452,7,8),(2780,7,9),(2534,7,10),(3773,7,11),(3531,7,12),(0xda1837,7,34),(0x61fed3,7,36),(0x622cc2,7,46),(0x27c22,7,47),(0x695c7b,7,52),(1088,8,8),(2289,8,9),(2736,8,10),(3825,8,11),(3840,8,12),(878,9,9),(3302,9,10),(2925,9,11),(3444,9,12),(1135,10,10),(3707,10,11),(3217,10,12),(175,11,11),(886,11,12),(0x20630c,11,45),(480,12,12),(0x34001,13,45),(0x592d1,13,49),(84055,14,45),(0x5fbf6,14,49),(6618,15,43),(0xb1900,15,45),(30131,16,43),(12044,18,43),(7646,23,43),(0x2aef5,24,34),(0x2c773,24,36),(0x2264f,24,46),(0x2e744,24,47),(0xd2e65,24,52),(83020,24,57),(14363,31,43),(20810,31,46),(0x4b9d5,31,47),(0xac1f1,31,52),(58526,31,57),(0x3429a,32,34),(0x4a14a,32,57),(0x3f6bc0,34,35),(0x69bab1,34,44),(0x227c54,34,48),(0x46c4e7,34,50),(0x5a34f3,35,35),(0xd32d2b,35,36),(0x1b4aff,35,45),(0x3b4bf3,35,49),(0xd7666,35,50),(0x589de,35,51),(0x2ddf23,35,53),(0x44c1c3,35,57),(0x200b7b,35,58),(0x63858c,36,50),(7457,37,43),(0x5300d,40,47),(890,41,43),(2427,42,43),(22978,43,45),(84597,43,48),(24247,43,52),(17780,43,56),(36068,43,58),(0x12382a,44,46),(0x267cd9,44,47),(0x1eefe4,44,52),(0x346f14,44,57),(0x2cb6a,44,58),(0x24131,45,49),(0x28dd73,45,50),(0x11024f,45,56),(0x47704,46,47),(0x62689,46,48),(0x244af,46,50),(0x27f92a,47,48),(0x81891,47,50),(0x190007,47,55),(0x88351,47,56),(0x1486b6,48,52),(0x112f1d,48,57),(0xaec28,50,52),(0x972c9,50,58),(0x9dbe7,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(280,![0,29,-33,-4,33,6,-16,15,6,-21,26,-40,-19]),(915,![0,21,-21,-8,23,-25,3,-13,-25,-27,1,34,40]),(59621,![0,4,-4,0,4,-1,-2,2,-1,-3,1,-1,2]),(0x2ccac,![0,1,-3,-4,2,0,1,-2,0,4,-2,-3,-2])]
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
theorem conclusion : AffineWireTree.Solves t1322 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1322

namespace W113Vega13.C04.N1323
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1323
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1323.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x62f8beb4f0b82be925c0a,0x1000100121100,[.raw 2 0x1fdf75f 28 0x12c02193a0f333c32192d022b28231e22021d041a140d01a0076917]⟩,⟨2,0x1baf7c37fca354e1aaa30ca,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013502]⟩,⟨2,0x5f2fd3c574c9f9cefd0c30,0x1101210000,[.raw 2 0x3f5ddff 14 0x1370201350130012c022302000a]⟩,⟨2,0x26f7c72757b798bc1c4f00,0x1110210001111,[.raw 2 0x15f7f55 12 0x1350130012c020008013702]⟩,⟨2,0x5c40a7154ebd654ee336a4,0x1101210001,[.raw 2 0x3f5ddfd 12 0x1330201350130012c022308]⟩,⟨2,0x397b270a3a05b7d02139de,0x100101211000,[.raw 2 0x37ddd7f 26 0x12f027d34019633062b012901fa2246160a0f3c0e320d02ac13]⟩,⟨2,0x5c8e4063cce7700ca66e8,0x100101211001,[.raw 2 0x37ddd7d 31 0x12f0200040a381e37193628340a32022b1e233c2204180616060e0a0d4119]⟩,⟨2,0xa0d929dc7cbdf6466e9266,0x111201000010,[.raw 2 0x357dff7 14 0x1390137013006012c0207020006]⟩,⟨2,0x679b783e543de68e15b920,0x111201000011,[.raw 2 0x357dff5 12 0x1390133013006012c020704]⟩,⟨2,0x15749f93b5e7c8a8cf7cce,0x1201110000,[.raw 2 0x3f7d5ff 12 0x1370201350130012c020008]⟩,⟨2,0x16939525a7d5d3a3c36672,0x1110010201110,[.raw 2 0x15f7f57 12 0x1350130012c022308013302]⟩,⟨2,0x518555dc5ff6d8c19bee30,0x1110210001110,[.raw 2 0x15f7f57 10 0x1350130012c06013302]⟩,⟨2,0x6d3fd5e0fa2812fb3edbd8,0x100101112000,[.raw 2 0x37dd5ff 6 0x12f02013802]⟩,⟨2,0x8d2c82a62ec4fc219fe86,0x110110001120,[.raw 2 0x35d7f5f 28 0x130025f39052e642c042b0220281c5019021602150413020d01d217]⟩,⟨2,0x12d9c64dd058b7078e80d6,0x1110200001110,[.raw 2 0x15fff57 12 0x1390130012c060133020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1323.length) := [(0x3b4d200f1e5f40b7d064d4,0,42),(0x727fb85c1c52a9804fe6c0,13,25),(0x119f505f631a9a85baac6d0,13,34),(0x6ad277fc037006be8c698e,13,56),(0x9d8ffc60fb9a94236ec93a,14,46),(0x23537af73c9f1e6a8b79e4,14,49),(0xa77e2b4b74d3611b5e55cc,14,57),(0xbf933c83940d453ff53a78,15,34),(0x7e7f19a78cfcaa7efe095e0,15,36),(0xf1fb7c0590cf057bb29a62,15,52),(0xc6b01a3ea9a7420af69f92,16,58),(0x14f32f68ef02d173628492,18,43),(0x13a4f4d676047e6618de666,18,47),(0x643897ceaae75cb5c02568,18,58),(0x5d1b9549f05ddf273f04efc,22,34),(0x1d16da498055009cb71ab22,22,50),(0x6bf6c28c7eb77ebc041d16,22,58),(0x7a360ed8cc2ae8b53bb78,23,43),(0x829f60558e8f1296572634,23,44),(0x15004b71222674f756fbfe,24,46),(0x1f12ba5bfce271be858f71e,24,47),(0x33208fa5d5b41683fe0e8b6,24,52),(0x2a4324115761daea22dabe,24,55),(0x1957c0742dffb9c2e6c9f3c,24,57),(0x5edfe727afd25572a9ff28,25,52),(0x1743b1227d9a06375414a,25,56),(0x8923b8e97875976d606138,26,34),(0x1213f5dc30fc4a3ce511602,26,49),(0xb3f1fce2907e4f282e69c,26,58),(0xc0be1c9508cdf8f34c89e,27,55),(0x115d93e16e1546ab8a2c7fc,29,34),(0x5d097be8efbec37f64926,29,51),(0x6c14e0de771972fef49a10,29,58),(0x6ac6e03ffb12ddc66e8224,31,31),(0x5a7d845a7390a015b33416,31,44),(0x6e0912094d336381a46274,31,50),(0xfb508d3f8945fa4f941588,31,51),(0x107046c5f2d09a64f9fec88,31,52),(0xa1ed71988543771549ceda,31,55),(0x23e45d1b034827e1c66bd50,32,36),(0x75b6ba67b1fe4fc2dc4798,32,47),(0xf6c44366f1b4ec20a62728,32,57),(0x1b65f1cce2fd60fe37a03c8,34,34),(0x1354330e1906c73a72ab68,34,41),(0x27ecc15508358f237c4c94,34,43),(0x3ea1023e1b9fa5817bf0d16,34,48),(0x82ce2d71c6d0ebb617a00,35,39),(0x3c3693da9f39ba44544e6d0,35,48),(0x1fcd1e93912f7f30a01642c,35,54),(0x2546aacadb641535b4e0536,35,57),(0x5aa123938dccf3167ee70,36,43),(0x45972f9f299cbe545f6f70,38,49),(0x1ecbb9b32e83dc337291d,39,43),(0xde037665838c82961dd2e7,40,50),(0x5ff06306d19da22d0cdf3e,41,58),(0x83a1d03c1e551de9174e,42,43),(0x6164870a214b455446d9,43,43),(0x792ebdc3ef285bf663c660,43,48),(0x2e296f6eea70c8ddede5e,43,49),(0x1aba86023be7eb977f4e7e,43,52),(0x622654e2de35d9f4eb4888,43,55),(0x5c5f51dae66a2691d32ec1,43,57),(0x1c74a28a69d336561dbdba1,44,47),(0x1b79993fa4bd5110cda3a8a,45,50),(0x10c2ab43e7fdcef75958f2b,45,57),(0x1c6c6c2d12f0e2d108050e1,45,58),(0x3eabb45d6be58572182e74,46,46),(0xdf24ad837daf4227e6edaf,46,58),(0x50c48cb5ca8893f9e99ac,47,47),(0x75293a6dc9fae1913848d08,47,50),(0x39e59fe3a41a0473c40d8ca,48,58),(0x26eb7c7113d9098e7269ae0,50,51),(0x9ab506fd1084d50353eb90,50,57),(0x35cac18c7df3828ea4b0787,51,52),(0x3d62f5b73b55110ef8c9211,51,55),(0x2da3fd36b3ad31d7e2872d3,55,55),(0x824f228cbb49d343b8bb21,56,58)]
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
theorem conclusion : AffineWireTree.Solves t1323 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1323

namespace W113Vega13.C04.N1326
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1326
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1326.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x7767249168c8848328,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c021e3a19320531142d012b3223021c0c1b021a0a180c0e5517]⟩,⟨2,0xefc06d40fa02ca6538,0x200100111100,[.raw 2 0x3fdf55f 6 0x13902013502]⟩,⟨2,0xa5b48fef87e4e8e7c0,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013502]⟩,⟨2,0xde0100d2ca32fec68,0x200100111101,[.raw 2 0x3fdf55d 8 0x139020004013602]⟩,⟨2,0x78d2f16f7614771532,0x1110010201110,[.raw 2 0x15f7f57 12 0x1350130012c022308013302]⟩,⟨2,0x19e4c5bf976b944b26,0x1110010201111,[.raw 2 0x15f7f55 14 0x1350130012c022302000a013702]⟩,⟨2,0x1754eefe86230a5b38,0x110012000111,[.raw 2 0x35f7fd5 30 0x13a0201963719366434322f01af2e322c0129012703261414281202c517]⟩,⟨2,0x2c5abbcc0432bc0f94,0x1110012001110,[.raw 2 0x15f7f57 12 0x13a01350131022c08013302]⟩,⟨2,0x17f778d2f0ce9661c0,0x1110012001111,[.raw 2 0x15f7f55 12 0x13a0135012d022c08013702]⟩,⟨2,0x4e658290187eb8ef04,0x1110210001111,[.raw 2 0x15f7f55 12 0x1350130012c020008013702]⟩,⟨2,0x44c4eea479cea33c40,0x100101211000,[.raw 2 0x37ddd7f 26 0x12f027d34019633062b012901fa2246160a0f3c0e320d02ac13]⟩,⟨2,0x5d39446f8cfd97caa0,0x1001102111000,[.raw 2 0x1f5f57f 30 0x1963719366434322f01af2e322c0129012703261414281202c517013a02]⟩,⟨2,0x78cc9f354a3634252,0x101001210010,[.raw 2 0x377ddf7 28 0x1939283841374131052b5a23502202131812220d0182150134020004]⟩,⟨2,0xac2ee706e3b41508d6,0x101001210011,[.raw 2 0x377ddf5 29 0x2d3819330a32282d032b3c233222041d081a1012020e0e0d5519013402]⟩,⟨2,0x1754eefe86230a5b38,0x1011010200111,[.raw 2 0x1d77fd5 26 0x7d34019633062b012901fa2246160a0f3c0e320d02ac13012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1326.length) := [(0x1293435290db1d73e64,0,27),(0x47bcd2fd77f76f90930,10,48),(0x33f7a160d5fc6eea88,13,13),(0x9b4dc91d0c6faf5e60,13,34),(0x1eba41287180e8f84cc,13,36),(0x648d906dbe1a13d4a4,13,45),(0x2179826190ae54b6c12,13,46),(0x3e4f91bcb51b2231b4,13,56),(0xc82eb6613524e4a3b4,13,58),(0x4e3d2ebfbe9e3c33c8,14,14),(0xf6c42e9b180e2b7cc,14,43),(0x141e72c5aa2c510c16a,14,45),(0xcdc1dcc4dfd95ca0fe,14,46),(0x46a1e7c30dd979c1130,15,34),(0xb44e7bfbc87a7fb364,15,36),(0x2e59f3141bec4a82848,15,46),(0x7ecfdbebc55bb360aa,15,49),(0x946d0ef60ca5be6c30,16,57),(0x33e943b0114a2a4d80,17,56),(0xbc7a4151c45a221210,18,35),(0x2a66467d6de3d5269a,18,43),(0x63647448e87f4ad502,18,45),(0x397f0776a3a3905e49e,18,46),(0x3eca17c7dffc9c8c8,18,56),(0x35ca8c0c34328bb9516,18,57),(0x1fa620a78ce574958ac,18,58),(0x6685d7bdab24b49b18,22,22),(0x69a307ceae82fbe0,22,43),(0xc251ff183dd4f996a4,22,49),(0x7b10102f74d3c61c82,23,46),(0xd831471202033384a8,24,34),(0x3d3ef7b65eabb70ba4,24,45),(0x11e20beb7a479c89ef6,24,46),(0x48bea95c1b130f739a2,24,52),(0x161592ab76c761b67c,24,56),(0x82812234191445304e,25,46),(0x927e04498cb88cdff4,25,48),(0x3bc682f2a4c18e98e10,26,34),(0x426046cf05016cbbb40,26,36),(0x94a92a46eea2bec18a,26,49),(0x18c7900432c9337fa0a,28,57),(0x23e40b63c9b9900a1d8,29,34),(0x2058da965150ed999f2,29,45),(0x16e5a6f6dde5ce54c46,32,52),(0x25658bfffb2831c70e0,33,34),(0x35129d1c158c26805c,33,45),(0x1bff0cac9ce78f42224,33,48),(0x161817be18633b3ecb4,33,56),(0x196bf58c1a934284228,36,48),(0x269a26d9981126eb0b,38,45),(0x15b33e12899e8adfea,38,49),(0x4b9405dcc0593a9fe,38,56),(0x838520c74b59b712a,39,57),(0x13c6b6cb509ddc345,42,43),(0xcc9951a9a996adf3d,42,57),(0x3c69537a8c6e3bb3d,43,43),(0x2987d910e33b6205bb,43,49),(0x5d62f4e74f6c7925e,43,52),(0x1c19a8439dc451f8c5d,44,49),(0x1210bdae67b8f5f12f3,45,46),(0x5962255e4630b23049,45,50),(0x29fab79556b90c8c766,46,53),(0x1660e5a1c0e8485dc56,47,50),(0x72e3184e3a085f5e1b,48,52),(0x5822ef45afe764d2f04,48,58),(0x284ab850d911d9b03f7,50,52),(0x8ce967092f092b462e,50,56),(0x3588e5c68fbbb24835b,51,51),(0xed183c5226eb911d19,52,57),(0x1b179db2fe5e9e654ea,53,58),(0x52372a6ec5f4cd090d3,54,57),(0x12f1e48dabe93d6858,54,58),(0x30c115ca2525e72e18b,55,55),(0x2bf048fc66ab9cab828,56,57)]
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
theorem conclusion : AffineWireTree.Solves t1326 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1326

namespace W113Vega13.C04.N1327
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1327
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1327.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x604eb28c715fa663bedc,0x200100111100,[.raw 2 0x3fdf55f 6 0x13902013502]⟩,⟨2,0x53044734418a43a96adc,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013502]⟩,⟨2,0x110d28ed61da53689e8,0x2000100111101,[.raw 2 0x3fdf55d 8 0x12c020004013602]⟩,⟨2,0x33d1ae77a6af518877a,0x110211000110,[.raw 2 0x35f5fd7 30 0x7d384b3719367d344b30062b0126321f141b140e320d01fa17013a020004]⟩,⟨2,0xf718e10e78834a2d686,0x110211000111,[.raw 2 0x35f5fd5 25 0x19381434012b0a240c1f0c1b0215020f0a0d32003c15013a02]⟩,⟨2,0x14d5505a71ba380de3e8,0x100101211000,[.raw 2 0x37ddd7f 26 0x12f027d34019633062b012901fa2246160a0f3c0e320d02ac13]⟩,⟨2,0x2bdd298f6152d192b28c,0x1001200111001,[.raw 2 0x1f7f57d 30 0x13a0200047d384b3719367d344b30062b0126321f141b140e320d01fa17]⟩,⟨2,0xd6101a446f768cec0a6,0x101001210010,[.raw 2 0x377ddf7 28 0x1939283841374131052b5a23502202131812220d0182150134020004]⟩,⟨2,0x1edb7bff053320a594f2,0x101001210011,[.raw 2 0x377ddf5 29 0x2d3819330a32282d032b3c233222041d081a1012020e0e0d5519013402]⟩,⟨2,0xb54e79eac7daaac8504,0x1011010200111,[.raw 2 0x1d77fd5 26 0x7d34019633062b012901fa2246160a0f3c0e320d02ac13012f02]⟩,⟨2,0xbf707ad6cbf4ea65a90,0x1110010201110,[.raw 2 0x15f7f57 12 0x1350130012c022308013302]⟩,⟨2,0xdbefa1f497407e37c0e,0x1110210001110,[.raw 2 0x15f7f57 10 0x1350130012c06013302]⟩,⟨2,0xd319a47e392b2bc2bce,0x1110210001111,[.raw 2 0x15f7f55 12 0x1350130012c020008013702]⟩,⟨2,0x13b2efd0631def4bba1c,0x1001001011021,[.raw 2 0x1f7dd7d 32 0x12e0202ac3802ac3402c5300d2b082902de2304d82201821b0a0f320d058a15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1327.length) := [(0x7e42b5f86ffa22d33e6,0,42),(0x22c0bac163f498c530fa,0,43),(0x77f5cc3a93ad21b4bb810,4,34),(0xbcd2eecf2f2e31b57e648,4,36),(0x8a13b1206a46d8213ba0,7,29),(0x2b14b88bb400cc44a70,13,25),(0x3c1c165328941eff4bf4,13,45),(0xf2756b2f78e1afccbffc,13,46),(0x500510c36cb9e84521e8,13,49),(0x5d9d937578e79e08608,14,14),(0xa651ddda340e6be31a8,14,43),(0x123462ac683ec7fbdbf0,14,46),(0x1839c9f25b08a743da14,14,51),(0x5050d4c7a376443afb74,15,45),(0x5efade138066bd49b70,15,46),(0x4ac942998885deb03420,16,35),(0x660437ec1cefe5cd408,18,43),(0xc96347acefb715be4d70,18,46),(0x93260b0a3dbe088ff5fc,18,57),(0x26dad692b0424c93bbc0,22,22),(0x460ebbe2c7bf74231448,22,24),(0x94506b6660e7a0a6280,22,35),(0x53a947a41618a2c3294,22,43),(0x4abeba3e9effa5045d08,22,44),(0x931ab8d1810fafa273e4,22,50),(0x71c48128f3318c0fa14,22,51),(0x47b393bd05591fc49194,22,57),(0x62287e24319059b7122,24,45),(0x41139227a02949f843ac,24,46),(0x47f8b4cbd289236e1122,24,49),(0x51f73ee7a9d48386fb84,24,52),(0x8e4da52da74615b5c4ec,24,56),(0x5af532e3b54ee5a96230,24,58),(0x14854a7b0d4bdcebd18,25,25),(0x92d308c2eb042d72a148,25,49),(0x1a630d5e3ddcdc7cf0d0,26,36),(0x30e59e8cb246f919fb0c,28,50),(0x37b51f799c5aa2f49da8,28,57),(0x27bfb60374f448b8fbd0,29,35),(0x10ef666048c89871ca08,29,50),(0x739a728337d6ff749e8,31,31),(0x2a9b1e680bfc69ec0a78,31,49),(0x4c2e5c99eb7514b92a4,31,50),(0x47ac228cbb6a0d2708dc,31,56),(0x7546820bb7536b44d396,32,45),(0xab56cbe8469c2540a902,32,49),(0xa01c78dc4ea9c494d314,32,56),(0x861a50e906aafd015160,32,58),(0x2861c082ca08d7efcc1c,33,49),(0x388338fca4e2fea02a4,34,43),(0xc3d0f0d5a32997341c04,34,46),(0xc2699a3ff6283a62a5c,35,41),(0x3ec7f19b98d066c699a,38,56),(0xd54702e32b88789f414a,40,52),(0x116fd6a0e91f7adc76,42,43),(0x1ea74c4c7239a699650,42,46),(0x33486dab2cedd642b32,42,50),(0xf921a26e47f231ba382,42,57),(0x2a990af2c5b1eca5dba,43,43),(0x378db32fc8acf0475a28,43,45),(0xa6cdc999bfb809cdf60,43,50),(0x358e0c7593efc46ca6dc,43,52),(0x412ca74378626b8654ae,43,56),(0x1ec582bc2e23ca6ade7c,43,58),(0x10f75f3f83cefe343450e,46,57),(0x7eaf73b151da0a5c6528,48,48),(0x12de1e539afe66a996ee,50,51),(0x7763ca7d6eb3b3fcf73a,50,56),(0x6910c6a4a3024534a344,50,58),(0xef2d4ca610649df66dd8,51,51),(0x2ef01fef8a0a6aac4b85,51,55),(0x1750fbe84d8c44493e9d2,52,52),(0xccc40d8d7745be0445fa,52,55),(0x184105528e928c5772366,52,57),(0xc2e0b8a621f525d2645c,53,57),(0x70f48daeec715e450755,55,55),(0x21a8e8d7167982493b692,56,57),(0x54b9939bea2161634516,57,58)]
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
theorem conclusion : AffineWireTree.Solves t1327 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1327

namespace W113Vega13.C04.N1328
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1328.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5ae53,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013502]⟩,⟨2,940,0x2000100111101,[.raw 2 0x3fdf55d 8 0x12c020004013602]⟩,⟨2,53739,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201350133013006]⟩,⟨2,8052,0x111211000010,[.raw 2 0x3575ff7 12 0x1360133013006012c020004]⟩,⟨2,0x1d979,0x2111011000011,[.raw 2 0x3575ff5 6 0x13502012c02]⟩,⟨2,59301,0x1011012000111,[.raw 2 0x1d77fd5 29 0x3739053405330532052c012b0a20021f041a08180e0e1e003c19012f02]⟩,⟨2,17110,0x100101211000,[.raw 2 0x37ddd7f 26 0x12f027d34019632062b012a01fa223c1946160a0f320e02ac13]⟩,⟨2,1351,0x1101210000,[.raw 2 0x3f5ddff 12 0x1370201300223020c020008]⟩,⟨2,72662,0x1101210001,[.raw 2 0x3f5ddfd 10 0x1330201300223020c06]⟩,⟨2,10952,0x1011010200111,[.raw 2 0x1d77fd5 26 0x7d34019632062b012a01fa223c1946160a0f320e02ac13012f02]⟩,⟨2,54708,0x1011010200110,[.raw 2 0x1d77fd7 15 0x1939012b012632221909012f020004]⟩,⟨2,94531,0x1001001011021,[.raw 2 0x1f7dd7d 32 0x12e0202ac3802ac3402c5300d2b082902de2304d82201821b0a0f320d058a15]⟩,⟨2,81971,0x1110210001111,[.raw 2 0x15f7f55 10 0x130020c020006013702]⟩,⟨2,3775,0x101001210011,[.raw 2 0x377ddf5 29 0x2d3819330a32282d032b3c233222041d081a1012020e0e0d5519013402]⟩,⟨2,33321,0x110110001120,[.raw 2 0x35d7f5f 25 0x130021939052e1e2c012b3c230c1d0c19021502130a124115]⟩,⟨2,14071,0x110110001121,[.raw 2 0x35d7f5d 21 0x13002000419371936192e192c012b01293223320f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1328.length) := [(2016,0,0),(4322,0,1),(4317,0,2),(4254,0,3),(4132,0,4),(4126,0,5),(4019,0,6),(4118,0,7),(4120,0,8),(4088,0,9),(4153,0,10),(4027,0,11),(4111,0,12),(0xc5dd4,0,13),(0x844e1,0,19),(0x2a83c,0,26),(0x56dcc4,0,34),(38754,0,38),(0x26408,0,45),(0x1131d4,0,55),(1607,1,1),(5270,1,2),(3931,1,3),(3140,1,4),(4538,1,5),(4591,1,6),(4353,1,7),(5024,1,8),(4870,1,9),(3336,1,10),(3959,1,11),(3485,1,12),(1737,2,2),(3467,2,3),(4820,2,4),(3897,2,5),(3876,2,6),(3917,2,7),(3310,2,8),(3620,2,9),(4712,2,10),(4467,2,11),(4821,2,12),(2159,3,3),(4601,3,4),(4330,3,5),(4149,3,6),(4126,3,7),(4029,3,8),(4199,3,9),(4355,3,10),(4276,3,11),(4466,3,12),(1486,4,4),(4356,4,5),(4791,4,6),(4595,4,7),(4966,4,8),(5288,4,9),(3494,4,10),(4087,4,11),(3081,4,12),(66479,4,48),(1578,5,5),(4129,5,6),(4476,5,7),(4493,5,8),(3809,5,9),(4785,5,10),(3882,5,11),(4749,5,12),(1862,6,6),(3895,6,7),(3764,6,8),(3666,6,9),(4376,6,10),(4051,6,11),(4770,6,12),(1941,7,7),(3713,7,8),(4033,7,9),(4133,7,10),(4236,7,11),(4366,7,12),(0x90a9dc,7,34),(0x4832e0,7,46),(0xce470,7,48),(0x1b280b,7,49),(0x863ae,7,50),(0x7d232,7,56),(0x4b5e3c,7,57),(1347,8,8),(4090,8,9),(4318,8,10),(4707,8,11),(4675,8,12),(739,9,9),(5674,9,10),(4703,9,11),(5115,9,12),(1504,10,10),(3777,10,11),(3489,10,12),(21560,10,43),(1660,11,11),(4168,11,12),(1240,12,12),(0x5d40c,14,45),(0xc4517,15,34),(0x55f70,15,45),(1773,17,43),(0x929ec,18,35),(1167,18,43),(0x355a1,18,44),(2401,20,43),(16829,24,45),(0x1009a9,24,52),(0x87561,24,56),(4521,24,57),(2791,28,43),(69755,31,34),(0x2578b,31,52),(0x10d4c6,32,34),(0xa0efe,34,35),(0x2b8960,34,44),(0xc3b54,34,48),(0x659d2,35,45),(0x68401,35,46),(0x5a1e46,35,48),(0x6ba36,35,50),(0x416258,35,56),(0xc53fbd,35,57),(62445,36,43),(0x173112,36,48),(38275,37,43),(2336,39,43),(1159,42,43),(32621,43,50),(10799,43,52),(2121,43,55),(1937,43,57),(0x28c2f3,44,45),(0x17579d,44,46),(0xac63f,44,49),(0x24b59c,44,56),(0x7880e,44,57),(0x7f5d7,45,46),(0x287d8b,45,50),(0x107e3a,47,49),(0x199d63,47,50),(0x4784a,48,48),(0x1e25d,48,55),(0x3b850,48,56),(0x1807d8,48,57),(0x146611,50,52),(0x2a5aeb,50,56),(0x2df501,50,57),(0x5c516,52,56),(0x781a2,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(13412,![0,2,-2,1,3,-1,-4,0,-1,1,-1,4,1]),(393,![0,28,-27,-6,34,-8,-14,-8,-16,-40,29,6,23]),(0x1d4ef,![0,1,-2,0,3,-3,-1,-1,4,2,0,-3,-2]),(3899,![0,14,-19,-7,12,14,-9,-13,-38,40,-20,-1,6]),(1987,![0,31,-24,6,-28,-29,28,26,-19,16,28,36,-40]),(497,![0,9,-3,-1,11,4,-9,-6,-38,-35,15,39,40]),(2662,![0,9,-5,0,7,-40,-6,10,10,9,8,-22,36])]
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
theorem conclusion : AffineWireTree.Solves t1328 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1328

namespace W113Vega13.C04.N1330
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1330
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1330.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x16676b8d,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c023c350a343232372d022b6e2304201c1b0416300e020d01b917]⟩,⟨2,0x5bc4188,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x133020c04013002]⟩,⟨2,0x90fe6a1,0x101001010021,[.raw 2 0x377ddfd 33 0x134025f31052e5a2c022b03902402201419281614152a141410160f5a0a02ac1b]⟩,⟨2,0x33592e9,0x111001020011,[.raw 2 0x357dff5 10 0x134020a04012c020704]⟩,⟨2,0x69f405,0x1111001020011,[.raw 2 0x157dff5 10 0x134020c020a06013502]⟩,⟨2,0x7774ac9,0x1101210001,[.raw 2 0x3f5ddfd 10 0x1330201300223020c06]⟩,⟨2,0x7624816,0x1110010201110,[.raw 2 0x15f7f57 10 0x1300223020c06013302]⟩,⟨2,0x310aa0f,0x1110210001110,[.raw 2 0x15f7f57 8 0x130020c04013302]⟩,⟨2,0xdd726e,0x1011010101120,[.raw 2 0x1d7775f 23 0x1931192c012b01263223141614140a0d64110134022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1330.length) := [(0xaafcc,0,0),(0x155aff,0,1),(0x155dfa,0,2),(0x155ec0,0,3),(0x155d8a,0,4),(0x155f14,0,5),(0x15623c,0,6),(0x155f7c,0,7),(0x155fb6,0,8),(0x1561b9,0,9),(0x155d9b,0,10),(0x155c81,0,11),(0x155e4f,0,12),(0x1e362fbc,0,44),(0x108947c4,0,46),(0x103d6a9,0,50),(0xab152,1,1),(0x155f4b,1,2),(0x155d8b,1,3),(0x15609e,1,4),(0x155e55,1,5),(0x1559cf,1,6),(0x155aaf,1,7),(0x155b36,1,8),(0x155b6d,1,9),(0x155f73,1,10),(0x156086,1,11),(0x155d57,1,12),(0xaadae,2,2),(0x1560ae,2,3),(0x1561b5,2,4),(0x155c66,2,5),(0x155bdc,2,6),(0x155ffc,2,7),(0x155d21,2,8),(0x155ad2,2,9),(0x155ecc,2,10),(0x156133,2,11),(0x15623e,2,12),(0xaaf02,3,3),(0x155c8f,3,4),(0x155eb8,3,5),(0x15612f,3,6),(0x155e80,3,7),(0x155f35,3,8),(0x1560d9,3,9),(0x155cd5,3,10),(0x155bee,3,11),(0x155ccf,3,12),(0x1d945f1b,3,36),(0xaae8b,4,4),(0x155f18,4,5),(0x155e79,4,6),(0x155b85,4,7),(0x155dbe,4,8),(0x155fa2,4,9),(0x155e30,4,10),(0x155d04,4,11),(0x155b42,4,12),(0xaaf07,5,5),(0x155dd0,5,6),(0x155fa6,5,7),(0x155ee1,5,8),(0x155d6e,5,9),(0x155f7d,5,10),(0x155fd9,5,11),(0x1560c8,5,12),(0xab158,6,6),(0x1561ee,6,7),(0x1560ca,6,8),(0x1560d7,6,9),(0x155cd3,6,10),(0x155d11,6,11),(0x156033,6,12),(0xab052,7,7),(0x156119,7,8),(0x15618c,7,9),(0x155d76,7,10),(0x155b7f,7,11),(0x155c0a,7,12),(0x2fc761,7,49),(0xab011,8,8),(0x155fb2,8,9),(0x155de0,8,10),(0x155e59,8,11),(0x155fa5,8,12),(0xaaf8c,9,9),(0x155daf,9,10),(0x155eee,9,11),(0x156217,9,12),(0xaaf87,10,10),(0x156056,10,11),(0x155e0d,10,12),(0x161aeb13,10,18),(0x106a2cb38,10,34),(0x19c6a968,10,49),(0xaae30,11,11),(0x155ade,11,12),(0xaac29,12,12),(0x1bb3b941,12,31),(0x13e85843a,12,35),(0x214c6f,12,43),(0xe3750e4,12,53),(0x1eeaebc5,13,44),(0x8461b8f,14,22),(0x219367ea,14,34),(0x2975de0d,14,36),(0x7721c,14,44),(0x1165e81b,14,46),(0xa8aac5f,14,49),(0x153bd03f,15,44),(0x1824697a,15,49),(0x4dcab3,18,31),(0x40ce9917,18,35),(0xa55058,18,43),(0x4b6df74,18,46),(0x12dc5951,18,53),(0x4c611ae,20,35),(0x89c8953,22,35),(0xb19355,22,43),(0x394b056,22,47),(0x8f152f0,22,49),(0x24d197,22,52),(0x2dc26e5,22,53),(0x426cc85,23,46),(0xe5a5d92,24,35),(0xb273b5e,24,46),(0x2102eb08,31,50),(0xd59a9a6,34,35),(0x3a3e18,34,43),(0x582e98f8,34,44),(0x153b999c,34,49),(0x3c25ebce,34,53),(0xd09b047,35,46),(0xeafea504,35,48),(0x29df249d,35,49),(0xe14b4c2,35,50),(0x434ef23,36,43),(0x3e78d31d,36,44),(0xd843fd90,36,48),(0x5e9156e7,36,49),(0x5e156186,36,52),(0x79973a84,36,53),(0x249f5e,37,43),(0xfa6b128,37,49),(0x599d508,37,53),(0x122a04b,38,46),(0x7c612,39,43),(0x37c631,39,53),(0x6484b,42,43),(0x36113c,42,53),(0x3925f5c,43,49),(0x318541c5,44,44),(0x34660134,44,48),(0xdb74186,44,50),(0x303a1c85,44,52),(0x58b03b99,44,53),(0x22e7ab04,46,50),(0xa9aa8f4,46,53),(0x3f0d96da,47,50),(0x77ab2e43,48,49),(0x758ccb7,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5e0733,![1,-2,4,1,-4,0,4,-1,1,2,-1,-1,-1]),(0x34982,![1,-12,15,1,-15,2,18,2,16,20,6,-40,-23]),(0xa5165,![18,-30,-40,18,34,3,16,-15,3,19,11,0,-1]),(0x830b8,![11,-11,20,2,-18,10,7,-2,14,13,-7,-16,-40]),(0x5c59d4c,![0,1,4,-1,-2,-2,-1,-2,1,-2,2,3,0]),(0x11285a,![19,-40,5,15,-17,2,39,24,26,30,-12,-36,-16]),(0xa4470,![24,2,11,29,-11,-18,-2,9,-3,-6,7,5,40]),(0x8afe2eb,![1,0,-4,1,4,0,1,-2,-2,2,-2,-1,2]),(0x27e01,![23,16,-36,23,24,-24,-27,21,4,-38,17,20,40]),(0x1acaecd,![1,-4,-4,1,3,0,1,2,3,3,1,-3,-2]),(0x7c3b3,![19,4,-17,19,24,-19,40,-34,-30,28,-40,-7,32])]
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
theorem conclusion : AffineWireTree.Solves t1330 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1330

namespace W113Vega13.C04.N1332
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1332
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1332.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x18b9d0e9,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020135020704]⟩,⟨2,0x10b9d96,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020134020a020706]⟩,⟨2,0x23adafa,0x2111011000011,[.raw 2 0x3575ff5 8 0x135020704012c02]⟩,⟨2,0x2a2d3c7,0x111001020011,[.raw 2 0x357dff5 10 0x134020a04012c020704]⟩,⟨2,0x4d13cb9,0x1110010201110,[.raw 2 0x15f7f57 10 0x1300223020c06013302]⟩,⟨2,0x569238c,0x1001201110001,[.raw 2 0x1f7d5fd 23 0xf3514330a2c0a24021902180217020f020e1913013002]⟩,⟨2,0x4cff1d6,0x1110210001110,[.raw 2 0x15f7f57 8 0x130020c04013302]⟩,⟨2,0x3703016,0x100101112000,[.raw 2 0x37dd5ff 6 0x12f02013602]⟩,⟨2,0x18163b9,0x110210001110,[.raw 2 0x35f7f57 23 0x130020f3514330a2c0a24021902180217020f020e1913]⟩,⟨2,0x3b1f79a,0x101001020011,[.raw 2 0x377dff5 10 0x13402012c020a020706]⟩,⟨2,0x2a40ac0,0x101001010021,[.raw 2 0x377ddfd 33 0x134025f31052e5a2c022b03902402201419281614152a141410160f5a0a02ac1b]⟩,⟨2,0x2a5c47b,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13602012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1332.length) := [(0x30f04,0,0),(0x61aa0,0,1),(0x61b77,0,2),(0x61aff,0,3),(0x61b83,0,4),(0x61c00,0,5),(0x61c07,0,6),(0x61c1a,0,7),(0x61b68,0,8),(0x61bed,0,9),(0x61bdc,0,10),(0x61b5d,0,11),(0x61d45,0,12),(0x3e3e1d7b,0,24),(0x6ab0466,0,32),(0x2919291d,0,44),(0x30b6b,1,1),(0x61edc,1,2),(0x61f1e,1,3),(0x61988,1,4),(0x61d29,1,5),(0x61dff,1,6),(0x617cf,1,7),(0x61dc5,1,8),(0x61c92,1,9),(0x61dda,1,10),(0x61971,1,11),(0x616f6,1,12),(0x30b21,2,2),(0x61cee,2,3),(0x62294,2,4),(0x6193c,2,5),(0x6175a,2,6),(0x61fc7,2,7),(0x619ab,2,8),(0x618d0,2,9),(0x617f2,2,10),(0x61ce3,2,11),(0x61f1c,2,12),(0x30d06,3,3),(0x61b5d,3,4),(0x61aa9,3,5),(0x61a9c,3,6),(0x61bed,3,7),(0x61a9d,3,8),(0x61af1,3,9),(0x61a9e,3,10),(0x61bbb,3,11),(0x61bdf,3,12),(0x450ed76,3,24),(0x30ac9,4,4),(0x61d44,4,5),(0x61ef2,4,6),(0x616ca,4,7),(0x61d28,4,8),(0x61d75,4,9),(0x61e84,4,10),(0x61963,4,11),(0x61789,4,12),(0x30da4,5,5),(0x61a37,5,6),(0x61dc0,5,7),(0x61b23,5,8),(0x61b6e,5,9),(0x61a78,5,10),(0x61ca1,5,11),(0x61da2,5,12),(0x30cef,6,6),(0x61f0d,6,7),(0x619fc,6,8),(0x61a75,6,9),(0x619f8,6,10),(0x61dc9,6,11),(0x61f5b,6,12),(0x30c18,7,7),(0x61d8f,7,8),(0x61d99,7,9),(0x61edb,7,10),(0x61a0f,7,11),(0x61831,7,12),(0x6d4ae96d,7,22),(0x1e8d7dcec,7,35),(0x5b7249ac,7,45),(0x174481fd,7,46),(0x80bede2b,7,49),(0x1c58fbf8,7,53),(0x30d92,8,8),(0x61b37,8,9),(0x61a48,8,10),(0x61c7f,8,11),(0x61d26,8,12),(0x30dbc,9,9),(0x61aa5,9,10),(0x61cbe,9,11),(0x61d70,9,12),(0x30cd1,10,10),(0x61d65,10,11),(0x61ef8,10,12),(0x30ddb,11,11),(0x61a67,11,12),(0x30d09,12,12),(0x23d7b,14,31),(0x5f18a1,14,43),(0x3f4ae019,15,36),(0x78c6fb0,15,45),(0x525cf40,15,46),(0x17ec9cf3,15,49),(0x470d6fc,18,44),(0xf66304,18,54),(0x21f018ef,22,44),(0x21376ed1,22,48),(0x1da12295,23,54),(0x22513f1,24,36),(0x239af2a,24,40),(0x122bb4f,24,43),(0xac62271,24,44),(0x6aee89a,24,46),(0x167c06d6,24,47),(0x580bbb2,31,31),(0xccd141,31,43),(0x1b82ca95,31,53),(0x1ebc9233,32,34),(0x23c73d92,32,36),(0x169e3471,32,45),(0x558395c,32,47),(0x113d0a5ef,34,35),(0x78e7e43,34,43),(0x2c4c7f6a,34,44),(0x7a2d8e06,34,50),(0x66c80637,34,54),(0xade23822,35,36),(0x66702127,35,45),(0x424ec02d,35,48),(0x10a5f8b3,35,49),(0x5899809a,35,52),(0x1b38d0d1d,35,53),(0x6d1de54,35,54),(0xcceb2b,36,43),(0xb5d544dd,36,48),(0x4194e49d,36,50),(0x105d0ee2b,36,52),(0x1a2061,38,47),(0x13c9b0,42,43),(0x51f944a,42,44),(0x1d68d30,43,48),(0x44af90a,43,49),(0x20b6e1f,43,53),(0x1e59eb6a,44,45),(0x46736b3f,44,47),(0x43a6e455,45,50),(0x7d5cbde,45,52),(0x1b7aa7a9,46,52),(0x1566bc40,47,50),(0x930209,47,54),(0xc6b4678,48,51),(0x9a92faa,48,53),(0x111b563b,49,49),(0x2859a7c6,49,50),(0x1603bf0d,49,52),(0x346e5ff8,51,51),(0x1479190b,51,54),(0x705ba715,52,53),(0x116c6fcf,52,54),(0x8b780e5a,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7d833,![1,20,-40,-7,39,-3,-35,11,-7,-15,25,10,12]),(0x1b0fb,![12,-20,2,0,6,-14,31,-9,-21,-17,13,19,40]),(0x7344c,![1,-35,40,8,-40,17,29,-36,17,16,28,-16,-33]),(0x25f5d5c,![0,0,0,1,0,-2,2,-4,-2,-2,1,3,3]),(0x4a88c,![17,15,-5,-14,-28,-5,32,40,-16,-20,25,15,-13]),(0x9e382,![40,-9,11,-4,1,5,-5,3,-3,0,-1,-16,19])]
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
theorem conclusion : AffineWireTree.Solves t1332 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1332

namespace W113Vega13.C04.N1333
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1333
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1333.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4a46a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020135020704]⟩,⟨2,0x1a6db,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020134020a020706]⟩,⟨2,30525,0x2111011000011,[.raw 2 0x3575ff5 8 0x135020704012c02]⟩,⟨2,0x1df79,0x100101210000,[.raw 2 0x37dddff 25 0x13602012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,13284,0x1110010201110,[.raw 2 0x15f7f57 10 0x1300223020c06013302]⟩,⟨2,0x207b6,0x1110210001110,[.raw 2 0x15f7f57 8 0x130020c04013302]⟩,⟨2,19406,0x110210001110,[.raw 2 0x35f7f57 23 0x130020f3514330a2c0a24021902180217020f020e1913]⟩,⟨2,80995,0x101001020011,[.raw 2 0x377dff5 10 0x13402012c020a020706]⟩,⟨2,0x1cf91,0x101001010021,[.raw 2 0x377ddfd 33 0x134025f31052e5a2c022b03902402201419281614152a141410160f5a0a02ac1b]⟩,⟨2,16128,0x1001001011021,[.raw 2 0x1f7dd7d 19 0x12e0219361930012b012a3222320a3207320f]⟩,⟨2,34818,0x1011010201110,[.raw 2 0x1d77f57 23 0x1931192c012b01263223141614140a0d64110136020004]⟩,⟨2,17897,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1333.length) := [(3186,0,0),(6987,0,1),(6484,0,2),(7238,0,3),(8070,0,4),(6859,0,5),(8006,0,6),(6559,0,7),(7491,0,8),(7321,0,9),(0x27e519,0,10),(7713,0,11),(6535,0,12),(0x19fd2a,0,44),(0xe8707,0,46),(0x2abf03,0,50),(0x8e325,0,53),(3854,1,1),(8303,1,2),(6585,1,3),(6039,1,4),(6786,1,5),(8225,1,6),(6344,1,7),(7786,1,8),(8160,1,9),(6956,1,10),(6988,1,11),(6332,1,12),(3093,2,2),(6208,2,3),(8020,2,4),(6737,2,5),(7748,2,6),(7635,2,7),(6607,2,8),(5439,2,9),(6599,2,10),(9411,2,11),(8067,2,12),(3981,3,3),(7928,3,4),(7311,3,5),(7056,3,6),(7675,3,7),(7433,3,8),(6929,3,9),(7451,3,10),(7657,3,11),(7749,3,12),(3105,4,4),(7776,4,5),(7383,4,6),(7102,4,7),(7840,4,8),(8476,4,9),(7873,4,10),(5948,4,11),(6888,4,12),(3712,5,5),(7486,5,6),(7128,5,7),(7268,5,8),(7051,5,9),(7094,5,10),(7517,5,11),(6994,5,12),(3038,6,6),(8600,6,7),(5728,6,8),(4987,6,9),(7427,6,10),(7875,6,11),(9114,6,12),(3069,7,7),(7971,7,8),(7826,7,9),(6748,7,10),(6929,7,11),(6006,7,12),(0x179049,7,22),(0x4f679,7,36),(0x18b78,7,46),(0x55e36,7,49),(0xd874e,7,53),(3449,8,8),(7130,8,9),(7670,8,10),(7082,8,11),(7882,8,12),(4287,9,9),(7798,9,10),(6673,9,11),(7305,9,12),(3502,10,10),(7188,10,11),(6442,10,12),(3266,11,11),(7179,11,12),(3067,12,12),(0x7379e,13,45),(0x61a81,13,49),(76481,14,46),(61159,14,49),(0xb742b,15,36),(0x48df6,15,49),(0x7d589,22,31),(31242,22,43),(0x3fdb0,22,44),(0x4fa87,22,48),(0x3cdad,22,50),(0xfd788,23,35),(4711,23,43),(0x2fd70,24,31),(0x7ddbe,24,35),(0x11d616,24,36),(16040,24,43),(0x127236,24,44),(0x31102,24,46),(0x36990,24,51),(0x30961,24,54),(0x3217c,31,31),(0xac06b,31,44),(0x65ebe,31,48),(0x745d3,31,53),(0x14ee4c,31,54),(0x2b8ae,32,34),(0x3212d,32,36),(43800,32,49),(0x4fe28,32,54),(0x4dc17c,34,35),(40979,34,43),(0x1347f5,34,44),(0x7ab5c,34,50),(0x19f647,35,36),(0x26c0a,35,49),(0x400439,35,53),(53104,36,43),(0x13b6d4,36,50),(0x227bd2,36,52),(386,42,43),(5812,42,44),(35258,43,48),(19882,43,49),(8728,43,51),(0x1aab8,43,53),(58242,43,54),(0x10d9cb,44,45),(0x21410c,44,53),(0xc334f,44,54),(0x4f24e,45,46),(0xb6427,45,50),(0x884c5,46,50),(50296,46,52),(0x58be8,47,50),(0x911db,48,51),(0x3ef63,48,54),(0x22339,49,49),(0x1ae3a,49,52),(0x10a993,50,54),(0x2ac94,51,52),(0xcf394,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(12150,![0,4,-4,-1,4,-1,-4,3,-3,-4,0,3,4]),(383,![1,37,-40,-15,37,-9,-40,33,-30,-38,0,33,40]),(647,![4,20,-13,3,4,-13,-35,0,10,40,10,-24,-7]),(15088,![0,1,3,1,-2,0,1,1,1,1,-4,-1,-4]),(1963,![1,-28,-18,3,1,22,-10,-1,18,40,19,-21,-20]),(783,![5,20,-8,-40,4,-3,-4,-2,-17,19,-7,-2,-9]),(277,![34,17,35,3,-29,11,-40,23,-13,2,24,-30,23])]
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
theorem conclusion : AffineWireTree.Solves t1333 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1333

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve1333 : AffineWireTree.Solves t1333 goal := N1333.conclusion
theorem solve1332 : AffineWireTree.Solves t1332 goal := N1332.conclusion
theorem solve1331 : AffineWireTree.Solves t1331 goal := AffineWireTree.combine t1331 l1331 goal solve1332 solve1333
theorem solve1330 : AffineWireTree.Solves t1330 goal := N1330.conclusion
theorem solve1329 : AffineWireTree.Solves t1329 goal := AffineWireTree.combine t1329 l1329 goal solve1330 solve1331
theorem solve1328 : AffineWireTree.Solves t1328 goal := N1328.conclusion
theorem solve1327 : AffineWireTree.Solves t1327 goal := N1327.conclusion
theorem solve1326 : AffineWireTree.Solves t1326 goal := N1326.conclusion
theorem solve1325 : AffineWireTree.Solves t1325 goal := AffineWireTree.combine t1325 l1325 goal solve1326 solve1327
theorem solve1324 : AffineWireTree.Solves t1324 goal := AffineWireTree.combine t1324 l1324 goal solve1325 solve1328
theorem solve1323 : AffineWireTree.Solves t1323 goal := N1323.conclusion
theorem solve1322 : AffineWireTree.Solves t1322 goal := N1322.conclusion
theorem solve1321 : AffineWireTree.Solves t1321 goal := AffineWireTree.combine t1321 l1321 goal solve1322 solve1323
theorem solve1320 : AffineWireTree.Solves t1320 goal := N1320.conclusion
theorem solve1319 : AffineWireTree.Solves t1319 goal := AffineWireTree.combine t1319 l1319 goal solve1320 solve1321
theorem solve1318 : AffineWireTree.Solves t1318 goal := AffineWireTree.combine t1318 l1318 goal solve1319 solve1324
theorem solve1317 : AffineWireTree.Solves t1317 goal := N1317.conclusion
theorem solve1316 : AffineWireTree.Solves t1316 goal := AffineWireTree.combine t1316 l1316 goal solve1317 solve1318
theorem solve1315 : AffineWireTree.Solves t1315 goal := N1315.conclusion
theorem solve1314 : AffineWireTree.Solves t1314 goal := AffineWireTree.combine t1314 l1314 goal solve1315 solve1316
theorem solve1313 : AffineWireTree.Solves t1313 goal := N1313.conclusion
theorem solve1312 : AffineWireTree.Solves t1312 goal := AffineWireTree.combine t1312 l1312 goal solve1313 solve1314
theorem solve1311 : AffineWireTree.Solves t1311 goal := AffineWireTree.combine t1311 l1311 goal solve1312 solve1329
theorem solve1310 : AffineWireTree.Solves t1310 goal := N1310.conclusion
theorem solve1309 : AffineWireTree.Solves t1309 goal := N1309.conclusion
theorem solve1308 : AffineWireTree.Solves t1308 goal := N1308.conclusion
theorem solve1307 : AffineWireTree.Solves t1307 goal := AffineWireTree.combine t1307 l1307 goal solve1308 solve1309
theorem solve1306 : AffineWireTree.Solves t1306 goal := AffineWireTree.combine t1306 l1306 goal solve1307 solve1310
theorem solve1305 : AffineWireTree.Solves t1305 goal := N1305.conclusion
theorem solve1304 : AffineWireTree.Solves t1304 goal := N1304.conclusion
theorem solve1303 : AffineWireTree.Solves t1303 goal := AffineWireTree.combine t1303 l1303 goal solve1304 solve1305
theorem solve1302 : AffineWireTree.Solves t1302 goal := AffineWireTree.combine t1302 l1302 goal solve1303 solve1306
theorem solve1301 : AffineWireTree.Solves t1301 goal := AffineWireTree.combine t1301 l1301 goal solve1302 solve1311
theorem solve1300 : AffineWireTree.Solves t1300 goal := N1300.conclusion
theorem solve1299 : AffineWireTree.Solves t1299 goal := N1299.conclusion
theorem solve1298 : AffineWireTree.Solves t1298 goal := N1298.conclusion
theorem solve1297 : AffineWireTree.Solves t1297 goal := N1297.conclusion
theorem solve1296 : AffineWireTree.Solves t1296 goal := N1296.conclusion
theorem solve1295 : AffineWireTree.Solves t1295 goal := AffineWireTree.combine t1295 l1295 goal solve1296 solve1297
theorem solve1294 : AffineWireTree.Solves t1294 goal := AffineWireTree.combine t1294 l1294 goal solve1295 solve1298
theorem solve1293 : AffineWireTree.Solves t1293 goal := AffineWireTree.combine t1293 l1293 goal solve1294 solve1299
theorem solve1292 : AffineWireTree.Solves t1292 goal := AffineWireTree.combine t1292 l1292 goal solve1293 solve1300
theorem solve1291 : AffineWireTree.Solves t1291 goal := N1291.conclusion
theorem solve1290 : AffineWireTree.Solves t1290 goal := N1290.conclusion
theorem solve1289 : AffineWireTree.Solves t1289 goal := AffineWireTree.combine t1289 l1289 goal solve1290 solve1291
theorem solve1288 : AffineWireTree.Solves t1288 goal := N1288.conclusion
theorem solve1287 : AffineWireTree.Solves t1287 goal := N1287.conclusion
theorem solve1286 : AffineWireTree.Solves t1286 goal := N1286.conclusion
theorem solve1285 : AffineWireTree.Solves t1285 goal := AffineWireTree.combine t1285 l1285 goal solve1286 solve1287
theorem solve1284 : AffineWireTree.Solves t1284 goal := AffineWireTree.combine t1284 l1284 goal solve1285 solve1288
theorem solve1283 : AffineWireTree.Solves t1283 goal := AffineWireTree.combine t1283 l1283 goal solve1284 solve1289
theorem solve1282 : AffineWireTree.Solves t1282 goal := AffineWireTree.combine t1282 l1282 goal solve1283 solve1292
theorem solve1281 : AffineWireTree.Solves t1281 goal := AffineWireTree.combine t1281 l1281 goal solve1282 solve1301
theorem solve1280 : AffineWireTree.Solves t1280 goal := N1280.conclusion
theorem solve1279 : AffineWireTree.Solves t1279 goal := N1279.conclusion
theorem solve1278 : AffineWireTree.Solves t1278 goal := N1278.conclusion
theorem solve1277 : AffineWireTree.Solves t1277 goal := AffineWireTree.combine t1277 l1277 goal solve1278 solve1279
theorem solve1276 : AffineWireTree.Solves t1276 goal := N1276.conclusion
theorem solve1275 : AffineWireTree.Solves t1275 goal := N1275.conclusion
theorem solve1274 : AffineWireTree.Solves t1274 goal := AffineWireTree.combine t1274 l1274 goal solve1275 solve1276
theorem solve1273 : AffineWireTree.Solves t1273 goal := AffineWireTree.combine t1273 l1273 goal solve1274 solve1277
theorem solve1272 : AffineWireTree.Solves t1272 goal := AffineWireTree.combine t1272 l1272 goal solve1273 solve1280
theorem solve1271 : AffineWireTree.Solves t1271 goal := N1271.conclusion
theorem solve1270 : AffineWireTree.Solves t1270 goal := N1270.conclusion
theorem solve1269 : AffineWireTree.Solves t1269 goal := AffineWireTree.combine t1269 l1269 goal solve1270 solve1271
theorem solve1268 : AffineWireTree.Solves t1268 goal := N1268.conclusion
theorem solve1267 : AffineWireTree.Solves t1267 goal := N1267.conclusion
theorem solve1266 : AffineWireTree.Solves t1266 goal := AffineWireTree.combine t1266 l1266 goal solve1267 solve1268
theorem solve1265 : AffineWireTree.Solves t1265 goal := AffineWireTree.combine t1265 l1265 goal solve1266 solve1269
theorem solve1264 : AffineWireTree.Solves t1264 goal := AffineWireTree.combine t1264 l1264 goal solve1265 solve1272
theorem solve1263 : AffineWireTree.Solves t1263 goal := N1263.conclusion
theorem solve1262 : AffineWireTree.Solves t1262 goal := N1262.conclusion
theorem solve1261 : AffineWireTree.Solves t1261 goal := N1261.conclusion
theorem solve1260 : AffineWireTree.Solves t1260 goal := AffineWireTree.combine t1260 l1260 goal solve1261 solve1262
theorem solve1259 : AffineWireTree.Solves t1259 goal := AffineWireTree.combine t1259 l1259 goal solve1260 solve1263
theorem solve1258 : AffineWireTree.Solves t1258 goal := AffineWireTree.combine t1258 l1258 goal solve1259 solve1264
theorem solve1257 : AffineWireTree.Solves t1257 goal := N1257.conclusion
theorem solve1256 : AffineWireTree.Solves t1256 goal := N1256.conclusion
theorem solve1255 : AffineWireTree.Solves t1255 goal := N1255.conclusion
theorem solve1254 : AffineWireTree.Solves t1254 goal := AffineWireTree.combine t1254 l1254 goal solve1255 solve1256
theorem solve1253 : AffineWireTree.Solves t1253 goal := N1253.conclusion
theorem solve1252 : AffineWireTree.Solves t1252 goal := AffineWireTree.combine t1252 l1252 goal solve1253 solve1254
theorem solve1251 : AffineWireTree.Solves t1251 goal := N1251.conclusion
theorem solve1250 : AffineWireTree.Solves t1250 goal := AffineWireTree.combine t1250 l1250 goal solve1251 solve1252
theorem solve1249 : AffineWireTree.Solves t1249 goal := N1249.conclusion
theorem solve1248 : AffineWireTree.Solves t1248 goal := AffineWireTree.combine t1248 l1248 goal solve1249 solve1250
theorem solve1247 : AffineWireTree.Solves t1247 goal := AffineWireTree.combine t1247 l1247 goal solve1248 solve1257
theorem solve1246 : AffineWireTree.Solves t1246 goal := N1246.conclusion
theorem solve1245 : AffineWireTree.Solves t1245 goal := N1245.conclusion
theorem solve1244 : AffineWireTree.Solves t1244 goal := N1244.conclusion
theorem solve1243 : AffineWireTree.Solves t1243 goal := AffineWireTree.combine t1243 l1243 goal solve1244 solve1245
theorem solve1242 : AffineWireTree.Solves t1242 goal := AffineWireTree.combine t1242 l1242 goal solve1243 solve1246
theorem solve1241 : AffineWireTree.Solves t1241 goal := N1241.conclusion
theorem solve1240 : AffineWireTree.Solves t1240 goal := N1240.conclusion
theorem solve1239 : AffineWireTree.Solves t1239 goal := AffineWireTree.combine t1239 l1239 goal solve1240 solve1241
theorem solve1238 : AffineWireTree.Solves t1238 goal := AffineWireTree.combine t1238 l1238 goal solve1239 solve1242
theorem solve1237 : AffineWireTree.Solves t1237 goal := N1237.conclusion
theorem solve1236 : AffineWireTree.Solves t1236 goal := AffineWireTree.combine t1236 l1236 goal solve1237 solve1238
theorem solve1235 : AffineWireTree.Solves t1235 goal := N1235.conclusion
theorem solve1234 : AffineWireTree.Solves t1234 goal := N1234.conclusion
theorem solve1233 : AffineWireTree.Solves t1233 goal := AffineWireTree.combine t1233 l1233 goal solve1234 solve1235
theorem solve1232 : AffineWireTree.Solves t1232 goal := N1232.conclusion
theorem solve1231 : AffineWireTree.Solves t1231 goal := N1231.conclusion
theorem solve1230 : AffineWireTree.Solves t1230 goal := AffineWireTree.combine t1230 l1230 goal solve1231 solve1232
theorem solve1229 : AffineWireTree.Solves t1229 goal := AffineWireTree.combine t1229 l1229 goal solve1230 solve1233
theorem solve1228 : AffineWireTree.Solves t1228 goal := N1228.conclusion
theorem solve1227 : AffineWireTree.Solves t1227 goal := AffineWireTree.combine t1227 l1227 goal solve1228 solve1229
theorem solve1226 : AffineWireTree.Solves t1226 goal := AffineWireTree.combine t1226 l1226 goal solve1227 solve1236
theorem solve1225 : AffineWireTree.Solves t1225 goal := N1225.conclusion
theorem solve1224 : AffineWireTree.Solves t1224 goal := N1224.conclusion
theorem solve1223 : AffineWireTree.Solves t1223 goal := N1223.conclusion
theorem solve1222 : AffineWireTree.Solves t1222 goal := N1222.conclusion
theorem solve1221 : AffineWireTree.Solves t1221 goal := AffineWireTree.combine t1221 l1221 goal solve1222 solve1223
theorem solve1220 : AffineWireTree.Solves t1220 goal := AffineWireTree.combine t1220 l1220 goal solve1221 solve1224
theorem solve1219 : AffineWireTree.Solves t1219 goal := AffineWireTree.combine t1219 l1219 goal solve1220 solve1225
theorem solve1218 : AffineWireTree.Solves t1218 goal := N1218.conclusion
theorem solve1217 : AffineWireTree.Solves t1217 goal := AffineWireTree.combine t1217 l1217 goal solve1218 solve1219
theorem solve1216 : AffineWireTree.Solves t1216 goal := AffineWireTree.combine t1216 l1216 goal solve1217 solve1226
theorem solve1215 : AffineWireTree.Solves t1215 goal := AffineWireTree.combine t1215 l1215 goal solve1216 solve1247
theorem solve1214 : AffineWireTree.Solves t1214 goal := AffineWireTree.combine t1214 l1214 goal solve1215 solve1258
theorem solve1213 : AffineWireTree.Solves t1213 goal := AffineWireTree.combine t1213 l1213 goal solve1214 solve1281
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 4412 (by decide)
    have e1 : evalLinear l1 x = signedMass w 4404 := eval_mask w 4404 l1 (by decide +kernel)
    have v1039 : Valid t1039 x := by
      refine push_valid 38 t1 ⟨negLinear l1, true⟩ x v1 ?_
      change 0 < evalLinear (negLinear l1) x
      rw [evalLinear_neg, e1]
      exact neg_pos.mpr (hneg 4404 (by decide))
    have e1039 : evalLinear l1039 x = signedMass w 4699 := eval_mask w 4699 l1039 (by decide +kernel)
    have v1040 : Valid t1040 x := by
      refine push_valid 38 t1039 ⟨l1039, false⟩ x v1039 ?_
      change 0 ≤ evalLinear l1039 x
      rw [e1039]
      exact hpos 4699 (by decide)
    have e1040 : evalLinear l1040 x = signedMass w 5767 := eval_mask w 5767 l1040 (by decide +kernel)
    have v1212 : Valid t1212 x := by
      refine push_valid 38 t1040 ⟨negLinear l1040, true⟩ x v1040 ?_
      change 0 < evalLinear (negLinear l1040) x
      rw [evalLinear_neg, e1040]
      exact neg_pos.mpr (hneg 5767 (by decide))
    have e1212 : evalLinear l1212 x = signedMass w 3470 := eval_mask w 3470 l1212 (by decide +kernel)
    have v1213 : Valid t1213 x := by
      refine push_valid 38 t1212 ⟨l1212, false⟩ x v1212 ?_
      change 0 ≤ evalLinear l1212 x
      rw [e1212]
      exact hpos 3470 (by decide)
    exact solve1213 x (fun j => hw.nonneg _) (weights_mass w hw) v1213
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
