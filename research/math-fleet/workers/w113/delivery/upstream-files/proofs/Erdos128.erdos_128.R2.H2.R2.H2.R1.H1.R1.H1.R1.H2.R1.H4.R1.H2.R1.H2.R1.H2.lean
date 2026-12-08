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
def t1334 := AffineClosure.negative t1212 l1212
def l1334 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t1335 := AffineClosure.positive t1334 l1334
def l1335 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1336 := AffineClosure.positive t1335 l1335
def l1336 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t1337 := AffineClosure.positive t1336 l1336
def l1337 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t1338 := AffineClosure.positive t1337 l1337
def l1338 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,-1,-1,-1,-1,1]
def t1339 := AffineClosure.positive t1338 l1338
def l1339 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1340 := AffineClosure.positive t1339 l1339
def l1340 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,-1,1,1,-1,1,1]
def t1341 := AffineClosure.positive t1340 l1340
def l1341 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1342 := AffineClosure.positive t1341 l1341
def t1343 := AffineClosure.negative t1341 l1341
def t1344 := AffineClosure.negative t1340 l1340
def l1344 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,-1,1,1]
def t1345 := AffineClosure.positive t1344 l1344
def t1346 := AffineClosure.negative t1344 l1344
def t1347 := AffineClosure.negative t1339 l1339
def l1347 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t1348 := AffineClosure.positive t1347 l1347
def t1349 := AffineClosure.negative t1347 l1347
def t1350 := AffineClosure.negative t1338 l1338
def l1350 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1351 := AffineClosure.positive t1350 l1350
def t1352 := AffineClosure.negative t1350 l1350
def t1353 := AffineClosure.negative t1337 l1337
def l1353 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1354 := AffineClosure.positive t1353 l1353
def t1355 := AffineClosure.negative t1353 l1353
def t1356 := AffineClosure.negative t1336 l1336
def l1356 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t1357 := AffineClosure.positive t1356 l1356
def l1357 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1358 := AffineClosure.positive t1357 l1357
def t1359 := AffineClosure.negative t1357 l1357
def t1360 := AffineClosure.negative t1356 l1356
def l1360 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,1,1]
def t1361 := AffineClosure.positive t1360 l1360
def l1361 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1362 := AffineClosure.positive t1361 l1361
def l1362 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1363 := AffineClosure.positive t1362 l1362
def t1364 := AffineClosure.negative t1362 l1362
def t1365 := AffineClosure.negative t1361 l1361
def t1366 := AffineClosure.negative t1360 l1360
def t1367 := AffineClosure.negative t1335 l1335
def l1367 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,1]
def t1368 := AffineClosure.positive t1367 l1367
def l1368 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t1369 := AffineClosure.positive t1368 l1368
def l1369 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1370 := AffineClosure.positive t1369 l1369
def l1370 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,-1,1]
def t1371 := AffineClosure.positive t1370 l1370
def l1371 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1372 := AffineClosure.positive t1371 l1371
def l1372 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t1373 := AffineClosure.positive t1372 l1372
def t1374 := AffineClosure.negative t1372 l1372
def l1374 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,-1,-1,1,1]
def t1375 := AffineClosure.positive t1374 l1374
def t1376 := AffineClosure.negative t1374 l1374
def t1377 := AffineClosure.negative t1371 l1371
def t1378 := AffineClosure.negative t1370 l1370
def t1379 := AffineClosure.negative t1369 l1369
def t1380 := AffineClosure.negative t1368 l1368
def l1380 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t1381 := AffineClosure.positive t1380 l1380
def t1382 := AffineClosure.negative t1380 l1380
def t1383 := AffineClosure.negative t1367 l1367
def l1383 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t1384 := AffineClosure.positive t1383 l1383
def l1384 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t1385 := AffineClosure.positive t1384 l1384
def t1386 := AffineClosure.negative t1384 l1384
def l1386 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t1387 := AffineClosure.positive t1386 l1386
def l1387 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t1388 := AffineClosure.positive t1387 l1387
def l1388 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t1389 := AffineClosure.positive t1388 l1388
def t1390 := AffineClosure.negative t1388 l1388
def t1391 := AffineClosure.negative t1387 l1387
def l1391 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t1392 := AffineClosure.positive t1391 l1391
def t1393 := AffineClosure.negative t1391 l1391
def t1394 := AffineClosure.negative t1386 l1386
def t1395 := AffineClosure.negative t1383 l1383
def l1395 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1396 := AffineClosure.positive t1395 l1395
def l1396 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t1397 := AffineClosure.positive t1396 l1396
def t1398 := AffineClosure.negative t1396 l1396
def l1398 : Linear 13 := ![-1,1,1,-1,-1,1,-1,-1,1,-1,-1,1,-1]
def t1399 := AffineClosure.positive t1398 l1398
def l1399 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t1400 := AffineClosure.positive t1399 l1399
def t1401 := AffineClosure.negative t1399 l1399
def t1402 := AffineClosure.negative t1398 l1398
def t1403 := AffineClosure.negative t1395 l1395
def l1403 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t1404 := AffineClosure.positive t1403 l1403
def t1405 := AffineClosure.negative t1403 l1403
def t1406 := AffineClosure.negative t1334 l1334
def l1406 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1407 := AffineClosure.positive t1406 l1406
def l1407 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1408 := AffineClosure.positive t1407 l1407
def l1408 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,1,-1,1]
def t1409 := AffineClosure.positive t1408 l1408
def t1410 := AffineClosure.negative t1408 l1408
def l1410 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t1411 := AffineClosure.positive t1410 l1410
def l1411 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t1412 := AffineClosure.positive t1411 l1411
def t1413 := AffineClosure.negative t1411 l1411
def l1413 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t1414 := AffineClosure.positive t1413 l1413
def t1415 := AffineClosure.negative t1413 l1413
def t1416 := AffineClosure.negative t1410 l1410
def l1416 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t1417 := AffineClosure.positive t1416 l1416
def t1418 := AffineClosure.negative t1416 l1416
def l1418 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1419 := AffineClosure.positive t1418 l1418
def t1420 := AffineClosure.negative t1418 l1418
def t1421 := AffineClosure.negative t1407 l1407
def l1421 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,1,-1,1]
def t1422 := AffineClosure.positive t1421 l1421
def t1423 := AffineClosure.negative t1421 l1421
def t1424 := AffineClosure.negative t1406 l1406
def l1424 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t1425 := AffineClosure.positive t1424 l1424
def l1425 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t1426 := AffineClosure.positive t1425 l1425
def t1427 := AffineClosure.negative t1425 l1425
def t1428 := AffineClosure.negative t1424 l1424
def l1428 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t1429 := AffineClosure.positive t1428 l1428
def l1429 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t1430 := AffineClosure.positive t1429 l1429
def l1430 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1431 := AffineClosure.positive t1430 l1430
def t1432 := AffineClosure.negative t1430 l1430
def t1433 := AffineClosure.negative t1429 l1429
def l1433 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1434 := AffineClosure.positive t1433 l1433
def t1435 := AffineClosure.negative t1433 l1433
def l1435 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t1436 := AffineClosure.positive t1435 l1435
def t1437 := AffineClosure.negative t1435 l1435
def t1438 := AffineClosure.negative t1428 l1428
def l1438 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t1439 := AffineClosure.positive t1438 l1438
def l1439 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1440 := AffineClosure.positive t1439 l1439
def t1441 := AffineClosure.negative t1439 l1439
def l1441 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1442 := AffineClosure.positive t1441 l1441
def t1443 := AffineClosure.negative t1441 l1441
def l1443 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t1444 := AffineClosure.positive t1443 l1443
def t1445 := AffineClosure.negative t1443 l1443
def t1446 := AffineClosure.negative t1438 l1438
def l1446 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1447 := AffineClosure.positive t1446 l1446
def t1448 := AffineClosure.negative t1446 l1446
def l1448 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,1,-1,1,-1]
def t1449 := AffineClosure.positive t1448 l1448
def t1450 := AffineClosure.negative t1448 l1448
def l1450 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t1451 := AffineClosure.positive t1450 l1450
def t1452 := AffineClosure.negative t1450 l1450
end W113Vega13.C04

namespace W113Vega13.C04.N1342
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1342
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1342.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x44e510867126ab0ed429414,0x1000200111100,[.raw 2 0x1fff55f 17 0x12c020f38052d0a23061d021b020d0a0d]⟩,⟨2,0x1723e5cb95513aff762a7550,0x1000210101100,[.raw 2 0x1ff775f 24 0x138020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x3d71357a769eb232cd97df8,0x2000110101100,[.raw 2 0x3fd775f 21 0x13802193632323230012b01270a20141d140d4b11]⟩,⟨2,0x5dfff96e9e377ae741d7df4,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13802482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x8244d04abd31d947e8a2fa,0x1010210101100,[.raw 2 0x1df775f 29 0x134021e380a370f350a300f2f142d012b101d041b0218060d0a071919]⟩,⟨2,0x311e6b18b2d78a7682649e8,0x1001010200111,[.raw 2 0x1f77fd5 33 0x32380a370a35053305312330192d022b3c22021d0c1b02190a0d321b012f020a04]⟩,⟨2,0x45ab98318e5d03f88c00a26,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013802]⟩,⟨2,0x3b9ae5b94cc04881d06731e,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013802]⟩,⟨2,0x28449ff423759e752e32128,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0x23f575d6bf0f1e85c0473ae,0x100101211000,[.raw 2 0x37ddd7f 11 0x12f021933012b012a1907]⟩,⟨2,0x4370c4c6f036fc5776a448a,0x100101112000,[.raw 2 0x37dd5ff 6 0x12f02013102]⟩,⟨2,0x474eda9c8b3c623bf5966,0x1001002110001,[.raw 2 0x1f7f5fd 30 0x13002643801963401962f7d2d0b2b01270526461f321d0a183c0d02ac17]⟩,⟨2,0x30b511858d9d3c5cae776d4,0x100201111000,[.raw 2 0x37fd57f 33 0x12f0202de38193519340196333231072b022a01961d0a1b0a18320e140d01e119]⟩,⟨2,0x4ac2a9b39673d47fd528098,0x1011210000111,[.raw 2 0x1d77fd5 33 0x2de38193519340196333231072b022a01961d0a1b0a18320e140d01e119012f02]⟩,⟨2,0x9e4362b5aacc7be82707402,0x1000000211101,[.raw 2 0x1fffd5d 19 0x135026438192d012b01266423281d0a0d190f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1342.length) := [(0xa5e8c5b4492a5d0a6c4950c,13,14),(0x12aa64cb579abc22c38990,13,18),(0xec18a2bd47ccc22548035f8,13,35),(0xc7eea5523cf9ca65fab2c4,13,38),(0x7a70c995d33ebd21d79230c,13,45),(0x10e2b48a51c292a8c8296c70,13,53),(0x10535a6603d46abaf9617e0,14,14),(0x17b521d4d2725867f7eb450,14,25),(0x2c4a964e80b50aa7d822fbc,14,53),(0x6df755f605fb02f3240542,15,39),(0x3e694b772dfd32b45be6f0,15,52),(0x240998c4bf99303b6abaa9a,15,56),(0x3c0d9687b2fa3bcd45c680,16,43),(0x101af9bed74412181a49715c,16,53),(0x46b91af5a0792af2e5a0e6,18,43),(0x4d6224b00e7c1a6e2d52660,18,46),(0xeefefba893b0da59626526c,18,53),(0x3310c7a712c3e88e1a8ec0,19,43),(0x14b6a5e2194f080c9d69d170,20,34),(0xeda7eac78c1f209467248a,21,53),(0x430db4599faf6defb937d4c,22,22),(0x88ee42678dd9001a34aa060,22,24),(0x1e186a0f6981bbbae598250,22,25),(0xc290a51ac1505c57258928,22,51),(0x69a4de0e9aef013ef1c4c0,23,28),(0x41bb033b4b2cfe68fb30b04,23,35),(0x553afba0670db45a9782ea,23,43),(0xa572f890ed03150a30d2672,23,55),(0xb4c1a62eadcccaaca64c70,24,24),(0x34eeb0df1b0dd130bb571a4,24,25),(0x4f1c1e4133add0b179bd5e,24,39),(0x4d691f8c5a920a147d4372,24,43),(0x94a89c6e33b49233880c7a,25,38),(0x15cb666c4bbde2b8f338788,26,26),(0xe1a3ea9cc1bdfd827376cc,26,45),(0xaedc2b380f68b4e988ca4c6,26,46),(0x7b30bdb57f5d2c749be6ffe,26,49),(0x48ff1a58e6dad92d63d28c0,26,50),(0x3c5aa257a86c36cfc841d9c,27,29),(0x14e61ab67d49745e72aa28,27,39),(0x1d7cbc8ca24c906dc0e2a96,27,45),(0x253a7d5eb059dd82b86e4b10,28,29),(0x10337704f75ec93e87fdb34,28,46),(0xa0bc951c538d88b0d341b20,29,29),(0x1471355e82e15f8aac4c57c,29,39),(0x35035b13357dd3b955a6752,29,43),(0xdc3de844a80f1524d6346f2,29,47),(0xe60b57caff234d90f75c,30,43),(0x70fc2fed21f7b7a75935d98,30,49),(0x8b907f7e2f5b8c95b0808,31,43),(0x2c039b0105bc7682f9517e0,32,33),(0x31329457510d43c9307dd8,32,39),(0xb5098af9596947be607355c,32,52),(0x33d53a3144dc7d81f224bd00,33,35),(0x2e61325c129cef7edc91164,33,53),(0x2169faf68aa2c9a956078c8,35,38),(0x8e081532b46b085e1543d0e,35,41),(0x33649178d51f7632010a6e,38,39),(0x1bb21f25c125fc17c6736d,38,45),(0x5e06f1f34afb4181adbd361,38,47),(0xbfd02a89f8e9ddc773122b,38,50),(0x5bba9e5eaa26590a904f7db,38,56),(0x4ca2c4003d85b30e4ebe0b,39,43),(0x4725a8bc4185ac1fee60ab0,39,45),(0x198cabb3f60042b1b914448,39,53),(0xb78653686091beb4d8446,41,43),(0x1e5ef6618587685e40b5827,41,45),(0x985ae27eb5da7eed8f7a9f,41,54),(0x3cdebdf5882f7ce895c667,41,55),(0x265d309163fb00f5ecc09e0,41,56),(0x27ffa3c90ccdd119828863,42,43),(0xd18704cb35903be544faab,42,46),(0xdd74a1c38bed971a6230c6,42,48),(0x2bf42ef1175f0303cdb90c0,42,52),(0x72a0b90343d3f08c7ec9f8,42,54),(0x1e031db52a2d5346a9ef35b,43,47),(0x19d9f6d6a5087b4997a0e01d,50,50)]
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
theorem conclusion : AffineWireTree.Solves t1342 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1342

namespace W113Vega13.C04.N1343
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1343.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x28c6bf778194f7b04ace70,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020704]⟩,⟨2,0x119fcf99a59affb6225568,0x1000110121100,[.raw 2 0x1fd775f 27 0x19351934192f012b3224021f02191618020f0a0d28075017013802]⟩,⟨2,0x250243ea00117cfddb5d4,0x1020110101100,[.raw 2 0x1fd775f 6 0x13402013802]⟩,⟨2,0x1780bf9289abfa9d00eaa8,0x121001010011,[.raw 2 0x377ddf5 6 0x13802013402]⟩,⟨2,0xc5f964c0e41a4dcfc51ec,0x1001002110001,[.raw 2 0x1f7f5fd 13 0x13002192d012b012632241909]⟩,⟨2,0x6b7e66e033cd27d5b4ff8,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102012f02]⟩,⟨2,0x5f00305d789616e31e078,0x100101112000,[.raw 2 0x37dd5ff 6 0x12f02013102]⟩,⟨2,0x19d1beabcd4a7edd54a46,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013002]⟩,⟨2,0x4591bd8cc399251944fe,0x110110201110,[.raw 2 0x35d7f57 33 0x2834282f372d032b018c22061f0c1e0e1d081b06180e100e0f2807018c1b013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1343.length) := [(0x1ced6516f8ca0527e5cc0,7,39),(0xe01b000cbd83e9bf4a04,7,41),(0x3c6c10fc87113930e6e3a0,13,45),(0xb604b50f51e9f4d23f4f8,13,47),(0x159dfc74eb2348a8267bc6,13,48),(0x22c504bf7392c57387077c,13,55),(0x9ec909a9086af62e9afd0,14,14),(0xb5b89ca707aaa0ee3b1c,14,38),(0x637a3f8ade9ef22779736,14,52),(0x7030b254efee843cd388c,14,53),(0x12aa5319bcd18abd71a3fe,15,53),(0x95d45a876f5da332b2e28,16,45),(0x333c2178e2f4d36df46c54,16,53),(0x1fd0ea5f6b337b29374ba,17,43),(0x2b04f59ab3536e8b3b2d18,17,53),(0xf2b652bc280dd06d7c4f8,18,53),(0x16fd7a8fff97124860d0,20,34),(0x23b70cd298eb7ecb9500,20,43),(0x8715a4a2b894fc831da40,20,45),(0xbf6ccd1ef42da838e18e6,22,53),(0x140513189d22ea93e79ac8,23,24),(0x3787ca0cc46e97935b5fd8,23,35),(0x2d7ab6ce1865f86f0c86,23,43),(0x1490fd4542468383d8e8da,23,53),(0x33760995b1ef17c605b0,24,24),(0x115131be441fa78615534,24,39),(0x3f314351bec5db37e348,24,42),(0xf35144171d567d88e802,24,43),(0x2d31342678dacf5bc071dc,24,45),(0x26406e1f6d561a5c736f8,25,25),(0x1da4905fedaf1b9dd531f0,25,55),(0x153d401706f1d48dffd22e,26,53),(0x630237beadf335abdd0d0,27,27),(0x30151920fdadd62fde2a80,27,31),(0x54d58525de4c39e21614c8,27,36),(0x20a4708aefad3af878c720,27,40),(0x7ada788ea56c895defc4,27,42),(0x785036922400553284e8,27,43),(0x9d09f316f975934f8ac3e,27,52),(0x8ddfb12de7e1de0ca4e664,27,54),(0x4f99b7cf270fb4a6235bd4,28,54),(0xca30f2f218bc41acfd360,29,29),(0x43109538436f28f055d8f8,29,34),(0x19b33c1b02d3663ec9920,29,43),(0x291236b97795a8afc7154c,29,45),(0x1bd31a9050afd3c44b5348,29,47),(0x4a6bb5151c5f3d4e32c968,29,48),(0x310ecb9c0d229d49b7c88,29,55),(0x30bdfd063e06670e08ad8,31,32),(0x5795f7da49b7482b8cc830,31,35),(0x1cdc58ab7b29f1186ff08,31,38),(0x1576a300a188b83a3e037c,31,47),(0x53aa0887711e1ac8ad06d8,32,36),(0x82ded5f4c266363972e74,32,55),(0x28a63ba224ed7d16683c40,33,45),(0x4451715e69be9b1cde554,34,41),(0x4517202402187f85a8894,35,39),(0xa8a1ada2dfc825b166228,35,42),(0x432b96f744fa73d2b54cd0,35,46),(0x9d6d9903cc36bd2e07b6f6,35,52),(0x53680873da7ccfac684678,35,54),(0xc9722c33bb4b10857bc4,36,38),(0x223f114e00a7223d7e72,38,43),(0x74f3f3219e62d1b8b1ed2,38,47),(0x679a1516598462de7dad6,38,48),(0x283da930edca677483639,38,52),(0x11d85215c62032d6a474a,38,54),(0x555604a143119ee7e3bda,38,55),(0x71f2982a7053302c05e,39,43),(0x47b493cd887d38667fcea,39,45),(0xa5f17504a30242dce5008,41,45),(0x377f792767b92d59454b2,41,48),(0x262b648dfd8e18df76008,41,55),(0x723a8092c12b4813f72d,42,43),(0x3dd10820edc25a653d7ff,42,52),(0x30a3b2b956f4d0479ca42,42,53),(0x25f373e23c5e60d17e3,43,43),(0xad9a0cf39afcc52a7db6b,43,54),(0x4ae897932903a510a1a26c,45,46),(0x2936258ea888f50394d17f,46,48),(0x39350cc1183dba79c7ff4a,46,53),(0x1559b61e4284280a9ef232,48,48)]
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
theorem conclusion : AffineWireTree.Solves t1343 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1343

namespace W113Vega13.C04.N1345
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1345
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1345.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x192132eda98bc3bf8102a,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012d02]⟩,⟨2,0x3ade2d0ad717d585d6f3e,0x2100100101100,[.raw 2 0x37df75f 36 0x1380203f43701c83604bf34193301fa30322e0b2b012601e61d78196e1803a40d08cc19]⟩,⟨2,0x2a65a190113ada18c961c,0x1100200101100,[.raw 2 0x17ff75f 17 0x1380205370534061d021902180a070a0d]⟩,⟨2,0x3ed166cd32b4222357b46,0x1001100112000,[.raw 2 0x1f5f5ff 8 0x136020137020b04]⟩,⟨2,0x1407ba1ef6ccb626c5564,0x1011012000111,[.raw 2 0x1d77fd5 27 0x3237143637341930052e012b161d0a190c1802152a0e6e17012f02]⟩,⟨2,0xb04b0f994c54ac3c64a4,0x1011010200111,[.raw 2 0x1d77fd5 11 0x1933012b012a1907012f02]⟩,⟨2,0x7f27aa9e3c5f9f782244,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102012f02]⟩,⟨2,0xdb1c504ef89e7517b51c,0x110011002111,[.raw 2 0x35f5fd5 8 0x137020b04013602]⟩,⟨2,0x1a3d073c77f8fa252744,0x101001210011,[.raw 2 0x377ddf5 31 0x5354630462f282d032b6e22081d0e1b041a021902180e0d280b5a1b013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1345.length) := [(0xfa2947c3a791b439c87c,7,22),(0x33d346d6c90b5efc2266a,7,24),(0x98a591370544401d46160,7,28),(0x893ce22f994198b9cfbac,7,31),(0x1702f936ef0e13202fb64,7,33),(0x4402285ef0ee2c6689f0,7,38),(0xf46ff195601f7a13edc1c,7,56),(0x1f457668aba4b601a0b68,13,14),(0x12a65dfd17885c15071294,13,35),(0x1d59e7487490084e8ff2,13,38),(0x3bc1f9918a385034907ca,13,45),(0x8547af88cdb16691b4b0,13,48),(0x4f7f8e320fe63684395ae,13,53),(0x349c8ac7f685b18e8638,14,43),(0xdecf6979f8300eb8e48,15,43),(0x2405eb17aeb659e0a7c6,21,43),(0x307ebf24928625b01a82,22,43),(0x6996f704eefd1f779852e,22,55),(0x49e15dae0ea910285eaac,23,55),(0x744ddae99f5fa0f9dc26,24,25),(0x5441b67fc00bc26883d16,24,34),(0x548d0cb304710276ef5f,24,41),(0x22c2f045d0c33c025638b,24,45),(0x177f01c1433ddbe81e5cf,24,47),(0x2f525e25f3fbe8f5c9e36,24,51),(0x227d21cc62b5a0681340d,24,52),(0x895169a9db147e6f0fcfa,24,54),(0x196110790ab22445fabc0,24,55),(0x2cfd10194879bb644501c,25,35),(0x3f53fa55f66d8add06d2,25,43),(0x11d0c36577d8c038a2d9c,25,51),(0x363419ee63f8a3079280,26,43),(0x3ea558828b2cd98fadcc,27,27),(0xfa1f673434b2861f00090,27,34),(0x745ac94c9f45649b00b8a,27,47),(0x3a8d789d744b47f6b7ba2,27,52),(0x2fb15f715a3be9a6ff2,28,43),(0x236d6348962ce68df7968,28,55),(0x117f63093b7e9d30a61ec,29,29),(0x1241426a3b1912e63d98c8,29,34),(0x939e55603d79293c35fa8,29,47),(0xd9699019a6b618cf71ca,29,48),(0x1e627f40b4824c153b99c,29,54),(0x1bd6c55f3bb2379cab4a,30,43),(0xf9a58d04dda9a9f48820,31,34),(0x2b8fe066ad05f599114e,31,43),(0x27e19aad81920f9c1e08a,31,47),(0xf1f7af0082248de266de,31,55),(0x453443639226bc887bf5c,32,34),(0x113e966648fcacda2d564,32,36),(0x20b663f7f0404168d1e8,32,43),(0x4c384dcc81aa9b840529a,32,47),(0x33283d3727847eae0b128,32,52),(0x88d11a5be87f4bfe81cf4,32,55),(0x1539ab282fc726ed12fc0,33,55),(0x139e80a5f1a25ddf789a98,34,36),(0x17587df4c00e518c70f524,34,40),(0x209f3c6e658236bcd35f0,34,41),(0x9170dbd5eb0b0f88c890,35,41),(0x1cf955b45ef5f2e77424e,35,44),(0xf7a35be143a64f0b9fed0,35,46),(0xd941d6f362b1f693d5172,35,48),(0x40e68e068948d8ac38bc5c,35,52),(0x3f4854e06741cc10739316,35,54),(0x8b4b1ca25fb9b0249e5,38,43),(0xd225f136b26d02212fe,38,48),(0x2c87507f23ecea9cbead,38,54),(0x30d435b87e6b1b2b03dd6,41,55),(0xff2c12ccbde0d700e63d,43,53),(0x304d6f563f63ea9625d7,43,55),(0x5259005b2b40e8ef8b5ce,45,46),(0xca556332ccf00b5c48a6e,45,53),(0xa6447ca655b6978196ca2,45,56),(0x57ed71c999664faca4273,47,47),(0x10c0e50e2431e09f21b9ad,47,53),(0x52003c727c3f01850bce1,47,56),(0x121ac01caacca108fe1328,48,48),(0x83641f66e69be3f5d96e2,48,54),(0x12d385bead7cdc59a4026f,50,53),(0xbeeb666673cb6b0cebd1,51,51),(0x1788b389efa6e24a0b886c,52,53),(0xd6e41bda975a09225f7d9,55,55),(0xe9599ad51851b7555936a,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1345 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1345

namespace W113Vega13.C04.N1346
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1346
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1346.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3c522a8743d43504e51c0e4,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020b04]⟩,⟨2,0x244d41690ba6b32d61725a,0x1100100121100,[.raw 2 0x17df75f 8 0x12c020b04013802]⟩,⟨2,0x23778f7e60cccd97046c374,0x1001100112000,[.raw 2 0x1f5f5ff 8 0x136020137020b04]⟩,⟨2,0xb913983bd1c4bb36d2eca8,0x111011020011,[.raw 2 0x3575ff5 8 0x138020b04012c02]⟩,⟨2,0xd16d51b9e864cc22f973de,0x1110010001121,[.raw 2 0x15f7f5d 15 0x1320219381936192f012b012a190b]⟩,⟨2,0x17c38cf990e21c202415f42,0x100102111000,[.raw 2 0x37df57f 29 0x12f02193819370f363c3419300a2e022b0e1d04180a1704152c0e7819]⟩,⟨2,0xdaf04e6f499e7b8006d75a,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102012f02]⟩,⟨2,0x6bc44f3c272e52d498fcfa,0x1011012000111,[.raw 2 0x1d77fd5 29 0x193819370f363c3419300a2e022b0e1d04180a1704152c0e7819012f02]⟩,⟨2,0x34acdf78b70f6cd6b8002c,0x1001002110001,[.raw 2 0x1f7f5fd 13 0x13002192d012b012632241909]⟩,⟨2,0x760e5947dd24839caf838a,0x1100100101120,[.raw 2 0x17df75f 15 0x19361932192f012b012a190b013802]⟩,⟨2,0x35392d809c5470200bef3a,0x1001000110120,[.raw 2 0x1f7f5df 36 0x5a336323504f130552b06291d2609e222141c141a14161411028e0d0af819012d022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1346.length) := [(0x12267934cdb428a30e268e4,7,16),(0xb083bd433213dc30ae4c35c,7,20),(0x28304d6bf58d132fabd5994,7,31),(0x26179259c3ac4d2eebe604,7,39),(0x861bbe314f037383ed300c,7,41),(0xc081efddc95d072b69de62,11,39),(0xb5c711031e8bd72e4317f0,13,13),(0x77449efefa4b1779e919e0,13,45),(0x105bceac5e81eb78bc70e12,13,46),(0x3a117083e47467736d97bc2,13,50),(0x3828182af5822e61f60f5e0,13,55),(0x127cbcad730ce20c462a8e8,14,14),(0x102a92a697900ec7eeca20,14,38),(0xa488cfe0cbff33ed9342,14,39),(0x5f482267433bc8ddf37158,14,43),(0x349afe3e58c20254edb2e7e,14,48),(0x29d0f136d574d3d1e701352,15,47),(0xfd2b84d4cb861af8ecac6a,15,53),(0x1676d73057116edad38be38,15,55),(0x23e8982c91cf91530ae443c,16,35),(0x313df64f623392155cd4e06,16,45),(0x27d2d522de9ab01612cd52,16,47),(0x9d806a4cbb2772d286125ec,16,53),(0x3d8ec2822dce8483a9459c,18,24),(0x5700840653552249c37d00,18,47),(0x27a5bcad04bf216c39eb250,20,34),(0x1f6af94178908b29c97c258,20,35),(0x19dbc325421dc05879d5dc,20,43),(0x5700840653552249c37d00,20,47),(0x2c2fa5245c6291baa4fd668,23,34),(0x1763dbbe293d67384d4692,23,43),(0x3dc393cb50cb3f76aa0187e,23,53),(0x8be57a9042f92738d4e50,24,42),(0xe10fe9fcb6ee595dcb4d8,24,43),(0x9a15cf8242861baaadf788,24,45),(0xb64e04b393d731a54cf050,24,54),(0x4c566b9b0974a2b474bc4f6,26,54),(0x5d246d1c198b971877358,27,27),(0x11a2e6f339a8d155053ca0a4,27,36),(0x3b98b8868ee6db4a3986f46,27,52),(0x630e6696e5a617fbf2db38e,27,54),(0xc13a716d5b55b9f38f0c5f8,29,34),(0x3974492a88578b36af426e,29,43),(0x30acd56b1f2d16812ee860e,29,45),(0x231457e1adb565e8c78b2ba,29,47),(0x88eecda174e65c15950627c,31,34),(0x4d1c1730523040f2102f5dc,31,55),(0x4938304e6e497af4159646,31,56),(0x56bfbc24d0f24641ea50140,32,36),(0x30607bcba41a9b409fb423c,32,52),(0xaf6a2fd6ef524f409e498,33,43),(0x5b9e358c4aef00229322f5a,33,47),(0xa85e5033f0444e3543748c,33,53),(0xe6640544c648c05b8117d4,34,41),(0x47dc148da5b7466923415a,34,42),(0x6e5d6d056fb1e886ab3d20,35,39),(0x20d0697e7834de4bf8708084,35,44),(0x1cf36320c8e0bfce9617c34,35,52),(0x5e420ef268cc54f1dcab636,35,54),(0x84a4490aaba47384e85b38,36,38),(0x10eb0bb68bc99f6c53aad,38,43),(0x16884d0e0efd9d7b6eb701,38,48),(0xa90850da34557ddd78386,38,52),(0x9127abe7204c66194a700d,38,54),(0x423cd50e56488a7b9e1cca,39,47),(0x5509d766b313570f38616a,41,45),(0x37c2723b71d48930144c89,41,47),(0xc6005a3ff1be9ec11e476,41,53),(0xe5ed1bdab97187f56892bf,41,56),(0x51e795b76332237f423ba,42,43),(0x1d9ec0a7dceecc68d67633,42,47),(0x2bf6920fa222237a3fc192,42,56),(0x19c9e250371d3a234dd7b,43,43),(0xc949287e49beb230523204,43,44),(0x65d3e0d6c588f2032456aa,43,52),(0x9eb01355d9513f17114552,46,53),(0x6bd06aaf12b8ed539186ba2,48,48),(0x89f443ca33f9c1ea8c3316,50,50),(0x50b068568d1be25db2f72a,50,55),(0x3aed6c23e772dbfc3588115,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1346 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1346

namespace W113Vega13.C04.N1348
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1348
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1348.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x30655,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,0x29de9,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013602]⟩,⟨2,0x19b85,0x111011020011,[.raw 2 0x3575ff5 25 0x19371436142d05250a230a22121d02190618040d2815012c02]⟩,⟨2,0x340c6,0x1010110201100,[.raw 2 0x1dd7f5f 31 0x1340205361930142f0f2d012b0a231e22081d021b021a04190218280b281b]⟩,⟨2,64415,0x111011000211,[.raw 2 0x3575ff5 8 0x136020904012c02]⟩,⟨2,0x19378,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102012f02]⟩,⟨2,41583,0x100101112000,[.raw 2 0x37dd5ff 6 0x12f02013102]⟩,⟨2,25772,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013002]⟩,⟨2,52063,0x110110201110,[.raw 2 0x35d7f57 33 0x2834282f372d032b018c22061f0c1e0e1d081b06180e100e0f2807018c1b013002]⟩,⟨2,24614,0x101001210011,[.raw 2 0x377ddf5 31 0x5361930142f0f2d012b0a231e22081d021b021a04190218280b281b013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1348.length) := [(4145,0,0),(8587,0,1),(8516,0,2),(7224,0,3),(7326,0,4),(8274,0,5),(8429,0,6),(7562,0,7),(8706,0,8),(8607,0,9),(8129,0,10),(7768,0,11),(7531,0,12),(3859,1,1),(7003,1,2),(7921,1,3),(9457,1,4),(8224,1,5),(8065,1,6),(8075,1,7),(7131,1,8),(8004,1,9),(7288,1,10),(8033,1,11),(8528,1,12),(3938,2,2),(9470,2,3),(9140,2,4),(7619,2,5),(7554,2,6),(7630,2,7),(8758,2,8),(7869,2,9),(8491,2,10),(7578,2,11),(7281,2,12),(5471,3,3),(8604,3,4),(6804,3,5),(6601,3,6),(8636,3,7),(8514,3,8),(7409,3,9),(9321,3,10),(7444,3,11),(7653,3,12),(4364,4,4),(7307,4,5),(7078,4,6),(8522,4,7),(6831,4,8),(7692,4,9),(7819,4,10),(7538,4,11),(8463,4,12),(4405,5,5),(8986,5,6),(8115,5,7),(8136,5,8),(8433,5,9),(7716,5,10),(8662,5,11),(8394,5,12),(4591,6,6),(7920,6,7),(8364,6,8),(8475,6,9),(7809,6,10),(8837,6,11),(8335,6,12),(4718,7,7),(7295,7,8),(7990,7,9),(7789,7,10),(8072,7,11),(8959,7,12),(0x50beb5,7,34),(5120,8,8),(7782,8,9),(9492,8,10),(8437,8,11),(6836,8,12),(82881,8,43),(3893,9,9),(8181,9,10),(8956,9,11),(8659,9,12),(4677,10,10),(7841,10,11),(7290,10,12),(0x1a2681,10,34),(7925,10,43),(0xdf53d,10,45),(4144,11,11),(8253,11,12),(0xa60e2,11,36),(0x19ed64,11,46),(0x11aa75,11,47),(0x205bd,11,52),(4638,12,12),(0x3dbf4,13,34),(0x370a0,13,45),(6146,14,43),(0x56679,14,45),(0x2b65b,15,34),(6866,15,43),(0x27749,15,47),(14762,16,43),(18850,16,45),(7699,18,43),(0x4cf5f,18,48),(0x5132d,23,34),(0x1b114,24,29),(0xc85a1,24,34),(84080,24,47),(0x74ee3,24,48),(0x55043,24,52),(0x781bf,27,46),(82558,27,47),(0x1a9a3f,29,36),(7928,29,40),(6378,29,43),(0x8f9c6,29,45),(0x64ff8,29,46),(0x2f1dc,29,47),(0x1172a3,29,52),(0xc3741,31,34),(7159,31,43),(0x61666,31,45),(0xf24e1,32,36),(49188,32,47),(70639,32,52),(0x136ff9,34,49),(0x15d873,34,51),(0x131641,34,54),(90038,34,55),(0x20c1ae,35,36),(17515,36,43),(0x31b9be,36,45),(0x361b9c,36,53),(0x1d741,36,54),(20409,37,43),(30315,38,47),(22637,38,52),(476,39,43),(24397,39,45),(52382,39,53),(39732,39,55),(2623,42,43),(90587,42,45),(8092,43,52),(0x5a85e,45,45),(0x17eebd,45,46),(0x193bf2,45,52),(0xe23f4,46,48),(0x66719,46,54),(0x3208ef,46,55),(0x43b1e,47,47),(0x9670c,47,52),(0x4d24f,48,50),(0x4f895,50,53),(0xddb81,50,55),(0x88c94,52,54),(0x11f266,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(854,![8,-3,1,13,11,-8,-8,7,26,10,9,-40,-34]),(0x6c058,![1,2,-2,0,3,0,0,-4,-1,3,-3,1,-1]),(6,![20,3,-2,-36,-36,27,29,6,-1,7,-40,12,13]),(389,![12,17,-21,-18,37,-7,-9,-11,-40,23,-13,-11,20]),(312,![3,-16,21,40,1,-18,-19,-13,25,-4,29,-8,-18]),(240,![24,-7,6,-36,-35,14,23,-40,32,-4,13,24,-19]),(2358,![15,7,-11,-40,-13,17,17,-4,-3,19,-16,-6,2]),(1410,![15,-7,9,-11,-17,5,5,-14,-6,-32,9,40,14])]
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
theorem conclusion : AffineWireTree.Solves t1348 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1348

namespace W113Vega13.C04.N1349
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1349
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1349.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3ceb1,0x111011000211,[.raw 2 0x3575ff5 8 0x136020904012c02]⟩,⟨2,0x63224,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,46680,0x110011000211,[.raw 2 0x35f5ff5 8 0x13602012c020904]⟩,⟨2,0x32766,0x1010110201100,[.raw 2 0x1dd7f5f 31 0x1340205361930142f0f2d012b0a231e22081d021b021a04190218280b281b]⟩,⟨2,21250,0x100101112000,[.raw 2 0x37dd5ff 6 0x12f02013102]⟩,⟨2,61688,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013002]⟩,⟨2,5456,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102012f02]⟩,⟨2,2659,0x101001210011,[.raw 2 0x377ddf5 31 0x5361930142f0f2d012b0a231e22081d021b021a04190218280b281b013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1349.length) := [(6384,0,0),(12638,0,1),(12843,0,2),(12765,0,3),(12703,0,4),(12873,0,5),(12766,0,6),(12989,0,7),(12912,0,8),(12578,0,9),(12704,0,10),(12375,0,11),(12485,0,12),(6411,1,1),(12609,1,2),(12507,1,3),(12929,1,4),(12936,1,5),(12881,1,6),(12641,1,7),(12336,1,8),(13172,1,9),(12454,1,10),(12689,1,11),(12923,1,12),(6566,2,2),(13156,2,3),(12426,2,4),(12372,2,5),(12431,2,6),(12942,2,7),(13337,2,8),(12343,2,9),(13315,2,10),(12708,2,11),(12562,2,12),(7259,3,3),(12914,3,4),(11607,3,5),(11626,3,6),(13424,3,7),(14411,3,8),(12057,3,9),(13623,3,10),(12116,3,11),(12244,3,12),(6626,4,4),(12697,4,5),(12656,4,6),(12778,4,7),(12589,4,8),(13125,4,9),(12325,4,10),(12382,4,11),(12738,4,12),(0x35bc1d,4,34),(6726,5,5),(13490,5,6),(12372,5,7),(11707,5,8),(13104,5,9),(12112,5,10),(13029,5,11),(12922,5,12),(6738,6,6),(12399,6,7),(11722,6,8),(13143,6,9),(12151,6,10),(13010,6,11),(12947,6,12),(6672,7,7),(13667,7,8),(12295,7,9),(13037,7,10),(11922,7,11),(12018,7,12),(0x2dfecd,7,34),(7423,8,8),(11786,8,9),(13842,8,10),(11861,8,11),(11787,8,12),(6729,9,9),(11934,9,10),(12855,9,11),(13025,9,12),(6812,10,10),(12781,10,11),(12501,10,12),(7062,11,11),(13738,11,12),(62086,11,43),(0x161d78,11,48),(0x20fcfc,11,55),(6783,12,12),(0xdb61b,13,53),(0x1b43f,14,45),(1419,15,34),(4149,15,43),(0x3de29,15,47),(4875,16,43),(52139,16,53),(8914,17,43),(38575,17,45),(0x374e7,17,47),(14138,18,43),(0xa2b2c,18,45),(72335,18,47),(0x22145,19,45),(0x93fd5,21,45),(19683,22,43),(42565,23,34),(41625,23,45),(0xf152a,24,34),(0x4bdb4,24,36),(20932,24,43),(65582,24,45),(0x4612d,24,46),(0x2b982,24,47),(0xc8d5f,24,48),(0x2e88c,24,52),(0x882d2,24,55),(36021,25,45),(0x24e44,25,53),(0x45e57,26,34),(13899,27,43),(0xbf34a,27,45),(52571,28,47),(0x21e92a,29,36),(12146,29,39),(0x961f5,29,46),(0x614f7,29,47),(0x21766,29,48),(0x59da5,29,52),(0x47524,29,55),(0x2f7fc,30,34),(0x79d87,31,34),(20425,31,43),(0x4a844,32,34),(0x42894,32,36),(0x33d97,33,47),(0xfe25a,34,44),(0xc61c0,34,51),(0xa0f3a8,35,36),(0x2111b5,35,46),(0x180cfd,35,55),(40747,36,38),(31122,37,43),(0x166817,37,45),(73409,38,52),(13879,38,55),(58152,39,53),(94378,40,45),(826,42,43),(22224,43,52),(0x10c0d8,44,47),(0xbff1b,45,45),(0x13b1d5,46,54),(0x6e962,47,49),(0x757a9,47,50),(0xcf4ff,47,53),(0x56bd0,48,48),(0x5c8d3,48,55),(0x1a8df5,50,53),(0x10e1b3,51,52),(0x20f596,52,54),(0x3eb02,53,55),(0x190f7f,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(171,![17,-4,0,-6,-2,10,10,25,18,-8,-4,-40,-36]),(2465,![1,-3,-2,-40,-20,23,23,-18,-26,1,-3,29,13]),(744,![0,19,-23,-13,24,2,2,-10,-7,40,-30,-18,-6]),(0x4065f,![4,-1,0,-3,-2,1,1,-2,2,1,0,0,-3]),(2093,![1,-10,16,28,-12,-20,-20,11,40,-22,28,-3,-11])]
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
theorem conclusion : AffineWireTree.Solves t1349 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1349

namespace W113Vega13.C04.N1351
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1351
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1351.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x9e5c1,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201350132013006]⟩,⟨2,6553,0x2111011000011,[.raw 2 0x3575ff5 10 0x1350132013006012c02]⟩,⟨2,0x3ced3,0x2110010001111,[.raw 2 0x35f7f55 10 0x1320201350130012c06]⟩,⟨2,22881,0x1110010001121,[.raw 2 0x15f7f5d 33 0x132022d36018735553423335a30782f0a2b3228322206202c1d26190c1801d21b]⟩,⟨2,26011,0x100101211000,[.raw 2 0x37ddd7f 11 0x12f021933012b012a1907]⟩,⟨2,46359,0x100101112000,[.raw 2 0x37dd5ff 6 0x12f02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1351.length) := [(28299,0,0),(56598,0,1),(56389,0,2),(56711,0,3),(57026,0,4),(55926,0,5),(56146,0,6),(55677,0,7),(56911,0,8),(56113,0,9),(56199,0,10),(56526,0,11),(56514,0,12),(0x5c94c9,0,34),(0x30e38e,0,52),(0x3d8e38,0,53),(0x1fbd72,0,54),(28115,1,1),(57185,1,2),(56279,1,3),(55658,1,4),(56593,1,5),(56571,1,6),(56243,1,7),(56563,1,8),(56785,1,9),(56171,1,10),(56742,1,11),(56550,1,12),(28039,2,2),(55970,2,3),(56870,2,4),(56278,2,5),(56151,2,6),(56762,2,7),(56192,2,8),(56145,2,9),(56696,2,10),(56037,2,11),(56444,2,12),(28284,3,3),(56786,3,4),(56242,3,5),(56351,3,6),(56246,3,7),(56710,3,8),(56445,3,9),(56416,3,10),(56503,3,11),(56636,3,12),(27952,4,4),(56291,4,5),(56558,4,6),(55622,4,7),(57157,4,8),(56887,4,9),(55937,4,10),(57070,4,11),(56821,4,12),(28471,5,5),(56654,5,6),(57393,5,7),(55717,5,8),(56429,5,9),(56845,5,10),(56058,5,11),(56097,5,12),(28274,6,6),(56974,6,7),(56062,6,8),(56339,6,9),(56747,6,10),(56206,6,11),(56219,6,12),(28875,7,7),(55406,7,8),(56753,7,9),(56842,7,10),(56189,7,11),(55940,7,12),(0x8f32e,7,29),(0x156be0,7,35),(0x9a950b,7,36),(0x2c51a5,7,45),(0x54d239,7,48),(0xab77e,7,51),(0x72242,7,53),(0x4a9fba,7,54),(28599,8,8),(56119,8,9),(56155,8,10),(56610,8,11),(56696,8,12),(28072,9,9),(56655,9,10),(56106,9,11),(56229,9,12),(28281,10,10),(56517,10,11),(56283,10,12),(0x4912f,10,50),(28164,11,11),(56472,11,12),(0x1e6829,11,45),(0xf342e,11,52),(28245,12,12),(0x7d8af,13,45),(0xc1e8e,14,35),(71665,15,45),(3311,15,52),(10099,15,54),(21568,23,43),(0x5350e,24,34),(0xabd85,24,36),(29832,24,43),(0xc70d5,24,45),(0x3d3ff,24,47),(84892,24,48),(0x12419e,24,52),(0x5a4c5,24,53),(0xb0e6d,24,54),(11217,25,43),(0x5fa25,27,47),(0x659a4,27,52),(89109,29,31),(0x15a5d0,29,34),(4027,29,43),(38246,29,45),(0x77cf3,29,47),(87458,29,50),(0x7bcad,32,34),(0x1612f3,32,36),(12416,32,42),(24631,32,43),(0x156be5,32,45),(0x7a54b,32,52),(0xb600d,32,54),(0x537d7,34,34),(0x2bda3,34,40),(0x1a7a2,34,43),(0x1305b1,34,44),(0x2a8390,34,47),(0x1a632,34,48),(0x2adb05,34,51),(0x4cf3ba,35,50),(0x1f440b,36,36),(0x22d61,36,43),(0x84157,36,44),(0x43845b,36,47),(0x1d6cf3,36,48),(0x36e599,36,51),(27227,37,43),(80687,38,47),(0xca830,40,48),(5155,42,43),(48822,43,47),(58435,43,48),(0x1f649,43,53),(85159,43,54),(71887,45,51),(0x2d8d3,47,47),(0x25a09b,47,48),(0xd7f9a,47,53),(0x10cba6,47,54),(0x19441b,48,48),(0x294f5a,48,51),(94495,48,52),(0x10c1fc,48,53),(0x114b60,48,54),(0x2e87e,50,50),(0x10a611,50,51),(0x2eb832,51,53),(0xaf66b,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1093,![7,-27,34,5,-40,11,13,-12,9,21,-14,20,4]),(95882,![2,0,0,-2,0,1,0,2,4,0,-2,-3,-2]),(2062,![19,1,-1,9,18,-25,-13,-40,29,-7,-14,10,12])]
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
theorem conclusion : AffineWireTree.Solves t1351 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1351

namespace W113Vega13.C04.N1352
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1352.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x494ad,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201350132013006]⟩,⟨2,0x1fce4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,67865,0x1001102111000,[.raw 2 0x1f5f57f 19 0x13501340130012f012e012c0209020f013602]⟩,⟨2,0x41faa,0x2110010001111,[.raw 2 0x35f7f55 10 0x1320201350130012c06]⟩,⟨2,36926,0x110012000111,[.raw 2 0x35f7fd5 19 0x13602013501340130012f012e012c0209020f]⟩,⟨2,30664,0x1011010200111,[.raw 2 0x1d77fd5 11 0x1933012b012a1907012f02]⟩,⟨2,19775,0x1011012000111,[.raw 2 0x1d77fd5 35 0x1c836643501fa347d3101fa307d2e062b01261e1d1e1b1e181e0e140d02f71b012f02]⟩,⟨2,44625,0x1010110201100,[.raw 2 0x1dd7f5f 31 0x1340205361930142f0f2d012b0a231e22081d021b021a04190218280b281b]⟩,⟨2,99415,0x101001210011,[.raw 2 0x377ddf5 31 0x5361930142f0f2d012b0a231e22081d021b021a04190218280b281b013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1352.length) := [(18724,0,0),(37852,0,1),(37771,0,2),(37256,0,3),(37188,0,4),(37155,0,5),(37140,0,6),(37578,0,7),(37413,0,8),(37056,0,9),(36781,0,10),(36637,0,11),(36718,0,12),(0x3b971,0,29),(0x2bd42e,0,34),(0x2c52f3,0,48),(0xdc5e8,0,53),(18859,1,1),(37277,1,2),(36356,1,3),(37182,1,4),(37351,1,5),(37428,1,6),(37522,1,7),(37393,1,8),(37214,1,9),(37471,1,10),(37125,1,11),(37176,1,12),(18726,2,2),(36512,2,3),(36707,2,4),(37373,2,5),(37462,2,6),(37120,2,7),(37519,2,8),(37740,2,9),(37198,2,10),(37858,2,11),(37552,2,12),(18895,3,3),(37540,3,4),(37471,3,5),(37507,3,6),(37378,3,7),(37440,3,8),(37543,3,9),(37531,3,10),(37679,3,11),(37580,3,12),(18975,4,4),(37345,4,5),(37320,4,6),(37662,4,7),(37207,4,8),(36882,4,9),(37725,4,10),(36785,4,11),(37136,4,12),(18618,5,5),(37239,5,6),(37322,5,7),(37277,5,8),(37195,5,9),(37205,5,10),(37161,5,11),(37172,5,12),(18608,6,6),(37292,6,7),(37243,6,8),(37189,6,9),(37146,6,10),(37130,6,11),(37166,6,12),(18965,7,7),(37566,7,8),(36797,7,9),(37059,7,10),(36341,7,11),(36554,7,12),(65908,7,29),(0xbbf5e,7,36),(0x64afd,7,53),(18789,8,8),(37227,8,9),(36786,8,10),(36830,8,11),(36876,8,12),(18826,9,9),(36975,9,10),(37777,9,11),(37525,9,12),(56349,9,43),(18909,10,10),(37320,10,11),(37457,10,12),(19206,11,11),(38037,11,12),(0x2288c9,11,45),(0xcde97,11,48),(18895,12,12),(0x2b0d9,13,46),(58471,15,45),(0x55eb0,17,47),(3483,18,43),(20355,19,43),(19908,19,47),(3051,20,43),(0x39e59,20,47),(24539,23,29),(9079,23,43),(0x62c01,23,47),(49749,24,29),(0x1724c1,24,34),(0x551dc,24,36),(8060,24,43),(0xc7997,24,46),(0x87514,24,48),(0x1565e4,24,52),(0x7a6ac,24,53),(0x1b7c3,25,47),(0xa1d50,25,48),(0xd10a6,29,34),(0x133967,29,36),(6372,29,43),(0x7a894,29,45),(0x927e9,29,47),(0xaa28a,29,50),(0x27289,29,51),(7194,29,52),(0x9f571,32,34),(0x65d15,34,34),(19100,34,36),(0x126c7a,34,40),(0x187d3,34,41),(0x16dddd,34,48),(0x5e14f,34,51),(0x13f0fa,34,54),(0x5f4abc,35,50),(90211,36,40),(0x67998,36,51),(0x66965,36,54),(7044,37,43),(0xd737b,37,45),(32284,38,45),(1761,39,43),(13623,39,47),(9029,40,47),(0x125310,40,53),(8174,41,47),(1896,42,43),(24922,43,48),(0x1ceae,43,53),(0x2bc10,44,45),(0x12d010,44,47),(0xc58ed,45,48),(0x4eef0,45,53),(0xc4bd5,46,48),(0xcf5b4,46,51),(0xc274c,46,54),(27639,47,47),(0x521ed,47,48),(0xdca0e,48,48),(0x1a99fd,48,53),(0xdabeb,50,50),(0x24c62,50,51),(0xf8b45,51,52),(0x1c7dc1,51,53),(0x10fe4b,52,54),(0x1b4526,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(919,![17,9,-13,-5,17,3,3,31,13,-20,-4,-40,-28]),(25,![23,-12,15,0,-30,3,3,8,27,22,-40,3,-9]),(40102,![1,3,-3,-1,4,-3,-3,1,0,1,-4,3,2])]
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
theorem conclusion : AffineWireTree.Solves t1352 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1352

namespace W113Vega13.C04.N1354
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1354
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1354.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x582d4e41db35241b66c,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020134020a020706]⟩,⟨2,0x1bfa741b8d08f83a438,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13502012f020904]⟩,⟨2,0x4ec2bb4f6f1568ea1e2,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13502012802]⟩,⟨2,0x33f5e478ac27dc07b2,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012d02]⟩,⟨2,0x39db9effb5d1227f7e4,0x111001020011,[.raw 2 0x357dff5 10 0x134020a04012c020704]⟩,⟨2,0xc346b56fb1dea42abc,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040134020a04]⟩,⟨2,0x2dfff47011c41f58ae8,0x100101112000,[.raw 2 0x37dd5ff 6 0x12f02013102]⟩,⟨2,0x1e07e605b13599f8160,0x1001001210001,[.raw 2 0x1f7ddfd 15 0x13002192d012b012632243222190b]⟩,⟨2,0x34238f168d4ddb8bc0,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102012f02]⟩,⟨2,0x9026cbf2710f78759e,0x1011010200111,[.raw 2 0x1d77fd5 11 0x1933012b012a1907012f02]⟩,⟨2,0x22e8d87f794d59554e6,0x101001010021,[.raw 2 0x377ddfd 13 0x134021933012b012732241909]⟩,⟨2,0x1517dc6c05029381820,0x101001020011,[.raw 2 0x377dff5 13 0x134021933012b012632241909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1354.length) := [(0x7610668e6b90e4f4414,7,23),(0x2e6f53747dc843acbf4,7,25),(0x75f7ba1f424f077da2,9,43),(0x29fa9e29e194e8e33c8,10,28),(0xd37484c7e6dbf09f68,13,31),(0x17cfc4d3bde48851a2c,13,45),(0x6c8ecd5daaadeba18dc,13,48),(0x53f405f385651e7cfc,18,43),(0x2d0c1fbbc354d5a4c16,18,47),(0x1554aeaf693aa72ad9c,18,48),(0x5be34a478e3bb409930,20,34),(0xa7b4c5a86036ee57aee,20,40),(0x61188568089f60936e2,20,45),(0xcd1d7209127acfa8698,22,34),(0x2b5e365b87970e1d8c4,22,53),(0xb41c61c6a2732ac178,23,24),(0x346a10f2cc570e233a6,23,48),(0x72ed702cdac11d53654,23,53),(0x184def79d5303243e98,24,24),(0x2f0e0adbf6d3da0b18,24,39),(0xbaba126cb902dcf0906,24,44),(0x4c4402f7580c4f475f2,24,46),(0x514edfb0f57118ff51e,24,48),(0x3a27d7225a0d4779c02,24,49),(0xa4f39a4ed2f2419f0,24,50),(0x36957dc4242cc958020,25,48),(0x87e37eefc971112316,26,53),(0x21f6d8058ff0d9746198,27,36),(0x1e3b326715bf4c41dc,28,32),(0xffbac2fe550c895318,28,36),(0x7e17202d89831249c58,28,47),(0x3d09930900cf124b504,29,29),(0x9db4416bb7eed66e27c,29,34),(0x145232789343a24bc320,29,35),(0x27926500305bcc02004,29,40),(0x87e03a8195ba53ac54,29,43),(0xa4f66a0c5227f446fd4,29,45),(0x3bb06c7523c5aed3774,29,51),(0x35ff376d298be237840,31,37),(0x25e631eb1f0e293cf8,31,38),(0x66d05f140971dc8ee2,31,39),(0x8b79d3abc285931fce2,31,44),(0x959c67bc57c95c47e4a,31,46),(0x2a61f463a234c9afd46,31,51),(0x576dab87c5aa040c0,32,32),(0x5fca7696cd2d2d153f6,32,47),(0x679fcae5e9eabb44104,32,53),(0x1d0171dade8d642075d4,34,36),(0x1122ecf8a485589d33c,34,43),(0x149c26f73bc4df2b41e4,34,46),(0x699d88366166176b414,34,51),(0x3142b1ad174700c47da,35,44),(0x19c7d73ea2cc75c258e,35,53),(0x81ccf1acd12f20752ca,36,40),(0xfa822ca2a8f020d077c,36,51),(0x49164fa3d5df26e3804a,36,52),(0x943b51648ec2272ae,38,43),(0x22957d6af4037cd10c,39,43),(0x1082190599f586c61a8,39,48),(0x590801a79c55a8a4b88,40,46),(0xe400cfc0de0c059c49,41,45),(0x1316463e3ce4e3d685,41,48),(0x252527dddaa6abb947,41,51),(0x858b110277d8cc00f,42,48),(0xb60ec6c1c6ba0a60d0,42,51),(0x56aa24d66810111bd2,43,44),(0x67a1777d90c5d04572,43,49),(0x4487a88f26ac4d65f8,43,52),(0x254bde6767e63fecc8b,43,53),(0xebaac4cbb62307ddd12,44,47),(0x1dbd1a6917e31dfc7b3e,44,48),(0x1c7379d8e5a16e70478e,44,53),(0x95bb8e5bf32ca81f177,45,46),(0x11d37a3bb21e9c556b8c,45,51),(0x1574dc7982fad7cef821,46,48),(0x1c4104ac863aeb90421d,46,52),(0x2b9bd945e8b552dd82a,47,50),(0xdeccc16aafad5cf00c3,48,53),(0x128589ff8aab71e7e6e0,50,50),(0x3634feda07d14570ebf,50,53)]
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
theorem conclusion : AffineWireTree.Solves t1354 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1354

namespace W113Vega13.C04.N1355
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1355
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1355.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x40518,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020134020a020706]⟩,⟨2,13491,0x111011020011,[.raw 2 0x3575ff5 10 0x134020a020706012c02]⟩,⟨2,62156,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040134020a04]⟩,⟨2,0x388a4,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13202013502]⟩,⟨2,96800,0x111001020011,[.raw 2 0x357dff5 10 0x134020a04012c020704]⟩,⟨2,81129,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13502013202]⟩,⟨2,28964,0x1011010200111,[.raw 2 0x1d77fd5 11 0x1933012b012a1907012f02]⟩,⟨2,0x28c22,0x101001010021,[.raw 2 0x377ddfd 13 0x134021933012b012732241909]⟩,⟨2,55478,0x100101211000,[.raw 2 0x37ddd7f 11 0x12f021933012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1355.length) := [(1723,0,0),(3951,0,1),(2496,0,2),(1748,0,3),(2679,0,4),(3618,0,5),(3162,0,6),(3232,0,7),(3765,0,8),(3243,0,9),(4223,0,10),(3114,0,11),(2229,0,12),(0x125069,0,16),(15933,0,39),(1310,1,1),(1551,1,2),(2335,1,3),(4277,1,4),(3631,1,5),(3350,1,6),(2921,1,7),(3608,1,8),(3107,1,9),(3228,1,10),(3425,1,11),(2518,1,12),(1351,2,2),(4324,2,3),(4679,2,4),(2603,2,5),(4451,2,6),(2412,2,7),(3490,2,8),(3520,2,9),(2207,2,10),(3660,2,11),(2558,2,12),(2323,3,3),(3277,3,4),(2729,3,5),(3985,3,6),(2380,3,7),(3131,3,8),(3665,3,9),(2509,3,10),(3212,3,11),(3188,3,12),(1061,4,4),(2909,4,5),(2725,4,6),(2897,4,7),(3027,4,8),(3200,4,9),(3763,4,10),(2818,4,11),(2853,4,12),(1520,5,5),(3267,5,6),(3519,5,7),(3152,5,8),(3184,5,9),(3819,5,10),(3420,5,11),(3107,5,12),(1088,6,6),(3747,6,7),(2675,6,8),(2832,6,9),(2588,6,10),(2733,6,11),(4388,6,12),(2579,7,7),(3033,7,8),(3591,7,9),(2139,7,10),(2546,7,11),(4226,7,12),(0x2349e2,7,49),(1332,8,8),(2903,8,9),(3313,8,10),(3180,8,11),(3776,8,12),(1350,9,9),(2664,9,10),(3301,9,11),(4062,9,12),(17880,9,43),(1987,10,10),(3753,10,11),(3094,10,12),(0x17b61a,10,34),(0x147b61,10,52),(1559,11,11),(3051,11,12),(0x8a626,11,36),(8851,11,43),(1445,12,12),(0xa2b47,12,31),(0x19fdfb,12,35),(0x98110,12,48),(0x50c33,13,45),(0x6269a,13,48),(86418,14,34),(0x677f0,14,36),(13290,14,43),(18440,14,45),(0x284f8,14,49),(0x4ffd2,14,53),(94107,15,45),(2259,16,48),(0xa1eec,18,35),(5834,24,24),(0x44fae,24,44),(4955,24,47),(0x73b55,24,48),(53215,24,51),(0x3044f,24,53),(0x1828b3,27,36),(0x2dc17,27,46),(0x2089e,27,47),(0x381ff,27,53),(29495,29,31),(0x64536,29,35),(0x47ef5,29,45),(0x283a8,29,48),(0x4cdbf,29,52),(0xb5494,31,34),(0x327db,31,37),(2711,31,39),(0x4362a,31,44),(35648,32,34),(0x533a9,32,36),(55526,32,47),(17816,34,38),(0x18f83,34,43),(0x45b3d,34,49),(0x76f6c,34,50),(0x5d76f,34,52),(0x130d71,35,36),(0x8c4f0,35,37),(32024,35,39),(0x19529,35,49),(0xbb2d5,36,48),(0x38abc1,36,50),(0x2e3979,36,52),(68324,37,43),(42959,37,48),(55178,38,47),(733,39,43),(35759,42,51),(94172,43,50),(24831,43,52),(0xed498,45,50),(0x79dd7,45,51),(0x3a4df,46,52),(17393,47,47),(0x5e5d6,48,49),(0xd1d2e,48,50),(0x34abf,49,50),(69042,49,52),(56658,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(543,![1,9,-12,-11,-4,2,5,40,-6,-5,-26,-6,13]),(725,![31,17,-35,-40,-2,16,-14,1,9,-6,33,4,-13]),(653,![20,-5,-28,23,37,-21,6,-4,-2,-38,-13,40,0]),(635,![9,32,14,-22,8,-3,-10,-30,-40,3,-24,3,5]),(240,![14,9,-16,12,0,-33,20,11,-20,40,14,-3,-11]),(1211,![2,-4,-7,-18,-13,5,7,40,-2,16,-11,-21,18]),(0x3a678,![4,1,-4,-1,1,0,-1,1,-2,0,2,2,0]),(2111,![7,-20,-15,-4,32,17,4,-19,-12,-2,-40,2,21]),(1232,![19,24,40,12,-10,-3,-40,1,-29,-21,-10,-9,35]),(739,![3,23,9,-26,-8,-30,40,-20,-33,9,-6,4,1])]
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
theorem conclusion : AffineWireTree.Solves t1355 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1355

namespace W113Vega13.C04.N1358
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1358
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1358.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x25f8a,0x111001020011,[.raw 2 0x357dff5 10 0x134020a04012c020704]⟩,⟨2,46525,0x111011000211,[.raw 2 0x3575ff5 8 0x135020904012c02]⟩,⟨2,0x2d4ba,0x101001020011,[.raw 2 0x377dff5 10 0x13402012c020a020706]⟩,⟨2,0x231da,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020135020904]⟩,⟨2,72664,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040134020a04]⟩,⟨2,21327,0x110110201110,[.raw 2 0x35d7f57 31 0x1433052f282d012b1e2464220620041f041e021d0a140c0f2807501b013002]⟩,⟨2,97192,0x110102000110,[.raw 2 0x35dffd7 12 0x133020a0401300207020306]⟩,⟨2,8152,0x110112000110,[.raw 2 0x35d7fd7 12 0x133020a0207060130020304]⟩,⟨2,0x20734,0x1011012000111,[.raw 2 0x1d77fd5 14 0x13301310130020a02070a012f02]⟩,⟨2,5638,0x1001010200111,[.raw 2 0x1f77fd5 16 0x13301310130022202070a012f020a04]⟩,⟨2,0x1d12f,0x100102111000,[.raw 2 0x37df57f 14 0x12f02013301310130020a02070a]⟩,⟨2,11605,0x100101211000,[.raw 2 0x37ddd7f 19 0x12f0219311930012b012a3222320a3207320f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1358.length) := [(2995,0,0),(5819,0,1),(6590,0,2),(5949,0,3),(5363,0,4),(5138,0,5),(6338,0,6),(6157,0,7),(5215,0,8),(5569,0,9),(5790,0,10),(5826,0,11),(6808,0,12),(2181,0,20),(67232,0,39),(3434,1,1),(7489,1,2),(6224,1,3),(4507,1,4),(4345,1,5),(6197,1,6),(5888,1,7),(4919,1,8),(6764,1,9),(5429,1,10),(5210,1,11),(6765,1,12),(3433,2,2),(4761,2,3),(4995,2,4),(4958,2,5),(5269,2,6),(5751,2,7),(4661,2,8),(5619,2,9),(5358,2,10),(5892,2,11),(6766,2,12),(2697,3,3),(6600,3,4),(6710,3,5),(4840,3,6),(5274,3,7),(6737,3,8),(6302,3,9),(5953,3,10),(5813,3,11),(4575,3,12),(0x2c5289,3,34),(3414,4,4),(6595,4,5),(6015,4,6),(5798,4,7),(6809,4,8),(5515,4,9),(6136,4,10),(5955,4,11),(5405,4,12),(3333,5,5),(6340,5,6),(6007,5,7),(7052,5,8),(5963,5,9),(6327,5,10),(5765,5,11),(4965,5,12),(2700,6,6),(5880,6,7),(5918,6,8),(5504,6,9),(6014,6,10),(6143,6,11),(5502,6,12),(3043,7,7),(5496,7,8),(5240,7,9),(5847,7,10),(6223,7,11),(6089,7,12),(0x1324b1,7,34),(0x34e620,7,49),(0x11a075,7,50),(3221,8,8),(5974,8,9),(5933,8,10),(6254,8,11),(4747,8,12),(3833,9,9),(5635,9,10),(5436,9,11),(4593,9,12),(2990,10,10),(6119,10,11),(5590,10,12),(0x302035,10,45),(0x26267d,10,51),(2819,11,11),(6116,11,12),(3701,12,12),(0x359e3,13,45),(0xa36d7,13,48),(0x23647,13,49),(52528,13,50),(84390,13,51),(0x5e1ea,14,36),(0x2c6a7,16,50),(0x5e368,20,48),(7926,22,28),(58693,22,29),(0x53893,23,34),(75080,24,36),(0x1d169,24,44),(0x4ca0e,24,48),(0x33ec9,25,48),(0x22632,25,50),(0x30fcc,25,51),(0x4652f,28,35),(0x22febc,28,36),(0x4c246,28,46),(0x3bb40,29,35),(7520,29,43),(0x4f2db,29,45),(0x1bb08,29,48),(0x1278b4,34,36),(42054,34,43),(0x123eec,34,45),(0x1813a2,34,46),(0x1a467a,34,47),(0xc579d,34,48),(0x2fdb9,34,50),(0x123c7c,34,53),(0x5ed34,35,50),(0x1ea80,36,38),(0xcd8da,36,49),(0x1e5e60,36,50),(0x81c24,36,51),(0x4a8124,36,52),(0xf9ec6,36,53),(48304,37,43),(0x9c1af,37,53),(37302,39,45),(9722,39,52),(6110,43,48),(9099,43,49),(24647,43,50),(64601,43,51),(0x2f186,45,45),(0x8e1dc,45,46),(0xcec09,45,47),(0xf2662,45,48),(0x6f59a,45,51),(0xc2f20,45,52),(0x455bb,46,48),(0xaf597,46,51),(0xf62c8,46,52),(64860,48,49),(0xe1398,49,49),(0x70aa8,49,52),(0xbdffd,49,53),(83736,50,50),(0x24205,51,52),(0x4ab8f,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(50616,![1,-1,0,-1,-4,2,1,3,4,3,-1,-4,-2]),(399,![19,-4,7,-40,-15,-6,12,28,-10,-32,9,6,23]),(553,![19,39,-23,-40,3,22,-32,-14,-7,5,-4,13,-27]),(1776,![16,9,1,-14,8,8,-5,-36,-18,-20,40,14,-10]),(19087,![2,0,0,-4,0,-1,-1,2,3,-1,2,-2,0]),(739,![15,-1,0,-40,-4,-9,-8,20,31,-7,17,-19,0]),(1122,![2,-25,10,7,14,-10,7,7,-1,-40,1,6,36]),(951,![14,40,36,-13,-27,-34,-7,-3,-32,6,-13,-7,28])]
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
theorem conclusion : AffineWireTree.Solves t1358 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1358

namespace W113Vega13.C04.N1359
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1359
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1359.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xa1b0fdc652258136a104,0x111001020011,[.raw 2 0x357dff5 10 0x134020a04012c020704]⟩,⟨2,0x9cea34a698f4acba6fdc2,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020134020a020706]⟩,⟨2,0x4eb3b9c8366aced479ff4,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040134020a04]⟩,⟨2,0x58d5ef9679d0f8967584e,0x101001010021,[.raw 2 0x377ddfd 21 0x1340219351931012b012764243223320a32073211]⟩,⟨2,0x2e8fa82ae784b08467462,0x101001020011,[.raw 2 0x377dff5 10 0x13402012c020a020706]⟩,⟨2,0x19f90f43729d532fbd374,0x1000100211100,[.raw 2 0x1fdfd5f 16 0x12c0201330130012d0222020a02070c]⟩,⟨2,0x18187376e53afd8aabeba,0x1001010111021,[.raw 2 0x1f7757d 12 0x12e02220207060133020a04]⟩,⟨2,0x1f9ba2b9b62e9699244c4,0x110101000120,[.raw 2 0x35ddfdf 12 0x133020a04012e0222020706]⟩,⟨2,0x4f0b71185b40ee8b731c8,0x110201000110,[.raw 2 0x35fdfd7 12 0x133020a0401350207020006]⟩,⟨2,0x20422b4a7b7c9e35767a2,0x110101010021,[.raw 2 0x35dddfd 18 0x1340224020a06013501330131022302070a]⟩,⟨2,0x2aca0839653e913f110bc,0x2110010001111,[.raw 2 0x35f7f55 14 0x13202013501330130020a02070a]⟩,⟨2,0x4efadad0461eb5745306,0x2110001000111,[.raw 2 0x35fdfd5 14 0x13301320130020a080135020704]⟩,⟨2,0x238c07562194e2d6642b8,0x2110011000111,[.raw 2 0x35f5fd5 14 0x13301320130020a02070a013502]⟩,⟨2,0x11fb0b8e661a071f9318c,0x2100001000111,[.raw 2 0x37fdfd5 14 0x13301320130060135020a020706]⟩,⟨2,0x11144463ceb76d69597ac,0x2001100111000,[.raw 2 0x3f5f57f 14 0x13502013301320130020a02070a]⟩,⟨2,0x31e9de3de7c8d2099362a,0x1001200111000,[.raw 2 0x1f7f57f 12 0x135020133020a0207020008]⟩,⟨2,0xcc80c234cb511dce50bc,0x1001210111000,[.raw 2 0x1f7757f 12 0x1350207040133020a020006]⟩,⟨2,0x2e7ebd725a53ca07fbe80,0x1011012000111,[.raw 2 0x1d77fd5 14 0x13301310130020a02070a012f02]⟩,⟨2,0x20a2f587ef59c2c1b9204,0x1001010200111,[.raw 2 0x1f77fd5 16 0x13301310130022202070a012f020a04]⟩,⟨2,0x2860b7b55450cfe40559c,0x1001001210001,[.raw 2 0x1f7ddfd 31 0x130021433052f282d012b1e2464220620041f041e021d0a140c0f2807501b]⟩,⟨2,0x27e17e30c8ed840b6a164,0x100102111000,[.raw 2 0x37df57f 14 0x12f02013301310130020a02070a]⟩,⟨2,0xae2274f5b271c5cdbcdc,0x100101112000,[.raw 2 0x37dd5ff 6 0x12f02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1359.length) := [(0x2618bacee81e0635e870c4,10,27),(0x361f30f367cad4353317a,10,43),(0x156935abfec39f8e4ac2c,13,32),(0xfe51bd9e9e66bc098d69a,13,45),(0x1531c10426c14ec508784a,13,48),(0x1326d0ba661a68cf84b21e,13,50),(0x869e61c1013c9657392a,14,43),(0x704f51435820bf2afb0a2,14,44),(0x3ca9a4aa3f0027a7d4998,14,53),(0x194cc620008b27857c978,15,32),(0x7e8f0c808fedd31e27830,15,48),(0x129a3f4993ff2bc4e6a60a,15,50),(0x1c1e6ac7a94da4f02f2a8,16,32),(0x686a95e36171eb7f550d4,16,35),(0x1ee09f3ccd4e616af3850,16,48),(0x11aa0e0defe4ce4991014,17,50),(0xec691b959be6277357aac,18,35),(0x49810248e22945565dfae,18,50),(0x23f6171ccc340e3f26318,22,22),(0x47acc7633d5fc757bf54c,22,24),(0x2218bc9941648ee7389e,22,43),(0x2b5098bf7e8ebc2c520d4,22,48),(0x69d22f10506cf13f827e4,24,24),(0x74287d231d9fd869e24f0,24,34),(0x47ab07aaa92e38befcee,24,42),(0x53d0930b45f0e97bd9d88,24,48),(0x707dfabd12c586c2dde60,26,34),(0x1507f2084dc7363c02a6e,26,48),(0x78b90a3202f0d94dde110,26,53),(0x4091de04b3e43135d4124c,27,36),(0x6457af65855458d85f13c,27,53),(0x1aa87d4354d19f38d7e73c,28,36),(0x6b3ad7d988db56f89a190,29,29),(0x409610d0f510cad0f827e,29,45),(0x66915e7b333ca4e0a2c30,30,45),(0x4bbffd982292728ff3996,31,45),(0x6b722ba254b7cfb284302,32,47),(0xa52f99410308ac47ef8fe,32,50),(0x16c48166d76fbc919229e6,32,53),(0x11546eb2c9a8b21ce22378,33,34),(0x1a0ae10b609bc2fde525e0,33,35),(0x11efe93a0fdf13c2440c70,33,47),(0x14c1c7e14948a8f765e76,34,43),(0x2a500a07ca8c8cdd44712,35,39),(0x3d75e613d355251778e30,35,41),(0x1c5c273d4ed50204c826a,35,42),(0x215f332b3e6f7a547a174,36,38),(0x1ab6c714dd76c4500e6116,36,52),(0x1005a3412cb86ff9ad951,37,43),(0xf3eb475ceb6c0366957,38,47),(0x61c29dbfea1040d7c5a5,38,51),(0x37b93e369b8fc18e0b64,38,53),(0xc047af5c686f5e8f41a8,39,45),(0xb1cbe7cd22ec291854a,39,48),(0xc3d3d30d47d450db3e74,39,49),(0x1136d2f61418aca0f60e7,41,45),(0x17d5c9b4b075386100755,41,52),(0x158c3d7c1670dea535a,42,43),(0x15548341dad5ceacd07,43,48),(0x2d728f3fee7d49b1afdfe,43,50),(0x3f93ab24c81b44870020b,43,51),(0x10d13c849b2fe52e58783,43,53),(0x22077574ac92e19837925,44,52),(0x23f50152924a67f9f2706,45,46),(0x1d0f02ba5da65ccf51a8ba,46,48),(0x5f4170b3c60720d6be1de,46,50),(0x1d8401217bcf0ea075e235,46,52),(0xb1270f12e6405cb2eb7eb,48,50),(0x1f08bfd232a999b5de0a82,50,50),(0x1907760bfaef3170914a2d,52,53)]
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
theorem conclusion : AffineWireTree.Solves t1359 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1359

namespace W113Vega13.C04.N1363
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1363
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1363.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x655675ef239d993080ed720,0x1000200111100,[.raw 2 0x1fff55f 17 0x12c020f37052d0a23061d021b020d0a0d]⟩,⟨2,0x1003257df6748c6f8e9f49c0,0x1000210101100,[.raw 2 0x1ff775f 24 0x137020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0xb0940257d8186ccff1a3300,0x2000110101100,[.raw 2 0x3fd775f 21 0x13702193632323230012b01270a20141d140d4b11]⟩,⟨2,0x100130c0c689b8adc0668540,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13702482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x36533b39b6407dc75a5cfa0,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013702]⟩,⟨2,0x8b6959e5d525fd3ad95fc80,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013702]⟩,⟨2,0x7690081786a71e63fca9060,0x1001010111021,[.raw 2 0x1f7757d 12 0x12e02220207060133020a04]⟩,⟨2,0x4acb8f760d113d6ec196120,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102012f02]⟩,⟨2,0xa62cd6f945ea09acf400e00,0x1001010200111,[.raw 2 0x1f77fd5 16 0x13301310130022202070a012f020a04]⟩,⟨2,0x75d52f242e3c3536ea26ac0,0x1001012000111,[.raw 2 0x1f77fd5 14 0x13301310130020708012f020a04]⟩,⟨2,0xb50cf20019c95bf616de620,0x110201000110,[.raw 2 0x35fdfd7 12 0x133020a0401360207020006]⟩,⟨2,0x1fea620ff7cff9687195e40,0x2110010001111,[.raw 2 0x35f7f55 14 0x13202013601330130020a02070a]⟩,⟨2,0xed6befce7ddc199fad8970,0x1001200111000,[.raw 2 0x1f7f57f 12 0x136020133020a0207020008]⟩,⟨2,0x15b18a4c61c808785395bf0,0x1001200111001,[.raw 2 0x1f7f57d 12 0x1360200040133020a020706]⟩,⟨2,0x596716108d029d882c085c0,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0x29283f8bf2ccea9814f460,0x111011200011,[.raw 2 0x3575ff5 17 0xf37052d1e23061d021b020d0a0d012c02]⟩,⟨2,0x7c50347a7e70a83c99fcf60,0x100102111000,[.raw 2 0x37df57f 14 0x12f02013301310130020a02070a]⟩,⟨2,0x24198867c8cb2d42828bd40,0x110111001021,[.raw 2 0x35d5f7d 35 0x12d0224047d3619357d30102b0229042632230196220a1d0a180a160a0f280d02931b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1363.length) := [(0xb433448ad06e3784c32bf0,0,39),(0x5e7889c1e583cfb531ddd00,0,41),(0x11d010eb94b6d6221dc378c0,13,14),(0x19117581e888b1b0ee08000,13,22),(0x3626c243b4b90b3e21f3300,13,32),(0x245e3a549290c27c261e020,13,43),(0x199772ff08defd1e89d57f00,13,45),(0x173c567f90c110b3adf60800,13,48),(0xa4201b7fe80209c3d6120,14,43),(0x607bed0c4fe85592cb03900,14,46),(0x12762c70c4dcf645c4d35546,14,50),(0xa5853a817ccdeaa48272c20,15,48),(0x53d229b9e21b80995389700,15,50),(0x2016c6a2b980a2efe2899be0,15,53),(0x10d0b1a092008dd61c88d600,16,32),(0x1017d2ec61cf2ac6b7c3b66,16,50),(0x64bad7e034835e808327960,18,50),(0x40eedd119c5bfeb7ff8a440,22,31),(0x260f321b6f2da2463013960,22,45),(0xd24b7d46816f9bc04ca3f40,23,48),(0x28703e5cb6506c91c08040,24,41),(0xa2d79319bacb862774f1c0,24,42),(0xd6dca8179dd7e5287a980,25,38),(0xc639166cb2a0a2235234880,25,49),(0x177822166ae6bab3f3e748e0,25,53),(0xc4f7954e36d11a48591dd80,26,26),(0x1416bfd7f423e8102a56ebc0,26,35),(0x82038feae6c0bff1a31c9a6,26,50),(0x201c233c944431e838a5b60,26,53),(0xbb672138d9cd64fb263bec0,27,29),(0x5de904ec18893d90fbf3900,27,34),(0x59a763a77967da5b24b4c20,27,52),(0x2bd74cdd4db655a12e68a0,27,54),(0x293bdef2c60b9d9a603d2ac0,28,29),(0x1b865c0fd6b9cec6d7ad95c0,28,54),(0x34270d152fe5a1e90f69320,29,43),(0x16fe40a8073ccd6f6389b520,29,51),(0x418ab3138b6cdcbeed4d440,30,45),(0x639b8880a4bded6aa2127e0,32,46),(0x64f39bdefe99f37f27a68a0,32,47),(0x43341975601e15d741aa9080,33,35),(0x5d7db0099c903b350fd8d60,33,47),(0x497df3512ac883636a1ee06,33,50),(0x286912c44815a2c2ea16920,34,42),(0x67db0150d9ba71ba4998c80,35,38),(0x3e2719d7267274d033cc8a0,35,39),(0x980b81cc0d29690b8fe21e0,35,41),(0x24ac8616bd12340288d34e0,36,38),(0x28961e0e0126c801ef9bb60,38,47),(0x1665a9bb0d2d822c3be380,38,48),(0x666aabe3888b6626fb5da50,38,55),(0xfa3df7e0145fa7e47af20,39,43),(0x21ea80adad722c9401707d0,39,45),(0xf4d29347cefea1f2840940,39,48),(0x12e6a5b28126f164c79ac10,41,45),(0x42759a301d4d229d6edd7a0,41,48),(0x1dcdb6f73159985404eedd0,41,49),(0x64c68a06d0c4479120d760,41,53),(0x79f75e114e519d85674550,41,55),(0x6012c489655139e5e728e0,42,43),(0xd4f762d761f0e125494a20,42,49),(0x8bf8ea3dc8fcbb5477f4c0,42,55),(0xe7e9e3691cb0979184a30,43,43),(0x16f019ee27b44526f3ad3f0,43,46),(0x51b0b6c210076495e5bf0,43,49),(0xdd9abdaf8717f0aec20ce9,43,50),(0x3630908dde7fe84cc2c1450,43,51),(0x35dedfd71c6fe0e82cdb860,43,52),(0x34f3cff31a21dfd832a9440,43,54),(0x1228ebea1f2edec5e30ccf10,45,45),(0xb7a4f244908a76f1ee6a3f0,46,48),(0x4442b89ac89e64af6dec3430,46,53),(0x258f60cb71598510b9d11d11,50,50)]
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
theorem conclusion : AffineWireTree.Solves t1363 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1363

namespace W113Vega13.C04.N1364
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1364
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1364.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x14fc62d780e47f7417f5789e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020704]⟩,⟨2,0x5b132e5865b3988da6b16ae,0x111001020011,[.raw 2 0x357dff5 8 0x13702012c020704]⟩,⟨2,0x8d17f50b323ddef22f57ace,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013702]⟩,⟨2,0x8d9c5a58d364eba184409bc,0x121001010011,[.raw 2 0x377ddf5 6 0x13702013402]⟩,⟨2,0xa2cac8c9d94ff32747f5844,0x2101001010011,[.raw 2 0x377ddf5 16 0x137013601330132013002070c013402]⟩,⟨2,0xb61b86a2f43ef6cfeb7d240,0x110201000110,[.raw 2 0x35fdfd7 14 0x137013401330601360207020006]⟩,⟨2,0x566cdffe6a97f1dae5e66f8,0x1001000111021,[.raw 2 0x1f7f57d 14 0x12e022204013701340133020708]⟩,⟨2,0x440bd1e35e3bfcafac84e8e,0x1001010111021,[.raw 2 0x1f7757d 14 0x12e022202070601370134013306]⟩,⟨2,0x49a684ce0df0c29784280d0,0x1020110101100,[.raw 2 0x1fd775f 6 0x13402013702]⟩,⟨2,0x9668ab455a29736bc4ce920,0x1001200111000,[.raw 2 0x1f7f57f 14 0x13602013701340133020702000a]⟩,⟨2,0x1ef75307a5a7b14a52dbe50,0x1001210111000,[.raw 2 0x1f7757f 14 0x136020704013701340133020008]⟩,⟨2,0x523e99bf1e0e2f12e83f1e8,0x110101010021,[.raw 2 0x35dddfd 16 0x137022404013601330131022302070a]⟩,⟨2,0x26aaac2d2b30bab682fcafe,0x2001100111000,[.raw 2 0x3f5f57f 16 0x136020137013401330132013002070c]⟩,⟨2,0x286ff091d1af364c22754,0x1001000110120,[.raw 2 0x1f7f5df 38 0x6437048d366435048d30432b0a2911266423058a2228182816280f01960d08fe1b012d022404]⟩,⟨2,0x97bfd9cc79460666fee2ca6,0x1001010200111,[.raw 2 0x1f77fd5 18 0x13301310130022202070a01370134012f06]⟩,⟨2,0x2a7c5bd1d2bdc492184c0f8,0x2110001000111,[.raw 2 0x35fdfd5 16 0x13701340133013201300a0136020704]⟩,⟨2,0xf10744d817575f741fed54,0x2110011000111,[.raw 2 0x35f5fd5 16 0x137013401330132013002070c013602]⟩,⟨2,0xa7d90231dca0bca53f6a4cc,0x2110010001111,[.raw 2 0x35f7f55 16 0x132020137013601340133013002070c]⟩,⟨2,0xaeab0b365691666efde5aa,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102012f02]⟩,⟨2,0x2d49e20470bdbc03b74c146,0x1011012000111,[.raw 2 0x1d77fd5 16 0x137013401330131013002070c012f02]⟩,⟨2,0x553767c5d7b3b2fc262ce96,0x100102111000,[.raw 2 0x37df57f 16 0x12f020137013401330131013002070c]⟩,⟨2,0x6e930345cfc3a71c924360,0x110111001021,[.raw 2 0x35d5f7d 38 0x12d0224046437048d366435048d30432b0a2911266423058a2228182816280f01960d08fe1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1364.length) := [(0xada2e3df6fbd455509f567e,0,41),(0x1dd48769dd19c3b8cd8a9c0,7,42),(0x7b7d22b0be97d39f3581248,13,14),(0x2b75f2a5754c5ad8fc51da80,13,45),(0x378d3a2455bc521237a7b5ea,13,48),(0xf974eeb833ee5c0e6bc02fc,13,50),(0x17edf6fd5444d0276a15ae38,13,51),(0x1c7e0937f961b87e1ea1af0a,13,53),(0x1832c3650f0e8d838d17cd0,14,43),(0xadd4d67a513d8c5b6cd6676,14,54),(0x1b066cf3ade79cdb823bbc96,15,50),(0x14e853eb88ef96857bb6ae08,16,35),(0x118e4c0f5dc638aaebc7d312,16,48),(0x4b16305cfbbbfc9ceada046,17,47),(0x17c98b29244d64a25300894c,18,35),(0x14af56f3bbd8b24140378940,18,47),(0x2e153c3c09872358948e8f8,18,50),(0x270f8a6b9a7b3534cbff4d7c,19,35),(0x60c3eef5349bd7559d648c2,19,48),(0xc3d1cdd5bfdedf824b70c44,21,52),(0x8f1e38a8d18417c18c059c,22,24),(0x4171632f7d0df73acb5b48c,22,49),(0x92a71b53485bc85662acefe,22,52),(0x1ebe85406e71930ab068120,23,24),(0x8dbd20aa57fd7110773e0a8,24,24),(0x737d891e470944d8efc2fb0,24,25),(0x1c43064ebf8af0a799071fcc,24,34),(0x1122d596c8d62a9d2094948c,24,40),(0x25c8ae053113fb06a743db74,24,48),(0x428b50946791f45ed6f1fd8,25,49),(0x40417936d6af1dc2628ea0e,25,53),(0xb63e9625143f7bac276eb74,26,48),(0x11df3cfc2d9ca82247a477d8,26,50),(0x7540d335381418574b8a64,26,53),(0x4faf0ed0f9b060a5fa3ef948,27,36),(0x187b4cf4d537bfdc996acbc0,27,54),(0x12fe0afbc1f20003d8d9c130,28,34),(0x109c905e0124906fe384b918,29,29),(0x42c0a5723a911988eaecd6,29,43),(0x8fb496ea824f5aef7eb196c,29,55),(0x212cc89d15b727465b1cce9e,32,50),(0x3670f1be1f5592b75fe2b6,32,51),(0x10273e53155d493ca22c591c,33,34),(0x147feee95ff95f99d9430ed4,33,35),(0x24312d779c1344a5dfc5f990,33,47),(0x1797d67c10181512548fae8,33,50),(0x78625a449d46f63f17deac6,33,51),(0xaa762513cf2ad35596f470,34,38),(0x5c9204d9ee62435997e67f6,35,39),(0x2641b8df33ca8b3a4c6f27e,35,41),(0x35707ca4726fbc46a804c82,36,38),(0x316e4900b45696ea10bded6,38,47),(0x21714b64216ad9607b27e65,38,52),(0x204ae34faa8d19e771e410e,38,54),(0x25beec7ff643370f2c4d90,39,43),(0x2de044cf83421cb26d14d3d,39,45),(0x50e2d1ce55450e009b29f32,41,45),(0x1fcad97e92412bb0e5fb478,41,48),(0x4e8e3d6cc79e54cf9d9ccf,42,43),(0x749759064d34c2e681e188,43,45),(0x215c411bb7d06fe42b6168e,43,50),(0x3c2a51e21f6069a4ecf84c5,43,51),(0x11649543a0c2ea1a5ce22f8,43,52),(0x58352a0d5cbfcd2b27f47bc,43,54),(0x5a9c30b2c6663a80326b401a,44,53),(0x2194cd0909874b6134789620,45,46),(0x429835b599950a0cbd656364,46,48),(0x170905e315e308554497b5aa,46,53),(0x10eec99986ec66ad50c4e683,48,54),(0x49f0429a39e373d68801df95,50,50)]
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
theorem conclusion : AffineWireTree.Solves t1364 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1364

namespace W113Vega13.C04.N1365
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1365
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1365.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x87d8c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,0x2983e,0x111011000211,[.raw 2 0x3575ff5 8 0x136020904012c02]⟩,⟨2,73928,0x1010110201100,[.raw 2 0x1dd7f5f 33 0x134025a365a3555335030552f552d022b028422341d141c101a3819021202891b]⟩,⟨2,18544,0x110101000120,[.raw 2 0x35ddfdf 12 0x133020a04012e0222020706]⟩,⟨2,0x19dc4,0x1011010200111,[.raw 2 0x1d77fd5 25 0x193619341930012b012a32220a1d0a1814160a0d4b15012f02]⟩,⟨2,4703,0x1001010200111,[.raw 2 0x1f77fd5 16 0x13301310130022202070a012f020a04]⟩,⟨2,64752,0x110102001110,[.raw 2 0x35dff57 14 0x1330131012f020a080130020704]⟩,⟨2,5676,0x110112001110,[.raw 2 0x35d7f57 32 0x2f7347d3302ac2f01fa2d112b0726018c1f321d32181414780d04d817013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1365.length) := [(4290,0,0),(9559,0,1),(9902,0,2),(11116,0,3),(9923,0,4),(10773,0,5),(10795,0,6),(9895,0,7),(10632,0,8),(10103,0,9),(9527,0,10),(11104,0,11),(8933,0,12),(0x19db4,0,13),(0x101c4e,0,29),(0x46ac1c,0,45),(4354,1,1),(9633,1,2),(10379,1,3),(10110,1,4),(11221,1,5),(11073,1,6),(10402,1,7),(9623,1,8),(10368,1,9),(10042,1,10),(10379,1,11),(10076,1,12),(4769,2,2),(10944,2,3),(10717,2,4),(10489,2,5),(10361,2,6),(10476,2,7),(10302,2,8),(10099,2,9),(10265,2,10),(9700,2,11),(10191,2,12),(4277,3,3),(9415,3,4),(9877,3,5),(9931,3,6),(10110,3,7),(9336,3,8),(10321,3,9),(10365,3,10),(10072,3,11),(10781,3,12),(4683,4,4),(10261,4,5),(10289,4,6),(9896,4,7),(9849,4,8),(10222,4,9),(9910,4,10),(10747,4,11),(9846,4,12),(67042,4,36),(0xb22c9,4,52),(4657,5,5),(9354,5,6),(10064,5,7),(10381,5,8),(9955,5,9),(10343,5,10),(9740,5,11),(10414,5,12),(4681,6,6),(10105,6,7),(10428,6,8),(9990,6,9),(10359,6,10),(9762,6,11),(10466,6,12),(4999,7,7),(10136,7,8),(10035,7,9),(9972,7,10),(10389,7,11),(9881,7,12),(85675,7,29),(0x4191fe,7,48),(4659,8,8),(10286,8,9),(10286,8,10),(10327,8,11),(10776,8,12),(5011,9,9),(10131,9,10),(10294,9,11),(10115,9,12),(4917,10,10),(10603,10,11),(9624,10,12),(4627,11,11),(10817,11,12),(4473,12,12),(0x6b662,12,35),(0x8157c,13,47),(0x2631c,13,50),(11000,13,54),(0x32d1c,14,45),(0x4383b,15,34),(2080,18,43),(0x1ac75,18,45),(0x4149a,21,34),(12181,23,48),(0x279c69,24,34),(0xc77d1,24,36),(0x87610,24,46),(0x2922b,24,47),(0x6e544,24,51),(0xd9a0f,24,52),(0x18086a,27,45),(0x2bb8d,27,48),(0x49c9e,28,34),(0x24916,28,48),(0x3eaff,28,51),(0x25eb6,28,52),(0x1db66,29,36),(27577,29,43),(0x2d7f0,29,45),(0xdb84c,29,47),(0x98e7f,29,48),(85448,29,50),(0x98c42,29,52),(0x3fe16,29,54),(14707,30,34),(0xaeb13,32,34),(0x103f3d,32,36),(23960,32,46),(0x7e68a,32,52),(0x65699,34,34),(0x33a980,34,35),(0x19754d,34,40),(59080,34,41),(76598,34,42),(91579,34,52),(0x6f7ef8,34,54),(0x1d6d8a,35,36),(0x5a2815,35,46),(0x317154,35,50),(0x10bf8c,35,52),(0x9cd28,36,53),(0x18940,37,43),(0x110330,37,45),(0x10b1cf,37,48),(0x405f9,40,46),(0xfa775,40,51),(508,41,48),(28781,43,46),(82481,45,45),(0xdceda,45,48),(0x3dfa3,45,49),(91234,45,51),(0x1d6c7c,45,52),(0x6549d,46,49),(0xef920,46,53),(0x21c469,46,54),(0x28c2c,47,47),(0xe3b60,47,53),(44972,48,48),(0xf8dfe,48,51),(99016,48,54),(0xba423,49,51),(0x674c7,51,53),(0x3efcc2,51,54),(0xaa652,52,53),(0x4efc8c,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(848,![8,-6,-6,-33,-18,7,7,11,40,36,0,-38,-38]),(2660,![1,13,-25,40,34,-13,-13,6,30,-5,6,-23,-1]),(2673,![40,25,11,-27,2,-23,-23,3,-9,-1,14,-21,28]),(2390,![19,-40,-30,-3,18,22,22,12,-20,12,13,-16,28])]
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
theorem conclusion : AffineWireTree.Solves t1365 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1365

namespace W113Vega13.C04.N1366
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1366
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1366.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x77ed0,0x1000200111100,[.raw 2 0x1fff55f 27 0x12c02143505330f2d05251422061d021b06180212040e140b2317]⟩,⟨2,0x322c8,0x111211000011,[.raw 2 0x3575ff5 27 0x143505330f2d05251422061d021b06180212040e140b2317012c02]⟩,⟨2,0x1d9a6,0x1011010200111,[.raw 2 0x1d77fd5 32 0x7d35019630062b012903f422321d0a1b3218781632153c0f640e04a619012f02]⟩,⟨2,0x2345d,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x1340232302d2f192d022b4622061d081b041a080d1e0b0a073c17]⟩,⟨2,37541,0x1001010200111,[.raw 2 0x1f77fd5 30 0x233528331e3241301e2d012b018c22041a1a180216100e4b17012f020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1366.length) := [(1830,0,0),(3297,0,1),(3301,0,2),(3907,0,3),(3952,0,4),(4782,0,5),(4613,0,6),(4596,0,7),(5207,0,8),(4571,0,9),(4155,0,10),(4219,0,11),(2901,0,12),(0x1ec10,0,13),(0x92c5d6,0,34),(0x234830,0,37),(0x17f52d,0,49),(0x603ebd,0,51),(0x19362b,0,52),(1974,1,1),(3306,1,2),(4546,1,3),(5095,1,4),(4191,1,5),(4412,1,6),(4193,1,7),(4532,1,8),(4438,1,9),(4032,1,10),(4152,1,11),(3576,1,12),(0xec192,1,48),(1924,2,2),(4694,2,3),(3859,2,4),(4488,2,5),(4965,2,6),(3956,2,7),(4941,2,8),(4724,2,9),(3366,2,10),(4506,2,11),(3431,2,12),(2784,3,3),(4491,3,4),(3834,3,5),(4047,3,6),(2956,3,7),(3223,3,8),(4066,3,9),(3322,3,10),(5054,3,11),(4895,3,12),(2700,4,4),(3570,4,5),(3635,4,6),(3965,4,7),(3402,4,8),(3787,4,9),(4625,4,10),(4021,4,11),(4604,4,12),(0xbf0c4,4,29),(0x104c55,4,34),(2306,5,5),(3564,5,6),(4140,5,7),(3741,5,8),(3874,5,9),(4313,5,10),(4451,5,11),(4509,5,12),(2097,6,6),(3886,6,7),(3751,6,8),(3949,6,9),(3942,6,10),(3904,6,11),(4705,6,12),(2495,7,7),(4467,7,8),(3966,7,9),(4923,7,10),(3281,7,11),(3993,7,12),(0xc928c2,7,34),(0x162f99,7,45),(0xe32de,7,49),(1825,8,8),(3675,8,9),(4604,8,10),(3520,8,11),(4990,8,12),(1943,9,9),(4156,9,10),(4102,9,11),(4713,9,12),(2430,10,10),(3494,10,11),(3644,10,12),(0x2ebf11,10,50),(2587,11,11),(4464,11,12),(1544,12,12),(0x4763f,13,24),(22881,13,43),(0xaa8fb,13,47),(0x51817,13,50),(0x1ea4c,13,53),(18482,14,53),(0x31c44,19,48),(93942,20,48),(0x53659,23,48),(23217,24,29),(0x1a69a9,24,34),(11078,24,39),(0x57be3,24,45),(0xd00dc,24,46),(0x3ee66,24,48),(0x65766,24,49),(0xfeff0,24,51),(0x6dace,24,52),(0xe42f7,24,53),(0x843be,25,45),(0x4912c,25,48),(0x86c34,26,45),(0x191765,27,45),(0xcf784,29,34),(5624,29,43),(0xe34a6,29,45),(0x4464b,29,47),(0x7b4b3,29,48),(0xf2505,29,53),(0x2429b,30,48),(0x138ba8,32,34),(0x56d42,32,45),(0x6fafc,32,46),(0xcc539,32,51),(0x115d3a,32,52),(0x57c18,32,53),(90184,33,48),(0x41243,34,43),(0x22c991,34,45),(0x6bf64,34,50),(0x1d506f,35,37),(0x237a2e,35,46),(0x130ac2,35,49),(0x293d9a,35,50),(0x797c8,35,51),(0x22791,35,52),(0x41c32,35,53),(0xe00c5,36,45),(0x1df69,37,43),(0x9b5a0,37,47),(14706,39,50),(0x85363,40,45),(0x4118b,40,48),(22371,43,45),(36832,43,46),(29859,43,48),(43425,43,49),(0x21c81,43,51),(0x1a1e6,43,53),(0x1e07fd,45,53),(30178,46,48),(0x1fad0b,46,50),(27207,47,49),(85732,47,51),(0x86c40,48,53),(93799,49,50),(0x6f8c9,49,53),(0x18f412,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(420,![12,-18,17,-7,-40,11,10,-2,9,4,-13,8,-3]),(3418,![12,-3,-10,-40,-6,2,-4,31,16,-3,26,-29,-10]),(57126,![2,4,0,-2,0,-1,-3,-3,2,4,-2,0,-3]),(342,![11,-3,-15,-3,1,40,-30,2,-10,-6,11,29,-5]),(1597,![36,25,31,-13,-12,-17,-20,-6,-35,-20,9,-6,40])]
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
theorem conclusion : AffineWireTree.Solves t1366 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1366

namespace W113Vega13.C04.N1373
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1373
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1373.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1e96dbf44227c5f80520014,0x110100201100,[.raw 2 0x35dff5f 24 0x1380203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x35d14d5466b83ef116c7d4,0x1000200111100,[.raw 2 0x1fff55f 12 0x12c0201340132012d022408]⟩,⟨2,0xbc4143307f999ebc134026,0x1002100110100,[.raw 2 0x1fdf5df 10 0x1340132012c06012d02]⟩,⟨2,0x1044ae931140155f7ab0dfc,0x1000100211100,[.raw 2 0x1fdfd5f 15 0x12c020f38052d021b0619020d0a0b]⟩,⟨2,0xbd94e309fbddbfa97f88f2,0x110201000111,[.raw 2 0x35fdfd5 29 0x19638019630062b012a02ac240a213c1f3c1d3c0e02c5130135020704]⟩,⟨2,0x16a6c48a0687301a59e5f0,0x1001201010011,[.raw 2 0x1f7ddf5 14 0x1340132012e0224080138020704]⟩,⟨2,0x520b3f8af597438264f56c,0x1001211010011,[.raw 2 0x1f75df5 14 0x1340132012e022402070a013802]⟩,⟨2,0xaf36cfa2394389ad05d85c,0x110200101100,[.raw 2 0x35ff75f 14 0x1380201340132012e022402070a]⟩,⟨2,0x409cf00ae250d395801b72,0x1110210001110,[.raw 2 0x15f7f57 10 0x133020b040132020004]⟩,⟨2,0x37be037df26a85d2a0075e,0x1110210001111,[.raw 2 0x15f7f55 10 0x1310224020b06013202]⟩,⟨2,0xbc4348baee7d0d71c5dbc0,0x1001200111000,[.raw 2 0x1f7f57f 25 0x1350214381930012b3c240a230c1f0e1b020f0a0d28073c15]⟩,⟨2,0x6500691861fd7d5f802cb2,0x1001011010211,[.raw 2 0x1f75df5 21 0x1930012b02210a1f02190c18020e0a0d1e11013802]⟩,⟨2,0xf41ade2cf8537bd2c34100,0x1001010111200,[.raw 2 0x1f7757f 27 0x13702019638019630062b012a02ac240a213c1f3c1d3c0e02c513]⟩,⟨2,0x30e57850518afa5ab58aa,0x1201110001,[.raw 2 0x3f7d5fd 10 0x1320200040133020b04]⟩,⟨2,0x4e1acdcf47ab08f6580d48,0x1101210001,[.raw 2 0x3f5ddfd 12 0x13202000401330223020b06]⟩,⟨2,0x451933ccedbdc5efa41c34,0x110110201101,[.raw 2 0x35d7f5d 32 0x13802070200064b364b35323232304b2f192d072b022732231e193c0d01af17]⟩,⟨2,0x328c225403e24ba9d3dc8,0x1011010200110,[.raw 2 0x1d77fd7 14 0x13401330132022308012f020004]⟩,⟨2,0x12e93b25caef39e5777046,0x1110210000111,[.raw 2 0x15f7fd5 23 0x1340224040138013701330332012f012e012d01280411]⟩,⟨2,0xf715d770bd5f26e1bd4fa,0x2001001110001,[.raw 2 0x3f7d5fd 8 0x130020133020b04]⟩,⟨2,0x211cc61faa3dd329ac549c,0x110102001110,[.raw 2 0x35dff57 31 0x193805361e330a32232f0f2e0a2d012b0420041f061d0e0e37190130020704]⟩,⟨2,0x524a42989190e61a6ca94a,0x1001000110120,[.raw 2 0x1f7f5df 26 0x4b3832374b354b30092b032901260a1a1e0d019613012d022404]⟩,⟨2,0x4e2a38d76745b32e51e138,0x111011200011,[.raw 2 0x3575ff5 15 0xf38052d021b0619020d0a0b012c02]⟩,⟨2,0x4eea88eeb40c07f2ba4abc,0x200101111000,[.raw 2 0x3fdd57f 6 0x12f02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1373.length) := [(0x72bfe0d15f3f5d86d0ed98,0,41),(0x353f8410c421cf1be7bbd2,0,42),(0x5f6e9a8363dd113669a748,7,42),(0x361af9de861857981fc158,12,43),(0xccf0da62505d775a73eb8,13,17),(0x444b87ff8c7da2e0254a8c,13,18),(0x4bf3cdfe7f49f833f7f34,13,28),(0x1598b66ebfd957c5e9e6be,13,38),(0x17aaed9294b2c517d38379a,13,45),(0x3303da61849db30bbfd51b6,13,46),(0x1ddd8663599bc85e095d57a,13,49),(0x3065e0654eca8d1f4cfc88,13,52),(0x7cb31b0adeea3bf2ce51f6,13,53),(0xd7e3a1f7abbd302ad5d18,14,43),(0x1f55508ae038432a4441d7e,15,52),(0x2f303cc2edac55b442a9980,15,53),(0x1fde13d01ce124c41ca408,16,43),(0x27f198c928e51daf4feb00,18,33),(0x431d4dc982d16de25566,18,43),(0x132835caa4da66d4e18de28,18,46),(0xfcbcaba4136b7a51234e8,18,47),(0xcb8c4b28b9509d2ed57cb6,18,48),(0x152b61015c2e13e6f265602,18,56),(0xddb490b3df6b368360698c,19,48),(0x5660a2e5431fbf3ced8648,19,56),(0x13f296e463de361d191100,21,31),(0x6e08c66fbf2e54d0d5cc20,22,24),(0x6a2f402b3e74f6c065fc24,22,31),(0x26d1c011ab268e7d9c7a7e4,23,25),(0x16b4f792218e530e61819a8,23,48),(0x86985c36ec734effd1f140,24,24),(0xdc496cdbf4fcb87790e15c,24,25),(0x368ccd611aede5a316a048,25,43),(0x12f9bb649cecb956906e446,25,46),(0x13261956dbd885ca4053a78,25,49),(0x15f208337bb30290506af7c,25,50),(0x4bf01e22d8e6b035ada8,25,51),(0x1e0f8d2bd715fc3cc908a04,26,46),(0x8f04150d6c8f61a1c40536,26,51),(0x134969dac5c40df90c2f470,26,53),(0x835cae047455470507c594,26,54),(0xa8b66f8df3a1271670a20e,27,50),(0x2f80b799857046c83d95b8,29,29),(0x5a71740accd1ae88e511d4,30,31),(0x12c88d9ebdfc8026ae5118c,31,31),(0xbb7338bf01b9a7d24e316,31,41),(0x1818d3670cb340cefb76d46,31,54),(0xa8f28cbc26499242e0d3a4,32,36),(0x19975112257851c0d23b15a,32,51),(0x1bd38655fd23d1a9a5c75f8,33,47),(0x1adfd639e2d806ed3166888,33,56),(0x9601e395569fb4a21c599,38,52),(0x97fa9f5082078a04e9d299,38,53),(0x4df5cc1436da8d4cc27860,38,56),(0xbeda6bbd2242c602091c4,39,47),(0x2732629512d6c909cd084,39,48),(0x34c420a238faf72d6b8bb8,39,55),(0x246dac1012bc851c38ce9e,41,45),(0x34e3e985e8304eaab123a,41,55),(0x6b76a986f79050d170aa6,42,43),(0xc4e3f63133afb21b43379,42,45),(0x336a8f5a479c6dd87b523,42,47),(0xbf96acc4427207bf920d,43,43),(0x29e1d7f6ba3c6fae33926e,43,46),(0x1c5cab51f2087e0e79f746,43,47),(0x2af186f41038ac8345f249,43,48),(0x4809f81eb2dff661b5503d,43,53),(0x6c51341c22c773b8ac6c7d9,50,50)]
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
theorem conclusion : AffineWireTree.Solves t1373 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1373

namespace W113Vega13.C04.N1375
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1375
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1375.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1019b74fde97872ae378,0x1000200111100,[.raw 2 0x1fff55f 12 0x12c0201340132012d022408]⟩,⟨2,0x35fc16e587494d32ae0,0x1112010001111,[.raw 2 0x15f7f55 10 0x1340131012f06013202]⟩,⟨2,0x9be33e7775261162d4,0x1012010001111,[.raw 2 0x1df7f55 10 0x1310201340132012f06]⟩,⟨2,0x89dfdf513317a0daea,0x1110210001110,[.raw 2 0x15f7f57 12 0x1340133012f060132020004]⟩,⟨2,0x8c949b7a8ba13b1794,0x2010100101100,[.raw 2 0x3ddf75f 10 0x1360201380134012f06]⟩,⟨2,0xa65f55e8d862611bf4,0x1101210000,[.raw 2 0x3f5ddff 33 0x132023c39283637340f2e012b01be230821181f0a1602120e100a0d6e0001871b]⟩,⟨2,0x227e1681acaee7edbae,0x2001011010011,[.raw 2 0x3f75df5 10 0x1380201360134012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1375.length) := [(0x23a832825d5ddd4a3ff8,0,14),(0x5076983388d73f25346,0,42),(0x157eedb29e220f1c8,0,43),(0x24233917e7270089f110,0,45),(0x10ad69b064316a9ce64,0,51),(0x8a657241007128df2e,0,52),(0x53731f319685aab83052,7,50),(0x105bdfdd885446d4a0f2,7,51),(0x1dd5478121bf985aca64,11,52),(0x4fb970ac011b71c8466,13,46),(0x1c01beeb40a02228272,14,43),(0xedf3772da68668fe670,14,47),(0x134d6b57185fa8214074,14,54),(0x5ccff7f0d060a95a236,14,55),(0xb146d55a294ca7a2b8a,15,45),(0x2897303c7ab528152aa,15,54),(0x2867ef0ae7f6a4aafa2,18,54),(0x3dcb5478f8390c3766,24,43),(0x16fd7c6832bb4f5272,26,45),(0x9e785f337c82aaa11a,27,43),(0x11176b6592668b07a6e8,27,45),(0x573a970f7a0a4dc47c,29,33),(0x22855c9865e1ca81d824,29,34),(0xe693ac74998fa5c8c98,29,35),(0x52b20011b0be122f994,29,47),(0x19ea608e3560c603f0bc,31,34),(0x393b56c5548998b7c80,31,36),(0x332bb8519c9d3f2d56,31,42),(0x43d3da846e089b8624,31,43),(0x1e8df2f9376ce3215d52,31,45),(0x1c2d8cad47529878d416,31,50),(0x117d61e62afbfe312bde,31,54),(0x115136c364323c12a1b8,31,57),(0xe111d53dfabecbb46,32,43),(0x2b07e34c2e54860914b8,32,45),(0x9d42c074a6c4fcc4efa,32,48),(0x1ffd64a02e0905f28ce,32,52),(0x159485594e2fa5675146,32,54),(0x1057595874d4e469f2c0,32,57),(0x1d8dbcc9107f5c42e344,33,36),(0xd6a1856319bddf63a2,33,57),(0x544a954be7c5873d093c,34,34),(0x9359c8db5d331d4440,34,41),(0x46ff196f392c286b926e,34,45),(0x2b66dff7ade7ee362520,34,50),(0x35bdaae0e840f075fe48,34,51),(0x6f1782e53da6528cced4,35,36),(0x123e69df2c0eb27d11e,35,41),(0x3bf04be17228925015a,35,43),(0x2984fc74614e7d2db18e,35,45),(0x6df12da8fb19f9020046,35,48),(0x2a15c741254b4f081df0,35,51),(0x24782498ffa59ac6668e,35,52),(0x14e43d80e236047ad2c0,35,53),(0x7ce9db3cd7df617f26e,35,54),(0x478cb390b5ddcbcba15c,35,57),(0x304fad1ad660ca630206,36,55),(0x8a08de17847d6486d,42,43),(0x11dab79f47740c63622,42,55),(0x2ff71d0c3a76b6f93,43,43),(0x4799879fcd0d263b903,43,47),(0x4a6968fb985051e11c,43,52),(0x3281730e80174751f31,43,54),(0x382609d0d41f7b08d25,43,55),(0x46b506aca6beb6f4f3e2,44,54),(0x3fccbef12a7985b05d93,44,57),(0x9ceb18dc2eea0f00933,45,52),(0x6de9be9d7d3806be66ca,45,55),(0x159a213fb9c20f0d6b5f,46,46),(0xee9d9006779c521354,47,47),(0x38487f1154440ff3c3b2,47,48),(0x278fc7b41da6dd97667d,47,52),(0xf059c03256aaeb4e465,47,53),(0x13db79edfed0a8a49dd5,47,57),(0x1b3e16f2bc8c31ef6820,48,54),(0x55ac24254880edd059c4,48,55),(0xac0e0aba7e863584837,48,57),(0x85d35b4531cabbdd5f2,49,56),(0x341c017eb973d4a87740,50,50),(0x10619ee4c6990cf292a5,51,56),(0x1a12fc37a020033ee085,52,54),(0x33a2d30c93b846182d36,52,55),(0x113e5fd24d11a752445,53,55),(0x502179c2102ed4774357,54,55),(0x49dd32f4c3a2eba8ead0,55,57)]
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
theorem conclusion : AffineWireTree.Solves t1375 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1375

namespace W113Vega13.C04.N1376
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1376
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1376.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1563832eb9a15e689d63dba2c,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c0201390134012f020708]⟩,⟨2,0x5e7dc8bc822a556b6481e01a,0x1000200111100,[.raw 2 0x1fff55f 12 0x12c0201340132012d022408]⟩,⟨2,0x1be927e7843ec3dff74cdb56,0x111011000211,[.raw 2 0x3575ff5 12 0x1390134012f020708012c02]⟩,⟨2,0xb561698db72ad384ce4835ca,0x1001010111200,[.raw 2 0x1f7757f 12 0x1370201390134012f022408]⟩,⟨2,0x763a23540bd8886f8e71f4c,0x1110210001111,[.raw 2 0x15f7f55 12 0x1340131012f022408013202]⟩,⟨2,0x1ccaf28a65a9b7dcfa5c4c2c,0x111211000011,[.raw 2 0x3575ff5 12 0x1340132012d022408012c02]⟩,⟨2,0x3496f13222ecbda4e3f701e,0x2110100101100,[.raw 2 0x35df75f 10 0x1360134012f06013802]⟩,⟨2,0x7723ae826a6a596cde52539c,0x110201000111,[.raw 2 0x35fdfd5 14 0x1390134012f0224080135020704]⟩,⟨2,0xc98dab672df420ac8966ae8,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0xba5669228ac188c5d44d5d8,0x2001011010011,[.raw 2 0x3f75df5 10 0x1380201360134012f06]⟩,⟨2,0xa5e1f833ab5c61fc46dc00e,0x2101011010011,[.raw 2 0x3775df5 10 0x1380134012f06013602]⟩,⟨2,0x8a19f9f0692de602172e2186,0x1001012010011,[.raw 2 0x1f77df5 14 0x13802013901360134022f02070a]⟩,⟨2,0xb2eca60d5d7f87682250eaaa,0x1001200111000,[.raw 2 0x1f7f57f 14 0x1350201390134012f022402070a]⟩,⟨2,0x29d849b2416b118471d9763a,0x1101210000,[.raw 2 0x3f5ddff 14 0x1320201340133012f022302000a]⟩,⟨2,0x10350987cb7c22a55f3001de,0x1101210001,[.raw 2 0x3f5ddfd 14 0x13202000401340133012f022308]⟩,⟨2,0x18315518d08842da6ba41116,0x1011010200110,[.raw 2 0x1d77fd7 14 0x13401330132022308012f020004]⟩,⟨2,0x1f57402723d549ec5b04cab4,0x110101001120,[.raw 2 0x35ddf5f 14 0x13901340133022f080138022204]⟩,⟨2,0x80bcde58741fbdc238a5558,0x101001210011,[.raw 2 0x377ddf5 31 0xf3405322d303c2f192d022b4622041d081b041a0a0d0a003c190136020704]⟩,⟨2,0x1d08a41c80d1a6eac29cfc34,0x1110210001110,[.raw 2 0x15f7f57 12 0x1340133012f060132020004]⟩,⟨2,0x7ef86256159edede78dd3d2,0x10102101100,[.raw 2 0x3ddf75f 16 0x1390136012f02070801380134012f06]⟩,⟨2,0x4458be818ecfa27ff3fb6476,0x110102101100,[.raw 2 0x35df75f 14 0x13901360134022f02070a013802]⟩,⟨2,0x43228af4d838dad9c44a258,0x200101111000,[.raw 2 0x3fdd57f 6 0x12f02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1376.length) := [(0xfac707e2e02b8bab73d67334,0,33),(0x4cfa391ea7b93481d626c442,11,43),(0xa73d5f477edf371de3f291cc,13,15),(0x214966c948a54e7aca4a3771a,13,44),(0x3d8716f17e290f3450b79e10a,13,46),(0x6183987de8278e7a80363ed8,13,54),(0xc3ed5cf1432906f66c6f88a,13,55),(0x282a8356ec93bdff11cd73dcc,14,35),(0x9c839545120fccd4ac791e8,14,43),(0x524d570e2a75385eaf43db3c,14,47),(0x8cddbfc666a212f6bd660344,14,52),(0x1e7dd013b292be5055194b54,15,15),(0x963c6b8546de3cfe0ec14a4e,15,46),(0xd290ee2e2b99d26741dab676,15,53),(0x6b08d7cfde37aba9a3e37806,15,54),(0x209e56b25d1b8546bfa3e7878,16,35),(0xda3888302ce618e97ead5854,16,55),(0x2c11833bfc2d958e84eea34a4,18,35),(0x6fae459bdffb8c7d44ffe1e,18,43),(0xdce7e33826b886b88940a2c6,18,47),(0x72865ee92af11ae66e29f9ba,18,48),(0x7239a19adde973b355cfdf56,18,52),(0x2a7148066e1ec00783217ffc,20,34),(0x6b08d7cfde37aba9a3e37806,21,45),(0xf48d1bc1b5e36cd24f7a5454,23,34),(0x11cdaca85adf92c596b60a78,23,35),(0x63fcfe038c9b92f069ea5340,24,35),(0xa0635c238fbe8a8af8be480a,24,47),(0x1a844f32d3d3b3092ec452a4,25,31),(0x808e3921624eb2e07dce5268,25,54),(0xf966002d91675b0bd0424dd0,26,34),(0x2072eb492af74a3601acba988,26,35),(0x17927b0d9568d21274b6abe38,26,54),(0x14e6cd56f9325e49f74556e20,27,45),(0xf6ae09d6d46984b3fbab6c4,29,29),(0xc2ea35f2601341bff36aa98,29,48),(0x16118bee70f04f979a6038d08,31,31),(0x20be28d1cc0e720c98a321cc8,31,34),(0x34329f506a5f9aa06fa5044,31,43),(0x67c26bea1669af1cca71c906,31,50),(0x9021735d3c1e58e4e0c88ff2,31,57),(0xc87a1846325bcabbe5ed086e,32,45),(0x152a1dd9785a4c63e009e519e,32,53),(0x1b578cb891c6dd87f9bdfbcac,32,54),(0x7120702d9c1cfadb75a26337c,33,34),(0x54e54f3b4567e7f78ec04498,33,46),(0x495747201fe0a90c21c3d50f0,33,47),(0xa308515782ccf0c113e2e316,33,48),(0x2e0a2f9f9c40cf81a092a633e,33,54),(0x2de183ea9cbc9d0d83db86fc,34,38),(0x49f2090816fa78a87337ed6,34,39),(0x404950a50a16f00fc95621a6,34,41),(0x57af1218f12d745d5c107d4e,34,42),(0x11eddcaba35b0eb96a3c5d80,35,39),(0x2c9de24815e5e3ae21943fec,36,43),(0x395df888303f6ea32e9e7ce,38,45),(0x1fcf6c28311d261214dc60fe,41,45),(0xdc9786497a0fe814632e0e,42,43),(0x2b371e2e86a70ded04892bfb,42,45),(0x1cd5127fd93562318999a5d4,42,50),(0x868b8efd03c9ad16f7ccf0c,42,57),(0x1a0ea7a6a71e1777f0b1dd6,43,43),(0x15e5506d2e8044cd7eefed6b,43,45),(0x2df990e9e02b36ed8209525,43,47),(0x31763efa2ed5e7eddc155a67,43,54),(0x1c060949b697c2c974af7e9a5,46,46),(0x13aef8b8b98d14564201b5e1,47,49),(0x3baa4855097f0c182be51ea69,50,50),(0x1394b9625b494469972b4f64a,52,55),(0xb35d9498347c5e7705f307cb1,53,55)]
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
theorem conclusion : AffineWireTree.Solves t1376 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1376

namespace W113Vega13.C04.N1377
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1377
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1377.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xb11bf14748f22a495be,0x1000210111100,[.raw 2 0x1ff755f 33 0x12c02070403a93702ac357d347d3201962d062b012a0a1d3c1c3c1b3c0e04d817]⟩,⟨2,0x1a47eb23718355db0d3e,0x1000200111100,[.raw 2 0x1fff55f 21 0x12c022337053405321e2d01290a1b0c180a073c11]⟩,⟨2,0xf11b17b9eed28972fa,0x111211000011,[.raw 2 0x3575ff5 21 0x2337053405321e2d01290a1b0c180a073c11012c02]⟩,⟨2,0x1048c65666a8084c7ce6,0x111201000011,[.raw 2 0x357dff5 33 0x3a93702ac357d347d3201962d062b012a0a1d3c1c3c1b3c0e04d817012c020704]⟩,⟨2,0x135b115858e62c2c22aa,0x110201000110,[.raw 2 0x35fdfd7 15 0x1937012b0126190701350207020006]⟩,⟨2,0x69493937ecfd64fac86,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13402012f02]⟩,⟨2,0xe6ced36b74619396b0,0x1001200111000,[.raw 2 0x1f7f57f 21 0x1350219371930012b0c1f0c1b02190c0f28073711]⟩,⟨2,0xcc6d12914821523912c,0x1001210111000,[.raw 2 0x1f7757f 32 0x13502070402ac3701963401963001962c062b012a0a213c203c1f3c1b03db15]⟩,⟨2,0x6fa97425823d3cc82c2,0x1001010111120,[.raw 2 0x1f7755f 26 0x7d35192f7d2d0b2b0626461a32190a14320f0a0d02ac15013702]⟩,⟨2,0x6ddaa0c8f1c8c1228d4,0x200101111000,[.raw 2 0x3fdd57f 6 0x12f02013402]⟩,⟨2,0x2c85bb191e6cebc7e0,0x100101112000,[.raw 2 0x37dd5ff 6 0x12f02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1377.length) := [(0x22842a55cbf3da4380e4,0,14),(0xe1a2ae9e3f2fff6c7a6,0,50),(0x3c2062365704a1d849be,0,55),(0x52039cabaf327de1887a,4,55),(0x13ea1167135ba91167bc,7,38),(0xb38e882527f2b2ed2710,7,54),(0x2577298fc45eefe93fc8,11,26),(0xd99d7ea849c98a4af10,13,13),(0xf14e6af7d85cbab2f9c,13,15),(0x2fab2e31c64dafb0e3e,13,43),(0x20b8f3089772070d10c0,13,46),(0x2859b76da8189ef4ae74,13,53),(0xca5fde1515ef187540,13,54),(0xaea220f9953d6b9dce8,14,35),(0x1a8d777d40899081262,14,43),(0x17318776efb0ee82d478,14,44),(0x5c39f0f979e6a826d70,15,15),(0x8c5e173338b5d6f6b5e0,15,35),(0x33b9dcda23d79ab55038,15,44),(0x36402eb8a3efa2bcd1ec,15,46),(0x4fad66ac13b8493e441c,15,47),(0x21480252548a0073b12,15,51),(0x4ce2c37241dbeba105ea,15,54),(0x2b637f8d22ac235f80b0,17,35),(0xea799afdf945109442a,18,48),(0x2b77bc568b2e54e1f2d0,21,35),(0x1712639c4368a3a867fe,23,45),(0x27973fa81269a40cd20,24,45),(0x7bff119d6f0b95d072a,24,52),(0x288db934a44507a8c854,24,53),(0x13cfc9e53fb8ad94db2a,24,55),(0x67b52f4be351757ceb64,25,35),(0x2293a49073fc919dd2fc,26,35),(0x2bc2f7867ae71e18082,26,45),(0xd37391b34262505b596,26,47),(0x21878d9f40817b2b3ffa,26,54),(0x2c43959e5aeca13f7a14,27,34),(0x4df1844d13f9bdb9a9c,27,45),(0xdcfa34a88efa5ab4d0,28,43),(0x418a765d17c708f88c30,28,45),(0x45b9b4697ec101c9ed8,28,52),(0xe3778975be137b8c08,29,29),(0x6121efe500406f3044b0,29,34),(0xc5c0a7d55af2348bc4c,29,45),(0x28a347d93e92d73dbd6,29,48),(0x192b46c22a4c7401b250,29,50),(0x1d7d3907be981bda1874,29,55),(0xa151744f37052ec050a,30,45),(0xe4f65809e5431a6286,32,43),(0xc6224ae6c2e591f421e,32,46),(0x1e5b2e1cc34a43ab30,32,47),(0x43a5c51e8a2c63baee24,32,53),(0x8e2a977e12b868f855dc,32,55),(0x630b07232512134e8828,33,35),(0x7bf75de4a9568405af2,33,52),(0xdc73e0babf0d9ffd43c,33,53),(0x229afbc88aaeadea9922,33,55),(0x5070bdd5ec89886f7cc,35,38),(0x4c49b5f6faecfd5618,35,39),(0x271f17a2d918798e7b8,35,43),(0x30e8c65af1bcc152e4f,38,44),(0x222978ede7ecbbe26a,39,43),(0x67638a3cc37d1c217d9,41,45),(0x5797c1c4321841b01f,43,43),(0x8ecf7a4b320a518dfbb,43,45),(0x405ef3df84947ba264b,43,47),(0x1850d838f73fce500d5,43,48),(0x975565c41564f1c3f5f,43,53),(0x3f1b2748fc71637b42b,43,54),(0x857d74dd48a489be4b2,43,55),(0x378ecf1cc8727524ecc8,46,46),(0x2ad6aaf2a5b32789df68,46,47),(0x26c97fa079a2be2c8680,46,54),(0x1c757b3af7159f707d0,47,49),(0x4be3f347e839a92bf8,47,52),(0xec86fd3b6bcdf466f7f3,48,53),(0x2470684029ad4ed10d19,48,54),(0x663b38efbf1f8a399738,48,55),(0x1c757b3af7159f707d0,49,51),(0x2c0b038f5dc68803f40a,50,50)]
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
theorem conclusion : AffineWireTree.Solves t1377 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1377

namespace W113Vega13.C04.N1378
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1378
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1378.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x85447,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020136020a04]⟩,⟨2,67284,0x111011020011,[.raw 2 0x3575ff5 8 0x136020a04012c02]⟩,⟨2,46554,0x1112010000111,[.raw 2 0x15f7fd5 10 0x1340201320131012f06]⟩,⟨2,24337,0x1011012000111,[.raw 2 0x1d77fd5 37 0x196337d3201963102ac30062b01263c1f0a1b0a15640e0a0d01fa0a01fa0703c21b012f02]⟩,⟨2,35135,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13402012f02]⟩,⟨2,21841,0x1101210000,[.raw 2 0x3f5ddff 14 0x1320201340131012f022402230a]⟩,⟨2,37630,0x1001002110001,[.raw 2 0x1f7f5fd 27 0x13002053614330f2f0a2d012b012605250c1f041e021d020d3717]⟩,⟨2,9041,0x1012010001111,[.raw 2 0x1df7f55 10 0x1310201340132012f06]⟩,⟨2,53459,0x1110210001111,[.raw 2 0x15f7f55 12 0x1340131012f022408013202]⟩,⟨2,65448,0x111211000011,[.raw 2 0x3575ff5 12 0x1340132012d022408012c02]⟩,⟨2,42524,0x1110210001110,[.raw 2 0x15f7f57 12 0x1340133012f060132020004]⟩,⟨2,50886,0x100102111000,[.raw 2 0x37df57f 37 0x12f020196337d3201963102ac30062b01263c1f0a1b0a15640e0a0d01fa0a01fa0703c21b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1378.length) := [(2685,0,0),(4510,0,1),(5055,0,2),(3945,0,3),(4104,0,4),(4255,0,5),(3816,0,6),(4431,0,7),(2850,0,8),(4036,0,9),(4399,0,10),(4115,0,11),(5592,0,12),(0x8de24,0,34),(0x1b533,0,42),(0x7e223,0,45),(0x15e15b,0,51),(0x2a0153,0,53),(3170,1,1),(3093,1,2),(2583,1,3),(5224,1,4),(3402,1,5),(2850,1,6),(4959,1,7),(3807,1,8),(3190,1,9),(4399,1,10),(5249,1,11),(4570,1,12),(3190,2,2),(6312,2,3),(2231,2,4),(4864,2,5),(4863,2,6),(4236,2,7),(4136,2,8),(4426,2,9),(4558,2,10),(2964,2,11),(4177,2,12),(3496,3,3),(2919,3,4),(4625,3,5),(5445,3,6),(3300,3,7),(4719,3,8),(4518,3,9),(3934,3,10),(3682,3,11),(3705,3,12),(3194,4,4),(3608,4,5),(3381,4,6),(4257,4,7),(3133,4,8),(4241,4,9),(3851,4,10),(5533,4,11),(5518,4,12),(2470,5,5),(4830,5,6),(3766,5,7),(4821,5,8),(4817,5,9),(4116,5,10),(3344,5,11),(3580,5,12),(2929,6,6),(3678,6,7),(4459,6,8),(5392,6,9),(4233,6,10),(2879,6,11),(3700,6,12),(2652,7,7),(4590,7,8),(2967,7,9),(0x573cc,7,10),(5202,7,11),(4391,7,12),(0x6e876,7,34),(0xaa70a,7,45),(3235,8,8),(4931,8,9),(4828,8,10),(3528,8,11),(2167,8,12),(2704,9,9),(3148,9,10),(3378,9,11),(3212,9,12),(2515,10,10),(4668,10,11),(4019,10,12),(0x5f83da,10,35),(0x1e491f,10,45),(3081,11,11),(5655,11,12),(3329,12,12),(0x91f02,13,45),(0xb4bd7,14,35),(59069,14,43),(0x45555,14,44),(10648,14,49),(3022,15,43),(0x7ff5d,16,35),(0x6ce9e,24,36),(2721,24,43),(7374,24,47),(0x3cc66,24,48),(0x40441,24,51),(0x4ceac,24,53),(0x4a0ed,29,45),(0x192731,31,34),(19414,31,43),(0x2ffe8,31,45),(0x82d62,31,48),(0x721e9,31,51),(21989,32,35),(0x33039d,32,36),(0x945f8,32,45),(0x5bab5,32,47),(0x407aa,32,48),(0x198d9,32,51),(0x59c9c,32,53),(0xdba69,33,34),(0x1d146e,34,35),(95265,34,36),(35764,34,43),(0x69341,34,44),(0x4b332,34,50),(0x48e0b9,34,54),(41696,35,39),(11379,35,42),(45046,35,43),(0x8e590,35,47),(0x89b6a,35,48),(0x5f170f,35,53),(0x3e4e6f,36,45),(0x1f83a1,36,49),(0x306066,36,54),(19859,37,43),(513,38,43),(52830,39,49),(3673,42,49),(97321,43,44),(66498,43,47),(3603,43,48),(0x5bd3b,45,45),(0x406eb,45,48),(0x395a0b,45,54),(0xda783,47,48),(0x154019,47,52),(0x2997d2,48,54),(0xaa8f2,49,51),(0xb856f,49,53),(0x26a063,51,54),(0x5b749,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1642,![24,3,24,0,-25,18,-40,37,-26,-4,32,-9,33]),(291,![4,-34,40,32,-27,5,23,-5,5,16,-21,-4,-7]),(39371,![2,0,1,2,2,-2,0,-3,-3,-2,-2,4,4]),(915,![9,-17,23,40,-8,1,2,-20,-4,0,-9,4,5]),(3835,![28,2,3,-9,4,-4,5,6,-40,-7,8,-4,39]),(173,![7,-6,-18,-18,30,7,10,-39,-9,29,-40,-10,-3]),(216,![5,31,-33,-31,35,-22,-30,11,-12,-18,-6,40,23]),(377,![15,15,-22,-40,-15,9,-7,10,30,8,14,-24,-23]),(2556,![10,26,-34,-40,13,-7,-9,4,5,-1,5,-7,4]),(426,![7,2,4,6,-23,13,-26,40,-22,6,40,-15,28])]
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
theorem conclusion : AffineWireTree.Solves t1378 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1378

namespace W113Vega13.C04.N1379
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1379
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1379.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x74a67,0x1000100111200,[.raw 2 0x1fdf57f 32 0x12c0202ac3501963401963201962d062b01263c1c0a1b0a1a32183c0e03db17]⟩,⟨2,57585,0x111011000211,[.raw 2 0x3575ff5 32 0x2ac3501963401963201962d062b01263c1c0a1b0a1a32183c0e03db17012c02]⟩,⟨2,54202,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13402012f02]⟩,⟨2,53512,0x1011010200111,[.raw 2 0x1d77fd5 32 0x37351e341e331e323730012b012a01293c220a1d0a182a160a0f01871b012f02]⟩,⟨2,15839,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020132020b04]⟩,⟨2,20058,0x1110010201111,[.raw 2 0x15f7f55 12 0x13402240223020308013202]⟩,⟨2,36533,0x1110010201110,[.raw 2 0x15f7f57 12 0x1330223020b060132020004]⟩,⟨2,22454,0x1110210001110,[.raw 2 0x15f7f57 10 0x133020b040132020004]⟩,⟨2,18240,0x1110210001111,[.raw 2 0x15f7f55 10 0x1340224020306013202]⟩,⟨2,38738,0x1001102111000,[.raw 2 0x1f5f57f 30 0x7d33643264304b2f642e0227032632220a1c0a180a141e12029319013502]⟩,⟨2,46421,0x1101210000,[.raw 2 0x3f5ddff 12 0x13202013402240223020308]⟩,⟨2,93113,0x110012000111,[.raw 2 0x35f7fd5 30 0x135027d33643264304b2f642e0227032632220a1c0a180a141e12029319]⟩,⟨2,28568,0x1110012000111,[.raw 2 0x15f7fd5 10 0x135020c040132020304]⟩,⟨2,36938,0x101101210001,[.raw 2 0x375ddfd 12 0x132020b0200060133022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1379.length) := [(1876,0,0),(3207,0,1),(2564,0,2),(1910,0,3),(2801,0,4),(1516,0,5),(1541,0,6),(2642,0,7),(3229,0,8),(2210,0,9),(1304,0,10),(2969,0,11),(2350,0,12),(0x35255,0,13),(1166,1,1),(2052,1,2),(2266,1,3),(3214,1,4),(2059,1,5),(2043,1,6),(2469,1,7),(2533,1,8),(2199,1,9),(2123,1,10),(2596,1,11),(2421,1,12),(1171,2,2),(2430,2,3),(2300,2,4),(2444,2,5),(2474,2,6),(2073,2,7),(2181,2,8),(2419,2,9),(2205,2,10),(2788,2,11),(2645,2,12),(1268,3,3),(2016,3,4),(2761,3,5),(2761,3,6),(2383,3,7),(2385,3,8),(2609,3,9),(2671,3,10),(1878,3,11),(2103,3,12),(0x679e2,3,13),(1750,4,4),(2079,4,5),(2079,4,6),(3145,4,7),(2942,4,8),(2076,4,9),(2771,4,10),(936,4,11),(1163,4,12),(0x37db0a,4,36),(0x2d580a,4,47),(0x5da82e,4,51),(1403,5,5),(2764,5,6),(2205,5,7),(1820,5,8),(2467,5,9),(2950,5,10),(2627,5,11),(2909,5,12),(1392,6,6),(2183,6,7),(1797,6,8),(2476,6,9),(2950,6,10),(2605,6,11),(2857,6,12),(1363,7,7),(2521,7,8),(2185,7,9),(2598,7,10),(2395,7,11),(2324,7,12),(0x28cd8,7,13),(75952,7,29),(0xe1e2d,7,45),(0x1bc48,7,46),(1301,8,8),(2125,8,9),(1825,8,10),(3644,8,11),(3217,8,12),(1239,9,9),(2329,9,10),(3152,9,11),(3065,9,12),(1857,10,10),(1311,10,11),(2028,10,12),(0x198314,10,34),(23729,10,43),(0x3a7c7,10,47),(787,11,11),(1329,11,12),(98998,11,43),(629,12,12),(0xd742c,12,35),(0x90feb,13,34),(0x766b2,13,44),(0x48d69,13,46),(0x90bba,13,48),(0x2aca3,13,49),(0x1f080,14,45),(0xb54c7,15,34),(12518,20,34),(0xde257,23,34),(0x27f41,23,45),(0xb9c2a,24,48),(0x8dc67,24,51),(0x106cc7,26,34),(4872,27,45),(0x791cc,28,45),(5159,28,48),(14513,28,53),(0xb2c25,29,34),(62537,29,36),(0x417c4,29,47),(0x38ab0,29,48),(0x2713e,29,53),(0x34e67,32,36),(0x60d59,32,47),(16949,32,48),(0xc5a14,33,34),(29942,34,41),(61850,34,50),(0x137d2b,34,51),(90266,34,53),(0x6d2f5,35,35),(39145,35,39),(732,35,43),(0x2aed5d,35,44),(0x1a492a,35,48),(0x8c539,35,51),(0x1e1766,35,52),(0x14179d,36,50),(0x183c29,36,53),(22017,37,43),(0x86ef1,37,45),(1851,39,43),(55810,42,45),(26214,42,53),(32438,43,52),(0x42d63,44,46),(0x136cae,44,47),(625,45,45),(24179,45,48),(0x49e81,45,52),(0xdd082,45,53),(0xa699f,46,46),(0x46858,46,47),(0xe5e56,47,49),(0x39d03,48,52),(0x13d4b3,48,53),(0x19c156,49,51),(0x365af,50,50),(0x21b2cf,51,53),(0xbb175,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(583,![1,5,-13,0,40,-5,-5,16,-3,-13,23,-21,-12]),(1302,![4,6,6,-11,-21,9,9,4,22,13,-7,-40,-38]),(141,![40,13,-4,-12,12,-20,-20,8,25,-3,-29,14,-2])]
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
theorem conclusion : AffineWireTree.Solves t1379 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1379

namespace W113Vega13.C04.N1381
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1381
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1381.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x27a8e06c0694b12e9d96,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c020a35052d0a23041d020e040d0f0d]⟩,⟨2,0xa50a3413867182bac82,0x1101210000,[.raw 2 0x3f5ddff 12 0x13202013102240223020b08]⟩,⟨2,0x681f909de344d6cf8be,0x101101210001,[.raw 2 0x375ddfd 12 0x132020b0200060133022304]⟩,⟨2,0x3d561644b1bb2af9b2,0x102111000,[.raw 2 0x3fdf57f 27 0x13402012a0329012703261e210a1f1e1a0a160a1201880e02d415]⟩,⟨2,0x16d0b1fd6362e7e81d2,0x2101110000,[.raw 2 0x3fdd5ff 8 0x132020131020b04]⟩,⟨2,0x26afe55aa5d0f736d78,0x1201110000,[.raw 2 0x3f7d5ff 10 0x1320201310224020b06]⟩,⟨2,0x65bedd55fae9404bdfe,0x1011012000111,[.raw 2 0x1d77fd5 21 0x5350534053305310530021d0215060e0f11012f02]⟩,⟨2,0x14dc3487463e04b44ca,0x1111012000111,[.raw 2 0x1577fd5 27 0x12a0329012703261e210a1f1e1a0a160a1201880e02d415013402]⟩,⟨2,0x4c822e4f8d8b13801c4,0x1110210001110,[.raw 2 0x15f7f57 10 0x133020b040132020004]⟩,⟨2,0x79539440ce5afa287a,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102012f02]⟩,⟨2,0x31758550df5d5ed8582,0x1011010200111,[.raw 2 0x1d77fd5 21 0x535053305301422021d02160215040e0f11012f02]⟩,⟨2,0x573e7bbe7fac3aad6c8,0x1111010002111,[.raw 2 0x1577fd5 8 0x131020b04013402]⟩,⟨2,0x3090e1a1e05ae6e674,0x1001002110001,[.raw 2 0x1f7f5fd 23 0x130023233322f192d022b0226141f0a1e0a1b0a0d7d13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1381.length) := [(0x218c73a93988f9cd61e0,7,29),(0x35883c9198872a8bd118,11,18),(0x96e00de0c554e039732,11,43),(0xb2b6666aeea316c6800,13,13),(0x114a0b74fbe946d0460,13,24),(0x5ef0f75bb412f9478cc,13,25),(0x43d716573042b755b8bc,13,34),(0xa5b13d14c613eabed8,13,41),(0x104508006572be6c8c04,13,45),(0x1df81a7c4da554cfb18,13,46),(0x2c1133c4d78ac119c504,13,51),(0xe95b260dacfaef37190,14,14),(0x1327a3406b4527162818,14,18),(0x480ca9a294f30782b736,14,44),(0x89f25a95db4e29bb1c4,14,48),(0x64d2a65badb9962aec2,14,50),(0x527cc2a0c5051d01f58a,14,51),(0x267e2592cc2e9cbb9fec,15,34),(0x5ae01f2b9da1aeb94a6,15,45),(0x171f809ba9e9eb6989fe,15,47),(0x2b80da5a1e6667a70a72,16,49),(0x1db63756e02bad7c25fc,18,35),(0xf264a424c114874702c,18,45),(0x2dc01afaf210bf963a14,18,53),(0x1b4cc1dcd6a2a13f61d4,22,34),(0x7c7e50db96aa5b24888,22,49),(0x139003302e154b82c52,22,51),(0x76571de0aced637b74a,23,45),(0x8554b2868df7140fb02,23,48),(0xfc95946d9d8069b9ade,23,53),(0x1ed43e3a3a8417140cd0,24,35),(0x296755ae59ec1f4ed8,24,43),(0x14f6ca85f2eb2a999652,24,45),(0x1e0bb5862a858174c17e,24,48),(0x2f8fb7154bd33bd4284,24,52),(0xfce08dc2ec764b1612,24,53),(0x1540b99aa5bff199220c,26,34),(0x1519c2f9e77808624a0,27,48),(0x10a340c1288efc66c27c,27,52),(0x2a76de4ae83f1ccd540,28,31),(0x13cf5e4627174446de44,28,34),(0x1eba1e74a46b9810608,28,36),(0x1b95b210fe70667edf8,28,45),(0x63ea6e38bcd28bf677cc,29,36),(0x14c4636a3f40eb39e42,29,37),(0x2b2f3925c665ee220280,29,45),(0x2d080cf062f9570c4a3c,29,52),(0xf80c184deb0c60c2f0c,31,36),(0xa810da0394a25d3db46,31,44),(0x5e582de2f2eb10c02a,31,52),(0x5e0f3b98690f99113ac,32,34),(0x29a38a2f69180fae1110,32,36),(0x48c569e879242df58f4,32,51),(0x37c5993e1fe70c3b7a44,33,34),(0x8362850d92e9629c55c,34,41),(0x3a11dec6994813f6f78,34,43),(0x5f653f79d7a899187490,34,53),(0x7e863c79bb2c0965918a,35,51),(0x1f739243d752e4cda60,37,43),(0xd5a69f3aad64a65cb61,37,53),(0x613cdb2e9596f3bc7e2,38,52),(0x119543da8a447e8477,39,43),(0x345939801bcc94d0444,41,45),(0x15b8f86ee4138c8b03,42,43),(0x228a717bc16e64a31f,42,48),(0x296754572e66008ac9d,42,53),(0x4dca034b609fa7e2bcc,43,44),(0x16968cc6e5f80f8d7cd,43,50),(0x31826063cbc43a44155,43,51),(0x8709241b1dbc1ec096a9,44,44),(0x102172bdd49fe5032a49,44,47),(0x1aa957b11f0a092bce0c,45,51),(0x3124948a007185815360,46,46),(0x616382f25a0db0843b7,47,47),(0x1879b81b8d06f7a9fcea,49,51),(0xad87948bb2e49939d8d,50,50),(0x122906fa30d98afa360d,51,52),(0x136d2f6a856d07708a055,51,53),(0xa54bd35e04d94c5133b,52,53)]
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
theorem conclusion : AffineWireTree.Solves t1381 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1381

namespace W113Vega13.C04.N1382
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1382
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1382.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x13aa6c63bef23af73540,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020135020704]⟩,⟨2,0x370a57aeef4b3b58440,0x2111001000011,[.raw 2 0x357dff5 8 0x13502012c020704]⟩,⟨2,0x781487d1ce5bfae0d70,0x2111011000011,[.raw 2 0x3575ff5 8 0x135020704012c02]⟩,⟨2,0x4e2495b9e09e10a7f20,0x1112010001111,[.raw 2 0x15f7f55 8 0x131020b04013202]⟩,⟨2,0x32ac2c38635291a8450,0x1101210000,[.raw 2 0x3f5ddff 12 0x13202013102240223020b08]⟩,⟨2,0x6c6d8503a171835390,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020132020b04]⟩,⟨2,0x24d6feb67c8da186680,0x1101210001,[.raw 2 0x3f5ddfd 12 0x13202000401330223020b06]⟩,⟨2,0x724a437fbe32ae74d0,0x1110210001110,[.raw 2 0x15f7f57 10 0x133020b040132020004]⟩,⟨2,0x636f5f51426a83e160,0x101101210001,[.raw 2 0x375ddfd 12 0x132020b0200060133022304]⟩,⟨2,0x26f246138e6896fd340,0x2101110000,[.raw 2 0x3fdd5ff 8 0x132020131020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1382.length) := [(0x29a8f580c1c8e0f9caa0,0,18),(0xd3f096c8962ac01900,0,23),(0x12d750e64448dc2f5fa0,0,27),(0x7ccb44e64c2ae6b16e0,0,29),(0x32feea1d9acf23d8ab0,0,42),(0x27a220f25194d15e3370,0,50),(0x5d8a8e3e01eef5399460,0,51),(0x3aab013b1c161782be80,0,53),(0x13fce006b1093cfb7ac80,4,36),(0x46bd0b1e40b25d05d20,4,51),(0x190ed3038e6ac9b11a00,7,22),(0x295a296433d3f59da7c0,7,29),(0xda882cb709929db6e8d0,7,49),(0x956e16a89cdb0f1860b0,7,50),(0xa93a194fee6da7a7170,7,51),(0x35dcbf740542c4301860,7,52),(0xb725e253e489d6192a0,11,47),(0x1451b7d2d203a417e890,11,53),(0x903dfe1e74ce78b7920,13,13),(0x1fac97f4ab5af8c7860,13,25),(0x18a062940024090715c0,13,34),(0x1c0178e5a6681759a848,13,45),(0x9ab5b7b869e385137c0,13,53),(0x1b5b29516f481e4a3a0,14,14),(0xedd400ab1ec1eff2060,14,45),(0x212ab17bf0d3dcdb6a40,15,34),(0x44e0c6ff08402429470,15,45),(0x24a12d43fa81f79ea20,15,51),(0x985e8ecd4991f6d78,17,43),(0x6747dd6668780700d40,18,24),(0xb8a50fa781c60b8936,18,43),(0x28788eeb4ac96826ad8,18,45),(0x52c651ad6ddf315d02,20,43),(0x668db2692ea849545f8,22,45),(0x8a115650bc2b755100,24,24),(0x6222667403a8188f70,24,42),(0x8e07264b939c8a0f8e,24,43),(0xce986b4ac0058ad2c90,24,44),(0x9bbfeab0c720bcabb30,24,49),(0x60c46f2add0343efd70,24,51),(0x3512b17cbd50bdd82750,24,52),(0x498dfd35ddab026b130,24,53),(0x29f63c8e8c9ed499c100,26,34),(0xd55e94ac6734cdf2858,26,45),(0x333c37c00157ae4b00,27,32),(0x48c6bfb71e7fb9a81a,27,43),(0x980f3af1567363ea00,27,50),(0xb5613c82dc1bc159260,27,52),(0x2c81d6f55017637fae0,28,45),(0x2c002e566dc86010da0,29,34),(0xb699c5eba7f26e43160,29,36),(0xb2390ccc106e50ed6a,29,43),(0x216126e11e71c88d8f00,29,52),(0x2e590bacc8070f5ab40,31,32),(0x5a141f95c19229771a0,31,34),(0x7f446b74f491c685c00,32,34),(0x32381240893a472629c0,32,36),(0x1ce335c44d2a968ae0,32,42),(0x386c3417c431852734c0,32,45),(0x2920049458b5c0dbcfd0,32,53),(0x25edbb8e1a648c8cc360,33,34),(0x3e6441aa5b9e8097140,34,41),(0x4c0bb714561f12fb40,35,42),(0x8d50ea08434b7eedbb0,35,51),(0x472c82a4cbab38338750,36,52),(0x8d62b3f1336f96748,38,43),(0xdf38d1e9a1c5aeb03,39,43),(0x285170e290133b8abf,40,43),(0x18397fdbcb3eb5ddc68,41,52),(0x14caf0604ecef40949,42,43),(0x1b21f7afaa9ddaee28,42,49),(0x609d13d1db85670149,43,50),(0x11ae05a5f6bbd875436,43,51),(0x209fdc4502c9363a802,43,53),(0x1089317de8da451c5290,45,48),(0x2dfe8a0ffe8cd15a9394,45,53),(0x1592df94fde936e526c8,46,46),(0x72fb9a79856b2af1e8,47,47),(0x31f0acf63b3e40f66128,48,50),(0x2f47b24dad2d57d7ca78,48,53),(0x3fa1e790c76847e5a80,49,51),(0x1072241db0325911df78,50,50)]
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
theorem conclusion : AffineWireTree.Solves t1382 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1382

namespace W113Vega13.C04.N1385
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1385
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1385.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xaf6ad5,0x111011000211,[.raw 2 0x3575ff5 25 0x32341933192d012b0126141b0a180a160a0d32076415012c02]⟩,⟨2,0xec0e672,0x2111011000011,[.raw 2 0x3575ff5 8 0x135020704012c02]⟩,⟨2,0x1241db1e,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c0232341933192d012b0126141b0a180a160a0d32076415]⟩,⟨2,0x3cb6fc2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020135020704]⟩,⟨2,0x3e33823,0x1110012001111,[.raw 2 0x15f7f55 12 0x134020c0207020308013202]⟩,⟨2,0x6e98224,0x1110210001111,[.raw 2 0x15f7f55 10 0x1310224020b06013202]⟩,⟨2,0x947fc2,0x1112010001111,[.raw 2 0x15f7f55 8 0x131020b04013202]⟩,⟨2,0xa8820aa,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x130021432192d012b3c220a1f041e021d02180a100a0f3c15]⟩,⟨2,0x33d326,0x1001002110001,[.raw 2 0x1f7f5fd 13 0x13002192d012b012632241909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1385.length) := [(58924,0,0),(0x1d64e,0,1),(0x1d70b,0,2),(0x1d414,0,3),(0x1cfce,0,4),(0x1d07c,0,5),(0x1d089,0,6),(0x1cff3,0,7),(0x1d306,0,8),(0x1d170,0,9),(0x1cfb7,0,10),(0x1d0c8,0,11),(0x1cc24,0,12),(59534,1,1),(0x1d027,1,2),(0x1cd3e,1,3),(0x1d306,1,4),(0x1d0ce,1,5),(0x1d0dd,1,6),(0x1d13b,1,7),(0x1cfd0,1,8),(0x1d0a8,1,9),(0x1d1c7,1,10),(0x1d04e,1,11),(0x1d22a,1,12),(59186,2,2),(0x1cf19,2,3),(0x1d422,2,4),(0x1d0fb,2,5),(0x1d0f8,2,6),(0x1d13e,2,7),(0x1cf87,2,8),(0x1d073,2,9),(0x1d140,2,10),(0x1d0dc,2,11),(0x1d3b5,2,12),(58475,3,3),(0x1cfa3,3,4),(0x1d348,3,5),(0x1d331,3,6),(0x1d417,3,7),(0x1d160,3,8),(0x1d2f6,3,9),(0x1d639,3,10),(0x1d157,3,11),(0x1d3c0,3,12),(59380,4,4),(0x1d176,4,5),(0x1d138,4,6),(0x1d17a,4,7),(0x1d1a2,4,8),(0x1d183,4,9),(0x1d1e3,4,10),(0x1d0ce,4,11),(0x1d052,4,12),(0x12062e0d3,4,36),(0x31febb24,4,53),(59642,5,5),(0x1d1ed,5,6),(0x1d1cd,5,7),(0x1d227,5,8),(0x1d1ed,5,9),(0x1d18f,5,10),(0x1d221,5,11),(0x1d1b8,5,12),(59659,6,6),(0x1d1eb,6,7),(0x1d22c,6,8),(0x1d224,6,9),(0x1d1da,6,10),(0x1d25d,6,11),(0x1d1c9,6,12),(59579,7,7),(0x1d287,7,8),(0x1d20a,7,9),(0x1d122,7,10),(0x1d236,7,11),(0x1d107,7,12),(0x149694f9,7,22),(0x1851cbedb,7,34),(0xab7f40fd,7,36),(0x4a949b62,7,46),(0xb7b01d8f,7,52),(0x4c8609dc,7,53),(59442,8,8),(0x1d176,8,9),(0x1d263,8,10),(0x1d25f,8,11),(0x1d56c,8,12),(59631,9,9),(0x1d1a3,9,10),(0x1d248,9,11),(0x1d342,9,12),(59422,10,10),(0x1d291,10,11),(0x1d173,10,12),(0x3400fdd8,10,35),(0xc97bb93a,10,45),(59652,11,11),(0x1d15e,11,12),(0x5355bcc3,11,34),(0x2b3d7092,11,46),(0x53e49aec,11,50),(0x47715574,11,52),(58651,12,12),(0x42909dd,13,22),(0x16c5c299,13,34),(0x16af5d23,13,35),(0x4948a428,13,36),(0x1e947b8c,13,46),(0x3e424b63,15,34),(0x7c7d53b,15,45),(0x4f94236,15,46),(0x173a8eec,16,34),(0x1d8f46bb,19,34),(0x52c67c4,22,29),(0xdf71b52,22,49),(0x1592665f,22,51),(0x1c10f832,23,49),(0xc1de098,24,34),(0xb7c5f2,24,43),(0x389ad84,24,45),(0x12f9c3a0,24,46),(0x100482a2,24,49),(0x240813f,24,52),(0x20feb5cd,25,49),(0x3316ece,26,34),(0x1b46df04,27,45),(0x15a20e,28,43),(0x2b94419,28,45),(0x87aa1bc,29,34),(0x3487f5ac,29,36),(0x53ceb2,29,43),(0xfa5587d,29,47),(0x6e87ba,29,50),(0x7db0301,33,34),(0x9905e6c8,34,36),(0x57fa207,34,43),(0x4c940414,34,47),(0x25e80c0,36,43),(0x337d4c8d,36,46),(0xb753c8c0,36,49),(0x8004e1e7,36,50),(0x5274f794,36,51),(0x5147fbed,36,52),(0x2aeadeba,37,45),(0x8d3d9,38,43),(0x25cca8a,38,45),(0x209d12,39,43),(0x24df57,42,45),(0x16ccc2b,42,52),(0xdcea3e,43,44),(0x4750408,43,49),(0x9c900b,43,50),(0x190f5c6,43,52),(0x3acfc2f,43,53),(0x4e1df33,45,50),(0x1c40f903,45,52),(0x32deea52,45,53),(0x1bd8acb3,46,47),(0x4ec133d8,46,51),(0x60c39ba,46,53),(0xfddc46b,47,49),(0x3e6c277f,47,52),(0x4e0b5232,49,53),(0x52d43110,50,50),(0x58d0cd00,50,51),(0x117d167b,51,52),(0x70451f1f,51,53),(0x7b9ccd61,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3655a71,![3,-2,1,0,-4,1,1,-1,1,1,-4,0,0]),(0x15fb99,![13,7,-10,37,15,-4,-4,-6,-18,-13,-19,8,40]),(0x11dac7,![28,-17,-16,-40,-3,5,5,11,-15,-1,18,0,33])]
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
theorem conclusion : AffineWireTree.Solves t1385 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1385

namespace W113Vega13.C04.N1389
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1389
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1389.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x10f1f571415bb608aebae0,0x1001102111000,[.raw 2 0x1f5f57f 12 0x137012e0125060134020704]⟩,⟨2,0x88688c791ebc00df3dfe80,0x1100100111200,[.raw 2 0x17df57f 14 0x12c020b04013401320131020708]⟩,⟨2,0x3306321509ec4ffd80ef80,0x1102111000,[.raw 2 0x3f5f57f 19 0x2370132012e012d0125020b0134020c020706]⟩,⟨2,0xafc0664b4efef6b64765e,0x100111200,[.raw 2 0x3fdf57f 27 0x13702012a0329012703261e210a1f1e1a0a160a1201880e02d415]⟩,⟨2,0x452d3dfaeed0404acdd45e,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c02193519341933192d012b0126141b0a160a0e0a0d6415]⟩,⟨2,0x2462b6c5a818897ac52ca0,0x100121100,[.raw 2 0x3fdf75f 26 0x137020429012703261e210a1f1e1a0a160a120a0e7e0d02d415]⟩,⟨2,0x151b1c534f65e27d596a9ec,0x1000100121100,[.raw 2 0x1fdf75f 40 0x12c020af83503f43403a9334b3207b62d112b0f29112601962202e81d0a1b01aa1606960d12c71b]⟩,⟨2,0x1057e65be5c66a6f4d70ba2,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1320201350134012d040c08]⟩,⟨2,0xff6d2fb596aa7e1f3c65a0,0x1111011020011,[.raw 2 0x1575ff5 26 0x429012703261e210a1f1e1a0a160a120a0e7e0d02d415013702]⟩,⟨2,0x3e058d3ef19199b34db4,0x1111011000211,[.raw 2 0x1575ff5 27 0x12a0329012703261e210a1f1e1a0a160a1201880e02d415013702]⟩,⟨2,0xcbf3084f64b98a691fc6e6,0x110101021001,[.raw 2 0x35ddf7d 25 0x1380137012d060d2b0729012602ac230a1a78183c0d02c50f]⟩,⟨2,0x24facd4c2458820faad452,0x101101210000,[.raw 2 0x375ddff 12 0x132020b0401310224022306]⟩,⟨2,0x719370c13c9bd8157a5948,0x110110201110,[.raw 2 0x35d7f57 27 0x2835282d012b502206200a1e081d021c081b2010020f7d17013002]⟩,⟨2,0x47408d616de6e29a6fa93a,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x130022835282d012b502206200a1e081d021c081b2010020f7d17]⟩,⟨2,0x2680cecb331b17cd449520,0x110112001110,[.raw 2 0x35d7f57 15 0x19381935192d012b0127190b013002]⟩,⟨2,0x5c7f8bb20037bcb74df9d4,0x110102011001,[.raw 2 0x35dfd7d 17 0x1380137012d061930012b012732071909]⟩,⟨2,0x2d80d77b94c6d35d4d6736,0x1110102010001,[.raw 2 0x15dfdfd 15 0x1380219351930192d012b0127190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1389.length) := [(0x27f5ee7aa83e4857fac9ec,7,41),(0x775ea9ff1ceaa598133c50,13,16),(0x2b3fe3a18e8afc432c6d6bc,13,36),(0x13dc2e81f1958f56b3aea4,13,39),(0xb4e95af02e47d29688234,13,41),(0x9d728d815de0613fdd8030,13,45),(0x3be59895e82dfcfe2baf208,13,46),(0x66e7a7ffb70d34ed5be17c,13,54),(0xc8c2b524042620da8ffb08,14,46),(0xa26e62bcae3460792ae3dc,15,16),(0x11852f85970752e75428adc,15,36),(0x1986f91fe6b650916a918a,15,46),(0x1da372919a85f61897046ce,15,54),(0x863355bd155b15243486c4,16,29),(0x2d275c8140a7986225a48a,16,43),(0x27a330ca70a7aeba94f4e6c,16,45),(0x39502544799435eda5c480,18,49),(0x5327e8a8405593da8ccae58,18,55),(0xf23627c12f4ec03bfbea1a,21,49),(0xf23fc6d772408a0b2c236,23,43),(0x4156aed39f8d6b745331f4,24,24),(0x6f58eea0c8a9737ebd1670,24,25),(0x1d6f8c66f77f733ba81010,24,43),(0x12dfe3c8276da0454a0182a,24,46),(0xd96295a829201daf38904c,24,47),(0x7b92b30c94cdb97a33ce8a,24,48),(0x1933da7a0795f436b5ee4c,24,50),(0x144b909175101a30259918,25,25),(0x18ed8e2f786a93e574922b8,25,34),(0x63befa292ca7d138a9352,25,41),(0x4db30f90a636766e5eef4,25,43),(0xe64421d975c3048bea1f70,25,49),(0x2b4468105a66d628557f70e,25,50),(0x4beecf101d4ed80315068e4,26,34),(0x962555292baf02c58d8844,26,54),(0xfb251da22d244d8b8f808a,28,55),(0x3a258c65cea5ba1865b7914,29,36),(0x41f3aa384fd50826c1bd48e,29,45),(0x48441e777420b65e5a63f4e,29,47),(0x1d25f516f9a8dbdf1bd227c,29,52),(0xb1f9c79c3eb3f60dab5e18,30,34),(0x1d3513c3eed16094a82a454,31,49),(0xec2ca988499310a834b9e,31,56),(0x16e8c268c331fffda99508,32,36),(0x3c7df6e3933658eb48fe4e4,32,55),(0xa8831170bbb5c61034e02c,33,34),(0x81d94b640a10aa8270dee0,33,45),(0xbf4895927a149297368182,34,38),(0xd2769747417bd9880693c4,34,41),(0x325cd64c4e34ee9b8b7a18,34,43),(0x4740875386c2fb44e0c5ea,35,39),(0x6e3b3bc922b1b229017a12a,35,54),(0xf4004127ef169e7e1f7cd4,36,38),(0x9a7f6110bfb115d0fc7ca8,36,41),(0x3fd617c56da93a9937174c,36,43),(0x291ac0e937361edec02da,38,39),(0x76e116301ce218cce2c0e3,38,45),(0x29c1c1b908ed1c21a4dd66,38,50),(0x4d33f55897a22a41391880,38,54),(0xa430e79322bb0df8989d,39,43),(0x3396088d533500ccd22d4b,39,45),(0x2bb2d2fb344acf58d5871d,39,49),(0xa67c1b01924e2d5d1d362,39,52),(0x84aefecc656be464e9fc1e,39,55),(0x7311ff0b9c42d5d98daf04,41,45),(0x74d631be4bd40ac74ea25,41,50),(0x10870d297466fb727c7858,42,49),(0x963fb1d238745cd7d59b26,42,50),(0x6eea7ec7fd95d9ae2ded15,42,52),(0x33fb3c26f1cc4bf5249ce,43,43),(0x35f9c3936dc74956de37de,43,47),(0x83d374a59fcf8dcc416762,43,54),(0x4c43d466dc44ad85a0a386c,46,51),(0x47a7e5854fd5007714d9070,48,54),(0x984dbca4c1b15229a39ebe,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1389 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1389

namespace W113Vega13.C04.N1390
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1390
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1390.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x64c36dbe8b53f15a34,0x100100111200,[.raw 2 0x37df57f 16 0x137020b04013401320131020c02070a]⟩,⟨2,0x8dadd9e0131eaff5ac,0x1100100111200,[.raw 2 0x17df57f 14 0x12c020b04013401320131020708]⟩,⟨2,0x1a773bcbca67ece1518,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1320201350134012d040c08]⟩,⟨2,0x200224704ce9760266,0x1001102111000,[.raw 2 0x1f5f57f 12 0x137012e0125060134020704]⟩,⟨2,0xd67cc40f1ec17b7de6,0x110101010021,[.raw 2 0x35dddfd 21 0x5370534052f1424041d0216040d0f0f0138020c04]⟩,⟨2,0x1670c55a80a14a1d4f0,0x1102101010001,[.raw 2 0x17dddfd 8 0x136020138020a04]⟩,⟨2,0x16a18ed6d3d3f9ff52e,0x1101201010001,[.raw 2 0x177ddfd 10 0x1360201380224020a06]⟩,⟨2,0x20eae32d5cdb0a7f02,0x1112101010001,[.raw 2 0x15dddfd 8 0x136020a04013802]⟩,⟨2,0x31605d11d0dfda1caa,0x111011000211,[.raw 2 0x3575ff5 25 0x193519341933192d012b0126141b0a160a0e0a0d6415012c02]⟩,⟨2,0x20ed3d5e62838850bde,0x100121100,[.raw 2 0x3fdf75f 26 0x137020429012703261e210a1f1e1a0a160a120a0e7e0d02d415]⟩,⟨2,0x150ebe32cdbe764302a,0x1000100121100,[.raw 2 0x1fdf75f 37 0x12c0202933807b63502c53402933303db2d082902265a20028e1d3c1b6e1605b20d0eba19]⟩,⟨2,0x214a7b7cfd87abb2b60,0x200111100,[.raw 2 0x3fff55f 19 0x1370219361931192d012b012919253224320f]⟩,⟨2,0x4282c03a512b144528,0x2101110000,[.raw 2 0x3fdd5ff 8 0x132020131020b04]⟩,⟨2,0x99d1fe1567ae29dc40,0x1110012000111,[.raw 2 0x15f7fd5 19 0x134020c02070602370132012e012d0125020b]⟩,⟨2,0x1d500f3fbd098a44a0,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x1300205380a22021f021e021d0210020f0f0f]⟩,⟨2,0x565247348d2b98b1f6,0x100101112000,[.raw 2 0x37dd5ff 6 0x12f02013102]⟩,⟨2,0xed3517383d76d2efe6,0x1111011200011,[.raw 2 0x1575ff5 26 0x643002932d022a122903c223461546126e105a0e05d513013702]⟩,⟨2,0x1f57407701666cb45e,0x1110110200110,[.raw 2 0x15d7fd7 27 0x32b022a01291925322432221410140f0a0d7d1301370130012d06]⟩,⟨2,0xa1b40db334cb48ce34,0x110012000111,[.raw 2 0x35f7fd5 12 0x1340207040137012e012506]⟩,⟨2,0x7dfe200099a7f23a4e,0x110110201110,[.raw 2 0x35d7f57 19 0x5380a22021f021e021d0210020f0f0f013002]⟩,⟨2,0x25539852b0ac1820e6,0x1010110201110,[.raw 2 0x1dd7f57 12 0x1380224020c020a08013302]⟩,⟨2,0x2e74cd89bbd7e0bf76,0x2010101110,[.raw 2 0x3ff7757 8 0x138020136020a04]⟩,⟨2,0x4577cd903fc62e9f0a,0x12010101110,[.raw 2 0x3df7757 8 0x138020a04013602]⟩,⟨2,0x1f3ea2a06c1b2eb6e0,0x210101110,[.raw 2 0x3ff7757 10 0x1380224040136020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1390.length) := [(0x1f04387678e07e51600,13,16),(0x1139072f8790ad8a514,13,18),(0x176bda0e07de5592024,13,22),(0x1c80ca2c70a1e58c810,13,29),(0x42bc0cbeecc63d4b9e,13,41),(0x505c16986532f3bda1a,13,45),(0x35c1dd1c9568bf6e2ae,13,46),(0x11052a7d9c1514ff298,15,16),(0x9da0ea4396becde824,15,29),(0x515a1c5fcf1a7e60524,15,36),(0xf2fcbbabfd0a2b2d48,18,46),(0x2b6bca10951f5c2563e,18,51),(0x4baf66d353ec03c7b0a,18,54),(0x34af87a67e03832f154,18,55),(0x13771f4eed3ca3fa828,20,50),(0x2926a7015f6cdc8f624,21,34),(0x4b49a3a486a8b7f85b6,21,45),(0x2432cde4897900e6238,21,50),(0xa967d7c9bb2b6b3c70,22,22),(0x133a4e904881d981554,22,35),(0x3ad7852a687117acf8c,22,48),(0x218b32d8749f2dc0e42,23,45),(0x42e63f5d541bb5f70e0,24,48),(0xa9e293fee3440d758,25,29),(0x39cb6d445ae9dafd554,25,34),(0x67bd161a7692747d50,25,49),(0x6b94a8aa42f0f903e,25,50),(0xb3a4814e3fffebd8ec,26,34),(0x18c76750c54ad1c8fb8,26,36),(0x4858c767f6dbca8385c,27,36),(0x26ab7995b5ae117ef1c,27,52),(0xc71dc1bf023f4b46c6,28,45),(0x6a8711b12dcc7d8062,28,47),(0x198c44fcef7a4732008,28,55),(0x7d25a9c25b5bcfd85d2,29,47),(0x15b5b0424c051c027c6,29,52),(0x2925b895fd071ee4f56,30,45),(0x88ed41a0fa2348f55b4,30,55),(0x336f618b4cb116d77a0,31,45),(0xf7fb4ee2ab694a5f8,32,34),(0x225617917d08a153456,32,45),(0x298c51d1d596f51bf90,32,55),(0x68b6bc3f16b0b3b4d94,33,34),(0x783ecfdba8649df6fc4,33,36),(0x51885b057ddc219666c,33,45),(0xa224b6d4a4206114ce,34,38),(0xab9a2492349a090dc2,34,41),(0x2035808842d7c5d592a,36,38),(0x2693dd0412c9c438c3c,36,41),(0x10b0ce23fd85712ac58,36,43),(0x2cd1d68f7796f62ae7,37,38),(0xcbd13a8931bd98ff6,37,43),(0x86303c264a9b4ea550,38,45),(0x1f763e64e3d1f7fdf6,38,49),(0x4eec53360dc9c07bf5,38,50),(0x1b68d58cded395f1af,38,52),(0x86fcd77e469bd04d23,39,49),(0x469250efe96dd880a3,39,50),(0xc8785deec42234a68f,39,52),(0x5fa3a974c6f17f4e86,39,55),(0x76166438ca96ce84cc,39,56),(0xe3a201786d43448b2d,41,45),(0xabdbf68d8b54e1d846,41,50),(0xd303f032f412f1b8f,41,55),(0x7bd2488a3728037ed1,42,52),(0x3394dc49f4afb6fe2e,42,55),(0x479398ac54e573b752f,50,50),(0xa428793504a82e3ef16,52,54)]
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
theorem conclusion : AffineWireTree.Solves t1390 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1390

namespace W113Vega13.C04.N1392
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1392
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1392.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x40e2a37b41a458f65e98edcc4,0x111001020011,[.raw 2 0x357dff5 12 0x138020a0401370135012c06]⟩,⟨2,0x2e3836db6b7e7fd88d5f4fb8,0x1111021000011,[.raw 2 0x157dff5 6 0x13702013502]⟩,⟨2,0x18487f22af8fab23e8894db20,0x101001020011,[.raw 2 0x377dff5 12 0x1380201370135012c020a08]⟩,⟨2,0xdbaadf3038b4b86771dae52a,0x1100100111200,[.raw 2 0x17df57f 16 0x12c020b04013701350134013201310a]⟩,⟨2,0x18ba5dd85254d8aa03ef92902,0x1102110000,[.raw 2 0x3f5f5ff 16 0x132020237013501340131012f012c0c]⟩,⟨2,0x100c89a7351bbcd25d7b5ea0a,0x1101210000,[.raw 2 0x3f5ddff 12 0x13202013102240223020b08]⟩,⟨2,0x7b2d99e04c68d7cb9407f142,0x1111001000211,[.raw 2 0x157dff5 33 0x1938643601963432311930322c012b0427022632220a1d1e16140d01af1b013502]⟩,⟨2,0x6139abeb7223951fdc383b38,0x1001102111000,[.raw 2 0x1f5f57f 21 0x1320131012f012e012c0125020d01370135013406]⟩,⟨2,0x1efa823064eb5123f44fcd0ee,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0x24b57e823b5fff7732a04d232,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c02193519341933192d012b0126141b0a160a0e0a0d6415]⟩,⟨2,0x7febf483c4c850a339ec3d96,0x110001000211,[.raw 2 0x35fdff5 24 0x13402012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xaa572b7bfc751e2dad22a9c,0x1010110121100,[.raw 2 0x1dd775f 12 0x1370135012c020a08013802]⟩,⟨2,0x71cd993a64f9f22ba88d2966,0x2101110000,[.raw 2 0x3fdd5ff 8 0x132020131020b04]⟩,⟨2,0x9f5c8b76246a9f3c9498740a,0x110012000111,[.raw 2 0x35f7fd5 21 0x137013501340601320131012f012e012c0125020d]⟩,⟨2,0xe6fae8e39e4a95fbd6440a2,0x110002000111,[.raw 2 0x35fffd5 10 0x134020135012e012506]⟩,⟨2,0xc8e6d1201c002e4fbfc499e2,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x130022835282d012b502206200a1e081d021c081b2010020f7d17]⟩,⟨2,0x797be6962c094a195765100a,0x1101211000,[.raw 2 0x3f5dd7f 18 0x1320131012f06023701350134012c02220a]⟩,⟨2,0x5167340c729b7ad5f7881af4,0x1110012001111,[.raw 2 0x15f7f55 16 0x237013501340131012f012c0c013202]⟩,⟨2,0x1e3df29ab1d2bae9e083ce772,0x1110210001111,[.raw 2 0x15f7f55 10 0x1310224020b06013202]⟩,⟨2,0xb021f725883167f39030a414,0x110110201110,[.raw 2 0x35d7f57 27 0x2835282d012b502206200a1e081d021c081b2010020f7d17013002]⟩,⟨2,0x5f59cc4d48c06fec3c84fb6,0x1010100121100,[.raw 2 0x1ddf75f 12 0x12c020a0401380137013506]⟩,⟨2,0xa64532f9c12a3644f658cbde,0x1001002011011,[.raw 2 0x1f7fd75 10 0x12e0201350134012506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1392.length) := [(0x220920435b0af7e489d26bb84,10,28),(0x2f10fb06b9000764b00014908,10,29),(0xfdffa1ee47bdd19ac238e042,10,41),(0x2390b4f1b111e5ccbaec25d88,13,36),(0x34ba50d142e43224c81080252,13,46),(0x1ed8390530967f6daf3f07ad0,14,46),(0x1e6172e15f2a46926019b52ac,14,52),(0x7f89df31a58027ebdf112ec4,15,15),(0xeaaef9d44f7f2c80223f18138,15,36),(0x2c746343ab5da338a3eb64bca,15,44),(0x64c1c93cedd39024a3449f922,15,47),(0x740478d9084f2f66610f418ca,16,56),(0x9705ade7682a1da0a256f39a0,18,44),(0x10241a338b8cb7aed2de817f2,18,46),(0xc8dadb977cdd65d8c825a670,19,52),(0x11a10d79cfedbd6cd2a0c416e,20,51),(0x10a9622edc1d6e58aeec35902,20,56),(0x2a5e2e62da0be4e1d1e1507de,21,45),(0x174881ee017918c9100f5e9c0,21,49),(0x22fd9db89ec07499901b41f84,21,55),(0xb3f18773f793a0ee67c8fe38,22,22),(0x475fda2c3ea1f3af58a527e0,22,29),(0x15ccf2442dce45c06115262fa,22,49),(0x21b84cdcb3913822ae3eaca3c,22,56),(0xd55cd0aac8c07567deb35c0c,23,49),(0xa7d172ff6670172a877dc57c,24,53),(0xb1d21d4823760d7b94c516bd2,25,54),(0x23b8d846993c298ca1aaadeee,25,55),(0x1e13e22d9142fc9f68ebf133c,26,36),(0x12bc72d052dbeaacd656d751e,26,49),(0xa05a2b49ac3e9dd91d84e2108,27,36),(0x8f169a4cfb5708fb2598e0,28,28),(0x4991056dbc55e3395b1334b08,28,34),(0xceaf79df0b932d645189e32a,28,45),(0xfb36e529e85b07767a5c9040,28,47),(0x9292a491b3303e1b9c1a77e8,29,29),(0x79c97058463b2d1c9376bf8d4,29,36),(0x1c43e7d91cc347b9d2c47ec04,29,46),(0x88fb2cf848f2a853335e4f02a,29,47),(0xf2cd59f6250f7e377b3ebbdb4,29,52),(0x230536de684d33fd04f87e9f2,31,54),(0x1a4edb129146f9d08fa956860,32,45),(0x2e314634dcafb4e57df9f8a20,33,34),(0x4869f0ce2704d60f3b96bb6b2,33,45),(0x9752e5bc51eb062fde962ef8,33,52),(0x3d8e496806cc02557e77eb9ae,34,41),(0x2240a47127f7b659e97c5298c,34,43),(0x1d74f318b53f63cb5cab4bd6,35,39),(0x50a49aa6aba0f77301c5e312,36,41),(0x13b49eab3362d17fca211312,38,45),(0x1ec911bff3346e55f09a0f7f,38,49),(0x88220ef7da72439f12e1e8a,39,43),(0x67b225ac4d2653c45dfcd3fa,39,45),(0x8e3a2c3d35fc53746d66f8ac,39,49),(0x9478afb1b67f08a1f27d5370,39,50),(0xcb79313b75516fff95d52f8c,39,52),(0x11c75c2c38dfc8634a35d3bba,41,45),(0x3cb7e169722cf1027d50e5c5,41,46),(0x96c225a52342cf47f9305170,41,49),(0xb2392f61a6f7655c2e1896c3,41,52),(0x5cd2dbe42147ee8ad14ed65,42,49),(0xb51d91c8568a0b6f7352179,42,50),(0x921384b6cd5e496b6d5fb633,42,52),(0xc141cf6ed315f2a7daebab96,42,53),(0x1edd5049951917bfd9ac319,43,43),(0x151ec87556b4a084f110447c,43,52),(0x2c5983fd7f8d00b6ca9ec99d,43,54),(0x4fb7ae701f90ae633d95469a,43,55),(0x9493dfef64dcc2406aab291e2,46,56),(0x21c4286166de2a7f5d021f5834,50,50)]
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
theorem conclusion : AffineWireTree.Solves t1392 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1392

namespace W113Vega13.C04.N1393
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1393
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1393.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x4fd3de4ef348f8bea2abe460,0x101201010011,[.raw 2 0x377ddf5 39 0x4f13601af35323201af2f03c22d1c2b032901c82403c22201a01d281914181e1706a01b013802]⟩,⟨2,0x254325021c526e55ba9c5e1a,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c02193519341933192d012b0126141b0a160a0e0a0d6415]⟩,⟨2,0x333e3b2c751295ab3b9aeb06,0x1000100121100,[.raw 2 0x1fdf75f 40 0x12c020af83503f43403a9334b3207b62d112b0f29112601962202e81d0a1b01aa1606960d12c71b]⟩,⟨2,0x469a0d03c6f6de47c323e68,0x1100100111200,[.raw 2 0x17df57f 16 0x12c020b04013701350134013201310a]⟩,⟨2,0x2b908917c2f57d5f8365b4c,0x1010110201100,[.raw 2 0x1dd7f5f 31 0x1380202f7337d2f4b2e642d102b0b29281c281a0a160a131e100a0d03f419]⟩,⟨2,0x11e112b8d0efb1a435387d5e,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0x83e397f59671b3ea189eee,0x101001210011,[.raw 2 0x377ddf5 31 0x2f7337d2f4b2e642d102b0b29281c281a0a160a131e100a0d03f419013802]⟩,⟨2,0x162fd96fad7eb58b7b039fe0,0x1102110000,[.raw 2 0x3f5f5ff 16 0x132020237013501340131012f012c0c]⟩,⟨2,0x3cbec8ec5ae11f867afdd74,0x1102111000,[.raw 2 0x3f5f57f 16 0x1320131012f06023701350134012c08]⟩,⟨2,0xb316bff1a30aac6dbad7098,0x2111011000011,[.raw 2 0x3575ff5 6 0x13702012c02]⟩,⟨2,0xe10007646574b3cf49de230,0x1001102111000,[.raw 2 0x1f5f57f 36 0x7d38193601c832642f02ac2e4b2c012704264b2532221e141e1203db1901370135013406]⟩,⟨2,0x2c91bf42d4e4d2a6c6f0d8e,0x1000102110100,[.raw 2 0x1fdf5df 13 0x1930012b012632241909012d02]⟩,⟨2,0x862eba2cc4a28fb28dd7e1a,0x1110012001111,[.raw 2 0x15f7f55 16 0x237013501340131012f012c0c013202]⟩,⟨2,0x99b97dc934e0db1651039e2,0x1110210001111,[.raw 2 0x15f7f55 10 0x1310224020b06013202]⟩,⟨2,0x136a8973298dfc96e7b3ee6,0x1101201010001,[.raw 2 0x177ddfd 29 0x136022d380f351432052f052e282d022b28243222021d040d140a3219]⟩,⟨2,0xd0f958a59ba78d393fe3bae,0x110110201110,[.raw 2 0x35d7f57 27 0x2835282d012b502206200a1e081d021c081b2010020f7d17013002]⟩,⟨2,0xd2375b46b371b7aa77937c4,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0x147bec8c95f2c270bfb05c50,0x1010010201111,[.raw 2 0x1df7f55 12 0x13102240223060132020b04]⟩,⟨2,0xcd8b3a9a29f111495886b9a,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013002]⟩,⟨2,0x378c9fb28df4859617f05fc,0x1010110001112,[.raw 2 0x1dd7f57 8 0x131022404013302]⟩,⟨2,0x7bf164e99d844d9f6cd1d8a,0x1001002011011,[.raw 2 0x1f7fd75 10 0x12e0201350134012506]⟩,⟨2,0x76c9e077c025566ce43a52c,0x110001000211,[.raw 2 0x35fdff5 24 0x13402012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xacce92db42fe6ab87ddcebc,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x130022835282d012b502206200a1e081d021c081b2010020f7d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1393.length) := [(0x576aab87a1ce82855f51c3a,0,41),(0x1dfda246f105eae67a65cb00,13,46),(0xd6b9dc28cbf408e923301fe,13,49),(0x77e0d3fa2bd0a554f287c58e,13,55),(0x58cac3e82d0cf2a6ec9add7a,14,46),(0x3271d6e98161926ecca298,15,16),(0x8bb24e84731e9e754fb8774c,15,44),(0x848e0f306c12016b6483c02e,15,47),(0x2f926b4f1814aa99af12801c,16,52),(0x71b4e7182b16456e6e8091a,16,53),(0x4ab56ca326d09bab712d7fc,18,43),(0x5a4eb5565c406204763ef21e,18,46),(0x57544e81b7c92cfa9a2e799e,18,51),(0x2def8e7ba04a740acc397daa,18,54),(0x14181c63eca777c28e1b16c0,19,45),(0x3a67898b66df145d4af341da,19,51),(0x6a9f4817fdee3fa4d202e09c,20,51),(0x3f661d12e8df528a5dd8b486,20,53),(0x32f2df244dfd77cf7f6de1c,22,43),(0x11fa153dd5c5cbed1c8b13a0,22,46),(0x470a481266dfafee3e4f7c4c,23,34),(0x41effb5dcc2923c54bcd26c,25,49),(0x40586ecdc259fd905f8cb41c,25,54),(0x1af370a2dea9c432408d6004,25,55),(0x54ce189207045e41682e078,26,34),(0x4569076b6ed57c229a2d0aca,26,46),(0x1d40a91888e6b7bb23efdcb8,27,52),(0x13df58c2b0001d2af14bc646,28,45),(0x9ac7cddf4ac3c4e5d32e2b0,28,46),(0xd489701043cdc4f4b305dc2,28,53),(0x134690176233884c2ca5f2d4,29,29),(0x29502e92c1e490f44977c3d8,29,31),(0x32a8533b3ee9241ce397530,29,33),(0x24a993a0093cdf486b289134,29,40),(0x3b4cbc260b224c4c4cc62100,29,45),(0x2c7d77e35aeafd85fe259082,29,51),(0x2ad21e3ab3186613a7fe2648,29,53),(0x1042fc4816facb2d1d685cf4,31,31),(0x325e4daf78228160c2755fb8,31,36),(0x24c04a19b8e4accb225a6ccc,31,52),(0x24782cbf2436ac5f4d72557e,31,53),(0x6fc62c0795ceb0abf6f915e8,32,54),(0x883c8489a52ac2b8a21276d4,33,34),(0xa9d8f0059af3b1669d64f7a,34,38),(0x2aee3f477d471ad83f7c2f22,34,41),(0x22c70714a7783fda0f5e009e,34,43),(0x7689202eb56218e7dcc0c95,38,45),(0x4f029820b1c25c2a38be56d,38,46),(0x5d2d5b01d330d2cb4cceda3,38,47),(0x23de800786e5370e7f3562c1,38,56),(0x121b75f124111e1581d8d31,39,43),(0xa748e2ab4b4ea9cc063d9d4,39,45),(0x12b175ca247119c4a607599,39,49),(0x6ef2c72aa228b2069f28598,39,52),(0x3890c02977eb323dfc4778e,41,45),(0x2e16fe77e96646e398dd54a,41,49),(0x47327bdfe87e10f4a840841,41,52),(0x22fd6ec9019ff51fd1ba8a,42,43),(0x4203486411bb2a0a6fba4c0,42,51),(0x32ca9f2393cb5c1d4b48dfd,42,52),(0x51a27d4273ad4e73ddd8bfc,42,53),(0x89fc8300c783ab1cdcc1ef,43,43),(0x38362d45d34d82900c580e5,43,45),(0x675142db02df936efe86605,43,50),(0x348adabb419913be8df6696,43,52),(0x1793e97303e3f3812717eafe,43,54),(0x8d8db22828e78a5d73a68c7,43,56),(0x181d5c2947b20a3cb75a2e556,50,50),(0x53e848c97df7af623a9adc6e,51,54)]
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
theorem conclusion : AffineWireTree.Solves t1393 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1393

namespace W113Vega13.C04.N1394
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1394
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1394.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xa4d97f64b7aca030c439a,0x111011020011,[.raw 2 0x3575ff5 33 0x2c53605bc3502c53302de2d102b0129781d01a01c018c1b05bc0d0dbd15012c02]⟩,⟨2,0x20ecd0b8b7a58efd03ac0,0x1001102111000,[.raw 2 0x1f5f57f 19 0x1320131012f012e012c0125020d0134020704]⟩,⟨2,0x154fc73d5513032399a06,0x110012000111,[.raw 2 0x35f7fd5 19 0x13402070401320131012f012e012c0125020d]⟩,⟨2,0x21562748fc7d0385fe1e8,0x1100100111200,[.raw 2 0x17df57f 14 0x12c020b04013401320131020708]⟩,⟨2,0x220af9c09d068870866b2,0x1110012000111,[.raw 2 0x15f7fd5 14 0x134020c02070601320131012f06]⟩,⟨2,0x4a9994d725528bf76e47e,0x1000100111200,[.raw 2 0x1fdf57f 38 0x12c0202ac3601af3503a93403db3301af3102ac2d072b1126039a1b641a01be0e780d0e8819]⟩,⟨2,0x8b619414690e0e1f83412,0x1000100121100,[.raw 2 0x1fdf75f 33 0x12c0202c53605bc3502c53302de2d102b0129781d01a01c018c1b05bc0d0dbd15]⟩,⟨2,0x1fd85fabd3feb2303bb88,0x1101210001,[.raw 2 0x3f5ddfd 12 0x1320200040136020c020b06]⟩,⟨2,0x162e8d535aafa5e6a68da,0x1110111200,[.raw 2 0x3f5757f 40 0x2f73606a03502f73303902d112b0129012601961d01aa1c01a01b0a1a068c180fb7190134020c04]⟩,⟨2,0x956009f427d0818ab2b0,0x1110012001111,[.raw 2 0x15f7f55 12 0x1350134012d040c08013202]⟩,⟨2,0x4c0292172b473a6e36aea,0x1110210001111,[.raw 2 0x15f7f55 10 0x1310224020b06013202]⟩,⟨2,0x941c263ab5764cf1c6662,0x101101210001,[.raw 2 0x375ddfd 27 0x19352d330532012a14240a220c1d041b02180e1250150136020c04]⟩,⟨2,0x13dbfb54ace411932919a,0x1112010001111,[.raw 2 0x15f7f55 8 0x131020b04013202]⟩,⟨2,0x151b2f2419495d437f3e2,0x1110010201110,[.raw 2 0x15f7f57 12 0x136020c020b060132020004]⟩,⟨2,0x7a240d9108562fb0c670,0x1010010201110,[.raw 2 0x1df7f57 27 0x136020c0419352d330532012a14240a220c1d041b02180e125015]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1394.length) := [(0x6942c94c75a66ce95d6cde,11,44),(0x2826fabdf65d7a5830621c,11,46),(0x7d76c1821397e1aa42e36a,11,52),(0xc3920501a2106ac321394,12,13),(0x26f9f4f4144a487ccc1c8,12,43),(0x909f2bab985c25989726c,13,29),(0x3b1d6def35382f98d77144,13,34),(0x4b9263f380327bc54bd8a8,13,36),(0x34c329eac258aa70d50ec,13,37),(0xd8bf32c189f979bf74fa,13,41),(0x2a99916dcd93d3f362f0c,13,45),(0x17322e14cb70fbf995c4b0,13,46),(0xa3e563ae9fd978fb46030,13,49),(0x4e237b51482bb8f7ef00,14,29),(0x4efa3f132846798307592,14,46),(0x2bc8bbf9a8c10a1a23b94,14,48),(0xa0819c479a2b48695d322,14,52),(0x3d541f3123e23d5af48d8,15,36),(0x467ef5939ef21bbf9cf44,15,45),(0xc6a4366845e673ff60528,15,47),(0x3da9e4c59b0d5fc652cfc,16,29),(0x151c67f79bc82899fabdc2,16,54),(0x780c2f50d018a0e7f8f00,18,18),(0x349617ae42c90526ea4e4,18,46),(0xa8a4cad8faaa44264a2a8,18,51),(0x1dbe87311b74d7f143eebc,18,52),(0xfdd2a90813e68a2f99c38,23,45),(0x3286d62406a15556514e,24,39),(0x11e92cc19e3cc2130f6056,24,46),(0x2fa75b175c38859f7fde8,24,49),(0x7f4a9990205ce89e91116,24,52),(0xa0a5bd4b9f0e1464160c,25,29),(0x7e00a6c9b5383c92d9318,25,34),(0x17b2b447250d501d5c93dc,25,49),(0x2bd1586235ca6bff8380,26,29),(0x232fcf4ba488f5022a3cac,27,36),(0x30417bd29cf4a43af8d6,27,52),(0x1958cc036895043df8f4,28,45),(0xc981e76b2c9db66065c30,29,31),(0x197ae37a883ca52b81bc,29,43),(0x982815a0f368c9ef92e6e,29,45),(0x1ea6f6101aabdace08d028,29,47),(0xf4c046e6365d40a2193a8,29,51),(0x9f3d34f3499ebcae210f4,29,52),(0x20403c60f62313be6532e8,29,54),(0x18aa6dcfe70130776a6108,31,36),(0x497622194f395f98e184,31,45),(0x1cc60d5de6f470628cc2a0,34,36),(0x2bb5c8aece618af927840,34,41),(0x11da607c6d4fca4201db8,34,43),(0x6ba4c57d6b072b07dd61dc,34,53),(0x40a314556bfa0c416fb8e0,36,51),(0x2b192252d71d6e78efe61c,36,53),(0x18e7985904326a3b43c533,37,53),(0x1a95483cd2220f02c6b134,37,54),(0x131648ae22aead65bb503,38,45),(0x11e8855a138fec7e1ed77,38,49),(0xf29fcb9b65480d27cf5,39,43),(0xc0a6c6f6502d358b9a93,39,44),(0x479667d2ad1dc5019016,39,46),(0x47bf884bb097a0977e4e,39,50),(0x11ca2baed7656d5e69172,39,52),(0x1a1f5c855c541966d22ae,41,45),(0x8159fce7a410cd050aa,42,43),(0x124da094ee058fa2b89e,43,49),(0x58ad639ad3db0512c28b,43,52),(0x50284383f4e6a4ea787f1c,44,44),(0x41866209195a2ace780da3,44,47),(0x91ded4d3ef06846b20b8,45,45),(0x229b4262159a4cc9008318,45,54),(0x9367634ec7abeee2ed6dd,46,51),(0x6225a3f967a88976b05f6,47,47),(0xc946a6378226bcffec826,48,50),(0x1ab8e47d3b00c1d3b8eee3,49,53),(0x2a4be41a63bddf5900d5e7,49,54),(0x4a3943efdda72fe4f48d78,50,50)]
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
theorem conclusion : AffineWireTree.Solves t1394 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1394

namespace W113Vega13.C04.N1397
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1397
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1397.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x864e6,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020136020b04]⟩,⟨2,24377,0x2011011000011,[.raw 2 0x3d75ff5 8 0x13602012c020b04]⟩,⟨2,38508,0x2111011000011,[.raw 2 0x3575ff5 8 0x136020b04012c02]⟩,⟨2,22717,0x1011012000011,[.raw 2 0x1d77ff5 28 0x1360201c83301c82f4b2c0d2b03263220501f32173211320f048d15]⟩,⟨2,70488,0x1001200111000,[.raw 2 0x1f7f57f 23 0x1350214361933012b3c240c1f0c1b02150a0f020d3c13]⟩,⟨2,39585,0x1011010200111,[.raw 2 0x1d77fd5 24 0x7d36019630062b012901fa223c1b46163c0f02ac11012f02]⟩,⟨2,67470,0x1011012000111,[.raw 2 0x1d77fd5 29 0x553619313230022b04210a200a1f0a1b0e1804150a0f0e0e7819012f02]⟩,⟨2,65988,0x1001002110001,[.raw 2 0x1f7f5fd 13 0x13002192d012b012632241909]⟩,⟨2,0x1ae34,0x110211000111,[.raw 2 0x35f5fd5 23 0x14361933012b3c240c1f0c1b02150a0f020d3c13013502]⟩,⟨2,10617,0x1110210001111,[.raw 2 0x15f7f55 10 0x1310224020b06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1397.length) := [(7991,0,0),(15227,0,1),(15172,0,2),(15766,0,3),(16148,0,4),(15819,0,5),(15820,0,6),(15842,0,7),(15773,0,8),(15780,0,9),(15805,0,10),(15780,0,11),(15739,0,12),(8094,1,1),(16195,1,2),(15811,1,3),(14477,1,4),(15743,1,5),(16040,1,6),(15671,1,7),(15876,1,8),(15959,1,9),(15760,1,10),(16065,1,11),(15820,1,12),(7947,2,2),(15858,2,3),(15292,2,4),(15731,2,5),(15862,2,6),(15942,2,7),(15863,2,8),(15854,2,9),(16033,2,10),(15842,2,11),(15655,2,12),(7827,3,3),(15830,3,4),(15663,3,5),(15590,3,6),(15628,3,7),(15627,3,8),(15636,3,9),(15619,3,10),(15596,3,11),(15655,3,12),(7398,4,4),(16109,4,5),(16164,4,6),(15316,4,7),(15989,4,8),(16152,4,9),(15301,4,10),(16336,4,11),(16289,4,12),(0x8188e4,4,36),(0x3a7a22,4,54),(7828,5,5),(15547,5,6),(15698,5,7),(15608,5,8),(15583,5,9),(15676,5,10),(15543,5,11),(15630,5,12),(7740,6,6),(15691,6,7),(15545,6,8),(15520,6,9),(15709,6,10),(15428,6,11),(15535,6,12),(7739,7,7),(15675,7,8),(15754,7,9),(69191,7,10),(15772,7,11),(15865,7,12),(0x40b230,7,34),(7794,8,8),(15591,8,9),(15660,8,10),(15549,8,11),(15646,8,12),(7752,9,9),(15699,9,10),(15482,9,11),(15549,9,12),(7698,10,10),(15763,10,11),(15828,10,12),(18449,10,46),(7679,11,11),(15475,11,12),(0x8b4cca,11,35),(7773,12,12),(0x94546,13,45),(0x36c58,13,46),(0x384bf,13,47),(53365,14,47),(0x4f3ba,15,34),(2083,16,43),(0x8d110,16,49),(610,17,43),(83644,20,45),(41329,21,45),(0x7e641,22,51),(40616,24,31),(0x2c466,24,34),(11071,24,43),(80840,24,45),(0xc2680,24,53),(0x23b88,24,54),(0x5e699,25,34),(0x56306,25,45),(0x63964,26,34),(8498,27,43),(11650,28,43),(60826,28,47),(0x603b0,29,47),(0x3a8a5,30,34),(0x72ba7,31,31),(2895,31,43),(0x4db36,31,44),(0x3a4ee,31,49),(0x31640,31,50),(0x28ad7,31,51),(0xc89b1,31,53),(0x78702,32,34),(0x34346,32,36),(778,32,43),(0x54b2c,32,45),(0x775c5,32,47),(66190,32,51),(0x5c314,32,53),(0x44fcc,32,54),(0x2011c4,33,34),(0x2957a,33,45),(0x1e24e,33,47),(0x15882e,34,36),(0x642e8,34,46),(0x213bad,34,52),(0x9a8f5,34,54),(0x20b4b2,35,36),(56863,35,42),(0x420363,35,54),(0x1f8e2c,36,44),(0x1af74f,36,49),(0x340e7f,36,50),(47515,38,45),(23225,38,53),(2979,39,43),(95785,39,44),(15689,39,49),(46405,39,51),(9,43,43),(13023,43,51),(15346,43,53),(0xdae42,44,53),(0x5051c,44,54),(0x40388,45,50),(0x89a07,46,46),(0x21c91,47,49),(0x44fc0,47,54),(0x2a057,49,53),(0x1932be,49,54),(54814,51,51),(0x263128,51,53),(0xde873,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(714,![3,-12,9,0,-40,5,9,-15,4,9,-15,14,13]),(53754,![4,1,-1,0,3,-2,-1,-2,-3,-2,-3,4,4])]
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
theorem conclusion : AffineWireTree.Solves t1397 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1397

namespace W113Vega13.C04.N1400
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1400.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x482123dd7a9b517c7b99452,0x1000100121100,[.raw 2 0x1fdf75f 28 0x12c0255381933372d012b3c230220181d0c1b02163a0d280a01aa17]⟩,⟨2,0x2ff58a2cee5fd3afdbb74c4,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c0219381933192d012b02200c1b0216140e020d280a5015]⟩,⟨2,0xeb651e12d3b09377daa73a,0x1002100111000,[.raw 2 0x1fdf57f 25 0x1350219381933192d012b02200c1b0216140e020d280a5015]⟩,⟨2,0x1dcf2777cd091179fb0c434,0x1001200111000,[.raw 2 0x1f7f57f 25 0x1350219381933012b012a6424141f0a1b0a0e0a0d320a6415]⟩,⟨2,0x135d6bfeeed7690dd29f098,0x1101210000,[.raw 2 0x3f5ddff 12 0x13202013102240223020b08]⟩,⟨2,0x2f083dfa80c58a6cef8c0e,0x111011000211,[.raw 2 0x3575ff5 25 0x19381933192d012b02200c1b0216140e020d280a5015012c02]⟩,⟨2,0xb64ffb235cc33a69e0333a,0x100101211000,[.raw 2 0x37ddd7f 31 0x12f02193819324b311930012b012a322401c8221415140e0a0d320a019619]⟩,⟨2,0x6b7afaf592ec9daea7ecbe,0x1111001200011,[.raw 2 0x157dff5 14 0x1370130012d020c020a0a013802]⟩,⟨2,0x1e7846407032b3a5d084aa0,0x1001002110001,[.raw 2 0x1f7f5fd 13 0x13002192d012b012632241909]⟩,⟨2,0x13a023c5ea3cb06d1e80c0,0x100101110002,[.raw 2 0x37dd5ff 8 0x133022404013102]⟩,⟨2,0x3b839a4baea5837b93b460,0x1011010200111,[.raw 2 0x1d77fd5 31 0x193819324b311930012b012a322401c8221415140e0a0d320a019619012f02]⟩,⟨2,0x12978df39d776b937207a1a,0x1001010200111,[.raw 2 0x1f77fd5 14 0x13701310130020708012f020a04]⟩,⟨2,0x9488d0110a388c4c8f9160,0x1001001011021,[.raw 2 0x1f7dd7d 10 0x12e020137020a020706]⟩,⟨2,0x2c56182002bf4eaba7302,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1400.length) := [(0x20a7059fbf29b3e9d88f18,10,32),(0x9b550485766bcba1041f04,10,39),(0xf67dd3df3104bd4680ee8e,10,41),(0x150a427de12951a21c36e94,13,13),(0x13eeb1a3b88417d8b660370,13,16),(0xb98e585a66e334f6e035f88,13,35),(0xed9f2cf0270099b737c3d98,13,36),(0x5ddb8848c3b92e46e800fa2,13,46),(0x1f0d45e1ddd352e89085590,13,48),(0x5642242c02f2393ece73324,13,53),(0xc22712d9f71ada6cf3a4de4,14,35),(0x10db858de4d27aff27d660,14,43),(0xca1437ad8edf06744c4e86,14,48),(0xa6f47dc461f01d5ac468d14,15,35),(0x31de88dfb7ca6eb17382846,15,44),(0x36d0edd62fe774f39e7c0d0,15,46),(0x19705d1b3fc511a80c4b24,15,49),(0x47b8c9b2e288f9be2ed110e,15,53),(0xef91fb06b684c6218f4b6,16,43),(0x4c97fae277f8d075ffb5d6a,16,49),(0x6bc3f0284d7459c7bd25ba0,16,51),(0x3cfb145d99d44370dc0b754,16,56),(0x8ea17c809e7ed9641a3564,17,35),(0x62b020b2dd225d1674233c0,18,35),(0x357d5fa28f52d1ab6987be,18,51),(0x8c313b83e710717a076e20,22,22),(0x15b1e7a1169983382654eac,22,34),(0x442c050f9ac8eb628a09f8,22,43),(0x64de3f03e47e96a686afc6,22,44),(0x3b2c3cf9402dbb404e2c6aa,22,48),(0x3252976bee80fc81ec76af4,22,49),(0x15805513b47018b4df16e0,23,43),(0xfe4b77ad6b198e2523551c,23,56),(0x3749c648970dcc0588f3028,24,35),(0x9e5ed4f03fed4562bd7530,25,49),(0x10ac7ec4e93f0ac4f38030e,25,56),(0x374c50b9156704642df92c8,26,34),(0x914cae37e5c334edf861908,26,36),(0x269723d015b88604fdbb0c8,26,46),(0x21d4ca7241732a68cbe8a26,26,48),(0xfc62401436bdf1d04340e54,26,53),(0xea792884d62e1182b3371d8,28,36),(0x103fc5440bc3c453ad48d08,29,34),(0xbf57b776ab4ecb19ba1fdb8,29,36),(0x9b7a0075b8ac3254a55f3ee,29,45),(0x14cb505f8f1367b9fc2d1c2,29,50),(0xa79485bf9bd8829918a8dc,31,31),(0xe08ca2bb117d7a2233be2,31,43),(0x10e8fe0d062d732b9f61280,31,45),(0xd9cab6281daa7d4999e73d2,31,56),(0x6fb0dfaf5bf4c4ea4df8e06,32,44),(0xab8141715dfbd4d619138a,32,49),(0x6309fc6210ba2a52a18ef3a,32,53),(0x2e276bcddbdcb625414d440,33,35),(0x1a14c261ae741a3e7fa36e,33,48),(0x177522f5f615ce63e2055da,34,41),(0x72dd4e4fe42fc9d3986a58,35,38),(0xd9c85342a7fbdeae59dd0,35,42),(0x55143539eda81246572bfc,36,38),(0x1f7c53f8d48ed114b79401e,36,43),(0x5b2d3a104c09b2b5efdc89,38,47),(0x40593ed2ed1c168ce19db5,38,53),(0x5c455b8472e32da8d23dd,39,43),(0x5ece0d5ced0d222e64628e,39,45),(0x8d5b75cf51db3e9db352ef,41,45),(0xc49c589d8a763b6a575b0e,41,56),(0x9f028847df0970cb0d6411,42,51),(0x7052bc4b8fbcb48b8be37a,43,44),(0x540dc6c4df2b8859c699ac,43,48),(0x723e1e721e9454e5ddafe4,43,55),(0x2fabd1aac182fce5e87974a,45,47),(0x5be8cb71a7130f5233f3e37,46,46),(0xdb835ecda1ed8f7c18cb2f7,46,51),(0xe1d8c9220f403bfd8faef1,48,48),(0x11113c0865940327bc80b44c,50,50),(0x4a0b96129eba04a1fce354a,51,53),(0x4c0c3487d185f2d79322fa,53,56),(0x525f2bac435721b2503942,55,56)]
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
theorem conclusion : AffineWireTree.Solves t1400 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1400

namespace W113Vega13.C04.N1401
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1401
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1401.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x31605f55651e48bc,0x200100111100,[.raw 2 0x3fdf55f 8 0x136020138020704]⟩,⟨2,0x1a91d93c72a746dcc,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020138020704]⟩,⟨2,0x62dd2e2f2c232004,0x1211011000011,[.raw 2 0x1d75ff5 8 0x138020704013602]⟩,⟨2,0x1ebdd870a10b2054,0x2111011000011,[.raw 2 0x3575ff5 8 0x138020704012c02]⟩,⟨2,0x306ad4484d39c596,0x1110210001111,[.raw 2 0x15f7f55 10 0x1310224020b06013202]⟩,⟨2,0x19bdf29579c80a98,0x110211000111,[.raw 2 0x35f5fd5 27 0x1933012b64240c1f0c1b0215020f080e020d280a28075017013502]⟩,⟨2,0x5d8448172352a8b0,0x1001200111000,[.raw 2 0x1f7f57f 27 0x135021933012b64240c1f0c1b0215020f080e020d280a28075017]⟩,⟨2,0x51363fb56db4378,0x1001002110001,[.raw 2 0x1f7f5fd 13 0x13002192d012b012632241909]⟩,⟨2,0x2a83ab7d6ff9e7c6,0x1112010001111,[.raw 2 0x15f7f55 8 0x131020b04013202]⟩,⟨2,0x31b0d4997c586688,0x100101211000,[.raw 2 0x37ddd7f 32 0x12f02143232311930012b322401a022021b02180e15120e020d320a28076e1b]⟩,⟨2,0x3d6f19bdff6f7dd8,0x110101211000,[.raw 2 0x35ddd7f 14 0x12f020a04013701310130020708]⟩,⟨2,0x375bdb3614c243e4,0x1001010200111,[.raw 2 0x1f77fd5 14 0x13701310130020708012f020a04]⟩,⟨2,0x47b0d758f110ec48,0x1001001011021,[.raw 2 0x1f7dd7d 10 0x12e020137020a020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1401.length) := [(0x99bd086518fbb6c,0,52),(0x174ec45a8518bcbe8,7,25),(0x4a05d2578cd554bc4,7,34),(0x4debc5cf203b20a4,7,43),(0x4b715aad24c0b98a8,10,10),(0x31234dedc12e8f794,13,45),(0x19031da567341a804,13,46),(0x6b9014f68b896420,13,48),(0x137ff1a007c18efec,13,53),(0x23f2d5be4a49a7330,14,35),(0x7420a96d68c5070,14,43),(0x21d25b89c83eef6c0,15,34),(0x11ab6219e2dc093d8,15,35),(0x489132bc44c98aff8,15,36),(0x27264c8bedfb60ff4,15,45),(0x206543dc986121ee,15,53),(0x5636d8a51d8f80e,20,50),(0x4d2c2fffd6f043f0,22,22),(0xb58691a890fc3210,22,31),(0x172dd244a8ccb635c,22,49),(0xaf8cc96d51ca94e0,22,50),(0x18948597fdee37878,22,54),(0xd8c32203ecbf6888,23,34),(0xf795addb5b56ee0c,23,49),(0xf40a44d2975017b8,24,36),(0x1070d50dc8285e52a,24,53),(0x534ad4cc6b14ccd08,25,34),(0x3b7fe982551d01ec,25,49),(0x510b33551288f79e8,26,36),(0xf0fbf4966fcc4a10,27,35),(0x1730c8e4a384b70a8,29,34),(0x13243211d570c8ff8,29,35),(0x341732e99ff48ab78,29,36),(0x6b0973be03dbeba8,31,31),(0x5db41b0423fbe10,31,35),(0x889f40976540283c,31,44),(0x2b96624b51fdd6baa,31,50),(0x306ef3267e18114,31,54),(0x1862b8c95553c0364,31,55),(0x2545f1182896a60f8,32,47),(0x52046c656e6aad88,32,53),(0x32ce9dc286ac77800,33,36),(0x14f842a32b1a2dbe4,33,45),(0x12ea66163ebbf6d6,33,53),(0x3194d77e36dd0a7aa,34,50),(0x1a5e360829c154df2,34,52),(0xc2f5f4a1f640128,35,38),(0x4b1878740ab1a9bf8,35,56),(0x2550be35403b31bac,36,50),(0x1a35e5b5cc40860cc,36,51),(0x43ca71c8f6cc970e8,36,54),(0x4f89027558305e4b,37,50),(0x1626f7bdb5fb99ff,38,53),(0x38bc29eb5506e0,39,43),(0x18bc72bd432f8e36,39,49),(0x243199c2db99ac5e,43,45),(0x2049dea7e71a0ce4,43,52),(0x23ed5e7a699de48e,43,55),(0x40c7dc337d2b2b3c,43,56),(0x3baeb955820129352,44,55),(0x2fc53a6f580b58820,45,51),(0x2e441594013065f48,45,54),(0x103f5514218ffbda6,46,46),(0x3822e39f4506b51de,46,48),(0x3e46e253afe33ee1a,46,52),(0x1594fe7581f19277a,47,49),(0x647052f9b6647616,47,54),(0x2d93106234ad28086,48,52),(0x40cb19c4bdb011abe,48,55),(0x449dc213e5196098,48,56),(0x2fa02717fe5f0066f,49,53),(0x43630b762d1b05c9c,49,55),(0x5e18ccf52f71d7e31,50,50),(0x28eb1da83bdd87517,50,55),(0x7227eced3febb60e,51,53),(0x1f7abc6572349dc3a,51,56),(0x680604b0177f41a05,53,54),(0x4c0251b918791b5a4,54,55),(0x397b8d123261cc578,54,56)]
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
theorem conclusion : AffineWireTree.Solves t1401 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1401

namespace W113Vega13.C04.N1402
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1402
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1402.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5ed09cc51a6028dd73480,0x100100111200,[.raw 2 0x37df57f 11 0x136021937012b012a1907]⟩,⟨2,0x964a43b55172622078b20,0x100100121100,[.raw 2 0x37df75f 11 0x136021937012b01291907]⟩,⟨2,0x5add684ca455d93755710,0x1001200111000,[.raw 2 0x1f7f57f 27 0x135021933012b64240c1f0c1b0215020f080e020d280a28075017]⟩,⟨2,0x4429c4395332728b3f680,0x1000100211100,[.raw 2 0x1fdfd5f 21 0x12c020f32142d1e241e231e22021b060e020d1911]⟩,⟨2,0x1251daeebe373e4974590,0x1001100211000,[.raw 2 0x1f5fd7f 30 0x135021933012b642401a0230c1f0c1b0215020f080e020d280a28075019]⟩,⟨2,0x379c24b622aba12367840,0x1101210000,[.raw 2 0x3f5ddff 12 0x13202013102240223020b08]⟩,⟨2,0x86362be91b6b73eea180,0x1110010201111,[.raw 2 0x15f7f55 12 0x13102240223020b08013202]⟩,⟨2,0x2da605b238b89069dd600,0x1201110000,[.raw 2 0x3f7d5ff 10 0x1320201310224020b06]⟩,⟨2,0x38dee58459a5057ac9040,0x1001002110001,[.raw 2 0x1f7f5fd 13 0x13002192d012b012632241909]⟩,⟨2,0x7ef7ccad2f07246412c0,0x1001001210001,[.raw 2 0x1f7ddfd 33 0x1300205360a343732462d032b01aa221c1f0c1e041d021b02141a101e0f01af1b]⟩,⟨2,0x7f5dcc02d0b33d91ab00,0x1001000110120,[.raw 2 0x1f7f5df 27 0x4b3519333230082b0129022632220a160a0f140d7d15012d022404]⟩,⟨2,0x234c6615be86836e33a0,0x111011200011,[.raw 2 0x3575ff5 21 0xf32142d1e241e231e22021b060e020d1911012c02]⟩,⟨2,0x9412d6c2770c0b9f9ba0,0x1110210001111,[.raw 2 0x15f7f55 10 0x1310224020b06013202]⟩,⟨2,0x5a942ea2033ebe9e3c60,0x111011002011,[.raw 2 0x3575ff5 6 0x12d02012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1402.length) := [(0x362c5201c2ed8bbabd680,13,13),(0xcef2cbe35aaf0cc11740,13,29),(0x3436153b29f55dc297780,13,45),(0x1c111b60931bb8535d3f00,13,53),(0x20840a77f831af3355900,14,14),(0x12965e03413295deb78940,14,51),(0x96a62f76fba2c8d3532f0,14,53),(0x1a3964d27b455123e99c0,15,31),(0x5e7a1f43e94e850181160,15,45),(0xdbe09136a91224ce09690,15,53),(0x24673d94e360eca7c5c70,15,54),(0x893bb5811f5150e7aa42,16,43),(0x1e8f1812fcb8eb1b59670,16,53),(0x827b6aec831c1c2479510,16,54),(0x944da6b990a0ae4e8a000,16,55),(0x70e79b0deb869309b16b0,17,53),(0x73af17a487f4a66fa110,18,43),(0x78ba97b85fb9d4cba52c0,18,55),(0x440c17852b615b384ee,19,43),(0x7977aaa80fa776baad6c0,22,22),(0xa74175f954e82fde7c80,22,35),(0x110786e664afd7e187a160,22,44),(0x11a599fa2e789368bdefa0,22,50),(0x89caca39134aec451ed60,22,55),(0x101e60c7c241e59303b00,23,54),(0x11103ff85ceade0fc1c1c0,24,34),(0x432267eaac354bba0f740,24,35),(0x56383dcd61ed26ba86be0,24,45),(0x993132ef43efb857622c0,24,47),(0xfbb6daea8a57038a52c0,24,51),(0xbff7a72e11a07488ec810,24,54),(0x15114d13f66675cf415040,25,36),(0x146f69bcf9203c5eba410,25,53),(0x230139157feb753c94d60,25,55),(0x576e3d7eb9a84b9275f00,26,34),(0x10ce6c21c350184f49100,26,36),(0x4ff0cac394ac8a209d2,26,43),(0x8e0c22b99f53471277c00,26,47),(0x32ce4c87d6a5f9f94b830,26,53),(0x52e4e5797c28fe68bcd20,29,45),(0x171ce644198cd5e13a99c0,29,47),(0xfbb6daea8a57038a52c0,29,51),(0x15a022cf721f41022d7e,30,43),(0x909ae71707b2e4eb1d6a0,30,50),(0x7579294fa1aa166105340,31,31),(0xc88211e32ebbac376280,31,32),(0xae93eb4a8fe0b75dfac0,31,50),(0x68214bcc6cd7d09467430,31,54),(0x8abfc82c136459b382be0,31,55),(0x41e46b98e7548b8c93840,32,36),(0x1a63e127b410b41cbcf180,33,34),(0x98dd31d2a412c1ae99ec0,33,36),(0xe210bf96a8bf82b5e1c50,33,54),(0x8e35a2ecdd4edfe2c5020,34,41),(0x21a0ebaf2bb2604df486,34,43),(0x17ff8f5a73977a87e45df0,35,53),(0x5e0647125130fec43e0a0,36,41),(0x1768b72f91fda2efb1d,39,43),(0x24e91b2986106044970d,40,43),(0x2700cc987cf86fbe33ea,41,43),(0x2eacd3e2cc04d42965a80,41,45),(0x227adafd9f44e8ea7990,41,47),(0x4b4dacf757e9c8329fa0,41,54),(0x467c15c13cf41d2020730,41,55),(0x25ca486afdd0ae98908,42,43),(0x6773516bfb99f174df50,42,50),(0x2c4f128f727fb4c7e1da8,43,45),(0x2b845540a3d75f98a263,43,52),(0x2f2a46d268d40948556d,43,54),(0x1194ea47c6159a77905cc0,44,47),(0x2636268d124412ceafe320,45,55),(0x3361d176fce940993e790,46,46),(0x77000bd7e052823cf040,46,48),(0x285fc5b2d1cf2bb121290,46,51),(0x321d468dc22c160be6c0c0,47,55),(0x30367b4ab6c99fb7ed3290,48,53),(0x2eaae41afafcdb31bedac0,50,50)]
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
theorem conclusion : AffineWireTree.Solves t1402 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1402

namespace W113Vega13.C04.N1404
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1404
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1404.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1c5b013ee4b0dd8,0x111001020011,[.raw 2 0x357dff5 12 0x136020a0401350134012c06]⟩,⟨2,0xa448b545b21150e,0x1000100111200,[.raw 2 0x1fdf57f 24 0x12c02323532331931192d022b02261e1b0a160a0d019613]⟩,⟨2,0xd0c89728f9a6f24,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c02013601350134020a08]⟩,⟨2,0x849109172daf628,0x101001010021,[.raw 2 0x377ddfd 19 0x1360219341931012b012764243223320a320f]⟩,⟨2,0x92f71ba1e4efed0,0x101001020011,[.raw 2 0x377dff5 12 0x1360201350134012c020a08]⟩,⟨2,0x22a697cdba06494,0x1112010001111,[.raw 2 0x15f7f55 8 0x131020b04013202]⟩,⟨2,0x1e193df50490f6a,0x1001102111000,[.raw 2 0x1f5f57f 17 0x1320131012f012e012c0125020d013502]⟩,⟨2,0x5d11dd8f05647cc,0x1101210000,[.raw 2 0x3f5ddff 14 0x1320201350131012f0222020c0a]⟩,⟨2,0x603cbf379f45d02,0x110012000111,[.raw 2 0x35f7fd5 17 0x1350201320131012f012e012c0125020d]⟩,⟨2,0x22a697cdba06494,0x1110012000111,[.raw 2 0x15f7fd5 12 0x135020c0401320131012f06]⟩,⟨2,0x325191a6931dfc,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x132020c0401350131012f06]⟩,⟨2,0x3e4c73f7d7b900a,0x1102111000,[.raw 2 0x3f5f57f 12 0x1320131012f060135020c04]⟩,⟨2,0xdeeafd9cf17642,0x110110201110,[.raw 2 0x35d7f57 25 0x1432192d012b3c220a1f041e021d02180a100a0f3c15013002]⟩,⟨2,0x306357480dbbf5e,0x1011010200111,[.raw 2 0x1d77fd5 31 0x1935323264311930012b012a322401c82214150a0f0a0e0a0d019619012f02]⟩,⟨2,0x292eed55801eff8,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x130021432192d012b3c220a1f041e021d02180a100a0f3c15]⟩,⟨2,0x3f6d0f7ac6e5702,0x1011010201110,[.raw 2 0x1d77f57 19 0x19341931012b01273223320a320d0133022404]⟩,⟨2,0x1a4f7b1664431c,0x110012001111,[.raw 2 0x35f7f55 12 0x1350131012f060132020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1404.length) := [(0x8dc7063a7774538,10,28),(0x10ad9a8a9fd5318,11,35),(0x3079931f001f642,11,43),(0x63a5e96980b4276,11,46),(0x16c3c59acfcab2e6,12,46),(0x1921ee91254c614,13,13),(0x1ce0ec1f69acd5ec,13,36),(0xe10378bcd19577c,13,54),(0x2f5bbdf79cb8ec,14,43),(0x222dc9783c994ee0,14,48),(0x4962111154fd670,15,15),(0x515a2be654410e8,15,34),(0x8f90f2d5a19b872,15,47),(0x54f796a4e1ee09e4,18,35),(0xc1207b6a4801788,18,36),(0x45c5dc03dcc4,18,43),(0x1660f6b9f24b4a6e,18,44),(0xa56e844bb91bd44,18,47),(0x389f4e6625e787c,18,53),(0xd1f92892790cae4,20,45),(0x7bf5089cfe8219e,20,49),(0x4337c733741f8b2,21,49),(0xa6829269d10417c,22,34),(0xca76adb1fb6984c,22,49),(0xf6012fa9cd7b4c8,23,36),(0x4c44146668f71d4,23,49),(0x46e3831d3bba29c,23,52),(0x14befee9db433f7c,24,34),(0x4145cb80c017d5fc,24,36),(0x6a45302509140d8,24,48),(0x79b9d2a34228cd0,24,49),(0x1148c021fb946ccc,25,49),(0x9101132f6583a24,26,34),(0x52908a763fc80168,27,36),(0xa50ed1d3b53657e,27,45),(0x2d48fff9753cc438,28,36),(0xeb682eb725c0e90,28,45),(0x29fbebe99e7d9224,29,34),(0xe340f2e68bebb98,29,35),(0x12a1f1ebb590baa4,29,36),(0x17b50f046812f7da,29,45),(0x8dc7063a7774538,29,46),(0x8debc1250cafe26,29,47),(0xfd5b7d93479d132,29,48),(0xa6dbe0106a6e43c,31,34),(0xcb0c766c0936998,31,36),(0x1e2b2d671308b74,31,45),(0xf2cbddfafb69ee,32,44),(0x154d73f626891e6a,32,49),(0x1e56a52e563637f8,34,34),(0x4770652915579b2,34,41),(0x3dc1a73f9e4d632,34,43),(0x15a41981c0bdb82e,34,52),(0x1602a98ba1179442,35,37),(0x23e737af5d5d6e8,36,45),(0x435701fc3378c744,36,51),(0x574c5d2e8b89f30e,36,54),(0x287486f16f2d9905,37,45),(0xb212a3508409d34,37,48),(0x1ef19ec66d1f0eef,37,53),(0x1969c636c83d584,38,44),(0x25f5e9c2306bc8,39,43),(0x938f1e169e4f38,41,45),(0x209fa7a9d64e29,41,49),(0x1db968e08e489b,42,43),(0x8aaaa68d8b5e43,42,45),(0xd7493aa9b14c845,44,44),(0x2ce7d473cee6a0f2,44,47),(0x154de10364305583,45,50),(0x4786d6338bf6da2a,45,52),(0x4b13326f24535e66,46,54),(0x6992428c719d1bbf,48,52),(0x322b49453ee6a12,49,50),(0x67596a645e1dea64,50,50),(0x6ad867d719953f8,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t1404 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1404

namespace W113Vega13.C04.N1405
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1405
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1405.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x66815,0x1000100111200,[.raw 2 0x1fdf57f 24 0x12c02323532331931192d022b02261e1b0a160a0d019613]⟩,⟨2,29081,0x111011000211,[.raw 2 0x3575ff5 24 0x323532331931192d022b02261e1b0a160a0d019613012c02]⟩,⟨2,59478,0x1010110201100,[.raw 2 0x1dd7f5f 34 0x1360206873301c82f01af2e01c82d202b16295a1c501a0a190a1350100a0d07e819]⟩,⟨2,15347,0x1110012001111,[.raw 2 0x15f7f55 12 0x1360135012e020b08013202]⟩,⟨2,7798,0x110012000111,[.raw 2 0x35f7fd5 35 0x1350201c8364b3401fa3232304b2f02de2e7d2c022908270526141d0a1c3212058a1b]⟩,⟨2,0x19143,0x1001102111000,[.raw 2 0x1f5f57f 35 0x1c8364b3401fa3232304b2f02de2e7d2c022908270526141d0a1c3212058a1b013502]⟩,⟨2,0x27650,0x101001210011,[.raw 2 0x377ddf5 34 0x6873301c82f01af2e01c82d202b16295a1c501a0a190a1350100a0d07e819013602]⟩,⟨2,35029,0x1110010201111,[.raw 2 0x15f7f55 14 0x1350131012f0222020c0a013202]⟩,⟨2,34031,0x1110210001111,[.raw 2 0x15f7f55 10 0x1310224020b06013202]⟩,⟨2,10774,0x1011012000111,[.raw 2 0x1d77fd5 27 0x3236323232312d30022b0221121f02170215160e140d6917012f02]⟩,⟨2,52337,0x1011010200111,[.raw 2 0x1d77fd5 25 0x193619351930012b012a32220a1d0a1814160a0d4b15012f02]⟩,⟨2,65516,0x110110201110,[.raw 2 0x35d7f57 25 0x1432192d012b3c220a1f041e021d02180a100a0f3c15013002]⟩,⟨2,6666,0x110112100100,[.raw 2 0x35d77df 12 0x13601350132020b08012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1405.length) := [(10657,0,0),(20901,0,1),(21094,0,2),(21322,0,3),(21255,0,4),(21671,0,5),(21704,0,6),(21938,0,7),(21484,0,8),(21750,0,9),(21399,0,10),(21380,0,11),(21212,0,12),(20765,0,29),(0x4b319d,0,34),(0x964f7,0,46),(10774,1,1),(21520,1,2),(21798,1,3),(21242,1,4),(21527,1,5),(21500,1,6),(21564,1,7),(21276,1,8),(21481,1,9),(21430,1,10),(21565,1,11),(21654,1,12),(10732,2,2),(21818,2,3),(21305,2,4),(21417,2,5),(21403,2,6),(21416,2,7),(21587,2,8),(21599,2,9),(21570,2,10),(21437,2,11),(21519,2,12),(10916,3,3),(21593,3,4),(21246,3,5),(21243,3,6),(20890,3,7),(21298,3,8),(21019,3,9),(21584,3,10),(21533,3,11),(21539,3,12),(10712,4,4),(21566,4,5),(21531,4,6),(21559,4,7),(21261,4,8),(21353,4,9),(21446,4,10),(21555,4,11),(21565,4,12),(10702,5,5),(21393,5,6),(21349,5,7),(21344,5,8),(21274,5,9),(21373,5,10),(21515,5,11),(21542,5,12),(10706,6,6),(21367,6,7),(21329,6,8),(21304,6,9),(21402,6,10),(21511,6,11),(21540,6,12),(10728,7,7),(21393,7,8),(21375,7,9),(21298,7,10),(21399,7,11),(21411,7,12),(0x4c0bb,7,34),(0x198ad3,7,46),(11095,8,8),(21968,8,9),(21561,8,10),(20734,8,11),(20512,8,12),(10905,9,9),(21422,9,10),(20872,9,11),(20775,9,12),(10772,10,10),(21373,10,11),(21244,10,12),(0x140ca1,10,36),(0x2b2342,10,49),(0xaab7c,10,52),(11011,11,11),(22069,11,12),(0x31f342,11,34),(0x2b956,11,35),(0x247087,11,45),(0x315802,11,46),(11077,12,12),(10765,12,43),(0xa23ed,13,34),(0x44b2b,13,44),(0x50b49,13,49),(0x66616,15,34),(0xc049e,15,36),(0x24239,15,44),(0x7e780,15,47),(8704,16,43),(0x39ef8,16,44),(0x33928,16,49),(0x2f3b9,18,35),(11551,18,43),(0x6b82d,18,51),(0x6fb45,18,53),(814,20,43),(0x99b33,24,34),(0x4e970,27,45),(47241,29,31),(0xbe4f7,29,34),(0xea465,29,36),(1824,29,43),(24682,29,44),(0xdf352,29,47),(89774,29,49),(0x26ebf,29,54),(77219,34,43),(0xf3b25,34,45),(0x72a1d,34,49),(0x1552a0,34,51),(0x112493,34,52),(0x31f84,36,43),(0x86a7c,36,44),(0x473a84,36,45),(0x62c75,36,47),(0x3d526d,36,51),(2971,39,43),(32249,39,45),(0x1916a,39,51),(234,39,53),(2583,42,43),(50697,42,45),(3144,43,45),(12939,43,46),(24249,43,49),(13616,43,52),(0xb72bf,44,44),(0x12da9f,44,47),(0x23a65,45,45),(35691,45,49),(0x587d2,45,54),(0x106439,46,46),(0x986e8,46,49),(0x174cb9,46,51),(0x17e926,46,52),(0xbf579,47,49),(0x160d2a,47,52),(0x1a3d4,47,54),(0xa3472,48,52),(0x26d7f,50,50),(0x52391,50,51),(0x26d345,52,54),(0x112bf2,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(572,![40,0,-17,-21,18,-6,-6,-7,10,-2,0,4,11]),(1438,![10,-8,1,-13,-7,-5,-5,1,40,30,5,-33,-40]),(1602,![28,5,-10,-40,4,1,1,13,-7,0,-16,3,6])]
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
theorem conclusion : AffineWireTree.Solves t1405 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1405

namespace W113Vega13.C04.N1409
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1409
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1409.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x9f611,0x1001200111000,[.raw 2 0x1f7f57f 23 0x1320219341931012b01293224141f141b0a0e32006413]⟩,⟨2,18480,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x1320232344b31022b022a01fa233222321f141b0a15140d640001af17]⟩,⟨2,0x34293,0x1000100211100,[.raw 2 0x1fdfd5f 17 0x12c020f31142d1e22021b0615020d190d]⟩,⟨2,0x1bbf0,0x1000102110100,[.raw 2 0x1fdf5df 13 0x1930012b012632241909012d02]⟩,⟨2,1404,0x1011010201110,[.raw 2 0x1d77f57 27 0x19341932192d022b012701263223141614140a0d7d150131020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1409.length) := [(31927,0,0),(64030,0,1),(64018,0,2),(63833,0,3),(63902,0,4),(63905,0,5),(63845,0,6),(63934,0,7),(63882,0,8),(63917,0,9),(0x19b776,0,10),(63939,0,11),(63886,0,12),(0xdc1e6,0,13),(0x31734e,0,22),(0x1dd81c1,0,36),(0x132857,0,45),(31879,1,1),(63744,1,2),(63987,1,3),(63994,1,4),(64013,1,5),(64045,1,6),(63884,1,7),(63906,1,8),(64001,1,9),(63832,1,10),(63865,1,11),(64006,1,12),(31816,2,2),(63849,2,3),(64060,2,4),(64027,2,5),(63988,2,6),(63971,2,7),(63860,2,8),(64158,2,9),(63893,2,10),(63904,2,11),(63993,2,12),(31835,3,3),(64019,3,4),(63958,3,5),(63763,3,6),(63992,3,7),(63802,3,8),(64060,3,9),(63948,3,10),(64093,3,11),(63968,3,12),(31911,4,4),(63853,4,5),(63939,4,6),(63882,4,7),(63983,4,8),(63786,4,9),(63928,4,10),(63857,4,11),(63842,4,12),(0x1253c3,4,34),(31924,5,5),(63921,5,6),(63904,5,7),(63951,5,8),(63842,5,9),(63949,5,10),(63886,5,11),(63844,5,12),(31900,6,6),(63968,6,7),(63835,6,8),(63987,6,9),(63938,6,10),(63959,6,11),(63890,6,12),(31963,7,7),(64018,7,8),(63846,7,9),(63939,7,10),(63844,7,11),(63854,7,12),(31959,8,8),(64017,8,9),(63995,8,10),(63940,8,11),(63838,8,12),(31869,9,9),(63908,9,10),(63791,9,11),(63814,9,12),(0x84fbf6,9,34),(31969,10,10),(63921,10,11),(63909,10,12),(62598,10,43),(0x4955a,10,50),(0xfcb7c,10,52),(32016,11,11),(64044,11,12),(0x39f6a8,11,48),(31999,12,12),(25320,13,29),(0x5b106,13,34),(18345,13,43),(0x11ddeb,13,45),(22477,13,48),(0x28538,13,49),(0xbd838,13,50),(0xa1a2b,13,52),(41214,14,43),(0x79d4d,14,45),(0x14d111,14,48),(0xaac9d,14,50),(0x3066c,14,52),(27185,15,34),(6430,16,43),(0x15885b,16,50),(0xbd492,16,52),(0x72d2a,17,34),(15702,18,43),(0xc6876,18,52),(43034,19,34),(7251,19,43),(0x49aca,19,45),(0x44f18,19,49),(8751,19,52),(2747,21,43),(0x90824,21,52),(58153,22,43),(0x64c97,22,45),(0xa6734,22,49),(42077,25,29),(0x4eeb5,25,49),(0x5c9d5,26,49),(0x6ae3c,27,34),(0x7a6a9,27,49),(21303,28,36),(30846,29,29),(0x36f97,29,36),(0x23b87,29,46),(0x40c2c,29,48),(0x3a3a6,29,50),(0x587cc,31,45),(0x7c1f8,31,49),(0x1a632,32,48),(5976,33,43),(0x6305a,33,45),(0xc83cb,33,49),(29726,33,52),(68000,34,38),(98722,34,51),(0x1ffb7,35,35),(16618,35,43),(0xa6d03,35,44),(0x2289f6,35,45),(0x1345de,35,48),(0x1306f3,35,51),(63172,36,40),(0x79947,36,43),(0xaa2ae5,36,45),(0x8dced2,36,49),(0x22ddac,36,50),(0x9c65e,36,51),(0x74dfb1,36,52),(57104,42,49),(6246,43,46),(0x2d4d9,46,48),(0x123e95,46,50),(0x135b68,46,51),(0x69cbf,46,52),(0x6f111,48,48),(0x4aa0a7,48,50),(0x439ad,48,51),(0x13a457,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1582,![3,-5,4,-12,7,7,5,20,20,16,11,-40,-39]),(1060,![12,-9,11,40,-17,-9,24,-15,22,-29,-3,-16,-3])]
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
theorem conclusion : AffineWireTree.Solves t1409 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1409

namespace W113Vega13.C04.N1412
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1412
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1412.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1e1c0733cbaaf19736,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c020134020a020706]⟩,⟨2,0x11af3ac1c777d04a37a16,0x1000100211100,[.raw 2 0x1fdfd5f 17 0x12c020f31142d1e22021b0615020d190d]⟩,⟨2,0x3716df19191580c54574e,0x110100201100,[.raw 2 0x35dff5f 24 0x1360203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x1090912a37bc57b1b33ea,0x110201000111,[.raw 2 0x35fdfd5 29 0x19636019630062b012a02ac240a213c1f3c1d3c0e02c5130132020704]⟩,⟨2,0x14ae5bcef012b82fb50fe,0x1001200111000,[.raw 2 0x1f7f57f 29 0x132021931012b32240c1f0c1b0215020f080e020d280a280732005019]⟩,⟨2,0x7a2a45e042bbdd8619a0,0x1001011010211,[.raw 2 0x1f75df5 21 0x1930012b02210a1f02190c18020e0a0d1e11013602]⟩,⟨2,0xfb7242e9e46a7bec5cec,0x1001010111200,[.raw 2 0x1f7757f 27 0x13302019636019630062b012a02ac240a213c1f3c1d3c0e02c513]⟩,⟨2,0x1fe6904cbdc705ec870,0x110100102100,[.raw 2 0x35df7df 8 0x13602012e020704]⟩,⟨2,0x79dd911d8ed6448760c2,0x111201000011,[.raw 2 0x357dff5 10 0x134020a040133022404]⟩,⟨2,0x589b6b4cedd06a3d0a2,0x1001100112000,[.raw 2 0x1f5f5ff 8 0x132020135020704]⟩,⟨2,0x2e45a0c8d266cd3813d0,0x112101000011,[.raw 2 0x35ddff5 8 0x134020a04013302]⟩,⟨2,0x3f12fbc5a87fb7a9eadc,0x111011200011,[.raw 2 0x3575ff5 17 0xf31142d1e22021b0615020d190d012c02]⟩,⟨2,0x61bd8d2dd3352cf0ab4a,0x1001000110120,[.raw 2 0x1f7f5df 26 0x19364b324b30092b0129032664220a1a1e0d019613012d022404]⟩,⟨2,0x25e83975a12f84238ea,0x110110201110,[.raw 2 0x35d7f57 27 0x1431192d012b3c220a1f041e021d0218081402100a0f3c17013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1412.length) := [(0x823139d0baf5e7d775c0,7,38),(0x11d25938bc8f8b337b810,13,14),(0x80f7abb13af70405cec,13,15),(0x8df565cfdba2eb3fe4e,13,38),(0x30f666a874aa45c0a0b9e,13,46),(0x190f744e2b2662c334abe,13,50),(0x7ff880b3862253ea378,14,15),(0x32c0ef70cca319773210,14,22),(0x52ef235e4812947ab3c4,14,26),(0x2e7a3dbbd3510142e5880,14,34),(0x6f07dc30cee04f329c4,14,35),(0x336b3973b64e5889c27e,14,51),(0x2e91939268444425967a2,14,54),(0x68b610775b6d9e954bc0,15,15),(0x1d01353c14cd0e7c01b2a,15,54),(0x83e1c4008238eab2baf4,16,44),(0x537496d631fb8f7e88b60,16,53),(0x571ae4d4404b8db861b0,17,54),(0xd5fd3b6e3fe34d625ed8,18,46),(0xe5a5477895d6457ebd08,18,53),(0x21c4af0ee900d542508c,19,50),(0xfb6709a092fc2c3db6c,20,29),(0x34bebc5238124687d2b8,21,29),(0x493c5646608bf0b9162c,21,31),(0xddd141736adcc9708df0,21,45),(0x1bf44c12ded745f63c80,22,23),(0x212ce6fb6d01f72f6958,22,24),(0x315ca963bad1a777ca1c,22,33),(0x935bc77185bb881c11e,22,43),(0x4878f0f059c94d90f336,22,48),(0x486cd59ec9999261878e0,23,25),(0x84bc85edbad4a5a8331c,23,48),(0x20a07842a08cd0c5654c,24,39),(0x9bf009e3b789aa15ada,24,43),(0xf97929dacce19da6f158,25,27),(0x1038c7a89b1bb56903f8c,25,31),(0x21ffb7b2994c68222412,25,40),(0x8f5ea52c2466e6655c3a,25,43),(0x3a2b9fc0d61ef877b1c58,25,48),(0xf795885874bbcce8d4e,25,52),(0x71147ab0ca7ceafa622e,26,46),(0x4b32597f2f2237affe324,26,50),(0x4f0ac323b26ef9060a8,27,27),(0xe14bf0941768666f11d2,27,49),(0x13f3b4885da3d9d0eff48,28,36),(0x4e57aa0e839aae3b7f38,29,29),(0x120ad1e553768b185b4,29,39),(0x2a0a4162ebe36d3af56,29,41),(0xa7aa412df6997a3eaf78,29,52),(0x73c910804986ed3fee0,30,31),(0x16e3134775cb0188f9294,30,36),(0x1aaf376fe1a1a2210a188,31,31),(0x18a33191ee1e71db3d8a,31,41),(0x1bada54b070fa2473cdc,31,49),(0x89c96d026ffb2d07758c,32,36),(0x18332800bfea22b72a394,32,46),(0x15d9025d4214e956e96c6,32,50),(0x11197d55a6613d3217164,33,45),(0x2f9277a933dcdbf8ecc58,33,53),(0x3107dd73cebeaed5d5f02,33,54),(0xa209cdf093a11ab9d25f,38,50),(0x1f5c619c12a3bc196ddd,38,54),(0x16d688a71d26f4691b1,39,43),(0x1ae53cab548b1d124bbd,39,48),(0x4307de33c02365e0e4b7,41,50),(0x51360e27908828fe2d2b,41,54),(0x202946846aaea61c21d,42,43),(0x37fd4b49b47a5ae68068,42,45),(0x48bf8f03812bd3d53c69,42,54),(0x2a880005e16bf83890,43,43),(0x19080c7341aaad4bf6dd,43,48),(0x8c9f8d9c901c0d1ee8c,43,52),(0x9dd9c7931babd11397d,43,54),(0x1c4bda62b7106bb2a36d,46,46),(0x2e9730d09c73798e7b5ff,46,48)]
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
theorem conclusion : AffineWireTree.Solves t1412 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1412

namespace W113Vega13.C04.N1414
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1414
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1414.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x87524,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c020134020a020706]⟩,⟨2,39138,0x1001100211000,[.raw 2 0x1f5fd7f 34 0x1320232377d31022b028e230196224a1f041b2215040f240e180d500a500701eb1b]⟩,⟨2,0x1b6d7,0x1001100112000,[.raw 2 0x1f5f5ff 8 0x132020135020704]⟩,⟨2,0x1b093,0x1001200111000,[.raw 2 0x1f7f57f 33 0x1320232374b31022b01c8243222361f2c1b0e15040f240e180d500a5007029d1b]⟩,⟨2,0x24732,0x1001002110001,[.raw 2 0x1f7f5fd 13 0x13002192d012b012632241909]⟩,⟨2,34206,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1414.length) := [(16892,0,0),(33711,0,1),(33868,0,2),(33835,0,3),(33707,0,4),(33819,0,5),(33817,0,6),(33755,0,7),(33757,0,8),(33836,0,9),(33773,0,10),(33848,0,11),(33825,0,12),(0x4c2650,0,35),(16717,1,1),(33969,1,2),(33828,1,3),(33460,1,4),(33796,1,5),(34022,1,6),(33700,1,7),(33644,1,8),(34005,1,9),(33718,1,10),(34149,1,11),(33946,1,12),(16732,2,2),(33691,2,3),(34065,2,4),(33751,2,5),(33811,2,6),(33952,2,7),(33937,2,8),(33754,2,9),(33904,2,10),(33724,2,11),(33754,2,12),(16904,3,3),(33908,3,4),(33821,3,5),(33755,3,6),(33853,3,7),(33866,3,8),(33785,3,9),(33833,3,10),(33725,3,11),(33771,3,12),(16722,4,4),(33843,4,5),(33887,4,6),(33638,4,7),(33664,4,8),(33921,4,9),(33680,4,10),(34023,4,11),(33921,4,12),(16904,5,5),(33777,5,6),(33811,5,7),(33832,5,8),(33763,5,9),(33819,5,10),(33771,5,11),(33793,5,12),(16850,6,6),(33824,6,7),(33824,6,8),(33721,6,9),(33826,6,10),(33649,6,11),(33719,6,12),(16875,7,7),(33709,7,8),(33855,7,9),(33758,7,10),(33875,7,11),(33851,7,12),(0xde0a9,7,13),(0xd2f6a,7,22),(0x11e8d8,7,35),(0x6eb9fb,7,45),(0x7c91ba,7,49),(16875,8,8),(33845,8,9),(33727,8,10),(33879,8,11),(33862,8,12),(16837,9,9),(33855,9,10),(33674,9,11),(33703,9,12),(16880,10,10),(33865,10,11),(33855,10,12),(0xa08ff,10,13),(0x4d306,10,20),(0xa41f4,10,22),(31586,10,25),(0x212a2a,10,34),(0x77847a,10,36),(0x4c9ac,10,37),(32890,10,41),(43243,10,43),(0x6d80c0,10,45),(0x6333c8,10,49),(16772,11,11),(33666,11,12),(36306,11,35),(16862,12,12),(0x7bc7d,12,15),(0x77e281,12,35),(0x3b6da0,12,53),(13394,13,22),(0x4572c,13,36),(4203,13,43),(0x4cac3,13,48),(0xeedcc,13,50),(30538,13,52),(0x495c6,13,54),(0x357ce,13,55),(0x17f68c,14,35),(0x15cda8,15,35),(8526,15,36),(3523,15,48),(0x8090e,15,50),(0x2bf38,16,51),(91243,16,55),(0x51dc4,17,50),(46398,19,50),(67220,22,43),(0x2e986,22,45),(0xb0271,22,49),(0xbebd1,22,51),(0x5337a,22,55),(60917,25,49),(0x1e627,25,50),(0x1e57b,26,50),(45071,27,34),(0x203ba,27,45),(14215,28,50),(0xc3b2a,29,34),(0x8dfe0,29,45),(0x26a62,29,49),(0x3f979,30,45),(12494,32,50),(0xba069,34,45),(0x2a2d8,34,52),(0x504f6,34,54),(0x1b927,35,45),(0x320f77,35,48),(0x4f784b,35,50),(48222,36,43),(0xfa5f4,36,44),(0x63c3c,36,49),(0x336326,36,51),(0xa9b4f,36,54),(0x55a5bb,36,55),(7664,37,43),(0x4d21f,37,51),(0xc83b0,37,55),(0x1b25a,43,45),(0x2ebb3,43,49),(16021,43,52),(0x16feb9,45,45),(0x29de08,45,49),(0x27efea,45,55),(0x1d1f94,48,50),(0xb58cb,48,53),(0x2304e0,49,49),(0xfa3e4,49,52),(0x95971,49,55),(0xe18e5,50,50),(0x95051,51,52),(0x84be5,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x25d80,![1,-1,1,-3,-2,1,0,0,2,4,1,-2,-4]),(325,![10,40,-28,-11,39,-4,-15,16,16,-17,13,-30,-16])]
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
theorem conclusion : AffineWireTree.Solves t1414 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1414

namespace W113Vega13.C04.N1415
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1415
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1415.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4ad7f11e2070b73e2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020004]⟩,⟨2,0x10a1f32d2ff3ed3f2,0x110211000111,[.raw 2 0x35f5fd5 29 0x1931012b32240c1f0c1b0215020f080e020d280a280732005019013202]⟩,⟨2,0xf52316c1cfb2ab7e,0x2111011000011,[.raw 2 0x3575ff5 8 0x137020004012c02]⟩,⟨2,0x2279417ee946c316,0x110011002111,[.raw 2 0x35f5fd5 8 0x135020704013202]⟩,⟨2,0xa1b520f689cd4764,0x1002010111100,[.raw 2 0x1ff755f 8 0x133020134020a04]⟩,⟨2,0x1856f41d7c380806,0x110001002111,[.raw 2 0x35fdfd5 8 0x135020132020704]⟩,⟨2,0xdbf358520cf712d0,0x1001200111000,[.raw 2 0x1f7f57f 29 0x132021931012b32240c1f0c1b0215020f080e020d280a280732005019]⟩,⟨2,0xe493f30fc6c7b79e,0x100101210001,[.raw 2 0x37dddfd 31 0x1310200041937143305320f2f052d012b0420021914160a14020f1e0a4b19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1415.length) := [(0x33112ca9fef682f590,4,36),(0x1e945e553bedc9024,10,25),(0x216830b062e749a48,10,29),(0x2047410abc48cf834,10,31),(0x8dc710e3c8077bc0,10,41),(0xa60c920a09e18306,10,43),(0x121aafaaac2e0ac286,10,45),(0x538479b8f742381b4,10,55),(0x1049b5f81b599af60,13,13),(0x12890d20c922228378,13,35),(0x2628820070910a352,13,45),(0x147e936bc143bcb1a,13,46),(0x4cd863e14f58f5b24,13,50),(0x8bca3abff2a7fdf8,13,53),(0x83a18db445edba4f6,14,53),(0xe2fbe941de8e1c08,16,35),(0x2b14fcce01cc454d8,16,53),(0x146592d0b3e32fea8,17,49),(0xc8b532d9cfacbe1c,17,50),(0x5e69361017d61d0a0,18,34),(0x45c3aac062a260d46,18,53),(0x29eb4fd76e4e6b8a,20,43),(0x1469dd41b0e47d62c,22,22),(0x4a4923722b8df3f64,22,24),(0x935df6154ea67254,22,27),(0x22fd3cff37cd1e4d8,22,31),(0x3bfb5614c47a1b0e0,22,32),(0x3a3dc425e5976b448,22,34),(0x3bebc7af373cbe9d0,22,35),(0x932a139faddca06,22,43),(0x11988117dad211ee6,22,51),(0x115c38a7559cd39f0,24,31),(0x25f96c3e28a6178fc,24,49),(0x5848cc54e88f4ba70,24,50),(0x963043ffcd7d92fe,24,52),(0x486d82ba03804d050,25,34),(0x39dfb49079bf2762c,25,36),(0x2b4954dc68e05d5f4,25,45),(0x7828148c8e479a418,26,36),(0x169e92d937cc0512,26,53),(0x75354e58d799bf47e,28,49),(0x1a3419651d322bd10,29,36),(0xd1a0cb28e9915e88,29,45),(0x272c35d3a5a337c4e,29,50),(0x19ed4eea69fe2b900,31,40),(0x7e30566bb7eee9e,31,43),(0x6b69aa409eeda8696,31,49),(0x652d43b8556cde4cc,32,36),(0xc25a1713496906,32,43),(0x5153236b48640cf96,32,50),(0x9fff8ab7983d715f4,33,36),(0x89a86434032565516,33,45),(0x2c9c514619cdca50c,33,49),(0x18149f3894ae23388,33,50),(0x71b25dbeb7273678,34,41),(0x6e230dec733457ca0,34,46),(0x259baae773be8e32a,34,52),(0x32940c20257be7dae,34,53),(0x52fafd35de425bcce,35,46),(0x38647fc5649fe719a,35,53),(0x4f0b8eacdd3ea0ff,38,49),(0x8080b5347b7eceed,38,50),(0x8affc117eb0409,39,43),(0x64a31c18671bff14,42,49),(0xe147462d0aed02,43,45),(0xa61ea701ea903174,43,49),(0x3218cd5cd5bf624e,43,50),(0x5fcfe24128bfea66,43,52),(0x16cc6456b72a97de,43,53),(0x30dcd58beb35e7691,44,49),(0x9770f26c26aad8517,44,50),(0x30d7372072760fff8,45,48),(0x175cbbe54013f44e9,45,54),(0x1535a666b64c4d9f9,46,46),(0x39f8cf2c929392b54,46,48),(0x3a7119d7fe0fce4d7,46,50),(0x426bf4cb751aabd67,48,48),(0x29bced4078d7fbc89,48,50),(0x663d99c30396e0930,48,52),(0x1740137710fecbead,48,53),(0x48cd352f5efd4615a,48,55),(0xa40e5b5d030353ed7,51,52),(0x781dd550f1cc8938a,51,55)]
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
theorem conclusion : AffineWireTree.Solves t1415 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1415

namespace W113Vega13.C04.N1417
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1417
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1417.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x96160,0x1000200111100,[.raw 2 0x1fff55f 27 0x12c0219350f340531282d32240a22041d0a1b0215040e1e0a4117]⟩,⟨2,32909,0x1000100211100,[.raw 2 0x1fdfd5f 17 0x12c020f31142d1e22021b0615020d190d]⟩,⟨2,75825,0x111211000011,[.raw 2 0x3575ff5 27 0x19350f340531282d32240a22041d0a1b0215040e1e0a4117012c02]⟩,⟨2,0x1e3db,0x1001200111000,[.raw 2 0x1f7f57f 29 0x132021931012b32240c1f0c1b0215020f080e020d280a280732005019]⟩,⟨2,51918,0x110211000111,[.raw 2 0x35f5fd5 29 0x1931012b32240c1f0c1b0215020f080e020d280a280732005019013202]⟩,⟨2,0x18978,0x1011010200111,[.raw 2 0x1d77fd5 25 0x1935012b3222021d0c160c15020f0a0e280a32005015012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1417.length) := [(2648,0,0),(5039,0,1),(5355,0,2),(4836,0,3),(5139,0,4),(5133,0,5),(5053,0,6),(5285,0,7),(5253,0,8),(5316,0,9),(5178,0,10),(5083,0,11),(4871,0,12),(0x4383e,0,16),(0x57def0,0,34),(0x6d696,0,36),(0x2dbc86,0,45),(0x79769,0,49),(0x62a1f1,0,54),(2975,1,1),(4856,1,2),(3713,1,3),(4856,1,4),(5119,1,5),(4902,1,6),(6062,1,7),(5941,1,8),(4939,1,9),(5771,1,10),(4776,1,11),(4726,1,12),(2813,2,2),(6261,2,3),(5058,2,4),(5246,2,5),(5253,2,6),(4354,2,7),(4452,2,8),(5358,2,9),(4595,2,10),(5678,2,11),(5970,2,12),(3505,3,3),(4403,3,4),(5518,3,5),(5738,3,6),(4171,3,7),(4522,3,8),(5589,3,9),(4848,3,10),(5759,3,11),(5325,3,12),(2481,4,4),(5285,4,5),(5178,4,6),(5770,4,7),(5732,4,8),(5320,4,9),(5611,4,10),(4992,4,11),(4480,4,12),(0x1555cc,4,49),(0xce8da,4,54),(2559,5,5),(5163,5,6),(4856,5,7),(4885,5,8),(5124,5,9),(4914,5,10),(5190,5,11),(5291,5,12),(2634,6,6),(4821,6,7),(4881,6,8),(5146,6,9),(4971,6,10),(5258,6,11),(5371,6,12),(2841,7,7),(5493,7,8),(4775,7,9),(5297,7,10),(4734,7,11),(5068,7,12),(0x3c4632,7,34),(2656,8,8),(4800,8,9),(5182,8,10),(4829,8,11),(5206,8,12),(2635,9,9),(4830,9,10),(5292,9,11),(5355,9,12),(2576,10,10),(4903,10,11),(5293,10,12),(0x6e641c,10,34),(0x51624d,10,36),(0x1c277,10,40),(81943,10,43),(0xad49bd,10,45),(0xfcc7d,10,48),(0xe12dd,10,54),(2658,11,11),(5208,11,12),(0x4e7c01,11,35),(0x2f6d9,11,44),(2312,12,12),(0x370843,12,35),(0x2c0aa,13,45),(0x23993,13,50),(0x42dd1,14,35),(42247,14,40),(0x102bc8,14,44),(0x84835,14,45),(98094,14,47),(0x5714e,15,44),(0x1889b,15,50),(0xf4207,16,35),(1592,16,43),(0xe687f,16,44),(0x22e4f,16,48),(24775,22,43),(0x267d1,26,49),(0x803fe,27,34),(0x3274a,27,49),(0xadd93,28,49),(0x1aca23,29,34),(0x1adf2,29,45),(0x2c36f,29,49),(0x3e4a8,29,54),(0x27225,31,31),(0x1b2524,31,34),(13315,31,43),(0x19cf4a,31,45),(0x18fd3,31,49),(99419,31,52),(0x5fc37,31,53),(0xa5aeb,32,36),(2664,32,52),(73525,32,53),(0xc10e9,32,54),(0x3b5d8,33,54),(0x2f166,34,40),(0x76a50,34,45),(0x280d83,34,48),(0x648067,34,51),(0x922df,35,52),(0x2d63d,35,53),(0xead68,36,40),(17672,36,43),(38744,37,43),(0x93910,40,49),(0xb9f19,40,52),(685,42,43),(0x1ff2f,43,45),(26044,43,49),(53222,43,52),(12311,43,53),(31401,43,54),(0x208275,45,45),(0xea5b7,45,49),(0x11af0f,45,52),(0x48e924,45,53),(0x172aa5,48,54),(0x202c32,49,51),(0xec05b,50,50),(0xc51c3,50,51),(0xa552f,51,52),(0x46a078,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(19239,![0,0,1,-2,-2,1,1,1,2,1,2,-4,-3]),(7670,![1,-3,-4,0,2,1,3,-1,-3,4,0,-3,4]),(2159,![16,7,-2,-40,7,-3,-11,20,13,8,4,-6,-17]),(1484,![8,19,-35,26,35,-9,-4,-18,-21,-14,-19,2,40]),(1273,![5,-34,36,40,-13,7,8,-28,-22,18,-17,18,7])]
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
theorem conclusion : AffineWireTree.Solves t1417 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1417

namespace W113Vega13.C04.N1419
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1419
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1419.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1c919f89c1ce942e51c6a4,0x1001200111000,[.raw 2 0x1f7f57f 17 0x1320205360a24041f021b0215020d0f0d]⟩,⟨2,0x1a168c2b3007d264730f4,0x100101211000,[.raw 2 0x37ddd7f 21 0x12f02193719361935012b012a1e160a150a0d4b11]⟩,⟨2,0x2754342d4d6e603dfbaf78,0x100101210000,[.raw 2 0x37dddff 25 0x13102012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x23f6cb1b26f04e9a64250c,0x110101021001,[.raw 2 0x35ddf7d 11 0x137021933012b01291907]⟩,⟨2,0x187e8193c9db9b4259ba44,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c0232371e3628350a33372d022b0a2302190a150e0d0a0a3717]⟩,⟨2,0x751524c2461fa6bbcf984,0x1001210111000,[.raw 2 0x1f7757f 15 0x135012d012c061937012b012a1907]⟩,⟨2,0x22c6716d07ada5cf5f068,0x111011020011,[.raw 2 0x3575ff5 27 0x32371e3628350a33372d022b0a2302190a150e0d0a0a3717012c02]⟩,⟨2,0x8ebf9f57e8a2086ad19f0,0x110201011001,[.raw 2 0x35fdd7d 21 0x1370219351934022b022a0a1914180a140a106411]⟩,⟨2,0x9ec0387a16c832a0f503c,0x1000200111100,[.raw 2 0x1fff55f 25 0x12c021935193405310f2d0a220a1f041b0215040d320a3215]⟩,⟨2,0xa42b18c82a267459c9b34,0x110102011001,[.raw 2 0x35dfd7d 13 0x137021930012b012732071909]⟩,⟨2,0x1edf5327b463f28b0ba680,0x1001012110001,[.raw 2 0x1f775fd 13 0x1300207041937012b01271907]⟩,⟨2,0x1c8d2832c54c6ee910660c,0x200100110100,[.raw 2 0x3fdf5df 8 0x13602012d020c04]⟩,⟨2,0x711eadf6f69c11ae01fe0,0x100100120100,[.raw 2 0x37df7df 10 0x13602012e020a020706]⟩,⟨2,0x7446095b83128b1898028,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x132020a3605311e230a220a1f0615040d190f]⟩,⟨2,0x29ad49053206f04b8782c,0x1001010111200,[.raw 2 0x1f7757f 11 0x133021937012b012a1907]⟩,⟨2,0x1109b1fb70f6a147380d48,0x110201000111,[.raw 2 0x35fdfd5 15 0x1937012b012a19070135012d012c06]⟩,⟨2,0x1a56f10326a2abf1f27710,0x100201110000,[.raw 2 0x37fd5ff 27 0x13102323737353c320a2c022b1c1f041d02181a16180e020d4117]⟩,⟨2,0x58623d9ea662165dde34c,0x1001001120001,[.raw 2 0x1f7d7fd 17 0x130020a370f350f2d012b0221060f0f0d]⟩,⟨2,0xc257c1e87f80a914accc4,0x111011200011,[.raw 2 0x3575ff5 17 0xf31142d1e22021b0615020d190d012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1419.length) := [(0x1651849f6847b56f1972a0,10,42),(0xcb770b3ccdbf6eea0dec8,13,16),(0x38700b1516fb4a9e966158,13,18),(0xfd354bb2b0129faad3c78,13,25),(0x1136bdf628fae2627d9ba0,13,26),(0x48da8a4e1bdf23ee678a14,13,46),(0x370f8161a5a9e6c18bcee8,13,47),(0xa1e0aaf0bf3fffe552208,13,52),(0x31fc4cd3c1b6c559c8e7a0,14,14),(0x116ef585f0300dba18cb60,15,15),(0x269118952a8f89a05d518,15,16),(0x1977f8f3358b16a082ae84,15,51),(0x25e1c976245611b09a2f8,16,43),(0x5441d4b8829e51f7b73a08,16,51),(0x4f4004bde93e1ae2016a28,17,50),(0x132e7c232960d20ec9720,18,48),(0x19be4d21bfc107176ac7b0,19,35),(0x5dfce7d64113ecb7f65d8,19,43),(0x1a5a35c79cf37c80868dc4,19,54),(0x2040685b08ddd796590768,20,22),(0xad08281a96de554e7b708,21,21),(0x30cf767994e93c0585660,21,31),(0x1c4fd319dc96ff43759680,22,22),(0x1121a51998b8a54b9f1540,22,29),(0x40696ba387ab2f0307cd8,22,44),(0x309b829578ed214e854c88,22,53),(0x4980005ff593fe158d13c0,23,35),(0x4f39da8db982ea082089cc,23,54),(0x36f6a691834d72fe7372b8,24,35),(0x1a8f9c665f4b6111507c,24,38),(0xc49a1f1e3b890c9f6d87f8,25,53),(0x1b1f9be00032f066f4ff5c,26,48),(0x28ccd0261d2ea317aecf58,26,50),(0x633137b7b6073a4a7ec08c,26,53),(0x22c612c4ca0faa660814fc,26,54),(0x1eeb4766e9fb9a9fe25888,27,31),(0x1bef8293b2eca67c0f8640,27,49),(0x363b341df13cfdb55b43bc,27,53),(0x69730b62f1bad52569bc6,28,43),(0xa349ce71b449030cd9fb4,28,50),(0x2f3a2b3d82fcd4e0286700,28,53),(0x7a3407328ffbb7cc1bf7cc,28,55),(0x3284e83d4de99ee50330c,30,43),(0x393ed19796f82f3dfb1490,30,55),(0x2afe912432f2f1167e96c0,31,45),(0xb511beb75b0090715ef98,34,41),(0x66b36e13318135129afe8,35,41),(0x16692283e7507f48963988,35,42),(0x2da78df064df680fedd6,38,39),(0x8f17cd50f37ddb7b5d0b0,38,49),(0xd3c95ee7de3feefb0183c,38,50),(0xc8278da73ec5562bae8f8,38,52),(0xb1402c587ec6eb9ce94,38,53),(0x9617452c86b0fc280bf7,39,43),(0x6c67631c3b621c434d422,39,45),(0x1d738bd58b27f758262f2e,39,53),(0xc3d8b07a96129981e890,39,54),(0x17260dc4e4dface6405a58,39,55),(0x8620eab2703d1bf8a561,41,43),(0x12c0ce0168a20552b57548,41,45),(0x87b8a32fa64024d4703e4,41,53),(0x15962139052cab5fb9ea,41,54),(0x24beca2b603bbc311b1504,41,55),(0x811b2ac72b66dd96e83e,42,43),(0x11ef95997e364c9d704da,42,48),(0xe5d5a15768209f0abc61a,42,49),(0x1022424e63baa34dfbb0cc,42,53),(0x7363f170ec5209b03bb5,43,43),(0x50d3a13aa9cbbe0dad3ea,43,45),(0xbacdce7c17585210779d9,43,47),(0x6f6260dd0ae9acc6829d9,43,52),(0x286b92bf8cfa28d532e3b,43,55),(0x67346988b0c0833e9b59e,48,48)]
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
theorem conclusion : AffineWireTree.Solves t1419 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1419

namespace W113Vega13.C04.N1420
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1420
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1420.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x24ce0,0x1000200111100,[.raw 2 0x1fff55f 25 0x12c021935193405310f2d0a220a1f041b0215040d320a3215]⟩,⟨2,0x38ae2,0x1000100211100,[.raw 2 0x1fdfd5f 17 0x12c020f31142d1e22021b0615020d190d]⟩,⟨2,83295,0x100100120100,[.raw 2 0x37df7df 10 0x13602012e020a020706]⟩,⟨2,0x32e42,0x1001200111000,[.raw 2 0x1f7f57f 17 0x1320205360a24041f021b0215020d0f0d]⟩,⟨2,18758,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,4140,0x110100120100,[.raw 2 0x35df7df 10 0x136020a04012e020704]⟩,⟨2,6410,0x1001002110001,[.raw 2 0x1f7f5fd 13 0x13002192d012b012632241909]⟩,⟨2,66095,0x1001010200110,[.raw 2 0x1f77fd7 10 0x13702012f020a020006]⟩,⟨2,81949,0x1011010200110,[.raw 2 0x1d77fd7 10 0x137020a04012f020004]⟩,⟨2,0x24214,0x110101011021,[.raw 2 0x35ddd7d 14 0x136012e012d0224020a0a013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1420.length) := [(5212,0,0),(11673,0,1),(11273,0,2),(12263,0,3),(11825,0,4),(11314,0,5),(11355,0,6),(10456,0,7),(11183,0,8),(11977,0,9),(11440,0,10),(11777,0,11),(11557,0,12),(0x1e6910,0,49),(5800,1,1),(10358,1,2),(10276,1,3),(12052,1,4),(11871,1,5),(11858,1,6),(12023,1,7),(11570,1,8),(11474,1,9),(11121,1,10),(11430,1,11),(11226,1,12),(5244,2,2),(11229,2,3),(12098,2,4),(11511,2,5),(12530,2,6),(11145,2,7),(11929,2,8),(11945,2,9),(10861,2,10),(12128,2,11),(10980,2,12),(5275,3,3),(11577,3,4),(11461,3,5),(12100,3,6),(12430,3,7),(12135,3,8),(11625,3,9),(11226,3,10),(11699,3,11),(11169,3,12),(0x89467,3,15),(5537,4,4),(11430,4,5),(11004,4,6),(11753,4,7),(11384,4,8),(11015,4,9),(11799,4,10),(11076,4,11),(11718,4,12),(0x7190ba,4,36),(0x33aab5,4,45),(0xd7630,4,48),(5335,5,5),(10917,5,6),(11706,5,7),(12155,5,8),(11755,5,9),(11723,5,10),(11271,5,11),(11641,5,12),(5194,6,6),(11687,6,7),(11425,6,8),(11805,6,9),(12090,6,10),(11106,6,11),(11988,6,12),(5024,7,7),(10867,7,8),(11429,7,9),(11340,7,10),(11779,7,11),(11501,7,12),(0xbbb60,7,34),(0x478a5f,7,36),(0xf7882,7,45),(0xd4e69,7,49),(5188,8,8),(11442,8,9),(11495,8,10),(11591,8,11),(11623,8,12),(5350,9,9),(11493,9,10),(11417,9,11),(11393,9,12),(5590,10,10),(11777,10,11),(11251,10,12),(0x51eb4,10,15),(0x19ee6,10,22),(66978,10,28),(0x2215af,10,34),(0x285bed,10,36),(0x2558b,10,37),(0x1f04ac,10,45),(0x52992,10,48),(0xd11b6,10,49),(0x9c962,10,50),(0x15581f,10,53),(5648,11,11),(11674,11,12),(5625,12,12),(0x2af84c,12,51),(0x4e683,13,48),(87419,13,49),(0x5020c,13,50),(15148,14,32),(0x1ee081,14,35),(921,14,43),(0x3f38a,15,45),(21623,15,48),(0x9f8f9,15,50),(0x4b2b9,23,45),(0x23309,24,45),(0xa9fac,24,49),(0x1d2da,27,49),(0x4a7c8,28,49),(0x3476e,29,45),(0x4068e,29,49),(18470,29,53),(0x170071,32,36),(0x2b13b,33,36),(0x92ca6,33,45),(0x17d406,34,40),(52773,34,43),(0x4111b,34,48),(0x24adb3,34,51),(0xacb85,35,37),(7422,35,38),(32529,36,40),(11054,36,43),(0x257ff,36,48),(0x1136d7,36,51),(0x2005ee,36,54),(30570,37,43),(41339,37,51),(2820,38,49),(0x6a4a3,40,45),(659,43,52),(37813,43,53),(0x141857,44,48),(0x1a790a,45,53),(0x310ed,46,48),(0x8ede2,46,50),(0x4900a,47,48),(0xcec29,48,50),(0xad2cb,48,53),(0xa6254,49,51),(42518,49,54),(0x53c1a,50,50),(0x56716,50,51),(43953,50,54),(0x35c17,52,54),(90664,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(65028,![0,1,-1,2,3,-2,-1,0,-3,-2,-2,4,4]),(29434,![4,-2,0,-1,2,0,-2,0,1,0,3,1,0]),(468,![12,-14,17,0,-4,35,3,7,-40,-2,0,2,2]),(738,![3,22,40,18,-21,-16,-40,12,-2,0,23,-19,18]),(643,![18,-9,-15,24,40,-14,-4,12,-7,-24,0,15,23]),(1358,![5,-40,25,20,-10,-3,9,-5,3,9,0,13,-3]),(27313,![3,-2,0,-3,0,0,0,4,2,0,0,-1,0]),(746,![31,-17,-1,-33,-4,-4,4,40,22,-4,0,-6,-4]),(1533,![19,12,14,8,-18,14,13,-8,-4,-40,0,-5,-3])]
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
theorem conclusion : AffineWireTree.Solves t1420 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1420

namespace W113Vega13.C04.N1422
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1422
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1422.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1ce15,0x111211000011,[.raw 2 0x3575ff5 25 0x19330f2d05250a22021d061b02190818020d0a072315012c02]⟩,⟨2,0x52d1a,0x1000200111100,[.raw 2 0x1fff55f 25 0x12c0219330f2d05250a22021d061b02190818020d0a072315]⟩,⟨2,76340,0x1000210111100,[.raw 2 0x1ff755f 10 0x12c0207040133020904]⟩,⟨2,0x1e378,0x1001210111000,[.raw 2 0x1f7757f 29 0x13202070402ac3301962c062b012a0a213c203c1b3c0e02ac0003db13]⟩,⟨2,31210,0x111011200011,[.raw 2 0x3575ff5 17 0xf31142d1e22021b0615020d190d012c02]⟩,⟨2,37001,0x110211000111,[.raw 2 0x35f5fd5 21 0x19331930012b0c1f0c1b02190c0f28073711013202]⟩,⟨2,0x22735,0x110201000111,[.raw 2 0x35fdfd5 29 0x2ac3301962c062b012a0a213c203c1b3c0e02ac0003db130132020704]⟩,⟨2,42761,0x1001010111120,[.raw 2 0x1f7755f 34 0x29334643202de2f642d162b072701d21a28196e181e142810018c0d078419013302]⟩,⟨2,42822,0x100101211000,[.raw 2 0x37ddd7f 31 0x12f0214342d331930012b3222021b0a180c160215020f080e020d2807371b]⟩,⟨2,47470,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1422.length) := [(22007,0,0),(44127,0,1),(44295,0,2),(44154,0,3),(44123,0,4),(44227,0,5),(44082,0,6),(44156,0,7),(44205,0,8),(44200,0,9),(44132,0,10),(43998,0,11),(44124,0,12),(0x595be,0,22),(0x4c6382,0,35),(8246,0,39),(0xffd0f,0,50),(0x6ed028,0,51),(22052,1,1),(44144,1,2),(43961,1,3),(44094,1,4),(44152,1,5),(44231,1,6),(44165,1,7),(44274,1,8),(44335,1,9),(44179,1,10),(44019,1,11),(44025,1,12),(22002,2,2),(44158,2,3),(44172,2,4),(44024,2,5),(44299,2,6),(44095,2,7),(44132,2,8),(44087,2,9),(44123,2,10),(44369,2,11),(44247,2,12),(21933,3,3),(43990,3,4),(44461,3,5),(44244,3,6),(44397,3,7),(44399,3,8),(44562,3,9),(44395,3,10),(43665,3,11),(43705,3,12),(0x59c33,3,15),(31701,3,38),(22044,4,4),(44339,4,5),(44181,4,6),(44255,4,7),(44279,4,8),(44385,4,9),(44283,4,10),(43865,4,11),(43897,4,12),(0x1719e7,4,45),(0x11f676,4,50),(0x6b205a,4,51),(22034,5,5),(44077,5,6),(44073,5,7),(44009,5,8),(43884,5,9),(44024,5,10),(44491,5,11),(44510,5,12),(22039,6,6),(44101,6,7),(44063,6,8),(44012,6,9),(44047,6,10),(44232,6,11),(44268,6,12),(22034,7,7),(44034,7,8),(43962,7,9),(44050,7,10),(44408,7,11),(44426,7,12),(0x4f6c9f,7,34),(0x70a4b,7,45),(0x10ae7a,7,49),(0x4704d2,7,52),(21988,8,8),(43854,8,9),(43995,8,10),(44471,8,11),(44468,8,12),(21846,9,9),(43922,9,10),(44696,9,11),(44694,9,12),(22010,10,10),(44420,10,11),(44472,10,12),(0x97ffd,10,34),(0x32349c,10,49),(21710,11,11),(43478,11,12),(21751,12,12),(0x6b8a9,13,46),(394,13,47),(0x245e6,13,50),(0x540a4,13,52),(0x29bc8,14,32),(0x1f37c3,14,35),(0x22509,14,40),(17397,14,43),(16720,14,48),(0x170e28,15,35),(0xbe3b4,15,44),(0x2aa72,15,51),(20564,16,32),(8651,18,43),(36105,22,43),(3202,24,24),(0x9783c,24,34),(26834,24,43),(0x1a534,24,45),(0x80e1a,24,48),(0x6b079,24,49),(0x4e9e6,25,45),(51862,26,45),(0x8fc76,27,34),(0x9b0d8,27,45),(8241,28,43),(0x2e754,30,45),(0x722cc,31,35),(8830,32,43),(0x4c654,32,45),(0xb8907,32,50),(0xd290e,32,51),(0x45775,33,35),(0x248c8,33,50),(0x1ab4a,33,51),(0x1bac07,34,34),(77398,34,43),(0x312feb,34,45),(0x246856,34,48),(0x368aca,34,49),(0x26c68d,34,52),(0x1b5518,35,35),(0x3f3487,35,44),(0x42f1cb,35,46),(0x4508ba,35,51),(0x291a19,35,52),(48617,37,49),(94249,38,44),(0xd5ea5,40,45),(1762,43,43),(0x1e157,43,49),(21067,43,50),(0x1a61c,43,51),(0x10c26c,44,44),(0xcfd77,44,46),(0x1c78c7,45,49),(0x2d476,46,46),(0x60534,46,52),(0x1d5f3f,48,49),(0x10f281,48,50),(0x15d791,49,49),(0x1f22e,49,51),(0x73697,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(876,![4,10,-6,29,16,-20,-8,-15,-20,-33,-18,40,39]),(12427,![2,-2,2,3,-4,1,3,1,1,-3,-3,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t1422 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1422

namespace W113Vega13.C04.N1423
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1423
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1423.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xd2bd17f6e3093da,0x1000200111100,[.raw 2 0x1fff55f 25 0x12c0219330f2d05250a22021d061b02190818020d0a072315]⟩,⟨2,0x3625d39407cd9ea,0x1000210111100,[.raw 2 0x1ff755f 10 0x12c0207040133020904]⟩,⟨2,0x14401d1e13e38a8,0x111211000011,[.raw 2 0x3575ff5 25 0x19330f2d05250a22021d061b02190818020d0a072315012c02]⟩,⟨2,0x27385898ed622e4,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013302]⟩,⟨2,0x9cc2987b84d294,0x1001010111021,[.raw 2 0x1f7757d 15 0x12e02220207061933012b01261907]⟩,⟨2,0x1897bc5c362692c,0x111201000011,[.raw 2 0x357dff5 10 0x133020904012c020704]⟩,⟨2,0x595be8f82925700,0x110201000111,[.raw 2 0x35fdfd5 29 0x2ac3301962c062b012a0a213c203c1b3c0e02ac0003db130132020704]⟩,⟨2,0x65643260c51b054,0x110101211000,[.raw 2 0x35ddd7f 32 0x12f020a04019634019630062b012a02ac220a1a3c183c163c0e02ac0702c515]⟩,⟨2,0x341d48248b408b4,0x1001010111120,[.raw 2 0x1f7755f 26 0x7d32192f7d2d0b2b0626461a32190a14320f0a0d02ac15013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1423.length) := [(0x218f4b5df290bd88,0,22),(0x13c2ebcb82f1724,0,38),(0x4405ef252149fb90,0,50),(0xa1f352a845c70d8c,0,51),(0x7797d361148d220c,0,52),(0xf6d711c0296d0,4,38),(0x6443f6f19680df78,4,50),(0x31bcb47cb6fd520c,4,51),(0x580aeec18417fd94,4,52),(0xa8b577508966454,7,7),(0xc31b5197f488ccc,7,27),(0x2d04cd95713ed2c,7,38),(0x1525be555c0c1c0,7,48),(0x76fe0b91f309168,10,13),(0xcfe710080102410,10,27),(0x1f16252c57891da8,10,29),(0x1e5a5e885d40b98,13,32),(0x63bb4edbd77dc,13,43),(0xb70ea4c1f7fa0e,13,44),(0x91ad43ffa59fb32,13,46),(0x73e9323be7b130c,13,47),(0x32c1884039fbf40,13,49),(0x52fcc4992f08b74,13,50),(0x349659749ecb390,14,15),(0xa0ec55c7da8a608,14,35),(0x4a998619690d00,14,43),(0xd1e1c890eb69aac,14,44),(0x6c1a5b6be6894c0,15,15),(0x3ac818126a6faa94,15,35),(0xd88cbbbc007c0,15,38),(0x3ec33ff410f431ca,15,44),(0x1b37c979489357be,15,45),(0x1cc9274eda18cd02,15,46),(0x1525be555c0c1c0,15,52),(0x3942fff337adf9c,16,45),(0x8528f401784e4,18,43),(0x5f8dfd3d4caa4,19,43),(0xe19298e3d5d680,21,35),(0x47b3540018cde8,22,32),(0x14f125e3ab23b14,22,43),(0x2596e7fc25cbe1dc,23,35),(0x187f6df2b2315ee8,24,24),(0x1b51ab6c9f6b5610,24,34),(0x1c758a1785caaf2c,24,45),(0x3db4fdc166501a0,24,48),(0x6e6f63f5f233ed0,24,49),(0x399792df7287a284,24,51),(0x7d407632aa489c0,25,35),(0xd8870b91061808,25,49),(0x2ddd48b390687e2c,26,35),(0x7f52c8401b5a4f6,26,45),(0x64620b19bd09968,27,45),(0xc8b69eb16af8fea,28,45),(0x1313b3bf1d210550,29,34),(0x42712d54534f04,29,43),(0x1d1d6e307d1ab656,29,45),(0x167b1462ddb78c1c,29,49),(0x27a2c7ea711f8ea,30,45),(0x4578889381f1a8,31,35),(0x76ca4efcc0f13e0,31,45),(0xdf087b8dfa9f18,32,39),(0xdfba61918b8ba24,32,50),(0x289cbbd185d66474,32,51),(0x7d6c4e9a4ab779c,32,52),(0x196a9cc1a7b421b4,33,35),(0x31421d64554a6c4,35,38),(0x52d6c4ecffadfe,35,39),(0xc0d1239bfbedc4,35,43),(0x40e70d54c9c5a28,35,46),(0x21a7d50c5c5f5ee,38,44),(0xd50e53358d4a,39,43),(0x1224f9a89a8ed1e,41,45),(0x6fa8523113342,42,43),(0x2ed5dffbde509d8,43,50),(0x3e4e0ae050c6986,43,52),(0x2186a2c5b0db0775,44,46),(0x233ee7e39969840,45,47),(0x1dbc968efb305ed5,46,46),(0x13094206bd2a84c,48,49),(0x3b8a708919218e5e,48,50),(0x9763dcad398714,49,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t1423 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1423

namespace W113Vega13.C04.N1426
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1426
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1426.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,61203,0x111001020011,[.raw 2 0x357dff5 10 0x134020a04012c020704]⟩,⟨2,0x4bb0b,0x101001020011,[.raw 2 0x377dff5 10 0x13402012c020a020706]⟩,⟨2,0x3a451,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,5373,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩,⟨2,0x293ee,0x100101210000,[.raw 2 0x37dddff 25 0x13102012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,99658,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013102]⟩,⟨2,25265,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x130021431192d012b3c220a1f041e021d0218081402100a0f3c17]⟩,⟨2,63562,0x110110201110,[.raw 2 0x35d7f57 27 0x1431192d012b3c220a1f041e021d0218081402100a0f3c17013002]⟩,⟨2,27298,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1426.length) := [(3364,0,0),(5536,0,1),(4628,0,2),(5838,0,3),(4332,0,4),(4431,0,5),(3175,0,6),(5907,0,7),(2682,0,8),(3563,0,9),(7009,0,10),(4516,0,11),(6973,0,12),(1767,1,1),(5440,1,2),(4676,1,3),(4616,1,4),(4393,1,5),(3065,1,6),(5283,1,7),(6342,1,8),(4977,1,9),(6039,1,10),(3360,1,11),(4591,1,12),(1865,2,2),(4454,2,3),(5120,2,4),(4327,2,5),(5193,2,6),(4201,2,7),(3461,2,8),(4198,2,9),(3963,2,10),(5016,2,11),(4637,2,12),(2910,3,3),(4168,3,4),(4777,3,5),(4325,3,6),(5089,3,7),(3632,3,8),(4397,3,9),(5229,3,10),(4960,3,11),(5341,3,12),(46374,3,14),(1817,4,4),(5143,4,5),(4978,4,6),(4312,4,7),(5074,4,8),(5808,4,9),(3571,4,10),(3751,4,11),(3667,4,12),(2289,5,5),(4686,5,6),(4607,5,7),(3809,5,8),(3984,5,9),(4722,5,10),(5247,5,11),(5354,5,12),(2751,6,6),(4062,6,7),(5481,6,8),(4300,6,9),(4152,6,10),(5039,6,11),(3862,6,12),(2684,7,7),(3657,7,8),(4293,7,9),(5662,7,10),(4618,7,11),(5432,7,12),(0x1deef,7,22),(0x6ae67,7,34),(0x2f570,7,44),(0x20e95b,7,51),(2630,8,8),(4428,8,9),(2790,8,10),(5547,8,11),(3038,8,12),(1950,9,9),(4269,9,10),(5136,9,11),(5203,9,12),(3079,10,10),(4727,10,11),(5820,10,12),(0x242a0,10,22),(0xc43e0,10,34),(0x32a291,10,36),(0x4312a,10,49),(0x2905c3,10,51),(2320,11,11),(3849,11,12),(3119,12,12),(49110,12,43),(0x2be91,12,45),(0x23e709,12,49),(0x11c72d,12,50),(29096,13,44),(0x31d9b,13,48),(8717,13,49),(59944,13,51),(0xabdfd,14,36),(49633,14,40),(0x51a99,14,45),(0x21afa,14,46),(0x2ebd1,14,47),(36709,14,48),(0x4f90d,15,44),(0x1f0ac,20,48),(0x1af01,22,24),(0x2c83d,22,29),(0x2b229,24,36),(0x6a4d3,24,48),(88243,25,48),(37961,25,51),(4135,29,43),(0x63271,29,45),(98956,29,48),(75880,29,49),(38836,31,34),(0x5bdf25,34,36),(0xa47cb,34,45),(0x4d99b,34,46),(0x39504,34,50),(0xc6241,35,36),(24241,35,51),(0x22aaa,36,38),(2577,36,43),(0x563c2,36,48),(0x275d17,36,50),(0x381d63,36,51),(0x1e3a1c,36,52),(18100,37,43),(7719,38,49),(23,39,43),(48240,39,50),(24089,39,52),(682,42,43),(9539,42,45),(9446,42,46),(13011,43,45),(6489,43,48),(21865,43,51),(38277,44,50),(0xb5f8f,44,51),(9608,46,48),(5010,46,49),(0x128809,46,51),(0x51077,48,48),(0xa0aba,49,49),(0x1a7c36,49,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(183,![2,-3,-1,17,18,-7,-3,-18,-32,-31,9,40,34]),(0x220e0,![0,4,0,-1,0,0,-1,-3,-1,0,-2,0,-1]),(8056,![4,0,2,0,-1,1,-2,0,0,0,0,-2,1]),(290,![5,-40,17,21,6,6,15,3,-14,-26,24,15,7]),(831,![1,-19,-6,40,6,9,-10,9,-3,31,-20,-27,22]),(72660,![1,1,0,-1,-1,0,-1,-1,3,3,2,-4,-1]),(1427,![23,40,0,-39,-1,-21,-1,-20,-10,-3,-16,9,-3]),(989,![32,3,-4,0,-5,16,-14,17,-40,9,16,-19,40]),(368,![23,-26,21,-3,-34,21,-2,12,33,39,7,-40,-28]),(184,![6,-40,29,11,13,-8,-11,2,14,-28,34,14,8]),(997,![40,31,12,-15,-11,-17,-11,0,-15,-6,23,-12,13]),(348,![3,-5,-1,-3,-20,9,-12,20,29,40,-14,-32,-3]),(1582,![22,40,-8,-19,-17,-4,6,-6,-17,8,-11,1,-12]),(685,![40,7,-4,29,-13,0,-25,27,-6,-8,40,1,16])]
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
theorem conclusion : AffineWireTree.Solves t1426 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1426

namespace W113Vega13.C04.N1427
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1427
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1427.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x91068c1870f9e3ff3b058,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x16957c0bd64dc4fe6f480,0x1010210101100,[.raw 2 0x1df775f 11 0x134021933012b01291907]⟩,⟨2,0x31a27c9a29f119f7dcef8,0x101001010211,[.raw 2 0x377ddf5 37 0x6a03302f732643102f730352b0d26058a223c1c281a1418140f3c0e01aa0d07841b013402]⟩,⟨2,0x470a1939b24582023e448,0x101201010011,[.raw 2 0x377ddf5 11 0x1933012b01291907013402]⟩,⟨2,0x38953deff654756c7558,0x1011012001111,[.raw 2 0x1d77f55 35 0x2c534193301fa32323003c22e4b2d032b0826141d461b14185016140e03f41b013102]⟩,⟨2,0xc4c4fcc10646c4f08418,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340131012e020908013202]⟩,⟨2,0x18ad45be766c4ab38c00,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩,⟨2,0x1faa652bd5365bccabed0,0x101101210000,[.raw 2 0x375ddff 14 0x13102090401340132012e022208]⟩,⟨2,0x1563a11c689817b2239a0,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013002]⟩,⟨2,0xdb74b32b15c176e598,0x110110201110,[.raw 2 0x35d7f57 27 0xa340a31192d012b3c22061f081e061d06180610060f3c17013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1427.length) := [(0x3c474cfe1cc6c11005ef0,0,26),(0x65ae152fdf422c9f42c70,11,13),(0x79688f42fcc7934aaea00,11,46),(0x69c62b09233d83c2d0380,12,35),(0x1c08259ee069c1e4b2ba0,13,35),(0xdb48e91ddfb877ffa0c18,13,44),(0x6eb7cb5fbece1a9f3a1e0,13,46),(0x2ad2c5b39c06ebeead130,14,35),(0x3a4ce470132d0166b7880,14,45),(0x53ae6acd5c76e42b594d0,14,46),(0x25ccddec92ed6e65090e0,14,48),(0xaf7081e39c213a79de890,14,50),(0x9f0ecd3a48be8caa5bcb8,15,44),(0x6dd63dbb83fed458673f8,15,46),(0x5c7e3391201df41368058,15,49),(0x7a3447edef515e839e5f0,16,35),(0x21f7710e71318b4b63698,16,44),(0xe44854fb50c96f0097de0,16,50),(0x1b9786918eabae2dd55c60,18,35),(0x20b1a11256dc64b186f78,18,46),(0x11c78cf8e05e9857be68,18,50),(0x338beb4b81b6de7acd2d0,18,51),(0x6ac80e8fa858ec848e740,19,51),(0x1fbd3cb365e102341730,20,29),(0xed2ebb6ce04c868e9dc2,20,43),(0x3f0c01db995d24b07ad84,20,45),(0x30356bedf5f62d746a7a,23,43),(0x1182a4e47922c425db3290,23,45),(0x4de03579209d4a3c18620,23,49),(0x2f621d676affb7c036b0c,23,51),(0x43d27b6866f09a4c5180,24,32),(0x72ecdfd18d711a47f5818,24,40),(0x2f0ec0f7095ba280af64,24,45),(0xbba279e0eda3a5fab1f40,24,48),(0x17e25066b36ff26019600,24,49),(0x82815eea113ed5d3fcdc8,24,52),(0x3c88b2a7180e43e296990,25,34),(0x6d1a09a01b134a9e328,25,43),(0x60ed82ade26ea8cc2e370,25,48),(0x9e6e91fa0ffef1c78c88c,25,51),(0x52c54008176f24718f8f0,26,34),(0x2835acf8d82bd60078e78,26,44),(0x183cb8918772a7c411468,26,48),(0x22e923c070a7bf2d1cd0,26,51),(0x19191eeb4886c9b526270,27,29),(0x3d6aa0fbe4ad0a19b2440,27,45),(0x4062c918d377936ab732c,27,51),(0x43d27b6866f09a4c5180,29,29),(0x78012c4ddc69a58e24578,29,40),(0x2c94841d1dc4aa2e3bf2,29,43),(0xd7f9b4eee60e4f023cd8c,29,45),(0x140b32b7d295083a841a30,29,48),(0xbdbe0d03d5d5590a18d8,29,52),(0xd47b7ad6d71b12f585100,31,34),(0x7b625cb8501d7581bc00,31,50),(0x7ec17d3cc6bd0b5beffd0,32,36),(0xb255ca4166e0caefc3350,33,34),(0x7d207798b36d6187ea788,33,49),(0x13c7852ae90a30095ab358,33,51),(0x23ee630afdfaed9fd56f0,34,41),(0xe91d9e384e125221e928,34,43),(0x34ba7a14a5db90ef0ce138,35,46),(0x1deccbf962734abfba1b2,36,43),(0x72d81b1181bb3be3bea4,38,45),(0x2c60b3280b9e35530718,38,46),(0x8ae2b88ce6548d30e7d0,38,49),(0xc50f78d6b370808d31dc,38,52),(0x24580e6c316d854b8000,39,45),(0x630ae8d99450236e97e4,41,49),(0x128fb08c6aee6e6276e5,42,43),(0x165a3d6d44d70a62a3ca2,42,45),(0x114ed79f1ade3180ba17c,42,48),(0x11a9174c0481d6a2f32ec,42,49),(0x539e21d6682dcf58c308,42,50),(0x148a2f2dba374468eeb4,43,43),(0x1d9559dff94fc7cbd448b,43,45),(0x261e47772d85c61764a67,43,48),(0x96aa6f63603732a611ec,43,49),(0x2456d40670cd1f9f050cb,43,51),(0x51af2bb00477779ccf49c,44,47),(0x5f0c1281477e40739df94,46,46),(0x4a445b3f2288ca10678a0,48,48)]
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
theorem conclusion : AffineWireTree.Solves t1427 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1427

namespace W113Vega13.C04.N1431
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1431
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1431.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1fbeb,0x111011000211,[.raw 2 0x3575ff5 17 0xa34052d0a23041b0418020d0f0d012c02]⟩,⟨2,0x56929,0x1000100111200,[.raw 2 0x1fdf57f 17 0x12c020a34052d0a23041b0418020d0f0d]⟩,⟨2,0x3e58f,0x1210010001111,[.raw 2 0x1df7f55 8 0x136020131020904]⟩,⟨2,8850,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩,⟨2,95923,0x101101211001,[.raw 2 0x375dd7d 25 0x3731322d022b021f181c021b041a141818125a007315013302]⟩,⟨2,5090,0x1110010200110,[.raw 2 0x15f7fd7 8 0x133020b04012802]⟩,⟨2,69775,0x110110201110,[.raw 2 0x35d7f57 27 0x1431192d012b3c220a1f041e021d0218081402100a0f3c17013002]⟩,⟨2,80359,0x1010010200110,[.raw 2 0x1df7fd7 25 0x133023731322d022b021f181c021b041a141818125a007315]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1431.length) := [(2508,0,0),(6042,0,1),(5543,0,2),(6475,0,3),(6411,0,4),(5663,0,5),(5712,0,6),(5370,0,7),(5438,0,8),(5614,0,9),(6539,0,10),(5997,0,11),(6010,0,12),(3005,1,1),(6048,1,2),(5766,1,3),(5726,1,4),(5799,1,5),(5783,1,6),(5498,1,7),(5525,1,8),(6025,1,9),(5181,1,10),(5875,1,11),(5735,1,12),(2949,2,2),(6118,2,3),(5951,2,4),(5766,2,5),(5743,2,6),(5384,2,7),(5453,2,8),(5985,2,9),(5595,2,10),(5988,2,11),(5863,2,12),(2760,3,3),(5431,3,4),(5912,3,5),(5895,3,6),(5704,3,7),(5593,3,8),(6097,3,9),(4721,3,10),(5954,3,11),(5729,3,12),(2704,4,4),(5902,4,5),(5920,4,6),(5916,4,7),(5861,4,8),(5949,4,9),(5179,4,10),(5834,4,11),(5708,4,12),(0x28055,4,36),(2899,5,5),(5799,5,6),(5800,5,7),(5806,5,8),(5769,5,9),(5959,5,10),(5833,5,11),(5853,5,12),(2903,6,6),(5808,6,7),(5775,6,8),(5764,6,9),(5965,6,10),(5818,6,11),(5868,6,12),(3280,7,7),(6673,7,8),(5361,7,9),(7217,7,10),(5439,7,11),(5813,7,12),(0x979a9,7,20),(0x2608e0,7,34),(0x18f28,7,46),(0x10b743,7,51),(3384,8,8),(5358,8,9),(7227,8,10),(5317,8,11),(5734,8,12),(0xb5591,8,49),(2952,9,9),(5467,9,10),(6017,9,11),(5890,9,12),(3260,10,10),(5088,10,11),(5502,10,12),(0x6db6f9,10,36),(0x694a6,10,44),(0x1e464c,10,45),(0xb2efb,10,51),(2989,11,11),(5889,11,12),(2912,12,12),(0x63d08,13,34),(0x19e454,13,36),(0x55e74,13,46),(0x4bbf3,14,46),(0x24b03,15,34),(0xaeb5a,15,44),(44553,15,45),(0x23c94,16,34),(0x1d496,16,52),(0x3d172,18,49),(0x6cacf,20,24),(16385,20,34),(22908,20,43),(0x6d8d4,20,49),(45030,22,29),(0x25650,22,49),(0x737c4,22,51),(44950,24,29),(19306,24,39),(24620,24,44),(0x1ac87,24,45),(0x79316,24,46),(0x97dab,24,51),(0x2d7ba,24,52),(0xc6e25,24,53),(41820,25,46),(0x5f40a,27,45),(0x45867,28,45),(0xc4158,29,34),(0x61833,29,40),(16445,29,43),(0x21e0b,29,45),(0xaee4c,29,49),(0x630c1,29,51),(0xaf0a4,29,52),(41164,31,34),(0x3f94e,31,49),(0x13afdf,34,36),(0x8aa7a,34,37),(42565,34,38),(13639,34,41),(0x6722e,34,51),(63396,36,43),(0xf3f63,36,45),(0x2fea9,36,49),(71399,36,51),(0x197ec5,36,54),(26566,37,43),(0x22ffee,37,45),(0x102ba0,37,52),(18443,39,50),(0x1ab0c,39,52),(13390,40,49),(25828,42,48),(41982,43,51),(24717,43,53),(0x168f1e,44,45),(0x419dc1,44,49),(0x29622,45,48),(81012,45,52),(0x738f8,45,53),(0x2a795,46,48),(0x6f749,46,51),(0xea6c6,46,54),(0x491fb,48,48),(0x841b9,49,52),(0x1a6c1,51,51),(0xa02e8,51,54),(0x7f116,52,54),(0xc46d0,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1354,![40,-9,10,-30,-27,6,6,16,12,8,-35,-5,-9]),(1403,![2,12,12,14,4,-1,-1,-31,-34,13,-40,16,4]),(82165,![1,0,-2,-1,0,1,1,2,-4,-3,0,1,4])]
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
theorem conclusion : AffineWireTree.Solves t1431 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1431

namespace W113Vega13.C04.N1432
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1432.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xbcbe9ca,0x111011000211,[.raw 2 0x3575ff5 17 0xa34052d0a23041b0418020d0f0d012c02]⟩,⟨2,0x1415e17d,0x1000100111200,[.raw 2 0x1fdf57f 17 0x12c020a34052d0a23041b0418020d0f0d]⟩,⟨2,0x4b7016c,0x110012000111,[.raw 2 0x35f7fd5 15 0x132020136012e012d022c0125020b]⟩,⟨2,0x1f8c60b,0x1110012000111,[.raw 2 0x15f7fd5 12 0x132020c040136012d012c06]⟩,⟨2,0x27e523c,0x1110012001111,[.raw 2 0x15f7f55 12 0x132012d012c020c08013602]⟩,⟨2,0x2538c,0x1110010201111,[.raw 2 0x15f7f55 14 0x133012d012c020b02000a013602]⟩,⟨2,0x2710c34,0x1110010201110,[.raw 2 0x15f7f57 14 0x133012d012c020b080136020004]⟩,⟨2,0xaf31d79,0x101101210001,[.raw 2 0x375ddfd 29 0x5340a310530052d0a22021d021b041802120a000f150133012d012c06]⟩,⟨2,0x33d1bca,0x1010010201110,[.raw 2 0x1df7f57 29 0x133012d012c0605340a310530052d0a22021d021b041802120a000f15]⟩,⟨2,0x1e74c04,0x110012001111,[.raw 2 0x35f7f55 12 0x132012d012c060136020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1432.length) := [(0x48aea,0,0),(0x914bf,0,1),(0x91414,0,2),(0x914c6,0,3),(0x914b9,0,4),(0x91363,0,5),(0x913b1,0,6),(0x9167a,0,7),(0x91705,0,8),(0x9126c,0,9),(0x915ca,0,10),(0x91503,0,11),(0x9148c,0,12),(0x4107431a,0,45),(0x48a63,1,1),(0x9154f,1,2),(0x9151f,1,3),(0x9147b,1,4),(0x913f8,1,5),(0x91376,1,6),(0x91552,1,7),(0x91380,1,8),(0x91451,1,9),(0x9152d,1,10),(0x91444,1,11),(0x916c5,1,12),(0x48be3,2,2),(0x914d2,2,3),(0x913a4,2,4),(0x912f6,2,5),(0x91260,2,6),(0x915af,2,7),(0x9152e,2,8),(0x91265,2,9),(0x91666,2,10),(0x915bf,2,11),(0x9147a,2,12),(0x48b2c,3,3),(0x91650,3,4),(0x91384,3,5),(0x91390,3,6),(0x913b3,3,7),(0x91312,3,8),(0x9149b,3,9),(0x9117c,3,10),(0x91715,3,11),(0x916a4,3,12),(0x48b23,4,4),(0x913f1,4,5),(0x913d8,4,6),(0x914c6,4,7),(0x91423,4,8),(0x914c9,4,9),(0x912ae,4,10),(0x91509,4,11),(0x8da99382,4,12),(0xa59e9f,4,16),(0xd55dc3fe,4,34),(0xa6c724fe,4,36),(0x48b3d,5,5),(0x916b9,5,6),(0x9123e,5,7),(0x913d6,5,8),(0x9160a,5,9),(0x91315,5,10),(0x9139a,5,11),(0x911c1,5,12),(0x48b8a,6,6),(0x91271,6,7),(0x91419,6,8),(0x9165b,6,9),(0x91341,6,10),(0x913e0,6,11),(0x911f1,6,12),(0x48b96,7,7),(0x914bf,7,8),(0x913b2,7,9),(0x917bb,7,10),(0x91233,7,11),(0x91815,7,12),(0x24069d27,7,20),(0x370939a8,7,53),(0x48c0f,8,8),(0x90f39,8,9),(0x91613,8,10),(0x91902,8,11),(0x9118a,8,12),(0x48e12,9,9),(0x91356,9,10),(0x90d39,9,11),(0x91855,9,12),(0x48b9e,10,10),(0x913c1,10,11),(0x9145a,10,12),(0x20f1795,10,43),(0x48f57,11,11),(0x90ee7,11,12),(0x7df03fee,11,46),(0x136cf7ca,11,52),(0x48e29,12,12),(0x259fbd1fe,12,52),(0x3c657d8c,12,54),(0x845297c,13,22),(0xeb13a35,13,34),(0x4fcd24ee,13,36),(0x83db05d,13,44),(0x544687f,14,46),(0x11d642ee,15,36),(0xa3dbcb4,16,24),(0xbe67d7,16,43),(0x95c60d8,16,44),(0xa7fce8c,18,49),(0x36af558,18,52),(0xd4b336a,20,34),(0x1a338384,20,49),(0x8202b4f,20,51),(0x5ae0db7,21,45),(0x2a60d445,22,45),(0x1f309a0,22,49),(0x5d6b89a,23,29),(0x3402f5ce,24,34),(0x2cfb0f14,24,36),(0x2684a539,24,46),(0x1f552677,24,52),(0xa1d07cc,24,53),(0x22da7f6b,27,45),(0x21693af5,29,36),(0x1abc79a,29,43),(0x2140ab25,29,45),(0x17277b08,29,47),(0x2cbd56c4,29,48),(0x9bcccf3,29,49),(0x8e069d9,29,50),(0xc72a7e,29,51),(0xca504ae,29,52),(0xf56a8c1e,34,36),(0x247a0ad,34,38),(0xa1d27a,34,41),(0x4a1f9f1d,34,46),(0x1bcd4ea2,34,47),(0x8a177e2d,34,51),(0x2d9c9d2c,34,53),(0x16d68b5,34,54),(0x247d192,36,43),(0x14ef7fab,36,45),(0x6355c67,36,49),(0x375f923a,36,52),(0x931caf,37,43),(0xdce582e,37,46),(0x1090e83,39,52),(0x776a7e4,40,45),(0x2f3c4ea,42,45),(0xd45335,43,51),(0x26f5483,43,52),(0x15b3451d,44,45),(0x1647bd89,44,51),(0x130e547a,45,46),(0x1de7134c,45,48),(0x50f49a05,45,52),(0x4e5afda3,45,53),(0x35612767,46,49),(0x6301568a,49,53),(0x4605528,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x12ca6b,![40,-17,4,-39,-18,12,12,15,1,13,-25,-6,-6]),(0x91287,![5,10,25,-14,-13,-22,-22,40,24,-15,36,-19,6]),(0x57004,![28,-1,-15,4,17,-6,-6,2,-13,-8,5,0,40]),(0x2d6ac,![19,-7,-10,3,6,1,1,-4,29,-40,0,34,-19]),(0x71fe9,![5,3,13,31,17,-18,-18,-5,1,-25,-2,40,16]),(0x24eda6,![16,-8,-7,-40,-8,15,15,-2,-22,24,-34,8,-1]),(0xfac52,![31,-16,-16,20,28,1,1,-34,-21,-25,-1,40,33]),(0x6fa01f,![1,-5,10,-15,-13,6,6,-14,15,-24,8,32,-40])]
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
theorem conclusion : AffineWireTree.Solves t1432 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1432

namespace W113Vega13.C04.N1434
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1434
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1434.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x256396aee8ad5dfc0d4cc4,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13602012f020904]⟩,⟨2,0x3e298b47e988615dff3118,0x1110010000121,[.raw 2 0x15f7fdd 32 0x1360228352833732f412e192d022b19280a20241d04190a1810171e14018c1b]⟩,⟨2,0x290a697332de6742a1e576,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13602012802]⟩,⟨2,0x2e272cec258cb9ff1df874,0x211011001011,[.raw 2 0x3d75f75 12 0x12d0201360131012c020908]⟩,⟨2,0x2885549a6c5467712b4522,0x1001010200110,[.raw 2 0x1f77fd7 21 0x1360235012e012c0125020b0136012f0128020a08]⟩,⟨2,0x84c40394404b18e8ceb72,0x1000100211100,[.raw 2 0x1fdfd5f 25 0x12c021935193205310a2f282d012a022932230a1c06165a15]⟩,⟨2,0x9acd547464f4bba8abc892,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c021e353c341e321e2d01260c1c161b0a1a0e180c0e0c0d019117]⟩,⟨2,0x384e8e3c96d2d477389490,0x110001000211,[.raw 2 0x35fdff5 24 0x13402012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x5e670c68a15edefb1f8320,0x101101010021,[.raw 2 0x375ddfd 25 0x53605350531052e021f041d021802120a110133012d012c06]⟩,⟨2,0x2efb07a00018cc638338a2,0x1010010200110,[.raw 2 0x1df7fd7 31 0x133020536053505340531052f052d0528021f021d041c021a04180612191b]⟩,⟨2,0x52884ed9a1a1603c2c12c,0x1010010100120,[.raw 2 0x1df77df 25 0x1330205360535052f052e052d052c021f041d021802120a15]⟩,⟨2,0x20987736deaf8e79f9ee60,0x1010010101120,[.raw 2 0x1df775f 25 0x133012d012c06053605350531052e021f041d021802120a11]⟩,⟨2,0x29c99afa6025005e1f3e2c,0x110002000111,[.raw 2 0x35fffd5 32 0x134024b337d31642e4b2d0127042632240a1f0a1d32183c1714140a0d01fa1b]⟩,⟨2,0x229a1c4ce30f86c8b315fc,0x100110200110,[.raw 2 0x37d7fd7 31 0xa360f350531052f0a24021f021d0218021202100f150130012d012c020a08]⟩,⟨2,0xf37b475767e7c6aa27d2a,0x110110200110,[.raw 2 0x35d7fd7 27 0x535053305310a22021f021d021b0210020f0f130130012d012c06]⟩,⟨2,0x714a44e27273301644a0c,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013002]⟩,⟨2,0x2777d1430d0ba51482c3c,0x1101111020,[.raw 2 0x3f5d57f 32 0x28352833732f412e192d022b19280a20241d04190a1810171e14018c1b013602]⟩,⟨2,0x886ab41a43e4b4b4c3c,0x101101210001,[.raw 2 0x375ddfd 31 0xf360a3505320f3105300a28041d041c021b041806121e170133012d012c06]⟩,⟨2,0x3f2a043fd63e2f08c867b8,0x1100001010021,[.raw 2 0x17fddfd 25 0x1360131012e060a35052d0a240221021c021804140a0a0f11]⟩,⟨2,0x1bc1df038d363cc2f22bfa,0x1001001011021,[.raw 2 0x1f7dd7d 23 0x12e020535053305310a22021f021d021b0210020f0f13]⟩,⟨2,0x5c7acd51d2d1bf343e54c,0x10110101120,[.raw 2 0x3dd775f 20 0x135012d012c0224020a0a01360131012e020908]⟩,⟨2,0x6277b2e161e64965b5f58,0x101011200011,[.raw 2 0x3775ff5 32 0x37366e351e3450316e2d012a0a243222081f14190c17201201a019012c020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1434.length) := [(0xd525f4bf0b6963c461912,3,38),(0xb0d09ee9dbfc4a9737b58,3,39),(0x34e83682c983b39698f1c6,10,38),(0x89d7953770bded8d78e38,10,39),(0xe007192599e601e3f3f904,13,46),(0x5c51c75d54a3663917704,15,15),(0xafcdce8d8ed172fdaa0992,15,47),(0x7c64d1c0062f79080c9c00,16,54),(0xd4232ed7e65d983d289fc0,17,44),(0x6379517e8fa58375822136,18,47),(0xb6144ecee0f098b3ca1ec0,18,49),(0x566ce7516891a605abc16e,19,54),(0x1ccd4a2ec83875b5cee1c0,20,24),(0x40576e1cde04cfcdbcacd0,20,31),(0xc4fd80ae40b091daf33064,20,53),(0x8baafee092c48b341976b6,21,45),(0x2cd0665e7b374c1272a196,21,51),(0x707bb6333ac9660992016e,22,51),(0x26f9fec36c00dec1366f42,23,51),(0x16f8efc4eb160d94a93df2,23,53),(0x5f358271dbff5231adf038,24,29),(0xe6412a1572bfb331856fa,24,39),(0xac27e835091b226987d1a,24,41),(0xdb330447e836a152faa9d4,24,46),(0x35fed10d50438f7fe5bf36,24,49),(0x6e477ae5245d0effb39a34,25,48),(0x147fa458c941c84c10824e,26,46),(0x43c0b265831e76a59b5ce2,26,48),(0xb2ceff089bb628ef225fd0,26,54),(0x56a34bde6df4b064023fb4,27,29),(0x40dc7887246a69fc3ad0d8,27,51),(0x639e6141e0a9004cea153e,28,47),(0x1d4b8ef92b49d021a3357a,28,49),(0x57e4625bfda817fe745476,28,52),(0x32dcfb317ee6765d3bb5a8,29,29),(0x278deb1c43fd72b3344b98,29,31),(0x3daec0490bed83b986dd4,29,38),(0x974cb4f2578be4374d774,29,43),(0xf4b6ba7dc0190f90d0fe32,29,49),(0x11df21d42b540a8d6317b4,31,31),(0x95a12b92cd3ee63eaf17e,31,45),(0x6100f8949cb6d66d61298a,31,51),(0x7cc346679480cd0f826c40,32,54),(0x129eb86099ae1b98891f0,33,39),(0xe2504c771c0a891e8f5d4e,33,45),(0xb6b59ccecbddead3683608,33,49),(0x41d3c8e27f26e23af6dbf4,36,38),(0x3e5b0d5bea462665a14668,36,41),(0x87bac2a2f27b67cb86ada,36,43),(0x189d8174e68946cbb27c07,38,44),(0xd9d623c7ad62c7902f2ed,38,52),(0x147bbf18e20b9280c2ccc6,38,53),(0xe222b96eb08cb38c1a022,39,45),(0xdf75527954d05b0ba87ad,39,46),(0x2beb7e8f6285193167bc16,39,52),(0x372c4b369fa6c3b5f287db,39,53),(0x567927680b8892ff66528,39,54),(0x2f24d9650f4d5efc3e4c3,41,46),(0x160999884d6982920e4d0b,41,48),(0x4f9aad420e0014d08a904,41,53),(0x8fb739de8f88deed99d42,41,54),(0x1f2895bc0b0ec257c48354,42,45),(0x7e04a9542f28357ceb99,42,48),(0x13688c4fb15c9483f12309,42,49),(0x2295a5e5108d7800b143a2,42,52),(0x595853c5345bdb95773d7,42,53),(0x2d634d4ffb6a28785c14ab,43,44),(0x1f2d0f224031c07d139322,43,46),(0x407935c5772af3b479701c,43,49),(0x4cc423690be79ea13be4dc,43,54)]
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
theorem conclusion : AffineWireTree.Solves t1434 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1434

namespace W113Vega13.C04.N1436
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1436
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1436.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xb54f2216829e1,0x111011020011,[.raw 2 0x3575ff5 10 0x137020a020706012c02]⟩,⟨2,0x90e843e278f0a,0x111011000211,[.raw 2 0x3575ff5 29 0x193705350a341e32052d0126021c0c1b04180a16020e020d4619012c02]⟩,⟨2,0x33037effa36dd,0x111001020011,[.raw 2 0x357dff5 10 0x137020a04012c020704]⟩,⟨2,0x1a2ff0fc5593a5,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040137020a04]⟩,⟨2,0xca0d79e893de,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩,⟨2,0xc4a3186994217,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c02193705350a341e32052d0126021c0c1b04180a16020e020d4619]⟩,⟨2,0x26b2093f46625,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020137020a020706]⟩,⟨2,0x8869ca4530939,0x110012000111,[.raw 2 0x35f7fd5 13 0x132020136012e012c01250209]⟩,⟨2,0x76b4cbd771f57,0x101001010021,[.raw 2 0x377ddfd 27 0x1370205360f33052e14240221021f0217021606140410020f2317]⟩,⟨2,0x19409b4118d9c1,0x110001000211,[.raw 2 0x35fdff5 24 0x13402012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x558ac658fc479,0x1001010101120,[.raw 2 0x1f7775f 16 0x135012d012c020c0801370224020a06]⟩,⟨2,0x7cb61215c5717,0x1010110101120,[.raw 2 0x1dd775f 27 0x5360f33052e14240221021f0217021606140410020f2317013702]⟩,⟨2,0x3b28f57337f67,0x101101010021,[.raw 2 0x375ddfd 27 0x19370535052e1e24061d041b04180412021023130133012d012c06]⟩,⟨2,0xfbdc2e87be37e,0x1102111000,[.raw 2 0x3f5f57f 8 0x136020132020c04]⟩,⟨2,0x18496ec7ee2f5,0x1010010101120,[.raw 2 0x1df775f 27 0x133012d012c0619370535052e1e24061d041b0418041202102313]⟩,⟨2,0x60d4a8f3e46bf,0x1110010200110,[.raw 2 0x15f7fd7 8 0x133020b04012802]⟩,⟨2,0x16a2c1e5a42c3,0x1011010200111,[.raw 2 0x1d77fd5 30 0x32333230012b012a32220a1d141b0a1828160a0f0a0d3200019619012f02]⟩,⟨2,0xfce69ec7098d4,0x101101210001,[.raw 2 0x375ddfd 27 0x5370a3105300a22021c041b021802120a0014130133012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1436.length) := [(0xed40321b700aa,0,15),(0x3a666b7edf33f8,3,16),(0xd16f6fc865530,3,18),(0x23acf59118b83c,9,48),(0x56c05c03dcade0,10,29),(0xccaee8e5313e0,11,15),(0x517dd4188b036,11,43),(0xc97c9f9f611cb6,12,13),(0x54b51aa39bef2,12,26),(0xae62c5002a3a1,12,43),(0x51d51495e8278,13,14),(0x49337a31a64a0,13,29),(0x1db05befd9b2,14,22),(0x34706b40cb23c,14,48),(0x11403bd17a5cf7,14,51),(0x185bda10b32cee,14,52),(0x22d2cc7cb16311,14,53),(0xadb34e3a43736,15,16),(0x9b1d0beefc3a2,15,34),(0x40c411969a4e10,15,36),(0x21d32a656429b1,15,44),(0x267daf0caf7f53,15,45),(0x7453aded0ccbf6,16,44),(0x15dc4a9f8e243f,16,52),(0x49bce3fdd16b8,17,44),(0x11b91679802b7c,18,46),(0x42c1bb28ba93b0,18,47),(0x3234f347f78a4f,18,48),(0x5c60af3f7d7afc,18,52),(0x45d08234d3f0a,18,53),(0x40dcefa02f83e,18,54),(0x2aa53c01e44401,20,45),(0xe27460fc7269b,20,49),(0x15a27a00b39e62,20,51),(0x29d021450c7438,20,53),(0x41966174512419,20,54),(0x4bf32d81fb298,22,22),(0xa827a7bd2294,22,37),(0x33df3bcd26c6bf,22,45),(0x103fde2709281a,23,34),(0xf9ddc7df35947,23,45),(0x5aed7dd9f1040,24,24),(0x5a091c093e184e,24,34),(0xa8dd08c5e72a3,24,44),(0x74377bacb4af4,24,48),(0x116b99f58214e4,24,53),(0x9822cab442a04c,27,36),(0x201cf9f866aca4,28,36),(0x5b9bbeed9a08a,29,29),(0x1c73b4b44ad172,29,36),(0x41764c9ebbc176,29,46),(0x219684e818204d,29,47),(0x324b07efa8f0b0,29,49),(0xe92043d85ba92,29,51),(0x398f9326f0cebd,29,52),(0xc20a8dfd2e614,31,34),(0x1f1cf9fea07209,31,45),(0x3f21a0cb295a50,31,52),(0x2f79d15ef0ea50,33,34),(0xd3f3dcce935a3,33,45),(0xd3cbc5c2f605,34,38),(0x1107dc06b8787e,34,41),(0x36935b0f976f7,34,43),(0x4e656fac08d9d,36,38),(0x60780de49232e3,36,53),(0x7773aa54555d,38,52),(0x25969988c94a8,39,52),(0x9f8a0ae2d0298,41,45),(0x3cb3bd1fc406b,41,52),(0x31845d1269e89,42,52),(0x2c8676aa0abab2,44,47)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t1436 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1436

namespace W113Vega13.C04.N1437
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1437
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1437.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1a039d86e44b1fe49aa,0x111011000211,[.raw 2 0x3575ff5 28 0x1e353c341e321e2d01260c1c161b0a1a0e180c0e0c0d019117012c02]⟩,⟨2,0x290880bb71d02eb1f76,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c021e353c341e321e2d01260c1c161b0a1a0e180c0e0c0d019117]⟩,⟨2,0xa66acaf7d4e25a50ae,0x1010110201100,[.raw 2 0x1dd7f5f 31 0x137022d352d345a312d2d012b018223221d021c241a0a131a120a0d01b419]⟩,⟨2,0x13bb2d917ae016ad86,0x110012000111,[.raw 2 0x35f7fd5 13 0x132020136012e012c01250209]⟩,⟨2,0xd472ee104e8ae627aa,0x110001000211,[.raw 2 0x35fdff5 24 0x13402012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x4d560b9bd3b5bbed46,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813013402]⟩,⟨2,0x8b5f582029d49f1eac,0x1001010200110,[.raw 2 0x1f77fd7 12 0x135020c04012f020a020006]⟩,⟨2,0xf60df9711132103928,0x101001010211,[.raw 2 0x377ddf5 27 0x5351e340a310a2e052d041d021a0c18020d140b0a001417013702]⟩,⟨2,0x526cc98925d2401c7e,0x1110110201100,[.raw 2 0x15d7f5f 16 0x137020b0401350131012e020a02000a]⟩,⟨2,0xe39b75785ec48228c,0x110110100120,[.raw 2 0x35d77df 23 0x535053305310a22021f021d021b0210020f0f13012e02]⟩,⟨2,0x8c130b656d15a79b84,0x1001102111000,[.raw 2 0x1f5f57f 13 0x136012e012c01250209013202]⟩,⟨2,0x3acd80dbbe218887b2,0x1102111000,[.raw 2 0x3f5f57f 8 0x136020132020c04]⟩,⟨2,0x3248195aca9a845be2,0x1010110101200,[.raw 2 0x1dd777f 27 0x1370205351e340a310a2e052d041d021a0c18020d140b0a001417]⟩,⟨2,0xb7f78bdfe068a8930,0x1001210011,[.raw 2 0x3f7ddf5 16 0x1350131012e020a02000a0137020b04]⟩,⟨2,0x6c1e173ac626aad034,0x10110100120,[.raw 2 0x3dd77df 12 0x1350224020a06012e020b04]⟩,⟨2,0x3f8424a808a3fbd716,0x1010010201110,[.raw 2 0x1df7f57 29 0x133012d012c0605350a310530021d021c021b021802120a0b14001415]⟩,⟨2,0x7f7fdd615dbde448fa,0x1010010201111,[.raw 2 0x1df7f55 14 0x1370132012e0222080131020904]⟩,⟨2,0x2bed4b29ebad43458e,0x110112001110,[.raw 2 0x35d7f57 13 0x192d012b012632241909013002]⟩,⟨2,0x219dce93ac5f04f796,0x110112100100,[.raw 2 0x35d77df 38 0xb9137048d350bc3320b9131172a022928262820141f01be1c01be1b1417140f13dd1b012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1437.length) := [(0x4001c92ac31822c496,0,41),(0x3a0dc2ff356d7cc5dc,0,42),(0x549f83ccaeeffc4ce48,11,18),(0x177275390a43332ff4,11,33),(0x105b7d371bb2295822,11,43),(0x6efed275cba123894b8,12,13),(0x4044b3742cd4bdb404,13,18),(0x4bbd2cb8872bd3bd7d0,13,34),(0x452fc2e6da3bb4e1f8a,13,46),(0x1b4956b6df2da0caafc,13,52),(0xf2a00bfc564bc20870,14,46),(0xbddc2d34530158a570,14,52),(0xb4c9f178421590dba0,15,16),(0x25ba4c852d17dd4c29c,15,34),(0x1ad5853bf8585ad09ba,15,44),(0x62a6d8fe49b8d7dfe,16,43),(0x86dd4bfee99369484a0,16,44),(0xd64449a64a49ffc6e0,16,47),(0x238433c4b7079e4c5ca,16,52),(0x1b9446931979eaa4eb4,17,46),(0x16fac49fdf65e9cdd8,17,49),(0x195b9b285935414154,18,18),(0x24ed77a8eb6c7514046,18,45),(0x278eaf6dfd1d49a6806,18,46),(0x41756e72fae50ee9512,18,48),(0x3ffce1a1bf26a34db68,18,49),(0x5bd7e002925ecd50fda,18,52),(0x205fa1b2d3d8984faa6,18,53),(0x149e7d93535d284ab22,20,53),(0x5c87f1cce2f9c7ebbd0,22,36),(0x599208d253adddc0044,22,45),(0x2385be8e4b571be93f0,23,34),(0x25f56e1bd998d516822,23,45),(0x1a1c1bbb78c2870ce02,23,53),(0xae5dd05665f474d1144,24,34),(0x55e867944c229d0e88,24,46),(0x1b7dd7e6b61e911546,24,48),(0x1716869ed075efc85e0,24,49),(0x10bf278b5537a99156,24,52),(0x3870360ba79e688a8de,24,54),(0x3329317a9fa355278bc,26,34),(0x57080cfbb5ed9f28c8,26,36),(0x28dee1b1758755edb88,26,46),(0xf92d4a13623e64e9b4,27,36),(0x45dd8d61a5b985f91e,27,52),(0x23443736623ef9914,28,29),(0x9dc19009598ba1e2f0c,28,36),(0x2d9dc4b5873d32588e,28,45),(0x1ebe4de9d4918136b00,29,31),(0x4b8e7c406072900f984,29,40),(0x1bb03dd796f02a57430,29,49),(0x196853cccb64a9e3b5e,29,53),(0x5f802b77c57376146e,29,54),(0x67294a4a227fc03980,29,55),(0x47aa7176c77ccbe1e1c,31,34),(0x29c7eba680a61acb6fa,31,45),(0x2b5432ec4e1b8cd2250,31,52),(0xaac1764fa6b344bd26,33,45),(0x3cc88579f8964e77ec,34,41),(0x35abd6180432a9466e,36,43),(0x71fea6ba5bb2a10aa06,36,50),(0x440acd0d47e6d09b11,38,45),(0x2c56f786f48ded722e,39,45),(0x1485e6a4ff387d09de,39,49),(0x12c78dc85e3fb7cc9f,39,52),(0x7deb0e1986d4ed4ee1,42,45),(0x878de2ce1078c74a34,42,52),(0xe0a990d8b22989752f,42,53),(0x2b23863368c8953c86,43,46),(0x200348f4eeeb71f0ca,43,49),(0x238a14bf1191f54a03,43,53),(0x48592cf3aeeae786fa4,44,47),(0x572a08dbce0081ebeaf,46,53)]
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
theorem conclusion : AffineWireTree.Solves t1437 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1437

namespace W113Vega13.C04.N1440
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1440
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1440.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x4bcaa,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x696e4,0x1210010001111,[.raw 2 0x1df7f55 8 0x136020131020904]⟩,⟨2,20624,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13502012f02]⟩,⟨2,96777,0x111011000211,[.raw 2 0x3575ff5 8 0x132020904012c02]⟩,⟨2,53822,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13302090401360131012806]⟩,⟨2,86493,0x101101211001,[.raw 2 0x375dd7d 25 0x3731322d022b021f181c021b041a141818125a007315013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1440.length) := [(1735,0,0),(6814,0,1),(8560,0,2),(8142,0,3),(7425,0,4),(7706,0,5),(6697,0,6),(5045,0,7),(6321,0,8),(7898,0,9),(6782,0,10),(6213,0,11),(5670,0,12),(0x17f821,0,29),(0x990e9,0,49),(0x449bfb,0,51),(3178,1,1),(6919,1,2),(7799,1,3),(6383,1,4),(6653,1,5),(7523,1,6),(7112,1,7),(7067,1,8),(6568,1,9),(7360,1,10),(7941,1,11),(6473,1,12),(2986,2,2),(6558,2,3),(6490,2,4),(6405,2,5),(7087,2,6),(8153,2,7),(7162,2,8),(6101,2,9),(7287,2,10),(7270,2,11),(7760,2,12),(2404,3,3),(6876,3,4),(7312,3,5),(5700,3,6),(7735,3,7),(6824,3,8),(7213,3,9),(5811,3,10),(5290,3,11),(8290,3,12),(0xb3686,3,24),(0x19255,3,38),(3244,4,4),(7071,4,5),(7117,4,6),(7305,4,7),(7135,4,8),(7036,4,9),(6797,4,10),(7350,4,11),(6598,4,12),(0x1c3c8c,4,51),(3067,5,5),(7534,5,6),(7017,5,7),(6862,5,8),(6087,5,9),(7353,5,10),(7684,5,11),(7210,5,12),(2936,6,6),(6755,6,7),(7092,6,8),(7763,6,9),(6383,6,10),(5638,6,11),(6748,6,12),(2742,7,7),(6226,7,8),(6863,7,9),(6722,7,10),(6883,7,11),(6535,7,12),(0x391a6,7,51),(0x1b3a72,7,54),(3245,8,8),(7156,8,9),(6443,8,10),(6668,8,11),(6869,8,12),(3041,9,9),(7616,9,10),(8307,9,11),(6546,9,12),(2601,10,10),(5891,10,11),(7441,10,12),(43346,10,43),(0x8f0df,10,51),(0x3ceacd,10,52),(2066,11,11),(7662,11,12),(2991,12,12),(0x287f7,12,43),(35652,13,22),(62971,13,34),(0x109a3d,13,36),(0x543e2,13,44),(8468,13,46),(26817,13,54),(0x9457d,14,34),(0x5491c,14,45),(49667,14,48),(18170,20,24),(0x5e436,20,50),(18790,22,24),(0x687e2,22,49),(0x926c6,22,52),(62352,24,29),(0x19ec5b,24,36),(0x5f617,24,44),(0xe2a5f,24,46),(0x27230,24,51),(0x2e7a8,24,52),(0x47e0e,28,49),(0x2fb62,29,34),(0x8a9da,29,40),(43354,29,43),(0xbd666,29,45),(83774,29,48),(0x139901,29,49),(0x24dd9,29,50),(0x7d49e,34,36),(0x10f82a,34,49),(0xf88b0,34,52),(0x502b5,34,53),(0x1eacbe,35,36),(0x2c9d88,36,45),(0x1408cc,36,50),(0x38933,37,40),(61468,37,43),(0x8a8f0,37,45),(19354,38,45),(1273,39,43),(19702,39,48),(64619,39,50),(0x955f2,40,49),(0x60d8b,40,51),(8826,43,44),(33069,43,51),(13746,43,52),(0x426ad1,44,49),(0x9eb1b,44,51),(0x2a5d37,45,48),(0x343f5,45,53),(0x86eb7,46,48),(0x8eeec,46,49),(77942,46,50),(0x81b87,46,53),(0x178ab7,46,54),(0xb9ab6,48,48),(0x9af8f,48,49),(0xa31c4,48,53),(72546,48,54),(0xa5b06,50,51),(0x1e20f,50,52),(0xdab1f,51,54),(0xa1234,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(293,![40,8,-22,-37,-10,12,-21,31,19,4,-10,-11,4]),(1681,![14,5,-8,3,18,-22,14,-3,-16,-16,-30,-4,40]),(300,![29,-19,-33,16,-9,-20,39,17,10,-19,29,40,-13]),(47345,![1,-1,1,-1,-2,1,1,0,-1,1,-4,2,0]),(1350,![7,-12,7,-5,-24,8,10,1,-10,9,-40,17,-1]),(2341,![40,10,-20,-34,2,-9,-2,20,-2,1,-7,-20,33]),(769,![1,-24,-3,25,-17,3,3,40,17,23,10,-17,-1]),(3037,![30,-13,-8,16,-3,-16,7,7,8,-28,15,40,1]),(802,![8,2,-27,-24,1,-4,25,-9,16,25,9,6,-40])]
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
theorem conclusion : AffineWireTree.Solves t1440 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1440

namespace W113Vega13.C04.N1442
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1442
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1442.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1a4244f6,0x1000100111200,[.raw 2 0x1fdf57f 32 0x12c0201963601963502ac3201962d062b01263c1c0a1b0a1a32183c0e03db17]⟩,⟨2,0x2641fdd,0x111011000211,[.raw 2 0x3575ff5 32 0x1963601963502ac3201962d062b01263c1c0a1b0a1a32183c0e03db17012c02]⟩,⟨2,0x2e47f0f,0x1000200111100,[.raw 2 0x1fff55f 12 0x12c0201360135012d022408]⟩,⟨2,0x36ad17c,0x111211000011,[.raw 2 0x3575ff5 12 0x1360135012d022408012c02]⟩,⟨2,0x3bb89fc,0x1112010000111,[.raw 2 0x15f7fd5 10 0x135020136012d012c06]⟩,⟨2,0x36828c9,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13502012f02]⟩,⟨2,0x8bcc7d,0x1110210001111,[.raw 2 0x15f7f55 12 0x135012d012c022408013602]⟩,⟨2,0x48476dd,0x110012000111,[.raw 2 0x35f7fd5 15 0x132020136012e012d022c0125020b]⟩,⟨2,0x1dde5aa,0x101101210001,[.raw 2 0x375ddfd 14 0x13501310128060133012d012c06]⟩,⟨2,0x71e4510,0x101101011021,[.raw 2 0x375dd7d 29 0x14370f350f31142f0f2e142d012b081f081d08180212020d2819013302]⟩,⟨2,0x374f3c8,0x1010010201110,[.raw 2 0x1df7f57 14 0x133012d012c0601350131012806]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1442.length) := [(0x799c9,0,0),(0xf3178,0,1),(0xf318a,0,2),(0xf3158,0,3),(0xf332c,0,4),(0xf3324,0,5),(0xf32f3,0,6),(0xf3275,0,7),(0xf3234,0,8),(0xf3223,0,9),(0xf3343,0,10),(0xf32a8,0,11),(0xf330b,0,12),(0x9d583a2a,0,45),(0xd3798ad,0,49),(0x79acf,1,1),(0xf344e,1,2),(0xf32d0,1,3),(0xf3042,1,4),(0xf31c2,1,5),(0xf3279,1,6),(0xf3269,1,7),(0xf32ba,1,8),(0xf3283,1,9),(0xf31e9,1,10),(0xf32be,1,11),(0xf31e7,1,12),(0x799a4,2,2),(0xf3373,2,3),(0xf30bc,2,4),(0xf320c,2,5),(0xf32bd,2,6),(0xf329d,2,7),(0xf332e,2,8),(0xf32e3,2,9),(0xf320b,2,10),(0xf32de,2,11),(0xf3241,2,12),(0x79a33,3,3),(0xf3309,3,4),(0xf3209,3,5),(0xf3179,3,6),(0xf32e0,3,7),(0xf330d,3,8),(0xf330d,3,9),(0xf3194,3,10),(0xf3231,3,11),(0xf3232,3,12),(0x391100a7,3,15),(0x102c3b1d9,3,44),(0xd8bdd01,3,52),(0x799af,4,4),(0xf335e,4,5),(0xf3291,4,6),(0xf331f,4,7),(0xf32c3,4,8),(0xf331a,4,9),(0xf3353,4,10),(0xf32ce,4,11),(0xf3331,4,12),(0x1380ada88,4,36),(0xa126e087,4,55),(0x7993e,5,5),(0xf330b,5,6),(0xf323b,5,7),(0xf325c,5,8),(0xf324d,5,9),(0xf3287,5,10),(0xf3290,5,11),(0xf3286,5,12),(0x7990e,6,6),(0xf3292,6,7),(0xf31d9,6,8),(0xf323e,6,9),(0xf3352,6,10),(0xf3227,6,11),(0xf32ec,6,12),(0x7993f,7,7),(0xf32a1,7,8),(0xf3270,7,9),(0xf3214,7,10),(0xf327f,7,11),(0xf3248,7,12),(0x79931,8,8),(0xf32b5,8,9),(0xf3265,8,10),(0xf3226,8,11),(0xf325a,8,12),(0x79938,9,9),(0xf323c,9,10),(0xf3277,9,11),(0xf322a,9,12),(0x7992f,10,10),(0xf32af,10,11),(0xf3290,10,12),(0x1ce1188d,10,52),(0x79924,11,11),(0xf328f,11,12),(0x79944,12,12),(0x14d2bd7a7,12,35),(0xef7defe,13,44),(0x9ae5b9b,13,55),(0xb7f95bb,15,44),(0x354963f,19,45),(0xc38c557,21,45),(0x23c252b2,22,45),(0x415ea,23,45),(0x2a83555f,24,36),(0x1a9855b2,24,45),(0x183206bf,24,49),(0x2b9386b2,24,51),(0x2c1c55ab,24,55),(0x5bf21de,26,45),(0x2f0d9c,27,43),(0x20328a45,27,45),(0x17988d83,28,45),(0x294efc6f,28,49),(0x11b2f04c,29,34),(0x3fe5b03b,29,36),(0x2957272b,29,44),(0x2563cf39,29,45),(0xc0149f0,29,47),(0x9f4976a,29,50),(0x11d05792,29,51),(0x36ce108,29,52),(0x14967624,31,49),(0x6e13790,32,36),(0x6de927f,32,49),(0x967b572,32,51),(0x9bdab3,33,49),(0xec842e38,34,36),(0x822dc2,34,39),(0x271c0d7,34,43),(0x2a30e87f,34,55),(0x845daab8,35,36),(0x45f15d,35,39),(0xfa93824,35,46),(0x6caeda49,35,51),(0xb72656e,35,55),(0x243c05c,36,43),(0xb709e514,36,50),(0x551881,37,43),(0xdf884,38,43),(0x1fa756,39,43),(0x3a21b22,39,50),(0x7c7da3d,40,49),(0x2380a58,41,45),(0x1bd350b,43,49),(0xcfe20,43,51),(0x967995,43,52),(0x33ae08c,43,53),(0x19c2a20,43,54),(0x244ef051,46,46),(0x22410053,46,47),(0x12e793d1,46,48),(0x1a62ee16,46,54),(0x54e1c6fd,48,49),(0x3f864520,48,51),(0x71c50348,48,53),(0x14ac9300,48,55),(0x813487a,49,49),(0x3be196a2,50,51),(0x3402e385,50,53),(0x45ffa780,50,55),(0x95e00c7,54,54),(0x43c77f8e,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5952a8f,![0,0,1,-2,-2,0,1,2,2,2,0,-4,-3]),(43805,![24,-10,-13,-40,-1,11,16,-7,-13,-11,17,2,9]),(0x651deeb,![2,-2,2,-2,-4,1,2,-1,0,2,-1,0,-1]),(0x38cf056,![3,1,2,3,0,1,-1,-4,-2,-4,0,4,1]),(0x8fb7d,![3,15,18,-10,-24,20,-40,16,-19,5,34,-14,14])]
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
theorem conclusion : AffineWireTree.Solves t1442 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1442

namespace W113Vega13.C04.N1444
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1444
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1444.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x56f37,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c021e37193519321930192d012b0c1c0c1b021a0a18020e5517]⟩,⟨2,85460,0x1001102111000,[.raw 2 0x1f5f57f 35 0x1c83801fa364b3432304b2f02de2e7d2c022908270526141d0a1c3212058a1b013202]⟩,⟨2,16370,0x1112010000111,[.raw 2 0x15f7fd5 10 0x135020136012d012c06]⟩,⟨2,4411,0x1000200111100,[.raw 2 0x1fff55f 12 0x12c0201360135012d022408]⟩,⟨2,27888,0x1010010201110,[.raw 2 0x1df7f57 14 0x133012d012c0601350131012806]⟩,⟨2,37907,0x1011010200110,[.raw 2 0x1d77fd7 10 0x133020904012f020004]⟩,⟨2,65284,0x1011010200111,[.raw 2 0x1d77fd5 30 0x19354b336430022b022932220a1d281b0a184616140f320001fa19012f02]⟩,⟨2,0x20dc3,0x110012000111,[.raw 2 0x35f7fd5 35 0x1320201c83801fa364b3432304b2f02de2e7d2c022908270526141d0a1c3212058a1b]⟩,⟨2,32124,0x1110012001111,[.raw 2 0x15f7f55 12 0x1380132012e020b08013602]⟩,⟨2,2449,0x1110210001111,[.raw 2 0x15f7f55 12 0x135012d012c022408013602]⟩,⟨2,9386,0x1010010200110,[.raw 2 0x1df7fd7 25 0x133023731322d022b021f181c021b041a141818125a007315]⟩,⟨2,5539,0x2010110101100,[.raw 2 0x3dd775f 10 0x1380201350131012e06]⟩,⟨2,0x364e5,0x2101001010011,[.raw 2 0x377ddf5 10 0x1350131012e06013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1444.length) := [(14928,0,0),(29283,0,1),(28927,0,2),(30056,0,3),(30417,0,4),(29679,0,5),(29694,0,6),(30139,0,7),(29774,0,8),(29571,0,9),(30009,0,10),(29678,0,11),(30087,0,12),(0x18b41,0,29),(0x493bfc,0,36),(0x2e8bd6,0,49),(0x10834e,0,52),(15021,1,1),(29933,1,2),(29666,1,3),(29134,1,4),(29853,1,5),(29831,1,6),(30079,1,7),(29945,1,8),(29834,1,9),(29980,1,10),(29919,1,11),(30097,1,12),(14746,2,2),(30133,2,3),(29647,2,4),(29543,2,5),(29521,2,6),(31168,2,7),(30270,2,8),(28867,2,9),(30837,2,10),(29750,2,11),(30670,2,12),(14711,3,3),(29418,3,4),(29919,3,5),(29871,3,6),(29041,3,7),(29629,3,8),(30162,3,9),(29242,3,10),(29755,3,11),(29243,3,12),(14685,4,4),(30263,4,5),(30229,4,6),(28581,4,7),(29608,4,8),(30881,4,9),(28928,4,10),(29909,4,11),(29069,4,12),(0x2eec38,4,36),(0x2957f7,4,56),(14777,5,5),(29546,5,6),(29896,5,7),(29602,5,8),(29434,5,9),(29789,5,10),(29538,5,11),(29903,5,12),(14781,6,6),(29940,6,7),(29612,6,8),(29434,6,9),(29821,6,10),(29550,6,11),(29885,6,12),(14170,7,7),(29506,7,8),(30447,7,9),(28777,7,10),(29980,7,11),(28528,7,12),(14795,8,8),(29569,8,9),(29575,8,10),(29826,8,11),(29410,8,12),(0x2d1318,8,45),(14556,9,9),(30132,9,10),(29401,9,11),(30427,9,12),(14539,10,10),(29925,10,11),(28821,10,12),(2692,10,55),(47071,10,56),(14662,11,11),(29620,11,12),(0x20ed7a,11,46),(0x48a788,11,49),(14422,12,12),(0x83b4b,12,48),(0x60420,13,44),(16821,13,45),(0xb899a,14,45),(0x9e82c,15,34),(0x5e22c,15,44),(16211,15,46),(9851,17,34),(0x191ca,18,34),(7023,18,43),(0x30264,18,45),(0x41ca5,19,45),(0x51858,20,34),(31547,21,34),(0x19180,21,45),(0x40469,22,45),(0x28e42,23,45),(0x39a96,24,34),(0xe531f,24,36),(0x2c6a8,24,46),(0x18cd7,24,56),(0x3c98c,26,34),(0x91e2e,27,34),(0x6f7dc,28,34),(0x2601b,28,46),(0x36e3a,28,49),(0x5ed53,29,36),(0x1d855,29,44),(0x2fa98,29,45),(26658,29,50),(13827,29,52),(0x24357,31,45),(30414,32,49),(16363,34,42),(0x5879f,34,44),(0x256582,34,53),(0x3b55d4,34,56),(0x351c18,35,46),(0x1b987,36,43),(0x201f1c,36,45),(0x189d3a,36,48),(2223,39,43),(5254,39,48),(4022,41,45),(2519,42,43),(30651,42,48),(48435,43,49),(7641,43,52),(26878,43,53),(0x1e79d9,44,46),(0x1ef83,46,46),(0x20fb0,46,48),(0x145c9f,46,53),(0x3e88f,47,49),(0xfe22e,48,49),(0xa6477,48,52),(0x133f0a,48,53),(0x50605,49,49),(0x1d7c95,50,53),(0x82486,50,56),(0x20093,51,53),(67385,53,55),(0x3dd41,54,54),(32643,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2204,![2,5,-10,-7,-9,3,3,5,19,6,12,-40,-16]),(192,![11,5,32,-19,-33,10,10,-40,-5,28,-28,7,-30]),(2694,![11,-2,-40,1,29,12,12,-21,-17,31,-22,-12,14])]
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
theorem conclusion : AffineWireTree.Solves t1444 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1444

namespace W113Vega13.C04.N1445
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1445
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1445.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x6e4da60c635fc5e64,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c02053805370532021c021b02180216020e0f11]⟩,⟨2,0x85c16c15ee38f4a0c,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c02013801340132020a08]⟩,⟨2,0x2fd726be27d29d400,0x111001020011,[.raw 2 0x357dff5 12 0x138020a0401340132012c06]⟩,⟨2,0xb6c5d62b36d77576,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13402013202]⟩,⟨2,0x246cfe7084841c56c,0x1001102111000,[.raw 2 0x1f5f57f 15 0x136012e012d022c0125020b013202]⟩,⟨2,0xdc8a3134bf29d70e,0x1001102111001,[.raw 2 0x1f5f57d 23 0xf30052e0a2c041f021d021c0417041404121e13013702]⟩,⟨2,0x4537b6d42cffc9958,0x110012000111,[.raw 2 0x35f7fd5 15 0x132020136012e012d022c0125020b]⟩,⟨2,0xde20c100cd43261c,0x1110012000111,[.raw 2 0x15f7fd5 12 0x132020c040136012d012c06]⟩,⟨2,0x11334bfa5d1bc4ff6,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13502012f02]⟩,⟨2,0x378b4bc1a4ef181aa,0x1011010200111,[.raw 2 0x1d77fd5 30 0x19354b336430022b022932220a1d281b0a184616140f320001fa19012f02]⟩,⟨2,0xca3e13be09153d6a,0x1011010201110,[.raw 2 0x1d77f57 14 0x133012d012c0209080131020004]⟩,⟨2,0x1292302de7a0a02a,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013102]⟩,⟨2,0xde20c100cd43261c,0x1112010000111,[.raw 2 0x15f7fd5 10 0x135020136012d012c06]⟩,⟨2,0x2f956a8d34d705aa0,0x1102110001,[.raw 2 0x3f5f5fd 14 0x1360200040137012d012c020c08]⟩,⟨2,0x16767afe18cc3fb8e,0x1101210001,[.raw 2 0x3f5ddfd 14 0x1360200040133012d012c020b08]⟩,⟨2,0x661feb4af23b8fe00,0x101001010021,[.raw 2 0x377ddfd 27 0x1380205341433052e052c0a240221041f021c0217061404102317]⟩,⟨2,0x7ddbab56cd1694054,0x101001020011,[.raw 2 0x377dff5 12 0x1380201340132012c020a08]⟩,⟨2,0x228982552b6e305da,0x1102111000,[.raw 2 0x3f5f57f 12 0x136012d012c060132020c04]⟩,⟨2,0x7f5213636e7b510e,0x1102111001,[.raw 2 0x3f5f57d 8 0x128020137020c04]⟩,⟨2,0x1153e5269416715dc,0x110012000110,[.raw 2 0x35f7fd7 23 0x137020f30052e0a2c041f021d021c0417041404121e13]⟩,⟨2,0x6ab5681aad3358d8,0x101101210001,[.raw 2 0x375ddfd 27 0x5380a3105300a22021c041b021802120a0014130133012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1445.length) := [(0x1983cb35163b95738,0,24),(0x1360e8e446cbbeca0,0,41),(0x2458c32bab769f68d8,0,52),(0xef33c1b6c71d12400,10,28),(0x81dd4c3aa333cfa28,13,48),(0x5d0834cef4c993c2a,14,48),(0x1d4f3e443d409b00c,15,15),(0x344bff089907be410,15,44),(0x223dc76913123a574,15,47),(0x26b8bf2c80a331738,16,34),(0x2b7b0b6556ce64762,17,44),(0x34205f4faad91a2c00,18,35),(0x9b5c524e5ad0f1e,18,43),(0x118ae0fa60e81b77ca,18,44),(0xb88c12ec8cc7d3818,18,46),(0x126fc008a084756894,18,47),(0xe9b54514082d65562,18,51),(0x17e4c0a65262b961e,18,56),(0x4fb3cbb7515e172b0,19,34),(0x13e39e1550b1573fd0,20,45),(0x98e27d6dcf65dab10,20,48),(0x66e8ed8843018fd04,22,22),(0x1654bdebd707020db2,22,54),(0xaeb9c04bfebee8904,23,45),(0x3c6511f491f728b8c,23,52),(0xd574379c0ed70cdb0,24,36),(0x3b34cee6d19760674,26,52),(0x36002143dda3415674,27,36),(0x361c52bfcd6d2874a,27,45),(0x3016f6fee6bd3c3fa8,28,36),(0x68ee431897a946e9e,28,45),(0x2160a937e6e6ccb64c,29,34),(0x851b8feded31f1c7e,29,35),(0x15a6552975a7b131f2,29,45),(0x3f0be2eed15026d89,29,46),(0x4a024e6e6a1d0842c,29,47),(0xab0315b5fe85675bd,29,48),(0x76236c9071b033663,29,51),(0xeb5cadaec7644bceb,29,56),(0x105ad31619041ab0a,31,45),(0x609ae293fddfbfa00,32,44),(0xb25a6bcdeaccbd44,34,41),(0x2eca5cb04f12195e8,34,43),(0x2fe85a44d21f79caa4,34,52),(0xf5d8cb0a2ab02ebb0,35,53),(0x1b98aed9456115d50,36,38),(0xe6df1c7c61a4fce8,36,41),(0x1936f09cdb37cd56a,36,43),(0x5834f9f0a2f8ca9082,36,56),(0x7330ff6e7ec01dff,37,50),(0x30fe3e030b8413399,37,55),(0x8f9d867015fce52a,38,48),(0x24273668095d576b,39,43),(0x62f46b3552db81f3,39,45),(0x56cbbc4dc16dc57,39,48),(0x17f3a56ccf8d3d246,41,45),(0xefeb56a8796feed,42,43),(0xc2a2bdd5c0f4806c,42,45),(0x324d5784443ac9c,43,43),(0x7e3ca60c5b7a21f,43,44),(0x10580af2b7e0af4a03,46,46),(0x1a39730ac902831d72,46,53),(0x264a946195b3a2cf7e,46,56),(0x1f0f188126258b9580,48,52),(0x23f871cd2cc3af6e7d,48,53),(0xeb64becffd826e73,50,52),(0x27772e54a61de93678,50,53),(0x182a7a22f39cc65f29,51,53),(0x2e7af7873fa159543,53,55),(0x3bc5a0262950dffd68,54,54),(0x5e111e7f480972872,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1445 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1445

namespace W113Vega13.C04.N1447
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1447
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1447.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x7deb4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x2cd4b,0x111011000211,[.raw 2 0x3575ff5 8 0x132020904012c02]⟩,⟨2,42119,0x1110012000111,[.raw 2 0x15f7fd5 10 0x132020c040135020904]⟩,⟨2,90032,0x101101011021,[.raw 2 0x375dd7d 29 0x14360f31052f0f2e142d012b081f081d08180212020d1e0b2819013302]⟩,⟨2,51574,0x1001102111000,[.raw 2 0x1f5f57f 32 0x643601af35643001af2e642c0129092705263225281d1e180a1703db19013202]⟩,⟨2,33501,0x1011010200111,[.raw 2 0x1d77fd5 31 0x7d3601fa33029330062b012901fa2201a01b01aa163c0f320d05a315012f02]⟩,⟨2,19573,0x1111010200111,[.raw 2 0x1577fd5 25 0x12b012a012901d222141c141a0a100a0f3e0e019b13013502]⟩,⟨2,63811,0x1010010201110,[.raw 2 0x1df7f57 16 0x133012d012c06013601320131020908]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1447.length) := [(18305,0,0),(36064,0,1),(36052,0,2),(36550,0,3),(36196,0,4),(36326,0,5),(35667,0,6),(35785,0,7),(36304,0,8),(37032,0,9),(35101,0,10),(35996,0,11),(36022,0,12),(18423,1,1),(36277,1,2),(35447,1,3),(36044,1,4),(35788,1,5),(36239,1,6),(36152,1,7),(35551,1,8),(35230,1,9),(36827,1,10),(36550,1,11),(36603,1,12),(18745,2,2),(34061,2,3),(34600,2,4),(35850,2,5),(36937,2,6),(36300,2,7),(36401,2,8),(35642,2,9),(36560,2,10),(36673,2,11),(35093,2,12),(19169,3,3),(37904,3,4),(36247,3,5),(35229,3,6),(36265,3,7),(36397,3,8),(36284,3,9),(36188,3,10),(36357,3,11),(37320,3,12),(0x116611,3,44),(0x184aa9,3,53),(18891,4,4),(36089,4,5),(35450,4,6),(35919,4,7),(35741,4,8),(35635,4,9),(36185,4,10),(36606,4,11),(37478,4,12),(0x75ec4,4,16),(18180,5,5),(36078,5,6),(36054,5,7),(36173,5,8),(36898,5,9),(35629,5,10),(35590,5,11),(36004,5,12),(18333,6,6),(35914,6,7),(35687,6,8),(35824,6,9),(35998,6,10),(36067,6,11),(35706,6,12),(18217,7,7),(36401,7,8),(36158,7,9),(36419,7,10),(35400,7,11),(35739,7,12),(18683,8,8),(36959,8,9),(35675,8,10),(35736,8,11),(35140,8,12),(19414,9,9),(34678,9,10),(34541,9,11),(35417,9,12),(18630,10,10),(35807,10,11),(36180,10,12),(0x39bd62,10,34),(8971,10,43),(0x8185d,10,45),(0x3ef7a,10,51),(19056,11,11),(36353,11,12),(0x247f2,11,53),(18731,12,12),(0x662cc,12,32),(0x439e72,12,35),(15366,12,43),(15045,13,43),(0xd49f5,13,54),(31690,14,29),(1071,14,43),(0x109a9d,14,45),(0x9e4f8,14,48),(27239,14,50),(6198,15,44),(0x287ce,15,53),(0x197ca,16,24),(0x3646d,16,35),(299,17,43),(6471,18,43),(0x3ded2,20,34),(0x4be89,21,45),(0x1b941,23,29),(0x12f786,24,36),(0x38ee6,24,46),(0x9a439,24,51),(37225,24,52),(0x948f4,24,53),(0x7caef,24,54),(84545,27,45),(0x65f5d,28,49),(0x2aede,29,31),(0x8c1b9,29,36),(14636,29,43),(3275,29,49),(0x2b4e2,29,51),(76289,29,52),(0xcd5e0,29,53),(0x67d7e,29,54),(0x53f87,31,34),(0x56f3c,31,45),(0x92ccf,32,36),(0x72522,32,45),(63648,32,49),(0x26cd6,32,54),(0x326649,34,36),(49054,34,39),(57913,34,43),(0x29ce1,34,46),(0xfe680,34,53),(0x13d82e,35,36),(2996,35,43),(0x34864c,35,54),(49147,36,45),(0x36ecaa,36,50),(4873,37,43),(2080,39,43),(23224,39,48),(46229,39,50),(1235,42,43),(72325,42,45),(3423,43,48),(0xa72e5,44,44),(0x2cede,44,46),(0xb2856,44,47),(0x4fee4,45,50),(0x31d4a,45,51),(0x146bc9,45,53),(0x70838,46,53),(0x11099c,48,49),(0x127f9e,48,51),(0x1b286c,50,51),(0x2e8bf3,50,54),(0x71e08,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1d124,![1,-2,2,-3,-4,1,1,1,2,4,-2,-2,-4]),(417,![8,-17,20,-30,-37,10,11,7,22,40,-15,-24,-36]),(899,![18,-5,7,-4,1,0,4,-19,1,2,-29,40,-2]),(625,![1,5,-9,-21,-1,10,21,-14,-40,10,-9,-14,19]),(4588,![22,-12,-34,32,20,13,-19,0,10,40,-20,-18,14])]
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
theorem conclusion : AffineWireTree.Solves t1447 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1447

namespace W113Vega13.C04.N1449
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1449
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1449.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x932997e5ffcbca01a,0x1000200111100,[.raw 2 0x1fff55f 12 0x12c02013701340132020a08]⟩,⟨2,0x6b049d3cccbceb5a28,0x111211000011,[.raw 2 0x3575ff5 12 0x13701340132020a08012c02]⟩,⟨2,0x1a8306f316becb831f2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x5741e4c7e848eb2fee,0x1102111000,[.raw 2 0x3f5f57f 10 0x1350209040132020c04]⟩,⟨2,0x9efda6cf691f35cdba,0x101101010021,[.raw 2 0x375ddfd 23 0xa3705310221021d021a0218020d0f0f0133012d012c06]⟩,⟨2,0x2c0e25f86f7d3aeb98,0x111201000011,[.raw 2 0x357dff5 12 0x137020a0401340132012c06]⟩,⟨2,0x2772937450c2933b34,0x110201000110,[.raw 2 0x35fdfd7 14 0x1370136012c020a080134020004]⟩,⟨2,0x4f1e5439382a365952,0x1011010200110,[.raw 2 0x1d77fd7 10 0x133020904012f020004]⟩,⟨2,0x3339bb70d1fda268fe,0x1011010200111,[.raw 2 0x1d77fd5 30 0x32333230012b012a32220a1d141b0a1828160a0f0a0d3200019619012f02]⟩,⟨2,0x1a7f3edc2f45acfb34,0x1111010200110,[.raw 2 0x1577fd7 12 0x133020b0209060135020004]⟩,⟨2,0x38053b6feca3eab90c,0x110201000111,[.raw 2 0x35fdfd5 12 0x1370132012c020a08013402]⟩,⟨2,0x1856a2396a986353e0,0x1010010201110,[.raw 2 0x1df7f57 33 0x133012d012c060a37053214310f300a22021d061c041b021a0618140b14002819]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1449.length) := [(0xe51b907d94c98bf87c,0,28),(0x1ff8e8b04dc4ebe28c,0,38),(0x65c1fe3a0edb0307dc,0,41),(0xf6ab3100b926c26e98,10,13),(0x60e1b8b21030d662c4,10,26),(0xd646cc427357a50cc0,10,43),(0x1e5492fcdcc13e95e3c,11,18),(0x32efd18616b63a81516,11,46),(0x1f8058cb2ef371ee03c,12,13),(0x908bee846d4cfde4a6,12,43),(0x404c631be9b8095c2c,13,13),(0x32c401136b039a01c0,13,15),(0xaf5d3000abc8b17f8,13,29),(0x11ed34236c3dee12c2,13,44),(0x1aa41f203cd12e9be8,13,48),(0x2ae5db3c830e229e4e,14,53),(0x5cf2588517d22bb45c,15,15),(0x2ffa4d333ded5282532,15,44),(0xbe154d451929c6ae96,15,46),(0x31533488f56e281dd8,15,53),(0x7b98b50560b2b2037c,16,34),(0x306a4e87d7192bd5d54,16,54),(0x1251fb362d80d0c3dc,18,34),(0x83d37e27699f0f7d86,18,45),(0x746e599fb6078d3d46,18,46),(0x138cdf38a6d6e30b78e,18,49),(0xad51f40737704916f8,20,34),(0x27f5e08c547ea317da8,20,45),(0x20427a0db53dd9ea4aa,20,54),(0x572f926661b6cf9ce8,22,22),(0x529ea474b4eb74981c,22,24),(0xd89beedd85fc1c46a2,22,48),(0x6a1d95b039993e31e,22,53),(0x16ce750582efa0cca98,24,36),(0x177a4bdcf380ae83eaa,24,51),(0x209f809b4411c0e9862,24,52),(0x2df2f343c634ea4d1ba,24,53),(0x31552ae1e1b598bd020,24,55),(0x9011dbed5226db4e9c,26,34),(0x15cddc0a89e10e4cfac,28,34),(0x3e8170f3301ec72c42c,28,36),(0xa66605cc4a9096bf22,28,45),(0x44acd075ae95e52560,28,51),(0x3e929618e4a53e706,28,53),(0x7121ffeb785f5c6cea,28,55),(0x55b5c61c2534536974,29,29),(0x146198ae7fabf55aab8,29,36),(0x1ee9ab1e8e3cf3e62e,29,45),(0x9715715fbfbc7660ac,29,50),(0xc525a41bc119d147ca,29,51),(0x2afcd9ca1960673eea2,29,52),(0x2a227e48e245d4e7c4c,29,53),(0xcd8ac083b285bc1fea,29,55),(0x163bf469d551652491e,31,45),(0x17a5c9a4e123d7b2b80,32,36),(0xd2e8b7df0439754230,33,34),(0x16697f439be2f38e30,33,45),(0x40b7df600bca412722,34,39),(0x206fb81f8173766c00,34,41),(0x49a08511f4bcea0b03c,35,46),(0x1023c4e4a5e3beb2f0,36,43),(0x37765ee768cee5ff620,36,50),(0x17232a672b2e36d6e10,36,54),(0xc095277cd46649e1db,37,50),(0x2d9f0e4a9fffb7a4e4,38,53),(0x61595da6ff0bcb926,39,45),(0x425f3a96e46691147b,39,48),(0x52326f1004a45e2f,41,48),(0x2d21374e879fa9d6e2,42,45),(0x4790a1fd61ac912e6,42,54),(0x2977e161b98d56b2ee,43,44),(0x12368575af543ffcd6,43,51),(0x6723da9ac76eed0a,43,53),(0x5efea298b010e37188,43,55),(0x352aa08404a4fc0da69,44,47),(0x259d0d6ed9b53aba20e,46,46),(0x12496d2189f4b99c492,46,47),(0x1433450f516c893204,48,51),(0x4c892ac07edc6447fbf,50,55),(0x190eb5acea4c5db3cb3,54,55)]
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
theorem conclusion : AffineWireTree.Solves t1449 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1449

namespace W113Vega13.C04.N1451
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1451
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1451.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2f0eb620519d3714f48,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x6c1cdd6c8b20176e24,0x1001102111000,[.raw 2 0x1f5f57f 37 0x7d3802ac3501963402ac3002ac2e01af2c12270726781d32180a170a143c12079d1b013202]⟩,⟨2,0x7deacff7ff18d855a2,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13402013202]⟩,⟨2,0x119a8c394ae00f043c,0x1001102111001,[.raw 2 0x1f5f57d 25 0xa380530372e322c022a0a28021d121c141704127815013602]⟩,⟨2,0xfc6dbb1ef05c0b84c,0x1001120111001,[.raw 2 0x1f5f57d 8 0x134020004013602]⟩,⟨2,0xf00ab1af57774bcc9e,0x101101210001,[.raw 2 0x375ddfd 14 0x13102090200060133012d012c06]⟩,⟨2,0x7c4b20174ee4e84b58,0x1010010201110,[.raw 2 0x1df7f57 14 0x133012d012c0601310209020006]⟩,⟨2,0x3c5a2902bdcf638234,0x1011012001111,[.raw 2 0x1d77f55 30 0x4b38323719357d2e192d012b192801260a1f1e1b1416280e01af19013102]⟩,⟨2,0x2e401d9fd7814a8b32,0x1111012000111,[.raw 2 0x1577fd5 27 0x12a0329012703261e210a1f1e1a0a160a1201880e02d415013502]⟩,⟨2,0x350d4eea08131c6b6e,0x1011010200111,[.raw 2 0x1d77fd5 30 0x32333230012b012a32220a1d141b0a1828160a0f0a0d3200019619012f02]⟩,⟨2,0xf3827edb3704045c5c,0x110012000111,[.raw 2 0x35f7fd5 37 0x132027d3802ac3501963402ac3002ac2e01af2c12270726781d32180a170a143c12079d1b]⟩,⟨2,0x507193ef8ba86e12ce,0x1010110201100,[.raw 2 0x1dd7f5f 36 0x1380206eb3101e13004a62d162b022a05ee2303c22202841d02841a0182126e0e09b017]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1451.length) := [(0x162196c12bfe10d25900,0,36),(0x39f49509bd98e4f69fc,9,48),(0x145ebeb6894b23b1251c,11,11),(0xd7cbb231beee48c558,11,18),(0x11374262b05caa563fde,11,46),(0xa93d2f7730acad3e4,12,43),(0x2ea5e7a0b10a4fad1f8,13,34),(0x1e50df1b101bba01532,13,46),(0x984e028a2b6135537c,13,52),(0x4cc2e8fb3b0f6264,14,43),(0xf6225766cb6cea0628,14,48),(0x937bff999dcb2b84fc,15,29),(0x2a675452a04fa9f3fc6,15,44),(0xc06bacf412a9304f10,16,29),(0x1b7446918eb73d1bf68,16,34),(0x496eb4cefda5b868faa,16,55),(0x2cfb40adb1b0efed90,18,18),(0x36062eacbb3a0196ea2,18,45),(0x11132ec8dc4bd190a00,18,48),(0x5208261a0ce0e2f930c,18,49),(0x22c404ff599c27cc15c,20,34),(0x1773c9ff9bd2b516ff8,22,34),(0x2319958bd848b59dad8,23,34),(0x6efe463064e3a32f6c8,24,34),(0x96dbcc1e7c120cd7490,24,36),(0x781545395ce6bec2c,24,39),(0x98bc9fa81bed633ca,24,42),(0x1c144344c2ae137eb08,24,46),(0x1b0b76d045f9ebaa922,24,56),(0x110330bfa4c324f2874,26,52),(0x3bd6b373d7127c2e0dc,27,45),(0x67040d4a81e53bea50,29,29),(0x203c053bcc0d7939ec8,29,34),(0x7054b15438c921ff9f4,29,36),(0x1d9e0ed73f83c224dc,29,43),(0xf1972996d5a8ec0ef6,29,44),(0x16ab299bef30d1af9b0,29,45),(0x211bd2d3490ef64f23c,29,52),(0x7a2c1e4127a077802c4,29,53),(0x1cb6364791985be9202,29,55),(0xe5da8b7375b8753152,29,56),(0xc437be9481b11aa5cc,31,34),(0xe3bd807113a83fcec,31,53),(0x37576727866942f9ad4,33,34),(0x350bf2310f3149b048,33,36),(0x8584b67eb3e3a5d224,34,41),(0x65a46ba2d7a44ba9eea,34,44),(0xc73bfaab6ca727ea45e,34,46),(0xab078af1517652e9fe,36,43),(0x103393f350d2d1c59a30,36,45),(0xa99a0f547dff639a80c,36,47),(0x9a51e771c8959210bc2,36,50),(0x15da054505ab90e4e00,36,53),(0x2311e86618fa15d29dc,36,55),(0x5d373a26a5097e0f7,39,43),(0x3d9ff162e149e3fdc6,39,45),(0x2639e05c8a2924b2a1,39,48),(0x15284429e896417fb,39,49),(0x121e8ea2bec5c9208,42,43),(0x122bed8ac519b15bae,42,45),(0x17278b5e63706da01,43,43),(0x2c33796b44cae30654,43,49),(0x3368ca047fb6309f3f,43,52),(0x4c60868e3c0e357571,43,56),(0x3a4ed9ae5836164251c,44,46),(0x9f14cb51392c3231c19,44,47),(0x42d5a83c51942092ec0,44,55),(0xdc748654e0a1eb9cd7,45,53),(0xcf4113ef54248c2bbc4,45,56),(0x9b5afdcab4314f12fbd,46,46),(0xa4ba66b5d110a76a04f,46,55),(0xfe4249796f911c75d7,48,52),(0x4316a7a8e35b9aefe1f,49,56),(0xa92afe9cf8aab98f85,50,52),(0x9fb68aa731da781d639,52,53),(0x7035ac725e05bca13bc,52,55),(0xa10ba7f3bd0df71b66,53,53),(0x5c384879d8375d1b436,53,56),(0x25b755378282a37d4b7,54,56),(0x87076b7b0f0ba639739,55,56)]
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
theorem conclusion : AffineWireTree.Solves t1451 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1451

namespace W113Vega13.C04.N1452
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1452
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1452.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xa8de8a0e9db3368,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c02053805360532021c021b02180216020e0f11]⟩,⟨2,0x4d2cf41460f31d2,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,0x8b1fd3557f16226,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c0205380a370f3205310f2d0a22081d02190618040d1e15]⟩,⟨2,0xb374b164e18b32e,0x1102111000,[.raw 2 0x3f5f57f 10 0x1350209040132020c04]⟩,⟨2,0x78fc48c045fa65e,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13402013202]⟩,⟨2,0x162d42a0a5ca79e,0x111001020011,[.raw 2 0x357dff5 12 0x138020a0401340132012c06]⟩,⟨2,0x19d4c16d76de768,0x1101211001,[.raw 2 0x3f5dd7d 8 0x128020133020b04]⟩,⟨2,0xfbb216583fcdd0,0x101101210000,[.raw 2 0x375ddff 14 0x1310209040133012d012c020008]⟩,⟨2,0xa61a18623da62e8,0x101101210001,[.raw 2 0x375ddfd 27 0x5380a3105300a22021c041b021802120a0014130133012d012c06]⟩,⟨2,0x6a6ac3a276e036a,0x1000110121100,[.raw 2 0x1fd775f 12 0x1340132012c060138020a04]⟩,⟨2,0x1e4e1d7a620105c,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩,⟨2,0x2b9e4d68867133a,0x111011200011,[.raw 2 0x3575ff5 23 0x5361e3105301e2d012928230a220a1b0c163713012c02]⟩,⟨2,0x8a69b9604fa8db0,0x101101010021,[.raw 2 0x375ddfd 29 0x37381934012b3224021f0c1d0a1b021802130a1255150133012d012c06]⟩,⟨2,0x7133754afbc66a0,0x110012000111,[.raw 2 0x35f7fd5 15 0x132020135012e012c01250209020b]⟩,⟨2,0x172fc8919dd69d2,0x1110010200110,[.raw 2 0x15f7fd7 8 0x133020b04012802]⟩,⟨2,0x6833ce7afb14fe2,0x1011010200111,[.raw 2 0x1d77fd5 30 0x32333230012b012a32220a1d141b0a1828160a0f0a0d3200019619012f02]⟩,⟨2,0x48145f345b04592,0x110012001110,[.raw 2 0x35f7f57 23 0x136012d012c060a300a24011d011b0118011401120a0f]⟩,⟨2,0x71ea1985f31948,0x101001010021,[.raw 2 0x377ddfd 27 0x13802053705351933052e1e240621021f061702160e140a104617]⟩,⟨2,0x8427ae2f780dde8,0x1010110101120,[.raw 2 0x1dd775f 27 0x53705351933052e1e240621021f061702160e140a104617013802]⟩,⟨2,0x310489ff14b513a,0x1010010100120,[.raw 2 0x1df77df 23 0x1330214381934142d0f2c012b0221081f081d0a122d13]⟩,⟨2,0x28f0dc090f8f44,0x1010010101120,[.raw 2 0x1df775f 29 0x133012d012c0637381934012b3224021f0c1d0a1b021802130a125515]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1452.length) := [(0x7770b521031ac18,0,13),(0x1ea2d63f6cf12c44,0,15),(0x44409fea9a638bd0,3,15),(0x77746be16fcc832,9,51),(0x3839b1e3e0087130,12,55),(0x200aa00f619b54b42,12,56),(0x166e962c9c31665c,14,14),(0x567b318acc20e18,14,22),(0xd9a7f35f85474a,14,43),(0x620913fe296a274,15,16),(0x6124bc28b0a0d78,15,31),(0x5b5cda28a2ddad8,15,36),(0x12f76f870ccfcc6a,15,44),(0x1c340848580c7b84,16,44),(0x49f2e4aee9845d0,17,34),(0xd5e82feee6ad084,17,44),(0xbd98f838f7c0d1c,18,47),(0x13818a86c7c091ae,18,48),(0x112b41939b857e9a,18,49),(0x20ecbc075fbca0e0,18,53),(0x15393f9755ca0600,18,55),(0x192a61f57d60fb5e,18,56),(0x6396ef6507fdd58,19,34),(0x173839d77478954,20,22),(0x285d88e2dd140e,20,43),(0x2f01f7ed87f120fa,20,53),(0x2bc6e5d97a64fd9e,20,54),(0x151e6f3bf278ddd8,22,22),(0x4eb2ab877565b40,22,29),(0x1f665d18afb56198,22,52),(0x70fbfa5c915e60,24,24),(0x21f78ff7d4159e04,24,34),(0x127e7d809d4259ec,24,36),(0x6e5b9beabfb504,24,42),(0xaf5c6b712b58d0,24,43),(0xc53bf6af5ea890c,24,48),(0x38d032d8ffde166,24,51),(0x203aa456a52ea55e,24,53),(0x8c651105045e9c8,26,29),(0x1ee93bd538e807c8,26,52),(0xb77ddaf940b668,27,27),(0x219cd614f4b0c4b0,27,34),(0x19fffc2ed1da966e,27,49),(0x1dd4cd49a1c5b944,27,53),(0x1bd7de4e5a8af7bc,28,36),(0x140f7da1dda37594,29,29),(0xab8321079c84a78,29,34),(0x951823ff09610e2,29,45),(0x140b1f3e08c7fa0e,29,52),(0x1f25955e9ed0d8ca,29,53),(0x11fea84aa117d316,29,55),(0xea41218a1b20150,31,31),(0xa42221adfca1148,31,36),(0x1f1f3f623ae4f56,32,44),(0x19697bd76708ecb4,33,34),(0x299f7320ca27d72,34,39),(0x23f65576e8a5946,34,41),(0x2bc17c56b68464a,34,42),(0x270f0ba82d8217e,34,43),(0x681789e7dd5e0a,36,43),(0x23bec392b87d34d,38,44),(0x42f44cf697782f,42,45),(0x301c5c27fd0c3c8,43,44),(0x4c49c485d58a34e,44,45),(0x8507c0210005b59,44,47),(0x1ca7ab34f6b265fc,45,48),(0x6e3c4fe4cc5fdcd1,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t1452 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1452

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve1452 : AffineWireTree.Solves t1452 goal := N1452.conclusion
theorem solve1451 : AffineWireTree.Solves t1451 goal := N1451.conclusion
theorem solve1450 : AffineWireTree.Solves t1450 goal := AffineWireTree.combine t1450 l1450 goal solve1451 solve1452
theorem solve1449 : AffineWireTree.Solves t1449 goal := N1449.conclusion
theorem solve1448 : AffineWireTree.Solves t1448 goal := AffineWireTree.combine t1448 l1448 goal solve1449 solve1450
theorem solve1447 : AffineWireTree.Solves t1447 goal := N1447.conclusion
theorem solve1446 : AffineWireTree.Solves t1446 goal := AffineWireTree.combine t1446 l1446 goal solve1447 solve1448
theorem solve1445 : AffineWireTree.Solves t1445 goal := N1445.conclusion
theorem solve1444 : AffineWireTree.Solves t1444 goal := N1444.conclusion
theorem solve1443 : AffineWireTree.Solves t1443 goal := AffineWireTree.combine t1443 l1443 goal solve1444 solve1445
theorem solve1442 : AffineWireTree.Solves t1442 goal := N1442.conclusion
theorem solve1441 : AffineWireTree.Solves t1441 goal := AffineWireTree.combine t1441 l1441 goal solve1442 solve1443
theorem solve1440 : AffineWireTree.Solves t1440 goal := N1440.conclusion
theorem solve1439 : AffineWireTree.Solves t1439 goal := AffineWireTree.combine t1439 l1439 goal solve1440 solve1441
theorem solve1438 : AffineWireTree.Solves t1438 goal := AffineWireTree.combine t1438 l1438 goal solve1439 solve1446
theorem solve1437 : AffineWireTree.Solves t1437 goal := N1437.conclusion
theorem solve1436 : AffineWireTree.Solves t1436 goal := N1436.conclusion
theorem solve1435 : AffineWireTree.Solves t1435 goal := AffineWireTree.combine t1435 l1435 goal solve1436 solve1437
theorem solve1434 : AffineWireTree.Solves t1434 goal := N1434.conclusion
theorem solve1433 : AffineWireTree.Solves t1433 goal := AffineWireTree.combine t1433 l1433 goal solve1434 solve1435
theorem solve1432 : AffineWireTree.Solves t1432 goal := N1432.conclusion
theorem solve1431 : AffineWireTree.Solves t1431 goal := N1431.conclusion
theorem solve1430 : AffineWireTree.Solves t1430 goal := AffineWireTree.combine t1430 l1430 goal solve1431 solve1432
theorem solve1429 : AffineWireTree.Solves t1429 goal := AffineWireTree.combine t1429 l1429 goal solve1430 solve1433
theorem solve1428 : AffineWireTree.Solves t1428 goal := AffineWireTree.combine t1428 l1428 goal solve1429 solve1438
theorem solve1427 : AffineWireTree.Solves t1427 goal := N1427.conclusion
theorem solve1426 : AffineWireTree.Solves t1426 goal := N1426.conclusion
theorem solve1425 : AffineWireTree.Solves t1425 goal := AffineWireTree.combine t1425 l1425 goal solve1426 solve1427
theorem solve1424 : AffineWireTree.Solves t1424 goal := AffineWireTree.combine t1424 l1424 goal solve1425 solve1428
theorem solve1423 : AffineWireTree.Solves t1423 goal := N1423.conclusion
theorem solve1422 : AffineWireTree.Solves t1422 goal := N1422.conclusion
theorem solve1421 : AffineWireTree.Solves t1421 goal := AffineWireTree.combine t1421 l1421 goal solve1422 solve1423
theorem solve1420 : AffineWireTree.Solves t1420 goal := N1420.conclusion
theorem solve1419 : AffineWireTree.Solves t1419 goal := N1419.conclusion
theorem solve1418 : AffineWireTree.Solves t1418 goal := AffineWireTree.combine t1418 l1418 goal solve1419 solve1420
theorem solve1417 : AffineWireTree.Solves t1417 goal := N1417.conclusion
theorem solve1416 : AffineWireTree.Solves t1416 goal := AffineWireTree.combine t1416 l1416 goal solve1417 solve1418
theorem solve1415 : AffineWireTree.Solves t1415 goal := N1415.conclusion
theorem solve1414 : AffineWireTree.Solves t1414 goal := N1414.conclusion
theorem solve1413 : AffineWireTree.Solves t1413 goal := AffineWireTree.combine t1413 l1413 goal solve1414 solve1415
theorem solve1412 : AffineWireTree.Solves t1412 goal := N1412.conclusion
theorem solve1411 : AffineWireTree.Solves t1411 goal := AffineWireTree.combine t1411 l1411 goal solve1412 solve1413
theorem solve1410 : AffineWireTree.Solves t1410 goal := AffineWireTree.combine t1410 l1410 goal solve1411 solve1416
theorem solve1409 : AffineWireTree.Solves t1409 goal := N1409.conclusion
theorem solve1408 : AffineWireTree.Solves t1408 goal := AffineWireTree.combine t1408 l1408 goal solve1409 solve1410
theorem solve1407 : AffineWireTree.Solves t1407 goal := AffineWireTree.combine t1407 l1407 goal solve1408 solve1421
theorem solve1406 : AffineWireTree.Solves t1406 goal := AffineWireTree.combine t1406 l1406 goal solve1407 solve1424
theorem solve1405 : AffineWireTree.Solves t1405 goal := N1405.conclusion
theorem solve1404 : AffineWireTree.Solves t1404 goal := N1404.conclusion
theorem solve1403 : AffineWireTree.Solves t1403 goal := AffineWireTree.combine t1403 l1403 goal solve1404 solve1405
theorem solve1402 : AffineWireTree.Solves t1402 goal := N1402.conclusion
theorem solve1401 : AffineWireTree.Solves t1401 goal := N1401.conclusion
theorem solve1400 : AffineWireTree.Solves t1400 goal := N1400.conclusion
theorem solve1399 : AffineWireTree.Solves t1399 goal := AffineWireTree.combine t1399 l1399 goal solve1400 solve1401
theorem solve1398 : AffineWireTree.Solves t1398 goal := AffineWireTree.combine t1398 l1398 goal solve1399 solve1402
theorem solve1397 : AffineWireTree.Solves t1397 goal := N1397.conclusion
theorem solve1396 : AffineWireTree.Solves t1396 goal := AffineWireTree.combine t1396 l1396 goal solve1397 solve1398
theorem solve1395 : AffineWireTree.Solves t1395 goal := AffineWireTree.combine t1395 l1395 goal solve1396 solve1403
theorem solve1394 : AffineWireTree.Solves t1394 goal := N1394.conclusion
theorem solve1393 : AffineWireTree.Solves t1393 goal := N1393.conclusion
theorem solve1392 : AffineWireTree.Solves t1392 goal := N1392.conclusion
theorem solve1391 : AffineWireTree.Solves t1391 goal := AffineWireTree.combine t1391 l1391 goal solve1392 solve1393
theorem solve1390 : AffineWireTree.Solves t1390 goal := N1390.conclusion
theorem solve1389 : AffineWireTree.Solves t1389 goal := N1389.conclusion
theorem solve1388 : AffineWireTree.Solves t1388 goal := AffineWireTree.combine t1388 l1388 goal solve1389 solve1390
theorem solve1387 : AffineWireTree.Solves t1387 goal := AffineWireTree.combine t1387 l1387 goal solve1388 solve1391
theorem solve1386 : AffineWireTree.Solves t1386 goal := AffineWireTree.combine t1386 l1386 goal solve1387 solve1394
theorem solve1385 : AffineWireTree.Solves t1385 goal := N1385.conclusion
theorem solve1384 : AffineWireTree.Solves t1384 goal := AffineWireTree.combine t1384 l1384 goal solve1385 solve1386
theorem solve1383 : AffineWireTree.Solves t1383 goal := AffineWireTree.combine t1383 l1383 goal solve1384 solve1395
theorem solve1382 : AffineWireTree.Solves t1382 goal := N1382.conclusion
theorem solve1381 : AffineWireTree.Solves t1381 goal := N1381.conclusion
theorem solve1380 : AffineWireTree.Solves t1380 goal := AffineWireTree.combine t1380 l1380 goal solve1381 solve1382
theorem solve1379 : AffineWireTree.Solves t1379 goal := N1379.conclusion
theorem solve1378 : AffineWireTree.Solves t1378 goal := N1378.conclusion
theorem solve1377 : AffineWireTree.Solves t1377 goal := N1377.conclusion
theorem solve1376 : AffineWireTree.Solves t1376 goal := N1376.conclusion
theorem solve1375 : AffineWireTree.Solves t1375 goal := N1375.conclusion
theorem solve1374 : AffineWireTree.Solves t1374 goal := AffineWireTree.combine t1374 l1374 goal solve1375 solve1376
theorem solve1373 : AffineWireTree.Solves t1373 goal := N1373.conclusion
theorem solve1372 : AffineWireTree.Solves t1372 goal := AffineWireTree.combine t1372 l1372 goal solve1373 solve1374
theorem solve1371 : AffineWireTree.Solves t1371 goal := AffineWireTree.combine t1371 l1371 goal solve1372 solve1377
theorem solve1370 : AffineWireTree.Solves t1370 goal := AffineWireTree.combine t1370 l1370 goal solve1371 solve1378
theorem solve1369 : AffineWireTree.Solves t1369 goal := AffineWireTree.combine t1369 l1369 goal solve1370 solve1379
theorem solve1368 : AffineWireTree.Solves t1368 goal := AffineWireTree.combine t1368 l1368 goal solve1369 solve1380
theorem solve1367 : AffineWireTree.Solves t1367 goal := AffineWireTree.combine t1367 l1367 goal solve1368 solve1383
theorem solve1366 : AffineWireTree.Solves t1366 goal := N1366.conclusion
theorem solve1365 : AffineWireTree.Solves t1365 goal := N1365.conclusion
theorem solve1364 : AffineWireTree.Solves t1364 goal := N1364.conclusion
theorem solve1363 : AffineWireTree.Solves t1363 goal := N1363.conclusion
theorem solve1362 : AffineWireTree.Solves t1362 goal := AffineWireTree.combine t1362 l1362 goal solve1363 solve1364
theorem solve1361 : AffineWireTree.Solves t1361 goal := AffineWireTree.combine t1361 l1361 goal solve1362 solve1365
theorem solve1360 : AffineWireTree.Solves t1360 goal := AffineWireTree.combine t1360 l1360 goal solve1361 solve1366
theorem solve1359 : AffineWireTree.Solves t1359 goal := N1359.conclusion
theorem solve1358 : AffineWireTree.Solves t1358 goal := N1358.conclusion
theorem solve1357 : AffineWireTree.Solves t1357 goal := AffineWireTree.combine t1357 l1357 goal solve1358 solve1359
theorem solve1356 : AffineWireTree.Solves t1356 goal := AffineWireTree.combine t1356 l1356 goal solve1357 solve1360
theorem solve1355 : AffineWireTree.Solves t1355 goal := N1355.conclusion
theorem solve1354 : AffineWireTree.Solves t1354 goal := N1354.conclusion
theorem solve1353 : AffineWireTree.Solves t1353 goal := AffineWireTree.combine t1353 l1353 goal solve1354 solve1355
theorem solve1352 : AffineWireTree.Solves t1352 goal := N1352.conclusion
theorem solve1351 : AffineWireTree.Solves t1351 goal := N1351.conclusion
theorem solve1350 : AffineWireTree.Solves t1350 goal := AffineWireTree.combine t1350 l1350 goal solve1351 solve1352
theorem solve1349 : AffineWireTree.Solves t1349 goal := N1349.conclusion
theorem solve1348 : AffineWireTree.Solves t1348 goal := N1348.conclusion
theorem solve1347 : AffineWireTree.Solves t1347 goal := AffineWireTree.combine t1347 l1347 goal solve1348 solve1349
theorem solve1346 : AffineWireTree.Solves t1346 goal := N1346.conclusion
theorem solve1345 : AffineWireTree.Solves t1345 goal := N1345.conclusion
theorem solve1344 : AffineWireTree.Solves t1344 goal := AffineWireTree.combine t1344 l1344 goal solve1345 solve1346
theorem solve1343 : AffineWireTree.Solves t1343 goal := N1343.conclusion
theorem solve1342 : AffineWireTree.Solves t1342 goal := N1342.conclusion
theorem solve1341 : AffineWireTree.Solves t1341 goal := AffineWireTree.combine t1341 l1341 goal solve1342 solve1343
theorem solve1340 : AffineWireTree.Solves t1340 goal := AffineWireTree.combine t1340 l1340 goal solve1341 solve1344
theorem solve1339 : AffineWireTree.Solves t1339 goal := AffineWireTree.combine t1339 l1339 goal solve1340 solve1347
theorem solve1338 : AffineWireTree.Solves t1338 goal := AffineWireTree.combine t1338 l1338 goal solve1339 solve1350
theorem solve1337 : AffineWireTree.Solves t1337 goal := AffineWireTree.combine t1337 l1337 goal solve1338 solve1353
theorem solve1336 : AffineWireTree.Solves t1336 goal := AffineWireTree.combine t1336 l1336 goal solve1337 solve1356
theorem solve1335 : AffineWireTree.Solves t1335 goal := AffineWireTree.combine t1335 l1335 goal solve1336 solve1367
theorem solve1334 : AffineWireTree.Solves t1334 goal := AffineWireTree.combine t1334 l1334 goal solve1335 solve1406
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
    have v1334 : Valid t1334 x := by
      refine push_valid 38 t1212 ⟨negLinear l1212, true⟩ x v1212 ?_
      change 0 < evalLinear (negLinear l1212) x
      rw [evalLinear_neg, e1212]
      exact neg_pos.mpr (hneg 3470 (by decide))
    exact solve1334 x (fun j => hw.nonneg _) (weights_mass w hw) v1334
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
