import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
def t1453 := AffineClosure.negative t1039 l1039
def l1453 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1454 := AffineClosure.positive t1453 l1453
def l1454 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1455 := AffineClosure.positive t1454 l1454
def l1455 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1456 := AffineClosure.positive t1455 l1455
def t1457 := AffineClosure.negative t1455 l1455
def l1457 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1458 := AffineClosure.positive t1457 l1457
def t1459 := AffineClosure.negative t1457 l1457
def l1459 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t1460 := AffineClosure.positive t1459 l1459
def l1460 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,1]
def t1461 := AffineClosure.positive t1460 l1460
def t1462 := AffineClosure.negative t1460 l1460
def t1463 := AffineClosure.negative t1459 l1459
def t1464 := AffineClosure.negative t1454 l1454
def l1464 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t1465 := AffineClosure.positive t1464 l1464
def l1465 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t1466 := AffineClosure.positive t1465 l1465
def t1467 := AffineClosure.negative t1465 l1465
def l1467 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1468 := AffineClosure.positive t1467 l1467
def l1468 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t1469 := AffineClosure.positive t1468 l1468
def t1470 := AffineClosure.negative t1468 l1468
def l1470 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t1471 := AffineClosure.positive t1470 l1470
def l1471 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t1472 := AffineClosure.positive t1471 l1471
def t1473 := AffineClosure.negative t1471 l1471
def l1473 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t1474 := AffineClosure.positive t1473 l1473
def t1475 := AffineClosure.negative t1473 l1473
def l1475 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1476 := AffineClosure.positive t1475 l1475
def t1477 := AffineClosure.negative t1475 l1475
def l1477 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t1478 := AffineClosure.positive t1477 l1477
def t1479 := AffineClosure.negative t1477 l1477
def t1480 := AffineClosure.negative t1470 l1470
def l1480 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,-1,-1,1]
def t1481 := AffineClosure.positive t1480 l1480
def l1481 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t1482 := AffineClosure.positive t1481 l1481
def t1483 := AffineClosure.negative t1481 l1481
def t1484 := AffineClosure.negative t1480 l1480
def l1484 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1485 := AffineClosure.positive t1484 l1484
def t1486 := AffineClosure.negative t1484 l1484
def t1487 := AffineClosure.negative t1467 l1467
def l1487 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t1488 := AffineClosure.positive t1487 l1487
def t1489 := AffineClosure.negative t1487 l1487
def t1490 := AffineClosure.negative t1464 l1464
def l1490 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t1491 := AffineClosure.positive t1490 l1490
def l1491 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t1492 := AffineClosure.positive t1491 l1491
def t1493 := AffineClosure.negative t1491 l1491
def l1493 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t1494 := AffineClosure.positive t1493 l1493
def t1495 := AffineClosure.negative t1493 l1493
def l1495 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t1496 := AffineClosure.positive t1495 l1495
def t1497 := AffineClosure.negative t1495 l1495
def l1497 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,1]
def t1498 := AffineClosure.positive t1497 l1497
def t1499 := AffineClosure.negative t1497 l1497
def t1500 := AffineClosure.negative t1490 l1490
def l1500 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t1501 := AffineClosure.positive t1500 l1500
def l1501 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t1502 := AffineClosure.positive t1501 l1501
def t1503 := AffineClosure.negative t1501 l1501
def t1504 := AffineClosure.negative t1500 l1500
def l1504 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t1505 := AffineClosure.positive t1504 l1504
def l1505 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,-1,-1,1]
def t1506 := AffineClosure.positive t1505 l1505
def t1507 := AffineClosure.negative t1505 l1505
def l1507 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,-1,1,-1,1,1,-1]
def t1508 := AffineClosure.positive t1507 l1507
def t1509 := AffineClosure.negative t1507 l1507
def l1509 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t1510 := AffineClosure.positive t1509 l1509
def t1511 := AffineClosure.negative t1509 l1509
def l1511 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,-1,-1,1]
def t1512 := AffineClosure.positive t1511 l1511
def t1513 := AffineClosure.negative t1511 l1511
def l1513 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t1514 := AffineClosure.positive t1513 l1513
def t1515 := AffineClosure.negative t1513 l1513
def t1516 := AffineClosure.negative t1504 l1504
end W113Vega13.C04

namespace W113Vega13.C04.N1456
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1456
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1456.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x13f54d6465dcbda29b98,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0xc2b9018840b4a7b07f0,0x1110010002110,[.raw 2 0x15f7fd7 8 0x130020c04012802]⟩,⟨2,0x969897b84942b3e32e2,0x110020001110,[.raw 2 0x35fff57 17 0x13002052e052c021d02190417020e0a0d]⟩,⟨2,0x167c29482aa27f910fa0,0x210010001110,[.raw 2 0x3df7f57 17 0x13002052e052c021d02190412020e0a0d]⟩,⟨2,0x11ac56ca63fd7e87bfe0,0x1000100121100,[.raw 2 0x1fdf75f 28 0x12c0223312d30502f232d0526041f321d041c121a3219040d01aa17]⟩,⟨2,0x991649294616d3e86c8,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c02322f192d022b192802260a1c0a1b0a19140e6413]⟩,⟨2,0x281bafb41ec3277e1bb0,0x110101021001,[.raw 2 0x35ddf7d 23 0x131020d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x34543dbeda7ac5f240,0x1001010120110,[.raw 2 0x1f777d7 23 0xd2b0129072602ac220a1a3c193c183c0d02c511013102]⟩,⟨2,0x5304a7bf35a12f34656,0x110010001210,[.raw 2 0x35f7f77 17 0x13002052e0f2c0a28021d0219060e0a0d]⟩,⟨2,0x196e12c7e22439b5a148,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x12c02642e01c82d032b042a0429192801fa230a1d141c1e1902ac15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1456.length) := [(0x5c10d554bc6bbf6940a0,10,31),(0x178430d7bb707e664f88,12,43),(0x101646f0cdad993b5070,13,22),(0x10cd272bbcac18baa660,13,25),(0x19e583c905e42e19d16,13,39),(0x219a86bdcb747ff936b0,14,18),(0x831004c786d0588622c,14,22),(0x1aa58625dfbc64ab42dc,14,35),(0x22a77507e7b0acf458e,14,39),(0x9f220adb5f3c31ff48c,15,35),(0x12ada4db1ac9952850d2,15,48),(0x1dd4d8f06fc718caff20,16,29),(0x5dbb322d0c709f5b77d4,16,35),(0x11d7ee9fc8c2784cede,17,39),(0x945de2aeb3ec87aaef0,18,22),(0x20cd18c1742bfaf12810,18,29),(0x8628bd54aa17a7caabf0,18,34),(0x95d51e5b4fa36e00e290,18,35),(0x3fd259a73b6c2a5c258,18,38),(0x4a0dd15f179eeac47e48,18,44),(0x423306505ef67fae538,19,43),(0x487c59b6dc59c523c50,19,44),(0x318881650dc1acaefcb0,20,23),(0x604de6d9e8d19ba9a0,20,30),(0x18cfff43075f8463fe0,20,31),(0xc2d391b3121767cc7b0,20,40),(0x5a7c6d26c98d9a8b8fba,20,46),(0x664590412c7f0050e26c,20,48),(0x758904fe0dffe98c570,21,21),(0x11842464283014713c40,21,36),(0x2592ad6b1c3ce5dbd58,21,42),(0x3c4e2a3620460b260870,21,49),(0x1ed4ddb0a5ec9e1e980,22,22),(0x1e28cc27280f75a4fb28,22,35),(0x1d76437042d9960d256,22,38),(0x88f6e53d9ae255445a0,23,25),(0x217e098e9b0354aba520,24,25),(0xc4b3572296219d93b10,24,29),(0x35c1df7680e934b5644,24,39),(0x4304c930c3fc2f76be8,24,43),(0x27b34ed594eef01c9b20,25,36),(0x192d8da37af3a1bd88,25,38),(0x5277674107794e14514,25,41),(0x11d8acc5ac45478c88,25,42),(0x324523d483828beab18,25,43),(0x2c5c440296b836316948,26,44),(0x19e4dfaa34730dd84aea,26,48),(0x24a333c00541d68c1df0,28,29),(0x2e60a93fc42fe2b1be0,28,34),(0x34964f47805bfcf810a8,28,44),(0x3f4d2900e1e6e7a29cfa,28,48),(0xe3a91b36aaa0dd54e40,29,29),(0x38422c571dcc9730f3c,29,39),(0x79b5e42c069a86d75c,29,41),(0x1f2dc81c51bbdbdab28,29,42),(0x7dcbbe1b749c7e256e,30,46),(0x21596bb034535a406e1a,31,46),(0x18ece0cdd2ab64d8b30,32,48),(0x1ad4bc1476c0bbe87d50,33,48),(0xd38ff95eef46eeface,34,39),(0x1074768433c24f9ee818,35,42),(0x1917f3f9deb1c537b120,36,38),(0x5793115e0989c4917d8,36,41),(0xc00159fec393ba45c50,36,43),(0x11e34561472ea033ab,38,39),(0x293bb9204d7a434fad0,38,40),(0xd975e3c0b1c159cc68,38,45),(0x2ca116195b391ebb120,38,48),(0x9e82e0b324242ff231,39,43),(0x3f614ac1bb459aef77a,39,44),(0x2014178f7f4fc34358b,39,46),(0x85a6fe4bf15f2b8a3de,40,41),(0x1c74dd1b17b438e4d328,40,46),(0x2d91f56c301e4d2e70,41,43),(0x8b4b08b15c2b365a68d,41,48),(0xb0bf271820ec018d26c,41,49),(0x1d1380def0462b305d,42,43),(0x3407bbd34947ff0d6,43,43),(0x199205e6e5a1674a804,43,44),(0xac5cb2baab9a0638fa,43,46),(0x10ac46deda08dc6af143,43,47),(0x3ffd0b1ef47190424e58,46,49)]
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
theorem conclusion : AffineWireTree.Solves t1456 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1456

namespace W113Vega13.C04.N1458
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1458
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1458.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1cafa68147dcc5a64e0,0x210010001110,[.raw 2 0x3df7f57 17 0x13002052e052c021d02190412020e0a0d]⟩,⟨2,0x16bb863517e0fb0107148,0x110020001110,[.raw 2 0x35fff57 17 0x13002052e052c021d02190417020e0a0d]⟩,⟨2,0x3be273a0d3887717d288,0x1110010000112,[.raw 2 0x15f7fd7 25 0x64322d300a2f2d2e022b28120210020f020e140d6e15012802]⟩,⟨2,0xd3a57960b25e989917c,0x1110010002110,[.raw 2 0x15f7fd7 8 0x130020c04012802]⟩,⟨2,0x72a855dd5668833b6a38,0x110010001210,[.raw 2 0x35f7f77 17 0x13002052e0f2c0a28021d0219060e0a0d]⟩,⟨2,0x106058b196955a3dce73c,0x1110010001120,[.raw 2 0x15f7f5f 13 0x130020c04012b012919281907]⟩,⟨2,0x11d513889cfc5f12b5aa8,0x1010010000121,[.raw 2 0x1df7fdd 31 0x13202029330192e642c012b7d2806271420461d461914181e13321201c819]⟩,⟨2,0x780f98ffc4167a3dac,0x111011000211,[.raw 2 0x3575ff5 23 0x322f192d022b192802260a1c0a1b0a19140e6413012c02]⟩,⟨2,0x1b553df80c5117f4d4660,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x12c02642e01c82d032b042a0429192801fa230a1d141c1e1902ac15]⟩,⟨2,0x5a90eb6da5d059722360,0x1001010200110,[.raw 2 0x1f77fd7 19 0x13102053205300a240220041c021902120a0f]⟩,⟨2,0x13520fe7c0b7afb59317c,0x1001010100120,[.raw 2 0x1f777df 23 0x13102053205300a2d0a2c0a240220041d021902120a13]⟩,⟨2,0xc3cd8f0fb9b3fda3c00,0x111011200011,[.raw 2 0x3575ff5 28 0x642e01c82d032b042a0429192801fa230a1d141c1e1902ac15012c02]⟩,⟨2,0x1078830b17bc32979a63c,0x10010001121,[.raw 2 0x3df7f5d 29 0x13201300128064b304b2c012b012732251e1d1e1914130a120a116415]⟩,⟨2,0x239e037e2d1587d6ea90,0x101101111200,[.raw 2 0x375d57f 32 0x4130142f142e012b3c280a20081d0a1c0a1b12190a180212321101821b013202]⟩,⟨2,0x424bcbe0234e9be5d444,0x110101211001,[.raw 2 0x35ddd7d 19 0x53205300a240220041c021902120a0f013102]⟩,⟨2,0xf3de2985b0836cc755c,0x110101010021,[.raw 2 0x35dddfd 23 0x53205300a240220041d021902120a0f0131012d012c06]⟩,⟨2,0x495458e31205306370d8,0x1101101110020,[.raw 2 0x175d5ff 29 0x4b304b2c012b012732251e1d1e1914130a120a11641501320130012806]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1458.length) := [(0xab0ee84fac8957666d2a,3,38),(0x450e826dee5d4b0b6aaa,10,38),(0xf5f64c9f71db9fe15df0,13,13),(0x84c9111a56ba5d866a68,13,18),(0x92a55a7669a3f760bdb0,13,19),(0x1373680db91fb5dc6600,13,32),(0x1a718ddd4fdd270c0f8,14,25),(0x53e5e347c9cebc22d904,14,39),(0x7f12331e7f49e55c9a90,15,28),(0x1a7f5597e1279c8609a8,17,39),(0x177237495962df0286090,18,32),(0x3aad1a183547502a6c0,18,39),(0xa1ff341f5ed1b031864,18,43),(0xb53bab9c74c28a7f184,19,43),(0x2c6f4926a99c29bb7360,20,23),(0x732e5adf97e75621b590,20,24),(0x1c5e93425ee2a2957cb40,20,25),(0x151cc1ee811076532893c,20,45),(0x26bc4d3fc35ff76dcb80c,20,46),(0x9e70e38392a5f06aab4,20,48),(0xee48637b73e97e43ef80,21,23),(0x3bd62d4f75e6ce27100,21,25),(0x747f95f1a9f3ac880610,22,28),(0x2f48247d7378c20508814,22,48),(0x1e56b005290d774fa8210,23,23),(0xf297902a9f7e77a16488,23,29),(0xe640caecac59336b4fc8,23,31),(0x35ed68971777613561ce0,23,50),(0x2f08e2879b1b8129b2b8,24,28),(0x3f32f5e00fa04463c248,24,29),(0x356c9a368687b8465abc,24,39),(0xf899c34ec66fa64b4e8,24,41),(0x9a3b068ecccdb66b484a,25,38),(0x44fb3ea2890c4a203e64,25,41),(0x27c5722a9416a7cefd20,25,42),(0x4c4b99e37246e413dcf8,25,43),(0x138efd6b23c7f106d61bc,25,50),(0xb2cf2340d7d204a465e8,26,50),(0x243d69617a09f609d2190,27,29),(0x256309c59876da356c798,27,32),(0x133e3261c3c40f672b6e0,27,36),(0x13f1bd98dbb9c7130fe8,27,39),(0x31d8b04ecd4f521522ce4,27,50),(0x2cf23709748ffb39914e,28,38),(0x91a4eab1c6587c3fe530,29,30),(0x1d4a2d5a9111d4c07aa4,29,38),(0x2688f0c8146c6fb8d230,29,39),(0x448bd7898e9e60cd65cc,29,41),(0x178a9be3092a61d55970,29,42),(0x236473b6c4dd5c90c6bd8,30,50),(0x395f4d028fb98b4c9c0,31,31),(0xdd3481085ba48f52938,31,32),(0x12598a09341abd22d6858,31,50),(0x1a8419f83db06cc8c20a,32,38),(0xd0115a587c85274dbe4,32,41),(0x52c3744b3fe876fda3f1c,33,48),(0xcf086cbbb3a02d8d64b4,35,42),(0x107d7688881473fe41686,36,38),(0xbcb45622c0f0cf924760,36,43),(0x17e9529ee5d6ca58ed8,38,39),(0x946ce2d9f78bdc414f01,38,40),(0xec3b13824e4b3b68a5b4,38,44),(0x1383c65b2105ff58f9d58,38,48),(0x4e1cc6a0e0d4aacaa5f3,38,50),(0x7ecdac29e6569fcab724,39,46),(0x233a2a02aaa8b115d482,39,47),(0xe4ad929ce0522766c936,40,41),(0x2c58db2f89baee18182,41,43),(0xbb8e33451d6c21f6b2ca,41,44),(0xd962c8945166991634d4,41,47),(0x789699985a113659d912,42,44),(0x37a529f81c7f03a86aa4,42,48),(0x81a92ac66cc2ad41ac28,43,44),(0x84a047399c014c84dac,43,48)]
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
theorem conclusion : AffineWireTree.Solves t1458 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1458

namespace W113Vega13.C04.N1461
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1461
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1461.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x63781ea0c03d66346a29c,0x210010001110,[.raw 2 0x3df7f57 17 0x13002052e052c021d02190412020e0a0d]⟩,⟨2,0x1392d3dc206901dbaab9c,0x1110010002110,[.raw 2 0x15f7fd7 8 0x130020c04012802]⟩,⟨2,0xa96ac1f987a991bc6648c,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0x152f4477141c1d2af8170,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x558246ce4b95d95d41348,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020c04013202]⟩,⟨2,0xac34b150c47aae8a28234,0x1001010200110,[.raw 2 0x1f77fd7 12 0x131020134012f0128020a08]⟩,⟨2,0xd90cf8971873c80f5178c,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c020f30142f052d0528012602210a1d021c021a0a190217040d2819]⟩,⟨2,0x36f399019f3b7a79578e4,0x1011010200110,[.raw 2 0x1d77fd7 12 0x131020a040134012f012806]⟩,⟨2,0xb280d8cf19f6495a5250,0x1101111200,[.raw 2 0x3f5d57f 13 0x12b192801261907012f020c04]⟩,⟨2,0x4a17bbf551729dccd69ac,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x12c02642e01c82d032b042a0429192801fa230a1d141c1e1902ac15]⟩,⟨2,0x58eb1e5a08bfad3321a9c,0x100101211001,[.raw 2 0x37ddd7d 12 0x134012f0128060131020a04]⟩,⟨2,0x88049b2ec53f95902860,0x201101111000,[.raw 2 0x3f5d57f 8 0x13202012f020c04]⟩,⟨2,0x2233e87365a5def509628,0x1101112001,[.raw 2 0x3f5d5fd 8 0x128020130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1461.length) := [(0x14810fce9f7aa74a49302,9,39),(0xe260b47653b60f65339b8,10,30),(0xdf862b569f2fa344d75c0,10,31),(0x30e5424301eb183088a10,10,41),(0x434847e13bc0f89882180,10,42),(0x9f634d218199e60055bb8,12,43),(0x44661f432ba377e271198,13,13),(0x19c5acc4827d1cb5a5920,13,22),(0x518430a6690a3e0d45a18,13,25),(0x30eb7f3fd41956e61f92c,13,45),(0x1a994092f5fdaad64ffba4,13,51),(0xd18ecd9f0def4cc66530,14,14),(0x4198c783b869318c60cc,14,43),(0x250b050c373b74a75c6744,14,52),(0xfe22c67673a5e784aac24,17,48),(0xac79f4c410c839ff0fdb0,18,18),(0x1afbce3c7eefdb9fa85358,18,35),(0x1a0b04e597eed75890dc40,18,44),(0x2a0c12358ee8772f683f8,18,48),(0x5d37b3407885801b791e0,18,52),(0x3866815c425a4cde9d4d8,20,24),(0xaa40f90f9423854e18d60,20,25),(0x7538207c3ff1b07eec478,20,29),(0x279149368cfd3d25914180,20,48),(0x35c5f362bb68bcaddd4e8,21,31),(0x7f4fc34505fb2ddbfd70,21,36),(0x97b2f161dff2b4f9f400,22,41),(0xc2f0fd9fa56db5453d568,22,51),(0xb649caef342f8cdb12468,23,23),(0x719d29b18ed6741882100,23,25),(0x649c0d4d2ba864553dfc0,23,29),(0xc68fc3a9de58b242242f8,23,36),(0x13b952ab163108db36f13c,23,48),(0x9f1c35258d03f02966d58,24,29),(0x3376309b509d058e89f96c,24,51),(0x93fad35307c3138a484b8,25,29),(0x14faddb9c5aa4366da6ea0,25,36),(0x9aa05cfe76f336738ac0,26,29),(0xc6ba214a3b847e793e090,26,36),(0x4ce1c7f012ebfb9aa6ac4,26,44),(0x1537931c99a95eb9934ed0,27,36),(0x75bbc438cc95cdec2328,28,28),(0x95259f8cdcfa16c1e27e8,28,44),(0x4f33cc97420ba70a6fc08,29,29),(0x6a46765184409f1bc542,29,39),(0x6b4d32118eb1eac93da4,29,41),(0xc34b2bbfa76a51de830cc,29,45),(0x25c08d716c9b1a02db852c,29,50),(0xf40ef887c19f374c4fc00,30,44),(0x190a69aa2de30f5132f3e0,31,36),(0x79c6b7d51b71b7a088e98,31,47),(0x1436faaf0cdfcde216300,32,32),(0xe6c118dbfafadc2b6f6b8,32,36),(0x84123269d9a9eb7c4d274,32,44),(0xec35408df29e47557218c,33,47),(0x11036980fceca611a147cc,33,48),(0xa670cfa63bb4fe48ede8,35,39),(0x7c8707d881b964f9e4688,36,38),(0x979958c8e07d8e4f04950,36,43),(0x715544ef63b7d9b74d6,37,43),(0x113f6c07e38d417661dd,38,39),(0x1f55572b92cf05bb6a562,38,40),(0x143838ff5cbb0db5dabe2,38,44),(0xce17a4dcd4eeb46aa5ec,38,48),(0x1a5ee774b5b78d87a290c,38,51),(0x30f03216126e31ee41640,39,40),(0x1577cf34511e4e16de2,39,43),(0x17e57ecb0b9c19bd72199,39,47),(0x465500fd662f2c96c0cf,39,48),(0x1da4d973238b1cb93cbf7,39,49),(0x1ed710b2d085a576c43cd8,40,46),(0x19a39cced54dff269cbfa,41,44),(0xca3a1becb319394c8110,41,48),(0x4cf7311a9b7d2bb7b622,42,48),(0x4bfb1755e8edd24242f28,43,49),(0x103156cf2f5153cbe3a4c,43,52),(0x11d0ec14da75e07223d292,47,51),(0x3f36ff844aada716a4a74,47,52),(0x5bc9bd5cf91fa6540a30e,49,49)]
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
theorem conclusion : AffineWireTree.Solves t1461 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1461

namespace W113Vega13.C04.N1462
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1462
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1462.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xc3312f7754ffc432be32,0x1110010002110,[.raw 2 0x15f7fd7 8 0x130020c04012802]⟩,⟨2,0xc9521054b4e162d12670,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0x61d5c012087548e943a8,0x110020001110,[.raw 2 0x35fff57 17 0x13002052e052c021d02190417020e0a0d]⟩,⟨2,0xa6e69d3e527c098581f8,0x210010001110,[.raw 2 0x3df7f57 17 0x13002052e052c021d02190412020e0a0d]⟩,⟨2,0xfdaed36afb9f89e85b9c,0x100100111200,[.raw 2 0x37df57f 14 0x132012f012c060134020c020606]⟩,⟨2,0x40830ff0ef1af1671370,0x1012010000111,[.raw 2 0x1df7fd5 8 0x134020c04013202]⟩,⟨2,0x20bfcda7c39d35ee7898,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020c04013202]⟩,⟨2,0x22dfeb81ba055f319686,0x11010000211,[.raw 2 0x3d77ff5 21 0x134020530052c0a240220021902120211020e0a11]⟩,⟨2,0x35f95f703c95f917693c,0x12010000111,[.raw 2 0x3df7fd5 8 0x134020132020c04]⟩,⟨2,0x63fc580690b0f13d6d40,0x1100100111200,[.raw 2 0x17df57f 21 0x1430142e282c012b1212020f080d2d0f0134020604]⟩,⟨2,0x47ebc9d709ae2ddfe30,0x1110010200110,[.raw 2 0x15f7fd7 21 0x1930192f192c012b012919253223320c3211012802]⟩,⟨2,0x2d361da9377993d10312,0x110010001210,[.raw 2 0x35f7f77 17 0x13002052e0f2c0a28021d0219060e0a0d]⟩,⟨2,0xb3faa74b74a7e8409998,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x12c02642e01c82d032b042a0429192801fa230a1d141c1e1902ac15]⟩,⟨2,0x2cd14b3cc5f7d8b21936,0x1101111200,[.raw 2 0x3f5d57f 13 0x12b192801261907012f020c04]⟩,⟨2,0x2ae3014bf3d4093ee2ee,0x1101112001,[.raw 2 0x3f5d5fd 8 0x128020130020c04]⟩,⟨2,0x2724e8354dcfe4314154,0x1110010020110,[.raw 2 0x15f7fd7 17 0x1430142e282c012b020f1a0d2d0d012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1462.length) := [(0xdcd146aba4a7ff913150,6,41),(0xc95f1393f401088c8e1c,6,42),(0x6b678305f58b33f1f53a,10,41),(0x172007dcb96df2317a74,12,43),(0x2197b635661d2b945374,13,18),(0x2c6b930112469319e84,14,14),(0x2841423ef31c9fffa046,14,39),(0x10bf84fbced3f36f7ea6,14,43),(0x15307131582977de453c,15,29),(0x2fb23f28372dfe082d6e,15,48),(0xbabad7df7833b04eb6d0,15,51),(0xaf948ae0cb6d2300646c,18,18),(0x21391231b7acd39ba393c,18,29),(0xb4cfc9fe4e8e4a809f2,18,43),(0x1a1402220aa85533cef76,19,44),(0x73be4f9c74e927d59d20,20,25),(0x2e67edb6692c7fe21b8,20,32),(0xe48971d048ebadea9394,20,35),(0x18cafb0f71de1b38f4650,20,46),(0x3131fc68e00786519a56,20,47),(0x899be34d262b003f5528,20,48),(0x997ad1b3dde3bcf7744e,20,52),(0x26ad625890ccd5410750,21,23),(0x314dbd64fe5c33fa1494,22,28),(0x1ee91738909c2d626e834,22,47),(0x1425016d48ba5ad5f627c,23,23),(0x5e0970d4718bcda94d3c,23,31),(0x26b1777cb19fc308b82c,23,32),(0x336938ca15c6b9d92f260,23,51),(0x15d9d49df609321e252fe,23,52),(0xf2a14ae54388bdd091e,25,37),(0xbab44bf68d1a34a3000,25,39),(0x2e0db956dc8da56d699e,25,41),(0x1b2bbe22cc5b0efeba0,25,42),(0x169b888c8a23e6287b060,26,29),(0x1b60e0e66bc90767a5730,26,44),(0xf7180a410fa6105cd7dc,26,48),(0x285c3be79445d7f87e64c,26,51),(0xd082b4f96f3444853f74,27,29),(0x2d67c3804541d0050386,27,52),(0x3eb8e21f761602ab52ac,28,28),(0x9ab39d65f6fd72032984,28,51),(0x10aad34375f2d761b8b78,29,30),(0xf61075152227585b364,29,32),(0x4530b002f0069e3aa74,29,38),(0x41eb3ffc79cf13f426e4,29,41),(0x1f70eea7316adb3b7de3c,29,46),(0x4a193fbe6dde3eb6e73e,29,50),(0x18d2e1e8f03ea28fead64,30,36),(0x259b58b60fcf7acefe072,30,44),(0xc08bb2a0b01add2c716a,30,52),(0x3d3b6dad1331d221930,31,31),(0x33c8d0135034f8bdbcb4,31,32),(0x1284136071bcbde6264bc,31,36),(0x1a46f1119dda9ec883d54,31,51),(0x14c7e6101f1f13bc6cbde,31,52),(0x86e039fb06a5e31ddc34,32,36),(0x7561fc5429ba75adea0e,33,47),(0x3849f460766d58f3abd86,33,48),(0x2b0ffdc8c270c07db000,36,38),(0xe2a03433b7fd914ba28,37,43),(0x62c0d5d318df5a9785,38,39),(0x9497a740f92fe7ac7711,38,40),(0x4ba137445d5e8a152760,38,44),(0xb757869e0093eccf761e,38,48),(0x25a40764564b6f232bf2,38,51),(0x9c62931df5e993ba04f,39,44),(0xbb538d2901d9f353883,39,49),(0xcf23404d40d3e2f6f2d,40,41),(0xf393c54b3513a191a096,41,44),(0xd3ea35711184eeb43c11,41,48),(0x3dcd142d29aa3604b635,41,52),(0x362bede3a9b65c09fef8,42,51),(0x41196907d75a48a503d0,42,52),(0x462f9c1ab0aa3ae90d9c,43,44),(0x65374fa59a9d8042048d,43,48)]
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
theorem conclusion : AffineWireTree.Solves t1462 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1462

namespace W113Vega13.C04.N1463
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1463
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1463.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x3cf9e932ac9e5178a48,0x110020001110,[.raw 2 0x35fff57 21 0x130021933192e192c012b01291e170a150a0d4b11]⟩,⟨2,0x5c2270866a3e10665c0,0x110010001210,[.raw 2 0x35f7f77 28 0x13002018c33018c2c012a0129012614210a1a0a1842150a1201a515]⟩,⟨2,0xea160422977f3d7e3f8,0x210010000111,[.raw 2 0x3df7fd5 8 0x12f020132020c04]⟩,⟨2,0x372c290eb83a9a8b9c0,0x110101011200,[.raw 2 0x35ddd7f 33 0x1330130012c020a02060a19333231322f192c012b012a0a190a1714160a126415]⟩,⟨2,0x82b6918d6009f21bf80,0x1110010001210,[.raw 2 0x15f7f77 35 0x130020c0401c333372f2d2e642c032b7d2808211e200a1d081a0a191e184e1501f51b]⟩,⟨2,0xcfb09fecb5a6d5acb4,0x1100100021100,[.raw 2 0x17dff5f 35 0x1330130012c020c080f30052f052e0a280420061d0c1902180217021602151e0a1919]⟩,⟨2,0x4af3457a3552d3260b2,0x1110100021100,[.raw 2 0x15dff5f 41 0x1330130012c020c020a0a0187302d2f2d2e022b0182281220021f121d161c121b0194191418029319]⟩,⟨2,0x1135ab1a0bca9f261fe8,0x100100021100,[.raw 2 0x37dff5f 34 0x1330130012c0601290a2114200a1d34190a1714160a150a140a0f140d6e0a019b19]⟩,⟨2,0x259ba528a567bef71fc,0x100210000110,[.raw 2 0x37f7fd7 16 0x133013101300224080128020c020a06]⟩,⟨2,0xa8b7a2e24997ab329b6,0x1012010100110,[.raw 2 0x1df77d7 12 0x131020a040133012d012c06]⟩,⟨2,0x3710d5cf5629a233d74,0x110101211001,[.raw 2 0x35ddd7d 16 0x133012d012c02240223020a0c013102]⟩,⟨2,0x12ee49b3ee933270b176,0x200100011100,[.raw 2 0x3fdfd5f 27 0x1330130012c06192d012a01293223061506120610060d140c4113]⟩,⟨2,0x5c4d97c4fd1a087218e,0x2010101110,[.raw 2 0x3ff7757 14 0x13101300128060133020c020a06]⟩,⟨2,0x10aeef4f60ba9d5b084,0x200010101110,[.raw 2 0x3ff7757 31 0x233337317830052e012b14286e246e2302190817121250170133020c020a06]⟩,⟨2,0x43c3e3158d1bc4f75ae,0x1002010101110,[.raw 2 0x1ff7757 12 0x131012d012c060133020a04]⟩,⟨2,0xcc835a64fb910508ec,0x1001101110021,[.raw 2 0x1f5d5fd 28 0x372c022b642402212a1d2a190217161516140413281201a517013002]⟩,⟨2,0x3b09f22de1f5c94398,0x1001101111002,[.raw 2 0x1f5d57f 8 0x128020c04012f02]⟩,⟨2,0x5c91e6369c2a849c774,0x102101010001,[.raw 2 0x37dddfd 12 0x133020131012d012c020a08]⟩,⟨2,0x71c41dd7c4881e5cf8,0x102101011001,[.raw 2 0x37ddd7d 12 0x133012d012c060131020a04]⟩,⟨2,0x226fa8c028eeffc6b26,0x1102101010001,[.raw 2 0x17dddfd 14 0x133020c04013101300128020a08]⟩,⟨2,0x1900cb03401a4906b40,0x101201010001,[.raw 2 0x377ddfd 26 0x133021930192c0127018c2408200a1912161214080d0a0a5f15]⟩,⟨2,0x5a31038f9caaaf847a,0x111201010001,[.raw 2 0x357ddfd 14 0x133020a040131012d012c022408]⟩,⟨2,0xc5bf1c28845fa5a7e6,0x200101110001,[.raw 2 0x3fdd5fd 14 0x13302240223060130020c020906]⟩,⟨2,0x16b6379b7b316e34c50,0x110201110,[.raw 2 0x3fd7f57 18 0x1310130012802240801330223020c020a08]⟩,⟨2,0x3f27befeb555ef9316,0x1101110021,[.raw 2 0x3f5d5fd 13 0x12b0129192819070130020c04]⟩,⟨2,0x3a32190da45f1024800,0x1101110201,[.raw 2 0x3f5d5fd 35 0x1c333372f2d2e642c032b7d2808211e200a1d081a0a191e184e1501f51b0130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1463.length) := [(0x2948173cf51cd128eda,6,41),(0x12671e944de838b6fdd8,10,39),(0x67bbcfbe6c7e7794afc,12,43),(0x109f8a935a551a5c138,13,18),(0x7ade5e5425d7fb6c520,13,25),(0x75f2e14435837ef86cc,13,29),(0x5282a1b7d4ed13255e,13,41),(0x13fdf5314e36d9f46fa,14,39),(0x9dbb04aad9387ba1a1e,15,44),(0x3ddb4f0d47ff6c66e4e,17,44),(0x18922d742d6eb0dd1e0c,18,18),(0xc36fdf8e21230f2fd88,18,32),(0x18f16c277bdc582d534,18,43),(0x1f582dc6a4b61aeeb14c,19,51),(0xbed5199541475940cc,20,21),(0x762515d7946c7190b78,20,23),(0xae08a8325bda1db2860,20,25),(0x23357e9029d5829ba76,21,39),(0xb1f85b662d20493252,22,38),(0x9f8d60588f7ff5105d2,22,46),(0x2ca55dfff72bc91c84c,23,23),(0xc1b2a680aacefa1dc44,23,25),(0x4aa556524a56f2a5ca4,23,29),(0x81a838fdcc80ca77c18,23,31),(0xeb9677cfbed37b2a8a,23,41),(0x2174ca910b00a2a39a4,25,29),(0x42570a4e2c8b3fbaf2,25,41),(0x419f5779bd103465668,26,36),(0x16f69ff3275d79754e0c,26,48),(0x8684e0f05751cf2274,28,32),(0x8fee0de39809090c35e,28,46),(0xf8e1cd23e3a99363712,28,47),(0x8ab22a9757604cb82ec,28,48),(0x72944d1c3271706cb68,29,29),(0x7362e0ba9eb3e808528,29,32),(0x725748fce13edf0cbc,29,38),(0x1afeacb04a4eca95612,29,41),(0x4c59a30ba4d7de0f5dc,31,31),(0x1f32af9d951d2448a8f8,31,36),(0xce507a3396c146f8046,31,47),(0x982c1942a1df5383208,32,51),(0x11f162312c2f0f90882c,33,36),(0x1b0735bc29232922c1f6,33,48),(0x2fe3d48c5645c38d774,35,38),(0x37f27006acb1791b7f6,35,42),(0x110761156a9889547e76,36,38),(0xacfa2e00bb64ca44474,36,41),(0x10c31977118ec301b69e,36,43),(0x34771caf49fbededee,37,43),(0x2373c45bba588ab1b5,38,39),(0x5a3b10e8dabda241239,38,40),(0x127024f25c6b3ded456,38,44),(0x5e48245bb0c7dbb2e8d,38,48),(0x325b5be4876f9a7c21,39,43),(0x94243186f2fdf040bad,39,44),(0x6d14eac8ea2a343e156,39,48),(0x1d5673efccf54e24355,39,49),(0xba7985cd632b8d6a1aa,39,51),(0x1ef83db95d6cfdefabc,41,48),(0xc2bc4b76e106ac642f,41,51),(0x18b8bf7d84dc94a1e65,42,44),(0x339a466e3b1addbcea2,42,48),(0x1c5d4c2180e478d10cd,43,44),(0x4dcccee2d16ba9bca72,43,48),(0x51f3bf50e07f94ca667,43,49),(0x5bf36ee1989aad2678e,43,51)]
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
theorem conclusion : AffineWireTree.Solves t1463 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1463

namespace W113Vega13.C04.N1466
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1466
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1466.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xcbf2cc19ccadc918b1c,0x110010000112,[.raw 2 0x35f7fd7 10 0x12f020130012d012c06]⟩,⟨2,0xb5d14d0dd537f563fa8,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02052f052d0220021d02190218020d0a0f]⟩,⟨2,0x12b26a108e2151cc3d60,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13202072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x27e54bc407d874c337c,0x110010201110,[.raw 2 0x35f7f57 8 0x131022204013002]⟩,⟨2,0x3f4f7ce29de7bf6515c,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0x17b26c962bd68a9550c,0x1001101210001,[.raw 2 0x1f5ddfd 8 0x130020131022204]⟩,⟨2,0x12ade22b13b3e63faa4,0x1101111200,[.raw 2 0x3f5d57f 13 0x12b192801261907012f020c04]⟩,⟨2,0x5cabaf006a2cb1eec,0x1001101110200,[.raw 2 0x1f5d5ff 15 0x1930012b01261907012f012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1466.length) := [(0xefbb709a2d592d7aac,3,38),(0x1d8cb639af1248daea0,9,39),(0x20e6d15d780ad4e410f0,10,24),(0x3205fc25f126b1f7b7f0,11,35),(0x14d08e1490b63a1b95a0,12,22),(0x1a378ab246fd55dbe70,12,26),(0x3586950788352a78f74,12,38),(0x90ea48de5060169edd60,12,47),(0xe3e3e27d82e135a93f0,13,36),(0x4a5c4def519872a358,13,39),(0xa2518d0a925dc55a32,13,43),(0x16115458de5698737caa,13,44),(0x1af2d23b61d6ddf9d5e0,13,45),(0xdcfef75a2b75f75e4fe,13,50),(0xb0acbc8991c7cc51a8,14,39),(0x143db1a21503ad6e08,14,43),(0xad45d7c335546d9c4d4,14,47),(0x16599cc75d060738bccc,14,50),(0xad3fda7152ce15cffc,15,29),(0x15e081c70f9275110750,15,44),(0x361310ebec450bb1990,16,29),(0x126f9a075c6126a4b058,16,35),(0xbc9e837791569bd26c,16,43),(0xc7e0ad35c9517dbcac4,16,49),(0x10eab195ff8a7a727ea4,18,18),(0x260ef00e06785aff6fc,18,25),(0x2c06cccbef1988e39700,18,34),(0x1b8a1f6912c14d8d34bc,18,35),(0x59552f627ced202952,18,39),(0x36062050c4177241f32,18,43),(0x64960c9bf7695bf5c8a,18,47),(0x5c5f591810c547e174,19,43),(0x48917872167893e1848,20,29),(0x1f4d5792d8ed5a1b5a40,20,44),(0xcd99cfe522f5ae77b30,20,45),(0x6351ccab90a4a289e4,20,50),(0xf22dc43b72f837e6588,21,44),(0xbe57372928a61454d4,21,45),(0xd405055c6873b34838,21,47),(0x482b28253324a934a78,22,24),(0x71e412bb71eb59f6b00,22,36),(0xff94f3219e47a2737d0,22,45),(0x15866ca829981845f65c,22,47),(0x112f6a1780f605d11620,22,49),(0xea478521c7e5b8dca98,22,50),(0xb360813c8574ad4f014,24,29),(0x618db31baf1c11ef9288,24,35),(0x85c35bf3950f81d8e0,24,43),(0x1e0136dff8c59423c7f0,24,44),(0xd630265745d41d88e8,24,48),(0xaa917957abd03c42de0,25,25),(0x7afd02b7341119f7d38,25,36),(0x1093cf01921d31403f08,25,45),(0x6b7afe934cc44f2fc,26,29),(0x5affe1467c2e7aa907c,28,29),(0x41efbf95c499db2c0ab8,28,36),(0x1783a5fb3db230bf4e4,29,29),(0x267cd02e8e1e25c5dc8,29,30),(0x4989d67eb49a3b76c2,29,41),(0x92d41d5fc1162baddae,29,45),(0x13c116f49e023a074c2e,29,47),(0x1bb9a17dfbba25379662,29,50),(0x22f53afd183542ef2128,31,44),(0x49ba265f812680ca4c0,32,36),(0x4a257d541aaa9cdb810,32,47),(0x729fb34907e722a3f14,32,49),(0xa744249d9c5b9b9b7f8,33,45),(0x72495d07f96a79ae90b8,35,36),(0x21a6aa63f4895c7a0ac,35,39),(0x68ca65fba92eee438860,35,47),(0x79109a030cc5970060,36,38),(0x481fe759b95fffdef00,36,43),(0xaef5526d01e396bfc,38,39),(0x1011626b79accc947fa,38,45),(0x60108e745ab2a7b9a,38,50),(0x1fe2a3e9567b030b7fc,39,40),(0x128e846c5a4327f55f4,39,47),(0x2a72911a5c707a31602,41,44),(0x3d2ab2bc377769a641,43,43),(0x2e59be4f2f34919f7b,43,44),(0x3d4ecf2693efd989bbe,43,46),(0x1eb4f1c95ed6587f8c,43,47),(0x14910aa1b91d54fc830d,44,50),(0x5a67de987f5980b49479,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1466 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1466

namespace W113Vega13.C04.N1469
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1469
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1469.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x7ce40b9ae1d5bbef3d77e,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020130020304]⟩,⟨2,0x4792f0f57c335d570c466,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x65340988d3b7673e8259e,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020531052f021d021c02190218020d0a0f]⟩,⟨2,0x49921153a6d24a331a694,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c02322f192d022b192802260a1c0a1b0a19140e6413]⟩,⟨2,0x80c3572a8d5a52312e3ac,0x110200001110,[.raw 2 0x35fff57 21 0x134023230192f192e022b0129012628170a0d6411]⟩,⟨2,0x1e083baababb257badb4c,0x110100001120,[.raw 2 0x35dff5f 24 0x1340203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0xc5c7122578ffdc889702,0x210110101100,[.raw 2 0x3dd775f 8 0x12e020304013202]⟩,⟨2,0x2977a6578bd09d4729d8,0x1110100001120,[.raw 2 0x15dff5f 25 0x134020c0405340a310a2f052e0f280a23041d0c1904181913]⟩,⟨2,0x2a178eef5fc66ff6a2868,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13202012e020304]⟩,⟨2,0x9fd0697e1e15d09be086,0x1101111200,[.raw 2 0x3f5d57f 13 0x12b192801261907012f020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1469.length) := [(0x6b3d3de72de583ec2d04,9,39),(0x123f5a5f5729904574480,10,18),(0x27e164863f79688cf6597c,10,26),(0xd84480bffa9455ea726c8,10,30),(0xc95fc545c479ce7c93e0,10,38),(0xbb89fe6701edefdf3434,10,39),(0x35568e7eae5adc69ccd66,10,41),(0x1e266132a59ddea9e134,12,38),(0x1e8e25befd808de047342,12,43),(0x2eabf59b6282b9baff9c8,13,22),(0x25adf836860e7a31411bc,14,14),(0x108f25d241c13eff22e74,14,18),(0x6d1386067eda0bb1b0dc4,14,35),(0x90be40524454b7b5a86a,14,39),(0xfe3b106f4eba5f3bfeb20,14,44),(0x5a815b63d8f660073ec20,15,32),(0x5674587cba585d0a9b6bc,15,35),(0x7c40067325444843a9eb8,17,35),(0x5dc1bcfaa5793f0bef4e4,17,52),(0x4683b864ccfa8011858dc,18,22),(0x4461acd90459200ec01b8,18,28),(0x17124c13c9c3d04e36c470,19,35),(0x887a28b5855b2c652500a,19,52),(0x132e6db7c2d534546cd7c,20,24),(0x42d975ed22b7e2f141248,20,45),(0xd3a114a8143ed06556bf2,20,47),(0x377fcd5b7d2b19007ab24,21,24),(0x2af832579f7d57e990ce4,21,25),(0x5165b61b3c4ad97e30cac,21,45),(0x2fcda994fddbac561997a,21,47),(0x5360ae42858dd697b8512,21,49),(0x84277e733466c056d698,22,25),(0x4348541a30e41159cdf4,22,35),(0x200b79e5d44fc7f95b30,22,38),(0x16b504162bdc13b56e558,22,45),(0x62dfd11027a3588b1f838,22,47),(0x7e12582e81ddf6923acaa,22,49),(0xbe0241516a3cd70fb708,22,50),(0x73c74f3f512b0449c86e,23,38),(0x8abbbaeccd6002ac07cfe,23,40),(0x868bb5b8598d49b8a2d14,23,46),(0x179cb05de1b9c00afa12,25,38),(0x168c348f0af58fc8d12ae0,26,44),(0x69ff4b023cd8fa684d74a,26,52),(0x894ccd30f9b6b42391a8,28,28),(0x7416499d076242c223aac,28,37),(0x10abfc4b00565769c9ad90,28,52),(0xb65405cb4274ed142f64,29,29),(0x43857b4ccea80eac3248,29,39),(0x2ceb768367f419f5518a,29,41),(0x6158c4bff1dec27ac85b8,30,52),(0x9d16779b6f9538f061040,31,40),(0x27783eaecf9aa4b9db790,31,46),(0x2382a369026aaa427ce14,31,49),(0x86de89dacede10c854d8,32,45),(0x2a9ba27a185e497cadce0,32,49),(0xa856f43fcc6f88f57452,32,51),(0x55c54254167ea110cc40,33,46),(0xdcb7bf402bba653971674,33,47),(0x6c59898cc9d7f702af3da,33,52),(0xdd54ab6f23d84a1e6caa,35,42),(0xd77507783a364f19a0e6,35,43),(0x190af0ab054d0f93675b6,36,38),(0x92d16d491c145014d692,37,38),(0xa765e4755ea37db1b9fd,37,43),(0x2e9564e1aa1de3103433,38,44),(0x6a2ce246fc3f6c3783cd,38,48),(0xfcb3235a17107c2c80f4,38,52),(0x9e088ad2e5cc57bfa5e6,39,40),(0x147b97a625e353a3b46b,39,43),(0xb74b3917747d2fa0662,39,47),(0x903b083da26735c540f9,39,48),(0x24e67d5630f635e87be11,40,41),(0x22aa4d47c437fa033e21e,40,46),(0xc0ec28766c6bbde5fb5a,42,44),(0x6b04857220201e3a929,42,46),(0x26f2f54a4c34f341e866b,42,47),(0x699f625f651ab34b5782,43,44),(0x26abf7d6719c6f2cc0fd6,43,46),(0xd265f0eca885e5904db6,43,50),(0x231849e802d0b7c5719b3,43,52),(0x1ed36cba1e6ab165ec8a93,50,50)]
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
theorem conclusion : AffineWireTree.Solves t1469 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1469

namespace W113Vega13.C04.N1472
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1472.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xd33cb9fcc8ef4a5c65fa6,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0xc8607428191edb6222fac,0x110010000112,[.raw 2 0x35f7fd7 10 0x12f020130012d012c06]⟩,⟨2,0xa939929e2a7a3ab60da08,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020531052f021d021c02190218020d0a0f]⟩,⟨2,0x57ba78c3084339760ef4e,0x1000100111200,[.raw 2 0x1fdf57f 31 0x12c0201fa34193102932f01fa2d152b0b26781c781b0a1a0a19780e06d217]⟩,⟨2,0x9890c2d9c1f83eb0a6a4e,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201350130012d06]⟩,⟨2,0xc849e442d2a37c03e5b94,0x1000010101120,[.raw 2 0x1ff775f 24 0x136020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x677c1d1c525e6a33bffac,0x1000010201110,[.raw 2 0x1ff7f57 21 0x136023230192f192e022b01290126281c0a0d6411]⟩,⟨2,0x3f45c1073300f9fccec44,0x1010010201110,[.raw 2 0x1df7f57 12 0x136020a040132012e012806]⟩,⟨2,0x14e6954ee98cc090965f4,0x1110210000110,[.raw 2 0x15f7fd7 8 0x135020c04012802]⟩,⟨2,0x94f5ea6ac23fa4a5f219e,0x1101001010021,[.raw 2 0x177ddfd 12 0x13202013601350128020a08]⟩,⟨2,0x114e25b52bc4e790f1dc2,0x110120000110,[.raw 2 0x35dffd7 10 0x135020134012d012c06]⟩,⟨2,0x43e994581fe2e47aefc06,0x110120001110,[.raw 2 0x35dff57 6 0x13302013402]⟩,⟨2,0x30925309f3bdeb1933f56,0x111101210001,[.raw 2 0x355ddfd 21 0x3230192f192e022b01290126281c0a0d6411013602]⟩,⟨2,0xa816b9b5571fb54d013e,0x1111001010021,[.raw 2 0x157ddfd 12 0x132020a0401360135012806]⟩,⟨2,0x15e388bb9c02233ca2324,0x11101211001,[.raw 2 0x3d5dd7d 12 0x128020a0401360132012e06]⟩,⟨2,0xa960ef85d1f16a32f502,0x101101210001,[.raw 2 0x375ddfd 12 0x132012e0128060136020a04]⟩,⟨2,0x28a8feb39074618b8b928,0x1101111002,[.raw 2 0x3f5d57f 8 0x12802012f020c04]⟩,⟨2,0x291c425794c07dea49718,0x1101111200,[.raw 2 0x3f5d57f 13 0x12b192801261907012f020c04]⟩,⟨2,0x1ce0d0a440a9d3cabdec,0x1001021111001,[.raw 2 0x1f7d57d 10 0x134012d012c06013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1472.length) := [(0x5421adc58c394100e0af70,10,23),(0x19d5ea9698c9833103df4,10,26),(0x213cec769abddf70af3278,10,31),(0x8af5a560da9a1ef38e95a,10,38),(0x6f7484fc754df0c8b12c4,10,41),(0x16763e6cc218a500bc647c,12,22),(0x23aaa708b3d979f0e1cc4,12,38),(0x1087b1c4d08312034a5b92,12,43),(0x31aaabec317015cac2e70,13,13),(0xf05c9b0686e2a5e9d074,13,21),(0xc9b10457a9fd2f51d977a,13,44),(0x91db1ef0b41f8d96b6a48,13,52),(0xaa6bfccee614e871babd0,13,54),(0x309231f6a1fc423a5a5b8,14,22),(0x52bf766391c22acbe3c20,14,35),(0x735179df542fb51043b4,14,38),(0x9ea8848cabd6c081d936,14,43),(0x429a9b3c37e895899b412,14,49),(0xa9df010d14f366b2ace96,15,44),(0x169d72337f6c87a064f9a2,16,44),(0x56567e12e3f993dead240,18,28),(0xd3750fca518dd44227588,18,32),(0xdf515788f2731cad84bfc,18,35),(0x26e3bc83ecf3eaa8318f58,18,44),(0x1b3db99038ec75e87456f0,20,49),(0x6fbbd94adc928f5746fe6,20,52),(0x71cf72635008b7bfb2868,21,24),(0x657d8416788b63efc536c,22,22),(0x3a2aab2e4b3689683e786,22,37),(0x8bcf4de0ac003ac48e74e,22,47),(0xe2b199a9848990d084f7a,22,54),(0xdc91bf48bf6f865a039f4,23,23),(0x8b427ebfe4cf6a12500cc,23,25),(0xd437da380cc4bc73fdca8,23,29),(0x83260cebfa91b447ee636,23,45),(0x83ea7eb6a083f14d71712,23,49),(0x286d4bb8be312215160844,24,36),(0x17e6d849c6d017b591e4,24,39),(0x2024e0a450e9dc982110,25,25),(0x10134ba9fd2bf510e88c48,25,54),(0x18e13f5caa9e7de2c581c4,26,44),(0xdcb7580ccd1ff3e435110,26,54),(0x116d6232a3bded5d93dc2,28,45),(0x235fc5948ee91dc807034c,28,47),(0xd17f659d6d8d74b46cc50,29,29),(0x151719f05dc27e3cdb36f0,29,52),(0xb6f3153f610259bc7c286,29,53),(0x1497e0335b40a99cb5544,30,36),(0xbdd5d34b04a4e9152e0cc,31,36),(0x8fa9a3baa0fc35bc1d5f2,31,46),(0x984d2e23bfeef07115bb0,32,47),(0x22a272ec2717a11637c688,33,47),(0x1905552d223012bff96f7c,33,49),(0x31e2e589f653e022f31ac6,37,40),(0x41b74afdf574eaad86378,37,43),(0xb26bbd1ff029325a37b,38,43),(0x8cac3873d6a0eeb24d32,38,54),(0x49699a9c516e9ea789874,39,40),(0x1074758e18eae4d2318d8,39,44),(0x3b863e02e07e170e917b8,39,46),(0xfbeb67cbcea36dfc3fdc,39,47),(0x11fe516172ab565b0b2f1,39,49),(0x18237485fcc6db65f0dd9c,40,53),(0xa1463c2d459bb26172dd,41,49),(0x4b69c4ff392a2ff8d60c4,42,47),(0xe3cbc879043de1fa7df9,42,49),(0x198ca5580a75210282a2,43,43),(0x2e0441797397eb1e9dd3,43,49),(0x4279b5fa215eec7b090b1,43,53),(0x1bc664eedbdbaec79955d0,44,47),(0x4f7da0bff739c22b1dacd,44,49),(0x2e4f76372143ca0474997,45,48),(0x232875b97364457ab42dca,50,50)]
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
theorem conclusion : AffineWireTree.Solves t1472 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1472

namespace W113Vega13.C04.N1474
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1474
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1474.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x42006,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,50052,0x110010000112,[.raw 2 0x35f7fd7 10 0x12f020130012d012c06]⟩,⟨2,14280,0x110010001112,[.raw 2 0x35f7f57 10 0x12f012d012c06013002]⟩,⟨2,93194,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1350223020c06012802]⟩,⟨2,61303,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201350130012d06]⟩,⟨2,44434,0x1000100111200,[.raw 2 0x1fdf57f 31 0x12c0201fa3402932f02932d152b0b260a206e1c781b0a1a0a19780e06d217]⟩,⟨2,63124,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02052f052d0220021d02190218020d0a0f]⟩,⟨2,78463,0x1110210000110,[.raw 2 0x15f7fd7 8 0x135020c04012802]⟩,⟨2,35231,0x110120001110,[.raw 2 0x35dff57 6 0x13302013402]⟩,⟨2,0x46b29,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x13202012e012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1474.length) := [(2990,0,0),(7489,0,1),(7497,0,2),(6065,0,3),(6367,0,4),(6172,0,5),(6086,0,6),(5790,0,7),(6159,0,8),(6618,0,9),(6160,0,10),(6422,0,11),(6579,0,12),(3806,1,1),(6617,1,2),(5955,1,3),(6736,1,4),(5905,1,5),(5869,1,6),(5501,1,7),(5919,1,8),(6571,1,9),(6036,1,10),(6230,1,11),(6380,1,12),(2941,2,2),(6370,2,3),(6646,2,4),(6414,2,5),(6369,2,6),(6458,2,7),(6232,2,8),(6284,2,9),(6369,2,10),(6262,2,11),(6121,2,12),(3503,3,3),(6178,3,4),(6842,3,5),(6851,3,6),(7200,3,7),(6950,3,8),(6094,3,9),(6721,3,10),(6564,3,11),(5877,3,12),(0x71c2e,3,20),(90512,3,39),(15581,3,43),(0xb648e,3,46),(42778,3,55),(3359,4,4),(6244,4,5),(6238,4,6),(5879,4,7),(6342,4,8),(6973,4,9),(6347,4,10),(6599,4,11),(7201,4,12),(0xf4ff7,4,55),(3442,5,5),(6931,5,6),(7522,5,7),(6735,5,8),(5934,5,9),(6713,5,10),(6258,5,11),(6165,5,12),(3456,6,6),(7362,6,7),(6738,6,8),(6066,6,9),(6747,6,10),(6407,6,11),(6122,6,12),(4299,7,7),(6868,7,8),(5110,7,9),(6884,7,10),(5955,7,11),(5083,7,12),(3480,8,8),(6368,8,9),(6731,8,10),(6750,8,11),(6066,8,12),(3861,9,9),(6424,9,10),(7163,9,11),(7847,9,12),(3331,10,10),(6564,10,11),(6395,10,12),(0x42f8c,10,15),(59716,10,18),(0x10effa,10,23),(0x1b0e5b,10,24),(0x67375,10,32),(0x2144e6,10,45),(0x2f6f86,10,46),(0x2b3541,10,47),(0x229260,10,49),(0xdf7e6,10,51),(0x98a5b,10,54),(3468,11,11),(7093,11,12),(0x5a3a5,11,55),(4062,12,12),(0xa4ff5,12,22),(0x66d5e,12,43),(16382,13,22),(0x1a31b,16,44),(0x2cf0f,20,25),(0x5235f,20,45),(0x84ed6,20,47),(0x24ac2,22,25),(12077,22,34),(77584,22,35),(0x63d90,22,36),(2952,22,43),(0x1e4ba,22,44),(0x34fe8,22,50),(13781,22,53),(0x45794,24,36),(39386,24,55),(1590,25,39),(30115,25,44),(31536,26,44),(3611,27,44),(16497,29,39),(0x22f5f,29,54),(0x754f1,29,55),(0xec042,34,44),(0x2787db,34,55),(12756,35,38),(0x5f43f,35,45),(0x43f8d,35,46),(0x36fa9,35,47),(0x13dd06,35,54),(0xdbda0,35,55),(0x131995,36,46),(0xc5eeb,36,54),(1721,38,43),(5856,39,43),(0x78ea4,40,45),(0x44597,40,47),(0x7b699,40,51),(0x6d285,40,53),(58095,40,55),(9364,43,45),(83481,43,46),(64401,43,47),(33522,43,54),(52256,44,49),(0x828ed,45,48),(84311,45,54),(0xf84cf,45,55),(16854,46,47),(0xca764,47,49),(0xb685a,47,53),(76936,47,55),(0x4dd0e,50,55),(0x425fa,51,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(58,![10,-7,-7,0,4,6,11,40,9,-30,2,-29,-16]),(1865,![13,10,-6,-21,19,-15,-12,-33,-12,28,-6,4,40]),(80867,![0,1,-2,3,0,0,-2,-3,2,1,1,4,-2]),(289,![37,17,3,-9,7,-33,-2,24,15,-15,-6,-40,31]),(22701,![1,1,1,1,3,-3,-4,-3,-3,4,0,1,2]),(3397,![2,16,40,10,-16,-16,-9,-3,-16,-37,-2,14,-18]),(0x31f0f,![1,2,1,-1,1,-3,0,1,-2,2,-2,-3,4]),(118,![16,9,-8,7,11,-26,-19,-40,24,21,-3,21,-3])]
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
theorem conclusion : AffineWireTree.Solves t1474 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1474

namespace W113Vega13.C04.N1476
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1476
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1476.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3b218f2,0x1210010001110,[.raw 2 0x1df7f57 10 0x138020132012e012806]⟩,⟨2,0xa8eddc0,0x2110010001110,[.raw 2 0x35f7f57 6 0x13802013002]⟩,⟨2,0x588913c,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13802012802]⟩,⟨2,0x5e38932,0x110010000112,[.raw 2 0x35f7fd7 10 0x12f0201380130012806]⟩,⟨2,0x118cda99,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1380130012f06012802]⟩,⟨2,0x35c1198,0x110120001110,[.raw 2 0x35dff57 6 0x13302013402]⟩,⟨2,0x2e551c7,0x1001101111002,[.raw 2 0x1f5d57f 10 0x1380130012806012f02]⟩,⟨2,0x33b8263,0x110101021100,[.raw 2 0x35ddf5f 25 0x1360131012c060a3705320a2f052c0a22021d061902161411]⟩,⟨2,0x3f02854,0x1000010121110,[.raw 2 0x1ff7757 29 0x1e38323705331931192f372c012b32230a210220021a18195519013602]⟩,⟨2,0x29fab8,0x1001201110001,[.raw 2 0x1f7d5fd 6 0x13002013302]⟩,⟨2,0x2c9d579,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x13202012e012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1476.length) := [(0x74cae,0,0),(0xe9a74,0,1),(0xe9a3d,0,2),(0xe9a65,0,3),(0xe9b1c,0,4),(0xe99c4,0,5),(0xe9a5e,0,6),(0xe99e0,0,7),(0xe99cd,0,8),(0xe9aed,0,9),(0xe9a20,0,10),(0xe9a3e,0,11),(0xe9b27,0,12),(0x74d16,1,1),(0xe9aa7,1,2),(0xe9a4d,1,3),(0xe999f,1,4),(0xe99f0,1,5),(0xe9a75,1,6),(0xe9a1c,1,7),(0xe9a12,1,8),(0xe9a25,1,9),(0xe9ab8,1,10),(0xe9a9f,1,11),(0xe9987,1,12),(0x74d74,2,2),(0xe9a32,2,3),(0xe9a3b,2,4),(0xe99a0,2,5),(0xe9a47,2,6),(0xe9935,2,7),(0xe9961,2,8),(0xe9a5c,2,9),(0xe9a72,2,10),(0xe9abd,2,11),(0xe9980,2,12),(0x74d18,3,3),(0xe9a3a,3,4),(0xe9a52,3,5),(0xe9a62,3,6),(0xe9acd,3,7),(0xe9a84,3,8),(0xe99f6,3,9),(0xe9a33,3,10),(0xe99be,3,11),(0xe9a3a,3,12),(0x74c46,4,4),(0xe9bf8,4,5),(0xe98de,4,6),(0xe9a58,4,7),(0xe9ae8,4,8),(0xe99af,4,9),(0x2168c12e,4,10),(0xe9b72,4,11),(0xe99f3,4,12),(0x30314b0,4,44),(0x74c72,5,5),(0xe9be0,5,6),(0xe9c19,5,7),(0xe9a7a,5,8),(0xe9a5d,5,9),(0xe9a86,5,10),(0xe9814,5,11),(0xe9b3e,5,12),(0x74c43,6,6),(0xe9774,6,7),(0xe99ea,6,8),(0xe9ae9,6,9),(0xe99e8,6,10),(0xe9d7a,6,11),(0xe999b,6,12),(0x74989,7,7),(0xe984e,7,8),(0xe9cb3,7,9),(0xe99a9,7,10),(0xea0ec,7,11),(0xe999f,7,12),(0x74cbd,8,8),(0xe9b84,8,9),(0xe9a40,8,10),(0xe9c1e,8,11),(0xe9a9f,8,12),(0x74ca2,9,9),(0xe9a44,9,10),(0xe9841,9,11),(0xe9a54,9,12),(0x74d03,10,10),(0x1a5ae5856,10,11),(0xe9a09,10,12),(0x30fa57af,10,24),(0x15150eb2,10,26),(0x1e87e11,10,27),(0x5372f36,10,38),(0x1210ede6d,10,40),(0x7533c129,10,45),(0x15b5af4b8,10,46),(0x12cc9b54c,10,47),(0x4fbd329f,10,52),(0x58cbac49,10,54),(0x7499f,11,11),(0xe9b39,11,12),(0x74d04,12,12),(0x1aafb87,13,43),(0x4fef224,14,43),(0x1865064,15,43),(0x316ac68,15,44),(0xd64c60,16,43),(0x1531dd88,17,44),(0x3c9744,19,43),(0x651834,20,25),(0xe0c820f,21,55),(0x8c4d1fb,22,23),(0xef55b77,22,25),(0xeaaeff8,22,36),(0x5a98257,22,49),(0x65d9390,22,55),(0x46a569c0,22,56),(0x951c146,23,36),(0x2786642,24,36),(0xc4f6672,24,44),(0x6a001f4,25,55),(0x72fcb25,29,29),(0x8ad18a4,29,32),(0x195d024d,29,35),(0x64472c,29,39),(0x19961a2e,29,44),(0x22a7746,31,56),(0x3d331c0,32,40),(0xef8a53,32,43),(0xd517b65,32,44),(0x7ca6f31,34,43),(0x11d8ddce,34,44),(0x367d5e00,34,49),(0x30ee4d51,35,40),(0x5ccd4d8,35,47),(0x91c642ee,35,49),(0x438f94b0,35,54),(0x1a0e09ce,36,40),(0x1d51666d,36,47),(0x143d2c39,36,53),(0x1e36e34a,36,54),(0x8915a9c,36,55),(0x1db9519,39,40),(0x9b7947,39,47),(0x1d94169,39,49),(0x968354,39,51),(0x7676d3,39,53),(0xea6f64b,40,46),(0x182ec883,40,47),(0x15e19a87,40,56),(0x130cc9,41,43),(0xd837bc,43,46),(0x156f14c,43,47),(0x2ebe8a8,43,53),(0xce8568,43,54),(0x2b3dd3c3,44,45),(0x27efa831,44,46),(0x368c6893,44,47),(0x1c8f4280,44,51),(0x6305294c,44,56),(0x2be866e7,45,46),(0xb16f6453,45,54),(0x12db047f,46,49),(0x29a38d46,47,49),(0x9135b8af,49,56),(0xa0687ebb,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2d1cc3,![4,-2,-3,2,-12,18,-21,-36,-7,8,-3,40,-8]),(0x5b73de0,![1,-3,2,0,-1,0,-3,-2,0,0,0,4,-4]),(0x219b9,![24,-6,7,-6,-28,16,-4,40,24,-29,0,-23,-12])]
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
theorem conclusion : AffineWireTree.Solves t1476 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1476

namespace W113Vega13.C04.N1478
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1478
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1478.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x18a91621ad25a8b120,0x1110010201110,[.raw 2 0x15f7f57 10 0x1310222020c06013802]⟩,⟨2,0x159a78bf0d42f438a0,0x2010110101100,[.raw 2 0x3dd775f 6 0x13902013202]⟩,⟨2,0x531de9ffa05d10d3a0,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0x29b964c6709d0e55d0,0x110010001112,[.raw 2 0x35f7f57 10 0x12f012d012c06013002]⟩,⟨2,0x35311769c2ee771bc0,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x3d1dfd54338bf1ac0,0x1110010001112,[.raw 2 0x15f7f57 12 0x12f012d012c020c08013802]⟩,⟨2,0x59ca3c7a0bda410c10,0x1010210101100,[.raw 2 0x1df775f 10 0x1390201380133013206]⟩,⟨2,0x29579434f0a60f92a0,0x1010120101100,[.raw 2 0x1ddf75f 14 0x139020138013701320131012f0a]⟩,⟨2,0x29c064752e2e302c60,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201350130012d06]⟩,⟨2,0x2fc51d4af769e4f30,0x1110210000110,[.raw 2 0x15f7fd7 8 0x135020c04012802]⟩,⟨2,0x2eaa2ccb792069310,0x1001101111002,[.raw 2 0x1f5d57f 8 0x128020c04012f02]⟩,⟨2,0x26cbc73c27ccce7950,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013902]⟩,⟨2,0x18b6c17b92567aa9a0,0x1000120110100,[.raw 2 0x1fdf5df 10 0x1350134012c06012d02]⟩,⟨2,0x7287036a1c7c9de40,0x110101021100,[.raw 2 0x35ddf5f 25 0x1360131012c060a3705320a2f052c0a22021d061902161411]⟩,⟨2,0x1505c7dc91e80cee80,0x1000010121110,[.raw 2 0x1ff7757 27 0x193705333c31192f192d732c012b3c22021a18190c0d5a17013602]⟩,⟨2,0x15767b7654df7689d0,0x1201110001,[.raw 2 0x3f7d5fd 8 0x138020133020c04]⟩,⟨2,0xc424c2d0281116200,0x1000100110102,[.raw 2 0x1fdf5df 10 0x130012f012c06012d02]⟩,⟨2,0xa02261561e61c3a60,0x1111001020011,[.raw 2 0x157dff5 16 0x132020a04013801370131012f012c0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1478.length) := [(0x2646574770a919f09e0,10,24),(0x1fa2b0d56e94703e60,13,22),(0x83599cd7878c42a8f0,13,44),(0x11162278bb9e8305a10,13,49),(0xb648849f148329ee,14,43),(0x659cf487bc6f60f40,15,43),(0xf3c47b40ebca208570,15,44),(0x30138a0ae4cc0a76f0,15,49),(0xb6bbb89cc2b504660,16,43),(0x35db2d1035a1bbf510,16,44),(0x84ac7b0567fd66488,17,43),(0x120b8f9218cbd904e0,17,44),(0x62f284dd7ca4359980,18,18),(0x38384ca0cd5e1d1b840,18,35),(0x1aeffaa3119d80230,18,39),(0x3b277bd985b2a2e820,18,44),(0xf24ff260fca381070,18,45),(0x25247c3e567899746,19,43),(0x71fff8a368639ee150,19,44),(0x6b1d58ff053bc16440,21,47),(0x175cfccdf6622fdf40,21,49),(0x8a726ba964408c2ce0,21,55),(0x1c9cf001f8643cc6270,22,47),(0x1557d3d89082e68e0e0,22,49),(0x90f1dbe5ce8f8de620,22,55),(0x55f832a2486cbeb40,23,43),(0xdae62934924f36a00,23,45),(0x249927774c599576150,23,57),(0x19ea6662aac325d2540,24,35),(0x29e69f376ea3e16b0,24,43),(0x7f6ecfd4ab90ce8e10,24,57),(0x431ce85bb3a0dd11a0,25,25),(0x14e551ed6ac2ed3a80,25,49),(0x3ea282c225e5e42dd0,25,52),(0x8730b4827b5959ba0,27,35),(0x6e0e954d84eccafb40,27,57),(0x6ab0b6f2d0e5cd85e0,28,29),(0x8edf7c37f485a4b360,28,36),(0x69d666a5ad6d3d2e0,28,39),(0x22920a4f0e0d52d180,28,45),(0x2f0c3f1c91d6e6c4a0,28,53),(0xa93bd198d12d186a20,29,40),(0x5f5a61ce220a27cd90,29,46),(0x7827d8d8ce85e224d0,29,47),(0x9996d25dc7c0423950,29,56),(0xddf7bc5f3f42773e40,31,35),(0x417df804c76901f80,31,43),(0x56864a6368576a8c0,31,44),(0x1228a40ad390737c3b0,32,47),(0xa73f8b271461886940,32,49),(0x7c2bf30c20c5168fe0,32,53),(0xa8915d8c892fdd6d50,33,45),(0x277aa1674bf21ffe80,33,47),(0x1d4bd67c253d529180,33,49),(0x51c73aeb4bfe61f60,35,38),(0x17f66e6de0f4fe9650,35,42),(0xfa22e40c4ad00009a0,36,46),(0xc61f7f6e83408f358,38,45),(0x4a5286f18403dfbf0,38,49),(0x9a2ec623e432d7cc,39,43),(0x4d6442bbf4f036c00,39,45),(0x3f2a9bd8798366640,39,47),(0x196a7f5cb26487acbb8,40,55),(0x1b103703f07faa6b1,42,43),(0x39615cb8be3aeacc,43,43),(0x95b749d1d0cccac0,43,44),(0x71ef049658d2889b5,43,50),(0x5af29680e24e0f0218,44,51),(0x10397577d4845c75e68,45,48),(0xd1ecf83ad1e5e786d8,47,50),(0x2551fee2914abaddd8,50,50),(0x1058c441263265f8968,53,57),(0x634062793af7f7d300,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1478 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1478

namespace W113Vega13.C04.N1479
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1479
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1479.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,134,0x110010001112,[.raw 2 0x35f7f57 10 0x12f012d012c06013002]⟩,⟨2,0x24df2,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,33827,0x1110010001112,[.raw 2 0x15f7f57 12 0x12f012d012c020c08013802]⟩,⟨2,78010,0x1110010201110,[.raw 2 0x15f7f57 10 0x1310222020c06013802]⟩,⟨2,95591,0x210010000111,[.raw 2 0x3df7fd5 12 0x12f020139012d022c012508]⟩,⟨2,0x1af37,0x1010110101120,[.raw 2 0x1dd775f 21 0x531052c142402190216041402100a0a1411013902]⟩,⟨2,48280,0x1000110121100,[.raw 2 0x1fd775f 23 0x5350531052f0f2c021902180417020f14110139020a04]⟩,⟨2,66454,0x1001101111002,[.raw 2 0x1f5d57f 8 0x128020c04012f02]⟩,⟨2,96731,0x1201101111000,[.raw 2 0x1f5d57f 12 0x139012d022c012508012f02]⟩,⟨2,42892,0x110210001110,[.raw 2 0x35f7f57 6 0x13302013002]⟩,⟨2,0x27eae,0x101001010021,[.raw 2 0x377ddfd 21 0x139020531052c142402190216041402100a0a1411]⟩,⟨2,16570,0x1000010121110,[.raw 2 0x1ff7757 27 0x193705333c31192f192d732c012b3c22021a18190c0d5a17013602]⟩,⟨2,96593,0x110101021100,[.raw 2 0x35ddf5f 25 0x1360131012c060a3705320a2f052c0a22021d061902161411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1479.length) := [(10380,0,0),(21637,0,1),(22207,0,2),(20919,0,3),(21190,0,4),(21611,0,5),(22154,0,6),(21253,0,7),(22049,0,8),(21839,0,9),(21856,0,10),(21148,0,11),(21187,0,12),(10563,1,1),(21464,1,2),(21452,1,3),(21860,1,4),(21616,1,5),(21636,1,6),(21606,1,7),(21524,1,8),(21737,1,9),(21618,1,10),(21558,1,11),(21710,1,12),(10632,2,2),(22026,2,3),(21990,2,4),(21553,2,5),(21014,2,6),(21796,2,7),(21077,2,8),(21381,2,9),(21271,2,10),(21814,2,11),(21946,2,12),(10533,3,3),(21317,3,4),(21569,3,5),(22147,3,6),(21346,3,7),(22044,3,8),(21787,3,9),(0x63c4fc,3,10),(21293,3,11),(21208,3,12),(0x1a935,3,39),(0x3cd099,3,47),(10679,4,4),(21432,4,5),(21774,4,6),(21363,4,7),(21814,4,8),(21503,4,9),(21636,4,10),(21379,4,11),(21229,4,12),(10829,5,5),(21511,5,6),(21671,5,7),(21445,5,8),(21608,5,9),(21528,5,10),(21555,5,11),(21677,5,12),(10558,6,6),(21789,6,7),(21285,6,8),(21285,6,9),(21331,6,10),(21941,6,11),(21831,6,12),(10738,7,7),(21688,7,8),(21729,7,9),(21677,7,10),(21423,7,11),(21510,7,12),(10739,8,8),(21313,8,9),(21452,8,10),(21886,8,11),(21666,8,12),(10738,9,9),(21387,9,10),(21661,9,11),(21769,9,12),(0x135a3c,9,49),(10738,10,10),(21811,10,11),(21666,10,12),(0x5b0cb,10,18),(0x78c87,10,24),(0x33a5f,10,39),(0x3365a6,10,40),(0x13c479,10,45),(0x16e675,10,46),(0x5a6c87,10,47),(0x88971,10,49),(0x4d33f,10,51),(0x361c9d,10,54),(0x386874,10,57),(10713,11,11),(21303,11,12),(10730,12,12),(72538,12,22),(0xb5c30,12,35),(0x2d346,12,43),(0x43a06,12,45),(1605,13,49),(5693,14,43),(30730,15,44),(0x24f2b,15,49),(0xa759d,16,44),(0x42842,17,44),(0x48058,18,35),(40927,20,36),(488,20,39),(0x7012c,20,49),(0x2276d,21,55),(30482,22,22),(11249,22,23),(76008,22,25),(0x54290,22,44),(0x71440,22,55),(0x2f9d4,23,35),(78333,24,35),(0x42f8a,28,44),(0x2571d,29,49),(48541,32,44),(0x6eb93,33,44),(0x3723f,34,49),(39163,35,39),(0x86d0a,35,50),(0x77783,35,51),(0x4f562,35,53),(0x8903e,35,54),(0x49aa2,35,55),(2035,36,39),(0xae00c,36,40),(0x309bf4,36,45),(0x1601b1,36,46),(48573,37,43),(15,38,43),(29994,38,49),(23173,39,40),(272,39,43),(0x60fd8,40,55),(59551,43,47),(21135,43,49),(12658,43,52),(56573,43,53),(16513,44,49),(0x2462f,44,50),(0xc62ab,44,51),(0xd7a92,44,57),(52468,45,47),(0x3f8e3,45,49),(0x965c8,47,47),(0x2163fb,47,49),(0x374ba,48,55),(0x7f2f6,49,50),(0xe5482,53,56),(0x18292d,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(79020,![0,1,-1,1,-4,3,-2,-4,3,1,0,4,-1]),(38342,![1,2,-2,0,-3,2,1,4,4,-3,-2,-4,-1]),(477,![40,4,-31,35,15,-2,-33,15,-24,-16,-18,21,20]),(547,![4,-20,-24,15,30,-27,19,-10,40,-22,13,19,-31])]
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
theorem conclusion : AffineWireTree.Solves t1479 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1479

namespace W113Vega13.C04.N1482
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1482
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1482.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x87943dcf0f60c563d68,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1370132012f06012802]⟩,⟨2,0x3ced71714225a077da2,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702013202]⟩,⟨2,0x24d0d2fa9cda85cc6a4,0x210110101100,[.raw 2 0x3dd775f 10 0x12e012d012c06013202]⟩,⟨2,0x347faa09e8efd6a15ec,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02052f052d0220021d02190218020d0a0f]⟩,⟨2,0x688b41a7698e8317f4,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x12c02642e01c82d032b042a0429192801fa230a1d141c1e1902ac15]⟩,⟨2,0x13c489a6769a25c0f1a,0x1200100110100,[.raw 2 0x1fdf5df 10 0x132012e012c06012d02]⟩,⟨2,0xa08bb01521d8b318ea8,0x1000100111200,[.raw 2 0x1fdf57f 31 0x12c0201fa3402932f02932d152b0b260a206e1c781b0a1a0a19780e06d217]⟩,⟨2,0x78b583fd43fd900e30e,0x110210001110,[.raw 2 0x35f7f57 6 0x13302013002]⟩,⟨2,0x1b788873e0ba0023692,0x110120001110,[.raw 2 0x35dff57 6 0x13302013402]⟩,⟨2,0x50a360487e9541cb646,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013702]⟩,⟨2,0x3490374a244f71ad77a,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x13202012e012d012c06]⟩,⟨2,0x5a28a1619a9feb30a88,0x101001010211,[.raw 2 0x377ddf5 15 0x1932192f012b19280126190b013702]⟩,⟨2,0x33569a118513574002c,0x1001001210011,[.raw 2 0x1f7ddf5 15 0x1935012b01291907012e012d012c06]⟩,⟨2,0x6ac8b66a125fb30680,0x1001010001112,[.raw 2 0x1f77f57 21 0x136021435052f0f2e1e240a230220061d020d1411]⟩,⟨2,0x29799ae0eed4feb7aa8,0x1001010001211,[.raw 2 0x1f77f75 21 0x136023230192f192e022b0129012628200a0d6411]⟩,⟨2,0x16f34abfa1d1c906f94,0x1001010101102,[.raw 2 0x1f7775f 25 0x1360135012e0605350531052f052c1e240a23081d020d1411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1482.length) := [(0x438166f620d5da76f0,13,13),(0x11925c0202c9bd58b3c2,13,53),(0x31320d94462933d0690,13,54),(0x19bc8f971ff5126cbd2,14,43),(0x744b4a236eb46b97048,14,47),(0x9e650d44a13e0c8f02,14,50),(0x216ef32d2745f26d942,14,54),(0x92d4a526138f72af616,15,44),(0x51ce8d6a59f8594f38,16,43),(0x59108eb8d8d57283564,16,46),(0x130fb1de2242d426dc52,16,47),(0x5874ccbf1af56be67ce,17,47),(0x173bfe8670ceec1a2ac6,17,53),(0x8fc3e42bcd028b316c8,18,18),(0x87347b0876d7532525c,18,32),(0x27bc6c71a0e29b4a944,18,43),(0x642bdbc224e7825acb4,18,53),(0x1c0297822ef4805518c,20,23),(0x1cf70992a2554427f10,20,55),(0x1cf70992a2554427f10,21,45),(0x5ddac4b633528f9bdc0,21,54),(0xd8ef01ca2f3c97a9a64,22,54),(0x37b4a6f42c0032dc8f8,23,29),(0x1aac3797aebbc09f69d6,23,45),(0x18393df76845eb4ebf4,24,25),(0x41ef805bc9cd35a9d38,24,29),(0x2a72072bc97380cf62,24,43),(0x24368e614c8f56e9ae4a,24,55),(0x315481c07dd529b7e0,25,38),(0x13e8f0414e787233b78,25,43),(0x76f23c49c3d6bcb8844,25,49),(0x21ed50707d76371e802,26,49),(0x453faac750ed75399e0,26,53),(0x78c64957ddc8ea0b150,27,29),(0x101aa24e893c63978954,28,36),(0x57ab9420f6f9a6665e0,29,29),(0x2f20e8226d0e5f2e56,29,38),(0x145ee830500a2339900,29,39),(0xa859ac8788f95a94c6,29,40),(0xb00d7d25d0b15552a48,31,35),(0x8ef4b099e10272af75c,31,45),(0x38013f87ae6c0f81a22,31,53),(0x9bf5537968dd6d145c,32,32),(0x14a1f6b9f82d46edfc6a,32,51),(0x6a3277c658fb8bad0b0,33,35),(0x19b4025720b52b07ad28,33,47),(0xa4a65df2316e42c774,34,39),(0x874d4d3bc51e650860,35,39),(0x9f00b3c4a964794bce,35,42),(0x21c0d74016a339f414,36,38),(0x14ba544e0730fd4aa96,36,39),(0x43c9679f15291775de6,36,43),(0x1918a7117d32382d286,38,44),(0x22da05cd27f951ad8e9,38,49),(0x19d4176afb97990341b,38,53),(0xec1a40ae6f6500185,39,39),(0x57dc67c734d00d5931,39,40),(0x386081df8d7fb6b454,39,43),(0x1d7b924db0639873503,39,45),(0xb5d399b1cb05afc66b,39,46),(0x2beae84eb63631cf731,39,47),(0xfb721313260f9d37e3,39,55),(0xb3417c7d1ed3aa92c8,40,41),(0x10ff5543446dc1a401c,41,45),(0x35d1e2cbb122e951045,41,46),(0x2e4c8357bcbba1423,41,49),(0x451f60bfb0c3a63e99b,41,53),(0x113f39e99c943a93eca,41,55),(0x5fd0405921c0e31a4,42,43),(0x46566de66a80abc2ce,42,45),(0x1b76cc941eecc67aa7f,42,53),(0x1791eeaff272e24e4,43,43),(0xa8e976c896a0dc3e40,43,44),(0x199f4244e3437a39577,43,46),(0x3011f2f252a64f97ad,43,54),(0x31ea0539191fafbefcca,50,50)]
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
theorem conclusion : AffineWireTree.Solves t1482 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1482

namespace W113Vega13.C04.N1483
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1483.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xe6bdb7d9491283b1634ef0,0x1010110101120,[.raw 2 0x1dd775f 21 0x531052c142402190216041402100a0a1411013702]⟩,⟨2,0xd20cecee9cb834ef0a6304,0x1000110121100,[.raw 2 0x1fd775f 23 0x531052f0a2c0a24021904180217020f14110137020a04]⟩,⟨2,0x7570968e358044c30fb2c0,0x110210001110,[.raw 2 0x35f7f57 6 0x13302013002]⟩,⟨2,0x894602d024921d3a717c70,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02052f052d0220021d02190218020d0a0f]⟩,⟨2,0x25fbedb7f84357d19b59a5c,0x1000100111200,[.raw 2 0x1fdf57f 33 0x12c02193701963401af2f01af2d0c2b07260a203c1c501b0a1a0a15460e04a619]⟩,⟨2,0x21ad5b10ce0fd72035724bc,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x96b91aa7afa1037a433f60,0x210010000111,[.raw 2 0x3df7fd5 12 0x12f020137012d022c012508]⟩,⟨2,0x30b0287aed3e9b84a23c9c,0x1010100121100,[.raw 2 0x1ddf75f 25 0x12c020a04143705330531052f052e021902180417020d1413]⟩,⟨2,0xb089d02035366a7711454,0x210010001111,[.raw 2 0x3df7f55 14 0x12f012d012c060137012c012506]⟩,⟨2,0x27e6bed57d4d2b6461d574c,0x101001010021,[.raw 2 0x377ddfd 21 0x137020531052c142402190216041402100a0a1411]⟩,⟨2,0xc6613554f6ca89650e41e4,0x210110101100,[.raw 2 0x3dd775f 10 0x12e012d012c06013202]⟩,⟨2,0x163d1a1bfc655e9008bb2d8,0x201001010011,[.raw 2 0x3f7ddf5 12 0x13702012f012d022c012508]⟩,⟨2,0x70a8da87a3937cb1038a28,0x100100110200,[.raw 2 0x37df5ff 16 0x137012e012c06013601310130020a08]⟩,⟨2,0xfecadb372d2efaa8e19b88,0x111001020011,[.raw 2 0x357dff5 23 0x137020a040531052f0a2c0a24021904180217020f1411]⟩,⟨2,0x681fc15a2cb7c53ded4b0,0x1001201110001,[.raw 2 0x1f7d5fd 6 0x13002013302]⟩,⟨2,0x2cc97e051ecc9cb07f0074,0x1010110201110,[.raw 2 0x1dd7f57 25 0x531052c142402190216041402100a0a141101370135012e06]⟩,⟨2,0x2d56396b0b8ba1f2c09628,0x100101110200,[.raw 2 0x37dd5ff 16 0x13701310130012e012c0a0136020a04]⟩,⟨2,0x707b66c949dd2147d76328,0x1001001211001,[.raw 2 0x1f7dd7d 23 0x135020a33192e012b01290a22041e021c021a02102d13]⟩,⟨2,0x88496bb3655abfe7977a68,0x1001021110001,[.raw 2 0x1f7d5fd 6 0x13402013302]⟩,⟨2,0x802d1a623c8522b82a0b04,0x1001102110001,[.raw 2 0x1f5f5fd 6 0x13002013102]⟩,⟨2,0x93466b9788269e1a732e38,0x1001010001211,[.raw 2 0x1f77f75 21 0x136023230192f192e022b0129012628200a0d6411]⟩,⟨2,0x2698c549fde0aedc30a600,0x110100021110,[.raw 2 0x35dff57 12 0x1370133012c020a08013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1483.length) := [(0x1e94fdd81c4be2ad2c22a8,10,38),(0x28194919cd8147b48ee290,10,39),(0x4d836a108366c8cbbdc9cc,12,43),(0x5ae193cee6d578df94530a0,13,53),(0x830e73c4aa726b96a22e28,16,18),(0xbad319d40b2caea185fc6,16,39),(0x57995a26a25876a16530bf8,16,44),(0x95040c157e13a31f8923b0c,16,47),(0x7eaed8a8c2a03a964e9d8ec,17,44),(0x14a74d46b2f5650f0050688,18,36),(0x2edaa105748b44d94431b48,18,49),(0x7aa38072c68e437c0f32944,18,53),(0x4a80bf3d03fa974aee91c8,20,20),(0x35f390a2d3c5f3ce2680a0,20,24),(0x2cd645b1ef279634e75a00,20,25),(0x8c0630ad0452b7d2e46da70,20,40),(0x3a5f3f7e1b6cb1b8909ac34,20,45),(0x2f9e3d2cfa9e479bb51f644,20,46),(0xb46d8ad09167477a5c94e,21,39),(0x5cf34081ca6a17090bf09c,21,45),(0x177adfa05e18164398fbc14,21,46),(0x737bd863c54f3cd55c25fa4,21,54),(0x4b5dd752f5659317de0d9a,22,39),(0x94c41b3d07309fc0448a9c,22,54),(0x59e1402142563380f5c498,23,23),(0x3dd6dcb35b978e8943e96a4,23,46),(0x1e62dfd2b875136c7b39358,23,49),(0x6e3b33a4b328399d68b0d0,25,29),(0x5ce1a7123248e1a29ae4f98,26,36),(0xa6145b91809f0e7f604eec,26,44),(0x2efe6c9c63dfbac8d9d9d60,26,53),(0x2a10201c58dc3580c0f0e48,27,53),(0x6f4c577417a841be96adb0,28,29),(0xde94c450d7b9d7d0a1fed8,28,32),(0xec5142e4008418afedf76f8,28,36),(0x2d8ff2afde9bd7ea4916568,29,29),(0x7b935ec1ac71c7b193389a,29,39),(0x294d0a046c7f99b29f8ec90,29,55),(0x6847abf00d0e446c39ccb40,30,36),(0x3fc86a585651b217ab4050,31,31),(0x36401637724d1d1e3f09f8,31,45),(0x3dbb189601bf61da269c98,32,32),(0x28c9d2f6eef237f78d726,32,39),(0x861560f05f34852cd07bdec,33,47),(0x582f67dd8d937c9985b728,33,49),(0x4123683aafe32b139c94b90,33,53),(0x7bab5c91707f44e4836642,35,39),(0xa6d91319ae7d3a46c2e120,36,38),(0x162342f4ab20e0c5a59af3c,36,39),(0x4e8cbc46f7751d07966198,36,42),(0x15f1805006f0079c10e3468,37,43),(0x5fc4cc87d308a9ebf63346,38,46),(0x905ce4d585ae8111be7206,38,49),(0x2b30ea90086a929bf20248,38,52),(0x91088145884e52a5d8c65e,38,53),(0x50cceeed7960f78e0b08f,39,39),(0x1edc2b1aaa46afb300191,39,43),(0x80515dc91ad410aae09d75,39,47),(0x69be78356d24282b6a892e,39,49),(0x6157331839dbbb86b68941,39,53),(0xf3245dd84f24910b6993c2,41,46),(0x168628139225b0df8f25346,41,53),(0x8110c8301096a127c03d8,42,47),(0x34bdfcf9c043a1f7199606,42,49),(0x3a2f04328535e52a9b3ba,43,43),(0x83dd95e697e2679b3f5bfa,43,44),(0x59b7b9da0f75385aa83b6e,43,47),(0x4a46bc9098e7b17bb96000,43,50),(0x4d1c1f655a0fab1470ed468,44,55),(0x2becbf6033dae0d03cc6c26,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1483 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1483

namespace W113Vega13.C04.N1485
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1485.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1db98d0b76d226559bbc,0x110010000112,[.raw 2 0x35f7fd7 21 0x12f0219371e351e30012b02210c170c140c125a11]⟩,⟨2,0xee4fa37e81250a4379a0,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x5a580699f8297fe6a32c,0x1110010000211,[.raw 2 0x15f7ff5 13 0x12f020c04012b192801261907]⟩,⟨2,0x28ec3fa2c010c7226728,0x110101001210,[.raw 2 0x35ddf77 29 0x1937012b012719074b3519344b3001962f022b0226322228180a0d7d13]⟩,⟨2,0xf977d2c0707625789428,0x110101021001,[.raw 2 0x35ddf7d 21 0x137020d2b0729012602ac230a1a78183c0d02c50f]⟩,⟨2,0xefb787517cba8cb38834,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x13202012e012d012c06]⟩,⟨2,0xf25caca1d7be9b7fde7c,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02052f052d0220021d02190218020d0a0f]⟩,⟨2,0x6ad2c81bd35c174266e4,0x1000100111200,[.raw 2 0x1fdf57f 31 0x12c0201fa3402932f02932d152b0b260a206e1c781b0a1a0a19780e06d217]⟩,⟨2,0xf4aa3092f6ebd97c744,0x111011000211,[.raw 2 0x3575ff5 31 0x1fa3402932f02932d152b0b260a206e1c781b0a1a0a19780e06d217012c02]⟩,⟨2,0x15ac07fe5fabdc8eb4d0,0x110210001110,[.raw 2 0x35f7f57 6 0x13302013002]⟩,⟨2,0x31e3dd9c234e59a74b58,0x110120001110,[.raw 2 0x35dff57 6 0x13302013402]⟩,⟨2,0x360904093a4f65efcf14,0x210110101100,[.raw 2 0x3dd775f 10 0x12e012d012c06013202]⟩,⟨2,0x1949a81eb413fc940f64,0x1001010120110,[.raw 2 0x1f777d7 21 0xd2b0729012602ac230a1a78183c0d02c50f013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1485.length) := [(0x12029a561c6e6d405e97e,12,43),(0x1319284524ebec73eda94,13,40),(0xa70d6fb9c6d3e522aac,13,48),(0x2ad435ae9206f6544d690,13,53),(0x55780b1436b4405f4e08,14,14),(0x17948278e481d81a85ac,15,44),(0x540d934c6dd1e383c728,16,22),(0x7b4a8c9fa7db5f0dec90,16,34),(0xf6ccab49f7788f6f891c,16,45),(0x91f3085a70df0db21c3c,16,47),(0xeca913223cf540a93114,17,44),(0x8b2ae55e8708d3546688,18,22),(0x42cdb8d95241e3b4f0c48,18,34),(0x27a828eca1ec003c4c4,18,38),(0x1e88b3bb6cde058900b0,18,43),(0xa168b40e111d02fe7a84,18,50),(0x1952a06e8f1aa914e2504,18,53),(0x1c7375b20a35238ce8340,20,23),(0x11396ee0daea9ec16d28,20,25),(0x198d71602f6727fba8868,20,45),(0x114b3f204f5509dadc778,20,47),(0x8b2c8f5f6378a05c204c,20,49),(0x103ea098ba1fb2189138,21,25),(0x300a160992e28b2c23b0,21,37),(0x266b1141274e6cdc2f31c,21,47),(0xb64283e9a4a2fae3a744,22,44),(0x2f289a421d4912a55cd8,22,55),(0xf6e679586cd141a5ec98,23,25),(0x178e751c3b08e9654578,23,43),(0xa15b0d22bdba61afe44c,23,49),(0x17adffced78890603810,24,24),(0xcf872ed8c8797dc13e0,24,43),(0xb2a8efe9cde7da5ee12c,24,50),(0x8e861ad10647e82bb31c,24,51),(0x453f742db3870df0e394,25,40),(0xb80f2cfc6ff0c10ae0c,25,43),(0x46901b93b43f9e7ec4cc,25,46),(0x12bb8862fa0f00d46030,26,44),(0x79bd8fc1e67a0ae2f24,28,39),(0x15965e98df9ed9f3810f8,28,51),(0x18da6df7a8bb1b1e3ee54,28,55),(0x77deefff99a691518fe8,29,29),(0x2ca2e03569fcb05bdd70,29,39),(0xfd1bb4fc7c380cb6a054,29,50),(0x1f24cf3bd7a7fc77450f0,30,46),(0x5913958876d7623b951c,31,49),(0x22ce069b2ec5aa6c366e4,31,54),(0x21d0d378672a60b4513f8,32,34),(0xf0077183a027a668604,32,45),(0x64efe9f7e2a5d58afd60,32,47),(0x6e538b34bb420c21682c,32,51),(0x575bf65c073dab3efa80,33,34),(0x1b7eb0e6c468cef450754,33,47),(0x5f81645875e6f1d639d6,34,43),(0x757a96f219a91e3c797c,36,38),(0x15428ca151eda8314562,36,43),(0x38eaad4e1f5a0959bb8,38,39),(0x4cf4e0403c3ef74beb1c,38,44),(0x1f88f7cdbfbec2b49a0c,38,53),(0xe83ac30f4baeac7250,38,55),(0x15eb34d70cdee64ea69a,39,40),(0xae06869c8e7a2bee3d4,39,43),(0x2449f3a0203d85f8f2de,39,45),(0x392292c766c67a271f2,39,46),(0x65af4d89d2fdd1efbee,39,47),(0xb9ec9f5784737c52f46,39,50),(0x1141efe2b7858336cc80,39,52),(0x1d6a005bb8bb79ebbbaa,39,53),(0x1433dcf2d182ce58a676,39,54),(0x123b0bd9e47d39e9075b4,40,49),(0x5e94f954ffc3516b6cbee,40,54),(0x233a0139567811ecb2c0,41,46),(0x13371f887374e215ac54,41,53),(0x8759ca9cefc1b87a93,42,43),(0x2dfa9db0c96cd42b6a66,42,53),(0x2410a552ca2baeaa7fc,43,43),(0x4496c376798f27d90f5e,43,44),(0x5f2df39b2131cf2a2b3f,43,47),(0x1d246576ba12ea1534e88,50,50)]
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
theorem conclusion : AffineWireTree.Solves t1485 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1485

namespace W113Vega13.C04.N1486
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1486
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1486.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2f50c894388b1b1f265e,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02052f052d0220021d02190218020d0a0f]⟩,⟨2,0x4e390e031515275f8676,0x1000100111200,[.raw 2 0x1fdf57f 31 0x12c0201fa3402932f02932d152b0b260a206e1c781b0a1a0a19780e06d217]⟩,⟨2,0x392a80707a17abef68b6,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x1bc6220a5209f1ac1c90,0x1110010000211,[.raw 2 0x15f7ff5 13 0x12f020c04012b192801261907]⟩,⟨2,0x28f0a468ce6b4b8d1c46,0x110210001110,[.raw 2 0x35f7f57 6 0x13302013002]⟩,⟨2,0xe43b28d4f18b0410718,0x110110200110,[.raw 2 0x35d7fd7 23 0xa33192e012b01290a22041e021c021a02102d13013502]⟩,⟨2,0x204c21cc43972bf5f108,0x1001010200110,[.raw 2 0x1f77fd7 25 0x137020a360a350a2f052d052c0a240221041c021702101415]⟩,⟨2,0x255428940856925199f2,0x1001010100120,[.raw 2 0x1f777df 33 0x1370237363735372f01e12d01e12c022b01dc2404212e1d02190210160d01af19]⟩,⟨2,0xf6f3a9cb33b4b9d3eda,0x1101111200,[.raw 2 0x3f5d57f 13 0x12b192801261907012f020c04]⟩,⟨2,0x112e5aaba891d91adc0,0x1001101111002,[.raw 2 0x1f5d57f 21 0xa350530052c021f021d0217021402121411012f02]⟩,⟨2,0xc021abf3e1223ed5b9c,0x111011200011,[.raw 2 0x3575ff5 32 0x19373236192f642e02932d042b062a032901c8233222321c3c19039019012c02]⟩,⟨2,0x4da500405f32c8f19d6,0x1101111002,[.raw 2 0x3f5d57f 8 0x12802012f020c04]⟩,⟨2,0x400325ae5a04821ea1b6,0x110101010021,[.raw 2 0x35dddfd 35 0x37363735372f322d322c022b01dc2404212e1d02190210160d01af190137012d012c06]⟩,⟨2,0x38e87117f2d169122b0e,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x13202012e012d012c06]⟩,⟨2,0x1bcf6a7869d41082c5a,0x110101210001,[.raw 2 0x35dddfd 27 0x3c361e351e303c2f192c01290a240a1f0c1c5a130137012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1486.length) := [(0x4bcb5bba09e96fac3dae,9,39),(0x17007aa46f51a0b88eff8,10,23),(0x287d61b24fa96968b70,10,38),(0x4162d07fff4855a5b86,12,38),(0x41287590eaa066df9916,12,43),(0xe19a834261e90b91eb8,14,50),(0xe68609e29513eeab72c8,14,53),(0x25ff584c3f1d56b9abd2,15,44),(0x6b661d0521aacca14834,15,53),(0x3f7ff85fc77b580be85e,16,44),(0xc48ec866c22368015e20,16,47),(0x7ee990ac02b82019d824,17,44),(0x54f46b02e15b1f6fe894,18,29),(0xa1777f39ebea2a80b4c,18,32),(0x2d6592f2173b8502b760,18,44),(0xecde7dda05fa223d255c,18,47),(0x17d4b3fb40a0b15ee6082,18,53),(0x17279ac6d399fc86588,18,54),(0x2c676448ac7053a4dc46,19,44),(0x4382ddd18329c03b1798,20,23),(0xcd5bd2693a1456dd900,20,37),(0x4b3d87cc8ec44639eb00,20,45),(0xc937d5953f7a5b3630e,20,46),(0x26106907a07ddc11f53e,20,49),(0x4df3ec868e7b314d9640,20,52),(0x111bead0278e7fe412b04,22,47),(0xb63437a2667a5a57378,22,55),(0x14c635a9894b5fd6deac,23,23),(0x2f5c6836e5f8cf27140,23,25),(0x101dd798c64ce5a662204,23,36),(0x955ef2b00e3390f660b2,23,45),(0xb65a003c16cb490267a,23,49),(0xbdc8604cf6646935a6d6,24,54),(0xfc79078a3f83a2be290,26,36),(0x274b6fcfb17d7c9fc6aa,26,44),(0x62fec4a41a063eeae880,26,53),(0xd6a15e13b455d7afff48,27,36),(0x2af4bff574be9ca72520,27,49),(0x36ebc86a3b6becd2eff4,28,36),(0x6ace31794295ecb62030,28,51),(0xd4b3a8a33567b69d9716,28,54),(0x2c2e29742d60456c0be0,29,29),(0x68c62059eeda62237bb4,29,37),(0x591c96e88933f5d81ba,29,39),(0x4f91042c21c470639158,29,50),(0x18b1ab3ba37f8c41f964,29,51),(0x4d508627f22047aff50,30,36),(0x1d286ed1873f4b552ac,30,44),(0x3fa7eeec126e215585b6,31,49),(0x174ff9ce8d01d162658a,31,51),(0x9ec742cfebf1a114c9e8,31,54),(0x1060d2de4b307a7250c0,33,36),(0xbdf0d5dbdbc8954409fe,33,47),(0x824022445ba06a731af6,33,51),(0x140266df000edbb98584,34,39),(0x904df2e7a1532876d74,35,39),(0x5050df52ae0f0598a7ca,36,38),(0x249664051539c1436dc0,36,43),(0x9e774b0bceff28ac67b,37,43),(0x163f32faf2733c9c7af,38,45),(0x38e58f11574f76e487d,38,49),(0xd30fef6185cda24d722,38,53),(0x15bf479d09c78083cbb,39,39),(0x10e7284c3e06217651d,39,43),(0x223cfbbb7b65121e4093,39,47),(0x1e4d7f6e4f1964c70f49,39,53),(0xefc68e306e6e902930,39,54),(0x3e554718ba12dd7ca1d,39,55),(0x18dfc29497e9e49985d,41,53),(0x1cb24edbb176fc79c061,42,47),(0x2ee9cb673fe3171fe11,42,49),(0x1054166a80bab0acced6,42,53),(0x78d5e1ce9d18a83ce58,42,54),(0x3d05378829f2b65f652,43,46),(0x3d7fd7794b069aca7b6,43,47),(0xcd0123c340c99c07169f,46,54)]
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
theorem conclusion : AffineWireTree.Solves t1486 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1486

namespace W113Vega13.C04.N1488
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1488.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2f87a37936f97d52371f8,0x1010110101120,[.raw 2 0x1dd775f 21 0x531052c142402190216041402100a0a1411013402]⟩,⟨2,0x45aaea341f23b84a4e1f2,0x111001020011,[.raw 2 0x357dff5 23 0x134020a040531052f0a2c0a24021904180217020f1411]⟩,⟨2,0x43da6f97bf8e2b9348a80,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x272812b8d268c82e092f8,0x101001010021,[.raw 2 0x377ddfd 21 0x134020531052c142402190216041402100a0a1411]⟩,⟨2,0x199b253798b4b1b9e02e4,0x110110200110,[.raw 2 0x35d7fd7 25 0x192f322e022b02293222141e0a1d0a180a107d130133020304]⟩,⟨2,0x1c8157656bc0a129aa856,0x1200100110100,[.raw 2 0x1fdf5df 10 0x132012e012c06012d02]⟩,⟨2,0x374aa2e75fa8c34fdf184,0x1000100111200,[.raw 2 0x1fdf57f 31 0x12c027d34323101c82f4b2d032b4b280826141c461b141a3215320e03f419]⟩,⟨2,0x94aa8fa8a0f5620bbfe2,0x200100110100,[.raw 2 0x3fdf5df 12 0x134012e012c06012d020c04]⟩,⟨2,0x9b88a093da62b4622ec,0x1010110201110,[.raw 2 0x1dd7f57 27 0x531052c142402190216041402100a0a141101340133012e020308]⟩,⟨2,0x28fa659e1d0304b16deaa,0x210010000111,[.raw 2 0x3df7fd5 12 0x12f020134012c0125020308]⟩,⟨2,0x4803933345efdb6c14f2,0x210010001111,[.raw 2 0x3df7f55 12 0x12f0203040134012c012506]⟩,⟨2,0x35af54ba97bbe804a49a,0x1010100121100,[.raw 2 0x1ddf75f 10 0x12c020a040134020704]⟩,⟨2,0x129f62f347d1da3e393fc,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x13302052f0a22041e021d021802100a030f0f]⟩,⟨2,0x15824aeb0f5d2e73f6b2c,0x1001001110002,[.raw 2 0x1f7d5ff 21 0x133020f2f0a24021f021d02180214021214030f11]⟩,⟨2,0x24a4c202d83820dc37528,0x201001010011,[.raw 2 0x3f7ddf5 12 0x13402012f012c0125020308]⟩,⟨2,0xb72345d6c4b06fd49154,0x1101111002,[.raw 2 0x3f5d57f 8 0x12802012f020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1488.length) := [(0x4c822bb304775fd3405fe,12,43),(0x2381089674e5d74311e,13,43),(0x8dd43fc6b4491b3b52b4,13,45),(0x1149ffbd3f78e1fe9fc3a,13,51),(0x11d7797a7f28bc2b69e08,14,14),(0x67a3b3cb709262e614b78,14,49),(0x593ccd653ae9e4bea405c,15,44),(0x10c5a668b62817c57b494,16,16),(0x296fad92a7db87dc00008,16,18),(0x190ef22eb8910321a3e24,16,28),(0x24fed3f056a490eccc7f8,16,32),(0x6d4a9df33044a0a0c54,16,34),(0x5741bce1aa63b83f48ea8,16,44),(0xb142f88f265c5613da544,16,47),(0xa6987273834442b5abd76,17,44),(0x4ee34b2312aa3b6fe65d4,18,49),(0xc728594033fc5dd0c82de,18,51),(0xd5479aeed5dd77ba5f654,19,44),(0x436c1aa4bd6ade67c8528,19,51),(0x7ecfbd87aac426958f0c,20,20),(0x472ceb72877110e46fcc4,20,23),(0x122d2c19d32e7c88a6028,20,27),(0x6f59935b07039879464f0,20,40),(0x3b5b8aea83374d846a84,20,43),(0xa8cf29ef022a0a1599232,20,45),(0x7e4c9e030bdbda21cd4e8,20,46),(0x1ee80fb2a801c08fd1250,21,24),(0x1b42f24d7082e7e5fbffa,21,45),(0x327cfce33f2544c27ef4,22,39),(0xb1f79431500335d9b00,23,23),(0x39436c4d528a877512c4,23,24),(0x25ab5ddf13f96f772b80c,23,31),(0xd350fcf03b6c14fdfb74,23,45),(0x10d30f93cc6dbf13e133c,24,31),(0x13ef238078ec1e1acf46,24,43),(0xe914477fc43336f01d7c,25,29),(0x9f875d6861aadac3d9c6e,26,51),(0x7e3b458043dfb88d3c95e,27,51),(0x5be2dd6529486c8b6f03c,28,29),(0x1c1f278a1a8396eca54764,28,36),(0xa77af157903f6fc0ee,28,39),(0x2c44372475791c4116c34,29,29),(0x142fc094e847ec8a82060,29,32),(0xce0f282409e5284645c4,29,39),(0x9d5daa54e74ffdb203e8,29,43),(0x368ebb2a3bcd5aebbd8f4,29,52),(0x3cfcad06d0b7bf52edbc0,30,44),(0x3b15a30591ddfb2990afa,32,46),(0xdcdcc29faadee1a586e66,33,45),(0xa84ed7836274ed08180be,33,47),(0x163f31544c63b7aa54a78,33,49),(0x2032f73b6f3e9d1697702,34,39),(0x17bed274dd46f397b0fa,35,39),(0x11597dce32fa0a6ee90f0,36,38),(0x1b3545409a73176a58ba0,36,39),(0x119b3601b84649f508170,36,42),(0x48b67a7a48a01a5add0d,37,43),(0x793d4cf140b1840d8fb6,38,40),(0x1050cbd1bb61e280089a2,38,49),(0x9a6684766808f6d7f4ed,38,51),(0x9e535296e2a4ced2116,39,39),(0x1c96efe386f3eb8ce695,39,43),(0xbae5f2c3b06f5463fbe3,39,45),(0x7c9ebc13e06d968dcbe5,39,47),(0x140602b9591f47752345a,39,51),(0x49dbeee7384b8c70b0fa,40,41),(0x94d07d4400ff81bad238,41,45),(0x1aae842139c477494c559,41,47),(0x13075327af654a5b08053,41,51),(0x268b3ba39c2ab8f59c0d,42,44),(0x937b669e23d6fbf87082,42,47),(0xa91a0f5b97173ef1c98d,42,49),(0x22ac54045e1a62d2c556,42,51),(0x3367ae279cb9344469,43,43),(0x1ae3b7265af3b5c42f48c,43,47),(0x1a11a35c9c012bbe39cda,44,46)]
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
theorem conclusion : AffineWireTree.Solves t1488 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1488

namespace W113Vega13.C04.N1489
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1489
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1489.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1fbdb6cf490eea05e5a6,0x110110001112,[.raw 2 0x35d7f57 21 0xf2f0a24021f021d02180214021214030f11013302]⟩,⟨2,0x8fcc269f2c02a27a061e,0x110112001110,[.raw 2 0x35d7f57 24 0x3c23104290b2702de2428216e1f461d6e1805d511013302]⟩,⟨2,0x2aa7193c8e55d0241842,0x2010110101100,[.raw 2 0x3dd775f 6 0x13402013202]⟩,⟨2,0x67010a96bec97dff1658,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c02323319314b2f322d032b0326141c281b0a1a0a19140e01c817]⟩,⟨2,0x1aed093a1fce16fc9078,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020531052f021d021c02190218020d0a0f]⟩,⟨2,0x13b0cc358bc6625b241c8,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0xe92f6980bc645f1a0472,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x12c0219337d2e01fa2d052b042a0629192801fa231e1c1e1902de15]⟩,⟨2,0xf336271fe99e1c22be5,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0x39de8756bbfe73ec742f,0x1000102110100,[.raw 2 0x1fdf5df 13 0x1933012b012632241909012d02]⟩,⟨2,0xc7ceed536a30689b278,0x111011001021,[.raw 2 0x3575f7d 11 0x12d02192c012b01291907]⟩,⟨2,0x25462bab08b3d060eaae,0x210110101100,[.raw 2 0x3dd775f 8 0x12e020304013202]⟩,⟨2,0x10a0c515b6a50bc0fea48,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013402]⟩,⟨2,0x29820b122fe028801b5e,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13202012e020304]⟩,⟨2,0xce3b579893912b6a9ec,0x1001100111200,[.raw 2 0x1f5f57f 27 0x12c020904323319311e2f192e012b0220161f0219020e0a0d5515]⟩,⟨2,0x137cecff4a8107195970,0x1201001011011,[.raw 2 0x1f7dd75 8 0x132020304012e02]⟩,⟨2,0x88fc827d08b07a604c4,0x1101001010012,[.raw 2 0x177ddf7 10 0x132020134012f012806]⟩,⟨2,0x76cfecc3d63496bc7b2,0x1001001110002,[.raw 2 0x1f7d5ff 21 0x133020f2f0a24021f021d02180214021214030f11]⟩,⟨2,0x1cc76732124aaae72046,0x1001001111002,[.raw 2 0x1f7d57f 21 0x1330203040a2f0a24011d011b0118011401120a0f]⟩,⟨2,0x43478ac9eb73958a0038,0x101001010211,[.raw 2 0x377ddf5 15 0x1932192f012b19280126190b013402]⟩,⟨2,0x30223dd9ac8933de6b4c,0x1001001211011,[.raw 2 0x1f7dd75 33 0x4a6331932192c0b2b01270a216e1d0a1c0182190a166e100da40304d819012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1489.length) := [(0x79b4543c75b2a1c10e07,13,45),(0x2a01cfa8a27518a76c90a,13,51),(0x21c54a833e1a850e803e,14,43),(0x9deb0d9077df8119b96e,14,50),(0xb60113c901e7ff33f16c,16,32),(0x620ed23cf600befad040,16,35),(0xabfab437180f3e3ac8a,16,43),(0xd89436c2052225449b7c,16,47),(0x182bec2a43cbea639904,16,51),(0x100ee84e585e48a78c6b2,17,44),(0xadf5a233b1538b5dbd6c,18,18),(0xe3cc7242a6a6824a862c,18,32),(0x243caa085baa608def3b0,18,35),(0x1cb1834e29292fce2c20,18,43),(0x1abf2a89fb54fc30b18b8,18,50),(0xe8d40e5d829f9e98bd92,19,51),(0x163c0ddd2fd53998819c,20,20),(0x1ec7cbceac2ae0cb91b0,20,22),(0x6c6ed936ac28a15ee71c,20,23),(0x2e005636f32da2e56748,20,45),(0xf8104bc0c9a9891ad260,20,52),(0x562428208f6ccd72240,21,45),(0x31c713d3db0693cb10ec,22,22),(0x176a6c69cc507e086854c,22,47),(0x3c40d1ddb85f711a7dda,22,52),(0x134df776a556502fa268,23,25),(0xb8eb51842cf52f63e54,23,43),(0x2f794a67736af645ea1e0,23,45),(0x139c90729799bfcbc340,24,25),(0xbc797789cc50cdfcd498,24,29),(0xc088c65f9b7355e488f0,24,49),(0x133fe88d5198afdb94c4e,24,51),(0x66fe8ed871d55c3b3eafc,24,52),(0x1566e8d557908538c14,25,43),(0x561d25c7567328e68a50,27,29),(0x1fb7df9eff433779dabd,27,45),(0x958eefa08f60be016ef0,28,29),(0x36563b7a1c3ffe6abe710,28,36),(0xd848d6e7a157b31fcac,29,30),(0x1509d8b0cd0765fb6ef4,29,38),(0x1831f284da423810765e,29,39),(0x1b78a2151696529e86fae,29,40),(0x893484715d68d0e26d10,29,46),(0xda12bda4f8830ee6b458,32,46),(0x246c169bb0d4e6a9571e0,33,45),(0x38da8c947dac3ac915768,33,47),(0x3d03d345174ce56f6100,34,39),(0x3874f010c919d214e980,36,39),(0x4ab5eb796463f081a268,36,43),(0x1f04ef853c86a6d336d,37,43),(0x161b10dd1a720037106,38,43),(0x26adaa378eeb72d27948,38,45),(0x2a7308d739dd0af98b2c,38,49),(0x62ee95cb8f7e5bb627,39,39),(0x18a21bd598aaeeb670af,39,40),(0x630e955c94b12bca6c0,39,43),(0x65efbeaf7643dd273791,39,45),(0x478344a70015f76a0fa4,39,47),(0x5592843a04fac8ee40f8,39,51),(0x3f911c90af2a700ff740,40,41),(0x1033a38477c1fc412d18,41,45),(0x95c6adade248d727212,41,46),(0x1e52c1a4ff28bd934de4,41,47),(0x972706265342c81d4b3,41,49),(0x45876482dcc42e59de35,41,51),(0x135b850c4214f060c0b0,41,52),(0x28b9b2b25a9daaf6258,42,43),(0x18e99ec03327626070a2,42,47),(0x10ba20ab3328dca0e014,42,52),(0x130280ed4e68f5db1c69,43,46),(0x4031d419141d14541fce,43,50),(0x12065c2aecd9017b8971f,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t1489 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1489

namespace W113Vega13.C04.N1492
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1492
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1492.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3136ccd8d5d8c00f503f8,0x111001020011,[.raw 2 0x357dff5 10 0x132020a04012c020704]⟩,⟨2,0xeafba928300c78b2058a,0x101001020011,[.raw 2 0x377dff5 10 0x13202012c020a020706]⟩,⟨2,0x42b7a1d5a9942bdbce4d0,0x201001010011,[.raw 2 0x3f7ddf5 12 0x13202012e012d012c020c08]⟩,⟨2,0x9d74b9357682da7a9930,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x132020c04012e012d012c06]⟩,⟨2,0xd2a06f7eb990b7de86aa,0x200100110100,[.raw 2 0x3fdf5df 12 0x132012e012c06012d020c04]⟩,⟨2,0x2e0f2f7c4a6d985a4ef5a,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c0232334b32642f4b2d012b19280626321b141a1e150a0e02ac17]⟩,⟨2,0xe76e3958567c7a8332b0,0x210110101100,[.raw 2 0x3dd775f 12 0x12e012d012c060132020c04]⟩,⟨2,0x256c5e5e6e296357b4c6c,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0xb0e23a3718d3743a322e,0x110211001110,[.raw 2 0x35f5f57 13 0x192d012b012632241909013102]⟩,⟨2,0x13845a7276d20b0e7e8a8,0x110010001112,[.raw 2 0x35f7f57 10 0x12f012d012c06013002]⟩,⟨2,0xe89c5600ecc1ddfbd73c,0x110001000211,[.raw 2 0x35fdff5 24 0x13302012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xd2432a7507905d5f13e2,0x110001000112,[.raw 2 0x35fdfd7 23 0x133020a31052f0f2d0a2c0a240a2204180417020d1413]⟩,⟨2,0x367c9b482119e0126d1a,0x110001001112,[.raw 2 0x35fdf57 27 0x133012d012c060f31052f052e052d0a24021904180217020d1413]⟩,⟨2,0x4fe0fea0e5659d3843f8,0x1001101110002,[.raw 2 0x1f5d5ff 10 0x13002012f012d012c06]⟩,⟨2,0x32d17e9ea2006cd45208,0x1001101111002,[.raw 2 0x1f5d57f 8 0x128020c04012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1492.length) := [(0x127002efcd9d00a5e2dee,3,41),(0xd44e200bbd45abada10e,3,42),(0x11e357ec426749ff3c556,10,38),(0x1bdf529ce90f3d20f9b60,12,14),(0x308e12c4449ec6478cd6c,12,18),(0xaf7fe6c8b9eed0be85e28,13,51),(0x585cbc3ef62b8d533536,14,44),(0x70decaf9f21ff26d6bc70,15,36),(0xaaf47fbf5bc0943ea2c56,15,44),(0x642e681a4c33338144e0,16,23),(0x46d7fa297af684e0d19d4,16,35),(0x4a7080d253303f2b9320,16,44),(0xb327cba018bad1d309b86,16,51),(0x326953a12d79701df3df8,18,35),(0x6073f617f08e5b514f96c,18,36),(0x10d1751778ec635e63f192,18,44),(0x33d53441d33a5e276ed4,18,45),(0x3e5b51a79d5f83d2a7914,19,45),(0x3af6ed2c93d0237aa747a,19,51),(0x271578e5e087b6be29a90,20,23),(0x9198ce568b820c4e82c0,20,25),(0x45083830fde92fab384,20,38),(0x1444a705b30670e5bc06,20,39),(0xeda06e746d54eb33846,20,40),(0x1ced3057aecafc145fd86,20,45),(0xda62358aa3db80710ca8,21,45),(0x112bc25a4b3e03339946c,21,47),(0x839cfdced0a6c95fcf0c,22,31),(0x68376c90604eec7f46d22,22,47),(0xd31bbb3ac795bf4b4fe0,22,51),(0x1ff083ad89c93d70aec94,23,25),(0xf6711ef6aab997f8e868,23,36),(0x280d74548d2f833a675f2,23,45),(0x439547acf7f633efe261a,23,47),(0x25c9faa3f8b4d68595e6,24,43),(0x1f67c219d1f7a110cc492,25,37),(0x3489ea974a7ad81f900e,25,38),(0x4d5cee59d25d28c98f52,25,39),(0xce0bb4f7b736630756624,25,49),(0xa63ca59eda4d6fd04c628,28,35),(0x82488c79e8a92aa67d74c,28,36),(0x2f12c13f246f8a0b01804,28,45),(0xd764d167fb11b85d9bbc,29,29),(0xd17390feea0b557a7fb8,29,35),(0x5c5b91f48bfdc26550a6,29,39),(0x55f50028668b905c928ae,29,40),(0x1022dd8595b3e268f38656,29,49),(0x3950bf035a4bce4b06aca,29,51),(0x41a74c3c15fda1c3ca2bc,30,36),(0x1b622622a20c3e03bbee4,30,46),(0x2a59eb49dfad51f2815c6,32,46),(0x1a0bf307f2ce3b0b9bfa,32,49),(0xbe7492f28c139bfb624ae,33,45),(0x4b40374ebb3e139935446,33,51),(0x1931faed85a925f8da86,35,41),(0xe816746e79a79f4c476a,35,42),(0x9e0ffa1e8f084dc27120,36,38),(0xb12a56b62f71ef600738,36,41),(0xbf6eaaea19ca087ae1a8,36,42),(0x21fd02de7f0c54aaa78f02,36,46),(0x8a0512c75ad53fb77e,39,39),(0x231b17a747acf83ac520,39,40),(0x19ba750f2773c98c81a6,39,43),(0xfe1e33f6509a59666265,39,45),(0xb19ec76ee01547b699d2,39,49),(0xa575ea6e7fbc08cc629,39,50),(0x72bf6e9d9cb6dee1ca83,41,45),(0x57899631e46380f3acca,41,51),(0x1b8b1fd9d47705652543,42,45),(0x50badcbf1bf9db9b5693,42,51),(0x2368b5c4af1f52e67d9,43,43),(0x4fb656741824ecbcdfc8,43,47),(0x116a67d2e2c8b30beb2d8,43,49),(0x110dfa61cdc37613bc23d,43,51),(0xf7471def7a74ce20c88a5,44,47),(0x336582bfd09cc9f6efa2a,46,46)]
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
theorem conclusion : AffineWireTree.Solves t1492 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1492

namespace W113Vega13.C04.N1494
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1494
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1494.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x781a2f16cb22a27ed7cd32,0x210010000111,[.raw 2 0x3df7fd5 12 0x12f020132012c0125020308]⟩,⟨2,0x161f2b8d098992aef34bae,0x110020000111,[.raw 2 0x35fffd5 8 0x12f020133020604]⟩,⟨2,0xb96ed3efb73a87dcde08e,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020130020304]⟩,⟨2,0x97a485a7031aa57bba2e42,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x2c32ed51b7d03552109e12,0x1001121111000,[.raw 2 0x1f5d57f 8 0x133020604012f02]⟩,⟨2,0x67353b02f672c4ca69d25a,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02052f052d0220021d02190218020d0a0f]⟩,⟨2,0xbd32373c0d903e6793fda4,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c027d3201c82f7d2d032b4b2808261420461b141a3215320e03f417]⟩,⟨2,0x3257eb1ac0a0db209e5376,0x200100110100,[.raw 2 0x3fdf5df 12 0x132012e012c06012d020c04]⟩,⟨2,0x2d39aff83e2044f2ea9c42,0x210010001111,[.raw 2 0x3df7f55 12 0x12f0203040132012c012506]⟩,⟨2,0x664527344347fa3a0a7910,0x1001101111002,[.raw 2 0x1f5d57f 8 0x130020304012f02]⟩,⟨2,0x26c1e60fb36bf320627558,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040132020a04]⟩,⟨2,0x7d8dd67daf2b7a3e3b7ad4,0x1010010201110,[.raw 2 0x1df7f57 21 0x134020a3205310a2e05280220021b021904121411]⟩,⟨2,0x84e4636501c3a473ceb3a,0x1001200110001,[.raw 2 0x1f7f5fd 13 0x13102192d012b012632241909]⟩,⟨2,0xcde0dd9786edab15f89342,0x101001010021,[.raw 2 0x377ddfd 17 0x132021e34192c01290a240a1f0c143c0d]⟩,⟨2,0x4cd7c3ae3b86a8dd8fc2ec,0x1010010101120,[.raw 2 0x1df775f 25 0x1340219333732012b3224021f0c1d0a1b021802130a125515]⟩,⟨2,0x2bf925bee1d9e2efa6cc22,0x1010100121100,[.raw 2 0x1ddf75f 10 0x12c020a040132020704]⟩,⟨2,0x301dab2a31bd172314456e,0x110021000111,[.raw 2 0x35fdfd5 8 0x12f020604013302]⟩,⟨2,0xa68c15841215079c2aa84,0x111001020011,[.raw 2 0x357dff5 10 0x132020a04012c020704]⟩,⟨2,0x9eea29cb2e5bdbd328098,0x110001020111,[.raw 2 0x35fdfd5 14 0x132012f012c020a02060a013302]⟩,⟨2,0x2ef168d9011cdaf3266b2,0x201001010011,[.raw 2 0x3f7ddf5 12 0x13202012f012c0125020308]⟩,⟨2,0x1d3f526b642ab08c825510,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x132020c04012e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1494.length) := [(0x2ffaf8aeb0ed470f549c3e,10,38),(0x65b30c335b0e79c2b6113e6,10,51),(0x7d07720c8abf569c1b9a244,12,50),(0x254d681bda23529708443a0,13,50),(0x1c690b80c6dfb7d9f9c330,14,14),(0x10688ad3d0cc6b4f932c7f0,14,35),(0x182e7f98c280e31846b142,14,39),(0x179399e3ff81b5fbed1e20,14,50),(0x5f90de9547f24d73f6b2a6,15,44),(0xc5987fd1c920d00ea63a4c,15,52),(0x119f01a640d15ac5b76f58,16,32),(0x2e49c43faab64d1ea8c2cae,17,44),(0x4b033ef01c228042584aac,18,18),(0x4f896392b9b5a1d4b8f6730,18,35),(0x15b8840cc9c8153f0e6ec6e,18,44),(0x134345992f8d0ad7966b4b2,18,47),(0x829d1ce37b887c21439128,18,50),(0x1ac44110b30d062b544bc0,20,36),(0xadb07a75c6b3000ae871a,20,52),(0x4bb5f3f8f1be13df34d744,21,24),(0x38e4049e9df3fd9dcb5d8,21,39),(0x1059f71703de265dd92ba40,21,45),(0x34b5e5d37f498eebec66ca,21,51),(0x261551e510e876341868,22,39),(0x206a2ab4bb6d0e51d9c8fde,22,52),(0xb0e2aad53d9a9ce4490490,23,23),(0xe6c01795405eaad21d2b6,23,46),(0x60b6e58b1aaab848ca1d4c,24,36),(0xef600023f2c5bd3f42562a,24,52),(0x1044456bf15615893cce40,25,25),(0x78c87fb17a86d4450f0cc,25,29),(0xc8e6560973baa63d4d915a,25,49),(0x1a75abd11961e31ff448448,26,36),(0x8da8f1fcc2068ea6f93846,26,44),(0xe7562eedcaea91036f7ca6,26,52),(0x1ebebbf54575f86ad0f670c,28,36),(0x4051aa581551bd8f21c6b6,28,44),(0x6d12a1a3acb4c3f3c2b824,29,32),(0x3362d01880358a7f738b0ea,29,40),(0xc49501e63a7e4ea5201644,29,45),(0x3ab4ed9bf71bc18c82d0a,29,50),(0x334875ef83c33629735f500,30,36),(0x2f4e860c2b32ecfe27ac,31,31),(0x5161efb3fa41c1b5876f18,31,36),(0x3f870fb5266252b9eb3f0,31,47),(0x29a4b208009acbef5eeeb0,32,32),(0x5d21918b8cb3dd51e8890,32,39),(0x3c8fbef7089836897b32b0,32,45),(0xe4cf6872e61594444448e6,33,45),(0xd9073f0cc8ca15a527c020,33,52),(0x1aed1b10415fe1d538e9e8,35,39),(0xf55b654802d5ace02e144,36,43),(0x1dd9419ec4140a3b9eb8e2d,37,40),(0x609ebbff57415e8eb3417a,37,43),(0x523cccff093ea53997343,38,40),(0xa4bb806ca035fe389dc88,38,52),(0xa8bbb9e65134b1eb5a6d,39,39),(0x3d70687a50e3fea98d6743,39,40),(0xed0f1568b7075fc76e40f,39,47),(0x265ad4e04efcd24781624d6,40,46),(0x52e191d200e7a8292458fc2,40,51),(0x133742a2eaa353db9bbb48,42,47),(0x2d73da973c97ca22ee8e0,43,43),(0x55998189050526726aa8,43,44),(0x1be01f63ab2e94fd60401,43,46),(0x11b671a307dbf62140f506,43,48),(0x579d3d820b18172bfcaed,43,49),(0x5c45db6622288865e602c80,44,50),(0xa5494d759bbdbd6e4a75a9,45,48),(0x10f8a2afd4d5dd8091737e9,46,46),(0x12443de47e9f67229cc089d,49,50)]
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
theorem conclusion : AffineWireTree.Solves t1494 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1494

namespace W113Vega13.C04.N1496
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1496.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,60500,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02052f052d0220021d02190218020d0a0f]⟩,⟨2,46696,0x1010110121100,[.raw 2 0x1dd775f 10 0x12c020a020706013202]⟩,⟨2,70920,0x200100110100,[.raw 2 0x3fdf5df 12 0x132012e012c06012d020c04]⟩,⟨2,48415,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,78276,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040132020a04]⟩,⟨2,1034,0x1210110101100,[.raw 2 0x1dd775f 31 0x1e135323301fa2f02270826642432234617321003f40c320303a917013202]⟩,⟨2,62269,0x110020000111,[.raw 2 0x35fffd5 8 0x12f020133020604]⟩,⟨2,2938,0x101001020011,[.raw 2 0x377dff5 10 0x13202012c020a020706]⟩,⟨2,5702,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x132020c040135020704]⟩,⟨2,89474,0x1001101111002,[.raw 2 0x1f5d57f 8 0x130020304012f02]⟩,⟨2,0x1fdd7,0x110100201100,[.raw 2 0x35dff5f 24 0x1350203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,88329,0x210100101100,[.raw 2 0x3ddf75f 10 0x135020132020c020706]⟩,⟨2,53779,0x1001101110002,[.raw 2 0x1f5d5ff 8 0x13002012f020304]⟩,⟨2,94052,0x111001020011,[.raw 2 0x357dff5 10 0x132020a04012c020704]⟩,⟨2,28651,0x1001200110001,[.raw 2 0x1f7f5fd 13 0x13102192d012b012632241909]⟩,⟨2,0x21cd0,0x110021000111,[.raw 2 0x35fdfd5 8 0x12f020604013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1496.length) := [(6684,0,0),(14485,0,1),(14242,0,2),(13391,0,3),(13179,0,4),(13227,0,5),(13281,0,6),(13272,0,7),(13251,0,8),(13292,0,9),(13466,0,10),(13633,0,11),(13532,0,12),(6881,1,1),(13553,1,2),(13030,1,3),(14294,1,4),(13396,1,5),(13638,1,6),(12807,1,7),(13450,1,8),(13577,1,9),(13232,1,10),(13254,1,11),(13207,1,12),(6929,2,2),(13081,2,3),(13859,2,4),(13299,2,5),(13195,2,6),(13698,2,7),(13235,2,8),(13354,2,9),(13309,2,10),(13469,2,11),(13711,2,12),(6966,3,3),(13528,3,4),(13864,3,5),(13800,3,6),(13839,3,7),(13842,3,8),(13771,3,9),(13827,3,10),(13768,3,11),(13772,3,12),(54692,3,25),(0x918ce,3,29),(15139,3,47),(0x1b4e8,3,50),(92555,3,51),(6653,4,4),(13548,4,5),(13722,4,6),(13163,4,7),(13614,4,8),(13649,4,9),(13602,4,10),(13442,4,11),(13240,4,12),(6962,5,5),(13920,5,6),(13513,5,7),(13935,5,8),(13796,5,9),(13703,5,10),(13508,5,11),(13416,5,12),(7101,6,6),(13021,6,7),(14012,6,8),(13947,6,9),(13694,6,10),(13408,6,11),(13080,6,12),(7547,7,7),(13389,7,8),(13322,7,9),(13720,7,10),(13731,7,11),(14222,7,12),(6975,8,8),(13870,8,9),(13740,8,10),(13486,8,11),(13302,8,12),(6901,9,9),(13654,9,10),(13445,9,11),(13288,9,12),(0x81392,9,53),(6853,10,10),(13683,10,11),(13619,10,12),(0x2ff08,10,14),(0x272e3,10,22),(23025,10,23),(48460,10,39),(0x144db2,10,47),(6979,11,11),(13964,11,12),(7167,12,12),(0xb31af,12,32),(52670,12,43),(0x2025c,12,51),(0x28f92,13,44),(0x66971,13,45),(6387,14,43),(8890,15,44),(0x31897,17,53),(14285,18,43),(0x1c3cb,18,45),(4736,19,43),(13283,20,40),(0x24298,20,44),(0x2ee9b,21,51),(44416,21,53),(0x28e3f,22,45),(0x62114,22,51),(15441,23,39),(257,24,39),(0x4ac95,24,44),(13288,24,53),(0x5d9a6,25,40),(14612,25,43),(0x5a096,25,45),(0x95e16,25,49),(0x52060,25,52),(0xadf55,26,44),(0x1b403,27,53),(0x87144,28,53),(0x25d07,29,29),(0x5c7c1,29,44),(79426,29,53),(5008,30,43),(0xf4eec,32,36),(7887,32,39),(0x1faf6,32,44),(0x6effb,33,45),(0x8d198,34,44),(0xa057a,34,53),(0xddf39,35,36),(30456,35,39),(28896,35,43),(0x136cc1,36,36),(0x224c05,36,40),(8510,36,43),(0xba5a1,36,47),(0x45e8e,36,50),(0x10cd6b,36,51),(22991,39,40),(3570,39,43),(35710,39,47),(4147,39,51),(0xdf3b5,40,51),(60,42,43),(44,43,43),(21975,43,46),(30455,43,47),(0x60a37,44,45),(0x71442,44,46),(0x343a5,45,49),(86246,46,53),(0x95da9,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1600,![26,6,-5,0,2,-9,-7,-40,-11,-10,0,28,26]),(1644,![1,-14,13,0,-16,-12,-27,40,-16,-15,0,13,29])]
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
theorem conclusion : AffineWireTree.Solves t1496 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1496

namespace W113Vega13.C04.N1498
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1498
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1498.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x23139,0x101001020011,[.raw 2 0x377dff5 10 0x13202012c020a020706]⟩,⟨2,9587,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1360133012f06012802]⟩,⟨2,0x23b61,0x111001020011,[.raw 2 0x357dff5 10 0x132020a04012c020704]⟩,⟨2,15020,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040132020a04]⟩,⟨2,37461,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x1360133013206012e012d012c06]⟩,⟨2,0x2e59d,0x110020000111,[.raw 2 0x35fffd5 8 0x12f020133020604]⟩,⟨2,0x29fd0,0x110010000112,[.raw 2 0x35f7fd7 10 0x12f020130012d012c06]⟩,⟨2,0x186a2,0x100100121100,[.raw 2 0x37df75f 14 0x132012e012d022c080135020a04]⟩,⟨2,49804,0x110100121100,[.raw 2 0x35df75f 14 0x132012e012d022c020a0a013502]⟩,⟨2,3254,0x1001101110002,[.raw 2 0x1f5d5ff 10 0x13002012f012d012c06]⟩,⟨2,47683,0x1001101111002,[.raw 2 0x1f5d57f 10 0x130012d012c06012f02]⟩,⟨2,7415,0x1001121111000,[.raw 2 0x1f5d57f 8 0x133020604012f02]⟩,⟨2,29882,0x1010110121100,[.raw 2 0x1dd775f 10 0x12c020a020706013202]⟩,⟨2,33664,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13502012e012d012c06]⟩,⟨2,14445,0x1201001011011,[.raw 2 0x1f7dd75 14 0x13601330132012d012c0a012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1498.length) := [(2661,0,0),(4713,0,1),(5277,0,2),(5314,0,3),(5576,0,4),(5615,0,5),(6174,0,6),(6129,0,7),(5614,0,8),(5534,0,9),(5491,0,10),(5027,0,11),(5366,0,12),(3137,1,1),(5654,1,2),(5056,1,3),(4439,1,4),(5982,1,5),(6815,1,6),(6450,1,7),(5588,1,8),(5752,1,9),(5596,1,10),(4218,1,11),(6011,1,12),(0x49745,1,45),(2815,2,2),(5842,2,3),(4961,2,4),(5214,2,5),(4537,2,6),(4696,2,7),(5348,2,8),(5436,2,9),(5604,2,10),(6620,2,11),(5409,2,12),(2697,3,3),(5486,3,4),(5248,3,5),(5277,3,6),(5584,3,7),(5321,3,8),(5322,3,9),(5382,3,10),(5570,3,11),(5068,3,12),(0x6c441,3,30),(0x9bc88,3,31),(0x675c5,3,46),(0x11937c,3,47),(0x320a0d,3,54),(2889,4,4),(5521,4,5),(5798,4,6),(5821,4,7),(5609,4,8),(5533,4,9),(5545,4,10),(5485,4,11),(5326,4,12),(2777,5,5),(5606,5,6),(5378,5,7),(5405,5,8),(5418,5,9),(5310,5,10),(4833,5,11),(5710,5,12),(2571,6,6),(4517,6,7),(5382,6,8),(5403,6,9),(5183,6,10),(4819,6,11),(6202,6,12),(2062,7,7),(5350,7,8),(5330,7,9),(5252,7,10),(5654,7,11),(5951,7,12),(0x867e7,7,44),(2690,8,8),(5386,8,9),(5329,8,10),(5201,8,11),(5442,8,12),(2684,9,9),(5315,9,10),(5124,9,11),(5449,9,12),(2649,10,10),(5398,10,11),(5329,10,12),(21116,10,29),(66325,10,38),(36870,10,39),(0x3230cf,10,40),(0x1e5357,10,46),(0x180d81,10,51),(0x83af5,10,52),(3206,11,11),(4267,11,12),(2917,12,12),(9786,14,43),(0x2ee1f,16,54),(6551,17,43),(0x2e79d,17,44),(4971,18,43),(0x25c21,20,45),(1976,21,43),(67356,21,45),(16927,22,22),(88953,22,35),(0x42b73,22,36),(2654,22,39),(95,22,43),(11602,23,36),(0x1ebf9,23,45),(6413,24,43),(0x66f07,25,45),(4092,27,36),(0x60947,28,36),(62138,28,45),(34081,29,29),(0x20806,29,40),(0x9df59,29,45),(0x11ea41,29,54),(0x6c5a3,31,35),(0x4d35d,31,44),(22716,32,32),(0x2b3d0,32,44),(0x59f42,32,47),(0x36c92,32,54),(0x18bc4,33,45),(0x138bc4,35,40),(0x32051,35,44),(0x142528,35,49),(0xa9dd0,35,52),(0x28b9ab,35,54),(8806,36,38),(0x1232d3,36,40),(71659,36,42),(0xd5354,36,47),(0x2e4d79,36,52),(13783,37,43),(55144,39,40),(2773,39,43),(36965,39,47),(29504,39,54),(0xdf9eb,40,50),(0x21773c,40,51),(39717,43,46),(11827,43,49),(53587,43,50),(0x26161,44,46),(85302,44,47),(0x3bded,44,52),(0xbfbdd,47,47),(0x113a3d,47,54),(0x9ed2c,49,53),(0x70983,50,54),(0xf0481,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1505,![21,23,-25,8,11,-2,-29,-40,-1,-1,-3,16,14]),(1110,![6,32,-22,-10,-2,16,26,6,5,6,-2,-40,27]),(3085,![2,-7,6,5,-11,-6,-3,12,-14,-15,11,10,40])]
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
theorem conclusion : AffineWireTree.Solves t1498 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1498

namespace W113Vega13.C04.N1499
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1499
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1499.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x431dc29,0x1010110121100,[.raw 2 0x1dd775f 29 0x19362835192f3c2c0226502414230220041f0c16060f780a5a19013202]⟩,⟨2,0x95f0eab,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x382b521,0x1001101110002,[.raw 2 0x1f5d5ff 10 0x13002012f012d012c06]⟩,⟨2,0x8942784,0x1001101111002,[.raw 2 0x1f5d57f 10 0x130012d012c06012f02]⟩,⟨2,0xafa1bc,0x1001101111200,[.raw 2 0x1f5d57f 29 0x3235193201962c012b6428032703260a200a1d0a161e0e019617012f02]⟩,⟨2,0x8ef2ee6,0x110020000111,[.raw 2 0x35fffd5 8 0x12f020133020604]⟩,⟨2,0xaaf98c8,0x100100121100,[.raw 2 0x37df75f 14 0x132012e012d022c080135020a04]⟩,⟨2,0x2695e41,0x110100121100,[.raw 2 0x35df75f 14 0x132012e012d022c020a0a013502]⟩,⟨2,0x73b52c2,0x101001020011,[.raw 2 0x377dff5 29 0x1320219362835192f3c2c0226502414230220041f0c16060f780a5a19]⟩,⟨2,0x1a4dde2,0x1000110121100,[.raw 2 0x1fd775f 33 0x323632357d2f192d01e12c0127042632240a1f141914170a1001c8190132020a04]⟩,⟨2,0xee4291,0x1001200110001,[.raw 2 0x1f7f5fd 13 0x13102192d012b012632241909]⟩,⟨2,0x16cc7a8,0x111001020011,[.raw 2 0x357dff5 33 0x132020a04323632357d2f192d01e12c0127042632240a1f141914170a1001c819]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1499.length) := [(0x1ae7b,0,0),(0x35d0e,0,1),(0x35b26,0,2),(0x35e41,0,3),(0x35ded,0,4),(0x35c3e,0,5),(0x35df6,0,6),(0x35b5a,0,7),(0x3601c,0,8),(0x35d12,0,9),(0x35de9,0,10),(0x35f51,0,11),(0x35d44,0,12),(0x1abd7,1,1),(0x35910,1,2),(0x35e7d,1,3),(0x35fb5,1,4),(0x35d2e,1,5),(0x35e9e,1,6),(0x35dc0,1,7),(0x36060,1,8),(0x35d8c,1,9),(0x35e72,1,10),(0x36005,1,11),(0x35d72,1,12),(0x1af26,2,2),(0x35d11,2,3),(0x35c8c,2,4),(0x3613c,2,5),(0x35ddf,2,6),(0x3607e,2,7),(0x35923,2,8),(0x3604e,2,9),(0x35d43,2,10),(0x35b78,2,11),(0x36135,2,12),(0x1ae83,3,3),(0x35cb6,3,4),(0x35cc9,3,5),(0x35ccd,3,6),(0x35c3b,3,7),(0x35ce3,3,8),(0x35cf3,3,9),(0x35cd5,3,10),(0x35d29,3,11),(0x35d50,3,12),(0x5540b7b,3,25),(0xcc6cba6,3,45),(0x1aff2,4,4),(0x35b91,4,5),(0x35d1f,4,6),(0x35b77,4,7),(0x35faf,4,8),(0x35bb6,4,9),(0x35ca6,4,10),(0x35b60,4,11),(0x35a86,4,12),(0x1ad3c,5,5),(0x35b51,5,6),(0x35e3a,5,7),(0x35cef,5,8),(0x35a2c,5,9),(0x35ca9,5,10),(0x35f74,5,11),(0x359d8,5,12),(0x1ae28,6,6),(0x35cd4,6,7),(0x35dea,6,8),(0x35b64,6,9),(0x35ce1,6,10),(0x35d83,6,11),(0x35adf,6,12),(0xee8837b9,6,36),(0x47c43a,6,39),(0x889567bf,6,54),(0x1b127,7,7),(0x35a8b,7,8),(0x35cbb,7,9),(0x35ceb,7,10),(0x35911,7,11),(0x35ada,7,12),(0x1afee,8,8),(0x35d33,8,9),(0x35cc4,8,10),(0x35a3e,8,11),(0x35c03,8,12),(0x1ad29,9,9),(0x35cd7,9,10),(0x36056,9,11),(0x35a95,9,12),(0x1ae86,10,10),(0x35cd5,10,11),(0x35cfa,10,12),(0x2a2c3fc1,10,23),(0x29bdf039,10,32),(0xe2c65225,10,35),(0x84b4d42b,10,36),(0x6fe0241,10,38),(0x1084bccde,10,45),(0xefac44c7,10,46),(0x8a89f9d0,10,52),(0x76cf340,10,54),(0x1aeb3,11,11),(0x3633c,11,12),(0x1ae50,12,12),(0x42108adf,12,35),(0x7598214,12,43),(0xde17051,12,45),(0x199cffa,13,40),(0x5ff50f,13,43),(0x1499dfea,13,45),(0xf23e53,14,32),(0x70bea45,14,35),(0xe626708,15,44),(0xad94c80,16,45),(0x5bc2b8,21,39),(0xab56df3,21,54),(0x1dcf94f,22,32),(0x26918f47,22,44),(0x48a4b92,22,45),(0x3f3904f,23,44),(0x1e29ebf7,26,44),(0x976fff7,28,44),(0x6de616b,29,36),(0xc08e724,29,40),(0x1f7453a1,30,44),(0x1c7ca8b,31,32),(0x53088fb,31,45),(0xb08400,32,39),(0x19b16b9,32,43),(0x1360db45,32,44),(0x369bf3a,32,49),(0x69f5238,32,52),(0x8c6e4f4,33,45),(0x91c17a,35,39),(0x371b6d4,35,43),(0x2f0bcbae,35,44),(0xbb0e393f,35,45),(0x7e9a989d,35,49),(0x84034b53,35,52),(0x21e10bba,35,53),(0x98246a00,36,40),(0xf6da644,36,50),(0x4a54527d,36,52),(0x2e0aa39b,36,54),(0x376479b,37,43),(54992,38,39),(0xa7093,38,43),(0x1304fda,38,44),(0x5e63050,39,40),(0x3a076e,39,43),(0x1b2a3b1,39,47),(0x131400d,39,53),(0x777fca,39,54),(0x3bd59bb4,40,50),(0x12e2206d,40,53),(0x3bd834ec,40,54),(0x6108ffe,43,47),(0x2910e8a,43,50),(0x17b0166,44,45),(0x1dfb3b0e,44,46),(0x126a82a,44,54),(0x10eae9f2,45,47)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3acf5,![12,11,-4,4,-5,-5,-3,-40,-1,6,0,27,24]),(0x7f27f,![22,40,-28,0,15,17,12,-39,0,22,0,-32,24]),(0x1bf0b9,![2,12,-10,0,13,-14,0,-40,11,12,-15,18,-10]),(0xd7843,![34,18,-16,0,32,-16,1,-40,-1,-16,0,7,5]),(0x2a0e44,![9,19,-15,0,7,15,-9,8,-9,22,0,-40,10]),(0x78789,![25,28,-40,0,33,-7,9,-30,34,-1,0,-23,-13]),(0xbe9ac,![1,-19,-38,0,0,40,17,26,-9,34,0,-31,35])]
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
theorem conclusion : AffineWireTree.Solves t1499 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1499

namespace W113Vega13.C04.N1502
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1502
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1502.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x33d9a985f31226778ea,0x10110201100,[.raw 2 0x3dd7f5f 28 0x134021933102b012706d2230a20141a01be1301aa1201b40d078413]⟩,⟨2,0xeb23d09430da713e94,0x1000100211100,[.raw 2 0x1fdfd5f 31 0x12c021933193101962e02932d052b042a0529012701fa23321c3c19039017]⟩,⟨2,0x3d26ed6c1cb2a9f0d8,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c02322f192d022b192802260a1c0a1b0a19140e6413]⟩,⟨2,0x137535f2fcf81d0b7de,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02052f052d0220021d02190218020d0a0f]⟩,⟨2,0xa02ffffb95c3256262,0x111011020011,[.raw 2 0x3575ff5 19 0x52f052d0220021d02190218020d0a0f012c02]⟩,⟨2,0xcc60cd93f686dbfa86,0x1002100110100,[.raw 2 0x1fdf5df 11 0x1931012b01261907012d02]⟩,⟨2,0xc8a2ac1843170761b2,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0xe926fd638e34470ab6,0x1101001010211,[.raw 2 0x177ddf5 29 0x5a330531052f042b0421021a0219241826120611040e280d6e19013402]⟩,⟨2,0x1efabece4586ada35dc,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020130020304]⟩,⟨2,0x55a22822c51b552346,0x1001101111002,[.raw 2 0x1f5d57f 8 0x130020304012f02]⟩,⟨2,0xfc8a3fda0da599f30,0x1101111002,[.raw 2 0x3f5d57f 8 0x12802012f020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1502.length) := [(0x50dd7b98ba23f527554,11,25),(0xbffdfb42f9cf10b7ae,11,41),(0xff0e8cd4466132f9f8,12,22),(0x3e8c585cf3406e4f37c,12,26),(0xbd8a61e40e66d2b10,13,13),(0x53791c4c45df961a7c,13,16),(0x622c359581c8c251fc,13,22),(0x75e7d1b20e2e35b344,13,23),(0x3a7fefea7f1de08b8,13,25),(0x56de93aca6b72e2fb0,13,33),(0xd0ae329bcf8dd627c,13,39),(0x3727496862c9f04afa6,13,45),(0xffe22fa3b7e8d7467c,14,44),(0x1086c549e990eca1768,14,51),(0x6a4744ef0f79a8d0f18,15,44),(0x6310d17364999c606a,15,49),(0x5b9ff66f4b6b0054c0,16,18),(0xa4f08b6d6ad5c30e50,16,25),(0x1910651383716359d4,16,43),(0x659b30d4a4d76c4bc,17,43),(0x443dcbe00ca3365b75c,18,18),(0xbefcb4664d5342562c,18,25),(0x42dfdfefd8f676034c,18,29),(0x17acf6243bd31c8690c,18,34),(0xb475096f9115185eb80,18,35),(0xbec147555b3ad450c8,18,43),(0xe221ed427244341ee0,19,35),(0x1af581ee022f4cc456,19,43),(0x14c3935756330158b4,20,45),(0x12bee3ed5e2d4e6e9de,20,50),(0x356b8a35cbcfd7eed8a,20,52),(0x23643c2d754d7375cc,22,24),(0x128c6eb308b9a2021aa,22,45),(0x1cbd6ec644fb9f92bdc,22,47),(0x70092b6f608a40ec2e,22,50),(0x3394fc2e0a064d000,23,43),(0x3e7f95169120e7a2,23,45),(0xf0a3dbf5e6f785713c,24,29),(0xc354c46d38e6d3f16e8,24,35),(0x389e3c9b726cc312ba,24,39),(0x2150c35b6b48f31c74,24,43),(0x14ccac202083023d25e,24,44),(0x315d9eeaa44de4b7b30,24,49),(0x3363d28bbb6b1cf76ba,24,51),(0x1a7b54a22f1af39f294,25,25),(0x14352254b367c3359a,25,43),(0xc204d53525e787f4e,26,44),(0x3751f7ce55f4a93c2d8,26,45),(0x30b537c9c1f892a06e8,27,44),(0x2d51aac9ee7df829024,27,49),(0x35602133d561498498,28,29),(0x137d2c5b88f01743b180,28,36),(0x5c73b41d68faee8ff4,29,29),(0x1703bdab5428447078,29,31),(0xd5004393c83b18dfc,29,39),(0x4528449950a48817ee4,29,40),(0x1d9974685874bc5f7b8,30,49),(0x543efd5cd350e105f80,31,35),(0x342ffd44aa7bb529988,32,36),(0x2bfa35439ad922f2aa,32,39),(0x2825f6748d4db7f7170,32,47),(0x1f8cf176754a2022a58,33,45),(0x4684839ab7197013e,36,38),(0x14b7948316a701df474,36,43),(0x24c06c4dbe4b1d0bb,38,39),(0x298c3abf13a8e183a7,38,45),(0x2a0820e4fe9df15c92,38,49),(0x2fbc9931ac16808ce2,38,51),(0x44120b17cca5b98ebd,39,40),(0x27e906fbf5ca5e53a,39,43),(0xa608779bdcc6b5a224,39,45),(0x3bb946f2e2fe88916c,39,47),(0xc367a627c8a6fa85e9,39,51),(0x263f3d782e9122305a,39,52),(0x4ecc26d58429e5d12,42,43),(0xebe57afc37b27a3a9,42,44),(0x9030bdf177778bb0a,43,43),(0x3181b1e86746f03011,43,46),(0x126414378a70410296c3,47,51),(0xffeeb766b07bfacbc3,50,50),(0x7b41f3a5450935f8b4,52,52)]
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
theorem conclusion : AffineWireTree.Solves t1502 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1502

namespace W113Vega13.C04.N1503
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1503.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x8efdcace40852fd8d64a4,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c02322f192d022b192802260a1c0a1b0a19140e6413]⟩,⟨2,0xfcd9e4a8491f347d70110,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02052f052d0220021d02190218020d0a0f]⟩,⟨2,0x280fbf121721d20986afc,0x210110101100,[.raw 2 0x3dd775f 8 0x12e020304013402]⟩,⟨2,0x92f48f28f29e34c5532f8,0x2010110101100,[.raw 2 0x3dd775f 6 0x13202013402]⟩,⟨2,0xfa701bdaf32c2428da37c,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013202]⟩,⟨2,0xcb586fa656a598a1a682c,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13402012e020304]⟩,⟨2,0x24ae8d47d526bd22ec97c,0x1200100110100,[.raw 2 0x1fdf5df 10 0x134012e012c06012d02]⟩,⟨2,0x754a851e9b018993114f0,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0x1d80bd055294c0ecc444c,0x1002100110100,[.raw 2 0x1fdf5df 11 0x1931012b01261907012d02]⟩,⟨2,0x193b71f29e6da85cfd2a18,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0xe2575014d8b4b891c36b0,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020130020304]⟩,⟨2,0x5fddb65a08dab7f05c6c8,0x101001010211,[.raw 2 0x377ddf5 15 0x1934192f012b19280126190b013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1503.length) := [(0x2f491caf1171532e841a78,10,24),(0x4ab6dd7d9b799aff2d1e8,13,22),(0xf8fdee24143d9a62ad4,13,38),(0x1a04a10b861e42f4c327f0,13,51),(0x17e0f46642f6af0bbf648,14,25),(0x1bf9d2d869bebcc820bac,14,43),(0x1e430e89862bc8b2e64e4,14,51),(0x1e78d58d823fcc6ee83234,15,44),(0x1dc938e29eff6f53a78560,15,51),(0x132c2307a8d592f0a3abe0,16,35),(0x3d63708c127bede4caaf64,16,40),(0xab26eface6ce92497a8a,16,43),(0xe4d381f37e589a24304a8,16,44),(0x26da36e297d3623db756cc,16,47),(0x9bcf51374069a7d925318,16,49),(0x12455cc2a8d42442b75354,16,51),(0x2da504dd3ac14971a1820c,17,35),(0x1646398e860867424e8b88,17,44),(0x8150a484eb50115f1b8bc,17,52),(0xc2e4839f960b636e73508,18,18),(0x4956217aeb303b67ab7b0c,18,35),(0x3acbf604be506946b445a,18,43),(0x4f24eb92060d86ab18894,19,44),(0x8454831ac7254963470f8,19,51),(0x3220a58711c8af4ecf482c,20,50),(0x16e81d3f6b5f6fa1cf3410,21,45),(0xcc00db79ba5e02f1002c4,21,47),(0x39efae7b7df4e88eee650,22,25),(0x3011d8e359a571450e3a4,22,47),(0x9d7c6fc2d2eb4aee46cc8,23,25),(0x136a5231e65a9b8ba7a774,23,45),(0x11961d12bd923e18d23a48,24,25),(0x11fadbdd8060530c6338e0,24,29),(0x14b84668b30401fccd9f70,24,44),(0x5abb03d39e5e9920bd2560,24,50),(0x1166650d7529ac44b10444,24,51),(0x44588c44223dcd9f68490,25,25),(0xc79c8b4b85f488c38fbe,25,39),(0x1214d99b42a05f87a3bfa0,25,50),(0xb3cc98be3eda366522c40,26,44),(0x63bead7d36f795b296aeb0,28,36),(0x275c7c2036bd2e95238354,28,45),(0x27ed8a157e0c93b84e300,29,29),(0x335e2afac20fba5f3140,29,32),(0x3085e203041d3f578464,29,38),(0x10631b2c29843c121c05a,29,39),(0x3e4ef50cf6c3b19901e660,29,40),(0x1bb203f373df179a764944,29,46),(0x3e4d44fe595e17f9cfe288,30,36),(0x19f866c14cb9e38c09c2b0,31,35),(0x6cc214d40d94c995765c,31,43),(0xdc03d71b7855fb836ed00,31,49),(0x3081842b259f53a35577fc,32,46),(0x2f30d521127b376a9ed74,32,47),(0x7f706a26b30c62a4282fc,32,52),(0x210998d9d3047fb60f33a4,33,45),(0xb81999e1022c86666faa,35,38),(0x128167e46f166b24feca,35,39),(0x48a2e46a345a27883aad4,35,41),(0x11f71cca637cc3287b910,35,42),(0x489c6a37cc343b79ec6c38,36,46),(0x832364b34d4d7859020a,38,52),(0x38f4c229b3a901d59a4f,39,40),(0x78e37876860d21ec4973,39,43),(0x619864d7dccbc8f1b37ba,39,45),(0x1680603a5105c90b238,39,47),(0x2d7d70ba5d0ec55eff00e,40,41),(0x1fa623bf7c8432be465d8,41,49),(0xef18ae6a059c91e1ded6,41,50),(0x462c45867b6005d1a92a,42,43),(0x984ca21f110a3b9497c2,42,49),(0x5b31d21af7da6c267a39e,43,44),(0xae94f37612bd1d55ef7f,43,46),(0x6b7ef2f97c25c122581ea,43,47),(0x1146445dc589328d38623,43,50),(0x154f565b9381ae9961396,43,51),(0x67580a742f8eef36447344,47,50),(0x2ba325380006c7b5dbf222,47,51),(0xe5d11aca99838416f970a,51,52),(0x58cf2aaa43af69a70beaf4,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1503 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1503

namespace W113Vega13.C04.N1506
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1506
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1506.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x484a9f489ad26187f34,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020130020304]⟩,⟨2,0x4d3432a6be0cfb32ae8,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x9dcfed5bb02818e2c,0x110010001211,[.raw 2 0x35f7f75 13 0x12f0203041930012b01261907]⟩,⟨2,0x282c284d03aaaf6393a,0x110020000111,[.raw 2 0x35fffd5 8 0x12f020133020604]⟩,⟨2,0x24be55c4bd8d047fc1e,0x1002100110100,[.raw 2 0x1fdf5df 11 0x1931012b01261907012d02]⟩,⟨2,0x140c63caa391e2da08c,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c02322f192d022b192802260a1c0a1b0a19140e6413]⟩,⟨2,0x4853acbea1f98e3c1a0,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02052f052d0220021d02190218020d0a0f]⟩,⟨2,0x32e88100b598cd7bc60,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x12c0219357d2e01fa2d042b052a042901fa230a1d321c321902f715]⟩,⟨2,0xb3f3f630d68d9f2256,0x110021000111,[.raw 2 0x35fdfd5 8 0x12f020604013302]⟩,⟨2,0x195a16cf38486b6a97e,0x1000010101120,[.raw 2 0x1ff775f 26 0x1350203040329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x3605d58b6451ada74ea,0x1000010100120,[.raw 2 0x1ff77df 25 0x135021933192d012b1421121d0a1c0a140a120a0d28035f15]⟩,⟨2,0x86a1f7dced9e1922cd4,0x1000010200110,[.raw 2 0x1ff7fd7 27 0x13502012a0329012703261e210a1f01881c1e1a0a160a1202d415]⟩,⟨2,0x16787c9bffda4057b90,0x1101111200,[.raw 2 0x3f5d57f 13 0x12b192801261907012f020c04]⟩,⟨2,0x16eb47d3b1a54bcaee4,0x111011200011,[.raw 2 0x3575ff5 28 0x19357d2e01fa2d042b052a042901fa230a1d321c321902f715012c02]⟩,⟨2,0x1dc244b5c94e53f61e,0x111101210001,[.raw 2 0x355ddfd 32 0x7d31642f042a022904263c20281d641c0a1b0a1a28190a0e02f7190135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1506.length) := [(0x2918faf06b07d0de52e,10,38),(0x11c18446e3627bc7466,10,41),(0x538b2c57fcd42f11270,13,13),(0x213282c5979e7fb9658,13,22),(0x334bb541af1302158f8,13,25),(0x19420f7534731d7f3c4,13,30),(0x229c971cc95761ade18,13,32),(0x21a93ea4ede23c6f7ec,13,33),(0x188159f1d75ae6e562,13,39),(0x1d9a0efdcfe1111433a,13,43),(0x13b603e93f4aacb8cbde,13,45),(0x183e08f48e2b69aaac,14,14),(0x8103b4f6b5d14244490,14,18),(0x7df1ffaa679e0079840,14,35),(0x6614da16a38721c456,14,39),(0x3778b0f97dd9cfdf9e,14,43),(0x5357e3bc1fcca0f27d8,16,44),(0x4c7da1c02e39a39bd16,16,47),(0x10c3fd17c6c93767434,18,18),(0x19ae8397b2177281c184,18,35),(0x2f678cc71fe01bfcafc,18,47),(0x57d940baee9117a87a,19,44),(0x3ac72629e04ab989770,20,45),(0xcb3da7441802e4df202,20,47),(0x27c4250635c8d26cec,21,38),(0xe0575925f09016ab588,21,53),(0x68ea51335983e8fe0c2,22,45),(0x4f6e3f26c6b6bb0d9e2,22,47),(0x29e9f8bb70f70a82282,22,52),(0x515b76d5ce09a6a308,23,23),(0x599aeb4afe1236ce150,23,25),(0xdfa76f31ade2439f474,23,29),(0x108eb8d0648cdd3a5f24,23,45),(0xd79e42d6467f2456fe4,23,50),(0xe849cf95403b1953d32,23,51),(0x2fdd9926f01b4185dbc,24,29),(0xc5032fb69d9c8aac58,24,43),(0x1ebc39367cc9e885402,24,50),(0x76b5efe9db96d76ef28,25,36),(0x1066cd909fba6d70d1a8,25,50),(0x8002237812d4e9cd476,25,51),(0x105d9fc5261a88917620,26,44),(0xefb94f2e8f0f3371b9e,26,50),(0x8417e4ffb531f58644a,26,53),(0x1d11a60b6e2b88da348,27,32),(0x43451bb0563ecc84a8e,27,50),(0x4305834f46ff26c8a0,28,38),(0x96491761dbadd98b3a6,28,47),(0x1a9764e33adb850d97c,29,29),(0xf19caa174712c0962c,29,43),(0x8b155178608279f3b94,29,46),(0x4967bffe6a2036ef1ac,30,50),(0x92af3d4660ee0988a4,31,32),(0xd538af1b4c2d34bc08,31,33),(0xf8fa57c53bb228412e,31,40),(0xb389177a7b978c2fee,31,43),(0xce6633779299220743a,31,50),(0x91ee2d019ac1555cc,32,41),(0x6b7ea0bba4e3893c476,32,52),(0x379b0569e066a180a14,33,47),(0x286868c237749dea38,35,38),(0x43f2cc207522b2033a,35,39),(0xeb44e27ba33ca94bf,38,39),(0x13600090790acb04ac6,38,49),(0x280a65c75648f4b2e33,38,50),(0x1b9e1a0c57064e69cdb,39,40),(0x23f99951bb2b1ea080,39,43),(0xe7164418c6989645c9,39,44),(0x89a49046d0c32931bb,40,41),(0x13ee58579b68622c7f,41,53),(0xf6c67d5b037e262a6,42,44),(0x1ef3550bb1ceed46d30,42,47),(0x17148271b674341f5,43,43),(0x6a99edece8177c9fff,43,51),(0x10987a607f031fd3fa2,43,52),(0x1fefbab263f0a034b18,43,53),(0x4a80eaf4566991a1008,44,52)]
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
theorem conclusion : AffineWireTree.Solves t1506 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1506

namespace W113Vega13.C04.N1508
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1508
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1508.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x62a511ea8e216fd7ee2,0x1002100110100,[.raw 2 0x1fdf5df 11 0x1931012b01261907012d02]⟩,⟨2,0x17a09d949b426406eb0,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c02322f192d022b192802260a1c0a1b0a19140e6413]⟩,⟨2,0x4d40401c0604c69f2da,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02052f052d0220021d02190218020d0a0f]⟩,⟨2,0x3c9ef91706ff050d0ec,0x1000100211100,[.raw 2 0x1fdfd5f 17 0x12c020536192f052d01270a1c0c191e0d]⟩,⟨2,0x51e41f8833bad81e7f4,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x82826ae8bace444c9ca,0x110010000112,[.raw 2 0x35f7fd7 10 0x12f020130012d012c06]⟩,⟨2,0x16493873b716572e5e2,0x110010001112,[.raw 2 0x35f7f57 10 0x12f012d012c06013002]⟩,⟨2,0x124dff29ee66251547a,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0x26200e3e9b3f102740c,0x110020000111,[.raw 2 0x35fffd5 8 0x12f020133020604]⟩,⟨2,0xe75244917439b374ad8,0x110100200100,[.raw 2 0x35dffdf 35 0x13602193302c02d028e2c042732211e20321a01b21928171416141214101e0d03ef1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1508.length) := [(0x1fbaf72a86e0eccf9400,12,14),(0x226f9b45c9dd80a722a,12,38),(0x222c8a34f39409fc00,13,43),(0x38042a72521dcfc6e04,13,44),(0x1221faa16295c32283f6,14,54),(0x1baf5df0f6d6bea4952,15,43),(0x3624b4a2a55ee6940e2,15,44),(0xfd4cb81d89e20ccba50,15,54),(0x9974d3dd2335c450aa,16,43),(0xaca8d8b2e054c6b8baa,16,44),(0xdea3cc0126845bb1e8,16,49),(0x13aac3a0500f0740ee3e,16,53),(0xfff929dc7d31b296df0,17,54),(0x1829811dd2a883d44c0,18,18),(0x1829811dd2a883d44c0,18,22),(0xec86f4ab750147b0e60,18,54),(0x1cedd3ae3e5f8414ba,19,43),(0x280e36e30c7687b7f48,19,49),(0xf5b49b6452eff10daa,20,47),(0xa95dd3e642c6e366144,21,45),(0x2a03d80dffa34ee298c,21,51),(0xd9ec2237684333a6ac8,22,36),(0xec3347faba240dbed18,23,25),(0x2cc5c2ca003edd1c3fcc,23,36),(0x20ec9a540462a0f2b72,23,43),(0xb746d29e4d1c526a9f2,23,45),(0xe9f7d4de0bcdd6c106c,23,51),(0x208b79b2bfd77c5a898,24,36),(0x1c06da7cd46c5ed7c2ec,24,50),(0x255fa1401a8806a3cc8,25,25),(0x11bb57cd5f5bc3d4b0,25,29),(0x1db05c77c3d10434552c,25,36),(0x29c83a8fd885ded996,25,39),(0x89aa7c22ee9f5a905e,25,43),(0x140b5b4827d17128a5b4,25,50),(0x5768d8699bc0b3d2a02,25,51),(0x32fc93e62a762557ebc,26,36),(0x4ccb0921862856dbc80,26,49),(0x1b68e16ef329d3b82cd8,28,36),(0x139740f4a99d215d5aa,28,49),(0x7085608eb1c93b40ad8,29,29),(0x80f7f5e3c0a4d49600,29,30),(0x59162264773d406a1b8,29,32),(0x7470220cf103190cbae,29,40),(0x1fd0688b95044fbf63b0,29,46),(0x94042dc08d6946b610c,29,47),(0x145d44d22a9759ced6ac,29,51),(0x30a0a9e3be602466548,30,49),(0x4545d1ab2e365889b9c,30,50),(0x3d8025e0a168efa89e,31,43),(0xd3bfa366c8f578b7050,31,50),(0x224e5485025e38609270,32,36),(0x5b391efe55818cecf8,32,39),(0x97e2eb7db1718acd762,32,49),(0x24cccb6f3110d96c1f0,33,45),(0x5c34c3adb48c36ac368,33,47),(0x292ab11b20866cf10bc,35,39),(0x13878fc376edc993e240,35,49),(0x96f07a80336f7b78dfc,36,40),(0xd8bc50d7c53732f05,38,39),(0x2d109862d94050bbec,38,44),(0x16065f7bb032b9b990e,38,50),(0x166a53c8b6fa2d70b68,39,40),(0x16b19291577ef23fa8,39,43),(0x1b392a01ad6756847a2,39,47),(0xd40cff7b1f6e072878,39,53),(0x8fca61143b21f8ea4,40,41),(0x25b48de5c515559a1726,40,51),(0x132c769696bc59b7a5,41,43),(0x93eea093ad48444a79,41,49),(0xaeecda7d2aae339c4a,41,50),(0x203ba2c95d42816045,42,43),(0x2163e24509906d96d8,42,54),(0x387d472268998be6a6,43,43),(0x127e652382403880ad9,43,52),(0x192db11f37143249536,45,48),(0x42211c027e9f7945b1c2,46,50),(0x6867965970c0fdf197a,47,49),(0x1cbffe51beab7c41d689,47,50),(0x3a64b334a59a8f08a9bb,47,54),(0x970366fa649d37eedb0,52,53),(0x5ab3d9e4ddd3fd2d0e7,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1508 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1508

namespace W113Vega13.C04.N1510
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1510
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1510.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x11eb9963208bbbf672f8,0x110010000112,[.raw 2 0x35f7fd7 10 0x12f020130012d012c06]⟩,⟨2,0x251773eabbf79e9e6e88,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x149f6a4c154431aabdfc,0x110020000111,[.raw 2 0x35fffd5 8 0x12f020133020604]⟩,⟨2,0x15dbf88838cc663ffc54,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c02322f192d022b192802260a1c0a1b0a19140e6413]⟩,⟨2,0x28e2e85a7933fe258c4a,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02052f052d0220021d02190218020d0a0f]⟩,⟨2,0x5941e110a1cbaaca82e,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x12c0219377d2e01e12d032b052a032901fa23141d281c321902de15]⟩,⟨2,0x14c694b08e18573222ba,0x1000010101120,[.raw 2 0x1ff775f 24 0x137020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x2a22d8d3edcb139124c,0x1002100110100,[.raw 2 0x1fdf5df 11 0x1931012b01261907012d02]⟩,⟨2,0x413d6b48abb933e6577e,0x1000010201110,[.raw 2 0x1ff7f57 30 0x137027d31642f052a012904263c20281d641c0a1b0a1a28190a0d02f719]⟩,⟨2,0x87aa9f026f256bb191c,0x1101111200,[.raw 2 0x3f5d57f 13 0x12b192801261907012f020c04]⟩,⟨2,0x71e5ff2b2bf42ccce4c,0x111011200011,[.raw 2 0x3575ff5 28 0x19377d2e01e12d032b052a032901fa23141d281c321902de15012c02]⟩,⟨2,0x1f10d6941f192862e26,0x110120100100,[.raw 2 0x35df7df 6 0x12e02013602]⟩,⟨2,0x3a6dcdfcf24c71a3fa2,0x1001021011011,[.raw 2 0x1f7dd75 6 0x13602012e02]⟩,⟨2,0x36c5ceca10c51f5ee4a,0x110021000111,[.raw 2 0x35fdfd5 8 0x12f020604013302]⟩,⟨2,0x452513944412e5c28,0x111101010201,[.raw 2 0x355ddfd 15 0x19351930192f012b0126190b013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1510.length) := [(0x174f6ff0c13acc9198a0,13,13),(0xd7afe809330b2ace978,13,22),(0x21db15fec94ae0d7c69c,13,32),(0x317dacbf9a2c8344b50,13,33),(0x999dc82f8559fc46798,13,43),(0xa45c1c0ccf1e4229744,14,14),(0x1d32a8d63f49fd69963c,14,18),(0xfcdced0083a6a7f764,14,32),(0x4100d533c74519fa3960,14,35),(0x33d88fca10f0612733a,14,39),(0x3b55ef87080b877cd5c4,14,55),(0x1aca7c5aecc93c699e30,16,47),(0x1e6c7f5c35f8716e28e0,17,44),(0xd029a9927d8ee6363c,17,55),(0xee155c89dc2e073ff24,18,18),(0x92af8cc0bea5fab42a50,18,35),(0xdb5fcfad47cd2e9500,18,38),(0x439fd5d1c05fa29026ba,18,47),(0x1310af2a72145dd9720,20,23),(0x23eb6e31d72beccb04,20,24),(0x8837473bce2708a2e,20,45),(0x66d2e3aa5005a028da26,20,47),(0x1265941074cbd318347e,20,54),(0x50aba776eb5eb4f931c,21,45),(0x2dc41bee971f0c93b84,22,38),(0x3008e1cf84bb897e4aa6,22,47),(0x253356758a673121fdda,22,52),(0x89741fabdad97e8de68,23,23),(0x393d266a8eb5bee9bf38,23,29),(0x1b4f073e78e4b22e94dc,23,45),(0x7be2a866efde66ca68a2,23,50),(0x22e4e95ab434284c1c90,23,51),(0x8aeaa5ec48cf874e668,24,29),(0x13b7eb7d8960d20fc008,25,25),(0xd14887506e7430b70d4,25,29),(0x140f7cfca3793505bd8,25,39),(0x57fec4d24c5824a101a6,25,50),(0x2de6d1c626cef68a4024,25,51),(0x28423ce76b5bfece2e22,25,54),(0x584b7023097c9baf4198,26,44),(0x60b4480d8f32961b5cc0,26,50),(0x2bea1312bfba73d31bd8,26,55),(0x1158f1eab36c8aa51e50,27,29),(0xff4fb6f6cd7430a162,28,38),(0x29ec918d5e84187f456,29,38),(0x45b43ef1ee75cbd7a258,29,46),(0x74a158e3ab338751ad98,30,50),(0x6b4ce6b104177ff1190,31,32),(0x106ae3c2e789a82b8e56,31,54),(0x17675ff4fcaa6a6266c,32,38),(0x49e46b574f0bce55fa9a,32,52),(0x2dd4d4bf965dc46ac17a,33,47),(0x193824859f0e62a020a2,36,43),(0x656a106a7ec22ca163,38,39),(0x6d57681027e8f4eb2a,38,43),(0x1bf3508e1cff50b3fe2,38,44),(0x21e82d9abe50a5539fe,38,48),(0x32be294a13d3a643d59,38,49),(0xf4d7f1520b944ee694d,38,50),(0x1c697d3ad45036102b9,38,53),(0x96ba4f42f8564754799,39,40),(0xf9152aa63f3cf5732a,39,43),(0x3cd56dd0b9b18354b7f,39,49),(0x220ffa97fb4a32b65e9,39,54),(0x50374d30e0539a22f55,40,41),(0x192ec0ffd11c4115f4f,41,47),(0x59b4d7a895ce4eb1e1d,41,54),(0xb7b27945ac848984f47,42,47),(0xfb63f16cbbada2be18,42,55),(0xa5ba22809ed25ff2aa,43,43),(0x15ba0165cd01402a301,43,44),(0x5ab96d0e3bda6beac57,43,49),(0x27f81e395f38ae4652e,43,51),(0x655dc098f9513b91b43,43,52),(0x5714fb2189991fcd5f3,43,55),(0x23896c9aebbf7a1c3a2,45,50),(0x5922422cadc9def0ffe7,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1510 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1510

namespace W113Vega13.C04.N1512
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1512.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x28ebf,0x1002010101110,[.raw 2 0x1ff7757 19 0x19381933192d192c012b01273223320f013702]⟩,⟨2,0x1985e,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02052f052d0220021d02190218020d0a0f]⟩,⟨2,0x23d99,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c02322f192d022b192802260a1c0a1b0a19140e6413]⟩,⟨2,0x193af,0x1000210101110,[.raw 2 0x1ff7757 21 0x19381933192d192c012b0127642432233211013702]⟩,⟨2,0x2c4ed,0x110120100100,[.raw 2 0x35df7df 6 0x12e02013602]⟩,⟨2,97728,0x110010000112,[.raw 2 0x35f7fd7 10 0x12f020130012d012c06]⟩,⟨2,0x22202,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,20062,0x1001101111002,[.raw 2 0x1f5d57f 10 0x130012d012c06012f02]⟩,⟨2,18092,0x1001021011011,[.raw 2 0x1f7dd75 6 0x13602012e02]⟩,⟨2,20516,0x111201010001,[.raw 2 0x357ddfd 21 0x1370219381933192d192c012b0127642432233211]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1512.length) := [(3862,0,0),(6765,0,1),(6884,0,2),(6791,0,3),(7866,0,4),(6758,0,5),(6912,0,6),(6766,0,7),(6729,0,8),(6843,0,9),(6814,0,10),(6815,0,11),(6695,0,12),(4065,1,1),(7227,1,2),(7004,1,3),(5925,1,4),(6929,1,5),(6993,1,6),(7069,1,7),(6984,1,8),(7070,1,9),(7025,1,10),(7080,1,11),(7040,1,12),(3255,2,2),(7331,2,3),(6178,2,4),(7261,2,5),(7167,2,6),(7304,2,7),(7299,2,8),(7247,2,9),(7242,2,10),(7279,2,11),(7341,2,12),(3487,3,3),(7053,3,4),(7009,3,5),(6964,3,6),(7005,3,7),(6967,3,8),(6946,3,9),(6983,3,10),(6958,3,11),(7012,3,12),(0x243583,3,35),(39175,3,38),(4061,4,4),(7023,4,5),(7085,4,6),(6954,4,7),(7000,4,8),(7002,4,9),(6980,4,10),(6967,4,11),(6977,4,12),(3522,5,5),(7021,5,6),(7048,5,7),(7043,5,8),(7008,5,9),(7009,5,10),(7004,5,11),(7055,5,12),(3502,6,6),(6970,6,7),(6990,6,8),(6994,6,9),(6985,6,10),(6960,6,11),(7007,6,12),(0xf432c,6,34),(0x52bfe3,6,35),(0xa33ee,6,36),(0x123c56,6,51),(3506,7,7),(7011,7,8),(6973,7,9),(6998,7,10),(6977,7,11),(7037,7,12),(18864,7,43),(3519,8,8),(6998,8,9),(7037,8,10),(7028,8,11),(6992,8,12),(3491,9,9),(6989,9,10),(6958,9,11),(6992,9,12),(3502,10,10),(7001,10,11),(7015,10,12),(3496,11,11),(6986,11,12),(0x5dca0,11,44),(3530,12,12),(7496,12,43),(0x2e5c1,12,44),(0x2ba4bd,12,56),(30818,13,43),(58192,16,56),(0x3cb5a,22,44),(40610,23,35),(11411,24,43),(61783,25,36),(698,25,43),(20289,25,45),(0x2f124,25,50),(0x6c23c,25,54),(37360,30,50),(0x1948b,31,50),(0x1e0fd,32,34),(0x8c826,32,35),(0xe782f,32,36),(83649,32,39),(0x145ed6,32,47),(39144,35,38),(0x275933,35,44),(0x272fc,35,52),(0xdc394,35,54),(0x464e1d,35,56),(39535,36,38),(0x108531,36,40),(0x38dd1,36,43),(0xef2b5,36,46),(0xa02c1,36,48),(12995,36,55),(0x12a82e,36,56),(1577,38,43),(62485,38,44),(4263,38,49),(6653,38,50),(1775,39,39),(5366,39,40),(23,39,43),(22008,39,44),(28482,39,46),(81277,39,47),(3724,39,49),(7045,39,50),(0x1a2fc,39,56),(876,43,43),(12744,43,51),(26679,43,52),(8859,43,54),(0x1e19a,43,56),(0x2dce54,44,44),(0xd9083,44,45),(0x1c2719,44,47),(0x1915f,44,53),(0xa5f7f,45,46),(0x8230b,45,50),(0x4860e,45,52),(0x162089,45,56),(0x285aef,46,49),(0x1d0d1f,46,50),(0x13601b,47,47),(0x80e64,47,50),(0x3179a,47,52),(0xea028,47,56),(0x26d9d,49,52),(56649,50,50),(0x325aa,50,52),(0x3cc94d,50,54),(0x6d295,50,56),(83972,51,56),(61028,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(39435,![2,-1,1,-1,-4,1,-1,-3,2,1,-1,2,0]),(60873,![1,0,1,2,0,-1,1,0,-3,-2,0,2,4])]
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
theorem conclusion : AffineWireTree.Solves t1512 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1512

namespace W113Vega13.C04.N1514
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1514
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1514.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x3a431,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x381b5,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c02322f192d022b192802260a1c0a1b0a19140e6413]⟩,⟨2,0x31cd5,0x1110010200110,[.raw 2 0x15f7fd7 14 0x1390133012f0223020c0a012802]⟩,⟨2,80151,0x110201000110,[.raw 2 0x35fdfd7 19 0x139020f3305310a2f0221041702160212140f]⟩,⟨2,0x24e70,0x110100120100,[.raw 2 0x35df7df 15 0x19381931192f012b0126190b013602]⟩,⟨2,96254,0x110120100100,[.raw 2 0x35df7df 6 0x12e02013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1514.length) := [(793,0,0),(2125,0,1),(1048,0,2),(1576,0,3),(2447,0,4),(2109,0,5),(3042,0,6),(2819,0,7),(2288,0,8),(2096,0,9),(2407,0,10),(1436,0,11),(2571,0,12),(1727,1,1),(2595,1,2),(2089,1,3),(1834,1,4),(1862,1,5),(2157,1,6),(1262,1,7),(1931,1,8),(1241,1,9),(518,1,10),(1287,1,11),(1010,1,12),(1890,2,2),(2712,2,3),(2437,2,4),(1118,2,5),(478,2,6),(1479,2,7),(1235,2,8),(2082,2,9),(2647,2,10),(2080,2,11),(1863,2,12),(897,3,3),(1555,3,4),(1936,3,5),(1908,3,6),(2179,3,7),(1681,3,8),(2428,3,9),(2693,3,10),(2056,3,11),(2829,3,12),(52747,3,39),(90570,3,46),(0x11de98,3,57),(397,4,4),(2585,4,5),(2913,4,6),(746,4,7),(1706,4,8),(3095,4,9),(1118,4,10),(2637,4,11),(2972,4,12),(1055,5,5),(2277,5,6),(3063,5,7),(2459,5,8),(1484,5,9),(2440,5,10),(1571,5,11),(1810,5,12),(1287,6,6),(2239,6,7),(2886,6,8),(1164,6,9),(1047,6,10),(1824,6,11),(655,6,12),(0xe6a92,6,50),(1919,7,7),(2818,7,8),(597,7,9),(1910,7,10),(1561,7,11),(1628,7,12),(1172,8,8),(1703,8,9),(2017,8,10),(1478,8,11),(2333,8,12),(1801,9,9),(2603,9,10),(3636,9,11),(2283,9,12),(9425,9,57),(1306,10,10),(3431,10,11),(2344,10,12),(0x31a9e2,10,36),(0x63b591,10,47),(0x462cf1,10,51),(64396,10,52),(0x1991e5,10,56),(0x128aaa,10,57),(1391,11,11),(3437,11,12),(540,12,12),(0x41ce3,12,35),(0x4066b,12,43),(15222,13,43),(3036,13,56),(0x63f46,14,35),(0x2b53d,14,50),(5514,15,43),(42853,16,43),(0x333e9,17,50),(4421,20,43),(1312,21,43),(0x315d1,23,50),(0x305f7,24,35),(10223,24,43),(0x93e40,24,50),(15992,25,25),(14116,25,43),(0xa587b,25,50),(0x5ff61,32,51),(48533,34,38),(0x57310,34,44),(0x22b63,34,57),(0x1c1bfe,35,44),(0x1b034f,35,45),(0x1fb558,35,47),(0x266d5,35,54),(0x2652aa,35,57),(1838,38,39),(31735,38,44),(33291,38,45),(68486,38,49),(1639,38,51),(38505,38,56),(47254,38,57),(17202,39,40),(8833,39,45),(0x274c7,39,47),(39650,39,53),(59406,39,57),(0xbfa8f,40,45),(0x15376c,40,49),(0x47bce,40,50),(1213,42,43),(403,43,43),(79168,43,46),(23849,43,47),(42172,43,57),(0xef596,44,44),(0x3616ef,44,47),(0x9e30d,44,53),(0xf8b47,44,56),(0x8ad2c,44,57),(0x70d76,45,46),(0x6226b,45,49),(0xbfd5e,45,50),(0x2cd80,45,52),(0x1696e0,46,49),(0x12df53,46,57),(0x1ddcd4,47,47),(0x21f5be,47,53),(0x174e95,47,55),(0xdd12b,47,57),(0xa4129,49,52),(0x533f4,50,52),(0xc0256,50,55),(0xb3ad2,51,54),(0x256d5,51,55),(0x23dabd,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(18687,![1,2,-3,-1,-1,2,3,3,2,-4,-2,-3,-2]),(657,![14,17,-26,-12,-9,15,29,30,18,-40,-25,-35,-20]),(126,![23,-14,11,4,-40,20,3,-17,2,2,-27,17,-1]),(1050,![12,-5,-2,16,21,-5,-28,-4,11,-15,-8,17,-40]),(0x2d9ab,![1,2,-2,-1,3,-1,2,-4,0,2,-3,0,0]),(1182,![10,17,-20,-13,26,-8,23,-40,-3,20,-26,2,-3])]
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
theorem conclusion : AffineWireTree.Solves t1514 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1514

namespace W113Vega13.C04.N1515
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1515
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1515.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1f9d16789ef83d094,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02052f052d0220021d02190218020d0a0f]⟩,⟨2,0x1e225c50bb8e6db6e,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c02322f192d022b192802260a1c0a1b0a19140e6413]⟩,⟨2,0xb67f53875c561d7e,0x1110010000211,[.raw 2 0x15f7ff5 13 0x12f020c04012b192801261907]⟩,⟨2,0x142f3cb69526391c4,0x110020000111,[.raw 2 0x35fffd5 8 0x12f020133020604]⟩,⟨2,0x6dd900b08b6d3318,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0x3256eb79f29835d6c,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x14579a5f49f611aa8,0x110100200110,[.raw 2 0x35dffd7 17 0x19381931192f012b0127190b0139020604]⟩,⟨2,0x135dc24040f15e2ea,0x1002010101110,[.raw 2 0x1ff7757 11 0x1939012b01271907013702]⟩,⟨2,0x33fe11daae8106cae,0x1000210101110,[.raw 2 0x1ff7757 13 0x1939012b012732241909013702]⟩,⟨2,0x13954cb97b4f40604,0x1001101111002,[.raw 2 0x1f5d57f 8 0x128020c04012f02]⟩,⟨2,0x4412b31557e1c17c,0x1001010211001,[.raw 2 0x1f77d7d 11 0x139021938012b012a1907]⟩,⟨2,0x1074058647785db9a,0x110120100100,[.raw 2 0x35df7df 6 0x12e02013602]⟩,⟨2,0x14b47d8725241e16,0x110100120100,[.raw 2 0x35df7df 15 0x19381931192f012b0126190b013602]⟩,⟨2,0xb4ebb2863cdc1444,0x111011000211,[.raw 2 0x3575ff5 23 0x322f192d022b192802260a1c0a1b0a19140e6413012c02]⟩,⟨2,0xbc47a16570a458,0x111011020011,[.raw 2 0x3575ff5 19 0x52f052d0220021d02190218020d0a0f012c02]⟩,⟨2,0xafebb4da88926464,0x112101010001,[.raw 2 0x35dddfd 11 0x137021939012b01271907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1515.length) := [(0x5199df46f46bed5794,3,44),(0x388b69f27665cfa624,7,50),(0x186fb921d360757ec,12,14),(0x26710dfdc6d2f0882c,12,35),(0x595461c4362848da,12,38),(0x96fb7399f1959de1e,12,44),(0xadb6d9b2347f7bf58,12,52),(0x12aed2d75c710f8f0,13,43),(0xfc7bb70d6674aa0c4,13,44),(0x7ad11b75cad2ee000,13,45),(0xce89df31c5d05ab4,13,57),(0x9ce348b95e43aa4f0,14,35),(0x4ca894ce5efc95d4,14,39),(0x6b1b63f73731456ec,14,47),(0x447bd7f066908d610,16,47),(0x2ab0658acd609d50,18,47),(0x5501dcaa359ebde,21,47),(0x3dd93eaa9bfb20444,22,47),(0x1e617715acd506d7c,22,52),(0x4f501020b700ea92a,23,50),(0x648668977201295a,24,43),(0x66c294d0f623d86d2,24,56),(0x1347310b84fe129e8,25,25),(0x4a03050f25fac9000,25,50),(0x4638980fc1046f392,25,51),(0x99a0e36ed3e4f3be8,25,54),(0x173a1513bb2e9976,29,43),(0x3c65e072f48d2a6d0,29,46),(0x54ca214135023bdc2,29,56),(0x26d0da8dea14f6d70,30,50),(0x73fef73165ec918,31,50),(0x28ce3f92e1b8e541c,31,56),(0x41c09a69e4425046,32,39),(0x60d35fcebe3968ede,32,47),(0x28c89c07603caa420,32,49),(0x42d025d6ca0361f1c,32,56),(0x371858be339be8a64,33,47),(0x10f332c2bb7e6a0f8,35,35),(0x4dd7924d2204d32e,35,39),(0x2ea6d6b9c736058dfa,35,44),(0x6bf1e585b35f95f8e,35,52),(0x2317aa854eed2606,36,38),(0x22e7cdd0f58f41766,36,43),(0xb39ff9295535296a2,36,56),(0xb144cc1891c3c98d,37,45),(0x638bcfd542a1b22,38,39),(0x73723a34e390c9a,38,43),(0x4b329f7afd247f3,38,45),(0x2d6c173c093f8527,38,49),(0x91fb59c646b2ee79,38,50),(0xcf9f065f654b3554,39,40),(0xe3e49e4dce10754,39,43),(0x7300498550ade93f,39,44),(0x4d2d958998f55f87,39,45),(0x86e5ea1a6841459a,39,47),(0x4a5a47c83f9fe8b,39,53),(0x4cf0a385b42ba8bab,40,51),(0x1b7b188e31e587a,41,43),(0x12866d310f294cc9,43,43),(0x950d1a5b007a4eba,43,44),(0x676a1e540eec23cf,43,49),(0x147ac1d3bf32115fb,43,50),(0x857e6f5a13e8522,43,51),(0x106e0945111a79002,43,52),(0x10a980c9baae9bc95a,44,44),(0x65b9dbc86a06f36cc,44,47),(0xd5f6e6f70206efee4,44,52),(0xe91d42cc72567f209,46,49),(0x6ebffcd9669124d2c,46,56),(0xaa9a6f4fedf2b4372,49,55),(0x7025c911ea790e347,50,50),(0xae1fc982f4c7c9a0a,50,51),(0x24321f5bba647d191,50,52),(0x13f69df75f220b826f,50,54),(0x254f83517a6e8ff20,54,54),(0xda44a7e96d68de7cf,55,56)]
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
theorem conclusion : AffineWireTree.Solves t1515 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1515

namespace W113Vega13.C04.N1516
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1516
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1516.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4bfa2a0655350a9def468,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c02322f192d022b192802260a1c0a1b0a19140e6413]⟩,⟨2,0x2f49b233596bba627b7ce,0x1100100121100,[.raw 2 0x17df75f 10 0x12c020b040134020704]⟩,⟨2,0x424dfb2a7b5ab8d1b4c6a,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x4ad8e534cc65948ff1642,0x120010000111,[.raw 2 0x37f7fd5 12 0x12f020134012c0125020308]⟩,⟨2,0x6d4c3586b80272b82fc0a,0x110020000111,[.raw 2 0x35fffd5 8 0x12f020133020604]⟩,⟨2,0x12d91f4a25893921c8b32,0x110010000112,[.raw 2 0x35f7fd7 29 0x12f0201af340196321930192c062b01270a2150170a16018c12039015]⟩,⟨2,0x632c86c5d34d599b46252,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020134020b04]⟩,⟨2,0x1d29cb9d05cf6bf036f48,0x1021101111000,[.raw 2 0x1f5d57f 12 0x134012c0125020308012f02]⟩,⟨2,0x12fb240116445b99ca5da,0x1001101111002,[.raw 2 0x1f5d57f 29 0x1af340196321930192c062b01270a2150170a16018c12039015012f02]⟩,⟨2,0x4338e9cd8f13489ba618a,0x111011200011,[.raw 2 0x3575ff5 28 0x642e01c82d032b042a0429192801fa230a1d141c1e1902ac15012c02]⟩,⟨2,0x246c7012a7cc73e0f6d5c,0x110211001110,[.raw 2 0x35f5f57 13 0x192d012b012632241909013102]⟩,⟨2,0x52d14f57cd8ecb46a97c,0x121011001011,[.raw 2 0x3775f75 12 0x12d020134012f022c012508]⟩,⟨2,0xebe9db25fc743ae95c64,0x110110201100,[.raw 2 0x35d7f5f 35 0x12e02030401e1343231192c082b012a0227642401fa235a195a120a1001fa0c03a919]⟩,⟨2,0x37cae1db3576d15ed8838,0x121001010011,[.raw 2 0x377ddf5 8 0x134020b04013202]⟩,⟨2,0x27d356b68e5b48dd5892c,0x111001020011,[.raw 2 0x357dff5 10 0x134020b04012c020704]⟩,⟨2,0x272c67c361d6c3cab4a42,0x1001001210011,[.raw 2 0x1f7ddf5 35 0x1e1343231192c082b012a0227642401fa235a195a120a1001fa0c03a919012e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1516.length) := [(0x1f423d86a18faddebc6dc,12,14),(0x226658d987ce094dc2a80,12,18),(0x37c0fbcf4dece2bf4c7e8,13,14),(0x7fba6e033dc7ed405dd84,13,35),(0xa6dc1962375cdb58c51e,13,43),(0x24040a5a53e29f6c4d80e,13,52),(0x13b5087b3e66edd8bb64a0,14,35),(0x127133ac5d49664ee531c,14,39),(0x256553da4f80f8b103a86c,15,44),(0xa49897478363e4d3c09c,16,18),(0x2a23416996e3e6cdaacb8,16,31),(0x1913452e94b1a65568d184,16,35),(0x64e38304d0c606986954,17,43),(0xa3b375c8ee87509f2ca0,17,52),(0x56e29a6ebe8c42fd5571c,18,18),(0x3eb4eabf09fc2e2fbcd80,18,19),(0xe5aeb7d49ce81cba2b5c0,18,35),(0xc72b3750cc116b33e82,18,43),(0x16bbf9595e66ca5e6baee6,18,52),(0xdb4948ea38af8d07f2f6,19,43),(0x56b8c724183ab6722dc,20,45),(0x39fe3f57bab65ef66e2e,21,45),(0xb19320dbd1838bb7b1448,21,51),(0x4d0f65408ef80db12c04,22,25),(0x243adaac43c8a14682634,22,36),(0xf214913daa7288243905e,22,45),(0x5f2f866cfc95e0c3cc228,23,25),(0x3b99ab690c65a8a3616,23,39),(0x7602eda96fc86748a0f8,23,43),(0x12b1612ba5df0e389842f4,23,51),(0x99978b689dc621c5e17ec,24,35),(0x4c77a8fae5e256a1ace4,24,39),(0x856ede7378d2843ca1de,24,43),(0xba09af49833f649819240,24,52),(0x27668dd3574b7a5805e6,25,43),(0xe7ec1a092ac131bf625a0,25,44),(0x130984240e1d74996f301c,25,50),(0x2421d56dde8abb10de480c,25,52),(0x41d23ece65426ac836d48,27,52),(0x16edc5f90060c4b64b1a50,28,36),(0x3adc7973af16652cc6100,29,29),(0x734d1a9134c19baf3ce30,29,32),(0xacd5f7a40c0da952a6912,29,40),(0xd6136feea4ca90eb1962,29,43),(0xa7861e024c9142398e682,29,46),(0x5facde41820f2389a2d4,29,47),(0x369514e9fa68cc8725284,30,36),(0x3f3ecef0d530c081aa192,30,44),(0x85a839d7de6fa92281dae,30,50),(0x64b4574b3f40528f18d04,31,35),(0x158b121f6fdb040b67990a,31,52),(0x1a9a5c3a65ce2309c50c0,32,32),(0x4baf03b0d9d36d38be008,32,51),(0x285fd2d1eaea1be14406c,33,35),(0x2084e7c765b1f1382d0ec0,33,45),(0x5cd7e89b145ecbece1404,33,47),(0xb92fc7bef5eeee1f7528,35,39),(0x355a86e4cf5af22bd6a68,35,42),(0x5835115e4504177b08254,36,42),(0x6b7a3797829e206175,38,38),(0xa79595109870ea2ebe3,38,39),(0x2796089d04b2b228c301,38,44),(0x15d3731a4a1e2feb0e0a7,38,52),(0x38181ab5faae86819e4e0,39,40),(0x2a8407fb3a1750409690,39,43),(0x2365be17e1380bcf325c,39,45),(0x17ac21941512a6b39a1c8,39,47),(0x126f1c5706f3d33964923,39,50),(0x2877e2502a4302d1a52d,40,41),(0x28e7d8f9a080fe2a82ac3a,40,51),(0x474a83caa25084ebd7afd,41,45),(0x14673e7a815b61d8e2d97,41,52),(0xe23f53d5bc236ff63cf,42,44),(0x311d31ee6da489662c22,42,47),(0x633edaf07e0d44b96b6,43,43),(0x14c20ee7f2723396f1d839,50,51)]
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
theorem conclusion : AffineWireTree.Solves t1516 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1516

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve1516 : AffineWireTree.Solves t1516 goal := N1516.conclusion
theorem solve1515 : AffineWireTree.Solves t1515 goal := N1515.conclusion
theorem solve1514 : AffineWireTree.Solves t1514 goal := N1514.conclusion
theorem solve1513 : AffineWireTree.Solves t1513 goal := AffineWireTree.combine t1513 l1513 goal solve1514 solve1515
theorem solve1512 : AffineWireTree.Solves t1512 goal := N1512.conclusion
theorem solve1511 : AffineWireTree.Solves t1511 goal := AffineWireTree.combine t1511 l1511 goal solve1512 solve1513
theorem solve1510 : AffineWireTree.Solves t1510 goal := N1510.conclusion
theorem solve1509 : AffineWireTree.Solves t1509 goal := AffineWireTree.combine t1509 l1509 goal solve1510 solve1511
theorem solve1508 : AffineWireTree.Solves t1508 goal := N1508.conclusion
theorem solve1507 : AffineWireTree.Solves t1507 goal := AffineWireTree.combine t1507 l1507 goal solve1508 solve1509
theorem solve1506 : AffineWireTree.Solves t1506 goal := N1506.conclusion
theorem solve1505 : AffineWireTree.Solves t1505 goal := AffineWireTree.combine t1505 l1505 goal solve1506 solve1507
theorem solve1504 : AffineWireTree.Solves t1504 goal := AffineWireTree.combine t1504 l1504 goal solve1505 solve1516
theorem solve1503 : AffineWireTree.Solves t1503 goal := N1503.conclusion
theorem solve1502 : AffineWireTree.Solves t1502 goal := N1502.conclusion
theorem solve1501 : AffineWireTree.Solves t1501 goal := AffineWireTree.combine t1501 l1501 goal solve1502 solve1503
theorem solve1500 : AffineWireTree.Solves t1500 goal := AffineWireTree.combine t1500 l1500 goal solve1501 solve1504
theorem solve1499 : AffineWireTree.Solves t1499 goal := N1499.conclusion
theorem solve1498 : AffineWireTree.Solves t1498 goal := N1498.conclusion
theorem solve1497 : AffineWireTree.Solves t1497 goal := AffineWireTree.combine t1497 l1497 goal solve1498 solve1499
theorem solve1496 : AffineWireTree.Solves t1496 goal := N1496.conclusion
theorem solve1495 : AffineWireTree.Solves t1495 goal := AffineWireTree.combine t1495 l1495 goal solve1496 solve1497
theorem solve1494 : AffineWireTree.Solves t1494 goal := N1494.conclusion
theorem solve1493 : AffineWireTree.Solves t1493 goal := AffineWireTree.combine t1493 l1493 goal solve1494 solve1495
theorem solve1492 : AffineWireTree.Solves t1492 goal := N1492.conclusion
theorem solve1491 : AffineWireTree.Solves t1491 goal := AffineWireTree.combine t1491 l1491 goal solve1492 solve1493
theorem solve1490 : AffineWireTree.Solves t1490 goal := AffineWireTree.combine t1490 l1490 goal solve1491 solve1500
theorem solve1489 : AffineWireTree.Solves t1489 goal := N1489.conclusion
theorem solve1488 : AffineWireTree.Solves t1488 goal := N1488.conclusion
theorem solve1487 : AffineWireTree.Solves t1487 goal := AffineWireTree.combine t1487 l1487 goal solve1488 solve1489
theorem solve1486 : AffineWireTree.Solves t1486 goal := N1486.conclusion
theorem solve1485 : AffineWireTree.Solves t1485 goal := N1485.conclusion
theorem solve1484 : AffineWireTree.Solves t1484 goal := AffineWireTree.combine t1484 l1484 goal solve1485 solve1486
theorem solve1483 : AffineWireTree.Solves t1483 goal := N1483.conclusion
theorem solve1482 : AffineWireTree.Solves t1482 goal := N1482.conclusion
theorem solve1481 : AffineWireTree.Solves t1481 goal := AffineWireTree.combine t1481 l1481 goal solve1482 solve1483
theorem solve1480 : AffineWireTree.Solves t1480 goal := AffineWireTree.combine t1480 l1480 goal solve1481 solve1484
theorem solve1479 : AffineWireTree.Solves t1479 goal := N1479.conclusion
theorem solve1478 : AffineWireTree.Solves t1478 goal := N1478.conclusion
theorem solve1477 : AffineWireTree.Solves t1477 goal := AffineWireTree.combine t1477 l1477 goal solve1478 solve1479
theorem solve1476 : AffineWireTree.Solves t1476 goal := N1476.conclusion
theorem solve1475 : AffineWireTree.Solves t1475 goal := AffineWireTree.combine t1475 l1475 goal solve1476 solve1477
theorem solve1474 : AffineWireTree.Solves t1474 goal := N1474.conclusion
theorem solve1473 : AffineWireTree.Solves t1473 goal := AffineWireTree.combine t1473 l1473 goal solve1474 solve1475
theorem solve1472 : AffineWireTree.Solves t1472 goal := N1472.conclusion
theorem solve1471 : AffineWireTree.Solves t1471 goal := AffineWireTree.combine t1471 l1471 goal solve1472 solve1473
theorem solve1470 : AffineWireTree.Solves t1470 goal := AffineWireTree.combine t1470 l1470 goal solve1471 solve1480
theorem solve1469 : AffineWireTree.Solves t1469 goal := N1469.conclusion
theorem solve1468 : AffineWireTree.Solves t1468 goal := AffineWireTree.combine t1468 l1468 goal solve1469 solve1470
theorem solve1467 : AffineWireTree.Solves t1467 goal := AffineWireTree.combine t1467 l1467 goal solve1468 solve1487
theorem solve1466 : AffineWireTree.Solves t1466 goal := N1466.conclusion
theorem solve1465 : AffineWireTree.Solves t1465 goal := AffineWireTree.combine t1465 l1465 goal solve1466 solve1467
theorem solve1464 : AffineWireTree.Solves t1464 goal := AffineWireTree.combine t1464 l1464 goal solve1465 solve1490
theorem solve1463 : AffineWireTree.Solves t1463 goal := N1463.conclusion
theorem solve1462 : AffineWireTree.Solves t1462 goal := N1462.conclusion
theorem solve1461 : AffineWireTree.Solves t1461 goal := N1461.conclusion
theorem solve1460 : AffineWireTree.Solves t1460 goal := AffineWireTree.combine t1460 l1460 goal solve1461 solve1462
theorem solve1459 : AffineWireTree.Solves t1459 goal := AffineWireTree.combine t1459 l1459 goal solve1460 solve1463
theorem solve1458 : AffineWireTree.Solves t1458 goal := N1458.conclusion
theorem solve1457 : AffineWireTree.Solves t1457 goal := AffineWireTree.combine t1457 l1457 goal solve1458 solve1459
theorem solve1456 : AffineWireTree.Solves t1456 goal := N1456.conclusion
theorem solve1455 : AffineWireTree.Solves t1455 goal := AffineWireTree.combine t1455 l1455 goal solve1456 solve1457
theorem solve1454 : AffineWireTree.Solves t1454 goal := AffineWireTree.combine t1454 l1454 goal solve1455 solve1464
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
    have v1453 : Valid t1453 x := by
      refine push_valid 38 t1039 ⟨negLinear l1039, true⟩ x v1039 ?_
      change 0 < evalLinear (negLinear l1039) x
      rw [evalLinear_neg, e1039]
      exact neg_pos.mpr (hneg 4699 (by decide))
    have e1453 : evalLinear l1453 x = signedMass w 3207 := eval_mask w 3207 l1453 (by decide +kernel)
    have v1454 : Valid t1454 x := by
      refine push_valid 38 t1453 ⟨l1453, false⟩ x v1453 ?_
      change 0 ≤ evalLinear l1453 x
      rw [e1453]
      exact hpos 3207 (by decide)
    exact solve1454 x (fun j => hw.nonneg _) (weights_mass w hw) v1454
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
