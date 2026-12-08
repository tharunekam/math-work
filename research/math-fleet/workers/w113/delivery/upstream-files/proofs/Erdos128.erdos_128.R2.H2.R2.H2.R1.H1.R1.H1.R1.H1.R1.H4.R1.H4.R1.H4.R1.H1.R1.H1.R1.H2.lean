import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
def t15749 := AffineClosure.positive t15748 l15748
def l15749 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t15750 := AffineClosure.positive t15749 l15749
def l15750 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15751 := AffineClosure.positive t15750 l15750
def l15751 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15752 := AffineClosure.positive t15751 l15751
def l15752 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15753 := AffineClosure.positive t15752 l15752
def l15753 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15873 := AffineClosure.negative t15753 l15753
def l15873 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,-1,1,-1,1,1,1]
def t15874 := AffineClosure.positive t15873 l15873
def l15874 : Linear 13 := ![-1,1,-1,1,-1,1,-1,1,-1,-1,1,1,1]
def t15875 := AffineClosure.positive t15874 l15874
def t15876 := AffineClosure.negative t15874 l15874
def l15876 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t15877 := AffineClosure.positive t15876 l15876
def l15877 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t15878 := AffineClosure.positive t15877 l15877
def t15879 := AffineClosure.negative t15877 l15877
def l15879 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t15880 := AffineClosure.positive t15879 l15879
def l15880 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t15881 := AffineClosure.positive t15880 l15880
def l15881 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t15882 := AffineClosure.positive t15881 l15881
def t15883 := AffineClosure.negative t15881 l15881
def l15883 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1,1]
def t15884 := AffineClosure.positive t15883 l15883
def t15885 := AffineClosure.negative t15883 l15883
def t15886 := AffineClosure.negative t15880 l15880
def t15887 := AffineClosure.negative t15879 l15879
def l15887 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t15888 := AffineClosure.positive t15887 l15887
def t15889 := AffineClosure.negative t15887 l15887
def l15889 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t15890 := AffineClosure.positive t15889 l15889
def l15890 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15891 := AffineClosure.positive t15890 l15890
def t15892 := AffineClosure.negative t15890 l15890
def t15893 := AffineClosure.negative t15889 l15889
def t15894 := AffineClosure.negative t15876 l15876
def l15894 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t15895 := AffineClosure.positive t15894 l15894
def t15896 := AffineClosure.negative t15894 l15894
def l15896 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15897 := AffineClosure.positive t15896 l15896
def l15897 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t15898 := AffineClosure.positive t15897 l15897
def l15898 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t15899 := AffineClosure.positive t15898 l15898
def t15900 := AffineClosure.negative t15898 l15898
def t15901 := AffineClosure.negative t15897 l15897
def l15901 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t15902 := AffineClosure.positive t15901 l15901
def t15903 := AffineClosure.negative t15901 l15901
def t15904 := AffineClosure.negative t15896 l15896
def l15904 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t15905 := AffineClosure.positive t15904 l15904
def l15905 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t15906 := AffineClosure.positive t15905 l15905
def l15906 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t15907 := AffineClosure.positive t15906 l15906
def t15908 := AffineClosure.negative t15906 l15906
def t15909 := AffineClosure.negative t15905 l15905
def t15910 := AffineClosure.negative t15904 l15904
def t15911 := AffineClosure.negative t15873 l15873
def l15911 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1]
def t15912 := AffineClosure.positive t15911 l15911
def l15912 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t15913 := AffineClosure.positive t15912 l15912
def t15914 := AffineClosure.negative t15912 l15912
def l15914 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t15915 := AffineClosure.positive t15914 l15914
def t15916 := AffineClosure.negative t15914 l15914
def t15917 := AffineClosure.negative t15911 l15911
def l15917 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t15918 := AffineClosure.positive t15917 l15917
def l15918 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t15919 := AffineClosure.positive t15918 l15918
def t15920 := AffineClosure.negative t15918 l15918
def l15920 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t15921 := AffineClosure.positive t15920 l15920
def t15922 := AffineClosure.negative t15920 l15920
def l15922 : Linear 13 := ![1,-1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1]
def t15923 := AffineClosure.positive t15922 l15922
def l15923 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t15924 := AffineClosure.positive t15923 l15923
def t15925 := AffineClosure.negative t15923 l15923
def l15925 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t15926 := AffineClosure.positive t15925 l15925
def t15927 := AffineClosure.negative t15925 l15925
def t15928 := AffineClosure.negative t15922 l15922
def t15929 := AffineClosure.negative t15917 l15917
end W113Vega13.C00

namespace W113Vega13.C00.N15875
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15875
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15875.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1b150,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0x2915b,0x210010000111,[.raw 2 0x3df7fd5 8 0x133020134020c04]⟩,⟨2,0x1ef0d,0x110020000111,[.raw 2 0x35fffd5 23 0x1330205360f340531052f0a2b0a240219081814061413]⟩,⟨2,97371,0x1010010001211,[.raw 2 0x1df7f75 10 0x1310201340130012c06]⟩,⟨2,25820,0x100120111100,[.raw 2 0x37df55f 23 0x5360a3405330f32052f0a2c0a24021908181413012b02]⟩,⟨2,6551,0x1011021000011,[.raw 2 0x1d7dff5 23 0x12b0205360a3405330f32052f0a2c0a24021908181413]⟩,⟨2,0x33b8f,0x110101010002,[.raw 2 0x35dddff 23 0x12f0205360a341931142e052b02180213021204111913]⟩,⟨2,0x1b938,0x1001010101112,[.raw 2 0x1f77757 23 0x5360a341931142e052b02180213021204111913012f02]⟩,⟨2,0x220f3,0x1000120111100,[.raw 2 0x1fdf55f 25 0x53605340f31052f0a2c0a2402190818141101340133012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15875.length) := [(22068,0,0),(43435,0,1),(43370,0,2),(44457,0,3),(42713,0,4),(44461,0,5),(43209,0,6),(43279,0,7),(44137,0,8),(44622,0,9),(44590,0,10),(44568,0,11),(44688,0,12),(0x27ac5,1,1),(43696,1,2),(43911,1,3),(45071,1,4),(43183,1,5),(44223,1,6),(45202,1,7),(45218,1,8),(43414,1,9),(43828,1,10),(43531,1,11),(43310,1,12),(0x36845,1,13),(0xff521,1,17),(0xb7897,1,24),(0x1d407,1,35),(47395,1,39),(0x1425b0,1,44),(0x52417,1,51),(22404,2,2),(43790,2,3),(43690,2,4),(44643,2,5),(45338,2,6),(45003,2,7),(43677,2,8),(43492,2,9),(44087,2,10),(43195,2,11),(43013,2,12),(21950,3,3),(44353,3,4),(43868,3,5),(43769,3,6),(43770,3,7),(43901,3,8),(43993,3,9),(43905,3,10),(43997,3,11),(44034,3,12),(21720,4,4),(43665,4,5),(43992,4,6),(44813,4,7),(45379,4,8),(44108,4,9),(44416,4,10),(44281,4,11),(44076,4,12),(22265,5,5),(44212,5,6),(43196,5,7),(42779,5,8),(44232,5,9),(43852,5,10),(44173,5,11),(44315,5,12),(22595,6,6),(44408,6,7),(43305,6,8),(43827,6,9),(43664,6,10),(43848,6,11),(43787,6,12),(21912,7,7),(43757,7,8),(44148,7,9),(43260,7,10),(44679,7,11),(44583,7,12),(0xc96c0,7,49),(22307,8,8),(44083,8,9),(43426,8,10),(44542,8,11),(44539,8,12),(21861,9,9),(44187,9,10),(43440,9,11),(43483,9,12),(21852,10,10),(44319,10,11),(44440,10,12),(21548,11,11),(43051,11,12),(21506,12,12),(6307,13,36),(0x28b2c,13,46),(0x2f621,15,49),(0x1e621,17,54),(22827,18,25),(71451,18,43),(7352,18,49),(0x4db5a,18,54),(27922,19,49),(34632,19,54),(12865,20,24),(0x39cd6,23,49),(64979,24,24),(32596,24,25),(87224,24,32),(0x14936a,24,36),(9191,24,39),(0x54acc,24,46),(0x7ec71,24,52),(0x27757,24,54),(51599,25,26),(98033,25,29),(0xb333a,25,34),(85545,25,35),(0x5cdd1,25,49),(0x2b75b,25,53),(0x1a80d,26,49),(0x20c9f3,29,36),(5377,29,39),(98918,29,43),(43285,29,50),(0x65f78,29,51),(0xd2c96,29,52),(8044,29,54),(0x5d788,30,49),(0x12acc8,32,36),(21800,32,39),(0x80689,32,46),(50628,32,52),(0x22c66,33,54),(0x7635d,35,36),(0x1dd45,35,39),(0x25e965,35,49),(0x5aa374,35,52),(0x15d188,36,43),(0xc5320,36,47),(0x6a585,36,54),(1262,39,39),(12273,39,48),(18378,39,51),(0x1394b1,43,43),(0x101a45,43,46),(0x4b060,43,50),(0x71ee3,43,51),(0xfe422,43,52),(0x13bb02,46,51),(0xe7010,46,54),(0x4ddce,47,52),(0x12c397,47,54),(0x60552,48,54),(0x976f6,49,52),(0x13a408,49,54),(0x19350,51,51),(0x49955,51,53),(0x11be50,51,54),(0x70263,52,52),(0x8a85b,52,53),(0x245b1,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(617,![5,-19,-26,3,-10,17,6,36,24,-20,20,-37,-40]),(324,![40,-38,-24,4,-12,15,-28,-30,-15,8,9,1,8]),(56,![1,3,-4,0,3,-3,-4,0,4,0,0,1,1]),(159,![13,27,-40,3,32,-33,-36,1,40,-1,-2,6,6]),(77976,![2,3,-3,-3,2,3,2,3,-4,2,-4,-4,3])]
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
theorem conclusion : AffineWireTree.Solves t15875 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15875

namespace W113Vega13.C00.N15878
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15878
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15878.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x21fd9,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,16702,0x1011012001011,[.raw 2 0x1d77f75 10 0x1340131012b06012c02]⟩,⟨2,85691,0x110010000211,[.raw 2 0x35f7ff5 14 0x133020138013602340131020c0a]⟩,⟨2,6861,0x110010001211,[.raw 2 0x35f7f75 12 0x13202013801360134020c08]⟩,⟨2,0x3bf13,0x210010000111,[.raw 2 0x3df7fd5 8 0x133020134020c04]⟩,⟨2,76289,0x120101010001,[.raw 2 0x37dddfd 12 0x12f02013802340131013008]⟩,⟨2,93096,0x120101011001,[.raw 2 0x37ddd7d 14 0x1340131012f0601380134013006]⟩,⟨2,61268,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201340131012e020c08]⟩,⟨2,40568,0x1021010101110,[.raw 2 0x1f77757 12 0x13802340131013008012f02]⟩,⟨2,9393,0x1010010200110,[.raw 2 0x1df7fd7 23 0x1380228340532052f232e01280c21021c021710125013]⟩,⟨2,80443,0x1010010201110,[.raw 2 0x1df7f57 35 0x1380134013106193619354b341933322f01962e642c01290428281d0a193c1202c519]⟩,⟨2,7874,0x2110100100100,[.raw 2 0x35df7df 10 0x1350201370134013106]⟩,⟨2,54980,0x2110100101100,[.raw 2 0x35df75f 10 0x1350134013106013702]⟩,⟨2,82086,0x2001011010011,[.raw 2 0x3f75df5 10 0x1370201350134013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15878.length) := [(1452,0,0),(1807,0,1),(2702,0,2),(2786,0,3),(2347,0,4),(3517,0,5),(2875,0,6),(3261,0,7),(2674,0,8),(2406,0,9),(3094,0,10),(2410,0,11),(2371,0,12),(1616,1,1),(3369,1,2),(2929,1,3),(3212,1,4),(2488,1,5),(2546,1,6),(2708,1,7),(3379,1,8),(2705,1,9),(3245,1,10),(2463,1,11),(2554,1,12),(40271,1,38),(28144,1,39),(0xb0584,1,53),(1375,2,2),(2883,2,3),(3093,2,4),(2241,2,5),(2439,2,6),(2985,2,7),(3161,2,8),(3159,2,9),(2828,2,10),(2609,2,11),(2685,2,12),(1406,3,3),(2711,3,4),(2790,3,5),(2829,3,6),(2796,3,7),(2839,3,8),(2851,3,9),(2804,3,10),(2791,3,11),(2780,3,12),(51613,3,29),(10722,3,39),(1637,4,4),(2684,4,5),(2512,4,6),(2232,4,7),(3048,4,8),(2666,4,9),(3077,4,10),(2907,4,11),(2854,4,12),(1186,5,5),(3416,5,6),(3290,5,7),(2722,5,8),(3114,5,9),(2785,5,10),(2644,5,11),(2638,5,12),(1125,6,6),(2728,6,7),(2935,6,8),(2779,6,9),(3007,6,10),(2943,6,11),(2962,6,12),(1206,7,7),(2310,7,8),(2854,7,9),(2069,7,10),(3542,7,11),(3508,7,12),(1306,8,8),(2862,8,9),(2402,8,10),(3314,8,11),(3276,8,12),(1390,9,9),(2742,9,10),(2864,9,11),(2828,9,12),(1222,10,10),(3488,10,11),(3459,10,12),(996,11,11),(1948,11,12),(42975,11,29),(943,12,12),(0x27420,13,46),(0x8bb0b,13,49),(0x30a23,15,49),(0x7af39,18,52),(0x4fae9,18,55),(0x42071,18,56),(0x30eab,20,49),(0x1d943,20,50),(46901,21,52),(11114,22,51),(0x4036a,22,52),(0x44ec3,24,36),(3592,24,39),(0x2a89e,24,51),(59134,25,43),(19825,27,52),(0x578d2,28,51),(0x37b49,28,52),(0xfe010,29,36),(2092,29,38),(21771,29,39),(8773,29,40),(0x914fd,29,44),(0x3652c,29,47),(0x6638b,29,50),(0x741e6,29,55),(0x40cbf,31,49),(0x49ef7,31,50),(19432,31,52),(0xbae85,31,56),(0x7e2aa,33,52),(26005,34,39),(44568,36,38),(0x6f1e7,36,43),(0x76d8a,36,48),(0x2df2f,36,56),(419,39,39),(8298,39,46),(69540,39,48),(81342,39,52),(3152,39,53),(44281,39,56),(17027,40,46),(25916,40,51),(30569,41,49),(0xb7617,43,55),(0x56f19,44,56),(0xb455a,46,50),(0x1ac98,46,51),(75863,46,52),(0x14622c,46,55),(0x125d77,46,56),(0xa60da,47,50),(66671,50,50),(0x96c59,51,54),(0x809ec,52,53),(0x1b72e1,52,54),(0x3821f,53,55),(3879,53,56),(0x4d75b,54,55),(0x8e391,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16573,![1,2,1,0,0,1,-1,-3,-2,1,-3,4,4]),(699,![11,20,7,0,-3,8,-13,-32,-17,6,-25,40,40]),(939,![19,-8,-40,0,-14,21,-33,12,5,15,11,3,3]),(289,![23,12,-26,0,31,23,16,-4,-31,-40,-6,-9,-9]),(108,![31,0,-13,0,19,-40,4,-4,13,11,-8,1,1]),(6149,![3,-4,-4,0,-3,3,0,3,-1,0,0,-1,-1]),(246,![33,-40,-35,0,-30,30,2,28,-14,0,3,-5,-5]),(174,![6,15,-5,0,-18,13,-35,-10,-6,35,-17,40,40]),(122,![6,26,-40,0,23,22,3,-29,-18,-31,36,11,11]),(708,![31,21,-27,0,16,-40,34,12,-16,28,-14,2,2])]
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
theorem conclusion : AffineWireTree.Solves t15878 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15878

namespace W113Vega13.C00.N15882
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15882
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15882.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x612aa69e22b7397be7a,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b02012c020c020306]⟩,⟨2,0xb7953c06bcd940fd3ae,0x21011000011,[.raw 2 0x3f75ff5 10 0x13b0201350204020306]⟩,⟨2,0x7585c55446f6a2c6f24,0x1020110101100,[.raw 2 0x1fd775f 25 0xf3b05390f35053114240a230220061802101e031415013a02]⟩,⟨2,0x15dc6b95cc157e8d88c,0x1001010110002,[.raw 2 0x1f775ff 20 0x139022204013b013801350131012c020302010e]⟩,⟨2,0xa0b0446785eeeee1f0,0x1001010210001,[.raw 2 0x1f77dfd 16 0x139022204013b0135012c040302010a]⟩,⟨2,0x54f3ea8b5a09d6c7c2a,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x9a13912b5435224c1a,0x110101010012,[.raw 2 0x35dddf7 14 0x13a02240401390135012e040308]⟩,⟨2,0x834e9e7977b4dc4ac14,0x110120101100,[.raw 2 0x35df75f 25 0xf3b05390f350f34143214240a230220061802101415013702]⟩,⟨2,0x37c1aacf51e429224a8,0x11011000012,[.raw 2 0x3d75ff7 14 0x13b0201380131012c0222020c0a]⟩,⟨2,0xfd8b2ca39cea14a63e,0x1120100111100,[.raw 2 0x17df55f 10 0x1350204020306013b02]⟩,⟨2,0x38db3ef93cbee48908e,0x1001010100102,[.raw 2 0x1f777df 16 0x1390135012e020308013a0224020306]⟩,⟨2,0x5c6e7742336c9dbceb4,0x1001010101102,[.raw 2 0x1f7775f 14 0x1390135012e040308013a022404]⟩,⟨2,0x87295dfe9270cea5ce,0x110101000102,[.raw 2 0x35ddfdf 18 0x13b013801350131012c0a01370222020306]⟩,⟨2,0xb9e1aee2ea922de98cc,0x110101001102,[.raw 2 0x35ddf5f 18 0x13b013801350131012c02030c0137022204]⟩,⟨2,0xb7f2de43d48f8a5c364,0x121001010011,[.raw 2 0x377ddf5 25 0x13a020f3b05390f35053114240a230220061802101e031415]⟩,⟨2,0xb3de235385f646d9320,0x1001021010001,[.raw 2 0x1f7ddfd 17 0x1390205320a22041e021d021802100f0d]⟩,⟨2,0x37019608784fe4a28e,0x1001012010011,[.raw 2 0x1f77df5 12 0x13702013b0135012c040308]⟩,⟨2,0x4e25a2d46ce821dec8a,0x210010000111,[.raw 2 0x3df7fd5 8 0x133020134020c04]⟩,⟨2,0xd0ba9f8d7ae9b67daac,0x2010010001111,[.raw 2 0x3df7f55 10 0x1310201370135013406]⟩,⟨2,0x67e7667cf3525314f0,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,0x45145a6a8cca1b8d8de,0x1010010001211,[.raw 2 0x1df7f75 35 0x13102643a1939323632354b34193302de2e03a92c03270c26781d1e1801821106b91b]⟩,⟨2,0x377717ec93f186c2b1e,0x1100100111102,[.raw 2 0x17df55f 14 0x1380131012c0222020c0a013b02]⟩,⟨2,0x12749718bcc3d375658,0x1010020001111,[.raw 2 0x1dfff55 27 0x131020f3b0f3905351e340f33052f0a2c021d0419061808101917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15882.length) := [(0x173e32451f5e7fbe67b0,1,14),(0x3e3589c03652017262,1,38),(0x50b996990bb29d9cbae,1,39),(0x4dd94cfa8de5073e6c,1,42),(0x3ffd8a48166928bbbae,3,39),(0x6e9dc285e28ca266c50,3,40),(0x5a6a5c32989e095d32a,13,46),(0x139d847b9c0de6eb96e6,13,51),(0x28c1321d30888d558df2,15,56),(0x81bea80df29afdeceba,16,46),(0x249dc6451bcca01d30ac,16,49),(0x148a3bc85abda4da7b54,16,50),(0x1dd37f29b3c691a0f672,16,53),(0x786a8150df7948a7c6e,16,56),(0x9524e3b673635192a54,17,17),(0x66aaa2e7b0c2e40ee2c,17,44),(0x7221d7821a94592e588,18,25),(0xe718f7be6370efdf4ec,18,53),(0x36837e9a7e5694ae80d0,20,36),(0xba43e3293cf9d0cdb2,20,39),(0x21c546f1917e06203d7c,20,51),(0x756d8645eafb0c3315c,20,56),(0x1329fa405de6e56f3460,21,49),(0x39ec5abce62f104a7a64,24,35),(0xa8fb201e52d948412e,24,39),(0x37ad7713d390d90a926,24,44),(0x8540148305d4527ef52,24,46),(0xa318659dcb8624d5324,24,51),(0xa9929a9e076304ece5c,25,25),(0x56ff39f31d25be443fd4,25,34),(0x204ffe9d321c37ccc9aa,25,53),(0x1de601e5a0d79c638788,25,57),(0xda0c3e47803071e1fb2,26,57),(0x6c616252a91e91f2f86,27,52),(0x11501a774de136bfd6d4,28,36),(0x7c6b13806ca402e4c4,29,29),(0x15b7f197c92f4c139228,29,36),(0x5219c80cd6cc9b3104,29,39),(0x1beee4abd66eef52630c,29,44),(0xb2bb22ee99e36efe860,29,51),(0x3524b28c8865dcfe4ea4,29,56),(0x1b7c9a7b5361a30b0e9a,29,59),(0x233896539ded81be9c34,30,53),(0xdd9f672100838483852,32,44),(0x20ec7507a04063aa6cfc,32,49),(0x70822254204590f01ae,32,53),(0xcb55e626f7dcba8718c,32,56),(0x721a7236cade2df5ee,34,39),(0x1ced9ae1674df15eaba,34,40),(0x2ac91b152bfa4456c992,34,46),(0x58c229d0551ec98420e,34,50),(0x4d3c3f8be6e60f6da390,34,51),(0x2fccccebf9dfceeea22,35,39),(0x38315c8dc9dce6da526,36,40),(0x90e32a935626c62bdcb4,36,53),(0x2baed3e315d19b5a4cd,38,49),(0x2a350b5a0abdbc5ff02,39,46),(0x3cf1b40150fa8a8c1c9,39,52),(0x28a91718a6f20aae5bb,39,54),(0x7f2a241ba22bdbd5e0,40,49),(0x2b4d5bd310400221da0,40,50),(0x11cf87e2c724aafdf2a,40,59),(0xca5229f32916920a08,42,49),(0x2b19e126a447e26a9eb8,46,52),(0x12affe6be3140eb8df35,46,59),(0x463bba83457c9d290df,50,51),(0x3cbe8d8a5adc1475576b,51,51),(0x8506984e1279e1223401,55,58),(0x3b34e599114b536489e1,59,59)]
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
theorem conclusion : AffineWireTree.Solves t15882 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15882

namespace W113Vega13.C00.N15884
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15884
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15884.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2b46f2e43a8bbe06ebc8faae,0x110201010001,[.raw 2 0x35fddfd 27 0x12f020f3c053b0531142e0127142402190e180614280346013c17]⟩,⟨2,0x140de0d804d2371ee76fc388,0x1001010110002,[.raw 2 0x1f775ff 25 0x1390222040a3c0a31052e02210420021e021d0a030a010f13]⟩,⟨2,0x7c1f132c7061deabc88616e,0x2100100111100,[.raw 2 0x37df55f 6 0x13b02012b02]⟩,⟨2,0x6962500c05636dd0df4d7b6,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13b0201340133012b06]⟩,⟨2,0x222275b221e0db1f51734be,0x110101011002,[.raw 2 0x35ddd7f 29 0x12f0203044b3c4b3b4b354b314b3001e12e022a0327321a3c1903a915]⟩,⟨2,0xc0fa817b84e67e143cd8b6,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3c20a3d08d0a1dbe6c9b3ec,0x1001010101102,[.raw 2 0x1f7775f 27 0xf3c05320a31052f0a2e052b1e230220081814031415012f020104]⟩,⟨2,0xa6394f06c70e7c0fb538d78,0x1001010101112,[.raw 2 0x1f77757 25 0x53c053b19311e2e01270a1a02190216081214033c15012f02]⟩,⟨2,0xb325d465bec73a3faaa75cc,0x110101001112,[.raw 2 0x35ddf57 25 0xa3c0a31052e02210420021e021d0a030a010f130139022204]⟩,⟨2,0xfaf7d6ec75cc628be02a888,0x2001011010011,[.raw 2 0x3f75df5 8 0x137020135020304]⟩,⟨2,0xecf92788da94c3227fb800e,0x1001021010001,[.raw 2 0x1f7ddfd 17 0x1390205320a22041e021d021802100f0d]⟩,⟨2,0xd0079f3b7db8455fe4d8780,0x111001010012,[.raw 2 0x357ddf7 30 0x13a02503c05390f325031412e012801d22478231020201804173c037819]⟩,⟨2,0x45598381b48e87e906612a2,0x1001011010002,[.raw 2 0x1f75dff 25 0x139020a3c0a31052e1e2202210420021e021d0a030a010f15]⟩,⟨2,0xa048ca293c100cc923f8198,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x4f829a6006a6bdc22e4c9c8,0x1000110101102,[.raw 2 0x1fd775f 30 0x503c05390f325031412e012801d22478231020201804173c037819013a02]⟩,⟨2,0x5d5d7982f22c72d55dad2ac,0x1210010000111,[.raw 2 0x1df7fd5 25 0x53c0a3b05370a3519330f3102190210020e040d2815013402]⟩,⟨2,0xeb559e0578fa6c46094772,0x2010010001111,[.raw 2 0x3df7f55 10 0x1310201370135013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15884.length) := [(0x16c2a19fd7977f597d32444a,1,39),(0xe5529f97bd3745f62085dd4,3,38),(0x11dd0510e567400c81e74ea,3,40),(0x49655a4b4cf94446cd339576,13,60),(0x2473938be6592ed4a2d86e76,14,49),(0xd409aa516b9e3e5dbbffdf8,14,50),(0x1d59f750b99ab53191af8346,15,60),(0x2a5f148b6eea6b93807322b8,16,51),(0x10619f00d2b195db3e2b6b42,16,53),(0xb36454e14fc80f155cb3d4e,17,49),(0x4a7043c6b2b579a209ff2218,17,55),(0x20f499caad818a2a05c4b50,17,59),(0x30808a7fc316d144790c5ae,20,39),(0x61992e95f69aec7f304e8a8,20,51),(0x2e97b4a01d27100e5f61371c,21,35),(0x15a14633a2a9c1bda3bd8dba,21,57),(0xf2178d73bc2f28ff4725574,22,35),(0x6052cb538163c0d7495c434,24,39),(0x13f4a1fbfab210435a5286d0,24,53),(0x1fd9b2ba6dcc4b7ed3785a8,25,25),(0x23ade18dd36b7a337135ae46,25,57),(0x29ad93e557bb6f695d3854ca,25,58),(0x13e9fc0f2b004e3da56cf4ac,26,35),(0x419db001b68426756456f6e6,26,59),(0xaab222513c761fded9ba94,27,51),(0x42ad71191040fead58c725c,28,36),(0xd14b4941f99a54b49d17c5e,28,57),(0x4a535867b4db7d048134d0,29,30),(0xd1145c9e92501394d5873fc,29,31),(0x96a7eb64067be1d60152930,29,36),(0x114314fa2e3f6ee87a5de1aa,29,44),(0x4e168d6626d1caff083c8fc,29,57),(0x50540ab9946c053cc436970e,29,60),(0x30cc2edeab7450ac10b98a,30,39),(0x28066902edc944a1c171e94c,30,60),(0x17266be42e6803e8d062224,31,32),(0x1ba5ff6462100b56bb472bf6,31,49),(0x7d79184fbd41dd575a3f6d2,31,56),(0xa3fd0525971570d12660f82,31,58),(0x72ab42b6f8f274073b99cf0,32,32),(0x674e76bf5d258563f1e547c,32,33),(0x2e457109df6bb23b3eda1a0,32,39),(0x29b6782c678f06f673a24db0,32,60),(0x4f716ef7f3a01c3e4a0efa0,33,33),(0x965e9b436bbbbb878838d62,33,49),(0xbbb47a55a6f0721f649cf04,33,50),(0x78850805ba3e7b9cb0e8e14,33,57),(0xd152665fe238416ed698270,33,60),(0xcea9c6a143d76477bb89c68,34,40),(0x72677f0cdc215521fb426,34,41),(0xc958b14cacd8a45f4779f36,35,38),(0x83bc035997e5f4bca497e26,35,41),(0x186b5b13d1bdc51d9933826,35,42),(0x1148fce06e9dffc23b3ef8be,36,38),(0x52643727fe185a604b86d4e,38,46),(0x1971c477e5fdee86a6613de,38,50),(0x6e24e487880388f9bb81f01,38,52),(0x6bb0190604f0d138996cff1,38,60),(0x1151d8b9c2aaeb0a7d8ec8,39,39),(0x17b985ac69beee1e3f25892,39,46),(0xc0d63088d33531e581685f,39,49),(0x171dbd7089c9f0d1c26472c,39,50),(0x34ad4b3c862726735d86e3a,39,51),(0x2dc2f9cba468aa7ec7c24a8,40,47),(0x7857fd3ff646c3b93a883b8,40,49),(0x1766a3f595b130ad99d8524,40,50),(0x58ac0077da402d6f6ef841,40,60),(0x337e44c40bab8a0cf4401d0,41,46),(0x98ebb4624c844862def95b,41,52),(0x11f2a518330e2bacb4c0a00,41,60),(0x2eb832e33c37c4b487035f4,42,49),(0x7119b4ce90f43bcd0033a8,42,51),(0x2c3c7545bae9bf74ee5824fc,50,50),(0xaf73e1d1c829c5e70d3d8,58,59),(0x83576a6d858fb50465b21beb,59,59)]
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
theorem conclusion : AffineWireTree.Solves t15884 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15884

namespace W113Vega13.C00.N15885
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15885
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15885.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,54785,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013b02]⟩,⟨2,48117,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,19299,0x211011000011,[.raw 2 0x3d75ff5 10 0x1340133012b06013b02]⟩,⟨2,0x38b43,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013b012e012b020308]⟩,⟨2,10600,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f020304013b012e012b06]⟩,⟨2,31181,0x1001010101112,[.raw 2 0x1f77757 12 0x13b012e012b020308012f02]⟩,⟨2,19103,0x1010010100112,[.raw 2 0x1df77d7 25 0x53c2d3546310a2f232e01290a20021e121902165015013802]⟩,⟨2,70355,0x1000110121100,[.raw 2 0x1fd775f 21 0x53c0a3b0a3905311e240a23021e08181e11013a02]⟩,⟨2,0x1d40f,0x210010000111,[.raw 2 0x3df7fd5 10 0x13302013b0134012b06]⟩,⟨2,97297,0x210010001111,[.raw 2 0x3df7f55 10 0x1320201370135013406]⟩,⟨2,56465,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,91511,0x110120101110,[.raw 2 0x35df757 17 0x5320a22041e021d021802100f0d013902]⟩,⟨2,36604,0x110100121100,[.raw 2 0x35df75f 10 0x13c0138013506013702]⟩,⟨2,69253,0x1001021010001,[.raw 2 0x1f7ddfd 17 0x1390205320a22041e021d021802100f0d]⟩,⟨2,43348,0x1001011020011,[.raw 2 0x1f75ff5 10 0x13702013c0138013506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15885.length) := [(5475,0,0),(11450,0,1),(11955,0,2),(11758,0,3),(11798,0,4),(11708,0,5),(10900,0,6),(10693,0,7),(11145,0,8),(11103,0,9),(11132,0,10),(11205,0,11),(11621,0,12),(4776,1,1),(11030,1,2),(12335,1,3),(10914,1,4),(12387,1,5),(10996,1,6),(11413,1,7),(11901,1,8),(10073,1,9),(12099,1,10),(10678,1,11),(10431,1,12),(0x1a271,1,25),(0xb8a37,1,35),(0x25355,1,44),(0x190e4d,1,53),(0x16bfca,1,55),(0x1d8159,1,57),(5044,2,2),(10451,2,3),(10525,2,4),(10715,2,5),(12127,2,6),(12496,2,7),(11335,2,8),(11609,2,9),(11669,2,10),(11026,2,11),(10802,2,12),(5010,3,3),(11116,3,4),(9628,3,5),(12440,3,6),(12051,3,7),(10864,3,8),(12654,3,9),(11128,3,10),(11457,3,11),(11543,3,12),(0x5f72c,3,53),(0x1a7b42,3,57),(5320,4,4),(11222,4,5),(11860,4,6),(11981,4,7),(11375,4,8),(11215,4,9),(11906,4,10),(11023,4,11),(10693,4,12),(4793,5,5),(12008,5,6),(12501,5,7),(10720,5,8),(12692,5,9),(10548,5,10),(11803,5,11),(11685,5,12),(4879,6,6),(10397,6,7),(11593,6,8),(10717,6,9),(10876,6,10),(12057,6,11),(11497,6,12),(4896,7,7),(11309,7,8),(10547,7,9),(11105,7,10),(11204,7,11),(11704,7,12),(5439,8,8),(12118,8,9),(10923,8,10),(11498,8,11),(11939,8,12),(4831,9,9),(12125,9,10),(10804,9,11),(10357,9,12),(5219,10,10),(12067,10,11),(12041,10,12),(5107,11,11),(10908,11,12),(5088,12,12),(0x21d30,13,46),(0x2e6f5,16,46),(0xd3034,16,49),(0x639b2,16,56),(13137,20,39),(0x32b2c,20,51),(1474,21,39),(7460,22,39),(55838,24,35),(0x65c52,24,36),(0x1d6ce,24,49),(4903,27,39),(0x1881d9,29,36),(3305,29,39),(0x2eafd,29,43),(0x745de,29,51),(0x1b470,29,56),(0x42c25,29,57),(3221,30,39),(0x26968,30,49),(10323,32,39),(65942,32,49),(4885,33,39),(0x1af739,34,51),(63954,34,56),(0x11bf4e,35,46),(0x131406,35,49),(83574,35,54),(0x18d59d,35,55),(0xbbf7c,36,49),(0x10f24c,36,51),(0x1e2546,36,53),(0x721bb,36,57),(0x7148f,36,58),(0xfdd69,36,60),(25744,39,46),(32738,39,51),(34988,39,53),(22232,39,58),(43022,39,60),(11640,40,49),(0x3afc1,43,43),(3582,43,51),(0xff7ae,43,56),(0x58bef,43,57),(0x54fa2,46,47),(25956,46,51),(0xfd9da,46,57),(0xebc23,46,60),(0x185655,49,51),(0xab66d,49,52),(0x243f0a,49,57),(0x8346b,49,60),(82815,51,51),(0xae009,52,53),(0x60ef3,52,54),(0x10cf7c,52,56),(0x5e82d,52,59),(0x4dab1,53,56),(0x4ba4f,56,58),(0x101e2c,56,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(609,![3,-21,-7,8,-10,21,32,-13,5,-23,35,-40,-20]),(520,![29,8,-34,3,-19,39,-13,-40,-20,22,17,12,38]),(550,![22,38,-21,-7,-14,-40,28,-10,11,10,24,23,-28]),(779,![18,-40,-34,3,-29,6,4,39,18,-18,21,-7,-33]),(261,![11,-26,7,18,-8,-13,-12,4,-18,18,-12,40,5]),(506,![19,31,-18,27,-5,-39,27,-39,17,7,40,24,-29]),(160,![9,17,-21,-40,-8,-35,31,33,-17,37,-9,-5,13])]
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
theorem conclusion : AffineWireTree.Solves t15885 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15885

namespace W113Vega13.C00.N15886
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15886
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15886.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x28753f4a97b5a51d9b64,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0x9daf8f002e982356db16,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x13d21ac1e2b707f76175,0x110201010001,[.raw 2 0x35fddfd 10 0x12f02013a0209020106]⟩,⟨2,0x2d06e2682182a45ed5e1,0x110201010011,[.raw 2 0x35fddf5 10 0x12f020104013a020904]⟩,⟨2,0x65f75e26bbd57045a838,0x1001010101102,[.raw 2 0x1f7775f 14 0x13a01380130022308012f020104]⟩,⟨2,0x265dcc041761c5399882,0x110101011002,[.raw 2 0x35ddd7f 12 0x1340131012f06012e020c04]⟩,⟨2,0x317fef653d7c84caf92e,0x1001010100102,[.raw 2 0x1f777df 25 0x13a0139013801350130012e0223020f01340131012f020108]⟩,⟨2,0x2d4c9a4ce35d032e2b84,0x111021000011,[.raw 2 0x357dff5 12 0x1340133012b06013a020404]⟩,⟨2,0x2e13c1cf4fb1f3563958,0x110120101100,[.raw 2 0x35df75f 12 0x13a01340133020a08013702]⟩,⟨2,0x23a0a5cbbab9c4fbcca,0x2110100101110,[.raw 2 0x35df757 12 0x13501340131020108013902]⟩,⟨2,0x18ee147304afe0290068,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13a02040401340133012b06]⟩,⟨2,0x1dd4af1560419a6712b6,0x100102111100,[.raw 2 0x37df55f 10 0x1340131012c06012b02]⟩,⟨2,0xe44f105b4d4f9bb6a1c,0x1011010001211,[.raw 2 0x1d77f75 8 0x130020304012c02]⟩,⟨2,0x1a52fe2eec952839d377,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0xc4bd7a2e1b0a9747df,0x111201010001,[.raw 2 0x357ddfd 25 0x539053805350533052b0220041d021c02180f13013a020104]⟩,⟨2,0x746690815a47b191056,0x100101210100,[.raw 2 0x37ddddf 12 0x12c0201340131012b022208]⟩,⟨2,0xbc126e1d272f3096970,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020130020304]⟩,⟨2,0x1067b828f9daa6ce53b4,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x13702013a01340133020a08]⟩,⟨2,0x318a148ddccacb15c72a,0x210010000111,[.raw 2 0x3df7fd5 8 0x133020134020c04]⟩,⟨2,0x11dd4a083880ff6afa1e,0x2010010001111,[.raw 2 0x3df7f55 10 0x1310201370135013406]⟩,⟨2,0xcdf2ef37c30aaee43cc,0x1010010200111,[.raw 2 0x1df7fd5 29 0x37350a335a310f2f282e01290a221020021e1c19021604146919013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15886.length) := [(0x1b33f7b8b2281f1dbfac,3,40),(0x2a44a58287831a1ece8e,13,49),(0x99e1873579dac694b26,13,56),(0x993fa93969ac76487ae0,13,57),(0x67d10e27b64b6dde0c8,14,39),(0x345657a52a9f735f771e,14,49),(0x2774bc9b561064dae440,14,51),(0x72f9e91ed2ce7355fd32,15,50),(0x37953af15334ea0f3c9e,15,56),(0x3e845ec57d392d799c24,15,58),(0x426e5d185f504a72ff68,16,17),(0x1295364cc84f9c2e10f38,16,49),(0x24958d69684bf52e9cbc,16,56),(0x4c05c40794ac4ae49c80,17,17),(0x14aeb720655bec9da60,17,25),(0x1a2710f961cb7af76f64,17,26),(0x33a6cb0a07dd57c97ca0,17,55),(0x10bd2c4f9add961b44b6,19,53),(0x88637fc02342306b10e0,20,46),(0x137b0ad2432300bd8f75c,20,58),(0x6b7a6f86701f6bb8125e,21,57),(0x14845785482da3568f68,22,25),(0x242b4839055c4ca02e6c,22,58),(0x25dabe565ed3b47c8ae8,24,46),(0x247e1404f1b9663e80d8,25,26),(0x5a115b5c25afc59a27da,25,48),(0x3d556244be06cb913592,25,54),(0x27c1dabf192465a62c0c,25,57),(0x284f783a08c6e9f083b0c,26,35),(0x403e138be056ce80dcf2,26,58),(0x3c861841fff46b4845c8,28,29),(0x6bb9cbdd26ea6d0379cc,28,52),(0x861dc10a4f14d5d02b88,29,29),(0x1dba02936797cc23f95e,29,39),(0x3f3f1cb77830cc4dec4,29,40),(0x2dfd4d01d788cd929a62,29,46),(0xf3518193384b4a929e38,29,47),(0xfe6c1f963ad4057cea4,29,52),(0xbe283c6dc5d10c4fc34,30,49),(0x1bf1bc1c22c57df37064,30,54),(0xf3a8da691ac2afd42020,31,35),(0x81e3b144d44917a5d49a,31,49),(0x28e6d062c169a61617dc,31,51),(0x7e2fb0f4a1ce36ba03a,32,39),(0x7bfb9687177dd92285e,32,46),(0x549933c0370f26c08c78,32,54),(0x41f46b27175aabacdd1c,33,35),(0x41764695f726bb2d60,33,39),(0x2f29456ce557f1496662,33,50),(0xd0cc46ef55fbc8b5eb2,33,51),(0x6db3fa44d62d6c29d562,33,58),(0x39308857409582154068,35,38),(0x2fa8a575ab710813b970,35,39),(0x97d9363c7de5616c6bc,35,40),(0xffe22a2f7b87bd73cb0,35,41),(0x419b7612790fbba1fdc0,35,42),(0x6aca13ba19901317bb4,38,46),(0xbc2295a96f94418c358,38,50),(0x586adbad3e55f936842,38,52),(0x5f9719f8d7d935818392,38,58),(0xab7e798b21f79d9d0a,39,39),(0x225534b29397a1c8e08,39,45),(0x75bcef28e5926ec6e90,39,49),(0x39e16d0ee8e2041082c,39,51),(0xb5995a4819f2545c79a,39,55),(0x192c4288fc1e8df412c7,40,49),(0x29cc88bba390e5814d,41,46),(0xedae67b5f086273c2f,41,56),(0x17378aa88a1f0907aed4,41,58),(0xf9d0765de7533a9f934,42,51),(0xa5b2e7b9bfc18b6bd3f,42,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t15886 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15886

namespace W113Vega13.C00.N15888
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15888
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15888.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1b25ccd4f8515b6e368ee,0x11012000011,[.raw 2 0x3d77ff5 12 0x13a0201340131012c020c08]⟩,⟨2,0x3204a2ee7c2b959ccd8e2,0x21011000011,[.raw 2 0x3f75ff5 12 0x13a02013501340131020408]⟩,⟨2,0xc2b22431c0a9733b995a,0x2110100101100,[.raw 2 0x35df75f 10 0x1350134013106013702]⟩,⟨2,0x19fe6139261c2703b5882,0x110102101100,[.raw 2 0x35df75f 14 0x13a013502340231012c0a013702]⟩,⟨2,0x2119c7eeda7adc4ea2fc8,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201340131012e020c08]⟩,⟨2,0x60e0f5380edbe0cd412a,0x1001010101112,[.raw 2 0x1f77757 12 0x1340131012e020c08012f02]⟩,⟨2,0x103e8d1c544033059d232,0x110101000102,[.raw 2 0x35ddfdf 20 0x13a013801350131012c0a013701340131022208]⟩,⟨2,0x786d443cfda9086ba592,0x110101001102,[.raw 2 0x35ddf5f 18 0x13a0138013501340231012c0c0137022204]⟩,⟨2,0x47de4a7b674eb808017e,0x1001010210011,[.raw 2 0x1f77df5 16 0x137022204013a013502340231012c0a]⟩,⟨2,0x412057823412e9f5ac38,0x1001012010011,[.raw 2 0x1f77df5 14 0x13702013a013502340231012c0a]⟩,⟨2,0x2fe589d84853d9881c82,0x1001010100112,[.raw 2 0x1f777d7 12 0x12e020c0401340131012f06]⟩,⟨2,0x3414d28c6cacf9339130,0x1010010100112,[.raw 2 0x1df77d7 32 0xa3a0187350a3301f531052f732e04290a24142230203a190214028419013802]⟩,⟨2,0x34b5c8c7387df546fde0,0x1100100111102,[.raw 2 0x17df55f 14 0x1380131012c0222020c0a013a02]⟩,⟨2,0x13eb96e82518aa923237c,0x210010000111,[.raw 2 0x3df7fd5 8 0x133020134020c04]⟩,⟨2,0x12027e0991906f3399344,0x2010010001111,[.raw 2 0x3df7f55 10 0x1310201370135013406]⟩,⟨2,0xa66ba8c5cd865d65a18,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15888.length) := [(0x13b03217673d8d297bb2,9,39),(0x165a6f47d4f6613b1a5b0,13,49),(0x6959958020589040716e8,13,51),(0x5bc73f3e5991e21660160,13,56),(0x5e485c8eeb472096d400,14,57),(0x329a22a6dc92e64b7f580,15,36),(0x5f26e04c1a96e73497bd8,15,49),(0x25d1068f513009b48331c,16,34),(0x84eed8b0b6bae2526ede,16,58),(0x10bcb9abb45f159884aa0,17,17),(0x98fca31d3668afaeddb0,17,32),(0x33bbaa692fffbdb0892a,17,39),(0x7810a0a4da53f9c80c8a,17,57),(0x13621b864addf2cba2fc8,18,57),(0x3c53298b4d220c03e35cc,19,35),(0x1bd06952b28465eec364e,19,55),(0x8d29de56b513be4de842,20,51),(0x2052d128d602e5e50feea,23,57),(0xeff3c0fe336b3b3f3c70,24,24),(0x67ac5bebc3aa01c33d4bc,24,36),(0x1fc8ca5e9fbf6b42bfb8,24,39),(0x1044bff0f0b3e29371fbc2,24,51),(0x84534b6d66b2c9a58d874,24,52),(0x59e2a0f518e6bdb35fc10,24,58),(0x71533cfcb9feb749ab394,25,34),(0x1e81e2b9b75ab5790785a,25,49),(0x4d6303e5609a269085ac,25,53),(0x588f0cb3448fd5c567f4,25,57),(0x1bae1d5e92a6d1b0bd8de,28,52),(0x17315503d51f8ff3818878,29,36),(0x7a228a07bef96223f028,29,39),(0x3f9308d514c54d1df2c3e,29,44),(0x5b67f5cd1e24a9ed2d982,29,51),(0x7f4d04abca9f28d2a896c,29,55),(0x67ac116ef0253c20cd202,29,56),(0x1b555e91c67b2ba12b182,30,49),(0x4270af0801ac04d2c136,30,53),(0xff956e447e916e6327a4,31,49),(0x3e837b35f9d0544cdfa4c,31,53),(0x53b2e10dfe542779b9652,31,57),(0xf8291445fc538997d6dc,32,36),(0x696cf2bf9e9a352fe7d8,32,44),(0x354999304c8e2f16296d6,32,49),(0x1d540a1336f4b2b5bbd42,32,53),(0x18bd6efad068944c1af78,32,54),(0x2b29fd26daf3b16b81f4c,32,56),(0x73d0e5cb05c8ebbd7ba30,32,57),(0x32b0ec60237425ce6594e,33,49),(0x258ed811e99b149dbaaf2,33,53),(0x5965cfe36a035cfe4eb2,34,40),(0x120a53f6cbaaf3c6d0c90a,34,51),(0x89ce1b2469c8d0f06064,35,39),(0x159f0aa50ca045f6635b8,36,38),(0x74e4baf03b091b9a397c,36,40),(0x102d2c5f2dafb3b6f10ddc,36,53),(0x8453b3169a2f894826b,38,57),(0x220a579755457387,39,39),(0xa3944afd433fdb6c7099,39,48),(0x6093b6c4e553ae5cf236,39,50),(0x198ce95e3425d7242b5f,39,58),(0x41cc75b809f7e662a86c,40,49),(0x52b7c148da06d3b8d616,40,56),(0x4f9d8dd2e3be68619a33,40,58),(0x3354871dafad7abd80e0,41,49),(0x18e917c42349f5cb2ef39,44,53),(0x86db3fda6ca61f6b0c9f3,45,57),(0x312c712f9ee496f2f7cd2,46,52),(0x46ff388d2b7b92b6bd109,50,50),(0x571e1e5e7dd3648af7c29,50,56),(0x18d273746cb62474d9b41,50,58),(0x731aafcbab631c1562c16,51,51),(0xe04976b1d265c54500330,51,58),(0x225379b62199f836436d6,53,55),(0x6fd0a84a783d326e6b3a8,55,55),(0x568e7267c667e86bcfd64,56,58),(0xd732532be32c1f07041fa,58,58)]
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
theorem conclusion : AffineWireTree.Solves t15888 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15888

namespace W113Vega13.C00.N15891
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15891
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15891.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,1205,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,0x19fee,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,46532,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x26f93,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,78834,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,74810,0x211011000011,[.raw 2 0x3d75ff5 10 0x1340133012b06013a02]⟩,⟨2,47902,0x110100101120,[.raw 2 0x35df75f 6 0x13902013702]⟩,⟨2,0x19e1e,0x210110001110,[.raw 2 0x3dd7f57 12 0x13c02013801370135022308]⟩,⟨2,96999,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,511,0x1210010100110,[.raw 2 0x1df77d7 12 0x13c01370135022308013802]⟩,⟨2,43199,0x2001011010011,[.raw 2 0x3f75df5 8 0x137020135020304]⟩,⟨2,0x2120c,0x210010000111,[.raw 2 0x3df7fd5 8 0x133020134020c04]⟩,⟨2,46975,0x1001011010021,[.raw 2 0x1f75dfd 6 0x13702013902]⟩,⟨2,36318,0x1010010001211,[.raw 2 0x1df7f75 31 0x13102323b1936193532347d2e01af2c01270426281d141828110a0e02c519]⟩,⟨2,18895,0x1010010001112,[.raw 2 0x1df7f57 25 0x13102053805350534052f1e2e192c01280a1d02190a123c15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15891.length) := [(1535,0,0),(2576,0,1),(2561,0,2),(3027,0,3),(2854,0,4),(3155,0,5),(2910,0,6),(3269,0,7),(3231,0,8),(2989,0,9),(3383,0,10),(2703,0,11),(2581,0,12),(2075,1,1),(4101,1,2),(2817,1,3),(3404,1,4),(2504,1,5),(3390,1,6),(1823,1,7),(2390,1,8),(3019,1,9),(2081,1,10),(3657,1,11),(3797,1,12),(0x1ff97d,1,35),(0x15f827,1,53),(2031,2,2),(2808,2,3),(3288,2,4),(2497,2,5),(3383,2,6),(1903,2,7),(2457,2,8),(3036,2,9),(2141,2,10),(3677,2,11),(3781,2,12),(1474,3,3),(2908,3,4),(2989,3,5),(2835,3,6),(3179,3,7),(3011,3,8),(2980,3,9),(3009,3,10),(2941,3,11),(2931,3,12),(25208,3,44),(0x267725,3,56),(1566,4,4),(2809,4,5),(3236,4,6),(2531,4,7),(2847,4,8),(3042,4,9),(2818,4,10),(3152,4,11),(3171,4,12),(1556,5,5),(2721,5,6),(3440,5,7),(3162,5,8),(2939,5,9),(3275,5,10),(2741,5,11),(2668,5,12),(1393,6,6),(2557,6,7),(2638,6,8),(3066,6,9),(2437,6,10),(3567,6,11),(3487,6,12),(2034,7,7),(3507,7,8),(2868,7,9),(3779,7,10),(2277,7,11),(2156,7,12),(1574,8,8),(2918,8,9),(3236,8,10),(2686,8,11),(2633,8,12),(1467,9,9),(2892,9,10),(2914,9,11),(3010,9,12),(1724,10,10),(2532,10,11),(2441,10,12),(1526,11,11),(3337,11,12),(1772,12,12),(0x2dc26,15,49),(0x935f9,16,49),(0x27435,19,53),(15079,20,39),(0x720ed,20,56),(30761,23,49),(0x3cf69,24,25),(0x462b4,24,36),(25082,24,39),(0x257a2,24,46),(10819,24,49),(0x5213b,24,51),(82244,24,56),(0x3518c,24,57),(0x243d2,25,49),(0x45b06,25,53),(0x111218,25,59),(0x32ade,26,49),(89678,28,49),(0xc298c,29,36),(11119,29,39),(0x62512,29,51),(0x2e48b,30,49),(0x2eca6,31,43),(15363,32,36),(2131,32,39),(0x2e912,32,46),(18676,32,52),(61072,34,44),(0x22dad,35,39),(0x373277,35,46),(0x304e4a,35,49),(0x1cb8e,35,54),(0x1516c3,35,56),(0x1bc5c2,35,57),(0x5c71d,36,43),(0x11e980,36,52),(58343,36,53),(0x54d92,36,54),(0x8f0b4,36,59),(0x3710e,37,49),(17309,38,57),(10311,39,54),(33099,39,57),(53060,39,59),(16118,40,57),(0xb6d03,43,43),(0x69d9b,43,44),(0x69ab4,43,46),(0xd1f90,43,51),(0x930fd,43,60),(0x58c81,44,52),(0x103691,44,57),(0x104834,46,55),(0xb101b,46,60),(72938,47,52),(0xc4eb7,47,57),(8221,49,52),(30707,51,59),(0xfeb49,51,60),(0x211ec,52,54),(0x8c350,53,56),(0x619a4,53,57),(60377,53,58),(0x72817,54,60),(0x363d6,55,55),(0x1885c,56,57),(0x91e97,56,58),(0x1f51a2,56,59),(0xba50b,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(881,![14,-40,-38,5,-13,16,-18,38,18,-3,28,-22,-28]),(690,![7,-6,-8,-8,5,-5,-40,9,-6,9,-11,34,13])]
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
theorem conclusion : AffineWireTree.Solves t15891 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15891

namespace W113Vega13.C00.N15892
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15892
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15892.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,85926,0x211011000011,[.raw 2 0x3d75ff5 10 0x1340133012b06013a02]⟩,⟨2,70310,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3acdd,0x110101010002,[.raw 2 0x35dddff 25 0x12f02053c053a0a381931142e01270a22061a021904122815]⟩,⟨2,63008,0x2001011010011,[.raw 2 0x3f75df5 8 0x137020135020304]⟩,⟨2,75266,0x1001011010021,[.raw 2 0x1f75dfd 6 0x13702013902]⟩,⟨2,73176,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,56059,0x1001010101112,[.raw 2 0x1f77757 25 0x53c053a0a381931142e01270a22061a021904122815012f02]⟩,⟨2,0x241b7,0x110110201110,[.raw 2 0x35d7f57 17 0x5320a22041e021d021802100f0d013c02]⟩,⟨2,57132,0x110010000211,[.raw 2 0x35f7ff5 31 0x13302413c193a0f372336193103270a2402211020081d1418460332015a1b]⟩,⟨2,14888,0x110010000112,[.raw 2 0x35f7fd7 21 0x133020f3c05380a2402210217041402120a031411]⟩,⟨2,44490,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,19459,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013402]⟩,⟨2,13445,0x1010010001112,[.raw 2 0x1df7f57 27 0x13102053c0a3805350a340a2f372e2d2c0228101d04130e126e17]⟩,⟨2,38084,0x2010010001111,[.raw 2 0x3df7f55 10 0x1310201370135013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15892.length) := [(6416,0,0),(11314,0,1),(11113,0,2),(11182,0,3),(12728,0,4),(11229,0,5),(10923,0,6),(11098,0,7),(10924,0,8),(11318,0,9),(10989,0,10),(11561,0,11),(11277,0,12),(5401,1,1),(11523,1,2),(11710,1,3),(11030,1,4),(10969,1,5),(12009,1,6),(11250,1,7),(12520,1,8),(10882,1,9),(12341,1,10),(11525,1,11),(11665,1,12),(58123,1,51),(0x9ca71,1,53),(0x220c3,1,59),(5786,2,2),(11583,2,3),(11084,2,4),(11809,2,5),(11916,2,6),(11886,2,7),(11730,2,8),(11519,2,9),(11869,2,10),(10875,2,11),(11075,2,12),(5788,3,3),(11185,3,4),(11678,3,5),(11475,3,6),(11643,3,7),(11513,3,8),(11698,3,9),(11498,3,10),(11618,3,11),(11610,3,12),(6248,4,4),(11269,4,5),(11321,4,6),(11238,4,7),(11253,4,8),(11048,4,9),(11502,4,10),(11012,4,11),(10961,4,12),(5259,5,5),(12038,5,6),(10723,5,7),(12461,5,8),(10726,5,9),(12053,5,10),(12241,5,11),(12312,5,12),(6180,6,6),(12023,6,7),(11403,6,8),(11619,6,9),(11570,6,10),(10248,6,11),(10642,6,12),(5458,7,7),(12246,7,8),(10969,7,9),(11854,7,10),(12072,7,11),(12191,7,12),(5336,8,8),(12401,8,9),(10918,8,10),(11094,8,11),(11147,8,12),(5524,9,9),(12048,9,10),(12450,9,11),(12384,9,12),(5455,10,10),(11304,10,11),(11357,10,12),(6144,11,11),(11889,11,12),(5810,12,12),(76008,13,46),(0x2af2c,13,49),(96303,13,56),(0x1941a,14,49),(0x18cf1,15,49),(0x355ab,15,56),(0x2421b,16,49),(17646,16,51),(19153,20,39),(0x436c1,20,51),(3116,22,39),(93051,22,49),(93291,24,25),(0x5ef18,24,36),(11899,24,39),(91150,24,43),(0x22b1e,24,50),(18157,24,55),(0x1d694,24,56),(0x2f77a,25,49),(0x2faad,25,59),(1976,26,39),(0x7d1dd,29,36),(0x2e664,29,43),(0x8d59c,29,51),(0x1b04a,30,43),(0x1c43d,30,49),(6034,32,39),(0x40228,32,43),(0x28925,32,46),(0x235e0,32,56),(0x38a52,32,57),(0xfe2d4,34,51),(33135,35,39),(0x1d713a,35,46),(0x29f704,35,49),(0x42333,35,54),(0x8ac01,35,55),(0x6bc3f,35,60),(0xe1fc9,36,43),(0x563dc,36,53),(0x25d37d,36,59),(10600,38,56),(36067,38,57),(306,39,39),(25324,39,46),(43520,39,50),(5107,39,52),(64518,39,57),(92627,39,59),(22986,40,49),(0x2b178,43,43),(61793,43,54),(0xcc55f,46,49),(0x1faad,46,52),(0xc50aa,46,59),(0x1e122b,47,57),(0xbdb7f,48,55),(0x143693,49,50),(0x12a254,50,59),(0x36faf,51,53),(0xb4195,51,57),(56792,51,58),(0xa1b23,52,59),(0xe9ebf,52,60),(0xd1fef,53,55),(0x112dfb,55,59),(0xfe052,56,59),(0x181172,57,58),(0x36e67,58,58),(0x19be6,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(753,![15,-40,-36,2,-23,18,-14,26,22,1,38,-23,-24]),(561,![11,-9,-18,3,-5,2,-39,0,-5,15,-6,40,25]),(666,![5,-29,4,3,0,-40,17,-31,36,-35,23,19,22])]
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
theorem conclusion : AffineWireTree.Solves t15892 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15892

namespace W113Vega13.C00.N15893
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15893
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15893.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x165cfa0f3c7751670512,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x2b3e0ae9299aae5425c,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013b02]⟩,⟨2,0xb945574a4e3408b0100,0x111021000011,[.raw 2 0x357dff5 12 0x1340133012b06013b020404]⟩,⟨2,0x12a1dc5e7cecfe18cb92,0x1001010101102,[.raw 2 0x1f7775f 14 0x13b01380130022308012f020104]⟩,⟨2,0x419326fcead10085c,0x1000210101110,[.raw 2 0x1ff7757 12 0x13b02010401340130012f06]⟩,⟨2,0x691391bf3309cb92bfa,0x110201010001,[.raw 2 0x35fddfd 12 0x12f02013b01340130020108]⟩,⟨2,0x8bcf969493c759ae48a,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x569233b4d0dee0e4a32,0x110201010011,[.raw 2 0x35fddf5 12 0x12f020104013b0134013006]⟩,⟨2,0x25557666d310909dee2,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x16235ad1916bfbe99cc,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x40c4af28aa22e8812f8,0x110120101100,[.raw 2 0x35df75f 12 0x13b01340133020a08013702]⟩,⟨2,0x12d5a5163108dd10fda,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x7d64ef02d8dc1534a8c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2739e48d5f1f067900c,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a0201340133012b06]⟩,⟨2,0xc49fac1367afb06ebe,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13b02040401340133012b06]⟩,⟨2,0x23ba8122ca05866d4c0,0x1011010001211,[.raw 2 0x1d77f75 8 0x130020304012c02]⟩,⟨2,0x6ea74b125ba4a425efa,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x3744deab342a5698868,0x110100201110,[.raw 2 0x35dff57 34 0x13902643b193801af377d3632353233192f192b082802260390233c190a1802f71b]⟩,⟨2,0x14b4163a8e6b6ccc22,0x111201010001,[.raw 2 0x357ddfd 12 0x1340130012f06013b020104]⟩,⟨2,0xe20a68a36d2b8fbaec,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩,⟨2,0x1e743408ae2733659be,0x1001011010021,[.raw 2 0x1f75dfd 6 0x13702013902]⟩,⟨2,0x5a3802ce380014417e4,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x13702013b01340133020a08]⟩,⟨2,0x10147ac03d405e39090,0x1001011210001,[.raw 2 0x1f75dfd 34 0x643b193801af377d3632353233192f192b082802260390233c190a1802f71b013902]⟩,⟨2,0x851f3f0a02cf8e16bae,0x210010000111,[.raw 2 0x3df7fd5 8 0x133020134020c04]⟩,⟨2,0x75972286739e1912b66,0x2010010001111,[.raw 2 0x3df7f55 10 0x1310201370135013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15893.length) := [(0xc3ae86367f9fca2c24,3,38),(0x36cbae8e7ccb5accbfa,14,49),(0xcf2d44d798c65c46b84,14,51),(0x25e5d5ba2d81451239ca,14,55),(0x2abf331f533ed56cbc38,15,49),(0x12fdf3cdcf7819ebbdc8,15,50),(0x15e8d9b0749b47a8f7f2,15,56),(0x10e1a5e2871b12a56390,15,59),(0xcf649649a7892e2eab8,16,50),(0x91f363de4a6892e56c0,17,25),(0x317b242490519058b44,17,39),(0x666d3ce97507437ee5a,17,55),(0x1afa61c8d8e7f2f6422e,17,58),(0x17626e6dfa04c84bc20c,20,46),(0x32abf4e678134723404c,20,59),(0x1e8ec47a1a3ffc96798,22,25),(0x1370a5895b95e041fe04,22,59),(0x3c3ff20b051f77cfa34,23,35),(0x881f1efb52d58facd90,24,25),(0x8ca343fb36c2f016d56,24,52),(0x6bb69283944df671910,25,25),(0xa29e1004106b1cdaa56,25,48),(0x7c3126b64a41d7fae90,25,54),(0x227d4d13e88dce6cb70,26,26),(0x5531e872fbb193c52a38,26,35),(0x5a1dcb0b41e16f77b4c,26,58),(0xdb6e3fc2ee423140a2,28,52),(0x1d69ec1698a27647945c,29,29),(0x47bb622c000dfade596,29,39),(0x2c95b59bb4da570d71a,29,40),(0x57662979705ca6990a,29,42),(0x56cf5098660fb26541e,29,44),(0x275fa2057de78a47946,29,46),(0x1a0b7ea7e96f77e2e3e,29,47),(0x77cc7612795f8f8ec12,29,52),(0x516b72c72a46f5ea346,29,53),(0x3a1f42cac758832f2d8,31,32),(0x712584f956aa134f3c0,31,35),(0x8f65d7d927a8252d96a,31,49),(0x6e66df8b5c311ecdca8,31,51),(0x11f0e1019dd83dd729c,31,53),(0x44ffdb853a649362764,32,33),(0x14bd4a48123d74f49a8,32,39),(0x2e44f64fadb4ec57d98,32,46),(0x1589917664c96223a30c,33,35),(0x7b487fe98b88ffdc87a,35,38),(0x741964b31597cbdfd7c,35,39),(0x6f696a75b906f3a7ab4,35,40),(0xce84fb3f9502f43794,35,41),(0x9b0fc6b9bfde02a17e0,35,42),(0x1ff81e28576adf9b843,38,46),(0x3cbae6eba960ecd501e,38,52),(0xee3e51c55145fa68486,38,59),(0x1e5332a9eab5a67019,39,39),(0x6de329027333ce8e917,39,49),(0x419e86bda3d3c402ac,39,50),(0x3d72656b6dc61ab9504,39,51),(0x275c42573ad60e1e0f,39,54),(0xa2865ed8c45b0c4268,40,43),(0x12c6eddee6ea1b9cad,40,47),(0x5d7b1b9927b409b6ce8,40,49),(0x2ae435f8aba5ef31ba9,40,56),(0x58699e6e507c987de4,41,47),(0x294e7ac882560eed7f,41,56),(0x539e7deae7835eeb810,41,59),(0x2102522e25ec9af3cc3,42,51),(0x34c13f92a080a1821c04,58,58)]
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
theorem conclusion : AffineWireTree.Solves t15893 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15893

namespace W113Vega13.C00.N15895
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15895
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15895.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4d9d9,0x11012000011,[.raw 2 0x3d77ff5 12 0x1380201340131012c020c08]⟩,⟨2,31393,0x11012001011,[.raw 2 0x3d77f75 12 0x1380134013106012c020c04]⟩,⟨2,55429,0x21011000011,[.raw 2 0x3f75ff5 12 0x13802013501340131020408]⟩,⟨2,18698,0x1120100110100,[.raw 2 0x17df5df 12 0x13502040401380134013106]⟩,⟨2,10389,0x1120100111100,[.raw 2 0x17df55f 12 0x13501340131020408013802]⟩,⟨2,79285,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201340131012e020c08]⟩,⟨2,88071,0x110100201100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,35155,0x1001010101112,[.raw 2 0x1f77757 12 0x1340131012e020c08012f02]⟩,⟨2,95193,0x120100101100,[.raw 2 0x37df75f 19 0x137020531052b0220021d02190218020d0a0f]⟩,⟨2,0x2c2cd,0x210010000111,[.raw 2 0x3df7fd5 8 0x133020134020c04]⟩,⟨2,45726,0x1020010001111,[.raw 2 0x1ff7f55 25 0x131020f380f350f340a230420061d02190418020f020d1915]⟩,⟨2,4992,0x1021011010011,[.raw 2 0x1f75df5 19 0x531052b0220021d02190218020d0a0f013702]⟩,⟨2,8904,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013402]⟩,⟨2,27912,0x1010010001112,[.raw 2 0x1df7f57 31 0x13102193619354b341933322f01962e642c01290428281d0a193c1202c519]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15895.length) := [(6051,0,0),(12074,0,1),(12145,0,2),(12173,0,3),(12091,0,4),(12148,0,5),(12119,0,6),(12104,0,7),(12120,0,8),(12114,0,9),(12116,0,10),(12128,0,11),(12123,0,12),(6083,1,1),(12127,1,2),(12106,1,3),(12053,1,4),(12123,1,5),(12148,1,6),(12129,1,7),(12116,1,8),(12146,1,9),(12129,1,10),(12126,1,11),(12136,1,12),(0xfa0e3,1,13),(0x75679,1,14),(0x1cfd57,1,17),(0x10ae53,1,24),(0xab839,1,25),(97516,1,26),(72537,1,31),(0x35b440,1,44),(0xbaa0c,1,51),(0x27831,1,54),(6060,2,2),(12094,2,3),(12141,2,4),(12075,2,5),(12103,2,6),(12108,2,7),(12102,2,8),(12116,2,9),(12149,2,10),(12113,2,11),(12121,2,12),(6054,3,3),(12179,3,4),(12077,3,5),(12079,3,6),(12122,3,7),(12098,3,8),(12094,3,9),(12117,3,10),(12087,3,11),(12107,3,12),(1910,3,28),(0xf1324,3,34),(0xa5c7a,3,35),(6043,4,4),(12140,4,5),(12124,4,6),(12111,4,7),(12137,4,8),(12129,4,9),(12108,4,10),(12118,4,11),(12112,4,12),(0x1f2672,4,36),(89321,4,50),(6057,5,5),(12121,5,6),(12094,5,7),(12142,5,8),(12089,5,9),(12097,5,10),(12105,5,11),(12067,5,12),(6079,6,6),(12099,6,7),(12114,6,8),(12141,6,9),(12106,6,10),(12124,6,11),(12108,6,12),(6060,7,7),(12126,7,8),(12150,7,9),(12112,7,10),(12104,7,11),(12129,7,12),(6066,8,8),(12116,8,9),(12111,8,10),(12123,8,11),(12119,8,12),(6077,9,9),(12083,9,10),(12109,9,11),(12135,9,12),(6071,10,10),(12130,10,11),(12099,10,12),(0x3dc2e9,10,36),(6075,11,11),(12091,11,12),(6064,12,12),(0x63784,12,19),(0x20bed6,12,54),(29335,13,29),(0x32ffa,13,49),(0x4ebf1,13,51),(0x2473b,13,54),(92153,16,46),(0x12b04f,16,49),(0x68178,16,55),(0x380e0,16,56),(213,18,39),(3614,19,39),(68923,19,49),(57819,20,36),(0x190e7,20,52),(64346,22,49),(0x89195,22,52),(0x27558,24,24),(54779,24,25),(60509,24,35),(0x5e2b8,24,36),(0x1f8f8,24,44),(87123,24,46),(0x534ab,24,50),(0xe5238,24,51),(0xe953c,24,56),(0x2e033,25,29),(0x77791,25,34),(0x45c6c,25,36),(0x618bb,25,46),(0x3e65d,25,49),(0x5f196,25,55),(0x73d4e,25,56),(0x1e5315,29,36),(18574,29,39),(0x2a396,29,50),(0xb9a82,29,51),(0xf0463,29,52),(60607,30,49),(0x3f34e,32,36),(0x836ce,33,49),(0x4baabe,34,36),(0x7aeab,34,50),(0x6b864,35,49),(8894,36,47),(0x30c773,36,56),(11593,39,46),(27444,39,55),(29556,41,49),(0x66d81,44,53),(0x18d682,44,55),(0x5c252,50,51),(0x118ac8,50,55),(0x1d1897,50,56),(0x667ac,51,51),(0x1efac5,51,56),(0x83ef3,52,54),(0x14be8c,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(80006,![1,0,-3,0,0,0,-4,4,1,1,-1,3,0]),(8741,![1,0,-3,0,0,3,0,1,2,-4,0,-3,0]),(461,![16,-9,3,0,6,12,-18,-27,-15,-34,13,40,-3])]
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
theorem conclusion : AffineWireTree.Solves t15895 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15895

namespace W113Vega13.C00.N15899
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15899
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15899.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4263c17ba334c4208fa59e,0x110101001210,[.raw 2 0x35ddf77 27 0x13b020a3605350f3305310530052f1e2304190a180412020d1917]⟩,⟨2,0x2804d0d30d42a797a5472c,0x211011000011,[.raw 2 0x3d75ff5 10 0x1340133012b06013802]⟩,⟨2,0x592e02b596e1f2d3e12930,0x110100201100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,0x40c25a6ab7cf3b754f6aa,0x120100101100,[.raw 2 0x37df75f 19 0x137020531052b0220021d02190218020d0a0f]⟩,⟨2,0x1762db8ef73865b71e0218,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0xaa80b0ea7b577c3abb6d4,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020137020404]⟩,⟨2,0x18933361ce464c6b79bfbe,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x12d0f647cafe688e4d2290,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x1638292e200aecfdeb267e,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x21bbad6f52d30dc2695bc8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013402]⟩,⟨2,0x18de86d9dfe033f46ab586,0x210010000111,[.raw 2 0x3df7fd5 8 0x133020134020c04]⟩,⟨2,0x1779ae72c0fe951e4ed426,0x110100101200,[.raw 2 0x35df77f 21 0x13702053b053605330531041902180211020d0a11]⟩,⟨2,0xf1d8d655096472136b870,0x1020010001111,[.raw 2 0x1ff7f55 23 0x13102053a05350a34052f0a2b14230220041d04180f13]⟩,⟨2,0x263a7b8a93bf623e1aafea,0x110110000210,[.raw 2 0x35d7ff7 12 0x13a0201360223020c020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15899.length) := [(0x1e3fe52d7f15977c7cb1cc,3,40),(0x1864bbbb81409b4f244c08,13,18),(0x3e7ceb0448c6c944db42ba,13,46),(0x3f3289fa1044e27a3de74c,13,57),(0x1338fc195de6f33922098e,13,59),(0x2e16dd05592f8e7c40c864,14,29),(0x4ba7000e90043cb7ac7ab8,14,49),(0xed39bf720764416e13560e,15,49),(0x672fefa9d4fa8d0947d06,16,54),(0x6cb2c9411ef46da58d450,17,29),(0x63cf9a077e14cdf4b666,17,39),(0xbaa9c666fbea1af020aa02,17,56),(0x7c7ec1bf2536d457380c9e,17,59),(0x1c5c60fc238d2a1b35624,18,40),(0xe999c5ccfc1a78cb6614a,18,47),(0x1a097e959132d781d98dc6,19,53),(0x37f7957276b77f59766bf8,19,56),(0x7e4af8f553e0dbebf90c0,20,25),(0x3b0d2569121eec2d5d412c,20,35),(0x5c6766351cc01c699a8ae6,20,44),(0xa26b8dab15708b0d37144,20,46),(0x28a1579936d4238ba47102,20,51),(0x38e34213e52b19523d5f8e,20,54),(0x502316a000fe4e29c75c22,21,49),(0x41b89ce0b35c91e8b66a,21,58),(0x2aac54c1c895463af5e490,21,59),(0x920b58224deeff68a46d4,22,24),(0x2546706a894594958383fa,22,49),(0x1d47198608d524301668b4,22,57),(0x88a13bfb22ed20e87e77e4,23,43),(0xbefb3d433a3889e8a3d0c,24,25),(0x17e165328b8b124cfd8134,24,26),(0x22ad875e59a3555b0ef68,24,38),(0xbc28a9ef5e9ffffb26d92,24,40),(0x96680ec86fd0d477a3e000,24,46),(0x10ed93e5704737e6d1e4a6,24,52),(0x609c5c82a0e71d261c26d4,25,25),(0x879b0fbaf17dfe60d4e728,25,54),(0x3cc5e30ffdc0238a4f9974,25,59),(0x8efd09f02494168c168c8,26,26),(0x231167eae69a45e25dcaca,26,49),(0x2f6f95be6db05e42d37654,26,50),(0x15df7051729611a9422cb2,27,55),(0x304e8a5a8bba6a6f92439c,29,31),(0x3bac529cbe1c8e52615a0,29,38),(0x4931542fe7d67ea07c6b4,29,40),(0x20eed50efa53c395b3ad4,29,50),(0x41575877cf6ca717f018b6,29,51),(0x1aefe659d914303e6fbad4,29,54),(0x4579f98de25bfb6fa36156,31,55),(0x11ba26f8c502049434aae18,32,36),(0x328775cb101aa7dffe02e8,32,46),(0x16ff9864e4fdca692bdf0c,32,58),(0x356228399a8645641247a6,32,59),(0x26ecdca7b6014f664adb52,35,39),(0x1ab03da6f49e0e8a35ccdc0,35,46),(0x474d6d4f23f4cacd845f7e,36,47),(0x344e71a2fb40eff83c5c1,38,46),(0x6c6995aa564b2abcb5245,38,49),(0x1b316ba634c62a9f3210e,38,57),(0xd5597ed6afb6a5a0955a2,38,58),(0xe0ed5a42adc8b4f85c19f,38,59),(0xfbdced9da5c2beb0c2c68,39,43),(0x57886a70d9f71ecefabbc,39,48),(0x8f2cbdd459df7e16003e5,39,54),(0x32f9d882451d085106408,39,59),(0x634693f80d09b70aba1a4,40,47),(0x43cf6e901a2fee40744bb,40,52),(0x16ec8c5d21a9aededa1679,40,55),(0x323832b27e14e2e7e5ecd,41,49),(0xa329d2e14cd4e36140b4f,41,54),(0x15fd68bd514f9ba5fe68f,41,55),(0x5b7e60627aa5e96cc8411,42,49),(0x377383bdba2bcd5c4abad6,48,50),(0x565894ce8d62b08e5fc751,48,57),(0x212ba490a2cd40c8363d19,50,50),(0x3d5e0895faa1a9310e76c0,51,58),(0x2ce4f8b56d31b1e0e98978,56,56)]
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
theorem conclusion : AffineWireTree.Solves t15899 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15899

namespace W113Vega13.C00.N15900
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15900
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15900.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,80624,0x110100201100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,0x1b23a,0x211011000011,[.raw 2 0x3d75ff5 10 0x1340133012b06013802]⟩,⟨2,13926,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020137020404]⟩,⟨2,0x19e2f,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1f81c,0x110121001110,[.raw 2 0x35ddf57 8 0x139020604013b02]⟩,⟨2,61290,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380201340133012b06]⟩,⟨2,38126,0x1001010211001,[.raw 2 0x1f77d7d 14 0x13b0203040137012c012b020108]⟩,⟨2,23878,0x1001010211011,[.raw 2 0x1f77d75 14 0x13b02030201060137012c012b06]⟩,⟨2,0x1c1c1,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x19082,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,69390,0x110120001110,[.raw 2 0x35dff57 8 0x13902013b020604]⟩,⟨2,1711,0x110120000110,[.raw 2 0x35dffd7 10 0x13a02013b0206020306]⟩,⟨2,13684,0x210010000111,[.raw 2 0x3df7fd5 8 0x133020134020c04]⟩,⟨2,0x20953,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020c04013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15900.length) := [(2421,0,0),(5044,0,1),(4705,0,2),(4577,0,3),(4947,0,4),(5261,0,5),(5040,0,6),(5038,0,7),(4892,0,8),(4842,0,9),(5046,0,10),(5012,0,11),(5007,0,12),(2836,1,1),(4760,1,2),(4960,1,3),(5738,1,4),(4386,1,5),(4609,1,6),(5526,1,7),(4811,1,8),(5203,1,9),(4248,1,10),(4915,1,11),(4540,1,12),(0x159bf1,1,17),(49195,1,38),(0x160a97,1,44),(0x691b7,1,51),(2533,2,2),(5078,2,3),(4544,2,4),(4879,2,5),(4927,2,6),(4870,2,7),(5066,2,8),(4979,2,9),(5074,2,10),(4974,2,11),(5031,2,12),(2549,3,3),(4558,3,4),(4965,3,5),(5011,3,6),(4958,3,7),(4988,3,8),(5037,3,9),(4952,3,10),(4990,3,11),(4983,3,12),(34835,3,38),(0xe5399,3,52),(2849,4,4),(4950,4,5),(4835,4,6),(5553,4,7),(4775,4,8),(5053,4,9),(4439,4,10),(4985,4,11),(4716,4,12),(2324,5,5),(4717,5,6),(4683,5,7),(5025,5,8),(4896,5,9),(5060,5,10),(4824,5,11),(4944,5,12),(2402,6,6),(4784,6,7),(5069,6,8),(4933,6,9),(5028,6,10),(4902,6,11),(4971,6,12),(0xa65dd,6,55),(2621,7,7),(4652,7,8),(4989,7,9),(4385,7,10),(4817,7,11),(4561,7,12),(0x91446,7,55),(2402,8,8),(4738,8,9),(4973,8,10),(4883,8,11),(4907,8,12),(2474,9,9),(4719,9,10),(4865,9,11),(4790,9,12),(0x23f0da,9,52),(0x26e03,9,57),(2662,10,10),(4856,10,11),(5114,10,12),(2445,11,11),(4864,11,12),(2468,12,12),(7717,13,39),(23872,13,43),(0x3a445,13,46),(0x21ca7,14,49),(0x19537,14,52),(90940,14,57),(416,15,39),(0x6b80f,15,49),(0x3451d,16,49),(0x28fae,17,52),(0x3802d,18,49),(0x34817,18,58),(2428,19,39),(0x1e6c1,20,51),(0x50c13,24,36),(0x54d8b,24,43),(0x7f7de,24,46),(0x198bc,24,51),(25966,24,55),(15146,24,57),(95398,24,58),(99933,25,29),(7550,25,39),(80873,25,43),(0x3d711,25,49),(0x23f31,25,55),(0x181ede,29,36),(2841,29,39),(0x8a411,29,43),(0x6794e,29,44),(9322,29,45),(0x107198,29,51),(0xb0b2c,29,52),(0x2c47d,31,49),(0x57f05,32,36),(0xc4575,34,49),(0x51cfb,35,36),(0x28b81a,35,46),(0xd470b,35,49),(49755,36,38),(15647,36,39),(12790,38,55),(6,39,41),(82034,39,44),(19110,39,48),(20952,39,51),(8236,39,53),(13887,39,58),(65836,42,49),(0x1b01b5,43,43),(0xe6bcb,43,46),(0x2423dc,43,52),(0x41e71,43,54),(0x2c8d21,43,57),(0xb9e18,44,55),(33719,48,58),(0x2b2d8,49,51),(0x107e2b,50,57),(40231,52,52),(0xb97bb,52,54),(0x2f455b,52,55),(0x883d0,54,58),(0x2229e1,55,57),(0x555ba,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(69141,![0,2,2,0,0,-2,1,-3,0,1,-2,3,4]),(317,![26,-33,-16,0,17,-40,-32,7,30,15,5,1,2]),(1326,![0,40,-7,0,33,-12,-7,27,-8,10,-29,0,-15])]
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
theorem conclusion : AffineWireTree.Solves t15900 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15900

namespace W113Vega13.C00.N15902
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15902
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15902.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x167af6b2814f950369a7a,0x110021000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x5b83de4c88891d3b1422,0x210011000011,[.raw 2 0x3df5ff5 10 0x13b0201380134013006]⟩,⟨2,0x13aaa07e59bfca0097c0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,0x10cb53f0d2d8e1c51bf8,0x211011000011,[.raw 2 0x3d75ff5 10 0x1340133012b06013802]⟩,⟨2,0x76972fd856e7d2ab4204,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x290828feb14d898d904c,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x95a4d1475ec4bb702254,0x110100201100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,0x365cfc169917351724ac,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x80ca24d7bbd81febe88,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380201340133012b06]⟩,⟨2,0x8ee58ee28e8f38df46c,0x11011000211,[.raw 2 0x3d75ff5 12 0x1390136012b022308013802]⟩,⟨2,0xf9cad64efbcee0e45b0c,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x6134a7a156774e84df00,0x110120001110,[.raw 2 0x35dff57 26 0x139024b3b643a323632354b330228032646191e180a1701e115]⟩,⟨2,0x26033e28eefa3782101c,0x110110200100,[.raw 2 0x35d7fdf 29 0x1f03b5537783519333c2e022922200e1d0a1b6a1801e615013a020104]⟩,⟨2,0x241fcf9255906d519228,0x1010020001111,[.raw 2 0x1dfff55 29 0x1310201823b05355f341e2e3c2c01291e250e1d021940180c0d019b17]⟩,⟨2,0x2093b8a563e524b6bb04,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013402]⟩,⟨2,0x20622a394e5b9c6425f4,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020c04013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15902.length) := [(0x50ddb6a509ddbb67e3b40,1,14),(0x327a167dd6df5535f7d10,1,17),(0xf3ce84964c650c0eb000,1,32),(0x3167765e074d669c81b18,1,33),(0x303c31de5214eec4d598,1,42),(0xa4562f81ae2a680a83f8,13,46),(0x28b5e3d0750d4d1a54e8,14,59),(0x15f9d7dc9b70219501618,16,49),(0x8fa16c03a9bb0a72b34,17,39),(0xc48912b2bb48086897e0,17,53),(0x1ae1d402bee7be8d6340,18,29),(0x17d661750be57b816bc80,19,35),(0x28ce44d9d9474aeebd618,20,24),(0x16da390c4f6164db9e08,20,25),(0x71d64f34a791a81542dc,20,46),(0x139010dc0d2e63b343656,20,59),(0x102ffdd80d75e7f6c5eb4,21,49),(0x1e92693778fd86bd84b0,21,58),(0x2825b880a3566ec275ec,22,58),(0x775638871d4fc7a31440,23,43),(0x4f84e9647af0276cbc40,23,55),(0xb0058a2effb180908d78,24,24),(0x1a418a8f2d7312e30a260,24,25),(0x10edc776c037ff7d137e8,24,29),(0x2d3247220c4708bcf6460,24,55),(0xfc8e5385e378b45bcc58,25,25),(0x201602ce8b84ba08fbd4,25,46),(0xcaa40cc19cc9befd64f4,25,49),(0x1da35737f563880f75874,25,54),(0x4c75a08e6cce88c51048,25,58),(0x28086ba848dcf9f1101e4,26,49),(0x162a19de9c502820922a8,26,55),(0x958931b378a902b5d56,27,59),(0x6aa417ee0233b86dfd0,29,29),(0x2e8cf26b32f19dcc31cc,29,39),(0x6fdebbe46732a391a5c,29,40),(0x115e7ceec85d3f9f9544,29,41),(0x1460fd152a02c4b3c31c,29,42),(0x1f5bb4cd3612c0334098c,29,47),(0xb7f291563408dd3064f0,29,53),(0x192caf5ed9889b0d13354,29,57),(0x580b6f5e85fd6634fb6e,29,59),(0x193ce08c659bf008ba4fc,30,49),(0x830615f9219aa3cb25f8,31,35),(0x18d83ab97bb9e14fe2928,32,36),(0x111729af6bbfb5d0615a0,32,46),(0x70ad9f09e10bd56eafe4,32,49),(0x77ed15a02ef0797a928,32,54),(0x6cb28dac256a0c234d7c,32,58),(0xc8cc7e27d73b752d3638,35,39),(0xb1e724d6087d3aac184ec,35,46),(0x7d1c0e15a47d5bc5f78,35,54),(0x19064e2d57c28953454c,36,38),(0x4542ee9de2c65d089114,38,49),(0x327250c896c3628ca9ea,38,55),(0x296ad4e9ed6d4a2e749c,38,58),(0x353c57b8309ceb980bef,38,59),(0x1a677ff96c4a736f9b0,39,39),(0x3bb650977ee55dd2ac6c,39,44),(0x273591fc76f31998df14,39,49),(0x2e4fad37beb6546ee1ec,39,53),(0x17e53d756635f47d3cd8,39,54),(0x1d4e83f5f7f765a625a4,39,55),(0x2c77294271a8311656ca,39,58),(0x41687f99bf0e06aa42ea,39,59),(0x1a472e6f8ed5b514fb54,40,49),(0x340847b10068ae23a4aa,40,55),(0x19ec57b6d987c9aa290b,40,59),(0x451d8473e2ddb3fc382e,42,49),(0x1a6e6b4579099a1e17f6,42,55),(0xb0fde3a6c8b4a05a062,42,59),(0xc8cb109931eb5c93597e,50,56),(0xde1e3dae4c7243a3a0f8,51,56),(0x13eef7a98b8dde4fda4fe,53,54),(0x2ad15ff9721c38105e836,56,56),(0x2a59b10f4fe956e31d422,58,58)]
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
theorem conclusion : AffineWireTree.Solves t15902 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15902

namespace W113Vega13.C00.N15903
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15903
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15903.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,6838,0x110100201100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,26384,0x120100111100,[.raw 2 0x37df55f 8 0x137020404012b02]⟩,⟨2,0x1c4db,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1a84e,0x120100101100,[.raw 2 0x37df75f 19 0x137020531052b0220021d02190218020d0a0f]⟩,⟨2,0x35084,0x110010000211,[.raw 2 0x35f7ff5 8 0x13302013b020604]⟩,⟨2,37884,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,74078,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013b02]⟩,⟨2,29415,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,14432,0x1021011010011,[.raw 2 0x1f75df5 19 0x531052b0220021d02190218020d0a0f013702]⟩,⟨2,88840,0x120101010001,[.raw 2 0x37dddfd 12 0x12f02013b0139012b022308]⟩,⟨2,72119,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,82872,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,95298,0x110210001110,[.raw 2 0x35f7f57 29 0x13902143a0a3614350534052e0a2b1e24061d06190418021702122819]⟩,⟨2,30068,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15903.length) := [(13371,0,0),(28046,0,1),(28035,0,2),(27596,0,3),(28536,0,4),(26948,0,5),(27318,0,6),(28383,0,7),(28959,0,8),(28686,0,9),(27031,0,10),(26439,0,11),(28832,0,12),(13234,1,1),(28014,1,2),(27716,1,3),(27047,1,4),(27518,1,5),(27762,1,6),(26673,1,7),(27989,1,8),(27526,1,9),(28725,1,10),(27899,1,11),(27962,1,12),(0x5e349,1,13),(0x7406b,1,14),(0x35bd0,1,24),(49942,1,38),(49401,1,39),(0x28e01,1,43),(0x100bca,1,44),(0x188b12,1,51),(13784,2,2),(27757,2,3),(27593,2,4),(28034,2,5),(27859,2,6),(27807,2,7),(27167,2,8),(27435,2,9),(27765,2,10),(28144,2,11),(27290,2,12),(13890,3,3),(27612,3,4),(27756,3,5),(27752,3,6),(27788,3,7),(27745,3,8),(27748,3,9),(27762,3,10),(27761,3,11),(27779,3,12),(0x68ad37,3,35),(13562,4,4),(27836,4,5),(28038,4,6),(26831,4,7),(27261,4,8),(27210,4,9),(28599,4,10),(28483,4,11),(27252,4,12),(13593,5,5),(27532,5,6),(27877,5,7),(28673,5,8),(28295,5,9),(27634,5,10),(27031,5,11),(28616,5,12),(13807,6,6),(27945,6,7),(28191,6,8),(28050,6,9),(27475,6,10),(27295,6,11),(28148,6,12),(0xb56d6,6,57),(13304,7,7),(27435,7,8),(27163,7,9),(28849,7,10),(28424,7,11),(27401,7,12),(0x39455,7,49),(13043,8,8),(26710,8,9),(28104,8,10),(29144,8,11),(26244,8,12),(13502,9,9),(28297,9,10),(28731,9,11),(26822,9,12),(13320,10,10),(26970,10,11),(28114,10,12),(13166,11,11),(29069,11,12),(0xc94bd,11,29),(0x32e04b,11,49),(13196,12,12),(79121,13,46),(61317,13,55),(0x420a9,13,58),(0x3cb0e,16,49),(0x22805,17,52),(79488,17,55),(0x73dd3,20,57),(54155,21,57),(11391,23,49),(0x321ff,23,57),(76882,24,36),(1361,24,46),(78660,24,59),(62531,25,29),(0x1e4ed,25,49),(0x1b0d4,25,54),(0x724f5,25,57),(0x62c5d,25,59),(61103,26,57),(0x134986,29,36),(2647,29,39),(0xb2391,29,51),(0xa31e9,29,52),(0x2f3a5,29,56),(0x22063,29,58),(0x1e985,30,49),(36882,30,57),(55096,31,49),(45712,32,52),(0x1d6b3,32,57),(0x1949d,33,57),(0x689db3,35,36),(46035,35,39),(0x2d4e90,35,46),(0x13cb29,35,54),(0x17bcf3,35,58),(0x64e43,36,49),(0x42701,36,57),(0xbc69c,36,59),(4829,38,46),(30475,39,52),(32994,39,55),(43225,39,59),(34989,40,49),(0x195de9,43,43),(0x9f060,43,44),(0x97a71,43,51),(0x2ecad,43,54),(0xe6be3,44,55),(0x96a85,46,49),(0x6cf22,49,50),(0xbc9bb,49,57),(0xa496b,50,55),(68208,51,55),(32721,51,58),(33703,52,53),(0x24daa,52,59),(0xe498b,54,57),(94561,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1acb7,![1,-2,-3,0,0,1,0,3,2,-1,2,-4,-3]),(86226,![2,-1,-2,0,0,-1,-4,0,0,2,0,2,0]),(355,![37,-9,-11,0,-23,21,13,-23,-39,-29,24,40,-36]),(1874,![21,12,-14,0,21,-40,19,-7,12,-4,5,5,-4]),(217,![2,40,-11,0,18,14,1,30,-21,-1,-28,4,-18])]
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
theorem conclusion : AffineWireTree.Solves t15903 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15903

namespace W113Vega13.C00.N15907
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15907.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,6930,0x211011000011,[.raw 2 0x3d75ff5 10 0x1340133012b06013802]⟩,⟨2,25347,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020137020404]⟩,⟨2,82028,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,23544,0x120100111100,[.raw 2 0x37df55f 8 0x137020404012b02]⟩,⟨2,0x1bcaa,0x110110201110,[.raw 2 0x35d7f57 17 0x5320a22041e021d021802100f0d013902]⟩,⟨2,55422,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,56477,0x110110001112,[.raw 2 0x35d7f57 32 0x1e3b1937143378322d31322e01286424241f2e1d24181212101001eb1b013902]⟩,⟨2,37753,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380201340133012b06]⟩,⟨2,66656,0x1020110101110,[.raw 2 0x1fd7757 17 0x5310a2402200219041402100f0d013c02]⟩,⟨2,97441,0x110101010002,[.raw 2 0x35dddff 12 0x12f020138012e012b020308]⟩,⟨2,22082,0x1001010101112,[.raw 2 0x1f77757 12 0x138012e012b020308012f02]⟩,⟨2,18005,0x1021011010011,[.raw 2 0x1f75df5 19 0x531052b0220021d02190218020d0a0f013702]⟩,⟨2,26839,0x1001010100112,[.raw 2 0x1f777d7 12 0x138012e012b06012f020304]⟩,⟨2,80094,0x1001011210001,[.raw 2 0x1f75dfd 10 0x1390207040137020104]⟩,⟨2,0x1c775,0x210010000111,[.raw 2 0x3df7fd5 10 0x1330201380134012b06]⟩,⟨2,66303,0x110010000112,[.raw 2 0x35f7fd7 23 0x133021939053614240221021d04170614061228032813]⟩,⟨2,18637,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013402]⟩,⟨2,86009,0x121001010001,[.raw 2 0x377ddfd 17 0x13c0205310a2402200219041402100f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15907.length) := [(1976,0,0),(4463,0,1),(4353,0,2),(4203,0,3),(3912,0,4),(4249,0,5),(4308,0,6),(4531,0,7),(3943,0,8),(4625,0,9),(4301,0,10),(4476,0,11),(3836,0,12),(1971,1,1),(4056,1,2),(4180,1,3),(4295,1,4),(4340,1,5),(4409,1,6),(0x13b1fc,1,7),(4504,1,8),(4072,1,9),(4112,1,10),(3559,1,11),(4327,1,12),(34906,1,25),(7273,1,38),(7675,1,39),(0x2f185c,1,44),(0xa6f71,1,51),(0x307e5a,1,59),(2109,2,2),(4246,2,3),(4495,2,4),(4203,2,5),(4061,2,6),(3874,2,7),(4495,2,8),(3844,2,9),(4143,2,10),(4162,2,11),(4542,2,12),(2133,3,3),(4209,3,4),(4203,3,5),(4182,3,6),(4260,3,7),(4218,3,8),(4208,3,9),(4236,3,10),(4227,3,11),(4234,3,12),(0x1cad4,3,22),(69408,3,24),(36543,3,26),(0x16c2fa,3,60),(1941,4,4),(4239,4,5),(4400,4,6),(4585,4,7),(4180,4,8),(4452,4,9),(4329,4,10),(4144,4,11),(3804,4,12),(1887,5,5),(4325,5,6),(4241,5,7),(4261,5,8),(4210,5,9),(4495,5,10),(4484,5,11),(3899,5,12),(1922,6,6),(3943,6,7),(3797,6,8),(4271,6,9),(4043,6,10),(4718,6,11),(4700,6,12),(1816,7,7),(4141,7,8),(4020,7,9),(4079,7,10),(4488,7,11),(5030,7,12),(0x478ab,7,29),(69170,7,55),(1939,8,8),(4244,8,9),(4200,8,10),(4915,8,11),(4202,8,12),(2083,9,9),(4116,9,10),(3889,9,11),(4617,9,12),(43070,9,52),(2021,10,10),(4079,10,11),(4626,10,12),(1352,11,11),(4209,11,12),(0x1a479a,11,49),(1467,12,12),(0x94dc5,13,49),(92382,13,54),(54877,14,49),(93710,15,52),(30058,18,24),(88922,18,49),(0x5ef16,18,52),(0x3a044,23,49),(0x83d1d,24,36),(8042,24,39),(0x6f1a3,24,50),(0x3c9a7,24,55),(0x34c1c,24,57),(26537,25,29),(0x405d6,25,46),(0x19e9c,25,57),(79284,26,52),(0x1a817,29,36),(0x885f5,29,51),(0xbbe87,29,52),(0x8d684,30,49),(33609,31,49),(10744,32,39),(0x481fb,32,51),(0x6e551,32,52),(0xed09c,35,49),(44030,35,54),(0x3ac9e3,36,55),(0x1bb66e,36,57),(69912,36,58),(0x1bb5f1,36,60),(29477,38,46),(413,39,39),(12231,39,46),(11986,39,54),(43330,39,55),(25239,39,58),(30488,40,49),(0x1f7fe,43,43),(0x2073d,43,60),(0x6822a,44,55),(0xd2e70,46,49),(0x7b1d0,46,60),(0x327d3,49,50),(0xf4e30,50,55),(0x95772,51,58),(69633,52,53),(0xe69d6,52,57),(0xe6c25,52,60),(43992,54,59),(0x4e907,54,60),(0x8c658,55,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(47579,![1,-2,-3,0,-1,3,0,3,1,-2,2,-3,-4]),(29325,![1,-1,-4,0,1,-1,-2,-1,3,-1,1,-1,4]),(799,![6,10,-9,0,14,4,-25,-30,-14,-5,-9,33,40]),(604,![18,-21,-12,0,9,10,6,-11,20,-16,-11,-40,27]),(2594,![14,1,-12,0,12,-40,15,-14,19,-10,23,11,-5]),(429,![23,8,-36,0,2,-7,16,11,-28,40,-1,-10,8])]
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
theorem conclusion : AffineWireTree.Solves t15907 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15907

namespace W113Vega13.C00.N15908
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15908
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15908.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x26665,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x19ffc,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380201340133012b06]⟩,⟨2,92962,0x120100111100,[.raw 2 0x37df55f 8 0x137020404012b02]⟩,⟨2,7599,0x110100201100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,0x2247d,0x110110201110,[.raw 2 0x35d7f57 17 0x5320a22041e021d021802100f0d013902]⟩,⟨2,17264,0x110100201110,[.raw 2 0x35dff57 10 0x1370201040139020704]⟩,⟨2,26317,0x211011000011,[.raw 2 0x3d75ff5 10 0x1340133012b06013802]⟩,⟨2,0x2907e,0x110201010001,[.raw 2 0x35fddfd 8 0x12f02013c020904]⟩,⟨2,82784,0x1001010101112,[.raw 2 0x1f77757 12 0x138012e012b020308012f02]⟩,⟨2,33650,0x1001210101110,[.raw 2 0x1f77757 8 0x13c020904012f02]⟩,⟨2,21138,0x1021011010011,[.raw 2 0x1f75df5 19 0x531052b0220021d02190218020d0a0f013702]⟩,⟨2,31683,0x110010000112,[.raw 2 0x35f7fd7 27 0x13302053c1439053605310a240220041d0417041406121e032317]⟩,⟨2,23867,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013702]⟩,⟨2,90483,0x210010000111,[.raw 2 0x3df7fd5 10 0x1330201380134012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15908.length) := [(21884,0,0),(44702,0,1),(45831,0,2),(44887,0,3),(44457,0,4),(45112,0,5),(43682,0,6),(45674,0,7),(45348,0,8),(45848,0,9),(45249,0,10),(45691,0,11),(44796,0,12),(21977,1,1),(45281,1,2),(45067,1,3),(44539,1,4),(45444,1,5),(44804,1,6),(44402,1,7),(45654,1,8),(44338,1,9),(45853,1,10),(44651,1,11),(45492,1,12),(0x1c4b8,1,39),(0x4ba59,1,59),(21744,2,2),(45158,2,3),(46194,2,4),(44575,2,5),(44753,2,6),(45455,2,7),(45437,2,8),(44935,2,9),(45008,2,10),(44550,2,11),(45571,2,12),(22566,3,3),(44868,3,4),(45089,3,5),(45059,3,6),(45081,3,7),(45053,3,8),(45075,3,9),(45094,3,10),(45060,3,11),(45073,3,12),(69628,3,40),(0x25bf4,3,51),(0x11c08f,3,55),(0x18eb16,3,56),(0x23bd8e,3,57),(22097,4,4),(45275,4,5),(44825,4,6),(45173,4,7),(44817,4,8),(45377,4,9),(45380,4,10),(45370,4,11),(44013,4,12),(22105,5,5),(45178,5,6),(45070,5,7),(45290,5,8),(45450,5,9),(45243,5,10),(45565,5,11),(45298,5,12),(21594,6,6),(46042,6,7),(45906,6,8),(45762,6,9),(45343,6,10),(45459,6,11),(45700,6,12),(21567,7,7),(45018,7,8),(43800,7,9),(45253,7,10),(44737,7,11),(46082,7,12),(22175,8,8),(45096,8,9),(44501,8,10),(45041,8,11),(44546,8,12),(21909,9,9),(45213,9,10),(44307,9,11),(45576,9,12),(22068,10,10),(45050,10,11),(45229,10,12),(22125,11,11),(45167,11,12),(21613,12,12),(0x74709,16,49),(57249,18,49),(0x1db1d,20,51),(0x36964,24,35),(5867,24,39),(0x22c17,24,43),(0xac6cf,24,50),(0x77140,24,57),(0x12de6a,24,60),(0x18972,25,29),(87508,25,51),(0x538dd,25,54),(0x26669,28,52),(1366,29,38),(0x470ed,29,44),(0x28ff7,29,47),(0x58506,29,51),(0x4fa20,29,52),(0x4c4c9,29,56),(0x6e924,30,49),(0x3360d,31,49),(445,32,39),(0x28b51,32,51),(0xb987d,32,52),(0x66ea9,32,60),(0x5cc48,35,54),(0x99334,35,60),(0x182e5f,36,55),(0x2ed36,37,49),(15072,38,46),(21515,38,55),(24705,38,58),(7362,38,60),(755,39,39),(40200,39,46),(5193,39,54),(55986,39,60),(21931,40,49),(3351,40,55),(4087,41,49),(0x30b8e,43,54),(77547,44,49),(0x19ee44,44,55),(0x38e64,44,58),(0xb135e,45,49),(0xe7e07,46,47),(0x573ca,46,49),(59801,47,55),(0x1147da,48,52),(0x11da18,49,51),(0xf98b9,50,55),(0x772a5,50,57),(0x158340,50,58),(0x17c2a2,51,58),(0x105de8,51,60),(57795,52,53),(0x2dd92,52,54),(0x271fa,52,55),(0xf29dd,52,58),(0x32f52,56,56),(0x784fd,56,57),(0xc0cfd,56,60),(0x2e077,57,57),(0x8a2c6,58,59),(0x2ad945,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(733,![12,-25,-27,0,-3,22,-7,31,11,-14,24,-35,-40]),(583,![0,7,-40,0,31,-16,-37,18,21,11,-3,2,29]),(1063,![40,-5,-18,0,28,-2,27,-35,-4,-32,-6,-22,19]),(947,![21,40,-13,0,12,-10,22,25,-22,17,-23,3,-28]),(3807,![6,-3,-10,0,-7,-40,16,-9,16,6,34,17,-12])]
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
theorem conclusion : AffineWireTree.Solves t15908 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15908

namespace W113Vega13.C00.N15909
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15909
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15909.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3ebef,0x211011000011,[.raw 2 0x3d75ff5 10 0x1340133012b06013802]⟩,⟨2,52491,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,96561,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380201340133012b06]⟩,⟨2,0x247ad,0x110110201110,[.raw 2 0x35d7f57 17 0x5320a22041e021d021802100f0d013902]⟩,⟨2,0x1e22a,0x110110001112,[.raw 2 0x35d7f57 21 0x5330a320a24021f021d0218021402120f11013902]⟩,⟨2,50851,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x1cbe4,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,36944,0x1021011010011,[.raw 2 0x1f75df5 19 0x531052b0220021d02190218020d0a0f013702]⟩,⟨2,35632,0x1001011210001,[.raw 2 0x1f75dfd 10 0x1390207040137020104]⟩,⟨2,17059,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013702]⟩,⟨2,62869,0x110010000112,[.raw 2 0x35f7fd7 23 0x133021939053614240221021d04170614061228032813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15909.length) := [(10300,0,0),(20681,0,1),(20274,0,2),(20725,0,3),(20598,0,4),(20900,0,5),(20795,0,6),(21035,0,7),(20793,0,8),(20708,0,9),(21293,0,10),(20406,0,11),(20331,0,12),(10481,1,1),(20700,1,2),(20693,1,3),(21113,1,4),(20418,1,5),(20332,1,6),(20924,1,7),(21003,1,8),(20613,1,9),(20734,1,10),(20983,1,11),(20608,1,12),(0x1fc0ed,1,13),(0xd9d9e,1,17),(52183,1,38),(0x25b24,1,39),(0x13fae9,1,44),(0x1e9799,1,51),(0x1f59f0,1,54),(9884,2,2),(20733,2,3),(21018,2,4),(21437,2,5),(20405,2,6),(21499,2,7),(20980,2,8),(20211,2,9),(21366,2,10),(19989,2,11),(20669,2,12),(10371,3,3),(20695,3,4),(20742,3,5),(20734,3,6),(20714,3,7),(20709,3,8),(20682,3,9),(20723,3,10),(20736,3,11),(20730,3,12),(28983,3,38),(10476,4,4),(20452,4,5),(20525,4,6),(20667,4,7),(20979,4,8),(20848,4,9),(20399,4,10),(21114,4,11),(20973,4,12),(53878,4,39),(10572,5,5),(20877,5,6),(20174,5,7),(20130,5,8),(20879,5,9),(19854,5,10),(20551,5,11),(21166,5,12),(10408,6,6),(20918,6,7),(20546,6,8),(20721,6,9),(21250,6,10),(20435,6,11),(20032,6,12),(9983,7,7),(20617,7,8),(20984,7,9),(19839,7,10),(21322,7,11),(21500,7,12),(0x57710,7,29),(10505,8,8),(20761,8,9),(20570,8,10),(21331,8,11),(20701,8,12),(10298,9,9),(21057,9,10),(20408,9,11),(20602,9,12),(0x1b322c,9,52),(10142,10,10),(21437,10,11),(21005,10,12),(10390,11,11),(20450,11,12),(0x441d8,11,49),(0x298549,11,59),(9923,12,12),(1617,13,29),(0x2e494,13,59),(0x8dfcb,15,49),(0x70273,19,49),(0x21c9e,20,24),(2306,20,39),(0x7715a,20,50),(0x6da4a,20,51),(5523,21,39),(9892,22,39),(0x274a9,22,52),(0x1b683,24,24),(0x1de718,24,36),(0x1ee3a4,24,43),(18033,24,49),(0x10c1e7,24,50),(0x62ae6,24,52),(35858,24,55),(0x10c59e,24,59),(0x321bd,25,29),(6382,25,39),(0x40570,25,49),(0x6d8cc,25,55),(0x1660d5,25,59),(0x35536,26,49),(0x2c0e8,27,49),(0x129bcb,29,36),(7105,29,39),(0x5ab5a,29,43),(0x21306,29,45),(0xa17ae,29,51),(0x77201,29,52),(14929,30,39),(0x5a0cc,30,49),(0x4fff4,31,49),(0x51b42,31,59),(67566,32,46),(10750,34,39),(0x3b2c56,35,49),(30337,36,39),(0x348e3b,36,49),(0x34f6c7,36,55),(0x7df71,36,56),(0x2f535e,36,58),(0x135766,36,59),(22789,39,46),(23716,39,59),(8435,40,52),(0x9e7c1,43,43),(0x1326b3,43,50),(0x12e5a6,43,51),(0x681be,43,59),(0x20e27,44,49),(0x142f52,44,55),(0x57caf,48,52),(0x1579c2,50,50),(0x2371d,50,51),(0x88769,50,58),(0x9f770,50,59),(20316,51,58),(0x1287d8,52,55),(0x9107c,55,56),(0xb87c4,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(496,![18,4,40,0,-12,-24,17,-40,-11,16,-38,27,28]),(2470,![1,5,-26,0,5,3,16,-9,10,-10,3,-10,40]),(3181,![23,-9,-20,0,-24,-33,36,-14,0,8,40,9,-22]),(194,![9,-31,4,0,-26,40,19,-12,-38,4,-8,-38,-2])]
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
theorem conclusion : AffineWireTree.Solves t15909 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15909

namespace W113Vega13.C00.N15910
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15910
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15910.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x176dd97a6d5985a99cebe4,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x238d4dda71756eb0c2158,0x1000120101100,[.raw 2 0x1fdf75f 23 0x13a02053405330532052b0220021d02190218020d0a13]⟩,⟨2,0x8677acc2113a515b820e,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020137020404]⟩,⟨2,0x3144c0741e6ebc63fb0f2,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0xf9dd5803ca3012a551a78,0x110100201100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,0x428671994eae04203d262,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x1373ffd4bcc7ba58eac48,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380201340133012b06]⟩,⟨2,0x5f784e969cbbb77f70f2a,0x110201010001,[.raw 2 0x35fddfd 10 0x12f02013a0209020106]⟩,⟨2,0x3ed3e7ef5f52cccb48d6c,0x110201010011,[.raw 2 0x35fddf5 10 0x12f020104013a020904]⟩,⟨2,0x127072706ff3fcfbb2004,0x110100201110,[.raw 2 0x35dff57 26 0x137020104193a4b391936323319320228032632190a1701af13]⟩,⟨2,0x3fbd4a94a80581d86aba6,0x1011010001211,[.raw 2 0x1d77f75 8 0x131020904012c02]⟩,⟨2,0x2cf4557562b823fdcf9ae,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x5b420d73baaed9c1f4ed4,0x110101011002,[.raw 2 0x35ddd7f 14 0x1340131012f060138012e012b06]⟩,⟨2,0xe8cc275c84abf33d74988,0x1001010101102,[.raw 2 0x1f7775f 14 0x13a01390132020908012f020104]⟩,⟨2,0x153d1e258427a279edb7c,0x211011000011,[.raw 2 0x3d75ff5 10 0x1340133012b06013802]⟩,⟨2,0xa87ffb2442537ca143d72,0x111021000011,[.raw 2 0x357dff5 12 0x1340133012b06013a020404]⟩,⟨2,0x5c0b069bb882d98c3c460,0x1021011010011,[.raw 2 0x1f75df5 19 0x531052b0220021d02190218020d0a0f013702]⟩,⟨2,0x3cfd8ee8e7d4341998100,0x1001010100102,[.raw 2 0x1f777df 18 0x13a0139013302090801340131012f020108]⟩,⟨2,0x3a318613dca0f853999b6,0x1001010100112,[.raw 2 0x1f777d7 14 0x138012e012b0601340131012f06]⟩,⟨2,0x11b28981b86e6f5718d14,0x110010000112,[.raw 2 0x35f7fd7 23 0x13302053a0a39053405310221021d0217021402120f13]⟩,⟨2,0xa0e1ec3203d8f99bfb2f8,0x210010000111,[.raw 2 0x3df7fd5 10 0x1330201380134012b06]⟩,⟨2,0x166f71f1e73bcdca085bc,0x100101210100,[.raw 2 0x37ddddf 12 0x12c0201340131012b022208]⟩,⟨2,0x1e28fb596a375ac3ecb52,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x17ae89cb4dcc1fab54592,0x1001011210001,[.raw 2 0x1f75dfd 26 0x193a4b391936323319320228032632190a1701af130137020104]⟩,⟨2,0x3c9148603b90a2fb7dfd8,0x1010010200111,[.raw 2 0x1df7fd5 25 0x537233505334131052f1e2e01290c20121902144615013402]⟩,⟨2,0xa9944d6b7798100f3c66,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15910.length) := [(0xffc915114e991096efbfe,1,39),(0xafef930a1b76580557c70,3,40),(0x1e6bd3716a6ec47df13a8,13,39),(0x70876a1fe11507c682a5a,13,58),(0xdd940d5b042617fd3dd96,14,50),(0x1bf4f2fcd1f3e6cd7700d6,15,50),(0xb3ac85a4c088d5bc27220,16,49),(0xc094337711086e69623b8,17,17),(0x7b6f75e49a24c58b426a,17,39),(0x1aa5e7c141908525b9a24,18,49),(0xf73441ddf8eb3248c3ad2,20,46),(0x3baad216ecfcc74187cfe6,20,58),(0x3d4d7ff204bc33e5f0b78,22,25),(0x56eeaf60dfe1d76a35260,23,35),(0x93a245a3d68dcd31c69e4,24,46),(0x18829c020e9d60ca8a57b8,25,26),(0x2cc190ecd6f40b5057ef30,25,54),(0x11b5003bf3ed8a0a222586,25,57),(0x4a2d3ccf6d86a86ee18dc,26,26),(0x13c4ac59f6170fd9c88460,26,49),(0x1826d15ca130d1f3c34de,26,56),(0x956f9efe80fd1a40444c8,26,58),(0xb2302498d40a71d2ec5fa,28,55),(0x19e9ef54bc816e3324747c,29,29),(0xf276c03bfa6ad8a7d158,29,39),(0x76713a1a120d9930838c,29,40),(0x10b9152aa78cc38ee9b576,29,47),(0x25950ed630d547eb9aedee,29,52),(0x886c363b8a128a27d7834,29,55),(0x325585dbf15dbcbb0ca66,30,46),(0x2cd84b480d9fd1cb98548,30,49),(0x135c049fe94ddab5423b52,30,55),(0x36e97ceedac6792061c8,31,32),(0x277475cb6db153c3176c0,31,35),(0x300d582eafdb353f05460,31,50),(0x10fe3789ca76dba93f5fc,31,51),(0xa20e4b2c1ef8c77b52fc,32,39),(0xacdce84dd3b9ec75046fa,32,46),(0x11d11e547fbb59a603ff4e,32,54),(0xf1d96160c76d56a7af6e8,32,55),(0x217e7244433c41fa9fdc,33,39),(0x2047d39aa3b5f30358406e,33,49),(0x2a3b989c204bf4382b92a,33,50),(0x419137d670f770a07e784,35,38),(0x995f1ba920b81fdea50b6,35,39),(0x9c40354f1c257a228c20,35,40),(0x59c98358e7a2bfd5f5dc4,35,42),(0x22213497e363f0d4ee400,38,46),(0x18b0775a167ffdf97bf77,38,49),(0x1a8edb1cb42bca11eb12,38,50),(0xb3d116cd547a87dff79a,38,55),(0x9dff6a712857a6b55de12,38,58),(0x125f6286200e61e32b3d,39,39),(0x11800b147bc0b9cd2dcb8,39,49),(0x4d565f1d600057bbc3bb1,39,54),(0xa778ff3ac24bf6f6c0e3,39,57),(0x10d3ff4e2533f24e2078f,40,43),(0x210ac45c80890030e74ad,40,49),(0x732cda315c2f9943beb1,41,49),(0x16e854042c5ef257a4200,41,54),(0x1f72bc30319d6cb4c1c7d,41,57),(0x4908b2c5c2ccc248ff5f5,41,58),(0x23008cc7c3aeedfcb3f2e,42,49),(0x2f5b73073829860fe2008,42,51),(0xa30704582abde7aec7a71,46,46),(0x360960335f95e1c8f9d09a,56,56)]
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
theorem conclusion : AffineWireTree.Solves t15910 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15910

namespace W113Vega13.C00.N15913
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15913
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15913.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x80d1b,0x11012000011,[.raw 2 0x3d77ff5 12 0x1370201340131012c020c08]⟩,⟨2,4957,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0x239ec,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201340131012e020c08]⟩,⟨2,59716,0x110110200110,[.raw 2 0x35d7fd7 21 0xa3705330a2c0a22021d021806100f0f0136020c04]⟩,⟨2,51094,0x1100102111100,[.raw 2 0x17df55f 12 0x1340131012c020c08013702]⟩,⟨2,0x277e6,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,43259,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013402]⟩,⟨2,5664,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020c04013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15913.length) := [(12047,0,0),(24176,0,1),(24137,0,2),(24198,0,3),(24102,0,4),(24131,0,5),(24166,0,6),(24167,0,7),(24200,0,8),(24164,0,9),(24142,0,10),(24137,0,11),(24287,0,12),(12108,1,1),(24301,1,2),(24152,1,3),(24200,1,4),(24145,1,5),(24209,1,6),(23926,1,7),(24060,1,8),(24102,1,9),(24124,1,10),(24188,1,11),(24013,1,12),(0x15afee,1,13),(0x1ce473,1,17),(0xdbdd5,1,24),(15151,1,38),(88532,1,39),(0x2da54,1,48),(12332,2,2),(24251,2,3),(24187,2,4),(24292,2,5),(24275,2,6),(23582,2,7),(23940,2,8),(24022,2,9),(24135,2,10),(24300,2,11),(23930,2,12),(12080,3,3),(24212,3,4),(24167,3,5),(24166,3,6),(24017,3,7),(24099,3,8),(24113,3,9),(24128,3,10),(24175,3,11),(24107,3,12),(12039,4,4),(24155,4,5),(24192,4,6),(24113,4,7),(24161,4,8),(24143,4,9),(24202,4,10),(24155,4,11),(24373,4,12),(0x8769b,4,54),(12132,5,5),(24039,5,6),(24114,5,7),(24098,5,8),(24079,5,9),(24160,5,10),(24210,5,11),(23874,5,12),(12219,6,6),(23817,6,7),(24121,6,8),(24157,6,9),(24110,6,10),(24135,6,11),(24558,6,12),(12449,7,7),(24353,7,8),(24255,7,9),(24143,7,10),(24016,7,11),(23928,7,12),(12107,8,8),(24216,8,9),(24147,8,10),(24088,8,11),(24242,8,12),(12100,9,9),(24156,9,10),(24108,9,11),(24251,9,12),(12062,10,10),(24161,10,11),(24091,10,12),(0x5fd13f,10,36),(12110,11,11),(24014,11,12),(0x9b8c2,11,29),(0x1c60dd,11,49),(12430,12,12),(0x1aca5a,12,29),(0x1dc64d,12,34),(3923,12,39),(0x2ec75b,12,46),(0x163bb3,12,48),(0x14391e,12,49),(0x3afb48,12,54),(1308,13,39),(0x7017b,13,51),(0x353e9,13,54),(1415,13,55),(10173,16,39),(0x68007,16,48),(0x951d5,16,49),(0x38291,16,55),(83568,19,24),(0x293b3,19,35),(0x26a41,20,51),(33828,24,49),(0x936b8,24,51),(0x1e1a7,24,53),(0x3149d,24,54),(0x7e13e,24,55),(0xb1de2,25,34),(49954,25,48),(11333,25,55),(0x16cf89,29,35),(0x42cbba,29,36),(9461,29,39),(0x44257,29,44),(0x14f575,29,51),(0x96f13,29,53),(0x54d5a,29,54),(0x64131,32,36),(42995,32,54),(0x122ce0,34,35),(0x47ca32,34,36),(46336,34,38),(39777,34,39),(203,34,40),(0xa1553,34,44),(0x545f1,34,47),(0x230e58,34,51),(0x273e6b,34,53),(0x1a77d0,35,35),(0x794fd3,35,36),(97287,35,39),(0x1b8e0,35,47),(0x4da357,35,49),(0x2e8031,35,51),(0x249a00,35,54),(0x6f863f,36,49),(0xab8a9,36,55),(32369,39,44),(54016,39,47),(8280,40,55),(0xef555,43,51),(0xda876,44,49),(77893,47,47),(0x79c8e,48,51),(0xd7b66,48,53),(0x6d602,49,49),(0xe7a6b,49,51),(0x14708f,49,53),(0x153859,51,55),(0x31916,52,54),(0x1d2a11,53,55),(38921,54,54),(0x16e0e8,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1b997,![0,1,3,1,0,0,1,-4,-1,-1,0,1,0]),(1694,![2,-11,-33,-7,-3,-5,-13,40,12,8,1,-8,-1]),(84282,![1,0,0,3,0,-2,-1,0,-1,4,-1,3,0]),(4667,![6,-4,-11,-2,8,-15,21,-9,5,6,-3,-7,40])]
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
theorem conclusion : AffineWireTree.Solves t15913 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15913

namespace W113Vega13.C00.N15915
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15915
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15915.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x85c8322f9a0edb8,0x211011000011,[.raw 2 0x3d75ff5 10 0x1340133012b06013702]⟩,⟨2,0x7d376a0cf6fe408,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020538283714361435052f282c01270620061f4b13]⟩,⟨2,0x33f035f3f01f750,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370201340133012b06]⟩,⟨2,0xe90204f5bcbc988,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x95c2278cef8a358,0x110101010002,[.raw 2 0x35dddff 27 0x12f020f3705360a3519310a30192e01270a22021a021908122d17]⟩,⟨2,0x27c57aa624458f8,0x1110010000112,[.raw 2 0x15f7fd7 32 0x1370133012b06193803db36042a01270390241e1f501d50181e14281203db15]⟩,⟨2,0x4d98081e8961450,0x1001010101112,[.raw 2 0x1f77757 27 0xf3705360a3519310a30192e01270a22021a021908122d17012f02]⟩,⟨2,0x5df1d0ac36f18a8,0x1110110200110,[.raw 2 0x15d7fd7 21 0x53705330a2c0f2b0a22021d021806100f11013602]⟩,⟨2,0xe7464c7d4f8038,0x110110000112,[.raw 2 0x35d7fd7 34 0x7d3804bf33082a022703f4241e1f01821d01821832121e10058a1501370136012b06]⟩,⟨2,0x16d3e36c8be4c58,0x1110110000112,[.raw 2 0x15d7fd7 25 0x5370a330530052b1424021d021802120210020e0f15013602]⟩,⟨2,0x841d495cd70fd10,0x210010000111,[.raw 2 0x3df7fd5 10 0x1330201370134012b06]⟩,⟨2,0x248233427f34e40,0x1010010001112,[.raw 2 0x1df7f57 30 0x1310205362834502f642e2d2c19251422101d021906182812060d01b919]⟩,⟨2,0xc4bf4e50ad8180,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15915.length) := [(0x7cb0b7c90edeeb0,1,13),(0x318f9f2d076df1c0,1,14),(0x2bf26abed6d4b638,1,50),(0xf114e257139e7e8,1,51),(0x10d1bd40a982c96d8,1,55),(0x91c873f185fe868,13,53),(0xefa4bd759e33a2,14,56),(0x2762604d6087ce8a,15,56),(0x3df55914c53f5fa,16,56),(0x8ad2e33e6ed300,17,39),(0xa63576c28dec340,17,54),(0x30c3b3e079513a90,19,35),(0x2a2106345c37b180,19,55),(0x11a88f2b78175150,20,25),(0x51678a956aebb20,20,36),(0xeb6d40d83f1f78,20,39),(0x7f1844dd0ba220,20,51),(0x13be03901dc66998,20,52),(0xc0fc689acb44f8,22,39),(0x33bbaf47d0fef8d8,22,56),(0xc53869617285300,24,25),(0x2b7150bc20f9ff0,24,29),(0x5a3615aef7b63090,24,34),(0x41184ab04fb49da0,24,36),(0x239177b461ae50,24,39),(0x1d6a8b962aa21808,24,43),(0x3341cf0e1275f968,24,51),(0x2950adfa1e9bebb0,24,52),(0x92eedf53e7191d0,25,29),(0x1352f3a13d2c82a0,25,34),(0x4501b7c0df513670,25,35),(0x491eb2e422d0d1f0,25,43),(0x2564ab283fe62a16,25,56),(0x5f1870e67bfcc8e,26,56),(0x2b7150bc20f9ff0,29,29),(0x68cb2e2db467cd68,29,36),(0x2a1332187c2a100,29,39),(0xad22351e5902fc,29,41),(0x94906bac0e5de1c,29,46),(0x20e9385fd34c37e8,29,47),(0x419d001372904994,29,51),(0x2589df49ef89f414,29,52),(0x1f7baf37302f3cc4,29,53),(0x11652d5be44de94e,30,56),(0x16df044ac5284600,32,34),(0x7465b9e93d32b260,32,36),(0x2ff6e453ddb9800,32,39),(0x3d505789ccad800,32,43),(0x86bd0ef83a92e70,32,51),(0xc71015842320618,32,54),(0x16ef6bf81542818,34,41),(0x1b5bc4f6afc963f0,34,44),(0x100874eeac79fc688,34,47),(0x62f0d9e010502260,35,36),(0x2a4b09dde990380,35,39),(0x1574039757e9ec8,35,46),(0x41e7cdae8c29beb8,35,51),(0x2253b768613e4558,35,52),(0x10f4a779e2dd0cd0,35,53),(0xace25e1d5428dd4,35,56),(0x2bd1c22f9ff9e0,36,38),(0x56502895ef4bd710,36,43),(0x1d5efbfcf9a2710,39,46),(0x5498d6b2ed5db9c,39,48),(0x35a61df04655db8,39,51),(0xd6397ba23fc3d8,39,54),(0x248352a08fad140,39,55),(0xe7799ba4634865,39,56),(0x177f07bdc4bdef5,40,56),(0x20cf5b30b987cac,41,56),(0xa8cf3c950465d3,42,56),(0x142ac84c59f57524,43,44),(0x1a7b9ed5e9da96f4,43,47),(0x7861f6f408fcbc,48,54),(0x21701dc004c6ff20,51,51),(0x278c5d52869a8ae1,51,56),(0x24d65bc497bda580,54,54),(0x1a82f6b11f48fd28,55,55)]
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
theorem conclusion : AffineWireTree.Solves t15915 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15915

namespace W113Vega13.C00.N15916
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15916
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15916.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x45c30,0x211011000011,[.raw 2 0x3d75ff5 10 0x1340133012b06013702]⟩,⟨2,42819,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013702]⟩,⟨2,0x18ae8,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x33376,0x110101010002,[.raw 2 0x35dddff 27 0x12f020f3705360a3519310a30192e01270a22021a021908122d17]⟩,⟨2,24047,0x110010000112,[.raw 2 0x35f7fd7 25 0x133020a360531052f052b0a24021802140213021202110f15]⟩,⟨2,61915,0x1001010101112,[.raw 2 0x1f77757 27 0xf3705360a3519310a30192e01270a22021a021908122d17012f02]⟩,⟨2,0x24447,0x1010110201110,[.raw 2 0x1dd7f57 21 0x5310a2402200219041402100f0d01380136013306]⟩,⟨2,3515,0x1010010001211,[.raw 2 0x1df7f75 29 0x1310219383236323319304b2e01962c02270326321d1418281101fa17]⟩,⟨2,0x1dea3,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1370133012b06013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15916.length) := [(5308,0,0),(10691,0,1),(10367,0,2),(10682,0,3),(10898,0,4),(10456,0,5),(10577,0,6),(11179,0,7),(10538,0,8),(10667,0,9),(10450,0,10),(10527,0,11),(10451,0,12),(4999,1,1),(10303,1,2),(10634,1,3),(10270,1,4),(11020,1,5),(10325,1,6),(10428,1,7),(11062,1,8),(10182,1,9),(11752,1,10),(10475,1,11),(10426,1,12),(0x80929,1,32),(97844,1,38),(0x24bae7,1,55),(4938,2,2),(10817,2,3),(10687,2,4),(10865,2,5),(10167,2,6),(11530,2,7),(11069,2,8),(10609,2,9),(11323,2,10),(10200,2,11),(10028,2,12),(5291,3,3),(10578,3,4),(10670,3,5),(10720,3,6),(10289,3,7),(10612,3,8),(10606,3,9),(10592,3,10),(10713,3,11),(10767,3,12),(0x11248a,3,54),(5216,4,4),(10813,4,5),(10696,4,6),(10009,4,7),(10533,4,8),(10320,4,9),(10962,4,10),(10709,4,11),(10811,4,12),(5194,5,5),(10795,5,6),(10844,5,7),(10472,5,8),(10972,5,9),(9972,5,10),(10756,5,11),(10739,5,12),(5173,6,6),(11030,6,7),(10901,6,8),(10587,6,9),(11102,6,10),(10365,6,11),(10246,6,12),(4311,7,7),(10432,7,8),(10160,7,9),(10889,7,10),(11150,7,11),(11446,7,12),(5204,8,8),(10876,8,9),(10086,8,10),(10838,8,11),(10909,8,12),(5186,9,9),(11242,9,10),(10629,9,11),(10648,9,12),(4556,10,10),(10951,10,11),(11017,10,12),(61554,10,39),(5176,11,11),(10264,11,12),(5071,12,12),(71773,13,43),(17370,13,46),(0x22e78,13,49),(94770,13,54),(0x283ac,14,54),(54417,17,54),(0x47a35,19,35),(9261,20,39),(0x1c1b5,20,51),(0x6fa16,24,36),(9222,24,39),(0x8b2a4,24,43),(0xe16a2,24,51),(0x3836c,24,53),(0x5fdfa,24,54),(0x1957e,25,49),(2278,27,39),(49093,29,29),(0x2de1c6,29,36),(22773,29,39),(0x8ea17,29,43),(0x6a0bc,29,44),(0x1f553,29,46),(36875,29,47),(0xe7a74,29,51),(0xdaad1,29,53),(27946,29,54),(76005,30,49),(16543,32,34),(0x77433,32,36),(42496,32,39),(0x18bfc,32,49),(0x1c0db,33,49),(1782,34,38),(0x453c7,34,43),(0xacae8,34,44),(0xed904,34,47),(0x739fa,34,48),(0x1c2159,34,53),(0x3b2220,35,36),(0x18a17d,35,43),(0x3ac295,35,46),(0x5171c2,35,49),(0x148f12,35,53),(0x2029a,36,38),(0x58b95b,36,49),(49796,38,51),(49246,38,54),(64334,39,43),(8717,39,46),(56084,39,48),(48662,39,51),(44506,39,53),(57929,39,54),(29553,40,51),(0xacd14,43,43),(0xaaa3e,43,48),(0x16219c,43,51),(0xe7b36,43,53),(15305,43,54),(0x1c3f6,44,49),(0x3e7ad,45,49),(0x6c471,47,51),(0x20f29f,47,54),(0x1de7f5,48,53),(0x81809,49,49),(0xc7c7d,49,53),(0x14bc0a,50,51),(28151,51,51),(0x356d5,51,53),(0x1349bd,52,54),(0x12aa9a,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(27468,![1,2,4,-1,0,-1,2,-4,-2,1,-4,2,3]),(443,![8,24,38,-8,-2,-14,23,-37,-21,7,-40,21,29]),(0x1976a,![0,1,0,1,1,0,2,-1,-3,-1,-2,4,3]),(22302,![2,-3,-1,3,-1,-3,-2,0,1,4,1,3,0]),(1268,![12,-22,5,-5,-17,15,0,-40,6,-19,30,4,8])]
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
theorem conclusion : AffineWireTree.Solves t15916 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15916

namespace W113Vega13.C00.N15919
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15919
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15919.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xb596fdbda8d3ddb496fcc8,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0x19b545d871211059b9e1bc,0x1011012001011,[.raw 2 0x1d77f75 10 0x1340131012b06012c02]⟩,⟨2,0x16acc62146f7da864f8072,0x110201010001,[.raw 2 0x35fddfd 23 0x12f0219380f310a2e012728240a230a18081404122313]⟩,⟨2,0x23ce80eb99e27cc3246768,0x1001010100112,[.raw 2 0x1f777d7 12 0x12e020c0401340131012f06]⟩,⟨2,0xd45cfc1b8e34ee4f9dcc0,0x1001010121110,[.raw 2 0x1f77757 23 0x14380a31052b0a23042002190818021404100f13012f02]⟩,⟨2,0x7098b3dd2d336bd1e9be6a,0x101001020011,[.raw 2 0x377dff5 19 0x138020531052f0220021902180214020f0a0f]⟩,⟨2,0xba76f9dcdaba4988f164ee,0x101001010021,[.raw 2 0x377ddfd 17 0x1380205310a2402200219041402100f0d]⟩,⟨2,0x4ea500f7b4b300e3418c4,0x100102110100,[.raw 2 0x37df5df 10 0x12c0201340131012b06]⟩,⟨2,0x368b16fa26a9a7489c211e,0x100102111100,[.raw 2 0x37df55f 10 0x1340131012c06012b02]⟩,⟨2,0x393f4eb183332254574658,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b02220401340131012c06]⟩,⟨2,0x415871f769c83e43edfb82,0x1100101111200,[.raw 2 0x17dd57f 12 0x1340131012c020c08013702]⟩,⟨2,0x8bb61943501b267719204c,0x210010000111,[.raw 2 0x3df7fd5 8 0x133020134020c04]⟩,⟨2,0x46e792e0f8a50c2b521a8,0x1010010001211,[.raw 2 0x1df7f75 29 0x1310219384b373234322e01af2c022a03263223281d1418321102ac17]⟩,⟨2,0x2786185963dc815924a52e,0x1010010001112,[.raw 2 0x1df7f57 32 0x131020a3819343c2f732e4b2c022814250a230a221e1d021906182e1201e11b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15919.length) := [(0x1b1af31256a6d1a3bec5280,12,18),(0x28460d2b2dc85a3f0a5a10,12,39),(0x3ed07a05d1346d85e8392e,13,51),(0x56cda423a038ca19a1420,13,53),(0x762a58b2b4ef9dbe9e4614,14,24),(0x58a27c9b69307241c9b2dc,14,25),(0x1ac2567197dcc682c93c2e,14,49),(0xc55625c7a916a1e99ca5f0,14,53),(0x20320b79bbff09783f77da,15,49),(0x53775405d0b70f98980608,15,51),(0x8126962297a39dec1aeac,15,53),(0x5be65c4a04e109c32eebcc,16,18),(0x1cf3aff038fbfdd278ae14a,16,49),(0xd447b9d34a4b8bd4798e8,18,20),(0x424e5c33cb37d85c86ed88,18,24),(0x6f7ad1acd4ba4565b8d2a4,18,25),(0x779bbae8cde68a129d972c,18,52),(0x2e16c47f04e9b5a566782c,19,36),(0xa61a0b27f520d5260059a6,19,56),(0xf07e002ca97c9efdf47438,20,23),(0x7e3887ff759838063afa,20,39),(0xb5de0a0692868b0c78988,20,44),(0x1ff5804405e7d7f58f5449c,20,46),(0x21f7a9e65c3a546b688ddc,22,36),(0x215568743bf62bbee6b9b8,23,24),(0x3226c4f92e600099814dec,23,29),(0x389824d7ebcae01f41e794,23,34),(0x1c3f721d94a7c5e01807cd4,23,56),(0x3058602bcb4d9cc8270af0,24,25),(0xb83a0662ccec34e59ae78,24,40),(0x8f1bd9ad649077f2c0576,25,40),(0x2f18d837b15765aa356392,25,51),(0x3dbf6345658d9cd2b4828e,25,55),(0x5c2f744df530d6985edffc,26,56),(0x3224a573b558a7da67914f8,28,36),(0x7be8c579f245cc2455b78,29,31),(0x154830bc7afa6ff2ded1c80,29,36),(0x11fb6bfbd6051149d955a2,29,39),(0x57cae8efa24ac23d9fefb0,30,47),(0x75a50db91fdbb8cc502a6e,30,51),(0xcfc6bdc8ddc9aeb1bdeb22,30,55),(0x89c73d6c6586c49191598c,31,34),(0x1e49391d433ab36cf27283c,31,49),(0x4b4a13847c9e94d18f05d0,31,54),(0x8ead3d37f9354a1437718c,32,32),(0x137b17a43299f8ebed04a,32,39),(0xc0b380a92580f9baa5664,32,40),(0x17125936470ce228b8874f4,32,46),(0x4a5cae4b27d9bc6b8dd32,32,50),(0x2452f523cb3e0b8b8c92cfe,32,52),(0x25b09575535342570d1440a,33,56),(0x5c3da6c190b80e86a5c974,34,40),(0x2b14813381f66a9a8629c,35,40),(0x1e7420929e82c47afde968,35,42),(0x5bb776f9cefd5e9f475bc8,36,38),(0x204f5cc37bed296cbbb294,36,39),(0x293d258ebef5dec488dc64,36,41),(0x4ab3dce87907a42881fd4c,36,42),(0xbf1caa4a0f0800eeb0744,38,43),(0xa8dd208323699a064e208,38,51),(0x1014339fc3ef52ac09f5c,38,55),(0x1750bc30721e5cf8262ac,39,39),(0x19f52aff14b3620482fe44,40,43),(0x4b814b4857f36c4b9dce8f,40,47),(0x3c3a7db517305598b2c08f,40,49),(0x2c1864bc8e28b0de77c37d,40,53),(0x6f338b7614af7637fc27c,40,55),(0x222803e16554f2c6252775,41,43),(0x17f0e5f525fff628c2ddeb,41,46),(0x1233fafacfb590c8793b04,41,49),(0x25ce3e1935d57a87f72f85,41,51),(0xb4c1dbf49bc3eea8c21d,41,53),(0x33ce0fa2ca88f32e58c374,41,56),(0x8d9ba2108be60140dc4b2,42,49),(0x63bdd0e7180e589e84cd2f,48,53),(0xb49d9895b95b5123c56304,51,55),(0x61768a57607ae4bd3faaed,53,55),(0x70a79ea890574769aa68bd,55,55)]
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
theorem conclusion : AffineWireTree.Solves t15919 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15919

namespace W113Vega13.C00.N15921
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15921
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15921.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xff694e1ca930d94164,0x11012000011,[.raw 2 0x3d77ff5 12 0x1390201340131012c020c08]⟩,⟨2,0x277730884daf669100,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0x5916c34a57399b9aa4,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201340131012e020c08]⟩,⟨2,0x1b162e2218e1ba8f4,0x1100102111100,[.raw 2 0x17df55f 12 0x1340131012c020c08013902]⟩,⟨2,0x38058078117bb28a3e,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,0x2b13e5c27600dcb9b2,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013402]⟩,⟨2,0xf88eab97e8248ddf8,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020c04013402]⟩,⟨2,0x1788f44357e9e80da4,0x1010010001112,[.raw 2 0x1df7f57 30 0x131022334462f552e232c14250a230a220e1d021906182212040d019b19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15921.length) := [(0x734106f0eb8517d3700,1,17),(0x1ca89caa802ceca33cc,1,24),(0xf2df39b95c0d14224,1,32),(0x1681480b5d5f3a0ea6,1,38),(0x109545d94e8b546b9e8,3,47),(0x10f24c8bff82d1f2009c,10,36),(0x40fc6c8af3dfe4f18,11,29),(0x127470494213eeb4148,12,18),(0x1f10c497d3c987e1dd8,12,19),(0x3b8c8f3db6a34f0c4f2,12,46),(0x40fdf78e29201c8558,13,19),(0x3b45fcd4f5e25dc5d4,13,36),(0x47f469e0cf1388153a,13,46),(0x142561190754920324a,13,49),(0x18055e50da5fb648a,13,50),(0xcba7d4fbb871f5f3de,13,51),(0x18ac0b120e33ae9fc0,13,53),(0x451ec02a25630f6244,15,57),(0x206587e97fcca083160,16,35),(0x2dbfef58a0bc4cf22e,16,47),(0x133212c83454576b7ec,16,49),(0x10e640b50bc3fe130f0,16,57),(0x3aac780d6ed4c0f620,18,29),(0x695f49c4aedb1f502a,18,52),(0x115a500b0f87706bb0,19,24),(0x4c1f10b28916f2998,19,29),(0x7058acb1f87c4179ee,20,51),(0x6fe3bbd0679a126d26,20,53),(0x491bbda08e040ebed8,24,35),(0x15d5befd5375e3dda82,24,51),(0xea38fd1947dfd3be02,24,57),(0x5ee202abc2a45b2ba0,25,29),(0x861464fa5bb833256c,25,34),(0x19947895ed059cbc25a,25,49),(0x4dfbc167d3b1f105ac,25,53),(0x1248c9d2c9e5973619e,25,57),(0x269de1340c1e59af1b0,29,35),(0x5d36ecafe1be5220a30,29,36),(0xd42e9132789454254,29,39),(0x46c65cd00d346314bc,29,44),(0x39ad18d1b493befdf20,29,51),(0x197be0679bf10a28680,29,53),(0x738668257f6eb3ce08,30,57),(0x838613184680fd0380,31,49),(0x4f07466663da4b89d0,32,36),(0x7e747deab444ebe9684,34,35),(0x1563f7e9dfa110e898ec,34,36),(0x10fa917114df8f32a0,34,39),(0x4cd3bbe59edc98f5c,34,40),(0x1e9861d00c67c7f4e6,34,44),(0xb76947894aaab0c282,34,47),(0x2b6cc9101be0f3dd3d6,34,51),(0x7abd76c88871b133cb6,34,53),(0x2ee0621b5ef75d33b40,34,54),(0xae674f11fddd9d0844,35,36),(0x1c556ec2694449aebc,35,40),(0x5474c9fd22e345c27f0,35,46),(0x1aa5eabd871ca771a26,35,50),(0x4af38407a348f0020de,35,51),(0x468825b1437828df01e,36,49),(0x4b99312f781779c5258,36,54),(0x4c9f769c3b662331920,36,57),(0x14c20fa556419c9866,39,51),(0x795a011efdb9036b4,40,52),(0x170181e2fbab67f826,40,57),(0x15e744bb5fe729408,42,52),(0x9efa54f38f0fa3a068,43,53),(0x23f2e638ca44ad9fde3,44,49),(0x3f90c884733561eac0,45,49),(0xdb6c5116ce0cfef0c6,46,54),(0xeb93c666ccda8d343,47,47),(0xf1fd144db68a374d75,47,52),(0x1679ca5d8edfc5f4da8,49,49),(0x44a695a014d2f00936e,49,50),(0x9660d7d7f1f3d85d38,51,52),(0x384db1bdbe02ec2a993,51,57),(0x2f1e1bfc47bb2bae4f,53,53),(0x3efaf3ee8c35ab6011,53,55),(0x2979795c9cb5b246609,53,57),(0x156eb7ae232b6e5054a,54,57),(0x14f5339c4a1f0a27c43,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2c3d581071cb8e08,![26,-12,-19,7,15,40,-1,-6,-33,21,-24,-36,33]),(0x9510631fd2443103a0,![0,1,1,0,0,1,3,-4,-1,-3,2,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t15921 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15921

namespace W113Vega13.C00.N15924
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15924
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15924.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x41eed3a3f1b9db380b9cf564,0x211011000011,[.raw 2 0x3d75ff5 10 0x1340133012b06013902]⟩,⟨2,0x188109be3e2ce6de322948ac,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x4a1abe41b52c7f4b9aed474c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x130cd65fee2782ffc44157dc,0x210110101100,[.raw 2 0x3dd775f 10 0x1380134013306013b02]⟩,⟨2,0x63c79ef66a2410d1ffff8f6c,0x1100100111200,[.raw 2 0x17df57f 32 0x13902323a01aa37733519315a2c01822b02271a20061f06151011140e028419]⟩,⟨2,0x76bc283c76d4324fbb13e9c4,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x13b0201380134013306]⟩,⟨2,0xb085673f2660688fa1c80490,0x2101001010011,[.raw 2 0x377ddf5 6 0x13b02013802]⟩,⟨2,0x28356079d3dda383dd5a33e8,0x2010110101100,[.raw 2 0x3dd775f 6 0x13802013b02]⟩,⟨2,0x470895820df197c5581deb08,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x7c22187d5271bd900f04f484,0x110101010002,[.raw 2 0x35dddff 27 0x12f02053b05391e31232e0127061a0219021802160a1214033c17]⟩,⟨2,0x117cae72ecfafac43a9fee90,0x10110101102,[.raw 2 0x3dd775f 25 0x283a0a350f320a310128021f081e021a081802173215013b02]⟩,⟨2,0x41e4979f9b1dfd5bad17698,0x1010210101100,[.raw 2 0x1df775f 12 0x13802013b01370134022408]⟩,⟨2,0x5e87ff2fb59783e487860f90,0x110010000112,[.raw 2 0x35f7fd7 25 0x133020a3b0a3a05340a2b0a2402200219041802121e030f15]⟩,⟨2,0x37cd30bf4e279f54c958d6a8,0x110010001112,[.raw 2 0x35f7f57 23 0x132020a3b0a3a05340a2b0a2402200219041802120f13]⟩,⟨2,0x313edb15633886ebc2724670,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x1015ba72bccb9a053a9618d8,0x210010000111,[.raw 2 0x3df7fd5 8 0x133020134020c04]⟩,⟨2,0x2f08ede4fa06451f963631b0,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,0x2553bcd4af5de396825d7618,0x1010010001112,[.raw 2 0x1df7f57 32 0x13102323b193a6434642f02932e01c82c012a01290828461d0a185a1204a619]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15924.length) := [(0x20d18537f16f6077675627240,1,31),(0x557f2dce5adf2090b9af4bda,1,39),(0x31abaf31e837f9811dbe8dc4,1,42),(0x2b52f038640074c8b20a1db0,13,51),(0xa8d2acb81973e8c0ee912cb4,14,53),(0x2dea1d7b3dd1edd89223d098,14,55),(0x233e5458c0cbe4cd51be2460,15,24),(0x7c02dcde860d0b72b81a83b8,15,36),(0x1eaedc798b43755d86477c78,15,51),(0xeaf0696622d28417eac3060,16,24),(0x1c5e3c7a37e28838427304d0,16,49),(0x1a3444ca7186ebf4f37f1028,18,29),(0x4cd03425e1f4c199d4ce6e90,18,32),(0xbc368fed406ea11da92894e8,18,59),(0xb70979df416bc38d44529f34,19,59),(0x4ecc4ad99e7b82f0e46fa980,20,23),(0x1be0d0111a33a9c6307d8c228,20,36),(0x9c24c4b67efd7d6272bbb2a4,20,56),(0xa9da1a7c32f60e48edc44450,20,58),(0x70a9622a3b90076dd40a4ae0,21,53),(0x612450237d0d4c9dc49a4cc8,22,25),(0x1f2aabb6c91fe49f2ace35ec8,22,49),(0x3e5ae07bbf8526625a32e264,22,53),(0xf76d816ec6b38047a13d57c8,23,29),(0x118a0c77105993be8829e7a90,23,35),(0xf4a8a982f695a734d6d3140,24,25),(0x162098ac16e9cdfef3fd614,24,40),(0x2a48f15ff663cb66bab5cb4,24,41),(0x17352623973bf94a36e1f680,25,25),(0xbe07d4776219ffad13c45a8,25,40),(0x2f5b23c3e7fc50014a811b8,25,55),(0x5f53216ebdb9835dc391a768,26,49),(0xb84207065cb53f86919b728,26,51),(0x141bb096c8c7d37c2104ad06c,26,53),(0x5b1980a6b3dd17b67fb1c04,27,53),(0x106f482528ca324f686269da8,28,36),(0xcab51179dff119dfbce1967c,28,53),(0x46343910dfb408aed2a0d070,29,31),(0x70c902cca12daa89925c110,29,39),(0x10d4d2a0450ec81932fbdb68,29,44),(0xae87b236cbbd1c962b3cf538,29,47),(0x110df7d747f5b3fb15c86aa0,30,51),(0x5935cd03870bb8e09b2b5a08,31,32),(0x1e3f6e20117dad3ee36cdff0,31,35),(0x113b7dfb9730cd35140f4252,32,39),(0x35aae3551ec4a0acaf93c7c,32,40),(0xe4d5fd559d371818ee545ef0,32,50),(0x1e96c1172ab0cda8a3e318ae0,32,52),(0xe4c4df9607da34e0c9ad48ec,32,58),(0x286bd64f6e2eee2c4ba37df7c,33,51),(0x26ea854ce157558d21406e04,34,40),(0x44349e25b6ad4843a48d4250,35,42),(0x1ff687ebc9128b4b3e04a464,36,40),(0x801b84d471c05b3b2422bb4,36,41),(0x1ca97a5be41ea222e5f5717c,38,53),(0x3e73ea521035c7e3e464202,38,58),(0x166c28991b896603dc11902,39,39),(0x3e4f1ac826dc488256bbf55,39,49),(0x2d7074264da25812c9376e58,39,53),(0x3719589e70e2493737781bbf,39,55),(0x26715f8edaa4a750384ef35b,39,58),(0x4e975efa853a03f64a121a81,39,59),(0xcdf99caef936191a1969ef8,40,47),(0x246af9df13707aa2b50d8464,40,49),(0x307530fe71af3d38efe3e634,40,53),(0xf878802dd7a4af916b19e54,40,54),(0x2eb873d8fb7b70dd57c008aa,41,58),(0x4340a6c9a80c262f0aa2424,42,49),(0x17143beb82ef4611670cfd72,42,53),(0x2eae9b26198060bc4c239e6,42,54),(0x1d048e6f67f1a770e46a2492,42,55),(0xe969bfe115e2ffcf97fd335c,51,51),(0x1c965bbcabf52a1206fac1bf2,57,57),(0x42fbae2df19f6299c1161c410,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t15924 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15924

namespace W113Vega13.C00.N15926
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15926
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15926.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1159a62460e96bbd68a299da,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x125b647edbb0c9f04b671064,0x211011000011,[.raw 2 0x3d75ff5 10 0x1340133012b06013902]⟩,⟨2,0xcc4a412770856b9d8758a6a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1184320ad8805feaa3dfc64,0x1100100111200,[.raw 2 0x17df57f 32 0x13902323a01aa37733519315a2c01822b02271a20061f06151011140e028419]⟩,⟨2,0x1c01ee39c351ebf4bcc79fc8,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x9fa28c68dd836ffbb67d07c,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1390201340133012b06]⟩,⟨2,0xb413b682b9e8188bd50428c,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x8ead2b5e7406ee309a55470,0x110010000112,[.raw 2 0x35f7fd7 12 0x13302013a01350134040c08]⟩,⟨2,0xe926a11cf41612cc7643cbe,0x1010010001112,[.raw 2 0x1df7f57 25 0x13102053c053a0a34052f1e2e192c01280a1d02130a124115]⟩,⟨2,0x17d21f5dc81b9d4c745fc78,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,0x15214d07006b777d19aa3260,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020c04013402]⟩,⟨2,0xf2496515291f2dfd5b4af80,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x1797cbc21c8c8cbc1a86ebda,0x1010010001211,[.raw 2 0x1df7f75 32 0x13102323c193a6437323401c82e02f72c032707266423781d1e187811058a19]⟩,⟨2,0x33b1de5b6513d2e152d70354,0x10120101100,[.raw 2 0x3ddf75f 8 0x13b02013c020104]⟩,⟨2,0x8727f6c8e923b1a37e73510,0x1101021010011,[.raw 2 0x177ddf5 8 0x13c020104013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15926.length) := [(0x740560852c8d14f62713d904,1,14),(0x515b208ecdbd865de11942e8,1,17),(0x4f5ef096fadb63d8437c1790,1,19),(0x520b70bb1539b95495b1640,1,42),(0x396eb3e3c77c638ab2746de0,1,44),(0x12fc15f22bfa8fcb04f92e4,3,40),(0x350404de36d0c479f3f87d7a,13,51),(0x3f0ca4b1292f92c004ff2a66,13,53),(0xfae9890751c8c16ca72aeb2,13,55),(0x39dedb5afece7d4a4de9d4c4,14,35),(0x1bb36a89304cb8faa3358ee6,14,49),(0x43859db629f0688e5a0c1312,15,49),(0x1eb1787d907ddd7159a22e58,15,51),(0xd5d454404c3f54fd844edf8,15,53),(0xd090b3dfa48e1974ae94048,17,35),(0x62728ceabbb15cb0e99f3be,17,39),(0x79f2409d50379692de94974,18,34),(0xad70eb3cf4875b7b598fe9c,19,25),(0x51c52ab5de6ad6a0ec15afb4,19,35),(0x2309199b076e79b8ed6869ee,19,57),(0x124435771b7fa79191266a250,20,36),(0x2f2b5e839390858d5303ca84,20,46),(0xb4f205cd0af2634431f8e80,20,53),(0x24517674e0e4e0689c7bc01c,21,49),(0x91714894ccd58583e2103f56,22,53),(0xdea613d20e11e5d7251c49b4,24,34),(0x18ecfe5923cc17ae8c6d018,24,39),(0x235a2faefed3f2869049b3e8,24,43),(0xf9a76eaed9b934f622999cc,24,51),(0xd1d257de8bb03012879401c,25,25),(0x1a6017626a029620cee4e07c,25,46),(0x32b6bb3c51f159a69166636c,25,49),(0x89c269f8695c766bc14c4a6,26,49),(0x1d9cdfb5fe879ed5f5d23ae4,26,54),(0x5178359f33c59a7611d7477c,28,36),(0xfde9a60109dfdab965ed2c0,29,29),(0x497281fdc15d9061c4877d8,29,30),(0x34947c6ef8182fefcf239c,29,31),(0xc2adb3adb08f7ffabb8e128,29,36),(0xcea722d534506698fcc5e6,29,41),(0x3c07dbe137f43a0ea7545426,29,44),(0xd0bd0fe829354c7670c0f86,29,46),(0x4162d4bd77f03e152914c006,29,47),(0x303574a3c8f382986b81824a,29,51),(0x2f7d4a294f54433a062b106e,29,52),(0x3ec243cbbcc78c41a07fb946,29,53),(0x73d2a779bfbb359135e0b940,29,59),(0x7dfb819ed0b63a9b73ec2650,31,34),(0x4d9987c00d4c03b5b6261626,31,49),(0x883551d8c92dea2334fe9f90,32,36),(0x6e93eeebdb75b9049e97632,32,39),(0x1179a4d0bad813b03ce7dad6,32,46),(0x4da8db654cca2e1ace7021d6,32,53),(0x4c39b6e732da7c07a54d1ca,34,40),(0x25b036489cae93cad9364ed0,34,60),(0xa96ef87b4960dc29f65332d8,35,46),(0x2610eb12b0126acd5aeb67a,35,54),(0x2c9c0c117215b0cdbc42f830,36,58),(0xa4e715d6c7593592f2fb8ac,38,53),(0x6ad8ae4cf1acd6775709b,39,39),(0x175f5b96a9fd8ad04913f60,39,44),(0x157a8df13490684138e1250c,39,55),(0x174550d0d7000588cfda248,39,57),(0xa6f29058399e0f1a77ff23,39,58),(0x120acbdbbdf487ea2fcbd0a,40,49),(0x2a32f2c053f824ca86b271,40,53),(0xe8a95b282fa54887b6afde,40,59),(0x497696ffcd50bc03c74460,41,53),(0x2bebabd6c376de998493d66,42,49),(0x8bcc4c9f1bc9ffc364fb0c24,43,43),(0x13a0e0ab25e58976c849202d,50,50),(0x4bb6a80229e8edd3fb059fc5,51,54),(0xe03507477fa0dd6bab51049,51,57),(0x10ccb705a62d80539a82e688,53,53),(0xafbc376f6f442bdf55cf1be3,57,57),(0x6e34e3fb19ebea6cf54676c3,58,59),(0x44702734513f339705aedfce,59,59)]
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
theorem conclusion : AffineWireTree.Solves t15926 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15926

namespace W113Vega13.C00.N15927
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15927
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15927.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x284811f1d80583121fcc0,0x211011000011,[.raw 2 0x3d75ff5 10 0x1340133012b06013902]⟩,⟨2,0x731313cf1ebff7dd329e8,0x1012011000011,[.raw 2 0x1df5ff5 10 0x12b0201390137013406]⟩,⟨2,0x7a2f4685f88eeae5f4380,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x7e9f77fee98bc0565fb10,0x1110010000112,[.raw 2 0x15f7fd7 29 0x133020c040a3c193a1e350f34052f0a2b0220021904180a1202112d17]⟩,⟨2,0x6c555a020e195e0d7db08,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1390201340133012b06]⟩,⟨2,0x96ecbcb9a29f85ca1c48,0x1100100111200,[.raw 2 0x17df57f 32 0x13902323a01aa37733519315a2c01822b02271a20061f06151011140e028419]⟩,⟨2,0xb2fe5ea4cdc89989aec40,0x210010000111,[.raw 2 0x3df7fd5 8 0x133020134020c04]⟩,⟨2,0x36e5367fec2e0d74170c0,0x110010000112,[.raw 2 0x35f7fd7 27 0x13302193c0a3a0f350f31142f192b022008190a18161208113c17]⟩,⟨2,0xb25dbecd0dc0a881936e0,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x1d80fd2b81c522ee21150,0x1010010001112,[.raw 2 0x1df7f57 30 0x13102053a2334372f462e1e2c0f250a220a1d021904181c12060d018219]⟩,⟨2,0x59a0503cf198317b5ba0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1a70a72f8b861f6d64e88,0x1010010001211,[.raw 2 0x1df7f75 25 0x131021e370f340a2e322c0a250a23081d04181011020d4b15]⟩,⟨2,0x6c582d113faaee21ad780,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x43b13e95beb39f7e24640,0x1110010200110,[.raw 2 0x15f7fd7 29 0x1360223040a3c193a1e350f34052f0a2b0220021904180a1202112d17]⟩,⟨2,0x13d7cbf3948bf4da81980,0x1110210000110,[.raw 2 0x15f7fd7 27 0x136020a3c193a1e350f34052f0a2b0220021904180a1202112d17]⟩,⟨2,0x543595c1be1ab892271c8,0x1110100100102,[.raw 2 0x15df7df 10 0x13a020c020b06013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15927.length) := [(0x1c755e9ab6ea7bd28f1a90,13,36),(0x1c402234c94cb72cca6a6,13,39),(0x899bb8c1d0b6822849df0,13,50),(0x9654e575e9b54e01fc820,13,51),(0x2a08cfb54dcb97a834a808,13,53),(0x1adef1ed64b3e469e79f20,15,51),(0xb574f9a6962d9c26beb8,15,53),(0x35d04689be7c5925a21e0,16,24),(0x12a811e41556ae704ec420,16,49),(0x3e9bbdaab2f04fe5f6750,16,53),(0x7b611348adbc79df408e8,16,57),(0x3167ee696a07749f986f8,17,39),(0x1a24fab709068155040fc0,17,52),(0x5668b587a88a2d59d1eb0,18,57),(0x38e18b0701dcd2c707fb28,19,57),(0xa23ecb6b3b7eebde7c000,20,25),(0x9011f03f0c0bae75bf718,20,51),(0x16ae7ae8b17b93e70e850,21,43),(0x32068b1fcaeadc639da70,22,25),(0x9571e89ce1de74eadd458,22,53),(0xc851f0f649879018935c8,23,60),(0x85fbdad3107a4c7fd64d0,24,34),(0x85339e8985988d97a1ad0,24,36),(0xb28020b66499aad4a2e0,24,40),(0xacdbedb8e584a7a073f8,24,41),(0xf1af6f268f56e3616f010,24,52),(0xf188c50c388ae1c4f3ce0,24,54),(0x7da22ed2dfd9e49a06860,24,59),(0x6b7c875efad17253414f0,25,25),(0x3b4116058855f49cfcf8,25,38),(0x89393cb95c6d4d0b5960,25,41),(0x1cb8800bdfd169f720d2f8,25,43),(0xe3288304c75911ff16010,25,48),(0xbfc028e25e53bb611cdb8,25,58),(0xa6a0bd8b2a9523eb71160,26,53),(0x10e09a24483528067cd5e8,26,54),(0xa1500c195410464dced74,26,60),(0x263d4fe47e6e5ecabee850,27,51),(0x2fb743495ae98751a2a4f0,29,36),(0xf9871b9c591d3144aefe0,29,47),(0x26083c1bf59b91082204d8,29,51),(0x327f837c01552b13842f10,29,52),(0x10a681a1047fa078bfdfa8,29,53),(0x288e78e52bb23f1136e71c,30,60),(0x1bf57ce8a4b613e7b661ac,31,60),(0x86eb146d4d27a65339b04,32,60),(0x89e4a2804b894184b5460,33,35),(0xb691f3a2c2b12dbcbc0b0,33,51),(0x5e4e8e7adf6be2a404e6,35,39),(0x8c00fa4e8c624af17610,35,40),(0x6776842ecf2b10411e618,36,38),(0x1f496b7db345d4483900,36,55),(0xdd82eea3b1d203c012,38,39),(0xef0ae11607c39d7ef20c,38,43),(0x3594bdbc645bf286df714,38,51),(0x2386e4eca7369c099366c,38,60),(0x1960a97c2fb15d95822d,39,44),(0x4586250fd9198fdb347ca,39,47),(0x250707f5ede7c009ae6f,39,48),(0x632b3db8b146e23e716f4,39,55),(0x4403e226be3e33bfb488,39,57),(0x141a241669005acb3dc78,40,47),(0x66f01edafa0c75d0dbfe0,40,53),(0x330c3391e76dc1835e918,40,58),(0xed9d5045c19f362bfe68,40,59),(0x2b7704372aacbf9c4608,40,60),(0x462ee16b35649aa43d438,41,47),(0x69255523b67c66b55f90,41,51),(0x3bc92a18143d254b8d14,41,53),(0x2afe3c5da13cb5b0b2f0,41,55),(0x3e93d9a11a95488abfd86,41,60),(0x37e746fb37c900908de8,42,47),(0x18313c961d0a2a76ebee0,42,60),(0xbc745b16abe2740f1ce80,46,54),(0x1324d8439f93fb0378451c,54,55),(0x4a4369d597b44d1c98d00,59,59)]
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
theorem conclusion : AffineWireTree.Solves t15927 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15927

namespace W113Vega13.C00.N15928
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15928.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xd261197ab09ec479a1e,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0x8523c77a79c15d3cca2,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0xa98ce2de0d9d352894c,0x1001010101112,[.raw 2 0x1f77757 12 0x1340131012e020c08012f02]⟩,⟨2,0xafffbe988c88a6a18c0,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x2823d5ab7e5593dddb44,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201340131012e020c08]⟩,⟨2,0x7b522b9e05bd7367e30,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020c04013402]⟩,⟨2,0x10d493eb295631f10d78,0x110020000111,[.raw 2 0x35fffd5 23 0x13302053a05380a340a2b0a2402200219041802171413]⟩,⟨2,0x477fdcf04852057682,0x111021000011,[.raw 2 0x357dff5 23 0x1340133012b06013a0231012f012c062404230218050f]⟩,⟨2,0xcce04629b1820be9e74,0x210010000111,[.raw 2 0x3df7fd5 8 0x133020134020c04]⟩,⟨2,0x5d78d7dd6579d826b40,0x1010010001112,[.raw 2 0x1df7f57 30 0x131022334462f552e232c14250a230a220e1d021906182212040d019b19]⟩,⟨2,0xcb7cce8993caaebba28,0x1010120101100,[.raw 2 0x1ddf75f 10 0x13802013a012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15928.length) := [(0x547cfebeb0bbab2436b8,1,17),(0x116cef997940094263306,1,44),(0x10efbf65e651e85f3f07a,10,53),(0xdc226f1aefe55d53eb0,15,51),(0x7cda2b88533045c9ad0,16,43),(0x908cc5c5f78f6b194b0,16,49),(0x884a95e6e533203ffa,17,39),(0x185543f9cee86d50db40,17,58),(0xda9958489798c9557d0,18,29),(0x1531eba382d9d815d410,18,34),(0x7cdad17d92c35b951804,18,35),(0x172e34ef3a698f410662,18,49),(0x87ebf103b0f9194ae8,18,58),(0x2dd26d8573c1ecbabaf2,19,58),(0x74f99b3a0f2211a98914,20,36),(0x9971de8a327720879a4,20,43),(0x37d828c2adee5cbae034,20,46),(0x435263991f4a0c5fcfa,20,53),(0x15e6083efb9827c14208,21,36),(0xde90f6bda0a6fa9afcc,23,34),(0x634bde0ebcfceeaab6dc,24,36),(0x6808a9badcbc953f98,24,39),(0x43ccdfd757cb91eee5e,24,51),(0x27838050117e5c369e46,24,53),(0x5a381463ebb7558d560,25,25),(0x146ff521ef97a503aa6c,25,43),(0x3cff20f65fb2107fa59c,25,49),(0xe18c32f9cd4a55e1570,25,55),(0xa830ae298a825f896f6c,29,36),(0x417f95770cfc4bd7bfe,29,39),(0xab072926a25cfaa17d8,29,43),(0x1018e5ba3e183b9ce79e,29,46),(0x25ab9948bf8528268c5a,29,47),(0x4deed740b4cf296ad4e6,29,51),(0x47cabbaf0eff1004a45c,29,52),(0x2407daa97ffc0862a6e,29,53),(0xec453e88d7ea2dbc384,29,58),(0x15ddb383bcc357724aaa,30,49),(0x29a3fdf66ca80f6bd894,31,34),(0x55cf9cf5a26fe53262ac,31,35),(0x271a062df537ad9a6bc8,32,36),(0x589d208d8682a7bee44,32,39),(0x294fabbf2529e3d5a730,32,46),(0x330d6690c853e5f92ebc,32,53),(0x2d2fabe82114e586482,34,40),(0x1dbaf6191294530366a0,34,51),(0x1644ff583cd7154699da,34,53),(0x1f8b0112fd1f28fb9fcb4,35,46),(0x60fee227a4665c10c608,35,49),(0x4d2806dcbdba72f0698,36,38),(0x201c6f361eda9850bc2,36,41),(0x1da5c29997d1018e412c2,36,47),(0x93fe33100f4f99b68834,36,49),(0x52333aca367259ebae,38,39),(0x21afe973dfbfc3e7617,39,43),(0x1db13876080b9e27e78,39,47),(0xd246097fb2906a3c60a,39,49),(0x8e53e02848206a1f87,39,52),(0x16478ea2cc481d276b7,39,55),(0x112aca52292a68d543,39,56),(0x276d5e4aa33902c08b6,40,51),(0x2ce785cd6ee722d6fd,40,53),(0xf0a5faf9529ea54f9d,41,43),(0x5d824f0eefe78f1b8c18,43,43),(0x742bdb15aaf755d2785e,43,53),(0x711e1845cb08f487e1d1,46,54),(0xcf3aa70e726772bc9d2b,46,58),(0x4ba5423e3381ebf47c27,47,50),(0x4fdc2927da2403492ea0,47,53),(0x14aaed421869c1f4cf4,49,49),(0xc5ae644f2ff01b7aefeb,49,50),(0xba119540e8e739073e1e,49,58),(0x45f057a5f473eb7c09b1,51,54),(0x3f9627b83a9c1b4bb304,51,55),(0x4160edec6c78429277ac,51,58),(0x2de61749dc95db570144,53,53),(0xbc3569ce7a1a40e8022,53,55),(0x26cfa13193d9fe9d8840,57,57),(0x6782b0cff4fd45882839,57,58),(0x2fb8b612f5cc95dd94fc,58,58)]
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
theorem conclusion : AffineWireTree.Solves t15928 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15928

namespace W113Vega13.C00.N15929
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15929
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15929.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,76687,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0x1fae1,0x210010000111,[.raw 2 0x3df7fd5 10 0x1330201370134013006]⟩,⟨2,50231,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,6139,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1370133013006013402]⟩,⟨2,0x2c3b7,0x1001010101112,[.raw 2 0x1f77757 14 0x137013401310130012e0a012f02]⟩,⟨2,0x44fbe,0x110101010002,[.raw 2 0x35dddff 14 0x12f020137013401310130012e0a]⟩,⟨2,0x282de,0x111021000011,[.raw 2 0x357dff5 23 0x1340133012b060537053305310a240220021906180f0f]⟩,⟨2,12136,0x100102111100,[.raw 2 0x37df55f 10 0x1340131012c06012b02]⟩,⟨2,96739,0x100120111100,[.raw 2 0x37df55f 33 0x69374b35643401eb332d32462c0128642464220c200a1e5c18080f02931b012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15929.length) := [(2951,0,0),(5508,0,1),(5942,0,2),(6129,0,3),(5492,0,4),(5964,0,5),(6209,0,6),(5870,0,7),(5538,0,8),(5887,0,9),(5989,0,10),(6071,0,11),(5736,0,12),(3501,1,1),(5744,1,2),(5215,1,3),(7046,1,4),(5771,1,5),(4715,1,6),(5890,1,7),(7001,1,8),(5947,1,9),(5465,1,10),(5031,1,11),(6480,1,12),(0x176b76,1,17),(0x51134,1,24),(2925,2,2),(5911,2,3),(5808,2,4),(5851,2,5),(5989,2,6),(5894,2,7),(5748,2,8),(5846,2,9),(5911,2,10),(5937,2,11),(5826,2,12),(3100,3,3),(5233,3,4),(5869,3,5),(6540,3,6),(5857,3,7),(5240,3,8),(5805,3,9),(6118,3,10),(6342,3,11),(5527,3,12),(29982,3,39),(0x578f5,3,43),(0x1ddccf,3,51),(26327,3,55),(3509,4,4),(5876,4,5),(4609,4,6),(5904,4,7),(6936,4,8),(5979,4,9),(5387,4,10),(4943,4,11),(6466,4,12),(2915,5,5),(5916,5,6),(5868,5,7),(5792,5,8),(5851,5,9),(5892,5,10),(5908,5,11),(5834,5,12),(3565,6,6),(5854,6,7),(4734,6,8),(5787,6,9),(6352,6,10),(6797,6,11),(5253,6,12),(2935,7,7),(5912,7,8),(5854,7,9),(5869,7,10),(5861,7,11),(5894,7,12),(3451,8,8),(5955,8,9),(5443,8,10),(5069,8,11),(6429,8,12),(2922,9,9),(5845,9,10),(5806,9,11),(5874,9,12),(3026,10,10),(6232,10,11),(5629,10,12),(0x1e1f01,10,36),(3292,11,11),(5421,11,12),(3089,12,12),(0x1e7f1,13,46),(0x625e3,13,51),(0xba05e,13,55),(19170,14,39),(29734,14,49),(0x22c68,15,53),(0x18ffc,16,49),(0x7fe09,17,34),(599,17,39),(0x62365,17,55),(0xa6317,18,35),(0x357cc,18,43),(0x4c5f0,20,36),(87632,20,53),(4867,21,53),(0x3091b,23,49),(0x6f9c7,24,34),(0x3ca54,24,36),(0x832b8,24,49),(16013,24,53),(94539,24,54),(0x35cd8,24,55),(0x5f312,25,49),(0x3122b,26,53),(90382,27,53),(0xca493,29,36),(0xb8e65,29,43),(0x1e834,29,44),(0x3beb8,29,46),(0x10d297,29,51),(0x3f5c5,29,53),(0x18c94,29,54),(0xe2f4c,29,55),(0x1ba17,30,49),(0x5736e,32,36),(36079,32,39),(0x28cd3,32,51),(62285,32,53),(0x25e14,32,55),(72828,33,53),(0xa9665,34,36),(0x5b18e,34,44),(0x1231f2,34,47),(14101,34,54),(0x1b48a,35,39),(0x6a4cba,35,46),(0x49d91c,35,49),(0x169f6c,35,55),(0x803d7,36,47),(0x892fd,36,54),(59709,38,46),(1855,38,51),(23984,38,55),(12729,39,43),(1181,39,46),(30922,39,47),(15992,39,48),(61340,39,49),(0xf7509,43,43),(90895,43,50),(0x4be97,44,53),(0x4d64d,46,49),(0x1008cc,46,53),(0x23139a,46,54),(0xbaa88,47,51),(0x754b7,47,55),(0x9030f,48,53),(0x11bfc2,49,49),(0x29adb4,49,51),(0x1b9e42,49,55),(0x100380,50,55),(43658,53,54),(0x9e944,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(60850,![0,2,4,0,0,-2,1,-3,-2,2,-3,2,2]),(96,![12,-39,4,22,-39,2,40,-1,-37,-3,15,29,-20])]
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
theorem conclusion : AffineWireTree.Solves t15929 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15929

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve15929 : AffineWireTree.Solves t15929 goal := N15929.conclusion
theorem solve15928 : AffineWireTree.Solves t15928 goal := N15928.conclusion
theorem solve15927 : AffineWireTree.Solves t15927 goal := N15927.conclusion
theorem solve15926 : AffineWireTree.Solves t15926 goal := N15926.conclusion
theorem solve15925 : AffineWireTree.Solves t15925 goal := AffineWireTree.combine t15925 l15925 goal solve15926 solve15927
theorem solve15924 : AffineWireTree.Solves t15924 goal := N15924.conclusion
theorem solve15923 : AffineWireTree.Solves t15923 goal := AffineWireTree.combine t15923 l15923 goal solve15924 solve15925
theorem solve15922 : AffineWireTree.Solves t15922 goal := AffineWireTree.combine t15922 l15922 goal solve15923 solve15928
theorem solve15921 : AffineWireTree.Solves t15921 goal := N15921.conclusion
theorem solve15920 : AffineWireTree.Solves t15920 goal := AffineWireTree.combine t15920 l15920 goal solve15921 solve15922
theorem solve15919 : AffineWireTree.Solves t15919 goal := N15919.conclusion
theorem solve15918 : AffineWireTree.Solves t15918 goal := AffineWireTree.combine t15918 l15918 goal solve15919 solve15920
theorem solve15917 : AffineWireTree.Solves t15917 goal := AffineWireTree.combine t15917 l15917 goal solve15918 solve15929
theorem solve15916 : AffineWireTree.Solves t15916 goal := N15916.conclusion
theorem solve15915 : AffineWireTree.Solves t15915 goal := N15915.conclusion
theorem solve15914 : AffineWireTree.Solves t15914 goal := AffineWireTree.combine t15914 l15914 goal solve15915 solve15916
theorem solve15913 : AffineWireTree.Solves t15913 goal := N15913.conclusion
theorem solve15912 : AffineWireTree.Solves t15912 goal := AffineWireTree.combine t15912 l15912 goal solve15913 solve15914
theorem solve15911 : AffineWireTree.Solves t15911 goal := AffineWireTree.combine t15911 l15911 goal solve15912 solve15917
theorem solve15910 : AffineWireTree.Solves t15910 goal := N15910.conclusion
theorem solve15909 : AffineWireTree.Solves t15909 goal := N15909.conclusion
theorem solve15908 : AffineWireTree.Solves t15908 goal := N15908.conclusion
theorem solve15907 : AffineWireTree.Solves t15907 goal := N15907.conclusion
theorem solve15906 : AffineWireTree.Solves t15906 goal := AffineWireTree.combine t15906 l15906 goal solve15907 solve15908
theorem solve15905 : AffineWireTree.Solves t15905 goal := AffineWireTree.combine t15905 l15905 goal solve15906 solve15909
theorem solve15904 : AffineWireTree.Solves t15904 goal := AffineWireTree.combine t15904 l15904 goal solve15905 solve15910
theorem solve15903 : AffineWireTree.Solves t15903 goal := N15903.conclusion
theorem solve15902 : AffineWireTree.Solves t15902 goal := N15902.conclusion
theorem solve15901 : AffineWireTree.Solves t15901 goal := AffineWireTree.combine t15901 l15901 goal solve15902 solve15903
theorem solve15900 : AffineWireTree.Solves t15900 goal := N15900.conclusion
theorem solve15899 : AffineWireTree.Solves t15899 goal := N15899.conclusion
theorem solve15898 : AffineWireTree.Solves t15898 goal := AffineWireTree.combine t15898 l15898 goal solve15899 solve15900
theorem solve15897 : AffineWireTree.Solves t15897 goal := AffineWireTree.combine t15897 l15897 goal solve15898 solve15901
theorem solve15896 : AffineWireTree.Solves t15896 goal := AffineWireTree.combine t15896 l15896 goal solve15897 solve15904
theorem solve15895 : AffineWireTree.Solves t15895 goal := N15895.conclusion
theorem solve15894 : AffineWireTree.Solves t15894 goal := AffineWireTree.combine t15894 l15894 goal solve15895 solve15896
theorem solve15893 : AffineWireTree.Solves t15893 goal := N15893.conclusion
theorem solve15892 : AffineWireTree.Solves t15892 goal := N15892.conclusion
theorem solve15891 : AffineWireTree.Solves t15891 goal := N15891.conclusion
theorem solve15890 : AffineWireTree.Solves t15890 goal := AffineWireTree.combine t15890 l15890 goal solve15891 solve15892
theorem solve15889 : AffineWireTree.Solves t15889 goal := AffineWireTree.combine t15889 l15889 goal solve15890 solve15893
theorem solve15888 : AffineWireTree.Solves t15888 goal := N15888.conclusion
theorem solve15887 : AffineWireTree.Solves t15887 goal := AffineWireTree.combine t15887 l15887 goal solve15888 solve15889
theorem solve15886 : AffineWireTree.Solves t15886 goal := N15886.conclusion
theorem solve15885 : AffineWireTree.Solves t15885 goal := N15885.conclusion
theorem solve15884 : AffineWireTree.Solves t15884 goal := N15884.conclusion
theorem solve15883 : AffineWireTree.Solves t15883 goal := AffineWireTree.combine t15883 l15883 goal solve15884 solve15885
theorem solve15882 : AffineWireTree.Solves t15882 goal := N15882.conclusion
theorem solve15881 : AffineWireTree.Solves t15881 goal := AffineWireTree.combine t15881 l15881 goal solve15882 solve15883
theorem solve15880 : AffineWireTree.Solves t15880 goal := AffineWireTree.combine t15880 l15880 goal solve15881 solve15886
theorem solve15879 : AffineWireTree.Solves t15879 goal := AffineWireTree.combine t15879 l15879 goal solve15880 solve15887
theorem solve15878 : AffineWireTree.Solves t15878 goal := N15878.conclusion
theorem solve15877 : AffineWireTree.Solves t15877 goal := AffineWireTree.combine t15877 l15877 goal solve15878 solve15879
theorem solve15876 : AffineWireTree.Solves t15876 goal := AffineWireTree.combine t15876 l15876 goal solve15877 solve15894
theorem solve15875 : AffineWireTree.Solves t15875 goal := N15875.conclusion
theorem solve15874 : AffineWireTree.Solves t15874 goal := AffineWireTree.combine t15874 l15874 goal solve15875 solve15876
theorem solve15873 : AffineWireTree.Solves t15873 goal := AffineWireTree.combine t15873 l15873 goal solve15874 solve15911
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
    have v15749 : Valid t15749 x := by
      refine push_valid 38 t15748 ⟨l15748, false⟩ x v15748 ?_
      change 0 ≤ evalLinear l15748 x
      rw [e15748]
      exact hpos 3409 (by decide)
    have e15749 : evalLinear l15749 x = signedMass w 5767 := eval_mask w 5767 l15749 (by decide +kernel)
    have v15750 : Valid t15750 x := by
      refine push_valid 38 t15749 ⟨l15749, false⟩ x v15749 ?_
      change 0 ≤ evalLinear l15749 x
      rw [e15749]
      exact hpos 5767 (by decide)
    have e15750 : evalLinear l15750 x = signedMass w 5263 := eval_mask w 5263 l15750 (by decide +kernel)
    have v15751 : Valid t15751 x := by
      refine push_valid 38 t15750 ⟨l15750, false⟩ x v15750 ?_
      change 0 ≤ evalLinear l15750 x
      rw [e15750]
      exact hpos 5263 (by decide)
    have e15751 : evalLinear l15751 x = signedMass w 3215 := eval_mask w 3215 l15751 (by decide +kernel)
    have v15752 : Valid t15752 x := by
      refine push_valid 38 t15751 ⟨l15751, false⟩ x v15751 ?_
      change 0 ≤ evalLinear l15751 x
      rw [e15751]
      exact hpos 3215 (by decide)
    have e15752 : evalLinear l15752 x = signedMass w 3207 := eval_mask w 3207 l15752 (by decide +kernel)
    have v15753 : Valid t15753 x := by
      refine push_valid 38 t15752 ⟨l15752, false⟩ x v15752 ?_
      change 0 ≤ evalLinear l15752 x
      rw [e15752]
      exact hpos 3207 (by decide)
    have e15753 : evalLinear l15753 x = signedMass w 5255 := eval_mask w 5255 l15753 (by decide +kernel)
    have v15873 : Valid t15873 x := by
      refine push_valid 38 t15753 ⟨negLinear l15753, true⟩ x v15753 ?_
      change 0 < evalLinear (negLinear l15753) x
      rw [evalLinear_neg, e15753]
      exact neg_pos.mpr (hneg 5255 (by decide))
    exact solve15873 x (fun j => hw.nonneg _) (weights_mass w hw) v15873
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := W113Vega13.PhysicalCase.solution
