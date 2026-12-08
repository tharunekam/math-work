import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
def t2808 := AffineClosure.negative t1792 l1792
def l2808 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2809 := AffineClosure.positive t2808 l2808
def l2809 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2810 := AffineClosure.positive t2809 l2809
def l2810 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t2811 := AffineClosure.positive t2810 l2810
def l2811 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t2812 := AffineClosure.positive t2811 l2811
def l2812 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t2813 := AffineClosure.positive t2812 l2812
def l2813 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2814 := AffineClosure.positive t2813 l2813
def l2814 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2815 := AffineClosure.positive t2814 l2814
def t2816 := AffineClosure.negative t2814 l2814
def t2817 := AffineClosure.negative t2813 l2813
def l2817 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t2818 := AffineClosure.positive t2817 l2817
def l2818 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2819 := AffineClosure.positive t2818 l2818
def t2820 := AffineClosure.negative t2818 l2818
def t2821 := AffineClosure.negative t2817 l2817
def t2822 := AffineClosure.negative t2812 l2812
def l2822 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2823 := AffineClosure.positive t2822 l2822
def l2823 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t2824 := AffineClosure.positive t2823 l2823
def l2824 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t2825 := AffineClosure.positive t2824 l2824
def l2825 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2826 := AffineClosure.positive t2825 l2825
def t2827 := AffineClosure.negative t2825 l2825
def l2827 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,-1,-1,1]
def t2828 := AffineClosure.positive t2827 l2827
def l2828 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2829 := AffineClosure.positive t2828 l2828
def t2830 := AffineClosure.negative t2828 l2828
def t2831 := AffineClosure.negative t2827 l2827
def t2832 := AffineClosure.negative t2824 l2824
def t2833 := AffineClosure.negative t2823 l2823
def t2834 := AffineClosure.negative t2822 l2822
def t2835 := AffineClosure.negative t2811 l2811
def l2835 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2836 := AffineClosure.positive t2835 l2835
def l2836 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t2837 := AffineClosure.positive t2836 l2836
def l2837 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t2838 := AffineClosure.positive t2837 l2837
def l2838 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t2839 := AffineClosure.positive t2838 l2838
def t2840 := AffineClosure.negative t2838 l2838
def t2841 := AffineClosure.negative t2837 l2837
def t2842 := AffineClosure.negative t2836 l2836
def t2843 := AffineClosure.negative t2835 l2835
def l2843 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2844 := AffineClosure.positive t2843 l2843
def l2844 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2845 := AffineClosure.positive t2844 l2844
def t2846 := AffineClosure.negative t2844 l2844
def t2847 := AffineClosure.negative t2843 l2843
def l2847 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t2848 := AffineClosure.positive t2847 l2847
def t2849 := AffineClosure.negative t2847 l2847
def l2849 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2850 := AffineClosure.positive t2849 l2849
def t2851 := AffineClosure.negative t2849 l2849
def t2852 := AffineClosure.negative t2810 l2810
def l2852 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t2853 := AffineClosure.positive t2852 l2852
def l2853 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2854 := AffineClosure.positive t2853 l2853
def l2854 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t2855 := AffineClosure.positive t2854 l2854
def t2856 := AffineClosure.negative t2854 l2854
def t2857 := AffineClosure.negative t2853 l2853
def l2857 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,-1,1,-1]
def t2858 := AffineClosure.positive t2857 l2857
def l2858 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t2859 := AffineClosure.positive t2858 l2858
def l2859 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t2860 := AffineClosure.positive t2859 l2859
def t2861 := AffineClosure.negative t2859 l2859
def t2862 := AffineClosure.negative t2858 l2858
def l2862 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,-1,1,-1]
def t2863 := AffineClosure.positive t2862 l2862
def l2863 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,-1,1,1,1]
def t2864 := AffineClosure.positive t2863 l2863
def t2865 := AffineClosure.negative t2863 l2863
def t2866 := AffineClosure.negative t2862 l2862
def l2866 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,1,1,-1]
def t2867 := AffineClosure.positive t2866 l2866
def t2868 := AffineClosure.negative t2866 l2866
def l2868 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2869 := AffineClosure.positive t2868 l2868
def t2870 := AffineClosure.negative t2868 l2868
def t2871 := AffineClosure.negative t2857 l2857
def l2871 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t2872 := AffineClosure.positive t2871 l2871
def l2872 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2873 := AffineClosure.positive t2872 l2872
def t2874 := AffineClosure.negative t2872 l2872
def l2874 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2875 := AffineClosure.positive t2874 l2874
def t2876 := AffineClosure.negative t2874 l2874
def l2876 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,-1,1,-1]
def t2877 := AffineClosure.positive t2876 l2876
def t2878 := AffineClosure.negative t2876 l2876
def t2879 := AffineClosure.negative t2871 l2871
def l2879 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2880 := AffineClosure.positive t2879 l2879
def t2881 := AffineClosure.negative t2879 l2879
def t2882 := AffineClosure.negative t2852 l2852
def l2882 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t2883 := AffineClosure.positive t2882 l2882
def t2884 := AffineClosure.negative t2882 l2882
def l2884 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2885 := AffineClosure.positive t2884 l2884
def t2886 := AffineClosure.negative t2884 l2884
end W113Vega13.C04

namespace W113Vega13.C04.N2815
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2815
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2815.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x299db93aaa4eb4e48,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0x35409eec0e0b4edd0,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x7eae44de24939418,0x110010002110,[.raw 2 0x35f7fd7 8 0x133020128020c04]⟩,⟨2,0x3d8d916a604ed13b0,0x1110010002110,[.raw 2 0x15f7fd7 8 0x133020c04012802]⟩,⟨2,0x2e4f4206f51f55818,0x210010000111,[.raw 2 0x3df7fd5 12 0x12f020132012d0128040c08]⟩,⟨2,0xb6807c157d54ff10,0x1210010000111,[.raw 2 0x1df7fd5 14 0x12f020c040132012d0128020c08]⟩,⟨2,0x3a9306d290d861110,0x200100111100,[.raw 2 0x3fdf55f 8 0x13202012c020c04]⟩,⟨2,0x159e57fe25b2dda40,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04012c02]⟩,⟨2,0x4bf4ed70ac44ebd68,0x1010110201100,[.raw 2 0x1dd7f5f 28 0x130022d322d2f2d2d042b46230a1d1a1c241904132012040d018717]⟩,⟨2,0x8a5c557008fd3ba8,0x101001210011,[.raw 2 0x377ddf5 28 0x2d322d2f2d2d042b46230a1d1a1c241904132012040d018717013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2815.length) := [(0x40d5e79329e308a0b8,0,51),(0x13cacd4b27a23500,4,25),(0x3de1bf96a8775b0f50,4,36),(0xb8dbb8a6d78551a58,4,48),(0x2fe6693b6fb170de98,4,51),(0x16f6fa78b2cff4cf60,10,15),(0x264bf8adbf15e29180,10,24),(0x4b22d117e666c7210,10,26),(0x2c5014e67c644eb350,10,31),(0x13cea95b40674f9e10,12,51),(0x272bdd505608bd9f0,13,25),(0x95a0ef99273014ee,13,43),(0x15e7575bcafc36f48,13,45),(0xe7d7a65cd6dd69bc,14,43),(0x1282d7bd268b4b330,14,45),(0x877b4a50d46c4efa0,15,35),(0xb224b592c2aa0fbe0,15,40),(0x13b1a503d93b43f08,15,49),(0xebe9c364baa52c7e,16,43),(0x1eb6823cb415590a,17,43),(0x5be70d10e9fb63fb0,18,18),(0xe55e18c85594a70c,18,43),(0x691c0aaf1a0405020,18,49),(0x527fc520e6ed4db48,18,50),(0x5a818db29ce28d90,19,43),(0x1d575b69a8ecbbb60,20,52),(0x4de88e71a93134d8,21,47),(0x2f5008ae2a6ce3c20,21,52),(0x1aed02eaa1825e1f0,22,29),(0x8acff153753aa0b0,22,32),(0x1bafa7a7573228098,22,40),(0x7b0d10e9ce722bca0,22,50),(0x20703405ffa0f0bd0,23,40),(0x1fc1b549b1f108128,23,52),(0x62b916ac5f374b990,24,35),(0x77742380261667e8,24,43),(0x160abaff56d377d08,24,45),(0x154d0b20b9c9839a8,24,48),(0x2d3044575df1e1dc8,24,49),(0x3ad142e0abbb357a0,25,25),(0x31e5f0ae1579b03c0,25,33),(0xfa9decc203eec70,25,43),(0x8f51df6e211494de0,25,52),(0x966bab7811eba9d08,26,48),(0x61530db1ccb34fd0,28,28),(0x60cdcfbf3e5002930,28,29),(0x19c55930a0310cd70,29,29),(0x20c854a903409330,29,38),(0x159fb3d4c21448a58,29,45),(0x1aba15fb05679d268,29,47),(0xadf1a31d7b949b0f8,29,50),(0x5ad8393a1ea3f9610,29,51),(0x579cdfe3cd48d1d80,30,40),(0x4cd0b5f5efdeaae0,31,32),(0x8c06a304873dba50,31,35),(0xc945323dc23cedd0,31,40),(0x544ecba96c1aa7e38,31,52),(0x203868a5380dcfbb0,32,36),(0x92a52335eb8f2680,32,39),(0x1c4a4f652ed9e2130,32,44),(0x4d79bb9179f208a18,32,45),(0x36123691961df36d8,32,51),(0xaa8bafd2be4a6420,33,35),(0x5a9c5ffaf5e3b82d8,33,47),(0x11a7704af168df138,34,50),(0x94c52039b9d5f30,35,38),(0x2ed1ad2493388e3a30,35,50),(0x1bc8239556e0bf558,36,43),(0x8f7e44345be5130c,39,47),(0x1f3babf642aa91fc,39,52),(0xe8dab81563049ae4,40,41),(0x393331e300f05470,40,42),(0x4b6cb016532f49c,43,43),(0x12fa571f8620e62bf,43,45),(0x1d00f8b5a3bcb1ee1,43,50),(0x9233055372108020,43,51),(0x396c78dff0340a384,45,47),(0x1f738f510993e57eb8,45,52),(0x634b9e9c47551d20,47,48),(0x68322240a973f1bc0,48,50),(0x70f8aada6adcb4a74,49,49),(0x795bc90169f976cd4,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2815 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2815

namespace W113Vega13.C04.N2816
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2816
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2816.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xccccbeb3f13f6cc870e,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0x5dcde39786d81bdace8,0x210010000111,[.raw 2 0x3df7fd5 21 0x12f0205340531052d02200218021404120a0c0f11]⟩,⟨2,0x17679b3529ac1794606,0x110010002110,[.raw 2 0x35f7fd7 8 0x133020128020c04]⟩,⟨2,0x433e13272335c4d21f8,0x1011010200111,[.raw 2 0x1d77fd5 21 0x52f0a22021d0218021604150a0c0f0f0134020304]⟩,⟨2,0xe24d577dd1bb7ec16fe,0x200100111100,[.raw 2 0x3fdf55f 8 0x13202012c020c04]⟩,⟨2,0xa7ad68b1569014bbde,0x1010210101100,[.raw 2 0x1df775f 25 0x13002053405310f2f0a2d012b0a240a1d0418061708121e15]⟩,⟨2,0xb643d81de740f969296,0x1010120101100,[.raw 2 0x1ddf75f 27 0x13002193405331431232f0a2d0f2c012b14280a1808170a0d2d17]⟩,⟨2,0x7de7ed240d3bab958c4,0x1011010201110,[.raw 2 0x1d77f57 37 0x193301af3101963001962d072b022602de230a193c1850165a1402de0a04bf190134020004]⟩,⟨2,0x5593d8f2aa168f535c,0x101021010011,[.raw 2 0x377ddf5 27 0x193405331431232f0a2d0f2c012b14280a1808170a0d2d17013002]⟩,⟨2,0x8ac4b0c3af3d4131960,0x101201010011,[.raw 2 0x377ddf5 25 0x53405310f2f0a2d012b0a240a1d0418061708121e15013002]⟩,⟨2,0xa64bfc9d3f0438a872,0x1001101112001,[.raw 2 0x1f5d5fd 8 0x128020c04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2816.length) := [(0x1e09cea2c602435fa574,0,25),(0x2447c0c4353a5c582188,0,31),(0xc16fa51c47f984fa9908,0,52),(0x204c3f4480d143940f04,4,22),(0x2214c9693c3ac3f009d0,6,14),(0xec5bd392641dac7c5c4,10,14),(0x5a8310048c25e9854d90,10,23),(0x26885bede64428213f40,10,24),(0x7c7ecdde701049f4288,10,27),(0x3f320fd8c1f793f72f3c,10,29),(0x39e0fd6468a64d870e14,10,31),(0xba33c8f94e7ab8e9b10,12,16),(0x238102df197d82f3eb8,12,18),(0x238b56bc303c6aa7e980,12,30),(0xd7aae3f6139cdc4f698,12,31),(0x6cef2a030575a4e1264,13,13),(0x5a1b887bbaf1b18e648,13,14),(0x7c04474746d1cd422c6,13,49),(0x44bf2d4c5acb3746aac,14,25),(0x2f2ad7898c3218cff314,14,36),(0xcff14760a53201795e4,15,48),(0x1d51f948381e3a910be,15,49),(0xae606acfc04d84bf5a,17,43),(0x161d05ae4765027be130,18,18),(0x114885ee030a7aca8e6,18,43),(0x149f914c72e03a01da,19,43),(0xd236fafbfe8aa04ffa4,20,40),(0x66704b3a78165345fae,21,40),(0x11f9779c91436afaec,21,43),(0xd2608dffb5b5ff66c2,21,47),(0x2d55650cfa3529b7a528,21,51),(0x2487330c6ee2dd7c398,22,24),(0x69a2c4b9bde478fd160,22,29),(0x5094e1a9d25b313030c,22,33),(0x162c78ad280811514e3e,22,47),(0x1a49db4f09ebe572948,22,51),(0x3c7124dd38e986f2c6c,23,25),(0x11da915d8f87784f32a0,23,40),(0x468f78307abf4924fc,23,43),(0xa182147dcd91bc0bae6,23,48),(0x3e40b78be5b202c3ecc,24,25),(0x38a95d36bdb7ef7f8e44,24,35),(0x60ab541a1e7ca20ec600,24,36),(0x13ef6360b5869231fde0,24,45),(0xa04844843cbcd1e332e,24,51),(0xfb3fdb644389a38d4c8,25,40),(0xdcea0bd50fb1dc938,25,43),(0x75e48b81c0e935f573e,25,49),(0xf57ce6323190143f050,26,35),(0xc0735f39ad4ede7bdc,26,43),(0xb0079f15ce57b29282,26,49),(0x104f884bb6d0d7a022,27,43),(0x8f294a1361d1074420,28,43),(0x5805b0b5e2d2d54744c,29,29),(0xbcf635a6f97d582f396,29,40),(0x49647ec67d8cdadbc2c,29,47),(0xbbc55f19a13fabc6e4a,29,51),(0x1a4f91ca993378bf45e,30,48),(0xeed9173706f705350b0,31,40),(0x9bd0dfb31593f2f0334,31,48),(0x20d58997b93facc3304,32,35),(0x16430f0a3150e906812c,32,36),(0x938fdf0329be990765c,32,48),(0xfce4aa717bb7413a896,32,51),(0x2931472476b7795e4814,32,52),(0x41e7d46932380515ffa,33,40),(0x63ec846be2b93383ee,33,43),(0x3037593879ee9771d95c,33,51),(0xeae17dcafa8a6f69d2a,35,50),(0x24d30616c676e22cc8f4,36,47),(0x181567dcc5b87a9cc0b,38,40),(0x5b0c13777ba86f4148,38,51),(0x26b129e13e06ce2419,39,43),(0x34bc85c76aea94b89bb,40,41),(0x2e17eed9be3ab2fc56,41,43),(0x2c9578ee976219e223,42,43),(0x73c7cae3a86f890ee6c,46,46),(0x18de67bf966458240a65,47,49),(0x92a0e075560167582ad,47,52),(0x5a73171d21a8c2d7927,48,48),(0xb36d35f86d4de1cd799,49,49)]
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
theorem conclusion : AffineWireTree.Solves t2816 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2816

namespace W113Vega13.C04.N2819
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2819
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2819.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x6b6d9d86d370aefcf76f6,0x110010000112,[.raw 2 0x35f7fd7 13 0x12f0201330131013001280209]⟩,⟨2,0x142950b146db56b900980,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0xf5d25c40ecf3deb5e512,0x210010000111,[.raw 2 0x3df7fd5 23 0x12f02323432321930192d012b0127141d1e12640c6413]⟩,⟨2,0x79be6a87c370516dea48,0x110210001110,[.raw 2 0x35f7f57 14 0x1350132012d022402030a013302]⟩,⟨2,0x2ee427f8388d867abfeba,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04012c02]⟩,⟨2,0x2058c743de4dce559873c,0x1012010000111,[.raw 2 0x1df7fd5 24 0x135023234643219304b2d012b32280127141d1e12019613]⟩,⟨2,0x3b86d3efb5b73114c9f3a,0x1011010000211,[.raw 2 0x1d77ff5 8 0x135020132020604]⟩,⟨2,0x308c08c82395f975ea5dc,0x100100111200,[.raw 2 0x37df57f 8 0x132020135020604]⟩,⟨2,0x2e42110884824aad4229c,0x200100111100,[.raw 2 0x3fdf55f 8 0x13202012c020c04]⟩,⟨2,0x1040785e4da8fe8cfb9ca,0x100100211100,[.raw 2 0x37dfd5f 21 0x132020235013301310130022d0128042404230211]⟩,⟨2,0xb0b7fbcbd074cd2277a0,0x1110010200110,[.raw 2 0x15f7fd7 21 0x19321930192f192d012b01293223640c3211012802]⟩,⟨2,0x5f424bf74a53b2f29b06e,0x1010110201100,[.raw 2 0x1dd7f5f 28 0x130022d322d2f2d2d042b46230a1d1a1c241904132012040d018717]⟩,⟨2,0x26e297fd27f6abf97f028,0x110120001110,[.raw 2 0x35dff57 18 0x1350132012d022402030a01340133012f06]⟩,⟨2,0xd81af2a0c587244939c6,0x210110100100,[.raw 2 0x3dd77df 14 0x13301320130012f012d0a013102]⟩,⟨2,0x2fff493348dbef308c146,0x1201001011011,[.raw 2 0x1f7dd75 14 0x13102013301320130012f012d0a]⟩,⟨2,0x35131516a294ca98daee0,0x101001210011,[.raw 2 0x377ddf5 28 0x2d322d2f2d2d042b46230a1d1a1c241904132012040d018717013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2819.length) := [(0xb75141abe0e426ed40be4,3,15),(0x3cc492fa168d2700c82f4,3,38),(0x3aa555a9e1361e7789632c,10,24),(0x173d2f2051486fd98f9f04,10,31),(0x15f3d995a44654e7b730,10,33),(0x838c0ecaa2cda4432620,13,43),(0x9000ec91462fc43976584,13,47),(0x9faa38d5d12e7da39bf90,13,49),(0x9174afa9c6c9e190c398,14,43),(0xbb1f27ace9c789c5bd2a4,14,45),(0x1717a9e8337959d50c6f88,15,35),(0x32fcf0ee68a97d7a65342,15,49),(0x616ef15197a901eac0e0,16,32),(0x633c0382f633d3aa172a,16,43),(0x4ebed52708606ba15b304,17,36),(0x49b058097fa6ebc22b720,18,18),(0x2b8ee6844d7165a352854,18,29),(0x19cf08210bdbf81742992,18,43),(0x1c7607dd110a1b598a9718,18,49),(0x7772218d7924e10284b10,19,36),(0x980b337122cf611ade7a,19,43),(0x3b287e6952515402743c,20,29),(0xf198ca83cd4d64dc2ece,20,40),(0x7e2de73b7a378dd71349e,21,47),(0x59205f0e9c3a1277cd81a,21,52),(0x1b4711fb673097f67f31a,21,53),(0x16350e6ecefdb1fe6c210,22,33),(0xde7b8a466dbc8333c2392,22,40),(0x2113ee825c4f514181edc,22,47),(0x26a3259725ef1e3c52c42,22,48),(0xa3589d0a1942bd139eae6,22,53),(0xdaacd699b0efec9bed0,24,29),(0x17b0ca4719acc0cf50ae8,25,25),(0x24df255df0a3475add60,25,33),(0xa48d21434ae784867288e,25,40),(0x4d0950d3a5cea08dbfaa,25,43),(0x26f624bd657ee3cced358,25,46),(0x53f2d6a114543b07b2b6a,25,52),(0xfe358803f966e88e25df4,26,36),(0x54bfc5e42e1ba4bf81b70,28,29),(0x20ddf283dc9a37a9f7ebcc,28,36),(0x2577ab3adfef6a358e5f2,28,40),(0x12351dcf0ceb8937aba80,29,29),(0x2aaf51fd61f472e869f48,29,31),(0x767a9f3dccbf7b3c704d8,30,40),(0x6586bd50203ee8b5bb5c,31,35),(0x22ec4fecdd49de33b642,31,43),(0x682092a17d5538331d452,31,53),(0x2af57c4e4b65317b747c8,32,32),(0x21d62bf9748d8a2f124e44,32,36),(0x358985f506fc99a61c098,32,45),(0x474d781911aecca073af2,32,47),(0x290203568e6a49d34c87a,32,48),(0x243586b90ddec89ff5efe,32,52),(0xfd3a954285810a18e9bc2,33,45),(0x18275f7c70016769ae4d9c,33,47),(0x80c44b2c8b7f19344222e,33,48),(0x998e60907145ed846f62,35,38),(0xee84f4de16b049ef7eb2,36,38),(0xb5d11af2ecf068ee6d50,38,45),(0x1b3e0e9fb43501ee77b3,39,43),(0xdc20cb588b5129dc3b0c,39,47),(0x2be20e87611337da30e6,39,51),(0x1165976bf213ed574919b,40,41),(0x1fa552ab89e320176fdedb,40,45),(0x8682c9b82c91d267e16d,41,47),(0xd6e1d8f07b646de4e71,43,43),(0x8fa38d9d9b41d4d7c237,43,45),(0xb5106e3e27d460d3e98c,43,46),(0x8d73975fd4942d55fbbb,43,47),(0x186076919882f08c06d01,43,50),(0x78a43e7dac2aee43d7ee2,45,53),(0x2b19ceb42e5e91572dfcc,49,49),(0x8b088a95745fd5d398aa4,50,50),(0xb8e7711e133de7b6aa31,52,52),(0x6b5e0b01eccb138965dc1,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2819 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2819

namespace W113Vega13.C04.N2820
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2820
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2820.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x387b22370f9292235b9a,0x210010000111,[.raw 2 0x3df7fd5 29 0x12f021435053405310f2d0a220220041d041804140a120611320c3719]⟩,⟨2,0x2c4fae50e607871132f4,0x110010000112,[.raw 2 0x35f7fd7 13 0x12f0201330131013001280209]⟩,⟨2,0x1d6ec042e8b25d297a20,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x1821be39912af5c0ef12,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04012c02]⟩,⟨2,0x19a71f6859273e17de4e,0x1011010200111,[.raw 2 0x1d77fd5 29 0x1e133193001c82f192d082b0629072632220196160a0d039015013502]⟩,⟨2,0x182da602da5721204fd6,0x1010120101100,[.raw 2 0x1ddf75f 29 0x130020f3514340a330a31322f0f2d012b081d061808170412020d2319]⟩,⟨2,0x4a30b2fdce5092e03594,0x1010110201100,[.raw 2 0x1dd7f5f 28 0x130022d322d2f2d2d042b46230a1d1a1c241904132012040d018717]⟩,⟨2,0xc844814eb1113ee724c,0x1110010200110,[.raw 2 0x15f7fd7 37 0x1e1357d3301e13003f42f03902d182b04296425058a2303c2226e0f0c8e0c06eb19012802]⟩,⟨2,0x1a059d2d03bf8ce946be,0x210010001111,[.raw 2 0x3df7f55 14 0x12f02030401330132012d020c08]⟩,⟨2,0x5abb871868f45b96832c,0x200100111100,[.raw 2 0x3fdf55f 8 0x13202012c020c04]⟩,⟨2,0x5c8b9c1828868f7fd2a,0x1211010000111,[.raw 2 0x1d77fd5 10 0x12f020c020906013502]⟩,⟨2,0x1d8941c89ec578c358f6,0x1011010201110,[.raw 2 0x1d77f57 33 0x193419311430192d022b01260a23282216160e14020f320a6e1901350133012f06]⟩,⟨2,0xbc7d3528d2b2e7eb9f6,0x110020001111,[.raw 2 0x35fff55 29 0x12f02030432347d33192f642d012b01260196240a191e180a0f019615]⟩,⟨2,0xd7b58ae69928d3c6216,0x101001210011,[.raw 2 0x377ddf5 28 0x2d322d2f2d2d042b46230a1d1a1c241904132012040d018717013002]⟩,⟨2,0x30356fa1b416b4a524cc,0x101021010011,[.raw 2 0x377ddf5 29 0xf3514340a330a31322f0f2d012b081d061808170412020d2319013002]⟩,⟨2,0x184c56d4cf0b2556c504,0x210110100100,[.raw 2 0x3dd77df 14 0x13301320130012f012d0a013102]⟩,⟨2,0xdb65dd760c6b34f3c1e,0x1201001011011,[.raw 2 0x1f7dd75 14 0x13102013301320130012f012d0a]⟩,⟨2,0x49cd191b9ad18ff4938,0x1101211001,[.raw 2 0x3f5dd7d 37 0x1280201e1357d3301e13003f42f03902d182b04296425058a2303c2226e0f0c8e0c06eb19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2820.length) := [(0x11db0e67bb4cfd4bb438,3,38),(0x14db9e76f83669848a9cc,10,20),(0x231f4f16a7e57715cedd0,10,24),(0x166c6e2908f80edcd3c4c,10,29),(0x2e480b77f8878194008cc,10,31),(0x1612dce501de51a8a5b8,10,38),(0xd8693682cc2f91238e0c,12,18),(0x1a81600832ef9224a00,13,22),(0xe22b045fd64b1a1467b8,13,49),(0x44c76dee5cd34f752a3c,13,52),(0x2dcf2bd26dbdf42185c,14,29),(0xb6ea8a4a6d9d6ede068,14,33),(0x9705b0264cbd4336a554,14,36),(0x9040e5e9ad84c24429f2,14,45),(0x4cabd29e8bb339911054,14,49),(0x1310608ba36df6151474,15,22),(0x5c1ae449f7a72f40af6,15,43),(0x68cd90f9562b818a066,17,43),(0x92160ffe87f1ae5860f4,18,18),(0x10b441f8fd06fff87f48,18,43),(0x1543b0c1fec93345b16a,18,49),(0xe73cb0704f3bdd59f67a,18,53),(0xb4e7178ac438b199164,19,43),(0xf55c9e3576c558d87b0,19,49),(0xaf0f3ae3694354b33048,20,40),(0x1a602d186ea4e6d77198,20,48),(0x11ee75ddc99c802cf80,21,43),(0x626e0f60349a447580a2,21,47),(0xaabe9937023ac023d28c,21,52),(0x13f3a8df1763f502a5a8,22,24),(0x2350581337fa4ef4df8,22,33),(0x13864b80f9850453fe218,22,36),(0x14032cdfaf40799b4b64,22,47),(0x6f878ee18007fdddf080,22,48),(0x8c6042eacaa476a9f24a,23,40),(0x619e140c08e3f1e1854,23,43),(0x6e9eb6d92cbec2f57756,23,52),(0x1ed15f1377a868d7c2728,24,35),(0x1cbabf675973a786d84d4,24,36),(0xee6f56962038d3d0bde,24,40),(0x9040e5e9ad84c24429f2,24,45),(0x3b1c865ecb52bf1c31c,25,43),(0xd34bf9288596ba49463a,25,47),(0x813b6646c400e606d8c,25,49),(0x169ecbc25434ad1c632a,25,52),(0x2f56ef6a3a2cf2c6c62,26,43),(0x33f8eb13af585b8b478,29,29),(0x3a3ee1af3ad366932afa,29,40),(0x4d628ac9a76d0cc6f0,30,43),(0xb8028225867b9c2806bc,30,47),(0x4ed1e248bdf83913d27a,31,40),(0x897c416db5d6a427458,31,51),(0xd439235ee812bf5cf220,32,36),(0x45792bfa19e43005a510,32,45),(0x339b5243e17d3bced61a,32,47),(0x1087acdeff6ab43cfd100,32,53),(0x45adb1c44faf1d91eee,33,43),(0x78836ba78e84b6f8dc06,33,45),(0xd013e162df484168e192,33,47),(0x31afaa9302db1d9537d2,33,52),(0x1b6f146defe3eb8f5a716,35,50),(0x18817b5018495da05b,38,43),(0x257f0641dca70d0c288,38,48),(0x242f9a2bf7789138367,39,43),(0x4930aff8074c92859dc,39,51),(0x1fcc47adb546d94355dd,40,41),(0x87bb59c5d309fbb95902,40,45),(0x1446b74cea3bcb5f2fda,41,47),(0xf597f0d776cf416a044,41,51),(0x92d79e6c7cfd2f3ae1,42,43),(0x5e78febe89a74e41db97,46,47),(0x2bd23d48f88f55f04833,50,53),(0x145a043ff9afc83baeb00,51,53),(0x18c9baa77ed0d2799f44,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2820 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2820

namespace W113Vega13.C04.N2821
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2821
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2821.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x24c26bfe85098c138,0x110010000112,[.raw 2 0x35f7fd7 13 0x12f0201330131013001280209]⟩,⟨2,0x196e09ab9aa46d56c,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x115d4a57840e2d6fc,0x110020000111,[.raw 2 0x35fffd5 25 0x12f0205330f310f30142d0528142404200419081804171e15]⟩,⟨2,0x2612afa2fb6215020,0x200100111100,[.raw 2 0x3fdf55f 8 0x13202012c020c04]⟩,⟨2,0x67b339945a81ec4e,0x1110010200110,[.raw 2 0x15f7fd7 21 0x19321930192f192d012b01293223640c3211012802]⟩,⟨2,0x6681002e9361965e,0x1110210000110,[.raw 2 0x15f7fd7 31 0x64342d2f01912d022b01c82428180210140f020e020d02fc0c01c817012802]⟩,⟨2,0x1cb22e7fbabb67e4c,0x1010110201100,[.raw 2 0x1dd7f5f 28 0x130022d322d2f2d2d042b46230a1d1a1c241904132012040d018717]⟩,⟨2,0x7e2d7f1fd07dce98,0x101001210011,[.raw 2 0x377ddf5 28 0x2d322d2f2d2d042b46230a1d1a1c241904132012040d018717013002]⟩,⟨2,0x3dfc71c1e669f948,0x210110100100,[.raw 2 0x3dd77df 14 0x13301320130012f012d0a013102]⟩,⟨2,0x109851b08c05ae150,0x1201001011011,[.raw 2 0x1f7dd75 14 0x13102013301320130012f012d0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2821.length) := [(0x69727a0be9073fed8,3,24),(0x51242e72a18d2b8f0,3,32),(0xf13004d7cdad7a8b8,4,35),(0x235ab94d62906760c,4,48),(0x394e8fde4c3f621c0,6,24),(0x6cf155d08f099dc48,10,13),(0xcf4d706f0cdfd640,10,15),(0x7c7ac1f98178cf830,10,20),(0x71b017c106524c60,10,22),(0x1667a988a1c19ae968,10,24),(0x144009f30700736bc8,10,31),(0x131928f0be0a23d1fc,10,45),(0x1b551c453cfde84ac,10,48),(0x524033494ba4e020,13,13),(0x65dee95cc069f258,13,33),(0x68ef283fa79a2f24,13,47),(0x320fe67687895ff0,14,14),(0x7a0fe06030c90586,14,43),(0x1d634623d89f405d0,14,45),(0xfb0a0140e28ff94c,14,49),(0x6475de9260825a68,16,43),(0x5eda7e16cd42304c,18,43),(0x63ebfcdadfd6ffe14,18,49),(0x831ff5db0f3f9ca0,18,51),(0x177c381d283b11228,18,52),(0x10e544a12eb92c10,20,40),(0x39762c9c3c8136d2c,21,47),(0x306bf878ab2051d50,24,36),(0x56538078f3402cfc,24,43),(0x88e7a3737ad064c8,24,45),(0x141643b7daea761e8,24,52),(0x172d3ac747c48e9e8,25,33),(0x4adfe07dd5058814,25,43),(0x1013b2a9edfa79730,25,47),(0x38a41d4bc20eda8e8,25,48),(0x32dc3a57c859f9034,25,51),(0x15474ffbf9c8cec60,26,35),(0xb8bfadbbe861a330,26,48),(0x15c3daf151108b2d4,29,49),(0x2f4c139bc41e2974,30,47),(0x67658fbe2c9ceb30,31,32),(0x1c83d8e1ccb4b60e,31,43),(0x7a0a7dfdd94029bc,31,47),(0xeaef57be849554a0,32,32),(0x6cfb49b794d82543c,32,45),(0xb37e33bc7d9f843c,32,47),(0x33e0029569b71f938,32,48),(0x242898c5ee87706e0,32,50),(0x7c59cf5be896bb834,32,52),(0x1ac4aa7394aca7998,33,35),(0x11876ea7c3357bdc,33,45),(0x245fd0638449d1fd0,33,47),(0x2a791c691b45ee870,34,40),(0xa3e3024223daf3420,35,36),(0x86716977d28231a0,35,48),(0x2499103d9efd57c43c,35,50),(0x8c882afa99d664708,35,51),(0xe8c3ac17497e5beb8,36,40),(0x7249114187eaf962,36,43),(0x31835383f677566f4,36,51),(0x27674a9f324d3a78,39,40),(0x1aff1e8848b09,39,43),(0x7d14c2be4a35e363d,40,40),(0xd8dc0ba8e8732e0c,40,41),(0xb0e340262fae29c7e,40,45),(0x698164b47200a1bc8,40,48),(0x465ad24d255801160,40,50),(0x1105b868e9076374,41,47),(0xdd6a883ab2dc75,42,43),(0x165f919359c783c,43,43),(0x1016608e0288ca374,43,45),(0x120fedb72479fa7d,43,47),(0x65992d70ee7aef28,43,50),(0x1026f27af65dbcd5ca,45,47),(0x6a4d6e5fd61ce1456,45,49),(0xde5816935ca2455a8,45,51),(0x4d04e949135d1fcb2,47,48),(0x1d5315f4b49af6de6,49,49),(0x9b8cfcf21d39eca40,49,52),(0x5eaef67e9c5981060,50,51),(0xaf70442e3e2605a36,50,52),(0xf08592a995b393106,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2821 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2821

namespace W113Vega13.C04.N2826
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2826
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2826.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x25f1cdc0e2cab1baaecc6,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0x18c65285a4bf15ddcc909e,0x110010002110,[.raw 2 0x35f7fd7 8 0x136020128020c04]⟩,⟨2,0x42526d1d71053f633588a,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x111b8d43c1f129a68cfcb4,0x1110010002110,[.raw 2 0x15f7fd7 8 0x136020c04012802]⟩,⟨2,0x98dd60dda5149e437312c,0x1110010001120,[.raw 2 0x15f7f5f 13 0x136020c04012b012919281907]⟩,⟨2,0xaac88dc164d60b90f1ab0,0x110001000211,[.raw 2 0x35fdff5 24 0x13502012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xb34634f413fa4282aeba,0x1011011000021,[.raw 2 0x1d75ffd 29 0x132021936012b0528142414220420041d0419041802130812020f1919]⟩,⟨2,0x1f29bd3b0a3414f62c43ce,0x11010000211,[.raw 2 0x3d77ff5 23 0x13402053605350a24022002190218021202110a0c0a13]⟩,⟨2,0x121182e315e6b47788f368,0x110020000111,[.raw 2 0x35fffd5 27 0x12f0205320a310a300f2d05281424042004190818021702121917]⟩,⟨2,0x348ad3d97ea90e22159e78,0x110002000111,[.raw 2 0x35fffd5 27 0x1350205320a310a300f2d05281424042004190818021702121917]⟩,⟨2,0x63aa4b11ba9af4bea448e,0x100100111120,[.raw 2 0x37df55f 29 0x1936012b0528142414220420041d0419041802130812020f1919013202]⟩,⟨2,0x1ea3a337df856b92d3ea50,0x101001010211,[.raw 2 0x377ddf5 17 0x5360a35021d021904180212050d013002]⟩,⟨2,0x1491d6678a3798cbb89be2,0x110010001210,[.raw 2 0x35f7f77 17 0x136020a350530021d021904180212050d]⟩,⟨2,0x13cbf96edc7464525572e8,0x1010110101200,[.raw 2 0x1dd777f 17 0x1300205360a35021d021904180212050d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2826.length) := [(0x1e4fa89b333063fdd624c,12,42),(0x160baae2ceb4e40b50a380,13,25),(0x2eba73ba3bc48e487005d8,13,32),(0x29d47a66d9ba0db1c319aa,13,49),(0x1573313da155e61eb1450c,14,29),(0xdc04365cbec5fba0554ee,14,49),(0xeb2e77fa8c4a09ab86fd4,15,32),(0x477de2264acf3edd100e6,15,43),(0xcfbd19852248e83d991bc,15,49),(0x27b9c12333d7eb689f8394,15,54),(0x24bafa7c817f9599c86604,16,36),(0x5c93f504ab4bb7efc4378,17,32),(0x4bd9a40362bafabb28e1a,17,43),(0x409ebfdc193393e7933e90,17,54),(0x1bea922241a2a5d22458f8,18,22),(0xae4563786a2a850e07c40,18,28),(0x7b141ceaee48a786aa2c0,18,32),(0x93f1e69bfafc6b0550d0,18,33),(0x12cefd8e1b7b20daab3ade,18,49),(0x2a83506170ab5d76a49d50,18,53),(0x1fb9a8e253099c25c068e0,19,32),(0x32fb6fc7889b7db2afa38e,19,49),(0x1b070525437ea14fd18d60,20,24),(0x11028c1e774b514d00d0b0,20,47),(0x4fde0cd31081951da6fbf6,21,54),(0xd563c18e7876374d87f58,22,24),(0x160e6c25a681e2696fbe0c,22,25),(0x784d73dbf6e71376750bc,22,36),(0x503d22a1940a4d201b2260,22,47),(0x9a230d8034ed732133e832,22,54),(0x638f0d4155cc0aa4be401c,23,50),(0x604e35268323b0a594f00,24,40),(0x19a9427c8f081456c5b736,24,45),(0x2bfe5f0a3b562640d6dd4c,25,26),(0x8f2966cb8ef0e0437d8dc,25,33),(0x83a6c7f2c85ef142f6dc,25,43),(0x1eecccddf45f2565f5f94e,25,50),(0x474bbc6ea4ad8fa5e6135c,26,29),(0x2cc4973b0b7488e89425c8,26,34),(0x4a91140ed1156a6338630c,27,29),(0x686a18c844aeea57db5b44,27,35),(0x4188ebf3e0d3adda88fc3e,27,50),(0x14c24b2afc7b43374679b0,28,29),(0x35a8755b1b996047e181b4,28,40),(0x2fd36c55ecd0d0e96fee,29,42),(0x478d7986b000cf0d1add6e,29,47),(0x125e74748ad4b1667d98fa,30,48),(0xc03a7a6587a0adaff2e30,31,32),(0x4124a62eb69e36f92dbcb0,31,35),(0x1c7cbf8efcefe2b6d3ca9e,31,48),(0xf7da8a625cb343200953c,32,32),(0x35004b09ee9538a70fddc,32,41),(0x14e3129a5548170769e596,32,46),(0x21d0d53a55c5feaa6439c8,33,47),(0xc3924c603048c2138c770,33,49),(0x87e48f36a92b839fde42b4,33,54),(0x1759c0dda85a8ed1706800,34,42),(0x8f251f748af41136eee08,35,38),(0x937707876dfb87ed1688c,35,42),(0xb5548d507bf49dfaeb276,36,39),(0xfb708320f672ff33da028,36,41),(0x686dac9691a995c5c4158,36,42),(0x3e5d15073e1e94f1f21e4,36,43),(0x519e68cb18bdc98118796,38,40),(0x58431eccc90cdaf7da37,38,43),(0x1b48a8d5e39c8bc570bd,38,54),(0x1ece843712e58d252aa1,39,43),(0x309a6293545d41ad69481,40,41),(0x9fe36072b9d556180188,42,43),(0x7bd3876d365eb5a2eb44d,42,49),(0x8e36143b168ffffe26512,42,50),(0x29e16e8ef5ce127c7824,43,43),(0x5c1064b91acfb0ffb9bca,43,45),(0x30f82a45534c9100b871c,43,47),(0xaad88737f91f711c8cd2d,43,53),(0x350bc0c4218620904e6e7,45,48),(0x7d523fe73aec968eecfff7,45,50),(0xced31afdb379a9e730fa6,47,49)]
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
theorem conclusion : AffineWireTree.Solves t2826 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2826

namespace W113Vega13.C04.N2829
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2829
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2829.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x786ae767e591a1a235546,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1380136012f06012802]⟩,⟨2,0x6f93618c181734338cd8e,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13802012802]⟩,⟨2,0x3d7d67132b68bec2515e6,0x1110010001120,[.raw 2 0x15f7f5f 11 0x13802012b012919281907]⟩,⟨2,0x334b4d341cd73b195513e,0x110010000112,[.raw 2 0x35f7fd7 13 0x12f0201360131013001280209]⟩,⟨2,0x45ea696e67d64aa90700a,0x110001000211,[.raw 2 0x35fdff5 24 0x13502012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xc6974eb20d3ddfcd79bc4,0x1001010000211,[.raw 2 0x1f77ff5 24 0x13702012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0x53f98719ad2646af339ca,0x110020000111,[.raw 2 0x35fffd5 25 0x12f0205360f310f30142d0528142404200419081804171e15]⟩,⟨2,0x3bf3d39dba075827b3db2,0x10110100120,[.raw 2 0x3dd77df 37 0x643602de3402de3003c22d112b02294b2808b32405d5226920051d4b19231805bc1b013102]⟩,⟨2,0x41a43c465ee34862244a,0x11010100120,[.raw 2 0x3d777df 37 0x28367834643001962d052b0f2801aa2301a0221420121d0a191c18041401e61b0131022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2829.length) := [(0x1a00b8592d92d3616fb1f4,4,15),(0x1a3af16b796b5540c20c0,4,26),(0x3f753b6090bb8a4689e3c,4,30),(0x52d65d458cc9c3d8b89c,4,52),(0x2095e28e04a965fdccda48,10,31),(0x3d8e33dba980cdfc712a9e,10,47),(0x7712f5f02b7464ff9baa4,13,29),(0x18dc58ad000f0bb4be4dc,13,40),(0x11b5bc2972d5ed2fa46e8,14,43),(0xa4278eb1f56ab1549e210,15,32),(0x171835b01d8e1611aa2868,15,36),(0x2584d2162d51c0e65c6184,15,40),(0x1f6ee9ef0bb50e27c00e6,15,43),(0x1143be94676b64ab9f2fa6,15,48),(0x5a6c04543ce1d1d920042,15,52),(0x6a082577be72e6341f8,18,29),(0x13e7bb31d284781ce9858,18,54),(0xbac309cfe11c6161cbd0,19,43),(0x63d5ac79582d79e60e82c,20,36),(0xea939ceb75704c98b71c,21,25),(0x102b0ebb17b292f27898a4,21,36),(0x240b487a84eb446cd64f8,21,56),(0x439044bcadee33eb6ab4,22,25),(0xf26081d5fb6e4c55df5b4,22,45),(0xe8ab4f4c4819eedb40c2,22,47),(0x58443ba4901c1c442f6,23,43),(0x136126ead6839c021df91a,23,50),(0x7d9f1248c37af0c40a51c,24,24),(0xbe67b4392a2858034e694,24,25),(0x8cdf3d09fc1b777b7db8c,24,29),(0x4273b54e64a4a0dad053c,24,32),(0x3d3cd44f988a9401dd1a2,24,45),(0x1c057f9c3c8600caf3b040,24,48),(0x20ade8778274fa235024d4,24,50),(0x3b2b7c0be4f1928c20d62,24,52),(0x7af5a64829908dcc7d6b8,25,25),(0xc86ce086c6f599530dde0,25,32),(0x6071a62125d7ec2a3c4d0,25,33),(0x38ca27ad5c89a177dada,25,38),(0x4133152d25abf68c14f4,25,43),(0xc1f89dcf158e49837ee8a,25,48),(0x192186e77214a05a5a8bc2,25,50),(0x67f7683e85cafe87bac2a,25,51),(0x4a4b9812442e6168b305c,26,29),(0x14dc066157101748eae100,26,34),(0x5268536ce51680dfc561c,26,35),(0x51101328c915d887fb5c8,26,52),(0x24983419ceee6edab8bdd2,26,56),(0x43bf50d70a83bc2b7d1f4,27,29),(0x26c3947934dea8137a8318,27,34),(0x172e03b5718e3cf8b9af4,27,50),(0x7ad89a00d5bdd47a1178,27,56),(0x1d12f22161b7f8954908,29,29),(0x2a307269d2fd836046e2,29,39),(0x42d0cdcd6bbd124444894,29,45),(0x2a509fdb0e9582b412cfc,30,34),(0xe3a78a6d799f79d5853a4,30,36),(0xb3b9c2e6902e224ce102,31,43),(0x299f9f527183c00e59c1ac,31,50),(0x89af7526646ca91f20864,32,32),(0x30f0a46d14537b007d2538,32,36),(0x3b60a6e88e7c63e4a72bc2,32,45),(0x3b9864dce88346c3d1e4e,32,56),(0xda080d379d56537d261b0,33,36),(0x10348cb8d75104607ba626,33,56),(0x29668f1c0614d6e1f9eda,34,41),(0x12e86b5a9e20a10619ab0,34,42),(0x10f653d8ec20944879898,36,38),(0x1cbf4fea3ef33c63bdf46,36,43),(0x25274f4efe23942520d1,38,43),(0xd0c1f3c2030c795f9598,38,50),(0x3987e5653c060b6870d3e,38,56),(0xb6e20258f09d22113b2,41,43),(0x17de4b774eca201687494,41,50),(0x64a22fa5b1f37252a2c,42,43),(0x183eef5c1b9a8d449e8b,43,43),(0x12c4055b3c5263a53929b,43,56),(0x2ee9cc05079ff2955029e0,45,51),(0x31c353fc8e4b2c4847cdc,45,54),(0x214ff820ac9c2430337df,49,53),(0x62669a218f092846ba40b,49,55),(0x84a64ef42bcfd36a279f,52,56)]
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
theorem conclusion : AffineWireTree.Solves t2829 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2829

namespace W113Vega13.C04.N2830
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2830
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2830.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x21ff841afe62224c27b16,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x3637f9d155f580124e72a,0x110010000112,[.raw 2 0x35f7fd7 13 0x12f0201360131013001280209]⟩,⟨2,0x3f481d87f2100054c606,0x110010001112,[.raw 2 0x35f7f57 8 0x12f020304013602]⟩,⟨2,0x142245390d2ff2c499752,0x1001010000211,[.raw 2 0x1f77ff5 24 0x13702012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0xba1c484b4c935e24b9ce,0x1010110201100,[.raw 2 0x1dd7f5f 29 0x130022d383231412f3c2d032b6e221820021d061c1e1902181e127d19]⟩,⟨2,0x1adea37b09896b39ea1d8,0x1010210101100,[.raw 2 0x1df775f 29 0x130022d383231412f3c2d032b6e2402201e1d0219181806171e127d19]⟩,⟨2,0x934c573d394f1fec287e,0x110020000111,[.raw 2 0x35fffd5 25 0x12f0205360f310f30142d0528142404200419081804171e15]⟩,⟨2,0xae377436da6eae088e40,0x1002010000111,[.raw 2 0x1ff7fd5 25 0x1370205360f310f30142d052814220820041d041c04181e15]⟩,⟨2,0x17eefddbac0faabcaa976,0x101001010211,[.raw 2 0x377ddf5 15 0x19381931192f012b0126190b013002]⟩,⟨2,0x6b6271b22d85802e6ac4,0x1110010200110,[.raw 2 0x15f7fd7 33 0x7d377d3501fa2d062b0126192502de2403902302de225a0f03f40c039017012802]⟩,⟨2,0x17d957b208d87eca2a178,0x1110010201110,[.raw 2 0x15f7f57 27 0x64315f302d2f052e322d022b01c82302162a10160f01cd15013802]⟩,⟨2,0x270c742c3f4edbd6ab400,0x10110100120,[.raw 2 0x3dd77df 40 0x1fa3804bf3406b93005ee2d212b03290ea1240aad2201a5201e1e411d01a51941180af81b013102]⟩,⟨2,0xdbc2131d82fe74dbd8d6,0x110001000211,[.raw 2 0x35fdff5 24 0x13502012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x11a508da9e80cfa2a8798,0x110002000111,[.raw 2 0x35fffd5 25 0x1350205360f310f30142d0528142404200419081804171e15]⟩,⟨2,0x2e44dabb46213156b56a6,0x101201010011,[.raw 2 0x377ddf5 29 0x2d383231412f3c2d032b6e2402201e1d0219181806171e127d19013002]⟩,⟨2,0x19c22a1faa44493a9f28,0x1101001011021,[.raw 2 0x177dd7d 40 0x1310201fa3804bf3406b93005ee2d212b03290ea1240aad2201a5201e1e411d01a51941180af81b]⟩,⟨2,0x137fff35d7930edcce914,0x1101001011012,[.raw 2 0x177dd77 10 0x1310201380130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2830.length) := [(0xcd0e0e807f165c5127ee,3,38),(0x346e58c51811992730f2a,4,38),(0xa82af472bc10b9a200b28,10,24),(0x5c1c632ea500751445f68,13,47),(0xf17ca096336db9047932,13,49),(0x2628a4aaaec9e14eceb12,13,50),(0x978939b53cda4f1384baa,13,52),(0xa1e8dc21f3418e90f62ac,13,53),(0x35239a6e57f95947e986,14,43),(0x3c3040e660cc49f850714,15,32),(0x48b41744e996217b4d826,15,47),(0x13d14bace019e94d133e0,15,52),(0x17fb4ea12f5f33095e830,17,35),(0x974a4f92de8ec7ce110e,17,43),(0x4f879141ccf0ffff103a8,18,29),(0x4bb7245068976321b5580,18,34),(0x146952e39e5b2de5358e6c,18,35),(0xd4a31d6a876cc7dbf144,19,47),(0x90be14156468e018a2c68,20,36),(0x2509fb8d01f6251df8da8,21,36),(0x25bf8994b2932c298807e,21,45),(0x2416b7fb76eee4ee0268,22,43),(0xc363b8f11d91d383deb20,22,45),(0x72d43ed4dc79f42fac984,22,47),(0x1f865d1eeca23ae660f28,22,49),(0xd07dc85234a264ceba748,23,35),(0x9dcac7ba56bc3b89dc88,23,50),(0xd3d19809ec64fae56814,24,32),(0x23808984ee5593c4bc892,24,48),(0xef0024c12ddd72e7d53fa,24,50),(0x66a431275c9772c373720,24,52),(0x199592d3e2f3e6b5ec15c,25,25),(0x1f34b41652a36f19f7cc8,25,26),(0xa814f64e797e340f4d98,25,53),(0x9d2423d5183d15b38b46,25,55),(0xb56e163bf34af06cbbb14,27,35),(0x4bc0e3d4934ee727aee6,28,43),(0x951943c0d724f67e2f106,28,47),(0x1cd1ae7960068882eafc4,29,29),(0x1974707c2ee5759a501d8,29,31),(0xd30e1c5e6b2ca8b08b090,29,40),(0x18721153a8d64213878c,29,43),(0x9b00f2fec9c16a1a2de72,29,45),(0x90897483e0fc5f44fdbcc,29,55),(0xec3d2076fc59fbd1a7aa,29,56),(0x76f2b5ab440b4dda158,31,32),(0x7e16c0da63003835a2a98,31,35),(0x8db481b2d43278f98641c,31,50),(0xf542c78f8a88026a75724,32,36),(0x10219493e45cd6258eb2e6,32,45),(0x718ca75fb451b92b9a3fe,32,47),(0x1359ef455e65908d05540,33,33),(0x567244069a9b4c08926a6,33,47),(0x41f7bda5c8e008acb9a46,33,49),(0x4bb895a43343bdb15270,34,42),(0x1a31e46d3ce41a49f70f4,34,43),(0x7ee299552cab8d5736c6,35,42),(0x154102bc0aacbd47ef3a,36,39),(0x261f04f8172c4086f48f2,36,42),(0x9938f5bcf5635f88990,38,43),(0x18cadd6238ac26e49d9,38,45),(0x1dc6113e0a42d96b0ec,39,43),(0x3923a2bb5eeec3f4b6e2,39,45),(0x5685127b81cd4d865fc3,41,52),(0x186a6cc71f8878202188,41,53),(0xa8d96934379532e4969,42,43),(0xa98577867d44cc3e4b1,43,43),(0x67deb9d67e7ffe04567c,43,45),(0x2bc3ca991344fae945b8e,43,47),(0xbefc7647e8bd4e8d97413,45,50),(0x6371eefacb0cd92e46336,45,53),(0xbefc84af7e3fb59245d49,45,54),(0x27e6b1c212e0c8f7857ce,47,53),(0xe03601482368b4cca3873,49,49),(0x82c4961ec6ef2f01016e3,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2830 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2830

namespace W113Vega13.C04.N2831
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2831
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2831.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x19a38e5ceb62821f25e53e6,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x7a0cc49511aa7e7c6ed330,0x110010000112,[.raw 2 0x35f7fd7 13 0x12f0201360131013001280209]⟩,⟨2,0x951d6ed005f6c7da4e12a,0x110020000111,[.raw 2 0x35fffd5 30 0x12f024b3719321931322d022b0127012632240a1928183217320c01af19]⟩,⟨2,0x3d8fa7cc420b39a19d3d354,0x210010000111,[.raw 2 0x3df7fd5 30 0x12f0201c837193101af2d062b012750180a13018c120a1102de0c03a915]⟩,⟨2,0x23820a86334f2c23a067acc,0x110002000111,[.raw 2 0x35fffd5 30 0x135024b3719321931322d022b0127012632240a1928183217320c01af19]⟩,⟨2,0xc393244d22c1ae3a2a80ec,0x110001000211,[.raw 2 0x35fdff5 24 0x13502012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x14f4f711eed9fc6fa40f80c,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x130020a37142f0a2d012b05281e23061d061904180c121e15]⟩,⟨2,0x1bec66de8768fa8d2c8bba4,0x1011011000021,[.raw 2 0x1d75ffd 37 0x1320201fa3701873101c82f552d102b232801f024028e22061d5e180c173c120610029d1b]⟩,⟨2,0x22e33a70cac36f474a7f5f4,0x1110010200110,[.raw 2 0x15f7fd7 21 0x192f192d012b0126322432233222640c3211012802]⟩,⟨2,0x10fae7b147cfcb877fa2d80,0x10110100120,[.raw 2 0x3dd77df 39 0x193701af3604d83404bf3005ee2d1d2b04297d280e882409b02201aa2078193c1809971b013102]⟩,⟨2,0xb3cb03038f49354bcde694,0x11010000211,[.raw 2 0x3d77ff5 23 0x134020a350531052d14240a230220061802120a0c0a13]⟩,⟨2,0x18c316189293585e231cd72,0x101001210011,[.raw 2 0x377ddf5 25 0xa37142f0a2d012b05281e23061d061904180c121e15013002]⟩,⟨2,0x15e1b6398a157cc9d4cd5d6,0x1101001011021,[.raw 2 0x177dd7d 39 0x13102193701af3604d83404bf3005ee2d1d2b04297d280e882409b02201aa2078193c1809971b]⟩,⟨2,0x238aa3123af7936b01954da,0x100100111120,[.raw 2 0x37df55f 37 0x1fa3701873101c82f552d102b232801f024028e22061d5e180c173c120610029d1b013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2831.length) := [(0x6b59277d57035114364a74,13,24),(0xe085e4dc9b5623f31316a0,13,31),(0x1b11a97cfa88d559e6ee0d4,13,45),(0xbde4491b84acd27f4fc1190,13,47),(0x83a5f778e108f3f21a6c46,14,43),(0x2264465b4d17fcc7dba2ea4,15,15),(0x1f96b6d5a9c7acef381cd44,15,24),(0xc375f4b994fce7085d20c8,15,29),(0x16c4406b12864cbcd965ac,15,33),(0x72bb2543e972668c1a118a,15,43),(0x2f9902a1642b8cd26604b02,15,49),(0x3cd8a96291a0f3d2b29ad7c,15,55),(0x3243f401ff52d4749a47a8,16,43),(0x21229bdf179dfff28009f88,17,29),(0x96ab54d0dc07fd42d647d8,17,43),(0x89032379ee790f147686558,17,55),(0x1e7a77765db56f056e85b34,18,18),(0x2ffea60d6e58df4a49f9d0,18,29),(0x17e1bf5e8fceedd5b5de8c,18,43),(0xc0f36cc39a95b48858080c,18,49),(0xfdf48db13645fcbd25f4be,18,55),(0x192d7df765ac5c7eed67da4,19,29),(0x48c4a8852d4d84a265e708,19,43),(0x15dcdcc4d29419a9b9a46c4,20,24),(0x40abe6390a7568c248622e2,21,45),(0x12eb4dcbc5513904ea32126,21,47),(0x4c676bad0332d4f97dda1bc,22,24),(0x810df128739dbe22f75d8bc,22,36),(0x789c2deeb5f167aa4593154,22,47),(0x1823fd8e0d2ffee9acc9c72,23,50),(0x1be673fa35cac23162bbc1c,24,29),(0x9ec5137f3f23fbdc058868,24,32),(0x10c5a3f2c5a118cf2de16e8,25,25),(0x89e2fc2bcace59e5953b44,25,28),(0x10cef7d8cc5d08f0172067c,25,40),(0xfe182b5943bf3dfd37c8f8,25,52),(0x38bcbb40e396b29a2db168,26,26),(0x1dcd0010bf49c0273c4808,26,43),(0x19ec4a8e1497eaa15ea1732,26,47),(0x2d25bbfeb7db7dd8cb0feca,26,49),(0x54fd1c18358aeea6143d9a6,26,55),(0x661b3b9004ffdd6d05900,27,43),(0x78c08e6bf85dc533d3fb58,27,55),(0x36f9c86576b2165010e6ac,28,36),(0xfae919729828b7e151e6a2,28,47),(0x2e0863fd9775d50a689b112,28,55),(0x51d9ead57ed200f75da40,29,30),(0x1b98e9b18c19410df2ba3ac,29,31),(0x9878e2e726769d06a6dd690,30,34),(0xce45aff3c3d8768d540c6,30,43),(0x20b14a799f6d8c6f3604cca,30,47),(0x763e28e8f7a8ddf182ba78,31,35),(0x3dbf40f5992fff290f667e,31,43),(0x47770321df8467b1647aac0,31,52),(0x80670d149bb616f160729ac,31,55),(0x5abb2d88fd98c4a8c3e4ef6,32,45),(0x5fbe08744d2fff40a99ce40,33,34),(0x3315b1a083e517cad7a0b3c,33,45),(0xa085ad852d6967b474761a8,33,47),(0x6843855dcc7b928f58cf340,33,55),(0xbe5125549b95e5bcaa462,34,38),(0x770bb36916e8ee21a14920,34,41),(0xac35627d3a76200e948d56,34,42),(0xf27ee62ebccb75b78f78c,36,41),(0x4d7cdd316566cef2a8f4b0,36,42),(0x67c24b10b632d9fc06591,38,52),(0x25c246c686534ec362638,39,43),(0x1f912496423710536f866c,39,52),(0x87806b04ac298e32c6061b,39,53),(0x9b09464f1589c0956927f9,40,41),(0x6019849181aa1803074b95,41,47),(0x1d52d01c94b795c25d45ac,41,53),(0x1089235c920c8f64d44ae,42,43),(0x101afc7c9b88a46f6504bfe6,45,51),(0x62979e09193f9bfa1d4bf2,45,52),(0x2db8bdf63bc029e009bae2e,45,53),(0x11a5201f190c61a3bc8e4cac,49,49),(0x44872eff673b2fb930409d8,50,50)]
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
theorem conclusion : AffineWireTree.Solves t2831 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2831

namespace W113Vega13.C04.N2832
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2832.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x14e76b45245c079ed0408,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0xee6e1cf121de98424560,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x1ce7be39f994e9f99d9b8,0x210010000111,[.raw 2 0x3df7fd5 30 0x12f0201c835193101af2d062b012750200a13018c120a1102de0c03a915]⟩,⟨2,0x1ca83b29c1ee2f6456e88,0x1110010200110,[.raw 2 0x15f7fd7 21 0x192f192d012b0126322432233222640c3211012802]⟩,⟨2,0x119a72aa43df7170ea6f0,0x1011011000021,[.raw 2 0x1d75ffd 37 0x1320202843501963101cd2f502d102b2828028e2402a2226420081e061d02193e1202b11b]⟩,⟨2,0x65157bb4b27d4a10b330,0x12010000111,[.raw 2 0x3df7fd5 30 0x1340201c835193101af2d062b012750200a13018c120a1102de0c03a915]⟩,⟨2,0x37302cd811904a554dc8,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x130020a35142f0a2d012b05281e230420061d06190c121e15]⟩,⟨2,0x1ac26488bce9a9bf6a188,0x100100111120,[.raw 2 0x37df55f 37 0x2843501963101cd2f502d102b2828028e2402a2226420081e061d02193e1202b11b013202]⟩,⟨2,0x1435aa7db80680aebaa18,0x101001210011,[.raw 2 0x377ddf5 25 0xa35142f0a2d012b05281e230420061d06190c121e15013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2832.length) := [(0x4a94d901b7294873380d0,3,26),(0x6c7c2b8b83d46b7d4840,3,31),(0x8b64daf26f9a6a37f910,3,42),(0x121d516fbd78286517fd0,4,13),(0x1f5bdc68c38c740ab7c8,4,41),(0x458a60c3cc7e614f419c0,10,31),(0x2fd2e5beedc2cafd3e2e,13,43),(0x543a84bfd6ad31939e720,13,47),(0x3c46ae23b909468c2e88,13,49),(0x407efdbd049281fa6c5c,14,43),(0xf72e0d95e5fcd60930d0,15,29),(0x1bac93b266299638386a0,15,32),(0x2d5a2e77109dd706e7be0,15,34),(0x1e817eeeea7b332b0840,15,43),(0x2fd97099e81a5402a1c18,15,47),(0x1384649adbd480a633d60,15,53),(0x7fde32418a9491cab750,16,32),(0x104065c9230f8191e10e0,16,34),(0x493ed5a0ca9493f20f3a,16,43),(0x4081b0238f5d55b649c8,16,49),(0x423a020a953f57d8a0e50,17,34),(0x47d0fbf8b7e4e1fa75ab,17,43),(0xc2684f3f56bc63f59e68,17,49),(0x3605f917867efb6621440,18,29),(0x3da9809942ff6cbc36940,18,49),(0x88c7169c6fe50a9fd50,19,29),(0x2cb018175bbd0a9912c50,19,34),(0x130fe7c0910a747ffc3d,19,43),(0x27c9f8407f9d26112a520,19,49),(0x18c742d6249f7b0720668,20,47),(0x851387bd0cbc24267a6e8,22,47),(0x2193ec9b62e2b2269b978,22,53),(0x639d0b84661f3a7a2038,23,50),(0xfc43b046dcc96d98a5d0,23,52),(0x1a9dd0348e199f7b65ac0,24,29),(0x83199b55140ab0a2f4e58,24,48),(0x8297c54b9778d6e11510,25,25),(0xf8363bf9ac83f3c9620,25,29),(0x114891f003bf4ad26e968,25,40),(0xfee9ad91ea1cbfeb5c0,25,50),(0x45635bfa20914d8916b48,25,52),(0x1ece1200be621500eaee0,26,32),(0x30f98d7ee7d5a6e3cf7f0,26,36),(0x494b558dfe58bd0b8b6,26,43),(0x5ae84e507725e0b81ea38,26,53),(0x1628398b119d7aec1589,27,43),(0x202bfc3c87b12c6489b40,28,32),(0x3593a0634324b24208560,28,36),(0x21495344cab23e3a2559,28,43),(0xd63dc38cde6f23332770,28,53),(0x129092d61929ce5a00ce0,29,30),(0x6a72c9d00ff311ee96d0,29,32),(0x12c5908761dbb90a7a80,29,36),(0x248ee7b22519d72c1f290,29,45),(0x47c7a8692b49e7e6a0870,29,47),(0x5e950c320541067da950,30,32),(0x9aed6dec1e6c8c80940,30,34),(0x1bfb4a92b9b13cfb34a70,30,35),(0x107f16ee0c5cf66fa829,30,43),(0xb143490ba6231b27fa50,30,49),(0x28eea15dbd72c85af230,31,32),(0x40935f4d19295dffeb08,31,40),(0xf6d2f6ea9f439a15d690,32,33),(0x4cc2af14b5eb86bf568,32,39),(0x53728acd551ff59478c18,32,45),(0x136873857307ada4b4618,32,49),(0x25e2acbbd59bf2ff33c0,33,33),(0x217644645bb69e207d8d,33,43),(0x164ab6eadfec34fda6850,33,45),(0x86a4c245ccac6ce0a6c58,33,47),(0x5d7e338221811ad3bff00,33,53),(0x7777572350b329b61778,36,41),(0x117d93a1eee81a006198,39,49),(0x2ed070bb49a7a64bedc84,40,40),(0xadb9f9b1adbbacac7f0,41,47),(0x253884b81660d53f61f,43,43),(0x3077e4d3e790f148fb73,43,47),(0x1262491e43681e1d54f32c,45,51),(0x1ac8411c8f018ca8b7600,45,52),(0x4e3a119fa6a47da5e6d50,49,49),(0x27f18157c579153df0e0,50,50),(0x9fb1a9a066af6de34c24,50,52),(0xce013eb33cddf8dd9e68,51,53)]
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
theorem conclusion : AffineWireTree.Solves t2832 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2832

namespace W113Vega13.C04.N2833
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2833
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2833.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1ff2566a08921f09b5600e,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1932012b0126322219090134012f012806]⟩,⟨2,0x482f920fb7e357ba2ee633,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x20c85aae3595953a8bf31c,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0x68902e765a43bb54701133,0x1110010200110,[.raw 2 0x15f7fd7 25 0x19341930322f192d022b0129012632233222640c4b15012802]⟩,⟨2,0xa22422286133fd9c66784,0x1011021000011,[.raw 2 0x1d7dff5 27 0x132024634692f1e2d012b3c280220021e021d021a1e180a0f4617]⟩,⟨2,0x2772d3a02ed640fff234da,0x1011010000211,[.raw 2 0x1d77ff5 15 0x133021934192f012b19280126190b]⟩,⟨2,0x9587c0a10672dc50724a32,0x210010000111,[.raw 2 0x3df7fd5 19 0x12f020a34052d021d02180216021202110f0f]⟩,⟨2,0x4261cc9518d3aad2243f3c,0x100120111100,[.raw 2 0x37df55f 27 0x4634692f1e2d012b3c280220021e021d021a1e180a0f4617013202]⟩,⟨2,0x20ed6d92ee066c3dc51c80,0x100102111100,[.raw 2 0x37df55f 15 0x1934192f012b19280126190b013202]⟩,⟨2,0x1ff5ff4fefa484279e23d0,0x100100111120,[.raw 2 0x37df55f 34 0x19634642f232d062b232801aa220e21061e1a1d061c061a2818640301961b013202]⟩,⟨2,0xbeaf0ca64f710fd660faa,0x1011010200011,[.raw 2 0x1d77ff5 17 0x1320222041934192f012b19280126190b]⟩,⟨2,0x7418e7a540377094bdfdee,0x101001210011,[.raw 2 0x377ddf5 27 0xa34142f0a2d012b05281e23061d041c0619041808121e17013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2833.length) := [(0x64d77c7c3a5bcc40ff2044,3,30),(0x1fd13c4c0154ce63bdd1844,3,33),(0xc80272d35bcfce17c1ddc,3,38),(0x7b531658ceff4b1b38960,3,41),(0x1d3dacd3d184def8013c1e,3,42),(0xaa6410f2e3a69212effe98,4,15),(0xc8d92884fe4d971cc061d4,4,30),(0x1515d8c77fab0d50c9fc8c4,4,33),(0x1c40184297f6a138e207ba,4,41),(0x18d97a9ba84faf8ac5dc3c,13,43),(0x996fa5f8acc22d5bd8bd24,13,45),(0xcc57a8162ebd70809d8d4c,13,47),(0xbd12249c5dd24c68bfdae,14,43),(0x48e57f613fe6664cb2ecb4,14,52),(0x1745dee4a60071d9ca3318,15,29),(0x4c970754a3189c16ba754,15,32),(0x330425040255cb6cd9b350,15,33),(0xd1081f3b739b6e9651f8f4,15,34),(0xbe8f8568dc1ff90587dd4,16,29),(0xa57182688446872d9514c,16,43),(0x5965d03c406529bf59998,16,51),(0x6395083ba9770c2506bc4,17,43),(0x1021308c4b750a3310fa7e8,17,52),(0xde37f2896fca0426b52754,18,29),(0xded48613bc38266f80872,18,43),(0x1a5666ef7807ffad4c3e6f8,18,49),(0xaa0324e944e924efec1a82,18,52),(0x2670d1945697d41906bfe8,19,29),(0x8aee3c0c916efa882b418,19,43),(0x1e34083ae0da4d46db4078,22,24),(0xacaa755b53a031230f2cb8,22,34),(0x5a0551dc4a7d6ea7a48dbc,22,36),(0x756d80e82030801dee3ed4,22,45),(0x4066f5cff0fc3dc0dafcc0,22,48),(0x17d8cc2401ab45d96fa674,23,25),(0x5e0749d718e9f79bfefcc9,23,40),(0x1476929a7b67b43d617dc06,23,50),(0x3097a6229e84b9b1783bb4,24,24),(0x2612a22cb350da6a09e138,24,29),(0x2cf35ca43868c45099cb8c,24,32),(0x453e95ba8d9e0b02a8e604,24,33),(0xc4ed5fc747b5f85ba0b74,24,40),(0x13f84bf36ec7d2e67b1945e,24,48),(0x2de2d6dbd572e7cb514eb0,24,51),(0x31a6b821616508e3528b4,25,25),(0x53271671b8bc50546a0c7c,25,40),(0x42408888c0f9055d9b1d14,25,50),(0x24fccbcee0faecb1f7205c,26,26),(0x2bb0e4d0ea158b433c16c,26,33),(0x4ed3476fc88bd92da150f2,28,45),(0x4da88cba83440db604c40,28,52),(0x483fcd3b91b1a98a412348,29,30),(0x9d2dcefc34ef9389f4b3c,29,31),(0x1cda6c0ed0d49d453bacdc,30,35),(0x52192a3edf03bd83d62c,30,43),(0x5117240aab80f39ecbad2c,31,35),(0x1d302f376c988a7909bd4,31,43),(0x2a77f940f0b7c5a66c28fc,32,32),(0x6489d7a60eb61e1a4114,32,43),(0x182e517df09758590c5ce26,32,45),(0x54e91737df90a8c9f8cd42,32,52),(0x9c61f92c0cdb3014ca6304,33,34),(0x504bb2e7d41b6e71d9502,33,43),(0xb1973744a7db4d1e6ac9b8,33,45),(0x1f03f1a9b101dc99baf7cf0,33,47),(0xb92746368b53c60fc6fd6,34,38),(0x16eb7c681cdc7f498333dc,36,38),(0x298e3509a9c6d25c07d1e,39,43),(0xf3e1ca1cd054546ac4d6a,39,47),(0x58bdc5feb9971818317e8,40,41),(0x1eda92cd4cd65f21724d8e,41,47),(0x661559fae6132ced11be,43,43),(0x54b83b7d4a68e506096cd,43,47),(0x8afb2ca202cbe2d3bc3f48,45,49),(0xbf3791ee5ae91b909879f9,45,50),(0x433c499d9eda12c24f92fc3,45,51),(0xda90db9342e4adcb3ce4e5,47,49),(0x22f6e497b2a44809b64606,48,48),(0x66f568745e7beb262e9c29,49,49),(0x196a68bb70ed679e67b6f85,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t2833 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2833

namespace W113Vega13.C04.N2834
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2834
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2834.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x87161eac1f384071b3706,0x1011010200110,[.raw 2 0x1d77fd7 15 0x1932012b0126322219090133020004]⟩,⟨2,0xb6a0dcaac305bc0a83180,0x210010000111,[.raw 2 0x3df7fd5 27 0x12f02143305310f2d0a230220041d061804140a120411320c3217]⟩,⟨2,0x38c69ef2a913b1b352406,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x51ff95806e7ad2778bffc,0x1011012000011,[.raw 2 0x1d77ff5 28 0x132024b33462e032b1e20021b021a1a1802171c120211020f019617]⟩,⟨2,0x7f675542cb48978a77c54,0x100102111100,[.raw 2 0x37df55f 28 0x4b33462e032b1e20021b021a1a1802171c120211020f019617013202]⟩,⟨2,0x23b41ed2e7badc9f725fa,0x100120111100,[.raw 2 0x37df55f 17 0xf330a2f021b021a0418020f0f0d013202]⟩,⟨2,0x4caed10da0ee9ad3a2256,0x1010210101100,[.raw 2 0x1df775f 27 0x1300219331432232f0a2d022b0a24121d0c1806171212020d3217]⟩,⟨2,0x97c5a86280bb1deb2dc0,0x1010110201100,[.raw 2 0x1dd7f5f 33 0x1300237336e2f372d062b01be23261d1c1c061a2c19101806133612061101dc1b]⟩,⟨2,0x3845df1a662d65f99362e,0x1011012000111,[.raw 2 0x1d77fd5 21 0x3732012b02210a200c1802150c0e32003c11013302]⟩,⟨2,0x24eaf9f42f1badd4e7de,0x110010200110,[.raw 2 0x35f7fd7 25 0x19331930322f192d022b01290126322332224b130128020c04]⟩,⟨2,0x76813b9f4765db57baa74,0x1110010200110,[.raw 2 0x15f7fd7 26 0x19331930322f192d022b012901263223322201960c4b15012802]⟩,⟨2,0x1be181fc3a5c0594b3f5a,0x100100111120,[.raw 2 0x37df55f 32 0x69330f31232f052b3c220621161d081c101a141808121610080f018c1b013202]⟩,⟨2,0x120222a5ccf89ad76a1b2,0x1011010200011,[.raw 2 0x1d77ff5 30 0x1320222044b33462e032b1e20021b021a1a1802171c120211020f019617]⟩,⟨2,0x4266ae71dbbf50ee547ba,0x1001102111100,[.raw 2 0x1f5f55f 29 0x6932042b04212a2002192c18021502142a120411731501330132012f06]⟩,⟨2,0x3bc34d96551aaf33549a4,0x110012000110,[.raw 2 0x35f7fd7 17 0x19331932192f012b0126190b0128020c04]⟩,⟨2,0xf6d839bf5ca7526a173ac,0x101201010011,[.raw 2 0x377ddf5 27 0x19331432232f0a2d022b0a24121d0c1806171212020d3217013002]⟩,⟨2,0x3f1fe3098797cf73be5b6,0x100101211100,[.raw 2 0x37ddd5f 30 0x4b33462e032b1e20021b021a1a1802171c120211020f0196170132022204]⟩,⟨2,0x3305a25d105239ba707d6,0x101001210011,[.raw 2 0x377ddf5 33 0x37336e2f372d062b01be23261d1c1c061a2c19101806133612061101dc1b013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2834.length) := [(0x2c551d3fc4ca58f3ba284,0,41),(0x38936fd4d3130527b6f62,4,39),(0xfd04dc52f8764e6f8832,10,39),(0x4ab6d88cf8eaa0c0ae442,12,39),(0x49300c7807e29523756c,13,43),(0x156364967e1daaf8d06120,13,47),(0xf4dcffbd4034b857db74,14,43),(0x12664840f517283d787db4,14,49),(0x1ee575a70f3325f0bac38,14,51),(0x4be6dbcae9259ee66cdc8,15,15),(0x60d43f74f1ee6d3f8fb58,15,33),(0x269f6030fbf640d404912,15,49),(0x28c99465229a63fcdd744,16,33),(0x133190d88598b6dd12998,16,43),(0x114b564b193fddf420c96,17,43),(0x38c70162115bc03e29498c,17,51),(0x14275d2ff6be95eb8b3248,18,18),(0xa0c004f10644ccbd0ccc,18,19),(0x2ece61fbdec43d10c2f9c,18,43),(0x19269140d73392817223a8,18,49),(0x494570cadaa5d61d22b08,19,24),(0x1152339bbf7fb0eeb147a,19,43),(0x456f7139ac987970d1c2a,19,49),(0xa4cefd6e82ebec598964,20,24),(0x99bdff3e9bd6d59e15f32,21,47),(0xe2d36092ae1bf1be9aac8,22,24),(0x8e356e963b4f02454c7e4,22,26),(0xc1154ceda28a4f7a1ce14,22,45),(0x4d9899d65498d425117dc,22,47),(0x28965eb5488e8936a9a51a,22,51),(0xc4d09ef98d8eff5ad4c7a,23,40),(0xc697684ab1689383e5938,24,25),(0x8e82d947c473a42f53000,24,32),(0x3f57dc4bb853fd1316054,24,33),(0x3fa05ee547aaee137022,24,39),(0x71d6dc36e14c3676c45dc,25,29),(0x225c06d2101c607299a9c0,25,50),(0x4be7f1c1e71371820aebc,26,29),(0x418466939ce93e6b73ce,26,43),(0x1538cad53dd96c47b7f314,26,47),(0x12fe65c041735303cf5a20,26,49),(0x239b4366813deeb16ca8,27,43),(0xa0fdd5f5f9cd80087e850,28,29),(0xdd1e2687a453f514c34aa,28,40),(0x248b98aa130290feb40ea,28,43),(0x89d7c764893d6ea4d13a,28,47),(0x233f574469930da03cb880,28,51),(0xb5ab9c04b4ad28a3a8f4,29,29),(0x134456e270b4cab5b4ce,29,39),(0x538bb0c25435bbf030966,29,40),(0x18440644339b7fccb664,29,43),(0x157adfbf0cf475b94078a6,29,44),(0x15cacd6033881b9ecc49b6,29,45),(0x1979646620196989777606,29,49),(0xf0d925f36ccade899f0d2,30,47),(0x242ea5a241c5d329483c0,31,33),(0x18a98b8b4ea6632499a70,32,32),(0x11b6e7a4ca5f1a0b3b73a8,32,47),(0x1658cf52e7f1c06f69b87a,32,51),(0xcf2e0100f2bc4fc17f336,33,45),(0x21daddd1c51775a391226e,33,47),(0x15a852d4f2a7e62249060,33,51),(0x480e9ab8e00a1142d6ed8,38,48),(0xe37bbc4186c79ee10b7d,38,50),(0x6634b3ed995fd8513ad9,38,51),(0x4344748a9c33cf62e6f7,39,43),(0x272d2cbb85e0c1dc57b75,39,47),(0x2e32b2bf7e31ad2502e63,39,50),(0x1bf375867c73aa7e0fa90,40,41),(0x20ee0f0da5d6b5100c423,41,47),(0x21a1e15ff2f023f09e1f,42,49),(0x8cbd379244a21a4b1f9e,42,51),(0x26ee6fea74390f12de04,43,43),(0x79357049947a743acb563,45,50)]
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
theorem conclusion : AffineWireTree.Solves t2834 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2834

namespace W113Vega13.C04.N2839
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2839
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2839.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x20f402f5741c5c7c353d8,0x12011000011,[.raw 2 0x3df5ff5 27 0x133026935042b041d041a2a182a1204110210020f020e280d7317]⟩,⟨2,0x199f673474d487d4d29fc,0x21011000011,[.raw 2 0x3f75ff5 10 0x133020135020c020406]⟩,⟨2,0x523bbfbb680c264ce4634,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0x6bc9271731cd708672d8,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x55fa9ff8fd8a7c146cfa0,0x110210000110,[.raw 2 0x35f7fd7 34 0x5f3501c32f01c32d042b0390242a1d50180410020f040e01aa0c02b1170128020c04]⟩,⟨2,0x25eef3c17428a3b17c3c4,0x120100111100,[.raw 2 0x37df55f 10 0x1350204040133020c04]⟩,⟨2,0xd40cad4ffa40ab0ef7bc,0x1120100111100,[.raw 2 0x17df55f 10 0x135020c020406013302]⟩,⟨2,0xbd7e16e6f48d7066f7c,0x1110010200110,[.raw 2 0x15f7fd7 33 0x3a93501fa2f01e12d0b2b01291925642301aa190a10640f07b60c048d17012802]⟩,⟨2,0x751a4eff8cfb14daa2bc,0x110010000211,[.raw 2 0x35f7ff5 13 0x12f02012b19280126320c1909]⟩,⟨2,0x1754a95dc06b13c697fe0,0x10110200100,[.raw 2 0x3dd7fdf 23 0x13102032b4623041d061c0a1922120a10140d78035513]⟩,⟨2,0xba60da90b2b1133c5084,0x10110201100,[.raw 2 0x3dd7f5f 29 0x131020304072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x25216ad7ead81e95448e0,0x1001011210011,[.raw 2 0x1f75df5 24 0x3290127022614210a1f1e1a66190a150a12029813013502]⟩,⟨2,0xe724aac7dc17e0023a34,0x1011210011,[.raw 2 0x3f75df5 29 0x232f1e2d012b3c280220021e021d021a1c1902180a0f46170135020c04]⟩,⟨2,0xca4837ef7b6ed96fd490,0x110100201100,[.raw 2 0x35dff5f 24 0x1350203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x165ae73ee7237c50352b4,0x120100101100,[.raw 2 0x37df75f 10 0x135020133020c020406]⟩,⟨2,0x1625ce19924a205b1dd3c,0x1101001210011,[.raw 2 0x177ddf5 29 0x72b02de230420021e041a02164c134812020e4a0d02ed150131020304]⟩,⟨2,0x1da337822feeadff8f48,0x1001211010011,[.raw 2 0x1f75df5 25 0xa330532052d012b2824021d061806170612080d1915013502]⟩,⟨2,0x9db7dc63505105c0ecac,0x110200101100,[.raw 2 0x35ff75f 25 0x135020a330532052d012b2824021d061806170612080d1915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2839.length) := [(0x3e4a5d916a1081454b380,3,31),(0x8611c02514a734f395cc,3,38),(0x15941b99c7b1c99a71994,3,39),(0xb7c1beeede6c259e97c8,3,41),(0xf80b16ba2601ecb15d44,3,42),(0x13ccb905eacf8b934fd58,10,31),(0xe07ae389659950121b60,12,42),(0x1835a808281437b513b60,13,14),(0x479f9306a7c668ae52818,13,18),(0x20181f492d7f913b67d8,13,26),(0x284f66461c1c6ce357038,13,31),(0x32fc4445ec2a4749d8e40,13,33),(0x5e8af5bc36632a1f3aba,13,43),(0x611fd265a171886a2d884,13,50),(0x1400cfb923da20c2363c0,14,29),(0x2a13d7708daaa20598200,15,15),(0x101ae1e5e266dc466c8f0,15,24),(0x11f1da7144276f5836830,15,33),(0x42a1b6096da9320d34c20,15,53),(0x9371db09275e608270a6,17,43),(0x8d412cf7c2f80aea66938,18,18),(0xfba52743db23bd7f32d0,18,28),(0x119b0ad2d956626166490,18,29),(0x3cffdb840be9748ef8ae0,18,32),(0x1128aec76a5bebcc55112,18,43),(0x106d202e0fc8426efc18,20,47),(0x3519c250d9c8d7428c190,22,23),(0x313fcfd7c589003b347b8,22,24),(0x3cdcf267df167e9c77dd8,22,31),(0x29f621fead3a8aba6f50,22,36),(0x87466bcea01b6f3e7db24,22,47),(0x53abcc90f63047c6e6474,23,51),(0x8052f3e26fef44b4aa8,24,25),(0x23f9d3ba7eeb1037ee2c,24,41),(0x1afae92ec6d5b73b4d500,25,40),(0x35f3619b83b07ad37ad2,25,43),(0x8a4d5e98058ed4c1b650,26,26),(0x5ddcf738f6e01baa4120,26,29),(0x5912093c05e3afbf141a,26,43),(0x100622e2759b50def1490,27,29),(0x1c4ed39b8a76ed3a31f8,27,43),(0x188dbcbbef925dcc39218,29,30),(0x2204af29ee716bfa6a2a0,29,31),(0x15f43e7511954af1e3e4,29,42),(0x6cd7b3ee6ac4d6ed9724,29,44),(0x1447f17bbf71b4ec79bd0,29,46),(0xbda7090e96e4967c4226,30,43),(0x9c85501a8c35f6e4bef8,31,50),(0x2dc26d98d7f978c25dd74,31,52),(0xd6f024b4d98e73c77f00,31,53),(0x1124b3cba8fade2a2d350,32,32),(0x37416582705c99742d844,32,40),(0x89160b8b915f7ed93488,33,33),(0x74d369d7c70b68d0da8,33,38),(0x1dbf7ec9208016030e4f0,33,47),(0x57c7175e3b992481cdc8,34,41),(0x6d734f9ff261fc44838,36,39),(0x381fdd454958c4a73b0,38,43),(0x7f9e0c9edce9fc484324,38,51),(0x7e2a98fe57986f66b148,38,52),(0xf9c1abd923e5194e1c50,38,53),(0xa3ae947e3d72b18125a,39,43),(0x86df12d45431e602b5ac,39,50),(0x496ce554424b05f94e26,39,51),(0x2ca04ebfbfda33b6c12a,40,41),(0x26e23e1e72e7a000b2b,41,43),(0x4e1c478bae599c08f214,41,50),(0x29773681d642a546454,42,43),(0x10b8a2b0e713ecefffc,42,51),(0x5d1f076165435383fc8,42,53),(0x164be34e066d5b7a1310,43,45),(0x29ebdd371d705c79e4e93,43,47),(0x895aeb3223886aa598220,49,49),(0x69ce60d21abf37de7fe9e,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2839 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2839

namespace W113Vega13.C04.N2840
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2840
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2840.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xa29984ceb10dc4b8f2,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x3ebd19b4019b78e7c,0x110020000111,[.raw 2 0x35fffd5 27 0x12f02053505300a2d05280a2402200219041802120a0c0a030f17]⟩,⟨2,0x128500230d980553d12,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0x7a91f150584072c496,0x110010200110,[.raw 2 0x35f7fd7 33 0x37315f2f7d2d052b3c2401aa236e220a200a1916120a101c0f01dc190128020c04]⟩,⟨2,0xa0560fdc585831af4,0x10120100100,[.raw 2 0x3ddf7df 26 0x131025f352d2f322d022b021f021a2812140f020d01be036415]⟩,⟨2,0x3a83e5535861a4c74c,0x10210100100,[.raw 2 0x3df77df 32 0x131021935142f142d022b2824021f141d0a181e120210020d5a0c018c034b1b]⟩,⟨2,0xa6bd9c9e4eac749bfa,0x10210101100,[.raw 2 0x3df775f 29 0x13102030405350532052f0a2d012b1e24061d04180e12040d140c1e17]⟩,⟨2,0x59b9eb4d39bec7d690,0x10110200100,[.raw 2 0x3dd7fdf 23 0x13102032b4623041d061c0a1922120a10140d78035513]⟩,⟨2,0x989084bc32bc6d08e,0x1101021010011,[.raw 2 0x177ddf5 27 0x55352d2f2d2d022b021f021902182612120f040d5f150131020304]⟩,⟨2,0x74bcce82b0a9f29e0,0x1001021010011,[.raw 2 0x1f7ddf5 21 0x135020a310a2f052d022002180412021014030f11]⟩,⟨2,0x5130bcf1da61fb0f1a,0x1101021011011,[.raw 2 0x177dd75 26 0x5f352d2f322d022b021f021a2812140f020d01be036415013102]⟩,⟨2,0x2aa92c5ea61f33c5ec,0x1101201011011,[.raw 2 0x177dd75 32 0x1935142f142d022b2824021f141d0a181e120210020d5a0c018c034b1b013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2840.length) := [(0x4a9c398c1bf35299a8,3,38),(0x12d5a98c76ced5e130,3,39),(0x26975886cff2f727e0,3,41),(0x2b386552faefc423ff8,10,24),(0x3fde45055ad4afad114,10,31),(0x5d659634da73d8ef6,10,39),(0x2c0cd5efcecad73595c,12,18),(0x20029a45bf92edc09a8,12,27),(0xaa13f397daf8d77b58,12,31),(0x177961ccb0a24ef41e,12,39),(0x31b0e12d91cc525608,13,32),(0x15f53cb2d93c32496,13,43),(0x429af57f8e26f9eb40,13,47),(0x30408cb6f99c62a9f86,13,50),(0x47013ff972ae93e138,13,52),(0x93df5f8576b00da5f0,14,29),(0x1682e6535bb75edb58,14,43),(0x32fab5ed63793b2222,14,47),(0x14175b2a9db9e151150,15,32),(0x2ce9fb9f1f56869530,15,40),(0x1e3b4c92ebb0316346,15,43),(0x18e36a1c53e13d1bcc0,15,50),(0x5a1e078e5f1babde06,15,52),(0x10663c9ad29ccdb1b5e,16,40),(0x280a39109c51eaa6640,17,35),(0xf2b1caca810abb312,17,43),(0x88c6ce97828e6c90b4,18,18),(0x105e9cb04667a30fb88,18,29),(0xe64676f7a3c43f43d8,18,32),(0x38273766768b098db14,18,34),(0x18745eca362633d4ec8,18,35),(0x70cd4bad6bae82bee,18,43),(0xe36f6d6a1067006f2,19,43),(0xd62c7c145acd01cdc0,21,36),(0x5bd0b4584ee676c7b2,21,47),(0x18769e385157813fd9c,22,36),(0x35b9eda1c40aaf7cbd0,22,47),(0x5afbaa8a9ec32b0050,23,48),(0x21b3fc8b3327e21f5e6,23,51),(0x16bb26e553df223fc40,23,53),(0xadf0d27e237884af7c,24,32),(0x2dbc7a7f9e31274a5a8,24,35),(0x5e81d25195e5422352,24,40),(0x2f3e08a9b1728a86e2a,24,48),(0x16a3c67216000ac8222,24,50),(0x118162e45979111880e,24,51),(0x2b60f9369971332ccdc,25,35),(0x13272eadcf01a22a2e,25,53),(0xd7c9c2b47687d8e16,26,43),(0x17c55e13e07a9ddb618,26,53),(0x2e1d28a8aee36cc538,27,35),(0x7720644bed699045e,27,43),(0x1bce1377e92caefee,28,43),(0x761ef3a21e6206d546,28,45),(0x709189ed4fa22ad878,29,29),(0x31fd2e98ee35a55108,29,32),(0x4b493f19673efb864,29,39),(0x1572bc6af0c93dd740,29,43),(0x7266d59ae4327b16e0,30,51),(0x29cf4b7de847afc62e0,31,35),(0x54c348321ab0ac477c,31,36),(0x2306d6d6b0c6c332c0,31,51),(0x5a6061e7c8d3546ca8,32,33),(0x3649a513fc10ac750d4,32,45),(0x50b3f0c733658917212,32,47),(0x266e80780f51e127d38,32,53),(0x431ffc5c4e7dd552a,33,38),(0x9177fd4033aeccfc8,33,45),(0x1d2f07ee295a6ee6c6,35,39),(0x4b0590e6bd1fea329bc,35,45),(0xedf690131ce88c31a,36,39),(0x3fa493c3b2f87f432,39,43),(0x1344149e317f207f654,40,45),(0x6ef090214e79d91,41,43),(0x5f6cab0320df58191e,43,47),(0x5b15584f0e450a1aa0c,45,50),(0x146a54492067b901c13,45,51),(0x16ce437aae7e7af7f9f,47,47),(0x1c3024027501ecd6df5,49,49),(0x3b5c9536d4323c56f62,49,51)]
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
theorem conclusion : AffineWireTree.Solves t2840 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2840

namespace W113Vega13.C04.N2841
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2841
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2841.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x6a2c3f0272afaad73061ec,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x106c18c50dd67d9d35a5e18,0x210010000111,[.raw 2 0x3df7fd5 19 0x12f020a34052d021d02180216021202110f0f]⟩,⟨2,0x3879ca8e752e154943ce36,0x11010200110,[.raw 2 0x3d77fd7 35 0x2933102932d0c2b022603c2233222641d0a1c0a1a0a195a186e1604a6190134020004]⟩,⟨2,0x9b7d12b9aa8f6e70267da4,0x1011010200110,[.raw 2 0x1d77fd7 39 0x1af3201963101962d072b022604d82332223c1d0a193218461404d80c03f4190134012f012806]⟩,⟨2,0x691ef7b8d1f2fd93a352a8,0x11011000021,[.raw 2 0x3d75ffd 29 0x1330241340f2f042b1e22141d0e1a06180e120e100e0f1e0c1e036419]⟩,⟨2,0x30fe8ebac299474040f626,0x10210101100,[.raw 2 0x3df775f 29 0x13102030405340a330a2f052d012b1424061d06180c12040d1e0c1917]⟩,⟨2,0x984a031a60f078cdd9302c,0x110010000121,[.raw 2 0x35f7fdd 23 0x12f022d341433012b0528081d081808160214020d1913]⟩,⟨2,0x1a7373fecf2cc5813b73e0,0x100120111100,[.raw 2 0x37df55f 29 0x4634692f1e2d012b3c280220021e021d021a1e180a0f46170133020c04]⟩,⟨2,0x4876597ec649de5ea4127e,0x1101021010011,[.raw 2 0x177ddf5 25 0xf340a33142f052d012b0618041708120a0d19130131020304]⟩,⟨2,0x3e47cf1a6b3feecc9aa918,0x1011010000211,[.raw 2 0x1d77ff5 25 0x132022d340a33282f0a2e052d012b1e280a200a1808113715]⟩,⟨2,0x62ca5b0ff22e9ea54b4914,0x1100102111100,[.raw 2 0x17df55f 25 0x28340f2f022b102006180a170a12040f0a0e1e0c4115013302]⟩,⟨2,0x479dee37d2ccee44d9dc3e,0x10110200100,[.raw 2 0x3dd7fdf 31 0x131024b34192f192d042b0a23021d121c0a1a0a1914162012140d3c03691b]⟩,⟨2,0x37b7f1387999d933285db4,0x110010200110,[.raw 2 0x35f7fd7 38 0x48d34048d3109fb2f07b62d332b0d290d260da4230da42201821e01aa0f13f6170128020c04]⟩,⟨2,0x1046d910599896d1e60fa6,0x100102111100,[.raw 2 0x37df55f 27 0x2d340a33282f0a2e052d012b1e280a200a18081137150133020c04]⟩,⟨2,0x7c86727bbcb49e364114a,0x1110012000110,[.raw 2 0x15f7fd7 17 0x19341933192f012b0126320c190d012802]⟩,⟨2,0xf9c8803327d87edca6f3c,0x1001102111100,[.raw 2 0x1f5f55f 17 0x12b19280126320c190901340133012f06]⟩,⟨2,0x281744efd7770ff03ddd4a,0x11011001021,[.raw 2 0x3d75f7d 31 0x13302030428341431142f032b2822081d081806130812060f080d280c3719]⟩,⟨2,0x2a5d6d24b4cce5758f5944,0x101201010011,[.raw 2 0x377ddf5 23 0xf340a33142f052d012b0a1d0618041708121913013002]⟩,⟨2,0x2433f7c5db2704e8bd29fa,0x1101201010011,[.raw 2 0x177ddf5 29 0x5340a330a2f052d012b1424061d06180c12040d1e0c19170131020304]⟩,⟨2,0x4ff254cc9d7cf3f0d7430,0x101201011011,[.raw 2 0x377dd75 27 0xf340a33142f052d012b0a1d061804170812320319150131020c04]⟩,⟨2,0x57f24797539c637c080a5e,0x1101021011011,[.raw 2 0x177dd75 25 0xf340a33142f052d012b0618041708120a0d32031915013102]⟩,⟨2,0xaafc1c49d8cd27df8c55e,0x100101211100,[.raw 2 0x37ddd5f 29 0x2d340a33282f0a2e052d012b1e280a200a180811371501330222020c06]⟩,⟨2,0x42dd7c154dc3911b9aa122,0x100100110120,[.raw 2 0x37df5df 35 0x28340a31232f052d022b1e2202200a1d041c04190c1802130212281b0133020c020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2841.length) := [(0x3cdca37b759f4d194d88a8,4,41),(0x42a5894fda6e522a50bb2c,4,42),(0x9f3bd161ae6f9c62628060,13,13),(0x45f3fb897647e1247e4050,13,26),(0x1e9988fdf9e664ea9b39dc,13,43),(0xd5ef65aa6cf1586a8e0a0,14,43),(0xa456ca6e918d3d68c7a328,15,15),(0x28f3b448643ce91cbcd300,15,26),(0x40b7096d2925904061d770,15,32),(0xca72e158ab3a736e7f1c70,15,33),(0x163601d5e4475950355aec,15,43),(0xb6041c7602cc346bd1180,16,26),(0x37e7a3d16afa3a9943e52,16,43),(0x2c54e803e1fbec67bb8d0f,17,43),(0x46735245e4f87ee620a88e0,17,52),(0x171f0afe6d1b8ef4406652c,18,18),(0x6aa5fdc998b5b89aa6a828,18,24),(0x4431ad8905c37fe1c75124,18,26),(0xe54c98fb977868501384d8,18,29),(0xfc21f4380dbcc89e2750,18,43),(0x1b2fcc83b03682def7db6c,19,26),(0x24d87ea1e6f857a654673b,19,43),(0x49912c236cb0c9787ef28c,20,24),(0xf7db8103447c151cc098a2,20,49),(0x449f67e7b6c2c77ba7d0ec,21,24),(0x4c292874390f15cad84ef8,21,36),(0xa263081a2a633c39222a60,22,24),(0x482f6fc9dba46064fae394,22,31),(0x148a9a52bd1ecb423d127ac,22,36),(0x83d52a4f45f0291a5802c2,22,52),(0xd38e7ccd5c228dafed194,23,49),(0x2abc51d7eed96d0acd4010,24,28),(0x5b1ace561b667db00ac90,25,29),(0xfb49a02741fd8e3153b52c,25,50),(0x306dfebd508fd4e5cdeca0,26,26),(0x16e9cb9e7cbfdb5fbe8e4,26,43),(0xa361407b05eac3072368a8,27,29),(0xe84833e1e2a62d9a175b,27,43),(0x1629f86bbfddef96d92f8e,27,51),(0x15ea6b0f28c2ce995f714d,28,43),(0x248bfc49724ac86373eca84,28,45),(0x8302eb20ea55083ca86b6c,28,47),(0x2908930fd001d64b366d080,28,52),(0x319df0e4babaa13182c0e8,30,33),(0x9c9b904dadc4a13a4fa1,30,43),(0x2959f9d90d53542e3657c,31,32),(0x8469ef86b951a23911b188,31,35),(0x4a552e962605a11622029,33,43),(0xcc223f2102425ae7c89d1e,33,45),(0x12a03650bac35191a91a704,33,47),(0x79db73ed281822de26e4c,34,41),(0x4112098afe2aa028072938,34,42),(0xf201be5e75a9c8e7929d3,38,40),(0x28727a868a07ef9c02e40,38,49),(0x11a83eb4e2d9cc3670ce5e,38,51),(0x2558c0486fc50deca86dbb,38,52),(0xdb04a39451f782b790b5,39,40),(0x5e82dfbea05a7031d80d4,39,43),(0x1bc79ba05291456333d73a,39,47),(0x50c0c1cb6f664c190e8bf,39,49),(0x54ba74e96de6f0d7fd0171,39,50),(0x165df7a3a0a005e487dd2e,39,51),(0x4c3152ffc502de8c26d4ca,40,41),(0xfacc8985ce30d5e356e4d,41,47),(0x3061c293571dd4cbdbad15,41,50),(0x18feb709efac03667c0f23,42,47),(0x29a89ecc564239a1a85cb3,42,51),(0x5de2fed20b935be9f3d347,42,52),(0x251e2ee4e089b3aa980643e,49,49)]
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
theorem conclusion : AffineWireTree.Solves t2841 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2841

namespace W113Vega13.C04.N2842
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2842
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2842.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x175e5e46782873083648,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0x126b25afb0d9dffe117e,0x1110210000110,[.raw 2 0x15f7fd7 12 0x1330132012d022408012802]⟩,⟨2,0x145d7b2874a7ddc0a0ee,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012c02]⟩,⟨2,0x1040672cef42f8d3d948,0x1100100211100,[.raw 2 0x17dfd5f 14 0x133020132012d0128022402230a]⟩,⟨2,0x496f3ede891455fdc3c,0x110010000211,[.raw 2 0x35f7ff5 13 0x12f02012b19280126320c1909]⟩,⟨2,0x155b142d594f7b1aa100,0x210010000111,[.raw 2 0x3df7fd5 12 0x12f020133012d0128020c08]⟩,⟨2,0x7bb8728c120e619c374,0x1110010200110,[.raw 2 0x15f7fd7 35 0x3f43303f43103db2f03db2d142b012a09290bdc2301d210780d0eec0c0bdc17012802]⟩,⟨2,0x10bf440af2dad2fdf458,0x1012010000111,[.raw 2 0x1df7fd5 10 0x132020133012d012806]⟩,⟨2,0x20cc5206a8e72a3ebf16,0x10110201100,[.raw 2 0x3dd7f5f 29 0x131020304072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0xf265d408e9530956736,0x10110200100,[.raw 2 0x3dd7fdf 23 0x13102032b4623041d061c0a1922120a10140d78035513]⟩,⟨2,0x3eca377af59d7802cda,0x11011200011,[.raw 2 0x3d75ff5 14 0x132012d0128022402230a013302]⟩,⟨2,0x56d74b28fe6659e6c16,0x1101001210011,[.raw 2 0x177ddf5 29 0x72b02de230420021e041a02164c134812020e4a0d02ed150131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2842.length) := [(0x91b5669f7dbe970a1380,3,26),(0x5c234005cd6cbb2eecd4,3,27),(0x5689373d287003fc24e4,3,33),(0xb4c3603e7f424d45bf2,3,38),(0xdb4958ccbabc72f0738,3,41),(0x3c49bf91d5a9e7f742a,3,42),(0x429c33202d8bd2408ab8,4,22),(0x3a52294eb42dec23a6f4,10,15),(0xca2b6d38335652ef92ec,10,23),(0xa1046f577e3daad6b12c,10,24),(0x9ae44e70ef753a329000,10,31),(0x9e5659d6b3e459fa730c,12,15),(0x254097b2db4fba27f5c,12,24),(0x5771ed42e2233a165c04,12,25),(0xaf6ddd6ced5abac9e4,12,38),(0x37b3fb5a665bc56cc,12,41),(0x15e535b4177dc5ed1a04,13,13),(0x12b75c6c58534f446dc,13,23),(0xa619658a3798c72494,13,26),(0xcd749096d119b203258,13,31),(0x56ffb20fa147f4f5e26,13,43),(0x4fa59f6b892b51d0faba,13,47),(0xa921ae7bc53eeec508e,13,50),(0x4161e51b97d08d7b252,14,43),(0xa99f524c69aa6c197a4,14,45),(0x41a111393b2e97d11220,15,35),(0x5cc6468891b406b26a,15,43),(0xb82d230506d60067ddc,16,35),(0x567abde8cbc95b24c68,16,43),(0x448749382141e15c8de,17,43),(0x45bf8cdd0f3ac28c5fe8,18,18),(0x4ab64ecff941bba0870,18,43),(0x40bb8527741b9ff9b55a,18,45),(0x9c5cd14519355b2e6a8,18,51),(0x2fd67f88e06af7daca0,19,43),(0xaab74c0bad24a7eb900,20,50),(0xe5054163c92a64a7160,22,33),(0xa7e12712a74ba7633be,22,47),(0x1478fc39be74e2f16cb4,22,49),(0x850035179c58d8d402c,23,25),(0x2d1573584a34e4d9974,24,29),(0x72c9f37ac1aa6a1418d4,24,35),(0x333af7151cc214d336d8,24,45),(0xd93c8e91c8a4786284c,24,50),(0x12e6fa13f02614b1c9d4,25,25),(0xd791db17c42f2587b16,25,50),(0x48c922b8bb075f528fb4,26,36),(0x106c0e2b5f91d4b0560,26,43),(0x197c9811c795fed87ee,27,43),(0x16e815b76798de975d9c,28,29),(0x38b4a9758b870a442c70,28,47),(0x13e2d01de77087907dc4,29,29),(0x71c1b22e18f41d76b7c,29,31),(0x642b647bbd5f2cdab34,29,40),(0x2e9fae212b4cc3ab987e,29,49),(0x3752ba6dac18a92fa6f0,29,51),(0x1bf6b491e1113ba6d8,30,43),(0x3db1309a7e49e353009c,31,35),(0x82610321449bf92e26,31,43),(0xf275023212a6cfd9db2,31,50),(0x57eb3e6534c545cbf6f8,32,36),(0x64ac97a14aaaeaa43588,32,45),(0x1e198aa363e167d5b04e,32,48),(0x2fe847631dcc3b2632b0,32,49),(0x572a01788cbdf0e5b4c,33,33),(0xb028d3f9cbfb3a47fec,33,36),(0x429db7d790df8bebbfc0,33,45),(0x7f4814ec797738cda68,33,47),(0x3e490623e44e96595356,33,48),(0x709c89b59597fcd3d44,33,49),(0x1119500b914278377be4,34,51),(0x3ecee9d7ed3c45ea7de,35,39),(0x6d8b9f93326602dd92,38,50),(0x4cc5a7ff479214fc619,43,47),(0xedfc0c1759485cb03dab,45,50),(0x1c22ee9c6f7d19641aac,47,47),(0x122171ddc1d0537ad858a,48,50),(0x34c554b33797da41ca11,49,49),(0x699482ffc916e8921a1e,49,50),(0x8e13d82b1ea45cd280b5,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2842 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2842

namespace W113Vega13.C04.N2845
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2845
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2845.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xcf155ae55a7f02cbbdde,0x1000210101100,[.raw 2 0x1ff775f 24 0x133020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0xceb1c346d4788b6e638e,0x1000120101100,[.raw 2 0x1fdf75f 19 0x13302052f052d0221021c02190218020d0a0f]⟩,⟨2,0xa446ea6fc674b1555988,0x1011010200110,[.raw 2 0x1d77fd7 34 0x1963101962d072b022601fa2332223c1d0a193218461604d80c02c5170132020004]⟩,⟨2,0x33805c6a9ea623335cd8,0x210010000111,[.raw 2 0x3df7fd5 21 0x12f0205340a32052d021d021404120211140c1411]⟩,⟨2,0x3a49dba11383a6d46ef6,0x110020000111,[.raw 2 0x35fffd5 27 0x12f0219321930192d012b01260a1d0a190a181417320c32034b17]⟩,⟨2,0x18ed4b1a5e0167c5ae4a,0x10210100100,[.raw 2 0x3df77df 30 0x131026e33052b0221021f2e1d02180217021434120210320d01e6037d19]⟩,⟨2,0xc31f8824c3d08759046,0x11010200111,[.raw 2 0x3d77fd5 34 0x7d3401fa3101af2f7d2c0c2b022a321d5a1c4619141878161e1203db190132020c04]⟩,⟨2,0x52a9d1c787a78a4e49a0,0x1011010200111,[.raw 2 0x1d77fd5 27 0x3231052f022b021d02181816041502131412020f140d4117013202]⟩,⟨2,0x10bb7d7d9421ff7da074,0x1211010000111,[.raw 2 0x1d77fd5 10 0x12f020c020906013202]⟩,⟨2,0x388f6c7df3da07481962,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404012c02]⟩,⟨2,0xf0d51111c87753216f2,0x211010000111,[.raw 2 0x3d77fd5 10 0x12f0209040132020c04]⟩,⟨2,0x36d3936e18e17f31bbf6,0x110210000110,[.raw 2 0x35f7fd7 35 0x9c93304f12f04f12d1a2b01290a1f03f41d0a1b0a180a1002840f0a94170128020c04]⟩,⟨2,0xceb9baa5515dd2a0dba,0x1121111000,[.raw 2 0x3f5d57f 25 0x53205310a2d052802210219041802170a030f13012f020c04]⟩,⟨2,0x334599dcb8cc90c0f95e,0x111021010011,[.raw 2 0x357ddf5 19 0x52f052d0221021c02190218020d0a0f013302]⟩,⟨2,0x43640220a9414122bcb2,0x100101211000,[.raw 2 0x37ddd7f 27 0x132023231052f022b021d02181816041502131412020f140d4117]⟩,⟨2,0x19ab3fd0921747cf6dfc,0x1101201010011,[.raw 2 0x177ddf5 31 0x1af33072b0421021f461d0418021406134812020e4a0d01be170131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2845.length) := [(0xb78e81685d98143854c,0,25),(0xf39e052d2ef76046e984,3,14),(0x20345b34f6ca94c047270,3,26),(0x28b81b76da7adcdad5938,3,27),(0xb4bca26b8f42ff149460,3,38),(0x8403c076ba6d98322c4,3,42),(0x2c6a5dc79eefce449510c,10,13),(0xbcf88c4990f7efa11e0,10,38),(0x137b57ce2d0036f2bcac4,12,14),(0x861fb59b37d7cd91c430,12,15),(0x1ca2be7de64b0c056b56,12,38),(0x59bde02eef82931eca68,12,43),(0xba452c9f23f497322488,13,14),(0x5cb23a551d2dfabcb5f4,13,22),(0x730bb66406b59c42b9a8,13,32),(0x14d51e5ff4f806b8cd78,13,33),(0x346fcc10cdbc27e60afa0,13,35),(0x33ec6ec10d9995aa816,13,43),(0x16f5b29ca277dc63f554,13,47),(0x9a57f567913579fabfc4,14,25),(0x84c7822342ff3f7cd954,14,35),(0x28207b466733ad529b3f8,14,50),(0xa23326fab05048ee9fb8,15,47),(0xb191ca1b61a18d6b55d0,15,51),(0xbc0f0dbe628f96b68102,15,52),(0x7e9f1901f80de73d1398,16,22),(0x7e6a6735dd6ee847b41c,16,47),(0xd71d2f72186693fa4814,18,18),(0xc026366845b0a44d34e,18,43),(0x18a19e501be5d1d151700,18,50),(0x17412de0e0f1dde625730,18,51),(0x96a22196ca7bfa24a40,19,43),(0x18097c294ed0c6d92216,20,43),(0x834e44520659f393439a,21,47),(0x840fd386a98f14741d60,21,51),(0xcc23964575df63d8b04c,22,22),(0x180ebf5e4fefb0e12114,22,25),(0x6f7681da8f367df5fa20,22,29),(0xd0669e852364eb195d24,22,36),(0x5c25edd0bcf66475bfea,22,47),(0xdb5bcda7b1c812cf54c,23,35),(0x51b4977af35ecfbfff6,23,43),(0x2f88b3240cf024ecd1630,23,48),(0xac32a207a2bd347f66c,23,49),(0x108c603413d0e86d9601c,24,35),(0x116384f8af4e7d9e796ec,25,40),(0x57cdf556e75af82cea,25,43),(0x4f7c44f0714d839237b6,25,47),(0x25ccfd5e9f78b9d04bc8a,25,52),(0x73e1e3bf605517d085b6,26,48),(0x499a3c3dbab4fa4e4f04,27,35),(0x863d906c18889478a258,28,29),(0x1624642b1e9c0a0f4aa68,28,50),(0x21271cdd9183d70935a4c,29,40),(0x74914c7ce47a9d8c750,29,43),(0x6d57412a4968a2e64b94,32,32),(0x3288220a1ba954b600184,32,36),(0x72129434b1257e8c815e,32,49),(0x285dda2b7ed5ec90d374,32,51),(0x174318f5c39a349543860,33,35),(0x1c74710ea2d08372bad0,33,43),(0xfbe83bcd194bcf0d22cc,33,47),(0x10992fe1636a47122815e,33,48),(0x89fb413ba915ace6868e,33,52),(0x23b007c7ca7f1cf81714,35,38),(0x41357386c148b6f3b02be,36,52),(0x2b1b4e2b7c9f86168ce,38,43),(0x189efdfa037c1c572b5,39,43),(0x2222803d6ea2f56c340b,39,49),(0x1b5ebea37b8e9d02d6e,41,43),(0x5d15e9e49cebf8204eb,42,51),(0xd4f572a0cccc30bfa75,43,50),(0xecdb29ca71be623cfac4,46,46),(0x23860e19009b1ba90790a,49,49),(0x5c62842751c44ebe8952,49,50),(0x347ed5f0d854b3c1a7186,50,52)]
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
theorem conclusion : AffineWireTree.Solves t2845 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2845

namespace W113Vega13.C04.N2846
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2846
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2846.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4ea5b0b4779beea338,0x1000210101100,[.raw 2 0x1ff775f 24 0x133020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0xaa2f3356d9d712ce50,0x1000120101100,[.raw 2 0x1fdf75f 19 0x13302052f052d0221021c02190218020d0a0f]⟩,⟨2,0xeab4274063ed4ceea8,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0x833cb7e2e2a9ce68f0,0x210010000111,[.raw 2 0x3df7fd5 25 0x12f020f320a2d0a23041d0418021406120411280c0a032315]⟩,⟨2,0x397bba39ab1e2c98f0,0x1110010200110,[.raw 2 0x15f7fd7 38 0x7d347d33323101fa2f02ac2d122b03294b2505ee2301fa22141301960f08cc0c05ee1b012802]⟩,⟨2,0x155d4f14e2bd2c563e0,0x1011010200110,[.raw 2 0x1d77fd7 34 0x1963101962d072b022601fa2332223c1d0a193218461604d80c02c5170132020004]⟩,⟨2,0x1c7f3731606f6205830,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133020404012c02]⟩,⟨2,0x265f4af149524f1a98,0x110210000110,[.raw 2 0x35f7fd7 35 0x9c93404f12f04f12d1a2b01290a1f0a1d0a1b03f4180a1002840f0a94170128020c04]⟩,⟨2,0xc8957001e163c1a8f8,0x1110210000110,[.raw 2 0x15f7fd7 26 0x64342d2f2d2d022b28180210140f020e020d01b40c6415012802]⟩,⟨2,0x3dfeab1469467208c0,0x1210111100,[.raw 2 0x3f7755f 35 0x2d322d315a2f5a2d022b55281220141f121d161c241a021901821802931b0134020c04]⟩,⟨2,0x3c43bde30745afbf28,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013402]⟩,⟨2,0xa9edd6c8e6a77ec7f8,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013302]⟩,⟨2,0x10dc5a85e218dd4b2a8,0x111021010011,[.raw 2 0x357ddf5 19 0x52f052d0221021c02190218020d0a0f013302]⟩,⟨2,0x70bd648870eaa711d0,0x1011010200111,[.raw 2 0x1d77fd5 27 0x3231052f022b021d02181816041502131412020f140d4117013202]⟩,⟨2,0x5766028b690c6655d8,0x1211010000111,[.raw 2 0x1d77fd5 10 0x12f020c020906013202]⟩,⟨2,0x3cb9493afda3648ac8,0x11010200111,[.raw 2 0x3d77fd5 31 0x1431142f052d012b021d0a1c081904180a160212020e0a0928190132020c04]⟩,⟨2,0x1c424d300edfadc680,0x110201010011,[.raw 2 0x35fddf5 10 0x1340204040133020904]⟩,⟨2,0x4eaecc172b9acd92a8,0x1101201010011,[.raw 2 0x177ddf5 29 0x1af34072b0421021f4a18021406134812020e4a0d01be150131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2846.length) := [(0x5d4e17ec4be098aab30,3,14),(0x4008c14d57dff45e0a0,3,21),(0x8a354de30d71d337c88,3,22),(0x10fc7759f3988ecbb30,3,27),(0x1240cfd7c8c7957e9a8,3,38),(0x2b2279f2e4829500f8,3,42),(0x47b2a392b3596bf43a0,10,30),(0x1ea35c636f2d1617f50,10,31),(0x4e4e30c88b8509eb78,10,41),(0xbfbd95db42973273870,12,15),(0x566f7a44f765200b6b0,12,26),(0x2297aabf5be26f9c7d0,12,33),(0x7f0863fc82adc975b2,12,43),(0x9d35ee4682b7299680,13,13),(0x1a9c1f17eda8b2c3240,13,14),(0x1b7cb4998d01bafad0,13,22),(0x46304eb2682f4e202d0,13,35),(0x17db1d369ece278766,13,43),(0x2193bed3c22e5bc1370,14,25),(0x5c6356c397612ffdf50,14,35),(0x31b3a406d97a58cf00,14,43),(0x2b6f9f7d3d00bed13e0,14,45),(0x36563651f7803268330,14,51),(0x6b201bffbb82f74df58,14,52),(0x1ef5bc6d474ec39c08,15,43),(0x17ffe687cf1b2808dc0,15,47),(0x27d319da6c14eb2ea8,16,43),(0x41269118a3894c9710,16,47),(0x7064a0e07b33df8d6,17,43),(0x16698519f4380d851d0,18,18),(0x49a37d54d7740e71fc0,18,35),(0x134058a2fef51d8950,18,43),(0x4f0d3ccec5735eb938,18,50),(0xf6dd38117ac2e2770,19,43),(0x8b0f8016d0d7302058,20,22),(0x41269118a3894c9710,20,40),(0x12503b6015a45ff4a6,20,43),(0xa1ba56753da4ee2820,21,47),(0xedb9775d63cb810a0,22,22),(0x26808ca4ed2cba4a838,22,25),(0x85848774d45ac4df80,22,31),(0x27de82c3e98f1e17104,22,45),(0x5a382346874e17a137c,22,47),(0x14762088e518a16c23c,22,48),(0x2144aaccc96443efc9c,22,52),(0x163ef8f1fffddfb3890,24,25),(0x25a85b5d64220c09290,24,40),(0x74416aad3a9a08240,24,43),(0xba4370b84eb4086e28,24,48),(0x813a7861656cc03a48,24,52),(0x10387ec40a27ffab510,25,32),(0x1b1b49ba5725a51bd58,28,50),(0x2d87515e3b9f5c906a0,28,52),(0x34df953ca19d0c59660,29,35),(0x260d9cfc7591b448160,29,40),(0x1a357c0443edb393aa,29,43),(0xd8b3b13d2eae5381f0,32,32),(0x293bd694b877fc11920,32,46),(0x347aaac6553bb303048,32,47),(0x1427bd34d144634ae60,32,50),(0x35ee8c52d8279d2e40,33,33),(0x2a20060dffca4911870,33,47),(0x2004ace3d464291b5f0,33,51),(0x2747697982c55ac5c8,35,38),(0x2ae899fc23c830c650,35,42),(0x437adc8c57e6a8fb64,38,51),(0x58d29110c0605ed11,39,43),(0x30f149a442dd58aca7,43,52),(0x1fc75a79c8d87dc46d8,45,49),(0xb67932ab77c081e7a0,46,47),(0x4087f33a22d06419f58,48,48),(0xf2f6f56d2977342b94,48,49),(0x3b26f9c917fa165d4ec,49,49),(0x59393425c5ae9f56b08,49,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2846 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2846

namespace W113Vega13.C04.N2848
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2848.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x73ec6a7c254689f,0x210010000111,[.raw 2 0x3df7fd5 21 0x12f0205330a32052d0218021404120211140c1411]⟩,⟨2,0xe5dedd0df37cdf0,0x110020000111,[.raw 2 0x35fffd5 19 0x12f020534052d02200219021804170a0c0a0f]⟩,⟨2,0x136e927302447f0d,0x1210010000111,[.raw 2 0x1df7fd5 35 0x12f020c0406a03205d52d1b2b0227141d02ac1c0a1b1e1a02a21802981214110c8e17]⟩,⟨2,0x3b68c943e242cf96,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0x217e651f65b4a1de,0x110210000110,[.raw 2 0x35f7fd7 33 0x37342831412f372d012b7824021d1818061306120411020e0e0d781b0128020c04]⟩,⟨2,0x8412ed1f721c820,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x98ff0cc47abe274,0x1110210000110,[.raw 2 0x15f7fd7 32 0x2d3423312d2f282d012b5a241218041308120211020e0e0d01aa0c5a1b012802]⟩,⟨2,0x1281bac7cf6f0ac8,0x1110010200110,[.raw 2 0x15f7fd7 40 0x3a93203a93108e52f06a02d3a2b0d2902c52510e62306d22201821002980f24dc0c148f19012802]⟩,⟨2,0xe2883caeb7974a1,0x211010000111,[.raw 2 0x3d77fd5 10 0x12f0209040132020c04]⟩,⟨2,0x10bb16c0bc4e3d0b,0x1211010000111,[.raw 2 0x1d77fd5 10 0x12f020c020906013202]⟩,⟨2,0x2b7c8437ea0bc9b4,0x1011010200110,[.raw 2 0x1d77fd7 34 0x1963101962d072b022601fa2332223c1d0a193218461604d80c02c5170132020004]⟩,⟨2,0x18f5fddea5e45ce2,0x1011010200111,[.raw 2 0x1d77fd5 27 0x3231052f022b021d02181816041502131412020f140d4117013202]⟩,⟨2,0x4831cabb39931fdc,0x20110101100,[.raw 2 0x3fd775f 10 0x1310203040133020c04]⟩,⟨2,0xee02ede24b1b12c,0x1101111002,[.raw 2 0x3f5d57f 8 0x12802012f020c04]⟩,⟨2,0x1b064c0dc01df048,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013002]⟩,⟨2,0xbea46ac062e3da0,0x1121001010011,[.raw 2 0x177ddf5 10 0x133020c040131020304]⟩,⟨2,0xc12dd37770e432c,0x1100101211000,[.raw 2 0x17ddd7f 32 0x132020c047d3301fa3101af2f7d2c0c2b022a5a1c4619461878161e1203db17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2848.length) := [(0xb822ae6ee3748e4e,0,50),(0xbb4ca6f47e5c6f1c,3,13),(0x11c24c7561cc0e8e4,3,21),(0xa2f7e1342dc78f98,3,22),(0x8a7c36270953a15c,3,23),(0xdf71be2403030124,3,26),(0x1bb9693a4e061938,3,31),(0x3acd1b9678a3ec56,3,38),(0x133abf74791e7b638,10,13),(0x21b1f0ff68f83157c,10,24),(0x1ab019475beaa03a4,10,31),(0xc2e9bd150250ebd8,12,17),(0xff564752d1cb1760,12,18),(0xac421eec4978d28,12,19),(0x6655b9bc699f8594,13,13),(0x240759a4079bc708,13,14),(0x3579bdd4b2ad03c4,13,33),(0x13db6baeaef9f8d4,13,43),(0xed824eea5341c5f6,13,47),(0x1ac1f2cfd0626d7dc,13,48),(0x88cfad99d35e4390,14,25),(0x4c4c3de466145e6,14,43),(0x1d21ce3b779fb644,14,47),(0x3c5e521553474fdc,14,50),(0x86e42ab6dea98794,14,52),(0xd804499e6c64646,15,43),(0x1d21ce3b779fb644,15,47),(0x49b60f8bd0517b4,15,48),(0x6947beb6c6cfafa,16,43),(0x44c3cd8ac9805ed8,18,35),(0xf0d1418b960a98fa,18,52),(0x2316f8e31c8f8c84,20,49),(0xf9906ad09b480ba,21,49),(0xb592d1d108dbffbc,22,25),(0x296aa83c414b265c,22,36),(0xf6cc0540e463de02,22,47),(0xac7f7b8df7bfb530,22,49),(0x1eb34c30f1913b296,22,52),(0x10794a0c1aa34fa4,23,35),(0x5095483815428b84,23,51),(0x58e858c0b12477a8,24,25),(0x779d65d401a6bbe8,24,35),(0x140c37a4964dc58,24,43),(0x69724c111c9531de,24,51),(0xe0062875e87582e0,25,40),(0x3548cc9a953ba54a,25,48),(0x36a19dbe3a15a0ae,25,49),(0x25505adfcd6d2b8,26,48),(0x7d76f2c4fb1cfe56,29,51),(0x4232861020aef634,30,49),(0x433a96537244276,31,43),(0x8a8b3f4fc3f6f0a0,31,48),(0x13f34d31400589b0,32,32),(0x3611be323610d1dc,32,35),(0x10451ac437a95fcac,32,47),(0x696fe429687e06cc,32,49),(0xb9a569f29ac5832e,32,50),(0x3023e17390561e20,36,43),(0x14f50820b6d2a0e,38,43),(0x64b5dcbbfc9a9f2,38,48),(0x2e281a7a71d7f5d,38,51),(0x25d4987c16be9888,40,45),(0x98cd9dd5496ba8f,40,50),(0x16eebc7dd81ffa9f1,40,52),(0x18334b3483535e8,43,43),(0x15f3f7305935a59f,43,45),(0x84ba402e394097,43,48),(0xac83ebfb35ac61e,43,52),(0x5d6406f3b08b5b4d,45,49),(0x16dee000fb5c5ba71,45,51),(0x944624c56447a61b,48,48),(0x12c464ebea81b1dcb,48,49),(0x90f39a9698f03013,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t2848 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2848

namespace W113Vega13.C04.N2850
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2850
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2850.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xd4e73f0705c167d806e,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0x1558d33ac3552e13c1e0,0x110210000110,[.raw 2 0x35f7fd7 37 0x1c835193201af3101e12f01af2d072b012a01270390245a1d5a183c1203a9190128020c04]⟩,⟨2,0x7284935e6b5b0ce3b96,0x1110020001110,[.raw 2 0x15fff57 25 0x13502053405320531052f0528021d021b0219021802170f15]⟩,⟨2,0xc3675ad02f1d67182e0,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x20b53a747cc84d1964c,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13502012802]⟩,⟨2,0x1c29b0ce5bddc71f494,0x1110010001120,[.raw 2 0x15f7f5f 11 0x13502012b012919281907]⟩,⟨2,0x293e4b947f14c3f4472,0x110020001111,[.raw 2 0x35fff55 39 0x12f02030401963401963201af3101af2d062b01263224461d1419461846170a11058a0c02f71b]⟩,⟨2,0xf10ec6200286c2b9f32,0x210010000111,[.raw 2 0x3df7fd5 21 0x12f0205330a32052d0218021404120211140c1411]⟩,⟨2,0x1460b3c6ef762277881a,0x1011010200110,[.raw 2 0x1d77fd7 34 0x1963101962d072b022601fa2332223c1d0a193218461604d80c02c5170132020004]⟩,⟨2,0x1601fd8cb23d0dc33d6,0x1011010200111,[.raw 2 0x1d77fd5 25 0x5341931012b021d0e1602130812020f020e080d2315013202]⟩,⟨2,0x48808ccd2f7c1c9228,0x211010000111,[.raw 2 0x3d77fd5 10 0x12f0209040132020c04]⟩,⟨2,0xc3785f341f04a600034,0x1211010000111,[.raw 2 0x1d77fd5 10 0x12f020c020906013202]⟩,⟨2,0x1313c5165caf0580cb00,0x20110101100,[.raw 2 0x3fd775f 10 0x1310203040133020c04]⟩,⟨2,0xe9bb2b2cb3c1e4bfae8,0x1020110101100,[.raw 2 0x1fd775f 6 0x13002013302]⟩,⟨2,0x163789141d308c48b74,0x10210100100,[.raw 2 0x3df77df 36 0x1310206d235242b012714210a1f02de1d0a1a0a1802de170a1402fc120a101e0d079d1b]⟩,⟨2,0x513a6f3ee463fe1ba64,0x1010110200100,[.raw 2 0x1dd7fdf 23 0x131020c0437336432322c022b021e161a141616126911]⟩,⟨2,0x2b842461b2c7a6f9ec4,0x1101201011011,[.raw 2 0x177dd75 36 0x6d235242b012714210a1f02de1d0a1a0a1802de170a1402fc120a101e0d079d1b013102]⟩,⟨2,0x87503709952e8e99330,0x1101001211011,[.raw 2 0x177dd75 36 0x6d235242b01270a210a200a1e02de1c141a02de190a1602fc120a101e0d079d1b013102]⟩,⟨2,0x92a06300a188eb3c6c0,0x1001101211001,[.raw 2 0x1f5dd7d 39 0x128020c04048d32048d310ac62f06a02d362b1629162610e62308cc220a1e01d2106e0f158c19]⟩,⟨2,0x8ccd21e4875773beac,0x1100101211001,[.raw 2 0x17ddd7d 35 0x132020c02000619337d317d2d062b012601962332221e1d0a1c0a192818321601fa19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2850.length) := [(0x3236cdfd168409b4bfe,3,42),(0x37a60427456960e5ea8,4,32),(0xc0222bdb93e7ce11970,10,38),(0x178ab579edea414d928,13,43),(0x5bdc20bf9f8f70d7be70,13,51),(0xa26f27a618333c1fb46,13,52),(0x2534e4c144776882b774,14,25),(0x29900a1847b09df2da20,14,36),(0x339c0b829cede569a0aa,14,53),(0xb0488d505809279fbbe,15,48),(0x7bbf8d7d15cfb8bbb28,17,43),(0x453323a5e99db7aee608,18,18),(0x1231ff65e6aa5ffa37c,18,43),(0x21fa84a31ce81a9865d0,21,49),(0x8de136a1dbf2b3715b0,21,53),(0x390dc0aefc35c95c1c8,22,22),(0x1b7cdf21979c4a9e51bc,22,25),(0x133781036a68b648bec8,22,29),(0x14d3f81fdceebbd545f8,22,34),(0xef809f3443947c060c,22,41),(0x7a147c41ac66a025e68,22,45),(0x17b9347c1cf4c844fd94,22,47),(0x6831a880dbd0a381304,22,49),(0x2b3826a68873959e336c,22,50),(0x1151109afe9ac1bf4a6,23,43),(0x8ac1df91403c6918752e,23,52),(0x1e046d6ad3a850837c5c,24,25),(0x73667c11214a3e2ae48,24,33),(0x3961e385d3b7c778d190,24,35),(0x8ab407eb9ebf1f5bb8,24,43),(0xa11c3cfe2f5937bc9630,24,48),(0xa4257b927640dd74bf5a,24,51),(0x3a0b176a517ca1fdf58,24,52),(0x24ca7dd3fb60d9bf5880,25,47),(0x6b01aaa3cf105a0880,26,32),(0x2795fdfdf91a94289b8,26,43),(0x2eb4e7b7e265055f062,26,48),(0x352933063d48a08c318e,26,49),(0xa76da8577a8a23af28b8,26,53),(0x13781030dec93c74b0b6,27,40),(0x735dea5943e8ec04a0,27,43),(0x14174f7c442a61409900,27,51),(0x77d96874fe7768566,29,43),(0x17e117bbd1a5d3db7bdc,29,51),(0x1f060de5dc54b49b5426,30,49),(0x394edb1f6fae46d36bc,31,43),(0x77326a5f898f687413c4,31,48),(0xb3375ca627e8fbb15306,31,51),(0x17b4cef5c545c058ece0,31,53),(0x47b76dfc561a2a6477ca,32,47),(0x576fa92627b8598d1d08,32,50),(0x121429b85443f8190828,32,52),(0x8500204db2352ca2ba0,33,33),(0x764df6524f8d556d94,33,43),(0xca6df295c33ed4a52b6,33,49),(0x3e2f48cbcf5a5dd4becc,33,52),(0x31145b4130f38e55e102,33,53),(0x1b09ac89cc19b10612f,38,40),(0x16e45242bfcb98d825,38,43),(0x2c89a9805b781e165ea,38,49),(0x1eb76d415dffa4b2d4b,38,51),(0x216a1aaf7eb3393433,38,52),(0x4c5f69f69a6e87df871,38,53),(0x9fba5d1e2bb057690,39,43),(0x2cfdfc6131055a41be,39,49),(0x59309d220da445623e6,40,41),(0xed755fbbc791e1098c,41,43),(0x50c9c8a47ba119f4bec,41,49),(0x4e7f6b662447e17a3ae,41,51),(0x71fb6dbe92ec58d5a7c,42,53),(0x37e47b66393589ae349,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2850 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2850

namespace W113Vega13.C04.N2851
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2851.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2173b,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,44192,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,88437,0x110020001111,[.raw 2 0x35fff55 34 0x12f0203041935193419321931322d012b012632240a1d0a1914180a1701960c641b]⟩,⟨2,0x1fed6,0x210010000111,[.raw 2 0x3df7fd5 21 0x12f0205330a32052d0218021404120211140c1411]⟩,⟨2,0x1ba12,0x1011010200110,[.raw 2 0x1d77fd7 40 0x4b3501e13302ac3102ac2d0e2b042601c82301fa22141946186e161e1409b00c058a1b0132020004]⟩,⟨2,0x1e9ea,0x1020110101100,[.raw 2 0x1fd775f 6 0x13002013302]⟩,⟨2,63153,0x11010201110,[.raw 2 0x3d77f57 33 0x1433193219311e2d012b0220021d021a0a1816163203371701350132012f040c08]⟩,⟨2,80394,0x20110100100,[.raw 2 0x3fd77df 10 0x131020133020c020306]⟩,⟨2,17366,0x20110101100,[.raw 2 0x3fd775f 10 0x1310203040133020c04]⟩,⟨2,14050,0x1211010000111,[.raw 2 0x1d77fd5 10 0x12f020c020906013202]⟩,⟨2,38519,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013002]⟩,⟨2,67730,0x1121001010011,[.raw 2 0x177ddf5 10 0x133020c040131020304]⟩,⟨2,10252,0x1121001011011,[.raw 2 0x177dd75 10 0x133020c020306013102]⟩,⟨2,45345,0x1101110200,[.raw 2 0x3f5d5ff 15 0x1935012b01261907012f020c020306]⟩,⟨2,4324,0x1101111200,[.raw 2 0x3f5d57f 13 0x12b192801261907012f020c04]⟩,⟨2,19858,0x1001101110200,[.raw 2 0x1f5d5ff 15 0x1935012b0126320c1909012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2851.length) := [(8137,0,0),(15914,0,1),(15853,0,2),(16313,0,3),(16129,0,4),(16186,0,5),(16132,0,6),(16167,0,7),(16161,0,8),(16192,0,9),(16177,0,10),(16217,0,11),(16188,0,12),(0x21bc8c,0,50),(8241,1,1),(16415,1,2),(15659,1,3),(16205,1,4),(16132,1,5),(16234,1,6),(16149,1,7),(16187,1,8),(16140,1,9),(16125,1,10),(16153,1,11),(16122,1,12),(8125,2,2),(15658,2,3),(15800,2,4),(16440,2,5),(15955,2,6),(15852,2,7),(16250,2,8),(16320,2,9),(16102,2,10),(16548,2,11),(16182,2,12),(8192,3,3),(16243,3,4),(16251,3,5),(16235,3,6),(16240,3,7),(16246,3,8),(16229,3,9),(16244,3,10),(16248,3,11),(16246,3,12),(0x3b4e5,3,21),(0x8eb42,3,37),(62749,3,38),(0x1b9e2f,3,44),(7326,4,4),(17223,4,5),(15079,4,6),(14814,4,7),(16291,4,8),(16617,4,9),(15738,4,10),(17347,4,11),(16068,4,12),(65735,4,43),(7650,5,5),(16840,5,6),(17066,5,7),(15974,5,8),(15711,5,9),(16386,5,10),(15134,5,11),(16105,5,12),(7687,6,6),(15185,6,7),(16217,6,8),(16460,6,9),(15839,6,10),(16957,6,11),(16091,6,12),(20118,6,24),(7512,7,7),(16242,7,8),(16574,7,9),(15795,7,10),(17192,7,11),(16156,7,12),(13870,7,43),(8038,8,8),(15999,8,9),(16166,8,10),(15929,8,11),(16094,8,12),(7977,9,9),(16224,9,10),(15629,9,11),(16091,9,12),(7993,10,10),(16438,10,11),(16110,10,12),(0x71e2c,10,13),(0x83607,10,14),(0x3ab74,10,31),(0x97d25,10,33),(0x3c5cff,10,45),(0x205898,10,47),(7483,11,11),(0x535a74,11,12),(8062,12,12),(0x373b6,12,15),(45161,12,17),(81491,12,33),(0x231ced,12,47),(21451,13,14),(0x72753,13,40),(11055,13,43),(51118,13,51),(0x43c73,13,52),(0x37ab5,14,25),(0x2c409,14,36),(6831,14,43),(0x5487a,14,50),(0x4e50f,14,51),(0x9fbb9,15,48),(25727,16,43),(6836,20,43),(67157,20,49),(0x522ef,21,49),(0x198f5,22,22),(0x1f946,22,25),(0x148cc0,22,36),(42463,22,45),(51070,22,49),(0x258ab,23,49),(0xf5ca5,24,35),(0x945f7,24,36),(1773,24,43),(0x28e84,24,48),(0x11e0ad,24,51),(0x52ad2,24,52),(33178,25,40),(64855,25,49),(13617,27,43),(0x74cbe,29,51),(86430,30,49),(0x59970,32,47),(0xa4354,32,50),(0x13426f,34,40),(0x36748,34,52),(0x83957,34,53),(0xb10e2,35,47),(0x2a49f6,36,53),(3990,38,43),(629,38,48),(0xdd76b,40,45),(0x6fc66,40,49),(1140,41,43),(1479,43,43),(23502,43,45),(0x97a3b,45,47),(0x5d7df,45,49),(0x6aa27,45,52),(67017,46,48),(0x21bb0c,47,47),(0x101707,47,50),(58953,49,49),(94145,50,52),(0xc4414,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(699,![1,-1,10,0,40,-30,28,35,-5,-14,10,-35,0])]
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
theorem conclusion : AffineWireTree.Solves t2851 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2851

namespace W113Vega13.C04.N2855
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2855
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2855.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x58656bf7f5a838c80490,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x6bc8496a09916f1726e4,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0x44407633b834c5ef8338,0x110020000111,[.raw 2 0x35fffd5 23 0x12f020a2d05280a240220021904180217140c0a030f13]⟩,⟨2,0x4cc4281fa36a5fda587a,0x210010000111,[.raw 2 0x3df7fd5 12 0x12f020133012d0128040c08]⟩,⟨2,0x416554b67257e5ede868,0x1200100111100,[.raw 2 0x1fdf55f 8 0x133020c04012c02]⟩,⟨2,0x60b160447517ea57c640,0x200100111100,[.raw 2 0x3fdf55f 8 0x13302012c020c04]⟩,⟨2,0x1fd8622da6cff2a7641c,0x100100211100,[.raw 2 0x37dfd5f 16 0x133020132012d012802240223020c0c]⟩,⟨2,0xe8a182a69b9e6ff0034,0x1110210000110,[.raw 2 0x15f7fd7 14 0x1330132012d0224020c0a012802]⟩,⟨2,0x8ca33c639177543811c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020133020c04]⟩,⟨2,0x73c04973157d93f8090,0x1011011000211,[.raw 2 0x1d75ff5 8 0x132020604013302]⟩,⟨2,0x168e300f12f932c3a902,0x11011200011,[.raw 2 0x3d75ff5 16 0x132012d0128022402230a0133020c04]⟩,⟨2,0x451549a8d5b4de7cceea,0x101001020011,[.raw 2 0x377dff5 10 0x130020131020c020a06]⟩,⟨2,0x31bf69fa080b75485f52,0x101001010021,[.raw 2 0x377ddfd 32 0x130021431192d012b0196242823022002190c161414020f5a0c280a3203641b]⟩,⟨2,0xd320ca839dac7953c68,0x1011011200011,[.raw 2 0x1d75ff5 16 0x132012d012802240223020c0c013302]⟩,⟨2,0x1854c21ab67827530486,0x1101001020011,[.raw 2 0x177dff5 10 0x130020c040131020a04]⟩,⟨2,0x12bf2fd1998600cc8290,0x1111001020011,[.raw 2 0x157dff5 10 0x130020c020a06013102]⟩,⟨2,0x3f8581c27c9958078e5c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x132020133020604]⟩,⟨2,0x2838cee5e28429f46988,0x100100111200,[.raw 2 0x37df57f 8 0x133020132020604]⟩,⟨2,0x22872230d27b00dfe5ea,0x100101111200,[.raw 2 0x37dd57f 8 0x133020604013202]⟩,⟨2,0x57929c6eb3754ba15482,0x1011010101120,[.raw 2 0x1d7775f 34 0x7d2d062b012602ac2332183c1646140a0d01fa0c01fa0a02ac0303c2170130022404]⟩,⟨2,0x3d1cc6bf2921218f82c0,0x100101010021,[.raw 2 0x37dddfd 34 0x1300224047d2d062b012602ac2332183c1646140a0d01fa0c01fa0a02ac0303c217]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2855.length) := [(0x2d2ce8cd91e6b7d4d02a4,3,13),(0x2480b4baf24bdabe20454,3,14),(0x15752ebb45e758ffb5d0c,3,18),(0x23ebe00a632d2aa6a0bf8,3,25),(0x56b989d021783e908c3c,3,26),(0x269c39f48dec944c75c78,3,28),(0xff81ef9ffb0cfd17b4a4,3,30),(0x1611d4f8c2f9fab94ce80,3,31),(0xd1159ce763c0b596a0ec,3,33),(0x5f5c3b9efd0bdb9662a,3,42),(0x33b6041450bb617a59760,10,23),(0x121bf51c2ac4450dee194,10,28),(0x181f12659a41211ba0a70,10,31),(0x8e1b178a3512c402b7602,10,47),(0x3ed93b26ad78101e41690,12,18),(0xef6c7be15201f95d9434,12,43),(0x18a2794cceaa2b909dd4,13,13),(0x178279425aa8296253a0,13,36),(0x6d20880cdc89012b6766,13,47),(0x48b7de947bdc2af6b80,14,43),(0xc652203ad3e424675188,14,45),(0x8e382227b566870a09c,15,47),(0x4059b8015a08b30e2e0,17,43),(0x968a712d0a1047877dc,18,22),(0xdb58506741a8afbce604,18,35),(0x8a7443171d72e7c2ad0,18,43),(0x19c034fdabef72c8ed1e2,20,40),(0x134caf19e07683bbf6f7c,21,36),(0x527e9e80abf71464fb7a,21,45),(0x7b63b5093a58cbd3d384,22,22),(0x1ad45176a24a3e6fa518,23,25),(0x12a2f797bf20e3ffc0564,23,36),(0x18adb812f02db2db1b20a,23,45),(0x188427dc068d453bb1ddc,23,50),(0x16ea4102c1427d6cd86e4,24,35),(0x6121f079046ef2e3d26,24,43),(0x4c1b672db6d11e8d83c4,25,25),(0x1390aeb74722a376d923c,25,36),(0x14c6ea9243cec80adfd9e,25,40),(0xa5cbce78eb0bec56c24a,25,50),(0x1ac9ad7dde0cc28121ab4,26,36),(0x28cde0ed2eed84de4fcd8,27,36),(0x1104dbbb096117f7ad428,28,36),(0x26a843b1aa8c74d9fd644,29,36),(0x2d3453b96f0f7c6696760,29,48),(0x4d3e131a461611046d18,31,50),(0x390cd72c17b2fa6f0fdc,32,32),(0x2751020985f06890c0fec,32,35),(0x257df87bd3116a6f9b3cc,32,45),(0x256b00afeaacf32ca616,32,49),(0x134644a6e947be646f8a4,33,35),(0x375355297d3c57c49eec4,33,36),(0x7ed8cc29e1057abca4e0,33,45),(0x284e27f77fb93316da94,33,47),(0x2825e5cbce49963abdaa,35,43),(0x7a675c98257d3fe8c700,36,38),(0x414107aef11a14f27a,38,43),(0x6604cd820929e06586,38,45),(0x6815c1829edbcfbcd8e,38,50),(0x3c5c145ab92493024ac,39,43),(0x10a538159ef87561dd6,39,50),(0x2f7df31911d7d652b3c9c,40,45),(0xdc102d530d7c8ab2193,42,50),(0x2026a6b30b6c22c92edc,43,45),(0x5a448ab702116c5b42ac,43,47),(0x1520d6db9f8f3d3616154,45,45),(0x7b5b95489e757590bc70e,45,50),(0x117c75492a4cbbe8f9805,46,50),(0x123e012e2534c8c547b5f,47,47),(0x78a94394e9c9ad26dbde,47,50),(0x8492aae9d0c474889a31,48,48)]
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
theorem conclusion : AffineWireTree.Solves t2855 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2855

namespace W113Vega13.C04.N2856
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2856
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2856.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x46b58824f9a8155ac0c,0x1011021000011,[.raw 2 0x1d7dff5 21 0x13302143105300a2f052d041202110210020f1411]⟩,⟨2,0x20d4c8236336739397e6,0x1011011000021,[.raw 2 0x1d75ffd 31 0x133020a314b30022b41244b220f20031d01190d1804121210020f5003551b]⟩,⟨2,0x1e5a7d6405d01ec1a34c,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x3282e0fd953d020fc568,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0x2e1e06ccb4ac36cb8660,0x1110010200110,[.raw 2 0x15f7fd7 21 0x192f192d012b0126322432233222640c3211012802]⟩,⟨2,0x2290dba4eff60d2ce47c,0x111001020011,[.raw 2 0x357dff5 10 0x130020a040131020c04]⟩,⟨2,0x19953961b18bed04ce4,0x110010000211,[.raw 2 0x35f7ff5 25 0x12f026933042b04212a2002192c18021502142a1204117315]⟩,⟨2,0x392844c0cc21b2d08c8c,0x110020000111,[.raw 2 0x35fffd5 21 0x12f020533052d0a2402200219041802120a030a11]⟩,⟨2,0xe0b47a7caa0d2540308,0x100120111100,[.raw 2 0x37df55f 21 0x143105300a2f052d041202110210020f1411013302]⟩,⟨2,0x7bcb6c7295283b9a58c,0x1101001020011,[.raw 2 0x177dff5 10 0x130020c040131020a04]⟩,⟨2,0x37573eee4b2adbf03770,0x101001020011,[.raw 2 0x377dff5 10 0x130020131020c020a06]⟩,⟨2,0x23d99713f4d11dfdc790,0x101001010021,[.raw 2 0x377ddfd 27 0x130021933012b64242823022002190216141402100a0f32035017]⟩,⟨2,0x13f955f1709823a23bec,0x100100111120,[.raw 2 0x37df55f 31 0xa314b30022b41244b220f20031d01190d1804121210020f5003551b013302]⟩,⟨2,0xe0b47a7caa0d2540308,0x110121100,[.raw 2 0x3fd775f 10 0x131020130020c020a06]⟩,⟨2,0x2fe47e53461aae44a8,0x1000110121100,[.raw 2 0x1fd775f 10 0x131020c040130020a04]⟩,⟨2,0x1676b85740ac6ca1b31e,0x1011010100021,[.raw 2 0x1d777fd 17 0x1330222041930012b012632243203190b]⟩,⟨2,0x8adefff384a408088ac,0x1011010100120,[.raw 2 0x1d777df 17 0x1933012b01263222190901300224020306]⟩,⟨2,0x456a69e02e9880ceed2,0x1011010101021,[.raw 2 0x1d7777d 17 0x13302220203061930012b012632241909]⟩,⟨2,0x4a9d441ed6ce9eab9f8,0x101001011021,[.raw 2 0x377dd7d 17 0x1300203041933012b012632243222190b]⟩,⟨2,0xb0e7da95f69d4577906,0x1011011001021,[.raw 2 0x1d75f7d 17 0x1330203041930012b012632243222190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2856.length) := [(0x669355be2bcbe9b06618,3,33),(0x12121fd349dff3c2c06d8,10,31),(0x10adde128bbad136d410,13,18),(0x7bf5f746beb4d249048,13,48),(0x40aa64d87c866bd311c,14,43),(0x40c32698580389a1d478,15,18),(0x9a9174b939ad158a3d0,15,32),(0xc139ba832e5fed73298,15,43),(0x143ea8f31f17a204c9970,15,47),(0x6375842e176fd28d4f20,16,18),(0x2f542ab59ab9a48857f0,16,33),(0x778b02e0999f2f915c,16,43),(0x1ac8557497875ca12610,16,47),(0x504598d28d08049b36c,17,43),(0x1c168f4f9541a4a80610,18,18),(0x29bb9927ed8cf894d18,18,29),(0x2157001b5b7631833b50,18,33),(0x827bdaef9c33ccd0876,18,43),(0x16bafe307c785c8411a0,20,36),(0x1b333dcd6577d5ebeedc,20,47),(0x3f7c909920b4923da908,20,49),(0x1562afd17869cca5c6dc,21,45),(0x1e6bcad6bf342f987be8,22,31),(0x970995812a91bd5ad1c0,22,35),(0x99d3ae5fec6069ebecf4,22,45),(0x5b1b2dd21c9457f432f0,23,24),(0xaa41410d322a58c57ad0,23,40),(0x192e6eb9db9b417806e0,24,24),(0x2b6c2e8204c51df16ca,24,43),(0x3e7cda207e2b062412dc,25,40),(0x27b8d6f8f5f554f7d254,25,50),(0x193f9ac1cdd756857cd4,25,51),(0x180ebf71d4e7eee25aa,26,43),(0x30151edaec728f91bbd0,26,51),(0x5c94e28b37330ad5218,27,32),(0xb4d4e3c2bfde87e999f8,27,36),(0x1f07639e5dc28003006,27,43),(0xb34f90c76ba40e327b24,27,51),(0x260d4b5f88852558d200,28,32),(0x5e9c1b089f693bcd70c8,28,36),(0x118b53deaf58e0e51868,28,45),(0x4cd98feb2c0ffd6f808,29,31),(0xd4abfedc243bc3c0c68,29,32),(0xa6ba34aa3e678962c4,29,43),(0x3956c647dd81a77bfd0,29,47),(0x782d2b87004b00f66cf8,29,48),(0x302c64e82fc60e658a8,29,49),(0x9c9288cfc7dcd6e1228,30,32),(0x820e5ab7cc04fa2a184,32,38),(0x137d8351bdb294de980,32,41),(0x78383c5b11ccd51c34e0,32,45),(0x4bf3052a4b74da3f80dc,32,47),(0xac1536595f1fefb08708,32,49),(0xa1e5a024cfc7d59ddde8,33,47),(0xb177e2077741befb685c,33,48),(0x177a2ae479bae034aed0,34,42),(0xd20e063e14af3d14f5c,35,41),(0x110ce92d2e7f5d5f1114,36,38),(0x129b8e73136cae6fd384,36,39),(0x707368adfbd8c5b263a,38,49),(0x61d73b8083e160a4a0,38,51),(0x363196c7807d11ae3c4,39,40),(0x1edf549c3016600459d,39,43),(0x88105fb2e814989d8ce,39,50),(0x9668b0b5904070e70f8,39,51),(0x5b758017eabdaeb337a,41,47),(0x66cf684ea70030ad09c,41,48),(0x4de67bb6ed7ab96368,42,43),(0x183e11ee3f60f89224a0,43,47),(0x19b8db3df150aad89d93,43,48),(0x3eb6fb7d629b1fdc649c,45,50),(0x1df84aa1badb487287688,49,50)]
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
theorem conclusion : AffineWireTree.Solves t2856 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2856

namespace W113Vega13.C04.N2860
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2860
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2860.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x9a39869,0x210010000111,[.raw 2 0x3df7fd5 27 0x12f0205350f320a2d0a22041d0218021406120611280c0a032817]⟩,⟨2,0x1485532,0x110020000111,[.raw 2 0x35fffd5 24 0x12f0203c23504290b2702de242821461d6e186e1705d511]⟩,⟨2,0x4fe5700,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0x5038ca5,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0xefc4802,0x1011010101120,[.raw 2 0x1d7775f 38 0x7d357d2d092b042601c8220a200a1d6e1632140a0f01fa0c01960a01c80303db1b0130022404]⟩,⟨2,0x5ae0732,0x1000120111100,[.raw 2 0x1fdf55f 8 0x131020c04012c02]⟩,⟨2,0x530a57f,0x101001020011,[.raw 2 0x377dff5 10 0x130020131020c020a06]⟩,⟨2,0x37b41f0,0x111001020011,[.raw 2 0x357dff5 10 0x130020a040131020c04]⟩,⟨2,0xd27248,0x1010110121100,[.raw 2 0x1dd775f 10 0x131020c020a06013002]⟩,⟨2,0x7ac1a69,0x100101211000,[.raw 2 0x37ddd7f 37 0x1320201c8344b2f022b052a0229019624019622501d01b4165015140f01960c6400058a1b]⟩,⟨2,0xd8356d,0x100101010021,[.raw 2 0x37dddfd 38 0x1300224047d357d2d092b042601c8220a200a1d6e1632140a0f01fa0c01960a01c80303db1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2860.length) := [(0xc52aa,0,0),(0x18a3d3,0,1),(0x18a689,0,2),(0x44676ff1,0,3),(0x189e50,0,4),(0x18a73f,0,5),(0x189f1f,0,6),(0x18a93a,0,7),(0x189f9d,0,8),(0x18a5e1,0,9),(0x18ab9f,0,10),(0x18a35e,0,11),(0x18a42a,0,12),(0x3c12771f,0,36),(0xa1006798,0,45),(0x27061137,0,51),(0xc516e,1,1),(0x18a6ec,1,2),(0x18a6de,1,3),(0x18a25f,1,4),(0x18a782,1,5),(0x189f76,1,6),(0x18a70b,1,7),(0x18a276,1,8),(0x18a3f6,1,9),(0x18a660,1,10),(0x18a253,1,11),(0x18a3ff,1,12),(0xc50ab,2,2),(0x18a339,2,3),(0x18a437,2,4),(0x18a150,2,5),(0x18a6fc,2,6),(0x18a3cb,2,7),(0x18a3c7,2,8),(0x18a503,2,9),(0x18a4a7,2,10),(0x18a48d,2,11),(0x18a447,2,12),(0xc519d,3,3),(0x18a1aa,3,4),(0x18a29d,3,5),(0x18a56d,3,6),(0x18a56f,3,7),(0x18a1db,3,8),(0x18a668,3,9),(0x18a9aa,3,10),(0x18a3ac,3,11),(0x18a43f,3,12),(0x2c4a4839,3,32),(0x20fe6963,3,35),(0xc5efd257,3,36),(0xc5470,4,4),(0x18a48a,4,5),(0x18a78b,4,6),(0x189e1a,4,7),(0x18a9c5,4,8),(0x18a260,4,9),(0x189cca,4,10),(0x18a52e,4,11),(0x18a439,4,12),(0xc4fde,5,5),(0x18a8ba,5,6),(0x18a257,5,7),(0x18a2f1,5,8),(0x18a5f5,5,9),(0x18a4bb,5,10),(0x18a5cf,5,11),(0x18a455,5,12),(0xc5088,6,6),(0x18a2db,6,7),(0x18a8dc,6,8),(0x18a1a2,6,9),(0x189dcd,6,10),(0x18a20b,6,11),(0x18a428,6,12),(0xc5697,7,7),(0x189d9a,7,8),(0x18a5aa,7,9),(0x18aeb5,7,10),(0x18a29e,7,11),(0x18a452,7,12),(0xc5483,8,8),(0x18a24e,8,9),(0x189da2,8,10),(0x18a65c,8,11),(0x18a42d,8,12),(0xc52d9,9,9),(0x18a5c1,9,10),(0x18a304,9,11),(0x18a43c,9,12),(0xc556c,10,10),(0x18a144,10,11),(0x18a40d,10,12),(0x7bb4825,10,32),(0xbbbee602,10,36),(0x2268064f,10,46),(0x441e829b,10,47),(0x5c945f0e,10,51),(0x32265d6e,10,53),(0xc528f,11,11),(0x18a41f,11,12),(0x5080d9d,11,43),(0xc5221,12,12),(0x3d1aa5b8,12,18),(0xa507dde,12,20),(0x44b1d31,12,22),(0x1a7ee10a,12,24),(0xfdf3b66,12,25),(0x46affa0,12,26),(0x17013b1fc,12,34),(0x80f266a9,12,40),(0xa0172536,12,51),(0x5735bf04,12,53),(0x9f349,13,43),(0x2820e40,14,34),(0x17997f5f,14,35),(0x87422f91,14,36),(0x125f7a8,14,43),(0x378d99d,14,50),(0x2149f461,14,53),(0x10b7ba8,16,43),(0x27dbc90,20,35),(0x58a6fb,20,43),(0x7cf7c7,22,22),(0x1061a3b4,22,36),(0x331c79,22,43),(0x8dad615,22,47),(0x18b8b42b,22,53),(0x7e6b1b3,23,36),(0x2a4d52bc,24,35),(0x64a02dba,24,36),(79545,24,43),(0xe63067b,24,47),(0xebe28f7,24,53),(0x251cb4,26,43),(0x3692762,31,53),(0x3dbeab91,32,36),(0x8026d73,32,45),(0x2f379fc,32,47),(0x14dbaa21,32,53),(0x1017bbfac,34,40),(0x370ee1f7,35,51),(0x8c7b40fb,36,40),(0x805873a5,36,47),(0x120e6762,36,52),(0xeceac9,37,43),(0x2ac5af0f,40,45),(0x1f50221,40,51),(0x24390bf8,40,53),(0x5b3b7f,43,45),(0xf23bce,43,47),(0x10785ee,43,52),(0xeb482fa,45,47),(0x12f6efa1,47,47),(0x84f6448,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(78823,![7,-5,10,5,40,-26,10,21,-10,-10,5,-25,0]),(0x2ee69e6,![3,0,0,-1,4,-2,-1,1,2,0,0,-4,0]),(0x83afb,![31,39,-34,-4,-7,-40,37,-16,-9,19,-8,13,0]),(0x49446,![19,-3,1,27,1,3,-14,1,-3,-5,-40,6,0]),(0x10cf19,![34,15,0,28,-35,7,-26,40,-29,21,39,-25,0]),(0x139e51a,![3,2,-2,-4,2,-2,1,-2,1,2,0,-1,0]),(0xf00ca,![17,4,-2,13,1,11,-23,21,12,4,-10,-40,0]),(0x16318b,![21,20,-19,-40,15,-36,40,-25,3,-5,9,23,0]),(0x2487f4,![4,-9,16,20,13,-1,-4,-15,16,-40,14,18,0]),(0xf511f,![14,3,2,-7,-25,-6,-12,30,-27,-7,40,19,0]),(0x84cf10,![1,1,-1,0,-1,0,0,-4,0,1,-1,4,0]),(0x9b086,![12,7,-9,0,-13,2,0,-40,-3,12,-13,37,0]),(0x47a7e3e,![3,2,-3,-3,2,-4,2,0,3,1,-4,-2,0]),(0xc40bc,![2,0,-4,-4,-7,13,-7,9,-30,40,-12,-15,0])]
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
theorem conclusion : AffineWireTree.Solves t2860 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2860

namespace W113Vega13.C04.N2861
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2861
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2861.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x268fb55751d6cf18,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x1baacf90a456cec4,0x1110210000110,[.raw 2 0x15f7fd7 31 0x64352d2f01912d022b01c82428180210140f020e020d02fc0c01c817012802]⟩,⟨2,0x5d82b6dbecb41108,0x110020000111,[.raw 2 0x35fffd5 29 0x12f020196327d2d062b0126321878170a140a0d01fa0c01fa0a02ac15]⟩,⟨2,0x437428df75791f50,0x200100111100,[.raw 2 0x3fdf55f 14 0x13501340132020308012c020c04]⟩,⟨2,0x36065d936e1dce00,0x1011010101120,[.raw 2 0x1d7775f 34 0x7d347d2d062b012602ac233c1678140a0d01fa0c01fa0a04a60304bf170130022404]⟩,⟨2,0x8d23cd26940b5d4,0x110101000211,[.raw 2 0x35ddff5 10 0x1350206040134020304]⟩,⟨2,0x22b743c7e20fc590,0x101001020011,[.raw 2 0x377dff5 10 0x130020131020c020a06]⟩,⟨2,0x878a43d3a0eb4a,0x111001020011,[.raw 2 0x357dff5 10 0x130020a040131020c04]⟩,⟨2,0xb08b1bd28d99126,0x1111001020011,[.raw 2 0x157dff5 10 0x130020c020a06013102]⟩,⟨2,0x580d32a0ecc2aa4,0x11010200111,[.raw 2 0x3d77fd5 33 0x19350f340f310a2f142d14280a230a22021d02190a1606150a0a2d1b0132020c04]⟩,⟨2,0x319f201584813f0,0x1001101111200,[.raw 2 0x1f5d57f 13 0x12b19280126320c1909012f02]⟩,⟨2,0x4b919e51f283698,0x100101211000,[.raw 2 0x37ddd7f 28 0x13202029335029334042a0b29281d281a028416019615280f088113]⟩,⟨2,0x1868cd2e44a3aaf0,0x100101010021,[.raw 2 0x37dddfd 34 0x1300224047d347d2d062b012602ac233c1678140a0d01fa0c01fa0a04a60304bf17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2861.length) := [(0x310e38aa4d05a9e10,0,45),(0xc9416da4b52a28f8,3,21),(0xbe191fd93349c880,3,25),(0x15913f0f5ebc4ea88,3,47),(0x748426628262b688,3,50),(0x2db15e73ff57d3768,3,51),(0x19daad87f80b48af8,10,13),(0x762a13d139b9fd98,10,14),(0xa0f445719af40858,10,23),(0xd6cd94c0d9f01f58,10,29),(0xf00c87f93b9ac630,10,31),(0x1250344c6ae5600e4,10,45),(0x291d994eefc7b4290,10,51),(0x44104bab2d2ae0d6,12,13),(0x3ffeab61b6777ca,12,14),(0x15acb035ea91970f8,12,18),(0x1a8202dabb3aeba4,12,19),(0x7ebc641a59c4ad7a,12,22),(0x4d060639c5812b0a,12,25),(0x12045e73bd7311e4,12,33),(0x32c83e622576713e,12,43),(0x36eb9bf868931db9d,12,46),(0x3e0678eaaab2a7d55,12,51),(0x7a368a44212a9680,13,36),(0x5326903f63ae34c,13,43),(0x4a29aee07805190c,13,47),(0x150a70b2b439c9ab0,14,36),(0x64ced62ac940fd0,14,43),(0x457f6935c7683780,14,45),(0x37868089cd19ee8,15,51),(0x40de7fe36183020,16,43),(0x1f6c39aa7fe2b6e0,21,24),(0x3d366136306f67c0,22,22),(0x6fba95c175642c0,22,23),(0x62fde6e3ca4637c8,22,32),(0x599694e8a6d6df80,22,35),(0x49ae55de4e064198,22,40),(0xa4acff721216f974,22,50),(0x65fba45773bea48,22,52),(0x14c587577a71bea38,23,36),(0x898e4482ffb512a4,23,45),(0x1abd7dbaf101b88,24,32),(0x6adda60255ce0270,25,40),(0x35cd0ad7109102e0,32,32),(0x5b73b7b74e16f468,32,35),(0x5639518ebf4450,32,39),(0x5dc58201f31e4250,32,45),(0xd866a09f27bbd504,32,50),(0x2825b4f5e61b49f8,32,51),(0x1d88859dfc7577278,33,36),(0x4fa61c48cbdb940,33,45),(0x49ba1bce49919754,34,40),(0x8cfe294aad559b08,35,40),(0x23ee0464f4cb8e0cc,35,51),(0x3362cc0ca1c5d8510,35,52),(0x3130b27a415b7cdf0,35,53),(0x1ff9a0a56a0466710,36,40),(0xdcb7121d1f03470,36,43),(0x52099284c204d8840,36,52),(0x4e3f65bd6579cdc,37,43),(0xc5b5fd417e53d8,39,43),(0x73c6aafb9b32c432,40,45),(0x30d5cbc9fb605c,42,43),(0x880e8385eccd0,43,43),(0x11a4e217f3cdf99e,43,45),(0x134cc26fc08b4,43,50),(0x60d49fd4f304cac,43,51),(0xb15d609a5f53f70,43,52),(0x988f5cf27bbdf43c,45,46),(0xaa830a677e5b1454,45,47),(0x13a583492b50a72a,45,52),(0x91ddf7f6e2abb026,47,51),(0xb4eef6f23dea000e,47,53),(0x1e5dd7cbfbb2d87e8,48,48),(0x52d003ef15c347f6,48,53),(0x26fae07cc866ee77a,50,53),(0xcfbba0732f82b9b8,51,53),(0x2db11ea5c39237c0,52,53),(0x1b2239a3d54711c7e,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2861 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2861

namespace W113Vega13.C04.N2864
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2864
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2864.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1493f39266718412054,0x110020000111,[.raw 2 0x35fffd5 19 0x12f020534052d02200219041802170a0c0a0f]⟩,⟨2,0x10f8298c363dc625654,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x447244da275e16dc48,0x1011010101120,[.raw 2 0x1d7775f 34 0x7d2d062b012602ac2332183c1646140a0d01fa0c01fa0a02ac0303c2170130022404]⟩,⟨2,0x5a7bbf559987a5b34,0x1110010200110,[.raw 2 0x15f7fd7 21 0x192f192d012b0126322432233222640c3211012802]⟩,⟨2,0xb2e22c561b94899cee,0x101001020011,[.raw 2 0x377dff5 10 0x130020131020c020a06]⟩,⟨2,0x7336d71389dca4b96,0x111001020011,[.raw 2 0x357dff5 10 0x130020a040131020c04]⟩,⟨2,0x1d140390db91981cdc,0x1011010200111,[.raw 2 0x1d77fd5 19 0x52f0a22021d0218021604150a0c0f0f013202]⟩,⟨2,0x4e0ca917a4dd77c1ec,0x1111001020011,[.raw 2 0x157dff5 10 0x130020c020a06013102]⟩,⟨2,0x4ccd821f40aaa55ae0,0x100101211000,[.raw 2 0x37ddd7f 19 0x13202052f0a22021d0218021604150a0c0f0f]⟩,⟨2,0x1066693dca0f98af78c,0x1210100111100,[.raw 2 0x1ddf55f 17 0x1936012b012619070135012d0128020c08]⟩,⟨2,0x425435451c549a686c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x131020c04012c02]⟩,⟨2,0x465305bdc389bbd7a4,0x100101010021,[.raw 2 0x37dddfd 34 0x1300224047d2d062b012602ac2332183c1646140a0d01fa0c01fa0a02ac0303c217]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2864.length) := [(0x7b6171d5d065b75430,3,22),(0x391b73c95dc274bdd0,3,25),(0x6423495ff225ee45b0,10,20),(0x1f647d38774cf46fa44,10,23),(0x537cf7209331c9640c,10,25),(0x9529b487d8438afec8,10,39),(0x10fd096bceeb3ce99c,10,41),(0x9122875cfb4e808950,12,15),(0x1ad1957658d480be938,12,22),(0x21360110b96c12f17c0,12,25),(0x451459b20565e8ad4e0,12,26),(0x297df0a59586a63fed0,12,32),(0x17ca31568168ec0acf40,12,35),(0x18b85d8c7f265c7bf4,12,38),(0x752cf0dc7566a2aec84,12,50),(0x37115de34f200cdc00,14,35),(0xca548bc500791cd5d8,14,36),(0x8c2d0c98ed5b5e630,14,43),(0x13ceb8fd82b4e25b1f0,14,49),(0x2d2d04d833f9b678120,14,52),(0xdefed3a110af00fec,15,43),(0x10b072e7b6dfd5787f8,15,53),(0x6bd0ab8eb36c5418c,17,43),(0x47c005a567b5504d38,18,35),(0x287a1e464c85a348a4,18,43),(0x4a2bc90c70e0f0f180,18,54),(0x775a54731154738d0,19,43),(0x1441199db3217016ee4,20,40),(0x5c71b9eef12c36fecc,20,47),(0x30eddafb241cf621d0,21,24),(0x7fb531b7c59c2c48b0,22,22),(0x6facd2e4748a236e50,22,32),(0xd6847d37026ce14fc8,22,51),(0x12d974f18ef1e4d2f48,23,23),(0xd7aa36afb8c705300,23,24),(0x2d53354750611c044,23,43),(0x52daff33377a289a58,23,49),(0x29f36c5222e19ef4c8,24,25),(0x76b5d08042f2914d50,24,32),(0x230d440bf02e455ea68,24,36),(0x37c0ccb493ac7a83c,24,43),(0x58457a6c04eee2ba18,24,46),(0xbae78df08bdc23f166,24,52),(0xdc8c3c497022446e8,25,29),(0x758b15765aeaed5e00,25,33),(0x1cb3a99b34296527c40,25,40),(0x3a999e19fdc330280,25,43),(0xb51fa21812adca7c0,26,43),(0x9367b8095fb8967682,26,52),(0x20effa127b148289c68,28,52),(0xc4c085147bc1e3a808,29,36),(0x8b8255d83e91d6b954,29,40),(0x36efa505ec7bc4f4da,29,52),(0x7270f56390ba3d24bc,29,53),(0x102aed956efb93ef540,32,32),(0x134071d37eff6cb440,32,39),(0x307cf25b8f95098f95c,32,53),(0x1c409cdbc17f1679924,32,54),(0x2ed2af15851015d9bc8,33,36),(0x1916be8e9b4c00fa820,33,45),(0x142696f8c922c8bc9e8,33,52),(0x4d977f5493e99da65bc,34,40),(0x2b49b7310ea1f1dce34,36,40),(0x2381a20288f39fa6d,38,52),(0x2dd0a06e556427c6c,39,43),(0x11cf0563325264c1a4b2,40,45),(0x7796c7d68498dccc8c0,40,49),(0x2be097eb0004b00ca,40,52),(0xc2617a473ed8572180a,40,54),(0x2d88f231fc1db2cb6,41,43),(0x1abf5052180aacf12,42,43),(0x4f12e55b0ef8be975a,43,51),(0xccfe32e98f5d1b7b4cc,45,47),(0x3043bdcc364fc273e1a,47,47),(0x42bbed80497d8139a8,47,53),(0x3a875adae6541b502ba,48,48),(0x237f26196f5f43cda75,48,52),(0xdbf70d6a5f1cfa3680,48,54),(0x898e9708a8cace22d9a,53,54),(0x498a33954aa5e70bba2,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2864 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2864

namespace W113Vega13.C04.N2865
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2865
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2865.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x156adc8fb6896f1d4f462,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0x166e03f09ee533c54cc0c,0x110020000111,[.raw 2 0x35fffd5 25 0x12f0205361e340a32052d01260c1910180417140c140a2d15]⟩,⟨2,0x8604e88be2f429187eb4,0x1110020000111,[.raw 2 0x15fffd5 23 0x12f020c04053405310a2d052802200219041802170f11]⟩,⟨2,0x11870fee03478a81342f0,0x200010000111,[.raw 2 0x3ff7fd5 23 0x135020a320530052d0218021404120211140c320a1413]⟩,⟨2,0x228f979815b1ada01414e,0x1010200110,[.raw 2 0x3f77fd7 14 0x1360222040132020c020a020008]⟩,⟨2,0x1aa4edb72c22aef99a24e,0x1001010200110,[.raw 2 0x1f77fd7 14 0x1360222020c060132020a020006]⟩,⟨2,0xc7b534c8eee54b48c494,0x1011010200110,[.raw 2 0x1d77fd7 14 0x1360222020c020a080132020004]⟩,⟨2,0x4054492860dff1d4be0c,0x101021000011,[.raw 2 0x377dff5 16 0x135012d0128020c080131020c020a06]⟩,⟨2,0xe5d33c2f62e7dcedbf4c,0x111021000011,[.raw 2 0x357dff5 8 0x12c020131020c04]⟩,⟨2,0x1515e3365f1cd44215dc,0x1010101120,[.raw 2 0x3f7775f 16 0x136022202030601300224020c020a08]⟩,⟨2,0x218d3e3021ae3e71854c,0x110121100,[.raw 2 0x3fd775f 10 0x131020130020c020a06]⟩,⟨2,0x37da867ece698bc2e5248,0x120111100,[.raw 2 0x3fdf55f 8 0x13102012c020c04]⟩,⟨2,0x2ea891f4294da555149a,0x1110010200110,[.raw 2 0x15f7fd7 21 0x192f192d012b0126322432233222640c3211012802]⟩,⟨2,0x34b6c9b9eb0c46fc10,0x111001020011,[.raw 2 0x357dff5 10 0x130020a040131020c04]⟩,⟨2,0x21dbf942b77a5d03bbb2c,0x1111001020011,[.raw 2 0x157dff5 10 0x130020c020a06013102]⟩,⟨2,0x6235a9dfef5944f90804,0x100101011021,[.raw 2 0x37ddd7d 18 0x13401310130020c0801360222020c020a08]⟩,⟨2,0x7352a23629a58d2f6f0c,0x110101211001,[.raw 2 0x35ddd7d 14 0x132020a02000601360222020c06]⟩,⟨2,0x18df034ef448d0ebd4fb0,0x100101010021,[.raw 2 0x37dddfd 34 0x1300224047d2d062b012602ac2332183c1646140a0d01fa0c01fa0a02ac0303c217]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2865.length) := [(0x2eeecd7db6c57842daf80,3,22),(0x604a6b6bd1c88b80742c,10,38),(0x8299263a897d237ac1ea0,12,22),(0x79b1ab8062e10de937298,12,26),(0x1fb6dd7709892fc4e7700,12,27),(0x45e3409e85cfce16a4924,12,28),(0x3443c097e416c23ed068,12,42),(0x257065ebd9ae3776c72fa,12,43),(0x4e2bb6f54be00146708c,13,40),(0x856962629d92d16dcda,13,43),(0x7af4768d183331331e14,13,48),(0x297752f47f07e073f4200,13,54),(0x2000093495a4d042582d20,14,35),(0xf3441ee2acf322112bdd8,14,36),(0x1008d7727a22d715332868,14,52),(0x55a61ca54c8b1fb395db8,14,54),(0x1d9b9918b37b6eee59db6,15,40),(0x5904b0a362b5c89c39ab0,15,53),(0x850b71af250a78725b6,16,43),(0x167b3a60a8bce4e643de8,17,52),(0x1084ac42b4b76d9deedf4,18,50),(0x2347e78d53166adb441bc,20,54),(0x167e66a5ef81cfe4a9d78,21,36),(0xb2b24b877d8e840645b4,21,54),(0x1d82c7a9a0add64f04710,22,22),(0x6a13e2177ed828e66418,22,25),(0x492352ee6c843967ed118,22,35),(0x5df4cdf27a23641be7b14,22,45),(0x32e4aa4d094a1d13b510c,22,50),(0x2d938e18aefb554bdaf04,22,52),(0x113dafae5799a3bb21c58,23,24),(0x455f80fac490b1a3c4534,23,49),(0x17b8a3c54f813c380b508,23,54),(0x109205dd85f87abdf4d30,24,25),(0x107300b0fbfa0a0b08bcc8,24,36),(0xcc2c00e91065860b99ec,24,43),(0x17937008996745b066ebc,24,52),(0x1462962b45523a26036f8,25,29),(0x4c7cc02c5b4bb6eb2b238,25,40),(0x293f084b369e3bb0b6054,25,47),(0x105732b973eecbcf778d4,26,52),(0x80a1bd6cca6f1ce4db38,27,36),(0x62858516197fb283e7214,28,50),(0x29fcf83b794897101c200,28,52),(0x9012620a0247664ea36,29,43),(0x57a6906a7e1792724d8e4,29,52),(0xc64d2e2349b08d7b9ac,31,54),(0x24f49c08cb4ab4e3f8428,32,32),(0xd680435f1a1880af529c0,32,36),(0x5683a9d88f9e41f044194,32,47),(0x93f4464e93cac3dae460,32,53),(0x39f4c4da257de17b07418,33,36),(0x24b1e5ab4e104cd6fa2d8,33,49),(0x19fb605e4b70341e2648,33,52),(0xdb963064555b6f0a2da6,34,43),(0x3986c14960f787c9f090,35,42),(0x3899f848abb0c23696b0,39,54),(0x5d08b2960abcae60c1d66,40,45),(0xc455572a8fa7f488ce987,40,49),(0x5270c3e1e0536f6e73dbe,40,50),(0x51cdd55fbe60af39933,41,43),(0x1bc94be34c69b2a3742,42,53),(0xc02476441562f102789,43,43),(0x12b6154288c7f69a09f4f,43,45),(0x43614291da96b253baa,43,48),(0x9cf1b5e084f264c0135d,43,50),(0xc70b34f3ae9e890ecf96,43,52),(0x649c86cf12af8eef54e1,43,53),(0xb957366a6f62257639b9c,46,47),(0x4011ae7ec76d524490dcc,48,48),(0x7893e005d6fa099ffdea,48,52),(0x1bb95ea6e372d3a814576,51,51),(0xffaf87482a22d0afc926,53,53),(0x35f7e610618a8042de148,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2865 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2865

namespace W113Vega13.C04.N2867
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2867
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2867.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x508f0f5aed8c16bd4a,0x110020000111,[.raw 2 0x35fffd5 28 0x12f024b354b327d2d062b01261e1878170a10140f0a0d640c02ac17]⟩,⟨2,0x103047fd166e3deb54,0x110010000211,[.raw 2 0x35f7ff5 13 0x12f02012b19280126320c1909]⟩,⟨2,0x3081cafa2fadb8fbd8,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0x62938dbe60286861de,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x91af3aad83148ed6c,0x101001020011,[.raw 2 0x377dff5 12 0x1300201350131012f020c08]⟩,⟨2,0x2b2328659a616117dc,0x1101001020011,[.raw 2 0x177dff5 12 0x130020c0401350131012f06]⟩,⟨2,0x170ecaed991eb16120,0x1110010200110,[.raw 2 0x15f7fd7 34 0x553601b42f4b2d082b692501822402d42308191a1808100c0f03fe0c02a719012802]⟩,⟨2,0x228bce3b831bbf736c,0x11010101120,[.raw 2 0x3d7775f 33 0x2d363731019b2d042b2d281620041c041a12185016041401d21701300224020c06]⟩,⟨2,0x4090b7357ed7227c0c,0x100101211000,[.raw 2 0x37ddd7f 19 0x13202052f0a22021d0218021604150a0c0f0f]⟩,⟨2,0x44853ca5bc9747deac,0x120111100,[.raw 2 0x3fdf55f 8 0x13102012c020c04]⟩,⟨2,0x17435b355280da8d84,0x210100111000,[.raw 2 0x3ddf57f 23 0x13602193319321930012b012a0a180a171e0e320c4b13]⟩,⟨2,0x1e9ec87310a469656,0x110121100,[.raw 2 0x3fd775f 12 0x1310201350130012f020c08]⟩,⟨2,0xaab18d9ae0bb142fa,0x1000110121100,[.raw 2 0x1fd775f 12 0x131020c0401350130012f06]⟩,⟨2,0x2cf6bb9d67e6fde844,0x1201011000111,[.raw 2 0x1f75fd5 23 0x193319321930012b012a0a180a171e0e320c4b13013602]⟩,⟨2,0x1c50371b38c60e519c,0x100101010021,[.raw 2 0x37dddfd 40 0x13002240401963602ac3501963302932d122b01270c263c193c1802ac163c100a0d01fa0c07841b]⟩,⟨2,0xd3d9ccb13d91fdfe8,0x1001010110120,[.raw 2 0x1f775df 23 0xd2b0129072602ac220a1a3c193c183c0d02c511013402]⟩,⟨2,0x2517b2254a3a846f0,0x1010110120,[.raw 2 0x3f775df 27 0xa3605300f2f0a2d012b0220041c08190c18021519150134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2867.length) := [(0x22e2f60db87dd78ff4,0,24),(0xc16c197ae5de7f1be8,0,25),(0x10a8c2e41f3fb82960e,0,45),(0x6e2054ae30aa2fe5772,0,54),(0x843932803bf13f8098,10,13),(0xb6a7803b82efda9fa8,10,23),(0x158e2aede33785f79e8,10,25),(0x13d31cda32a71af02f4,12,26),(0xf99b6b944cea38e63c,12,28),(0xdbdac02194be49b1c8,12,29),(0x32db1b423d932cd8,13,22),(0x39d0e6f701a2fd6ba,13,43),(0x861ad581afa094ecb8,13,47),(0x2cd4fddaf29dc3e398,14,35),(0x14a0436c43a90cbce8c,14,52),(0xe562638fb299f21de,15,43),(0x43c25cdec9cb02219c,16,40),(0x5c4a755d2506d945a,18,43),(0x16e0297a58354076d0,18,51),(0x10afbcb6bd2644ac980,18,54),(0x52c2c8cc8b26801ea,19,43),(0xf6a9dbda675fcb8d24,20,47),(0x82de24b6fa95595d54,20,53),(0x1d7cf8def3b409118,21,45),(0x436f40d59a52daa998,22,22),(0x6111ccdf027cbd400,22,25),(0x6ad613705831c01d38,22,45),(0x91b5f89ba999e2312c,22,51),(0xfa9ebc6fdfd6d821c,22,52),(0x49f1d0dc58abe09560,22,54),(0xad50ce96f8afa3a5c8,23,23),(0x66fc7865891a4f8aa0,23,24),(0x870ede05136c81ddc,23,43),(0x11d21b4b1023324702c,23,53),(0xc300c63d6f1ea4880,24,25),(0xb4be02e1b399a712d8,24,36),(0x9850919584053b1c0,24,43),(0x383b73fa36149ec1be,24,47),(0xf41ffaae4d7463e76c,24,53),(0xc60bd28cc7286d391a,25,40),(0x1371f23ee2e930145c,25,47),(0x17b2415ca72e252514,25,48),(0x627a9dfda720d02ba,26,43),(0x14c49fca6016f01cc,26,47),(0x5883fa9b6bd747260,28,51),(0x7a82db032805acfc34,28,52),(0xc300c63d6f1ea4880,32,32),(0x89ee33fdb69c2f394,32,38),(0x939a21aada2ea003f4,32,45),(0x3aa9c45c0e8fc4929c,32,51),(0x5cdac30dd2e463708,32,52),(0xf5f036ceff5bdcb030,32,54),(0x1658f3ff6a4b673b5b8,33,36),(0x835a2002cee717672,33,43),(0x2092839b832767b994,33,51),(0x2d38f40787488108a4,33,52),(0x6d8b43f94147ddc188,33,54),(0x19830a4e91de75f4332,36,40),(0xb58b1511c22c1c23,38,43),(0x1661dc9ee2770d8318,38,47),(0x195bb2b52e574c63a,39,43),(0xbe5b220742b94e649,40,41),(0x252cd2a555b804ae070,40,45),(0xd0ed021fbd6d4d9800,40,51),(0x533b94a58f0754662c,40,52),(0x30153ce52cd8a55029b,40,54),(0xe14f0a40306893f6,41,43),(0xad6ea8d6f9886fdec,43,50),(0x16c15cb9b0746c01d90,45,53),(0x3b18d4df4e58f517ecc,47,49),(0x150a2fe4a29a6eab75,47,53),(0x16d84c6ef86018d5334,48,48),(0xe645bf3f8ddd244a5a,48,52),(0x1df50de297a288f358c,49,53),(0xdd581161e6fca955d8,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2867 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2867

namespace W113Vega13.C04.N2869
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2869
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2869.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x53ceab9570c65e589cec2,0x110020000111,[.raw 2 0x35fffd5 28 0x12f024b354b327d2d062b01261e1878170a10140f0a0d640c02ac17]⟩,⟨2,0x14c70bef69defa5d4d4fa,0x1210010000111,[.raw 2 0x1df7fd5 23 0x12f020c0432321930192d012b0127141c14180a126411]⟩,⟨2,0x3c7643c5a80d3e7bf5c3c,0x1111001020011,[.raw 2 0x157dff5 12 0x1350130012f020c08013102]⟩,⟨2,0x5706887e01f3b09de9ef6,0x111021000011,[.raw 2 0x357dff5 8 0x12c020131020c04]⟩,⟨2,0x3f7fb3311a374faeea2c,0x120010000111,[.raw 2 0x37f7fd5 6 0x12f02013502]⟩,⟨2,0x4ecdb6b14f564216e93e,0x1101001020011,[.raw 2 0x177dff5 12 0x130020c0401350131012f06]⟩,⟨2,0x616f145c89735a38f700,0x101001020011,[.raw 2 0x377dff5 12 0x1300201350131012f020c08]⟩,⟨2,0x42758478a33f7506e890a,0x101001010021,[.raw 2 0x377ddfd 25 0x1300214350f31142d012b5024021710160810020f1e0c3c15]⟩,⟨2,0x705f1bef30a0495bb052c,0x1110010000121,[.raw 2 0x15f7fdd 27 0x12f020c040a350f3419320a2d012b0528061d06190a1806161e15]⟩,⟨2,0x101d088aa8ad1891a086a,0x110101011200,[.raw 2 0x35ddd7f 13 0x1937012b012619070136022204]⟩,⟨2,0x440d107c12eca460a515e,0x110100111200,[.raw 2 0x35df57f 13 0x1937012b012632221909013602]⟩,⟨2,0x2293c515ec9244afe6984,0x100101211000,[.raw 2 0x37ddd7f 19 0x13202052f0a22021d0218021604150a0c0f0f]⟩,⟨2,0x3eef0864096855940961e,0x110101021001,[.raw 2 0x35ddf7d 21 0x137020d2b0729012602ac230a1a78183c0d02c50f]⟩,⟨2,0x33d6104ebcb588cfbc42,0x1110101021001,[.raw 2 0x15ddf7d 33 0x137020c042331372f372d042b018c2314220820201d041c041a1a193a18019119]⟩,⟨2,0x6a9566351aacf4326566,0x110101011002,[.raw 2 0x35ddd7f 8 0x137020136022204]⟩,⟨2,0x1c01bd257d69d0957f68c,0x110010200110,[.raw 2 0x35f7fd7 21 0x192f192d012b0126322432233222320f0128020c04]⟩,⟨2,0x3303847f1dcd23ea770a0,0x100102111000,[.raw 2 0x37df57f 10 0x1320201360135012f06]⟩,⟨2,0x7a7b657736cc0f30702a,0x1001010100211,[.raw 2 0x1f777f5 13 0x1360222041937012b01261907]⟩,⟨2,0x2ccba06446fa25e6782ea,0x100101010021,[.raw 2 0x37dddfd 30 0x1300224044b354b327d2d062b01261e1878160a10140f0a0d640c02ac17]⟩,⟨2,0x49a0ad1a437debc973b9a,0x1001010120110,[.raw 2 0x1f777d7 21 0xd2b0729012602ac230a1a78183c0d02c50f013702]⟩,⟨2,0x18abaa6689a84e4da9f18,0x1010110101120,[.raw 2 0x1dd775f 25 0x14350f31142d012b5024021710160810020f1e0c3c15013002]⟩,⟨2,0x2a00c16b491279806f26e,0x1000110121100,[.raw 2 0x1fd775f 12 0x131020c0401350130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2869.length) := [(0xdbd01c5848442c667298,0,41),(0x92a61c9f5a23e19c20d0,13,13),(0xa220d25ba9a5c5127f54,13,18),(0xe55461250e2118305504,13,43),(0xf21aa2826adf28f7f78f4,13,48),(0xa385c3d6e52c418af9924,13,52),(0x3ce5d81e7e6bd450a4998,14,45),(0x36e3483e1abaa1b0083a,15,43),(0x46411487be2dfbc73129a,15,51),(0x384d5686f35d0a82c6cd8,16,22),(0x616fd28d8e33678b850ee,16,51),(0x135bf1e5767a394ff451e,17,43),(0x96037bf06c2a8a1eb1388,17,50),(0x7bac80aabb382554206a,18,41),(0x1cc23bb88b4d2864b0abc,20,20),(0x58beb95ef5275201fd4cc,20,23),(0x1d7f685d756ce7f769d88,20,24),(0x49e265c6983d0627d254,21,21),(0x99ddf18db3b0082a3ec0,21,25),(0x7f7a89fc924657877976,21,42),(0x9128c90352cd5f8b3ce9c,21,45),(0x2406060efc6dc142c6438,21,54),(0x18990f1da8bf4748ff480,22,23),(0x9dbb4f9992281cab525c,22,25),(0x29ff63433606797d58e0,22,39),(0x4f716cc67620b8cb23a,22,41),(0x3c9197b73159a0a122c9c,22,51),(0x9d5e000463c2237c59518,22,52),(0x5be95d53b92d24815995c,23,24),(0x3d83359bbf9597246011a,23,53),(0x3522d42da4f428282e7a0,24,24),(0xd06088820d52fdfb69dd0,24,25),(0x71750bdefe3d70deafda,24,42),(0x11f49349c84bc79a04642,24,43),(0x674d8ae6faac751325c64,25,25),(0x8112029dc8db30e3e10,25,26),(0xbcbbbe87eb4d9c3aa022,25,42),(0x67e33bad115ae3d2828e2,27,45),(0xfa19575d43b0c3d47aa62,27,53),(0x12d2e6e6cf08524b0f2cba,28,50),(0x8f8fd0f53f332c23e374,29,43),(0x563e2f8d6b3218b85cc1e,29,50),(0x5ee6f78d372255eac23ee,29,52),(0x92361bb03255e001f8180,30,47),(0xdf1c61ab980bc9565880,32,32),(0x12599dae2f9c49bb4294,32,38),(0x275e178065be97a279d4e,32,47),(0x74e7adf42166688f4c5c6,33,48),(0x87c0f7f0a12955c2eba96,33,50),(0x1a6a53b58155de558122,35,42),(0x3e7504973017200196e76,36,38),(0x412d82b30a48d861fed5e,36,42),(0x2a660562dcad6ffdf261c,36,43),(0x1e9e7930c163717ffd8,38,43),(0xaa15966ac176bef7b39c,38,45),(0x15a838b2b14fa2c42d756,38,49),(0x37044a66fdeb4d309c2e,38,54),(0xb9a20a0220de2d3a59a5,38,55),(0x2a4582677468adda1942,39,43),(0x1040477ba587132c3c21f,39,53),(0xbe61c0780f09a68588d4,39,55),(0x23bb7a490938208218bf,41,43),(0x6130d8d2d5d5413937b,41,47),(0xea59225b0cb1bc06bb8e,41,51),(0x3da3f4b215e41b2512daa,41,55),(0xb5f683b3d3ea9c97e77,42,43),(0x1a4fe842eafd65d3b8dec,42,45),(0x488b4c71b341bcfb06b,42,47),(0x776ee992cc75410dfe1,43,43),(0x29de2699c11f0247a98cf,43,51)]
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
theorem conclusion : AffineWireTree.Solves t2869 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2869

namespace W113Vega13.C04.N2870
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2870
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2870.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xbcd8c89bddfdfa14adf4,0x110020000111,[.raw 2 0x35fffd5 28 0x12f024b354b327d2d062b01261e1878170a10140f0a0d640c02ac17]⟩,⟨2,0x6d87160434cde5df059c,0x1110020000111,[.raw 2 0x15fffd5 25 0x12f020c040a350a321e31282d012b0528061c041812173c13]⟩,⟨2,0x9daf38166b2d637183a0,0x110010000211,[.raw 2 0x35f7ff5 25 0x12f022d363235022b02211220141802170215121204116915]⟩,⟨2,0xaa020c41317b057cee70,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0x14680c42ba3c990659540,0x120010000111,[.raw 2 0x37f7fd5 6 0x12f02013502]⟩,⟨2,0x262290f0b18fd8b564b24,0x1001010200110,[.raw 2 0x1f77fd7 12 0x1370201350132012f020008]⟩,⟨2,0xe32e6c12d5e2389ab768,0x1101001020011,[.raw 2 0x177dff5 12 0x130020c0401350131012f06]⟩,⟨2,0xba8b75c42ba42332c594,0x1111001020011,[.raw 2 0x157dff5 12 0x1350130012f020c08013102]⟩,⟨2,0x56448ce267ad7e3bc1ec,0x111021000011,[.raw 2 0x357dff5 8 0x12c020131020c04]⟩,⟨2,0x239819903d5e3e219d98,0x101001020011,[.raw 2 0x377dff5 12 0x1300201350131012f020c08]⟩,⟨2,0x324997d25c9db65d0d2c,0x110101011021,[.raw 2 0x35ddd7d 8 0x134020404013702]⟩,⟨2,0x18e5e00dbce7090245a60,0x120111100,[.raw 2 0x3fdf55f 8 0x13102012c020c04]⟩,⟨2,0x2a7d6b27f4ac327979a4,0x1010110101120,[.raw 2 0x1dd775f 25 0x14350f31142d012b5024021710160810020f1e0c3c15013002]⟩,⟨2,0xa90f05cfb4636f797a9c,0x110101010021,[.raw 2 0x35dddfd 16 0x1350130012f02240801370135013306]⟩,⟨2,0x3995ab72dfd1223fef88,0x100101211001,[.raw 2 0x37ddd7d 12 0x13202000401370135012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2870.length) := [(0x3d5988097e6cfaecb2e08,0,25),(0xbd65bf212fc80322ced30,12,26),(0x1fe41c09ceab712fe9068,12,27),(0x15c39b1f586927938d8f0,12,33),(0x2b43e197ca9d6e11fcd8,12,42),(0x14e1c6bdec5f6b5b4a42e,12,43),(0x1611f11eff9f322f8b6cc,13,40),(0x222f16c2581404f033d2,13,43),(0x121f465374eb0bba719d0,13,48),(0x1f904e410f8b12a19648c,13,53),(0xc4c371969410fbd1744c0,14,35),(0x6b7a7cc3efbe9ea3a7d70,14,36),(0x65be3b52b21524f39ef48,14,52),(0x17a9200216661389c6ad8,15,40),(0x19faa07adabdb18cca98,16,43),(0x220dbd51fcafeec4ae9f4,17,52),(0x3b1d06df3336d603392e8,18,35),(0x19018af89d1d92a870a88,18,36),(0x3f6d8bda7c0d529233c0,18,43),(0x13a802bd7bdb5ae5127c4,18,52),(0xae8cd9392753348eb9c,19,43),(0x10d8ec811e2145b9db70,21,45),(0xb0e7fe11f1980860b518,22,22),(0x10087386ab622199ab6a0,22,25),(0x2bc0ae270a71cf77aab20,22,45),(0x1b77678eae02e594f01b4,22,51),(0x200d61ca73e6c2255c1ac,22,52),(0x3fe59d63bcc2d13074d4,22,54),(0x4ca1e279cba11a7de4620,23,53),(0x961adba7d1554f8f7c58,24,25),(0x5eddcb09bd355efcfed58,24,36),(0x2eec8608448715faa0e8,24,43),(0xa10a9f3704a6fbc7b4b4,24,49),(0x68af9a11f36974cdb820,24,52),(0x382159528136eca0ea73c,24,53),(0x807179e42c3e2de4ed18,25,29),(0x19b081997681c136dbec8,25,40),(0x46e79ee9cbd96df584e8,25,47),(0x11dc9cfecf509047a46c4,26,52),(0xa789d30de707b3195b40,27,36),(0x2bd0eb9df1fbf5e5ef138,27,53),(0x22cac901f37c3618c6ba8,28,50),(0x1b947b96d70ea0b545a94,28,52),(0x7cb46ee6a91b0cd6008,29,43),(0x5f158a877fa5ae09fa74,29,50),(0x24faf3bcc068744d54f78,29,52),(0x5b2e7cd67145eb84e84,29,53),(0x285245934e7e745d97238,31,47),(0x13c94f35bca3c29786738,32,32),(0x2060ab16380a5bd8050d8,32,36),(0x2ff776ec082cee20c530,32,45),(0x2ccdb176b48e9dd8599d0,32,47),(0x1cef14577f5049703ca04,32,49),(0x392d907dcb373c6cceb60,33,36),(0xe8c1f0c015471edb6f38,33,49),(0x32a985a5f61cbc22d7d4,35,38),(0x81499178cab7b81cc04,35,39),(0x324997d25c9db65d0d2c,35,42),(0x1a3f24825444b113d6f8,36,42),(0x45bcb7efbfd3640ebb490,36,54),(0x7588c5c3c0ac21073922,38,47),(0x3aa7e3cb2de61e02d7da,38,53),(0x36ebf0c61200191185b,39,43),(0x60cb0882a017272fa32e,39,53),(0x438de5f720dedae1ca71e,40,45),(0x78d873066547101fe8e26,40,49),(0x27b78df1ec26a7e715f8,41,47),(0x4dfb26882d9501f634a,42,47),(0x757b2807fdd6257f96c,43,43),(0xac740032c55d80cce015,43,45),(0x1ce5ab058f916b309384,43,55),(0x1068fadbbac097d2dc804,45,53),(0x1042cf7d51317ce7dd5ae6,45,54),(0x2c8cd1976f833d7084a90,48,48),(0x4102bd0295d0a9239ba06,49,49),(0xd73ccc4566248bc9b842e,49,54),(0x2f87ec96a9314bb950fa4,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2870 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2870

namespace W113Vega13.C04.N2873
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2873
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2873.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,6214,0x110010001120,[.raw 2 0x35f7f5f 26 0x135023733042b5a240421121d12191a1716161e130e1201a515]⟩,⟨2,22470,0x1110010001120,[.raw 2 0x15f7f5f 13 0x135020c04012b012919281907]⟩,⟨2,0x199b2,0x110020000111,[.raw 2 0x35fffd5 21 0x12f02193519331932012b01270a181e170a0d4b11]⟩,⟨2,0x19b2b,0x110020001110,[.raw 2 0x35fff57 37 0x1350204d83401af3301af2f01af2e112a032905bc241e21018c1d461903e01746120adf19]⟩,⟨2,0x26d3b,0x110010002110,[.raw 2 0x35f7fd7 8 0x135020128020c04]⟩,⟨2,61541,0x1110010002110,[.raw 2 0x15f7fd7 8 0x135020c04012802]⟩,⟨2,82437,0x1011010200111,[.raw 2 0x1d77fd5 24 0x19347d337d2f012b052a0129281a4616320002ac13013202]⟩,⟨2,5940,0x11010200111,[.raw 2 0x3d77fd5 40 0x5a334089a3304a63114da2f079d2d312b1b2a0c290fb72805ee22461c06aa161883190132020c04]⟩,⟨2,19938,0x1011010200110,[.raw 2 0x1d77fd7 38 0x1c83401c8334b2f01c82d082b012a02270196240196227816141001960c03f4190132020004]⟩,⟨2,41867,0x1211010000111,[.raw 2 0x1d77fd5 10 0x12f020c020906013202]⟩,⟨2,45077,0x1011010100120,[.raw 2 0x1d777df 40 0x1c83401c8334b2f01c82d082b012a02270196240196227816141001960c03f41901300224020306]⟩,⟨2,62413,0x120111100,[.raw 2 0x3fdf55f 8 0x13102012c020c04]⟩,⟨2,9640,0x101001020011,[.raw 2 0x377dff5 10 0x130020131020c020a06]⟩,⟨2,29566,0x1101001020011,[.raw 2 0x177dff5 10 0x130020c040131020a04]⟩,⟨2,11386,0x1101111002,[.raw 2 0x3f5d57f 8 0x12802012f020c04]⟩,⟨2,20583,0x1001010121100,[.raw 2 0x1f7775f 12 0x13402030401300224020a06]⟩,⟨2,35845,0x100101011021,[.raw 2 0x37ddd7d 40 0x130022402030601c83401c8334b2f01c82d082b012a02270196240196227816141001960c03f419]⟩,⟨2,704,0x100101211000,[.raw 2 0x37ddd7f 24 0x1320219347d337d2f012b052a0129281a4616320002ac13]⟩,⟨2,72432,0x100101211001,[.raw 2 0x37ddd7d 38 0x13202000401c83401c8334b2f01c82d082b012a02270196240196227816141001960c03f419]⟩,⟨2,0x19172,0x1011010121100,[.raw 2 0x1d7775f 12 0x134020a0203060130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2873.length) := [(13128,0,0),(26326,0,1),(25880,0,2),(26191,0,3),(26349,0,4),(26311,0,5),(26237,0,6),(26192,0,7),(26293,0,8),(26374,0,9),(26305,0,10),(26308,0,11),(26262,0,12),(0x24ce6b,0,35),(0x3b9391,0,36),(13242,1,1),(26423,1,2),(26722,1,3),(25265,1,4),(25761,1,5),(27164,1,6),(26621,1,7),(25749,1,8),(26838,1,9),(26313,1,10),(25781,1,11),(26174,1,12),(14019,2,2),(26285,2,3),(25582,2,4),(26627,2,5),(24906,2,6),(25357,2,7),(26456,2,8),(25401,2,9),(25906,2,10),(26604,2,11),(25981,2,12),(13032,3,3),(26226,3,4),(26193,3,5),(26161,3,6),(26135,3,7),(26137,3,8),(26277,3,9),(26158,3,10),(26164,3,11),(26206,3,12),(0x2846e1,3,47),(0x2d209,3,52),(13417,4,4),(27249,4,5),(24843,4,6),(25475,4,7),(27111,4,8),(25875,4,9),(26331,4,10),(27331,4,11),(26468,4,12),(12864,5,5),(26934,5,6),(27221,5,7),(26244,5,8),(25787,5,9),(26269,5,10),(25521,5,11),(26316,5,12),(12977,6,6),(25217,6,7),(25957,6,8),(27428,6,9),(26271,6,10),(27104,6,11),(26306,6,12),(79826,6,47),(12478,7,7),(26469,7,8),(26730,7,9),(26206,7,10),(27393,7,11),(26251,7,12),(13280,8,8),(25695,8,9),(26245,8,10),(26187,8,11),(26324,8,12),(13551,9,9),(26369,9,10),(25822,9,11),(26256,9,12),(13157,10,10),(26340,10,11),(26278,10,12),(0x7bd85c,10,36),(12709,11,11),(26314,11,12),(13126,12,12),(0x1765d9,12,18),(0xb238d,12,32),(0x2b1e2,12,43),(0x1fc9a,12,48),(0x545ae,12,49),(62258,13,22),(0x2fbf9,14,22),(0x247f9,14,25),(0xe5602,14,36),(84760,14,53),(0x75877,15,53),(30823,16,43),(0x38f9d,18,48),(46644,18,52),(3536,19,43),(0x411b8,21,51),(0x4b14b,21,53),(0x62e21,22,23),(0x102a81,22,47),(0xa4c6e,22,51),(0x6f073,22,52),(0xd3f17,22,53),(46490,23,23),(0x4757f,23,24),(0xba9ec,23,36),(0x74f43,23,51),(0x9ecf3,24,35),(0xc3201,24,36),(10679,24,43),(0x9a084,24,51),(0x6b965,24,53),(5057,25,43),(0x1af73,25,47),(0x49626,25,51),(0x20b89,27,53),(90281,29,48),(0x2fe9c,29,51),(0x1b60a,29,53),(0x2821c,32,32),(0x3380f,33,53),(15653,34,43),(0xe11b6,35,40),(0xc7f75,35,47),(0xaeea9,36,40),(65049,36,43),(0x1c4ca9,36,47),(0xbc798,36,52),(0x1da8d,40,52),(1191,41,43),(58,42,43),(864,43,43),(41316,43,45),(45154,43,52),(0x35ae0,45,47),(0xaa445,45,51),(0x17ab9a,47,48),(0x1e9851,47,51),(0x7e5a1,47,53),(72513,48,48),(0x5df8a,49,51),(0x377c5,51,51),(0x45e2f,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(821,![2,-10,18,2,27,-29,36,40,-7,-11,2,-34,0]),(326,![9,33,-32,9,40,-32,-37,-2,11,13,9,-14,0]),(216,![3,32,-29,3,-37,-11,35,5,-25,40,3,-8,0])]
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
theorem conclusion : AffineWireTree.Solves t2873 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2873

namespace W113Vega13.C04.N2875
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2875
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2875.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,27861,0x110010000112,[.raw 2 0x35f7fd7 10 0x12f0201360135013206]⟩,⟨2,0x27b6e,0x110020000111,[.raw 2 0x35fffd5 31 0x12f024b334b327d2d062b01261e1878170a10140f0a0d640c01960302ac19]⟩,⟨2,0x29bcb,0x210010000111,[.raw 2 0x3df7fd5 29 0x12f020f360f331e32192d012b0618161202110210040f020d140c3c19]⟩,⟨2,66219,0x1210010000111,[.raw 2 0x1df7fd5 23 0x12f020c0432321930192d012b0127141c14180a126411]⟩,⟨2,0x19e34,0x1011010200110,[.raw 2 0x1d77fd7 38 0x1c83401c8334b2f01c82d082b012a02270196240196227816141001960c03f4190132020004]⟩,⟨2,0x19fc6,0x1011010100120,[.raw 2 0x1d777df 42 0x1c83401c8334b2f01c82d082b012a02270196240196227816141001960c03f419013601320130022408]⟩,⟨2,0x1f8f9,0x1000120111100,[.raw 2 0x1fdf55f 8 0x131020c04012c02]⟩,⟨2,90619,0x101001020011,[.raw 2 0x377dff5 10 0x130020131020c020a06]⟩,⟨2,50168,0x100101010021,[.raw 2 0x37dddfd 36 0x1300224047d367d3302ac3201fa2d0c2b0226321801f0161414320f140d01fa0c04d819]⟩,⟨2,32181,0x100101011021,[.raw 2 0x37ddd7d 42 0x1360132013002240801c83401c8334b2f01c82d082b012a02270196240196227816141001960c03f419]⟩,⟨2,38409,0x1010110101120,[.raw 2 0x1dd775f 41 0x2de3602ac3302933202933101fa2d0b2b012708fe240a20141901d216018c1003c20c07841b013002]⟩,⟨2,19171,0x100101211001,[.raw 2 0x37ddd7d 38 0x13202000401c83401c8334b2f01c82d082b012a02270196240196227816141001960c03f419]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2875.length) := [(1484,0,0),(1627,0,1),(1959,0,2),(2466,0,3),(3587,0,4),(2119,0,5),(2213,0,6),(1882,0,7),(2587,0,8),(2617,0,9),(2815,0,10),(2281,0,11),(0x43da5e,0,12),(1166,1,1),(3230,1,2),(2475,1,3),(2470,1,4),(2266,1,5),(2272,1,6),(2201,1,7),(2546,1,8),(2514,1,9),(2956,1,10),(2124,1,11),(2500,1,12),(1126,2,2),(2485,2,3),(1072,2,4),(2648,2,5),(2350,2,6),(2705,2,7),(2444,2,8),(2316,2,9),(1946,2,10),(2832,2,11),(2494,2,12),(0x51943a,2,36),(1129,3,3),(2481,3,4),(2232,3,5),(2287,3,6),(2234,3,7),(2317,3,8),(2260,3,9),(2235,3,10),(2237,3,11),(2240,3,12),(0x31082,3,32),(25944,3,43),(0x1d5ef,3,54),(1406,4,4),(2200,4,5),(1824,4,6),(1569,4,7),(2701,4,8),(2737,4,9),(2268,4,10),(3070,4,11),(2465,4,12),(1078,5,5),(2825,5,6),(2785,5,7),(1880,5,8),(1907,5,9),(2538,5,10),(2655,5,11),(2281,5,12),(927,6,6),(1877,6,7),(2733,6,8),(2776,6,9),(2348,6,10),(2180,6,11),(2289,6,12),(0x19fad6,6,34),(895,7,7),(2659,7,8),(2677,7,9),(2777,7,10),(2467,7,11),(2241,7,12),(902,8,8),(1848,8,9),(2290,8,10),(2583,8,11),(2262,8,12),(936,9,9),(2292,9,10),(2632,9,11),(2284,9,12),(564,10,10),(1680,10,11),(2214,10,12),(0xd7ea1,10,47),(318,11,11),(2241,11,12),(0x34ac5d,12,12),(0xb2b69,12,18),(0x142a48,12,32),(0x199b3,12,43),(0xb8204,12,47),(0x9aecb,12,52),(0x1ed267,12,53),(6187,13,43),(0x3fcaf,13,54),(0x4b73d,14,35),(2075,15,43),(11284,16,43),(33412,17,43),(0x98e3e,18,50),(0x3a6da,21,35),(0x34c46,21,45),(0x2693d,22,35),(0x931a3,23,51),(0x2c544,23,54),(0xc2018,24,35),(1269,25,43),(0x51879,25,54),(36880,26,54),(0x6d761,27,36),(61976,28,36),(0x89ca4,30,54),(11998,31,54),(93794,32,34),(0x4d03c,32,35),(0xaae27,32,45),(0x4bec8,32,49),(0xc853e,32,50),(0x930d6,33,36),(0x6e84a,34,50),(51965,35,42),(6820,35,43),(0x26cee1,35,47),(0xf6bfb,35,52),(0x10c330,35,53),(8352,36,38),(3409,36,41),(0xdedc4,36,46),(0x150536,36,47),(0x1f6eb6,36,49),(0x10b8a8,36,51),(0x25eb91,36,52),(24035,38,54),(378,39,43),(125,39,51),(277,43,43),(57970,43,45),(14073,43,50),(48150,43,51),(0x313f2,45,46),(0xa27b4,45,47),(0x44ec6,45,51),(0x112bee,45,53),(54730,45,54),(80181,46,51),(0xd3aa5,47,50),(0x30e52,47,51),(0x43d42,48,48),(41303,49,51),(0x2320f,49,54),(0xa391f,50,51),(0x1b68d9,50,53),(0xf81b7,50,54),(0x1d38d,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(535,![8,17,-22,0,-40,19,-32,-32,22,22,-4,21,0]),(969,![31,13,-8,0,40,-20,-13,-24,2,2,-2,1,0]),(2026,![12,12,-17,0,-1,11,2,18,3,3,-40,-26,0]),(2312,![14,22,-19,0,-13,-16,16,16,-21,-21,-6,40,0])]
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
theorem conclusion : AffineWireTree.Solves t2875 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2875

namespace W113Vega13.C04.N2877
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2877
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2877.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3f691,0x110020000111,[.raw 2 0x35fffd5 35 0x12f027d3301af3201fa2d0c2b0226321801f0171414320f140d01fa0c01fa0304d819]⟩,⟨2,0x1b2a7,0x210010000111,[.raw 2 0x3df7fd5 29 0x12f020f330f32192d012b0618161202110210040f020d140c1e033c19]⟩,⟨2,6449,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x260e6,0x1011010200110,[.raw 2 0x1d77fd7 41 0x1fa3603a93403c23302c52f03902d112b022a32220a1902ac166e14321004a60c09c91b0132020004]⟩,⟨2,7501,0x110101000211,[.raw 2 0x35ddff5 10 0x137020a040134020304]⟩,⟨2,0x1cf3e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x131020c04012c02]⟩,⟨2,2277,0x1001101111002,[.raw 2 0x1f5d57f 8 0x128020c04012f02]⟩,⟨2,461,0x120111100,[.raw 2 0x3fdf55f 8 0x13102012c020c04]⟩,⟨2,55644,0x100101010021,[.raw 2 0x37dddfd 37 0x1300224047d3301af3201fa2d0c2b0226321801f0161414320f140d01fa0c01fa0304d819]⟩,⟨2,39605,0x100101011021,[.raw 2 0x37ddd7d 43 0x130022402030601fa3603a93403c23302c52f03902d112b022a32220a1902ac166e14321004a60c09c91b]⟩,⟨2,54159,0x101001020011,[.raw 2 0x377dff5 10 0x130020131020c020a06]⟩,⟨2,23265,0x1101001020011,[.raw 2 0x177dff5 10 0x130020c040131020a04]⟩,⟨2,1555,0x1101001021011,[.raw 2 0x177df75 14 0x130020c02030601330131012f06]⟩,⟨2,62390,0x1011010100120,[.raw 2 0x1d777df 43 0x1fa3603a93403c23302c52f03902d112b022a32220a1902ac166e14321004a60c09c91b01300224020306]⟩,⟨2,36375,0x1000120110100,[.raw 2 0x1fdf5df 10 0x134022404012c020304]⟩,⟨2,24028,0x1000110120100,[.raw 2 0x1fd77df 12 0x1340224040130020a020306]⟩,⟨2,40552,0x100101210001,[.raw 2 0x37dddfd 39 0x1350132012f067d3301af3201fa2d0c2b0226321801f0161414320f140d01fa0c01fa0304d819]⟩,⟨2,273,0x100101211001,[.raw 2 0x37ddd7d 41 0x13202000401fa3603a93403c23302c52f03902d112b022a32220a1902ac166e14321004a60c09c91b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2877.length) := [(2655,0,0),(4288,0,1),(2382,0,2),(3370,0,3),(4679,0,4),(2290,0,5),(3430,0,6),(2566,0,7),(3641,0,8),(3690,0,9),(2314,0,10),(3068,0,11),(3316,0,12),(0x14c329,0,35),(0x698752,0,36),(0x2105b5,0,45),(0x35625c,0,50),(2493,1,1),(2992,1,2),(3190,1,3),(2655,1,4),(2825,1,5),(3432,1,6),(3446,1,7),(3032,1,8),(3950,1,9),(2486,1,10),(2702,1,11),(3354,1,12),(1830,2,2),(3380,2,3),(2805,2,4),(3923,2,5),(3442,2,6),(3758,2,7),(3344,2,8),(3040,2,9),(4134,2,10),(3552,2,11),(3552,2,12),(1678,3,3),(3507,3,4),(3345,3,5),(3352,3,6),(3336,3,7),(3341,3,8),(3349,3,9),(3394,3,10),(3376,3,11),(3345,3,12),(0x2d5c4,3,32),(40468,3,38),(0x747d0,3,47),(0x11b16e,3,49),(2787,4,4),(3302,4,5),(3285,4,6),(2979,4,7),(3618,4,8),(3264,4,9),(2721,4,10),(2957,4,11),(3512,4,12),(1881,5,5),(2837,5,6),(2581,5,7),(3746,5,8),(2758,5,9),(4219,5,10),(4309,5,11),(3297,5,12),(2266,6,6),(4884,6,7),(3060,6,8),(3488,6,9),(3098,6,10),(2194,6,11),(3294,6,12),(2587,7,7),(3550,7,8),(3096,7,9),(4230,7,10),(2032,7,11),(3283,7,12),(1556,8,8),(3759,8,9),(2662,8,10),(2896,8,11),(3352,8,12),(1744,9,9),(3596,9,10),(3242,9,11),(3285,9,12),(2151,10,10),(3110,10,11),(3314,10,12),(0x2871e2,10,36),(0x1f92f8,10,45),(2656,11,11),(3288,11,12),(1642,12,12),(0x4a32a,12,13),(0x56a18,12,19),(0x6b7b4,12,21),(0x326fd,12,27),(0xd6305,12,33),(0x20bd7,12,46),(0xddc1a,12,47),(0x73524,12,48),(12713,13,43),(0x113d54,14,35),(0xa793d,14,36),(10752,16,43),(51633,21,45),(81207,22,22),(0x1875a,22,25),(0x24a72,22,35),(18696,22,45),(0x28853,22,47),(0x7356a,24,35),(0x137500,24,36),(17799,24,43),(48905,25,51),(5458,28,36),(1995,29,43),(0xfcfaa,32,36),(71218,32,45),(0x2629e,32,50),(0x6750c,33,36),(10176,33,43),(0x2e0d5,35,47),(0x80761,35,51),(0x58dc0,35,52),(8182,36,43),(0x9ca23,36,47),(0x3464c,36,51),(0x227825,36,52),(683,38,43),(2987,39,43),(0x521e1,40,45),(0x40f99,40,54),(509,43,43),(28042,43,45),(9482,43,51),(24107,43,54),(0xa1913,45,47),(0x7519a,45,51),(0x5bd71,45,55),(0x181dd0,47,47),(0x10c0bc,47,50),(0x344bf,47,55),(0x10e49e,49,51),(0x2eeb5,50,55),(0x51185,53,54),(0x23c05,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(193,![9,2,-10,0,-13,18,-37,-40,3,11,-10,30,0]),(171,![40,27,-22,0,-14,-14,4,-1,24,11,-9,-24,0]),(14054,![1,1,0,0,4,-2,0,3,0,0,0,-4,0]),(1185,![20,-2,3,0,40,-2,-16,-32,-8,-11,-10,22,0]),(461,![40,34,-35,0,-22,-33,25,0,-3,13,-39,15,0]),(235,![10,-15,5,0,-5,31,-21,11,-26,20,-40,-14,0]),(0x26ea8,![1,1,-1,0,0,0,0,-4,0,0,0,3,0]),(1223,![40,22,-18,0,22,-18,3,-1,12,12,-21,-34,0]),(861,![6,17,-7,0,-17,-16,7,8,-4,12,40,-2,0])]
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
theorem conclusion : AffineWireTree.Solves t2877 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2877

namespace W113Vega13.C04.N2878
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2878
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2878.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xb37429e2562a6fdef6d8,0x210010000111,[.raw 2 0x3df7fd5 32 0x12f0201963702ac32192d062b0b273c1d3c1801b4123c11320d02de0c05ee17]⟩,⟨2,0xdf2bc4580bb6155c518,0x110020000111,[.raw 2 0x35fffd5 32 0x12f02323719334b32322d042b0327012632240a211e185a17140d320c01fa1b]⟩,⟨2,0x5053e59916bde076d248,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020135020304]⟩,⟨2,0x20dc0fa0b2ac11cda86c,0x1210010000111,[.raw 2 0x1df7fd5 23 0x12f020c0432321930192d012b0127141c14180a126411]⟩,⟨2,0x598085b46b559025753c,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x259d75903a8f0b37c4c0,0x201101111000,[.raw 2 0x3f5d57f 23 0x32321930192d012b0127141c14180a126411012f020c04]⟩,⟨2,0x174d47beea25ec53b58,0x1001101111002,[.raw 2 0x1f5d57f 8 0x135020304012f02]⟩,⟨2,0x4702b34e85798f1baed4,0x1101111200,[.raw 2 0x3f5d57f 13 0x12b192801261907012f020c04]⟩,⟨2,0xb76bb98ab3e5b2d5d1e0,0x1011010200110,[.raw 2 0x1d77fd7 13 0x1937012b012a19070132020004]⟩,⟨2,0x4165154bf376eed07658,0x1011010201110,[.raw 2 0x1d77f57 28 0x3c237122b0529172705263221321a01e61608811101350132012f06]⟩,⟨2,0x250009a25543d4ed3094,0x200101111000,[.raw 2 0x3fdd57f 10 0x13202012f020c020906]⟩,⟨2,0x17a7b2be49cf235b4ca0,0x100101211000,[.raw 2 0x37ddd7f 28 0x13202323532340533372f022b022a0229121d50161215120f01fa17]⟩,⟨2,0x77df6f1ea15d7059bb0,0x100101210000,[.raw 2 0x37dddff 25 0x13602012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x1a651d3e07e1a28ec248,0x120111100,[.raw 2 0x3fdf55f 8 0x13102012c020c04]⟩,⟨2,0x81f198e889568881a8,0x1000120110100,[.raw 2 0x1fdf5df 10 0x134022404012c020304]⟩,⟨2,0x8f49ffe31e40367b9e94,0x1000120111100,[.raw 2 0x1fdf55f 8 0x131020c04012c02]⟩,⟨2,0x1c22a73adabd5d3b93fc,0x101001020011,[.raw 2 0x377dff5 21 0x130020a37052f142402210220041802150a0c0f11]⟩,⟨2,0x690069362baca9a73a48,0x1101001020011,[.raw 2 0x177dff5 10 0x130020c040131020a04]⟩,⟨2,0x331bcd0e8d0e4e59740,0x1001010121100,[.raw 2 0x1f7775f 12 0x13402030401300224020a06]⟩,⟨2,0x2b9baea947f5e285d574,0x100101210001,[.raw 2 0x37dddfd 28 0x1350132012f0603c237122b0529172705263221321a01e616088111]⟩,⟨2,0x26dfd5536d601b56ffa0,0x100101020111,[.raw 2 0x37ddfd5 31 0x1e360a350f301e2f022b28241021021d0a18081708120a0e020d411b013702]⟩,⟨2,0x15da1e78083014104640,0x100101010021,[.raw 2 0x37dddfd 26 0x13002240403c237122b0529172705263221321a01e616088111]⟩,⟨2,0x5271ce9cb4c949584c64,0x100101020110,[.raw 2 0x37ddfd7 15 0x1930012b0126322419090137020004]⟩,⟨2,0x13617abc8984ccffc2d4,0x1011010121100,[.raw 2 0x1d7775f 21 0xa3705340221022002180216020e0f0f0130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2878.length) := [(0x37ee82359ff2202be6b70,3,13),(0x23f9b2c77832cc44aa98,3,29),(0x1e2152346d99fc40071c,3,38),(0xda125dbc0d5b52a034,3,41),(0x189443a8911a0c4b6658,6,29),(0x2d9403d3db6f29b182a78,12,25),(0x53257be8473b35e24a20,12,29),(0x2adf100ecd01288dd6d6,13,43),(0x40e19ec9193cbbdcc8028,14,36),(0xd3034316b7c4c2c269a,14,43),(0x3aab4778efbe7c79a8508,14,45),(0x18f82313d04c396bf27fc,14,55),(0xb6913cf2fc490907a64,17,43),(0x1746487e2e8fa582e8580,18,18),(0x226fb99cfe0b2ef60700,18,43),(0xeccd065ec30abaa56de,19,43),(0x442c28ca21870921d878,20,22),(0x750892fd08fe67165644,20,40),(0xf88d3b4ed7a63afdca0,20,43),(0x38e15730ccdfca4b72b0,21,24),(0x16f916ba6054cea073ca8,21,36),(0x176b74034923fe36e158c,21,47),(0x90099c04f1c0b5b610,22,25),(0x28c90558ec50e21786ea8,22,36),(0x66cd6e11d4d9fc686848,22,45),(0x23a01c7a754c8e3a490a4,22,55),(0x7b85c796b2d350f786f0,23,23),(0x4a6255efea2865bb912,23,43),(0x1e6719f4b45f5829d66cc,23,53),(0xaee29bcfd9ce0e614410,23,55),(0x91bd3aa746a89ff886c0,24,32),(0x5ea93b0523457e7d4c958,24,36),(0x173670436ec79c21397c,24,43),(0x5a4c0ce195d60d5bac80,24,51),(0x11f5f21604e728c6b7ef4,24,54),(0x227b00dc19f8d20ab40f0,24,55),(0x269ab62f0efad5a0af48,25,29),(0x4425bd4ac42c89d2104,25,51),(0xc37360ee9a53d3d72560,27,36),(0x10eb50d6343d31f00dff0,28,50),(0x830975ad22e6d7400df4,28,54),(0x7a579b4255c265067bd8,29,35),(0x7f8d8dcaad95f7aaf00,29,43),(0xd3631a11f564671fa850,29,50),(0x7ef338d9ff74e68cd0a4,29,51),(0xb8c0ed2282ec4ad095b0,29,53),(0x2004522ba5e24dd0d8e94,29,55),(0x1731ae2f433eee117b67c,31,47),(0xe22a8f863b2498b5050c,31,55),(0x364082d328b38164dc58,32,32),(0x748693b8b840c41d308,32,38),(0x2d6e90d244fc8c3ba0c,32,47),(0x616123d6f0ca5f9983b78,33,36),(0x9e8b115f2b551328478,33,43),(0x278b480ca2217a5e5ad4,33,45),(0x80580d95dfec2c8aa1c8,36,38),(0x2d7a33bb51ffee8d3db8,36,40),(0x5f8d4151ba7cb6dfd78,38,55),(0x4a017030d15e1988017,39,43),(0x35522dc20f284b17472,39,47),(0x85b8cf0235cc52b0c483c,40,45),(0x236ae5a4c2e82bffd42,43,43),(0xcfe30e563708b3be829,43,51),(0x3f40b7d1f7cdf637afd0a,45,51),(0x243efc437eb98c78953f0,47,50),(0x18e073023d44f961e0682,50,51),(0xb945a7311aefb83481dc,51,55),(0x1411a2da552f2b4f79de6,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2878 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2878

namespace W113Vega13.C04.N2880
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2880
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2880.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3610f7deb6108f2bc6eaa,0x1210010000111,[.raw 2 0x1df7fd5 23 0x12f020c0432321930192d012b0127141c14180a126411]⟩,⟨2,0x36376aeea47543ac44d06,0x110010000211,[.raw 2 0x35f7ff5 13 0x12f02012b19280126320c1909]⟩,⟨2,0x3a1ebb69a0d7271e65ec4,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0x5261a8204b16a91c53aa4,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x28e014c596a978a4fc1a8,0x111021000011,[.raw 2 0x357dff5 8 0x12c020131020c04]⟩,⟨2,0x284ab11fdcca7aafe776,0x1110020000111,[.raw 2 0x15fffd5 36 0x12f020c041933373201873101dc2d012b6e280c210c200c19221842170c14320302ca1b]⟩,⟨2,0x4fdbcde03427fc2f6a20,0x1111021000011,[.raw 2 0x157dff5 8 0x12c020c04013102]⟩,⟨2,0x26212d57ff4529f637c04,0x1110010200110,[.raw 2 0x15f7fd7 35 0x7d337d3202f72f7d2d062b01271925642403902364223218281005ee0c03901b012802]⟩,⟨2,0x2edbf3b87be6ad1129374,0x110010200110,[.raw 2 0x35f7fd7 40 0x19633019632193103c22f01962d072b02271925642403c2230196223218281003db1b0128020c04]⟩,⟨2,0x194935ba09b37253af738,0x101001020011,[.raw 2 0x377dff5 10 0x130020131020c020a06]⟩,⟨2,0x313ef5d58254323638b60,0x1101001020011,[.raw 2 0x177dff5 10 0x130020c040131020a04]⟩,⟨2,0x133d024349a2736b9297c,0x1111001020011,[.raw 2 0x157dff5 10 0x130020c020a06013102]⟩,⟨2,0x24eabd4fcf89744d545a6,0x1011010101120,[.raw 2 0x1d7775f 33 0x4b334b327d2d062b01261e1878160a10140f0a0d640c01960302ac190130022404]⟩,⟨2,0x16577fee6dde746bc32f0,0x120111100,[.raw 2 0x3fdf55f 8 0x13102012c020c04]⟩,⟨2,0x9f11fc9fe99bd585c48,0x10110101120,[.raw 2 0x3dd775f 33 0x2834193341310f2f192d012b282414230a22021e0e160a140210551b0130020c04]⟩,⟨2,0x16746e26f6d91fd0d739a,0x1010110101120,[.raw 2 0x1dd775f 40 0x4b3502ac3302933101fa2d0b2b012708fe240a20141901d216018c1003c20c04a60307841b013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2880.length) := [(0x187c4befc55c3893374ac0,10,32),(0x129e977273dab09d3be03c,12,33),(0x22fcd783b0c23b07dd128,13,32),(0x153ff2e99498ee591ab2,13,43),(0x6e3b50dd3b259e5e53d4c,13,52),(0x3626e834ace2cb3cdd782,13,53),(0x14cb6fb2f1332733cc58e,14,43),(0xd468b7a57de004114250,15,32),(0x531496b6a68341cd33728,15,35),(0x34e01606c289296e0fa90,15,40),(0x11fcf2d394877955c51ba,15,43),(0xbf976ea322e765540ffb4,15,47),(0x3ee22fd6ec5850438ded2,15,53),(0xded6230e20b8228fdc7a,16,43),(0x1161146d94b063fbeeb54,16,47),(0x98823f3995d0a629db64,17,43),(0x76853d518fcc6129e47e8,17,52),(0x12f2dfab7eccf5a1300f98,18,35),(0x11fb86c1165cce1d47cf08,18,50),(0x677c1cbc3821e466526a,19,43),(0x1c68abad2717ff8cc7ecc,19,52),(0x2f4e2db08e4bcf15356f0,21,36),(0x2d06bc9f55e02d37f23da,21,49),(0x5ac2b34027b71cf239e78,22,35),(0x347527d2153afd790497e,22,53),(0x2956e0e6cbf0c62db37714,23,36),(0x34d662ea0ad24cd66952,23,45),(0x11399876b8555049476aca,23,49),(0x6fb0d0393c7a509995518,23,51),(0x1798db916840061323261e,24,51),(0x44cd2a583feedffdb2a5c,25,25),(0x388faa0df9c6a63d26fe2,25,46),(0x17fad33e793965b5901cf2,25,53),(0x3d96050e1d2f9fd99c73c,28,35),(0xda566449151d4179c738c,28,52),(0x8bb9ece2fa93e45a4abe,29,43),(0x18fdf31f354206435d5d6,30,47),(0x41094f5578f9d57dd8090,30,51),(0xaa24877367aa681d5936a,30,53),(0xd4236749e487f833349fe,31,51),(0xfa3bffd060bd46e9ed5f8,31,53),(0x19bc708e898d72920a78,32,32),(0xd891e4deef3f3d3047ed0,32,45),(0x1c95e5eea9e90d083b3a42,32,47),(0x143134a06cb8825f2b0676,32,49),(0x14924cc23e6019234e86e0,32,50),(0x7e91649c9dabedcc4a78,32,53),(0x61310bb6c43ee42e849f8,33,35),(0x12f531de27d894c0a3b78c,33,47),(0x2aaa38015187c44f4c950,33,52),(0xb45d441469242e17d010,34,40),(0x22ce6b76d82f42439181a,35,38),(0x119899d99ad1e4a18bb40,35,39),(0xb8e84081f20b5759d86a,35,41),(0x1b18e43cc3fe07a2dd3f4,35,42),(0x1d744e84f1256469ff00c,36,38),(0xdee5f00e3adbadfb0cf2,36,42),(0xd61eefecb6a11c30e4ae,36,43),(0x9aab7a1866365645e1,38,43),(0x230a818142536dd6a28e6,38,51),(0x168d14f1bf4bdf7ca7f5b,38,53),(0x7469bddbcf9084532733,39,52),(0x260bb0ad1a8eade1bf743b,40,45),(0x27b7754d24e5939b23f6b,41,47),(0x15093cbe7cfafa113f010,41,51),(0xe139f6ef37b0a214fad2,41,52),(0x57ea6bd9cbc8d7c7f1ac,42,52),(0x7c8199855a0474c4327,43,43),(0x1432641d0f444d8407a84,43,45),(0x27017b90a72e45bd05e94,43,50),(0x285e7d203f5572177e8bd6,45,46),(0xf72e94390b7aee5b280a,45,51),(0xc749469f213b071a6657a,48,48),(0x2ccc2abe8428ed96630c73,48,51),(0x1ff32bfd2a24d468a46fdd,49,53),(0x14cf88c6f923fdbf5f9656,50,51)]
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
theorem conclusion : AffineWireTree.Solves t2880 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2880

namespace W113Vega13.C04.N2881
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2881
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2881.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,46195,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x1c7d6,0x110020000111,[.raw 2 0x35fffd5 30 0x12f02323419331932322d022b022614191e1828170a0f320c3203019619]⟩,⟨2,13042,0x110020001111,[.raw 2 0x35fff55 23 0x12f02030405350533052d0a24021904180217020e0f11]⟩,⟨2,82184,0x1210010000111,[.raw 2 0x1df7fd5 23 0x12f020c0432321930192d012b0127141c14180a126411]⟩,⟨2,72795,0x1110020000111,[.raw 2 0x15fffd5 36 0x12f020c041933373201873101dc2d012b6e280c210c200c19221842170c14320302ca1b]⟩,⟨2,0x2536a,0x1011010200110,[.raw 2 0x1d77fd7 34 0x28354633412f3c2d032b0a2514230a2202191a182c1602106e0c018c1b0132020004]⟩,⟨2,0x1df39,0x111001020011,[.raw 2 0x357dff5 10 0x130020a040131020c04]⟩,⟨2,59227,0x1110210000110,[.raw 2 0x15f7fd7 39 0x2933504a63402933307842f02ac2d0c2b012701266424141d02de180a100eba0c058a1b012802]⟩,⟨2,6658,0x120111100,[.raw 2 0x3fdf55f 8 0x13102012c020c04]⟩,⟨2,0x2fb95,0x1000120111100,[.raw 2 0x1fdf55f 8 0x131020c04012c02]⟩,⟨2,36292,0x100101010021,[.raw 2 0x37dddfd 33 0x1300224044b334b327d2d062b01261e1878160a10140f0a0d640c01960302ac19]⟩,⟨2,54708,0x100101011021,[.raw 2 0x37ddd7d 36 0x130022402030628354633412f3c2d032b0a2514230a2202191a182c1602106e0c018c1b]⟩,⟨2,41620,0x100101211001,[.raw 2 0x37ddd7d 34 0x13202000428354633412f3c2d032b0a2514230a2202191a182c1602106e0c018c1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2881.length) := [(5616,0,0),(10245,0,1),(9664,0,2),(10531,0,3),(11042,0,4),(10343,0,5),(10163,0,6),(10312,0,7),(10395,0,8),(10657,0,9),(10046,0,10),(10690,0,11),(10532,0,12),(0x64357,0,45),(0x26320e,0,50),(4356,1,1),(8981,1,2),(11216,1,3),(10893,1,4),(11014,1,5),(10868,1,6),(11197,1,7),(11184,1,8),(11088,1,9),(11019,1,10),(10919,1,11),(11137,1,12),(4880,2,2),(11030,2,3),(10216,2,4),(11101,2,5),(11136,2,6),(11190,2,7),(11066,2,8),(10811,2,9),(11224,2,10),(10790,2,11),(10999,2,12),(5079,3,3),(10326,3,4),(10195,3,5),(10239,3,6),(10186,3,7),(10179,3,8),(10236,3,9),(10211,3,10),(10193,3,11),(10203,3,12),(0x41b78,3,15),(0x1d942,3,17),(24268,3,23),(0x33c03,3,24),(0xc93b0,3,31),(0x70195,3,36),(30731,3,38),(5590,4,4),(10151,4,5),(9772,4,6),(10126,4,7),(10484,4,8),(10487,4,9),(10382,4,10),(10244,4,11),(10335,4,12),(5384,5,5),(9795,5,6),(9497,5,7),(10041,5,8),(10226,5,9),(10530,5,10),(10642,5,11),(10189,5,12),(5776,6,6),(11364,6,7),(10353,6,8),(10101,6,9),(10044,6,10),(9844,6,11),(10235,6,12),(0xc4e39,6,51),(5722,7,7),(10480,7,8),(10111,7,9),(10120,7,10),(9530,7,11),(10202,7,12),(5235,8,8),(10189,8,9),(10564,8,10),(9829,8,11),(10199,8,12),(5157,9,9),(10206,9,10),(10351,9,11),(10241,9,12),(5755,10,10),(9680,10,11),(10252,10,12),(0x1d27df,10,36),(78088,10,52),(5476,11,11),(10253,11,12),(5105,12,12),(0x7de83,12,13),(0xd5732,12,21),(0x2c367,12,22),(0xb6e2e,12,25),(0x329fcb,12,35),(44098,12,39),(15616,12,43),(0x1fc639,12,48),(0xb618a,12,52),(28378,13,22),(14002,13,43),(62726,13,52),(0x90262,14,35),(0xb5080,14,36),(4387,14,43),(5543,14,49),(0x3440d,14,52),(17562,16,43),(6321,17,43),(0x46a5f,21,47),(0xe9b02,22,36),(0x3aa54,22,45),(0x4f548,22,47),(0x3612c,22,49),(88426,23,24),(46464,23,49),(6248,24,25),(0x90635,24,35),(20602,24,43),(0x6f902,24,52),(62195,25,47),(17587,29,43),(0x7135e,29,52),(0x93957,32,34),(0x5eeff,32,45),(38523,32,50),(0x1bdb0,32,51),(0x74b2f,32,52),(38810,32,53),(81469,33,34),(0xd9a22,33,35),(49165,33,52),(0x27fb04,35,47),(0x4f3c9,35,48),(0x33f02,35,51),(57170,36,43),(2486,38,43),(1529,39,43),(0x1c3ab,40,49),(0x12b3e5,40,53),(1201,43,43),(14611,43,45),(0x1dcf68,45,47),(0xe79f7,45,51),(0x3aac1,46,51),(0x349f7,47,47),(0xe4b0c,47,52),(0x50d5f,47,53),(41827,48,48),(0x7a72f,48,52),(0x1919b6,49,51),(0x3743c,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1039,![12,2,-8,0,12,18,-39,-40,-10,5,-3,23,0]),(1060,![18,19,-11,0,40,-24,-19,9,16,5,10,-27,0]),(0xa8139,![1,2,-2,0,-2,1,1,0,-3,4,1,-2,0]),(103,![16,4,-9,0,3,-14,7,7,-9,2,-40,12,0])]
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
theorem conclusion : AffineWireTree.Solves t2881 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2881

namespace W113Vega13.C04.N2883
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2883
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2883.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x333ec0127e2b80f7fb90,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x170f56d27882c407a60,0x210010000111,[.raw 2 0x3df7fd5 23 0x12f020a310530052d14240a230220061802120a030a13]⟩,⟨2,0x1d9cbe2e36413e96e3e0,0x110001000211,[.raw 2 0x35fdff5 24 0x13202012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x353496002b782c9b4a28,0x110002000111,[.raw 2 0x35fffd5 21 0x132020531052d0a2402200219041802170a030a11]⟩,⟨2,0x8dbec804cb9c8706288,0x1211001000011,[.raw 2 0x1d7dff5 23 0x1310205300a2f052d14240a230220061802120a030a13]⟩,⟨2,0x2741dd4c691f19ad2090,0x1112001000011,[.raw 2 0x15fdff5 25 0x13102232f1e2d012b3c280220021e021d021a1e180a0f4615]⟩,⟨2,0x4374b14583caf509e9a8,0x101001010021,[.raw 2 0x377ddfd 32 0x13002192d012b01962428230220021908180c160c14020f320c280a3203501b]⟩,⟨2,0x9463f963e8a287b68a8,0x1110010200110,[.raw 2 0x15f7fd7 27 0x1931142f142d012b05253c2446230a220a18080f1e0c2d17012802]⟩,⟨2,0x110b22a1b12495e9be38,0x1110210000110,[.raw 2 0x15f7fd7 32 0x2a23101912f01912d062b04d824041d781806103c0f060e020d02b617012802]⟩,⟨2,0xbae70027d6f9a11bda0,0x1010110101120,[.raw 2 0x1dd775f 32 0x192d012b01962428230220021908180c160c14020f320c280a3203501b013002]⟩,⟨2,0x89e1daa65f167680de0,0x2110111100,[.raw 2 0x3fd755f 25 0x232f1e2d012b3c280220021e021d021a1e180a0f4615013102]⟩,⟨2,0x22939ef26a8bd865418,0x200110111100,[.raw 2 0x3fd755f 23 0x5300a2f052d14240a230220061802120a030a13013102]⟩,⟨2,0x27aa3815198920323810,0x100101010021,[.raw 2 0x37dddfd 34 0x1300224047d2d062b012602ac2332183c1646140a0d01fa0c01fa0a02ac0303c217]⟩,⟨2,0xce2acd337cc1ec30c8,0x1011010101120,[.raw 2 0x1d7775f 34 0x7d2d062b012602ac2332183c1646140a0d01fa0c01fa0a02ac0303c2170130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2883.length) := [(0x273e562c06be070fa600,3,22),(0x40a9eef539635f6e13e0,3,26),(0x10964351af966e63e8aa0,3,31),(0x1958617b2b48aec75538,3,39),(0x1161e42b06e364e56e38,3,42),(0x7c35e55e7ab95a570c90,10,18),(0x1f75475bb5d77441fcb0,10,27),(0x18aa21e8c2f845fb0d240,10,31),(0x111a250375f4763fa028,10,38),(0x107e622302a8e6256390,10,42),(0x2c79dc9103aec6c96940,12,26),(0x6c47671a13f32013130,12,43),(0xe3e41ae2eb2e7483370,13,40),(0x6b9f49498d04668bff20,13,47),(0xf0510467ef62c5e549d8,13,48),(0x4f923409de898f847f30,13,50),(0x22c5a77ba3426942b350,15,47),(0x4094cc0d35e242c8510,16,36),(0x188d8536a8b989fc4b0,16,43),(0x6210d9353988da9fa60,16,47),(0x47d45cdd7a2b584a60d8,16,50),(0xc81e5eccd7f1eb3b642,17,35),(0x7c31dfaaa50973c8fbe0,17,36),(0x2d027c5ad48fde79ba50,18,34),(0xe3d53ae60e57921c4b34,18,35),(0x66247b028ccbe266138,18,43),(0x3e4e8b4f06957b13f500,18,49),(0xe175216542bbf63f02f0,19,36),(0x44d4a50b7e0471e48168,20,45),(0x8dbf093f8c8351cc4858,21,45),(0x16813e2d6a47ef3cdd28,21,47),(0x18d79446188b7877cf50,22,22),(0xaafa1708c6820ce6c016,22,35),(0xb2044982ed37b3a3b00,22,45),(0x3a304b60759c4e646268,22,50),(0xb30b605780cb44a1780,23,25),(0xcae2df574ab6e4662d0,24,25),(0x1bbd48cc58b41b948fc0,24,43),(0xfc2ef98eba9bcc89e00,24,45),(0x19f90862bc6d5e516fc0,24,49),(0x16e7050a61f73eb754d0,25,26),(0x917b32dfb6ce1d152090,26,36),(0x28771d97d679fc937190,26,49),(0x8caf58716492b6528dd0,27,36),(0x12a55c951f0d3268da00,29,32),(0x5689c05d18e90d15af88,29,40),(0x109270b10204e285be18,29,48),(0x5f303da6029b2f4fd662,30,35),(0x6beab5f31dcdd6857264,31,35),(0xe4074265dc4353ecb150,31,36),(0x23b37cdc7a71b21964e0,32,32),(0xe38c89a3557bdd9f550,32,34),(0x1534e7792e817dac333e,32,35),(0x9235112cace3a4cd1808,32,47),(0xb700c6960c6833d218f8,32,48),(0x14bab3fb1d5ae06d0598,32,50),(0x5bafa5ef1ee18c542b12,33,35),(0x15cb048278780ab8bb60,33,47),(0x81390cb10e2929e12020,33,48),(0x1b6735989d387fcf26a,35,39),(0xacdb4d88d9dd7c1bce7,35,42),(0xdeb7036f6cde448389b,35,43),(0x170ac483db924483e5d8,36,39),(0x6ae3b0c56242f0cc818,36,42),(0x13137d489a931e471db8,36,43),(0x32315f793fe3cc3f54,38,43),(0x984878100b5d9156ac,39,43),(0x14f0185f3e43540edec,39,45),(0x7e1444de98783194c29c,40,45),(0x2b9f489df6e63054f4c,41,47),(0x564b1bec38d8dcb399c,41,50),(0x25cb19e7d4d7c9c494c,42,45),(0x52e46c7dbbd1ad18d04,42,49),(0x7432ec1d236937ab0e4,43,45),(0x20047fc335cb483f1578,43,47),(0x1dedbacc7dc1bb5cc5bc,43,49),(0x216b7863423215e36fd8,43,50),(0xe5b58151d322cbcc57b0,47,50)]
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
theorem conclusion : AffineWireTree.Solves t2883 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2883

namespace W113Vega13.C04.N2885
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2885
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2885.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x50383d1e6061eae879db2c,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x3e136830b0641212d23642,0x110020000111,[.raw 2 0x35fffd5 24 0x12f020196327d2d062b01273c2078170a0d01fa0c02ac11]⟩,⟨2,0x44f6ca60af18b9b13add62,0x110010000112,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0x55ad4a4c2fca8274bb16e4,0x210010000111,[.raw 2 0x3df7fd5 24 0x12f020196327d2d062b01273c2078120a0d01fa0c02ac11]⟩,⟨2,0xfdb6348b02cc88b9348a2,0x1112001000011,[.raw 2 0x15fdff5 26 0x1310219326e2f372d012b6e2816200c1e0c1d0c1a5a1801c315]⟩,⟨2,0x397f413b408450f124c16a,0x1211001000011,[.raw 2 0x1d7dff5 23 0x1310205300a2f052d14240a230220061802120a030a13]⟩,⟨2,0x385681114e7a8e2f4b01b6,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013202]⟩,⟨2,0x6dae45a0cd0b9f1cc58a0,0x1110210000110,[.raw 2 0x15f7fd7 32 0x2a23101912f01912d062b04d824041d781806103c0f060e020d02b617012802]⟩,⟨2,0x85166d165c0a5080167be,0x1110010200110,[.raw 2 0x15f7fd7 27 0x1931142f142d012b05253c2446230a220a18080f1e0c2d17012802]⟩,⟨2,0x355bd3a64400126c17cd0c,0x101001010021,[.raw 2 0x377ddfd 27 0x130021432192d012b6e240a20021914160414020f320c0a033c17]⟩,⟨2,0xb66873f7542325deddaf8,0x2110111100,[.raw 2 0x3fd755f 26 0x19326e2f372d012b6e2816200c1e0c1d0c1a5a1801c315013102]⟩,⟨2,0x5e22487fbcfd3d5014552e,0x1011010101120,[.raw 2 0x1d7775f 26 0x196327d2d062b01273c2078160a0d01fa0c02ac110130022404]⟩,⟨2,0x18bd545e57e30621c841ec,0x100101010021,[.raw 2 0x37dddfd 26 0x1300224040196327d2d062b01273c2078160a0d01fa0c02ac11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2885.length) := [(0xf38aa46301e04da43090d0,3,21),(0x1794cfd10cbabdfef95ac24,3,22),(0x20ab26e3389302984301c50,3,31),(0x15d80eda1d4ec280b3789e,3,38),(0x9e449d859c854620c92424,4,33),(0x5b90052f07c98004f588e8,10,17),(0x338efeddeb5961e9fc12738,10,23),(0x2ccf1c3e0c1e6e1c0fd7fb8,10,31),(0xc3d5a93f279cc937555edc,10,33),(0x2122e41ba8e1e52a82d876,10,38),(0xfdca9c3c06148065aa75c,13,32),(0xdb8a41c32f0aa2b2468b2,13,43),(0xc59b046158e3db32fdae24,13,47),(0x87861fbe54b414aef330d8,13,48),(0x63bd96d5c47b0776eaa510,13,51),(0x9c265794067a426beb7da,14,43),(0x24d702c870ad9987d7cb6,15,43),(0xbd76b0a99e3cc2dd385fe,16,43),(0x1545391c5963ce860e40450,17,35),(0x90226c57ad1a32c33efec0,17,36),(0xe4af7fa6c5f724c9e3cfe,17,43),(0x21496d306aa81e1eae07e26,18,49),(0x5d02672f2188167d78a338,18,50),(0x817b12c7b3c2ca4430ae74,21,36),(0x10f8ef47a280d3a04201076,21,45),(0x6e04fc00a977bd7c7b213e,21,47),(0x86a90b719020c93565700,22,22),(0x29388d8abefbc5f11b5ed60,22,35),(0xfd0c9ebbfeac15a9afd768,22,36),(0x55078d4c4a61134dd8f3a,22,43),(0x809b6b533d34f5d288526a,22,47),(0x6f6263a020df1db22f4a04,23,25),(0xa9b3e486724ec5d1c30fac,23,36),(0x50c2f730147411ba14980,24,43),(0x5ce1778a9708f408d76a90,24,49),(0xb5bf960bf8c7ed9207744,25,25),(0x2b8bee054eb594c449f680,25,33),(0xbf0a8145c005ec2deffd6,25,40),(0x88897957fdd5fe5d3def56,25,51),(0xc295fd1f61e9f4da9521e0,26,35),(0x1b237b0b1d556e45173cbc0,26,36),(0x2409b41a0c4c0a035ad0b18,27,36),(0x16b34faf202eabe0747a2e8,28,35),(0x13d3711070278a1b60a7d90,28,36),(0x9e8b550847b6ef8fd8910e,28,49),(0x16fb8f1a26b5e8836bf874,29,32),(0x9c6d94c8cf4d970b69e912,29,47),(0xc9756b2bda7b96cba3f10e,29,48),(0x4875d9fe42d2eff566344c,29,49),(0xed40899e8c1fb058d7d9ac,31,35),(0x329ab4fa60f9e605e61f3c,31,36),(0xe39ece31b4b51584e38e2,31,45),(0x63c52c27a47ba3d63170d8,32,32),(0xcfb49cb4d7e03196936fec,32,45),(0x180986986e618fab6d48edc,32,47),(0x1014e94e3b68877eaec5490,32,48),(0xf9298e5a23e7485fe90da4,32,50),(0xdd513f5f06e1a29acf9d68,33,36),(0x23884968f2e35a671d939a,33,47),(0xd25d48f9ae2abb1aec0a88,34,34),(0x9f3b132964301b9f74cc26,34,49),(0x20a683f627c446dc2bf944,35,38),(0x1feee182bc5f60b06867e,35,39),(0x7b22fe1e34c4faa164c58,35,42),(0x201715807cc5e4861969bc,36,38),(0xa490a4950a9f7033d1ad0,36,42),(0xc0b5405f194a6d97ce8e,38,43),(0xdc40c429e9fcff437749,39,49),(0x27d7783c749949c4aae989d,40,45),(0x4f117e4ebc5376e2c3799c3,40,50),(0xd19b12ffc6abd83233c9,42,43),(0x468b3c8023befcf1f4704,42,49),(0x23a68611202e09f42841,43,43),(0xd228e9bea90835c3f9c79,43,49),(0x75411a6f9d0e35df8b365b,45,46),(0x3916e90d6719cc989ebb439,45,51),(0x13161d5e4f04a1c71ee0fe0,47,47),(0x3dd9fe026d6f116d574b62,48,48),(0x45d8df464aa133695adf3fa,50,51)]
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
theorem conclusion : AffineWireTree.Solves t2885 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2885

namespace W113Vega13.C04.N2886
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2886
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2886.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xa5df3d7a088c89c9c6,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013202]⟩,⟨2,0x8c416b7f4b1dc8c83e,0x110201000111,[.raw 2 0x35fdfd5 17 0x1931192f012b192801263224190d013202]⟩,⟨2,0xc47086612262ce16e2,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x44b2a705142f086b46,0x110010000121,[.raw 2 0x35f7fdd 25 0x12f02193323322331022b0421042004190a1704141e0a2315]⟩,⟨2,0x61d8c424ddc5e52a6,0x1112001000011,[.raw 2 0x15fdff5 26 0x1310219326e2f372d012b6e2816200c1e0c1d0c1a5a1801c315]⟩,⟨2,0xa20f6ce81f29b675fc,0x1211001000011,[.raw 2 0x1d7dff5 17 0x131020f330a2f021b021a0418020f0f0d]⟩,⟨2,0x404f686c28a3027af8,0x1110210000110,[.raw 2 0x15f7fd7 32 0x2a23101912f01912d062b04d824041d781806103c0f060e020d02b617012802]⟩,⟨2,0x397feb0e7e4e69013e,0x1110010200110,[.raw 2 0x15f7fd7 27 0x1931142f142d012b05253c2446230a220a18080f1e0c2d17012802]⟩,⟨2,0x2e59dfaca7a2e57bc2,0x110111120,[.raw 2 0x3fd755f 35 0x4b3303b83201dc2f142d0e2b372801962424214a201e1f061e42191e1602ca1b013102]⟩,⟨2,0x4b5d67972588a15d4c,0x1011010101120,[.raw 2 0x1d7775f 29 0x19337d327d2d062b0126322078160a140a0d01fa0c02ac150130022404]⟩,⟨2,0x6d4bc32f68df204dc6,0x100101010021,[.raw 2 0x37dddfd 29 0x13002240419337d327d2d062b0126322078160a140a0d01fa0c02ac15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2886.length) := [(0x28a3d92b61679eb26a,0,51),(0xbbd7e1288eea4df28,3,21),(0x36d67bdd143c4e43dc8,3,31),(0x300612d63a9a7617dbc,3,46),(0x193f29cfc391f2edf28,10,21),(0x4d7dd0285701d34dd24,10,23),(0x15375bac47d39f2e888,10,27),(0x4af21bb504a697f1400,10,31),(0x1593f135ee4c17a88dc,10,32),(0x464cfee8e3f29bb4d60,10,33),(0x8c2c502316da1662ce,10,38),(0xc8b44e601ec65a1c64,10,46),(0x4360b2e0e40aaca9b0,12,26),(0x355962b9d8cc8296,13,43),(0x7be477377e5e00212,13,47),(0x1b67466861964f56144,14,35),(0x24df117fd34e9d2dec,14,43),(0x24be0830d37fd5e643a,14,51),(0x2b917905e5e5e376bc,15,43),(0xc8ccf6685871d63d0,15,47),(0xc55477362b1ad3286,16,43),(0x82bed6acaa4341778,17,36),(0x14475f54dc96c6b650,17,43),(0xb1405632499bff7774,17,49),(0xc1b29c6a802c3202d0,18,35),(0x25f9fd8b6a6570de34e,18,49),(0x715d4686d43d999280,18,51),(0x12f8e2b25812fea85d4,19,36),(0x4f28a9f9ce95bddf06,19,49),(0x1f2d78a40dda4ae76ee,21,45),(0x13b569504f0cd310214,21,51),(0x58c8ff9eefbfb85620c,22,35),(0x34a76001d1c0eb3cf8,23,25),(0x4e145965c9c6b2ed80,23,35),(0x51ad977b7e9befe682c,23,36),(0x5cb644388d90f0d3a6,23,45),(0x4d89eb8f5edb2c57e0,23,49),(0x110d0786fffbbe639a0,23,50),(0x1cf7fc6ecc0e5fe4c0,24,34),(0x12b31e573feb58028,24,43),(0xca7d820d6e48d80426,24,50),(0x395356588f0c416a64,25,25),(0xa8493f93e82d0ff19c,25,33),(0x8fa7c37d0ba8cba558,25,36),(0xef2665f603c93b6804,26,36),(0x29885980eeb9c0365c,26,49),(0x96829eeb546d9ca3a0,27,36),(0x130db3001d559f1486c,27,49),(0x15431429cb50f21ab4,28,36),(0xa87747d41a54fabb4e,28,47),(0x52c83ca8570b16e510,28,49),(0x95e28c48daacb537c,29,29),(0xa4f4f37c07a9b37eb8,29,32),(0xa44a81e0fde7c6e9cc,29,36),(0x2a57a93d048584070,29,43),(0x13dde392f5e5ab65dc6,29,48),(0x113b1989bb616d865b4,30,47),(0x3545e8d76de6b372a4,30,49),(0x365525331038dcaa38,31,35),(0x1b388e3e48e251c8068,32,34),(0x438d7e88fe1ae0c730e,32,47),(0x4013df8e974e4e3a318,32,50),(0x62e6eb8268bec2c6fd8,32,51),(0x100878c62ecf95a1050,33,35),(0xcb2ce60848e5a6e248,33,36),(0x14e9061598f22abc24,33,43),(0x289a043671dbe46c8e8,33,47),(0xd3a954da05ed4d5b4e,33,49),(0x122f325c963ebb8b0aa,33,51),(0x2bed79ad7b6d122cc0,36,38),(0x221d2b905239bbcdd6,36,43),(0x1e09699159ef2f0a6,39,43),(0x172bccdb8bfb74b5f0e,40,45),(0x3303a4f790c78c84771,40,50),(0x4f26b12d5b98a82262d,40,51),(0x12a6e9028b7ab3ff9,41,43),(0x4408c4fca1bc1f500b,41,47),(0x4a2438ab2c3ac683,43,43),(0xa43359379e0518ec3,43,49),(0x47c173b88a1beb87c0,45,46),(0x40b536e804196e47ea,48,49)]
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
theorem conclusion : AffineWireTree.Solves t2886 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2886

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve2886 : AffineWireTree.Solves t2886 goal := N2886.conclusion
theorem solve2885 : AffineWireTree.Solves t2885 goal := N2885.conclusion
theorem solve2884 : AffineWireTree.Solves t2884 goal := AffineWireTree.combine t2884 l2884 goal solve2885 solve2886
theorem solve2883 : AffineWireTree.Solves t2883 goal := N2883.conclusion
theorem solve2882 : AffineWireTree.Solves t2882 goal := AffineWireTree.combine t2882 l2882 goal solve2883 solve2884
theorem solve2881 : AffineWireTree.Solves t2881 goal := N2881.conclusion
theorem solve2880 : AffineWireTree.Solves t2880 goal := N2880.conclusion
theorem solve2879 : AffineWireTree.Solves t2879 goal := AffineWireTree.combine t2879 l2879 goal solve2880 solve2881
theorem solve2878 : AffineWireTree.Solves t2878 goal := N2878.conclusion
theorem solve2877 : AffineWireTree.Solves t2877 goal := N2877.conclusion
theorem solve2876 : AffineWireTree.Solves t2876 goal := AffineWireTree.combine t2876 l2876 goal solve2877 solve2878
theorem solve2875 : AffineWireTree.Solves t2875 goal := N2875.conclusion
theorem solve2874 : AffineWireTree.Solves t2874 goal := AffineWireTree.combine t2874 l2874 goal solve2875 solve2876
theorem solve2873 : AffineWireTree.Solves t2873 goal := N2873.conclusion
theorem solve2872 : AffineWireTree.Solves t2872 goal := AffineWireTree.combine t2872 l2872 goal solve2873 solve2874
theorem solve2871 : AffineWireTree.Solves t2871 goal := AffineWireTree.combine t2871 l2871 goal solve2872 solve2879
theorem solve2870 : AffineWireTree.Solves t2870 goal := N2870.conclusion
theorem solve2869 : AffineWireTree.Solves t2869 goal := N2869.conclusion
theorem solve2868 : AffineWireTree.Solves t2868 goal := AffineWireTree.combine t2868 l2868 goal solve2869 solve2870
theorem solve2867 : AffineWireTree.Solves t2867 goal := N2867.conclusion
theorem solve2866 : AffineWireTree.Solves t2866 goal := AffineWireTree.combine t2866 l2866 goal solve2867 solve2868
theorem solve2865 : AffineWireTree.Solves t2865 goal := N2865.conclusion
theorem solve2864 : AffineWireTree.Solves t2864 goal := N2864.conclusion
theorem solve2863 : AffineWireTree.Solves t2863 goal := AffineWireTree.combine t2863 l2863 goal solve2864 solve2865
theorem solve2862 : AffineWireTree.Solves t2862 goal := AffineWireTree.combine t2862 l2862 goal solve2863 solve2866
theorem solve2861 : AffineWireTree.Solves t2861 goal := N2861.conclusion
theorem solve2860 : AffineWireTree.Solves t2860 goal := N2860.conclusion
theorem solve2859 : AffineWireTree.Solves t2859 goal := AffineWireTree.combine t2859 l2859 goal solve2860 solve2861
theorem solve2858 : AffineWireTree.Solves t2858 goal := AffineWireTree.combine t2858 l2858 goal solve2859 solve2862
theorem solve2857 : AffineWireTree.Solves t2857 goal := AffineWireTree.combine t2857 l2857 goal solve2858 solve2871
theorem solve2856 : AffineWireTree.Solves t2856 goal := N2856.conclusion
theorem solve2855 : AffineWireTree.Solves t2855 goal := N2855.conclusion
theorem solve2854 : AffineWireTree.Solves t2854 goal := AffineWireTree.combine t2854 l2854 goal solve2855 solve2856
theorem solve2853 : AffineWireTree.Solves t2853 goal := AffineWireTree.combine t2853 l2853 goal solve2854 solve2857
theorem solve2852 : AffineWireTree.Solves t2852 goal := AffineWireTree.combine t2852 l2852 goal solve2853 solve2882
theorem solve2851 : AffineWireTree.Solves t2851 goal := N2851.conclusion
theorem solve2850 : AffineWireTree.Solves t2850 goal := N2850.conclusion
theorem solve2849 : AffineWireTree.Solves t2849 goal := AffineWireTree.combine t2849 l2849 goal solve2850 solve2851
theorem solve2848 : AffineWireTree.Solves t2848 goal := N2848.conclusion
theorem solve2847 : AffineWireTree.Solves t2847 goal := AffineWireTree.combine t2847 l2847 goal solve2848 solve2849
theorem solve2846 : AffineWireTree.Solves t2846 goal := N2846.conclusion
theorem solve2845 : AffineWireTree.Solves t2845 goal := N2845.conclusion
theorem solve2844 : AffineWireTree.Solves t2844 goal := AffineWireTree.combine t2844 l2844 goal solve2845 solve2846
theorem solve2843 : AffineWireTree.Solves t2843 goal := AffineWireTree.combine t2843 l2843 goal solve2844 solve2847
theorem solve2842 : AffineWireTree.Solves t2842 goal := N2842.conclusion
theorem solve2841 : AffineWireTree.Solves t2841 goal := N2841.conclusion
theorem solve2840 : AffineWireTree.Solves t2840 goal := N2840.conclusion
theorem solve2839 : AffineWireTree.Solves t2839 goal := N2839.conclusion
theorem solve2838 : AffineWireTree.Solves t2838 goal := AffineWireTree.combine t2838 l2838 goal solve2839 solve2840
theorem solve2837 : AffineWireTree.Solves t2837 goal := AffineWireTree.combine t2837 l2837 goal solve2838 solve2841
theorem solve2836 : AffineWireTree.Solves t2836 goal := AffineWireTree.combine t2836 l2836 goal solve2837 solve2842
theorem solve2835 : AffineWireTree.Solves t2835 goal := AffineWireTree.combine t2835 l2835 goal solve2836 solve2843
theorem solve2834 : AffineWireTree.Solves t2834 goal := N2834.conclusion
theorem solve2833 : AffineWireTree.Solves t2833 goal := N2833.conclusion
theorem solve2832 : AffineWireTree.Solves t2832 goal := N2832.conclusion
theorem solve2831 : AffineWireTree.Solves t2831 goal := N2831.conclusion
theorem solve2830 : AffineWireTree.Solves t2830 goal := N2830.conclusion
theorem solve2829 : AffineWireTree.Solves t2829 goal := N2829.conclusion
theorem solve2828 : AffineWireTree.Solves t2828 goal := AffineWireTree.combine t2828 l2828 goal solve2829 solve2830
theorem solve2827 : AffineWireTree.Solves t2827 goal := AffineWireTree.combine t2827 l2827 goal solve2828 solve2831
theorem solve2826 : AffineWireTree.Solves t2826 goal := N2826.conclusion
theorem solve2825 : AffineWireTree.Solves t2825 goal := AffineWireTree.combine t2825 l2825 goal solve2826 solve2827
theorem solve2824 : AffineWireTree.Solves t2824 goal := AffineWireTree.combine t2824 l2824 goal solve2825 solve2832
theorem solve2823 : AffineWireTree.Solves t2823 goal := AffineWireTree.combine t2823 l2823 goal solve2824 solve2833
theorem solve2822 : AffineWireTree.Solves t2822 goal := AffineWireTree.combine t2822 l2822 goal solve2823 solve2834
theorem solve2821 : AffineWireTree.Solves t2821 goal := N2821.conclusion
theorem solve2820 : AffineWireTree.Solves t2820 goal := N2820.conclusion
theorem solve2819 : AffineWireTree.Solves t2819 goal := N2819.conclusion
theorem solve2818 : AffineWireTree.Solves t2818 goal := AffineWireTree.combine t2818 l2818 goal solve2819 solve2820
theorem solve2817 : AffineWireTree.Solves t2817 goal := AffineWireTree.combine t2817 l2817 goal solve2818 solve2821
theorem solve2816 : AffineWireTree.Solves t2816 goal := N2816.conclusion
theorem solve2815 : AffineWireTree.Solves t2815 goal := N2815.conclusion
theorem solve2814 : AffineWireTree.Solves t2814 goal := AffineWireTree.combine t2814 l2814 goal solve2815 solve2816
theorem solve2813 : AffineWireTree.Solves t2813 goal := AffineWireTree.combine t2813 l2813 goal solve2814 solve2817
theorem solve2812 : AffineWireTree.Solves t2812 goal := AffineWireTree.combine t2812 l2812 goal solve2813 solve2822
theorem solve2811 : AffineWireTree.Solves t2811 goal := AffineWireTree.combine t2811 l2811 goal solve2812 solve2835
theorem solve2810 : AffineWireTree.Solves t2810 goal := AffineWireTree.combine t2810 l2810 goal solve2811 solve2852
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
    have v2808 : Valid t2808 x := by
      refine push_valid 38 t1792 ⟨negLinear l1792, true⟩ x v1792 ?_
      change 0 < evalLinear (negLinear l1792) x
      rw [evalLinear_neg, e1792]
      exact neg_pos.mpr (hneg 4413 (by decide))
    have e2808 : evalLinear l2808 x = signedMass w 3271 := eval_mask w 3271 l2808 (by decide +kernel)
    have v2809 : Valid t2809 x := by
      refine push_valid 38 t2808 ⟨l2808, false⟩ x v2808 ?_
      change 0 ≤ evalLinear l2808 x
      rw [e2808]
      exact hpos 3271 (by decide)
    have e2809 : evalLinear l2809 x = signedMass w 3207 := eval_mask w 3207 l2809 (by decide +kernel)
    have v2810 : Valid t2810 x := by
      refine push_valid 38 t2809 ⟨l2809, false⟩ x v2809 ?_
      change 0 ≤ evalLinear l2809 x
      rw [e2809]
      exact hpos 3207 (by decide)
    exact solve2810 x (fun j => hw.nonneg _) (weights_mass w hw) v2810
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
