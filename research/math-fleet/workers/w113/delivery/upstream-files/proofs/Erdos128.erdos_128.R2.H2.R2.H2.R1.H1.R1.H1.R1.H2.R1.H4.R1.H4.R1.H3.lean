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
def t3860 := AffineClosure.negative t2808 l2808
def l3860 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t3861 := AffineClosure.positive t3860 l3860
def l3861 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3862 := AffineClosure.positive t3861 l3861
def l3862 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3863 := AffineClosure.positive t3862 l3862
def l3863 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t3864 := AffineClosure.positive t3863 l3863
def l3864 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t3865 := AffineClosure.positive t3864 l3864
def l3865 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t3866 := AffineClosure.positive t3865 l3865
def l3866 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3867 := AffineClosure.positive t3866 l3866
def t3868 := AffineClosure.negative t3866 l3866
def t3869 := AffineClosure.negative t3865 l3865
def l3869 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3870 := AffineClosure.positive t3869 l3869
def t3871 := AffineClosure.negative t3869 l3869
def t3872 := AffineClosure.negative t3864 l3864
def l3872 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t3873 := AffineClosure.positive t3872 l3872
def l3873 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t3874 := AffineClosure.positive t3873 l3873
def t3875 := AffineClosure.negative t3873 l3873
def t3876 := AffineClosure.negative t3872 l3872
def l3876 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3877 := AffineClosure.positive t3876 l3876
def t3878 := AffineClosure.negative t3876 l3876
def t3879 := AffineClosure.negative t3863 l3863
def l3879 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t3880 := AffineClosure.positive t3879 l3879
def l3880 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t3881 := AffineClosure.positive t3880 l3880
def l3881 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3882 := AffineClosure.positive t3881 l3881
def t3883 := AffineClosure.negative t3881 l3881
def t3884 := AffineClosure.negative t3880 l3880
def l3884 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t3885 := AffineClosure.positive t3884 l3884
def t3886 := AffineClosure.negative t3884 l3884
def t3887 := AffineClosure.negative t3879 l3879
def l3887 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t3888 := AffineClosure.positive t3887 l3887
def l3888 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,1]
def t3889 := AffineClosure.positive t3888 l3888
def t3890 := AffineClosure.negative t3888 l3888
def t3891 := AffineClosure.negative t3887 l3887
def l3891 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,1]
def t3892 := AffineClosure.positive t3891 l3891
def t3893 := AffineClosure.negative t3891 l3891
def t3894 := AffineClosure.negative t3862 l3862
def l3894 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t3895 := AffineClosure.positive t3894 l3894
def l3895 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t3896 := AffineClosure.positive t3895 l3895
def l3896 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3897 := AffineClosure.positive t3896 l3896
def l3897 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t3898 := AffineClosure.positive t3897 l3897
def t3899 := AffineClosure.negative t3897 l3897
def t3900 := AffineClosure.negative t3896 l3896
def l3900 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t3901 := AffineClosure.positive t3900 l3900
def l3901 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3902 := AffineClosure.positive t3901 l3901
def t3903 := AffineClosure.negative t3901 l3901
def t3904 := AffineClosure.negative t3900 l3900
def t3905 := AffineClosure.negative t3895 l3895
def l3905 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3906 := AffineClosure.positive t3905 l3905
def t3907 := AffineClosure.negative t3905 l3905
def l3907 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t3908 := AffineClosure.positive t3907 l3907
def t3909 := AffineClosure.negative t3907 l3907
def t3910 := AffineClosure.negative t3894 l3894
def l3910 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3911 := AffineClosure.positive t3910 l3910
def l3911 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3912 := AffineClosure.positive t3911 l3911
def l3912 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t3913 := AffineClosure.positive t3912 l3912
def t3914 := AffineClosure.negative t3912 l3912
def t3915 := AffineClosure.negative t3911 l3911
def t3916 := AffineClosure.negative t3910 l3910
def t3917 := AffineClosure.negative t3861 l3861
def l3917 : Linear 13 := ![1,-1,1,-1,1,1,-1,-1,1,-1,1,-1,1]
def t3918 := AffineClosure.positive t3917 l3917
def l3918 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3919 := AffineClosure.positive t3918 l3918
def l3919 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t3920 := AffineClosure.positive t3919 l3919
def l3920 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t3921 := AffineClosure.positive t3920 l3920
def l3921 : Linear 13 := ![1,1,1,-1,1,-1,-1,1,-1,-1,1,1,-1]
def t3922 := AffineClosure.positive t3921 l3921
def l3922 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3923 := AffineClosure.positive t3922 l3922
def t3924 := AffineClosure.negative t3922 l3922
def t3925 := AffineClosure.negative t3921 l3921
def l3925 : Linear 13 := ![-1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t3926 := AffineClosure.positive t3925 l3925
def l3926 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t3927 := AffineClosure.positive t3926 l3926
def t3928 := AffineClosure.negative t3926 l3926
def t3929 := AffineClosure.negative t3925 l3925
def t3930 := AffineClosure.negative t3920 l3920
def t3931 := AffineClosure.negative t3919 l3919
def l3931 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3932 := AffineClosure.positive t3931 l3931
def t3933 := AffineClosure.negative t3931 l3931
def l3933 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3934 := AffineClosure.positive t3933 l3933
def l3934 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t3935 := AffineClosure.positive t3934 l3934
def l3935 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3936 := AffineClosure.positive t3935 l3935
def t3937 := AffineClosure.negative t3935 l3935
def t3938 := AffineClosure.negative t3934 l3934
def l3938 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3939 := AffineClosure.positive t3938 l3938
def t3940 := AffineClosure.negative t3938 l3938
def l3940 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,1,-1,1,1,-1,1]
def t3941 := AffineClosure.positive t3940 l3940
def t3942 := AffineClosure.negative t3940 l3940
def t3943 := AffineClosure.negative t3933 l3933
def t3944 := AffineClosure.negative t3918 l3918
def l3944 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t3945 := AffineClosure.positive t3944 l3944
def l3945 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t3946 := AffineClosure.positive t3945 l3945
def l3946 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t3947 := AffineClosure.positive t3946 l3946
def t3948 := AffineClosure.negative t3946 l3946
def t3949 := AffineClosure.negative t3945 l3945
def l3949 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3950 := AffineClosure.positive t3949 l3949
def t3951 := AffineClosure.negative t3949 l3949
def t3952 := AffineClosure.negative t3944 l3944
def t3953 := AffineClosure.negative t3917 l3917
def l3953 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t3954 := AffineClosure.positive t3953 l3953
def l3954 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3955 := AffineClosure.positive t3954 l3954
def l3955 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t3956 := AffineClosure.positive t3955 l3955
def l3956 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3957 := AffineClosure.positive t3956 l3956
def t3958 := AffineClosure.negative t3956 l3956
def t3959 := AffineClosure.negative t3955 l3955
def l3959 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t3960 := AffineClosure.positive t3959 l3959
def t3961 := AffineClosure.negative t3959 l3959
def t3962 := AffineClosure.negative t3954 l3954
def l3962 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t3963 := AffineClosure.positive t3962 l3962
def l3963 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3964 := AffineClosure.positive t3963 l3963
def t3965 := AffineClosure.negative t3963 l3963
def t3966 := AffineClosure.negative t3962 l3962
def t3967 := AffineClosure.negative t3953 l3953
end W113Vega13.C04

namespace W113Vega13.C04.N3867
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3867
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3867.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x24374e1,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x4f8f7dc,0x1002100111100,[.raw 2 0x1fdf55f 23 0x1430052f142e012b0620021c0a18081202113213012c02]⟩,⟨2,0xc47d7b6,0x1012010000111,[.raw 2 0x1df7fd5 10 0x130020132012d012806]⟩,⟨2,0x134bbd7d,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1350224020306012c02]⟩,⟨2,0x4a19af,0x1000120111101,[.raw 2 0x1fdf55d 12 0x13502240203020008012d02]⟩,⟨2,0x3d06a88,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201350224020306]⟩,⟨2,0xab28cb,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x36676c8,0x1201111001,[.raw 2 0x3f7d57d 12 0x1280201320130012d022408]⟩,⟨2,0x31cd030,0x1000120110100,[.raw 2 0x1fdf5df 10 0x135022404012c020304]⟩,⟨2,0x42b3534,0x110211000110,[.raw 2 0x35f5fd7 29 0x19354b2d032b0129022601c8240a20141f0a1b0a0e019615012e020004]⟩,⟨2,0x3f7e104,0x110211000111,[.raw 2 0x35f5fd5 33 0x2ac3501af2c062b062a0529058a243c2001e61f3c1d3c0e02ac0005ee17012e02]⟩,⟨2,0x15ebde0,0x112011000111,[.raw 2 0x35f5fd5 23 0x193519341e2c012b02200a1c0c1b021a0c0e5513012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3867.length) := [(0xc56ad,0,0),(0x18ac8f,0,1),(0x18ac5e,0,2),(0x18acd9,0,3),(0x18ad12,0,4),(0x18acc7,0,5),(0x18ad33,0,6),(0x18ad21,0,7),(0x18acd3,0,8),(0x18ad2e,0,9),(0x18acf9,0,10),(0x18ad31,0,11),(0x18acfd,0,12),(0x1dcafbd,0,16),(0x1344876e,0,25),(0x2ce56f0,0,45),(0x11a5d47f,0,46),(0x3e9aa7a2,0,49),(0xc575a,1,1),(0x18ad07,1,2),(0x18ad28,1,3),(0x18adba,1,4),(0x18ac9c,1,5),(0x18adc7,1,6),(0x18acca,1,7),(0x18ac50,1,8),(0x18abc6,1,9),(0x18abb4,1,10),(0x18ad02,1,11),(0x18ad10,1,12),(0xc5751,2,2),(0x18ad49,2,3),(0x18ab05,2,4),(0x18adeb,2,5),(0x18abc3,2,6),(0x18acff,2,7),(0x18add2,2,8),(0x18ad03,2,9),(0x18aeab,2,10),(0x18abb5,2,11),(0x18ac6b,2,12),(0x642dfe04,2,36),(0xc566d,3,3),(0x18acf2,3,4),(0x18acc8,3,5),(0x18acdc,3,6),(0x18acde,3,7),(0x18ace1,3,8),(0x18acec,3,9),(0x18acbe,3,10),(0x18ad06,3,11),(0x18acee,3,12),(0x1d1fff58,3,53),(0xc5784,4,4),(0x18ac7a,4,5),(0x18aebc,4,6),(0x18ac86,4,7),(0x18ac97,4,8),(0x18ac8c,4,9),(0x18a9dc,4,10),(0x18ae7c,4,11),(0x18acb2,4,12),(0x228d8c26d,4,36),(0xc568f,5,5),(0x18abc7,5,6),(0x18acc1,5,7),(0x18ad44,5,8),(0x18ad4d,5,9),(0x18ae78,5,10),(0x18ac74,5,11),(0x18acc4,5,12),(0xc5716,6,6),(0x18ad2d,6,7),(0x18abc9,6,8),(0x18ac20,6,9),(0x18ab22,6,10),(0x18ad90,6,11),(0x18ae8f,6,12),(0xc56fa,7,7),(0x18accb,7,8),(0x18acf4,7,9),(0x18acb2,7,10),(0x18ac58,7,11),(0x18adec,7,12),(0xc56ad,8,8),(0x18ad3e,8,9),(0x18ae77,8,10),(0x18ac63,8,11),(0x18aca4,8,12),(0xc56c2,9,9),(0x18aec2,9,10),(0x18acbc,9,11),(0x18ace8,9,12),(0xc5783,10,10),(0x18ac24,10,11),(0x18aa16,10,12),(0x1462f22c,10,52),(0xc5704,11,11),(0x18ad4a,11,12),(0x45958cc1,11,46),(0xc571b,12,12),(0x202b3293,12,35),(0x48cd7b72,13,35),(0x16f97fd4,13,46),(0xfd014b,14,43),(0x3a2ef775,15,35),(0xa319ab,15,43),(0x2e162e32,15,52),(0x36f2d7,16,43),(0x75c6903,16,52),(0x11787091,17,35),(0x592839,17,43),(0x4e03f06,17,46),(0x8dbeef5,18,46),(0x28b18ec5,19,35),(0xd8af096,19,36),(0x11602e66,19,46),(0x633691e,19,52),(0x43c15e1,20,35),(0x1018d3a,20,43),(0x5991429,21,35),(0x775d50,21,43),(0x138ba574,21,52),(0x1409fcdd,22,52),(0x15cd2f7,23,35),(0xa1bf3931,24,36),(0x2db692c1,24,46),(0x40f0501,26,35),(0x383bc6a9,26,46),(0x1906fb7e,27,35),(1551,27,43),(0x20699092,28,35),(0x17d07a,28,43),(0x457efa1d,29,36),(0xc782068,29,46),(0xd0633b,30,43),(0x7861a6,31,43),(0x28ae7fb,32,34),(0x4de15db6,32,36),(0x386dcc,32,43),(0x57b1bb8c,32,46),(0x6b6bb42,32,48),(0xb41a92e,32,49),(0x563e34,33,43),(0x6092c97,33,51),(0x175e91803,34,36),(0x11d2e796,34,40),(0x2889ecd,34,47),(0x1c30970d,34,52),(0x783f6554,34,53),(0x3457c0,36,41),(0x85a7a723,36,47),(0xfa99a52,36,50),(0x145e1851,40,51),(0x1683c19,41,52),(0x18d3fd5,45,53),(0x2e4af7ed,46,53),(0x33ed4744,47,48),(0x6e2ceaf,47,51),(0x4271ed5,48,53),(0x1ab768c7,49,51),(0x6cc8d9c4,49,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x343412f,![0,2,-2,0,2,-2,2,-2,-2,-2,0,1,4]),(0x2dbfeca,![0,2,-2,0,2,0,-3,3,0,0,4,-4,-1]),(0x686a3,![0,17,-13,0,26,-19,19,16,-19,-19,-27,-5,40]),(0x84b95,![0,15,-15,0,40,-12,3,-7,-12,-12,0,5,-4]),(0x98b75,![0,15,-23,0,-5,9,15,10,9,9,-1,-34,-40]),(0x1396490,![0,1,-1,0,4,-2,-1,1,-2,-2,2,-1,4]),(0x191b4,![0,13,-7,0,40,-21,-5,7,-21,-21,18,-13,36]),(0xd44a4,![0,13,-16,0,19,-8,23,-22,-8,-8,-40,34,-4])]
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
theorem conclusion : AffineWireTree.Solves t3867 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3867

namespace W113Vega13.C04.N3868
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3868
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3868.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x26d1b,0x112011000111,[.raw 2 0x35f5fd5 29 0x5340a330a305a2c022b05281620061b02191018140e46006e19012e02]⟩,⟨2,69055,0x110211000110,[.raw 2 0x35f5fd7 33 0x2932d0b2b062606a02432200a1f3c1b0a190a0f320e01c80704a617012e020004]⟩,⟨2,0x1b913,0x1002100111100,[.raw 2 0x1fdf55f 23 0x1430052f142e012b0620021c0a18081202113213012c02]⟩,⟨2,0x222fe,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,47786,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x23b8a,0x1012010000111,[.raw 2 0x1df7fd5 10 0x130020132012d012806]⟩,⟨2,29534,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x18a9e,0x110011002111,[.raw 2 0x35f5fd5 6 0x13402012e02]⟩,⟨2,0x2f725,0x1001010110120,[.raw 2 0x1f775df 29 0x4b334b310d2b012907260196221e1d0a1a5a191e181e0f02c517013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3868.length) := [(3041,0,0),(4929,0,1),(4973,0,2),(5286,0,3),(4891,0,4),(4371,0,5),(4716,0,6),(5113,0,7),(4590,0,8),(4548,0,9),(5427,0,10),(4840,0,11),(4689,0,12),(0x31f7b7,0,34),(0x3fdfbc,0,35),(0x492f41,0,36),(0x3fbda5,0,45),(0x1eb9aa,0,49),(0xddd36,0,51),(0x67bbc,0,52),(3117,1,1),(5378,1,2),(3887,1,3),(4786,1,4),(4301,1,5),(4414,1,6),(4950,1,7),(4824,1,8),(4880,1,9),(4860,1,10),(4647,1,11),(3790,1,12),(2506,2,2),(4401,2,3),(4568,2,4),(5056,2,5),(5004,2,6),(4602,2,7),(4484,2,8),(4590,2,9),(4621,2,10),(4722,2,11),(5578,2,12),(0x291996,2,36),(2764,3,3),(4693,3,4),(5071,3,5),(4901,3,6),(5339,3,7),(4996,3,8),(5004,3,9),(4990,3,10),(5021,3,11),(4945,3,12),(3052,4,4),(5356,4,5),(3700,4,6),(5466,4,7),(4993,4,8),(4972,4,9),(5380,4,10),(4137,4,11),(3462,4,12),(0x2ffa2e,4,36),(0x114bdc,4,45),(3085,5,5),(4204,5,6),(4705,5,7),(4494,5,8),(4475,5,9),(4621,5,10),(4164,5,11),(5465,5,12),(2721,6,6),(4572,6,7),(5109,6,8),(5070,6,9),(4518,6,10),(5741,6,11),(5074,6,12),(0x1840ef,6,51),(2685,7,7),(4849,7,8),(4769,7,9),(5204,7,10),(4315,7,11),(4066,7,12),(0x860f42,7,34),(0x3e9474,7,49),(2467,8,8),(4939,8,9),(4823,8,10),(4800,8,11),(4676,8,12),(2431,9,9),(4827,9,10),(4786,9,11),(4646,9,12),(2696,10,10),(4639,10,11),(4176,10,12),(2710,11,11),(5693,11,12),(3183,12,12),(0x401c6,12,13),(71284,12,43),(0x6f6c6,12,47),(43444,12,51),(27692,13,13),(0x1b5a1,13,25),(0xec563,13,35),(0x191d46,14,35),(10283,14,43),(0x2a5b3,14,47),(93442,14,49),(0x1f7df,14,51),(0x5d7ca,14,53),(39151,15,49),(21704,16,43),(0x282d9,18,47),(0x93616,21,36),(0x59484,23,36),(0x3b2de,23,46),(0x2151c0,24,35),(0x126bff,24,36),(0x56946,24,46),(0x5c38b,24,49),(88763,24,53),(0xe32f4,25,35),(0x56603,25,36),(4315,25,43),(0x6d059,25,46),(23335,25,51),(0x5c825,25,53),(0x22c5b,27,36),(2381,29,45),(0x4d066,31,36),(0x1aa50,31,49),(0x28c825,32,35),(0x280c4e,32,36),(4058,32,43),(72788,32,45),(0x1440fe,32,49),(0x9a329,32,53),(0xe95e0,34,40),(97955,35,43),(0x5a2f5,35,47),(0x16993c,35,48),(0x133805,35,50),(0x7c053,36,40),(0x40c997,36,48),(0x11793b,36,52),(27670,37,43),(96,41,43),(18594,42,52),(775,43,43),(645,43,45),(30273,43,49),(13901,43,50),(0x3ed7f,44,44),(0x8a96c,44,45),(0x446d4,46,52),(0xfae6c,47,51),(0x1c0129,48,49),(0x10882b,48,52),(0xe3a51,50,50),(0xd1f2c,50,53),(0xf73a4,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(720,![9,13,-11,0,37,1,-22,22,2,2,19,-23,-40]),(171,![8,-32,28,-21,-35,18,-36,15,21,21,-1,37,-40]),(1134,![13,3,-5,-40,18,-1,-7,-27,-2,-2,16,15,10]),(1875,![40,-1,14,14,-6,2,-7,6,-13,-13,12,0,12]),(2621,![14,12,-9,1,-11,-40,20,4,8,8,7,16,-15])]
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
theorem conclusion : AffineWireTree.Solves t3868 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3868

namespace W113Vega13.C04.N3870
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3870
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3870.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x24e8acd,0x1002100111100,[.raw 2 0x1fdf55f 23 0x1430052f142e012b0620021c0a18081202113213012c02]⟩,⟨2,0x271fdf6,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x152e185,0x1002100110100,[.raw 2 0x1fdf5df 28 0x4d8340b2b012a0a2178200a1a7818780e04a60004d813012c020304]⟩,⟨2,0x1784f2da,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012c02]⟩,⟨2,0x9a3ddf,0x1012010000110,[.raw 2 0x1df7fd7 29 0x131022d343733052d282c022b37281420141f021c021b021314126e19]⟩,⟨2,0xbd919bf,0x1012010000111,[.raw 2 0x1df7fd5 10 0x130020132012d012806]⟩,⟨2,0x642615,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x3a20ab3,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135022404]⟩,⟨2,0x12ab1b0,0x1001200111000,[.raw 2 0x1f7f57f 27 0x12e02192c012b64240a20021f0c1b0219020f0a0e280732005017]⟩,⟨2,0x2988e41,0x1001200111001,[.raw 2 0x1f7f57d 33 0x12e02000402932d0b2b062606a02432200a1f3c1b0a190a0f320e01c80704a617]⟩,⟨2,0x3a5f98c,0x110211000110,[.raw 2 0x35f5fd7 33 0x2932d0b2b062606a02432200a1f3c1b0a190a0f320e01c80704a617012e020004]⟩,⟨2,0x61faafa,0x110211000111,[.raw 2 0x35f5fd5 27 0x192c012b64240a20021f0c1b0219020f0a0e280732005017012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3870.length) := [(28093,0,0),(56922,0,1),(57128,0,2),(56417,0,3),(56418,0,4),(56420,0,5),(56432,0,6),(56414,0,7),(56433,0,8),(56434,0,9),(56405,0,10),(56425,0,11),(56394,0,12),(0x3503168,0,15),(0x1492087d,0,16),(0x16fc23c8,0,22),(0x1eecb468,0,31),(0x127f6b86e,0,35),(0x53004589,0,49),(29011,1,1),(56726,1,2),(56213,1,3),(56661,1,4),(56068,1,5),(55827,1,6),(56464,1,7),(56026,1,8),(55974,1,9),(56737,1,10),(55437,1,11),(56686,1,12),(28298,2,2),(56431,2,3),(55913,2,4),(56558,2,5),(56670,2,6),(56210,2,7),(56518,2,8),(56433,2,9),(56043,2,10),(57073,2,11),(55872,2,12),(28311,3,3),(56628,3,4),(56623,3,5),(56641,3,6),(56601,3,7),(56635,3,8),(56645,3,9),(56605,3,10),(56631,3,11),(56613,3,12),(0x2d4d24c1,3,13),(0x2027a37a,3,14),(0x279aebb9,3,25),(0x128ce578,3,27),(0xcee0638,3,30),(0x1951e738,3,31),(0x407839be,3,33),(0x99db053,3,38),(0x3f6d81ea,3,51),(28660,4,4),(56478,4,5),(56087,4,6),(56839,4,7),(56485,4,8),(56485,4,9),(57106,4,10),(55680,4,11),(57399,4,12),(0x3263a80b7,4,36),(28346,5,5),(56681,5,6),(56483,5,7),(56696,5,8),(56685,5,9),(56327,5,10),(56861,5,11),(56603,5,12),(28621,6,6),(56613,6,7),(56693,6,8),(56716,6,9),(56283,6,10),(57093,6,11),(56305,6,12),(0x1672724c,6,35),(28231,7,7),(56499,7,8),(56544,7,9),(56615,7,10),(56335,7,11),(57210,7,12),(28357,8,8),(56720,8,9),(56342,8,10),(56872,8,11),(56611,8,12),(28362,9,9),(56399,9,10),(56909,9,11),(56606,9,12),(28941,10,10),(56238,10,11),(56747,10,12),(0x205955ad,10,36),(28999,11,11),(55599,11,12),(28138,12,12),(0x1df81b21,12,51),(0x59c310d4,13,35),(0x4eeafc26,14,35),(0x4465550f,15,36),(0xbe893f,16,43),(0x8ef1a5,18,43),(0xc690f4d,18,46),(0x36f10e1,18,52),(0x175c4fc,20,43),(0x21fdeaeb,22,36),(0x1b2ae2e3,23,35),(0x10c9f27c,23,46),(0x4c9cd2d5,24,36),(0x8dac96,24,43),(0x1340e725,25,46),(0x315860b,25,51),(0x1ab083c,26,35),(0x6f7ee96,27,36),(0x396465ff,28,36),(0x3d213a,28,43),(0x59284b,29,43),(0x4dd873f9,30,35),(0xdd82fde,30,36),(0x25da0bb,31,35),(0x1f89de48,31,36),(0x951fa0d,32,34),(0x2f0a903b,32,35),(0x4b7af737,32,36),(0x7def66,32,43),(0x686722c5,32,46),(0xf6319dc,32,49),(0x3309edae,33,35),(0x6bfca1e,33,51),(0xcfab00a,34,40),(0x3e123f,34,47),(0x7af5b43d,34,53),(0x47614510,35,51),(0x6f21519d,36,40),(0x8fce0df,36,43),(0x15d0df68,36,47),(0xbe444,38,43),(0x133128,39,43),(0x4d06e052,40,46),(0x6cdbfd,40,51),(0x199f439,43,46),(0x2d69be,43,52),(0x82445584,46,51),(0x29af1984,46,53),(0x35b837db,47,48),(0x1cbc1c59,47,49),(0x12f8cc3f,47,51),(0x689bf048,49,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1ffcc06,![0,2,-2,0,3,-2,1,-1,-2,-2,-1,1,4]),(0x3cd68,![0,8,-6,0,19,-3,-28,6,-3,-3,40,-10,-8]),(0xb7e294,![0,1,-1,0,-3,1,0,4,1,1,0,-3,-2]),(0xbe9a7,![0,10,-14,0,28,4,-25,0,4,4,-35,-35,40]),(0x1b1ab5b,![0,0,0,0,1,1,-2,3,1,1,2,-3,-4]),(0x6f5ef,![0,22,-20,0,27,-9,-6,19,-9,-9,30,-40,4]),(0x162b7a,![0,6,-9,0,40,-5,5,-39,-5,-5,-29,0,26]),(0x31492,![0,25,-34,0,5,5,25,-8,5,5,-40,6,-35]),(0x251ad,![0,15,-14,0,27,-4,-12,29,-4,-4,39,-30,-40])]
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
theorem conclusion : AffineWireTree.Solves t3870 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3870

namespace W113Vega13.C04.N3871
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3871
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3871.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xb01623191e4ba5ccbc,0x112011000011,[.raw 2 0x35f5ff5 23 0x12c021430052f142e012b0620021c0a18081202113213]⟩,⟨2,0x3d393578934ab9356e,0x110201000111,[.raw 2 0x35fdfd5 26 0x2ac35062b012a0a213c203c183c0e02ac0002c511012e020704]⟩,⟨2,0x4cd9c12a7bd8b92cb8,0x1002100111100,[.raw 2 0x1fdf55f 23 0x1430052f142e012b0620021c0a18081202113213012c02]⟩,⟨2,0x7d568adb8e3f75edd0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x1250fec299a63434ec,0x1012010000111,[.raw 2 0x1df7fd5 10 0x130020132012d012806]⟩,⟨2,0x124c2876bf933b9ae8,0x1002100111101,[.raw 2 0x1fdf55d 10 0x1320130012806012d02]⟩,⟨2,0x48927af8aefd8b6b4,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013502]⟩,⟨2,0x5944c181f239ae2682,0x1001010110120,[.raw 2 0x1f775df 32 0x4b344b334b304b2d0d2b042904261e20281a3c191e181e0f02c5190135020304]⟩,⟨2,0xb667ee4b4f5f016984,0x110201001110,[.raw 2 0x35fdf57 17 0x1935012b01263203190901340207020006]⟩,⟨2,0x3a1c48ee52430d3d10,0x110201001111,[.raw 2 0x35fdf55 29 0x19351430052e012b02210a200c1f02160a12020e280337170134020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3871.length) := [(0x256b44bb0488da4acac,0,16),(0x115988068ee39b40ae,0,42),(0x294e4d202c613c08530,3,13),(0x4c9d91eb5f079c187da,3,50),(0x689e099e2c804e4494,7,15),(0x11b38e05eedeb8d353e,7,48),(0x22ddb751a4c2a224802,7,49),(0x296d85cfe75942161ce,7,52),(0x91e44db37ba87c849a0,12,12),(0x2a1104b4aca150c5e08,12,50),(0xa8c194fe8c91a2ac30,13,13),(0x402aaffeeb79c9a34b0,13,35),(0x973e77b18d27f48f4,13,43),(0xb14759d900fdc0952,13,45),(0x8c85007b9035cb674c,13,49),(0x28bbe3991aba068d32e,13,53),(0x47181f7e38e31cd4514,14,35),(0x34722dc9826bf0cc2,14,43),(0x1d825f18334f87c376e,14,46),(0xdc996cfbf530c48f6,14,47),(0x64bb75e56ec5f57ee,14,49),(0x7bf1f7dad4f94a6a78,14,50),(0x92bc8d55175c7b87de,14,52),(0x1dcfef74beb217dcc92,14,53),(0x8de3202c7e1c3a54,15,24),(0x5efff2a704c06d131c,15,31),(0x4353671b524117ee4d0,15,35),(0xa9d88aeea66d6a2524,15,48),(0x903a0d14afb9239114,16,32),(0x72b5600473d57f000,16,43),(0x8b2b55c640723a40b4,17,35),(0x300cf72ee4e357ce4,18,43),(0x2fc4454d843439492,18,50),(0x16f2ac317f6ba209d0c,21,35),(0x32b032a9b0d7d122830,23,35),(0x110bcd49118e4dc8832,23,52),(0x40b0a9152e653b0bd0,24,24),(0x12427eac56a1073bd8e,24,49),(0x279b8087e5a5d89b26,24,52),(0x502d3d577843d84bcc,25,32),(0x4a9d4075b30e0e614,25,43),(0x56ba05653bfb91e7ec,25,47),(0x7061abf29e54858cd0,25,49),(0x191017d0546e600e2a2,25,52),(0x113f0161b99d51ae1f4,25,53),(0x12884a7d981c580298,26,32),(0x6438cbda4d85685b58,26,35),(0x38624535d2feadcf8c,26,36),(0xd9f3b7e1dba4801118,28,36),(0x9bf44dbc94b081ce20,31,36),(0x276f795bba7043e0252,31,48),(0x2e1b40f68827d08df8,31,52),(0x196fdf3426dcfad6a84,31,53),(0x13e38cc7af7ecf178d8,32,34),(0xf016aff22bf0c3756,32,41),(0x188a63f554467396,32,43),(0x10b526c6fa94d7646da,32,45),(0x29c8de5b335fe493988,32,46),(0x2f45031b088d89b5ca,32,51),(0x2378379581623b31632,32,53),(0xb847ac21fdf5b3c54c,33,35),(0x7e5d8d419fd382d5ca,35,43),(0x18105271839b77aceae,35,47),(0x7a82e4dbf814fc597a,36,38),(0x190ab4606dae8e74b3e,36,40),(0x910120354ccbebe24,38,49),(0x5a6fa78c7464238bc,38,51),(0x20aaff41f58307b7d,39,43),(0x49df256251470c3ac,39,51),(0x6e6d768c870b6df3,42,51),(0x1bc73ec971bf21f8c,43,43),(0x1578f480a97dbfbb50,43,47),(0x1e9717beb5e2a862b2,43,50),(0x544cf359c4610d266d,43,53),(0x383324a16aed9de7375,44,44),(0x218ca2ca4d7ca29a97,44,52),(0x366a21a2bca642b0e,44,53),(0xdc346a0c2f94ff22c4,45,45),(0x509e8adb1e5eda3a69,47,51),(0x12e1c508782543ddc82,49,49),(0x2c0377b9dff84b7204,51,53)]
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
theorem conclusion : AffineWireTree.Solves t3871 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3871

namespace W113Vega13.C04.N3874
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3874
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3874.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x209f9,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x42eea,0x1002100111100,[.raw 2 0x1fdf55f 23 0x1430052f142e012b0620021c0a18081202113213012c02]⟩,⟨2,28028,0x1002100111101,[.raw 2 0x1fdf55d 10 0x1320130012806012d02]⟩,⟨2,0x19039,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x26c20,0x1012010000111,[.raw 2 0x1df7fd5 10 0x130020132012d012806]⟩,⟨2,17092,0x1110010200110,[.raw 2 0x15f7fd7 14 0x1320130012d022402230a012802]⟩,⟨2,0x3f0cb,0x110201000110,[.raw 2 0x35fdfd7 12 0x133020b04012e0207020006]⟩,⟨2,2648,0x1001200111001,[.raw 2 0x1f7f57d 33 0x12e02000402932d0b2b062606a02432200a1f3c1b0a190a0f320e01c80704a617]⟩,⟨2,1932,0x1001210111001,[.raw 2 0x1f7757d 12 0x12e02070200060133020b04]⟩,⟨2,23060,0x1002100111001,[.raw 2 0x1fdf57d 13 0x12e020004192c012b01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3874.length) := [(650,0,0),(1218,0,1),(1179,0,2),(1239,0,3),(1300,0,4),(1304,0,5),(1276,0,6),(1194,0,7),(1294,0,8),(1268,0,9),(1217,0,10),(1243,0,11),(1273,0,12),(0x21324,0,25),(0x80f9a,0,36),(60384,0,41),(0x1bc535,0,47),(0x16bde3,0,50),(719,1,1),(1423,1,2),(1357,1,3),(980,1,4),(1399,1,5),(1257,1,6),(1092,1,7),(1366,1,8),(1364,1,9),(843,1,10),(1453,1,11),(721,1,12),(440,2,2),(532,2,3),(1521,2,4),(961,2,5),(1231,2,6),(1883,2,7),(882,2,8),(886,2,9),(2334,2,10),(1050,2,11),(1856,2,12),(0x25a28c,2,36),(263,3,3),(0x119f8d,3,4),(1157,3,5),(1322,3,6),(1651,3,7),(1169,3,8),(1174,3,9),(1904,3,10),(1260,3,11),(1276,3,12),(5798,3,43),(0x26098,3,47),(0x2f057d,3,50),(0x6a0eb,3,51),(427,4,4),(1451,4,5),(1032,4,6),(1456,4,7),(1473,4,8),(1494,4,9),(1135,4,10),(987,4,11),(947,4,12),(0x13da01,4,34),(0x16e980,4,36),(0x1a73c0,4,44),(0x57dca,4,48),(0x56558,4,49),(0xc305e,4,51),(589,5,5),(1511,5,6),(1057,5,7),(1211,5,8),(1231,5,9),(1150,5,10),(1489,5,11),(1252,5,12),(159,6,6),(1759,6,7),(1537,6,8),(1551,6,9),(1506,6,10),(1184,6,11),(650,6,12),(373,7,7),(1043,7,8),(997,7,9),(949,7,10),(1151,7,11),(2023,7,12),(0x1f01d6,7,35),(626,8,8),(1254,8,9),(1109,8,10),(1538,8,11),(1230,8,12),(593,9,9),(1141,9,10),(1571,9,11),(1216,9,12),(451,10,10),(774,10,11),(2074,10,12),(34073,10,43),(763,11,11),(376,11,12),(0x243d2d,11,35),(0x27900,11,43),(898,12,12),(44699,12,43),(0x5e169,12,50),(0xbe9f8,13,35),(0x53b02,13,53),(0x203bc9,14,35),(0xc72ec,14,36),(0x296b4,14,53),(0x51a03,15,36),(43189,15,48),(17647,15,52),(25599,16,43),(4629,18,43),(0x45b4c,22,53),(0x92c29,23,34),(0x6f36c,23,46),(0x4effb,24,34),(0x7f82e,24,36),(0x363d4,24,49),(0x2fbec,25,35),(0xa4d41,25,36),(0x1943f7,25,46),(0xae898,25,52),(0x67f57,26,36),(96412,26,51),(0x30355,28,53),(2676,29,43),(0x19db9c,32,35),(0x3f42e1,32,36),(0x3b649,32,44),(0x2183da,32,46),(0x3eedc,32,48),(0x60e06,32,52),(0x4d9be,32,53),(0x24a54,33,53),(0x208df6,34,47),(0x6c546,34,52),(0x1559c8,35,35),(0x84ab0,35,36),(0x21cf3,35,43),(0x1aa5c,35,50),(0x5c669,35,52),(0xabddb,36,44),(0x8a5c0,36,48),(0x29d546,36,52),(3897,38,53),(15788,43,46),(15699,43,50),(97396,43,51),(0x20c9f7,46,50),(0x76c4e,46,51),(0x1742b5,46,52),(0x93ff7,47,48),(0x677ec,47,52),(0xd2bcf,50,50),(0x39041,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(773,![0,15,-30,-13,-1,6,18,-16,8,8,-22,28,-40]),(1438,![0,10,-2,4,23,-15,23,-15,-15,-15,-5,3,40]),(336,![0,6,-5,-10,1,0,-40,32,0,0,34,-14,2]),(317,![0,4,1,15,40,-14,-11,-20,-14,-14,17,27,34]),(4539,![0,12,-40,-32,10,-3,18,1,-3,-3,11,17,-13])]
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
theorem conclusion : AffineWireTree.Solves t3874 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3874

namespace W113Vega13.C04.N3875
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3875
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3875.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x37e2b,0x1002100111100,[.raw 2 0x1fdf55f 23 0x1430052f142e012b0620021c0a18081202113213012c02]⟩,⟨2,0x2d13b,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x21a67,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x221e9,0x1012010000111,[.raw 2 0x1df7fd5 10 0x130020132012d012806]⟩,⟨2,15586,0x1002100111000,[.raw 2 0x1fdf57f 23 0x12e0219351934372c012b0c20021b021a0a180c0e3c13]⟩,⟨2,39431,0x1001210111001,[.raw 2 0x1f7757d 12 0x13502070203060133020b04]⟩,⟨2,0x31215,0x110201000110,[.raw 2 0x35fdfd7 12 0x133020b0401350207020306]⟩,⟨2,27551,0x110201000111,[.raw 2 0x35fdfd5 14 0x13501340133020b08012e020704]⟩,⟨2,25069,0x1110010200110,[.raw 2 0x15f7fd7 14 0x1320130012d022402230a012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3875.length) := [(3095,0,0),(6278,0,1),(6303,0,2),(6216,0,3),(6229,0,4),(6207,0,5),(6272,0,6),(6158,0,7),(6244,0,8),(6177,0,9),(6242,0,10),(6261,0,11),(6168,0,12),(0x9ec8d,0,25),(0xf340e,0,32),(0x5c2726,0,36),(3124,1,1),(6204,1,2),(6229,1,3),(6223,1,4),(6198,1,5),(6403,1,6),(6378,1,7),(6023,1,8),(6179,1,9),(6153,1,10),(5862,1,11),(6798,1,12),(3059,2,2),(6357,2,3),(6501,2,4),(6378,2,5),(5759,2,6),(5756,2,7),(6290,2,8),(6470,2,9),(5923,2,10),(7258,2,11),(5840,2,12),(0x82f0d4,2,36),(3170,3,3),(6462,3,4),(6168,3,5),(6065,3,6),(5859,3,7),(6247,3,8),(6213,3,9),(6140,3,10),(6841,3,11),(6103,3,12),(3313,4,4),(5931,4,5),(6465,4,6),(6025,4,7),(5980,4,8),(5943,4,9),(6140,4,10),(6345,4,11),(7035,4,12),(0xe954a,4,36),(0x7e0e5,4,44),(0x25352e,4,45),(0x677c5,4,48),(0x8c2c1,4,51),(3151,5,5),(6025,5,6),(6443,5,7),(6343,5,8),(6306,5,9),(6393,5,10),(5970,5,11),(5871,5,12),(3317,6,6),(6609,6,7),(6030,6,8),(5994,6,9),(6553,6,10),(5674,6,11),(6939,6,12),(2874,7,7),(6531,7,8),(6476,7,9),(5927,7,10),(6892,7,11),(4962,7,12),(3191,8,8),(6334,8,9),(6453,8,10),(5936,8,11),(6033,8,12),(3147,9,9),(6406,9,10),(5889,9,11),(5974,9,12),(2981,10,10),(6749,10,11),(5559,10,12),(2600,11,11),(7840,11,12),(3064,12,12),(47750,12,43),(0xede6d,13,35),(0x1288a5,13,36),(0x17e50e,14,35),(11435,14,43),(0xf1f82,15,35),(0x5e52f,15,36),(8799,15,51),(0x33389,15,52),(0x24b2a,15,53),(27761,16,43),(0x5c6c7,16,52),(0x234d3,17,52),(5488,18,43),(70919,19,52),(0x44488,21,35),(1544,22,43),(0x588e9,23,34),(0x5f57e,23,46),(62093,23,52),(0x58dbd,24,34),(0x45f86,24,36),(0x7252d,24,46),(0x40a06,24,48),(0x39fd3,24,49),(0x6d536,25,35),(0x1b51f,25,36),(0x1aaee9,25,46),(0x9a719,25,52),(82647,26,51),(0xa4b1d,26,52),(0x8a2ee,26,53),(8238,29,43),(0x422cf,32,34),(0xf5785,32,35),(0x28dada,32,36),(11675,32,43),(0x19d9e,32,44),(0x1d7ed1,32,46),(0x9a81f,32,52),(0x24f71,33,35),(3805,33,43),(0x61a44,34,51),(0x32b08,34,53),(0x19fec,35,43),(0x6a452,35,47),(0x23d2af,35,50),(0xda4a3,35,51),(0x5dbc9,35,53),(0x1805ad,36,47),(0x14cb5b,36,50),(0x6b469,40,49),(14453,43,45),(62756,43,50),(65762,43,51),(0x59d91,46,47),(0x451c48,46,50),(0xd791f,46,51),(0x2361d1,46,52),(0xd41c8,46,53),(0x4d7d2,47,48),(0x4b4b8,47,49),(0x1106f1,47,52),(84018,50,50),(0x8069c,50,52),(0x44847,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23611,![0,2,-1,0,4,-2,-1,-4,-2,-1,4,2,3]),(389,![0,8,-30,-15,1,6,18,-20,8,8,-13,34,-40]),(1000,![0,11,-3,3,26,-16,21,-16,-16,-16,-7,10,40]),(519,![0,33,-40,-20,10,-2,4,1,-2,0,-2,8,-22]),(866,![0,7,-8,-10,-9,4,-40,40,4,4,33,-24,-6]),(2559,![0,15,-40,-24,-7,4,27,3,4,4,-2,-4,-28]),(383,![0,9,-27,-13,39,-14,-5,-13,-14,-14,40,31,26])]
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
theorem conclusion : AffineWireTree.Solves t3875 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3875

namespace W113Vega13.C04.N3877
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3877
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3877.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1fb6e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,57366,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x33aec,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012c02]⟩,⟨2,64759,0x1001210111000,[.raw 2 0x1f7757f 12 0x12e0207040133020b020006]⟩,⟨2,12921,0x1001210111001,[.raw 2 0x1f7757d 12 0x12e02070200060133020b04]⟩,⟨2,86913,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135022404]⟩,⟨2,3037,0x1002100111000,[.raw 2 0x1fdf57f 21 0x12e021935372c012b0c200c1b021a0c0e32005511]⟩,⟨2,68068,0x1001200111000,[.raw 2 0x1f7f57f 27 0x12e02192c012b64240a20021f0c1b0219020f0a0e280732005017]⟩,⟨2,61630,0x110201000110,[.raw 2 0x35fdfd7 12 0x133020b04012e0207020006]⟩,⟨2,40231,0x110201000111,[.raw 2 0x35fdfd5 12 0x133020b020006012e020704]⟩,⟨2,0x1be49,0x1001010111200,[.raw 2 0x1f7757f 10 0x135020133020b020006]⟩,⟨2,4603,0x1001010111201,[.raw 2 0x1f7757d 10 0x1350200040133020b04]⟩,⟨2,68247,0x110201001111,[.raw 2 0x35fdf55 14 0x133020b02030200080134020704]⟩,⟨2,30251,0x1012010000111,[.raw 2 0x1df7fd5 10 0x130020132012d012806]⟩,⟨2,3411,0x1112010000110,[.raw 2 0x15f7fd7 10 0x1320130012d06012802]⟩,⟨2,42720,0x1110010200110,[.raw 2 0x15f7fd7 14 0x1320130012d022402230a012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3877.length) := [(28922,0,0),(59746,0,1),(58313,0,2),(0x2ba897,0,3),(58875,0,4),(58723,0,5),(59777,0,6),(58940,0,7),(58746,0,8),(59191,0,9),(58761,0,10),(59031,0,11),(58244,0,12),(0xdede2,0,46),(30457,1,1),(59645,1,2),(58597,1,3),(59617,1,4),(58218,1,5),(57861,1,6),(57332,1,7),(58158,1,8),(57954,1,9),(59195,1,10),(59059,1,11),(59858,1,12),(28625,2,2),(58786,2,3),(58558,2,4),(58873,2,5),(60056,2,6),(59239,2,7),(58822,2,8),(59400,2,9),(58508,2,10),(58774,2,11),(57713,2,12),(29531,3,3),(59049,3,4),(59026,3,5),(59099,3,6),(0x28fc92,3,7),(59070,3,8),(59059,3,9),(59077,3,10),(59087,3,11),(59036,3,12),(0x9efa3,3,13),(0xfb612,3,14),(0x7322f,3,32),(0x5eb09,3,33),(0x3a6f19,3,36),(0x1326c4,3,50),(0xad2ac,3,53),(29968,4,4),(58518,4,5),(58797,4,6),(57893,4,7),(58559,4,8),(58527,4,9),(59534,4,10),(59572,4,11),(59869,4,12),(29406,4,51),(29641,5,5),(59327,5,6),(59689,5,7),(59290,5,8),(59378,5,9),(58772,5,10),(58806,5,11),(58468,5,12),(29122,6,6),(59393,6,7),(59331,6,8),(58915,6,9),(59052,6,10),(58788,6,11),(59504,6,12),(30296,7,7),(59710,7,8),(59731,7,9),(58461,7,10),(58399,7,11),(58008,7,12),(29644,8,8),(59381,8,9),(58779,8,10),(58826,8,11),(58521,8,12),(29639,9,9),(58778,9,10),(58703,9,11),(58770,9,12),(29660,10,10),(59360,10,11),(59437,10,12),(29684,11,11),(59647,11,12),(29678,12,12),(74314,12,13),(38186,12,33),(45022,12,43),(0x21382,12,50),(7315,13,13),(43064,13,46),(0x151551,14,35),(13504,14,43),(0x10e7cf,15,35),(0xcd37d,15,36),(0x252cd,17,36),(0x7b1da,18,35),(10116,18,43),(0x4d338,18,52),(0x75d05,19,35),(0x2a5d3,21,35),(0x93303,24,36),(0x1a312,25,35),(0xaaa2e,25,46),(0xdc699,26,35),(0x771cd,26,36),(40878,26,51),(54530,28,35),(0x1921e5,28,36),(0x60131,30,35),(0x571e1,31,34),(0x48728,31,36),(11815,31,43),(693,31,45),(0x2e376,32,35),(70647,32,45),(0xc5db3,32,46),(0x198bf,32,49),(0x159825,33,35),(0x3b2c9,33,36),(0x83694,33,46),(0xf3917,34,49),(0x192a31,34,51),(0x201821,34,53),(0xc45a5,35,35),(851,35,42),(0x2703f,36,40),(0x2bd2e,36,43),(0x2e0a4e,36,47),(29771,36,50),(581,38,43),(11572,43,50),(51049,43,51),(0x86d6b,44,51),(0x34f41,45,51),(0x10b62c,45,53),(0x42caeb,46,53),(0x19a424,48,53),(0x3c5de,49,50),(9263,49,51),(0x4a21a,49,53),(0x47952,50,50),(31845,51,51),(2899,51,52),(0x6de94,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1223,![0,33,-11,0,31,-17,-9,-40,-17,-18,17,18,29]),(37394,![0,2,1,0,-1,1,-3,-2,1,1,-1,2,-4]),(729,![3,19,7,0,-9,9,-33,-25,9,14,-11,22,-40]),(404,![30,-15,40,0,0,4,-31,-1,4,-10,4,-5,22])]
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
theorem conclusion : AffineWireTree.Solves t3877 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3877

namespace W113Vega13.C04.N3878
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3878
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3878.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x390196529d7d552e3e,0x1002100111100,[.raw 2 0x1fdf55f 23 0x1430052f142e012b0620021c0a18081202113213012c02]⟩,⟨2,0x72a64bb651ea263c46,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0xa5c2656dc58da4527a,0x112011000011,[.raw 2 0x35f5ff5 23 0x12c021430052f142e012b0620021c0a18081202113213]⟩,⟨2,0x273751603ff22d91fe,0x1002100111101,[.raw 2 0x1fdf55d 10 0x1320130012806012d02]⟩,⟨2,0x4bbe0ccbf79fdbaa,0x1200100111101,[.raw 2 0x1fdf55d 8 0x132020004012d02]⟩,⟨2,0x493585a1db7d0c30c4,0x110201000110,[.raw 2 0x35fdfd7 15 0x1935012b01261907012e0207020006]⟩,⟨2,0x22e3cdeb3dc312cc6,0x110211001110,[.raw 2 0x35f5f57 36 0x323332324b2e01af2d082b03261e2001821f32171e10140f1e0d640302f71b0134020004]⟩,⟨2,0x7055ae809b93b05cce,0x110201001110,[.raw 2 0x35fdf57 17 0x1935012b01263203190901340207020006]⟩,⟨2,0x63f917ed4cf1849c3e,0x110201001111,[.raw 2 0x35fdf55 29 0x19351430052e012b02210a200c1f02160a12020e280337170134020704]⟩,⟨2,0x5f8e5da40600073ec4,0x1001010110120,[.raw 2 0x1f775df 26 0x1963401962c0d2b01290726461a3c193c0f02c5110135020304]⟩,⟨2,0x1484be456d0643bdee,0x1012010000111,[.raw 2 0x1df7fd5 10 0x130020132012d012806]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3878.length) := [(0x122afa5da45b5e1d6f8,0,16),(0xb41c760e37fd080d6,0,42),(0x2cfd961e63f9e5d08c8,3,13),(0x472ee077f7a6c0e46d8,3,50),(0x397b73a94152089df4,7,15),(0x2da6736afd03f9a86a4,7,34),(0x111b96621a0d32e0a00,7,48),(0x3362fcf31343c9b3654,7,52),(0x4404727aa91e3659f28,12,12),(0x5f3b6e769571c0be4,12,43),(0x24683b6dc9e1c0124c0,12,50),(0xaf027bff083642fd54,13,13),(0x4266daff300183b3140,13,35),(0x98f1630df4100f5fa,13,43),(0x2a87dbef8107ba88b6,13,45),(0xc218807004c5c8a100,13,49),(0x46338110e8737861be,13,51),(0x21ee0cc10a0b8577cf4,13,53),(0x57f8489e991a4bfbcd0,14,35),(0x102aebbbd82cd3d1334,14,36),(0x131e18e73a72415e0,14,43),(0x1ceecfb18268b7eb846,14,46),(0x185f9a8fca8c528034,14,47),(0x83b88bf474af25a752,14,49),(0xb2b1ec811578d59732,14,50),(0x5456d0344434e1c92c,14,52),(0x1cf7d9cf51a902d4502,14,53),(0x44fe59b2c7f0feb84,15,15),(0x18556470033503d5ac,15,24),(0x54516257e3dd868bcc,15,31),(0x54cf6650126d1acac0,15,32),(0x3a0668addfb9b9ffd58,15,35),(0xe3a5dba8e0cb55638c,15,48),(0x60382f5420077986bc,16,32),(0x3ffe370422ac15e1c0,16,35),(0x4d47963dc6f423270,16,43),(0xb6e9be03725425ecc4,17,35),(0x6f251d7cc12c21f5cc,18,50),(0x7b630cf3b45cd65cdc,21,35),(0x2cf8953d53ec614ed74,23,35),(0x4f29dcd89029bd81d8,23,47),(0x4373c37d0dfd94c5a2,23,50),(0x38ac05791ebfecf8d8,23,51),(0xa37a95b5aa0607de00,23,52),(0x4a9a1baed65dc7f064,24,24),(0x13d21d1451fda0e3b46,24,49),(0xc352c3d524f12cb558,25,32),(0x1fcffd2135141b8d00,25,35),(0x2a2535c548ce23e892,25,46),(0x38ac05791ebfecf8d8,25,49),(0x1902e4f29a947ab44e6,25,52),(0x10203a5b6971396005c,25,53),(0x170bd339e56560c3e08,26,35),(0xb7b3672038d8e8c250,26,36),(0x5c84e63f0ebe91bddc,26,51),(0x95f38e3b77a2025040,28,36),(0x224c13bad247530d68e,31,48),(0x18c39d606a077c23150,31,53),(0x2d59be05cbefcbb17c0,32,34),(0x70148c7d54e1536780,32,36),(0x8ef59ffc53e13376,32,41),(0x1933464ef170d29375e,32,45),(0x285bc00f9bbee5ad1ea,32,46),(0xa12d11c1260c0f7ca,32,50),(0x2697ec230cc4ccb3e,32,52),(0x3142c12a7192c4e254a,32,53),(0x8107b30ce37bcfe5a2,33,50),(0x8512c43a677a5dabb0,35,43),(0x3392642eb8b9d7c7950,35,47),(0x5a6c6145bc8a7d7558,36,38),(0x1f0cf0fcbd88e032c,39,43),(0x1be6e7b61db40bbb4,43,43),(0x2335711c03aa6c852,43,46),(0x110bec1214e811d4cf,43,47),(0x4a9dd86a8dbd65033,43,49),(0x19fc7ca98dca4fc515,43,50),(0x2028180adbb82ea0a,43,52),(0x4c248a1d4515a1cb52,43,53),(0x3724d505e97583c471b,44,44),(0x824c1bbbd9f76f2deb,45,45),(0x15617f54102006205f,47,50)]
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
theorem conclusion : AffineWireTree.Solves t3878 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3878

namespace W113Vega13.C04.N3882
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3882
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3882.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x30fd5d3805285070579750,0x1102100111100,[.raw 2 0x17df55f 27 0x53519331931192e012b0a22021d0a1c0c180e11640b5517013202]⟩,⟨2,0x2e2b427a70553de22cfc8,0x1120100111100,[.raw 2 0x17df55f 8 0x12f020b04013202]⟩,⟨2,0x8b153b8691eae30f995242,0x21011000011,[.raw 2 0x3f75ff5 8 0x13202012f020b04]⟩,⟨2,0x3ae9cf7c2cfb64d7bd964,0x1112010000110,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x354276a17448dff1d84de8,0x1012010000110,[.raw 2 0x1df7fd7 8 0x131020128020b04]⟩,⟨2,0x6b6839b106541ca9f9f59a,0x110211000110,[.raw 2 0x35f5fd7 35 0x7d3403902d102b0b26089a2432200a1f6e1b0a190a0f01c80706a01701330132012e06]⟩,⟨2,0x1fa2d0f253e05bce4230b8,0x110211000111,[.raw 2 0x35f5fd5 29 0x193419331932192c012b64240a20021f161b0219020f28076919012e02]⟩,⟨2,0x11ffe42252de0b8215a442,0x112011000111,[.raw 2 0x35f5fd5 23 0x19331932372c012b0c20021b021a0a180c0e3c13012e02]⟩,⟨2,0x1ff6858991d58f14d3c1d0,0x2110011000111,[.raw 2 0x35f5fd5 6 0x13402012e02]⟩,⟨2,0x5830d398b32c96aa9253d6,0x1002100111100,[.raw 2 0x1fdf55f 23 0x1430052f142e012b0620021c0a18081202113213012c02]⟩,⟨2,0x1c61f4fa9810de98ecec7a,0x1100100111120,[.raw 2 0x17df55f 31 0xf355f2e0f2d072b3c241e231a211a1920121410200f01a00b01a019013202]⟩,⟨2,0xde0c9cd8c80c7cc9eb020,0x1110010001121,[.raw 2 0x15f7f5d 33 0x1350201962e01962d092b022a02297d2801af2419222d20191d37190f1801fa19]⟩,⟨2,0x1178ab31ad5cfd6eabe294,0x1001000111120,[.raw 2 0x1f7f55f 27 0x3c2e032b28230820081a06160611020e0e0d28034b15012c022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3882.length) := [(0x15488cc1a4acc505047ae60,7,15),(0x29063212bbb986e396eac4c,7,29),(0xcede031651013c9ad00cab0,7,34),(0x2ffb662f1c87f648bf7eb4,13,25),(0x5e9793094c3465880c857c,13,33),(0x263edec91cad15257587718,13,35),(0x4e01b66fdb520ffb416898,13,36),(0x14fbc50819829395a4fd6,13,43),(0x12a4e9dd4854301ec1979e8,13,45),(0x19231fde64ee369c1913b68,13,46),(0xcd37de6aa560f33d39512c,14,36),(0x2ae28e6ba9479d9d488a18,15,31),(0x1bc4c54cb7743530d334614,15,36),(0xa28296b1f158fca8e75a6,15,43),(0x558742271a7323ab435c72,15,53),(0xa040cea5ddf400b4a69208,16,32),(0x897f91003f4efa6af9d0d4,16,51),(0xaf5ea61e094f15757548,17,43),(0xcc7fa7b2f2e260c45fca70,18,18),(0x9f241af793f5e45887e9c4,18,32),(0x15a3e2bc40c22b9b78b56e,18,43),(0xb38598cc8c32c3f509436,18,45),(0x3a38bdd356f4c694da52,19,43),(0xf817c655b395d4c515a8,20,43),(0x18589c6873b5acecbda7f80,21,35),(0x78e8ec0323ee831b348148,21,36),(0x3947c52aecfca58b2615a2,21,53),(0x364cac4fc5a83b8e2e341f4,23,46),(0x43e37003ea1a1c8dcea93e,23,49),(0xab1d96eb17e64701dec48e,23,53),(0x4c851ae4a77edc3817ee84,24,24),(0x2803054e689680401c1c548,24,34),(0x88c448bd976ce792de4b4,24,43),(0x89d785c067c99c1dd93306,24,45),(0x4bc53d0d1d3dcb3da5689c,25,32),(0x6cdebcd53362dc2fd81484,25,35),(0x16941fb8c6654cd4b598c30,25,36),(0xbedfa9dcaa6d60371a61a,25,47),(0x142c9069f62bcd92ddd5c1a,25,50),(0x10b0df6782763a0216bf1a,25,52),(0x3d2201db9986ecc66efe28,25,53),(0x1b579f93a99d591d3195684,26,36),(0xa701b3b89ed1626650f02,26,43),(0x13810d2ad77a6a814fcbe18,26,53),(0x145d14f3df88269d3821c04,27,36),(0x972c14fa5aa333dba6ed4,29,43),(0xf6e72f1565283b994a3906,29,44),(0x790765233d6d69a942bda2,29,51),(0x66dfda6074dbb82e8d6644,31,34),(0x3fad0d8d5124130ff0f3ec,31,45),(0x91f0e2b71e8a24f44af4b4,31,50),(0xd79e9844b3b20a027d5a8,32,32),(0x3bd7954c1f0a092b971f24,32,33),(0xa41ecac3327c04782f6d50,32,36),(0x21265946ee9b3c611c333bc,32,46),(0x9af4238fc5237a30ad497e,32,47),(0x1e5a4558cd1cf8a76c59fe4,33,35),(0x34de1c03e2c37d5dd8f9fc4,33,36),(0x7b1b57bf10cd924e136c0,33,43),(0x75bc9bd3c70d594d878f08,33,45),(0x855e599fab560b38c27a28,33,53),(0x23610380f0cf12d6648c6c,34,51),(0x119dc6638951a060af62c,35,38),(0x1781dc70e3a001d5cd4c68,35,39),(0x13e5d7570121a52f58da44,35,41),(0x15e3ca8eb5aa61c6c3ab88,36,38),(0x1e6eaf25b5acce451043d4,38,50),(0x2239f49da47a41bc381d45,38,53),(0x3096484e81794ff009994,39,43),(0x10eec36aa26ac5417b56b,39,52),(0x10e8b8a8e78b134c42b67,39,53),(0x636738a9ca25388b753b,41,43),(0x8417a68f84b3f572515dc,41,50),(0x1701ae58a6b7f92a20e594,42,50),(0xfb6aa498ba8d5f4c0e91a,43,46),(0x35f2be68b19ff8aa0d99024,46,52),(0x49917015be3d17ffb0f1bc,47,52),(0x108e94ecc4260174e48e075,52,52),(0x19fc6256f24f403b5ecbd0f,52,53)]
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
theorem conclusion : AffineWireTree.Solves t3882 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3882

namespace W113Vega13.C04.N3883
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3883
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3883.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,41107,0x12011000011,[.raw 2 0x3df5ff5 25 0x132020f330a31192e012b081c08180611020f040e460b3715]⟩,⟨2,0x3a293,0x21011000011,[.raw 2 0x3f75ff5 8 0x13202012f020b04]⟩,⟨2,77437,0x1120100111100,[.raw 2 0x17df55f 8 0x12f020b04013202]⟩,⟨2,0x479fa,0x1002100111100,[.raw 2 0x1fdf55f 23 0x1430052f142e012b0620021c0a18081202113213012c02]⟩,⟨2,11193,0x1100100111120,[.raw 2 0x17df55f 29 0x192e022b14240a230621061908120610080f020d320b0a032d19013202]⟩,⟨2,0x28f3b,0x1112010000111,[.raw 2 0x15f7fd5 10 0x130020b040135020304]⟩,⟨2,1907,0x1100100111201,[.raw 2 0x17df57d 11 0x133021932012b01261907]⟩,⟨2,0x20708,0x110211000110,[.raw 2 0x35f5fd7 34 0x1963501963402ac2d0d2b0129072604d824461f3c1b3c0f04f11501330132012e06]⟩,⟨2,36147,0x110211000111,[.raw 2 0x35f5fd5 29 0x1435193419331932192c012b3c2402200a1f0e1b02190a0f5519012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3883.length) := [(1126,0,0),(856,0,1),(850,0,2),(1921,0,3),(2235,0,4),(1903,0,5),(1940,0,6),(1935,0,7),(1942,0,8),(1949,0,9),(1900,0,10),(1968,0,11),(1977,0,12),(0x1dcb3,0,31),(0x38f173,0,36),(1017,1,1),(2446,1,2),(1876,1,3),(664,1,4),(2154,1,5),(2170,1,6),(1845,1,7),(2144,1,8),(2016,1,9),(1436,1,10),(1938,1,11),(1548,1,12),(0x1d4f2,1,35),(1209,2,2),(2021,2,3),(1210,2,4),(1865,2,5),(1731,2,6),(1733,2,7),(1856,2,8),(1732,2,9),(2154,2,10),(1648,2,11),(1931,2,12),(0x333965,2,36),(854,3,3),(0x2a0172,3,4),(1643,3,5),(1500,3,6),(1755,3,7),(1632,3,8),(1672,3,9),(1788,3,10),(1530,3,11),(1659,3,12),(0x3402d,3,23),(0x1458af,3,24),(0x868ca,3,26),(0x169b0e,3,32),(12121,3,38),(0x17b9d2,3,47),(0x22785a,3,52),(764,4,4),(2141,4,5),(2679,4,6),(1833,4,7),(2185,4,8),(2179,4,9),(1050,4,10),(1974,4,11),(1563,4,12),(0x30e86b,4,34),(733,5,5),(1400,5,6),(1723,5,7),(1470,5,8),(1516,5,9),(2009,5,10),(1607,5,11),(1972,5,12),(7,6,6),(2439,6,7),(1390,6,8),(1429,6,9),(2885,6,10),(2061,6,11),(1679,6,12),(644,7,7),(1707,7,8),(1751,7,9),(1181,7,10),(1727,7,11),(1603,7,12),(0x9ee1fc,7,34),(0x58db17,7,36),(0x27d34,7,46),(0x299a91,7,49),(730,8,8),(1498,8,9),(1987,8,10),(1629,8,11),(1959,8,12),(768,9,9),(2047,9,10),(1669,9,11),(2039,9,12),(274,10,10),(1330,10,11),(1305,10,12),(0x1b78db,10,35),(1045,11,11),(1683,11,12),(361,12,12),(0x35e47,12,32),(0x4e1056,12,35),(39204,13,50),(6241,14,51),(0x9b584,15,36),(0x6abd2,15,52),(9484,16,43),(0x1d15d,16,51),(2114,17,43),(3719,18,43),(33931,18,50),(0x69a78,18,51),(0x1bec9,19,35),(0x32462,19,50),(9470,20,43),(0x3f8ef,22,51),(5406,23,43),(0x125f03,23,46),(0x2ff67,23,50),(0xd8400,24,36),(18933,24,43),(12008,25,33),(32231,25,34),(21518,25,50),(0x47386,26,36),(0x8963c,28,35),(0x5b227,28,36),(0x22af7,29,35),(76187,29,36),(0xab2f2,30,50),(0x736c7,31,46),(0x884b6,32,35),(0x258eda,32,36),(17889,32,43),(73516,32,44),(0x94c6d,32,45),(0x14bb00,32,46),(0x9f851,32,51),(0x598c6,33,35),(0x12e8b4,33,36),(0xaa119,33,44),(81718,33,51),(0x58090,33,52),(0x67006,35,37),(18388,35,39),(0x1e0d70,35,52),(0x86de5,36,47),(3963,39,43),(41895,39,51),(62,43,43),(33615,43,47),(69911,43,51),(3416,43,53),(0xa7695,45,50),(0x3c043,47,51),(0x1b4af,47,52),(12029,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(12874,![0,2,-2,0,3,0,-4,2,0,0,0,2,-3]),(0x1aaa1,![0,4,-4,0,3,-1,3,-3,0,0,-4,0,2]),(201,![0,15,-5,0,30,-14,-39,20,-14,-14,40,7,18]),(30,![0,35,-30,0,35,-14,40,-40,-14,-14,-10,17,17]),(1253,![0,5,-11,-7,11,6,-16,-6,6,6,-3,22,-40]),(161,![0,15,-23,-19,6,5,19,-24,5,5,-33,40,-33]),(502,![0,25,-10,-3,40,-17,-20,21,-17,-17,25,33,7])]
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
theorem conclusion : AffineWireTree.Solves t3883 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3883

namespace W113Vega13.C04.N3885
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3885
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3885.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4169435f96aa0e447310,0x21011000011,[.raw 2 0x3f75ff5 8 0x13202012f020b04]⟩,⟨2,0x47642ac724c8cd1c00cc,0x112011000011,[.raw 2 0x35f5ff5 23 0x12c020f341430142f052e012b021c0a18081208114113]⟩,⟨2,0xaefbe5b1756ee971dd0,0x1120100111100,[.raw 2 0x17df55f 8 0x12f020b04013202]⟩,⟨2,0x316cbb83a9316371f3c,0x1012011000011,[.raw 2 0x1df5ff5 17 0x132020c0419341933192c012b0126190b]⟩,⟨2,0x23c7f3e43412f1ac1e20,0x1112011000011,[.raw 2 0x15f5ff5 23 0x12c020c04283414331432012b0820021c0a18080e2d11]⟩,⟨2,0x1e76ac8db8ad20afa370,0x1002100111100,[.raw 2 0x1fdf55f 23 0xf341430142f052e012b021c0a18081208114113012c02]⟩,⟨2,0xa8e3b21fec8f047a920,0x1102100111100,[.raw 2 0x17df55f 25 0x3c340533022b021d021a141204110210160f180e4115013202]⟩,⟨2,0xc5a3b4aaa43fd6a84e8,0x110211000110,[.raw 2 0x35f5fd7 35 0x2932d0b2b062606a02432200a1f3c1b0a190a0f320e01c80704a61701330132012e06]⟩,⟨2,0x8a530305e36897c771c,0x1110211000110,[.raw 2 0x15f5fd7 27 0x192d062b0527062604d8243c0e320d320c02ac1101340133013206]⟩,⟨2,0x13710a263068635fc764,0x1110211000111,[.raw 2 0x15f5fd5 25 0x12b012a012901d224142114170a100a0f3e0e019b13013402]⟩,⟨2,0x58852b862773a47b498,0x1112011000111,[.raw 2 0x15f5fd5 27 0x12a0329012703261e210a1f1e1a0a160a1201880e02d415013402]⟩,⟨2,0x2bd4430868fc822feee0,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x1035f3bd57a8c054a058,0x102101111000,[.raw 2 0x37dd57f 32 0x18c3401912d032b38201c1f021b021a1c191a185812040f780b029819013002]⟩,⟨2,0x11a64d8fa5a034d70a00,0x1100100111102,[.raw 2 0x17df55f 6 0x13302013202]⟩,⟨2,0x1a913ab9af5c0b04971c,0x1012010000111,[.raw 2 0x1df7fd5 32 0x13002018c3401912d032b38201c1f021b021a1c191a185812040f780b029819]⟩,⟨2,0x37fc6b4c19273e60620,0x1112010000111,[.raw 2 0x15f7fd5 10 0x130020b040134020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3885.length) := [(0x3a97c7c345f034a887d0,0,41),(0x43fe0c8f1fa1f376ad8,0,42),(0x181990f58f313326e4e68,12,47),(0x52e8061e987d297410f0,13,13),(0x24f4ca890401e9bb0790,13,16),(0xe9ef7546c34f27a2ec0,13,18),(0x1fcf8dd654d74b47b588,13,33),(0x52a9c38053340d2fc950,13,35),(0x854f7bca99544a96624,13,51),(0x315e7e5e93178987a258,13,52),(0x185ffb3f983b7f9a9100,13,53),(0xd48911f5a09b98f30900,15,34),(0xcf1a714dbbd3545138a8,15,35),(0x2252bb30871ebd3f5dc98,15,36),(0x144f871a1053c51fbe8,15,43),(0x941d821b85becb88aea,16,43),(0x4a86e49b17c988f52660,16,51),(0xa282f26ae248c3cd958,17,43),(0x7d4be6a895d8a01e4e90,18,18),(0x7f3e3759535d2d1ed620,18,32),(0xf62aec7b7de729c2e1c,18,43),(0xe93b617f60518fdb6e,19,43),(0x1f20b60f34b97713c558,20,51),(0x399cc18ff2a09bea3f5c,20,53),(0x6d0e2b5d76c0ecc9d380,21,36),(0xac031c859c6dd02aef28,22,53),(0x5639aa95e6dbcb79c3a,23,43),(0xbc3ae3b91c55dff8a670,23,46),(0x6e856464264e608a3ea0,23,51),(0x13b88949a5d9bbba368,24,34),(0xeef771daf6b3cb4d1d00,24,46),(0x12eaf0c88f49a44fc76a4,24,48),(0x434e29bd0221c6ae2588,24,49),(0x143f1a5be276f78f26d0,24,51),(0x145a6414c68781153c138,24,52),(0x11f5532e6af00b8ede8f0,25,35),(0x8a1b71c4e7952be3c90,25,43),(0x22409470dba849987b69c,25,46),(0x10d2d42781242e23036bc,25,48),(0x5ff67715739b988a2fe8,25,52),(0x257bf2052e89d04bae120,26,36),(0x372951707aa0b96314,26,51),(0xde58caf0a70d0acb4d94,26,53),(0x78046f3551102ee07058,29,36),(0x860cfa96254286b13ffc,29,45),(0x8c6f23b0c91aa04d3880,29,52),(0xce7bb9227c7266c16d28,29,53),(0x17de7483089348ca9528,30,52),(0xebb40c742eb1c035dfb0,31,52),(0xacaaf62d5b35bdf2d6a8,32,36),(0x7324b8bb438e89a0b9c,32,43),(0xf63f80d89a395744844,32,45),(0x14356d5998291651c8058,32,46),(0xbf5b16a4e4e9d7d0a030,32,50),(0x132242b9b3b68a9d3f138,33,35),(0x27266cde4271da47054d8,33,36),(0x2216eb7f0b0b7c0e8cc,33,43),(0x2d8f07b82639d4613130,35,38),(0x189bf233f0c1b9188f30,35,41),(0x161b1d4a74769581660f4,35,47),(0x558ee6a8684f7b60abc0,36,38),(0x39bc3a61a138a50bcc1c,36,41),(0x5a6fc611d5ecbdd4f04,36,43),(0xbfb538e0e4e86185670,38,53),(0x59f63fc4b8900f0b930,39,51),(0xa9fb6fe8abd2efc2fc6,41,50),(0xf2a4909f0ac7e324de2,41,52),(0xb5d397757c21080c72e,41,53),(0xbeff28f0119edeb8b5,42,43),(0x177a28ce94f5be7f395c,42,50),(0x5c974cf4bcfe5f4864,43,43),(0xbbbfac513f995c33af5,43,47),(0x658cf035ef15900fe954,45,45),(0x95f9a0e13510d54de522,45,52),(0xee79e2fefcc43098dfa0,47,53)]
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
theorem conclusion : AffineWireTree.Solves t3885 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3885

namespace W113Vega13.C04.N3886
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3886
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3886.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,46855,0x12011000011,[.raw 2 0x3df5ff5 25 0x132023c340533022b021d021a141204110210160f180e4115]⟩,⟨2,0x2f00f,0x21011000011,[.raw 2 0x3f75ff5 8 0x13202012f020b04]⟩,⟨2,0x69ebe,0x1002100111100,[.raw 2 0x1fdf55f 23 0xf341430142f052e012b021c0a18081208114113012c02]⟩,⟨2,11654,0x1002100111101,[.raw 2 0x1fdf55d 26 0xf3441336930192f022b41280620041c14181a12019b15012d02]⟩,⟨2,4296,0x11011200010,[.raw 2 0x3d75ff7 30 0x2d35193473321931192d01270a2464231220121e12190810018c19013302]⟩,⟨2,0x23328,0x110211000110,[.raw 2 0x35f5fd7 35 0x2932d0b2b062606a02432200a1f3c1b0a190a0f320e01c80704a61701330132012e06]⟩,⟨2,27198,0x110211001110,[.raw 2 0x35f5f57 36 0x7d2e01e12d0e2b092601c824322001be1f32173210320d01c80304bf1701350133013206]⟩,⟨2,0x220b7,0x1112010000111,[.raw 2 0x15f7fd5 10 0x130020b040134020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3886.length) := [(1431,0,0),(2670,0,1),(2580,0,2),(2790,0,3),(2730,0,4),(2776,0,5),(2818,0,6),(2861,0,7),(2758,0,8),(2838,0,9),(2839,0,10),(2809,0,11),(2815,0,12),(11531,0,41),(1898,1,1),(2054,1,2),(2557,1,3),(3792,1,4),(2410,1,5),(2886,1,6),(2373,1,7),(2522,1,8),(2312,1,9),(2309,1,10),(3273,1,11),(3161,1,12),(1933,2,2),(2857,2,3),(2182,2,4),(2988,2,5),(2525,2,6),(2769,2,7),(3063,2,8),(2872,2,9),(2829,2,10),(2051,2,11),(2139,2,12),(0x282fce,2,36),(1399,3,3),(2495,3,4),(2824,3,5),(2914,3,6),(2785,3,7),(2782,3,8),(2893,3,9),(2797,3,10),(2601,3,11),(2765,3,12),(0x9c56b,3,13),(0x4b7b0,3,14),(0x7b8e5,3,23),(0x23dd7a,3,24),(0xb78dd,3,32),(0x1812a5,3,47),(1722,4,4),(2419,4,5),(2557,4,6),(2730,4,7),(2391,4,8),(2467,4,9),(2633,4,10),(3445,4,11),(3034,4,12),(0xdd8985,4,36),(0x1c1ea4,4,44),(0x375cd2,4,45),(1438,5,5),(2735,5,6),(2887,5,7),(2839,5,8),(2921,5,9),(2889,5,10),(2567,5,11),(2636,5,12),(2102,6,6),(2086,6,7),(2720,6,8),(2786,6,9),(2114,6,10),(2266,6,11),(3601,6,12),(0x5126d7,6,35),(1614,7,7),(2870,7,8),(2899,7,9),(3252,7,10),(3028,7,11),(2355,7,12),(91434,7,33),(0x8ef6d,7,34),(0x221a0f,7,36),(0x825e9a,7,49),(0x433837,7,52),(0x6df40,7,53),(1401,8,8),(2903,8,9),(2871,8,10),(2559,8,11),(2619,8,12),(1464,9,9),(2936,9,10),(2614,9,11),(2676,9,12),(1642,10,10),(2930,10,11),(2318,10,12),(1784,11,11),(2830,11,12),(1749,12,12),(74232,12,15),(0x6cf48,12,23),(0xa3e1c,12,32),(0xe3acc,12,51),(15208,13,13),(34068,13,33),(0x183513,13,35),(0x1de5a,13,48),(0x5e7c6,13,50),(0x158cb3,15,35),(0x5df5b,15,36),(0x91da2,15,50),(0x83f17,15,51),(16975,17,43),(0x37196,17,51),(0x265d5,18,50),(0x388d2,19,50),(0x3176f,20,51),(0x58dee,21,35),(2928,21,43),(24596,22,43),(2952,23,43),(0xf696e,23,46),(13963,23,48),(0x1d503,23,50),(90738,23,51),(21371,24,35),(0x19f7e1,24,36),(16866,24,43),(0x2404b,24,51),(0x24d16,25,35),(0x77d2c,25,50),(0x3d8f5,25,51),(0x81c7b,25,52),(0x91d2e,26,51),(18278,27,35),(0xa0c73,27,36),(0x36ee2,30,35),(6,30,43),(0x3eeeb,30,50),(0x31a73,31,33),(0x278f71,31,35),(0x2666f4,31,36),(5368,31,49),(59208,31,52),(0x6da89,32,34),(0x127aba,32,36),(12258,32,43),(0x2793b,32,44),(0x18af38,32,46),(0x562cd,32,51),(85059,35,41),(0xd0271,36,44),(361,38,50),(2956,39,43),(344,43,43),(71761,43,46),(36582,43,47),(0x987ff,46,50),(0x101627,46,51),(0x1201cb,50,52),(0x42e13,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1119,![0,7,-6,-6,15,-3,-40,20,-3,-3,18,24,-18]),(0x1ad44,![0,0,1,2,1,-1,-1,1,-1,-1,3,-3,4]),(1458,![0,40,-35,-7,32,-13,16,-14,-13,-13,-17,22,26])]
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
theorem conclusion : AffineWireTree.Solves t3886 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3886

namespace W113Vega13.C04.N3889
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3889
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3889.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x87b20e16e122c58e58,0x21011000011,[.raw 2 0x3f75ff5 30 0x1320273350a2f6e2e052b021d301c0216041202110210620f020d01fa19]⟩,⟨2,0x325722e899414f8bb0,0x12011000011,[.raw 2 0x3df5ff5 25 0x132021430142e012b0620021c081808120211020f500b2d15]⟩,⟨2,0x6143bae370a37fc8ec,0x1002100111100,[.raw 2 0x1fdf55f 23 0x1430052f142e012b0620021c0a18081202113213012c02]⟩,⟨2,0x2981e900b2ed08e28,0x1102100111100,[.raw 2 0x17df55f 25 0x1430142e012b0620021c081808120211020f500b2d15013202]⟩,⟨2,0x7299f6ae0cadf3f230,0x110211000110,[.raw 2 0x35f5fd7 33 0x7d3403902d102b0b26089a2432200a1f6e1b0a190a0f01c80706a017012e020004]⟩,⟨2,0x12915a31d1c5ed0a78,0x110211000111,[.raw 2 0x35f5fd5 27 0x1934192c012b64240a20021f161b0219020f280732006917012e02]⟩,⟨2,0x44f1746c7d9b1dd744,0x1120100111100,[.raw 2 0x17df55f 30 0x73350a2f6e2e052b021d301c0216041202110210620f020d01fa19013202]⟩,⟨2,0x3c03727c54a8e8ba68,0x1112010000110,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩,⟨2,0x1451dd6a5d1977c30,0x1100100111120,[.raw 2 0x17df55f 29 0x192e022b14240a230621061908120610080f020d320b0a032d19013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3889.length) := [(0x9a9ca1883a2164582c,0,27),(0xc2622cd4d672b0814,0,32),(0x1892abda60be5fab40,0,38),(0x1aad25044f4c6178a8,0,41),(0x1d5c35df6017b66eed0,3,13),(0x96d2edcdef33c7a838,3,15),(0x190d96607ea817d88c8,3,23),(0x20eecc7398bd7012fa0,3,24),(0x2b2f16fe9e4ad6c0bc8,3,26),(0x3e63cd16cc7e7c364f0,3,32),(0x6d2f1ef9b8cc8edc0,3,38),(0x2596ff15148d7d728cc,3,52),(0x586871c26a0ad7b8632,3,53),(0x1bcded290f52058d73c0,7,34),(0x1ff545e2d68dfb8c120,11,33),(0x5df3df9799e57afc90,13,13),(0x8c8df03fcb6add948,13,33),(0x118eaf95cb364be43b8,13,35),(0xf8c20a1a8605555468,13,36),(0x400a32b8dc52896fc,13,43),(0x422e38c56d0d1cbbe4,13,51),(0x55782c58a3810f27c,14,43),(0x6781621c70ed0b38d8,15,15),(0x1ff61bda3e312e23d8,15,36),(0xcfd7a65959af646d0,15,43),(0xb60878f13128b50fa4,15,52),(0xef51c74ffd068080c,16,43),(0x435444000122c03a6,16,53),(0xc2ee537f11874c3f2,17,43),(0x684829efd6fc288c80,18,18),(0xd2342ca1949ed1b48,18,32),(0x16c9b6ec784837acc8,18,33),(0x9fca9d9093af7dae2,18,43),(0xb9a7c4fc233d915554,19,35),(0xc024699af8a1388e60,23,34),(0x1bddbd5ebc4302e56fc,23,46),(0x1248daf4c0b2e8133ea,23,53),(0xcee8dc1e1480465cd4,24,36),(0x63065fbeac45ed8018,24,50),(0x1be705882d099435b0,25,33),(0xf6a8d9c72053b30448,25,34),(0xcb991bbf40dd57a220,25,36),(0xc9c0f1507e3360c36c,25,46),(0x10db5232434a63d0410,25,51),(0xecb703eff23e2515ac,26,36),(0x857a5007d43aa7eb6,26,43),(0x2731bc2a7c50c63124,27,50),(0x2cb277d23cf6337a0,28,43),(0xab38078db2d5224b78,29,35),(0x1d4e12da5123e055c,30,43),(0x10aff3ce1f82bb3de20,31,34),(0x2559a7da16480e240,31,43),(0xab466bf46dba4c57a0,31,46),(0x72d80a8f91bada835c,31,47),(0x20fe194b64651a729e0,31,50),(0xa64d50d8cec92ffde0,32,34),(0x185a1af5addf4ddccf0,32,35),(0x3be824b91897ed0c61c,32,36),(0x1b4ef91ecddc0007770,32,44),(0x33fe791547f20208c58,32,46),(0xb74240b03dec4fdee4,32,53),(0xdf382c41684ca1ad8,33,33),(0xc0ea737cf72a314a94,33,35),(0x4eaad06b3cf8a1743f4,33,36),(0xa16c21b80632c4aa2,33,43),(0x78a5cc7ea087443ae,33,44),(0x10b7fc80aecf5ee3cf2,33,45),(0x95770e13f81e9039f0,34,52),(0x62937c0e5f98850a2,35,39),(0x9bc4324cfa2db8888,35,41),(0x39f83613983ffc3b51a,35,47),(0x5ed0d3619611e7d8b0a,35,53),(0x34a2bfc8746de4186c,36,38),(0x10b6747eebe51f96a14,36,47),(0x2563208b1c9caf297ec,36,52),(0x4a799cdc64e6eead,38,43),(0x27da431cd606f733a,39,51),(0xff9e402759e485d9,42,43),(0x2e590e06bed25c9a3b,44,45),(0x1ca08ff93464ba78e7b,45,45),(0x129843a857c4f4130db,46,53),(0x9ebac4907d193d4ec,51,51),(0x1686e85cf0de36a7c55,53,53)]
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
theorem conclusion : AffineWireTree.Solves t3889 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3889

namespace W113Vega13.C04.N3890
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3890
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3890.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,18519,0x1120100111100,[.raw 2 0x17df55f 8 0x12f020b04013202]⟩,⟨2,21161,0x12011000011,[.raw 2 0x3df5ff5 25 0x132021430142e012b0620021c081808120211020f500b2d15]⟩,⟨2,0x3ccb7,0x21011000011,[.raw 2 0x3f75ff5 8 0x13202012f020b04]⟩,⟨2,0x6093e,0x1002100111100,[.raw 2 0x1fdf55f 23 0x1430052f142e012b0620021c0a18081202113213012c02]⟩,⟨2,35,0x1102100111100,[.raw 2 0x17df55f 25 0x1430142e012b0620021c081808120211020f500b2d15013202]⟩,⟨2,0x267dc,0x110211000110,[.raw 2 0x35f5fd7 33 0x7d3403902d102b0b26089a2432200a1f6e1b0a190a0f01c80706a017012e020004]⟩,⟨2,11143,0x110211000111,[.raw 2 0x35f5fd5 27 0x1934192c012b64240a20021f161b0219020f280732006917012e02]⟩,⟨2,0x23dc5,0x1112010000110,[.raw 2 0x15f7fd7 8 0x131020b04012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3890.length) := [(1043,0,0),(2279,0,1),(2266,0,2),(0xf2d0f,0,3),(2071,0,4),(2062,0,5),(2092,0,6),(2126,0,7),(2092,0,8),(2040,0,9),(2090,0,10),(2114,0,11),(2060,0,12),(0x565c9,0,17),(0x79903,0,18),(0xea595,0,23),(54140,0,32),(0x8aec99,0,36),(0x94185,0,46),(0x96c9e,0,51),(1276,1,1),(1052,1,2),(1814,1,3),(2121,1,4),(2176,1,5),(2686,1,6),(1951,1,7),(2132,1,8),(2296,1,9),(2049,1,10),(2057,1,11),(1119,1,12),(1496,2,2),(2494,2,3),(2027,2,4),(2233,2,5),(1576,2,6),(2403,2,7),(2066,2,8),(2207,2,9),(2409,2,10),(2144,2,11),(3659,2,12),(591,3,3),(0x554712,3,4),(2144,3,5),(1976,3,6),(2784,3,7),(1794,3,8),(1756,3,9),(2850,3,10),(2435,3,11),(0x21da40,3,12),(0x46cb3,3,23),(0x16d671,3,24),(0xef001,3,32),(0x1ee6b7,3,36),(0x3eee1,3,47),(0xd7491,3,52),(821,4,4),(2224,4,5),(2930,4,6),(1775,4,7),(2201,4,8),(2179,4,9),(1836,4,10),(1987,4,11),(1927,4,12),(0x38e8f5,4,34),(0x4549c,4,45),(0xb2fa7,4,46),(0x2133cd,4,51),(1047,5,5),(1937,5,6),(2190,5,7),(2126,5,8),(2056,5,9),(2185,5,10),(2168,5,11),(2105,5,12),(532,6,6),(2764,6,7),(2024,6,8),(1973,6,9),(2737,6,10),(2408,6,11),(1000,6,12),(708,7,7),(2384,7,8),(2328,7,9),(1314,7,10),(1811,7,11),(2713,7,12),(0x28d07,7,47),(0x1e5f20,7,51),(1025,8,8),(1972,8,9),(2397,8,10),(2297,8,11),(2069,8,12),(950,9,9),(2355,9,10),(2246,9,11),(2020,9,12),(595,10,10),(1779,10,11),(2790,10,12),(0x3785b1,10,35),(981,11,11),(2147,11,12),(0x8bcbd,11,32),(0x269f0,11,33),(1432,12,12),(39198,13,50),(20879,13,51),(0x5380f,13,52),(0x5014e,14,35),(0xf03e5,14,36),(59075,14,43),(0x94f23,15,35),(0x1171b4,15,36),(7574,15,43),(36458,16,35),(2428,16,43),(0x474c5,17,35),(37889,18,33),(0x10a079,18,35),(26416,18,43),(0x2399e,22,35),(20313,22,43),(0x13d119,23,46),(0x296e83,24,36),(36461,24,43),(0x3625f,29,35),(0xe3168,31,35),(0x5abc9,31,36),(36946,31,43),(0x7090f,31,47),(0x2246cc,32,36),(34158,32,43),(0x41114,32,44),(0x192824,32,46),(0x186193,33,36),(82060,33,45),(0x6b7a9,33,52),(59459,34,43),(0x487c1e,34,52),(0x3da01e,34,53),(9991,35,42),(0x1ae09,35,43),(0x21792c,35,47),(0x28752e,35,52),(378,36,42),(0x2a743,36,43),(0x376e8,36,44),(0x9497b,36,48),(1516,43,43),(0x2366d,43,46),(0x65197,46,52),(0x6ad29,47,52),(0x110d57,48,53),(0x4064d,49,53),(0xf3da6,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(54,![0,21,-18,-1,37,-7,-40,19,-6,-6,14,10,-8]),(22285,![0,1,-1,2,1,0,0,0,0,0,-2,-4,4]),(49704,![0,4,-4,0,3,-1,3,-3,-1,-1,-1,0,2]),(1454,![0,1,17,11,27,-11,-30,9,-10,-10,12,28,40]),(1474,![0,5,-10,-40,-2,0,5,19,-12,-12,21,11,-5]),(3704,![0,29,-40,-17,9,-1,15,-3,-1,-1,-3,2,-39]),(20961,![0,1,-1,0,-1,0,4,-3,0,0,-4,-1,4]),(142,![0,12,-10,4,-6,2,40,-30,2,2,-36,-7,36])]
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
theorem conclusion : AffineWireTree.Solves t3890 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3890

namespace W113Vega13.C04.N3892
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3892
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3892.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2de45,0x21011000011,[.raw 2 0x3f75ff5 8 0x13202012f020b04]⟩,⟨2,65302,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,9653,0x1120100111100,[.raw 2 0x17df55f 8 0x12f020b04013202]⟩,⟨2,0x4b007,0x1002100111100,[.raw 2 0x1fdf55f 23 0xf341430142f052e012b021c0a18081208114113012c02]⟩,⟨2,6355,0x1001200111000,[.raw 2 0x1f7f57f 27 0x12e02192c012b64240a20021f0c1b0219020f0a0e280732005017]⟩,⟨2,82011,0x1002100111101,[.raw 2 0x1fdf55d 24 0xf342830192f022b0620041c14181a120182005a13012d02]⟩,⟨2,0x29c34,0x1112010000111,[.raw 2 0x15f7fd5 35 0x130020b0403a934039033102b01270a2101a0200a1c0a1901aa170196120a1106d217]⟩,⟨2,0x19547,0x110211000110,[.raw 2 0x35f5fd7 33 0x2932d0b2b062606a02432200a1f3c1b0a190a0f320e01c80704a617012e020004]⟩,⟨2,66689,0x110211000111,[.raw 2 0x35f5fd5 27 0x192c012b64240a20021f0c1b0219020f0a0e280732005017012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3892.length) := [(1956,0,0),(4289,0,1),(4194,0,2),(3957,0,3),(3832,0,4),(3974,0,5),(4005,0,6),(3979,0,7),(3969,0,8),(3988,0,9),(3971,0,10),(3985,0,11),(3963,0,12),(0x1800fb,0,16),(0x7e386,0,18),(0x119751,0,25),(9297,0,26),(2748,1,1),(2076,1,2),(4255,1,3),(6270,1,4),(3637,1,5),(3108,1,6),(4770,1,7),(3523,1,8),(3629,1,9),(3806,1,10),(4770,1,11),(4204,1,12),(0x146796,1,35),(2832,2,2),(4090,2,3),(3246,2,4),(4283,2,5),(4428,2,6),(3219,2,7),(4231,2,8),(4247,2,9),(4120,2,10),(3572,2,11),(4100,2,12),(0x8e969,2,35),(0x56b60b,2,36),(2192,3,3),(4474,3,4),(3925,3,5),(3618,3,6),(4026,3,7),(3976,3,8),(3909,3,9),(4082,3,10),(4562,3,11),(4243,3,12),(0xb107d,3,32),(68,3,43),(0x6e34b,3,47),(2943,4,4),(3487,4,5),(3058,4,6),(4110,4,7),(3512,4,8),(3464,4,9),(3512,4,10),(5122,4,11),(4642,4,12),(0xa2407a,4,36),(0x356e9e,4,44),(0x3ce58,4,48),(0x2f62e,4,50),(0x1e11d,4,51),(0xae060,4,53),(2070,5,5),(4269,5,6),(3898,5,7),(4168,5,8),(4113,5,9),(4083,5,10),(3810,5,11),(4004,5,12),(2257,6,6),(3655,6,7),(4294,6,8),(4298,6,9),(4236,6,10),(3624,6,11),(3862,6,12),(2434,7,7),(3924,7,8),(3919,7,9),(4160,7,10),(3952,7,11),(0x908307,7,12),(90677,7,29),(0x343e5,7,34),(0x44cca8,7,35),(0x7b95e7,7,36),(0x2cabdf,7,48),(0x43edee,7,49),(2103,8,8),(4141,8,9),(4108,8,10),(3840,8,11),(4012,8,12),(2083,9,9),(4082,9,10),(3809,9,11),(3977,9,12),(2138,10,10),(4050,10,11),(3384,10,12),(2587,11,11),(4020,11,12),(0x53266,11,32),(0x142918,11,50),(2884,12,12),(0xf9c62,12,35),(0xb511f,13,35),(0x5210c,13,50),(24995,13,51),(0x4bd4b,14,52),(0x62434,15,35),(0x3f9c5,15,36),(23423,16,43),(25686,17,43),(36543,18,53),(1359,20,35),(0x4322f,20,36),(5061,20,43),(29232,22,43),(0x21389,23,35),(2262,23,43),(0x657f8,23,46),(0x1e1cf,23,48),(0xc6fb1,23,52),(0x9fd5f,23,53),(0xe6d0a,24,36),(12356,24,43),(0x1615aa,24,52),(0x4738f,24,53),(0x45cca,25,51),(0xe172e,25,52),(0x31fa6,25,53),(0x3e55e,26,36),(0x5a97c,27,35),(0xf3855,31,36),(0xde668,32,34),(0x19ff4a,32,36),(12353,32,43),(0x160098,32,46),(0x6e78b,32,53),(60,33,45),(20759,33,51),(99479,35,38),(69906,35,41),(0x1ece38,35,53),(0x9d797,36,50),(0x1f3620,36,52),(1162,38,43),(485,39,43),(977,43,46),(24381,43,53),(0xb566c,46,53),(0xbb1d8,47,53),(0x737ca,50,52),(0x19b91,51,52),(8824,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(600,![0,9,-7,-2,19,-4,-40,18,-4,-4,21,17,-14]),(2443,![0,26,-40,-29,-2,-1,34,-14,-1,-1,-3,4,-39]),(26527,![0,3,-1,2,4,-1,-2,0,-1,-1,0,4,0]),(813,![0,25,-11,15,40,-8,-20,-1,-8,-8,1,35,3]),(107,![0,40,-39,-2,25,-7,-20,27,-7,-7,-4,-1,2]),(5099,![0,4,1,0,12,0,7,-17,0,0,-20,-5,40])]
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
theorem conclusion : AffineWireTree.Solves t3892 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3892

namespace W113Vega13.C04.N3893
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3893
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3893.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,25625,0x12011000011,[.raw 2 0x3df5ff5 29 0x1320201af34072b041d021b041a02164812061102104a0f460e01be17]⟩,⟨2,13420,0x112011000011,[.raw 2 0x35f5ff5 23 0x12c020f341430142f052e012b021c0a18081208114113]⟩,⟨2,0x5a8a6,0x1002100111100,[.raw 2 0x1fdf55f 23 0xf341430142f052e012b021c0a18081208114113012c02]⟩,⟨2,0x3290c,0x21011000011,[.raw 2 0x3f75ff5 8 0x13202012f020b04]⟩,⟨2,19182,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,29631,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x25ade,0x110211000110,[.raw 2 0x35f5fd7 31 0x32354b2d042b0129032601c8240a20281f0a190a0f1e0e01af17012e020004]⟩,⟨2,16542,0x110211000111,[.raw 2 0x35f5fd5 25 0x3235012b012932240a20281f0a190a0f1e0e32006415012e02]⟩,⟨2,0x27de2,0x1112010000111,[.raw 2 0x15f7fd5 35 0x130020b0403a934039033102b01270a2101a0200a1c0a1901aa170196120a1106d217]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3893.length) := [(1339,0,0),(2688,0,1),(2672,0,2),(0x4b052b,0,3),(2669,0,4),(2647,0,5),(2654,0,6),(2670,0,7),(2627,0,8),(2667,0,9),(2633,0,10),(2622,0,11),(0x279dfd,0,12),(0x162aa3,0,15),(0x174e0a,0,16),(0x6ac42,0,18),(0x5eb80,0,23),(0x18df57,0,25),(0x3a00f,0,26),(0xa19ba,0,33),(0x5aecb,0,47),(872,1,1),(3104,1,2),(2887,1,3),(2200,1,4),(3077,1,5),(2785,1,6),(2251,1,7),(3167,1,8),(2973,1,9),(2350,1,10),(2445,1,11),(2926,1,12),(939,2,2),(2671,2,3),(2928,2,4),(2514,2,5),(2658,2,6),(3079,2,7),(2604,2,8),(2390,2,9),(3132,2,10),(2965,2,11),(2406,2,12),(1241,3,3),(2687,3,4),(2616,3,5),(2634,3,6),(2601,3,7),(2601,3,8),(2617,3,9),(2576,3,10),(2531,3,11),(2398,3,12),(0x7fc66,3,14),(0xc194e,3,15),(0x8432c,3,23),(0x287437,3,24),(0x41890,3,25),(0x209f85,3,32),(38402,3,43),(1319,4,4),(2861,4,5),(2528,4,6),(2431,4,7),(2828,4,8),(2863,4,9),(2320,4,10),(0x1f2ad9,4,11),(0x6c43a,4,12),(0x15f168,4,35),(0x1782e0,4,45),(1212,5,5),(2622,5,6),(2880,5,7),(2399,5,8),(2439,5,9),(2910,5,10),(2933,5,11),(2632,5,12),(1395,6,6),(2591,6,7),(2592,6,8),(2663,6,9),(2674,6,10),(2923,6,11),(2339,6,12),(1158,7,7),(2848,7,8),(2941,7,9),(2275,7,10),(2204,7,11),(0x608621,7,12),(0x2eb7b9,7,34),(0xa1367e,7,36),(0x30685,7,47),(0x6afc9b,7,49),(0x2eff8,7,51),(0x3886fd,7,53),(1197,8,8),(2399,8,9),(2875,8,10),(2897,8,11),(2582,8,12),(1267,9,9),(2921,9,10),(2945,9,11),(2653,9,12),(1113,10,10),(2255,10,11),(2286,10,12),(1267,11,11),(1543,11,12),(0xb8abb,11,36),(1786,12,12),(0xd641c,12,32),(29858,12,43),(30760,13,33),(0x154f7e,13,35),(0x374b7,13,45),(0x1c3fa,13,51),(0x130e7e,14,35),(0x58991,15,35),(0x77519,15,36),(30391,16,43),(24284,17,43),(13328,18,43),(10978,20,43),(50722,21,35),(0x1cf05,23,35),(0xbaf98,23,46),(83031,23,52),(0x18c45,24,36),(22308,24,43),(1172,25,43),(0x4aff0,25,50),(0x98c3f,25,52),(0x1358d2,26,36),(0x2d153,27,36),(0x1122a8,30,35),(0x238c4,30,36),(0x2052e,31,35),(18232,31,36),(14181,31,43),(0x69d8b,31,50),(0x49277,31,53),(0x8e775,32,34),(0x1c159,32,35),(0x21d8ff,32,36),(0xee76c,32,46),(0x28862,32,48),(0x20af5,33,35),(0x16d447,33,36),(143,33,43),(0x7a3f4,33,44),(46180,35,38),(0x290de,36,38),(288,43,43),(57187,43,47),(0x43a89,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2601,![0,1,-5,0,-12,2,14,-2,2,2,3,20,-40]),(1322,![0,24,-20,4,9,-5,40,-28,-5,-5,-19,-3,24]),(265,![0,10,-24,-13,1,1,8,1,1,1,1,-11,-40]),(409,![0,38,-21,-2,25,-26,-10,33,-26,-26,40,38,11]),(69184,![0,4,-4,-1,1,-1,1,2,-1,-1,1,0,-3]),(452,![0,36,-40,-6,10,-7,7,16,-7,-7,5,4,-28]),(332,![0,20,-22,3,-3,1,40,-25,1,1,-39,-24,40]),(1718,![0,13,8,40,-3,-14,7,19,-14,-14,16,14,24])]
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
theorem conclusion : AffineWireTree.Solves t3893 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3893

namespace W113Vega13.C04.N3898
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3898
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3898.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x22043,0x100100111200,[.raw 2 0x37df57f 8 0x134020130020604]⟩,⟨2,35279,0x100100211100,[.raw 2 0x37dfd5f 16 0x134020130012e012c0224022302060c]⟩,⟨2,0x3ce2d,0x200100111100,[.raw 2 0x3fdf55f 8 0x13402012c020c04]⟩,⟨2,73165,0x1112010000110,[.raw 2 0x15f7fd7 12 0x1340130012d020c08012802]⟩,⟨2,75044,0x1002100111100,[.raw 2 0x1fdf55f 23 0x1430052f142e012b0620021c0a18081202113213012c02]⟩,⟨2,24958,0x1011010000211,[.raw 2 0x1d77ff5 11 0x130021931012b01261907]⟩,⟨2,50572,0x1011010000121,[.raw 2 0x1d77fdd 15 0x1300219351931192e012b0129190b]⟩,⟨2,53377,0x1021010000111,[.raw 2 0x1f77fd5 10 0x130020131012f012d06]⟩,⟨2,0x25211,0x112011000111,[.raw 2 0x35f5fd5 30 0x323419323230692c012b192816200c1b021a0a190a18200e01a019012e02]⟩,⟨2,582,0x1011011200010,[.raw 2 0x1d75ff7 20 0x130012e012d0224022302060c01340131013006]⟩,⟨2,1562,0x1011011200011,[.raw 2 0x1d75ff5 16 0x130012e012c0224022302060c013402]⟩,⟨2,2347,0x110211000111,[.raw 2 0x35f5fd5 23 0x53405320530052c1e240220041b0219020e1413012e02]⟩,⟨2,0x18c43,0x1002100111000,[.raw 2 0x1fdf57f 30 0x12e02323419323230692c012b192816200c1b021a0a190a18200e01a019]⟩,⟨2,31423,0x1211011000010,[.raw 2 0x1d75ff7 12 0x12d020c0401340131013006]⟩,⟨2,9447,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3898.length) := [(5946,0,0),(12032,0,1),(12047,0,2),(11998,0,3),(11945,0,4),(11949,0,5),(11939,0,6),(11869,0,7),(11971,0,8),(11854,0,9),(11899,0,10),(11973,0,11),(11862,0,12),(5948,1,1),(12139,1,2),(11975,1,3),(11803,1,4),(12209,1,5),(11981,1,6),(12201,1,7),(12169,1,8),(12086,1,9),(11785,1,10),(11497,1,11),(11372,1,12),(5966,2,2),(11914,2,3),(12160,2,4),(11774,2,5),(11922,2,6),(11846,2,7),(11787,2,8),(11874,2,9),(11948,2,10),(12176,2,11),(12297,2,12),(5934,3,3),(11877,3,4),(11947,3,5),(11977,3,6),(11957,3,7),(11914,3,8),(12007,3,9),(12024,3,10),(11978,3,11),(11942,3,12),(0x120311,3,23),(5677,4,4),(12477,4,5),(12041,4,6),(12448,4,7),(12259,4,8),(12296,4,9),(11944,4,10),(11030,4,11),(10791,4,12),(0x21f139,4,34),(0x4a4250,4,35),(0x358c6e,4,36),(0x40703c,4,44),(0x2957d4,4,45),(5590,5,5),(11816,5,6),(11618,5,7),(11946,5,8),(11935,5,9),(11976,5,10),(12578,5,11),(12387,5,12),(5954,6,6),(11788,6,7),(11928,6,8),(11865,6,9),(11948,6,10),(12244,6,11),(12247,6,12),(5904,7,7),(11729,7,8),(11732,7,9),(12108,7,10),(12320,7,11),(12429,7,12),(0x32c16e,7,36),(5774,8,8),(11583,8,9),(12130,8,10),(12336,8,11),(12580,8,12),(5797,9,9),(12079,9,10),(12271,9,11),(12609,9,12),(5998,10,10),(11910,10,11),(11729,10,12),(5672,11,11),(11115,11,12),(5413,12,12),(0x4faa9,13,46),(0x8b186,13,48),(0x9c173,13,49),(0x39968,13,50),(0x20c97,13,51),(4007,14,43),(0x4895e,14,49),(0x4d6a3,15,36),(7404,15,43),(0x26418,15,48),(0x4cfec,15,53),(0x224e0,16,53),(10938,17,43),(0x197b5,17,46),(21686,18,43),(240,19,43),(0x4b3fb,19,53),(0x7f01c,21,48),(0x2ac93,21,53),(0x226ac,22,52),(0x2d2b4,22,53),(0x97564,23,46),(0x5dda2,24,35),(0x4a01a,24,36),(0xc0a5c,24,46),(0x5eded,24,49),(5631,25,43),(0xab481,25,46),(0x1579cb,26,36),(659,26,43),(0x6da21,26,46),(0x807df,26,48),(0x3502e,26,53),(0x1aeb2,27,46),(0x1cc42,29,49),(18879,30,43),(0x78e9b,30,48),(3313,31,43),(23058,31,47),(79626,31,48),(0x121dd6,32,36),(0x7f3da,32,53),(0x75f5a,33,36),(5151,33,43),(0x1ac74,33,44),(0x11334d,33,46),(0x83d33,33,49),(0x3a640,33,50),(53642,33,51),(0x1da27d,34,36),(0x8fc1e,34,47),(0x1d878a,34,52),(0x35bf0,34,53),(0x6c5108,35,40),(0x14d7cd,35,52),(0x7b4b05,36,40),(0x18ee4,36,41),(0x15c35a,36,47),(15073,38,49),(0x1743e7,40,44),(0x433c5,40,45),(0x1bd923,40,46),(9670,41,48),(2724,42,53),(0x58507,45,47),(0xf703c,47,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3115,![0,8,-7,0,20,0,-7,9,-2,-2,8,-9,-14]),(891,![0,16,-9,0,32,-21,-8,-18,-17,-17,5,31,40]),(1727,![0,0,1,0,-4,40,2,2,-24,-24,8,-11,15])]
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
theorem conclusion : AffineWireTree.Solves t3898 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3898

namespace W113Vega13.C04.N3899
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3899
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3899.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x38fd0,0x200100111100,[.raw 2 0x3fdf55f 8 0x13402012c020c04]⟩,⟨2,22357,0x1002100111100,[.raw 2 0x1fdf55f 23 0x1430052f142e012b0620021c0a18081202113213012c02]⟩,⟨2,67164,0x100100211100,[.raw 2 0x37dfd5f 16 0x134020130012e012c0224022302060c]⟩,⟨2,43055,0x1112010000110,[.raw 2 0x15f7fd7 12 0x1340130012d020c08012802]⟩,⟨2,0x1c186,0x100100111200,[.raw 2 0x37df57f 8 0x134020130020604]⟩,⟨2,746,0x1011010000121,[.raw 2 0x1d77fdd 39 0x130024b3307843104f12e04f12d212b032704a6245a216e2001aa19018c10500d03900307cf1b]⟩,⟨2,95032,0x1021010000111,[.raw 2 0x1f77fd5 10 0x130020131012f012d06]⟩,⟨2,13662,0x1011010000211,[.raw 2 0x1d77ff5 11 0x130021931012b01261907]⟩,⟨2,24059,0x1012010000111,[.raw 2 0x1df7fd5 23 0x130020a3405330a310a2e142d0f28021e021d06112813]⟩,⟨2,71072,0x1002100110100,[.raw 2 0x1fdf5df 13 0x1935012b01261907012c020304]⟩,⟨2,0x1a56d,0x1002100111000,[.raw 2 0x1fdf57f 30 0x12e02323419323230692c012b192816200c1b021a0a190a18200e01a019]⟩,⟨2,76245,0x110011001211,[.raw 2 0x35f5f75 11 0x132021935012b01261907]⟩,⟨2,47311,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013402]⟩,⟨2,21853,0x210011001111,[.raw 2 0x3df5f55 12 0x1320201350134012d020c08]⟩,⟨2,42812,0x112011000111,[.raw 2 0x35f5fd5 30 0x323419323230692c012b192816200c1b021a0a190a18200e01a019012e02]⟩,⟨2,17093,0x110011001112,[.raw 2 0x35f5f57 6 0x13202013502]⟩,⟨2,1152,0x110211001110,[.raw 2 0x35f5f57 32 0x7d2e01e12d0e2b092601c824322001be1f32173210320d01c80304bf17013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3899.length) := [(7320,0,0),(13427,0,1),(13650,0,2),(13528,0,3),(13819,0,4),(13157,0,5),(13691,0,6),(12943,0,7),(13797,0,8),(14053,0,9),(13204,0,10),(13391,0,11),(12980,0,12),(0xd8489,0,51),(6670,1,1),(13443,1,2),(13594,1,3),(13622,1,4),(13624,1,5),(13526,1,6),(13530,1,7),(13596,1,8),(13622,1,9),(13431,1,10),(13548,1,11),(13657,1,12),(6788,2,2),(13511,2,3),(13613,2,4),(13541,2,5),(13567,2,6),(13381,2,7),(13587,2,8),(13739,2,9),(13340,2,10),(13479,2,11),(13522,2,12),(6755,3,3),(13515,3,4),(13523,3,5),(13533,3,6),(13491,3,7),(13520,3,8),(13496,3,9),(13529,3,10),(13494,3,11),(13516,3,12),(0xce34b,3,23),(73090,3,53),(6799,4,4),(13399,4,5),(13530,4,6),(13324,4,7),(13564,4,8),(13611,4,9),(13423,4,10),(13472,4,11),(13339,4,12),(0x505279,4,35),(0xa4fdd2,4,36),(0x76b6be,4,44),(0x39d164,4,46),(44340,4,49),(6819,5,5),(13444,5,6),(13705,5,7),(13424,5,8),(13290,5,9),(13629,5,10),(13498,5,11),(13638,5,12),(69620,5,43),(6769,6,6),(13476,6,7),(13546,6,8),(13602,6,9),(13469,6,10),(13476,6,11),(13427,6,12),(0x4f8f7,6,48),(6945,7,7),(13363,7,8),(13198,7,9),(13775,7,10),(13634,7,11),(13823,7,12),(59615,7,53),(6784,8,8),(13619,8,9),(13443,8,10),(13456,8,11),(13349,8,12),(6861,9,9),(13359,9,10),(13426,9,11),(13182,9,12),(6862,10,10),(13605,10,11),(13716,10,12),(6780,11,11),(13583,11,12),(6877,12,12),(0xa2b3a,13,46),(0x3810c,13,50),(61780,13,51),(7721,14,46),(282,15,43),(0x5db77,15,50),(11607,16,43),(18040,17,43),(40283,18,46),(2255,19,43),(0x6864c,20,48),(22620,21,48),(64321,22,47),(82625,22,50),(56942,22,52),(0xe6a28,24,35),(0xb2062,24,36),(3864,24,43),(53503,24,45),(0x153c72,24,46),(0x7054e,24,48),(0x2792d,24,52),(0x61360,25,36),(75686,25,45),(0x40e3d,25,48),(0x59e64,26,36),(26309,26,50),(0xc0313,27,36),(0x19aff,28,50),(60392,30,36),(64122,31,36),(0x1d279,31,47),(7917,33,35),(0x67af9,33,46),(89808,33,51),(0xe16da,34,36),(0x52fd64,35,40),(35414,35,43),(0x29cd1c,35,47),(0x2489e,35,52),(0x69f7a8,36,40),(35518,36,41),(0x3fe066,36,47),(0x231764,36,52),(10058,37,43),(0x4ac7d,37,48),(11236,38,46),(0x89cc7,40,44),(0x118b96,40,45),(0x1c942b,40,46),(16260,43,49),(209,43,51),(0x8de3c,45,47),(0x148f7a,45,52),(0xb7447,46,49),(0x16abf0,47,52),(0x19bf0,51,51),(0x3755c,51,52),(0x4f946,51,53),(0xa862a,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(65460,![0,2,-2,0,4,1,-2,2,0,-1,2,-2,-3]),(75931,![1,2,-1,0,4,-3,-1,-2,-2,-1,0,3,4]),(1725,![40,-2,6,0,11,-13,6,-23,10,20,-13,-5,-20])]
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
theorem conclusion : AffineWireTree.Solves t3899 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3899

namespace W113Vega13.C04.N3902
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3902
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3902.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,65709,0x2100100111100,[.raw 2 0x37df55f 6 0x13502013402]⟩,⟨2,0x1dd37,0x111021000011,[.raw 2 0x357dff5 8 0x12c020136022404]⟩,⟨2,12776,0x1112010000110,[.raw 2 0x15f7fd7 10 0x1350130012d06012802]⟩,⟨2,63957,0x1012010000111,[.raw 2 0x1df7fd5 33 0x13002323304d83102932e04bf2d0c2b322802270a20141d6e1c7818781107b619]⟩,⟨2,0x1a11f,0x1021010000111,[.raw 2 0x1f77fd5 10 0x130020131012f012d06]⟩,⟨2,69273,0x100102111100,[.raw 2 0x37df55f 11 0x1931012b01261907013402]⟩,⟨2,0x55802,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404012c02]⟩,⟨2,28958,0x1002100111000,[.raw 2 0x1fdf57f 23 0x12e02193619311930372c012b0c200c1b021a0c0e5513]⟩,⟨2,25127,0x110211000110,[.raw 2 0x35f5fd7 35 0x2932d0b2b062606a02432200a1f3c1b0a190a0f320e01c80704a61701310130012e06]⟩,⟨2,19469,0x110211000111,[.raw 2 0x35f5fd5 29 0x53219311930192c012b6e240a200e1b0219020f0a0e28075519012e02]⟩,⟨2,77418,0x112011000111,[.raw 2 0x35f5fd5 23 0x193619311930372c012b0c200c1b021a0c0e5513012e02]⟩,⟨2,2478,0x110011001121,[.raw 2 0x35f5f5d 11 0x13202192e012b01291907]⟩,⟨2,55675,0x1201111001,[.raw 2 0x3f7d57d 12 0x1280201350130012d022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3902.length) := [(856,0,0),(2031,0,1),(2025,0,2),(1794,0,3),(1776,0,4),(1812,0,5),(1762,0,6),(1791,0,7),(1809,0,8),(1715,0,9),(1798,0,10),(1798,0,11),(1798,0,12),(0x134c93,0,44),(0x117f15,0,52),(922,1,1),(1758,1,2),(1743,1,3),(1477,1,4),(1951,1,5),(1891,1,6),(1806,1,7),(1956,1,8),(2174,1,9),(1963,1,10),(1563,1,11),(1459,1,12),(861,2,2),(1789,2,3),(2341,2,4),(1518,2,5),(1639,2,6),(1942,2,7),(1503,2,8),(1770,2,9),(1681,2,10),(2207,2,11),(2363,2,12),(0x13ad18,2,46),(936,3,3),(5842,3,4),(1856,3,5),(1876,3,6),(1849,3,7),(1835,3,8),(1821,3,9),(1850,3,10),(1870,3,11),(1868,3,12),(1005,4,4),(1590,4,5),(1491,4,6),(1645,4,7),(1594,4,8),(1569,4,9),(1666,4,10),(2764,4,11),(2588,4,12),(0xc75cae,4,36),(0x45c803,4,46),(0x486a2,4,52),(1025,5,5),(2129,5,6),(1927,5,7),(2041,5,8),(1974,5,9),(1995,5,10),(1302,5,11),(1329,5,12),(1004,6,6),(1803,6,7),(2118,6,8),(1989,6,9),(1992,6,10),(1380,6,11),(1337,6,12),(890,7,7),(1919,7,8),(1867,7,9),(1919,7,10),(1823,7,11),(1749,7,12),(1020,8,8),(2013,8,9),(1993,8,10),(1306,8,11),(1338,8,12),(945,9,9),(1940,9,10),(1276,9,11),(1310,9,12),(978,10,10),(1444,10,11),(1454,10,12),(1489,11,11),(3118,11,12),(1569,12,12),(0x133088,13,35),(72208,14,46),(6670,15,43),(0xb5a5b,15,50),(19865,16,49),(15530,17,43),(0x36be2,17,50),(93218,18,35),(0x4f483,18,49),(8320,19,43),(0x2facb,20,50),(0x2fac1,21,35),(17222,22,34),(0xa558c,22,35),(23715,22,43),(0x8a420,23,46),(0x6c79e,23,50),(0x1578aa,24,34),(0x4287f,24,36),(151,24,43),(0xb6410,24,46),(62195,25,35),(0x28493,25,46),(0x2b886,25,48),(81452,26,35),(83671,26,46),(16167,26,48),(0x243d7,26,50),(5625,27,43),(0xee958,28,35),(152,28,43),(0x7c4d8,29,35),(0xd3bcf,29,46),(0x6d49b,29,50),(16668,30,43),(9323,31,31),(0xa5ff7,31,34),(41324,31,49),(0x3f9bc,32,34),(0x3c26e,32,35),(0xcea23,32,36),(27547,32,46),(0x267aa,33,50),(0x6fc698,34,36),(0x7188f,34,40),(8591,34,43),(0xf4c94,34,47),(0x16cff3,35,51),(0x6e674,35,54),(0x2ac6e8,36,40),(0x270924,36,47),(0x12b7e7,36,54),(16518,37,43),(38082,43,49),(9652,43,51),(0x1b15a0,44,49),(0x19c45,45,54),(0x1b6101,46,49),(0x16de2b,46,54),(0x46ab6,47,51),(0x25d83,48,48),(0x8bc27,48,51),(0x3426f,48,52),(0x59d23,48,54),(0x2c3dd,49,51),(0x6d83d,52,52),(0x4b1ba,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(55298,![0,1,-1,0,4,0,-1,1,0,-1,2,-2,-2]),(61782,![1,3,-2,0,3,-2,-1,-3,-2,-2,0,4,4]),(512,![0,26,-26,0,40,-14,11,22,-14,-14,-10,-24,2]),(275,![0,9,-16,0,-24,17,16,3,17,16,12,-39,-40])]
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
theorem conclusion : AffineWireTree.Solves t3902 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3902

namespace W113Vega13.C04.N3903
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3903
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3903.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x687d7f63fca1a529c4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502012c02]⟩,⟨2,0x14941854c8b277ee20c,0x112011000011,[.raw 2 0x35f5ff5 23 0x12c021430052f142e012b0620021c0a18081202113213]⟩,⟨2,0x14b5c092d0478320d24,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x7f313e0dd678b9e9a5c,0x110201000110,[.raw 2 0x35fdfd7 17 0x1936012b01261907013301300128022408]⟩,⟨2,0x27350a9fa88e7646b50,0x110201000111,[.raw 2 0x35fdfd5 29 0x2ac36019631019630062b012a0a213c203c183c0e02c513012e020704]⟩,⟨2,0x217b48f1002327870fc,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013602]⟩,⟨2,0x2891e69d0a883d30080,0x2100100111100,[.raw 2 0x37df55f 6 0x13502013402]⟩,⟨2,0x287a3f19731a5f27244,0x112011000010,[.raw 2 0x35f5ff7 10 0x12d0201350130012806]⟩,⟨2,0x3e1a04c1131a652c4d8,0x1021010000111,[.raw 2 0x1f77fd5 10 0x130020131012f012d06]⟩,⟨2,0x76afd583fb0a00b3f8,0x1011010200110,[.raw 2 0x1d77fd7 33 0x4b3464304b2f7d2e01c82d082b032a01962301c8221e183c15320f039019013102]⟩,⟨2,0x30ad7482c82c25195c,0x1001210111000,[.raw 2 0x1f7757f 29 0x12e02070402ac36019631019630062b012a0a213c203c183c0e02c513]⟩,⟨2,0x42b1ff8c190218b1b58,0x100102111100,[.raw 2 0x37df55f 11 0x1931012b01261907013402]⟩,⟨2,0xb380732c5e050053c0,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x1cf6fe8aa37d157c6f0,0x1002100111000,[.raw 2 0x1fdf57f 23 0x12e0219311930372c012b0c20021b021a0a180c0e3c13]⟩,⟨2,0x2283bb5c4a470f54304,0x110101001021,[.raw 2 0x35ddf7d 30 0x1360132012e060196330196300d2b072901263c200a1a3c193c1802c513]⟩,⟨2,0x327b0153c1c0beaf44,0x100101111200,[.raw 2 0x37dd57f 11 0x1931012b01261907013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3903.length) := [(0x49dbda5c449c3fa5d8,3,38),(0x5f8fccea35a94378190,7,28),(0x1aa0feb74d610d31240,13,13),(0x27e753e417d4d591f60,13,35),(0xee34f2876e2010c3c8,13,43),(0x1628b2bc368647871ac,13,50),(0xffa9a33eb540669f0dc,13,52),(0x3e2342165b4500dd4c8,13,54),(0x9884c40b723574ca5e,14,43),(0x721f33d91b8181dd754,14,46),(0x1338c08e673ad864eaa0,14,51),(0x2a73be6f352884aa50c,14,52),(0x22f9f6e6e3f9ccc9eb0,14,54),(0x2c6b82d3dc1ccf19d00,15,15),(0x85ce043102d925aac0,15,31),(0x9c844ba177eb950c60,15,32),(0x2e54ff8409fa674fe8,15,33),(0x73474523c4678846c8,15,50),(0xdd3e8be0c5a68efee6,16,43),(0x81323b3a2d384b2f010,16,50),(0xf583a3541ca8fb9178,17,54),(0x9551b851c87c567b34,18,43),(0x7608c319d950943fdf8,18,49),(0x149eb5023fb58075e74,18,50),(0x79e7b0b099cbbde8860,18,53),(0x1133ddfda22c12982a,19,43),(0x20315503273d24aac8,22,24),(0x1a6e7f78e795929ddd8,22,32),(0x81adb64f8fc8c05ac,22,43),(0x23151183471ba935e20,22,50),(0x39644f1595e513d01e8,24,24),(0x6af651301ae8782fd88,24,34),(0x2114d0bde90e11c2ea8,25,32),(0x4fca4a4f4b84df477d0,25,35),(0x39ab5bc2d96ec254700,25,45),(0x8645e0dcb0490490560,25,46),(0xb038270814993e3164c,25,47),(0x5bccb9ff8e612c2fa00,25,52),(0x6dbfcaafc6c940f2af8,25,54),(0x43e1a3d3f62deb593b0,26,32),(0x70b840ce5dcb3cc1bb8,26,51),(0x3a62d47a327f5e43db8,27,48),(0x12d0ebe831a9a5cc8188,28,36),(0x3a63874be3cf3ed338,28,43),(0xd4f3e8ec484658cf28,28,50),(0x26ae38b100c5387d48,29,35),(0xe3427d3a8b19366ac58,29,45),(0xb44a852acc4b1c2c618,29,49),(0x241e6dfe0bdd0133b10,29,50),(0x77b326cb183eee57870,30,32),(0x46a1290e63eeb5c608,31,32),(0x1c47eec9fb730b8168c,31,48),(0x110dd981c767bf4f78c,31,53),(0x7340f70a2d4fdf1de4,32,43),(0x6e2b3639dfda5c483a8,32,45),(0x3a4c4d9d39a24646af8,32,47),(0x5ad2c2255b0418dbe98,33,35),(0x10f39ba85f973985edc8,33,47),(0x19b60b73ba29808c6fb0,33,51),(0x2526e454b9e84e6b9214,33,54),(0x239e2dbe7f06fb7ca18,35,41),(0x224c69b9a088df5312,35,43),(0x2185ed3798fe86d53d8,36,38),(0x78a8af15ee187f8e50,36,39),(0x978e4d1327ee7ec36c,36,42),(0x22c6b24602f4f5901fe,38,46),(0x103cda6ac7ea6e5242e,38,48),(0x298660919568cc700be,38,51),(0x317949a86ae0ccab91e,38,54),(0x334ae1e7cda8879ce,39,43),(0x10f64053948ea6b739a,42,48),(0x2067f68715d43e1cec,42,54),(0x1eac317090ba9d8745,43,43),(0x3a07489f2fdcfa83d3,43,53),(0xfc32d4ff57d6ee5d72,43,54),(0xb4a9011581df5f2302,45,45)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3903 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3903

namespace W113Vega13.C04.N3904
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3904
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3904.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x61f5c30f09de18452848c,0x21011000011,[.raw 2 0x3f75ff5 8 0x13502012f020b04]⟩,⟨2,0x3a47174e3090e44df86a22,0x11011000021,[.raw 2 0x3d75ffd 27 0x1350205330a310f2e022b04210219021308120810080f040d2817]⟩,⟨2,0x1aeea3f7485d8e8f11aae,0x112011000011,[.raw 2 0x35f5ff5 23 0x12c021430052f142e012b0620021c0a18081202113213]⟩,⟨2,0x459dbe6ed812af14cc5ba,0x1021010000111,[.raw 2 0x1f77fd5 10 0x130020131012f012d06]⟩,⟨2,0xb5dc287b4d2af6396a08a,0x1012010000111,[.raw 2 0x1df7fd5 33 0x13002323304d83102932e04bf2d0c2b322802270a20141d6e1c7818781107b619]⟩,⟨2,0x17d5e5bc0febf0ce6af596,0x1112010000111,[.raw 2 0x15f7fd5 17 0x130020b0419351931192e012b0126190b]⟩,⟨2,0x1301c6e5dfa1658b452dfa,0x1011010200110,[.raw 2 0x1d77fd7 28 0x4b35643001c82e7d2d082b032a01962332223c15500f02c515013102]⟩,⟨2,0x114acc70f49d40809fbca8,0x1011210000110,[.raw 2 0x1d77fd7 30 0x3db3001c82e01af2d072b05270726058a24321d0a1b321803db15013102]⟩,⟨2,0xb53da0413969a38279994,0x1002100111100,[.raw 2 0x1fdf55f 23 0x1430052f142e012b0620021c0a18081202113213012c02]⟩,⟨2,0x4d69938251e3f891834dc,0x1002100111000,[.raw 2 0x1fdf57f 23 0x12e0219311930372c012b0c20021b021a0a180c0e3c13]⟩,⟨2,0x4c9d5c7a92b01f0fc33b6,0x1002100111001,[.raw 2 0x1fdf57d 15 0x1310130012e06192c012b01261907]⟩,⟨2,0xa5de8f3f08ced7076b0ae,0x1101010200110,[.raw 2 0x1777fd7 15 0x1933012b012a190701350131012f06]⟩,⟨2,0x27f3283d2c41a313954076,0x100102111100,[.raw 2 0x37df55f 11 0x1931012b01261907013402]⟩,⟨2,0x14dddd77f2501f5490a350,0x1001200111001,[.raw 2 0x1f7f57d 35 0x1310130012e0602932d0b2b062606a02432200a1f3c1b0a190a0f320e01c80704a617]⟩,⟨2,0x114f04fca8b5cc5c97208c,0x1100100111120,[.raw 2 0x17df55f 27 0x5330a310f2e022b04210219021308120810080f040d2817013502]⟩,⟨2,0x16b179d9ecef6f30298ece,0x110211000110,[.raw 2 0x35f5fd7 35 0x2932d0b2b062606a02432200a1f3c1b0a190a0f320e01c80704a61701310130012e06]⟩,⟨2,0x2556bf9fdf64a792b8fca,0x1110010200111,[.raw 2 0x15f7fd5 21 0x13002240223020b0819351931192e012b0126190b]⟩,⟨2,0x13ebba5ca873b206c0dcf4,0x101011200011,[.raw 2 0x3775ff5 15 0x193519331931012b012a190b012f02]⟩,⟨2,0x8c23616d8bbd852c1f364,0x100201111001,[.raw 2 0x37fd57d 30 0x1310203db3001c82e01af2d072b05270726058a24321d0a1b321803db15]⟩,⟨2,0x245bafe0aa777724222e,0x1001100110020,[.raw 2 0x1f5f5ff 11 0x192e012b01291907013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3904.length) := [(0x15ea6023627edd64f4ec0e,0,41),(0x6d08eea2f80cfb6ea8827c,4,16),(0x23a7c4b33ef4fb06a460f0,13,13),(0x70cbe1e0c6ad30a23bca4,13,16),(0x486949787e24ff6d6864,13,22),(0xf35be59c1a2cd965bb47a,13,46),(0x1b6e99031ea5f61675b240,14,14),(0x4a7f2497d92109dd50bec,14,18),(0x1eb32db9ea09c408c9c088,15,15),(0xbdfae21849b4cfb6ef320,15,16),(0x1f85131f451e8ae16cbcf8,15,22),(0x1b653943c5656d718d7c1c,15,31),(0x1fe3f0d19d4befd0777300,15,33),(0x696c9d29eacbde05e1c2b0,15,34),(0x57de133da6be05a114b8,15,43),(0xa0ac8c60c80952fd3cbe8,16,33),(0x27baaa83b485dd4849bcc,16,43),(0x5226a92169a3a638e585ec,18,18),(0x69d25969c81d75add0d10,18,43),(0x17ee11e9be760411f76f2,19,43),(0x130d9f11cf26755b5dab3c,19,51),(0x8373369a7fe1d5bc67a6e0,20,36),(0x275160fa46556c6fea376,20,43),(0x3eeef8f0cba60b05acade8,20,53),(0x11d9b774f068a279f66bc,22,24),(0x3e2f6b814ff317d546cf0,22,47),(0x3108e0e39e402bf2a078a,23,43),(0xafe5227d420af5733f134a,23,46),(0x1ae7eeb315b5108a0b42b2,23,48),(0x1571b78201cd0648d8b73c,24,31),(0xe0759efbe85d1bdd7056f4,24,34),(0x3cc11a2b8b8d62c0390b0,24,43),(0x5e5a75a6594d45708db8ba,25,46),(0x30a82810598d0e5a2b592a,25,47),(0x16269771a15d0482e5e6e,25,48),(0x1788b1186e29320ac36bca,25,52),(0x89f7f1b7b3ea90d6c0e848,26,36),(0x34c9e1506f3688753b78a,26,43),(0x3071d5b3804635365645fc,26,48),(0xb27f2d3b4b9aaf884b84d6,26,51),(0xb9dbbcd0be334a219795c,27,49),(0x30fd20f9cd99a67044953c,27,51),(0x125d7bf177864bd5ec64404,28,36),(0x360d449a455585b4cdee88,28,49),(0x33e0a3b29223bf43398f0,29,29),(0x9795a0689d6b753434330,29,31),(0x32f0c31f4872d1462cc166,29,45),(0x1d6dd5e1cd05917b7ead34,29,49),(0x7c42f8ff45adab652f3076,29,51),(0x5e639d28c1f477a0f3ec,30,53),(0xc063c80e310ed03bf35f70,32,35),(0x48b75fc154eeee48445c,33,33),(0x735e75bb419795862b8034,33,36),(0xaff6a4fe70eb687ff38fc,33,43),(0x1af639f0dcbc2249dbc852,33,49),(0x1a729a57a1ec9590eadc50,33,51),(0x107678061c04bd6779f32a,35,38),(0x444f358093a57e1b13c38a,36,38),(0x1cc88d3f3a3d409a2014b8,36,41),(0x6c175c09e8295fb08ac27,38,45),(0x1e234b8944c1e779e5b1ea,38,46),(0x32be9a64287c60b1066a2,38,51),(0x8acada77f308d64ffe05,38,52),(0x2ff25b783a88d5296a8b2,38,53),(0x16a70a203d157f7883c46,39,43),(0xe5313fbd707f4faad90d7,39,51),(0x13b4096c4d4890a65fd5a,41,43),(0x45c46e8bb38cb048bf1d4,41,48),(0x6da27abb897838c8d6f7b,41,51),(0x18b5066f78e3ba7e9e71c6,41,53),(0x3ed30e809fdf853f26c6,42,43),(0x1e222965ac76c36c6a8ba6,47,47)]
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
theorem conclusion : AffineWireTree.Solves t3904 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3904

namespace W113Vega13.C04.N3906
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3906
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3906.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xc306308a94e09b8bd112,0x21011000011,[.raw 2 0x3f75ff5 8 0x13402012f020b04]⟩,⟨2,0x8ed24b6a5f00141b913c,0x112011000011,[.raw 2 0x35f5ff5 23 0x12c021430052f142e012b0620021c0a18081202113213]⟩,⟨2,0x809eddb3a4849dd02768,0x1011012000011,[.raw 2 0x1d77ff5 13 0x134020c041931012b01261907]⟩,⟨2,0x875f611a9a3998aee402,0x1002100111100,[.raw 2 0x1fdf55f 23 0x1430052f142e012b0620021c0a18081202113213012c02]⟩,⟨2,0x2e96d4132367b059f35c,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e0207040133020b04]⟩,⟨2,0x2e0580d02f345756c2ac,0x1001200111000,[.raw 2 0x1f7f57f 27 0x12e02143405331931052c012b3224021f0c1b02190c0f0a0e3c17]⟩,⟨2,0x3ebd3e9b8a633c3d36be,0x1112010000111,[.raw 2 0x15f7fd5 17 0x130020b0419341931192e012b0126190b]⟩,⟨2,0xb98dbf52d730fafb82c,0x1011010200110,[.raw 2 0x1d77fd7 28 0x4b34643001c82e7d2d082b032a01962332223c15500f02c515013102]⟩,⟨2,0x7cbc17c7076478a3484,0x2101111000,[.raw 2 0x3fdd57f 17 0x19341931192e012b0126190b0130020b04]⟩,⟨2,0x468ca4af4e5c30b366f2,0x100102111100,[.raw 2 0x37df55f 13 0x1931012b012619070134020c04]⟩,⟨2,0x31910a399a4a4fa10fe2,0x102101111000,[.raw 2 0x37dd57f 28 0x1a031502e01a02d032b021e021d201c021a2018221101f515013002]⟩,⟨2,0x149788c4ad89332d6708,0x1100100111120,[.raw 2 0x17df55f 28 0x5531642e0c2b0621061e061a06132e1228102e0f280d01d717013402]⟩,⟨2,0x7ca035da71f0fd049bdc,0x110201000111,[.raw 2 0x35fdfd5 10 0x133020b04012e020704]⟩,⟨2,0x19c464139c27754aaf4,0x1001200111001,[.raw 2 0x1f7f57d 35 0x1310130012e0602932d0b2b062606a02432200a1f3c1b0a190a0f320e01c80704a617]⟩,⟨2,0xcb8aee44a9cf3493fc6,0x100101211001,[.raw 2 0x37ddd7d 28 0x131024b34643001c82e7d2d082b032a01962332223c15500f02c515]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3906.length) := [(0x8cd569116471e4bc8da0,12,13),(0x1c6b28edbcedd75b4bcf0,12,14),(0x426193877ca794a51960,12,18),(0xb24b52f0b2d5a7be0750,13,13),(0xc2bb6aacac54bc61503c,13,16),(0x77936526c2ad61e0be84,13,33),(0x11e3805ef4e14f1ce1df0,13,35),(0xb4a091a32571fa713d44,13,46),(0x5a7c7d43c7e81ccd11f8,13,47),(0x8c466791b72723e784f2,13,50),(0x2215cfeec169211ad5f0,14,18),(0x11b64278020f8d1420848,15,31),(0x4f8a4a5f3a44e6ee3c8e8,15,34),(0x10de7a1497bbf6b3563f8,15,46),(0x1613aaf2d76e56846a2ce,15,52),(0x2b375cca123c1ed45800,16,35),(0xd3799861326b1d29710e,16,47),(0xb70fa64f0e5fb5a468ea,16,48),(0x1371cdfa25a4845d617a,17,43),(0x12fc77231e1c82f74e24,18,43),(0x1c908431b02daa2679566,19,49),(0x297bcc77d5a1f0f8fb6a,20,43),(0xfa7e7d917b2ce6364054,21,35),(0xb37882bf1815e28d2bb4,22,36),(0x1b8a47808bc9971cf5354,22,49),(0xb55ea2e7a6e4d77fbb40,22,50),(0x5b6282081f895367c55c,22,52),(0x504686f73780b84f928c2,23,46),(0x2ae56dd3db43a033f32c,24,24),(0x6c61c02aa9d082dc0b94,24,31),(0x246e075d992e7ee706444,24,34),(0x3cd2f82e9a5d6192c536,24,48),(0xd2aeea7320dab376dd90,25,34),(0x17ebd119616b9ac1986fe,25,46),(0x278528a07c963064d8924,25,48),(0x970f1bd4929ecace646c,26,34),(0xa0d032795c5d6bc95954,26,36),(0x1a83816e67a733876b4c,26,46),(0x167b0f93c96130654ddb0,27,52),(0xca4fbd9c49b6beb1f3a,28,43),(0xcb1f0d13622d625d6338,28,45),(0x14138cf5dfe3e3fd698f8,28,49),(0x888c9b7af41803621f8,29,43),(0x1928095c61eabc7a4a9a,29,45),(0x175031eeb345830dba3e,29,49),(0x633dabb305a30ff0a6ec,29,52),(0x1609798fbcadb8fc36fa4,31,34),(0x6221c5ce1b20a9f2b924,31,46),(0x10ad2ec66fb3b60a32cee,31,48),(0x9478e8701ce4e21d0c64,32,35),(0x2a8b74e36e45f88e40404,32,36),(0xe1e7407373221c4db50,32,45),(0x18b1a181ebcbf3962e20,33,34),(0x1f27cb600416fa1d9983c,33,35),(0x353d05a4c0426cab190a0,33,36),(0xc87d0ae4c662840ffee,33,43),(0x39de406a1ec620009db26,33,49),(0x24f03608061b850e1506,34,41),(0x48571374fe608e5ba30,35,41),(0x1977049686e6a71c8bec8,35,47),(0x1f6a468adc5887fd8286,36,38),(0x24695f506f6ff3b3ba4,36,41),(0x348127950336e219cc8ce,36,47),(0x63c9c6e2f28e13e23653,38,46),(0xe303ee7f6dca0e8b55,39,43),(0x828dd11232bb84078ad,39,48),(0x43de612e0005afe8286a,39,49),(0x11b868170c778cab8b8d,41,49),(0x36d78dd1066a3fa5cd24,41,52),(0xe38bd208e8a6c760e2,43,43),(0x2322aec7ec07a2c29e92,43,46),(0x32e40770e16abcca4e4,43,47),(0xffb43ccc34d5cf9990ac,46,50),(0x13a436c832029731fb22b,47,47),(0x21be60a84213b38509f61,47,50),(0x153dd1a2946c54b659d1c,52,52)]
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
theorem conclusion : AffineWireTree.Solves t3906 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3906

namespace W113Vega13.C04.N3908
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3908
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3908.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2ddd1,0x1002100111100,[.raw 2 0x1fdf55f 23 0x1430052f142e012b0620021c0a18081202113213012c02]⟩,⟨2,0x367ff,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,38109,0x112011000011,[.raw 2 0x35f5ff5 23 0x12c021430052f142e012b0620021c0a18081202113213]⟩,⟨2,0x1b566,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0x2f35a,0x110201000110,[.raw 2 0x35fdfd7 16 0x1340133012d0601310130012e020708]⟩,⟨2,34302,0x110201000111,[.raw 2 0x35fdfd5 10 0x133020b04012e020704]⟩,⟨2,1753,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e0207040133020b04]⟩,⟨2,22397,0x1012010000111,[.raw 2 0x1df7fd5 28 0x1300201a031502e01a02d032b021e021d201c021a2018221101f515]⟩,⟨2,0x22319,0x1021010000111,[.raw 2 0x1f77fd5 10 0x130020131012f012d06]⟩,⟨2,46950,0x100101111200,[.raw 2 0x37dd57f 11 0x1931012b01261907013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3908.length) := [(9242,0,0),(18297,0,1),(18421,0,2),(18461,0,3),(18447,0,4),(18397,0,5),(18553,0,6),(18473,0,7),(18408,0,8),(18434,0,9),(18324,0,10),(18467,0,11),(18651,0,12),(0x64ed3,0,13),(0x53828,0,15),(0x29d3d,0,23),(73019,0,25),(0x87f5a0,0,36),(0x3c1f20,0,46),(0xbda11,0,47),(0xc9a93,0,50),(8357,1,1),(19882,1,2),(18533,1,3),(17089,1,4),(19284,1,5),(17807,1,6),(19241,1,7),(19318,1,8),(18768,1,9),(18226,1,10),(18449,1,11),(17449,1,12),(0xb94e0,1,49),(8634,2,2),(18297,2,3),(19139,2,4),(17932,2,5),(19088,2,6),(18059,2,7),(17880,2,8),(18247,2,9),(18456,2,10),(18219,2,11),(18939,2,12),(8938,3,3),(18424,3,4),(18433,3,5),(18429,3,6),(18636,3,7),(18423,3,8),(18360,3,9),(18331,3,10),(18668,3,11),(18252,3,12),(0x92179,3,49),(0x3b8d2,3,52),(8370,4,4),(19344,4,5),(17980,4,6),(19488,4,7),(19340,4,8),(19371,4,9),(17949,4,10),(18046,4,11),(16628,4,12),(0x19aa3d,4,34),(0x78b0b,4,35),(0x54af7b,4,36),(0x51070b,4,45),(9007,5,5),(18480,5,6),(17912,5,7),(18016,5,8),(18065,5,9),(18797,5,10),(18493,5,11),(18973,5,12),(9294,6,6),(18407,6,7),(18466,6,8),(18432,6,9),(17973,6,10),(18740,6,11),(18925,6,12),(8681,7,7),(17926,7,8),(17966,7,9),(19035,7,10),(18886,7,11),(19524,7,12),(60053,7,51),(9011,8,8),(18102,8,9),(18854,8,10),(18514,8,11),(18889,8,12),(8924,9,9),(18835,9,10),(18844,9,11),(19300,9,12),(9319,10,10),(18029,10,11),(17015,10,12),(8887,11,11),(17934,11,12),(8841,12,12),(71008,12,43),(0x79bf2,12,47),(0x43cad,13,35),(0x527fe,13,46),(0x5b3d1,13,49),(29818,14,43),(0xda7e7,14,50),(0x194d6,15,35),(0x35389,15,36),(0x8f1f9,15,48),(0x10008f,15,50),(24228,16,43),(0x6d493,17,35),(12695,18,49),(2706,22,43),(0x6cd75,22,49),(0x30632,23,46),(0x43642,23,48),(0xef685,24,34),(0x135fee,24,36),(0x20397c,24,46),(0x61a41,24,50),(0x1940c,24,51),(47440,25,34),(92294,25,35),(0x4c655,25,50),(0x3ab9e,26,35),(0x2651f,26,51),(28011,28,49),(90032,29,50),(0x7c9ad,32,35),(0x3d5538,32,36),(3812,32,43),(0x10ed68,32,46),(0x70101,32,50),(0x56f3e,33,49),(0x38157,34,50),(0xf3e3e,34,51),(16504,35,43),(0x2928e8,35,47),(0x1b2542,35,52),(0x257c4d,35,53),(0x41b9d,36,52),(0x2fab3d,36,53),(8619,37,43),(0x1fb64,43,46),(70270,43,50),(86081,43,51),(63663,43,52),(0xaabf4,44,47),(0x51685,45,51),(0x1b0048,46,47),(0x106d8a,46,49),(0xe51b1,46,52),(0x47fdce,46,53),(0x72afc,48,48),(0xf69d0,48,53),(0x3f635,49,49),(0x64028,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(394,![0,29,-13,0,33,-15,-9,-40,-15,-15,27,24,29]),(494,![5,-12,16,0,-4,-7,22,2,-9,-9,-26,4,40]),(663,![0,34,-28,1,40,-21,21,-10,-21,-18,2,-6,34]),(39205,![0,3,-4,0,-1,0,0,0,0,2,1,-2,-4]),(1468,![0,29,-38,-3,-7,3,0,3,3,21,5,-16,-40]),(1430,![0,0,6,40,-2,-1,-1,-14,-1,12,5,-22,5])]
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
theorem conclusion : AffineWireTree.Solves t3908 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3908

namespace W113Vega13.C04.N3909
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3909
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3909.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x9f14149fcc3bb4fe50,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0x252910a460cdd53320,0x1100100211100,[.raw 2 0x17dfd5f 27 0x134020a350a33052d0f2c0a2414230219021702160215020f1417]⟩,⟨2,0x15befd34e3a88917ef0,0x2100111100,[.raw 2 0x3fdf55f 23 0x283514311430012b0820021c0a18080e2d11012c020c04]⟩,⟨2,0x5ab31f1e3bc1b1d670,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0xfa58b99f8b7f865210,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0xd1a301e20025bbafc0,0x112011000011,[.raw 2 0x35f5ff5 23 0x12c020f351430142f052e012b021c0a18081208114113]⟩,⟨2,0x4a7e6c1473c0d044e0,0x1021010000111,[.raw 2 0x1f77fd5 10 0x130020131012f012d06]⟩,⟨2,0x31d1d865044fdbfda0,0x100101111200,[.raw 2 0x37dd57f 11 0x1931012b01261907013002]⟩,⟨2,0x77031936d2223f7730,0x120101111000,[.raw 2 0x37dd57f 10 0x131012f012d06013002]⟩,⟨2,0x221896c5194a7f7700,0x1001210111001,[.raw 2 0x1f7757d 16 0x1310130012e02070801340133012d06]⟩,⟨2,0x46dc5d2e21708620,0x102101111000,[.raw 2 0x37dd57f 24 0x50355031502d01260a1e0a1d0a1a0a12201101b913013002]⟩,⟨2,0x16c47ea3d63fc4dbe70,0x110201000110,[.raw 2 0x35fdfd7 16 0x1340133012d0601310130012e020708]⟩,⟨2,0x8b60264c24691384e0,0x110201000111,[.raw 2 0x35fdfd5 10 0x133020b04012e020704]⟩,⟨2,0xf0161c3dde39b90f0,0x100101111002,[.raw 2 0x37dd57f 6 0x13102013002]⟩,⟨2,0x67e2e87ab8fb73aca0,0x1001001110021,[.raw 2 0x1f7d5fd 46 0x4bf33322f04a62e1a2b012708fe230a1d0a1c028e190a1602841201f00d09e2190135013401320130012d02240c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3909.length) := [(0x536e336a0bb1e66ec0,0,38),(0x8718842d6d340caf06,3,43),(0x4357cac06546dfff30,12,43),(0x3bcbab14cd5e53aa550,12,47),(0x21f1ccfe67d87a427e0,13,13),(0x13f7c0194a493483020,13,16),(0x28d33ce0ee472040,13,33),(0x43badd00e2bacc70760,13,45),(0x2b7bf0fbf00988ceca0,13,46),(0x1d357b53280d8d30140,13,49),(0x34887fcfe7e440d9f80,13,51),(0x488a37f964317d8a720,15,35),(0x9ff65af425926bf88a0,15,36),(0x1610fd6964a2c8fcaa0,15,48),(0x2dc572f5c9aa6ec1320,15,50),(0x2a2390f93e1b629540,16,32),(0x299b9f03ea489b9bd2,16,43),(0x236e5a5895cfc541d4,18,43),(0xf0b6334d682c7b6a30,18,52),(0x8dd65ec769b77ed3c0,20,50),(0x6407b908d930059c40,22,47),(0xe6667330148de91000,22,50),(0x3530313eaebbd65da0,23,53),(0x17e5374a43c470e0280,24,36),(0x1aa15b88cf5ce61600,24,46),(0x4882f5a5e784de71c80,24,48),(0x608123e7a2cbbc12800,24,53),(0x28360a781512c98bd40,25,35),(0x48224141900ca5bb100,25,46),(0x482b1854be29d731c0,25,47),(0x4c96686a50b2dbdb80,25,49),(0x22f295d093ee508f6d0,25,53),(0x138e7b817158dd86e20,26,35),(0x1b9690ce160364a33c0,26,36),(0x936f9172056da47620,27,50),(0x1de13672b2346bc3830,27,53),(0x9c3b4ee1a346346380,29,45),(0x12376e3b9fa87e1b0d0,29,50),(0x212dd21a5d1a9f4360,29,51),(0x158614c391afcfcf240,30,48),(0x2929eec1830f10af500,31,48),(0x21f74da3bf988569770,31,51),(0x6b8932343ccb26a26a0,31,53),(0x341d8cb8dfae00c51a0,32,35),(0x65e27d92e699c17a2c0,32,36),(0x1e472a2ad05ad557b2,32,43),(0x49d1c791de97a466320,32,45),(0xac76186bd99adab39c0,32,46),(0x4f931730177407e800,32,49),(0x3522061c53229e0afe0,32,50),(0x45ef027c9a16d2f7800,33,35),(0x28c50596262285fd5a0,33,36),(0xac13a3a09480ada80,33,43),(0x5f1654858a2e2e497b0,33,49),(0x3d7d9b495ae91dbd00,33,50),(0x3adcbb66bc6792afb0,35,38),(0xa33a04942fde51f2f0,35,41),(0x317e154e8435634de6,35,43),(0x10ce512321a211eb9b0,36,38),(0xda056b6b2a5f50f10,38,49),(0x4d51afd5818a841978,38,53),(0x1be64344046862bdd0,39,49),(0x3c9bc3e9bebf045e08,41,49),(0xc0a8a5d4085842cb8,41,50),(0x759ca27b3737ff6ba0,41,51),(0x38f06d051d1a59ec28,41,53),(0x2f6ec9f43cecee822,43,43),(0x89883c8b50ab7ccc3b,43,45),(0x13524bc99219018f2b,43,46),(0xc261bb5b33e8251a5,43,47),(0xa48ec4b92abbc3d5a6,43,51),(0x3fdb18fed0bc1b8a09,43,52),(0x2ad506609fe156a3d70,46,52),(0x20bac8c31aec9452370,47,47),(0x414b4aa86bfa1086ab0,47,49),(0x1475cedf5d1ed80bc48,49,51),(0x1d0815006ba0ce8ff10,52,52)]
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
theorem conclusion : AffineWireTree.Solves t3909 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3909

namespace W113Vega13.C04.N3913
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3913
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3913.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,24042,0x1002100111100,[.raw 2 0x1fdf55f 23 0x1430052f142e012b0620021c0a18081202113213012c02]⟩,⟨2,26754,0x1001200110000,[.raw 2 0x1f7f5ff 25 0x13202012a0329012703261e2101921f1e1a0a160a1202d413]⟩,⟨2,63303,0x1001200111000,[.raw 2 0x1f7f57f 36 0x12e0202ac3401963101963001af2c062b062a0529058a243c2001e61f3c1d3c0e05ee19]⟩,⟨2,0x1b7ed,0x111021000011,[.raw 2 0x357dff5 8 0x12c020133022404]⟩,⟨2,90794,0x100102111100,[.raw 2 0x37df55f 11 0x1931012b01261907013502]⟩,⟨2,0x2a876,0x1000120110100,[.raw 2 0x1fdf5df 10 0x134022404012c020304]⟩,⟨2,0x32089,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133022404012c02]⟩,⟨2,22206,0x1021010000111,[.raw 2 0x1f77fd5 10 0x130020131012f012d06]⟩,⟨2,0x1a97b,0x1012010000111,[.raw 2 0x1df7fd5 28 0x1300201a031502e01a02d032b021e021d201c021a2018221101f515]⟩,⟨2,40512,0x1012010001111,[.raw 2 0x1df7f55 36 0x13002030401af3402de3203903102de2d062b012a32200a1d0a1c3c1b1e121e1104a619]⟩,⟨2,38778,0x112011000111,[.raw 2 0x35f5fd5 23 0x19341e2c012b02200a1f0a1c021b021a0c0e3c13012e02]⟩,⟨2,56209,0x110211001111,[.raw 2 0x35f5f55 25 0x12a0329012703261e2101921f1e1a0a160a1202d413013202]⟩,⟨2,36724,0x112011001111,[.raw 2 0x35f5f55 23 0x1933052d142c012b0c1f0c1c021a0c0e32033713013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3913.length) := [(1237,0,0),(2633,0,1),(2640,0,2),(2402,0,3),(2338,0,4),(2543,0,5),(2527,0,6),(2578,0,7),(2572,0,8),(2524,0,9),(2585,0,10),(2569,0,11),(2521,0,12),(1164,1,1),(1877,1,2),(2919,1,3),(2521,1,4),(2385,1,5),(2728,1,6),(1945,1,7),(2356,1,8),(2499,1,9),(1954,1,10),(2862,1,11),(3012,1,12),(1182,2,2),(2916,2,3),(3890,2,4),(2404,2,5),(2236,2,6),(2606,2,7),(2340,2,8),(2376,2,9),(2813,2,10),(2055,2,11),(1811,2,12),(1166,3,3),(2222,3,4),(2485,3,5),(2442,3,6),(2494,3,7),(2455,3,8),(2464,3,9),(2461,3,10),(2501,3,11),(2429,3,12),(50708,3,24),(16976,3,36),(0xa7898,3,37),(16287,3,43),(0x1103ab,3,48),(271,4,4),(2731,4,5),(2350,4,6),(1940,4,7),(2729,4,8),(2780,4,9),(1865,4,10),(3239,4,11),(2897,4,12),(0x3ae35f,4,36),(1320,5,5),(2511,5,6),(2815,5,7),(2640,5,8),(2582,5,9),(2787,5,10),(2295,5,11),(2295,5,12),(1373,6,6),(2597,6,7),(2536,6,8),(2536,6,9),(2471,6,10),(2589,6,11),(2736,6,12),(1350,7,7),(2846,7,8),(2806,7,9),(2535,7,10),(2653,7,11),(2531,7,12),(0x2890f3,7,35),(0x1991ff,7,48),(1315,8,8),(2612,8,9),(2809,8,10),(2321,8,11),(2321,8,12),(1260,9,9),(2785,9,10),(2275,9,11),(2270,9,12),(1357,10,10),(2956,10,11),(2528,10,12),(1275,11,11),(2686,11,12),(0x117e60,11,35),(1572,12,12),(0x21e7b4,12,49),(0x6e165,13,35),(0x4739f,13,48),(7445,13,49),(0x27d07,13,50),(0x113388,14,35),(1541,15,43),(5994,16,43),(0x1ce4a,17,35),(19866,17,43),(3299,18,43),(0x324ef,18,49),(0x27c6f,20,35),(0x39fdf,21,35),(42009,23,48),(9152,24,43),(0xa9879,26,35),(21582,27,43),(6110,28,43),(0xe4cc3,31,36),(12319,32,34),(0x67178,32,35),(0x18747,32,48),(0x14fff2,33,35),(0x2bbb4e,33,36),(0xcdaf0,33,46),(0x110774,34,34),(0xbb75d1,34,36),(0x197668,34,40),(49437,34,43),(0x16b591,34,47),(0x277115,34,51),(0xc244e,35,35),(0x27274a,35,44),(0x21e817,36,36),(0x3f59c3,36,40),(0x150b4c,36,45),(0x1e2893,36,47),(0x6aa4b4,36,52),(17,39,43),(0x3ce31,40,46),(572,42,43),(9962,43,44),(65719,43,50),(0xd0526,44,48),(0x1a16cc,44,49),(9029,45,47),(0x1c4d7,45,48),(0x1958de,45,49),(0x12a120,45,50),(0x1cd514,46,49),(0x21f7dc,46,51),(0x24fc6d,46,52),(0x2b7c9,47,51),(0x279e8,48,51),(0x104b2e,49,49),(0x299364,49,50),(0x37c0b,49,51),(0x22de9,49,53),(0x1a2cb4,50,50),(0x5e487,50,52),(0x256470,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(260,![1,-9,8,0,-40,3,7,-18,3,6,-16,24,26]),(93523,![1,2,-1,0,3,-2,0,-2,-2,-2,0,2,4]),(202,![0,37,-40,0,-22,-2,11,-15,-2,4,-7,7,13]),(232,![0,5,-8,0,18,2,11,27,2,0,-2,-40,-29]),(237,![0,38,-37,0,20,-20,25,-2,-20,-19,-20,-4,40]),(567,![0,25,-25,0,40,-14,12,11,-14,-15,2,-24,3]),(6425,![0,2,-3,0,-4,2,2,1,2,2,0,-4,-4])]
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
theorem conclusion : AffineWireTree.Solves t3913 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3913

namespace W113Vega13.C04.N3914
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3914
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3914.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x42cea,0x200100111100,[.raw 2 0x3fdf55f 8 0x13502012c020c04]⟩,⟨2,63046,0x100100211100,[.raw 2 0x37dfd5f 16 0x135020130012e012c0224022302060c]⟩,⟨2,77922,0x100100111200,[.raw 2 0x37df57f 8 0x135020130020604]⟩,⟨2,44708,0x1011011000211,[.raw 2 0x1d75ff5 8 0x130020604013502]⟩,⟨2,49160,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013502]⟩,⟨2,36209,0x1012010001111,[.raw 2 0x1df7f55 36 0x13002030401af3402de3203903102de2d062b012a32200a1d0a1c3c1b1e121e1104a619]⟩,⟨2,12537,0x1021010000111,[.raw 2 0x1f77fd5 10 0x130020131012f012d06]⟩,⟨2,37566,0x1011010000211,[.raw 2 0x1d77ff5 11 0x130021931012b01261907]⟩,⟨2,0x22d5a,0x1000120110100,[.raw 2 0x1fdf5df 10 0x134022404012c020304]⟩,⟨2,12778,0x1011020000111,[.raw 2 0x1d7ffd5 12 0x1300201330131012d022408]⟩,⟨2,1671,0x1011010001121,[.raw 2 0x1d77f5d 36 0x13002030403db320784314b2e04a62d272b0629032604a6246e206e196e106e0d078419]⟩,⟨2,30475,0x1002100111000,[.raw 2 0x1fdf57f 23 0x12e0219341e2c012b02200a1f0a1c021b021a0c0e3c13]⟩,⟨2,73884,0x1001200110000,[.raw 2 0x1f7f5ff 25 0x13202012a0329012703261e2101921f1e1a0a160a1202d413]⟩,⟨2,35245,0x110211000111,[.raw 2 0x35f5fd5 36 0x2ac3401963101963001af2c062b062a0529058a243c2001e61f3c1d3c0e05ee19012e02]⟩,⟨2,47974,0x110211001111,[.raw 2 0x35f5f55 25 0x12a0329012703261e2101921f1e1a0a160a1202d413013202]⟩,⟨2,60502,0x112011000111,[.raw 2 0x35f5fd5 23 0x19341e2c012b02200a1f0a1c021b021a0c0e3c13012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3914.length) := [(1611,0,0),(3397,0,1),(3415,0,2),(3437,0,3),(3389,0,4),(3236,0,5),(3242,0,6),(3209,0,7),(3202,0,8),(3190,0,9),(3209,0,10),(3230,0,11),(3240,0,12),(1737,1,1),(3656,1,2),(2706,1,3),(2392,1,4),(3329,1,5),(3547,1,6),(3264,1,7),(3491,1,8),(3427,1,9),(3284,1,10),(3691,1,11),(3571,1,12),(1667,2,2),(2711,2,3),(3036,2,4),(3306,2,5),(3293,2,6),(3557,2,7),(3461,2,8),(3430,2,9),(3638,2,10),(3413,2,11),(3156,2,12),(1796,3,3),(3594,3,4),(3438,3,5),(3429,3,6),(3441,3,7),(3374,3,8),(3430,3,9),(3413,3,10),(3380,3,11),(3432,3,12),(0x76e7e,3,13),(0xa69ff,3,25),(0x5360f7,3,51),(0x2372a4,3,52),(1379,4,4),(3506,4,5),(3725,4,6),(3110,4,7),(3462,4,8),(3467,4,9),(2994,4,10),(3715,4,11),(4007,4,12),(0x306c13,4,35),(0x1119d08,4,36),(0x606eac,4,45),(0x1fc833,4,48),(1645,5,5),(3204,5,6),(3274,5,7),(3230,5,8),(3252,5,9),(3273,5,10),(3128,5,11),(3173,5,12),(1554,6,6),(3305,6,7),(3176,6,8),(3162,6,9),(3357,6,10),(3070,6,11),(3002,6,12),(1554,7,7),(3240,7,8),(3221,7,9),(3084,7,10),(3303,7,11),(3435,7,12),(1595,8,8),(3202,8,9),(3239,8,10),(3092,8,11),(3119,8,12),(1603,9,9),(3259,9,10),(3114,9,11),(3148,9,12),(1567,10,10),(3271,10,11),(3393,10,12),(1558,11,11),(3076,11,12),(1510,12,12),(534,13,13),(32235,13,33),(8587,13,43),(0x370f9,13,46),(0x65bbf,13,48),(0x13ba1c,13,49),(2377,14,43),(0xd3bd7,15,48),(9661,17,43),(0x2d4b3,18,46),(3399,19,43),(3611,19,48),(2873,20,43),(5036,21,43),(0x6103e,22,31),(0x41702,22,40),(1351,22,53),(0xbb807,23,50),(0xd15e9,24,50),(0xa1ed4,25,48),(0xa01e0,26,35),(70806,26,47),(0x2710b,26,48),(0x3495d,26,50),(46522,27,50),(1438,29,43),(1223,29,49),(0x7d52a,31,31),(10350,31,35),(0xb1c7e,31,40),(0x73f8b,31,50),(4555,32,43),(0x13b2df,33,46),(0x57ea5,33,48),(0xca054,33,49),(24057,34,43),(0x5d452,34,51),(0xd4bd7,34,52),(0x93690d,35,36),(0x5abb34,35,40),(0x121747,35,45),(0x324c80,35,47),(0xb3755,35,51),(0x2aee8c,35,53),(0x65230a,36,36),(0x45907f,36,40),(0x779e7,36,45),(0x1e7bcb,36,47),(0x101410,36,51),(0x521393,36,53),(0x2a4e8,40,44),(0x62e1d,40,49),(0x1b1453,40,50),(1817,42,43),(21272,43,45),(12375,43,52),(13671,44,51),(0xffa23,44,52),(0xc2c25,45,47),(0x120f89,45,49),(0x82e60,46,52),(0x19542,46,53),(0x790fe,47,53),(0x144f3a,49,51),(0x109239,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(747,![1,16,-15,0,40,-4,-15,14,-4,-4,16,-14,-24]),(515,![2,16,-11,0,24,-18,-11,9,-18,-17,-28,34,40])]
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
theorem conclusion : AffineWireTree.Solves t3914 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3914

namespace W113Vega13.C04.N3915
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3915
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3915.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x80bdc3708e8a9ebc0a0,0x1002100111100,[.raw 2 0x1fdf55f 23 0x1430052f142e012b0620021c0a18081202113213012c02]⟩,⟨2,0x10834c7ffe207a96070,0x112011000111,[.raw 2 0x35f5fd5 23 0x193319311930372c012b0c200c1b021a0c0e5513012e02]⟩,⟨2,0xedbd45aef1a476d0eb0,0x112011000011,[.raw 2 0x35f5ff5 23 0x12c021430052f142e012b0620021c0a18081202113213]⟩,⟨2,0x55feeb31b668e732a0,0x111021000011,[.raw 2 0x357dff5 8 0x12c020133022404]⟩,⟨2,0xbb8929b45e9727ada80,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133022404012c02]⟩,⟨2,0xbac262a0cbc63b77490,0x110201001110,[.raw 2 0x35fdf57 17 0x1934012b01261907013201310130020708]⟩,⟨2,0x3efc0b319ac16aaabc0,0x110201001111,[.raw 2 0x35fdf55 25 0x14340f30052f012b06200a1f021c0812020e2d130132020704]⟩,⟨2,0x24af0d43e27e3515b70,0x1001210110000,[.raw 2 0x1f775ff 25 0x13202070414340f30052f012b06200a1f021c0812020e2d13]⟩,⟨2,0x367bbe9ca563fce8c70,0x1001210110001,[.raw 2 0x1f775fd 17 0x132013101300207081934012b01261907]⟩,⟨2,0x550c808ff7d6a0e5fc0,0x1001010110120,[.raw 2 0x1f775df 11 0x1933012b01291907013402]⟩,⟨2,0x2012dd53ebc4f6af360,0x1012010000111,[.raw 2 0x1df7fd5 28 0x1300201a031502e01a02d032b021e021d201c021a2018221101f515]⟩,⟨2,0x3b5651976126c14ce00,0x1021010000111,[.raw 2 0x1f77fd5 10 0x130020131012f012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3915.length) := [(0x685348fddc7779ec2938,3,49),(0x8804bbe41ea1fc1e610,4,47),(0x8092048c9168d167ce0,11,14),(0x1f03aee19ea459b72d80,12,13),(0x26e1d016126e51f125a0,12,14),(0x6c635ea32a1816fce2a,12,43),(0x2ca6178fa4cf5053500,12,49),(0x89b4a4bbc6844d95f60,13,13),(0x4f552db30db4e4719fe0,13,35),(0x40c0872e62a042da6a,13,43),(0xc65cc443f2cbd40bae0,13,47),(0x159eb4a26222f59f0800,13,50),(0x29aba139f0ff94325048,13,52),(0x9bd7669aa96c506e9f8,14,52),(0x616fbee180c3d7a8e70,15,47),(0x912e8170e771f8c11c,16,43),(0x3135384e1d7b0085f40,16,48),(0x3244bfa19b0ae898100,16,49),(0x2faa811c10c7b07e4c8,17,52),(0x18f555ab1fa038a7d80,18,43),(0x19712c3704086a50bd60,18,49),(0xe98204dd9f9f81297c0,20,36),(0x1dbd45f023025036e80,21,36),(0xe254aa7cf2756626700,22,31),(0x13af9e388e53f695ecb0,22,51),(0x4d1d98223ef25168ea50,23,50),(0x4b3bbbec8886c3b50c0,24,24),(0x4c58165f97afdd400f80,24,36),(0xdd85f4d55921e477820,24,48),(0x680a051af65aab812c,25,43),(0x45b5b50e93eb6769780,25,47),(0x1aaa827f6f48882d530,25,48),(0x4049024648b468b3e70,25,52),(0xd1be44586e9d7003f80,26,35),(0x1107463a6f202057a0b0,26,47),(0x22a8c168096668629b80,27,36),(0x11ad0a3fb68cfbc7f78,27,52),(0x6bb382cfb193ba6a9c0,28,35),(0xbc2908c673036694ac0,29,36),(0xfef9564be0c9eb2b2b0,29,50),(0x6d8f6fabfdcea151118,29,52),(0xe701cddd52738c3d180,30,48),(0x9e4f4a7cb46b219eb60,31,34),(0xa88c186bf8e7b9d3d80,31,36),(0x1a98be92fd0dc7be970,31,48),(0xf52ade1ea3bc14cac10,31,50),(0x491df0e6b7b7f0e8f00,32,34),(0x162e1156598ffefbc820,32,35),(0x83c5c0113aabb2f487c0,32,36),(0x252f59259c77d8518c8,32,43),(0x21bfb7f5fe943753d730,32,45),(0x1d119ce0480becdb9020,32,46),(0x20de06cadb34a7bc7bb8,32,52),(0x2218b602f4700a7079e0,33,35),(0x37f619e7973d42e601e0,33,36),(0x6333fdeaae2c882ac50,33,50),(0x6f9bf2e1c5080a22bc0,35,38),(0x7c880a855c87deacec0,35,41),(0x70a24d2bb9c5bdd1fb0,35,42),(0x35782387e6eb9963e24,35,43),(0x3cff9c0369b76868140,38,50),(0x68e5d12a353086839,39,43),(0xbe45faf65edd59e4f8,39,49),(0x230aa69bb227c045998,40,45),(0xb743cd0cfeeb15e590,42,48),(0x3d441ae8fed2bd62ce,43,43),(0x1ff946a950133f175ab,43,45),(0x2e3c27a93856b94b784,43,46),(0x51eb6ef79d2ee28041a,43,50),(0x1eff712c2f62fb88916,43,52),(0x2017abe274be2fb5af18,44,45),(0x24d537fcbe5cd8873f8,45,50),(0x40e060f9064dea94af98,46,51),(0x8845a5220bd01127308,47,47),(0x2f108bf21aa02a236a48,47,49),(0x1847ce5a6c662b70f798,47,51),(0x1970d41c9fb30e4dd18c,49,51),(0x15d20fb0a51a99ce66d8,51,51)]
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
theorem conclusion : AffineWireTree.Solves t3915 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3915

namespace W113Vega13.C04.N3916
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3916
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3916.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x34cb870365d1187877e,0x1002100111100,[.raw 2 0x1fdf55f 23 0x1430052f142e012b0620021c0a18081202113213012c02]⟩,⟨2,0x3658028857f26dfcf14,0x110201000110,[.raw 2 0x35fdfd7 17 0x1933012b0126190701310130012e020708]⟩,⟨2,0x18c138a4582f8e25b80,0x112011000011,[.raw 2 0x35f5ff5 23 0x12c021430052f142e012b0620021c0a18081202113213]⟩,⟨2,0x13bd977d71818efb9c0,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0xe5add1a0c03939254c,0x110201000111,[.raw 2 0x35fdfd5 29 0x2ac33019631019630062b012a0a213c203c183c0e02c513012e020704]⟩,⟨2,0x181a115a9c86944cdd8,0x110201001111,[.raw 2 0x35fdf55 29 0x19331430052e012b02210a200c1f02160a12020e280337170132020704]⟩,⟨2,0x928c3b9f693fb65cf4,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0xa83c1a3370fb027ee,0x1001210111001,[.raw 2 0x1f7757d 17 0x1310130012e0207081933012b01261907]⟩,⟨2,0x22b752e145140acdc0,0x1011010000211,[.raw 2 0x1d77ff5 11 0x130021931012b01261907]⟩,⟨2,0x11d48ab57c5446d7bf8,0x1021010000111,[.raw 2 0x1f77fd5 10 0x130020131012f012d06]⟩,⟨2,0x10f2cda7bac817d9a7c,0x1001010110120,[.raw 2 0x1f775df 23 0xd2b0729012602ac230a1a78183c0d02c50f0133020304]⟩,⟨2,0x7f0f4fe583b2f7ad6,0x102101111000,[.raw 2 0x37dd57f 28 0x1a031502e01a02d032b021e021d201c021a2018221101f515013002]⟩,⟨2,0x360d13ebd5a09fa8fe,0x120101111000,[.raw 2 0x37dd57f 10 0x131012f012d06013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3916.length) := [(0xea3cc8ae38d4493119c,3,12),(0x8edc10c1c2ce13b0d74,3,13),(0xe6126994a8eaef3bc98,3,14),(0xa266459df8022181b5c,3,32),(0x9e5ca37e2b60e46904,3,43),(0x1ca23ab396b2bcdde7dc,3,47),(0xd0ddc15d78c006aeee0,3,49),(0xe79cb6ed4bd8859f628,7,47),(0xf2d6cd47e730946b734,7,50),(0x6ff6ebf540923c7ad8,7,51),(0x33f6875b9f57db0b7f4,11,14),(0x383837b7184b2f8b6f68,12,12),(0x1cb7d29251bef9dab68,12,13),(0x37d7c52f34164db1878,12,15),(0x1c746ddcf5cae553c9c,12,43),(0x4faa12e4b08ae40509e,12,47),(0x13832361ec60432b5182,12,49),(0x285b09fa32dcd63f92c,13,13),(0x271c4188a6bd820aebc,13,32),(0xe0a567549e0ad231e58,13,35),(0x17588bfd3df2fc71e0,13,43),(0x23b1791f4ba083a9ae2,13,47),(0x97b035a3215dcfc34c8,13,51),(0x201c7b993a6b562c9b4,14,15),(0x111d863c99bcd7ecf300,14,35),(0x396251ac5c218da196,14,43),(0xace0414ecc05c0e8a6c,14,46),(0x9bd2cf2462e520e82c2,14,51),(0x132cd91d456b439b0f8,15,24),(0x21d6e8bce1ec11e71a8,15,31),(0x240e820a642d47ba58,15,32),(0x6abfae2871245382bd8,15,35),(0xbec153466a5adee958,15,47),(0x55e03a6944f7f31338,16,43),(0x3e8ff27c7c1d5eeefae,16,48),(0x3e50781229c91cd9fd0,16,49),(0x23ea43751bab71975a,18,43),(0x1a6794c45693860ec5e,18,49),(0x4adfc542b189de4370,21,35),(0x50f360779a16e5627fc,23,46),(0xea6dc2e348c6ed9f64,23,47),(0xe07eab9be187b0f24c,24,24),(0x6d70a439b4a18405398,24,36),(0x6611b1d4460bb59e868,25,35),(0x47dde33251fa4ef40a8,25,45),(0x374873b608276979c38,25,50),(0x563e3c7b4e3742ca60c,25,51),(0xaf8a4310f0768191f70,26,35),(0x2c8cc4a4b134cf79590,26,36),(0x9eed69dbaf67e65e7c,27,35),(0x480fd32d4055b7bef00,28,36),(0x4204c624aa443d0587c,31,35),(0x5b6fb3f1796c4cc9930,31,51),(0x1068dbbd954063308950,32,34),(0x132720df7a04849fc10c,32,35),(0x2cb3241fe2a70b37f5c4,32,36),(0x69c16e1f339ed88d1e,32,43),(0x7b1533d4c1db13892d0,32,45),(0x11fbc397f0168e1922c6,32,46),(0x74d34eb1e24eed52c58,32,51),(0x66de6eb10fa92ea2e58,33,35),(0x290ea621457c703314,33,43),(0x1071a25efe1adc56310,34,36),(0xc1b10c7da07852b78a,35,42),(0x22d75b7f26cce05b5c4a,36,48),(0x20d17041e808e745d,39,43),(0x53f7055350210562d8,42,48),(0xa9fbccd6575a784f7,43,43),(0xb50eee9f05266132e9,43,46),(0x1d4cd26424b7da07a6,43,47),(0xf8d58c2439e45676bd,43,51),(0xe43ac28a70824d53bf4,44,51),(0x570168606a4c234dc6f,45,45),(0x5fb1a660fcbe3a1ccfb,45,48),(0x4138173ed5f0ff48275,46,49),(0x7c5143c7fb54a1dfb9f,47,49),(0x40828f43d7d20fd2c27,48,48),(0x1177063f43485f250473,49,51)]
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
theorem conclusion : AffineWireTree.Solves t3916 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3916

namespace W113Vega13.C04.N3923
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3923
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3923.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3b5bb378acb3b53b9a2f4,0x1002100111000,[.raw 2 0x1fdf57f 36 0x12e02193505bc33058a3205bc2c1d2b012a032602a21c02a21b141a0a1902a20e10e619]⟩,⟨2,0x4c52c25f8492b2007974,0x1001100112000,[.raw 2 0x1f5f5ff 6 0x12e02013302]⟩,⟨2,0x12802d65941a68ab1b32e8,0x1001200111001,[.raw 2 0x1f7f57d 37 0x12e020004019635193206b92d202b062a1f2611fc24462001821f01821b3c19460e0cd919]⟩,⟨2,0x9cc05e612cac3cf74f1d0,0x1001020111001,[.raw 2 0x1f7f57d 37 0x136020004019635193206b92d202b062a1f2611fc24462001821f01821b3c19460e0cd919]⟩,⟨2,0x3ef1585fe808f0a81a0a0,0x1001010121000,[.raw 2 0x1f7777f 35 0x13602193503db3103c230132b012a0129022601e62101be1b0a190a1301b40d088119]⟩,⟨2,0x37e4725131d34b026b80d2,0x1001010200110,[.raw 2 0x1f77fd7 19 0x1936012b012a1907013301310130012e012c0a]⟩,⟨2,0x4540652f680807b2c632e,0x1011010200111,[.raw 2 0x1d77fd5 32 0x29335048d320293310b2b212a162901266e1d0a1a05f8166e15139217013002]⟩,⟨2,0x3cd2230434c33a68e64cb0,0x200101111000,[.raw 2 0x3fdd57f 6 0x13002013402]⟩,⟨2,0x97fedb13ec7f6aa4d3490,0x1001100211000,[.raw 2 0x1f5fd7f 34 0x12e027d353233323264316430322d322c022b0c2a05bc231e20018c1f3219048d1b]⟩,⟨2,0x23fbced6ba958b28c95af4,0x1000120111100,[.raw 2 0x1fdf55f 26 0x3c36283314321431012b01a024101802170811020f6915012c02]⟩,⟨2,0xc1e64b29dbf7c0f224be0,0x110101200111,[.raw 2 0x35ddfd5 23 0x32316430192c022b022a0a1f0a1d14160a0e4b13013602]⟩,⟨2,0x8d7e35321c5904e078c62,0x110101020111,[.raw 2 0x35ddfd5 35 0x193503db3103c230132b012a0129022601e62101be1b0a190a1301b40d088119013602]⟩,⟨2,0xa4fa81706897895766b94,0x100101121000,[.raw 2 0x37dd77f 32 0x13002029d360535019631062b04213a1f3c1d0a18061602153a0e0a0d01aa19]⟩,⟨2,0x335bfb3c46f2df0d230176,0x1001010211000,[.raw 2 0x1f77d7f 23 0x1360232316430192c022b022a0a1f0a1d14160a0e4b13]⟩,⟨2,0x14f0855a281ff7502436d6,0x112011000011,[.raw 2 0x35f5ff5 27 0x12c020531552e022b02211020021c161802160412120e3c006417]⟩,⟨2,0x1619318c0db73488f6a18,0x111021000011,[.raw 2 0x357dff5 26 0x12c023c36283314321431012b01a024101802170811020f6915]⟩,⟨2,0x5c02db11b36f4ba10ee4c,0x1010100211100,[.raw 2 0x1ddfd5f 17 0x12f0219361930192c012b012a3200190d]⟩,⟨2,0x394a6c521f392628afee0,0x100111120,[.raw 2 0x3fdf55f 35 0x32363c356930192f282e082b41280182240a22021f0a1d1016101401af1b012c020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3923.length) := [(0x3fafacc895bba616e8518,0,41),(0x4fe73c58ce6878e6b82c4,12,38),(0x18cc22bdfbfe060f4331d4,13,13),(0x139bec20efeba70ff76c5c,13,14),(0x2f4ada192fa8ebc4362518,13,18),(0x1f3c1e9045c3f9a78b4ebc,13,22),(0x2160dd63785998354a75ec,13,33),(0x3d082d2fd4cf4eebb5ccc,13,43),(0x4eab9a0add3dd117ea3a74,14,14),(0x1cfc0918c9dd2fa0d0b90,15,16),(0x299ec7bc7363ca5d20c718,15,18),(0x2a7b22ae0ae889c01c0a08,15,22),(0x2ac1b832422925d084e80,15,33),(0x62364db7ccfadc019645e,15,47),(0x1c1e97ab923def317ffc60,15,51),(0x27cf072ae6c5f76313bb88,16,31),(0x55076d89399e6db63239e,16,43),(0x11e0d1410e8d3c46a2646c,16,51),(0x19448bad1ea077cb509a04,18,18),(0xdcbc8710e3c70c4cdc0c,18,33),(0xcc6591c73fbe17216e9a8,18,47),(0x54011958dda5f6b53c5e0,19,43),(0x91e1192adfab8c009fdc,22,41),(0x86d199501cb1f432864f2,22,50),(0x1d408ce0caac744252e628,22,54),(0x487616bdf8a8f71209ce8,23,34),(0x3d2f407356cf070e486ba,23,43),(0x84a4837779b8c378d8bb6,23,49),(0x17c5be23fe58bce4a4968,25,43),(0x3d13afe60c935a123f26f2,25,46),(0x243b0b5efc547b8904e74,25,52),(0xebebee9dd3dbd5c151ffe4,26,36),(0x11c84bab11be6c263c400,26,43),(0x92e5e402d588698e581816,26,46),(0x2bd2e00471b55544cb60e4,26,49),(0x1f25172bbca96168f6084a,26,54),(0x4912ccf00e674d3c92898,27,45),(0x309a31610c9719a0bb52a0,28,36),(0xe50caa63aaf446f5a5c36,28,48),(0x2ecda457a05aeca03ebcc,28,49),(0xe4904ebbf4c37619aaaec,29,32),(0x1241a6b5b6143d5af84a8c,31,36),(0x16cd63fd989c9348fb7268,32,49),(0x5004cca50b85ae89770e90,33,36),(0x255483579586439c7e86a,33,43),(0x7b09442014feb8eddc116,33,48),(0x70c2feaff9f584350edeb4,33,49),(0xcf29fc3e3531a87ec5924,35,38),(0x1f16c200db6552a5ee472,35,41),(0x3ec3de1a4b5d2acd21a516,36,38),(0x532a308a0bd6965b9ed48,36,39),(0x19171dd3cedd8ab219a98c,36,42),(0x472b6fd208bea2a8d0ed,38,43),(0xf39b1a7b8819f9b638ec9,38,45),(0x14f080b84d6d33b3ee93bb,38,46),(0xc5dccb38330f01a861def,38,48),(0x8c2129ee3caf008a2eee1,38,49),(0x9f3504afa95a5c44308a,39,43),(0x161d9c25834c62fe53086,39,49),(0x29a65b6e19169b7e834fe,39,52),(0x6bc38644ba4e927409641,39,53),(0x382ef7829d00391320cbd,39,54),(0x138457f8187b8b172f5b93,40,42),(0x8970966fa295baaaab5,41,43),(0xd6774c848261751e7fe81,41,46),(0x41094b001bd85bb5086c,41,49),(0x1eeebf6ef488c2f42fc18,41,54),(0x142dfec943b9880bbbaaa4,42,45),(0xa0cf3b69207f0ae03686d,42,49),(0x861b204e96b201a80229e,42,54),(0x6d3d019ff04cce85887e,43,43),(0x34714968c39004cd8553e,43,46),(0x13b7a87f67e8773224da,43,47),(0x1dfaffaf17a957f56c0c1b,45,45)]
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
theorem conclusion : AffineWireTree.Solves t3923 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3923

namespace W113Vega13.C04.N3924
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3924
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3924.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,52079,0x1002100111100,[.raw 2 0x1fdf55f 27 0x531552e022b02211020021c161802160412120e3c006417012c02]⟩,⟨2,14758,0x1001200111000,[.raw 2 0x1f7f57f 29 0x12e0264364b351932192d032a02260196243c1f141b14190a1702ac17]⟩,⟨2,0x3cf10,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1330132012e022408012c02]⟩,⟨2,44008,0x1001100211000,[.raw 2 0x1f5fd7f 28 0x12e020a3619350a320a310a300a2d022a018c2306201c1f0a195f17]⟩,⟨2,0x25eeb,0x110201000111,[.raw 2 0x35fdfd5 8 0x13602012e020704]⟩,⟨2,31748,0x1001010110200,[.raw 2 0x1f775ff 10 0x1320201360133012e06]⟩,⟨2,0x22e55,0x1001010111200,[.raw 2 0x1f7757f 10 0x1330132012e06013602]⟩,⟨2,13473,0x110211000111,[.raw 2 0x35f5fd5 29 0x64364b351932192d032a02260196243c1f141b14190a1702ac17012e02]⟩,⟨2,0x2cb18,0x200101111000,[.raw 2 0x3fdd57f 6 0x13002013402]⟩,⟨2,6427,0x100101211000,[.raw 2 0x37ddd7f 32 0x13002029335048d320293310b2b212a162901266e1d0a1a05f8166e15139217]⟩,⟨2,18026,0x1011010200111,[.raw 2 0x1d77fd5 32 0x29335048d320293310b2b212a162901266e1d0a1a05f8166e15139217013002]⟩,⟨2,88497,0x111021000011,[.raw 2 0x357dff5 12 0x12c0201330132012e022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3924.length) := [(13690,0,0),(27130,0,1),(26225,0,2),(27120,0,3),(27630,0,4),(26952,0,5),(27742,0,6),(26664,0,7),(26924,0,8),(26870,0,9),(27112,0,10),(26859,0,11),(27506,0,12),(0xf9094,0,53),(14562,1,1),(27072,1,2),(26599,1,3),(27669,1,4),(26549,1,5),(27990,1,6),(25667,1,7),(26617,1,8),(26052,1,9),(26109,1,10),(26326,1,11),(26953,1,12),(14771,2,2),(26930,2,3),(26364,2,4),(26568,2,5),(25537,2,6),(27460,2,7),(26660,2,8),(27359,2,9),(27595,2,10),(26658,2,11),(26936,2,12),(13586,3,3),(27174,3,4),(27010,3,5),(26998,3,6),(27218,3,7),(26994,3,8),(27236,3,9),(27443,3,10),(27032,3,11),(27334,3,12),(0x48016,3,33),(14247,4,4),(26376,4,5),(28290,4,6),(26110,4,7),(26359,4,8),(26661,4,9),(27735,4,10),(26228,4,11),(28422,4,12),(0xa9d35,4,35),(0x3033ae,4,46),(13787,5,5),(26716,5,6),(27465,5,7),(27563,5,8),(27170,5,9),(26495,5,10),(27667,5,11),(26280,5,12),(14339,6,6),(25908,6,7),(26704,6,8),(26366,6,9),(26862,6,10),(26615,6,11),(27840,6,12),(14050,7,7),(27435,7,8),(27724,7,9),(27317,7,10),(27656,7,11),(26612,7,12),(13779,8,8),(27162,8,9),(26469,8,10),(27655,8,11),(26277,8,12),(13770,9,9),(27552,9,10),(27263,9,11),(27077,9,12),(14334,10,10),(26469,10,11),(28431,10,12),(13844,11,11),(26096,11,12),(0x9bb35,11,47),(0xd68d8,11,51),(14329,12,12),(0x36719,12,40),(0x65394,12,47),(0x868ea,12,48),(0xe5e35,12,53),(0x67b3e,13,35),(39831,15,23),(2612,15,43),(0x3b80d,15,46),(0x42ae3,15,50),(78650,15,51),(0x817bc,16,51),(47770,18,46),(0x44151,19,35),(0x21773,19,46),(0x4ee44,20,35),(1867,21,43),(1914,22,43),(0x92943,23,35),(93185,23,45),(0x5ab9a,23,46),(0x32331,24,35),(0xd7eb8,24,36),(10106,24,43),(0x106185,24,46),(81454,25,53),(2020,26,43),(0x31be1,26,46),(0x26931,26,47),(0x138595,28,35),(0x111752,28,36),(0x189b8,28,46),(6114,29,35),(8893,29,51),(0x3dc66,30,36),(0x8ef23,31,36),(0xa203e,32,36),(9084,32,43),(0xedaad,32,46),(0x35472,33,35),(0xc4f76,34,36),(77060,34,43),(0x121307,34,47),(0x78c5a,34,48),(3120,35,43),(0x288a5,35,53),(0x185634,36,40),(80654,36,43),(0x1bffa2,36,47),(0x802da,36,48),(0x1a0c97,36,49),(0x47ec9,36,53),(858,42,43),(622,43,43),(4490,43,49),(0x8bcf5,45,47),(0xb9e94,45,48),(0x2e9ed,45,49),(0xb9d08,45,50),(0x7fc30,46,49),(0x1092d3,46,53),(5858,47,48),(0x36e8f,47,50),(0x704a9,47,53),(0x9442c,48,53),(0x7d53e,48,54),(0x9bfc1,49,51),(30659,50,50),(0xb2a10,51,53),(6801,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(407,![17,31,-22,0,40,-18,40,-33,-18,-17,8,-21,33]),(596,![4,19,-32,-8,-10,15,15,-10,15,-14,-40,15,-29]),(13400,![1,3,-2,0,1,-1,1,-3,-1,-1,0,2,4]),(991,![7,25,-19,0,15,-14,5,-29,-14,-14,3,21,40])]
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
theorem conclusion : AffineWireTree.Solves t3924 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3924

namespace W113Vega13.C04.N3927
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3927
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3927.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1dce3,0x1002100111100,[.raw 2 0x1fdf55f 27 0x531552e022b02211020021c161802160412120e3c006417012c02]⟩,⟨2,0x463d3,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1330132012e022408012c02]⟩,⟨2,0x38b8e,0x1001200111000,[.raw 2 0x1f7f57f 25 0x12e02193219311930192c012b012a32241e1f0a1b0a0d6415]⟩,⟨2,0x1f621,0x111021000011,[.raw 2 0x357dff5 12 0x12c0201330132012e022408]⟩,⟨2,0x1fd0e,0x1011010200111,[.raw 2 0x1d77fd5 36 0x6434048d32048d3103a92c192b152a1d29281c281b281a05c6165015280f13c41b013002]⟩,⟨2,634,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13402013002]⟩,⟨2,33195,0x110011002111,[.raw 2 0x35f5fd5 6 0x13302012e02]⟩,⟨2,45206,0x112011000111,[.raw 2 0x35f5fd5 23 0x193319321e2c012b02200a1c0c1b021a0c0e5513012e02]⟩,⟨2,19986,0x200101111000,[.raw 2 0x3fdd57f 6 0x13002013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3927.length) := [(5158,0,0),(9592,0,1),(8034,0,2),(0x71105d,0,3),(8212,0,4),(10377,0,5),(9862,0,6),(8852,0,7),(8880,0,8),(8911,0,9),(9058,0,10),(8751,0,11),(9310,0,12),(0xd6d46,0,15),(0x2f833,0,24),(0x10f3fd,0,33),(10232,0,38),(0x1c8af8,0,45),(0x21a3a,0,47),(0xc5b68,0,51),(0x1ec661,0,54),(0x18faa4,0,55),(4349,1,1),(9297,1,2),(9340,1,3),(8947,1,4),(9167,1,5),(8958,1,6),(8900,1,7),(8997,1,8),(8907,1,9),(8768,1,10),(9491,1,11),(9058,1,12),(5003,2,2),(9909,2,3),(8966,2,4),(8413,2,5),(9273,2,6),(8843,2,7),(8933,2,8),(8836,2,9),(9197,2,10),(8260,2,11),(8707,2,12),(5189,3,3),(9889,3,4),(7819,3,5),(8792,3,6),(9256,3,7),(9189,3,8),(9223,3,9),(9480,3,10),(8851,3,11),(9130,3,12),(0x1b2448,3,47),(0x9f7c6,3,49),(0x2a3f34,3,50),(0x34e398,3,53),(4840,4,4),(8497,4,5),(9179,4,6),(9263,4,7),(9234,4,8),(9265,4,9),(9539,4,10),(8964,4,11),(9391,4,12),(5097,5,5),(9363,5,6),(9073,5,7),(9057,5,8),(9098,5,9),(8869,5,10),(9256,5,11),(9112,5,12),(4267,6,6),(9268,6,7),(9202,6,8),(9216,6,9),(8722,6,10),(9931,6,11),(9006,6,12),(4653,7,7),(9262,7,8),(9298,7,9),(9370,7,10),(8929,7,11),(9120,7,12),(4613,8,8),(9246,8,9),(9305,8,10),(8976,8,11),(9104,8,12),(4656,9,9),(9309,9,10),(8974,9,11),(9155,9,12),(4551,10,10),(9615,10,11),(9114,10,12),(0x52860,10,50),(4201,11,11),(9571,11,12),(0x81d2e,11,53),(4780,12,12),(0x6e019,12,55),(12052,13,43),(0x25920,13,48),(0x51cb9,13,53),(0x20a3c,13,54),(0x8ccb8,13,55),(0xfbea5,14,35),(0x1db99,15,36),(4685,15,43),(21622,16,43),(0x76d5d,16,48),(0x4f301,16,55),(0x47331,18,46),(14113,18,48),(94039,19,48),(20431,20,43),(0x4bcc2,22,55),(14135,23,43),(0x10a2a3,24,35),(0x36450a,24,36),(2593,24,43),(0x5c10e,24,46),(0x1dd66,25,55),(10999,26,43),(0x76029,26,46),(0x1322ee,29,36),(0x37734,29,48),(4017,31,35),(0x154399,31,36),(34412,31,43),(0x1be0a3,32,36),(0x4fde3,32,46),(0x1cbafb,33,35),(0x109690,33,36),(5283,33,43),(0x61b2a,33,46),(0x135080,34,36),(0x814c3,34,50),(0x1649f3,34,51),(0x8065c,34,53),(0x1b0556,34,55),(0x26d03,35,38),(0x6c6b1,35,45),(0x6802b,35,51),(0x974b8,35,54),(0xf83a6,36,48),(0x5e928d,36,55),(0x1317b9,40,46),(3746,41,43),(42764,41,55),(14109,43,46),(29137,43,49),(9979,43,52),(0x1086e4,44,48),(0x131863,44,55),(0x1b35a,45,48),(0x491b7,46,46),(0x2a0ad5,46,50),(7055,47,50),(0x1e2cd,48,53),(0x3cff2,48,54),(0x63ed2,51,51),(0x1c762,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1833,![3,22,-16,5,13,-12,-1,-18,-15,-15,-1,24,40]),(161,![23,-13,22,4,10,-2,-34,7,5,5,-20,40,-8]),(3582,![38,10,-13,-40,-23,31,7,-7,-6,-6,-11,2,-1])]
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
theorem conclusion : AffineWireTree.Solves t3927 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3927

namespace W113Vega13.C04.N3928
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3928.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x8560441732dc1b2,0x1002100111100,[.raw 2 0x1fdf55f 27 0x531552e022b02211020021c161802160412120e3c006417012c02]⟩,⟨2,0x247a820eb955420a,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1330132012e022408012c02]⟩,⟨2,0xb7443b593351e2a,0x110201000110,[.raw 2 0x35fdfd7 14 0x137012f012c06012e0207020006]⟩,⟨2,0x14f11f079f115bce,0x110101000120,[.raw 2 0x35ddfdf 14 0x137012f012c0601360222020006]⟩,⟨2,0x1070a2c047a2ca1c,0x1001010111200,[.raw 2 0x1f7757f 16 0x1330132012e060137012f012c020008]⟩,⟨2,0x4bf01f699e98b6e,0x1001210111000,[.raw 2 0x1f7757f 14 0x12e0207040137012f012c020008]⟩,⟨2,0x87ad0d15b7e199c,0x1001010111021,[.raw 2 0x1f7757d 14 0x13602220200060137012f012c06]⟩,⟨2,0x1116ee10fbc6fa6,0x1001010111201,[.raw 2 0x1f7757d 16 0x1330132012e0200080137012f012c06]⟩,⟨2,0x6231291567829ec,0x1001102110000,[.raw 2 0x1f5f5ff 27 0x5370536193514320f310a30052d0a24061d0219020d2317013302]⟩,⟨2,0x1531b4661d8d36c6,0x111021000011,[.raw 2 0x357dff5 12 0x12c0201330132012e022408]⟩,⟨2,0x3e6ca3c9094d85a,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13402013002]⟩,⟨2,0x89697026e7fc0e8,0x1011010200111,[.raw 2 0x1d77fd5 36 0x6434048d32048d3103a92c192b152a1d29281c281b281a05c6165015280f13c41b013002]⟩,⟨2,0x860226fa1e4a0,0x200101111000,[.raw 2 0x3fdd57f 6 0x13002013402]⟩,⟨2,0x6749550839b35ec,0x100101211000,[.raw 2 0x37ddd7f 36 0x130026434048d32048d3103a92c192b152a1d29281c281b281a05c6165015280f13c41b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3928.length) := [(0xea6d6faa163c540,0,13),(0x394d7353e5a51f80,0,14),(0x69fcff2cf0ee524,0,18),(0x222e59149cdb60a0,0,52),(0x6bc2a13060eec0e,3,43),(0xf46dc2af7b6d42,10,43),(0x8d74fb862e156a8c,12,13),(0x16d18e47969ea8,12,33),(0xbec125a986cff406,12,51),(0xab50c72050c7e90,13,13),(0x12adfa9d8b02442f6,13,35),(0x2375aa566bcdb60,13,43),(0x3d50eeb5a55bd41b,13,46),(0x47814848e3bf648,13,47),(0x4175d8d2392c82a6,13,51),(0x1f78bf7647d73f38,15,36),(0x65398286bbf93059,15,46),(0x79d7b35ddaedc96,15,48),(0x3e55f9e3a6a61fe0,15,51),(0x47176efb5c467e70,16,35),(0x6084788eeed2bc4a,18,35),(0x47002645d70cc27e,18,46),(0x25c87cf1e6b12446,18,51),(0x585cea7c4d8a4c6,19,35),(0x223972e68f683d16,20,36),(0x7d224c8c9149d3c,22,22),(0x18d5d99c2bf0b6dc,22,31),(0x57c38642f798facc,22,34),(0x4470446ea7498234,22,35),(0x6bdaa6445fcd3684,22,36),(0x1eb95aab5da9ac4,22,43),(0x50fa1e0545c088a8,22,50),(0x13eefd54be642b8a,22,51),(0x9405b9f7ae3b3e0,24,34),(0x5b5367160ac827d4,24,36),(0x17bb09d1018fb926,24,50),(0x1669a6d840293b75,25,46),(0x55db9bad5065f51b,26,46),(0x6a5c0c12a56bf1c2,28,35),(0x79aacf724999944a,28,36),(0x16701d182b29f810,29,35),(0x30e764010b6d2cec,31,34),(0x69261eafa188898,31,53),(0x48888fd73c3b41a0,32,34),(0x70c386c1fdf45bd0,32,36),(0x1099728d886c43a,32,45),(0xd4a7b654e0358eb,32,46),(0x562355e98cf8e09a,33,35),(0x9db07079d96b20a8,33,36),(0xb0fa1d048da57945,33,46),(0x14547d41af444a54,33,51),(0x17f5a1820e5471870,34,50),(0xcd4f11e4c5f40c08,34,53),(0x933264db4db90d40,34,55),(0x877dd318e6f0f00,35,43),(0x592cca44a8c09d0a,35,54),(0x428d60e317dec3b,36,38),(0x90cdf7d51eb7531,36,43),(0xf20cafd50a0b1187,36,49),(0x3353c479317d0302,40,53),(0xbaee0663072,43,43),(0xb0a84020b5b7ab,43,45),(0x517fa29d905589c,43,47),(0x35e90f7fcecd8e4,43,51),(0x27a2c27a48fea9d,45,45),(0xac1f0172762890a,45,49),(0x7ce74bbbee5964ba,45,53),(0x93fdc2bd0cf68376,46,49),(0x1050ba04b409c32bc,46,50),(0x776c42fb6c7b8980,46,54),(0x15b5d3da58a0ac9,47,51),(0x315b4f7377c1b5e9,49,52),(0x3e68445ed0b7c18,49,55),(0x3f377b574934651f,50,53),(0x28b2ae19ece0d771,51,51),(0x426cd0d2dc2f4151,52,55),(0x3353c479317d0302,53,53),(0x8f10c86bd69bb2bb,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3928 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3928

namespace W113Vega13.C04.N3929
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3929
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3929.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1fc51ea16dcaa9dc491340,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1330132012e022408012c02]⟩,⟨2,0x7a612430a370bd91d4b14,0x1002100111100,[.raw 2 0x1fdf55f 30 0x14360f352332052f552e012b05281621121808160a110a0e018219012c02]⟩,⟨2,0x13642fe8f4f52608bdc72c,0x110201001111,[.raw 2 0x35fdf55 37 0x32363c3505343233282e022b1c21161f021d021602120210120d7d1b0132012e012c022408]⟩,⟨2,0xc0f630c09ac2e677259cc,0x1001010110200,[.raw 2 0x1f775ff 31 0x1320232363c3505343233282e022b1c21161f021d021602120210120d7d1b]⟩,⟨2,0x15f82079c0096f98662f0,0x112011000011,[.raw 2 0x35f5ff5 30 0x12c0214360f352332052f552e012b05281621121808160a110a0e018219]⟩,⟨2,0x6b66c9a491a28512f4d60,0x111021000011,[.raw 2 0x357dff5 12 0x12c0201330132012e022408]⟩,⟨2,0x481ce880fc9240e08ccd4,0x1001011210010,[.raw 2 0x1f75df7 35 0x196307d2f7d2e01fa2d102b0b26028e1932170a1432103c0d05a31701360133012e06]⟩,⟨2,0x24c73aa2360216e21f758,0x200101111000,[.raw 2 0x3fdd57f 6 0x13002013402]⟩,⟨2,0x8187c714516f10d96b00,0x100101211000,[.raw 2 0x37ddd7f 34 0x1300202933603db32029331162b0b2a212903266e1b1e1a05e4166e156e0d12e019]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3929.length) := [(0x310778a10ef3ed5c6b5cd0,12,13),(0xe1bbf2a50f010c065c230,12,18),(0x6d66411a5dc37dff0c8f0,12,33),(0x16930a0572ec8cdde36278,13,13),(0x4290dab771810bca7d7318,13,35),(0x255622e1e303f94a94bec,13,43),(0x12369cb9de13a045cf4010,13,48),(0xa0f2aeeb57d93c72d9b8,13,49),(0x7973777e8ba65bcc45154,13,53),(0x11f608f5df148987365640,13,54),(0xe5d2daa4e8671d9e368,14,43),(0x323d20d9374352070fcb38,14,51),(0x308b0aa5e1bceea30f9a,15,43),(0x3139ad879fb5fd9b223858,15,46),(0x19b5db79cd99763dd724c4,15,47),(0x11c8f08fdd278b00b1932,16,43),(0x8b99000fde0be60a44c,16,47),(0x1244aca8908b43afbeb5a8,16,50),(0x4a1d42ec7b6fa2539d1ecc,16,51),(0xd37f81aa26d583de8ccac,16,54),(0x78a42cfed2ec3db587500,17,54),(0x22328da05c0a171c6da4e0,18,35),(0x265bc60847c145eb8de2,19,43),(0x4def857aeb94127eb3b98,19,46),(0x1b93627942fb7a2b8e260,20,50),(0xee1c0667acedadb02b54,22,50),(0x5b24d39582668e6ed8f80,23,35),(0x13ae9e25b70606cfb1f440,23,36),(0x1f4e954a45fd41618b6d10,23,45),(0xb801dfde4ed28a08091c4,23,46),(0x6e07ed48fcd995dd308b8,24,24),(0xa348ccc2b90bb04e0b6e38,24,36),(0x1a0bf02eb71d2d9bd61d2,24,43),(0x4c88decaeafb478d7f7e4,24,46),(0x20de15fc261df50ddbf1d0,24,50),(0x106fe1777ef48762dfed74,24,53),(0x1630860ab2f96bbe3fa75c,24,54),(0x11f27835993ef232c9652c,25,47),(0x41da044829a0ee15eee4,25,49),(0x951108dac805c08433378,25,53),(0x12541b76ad4a8823459e80,26,35),(0x4817462df1fa1840210364,26,46),(0xc45c251a16c07dd3e8cf0,26,47),(0x4bb7f81b43d4401e617f0,26,48),(0x5b61a87a8c5b7026bfa28,26,54),(0xd622ed4afe09c64038f78,27,35),(0x93f34d1978ec2f8309dfc,27,53),(0xd1be038af1515dd54173c,27,54),(0x47c85138892c39ccfe22c0,29,36),(0x129354c2f725d92d254e6,29,43),(0x8979c2b6651177f63fe38,29,48),(0x6219adfba23370618ef54,29,53),(0xf49ecc9c76d7f59a97924,31,54),(0x50a295667b75e676f33148,32,36),(0x66a1f40c6f42da26395a60,33,35),(0x79bb858f8b2bc7a5901d48,33,36),(0x11300baa026737b3bd7ae,33,43),(0x52863b8dad80498455e66c,33,46),(0xf530bd26c03b76ad5594,33,48),(0x5c9bb2aeb5c9df21ee3e8,33,54),(0x32cc0571b9ccb2987d40,35,38),(0x718978e55635fa9098d08,35,41),(0x6d33bdbe9f1f98fe00d70,35,42),(0x404d130fe5104110d74f0,36,41),(0x61a7e0eed74401a1b2970,36,49),(0x2f047c5525aef11bc1526,38,45),(0xdd5cd4bfb0e01ac893542,38,46),(0x1191e3e2bcf6bacb0c45,39,43),(0xa27b1edaf57d638c9c70,39,50),(0x1264835041d538698746c,39,51),(0x1d439bd74390319413c5a,39,54),(0x183d4d83daa95713d9a1,41,43),(0x39b8d2711a39914c0dd6,41,46),(0x15fe8c491986f5fe3d6b6,41,47),(0x1586768996fb75b5aca9a,41,48),(0x37c40256d2052c11b3132,41,53),(0x217e923cc3fc74ce261f,43,43),(0x1f872c91338e96ad64c7,43,49),(0x552d7a11a4fc9fe068cec,43,53),(0xffd90ae3248e26a06e690,45,45),(0x4b6420f3fda24a51c53ff0,45,50),(0x1d02c9aacf591f24765cd2,45,53),(0x65321387df9ec529db980,49,49)]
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
theorem conclusion : AffineWireTree.Solves t3929 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3929

namespace W113Vega13.C04.N3930
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3930
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3930.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1938b8b47a958b5a6091ea,0x1002100111000,[.raw 2 0x1fdf57f 23 0x12e02193319321e2c012b02200a1c0c1b021a0c0e5513]⟩,⟨2,0x9453e4ec4ab180053ed9c,0x1002100111001,[.raw 2 0x1fdf57d 13 0x12e020004192c012b01261907]⟩,⟨2,0x77ff4df258236be940348,0x1001200111001,[.raw 2 0x1f7f57d 29 0x12e02000419324b2d032b0129022601c8240a20141f0a1b0a0e019615]⟩,⟨2,0x4ea311427b919fcd537748,0x1001102110000,[.raw 2 0x1f5f5ff 33 0x1e13464324b3101c82e642d022b022a019624141d0a191e125a0e01fa19013302]⟩,⟨2,0x8c154eac17f06bbf26767a,0x1002100111100,[.raw 2 0x1fdf55f 27 0x531552e022b02211020021c161802160412120e3c006417012c02]⟩,⟨2,0xad82bd2875e41c08de7b2,0x1001100211001,[.raw 2 0x1f5fd7d 31 0x12e0200040f34143305320a310a30192d052c012b012a1e230219080f2819]⟩,⟨2,0x54cc5743a3cbaffde9b244,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201320224020306]⟩,⟨2,0xda797b512724137386fe0,0x1111012000010,[.raw 2 0x1577ff7 31 0x12d020c042d34053305320531012b05280820021f08180212080e78003219]⟩,⟨2,0x40f57b3ccda4b0db72d318,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1320224020306012c02]⟩,⟨2,0x1a79da54513921bc3c1ce0,0x1000120111101,[.raw 2 0x1fdf55d 12 0x13202240203020008012d02]⟩,⟨2,0x4edb36eeed17afbfe8b02,0x102111100,[.raw 2 0x3fdf55f 31 0x2d34053305320531012b05280820021f08180212080e14003219012c020c04]⟩,⟨2,0x6ccb2751b1b0e677e19e5e,0x1001020110100,[.raw 2 0x1f7f5df 10 0x13202012c0224020306]⟩,⟨2,0x67255f55472b80050290c,0x102111000,[.raw 2 0x3fdf57f 27 0x13402012a0329012703261e210a1f1e1a0a160a1201880e02d415]⟩,⟨2,0x35a2e46ccbcdf24248db5c,0x102111001,[.raw 2 0x3fdf57d 22 0x134020004192d062b052706263c0e320d320c02ac0f]⟩,⟨2,0x3931caff4e5457314b14f4,0x101211000,[.raw 2 0x3fddd7f 25 0x13402012b012a012901d222141c141a0a100a0f3e0e019b13]⟩,⟨2,0x529595be01cac372f5896,0x1011010200110,[.raw 2 0x1d77fd7 34 0x1e1320196314b2f01af2e03902d092b022a0229641646154610058a170130020004]⟩,⟨2,0x85f4f7d42654f273eb122,0x1011010200111,[.raw 2 0x1d77fd5 36 0x48d32048d3103a92c192b152a1d29281c281b281a05c6162815280f280e12e01b013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3930.length) := [(0x4cedf1c20fd363e83b466,0,38),(0x10beb0df90a232c4400a5cc,12,13),(0x25c940fc379f61297627fac,12,32),(0x9f3f211b926f60a798cbe4,13,13),(0x1043ad4d31e779e0b41ca4,13,22),(0x3101a4a4c35349b93201c8,13,25),(0x109fb3edae5f268210a5290,13,35),(0x9122efd5864a3148065c48,13,46),(0x27215b13bcbf9115abbd26,13,49),(0x769d2a11c1c0e25b500860,14,14),(0x3523ad232821600c3bb990,15,15),(0x83d6bcbb7376821f956bdc,15,22),(0x1e9baa88bb020b88e51468,15,34),(0x3044d2a287b788c817d70,15,43),(0x857139ad6ce7e94b39cb70,15,46),(0x600d8e311b9f9dd37e5a0,16,29),(0xb6dad09904d3cf3d97ac8,16,33),(0xc751f2c155922a9cee292,16,43),(0x234ce86892ac7116c042b6,16,50),(0x8844e0fc1102e272a9e2d8,17,46),(0x1696d9d5d0e7ec6ec4c294,18,32),(0x18b298d5b190b6957cbad08,18,35),(0x2ef1e22d42e4d6050179c,18,43),(0x26538fdab552445dbea400,18,47),(0x5e734edfa005a9a752bf6a,19,46),(0x58ab29aa8d91e262a22bc8,20,34),(0x12182dec38982d456eeabd2,20,52),(0x3d88887583925db107e02,21,43),(0x9ce9e01e5c1f2e6ae3780,22,22),(0x1b7026abd6181001ae4aa4,22,24),(0x3e4b170b60f501e46eda10,22,26),(0xf2d661b0c8d3a55d88628,22,31),(0x9b2a3d8a4c9f4029d29a,22,43),(0x1e3c35ceff4a2ce6090202,22,49),(0x97e1b9c110804c2cec8a8,23,43),(0x546b8de65dee622957f7b8,23,49),(0x212d72a1b9c1411a2fafe2,23,50),(0x89d1f0e045d13e136f8ea8,23,52),(0x7e9cda9e9ed9d7ca4ce49c,24,34),(0x3d06a10655b96a3e53c63f4,24,36),(0x429a2e267c50b0daf36748,26,36),(0x4d4a882ab0d63133d522e,26,43),(0x313b88fb5b7b36c62271dfe,26,46),(0x6a38ba2147c70fab84baa0,26,52),(0x714c1cea5c1d5f91e96694,27,52),(0x1c918b204b7a2f044bc08a8,28,36),(0xdeb32dd2a13a48c38c0f8,29,34),(0xe96def7de6adbd508bec84,29,35),(0xcc5a9c89ac39958ea43060,29,52),(0x145f3d063e16f63c6244d4,31,31),(0x144a39162d62dcd67967498,31,34),(0x51a0c6c3f5275cea442d8,31,43),(0x7fb3a03d8a6d406ede352,31,50),(0x817a8b1943076c237f920,32,43),(0xe51fca0907ae1d6ebf1534,33,34),(0x1700b9ddc47d29449bb640,33,35),(0x308a2c75432a041fd6aad0c,33,36),(0xe4a4b1f4ef4a6cbba47878,33,46),(0x99c47254832b19da92adde,33,48),(0x36f06abe090b242d687828,33,52),(0x27dde836118f0fec71242c,34,38),(0x6eec5ed3245b62c1d5a788,34,41),(0x17cb25ccd35ff18f34ffa6,36,38),(0x174926d6e570024ec78031,38,46),(0x2cdfbcba43bd639fe53738,38,52),(0x30bc694b6bdf9329ef101,39,52),(0x17b603921329e260255787,41,52),(0x514ab28910066e6e9470,42,43),(0x8dd3aae3eb05d02567c88,42,45),(0x866773a2d10ea5f16fd67,42,50),(0x963af9bc6a400bccdf13,43,43),(0x11623bd46193f116de6379,43,49),(0x94a9ebc9bf149b0a2e6a9f,45,45),(0x6e232dbea3cb6e3c6cc33d,47,47),(0x11f8166cf6a5646977f05a,47,49)]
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
theorem conclusion : AffineWireTree.Solves t3930 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3930

namespace W113Vega13.C04.N3932
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3932
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3932.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1ebb1f043773a58997be,0x21011000011,[.raw 2 0x3f75ff5 8 0x13402012f020b04]⟩,⟨2,0xfc78a506e35f5aaaf5a,0x11021000011,[.raw 2 0x3d7dff5 12 0x1340201320224020b020308]⟩,⟨2,0xfd16ead8621476e0159,0x111021000010,[.raw 2 0x357dff7 12 0x12d02013202240203020008]⟩,⟨2,0x6e422ee9f68dc8c5e9d,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201320224020306]⟩,⟨2,0x1e72261e1182a14ed7b1,0x1001200110000,[.raw 2 0x1f7f5ff 25 0x13302012a0329012703261e2101921f1e1a0a160a1202d413]⟩,⟨2,0x38de9889e5fac132e3e,0x1001200111000,[.raw 2 0x1f7f57f 25 0x12e02193219311930192c012b012a32241e1f0a1b0a0d6415]⟩,⟨2,0x5f4fc7a75e3377cf414,0x1002100111100,[.raw 2 0x1fdf55f 27 0x531552e022b02211020021c161802160412120e3c006417012c02]⟩,⟨2,0x2ac671126b15eb3ea8b,0x1001200110001,[.raw 2 0x1f7f5fd 33 0x1330200047d307d2f01962e01fa2d102b0b26028e1f0a1e321732103c0d05a317]⟩,⟨2,0x393d342c67b6b41bc2,0x1002100110101,[.raw 2 0x1fdf5dd 30 0x503305320a31022b0e20021c021b12180412100e01f0005f17012d020304]⟩,⟨2,0xde3ea52943191c7c010,0x1002100111101,[.raw 2 0x1fdf55d 28 0x531552e022b02211020021c161802160412120e0284006417012d02]⟩,⟨2,0x215d8ca089d84a7b6710,0x1011012000011,[.raw 2 0x1d77ff5 30 0x134020c045f326430042b2a20281f021b021a021928120211020f01cd17]⟩,⟨2,0xf64daead4d4214e53d2,0x1000120110100,[.raw 2 0x1fdf5df 10 0x132022404012c020304]⟩,⟨2,0xe7c705285ef69e74876,0x1100100110120,[.raw 2 0x17df5df 25 0x2833052b50242823121308121a0f080d500b69130134020304]⟩,⟨2,0x26e0b866c644374e4630,0x1001020110100,[.raw 2 0x1f7f5df 10 0x13202012c0224020306]⟩,⟨2,0x131345d1a70aff133244,0x100102111100,[.raw 2 0x37df55f 30 0x5f326430042b2a20281f021b021a021928120211020f01cd170134020c04]⟩,⟨2,0x4dbbc9759b0e7409fae,0x1001100210001,[.raw 2 0x1f5fdfd 25 0x133020004192d012b012664230a20141f0a190a1032034b13]⟩,⟨2,0x1943fecd18823cb27712,0x100102111001,[.raw 2 0x37df57d 15 0x1300200041934012b0126320c1909]⟩,⟨2,0x8699bfd4646aa197d2c,0x100101211000,[.raw 2 0x37ddd7f 36 0x13002048d32048d3103a92c192b152a1d29281c281b281a05c6162815280f280e12e01b]⟩,⟨2,0x27506c6d68475178fd5,0x100201111000,[.raw 2 0x37fd57f 31 0x130022d34463305312d2e022b1e1f021d04180616120f160e040d5a00411b]⟩,⟨2,0x86f7ef08a2d00b54da9,0x100201111001,[.raw 2 0x37fd57d 33 0x1300200047834018733052f732e052b361f021d04180614300f340e040d018c19]⟩,⟨2,0x1516c93d94b88d69ea8,0x110121000011,[.raw 2 0x35ddff5 10 0x12c0224040132020304]⟩,⟨2,0x368062c00700551550a,0x110121001011,[.raw 2 0x35ddf75 10 0x12c0224020306013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3932.length) := [(0x155c77c6d2b86fdaca82,0,38),(0x3aee4d3c97196fbc250,0,41),(0x38a60699e7c7da1eefac,13,13),(0x1516649d87a7c99cafd8,13,25),(0x936cf2fcd8ef765a60ac,13,35),(0x5d0df26088fcd6814a56,13,46),(0xc1c63baefe0ae3742c0,14,14),(0x32f5a7300fa0edf183b0,15,16),(0x43b52dce1f6f1510f48,15,26),(0x12818efeac862a4d8d538,15,36),(0x156c1abc6bd22ffa8820,15,46),(0x2f04f5e687034b094b02,15,52),(0x1547ac0d856d5c7089a,16,43),(0x41e6f76e885b1878d0fe,16,48),(0xfac4957a0e25cd3824,17,43),(0x193d3c39fedfdd2978e4,18,18),(0x40b7ef4609d8d6913c,18,43),(0x6bc4bbc7f7a847b3470,19,43),(0xc2e5477cbc8aefce092,20,48),(0x5cb5c868aa8291dd69f2,22,48),(0x18dfd708dbbc473958b6,22,52),(0x2f6f0fef20276fa22e8,23,34),(0x5fbe389b68c607ab8f6,23,43),(0x46bc6103408781ebaaf4,23,51),(0xab62f354e8549193074,24,31),(0xe5838fc1b4f6951a0f08,24,34),(0x3c85a6f4b092c7b0c54e,24,46),(0x1d5291e247e3a97b5468,24,52),(0x82cccf1886918be0cb96,25,46),(0x2323db0149f9b7ac8e10,25,49),(0x12e047b0ba8cd00cf05dc,26,34),(0x333827111ca0d2f1d5c8,26,36),(0x4948200a86cb18472a0e,26,46),(0x102c7c7a24c392950a10c,28,36),(0xdb7dfc3e6d8694ee658e,28,48),(0x8bac0b38b445a3eae0c,29,36),(0x8a00e23ea7b33f6fc872,29,48),(0x17d76037b2c6eb8c2760,29,50),(0x2cb548dc44d0437f0cd8,30,52),(0x3233cc6f7b3af9f3d080,31,34),(0x2836aa9426d76543b1a,31,43),(0x186e9a3f54bf8fba32d2,31,50),(0x1094b6f0f221ccce41e0,31,52),(0x8db51350a58ee1593d70,32,35),(0x792d7a333fa1778d11f0,32,36),(0x777d396ccf95b310762,32,43),(0x662f8f0c4524cfd03094,33,34),(0x21a19ef868d2fc701d1c,33,35),(0x67e9f52b0af5bea49684,33,36),(0x527fa60bcc57aa2056a,33,46),(0x7f7682daae5ef6273d8,34,41),(0x103a10761d90a7c54d4c2,35,47),(0xcb0d16b7416b6df1548,36,41),(0x1123786e85ff91aaca58,36,43),(0x6c2ee1332a873de4559,38,46),(0xf46e4164d5443c74428,38,48),(0x1186f4dd26d120e06a32,38,51),(0x751d1828c1e7f8df38,39,43),(0x374d218daf1eb332695,39,48),(0x97dc5c373c38323331b,41,51),(0x7c5f47c746555712925,41,52),(0x45f4032b3278b01cb,42,43),(0x18f14bd6b28da9e1206,42,48),(0xd09fe51fc6044a1092f,42,52),(0x52c3cae287838d517,43,43),(0x4527a23e718c1e36966,43,48),(0xca63a94ffd5485c7fed,43,51),(0x10d0023bf7a2d84be2c7,47,47),(0x50ac64efcdf1fed23d1c,47,49),(0x31f7ace2b24cc0efa5b5,49,49)]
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
theorem conclusion : AffineWireTree.Solves t3932 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3932

namespace W113Vega13.C04.N3936
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3936
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3936.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,97262,0x100100211100,[.raw 2 0x37dfd5f 16 0x1370201360133012c0224022302060c]⟩,⟨2,91458,0x200100111100,[.raw 2 0x3fdf55f 8 0x13702012c020c04]⟩,⟨2,29117,0x1000120110100,[.raw 2 0x1fdf5df 12 0x13202240401360130012c06]⟩,⟨2,0x56e7c,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13601320130022408012c02]⟩,⟨2,21855,0x1001201110001,[.raw 2 0x1f7d5fd 16 0x133020602000601370136012d022408]⟩,⟨2,4450,0x1001200111000,[.raw 2 0x1f7f57f 25 0x12e02193219311930192c012b012a32241e1f0a1b0a0d6415]⟩,⟨2,0x1bb9d,0x1021010001111,[.raw 2 0x1f77f55 10 0x1360201310130012d06]⟩,⟨2,5029,0x1011020001111,[.raw 2 0x1d7ff55 12 0x1360201320130012c022408]⟩,⟨2,2461,0x1011010200110,[.raw 2 0x1d77fd7 26 0x1963301962d072b0129012646163c153c0f02c5110130020004]⟩,⟨2,25096,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13602013002]⟩,⟨2,21378,0x1011010001121,[.raw 2 0x1d77f5d 11 0x136021930012b01291907]⟩,⟨2,8721,0x110211000111,[.raw 2 0x35f5fd5 25 0x193219311930192c012b012a32241e1f0a1b0a0d6415012e02]⟩,⟨2,0x1c188,0x110211001111,[.raw 2 0x35f5f55 25 0x12a0329012703261e2101921f1e1a0a160a1202d413013302]⟩,⟨2,52208,0x112011000111,[.raw 2 0x35f5fd5 23 0x19321e2c012b02200a1f0a1c021b021a0c0e3c13012e02]⟩,⟨2,7414,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013601320130022408]⟩,⟨2,48944,0x100101211000,[.raw 2 0x37ddd7f 33 0x1300269326931552c052b052a0529081c081b081a018e160815080f080d03e01b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3936.length) := [(63455,0,0),(13391,0,1),(13473,0,2),(13217,0,3),(12955,0,4),(12994,0,5),(12995,0,6),(13082,0,7),(12953,0,8),(13036,0,9),(13058,0,10),(12973,0,11),(13045,0,12),(0x49689,0,13),(0x5c291,0,25),(0x1d603,0,33),(6678,1,1),(12650,1,2),(12276,1,3),(13160,1,4),(13359,1,5),(13472,1,6),(13372,1,7),(13510,1,8),(13532,1,9),(13464,1,10),(13085,1,11),(12905,1,12),(5868,2,2),(12590,2,3),(13688,2,4),(13408,2,5),(13624,2,6),(13476,2,7),(13573,2,8),(13444,2,9),(13514,2,10),(13837,2,11),(13717,2,12),(6790,3,3),(13290,3,4),(13315,3,5),(13284,3,6),(13310,3,7),(13288,3,8),(13262,3,9),(13286,3,10),(13293,3,11),(13315,3,12),(6368,4,4),(13288,4,5),(13063,4,6),(13144,4,7),(13235,4,8),(13213,4,9),(13164,4,10),(12500,4,11),(12442,4,12),(0x89be56,4,35),(0xd275fd,4,36),(6439,5,5),(12937,5,6),(12945,5,7),(12823,5,8),(12811,5,9),(12880,5,10),(13429,5,11),(13576,5,12),(6459,6,6),(12938,6,7),(12900,6,8),(12848,6,9),(12924,6,10),(13133,6,11),(13182,6,12),(6494,7,7),(12917,7,8),(12921,7,9),(12970,7,10),(13211,7,11),(13299,7,12),(0x84564e,7,36),(6399,8,8),(12766,8,9),(12842,8,10),(13392,8,11),(13529,8,12),(6407,9,9),(12827,9,10),(13377,9,11),(13562,9,12),(6469,10,10),(13285,10,11),(13315,10,12),(6097,11,11),(11979,11,12),(5867,12,12),(15522,13,13),(43418,13,33),(0xdb144,13,48),(0x116f76,13,54),(5097,14,43),(0x56fa6,15,35),(1821,15,43),(0x41922,15,54),(17578,16,43),(90634,16,55),(4256,17,43),(5381,19,51),(2835,20,43),(0x6add5,21,35),(14794,21,43),(94477,22,22),(0x74871,22,31),(0x7d280,23,35),(0x237e2,23,46),(0x4ef9c,23,54),(0x53b86,24,36),(0x7ab22,24,46),(27751,24,54),(71823,24,55),(0xd0bb8,26,46),(7711,26,49),(0x50e2b,26,51),(4865,27,43),(0x943f6,28,35),(0x51d47,29,36),(19105,29,48),(0x22428,31,31),(0x7ed40,31,55),(59007,32,35),(0x12fdab,32,36),(0x3c518,32,46),(0x49e87,32,54),(469,33,43),(0x3d975,33,51),(0x5a2b8,34,40),(0x68960,34,49),(82593,35,37),(0x2fb58,35,49),(0xdd460,35,50),(0x3dd46c,36,40),(40955,36,43),(0x1c001d,36,47),(0xfb8e9,36,49),(0x1b96b4,36,50),(530,37,43),(18798,38,55),(21752,39,55),(0x10a023,40,45),(0x3bbc1,40,46),(0xcf2d1,40,51),(635,41,43),(0xd226c,45,47),(0x11003f,45,50),(0xf6a49,46,49),(0x8b135,46,50),(0x155139,46,53),(0xbb42c,48,53),(53780,49,55),(0x15c151,50,54),(13823,52,55),(0xc55bc,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68315,![0,2,-2,0,4,-1,-2,2,-1,-1,1,-1,-2]),(978,![0,12,-6,0,18,-16,-6,-8,-16,-16,-11,31,40])]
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
theorem conclusion : AffineWireTree.Solves t3936 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3936

namespace W113Vega13.C04.N3937
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3937
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3937.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,16028,0x2100100111100,[.raw 2 0x37df55f 6 0x13402013702]⟩,⟨2,36135,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,12618,0x1002100110100,[.raw 2 0x1fdf5df 31 0x503305320a31022b0e20021c021b12180412100e32005f1701360130012c06]⟩,⟨2,37336,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013601320130022408]⟩,⟨2,0x1c0f7,0x1000120110100,[.raw 2 0x1fdf5df 12 0x13202240401360130012c06]⟩,⟨2,0x28e45,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13601320130022408012c02]⟩,⟨2,76740,0x1021011000011,[.raw 2 0x1f75ff5 8 0x137020135022204]⟩,⟨2,17092,0x100102111100,[.raw 2 0x37df55f 28 0x5f326430042b2a20281f021b021a021928120211020f01cd17013702]⟩,⟨2,12134,0x1021010001111,[.raw 2 0x1f77f55 10 0x1360201310130012d06]⟩,⟨2,4733,0x1012010001111,[.raw 2 0x1df7f55 34 0x1360202933301af3202c530192d01fa2c062b012a32200a1d0a1c3c1b3c1203db19]⟩,⟨2,2439,0x1011010200110,[.raw 2 0x1d77fd7 26 0x1963301962d072b0129012646163c153c0f02c5110130020004]⟩,⟨2,0x18b54,0x1011010200111,[.raw 2 0x1d77fd5 33 0x69326931552c052b052a0529081c081b081a018e160815080f080d03e01b013002]⟩,⟨2,0x1feca,0x120100111100,[.raw 2 0x37df55f 8 0x135022204013702]⟩,⟨2,23215,0x1011010001121,[.raw 2 0x1d77f5d 11 0x136021930012b01291907]⟩,⟨2,7460,0x1002100111000,[.raw 2 0x1fdf57f 23 0x12e0219321e2c012b02200a1f0a1c021b021a0c0e3c13]⟩,⟨2,14584,0x1001200110000,[.raw 2 0x1f7f5ff 25 0x13302012a0329012703261e2101921f1e1a0a160a1202d413]⟩,⟨2,0x1b447,0x110211000111,[.raw 2 0x35f5fd5 25 0x193219311930192c012b012a32241e1f0a1b0a0d6415012e02]⟩,⟨2,45344,0x112011000111,[.raw 2 0x35f5fd5 23 0x19321e2c012b02200a1f0a1c021b021a0c0e3c13012e02]⟩,⟨2,375,0x110211001111,[.raw 2 0x35f5f55 25 0x12a0329012703261e2101921f1e1a0a160a1202d413013302]⟩,⟨2,31827,0x100102111000,[.raw 2 0x37df57f 32 0x1300264372336373514321431032b0528021f061b021814171615200e01d21b]⟩,⟨2,35859,0x100101211000,[.raw 2 0x37ddd7f 33 0x1300269326931552c052b052a0529081c081b081a018e160815080f080d03e01b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3937.length) := [(1303,0,0),(2504,0,1),(2484,0,2),(2452,0,3),(2427,0,4),(2563,0,5),(2548,0,6),(2632,0,7),(2532,0,8),(2557,0,9),(2612,0,10),(2603,0,11),(0x660ed6,0,12),(0x3d07c,0,13),(0x4a9dd4,0,44),(0x2c657,0,45),(0x14be35,0,55),(1001,1,1),(2360,1,2),(2998,1,3),(2561,1,4),(2590,1,5),(2584,1,6),(2324,1,7),(2511,1,8),(2721,1,9),(2032,1,10),(2669,1,11),(2800,1,12),(1035,2,2),(2946,2,3),(3513,2,4),(2535,2,5),(2380,2,6),(2362,2,7),(2470,2,8),(2493,2,9),(2746,2,10),(2211,2,11),(2272,2,12),(1145,3,3),(2327,3,4),(2443,3,5),(2471,3,6),(2446,3,7),(2479,3,8),(2423,3,9),(2413,3,10),(2484,3,11),(2446,3,12),(0x5996d,3,26),(0xfa057,3,49),(0xd1b3d,3,50),(425,4,4),(2510,4,5),(2772,4,6),(2273,4,7),(2560,4,8),(2720,4,9),(1557,4,10),(3137,4,11),(3058,4,12),(0x5cc153,4,36),(1297,5,5),(2584,5,6),(2620,5,7),(2651,5,8),(2545,5,9),(2866,5,10),(2276,5,11),(2233,5,12),(1253,6,6),(2646,6,7),(2574,6,8),(2464,6,9),(2881,6,10),(2354,6,11),(2349,6,12),(1236,7,7),(2601,7,8),(2633,7,9),(2692,7,10),(2747,7,11),(2754,7,12),(0x49721e,7,34),(0x3777c7,7,36),(1347,8,8),(2529,8,9),(2838,8,10),(2295,8,11),(2250,8,12),(1224,9,9),(2907,9,10),(2313,9,11),(2290,9,12),(1205,10,10),(2385,10,11),(2400,10,12),(1590,11,11),(3118,11,12),(1531,12,12),(0x85197,13,35),(76841,13,54),(32186,14,35),(0x1c7fb,14,46),(0x29fb0,14,54),(11376,15,43),(51389,15,54),(0x1f20d,16,35),(419,16,43),(0x26520,16,54),(0x6feb6,17,48),(0x191eb,18,35),(0x1a152,18,46),(15414,19,43),(7760,20,43),(0x1d88f,22,31),(0x88017,22,35),(4562,22,43),(0x5a2bf,23,46),(0x4d694,23,51),(6734,24,43),(31252,25,54),(0x5be61,26,34),(0x2904e,26,46),(73987,26,54),(5323,27,43),(55132,27,51),(13659,28,35),(3453,28,43),(0x296b8,28,48),(0x32186,31,31),(0x2d7ca,31,34),(226,32,43),(36790,32,48),(0x6ec6a,33,35),(0xbbf05,33,36),(0x7062e,33,46),(0x3bdb7,33,48),(0x33ccc2,34,34),(0x795264,34,36),(0x2710e7,34,40),(0xeb532,34,49),(0x1f8265,34,50),(0x2c22da,34,53),(0x1f58a8,36,40),(15408,36,43),(0x1b1cdd,36,49),(0x26eb5c,36,50),(0x1d6605,36,53),(2066,42,43),(9677,43,49),(41358,45,49),(59247,45,50),(0xd7348,46,50),(0x1d3eb,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(736,![0,12,-10,0,40,-4,-9,18,-4,-9,11,-18,-18]),(856,![1,16,-9,0,25,-19,-13,-4,-19,-13,-16,40,40]),(22323,![0,2,-2,0,4,-1,-1,-1,-1,-1,2,0,0]),(124,![0,20,-16,0,40,-11,-13,-9,-11,-13,22,5,5])]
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
theorem conclusion : AffineWireTree.Solves t3937 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3937

namespace W113Vega13.C04.N3939
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3939
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3939.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2b68e97c751ed4a3b649342,0x200100111100,[.raw 2 0x3fdf55f 35 0x18c37143537321431032b05280820161f061c081808160e12120e01871b012c020c04]⟩,⟨2,0x2f7cb0f3d77472bd32ad30,0x1001200110001,[.raw 2 0x1f7f5fd 32 0x13302000402933502932d0b2b01270a21781f0a1e0a186e176e100a0d04d817]⟩,⟨2,0x18600155bdf475c4acfd4e0,0x1002100110000,[.raw 2 0x1fdf5ff 21 0x1330205370535052d0528021f021a0216040e0a11]⟩,⟨2,0x261bbb087febdee7a72a2e,0x1002100110001,[.raw 2 0x1fdf5fd 29 0x133020004193719354b2d022b192802260a1f0a1a0a16140e64036417]⟩,⟨2,0x8dc63895561c7d3dd71c58,0x1002100111000,[.raw 2 0x1fdf57f 23 0x12e0219321e2c012b02200a1f0a1c021b021a0c0e3c13]⟩,⟨2,0x1d9208204d4c6a86304f0be,0x110101021100,[.raw 2 0x35ddf5f 37 0x1350202ac3702ac3301963202ac2c062b012904d82401821a78197816780d02ac00068719]⟩,⟨2,0x4220b85e386840b9b71358,0x110101021101,[.raw 2 0x35ddf5d 31 0x1350200042d370a331e32232e2d2d022b4624161904181216040f120d5f19]⟩,⟨2,0x6122fca6a24304d2174790,0x1001100210000,[.raw 2 0x1f5fdff 28 0x13302032904c423282001921f141e281a14161412140e0a0d02ed15]⟩,⟨2,0x3463f7d811f95332dcb3e4,0x110011200111,[.raw 2 0x35f5fd5 43 0x8b33602933208b3310ed32c2b2b302a2c922301d2200a8a1f01d21a02c01902c00f01a00e1fb91b012e02]⟩,⟨2,0x95541f9b09e609fdcc3486,0x110211000111,[.raw 2 0x35f5fd5 32 0x19636019632019631192c062b062a0529322402a21f3c1b3c0d05ee17012e02]⟩,⟨2,0x446dfb50c7cf1841203fde,0x1000120110100,[.raw 2 0x1fdf5df 10 0x132022404012c020304]⟩,⟨2,0x251d7e94bebf0b962b6c02,0x1101211001,[.raw 2 0x3f5dd7d 37 0x128020191373732373101912d042b02a22401dc2324160c10120f3e0e040d01b40c01dc1b]⟩,⟨2,0x1471887774d0ad195859a76,0x100101210000,[.raw 2 0x37dddff 25 0x13602012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x53f87b10cfc27a482aa972,0x100101210001,[.raw 2 0x37dddfd 32 0x13602000401962f192e01af2d022b05270226321a0a195a160a10320302f717]⟩,⟨2,0x62d00374c1b7e683e125c4,0x1001020110100,[.raw 2 0x1f7f5df 10 0x13202012c0224020306]⟩,⟨2,0x66fa2bbb6c5862f2d7c87a,0x1001000110120,[.raw 2 0x1f7f5df 31 0x55330532052e052b3c230c200a1a0c1602120a11180d7817012c0224020306]⟩,⟨2,0x3514c9738e04aac7eef530,0x210101011100,[.raw 2 0x3dddd5f 17 0x135020a370533021f02190216040e050d]⟩,⟨2,0x4afc2981ebfa1690d38c16,0x100200111000,[.raw 2 0x37ff57f 27 0x1370214330a310f2f0f2d012b0c1f041d0e17021602140e0e2317]⟩,⟨2,0x906c9ce4dbeeb07c622372,0x110100210000,[.raw 2 0x35dfdff 25 0x1370131012d061930012b021f02190a170c1602110a0e1e11]⟩,⟨2,0x4f343e0e2be25e8379b732,0x210100111000,[.raw 2 0x3ddf57f 25 0x137012f012c061937012b021f0219021808170212160e1e11]⟩,⟨2,0x1be11b138f6db865b327e8,0x1110010200110,[.raw 2 0x15f7fd7 37 0x191373732373101912d042b02a22401dc2324160c10120f3e0e040d01b40c01dc1b012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3939.length) := [(0x34fe150be4e50c682855c20,13,13),(0x85b956dbc14eb32876ff54,13,14),(0x11164cb8558dd6cfb984ea8,13,18),(0x1e9d588057faa1e35ee5a4,13,22),(0xf7570e13709151e805c1a,13,39),(0x799a6f63b5be368e1cd85e,13,46),(0x1c54bff9008e12931a986fc,14,14),(0xe1514548eac87bf8c0e3e0,15,22),(0x16aadd2bd5fb6772f839d50,15,31),(0x175349591040853c27f5c8,16,23),(0x3258347e1390241ea6dbc8,16,26),(0x1ca84a27d29c1913178320,16,43),(0x2d52c2d7533870a7340d8b2,17,55),(0xb3b693276a6e2e816c770,18,43),(0x1e97463059abadab0b92b40,20,22),(0x2a9bf64223dcec0fc09f7c,21,21),(0xf3e3b046625c87053d027e,21,45),(0x1516cc88c03afbb7c93d984,22,24),(0x479272c24dd8bdc95295c4,22,31),(0x263ac2109058d36e8bf2a,22,38),(0x1144488a9bf16fcbc98178,22,43),(0x225861335188eaf3e8fdd30,23,25),(0x4a7d8b81fe1afab41029d8,23,41),(0x176eccf899be270d421bc6e,23,55),(0xaafa535e276c030fc3cf88,24,25),(0xfe8683122233d9b0ea6b2c,24,36),(0x8d656fd22b33d3e93796e,25,39),(0xaf2b6243ecf62a0a9bf80,25,42),(0x492efc1adca121b45d6ae6,25,43),(0x3e5d4ee2269b6781b4d1e8,25,51),(0x291ee1356627696f480972e,26,46),(0x6986f1afde3535def78f15e,26,55),(0xd38e586a63ebdf863b5fd0,27,31),(0x13f677cefe898aee8a53732,27,45),(0x709f0480e31eaea116b278,28,32),(0x20f72c2e41c309c84d6a40,28,47),(0x11e7050c1a6d5a52057ccf2,28,49),(0x175c7b8c9ec0b81906276c,29,31),(0x54a387466ef584633db9c4,29,32),(0x365049ed01bf3a5f804d88,30,31),(0x13f596b18eb7634cd3aec2,31,43),(0xadbee0826499d0a22dd764,32,49),(0x276d77912d33c43241f78b0,33,47),(0x31b81a460ad041b1b3bd274,33,55),(0xad8c27f73ad5b2f684f572,36,38),(0x15c64da007607a6f22fc782,36,41),(0x438b7c621ee20b861b64ae,36,43),(0x3d327a1a49b6c42ab33f6,38,44),(0x1c5b46ccc617c42d38e4f1,38,45),(0x5169114ebfaf40204ac0d8,38,49),(0x76eea81160f5b9897ae384,38,51),(0xd3b947b27e8d8a2f3cbbce,38,55),(0x31ee953cb5722644cab686,39,45),(0x1214e75586ddc463e093eb,39,49),(0x4cd89d0753b585dcb01fb9,39,50),(0x43c521b3c4e3045fb4b245,39,51),(0xe7d7ca6331133221ce5092,39,53),(0x5967d9658d844600e4a15d,40,41),(0x21ec62f4ec202c33546254,40,42),(0x8bc7de355ffa020b8d1fb,41,43),(0x4ea645764059c9cf9c3c34,41,45),(0x17b10bebb9fcc9928a6c59,41,47),(0x127cf6a4a71fbacff05cf05,41,55),(0x494bf74c5fb828e491099,42,43),(0x3eb3df9d9b1090c66dd1f3,42,49),(0xb5e993cbd6cc57a45e9c2,42,51),(0x42d7afcb329193e9d8d97b,42,53),(0x2a98d2daee51f2ce285e8e,42,55),(0xfdededbbd5aea1fdc23df,43,51),(0x8690f6419962bbdc778402,43,55)]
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
theorem conclusion : AffineWireTree.Solves t3939 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3939

namespace W113Vega13.C04.N3941
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3941
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3941.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1ff97cbd6efdb75740,0x1002100111000,[.raw 2 0x1fdf57f 23 0x12e0219321e2c012b02200a1f0a1c021b021a0c0e3c13]⟩,⟨2,0x6cca9d9710eefa600c,0x1001200110000,[.raw 2 0x1f7f5ff 25 0x13302012a0329012703261e2101921f1e1a0a160a1202d413]⟩,⟨2,0x2a388a0f5be9c57f4c,0x1001200110001,[.raw 2 0x1f7f5fd 32 0x13302000402933502932d0b2b01270a21781f0a1e0a186e176e100a0d04d817]⟩,⟨2,0x2e500bab398eb7279c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0x1b3b6f42c464d8d55c,0x1002100110100,[.raw 2 0x1fdf5df 29 0x503305320a31022b0e20021c021b12180412100e32005f17012c020304]⟩,⟨2,0x10ec135bc6adc70724,0x1001100120001,[.raw 2 0x1f5f7fd 25 0x1330200040f380a350a320f30012b0a230a1f080d28031913]⟩,⟨2,0x19e45ed6910735f6f8,0x1000120110100,[.raw 2 0x1fdf5df 10 0x132022404012c020304]⟩,⟨2,0x22cdddfba52979ffc,0x100102110000,[.raw 2 0x37df5ff 8 0x136020137020304]⟩,⟨2,0x6f5a499dbf46615c4,0x100101210001,[.raw 2 0x37dddfd 24 0x13602000419387d2f7d2d012b0627321a3c16320302ac11]⟩,⟨2,0x63e9ef79f53355c64,0x110011020110,[.raw 2 0x35f5fd7 25 0xf3805360a350a320a30012b0a230a1f080d1913012e020004]⟩,⟨2,0x2dca0b356f0ee201c,0x112011000111,[.raw 2 0x35f5fd5 23 0x19321e2c012b02200a1f0a1c021b021a0c0e3c13012e02]⟩,⟨2,0x10272ff23067eee60c,0x110211001110,[.raw 2 0x35f5f57 32 0x2933502932d0b2b01270a21781f0a1e0a186e176e100a0d04d8170133020004]⟩,⟨2,0x954684ddb2a91580c,0x110211001111,[.raw 2 0x35f5f55 25 0x12a0329012703261e2101921f1e1a0a160a1202d413013302]⟩,⟨2,0x3a1e626bcbb6613d4,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0x50de7383e773a8738,0x111021001011,[.raw 2 0x357df75 10 0x12c0203040132022404]⟩,⟨2,0x181b8a2089817aae84,0x1011010200110,[.raw 2 0x1d77fd7 23 0x2ac38112b062a0529062705266e1604bf0f0130020004]⟩,⟨2,0xac32ff842ea01a1d0,0x1011210000110,[.raw 2 0x1d77fd7 31 0x7838018733052f732e052b661f021d04180614340e040d018c170130020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3941.length) := [(0x2e804d95268fd747a8,0,16),(0x52a992683dc815fc0,0,39),(0x65ca071858896a8368,0,41),(0x11449a2f2d25649c24,0,42),(0x1350fb9666793d0cc98,3,26),(0x1420a421f8920fad4c8,3,30),(0x1551f24eb9f68ef208,3,41),(0x5cad23e0619e525b5a8,12,12),(0x67c0c1f92c26e93640,12,13),(0x10cff1bdfd2cba35650,12,52),(0x12704942a71b6ea638,13,13),(0x9d3ec42b2599c78b4,13,53),(0xa6270fd75e505d3528,13,56),(0x195dfc61ad92a656a98,14,35),(0x31f99d89e3fb5069a,15,43),(0xf734b0e2c3716bedc,15,48),(0x3b1a7955f159867594,15,56),(0x53c8fa11b3f72492c,16,43),(0x4fa8b634f4ea9f2a64,16,48),(0x7578c489aa98869b4,16,56),(0x65b589b42baaf9a5e,20,43),(0x44629646bea8796e78,20,48),(0xfe44f84cea70457e1c,20,56),(0x561e48ab3b3244266,21,43),(0x13abfd97ef5f56aec0,21,46),(0x3c3cc673783e922188,23,35),(0xd35d49645dd6bcd0,23,43),(0xc42f49b4992b9f6d0,23,46),(0xad6c7e16f304f37f4,23,48),(0x56653d9e424d43eb7c,23,54),(0x631e823d4cd95453b4,23,56),(0xa7d41cdb6c4197e830,24,34),(0x12bc870912fa1713438,24,36),(0x2c3e84106a1c920a74,24,51),(0x48f2d7cc2954675720,26,36),(0xe914053759be37328,26,46),(0x205108afd720e12dfc,26,48),(0x6360e70c1df8450c68,27,51),(0x118cbda4057912ea48,28,36),(0x6bbc1eea91351f8c20,29,54),(0x21ea9812f2c9d4b34,30,43),(0x155ed6bb24553d97d8,30,48),(0x5371fd413ffcc7442c,30,56),(0x1815aebf1cf14f8c2f0,31,31),(0x857291b8dbfea42690,31,34),(0x10efbfa414f4e34168,31,43),(0x1a2b4f4d50f9c8d6f34,31,54),(0x2cf2fa064f325affb44,31,56),(0x1a664b7e9bec3d2be20,32,36),(0x8170cef7948d65176c,33,48),(0x5514554bbbc70714fc,33,56),(0x1179f310ea496f57940,34,53),(0x2aa7bff12e354092a0,35,38),(0x153aea484126981fa90,35,47),(0x1ae37212f513362cd14,35,52),(0xcc9267843d3dfd5550,36,40),(0x44a8f9541b069d966,36,43),(0xb1875f4ebd039c38,38,43),(0x198f538b4236d94b80,38,51),(0x557931488cc2f74e4,38,54),(0x80c591b400efa04a2,39,48),(0xa4fd7fd2a29742fe8,39,54),(0x77df3df45b04a4a86,39,56),(0x3302b868fa34fe913,41,43),(0x256eacb33770879e20,41,48),(0x2d4407db79c66985b8,41,56),(0x131cf57c51d01a3e,42,43),(0x4b48786d97665f074,42,51),(0xcbba0b61ef27448b,43,43),(0xa8fe5286025deb5c,43,49),(0xa6f62528c303a40c52,45,45),(0x4c5f2cf57932049196,49,52),(0x665a16a842b816bfa,50,52)]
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
theorem conclusion : AffineWireTree.Solves t3941 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3941

namespace W113Vega13.C04.N3942
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3942
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3942.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1eeb8,0x1001010110200,[.raw 2 0x1f775ff 8 0x132020138020a04]⟩,⟨2,34241,0x1001010110201,[.raw 2 0x1f775fd 12 0x1320200040138012f012d06]⟩,⟨2,40763,0x1001010111200,[.raw 2 0x1f7757f 12 0x13202030401380131012d06]⟩,⟨2,0x3503d,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,37885,0x1000120110100,[.raw 2 0x1fdf5df 10 0x132022404012c020304]⟩,⟨2,83093,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1320224020306012c02]⟩,⟨2,87639,0x110201000111,[.raw 2 0x35fdfd5 12 0x1380131012d06012e020704]⟩,⟨2,72012,0x110201001110,[.raw 2 0x35fdf57 14 0x138012f012d0601330207020006]⟩,⟨2,8738,0x1001210110000,[.raw 2 0x1f775ff 10 0x1330207040138020a04]⟩,⟨2,5890,0x1001210110001,[.raw 2 0x1f775fd 14 0x13302070200060138012f012d06]⟩,⟨2,3013,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013602]⟩,⟨2,0x22c92,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201320224020306]⟩,⟨2,0x2249f,0x100101210000,[.raw 2 0x37dddff 25 0x13602012a0329012703261e210a1f1e1a0192160a1202d413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3942.length) := [(0x1cf5b4,0,0),(49539,0,1),(49669,0,2),(49294,0,3),(48752,0,4),(49338,0,5),(49049,0,6),(48772,0,7),(49300,0,8),(49269,0,9),(48923,0,10),(49450,0,11),(49134,0,12),(0xc1c4a,0,23),(20043,0,43),(0x1c6a61,0,48),(0x1bb76c,0,49),(24057,1,1),(49068,1,2),(49211,1,3),(49623,1,4),(49144,1,5),(49935,1,6),(50169,1,7),(49236,1,8),(49123,1,9),(49328,1,10),(49367,1,11),(49863,1,12),(24206,2,2),(49215,2,3),(50053,2,4),(49137,2,5),(49481,2,6),(49693,2,7),(49277,2,8),(49158,2,9),(49835,2,10),(48980,2,11),(49135,2,12),(0x2d295,2,46),(24636,3,3),(49240,3,4),(49263,3,5),(49221,3,6),(49274,3,7),(49266,3,8),(49287,3,9),(49254,3,10),(49243,3,11),(49286,3,12),(1092,3,49),(24198,4,4),(49398,4,5),(48841,4,6),(48670,4,7),(49354,4,8),(49379,4,9),(48643,4,10),(49442,4,11),(49002,4,12),(0x15a52f,4,46),(24601,5,5),(49359,5,6),(49277,5,7),(49178,5,8),(49192,5,9),(49313,5,10),(49312,5,11),(49535,5,12),(24405,6,6),(48749,6,7),(49294,6,8),(49399,6,9),(49125,6,10),(49162,6,11),(48671,6,12),(24102,7,7),(49254,7,8),(49268,7,9),(48881,7,10),(49478,7,11),(48932,7,12),(24571,8,8),(49175,8,9),(49269,8,10),(49242,8,11),(49507,8,12),(24590,9,9),(49317,9,10),(49328,9,11),(49519,9,12),(24373,10,10),(49557,10,11),(49397,10,12),(24465,11,11),(48866,11,12),(24001,12,12),(0xea812,12,48),(0x109511,12,53),(0x12e9e1,12,54),(47715,13,25),(0x82eb2,13,35),(25259,13,47),(0xb0d14,17,35),(12779,18,46),(0x9aead,20,36),(46996,20,51),(66217,21,36),(0x32ce4,22,22),(36079,22,43),(0x39409,22,50),(10083,23,34),(0x6138e,23,46),(0x25292,24,34),(0x86401,24,46),(0x41318,25,35),(0x5c512,25,51),(0x3d350,26,36),(0x1a2f9,26,46),(0x2fcad,26,47),(0x3e163,26,51),(0x3bf33,28,36),(46949,28,46),(983,30,36),(2782,31,43),(0x1fb429,32,36),(0x65a12,32,46),(67575,32,51),(0x1bda5,33,35),(0x8a013,34,36),(95301,34,40),(0x38b15,34,48),(0x8b0f3,34,50),(43989,35,41),(0x1c5714,35,47),(0x1059b0,35,48),(0x7a751,35,52),(0x229d70,35,53),(33034,36,38),(7261,36,39),(6015,36,41),(52136,36,43),(0xf3b3c,36,49),(21539,37,43),(0x126916,40,45),(13574,43,44),(19934,43,51),(65218,43,54),(39378,43,56),(0xa0a7f,44,48),(0x176b02,44,54),(0x9b70e,45,50),(0xe606e,45,53),(0xb5499,46,49),(0x29e97,46,50),(0x12d65a,46,54),(0x3bc72,47,52),(0x4f7dc,48,49),(0x2a457,48,56),(0xff334,50,51),(0x17d038,51,53),(0x3d82d,53,56),(0xa3dd0,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(76410,![0,4,-2,0,3,-2,0,-4,-2,-2,1,1,4]),(204,![1,-39,21,0,-28,19,-3,40,19,19,-12,-14,-37]),(391,![9,21,-27,0,17,5,-13,1,5,5,23,-22,-40]),(106,![22,-36,-26,0,34,-6,25,40,-6,-6,21,-7,25])]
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
theorem conclusion : AffineWireTree.Solves t3942 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3942

namespace W113Vega13.C04.N3943
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3943
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3943.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1ffa073db1fc9fbc0,0x1002100111100,[.raw 2 0x1fdf55f 27 0x531552e022b02211020021c161802160412120e3c006417012c02]⟩,⟨2,0x3d00e2acde1ac0970,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0x10cb5e22eeec928f0,0x1001010200111,[.raw 2 0x1f77fd5 31 0x2ac3502ac320c2b072a3c1f0a1a3c163c1202ac0004f1130130012f012c06]⟩,⟨2,0x4648226f034afdfd0,0x1001010200110,[.raw 2 0x1f77fd7 19 0x19351932012b0127320901310130012c020308]⟩,⟨2,0x641e7b7476320fb70,0x1011010200111,[.raw 2 0x1d77fd5 36 0x48d32048d3103a92c192b152a1d29281c281b281a05c6162815280f280e12e01b013002]⟩,⟨2,0x4b73041105d2eb4a0,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201320224020306]⟩,⟨2,0x1a2cde616ceddfa8,0x1000120110100,[.raw 2 0x1fdf5df 10 0x132022404012c020304]⟩,⟨2,0x5c87b3ad27f7cebd0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1320224020306012c02]⟩,⟨2,0x109c4f113f9467558,0x1001020110100,[.raw 2 0x1f7f5df 10 0x13202012c0224020306]⟩,⟨2,0xd670b93a96fc9550,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a022903261e2166200a1e141a0a160a12029813013502]⟩,⟨2,0x1e30d9ddda36a8b8,0x1002100111000,[.raw 2 0x1fdf57f 23 0x12e0219321e2c012b02200a1f0a1c021b021a0c0e3c13]⟩,⟨2,0x4d529be48b77ed0d0,0x1001200110000,[.raw 2 0x1f7f5ff 25 0x13302012a0329012703261e2101921f1e1a0a160a1202d413]⟩,⟨2,0x63ebad910d9f23bf0,0x110101010120,[.raw 2 0x35ddddf 25 0xd2b0129072602ac240a213c203c1d3c0d02c5110135020304]⟩,⟨2,0x2e708e819b597280,0x110211001111,[.raw 2 0x35f5f55 25 0x12a0329012703261e2101921f1e1a0a160a1202d413013302]⟩,⟨2,0x270ef75c32b4b750,0x112011001111,[.raw 2 0x35f5f55 26 0x7d3201962c062b01263c1f3c1c0a1a3c0e04a60302ac13013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3943.length) := [(0x3cdce297c02af5f40,3,13),(0x1125367e67192c8d80,3,18),(0x2202bbb2bb10d05260,3,26),(0x1c90a4bb590571c080,4,50),(0x59f4559236e6bab140,12,12),(0x34b25ae8cdc0229fd0,12,52),(0x5458de462477736a0,13,13),(0x22fa6c53fd4fbe440,13,25),(0x7b39c084bf8e7b28,13,43),(0x89384b02aca4629e8,13,46),(0x15777775b64898ee0,13,48),(0x1d61e42281cf8e40,13,50),(0x29aa813e0c63ffe3a0,14,35),(0xcc66f779ffefa138,14,43),(0x108a4ca7b594dfb960,14,53),(0x4ff99d06570842800,15,36),(0x6bec3f4d6c087810,16,43),(0xa6bc287b304dfeb80,17,48),(0x972ccd2663e61e9f4,18,46),(0x4f7f7cfd273d09d0,21,53),(0x2247a12df3422f620,22,31),(0x73a54467017c14400,22,35),(0xe03398a87cd35730,22,36),(0x13e421473ab849eeb0,22,47),(0xe1f19e2295bf37750,22,53),(0x81eaf95fe0f25340,23,45),(0x470eb0aa2a3eb450,23,53),(0xc713d0f84ca853f4,24,34),(0x3bc4d237814e9fe294,24,36),(0x6cb2bd4838b97168,24,43),(0xc2c099d101c112e10,24,45),(0x501f8c558ae62e78,24,47),(0x2d6a82574641cc1c0,24,48),(0x2fe89c5356c19d45c0,26,36),(0x356a0c9536e9661a,26,46),(0x7bc4be6d1c99cc3e0,26,53),(0x33493ad405d1cf1bd0,29,36),(0x1356edbf481237480,29,48),(0x7d34343d97bc6dc00,31,31),(0xe85176462244b7fcc,31,34),(0xd4b00fe1574711ac,31,36),(0x320c18ec07610d60,31,43),(0x83ee1820d78d37400,31,45),(0x91356c5dc530b3098,31,47),(0x9ccb50986a894ec60,31,49),(0x4564c36a3712730b60,32,36),(0x581924240117b410,33,36),(0x8ece1ac6128e687a2,33,46),(0x32d3441a43831b5f0,33,50),(0xa66c9a821bd1829c0,33,51),(0x32c0a95e61007dcdee,34,50),(0x168712709adeda8b0,35,38),(0x195eb6472fd9d5fab0,35,52),(0x1315ef39cb1e7ce80,36,43),(0x352563df2d89b06388,36,49),(0x4c875f14f59b9b1de6,36,50),(0xbdae2519dc34c128,38,48),(0x2e4ccba931a64e0,39,43),(0x19146204f72db37fc8,40,45),(0x1a569d75bb4403b659,40,46),(0xa1d9b499848937d20,40,51),(0x18e0ca0244945bf498,40,53),(0xe1f651c5be9c87c,43,43),(0x6e50061a622283b4,43,45),(0x24e87213fd838ea2b,43,46),(0x38bc4b89ea53764,43,51),(0xe3c53cfa30970c3c,43,53),(0x2974ca0697404d378,45,45),(0xa8398bb2d69ed48ba,46,46),(0x655f37a72cccc11a,46,48),(0x6b8a4df78472b371a8,46,50),(0x27016eda9fe33a580,47,47),(0x6b786bc1522b33f5c,47,50),(0x370dfe20209ebf2d0,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3943 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3943

namespace W113Vega13.C04.N3947
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3947
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3947.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x55892,0x1200100111100,[.raw 2 0x1fdf55f 21 0x2834012b082008180212020f080e28002d11012c02]⟩,⟨2,12460,0x112011000011,[.raw 2 0x35f5ff5 27 0x12c020531552e022b02211020021c161802160412120e3c006417]⟩,⟨2,0x2254e,0x112011000111,[.raw 2 0x35f5fd5 21 0x372c012b0c20021b021a0a180c0e32003c11012e02]⟩,⟨2,0x28471,0x110211000111,[.raw 2 0x35f5fd5 27 0x19311930192c012b32240c1f0c1b0219020f0a0e28075017012e02]⟩,⟨2,47107,0x110011002111,[.raw 2 0x35f5fd5 6 0x13502012e02]⟩,⟨2,0x1a1b2,0x1001010110120,[.raw 2 0x1f775df 23 0xd2b0129072602ac220a1a3c193c183c0d02c511013202]⟩,⟨2,0x28665,0x1011010200110,[.raw 2 0x1d77fd7 29 0x1963401963102ac2d072b012901263c1846163c1502c5130130020004]⟩,⟨2,12073,0x1011010200111,[.raw 2 0x1d77fd5 30 0x1af3101962d192c012b062a3222321a0a190a1850160a0e02f717013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3947.length) := [(25447,0,0),(50809,0,1),(50957,0,2),(50796,0,3),(50687,0,4),(50975,0,5),(51131,0,6),(50924,0,7),(51064,0,8),(50977,0,9),(50946,0,10),(50995,0,11),(50990,0,12),(0x44b77,0,14),(0x64304,0,25),(0xaf6a48,0,36),(0x259a29,0,45),(0x53947a,0,52),(91917,0,53),(25203,1,1),(50812,1,2),(51348,1,3),(51091,1,4),(50921,1,5),(51102,1,6),(50585,1,7),(50914,1,8),(50928,1,9),(50651,1,10),(50786,1,11),(50905,1,12),(25303,2,2),(51400,2,3),(51644,2,4),(50776,2,5),(50700,2,6),(50939,2,7),(50849,2,8),(50795,2,9),(50764,2,10),(50626,2,11),(50589,2,12),(25308,3,3),(50526,3,4),(50783,3,5),(50928,3,6),(50849,3,7),(51002,3,8),(50883,3,9),(50792,3,10),(50738,3,11),(50895,3,12),(25027,4,4),(50913,4,5),(51208,4,6),(50539,4,7),(51000,4,8),(50997,4,9),(50682,4,10),(50878,4,11),(51139,4,12),(0xcbdb8,4,22),(0x229678,4,36),(0xb8049,4,45),(25438,5,5),(51036,5,6),(51162,5,7),(51211,5,8),(50949,5,9),(51009,5,10),(50829,5,11),(50811,5,12),(25300,6,6),(51091,6,7),(50541,6,8),(50896,6,9),(51217,6,10),(51258,6,11),(51010,6,12),(25350,7,7),(50749,7,8),(51085,7,9),(51014,7,10),(51326,7,11),(51312,7,12),(0x5abc7a,7,45),(0x39529f,7,49),(25073,8,8),(50959,8,9),(51195,8,10),(51649,8,11),(51333,8,12),(25464,9,9),(51028,9,10),(50956,9,11),(50911,9,12),(25509,10,10),(51023,10,11),(51022,10,12),(25298,11,11),(50686,11,12),(25341,12,12),(36551,13,13),(2809,13,25),(19506,13,43),(37806,13,49),(0x18b557,14,35),(23599,14,43),(0x23566,14,46),(0x1f74e,14,49),(0x43f57,14,50),(0x133ce1,14,52),(0xa73b5,14,53),(2346,15,43),(38202,16,43),(0x70683,22,24),(0x788be,22,49),(29804,22,51),(0xf732a,22,53),(0xbea66,23,35),(30233,24,34),(0x71f99,24,35),(0x20d842,24,36),(0x41572,24,45),(17110,24,50),(0x525b2,24,52),(24258,25,26),(0x5536a,25,46),(62713,29,45),(0x53007,31,34),(0x72188,32,35),(0x724a5,32,36),(707,32,42),(6448,32,43),(0x513f8,32,50),(0xb38d8,32,52),(0xeaeac,34,36),(0x2bd62,35,43),(0xe2555,35,46),(0xaf9e5,35,47),(0x27e192,35,49),(0x1a320d,35,51),(0x2ce41a,35,52),(0xc1804,35,53),(33958,36,43),(0xae5b5,36,47),(0x7cfe1,36,49),(0x37866d,36,53),(9422,37,43),(0x3424a,40,45),(1584,42,43),(20689,42,46),(27150,42,47),(54033,43,45),(26065,43,49),(5074,43,50),(17797,43,52),(0x2bf261,44,44),(0x3b98c,44,45),(0x1685e6,44,53),(0x2af9b1,45,47),(0xe7dd8,45,49),(0x530cc,46,51),(0xc228d,46,52),(0xaf160,47,52),(0x126694,49,49),(0x6f8db,49,51),(0x8bac5,49,52),(0xabc96,49,53),(0x1412a5,51,52),(0xaaceb,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(940,![9,22,-18,8,40,-7,-26,23,-6,-9,8,-9,-18]),(0x20155,![0,2,-1,1,1,-2,2,-1,-1,-1,1,-2,4]),(39,![4,1,2,7,4,12,-18,-14,-40,1,7,30,18])]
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
theorem conclusion : AffineWireTree.Solves t3947 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3947

namespace W113Vega13.C04.N3948
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3948
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3948.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x7e54f0830cb679acc1e8c0,0x1002100111100,[.raw 2 0x1fdf55f 27 0x531552e022b02211020021c161802160412120e3c006417012c02]⟩,⟨2,0x4aa9346b12ee9f25ca9758,0x1200100111100,[.raw 2 0x1fdf55f 21 0x2834012b082008180212020f080e28002d11012c02]⟩,⟨2,0x54df5fec2fe1b355673398,0x1001010110120,[.raw 2 0x1f775df 24 0x1963501962c0d2b01290726461a3c193c0f02c511013202]⟩,⟨2,0x52238a5dfcbd0751d2daf0,0x112011000111,[.raw 2 0x35f5fd5 21 0x372c012b0c20021b021a0a180c0e32003c11012e02]⟩,⟨2,0x185bdf78859a9326eedcc0,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x2a3b4036bfbed19b587100,0x112011000011,[.raw 2 0x35f5ff5 27 0x12c020531552e022b02211020021c161802160412120e3c006417]⟩,⟨2,0xb304722f881fd40c277388,0x110201001110,[.raw 2 0x35fdf57 15 0x1932012b0126190701350207020006]⟩,⟨2,0x3067cd5492427b03a3e578,0x1001210110001,[.raw 2 0x1f775fd 15 0x13502070200061932012b01261907]⟩,⟨2,0x7463da0bddba461ae2728,0x1001200111000,[.raw 2 0x1f7f57f 27 0x12e0219311930192c012b32240c1f0c1b0219020f0a0e28075017]⟩,⟨2,0x10d6178dbf984b8c8a21c0,0x1000100111121,[.raw 2 0x1fdf55d 26 0x643441326431082b1c21281a36170e160e130e1001eb15012d02]⟩,⟨2,0xc0eb98c004892de13aac8,0x100101211001,[.raw 2 0x37ddd7d 26 0x13002000401963501962d072b0129012646163c153c0f02c511]⟩,⟨2,0x2348232e8ea2c29ee97f60,0x1011010200110,[.raw 2 0x1d77fd7 26 0x1963501962d072b0129012646163c153c0f02c5110130020004]⟩,⟨2,0x14ab5793080efc3bb39c98,0x1011010200111,[.raw 2 0x1d77fd5 30 0x1af3101962d192c012b062a3222321a0a190a1850160a0e02f717013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3948.length) := [(0x31c8a4c27fffa77f26d9c0,0,42),(0x5e852690a2d2db7fcdeae0,13,13),(0x3b5d7db45005427ddfdf920,13,35),(0xa17a78b05aabd9bdbc11e,13,43),(0x5b3ce2fe1f9c4162b069f8,13,45),(0x9346b90d621a48892f29e0,13,47),(0xe515fbdff12580dfe91378,13,49),(0x15f8e62c27898ab98f7b368,13,50),(0x88bbed2caf19eae006ba38,13,51),(0xb595a305043927e112c9f8,13,53),(0x30fc2b85835296d8e67580,14,14),(0x5a259251394ddd43df6dc0,14,51),(0x17acfa7c816acdab1c55250,14,52),(0x8ec8312317283fe9f5410,15,15),(0x890859e412759ff20c7030,15,22),(0x278fb931a614901642fa10,16,32),(0x56790a15e1578a87a69f20,17,35),(0x82e2de91e2611ff221e158,17,52),(0x19142a30d6581d7f4a34d8,18,48),(0x8c4b457827dd3ad509fb0,18,51),(0x84fd8253e519fb3ff9bf18,18,52),(0x52aaaba22955f903e274f0,19,35),(0x1a7afa0d8e5f6a8f3e814d0,21,35),(0x11dea8118193bd000d071a,21,43),(0x4a8b5f2799221e28b5c30,21,51),(0x359c1001bc3a665655e1f0,22,24),(0x5ab7b08d0bde93e850db90,22,31),(0x855da3220a98b2476bdb0,22,43),(0x33167a6d55105fea0e0c78,22,49),(0x6dc87bd964c71254e269e0,22,51),(0x22a6b6433179747766bbdb8,23,53),(0x5a0f6ee00d60d813022c60,24,24),(0x1b9a6eb618b6bc3c3bc570,24,31),(0x107640be01389ac0ff6d280,24,34),(0x491001b802a38763421230,25,35),(0x6824cb9f99f8b7a8a759c8,25,45),(0x58bf93340edeb8a1369b20,25,53),(0xa443cdf9c7112bb4726c40,26,35),(0x7c218294a52ba8ea2bdd60,26,49),(0xb8d0666ba1101702562518,26,52),(0xeb749c06d58a0a3da23c30,27,45),(0x71f30d80108a44be16f0b8,27,49),(0xfd7ecc1ab310fd6fa93c8,28,49),(0xaffb1c0c9a004aa5640740,29,45),(0x2a90c399d884160e649850,30,32),(0xb4e9ff9a7d742c2d3fd868,30,49),(0x59ff82f4a44c4c4bcfa40,31,31),(0x3e5e2f767cdb2c54d05f0,32,32),(0x1943dc215e82753e2e2bcb0,32,36),(0x155088786e7928d980cf0,32,42),(0xe6e6a5fdead53e13f479e,32,43),(0x3310d77db70134384039f0,32,45),(0xf66664d2f0ffd1d677e3f8,32,50),(0x12d66aa96835ec281ccccb0,32,52),(0x1bb0082dc23d15c00b19398,32,53),(0x7615cdb79ee5cf13b8740,33,49),(0x7e111a6cff34fd8b86e88,33,50),(0x54c141ec8e6fe5e538b540,33,52),(0x78629efe20821de6647958,35,38),(0x55b0c28e46cb88ab4d498,35,39),(0x6d6e8b083be486639154f0,36,38),(0xa5411bd66995fa5b30ac4,38,45),(0x3412f51922988a696ba2c,38,49),(0x1dfd1c20390b1447e4dc6,39,43),(0x32ca74a32d0fa72176d30,39,51),(0x8a7bc1eb775d3ab74f56,41,43),(0x322739afa634874182ccc,41,49),(0x2a1513622fac51c269f8f,43,43),(0x20ce7b4c572cf163ddbfe1,43,45),(0xea9a5ad3e3b37a4d6e7c2,43,47),(0xaa4deeb5f0ad70a43c37a,43,49),(0x250c40c3ff41d1bd39c7d5,43,50),(0x46af746bf66acfab59a4a9,43,52),(0x15563887c455300c46a4fc,43,53),(0x1dddd6adefc21bb04c68070,45,45),(0x1dbc518396fc1b14d7616a4,46,51),(0x16d99d2a71a651ffb80ae7c,50,51),(0x436bfa0fe4f90dadc033dc,51,52),(0x12da593eaac91564feeeef0,51,53)]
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
theorem conclusion : AffineWireTree.Solves t3948 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3948

namespace W113Vega13.C04.N3950
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3950
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3950.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1b7f8,0x1002100111100,[.raw 2 0x1fdf55f 27 0x531552e022b02211020021c161802160412120e3c006417012c02]⟩,⟨2,0x2ce53,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135022404]⟩,⟨2,0x469e1,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012c02]⟩,⟨2,0x235d6,0x110211000111,[.raw 2 0x35f5fd5 27 0x19311930192c012b32240c1f0c1b0219020f0a0e28075017012e02]⟩,⟨2,81702,0x112011000111,[.raw 2 0x35f5fd5 21 0x1935372c012b0c200c1b021a0c0e32005511012e02]⟩,⟨2,78845,0x1011012000111,[.raw 2 0x1d77fd5 8 0x134020c04013002]⟩,⟨2,55233,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13502012c022404]⟩,⟨2,33418,0x1001010110120,[.raw 2 0x1f775df 11 0x1935012b01291907013202]⟩,⟨2,20177,0x100101211000,[.raw 2 0x37ddd7f 33 0x130027d3501af31192d01962c062b062a052932220a190a180182160a0e03f419]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3950.length) := [(17658,0,0),(35089,0,1),(35069,0,2),(35161,0,3),(35131,0,4),(35295,0,5),(35296,0,6),(35309,0,7),(35277,0,8),(35265,0,9),(35320,0,10),(35316,0,11),(35251,0,12),(0x68509,0,13),(50547,0,22),(0x69e45,0,25),(0x12254b,0,34),(0x4d4f0c,0,36),(0x1f20e0,0,44),(0x1222ad,0,45),(0x912b1,0,46),(0x4baa7,0,50),(17191,1,1),(35200,1,2),(35432,1,3),(34837,1,4),(35187,1,5),(35245,1,6),(34694,1,7),(35196,1,8),(35772,1,9),(34746,1,10),(35669,1,11),(35588,1,12),(17272,2,2),(35762,2,3),(36545,2,4),(35009,2,5),(34953,2,6),(35598,2,7),(35067,2,8),(34690,2,9),(35357,2,10),(34418,2,11),(34748,2,12),(17460,3,3),(34265,3,4),(35147,3,5),(35243,3,6),(34846,3,7),(35205,3,8),(35566,3,9),(34995,3,10),(35506,3,11),(35238,3,12),(0x196df3,3,49),(16596,4,4),(35713,4,5),(35292,4,6),(34247,4,7),(35716,4,8),(35639,4,9),(34467,4,10),(36310,4,11),(35401,4,12),(0x1fd4a8,4,36),(17646,5,5),(35186,5,6),(35381,5,7),(35277,5,8),(34727,5,9),(35413,5,10),(35253,5,11),(35288,5,12),(17650,6,6),(35369,6,7),(35182,6,8),(35278,6,9),(35391,6,10),(35152,6,11),(35185,6,12),(17323,7,7),(35361,7,8),(35655,7,9),(34946,7,10),(36201,7,11),(35888,7,12),(17633,8,8),(34699,8,9),(35402,8,10),(35256,8,11),(35262,8,12),(17774,9,9),(35598,9,10),(34635,9,11),(35279,9,12),(17541,10,10),(35825,10,11),(35532,10,12),(0x573dca,10,36),(17018,11,11),(34259,11,12),(0x8cf76,11,35),(0x21b8cc,11,50),(17217,12,12),(0x563a4,12,13),(0x8fcc3,12,49),(0x1a82ab,12,52),(25124,13,22),(13825,13,25),(0xb9141,13,35),(0x2815b,13,46),(0x3261b,13,51),(0x194cdf,14,35),(0x830ae,14,50),(252,15,43),(14373,15,50),(12049,16,43),(0x2bd7d,16,49),(10490,17,43),(0x1d68e,18,46),(0x7e0a7,19,35),(5173,19,43),(0x3d090,19,50),(4207,20,43),(33850,22,22),(0x1ed76,22,34),(52877,22,44),(0x12ed82,22,53),(9903,24,43),(0x2887c,25,46),(0x3d408,25,50),(9510,26,43),(806,27,43),(0x434c1,28,35),(7330,28,43),(5705,30,43),(75264,31,47),(0xfb880,31,50),(0x98b11,32,35),(0x438ce,32,50),(0xb478d,33,35),(0x11ad85,33,36),(0x92750,33,46),(0xaf3473,34,36),(73,34,43),(0x8fc98,34,49),(0x925b1,34,51),(0x52aa5,34,52),(0x2a671e,34,53),(0x1324bf,35,35),(0x4b8fd9,35,44),(0x10a482,35,48),(0x9d0cd,35,49),(0x21c614,35,50),(0xdd106,36,49),(0xd42fd,36,50),(0x346a04,36,52),(0x585fd9,36,53),(18776,37,43),(0xe5a73,40,46),(7751,41,50),(75,42,43),(1604,42,50),(0x1aed1,45,51),(0x2aff15,46,48),(0xc1981,46,49),(0xf49fc,46,51),(0x9dd8c,47,48),(0x2e960,47,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(714,![0,21,-20,13,40,-8,-5,25,-8,-17,16,-35,-19]),(1546,![0,7,3,9,29,-20,-1,-14,-20,-16,3,25,40]),(738,![0,13,-11,13,-15,-21,6,3,-21,40,4,-10,9])]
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
theorem conclusion : AffineWireTree.Solves t3950 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3950

namespace W113Vega13.C04.N3951
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3951
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3951.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xecf20fbe49b60b6c8,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x41b561473a88fcd9b2,0x112011000011,[.raw 2 0x35f5ff5 27 0x12c020531552e022b02211020021c161802160412120e3c006417]⟩,⟨2,0x364f6c39c99d29b908,0x1002100111100,[.raw 2 0x1fdf55f 27 0x531552e022b02211020021c161802160412120e3c006417012c02]⟩,⟨2,0x3af025b4d7948acba6,0x110201000110,[.raw 2 0x35fdfd7 15 0x1935012b01261907012e0207020006]⟩,⟨2,0x1f88fc510982874db8,0x110201000111,[.raw 2 0x35fdfd5 27 0x28350531012b0820021f021b06180212080e1e003215012e020704]⟩,⟨2,0x14b8a8996dbb7ac9f6,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x5ab6ca516685bad7e,0x1001010111120,[.raw 2 0x1f7755f 28 0x7d3302ac307d2e7d2d162b0c2602d41a7814320f780d07cf15013502]⟩,⟨2,0x227980eda6bddc046,0x1001210111001,[.raw 2 0x1f7757d 15 0x12e02070200061935012b01261907]⟩,⟨2,0x13a20a20b7ac35f2e8,0x1001010110120,[.raw 2 0x1f775df 23 0xd2b0129072602ac220a1a3c193c183c0d02c511013202]⟩,⟨2,0xc87fdac1481ead138,0x1011010200111,[.raw 2 0x1d77fd5 30 0x1af3101962d192c012b062a3222321a0a190a1850160a0e02f717013002]⟩,⟨2,0x26d71da3da7d2a924,0x100102111000,[.raw 2 0x37df57f 8 0x130020134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3951.length) := [(0x7bb8d2f1eb191dd3d4,0,14),(0x770dfd1d1f7018c0c,0,39),(0x4fb7990d653e3679e,0,42),(0x98d570186aee1ece68,3,14),(0x9491496b97ac762770,3,51),(0x193adaee8fea49eebc,7,52),(0xff38a86742e1063148,12,14),(0x419587fdff57e4f698,12,18),(0x260f9e53f9656f2602,12,47),(0x2d70a46b411372f4b4,13,13),(0xaa1324b26c209cd58,13,32),(0x171ee29cdb3ea91cc,13,33),(0x202e30c62c2800359dc,13,35),(0x3ae7c4f258828d4be,13,43),(0x44e4976f7b33673bb0,13,47),(0x27cbceec14f38c3582,13,50),(0x8e3f46282aa7478ad4,13,53),(0xb49532fcecd083efdc,14,35),(0x1778af2f69a7ad652,14,43),(0x803a123bd14815f168,14,46),(0x3dd30910c7ece1518e,14,47),(0x8ecfbb4ad0c61934e8,14,48),(0xd24246353df2ef1922,14,50),(0x1a45ce1cb2930a7f54,15,15),(0x38f3b475e0e90458b4,15,50),(0x5195e7c1b321add030,16,35),(0x3eae2c82e8714b230,16,43),(0x1ffe6af067e96f0dc2,16,49),(0x3d6747c06eda24e0,17,43),(0xc2a0a5112dcfb43db0,18,35),(0x8656509fec8fe09d8,18,43),(0x1d1aa480fcc4e1132e,18,48),(0x25476186b91e8029ac,22,31),(0x45f557c903fb061714,22,35),(0xd288abd7fb8eac64a8,22,36),(0x1dde466c75d36119d8,22,49),(0xd5eabfc5f1ff66e238,23,46),(0x10e498067336d2d772,23,49),(0x4f828b7d79b683288,24,24),(0x1ccf4ed0564a21cf04,24,46),(0x4ca23bc40691cee2b8,24,49),(0x71405e1997856ead98,26,47),(0x8b53ae070f014fbde4,28,35),(0x33485b41bfe66022b4,28,36),(0x3aae67a43a93902d66,29,53),(0x280a55a6de7c6a2cf8,31,46),(0x8fe7cb3da508c625e,31,47),(0x6f95bf0686f75b04c,31,49),(0x392531abb1a02e7e98,32,34),(0x13274e606d745164110,32,35),(0x2a511e060c7387b74c0,32,36),(0xbe62153272649f76,32,43),(0xc965d1fe3596d86258,32,46),(0xf3367172f55961c44,32,48),(0x5e02897232650605e2,32,50),(0x4101b615c2c6415e8c,33,46),(0x53c1b5ce009bf39d70,33,50),(0x1c9298d5d8d0173f4c,33,51),(0x379fdc1c73ddbcd452,33,53),(0x15ad3bf917be4a6c4f4,34,52),(0xd5d277bbede59e2de8,35,35),(0x89d863d13b622d188,35,39),(0x10e828dce4610c5c4e,35,43),(0x50cbc2e924b8e3330c,36,52),(0x29de35b254bb6b814,38,46),(0x827c1985154d230e,39,43),(0xfe1ff70f4bd1fd55,43,43),(0x3227faee9a4d2b0f4,43,46),(0x123360d6842dbdbd1f,43,47),(0x67821ea94a2e4d9ed,43,48),(0x26ec8947112bc358a,43,53),(0xa63be73ddb7c348ad7,44,49),(0xeede7d85098a7a5030,45,45),(0x38673d81d3ccbc7fb,45,49),(0xcf17ce96783c06f8f0,45,52),(0x1a545b3b409482c3107,46,48),(0xc4483b5d4a6ba3b1b3,46,51),(0xc0bf3fe6ddfa365ce8,47,51),(0xd3025f0efe5783028b,48,50),(0x2ed161721a60f1898b,49,53),(0x935979561db51c6ad,52,52)]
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
theorem conclusion : AffineWireTree.Solves t3951 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3951

namespace W113Vega13.C04.N3952
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3952
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3952.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xc4936dd4226827e0,0x1002100111100,[.raw 2 0x1fdf55f 27 0x531552e022b02211020021c161802160412120e3c006417012c02]⟩,⟨2,0x23461f884e230c80,0x112011000111,[.raw 2 0x35f5fd5 21 0x372c012b0c20021b021a0a180c0e32003c11012e02]⟩,⟨2,0x133b1df7e3fc7dc0,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0xc9b67730be552580,0x110201000111,[.raw 2 0x35fdfd5 10 0x133020604012e020704]⟩,⟨2,0x5b16b87254f7c740,0x112011000011,[.raw 2 0x35f5ff5 27 0x12c020531552e022b02211020021c161802160412120e3c006417]⟩,⟨2,0xdeb9271c6d37480,0x100101211000,[.raw 2 0x37ddd7f 30 0x1300201af3101962d192c012b062a3222321a0a190a1850160a0e02f717]⟩,⟨2,0x42c7dd5b9f18320,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e0207040133020604]⟩,⟨2,0x15d13e6acd0d22a0,0x1011010200111,[.raw 2 0x1d77fd5 30 0x1af3101962d192c012b062a3222321a0a190a1850160a0e02f717013002]⟩,⟨2,0x18f4fb7660693900,0x1001010110120,[.raw 2 0x1f775df 21 0xd2b0729012602ac230a1a78183c0d02c50f013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3952.length) := [(0x5f8c08a417ad64c0,0,16),(0x63bad512050999840,0,36),(0x578195f32b7284d00,0,46),(0xf26c53efa6102d240,0,50),(0x285cd5e7a3eb2b760,0,51),(0x1473704610629c6480,3,12),(0x1d71c5f2fe6962c0,3,14),(0xffd899decef7bf00,3,32),(0x4ef70acb14bcbee0,3,38),(0x201272626c5ea92a0,3,47),(0x1f581eab921b40da0,4,45),(0x297e469cffb18dae0,7,51),(0x2ba651e065fb6d8c0,12,14),(0xa5a1cca39369f46,12,43),(0x6791b5317c234900,13,13),(0xd92e535f533d59b0,13,35),(0x11d972a94a831de0,13,45),(0x3c1c6b3a880acae0,13,48),(0x18d66543e5a2c5a60,13,49),(0x19dade43111b54f00,13,50),(0x2ba0b157c0f039ea0,14,35),(0x11d30b13ea64256a,14,43),(0x91348922d2d8dbc0,14,46),(0x10803614461991f20,14,47),(0x23d9ba25598391280,14,48),(0x17662cd77c5fb2cc0,14,51),(0xde612fc1915e480,15,15),(0x1ffe7f24509957c0,15,31),(0xb08634d20876340,15,32),(0x9d61d5325a1daf90,15,35),(0x6c0ef75563956430,16,35),(0xa43f00f0e621ca6,16,43),(0x706e88b7c77bd54,18,43),(0x305cfe5486b26d60,18,48),(0x825315fa5cb08640,22,49),(0x1170481959d481400,23,46),(0x9422b6f8af606ce0,23,47),(0x22bf2f763eb6bb40,23,51),(0x5accce7fa6182b00,24,24),(0x17ef366fd23f59100,24,36),(0x128d9c5299c707ac,24,43),(0x15b0d907667c29b60,24,47),(0x3856469e7273d940,24,51),(0x10970cc87bdb313c0,25,35),(0x717f04ced55d81a0,25,45),(0x596b0977cb42a840,25,49),(0x73c6df900a4817a0,25,50),(0x11db5e03f81a198a0,26,35),(0xf87a68a32c85380,31,31),(0xa527a6ab60360680,31,35),(0x9d8db0cab6b81160,31,45),(0x144138473dc354da0,31,47),(0xe0185ed606aa5ee0,31,51),(0x2a1e27fcadd469de0,32,35),(0x6a3d7af91903c8540,32,36),(0xf7139862808b6d80,32,45),(0x3c5d9dfcdcfc24960,32,46),(0x364c156ff39de040,32,50),(0x1783cab47c048c560,32,51),(0x452631e6a8b5c33c0,33,35),(0x8b49b63a165dc100,33,36),(0xc1522f1f27cf69e,33,43),(0x4429f8150eee960,33,45),(0x17e70a5732ff5fe0,33,47),(0xc2fa3d419cbd9560,33,48),(0xa10c26bf44105680,33,50),(0x20f736db7a5248340,34,49),(0x4905a7056e94565b0,35,35),(0x2e6639a45e0c1b08,35,42),(0x2ffc8c454a3d684e0,36,40),(0x7da6076d844c078,36,43),(0x49951729fd1029e0,40,48),(0xf984c064d14052,43,43),(0x307b082de920a7f9,43,46),(0x9f2bb79ec1aa6f3,43,47),(0xbb5be564002155f,43,49),(0x382290dfec3db780,43,50),(0x12b9791795fb9581,43,51),(0x3a8ce30393bc00bb0,44,45),(0x18f64ce1be4c97980,45,49),(0x365ca0e9970d2a8c0,46,48),(0x163854c46b329e70,46,49),(0x10093931362f54950,49,51)]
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
theorem conclusion : AffineWireTree.Solves t3952 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3952

namespace W113Vega13.C04.N3957
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3957
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3957.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5d7da,0x200100111100,[.raw 2 0x3fdf55f 8 0x13302012c020c04]⟩,⟨2,0x20fc4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012c02]⟩,⟨2,91226,0x1000120111101,[.raw 2 0x1fdf55d 10 0x1350224020006012d02]⟩,⟨2,89877,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013302]⟩,⟨2,16383,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13502012c022404]⟩,⟨2,0x1b579,0x1001200111000,[.raw 2 0x1f7f57f 27 0x12e021934192c012b64240a20021f161b0219020f280764006917]⟩,⟨2,99306,0x1110010200110,[.raw 2 0x15f7fd7 8 0x134022204012802]⟩,⟨2,23148,0x1110012000110,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,11192,0x2110011000110,[.raw 2 0x35f5fd7 8 0x13402012e020004]⟩,⟨2,32117,0x112011000111,[.raw 2 0x35f5fd5 21 0x1935372c012b0c200c1b021a0c0e32005511012e02]⟩,⟨2,6712,0x110211000111,[.raw 2 0x35f5fd5 27 0x1934192c012b64240a20021f161b0219020f280764006917012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3957.length) := [(1601,0,0),(2601,0,1),(2456,0,2),(0x32152e,0,3),(3052,0,4),(3035,0,5),(3086,0,6),(3046,0,7),(3071,0,8),(3073,0,9),(3041,0,10),(3109,0,11),(3081,0,12),(0x18ddeb,0,15),(0xbb708,0,23),(0x4ff57,0,32),(0x1b3b9c,0,36),(0x1c0f53,0,47),(1022,1,1),(4099,1,2),(2803,1,3),(2769,1,4),(3258,1,5),(1988,1,6),(2976,1,7),(2396,1,8),(3422,1,9),(3646,1,10),(2800,1,11),(4549,1,12),(1431,2,2),(2900,2,3),(2987,2,4),(2873,2,5),(3816,2,6),(4597,2,7),(2768,2,8),(1833,2,9),(4491,2,10),(2132,2,11),(2030,2,12),(1839,3,3),(3470,3,4),(3021,3,5),(3173,3,6),(2433,3,7),(3271,3,8),(2427,3,9),(2277,3,10),(3563,3,11),(2492,3,12),(46774,3,38),(0xc6bb6,3,47),(0x1298ba,3,52),(1137,4,4),(2194,4,5),(2922,4,6),(2064,4,7),(3729,4,8),(2968,4,9),(821,4,10),(4662,4,11),(2881,4,12),(0x10b391,4,36),(0x2680df,4,46),(1375,5,5),(3636,5,6),(2964,5,7),(3739,5,8),(2761,5,9),(2400,5,10),(3742,5,11),(1216,5,12),(1183,6,6),(1819,6,7),(2965,6,8),(3538,6,9),(2646,6,10),(3170,6,11),(3112,6,12),(1257,7,7),(2299,7,8),(3226,7,9),(3264,7,10),(2971,7,11),(4087,7,12),(0x670ea6,7,36),(1533,8,8),(3245,8,9),(3024,8,10),(2617,8,11),(2573,8,12),(1857,9,9),(2526,9,10),(2162,9,11),(2505,9,12),(1759,10,10),(4264,10,11),(2009,10,12),(0x108274,10,35),(0xc4ae7c,10,36),(0x401f19,10,49),(1279,11,11),(2734,11,12),(2287,12,12),(24773,14,22),(39748,14,43),(0xb187b,14,49),(34686,15,47),(45678,15,49),(9207,18,43),(0x1cf2c,21,49),(0x26ada,22,24),(0x289a7,22,29),(0x19ee8,22,33),(45403,22,43),(47835,22,45),(0x43aef,22,51),(0x86ad9,22,53),(0x8c32f,23,46),(0x2ef18,23,49),(38031,26,49),(0x2a8ce,28,51),(49297,29,49),(0xac521,31,35),(31471,31,46),(37060,31,49),(9343,32,43),(95837,32,46),(2132,32,49),(0x6c743,32,51),(0x24689,33,46),(0x1ac0c8,35,40),(34855,35,43),(0x44f90,35,45),(0x5b67b,35,47),(0x25c4f4,35,51),(0x2dfa33,35,53),(0x4065ff,36,40),(0x50021,36,43),(0x118894,36,46),(0x1dee2d,36,47),(0x6326a9,36,51),(0x4e5598,36,53),(11708,37,43),(0x164722,37,47),(227,38,43),(93869,43,46),(75417,43,48),(80485,43,51),(0xe9352,44,47),(0x241549,45,51),(0x104579,45,53),(0x9017a,46,48),(0x143edc,46,51),(0x2768bb,46,53),(0x64353,47,48),(0x5efb3,47,49),(0x7026d,47,52),(0x421bd,49,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1047,![0,34,-31,4,40,-15,-16,-4,-15,-22,12,11,17]),(641,![0,11,-18,-31,-5,-8,-5,9,-8,40,-7,-40,29]),(86,![0,15,-35,-1,40,2,21,31,-9,-11,22,-39,-4]),(436,![0,9,6,7,8,-21,-4,8,-10,-9,-31,-8,40]),(30351,![0,3,3,-2,-3,-1,-1,3,-2,-2,4,-1,1]),(2396,![0,25,35,-22,-32,-9,-12,29,-20,-15,40,-7,9]),(1454,![0,34,-26,-1,-32,-40,34,31,24,-21,-29,32,-37]),(82191,![0,2,-4,0,2,1,2,1,0,-1,3,-2,-1]),(163,![0,18,-40,-1,19,13,15,8,-1,-6,33,-23,-14]),(1450,![0,11,-18,-1,13,-20,-14,5,-11,-13,4,18,40])]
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
theorem conclusion : AffineWireTree.Solves t3957 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3957

namespace W113Vega13.C04.N3958
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3958
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3958.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3fee695d952232ea0608,0x1002100111100,[.raw 2 0x1fdf55f 23 0xf33142f232e012b0f28021c0a1802120e0e3c13012c02]⟩,⟨2,0x597ddb99a4d6a4f4583c,0x1002100111101,[.raw 2 0x1fdf55d 25 0xf33142f232e012b0f28021c0a1802120e0e78003c15012d02]⟩,⟨2,0x61a766038a6f2af1fa63a,0x200100111100,[.raw 2 0x3fdf55f 8 0x13302012c020c04]⟩,⟨2,0x27450b6e47a8609f5b42,0x100100211100,[.raw 2 0x37dfd5f 29 0x133022d350534142f052e192d0f251e230e190c1712160c15040d5f19]⟩,⟨2,0x2f333dd957f80a2dea78,0x2110011000111,[.raw 2 0x35f5fd5 8 0x134020004012e02]⟩,⟨2,0x4e21e2ee6e64a8b55a614,0x110201000110,[.raw 2 0x35fdfd7 15 0x1935012b01261907012e0207020006]⟩,⟨2,0x6642e898330d6be1e2c4,0x110201000111,[.raw 2 0x35fdfd5 26 0x2ac35062b012a0a213c203c183c0e02ac0002c511012e020704]⟩,⟨2,0x145cdc4fd8abcdce4dae0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013302]⟩,⟨2,0x14343d4bad842535506c4,0x112011000010,[.raw 2 0x35f5ff7 25 0x12d020f33142f232e012b0f28021c0a1802120e0e78003c15]⟩,⟨2,0x1509cbd01dcc2ad0f70a4,0x1001210111000,[.raw 2 0x1f7757f 26 0x12e02070402ac35062b012a0a213c203c183c0e02ac0002c511]⟩,⟨2,0x3babe6aa1d909da10202,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013502]⟩,⟨2,0x68f5feb574641bfb674,0x2001100111000,[.raw 2 0x3f5f57f 8 0x12e020134020004]⟩,⟨2,0x7fb8657707b25f40c0da,0x2001100111001,[.raw 2 0x3f5f57d 8 0x12e020004013402]⟩,⟨2,0xe36cfbe9088032e59c78,0x110101010021,[.raw 2 0x35dddfd 36 0x1350204043234323201c831642e082b032a642401c8230a1946180a176416640c03a91b]⟩,⟨2,0xb04487e669f240cb8e1e,0x110101001020,[.raw 2 0x35ddf7f 33 0x1350131012f061933022b3222041d041a0e1914180a15040f040e100d64005519]⟩,⟨2,0xb619c31c56ffcf66b3d8,0x101011200011,[.raw 2 0x3775ff5 23 0xf3505330531052c142302190618020e0a000a13012f02]⟩,⟨2,0x10d97550c0ca694eb9602,0x1001010101120,[.raw 2 0x1f7775f 36 0x3234323201c831642e082b032a642401c8230a1946180a176416640c03a91b0135020404]⟩,⟨2,0x7ce2ab41e1e269d11346,0x1001010110121,[.raw 2 0x1f775dd 33 0x1933022b3222041d041a0e1914180a15040f040e100d6400551901350131012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3958.length) := [(0x1422092b0c415773586ec,0,42),(0x36d1914cc6e06f4114d0,3,18),(0x3c1934ff21b6894f301bc,13,13),(0x207551f80ee4faaf6338,13,33),(0x206577565c9f8127fa134,13,47),(0x3ed5b0e836a31057085fe,13,49),(0x230f09637a40962228ff2,13,52),(0x75b30c1480b73dd15dc60,13,53),(0x3ea1c48c22e39af68070,14,14),(0x41fdfb68cb1c765caaf10,14,46),(0x43d02bbf36811e4011af2,14,50),(0xc782591a771755e93e4,15,43),(0xfa2935c1bc29b65f5c0,16,43),(0xac7c1bc9b4e6be07b972,16,52),(0x228e9a3ba9b98bae4ef6a,17,49),(0x29f669cf897cb3f82f10,18,33),(0x258352a0380a470d5483a,18,49),(0x9509344351208f584938,18,50),(0x2bf19c2d5becbebba4566,21,45),(0x17ee17dda799973dab69c,22,24),(0xd44eaf88b975fa58af7c,22,26),(0x274d2195b9828a084f2c8,22,31),(0x3566c1b0b55eb4440c790,22,32),(0x1a1ef380ed25097b64ca,22,38),(0x7ca9c32af674322c0b58,22,49),(0x6f7b4a9b6bd143211c49a,22,52),(0x227faf0fa2bb35793eff4,23,35),(0x283f854985ede93006856,23,46),(0x9c8be65122bf2420f92a0,24,34),(0x191a068d778c26220092,24,42),(0x119bc95910b6cf6590a80,24,45),(0xd79328228fec16beb1ec,25,28),(0x142ba6bbf5d4464ebda64,25,29),(0xd109e7a69c43864df9e8,25,32),(0x4a849a21a89047ac249c,25,40),(0x81427083265ccbf9c8f78,25,46),(0x15e82129ebe69f3761c96,25,53),(0xa6f0d17a600ff62773728,26,35),(0x1c94a0a6794ac3d443da6,26,47),(0x27989e570e50225f8743e,27,45),(0x1ee208ef5a32711d09ec0,29,53),(0x9dd0d797ab335aed2800,30,32),(0x9ada1f92a0c5b6d0d7ae,31,47),(0x14db1323a593b33c3d3d18,32,34),(0x45dfe4349c6706cf5786,32,41),(0x29389b6c4c75258f87de,32,43),(0x379793b5039be66f9031e,32,46),(0xcb7cbc3cdc2cbe0bcad96,32,48),(0x61767776275b8af298fb0,32,53),(0x4fdfe3c4c76e41c57f8fe,33,47),(0x5e1c3ffc97b27550f26f4,33,49),(0x2d72dce08b99b33a0724a,33,50),(0x1d25cec8f55025aa8251a,33,52),(0xbd04896839516570fb43c,33,53),(0x2bd1dd79dbb507fc1f4de,35,43),(0x136ceb0749d227d3dc6e8,36,38),(0x3dad77117e4a3a0e3154,38,45),(0xcbbfd3357e7f8e482eb8,38,46),(0xa53c538a7779ba4faa6d,38,47),(0xa48b62d26cbbef19a177,38,53),(0x8df878777db348b35ac,39,49),(0x5982e4c94281d62f16c,42,43),(0x93f2f061c2106887508,43,43),(0x7d84be38c7f6207f4c84,43,45),(0xf02c0f2360300e223ae7,43,46),(0x4d65419afaff02c8564b,43,50),(0x14987d525d63e96a3a2a,43,51),(0x466f81ab0f58f85c71d5,43,52),(0x1e709b62f3aba3add0142,43,53),(0x5d219185abb41ef0635ab,45,45),(0x1af3645784440db134f9d,46,52),(0x1e12e14e1c461828e0238,47,49),(0xd008d9419d1f6ab123ede,49,52),(0x130938d8e5a5004999933,50,50)]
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
theorem conclusion : AffineWireTree.Solves t3958 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3958

namespace W113Vega13.C04.N3960
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3960.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x37b549347452402e818e0,0x200100111100,[.raw 2 0x3fdf55f 8 0x13302012c020c04]⟩,⟨2,0x170a27a09cbdd70fade74,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13502012c02]⟩,⟨2,0x138eb1c3f7c278ae95cec,0x1002100111000,[.raw 2 0x1fdf57f 21 0x12e0219341e2c012b0c20021b021a160e32073c11]⟩,⟨2,0x1f604502cedee59df620,0x2100111001,[.raw 2 0x3fdf57d 20 0x13402192d062b052706263c0e320d320c02ac0f]⟩,⟨2,0x4a8b386154e04b564f74,0x1200111001,[.raw 2 0x3f7f57d 23 0x13402192d062b0527062604d8243c0e320d320c02ac11]⟩,⟨2,0x6a52a9ced36badf37b50,0x1100211001,[.raw 2 0x3f5fd7d 29 0x134021e30052f192d012b3224322302190a1502100a0f0e0e280c3719]⟩,⟨2,0xa88f496e5952fd138744,0x112011000111,[.raw 2 0x35f5fd5 21 0x19341e2c012b0c20021b021a160e32073c11012e02]⟩,⟨2,0x1e06591f11cc295bb848,0x111021000011,[.raw 2 0x357dff5 6 0x12c02013502]⟩,⟨2,0x3f36a7027d26511cbb8c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3960.length) := [(0x522810144a9e447665918,3,13),(0x8e47676826174f521570,3,18),(0x282430f27426d81e19d88,3,33),(0x2840887b21be7bc699be0,13,13),(0xa24ceb313f91e1204a18,13,22),(0x6f6da70fb0223278238,13,25),(0xe7a4dcfae0bd6846b4c60,13,36),(0x4d98c5adf7d465514192e,13,47),(0x588935e72535a98899d8c,13,49),(0x28ddf4d63960783481e58,14,14),(0xd1e5f73a94498703058,15,31),(0xb2f6bffc3777c88c8c040,15,36),(0xcc30e0671170a7f53f98,16,32),(0x9afb5148c1050b6d270,16,43),(0xdae6177239729b9e874c,16,53),(0x660e2fd9752df272d130,17,49),(0x441d3d7846458063a146,19,47),(0x17e987d64cdac757bdd80,19,49),(0xee2f05bcf7403fd744,21,43),(0x485b30e3e5a9d556f6b8,21,45),(0x7bb9ef2605269ae1e040,22,32),(0x35e36761d79dbc888f74,22,43),(0x4632d4871d59edd8c0eec,22,53),(0x22d24434e70aafc58b18,23,35),(0x38a03851ffd80ce4463f8,23,46),(0x67069189630ebda06380,23,52),(0xafb73a609c75833eeb138,24,36),(0x3b41234d846729c6a2f8,24,46),(0xbb6a8656f93e8e284c828,25,36),(0x13b3bed44f28a8cead978,25,45),(0x155c92a4b0cd7dd41d618,25,47),(0x12394198f7227084697b0,25,48),(0x323510bb9ab0d4fb3e68,25,49),(0x73df85e8d663ddfe23cc,25,52),(0x90011b8eb15f802a30808,26,35),(0x31f82974c20a7678b7790,26,36),(0xfd89c8c2537eb3f7b0f0,26,46),(0x4d5f9deb83a1e5d2069a,26,47),(0x2d8b5856312ee3fdd0b58,26,52),(0x193cf30fb5b65f16f19ca,28,47),(0x19317718a09b3840bc,29,43),(0x6dd5679316bec7d2d3d8,29,53),(0x2bde87184e40013fa1c84,30,52),(0x17a8730f4e6cd5578ac58,31,31),(0x34c63406b5dac2a78fe0,31,36),(0xa087d469fbbd4a0930c,31,43),(0x6403aa536a34abb47cb0,31,45),(0xb89b22a831e48410f8d30,32,36),(0x9ec2b854cd580620b44,32,39),(0x2e7754a535f8f73002bc,32,42),(0x7b123cf6b285df157e5c,32,46),(0x1920d0540e070a4d83df4,32,48),(0x17fd23b5c2aae1bd14e4c,32,52),(0x968aa0e844dad486e98e8,33,35),(0x80df17f1eec1d67a473e0,33,36),(0x6ba40e0c26b029bf28fd4,33,46),(0x213b03a714d355c3f918e,33,47),(0x1c6509c85c993766d8af4,33,48),(0x1a5dd94f16d3856fca6dc,35,38),(0x49efd0aeef65919cc88c,35,41),(0x401426ce4b93cc395a40,36,38),(0x53bc4beb564c9aa4ad4c,36,43),(0x572cad7fafef5cde65be,38,45),(0x2b32e5c9127348830aec,38,52),(0x167c2b1fc5d2521a27c,39,43),(0x40aa9e60ccfa4dcf5676,39,47),(0x21db54253887abb136ea,39,49),(0x4f6425e3ac92662188c6,39,53),(0x355da1026db6fd2d76c,41,43),(0x1d4714206e85704ef9dd,41,47),(0x9f5fedcca22083502fda,41,52),(0x4c6d0a04c6dc7191052,42,43),(0x24f251500c49a08f125a,42,52),(0x14b57e9b9294807fe76c,42,53),(0x6df3469946b7eeee16,43,43),(0x2e60f62ba08d12c8ae38,43,45),(0x83ead225d1da0272c44a,43,48),(0x300d6bd409c79b7c38048,45,53),(0x1b0b6c56fae61c531bc4e,46,49),(0xe5f21e26b34eadf10dfa2,46,53),(0x475c7beec8630fb680f07,47,49),(0x6470277d8ebcb88c6d7e,48,48)]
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
theorem conclusion : AffineWireTree.Solves t3960 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3960

namespace W113Vega13.C04.N3961
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3961
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3961.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2359735b72eec0fddd7d16,0x112001000011,[.raw 2 0x35fdff5 24 0x13502012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x527c86aa311e15716a72fc,0x110201000110,[.raw 2 0x35fdfd7 17 0x1935012b012632241909012e0207020006]⟩,⟨2,0x30bbe16a7f615bb98d434c,0x110201000111,[.raw 2 0x35fdfd5 27 0x19635019634062b012a04d8240a213c20780e02c511012e020704]⟩,⟨2,0x91772c734b58c7bc595594,0x200100111100,[.raw 2 0x3fdf55f 8 0x13302012c020c04]⟩,⟨2,0x11a655524b7a55e31f02da,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013302]⟩,⟨2,0xccb7a444701e078c9790c,0x112011000010,[.raw 2 0x35f5ff7 32 0x12d0204bf3402933202ac2f0b2b012a0a210a1a0a186e170a1201e60e04d817]⟩,⟨2,0xd8011373fa47d77f4354a,0x2110111100,[.raw 2 0x3fd755f 25 0x19341e2c012b0a20021f02191618020f1e0732130135020c04]⟩,⟨2,0x3e1a302f8c092b7f5cc2ac,0x2100111001,[.raw 2 0x3fdf57d 20 0x13402192d062b052706263c0e320d320c02ac0f]⟩,⟨2,0x1669f0fe2cbbb97df88f2a,0x110101010021,[.raw 2 0x35dddfd 48 0x19351934012b78240a2302210a20041d160d4113019631322e072b022a322401c8233c180a173c160a1001c80c02c517]⟩,⟨2,0xa651c0ce224289526172a,0x110101001020,[.raw 2 0x35ddf7f 38 0x1350131012f02240806b934212b032a0a210a20141d321a02de190a1802de0f02d40e079d17]⟩,⟨2,0x511fbcec37f513cb26e1e,0x101011200011,[.raw 2 0x3775ff5 25 0x5350a3405330531052d1e24142302190218060e0a15012f02]⟩,⟨2,0x3b65a910c822a01b5262e,0x101011002011,[.raw 2 0x3775ff5 8 0x131020004012f02]⟩,⟨2,0x28453063c066c2a527002,0x111001010021,[.raw 2 0x357ddfd 43 0x14351434012b0820021c120d2d0d019631322e072b022a05bc2401c8233c180a173c160a1001c80c02c517]⟩,⟨2,0x9fc89f9a784c5b134d1d6,0x1001010101120,[.raw 2 0x1f7775f 48 0x19631322e072b022a322401c8233c180a173c160a1001c80c02c51719351934012b78240a2302210a20041d160d4113]⟩,⟨2,0xae6db0d6894dde127c3e2,0x1001010110121,[.raw 2 0x1f775dd 38 0x6b934212b032a0a210a20141d321a02de190a1802de0f02d40e079d1701350131012f022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3961.length) := [(0x68eec12176a64aaf0eb8ec,12,13),(0x5db88928353e876d900814,13,13),(0x1585a626e280b9498020c8,13,16),(0x3a4e267cb402cfa79a8f04,13,31),(0x52f5058040e00485ce63b4,13,36),(0xf42f1b88e0807c53caf32,13,49),(0x13955abb4986b989d9552b6,13,53),(0xdd5981aeed28fe8550c88,14,14),(0xe48214f8a069a8a823db4,14,15),(0x23977dceee5e22b5ecb284,14,50),(0xb454e371cbacbf917885c,15,23),(0x89cb01d47cc1e1861abbbc,16,32),(0xacbf0b4bae87323e9cb30,16,43),(0xfbd10120bf01ba298ae9c,17,35),(0x11cbbee7772f115af65942,18,49),(0x36d124592c24a317a1762,18,51),(0x278a822e6fdf18bb4b7dc,21,24),(0x1d259d53df86bc48f8e14,21,43),(0x221e2ea21bcd1801237c34,21,45),(0x35dbc2e15a862f4212d038,22,31),(0x189b3aab27499ae62c77a8,22,32),(0x25d4705322ff771104548,22,33),(0x1c18effe6672576f44a76,22,47),(0x97b92664a216c2049aa9d8,23,45),(0x76d91dd061bd11d7f8ae9e,23,46),(0x1d49320cb8d044e01de22,23,49),(0xf24dac8999a137f17245e,23,52),(0x2a9dedb284802199fe7f90,24,24),(0xea1055e06912daf530b6,24,42),(0xac2d31371405ca4c01064,25,25),(0x1585a626e280b9498020c8,25,29),(0x8cb9013c78c2b679416c4,25,45),(0x810172e2ffe4ff0df079e4,25,47),(0x97b61e8f5f09439fa7c9e2,25,48),(0x34869ac44190e86891485c,25,52),(0xa53b1ef3370eb4e4b1f2ac,26,35),(0x290c9e53c0c836eae145de,26,47),(0xef1385bc1243f831960a4,26,48),(0x1be95c4d14d09e39678ac,27,36),(0xeea9a65aeb7102274b134,28,48),(0x251a7415d9fdf4e8450118,29,36),(0x239cbee5b30c3c4260104c,29,53),(0xfe82111c90f8d0ee4270,30,43),(0x62b48043c0464df8c5f1c,31,31),(0x207bb8e55c183dfd1c7d86,31,52),(0x80886f584fe415f87dc950,32,35),(0x6ae9491acca50b2f6b26a,32,41),(0x6e3bfe406761d4723a51a8,32,45),(0x3a74a9468461f391c55abc,32,46),(0x56284d7f172cc5955d6cf6,32,48),(0x148e1b5926ecbd3bb04a758,32,52),(0x1d7bc15c0e611683b42db44,33,36),(0x68c4761b9217787f8aa61e,33,47),(0xc0d89cdde6e8dee96cb9dc,33,48),(0x3f0f38c48fff3dab8970ec,33,49),(0xbae9a9111a14144b693812,33,53),(0x28b2e4151cd353deb73170,35,38),(0x1ef98cf5dee93cccdbcdb2,35,43),(0x4b0ced6cbf45f191554fbc,36,38),(0xbc5cbe27fed870bacafd8,36,41),(0xeafeea1736e19b1a7d5a,36,43),(0xd6240a6c19b155b99f6eb,38,45),(0xb8526187cef0656406ced,38,46),(0xb3d3a24516fd96dc462f2,38,47),(0x46dcd4666e85abe0d41c8,38,49),(0x15595b3b1d96e7230c1683,38,53),(0x2f8e1db8766e942d1a632,39,49),(0x66330e24e55d7335e4d9,41,43),(0x61a35c41ac9b11420e9a,42,43),(0x341f182aec9fd46445717,42,52),(0xa13b1032072ee92e0339,43,43),(0x88f3839560c128802a066,43,45),(0x3f57535d9eae77c092ba9,43,47),(0xac0072ce708fe231445d7,43,48),(0x237d57b71651144ce33178,43,53),(0x2bf5989431cfd1f17dee8,49,49),(0x32f819eefbd37cf22adce,50,50)]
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
theorem conclusion : AffineWireTree.Solves t3961 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3961

namespace W113Vega13.C04.N3964
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3964
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3964.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3ade1,0x111021000011,[.raw 2 0x357dff5 6 0x12c02013402]⟩,⟨2,61225,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13302013202]⟩,⟨2,78845,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013302]⟩,⟨2,16136,0x1200100111101,[.raw 2 0x1fdf55d 8 0x132020004012d02]⟩,⟨2,0x1cdce,0x1011012000111,[.raw 2 0x1d77fd5 21 0x3733012b02210a200c1802150c0e32003c11013002]⟩,⟨2,0x277c7,0x100102111100,[.raw 2 0x37df55f 25 0x53505322d30012b0a20021b06180217080e28003215013302]⟩,⟨2,70507,0x1011010200110,[.raw 2 0x1d77fd7 21 0x19351933192f192d012b012a3222320f0130020004]⟩,⟨2,69648,0x1011010200111,[.raw 2 0x1d77fd5 30 0x14352d33192f012b0196220a1b021802160c150a0e020d32006919013002]⟩,⟨2,0x268fe,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,6822,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13502012c022404]⟩,⟨2,10942,0x112011000111,[.raw 2 0x35f5fd5 21 0x1935372c012b0c200c1b021a0c0e32005511012e02]⟩,⟨2,6848,0x110211000110,[.raw 2 0x35f5fd7 32 0x643402932d072b022604d82432200a1f3c1b0a190a0f320e03c217012e020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3964.length) := [(32730,0,0),(64650,0,1),(64452,0,2),(65268,0,3),(65225,0,4),(65279,0,5),(65242,0,6),(65255,0,7),(0x658c0d,0,8),(65239,0,9),(65244,0,10),(65203,0,11),(65263,0,12),(0x13fd9e,0,16),(0x12e126,0,19),(97440,0,28),(71641,0,29),(0xb55c0,0,31),(0x51917,0,33),(0x23d17b,0,46),(0x2e7033,0,48),(31898,1,1),(64525,1,2),(65571,1,3),(65865,1,4),(65401,1,5),(65528,1,6),(65565,1,7),(65494,1,8),(65417,1,9),(65578,1,10),(65573,1,11),(65219,1,12),(32754,2,2),(65242,2,3),(65162,2,4),(65258,2,5),(65441,2,6),(64998,2,7),(65267,2,8),(65232,2,9),(65065,2,10),(65492,2,11),(65296,2,12),(32504,3,3),(65100,3,4),(65006,3,5),(64921,3,6),(65128,3,7),(65006,3,8),(65029,3,9),(65097,3,10),(64924,3,11),(64990,3,12),(0xeb6ca,3,15),(0x40182,3,34),(32800,4,4),(64896,4,5),(64644,4,6),(65362,4,7),(64920,4,8),(64960,4,9),(65309,4,10),(64668,4,11),(64660,4,12),(0xacefd,4,34),(0x2920d5,4,51),(32525,5,5),(65061,5,6),(64962,5,7),(65033,5,8),(65038,5,9),(64953,5,10),(65110,5,11),(65233,5,12),(32552,6,6),(64881,6,7),(65029,6,8),(65064,6,9),(64906,6,10),(65021,6,11),(65135,6,12),(32623,7,7),(64939,7,8),(64954,7,9),(65185,7,10),(64958,7,11),(64990,7,12),(0x313b0,7,47),(32485,8,8),(64991,8,9),(64979,8,10),(65105,8,11),(65232,8,12),(32494,9,9),(64958,9,10),(65112,9,11),(65238,9,12),(0x12941e,9,49),(32550,10,10),(64937,10,11),(65027,10,12),(0xe07e43,10,36),(0x180afe,10,47),(32427,11,11),(64886,11,12),(32431,12,12),(45735,13,13),(0x385e4,13,34),(0x8de62,13,46),(0x614e4,14,49),(0x16247b,15,36),(44,15,43),(0x238c1,15,49),(18415,16,43),(11126,17,43),(38995,17,49),(3313,18,43),(10673,19,43),(19697,20,43),(0x1fa8e,22,40),(0xc18e5,22,53),(9413,23,43),(0x6e75d,23,46),(0x24e884,24,36),(0x1269f4,24,46),(19039,26,49),(0x4d6cf,27,49),(0xc0c2d,28,36),(0x1dfc4,28,49),(0xb0392,29,35),(0x24883,29,36),(0x2c3b3,29,46),(0x7a947,29,49),(7868,30,43),(0xb2eff,31,35),(0x2923e,31,48),(0xa2572,32,48),(5953,33,43),(60327,33,49),(0x137783,34,47),(0xa894d,34,51),(0x2199f,34,52),(0x2cb990,34,53),(0xc10f2,35,40),(0x25f62f,35,45),(53159,35,51),(0x4155a,36,43),(0x65e935,36,44),(0x270085,36,46),(0x7be87,36,53),(1326,38,43),(0x8db65,40,51),(8390,42,48),(82918,43,46),(30289,43,47),(0x9b5c3,44,46),(0x13ac65,44,47),(0x28e95,45,51),(0x4075f8,46,48),(0x8ca6a,49,49),(0x24203,49,50),(71177,49,53),(0x12dc28,51,51),(61086,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1058,![0,17,-13,7,40,-10,-17,20,-7,-7,16,-11,-16]),(1304,![0,9,-6,4,15,-13,-2,-10,-19,-19,-10,25,40]),(26174,![0,2,-3,1,-1,4,2,-4,-2,-2,3,0,-2]),(6329,![0,2,-4,-4,1,0,0,-2,2,2,-4,-2,0])]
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
theorem conclusion : AffineWireTree.Solves t3964 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3964

namespace W113Vega13.C04.N3965
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3965
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3965.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x132513089c33553e5d7e5e,0x112011000010,[.raw 2 0x35f5ff7 23 0x12d02052f232e012b0620021c0a180212080e78002d13]⟩,⟨2,0x1be20f3c82f01300a0a0ee,0x111021000011,[.raw 2 0x357dff5 6 0x12c02013402]⟩,⟨2,0x3db1c01c57e7e14e49a9e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0xdb32eab7bed06ca777c0,0x112011000110,[.raw 2 0x35f5fd7 13 0x192c012b01261907012e020004]⟩,⟨2,0x1d4e2b5a0198258926bb26,0x1011012000011,[.raw 2 0x1d77ff5 25 0x1330205326430022b1620021b021a12180217140e5a006915]⟩,⟨2,0x152ffd9e6a05245ca498c4,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013302]⟩,⟨2,0x465731a9ccd6b1392be97a,0x110201000110,[.raw 2 0x35fdfd7 15 0x1935012b01261907012e0207020006]⟩,⟨2,0x1eccb975aa267afea63ace,0x100102111100,[.raw 2 0x37df55f 25 0x5326430022b1620021b021a12180217140e5a006915013302]⟩,⟨2,0x1699f78bdc3a76fca7c408,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0x10203c71ba1bffa2dc919a,0x1000120111101,[.raw 2 0x1fdf55d 8 0x134020004012d02]⟩,⟨2,0xc15d91e1ff9807258a14,0x1011010200110,[.raw 2 0x1d77fd7 15 0x1933012b0126322219090130020004]⟩,⟨2,0xccdf7c455ed8116710f54,0x1011010200111,[.raw 2 0x1d77fd5 29 0x1933192f142c012b6e22021b0a1802160c150a0e020d32005519013002]⟩,⟨2,0xc3f2e3d7e9e9b21737fea,0x111201000010,[.raw 2 0x357dff7 31 0x4d83504d82e03c22d122b01270c260a1d3c1c3c1b3c0e0687150134020004]⟩,⟨2,0x58cae465d0cf2133b5d26,0x1001010110121,[.raw 2 0x1f775dd 32 0x32b64220a20061d061a1a191e18060f100e0e0d019600731701350131012f06]⟩,⟨2,0xee74ab826a88270b09374,0x100102111001,[.raw 2 0x37df57d 13 0x1300200041933012b01261907]⟩,⟨2,0x1d8a3f70d8e38a15bc4b6c,0x1001010101120,[.raw 2 0x1f7775f 35 0x7d347d330196320293317d2e0b2b052a012701fa230a193c18781604bf190135020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3965.length) := [(0x39c040cc49a364882add1c,0,19),(0x157ca97fd39e04f25836fc,0,42),(0x23f08f39bab84fc1e5f90,3,13),(0x2557b17ea675e282b5169c,13,13),(0x4ee8f38840e4f0bd4f5a9c,13,35),(0x2ad3b1a5cbcf7cfbc29b6,13,43),(0x57a3164b845c918352768,13,48),(0x4d728d419f67c91a47f42c,13,49),(0x3bc5cfb13d0c607f8187be,13,51),(0x54b2f28b43a8ded99e2c2e,13,53),(0x4f4a1336f31998cee876ee,14,46),(0x1e51345197ab675960af1a,14,49),(0x5a273229447d6c85dd4d76,14,50),(0xe900ea76261c0935bea34,14,52),(0x1aad5811efeab3b53b1c9c,15,15),(0xbb805d50251326b838c10,15,31),(0x214e2c9c993a6934613c90,15,33),(0x6b4b3afbc2c2fb5be1db82,15,47),(0xbfd7102deadf0c19b67f0,16,32),(0x59884938ee47c05e00060,16,43),(0x2849fe9a683daa89eceaac,17,46),(0x2b907b860c88d66fe13d48,17,49),(0x2ff46371a06604ee95284,19,43),(0x21c867bf1414df6a7d50f4,20,32),(0x342b1d312278ddf4bae166,21,45),(0x2c67892953544d5ad7f6dc,22,31),(0x121dac73a49aab25ee8a4,22,32),(0x4aa08943615a35c0dad8ec,22,35),(0x3b448f9632061e9dba44c6,23,46),(0x51e05065a6a007e5afdc70,24,24),(0x7d68dbcf4e033f95d9747c,24,34),(0x11c596e52f5b066f38178,24,42),(0x34561eb5f0915ed2d8a6b4,24,53),(0xe3aed78d7a099f5fe158,25,29),(0x21bc2ba49e84ae85d92bdc,25,35),(0x24770176458b1124dea184,25,45),(0x4c7b0583626c6bbe630d78,25,46),(0xa0a1b98d1173789a221d18,25,47),(0x26818a64223cd9eb220730,26,35),(0x1c7050bcc25a224a42db1e,26,47),(0x5adf4d0325a1a365aec18,28,43),(0xf992af9eed885025c66bac,28,48),(0x4b0b82284cba62348810c8,28,52),(0xe3769fa0b0f9eb4264fe6,29,48),(0x5040e1d2f8a7c77972cd3e,29,53),(0xc05e7e688cae930cf3ae4,30,45),(0x3f492357c9c4793148c3f8,31,45),(0x16d4b1fa2e34126f24c9d2,31,47),(0x228bbb86540112ca87af9c,32,34),(0x22369210b0ec741539fea,32,43),(0x3d0c4cacbdb37138de77d8,32,46),(0x12a690c27ddb299507212c,32,49),(0x8906c44a42d9010f06a52,32,52),(0x43cd738a6282d017488998,33,50),(0x3d8f8f7724f2c093190e26,33,53),(0x12877ed2ec528b751e55f2,34,38),(0xd2610de27b99599c2923c,35,38),(0xb4c0aeb9c034520d3cd16,35,39),(0x7923a24d8f27981bbce5c,35,43),(0x86e9d62cd12c1a335286e,38,46),(0x582be4a944d434c3dbd44,38,49),(0x1696ce20d09c88d572378,38,52),(0x2402aadde62334c3e89a2b,38,53),(0x6c5f3383eebb8ebfcd5f,39,43),(0x3a79c8050ad808e5ce2ff,39,49),(0x5b7ad92ce42f253ce7675,41,51),(0xcb3de5d056c896362b40,43,43),(0x58130cf093b5aab18dd70,43,45),(0x9075f76f9b904bfb8bb24,43,46),(0x9c076d973f2d58774247f,43,48),(0x14cab22207dbf23a4e7c44,43,53),(0x4e42377737a82813348d57,45,51),(0x1cbcb45d2c568b338f0760,47,52),(0x1b334be1c4fbf7c9169588,49,49),(0xc81e9074f23c8d3dc241a7,49,50),(0x621c7bcc11c563595802c3,50,50)]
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
theorem conclusion : AffineWireTree.Solves t3965 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3965

namespace W113Vega13.C04.N3966
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3966
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3966.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x6bbb51b0c963e2d418c,0x211001000011,[.raw 2 0x3d7dff5 8 0x134020132020704]⟩,⟨2,0x56098677ee9c38f0f494,0x112001000011,[.raw 2 0x35fdff5 24 0x13402012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x13dad2d7a01c9f9200f0,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013302]⟩,⟨2,0xb30c667df561434a112,0x1200100111101,[.raw 2 0x1fdf55d 8 0x132020004012d02]⟩,⟨2,0xea60471cea4e7e0cf4c,0x1011012000011,[.raw 2 0x1d77ff5 25 0x1330205326430022b1620021b021a12180217140e5a006915]⟩,⟨2,0x6609e492ff7febeba9e,0x112011000110,[.raw 2 0x35f5fd7 13 0x192c012b01261907012e020004]⟩,⟨2,0x3c2958e38648e2640caa,0x110201000110,[.raw 2 0x35fdfd7 17 0x1934012b012632241909012e0207020006]⟩,⟨2,0x13e22c535d3d9ef7dbdc,0x100102111100,[.raw 2 0x37df55f 25 0x5326430022b1620021b021a12180217140e5a006915013302]⟩,⟨2,0x96b8db838f0fedf88be,0x1002110111100,[.raw 2 0x1fd755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013402]⟩,⟨2,0x36b6d08a9f32bd4551a,0x1001010111120,[.raw 2 0x1f7755f 42 0x3c23103c22e242b012914260a2101b42004b01a01b41901b4140a1001aa0f01b40d0ea11b0134022404]⟩,⟨2,0x106bfb0fc94ff2dfc040,0x110101001020,[.raw 2 0x35ddf7f 34 0x1340131012f022408032b64220a20061d061a1a191e18060f100e0e0d0196007317]⟩,⟨2,0x3df971d0310d51735a6,0x111001000021,[.raw 2 0x357dffd 34 0x134021931058a2e202b02291e2101fa1f0a1a028e1932170a14141002ac0f068719]⟩,⟨2,0xec9da2b86a1132a7420,0x100100111120,[.raw 2 0x37df55f 35 0x1b932413102f2300a2e142b038622341f7a1d161c601a16182c10340f04ec1b013302]⟩,⟨2,0x7a9788cc6c38f6f2780,0x100101211000,[.raw 2 0x37ddd7f 29 0x130021933192f142c012b6e22021b0a1802160c150a0e020d32005519]⟩,⟨2,0x15a038dc16ac34e28f1c,0x1011210000110,[.raw 2 0x1d77fd7 23 0x28341933052e012b2824021b10180a0f19110130020004]⟩,⟨2,0x3808b8e1fce962f38f8,0x100102111001,[.raw 2 0x37df57d 13 0x1300200041933012b01261907]⟩,⟨2,0xc2077c82c2f00e1a1e6,0x1001010110121,[.raw 2 0x1f775dd 34 0x32b64220a20061d061a1a191e18060f100e0e0d019600731701340131012f022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3966.length) := [(0xb5ba5915c494a9960a0,0,16),(0xeb620f8190a269108da,0,42),(0x1dc365381e4b3f3c4f34,13,13),(0x989d04dbb2ee7a97d24,13,15),(0x13c44662879bc5bc4760,13,16),(0x1c6c4b32779882946c5c,13,51),(0xa77f04ad2c2b723138d0,13,52),(0x815eb0e256dc826c998,14,15),(0x182e7dcd02f42d6d88f4,14,46),(0xdabb87a944bbc96f554,14,50),(0x16f83362a6323550cdac,15,31),(0x11224ce62fba3718cc70,15,33),(0x5dfc568d8e1114734d98,15,35),(0x524f12d22870c13332,15,43),(0x16368f64e1c805794e16,15,51),(0x18a081cbb2374ee6c59c,16,31),(0x2409778a547b9a557fa0,16,33),(0x22115ebe925cf9498c0,16,43),(0x2356b4870798aea95ce6,16,51),(0x247fd6902d1ed0ade66c,17,49),(0x79b68fb3320512146f6,18,50),(0x269f55fb90234f9284b0,20,35),(0xc8439b101e74d563c2,20,43),(0xfba3bd61c82ce32570,22,31),(0x111e9e2a07e2b04bf2fc,22,32),(0x3648ff8bfc7a27ba2018,23,24),(0x1848d15783f38f9c3f2,23,46),(0x22133821e795c81c157c,23,48),(0x41906739ba7f9f498378,24,24),(0x2829a4b43c8ceed54aa,24,42),(0x3fe48d2597e2d7396b0,24,48),(0x157da151404ef238d16c,25,25),(0xa53c48b7744055f283c,25,46),(0x5f9cdca99ab0d4644946,25,47),(0x269f8f79eff02263983c,26,35),(0x17c2184f1a86984c8ae,26,43),(0x271c3b8b2c9bc3e9faa8,27,36),(0x5ccf3f1e7c109e35d04,27,52),(0x3fa78cd8da1416ba6b74,28,36),(0xfb35d25eee3e531b66,28,43),(0x557e9a3e096cde8896d0,28,48),(0x12ccd506b956dabad24,29,43),(0x58423d4f60b0079964d6,29,48),(0x201a0af7ce0a0ae99f02,29,52),(0x1d19b630ad5730f8b4,30,32),(0x1d7689189b2cd93c308,31,33),(0x8a1ebce4b74e4a2d7fe,31,47),(0x5f38956446213e6d1910,31,52),(0xc905c874f4b85114734,32,32),(0x11d33da87727f50ae2914,32,34),(0x26ac71d8153e528658e,32,41),(0xc3ef368d4e0db1f594,32,43),(0x2622f68f10f143feec0a,32,47),(0x1250e11c075eaa84f6dc,33,33),(0x5c4af008f13ef33dc02a,33,48),(0x71a7f30073b9ec0d620,33,50),(0x1902cd28a1e35c21c580,33,52),(0x16ad3bc66bfec258bcf2,35,38),(0x83217f45c5992516f88,35,41),(0x4dddce29cd84d567d95a,36,38),(0x45024e51fc994706f62,36,41),(0x91d394da0eb3e89ef1e,38,46),(0xf8d3bb9e02c524aeb88,38,49),(0x718944ab85e201eddc4,38,51),(0x128582f25855473d8f18,38,52),(0xdb7170a14a6059d65c,39,43),(0x180db58eb195ac0c1248,40,40),(0xbd7b804b3f302fc967,41,43),(0x91ba7ff55cd7e1f6d24,41,51),(0x2438da9583feec61193,41,52),(0x3c4d4de7c569dc6985,42,49),(0x6b83d1370cf12f6fa4,43,43),(0x19182b673222e61d421,43,46),(0x3be8f1dd005b89def9d,43,49),(0xe9b18f8a955477088803,50,50)]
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
theorem conclusion : AffineWireTree.Solves t3966 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3966

namespace W113Vega13.C04.N3967
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3967
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3967.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xc2b2a35cfbe87c99aea18,0x21011000011,[.raw 2 0x3f75ff5 8 0x13202012f020b04]⟩,⟨2,0x1a98d488e341ed01b8258,0x112011000010,[.raw 2 0x35f5ff7 23 0x12d02052f232e012b0620021c0a180212080e78002d13]⟩,⟨2,0x15c365e60a32812ee4000,0x112011000011,[.raw 2 0x35f5ff5 23 0x12c02052f232e012b0620021c0a180212080e1e002d13]⟩,⟨2,0x73f0e72338dc14a8b2e80,0x1011010200110,[.raw 2 0x1d77fd7 31 0x1af3201c82e192d082b032a01962332221415500f280e01e1150130020004]⟩,⟨2,0x2ec39d95d4ed4a2929300,0x1011010200111,[.raw 2 0x1d77fd5 27 0x1932192f012b012a64220a180a160a150a0e0a0d32006417013002]⟩,⟨2,0x68595c7cb57048293138,0x1102100111100,[.raw 2 0x17df55f 25 0x232e012b0620021c08180212020f080e460b1e002815013202]⟩,⟨2,0x223395b9087fca6965288,0x1011012000110,[.raw 2 0x1d77fd7 15 0x1932012b0126320c19090130020004]⟩,⟨2,0xb49ddb03c1d9931f887a0,0x100102111100,[.raw 2 0x37df55f 31 0x5f30022b1520011f011b011a011913180212010f130e5a0064190132020c04]⟩,⟨2,0x11f45fc52cce9009eb040,0x1001200111000,[.raw 2 0x1f7f57f 27 0x12e02192c012b64240a20021f0c1b0219020f0a0e280732005017]⟩,⟨2,0x254f24bb6a870cc1f5ca8,0x1001200111001,[.raw 2 0x1f7f57d 34 0x12e0200046432643001af2d0b2b062604d8240a200a1f3c1b0a19320f320e03c219]⟩,⟨2,0x401a7a012971656f82560,0x1020100111101,[.raw 2 0x1fdf55d 8 0x12f020004012d02]⟩,⟨2,0x55a37bf4f384a1e4ad738,0x110211000110,[.raw 2 0x35f5fd7 34 0x6432643001af2d0b2b062604d8240a200a1f3c1b0a19320f320e03c219012e020004]⟩,⟨2,0xcf52056aa3fe88e4630,0x1001100211001,[.raw 2 0x1f5fd7d 33 0x12e02000401fa3201fa30192d0b2b062a02ac230a200a1f0a196e0f320e02ac17]⟩,⟨2,0x8d7853b74f4a2e41ec08,0x101011002010,[.raw 2 0x3775ff7 8 0x13102012f020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3967.length) := [(0x11291ce56e0b516b086ca0,0,26),(0x7d23311bf7245544e0b8,0,38),(0x519a4c05bb50841033d00,0,41),(0x112fa6cd0408544987c4a0,12,13),(0x9f26c792e605ed6009330,13,13),(0x2c2f744ce9f642228c620,13,16),(0x26144642d77fd6ff75fd0,13,22),(0x7920fc8f657cb9f0e5580,13,34),(0xa33b5329f12bd0f02e240,13,36),(0x6831464c12c28d32995a,13,43),(0x5f88038b9c7a6a0acbdc0,13,46),(0xe5a9ffb7a96c6504ecab0,14,48),(0x4fe9c553aa6da23c2d688,14,49),(0x66c9a207a5a4175a881cc,15,15),(0xdc5b2183856be96136970,15,16),(0x5f621be7a682bf550b7e0,15,25),(0x2258a8212ff2d357c6390,15,26),(0x5f007375f25c596f55220,15,31),(0xc7f42b7fa03c9716b5a80,15,33),(0x1864c33d0fea72cbe5c030,15,34),(0x50df0664c2249ed565e,15,43),(0x3787ec39c1367af5a56c0,15,48),(0x3a1d51403d78d923c33df4,15,50),(0xb830040347e0c44eb3a30,16,35),(0xb9c4022a3fe82a4fba8a,16,43),(0xb5ce995b265533f4a718,17,49),(0x89d3993c7fb4d91d03904,18,18),(0x4d5d2ae62c8734536170,18,43),(0x3acc473ba7c9028e6050,21,43),(0x7a5ba010e09dec0899300,22,36),(0xadcd16988fabf81d249c,22,43),(0xd9d2871ec1b8b2a2d9fe0,22,48),(0x1158f49c81a7a9a9274968,22,50),(0xbdd690836b0772311c7a,23,43),(0x64bb401699ebea8f57398,23,46),(0x64a49110f893bdbf3f04d0,24,34),(0x13e8e9af375b5b112f99c0,24,49),(0x36738a51422e1506b8d10,25,34),(0x7580fcd74653c9bf225e,25,43),(0x324101bf66bb57e75474b0,25,46),(0x16fee98f0f7821d63c650,25,47),(0x2d7b7509bd738d641c760,26,31),(0xd021053c122922e86da0,26,33),(0x7aba369ab125c9cd702f0,27,49),(0x932212e1725b789127930,27,50),(0xd5cfff2e79316de265c60,28,36),(0xfdd6f2acca50307b89838,28,48),(0x46d2e80b27ff8f2d5b040,28,49),(0x2375c2e0778f40298a6b30,29,36),(0x15f33146d060b5ee85eb60,29,49),(0x1ba1833c7685d7b9630bf0,29,50),(0xf4db3cd6d01b36cc107c,30,43),(0xc09bb4230da8b7c7b950,31,34),(0x126d4efb3597d0e83ecf88,31,46),(0x1c1cdd860607328ad59010,32,35),(0x56981aeae900df3aa4e,32,43),(0x15e35a97af60e5d1b785b0,32,48),(0x1813ca36c84ab94aa70e70,33,34),(0x3e41a51714879ae97f880,33,35),(0x13ac92b687cffc84055c80,33,36),(0x15e5bc343481dbbb1eeea,33,43),(0x842cc4e43706872cd3dd8,33,46),(0xe71d74bd5457e1fbe950,33,48),(0xaa04d8c498d5249f3a10,34,38),(0x8b6282a9ea8ce24b5978,34,41),(0x2d299a9c066b30151fc0b8,34,50),(0x9ee30d7a755ae87422ee8,36,38),(0x127d1cd4a67a1039b2198,36,41),(0x3ebd2d6d7dc1ba9b18160,38,46),(0xc159c64a0a6f2a50c1c8,38,49),(0x237f1fed14a1ff80910d,39,43),(0x20edadfcec804d36ac7a,41,43),(0x69ba2c40ca5db59e4aa8,41,46),(0x2db38adea70c9c395a860,41,50),(0x1d671574775ef961d84174,45,50),(0xf560ee579e81f644a9720,47,48),(0x18d74a1bcea997ec1421a0,49,49),(0x39c17eb8d93f0f03842193,50,50)]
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
theorem conclusion : AffineWireTree.Solves t3967 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3967

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve3967 : AffineWireTree.Solves t3967 goal := N3967.conclusion
theorem solve3966 : AffineWireTree.Solves t3966 goal := N3966.conclusion
theorem solve3965 : AffineWireTree.Solves t3965 goal := N3965.conclusion
theorem solve3964 : AffineWireTree.Solves t3964 goal := N3964.conclusion
theorem solve3963 : AffineWireTree.Solves t3963 goal := AffineWireTree.combine t3963 l3963 goal solve3964 solve3965
theorem solve3962 : AffineWireTree.Solves t3962 goal := AffineWireTree.combine t3962 l3962 goal solve3963 solve3966
theorem solve3961 : AffineWireTree.Solves t3961 goal := N3961.conclusion
theorem solve3960 : AffineWireTree.Solves t3960 goal := N3960.conclusion
theorem solve3959 : AffineWireTree.Solves t3959 goal := AffineWireTree.combine t3959 l3959 goal solve3960 solve3961
theorem solve3958 : AffineWireTree.Solves t3958 goal := N3958.conclusion
theorem solve3957 : AffineWireTree.Solves t3957 goal := N3957.conclusion
theorem solve3956 : AffineWireTree.Solves t3956 goal := AffineWireTree.combine t3956 l3956 goal solve3957 solve3958
theorem solve3955 : AffineWireTree.Solves t3955 goal := AffineWireTree.combine t3955 l3955 goal solve3956 solve3959
theorem solve3954 : AffineWireTree.Solves t3954 goal := AffineWireTree.combine t3954 l3954 goal solve3955 solve3962
theorem solve3953 : AffineWireTree.Solves t3953 goal := AffineWireTree.combine t3953 l3953 goal solve3954 solve3967
theorem solve3952 : AffineWireTree.Solves t3952 goal := N3952.conclusion
theorem solve3951 : AffineWireTree.Solves t3951 goal := N3951.conclusion
theorem solve3950 : AffineWireTree.Solves t3950 goal := N3950.conclusion
theorem solve3949 : AffineWireTree.Solves t3949 goal := AffineWireTree.combine t3949 l3949 goal solve3950 solve3951
theorem solve3948 : AffineWireTree.Solves t3948 goal := N3948.conclusion
theorem solve3947 : AffineWireTree.Solves t3947 goal := N3947.conclusion
theorem solve3946 : AffineWireTree.Solves t3946 goal := AffineWireTree.combine t3946 l3946 goal solve3947 solve3948
theorem solve3945 : AffineWireTree.Solves t3945 goal := AffineWireTree.combine t3945 l3945 goal solve3946 solve3949
theorem solve3944 : AffineWireTree.Solves t3944 goal := AffineWireTree.combine t3944 l3944 goal solve3945 solve3952
theorem solve3943 : AffineWireTree.Solves t3943 goal := N3943.conclusion
theorem solve3942 : AffineWireTree.Solves t3942 goal := N3942.conclusion
theorem solve3941 : AffineWireTree.Solves t3941 goal := N3941.conclusion
theorem solve3940 : AffineWireTree.Solves t3940 goal := AffineWireTree.combine t3940 l3940 goal solve3941 solve3942
theorem solve3939 : AffineWireTree.Solves t3939 goal := N3939.conclusion
theorem solve3938 : AffineWireTree.Solves t3938 goal := AffineWireTree.combine t3938 l3938 goal solve3939 solve3940
theorem solve3937 : AffineWireTree.Solves t3937 goal := N3937.conclusion
theorem solve3936 : AffineWireTree.Solves t3936 goal := N3936.conclusion
theorem solve3935 : AffineWireTree.Solves t3935 goal := AffineWireTree.combine t3935 l3935 goal solve3936 solve3937
theorem solve3934 : AffineWireTree.Solves t3934 goal := AffineWireTree.combine t3934 l3934 goal solve3935 solve3938
theorem solve3933 : AffineWireTree.Solves t3933 goal := AffineWireTree.combine t3933 l3933 goal solve3934 solve3943
theorem solve3932 : AffineWireTree.Solves t3932 goal := N3932.conclusion
theorem solve3931 : AffineWireTree.Solves t3931 goal := AffineWireTree.combine t3931 l3931 goal solve3932 solve3933
theorem solve3930 : AffineWireTree.Solves t3930 goal := N3930.conclusion
theorem solve3929 : AffineWireTree.Solves t3929 goal := N3929.conclusion
theorem solve3928 : AffineWireTree.Solves t3928 goal := N3928.conclusion
theorem solve3927 : AffineWireTree.Solves t3927 goal := N3927.conclusion
theorem solve3926 : AffineWireTree.Solves t3926 goal := AffineWireTree.combine t3926 l3926 goal solve3927 solve3928
theorem solve3925 : AffineWireTree.Solves t3925 goal := AffineWireTree.combine t3925 l3925 goal solve3926 solve3929
theorem solve3924 : AffineWireTree.Solves t3924 goal := N3924.conclusion
theorem solve3923 : AffineWireTree.Solves t3923 goal := N3923.conclusion
theorem solve3922 : AffineWireTree.Solves t3922 goal := AffineWireTree.combine t3922 l3922 goal solve3923 solve3924
theorem solve3921 : AffineWireTree.Solves t3921 goal := AffineWireTree.combine t3921 l3921 goal solve3922 solve3925
theorem solve3920 : AffineWireTree.Solves t3920 goal := AffineWireTree.combine t3920 l3920 goal solve3921 solve3930
theorem solve3919 : AffineWireTree.Solves t3919 goal := AffineWireTree.combine t3919 l3919 goal solve3920 solve3931
theorem solve3918 : AffineWireTree.Solves t3918 goal := AffineWireTree.combine t3918 l3918 goal solve3919 solve3944
theorem solve3917 : AffineWireTree.Solves t3917 goal := AffineWireTree.combine t3917 l3917 goal solve3918 solve3953
theorem solve3916 : AffineWireTree.Solves t3916 goal := N3916.conclusion
theorem solve3915 : AffineWireTree.Solves t3915 goal := N3915.conclusion
theorem solve3914 : AffineWireTree.Solves t3914 goal := N3914.conclusion
theorem solve3913 : AffineWireTree.Solves t3913 goal := N3913.conclusion
theorem solve3912 : AffineWireTree.Solves t3912 goal := AffineWireTree.combine t3912 l3912 goal solve3913 solve3914
theorem solve3911 : AffineWireTree.Solves t3911 goal := AffineWireTree.combine t3911 l3911 goal solve3912 solve3915
theorem solve3910 : AffineWireTree.Solves t3910 goal := AffineWireTree.combine t3910 l3910 goal solve3911 solve3916
theorem solve3909 : AffineWireTree.Solves t3909 goal := N3909.conclusion
theorem solve3908 : AffineWireTree.Solves t3908 goal := N3908.conclusion
theorem solve3907 : AffineWireTree.Solves t3907 goal := AffineWireTree.combine t3907 l3907 goal solve3908 solve3909
theorem solve3906 : AffineWireTree.Solves t3906 goal := N3906.conclusion
theorem solve3905 : AffineWireTree.Solves t3905 goal := AffineWireTree.combine t3905 l3905 goal solve3906 solve3907
theorem solve3904 : AffineWireTree.Solves t3904 goal := N3904.conclusion
theorem solve3903 : AffineWireTree.Solves t3903 goal := N3903.conclusion
theorem solve3902 : AffineWireTree.Solves t3902 goal := N3902.conclusion
theorem solve3901 : AffineWireTree.Solves t3901 goal := AffineWireTree.combine t3901 l3901 goal solve3902 solve3903
theorem solve3900 : AffineWireTree.Solves t3900 goal := AffineWireTree.combine t3900 l3900 goal solve3901 solve3904
theorem solve3899 : AffineWireTree.Solves t3899 goal := N3899.conclusion
theorem solve3898 : AffineWireTree.Solves t3898 goal := N3898.conclusion
theorem solve3897 : AffineWireTree.Solves t3897 goal := AffineWireTree.combine t3897 l3897 goal solve3898 solve3899
theorem solve3896 : AffineWireTree.Solves t3896 goal := AffineWireTree.combine t3896 l3896 goal solve3897 solve3900
theorem solve3895 : AffineWireTree.Solves t3895 goal := AffineWireTree.combine t3895 l3895 goal solve3896 solve3905
theorem solve3894 : AffineWireTree.Solves t3894 goal := AffineWireTree.combine t3894 l3894 goal solve3895 solve3910
theorem solve3893 : AffineWireTree.Solves t3893 goal := N3893.conclusion
theorem solve3892 : AffineWireTree.Solves t3892 goal := N3892.conclusion
theorem solve3891 : AffineWireTree.Solves t3891 goal := AffineWireTree.combine t3891 l3891 goal solve3892 solve3893
theorem solve3890 : AffineWireTree.Solves t3890 goal := N3890.conclusion
theorem solve3889 : AffineWireTree.Solves t3889 goal := N3889.conclusion
theorem solve3888 : AffineWireTree.Solves t3888 goal := AffineWireTree.combine t3888 l3888 goal solve3889 solve3890
theorem solve3887 : AffineWireTree.Solves t3887 goal := AffineWireTree.combine t3887 l3887 goal solve3888 solve3891
theorem solve3886 : AffineWireTree.Solves t3886 goal := N3886.conclusion
theorem solve3885 : AffineWireTree.Solves t3885 goal := N3885.conclusion
theorem solve3884 : AffineWireTree.Solves t3884 goal := AffineWireTree.combine t3884 l3884 goal solve3885 solve3886
theorem solve3883 : AffineWireTree.Solves t3883 goal := N3883.conclusion
theorem solve3882 : AffineWireTree.Solves t3882 goal := N3882.conclusion
theorem solve3881 : AffineWireTree.Solves t3881 goal := AffineWireTree.combine t3881 l3881 goal solve3882 solve3883
theorem solve3880 : AffineWireTree.Solves t3880 goal := AffineWireTree.combine t3880 l3880 goal solve3881 solve3884
theorem solve3879 : AffineWireTree.Solves t3879 goal := AffineWireTree.combine t3879 l3879 goal solve3880 solve3887
theorem solve3878 : AffineWireTree.Solves t3878 goal := N3878.conclusion
theorem solve3877 : AffineWireTree.Solves t3877 goal := N3877.conclusion
theorem solve3876 : AffineWireTree.Solves t3876 goal := AffineWireTree.combine t3876 l3876 goal solve3877 solve3878
theorem solve3875 : AffineWireTree.Solves t3875 goal := N3875.conclusion
theorem solve3874 : AffineWireTree.Solves t3874 goal := N3874.conclusion
theorem solve3873 : AffineWireTree.Solves t3873 goal := AffineWireTree.combine t3873 l3873 goal solve3874 solve3875
theorem solve3872 : AffineWireTree.Solves t3872 goal := AffineWireTree.combine t3872 l3872 goal solve3873 solve3876
theorem solve3871 : AffineWireTree.Solves t3871 goal := N3871.conclusion
theorem solve3870 : AffineWireTree.Solves t3870 goal := N3870.conclusion
theorem solve3869 : AffineWireTree.Solves t3869 goal := AffineWireTree.combine t3869 l3869 goal solve3870 solve3871
theorem solve3868 : AffineWireTree.Solves t3868 goal := N3868.conclusion
theorem solve3867 : AffineWireTree.Solves t3867 goal := N3867.conclusion
theorem solve3866 : AffineWireTree.Solves t3866 goal := AffineWireTree.combine t3866 l3866 goal solve3867 solve3868
theorem solve3865 : AffineWireTree.Solves t3865 goal := AffineWireTree.combine t3865 l3865 goal solve3866 solve3869
theorem solve3864 : AffineWireTree.Solves t3864 goal := AffineWireTree.combine t3864 l3864 goal solve3865 solve3872
theorem solve3863 : AffineWireTree.Solves t3863 goal := AffineWireTree.combine t3863 l3863 goal solve3864 solve3879
theorem solve3862 : AffineWireTree.Solves t3862 goal := AffineWireTree.combine t3862 l3862 goal solve3863 solve3894
theorem solve3861 : AffineWireTree.Solves t3861 goal := AffineWireTree.combine t3861 l3861 goal solve3862 solve3917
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
    have v3860 : Valid t3860 x := by
      refine push_valid 38 t2808 ⟨negLinear l2808, true⟩ x v2808 ?_
      change 0 < evalLinear (negLinear l2808) x
      rw [evalLinear_neg, e2808]
      exact neg_pos.mpr (hneg 3271 (by decide))
    have e3860 : evalLinear l3860 x = signedMass w 5436 := eval_mask w 5436 l3860 (by decide +kernel)
    have v3861 : Valid t3861 x := by
      refine push_valid 38 t3860 ⟨l3860, false⟩ x v3860 ?_
      change 0 ≤ evalLinear l3860 x
      rw [e3860]
      exact hpos 5436 (by decide)
    exact solve3861 x (fun j => hw.nonneg _) (weights_mass w hw) v3861
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := W113Vega13.PhysicalCase.solution
