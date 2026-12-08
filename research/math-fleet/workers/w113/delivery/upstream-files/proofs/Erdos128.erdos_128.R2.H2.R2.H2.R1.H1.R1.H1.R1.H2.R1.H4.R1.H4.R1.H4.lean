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
def t3968 := AffineClosure.negative t3860 l3860
def l3968 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,1,-1]
def t3969 := AffineClosure.positive t3968 l3968
def l3969 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t3970 := AffineClosure.positive t3969 l3969
def t3971 := AffineClosure.negative t3969 l3969
def l3971 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t3972 := AffineClosure.positive t3971 l3971
def l3972 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3973 := AffineClosure.positive t3972 l3972
def l3973 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t3974 := AffineClosure.positive t3973 l3973
def l3974 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3975 := AffineClosure.positive t3974 l3974
def l3975 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3976 := AffineClosure.positive t3975 l3975
def t3977 := AffineClosure.negative t3975 l3975
def t3978 := AffineClosure.negative t3974 l3974
def t3979 := AffineClosure.negative t3973 l3973
def l3979 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t3980 := AffineClosure.positive t3979 l3979
def t3981 := AffineClosure.negative t3979 l3979
def t3982 := AffineClosure.negative t3972 l3972
def l3982 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3983 := AffineClosure.positive t3982 l3982
def l3983 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t3984 := AffineClosure.positive t3983 l3983
def t3985 := AffineClosure.negative t3983 l3983
def t3986 := AffineClosure.negative t3982 l3982
def l3986 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3987 := AffineClosure.positive t3986 l3986
def t3988 := AffineClosure.negative t3986 l3986
def t3989 := AffineClosure.negative t3971 l3971
def l3989 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3990 := AffineClosure.positive t3989 l3989
def t3991 := AffineClosure.negative t3989 l3989
def l3991 : Linear 13 := ![1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t3992 := AffineClosure.positive t3991 l3991
def l3992 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3993 := AffineClosure.positive t3992 l3992
def l3993 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3994 := AffineClosure.positive t3993 l3993
def t3995 := AffineClosure.negative t3993 l3993
def t3996 := AffineClosure.negative t3992 l3992
def t3997 := AffineClosure.negative t3991 l3991
def t3998 := AffineClosure.negative t3968 l3968
end W113Vega13.C04

namespace W113Vega13.C04.N3970
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3970
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3970.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x148587a818421c1c8,0x1001200111000,[.raw 2 0x1f7f57f 30 0x12e0201af31322c012b062a0196240a203c1f3c1d141b0a0e320001fa17]⟩,⟨2,0x50c6fbdb4951d6978,0x1001100211000,[.raw 2 0x1f5fd7f 30 0x12e0201963101af2c062b062a0529322402ac233c20321f02ac0002ac15]⟩,⟨2,0xd9fb664ff7e446fd8,0x1002100111000,[.raw 2 0x1fdf57f 21 0x12e0219311e2c012b02200a1c0c1b021a0c0e3c11]⟩,⟨2,0x10d734609bd2800f08,0x1001020111000,[.raw 2 0x1f7f57f 34 0x131012e012c0601af31322c012b062a0196240a203c1f3c1d141b0a0e320001fa17]⟩,⟨2,0xcd0e8986615fe4398,0x1001010121000,[.raw 2 0x1f7777f 29 0x131012e012c0601af31012b062a32243c210a20501d0a0e320001c813]⟩,⟨2,0x2fe877532976089e4,0x1002100111001,[.raw 2 0x1fdf57d 13 0x12e020004192c012b01261907]⟩,⟨2,0x162e85bdf96ed90838,0x210100111100,[.raw 2 0x3ddf55f 8 0x13002012f020c04]⟩,⟨2,0x3607e11395f51ebb4,0x1000120111100,[.raw 2 0x1fdf55f 17 0x1431012b282408180a170a0f410d012c02]⟩,⟨2,0x1651e51b5dd36be74,0x1010100111120,[.raw 2 0x1ddf55f 32 0x193101af2e062b012901fa241421322032160a150a10320d320a01af19012f02]⟩,⟨2,0x668869f539621f24,0x1010120111100,[.raw 2 0x1ddf55f 25 0xa310f240121011d0318011701150114020f1e0a1415012f02]⟩,⟨2,0xe5d35dd58b4c6ecc,0x1012100111100,[.raw 2 0x1ddf55f 25 0x5303c2e012b02210a200c1802150c0e6e0a32003c15012f02]⟩,⟨2,0x537917ef26779440,0x1201011000011,[.raw 2 0x1f75ff5 8 0x12f020c04013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3970.length) := [(0x78bb00dacb639324,0,39),(0x51c4b5713bc15f0ac,0,41),(0x226fecd667980b324,0,42),(0x3d9331eb7b8553dd8,3,13),(0x56da08eb0d77c1e40,3,16),(0x8b05b7e085827e8c0,3,25),(0x72deddd87e1f4e67e0,3,33),(0x7706721fbfe225524,10,39),(0x3748b4c7e8c0566580,12,13),(0x1301374233a94c5cb0,12,33),(0xa82c05019f7fcc2f0,13,33),(0x6f997988d5211b844,13,47),(0x2103fd1bb9d3c8cb28,14,14),(0x3fc9a5ad913d615a,14,43),(0x164c204312ce6f5fbc,14,45),(0x1a15d77abc055e540,15,46),(0x354c34e3ccbcf460,16,22),(0xa6f22fde4cef2880,16,31),(0x149d08a40e35ea1644,16,49),(0x81265af0719ae35e,17,43),(0x1cba6bbab1698dd98,18,18),(0xd63c5b650d8ea94d8,18,33),(0x12e267cce77f448f8c,18,49),(0x6a4cd47303c72840,19,43),(0x10fba7cee13cdeeb58,19,49),(0x354c34e3ccbcf460,22,25),(0x15f5d778431fcddf58,22,36),(0x13ac96224ce420360,22,42),(0x4ab66b0a4c60d1ce,22,43),(0xf63a3b1163b67d450,22,49),(0x12fbab2c6275943104,23,49),(0x4eecfaf0ce5bc44b8,24,32),(0x1a15d77abc055e540,24,40),(0x6ff2c6df669448e0,24,42),(0x6b246bd62680f5f1e0,26,35),(0x5e22b92e7bf2d9c048,26,36),(0xbf4b079d430e130,26,43),(0x489784535ec53c7a2c,26,46),(0x167e828ba88e638470,26,47),(0xf806a110874bca430,26,49),(0x6d6681759ac52f28,27,32),(0x17ed9dc845d00c108,27,42),(0x293a11481c6bd42c88,28,36),(0x1c1d286d513bfc0ac,28,42),(0x1329e55d94e6429e6,28,43),(0x94720ac71e164bb10,29,32),(0xffbdfc71f041ab46,29,43),(0x8fe836f96123a864c,30,49),(0xc50a3957f1aaa5f8,31,31),(0x35bf18586553d1e930,31,36),(0xf17601b596c72648,32,32),(0x2b5893c3136475470,32,42),(0xaf506b51fdda98bad0,33,35),(0x8405ab9aa059cc5398,33,36),(0x2cccf54aa271b96e8,33,45),(0x5cf71cf2fc14d4d2ac,33,46),(0x350157c6d36e6a70c,34,42),(0xed7021c7e818af0e4,35,38),(0x2b60011c20ee818b4,35,39),(0x3372fe60e05690bf0,35,41),(0x4e22c576c6dc280a0,36,38),(0xf5791ada5e717d9f4,36,39),(0xb15e739b1acaee8fa,38,46),(0x5f80d6bc20d4e516a,38,47),(0x3eaa1ebc74ac1b168,39,49),(0x1a80abe369b735386,40,42),(0xd9d16a687a64e330c,41,46),(0x844e2abd443a7c856,41,47),(0x3efd0ea50de03a02,42,43),(0x290ce1b06b96b3a0a,42,46),(0x1b5dab397a3dd877,43,43),(0x1bd9ef84f3fbd74c,43,45),(0x1f84bf4070418b91b,43,46),(0x31982112d9709c5ee,43,47)]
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
theorem conclusion : AffineWireTree.Solves t3970 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3970

namespace W113Vega13.C04.N3976
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3976
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3976.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x13af4d06cb329451e20,0x200100111100,[.raw 2 0x3fdf55f 8 0x13302012c020c04]⟩,⟨2,0x695db082c3222152e8,0x112011000111,[.raw 2 0x35f5fd5 31 0x1e350f340a32412c012b0a2802210420061f021c061b0215100e551b012e02]⟩,⟨2,0x51b85f4c96e7318e98,0x1002100111000,[.raw 2 0x1fdf57f 31 0x12e021e350f340a32412c012b0a2802210420061f021c061b0215100e551b]⟩,⟨2,0x28a4d0710c805a3700,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12e0205340a24041f021b0215020d0f0d]⟩,⟨2,0xe7e38e7975198a018,0x110211000111,[.raw 2 0x35f5fd5 17 0x5340a24041f021b0215020d0f0d012e02]⟩,⟨2,0x1ef9e3b1a842f981c8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012c02]⟩,⟨2,0x53e42d0491197c0060,0x1011011200110,[.raw 2 0x1d75fd7 21 0x192d012b01260a200a1914150a14320c4b11013602]⟩,⟨2,0xc4abe85cc41aef698,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13502012c022404]⟩,⟨2,0x2063ad690daafba8e0,0x1002010111100,[.raw 2 0x1ff755f 6 0x13502013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3976.length) := [(0x140c004d6926b60c220,3,12),(0x6267d84c51197ec7c40,3,13),(0x28856f994724f43cc00,3,18),(0xd0e5dbf6bcd2fb2fc,3,43),(0x6faa261599a51169a0,7,22),(0x214e6be44c60531b0c0,10,31),(0x48eee6902b1da3623a0,10,45),(0xcd9976d8e4be7c7d60,12,33),(0x4a12f71a0dee0bfc60,13,13),(0x1120e105d49daf58a,13,43),(0x1d7765cc2d594932078,13,46),(0x86a375ec9e0c8531d0,13,50),(0x384874a18aab17ef40,14,14),(0x6d3132cbd88c47f02,16,43),(0x70285805a768095a0,16,50),(0xbf11dd9f0b204933e,18,43),(0x226f579a49a1c2e818,18,46),(0x579d4484faef355450,20,45),(0x2ee2f4f66b78338a70,21,40),(0x1100e26d7189e6f8be0,22,24),(0x83f5dd556953d584a0,22,31),(0xf5974f1666b9adb840,22,32),(0x30649e337badd1a3820,22,36),(0x1625b2180efa3995c8,22,43),(0x14963128ed2e5b2f7d0,22,50),(0x17b2058132a09c42760,22,53),(0x742627a584dbeb8030,22,54),(0x42c4d1bdf38832c24d0,23,46),(0xe4513439829d0379d8,23,54),(0x27a2596cc1c1be71da0,24,35),(0x98c1ff0f40281ae2ae0,24,36),(0x2978c5571c58d4d8b50,24,45),(0x1582684889ce214df0,24,47),(0x6360ca1c5a7a669ed0,24,52),(0xf89f9160eb7229dc70,24,54),(0x431db58181e409a080,25,25),(0x22c31600311f7c27380,25,36),(0x1256f9bde7e1d7e15c,25,43),(0x44784f746dcae657810,25,45),(0x27909a081d29c2f29f0,25,50),(0x28b83b0128de0dc94,26,43),(0x7b691bf43c438c81c8,26,54),(0x7d2f34844e9096b9a,28,43),(0x8331261bbb9d11ad60,29,36),(0x169ea7ec22301a2c280,29,45),(0x1a0c54adbb9ecd2800,30,54),(0x2da2a66800fc4b7e0,31,32),(0xadf28b1577a8490960,31,35),(0x931bfd48b516750e70,31,36),(0xe6cb6348809d99a210,31,45),(0x9b8342cb3574c9e9c0,32,32),(0x181b55441d973e01b20,32,35),(0x369806da95443089120,32,36),(0x30ed4316f4c427e10,32,39),(0x7e5a4c7e5d5901186,32,43),(0x6d7ee4eb99926a0930,32,45),(0x24b20ba4c066b6ffa50,32,46),(0x34a03267400def0400,32,47),(0x353c573d88912b1a68,32,54),(0x1725ed38245a63bede0,33,35),(0x6aac8f40307d9d30430,33,36),(0xcd762a2a854ad68450,33,45),(0xcd6fa926faf129028,33,46),(0x3065be1dcb3356615f0,35,40),(0x368c58426bc800061f8,36,40),(0x36910deba8d9a083e8,36,50),(0x18ccebf2b83ceb950,39,43),(0x1422066b5314eb8dc20,40,40),(0x15532f37d51d3bdac8,41,50),(0x1131ff57bdf45578b8,41,54),(0x5f4c3c7ee487ef858,42,54),(0x44b9bff0a239ddebb5,43,46),(0x28754f8a00629a79d,43,54),(0x29f59469b36a38b30b0,45,50),(0x2b97c68383cc57f57f8,46,46),(0x28601b83840d8d99e6c,46,53),(0x5bea9e5ce588423038,47,52),(0x10cf47ab1dc3ace0ff0,47,53),(0x150fc72ad455cc7aa8c,50,54),(0x104ec07d440d0ea09f0,52,52),(0xf2b79468ea57191ce0,52,54),(0x100fa1f8507529dad24,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3976 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3976

namespace W113Vega13.C04.N3977
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3977
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3977.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3ff79,0x200100111100,[.raw 2 0x3fdf55f 8 0x13302012c020c04]⟩,⟨2,0x33c90,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1360132012f06013302]⟩,⟨2,0x3b56b,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012c02]⟩,⟨2,5219,0x1011011200011,[.raw 2 0x1d75ff5 18 0x1360132012f012e012c022402230e013302]⟩,⟨2,93851,0x100100210100,[.raw 2 0x37dfddf 20 0x1340201360132012f012e012c02240223020310]⟩,⟨2,6587,0x1002100111000,[.raw 2 0x1fdf57f 31 0x12e021e350f340a32412c012b0a2802210420061f021c061b0215100e551b]⟩,⟨2,83571,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12e0205340a24041f021b0215020d0f0d]⟩,⟨2,17664,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13502012c022404]⟩,⟨2,40213,0x1001020111101,[.raw 2 0x1f7f55d 12 0x1350132012f06012d022404]⟩,⟨2,35723,0x112011000111,[.raw 2 0x35f5fd5 31 0x1e350f340a32412c012b0a2802210420061f021c061b0215100e551b012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3977.length) := [(8667,0,0),(16132,0,1),(16256,0,2),(16291,0,3),(16002,0,4),(16432,0,5),(15727,0,6),(16738,0,7),(16432,0,8),(16416,0,9),(16472,0,10),(15801,0,11),(16985,0,12),(0x10d74a,0,23),(20853,0,50),(0x1e75c9,0,54),(8691,1,1),(16568,1,2),(16094,1,3),(16659,1,4),(15970,1,5),(15332,1,6),(16658,1,7),(16093,1,8),(15978,1,9),(16360,1,10),(15940,1,11),(15763,1,12),(8500,2,2),(16005,2,3),(15580,2,4),(16106,2,5),(17061,2,6),(15598,2,7),(16137,2,8),(16259,2,9),(15924,2,10),(15983,2,11),(16513,2,12),(8164,3,3),(16428,3,4),(16336,3,5),(16467,3,6),(16245,3,7),(16298,3,8),(16320,3,9),(16340,3,10),(16344,3,11),(0x2dd90,3,12),(0x80bb7,3,13),(0x5a93c,3,15),(0x503da,3,18),(0x56df0,3,19),(0x74475,3,23),(0x1fb4c,3,33),(10863,3,38),(0x5c872,3,50),(0x60b6d,3,52),(8652,4,4),(16223,4,5),(15240,4,6),(17015,4,7),(16278,4,8),(16079,4,9),(16691,4,10),(16437,4,11),(15574,4,12),(0x508b11,4,36),(8186,5,5),(16486,5,6),(16236,5,7),(16355,5,8),(16338,5,9),(16328,5,10),(16284,5,11),(16433,5,12),(7908,6,6),(16418,6,7),(16509,6,8),(16533,6,9),(15812,6,10),(17183,6,11),(16465,6,12),(0x25d18b,6,47),(8150,7,7),(16170,7,8),(16161,7,9),(16598,7,10),(15778,7,11),(16263,7,12),(0x5ec4ff,7,36),(8147,8,8),(16335,8,9),(16254,8,10),(16256,8,11),(16462,8,12),(8164,9,9),(16227,9,10),(16327,9,11),(16467,9,12),(8173,10,10),(16316,10,11),(16225,10,12),(0x6ed388,10,35),(0x4ccd8c,10,36),(0x1cf38c,10,40),(8266,11,11),(16073,11,12),(8501,12,12),(0x135ada,12,46),(30612,14,43),(5578,18,43),(8511,21,43),(0x1dff1,22,23),(0x1e2bf,22,24),(40706,22,31),(0x3d2be,22,33),(0x21298,22,40),(42905,22,43),(0x7d46b,22,45),(0x3feb8,22,53),(78665,22,54),(11492,23,43),(0x37cf2,23,46),(0x9ca92,23,50),(0x56552,24,35),(0xf57bb,24,46),(0x12e52b,25,46),(0xcd11d,25,47),(54555,32,36),(0x231d3,32,40),(47845,32,43),(0x191b1,32,46),(0x39fd4,32,47),(0x11ec2a,33,46),(444,33,47),(0x3bf7f,34,52),(0x25bc4f,35,36),(0x1ebd56,35,40),(93785,35,43),(0x1d1399,35,48),(0x2c04f5,35,50),(0x7a08d,35,52),(0x333b4b,35,53),(0x3cad2b,36,36),(13,36,39),(0x4c94fd,36,40),(0x59fb4,36,43),(0xf16ab,36,45),(0x6e1b9e,36,48),(0x3af857,36,53),(0x1be23a,40,45),(0x35d58,40,49),(186,43,43),(68836,43,46),(71368,43,47),(0x1a206f,45,53),(0x4aef1,46,46),(0x54d4b,46,50),(0x165d14,46,52),(0x12f6c9,46,53),(0xd8d84,47,50),(0x1bb72,47,53),(97430,49,53),(0x357d6,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(168,![0,26,-25,1,40,-5,-26,19,-4,-9,16,-8,-21]),(8682,![0,0,0,1,2,-2,-1,0,-2,-2,-2,4,4]),(652,![21,18,-17,-9,19,-1,40,-29,-12,-6,-10,-22,10]),(0x2ad12,![0,2,-2,0,4,-1,-2,0,-2,-2,1,2,1]),(2606,![3,1,-22,0,15,-4,40,-14,1,1,22,-19,-2]),(2447,![40,4,-1,-3,-6,3,-10,9,2,2,4,-23,25])]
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
theorem conclusion : AffineWireTree.Solves t3977 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3977

namespace W113Vega13.C04.N3978
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3978
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3978.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x28ac3bef338a6a951e6f0c8,0x200100111100,[.raw 2 0x3fdf55f 8 0x13302012c020c04]⟩,⟨2,0x3298affc90df2395ef9908,0x1200100111100,[.raw 2 0x1fdf55f 8 0x133020c04012c02]⟩,⟨2,0x24345a8126730b5c50afd4,0x1002100111100,[.raw 2 0x1fdf55f 25 0xf331932502e022b0f280620041c14180411160e7315012c02]⟩,⟨2,0x143fa9b0fb2ed78c9f5d800,0x110201000110,[.raw 2 0x35fdfd7 17 0x1935012b012619070132012f012e020708]⟩,⟨2,0x1048b968bf3f9ce98b196b4,0x110201000111,[.raw 2 0x35fdfd5 32 0x733523342832032b1e28012604200e1f041b021702111e0e01a019012e020704]⟩,⟨2,0x103a2505e1269f876c73d88,0x1201011000011,[.raw 2 0x1f75ff5 8 0x12f020c04013002]⟩,⟨2,0xc5b97f2a44a5771372e12c,0x112011000011,[.raw 2 0x35f5ff5 25 0x12c020f331932502e022b0f280620041c14180411160e7315]⟩,⟨2,0x108b15375642d801bff5f4,0x1001210110100,[.raw 2 0x1f775df 17 0x535053406180215020d0a0b0135020304]⟩,⟨2,0x7e58d8b70759a248028ca0,0x1002100111000,[.raw 2 0x1fdf57f 23 0x12e021932192f372c012b0c20021b021a0a180c0e3c13]⟩,⟨2,0x5d5a4f779fc3cb7d2b07f2,0x1001210111001,[.raw 2 0x1f7757d 17 0x132012f012e0207081935012b01261907]⟩,⟨2,0x73b24d2d7e2cc229998040,0x110201001011,[.raw 2 0x35fdf75 17 0x1350203040535053406180215020d0a0b]⟩,⟨2,0xabeddde4c71bb968299b2,0x110101001021,[.raw 2 0x35ddf7d 33 0x1350203040196344b2e4b2d102b04290726281a5a193c183c161e0f3c0d03db19]⟩,⟨2,0x6c780376548b31cb73b0a,0x100100210100,[.raw 2 0x37dfddf 21 0x134020535052d02200219021704160a0c0a030a11]⟩,⟨2,0x42f5fa6aba3f1914dc88ee,0x1001010110120,[.raw 2 0x1f775df 33 0x196344b2e4b2d102b04290726281a5a193c183c161e0f3c0d03db190135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3978.length) := [(0x8e3a8b1f689f450e351410,0,42),(0xa2a4ae6662e7f78601a7320,3,13),(0x5ef010bdef5f9faad3dda4c,3,17),(0x53c9b58b8beb64e653b367c,3,33),(0x76553aef8fba933fa1acf8,3,38),(0x14684e206a2a9ec9ebc8ba8,12,13),(0x377299394dc8d51bb6974c,12,18),(0x18585aa3ef28feff1d28490,13,13),(0x59c5cd3f7790f56186537c,13,14),(0x1304d91f943a984b36abb0,13,43),(0x8eacf3282de2bb8727e7dc,13,46),(0x23346f984f0308c4404cb4e,13,53),(0xbf10fc4438b6e31eefc1d8,14,14),(0x55084d611d22aea806fffc,14,22),(0x3c4a45c3da53dde3bdc2dca,14,46),(0xc35ada208fbed767619ee0,14,47),(0x7aed5e8f14ecacc38a2308,15,26),(0x1e65a19986fd8f8cae07b8,15,31),(0x24ba97606d706e03d69f36,15,51),(0x1469465521585356d706ae,16,43),(0x52927b32b9098a7198c776,16,50),(0x2386eb4bf7f254e926cef6,17,46),(0x1a692c2028651243d14eaa,18,43),(0x6f3e38fecdf83b6a097bde,18,51),(0x7cc853ee5dae9706c4d804,21,24),(0x5feb3e5e33915762ddd1bc,21,45),(0x1894e2c97a3e5af8cc2116,21,52),(0x8c3dfda6ab126f76adf40,22,24),(0x78f7c5ddc62a1222743798,22,25),(0x128a4c3568163faf17f1750,22,31),(0x17661bca8c9ef23e68bca2,22,50),(0x4c29f0eae5ed532011f038,22,52),(0x11d13d90c12c59305b15634,23,45),(0x46f0a9c027a050450df614c,23,46),(0xaeb30b2f22874421975dd2,23,52),(0x4afd9ebb66e707d0a56608,24,24),(0x13d45489249778c1660038,25,28),(0x8d23974cc4dd09e9208b48,25,29),(0x10ccccc790f4588d06fd4c0,25,32),(0x29e1e8477e7017620700cf8,25,35),(0xc472d7ad29c0b0a62106e4,25,40),(0xc700c294fddd0023744168,25,45),(0x227675a01d6f21898519df0,25,46),(0x1a8fe2df28f4d2eb26b557c,25,53),(0x87dfea169e129ec50af80c,26,35),(0x1f008274e9fcb4e2b1672aa,26,50),(0xdf09fe9792d87791b3c484,28,36),(0xe38768a9e280b00060df74,29,45),(0x36668b5e023db3448e3880,29,47),(0x28a3c9ce115181c926b062,29,53),(0x7243736fcddf583254d654,30,32),(0xbdbb38063584f276abe28c,31,45),(0x11a4fb6691bd74b0a58e10c,32,32),(0xc4107149514d946201d5810,32,34),(0x98e14743bc2d8256922a8a,32,40),(0x119587c2253001abb22152,32,43),(0x1b76b885b919088e21affa,32,45),(0x518d35303a96a4cdac8542e,32,46),(0x1011021d0d9c839d32248d2,32,53),(0x79b9c533abccfafb91c96d0,33,35),(0xa9289f62b9764cde22e6f86,33,53),(0x247b098f1e1e5333bd0b64,35,41),(0xaf08607e71c2e1a57a7b12,35,43),(0x6731a4239cfc1e28574c8a,36,38),(0x56c4f04c9c4ca05bf44867,38,45),(0x2a96d6145ac181c33a1ad0,38,46),(0x7646854e4a4f7e3b8514ff,38,53),(0x3814b6db601645e01580e,39,43),(0x25131e5c43277403b26a99,39,50),(0x3ef2e592723576dcac18f0,40,53),(0x18a60f87f1ab240c3311bb,42,47),(0xeffbcfc82d10365824c7a,42,52),(0x532a27cb59c3d22d98deb,43,43),(0x4feeeb707683173b0eb5c8,43,45),(0x4b50f33475d549240711e8,43,46),(0x411ee29aa7906c9571dd8,43,48),(0xf26ad0ab303eb10b89e90,43,52),(0x63ec6ac7fdcedf3af71f93,43,53)]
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
theorem conclusion : AffineWireTree.Solves t3978 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3978

namespace W113Vega13.C04.N3980
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3980.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,20032,0x1200100111100,[.raw 2 0x1fdf55f 8 0x133020c04012c02]⟩,⟨2,0x44ead,0x200100111100,[.raw 2 0x3fdf55f 8 0x13302012c020c04]⟩,⟨2,0x2b9d4,0x1002100111100,[.raw 2 0x1fdf55f 25 0xf331932502e022b0f280620041c14180411160e7315012c02]⟩,⟨2,73644,0x1201011000011,[.raw 2 0x1f75ff5 8 0x12f020c04013002]⟩,⟨2,0x20ee4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013302]⟩,⟨2,0x2c515,0x1011011200011,[.raw 2 0x1d75ff5 19 0x5340f2e0f2c1e2414230815020d190f013302]⟩,⟨2,43617,0x1012100111100,[.raw 2 0x1ddf55f 25 0x64324b2e322d032b03260a1d0a1c0a180a160a0e7d15012f02]⟩,⟨2,19352,0x1002100111000,[.raw 2 0x1fdf57f 23 0x12e021932192f372c012b0c20021b021a0a180c0e3c13]⟩,⟨2,66018,0x112011000111,[.raw 2 0x35f5fd5 23 0x1932192f372c012b0c20021b021a0a180c0e3c13012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3980.length) := [(5037,0,0),(9785,0,1),(9731,0,2),(9868,0,3),(9825,0,4),(10027,0,5),(0x83b054,0,6),(10075,0,7),(9995,0,8),(10071,0,9),(10065,0,10),(9999,0,11),(0x62ffd,0,12),(0x65a3d,0,13),(5301,1,1),(9153,1,2),(9910,1,3),(11393,1,4),(9635,1,5),(8936,1,6),(9918,1,7),(9506,1,8),(9452,1,9),(10100,1,10),(10049,1,11),(9946,1,12),(5300,2,2),(10908,2,3),(9490,2,4),(9620,2,5),(10359,2,6),(9469,2,7),(10087,2,8),(9863,2,9),(9169,2,10),(10022,2,11),(9893,2,12),(5409,3,3),(9345,3,4),(9248,3,5),(10130,3,6),(9352,3,7),(9544,3,8),(9830,3,9),(9197,3,10),(10905,3,11),(10572,3,12),(0x7934d,3,32),(5647,4,4),(9432,4,5),(9090,4,6),(9743,4,7),(9142,4,8),(9354,4,9),(10215,4,10),(10422,4,11),(10413,4,12),(0x28159,4,35),(0x56a41c,4,36),(0x455d5,4,45),(5418,5,5),(10020,5,6),(10601,5,7),(10576,5,8),(10355,5,9),(10527,5,10),(8939,5,11),(9149,5,12),(5571,6,6),(9796,6,7),(10273,6,8),(10193,6,9),(9676,6,10),(9892,6,11),(10074,6,12),(5228,7,7),(10337,7,8),(10271,7,9),(10538,7,10),(9229,7,11),(9330,7,12),(0x276f86,7,36),(5258,8,8),(10317,8,9),(10127,8,10),(9155,8,11),(9393,8,12),(5138,9,9),(10085,9,10),(9618,9,11),(9715,9,12),(5387,10,10),(9445,10,11),(9414,10,12),(0xd1893,10,52),(5798,11,11),(11109,11,12),(5576,12,12),(0x29e661,12,46),(0x21085,13,22),(74782,13,36),(0xb6d8d,13,46),(0xd3046,13,47),(0xcfb9d,13,52),(0xd720c,14,47),(0x420d0,14,50),(0x403ab,14,52),(0x1df55,15,50),(0x3e303,16,50),(30679,17,47),(17524,18,50),(3061,21,43),(8761,21,47),(0x41801,21,50),(0x30d3d,22,23),(0x4ed7b,22,24),(204,22,43),(0x65438,22,53),(25995,23,43),(0x2cbe3,23,44),(0x261856,23,46),(0x20f04,23,50),(0x31c32,23,52),(0x27220,24,35),(0x16444a,24,36),(14826,24,46),(0xc2243,24,47),(0x248cc,24,49),(12128,24,52),(0x8b2c0,25,44),(81972,25,47),(20545,25,50),(0x1c033,26,47),(0x439ed,29,36),(0x27eb8,29,52),(0x258f2,31,52),(0x73b3b,32,36),(66987,32,40),(81561,32,43),(0x91e1d,32,46),(0x62545,32,47),(0x2e37f,32,52),(0x2bb20,33,35),(0x3b11f,33,47),(0x248811,35,40),(46552,35,43),(0x8a2cd,35,51),(0x10f22b,35,53),(0x2a6b68,36,40),(19520,36,43),(0x49effa,36,44),(0x1ff32a,36,50),(0x2a9dd8,36,53),(0x104e81,40,49),(5300,42,43),(0x2958b,43,46),(31008,43,47),(0x2719a,43,52),(0xd20b3,44,52),(0x12d393,46,51),(0x15a989,46,53),(0x4ad13,49,53),(0x5893f,50,52),(0x9fd1b,50,53),(0x5b4e2,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(5041,![0,3,-3,0,4,0,-2,3,0,-2,1,-1,-2]),(76,![0,7,-2,25,17,-23,-13,-13,-20,-9,-10,40,25]),(1935,![0,24,-23,-20,40,-6,-12,-1,-12,-12,11,2,10]),(465,![0,7,-10,-1,10,7,30,-30,10,10,19,-22,-40]),(470,![0,22,-27,-21,12,24,-40,27,5,5,32,-20,-32]),(4461,![0,37,27,-7,-14,-10,-40,0,-4,-4,-30,-12,20])]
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
theorem conclusion : AffineWireTree.Solves t3980 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3980

namespace W113Vega13.C04.N3981
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3981
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3981.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x6c53f,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013302]⟩,⟨2,52059,0x1200100111100,[.raw 2 0x1fdf55f 8 0x133020c04012c02]⟩,⟨2,23994,0x1201011000011,[.raw 2 0x1f75ff5 8 0x12f020c04013002]⟩,⟨2,76456,0x1001011200011,[.raw 2 0x1f75ff5 35 0x2ac3502c53403c22f0d2b082a04d82407b6230a19018217321502ac0c06a017013002]⟩,⟨2,0x23195,0x1002100111100,[.raw 2 0x1fdf55f 25 0xf331932502e022b0f280620041c14180411160e7315012c02]⟩,⟨2,17843,0x112011000011,[.raw 2 0x35f5ff5 25 0x12c020f331932502e022b0f280620041c14180411160e7315]⟩,⟨2,31744,0x1001011200010,[.raw 2 0x1f75ff7 23 0x19351934192f012b012632243223190f01320130012f06]⟩,⟨2,13748,0x1211011000010,[.raw 2 0x1d75ff7 12 0x12d020c0401330132012f06]⟩,⟨2,0x1bce3,0x110100211100,[.raw 2 0x35dfd5f 35 0x1300202ac3502c53403c22f0d2b082a04d82407b6230a19018217321502ac0c06a017]⟩,⟨2,56782,0x110100211101,[.raw 2 0x35dfd5d 23 0x1320130012f0619351934192f012b012632243223190f]⟩,⟨2,26006,0x112011001111,[.raw 2 0x35f5f55 21 0x52f052c0221022002180216020e0a030a11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3981.length) := [(16316,0,0),(32974,0,1),(32895,0,2),(32554,0,3),(32558,0,4),(32571,0,5),(32590,0,6),(32595,0,7),(32562,0,8),(32616,0,9),(32507,0,10),(32531,0,11),(32611,0,12),(10866,0,38),(15686,1,1),(31269,1,2),(33650,1,3),(32908,1,4),(33459,1,5),(33606,1,6),(32291,1,7),(32662,1,8),(32908,1,9),(32799,1,10),(32959,1,11),(32761,1,12),(15959,2,2),(32549,2,3),(33103,2,4),(32411,2,5),(32080,2,6),(33942,2,7),(33312,2,8),(33120,2,9),(33200,2,10),(33228,2,11),(33612,2,12),(16691,3,3),(33406,3,4),(32792,3,5),(33177,3,6),(31331,3,7),(31555,3,8),(32081,3,9),(32331,3,10),(32989,3,11),(32345,3,12),(16321,4,4),(32443,4,5),(33160,4,6),(31631,4,7),(32190,4,8),(32640,4,9),(31725,4,10),(32919,4,11),(32931,4,12),(0x2cdbe,4,22),(0x2da807,4,34),(0x529ab3,4,36),(16577,5,5),(32990,5,6),(32100,5,7),(32826,5,8),(32362,5,9),(32466,5,10),(31814,5,11),(31594,5,12),(16612,6,6),(31582,6,7),(32379,6,8),(32319,6,9),(32421,6,10),(32157,6,11),(31692,6,12),(0x3dab66,6,51),(17112,7,7),(33229,7,8),(32926,7,9),(32910,7,10),(32640,7,11),(33334,7,12),(16320,8,8),(32599,8,9),(33713,8,10),(32403,8,11),(32217,8,12),(16333,9,9),(33003,9,10),(32671,9,11),(32624,9,12),(15913,10,10),(31622,10,11),(32442,10,12),(16626,11,11),(33722,11,12),(16991,12,12),(0x1a3b1,12,43),(0x28475d,12,46),(0x1fe686,12,50),(0x77e32,12,51),(0x24030,13,22),(0xffda2,13,47),(0xc671e,13,52),(0xa86f1,13,53),(44339,14,43),(0x5ed88,14,50),(0x34729,14,52),(0xb9e74,14,53),(0x93f9c,15,50),(0x32867,15,53),(0xe5b91,17,47),(0x4fbff,17,52),(28524,18,43),(7839,18,47),(0x87924,18,50),(13320,19,47),(0x2cd19,19,52),(24249,20,52),(0x102662,21,47),(0xacf54,21,52),(0x2db24,22,24),(56966,22,25),(50383,22,43),(47326,23,43),(6850,23,44),(65242,23,46),(0x64138,23,47),(0xa0a17,23,50),(0x2ce59,23,52),(0x270565,23,53),(0x72e39,24,34),(0x37875,24,36),(15157,24,43),(0x2e8ce,24,49),(0x13560c,24,52),(0x1da95,25,47),(0xa5f0b,25,52),(0x7d22e,26,36),(0xb68d7,26,47),(42675,26,52),(0x1a90e,27,47),(77193,28,47),(0x21a08,30,47),(59361,31,40),(0xd1342,31,50),(0x137906,31,52),(62718,32,32),(0xb447b,32,40),(71048,32,43),(0x249d9,32,46),(0x2e8b8,32,53),(0x2451b,33,35),(0x70fa8,33,47),(32059,35,43),(0x1b32e4,35,46),(0x31787f,35,50),(0x38cf4,35,53),(0x11a20f,36,40),(0x46f1a,36,43),(0x5793a4,36,44),(0x2d9b1b,36,48),(0x1bdd93,36,53),(0x44f0a,40,49),(4119,43,43),(0x36359,43,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(32103,![0,2,-2,0,4,0,-2,3,0,-1,1,-1,-2]),(643,![0,1,-11,-4,-20,31,23,-13,9,-2,13,-31,-40]),(52,![0,20,-22,40,21,6,16,-36,-17,-13,-30,7,-2]),(1194,![0,22,-16,-1,40,-18,-25,11,-8,-10,8,15,8]),(2927,![0,7,-8,12,22,-3,27,-40,-12,6,4,-2,-18]),(2463,![0,6,-9,23,1,-10,-4,-5,18,3,-40,-7,10])]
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
theorem conclusion : AffineWireTree.Solves t3981 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3981

namespace W113Vega13.C04.N3984
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3984.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x25f43,0x2011011000011,[.raw 2 0x3d75ff5 10 0x1330201350134012e06]⟩,⟨2,0x4e4c1,0x1021011000011,[.raw 2 0x1f75ff5 6 0x13302013002]⟩,⟨2,25656,0x1011012000011,[.raw 2 0x1d77ff5 23 0x133020f350f34142f0f2e012b102008170212020f2813]⟩,⟨2,0x1c4c4,0x1012011000011,[.raw 2 0x1df5ff5 28 0x133024b344b30642f642e042b04260a1d0a1c0a180a160a0e019617]⟩,⟨2,15888,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350134012e06012c02]⟩,⟨2,0x28b9d,0x1002100111100,[.raw 2 0x1fdf55f 27 0x4b34643202de2e0b2b4b2806260a1c32180a11460e03db15012c02]⟩,⟨2,38940,0x112011000011,[.raw 2 0x35f5ff5 27 0x12c024b34643202de2e0b2b4b2806260a1c32180a11460e03db15]⟩,⟨2,0x1f5ef,0x110100211100,[.raw 2 0x35dfd5f 39 0x13002193503903303902f02932e102b0b2a04a624089a230a1901a0170a160a1201c80c06b91b]⟩,⟨2,28064,0x110100211101,[.raw 2 0x35dfd5d 40 0x13401320130012c02097d3502c53302c52f02de2e192d072b022a03c22404a6234620461802c517]⟩,⟨2,4073,0x1001000111121,[.raw 2 0x1f7f55d 31 0x23321e2f462e022b46230e21021c121a021604120e0e020d5519012d022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3984.length) := [(22482,0,0),(44872,0,1),(44906,0,2),(45028,0,3),(45073,0,4),(45055,0,5),(44950,0,6),(44997,0,7),(45025,0,8),(45012,0,9),(45011,0,10),(44982,0,11),(45034,0,12),(0x11c144,0,18),(0x55cba,0,22),(0x2f87e2,0,23),(0x19cc94,0,53),(22967,1,1),(45338,1,2),(44755,1,3),(45117,1,4),(44785,1,5),(45318,1,6),(44185,1,7),(44611,1,8),(44728,1,9),(45077,1,10),(44880,1,11),(44458,1,12),(22956,2,2),(44804,2,3),(44372,2,4),(44495,2,5),(44493,2,6),(45561,2,7),(45151,2,8),(44813,2,9),(44487,2,10),(45097,2,11),(45296,2,12),(22543,3,3),(45075,3,4),(45112,3,5),(45023,3,6),(45045,3,7),(45050,3,8),(45049,3,9),(45020,3,10),(45016,3,11),(45050,3,12),(0x24b50,3,13),(0xfcfdc,3,14),(0xb6795,3,15),(0x30ad4,3,16),(0x42792,3,22),(0x8aaf7,3,28),(0x69ccc,3,34),(14237,3,46),(0x11a4cb,3,48),(22851,4,4),(45150,4,5),(45511,4,6),(44227,4,7),(44639,4,8),(44997,4,9),(45372,4,10),(45078,4,11),(44748,4,12),(0x7a40e,4,22),(0xaa077,4,34),(0x1ea044,4,36),(0x2e7350,4,47),(22704,5,5),(45381,5,6),(44657,5,7),(45007,5,8),(45104,5,9),(45329,5,10),(44797,5,11),(44615,5,12),(22803,6,6),(43955,6,7),(44656,6,8),(44950,6,9),(45486,6,10),(44733,6,11),(44265,6,12),(23308,7,7),(45604,7,8),(45156,7,9),(44330,7,10),(45252,7,11),(46079,7,12),(0x4d137,7,34),(0x2f092a,7,36),(22639,8,8),(45095,8,9),(44784,8,10),(44981,8,11),(45283,8,12),(22539,9,9),(44993,9,10),(44982,9,11),(45093,9,12),(22702,10,10),(44827,10,11),(44535,10,12),(0x2a9ab7,10,36),(22591,11,11),(45397,11,12),(23004,12,12),(78542,13,22),(0x47aea,13,46),(0x28a37,13,47),(5366,14,43),(0x626a8,15,52),(72344,16,50),(78575,16,52),(0x74729,17,47),(95192,18,43),(0x6dcb1,18,46),(0x1a0bc,18,50),(0x659be,18,52),(0x71334,19,47),(0x5e78c,19,51),(0x2c8ac,20,47),(6843,21,47),(0x9a4a6,21,51),(0x2a8f5,22,24),(31546,22,26),(43872,22,43),(24456,23,43),(19709,23,44),(0x2ce083,23,46),(0x380bc,23,48),(0xb92dc,24,34),(0x6dddb,24,36),(41272,24,43),(0x1c5ab,24,46),(0x639b1,24,47),(41808,24,49),(0x45261,26,34),(0x73219,26,36),(0x36f6a,26,47),(0x322f9,31,40),(6636,31,43),(0x78895,31,51),(0xd765b,32,40),(39810,32,43),(0x1dc4e,33,35),(0x363e9,33,40),(0x1cf512,35,44),(0x1bf370,35,48),(0xa134f,35,50),(0x39509,36,43),(0x36762b,36,44),(0x69cd88,36,48),(0x11e8d0,36,50),(0x83c9f,37,52),(0xe5c2f,40,45),(0x1a212,40,49),(4375,42,47),(1034,42,51),(4780,43,43),(67769,43,46),(0x11713b,46,46),(0x92dd7,46,52),(0x34b0bd,46,53),(0x4edd7,47,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(679,![0,0,9,0,17,-27,-19,15,-7,-4,-13,27,40]),(0x1babf,![0,3,-2,0,4,-2,-4,2,0,-1,2,2,0]),(1477,![0,16,-19,0,24,8,25,-40,-16,-3,18,-4,-22])]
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
theorem conclusion : AffineWireTree.Solves t3984 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3984

namespace W113Vega13.C04.N3985
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3985
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3985.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x6a150d31049403bbb08,0x1021011000011,[.raw 2 0x1f75ff5 6 0x13302013002]⟩,⟨2,0xc374aed84265eabc8c,0x1012011000011,[.raw 2 0x1df5ff5 30 0x13302193502933401af3002ac2f02ac2e0c2b1126321d32160a0e03c215]⟩,⟨2,0x4040423c0eec65a41d2,0x1011011000021,[.raw 2 0x1d75ffd 30 0x13302233450307d2f7d2e052b1424142320210e201c191c10120f01a019]⟩,⟨2,0x2fb6ffeeade99bb400c,0x1211011000010,[.raw 2 0x1d75ff7 8 0x12d020c04013402]⟩,⟨2,0xafb59cf92e5185c5cc8,0x1001011200011,[.raw 2 0x1f75ff5 34 0x1963301912f5f2e062b042a01be2403862302193c17021202105a0c02ac19013002]⟩,⟨2,0x3f3f1fa0ce80c96a99e,0x100100111102,[.raw 2 0x37df55f 6 0x13402013302]⟩,⟨2,0x4429371369ce8f7213a,0x101011000021,[.raw 2 0x3775ffd 30 0x12f022d3373327d2e502d052b1424142320210e201c191c10120f01a019]⟩,⟨2,0x77fc212be2411e3226e,0x120100111100,[.raw 2 0x37df55f 6 0x13002013302]⟩,⟨2,0x11b0e6fa9b7a2450e82,0x102011000011,[.raw 2 0x37f5ff5 26 0x12f02193501c83201af2e322d072b0c26321d32160a0e02c513]⟩,⟨2,0x1af454b8cbba4a8fb0,0x1102011000011,[.raw 2 0x17f5ff5 17 0x12f020c0419351932192d012b0126190b]⟩,⟨2,0xfd875871cbb3e16896,0x1201011000011,[.raw 2 0x1f75ff5 8 0x12f020c04013002]⟩,⟨2,0x18283c7ca506c40d9c6,0x1001011200010,[.raw 2 0x1f75ff7 26 0x1933192f192e012b012632243223190f013401320130012c0209]⟩,⟨2,0x3c0ecfdfa7ddd3350e,0x1002100111000,[.raw 2 0x1fdf57f 27 0x12e0214350534232c012b0a20021f04180215120e020d1e073717]⟩,⟨2,0xad4da00152762601f0,0x1001200111000,[.raw 2 0x1f7f57f 29 0x12e02053414320f2f1e2c012b6e240a20021f0c1b02190c0e32075519]⟩,⟨2,0xb644315b9298103cf6,0x12100111100,[.raw 2 0x3ddf55f 17 0x19351932192d012b0126190b012f020c04]⟩,⟨2,0x9a003bc6a99250881c,0x110100211101,[.raw 2 0x35dfd5d 26 0x13401320130012c02091933192f192e012b012632243223190f]⟩,⟨2,0x136753c21e7c2031722,0x2100111001,[.raw 2 0x3fdf57d 20 0x13502192d062b052706263c0e320d320c02ac0f]⟩,⟨2,0x1853619a0a948e71ae,0x1200111001,[.raw 2 0x3f7f57d 23 0x13502192d062b0527062604d8243c0e320d320c02ac11]⟩,⟨2,0x2467c0c56158d8e87de,0x110211000111,[.raw 2 0x35f5fd5 29 0x53414320f2f1e2c012b6e240a20021f0c1b02190c0e32075519012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3985.length) := [(0x118b807ea588c75a69b4,3,13),(0x886654bc1f990fec500,3,19),(0x1540ede8d1036d638f94,3,26),(0x3f81179d82b8f69e000,3,33),(0x28be6e4b64fcda6e492,3,41),(0x9f716fac22e13121f90,4,16),(0x799e7a26e381944aa58,13,13),(0x227e9ca34708b209d70,13,16),(0x1f1c073f96f23b1395c,13,26),(0x32af482d6e63ef5d073c,13,36),(0x979f5afc1066fc9b9d6,13,46),(0x2002befaaed9aa59790,14,14),(0x1a2fbba647be2ddb7d54,15,15),(0x9c22c66e70f605c39a,15,43),(0x153ed47858a576e4240,15,45),(0x31771f94da16ce4a19f8,15,53),(0x1317382e07951123e2c,16,24),(0xfaa6726306c8656d00,16,33),(0x1bba0b6f647859b212,16,43),(0xe0d47f707b96355216,17,43),(0x937d96143df3a8314f8,18,18),(0x89ff4dd456e688be70,18,43),(0x27baf3bb51be809106a,19,47),(0x606929f0625e333904e,19,51),(0xa5e6846c9704aea06,21,43),(0x65bf65944cddfd62268,22,23),(0x3c00612d801d5e90b5c,22,31),(0xe37ff065555d571db0,22,33),(0x1ba308a6bbc858e2a00,23,43),(0x21bc71bae0805e659b6c,23,46),(0x19619dae5c86bdca5f1e,23,49),(0x3319c6cf8db25820f118,24,34),(0x6c667b1e2f6a382aaec,24,52),(0x144109cc003d53155c0,25,33),(0x14d3bdb3d91fb461bcd0,25,35),(0x2c0817f245da1c85bf72,25,53),(0xca60425987eaacbb7fc,26,36),(0xb21f1b32d0a4eed9de,26,43),(0x47a4f0802e2dda8150e,26,46),(0x10b5da845975c0d3750c,26,47),(0xc591d097519d8fd9998,26,51),(0xf6a62a2fe394d00009c,28,36),(0xba46cbff457d00c3a84,28,51),(0x7ec1e5074eaf6f36b88,29,35),(0xd6c861d2fcda77ccc4,29,36),(0x2691553ca2c2c837e48,30,51),(0x31ac938fcc64cbc8d54,31,31),(0x77de50f4e8f8527164a,31,50),(0x1771a5445b0a696ee4fc,31,53),(0x1a4a248eb1db7e4b49c0,32,32),(0x9308c469bdca485772,32,43),(0x2298e2d5daff5ca4ca36,32,53),(0xbbdb568f064124cb46,33,43),(0x13564c403494b1ee7be8,33,46),(0x244c61fe0c788016d5a2,33,47),(0x33e0771364c4aa8ecc,33,51),(0x45aba65a547823d7780,33,53),(0x9f8a5774385ff41a0e,36,38),(0x33f2f0a3aa67ebd8c30,36,41),(0x4aa5e1ae048afe5adee,38,46),(0x591969a1a8ba29de05d,38,47),(0x448cc89583365241dfd,38,51),(0x2026d28810e3ff26e09,38,53),(0x32828b332a46543217,39,43),(0x29e2e1826b59e9c13b,41,43),(0x2218bcf6d742a2b28e5,41,47),(0x7e1167efce206059bb,41,51),(0x8d85befc6bb410d828,41,53),(0x1204ae79817d1ba69,42,43),(0x3064b68083ec0a660d,42,50),(0x3b9a23c7b1d966d621,42,51),(0xbd23bdb0e101f0b7ca,43,50),(0xf2d2c9e4649ce049b0a,47,50)]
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
theorem conclusion : AffineWireTree.Solves t3985 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3985

namespace W113Vega13.C04.N3987
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3987
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3987.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2a8f8644ed0d88e49cbf0c,0x21011000011,[.raw 2 0x3f75ff5 8 0x135020130020c04]⟩,⟨2,0x55b9f04eef09dd5ad18e2,0x1201011000011,[.raw 2 0x1f75ff5 8 0x12f020c04013002]⟩,⟨2,0x3afad7047bb0472c5b33c,0x1021011000010,[.raw 2 0x1f75ff7 10 0x1340201320130012f06]⟩,⟨2,0x13f7fd253bb2fdf9eb5302,0x11011000021,[.raw 2 0x3d75ffd 32 0x135025f2f01be2e102b6e24019623362110190813541236105c0f1e0d02c519]⟩,⟨2,0x705b249e0dc787b6638fc,0x1012011000010,[.raw 2 0x1df5ff7 25 0x134023c322d30642f232e012b0620021c0a180212080e2d15]⟩,⟨2,0x1beef0ca14e37b4d0c88e4,0x1001011200011,[.raw 2 0x1f75ff5 39 0x193402f73303902f01fa2e102b0b2a04a624089a230a1901a0170a160a1201fa0c06b91b013002]⟩,⟨2,0xdbfdfda8ba74e14bcec8e,0x120100111100,[.raw 2 0x37df55f 6 0x13002013302]⟩,⟨2,0x6b1dfe8447f89d4d54b3c,0x110100211100,[.raw 2 0x35dfd5f 39 0x13002193402f73303902f01fa2e102b0b2a04a624089a230a1901a0170a160a1201fa0c06b91b]⟩,⟨2,0xc83ac88748df1a720c0be,0x110100211101,[.raw 2 0x35dfd5d 39 0x1320130012f0604d83403c22f02ac2e0c2b062a012707842409b0230a193c183c173c11068719]⟩,⟨2,0x95ef30735f15854003792,0x10102111100,[.raw 2 0x3ddf55f 29 0x19350a341432052e012b0a241a200219041806170a033717012f020c04]⟩,⟨2,0x49df89aca8aae83cddb44,0x1010120111100,[.raw 2 0x1ddf55f 29 0x19350a341432052e012b0a240420021904180617160f0a033719012f02]⟩,⟨2,0x15081f7ffe6c109059409e,0x1001200111000,[.raw 2 0x1f7f57f 33 0x12e027d3501c83202c52f082b0329058a2450203c1f6e1b1e19500f500e05a319]⟩,⟨2,0xaada3bf0d96fdacbf83a8,0x110211000110,[.raw 2 0x35f5fd7 35 0x1935192f322d042b0129032601c8240a200a1f0a1b0a0f0a0e0196190132012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3987.length) := [(0x6224a020033ea6e5dd5a08,0,26),(0xc2dd7c47dd008f9bf86e8,0,38),(0x7569f50cf041acaf3d332,0,41),(0x4d2513b5795b1dd1c45140,3,16),(0x2680f6c15ccfb663002a30,3,26),(0xe6656b110b502f5907a10,3,41),(0xad28d8d416ef091520b78,12,18),(0x13476fcb2eb25d7cb8e368,13,13),(0x1387fccea34dc5e1a8ecc,13,16),(0x4b0135a0825b45d7170bc,13,22),(0xe10fc3218be3d2c897dc,13,33),(0x1cea00ec3b984591bc8178,13,34),(0xe5c3fe9a206c380b0dc9c,13,36),(0x389dcb983e0eb0238e94,13,43),(0x6cc152e3e878d18fc724ec,13,46),(0xab11210dacad2b66e840,13,47),(0x7befe52cee740f14b08ac,14,14),(0xb3bcb5e4f7d89b4d048c0,14,24),(0x4739fae7d45aeed05d500,14,52),(0x515bfe18785a1adc329a50,15,15),(0x40a0edd1b1a71d8d1ccd1c,15,34),(0x40cd8f62b68639a84b1580,15,36),(0x39119ceeea3998f3130462,15,46),(0xcd738e739c9e2df0938f4,16,33),(0x2876ac6c51f7c1bb945de4,18,18),(0x2660acf7511f94eb1a36e8,18,32),(0x23cbbd2c4af79c2e02b44,18,43),(0x52da4507ba9144a75b6a88,18,52),(0x147e947474f1f860d65c1c,19,35),(0x79b74cf13746530a2f0e,19,43),(0xb66bdb7e8c2854c3bbe4c,21,50),(0x11e7f102381ce3d1bbfef8,22,23),(0x56753b26931b56f2bde6e,22,53),(0x1d272fb0f20e69f22f0f4,23,35),(0x21f2a3b031102f3b73d2a,23,43),(0x7f9c27df2ba63c030b6e52,23,46),(0x1d15aa331aea18f8b337ee,23,49),(0x891a32ac30f416f6a7986,23,50),(0x122a7a62ce46454f946c514,24,34),(0x1b7ea5d936bf76bb85de,24,43),(0x2464ebadf9e64f3a279462,24,47),(0x85ed95b87b400d97d508,25,33),(0x280dd5a03b20c5c2fcd944,25,35),(0x5e3e211eabc99c9dc568a,25,43),(0x8f51bfcfbafc9901bb2804,25,46),(0x2fd3315e7d93e9593273c8,25,50),(0x1ee04d0cfba7709e5d162c,26,33),(0x73fc45adef8d87db63a3b4,26,36),(0xa67a57d59af13293fac1a2,26,47),(0x28b89a69116bed49c466e6,27,47),(0x155c0a5fc3fb89e210a444,28,36),(0xb0fa23b6b7a6489970f77c,29,36),(0x53876ef073913ba530,29,43),(0x2373590c458448706815ae,29,47),(0x131f98547234b7742be48,30,43),(0x216e2dc4adf6783762cda4,30,53),(0x162bedc7f0f5faed474fa2,31,46),(0x294e5dac998b214c4c1f80,32,32),(0xf3f8c14771f7af4f004c,32,42),(0x6733bfd09115fc45e3dc8,33,33),(0x468c8fe657b83db5a5f7c,33,34),(0x5f8e38740c419f15da1dc,33,35),(0x66b695581080977ddc07c,35,41),(0x5d16829a4bd12a9622b96,36,38),(0xceb53313357995a3583f6,36,41),(0x9625daec11ed54792a92,38,43),(0x1f1b35f4d8390c0ea7d49d,38,46),(0x14362938abc544671d9188,38,47),(0xd87aa2ddc50f101b358bc,38,53),(0xbe5e6c3d73d0ba5a6dbe,39,43),(0x58e46610047e0ac294b7b,39,50),(0x2ab35e7861dc0846e8954,39,52),(0x1899c076e2168efa3009b,39,53),(0x23c14a75ede28ca94c72,41,43),(0x1221e6e3b78e39b27a4cb3,41,47),(0x395ca374fd3d29cb69784,41,53),(0x2a7c9922fe63e9e292b5d,42,50),(0x11d4e0eb3eba7071009ff,43,45),(0xdea7c56d933f54971ac66,43,46)]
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
theorem conclusion : AffineWireTree.Solves t3987 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3987

namespace W113Vega13.C04.N3988
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3988
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3988.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1b846,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13302013502]⟩,⟨2,0x3b7d8,0x1021011000011,[.raw 2 0x1f75ff5 6 0x13302013002]⟩,⟨2,21997,0x1201011000011,[.raw 2 0x1f75ff5 10 0x1350133012f06013002]⟩,⟨2,0x1c85f,0x1012011000011,[.raw 2 0x1df5ff5 25 0x133020f322d30372f232e012b0620021c0a180212080e2d15]⟩,⟨2,45663,0x1011012000010,[.raw 2 0x1d77ff7 28 0x1340202ac3504bf3206eb2f0b2b012a0a2101f0200a1a781704d813]⟩,⟨2,19906,0x1011012000011,[.raw 2 0x1d77ff5 19 0x133020f35142f012b102008170212020f280f]⟩,⟨2,54197,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502012c02]⟩,⟨2,0x1a57d,0x1001011200010,[.raw 2 0x1f75ff7 42 0x1963504d83403c22f02ac2e0e2b082a012704d82407e82328200a192818641705d51b01320130012f06]⟩,⟨2,97750,0x1002100111100,[.raw 2 0x1fdf55f 23 0xf320a2f232e012b0620021c0a180212080e2d13012c02]⟩,⟨2,59167,0x110100211100,[.raw 2 0x35dfd5f 38 0x130027d35193403f43303902f01fa2e102b0b2a04a624089a230a1901a0170a160a1206b91b]⟩,⟨2,96701,0x110100211101,[.raw 2 0x35dfd5d 42 0x1320130012f0601963504d83403c22f02ac2e0e2b082a012704d82407e82328200a192818641705d51b]⟩,⟨2,11273,0x112011000111,[.raw 2 0x35f5fd5 23 0x1932192f372c012b0c20021b021a0a180c0e3c13012e02]⟩,⟨2,9627,0x1001000111121,[.raw 2 0x1f7f55d 31 0x23321e2f462e022b46230e21021c121a021604120e0e020d5519012d022404]⟩,⟨2,2604,0x100101011121,[.raw 2 0x37ddd5d 21 0xf35142f012b102108170212020f280f0134022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3988.length) := [(22152,0,0),(44222,0,1),(44148,0,2),(44298,0,3),(44357,0,4),(44285,0,5),(44374,0,6),(44291,0,7),(44323,0,8),(44289,0,9),(44315,0,10),(44333,0,11),(44270,0,12),(0x1275aa,0,50),(0x18bbff,0,53),(22526,1,1),(44584,1,2),(44204,1,3),(44735,1,4),(44077,1,5),(43558,1,6),(44283,1,7),(43701,1,8),(44125,1,9),(44289,1,10),(44655,1,11),(44580,1,12),(22440,2,2),(44264,2,3),(43568,2,4),(44597,2,5),(44783,2,6),(43947,2,7),(44517,2,8),(44154,2,9),(44149,2,10),(43458,2,11),(43612,2,12),(22190,3,3),(44391,3,4),(44350,3,5),(44295,3,6),(44293,3,7),(44353,3,8),(44282,3,9),(44299,3,10),(44277,3,11),(44379,3,12),(0x10a94b,3,14),(0x68497,3,22),(73354,3,24),(0x65895,3,27),(0x89518,3,31),(0x3135a3,3,34),(0x37b76,3,36),(0x7e76c,3,46),(22539,4,4),(44177,4,5),(44055,4,6),(44268,4,7),(44157,4,8),(43880,4,9),(44504,4,10),(44730,4,11),(44651,4,12),(0xe4a90,4,22),(0x581ce,4,31),(0x405a33,4,36),(21798,5,5),(43992,5,6),(44754,5,7),(44824,5,8),(44331,5,9),(44036,5,10),(44731,5,11),(45007,5,12),(21860,6,6),(45047,6,7),(44310,6,8),(44891,6,9),(44073,6,10),(44787,6,11),(45050,6,12),(21756,7,7),(44141,7,8),(44129,7,9),(44494,7,10),(44120,7,11),(43817,7,12),(0x1d5d8c,7,34),(21824,8,8),(44986,8,9),(44292,8,10),(44315,8,11),(44362,8,12),(22001,9,9),(44328,9,10),(43970,9,11),(43870,9,12),(22138,10,10),(44642,10,11),(44695,10,12),(0x50f2ac,10,36),(21919,11,11),(43557,11,12),(21536,12,12),(0x8288f8,12,46),(0x32eddb,12,47),(98077,13,22),(0x7f232,13,46),(26690,14,43),(0x2be2f,14,50),(0x64444,15,46),(0xceceb,17,47),(76519,18,43),(0x23ff7,20,47),(37985,20,52),(0x57cc4,21,47),(0x6f620,21,51),(38990,22,24),(33229,22,43),(0x299431,23,46),(0x44685,23,50),(0xeefaa,24,34),(0x721e7,24,36),(67531,24,43),(0x90537,24,47),(0x2d6b4,24,49),(0x26cb6,24,52),(0xd5f88,25,47),(0x4faf7,25,50),(81348,25,51),(0x54a0b,26,47),(0xf6ac4,29,47),(95038,31,35),(0x39b69,31,40),(0xabde6,32,40),(53953,32,43),(0xb47a1,32,46),(0x1dc80,35,43),(0xc90c0,35,46),(0x10d83e,35,48),(0x62c59,36,43),(0x3d58e3,36,44),(0x58498,36,46),(0x251cb8,36,48),(56463,36,50),(57246,40,44),(0xfceba,40,45),(0x1ded9,40,49),(0x1c7c9,40,52),(42168,42,50),(4355,43,43),(0x2fe9e,43,46),(62421,43,47),(27924,43,51),(0x205ec,43,52),(0x91c98,45,52),(0x4295e,46,47),(0x7ab12,47,51),(0x912fa,51,51),(0x24646,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(53,![0,25,-23,0,40,1,-16,24,2,-12,12,-15,-27]),(689,![0,0,13,0,17,-33,-40,30,0,7,-8,32,39]),(1456,![0,26,-20,0,40,-11,-24,13,-9,-13,8,13,5]),(0x1a7f5,![0,1,-1,0,2,0,3,-4,-1,0,1,-1,-2]),(1932,![0,7,-9,0,22,-3,31,-40,-9,2,11,-6,-16]),(169,![0,10,-11,0,-7,-21,15,3,40,-26,-2,-4,-2])]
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
theorem conclusion : AffineWireTree.Solves t3988 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3988

namespace W113Vega13.C04.N3990
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3990
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3990.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2d7e81fc2df06cca9a1e4,0x21011000011,[.raw 2 0x3f75ff5 8 0x133020130020c04]⟩,⟨2,0x108f42865cfac9d90c7de,0x11011000021,[.raw 2 0x3d75ffd 31 0x1330205320a2f1e2e032b142414230a220a21041912120a10100f060d3c1b]⟩,⟨2,0x10fae3e3f0bef7c963e04,0x1012011000011,[.raw 2 0x1df5ff5 27 0x133020c042d30282f232e012b0620021c0a180212080e1e002d15]⟩,⟨2,0x25c96e4ddd0e20e3f9624,0x1001011200011,[.raw 2 0x1f75ff5 31 0x193305324b2f322e012b6e24642302190a17021616150212640c6e1b013002]⟩,⟨2,0x2295b5009d65e76558e54,0x1201011000010,[.raw 2 0x1f75ff7 10 0x132020c040130020004]⟩,⟨2,0xe095a5ca03af2aa4f5ba,0x1011011000021,[.raw 2 0x1d75ffd 38 0x133020c0401af3201d230412e072b01f024142301822230212c1a12192c121210040f029d1b]⟩,⟨2,0x1a6c91e6ccc8286378526,0x120100111100,[.raw 2 0x37df55f 8 0x130020133020c04]⟩,⟨2,0x80a615bd482436701623,0x110100211100,[.raw 2 0x35dfd5f 31 0x13002193305324b2f322e012b6e24642302190a17021616150212640c6e1b]⟩,⟨2,0xdab5763671065d13648f,0x110100211101,[.raw 2 0x35dfd5d 38 0x13002000402ac3304d83203c22e0c2b012706260784240784230a193c17781507840c068719]⟩,⟨2,0xa172b6525eb0e0113e76,0x102100111100,[.raw 2 0x37df55f 27 0x2d30282f232e012b0620021c0a180212080e1e002d150133020c04]⟩,⟨2,0x3d79796619920552ee27,0x1001200111000,[.raw 2 0x1f7f57f 34 0x12e027d337d2f082b032a058a2450203c1f6e1b1e19500f320e1e0d03900005a31b]⟩,⟨2,0xa1be98a1ada808fbd148,0x1010100111120,[.raw 2 0x1ddf55f 29 0x372e022b5a24042112200219121602150210020f120d0a0a3719012f02]⟩,⟨2,0x12a8d789e579dca3658cd,0x1001200111001,[.raw 2 0x1f7f57d 35 0x12e02000402ac3302ac32172b0b2a11260784243c206e1f3c1d780f0a0e320d06eb19]⟩,⟨2,0xd314b5852e6f5492649e,0x110211000110,[.raw 2 0x35f5fd7 35 0x2ac3302ac32172b0b2a11260784243c206e1f3c1d780f0a0e320d06eb19012e020004]⟩,⟨2,0x23129852c16b01460c8c,0x110011200111,[.raw 2 0x35f5fd5 32 0x3233322f032b032a322401c8231e20141f0a191e0f0a0d019600019619012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3990.length) := [(0x1205ca834827e53649c82,0,38),(0x4fd97dd3bd563d7654b4,0,41),(0x71afeb08ca93ad8093de0,3,16),(0x68b3734e70e934e876b88,3,33),(0x5559de7e06e8fc58a244,3,39),(0x142b6b7f376dafcdd74c8,3,41),(0x56d6da4dce604b5ba41c,12,17),(0xae2ea12a4aaa46618ae4,12,38),(0x12f531535b4bbf3a5927c,13,13),(0xc065ec00904a1dd0f9d4,13,22),(0x2039d80183f2d22b8b234,13,33),(0x6c5cd029ba63dc381fd60,13,34),(0xd432bcaa4f6578a9102f8,13,46),(0x9683308e9820efb3e051c,13,47),(0x1807933c41c009d98469c,14,14),(0x2565040e9055fc7dd41b4,14,51),(0x939a0a5ea933db4246168,15,15),(0x5367919ac91c61ae2f8,15,29),(0x2d7547aeab77b3b2e00fc,15,34),(0x5d50d7270d7adbd1b3de4,15,36),(0x6d62f87211205cbe0a6b8,15,46),(0x6b3f7adb7debd0dbabc86,15,47),(0x12038c195ab3d4782b924,15,51),(0xb56ae546ff85449b49a,16,43),(0x36241e922d540b94ef8f4,18,18),(0xa17826ce796a51399790,18,32),(0x8a567e52a370ac7b56c0,18,43),(0x52ff877d21216ce5adfc,19,35),(0x26a0e2a86b13c2a27daec,22,23),(0x33912aded29ce1e935cc4,23,34),(0x43140510a070fb7e4ab08,23,35),(0x1b631bea522311d395cc,23,43),(0xb4efe557c14ad0f35c082,23,46),(0x511b446e2aa58e58ac244,23,49),(0xecbedd9a03b208f9fd42c,24,34),(0x2cddde64f58d0289b278,24,43),(0x83ace2ce5fb54dbc1b6ba,24,47),(0x4dd77f8161000cef9648c,25,35),(0xec0d31cc7d210798c36,25,43),(0xb03d020da1887efb41162,25,46),(0x2167aaf638f4725932564,26,33),(0xaca17622297ac913540f8,26,36),(0x5046894120e0dee02432,26,43),(0xc267e60b33e7b8b8aac,26,46),(0x69dec9eab49c667b31a80,26,47),(0x137e8624086858babcab0,27,47),(0x86150c7e8ad11847b48c,27,50),(0xdcbd0fd23c9582299fe8,28,36),(0x4c62f64f68d0f7d2ac9ec,29,35),(0x166d5d76b6dbc8dda324ac,29,36),(0x60538b95eb3702edb2722,29,47),(0x3edcf6050a695f3ade0c,30,43),(0x3ec81f5b73ba87522900c,30,51),(0x4c06de0040555d0996690,31,46),(0x19c688d3fda20771a70b2,31,50),(0x64b3f2e129644f55cb3bc,32,32),(0x457f3b0f1405c2f7b8a,32,42),(0x420396bd61afec1240bd8,32,49),(0xb0b8e6f0becd9a15af00,33,35),(0x190f631d14171d92b012,33,46),(0xce6027e7c61e466daa6a,33,50),(0x1750930dab7d27fc9eca,33,51),(0x280489cc1d2a31a22ce0,35,41),(0xb5a17202c8cb831e207e,36,38),(0xc3528a891ea0d7dcb07a,36,41),(0xb25dff734d315711778,38,43),(0x33e922a6f4ad3845e2f49,38,46),(0x1fb22898f58df9c3f8970,38,47),(0x115a8b79f837be7455e46,38,51),(0xdba4e8644ad5e0bd2a2,39,43),(0x18c24de364f9e50fc495,39,46),(0xbbd0c04cfbd7453ec6a,41,43),(0x6481b4ffa5a5fed78abd,41,47),(0x7956de54598eda13d74f,41,51),(0x4589da3b05583a15f1e,42,51),(0xbbde9afa8ba37b79e093,43,46),(0x2138938045487b6ca1ad,43,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t3990 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3990

namespace W113Vega13.C04.N3994
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3994
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3994.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x64c18,0x200100111100,[.raw 2 0x3fdf55f 8 0x13602012c020c04]⟩,⟨2,0x24a08,0x1000120111101,[.raw 2 0x1fdf55d 6 0x13402012d02]⟩,⟨2,0x1922c,0x210101011100,[.raw 2 0x3dddd5f 10 0x13502012f0222020c06]⟩,⟨2,36515,0x1201010100011,[.raw 2 0x1f777f5 10 0x12f0222020c06013502]⟩,⟨2,4771,0x1002100111000,[.raw 2 0x1fdf57f 21 0x12e02372c012b0c20021b021a0a180c0e32003c11]⟩,⟨2,0x1f639,0x1001200111000,[.raw 2 0x1f7f57f 27 0x12e0201963402932c062b012904a6243c200a1f3c1b3c0e03c213]⟩,⟨2,36880,0x112011000111,[.raw 2 0x35f5fd5 21 0x372c012b0c20021b021a0a180c0e32003c11012e02]⟩,⟨2,0x1db6a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013602]⟩,⟨2,5882,0x111021000010,[.raw 2 0x357dff7 6 0x12d02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3994.length) := [(3757,0,0),(7192,0,1),(7277,0,2),(0x4d5ac0,0,3),(7631,0,4),(7550,0,5),(7360,0,6),(7924,0,7),(7864,0,8),(7475,0,9),(7643,0,10),(8142,0,11),(7783,0,12),(0xa02f5,0,13),(0x1cbe5,0,43),(0x1c0bab,0,52),(3749,1,1),(6816,1,2),(7981,1,3),(8787,1,4),(6965,1,5),(7530,1,6),(8224,1,7),(7257,1,8),(7225,1,9),(7799,1,10),(8370,1,11),(9077,1,12),(4091,2,2),(7477,2,3),(6836,2,4),(8471,2,5),(8235,2,6),(7356,2,7),(8211,2,8),(8282,2,9),(7909,2,10),(7317,2,11),(6359,2,12),(0x35dbf6,2,46),(3827,3,3),(7911,3,4),(7338,3,5),(7744,3,6),(7349,3,7),(7082,3,8),(7461,3,9),(0x285888,3,10),(7652,3,11),(0xc6e10,3,12),(0x719be,3,13),(0x51d70,3,15),(0x6f954,3,23),(0x66b7e,3,37),(0x1cb718,3,44),(4181,4,4),(7287,4,5),(7063,4,6),(7719,4,7),(7162,4,8),(6931,4,9),(7851,4,10),(7867,4,11),(8116,4,12),(0x147f4d,4,36),(3578,5,5),(7546,5,6),(7964,5,7),(7742,5,8),(7833,5,9),(7142,5,10),(7642,5,11),(8066,5,12),(3544,6,6),(7878,6,7),(7936,6,8),(7513,6,9),(7454,6,10),(7800,6,11),(7347,6,12),(3582,7,7),(7527,7,8),(7626,7,9),(7823,7,10),(7006,7,11),(7023,7,12),(0x1e0d2d,7,35),(3895,8,8),(8036,8,9),(7400,8,10),(7036,8,11),(7245,8,12),(3931,9,9),(7507,9,10),(7453,9,11),(7011,9,12),(3687,10,10),(7502,10,11),(8176,10,12),(0x2345d,10,22),(0x371dae,10,36),(0x19e246,10,40),(0x10a803,10,44),(0x299aca,10,47),(3695,11,11),(7709,11,12),(3539,12,12),(0x5a91c,12,22),(88382,13,47),(18255,14,43),(0x286c1,15,22),(0x38754,17,46),(0x262de,17,50),(31389,18,50),(0x1cdde,19,50),(0x1d151,22,24),(7243,22,25),(0x18d4d,22,35),(32874,22,38),(96888,22,43),(0x6e24f,22,53),(0x3a1e1,23,44),(0x5be9e,23,47),(0x10296e,24,35),(0x28f99f,24,36),(0x1064dc,24,46),(0x25b15,24,50),(0xa95e2,25,36),(0x99e09,25,46),(0x48463,26,36),(0x8d74a,26,46),(0x2a01b,27,46),(0x278c3,29,50),(0x16c5be,32,36),(65876,32,43),(82959,32,46),(0xa8a16,32,53),(0x3b89c,32,54),(0xfc410,33,36),(0x11c44a,33,46),(0xc87de,34,35),(0x153997,34,40),(0x90d37,34,50),(0x379fa2,35,40),(21749,35,43),(0x237ecb,35,48),(0x128a31,35,54),(0x239723,36,40),(0x44da0,36,43),(0x427d9e,36,48),(0x27df4a,36,52),(1139,38,43),(0x2e499,40,45),(0x7377f,40,46),(8270,43,46),(0x3a730,43,47),(7344,43,54),(0x13ba90,44,44),(0x2d3b64,44,52),(0x5a03d,45,47),(0x248b7,46,54),(0xafe28,47,52),(0x216e3a,47,53),(0x62466,49,53),(17960,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(161,![2,1,2,29,2,-21,-10,-8,-24,-15,-19,40,38]),(268,![32,2,0,-31,28,-14,40,-19,-31,15,-16,-35,36]),(1331,![3,40,-35,6,39,-14,-9,2,-22,-22,9,4,28]),(497,![10,20,-26,-3,1,30,13,-20,4,4,20,-21,-40]),(73088,![4,0,-1,0,0,-2,-1,0,2,2,-1,0,0])]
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
theorem conclusion : AffineWireTree.Solves t3994 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3994

namespace W113Vega13.C04.N3995
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3995
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3995.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x35147606ce4f0fb15308,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13602013302]⟩,⟨2,0x50d8e5c5846c75e222b0,0x111021000010,[.raw 2 0x357dff7 6 0x12d02013402]⟩,⟨2,0x6343064c55969333c48,0x1201011000010,[.raw 2 0x1f75ff7 12 0x13601330132060130020004]⟩,⟨2,0x144e60da43f35bf98eb0,0x1021011000011,[.raw 2 0x1f75ff5 6 0x13602013002]⟩,⟨2,0x23a2896b69b8c76fdde0,0x1011012000011,[.raw 2 0x1d77ff5 21 0x136020f340f32052f012b102002170812020f2811]⟩,⟨2,0x4d19bf3255bae084a910,0x120100111100,[.raw 2 0x37df55f 6 0x13002013602]⟩,⟨2,0x3b62a6421ddd81a93b18,0x1001011200011,[.raw 2 0x1f75ff5 38 0x48d367d3401963201fa2f01fa2e102b0b2a04a624089a230a196e170a163c1206b91b013002]⟩,⟨2,0xc941f2f2816bdafc770,0x110100211100,[.raw 2 0x35dfd5f 38 0x13002048d367d3401963201fa2f01fa2e102b0b2a04a624089a230a196e170a163c1206b91b]⟩,⟨2,0x422012bfc79629be7c90,0x1011010200110,[.raw 2 0x1d77fd7 23 0x1936012b0126322219090135012f012e0224022302000c]⟩,⟨2,0x64da5a34ef53659c4778,0x1011010200111,[.raw 2 0x1d77fd5 35 0x323605341930012b6e22021d0a1802160c150c0e280055170135012f012e022402230a]⟩,⟨2,0x656998551d8e46ac7d90,0x1000120111101,[.raw 2 0x1fdf55d 6 0x13402012d02]⟩,⟨2,0x4d0a608529a0f4ca8658,0x120101011100,[.raw 2 0x37ddd5f 8 0x135020136022204]⟩,⟨2,0x2d111dbfad5fe0802d58,0x110102011100,[.raw 2 0x35dfd5f 38 0x13502048d367d3401963201fa2f01fa2e102b0b2a04a624089a230a196e170a163c1206b91b]⟩,⟨2,0x4cd2377abc038578ecc0,0x1002100111000,[.raw 2 0x1fdf57f 21 0x12e02372c012b0c20021b021a0a180c0e32003c11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3995.length) := [(0x145121e99aaa461e84c28,0,13),(0x4593391b1009398cc8670,3,13),(0x3fb4b7e115d71fb7ed750,3,15),(0x2cccdee665549dbc629d0,3,24),(0x16befda2f23bddeb9d310,3,29),(0x9d93241734ce0bb7f0a0,4,34),(0x6db916602e547a97c580,13,13),(0x10d6036372f2ddb335fe,13,43),(0x1c07caa3a589ad6418984,13,47),(0xf98871d80e80f8b231b8,13,52),(0x1a804a41cd28986d88a0,14,22),(0x7ce721c2ab12a9799a,14,43),(0xc98935c9b3429b33ee40,14,46),(0xfa4b10de6034b431cbc0,14,47),(0x24b05355695381617db00,15,34),(0x172395b1e87d275c10750,15,36),(0x11397b96aa6c1d172ce,16,43),(0x936327b0c476941cd5d8,16,54),(0x147aa08bc6c7e0826f4d0,17,46),(0xe6af1a64379865b337ac,17,50),(0x5ebd96410ccc918e2b6,18,43),(0x4027ab8194db123b44a0,18,46),(0x15cd18dea049a1a74a468,18,47),(0x334dbcd116625674e18,19,43),(0x9ed6aa59ba400add3208,19,54),(0x4b5a269493dee46036c,20,43),(0x49b0e71df356b2a23b8,21,50),(0x1095b44b831c4f17e460,22,22),(0xa91eb14def6c4e3801a0,22,31),(0x418c4c6275c62ca33218,22,45),(0x3151b63ab99399c40590,22,53),(0x1525f51fc6ebc527214a0,22,54),(0x3dabfc080656d4772ee,23,43),(0x1ee0993c3adb8b47b1db0,23,46),(0x3ee51d44b72c4d91112e0,24,34),(0x41aa970ccdf8b4c291eb0,24,36),(0xc99df76f1d53c396fc,24,43),(0xf11ea217dcce62706a20,24,47),(0x284a8f7b33ef54b9fba0,25,46),(0x376da879710dea90a2d8,25,54),(0x216808e8d2121e4483240,26,34),(0x210d2b6071d7f5452fa10,26,36),(0x9a8e30ab38b7bc64008,26,43),(0x235bcd0f68f096a6dcae0,26,46),(0x2aa202120d58239ba9060,27,36),(0x2258c47c0163fbbf3d28,27,46),(0x1db2259175a3a9aad2750,28,36),(0x51aa56d2ad1999010588,28,46),(0x14cc41fea8b9aaf1836ec,28,50),(0x8058cdc2afd42c09e920,29,34),(0x354d4b66d5849069b300,29,35),(0x372ee0ffd515b48a2ebb0,29,36),(0x2a9dcbb69b3e781f0da0,29,52),(0x7fc467c15de5b0a2b78,31,43),(0x3927d721d4eb1185cca0,31,46),(0x58916b502b008f2fe260,32,32),(0x79b89a96c1ac3fc221b0,32,35),(0x20a55efb4b3336f8b9c8,32,46),(0x1c071b6974e9746c9100,33,36),(0x10561a41817f3b8f78a68,33,46),(0xd9d41707c9b174e5a08,33,52),(0x1fa458809639fa42ba320,34,45),(0x6128d52c37fa4d6e5360,34,48),(0x2d111dbfad5fe0802d58,35,42),(0x2741f3bbaa0ca4d67aef0,35,49),(0xefa98573c77ce501420,36,38),(0x1858fb64ff20c3bbe996,38,50),(0x233ec51bb39bf3e37c2,39,43),(0x9fefb0cc218bdafff3e,39,50),(0x12c84cce710fd6096d2d0,40,40),(0x12c9190c16b8fb8c2ff78,40,50),(0x6ae5868275a71343df8,41,54),(0x1390928112a68a4cfe14,42,54),(0x5e54b96f6502d35ef9,43,43),(0x1c0cbb9ad841f1e10c69,43,47),(0x3f07e37f373e4eb89a80,46,47),(0x32ec5f747bd50d5f6ac6,50,50),(0x2c6126b3de64e60f3dec8,51,51)]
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
theorem conclusion : AffineWireTree.Solves t3995 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3995

namespace W113Vega13.C04.N3996
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3996
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3996.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,89192,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012c02]⟩,⟨2,0x19a9f,0x1002100111100,[.raw 2 0x1fdf55f 21 0x5342d2e012b0820021c08180a0e1e002d11012c02]⟩,⟨2,28642,0x110100211100,[.raw 2 0x35dfd5f 8 0x130020135020604]⟩,⟨2,10569,0x1001011200011,[.raw 2 0x1f75ff5 8 0x135020604013002]⟩,⟨2,87989,0x210100111100,[.raw 2 0x3ddf55f 8 0x13002012f020c04]⟩,⟨2,97627,0x1002100111000,[.raw 2 0x1fdf57f 21 0x12e02372c012b0c20021b021a0a180c0e32003c11]⟩,⟨2,69048,0x110101011120,[.raw 2 0x35ddd5f 26 0x7d2e192d062b01261e213220281f0a170a10320d01af15013502]⟩,⟨2,0x2ca0e,0x1001010200011,[.raw 2 0x1f77ff5 24 0x13502012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,655,0x1011010200011,[.raw 2 0x1d77ff5 23 0x135020a040f340f32052f012b102002170812020f2811]⟩,⟨2,17819,0x1000120111101,[.raw 2 0x1fdf55d 6 0x13402012d02]⟩,⟨2,44878,0x111021000010,[.raw 2 0x357dff7 6 0x12d02013402]⟩,⟨2,9367,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013302]⟩,⟨2,0x1fe92,0x1201011000011,[.raw 2 0x1f75ff5 8 0x12f020c04013002]⟩,⟨2,71984,0x112011000111,[.raw 2 0x35f5fd5 21 0x372c012b0c20021b021a0a180c0e32003c11012e02]⟩,⟨2,53605,0x110101010120,[.raw 2 0x35ddddf 25 0xd2b0129072602ac240a213c203c1d3c0d02c5110135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3996.length) := [(4049,0,0),(7469,0,1),(8413,0,2),(0x36736d,0,3),(8239,0,4),(8061,0,5),(7717,0,6),(8171,0,7),(8053,0,8),(7457,0,9),(0x12a7f7,0,10),(8914,0,11),(8296,0,12),(0x4f3d1,0,13),(0xac8dc,0,25),(0x37656,0,33),(0x278725,0,36),(0x9d8f2,0,46),(0x79cb9,0,52),(3688,1,1),(8293,1,2),(8607,1,3),(8438,1,4),(8371,1,5),(7782,1,6),(8484,1,7),(7184,1,8),(7649,1,9),(8016,1,10),(8941,1,11),(8765,1,12),(3784,2,2),(7576,2,3),(7954,2,4),(7592,2,5),(8688,2,6),(7565,2,7),(9371,2,8),(8333,2,9),(8405,2,10),(7269,2,11),(7026,2,12),(4621,3,3),(8697,3,4),(7309,3,5),(7967,3,6),(7642,3,7),(9628,3,8),(6512,3,9),(0x39fc56,3,10),(8595,3,11),(6241,3,12),(62487,3,13),(0xc6aa9,3,14),(0x4867f,3,15),(0x1adb6,3,22),(0x3ef0a,3,24),(12536,3,31),(0xb76f5,3,36),(30635,3,44),(0x3474da,3,46),(4515,4,4),(7575,4,5),(7348,4,6),(8397,4,7),(7931,4,8),(7063,4,9),(7482,4,10),(8495,4,11),(8103,4,12),(0x579b04,4,36),(0xde0d9,4,47),(0x1f9ec0,4,50),(4086,5,5),(8447,5,6),(7815,5,7),(7974,5,8),(8801,5,9),(8477,5,10),(7152,5,11),(7900,5,12),(4009,6,6),(7947,6,7),(7491,6,8),(8211,6,9),(7954,6,10),(8273,6,11),(8211,6,12),(4124,7,7),(7949,7,8),(8317,7,9),(8220,7,10),(7386,7,11),(8279,7,12),(4081,8,8),(6493,8,9),(6858,8,10),(10198,8,11),(7981,8,12),(4939,9,9),(8841,9,10),(7096,9,11),(9628,9,12),(4170,10,10),(7683,10,11),(8907,10,12),(0x1e8781,10,36),(0x1a1515,10,47),(66296,10,52),(3820,11,11),(5922,11,12),(4201,12,12),(0x609af,12,22),(0x1bc78e,12,35),(42979,13,13),(0xbda93,13,46),(0x602c0,13,47),(47551,14,14),(20219,14,22),(21611,14,43),(13110,18,46),(74903,22,24),(38738,22,35),(6062,22,43),(0x3dd0c,22,52),(0x38219,23,44),(42510,23,45),(0x1096a4,23,46),(0x4f254,23,47),(65726,23,48),(0x194e7,23,53),(0x1250d6,24,36),(2471,24,43),(65264,31,32),(29190,31,43),(0x3baba,32,32),(0x4df39,32,36),(24391,32,43),(0x11c1f3,32,46),(0x53684,33,36),(43352,33,46),(0x49527,35,35),(0x494c5,35,46),(0x70a10,36,40),(0x5e63a,36,48),(588,38,43),(0x86ba2,40,50),(0x2b908,43,46),(50588,43,47),(3129,43,50),(16041,43,51),(90850,43,53),(0xd0157,46,46),(0x78208,46,47),(0x11b9da,46,52),(0x38ed4,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(525,![0,27,-25,18,40,-12,-13,14,-15,-26,-4,2,3]),(20145,![0,1,-1,-1,0,0,0,3,2,0,2,-4,-3]),(60,![0,12,-19,-11,10,11,21,-40,-11,5,7,-15,-3]),(355,![0,0,3,-27,10,-4,-11,15,-21,23,6,-19,40]),(52103,![0,3,-2,1,3,-2,2,-1,-2,-1,0,0,4]),(252,![3,30,-23,11,28,-25,17,-10,-20,-15,2,0,40]),(289,![18,27,-35,-17,6,-15,16,-12,39,10,13,-40,-37]),(585,![16,-4,8,33,21,-19,-11,-5,36,-40,-25,28,-21])]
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
theorem conclusion : AffineWireTree.Solves t3996 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3996

namespace W113Vega13.C04.N3997
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3997
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3997.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2ffdbdd36fc88545d4,0x110201000111,[.raw 2 0x35fdfd5 24 0x28340531012b5a240a2008180a0e0182003211012e020704]⟩,⟨2,0x2d193d53d6ddf27da4,0x110201000110,[.raw 2 0x35fdfd7 25 0x28340531012b5a240a2008180a0e1e003211012e0207020006]⟩,⟨2,0x3a14ed76189ef00f0,0x112011000111,[.raw 2 0x35f5fd5 21 0x372c012b0c20021b021a0a180c0e32003c11012e02]⟩,⟨2,0x3b2ee51086faeb7cc,0x112011000110,[.raw 2 0x35f5fd7 13 0x192c012b01261907012e020004]⟩,⟨2,0x5c630d30349ceefd4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012c02]⟩,⟨2,0xff06912061d8cc85c,0x1200100111101,[.raw 2 0x1fdf55d 8 0x133020004012d02]⟩,⟨2,0x27031966edc5f163c,0x112001000010,[.raw 2 0x35fdff7 33 0x13402032a1e210a1d0a1c0a1b281a7e181e170a160a121e0f0a0e03e00002ed1b]⟩,⟨2,0x2ce4f64353ac5a7f30,0x1201011000011,[.raw 2 0x1f75ff5 8 0x12f020c04013002]⟩,⟨2,0x1b4c11395c1b007200,0x1002100111100,[.raw 2 0x1fdf55f 25 0x530642e022b02211220161802150212140e5a006915012c02]⟩,⟨2,0x13d5899f61b2738f4,0x1002110111100,[.raw 2 0x1fd755f 26 0x12a0229032614210a1f1e1a66180a140a120298130134020004]⟩,⟨2,0x34270b16caa37e8c0,0x1200110111100,[.raw 2 0x1fd755f 19 0xf33142f012b08170212120f280d0134020004]⟩,⟨2,0x1d75f69f4ebcc35878,0x210100111100,[.raw 2 0x3ddf55f 8 0x13002012f020c04]⟩,⟨2,0x747d9c7f5f315e418,0x1001210111000,[.raw 2 0x1f7757f 24 0x12e02070428340531012b5a240a2008180a0e0182003211]⟩,⟨2,0x88a22162c1ed879ac,0x1001210111001,[.raw 2 0x1f7757d 25 0x12e020702000628340531012b5a240a2008180a0e1e003211]⟩,⟨2,0x9fbc5cf9e6001b424,0x1001010110120,[.raw 2 0x1f775df 29 0xd2b0129072602ac220a1a3c193c183c0d02c511013402240203020008]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3997.length) := [(0x1196a05a8e0362a168,0,41),(0x2fbc8ec6ed42f8630,0,42),(0x23359d6b6c34ed2ae,0,43),(0xecd0691ecae6c6470,3,17),(0x5fc95b62306c3bc120,3,23),(0x538365eb0ee1c16944,3,33),(0x18c686799e3f615604,3,38),(0x2f481811495c3059e4,6,33),(0x7e47d742901682c5b8,12,13),(0x3406e499cee4b25b8,12,18),(0x1743f331ed2007d59c8,12,26),(0x7efd44f0613154ccb8,12,33),(0x1003bb5f3eb6e70ab94,12,51),(0x733cd833d3d63988b4,13,47),(0x5b1e9af873e089c46e,13,52),(0x27aa8c24ed7f4964a8,14,15),(0x35e28e8b39e8a34cc0,14,22),(0x93bd1efd02fb045450,14,46),(0xe3585e58779bbb78c,14,47),(0x1bc0fe8308d95dc60,15,23),(0x2b7a405d748a4c62c8,15,35),(0x1306c7deaf7fb8d618,16,32),(0x1457ba7f2e9093bde,18,43),(0xfd4f9659fdd7c7688,19,35),(0xaf43b526e51755e58,21,22),(0x1931c29ae3f9600218,21,34),(0x878674856460e55de0,21,36),(0x1b62944e13cba56bdc,21,50),(0x2cd32781072cab9e20,21,52),(0x5b0702db36188a190,22,23),(0x359dceb88a4baed78,22,24),(0x4d5298e3cf5433000,22,31),(0xf11ef95f926a934c,22,38),(0x3132d60acf3882d88,22,43),(0x24493c3cfcb1fd4eb0,23,34),(0x367538ea22bb32c7cc,23,46),(0x1096be16834313044c,23,48),(0x6571f50f20b5f7674e,23,52),(0x477bf93a794ebf54f0,24,24),(0x132d7e7df949c03350,24,50),(0xf226210ffcac03848,25,25),(0x5bfa5dc94a87e1d1c,25,33),(0xdd4701c6d7fd7c6ec,25,40),(0x3e71e8b6cd4a90281c,25,46),(0x3836b4d45a6804b13a,25,52),(0xad4cd3424cc083e088,26,35),(0x9523037b1bf633f088,26,36),(0x37b1a5f064aac1b090,27,47),(0x8864ffb7dd50fc92c,29,52),(0x6780b6a57626b4df8,31,43),(0x1b69d2c74c1e831c2c0,32,34),(0x189349b5bf9ec419a0,32,35),(0xe156b4290f89ead130,32,36),(0x4d0a79b6a33ed8e53c,32,40),(0x2fdd29e0868790c2a,32,43),(0xb2ad453ba113f2d290,32,46),(0x32a982bbe87b321bac,32,47),(0x3ba8c508d81c5bee1e,32,52),(0x268ec7a1e728a8f6a0,33,33),(0x110c0d1608f5bf7aaf0,33,35),(0x11fe27fb9bf111fa9d4,33,36),(0xa344a11c8f7b42d62c,33,52),(0x248b388930812d20ee,34,43),(0x132d3917e3663d18ac,35,38),(0xd548a35b4ae1f28c,35,41),(0x2e8414f4346127ae38,36,38),(0xe9303579a56be581a,36,43),(0xcf16249aee62db92,38,46),(0x82e0fb6699b83062,38,47),(0x15cfdca64f533bfebf,38,52),(0x41089dc0429ddef26,40,50),(0x15992bc6ff730bc4,42,43),(0x5ef39e8975f92caf,43,43),(0x183468643a24ead45,43,49),(0xa7852279533671041,43,51),(0x1f5ae8280a99372322,43,52),(0x136eb8b513bb136672,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3997 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3997

namespace W113Vega13.C04.N3998
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3998
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3998.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x315f154596dd85fc,0x1001012000011,[.raw 2 0x1f77ff5 24 0x13002012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0xd5e57b3a00f1d26,0x1002100111100,[.raw 2 0x1fdf55f 29 0x5f2e022b01211320011d1518011601150212010f130e5a006419012c02]⟩,⟨2,0x20cd3da6f6f6bf8,0x112011000010,[.raw 2 0x35f5ff7 30 0x12d025f2e022b01211320011d1518011601150212010f130e02a2006419]⟩,⟨2,0x3872aa671ab1c5c,0x1002100111101,[.raw 2 0x1fdf55d 30 0x5f2e022b01211320011d1518011601150212010f130e02a2006419012d02]⟩,⟨2,0x203c96f8c6c0956,0x110102111100,[.raw 2 0x35df55f 24 0x12a022903261e2166200a1e141a0a160a12029813013002]⟩,⟨2,0x116d0d0fd073828,0x1001010100021,[.raw 2 0x1f777fd 30 0x1300222047d3002932e7d2d0b2b062601dc2132203c1e320f3c0d04a615]⟩,⟨2,0x1958c854d0a2580,0x110100111120,[.raw 2 0x35df55f 29 0x4b2e4b2d032b01fa223c213820241d241a0a192e10140f028917013002]⟩,⟨2,0x16bbe39ea4df8a6,0x1000100111120,[.raw 2 0x1fdf55f 33 0x782e072b0182241423162109201f19091609120910160f410c410301af1b012c02]⟩,⟨2,0x1d375856281fe3e,0x1000100111121,[.raw 2 0x1fdf55d 31 0x412e042b0182241e231421061a0e190e160e120e0f1e0c0182007319012d02]⟩,⟨2,0x10d6c081346510,0x1001100211001,[.raw 2 0x1f5fd7d 33 0x12e0200047d2f01962d062b012a01fa2402ac233c200a1f0a1932153c0f02ac17]⟩,⟨2,0x3ab5f7b7613cfa4,0x1001000111120,[.raw 2 0x1f7f55f 27 0x3c2e032b28230820081a06160611020e0e0d28034b15012c022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3998.length) := [(0x23e678add22635ec,0,17),(0x5220bf3929d42634,0,23),(0x795d7770b9725ed4,0,26),(0x26a7def69666398,0,27),(0x6b946a82370d7838,0,33),(0x253992a592a833a,0,38),(0xe88304112e08b4c,0,39),(0x77b325f99f55cfb4,3,13),(0x12abf2414b9d5200,3,15),(0xf8910c5365ff218,3,26),(0x48d873e2ef7783e8,3,33),(0x178d8c7bad2c1ec4,10,24),(0x2ff2c782b0e32c,10,29),(0xa1c172493de96e0,13,13),(0x4ff9eb8e9cae3c0,13,15),(0x3662f73f4e6ca1c4,13,34),(0x28ca9c203662fe9a,13,48),(0x419a7b4deded7f0,14,14),(0x503318036169b04,14,35),(0x70d4adb5e094f0,15,15),(0x85ed98d37020a94,15,22),(0x14ed1fe109851a72,15,47),(0x996f4b3bcfa3c,17,22),(0x27e56ebe1d12ce,17,43),(0xbdebfa197ee80f8,17,46),(0x159a7e7405fc490,18,43),(0x17f963c1587196,19,47),(0x5bca0a1074ae6c,21,43),(0x53b15cd7212df0,22,31),(0x41e90c14e7add30,22,32),(0x177dc4dd9968b3a,22,38),(0x50d05e5df9e73e,22,39),(0x101b53f231491a0,22,42),(0x35225ea305a600,22,43),(0x23427648d62e8b0,23,34),(0xa9c19dcde3c70e,23,43),(0x1c0ef19d21f0dac2,23,46),(0xca260eec9b9e34,24,29),(0x796fe4b9d0b0f60,24,31),(0x5b6f1a3ec9549880,24,36),(0x36d3344dc110804,24,44),(0x2848002e87b0a22c,25,44),(0x42b85416a680a00,25,45),(0x6d6e377e385f2980,26,34),(0xddab8e44692d5f8,26,36),(0x1d92173ba50111e,26,43),(0x714b021c46311070,26,46),(0x2fe570d6e1ae4d98,26,48),(0x13965a6fda24150,28,28),(0x463d597de6c83df4,28,32),(0xa58b500d5e7f5e8,29,29),(0x433112c94d617c0c,29,34),(0x219d40425975a400,29,36),(0x3083fe5d3f86a2,29,40),(0x4ed754260045b1e,29,44),(0x7ad7872d37abcfa,29,48),(0x1900790cfd478f0,30,43),(0x10b5150b3b430212,30,46),(0x257de61c33be662,30,47),(0x1c94f7feb1160978,31,34),(0x892e4c964bb31ec,31,40),(0x330503be21f5d4,31,43),(0xfd4888ff4a55514,32,32),(0x67811a989898fe6,32,43),(0x330995c694a93e36,32,46),(0x7f48b8180f74296,32,47),(0x23ede34bc79e0be4,33,34),(0x212287a89d40a1c,33,43),(0x18d950324b223570,33,46),(0x1012e2f9c83d604,33,47),(0xed8a01dcf0daa6a,33,48),(0x4174c1bdf3ad1a,34,41),(0x3da2528cb4a2ac,38,43),(0x90b04bf04c03060,38,46),(0x646013195afeac9,38,47),(0x267212252bd7d1,39,43),(0x34f7e5f6c210975,39,46),(0x2588629c1a1ce0f,41,46),(0x12c1817d94412a0,41,47),(0x15a92c32b5e97ff,42,47),(0x678190d139a9ec3,45,45)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3998 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3998

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve3998 : AffineWireTree.Solves t3998 goal := N3998.conclusion
theorem solve3997 : AffineWireTree.Solves t3997 goal := N3997.conclusion
theorem solve3996 : AffineWireTree.Solves t3996 goal := N3996.conclusion
theorem solve3995 : AffineWireTree.Solves t3995 goal := N3995.conclusion
theorem solve3994 : AffineWireTree.Solves t3994 goal := N3994.conclusion
theorem solve3993 : AffineWireTree.Solves t3993 goal := AffineWireTree.combine t3993 l3993 goal solve3994 solve3995
theorem solve3992 : AffineWireTree.Solves t3992 goal := AffineWireTree.combine t3992 l3992 goal solve3993 solve3996
theorem solve3991 : AffineWireTree.Solves t3991 goal := AffineWireTree.combine t3991 l3991 goal solve3992 solve3997
theorem solve3990 : AffineWireTree.Solves t3990 goal := N3990.conclusion
theorem solve3989 : AffineWireTree.Solves t3989 goal := AffineWireTree.combine t3989 l3989 goal solve3990 solve3991
theorem solve3988 : AffineWireTree.Solves t3988 goal := N3988.conclusion
theorem solve3987 : AffineWireTree.Solves t3987 goal := N3987.conclusion
theorem solve3986 : AffineWireTree.Solves t3986 goal := AffineWireTree.combine t3986 l3986 goal solve3987 solve3988
theorem solve3985 : AffineWireTree.Solves t3985 goal := N3985.conclusion
theorem solve3984 : AffineWireTree.Solves t3984 goal := N3984.conclusion
theorem solve3983 : AffineWireTree.Solves t3983 goal := AffineWireTree.combine t3983 l3983 goal solve3984 solve3985
theorem solve3982 : AffineWireTree.Solves t3982 goal := AffineWireTree.combine t3982 l3982 goal solve3983 solve3986
theorem solve3981 : AffineWireTree.Solves t3981 goal := N3981.conclusion
theorem solve3980 : AffineWireTree.Solves t3980 goal := N3980.conclusion
theorem solve3979 : AffineWireTree.Solves t3979 goal := AffineWireTree.combine t3979 l3979 goal solve3980 solve3981
theorem solve3978 : AffineWireTree.Solves t3978 goal := N3978.conclusion
theorem solve3977 : AffineWireTree.Solves t3977 goal := N3977.conclusion
theorem solve3976 : AffineWireTree.Solves t3976 goal := N3976.conclusion
theorem solve3975 : AffineWireTree.Solves t3975 goal := AffineWireTree.combine t3975 l3975 goal solve3976 solve3977
theorem solve3974 : AffineWireTree.Solves t3974 goal := AffineWireTree.combine t3974 l3974 goal solve3975 solve3978
theorem solve3973 : AffineWireTree.Solves t3973 goal := AffineWireTree.combine t3973 l3973 goal solve3974 solve3979
theorem solve3972 : AffineWireTree.Solves t3972 goal := AffineWireTree.combine t3972 l3972 goal solve3973 solve3982
theorem solve3971 : AffineWireTree.Solves t3971 goal := AffineWireTree.combine t3971 l3971 goal solve3972 solve3989
theorem solve3970 : AffineWireTree.Solves t3970 goal := N3970.conclusion
theorem solve3969 : AffineWireTree.Solves t3969 goal := AffineWireTree.combine t3969 l3969 goal solve3970 solve3971
theorem solve3968 : AffineWireTree.Solves t3968 goal := AffineWireTree.combine t3968 l3968 goal solve3969 solve3998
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro w cut hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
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
    have v3968 : Valid t3968 x := by
      refine push_valid 38 t3860 ⟨negLinear l3860, true⟩ x v3860 ?_
      change 0 < evalLinear (negLinear l3860) x
      rw [evalLinear_neg, e3860]
      exact neg_pos.mpr (hneg 5436 (by decide))
    exact solve3968 x (fun j => hw.nonneg _) (weights_mass w hw) v3968
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H4 := W113Vega13.PhysicalCase.solution
