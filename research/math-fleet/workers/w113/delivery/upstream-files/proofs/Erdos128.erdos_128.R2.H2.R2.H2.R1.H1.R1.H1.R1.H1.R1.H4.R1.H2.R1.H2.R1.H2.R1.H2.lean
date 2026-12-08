import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t3089 := AffineClosure.negative t1 l1
def l3089 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t3090 := AffineClosure.positive t3089 l3089
def l3090 : Linear 13 := ![1,-1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t4450 := AffineClosure.negative t3090 l3090
def l4450 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t4451 := AffineClosure.positive t4450 l4450
def l4451 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t5081 := AffineClosure.negative t4451 l4451
def l5081 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5093 := AffineClosure.negative t5081 l5081
def l5093 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t5094 := AffineClosure.positive t5093 l5093
def l5094 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t5095 := AffineClosure.positive t5094 l5094
def t5096 := AffineClosure.negative t5094 l5094
def l5096 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t5097 := AffineClosure.positive t5096 l5096
def l5097 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t5098 := AffineClosure.positive t5097 l5097
def l5098 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t5099 := AffineClosure.positive t5098 l5098
def l5099 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5100 := AffineClosure.positive t5099 l5099
def t5101 := AffineClosure.negative t5099 l5099
def l5101 : Linear 13 := ![-1,-1,-1,-1,1,1,1,1,-1,1,-1,-1,1]
def t5102 := AffineClosure.positive t5101 l5101
def l5102 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5103 := AffineClosure.positive t5102 l5102
def l5103 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t5104 := AffineClosure.positive t5103 l5103
def t5105 := AffineClosure.negative t5103 l5103
def t5106 := AffineClosure.negative t5102 l5102
def l5106 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t5107 := AffineClosure.positive t5106 l5106
def t5108 := AffineClosure.negative t5106 l5106
def t5109 := AffineClosure.negative t5101 l5101
def t5110 := AffineClosure.negative t5098 l5098
def l5110 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5111 := AffineClosure.positive t5110 l5110
def l5111 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5112 := AffineClosure.positive t5111 l5111
def l5112 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5113 := AffineClosure.positive t5112 l5112
def t5114 := AffineClosure.negative t5112 l5112
def l5114 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,1,-1,-1]
def t5115 := AffineClosure.positive t5114 l5114
def l5115 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t5116 := AffineClosure.positive t5115 l5115
def t5117 := AffineClosure.negative t5115 l5115
def l5117 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5118 := AffineClosure.positive t5117 l5117
def t5119 := AffineClosure.negative t5117 l5117
def t5120 := AffineClosure.negative t5114 l5114
def t5121 := AffineClosure.negative t5111 l5111
def l5121 : Linear 13 := ![1,1,-1,1,1,-1,-1,-1,-1,1,-1,1,1]
def t5122 := AffineClosure.positive t5121 l5121
def t5123 := AffineClosure.negative t5121 l5121
def l5123 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t5124 := AffineClosure.positive t5123 l5123
def t5125 := AffineClosure.negative t5123 l5123
def l5125 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t5126 := AffineClosure.positive t5125 l5125
def t5127 := AffineClosure.negative t5125 l5125
def l5127 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t5128 := AffineClosure.positive t5127 l5127
def t5129 := AffineClosure.negative t5127 l5127
def t5130 := AffineClosure.negative t5110 l5110
def l5130 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t5131 := AffineClosure.positive t5130 l5130
def t5132 := AffineClosure.negative t5130 l5130
def t5133 := AffineClosure.negative t5097 l5097
def t5134 := AffineClosure.negative t5096 l5096
def l5134 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5135 := AffineClosure.positive t5134 l5134
def l5135 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5136 := AffineClosure.positive t5135 l5135
def l5136 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t5137 := AffineClosure.positive t5136 l5136
def t5138 := AffineClosure.negative t5136 l5136
def t5139 := AffineClosure.negative t5135 l5135
def t5140 := AffineClosure.negative t5134 l5134
def l5140 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5141 := AffineClosure.positive t5140 l5140
def l5141 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t5142 := AffineClosure.positive t5141 l5141
def l5142 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t5143 := AffineClosure.positive t5142 l5142
def t5144 := AffineClosure.negative t5142 l5142
def t5145 := AffineClosure.negative t5141 l5141
def t5146 := AffineClosure.negative t5140 l5140
def l5146 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t5147 := AffineClosure.positive t5146 l5146
def l5147 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t5148 := AffineClosure.positive t5147 l5147
def t5149 := AffineClosure.negative t5147 l5147
def l5149 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5150 := AffineClosure.positive t5149 l5149
def l5150 : Linear 13 := ![1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t5151 := AffineClosure.positive t5150 l5150
def t5152 := AffineClosure.negative t5150 l5150
def t5153 := AffineClosure.negative t5149 l5149
def t5154 := AffineClosure.negative t5146 l5146
def l5154 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t5155 := AffineClosure.positive t5154 l5154
def t5156 := AffineClosure.negative t5154 l5154
end W113Vega13.C00

namespace W113Vega13.C00.N5095
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5095
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5095.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x12d1b8182640,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012b020604]⟩,⟨2,0xa29e3e62498,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x283d50731c48,0x1001010200110,[.raw 2 0x1f77fd7 27 0x132012e012b0605330530052c14240a230420021d021c02120f13]⟩,⟨2,0x37664b9e1c8,0x1010010001121,[.raw 2 0x1df7f5d 15 0x13302052e1e2b01270c1d0a191e0b]⟩,⟨2,0x22f587e4da70,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1340a57ee614,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x7941d884bb8,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x9c9429fc540,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x79dad61418,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d0205330a320a300a2e0f2b0a240a22041d0419020d1415]⟩,⟨2,0x34bffaf44f0,0x110101211001,[.raw 2 0x35ddd7d 27 0x5330530052c14240a230420021d021c02120f130132012e012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5095.length) := [(0x8cbc379783a0,0,50),(0x1472963121ae0,12,12),(0x368d1cd70048,12,17),(0x50ef102e6a08,12,18),(0xc1fb5f5d7e70,12,25),(0x1c6ee23171eb4,12,43),(0x232256a48de0,13,29),(0x5a2cd27faeb4,13,43),(0x39193c5ce73c,13,46),(0x5a1bb955114c,13,51),(0x5e5a71ea390,14,14),(0xa5138cb6d60,14,18),(0x13c0b76a78a0,14,29),(0x19c220b5fef4,14,43),(0x43d653b899b8,14,46),(0x784249bab978,14,51),(0x2ce88494cf7a,16,51),(0x39509885f184,17,46),(0x11e3b7b91e12,17,51),(0x1acc170d80b0,18,24),(0x13479079c038,18,29),(0x8c3c9c8d328,18,50),(0x4c874c4ab6fc,19,43),(0xe7544468740,20,24),(0xee2a543812c,21,36),(0xc26bdc24364,22,36),(0x3219bd86a84,23,40),(0xeefce2285b8,23,50),(0x108945d74390,24,24),(0x51292092ae78,24,29),(0x64443896b8c0,24,34),(0x53ec02b5d988,24,36),(0x9d1151e61054,24,43),(0xf6068f7f69a8,24,44),(0xbf6e63406e74,24,46),(0xc62f4efe1868,24,51),(0x375d566de288,25,34),(0x378f755508,25,39),(0x49e61b5a567c,25,46),(0xa09fdc321a0,25,47),(0x1e3f95f6e080,25,50),(0x342dfc22a264,26,36),(0x236923a8d5e0,26,51),(0x4054b9e4e5c8,27,36),(0x1e997b95ab4,27,50),(0x1799e9f249f8,29,29),(0x13a4429d9830,29,31),(0x803e37aa884,29,36),(0x6e761496988c,29,44),(0x1e4d1f5c6c70,29,45),(0x8ee3d84094d0,29,46),(0x511be6a27a26,29,51),(0x61a0132da2c,31,50),(0x1557d4c0c400,32,32),(0x1079f10bdd140,32,36),(0x1e47f33c6ac,32,40),(0x2c2e192c9854,33,51),(0xe17cb6be11c0,34,49),(0x4298057943cc,35,47),(0x3b61bb35ae3c,36,43),(0x8a690ccd2c6,36,45),(0x4ffc2d9bc516,36,46),(0x1e4eb5a39efe6,36,50),(0x7a1dcb6a799,39,51),(0x44a618f15ba,40,48),(0x45526f61538,40,49),(0xa5158c86884,43,43),(0xd4b714968534,43,45),(0x102bc10fbd6a8,43,46),(0x68d1ba043df6,43,47),(0x1a1c3f62bc7a,43,50),(0x43639c1f778,43,51),(0xef611b71230e,44,44),(0x498216ed053a,44,49),(0x1456b687881dc,45,46),(0x966f771ce9b8,45,49),(0x132db25e7d1d,45,51),(0x84e01fdaf118,46,46),(0x9d9c2960a1d6,46,50),(0x8dce7e941b1b,46,51),(0x235f6a9aff,47,51),(0x708df652252a,48,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5095 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5095

namespace W113Vega13.C00.N5100
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5100.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x8974f9ce9cb3fc,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1320201330130012d06]⟩,⟨2,0x73fdb103752850,0x1011020000111,[.raw 2 0x1d7ffd5 29 0x132022d37053414330f31052e0a2c0a2b3c2406200a1f021902122819]⟩,⟨2,0x9db37939812b70,0x1011010000211,[.raw 2 0x1d77ff5 10 0x132020135012c012b06]⟩,⟨2,0xe2ca4a6cf898fc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x33bd1946a24f3c,0x102101111000,[.raw 2 0x37dd57f 10 0x1330130012d06013202]⟩,⟨2,0x9d6ea4df410b78,0x1001020111000,[.raw 2 0x1f7f57f 21 0x137023c31012a012946240a210a1f0e1b0a187811]⟩,⟨2,0xa983ffa40a3ae8,0x1001010121000,[.raw 2 0x1f7777f 30 0x137025f355f326e310a2f642b0329142422212e1d02190213020d01cd19]⟩,⟨2,0x9e5d1e2bef333c,0x1010010201110,[.raw 2 0x1df7f57 10 0x136020c040133020004]⟩,⟨2,0xd52910eadb0c8,0x1001120111000,[.raw 2 0x1f5f57f 19 0xf37052c1424021d041802140212140f013102]⟩,⟨2,0x1f9ef016e4e2f4,0x1001010112000,[.raw 2 0x1f775ff 8 0x13702012d020004]⟩,⟨2,0x535ec41b60f18,0x1000120111100,[.raw 2 0x1fdf55f 23 0xf370a3505320a31052b2824021a0618020f2313012c02]⟩,⟨2,0x4d536172760460,0x1001010211000,[.raw 2 0x1f77d7f 16 0x1370201330132012d0224022302000c]⟩,⟨2,0x1ad1a87df8e724,0x110101200111,[.raw 2 0x35ddfd5 16 0x1330132012d0224022302000c013702]⟩,⟨2,0x355ae60911913c,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020a3705340f32052c0a2b14241422021d08191913]⟩,⟨2,0x31bec7d237d888,0x101101210001,[.raw 2 0x375ddfd 10 0x1330200040136020c04]⟩,⟨2,0x492365e94f52a4,0x10010101120,[.raw 2 0x3df775f 12 0x13602013401330132022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5100.length) := [(0x222f0a9bd61c4d0,12,25),(0x4e95189d6d5a210,12,26),(0x23130038088b648,12,33),(0x6d547efcea72c2c,12,43),(0x61594cd98637f48,12,52),(0x135793097ff00f60,12,53),(0x7beafbd2b2f20c,13,46),(0xeff305126f47a8,13,52),(0x6c17a7c55a8f5c,13,55),(0x1ce61433486e374,14,43),(0xed81c2fb2d55cc,14,46),(0x1c1ee276dc72e78,14,50),(0x6124eea762faa4,14,55),(0x1c283bc45a817c4,16,43),(0x1236cfa2f6f0f6c,16,50),(0x294cd6cdde9d0f0,17,36),(0x1b6a1da05113378,17,46),(0x13e1c0ebf0aba58,18,36),(0x2a3f5e104768dd4,18,43),(0x1137b1227fdb7a4,18,49),(0x179a7d6c43e310,21,36),(0x565b65af3733fb0,22,36),(0x234c2ec9cc545b8,22,49),(0x15136c40cab7abc,22,50),(0x9ccecd9d719298,22,55),(0x974c2299d82530,23,46),(0x24713be17cc4fc0,24,34),(0xd9db8df5a0c68c,24,45),(0xb7c2f72b3f607c,24,46),(0x4bdd82156452e98,25,34),(0x14bf4b82b0404a,25,46),(0x81ad60efadd2f0,26,55),(0x114a63c132f3db0,27,46),(0x218ccb81e91fec,27,50),(0x46624854ecd5d4,28,55),(0x8ab4051a36c198,29,29),(0xceb4bb9c9dafb8,29,50),(0xd16f9592b63f78,29,53),(0x9d5e2196388534,29,54),(0x24690ad9a629a78,30,55),(0x16f1514c2e62010,31,34),(0x26037a056e3fe78,31,36),(0x26ce8ac48c259c,31,40),(0x1cdcae7e0390de8,31,44),(0x17a5d92ee847150,31,46),(0x2f4e251230db8c8,32,36),(0x233f08e8fce3620,33,34),(0x410d00e034090c0,33,36),(0x12c6492fb40d9c0,33,45),(0x11d69871681748,33,47),(0x11d6bb29cae2e40,33,54),(0x12d8f0e97039540,34,49),(0x1a9e57578e0a5f0,34,53),(0x9af1c983ab08b8,36,39),(0xe9f19d5128466c,36,52),(0x1f91e73a39aaa8,36,53),(0x4de6aa2cf79554,39,43),(0x19a41db74566cb,39,46),(0x1bcd2a230d0e72,39,50),(0x485bf95f6fb6,39,55),(0xdbb72517b76da,40,43),(0x2a4802d37fe7a0,40,48),(0x1a39d39adf8da8,42,50),(0x18d7a95a4382424,43,47),(0x5e77b6dd52ddce,43,52),(0x271a6b304f82e52,44,50),(0x7cbfd6f29909a2,45,45),(0xc6e5d3d64aac93a,45,49),(0xaddafa72cd941b,46,46),(0x294c5bfc39d1fe,46,52),(0x1d2307ed2ea1e2e,47,52),(0x8633c60915ef63e,47,54),(0x103c507983ce2cc,50,54),(0xc72aeb9d2a175c,52,52),(0x1828afbdc290fd6,52,54),(0x3d6f11276d929da,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5100 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5100

namespace W113Vega13.C00.N5104
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5104.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x20bbf,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,65423,0x1210010001111,[.raw 2 0x1df7f55 10 0x13a0130012d06013302]⟩,⟨2,0x2ffa2,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13a0201330130012d06]⟩,⟨2,19303,0x1001010111200,[.raw 2 0x1f7757f 14 0x13801320130012d012b0a013702]⟩,⟨2,41847,0x1000120111100,[.raw 2 0x1fdf55f 25 0xa3a0a38053605350a30052d052b1e24022108181e15012c02]⟩,⟨2,38602,0x110101001120,[.raw 2 0x35ddf5f 29 0x12d02053a0539053605320a30052e052b0a240a22041d041902181419]⟩,⟨2,60110,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,65654,0x1001010111002,[.raw 2 0x1f7757f 6 0x13002013702]⟩,⟨2,0x1d021,0x1010010201110,[.raw 2 0x1df7f57 19 0x13a01360130012f012e012d020d0133020004]⟩,⟨2,0x2359d,0x110101000211,[.raw 2 0x35ddff5 14 0x13702013801320130012d012b0a]⟩,⟨2,4594,0x111021000011,[.raw 2 0x357dff5 25 0x12c020a3a0a38053605350a30052d052b1e24022108181e15]⟩,⟨2,0x1aeb3,0x1101001010021,[.raw 2 0x177ddfd 19 0x139021436052b1424021d021b02170414190f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5104.length) := [(2619,0,0),(6537,0,1),(7381,0,2),(6582,0,3),(6287,0,4),(6924,0,5),(6356,0,6),(6342,0,7),(6600,0,8),(7775,0,9),(5444,0,10),(6350,0,11),(6892,0,12),(3350,1,1),(6662,1,2),(6577,1,3),(6598,1,4),(6285,1,5),(6731,1,6),(6341,1,7),(6703,1,8),(6162,1,9),(6753,1,10),(6583,1,11),(6603,1,12),(3092,2,2),(6505,2,3),(6566,2,4),(6096,2,5),(6817,2,6),(6491,2,7),(6698,2,8),(5628,2,9),(7335,2,10),(6805,2,11),(6077,2,12),(3256,3,3),(6597,3,4),(6591,3,5),(6476,3,6),(6588,3,7),(6431,3,8),(6533,3,9),(6498,3,10),(6450,3,11),(6572,3,12),(0x1b48b2,3,54),(3592,4,4),(6647,4,5),(6357,4,6),(6459,4,7),(6243,4,8),(6204,4,9),(6359,4,10),(6055,4,11),(7345,4,12),(3427,5,5),(6316,5,6),(6903,5,7),(6231,5,8),(6813,5,9),(6406,5,10),(6470,5,11),(6465,5,12),(3340,6,6),(6358,6,7),(6710,6,8),(6371,6,9),(6692,6,10),(6618,6,11),(6506,6,12),(3355,7,7),(6391,7,8),(7221,7,9),(6094,7,10),(6474,7,11),(6534,7,12),(3417,8,8),(6265,8,9),(6870,8,10),(6760,8,11),(6189,8,12),(3328,9,9),(6847,9,10),(6917,9,11),(5617,9,12),(3079,10,10),(6460,10,11),(6982,10,12),(3389,11,11),(6118,11,12),(3632,12,12),(93409,12,57),(5168,14,54),(22207,18,54),(76282,22,54),(0x52950,24,35),(0x262f0,24,45),(0x3acbd,24,47),(0x1034e7,24,50),(0x22c30,24,57),(0x21887,25,45),(18446,29,32),(0x131501,29,35),(0x23ea7,29,45),(0x42cff,29,49),(0x74f77,29,50),(0x1b6e2,29,53),(45545,29,56),(38892,31,40),(0x2a706,31,47),(0x39eff,31,58),(5284,33,40),(0x85280,33,45),(0x1fec1,33,46),(0x3d314,34,43),(0x4cb6a,34,49),(0xd0136,34,53),(0x2455e8,34,56),(0xb2a58,35,36),(0x5a819,35,43),(0x83f41,35,48),(0xc41c0,35,54),(0xac522,36,45),(0x3d7a2,36,47),(0x1214f4,36,50),(27175,36,57),(0x17e6e0,36,58),(72963,39,43),(62133,39,54),(11753,40,43),(92806,40,50),(22536,40,53),(31033,40,54),(11979,40,57),(0x39e53,43,43),(0x969fc,43,45),(0x18ad61,43,47),(0x1a93c,43,50),(0x4b6e3,43,57),(0x1df78,43,58),(0x258cd1,45,50),(0xa7ca3,45,53),(0x112059,45,54),(0x20045,45,55),(0x1dec6e,45,56),(0x81ee3,46,48),(0x6c7a0,46,49),(0x20edfd,46,50),(0x20a23f,46,53),(0x2cda6,46,54),(0x38bc8,46,56),(0x1fb3bc,47,48),(0x92a53,47,53),(0x849cb,47,57),(0xa176b,48,56),(0x9cf06,48,57),(0xb994e,48,58),(0xe24a8,50,54),(0x4596d,50,56),(0x3441db,50,58),(0x4a744,52,57),(0x19e0bc,53,58),(0x2e6212,54,58),(0x26ccd,57,57),(0x224d6c,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(600,![11,-10,-4,-1,-30,9,-3,13,5,35,-9,19,-40]),(94352,![1,-1,1,0,-3,0,0,3,0,-4,-4,4,3]),(453,![40,-2,-26,-1,4,-5,1,10,-6,-28,26,6,-15]),(1584,![17,-14,-26,5,25,33,-26,26,-40,23,-28,-23,19])]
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
theorem conclusion : AffineWireTree.Solves t5104 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5104

namespace W113Vega13.C00.N5105
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5105.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x575e9c332ba839cdc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xd7c75ea841a3658b8,0x100100111200,[.raw 2 0x37df57f 25 0x12b02193a053919354b321e31142e052d01280621060e4615]⟩,⟨2,0xd26e83c9b54eba874,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13a020c04013102]⟩,⟨2,0x2a5d0fb65f9f46dc,0x1001020111001,[.raw 2 0x1f7f57d 16 0x1300201380132012d012c012b02240c]⟩,⟨2,0x7ed901f566fa0f25c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x4f115b604adb4bf0,0x1001010111002,[.raw 2 0x1f7757f 6 0x13002013702]⟩,⟨2,0x702358cf081d7b610,0x1001010111200,[.raw 2 0x1f7757f 14 0x13801320130012d012b0a013702]⟩,⟨2,0x8c1a056abb6621ae4,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04013a02]⟩,⟨2,0x131a7a055f08d9df14,0x1101001010021,[.raw 2 0x177ddfd 29 0x13902053a018236142b012a6e240a220c1f141d0c180817141401a017]⟩,⟨2,0x6f0cd677ca598c70c,0x110012000111,[.raw 2 0x35f7fd5 8 0x13102013a020c04]⟩,⟨2,0x6c41bac6101f1afb4,0x1011010000211,[.raw 2 0x1d77ff5 29 0x132020a3a053905380a350f31052e232b0620061f0219021204113719]⟩,⟨2,0xe4da6be7c46d43a4,0x1012010000111,[.raw 2 0x1df7fd5 26 0x13202643a41344133322c642b02280227061e061c061801e615]⟩,⟨2,0x3f9ba52531ce10578,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x67317497ec25d5ef8,0x10110101120,[.raw 2 0x3dd775f 29 0x53a018236142b012a6e240a220c1f141d0c180817141401a017013902]⟩,⟨2,0x2c9f0b75a4c4934dc,0x101101010021,[.raw 2 0x375ddfd 18 0x13a01390132012c012b02240c0136020c04]⟩,⟨2,0xa576bc2b9c74f5d0,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1310222020c06013a02]⟩,⟨2,0x9c5873a02117b41fc,0x110101000211,[.raw 2 0x35ddff5 14 0x13702013801320130012d012b0a]⟩,⟨2,0x76fa1ccc959bed218,0x1010010201110,[.raw 2 0x1df7f57 10 0x136020c040133020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5105.length) := [(0x10ede54cd87175e2f0,13,50),(0x38fb909476b63f9f4,14,43),(0x3c33e90a1fa156fd0,14,54),(0x1d02db1936a6701340,15,43),(0xf8a7d359fb1b85194,15,57),(0xff3313c6dd5e1d6c0,16,50),(0x137e4f8df04ee94334,16,53),(0x3c31311dc6b2e27fe0,16,54),(0x9631d0750337f45e28,18,36),(0x3801224d72d9ec918c,18,54),(0x199bd588070992296c,18,58),(0x13fac7c79f5f297498,20,48),(0xaf68981bee8e4f490,22,36),(0xdf598ad41922aa3d8,22,46),(0x187f39b3e7cd005a5c,22,48),(0x1a4a3a36df1ace0a94,22,50),(0xed6859abfc28ce74,22,54),(0x3690d4b9fd499e2ba8,24,35),(0x80029fb6c23af4cec,24,47),(0x201db981283c356420,24,50),(0x66b45730e04219f30,24,57),(0xb35c329869d9a8a8e,25,50),(0x45d5446c4736c9a40,29,29),(0xf7004dfba031592a0,29,32),(0x279c41699c300a9084,29,48),(0xe960a95130c0e1b64,29,49),(0x1d65392f7835e17a38,31,36),(0xc279d62b9af713418,31,54),(0x189c194d451cbcea18,32,36),(0x131dc9ff17ea6f580,32,43),(0x125c93aee22a6261c,33,40),(0x1c6322c48dd93dd6b4,33,54),(0x27f6dfddcf262b420c,34,48),(0x1eeefc7533882449c,34,49),(0x4ce66996b6f2d838a8,34,53),(0x27696e8e222c4b2310,34,56),(0x173b3b3f94d052d50,34,58),(0x2ae4a29422cdbd054,36,39),(0x5fb8f3932913196e0,36,40),(0x4860448e073044f30,36,42),(0x6ebe3457ab868c3f94,36,45),(0xd66aa590068643e8,38,43),(0x1474ebdeea156e577,39,50),(0xc534d75d13b07090,39,54),(0x1175511b11cdb2690,40,43),(0x83f61ca45e7484e32,40,48),(0x43c8916e1c8ee7c5e,40,50),(0x705fb24b47d9d4c,40,54),(0x1174a7a0057cde572,40,57),(0x5460100490701ba20,40,58),(0x11aa6032d394dc6f6,41,50),(0x2e08eabea9da451be,42,50),(0x1496b6abb93937eaec,43,47),(0x3eb612fd92a5d66856,43,56),(0x4e549c9eb20f36a7a0,43,57),(0xc3197eb3a95234d8d8,44,49),(0xce2ed9e64d8ccc122,44,55),(0x2a6a0d99d419f14158,45,49),(0x214f0c3758ae9b1cf6,45,56),(0xd9a54f04798758b6e,46,46),(0xae706a9f0ec4b45a4,46,48),(0x4741dfdd3da7a6960b,46,50),(0xbc0109f149f504f4,46,53),(0xc57b279886014a0b7c,46,58),(0x5e2f405c415a1f5994,47,52),(0x41d3c02a20539bf79e,47,54),(0x1eb1fbcea13ab007e0,47,57),(0xb44ca7bbb24261cfc,47,58),(0x4114fe91e967d5d04,48,48),(0x80b4945cb353b3b7ee,48,57),(0x138b81896ea13a58fe,52,57),(0x2844c09299e1148a8,53,54),(0x9ddbe4a1442a87b11c,57,57),(0x3839ee690a8e559a8,58,58)]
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
theorem conclusion : AffineWireTree.Solves t5105 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5105

namespace W113Vega13.C00.N5107
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5107.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x84b36be5016d40dee1a6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x15ea9a2d54e27d52f9e54,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201350132012c06]⟩,⟨2,0x1bcaac0d036a2cc5ca9b4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x34b4a774c99e86574052,0x100100211100,[.raw 2 0x37dfd5f 34 0x12b02018737413614343c322d2f01872e08282823121d24191e160a15020d01fa1b]⟩,⟨2,0xa7cf7a90f396b993761e,0x1000120111100,[.raw 2 0x1fdf55f 29 0x193a0a38053605320530052f0f2b1424062102190618060d2819012c02]⟩,⟨2,0x18efcd9c937a082788e92,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1320201330130012d06]⟩,⟨2,0xf9f7070475594b07735e,0x1011010000211,[.raw 2 0x1d77ff5 10 0x132020135012c012b06]⟩,⟨2,0x485ca6dfc3f58db85d16,0x1001020111001,[.raw 2 0x1f7f57d 27 0x13002233a143805360a321431142d052c0f2b0e1d0210040d1e17]⟩,⟨2,0xc821bf49e92ab2226c7e,0x1001010111002,[.raw 2 0x1f7757f 6 0x13002013702]⟩,⟨2,0x86a7ee606d83b5514e2a,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x2c789aa1847169775292,0x1001210110001,[.raw 2 0x1f775fd 12 0x13301320130022408012d02]⟩,⟨2,0x2906bd762582ff4285eb4,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x4cd5882c01f00c2a8de6,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13a02322c012902842328203e1d141a141614130a0d01cd13]⟩,⟨2,0x71c986d3d2ab2a5919b2,0x1001010111200,[.raw 2 0x1f7757f 14 0x13801320130012d012b0a013702]⟩,⟨2,0x2191e438cc0098a1c0cb6,0x1010010201110,[.raw 2 0x1df7f57 10 0x136020c040133020004]⟩,⟨2,0x6a88ff6f3cc60e5c3914,0x102101111000,[.raw 2 0x37dd57f 10 0x1330130012d06013202]⟩,⟨2,0xaad2637d41a6946a1068,0x110102001110,[.raw 2 0x35dff57 8 0x12d020138020004]⟩,⟨2,0x5b94856027911e99cf04,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x207707336d381dcce4e6,0x110201001110,[.raw 2 0x35fdf57 12 0x12d02013301320130022408]⟩,⟨2,0xd1ecd9252e05523aa378,0x111001210011,[.raw 2 0x357ddf5 25 0x322c012902842328203e1d141a141614130a0d01cd13013a02]⟩,⟨2,0x78f6271012614917050,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5107.length) := [(0x64e12cc7c5b8f3b262ee,3,40),(0x928ade0081785e1bc430,13,50),(0x1f7440f7327fd0de9e016,13,52),(0x1fd7864370b41e9b2cae8,14,44),(0x1317325c64fe8481cf7c,14,45),(0x239987c75c03bb2c9321c,14,50),(0x26ce0a1db1b5b6a0df63a,14,52),(0x33380bd5c20f8007bf7ac,15,52),(0x39567bd69441fdaf618ae,15,54),(0x1b59373c4c4d0ab048d78,16,33),(0x13c5b66efc7d0211a6c08,16,43),(0x13591b86d0907be0225c6,16,49),(0x2143661d19221673c1582,16,50),(0x36c562a5dae658f1c2686,16,52),(0x138789775f9482edbc520,16,53),(0x270b61c9e715adbe4eab8,17,52),(0x68b5486a9f128636cd28,18,23),(0x326171827445b5bdcfc7c,18,24),(0x68bdf2ddf7dfccabbe14,18,31),(0xe25a14c6eda1752910f4,18,52),(0x1c6726bc61e9f290a1ad8,18,56),(0x1ee33473b8bcabd1f31d2,18,58),(0x2c7ce97ede0bebc939368,19,43),(0xb8009929717176c859cc,19,52),(0xb880b1e2cdd6666254de,19,53),(0x2506c4e93e2190319c7ac,19,56),(0x312c47887484055e7588a,20,54),(0x10c535f24a2b012040ed8,21,29),(0x3d9f64d27db3c0ccda74,22,24),(0x1ff655a42b773b279f6f8,22,25),(0xb123597767676acab34c,22,33),(0x398853194f885f419a604,22,50),(0x3242ff665ca7c51746bd4,22,54),(0x60fead4ce34d26e8b948,23,58),(0xa281cc9d3a1ef7d2b5688,24,34),(0x1c4b2179802b3ceba9684,25,35),(0x103a475ce2190ad759ab2,25,46),(0xdd2e3849eba2449ade26,26,52),(0x47727c2d961a8a0f40c88,26,58),(0x2e7e9cbde8a32541a59a2,27,50),(0x3fe57a07ba385a32405a0,28,29),(0x182298ed7fa946c67ea4e,29,44),(0xc5400270709ddac08b0c,29,46),(0x23ada255a43010a6a9066,29,51),(0x484765729185dbe9bb348,31,45),(0x7ccb0a9c081d9dbbeb6a,31,50),(0xd0d70db45638d33a7506,31,55),(0x8b7cd76349c6c052ca3d0,33,35),(0x37a2691a4eb8f7350dc,33,40),(0x2b7b08314268abcd7c430,33,47),(0x12647a30b0856431b135,38,43),(0x1fa16e7e5b096893a8be,38,45),(0x727d58391c6f817b1c49,38,54),(0x14ecc9007dbffc84c0265,38,58),(0x2dd3f056c59bb47855ce,39,43),(0x64a4d5348c6f765e6a45,39,49),(0x88a74a72d38c299eb837,39,56),(0x5cc047c495955c952529,40,43),(0x114fc6f2e1995899bcdbf,40,48),(0xcf478a2a289dc5caf22f,40,49),(0xf77bf02a9d528c383b4,40,57),(0x2f5ff4bb39a578bbecc2,40,58),(0x5b58cd58c889d37560b7,41,43),(0x57e3903eb58a43ad2644,41,53),(0x4f761245f3cc36cbfd67,41,54),(0x81616901bbf4be8bd1e,42,45),(0x729b059eb050f3aa62b5,42,50),(0xbffb366af79043c7836a,42,58),(0x18b2caf57275bbe1fdd93,44,44),(0x82854c098b24d6bf86896,47,54),(0x3bda24cbf5e53a45e49c4,54,54)]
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
theorem conclusion : AffineWireTree.Solves t5107 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5107

namespace W113Vega13.C00.N5108
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5108.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0xf901e07082d48280,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201350132012c06]⟩,⟨2,0x36dc45e13288aeb8,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0xc930f42ea7482ec,0x1001010110021,[.raw 2 0x1f775fd 16 0x13a01320130012e012b02240c012d02]⟩,⟨2,0x57ac0d7e366078f4,0x1001012110001,[.raw 2 0x1f775fd 8 0x138020004012d02]⟩,⟨2,0x12c9494de7d3d528,0x1001020111001,[.raw 2 0x1f7f57d 16 0x1300201380132012d012c012b02240c]⟩,⟨2,0x49f43209465238e0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1136ba01ddc9bdb0,0x1001010121001,[.raw 2 0x1f7777d 16 0x13002013a01380132012d012b02240c]⟩,⟨2,0x9ee9936e1595a458,0x1001010100120,[.raw 2 0x1f777df 16 0x132012e012b06013a0130012d022408]⟩,⟨2,0x67eef0625587eef0,0x1001010101120,[.raw 2 0x1f7775f 16 0x1320130012e012d012b0a013a022404]⟩,⟨2,0x69649f4cbc32fe74,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1320201330130012d06]⟩,⟨2,0x3fc20a43a48937e4,0x1011010000211,[.raw 2 0x1d77ff5 10 0x132020135012c012b06]⟩,⟨2,0x259643e76a5d1630,0x1000120111100,[.raw 2 0x1fdf55f 16 0x13801320130012d012b02240c012c02]⟩,⟨2,0x10339cea41e60e48,0x1000110121100,[.raw 2 0x1fd775f 16 0x13801320130012d012b02240c013a02]⟩,⟨2,0xefae9ff6ce7bc44,0x110101010021,[.raw 2 0x35dddfd 16 0x13a02240401320130012e012d012b0a]⟩,⟨2,0x4243ec43bb0b5f48,0x20110101100,[.raw 2 0x3fd775f 8 0x13902013a020c04]⟩,⟨2,0x1f7681c8bc9df210,0x10210101100,[.raw 2 0x3df775f 12 0x13902013401330132022408]⟩,⟨2,0x55dbd5d7cce04190,0x10120101100,[.raw 2 0x3ddf75f 16 0x13902013801340132012c012b02240c]⟩,⟨2,0x1db14749f755cf30,0x1011011200011,[.raw 2 0x1d75ff5 30 0x143a4b3719361432192f4b2e0428021d141916160215020d018219012b02]⟩,⟨2,0x2c7cd9f9ff7bb638,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2a484c3e46e9d0b8,0x102101111000,[.raw 2 0x37dd57f 10 0x1330130012d06013202]⟩,⟨2,0x2ae3608a6882df40,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013a02]⟩,⟨2,0x8b9fcc5b4867ce0,0x1101001210011,[.raw 2 0x177ddf5 21 0x53a0534052b142302190613020e0a0c1911013902]⟩,⟨2,0x9bfc0a920bcd0a0,0x1101201010011,[.raw 2 0x177ddf5 12 0x13401330132022408013902]⟩,⟨2,0x26b48b324b45b9bc,0x110101011021,[.raw 2 0x35ddd7d 16 0x13a0130012d0224080132012e012b06]⟩,⟨2,0x1a0b03aacaf4d3c0,0x101101210001,[.raw 2 0x375ddfd 10 0x1330200040136020c04]⟩,⟨2,0x5004bdfd96052954,0x110102001110,[.raw 2 0x35dff57 8 0x12d020138020004]⟩,⟨2,0x270317fce9bba954,0x110101000112,[.raw 2 0x35ddfd7 6 0x13702013002]⟩,⟨2,0x63637417d8f997c8,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x25a87e3435f63f8,0x110101001120,[.raw 2 0x35ddf5f 16 0x12d02013a01320130012e012b02240c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5108.length) := [(0xee2fd0e5bdc65dd0,12,26),(0x1471ffd40579e8890,12,31),(0xa520eb1bdde3aa7d8,12,43),(0x808f827533b5c698,12,54),(0x98c42a0fd38dd744,13,45),(0x107b983bb11d8a4e8,13,52),(0x707efd2906c7b480,14,36),(0xf01e3798eb2c7818,14,46),(0xd03c86870d2fc2b8,15,52),(0x7bb9d87240988a08,16,43),(0x19c9d1884b9d9e248,16,48),(0x1fcfad200c911c9f8,16,49),(0x1946c3e8f5df11d3e,16,50),(0x30d23f131ad10b18,16,52),(0xe464abe6e39f8688,16,53),(0x3765f0ae89457a200,17,36),(0x550815a408fed8b8,17,46),(0x5ef2bf7661b50a60,18,24),(0x217ad9c0e46f51e20,18,46),(0x185d8949e0e61ebbc,18,50),(0x38c5be4673d9ed8,18,56),(0x1496f8462c4aa7e58,21,46),(0x5a5c80603037f1a2,21,50),(0x598398d2c2678238,22,46),(0x32885bb454c72ac86,22,50),(0x6ddc223c5f505c320,24,34),(0x20d0f486f62f87360,24,35),(0x11d728933d9b7b60,24,40),(0x18cf82471316e3604,24,45),(0x6928226f0dddb642,25,50),(0x97d2fbb5d1dce658,28,36),(0x3485422a1a95a990,29,29),(0xec4fae179a157e98,29,36),(0x805e95685124608,29,40),(0x13c29ecf1e99b1700,31,34),(0x1d5ca6d4aedf1838,31,40),(0x7f16f4dacc6bd870,31,45),(0x19f0d4ed7e21806,31,50),(0x5480440aa9717c338,32,36),(0x4e228edf320325d0,34,53),(0xa53b63605bb8b5bb8,34,56),(0x267d7fbb6bbbc0458,35,43),(0x10c3db1be516f69c,36,42),(0x5c57e83334ac05478,36,43),(0x3cce32176f4040778,36,47),(0xdc1e3092097fef2fe,36,50),(0x30709665506ea2c0,36,55),(0xa486f3af7224dc0,39,57),(0x497ce959f646e038,40,48),(0x10be611fc5ebced8,40,50),(0x291bcb7c5bce778,40,57),(0x12afe56e5bba5feac,43,43),(0x3e416159a542d69bc,43,52),(0x4f4b31a897d9fddc8,43,54),(0x23003e072f71e73e8,44,44),(0x51a99186f0e7e6578,45,45),(0x3672a4c55fab91b54,46,46),(0x65da799469799bb5,46,50),(0x39f30600728ed0640,46,57),(0x66849d3f9ab2b930b,49,50),(0x1fb3a090a04d21fc4,52,52),(0x2616ad76164b2e2e0,54,54),(0xec19acefe4afdffc,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5108 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5108

namespace W113Vega13.C00.N5109
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5109.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x54eb7,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,28031,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,74864,0x1011011000211,[.raw 2 0x1d75ff5 8 0x132020604012b02]⟩,⟨2,0x27d28,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,65226,0x1001010111002,[.raw 2 0x1f7757f 6 0x13002013702]⟩,⟨2,49192,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1320201330130012d06]⟩,⟨2,0x2d00a,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,35903,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩,⟨2,51512,0x110101000112,[.raw 2 0x35ddfd7 6 0x13702013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5109.length) := [(10861,0,0),(21690,0,1),(21684,0,2),(21702,0,3),(21698,0,4),(21712,0,5),(21714,0,6),(21740,0,7),(21682,0,8),(21724,0,9),(21710,0,10),(21682,0,11),(21737,0,12),(10769,1,1),(21660,1,2),(21818,1,3),(21730,1,4),(21684,1,5),(21702,1,6),(21700,1,7),(21838,1,8),(21716,1,9),(21730,1,10),(21794,1,11),(21669,1,12),(10859,2,2),(21790,2,3),(21710,2,4),(21684,2,5),(21638,2,6),(21646,2,7),(21794,2,8),(21662,2,9),(21702,2,10),(21774,2,11),(21657,2,12),(0x4160ea,2,46),(10816,3,3),(21668,3,4),(21670,3,5),(21690,3,6),(21664,3,7),(21662,3,8),(21684,3,9),(21698,3,10),(21674,3,11),(21681,3,12),(0x4682c,3,29),(0x2edb20,3,46),(10833,4,4),(21710,4,5),(21700,4,6),(21720,4,7),(21674,4,8),(21696,4,9),(21692,4,10),(21670,4,11),(21685,4,12),(10864,5,5),(21716,5,6),(21682,5,7),(21706,5,8),(21686,5,9),(21706,5,10),(21686,5,11),(21709,5,12),(10877,6,6),(21694,6,7),(21682,6,8),(21722,6,9),(21724,6,10),(21704,6,11),(21699,6,12),(0x1642e8,6,29),(10874,7,7),(21668,7,8),(21748,7,9),(21722,7,10),(21678,7,11),(21739,7,12),(10814,8,8),(21650,8,9),(21678,8,10),(21662,8,11),(21677,8,12),(10868,9,9),(21684,9,10),(21672,9,11),(21759,9,12),(26061,9,46),(10851,10,10),(21684,10,11),(21691,10,12),(10829,11,11),(21667,11,12),(10870,12,12),(0x21d0f8,12,48),(43771,12,50),(0xd1807,12,52),(0x2e774,13,48),(26192,13,52),(0x1df01,13,54),(48610,14,56),(0x27748,15,56),(23192,23,29),(52252,24,36),(9866,24,40),(0x1068c6,24,44),(56821,24,48),(53096,24,51),(0xaab3f,24,56),(1559,25,40),(0x58f93,25,47),(44495,26,56),(0x1e3e5,29,29),(0xb582c,29,44),(30906,29,48),(0xa32f4,29,54),(26056,31,51),(0x41694,32,36),(85673,32,46),(0x5faf0,32,56),(25371,33,40),(55522,33,46),(0xa8b37,33,56),(0x7f471,34,48),(0x141477,34,53),(0x7c6b1,35,50),(0x5115f,35,54),(99926,36,40),(83193,36,45),(0x56a08,36,47),(0x34dfc3,36,50),(0x35966b,36,51),(0x2ad72e,36,54),(76486,40,48),(81927,40,50),(26633,40,53),(74557,40,54),(0x135ae4,43,43),(0x2c39b1,43,46),(0x369935,43,47),(0x1ae45f,43,48),(0x21da33,43,50),(0x1e40fa,43,56),(0x4cca1,44,45),(0x45d18,44,54),(0x10b479,45,49),(0x21fc6,46,48),(0x34a1e1,46,50),(0xa273b,46,52),(0x2640be,46,53),(0xc5e55,46,54),(0x95583,47,50),(0x46e76,47,52),(0x20e05a,47,53),(0x27a52,48,48),(0x87ed3,48,50),(0x9198b,48,56),(0x1abf1d,49,56),(0x226415,50,50),(0x7521a,50,53),(0x1fc3c,50,54),(0x2afa1a,50,56),(0x1bc6a,52,52),(0x65aa9,52,54),(0x773e4,52,56),(0x1d5718,53,56),(0xf7dc7,54,54),(0x1a928,54,55),(0x1f574,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(61996,![1,-4,2,1,-4,0,2,1,3,4,0,-2,-4]),(1215,![2,-6,39,12,-6,-2,-36,36,-33,-3,34,-40,19])]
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
theorem conclusion : AffineWireTree.Solves t5109 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5109

namespace W113Vega13.C00.N5113
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5113.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xfa85b92ea0a2a7db556,0x1001010121000,[.raw 2 0x1f7777f 29 0x139020537733573320182310a2f782b042914242a21361d021901f517]⟩,⟨2,0x88ff43ffb30e847ee96,0x1001010110021,[.raw 2 0x1f775fd 25 0xa3905370a32052c052b14241422021d021a06191915012d02]⟩,⟨2,0x2e0b3e46b189ae81d0c,0x1001210110001,[.raw 2 0x1f775fd 12 0x13301320130022408012d02]⟩,⟨2,0x8622bb27d39540752b2,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩,⟨2,0x498503cefa89681930a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1a8241f809cafa194c,0x1002100111100,[.raw 2 0x1fdf55f 19 0x1390138013501330232012d012b020f012c02]⟩,⟨2,0x166f28220a9ae9e7370,0x1000120111100,[.raw 2 0x1fdf55f 23 0xf390a3505320a31052b2824021a0618020f2313012c02]⟩,⟨2,0x961f8451f291c2b0a8,0x2001010111000,[.raw 2 0x3f7757f 14 0x1390201360132012d022402230a]⟩,⟨2,0x67fce318d17f3d836c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13802013102]⟩,⟨2,0x41a36aa3bc9b6d01262,0x1010010201110,[.raw 2 0x1df7f57 18 0x1390132012d022402230a01380133013106]⟩,⟨2,0xe91dc6628624cc0fca,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013202]⟩,⟨2,0x5933e68e0bd028e1388,0x1201100111000,[.raw 2 0x1f5f57f 12 0x1390136012d022208013102]⟩,⟨2,0x6b3ee07a309997b3638,0x102101111000,[.raw 2 0x37dd57f 10 0x1330130012d06013202]⟩,⟨2,0x1c2da93851dfa070926,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1320201330130012d06]⟩,⟨2,0x73c5a1dd4c11d992226,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012b020604]⟩,⟨2,0x41b354331ae03680c10,0x1011020000111,[.raw 2 0x1d7ffd5 29 0x13202283905370f330a31052e0a2c0a2b322406200a1f021902122319]⟩,⟨2,0x26a5f3248ff4206f99a,0x101101210001,[.raw 2 0x375ddfd 18 0x138013301310601390132012d022402230a]⟩,⟨2,0xc39e27c702cd417864,0x2010010101110,[.raw 2 0x3df7757 14 0x1390132012d022402230a013602]⟩,⟨2,0x1749625801dbdfc5bec,0x210010101110,[.raw 2 0x3df7757 12 0x1390131012d022208013602]⟩,⟨2,0x28268e52a40c45e4f8,0x211010000111,[.raw 2 0x3d77fd5 18 0x132012c012b0601390136012d022402230a]⟩,⟨2,0x733688577bc6e79584,0x112011000011,[.raw 2 0x35f5ff5 19 0x12c0201390138013501330232012d012b020f]⟩,⟨2,0x10db0fb44491dbc3a1c,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d020a3905370a32052c052b14241422021d021a06191915]⟩,⟨2,0xca94afb1641221b8aa,0x110101200111,[.raw 2 0x35ddfd5 18 0x138013301320131012d022402230e013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5113.length) := [(0xaf3f1299a3f25116774,12,26),(0x31d5ca64963f5a400284,12,33),(0x1177149f0969461951aa,15,43),(0xd555bb811b33ce42c2c,15,45),(0x7564de58cd7371ad156,15,56),(0x2656953fcbdcb7ce11a,15,57),(0x3373e96ae9c0d3c40e0,16,33),(0x22a6921d6258c120d10,16,53),(0x193f37590f000e394698,16,57),(0x215f064bcb31ab3a1d9c,18,36),(0x9962ebb467b8e97eaf8,18,43),(0x6654b195cd605ef603e,18,54),(0xb93ee3cd7bb69ed4a24,22,36),(0x1b46ec15d997d6686c0c,22,50),(0x30e1c39c821650d96b50,24,34),(0x2224f24a811278694710,24,35),(0xdc15a9e6b5574d4c748,24,46),(0xe0576a4626a9265ede2,24,55),(0x157d40222d1447ed240c,24,56),(0x417b746dfc7688cf890c,25,34),(0x710a9a35e534502f46c,25,35),(0x2feffc01f25843fca48,25,45),(0xc4c9b72e5dc82cf78f2,25,46),(0x137242d5d82d887cbed4,25,47),(0x12eb627fc57f8180a812,25,56),(0x2a3fbaacd501ff8cb4d0,26,36),(0x15fe3f9115e5bc91b44,26,55),(0x28a1e16d89c66c33a7c2,26,57),(0x10560fad27404faf9d1a,27,46),(0x12fbb856b98f23ee7440,27,54),(0x1fbdc00cfe72068779d8,28,36),(0xe40eeff7c55595ec1ea,28,50),(0x4dc04cf1fbc4bcfc3c0,29,29),(0x42577b5ca2c93ad8b80,29,32),(0x11a3abd4eeef1a86e90c,29,34),(0x370c12ae9ad3a7ac9c88,29,35),(0x8868f24692d535f349a,29,47),(0x8375ccd5369237a19a0,29,51),(0x1086bca2f29271642e08,31,36),(0x18753d681b7cbd19568,31,40),(0xf4dd744675470d221da,31,45),(0x47ba94fce254cc79ca6,31,54),(0x12b2fb6bfe5435850354,32,47),(0x194c9d9865055389188c,32,56),(0x2bc9d156eed428b1f8c4,33,34),(0x53b12f91706ec9be3d4,33,35),(0x299193cbae094a37a9bc,33,36),(0x9d6bf846edd74ae8d20,36,39),(0x1d35f8190f6a87b8e70,38,43),(0x404f02ddedeb54f5b6b,38,46),(0x2723c8b82c2d28262e4,39,43),(0xc7df22cfbfdeb2763a,39,46),(0xfb4028b7fa985d83d5,39,49),(0xf9ddf717c0c76688,39,57),(0xf024cea02c4a031988,40,43),(0x149e11e420c4141201c,40,48),(0x2241b1f026a3deb6eb5,40,49),(0x731b2ae0428747ba3db,40,57),(0x2cc01b75ca758bcda69,41,56),(0x12bb76e707cbb71aaa7,42,46),(0x40fe2c2ffd18e474f69,42,50),(0x48b13fdfd16f3c8e315,42,57),(0x1d3629481aaf0c2beced,43,47),(0x921e1690181addc40c4,45,49),(0xcdb20313cc392ea9171,46,53),(0x69feaf9dfc4e15021c3,47,47),(0x3d8a7d7b9a86f65dade9,52,55),(0xea17b00a313aa39a75b,53,55),(0x31b917d1917d893561e3,54,54)]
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
theorem conclusion : AffineWireTree.Solves t5113 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5113

namespace W113Vega13.C00.N5116
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5116.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x243fe,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,37369,0x1011011000211,[.raw 2 0x1d75ff5 8 0x132020604012b02]⟩,⟨2,386,0x100100121100,[.raw 2 0x37df75f 8 0x12b02013a020c04]⟩,⟨2,0x250fa,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩,⟨2,29920,0x110101011021,[.raw 2 0x35ddd7d 16 0x13b012f012c0224080132012e012b06]⟩,⟨2,0x28857,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x20e52,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,26289,0x1001010111002,[.raw 2 0x1f7757f 6 0x13002013902]⟩,⟨2,3442,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x333a1,0x1001010100120,[.raw 2 0x1f777df 16 0x132012e012b06013b012f012c022408]⟩,⟨2,32817,0x102101111000,[.raw 2 0x37dd57f 8 0x133020304013202]⟩,⟨2,10471,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13802013102]⟩,⟨2,48489,0x101001011021,[.raw 2 0x377dd7d 16 0x13b020132012f012e012c012b02240c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5116.length) := [(8614,0,0),(16178,0,1),(14425,0,2),(14759,0,3),(18080,0,4),(15995,0,5),(15517,0,6),(14618,0,7),(16143,0,8),(16146,0,9),(14019,0,10),(16103,0,11),(16395,0,12),(484,0,50),(7955,1,1),(16403,1,2),(15297,1,3),(15668,1,4),(16501,1,5),(15485,1,6),(15854,1,7),(15851,1,8),(15864,1,9),(15825,1,10),(15517,1,11),(15373,1,12),(8310,2,2),(17818,2,3),(13713,2,4),(15007,2,5),(15820,2,6),(18371,2,7),(15945,2,8),(15917,2,9),(17670,2,10),(16350,2,11),(15140,2,12),(0x3c4e7,2,36),(8000,3,3),(14645,3,4),(16851,3,5),(16648,3,6),(15539,3,7),(15278,3,8),(15270,3,9),(17896,3,10),(15192,3,11),(15792,3,12),(0x228079,3,36),(64925,3,45),(9053,4,4),(15750,4,5),(15433,4,6),(15020,4,7),(16691,4,8),(16629,4,9),(13327,4,10),(16193,4,11),(16193,4,12),(7378,5,5),(15434,5,6),(17340,5,7),(16404,5,8),(16362,5,9),(15466,5,10),(16608,5,11),(15789,5,12),(8520,6,6),(16049,6,7),(15962,6,8),(16009,6,9),(16672,6,10),(16156,6,11),(16378,6,12),(7472,7,7),(14915,7,8),(14923,7,9),(17495,7,10),(14967,7,11),(15847,7,12),(7855,8,8),(15735,8,9),(15599,8,10),(15686,8,11),(16234,8,12),(7872,9,9),(15582,9,10),(15729,9,11),(16238,9,12),(9159,10,10),(15980,10,11),(15684,10,12),(7721,11,11),(16038,11,12),(7998,12,12),(58750,12,24),(0x4e113,12,43),(0x102dcf,12,48),(0x70f2c,12,53),(0x3e073,13,45),(0x32177,13,56),(0x23cc8,13,59),(0x419fd,17,36),(0x50892,18,50),(0x6927a,20,36),(0x2e452,21,46),(86411,22,46),(0x131631,24,35),(9652,24,36),(5612,24,40),(0xa8777,24,44),(0x2d954,24,45),(0x6784d,24,46),(0xf4a16,24,56),(0x531d7,27,36),(13428,28,36),(14167,28,46),(0x80c8d,29,36),(52837,29,48),(0x31f39,31,50),(0x3005f,32,36),(0x20356,32,46),(0x1f41b,34,46),(0xa8525,34,47),(0x1fbdc4,34,48),(0xcf750,34,53),(38924,35,50),(0x1af9b,36,38),(0x1b07bf,36,43),(0xbde10,36,45),(0x6bd8a,36,59),(4136,40,43),(2887,40,46),(36035,40,48),(12495,40,49),(44070,40,50),(29102,40,59),(51921,42,46),(0x37722,43,47),(0x10a6b6,43,50),(0x2bec1,43,56),(0x1a1eb,44,48),(0x132d0c,44,50),(0xeb547,44,54),(0x11a666,44,58),(0xac29f,45,48),(0x3a495,45,49),(0x7d7f2,45,58),(0x466c0,45,59),(52382,46,46),(0x1be53f,46,50),(0x5ed36,46,56),(0x5c266,48,50),(0x82d7c,48,55),(0x90703,49,50),(0x5faa1,49,56),(0x96f30,53,56),(14851,54,54),(0x5307b,54,56),(99469,54,59),(0x2ecd0,55,56),(0x12948c,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(20767,![3,-4,3,-3,-3,2,3,-1,0,0,-1,-1,-1]),(179,![16,-12,-18,24,-26,-26,4,40,21,21,-11,12,-8]),(782,![30,-12,-40,-15,39,-7,14,-25,11,11,-34,8,18]),(619,![5,-23,38,-31,-7,40,8,-37,-11,-11,8,-27,-2]),(1169,![13,-20,-26,-21,-8,9,1,23,11,11,23,-8,-40]),(283,![26,16,-18,-29,34,8,-32,-13,3,3,-40,-2,-7]),(0x3a7ff,![4,1,3,-2,-2,-2,-4,3,0,0,2,-3,4])]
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
theorem conclusion : AffineWireTree.Solves t5116 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5116

namespace W113Vega13.C00.N5118
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5118.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x2313e671d304add2cbc6ba,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2c0fb4d8ee27492ce71b60,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩,⟨2,0x79b6c0381af5ea1866416,0x1002100111100,[.raw 2 0x1fdf55f 14 0x13c01380132012e012b0a012c02]⟩,⟨2,0x146ae4a18277007f0bd72,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xa7f6f821cd448c640c0dc,0x1000120111100,[.raw 2 0x1fdf55f 16 0x13c01320130012e012b02240c012c02]⟩,⟨2,0x1a10a616bc46244c69c21e,0x1001010110021,[.raw 2 0x1f775fd 21 0x13a013701320130012e012b022402220211012d02]⟩,⟨2,0x411c10bc5210bd9a95134,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x6f198f477d3c3a6f1a1cc,0x1001210110001,[.raw 2 0x1f775fd 12 0x13301320130022408012d02]⟩,⟨2,0x4e2b4811a50e36e90cf56,0x110101011201,[.raw 2 0x35ddd7d 14 0x13c01380131060132012e012b06]⟩,⟨2,0x66a4374a60d551371a026,0x210101001110,[.raw 2 0x3dddf57 14 0x12d02013b01370130012c012b0a]⟩,⟨2,0x98dcaa16c250990a8f404,0x110101000112,[.raw 2 0x35ddfd7 6 0x13902013002]⟩,⟨2,0xf719e6633902c892a396e,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x14f31eb5d868d1858593b8,0x110101020110,[.raw 2 0x35ddfd7 14 0x13b013a0137012d012b0a013002]⟩,⟨2,0x16b53981c42abab98d1534,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0138012e06013102]⟩,⟨2,0x20278c9f78300c2eebc0d6,0x1001010200110,[.raw 2 0x1f77fd7 18 0x132012e012b06013c0138012c022402230a]⟩,⟨2,0x1a25a4322abd11ddef79b0,0x1001010100210,[.raw 2 0x1f777f7 14 0x132012e012b06013c0138013106]⟩,⟨2,0x201058d1202683d8db6858,0x1002010100110,[.raw 2 0x1ff77d7 14 0x132012e012b06013c0138012c06]⟩,⟨2,0x5451a5adbec0865d02c9c,0x1001201111000,[.raw 2 0x1f7d57f 16 0x13c0138012e060132012c012b022408]⟩,⟨2,0xe3a89cdb84e57ff74e6,0x1101001020011,[.raw 2 0x177dff5 12 0x13702013b013a012b020308]⟩,⟨2,0x55cad410027274883899a,0x1001200111001,[.raw 2 0x1f7f57d 16 0x13802013c0132012e012c012b02240c]⟩,⟨2,0xc36c84936db239ab05ee0,0x1012010000111,[.raw 2 0x1df7fd5 8 0x132020133020304]⟩,⟨2,0x10df3090ecb370a22c5268,0x210110101100,[.raw 2 0x3dd775f 12 0x13b012c012b020308013702]⟩,⟨2,0xabe8c4e01360785d3544,0x10110121100,[.raw 2 0x3dd775f 12 0x13b013a012b020308013702]⟩,⟨2,0xc4a8b879f8ec4747468b6,0x2010110101100,[.raw 2 0x3dd775f 8 0x13b020304013702]⟩,⟨2,0x17b37ebee4c67014420388,0x2101001010011,[.raw 2 0x377ddf5 8 0x13702013b020304]⟩,⟨2,0xf00f6fc5887845e8775f8,0x112011000011,[.raw 2 0x35f5ff5 14 0x12c02013c01380132012e012b0a]⟩,⟨2,0x6836276fca21fbdd48a6,0x112010000111,[.raw 2 0x35f7fd5 14 0x132012c012b06013c0138012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5118.length) := [(0x9abe98f4f7fddb8da3a2a,13,52),(0x18b0868f2278c16d596fc,13,55),(0x4435ffb3abe683323190a0,14,50),(0x32ef7b1276467069de19da,14,55),(0x106f9aaacd7c430d15e3ac,15,36),(0x7f36369566b539368b7998,15,43),(0x527b3e6d2291319284cc8,16,31),(0x5d400dc1c86dab4fb474de,16,48),(0xc1233e40122f2b3ee6da9e,16,50),(0x100a38e4d0197052123156,16,52),(0x88747ba3fe342a9e0a6,16,53),(0xbab790e90a1ced8df1edb4,16,60),(0x86082b992d1ef770bce074,17,36),(0x1fa1eadaf83115b4a4216,17,46),(0x143180108663f2cf974cbc,18,59),(0x14434450af4e40b9ded058,19,43),(0x256844cb0ee593c7887db2,20,45),(0x2875bd1e349a742f0eee30,21,59),(0x21a3a8dac5530b47ac1e94,22,24),(0x53810d39be8f20c4f83d8,22,36),(0x23b0b335d1dd22194af842,22,46),(0x3f858feb6ac1447d1906b2,22,59),(0x3f4b672130310ca841faa4,23,34),(0x87ce905085e16723c0c64,23,43),(0x460817b8eb91322e4e0902,23,56),(0x23cb49251c9a17443ed522,23,59),(0xe3c4728bc06452d3084ed0,24,34),(0x9b563e8ce394fdb8293754,24,35),(0x349364cc61804fd5ef0524,24,46),(0x309a8e80d09053073f79c0,24,56),(0x32e6a78e3c94c76abd25ac,25,43),(0x2be517d780842c147f7390,25,56),(0x2be97771b7e8e5b83b23be,28,59),(0x5f65d67b09059d18538fc,29,32),(0x6837fb32345bc22c8f290,29,40),(0x26b2eb840d720079907c88,29,46),(0x3ac151f3c1e580b2311f3e,29,60),(0x173c399397037ae2a8f0cc,31,31),(0x33c883cb775252448f1b7c,31,36),(0x43a61612371cc2e8f7c842,31,59),(0xb66f3357d5c95ae00d10c,32,36),(0x3f4d595e5603d5a5cfb6,32,40),(0x28fa50865c89dfacabcde2,33,45),(0x38dafcfe36f5e6a29868e4,33,59),(0xaa423381d13f0143a9014,35,40),(0x1932a0dd372e4a994f8150,36,38),(0x3043f2646f2d13ed39b88,36,40),(0xf62180d07b295f5813767,38,46),(0x40f8497952e59bcd05c47,38,56),(0x20a365ac3bd051103f5ff,39,45),(0x8371ec1d2d0face877dcc,39,46),(0x213af28eebd5a2e41690fc,40,48),(0x3c92edcd57a0447d23f2f,40,49),(0x1e736c557874e4018b201,40,58),(0x1455ae5dad3b702bc6d84d,40,60),(0x23ea3e6c555776783c19,41,48),(0x20e127940ad27a3ed93796,43,43),(0x76258e8f9bfcadd97db363,43,53),(0x4db96f0eea034abe9438c1,44,44),(0x1b60eaa2bd34dffa3cd275,47,47),(0x447565b9a296b26cd360a4,47,56),(0x2542662ee2d3cffc58f55,50,50),(0x1204241cf69eadbea1fbe2e,52,52),(0x3bc0d2a47aac37fe1a9976,53,56),(0xecd6e789d9390d50c55d5,56,58)]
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
theorem conclusion : AffineWireTree.Solves t5118 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5118

namespace W113Vega13.C00.N5119
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5119.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2d0f8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,10435,0x100100121100,[.raw 2 0x37df75f 8 0x12b02013a020c04]⟩,⟨2,85102,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b020a3c0a3a14390a2f192e01280a23022106160215020d2817]⟩,⟨2,30523,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩,⟨2,0x1900b,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,27913,0x1011011200011,[.raw 2 0x1d75ff5 27 0xa3c0a3a14390a2f192e01280a23022106160215020d2817012b02]⟩,⟨2,3920,0x1001210110001,[.raw 2 0x1f775fd 25 0x53c0a3b05360f30052b0a24041d021b021902181415012d02]⟩,⟨2,59965,0x1001010111002,[.raw 2 0x1f7757f 6 0x13002013902]⟩,⟨2,53843,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,43323,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x1e7c9,0x110201001110,[.raw 2 0x35fdf57 25 0x12d02053c0a3b05360f30052b0a24041d021b021902181415]⟩,⟨2,85410,0x210101001110,[.raw 2 0x3dddf57 14 0x12d02013b01370130012c012b0a]⟩,⟨2,3033,0x1011011020011,[.raw 2 0x1d75ff5 8 0x13a020c04012b02]⟩,⟨2,75518,0x1012010000111,[.raw 2 0x1df7fd5 8 0x132020133020304]⟩,⟨2,3430,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012b020604]⟩,⟨2,0x19d04,0x2101001010011,[.raw 2 0x377ddf5 8 0x13702013b020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5119.length) := [(10146,0,0),(19858,0,1),(18873,0,2),(18608,0,3),(19795,0,4),(19054,0,5),(18879,0,6),(18939,0,7),(19075,0,8),(19594,0,9),(19542,0,10),(20070,0,11),(17905,0,12),(9670,1,1),(19163,1,2),(19244,1,3),(19325,1,4),(18976,1,5),(19167,1,6),(19487,1,7),(19273,1,8),(19446,1,9),(19150,1,10),(19856,1,11),(19053,1,12),(9755,2,2),(19551,2,3),(19204,2,4),(19514,2,5),(19514,2,6),(19318,2,7),(19379,2,8),(19233,2,9),(19287,2,10),(18855,2,11),(19770,2,12),(0x1db92f,2,60),(9424,3,3),(19227,3,4),(19571,3,5),(19653,3,6),(19287,3,7),(19418,3,8),(19176,3,9),(19292,3,10),(18912,3,11),(19569,3,12),(90666,3,40),(0x22cd98,3,47),(0x4bc4a0,3,50),(0x1d36d,3,55),(0x3e9b2,3,60),(9645,4,4),(18944,4,5),(19150,4,6),(19448,4,7),(19297,4,8),(19389,4,9),(19127,4,10),(19943,4,11),(19000,4,12),(9559,5,5),(19513,5,6),(19742,5,7),(19419,5,8),(19081,5,9),(18946,5,10),(19502,5,11),(20064,5,12),(9753,6,6),(19378,6,7),(19378,6,8),(19211,6,9),(19355,6,10),(18819,6,11),(19844,6,12),(9491,7,7),(19325,7,8),(19405,7,9),(19703,7,10),(18521,7,11),(19258,7,12),(0xaa66e,7,45),(9644,8,8),(19150,8,9),(19309,8,10),(19171,8,11),(19625,8,12),(9568,9,9),(19172,9,10),(19828,9,11),(19263,9,12),(9474,10,10),(19948,10,11),(19495,10,12),(9642,11,11),(17699,11,12),(10147,12,12),(0x48114,15,43),(94686,16,43),(0x7aeaf,22,43),(29563,22,60),(30537,23,45),(0x7ff47,24,35),(0x237ab,24,44),(82660,24,54),(0x23665,24,56),(30393,24,57),(93056,24,60),(0x526fc,25,45),(0x19d89,26,45),(0x40800,27,45),(0x4e997,29,49),(0x4f092,29,53),(0x21474,29,58),(0x2ebab,31,43),(0x3afd9,32,60),(0x314ee,33,47),(0xe6298,34,50),(0x297708,35,36),(0x82c29,35,55),(56682,35,58),(0xd5819,35,60),(99210,36,40),(0xdc6c8,36,43),(0x1e7408,36,44),(0x19094c,36,50),(0xbcc82,36,51),(0xbc09a,36,56),(0x8960e,36,59),(68568,40,43),(58926,40,48),(51471,40,50),(30960,40,53),(96510,40,58),(0xf8eab,43,56),(0x81724,44,50),(0x64e98,44,55),(0x149ea8,44,56),(0x10ee4b,44,58),(0xd048f,45,49),(0x3c5cd,45,58),(0x38c45,46,56),(0x36c53,47,48),(0x17c50f,47,53),(5867,48,55),(0xe5b9d,48,60),(0x6c9f8,49,50),(78088,49,56),(30579,49,60),(0x14b8fa,50,50),(0x12e4f5,50,59),(0x11b37e,50,60),(94381,51,55),(0x83398,52,55),(0x637ff,53,59),(0x252273,53,60),(0x37d36,54,54),(0x696ed,54,56),(0x749b3,56,59),(0x67969,58,59),(0xf1162,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(830,![1,-23,7,-3,-23,-6,7,11,32,40,-13,-9,-25]),(962,![11,-14,3,9,-14,-24,1,27,0,-12,-26,40,25]),(34,![36,13,-14,-13,13,-13,-16,-8,-7,8,3,31,-40]),(646,![17,-1,-6,40,-1,-1,-9,-2,0,8,7,-8,4])]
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
theorem conclusion : AffineWireTree.Solves t5119 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5119

namespace W113Vega13.C00.N5120
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5120.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,137,0x200100111100,[.raw 2 0x3fdf55f 31 0x12b020f3a053905370534143205310f2e0a2d142c01280a2402160a0d371b]⟩,⟨2,0x5c2b0,0x1200100111100,[.raw 2 0x1fdf55f 28 0x463a41370f35192f412b14240221061a06180213180f01b417012c02]⟩,⟨2,8307,0x110100211100,[.raw 2 0x35dfd5f 12 0x12f012c012b06012e020004]⟩,⟨2,0x1b12a,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x29b64,0x1001010111002,[.raw 2 0x1f7757f 6 0x13002013902]⟩,⟨2,0x2b996,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x1cf06,0x1211011000011,[.raw 2 0x1d75ff5 31 0xf3a053905370534143205310f2e0a2d142c01280a2402160a0d371b012b02]⟩,⟨2,22489,0x1011010000211,[.raw 2 0x1d77ff5 10 0x132020135012c012b06]⟩,⟨2,12688,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201350132012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5120.length) := [(6914,0,0),(14149,0,1),(14037,0,2),(14557,0,3),(13692,0,4),(13963,0,5),(14044,0,6),(14282,0,7),(13983,0,8),(13915,0,9),(13946,0,10),(13823,0,11),(13778,0,12),(6783,1,1),(13868,1,2),(13372,1,3),(14093,1,4),(13984,1,5),(13925,1,6),(13747,1,7),(14170,1,8),(14002,1,9),(13889,1,10),(14072,1,11),(14143,1,12),(11458,1,45),(6768,2,2),(14557,2,3),(13884,2,4),(13917,2,5),(14452,2,6),(13880,2,7),(14031,2,8),(13673,2,9),(14119,2,10),(13972,2,11),(14272,2,12),(6296,3,3),(13408,3,4),(13179,3,5),(13456,3,6),(13194,3,7),(14317,3,8),(14291,3,9),(12577,3,10),(14514,3,11),(15328,3,12),(0x14b645,3,13),(0x38c341,3,35),(0x3d88b6,3,36),(0x47f91,3,43),(0x4c120,3,47),(0x133da5,3,49),(7378,4,4),(14511,4,5),(13741,4,6),(14163,4,7),(13771,4,8),(14083,4,9),(14736,4,10),(13773,4,11),(12975,4,12),(0x192287,4,34),(0x950b6,4,46),(0x1b439e,4,58),(7100,5,5),(13746,5,6),(13769,5,7),(13762,5,8),(14094,5,9),(14329,5,10),(14010,5,11),(13667,5,12),(6765,6,6),(13861,6,7),(14011,6,8),(14221,6,9),(13390,6,10),(14101,6,11),(14165,6,12),(6506,7,7),(13708,7,8),(13956,7,9),(13636,7,10),(14493,7,11),(14986,7,12),(6877,8,8),(13887,8,9),(13735,8,10),(14128,8,11),(14404,8,12),(6889,9,9),(14329,9,10),(13926,9,11),(13908,9,12),(7120,10,10),(14101,10,11),(13524,10,12),(0x35acc7,10,43),(6828,11,11),(13519,11,12),(6810,12,12),(96623,13,45),(19687,13,46),(0x44065,13,56),(0x53704,22,24),(0x3d3ca,24,35),(0x111603,24,44),(0x28a7b,24,46),(0x10e5a5,24,56),(0x5d491,25,29),(0x2bb6f,25,47),(0x5740b,25,58),(29371,26,47),(35566,29,29),(0x43be3,29,32),(0x1b4c9,29,33),(52337,29,35),(0x4803b,29,49),(0x4e260,32,34),(0x10fc42,32,36),(0x25f6f,32,43),(41310,32,46),(61963,32,48),(0x35e6f,34,43),(0xe01c4,34,45),(0x4389b,34,53),(0x58df4,34,55),(0xf5909,35,36),(0x8e320,35,43),(0x8f37c,35,47),(0x45f679,35,48),(0x2c3720,35,50),(0x207522,36,43),(0x332c0,36,47),(0x2bd7a3,36,48),(0x3a52b9,36,50),(4711,40,43),(36203,40,50),(0xe7e59,43,45),(0x1e05dc,43,46),(0xcf646,43,47),(0x1ebf15,43,58),(0xb4f52,44,50),(0x74f13,45,45),(0x112467,45,46),(0x113008,45,49),(0x2c20f,45,50),(0x180ef1,46,46),(0x2b5bf7,46,47),(0x1fde41,46,49),(0x81726,46,53),(0xad3a0,46,55),(0x1a13fb,47,47),(0x4911e,47,48),(0xeafe5,47,49),(0xc3d3e,47,52),(0x6d7bd,47,53),(0x1e555,48,48),(0xa6643,48,55),(0xd354e,48,58),(0x8c708,49,50),(0x8d945,49,58),(0xf169a,50,50),(0x89ebc,50,55),(0x7d429,50,57),(0x12a180,50,58),(0x1993f5,53,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(128,![17,-20,-8,-31,2,-10,3,-31,4,-3,-12,16,40]),(86996,![0,3,0,1,2,0,0,-4,-4,-1,0,2,3]),(289,![3,-25,4,-9,-15,-1,2,40,40,5,-3,-22,-30]),(4,![11,-8,7,27,-40,-27,10,-1,15,-6,-37,5,40]),(1430,![3,-3,23,-40,0,-6,-26,-8,0,16,-23,8,3])]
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
theorem conclusion : AffineWireTree.Solves t5120 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5120

namespace W113Vega13.C00.N5122
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5122.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1609661815d80fd5f6,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1320201330130012d06]⟩,⟨2,0x485d3f28080bf4308,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012b020604]⟩,⟨2,0x10bb1ba368bc759cd6,0x1001020111001,[.raw 2 0x1f7f57d 28 0x130020881380b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x4e8466466be29be76,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x41d073c6c4ee8767c,0x1000120111100,[.raw 2 0x1fdf55f 31 0x539283819350a322d300a2f0f2b6e24021a021916180210020f641b012c02]⟩,⟨2,0x5847ee6ebc13f132,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x64d9ab4754e515fdc,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x83e95276e3e6be93c,0x111021000011,[.raw 2 0x357dff5 31 0x12c020539283819350a322d300a2f0f2b6e24021a021916180210020f641b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5122.length) := [(0x14ee6d144801818468,0,24),(0x72360f69fbfdbf730c,0,29),(0x1184a7d20abd3b55d8,0,40),(0x62402b5d9b085b1f2,0,47),(0x264fd76b31bee201be,0,56),(0x2404a81812e39fc7b4,14,36),(0x223965bd8086ad26b0,17,36),(0x14498e5cfc9e2d07ba,17,46),(0x7d22d80e2e4b23fdc,17,57),(0x32f4779dfc67583d92,18,46),(0x313e2c91d5a1d34196,18,56),(0x2b739f1ee80433df8a,18,57),(0x2e85cbd63045409d8,20,22),(0x1007c894a0e7727a34,20,35),(0x71b6168f51dc9802,20,48),(0x8b18ef00b741b374,21,50),(0xb85d334cae872713e,21,57),(0x3409fb665fdb2d770,22,24),(0x1bde286383fa7b7c,22,29),(0x78b7e88ce788c4f20,22,34),(0x35d0d753b08c5b2598,22,36),(0x1fd2172b2e0995db14,22,47),(0x3ca895ed3e46de85e,22,48),(0x4eefef9b0709bc835e,22,56),(0x95407996216d0bfc6,23,46),(0x909fa2bf9833c511c,24,34),(0x4f97271c0b0cd6ee8,24,35),(0x81f6eec20c7717dec,24,50),(0x3855de4c071a933e,25,40),(0xea11b255bf0c99000,25,46),(0x1cea3410d0dde28e08,25,47),(0x98d8cb903861b0b32,25,57),(0x24a3748606a3685940,26,34),(0x4a0dfecb407ebdc0,26,36),(0x5159992a2111da656,26,46),(0x1a7809ecd48e6f755c,26,47),(0xdf5284321cc39fe70,26,50),(0x1bc63dd040ea9b0436,26,57),(0x1dbd1c71477e706150,27,36),(0x2158ea1f6145d2db4a,27,46),(0x1eaf8c3eac9c2141d4,27,50),(0x345bce420fff61238,28,46),(0x11abdfeb8a9cbd7ac,29,29),(0x761ea0b097f100e28,29,34),(0x3139341ddd1ef4afd0,29,35),(0x9a28edf0ceb6c18dc,29,44),(0xc7f9f29eb727844f4,29,45),(0x425f9ef20276a901e,29,46),(0x151915db8526bd5f72,30,46),(0x7b616fc9706f21ea8,30,57),(0x27697e1f56be68903c,31,36),(0xbaae597025bac47c,31,40),(0x154c2783df04978bce,31,46),(0x7a6931ef67d8f9fe8,31,57),(0x5446f176eef5edb150,32,36),(0x3d9d859db0d93d5350,33,36),(0x1280be58cd6004cf7c,33,47),(0xd6af8f6bdc7dfa6dc,33,57),(0x3243adec30525bfdc8,34,48),(0x22680b6b55e10da68c,35,47),(0x11ef5788fcc7baf339e,35,56),(0x724bf92423519b21c,36,39),(0x394801ca476f2e68a6,36,43),(0x33b66b054dcd06b64,39,43),(0x15dafa73b896c62c1,40,43),(0x48a83daec3acef3b,40,48),(0x24744b841bfa15c56,42,50),(0x21b63f48e1fb0469,42,56),(0x13a917d475ab90ff37,43,47),(0x46f641eff758db088f,43,54),(0x3289eaf2df9cd62c0,44,44),(0x9cb98c9c20c713d7a8,45,56),(0x227adc5f62c47675ff,46,51),(0x11caabd6d9ac27fa4e,46,52),(0x755bf5d3121701bbc,47,53),(0x6d1cdf10ce6071ccf0,49,50),(0x36a3aa8a0d97bb0810,49,56),(0x298c26a7ec7fcd0cc2,49,57),(0x331e7db8a2aef285e0,50,50),(0x440bb2adc96366cbb4,50,53),(0x20452a6140a482e0a3,50,54),(0x734670a56fea01057,53,57),(0x6d9d34d8d96c2eeb0,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t5122 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5122

namespace W113Vega13.C00.N5124
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5124.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0xf278231aca994d09432c30,0x1001010200110,[.raw 2 0x1f77fd7 22 0x132012e012b06013a0130012f012d012c022402230e]⟩,⟨2,0xd6aca93aeeef4a625267f4,0x1002010100110,[.raw 2 0x1ff77d7 18 0x132012e012b06013a0130012f012d012c0a]⟩,⟨2,0x743f9c179c2bad974c9450,0x1002010101110,[.raw 2 0x1ff7757 18 0x1320130012e012d012b0a013a012f012c06]⟩,⟨2,0x17a17abcff97847d5cc718c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x84b5b4369fc7f9b424e6e4,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201350132012c06]⟩,⟨2,0x70d24cd94eb2de05150670,0x110101011201,[.raw 2 0x35ddd7d 18 0x13a01310130012f012d0a0132012e012b06]⟩,⟨2,0x626162e7930db5890af84,0x1010210100110,[.raw 2 0x1df77d7 38 0x2d39323801a5325f2f782e462b012902a2246422121d08190a141a1002841b013a0130012d06]⟩,⟨2,0x3a58bb60792b6ef4b87f24,0x1012010101110,[.raw 2 0x1df7757 21 0x13801320230012f012e022d022202090211013a02]⟩,⟨2,0x1d7bb66638a8ed4cabe64,0x1210010101110,[.raw 2 0x1df7757 14 0x1380130012d0222020c0a013a02]⟩,⟨2,0x2b5357e03c1650c76e3228,0x1001010121001,[.raw 2 0x1f7777d 29 0x13002233805370a3505320f2f0a2b0a2402210c1d041802130a012819]⟩,⟨2,0x96acbafd6d8025606a7458,0x1001020111001,[.raw 2 0x1f7f57d 28 0x130020881380b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x5d704768ecfb3a7c09ca2c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x20f9ed17486fd1784c0778,0x1000120111100,[.raw 2 0x1fdf55f 23 0xf3805350f30052f052b2824021a08180a0c2313012c02]⟩,⟨2,0x933e9efed75bd7957562fc,0x110102001110,[.raw 2 0x35dff57 10 0x12d0201390137013006]⟩,⟨2,0xb661ac5a0954e48a83ad4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x7ad420df0d246ac5fe4606,0x110101000112,[.raw 2 0x35ddfd7 14 0x13a0132012d022402230a013002]⟩,⟨2,0x1a9abde88048b4ebb6b01c,0x110010201111,[.raw 2 0x35f7f55 16 0x1310130012d022208013a012f012e06]⟩,⟨2,0x667ac439517a039cf44bde,0x110101020110,[.raw 2 0x35ddfd7 29 0x233805370a3505320f2f0a2b0a2402210c1d041802130a012819013002]⟩,⟨2,0x1488f6b98d4c19ed52b7e4,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1320201330130012d06]⟩,⟨2,0x987dad8eb35c86608a66c,0x1001201110000,[.raw 2 0x1f7d5ff 20 0x13a012f012e0601320130012d012c012b02240c]⟩,⟨2,0x2282987c7eb46c6817139a,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13a012f012e0601310130012d06]⟩,⟨2,0xc46f5349e1d58c2bb84a7a,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13a0130012f012e012d0a013102]⟩,⟨2,0xdf398da72ae891677a7e00,0x112101010001,[.raw 2 0x35dddfd 18 0x13a012f012c0601320130012e012d012b0a]⟩,⟨2,0x473c4b378c7f64653eb024,0x101201010001,[.raw 2 0x377ddfd 23 0x13a0205380530052f052e142402210216041402101413]⟩,⟨2,0xd39cf774fb24b300269a2c,0x201101010001,[.raw 2 0x3f5ddfd 14 0x13a0201380130012d0222020c0a]⟩,⟨2,0x179a9c990c8c70ead08890,0x1002101110000,[.raw 2 0x1fdd5ff 18 0x13a012f012e0601320130012d012c012b0a]⟩,⟨2,0xba80c8d91f6c9cea45358,0x110010201110,[.raw 2 0x35f7f57 18 0x1380130012d022208013a012f012e020008]⟩,⟨2,0xb042d88437bb9463c67128,0x1101002010011,[.raw 2 0x177fdf5 10 0x1370201390130012d06]⟩,⟨2,0x5bc70252919c26775165c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x31390814e1077d73f70f40,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1350132012c06012b02]⟩,⟨2,0x223039506a752d5274f6dc,0x1011011200011,[.raw 2 0x1d75ff5 31 0x53919320530052f192e142d012814242823061d041902161e00281b012b02]⟩,⟨2,0x44ebdd17288052f55ba3f4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x203382f6c19e3cfaca4b90,0x10112101100,[.raw 2 0x3dd775f 10 0x1390130012d06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5124.length) := [(0xa1a20278f364ed3b9646ea,3,40),(0x1af239839b3b5f5b6657000,13,50),(0x21ecdd7fc5040cfb5d09714,13,52),(0x2588c3fc9b6a19d674b0990,14,36),(0xc2fd7785d9ae9a9c5d68e4,14,50),(0x44b8e33ea97900d874cbf4,14,56),(0x9a8d8d792d95012bf2318b0,15,36),(0x631e4ab6b0e50a4f700ddb2,15,48),(0x3365a965ddd13cd4756cb8c,16,47),(0x84caa01266c605e9e7fffe,16,48),(0x19b889663d61e7635837ce0,16,50),(0x14cecca14c6c579a769e800,16,55),(0x616510f6a0603a689447bc0,16,56),(0x32eb324aef79b954325a430,19,47),(0x56ca2b4fb8037fab298d76,22,48),(0x1537f41203802ea5369cff0,22,56),(0x38f9d8abea13eb8c215af98,24,35),(0x116403dce51ecafc1ee4c34,24,45),(0x4e87509abf6307ea05d4ca8,24,46),(0x5d8e9aee5b23192d2dba88,26,48),(0x908f2defb606e25a72a650,28,46),(0x206e6e64a6372fb589228dc,28,47),(0x2fdda3048393305b7b1a4b4,28,56),(0x2b6c7bab10d2d92706c1568,28,57),(0x4c5412e5669febf6fe1f10,29,40),(0x8910c2b758bd816dcb232,29,45),(0x2ce31046ead9c7c5c80fec,29,46),(0x355fcc83a61d3953ee4cad0,29,56),(0x380e76da11bee79cdb7dce0,31,56),(0x1dd01a007634adcba35208,32,40),(0x9102e3388128b4482cb2afc,33,36),(0x51033f40843920a000904,33,40),(0xad560226b5c510338be7b78,34,53),(0xa8166ca437c61e45ce3c64,34,57),(0x3f0c0b02f3528cb7ec1c94,35,38),(0x2828cd66d772d52925adc0,35,40),(0xa1b913a6f2eff6abf65104,36,38),(0x103b3e560002163b0dc4e82,36,39),(0x2e33ab63eba2dff54cbbc4,36,40),(0x720caa804f49513a159457,38,45),(0x3bf74b6b5819ccd7168ffe,39,47),(0x250a01f358ac33fbe4a710,39,48),(0xe3811f74705ce46649d58,39,56),(0x548f245179b4975add9c6,39,58),(0x116b6be88dc0bc8e8849a,40,40),(0xb9932e69847310a4131b5a,40,48),(0x5aab81e66f8ab755d4c78,40,56),(0x3de9ae3954391f3418ac,40,57),(0x2e0e4dd6d74ed9197c194c,40,58),(0xc68ec3ed3859e4019806c0,41,58),(0x97782f40143f750a7b844,42,47),(0x23004b8faf4b29edacdd11,42,48),(0x33b095ceace81678513b66,42,50),(0x63ccb5b1231fe2a382278a,42,56),(0x2e8e4a828c347e6e78dfe2,42,58),(0x76f38d570e6a10a77be34ae,43,43),(0x44069064cf71a8d11401ec8,46,46),(0x44b7af8e6a0cdb5ad348d59,52,52),(0x1bf6c0c1067251a932d9613,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5124 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5124

namespace W113Vega13.C00.N5126
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5126.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x17cc99b0d2ac1dd8c1278,0x1001010100120,[.raw 2 0x1f777df 16 0x132012e012b06013b012f012c022408]⟩,⟨2,0xced34b35dea876b579e,0x110101011021,[.raw 2 0x35ddd7d 16 0x13b012f012c0224080132012e012b06]⟩,⟨2,0x50074d91c6adab85517c,0x1010010201110,[.raw 2 0x1df7f57 8 0x13a020133020004]⟩,⟨2,0x14a0f3434b6e9d788576,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x7fb097d55ee047871af4,0x110102001110,[.raw 2 0x35dff57 10 0x12d0201390137013006]⟩,⟨2,0x9b21d5731614bf4dd86c,0x1001010121001,[.raw 2 0x1f7777d 29 0x13002233805370a3505320f2f0a2b0a2402210c1d041802130a012819]⟩,⟨2,0x496ebe623af9b4c1ca7a,0x110121000110,[.raw 2 0x35ddfd7 28 0x881380b2a03290b2707b6241e216e1f01be1d01dc180a9413013002]⟩,⟨2,0x73e3b5bcbf4c43543600,0x112101000110,[.raw 2 0x35ddfd7 10 0x1330132012d06013002]⟩,⟨2,0xfb8bb6e158de3243f39c,0x1011010000211,[.raw 2 0x1d77ff5 25 0x13202053b0539053805350f2b0220021f0219021202111915]⟩,⟨2,0x99f0c38c9cee818bbcb2,0x1012010000111,[.raw 2 0x1df7fd5 8 0x132020133020304]⟩,⟨2,0x2a217ac22827810cd49a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x10ef78436e6b1345c9d2a,0x100100111200,[.raw 2 0x37df57f 29 0x12b02193b0f390f380a3619354b320f2e052d01280421021f06154619]⟩,⟨2,0x9d0c6e962a31c456c28a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1731e6b736b03fc32bb8,0x1011011200011,[.raw 2 0x1d75ff5 32 0x53b233a0a39193205310f2f462e0a2d02281e23121d06150182005f1b012b02]⟩,⟨2,0x78f5b5795dd09992def0,0x1000120111100,[.raw 2 0x1fdf55f 29 0x53a193805370f3505321e30052f0a2b5024021a1018020f4619012c02]⟩,⟨2,0x951648f2b1acc2d473ec,0x101101010021,[.raw 2 0x375ddfd 25 0x143b05390a360f3205300f2e142b1e24081d021b1e15013a02]⟩,⟨2,0x83a6a126ca64d1f832f8,0x101101210001,[.raw 2 0x375ddfd 8 0x133020004013a02]⟩,⟨2,0xcfd1bcd6aabdcf2c9e8c,0x1101002010011,[.raw 2 0x177fdf5 8 0x137020139020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5126.length) := [(0x8f532e13aefbe47f8470,13,36),(0x1d78e4cb5c7834327f86,13,45),(0x14bd020c539a2dcdafa,13,50),(0x305d0fccf996589a5036a,13,59),(0x40bf0eabf0a27a47266ec,14,36),(0xa16f05c3af4b422989180,15,36),(0x56f0c37cb2e0c044b4da,15,43),(0x4535344a3eff8ad696f76,16,48),(0x9f6e73bc25f61e4e7474,16,50),(0x1112c0bb54f950db65d64,16,54),(0x5cb0b740795bca7a426c,16,55),(0x4004059ecad56fc14f27c,16,56),(0x1e9b654c4954fe51a4c0,16,59),(0x513d138269f05acff0d68,17,36),(0x14032a2e8b0c60566d070,17,46),(0x5bb648bc79ec4fc2dfcd4,18,36),(0x29288f8ebe88a722d8902,18,46),(0x388290ec29d34e16cb1d0,22,46),(0x9994a5d914b68a6e462a,22,47),(0x56be52afa2ea8bb551762,22,50),(0x1adc9cb99c6f2ad92bee6,22,56),(0x7921aedce4d7763a9248,24,35),(0xa9dd959ca1c7aa7e04a,24,40),(0x163c2ae82538d94fdd162,24,46),(0xae87fe47d4057ac2eb76,24,47),(0x2d430cb25d3a8bfbb4a2,24,58),(0x1bbfdbffdf5c217895d4e,24,59),(0x17477e403c8418c137cb4,25,50),(0x3c5d6fd9055035897cd98,27,36),(0x1ddf80abcb8c8ca099b48,28,56),(0x4164a9ade9523e263a884,29,36),(0x15ef742a723bec607a6e,29,40),(0x13e12752fe48b20383a20,29,48),(0x2c07cd89a189fee95e2ba,29,57),(0xa15cf3ae8d2e1d0ef974,31,45),(0x1938d66717358bb6025e4,31,50),(0x57adb8af3e9fafcb8126,31,54),(0x1fc3012893e00450c8116,32,56),(0x1053fad988eb7384c9d98,33,36),(0x21d677f992236e5fa32f4,33,45),(0x2f559bfece5859cf552c,33,58),(0xa38f7aa5e8c3439e4c9dc,34,53),(0x458c40a41c10938d8fc60,34,57),(0x4d3ed29797834840a2a3c,35,43),(0x8c9e47091c27fe8a9590,36,38),(0x19896bc67d7cd4b0d5e90,36,52),(0x29afb185b9e74749a216,36,54),(0x50ee37ad6f08a40e810,39,59),(0x10b30fae08f67c6beb7e,40,43),(0x8879cd7bfe4b5bfb7101,40,48),(0x725e1ba2ddfa5565d98a,40,50),(0x8683955698107781c0a2,40,57),(0xc9a9dbb0d5778c00265d,40,59),(0x35477f454e04d58c3dfa,41,50),(0x365ec875620fd6de0399,42,50),(0x3a4cc41297773a3b4817,42,56),(0x657862c7ad6998d779dc6,43,47),(0x40f73dac34c06cb2dcf3d,43,55),(0x137d3033785f82c59a623,43,56),(0x1410f88f8edeb6be3fa04,43,58),(0x500f706d5e844fb48272f,45,45),(0x1746ecb11ddc262bf1454,45,52),(0x3b3e68aa2dafd1ddec0cc,46,46),(0x1a2248ef50e87dfc903f3,46,51),(0x3dd8d2ae7b80ad7dc00ad,46,57),(0x938067c3cef8d7ca9f6b,47,47),(0x1c6b6a9ff6f31dc55852f,49,50),(0x168826167fecad9a893fc,49,56),(0x4dc96817a5883e0dfd0e2,50,52),(0x54b4b9a005a207645219,51,57),(0x6e8c99764a240d3abec1,52,52),(0x2e11b76a37da20011033a,54,54),(0x30f6d0e553f1cbe9ea023,54,55),(0x5b6567ddac301d54fd0f8,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5126 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5126

namespace W113Vega13.C00.N5128
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5128.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x1281c04e96fa967ac8a,0x1001010121001,[.raw 2 0x1f7777d 29 0x13002733c018238053773350a2f782b042914242a21361d021901f517]⟩,⟨2,0xd1541172235de48336,0x1001020111001,[.raw 2 0x1f7f57d 28 0x130020881380b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0xa133b1e07204e2f1e,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0xfcc399dfa540ed0a20,0x1001012110001,[.raw 2 0x1f775fd 10 0x1390137013006012d02]⟩,⟨2,0x2690885e0a80a4a62a,0x1002010111001,[.raw 2 0x1ff757d 10 0x1300201330132012d06]⟩,⟨2,0xa4e04f9ea8a6c02fe4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1f433b59d20e47e816c,0x1010010201110,[.raw 2 0x1df7f57 8 0x13a020133020004]⟩,⟨2,0x2f168eb4da5cc08a4c,0x1001010110200,[.raw 2 0x1f775ff 16 0x13c013901370130012b0a012d020004]⟩,⟨2,0x6402d2043647f75dc8,0x1001120111000,[.raw 2 0x1f5f57f 14 0x13c01330130022402030a013102]⟩,⟨2,0xd7cd66abd969343c,0x1001210110000,[.raw 2 0x1f775ff 14 0x13c01330130022408012d020004]⟩,⟨2,0x12694b2d4c0b210b2b4,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x9069373d1e7f2b75f6,0x110102001110,[.raw 2 0x35dff57 10 0x12d0201390137013006]⟩,⟨2,0x15335a725bbc360b292,0x110101020110,[.raw 2 0x35ddfd7 29 0x733c018238053773350a2f782b042914242a21361d021901f517013002]⟩,⟨2,0x16f4f369e760c637640,0x1011020000110,[.raw 2 0x1d7ffd7 25 0x13c020a380a30052c0a2b1424021f021c0219021702120f15]⟩,⟨2,0x1949c41b294e529baae,0x1012010000111,[.raw 2 0x1df7fd5 8 0x132020133020304]⟩,⟨2,0xdea44684952f930f40,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x992a7a1bcd863b692a,0x1001021110001,[.raw 2 0x1f7d5fd 18 0x1390137013006013c012c012b022402030a]⟩,⟨2,0x53bd8a69b6da0d22ce,0x1201100111001,[.raw 2 0x1f5f57d 10 0x1360222020306013802]⟩,⟨2,0x2b530fe4125b398910,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x13702013b012c012b020308]⟩,⟨2,0x10f268a314c7cee3942,0x110120001110,[.raw 2 0x35dff57 18 0x13c012c012b022402030a01390137013006]⟩,⟨2,0xffbf7add0827da25b2,0x102101110000,[.raw 2 0x37dd5ff 8 0x133020132020304]⟩,⟨2,0x85e80477469ed9c1b8,0x102101111000,[.raw 2 0x37dd57f 8 0x133020304013202]⟩,⟨2,0x1a5ce7d4bec8398242,0x101101210001,[.raw 2 0x375ddfd 8 0x133020004013a02]⟩,⟨2,0x119bd7023eac7675358,0x2010010100110,[.raw 2 0x3df77d7 12 0x13c02240223060136020304]⟩,⟨2,0x64f6fb81b73a1c3564,0x10112101100,[.raw 2 0x3dd775f 8 0x139020304013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5128.length) := [(0x1402c4e41bd03079a,3,40),(0xe30cd58cb09e225f3c,13,43),(0x4ef6ab5d70a56391c0,14,29),(0xb264d3173fc9749b5c,14,31),(0x9b019e78c41e5438dc,14,36),(0x5e856c67ba67db2064,16,33),(0x5648b2e59fc2aa942e8,16,43),(0x36a917687a8d833f1c,16,56),(0x5ac5a797a088432ae74,17,36),(0x3d35bd622ba308abfdc,18,24),(0x555012eeefc99f31b1e,18,43),(0x4caa908211839424eea,18,46),(0x2c1fbcd248eaeb0e69c,18,54),(0xb59ec3d66f988638b8,19,54),(0xe13c801716e13780cc,19,55),(0x6b241d8e46bedf58ba4,21,36),(0x6a573cb0ebdf3a30728,21,60),(0x35772b73935c96b4b50,22,36),(0x9ee680f3ef78c7a5c24,22,56),(0xe591974db0f03244f4,22,59),(0x497e9464799bb5033c8,22,60),(0x2e0d8c1ce3852b0cdc8,24,34),(0xaa6f862d75af7d3ab2c,24,35),(0x69263ea1a1a461b6c8,25,34),(0x6ac330fcb5d98eb14bc,25,35),(0x53af0f6569d32d8d18,25,47),(0xa68d71e9ad08a4aa98,26,34),(0x2a63017ee5a390f3e4a,26,43),(0xa3f83d3152d636f20c,26,47),(0x4202fc587651b0f025a,26,48),(0x27343951c3059450ca6,26,55),(0x5d94285c71bc27df66c,26,59),(0x61a123033fd97d6b372,26,60),(0x277fcbf75499f840ed8,27,54),(0xb734beb96a30cf1380,29,29),(0x3648f8cffa3f0ad9588,29,32),(0x553a0e6184dc5941fc,29,33),(0x2e51ac807b9d83b50e2,29,49),(0x61e28fa9919e334c1e,29,50),(0x2a28906a4bcefe7566e,29,57),(0x723c298d31c431bc08,31,31),(0x48267e3c89407a7b5c,31,40),(0xc197e7a6dfa64d2e52,31,44),(0x1252bea1c7feda4250c,31,49),(0x546617f3ae48f5748bc,31,54),(0x2679d8c7dc7d2e9de72,32,58),(0x1fcd124ebde45d95f86,33,55),(0xc8f7d64aee4b699aee0,33,58),(0x126d85363a6fc051274,36,38),(0xbc7e884b36913933b8,36,42),(0x307d1febfb813d43de,38,43),(0x929c4d2ef373ffeeef,39,43),(0xb48c0711b47d8ccc08,39,56),(0x6ac4bb604eb7c11e0b,39,60),(0x42c902592e5673d7f6,40,43),(0xb83970677d3f491057,40,46),(0x177124e3fb5bef37221,40,48),(0x71fb59c4f52205097,40,56),(0x18214d9223920ad005,41,43),(0xbb4fc4f407e4152cc2,41,60),(0x60c5dd4c1921163ad0,42,43),(0x5092a1db9632e0884a,42,48),(0x331d9c75a1e894539b8,45,56),(0x7c008902cd8ca5b6b7c,46,46),(0x12da752f88cc96e0812,54,54),(0x12f49bc2d8cd5f45f14e,55,55),(0x393ea3b386473541cc2,58,58)]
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
theorem conclusion : AffineWireTree.Solves t5128 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5128

namespace W113Vega13.C00.N5129
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5129.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x7976c0699a21366c6aca,0x1001010200110,[.raw 2 0x1f77fd7 12 0x132012e012b06013c020a04]⟩,⟨2,0x1679c72932538898fd7e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x66ba25bb9535474532c,0x110101001120,[.raw 2 0x35ddf5f 27 0x12d02053a053805370f3214300a2e0f2b14240a22061d04191917]⟩,⟨2,0x6932894bee386bb5d2,0x210101001110,[.raw 2 0x3dddf57 12 0x12d02013801360130022208]⟩,⟨2,0x1306481f484865db8e,0x110121000110,[.raw 2 0x35ddfd7 28 0x881380b2a03290b2707b6241e216e1f01be1d01dc180a9413013002]⟩,⟨2,0x2b1643b485f6ed4d99a0,0x112101000110,[.raw 2 0x35ddfd7 10 0x1330132012d06013002]⟩,⟨2,0x14ded59743a7f25977fe,0x110102001110,[.raw 2 0x35dff57 10 0x12d0201390137013006]⟩,⟨2,0xb8315d02778a3dc359a,0x110101001210,[.raw 2 0x35ddf77 14 0x12d020139013701320130012b0a]⟩,⟨2,0x1debfc08c110477aa5b0,0x1001010110201,[.raw 2 0x1f775fd 14 0x139013701320130012b0a012d02]⟩,⟨2,0x2cb972979d991e5a30e,0x1001020111001,[.raw 2 0x1f7f57d 28 0x130020881380b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0xa09850f50db38af9154,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x6f69829f4f359ecc366,0x1001010211001,[.raw 2 0x1f77d7d 29 0x13002233b053705311e2e372d322b012a1e2450230421141d08155519]⟩,⟨2,0x84c427a5e684241fd00,0x1011010001211,[.raw 2 0x1d77f75 12 0x13202030401390137012b06]⟩,⟨2,0x27cfebd9c288cc8464ee,0x1012010000111,[.raw 2 0x1df7fd5 8 0x132020133020304]⟩,⟨2,0x1565c676ba412929f516,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩,⟨2,0x396c33fb571d4edaeb46,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x109a0cafef1f29d702f6,0x1000120111100,[.raw 2 0x1fdf55f 29 0x53a193805370f3505321e30052f0a2b5024021a1018020f4619012c02]⟩,⟨2,0xb4481390f026368f698,0x1011011200011,[.raw 2 0x1d75ff5 29 0x1e3c0f3a05392d32052f232e052d012814230221081d02152d19012b02]⟩,⟨2,0x27c4d5bf5873340bac16,0x210110101100,[.raw 2 0x3dd775f 12 0x13b012c012b020308013702]⟩,⟨2,0x23a8c6d39dcf212cddd8,0x2101001010011,[.raw 2 0x377ddf5 8 0x13702013b020304]⟩,⟨2,0x90935153b2918741b74,0x110101211001,[.raw 2 0x35ddd7d 12 0x13c020a040132012e012b06]⟩,⟨2,0x1c87a4c2845fc7c1512,0x2101001011011,[.raw 2 0x377dd75 6 0x13402013b02]⟩,⟨2,0x197ffbf47b6d57c50af0,0x101101210001,[.raw 2 0x375ddfd 10 0x13c0133013206013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5129.length) := [(0x1b175cf5291a7a2d0b12,3,40),(0x4e984087e102a093df2c,13,45),(0x7d2a49c80431ae17cfd0,13,50),(0xfcb94ea9874a9926deb8,14,36),(0x3f31903889bd8fca6bdc,14,55),(0x6c3500bad9c61cf23d5c,16,43),(0xad23c71d2e5730412038,16,50),(0x28916ce8ce82f822260e,16,53),(0xc0227be20a413fba93b8,16,56),(0x22702ce4aaef683e59c24,17,36),(0x350cadad785a58a00d9e,18,56),(0x18f4e8ecefbdb28d1006,20,50),(0x92d66664cb281dda78a8,22,36),(0x34c8c0a4bee7969868f0,22,46),(0x451c75ccc975522df610,22,50),(0x25f06d9575f08398c4d60,24,34),(0x7b7ad033148adc757388,24,36),(0xf17b5f4a24936a0a7ad8,24,46),(0x61df33545d8172cb2cd4,24,52),(0x128a474e7b12f373f790,24,55),(0x7592507de3805e8e0be6,24,58),(0x3fee351100ee0fe6d9e,25,43),(0x2a3d813d1bc1bec7ddc0,25,50),(0x251698788dc4159e0bc,27,54),(0x2a6d5d5c92e9b6d810e2,28,54),(0x476e9347389c5ada7d6,28,56),(0x8441aba3bec67bfe398,29,40),(0x22922ff6b89d8de3bca,29,45),(0x4ebf3b33aff0a8316490,29,46),(0x11ec5226bd0912c555ae,29,54),(0x2267ba1cd464e6b16496,29,56),(0x142848b773cacb603c40,31,31),(0x3f92064712226526b6,31,40),(0x3da6ed3535dd0fb884c6,31,45),(0x67dad62679d7d252081a,31,50),(0x4972ed4e1237bf442608,32,36),(0xe057dfbea028643212,32,40),(0x4f276503cda17d03922,33,40),(0x3912f60c9354e6ed5266,33,54),(0xfd01b7bf2f55d03e60f4,33,59),(0x1ff7560c65211146e441a,34,53),(0x326e9f91cd18a5f3468,36,38),(0x62c87044a054db6f900,36,42),(0xb6979147fa99256d6538,36,43),(0x1394f271bf1fdc177bb9,38,45),(0x963d57e65d4b375cdf4,39,45),(0xe7d5346a1d5d330b62b,40,43),(0x37bcdfae7e96ef54ad53,40,48),(0x128ef97d98dacbd03caf,40,54),(0x3f806069d37db35e25e,40,56),(0x1c28e6749aaae8c36ebe,40,57),(0x9f6303509460933cf3,42,54),(0x213a42ac2da384dd92c,42,56),(0x7b2ff50bec5328c5f01c,43,55),(0x54e7acb84f879c737c32,43,58),(0xce79e8fd53afa682c34f,43,60),(0x63680240cbc9d7b41b2d,44,44),(0x6d10dcf35d730e632108,44,56),(0xed774669f0a3bb4b0441,46,46),(0x1c4f0f32a056f04489e8,46,51),(0x1d4edb94cfd09e0060c,47,47),(0x3bec6951482df0776c50,50,50),(0x6273bbb8d208d7f20a97,50,58),(0x15d7a005c4d3ed6232afc,52,52),(0x97f4caf8bfc684c42006,54,54),(0xcd6b996be270c98d6e80,55,55),(0x7eaa14c9afa6d48a58b8,55,56),(0x12073a970862e785f8512,56,60),(0x4e49b942d805dd8ee04b,59,59)]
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
theorem conclusion : AffineWireTree.Solves t5129 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5129

namespace W113Vega13.C00.N5131
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5131.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x53705ce229d375d8,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩,⟨2,0x2bda73b6a445b8c0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x43add2d2ce03a540,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138020404012c02]⟩,⟨2,0x537fff4fa49865f8,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x2443e5ee9a0212,0x1001010211001,[.raw 2 0x1f77d7d 23 0x130020f380531052f052e052d052b1423081d020e0a13]⟩,⟨2,0x45321a7a82087bae,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x177159d77a473a20,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13802012c020404]⟩,⟨2,0x91309770c7be100,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3a0e52feb5fc17f0,0x110201001110,[.raw 2 0x35fdf57 25 0x12d020a380a370a3605320530052b0a22041d0419020d0f15]⟩,⟨2,0x1f4e0a2a02526cdc,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x1a974670f383b0c,0x112101000110,[.raw 2 0x35ddfd7 10 0x1330132012d06013002]⟩,⟨2,0x1632f281fcea8938,0x111021010011,[.raw 2 0x357ddf5 8 0x12c020404013802]⟩,⟨2,0x3ffc9ad730b7b5f8,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1320201370134013306]⟩,⟨2,0xae3ef6e1dec1b70,0x1010010201111,[.raw 2 0x1df7f55 14 0x1320130012d022402230a013302]⟩,⟨2,0x1617d2b83c5c5b80,0x1012010001111,[.raw 2 0x1df7f55 10 0x1370134013206013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5131.length) := [(0x18c7127af8b0de0b0,0,29),(0x48138ece27de7bc50,1,35),(0x31cd4a4a360c7f320,13,35),(0xe6ee29f81adc5b10,13,45),(0x52e9a0d2a58d6620,13,50),(0x3a47d53d13012370,14,50),(0xa14f2e510e7953f0,14,52),(0xeaf4e09ad257db08,14,56),(0x774293e3e7c33bd8,15,52),(0x3bd216908af42d80,16,43),(0x4b899dae908742c0,16,45),(0x29050f2b103dce30,16,50),(0x418197d339219488,16,53),(0x2c4409dc7e1fdba8,17,46),(0x26c2a36a2a39ea60,18,46),(0x5d2c1dc00fce796e,18,48),(0x179b095136a4e208,21,46),(0xf2cfda2090bd2f88,22,50),(0x79b25d8e16573fe0,22,55),(0x2b1386c19940cc00,23,56),(0x24deabae56be9dfe0,24,34),(0x15925526cddabf8,24,40),(0xb6b2e6f6bd2f26,24,48),(0xb6ab9c76e8d6a1b0,24,52),(0xfbe1d6b11cb423f0,24,56),(0x12deeb666c70f3820,25,35),(0xbcf20491eb999950,25,45),(0x34a563d6dc1e3c0,25,54),(0x79cc2633a33d7e88,25,56),(0xa825dcf034873690,26,34),(0x99b5c3ac9607efd0,26,35),(0x2596fd62601110e4,26,50),(0xa406634be671fdc8,28,46),(0x8dc5c4999018fd20,28,55),(0xe6473940b5e75100,29,48),(0x47c48543ab29c6f8,29,49),(0x17c0eb6c60f9ac500,29,51),(0x15ef67876d198c3c8,29,53),(0xb68d26a0a3dabf20,30,45),(0x2d4a54581b6a6410,31,50),(0x65d412c38610248,32,45),(0x3d461896ff57580,32,46),(0x14ab02cc12f05c7b0,33,34),(0x51b0ca3f9a5e970,33,40),(0x3c80683523aae510,33,45),(0xee142b39fa986e00,33,47),(0x7acd8017678a17f8,33,52),(0x1941f7540fba012c8,34,43),(0x265ad74c7d3c56d98,34,49),(0x397aa171758239008,34,53),(0x38865d3c44f6508c8,34,55),(0x126d396f2eac6d800,35,46),(0x206d8262fd6cdd18,38,56),(0xca3ea3cfc3dbb9c,40,43),(0x2afec8301fed76b9,40,48),(0x1ed420e0e22c6f9c,40,49),(0xa29131352b1aefa,40,50),(0x9e270a702e12e8,40,55),(0xce9393f8be7c114,42,50),(0x18fdf72ab1464080,43,46),(0xf8afcd2a687ee718,43,47),(0xc9a1aa0cd1a19d90,43,52),(0x8940bc69fdca0128,44,50),(0x1dfe9baf7d90a2e34,45,49),(0x197718393ab7b1d4,46,51),(0xedf673f18a5d4ba0,46,53),(0x142b17cb280147cac,46,56),(0x81da01349aaf54bb,47,48),(0x9f464f0ae536a658,47,53),(0xfd97b8aa91f18558,47,55),(0x56d84c116482427c,48,48),(0x1c2cfab0efc46556a,48,54),(0x1be7f499ac91b7cda,48,56),(0x123280c1c3d00f684,49,50),(0x33f49ef378d422ef4,49,56),(0x5e51699facbadf00,52,52),(0x287f911027a615de4,53,56)]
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
theorem conclusion : AffineWireTree.Solves t5131 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5131

namespace W113Vega13.C00.N5132
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5132.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x106ff90c49acd9e2954,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020c04013802]⟩,⟨2,0x30d2b9c6de8fe6e8606,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x421ca5d442f7de2279e,0x1001010110021,[.raw 2 0x1f775fd 16 0x13801320130012e012b02240c012d02]⟩,⟨2,0x75fccafe3643d28d496,0x1001010100120,[.raw 2 0x1f777df 16 0x132012e012b06013801370134022408]⟩,⟨2,0x53a0fa86d07cb475362,0x1001010101120,[.raw 2 0x1f7775f 16 0x13701340132012e012b0a0138022404]⟩,⟨2,0x7443f7c24b0df3dbf0a,0x20110101100,[.raw 2 0x3fd775f 8 0x137020138020c04]⟩,⟨2,0x2a19ab2350322bbbaf0,0x10210101100,[.raw 2 0x3df775f 8 0x137020136020104]⟩,⟨2,0x3066fcc33fdff5efcd2,0x1101001012011,[.raw 2 0x177ddf5 6 0x13402013702]⟩,⟨2,0x3450d3d6a4d9de0876,0x1121001010011,[.raw 2 0x177ddf5 8 0x138020c04013702]⟩,⟨2,0x2e77b985a0c5b31aa30,0x1001210110001,[.raw 2 0x1f775fd 12 0x13301320130022408012d02]⟩,⟨2,0xa5e09c152b872ef2192,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩,⟨2,0x3772f0e35e69dc0bcb0,0x110101211001,[.raw 2 0x35ddd7d 20 0x138023701360134022402230c0132012e012b06]⟩,⟨2,0x15118a56dbe90e290da,0x110201001110,[.raw 2 0x35fdf57 12 0x12d02013301320130022408]⟩,⟨2,0x2e81f747a2401d95652,0x1000101111200,[.raw 2 0x1fdd57f 10 0x135020132012c012b06]⟩,⟨2,0xa40d308609e0b46204,0x1011011200011,[.raw 2 0x1d75ff5 29 0x193805370a32052f232e052d012828240a23061606151e003219012b02]⟩,⟨2,0x33a8d7db5a3a6f46970,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x16b560b78a51a6d14bc,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x4bf48ccc97d3dd8c872,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x131a9c9ebf44a11777c,0x110101001120,[.raw 2 0x35ddf5f 16 0x12d02013801320130012e012b02240c]⟩,⟨2,0x40f0e1ba2bbd2ab766a,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1320201370134013306]⟩,⟨2,0x3ac074c82b9b1caa386,0x112101000110,[.raw 2 0x35ddfd7 10 0x1330132012d06013002]⟩,⟨2,0x201e994f506b8052a,0x102101110000,[.raw 2 0x37dd5ff 10 0x1330201370134013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5132.length) := [(0x13fba1f9a9f0d3587c58,12,31),(0xcb0020c0bc00923c072,12,53),(0xf0bc352dbe2d5c9aa4,13,29),(0x7e80519aa6c8d6273cc,13,45),(0x40c2dd0f42da147b860,13,52),(0x465e0c0158ab6d879c4,13,54),(0x3522d7cfb95282d70b58,14,36),(0x148f45e991f911f450e6,14,50),(0x112cf8942eeeaa7558cc,15,52),(0xeae6b8d0f14206992a6,16,43),(0xe024cb1c2a3119ea63a,16,48),(0x6ed6ee07faab6cbfe2a,16,49),(0x1612ed9ea9b9c54475ea,16,50),(0xd10cc9b51d40e8ebe8,16,53),(0x156bd0bde49b20b45b40,17,36),(0x2277ae68cc2b4a546c4,18,24),(0xa5c761ace0d0fee83f6,18,46),(0xadcc9a6c0cb163664fc,18,50),(0x155291cca34e9235d686,22,46),(0x11b75e8f8aa99e8f440c,22,50),(0xef5503e825f03eba3b2,23,54),(0x541d362660be94eb4cc8,24,34),(0x2dd6da893c20d966b57c,24,35),(0xe195518466a995ae5cc,24,36),(0xc2703caeef69866f2a,24,40),(0x3e2df027809c5ac46a8,24,45),(0x71ec74a4fbf0c3cd654,24,46),(0x196f9309348a70246e,27,46),(0x1d872e4d16f42a640ac,29,29),(0xbb59793d57a0645198c,29,45),(0x1b4a971b6450c0faf22,29,46),(0x183016f206f39702cba4,29,54),(0x8942f0639b98915eac,29,56),(0xfa116c00236737c7e68,31,45),(0x12970277c1ebac980bc,31,50),(0x57c23e5d668a9579dde4,32,36),(0x2230c7656bbd5942e6,33,40),(0x466a446e9a6e5dea1838,34,49),(0x59cf86ef0e91667fc7fe,34,53),(0x11d77ae42d90ced4c572,35,43),(0x24b412c1eb51a1441c82,35,49),(0xfb6aa55274589e50e,36,38),(0x62bcab9dcac80fd87d76,36,50),(0xe8a316134dd8afdfed,38,45),(0x279168589761d331fa,38,54),(0x12b4ef62be55e4d7d32,39,45),(0x81221503c7e1a7f273,39,55),(0x222ddb838eb62e40520,40,48),(0x1baf58f64664b879bad,40,49),(0x8ea3db5873f203c5b6,40,50),(0x9e7573f991e9a0e9f1,40,54),(0x32251c3199713fb63b5,40,55),(0x14da48842141befe614,40,56),(0x4f5cac7a0b42bdf321,41,55),(0x42b1bce6d09600dbba,42,50),(0xabfc6b548d7ad8cbd,42,55),(0xa9a6b0cbd377ee09522,43,47),(0x2f7738d6fad9bc1f6435,44,44),(0x12d57d3d2e2ea865b86c,45,45),(0x1ffa0ca3ee7d0a29252b,46,46),(0x6ec8252a283b3c75e15,46,50),(0x26b5a7f0ca1a18f6ba19,46,51),(0x169c77f9ba200a409e2c,46,53),(0x106a19635515fb2ac765,46,55),(0x1cbe19054d7ca3c2b24c,48,48),(0xac275174bebbf427f20,49,50),(0x1e28bfce87d653a6d264,52,52),(0x14dce6c0c48a6754570f,52,54),(0xa2fc172df2e138bb68e,53,54),(0x14a3d573bc885318ff3,54,54)]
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
theorem conclusion : AffineWireTree.Solves t5132 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5132

namespace W113Vega13.C00.N5133
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5133.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x191f7de0f22caf2,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x3a1074bd7b779da,0x110101001120,[.raw 2 0x35ddf5f 29 0x12d02193505340a3205300f2f052e0f2b1424021a0e19021802132819]⟩,⟨2,0x4e5d756851e9baa,0x200100111100,[.raw 2 0x3fdf55f 31 0x12b0214350a3405320a310f2e0a2d01280a24021d0215060e020d280c371b]⟩,⟨2,0x1e8ebc6b21212c4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2eec441e9831d8c,0x110201001110,[.raw 2 0x35fdf57 12 0x12d02013301320130022408]⟩,⟨2,0x19711e574c89cbc,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012b020604]⟩,⟨2,0x3afeb5c33e79c10,0x1012010000111,[.raw 2 0x1df7fd5 8 0x132020133020304]⟩,⟨2,0xdd9407858ce19a,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x1a737d2ac000d42,0x1001010110021,[.raw 2 0x1f775fd 29 0x193505340a3205300f2f052e0f2b1424021a0e19021802132819012d02]⟩,⟨2,0xbc16da125b701a,0x110100211100,[.raw 2 0x35dfd5f 21 0x535052f0a2b0420021d0216020f140f012e020004]⟩,⟨2,0x26b18fbd428d8d8,0x1211011000011,[.raw 2 0x1d75ff5 31 0x14350a3405320a310f2e0a2d01280a24021d0215060e020d280c371b012b02]⟩,⟨2,0x237c9d4367e628,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xa619663e4d25d6,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩,⟨2,0x3a04eb53dbf676,0x112101000110,[.raw 2 0x35ddfd7 10 0x1330132012d06013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5133.length) := [(0x5846cd80ed7794,12,24),(0x1d6077739ebdfb8,12,25),(0x3ccd80f09e5a9dc,13,46),(0x4c58edc03aa018,13,52),(0x2ae046f8cb445a0,14,24),(0xc4a3d2a9de7b6ec,14,36),(0x4df6c30727c890c,14,50),(0x9ff9f6e7118b252,14,52),(0x67146317686f3b6,16,43),(0x1b44799f7ea10c6,16,49),(0x9c5b964d1d04120,16,50),(0x9ffc914db1599c0,17,36),(0x72af6c1f096184c,18,24),(0x55fa20a36c7e010,19,49),(0x15d4530da5df008,20,45),(0x12a9e6f03bc0a98,21,36),(0x16a477687be0ba4,22,24),(0x20942f6d88fe7f2,22,50),(0xdc9d016a8e96d74,23,36),(0x55d3b0eec55194,23,40),(0x5eba9974d9317c6,23,53),(0x775b5f1855df580,24,35),(0x6b4c78ee4ba3d6,24,40),(0x8a0c02f95e1bf44,24,45),(0xb22b3632586ebe2,24,46),(0xa516d906d6607d0,24,50),(0x1e5d33c0772ad78,24,53),(0x21eaab2938d69c4,25,29),(0x1c115232c8cfcc4,25,32),(0x982d92154886be0,25,35),(0xc09fbc1ab58b618,25,46),(0x105b714647d7bad0,25,47),(0x225d63896058968,25,53),(0x256395bcffef378,26,36),(0x6d9531324c760c2,26,43),(0x932bcb38004d84c,26,47),(0x41da15eda555978,26,53),(0x16464a8440c54d4,29,29),(0x14c521efe61180,29,32),(0x1059e48590ade1c,29,44),(0x6c3811bd13fb668,29,46),(0x1df6cbfc7c4e850,29,49),(0x10899ea8e41dfea,29,52),(0xc58853d98bcf538,31,36),(0x2b2cf19ba299ebc,31,45),(0xf3674547e6f031a,31,50),(0x2f015e53d53cf60,32,33),(0x1c0e5639c2349730,32,36),(0x1029ac0ba4b7a2ba,32,45),(0x6cd483d52a607ba,32,47),(0x9663507d96f80e4,32,48),(0x6c8d0a54b47a0a0,32,53),(0x6906cc0d48a8e30,33,35),(0x182e34bc938645a0,33,36),(0x508162dc14e5a0,33,40),(0x1b37c295197b47e2,33,53),(0x55a221a670f21a4,35,43),(0x250f19045516b2e,36,38),(0x2a1236a247a06d7c,36,52),(0x57d9cde6a53c44,38,48),(0x1f39378d61cb2f4,38,53),(0xfa184165c115d8,39,45),(0x35717f3854cd5,40,48),(0xcd9fe88fe10e1bf,43,43),(0x1f9cacaeb9edc0cb,43,46),(0x1b68a00073c042f6,43,47),(0xda83094bae6db3,43,50),(0x19a57772dd69c77,43,52),(0x97f63e847c72aa6,45,45),(0x694e42bb71a8b2a,45,46),(0x1e9667385a242c1,46,46),(0x21f5087ea672de15,46,49),(0xe599810f48c6a13,47,47),(0x1fac7e3e82c41bb0,47,49),(0x1e299945a1b4596b,48,53),(0x23b0e7f8593bfbd8,49,53),(0x13c8df5fcffe15d8,50,50),(0x14ac2c303a640d73,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5133 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5133

namespace W113Vega13.C00.N5137
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5137.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x25830,0x210010000111,[.raw 2 0x3df7fd5 12 0x1350201330130012d020c08]⟩,⟨2,56824,0x210010001111,[.raw 2 0x3df7f55 12 0x1350130012d060133020c04]⟩,⟨2,18393,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,59080,0x1011011200011,[.raw 2 0x1d75ff5 29 0x5341432052f232e052d01280a241e230621041d02161e002319012b02]⟩,⟨2,0x1ca65,0x110101001120,[.raw 2 0x35ddf5f 27 0x12d020a3505320f30052f0f2e0a2b0a24061d021a02190a0c1417]⟩,⟨2,0x2284b,0x110201001110,[.raw 2 0x35fdf57 12 0x12d02013301320130022408]⟩,⟨2,1096,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x26b6f,0x1010010200110,[.raw 2 0x1df7fd7 16 0x135012f012e0601330130012d020008]⟩,⟨2,76252,0x1010010201110,[.raw 2 0x1df7f57 16 0x1350130012f012e012d0a0133020004]⟩,⟨2,0x30542,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,19441,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5137.length) := [(1613,0,0),(4134,0,1),(3811,0,2),(3719,0,3),(4517,0,4),(3444,0,5),(3695,0,6),(3758,0,7),(3333,0,8),(3381,0,9),(3934,0,10),(3385,0,11),(3645,0,12),(0x42989,0,24),(18850,0,40),(2065,1,1),(3614,1,2),(3728,1,3),(3718,1,4),(3635,1,5),(3701,1,6),(3251,1,7),(3562,1,8),(3704,1,9),(3142,1,10),(4217,1,11),(4296,1,12),(0x9b57c,1,50),(1783,2,2),(3712,2,3),(3745,2,4),(3763,2,5),(3736,2,6),(3753,2,7),(3669,2,8),(3794,2,9),(3650,2,10),(3674,2,11),(3738,2,12),(1827,3,3),(3691,3,4),(3679,3,5),(3688,3,6),(3681,3,7),(3695,3,8),(3686,3,9),(3710,3,10),(3706,3,11),(3690,3,12),(0x19634,3,40),(0x26a190,3,45),(41242,3,46),(0x99b94,3,47),(0x337c35,3,50),(0x6c076,3,52),(0x6fc180,3,55),(1386,4,4),(3792,4,5),(3664,4,6),(3086,4,7),(4029,4,8),(3968,4,9),(2974,4,10),(4592,4,11),(4163,4,12),(1816,5,5),(3711,5,6),(3930,5,7),(3704,5,8),(3611,5,9),(3961,5,10),(3469,5,11),(3517,5,12),(1842,6,6),(3671,6,7),(3668,6,8),(3754,6,9),(3675,6,10),(3686,6,11),(3640,6,12),(0x211a0c,6,29),(1938,7,7),(4044,7,8),(3849,7,9),(3851,7,10),(3581,7,11),(3405,7,12),(0x19f455,7,50),(1823,8,8),(3565,8,9),(4072,8,10),(3256,8,11),(3499,8,12),(1870,9,9),(3942,9,10),(3416,9,11),(3264,9,12),(1877,10,10),(3705,10,11),(3516,10,12),(1822,11,11),(3946,11,12),(2127,12,12),(0x63010,12,25),(0x1f010,12,26),(0xc04e9,12,43),(0x5ff91,12,45),(0x3560a6,12,46),(0x1422f9,12,52),(0x406ba,12,53),(0x277cc,13,45),(0x316a3,13,46),(0xeab11,13,50),(0x3c15e,13,53),(6996,15,45),(96635,15,53),(54214,16,50),(0x92a80,20,50),(0x749d6,21,46),(0x2379f,21,53),(57977,22,24),(81219,22,53),(72043,23,45),(35023,24,36),(0x1d704,24,47),(0x29d56,24,50),(6491,25,40),(91028,25,46),(0x741b5,25,53),(67062,26,47),(0x22492,26,53),(0x3fb45,29,36),(95342,29,47),(0xa6d79,29,49),(0x26fcd,29,50),(13190,29,54),(0x91b5f,29,55),(0x89533,31,53),(8305,33,39),(23287,33,40),(0x197e8,33,43),(0xb2170,33,46),(0x10fd99,33,47),(0x99e60,33,53),(0x173b25,34,55),(0x621f6,35,46),(0xe1874,35,48),(0xefe32,35,52),(28081,36,39),(0x1c3f3,36,40),(0xb6e10,36,45),(0x2b12d1,36,50),(0xfc821,36,55),(74401,40,48),(8934,40,52),(0xda76d,43,47),(0xc5f42,43,55),(0x776b4,45,47),(0x15e88c,46,47),(7040,46,49),(0x20aa52,46,55),(0x234576,47,53),(0xd34c4,48,49),(0xcf256,48,50),(0xd1a44,50,55),(0xfcf51,52,55),(0x1fb7dd,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(456,![25,-14,-2,0,-40,11,-1,-10,16,15,-14,18,2]),(938,![16,36,-1,0,26,-20,7,-35,-25,12,-36,40,20]),(1096,![23,-10,6,0,-27,-12,7,-8,8,23,-35,40,17]),(450,![0,29,-2,0,24,-7,-5,-13,-8,-28,-10,12,40])]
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
theorem conclusion : AffineWireTree.Solves t5137 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5137

namespace W113Vega13.C00.N5138
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5138.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x43516f4f6a2b8b3e4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x21f655e5565537222,0x1210010001111,[.raw 2 0x1df7f55 12 0x1350130012d020c08013302]⟩,⟨2,0x17bd5b2aae482bb0,0x210010000111,[.raw 2 0x3df7fd5 12 0x1350201330130012d020c08]⟩,⟨2,0x8f8a96a8933dd9b44,0x110010000121,[.raw 2 0x35f7fdd 25 0x135020a370530052f142e0a2d052b0421021d0218020d0f15]⟩,⟨2,0x3bdb1e35bb29d9464,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩,⟨2,0x8e75d336377eb7384,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404012c02]⟩,⟨2,0xec0f685b4e3f5ef4,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b020a370535053414321e2e052d01280a241e230821021d02151e19]⟩,⟨2,0x1ed28d45c17bd59de,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1fddf5be8e2aeea82,0x1011011200011,[.raw 2 0x1d75ff5 29 0xa370535053414321e2e052d01280a241e230821021d02151e19012b02]⟩,⟨2,0x6a10e59b97ed01fb2,0x110101001120,[.raw 2 0x35ddf5f 27 0x12d020a370f350530052f0a2e052b021d04190218020d0a011417]⟩,⟨2,0x49ed5da7d32aa3750,0x110201001110,[.raw 2 0x35fdf57 12 0x12d02013301320130022408]⟩,⟨2,0x1b1c3dd89fc719014,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13602012c022404]⟩,⟨2,0xda317f1a7c60e6f4,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0xbf266fb8909b4846,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1320201330130012d06]⟩,⟨2,0x4ed67beb4b30cdc30,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x8d718c8f235a98a0,0x110100211100,[.raw 2 0x35dfd5f 33 0x6435193464307d2f4b2d01962b01280227022664230a20321d01fa19012e020004]⟩,⟨2,0xc2d183fd845bda3c,0x1010010200110,[.raw 2 0x1df7fd7 16 0x135012f012e060137012c012b020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5138.length) := [(0x45b9ba0e4b141eae84,3,33),(0x64cb0ba055c67e00c,6,40),(0xed10b25fb548ca234,14,50),(0xed6fdcdf94cdfd72e,14,53),(0x6c4e6b9745ba06a46,15,47),(0x87bc20f035c95d82c,16,33),(0xd79e0440315b391ba,16,47),(0xde74000218da2b9ec,16,54),(0x97da84a3bfe72b3d0,17,43),(0xa0357c9b5d5712bea,17,46),(0x5c2bc602ef1294424,17,53),(0x18a01b7f40fe4d22bc,17,55),(0x51b701b5f547bec4,18,18),(0x3bf3b60a47a5e2aa4,19,43),(0x9153f9c6f87ca2e52,20,48),(0x43487922c0a20cd70,20,52),(0x56863df9d0543074,21,29),(0xa2399be6cab37585a,21,45),(0x20d712622b7526a46e,21,46),(0x3ba92465e4fe05314,21,48),(0x196a869adf9c9f054e,21,53),(0x9f397390f65466ec2,21,55),(0x38dcfd10383fd0f62,22,48),(0x8cd3753e0eecaa96,22,52),(0x1705a0978565e9078,23,29),(0x3dacf9531f7f8a09a,23,48),(0x104ce25c2c755cfb42,23,52),(0x53df663f2c9fadc24,23,53),(0xb3b3c324fbb12abd2,24,50),(0xa0c9c89f6d682a01c,25,29),(0xeae97af7727e7c6b8,25,46),(0x1ac8374c7adb738338,25,47),(0x85dfbcc49c96fafe,25,52),(0x6b04c84ed1821c630,25,55),(0x962550693b5d092a0,26,46),(0x6fafeb711c72c85b8,26,47),(0x503ff544437e01ef6,26,52),(0x641b75ca211b73428,26,53),(0x20fd3caa815362528a,27,45),(0x17fb8a5e4969721d94,27,55),(0x7d55b99f60abc8cc0,28,52),(0x9fbe258c6b6845914,29,32),(0x6df44661309144c3c,29,33),(0xf2b001274dac71780,29,49),(0x2a410428025a2681a,30,45),(0x561b025363c27a61a,31,45),(0x3c03aa66091e93432,31,50),(0x4d2644bb1cd74758,32,40),(0xc05dd737f03d02606,32,43),(0xa03f8d242033a4f44,32,45),(0x6bb1afcb080355782,32,52),(0xe02efd12d8d41518,33,40),(0x3271232126c1c88c1c,33,46),(0x23a800c3e892472e3e,33,47),(0xb9d6a72c4cf8b1e,33,48),(0x71c16f6568d23c44a,33,52),(0x1c9480f12a37d70d3c,33,53),(0x21d9354d63674104ea,33,55),(0x312cb9c057ec37351,38,45),(0x2874f74f613777fee,38,46),(0xca84847a96754f1,38,53),(0x24de4fa3c482addef,38,55),(0x15ffae04a540bcf26,39,50),(0xb7d9b26f7318cf14,39,53),(0x34bbb753cda331052,40,48),(0x3141534a3f7198534,40,50),(0x11029a1c30435b027,41,48),(0x13a6e952443cbdd85,42,45),(0x10a9893dcad4f3482,42,46),(0x60836832c457629d,42,55),(0x12b434349156bb1d1,43,43),(0x1ceac5756a2a6c674b,43,47),(0x46e596c2584c2b564,48,52),(0x2409f1a56dd5083a9c,52,52)]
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
theorem conclusion : AffineWireTree.Solves t5138 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5138

namespace W113Vega13.C00.N5139
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5139.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xf5936176821e8cfd6904c4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xcd0ca2cb3e8c051569b504,0x110020000111,[.raw 2 0x35fffd5 21 0x1350205360530052e052d022004180217020d0a11]⟩,⟨2,0x16087919c28d5adff820d1c,0x210010000111,[.raw 2 0x3df7fd5 12 0x1350201330130012d020c08]⟩,⟨2,0x11c14ee0a5586507d036bf4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x65ddc9b354ab8fc8e1532,0x1210010000111,[.raw 2 0x1df7fd5 12 0x135020c0401330130012d06]⟩,⟨2,0x3fdb84e29d3166be7babc6,0x1001210110100,[.raw 2 0x1f775df 25 0x5350a330532052f0a2402190618020e0f1101360130012d06]⟩,⟨2,0x163730511189c7ea35b17b4,0x1001010100120,[.raw 2 0x1f777df 16 0x132012e012b0601360130012d020408]⟩,⟨2,0x170411a8493e2c715fa95c,0x110201001110,[.raw 2 0x35fdf57 27 0x12d0214360a350534053305320a30052f04190a180412020d1417]⟩,⟨2,0x36bc59b392418f45e00526,0x110101200110,[.raw 2 0x35ddfd7 36 0x7d3601e13564347d2f01fa2e01e12d01fa2b012a04275a20321d5a15501304bf1b013002]⟩,⟨2,0x578f2604634de34bc69076,0x1001010200110,[.raw 2 0x1f77fd7 25 0x132012e012b0623360a30192b02280a210e200a190a163c11]⟩,⟨2,0x53b5ad134983db28e75c12,0x110100211100,[.raw 2 0x35dfd5f 33 0x6435193464307d2f4b2d01962b01280227022664230a20321d01fa19012e020004]⟩,⟨2,0x10d5cd4f6dd583a1ac2181e,0x110201001011,[.raw 2 0x35fdf75 25 0x1360130012d0605350a330532052f0a2402190618020e0f11]⟩,⟨2,0x20cea10f2194bafcd390e8,0x1001020111001,[.raw 2 0x1f7f57d 25 0x1300205360535053405330a31052e0f2d0a240618040d1415]⟩,⟨2,0x32b766b3944e5ecf536e10,0x1001010211001,[.raw 2 0x1f77d7d 36 0x130027d3601e13564347d2f01fa2e01e12d01fa2b012a04275a20321d5a15501304bf1b]⟩,⟨2,0x6f9270e5c297145314c322,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x3922dd2e800d4174980f9e,0x1001010110021,[.raw 2 0x1f775fd 27 0x5360a350a30052f0a2e052b041d021a021902180a0c0f17012d02]⟩,⟨2,0x6ca5e7bf317a1f0c92af0,0x1001210110001,[.raw 2 0x1f775fd 27 0x14360a350534053305320a30052f04190a180412020d1417012d02]⟩,⟨2,0xe913ab12570e61adfc0038,0x110101010021,[.raw 2 0x35dddfd 16 0x13602040401320130012e012d012b0a]⟩,⟨2,0x6a8ad85811dd0e11425ca,0x110100200110,[.raw 2 0x35dffd7 44 0x8b33604bf3501af3406eb3205ee2f079d2e0ea12b012a1d2705bc2302de2202ac1d0a160cf21b0130020604]⟩,⟨2,0x8aec329010edf7c66a4ac2,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩,⟨2,0x6da8677185de3cb3cc0b9e,0x100200111100,[.raw 2 0x37ff55f 34 0x12b0201c336193401aa320530192f4b2e642d01280a1d281842170814260d01f01b]⟩,⟨2,0x9d39dca172e48b0c8bf698,0x210101001110,[.raw 2 0x3dddf57 12 0x12d02013501330130020c08]⟩,⟨2,0x1f9f2a0a79f9238db4e936,0x102101111000,[.raw 2 0x37dd57f 10 0x1330130012d06013202]⟩,⟨2,0x206a36cb2358cbdd0e658a,0x101011200011,[.raw 2 0x3775ff5 12 0x12e012c012b020008012f02]⟩,⟨2,0x656ea8667f78e60625cf8e,0x1010100211100,[.raw 2 0x1ddfd5f 12 0x12f02012e012c012b020008]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5139.length) := [(0x57c68afe2acb0aad5b930c,3,38),(0x37aeeb71cfcfd1d3bdf604,13,13),(0xbe0ce4f4c553b21095c768,13,14),(0xfea932fa4df14ced27c2d0,13,18),(0x1e70420819d5ec6d4a20d70,13,24),(0xecfd1cc5719aa6b0172e08,13,29),(0x8ed60e13358e9e00731a0c,13,31),(0x103b4a4c97ab2549467be88,13,33),(0x2eaeac4896a3167a8e1268,14,14),(0xb41752d628992381f7c168,14,16),(0x1f705cec1ff53ebeea76518,14,53),(0x8bdbcc39ea9d9e56868ec8,16,33),(0x127475cc0b71b40b5829574,16,50),(0x1d84d76d0718fac61bfdfec,16,53),(0x103808c240106ba36aaa0c8,17,18),(0xdeed809d5749228cab164,17,43),(0x17c1e0891f0d4800283a798,17,46),(0x166f1fad0cc067a930f6968,17,47),(0xdf3b044bf43211fa2dd0b4,20,32),(0x3ecc97c23bc54c93b3a3274,21,46),(0x9ae90dd5b7e74c8829f230,21,52),(0x3d36c191003c96b414cf28,22,24),(0x1432af4adcca1938ca61518,22,48),(0xecc07af0df7ded6f1d8296,22,53),(0x46d7519c1a86a3e01e4bc4,23,29),(0x155743f06f0cb087014206,23,40),(0x341f0f50044863f54da5848,23,52),(0x1498fa2119baa7425c2c,23,54),(0x1d15b5958a4044bb47bda,24,38),(0x1e1aaa0b14f2dc4d0ffd26,24,39),(0x1893a5a1e434cdce65d5b4,24,40),(0xd0406449f452b9911cda94,25,29),(0x57ee896c93d09215b3a874,25,47),(0x14bc5de01abec958bd69a1a,26,46),(0x1fad12257c08cd3d9b13a0e,26,47),(0x363451bb7e44ca69bab7ec,26,48),(0x7c1e053cbdf11f20063810,26,53),(0xf24c9b15bac42fe810a25c,27,46),(0x1595484b05d44e64b70276,27,54),(0x418d2a0f7db208752459d6,28,46),(0x1b8b58dd453e70cfda4842,29,40),(0x18dbce3e3967d467cd66638,29,54),(0x715b7bffa58931ceb07684,31,44),(0x77c2dd75ce42b6d68db482,31,45),(0x10d0f5023c7cca551aac8de,31,48),(0x28589c5696c0aa36f87b670,31,50),(0x130bb6d2696718f73e86e40,31,53),(0x1486c22563507214f14bd0,32,39),(0x4c22377ac05ee451cb6e08c,32,43),(0x9908e3ea809778c23405e4,32,47),(0x16a404866813f33bafb6a0e,32,52),(0x22d38995b35182809bc74c,33,40),(0x7d748fe58f63c458ca29c9c,33,54),(0xb0bcb111b76f37969e5a,38,40),(0x83cbb18e88224a46d304d,38,43),(0x2dc37ff2d204f95357be53,38,45),(0x2b3558da5030072867096a,38,47),(0x27ba7ec68cfcd028a8f24c,38,52),(0xb9977410e24d2c76480299,38,54),(0x286cdb4522a2f0f86eb220,39,45),(0x6b707f1c1dfd33eb183074,39,50),(0x534d532da61032a3d14572,40,48),(0x949952cf29974193a21dbe,40,50),(0x297a4fe77e13663b2e699b,42,46),(0x680a5fa70b2f6bfbabe35,42,47),(0x4f9545941a260854f008f1,51,51),(0x34a24f6556401dd8e0a738e,52,52)]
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
theorem conclusion : AffineWireTree.Solves t5139 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5139

namespace W113Vega13.C00.N5143
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5143.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xbefd5917d7b2205a,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013502]⟩,⟨2,0x15ab262e9fea0700e,0x110020001111,[.raw 2 0x35fff55 23 0x136020a380a35053405330531021d02190218040d0f13]⟩,⟨2,0x16c0586d80653d488,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013502]⟩,⟨2,0x16c426cb04456c58,0x110010001121,[.raw 2 0x35f7f5d 25 0x13602053805370a350532052f0a2e052d0a2b061d04190f15]⟩,⟨2,0xcafdaef801c694b8,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201350132013106]⟩,⟨2,0x12e98d16cc5a91014,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370135012c06]⟩,⟨2,0x20f038cd8eb1e2d30,0x110100211100,[.raw 2 0x35dfd5f 31 0x643619347d2f01962b012801270326642332220a20321d029317012e020004]⟩,⟨2,0x283ef74d1dff7a46,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x3e6e8748c9bda6cc,0x110201001110,[.raw 2 0x35fdf57 21 0x12d020538053705340530041d0219021802120a11]⟩,⟨2,0x12ff3008b8cda45a8,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d0205380537053605320a30052f0a2e0a2b061d04190f15]⟩,⟨2,0x6155a8fcf0b1e0f8,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x519b7808e2aef29a,0x1001210110001,[.raw 2 0x1f775fd 21 0x538053705340530041d0219021802120a11012d02]⟩,⟨2,0x38a20d4fee55c416,0x1001010110021,[.raw 2 0x1f775fd 25 0x5380537053605320a30052f0a2e0a2b061d04190f15012d02]⟩,⟨2,0x2304dac354f4db776,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1320201330130012d06]⟩,⟨2,0xbefd343a1cd36422,0x1002010111001,[.raw 2 0x1ff757d 10 0x1300201330132012d06]⟩,⟨2,0x32faf427f6472ba,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138020404012c02]⟩,⟨2,0x2a416019c39f90708,0x1000120101100,[.raw 2 0x1fdf75f 19 0x138020536052c0220021d02190218020d0a0f]⟩,⟨2,0x15216bf3ca0d350c0,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1370135012c06012b02]⟩,⟨2,0x35a7c0cb532784be,0x100200111100,[.raw 2 0x37ff55f 12 0x12b0201350132012c022408]⟩,⟨2,0x314dad55a95a8328,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013102]⟩,⟨2,0x45596653fb67cfa8,0x111001210011,[.raw 2 0x357ddf5 27 0x12a02b62314200a1e481d0a1c141a0a160a13140d01cd15013802]⟩,⟨2,0x2aa5e41e54491bea,0x111021010011,[.raw 2 0x357ddf5 19 0x536052c0220021d02190218020d0a0f013802]⟩,⟨2,0x1578d215e72a5b7f6,0x1010010201110,[.raw 2 0x1df7f57 12 0x136012f012e060133020004]⟩,⟨2,0x58073d34bff92772,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13802012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x3118229cc22716c0,0x110100011121,[.raw 2 0x35dfd5d 23 0x53805370a360535052f052b0221061d021a0f13012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5143.length) := [(0xa289698257e7b807c,13,35),(0x4943764100d1e7e9e,13,50),(0x9240bdeec5ab82e56,13,54),(0x3ad1aa43135aeaabc,14,50),(0x31c0fed84fa3b37e2,14,55),(0x19113361534d9d0a8,15,35),(0x29eaed8fa2cc4cda,15,45),(0x6494e2d91d436f20,15,54),(0x322e91318c1929fb8,16,33),(0x35ae5cbd3b60e529c,16,43),(0x64e510b1b373baaa8,16,50),(0xa7e42e89ffab5150,17,29),(0x3106cd6687fb4d384,17,43),(0x65f6e4e0f860e1e8,17,46),(0x1b5bec19596c48e0,18,24),(0xf3d5cbd1532c597e,18,53),(0x322bdedde5621c70c,19,43),(0x243b26ea0a04fd03c,21,29),(0x7af622ebebb240c90,21,46),(0x450fbda58d518050c,21,56),(0x2b139d0f36d497894,22,24),(0xafb4b325b8178760,22,25),(0x1357a9051cf0cf20c,22,33),(0x539c4160071474f66,22,52),(0x8d037a48043294fc8,22,54),(0x11fc06a61fdd7b3c8,23,29),(0x364583d91fbaaa746,24,46),(0x1eba93d996b54a32,24,55),(0x9a3c9e23a025fe4c,25,25),(0x9e6bad61db071870,25,29),(0x28047f933c5fcf924,25,46),(0xa8bcf3e47a991638,25,47),(0xca5db84eab9b4030,25,52),(0x5da3302ded2666e50,26,46),(0x40b27fa325b5164fe,26,47),(0x5b82c7752587deef0,26,55),(0x45e363cbd7c6c1f7e,27,48),(0x269a604d01f3c9438,27,50),(0x507dee9a3bfef48c,28,29),(0x1d6641ed708158d48,29,32),(0x34fe2d3e086f99120,29,33),(0xf9edd2558e81d28,29,48),(0x638351228a4b85126,29,49),(0x36a87c76eab32e7a,31,50),(0x21aa1e696724d0e4c,31,52),(0x33961584a398406f6,31,56),(0x6575b1275e56fdbd4,32,46),(0x77545da0b55f4f496,32,47),(0xdb37ae8ad1e7c2f1e,32,54),(0x2707e46e2be145f8,33,40),(0x4e13accab3f8fab1a,33,46),(0x2ef54266ec5ac1d2c,33,52),(0x6674bf718ce308ff8,33,54),(0xb4ef2fdf5e5dd639,38,45),(0x2ac06bd789755e56,38,54),(0x4ef73608cdea0556,39,45),(0x5177ad411f0daae4,39,50),(0x145b9a957d480a75,39,56),(0xd57f2ecdb9f813d4,40,48),(0x61a255615029aa64,40,53),(0x3a37d4172b3ae64f,40,56),(0x1310626bd8f29b0,41,53),(0x8dc46a517edd0dc0,42,45),(0x28052c4b25736e8,42,56),(0x38b802cf24703546a,43,43),(0xc0659bb127f94d375,52,52),(0x840b132526bef12a,54,54)]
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
theorem conclusion : AffineWireTree.Solves t5143 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5143

namespace W113Vega13.C00.N5144
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5144.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x31a087cd617eb65d40caca,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13702013502]⟩,⟨2,0x71e360227bedc10f12f930,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013502]⟩,⟨2,0x23bde1da29ed0e668c8290,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013502]⟩,⟨2,0xabc2de0b19fcd8eaed712,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b0219380536053405320a2f282e052d01281e240616061528003219]⟩,⟨2,0x457db3de1a1496744a8948,0x1001010100120,[.raw 2 0x1f777df 16 0x132012e012b06013801360135022408]⟩,⟨2,0x2bc6facba6a99e9ef802d6,0x1001010101120,[.raw 2 0x1f7775f 16 0x13601350132012e012b0a0138022404]⟩,⟨2,0x99b239f8cbe44287600ae,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d02053705360a320f30052f0f2e0f2b0a24061d04191415]⟩,⟨2,0x1abef85e27e8c89e8aea52,0x110201001110,[.raw 2 0x35fdf57 12 0x12d02013301320130022408]⟩,⟨2,0x9a53c3c9ee5065cb75284,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x432ed7e26d6aea69ad0afa,0x100200111100,[.raw 2 0x37ff55f 12 0x12b0201350132012c022408]⟩,⟨2,0x39a80503b12b35d722dd74,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201350132013106]⟩,⟨2,0xaa8640bcf6a7fe0bdc0fc,0x1002010111001,[.raw 2 0x1ff757d 10 0x1300201330132012d06]⟩,⟨2,0xfaba017a2a99c08406522,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x2e9fbf853300bf9880bfca,0x1001010110021,[.raw 2 0x1f775fd 25 0x53705360a320f30052f0f2e0f2b0a24061d04191415012d02]⟩,⟨2,0x2ae83767debfc21b1e4ffe,0x1001210110001,[.raw 2 0x1f775fd 12 0x13301320130022408012d02]⟩,⟨2,0x1732885a80865918eb38c,0x1011011200011,[.raw 2 0x1d75ff5 29 0x19380536053405320a2f282e052d01281e240616061528003219012b02]⟩,⟨2,0xe65aa3cfe2fd6d1667584,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013102]⟩,⟨2,0xd029144c1057c0c5f6efa,0x1020110101100,[.raw 2 0x1fd775f 14 0x137013501340130012d0a013802]⟩,⟨2,0x61aa899c08d52aec2f696a,0x20110101100,[.raw 2 0x3fd775f 14 0x136013501340601380137013506]⟩,⟨2,0x11519bcdc12a4d3196f1d8,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1370135012c06012b02]⟩,⟨2,0x33e080b3706849c8a92ba6,0x110101011021,[.raw 2 0x35ddd7d 16 0x138013601350224080132012e012b06]⟩,⟨2,0x8724ba87e722e7ec22dfc,0x1010010201110,[.raw 2 0x1df7f57 12 0x136012f012e060133020004]⟩,⟨2,0x134f1303a904395980259e,0x110101010021,[.raw 2 0x35dddfd 16 0x138022404013601350132012e012b0a]⟩,⟨2,0xf5fa690b37dad57729c1e,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201350132012b06]⟩,⟨2,0xbc1666a76f3c0f193668a,0x100101111200,[.raw 2 0x37dd57f 10 0x1350131012b06013202]⟩,⟨2,0x927223811f3c679664dda,0x102101111000,[.raw 2 0x37dd57f 10 0x1330130012d06013202]⟩,⟨2,0x8c85fbd97a474b8ded1da,0x1001011200011,[.raw 2 0x1f75ff5 31 0x12e02000401c8386436643401c82f02ac2b0128012703261e1c1e1003db15]⟩,⟨2,0x376797d835c78ceef9a90,0x1101001211011,[.raw 2 0x177dd75 27 0xa38053705360530052f0a2e0a2d052b021a021906120f17013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5144.length) := [(0x7385f8b8cf1ceacd69c854,13,18),(0x205e9f08825cd36333aae8,13,29),(0xa9d29610bfc3db867fc3e4,13,33),(0x97c9e41d78f4833d480990,13,54),(0x362227abeec99fb5b6d2e4,14,29),(0xde3fba977cc9eadb660b16,14,55),(0x7412f8cbf7d437a83ec70,16,32),(0x22b69107bbc9c885e0dfb0,16,33),(0x2305b07f8ea7d15cbba118,17,46),(0x9f7aadc16b815c132e4eac,17,47),(0x2edb1b1acefec98f0139d0,18,24),(0x4af596bc26ce43354c8b6,18,38),(0x374f74df3e7f67bd4e9d42,19,43),(0x1f8ec1fb2951660000e394,20,32),(0x20c74f8242a7e4bd060040a,21,46),(0x69f7442b10edef35885f88,21,52),(0xab7bc26d8c8574c08e3fc0,21,54),(0x8a60c34a23d7910fea8220,22,24),(0x78cfcdd7b2caf1492b9c50,22,52),(0x1c6fbb29ff8b3a2490410c4,22,54),(0xab9fdacce850b9a85c4d2c,22,55),(0x3721894ea54f6ad1f6a4ec,23,29),(0x28a6a6f176f451479f178,23,40),(0x49eb6230ad5454eb40babe,23,52),(0x18d4ca3e1b6967c038b77c,24,25),(0x24326f2a9899763180d6d18,24,35),(0x8c4f64038f1704be6f13da,24,47),(0x103d6ebbdb5109f7fe0687a,25,48),(0xb64bf7fe5c83c549b871f2,25,52),(0x583016ba875ba2a952521e,26,46),(0x33e5a9176b6106b28b71d0,26,47),(0x44ae4a8752ba252645921a,26,55),(0x113e3c83f7bb9669dbbcb8,27,46),(0xc252d0b7ccf5d952dfe80,28,52),(0x1a052289820af818beddf4,29,29),(0x1bc40f97de2c12e58b9a4c,29,33),(0x16176e4613bad9c4b4504,29,38),(0x57a3bd51e3d7e117c3a320,29,49),(0x5b315fc07c2099b49e7568,30,52),(0x7a3a6e96101dfc6b4279d6,31,47),(0x4e9fc1d264ae485f5cb380,31,54),(0xa1bf41693fb99267e99860,32,34),(0x7cd67743500874dfe0a276,32,52),(0x1ab6e006043b03188f7cd70,33,36),(0x4b9589dda04d1ceda15da,33,40),(0x592397b7004b0514dc0458,33,54),(0x11ed030eaf02f79f14dc6a,36,38),(0xda07e97e0afc8cf9363e9,38,45),(0xb778536ca0a6f1b967560,38,46),(0x6e0f9a6a2f7f0a638592d,39,45),(0x1b6a2c5a42765910272e,39,46),(0x3f45093b6809a73127952,39,50),(0xcaedac9556c2486aee17b,39,53),(0x265ebdf8ab841a1c3833f2,40,48),(0x1ed5badf145d266566ba43,40,50),(0xe2119436eaccf52e52dc9,40,52),(0x1c13d1324afdaf6ca5ace3,40,53),(0x62f88d95356e96a7bfa62,41,43),(0x769afc165fda96f8ccaae,41,48),(0x347251867739a0e303abd4,41,50),(0x38954be723dbd0f0b5046,42,46),(0xcad3b21b6ba74532ef19,42,47),(0x480234976e516f861506c,42,50),(0x6d10e545deeb8ce59ba29f,52,52)]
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
theorem conclusion : AffineWireTree.Solves t5144 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5144

namespace W113Vega13.C00.N5145
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5145.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3461bcd0f1b04,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩,⟨2,0x43e316a285004,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x68ade33f2205c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013502]⟩,⟨2,0x2ffcac526e0d8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013502]⟩,⟨2,0xadac5c27aa5c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013702]⟩,⟨2,0x115a01a639074,0x1011011200011,[.raw 2 0x1d75ff5 29 0x5341432052f232e052d01280a241e230621041d02161e002319012b02]⟩,⟨2,0x1445264a6da88,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x2c5108e03a8e4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x31920ac0ef360,0x1010010201110,[.raw 2 0x1df7f57 12 0x136012f012e060133020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5145.length) := [(0x3e74b9714f6bd0,4,47),(0x2c5c079d196e0,12,18),(0x12fc0ca04a990,13,29),(0x2f71d54eedb24,13,46),(0x6027935f0455e,13,47),(0xafd8664f5e6a8,13,48),(0x76fde4e1c92e4,13,50),(0x9f982a7e5dabc,13,54),(0x9d1d036876cc,13,55),(0x80fc3a920970,14,43),(0x1b1951ebf1bdc,14,46),(0x86f5f5949beb8,15,36),(0xb161ecbcf976,15,47),(0x3844ee7ce75c6,15,50),(0x626bdb6fce428,15,54),(0x60f40fac0cd30,16,33),(0x6679f49cca384,16,50),(0x27500e8b23170,20,36),(0x6b7c5d829b740,20,54),(0x507723eb68b88,21,36),(0x4c6c68cee3658,21,54),(0x33ea6aefa18b0,22,52),(0x7cd1a75e7f900,22,54),(0x6327d760cc8e0,23,36),(0x303687baf7280,23,54),(0x5c8b8d6d7ee0,24,25),(0x49331ff362ba8,24,29),(0xeaee8511e5298,24,46),(0x29a6f63a8af38,24,47),(0xbee2065e5a6c6,24,50),(0x28b736fa64530,24,54),(0x7d3305819b2e8,25,29),(0x84105bf6f75d0,25,36),(0x410f4a613e2b4,25,45),(0x8e0d97bd4e390,25,46),(0xa148c0e07b8f0,25,47),(0x15c3e6b05528a8,25,52),(0x179d47b01794fc,25,54),(0xb0e8305d01848,26,46),(0x91b7f0d75c9e8,29,33),(0xa7e506217bcb4,29,49),(0x3e1d4abbe1008,30,50),(0xc1009c2bf657a,31,50),(0x6df4738ad95c,32,43),(0xb20a1c9727f2c,32,45),(0xbd0cf06755da8,32,46),(0x204e9c7fd908c,32,47),(0xc02abd3ba6c78,32,55),(0x16def877813d90,33,46),(0xa7be2276e8504,33,48),(0x269dfa2c303a00,33,54),(0x2adce39bc59c8,34,49),(0x436a2ad479dcc,35,43),(0xebafdc3421d4,36,38),(0x152256423d314,36,40),(0xd9952211dc8c,36,41),(0xf8ad1064165d8,36,52),(0xe21d35eb8c2e,38,45),(0x9c6e4f97392,38,54),(0xd4abb47942ba,38,55),(0xf8d2f785f80,39,45),(0x1e57239011412,39,50),(0x794f2c7c8fe,40,48),(0x94740912cbb1,40,50),(0x206acb91e7d86,40,55),(0x3f6d67d5fb6e,41,50),(0x22bbd4d651fac0,43,43),(0x3def38c053590,43,46),(0x159a660b27afad,43,47),(0x710b65f746bb6,45,47),(0x17a11ece486fc0,46,46),(0x5a963a0033cc2,46,47),(0x9f895c5e37f21,46,50),(0x1c2ec69e035b79,47,52),(0x905fbd22ffaf3,47,54),(0x3cbc17f84cc8f,47,55),(0x1cacaa2a5429c6,48,48),(0xa4356dc59645d,50,51),(0x6bc6c567baeeb,50,52),(0x6627e17d64108,52,52),(0x40d87a607d1358,52,54),(0x20b8585ef74c4a,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5145 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5145

namespace W113Vega13.C00.N5148
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5148
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5148.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2a910d4868c72,0x1210010001111,[.raw 2 0x1df7f55 6 0x13702013302]⟩,⟨2,0xe1a2d79a231ca,0x2110010001111,[.raw 2 0x35f7f55 6 0x13702013602]⟩,⟨2,0xfd8aec1d643cc,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370136012c06]⟩,⟨2,0x341c72b69243c,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370136012b06012c02]⟩,⟨2,0xda043364236e,0x1110010001211,[.raw 2 0x15f7f75 14 0x137020138013601350131012b0a]⟩,⟨2,0x2dd2209783e30,0x1011011200011,[.raw 2 0x1d75ff5 31 0x5380f32052f142e0f2d012814241e23041d0419021602151400231b012b02]⟩,⟨2,0x11db14f7f2c18,0x1002010111001,[.raw 2 0x1ff757d 10 0x1300201330132012d06]⟩,⟨2,0x95942a0136e4c,0x1010200110,[.raw 2 0x3f77fd7 33 0x138012e012b0637373236142f0f2d032850246e231021081d02150a1214005f19]⟩,⟨2,0x21d6c9448c66,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5148.length) := [(0x3c32252e370674,3,13),(0xa9b55f63de1f8,3,33),(0xe99638b3fa4c6,3,38),(0xc62c8b08eab6c,13,29),(0x867b270f4c918,13,34),(0x5b46f32fb5a44,13,55),(0x8f5a532d88c10,13,56),(0x58c0ea4b8e144,14,45),(0xc89237d017da0,14,55),(0x4bbed3b08889a,15,47),(0x2514d144513e8,15,48),(0xe81c8ea673e44,15,55),(0x951f2522270,16,43),(0x1c76c3455a20bc,16,56),(0x91a5b72de166,17,45),(0xd952ab02956c6,18,54),(0x522008672e0b8,19,45),(0x91b46bb2907cc,20,36),(0x10d1d44b1f22c6,20,56),(0x172271ea80a594,21,36),(0x88b0bbd3983a,21,52),(0x1c83c3cd3e30d8,22,43),(0x3e8bf37988bbc,22,52),(0x14d39a341f8db0,23,36),(0x20588cdf564cc,24,29),(0xdea27c4faa8c8,24,34),(0x3c2097087ec060,24,36),(0x2e229cb328faf0,24,46),(0x8fa0c871881ca,24,47),(0x5db7d3b4ce3f4,24,48),(0x10da734860f530,24,56),(0x571b629c6259c,25,29),(0x14294f9ea8c002,25,46),(0xf66a71c1d10ee,25,47),(0x13a30e36ab40f0,25,52),(0x1dd6d0f41a08b0,26,46),(0x19bb9bf8c649e,26,48),(0xb6df93c691f78,27,45),(0x44ce69d5ad540,29,31),(0x1446eea85e4e28,29,33),(0x1835dc9b8f9074,29,36),(0x21f6f590ec8274,29,43),(0x5a68f0d609d5a,29,46),(0x104337eb038786,29,48),(0x4290daf0c3dc2,29,49),(0x1c9e6664735872,29,56),(0x13f03c9678254,30,45),(0xcf9bf3f78fe10,31,47),(0x21d2f91e4db654,32,45),(0x14bf0dcfe7dfb4,32,48),(0x13b01fd86a51ce,32,52),(0x2d4dc61be4c2ce,33,46),(0x2c314998d65508,33,48),(0x28d1c62be9e22e,33,52),(0x1c4a0f675035f2,33,55),(0x67784a19781124,34,43),(0x3161232ba15ee2,35,52),(0x1c1dd04f93d08,36,38),(0x1923469f61784,36,41),(0x152aacd72f98e,36,42),(0x7e4a946bb2264,36,54),(0x13d5c80374ea6,38,45),(0x48cba88b29084,40,48),(0x1816243de5bc,40,49),(0xec3b637d9acf,40,52),(0x3febcdcccfe02,40,56),(0x67f5a13d9762,42,45),(0x37eec018705612,43,43),(0xecb989a81b327,43,45),(0xad613035b4bcb,43,46),(0x246379938ed773,43,47),(0x15d0e48b875ae5,43,53),(0x5a867f2a6c24d,46,47),(0xe208ff722d70f,46,54),(0x4e46417e2fc520,46,56),(0x1aa4773a69b5a2,47,48),(0xd132ed61f8149,47,49),(0xfc2f3bc43bb6,47,52),(0x7adc9271d5042,47,55),(0x79356c296d3d2,48,56),(0x158215502d66d8,53,54),(0xea9c4d4bb3013,55,55),(0x2165f29a789849,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5148 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5148

namespace W113Vega13.C00.N5151
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5151.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x52cd626573648a,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1350132012b06012c02]⟩,⟨2,0x67e597cce95ace,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380132012c06]⟩,⟨2,0xff0a9403bb9a0,0x1002100110100,[.raw 2 0x1fdf5df 14 0x1360132012b060130012d012c06]⟩,⟨2,0x456304082e5fb8,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b02193a05360a341e32052f282e0a2d022828231221021d04153719]⟩,⟨2,0x42ffb07c2bc416,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380132012b06012c02]⟩,⟨2,0x427a236d1eebe2,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013502]⟩,⟨2,0x491aeee0ec9ec,0x110012001111,[.raw 2 0x35f7f55 10 0x1310130012d06013602]⟩,⟨2,0xc0d6eba33e76f4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404012c02]⟩,⟨2,0x7c09ef21b6a8f0,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x1360132012b0601310130012d06]⟩,⟨2,0x60c9ebdd31d902,0x110201001110,[.raw 2 0x35fdf57 23 0x12d02053a053605340f30052b1424041d0218040e0f13]⟩,⟨2,0x34d982e984bf32,0x110101001210,[.raw 2 0x35ddf77 14 0x12d020136013201310130012b0a]⟩,⟨2,0x72a606567968aa,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013a020404]⟩,⟨2,0x194193d88be120,0x1011011000211,[.raw 2 0x1d75ff5 8 0x132020604012b02]⟩,⟨2,0x3b60c4d0717fbe,0x2110010001111,[.raw 2 0x35f7f55 6 0x13702013602]⟩,⟨2,0x37a86c199c8976,0x1210010001111,[.raw 2 0x1df7f55 6 0x13702013302]⟩,⟨2,0x17a07179ca1fb4,0x1011011200011,[.raw 2 0x1d75ff5 29 0x193a05360a341e32052f282e0a2d022828231221021d04153719012b02]⟩,⟨2,0x1e23cdc4ccd864,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13902012c022404]⟩,⟨2,0x8256ed10dccab6,0x1001010110021,[.raw 2 0x1f775fd 8 0x13a020404012d02]⟩,⟨2,0x235e398262817c,0x1001010110201,[.raw 2 0x1f775fd 14 0x136013201310130012b0a012d02]⟩,⟨2,0x336c03e4de077a,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩,⟨2,0xea6f387290004,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201380132012b06]⟩,⟨2,0xc0e05c19efdcc6,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1380132012c06012b02]⟩,⟨2,0x477c9f236c11bc,0x1012010000111,[.raw 2 0x1df7fd5 10 0x132020135012c012b06]⟩,⟨2,0x176d5626b613e2,0x1011211000011,[.raw 2 0x1d75ff5 12 0x1350132012c022408012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5151.length) := [(0x9cace61ab3a34,3,41),(0x91886f5a948a6ec,4,47),(0x6e4b3329479ea8,13,13),(0x3c20f2d36ff9f00,13,35),(0x1759d73d094b0bc,14,50),(0x20df97ff04702e2,14,58),(0x9aa41f6bf04d0c,15,47),(0x78b26a863cdd50,16,33),(0xd543330c91936e,17,58),(0x2f6bc163422bb0,18,24),(0xd90733f30c94d4,18,54),(0x8eb413228e5f4e,19,43),(0xa8b6b7f7cce692,20,48),(0xc045929aaa56d0,20,52),(0x162fedf47e8eb2e,21,45),(0x3273cab7651314,22,45),(0x16a9de132d1e12a,22,52),(0x1630b91ac57110,23,29),(0x25f22c86ad802,23,52),(0xabf75d16897d4,24,28),(0x28f46f354b3644,24,29),(0x2a3220f888f110a,24,50),(0x5d636de09bb0d6,24,53),(0xbdf33edc7f1a44,24,58),(0x1eba0ce6566a494,25,29),(0x46b15e8e2a068ce,25,47),(0xa3fd9ff79a1e2c,25,52),(0x4a54a94106491a8,25,58),(0x89367f52e7ec76,26,45),(0x1b072370cf787d2,26,47),(0x87c20b29479c70,26,56),(0x45a6ccfe2e26328,26,58),(0x38c6fe8de25438,27,58),(0x156cf588388b64,28,52),(0x543a6d7ddd339c,29,29),(0x3545e9e2300978,29,32),(0x6d39f2a2c30c60,29,33),(0x121738d63183fea,29,43),(0x795d50c8feecc4,29,48),(0x82eaa20b9fda60,30,52),(0x17629956a849964,32,46),(0xc1a64b8c4a45f8,32,58),(0x36d52b36f4829e,33,40),(0x32e04497613cd66,33,45),(0x116e8748ab9ed04,33,47),(0x27084d8657da2c8,33,52),(0xc6da1f56e86e6e,33,55),(0x1aa8e600fa49a26,33,58),(0x5352bf7fd0a0f1,38,45),(0x32c28d5cb2e527,38,48),(0x6fa4103799d201,38,58),(0xd9b287f38f4c8,39,50),(0x52f325155eaab4,40,48),(0x1c346bd3f0f26e,40,50),(0x33a454d411f043,40,52),(0x4f3e39a7c2c72,40,57),(0x2e8d645c999991,41,48),(0x1161af7e5ae2ea,41,52),(0x37609c9ec1eb23,42,45),(0x5cc7062ec86222f,43,43),(0x8a30462d1e763c1,43,47),(0x432ca05ccdb4ed,47,47),(0x68d6794a1cdb442,49,58),(0x2c04c9fd46f77ea,50,55),(0x53ba1dee25a020,51,54),(0x3cbad9043e228e5,52,52),(0x2e0282e2c7b516e,55,55),(0x2cbe9d833bed35e,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5151 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5151

namespace W113Vega13.C00.N5152
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5152.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1979c8ec59d7119c0,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380132012b06012c02]⟩,⟨2,0xafe8a5e385160d176,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380132012c06]⟩,⟨2,0x6d5791fe2197dd26c,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩,⟨2,0x19225603653cb86f2,0x110101011201,[.raw 2 0x35ddd7d 12 0x13a0200040132012e012b06]⟩,⟨2,0x3556be9f890fe131a,0x110102001110,[.raw 2 0x35dff57 10 0x12d0201360131013006]⟩,⟨2,0xe64ae2af016973ee,0x110201001110,[.raw 2 0x35fdf57 12 0x12d02013301320130022408]⟩,⟨2,0x1f591e7966f17b3e2,0x1001010110201,[.raw 2 0x1f775fd 14 0x136013201310130012b0a012d02]⟩,⟨2,0x5eca852d40e432ea,0x1001012110001,[.raw 2 0x1f775fd 10 0x1360131013006012d02]⟩,⟨2,0xfd609fff2a3a353e0,0x1001010100210,[.raw 2 0x1f777f7 12 0x132012e012b06013a020004]⟩,⟨2,0x86c5c75cdfceb7a04,0x2110010001111,[.raw 2 0x35f7f55 6 0x13702013602]⟩,⟨2,0x2686a6c6067e64a2,0x1210010001111,[.raw 2 0x1df7f55 6 0x13702013302]⟩,⟨2,0x1cb8934e8f40c6fee,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404012c02]⟩,⟨2,0x251f5b6cdbb4be362,0x110210000111,[.raw 2 0x35f7fd5 12 0x132012c012b022408013502]⟩,⟨2,0x26fe72b23b1a4d094,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013502]⟩,⟨2,0x1ffacee3a2e84b968,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013102]⟩,⟨2,0x1d078b1c8e63ffa80,0x111021000011,[.raw 2 0x357dff5 8 0x12c020139022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5152.length) := [(0xea147f5d97e78dda,0,40),(0x9604e0fb8941ec1f6,3,38),(0xd065560c4e3ce899c,13,29),(0x18c283693368aad828,13,36),(0xa14d2a18caa14ee6,13,45),(0x553462fda0dcb14c4,13,48),(0xaac7ff7393a0c3b8,13,50),(0x105d27d91fe55bc520,14,46),(0x19a0c8fcfd93c23dd0,14,55),(0x2394915cd869e2d2f8,15,48),(0x41248b35ec1b5c372,15,52),(0xc78218de91c7c9a28,16,43),(0x206503df9a523b7a7c,16,50),(0xabb0c2049ef03b954,16,58),(0x2bf2b05044729a1ca,17,45),(0x3a256124de5332188,18,46),(0x15ac1daaf825a2b80c,18,54),(0x5506012dc3c345d6,18,56),(0x3d285462eb97468c6,20,48),(0x7120bc03a39500b6a,21,52),(0x233d778bcd47cc72fc,23,36),(0x91847ecfbc72386e2,23,46),(0xe055f0b1bc4791a1e,23,48),(0x155b15a905437e30ca,23,52),(0x6d6c9becea4db7620,24,29),(0x2646661e8b14453db0,24,34),(0x25ad6014263b11d5e8,24,46),(0xb0583dcd5614759e4,24,50),(0xa721672db7a2a53c,25,29),(0xad6e14beea9c84f6e,25,45),(0x200a75bfdf8de92b0,25,47),(0x81f201e24012cd276,25,52),(0x70bec0c736d3470f0,26,29),(0x7b80a646d62e3b07c,26,48),(0x42824c16e5f17c2a,26,52),(0x802e41ad867622e50,29,31),(0x8478c58513941183c,29,33),(0x2269f403ee11332b0,29,43),(0x221d9bed2fa06235c,29,49),(0x2d86dd2445d8c8c48,29,57),(0xa0d0273061b016a6e,30,45),(0x9eeb32c5856e168d4,31,55),(0x18477495ee63c655a,32,47),(0xb5fbd06ffc3da3a26,32,52),(0x3af4b85eca6fea1a2,32,56),(0x1e72b448e011704f20,33,36),(0x4e1321d22ef5097d0,33,47),(0x1200a7cc7dac8a31c0,33,48),(0x287f461eac40661216,33,52),(0x24f43e494a186f50e2,33,55),(0x26ff0727b9414dc4f8,33,56),(0x14ca0df1dcac85f9a0,34,58),(0x3249928ae0e12bdc6,35,40),(0x2a04dea9a6f5506e2,36,38),(0x2ead67a6e2ab74ad06,36,58),(0x2ab344c901109dc7a,38,45),(0x297a8963112daa497,39,43),(0x60e652f840149e11,39,45),(0x3c738298390d1002d,39,50),(0x247b892d96c03238,40,43),(0xa08a49b916bf9a0d,40,48),(0x7791ea5e9e9bfe62,40,50),(0x10118987f68b2b638,40,55),(0x98bded17a577a575,41,48),(0x123ffe7b814c88b,41,50),(0xf2e4264c04fe6bb0,42,52),(0x156f0bad4a366cccf9,43,43),(0x29dc05fc0375cbae50,43,47),(0x19dfb54ed2658c3a5e,46,50),(0x1df27060086a0255a0,46,53),(0x282686225225670615,46,58),(0x132689f2f4f6a3331e,47,48),(0x15c8b81d518131abc9,47,56),(0x3dac84e9036b0b079,49,52),(0x17b4060886c7e04200,52,52),(0x169100fb27976fa0ba,55,58)]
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
theorem conclusion : AffineWireTree.Solves t5152 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5152

namespace W113Vega13.C00.N5153
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5153
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5153.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0xecbf59e1922db2f2f182c,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201350132012b06]⟩,⟨2,0x1dbc5402d3de822cd57c12,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1350132012b06012c02]⟩,⟨2,0x1b53694afeaa83d7629874,0x1001010100120,[.raw 2 0x1f777df 16 0x132012e012b0601390130012d020408]⟩,⟨2,0x3b2868545d77060cde8c6,0x1001010101120,[.raw 2 0x1f7775f 16 0x1320130012e012d012b0a0139020404]⟩,⟨2,0x205e332704e197ed650e98,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380132012c06]⟩,⟨2,0xfc9b3294bcf02baea3e12,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1380132012c06012b02]⟩,⟨2,0x939e4f5dfdb660e756d70,0x110011000211,[.raw 2 0x35f5ff5 10 0x1310201350132012b06]⟩,⟨2,0x6a2f8f55caa08e81ff8f8,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b0246390534052f322e032802210c20021d1a1920161c150a140e0d01b91b]⟩,⟨2,0x36df9129cff45fb0d125e,0x1011011200011,[.raw 2 0x1d75ff5 32 0x46390534052f322e032802210c20021d1a1920161c150a140e0d01b91b012b02]⟩,⟨2,0xd1ec91af9853b76fd6110,0x1001010200110,[.raw 2 0x1f77fd7 25 0x132012e012b0623390a30192b02280a210e200a190a163c11]⟩,⟨2,0x116bf8bccf11873d212014,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x8aa19801b1671ba4e4d1a,0x110101200110,[.raw 2 0x35ddfd7 30 0x37391e321931192f502e192d692b012a1620141d14150a10018219013002]⟩,⟨2,0x1553c01e731d88b418db60,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013502]⟩,⟨2,0xf59a48cdaf8e86a80e31c,0x110100211100,[.raw 2 0x35dfd5f 12 0x12f012c012b06012e020004]⟩,⟨2,0x18861b8fa76cf98d2c990a,0x110101010021,[.raw 2 0x35dddfd 16 0x13902040401320130012e012d012b0a]⟩,⟨2,0x83dc66b1f4f51075da2bc,0x1001010211001,[.raw 2 0x1f77d7d 30 0x1300237391e321931192f502e192d692b012a1620141d14150a10018219]⟩,⟨2,0x136e3540e1b01f868b6724,0x1001010110021,[.raw 2 0x1f775fd 16 0x13901320130012e012b02040c012d02]⟩,⟨2,0x64882abcbf35eaa33d84a,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x8adf64af2a68e6f07015a,0x1001012110001,[.raw 2 0x1f775fd 10 0x1360131013006012d02]⟩,⟨2,0xd8eb7ae0afb4fc45af5c,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1360201310130012d06]⟩,⟨2,0x250fd2d7d1bae926b7108,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013102]⟩,⟨2,0x1c90b039c4ef14b78b114c,0x100200111100,[.raw 2 0x37ff55f 25 0x12b021939053505341432052e0a2d041808170214060d1e15]⟩,⟨2,0x1900eb1b6c9e17355dfb2,0x1001011200011,[.raw 2 0x1f75ff5 12 0x12e020004012f012c012b06]⟩,⟨2,0x155d8754435e6b96e508e8,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x10ba41854abe567f6e2268,0x110201001011,[.raw 2 0x35fdf75 33 0x1390130012d060f361e340f321e2b0a240221021d06191a1806130a0e080d4619]⟩,⟨2,0x113f4210e1c377c5c3dd6,0x1001010200011,[.raw 2 0x1f77ff5 30 0x13901320130012e012b0a012a012901280127012614214620141a01af11]⟩,⟨2,0x8366b03b5e60543a6301a,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012b020604]⟩,⟨2,0x3e75cca460eb967404bb0,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13202013802]⟩,⟨2,0x3661d34b28c5597fecd2e,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1320201330130012d06]⟩,⟨2,0x8bf948d113cae5de3c5e,0x110100201110,[.raw 2 0x35dff57 12 0x12d02220401360131013006]⟩,⟨2,0x5ecb3c8b0c24612c8b9f2,0x2100101111000,[.raw 2 0x37dd57f 6 0x13802013202]⟩,⟨2,0x18f18c1937f5b5ba43790,0x101011200011,[.raw 2 0x3775ff5 12 0x12e012c012b020008012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5153.length) := [(0x68be965eaf03b61517f80,13,13),(0x5259edfbaa23cb839c60,13,19),(0x31eea093403cbfdcbe5808,13,29),(0x7365f056b4a6444f53cc8,13,31),(0x169aa296e83136e611b5e,13,39),(0x4e4cfe18f88cc7cba0066,13,40),(0x1043a8e8fa51f1f80fe04,13,41),(0x123fbb75e55c34da97e9fa,13,57),(0x84263de3017c5c30f0a70,14,14),(0x8dc06618ba27bf5911bbe8,14,55),(0x1ca341952c58860b7efc0,15,24),(0xf71d16f629406f9f52a40,16,24),(0x104d8315f9e7ea88ecffcc,16,32),(0xca235d7ee14fe515ce4c8,16,33),(0x61a3e45e7ab34c4baec,16,49),(0x1ebd836d7c8eb09efe6c36,17,56),(0x413e755585d390a0af2bfa,18,54),(0x46a967461f180612288d8,19,46),(0x807dad5a991ab34e9e0c1c,21,46),(0x29d4d2bf0f477292f61a12,21,52),(0xee8272bb71a4d1c01a34,22,24),(0x4127fd46d181525d27614,22,26),(0x22543953ca7d4c22f7fa9e,22,49),(0x93a89513a0d31b95b5b2,24,39),(0x4699e732332f6d006c1d2,24,40),(0x157949a92299f59b1a46e4,25,29),(0x9236b723564bef3cc286e,25,46),(0x191e508ffa8c901b8fd1c2,26,46),(0x89d97e719b8e1389095370,26,47),(0x438b6b267eb8b49b781684,26,55),(0xa5293a510ef69b340844c,28,52),(0x1b781d0f88739978a3156,29,40),(0x3a02ea4528f4b594f55540,29,46),(0x31bfac1224026f056b68a,30,47),(0x161c76c9505d5663addd18,31,47),(0x44ed58943c34e1e7d16ab0,31,50),(0x1870bce824f972700e1e9a,32,47),(0x578e0f5279b7e0bde83bc,33,40),(0xfaa0c350c53d046efd686,33,55),(0xc5b7b76296b9b3da4a698,33,56),(0x1650d8c16e7096f02dc66c6,33,57),(0xdb2e4c3464a91b4cc2d94,38,43),(0x7f6fec9ac05754dc79bca,38,45),(0x2f2e5fecf1be5f5041d66,38,47),(0x576a003dd09b017e14943,38,52),(0xd8f30c4ff01bf5fc26c83,38,53),(0x6014d249d5c93d9524de4,38,55),(0x1788b4250341dc8282f16e,38,57),(0x70d0f0b5d1b7b67851e5a,39,45),(0xecf2bcdbfd6228860604,39,46),(0x3eadcd3f037d00c821f8d,39,50),(0x13298d1396e8f9f2e31e73,40,48),(0x28ef7803317303e34d25,40,49),(0xa83c473c69e8ccd935ca8,40,50),(0x931f4157232111836d37f,40,52),(0x1d971f869f3ea06e20c05,41,48),(0xd350904b95e36d3db9b3,42,50),(0x304b7df5e900b8170fc87,42,52),(0x8139eba7cbf39f75b63faf,52,52)]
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
theorem conclusion : AffineWireTree.Solves t5153 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5153

namespace W113Vega13.C00.N5155
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5155.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x608a8786db7925938a,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201350132013106]⟩,⟨2,0x32cd6e579bb9c087e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2537cb4fe42436b28,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b0219380534053205310a2f282e052d01281e240816041528003219]⟩,⟨2,0x8352f283f6390c64e8,0x1001010100120,[.raw 2 0x1f777df 16 0x132012e012b0601380130012d022408]⟩,⟨2,0x5ec582404f56da6a5a,0x1001010101120,[.raw 2 0x1f7775f 16 0x1320130012e012d012b0a0138022404]⟩,⟨2,0x57eeaefd8bd92df6fc,0x100200111100,[.raw 2 0x37ff55f 12 0x12b0201350132012c022408]⟩,⟨2,0x1587369d070eaa610a,0x1201110000,[.raw 2 0x3f7d5ff 14 0x1370201320130012d0224020b0a]⟩,⟨2,0x146d8f87ccd8465f5c,0x1101210000,[.raw 2 0x3f5ddff 14 0x1370201310130012d0222020c0a]⟩,⟨2,0xc094875ce210429fc,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1360201310130012d06]⟩,⟨2,0x7d738b8067f9bb74ae,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013102]⟩,⟨2,0x302ab10c573295a248,0x1102111000,[.raw 2 0x3f5f57f 12 0x1370130012d060131020c04]⟩,⟨2,0x3ca5889bf1809347b0,0x1011011200011,[.raw 2 0x1d75ff5 29 0x19380534053205310a2f282e052d01281e240816041528003219012b02]⟩,⟨2,0x192fe5443c67f4db12,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x897a023cb4f18f3656,0x1001010110021,[.raw 2 0x1f775fd 16 0x13801320130012e012b02240c012d02]⟩,⟨2,0x96dd972b8fe8642d0,0x1001012110001,[.raw 2 0x1f775fd 10 0x1360131013006012d02]⟩,⟨2,0x762a6cb3b58b5970ae,0x20110101100,[.raw 2 0x3fd775f 12 0x1340130012d060138020c04]⟩,⟨2,0xcefc644fde9d5d838,0x10110200100,[.raw 2 0x3dd7fdf 18 0x1340201380130012e012d012b020c02000e]⟩,⟨2,0x4e189e5d228aeaf95a,0x1020110101100,[.raw 2 0x1fd775f 12 0x1340130012d020c08013802]⟩,⟨2,0x4009e96190b3a9ba8a,0x110101200110,[.raw 2 0x35ddfd7 25 0x53814340531052f052e192d052b14230813020e1e15013002]⟩,⟨2,0xf40b0043185628452,0x112101000110,[.raw 2 0x35ddfd7 10 0x1330132012d06013002]⟩,⟨2,0x338549fabb7fa1cc3c,0x110101010021,[.raw 2 0x35dddfd 16 0x13802240401320130012e012d012b0a]⟩,⟨2,0x1879cac3c5bc5708f0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xf35fa9138c6a3a786,0x1110010201111,[.raw 2 0x15f7f55 14 0x1310130012d0222020c0a013702]⟩,⟨2,0x446ea349ee419232d2,0x110210001111,[.raw 2 0x35f7f55 16 0x1320130012d012c012b02240c013602]⟩,⟨2,0x1c3d0d74630bdb2f66,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201350132012b06]⟩,⟨2,0x1660a9fac4366b2426,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x73c66cf5ab2232034,0x110100201110,[.raw 2 0x35dff57 12 0x12d02220401360131013006]⟩,⟨2,0x6475b176a82832d28,0x1011211000011,[.raw 2 0x1d75ff5 12 0x1350132012c022408012b02]⟩,⟨2,0x16d315192a2b7973c0,0x1101001211011,[.raw 2 0x177dd75 18 0x1380130012e012d012b020c02000e013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5155.length) := [(0x5bd2746048eae673e6,3,40),(0xa9e5ee3507bab4bb88,12,17),(0xeb5fa4348c4ca112b8,12,24),(0x257a8b092d7c1fa9d8,13,18),(0xc39e6bc8331b7d555c,13,29),(0x18ee0b61c300323e3dc,13,50),(0x1ea033a1bbf2a4b9d2,15,50),(0x20e10f9840dc44bf3a,16,43),(0xa6e11f7a5e4964d22c,16,47),(0x763a3145fe115ff6b8,16,48),(0x3ff2e09d630ef572fc,16,49),(0x480c63b84e58069084,16,50),(0xa8e367e9960f5d5b78,17,36),(0x2a25417eba6deba4e2,17,46),(0x45dc1c5dee118ca2f8,18,24),(0xd819eafee8b9bcfd26,18,46),(0xf7f10146cb56f3cfe8,18,47),(0x12da840ea1b160ca372,18,50),(0x95c0458ff0f6af8012,19,43),(0x6bdc5e3de9bd41c1da,21,46),(0x15f715dbdd29ce19e,21,52),(0x2953521f8635486b430,22,46),(0xb4a90519f284317e20,22,47),(0x8532b1eeb96e5615c8,22,48),(0x369405374d095cc62a,22,49),(0x1b1a5cbe0a1975f0e18,22,52),(0x956071497131dc7bcc,23,36),(0x2af6d7427fd6f5d2a50,24,34),(0x8a9bc59ddc7ad13ea00,24,35),(0x1be78d04445fab9863c,24,36),(0x7ad728c6b56f230102,25,50),(0x519da8f877319f2304,25,52),(0x116a2be4db24b5e0a6,26,47),(0x175e4a00673c83fda66,26,48),(0x4ef3ad49b0de1fd696,26,50),(0x13a9214bd4df18e9430,29,49),(0x7688aa9afff0a87228,29,55),(0xe03dc14a45677864b0,31,45),(0x91ebf4963b6c0967c,31,47),(0x6f015736725c543360,31,48),(0x18235be5278dd158bd0,31,50),(0x33dfc447c56256d0b7c,33,36),(0x390b26253a10d4552,33,40),(0x4b38618eff1470042c,33,48),(0x17c52888056084e2b04,33,50),(0x1c611a5e5ece537703a,34,49),(0x2a5f3b801352e7337c4,35,46),(0x2fd3ccdb6229d8eea6,36,38),(0x128b601236987e9a7e,38,45),(0x16b4262b8b996908c8,39,46),(0x271b8c6a43c808e555,40,48),(0x3684851f22ecb316f,40,50),(0x2346da47dee0b3d12a,40,55),(0x4764fe9e280a819cc,41,43),(0x50f06a4c96e553161,41,48),(0x1002e3825410d50230,41,50),(0x3943d64f269105e85,42,46),(0xf11a3626f573719a0,42,50),(0x4a5f28ced7e2c39672a,44,49),(0x1f04f724372039d817e,45,45),(0x2b6974a4242e233bec5,52,52),(0x9fc0b974cd61eade82,54,54),(0x32b7db9c03116e502eb,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5155 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5155

namespace W113Vega13.C00.N5156
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5156
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5156.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x2394f599b089382834,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201350132013106]⟩,⟨2,0x3b4ea34864429e3712,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x386226ffd408057f48,0x1000120101100,[.raw 2 0x1fdf75f 23 0x13802053705340530052d0a2c052b0221021a060d0f13]⟩,⟨2,0x49d519cb9224960676,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x2813e6ae42d8a2a934,0x100200111100,[.raw 2 0x37ff55f 12 0x12b0201350132012c022408]⟩,⟨2,0x1208728b6f1d95fcfc,0x110201001110,[.raw 2 0x35fdf57 23 0x12d020a38053405320530052b041d02190212020d0a13]⟩,⟨2,0x1dc2a1e87b3e3f8718,0x110102001110,[.raw 2 0x35dff57 10 0x12d0201360131013006]⟩,⟨2,0x3b9fe236342445f0c,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1350132012b06012c02]⟩,⟨2,0x3a2b3158a0a595f8e,0x110101200110,[.raw 2 0x35ddfd7 25 0xf340531052f052e142d052b1423021d0613020e1915013002]⟩,⟨2,0x6321114ca0bd903ee2,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13802012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x19b1395888a8d3b04c,0x1001010211001,[.raw 2 0x1f77d7d 25 0x130020f340531052f052e142d052b1423021d0613020e1915]⟩,⟨2,0x28e3f4601f7176a68,0x1001010110201,[.raw 2 0x1f775fd 14 0x136013201310130012b0a012d02]⟩,⟨2,0x16efa8c7263a6bad94,0x1001012110001,[.raw 2 0x1f775fd 10 0x1360131013006012d02]⟩,⟨2,0x1a17d78b19e27c82aa,0x1110010200111,[.raw 2 0x15f7fd5 14 0x1310222020c0601370130012d06]⟩,⟨2,0x28e2e9d93f89f82e22,0x1101210000,[.raw 2 0x3f5ddff 14 0x1370201310130012d0222020c0a]⟩,⟨2,0x2d50a526712872598,0x2101111000,[.raw 2 0x3fdd57f 12 0x1370130012d060132020b04]⟩,⟨2,0xc14012d8c8ff62206,0x1201110000,[.raw 2 0x3f7d5ff 14 0x1370201320130012d0224020b0a]⟩,⟨2,0x16af829f84addae362,0x1201111000,[.raw 2 0x3f7d57f 14 0x1370130012d0601320224020b06]⟩,⟨2,0x7c32cac5faee3e4ba,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013102]⟩,⟨2,0x15b63706f25744c742,0x112101000110,[.raw 2 0x35ddfd7 10 0x1330132012d06013002]⟩,⟨2,0x86b78a2943aca7240,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013502]⟩,⟨2,0x1b6f0eb5e6f996e760,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1320201330130012d06]⟩,⟨2,0x146f4db8ad9e00ebc,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xc24910db5ca681c38,0x102101111000,[.raw 2 0x37dd57f 10 0x1330130012d06013202]⟩,⟨2,0x63af0dacab5f5f404,0x1011211000011,[.raw 2 0x1d75ff5 12 0x1350132012c022408012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5156.length) := [(0x1ef597b806b7265b90,3,38),(0x49966779cc00ca129c,13,14),(0x1d8d45293b452358644,13,35),(0x141592473a663f5e3c,13,48),(0x45d6fb8e0c194008,15,35),(0x64801d4d257c31101c,16,33),(0x9cc26ad1bf2aed9ac4,16,43),(0x242d3eec7f0fa7e986,16,47),(0xa99c94c4c679bc284,16,50),(0x6a8907065c10c85aa6,17,43),(0x1e9e2bbfb33f0b588,18,24),(0x13420dd3aa453e1aac,18,33),(0x27273cd59674f5dcb2,18,52),(0x5e48658ee3591e45f6,18,55),(0xb0017011b22cf5ebc,19,52),(0x284555de2bdea1da,19,55),(0x1a757559b44f3ccd2c8,20,35),(0x1b89e672a212e3091a,20,43),(0x8fbb2356d9d79b0c0,21,45),(0x4204162a2654418ea0,22,26),(0x12bf1febd1a325d5cc,22,29),(0x5ad388b6e41fa7c2a4,22,33),(0x52189e1178d3fd27ba,22,43),(0x71af997b54d84aeb98,22,52),(0x7ec94d443673729696,23,56),(0x21d0304b6a6acc553ac,24,35),(0x13ce7d9276c4a0c0,25,40),(0x3386a1ac0f580c8ef0,25,45),(0x30a1542a70b3cc1392,25,46),(0x30459b0e199b735c5c,25,47),(0x1f0cc9494f0c77eee6,25,56),(0x44944ba0b3acb643cc,26,35),(0x544fa5276571558844,26,47),(0x11e26262c236a92660,28,33),(0x38b17b65514fcb6ec8,28,43),(0x445e05097edbe7f8aa,28,55),(0x2e1a6513e7e124e1fc,29,32),(0x9a885bc2d577ed7220,29,33),(0x1fef352c7bdea65e08,29,43),(0x8188bb925539a7472,29,49),(0x31fdd0a4968d76217c,29,50),(0x10c2eecddb0d3b15898,29,55),(0x4b547bc215849dc638,30,45),(0x1011a8508b9522603d0,32,36),(0x535a4f1c821ab1606,32,46),(0xddccc839b753faa890,33,34),(0x10c9fecacfbf8ebec,33,40),(0x1772331781754bfe40,33,44),(0x3590e5949f0c3751a4,35,41),(0x195401cd5d1a3f017c,38,45),(0x3890d3dcad1e36cbe,38,46),(0x67e414753c80caba3,39,43),(0x1ee20e89c1c4ba7679,39,50),(0xdf1393bbc6b1b9054,39,55),(0x116cdc592623770e33,40,48),(0xd4a446e9641a79f23,40,50),(0x373b7f1b39847b96a,40,56),(0x15f51d91acd573959a,41,48),(0x7ba811714f4fc01b5,42,43),(0x110ea5a81c2b57da66,42,45),(0x1b600ab0a9d9bede06,42,50),(0x246fe45dc8f0a71d6,42,55),(0x1db71179a98ef3ee99,47,47),(0x139e9473242f8ed1d5d,52,52),(0xc2f2a585b1076c96db,54,56),(0x143c513efe61ee26e1f,55,55),(0x581d07317d657f5cd9,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5156 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5156

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve5156 : AffineWireTree.Solves t5156 goal := N5156.conclusion
theorem solve5155 : AffineWireTree.Solves t5155 goal := N5155.conclusion
theorem solve5154 : AffineWireTree.Solves t5154 goal := AffineWireTree.combine t5154 l5154 goal solve5155 solve5156
theorem solve5153 : AffineWireTree.Solves t5153 goal := N5153.conclusion
theorem solve5152 : AffineWireTree.Solves t5152 goal := N5152.conclusion
theorem solve5151 : AffineWireTree.Solves t5151 goal := N5151.conclusion
theorem solve5150 : AffineWireTree.Solves t5150 goal := AffineWireTree.combine t5150 l5150 goal solve5151 solve5152
theorem solve5149 : AffineWireTree.Solves t5149 goal := AffineWireTree.combine t5149 l5149 goal solve5150 solve5153
theorem solve5148 : AffineWireTree.Solves t5148 goal := N5148.conclusion
theorem solve5147 : AffineWireTree.Solves t5147 goal := AffineWireTree.combine t5147 l5147 goal solve5148 solve5149
theorem solve5146 : AffineWireTree.Solves t5146 goal := AffineWireTree.combine t5146 l5146 goal solve5147 solve5154
theorem solve5145 : AffineWireTree.Solves t5145 goal := N5145.conclusion
theorem solve5144 : AffineWireTree.Solves t5144 goal := N5144.conclusion
theorem solve5143 : AffineWireTree.Solves t5143 goal := N5143.conclusion
theorem solve5142 : AffineWireTree.Solves t5142 goal := AffineWireTree.combine t5142 l5142 goal solve5143 solve5144
theorem solve5141 : AffineWireTree.Solves t5141 goal := AffineWireTree.combine t5141 l5141 goal solve5142 solve5145
theorem solve5140 : AffineWireTree.Solves t5140 goal := AffineWireTree.combine t5140 l5140 goal solve5141 solve5146
theorem solve5139 : AffineWireTree.Solves t5139 goal := N5139.conclusion
theorem solve5138 : AffineWireTree.Solves t5138 goal := N5138.conclusion
theorem solve5137 : AffineWireTree.Solves t5137 goal := N5137.conclusion
theorem solve5136 : AffineWireTree.Solves t5136 goal := AffineWireTree.combine t5136 l5136 goal solve5137 solve5138
theorem solve5135 : AffineWireTree.Solves t5135 goal := AffineWireTree.combine t5135 l5135 goal solve5136 solve5139
theorem solve5134 : AffineWireTree.Solves t5134 goal := AffineWireTree.combine t5134 l5134 goal solve5135 solve5140
theorem solve5133 : AffineWireTree.Solves t5133 goal := N5133.conclusion
theorem solve5132 : AffineWireTree.Solves t5132 goal := N5132.conclusion
theorem solve5131 : AffineWireTree.Solves t5131 goal := N5131.conclusion
theorem solve5130 : AffineWireTree.Solves t5130 goal := AffineWireTree.combine t5130 l5130 goal solve5131 solve5132
theorem solve5129 : AffineWireTree.Solves t5129 goal := N5129.conclusion
theorem solve5128 : AffineWireTree.Solves t5128 goal := N5128.conclusion
theorem solve5127 : AffineWireTree.Solves t5127 goal := AffineWireTree.combine t5127 l5127 goal solve5128 solve5129
theorem solve5126 : AffineWireTree.Solves t5126 goal := N5126.conclusion
theorem solve5125 : AffineWireTree.Solves t5125 goal := AffineWireTree.combine t5125 l5125 goal solve5126 solve5127
theorem solve5124 : AffineWireTree.Solves t5124 goal := N5124.conclusion
theorem solve5123 : AffineWireTree.Solves t5123 goal := AffineWireTree.combine t5123 l5123 goal solve5124 solve5125
theorem solve5122 : AffineWireTree.Solves t5122 goal := N5122.conclusion
theorem solve5121 : AffineWireTree.Solves t5121 goal := AffineWireTree.combine t5121 l5121 goal solve5122 solve5123
theorem solve5120 : AffineWireTree.Solves t5120 goal := N5120.conclusion
theorem solve5119 : AffineWireTree.Solves t5119 goal := N5119.conclusion
theorem solve5118 : AffineWireTree.Solves t5118 goal := N5118.conclusion
theorem solve5117 : AffineWireTree.Solves t5117 goal := AffineWireTree.combine t5117 l5117 goal solve5118 solve5119
theorem solve5116 : AffineWireTree.Solves t5116 goal := N5116.conclusion
theorem solve5115 : AffineWireTree.Solves t5115 goal := AffineWireTree.combine t5115 l5115 goal solve5116 solve5117
theorem solve5114 : AffineWireTree.Solves t5114 goal := AffineWireTree.combine t5114 l5114 goal solve5115 solve5120
theorem solve5113 : AffineWireTree.Solves t5113 goal := N5113.conclusion
theorem solve5112 : AffineWireTree.Solves t5112 goal := AffineWireTree.combine t5112 l5112 goal solve5113 solve5114
theorem solve5111 : AffineWireTree.Solves t5111 goal := AffineWireTree.combine t5111 l5111 goal solve5112 solve5121
theorem solve5110 : AffineWireTree.Solves t5110 goal := AffineWireTree.combine t5110 l5110 goal solve5111 solve5130
theorem solve5109 : AffineWireTree.Solves t5109 goal := N5109.conclusion
theorem solve5108 : AffineWireTree.Solves t5108 goal := N5108.conclusion
theorem solve5107 : AffineWireTree.Solves t5107 goal := N5107.conclusion
theorem solve5106 : AffineWireTree.Solves t5106 goal := AffineWireTree.combine t5106 l5106 goal solve5107 solve5108
theorem solve5105 : AffineWireTree.Solves t5105 goal := N5105.conclusion
theorem solve5104 : AffineWireTree.Solves t5104 goal := N5104.conclusion
theorem solve5103 : AffineWireTree.Solves t5103 goal := AffineWireTree.combine t5103 l5103 goal solve5104 solve5105
theorem solve5102 : AffineWireTree.Solves t5102 goal := AffineWireTree.combine t5102 l5102 goal solve5103 solve5106
theorem solve5101 : AffineWireTree.Solves t5101 goal := AffineWireTree.combine t5101 l5101 goal solve5102 solve5109
theorem solve5100 : AffineWireTree.Solves t5100 goal := N5100.conclusion
theorem solve5099 : AffineWireTree.Solves t5099 goal := AffineWireTree.combine t5099 l5099 goal solve5100 solve5101
theorem solve5098 : AffineWireTree.Solves t5098 goal := AffineWireTree.combine t5098 l5098 goal solve5099 solve5110
theorem solve5097 : AffineWireTree.Solves t5097 goal := AffineWireTree.combine t5097 l5097 goal solve5098 solve5133
theorem solve5096 : AffineWireTree.Solves t5096 goal := AffineWireTree.combine t5096 l5096 goal solve5097 solve5134
theorem solve5095 : AffineWireTree.Solves t5095 goal := N5095.conclusion
theorem solve5094 : AffineWireTree.Solves t5094 goal := AffineWireTree.combine t5094 l5094 goal solve5095 solve5096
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 2364 (by decide)
    have e1 : evalLinear l1 x = signedMass w 4412 := eval_mask w 4412 l1 (by decide +kernel)
    have v3089 : Valid t3089 x := by
      refine push_valid 38 t1 ⟨negLinear l1, true⟩ x v1 ?_
      change 0 < evalLinear (negLinear l1) x
      rw [evalLinear_neg, e1]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e3089 : evalLinear l3089 x = signedMass w 3406 := eval_mask w 3406 l3089 (by decide +kernel)
    have v3090 : Valid t3090 x := by
      refine push_valid 38 t3089 ⟨l3089, false⟩ x v3089 ?_
      change 0 ≤ evalLinear l3089 x
      rw [e3089]
      exact hpos 3406 (by decide)
    have e3090 : evalLinear l3090 x = signedMass w 3357 := eval_mask w 3357 l3090 (by decide +kernel)
    have v4450 : Valid t4450 x := by
      refine push_valid 38 t3090 ⟨negLinear l3090, true⟩ x v3090 ?_
      change 0 < evalLinear (negLinear l3090) x
      rw [evalLinear_neg, e3090]
      exact neg_pos.mpr (hneg 3357 (by decide))
    have e4450 : evalLinear l4450 x = signedMass w 5436 := eval_mask w 5436 l4450 (by decide +kernel)
    have v4451 : Valid t4451 x := by
      refine push_valid 38 t4450 ⟨l4450, false⟩ x v4450 ?_
      change 0 ≤ evalLinear l4450 x
      rw [e4450]
      exact hpos 5436 (by decide)
    have e4451 : evalLinear l4451 x = signedMass w 3398 := eval_mask w 3398 l4451 (by decide +kernel)
    have v5081 : Valid t5081 x := by
      refine push_valid 38 t4451 ⟨negLinear l4451, true⟩ x v4451 ?_
      change 0 < evalLinear (negLinear l4451) x
      rw [evalLinear_neg, e4451]
      exact neg_pos.mpr (hneg 3398 (by decide))
    have e5081 : evalLinear l5081 x = signedMass w 4920 := eval_mask w 4920 l5081 (by decide +kernel)
    have v5093 : Valid t5093 x := by
      refine push_valid 38 t5081 ⟨negLinear l5081, true⟩ x v5081 ?_
      change 0 < evalLinear (negLinear l5081) x
      rw [evalLinear_neg, e5081]
      exact neg_pos.mpr (hneg 4920 (by decide))
    have e5093 : evalLinear l5093 x = signedMass w 5767 := eval_mask w 5767 l5093 (by decide +kernel)
    have v5094 : Valid t5094 x := by
      refine push_valid 38 t5093 ⟨l5093, false⟩ x v5093 ?_
      change 0 ≤ evalLinear l5093 x
      rw [e5093]
      exact hpos 5767 (by decide)
    exact solve5094 x (fun j => hw.nonneg _) (weights_mass w hw) v5094
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
