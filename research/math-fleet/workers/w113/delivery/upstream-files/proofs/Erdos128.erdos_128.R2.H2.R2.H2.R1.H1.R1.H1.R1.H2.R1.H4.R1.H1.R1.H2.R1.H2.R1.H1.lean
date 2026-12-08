import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
def t2 := AffineClosure.positive t1 l1
def l2 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t3 := AffineClosure.positive t2 l2
def l3 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t299 := AffineClosure.negative t3 l3
def l299 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t397 := AffineClosure.negative t299 l299
def l397 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t398 := AffineClosure.positive t397 l397
def l398 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t399 := AffineClosure.positive t398 l398
def l399 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,1,-1,-1]
def t400 := AffineClosure.positive t399 l399
def l400 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t401 := AffineClosure.positive t400 l400
def l401 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t402 := AffineClosure.positive t401 l401
def l402 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t403 := AffineClosure.positive t402 l402
def l403 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t404 := AffineClosure.positive t403 l403
def l404 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t405 := AffineClosure.positive t404 l404
def t406 := AffineClosure.negative t404 l404
def t407 := AffineClosure.negative t403 l403
def l407 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t408 := AffineClosure.positive t407 l407
def t409 := AffineClosure.negative t407 l407
def l409 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t410 := AffineClosure.positive t409 l409
def l410 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t411 := AffineClosure.positive t410 l410
def t412 := AffineClosure.negative t410 l410
def l412 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t413 := AffineClosure.positive t412 l412
def l413 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,-1,-1,1]
def t414 := AffineClosure.positive t413 l413
def t415 := AffineClosure.negative t413 l413
def l415 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,-1,-1,1]
def t416 := AffineClosure.positive t415 l415
def t417 := AffineClosure.negative t415 l415
def t418 := AffineClosure.negative t412 l412
def t419 := AffineClosure.negative t409 l409
def t420 := AffineClosure.negative t402 l402
def l420 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t421 := AffineClosure.positive t420 l420
def t422 := AffineClosure.negative t420 l420
def t423 := AffineClosure.negative t401 l401
def l423 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t424 := AffineClosure.positive t423 l423
def t425 := AffineClosure.negative t423 l423
def t426 := AffineClosure.negative t400 l400
def l426 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,1,-1,1,-1,-1]
def t427 := AffineClosure.positive t426 l426
def t428 := AffineClosure.negative t426 l426
def l428 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t429 := AffineClosure.positive t428 l428
def t430 := AffineClosure.negative t428 l428
def l430 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t431 := AffineClosure.positive t430 l430
def l431 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,-1,1,1]
def t432 := AffineClosure.positive t431 l431
def t433 := AffineClosure.negative t431 l431
def l433 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t434 := AffineClosure.positive t433 l433
def t435 := AffineClosure.negative t433 l433
def t436 := AffineClosure.negative t430 l430
def l436 : Linear 13 := ![1,-1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t437 := AffineClosure.positive t436 l436
def t438 := AffineClosure.negative t436 l436
def l438 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t439 := AffineClosure.positive t438 l438
def l439 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t440 := AffineClosure.positive t439 l439
def t441 := AffineClosure.negative t439 l439
def t442 := AffineClosure.negative t438 l438
def l442 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t443 := AffineClosure.positive t442 l442
def t444 := AffineClosure.negative t442 l442
def t445 := AffineClosure.negative t399 l399
def l445 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t446 := AffineClosure.positive t445 l445
def l446 : Linear 13 := ![1,1,1,-1,-1,-1,-1,-1,-1,1,-1,1,1]
def t447 := AffineClosure.positive t446 l446
def l447 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,1,-1]
def t448 := AffineClosure.positive t447 l447
def l448 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t449 := AffineClosure.positive t448 l448
def t450 := AffineClosure.negative t448 l448
def t451 := AffineClosure.negative t447 l447
def l451 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t452 := AffineClosure.positive t451 l451
def t453 := AffineClosure.negative t451 l451
def t454 := AffineClosure.negative t446 l446
def l454 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t455 := AffineClosure.positive t454 l454
def l455 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,1,1]
def t456 := AffineClosure.positive t455 l455
def l456 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t457 := AffineClosure.positive t456 l456
def t458 := AffineClosure.negative t456 l456
def t459 := AffineClosure.negative t455 l455
def l459 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t460 := AffineClosure.positive t459 l459
def t461 := AffineClosure.negative t459 l459
def t462 := AffineClosure.negative t454 l454
def l462 : Linear 13 := ![1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t463 := AffineClosure.positive t462 l462
def t464 := AffineClosure.negative t462 l462
def t465 := AffineClosure.negative t445 l445
def l465 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,1,-1,-1]
def t466 := AffineClosure.positive t465 l465
def l466 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,-1,1]
def t467 := AffineClosure.positive t466 l466
def l467 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,1]
def t468 := AffineClosure.positive t467 l467
def l468 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t469 := AffineClosure.positive t468 l468
def l469 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t470 := AffineClosure.positive t469 l469
def t471 := AffineClosure.negative t469 l469
def t472 := AffineClosure.negative t468 l468
def l472 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t473 := AffineClosure.positive t472 l472
def t474 := AffineClosure.negative t472 l472
def l474 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,1,-1]
def t475 := AffineClosure.positive t474 l474
def l475 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t476 := AffineClosure.positive t475 l475
def t477 := AffineClosure.negative t475 l475
def t478 := AffineClosure.negative t474 l474
def l478 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t479 := AffineClosure.positive t478 l478
def t480 := AffineClosure.negative t478 l478
def t481 := AffineClosure.negative t467 l467
def t482 := AffineClosure.negative t466 l466
def t483 := AffineClosure.negative t465 l465
def l483 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t484 := AffineClosure.positive t483 l483
def l484 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t485 := AffineClosure.positive t484 l484
def t486 := AffineClosure.negative t484 l484
def t487 := AffineClosure.negative t483 l483
def l487 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,-1,1,1,-1,1,-1]
def t488 := AffineClosure.positive t487 l487
def l488 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t489 := AffineClosure.positive t488 l488
def l489 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t490 := AffineClosure.positive t489 l489
def t491 := AffineClosure.negative t489 l489
def t492 := AffineClosure.negative t488 l488
def t493 := AffineClosure.negative t487 l487
def l493 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t494 := AffineClosure.positive t493 l493
def l494 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t495 := AffineClosure.positive t494 l494
def t496 := AffineClosure.negative t494 l494
def t497 := AffineClosure.negative t493 l493
def l497 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t498 := AffineClosure.positive t497 l497
def t499 := AffineClosure.negative t497 l497
end W113Vega13.C04

namespace W113Vega13.C04.N405
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t405
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t405.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x76682,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020b04]⟩,⟨2,0x18b1e,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,93935,0x1110010200111,[.raw 2 0x15f7fd5 12 0x13202240223020b08012f02]⟩,⟨2,19994,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1320224022306012f020b04]⟩,⟨2,18699,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,0x2335e,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102052d0a240a23041f041b020d0f0d]⟩,⟨2,93332,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x134020138020b04]⟩,⟨2,43673,0x110211000111,[.raw 2 0x35f5fd5 17 0x52d0a240a23041f041b020d0f0d013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t405.length) := [(1590,0,0),(3238,0,1),(2780,0,2),(3103,0,3),(2955,0,4),(3258,0,5),(3745,0,6),(2607,0,7),(3306,0,8),(3522,0,9),(2282,0,10),(2355,0,11),(2511,0,12),(56162,0,13),(0xfb791,0,36),(16752,0,39),(0xc2977,0,49),(0x920c0,0,52),(0x38e025,0,54),(0x34e20d,0,55),(1950,1,1),(3724,1,2),(2378,1,3),(3445,1,4),(2806,1,5),(2851,1,6),(2551,1,7),(2748,1,8),(2594,1,9),(2184,1,10),(2231,1,11),(2125,1,12),(3316,2,2),(2738,2,3),(2685,2,4),(2292,2,5),(1287,2,6),(1817,2,7),(2210,2,8),(1002,2,9),(3040,2,10),(3761,2,11),(3535,2,12),(1657,3,3),(3086,3,4),(3247,3,5),(3434,3,6),(2721,3,7),(3238,3,8),(3226,3,9),(2880,3,10),(3208,3,11),(3272,3,12),(0x46611,3,18),(0x74084,3,29),(0x7a6e6,3,31),(0x638ad4,3,36),(0x1cfb3,3,39),(32808,3,42),(0x1c3125,3,49),(0x12c457,3,52),(0x1cfb87,3,55),(0x2406af,3,56),(1584,4,4),(2769,4,5),(3601,4,6),(2626,4,7),(2830,4,8),(3501,4,9),(2720,4,10),(2796,4,11),(3062,4,12),(1657,5,5),(2810,5,6),(3977,5,7),(3331,5,8),(3321,5,9),(3649,5,10),(3076,5,11),(3009,5,12),(1832,6,6),(3244,6,7),(2818,6,8),(4152,6,9),(3290,6,10),(2833,6,11),(3430,6,12),(2278,7,7),(3985,7,8),(3349,7,9),(3279,7,10),(2782,7,11),(2152,7,12),(1669,8,8),(3356,8,9),(3664,8,10),(3091,8,11),(3058,8,12),(2095,9,9),(2800,9,10),(2509,9,11),(2776,9,12),(1493,10,10),(3401,10,11),(2902,10,12),(0x79265,10,31),(0x177712,10,34),(1998,11,11),(3810,11,12),(0x239c24,11,35),(0x17d2e5,11,36),(20979,11,43),(0xdf5b4,11,50),(16787,11,54),(1898,12,12),(0x515f11,12,35),(0x22266,13,31),(0x72175,13,34),(0xb5dc7,13,35),(61926,14,34),(7508,14,43),(0x5dc60,15,35),(11426,16,43),(50903,17,35),(0xbcde5,26,35),(0xc4800,28,34),(0x5b4f9,28,36),(0x387df,28,55),(0x16ff6e,29,34),(89168,29,51),(0x19beda,31,34),(0x98837,31,36),(0x7c4ff,31,44),(0x21419,31,49),(0xf394a,31,51),(0x2007f,31,52),(0x1aa5c,31,54),(50283,32,34),(1809,32,43),(40408,32,50),(0x2ab74,32,55),(0x56b67,34,50),(0x758b6,34,51),(0xf56fd,34,52),(7058,35,39),(27575,35,41),(66509,35,43),(0xed630,35,49),(0xb5d02,35,50),(0x4a857,35,53),(0x12da20,35,54),(0x2a989,36,40),(0x11627a,36,51),(0xf78dc,36,53),(841,39,43),(4115,39,53),(9471,42,51),(2588,43,43),(8607,43,45),(54579,43,48),(13800,43,49),(82672,43,55),(89519,43,56),(0x339bd5,49,53),(0xfd5c2,51,52),(0xad89d,52,53),(0x7e4b7,53,54),(0x1b57b2,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(19082,![1,1,1,1,0,-1,1,-3,-1,0,-4,3,2]),(1845,![13,-8,32,14,0,-7,1,-40,-7,-8,-13,6,18]),(1512,![15,21,-2,12,4,-29,-31,16,-29,4,40,16,33]),(3479,![13,8,-40,4,29,-18,31,-21,-18,31,-14,-13,9]),(372,![24,3,-40,-1,1,20,19,16,20,24,-19,-37,-36]),(75118,![4,0,-3,-3,0,-1,-1,4,-1,1,0,4,3])]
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
theorem conclusion : AffineWireTree.Solves t405 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N405

namespace W113Vega13.C04.N406
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t406
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t406.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3004d9e5c44896b3a,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020b04]⟩,⟨2,0x2339fb778d9b87386,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102052d0a240a23041f041b020d0f0d]⟩,⟨2,0x76a66acc5e71cb7e,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,0x18d9e8b22926e4af2,0x2101111000,[.raw 2 0x3fdd57f 8 0x12f020132020b04]⟩,⟨2,0x6577b1e2d764dca2,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,0xd1a1842a00001b18,0x1001010101120,[.raw 2 0x1f7775f 18 0x138013701360132012f0a01380224020a06]⟩,⟨2,0x2c7e6ae1a44c339e,0x1000110121100,[.raw 2 0x1fd775f 12 0x1370133012c060138020a04]⟩,⟨2,0x16de81a62c78c569a,0x101001010021,[.raw 2 0x377ddfd 17 0x138021e36192c01290a240a1f0c143c0d]⟩,⟨2,0x954dfcafd4216b14,0x101001020011,[.raw 2 0x377dff5 23 0x138020536053305320531052d0220021f0217040f0f13]⟩,⟨2,0xb0543a3051e851aa,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1320224020b06012f02]⟩,⟨2,0x645772b9f74369e6,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x134020137020a04]⟩,⟨2,0xbcb09000f8fef5dc,0x110211000111,[.raw 2 0x35f5fd5 17 0x52d0a240a23041f041b020d0f0d013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t406.length) := [(0x8bc80be2505a7daf4,0,13),(0x1e8281fb126224080,0,15),(0x6989eb8c8d1381d42,0,46),(0xbd54c83ac9ef0be18,0,54),(0x74de7576fef5e4140,3,3),(0x782e2dc2405123744,3,13),(0xd49531aace7c5f64,3,18),(0x2515731f1d69538cd6,3,44),(0xa490dd331a72711a6,3,52),(0x7eaaa4b93cc63b6d4,3,54),(0xa7dcc1b40425bd730,7,51),(0xa627051d9f63ce296,10,44),(0x8733814eb5f23cf5e,10,56),(0xd011c71b8c15b674,13,13),(0x23b5cbabb0682d2a8,13,35),(0xcf29000989a7d1b4,13,51),(0x2cb99965ed21c33f4,13,56),(0x1eb01bbde91c40814,14,45),(0x23ef3e7fb14a067b2,14,54),(0xe9a1d53bbdaa82dc0,16,35),(0x264e794930f56bf28,22,35),(0x327ff7f36ec14f6a,22,49),(0x10c5b697d6ba85d9e,22,50),(0x196c3b9077d339980,23,50),(0xde781668357d0216,23,55),(0x7afed17578786b1dc,24,36),(0x6ec92d43bd10fdd6,25,50),(0xa641bdb9696cf8fe0,26,35),(0x21ab128b209861d64,27,34),(0x231e6b7206490f71c,27,36),(0x496b78f0ee3f13ec4,28,34),(0x65be7ab1fd7181014,28,36),(0x1d8cf261a8a594506,28,51),(0xafdd889b74cd3aae,28,56),(0x1b467b08ec08b3f54,31,31),(0xb2f99e3e3442a7990,31,34),(0x39ac9ccd6bd4146dc,31,35),(0x1c075874d333bd8afc,31,36),(0x1d8192cba193aab2c,32,44),(0x2f436fbd746b7b33e,32,45),(0x82495ecb3de1851a,32,54),(0x3e7cfa0b7308e108c,33,35),(0x7749255eb6f464984,34,34),(0x222ea1c65a12d51b8,34,40),(0x8f06b4884bc60804,34,41),(0x3e93df479509c406c,34,47),(0x93351fcbf3b7e56,35,43),(0x1b9b04fef4c901027a,35,48),(0x2c50e04f288e2da88,35,50),(0x62a057bf426cdced8,35,55),(0xdb477cc4a1a269282,36,51),(0xd095598454a547002,36,53),(0x25b52d46e260f37c4e,36,56),(0x2b305fc3ae91eb087,37,51),(0x2e2b64bf016ab75f,40,49),(0xbf19574cd468159a,40,55),(0x1f9fc842d1439d8,42,43),(0xcc938854f2f9b2a,42,49),(0x373e8613c40fa10,43,43),(0xecf564865a00aeb,43,49),(0x17449761c2c0bb71,43,55),(0x8656dfb23103fa827,44,48),(0x10971ba95cea691b6d,44,55),(0x20ac5da52c03d7286,45,45),(0x597af29b490511f6b,45,49),(0x91e8e0ce2d320ff85,45,50),(0x1ee8ce0db7a8007fb,45,55),(0xe71e167a11273354e,47,47),(0x2216bcff0910e5057,47,49),(0x85d2eb33cd34394b7,47,50),(0x28354138dcb2a2204,48,54),(0x8f676b94f0a9938d2,48,56),(0x280e7016d696687de,49,53),(0x1e5d67585399a4083,49,55),(0x475794f8c29f5cdf8,50,53),(0x621d4fabdf1c0a4c6,50,54),(0xce4e5e09b1b7cfdd,51,55),(0x4cd9a612c149233cc,52,52),(0x3ab93176e4ec0ac59,52,55),(0x537999025d89e282a,54,55)]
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
theorem conclusion : AffineWireTree.Solves t406 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N406

namespace W113Vega13.C04.N408
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t408.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x14a61a8cabbeb74f01536a,0x1001000111002,[.raw 2 0x1f7f57f 17 0x13802052d0a240a23041f041b020d0f0d]⟩,⟨2,0xd2624a35552c22fb86836,0x1001000211001,[.raw 2 0x1f7fd7d 25 0x13802192d022b0229192532230a200a1f141e0a1b32076415]⟩,⟨2,0x1bca3d2f82d78016730b16,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040137020b04]⟩,⟨2,0x12078ffd4117cd8482539c,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102052d0a240a23041f041b020d0f0d]⟩,⟨2,0x1e87a6533653f12d690f3a,0x1100100121100,[.raw 2 0x17df75f 8 0x12c020b04013302]⟩,⟨2,0x2d325884936a347772dae,0x1100110121100,[.raw 2 0x17d775f 10 0x12c020b020706013702]⟩,⟨2,0x11c8b57606e08f351aab10,0x1001000121001,[.raw 2 0x1f7f77d 32 0x13802192f192d0b2b0129052601c8243220141f321d0a0f3c0d03f407029319]⟩,⟨2,0x18103912dc1f105abbf42,0x1101211000,[.raw 2 0x3f5dd7f 12 0x12f02013202240223020b08]⟩,⟨2,0x4a398cb81f77e1d507d48,0x2101111000,[.raw 2 0x3fdd57f 8 0x12f020132020b04]⟩,⟨2,0x190d00e97251df2026894,0x111011020011,[.raw 2 0x3575ff5 8 0x133020b04012c02]⟩,⟨2,0x4c2a2658d0629d39cee88,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,0xd242fbc7a4f93c6f71e30,0x111001020011,[.raw 2 0x357dff5 10 0x137020b04012c020704]⟩,⟨2,0xf91e86e1e6a22e45049fc,0x1201111000,[.raw 2 0x3f7d57f 10 0x12f0201320224020b06]⟩,⟨2,0x11ac9e5688cb5a363484a,0x11011020011,[.raw 2 0x3d75ff5 8 0x13302012c020b04]⟩,⟨2,0x10c13e4acbd6ab27da6bbc,0x110111200110,[.raw 2 0x35d5fd7 25 0x192d022b0229192532230a200a1f141e0a1b32076415013802]⟩,⟨2,0x8fe5bd71fef732d1f87e2,0x11001010021,[.raw 2 0x3d7ddfd 17 0x137021938012b01273224320b3207190d]⟩,⟨2,0x21305220d3eb1a0d4ba1e,0x2101101010001,[.raw 2 0x375ddfd 6 0x13002013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t408.length) := [(0x1cd5cb5518c5dcc68f284a,11,38),(0xd8d8d1a9fdb1b8b1c5566,11,43),(0xdc5eb11261d7e25888f04,13,13),(0x1cb7d3f78e2a9c649d3c68,13,31),(0xfc525505d09a3912f3e34,13,32),(0xa85b2f5fbbcd644faf32d0,13,35),(0x40251e23b2434c9889770a,13,52),(0x47c7acc3946fedcb2cf500,13,54),(0x4446d1721ebaed4bf3c9c,14,14),(0x2b272e3b0a4f812535d9e4,14,45),(0x96a0fedfe55930404656c,14,48),(0x29f61a9d004f2109daa36c,15,31),(0x651b094a27978a3a9f85d8,15,35),(0x28a2a08ccb35e47dcdcfca,15,56),(0xe4d1b64b46add1b433d0,16,43),(0x1fd7b66ef0381546aab1a8,17,56),(0x54e50b3e6145eafed0d54,18,43),(0x8bf776cad63040e909bdfc,20,35),(0x3ad05943a9eb029ecdccbe,22,45),(0x2d14f553dca074d8cb7c1c,23,56),(0x6bd4e81ca11fd7cb0b451a,24,53),(0x234682331ceba89b7a7f4,25,31),(0x1e33c4433297c804a2b92c,25,49),(0x1fcc636dc65d0e9538076e,25,56),(0x125b2c5f73b3ed5c4df85e,26,45),(0x496aa756d6d23d4355dd0,27,27),(0x211667855c1611aee44fde,27,37),(0x3d86c785bfff8d5b08fa48,27,45),(0x1dcaf548738aa4b9313580,28,45),(0x2c612e76b2aeb192249244,29,29),(0x4c47c67770e2e2f22ee8c,29,30),(0xc2870766e2de1d402fc34,29,34),(0x83e3c0db7fc21aad599c88,29,35),(0x1e94fe220f0056efa2ab60,30,31),(0x28f201e76dc3e38c952e0,30,43),(0x1ed21b97abeea23431b7b6,30,46),(0x31cf2ec06ee7fb9345cd8,31,31),(0x25ed6e347afac31de1dbe,31,43),(0x15633f63cfb4e05697b14e,31,45),(0xb0b9fbf134372082e86a,32,38),(0x4c315dd12fdc2fcdac20,32,39),(0x39eb84030cea715a82fe,32,43),(0x3c4efb1c05303fb14a985e,32,44),(0x2182d14ca3e397c6be5f8,32,48),(0x2ab9a36d05a024a2b36af8,32,49),(0x7b7a3eb8bc809b627aee,32,52),(0x6ecc075a34846387200b80,33,36),(0xb1eaf778919fc7f8f6c9e,33,52),(0x6835c0b3c15875e9b4e2,34,43),(0x70145273f790e6424d3b8,35,38),(0x7f5f7f76e20d701466550,35,39),(0x21c6633b4591c83c463112,36,38),(0x71f5147a6ae425fade82,38,39),(0x14073716d308c93eb1c96,38,44),(0x1f39d9f259525a60bfeec,38,45),(0x12d47e0907d6322408780,38,47),(0x27b56635a21169ef2b8ab,38,48),(0x41243eb34ef6b59d634c6,38,52),(0x2aed33649020cf7c13d1,38,56),(0x472cca3289f36896a3d6,39,43),(0x3933dafe16a04d5f5b78f,39,47),(0x136c1248586183c3d648b,39,51),(0x13e4b4fe1d2f018260308,39,54),(0x80cce197b092c2c3162f2,39,55),(0x6c9ce42c3950afc873205,41,47),(0x3cc30a9a411c6b88173ae,41,55),(0x9d01005b81bdbc37d47,42,43),(0x1e963a492b08b89966482,42,53),(0x1dd34b2b1328eafb188f,43,43),(0x79719a8f8869c4fe1e8c3,43,45),(0x91fc78bb18b6be69b0086a,44,56),(0x11a19bcd911ea5eee5340d,47,47),(0x12b10c92ad99ed7fda2ac,52,52),(0xdcedbb39adede7a59079d,52,54),(0x633d89d2a33b95a9e5c3b8,54,54)]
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
theorem conclusion : AffineWireTree.Solves t408 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N408

namespace W113Vega13.C04.N411
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t411
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t411.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x36365,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020b04]⟩,⟨2,0x27aa5,0x1000100110200,[.raw 2 0x1fdf5ff 8 0x12d02013a020904]⟩,⟨2,40263,0x1110010200111,[.raw 2 0x15f7fd5 12 0x13202240223020b08012f02]⟩,⟨2,24472,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1320224022306012f020b04]⟩,⟨2,42188,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,35269,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,37852,0x1001200111001,[.raw 2 0x1f7f57d 8 0x131020004013802]⟩,⟨2,61847,0x1110012000111,[.raw 2 0x15f7fd5 14 0x13a01390130022402230a012f02]⟩,⟨2,65385,0x110211000110,[.raw 2 0x35f5fd7 8 0x138020131020004]⟩,⟨2,0x22d27,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102052d0a240a23041f041b020d0f0d]⟩,⟨2,508,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13902240223060128020b04]⟩,⟨2,0x217f4,0x1001001010021,[.raw 2 0x1f7ddfd 10 0x1340201380222020306]⟩,⟨2,27859,0x110110101120,[.raw 2 0x35d775f 10 0x1380222020306013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t411.length) := [(1071,0,0),(1103,0,1),(1937,0,2),(2180,0,3),(2228,0,4),(1894,0,5),(1960,0,6),(1566,0,7),(1867,0,8),(1784,0,9),(1548,0,10),(2289,0,11),(2498,0,12),(0xb870c,0,35),(0x175b9e,0,49),(1128,1,1),(2426,1,2),(2075,1,3),(1167,1,4),(1964,1,5),(2055,1,6),(2121,1,7),(1983,1,8),(2015,1,9),(1941,1,10),(1932,1,11),(2049,1,12),(366,2,2),(1975,2,3),(2085,2,4),(2226,2,5),(2307,2,6),(2775,2,7),(2250,2,8),(1654,2,9),(2427,2,10),(1716,2,11),(1789,2,12),(909,3,3),(2348,3,4),(1856,3,5),(2034,3,6),(1618,3,7),(1846,3,8),(1285,3,9),(1540,3,10),(2013,3,11),(1888,3,12),(0xc2ce60,3,35),(897,4,4),(1675,4,5),(1341,4,6),(1812,4,7),(1650,4,8),(2573,4,9),(2238,4,10),(2145,4,11),(2518,4,12),(875,5,5),(1468,5,6),(1909,5,7),(1747,5,8),(2378,5,9),(2132,5,10),(1660,5,11),(1717,5,12),(377,6,6),(2110,6,7),(1473,6,8),(3220,6,9),(2818,6,10),(1473,6,11),(1853,6,12),(404,7,7),(1880,7,8),(1366,7,9),(1072,7,10),(2347,7,11),(1772,7,12),(0x8876a,7,52),(879,8,8),(2382,8,9),(2154,8,10),(1692,8,11),(1733,8,12),(165,9,9),(681,9,10),(2204,9,11),(1320,9,12),(287,10,10),(2263,10,11),(1674,10,12),(0x199f3,11,11),(1971,11,12),(0x208fe,11,18),(48436,11,31),(0x7097b8,11,35),(0x189a1a,11,36),(30671,11,43),(1110,12,12),(0x362e5,13,52),(60630,13,55),(0xc8126,14,34),(0x8ed59,14,49),(2794,16,43),(71762,17,49),(0x67556,18,34),(0x1bcf5,18,35),(3545,18,43),(0x1b91b,18,49),(0x2fe78,22,35),(6634,22,53),(0xcad95,24,49),(0x1a14d,25,55),(0x82591,26,35),(0xe7434,28,34),(80444,28,49),(0x44484,29,34),(0x85189,31,34),(0x350d5,31,44),(95212,31,49),(0x11c2e5,31,58),(80347,32,36),(0xbed77c,34,36),(11447,34,39),(74107,34,42),(0x1a065,34,52),(0x431048,34,57),(0xcf674,35,35),(3565,35,43),(0x6abff,35,44),(0xfbbaa,35,52),(0x2f9286,35,53),(0x85f87,35,55),(0x7926d,35,58),(71242,36,43),(0x2e1a53,36,47),(0x19cd64,36,51),(0x3264d8,36,53),(59443,36,55),(0x4d919e,36,58),(4595,37,43),(96567,37,55),(1021,39,43),(6367,41,55),(21471,42,53),(98318,42,58),(13722,43,45),(7435,43,48),(33341,43,49),(0x61a3f,44,45),(0x969a8,44,57),(0x63c88,45,45),(0xa69d3,45,58),(0x1c853,47,47),(98051,48,55),(40562,49,53),(0x1053e3,49,58),(0x72c76,50,53),(0x82759,52,57),(0xf995a,53,57),(19059,55,57),(0x431fc,57,57),(0x2c8c6f,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2586,![27,-1,6,17,23,-15,-15,-4,-15,-18,-6,8,40]),(1551,![18,2,-40,-2,20,5,6,25,5,-6,14,-11,-7]),(256,![13,25,-18,-10,2,2,-17,-40,2,4,17,26,-11]),(152,![5,0,4,10,-15,-12,-33,16,-12,40,32,-13,6])]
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
theorem conclusion : AffineWireTree.Solves t411 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N411

namespace W113Vega13.C04.N414
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t414
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t414.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x66df9fd1dfcf570e14,0x1000100110200,[.raw 2 0x1fdf5ff 37 0x12d0202ac3c64397d374b33642f032b082603902301a01f461c1e0e04d80b04a60303db1b]⟩,⟨2,0x10ec3fd1010373de494,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020b04]⟩,⟨2,0x12d5109152add2a54a,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040137020b04]⟩,⟨2,0xc191108c6d80112aa8,0x1001001010021,[.raw 2 0x1f7ddfd 10 0x1340201380222020306]⟩,⟨2,0x91be5b8500b68cd8c0,0x111001020011,[.raw 2 0x357dff5 10 0x137020b04012c020704]⟩,⟨2,0x29171783af2f29c3a0,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,0xa532ddb7dc4975f64a,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,0x7b22f2fea9be948e32,0x1001010100120,[.raw 2 0x1f777df 25 0x323c193a1938192e012b012764234b0f01370224020b020308]⟩,⟨2,0x90eed81f4807433e66,0x1000110101120,[.raw 2 0x1fd775f 21 0x193c192e012b0127642432233203320f0137020b04]⟩,⟨2,0x65931eed1e5aeef520,0x1100110101120,[.raw 2 0x17d775f 21 0x193c192e012b012764243223640b32033211013702]⟩,⟨2,0x7feb69eb24c3828ac4,0x1001000110021,[.raw 2 0x1f7f5fd 10 0x1340222040138020304]⟩,⟨2,0xeb12b8279fb6e0c3a,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1390224020b06012802]⟩,⟨2,0x26ac18dc5e3c93fcfa,0x110211000110,[.raw 2 0x35f5fd7 8 0x138020131020004]⟩,⟨2,0x14ee3cc4fae696f70ea,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13b020138020304]⟩,⟨2,0x774fce225cc1d5ae22,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13102053b0538052d0a22061f021b020d0f0f]⟩,⟨2,0x3da0c62fb048510ce6,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13902240223060128020b04]⟩,⟨2,0x612f41159e05f4ca10,0x2101111000,[.raw 2 0x3fdd57f 8 0x12f020132020b04]⟩,⟨2,0x4bafa618884f6860c4,0x11001010021,[.raw 2 0x3d7ddfd 21 0x13702193c192e012b012764243223640b32033211]⟩,⟨2,0x417ab0917ab8d7fcec,0x1001010000211,[.raw 2 0x1f77ff5 24 0x13c02012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0x72bcbfa285f3b39b9c,0x11011001211,[.raw 2 0x3d75f75 27 0xa3c053b0a390533052f0a230220061f021c14030f15012d020b04]⟩,⟨2,0x1500d44dabd5d7f9b6,0x111001021011,[.raw 2 0x357df75 12 0x137020b020306012d020704]⟩,⟨2,0x1cd14d5a3ee43f133e,0x111011001211,[.raw 2 0x3575f75 37 0x2ac3c64397d374b33642f032b082603902301a01f461c1e0e04d80b04a60303db1b012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t414.length) := [(0x1fce0e202eed421c140,0,13),(0x5c37736a801eac712fc,3,15),(0x32fc972a5d142c60444,3,18),(0x24c8b05c8f2a4404f54,11,18),(0xc1ff23e300b749a914,11,33),(0x87273c08d31d93de54,11,43),(0x44899180df4105d96c4,11,48),(0x1d23d862189e557a5c,13,13),(0x7021f14d1aa7035a4c,13,35),(0x49f7e597866644e0566,13,55),(0x1907df564d037f0070,13,59),(0xd8edde27650839f590,15,15),(0x6c3000174d4e22474c,15,36),(0x3491e9fee295bc9126,15,54),(0x4352cd07552930a4b46,15,59),(0x1261cd774c023dfb9ac,16,34),(0x1580d8c6016360f047a,17,60),(0x4b613cdf6053f207c50,18,35),(0xdc160815fca52f6950,18,49),(0x1f255ff7ddf5c899344,18,60),(0x63d6815b0e1c267e8e4,20,35),(0x4473c25177bf867faba,20,60),(0x1ffe8b1a8051dcfa718,21,35),(0x1db0a852920835f12aa,23,46),(0x331f092b2dac695383a,23,60),(0x248a697d17b95adad0c,26,59),(0x19a7e15501dad99b3ae,26,60),(0x19866ea9e840f748b24,27,58),(0xb00a0f7669abf1298a0,28,36),(0x12ef12064e4708318f0,30,58),(0x37e945fc362f0856108,31,31),(0x63e497c766b29bd0b22,31,47),(0xb475c05227cfcda44,31,51),(0x4ccd66893bb6877a3ea,31,57),(0x1a39d519476ef0480a6,31,58),(0x36dec304e7fb2d34f9c,32,36),(0xbfeeb742da124db32,32,39),(0x49e49d6a1c5a2c8d4e,32,52),(0x33c352427f5a2750f6e,32,60),(0xfee47ef17425f88ac,33,60),(0x371362e0997d5f8c7e0,34,37),(0x3e74bfc7a84a053534,34,39),(0x2b555427fc662b6682,34,41),(0x2292b7b0d50b8180636,34,54),(0xa6ac31de018d2967ec,35,38),(0x470ac58d4f93a31f6,35,41),(0x4d3d8293abd6a9e9de,35,42),(0x22ee5d9896bbb68326a,35,44),(0x38ca4fd2578fe44aa56,35,52),(0x6d9edd8875893dd968,36,43),(0xc0dbf8866b5a4b84e68,36,53),(0x36a6196d704513d7d9e,37,47),(0x18b1296a86a8d086d41,37,55),(0x5124cb67406f41949,38,60),(0x1d7402507a2002bb,39,47),(0x199d093b23d966bf1,39,60),(0x3e750376b6423c7eff,41,60),(0x120ae98bac30c9cd3b,43,45),(0x397f05474440298b0d,43,57),(0x1345af08643e33f349,43,58),(0x5705ff52bb69fe6da5b,44,44),(0xab66c22d5828e5d8b4,46,46),(0x9b4080cba8d95bd0425,47,47),(0x711f58f716476e31937,47,58),(0x16f3bdadf981b06e5d1,48,52),(0xd958bd7e173934c8b7,49,53),(0x4232d07fb8d37f2328c,52,59),(0x77045ea0b6d40d6221,53,54),(0x8b131d25a902598c9c,53,59),(0x39d7b6990d7fe303e5e,55,59)]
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
theorem conclusion : AffineWireTree.Solves t414 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N414

namespace W113Vega13.C04.N416
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t416.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x109321e2c4824c249c4a,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020b04]⟩,⟨2,0x111788f51680d794f533a,0x2000100110100,[.raw 2 0x3fdf5df 12 0x12d02013d013c0132020b08]⟩,⟨2,0x1162a0c383911e7cd794c,0x1001010200110,[.raw 2 0x1f77fd7 38 0x1af3d02f73a7d39193801af35072b012a012703f4236422018c1f01fa0b02de19013c020004]⟩,⟨2,0x27b9c8c205c9a3a1819e,0x111011020011,[.raw 2 0x3575ff5 8 0x133020b04012c02]⟩,⟨2,0x30cc2fdde556bd039784,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,0x4a9d72f2269a8486b84c,0x1021010000111,[.raw 2 0x1f77fd5 6 0x13202013c02]⟩,⟨2,0x207e4f8915dd5fa35fec,0x111001020011,[.raw 2 0x357dff5 10 0x137020b04012c020704]⟩,⟨2,0x67291e33e4fb88bcd7d4,0x1100100121100,[.raw 2 0x17df75f 8 0x12c020b04013302]⟩,⟨2,0x5bedd1ecd834af9c0ee,0x1001010121100,[.raw 2 0x1f7775f 12 0x13502030401370224020b06]⟩,⟨2,0x25f699814bc4b539d8d2,0x1100110121100,[.raw 2 0x17d775f 10 0x12c020b020706013702]⟩,⟨2,0x5052af31bdc0d21dae50,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13102053b0538052d0a22061f021b020d0f0f]⟩,⟨2,0xb349779c3e6ddbd35aa2,0x1001001010021,[.raw 2 0x1f7ddfd 27 0x13402143c1939192e012b6e22141f0e1e021d020f320b0a035517]⟩,⟨2,0x3588f9f3fb3eaec6568,0x110211000110,[.raw 2 0x35f5fd7 8 0x138020131020004]⟩,⟨2,0x366fa26318bd62eff554,0x110211000111,[.raw 2 0x35f5fd5 19 0x53b0538052d0a22061f021b020d0f0f013102]⟩,⟨2,0x1cb7912ca26bd3a6e5be,0x2101111000,[.raw 2 0x3fdd57f 8 0x12f020132020b04]⟩,⟨2,0x1662b58bb8e2ffb0aab8,0x1101010121100,[.raw 2 0x177775f 12 0x135020b0203060137022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t416.length) := [(0x1bf1712c906c4de5e41a8,0,15),(0x12b883acf6dbd3b3fb0c2,11,43),(0x438ab04014ca2c39ce38,13,13),(0x5ed9637a50c1f5068f6a,13,48),(0x4547c816c1a43501d392,13,49),(0x499e28f015831b18029a,13,50),(0x273e4b31cb7675788996,13,55),(0x131bac20e125b77b33ca4,13,61),(0x199e4d3849499f89354,14,43),(0x23e6eb7e3c083e3901a6,14,44),(0x3fbc971de576bd02ce14,15,15),(0x13881c5fd9cd6fe3e8a,15,44),(0xb795d547a259b1940792,15,48),(0x23a2283de57b7c0cb86e,15,50),(0x71239de2bba4210eb794,16,50),(0xb83e8930fb27369ab69a,16,53),(0x7f1405550d3efd8f4e5e,16,57),(0x845378ee2c78b505f2a,18,53),(0x155fa6b3738b80cbad68c,20,35),(0x16e8d811ef5245eaa7bc4,22,35),(0xb2e8d5b1ce2c0e43e3c,22,45),(0x5c43f62e0c04e916b6ce,22,61),(0x19018813dc01e21f1e984,23,34),(0x5c7d1e6ecc995f778d24,23,35),(0x10716389d5f09ab7189e8,24,35),(0x26dd24c77b34ae17b23e4,24,36),(0x17ca5996d8da6889b4fec,24,58),(0xb4a434b1bf794cd224bc,26,34),(0x905e259c4fe26c5f426e,26,45),(0x2e10a7b5d3925383d405c,26,61),(0x446813b4536ddb5835e1c,27,36),(0x1dbd6adf6c355b1667330,27,58),(0x2496f4645e7b72a46a838,28,36),(0x136ae8f320dfb9832aa48,28,61),(0x1977a9d3a78ed00319ec,29,29),(0x2e955cc3a1b3593df12,29,55),(0xecdb63107607951722e,29,58),(0x11ee6ce8c6e3926e0f9f0,30,31),(0x2f287801414e0483da06,30,53),(0x747fe80c917c5311e438,31,31),(0x28e24ae6ec6c2a22bc48,31,32),(0xcbaff57caf4ba3fcdbcc,31,40),(0x12a0ae53c50a6d5e92be,31,42),(0x2cfa640439e7bf07963e,31,43),(0x1f66ba3cfb749401e6b7c,31,45),(0x7bca2c0bfb7b274e40d2,31,51),(0x18dc1a0cbe1169f3cf0a6,31,53),(0xb2188bb27ef1099f1852,32,45),(0x66549b9393c9070c0d70,33,34),(0x38e1f373553f094c6c12c,33,35),(0x467540b07b4a5e6afe3e,34,38),(0x53513455db319b87d238,34,41),(0x59944ff04bc06440dda2,34,42),(0x97da7e9904e204ad992,34,43),(0x5b97ae5aeb16673bf744,35,38),(0x2e31c3fbe29ff7e196f2,35,42),(0x8c78a661bd52b048cb1e,35,43),(0x6f87231b3397b0c90634,36,43),(0x3da20f94e30817c1a427,38,61),(0x11d1ed0d1959b1ef08b0,39,53),(0x44442345c96a018a0c3e,41,53),(0x43a47f40ba43e289ec06,41,55),(0x2a2994b9f1461318d2aa,41,61),(0x1116d0062bdf4829305,43,43),(0x3d463ad82f5e16fa840,43,45),(0x65587526634fbc0e3f3a,43,57),(0x9910355a8df2ef39d0d3,43,58),(0x7371800ec3bbeba642c9,43,61),(0x4fcea9056c43ecfbf0e41,44,45),(0x9962efb18f4cea0e69ba,45,45),(0x1977f359209ea92a56b79,45,59),(0x65c3f11255ff8d1cdbe8,47,47),(0x2292875ad7fca6f15e034,47,56),(0x4cd266c1d8cd474f3f4ba,47,58),(0x261f85655b2bc3aace5f2,50,54)]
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
theorem conclusion : AffineWireTree.Solves t416 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N416

namespace W113Vega13.C04.N417
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t417
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t417.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x12fd5d65,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020b04]⟩,⟨2,0x134eaf6,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,0x26d5fdd,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,0xc3731,0x1000110120100,[.raw 2 0x1fd77df 12 0x12d0207040137020b020306]⟩,⟨2,0xc80b0d,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040137020b04]⟩,⟨2,0x6b43086,0x1001200110000,[.raw 2 0x1f7f5ff 25 0x13a02012a0329012703261e2101921f1e1a0a160a1202d413]⟩,⟨2,0x29a4cf9,0x1001200110001,[.raw 2 0x1f7f5fd 10 0x13a0200040138020304]⟩,⟨2,0x36b9d33,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102053d0a24041f021b0219020e0f0d]⟩,⟨2,0x123a94d,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1320224022306012f020b04]⟩,⟨2,0x1c251c2,0x1001010120100,[.raw 2 0x1f777df 12 0x1350201370224020b020308]⟩,⟨2,0x4b85a15,0x1001001020011,[.raw 2 0x1f7dff5 10 0x13402013d0207020306]⟩,⟨2,0x77b65a,0x1001001010021,[.raw 2 0x1f7ddfd 27 0x13402143c1939192e012b6e22141f0e1e021d020f320b0a035517]⟩,⟨2,0x3883153,0x1001001011021,[.raw 2 0x1f7dd7d 10 0x1340203040138022204]⟩,⟨2,0x5b4069d,0x110211000110,[.raw 2 0x35f5fd7 8 0x138020131020004]⟩,⟨2,0x237191f,0x110211001110,[.raw 2 0x35f5f57 10 0x138020304013a020004]⟩,⟨2,0x72b99d,0x110211000111,[.raw 2 0x35f5fd5 17 0x53d0a24041f021b0219020e0f0d013102]⟩,⟨2,0x15a5e05,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13902240223060128020b04]⟩,⟨2,0xcb954a,0x110110121100,[.raw 2 0x35d775f 10 0x13d0207020306013402]⟩,⟨2,0x14abb5f,0x1021010000111,[.raw 2 0x1f77fd5 6 0x13202013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t417.length) := [(0x6c0bf,0,0),(0xd85c9,0,1),(0xd87ea,0,2),(0xd85b2,0,3),(0xd841a,0,4),(0xd8714,0,5),(0xd88a2,0,6),(0xd81f6,0,7),(0xd8731,0,8),(0xd8478,0,9),(0xd8218,0,10),(0xd8637,0,11),(0xd82e5,0,12),(0xa50192ec,0,49),(0x6c22b,1,1),(0xd857d,1,2),(0xd8597,1,3),(0xd84b3,1,4),(0xd885a,1,5),(0xd87c3,1,6),(0xd896b,1,7),(0xd880f,1,8),(0xd8423,1,9),(0xd82df,1,10),(0xd8352,1,11),(0xd82ce,1,12),(0x6c297,2,2),(0xd85b8,2,3),(0xd8800,2,4),(0xd82f0,2,5),(0xd821b,2,6),(0xd8420,2,7),(0xd82a2,2,8),(0xd8710,2,9),(0xd8b86,2,10),(0xd8749,2,11),(0xd8a69,2,12),(0x6c2e4,3,3),(0xd85c2,3,4),(0xd8596,3,5),(0xd85d2,3,6),(0xd8594,3,7),(0xd85b2,3,8),(0xd85af,3,9),(0xd85bc,3,10),(0xd85c2,3,11),(0xd85b2,3,12),(0x6ada8f0,3,15),(0x136aa5a3,3,22),(0x2eef866,3,23),(0x78e04cc,3,30),(0x5225235,3,31),(0xbab780c5,3,44),(0x6c299,4,4),(0xd862f,4,5),(0xd86ce,4,6),(0xd83d2,4,7),(0xd8655,4,8),(0xd84a1,4,9),(0xd8432,4,10),(0xd85bb,4,11),(0xd84c7,4,12),(0x6c205,5,5),(0xd83b4,5,6),(0xd8718,5,7),(0xd841e,5,8),(0xd87c3,5,9),(0xd87df,5,10),(0xd868f,5,11),(0xd876a,5,12),(0x6c148,6,6),(0xd8786,6,7),(0xd83bf,6,8),(0xd884f,6,9),(0xd88ad,6,10),(0xd8706,6,11),(0xd8912,6,12),(0x6c1f6,7,7),(0xd870d,7,8),(0xd8668,7,9),(0xd824c,7,10),(0xd8663,7,11),(0xd8269,7,12),(0x2775e52a,7,31),(0x171d9491,7,51),(0x329fb01,7,55),(0x14cf89a8,7,60),(0x6c217,8,8),(0xd87dd,8,9),(0xd87fb,8,10),(0xd86b9,8,11),(0xd879b,8,12),(0x6c1f1,9,9),(0xd82a8,9,10),(0xd8427,9,11),(0xd8276,9,12),(0x6c092,10,10),(0xd84fb,10,11),(0xd82f3,10,12),(0x6c21f,11,11),(0xd8488,11,12),(0xdabc75c,11,29),(0x6d2e140,11,31),(0x99e2a906,11,36),(0x166f7c39,11,49),(0x1375d29e,11,52),(0x6953297e,11,58),(0x1298e3e3,11,60),(0x6c139,12,12),(0x27667b10,13,35),(0x24de8e3,13,55),(0x6218b8ec,14,34),(0x11632c50,14,35),(0x10b4564,15,35),(0x2d164dff,16,35),(0x1385b56,16,43),(0xea81ace,19,35),(0x37d4d75,21,35),(0x1f0143,22,43),(0xc984ad9,26,35),(0xf322e48,27,35),(0x23cb07e6,28,58),(0x1b2fe2c9,31,34),(0x4146844,31,35),(0x341d74db,31,36),(0x27c1e3f,31,43),(0x126d6a5f,31,51),(0x2c08e5bb,31,61),(0x1b59cb73,32,34),(0x415d43a3,33,35),(0x98cae5,34,39),(0x3ed987c9,34,44),(0x1696fc41,34,48),(0x85b43022,34,59),(0x158a07f,36,43),(0xe345c0e,36,53),(0x7f7134e1,36,55),(0xc9013a1,36,61),(0x6c2d76,37,43),(0xe29bb09,37,55),(0x3229447,40,58),(0xeaa10,43,54),(0x19bc2dc,43,57),(0x587249b,43,58),(0x12c4232,43,59),(0xb695311,47,59),(0x8d9b3bb,48,55),(0x354ac7ff,49,61),(0xc191684,52,52),(0x219c85cd,52,55),(0x5bc64233,53,54),(0x8bf39165,53,58),(0x3f3b931,54,61),(0x1fd185d,55,59),(0x33234ed,57,61),(0x5c8f0b7,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xc70bb,![4,-26,40,0,8,-9,-11,-27,-9,-12,12,5,22]),(0xc5da0,![29,21,-30,0,14,-24,-35,11,-24,24,40,13,36]),(65959,![37,-34,1,0,9,8,3,40,8,-17,14,-27,-6]),(0x9111cef,![0,2,-4,0,0,0,1,1,0,1,2,0,-2]),(0x2023fa,![4,-18,40,0,-2,3,-14,-9,3,-11,-17,1,16]),(0xc3fc0,![20,-13,-3,0,5,-11,-8,40,-11,7,10,0,23]),(0x5e6b362,![0,2,-1,0,2,-4,3,-3,-4,3,-3,1,4])]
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
theorem conclusion : AffineWireTree.Solves t417 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N417

namespace W113Vega13.C04.N418
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t418
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t418.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x37cfe,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020b04]⟩,⟨2,0x36804,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102052d0a240a23041f041b020d0f0d]⟩,⟨2,11216,0x1012010000110,[.raw 2 0x1df7fd7 8 0x139020128020b04]⟩,⟨2,71025,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,21060,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,936,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040137020b04]⟩,⟨2,0x2bc2f,0x110211000111,[.raw 2 0x35f5fd5 17 0x52d0a240a23041f041b020d0f0d013102]⟩,⟨2,45534,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13902240223020b08012802]⟩,⟨2,29635,0x1110010200111,[.raw 2 0x15f7fd5 12 0x13202240223020b08012f02]⟩,⟨2,487,0x1001010121100,[.raw 2 0x1f7775f 12 0x13502030401370224020b06]⟩,⟨2,0x2e259,0x1001001010021,[.raw 2 0x1f7ddfd 28 0x1340201963b012b012901fa22461e141c0a1b141a14100a0f02de15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t418.length) := [(8356,0,0),(16727,0,1),(16759,0,2),(16743,0,3),(16748,0,4),(16726,0,5),(16735,0,6),(0x3b15fc,0,7),(16742,0,8),(16738,0,9),(16728,0,10),(16744,0,11),(16715,0,12),(0x110374,0,13),(0x58580,0,14),(0x8ab21,0,15),(0x8200a4,0,36),(0x6c8cc,0,37),(0xcf1e8,0,50),(0x1e7c8,0,54),(8367,1,1),(16931,1,2),(16691,1,3),(16506,1,4),(16946,1,5),(16830,1,6),(16412,1,7),(16898,1,8),(16695,1,9),(16224,1,10),(16784,1,11),(16689,1,12),(8258,2,2),(16614,2,3),(16613,2,4),(17001,2,5),(16979,2,6),(16865,2,7),(16961,2,8),(16568,2,9),(16189,2,10),(16601,2,11),(16384,2,12),(8388,3,3),(16837,3,4),(16653,3,5),(16697,3,6),(16835,3,7),(16669,3,8),(16750,3,9),(16977,3,10),(0x3c117b,3,11),(16770,3,12),(0x4f43ad,3,44),(0x376a7,3,45),(0xa6cc2,3,49),(0x188c22,3,52),(0x1bc8ea,3,57),(8573,4,4),(16411,4,5),(16511,4,6),(16928,4,7),(16425,4,8),(16874,4,9),(17550,4,10),(16666,4,11),(17023,4,12),(8407,5,5),(16793,5,6),(16457,5,7),(16836,5,8),(16701,5,9),(16310,5,10),(16863,5,11),(16637,5,12),(8397,6,6),(16492,6,7),(16808,6,8),(16716,6,9),(16434,6,10),(16886,6,11),(16662,6,12),(8229,7,7),(16499,7,8),(16935,7,9),(17326,7,10),(16904,7,11),(17125,7,12),(0x6903a,7,50),(0x130b0a,7,55),(8421,8,8),(16702,8,9),(16318,8,10),(16867,8,11),(16671,8,12),(8379,9,9),(16905,9,10),(16667,9,11),(16735,9,12),(9057,10,10),(16466,10,11),(17107,10,12),(0x1d0ade,10,52),(0x2d2d33,10,59),(0x124b25,11,11),(16549,11,12),(0xab04f,11,52),(0xcde37,11,59),(8350,12,12),(0x1968f7,12,59),(0x5cbc6,13,35),(0x4b6c6,13,52),(0x42a30,13,55),(0xc7ce2,14,34),(0xcb7fa,14,35),(0x1f325,14,55),(0x114269,14,59),(0x47bc9,15,35),(0xb8d3b,16,35),(0x2cbea,18,35),(0x82c35,19,35),(0x9e78c,22,35),(0xc62d3,23,35),(80140,25,55),(0x24ee7,27,35),(5252,28,45),(0xdbe66,28,58),(0x89865,31,34),(0x62c54,31,35),(0xb5389,31,36),(0xb24b1,31,40),(6347,31,43),(45153,31,51),(0xde96b,31,55),(0xf6b76,31,59),(0x596c8,32,58),(0x1a1df,32,59),(0x1dcc82,33,35),(0xb9f13,34,57),(0xd7338,35,50),(39405,36,40),(24549,36,43),(0x3f638,36,51),(0x285184,36,53),(0x7bc9a,36,55),(0x42e7db,36,59),(44652,43,45),(19660,43,54),(18300,43,57),(37831,43,58),(15919,43,59),(0x138907,44,48),(0x682c5,44,57),(3387,48,49),(0x1a957a,48,52),(0xdfac3,48,59),(0xeda6a,49,53),(0xae946,49,57),(34742,51,57),(0x55a89,52,57),(0x1b3fa,53,54),(0x172ab9,53,57),(0x6392c,53,58),(0x403ad,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1052,![0,11,-34,-3,9,10,13,40,10,-11,-9,-19,-25]),(1022,![0,13,12,-6,-22,13,10,-14,13,-5,-40,6,-12]),(55910,![0,3,-4,0,0,0,-2,-1,0,4,0,3,-1]),(10664,![0,0,1,-2,-1,1,-4,2,1,2,-1,-2,1])]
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
theorem conclusion : AffineWireTree.Solves t418 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N418

namespace W113Vega13.C04.N419
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t419
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t419.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x635bd,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020b04]⟩,⟨2,97821,0x1001200111001,[.raw 2 0x1f7f57d 10 0x1390132013106013802]⟩,⟨2,0x304a6,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102052d0a240a23041f041b020d0f0d]⟩,⟨2,0x1ac80,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,0x1d545,0x1001001010021,[.raw 2 0x1f7ddfd 10 0x1340201380222020306]⟩,⟨2,30751,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1320224020b06012f02]⟩,⟨2,23159,0x110211000110,[.raw 2 0x35f5fd7 10 0x1380201390132013106]⟩,⟨2,13670,0x111011020011,[.raw 2 0x3575ff5 8 0x133020b04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t419.length) := [(790,0,0),(1338,0,1),(818,0,2),(1719,0,3),(1803,0,4),(2140,0,5),(1882,0,6),(2253,0,7),(2122,0,8),(2030,0,9),(1685,0,10),(2012,0,11),(1168,0,12),(0x222cb5,0,49),(0x5ce14,0,57),(1478,1,1),(394,1,2),(1692,1,3),(1451,1,4),(1530,1,5),(1806,1,6),(2091,1,7),(1537,1,8),(2957,1,9),(1389,1,10),(2462,1,11),(2012,1,12),(1754,2,2),(2052,2,3),(1365,2,4),(2158,2,5),(1645,2,6),(1005,2,7),(2168,2,8),(855,2,9),(2725,2,10),(142,2,11),(2598,2,12),(840,3,3),(1765,3,4),(1710,3,5),(1609,3,6),(1465,3,7),(1708,3,8),(1475,3,9),(0x2cef9,3,10),(1627,3,11),(1645,3,12),(0x21f6d7,3,14),(0xece89,3,18),(0x2fd1e,3,22),(0x539422,3,35),(0xef5854,3,36),(0x7fd2a,3,37),(0x5d841c,3,49),(0x260c0b,3,54),(711,4,4),(2182,4,5),(1900,4,6),(2124,4,7),(2165,4,8),(1241,4,9),(2324,4,10),(2475,4,11),(737,4,12),(703,5,5),(1601,5,6),(1671,5,7),(1423,5,8),(1742,5,9),(962,5,10),(1113,5,11),(2362,5,12),(852,6,6),(1774,6,7),(1591,6,8),(1875,6,9),(1599,6,10),(1504,6,11),(1549,6,12),(1683,7,7),(1689,7,8),(2298,7,9),(564,7,10),(1249,7,11),(1247,7,12),(708,8,8),(1707,8,9),(972,8,10),(1112,8,11),(2322,8,12),(752,9,9),(2217,9,10),(2779,9,11),(385,9,12),(197,10,10),(1999,10,11),(2963,10,12),(1234,11,11),(2238,11,12),(0xd5a03,11,36),(0xd84b0,11,45),(0x5b1f3,11,49),(0x17f545,11,54),(0x1ad9ed,11,55),(89,12,12),(5238,13,35),(0x2f8b8,13,55),(75324,13,57),(0x1299d1,14,34),(0xcd875,14,35),(0xab3f6,14,53),(0x22046,15,31),(0x139a10,15,35),(0x5791e,17,35),(52490,18,55),(0x281f8,22,53),(9679,23,57),(63983,24,35),(0x5efd9,25,55),(0x97259,26,35),(0x9d49c,28,34),(0x1a283,28,36),(0x52551,28,49),(63033,28,54),(42859,29,34),(40700,31,34),(59622,31,43),(85520,31,44),(0x52ec2,31,45),(0x7430a,31,51),(26436,31,54),(8668,31,55),(0x8da8b,31,57),(0x30d62f,34,36),(12249,34,39),(67159,34,42),(8377,34,48),(0x3bc98,34,55),(79124,35,43),(51853,35,48),(0x2c013f,35,52),(0x1a6c4c,35,53),(0x53aef7,36,53),(0x13c4df,36,55),(0x103293,36,57),(26231,37,43),(62027,37,55),(0x9920d,37,57),(98,39,43),(55191,43,45),(0x1c081,43,49),(19453,43,54),(0x3e8c6,45,50),(0x3d64c,45,53),(81438,46,55),(0x1dad2,48,55),(0x477a4b,49,53),(0xfeafe,49,55),(0xed23b,49,57),(0x527f8,50,57),(78600,53,54),(0x34bce,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(20,![4,-27,40,5,12,-12,-12,-39,-12,-14,16,18,27]),(620,![31,29,-40,3,16,-13,-26,-3,-13,14,0,39,28]),(419,![10,-7,12,1,10,-13,14,21,-13,0,-40,-11,25]),(1704,![12,-9,40,3,5,-13,-14,-28,-13,-5,-25,20,27]),(1151,![40,2,-26,5,20,-13,-10,10,-13,-2,20,1,27]),(321,![14,-20,22,1,5,7,0,40,7,-20,-18,-29,1]),(86431,![1,2,-4,-1,1,-1,1,3,-1,2,0,1,-1]),(676,![9,17,-40,-5,8,-6,9,31,-6,20,2,15,-15]),(2087,![0,10,14,-1,-27,13,7,16,13,-35,20,17,-40]),(91167,![1,3,4,-1,-3,-4,-2,4,-4,1,4,-3,3])]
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
theorem conclusion : AffineWireTree.Solves t419 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N419

namespace W113Vega13.C04.N421
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t421
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t421.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x85a9a862cba1df1662,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102052d0a240a23041f041b020d0f0d]⟩,⟨2,0xafd43961dd39f16b12,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020b04]⟩,⟨2,0x48f3d73a017da865ca,0x1000100110200,[.raw 2 0x1fdf5ff 28 0x12d02643719367d32192f0127042601962332223c1f01c803019615]⟩,⟨2,0x5a670dd377831b365c,0x101001020011,[.raw 2 0x377dff5 10 0x13702012c020a020706]⟩,⟨2,0x650329fa11691fc2da,0x2101111000,[.raw 2 0x3fdd57f 8 0x12f020132020b04]⟩,⟨2,0x10656847328ee4eafe,0x1101211000,[.raw 2 0x3f5dd7f 12 0x12f02013202240223020b08]⟩,⟨2,0x800b8e0cb3cbb418d8,0x101001010021,[.raw 2 0x377ddfd 21 0x137021932192e012b012764243223320a32033211]⟩,⟨2,0x20f7b9c1bfa3490470,0x100101111200,[.raw 2 0x37dd57f 17 0x1936012b0126322432233203190d013202]⟩,⟨2,0x1cf68eae51e468c5b4,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,0x19bbd339a5c77bea68,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,0x1ad8a337db756da1e,0x1011010000211,[.raw 2 0x1d77ff5 17 0x132021936012b0126322432233203190d]⟩,⟨2,0x1ea418e1cf9bbf9fd2,0x110211000111,[.raw 2 0x35f5fd5 17 0x52d0a240a23041f041b020d0f0d013102]⟩,⟨2,0x19bbd339a5c77bea68,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1320224020b06012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t421.length) := [(0x5473a578e3340e21690,3,13),(0x2463501888b8a2c4490,3,15),(0x95e525c9c54f798176,3,45),(0x631aa4067a6ee32c552,3,48),(0x2abaa325c20329a6044,11,52),(0x190c4f7432399eafa8,13,13),(0x13130cdc88dd652a730,13,35),(0x653b9e8cc8f5cf587a,13,51),(0x445ba6213e991ebd12,13,52),(0x2ada5289df8fa7f1ac,14,35),(0xf2dcdc1b6f7d57206a,14,45),(0x3fb80db6965d5121ce,14,52),(0x25e0f7d4c391dd46284,15,35),(0x2c900aaa92fee71cf94,15,36),(0x13f3801b8ac36ddefe,15,44),(0x19cc0d351aa60f49c94,15,54),(0x534fe54e2a72f11123c,16,35),(0x42af8157e53d7eb808,18,49),(0x65d0003565984ea5c,21,50),(0x6099277f0d261eaec8,22,22),(0x80ce62a9d3d58d7c0,22,31),(0x60c0046b722fd9828,22,43),(0x11e8b6757ebaeda975c,22,47),(0x24c2e62ebd8e952b7e,22,50),(0x5ec418ec1291b4f9ee,23,49),(0x346e4366a81985a81e,23,50),(0xa29227546739222e22,24,49),(0xdc6737364c1c2007fa,25,54),(0x3e646b03a8378acb130,26,35),(0x279255f060b530ccbb4,26,36),(0x79ac36916d7e82925c,27,35),(0x212afbfddf9a1b9fe40,27,36),(0x27ddd4a3572b134610,28,34),(0x13d307f0def6920aa68,28,36),(0x1daceabdd9c6a9b0a10,29,34),(0x14ec21215e599f11cc0,29,35),(0x5168e5af6ba729928c,29,36),(0x85f5f1c790f9d9a12e,29,54),(0xeca05dfd178c404c14,30,36),(0x8a57f8376ba1a61a98,31,31),(0x26c53f9cc95117144c0,31,34),(0x372eea15a2bb34fbb9c,31,36),(0x73ca54faed8e89fc6,31,43),(0x1097f90ad1dfcda27b2,31,47),(0xa8d7aaf158984cdd5e,32,54),(0x94d81da3aa490d4450,33,35),(0x2af0f835b449a331764,34,34),(0xde0935881b6bb8d608,34,40),(0x2e56f5449bc07fb2ac6,34,51),(0x810aae68811e44d83ca,35,48),(0x3d50dd5bb1d3ecbfc,36,41),(0x2bc514f8ca84f4d6370,36,46),(0x15988fe5d8a82691828,36,51),(0xa74dd3f4c3f6f5c8f82,36,55),(0x1e28f85050c5f010fa4,37,51),(0x1ca2b4502ad16ce7a0,38,45),(0x11aadf9d8e5ad561a,39,43),(0x6713146bf630d374f,39,50),(0x485d687b4bec2757b,41,51),(0xa80c59ead8b3d2287,41,54),(0x5cfffe08d3a858b2,43,43),(0x182bfad9b27a0684e4,43,49),(0x24affd350b195e11ec,43,54),(0x321c14e1054e19d5277,44,44),(0x38e3004b996e907323,44,48),(0xcdfffdc689a710286d,46,54),(0x3f6a1d643327e4da885,47,47),(0x2ceea1e062b19974f4,47,50),(0x14d330c2d5f590e3e7c,49,54),(0x2153d37a42faf096654,50,53),(0xa3cb0ec78866072da6,51,51),(0x281b9ead4a657c7f619,51,54),(0x3068f5466ef82762832,52,55),(0x806bdd38d9a65d74ba,55,55)]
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
theorem conclusion : AffineWireTree.Solves t421 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N421

namespace W113Vega13.C04.N422
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t422
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t422.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3010b89d2126e741fc1e6,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x134020137020b04]⟩,⟨2,0x5dcc551e78ad20dd7910,0x2101001010011,[.raw 2 0x377ddf5 8 0x134020b04013702]⟩,⟨2,0x11018a009f22f0bcea216,0x101201010011,[.raw 2 0x377ddf5 23 0x14360f31052e012b081f0a1d08190212280b2d13013702]⟩,⟨2,0x1ab3f9902d413f37681d6,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020b04]⟩,⟨2,0x15287c27df890bf4af042,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102052d0a240a23041f041b020d0f0d]⟩,⟨2,0x154b7357a759204d1470a,0x2101111000,[.raw 2 0x3fdd57f 8 0x12f020132020b04]⟩,⟨2,0x1d9ef9abd9ade24bdd6a,0x1201111000,[.raw 2 0x3f7d57f 10 0x12f0201320224020b06]⟩,⟨2,0x11ae8ee6cae5b3f9a6110,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12d020133020b020306]⟩,⟨2,0x2589fc68ed70d495c3f0,0x2110110101100,[.raw 2 0x35d775f 8 0x137020b04013402]⟩,⟨2,0xd0a7049f48c09285ed5c,0x100101110200,[.raw 2 0x37dd5ff 17 0x1936012b012632243223190b0132020304]⟩,⟨2,0x5cd896c38ffdcfdfcb58,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1320224020b06012f02]⟩,⟨2,0x54597d18e508c1ecb3da,0x102101010001,[.raw 2 0x37dddfd 33 0x1360219377d3301af327d31052b0627042602ac2332221416281002de0302f719]⟩,⟨2,0x18e0a006d21cb4509c16,0x101101020001,[.raw 2 0x375dffd 27 0x1360219370f341e330f31022b1e2446230210100f080d46033717]⟩,⟨2,0x13522c7234a5e304ec02,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1320224022306012f020b04]⟩,⟨2,0x437ffffc794d3156f6a0,0x1110010200111,[.raw 2 0x15f7fd5 12 0x13202240223020b08012f02]⟩,⟨2,0x84d44c8797a29b8a8ba,0x1010010100112,[.raw 2 0x1df77d7 12 0x13202240223060136020304]⟩,⟨2,0x8da73063767a272b2c4,0x110211000111,[.raw 2 0x35f5fd5 17 0x52d0a240a23041f041b020d0f0d013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t422.length) := [(0x23d52fd1ccfe6faed44fc,0,15),(0x41e68ea8b6408873a6d18,0,26),(0x23446af0d4c989e78d8c4,3,15),(0x6ea12952b7b4357019d14,3,18),(0x16cbcc8b845c70f91f95c,3,19),(0x6cfb56a7f5632f72ddd4,3,33),(0xb49f6ba02345dc33b972,3,41),(0xa6d2800292d85c36d5724,13,35),(0xa8b9b208ee880198af7c,14,45),(0x5606d80c417944e96569c,14,52),(0xc1c81c95b149700f9bd0,15,15),(0xbbb11fc3c7779bbbe4fc,15,35),(0x2f48ac9e975161c539404,15,55),(0x66e7851a16b07ca5e4530,16,34),(0xcb570d182c0591dcd95c,21,49),(0xa7c1a1e98702196b288e,21,52),(0x69374c7d9567752e11250,22,34),(0x15f8fae1e34e7abb731e2,22,49),(0x1813369e5714b194dc22e,23,52),(0x34343043960ae0ac0deb2,23,54),(0xcf820cec07ebbf2be2d28,24,35),(0x5c6018c5b0fc162db535c,24,54),(0x510a1867dad77af3b503a,24,55),(0xaf3ec056439de2434e8c,25,31),(0x2a9a16f7f220da48c6652,25,52),(0x53fbe46a819a8cd33870,26,35),(0x368be4a1f45b7d6629c94,28,36),(0x11a55861be2b358bf3d5c,29,31),(0x1070fd6e8fec829adee0,29,51),(0x46456272eac751b6d92cc,30,36),(0x9eae9f75ba3114d15bac,31,31),(0x1820073344c7a2a8bf24c,31,34),(0xb91b0f8c32b1955af0de0,31,36),(0x5bcfbc51c1683f13bad0,31,43),(0xb983fb453e171b2f7aa8,31,46),(0x2920a659025f5ea0ce42e,31,51),(0x1a763d1a6078d24132b02,32,44),(0x4ac8bb28d1e5452c6926,32,45),(0x41c3f5ba3fb20a6b7b80,32,49),(0x1c4d0227e32c86dcc2d2a,32,50),(0x4b1549423ab4bbfeee4b8,32,54),(0x1faef384f38baf674c1b2,32,55),(0xfc0ff0ca57f0a1cf151cc,33,35),(0x6672471b67727f14a83e2,33,54),(0xd987553444ca4d562006,34,42),(0x6455736f40699f881360,35,41),(0xfa78f3b9838bbc02a71e,35,42),(0x1b59a6da8ca3cd55fc5e6,35,43),(0x51b0fd042df6641f1e90,35,48),(0x1c32e09cd6c1b3f1e1b4,36,38),(0x5ea3a2d27dc4792503cbb,37,51),(0x3dad9795b397043e336d,38,52),(0x71da2aea067197349151,38,54),(0x3c3e74b8a88dd2159bcb,38,55),(0xa8b24d1bd5f781a2b83,39,43),(0x14af16488bfad248f0e6,39,49),(0x28b33fef9016baeb0efd,41,51),(0x111f39f5e8722167abd72,41,54),(0x1d1a9036ab0820fdb5ed,42,51),(0x165731ba1c0a29a468db,42,54),(0x56e56aac88e3f73ad22,43,43),(0x379320aa00db107754b7,43,49),(0xd9e0da9628deeef0aa06,43,52),(0x1e411ea98df97681c9891,43,54),(0x1b85ba5e511d2a06e27db,43,55),(0x6a96e3a6c2d073a85be65,44,44),(0x4b454e670b7cec09bc534,45,53),(0x28c34b3a66b7954b3e5b0,45,54),(0xa03b178f8a97f8e50275a,47,47),(0x687cd3e62d7be60435880,47,51),(0x14edd09654db63383e4f6,47,52),(0x986da0bec3ac23a01e8ef,51,55),(0xdf9988e7b483ab60efb4,53,55),(0x1d81e35b6ab8ee9ace97,54,54)]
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
theorem conclusion : AffineWireTree.Solves t422 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N422

namespace W113Vega13.C04.N424
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t424
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t424.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x65797,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020b04]⟩,⟨2,94341,0x1000210110100,[.raw 2 0x1ff75df 10 0x12d0207040135020904]⟩,⟨2,64457,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,65350,0x1001010110021,[.raw 2 0x1f775fd 15 0x13402220207061935012b01261907]⟩,⟨2,8169,0x1001010121100,[.raw 2 0x1f7775f 12 0x1360201350133012d020b08]⟩,⟨2,0x28c51,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102052d0a240a23041f041b020d0f0d]⟩,⟨2,54854,0x111011020011,[.raw 2 0x3575ff5 8 0x133020b04012c02]⟩,⟨2,0x18930,0x110211000111,[.raw 2 0x35f5fd5 17 0x52d0a240a23041f041b020d0f0d013102]⟩,⟨2,12715,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1320224020b06012f02]⟩,⟨2,16825,0x110101001120,[.raw 2 0x35ddf5f 15 0x1935012b0126190701340222020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t424.length) := [(8735,0,0),(16791,0,1),(15687,0,2),(16523,0,3),(17754,0,4),(16929,0,5),(17049,0,6),(17313,0,7),(17021,0,8),(17583,0,9),(17423,0,10),(17097,0,11),(16897,0,12),(0x9d337,0,16),(0xba753,0,45),(0x1e801,0,46),(0xda7c2,0,49),(8732,1,1),(17144,1,2),(17458,1,3),(16900,1,4),(16718,1,5),(16855,1,6),(17130,1,7),(16640,1,8),(17121,1,9),(17286,1,10),(17210,1,11),(17754,1,12),(8828,2,2),(16130,2,3),(15756,2,4),(18014,2,5),(17448,2,6),(16698,2,7),(17941,2,8),(17391,2,9),(17258,2,10),(16640,2,11),(15498,2,12),(7501,3,3),(17060,3,4),(17368,3,5),(16915,3,6),(16736,3,7),(17406,3,8),(17737,3,9),(17880,3,10),(16680,3,11),(15866,3,12),(0x82d44,3,45),(8922,4,4),(16568,4,5),(16782,4,6),(17399,4,7),(16607,4,8),(17337,4,9),(17478,4,10),(17428,4,11),(18060,4,12),(8587,5,5),(17067,5,6),(16491,5,7),(17157,5,8),(16666,5,9),(16824,5,10),(16775,5,11),(17042,5,12),(8498,6,6),(16649,6,7),(17089,6,8),(16921,6,9),(17144,6,10),(16758,6,11),(16986,6,12),(8210,7,7),(16526,7,8),(17272,7,9),(17824,7,10),(16870,7,11),(17679,7,12),(0x5ff4d,7,31),(0x299179,7,51),(0xa1692,7,53),(8591,8,8),(16665,8,9),(16841,8,10),(16794,8,11),(17063,8,12),(8306,9,9),(16565,9,10),(17085,9,11),(17535,9,12),(8024,10,10),(17364,10,11),(17108,10,12),(8641,11,11),(17426,11,12),(0x2bc522,11,34),(0x19b015,11,49),(0xc1b91,11,50),(0x112e37,11,51),(0x9d723,11,52),(0xcdd20,11,53),(8100,12,12),(0x10e2bd,13,35),(62792,13,48),(0x4a7b2,13,53),(0x640ab,14,34),(0xdf703,15,35),(23649,15,50),(0x7eccd,16,35),(0x101df7,18,35),(0xe1414,22,35),(912,22,43),(0x24caa,25,51),(0x1a788,26,35),(0x4f932,27,34),(0x89917,27,53),(7188,28,35),(0x2e2ce,28,45),(0x3b60e,28,46),(0x21cdd,28,49),(0x3ac2b,29,35),(0x812bd,29,49),(0x1eeba5,31,34),(0x89c0a,31,36),(0x3586c,31,53),(0x2ae7f,32,34),(2385,32,39),(5896,32,42),(8808,32,45),(57365,32,49),(0x98204,32,53),(0x3d108,33,35),(0x289cd,33,53),(2503,34,38),(24908,34,43),(0xdaa9a,34,47),(0x112ae1,34,51),(0x14d958,34,54),(64480,35,41),(0xf8868,35,46),(0x1d5029,35,52),(0x1033c0,35,53),(5215,36,43),(8985,37,43),(718,39,43),(73837,39,54),(1103,42,43),(31417,43,45),(6187,43,49),(5719,43,50),(51433,43,53),(0x2af702,45,54),(0x4ed2c,46,51),(0x39209,48,51),(0x794d2,48,53),(0x51dc0,49,54),(0x3db1a,50,51),(0xd6133,50,54),(0x3f8d1,51,52),(0x161da6,51,53),(0x8d69e,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(867,![18,-7,21,29,-5,-14,-8,-8,-14,-16,-1,0,40]),(8596,![1,0,1,2,1,1,1,4,1,-1,-4,0,-2]),(37,![14,2,5,24,6,7,12,36,7,-14,-40,5,-17]),(1218,![26,11,-40,-5,29,-15,-9,22,-15,10,7,6,16]),(780,![8,-17,19,2,-18,21,14,6,21,-2,-19,-23,-40]),(2879,![7,5,-30,-40,5,7,-4,6,7,11,15,-6,-15]),(88206,![0,1,4,-3,-2,0,-2,4,0,-4,3,2,-1]),(1682,![10,12,-6,17,-8,-21,14,40,-21,16,11,-25,-3])]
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
theorem conclusion : AffineWireTree.Solves t424 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N424

namespace W113Vega13.C04.N425
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t425
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t425.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,44188,0x1000200110100,[.raw 2 0x1fff5df 10 0x12d0201350209020706]⟩,⟨2,0x235ce,0x1000210110100,[.raw 2 0x1ff75df 10 0x12d0207040135020904]⟩,⟨2,31772,0x111211000011,[.raw 2 0x3575ff5 10 0x1360209020706012c02]⟩,⟨2,28547,0x1001210111000,[.raw 2 0x1f7757f 24 0x12e0201963601962d062b012a0a213c1f3c1c3c0e02c511]⟩,⟨2,21741,0x1001210111001,[.raw 2 0x1f7757d 13 0x12e0200041936012b01261907]⟩,⟨2,0x27356,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020b04]⟩,⟨2,0x21f38,0x1001200111000,[.raw 2 0x1f7f57f 21 0x1310205360a2d0a23081f061b0219020f020d1911]⟩,⟨2,0x1a033,0x110211000111,[.raw 2 0x35f5fd5 21 0x5360a2d0a23081f061b0219020f020d1911013102]⟩,⟨2,7976,0x111211001011,[.raw 2 0x3575f75 10 0x1350209020706012d02]⟩,⟨2,0x1d0c0,0x111011020011,[.raw 2 0x3575ff5 8 0x133020b04012c02]⟩,⟨2,2192,0x1001001010021,[.raw 2 0x1f7ddfd 15 0x134021935012b012632223207190b]⟩,⟨2,58744,0x110201000110,[.raw 2 0x35fdfd7 13 0x1936012b01261907012e020004]⟩,⟨2,6470,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,27690,0x1001010110021,[.raw 2 0x1f775fd 15 0x13402220207061935012b01261907]⟩,⟨2,26943,0x1001010110120,[.raw 2 0x1f775df 23 0xd2b0129072602ac220a1a3c193c183c0d02c511013502]⟩,⟨2,1256,0x1101211000,[.raw 2 0x3f5dd7f 12 0x12f02013202240223020b08]⟩,⟨2,61223,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,1689,0x2101111000,[.raw 2 0x3fdd57f 8 0x12f020132020b04]⟩,⟨2,9539,0x102101111000,[.raw 2 0x37dd57f 8 0x12f020b04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t425.length) := [(14704,0,0),(30105,0,1),(30931,0,2),(29976,0,3),(30552,0,4),(30258,0,5),(29392,0,6),(30287,0,7),(30241,0,8),(30552,0,9),(29520,0,10),(30038,0,11),(30661,0,12),(0x122b83,0,54),(15019,1,1),(29836,1,2),(30083,1,3),(30165,1,4),(30507,1,5),(29363,1,6),(30646,1,7),(30524,1,8),(30795,1,9),(29629,1,10),(30181,1,11),(30590,1,12),(14477,2,2),(30376,2,3),(30063,2,4),(30240,2,5),(30497,2,6),(30184,2,7),(30277,2,8),(30201,2,9),(30433,2,10),(30387,2,11),(30390,2,12),(15075,3,3),(30237,3,4),(30167,3,5),(30141,3,6),(30152,3,7),(30151,3,8),(30122,3,9),(30163,3,10),(30129,3,11),(30142,3,12),(0x37be1,3,15),(0x1ebb8,3,22),(38524,3,26),(43148,3,33),(0xf1a50,3,52),(15034,4,4),(29868,4,5),(30818,4,6),(29947,4,7),(29887,4,8),(29500,4,9),(30824,4,10),(30218,4,11),(30003,4,12),(0x630c95,4,35),(15019,5,5),(30561,5,6),(29979,5,7),(30052,5,8),(30058,5,9),(30312,5,10),(30178,5,11),(29595,5,12),(14646,6,6),(30515,6,7),(30523,6,8),(30663,6,9),(29654,6,10),(30133,6,11),(30942,6,12),(14977,7,7),(30016,7,8),(30283,7,9),(30167,7,10),(30143,7,11),(29578,7,12),(0x20b572,7,50),(0xd7c73,7,51),(15008,8,8),(30062,8,9),(30299,8,10),(30122,8,11),(29589,8,12),(14986,9,9),(30542,9,10),(30122,9,11),(29065,9,12),(22297,9,43),(0x7a461,9,51),(14818,10,10),(30180,10,11),(30963,10,12),(14383,10,43),(15062,11,11),(30149,11,12),(0xdb500,11,13),(0x21945d,11,34),(0x2abe24,11,36),(4508,11,43),(0x17294b,11,45),(0x227641,11,51),(0x75f06,11,52),(0x43a41a,11,53),(0x21f88b,11,54),(15003,12,12),(0xd8d11,13,35),(86191,13,50),(86231,13,52),(0x7fcc1,14,34),(0x99922,14,35),(0x27cb5,14,44),(52585,14,45),(0x3caa4,16,35),(0x620d0,18,35),(0xaeb8b,20,35),(0x40880,23,35),(0x859ea,24,34),(53549,24,49),(26818,24,50),(0x4b88d,26,35),(5638,27,34),(75041,27,35),(0x61c25,28,35),(0x2c1a7,28,49),(0x2f8a8,28,54),(0x2e1a0,30,35),(0x23258,31,31),(0xa7973,31,34),(14028,31,53),(0x3b5ca,31,54),(11129,32,43),(0x95a75,32,49),(0x3cd06,32,53),(0x51539,32,54),(0x38b12,33,35),(25580,34,43),(53637,35,41),(977,38,43),(695,39,43),(0x65900,40,54),(307,43,43),(8117,43,49),(28428,43,50),(10791,43,53),(70589,43,54),(74787,46,50),(0x1e0428,46,51),(0x192d11,48,49),(0xc7458,50,51),(0x2d165,50,52),(0xa35e5,51,51),(0xfbd33,51,53),(0x2db2cf,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1350,![3,-12,9,0,21,-15,5,-17,-15,-32,15,0,40]),(1548,![8,-20,7,0,-13,14,-19,40,14,-28,32,0,-6]),(250,![32,35,-6,0,-27,-18,40,-15,-18,-30,30,0,-37])]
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
theorem conclusion : AffineWireTree.Solves t425 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N425

namespace W113Vega13.C04.N427
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t427
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t427.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x148ef2a9,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020b04]⟩,⟨2,0x793095,0x2101111000,[.raw 2 0x3fdd57f 8 0x12f020132020b04]⟩,⟨2,0x146f7c41,0x1001200111000,[.raw 2 0x1f7f57f 23 0x13102193519341930012b012a0a20141f0a190a0e4b13]⟩,⟨2,0x2764c3a,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,0x365590a,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,0x215697f,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1320224020b06012f02]⟩,⟨2,0x4688daf,0x110211000111,[.raw 2 0x35f5fd5 23 0x193519341930012b012a0a20141f0a190a0e4b13013102]⟩,⟨2,0x4c17319,0x111011020011,[.raw 2 0x3575ff5 8 0x133020b04012c02]⟩,⟨2,0x1081af5,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1320224022306012f020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t427.length) := [(0xe123f,0,0),(0x1c24d1,0,1),(0x1c1b6d,0,2),(0x1c1f73,0,3),(0x1c1f37,0,4),(0x1c178c,0,5),(0x1c24fa,0,6),(0x1c17a3,0,7),(0x1c178f,0,8),(0x1c17cb,0,9),(0x1c1a99,0,10),(0x6d0e146b,0,11),(0x1c1d37,0,12),(0x4569b45,0,52),(0xe0eb4,1,1),(0x1c1b7c,1,2),(0x1c1eb4,1,3),(0x1c2154,1,4),(0x1c18b7,1,5),(0x1c1fbb,1,6),(0x1c1bc8,1,7),(0x1c188e,1,8),(0x1c1956,1,9),(0x1c1b60,1,10),(0x1c1d5a,1,11),(0x1c2080,1,12),(0xe10bb,2,2),(0x1c1b5c,2,3),(0x1c18e0,2,4),(0x1c1f68,2,5),(0x1c1f41,2,6),(0x1c187c,2,7),(0x1c1f77,2,8),(0x1c199a,2,9),(0x1c19de,2,10),(0x1c1de9,2,11),(0x1c15ae,2,12),(0xe102f,3,3),(0x1c1c5f,3,4),(0x1c1bce,3,5),(0x1708c3f,3,6),(0x1c1d8e,3,7),(0x1c1c12,3,8),(0x1c1a37,3,9),(0x5fe53d8,3,10),(0x1c1f71,3,11),(0x1eb4f8ecd,3,12),(0x183366ee,3,14),(0xdb9517d,3,31),(0x34afedf40,3,36),(0x3d7e25c,3,38),(0x5c63cf7,3,39),(0x6c3fcfb,3,50),(0xe10ed,4,4),(0x1c19dd,4,5),(0x1c1b57,4,6),(0x1c1b16,4,7),(0x1c19fa,4,8),(0x1c1d3e,4,9),(0x1c1cb0,4,10),(0x1c1d5b,4,11),(0x1c1f94,4,12),(0xe101a,5,5),(0x1c1ac8,5,6),(0x1c1d92,5,7),(0x1c201f,5,8),(0x1c1db5,5,9),(0x1c1c7e,5,10),(0x1c19f0,5,11),(0x1c1c0f,5,12),(0xe1484,6,6),(0x1c145f,6,7),(0x1c1a93,6,8),(0x1c156d,6,9),(0x1c162f,6,10),(0x1c2657,6,11),(0x1c1e5f,6,12),(0xe14bb,7,7),(0x1c1d91,7,8),(0x1c235e,7,9),(0x1c24e6,7,10),(0x1c16ad,7,11),(0x1c1994,7,12),(0x8042678,7,29),(0x6113417b,7,50),(0xe0ffb,8,8),(0x1c1db6,8,9),(0x1c1c73,8,10),(0x1c19e3,8,11),(0x1c1c06,8,12),(0xe12a8,9,9),(0x1c1f8e,9,10),(0x1c1617,9,11),(0x1c1f52,9,12),(0xe11c3,10,10),(0x1c19c4,10,11),(0x1c1e34,10,12),(0xe1266,11,11),(0x1c21e2,11,12),(0x1a0d397b,11,29),(0x32009427,11,31),(0xe0ccc,12,12),(0x3a2122c9,12,35),(0x73e75f3,12,43),(0x1dbb63c0,13,35),(0x1c1a9ccf,14,53),(0x429de1,15,43),(0x397ed641,16,35),(0x81a2ef,16,43),(0x2a4ddc8,16,48),(0xb2c2859,16,51),(0x312243f7,18,35),(0x5d1240,18,43),(0x1943053,18,53),(0xa7ead71,19,35),(0x9e38f1,22,43),(0x84b1436,22,52),(0x25e69f0c,23,35),(0x182983,24,43),(0x2bfe7064,24,49),(0x41e8757,24,50),(0x20e155cf,25,53),(0x1a18e855,29,53),(0xb2886,31,32),(0x25fb6274,31,35),(0x1e3d95a,31,43),(0x1d5c07f3,31,47),(0x4a854475,31,53),(0x12b595a4,32,34),(0xa1357fa,32,49),(0x678deec0,33,35),(0xddb8af,34,52),(0x13e9896c,35,37),(0x56b1180,35,39),(0x63efbc2,35,41),(0xd639c6d3,35,46),(0xc1d8ebce,35,50),(0x3f0270d,36,43),(0x1542b3723,36,48),(0x1043c6c84,36,51),(0x1f1c31975,36,52),(0x1cd32bff,36,53),(0x19c570,39,43),(0x3de4850,39,48),(0xe8896b,39,51),(0x24d5ae,39,53),(0x24486f,42,53),(0x426454f,43,45),(0x1b35c24,43,49),(0x2797804,43,52),(0xf5b2a77,47,50),(0x685fd46,47,53),(0x74b40a3b,48,49),(0x483147d0,49,51),(0xe4a05c6,49,52),(0x11ef2c8b,49,53),(0xc73119a,50,52),(0x17c217b3,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xe0f85,![3,-6,10,4,10,-9,-19,-3,-9,-17,15,0,40]),(0x5146a,![40,29,-22,6,27,-18,37,-27,-18,-24,-12,33,2]),(0x8873748,![0,1,-2,0,1,-1,-1,0,-1,4,0,0,1]),(0x389d0,![3,-13,19,3,-9,13,11,4,13,-40,-2,3,-9]),(0xe3a96,![9,10,5,-9,-25,-19,12,40,-19,2,33,17,-4]),(0x26591,![10,29,-30,0,2,4,-2,-8,4,13,-3,24,-40]),(34699,![9,-4,24,0,-13,5,30,-40,5,-28,-19,33,-2]),(0x2608d0,![11,-10,19,9,-1,-4,-22,5,-4,-10,-3,-9,40]),(0x1bb4a0,![15,6,-40,0,25,-10,-21,14,-10,24,18,4,9]),(0x10c1f0,![40,19,-4,24,0,-19,35,-11,-19,-12,-12,26,9]),(0x8979f,![6,5,3,39,-14,4,-10,40,4,-28,32,-1,-26])]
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
theorem conclusion : AffineWireTree.Solves t427 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N427

namespace W113Vega13.C04.N429
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t429
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t429.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x102c7f6d2362b8c,0x10210101100,[.raw 2 0x3df775f 25 0x136020f311430012b061f021d0217061302120210080d2815]⟩,⟨2,0xdecfd03bb3dbb0,0x10110201100,[.raw 2 0x3dd7f5f 21 0x136020535022b78230221021a1c131412180d7d11]⟩,⟨2,0x18dc152dfd1e70,0x1100100121100,[.raw 2 0x17df75f 8 0x12c020b04013302]⟩,⟨2,0x111a988e38969da,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020b04]⟩,⟨2,0x3191e37fa3d416,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12d020133020b020306]⟩,⟨2,0x45f009fe7e366c,0x1001200111000,[.raw 2 0x1f7f57f 17 0x131020534052d041f021d0219020e0a0d]⟩,⟨2,0x88f7ce67689d98,0x110211000111,[.raw 2 0x35f5fd5 17 0x534052d041f021d0219020e0a0d013102]⟩,⟨2,0x3d406ee6c2a600,0x1101201010011,[.raw 2 0x177ddf5 25 0xf311430012b061f021d0217061302120210080d2815013602]⟩,⟨2,0x6f689176dcd388,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1320224022306012f020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t429.length) := [(0x25efa8d71080408,0,16),(0x7ad78ce9542860,0,18),(0x37e9554e31ca030,0,25),(0x253aee38f18aea8,0,31),(0xbb99c37d8e5ecc0,0,36),(0x65b75a40a34dfe8,3,13),(0xbcd0fcbf8d93d0,3,15),(0xb8eaf2474ea94e4,3,16),(0x62160a84cbb518,3,20),(0x14b012872ed564c,3,21),(0x2a83b56fabf4780,3,22),(0x13f7e79bed35dc8,3,33),(0x41a92fbcfe03b8,3,38),(0xc185ebd0e3e17f2,3,44),(0x42591facc8bbf0,11,19),(0x28c9e0fd9fa8e10,11,25),(0x112c85a8d6a42f8,11,28),(0x179d5b54c904b18,11,32),(0x4d76e4236f25cc,11,41),(0xf3c42ffbbd2818,13,13),(0xac115ab9f73c7c,13,44),(0x3e24f0a98ed3dc,13,50),(0x24804ba2fe84576,13,54),(0x7058bfeecacde,15,43),(0xa5a53ea7e56d94,15,44),(0x2ab5ba8a105f6b0,15,54),(0x5456f6769706478,16,35),(0x2982ed4d1319ba,16,43),(0x4c0f82b15065574,16,48),(0x2c4e3c9493bfc,16,51),(0x20aad25ab1696f0,16,54),(0x4f0b33c2ba3a60,18,35),(0x31635b2abe671a,18,43),(0x36999c3e77b939e,18,48),(0xcbef5a2dfcf88,19,43),(0x13230c5c39015e,20,43),(0x72f6262867748,22,43),(0x1a73cd329e6fc62,22,48),(0x2461f44887290b4,23,35),(0x83c153b3df074,24,43),(0x9fbf3cdf69aee4,24,53),(0x42420d6ff7f41ac,25,35),(0x2000a4d4dd56898,26,35),(0x11f8b6d9224a134,28,49),(0xb2eaaa93d28670,29,31),(0x89a3b4150fb468,31,31),(0x9c7bc057bf2bd0,31,34),(0x62c54ec5cf4a360,31,35),(0x1781578f779f65e,31,40),(0x1593e2d53aa9056,31,51),(0xe9fe47760e2f8,32,43),(0x25f09e750f7fefc,32,48),(0x117fa6a48649e0,32,50),(0x8e3f963ae36504,33,50),(0xca5601cf4b09f0,34,52),(0xe22e6e5b090a684,35,46),(0x5821717f4db0128,35,48),(0x361d7dc94c0a4ec,35,53),(0x9e9df0d75f4243c,36,51),(0x1bffc2df7fe3264,36,52),(0x28af6360fdce1a,38,54),(0x13739c7c42706,39,43),(0x5ee3b6a15a20,41,43),(0x4d653d81eac2,42,43),(0x539a983dc8389,43,44),(0x4b462045034313,43,45),(0x8c37d72e68d390,44,44),(0x1e7536dbc81f586,44,48),(0x15533d338bd17ea,44,50),(0x1a6b528709fc518,44,53),(0x323fca2ad4b104,46,54),(0x2d186cc600ac292,47,47),(0x69e14e834e9d88,47,53),(0xd5d9d6aab4ef039,48,49),(0xa01f5fc1eb370b,48,53),(0x8b4dfdb5cde0e70,49,51),(0x18ce62848f19bf6,49,53),(0x5de2db48c2aedbd,49,54),(0x260f22005beacba,50,50),(0x3324d4c3cbb8694,50,51),(0x5658a37c1bcbee1,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t429 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N429

namespace W113Vega13.C04.N432
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t432.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4dbb1,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020b04]⟩,⟨2,74222,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,68139,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020138020a04]⟩,⟨2,22097,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,0x29453,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13602013402]⟩,⟨2,0x18d0d,0x1001200111000,[.raw 2 0x1f7f57f 31 0x1310219381934193302932d012a042901fa2301d21f0a1d5a1b320d048d17]⟩,⟨2,12577,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x1380133012c06013402]⟩,⟨2,0x1ad3b,0x110211000111,[.raw 2 0x35f5fd5 31 0x19381934193302932d012a042901fa2301d21f0a1d5a1b320d048d17013102]⟩,⟨2,0x1e46a,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1320224022306012f020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t432.length) := [(1560,0,0),(3076,0,1),(2629,0,2),(0xd7093,0,3),(3031,0,4),(3238,0,5),(3178,0,6),(2540,0,7),(3213,0,8),(1659,0,9),(2765,0,10),(3711,0,11),(1316,0,12),(0x131016,0,29),(0xbc6fa,0,34),(0x58c902,0,35),(0x1142c7b,0,36),(96336,0,50),(0x2a0db,0,54),(0x3fcaac,0,55),(0x148207,0,56),(1332,1,1),(3751,1,2),(2257,1,3),(1937,1,4),(3160,1,5),(3216,1,6),(3404,1,7),(3228,1,8),(2510,1,9),(2597,1,10),(2435,1,11),(2990,1,12),(1455,2,2),(1636,2,3),(2120,2,4),(2059,2,5),(2433,2,6),(2845,2,7),(2133,2,8),(4539,2,9),(3236,2,10),(2322,2,11),(4161,2,12),(1600,3,3),(3199,3,4),(3113,3,5),(3432,3,6),(2867,3,7),(3088,3,8),(2745,3,9),(2746,3,10),(3541,3,11),(2355,3,12),(29897,3,22),(0xabe280,3,36),(0x33811,3,45),(0x9daa9,3,49),(0x5a632,3,50),(0x1e91ee,3,52),(0x471a28,3,53),(1516,4,4),(3171,4,5),(3398,4,6),(3175,4,7),(3162,4,8),(2927,4,9),(2550,4,10),(2838,4,11),(2401,4,12),(0x1243ff,4,35),(1323,5,5),(3317,5,6),(2538,5,7),(2636,5,8),(2406,5,9),(2522,5,10),(3665,5,11),(2779,5,12),(1396,6,6),(1988,6,7),(3288,6,8),(667,6,9),(3251,6,10),(4723,6,11),(1813,6,12),(1133,7,7),(2512,7,8),(2884,7,9),(3501,7,10),(3043,7,11),(2750,7,12),(1312,8,8),(2371,8,9),(2500,8,10),(3633,8,11),(2732,8,12),(2086,9,9),(3985,9,10),(605,9,11),(3702,9,12),(969,10,10),(1256,10,11),(2711,10,12),(0x1406c9,10,35),(85580,10,43),(0xb8c37,10,56),(2039,11,11),(1413,11,12),(1259,12,12),(0x114f4a,12,35),(0x1dcd7,13,35),(0x48594,13,50),(0x6dec4,23,35),(0x7ca36,24,36),(0x5666f,24,49),(0x8a6c4,26,35),(0x596cd,26,50),(0x24b1e,26,55),(78792,28,56),(0x4332f,29,35),(1370,29,43),(81135,29,51),(18973,29,56),(0xf2583,31,34),(0x140f13,31,51),(24476,31,52),(0x1b769,32,49),(0x500d9,33,35),(0x54d1b,33,56),(0x4cf14,34,50),(0x15c0c2,34,53),(0xd58d8,34,56),(0x19018,35,41),(0xf37ec,35,46),(0x1a766b,35,50),(0xdad2e,35,51),(107,36,40),(0x60856,36,43),(0x12df5a,36,48),(0x39b039,36,51),(0x547d6e,36,52),(0x7ebca,36,56),(823,42,43),(18527,43,45),(36270,43,49),(8570,43,50),(24170,43,52),(86989,43,53),(59487,43,55),(19389,43,56),(0x8892e,44,49),(0x398f6,44,53),(0x62e4d,45,47),(0x1b305,45,56),(0x30d9f,47,47),(0x31217,47,51),(0x2e2d1,47,52),(0x1a3bda,48,49),(0x2a9448,49,51),(0x522d8,49,56),(0x3dd5f,50,54),(0x57ead,51,55),(0xbbc13,51,56),(6577,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(69,![0,26,-20,0,18,-12,-30,-29,-12,-5,40,37,14]),(1012,![17,-22,4,17,10,-2,-3,9,-2,-15,5,-7,40]),(323,![2,8,-14,2,-4,7,29,-9,7,-40,-32,39,5]),(78170,![1,0,1,2,1,-1,-2,-2,-1,-2,1,2,4]),(0x32742,![1,2,-2,0,2,-1,-1,1,-1,0,4,-1,-1]),(580,![28,-2,-26,13,8,14,28,-2,14,-36,-3,40,-34]),(2109,![18,16,-40,-7,-1,-24,37,5,-24,31,-32,8,30])]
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
theorem conclusion : AffineWireTree.Solves t432 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N432

namespace W113Vega13.C04.N434
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t434
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t434.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x41fc7,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201360134013306]⟩,⟨2,0x310ae,0x1000120101100,[.raw 2 0x1fdf75f 10 0x1390201360134013306]⟩,⟨2,0x1a277,0x1001200111000,[.raw 2 0x1f7f57f 17 0x131020534052d041f021d0219020e0a0d]⟩,⟨2,0x1926d,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1320201360134012f06]⟩,⟨2,0x1adef,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13602013402]⟩,⟨2,0x24dfc,0x110211000111,[.raw 2 0x35f5fd5 17 0x534052d041f021d0219020e0a0d013102]⟩,⟨2,57594,0x1010010200111,[.raw 2 0x1df7fd5 14 0x132022402230601360134012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t434.length) := [(7897,0,0),(15819,0,1),(15876,0,2),(15965,0,3),(15982,0,4),(15837,0,5),(15811,0,6),(15775,0,7),(15834,0,8),(15858,0,9),(15762,0,10),(15797,0,11),(15835,0,12),(0xa97ef,0,13),(0x4c177,0,16),(49260,0,22),(0x1c259,0,29),(0x384f6,0,31),(0x1d7c25,0,34),(0xbc40d3,0,36),(57493,0,50),(0x115383,0,55),(8068,1,1),(16211,1,2),(15488,1,3),(15370,1,4),(15907,1,5),(15914,1,6),(15945,1,7),(15975,1,8),(15813,1,9),(15965,1,10),(15968,1,11),(15839,1,12),(8116,2,2),(15443,2,3),(15343,2,4),(15863,2,5),(15945,2,6),(15948,2,7),(15927,2,8),(15818,2,9),(15966,2,10),(15963,2,11),(15818,2,12),(8023,3,3),(16084,3,4),(15916,3,5),(15926,3,6),(15919,3,7),(15908,3,8),(15965,3,9),(15917,3,10),(15912,3,11),(15941,3,12),(0x559b2,3,13),(0x2cf20,3,14),(84938,3,15),(0xe8d42,3,16),(0x7c334,3,21),(0x131444,3,36),(0x19e02,3,44),(0x19381d,3,55),(0x5c96b,3,57),(8052,4,4),(15977,4,5),(15948,4,6),(15953,4,7),(15959,4,8),(15975,4,9),(15937,4,10),(15937,4,11),(15961,4,12),(7907,5,5),(15796,5,6),(15797,5,7),(15773,5,8),(15838,5,9),(15797,5,10),(15788,5,11),(15841,5,12),(7895,6,6),(15795,6,7),(15796,6,8),(15819,6,9),(15789,6,10),(15786,6,11),(15835,6,12),(7870,7,7),(15787,7,8),(15836,7,9),(15736,7,10),(15771,7,11),(15820,7,12),(7872,8,8),(15838,8,9),(15791,8,10),(15787,8,11),(15843,8,12),(7912,9,9),(15832,9,10),(15826,9,11),(15832,9,12),(7861,10,10),(15767,10,11),(15810,10,12),(87054,10,43),(7884,11,11),(15804,11,12),(0x7e111,11,31),(0x4cf7c,11,57),(7898,12,12),(68468,13,55),(0xa3271,15,35),(10294,16,35),(22262,16,43),(0x59530,18,35),(375,18,43),(0x128979,22,35),(2971,22,43),(0x5fb7e,23,35),(0x3e625,24,55),(15107,29,51),(0x5ab39,29,52),(22128,31,31),(95404,31,35),(0x6252f,31,40),(20776,31,43),(0x23be7,31,51),(0x6d5cd,31,54),(0x8a104,33,35),(0x562d1,34,48),(0x3470d5,34,51),(0x1cf1b6,34,52),(0x1b37f6,34,53),(0x19f03,35,41),(0x12a42c,35,46),(0x2074c6,35,48),(0x187223,35,54),(0x1bd3bf,35,55),(50490,36,43),(0x3cc406,36,51),(0x4bf78f,36,52),(0x36701,36,53),(0x334e7,40,56),(1284,42,43),(75406,43,45),(71279,43,49),(9318,43,50),(14790,43,52),(21796,43,53),(28560,43,57),(0x545b0,44,53),(0x9b2f3,44,57),(91359,45,53),(0x60817,47,47),(29505,47,56),(0x3606ca,48,49),(0x69352,48,55),(0x86350,48,57),(0xe0fe4,49,56),(0x73a51,49,57),(0x8933a,50,50),(0x3bc9a,50,51),(0x2ee26,51,51),(0x901a2,51,55),(0x8a08f,52,56),(0x15bbd9,52,57),(0x2625b,53,54),(0x3a30e,53,56),(0x8aa5b,54,54),(0x44f92,55,56),(91593,55,57),(0x2c953,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(81161,![0,1,-2,0,-3,2,2,0,2,2,-3,-1,-4])]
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
theorem conclusion : AffineWireTree.Solves t434 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N434

namespace W113Vega13.C04.N435
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t435
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t435.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x16c37299,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201360134013306]⟩,⟨2,0x91c779c,0x1001200111000,[.raw 2 0x1f7f57f 17 0x131020534052d041f021d0219020e0a0d]⟩,⟨2,0x21a27ac,0x210110101100,[.raw 2 0x3dd775f 6 0x13402013602]⟩,⟨2,0x73e04f1,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13602013402]⟩,⟨2,0xf6a4d7,0x110110201100,[.raw 2 0x35d7f5f 14 0x1340201360132012f022402230a]⟩,⟨2,0x308303a,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1320201360134012f06]⟩,⟨2,0x8620bc9,0x110211000111,[.raw 2 0x35f5fd5 17 0x534052d041f021d0219020e0a0d013102]⟩,⟨2,0x601d254,0x1010010200111,[.raw 2 0x1df7fd5 14 0x132022402230601360134012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t435.length) := [(0x43310,0,0),(0x86972,0,1),(0x867f6,0,2),(0x86d44,0,3),(0x86e94,0,4),(0x8674c,0,5),(0x86b2b,0,6),(0x862f4,0,7),(0x86750,0,8),(0x8694a,0,9),(0x864dd,0,10),(0x86701,0,11),(0x871c1,0,12),(0x63f816a,0,14),(0xc9e5226d,0,35),(0x35d9d95f3,0,36),(0x10793bc,0,39),(0x8b85ff,0,42),(0x264a415b,0,54),(0x5c66d086,0,55),(0x43730,1,1),(0x861a2,1,2),(0x86ae0,1,3),(0x86d0c,1,4),(0x863b7,1,5),(0x86bcd,1,6),(0x8677c,1,7),(0x8639c,1,8),(0x86c05,1,9),(0x86ce5,1,10),(0x86eb5,1,11),(0x86bcd,1,12),(0x43675,2,2),(0x86c1c,2,3),(0x869de,2,4),(0x86e34,2,5),(0x86779,2,6),(0x86996,2,7),(0x86e1a,2,8),(0x867ba,2,9),(0x86525,2,10),(0x863f5,2,11),(0x86951,2,12),(0x43433,3,3),(0x86748,3,4),(0x8694f,3,5),(0x86907,3,6),(0x86a66,3,7),(0x86955,3,8),(0x866ac,3,9),(0x8693d,3,10),(0x86a37,3,11),(0x868c1,3,12),(0x26829bb84,3,36),(0x95ae9d4,3,37),(0x4b1415,3,39),(0x4e4975c1,3,45),(0x19466684,3,49),(0x6f94ba3d,3,50),(0x6cf59176,3,52),(0xd824230d,3,53),(0xba87d83,3,55),(0x43358,4,4),(0x867cc,4,5),(0x8688c,4,6),(0x86c36,4,7),(0x867c9,4,8),(0x868de,4,9),(0x86c89,4,10),(0x86c07,4,11),(0x86781,4,12),(0x43703,5,5),(0x868a9,5,6),(0x869b6,5,7),(0x86e0f,5,8),(0x866bf,5,9),(0x865dd,5,10),(0x86601,5,11),(0x8686a,5,12),(0x43684,6,6),(0x86a49,6,7),(0x868af,6,8),(0x8677b,6,9),(0x869fc,6,10),(0x86cce,6,11),(0x866db,6,12),(0x432fd,7,7),(0x869da,7,8),(0x86a4e,7,9),(0x865b3,7,10),(0x865cd,7,11),(0x86cf5,7,12),(0x17627de4,7,31),(0x4370f,8,8),(0x866aa,8,9),(0x865d6,8,10),(0x865f4,8,11),(0x86861,8,12),(0x435f5,9,9),(0x86dae,9,10),(0x86be4,9,11),(0x86a8b,9,12),(0x91f12c7f,9,35),(0x43528,10,10),(0x86a5c,10,11),(0x86c34,10,12),(0x4365e,11,11),(0x8689e,11,12),(0x43435,12,12),(0x774bb457,12,35),(0x2b92ebb2,15,35),(0x91cea75,19,35),(0x82ed017,20,35),(0xbbc7a54,22,51),(0x177a137f,23,35),(0x24719fff,24,36),(0xed61b06,24,49),(0x1e25b292,26,35),(0x27412e3,26,50),(0x13870e50,26,55),(0x275e752,29,54),(0x2e3b36db,31,34),(0x27219bd4,31,51),(0x11180cc,31,54),(0x122932d5,31,57),(0xdcdd78f,33,35),(0x4ddbdb08,34,51),(0x308130a6,34,53),(0x97e4270,34,56),(0x1fc26fcd,34,57),(0x3a703ef,35,41),(0xbac5836,35,48),(0x7bfc00bf,35,49),(0x5abe6b33,35,50),(0x12eadc55,36,43),(0x8b441d9,36,48),(0xcae942cf,36,51),(0x13f8688d1,36,52),(0x417eb2db,36,57),(0x10d139,42,43),(0x2f96b,43,43),(0x1e3bf95,43,45),(0x747353,43,47),(0x4693f76,43,49),(0x354526d,43,50),(0x36f8d2b,43,52),(0x4bffc8e,43,53),(0xdfe4aa,43,55),(0x35393d,43,56),(0x14d987af,44,52),(0x623a89f,46,56),(0x1b708c54,47,52),(0xc6582cc4,48,49),(0x7c1828f5,49,51),(0x42448fad,49,52),(0x28cbdacc,49,53),(0x1135091b,49,56),(0x2bcbd801,50,54),(0x1192f078,51,55),(0xc2f9606,52,52),(0xb81d63,52,55),(0x5a5b577,53,56),(0x1188d65,54,56),(0x1deba8b1,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7f361,![7,1,6,0,4,-17,-37,12,-17,9,29,-7,40]),(0x2a0c6,![13,-40,39,13,-3,24,-13,-2,24,-28,-30,-30,26]),(0x265b2,![40,-3,14,-18,-27,7,-7,27,7,-18,22,24,-21]),(0x43f12,![3,11,-12,1,-1,4,5,12,4,16,9,-16,-40]),(0x179c4e,![36,40,-32,13,12,-28,32,-3,-28,-5,-2,20,10]),(0xcdcef,![40,34,-23,-7,-13,-10,12,20,-10,14,11,19,-36]),(0xf0049,![1,14,-14,-7,13,-23,-27,9,-23,40,15,-32,33]),(927,![31,29,-17,6,11,-30,-16,-33,-30,12,19,40,35]),(0x7a7aef9,![1,2,-3,-3,1,-1,3,1,-1,2,1,-1,-4]),(0x14ba64,![25,0,10,-9,-21,0,-27,40,0,-7,37,4,-8])]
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
theorem conclusion : AffineWireTree.Solves t435 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N435

namespace W113Vega13.C04.N437
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t437
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t437.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x160cd9fb61e654200b39688,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020b04]⟩,⟨2,0x1102f7aa0d56dd68a42ac2,0x1100100121100,[.raw 2 0x17df75f 8 0x12c020b04013302]⟩,⟨2,0x3066d96fe6f3d712423610,0x210110101100,[.raw 2 0x3dd775f 6 0x13402013602]⟩,⟨2,0x38119fc4f6ebfd4326b98a,0x1100100120100,[.raw 2 0x17df7df 10 0x12d020b040133020304]⟩,⟨2,0x60f47543ef5f61470b594,0x1002100111000,[.raw 2 0x1fdf57f 25 0x131021438143514341433012b081f061d021c021b0a0d2d15]⟩,⟨2,0x5b3ceca505bb553a43f3d0,0x1001200111000,[.raw 2 0x1f7f57f 26 0x131021937053419331e2d012b022a2a1f0a1b080f0c0d018215]⟩,⟨2,0x6f6f1ed8e4c8b90a9bfc7a,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13602013402]⟩,⟨2,0x346fcf7b6caca3b68b1336,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x1360132012f022402230a013402]⟩,⟨2,0xb6e8fab8263cfedc8ebe8,0x1101211000,[.raw 2 0x3f5dd7f 12 0x12f02013202240223020b08]⟩,⟨2,0xde6450e59eb06bf7713fa,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,0x5aabf9f4f40433e5b347e4,0x2101111000,[.raw 2 0x3fdd57f 8 0x12f020132020b04]⟩,⟨2,0x5cb8683a7aad041e3a0e1a,0x100101110200,[.raw 2 0x37dd5ff 13 0x1937012b012619070132020304]⟩,⟨2,0x24190b48d72f3309abe5a4,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1320224020b06012f02]⟩,⟨2,0x428c7746e8bc85f0b517b2,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,0x20667b4eca919c8f63af5a,0x1001010100201,[.raw 2 0x1f777fd 24 0x138027d31192f062b012614213220321f0a103c0d01af13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t437.length) := [(0x2c50701428f599dac63d284,3,16),(0x25e38f9bdc459fb53d5c768,3,18),(0x1e447157f1433ae4d5a4a4c,3,21),(0x1b876a46fb255424357642c,3,22),(0x7f008020e4121b805c12fc,3,23),(0x1196e8f9ff9eeb38b91a930,3,25),(0x274eb416ed56d9c226bcec,3,41),(0x4e121f27efa2bfd0a3255e,10,43),(0x31193cde28caf96e7f6d494,13,35),(0x14285e7b9da25adc54a8476,13,49),(0x28e4177e2b0d8f184be718,14,35),(0xff20303e194ab7001ce57c,15,35),(0x1b2962211989d1cc2e4ec,15,44),(0x973f932b9fd5739716222,15,56),(0x2c111881029ef1033dd60c,16,35),(0x50ed98f1964f6dfc982e70,19,56),(0x146990379eecd77096eb28,20,56),(0x1e8ba7521a853bae6f4b5e,21,51),(0x9efdee25d7bc05fc4dd5e0,21,56),(0x2da468704a8af7646a40984,22,34),(0x84177c1b74540c74aeef12,22,50),(0x245c4fb336ce29b7030462,22,51),(0x2decae534893da7a92ef4e,22,56),(0x1824f7fe42085cd5aaf10e0,24,35),(0x437b427d76cf7b67bde64,25,29),(0x14ab9344e546e95ef178246,25,49),(0xa048fdf548b2335372023c,26,35),(0x389d62b776c076fbd8e41c0,26,36),(0xee8e96a382f1592bbd67d4,26,49),(0x1ca11d4b193952230178e8,26,56),(0x23fcbffaf9493dc8aabf1c,27,35),(0x1852c382e5e236963c6432a,27,49),(0x1c466674f3e53605fe40348,28,36),(0xdca9278f6bc247e3df0f84,28,49),(0x195a3ff6207146e61c3e88,29,29),(0x1b1bf86e6460e86e165b124,29,35),(0x117040f0b2608ba4263d38,29,43),(0xf6eb1741a7241f6a83e9d4,29,49),(0xed9e8c1c3aa6caa90f606,29,55),(0xdba47730d9a5e629fda40,31,43),(0x1190a4196c47530a7f3b98a,31,51),(0xced482045b8613e159938,31,52),(0x227cf6fbe2dc6ddaf5785ac,31,55),(0x191509cb541cacd0d389f84,32,36),(0x9d738ebd7c7d51387e9e34,32,45),(0x51777acecfc4181a126942,32,56),(0xddb207bad07b2b0240b764,33,36),(0x299a5e92dd1ce21acf359a,35,43),(0x43422d8f269533e72ab3982,35,50),(0x10dbf6770c2d4699b7935e6,36,43),(0xa88ce37df82667b6e784b96,36,51),(0xd092474cf0ccb1591de704a,36,52),(0xcb3915af51620222cad27,38,45),(0x28a03b93f275ee34fa197,39,43),(0x22f895b7087d6b31911e20,39,51),(0x8618abbfec98a81b10fbf,39,55),(0x2eca310145028423bb04d5,41,51),(0x329256c6bd68d9d422139b,41,55),(0xde36bd489f5c677590319,42,56),(0xd4a44f4fc573a468e603,43,43),(0xa317c89b15f19de946ceb,43,47),(0x26ea414d7c05bf58b51b5a,43,49),(0x67d32c10f736affc3195a,43,52),(0x332f722f17071f9a4e7a79,43,53),(0x399f12069ac3541f933f1a,43,56),(0x48ed829d0d9fdb4980c2ff8,44,44),(0x31a8c8d4ae1fe14d3dd47ef,44,53),(0xac270b7100d7c39252bc72,44,56),(0x268b49dfc4f7f7d3321b5b3,45,56),(0x3a4568410de78574aa09c8c,47,47),(0x673ef52821b1e45f3950c3,47,51),(0x4c4868e7313636d6e9af06c,47,52),(0x25108ef17d9e6d6b275f8ee,47,55),(0xc2b98e84d07a7295d5af38,49,55),(0x438adf786e133967015355e,52,52),(0x8c9e34788d2f095fe410d1,53,54),(0xc1befeabe1e2e43fa07a53,54,54)]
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
theorem conclusion : AffineWireTree.Solves t437 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N437

namespace W113Vega13.C04.N440
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t440
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t440.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x18985ea1,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020b04]⟩,⟨2,0xb875c8c,0x1001200111000,[.raw 2 0x1f7f57f 30 0x131027d3719347d3301962d052b042a062901d21f321b280f3c0e058a17]⟩,⟨2,0x4c2cdf5,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13602013402]⟩,⟨2,0x9e5330,0x110110201100,[.raw 2 0x35d7f5f 28 0x134024b3919371931192d012b012964230a1d0a1914150a13019617]⟩,⟨2,0x2bdb166,0x210110101100,[.raw 2 0x3dd775f 6 0x13402013602]⟩,⟨2,0xa7d591,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,0x6911ba6,0x110211000111,[.raw 2 0x35f5fd5 30 0x7d3719347d3301962d052b042a062901d21f321b280f3c0e058a17013102]⟩,⟨2,0x56e8d33,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,0x20fcca,0x102101111000,[.raw 2 0x37dd57f 8 0x12f020b04013202]⟩,⟨2,0x293c113,0x1010010201110,[.raw 2 0x1df7f57 8 0x13a020137020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t440.length) := [(0xed4d5,0,0),(0x1da4ad,0,1),(0x1daced,0,2),(0x1da553,0,3),(0x1da4d9,0,4),(0x1da813,0,5),(0x1da9d5,0,6),(0x1da7da,0,7),(0x1da80d,0,8),(0x1da693,0,9),(0x1da4ff,0,10),(0x1da5a4,0,11),(0x1da8b8,0,12),(0x40a607bc,0,49),(0x4e835261,0,52),(0xbf6f234,0,53),(0x90884f26,0,58),(0xed9ba,1,1),(0x1da84c,1,2),(0x1da212,1,3),(0x1da716,1,4),(0x1da68d,1,5),(0x1da3aa,1,6),(0x1da763,1,7),(0x1da689,1,8),(0x1da836,1,9),(0x1da974,1,10),(0x1da757,1,11),(0x1d9dfb,1,12),(0xedbed,2,2),(0x1da466,2,3),(0x1da094,2,4),(0x1da54c,2,5),(0x1da95f,2,6),(0x1da588,2,7),(0x1da55b,2,8),(0x1da1e2,2,9),(0x1da112,2,10),(0x1da5fd,2,11),(0x1dac01,2,12),(0xed595,3,3),(0x1da9da,3,4),(0x1da8d7,3,5),(0x1da980,3,6),(0x1da824,3,7),(0x1da8e1,3,8),(0x1daa0e,3,9),(0x1da754,3,10),(0x1da595,3,11),(0x1da9eb,3,12),(0x1179bda0c,3,34),(0x40ab0b042,3,36),(0x14f082e3,3,45),(0x3b7d91d3,3,52),(0x150b5fbd2,3,53),(0xe50d7942,3,58),(0xed633,4,4),(0x1da7fe,4,5),(0x1da849,4,6),(0x1daa7f,4,7),(0x1da7f1,4,8),(0x1da752,4,9),(0x1dab60,4,10),(0x1da6f9,4,11),(0x1da6e1,4,12),(0xed425,5,5),(0x1da726,5,6),(0x1da70e,5,7),(0x1da849,5,8),(0x1da976,5,9),(0x1da820,5,10),(0x1da940,5,11),(0x1da871,5,12),(0xed485,6,6),(0x1da741,6,7),(0x1da72a,6,8),(0x1da4ac,6,9),(0x1da7a4,6,10),(0x1da8eb,6,11),(0x1dad41,6,12),(0xed3f5,7,7),(0x1da713,7,8),(0x1da545,7,9),(0x1daa65,7,10),(0x1da972,7,11),(0x1da965,7,12),(0x6f2fcc3,7,29),(0xed428,8,8),(0x1da958,8,9),(0x1da816,8,10),(0x1da93c,8,11),(0x1da867,8,12),(0xed739,9,9),(0x1da834,9,10),(0x1dab2f,9,11),(0x1da5df,9,12),(0xed582,10,10),(0x1da6c1,10,11),(0x1da3b7,10,12),(0xe9e65d,10,43),(0x1d8c4657,10,57),(0xed205,11,11),(0x1da2be,11,12),(0x44c562cc,11,57),(0xed6b0,12,12),(0x1e5f40648,12,35),(0x6056ef9,13,34),(0xa82d033,14,34),(0x7c03e31,19,55),(0x7af306b,20,35),(0x5fad3d1,23,55),(0x1663521f,24,35),(0x113b94b0,24,49),(0x8dd4b14,24,58),(0x99e957f,25,35),(0x7701e19,25,51),(0x3f76a96,25,55),(0x322052a,26,31),(0x1bd923a4,31,34),(0x69063dd5,31,51),(0x2c96ae33,31,55),(0x38e3121a,34,48),(0xd3e009d1,34,51),(0xb57d187b,34,52),(0x2598f2b1,34,53),(0x793e30b,34,54),(0x701c165,35,41),(0x52be7b0a,35,45),(0xa12d027,35,46),(0x162ab002,36,43),(0x909be3e3,36,48),(0x34e5c215,36,51),(0x19dda9465,36,52),(0x3b6e78,39,51),(0x605fe6,42,55),(0xdcb32,43,43),(0x18fcd1f,43,45),(0xb73261,43,47),(0x41683f1,43,49),(0x4ca4054,43,50),(0x377752a,43,52),(0x6adfe84,43,53),(0x2cd5f03,43,55),(0x388b24a,43,58),(0x38e7873,44,45),(0x4a973812,44,49),(0x4856ccec,44,50),(0x31dac9c7,44,52),(0x459ded0,44,53),(0x221c63ad,45,49),(0xf01fffc,46,50),(0xe2b2fa4,47,55),(0x6c03d734,48,49),(0x20514b28,48,58),(0xda383309,49,51),(0x191ec90a,49,52),(0x54b0a300,49,53),(0x33b87e39,49,55),(0x8ff753a,50,52),(0x1b40bd00,50,54),(0x7cea4eb,50,58),(0x527cac7b,51,58),(0x47191d2e,52,53),(0x1757db5b,52,58),(0x43756f0d,54,57),(0x1d2d3903,55,55),(0x862894,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1e6f2,![7,-4,7,8,19,-11,-15,-23,-11,-25,20,32,40]),(0x929fb,![20,-25,40,3,-32,4,8,-14,4,10,-32,-1,22]),(0xe7984,![10,-28,29,5,9,-9,19,6,-9,-40,-2,-10,39]),(0xa78bf,![27,16,-12,21,-6,-6,-14,-6,-6,-8,5,40,20]),(0x5fb2a,![22,33,35,-40,-21,-7,-5,4,-7,-22,-2,3,-21])]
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
theorem conclusion : AffineWireTree.Solves t440 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N440

namespace W113Vega13.C04.N441
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t441
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t441.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xf1f1aacc0960316a4e06,0x1000100111200,[.raw 2 0x1fdf57f 32 0x12c022d3a193532343233022b32230a1f021c0c1b021a0816160e0a0d01821b]⟩,⟨2,0x1629f3e9e13e0ce5388ea,0x1000100121100,[.raw 2 0x1fdf75f 40 0x12c0204d83a01af3803c23404bf330b2b062704d82301fa223c1f461a0a1602de0d01c80309971b]⟩,⟨2,0x5290ca7b38c6138f59e,0x1000100110200,[.raw 2 0x1fdf5ff 40 0x12d0209b03a09b035099734099733322b0227032604921f281c281a03ea1603fe0d11fc0313ab1b]⟩,⟨2,0x8f5d2ba3ff31816c1ad8,0x1001200111000,[.raw 2 0x1f7f57f 30 0x131027d3719347d3301962d052b042a062901d21f321b280f3c0e058a17]⟩,⟨2,0x18c9284165a3b5158042,0x110100120100,[.raw 2 0x35df7df 18 0x13a013801340132012d02230c0139020704]⟩,⟨2,0x545ab3c6a8ac52e72784,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x4b3919371931192d012b012964230a1d0a1914150a13019617013402]⟩,⟨2,0xba607ca83d824cb65afc,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13602013402]⟩,⟨2,0x41bb2ae41ca47caa354,0x2101111000,[.raw 2 0x3fdd57f 8 0x12f020132020b04]⟩,⟨2,0x4cd7bf8827250c124a48,0x1201111000,[.raw 2 0x3f7d57f 10 0x12f0201320224020b06]⟩,⟨2,0x130d9cad40b24e624f8e,0x1002100111000,[.raw 2 0x1fdf57f 32 0x131022d3a193532343233022b32230a1f021c0c1b021a0816160e0a0d01821b]⟩,⟨2,0xb50b48327009c08f8174,0x100101111200,[.raw 2 0x37dd57f 35 0x193a1939373801b4376935062b3e200c1f021a2a180a0f01c807018c0302b61b013202]⟩,⟨2,0x2fc84f6d71324ecc8944,0x102101111000,[.raw 2 0x37dd57f 8 0x12f020b04013202]⟩,⟨2,0x544f7b1c30f848cafc72,0x210110101100,[.raw 2 0x3dd775f 6 0x13402013602]⟩,⟨2,0x8fc0802ab8b9838f0d4,0x100101111002,[.raw 2 0x37dd57f 8 0x137020304013202]⟩,⟨2,0x1dc3296d65aa49dabe18,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1320224020b06012f02]⟩,⟨2,0x36959c6765faf1b3c834,0x112011000111,[.raw 2 0x35f5fd5 32 0x2d3a193532343233022b32230a1f021c0c1b021a0816160e0a0d01821b013102]⟩,⟨2,0x189c5e1a9ed40e0f44b2,0x100101210001,[.raw 2 0x37dddfd 34 0x1370264381934193301af321931642e192c042b0627032602ac233c16640302de1b]⟩,⟨2,0x100dfd0c60dbccae23bc,0x1012010101110,[.raw 2 0x1df7757 34 0x64381934193301af321931642e192c042b0627032602ac233c16640302de1b013a02]⟩,⟨2,0x25574dd87ea623662db8,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1320224022306012f020b04]⟩,⟨2,0x1ef37aefec234b7a34d8,0x1010010100112,[.raw 2 0x1df77d7 12 0x1320224022306013a020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t441.length) := [(0x44e23e2b4ded1a0667f34,13,57),(0x19f3910e138e4f4b19a1c,14,35),(0x9c7883f55c51553f95b2,14,57),(0x3be71cb28418d20f66998,15,35),(0x1ba342bb1e9190092a4b2,15,44),(0x3811556645cf039273974,15,52),(0x33c41c075241bdbe99cca,15,57),(0x13524bd41a8fa26cc7590,16,35),(0x3d347d01451195cc2c8d2,18,57),(0x79b5ca1270255b81273c,20,35),(0xdf1ab3a6c20177d4136,20,58),(0x7fe64121b9c85f407ae,21,49),(0x10ef98a7fba39da747a98,22,22),(0x25920ca94ae13e2b4f82,22,43),(0x4e1ffe3d1d4e3218623e,22,51),(0x7bedc946fc32896b814a,23,51),(0x26c6bc3e06bddbc8e7266,23,52),(0x1d744b18518f95ee60dec,23,55),(0x3d3b5296e1f1bb5e863f4,24,35),(0x1330b44d408e4aed6a44,25,36),(0x7766988ddb97f37012d0,25,50),(0x98a1d82fcdc643035240,26,35),(0x5f4cbec89e465b7b18184,26,36),(0x41ccb522a2b7d890582ec,26,49),(0x297701d0a972cba29126,26,50),(0xaa997cf7f93457a633c4,26,55),(0x8a56449e2012d8be3d3a,26,57),(0x235f579acfd63c748e47e,27,49),(0x2f709493730fabbf30ce0,28,36),(0x6f3f75b2297bd5c6a600,28,49),(0xe687b5723e04f52bbf0,28,57),(0x15b63a9fdf8e8b23fd74c,29,34),(0xa14258e2f05c725f404,29,55),(0xcffd00a67d715964db94,30,36),(0x737d74e1f78a74d332d4,31,31),(0x11c8f27a1b5897d9f36ac,31,34),(0x18b27c8bee373d3bf078,31,43),(0x131c916592b1459ad247a,31,51),(0x355732ed13baf8f9e4b66,31,52),(0x8a7e68566a3d59d248c6,31,55),(0x7bedc946fc32896b814a,32,44),(0x621422280d8d5fad9df4,32,49),(0x133c2ebb393bfcb6f8848,32,58),(0x142cc259a7336da030576,33,52),(0x1eb9cbe8b63823767154c,33,55),(0x8583fd0e4a7d2ecf3cc,34,41),(0x2f7ca9dcd7a57b19ca,34,42),(0x5e5e0119b7bbc061a5de,35,42),(0x177c9a9f48b3085ddea10,36,43),(0x85768cfd303385fc759ba,36,51),(0x22f1025b8b529782ae38,38,44),(0xbaceff599c788188cab,38,45),(0xd04f473a8512148191e,38,49),(0x234b647e9b7420209db1,38,52),(0x9f92971c337a5a75ce,39,43),(0xe641cdd8f9ed4542c79,39,51),(0x3d67367635b7b3e319c5,39,58),(0x82b8804217cc34141c5f,40,49),(0x1a59ae27e8fc9de538fb,41,51),(0x5361887557aa228ef0bd,41,52),(0x16b15cc7fd802788aa81,42,51),(0x2c32178865b32115c7b8,42,58),(0x527496918d01f474b07c,43,47),(0x4773001761881b6e3035,43,50),(0x75ab9e7fae3aa6becdbd,43,53),(0x1d86a76ac113ed87ca314,44,44),(0x3205247cac572f062128,44,53),(0x160744359be8b300b9a3b,45,58),(0x4fc730bda091568d471a1,47,47),(0x34f24b702bc6dba324f6e,47,51),(0x119aecfd354b51622481d,50,53),(0x135d27731767e578cc339,56,56)]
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
theorem conclusion : AffineWireTree.Solves t441 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N441

namespace W113Vega13.C04.N443
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t443
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t443.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x12d1f85f424a3d2f3f1b1e02,0x1001200111000,[.raw 2 0x1f7f57f 26 0x13102193932374b2d022b0229641f281b14150a0f1e0d02ac15]⟩,⟨2,0x11cdeebce4586934a627370e,0x2101111000,[.raw 2 0x3fdd57f 8 0x12f020132020b04]⟩,⟨2,0x1b0f4dd9525e3ec6902aae58,0x210110101100,[.raw 2 0x3dd775f 6 0x13402013602]⟩,⟨2,0xd40704deb0d631e460e199e,0x1100100121100,[.raw 2 0x17df75f 8 0x12c020b04013302]⟩,⟨2,0xfcc27559de79bc72560fbe2,0x100100121100,[.raw 2 0x37df75f 10 0x13a020b040133020c04]⟩,⟨2,0x199f7a43ce12ced3bdb2fd2e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020b04]⟩,⟨2,0x1f35724c10c005195b4a22c2,0x1001100211000,[.raw 2 0x1f5fd7f 34 0x1310201af39028937072b04c423182001801f241e181a24164615180e5e0d04c919]⟩,⟨2,0x2de447833436b75cb72621a,0x102101110000,[.raw 2 0x37dd5ff 12 0x1390136012f060132020304]⟩,⟨2,0xa498a51ab56f5e915a6ad8a,0x100100110200,[.raw 2 0x37df5ff 14 0x13a013901360601320206020306]⟩,⟨2,0x104462d96d7858e3a6aee1a2,0x100101110200,[.raw 2 0x37dd5ff 13 0x1937012b012619070132020304]⟩,⟨2,0xd22f43bc65774475fc126f2,0x100121100,[.raw 2 0x3fdf75f 26 0x13a020429012703261e210a1f1e1a0a160a120a0e7e0d02d415]⟩,⟨2,0x14fc818ee4a84fb950654476,0x100111200,[.raw 2 0x3fdf57f 27 0x13a02012a0329012703261e210a1f1e1a0a160a1201880e02d415]⟩,⟨2,0x1ac5f5bc8055b573db69d1c,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12d020133020b020306]⟩,⟨2,0x6db6e7d5fc97b4b53836204,0x10100121100,[.raw 2 0x3ddf75f 10 0x13a020a040136020704]⟩,⟨2,0xef287e35f5ecb7b9c5e7bc2,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1320224020b06012f02]⟩,⟨2,0x10f8aa1e6e1af95a3b2873fc,0x100101210001,[.raw 2 0x37dddfd 28 0x13702193a6438019632642e032b0527032601fa233c16320302ac15]⟩,⟨2,0x5911df563c40d921fd5de9c,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,0x8a60331f7ca38a06d5c0026,0x110011200111,[.raw 2 0x35f5fd5 34 0x1af39028937072b04c423182001801f241e181a24164615180e5e0d04c919013102]⟩,⟨2,0x420e810923f07a4ec4e9bf2,0x110110200100,[.raw 2 0x35d7fdf 16 0x1390201360132012f0224022302030c]⟩,⟨2,0x111df3ad2948d36d54b79d42,0x1101001020011,[.raw 2 0x177dff5 10 0x1360201340133012c06]⟩,⟨2,0x17ae162a0d184667340886a,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13602013402]⟩,⟨2,0x166c2278dd89dacf90ae6afe,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x1360132012f022402230a013402]⟩,⟨2,0x7accd90415dd1977995586,0x1011010200110,[.raw 2 0x1d77fd7 32 0x64397d3301af327d31642d042b092702ac2314160a101e0d02de170137020304]⟩,⟨2,0x2fe2c4532277675b9cfa47e,0x1001010120101,[.raw 2 0x1f777dd 14 0x13a01320130022302070a013802]⟩,⟨2,0x34dfbfe8948f7dfccd9b7ca,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1320224022306012f020b04]⟩,⟨2,0x209b28e6ced2ec37b79b0bc,0x1010010201111,[.raw 2 0x1df7f55 16 0x1320224022302030801390136012f06]⟩,⟨2,0x179c7222075f8bdbc72a34,0x1001001010211,[.raw 2 0x1f7ddf5 12 0x13a01360132020608013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t443.length) := [(0x86e6e1c08965b2b1e69c3bec,3,15),(0x1525a2b641446031563b7d64,13,13),(0x178efc9875458adc9929d28,13,22),(0x3b7a9f56dcd0a977abd29bac,14,53),(0x3fc5fe4cf880e141ceb7118,15,22),(0x6285250b46d9820e9df5720e,15,58),(0x10bb4ea242d1790b38b1064c,16,50),(0x498fc0e84692bb0bda72228c,18,54),(0x1df751d7b68d7fedc66a30a4,18,56),(0x1cf1d6f4c8567c33a6b25634,22,22),(0x1635178f9d34cb6acfdc01bc,22,26),(0x181544aef10f841cc3982a8,22,41),(0xbf2b5a4c57232e26587c16,22,43),(0x96bc32e04676e1795c9869a,22,45),(0x17d86d43174b6c4b39c7df0a,22,50),(0xca4983a5fbe7bc7819197c,23,23),(0x284c5987d96306e7c730dca0,23,55),(0xe1fb78c4cb3a611bee626c4,23,58),(0x10efd21d167e3b94e1ca47fd0,24,35),(0x43c0cd6993f6210b1f8ae6dc,24,58),(0xb835a992e51065b101aeaa0,25,31),(0x2555a113788ac5c2e2949808,25,40),(0x9a7df71929d00f8bcb3eff6,25,49),(0x13e785b0ffeaa1cd5fa2c1ad8,26,36),(0x28b18fe37756bf85b36901a4,27,57),(0x195299c28b1d884b48f53e44,28,36),(0x88ed61535aeb605049a4e5a,28,45),(0x46a992c7b80d17e81a5a2524,28,58),(0x9c22de0bc6e3a77bba742bc,29,29),(0x1d7e829334f401bcc2aa946,29,43),(0x1e242ff94935e542477f5874,29,55),(0x1267f4c6e641cc947b4025c4,30,31),(0x41319011d799ce77f3650c9c,30,36),(0xd68c8ef1b28b9395466f734,31,31),(0x2e2c5e223935142b1fac9764,31,32),(0x186c3e69d92ccfc47d4c48e,31,41),(0xc7a646d72dee66c5d84b886,32,49),(0x4913921d674bf256aeb54abc,33,55),(0x16e0db51e3ab6342c13e39fe,33,56),(0x65acdd22b1c3fde1efe5cc0,35,41),(0x4ca2637579e8460c54e8474,35,42),(0x3f2ccf702aa1617af75f1e,36,41),(0x89dc60356894ffd6e6bd5d6,36,42),(0x1016459c12e4b565cdf3cf18,36,43),(0xd07b07193e1e85c5d36ee46,38,49),(0xaebb43d51bfec0310979fa7,38,57),(0xd69c61bb49473233fa95e80,38,58),(0x867be34805491a00f75e04,39,45),(0x184da67269484cce564cf85,39,47),(0x591a9e2a0df05c54ce6b765,39,50),(0x697e1fdf063ed5c79be4d63,39,51),(0x8584e6f5e3c4ebd93231bb9,41,51),(0x2b2764585a56a71a53fb7f,41,56),(0xe46e26ff2b965f2f85bcc,42,43),(0x2aee91f1cb04bb2196a2f4b,42,47),(0xb93f2fd2d199d5c14e838f,42,57),(0xa0aedc886cd6dacfa2d2236,42,58),(0x7bfa610d39955e7baf0fd5,43,43),(0xe506d72655bd46f928a0cac,43,49),(0xfe25ce0e2bde6f4001c128,43,50),(0xda53f60d46372c69eee6c9c,43,53),(0x49ccb244b4eb26ebf3831d1,43,55),(0xb2e65b45c289b387747bfb98,47,47),(0x33a69589d7735f134f0ec4bd,48,53),(0x37dd6ddb61602ebbbc080f4f,57,57)]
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
theorem conclusion : AffineWireTree.Solves t443 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N443

namespace W113Vega13.C04.N444
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t444
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t444.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x14a1f927,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020b04]⟩,⟨2,0x1962874,0x210110101100,[.raw 2 0x3dd775f 6 0x13402013602]⟩,⟨2,0x8a4f97f,0x1001200111000,[.raw 2 0x1f7f57f 26 0x13102193932374b2d022b0229641f281b14150a0f1e0d02ac15]⟩,⟨2,0x419a621,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013a02]⟩,⟨2,0x5a7bc33,0x110211000111,[.raw 2 0x35f5fd5 26 0x193932374b2d022b0229641f281b14150a0f1e0d02ac15013102]⟩,⟨2,0x7429d11,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13602013402]⟩,⟨2,0x3aeaa8,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,0x3e77841,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,0xa00e34,0x2101111000,[.raw 2 0x3fdd57f 8 0x12f020132020b04]⟩,⟨2,0x15627ba,0x102101111000,[.raw 2 0x37dd57f 8 0x12f020b04013202]⟩,⟨2,0x19588b1,0x1011010200110,[.raw 2 0x1d77fd7 32 0x64397d3301af327d31642d042b092702ac2314160a101e0d02de170137020304]⟩,⟨2,0xae8ec7,0x100101211001,[.raw 2 0x37ddd7d 32 0x13702030464397d3301af327d31642d042b092702ac2314160a101e0d02de17]⟩,⟨2,0x35cff32,0x1010010201111,[.raw 2 0x1df7f55 16 0x1320224022302030801390136012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t444.length) := [(0x3f1ad,0,0),(0x7e11f,0,1),(0x7e43d,0,2),(0x7e26c,0,3),(0x7e124,0,4),(0x7e2ab,0,5),(0x7e284,0,6),(0x7e1ca,0,7),(0x7e256,0,8),(0x7e2b9,0,9),(0x7e029,0,10),(0x7e2c2,0,11),(0x7e2bf,0,12),(0x18feda7be,0,35),(0x16bf9aad9,0,36),(0xc1c8b122,0,49),(0x176e73ee,0,58),(0x3f351,1,1),(0x7df0c,1,2),(0x7e13b,1,3),(0x7e415,1,4),(0x7e11b,1,5),(0x7e153,1,6),(0x7e2a0,1,7),(0x7e21d,1,8),(0x7e0fb,1,9),(0x7e578,1,10),(0x7e3bb,1,11),(0x7e26e,1,12),(0x3f345,2,2),(0x7e003,2,3),(0x7dd6d,2,4),(0x7e386,2,5),(0x7e482,2,6),(0x7e299,2,7),(0x7e488,2,8),(0x7e3f8,2,9),(0x7df02,2,10),(0x7e2df,2,11),(0x7e1ee,2,12),(0x3bfff1a8,3,3),(0x7e382,3,4),(0x7e307,3,5),(0x7e24b,3,6),(0x7e335,3,7),(0x7e2b8,3,8),(0x7e338,3,9),(0x7e273,3,10),(0x7e1ea,3,11),(0x19a3ca1dd,3,12),(0x152ae374,3,16),(0x18694d065,3,36),(0x6eb7d65,3,39),(0x9ce6b92b,3,44),(0xe6c84fea,3,50),(0x59af14a,3,53),(0x32dda3eb,3,56),(0x3f354,4,4),(0x7e1bd,4,5),(0x7e0e5,4,6),(0x7e31c,4,7),(0x7e161,4,8),(0x7e0d5,4,9),(0x7e5d7,4,10),(0x7e2aa,4,11),(0x7e2fd,4,12),(0x3f139,5,5),(0x7e26b,5,6),(0x7e1a4,5,7),(0x7e22d,5,8),(0x7e260,5,9),(0x7e193,5,10),(0x7e232,5,11),(0x7e2ea,5,12),(0x3f18a,6,6),(0x7e1de,6,7),(0x7e278,6,8),(0x7e32c,6,9),(0x7e0f4,6,10),(0x7e133,6,11),(0x7e175,6,12),(0x3f0c6,7,7),(0x7e16a,7,8),(0x7e12d,7,9),(0x7e305,7,10),(0x7e23a,7,11),(0x7e38d,7,12),(0xab9c767,7,28),(0x9372ff,7,29),(0x1abaec617,7,35),(0x592d6bc3,7,50),(0x3f100,8,8),(0x7e213,8,9),(0x7e142,8,10),(0x7e217,8,11),(0x7e299,8,12),(0x3f1a3,9,9),(0x7e17b,9,10),(0x7e210,9,11),(0x7e28c,9,12),(0x3f278,10,10),(0x7e0e7,10,11),(0x7e0fc,10,12),(0x3f15c,11,11),(0x7e1e7,11,12),(0x3f08c,12,12),(0x3d2ab44,13,35),(0xb529cb6,13,50),(0x36b26b5c,15,35),(0x8785c95,16,50),(0x82315f,20,43),(0x15ad50d8,21,35),(0x5ccdb1,21,43),(0xeb3d3,22,43),(0xb8835,23,43),(0x305a858,24,31),(0x29b5ca81,24,36),(0x2af4821c,24,49),(0x8f0bcb,25,51),(0x13f8cb2f,27,35),(0x78e6a1b,28,35),(0x4ef9b3,31,43),(0x3f0c6f2e,31,51),(0x4ea74b51,31,52),(0x4b3425f3,31,55),(0x5f6474c,31,57),(0xebc17d7,32,34),(0xa733211,32,49),(0x17e3214,32,57),(0xdb8d560,33,35),(0x46785a89,34,50),(0x1a2314e2,34,51),(0x3da29457,34,56),(0x1902a94,35,41),(0x274bcac,35,42),(0x26edb1c6,35,55),(0x1488333b,36,43),(0x79b822e4,36,48),(0x649f5af,36,50),(0xd7618d4a,36,51),(0x96d1b66f,36,52),(0x1287a1,37,43),(0x16254f2,40,43),(19127,42,43),(0x812186,43,45),(0x34ae07e,43,50),(0x578b5d6,43,53),(0x19afb44,43,57),(0x149cf8d8,45,49),(0x4482406f,45,57),(0x3c6effe,46,50),(0x99a6d26,48,49),(0xb5f3a9ce,49,51),(0x7a04f530,49,53),(0x8a9bff20,49,55),(0x671f2d38,49,57),(0x30dbe5b8,50,50),(0x370ac95,50,56),(0x41aa708f,51,58),(0xc1dfea0,55,57),(0x441e7304,55,58),(0x11b151ed,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2178c,![7,11,-4,7,17,-8,-19,-9,-8,-30,4,30,40]),(0x4f2e6,![22,-34,40,3,-33,7,10,-13,7,4,-33,16,22]),(0x1a0875,![9,-9,16,14,-5,-6,-3,-19,-6,-18,-2,24,40]),(0x44dbb5d,![1,4,-3,1,0,-1,-1,-2,-1,3,0,3,0]),(67740,![11,40,-33,10,-1,-8,-13,-18,-8,26,-4,31,-4])]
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
theorem conclusion : AffineWireTree.Solves t444 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N444

namespace W113Vega13.C04.N449
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t449
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t449.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5453ff765ff7d8,0x1112010000111,[.raw 2 0x15f7fd5 19 0x5360a350532021b0216020f040d140f012f02]⟩,⟨2,0x8b3e63c82925b8,0x1110210000111,[.raw 2 0x15f7fd5 21 0x5361e351e32012946240a1f0a0f020d3c11012f02]⟩,⟨2,0x24aacb70f936358,0x1001200111000,[.raw 2 0x1f7f57f 17 0x131020536052d041f021d0219020e0a0d]⟩,⟨2,0x5954806f0e95a0,0x100101111200,[.raw 2 0x37dd57f 23 0x537053505340530052f0620021f02190a0b0f13013202]⟩,⟨2,0x1b9fc1c47937488,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,0xd0db6c38f688c8,0x1011010000211,[.raw 2 0x1d77ff5 23 0x132020537053505340530052f0620021f02190a0b0f13]⟩,⟨2,0x11c9d6582c5e6c8,0x1100100201100,[.raw 2 0x17dff5f 25 0x133020a3705360a320a2f1e23041f061d0819020d1e0a1915]⟩,⟨2,0x227d145f421cdc0,0x110111200,[.raw 2 0x3fd757f 10 0x137020135020a020606]⟩,⟨2,0x15f49f0762df76e,0x1000010201110,[.raw 2 0x1ff7f57 17 0x134020536052d021d041c0219020e0a0d]⟩,⟨2,0x5ab269504a614a,0x1000010101120,[.raw 2 0x1ff775f 24 0x134020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x604b2b46675a08,0x2000010101110,[.raw 2 0x3ff7757 8 0x134020130020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t449.length) := [(0x1001e7f67ce33f70,0,0),(0x2a3909622fbd1610,0,10),(0x19a90afa0afdf300,0,36),(0x73ba457a6125dd8,0,49),(0x4877521c7960f70,0,50),(0x10f827f8a846e778,3,44),(0x6aa1cea13043fc4,3,55),(0x47a8f239551ba0,10,33),(0x6941dda5b6197a0,10,35),(0x36a14242741fd30,10,45),(0x23bef31a8b793620,10,50),(0x22d9ef53b4d013a0,10,55),(0x1e6913a5485690,13,18),(0x812f6974da8a00,13,25),(0x9ae71fc683f920,13,26),(0x212173c990984f8,13,33),(0x53e5df7d025ac10,13,35),(0xae91892f6bd520,13,40),(0x8625c03e0ef68,13,43),(0x38d394b0a556760,13,44),(0x2c58cfeb596e250,13,47),(0x36044e96e700ecc,13,49),(0x128d8e5736e06e4,13,52),(0x25174ddb8b90c90,13,53),(0x38064915f6c1b54,13,55),(0x760c4df8052090,14,14),(0x6a489554cee117a,14,52),(0x22b7c0532dd3c50,15,35),(0x2a60cb05a2634ae,15,52),(0x204559b2c3541c,15,55),(0x21b8c0c567e249c,17,52),(0x25aee600dee58b4,18,52),(0x1ef347e5ddb58e8,21,50),(0x87eb58fea4de840,23,35),(0x3b1d6fca2d08470,23,49),(0x41a3103686fe8a6,23,52),(0x37235a4ef5d1bc0,25,36),(0xcbdaa444f5b060,25,47),(0x29059c954186c80,25,50),(0x1d048e94131d25c,26,52),(0x1797f886108bfc,29,43),(0x19ff9850ed42dc0,29,50),(0xae6d0755b24b5c,29,55),(0x278a61c51740660,31,36),(0xa16da87ccdb830,32,32),(0xba1eec75ecdf3b8,33,36),(0x219c03762785db4,33,52),(0x263c8a42cf75298,33,54),(0x1ef14cafb395398,34,55),(0x20485a0febc4aeb0,35,36),(0x6fed08a531d0f5c,35,49),(0x805db5a5e5f4730,35,50),(0x866f0c16dd28870,35,54),(0x50482cb6a0a7000,36,50),(0xec9afdb0487f548,36,55),(0x1d8df06fc56b0c,38,45),(0xa393902dc0554,38,53),(0x1d9bf8c171b88,43,43),(0xa282b3225cbb62,43,45),(0xac264ed2285a61,43,52),(0x1cf820d2bb23a0,43,54),(0x510073de0a08ad6,44,49),(0x3365289f4b693f6,44,52),(0xa61524ad5636400,45,47),(0x4a3d4c036e5d6c0,45,49),(0x3caaa5251b76b0c,45,54),(0x10ed312701daeec,46,53),(0x645119dd3193250,47,47),(0xce1f9b0f71c74c,47,48),(0x6e3bc17d15fec60,48,48),(0xc7290fa9bb4c6c,48,49),(0x4bec484ca59e8aa,49,49),(0xc76025de98baecc,49,53),(0x41bb598c649704e,49,55),(0x2a4609edec86e44,50,50),(0x1135a4972367183,52,52),(0x33ce55680d3a170,53,53),(0x6842fdf2a065220,53,54),(0x106343a0486ea42,54,55),(0x4395d21b8d7c9bc,55,55)]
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
theorem conclusion : AffineWireTree.Solves t449 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N449

namespace W113Vega13.C04.N450
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t450
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t450.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xa19730c0a33cf84592,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020704]⟩,⟨2,0x11ab9399e240b699c2,0x1112010000111,[.raw 2 0x15f7fd5 19 0x5360a350532021b0216020f040d140f012f02]⟩,⟨2,0x2d3ee49d821421e13e,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,0x66082288f72e1bb66,0x1102010000111,[.raw 2 0x17f7fd5 10 0x135020704012f020a04]⟩,⟨2,0xde3aca726873b65d8,0x110110201100,[.raw 2 0x35d7f5f 32 0x136025f3705315f2c042b02210220261c50190216021502130212020d01cd1b]⟩,⟨2,0x4bf67657f0bea2b18,0x1110210000111,[.raw 2 0x15f7fd5 21 0x5361e351e32012946240a1f0a0f020d3c11012f02]⟩,⟨2,0x18b46a02a4c5557d9c,0x1001001210011,[.raw 2 0x1f7ddf5 32 0x5f3705315f2c042b02210220261c50190216021502130212020d01cd1b013602]⟩,⟨2,0x1451ab237d2f00bc38,0x1110010200110,[.raw 2 0x15f7fd7 32 0x48d37088136048d3403f42d162b012a0b2904a623140f02b60d08b315012802]⟩,⟨2,0x2c41b816076810d840,0x110211000111,[.raw 2 0x35f5fd5 17 0x536052d041f021d0219020e0a0d013102]⟩,⟨2,0x8a881e611176cebf0,0x1001200111000,[.raw 2 0x1f7f57f 17 0x131020536052d041f021d0219020e0a0d]⟩,⟨2,0x818ab60b56219e638,0x1000010201110,[.raw 2 0x1ff7f57 17 0x134020536052d021d041c0219020e0a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t450.length) := [(0x4813d335cc5375a1f0,0,22),(0x339738b2fe18f2e294,0,41),(0xaf9cf4dbe9f82cd4b8,0,49),(0x8ae417352bfe756ae4,3,23),(0xac324d2b66d0632250,3,28),(0x4dbc65d3d798ec5bb8,3,31),(0x1a7d7ff241beaeb51e,3,41),(0x16e8c7291a5443da7e0,3,55),(0x2147648ee236c880a4c,4,29),(0x1452c295c5f09556436,4,54),(0x2069b847ac1b59222b8,7,10),(0x1d322283dbdbf1cfc44,7,22),(0x11a1b72c6a7e6502fa0,7,29),(0x3349f2c7b154cb9db8,7,43),(0xed91019c5fc5ce9dc,13,13),(0x2e0e94f691fc98c84,13,31),(0xbb2978049e7da2c81c,13,35),(0xe5c3e3fcc8a1fe9152,13,52),(0x5af45ddb398155c7e,13,55),(0x4ebd41e12fb4585f94,14,52),(0x10f5a83e47c8f8efb0,23,44),(0x757ca31d1ccc319232,23,52),(0x55bac68ec042f50e70,24,34),(0x326d9803fbcf997134,24,36),(0x4e754e488399a7c926,24,49),(0x77b6e6518071fbcb08,24,52),(0x25a92d8c41bb2d7a14,24,54),(0x1f85f70b5ffe2ff38,25,43),(0xa0320da0511e750a04,26,36),(0xb31f42082802259a08,26,52),(0xaf428bcacca4f1d6fa,26,55),(0x1d60872b30691ea0c,29,31),(0x5ce9f4b33064348058,29,32),(0x24135338cc9a99e7e,29,43),(0x2a80bd5294ee0b02,29,53),(0x299d38a6bfc58a29a8,31,33),(0xf1ea3ed02fb0a8c228,31,35),(0x5c009a90ed7fc44a10,31,40),(0x4f645efbe0684356a,31,49),(0x7bea448b1fba4f08c,32,36),(0x5fe79c5f62c0e464b4,32,49),(0xcca1977ba8d11b8978,32,50),(0x1ac5661f3743784e766,32,52),(0x67ec0a46baa89480c4,32,53),(0xcde5fd5a84b8dc9238,32,54),(0xe5d8e3c7a520bcf0c2,32,55),(0xb7a42d9a061a41d9f0,33,36),(0x31c6039d987ed21612,33,46),(0x26d9034406679d103e,33,52),(0x6ad751116eca30a4c,33,55),(0x1619dfb81dde494422,35,41),(0x1c24fe236c8da0a0ea4,35,55),(0x3ae0068d499869727a,36,43),(0x32d332cfd7213ddd264,36,45),(0x2d4c101549bbf70a00,40,40),(0x87ffe5cfaf45da028c,40,47),(0xce582e01c4e6e0a2ca,40,52),(0xa6b5fad070def2847,40,55),(0x18fa1f5383e4dd5674,43,47),(0x16fa30762ab76e175e,43,50),(0x2244e08e30f321f9e0,43,52),(0x135b5906f1d79067c5,43,53),(0x25ede6c9d799c4c28e,43,54),(0x26c558f96fc128a707,43,55),(0x933f506aa158d1560f,44,46),(0x1441e7e7c4c77565a5f,44,54),(0x284e244bd6837dc103a,45,47),(0x43a5b7273ddff81869,45,54),(0x142ad72d02f27ebd7f2,47,47),(0x60da971027ffde7998,47,48),(0x413cc3ca3a71732d43,47,53),(0x2ec4feb90c7f1ef221,48,52),(0xe9ababd83705fd27c5,49,53),(0x1937aced6778a55d8ac,50,50),(0x2e5abcdfbe0acbd69c,50,52),(0xa2175ada627151a6db,50,54),(0xa2175ada627151a6db,51,53),(0x4fb65afb011c05a67b,53,53),(0xe9ababd83705fd27c5,53,55),(0x16476abc44607eb6fc9,54,54)]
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
theorem conclusion : AffineWireTree.Solves t450 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N450

namespace W113Vega13.C04.N452
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t452
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t452.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1ec1c,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,0x2f5f8,0x1001000111200,[.raw 2 0x1f7f57f 17 0x13702052d0a240a23041f041b020d0f0d]⟩,⟨2,0x1e1c0,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,95471,0x2100100101100,[.raw 2 0x37df75f 10 0x133020136020a020706]⟩,⟨2,28667,0x1102010000111,[.raw 2 0x17f7fd5 10 0x135020704012f020a04]⟩,⟨2,30319,0x2110100101100,[.raw 2 0x35df75f 10 0x133020a040136020704]⟩,⟨2,36644,0x2110110101100,[.raw 2 0x35d775f 10 0x133020a020706013602]⟩,⟨2,2890,0x1110210000111,[.raw 2 0x15f7fd5 23 0x14351432052546241422061f021b060f060d2d13012f02]⟩,⟨2,0x26182,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x136020133020a020706]⟩,⟨2,0x1872b,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102052d0a240a23041f041b020d0f0d]⟩,⟨2,35001,0x1000010201110,[.raw 2 0x1ff7f57 23 0x134020f2d05251423041d0a1c041b020d0a070a001e13]⟩,⟨2,34896,0x1000010101120,[.raw 2 0x1ff775f 24 0x134020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,36589,0x110211000111,[.raw 2 0x35f5fd5 17 0x52d0a240a23041f041b020d0f0d013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t452.length) := [(2544,0,0),(5712,0,1),(6367,0,2),(6345,0,3),(7610,0,4),(7091,0,5),(6307,0,6),(5300,0,7),(6599,0,8),(7620,0,9),(0x5b1de8,0,10),(5648,0,11),(7001,0,12),(0x10e93a,0,13),(0x1bd38b,0,35),(26631,0,38),(2691,1,1),(5979,1,2),(6575,1,3),(7602,1,4),(7412,1,5),(6143,1,6),(5458,1,7),(6826,1,8),(7912,1,9),(5104,1,10),(5326,1,11),(7225,1,12),(3191,2,2),(7336,2,3),(7055,2,4),(7031,2,5),(5972,2,6),(6767,2,7),(6482,2,8),(6470,2,9),(7493,2,10),(6797,2,11),(6380,2,12),(3155,3,3),(6723,3,4),(5869,3,5),(6268,3,6),(6679,3,7),(6338,3,8),(6030,3,9),(7537,3,10),(6853,3,11),(6740,3,12),(0x116333,3,51),(2669,4,4),(5560,4,5),(6801,4,6),(7544,4,7),(6383,4,8),(5119,4,9),(7760,4,10),(7998,4,11),(6029,4,12),(0x3f10d,4,50),(2631,5,5),(7185,5,6),(6484,5,7),(6438,5,8),(5960,5,9),(5962,5,10),(7302,5,11),(6791,5,12),(3154,6,6),(6211,6,7),(6904,6,8),(7536,6,9),(5711,6,10),(5411,6,11),(6734,6,12),(2507,7,7),(6541,7,8),(7259,7,9),(5140,7,10),(6560,7,11),(7633,7,12),(0x64af5a,7,35),(0x30717d,7,36),(4934,7,43),(0xd8dc0,7,45),(0x288edd,7,49),(0x3b07af,7,50),(0xb8093,7,51),(3135,8,8),(6526,8,9),(6373,8,10),(6527,8,11),(6391,8,12),(2831,9,9),(6411,9,10),(7039,9,11),(5763,9,12),(3116,10,10),(7932,10,11),(7997,10,12),(0x21592a,10,34),(0x14899b,10,45),(0x239645,10,50),(0xfdb71,10,52),(0x88bad,10,53),(2782,11,11),(6827,11,12),(2672,12,12),(0x1b67c,13,31),(13455,13,43),(96043,13,45),(70655,13,50),(0x4e287,13,52),(0xca0d0,13,55),(25436,15,34),(0x37722,21,52),(0x82de1,23,49),(0x217a7,23,54),(0x7ad51,24,52),(0x2030f,26,52),(6581,29,45),(0x27e3e,29,50),(0xc305c,31,35),(0x1bc68e,31,36),(0xa4354,31,52),(93949,32,36),(0x9433e,32,52),(0x291a0,34,45),(0x4fee54,34,51),(81525,35,36),(60769,35,43),(89153,35,45),(0x11b9e0,35,46),(0x83324,35,50),(0x2706b8,35,54),(0x8e24e,36,51),(0xf5137,36,55),(5194,37,43),(0x3b3a6,37,53),(15760,37,54),(0x527d0,40,52),(63312,43,50),(93798,43,51),(0xd9a2f,45,47),(0x98270,45,50),(0x47d7b,45,55),(20492,47,49),(70721,47,50),(0x45576,47,52),(0xe3941,47,54),(0x5f0bb,49,53),(0x6f1c9,49,55),(0xbd76d,50,52),(84444,50,54),(0x1936c,51,53),(0x35cb5,51,54),(0x11bf3f,52,54),(0x4f4b6,52,55),(0x21a17,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(167,![9,-4,-16,-5,0,28,-21,31,22,10,37,-40,-18]),(47,![13,35,7,-10,-27,-13,31,27,-4,-40,23,17,-35]),(721,![8,19,-23,-24,-19,10,21,-2,7,19,-40,-29,-12]),(102,![15,-9,-4,-6,27,38,10,20,-14,-13,33,-40,-22]),(340,![36,27,-23,27,-40,8,12,29,3,-26,12,40,-32]),(553,![40,-28,0,36,4,10,-9,16,5,-7,9,6,14]),(0x1ca4c,![3,2,-4,-1,0,1,3,0,0,0,-4,-3,1]),(1403,![1,-11,18,-2,-7,-29,-1,-27,18,-13,-40,27,36]),(1083,![40,39,19,-22,-39,-38,11,29,-6,-27,26,16,-5])]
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
theorem conclusion : AffineWireTree.Solves t452 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N452

namespace W113Vega13.C04.N453
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t453
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t453.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xbc1fb9ebb7bc5fc78e0aa,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020137020904]⟩,⟨2,0x2a9c899046e7449591f6d2,0x1102010000111,[.raw 2 0x17f7fd5 10 0x135020704012f020a04]⟩,⟨2,0x206cbc0e4d88d17b16d494,0x1000200110100,[.raw 2 0x1fff5df 10 0x12d0201370209020306]⟩,⟨2,0x15f3587fed8bd6ce4e8ee2,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,0xab1907ccf7f575f5a4360,0x1001000111120,[.raw 2 0x1f7f55f 38 0x1963601963503a93404f131252b0c263223782001aa1c781a3c1601b40d3203079d1b013702]⟩,⟨2,0xdf9b511c5b3c3ee048594,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,0x1d819134573e28acf23f10,0x1001000110120,[.raw 2 0x1f7f5df 42 0x2c53507cf31058a2d4e2b042922260dd62302841d501a018219321801821601dc0d0f9e1b0137020304]⟩,⟨2,0xc9a6c62a86297a408afc4,0x1001001010021,[.raw 2 0x1f7ddfd 15 0x136021937012b012632223203190b]⟩,⟨2,0x28f3273efbd8639bd8c12,0x2110100101100,[.raw 2 0x35df75f 10 0x133020a040136020704]⟩,⟨2,0x31dba371ed97846646ae44,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x136020133020a020706]⟩,⟨2,0x1b58067c017e881ba5d4a0,0x110211000111,[.raw 2 0x35f5fd5 35 0x4a63702932d0b2b012a0a216e2001e61f01e61b7819780f6e0e04a6000b9119013102]⟩,⟨2,0x17132b95c5386e4fe7254a,0x1001200111000,[.raw 2 0x1f7f57f 35 0x1310204a63702932d0b2b012a0a216e2001e61f01e61b7819780f6e0e04a6000b9119]⟩,⟨2,0x1427b437014b7fac2cb398,0x1000100210100,[.raw 2 0x1fdfddf 12 0x12d02013702230209020308]⟩,⟨2,0x1f52be30bbb19b2105e876,0x1000010201110,[.raw 2 0x1ff7f57 33 0x1340232371932193001fa2d0429012602de23141d01c81c5a1b0a18280d048d19]⟩,⟨2,0xad7de60bbd824e861ba50,0x110211000110,[.raw 2 0x35f5fd7 13 0x1937012b012619070131020004]⟩,⟨2,0x6ce727c05b2475a45c9ee,0x110110101120,[.raw 2 0x35d775f 15 0x1937012b012632223203190b013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t453.length) := [(0xf67e508ea6c437f9d34e10,0,13),(0x2517890a1b82794916436c,0,15),(0x38e780173e7df321245a8,3,22),(0x17514b33cd283e6a82d734,3,23),(0x733d337095c48bbe4236fc,3,31),(0x1d3e96eba08e39114215ec,4,13),(0x10d6b24f3ee72052d8258,4,38),(0x11240217b5db5ae9edd4,7,38),(0x21120e29daa1ec7d3508d0,10,45),(0x1bcb2d258f9a2c82ee13e7e,11,53),(0x1798cf09e73e481ad0f5a0,13,24),(0x256ac1b691c4eb255c3b0,13,26),(0x129495f3d3ac81b3b9fb54,13,32),(0xb47e3447763dce7c21054,13,54),(0x367dd79e45b3f9aab2b368,14,34),(0x1e75d6a95e58d446c4d3c,15,15),(0x50d6f82a11e412dee27a3a,15,50),(0x3adc2d0f5055d06b4e85d8,15,51),(0xe0477d7ed178e3d170bdd0,19,35),(0x3d2f6813a4fcfd9ac66430,20,35),(0x6af0d33c715ee0a5029ed4,22,50),(0xf5988f3f76347c18bb48,22,52),(0xd4a5b237f9d7bac4ba88,23,23),(0x45d9b0f7a68003af8d777c,23,35),(0x601529792f5a1d32728788,23,49),(0x8f6903af32c97eeea04e4c,23,52),(0x1999dbd274291d82b50d80,24,35),(0x5520c6bd289f8a6dda4f9e,24,49),(0x333e7b8bbdf8c2426a6fa6,24,55),(0x22d51ae0966bb86bb45fb4,25,50),(0x13519fb59f1c8da6e4a08,25,54),(0xb5b02918aeda08d2a2f8f8,26,35),(0x39e4169b9407617d59ff2a,26,50),(0x4a5cc95f3a78293cd4cdde,26,51),(0x3dbe5f7d58e9efbcbe56fa,26,55),(0x6fff2b42fc79b9c39ae4a0,27,55),(0x25024919abb80e6585e790,28,55),(0x1b7475fb4982a38ff5ee52,29,53),(0x4542a20728327a4651a40e,30,50),(0xd9111b71ae74d51e3b54,30,53),(0x5747c4315a072fd4e8327c,31,55),(0x629e283e8de1d4ba6c2986,32,49),(0x27940c3ae31b443af74c78,32,50),(0x68efc1939217acd4149ed8,32,52),(0x5b6dc513ac44e8a03e22c4,33,35),(0xcfa204b42681b8dbd93a2,33,50),(0x4e77f15cfe4dfdbe5ee954,33,51),(0x1bc0e4157deece4cc3c56e,33,52),(0x164bfd1ec9ff3b5cfcbb74,34,38),(0x118911bb460af3ab4492b80,34,51),(0x5bb1a2e7e32b037ef7fa,35,41),(0x415e095eb38d6d39460b2,35,43),(0x10e36643fddf95ef66b0d,38,43),(0x3319ac7b59e6d8009362a,38,45),(0x65f1c8b1cec2b895574e4,38,52),(0xc9099fef5e72f19c630d0,38,54),(0x49919e8f4ad415d33a9,39,43),(0x5e5b39841507842e097c93,40,49),(0x17558441982c3857c9304c6,40,55),(0x340043a35ab2c9d1adceb,41,50),(0x3ea5a110df0b8dcf7692d,43,47),(0xe941d552e22bd0fb649ea,43,50),(0x1014eaf18e1c0fd394987,43,51),(0x22c47e7f8c8f3e989238ae,43,52),(0x1482b932610d35109e3730,43,53),(0x2799ca8c45445badc244ab,43,55),(0x363cc3c7463aba1acef209,45,45),(0x509a9294989c48c7f5f63e,45,49),(0x4ac0f6ed0ea6231519c85,45,55),(0x119023438c78701f44bb8f6,46,50),(0x14752cb67483c1c3f8605cb,47,47),(0xba79d998c04edb33147bfb,47,53),(0xbabf043f0915304463060,51,51),(0x131a7204306ceeda8392a99,51,53),(0x2f9ec6d0426051895c646b,52,54),(0x1767d42380f5b35a93d5a2d,54,54)]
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
theorem conclusion : AffineWireTree.Solves t453 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N453

namespace W113Vega13.C04.N457
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t457.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x104562a3c31febc32592,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,0x4ff4c236b6556cb7f636,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102052d0a240a23041f041b020d0f0d]⟩,⟨2,0x12b9b15167f532419c6c,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,0x3ba0676e3e938c35aeac,0x2100100101100,[.raw 2 0x37df75f 27 0x133022d363235323205312d2f022b022102170215120e2a0d6917]⟩,⟨2,0x220c7423518298318cbe,0x2101111000,[.raw 2 0x3fdd57f 8 0x12f020132020b04]⟩,⟨2,0x2be7fc6bf9fabcce8356,0x1011010000211,[.raw 2 0x1d77ff5 30 0x132022d3805372d3455302d2f022b50232820141f021904125a0b019119]⟩,⟨2,0xf62c6f0248cf6a81750,0x100101111200,[.raw 2 0x37dd57f 30 0x2d3805372d3455302d2f022b50232820141f021904125a0b019119013202]⟩,⟨2,0xb79b2b20854e5929c4a,0x1100200101100,[.raw 2 0x17ff75f 17 0x1330205350532021f041d021902180a0d]⟩,⟨2,0x3550a0153fa0e30004e8,0x1000010201110,[.raw 2 0x1ff7f57 25 0x1340205370f360535232d0a253c23081d1a1c121b080d5015]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t457.length) := [(0x1acfe4ff813a002bc9ddc,3,13),(0x80af7ca08185c3450ca,3,38),(0x9be5987f33023628d12e,3,45),(0xd76e6ff2202259ec3abc,3,51),(0x81c46049ac5e2b0ff91c,13,14),(0x303170ad846ee3741ce0,13,32),(0x1264dd19a4550bb21f070,13,35),(0xcb1144f55634f15457e,13,43),(0xb60f4c46afb1d21900e6,13,44),(0x59c468a01e47e023d4ea,13,47),(0x8a7ed6c791ec904117c8,13,48),(0xb49a89dc2bdd3db6da4,13,51),(0x74ee6acea1dd6e6cc872,13,52),(0x41fc49bfc4f8bc95c9f2,13,54),(0x5738cd9fd28710dfa1b2,13,56),(0x95208843994683d9b4c,14,32),(0xb38b20b871c782987f64,14,45),(0x233a3664a39f44ecd9a0,14,53),(0x30248f2186e4204e8154,15,35),(0x5f6f70048dcf7ea674,15,43),(0x92c9176e66b5878d0b8c,15,56),(0x1d0e1bf50f756fead00,16,43),(0x1fc9fb811bbd89383ede,16,56),(0x6606e924b31db68b9550,20,35),(0x11534ad3d2ece086c98c,20,54),(0x946b9835669c977548ac,22,50),(0x4eb568b7fe770c6aa4cc,22,54),(0x4cea7fc6de1f4498160,22,56),(0x6150b588bb2d6a452836,23,52),(0x95a801901c29f5165fc,25,47),(0x1f20163e5b9771f25ed4,25,50),(0x2d81e3514817699edd68,25,54),(0x481f99aaebec1ba77a34,26,52),(0x36fff1ca5dc6ba4c00a,26,56),(0x15ca1b426be2473bdb5c,28,56),(0xb8c6f9a9f67d1e04acc,29,31),(0x1eb4b81ce8674dd4962c,29,34),(0x75fa0ade24c2c92399c,29,35),(0x3034479f01a3c6b43276,29,50),(0x5dfbe575e5edab54f68,30,56),(0x18e135bd0ff324646354,31,32),(0xcc54dbbdd265bd162f8c,31,36),(0x291c54882d3a79cfac58,32,32),(0x4a645c2c2e59f7a457c0,32,54),(0x744873476da6adcfc5c2,33,52),(0x386e1126e9b9c46160ac,33,54),(0xbd935c2e1da42007df42,33,56),(0x244bb560b3b24dad9b7e4,35,36),(0x9be5987f33023628d12e,35,45),(0x463998b9b82d6421f0266,35,50),(0x7768b6a42966c0df378a,35,53),(0x1476634f32351ee7913c,36,43),(0xa262930ad90502d1376,38,52),(0x4afbd96b2dd174701b2,38,54),(0xb7b2fa9244184c5a79,38,56),(0x78a9123f8ad4cc9b74a,39,54),(0x12b07b04e86b6be52192,40,45),(0x27ccec7f8673d986551,41,56),(0x14e52dde6705ac578a0b,42,56),(0x97e8e781c97a586015,43,43),(0x62ea92b0561f6b19791,43,45),(0x682b75cb672e21eb731,43,50),(0x193d711853c184b2bb13,43,51),(0xa8e39873e564468ff34,43,52),(0xe6dc962fbf538a1e240,43,53),(0x1fa2cb5ef1b61cbdd3522,45,47),(0x9287c92a942c29fb2a5f,45,50),(0x1902dd73caf678242202c,47,47),(0x455fa6229d9d1606e7a8,47,48),(0xef9644c5493e89006a30,47,50),(0x22428651c596476b9c617,47,52),(0x136bcdc03686d40fbf9ac,48,49),(0x6aaa3c86db7e38bdb37e,49,49),(0x684ce7eca7fa79cfbe30,49,50),(0xa166bfba41a5af35e6ca,49,52),(0x7b8de52d249258941440,49,54),(0x1315b4bad4062f8a6b324,49,55),(0x5330f2703fb087153719,50,50),(0x1a6f952af06192ee25a22,51,51),(0x81fcf6b00edc5f7355a8,52,52),(0x662ef3b6db5c1c3663c3,53,53),(0xc93a99c067890f148d05,53,54),(0x10752af2600f9d38cee72,54,54)]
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
theorem conclusion : AffineWireTree.Solves t457 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N457

namespace W113Vega13.C04.N458
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t458
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t458.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x18600d083a0645e91f2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020138020704]⟩,⟨2,0x90573c9535477963f6,0x2000110111100,[.raw 2 0x3fd755f 23 0x537053605350534052d052c041f0418020d1413013802]⟩,⟨2,0x158c742de23f5f582ea,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102052d0a240a23041f041b020d0f0d]⟩,⟨2,0x153b5d9703528553d48,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,0x4df52c43091ba3ce3e,0x2100100101100,[.raw 2 0x37df75f 25 0x1330205380f36143519320f2f012b02200417040e120d2d15]⟩,⟨2,0x406e0b1535ec0d25a0,0x1110210000111,[.raw 2 0x15f7fd5 21 0x5370a330f321e240a22041f021d040d1411012f02]⟩,⟨2,0x5abba36ba12bb839f8,0x2111001000011,[.raw 2 0x357dff5 23 0x138020537053605350534052d052c041f0418020d1413]⟩,⟨2,0x427750adc5e031b876,0x2111011000011,[.raw 2 0x3575ff5 8 0x138020704012c02]⟩,⟨2,0x3ad977741beac95fc6,0x110211000111,[.raw 2 0x35f5fd5 17 0x52d0a240a23041f041b020d0f0d013102]⟩,⟨2,0x1180e63a136bfb5f14,0x2111001000110,[.raw 2 0x357dfd7 13 0x1938012b012619070136020704]⟩,⟨2,0x73b694bd34ef4e91c0,0x1000010201110,[.raw 2 0x1ff7f57 25 0x1340205370f360535232d0a253c23081d1a1c121b080d5015]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t458.length) := [(0x29cc1dd7b1e337f0cc8,0,29),(0x1d441ebd5fd3baadb6c,0,34),(0x897f6f1a3303219f94,0,41),(0x39e246b2af566dea064,3,25),(0x16b8dbc43178a10130,3,39),(0x364bbb7d1e6dfb60f8,3,41),(0x1df9bbc55e27d701d6aa,3,56),(0x1dcb900053867295234,7,28),(0x14626287d171402e52,7,41),(0x135f38708b2048060cc,13,13),(0x520b52acaf32970951c,13,35),(0x12213b1b2c579b593be,13,52),(0xc9933801a9aed8063c,13,54),(0x1e484c23514d887aace,14,52),(0x15a125655984f033490,15,31),(0x2a3bb42942332081e60,16,54),(0xee3ebd97b0cb3f586e,18,54),(0x2163f3ef1cf001c8994,22,53),(0xe048d0d59f41704396,22,54),(0x3d0ce3e0f033e1dcb4,24,47),(0x667d6cc91a8caec764,24,49),(0x21ce36e616502a9c8f4,24,52),(0x10f281c9485ab995ee8,24,54),(0x3d1a45882d171318868,26,52),(0xa8466acd5547068060,26,54),(0xa142f693dad98bba1e,28,53),(0xd7e394cc66d8c06a96,28,54),(0x52b1cee4e5499b9d80,29,29),(0x2ed642a456ad7f4726,29,32),(0xe43695dfb4e45f9324,29,33),(0xfa46c34da6672123e2,29,40),(0x48feee6ba90aaa85b8,29,43),(0x8a31e4007f36429c75,29,53),(0x159db9b24e2047e80a6,29,54),(0xf48b1ef0bb505e8fdf,29,55),(0x1736c837fdb9157d1b2,31,31),(0x69a678fc6bc7590ca,31,32),(0x29233b7c19437fa9d0,31,33),(0x456fd79d2a1b4ba0c2a,31,34),(0x571500de53eef12c87e,31,35),(0x13ba59e0ebb5b2b893,31,43),(0xcfac81978b15d10d40,31,53),(0x223a8beb4176651736d,31,54),(0x22e24809ed3ac94dc90,31,55),(0x15b04d0a12540a5180a,32,34),(0x24c14357fefb10cc156,32,50),(0x19a8974cd39a7561d12,32,52),(0x2ef548b65cf42aef8aa,33,52),(0x2d4a8947e36906b07ac,34,40),(0x478fee607e3cd1c988,34,43),(0x1fd77e0f33845780bc2,34,50),(0xceec9e37c77ce48d247,34,53),(0xf734dbba3811746a1e1,34,55),(0x1cb91a9904857eabc2,35,41),(0x5b7d5ed484c5df9fca,35,42),(0x3c670b4a8ab24178e5c,35,50),(0x100af9c03c4e9d7bb090,35,56),(0x620342a9454ca2b3ad,37,43),(0x12f4a2372ea2f8ff0a0,37,55),(0x2ba1ede8a5990ac7aa,39,47),(0xb735049b27fb2f4b8,39,55),(0x2b200c270c6ec28d953,40,52),(0x21df40cab0dfda92e6,43,46),(0x599fd5cb620c3bbea7,43,50),(0x63f8df1c01ab4c97df,43,51),(0x8acccc4841d2e8c643,43,52),(0x5b70b13646f1ba3727,43,53),(0x28bb0f87f856f0b512,45,50),(0x3b7b77848f742456001,46,47),(0x1bc3b68729a3f398c7d,46,55),(0x43e1e90a0e10f6bdb4,47,47),(0x61716aa407089f8b6f1,47,48),(0x30b9694e8741a2780f2,48,52),(0x8267a22a56b64e402f6,49,54),(0x9cdbe3efdd78149006d,49,55),(0xaa700e4759902b38754,50,50),(0xd391a706f1626ec069,50,53),(0x36d69f1bbed7139df5,51,55),(0x2513560c5fd3891283e,52,55),(0x37bd27f4bbb952bd267,53,53),(0x644c90a4bbe79faaef5,55,56)]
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
theorem conclusion : AffineWireTree.Solves t458 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N458

namespace W113Vega13.C04.N460
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t460
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t460.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,28885,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,0x219b8,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,93803,0x1011010000211,[.raw 2 0x1d77ff5 12 0x132020138012f012d020b08]⟩,⟨2,0x300fe,0x1000200110100,[.raw 2 0x1fff5df 12 0x12d020137020b0209020708]⟩,⟨2,85136,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102052d0a240a23041f041b020d0f0d]⟩,⟨2,61106,0x1001210111000,[.raw 2 0x1f7757f 23 0x12e020538053705330a2d0a23021f041d021b020e0f13]⟩,⟨2,0x2825c,0x2100100101100,[.raw 2 0x37df75f 17 0x1330205370532022002190218040d0a0d]⟩,⟨2,72303,0x1100210101100,[.raw 2 0x17f775f 33 0x13302070450373735018c32552f372d012616216c1d0a1a16190a180a1502ac19]⟩,⟨2,40779,0x1001010110120,[.raw 2 0x1f775df 23 0xd2b0729012602ac230a1a78183c0d02c50f0137020b04]⟩,⟨2,0x1d0f1,0x110211000111,[.raw 2 0x35f5fd5 17 0x52d0a240a23041f041b020d0f0d013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t460.length) := [(7906,0,0),(15119,0,1),(15250,0,2),(14163,0,3),(14099,0,4),(14466,0,5),(14475,0,6),(14284,0,7),(14420,0,8),(13732,0,9),(15239,0,10),(14898,0,11),(15067,0,12),(0x4344c,0,52),(7695,1,1),(15101,1,2),(14312,1,3),(14548,1,4),(14355,1,5),(14706,1,6),(14269,1,7),(14409,1,8),(14343,1,9),(14642,1,10),(14511,1,11),(14862,1,12),(7568,2,2),(14727,2,3),(14202,2,4),(14701,2,5),(13811,2,6),(14084,2,7),(14773,2,8),(14825,2,9),(14511,2,10),(15170,2,11),(14740,2,12),(7588,3,3),(14893,3,4),(14768,3,5),(14506,3,6),(15005,3,7),(14750,3,8),(15184,3,9),(14576,3,10),(15193,3,11),(14921,3,12),(7710,4,4),(14462,4,5),(15842,4,6),(15069,4,7),(14460,4,8),(14809,4,9),(14270,4,10),(14371,4,11),(14974,4,12),(7800,5,5),(14205,5,6),(15151,5,7),(15617,5,8),(14999,5,9),(15422,5,10),(14559,5,11),(13476,5,12),(7938,6,6),(14854,6,7),(14187,6,8),(14967,6,9),(14510,6,10),(13743,6,11),(15334,6,12),(7554,7,7),(15155,7,8),(15424,7,9),(14685,7,10),(14436,7,11),(14292,7,12),(0xbb668,7,27),(0x1440c1,7,29),(0x21dbbb,7,34),(0x2d07b2,7,50),(0x30041c,7,55),(7799,8,8),(15011,8,9),(15402,8,10),(14515,8,11),(13504,8,12),(7517,9,9),(14577,9,10),(14926,9,11),(14313,9,12),(7527,10,10),(14495,10,11),(13820,10,12),(42813,10,43),(7969,11,11),(15483,11,12),(63560,11,43),(8346,12,12),(0x498e7,13,24),(0x247cbe,13,35),(31435,13,43),(0x2ee8a,13,47),(0xa7561,13,54),(0x662e2,13,56),(3960,14,43),(14863,15,45),(93053,24,37),(0xa281b,24,45),(0x16ddb0,24,52),(0x1b79f,24,53),(15200,24,55),(0x996b7,25,35),(52914,27,53),(33758,29,43),(0x31b50,29,47),(0x4f9b0,29,54),(0x47850,32,34),(1930,32,45),(0x2778f6,34,34),(0x21a32e,34,45),(0x23e228,34,47),(0x32813,34,51),(80592,34,54),(0x6aff90,34,56),(0xac832,35,37),(35194,35,39),(70945,35,43),(0x2d78fc,35,45),(0x1c2e42,35,46),(0x165d6a,35,47),(0xba2c8,35,48),(0x32a3c2,35,50),(0x2686cf,35,52),(0x76879,35,53),(0x2eec04,35,55),(40462,37,43),(0x256ca,37,47),(0xbbfa4,37,54),(0xa8fc0,40,52),(80142,40,53),(1371,43,43),(20195,43,50),(52419,43,51),(83429,43,55),(0xcd859,45,49),(61373,45,50),(0x76591,45,51),(0x1bd37c,45,52),(0x19961,45,54),(0x11cfe0,45,55),(0x6b64e,47,49),(1695,47,53),(0xe5d26,47,55),(0x87fd0,48,52),(0x4b773,48,53),(0x277f4,48,55),(0x98272,50,50),(37556,50,53),(0x23d30,50,56),(0x2f2ef,51,54),(0x2ab24d,52,56),(0x115ac6,53,56),(0xc02c1,54,55),(0x1b7075,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(772,![17,12,-9,-29,9,-2,19,-1,-2,-18,26,-40,-12]),(1579,![26,-6,-39,2,14,2,-24,-18,2,40,-6,-18,17]),(556,![40,15,19,-12,-21,-18,-21,-25,-18,-24,5,18,30]),(46251,![1,0,1,0,-2,3,-3,0,3,0,2,0,-4]),(717,![6,-4,11,-2,-23,29,-30,4,29,1,23,3,-40]),(1889,![8,9,9,-27,11,-12,-5,2,-12,-11,40,-25,5]),(1802,![2,-1,-28,1,1,7,-9,8,7,38,-5,-40,5])]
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
theorem conclusion : AffineWireTree.Solves t460 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N460

namespace W113Vega13.C04.N461
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t461
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t461.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2a3fc,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,30891,0x1001210110100,[.raw 2 0x1f775df 23 0x5380a2d0a23061b02190818020f020d19110137020b04]⟩,⟨2,0x24ddf,0x1000200110100,[.raw 2 0x1fff5df 12 0x12d020137020b0209020708]⟩,⟨2,0x3fd01,0x1001010110120,[.raw 2 0x1f775df 23 0xd2b0729012602ac230a1a78183c0d02c50f0137020b04]⟩,⟨2,0x19693,0x2100100101100,[.raw 2 0x37df75f 17 0x1330205370532022002190218040d0a0d]⟩,⟨2,0x2a8f2,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102052d0a240a23041f041b020d0f0d]⟩,⟨2,7367,0x2011011010011,[.raw 2 0x3d75df5 17 0x5370532022002190218040d0a0d013302]⟩,⟨2,97901,0x110211000111,[.raw 2 0x35f5fd5 17 0x52d0a240a23041f041b020d0f0d013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t461.length) := [(1781,0,0),(3521,0,1),(3288,0,2),(3914,0,3),(4135,0,4),(4037,0,5),(3587,0,6),(4154,0,7),(4062,0,8),(4417,0,9),(4385,0,10),(3540,0,11),(3339,0,12),(0x13bb8d,0,52),(0x1bb65,0,53),(0x11aec9,0,55),(0x1e071a,0,56),(2390,1,1),(4945,1,2),(3629,1,3),(3538,1,4),(3532,1,5),(3294,1,6),(3521,1,7),(3537,1,8),(3524,1,9),(3672,1,10),(3663,1,11),(3580,1,12),(2196,2,2),(3542,2,3),(3521,2,4),(3608,2,5),(3777,2,6),(3879,2,7),(3629,2,8),(4023,2,9),(3581,2,10),(2888,2,11),(3091,2,12),(1917,3,3),(3865,3,4),(3734,3,5),(4397,3,6),(3750,3,7),(3707,3,8),(3679,3,9),(3727,3,10),(3710,3,11),(4213,3,12),(0x1ee634,3,45),(0x10ba64,3,52),(1831,4,4),(4007,4,5),(4100,4,6),(3915,4,7),(4052,4,8),(3804,4,9),(3334,4,10),(4155,4,11),(3854,4,12),(1989,5,5),(3389,5,6),(3838,5,7),(3968,5,8),(4042,5,9),(4094,5,10),(4299,5,11),(3773,5,12),(2253,6,6),(3627,6,7),(3382,6,8),(3152,6,9),(4546,6,10),(3437,6,11),(5072,6,12),(1776,7,7),(3814,7,8),(3600,7,9),(3843,7,10),(4428,7,11),(4229,7,12),(89846,7,22),(0xa789b,7,24),(0xd73af,7,27),(0x21fc64,7,31),(0x5e7aa,7,32),(0x4ba066,7,34),(0x472b5,7,40),(0x404ab,7,43),(0x2767b1,7,45),(0x239a3b,7,47),(0x25b5c5,7,50),(0x18f6d3,7,51),(1971,8,8),(4029,8,9),(4079,8,10),(4280,8,11),(3742,8,12),(1839,9,9),(3612,9,10),(4997,9,11),(3912,9,12),(1291,10,10),(4277,10,11),(3832,10,12),(73792,10,43),(1663,11,11),(2611,11,12),(0x798f5,11,47),(0x205ace,11,48),(2008,12,12),(0x1ec34,13,13),(0x91c7c,13,24),(0x965b0,13,35),(12734,13,43),(28272,13,45),(0x1baa7,13,47),(0x2dbbc,13,48),(0x3e496,13,50),(63965,13,52),(0x4b2e3,13,53),(0x5f02e,13,54),(0xf6f31,15,35),(0x235e9,15,45),(0x3b925,15,50),(0x67eb2,20,35),(0x7dd75,24,51),(0xa705a,24,52),(0x321e7,24,53),(0x9a1f4,24,55),(0x1e4eb6,24,56),(0x19f5b2,25,35),(0x8d4f5,26,35),(16763,29,47),(0x3b138,31,45),(0x62561,32,45),(0x5ada2,32,50),(0x3f551,32,51),(0x6d106,32,52),(0x665e2,32,56),(0x19f4e,33,35),(75611,35,38),(31812,35,39),(17108,35,41),(61602,35,43),(0x2a4121,35,45),(0x3b9830,35,46),(0x19121d,35,50),(31319,38,54),(389,43,43),(14402,43,50),(0x1cfe7,43,51),(59763,43,52),(32828,43,53),(43185,43,55),(57290,43,56),(0xbfd68,45,50),(0x21c62e,48,52),(94522,48,53),(0x541d3,48,54),(46174,48,55),(0x227d01,48,56),(0xcd266,50,50),(0x116f83,50,52),(98367,50,54),(76943,52,54),(18868,54,54),(0x596f2,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(599,![11,3,0,-15,2,15,-40,3,15,22,-2,27,-33]),(282,![9,7,-7,-6,-17,8,23,6,8,2,-40,-1,-13]),(48266,![3,-1,3,-3,-3,2,-1,3,2,-4,3,-4,-1]),(938,![22,-2,25,-4,-8,-5,-8,-20,-5,-28,-17,40,27]),(4982,![6,26,-1,-40,10,-14,4,-24,-14,8,2,-11,-1])]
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
theorem conclusion : AffineWireTree.Solves t461 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N461

namespace W113Vega13.C04.N463
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t463
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t463.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x84d3e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020004]⟩,⟨2,99142,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,0x20fdf,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,24138,0x1100200101100,[.raw 2 0x17ff75f 17 0x1330205350532021f041d021902180a0d]⟩,⟨2,98421,0x1000010201110,[.raw 2 0x1ff7f57 23 0x134020537142d0a251e23061d0e1c061b040d0a002d13]⟩,⟨2,99101,0x1000010101120,[.raw 2 0x1ff775f 24 0x134020329012702261e21661d0a1b141a0a160a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t463.length) := [(44779,0,0),(88507,0,1),(87962,0,2),(89666,0,3),(88666,0,4),(88705,0,5),(89041,0,6),(89314,0,7),(88399,0,8),(88768,0,9),(88669,0,10),(88228,0,11),(88369,0,12),(0x2bb61,0,13),(0x637ecf,0,35),(0x135d1e,0,54),(44919,1,1),(87480,1,2),(87954,1,3),(89247,1,4),(88512,1,5),(88026,1,6),(88737,1,7),(88888,1,8),(88243,1,9),(87972,1,10),(88345,1,11),(88590,1,12),(44995,2,2),(88567,2,3),(87865,2,4),(88741,2,5),(88594,2,6),(88079,2,7),(88517,2,8),(88713,2,9),(89118,2,10),(89099,2,11),(88676,2,12),(45203,3,3),(88609,3,4),(88769,3,5),(89134,3,6),(0x6a34d9,3,7),(88082,3,8),(88673,3,9),(89683,3,10),(88244,3,11),(88146,3,12),(0x48f29,3,25),(0xf1156,3,34),(0x6e19e,3,35),(0x140fdb,3,45),(0x1560dd,3,46),(0xcf087,3,48),(0xf931b,3,50),(0x54c6b3,3,51),(44956,4,4),(88077,4,5),(88647,4,6),(88464,4,7),(88327,4,8),(88148,4,9),(88485,4,10),(87874,4,11),(89191,4,12),(44475,5,5),(88306,5,6),(88902,5,7),(88706,5,8),(88603,5,9),(89174,5,10),(88967,5,11),(87902,5,12),(44729,6,6),(88549,6,7),(88296,6,8),(88977,6,9),(88012,6,10),(88179,6,11),(89162,6,12),(44680,7,7),(88574,7,8),(88594,7,9),(89021,7,10),(88488,7,11),(87919,7,12),(32724,7,31),(0x3ba1f5,7,35),(0xddb40,7,50),(0xbed14,7,54),(44398,8,8),(88605,8,9),(88480,8,10),(88855,8,11),(88356,8,12),(44475,9,9),(88119,9,10),(88630,9,11),(88657,9,12),(45329,10,10),(88941,10,11),(87696,10,12),(0xf2296,10,55),(44605,11,11),(88097,11,12),(8938,11,43),(0x30078,11,50),(0x111fb4,11,53),(44810,12,12),(48012,13,13),(82100,13,33),(0x15e43d,13,35),(0x705c8,13,36),(0x69468,13,44),(0x462a1,13,45),(0x2a8de,13,48),(0xcdeb4,13,49),(0x65256,13,51),(0xd1075,13,52),(0x1a906,13,55),(0x5baa3,14,52),(4070,15,43),(0x1d9a8,17,52),(0x71d3a,23,35),(0x47e78,23,54),(81554,25,54),(18213,29,29),(54474,29,31),(0x2f99d,31,31),(0xbaebc,31,35),(0xc40d2,31,50),(0xa6331,31,54),(0x6eb8c,32,52),(22432,33,52),(53511,34,43),(0xf95b0,34,54),(21638,35,46),(0x465108,35,50),(0x4d9293,35,51),(0x1a8169,35,52),(0x28f157,35,53),(0xfc256,35,55),(0x171311,36,54),(0x69ac92,36,55),(17974,41,54),(11926,43,45),(48342,43,49),(43404,43,51),(79519,43,52),(29351,43,53),(0xf1985,44,52),(8455,45,55),(0x70025,47,47),(0x14ef53,47,52),(0x40d82,48,52),(0x39377,48,55),(45962,49,52),(0x76fe1,49,53),(0x2fe42d,49,55),(0xf6fc5,50,50),(0x2c0aa,50,51),(0x66b54,50,52),(0x108d45,50,54),(0x9946d,50,55),(52594,51,54),(0xb19b1,51,55),(0x6739e,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1496,![19,4,-12,-4,-40,11,11,18,11,25,-37,10,-17]),(17109,![1,-4,3,2,-1,-1,4,-1,-2,2,-2,-1,3]),(68,![6,-40,27,19,-5,-14,39,-15,-16,17,-18,-12,32]),(41388,![4,1,1,1,0,-1,-1,-2,-1,-2,-1,4,2]),(10330,![4,2,-4,4,3,-1,2,3,-1,0,0,-3,0]),(1598,![37,17,-40,39,31,-7,16,26,-12,-3,-3,-30,3]),(502,![12,-23,15,34,-18,17,-3,17,-3,0,40,10,-24])]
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
theorem conclusion : AffineWireTree.Solves t463 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N463

namespace W113Vega13.C04.N464
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t464
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t464.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1b0c9,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020004]⟩,⟨2,0x58c22,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201370207020006]⟩,⟨2,48818,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,0x25d64,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,0x27ab2,0x110211000110,[.raw 2 0x35f5fd7 10 0x1360224040131020004]⟩,⟨2,17628,0x112011000111,[.raw 2 0x35f5fd5 8 0x136020004013102]⟩,⟨2,64488,0x111011000211,[.raw 2 0x3575ff5 8 0x136020004012c02]⟩,⟨2,3713,0x1100200101100,[.raw 2 0x17ff75f 17 0x1330205350532021f041d021902180a0d]⟩,⟨2,73544,0x1000010201110,[.raw 2 0x1ff7f57 27 0x1340205350530142d05251e230a22041d0e1c081b040d0a002d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t464.length) := [(5714,0,0),(11321,0,1),(11340,0,2),(11424,0,3),(11435,0,4),(11439,0,5),(11430,0,6),(11432,0,7),(11419,0,8),(11449,0,9),(11397,0,10),(0x1bd613,0,11),(11419,0,12),(0x59c94,0,13),(0x2af85,0,16),(0x4d83c,0,18),(15724,0,28),(0x16a65e,0,31),(0x72a907,0,34),(0xb929dc,0,35),(0x135af1,0,46),(0xb9917,0,51),(0x2bbaa5,0,52),(0x1fd28b,0,53),(0xb32d9,0,55),(5766,1,1),(11517,1,2),(11390,1,3),(11143,1,4),(11315,1,5),(11495,1,6),(11017,1,7),(11362,1,8),(11459,1,9),(11070,1,10),(11664,1,11),(11448,1,12),(5794,2,2),(11405,2,3),(11063,2,4),(11401,2,5),(11518,2,6),(10965,2,7),(11500,2,8),(11520,2,9),(10886,2,10),(11580,2,11),(11260,2,12),(5759,3,3),(11190,3,4),(11290,3,5),(11560,3,6),(11149,3,7),(11338,3,8),(11415,3,9),(11189,3,10),(11721,3,11),(11653,3,12),(0x24215,3,23),(0xa3684,3,25),(0x3c920,3,29),(0x124c3b,3,31),(0x1f0ba2,3,34),(0x114e84,3,36),(0x1380e6,3,46),(0x160d88,3,48),(1661,3,52),(0x258603,3,55),(6222,4,4),(11674,4,5),(10876,4,6),(12682,4,7),(11467,4,8),(11127,4,9),(12784,4,10),(10480,4,11),(11011,4,12),(0x1eed22,4,34),(0x54954,4,36),(0x10f7cb,4,52),(0x656c5,4,53),(0x11b0ca,4,55),(5843,5,5),(11204,5,6),(11845,5,7),(11665,5,8),(11431,5,9),(11596,5,10),(10826,5,11),(10863,5,12),(5862,6,6),(10772,6,7),(11296,6,8),(11529,6,9),(10754,6,10),(11972,6,11),(11755,6,12),(6455,7,7),(11616,7,8),(11155,7,9),(12928,7,10),(10178,7,11),(10794,7,12),(0xfb938,7,29),(0x720597,7,34),(0x36c358,7,35),(0x1dcad,7,43),(0x455a7,7,50),(0x2efd1c,7,52),(0x28569f,7,53),(0x3e17a1,7,55),(5840,8,8),(11483,8,9),(11310,8,10),(10982,8,11),(10877,8,12),(5787,9,9),(10954,9,10),(11466,9,11),(11291,9,12),(6645,10,10),(10398,10,11),(11290,10,12),(6316,11,11),(12432,11,12),(26670,11,31),(0xb6f5a,11,50),(0xb1bb0,11,52),(6276,12,12),(86564,13,31),(0x402e4,13,35),(90468,13,50),(9820,15,31),(5618,23,43),(21559,24,31),(0x94802,24,34),(0x316a2,24,36),(0x97e3e,24,52),(0x261c5,29,32),(0x5b102,29,48),(0x591ff,31,32),(0x56a20,31,35),(22964,31,43),(0xb8102,31,50),(0x64764,31,54),(0x1b6b99,32,34),(0xb5f7c,32,36),(0x554d1,32,49),(0xad9c3,32,52),(0x39266,32,55),(0x31ec4,34,43),(0x42f80,34,48),(0x27572,35,46),(0xec3c2,35,50),(0x2d798,35,53),(0x6f36d1,35,55),(0x22308,36,43),(0x26115,36,48),(13564,43,46),(44195,43,50),(32643,43,52),(7613,43,53),(0x21ced,43,55),(0x45cca,47,47),(0x30324,48,49),(0x3ed1a,48,55),(0xb3127,50,50),(27405,51,51),(0x7828e,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(93393,![0,4,-4,1,3,0,2,0,0,-3,-3,0,-1]),(1286,![0,3,14,-5,-10,18,-2,-4,22,13,-31,-23,-40]),(964,![0,8,9,8,-33,-12,18,-40,-6,7,-40,34,19])]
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
theorem conclusion : AffineWireTree.Solves t464 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N464

namespace W113Vega13.C04.N470
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t470
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t470.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x160e480bcb33575bf6d3da4,0x2000110101100,[.raw 2 0x3fd775f 19 0x139020f3705360f31012b081c0212120d280f]⟩,⟨2,0x115a758ff2ca135931958d2,0x1000210101100,[.raw 2 0x1ff775f 24 0x139020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x1bd9034054e49a5afb04e22,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13902482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x5b82dad31b46b2b7104d54,0x1000210100110,[.raw 2 0x1ff77d7 13 0x1939012b012919070134020304]⟩,⟨2,0x96aa012072b5df8c0a2b9c,0x1110012000111,[.raw 2 0x15f7fd5 19 0x5390537052d0a23041f020e040d0f0f012f02]⟩,⟨2,0x2386d78d83fd3b610f3836,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1320224022306012f020b04]⟩,⟨2,0x21f33ba684711c4243db90,0x1001210111000,[.raw 2 0x1f7757f 35 0x12e0201fa3901c83732350196343233072b022a192801fa23641f01821d0a1903c219]⟩,⟨2,0x111de1d76f34120eaee678,0x1102111000,[.raw 2 0x3f5f57f 19 0x12f0205390537052d0a23041f020e040d0f0f]⟩,⟨2,0x74ca1d4d6942c176342e6,0x1112111000,[.raw 2 0x3f5757f 8 0x12f020704013702]⟩,⟨2,0x4dece24b5b1aa2692ca274,0x1001010101201,[.raw 2 0x1f7777d 23 0x138020d2b0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,0x3caec83e7b41e4ea8e7a00,0x2111001010011,[.raw 2 0x357ddf5 19 0xf3705360f31012b081c0212120d280f013902]⟩,⟨2,0xbce6786de922e3686fdac4,0x10100110200,[.raw 2 0x3ddf5ff 31 0x1350203903802f73302f72f102b012701aa1f0a1a0a120a1102c00d03a915]⟩,⟨2,0x13a4688f320b2edbaa0752,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,0x1735bdc34651d3444e968e,0x110201000111,[.raw 2 0x35fdfd5 35 0x1fa3901c83732350196343233072b022a192801fa23641f01821d0a1903c219012e02]⟩,⟨2,0x256afd56513830b5145142,0x11011010211,[.raw 2 0x3d75df5 35 0x7e83808b33507e82f2c2b6428042603b81f0a1b1e1a0a160a1506e60d08e519013302]⟩,⟨2,0x4375a7cb3d2dbe973a6a50,0x1101011001211,[.raw 2 0x1775f75 31 0x3903802f73302f72f102b012701aa1f0a1a0a120a1102c00d03a915013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t470.length) := [(0x126398236496b40e6a11400,3,21),(0xe864da85b63a143cdfadc4,3,25),(0x75f7f81be10c9b530f6dc0,3,38),(0x12fbd5dcaba8f4dfb6bfae,3,42),(0x10c07662958b9fb477f79b8,13,13),(0x547944875c51de9e9609c8,13,22),(0x1638a53119775ad20154a4,13,25),(0x409afc0aadb1c5c14f51f0,13,31),(0x3c61399811bcffd15dbba0,13,32),(0x350dcc6d2b052490b942db8,13,35),(0xb34dc2db511fd734f9044,13,38),(0x45b649968dcdd62fb3f6e,13,43),(0x1ad4380e812cb724262afc8,13,55),(0x81f3836a7ad378c1ba9780,14,14),(0x3e4134c3a2ca1ed462fde,14,43),(0xd79ec1d8fedb6cdcbb341c,14,56),(0x3a784119351c28e4d60734,15,15),(0x1e4a39224988a047fed6e8,15,43),(0x561d3d06609231d32d129e,15,44),(0x32d846c42bde378415e588,15,53),(0x263c3f45901bf104462c0,16,43),(0xd3fd07e0f5b5c137b8520,16,53),(0x8490930061dc9f5c3c7944,18,47),(0x3cd6b63a5daa136afcbfb4,19,31),(0x16aeb853c02928ea5c9fa7c,19,35),(0xe564ea958cdfa5a68ed702,19,47),(0x113d8408f8e2a132f9e3da8,19,51),(0x4287e5192ef831f5696f6,20,43),(0xbb86ea929ead51dcd4fbf4,20,57),(0xfbd43841d704fe099e97dc,22,31),(0x5b84f8bd335ff7121f0670,22,56),(0x1aabbeb2bf227562dfe9680,23,35),(0xde4ecd1523abedb8fd0220,24,32),(0xcc27fbb7b592585f886f88,24,53),(0x849452e231476c0456c188,25,26),(0x9191b2ae7b3a5363cd3fc,25,33),(0x1ef3819d7a24b0fbbf24cc,26,26),(0x4b387dc6c4528bd8d263b8,26,33),(0x2c91b4ee9a6730adf613410,26,35),(0x32afdb336b17c7deae83112,26,56),(0x86150f4446ff4bb252a868,27,29),(0x1402ac38e8080fb8cf4226,27,52),(0x2814968dd608cf6ac96b1a0,28,29),(0xb977d66b31ac663ec5ec20,28,31),(0xe590d651607691b004a4e,28,48),(0x200d9283252b988012ba91e,28,51),(0x16530dec8cc179534bea82,29,43),(0x42b721b5c8c5587b6eb0c10,29,47),(0x20fa22d7a71554f6f9b5916,29,53),(0x1325b6d50d257ab62b32a2,30,52),(0xc7c6953cb9f8e39f8fe508,31,32),(0x9c42c3455268f47194254c,31,33),(0xc3339b2af6905e6806b3e,31,39),(0xcc3cb68266838651fa092,31,41),(0x57404fd5731c062f360fe8,31,55),(0x1875bf946d056d6eafcce4,32,46),(0x789f13dacd7ce82b17ce8e4,33,35),(0x22778a0e714a753fd1e73a,33,43),(0x14c0224e6623cc085aba3b2,33,51),(0x1089fd3556eca3380adf714,35,38),(0x48d574f07c7cb4c86370fa,35,39),(0xf9028b46ada95ea9132b58,35,41),(0x1799a9ba8b40806f89e3d0,38,57),(0x4bd9a808e60251ef42426,39,43),(0x18f637eed5a7bebe6c62ba,39,47),(0x4650ee33d0767c52e06af9,39,56),(0x64be4f5f34aae038d9be5,41,43),(0xc88e734277dca0e409d5d,41,51),(0x407995cf873ec7e341ace5,41,56),(0x49585df5e770751134958,42,47),(0x6ed4af719bee7264ad6a9,42,51),(0x54fb54a3dfedc241728d9,42,56),(0x2a9d53d73a59d3547779c,43,43),(0x2df4e4bb8f40f70b1f45ba,43,48),(0x5b07cd4756bba5e1900a4,43,54),(0x6649c7d96b4e6141444ab4,47,47)]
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
theorem conclusion : AffineWireTree.Solves t470 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N470

namespace W113Vega13.C04.N471
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t471
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t471.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x10fa9cfbf7d14411cbb8e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020139020704]⟩,⟨2,0x3bd81364df5b9b714a14,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013902]⟩,⟨2,0x991701b8179a94968c40,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020704013902]⟩,⟨2,0x56812ffa0770cf0a6326,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12d0201390207020306]⟩,⟨2,0x1555dc7df6fc121b93e,0x1000110120100,[.raw 2 0x1fd77df 10 0x12d0207040139020304]⟩,⟨2,0x1fd9fe0dc8fd5976ac58,0x1110200000111,[.raw 2 0x15fffd5 14 0x13901330132022408012f020704]⟩,⟨2,0x268aa96c1b29b78ba78c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x137020704012f02]⟩,⟨2,0x2075df59daf4ea3ccbb4,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,0x1c0d59432d508c28fba2,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020137020704]⟩,⟨2,0x62dff780eae1e19d2e98,0x121001010011,[.raw 2 0x377ddf5 8 0x139020136020704]⟩,⟨2,0x4629cd6898a4b1953ae6,0x110211000111,[.raw 2 0x35f5fd5 17 0x5350533041f021b0219020d0a0d013102]⟩,⟨2,0x14c2d94e58dd5cee02f0,0x2110011000111,[.raw 2 0x35f5fd5 8 0x137020704013102]⟩,⟨2,0x2c40cc5826610ea57f68,0x111001021011,[.raw 2 0x357df75 10 0x139020304012d020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t471.length) := [(0x230553b082ba7e98f8554,3,13),(0xaef8582c91cad01d854,3,17),(0x1b2ef34ee8414e7d655c8,3,33),(0x30aeedb64c69f33b7ea,3,39),(0x8896a8492ef532c222cc,13,13),(0x173fb342758d83bcc9ab0,13,35),(0x72dacb455da92db1bba,14,43),(0x5313135a0dd5e5c60c9a,14,51),(0x15b504809ec202e6e3078,15,35),(0x1317723c17a780e5ad540,15,36),(0x2b34381efb7bd7edb2,15,43),(0x8293cda98aa00c6b1efc,16,31),(0x2b54a06d10f38b8cdabfc,16,35),(0xc6279ab8a9dcdf30ec4,16,43),(0x20ad0a65d2a016236d594,16,56),(0x85a13c4d21a1f2c0614,17,43),(0x2b3c3fa2816ee0d158f0c,20,35),(0xc13663fcc8b5d22ef4b0,21,35),(0x981c104ff38f9d5dd164,22,31),(0x45f9f30a04101239ebce8,23,35),(0x2624c13a14b9ca18004,23,43),(0x16c40fb4e6d443badfcb6,23,56),(0xcfdd6120094942e6424,24,43),(0x8b4de1f625d467f12206,24,47),(0x91b7e600695abd52d0b2,24,53),(0x66b90cf95a7b7e432f40,24,56),(0xa7f0fd43564ebe25124,25,32),(0x4a0a07725804bd713f08,25,44),(0x721024f0afb00820b34,26,35),(0x166de06dda766f85a23ba,26,51),(0x1cf9d2f41b8dc9f700e2c,27,36),(0x96fac984abcfa39d91ae,27,47),(0x44fd1fdd9c2808db6daa,27,53),(0x8611c1e49d80981aebc8,29,29),(0xcd777011ee348241910c,29,31),(0x5581016956a12ea07765c,29,34),(0x2b51df3374902d2375f82,29,47),(0x8191fa6dd62d4241e94,30,31),(0xf84181d896f355d40a20,30,36),(0x2c78d4e3aa6a8bbc6896,30,53),(0x6de126e92cc3938529dc,31,31),(0x11ca0837a5fce6644c64,31,33),(0x6139e23a6307f87f6b72,31,40),(0x164026b331d971730e04,31,41),(0x27b3bfd98eac9d875bc,31,43),(0x72881006c96b641f6ec2,31,46),(0x8629621e0c3d333c5ddc,31,49),(0xa39ef20c3aec93180456,31,53),(0x19c29f5acbcda7a4703f8,32,36),(0xa98c7ba3e70249f36474,32,46),(0x28263a23d564f02fbb282,32,51),(0x217dabc94865496a9a004,33,35),(0x1bfb5dfa3ec012b5dd0,33,43),(0x174febcd60cae36890d2,33,51),(0xa01dc0785ac9fff7894,35,39),(0x35c1c6498e1c12d2bdc4,35,41),(0x118816f32f893d26fa18,36,38),(0x34c40429fa93fd6e5f,38,43),(0x1e404635b6be88fe6b7c,38,54),(0x99149d36848e0406e3a,39,47),(0x9df3a797144a8a37de8,39,56),(0x11076d39cc88f66e0ae,41,53),(0x1838ebd85d561a9e824,42,43),(0x8bee2feea9c6a8c213f,42,51),(0xcf479c1d743bf8e48d,42,53),(0xd48267b6983b7a2e310,42,56),(0x9a51f9acd74da5d25d,43,43),(0xe580e2f8a961732a92a,43,48),(0x251f5cae237eb9dbc8c4,43,54),(0x3df95cffcf9d82078c75,44,56),(0xa79b8e6401503488b7db,45,45),(0xc7cecf52e5c18c56b1c9,45,51),(0x32948c01c46998b6bfd7f,45,56),(0x195c167e330f56ff7f24a,47,47),(0xb4e25b50f397949974a2,51,55),(0x9ea6eb08cd61a39b9f9f,54,56),(0x144edf286c8e92cd0d22b,55,55)]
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
theorem conclusion : AffineWireTree.Solves t471 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N471

namespace W113Vega13.C04.N473
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t473
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t473.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2c12c9f30c6d8734863ba8,0x2100100101100,[.raw 2 0x37df75f 19 0x13302053905360532052f021f0219060d0a0f]⟩,⟨2,0x207cf6d0d3f12595d4c800,0x100100121100,[.raw 2 0x37df75f 21 0x139020b04053905360532052f021f0219060d0a0f]⟩,⟨2,0x3524b4a0781ddbc11c5dea,0x1102111000,[.raw 2 0x3f5f57f 8 0x12f020137020704]⟩,⟨2,0x1904afa3a343549f861fc8,0x2001100111000,[.raw 2 0x3f5f57f 8 0x131020137020704]⟩,⟨2,0x23b0ef155a42a5b8e4db84,0x1001200111000,[.raw 2 0x1f7f57f 17 0x1310205350533041f021b0219020d0a0d]⟩,⟨2,0xe3b759ab63e3d94e3f3c6,0x2101111000,[.raw 2 0x3fdd57f 8 0x12f020132020b04]⟩,⟨2,0x169b5a806a6ec42ec06fea,0x1100200101100,[.raw 2 0x17ff75f 21 0x1330205350532052f052e041f021d0219020d0a11]⟩,⟨2,0xc005b26282689a38e0ee6,0x1100210101100,[.raw 2 0x17f775f 12 0x13302070401380132012806]⟩,⟨2,0x16fd20c010c0e52cc8140,0x100101111200,[.raw 2 0x37dd57f 29 0x323919331930192f012b012632230a20141f0a190a0d320b4b19013202]⟩,⟨2,0x6e8f8e213ab4a55501c6,0x1110002000111,[.raw 2 0x15fffd5 8 0x13702012f020704]⟩,⟨2,0x1dfb91aa646b3fa3377b36,0x1110010200110,[.raw 2 0x15f7fd7 14 0x13801330132022302070a012802]⟩,⟨2,0x3f6631c5c279f6ac82c2c,0x1110200000110,[.raw 2 0x15fffd7 12 0x13801330132060128020704]⟩,⟨2,0x4b1ad740f73706b54e512,0x110201010011,[.raw 2 0x35fddf5 14 0x13802000401330132012f020708]⟩,⟨2,0x2b843757b50733ba5e4a0,0x11201010011,[.raw 2 0x3d7ddf5 12 0x13801320128060133020704]⟩,⟨2,0x3edc0cddc33573e4dc9f8c,0x200111100,[.raw 2 0x3fff55f 21 0x139020533053205310525041f021d0219020d0a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t473.length) := [(0x329109094489b6f66f43ec,3,16),(0x55740ed4eaf5ca4c961528,3,33),(0xf13799309df7be52b1cda,3,41),(0x1601fbe061d851a87f256,7,41),(0x33baf97e785fea7d1c13ac,13,13),(0x1a56510ad769aefaf73148,13,16),(0x1de61979488d332dfea6d8,13,22),(0x1b19426b781f943b0a0160,13,25),(0xc36c8a44e6272fd1287a,13,39),(0x20b5677845abf64908878,13,43),(0xd77aadfaf8163ca83958c,15,22),(0x27d4aee9d5b694e626860c,15,31),(0x242f48c0de7945f49c2ebe,15,49),(0x2d59dd257da3ce1f6f31bc,16,31),(0x5c5cbe822b7003020a5cfe,16,46),(0x5dfe25d9c83f48321fc97a,16,49),(0x13d85a61d0825414940576,16,54),(0x4f2a1fab016ce3335f1d6,17,51),(0x18578f4620839b12d8cf2,18,49),(0x73d355713f9bb8adfc57c,19,57),(0x160b0fa0dcaf3460d96f0ec,20,35),(0x17fd5eefdb2aa0c0def60,20,56),(0x9e6038bc8d0a3860eae880,20,57),(0x3064d390cd404133e37e4,22,22),(0x4c79777b907e46313bf4b8,22,25),(0x46389c78e85eb5621bf6d2,22,54),(0x4ff4e6942c845f62a46410,23,25),(0x77b05186800c5224043e60,23,47),(0x37e42db85841b4a89e4820,23,54),(0x6a8a43617ba0f0b1542542,23,57),(0x85a3cfc2b7855cc86ff590,24,35),(0x3fa7b0a20eb4eb48d6aab6,24,51),(0x468687c8670470130a9cc,25,25),(0xd51e7e9f7a89185789384,25,31),(0x4d3b3ba67b4805d668bc4e,25,54),(0x2c900514d3814cc339d7cc,25,56),(0x495cddcc58bc39a8ae1e78,26,57),(0x31f1e7c849343bc5011dd0,27,27),(0xe2f08deec988051a2296f8,27,35),(0x3e887fd4363bcd2b0185d0,28,34),(0x71b68cc6bc0e7458e77b52,28,57),(0x1e2b251badb3fc773f264,29,29),(0x51d02e33c5d94a5814d000,29,34),(0x6514d508ddd7bbcdf8046c,29,35),(0xb7c04d4b4d6b31e4260fe,30,54),(0x9518ad52229773e6d69e0,30,56),(0xd620809c764c9eef14be4,30,57),(0x166426fbacfe488dfc4d10,31,31),(0x36953fcbe6c4ed3ec5adb0,31,33),(0xd6247966ca9d6a14f718c4,31,36),(0x19b9335db2faf81a59a64,31,41),(0x94dba2c1321946b5eb46c0,31,57),(0xc29e135465a14470f12244,33,35),(0x83ce1455c7069630b1e41e,33,49),(0x28ea6617450877e4d2e76,33,56),(0x42214a499c83de9d4bf80,33,57),(0x33ffe4d007c9375f90402,35,38),(0x7494b070f8013a6d34730,35,43),(0x36c23bca67ca0ef8b6a61,38,47),(0x43e14f41551e2dc4ad4b5,38,51),(0x147412eff60c93dbe0464,39,45),(0x952323eefb29d41628bf1,39,50),(0x92eeef51a5d7819b2767,39,54),(0x4edd657e982dcf02fb007,39,56),(0x680120d8fc78667adf3ff,41,47),(0x7335c99ed89fb8bff5aad,41,50),(0xa39ae4def7ba7afdd442c,41,56),(0x18960277dec6d7dacf7f17,41,57),(0x4a0574aab764ce2e77187,42,50),(0x1942327c21d574fe91446,42,57),(0x2fd299ae584db60e4123,43,43),(0xf6ef3d2b002b9c8468f9c,43,51),(0x64aa2f5d35dc547f90b1f,43,56),(0x1b4c57678d926e7f1c65e,43,57),(0xc41d7f7de3a7c60c6e6062,48,51),(0x63337f3763fdd83ec53b48,51,51),(0x30c65ee346609957c8ab15,54,54)]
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
theorem conclusion : AffineWireTree.Solves t473 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N473

namespace W113Vega13.C04.N476
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t476
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t476.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x958b696b18fc05eb26ba,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013902]⟩,⟨2,0x3eb0b19d834c0340809c,0x110211000111,[.raw 2 0x35f5fd5 29 0x1963a193701962d042a0129322101b41f461b3c19320d04d815013102]⟩,⟨2,0x19dc665cd92b15f8438c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x137020704012f02]⟩,⟨2,0x1244935009fb19fd0ca2,0x2110011000111,[.raw 2 0x35f5fd5 8 0x137020704013102]⟩,⟨2,0x14f94e5364f74f994f48,0x1000200110100,[.raw 2 0x1fff5df 12 0x12d02013b01390128020708]⟩,⟨2,0x2964c565032fd15a800e,0x20100111100,[.raw 2 0x3fdf55f 8 0x135020304013902]⟩,⟨2,0x14eb5cef88459b70b9b6,0x1110002000111,[.raw 2 0x15fffd5 8 0x13702012f020704]⟩,⟨2,0x66eb191d69d447c64d6,0x20100110100,[.raw 2 0x3fdf5df 8 0x135020139020304]⟩,⟨2,0x237a584797cca5ae62d4,0x110110200100,[.raw 2 0x35d7fdf 31 0x13a02053b1e371e310a2f012b0a230421081c1a1904160412020d6e03461b]⟩,⟨2,0x213dbb4ee8a64c5d10b2,0x1001200111000,[.raw 2 0x1f7f57f 29 0x1310201963a193701962d042a0129322101b41f461b3c19320d04d815]⟩,⟨2,0x15dffeebf4d52f07872e,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,0x4fbfc8de337629f4ffea,0x1001001210011,[.raw 2 0x1f7ddf5 23 0xf3705360f31012b081c10190212020d2811013a020304]⟩,⟨2,0x4010d562ed1011967660,0x110200001110,[.raw 2 0x35fff57 26 0x13b02053a32353230052d022a141b28194017120f020d01d215]⟩,⟨2,0x2b9d77f2522edb1f0c4,0x102101111000,[.raw 2 0x37dd57f 8 0x12f020b04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t476.length) := [(0x13a50dd2c9f877d6889c4,0,16),(0x1696d639791898ad8c9a8,0,33),(0xa58db338caa892e4690,0,39),(0x27a29bb43f553006fe26,0,41),(0x1b5365695a603e07a2e58,3,22),(0x41b5d8e33b3d01fd366c,3,41),(0x57f4d1c0bae25e2d052,3,42),(0x304d660c7c5acc10098,13,31),(0xd6b88f45416122b62a00,14,50),(0x2a2937692e846428bda0,14,51),(0x1578e6931722ebe53b52,14,59),(0x55be257b37f10b3125fc,15,50),(0x7af0706b5be4588cef8a,15,59),(0x155b2db81986658df4b8,17,51),(0x7518fa5f8495f46b6c18,18,35),(0x3f3d96dd881adc351f36,18,48),(0x678c6273049f9dd079a,18,51),(0xb5a37ecce8d5fbe1b2c,22,35),(0xb121de9102ab4f43e1e,22,51),(0x25cfe7fcaec111ae7832,23,44),(0xb33207fc6c1e0aaecbac,24,49),(0x1a44459285bc71f01998,24,50),(0xa4401dfff1f5085ee77c,24,54),(0x14d7de78a2dfda86b3c50,24,58),(0x2fadc064f5717e4f622a,24,59),(0x209a75d298d7200b7a3c,25,32),(0x71954f5593162f62de30,25,33),(0x1ea3dd7c5321a852602c,25,43),(0x6472a7f17de2f32607e,25,44),(0x8ed65e7f92cf896db4b8,25,45),(0x244f5573f3b3acdc94da,25,53),(0x1b59e5a7bb1c9d78e232,26,54),(0x4c8022f5bf741704529c,26,59),(0x68f6ae0b1a6e35021f6c,29,52),(0x2c713c6be9052732cfac,31,31),(0x11d9c7e863df4c5d4ce,31,43),(0x7fc72ae85c012f53454e,31,53),(0x43aa2b4a1b8c3ad4f8a6,32,49),(0x1e832ded1c9b6bed7337a,32,59),(0x11489f904097b7f33db0,33,36),(0x2b1504cedf21f883bdde,33,40),(0x2764ba4406331fc58126,33,51),(0x310a3d8971046b13154a,35,38),(0x7c8fd082c88a9a7bd2,35,39),(0x1f29e5bc267c451b9d10,35,41),(0x346caa4fe4ea096302d6,35,42),(0xd0a3d9e12f246b5490e,36,43),(0x1fb8cfe40745b60832bf8,36,53),(0x17979c2dc1f15f79e0b,38,58),(0xde5123f75b918e0e594,38,59),(0xdbcf064e81505562571,39,52),(0xbf4f58726f4d1484c06,40,40),(0x10e1e903044b355d8631,40,43),(0x14992ed674eea823cd866,40,47),(0xf291c95550baf14e43f,41,52),(0x365125e064ed6dfce11,41,53),(0x236194603a1a5c99a3c5,43,47),(0x1cecd365846ede07631d,43,50),(0x2a1d54abc3e3b57bcffb,43,51),(0xa8f1e316d6f025c1d7d,43,54),(0x452fd53f92c47a37de93,43,57),(0xb26ef289766c81859fb,43,58),(0x592e0d199ec83af5e241,43,59),(0x115d2400b379b37c9e7a6,44,49),(0x8e0b5e164f02c4ad0187,45,49),(0x8156b4045e53b2c27208,47,47),(0xd56b9291d970a3dfdd53,47,48),(0x8bd6c1a72b94eba1c256,48,49),(0x12879be415c9ce9a849d3,48,51),(0xd13f2f0b4aa896e176a0,48,54),(0x5d7fbb044dd6c3d1009,50,58),(0x1449d8f34e47c399de95,51,51),(0x264bba816a5c28aeee3e,51,52),(0x83a7f3ccb5e1e6e4e764,51,55),(0x188257e649afde9c83007,51,59),(0x136fcc73aae5a12e689a7,52,59),(0x18a2be96a8b2c6dac78c3,53,58),(0xf9af9701498f9270565e,58,59)]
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
theorem conclusion : AffineWireTree.Solves t476 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N476

namespace W113Vega13.C04.N477
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t477
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t477.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x50142,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013902]⟩,⟨2,0x45302,0x110110201100,[.raw 2 0x35d7f5f 23 0x13a0203040f3705360f31012b081c10190212020d2811]⟩,⟨2,39872,0x1110012000111,[.raw 2 0x15f7fd5 8 0x137020704012f02]⟩,⟨2,56077,0x1001210101100,[.raw 2 0x1f7775f 14 0x1330132012f0207080138020004]⟩,⟨2,76433,0x110211000111,[.raw 2 0x35f5fd5 32 0x1963b01963a193701962d062b042a0729322101f01f461b320d05ee17013102]⟩,⟨2,11887,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,0x18915,0x1001200111000,[.raw 2 0x1f7f57f 32 0x1310201963b01963a193701962d062b042a0729322101f01f461b320d05ee17]⟩,⟨2,37016,0x1001001210011,[.raw 2 0x1f7ddf5 23 0xf3705360f31012b081c10190212020d2811013a020304]⟩,⟨2,48350,0x1110010200111,[.raw 2 0x15f7fd5 29 0xf3a0f370a330532142414231e22041f041a02190216080d2319012f02]⟩,⟨2,18341,0x1110210000110,[.raw 2 0x15f7fd7 12 0x13801330132020708012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t477.length) := [(1586,0,0),(2673,0,1),(2646,0,2),(2337,0,3),(1670,0,4),(2137,0,5),(3137,0,6),(2162,0,7),(2072,0,8),(2379,0,9),(2367,0,10),(3456,0,11),(2674,0,12),(0x410d4,0,25),(0x90568,0,29),(0x9296e,0,31),(0x4ee5b,0,56),(0x2aaf36,0,57),(1484,1,1),(2739,1,2),(2144,1,3),(2643,1,4),(2128,1,5),(2360,1,6),(2101,1,7),(2281,1,8),(2392,1,9),(2088,1,10),(2367,1,11),(2295,1,12),(1425,2,2),(2177,2,3),(2356,2,4),(2112,2,5),(2565,2,6),(2266,2,7),(2311,2,8),(2089,2,9),(2499,2,10),(2756,2,11),(2110,2,12),(0x18b1757,3,3),(2564,3,4),(2640,3,5),(2411,3,6),(2629,3,7),(2598,3,8),(2522,3,9),(2558,3,10),(2323,3,11),(2522,3,12),(0x298061,3,31),(0xc29183,3,34),(0x77bfd7,3,36),(0x51c571,3,49),(0x447f7b,3,51),(0x7088b,3,54),(0x45940e,3,56),(0xae7991,3,57),(0x677330,3,58),(1612,4,4),(2784,4,5),(1555,4,6),(2634,4,7),(2731,4,8),(2751,4,9),(2053,4,10),(1000,4,11),(2564,4,12),(1414,5,5),(2294,5,6),(2745,5,7),(2767,5,8),(2308,5,9),(2578,5,10),(2033,5,11),(2335,5,12),(1756,6,6),(2261,6,7),(2273,6,8),(1914,6,9),(2742,6,10),(3829,6,11),(2215,6,12),(1499,7,7),(2684,7,8),(2255,7,9),(2753,7,10),(2016,7,11),(2522,7,12),(0x219258,7,35),(0x41c06f,7,50),(1359,8,8),(2277,8,9),(2521,8,10),(2010,8,11),(2298,8,12),(1889,9,9),(1950,9,10),(1901,9,11),(3311,9,12),(0x71937,9,51),(1662,10,10),(3225,10,11),(2007,10,12),(2475,11,11),(2040,11,12),(0xe2cb5,11,54),(1697,12,12),(0x21a3f,13,35),(0x8b705,14,35),(11191,16,43),(2242,16,51),(22536,18,43),(5070,19,43),(21574,22,43),(0x1cb33,22,51),(0x21237,22,59),(0x762c9,24,54),(26101,25,43),(0xd3dba,29,51),(0xeca66,31,35),(65279,31,43),(0x31d71,31,44),(0x2b94f,31,51),(0xb9d43,31,52),(0x189fb0,31,53),(81345,31,58),(0x1a97d4,31,59),(0xa6eb8,34,51),(0x13588d,34,52),(0x2b0c18,34,53),(12995,35,38),(17543,35,43),(0x141279,35,45),(0x6a8a4,35,48),(0x18c8ff,35,50),(0x107922,35,58),(0x50caab,35,59),(1235,39,43),(832,39,51),(247,43,43),(0x24ccd,43,49),(25844,43,54),(6197,43,55),(8561,43,56),(0x3c89b,44,49),(0x63297,47,47),(0x59615,47,49),(0x614c6,48,54),(0x10b49d,49,51),(0x1759c0,49,52),(0x2e5b6c,49,53),(0x669040,49,59),(0x9c44c,50,51),(0x142c49,51,51),(0x55755,51,58),(8942,52,54),(0x4c8ee,52,56),(0x75308,53,56),(0xec9de,53,57),(0x44fdf,53,58),(0xad865,55,58),(0x806d5,56,58),(58031,57,59),(0xcfe9a,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(969,![26,21,-21,0,22,15,3,-1,15,-40,-27,-11,-3]),(248,![3,-6,10,0,-20,4,24,6,4,-40,28,36,-30]),(1372,![21,-1,0,0,-3,6,35,10,6,-25,-40,-29,14]),(872,![9,-9,17,1,-20,-14,-16,40,-14,-10,25,-11,40]),(192,![27,4,4,-5,-25,-15,23,-15,-14,6,-2,40,8])]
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
theorem conclusion : AffineWireTree.Solves t477 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N477

namespace W113Vega13.C04.N479
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t479
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t479.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3928a,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013902]⟩,⟨2,12698,0x1001010110200,[.raw 2 0x1f775ff 39 0x13b0201e13a03903703903601e133202b0727018c2105801f01a01d01fa1c4616018c1210ff19]⟩,⟨2,44300,0x1100200101100,[.raw 2 0x17ff75f 21 0x1330205350532052f052e041f021d0219020d0a11]⟩,⟨2,80869,0x2100100101100,[.raw 2 0x37df75f 23 0x13302053a053605350532052f021f0219060d0a070f13]⟩,⟨2,44237,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,0x37f7c,0x1001200111000,[.raw 2 0x1f7f57f 17 0x1310205350533041f021b0219020d0a0d]⟩,⟨2,59706,0x1110012000111,[.raw 2 0x15f7fd5 8 0x137020704012f02]⟩,⟨2,32947,0x2110110100100,[.raw 2 0x35d77df 12 0x13901350133020708013a02]⟩,⟨2,46629,0x1110210000111,[.raw 2 0x15f7fd5 21 0x53b0a330a3214240a22041f021d040d0f11012f02]⟩,⟨2,22235,0x1001001021011,[.raw 2 0x1f7df75 10 0x13a020135020b020706]⟩,⟨2,9765,0x110101001211,[.raw 2 0x35ddf75 39 0x1e13a03903703903601e133202b0727018c2105801f01a01d01fa1c4616018c1210ff19013b02]⟩,⟨2,0x24088,0x110101020011,[.raw 2 0x35ddff5 10 0x138020004013b020304]⟩,⟨2,35655,0x2001001011011,[.raw 2 0x3f7dd75 12 0x13a02013901350133020708]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t479.length) := [(1535,0,0),(3135,0,1),(3367,0,2),(3512,0,3),(2106,0,4),(3283,0,5),(2505,0,6),(0x2beea0,0,7),(3325,0,8),(2874,0,9),(2803,0,10),(4764,0,11),(2788,0,12),(0x130eb7,0,54),(0xcb086,0,56),(2071,1,1),(2550,1,2),(2711,1,3),(2893,1,4),(3050,1,5),(2844,1,6),(1865,1,7),(3068,1,8),(3279,1,9),(2028,1,10),(4081,1,11),(3123,1,12),(0x217486,1,35),(2812,2,2),(3321,2,3),(1993,2,4),(2680,2,5),(2704,2,6),(5945,2,7),(2672,2,8),(2137,2,9),(4188,2,10),(2071,2,11),(2225,2,12),(1588,3,3),(2588,3,4),(3427,3,5),(3375,3,6),(4010,3,7),(3408,3,8),(2263,3,9),(4131,3,10),(3514,3,11),(1666,3,12),(0x7d948,3,25),(0x5b2441,3,36),(0x6afad,3,47),(0x131da0,3,51),(0x2a45c9,3,57),(1924,4,4),(3039,4,5),(2750,4,6),(1342,4,7),(3027,4,8),(4355,4,9),(1699,4,10),(3002,4,11),(4486,4,12),(1635,5,5),(3420,5,6),(3040,5,7),(3253,5,8),(2986,5,9),(2724,5,10),(3032,5,11),(2883,5,12),(1350,6,6),(2340,6,7),(3422,6,8),(3919,6,9),(1635,6,10),(4172,6,11),(3392,6,12),(3709,7,7),(3061,7,8),(2176,7,9),(3209,7,10),(2256,7,11),(3130,7,12),(2500,7,43),(0x1e9a9e,7,53),(0xd4606,7,58),(1626,8,8),(2984,8,9),(2753,8,10),(3029,8,11),(2899,8,12),(1567,9,9),(2629,9,10),(1020,9,11),(3481,9,12),(2883,10,10),(5867,10,11),(2503,10,12),(1934,11,11),(1030,11,12),(1991,12,12),(23821,13,34),(0x2fa5d,13,35),(0x200f5,14,35),(0x21f4f,15,34),(30545,16,35),(0x98a69,19,35),(86282,20,35),(0x510aa,22,35),(93772,23,34),(0x47465,23,35),(0x6f2e7,24,51),(70416,25,49),(0x2035d,31,31),(0xbd934,31,34),(0xc6794,31,35),(65519,31,36),(5848,31,43),(0x21926,31,51),(0x90120,31,53),(0x8d84c,31,56),(47750,32,34),(0x21ce4,32,51),(62599,33,51),(0x13e0e7,34,45),(0xd953c,34,52),(0x250030,34,53),(0x23c28,34,58),(0x80370,34,59),(0x1416e7,35,50),(0x2786b,35,55),(0x14991f,35,57),(0xf00d0,35,58),(43799,36,43),(0x39f49,40,56),(382,43,47),(20428,43,51),(28796,43,54),(4403,43,56),(53218,43,57),(0x1eaeb,45,54),(0x87b12,47,47),(0x42ed1,47,51),(0x188e01,47,53),(0x5205d,49,49),(12008,49,59),(0x327aa,51,51),(0x32b80,51,52),(0x4fc14,51,53),(0x36f03,51,54),(0x3fae5,53,54),(0xcdbfe,53,56),(0x145941,53,57),(0x505ba,54,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(350,![11,1,-1,4,4,-1,17,9,-1,-30,-2,-40,22]),(67,![8,-24,6,6,-10,-7,-24,18,-7,31,-5,-6,40]),(870,![0,3,-23,8,4,-5,-6,-40,-5,6,35,36,-8]),(30665,![1,-2,-1,2,1,-1,-1,2,-1,-1,2,0,4]),(525,![10,-17,-15,16,5,-7,-8,20,-7,-8,22,-4,40]),(69,![16,20,-40,15,7,8,16,-14,8,3,-39,0,18]),(335,![17,40,13,-21,-20,-11,-18,-8,-11,-19,2,3,21]),(333,![29,11,-1,33,-25,10,26,32,10,-40,12,26,-32]),(883,![24,9,-26,40,2,-7,8,3,-7,-5,-2,-6,29]),(992,![9,19,-23,-3,1,4,7,-40,4,-12,12,38,-20]),(255,![12,40,16,-23,-10,-18,-20,1,-18,-11,-2,0,19]),(583,![20,11,-9,-17,20,-2,26,9,-2,-19,26,-40,-25]),(1179,![20,-2,26,27,-33,3,-4,40,3,-26,26,27,-26])]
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
theorem conclusion : AffineWireTree.Solves t479 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N479

namespace W113Vega13.C04.N480
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t480
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t480.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x172bdd5c92b63ae9c8980,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013902]⟩,⟨2,0x253f0bd81098de69121e,0x1110012000111,[.raw 2 0x15f7fd5 8 0x137020704012f02]⟩,⟨2,0x1c3b53e111f8f31e49e0,0x2100110101100,[.raw 2 0x37d775f 12 0x133020704013a0139013506]⟩,⟨2,0x30e15ff038121e408ce,0x1100200101100,[.raw 2 0x17ff75f 21 0x1330205350532052f052e041f021d0219020d0a11]⟩,⟨2,0x24ec4e8710f58c227b16,0x1001200111000,[.raw 2 0x1f7f57f 17 0x1310205350533041f021b0219020d0a0d]⟩,⟨2,0x957b5b0b384956ec8bb0,0x1001210111000,[.raw 2 0x1f7757f 33 0x12e027d3b01963701963501e1347d3319300b2b062a781f0a1d0a1c321904bf19]⟩,⟨2,0x8b37beddf9741506b246,0x110201000111,[.raw 2 0x35fdfd5 33 0x7d3b01963701963501e1347d3319300b2b062a781f0a1d0a1c321904bf19012e02]⟩,⟨2,0x4fe73bb5be61942c3a9e,0x2111011000011,[.raw 2 0x3575ff5 6 0x13902012c02]⟩,⟨2,0xe2331cf794b88a656b0,0x1100210101100,[.raw 2 0x17f775f 33 0x1330207040a3b193a143828352d321e2f0a1f1c1d06190a17021602150214641b]⟩,⟨2,0x1cce233128a08017216c,0x110101001021,[.raw 2 0x35ddf7d 23 0x13b020d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x12794e90f39eb118591c,0x110201010011,[.raw 2 0x35fddf5 14 0x13802000401330132012f020708]⟩,⟨2,0x107d7cd87b078f48a27a,0x2011001010011,[.raw 2 0x3d7ddf5 12 0x13a01390135060133020704]⟩,⟨2,0x18cd4895365373b73174,0x11201010011,[.raw 2 0x3d7ddf5 33 0xa3b193a143828352d321e2f0a1f1c1d06190a17021602150214641b0133020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t480.length) := [(0x4bf183077e36da4146abc,3,25),(0x8a7ba40808239d83e9f8,3,39),(0x169824bface4b60ebf20a,3,50),(0xea8394d2d99a4ae774b4,7,20),(0x46158bcba8909e21eaf0,7,39),(0x1b075b006f6d81454f8,7,42),(0x42a79f5c27a2f9a27340,13,13),(0xc919b6cf2d58ac423c04,13,35),(0x1758b93d258b033e16c76,13,58),(0x288a125c790d47c807d34,14,35),(0x31a20fe3c56408dd4afc,17,35),(0x2827e9883e8829ee9628,18,35),(0xbd8ab364b7525a0cfcf0,19,35),(0x19e185a1c1b11cc611148,20,35),(0x246ef9a2ddb2f27ad6e48,22,35),(0x557ab5d40c316d51f0b8,23,34),(0x9d9300b3b02b8739713a,23,53),(0xb1cde891c3e0b94b828e,23,59),(0x2165043b9694d0c0052b2,24,46),(0xb693248eb0ba5fe0258c,24,51),(0x572858d6c8cce1c8f278,24,54),(0x77a1323d8df75cfa6a30,25,40),(0x31ad48de4965a5918e94,25,58),(0x4d77b076d524077fd086,26,51),(0x146349bf217a16a79121a,26,59),(0x9eed3c8b8fbd68a1cb6a,27,47),(0x9d8585e7c774dfdc78,29,43),(0x138af1279dfec510e3f5c,29,47),(0x6e62d2521a39892ee1e,29,52),(0x174e06999945d321073a4,31,34),(0xecdeb7cc9415956a524a,31,53),(0x1723037b5e997190d6670,31,59),(0x6bbacafcbc724c36eef8,32,34),(0xa89b8587cfefc3d27ace,32,49),(0x9e37da818d78d488ebf6,32,51),(0x19e082761a3bf60ae4950,32,59),(0x3665c7d7113a9bf382d78,33,34),(0x1f3901e510dcb1e912134,33,35),(0x2e64c38c2b153cafa2918,33,59),(0xc6625f5f5a598bead2c,34,40),(0x46ee22b5f881646939080,34,48),(0x20f03d13ae0706809f2c,35,39),(0xa098e4783c82249fb806,35,41),(0x6217d9c4e1f36bd213c,38,50),(0x37e303fda4b8aa2888d,38,51),(0x7ccfba0f8a74099db48,39,52),(0x1f2de18f4bd11f4d64e,40,43),(0x4099467bb5bd82023294,40,47),(0xc31ab1b387d5e2b49145,40,53),(0x1599d465586195da09a7,41,52),(0xf0f0297d8e924828199,41,53),(0x240cb2aae08c0285d43,42,43),(0xac7a9c8d2ccfab2d6d3,42,53),(0x1c97b505703795ec74b,43,43),(0xb2398b236ac453b0451,43,47),(0x1c51a8aad5c1c58daf4a,43,48),(0x75507d769f61780782c,43,49),(0x7762bd3e7a37f1e92ea,43,50),(0x1cf6eb31fc72aa9b4ec6,43,51),(0xbd2c26e3947b2aeeb0,43,52),(0x37891e49b917d2c7e531,43,53),(0x10f623971f073e7ebf96,43,59),(0x3052102049e585ab60a55,44,46),(0xfc38243d16c543ba8e79,45,46),(0x150098bdb3b30f05ceffe,45,47),(0xd2334c1933499cc1e0d8,45,49),(0x4278b39902256398af403,45,59),(0x21f0a6748cd60a93ccff5,46,53),(0xb8352d121c70eaac2d63,47,47),(0x147f583788bc2fe906f96,47,48),(0x2622cd7bd4de530fc98e,47,52),(0x121869c72cc81e28f8fca,48,51),(0x2189b3187bcc9200aad6,48,59),(0x67b994ed702a4d10bc2f,50,50),(0x9cabcaadc894c6b3b179,51,52),(0x92b703812742ee6dc90b,52,56),(0x6deb7df4d10fcd7cf1f8,52,59),(0xa5c5ffaf25da2e663e6c,53,53),(0xda6a60cee11fe0863539,57,58)]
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
theorem conclusion : AffineWireTree.Solves t480 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N480

namespace W113Vega13.C04.N481
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t481
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t481.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x15a9cf081ca6f7a411bfef1c,0x1000100121100,[.raw 2 0x1fdf75f 33 0x12c0206873705d5341f2b01290bdc23142002b61f141c141b141a058a0d0cc017]⟩,⟨2,0x7de0faa7c00565efbf72f70,0x1000100110200,[.raw 2 0x1fdf5ff 23 0x12d021e371434012b322302210a1f021c180e64033713]⟩,⟨2,0x9e7cfdece7321e999db06d8,0x1001200111000,[.raw 2 0x1f7f57f 17 0x1310205350533041f021b0219020d0a0d]⟩,⟨2,0x35ac2450950fc8701c051b8,0x2101111000,[.raw 2 0x3fdd57f 8 0x12f020132020b04]⟩,⟨2,0x2093e2ea805dbc8356b6300,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,0x8693829ece2b06bfbd6bd88,0x1020100101100,[.raw 2 0x1fdf75f 33 0x1360206873705d5341f2b01290bdc23142002b61f141c141b141a058a0d0cc017]⟩,⟨2,0x1e3f727d2e2335ada57a928,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,0x2f3f44e9ef85cb99aeaebac,0x112011000111,[.raw 2 0x35f5fd5 29 0x4b374634032b01962302201e1f021c041b021a3e0e020d01a017013102]⟩,⟨2,0x949dde286962114c2b90c8,0x121011010011,[.raw 2 0x3775df5 33 0x6873705d5341f2b01290bdc23142002b61f141c141b141a058a0d0cc017013602]⟩,⟨2,0x677992f51c975bd7c5da50,0x110211000111,[.raw 2 0x35f5fd5 17 0x5350533041f021b0219020d0a0d013102]⟩,⟨2,0x798287e407f7f38b67a304,0x1110201000111,[.raw 2 0x15fdfd5 23 0xa360a33052d0221041f041d0419040e020d0f13013702]⟩,⟨2,0x1024186381f1c5c66c22760,0x1112001000111,[.raw 2 0x15fdfd5 25 0x14360f30012b1e23061d021c0212100e020d1e032815013702]⟩,⟨2,0x1f62f6fdae8fac3f229a37c,0x1110210000111,[.raw 2 0x15f7fd5 25 0x537193319320f2d1e241e220c1f021d021b0e0d2815012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t481.length) := [(0xf6611bdad09d359404337e0,0,16),(0x7b6534d3b9124ccc4118f9c,0,41),(0x13f0d4fcd721c572fff5e68,3,13),(0x1ce52cb12de17bc12f276dd8,3,25),(0x2301b07556412a0035908c60,3,26),(0xb68083a356e08967b7769b0,3,33),(0x35e3b73cefb54f376d1a530,3,41),(0xe59c9355bae309d5f0b63d0,13,13),(0x32cf6377bda4596d96e2b48,13,25),(0x33a4db1e5df7692299842104,13,35),(0x171044534adb0ba8fabb06,14,43),(0x16cf0ba968e84fa008e07f48,14,51),(0x1726bbefee81b49eaac10a50,14,54),(0x11bf6e8385fe316fd00ea70,15,31),(0x10d26e9ab9102f051779ddd4,15,35),(0x9760caf6b1f325b7fc40a4,15,43),(0x2160523bde10f02cd9128,16,31),(0x480947fa673131219ad0f98,16,33),(0x13c1b18d79c3400bc183cad0,16,35),(0xdcbc214f9795e32a19d6fac,18,35),(0x499e8fce98bf3f9f8261238,18,51),(0x4666d744189567bf9573e8d4,20,35),(0x7666775771e27dc01abfe2,20,43),(0x4e22a7d8e7c8372aa25708a,20,55),(0x4b9e2acf826f7b2a8dfed4,21,51),(0x4b5bd80e09be02e8cd5e7c8,22,31),(0x8c82794ea4266059335191c,23,35),(0xa4c9d2ebaaadf6ae285d4,23,43),(0x3a3d175bd485c5f4bd66aa,24,43),(0x158f0c8724496a090338a8da,24,55),(0x2fef1ee5a289809795054e0,25,26),(0x738fbc36b7646ee2fd59f54,25,44),(0x1aed922a189ae5fdb901f530,26,44),(0x16fb43b1625ee5dfed203e6c,26,51),(0x1cad766d689f6060572559f4,26,54),(0x18b89d0e216407faf977364,27,53),(0xd568b315d01c6cb7c1cbb68,27,55),(0x559ef57182ba53884febc30,28,31),(0x57cb344119c463a9245a4b8,28,51),(0x630393505183a7a54ecfcc8,29,29),(0x2fd19c7c0ec3ac5b61a7e18,29,31),(0x19bc16d23b9c5ae9b616288,29,33),(0x17576bf9356f4ce0e8136b98,29,55),(0x13c84da7f3f6f67a57459708,31,31),(0x16e77cf078432147db87760,31,41),(0xf82c23a20d6ac064d260fe,31,43),(0x183bd11781fadf8d4c5ba7a8,31,53),(0x1b9a9d3c2049c64c77f06abc,31,55),(0x3730f41dd35b751c67b16330,32,36),(0x1242c8aff3e7c3c4a0a55fec,32,49),(0x182775cbf8139780835dc168,32,51),(0x17824b9eca3ee571905f7e8,33,33),(0x3455201d071e55e7c6ac7ed0,33,35),(0x2bdb1d244b52aed50b813b0,35,41),(0x5d425ad3d4da77746a65ff8,35,42),(0x3ab041dd5690acc5633591f4,35,48),(0xb7d9a3af920522a60b76e,38,43),(0x1117307b4eaedb3f7bdfa4,38,50),(0x2dddc576ca5801630acd41e,38,54),(0x20ef9fd1b06ca1c4042072,38,55),(0x6dfb823d9f364e1129670,39,43),(0x7e19ca4a1c2b1e687cd696,39,48),(0x213de6c1ff8eb0157498d8,39,52),(0x18ca5e97ab46b9121436a2,41,43),(0x140566162049daab4a7ab96,41,52),(0x9e3f6a0c0528b04ace1676,41,53),(0x55822ff56b5cac1588abc16,41,55),(0x1e18b215253fa957aab219,42,43),(0x37d1694439ef1496be724e,42,51),(0xdc24582ab6896863ba538a,42,52),(0xcb30295d87b9cc73a7728,43,43),(0x9d89211e633d58b70e57c9,43,45),(0x19322afcd0dddd5836ae5f5,43,48),(0x8b90c705efdc0c7484a1da0,45,53),(0x1a3094b23b0f51fa86215292,47,47),(0xa06afa23a51b48917993368,47,48),(0x271a2d90a177d64b6f3b872,48,54),(0xf4f793d950b34175e3f4a6c,53,53),(0x32fdb9260b7f26334494a15,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t481 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N481

namespace W113Vega13.C04.N482
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t482
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t482.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x3f070697d43c6635e20,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020136020a04]⟩,⟨2,0x1c409d538a09b36899a,0x100100110200,[.raw 2 0x37df5ff 14 0x136013501330601320206020306]⟩,⟨2,0x222d34c8ae8351d2dbe,0x1001200111000,[.raw 2 0x1f7f57f 26 0x1310237363735372d052a06215e1f061b0619060f160d01fa15]⟩,⟨2,0x1479dc2ef490ca080d2,0x2101111000,[.raw 2 0x3fdd57f 8 0x12f020132020b04]⟩,⟨2,0xcfff9deb90f1a315b6,0x1110210000111,[.raw 2 0x15f7fd5 30 0x1e36053555336e32142d0129782432221e1f0a1d0a0f160d018719012f02]⟩,⟨2,0x34d907e02eddb34262,0x110211000111,[.raw 2 0x35f5fd5 26 0x37363735372d052a06215e1f061b0619060f160d01fa15013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t482.length) := [(0x44a36b6064b25740688,3,15),(0x62acf7caf95b47472d4,3,16),(0x2f91c88ebe30e8addb4,3,19),(0x3010696d08c44f144a0,3,26),(0x10da322df399e30a698,3,33),(0x124cfae362d15c03ebc,3,41),(0x2f615fd54d364e3decc,7,25),(0xa1fd9a098dd06d1338,13,13),(0x147bca42b5d8639d178,13,34),(0x384590fbf8f197ac7b0,13,49),(0x54d1e6fdf13d0665d70,14,35),(0x140c20553808d44d76,14,43),(0x6ac606527647e585fc0,15,35),(0xb251e0e58494c2fe5a,15,49),(0xc6ebdd673154080e94,16,35),(0x3e82b75bd207f9b7d66,16,54),(0x2a61ac2fb0ea8894c9c,19,35),(0xe9b8f04b650cdae1ac,20,53),(0x1408b6dc0b639fe26e0,22,22),(0x18c7ff947ba265e02c,22,25),(0x3268aa7acd3de194c30,22,36),(0x3b68746673189d3bd10,22,46),(0x267e725d515f1857098,23,35),(0x2172d169fb845422238,23,51),(0xcbb1030a0b6c3b0d10,24,47),(0x403c908736b1d8e3b5c,24,51),(0x2f03f5d1188af38f53a,24,53),(0x1a4896853831bf5f12a,25,46),(0x4caeaa07675586e3252,25,50),(0x3a1e4d5e99e48b82a60,26,35),(0x69f0269a05fa02cb288,26,36),(0x135d9635473675690a8,26,49),(0x21c63b3679563b2eb26,27,47),(0xa54ac3771b3ec9462a,27,53),(0x23d79f0574813c2980c,28,36),(0x1300fc73d9e8d143b12,28,49),(0x300b1e6eb63de8c7fc,29,29),(0x75a00620cb8f821bcf0,29,34),(0x4b356d4d9343321fd8,29,36),(0xc6e7420b5956ad7c5c,29,49),(0x44480e1f9cf0682413a,29,54),(0x72dd86ce25f71e85a58,30,36),(0x296ac40badf9b14dd70,31,31),(0x28c53722acff9e72ab4,31,34),(0x582a2b9cbe3347dc158,31,36),(0x2014d8c2b9bc0a99390,31,47),(0x8ad3e87108e422a6aaa,31,53),(0xce85da8c325ca9372,32,43),(0x79bb8a2af02fb54550a,32,49),(0x38a59990e31a8e6bbae,32,51),(0xa280ffe56e71603dfb0,33,35),(0x64a2910cbf1084e1174,33,36),(0x22b390f4339f2ec5cf4,34,46),(0x198302f201e378cf154,34,53),(0x38497d8005b3447a950,34,54),(0x485b31b87ddf4f82fc,35,41),(0x8eccd0b4f73e727a74,35,42),(0x79ba54dd32ab20e59c,35,43),(0x1a769ab4d21069b5c8,36,41),(0x23fc7123626bad40d9ec,36,54),(0x127236a846c88b2da,38,43),(0x564eec34ffc470aa5,38,50),(0x30e64dd7f4d7c70d9,39,47),(0x2065d40f9cf2ba28e7,39,50),(0x12c457e33f302eee1e7,40,46),(0xd1b2f7498732f8ecef,40,51),(0x1ef2f3060ddc410076d,40,53),(0xb33bc5d6742c25cb4c,41,53),(0xac25abf85c8e0d03,43,43),(0x359c19bd9cb85354eb,43,44),(0x49c1d44ac3e1db6648,43,47),(0x6981c4a57cb4719621,43,50),(0x8ab80cfdbc4cc9b0d4,43,51),(0x10cfadcb4109df454b,43,52),(0x235c5dcf35c991ea87,43,53),(0x514c9346b44a39a4196,44,44),(0xa364f13d6a3e8ee18e8,44,51),(0x755a1a785b2c63eda42,46,53),(0x6f2fc477618a2aec257,46,54),(0xb3bd1809fefa4502487,47,47),(0x582d88b9c19fc5704a1,47,50),(0x5302dd0c71bc431e20c,47,51),(0x5a2d46c3747734963be,49,54),(0x13870344ae21ed8933e4,50,51),(0x5f95bcf5d289a4571ea,53,53),(0x371f1aea009c8ac1ad4,54,54)]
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
theorem conclusion : AffineWireTree.Solves t482 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N482

namespace W113Vega13.C04.N485
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t485.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x544b1,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102052d0a240a23041f041b020d0f0d]⟩,⟨2,0x4b4a1,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12d020135020a04]⟩,⟨2,87528,0x100101111200,[.raw 2 0x37dd57f 29 0x1e361935053414330f30012b0a231820021d021c021b08193c19013202]⟩,⟨2,0x22066,0x1100100201100,[.raw 2 0x17dff5f 23 0x1330205360532052f1423021f041d0419140a0a070f13]⟩,⟨2,23126,0x1002010101110,[.raw 2 0x1ff7757 19 0x1936193519321931012b01273223320f013402]⟩,⟨2,96330,0x1000210101110,[.raw 2 0x1ff7757 13 0x1937012b012732071909013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t485.length) := [(2006,0,0),(3524,0,1),(3324,0,2),(3228,0,3),(2584,0,4),(3152,0,5),(1882,0,6),(3190,0,7),(3120,0,8),(2217,0,9),(2749,0,10),(3953,0,11),(3139,0,12),(1365,1,1),(2904,1,2),(2910,1,3),(3916,1,4),(3022,1,5),(2954,1,6),(2812,1,7),(2992,1,8),(3053,1,9),(3537,1,10),(3029,1,11),(2625,1,12),(1421,2,2),(3166,2,3),(3540,2,4),(2915,2,5),(2616,2,6),(3068,2,7),(2883,2,8),(3085,2,9),(2653,2,10),(3281,2,11),(3631,2,12),(1244,3,3),(3714,3,4),(3109,3,5),(2900,3,6),(2946,3,7),(3105,3,8),(3167,3,9),(4089,3,10),(2171,3,11),(3207,3,12),(0xdffe0,3,55),(1562,4,4),(2742,4,5),(4338,4,6),(3314,4,7),(2756,4,8),(2393,4,9),(3479,4,10),(2245,4,11),(3255,4,12),(1628,5,5),(2902,5,6),(3179,5,7),(3267,5,8),(3320,5,9),(2757,5,10),(3555,5,11),(2964,5,12),(1169,6,6),(2746,6,7),(2914,6,8),(4741,6,9),(3309,6,10),(3343,6,11),(2889,6,12),(1494,7,7),(3199,7,8),(3289,7,9),(0x37585f,7,10),(3301,7,11),(2755,7,12),(41507,7,43),(1639,8,8),(3352,8,9),(2771,8,10),(3579,8,11),(2988,8,12),(2069,9,9),(2932,9,10),(2824,9,11),(2016,9,12),(1512,10,10),(3072,10,11),(3858,10,12),(0x293e4,10,31),(0x1058ef,10,37),(1124,10,38),(0x437c0,10,51),(0x286e6,10,52),(0x1672f4,10,55),(789,11,11),(3460,11,12),(1924,12,12),(0x152b2f,13,35),(0xeb142,13,36),(14621,13,47),(0x4c486,13,49),(0x1db48,15,55),(0x130384,20,35),(64677,20,55),(0x406b2,22,35),(50276,22,45),(0xcf55c,23,35),(33176,23,54),(0x25bc8,25,55),(0x58cb6,27,54),(0x90a1b,29,47),(0x96761,30,54),(0x37b4c,30,55),(0x76152,32,34),(0x1f496,32,36),(0xadd07,33,35),(64713,34,43),(0x22836f,34,45),(0x8dcfb,34,52),(76402,35,38),(0xfa825,35,44),(0x130328,35,47),(0xff900,35,49),(0x27ab2e,35,50),(0x2a44c4,35,53),(0x392f4,36,43),(0xe79a9,36,50),(0x2b0ca4,36,52),(0x3c1cd9,36,54),(0x32c45,36,55),(12973,37,43),(0x9102c,37,54),(55204,38,49),(87,38,55),(1107,39,43),(8543,39,45),(9930,39,55),(0x7c66f,40,54),(15433,41,47),(727,41,54),(5298,42,54),(645,43,46),(42959,43,50),(1703,43,51),(0xfbfd6,44,49),(27981,44,55),(0x22114d,45,47),(65518,45,49),(94697,45,50),(0x8f393,45,53),(0x574df,47,50),(0x6a8d0,47,52),(75208,47,54),(0x69bbb,48,49),(0x33e6f,49,49),(0x1412d7,49,50),(98214,49,51),(0xd42bf,49,53),(0x2b7fe,50,51),(57197,51,54),(0xb6a15,53,54),(40408,54,54),(0xc6b44,54,55),(0x768bd,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(449,![32,-14,1,-40,-30,22,-26,-6,22,22,-11,7,-39]),(28156,![0,1,-2,0,3,-1,-1,1,-1,0,-4,4,-2]),(26472,![2,4,-3,-3,2,1,3,3,1,-3,2,-4,-2]),(1288,![1,12,-16,-13,16,-6,-40,16,-6,38,-16,-37,34]),(648,![34,-2,4,2,-6,0,-28,3,0,-40,3,9,27]),(1545,![17,-16,8,-40,0,12,-22,-16,12,14,17,-10,-25]),(378,![31,28,-28,20,32,-5,3,19,-5,-12,32,-9,-40]),(596,![13,4,8,-8,-21,6,32,9,6,-14,2,-40,5]),(1489,![5,-7,6,0,-10,10,23,-24,10,-40,-1,35,-23])]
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
theorem conclusion : AffineWireTree.Solves t485 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N485

namespace W113Vega13.C04.N486
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t486
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t486.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1ff72c07ee380f088,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c021e371936193537341932012b6e230c1f0c1b021a0c0e7317]⟩,⟨2,0xc9bccf692b89a1c8,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12d020135020a04]⟩,⟨2,0x600493aea6351460,0x1002100111000,[.raw 2 0x1fdf57f 27 0x131021e371936193537341932012b6e230c1f0c1b021a0c0e7317]⟩,⟨2,0x17446bc6b1bd27cd8,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102052d0a240a23041f041b020d0f0d]⟩,⟨2,0xa89ceda86675300,0x1001200111001,[.raw 2 0x1f7f57d 10 0x1310200040137022404]⟩,⟨2,0x1d08d3e9160f280,0x1110210000111,[.raw 2 0x15f7fd5 25 0x53614331432052d1e241422061f021d021b0a0d1e15012f02]⟩,⟨2,0x1a89a69289333630,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,0x1ef26b3d529f7e30,0x102101111000,[.raw 2 0x37dd57f 8 0x12f020b04013202]⟩,⟨2,0x2869c251f8b4e770,0x1002010101110,[.raw 2 0x1ff7757 19 0x1936193519321931012b01273223320f013402]⟩,⟨2,0x3cc8d045a2be37a0,0x1000210101110,[.raw 2 0x1ff7757 21 0x1936193519321931012b0127642432233211013402]⟩,⟨2,0xe09d8dca2ed1440,0x112101010001,[.raw 2 0x35dddfd 19 0x134021936193519321931012b01273223320f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t486.length) := [(0x15c85b6b8df41f62c0,3,3),(0xadcb8feb9606550a0,3,13),(0xaa0f1befd232dfb0,3,15),(0xf35a6951dce5a193e,3,36),(0x191e6392de62eb88e0,3,44),(0x239cecc0c78065198,3,53),(0xd325115c686f1480,10,10),(0xf9d2bc0fb06aafc0,13,13),(0x9910d885f08b435d8,13,35),(0x91be0b65f25222d52,13,36),(0x622cb0b4768c00,13,43),(0x22df9e9df14e1e270,13,44),(0x99f534498d2d3cb00,13,49),(0x77ad7651a8e7fb5c2,14,35),(0x7bd8bbbb9c55add96,16,35),(0x169f8536d23416878,16,54),(0x75afecf15cfcae30,18,54),(0x1e149d5864fd62f40,20,35),(0x18941ce619bbd1bc6,22,35),(0x605185dfd40a6388,22,50),(0xcbcfb9d2e79bb490,22,51),(0x9c02bac0627c9238,22,54),(0x78c52e2b406f23da6,23,35),(0x1382d31c90783bb58,23,54),(0x447ab7edb430728,25,43),(0x27e53e01edd06aee,26,35),(0x206aa336769e9b360,27,34),(0x1567e000643a925a8,27,47),(0x3699f42c16a685054,28,36),(0x7bab73bb318f8680,29,34),(0x23c11f33e36dc4e86,29,36),(0x26f029c75bd7d4e0,29,55),(0x120526cad0cd9590,31,31),(0x5ad0b9cfe00169f0,31,34),(0x27cb5262ccfa3eb38,31,36),(0x32220b66f779a40,31,39),(0x2cd3780fda46e508,31,54),(0x3d9bd474ec9952c8,32,51),(0x69e52fce2075ba21a,33,35),(0x75854085b823e3688,33,36),(0x621b7b5e2775d68,33,54),(0x118ca4010257f08c40,34,34),(0x1246c283c7f7d1cca8,34,47),(0xa37cc6c69c64a1b68,34,52),(0x5b291284f35a6630,34,55),(0x2d30ca2c39414eb,35,38),(0x2b3665b9c6e81b7,35,39),(0x17bbf130e2d4799,35,43),(0x19e8e211627aabbf58,35,44),(0x5f4984927f98f0947,35,53),(0xafa6f04a718d71c1,36,43),(0xa4ce2b3137bc8fe8,36,50),(0x38f2804f3a54c0bd7,36,52),(0x7120464b0369d090,36,53),(0x22e2811742d46fc3cc,36,54),(0xfbd7576a093d150,39,54),(0x12405bd66481c23c,41,54),(0x12b213f7dc39e48,42,47),(0xcf4d610ee48fc8,43,43),(0x32d94de2c4d34720,43,46),(0xcb9a3e2c168929c,43,49),(0xcfd031669d49374,43,50),(0x17ac04398b570a6c,43,51),(0x132b1ec47286004,43,53),(0xf6ac115a040bac8,43,55),(0x1614b71a7cdebe0710,44,49),(0x9aea72db6b3e4d08,44,53),(0x64d0c68b52c568778,47,47),(0x31bdc3c79edcc2ac4,47,50),(0x13b55afd929b1742c,47,51),(0x42394078799f096d0,47,52),(0x4751cd9dfdc71ddc,48,49),(0x111ee2c5cdb926d04,49,53),(0x3f21db43088a0f804,49,54),(0x1663a4f34b83d0594,50,50),(0x549d557124db7478,50,51),(0xfa3a2aef1647d550,51,51),(0x1967a1cb40946caa8,51,52),(0x6d6fa032d097cc0c,51,55),(0x4ef1555475efc860,53,53),(0x2671f750fa32bc18,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t486 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N486

namespace W113Vega13.C04.N490
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t490.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x63f59b49ca8c66a7624701d4,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020136020704]⟩,⟨2,0x3cab069d472db2ef058fdf2a,0x1000100110200,[.raw 2 0x1fdf5ff 41 0x12d0201e13901fa3801fa3502933401af3201e12f0b2b012603c22301c81f1e16640d03c20303f41b]⟩,⟨2,0x2726907c42b8849d9e43a2ae,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12d020135020a04]⟩,⟨2,0x4b7e1717bbb8038fd2a97316,0x1000200110100,[.raw 2 0x1fff5df 19 0x12d0205370536052f052e061f0216020d0a0f]⟩,⟨2,0x5ef6633638d4ab860b000c7e,0x210100101100,[.raw 2 0x3ddf75f 21 0x13902053805370a35052d0221021f0219040d0f11]⟩,⟨2,0x724566537b7bfbad3679205a,0x110100201100,[.raw 2 0x35dff5f 24 0x1390203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x482d27e37041568bde3128a4,0x1001011210011,[.raw 2 0x1f75df5 24 0x3290127022614210a1f1e1a66190a150a12029813013902]⟩,⟨2,0x362b6a2b4ef4eae7729fcb6,0x1110210000111,[.raw 2 0x15f7fd5 25 0x193732334b32012b01296424141f0a0f140d32006415012f02]⟩,⟨2,0x1af865b4f67ca6ea33b95504,0x1001200111000,[.raw 2 0x1f7f57f 17 0x131020539052d041f021b0219020d0a0d]⟩,⟨2,0x25d26aa058d90086f4cb510,0x1000100210100,[.raw 2 0x1fdfddf 23 0x12d020f39053705350a2f0a23061f04190416060d0f13]⟩,⟨2,0x64b7c3d19c2e4906b6319c32,0x1001010110200,[.raw 2 0x1f775ff 28 0x1380232397d361933322c022b012a4b2801273c21501f0a1602c517]⟩,⟨2,0x2f7f2e4ba0f78fb20bf9f84a,0x2101111000,[.raw 2 0x3fdd57f 21 0x12f020539053705330a32021f021a020e040d0f11]⟩,⟨2,0xe3702e3fef75456c689da26,0x1101211000,[.raw 2 0x3f5dd7f 26 0x12f0205373c334132372d0129142401be236e222e1f240d7815]⟩,⟨2,0x171ba304f1d53702292499ca,0x1001211010011,[.raw 2 0x1f75df5 31 0x53519321430192f192e022b5024041f021d041b06190c17120d461b013902]⟩,⟨2,0x6bca125889aa7bf1f796ec42,0x110200101100,[.raw 2 0x35ff75f 31 0x13902053519321430192f192e022b5024041f021d041b06190c17120d461b]⟩,⟨2,0x6a9c48865545745f9ea7028c,0x110201000111,[.raw 2 0x35fdfd5 28 0x1963901963601963401962d062b012a0a21781f3c1902c513012e02]⟩,⟨2,0x1161cdcf54ae5380750d7e7c,0x110211000111,[.raw 2 0x35f5fd5 17 0x539052d041f021b0219020d0a0d013102]⟩,⟨2,0x1131ca5551356432e06847b8,0x112101001011,[.raw 2 0x35ddf75 21 0x539053605350531052f041f041d02160f11013802]⟩,⟨2,0x1079cbb7ec294fee00b3e230,0x112101000011,[.raw 2 0x35ddff5 25 0x5390a370f360a320a2f0a24061f021d021914130138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t490.length) := [(0x5d46b5098a605d527285e458,13,13),(0x102c19bb7aa80b83448bf68a,13,53),(0x13bd7305bb09bfbf3f3392f72,13,54),(0x6b40be5422fe7fbf13266b6e,14,53),(0x200bdab8682618f9f4b2761e,15,50),(0xf130d8cc18c34e63b1cdc24,15,51),(0x9fe5c2b7a0e23c5622892ae6,16,44),(0x189992574a53a0d91fb56080,16,48),(0xb63059b764e230724f48ef0,17,53),(0x2d8fe16d57bda7008bd0f260,18,35),(0x22d944495320a3a615c75270,18,44),(0x9e9e30e011706bad68060c4c,20,56),(0x1a2c722390500dafcff58284,22,22),(0x23750e36d4e52f5b066ef6f4,22,23),(0x23afeb88351e7326955966e4,22,26),(0x2809b02f93ccd1620ee8c9bc,22,31),(0x6d9402188d83dff8f14e258,22,43),(0x4fade4a7a00e1b50ea8a5ea6,22,53),(0x257770c41f2f6d742ccf12a4,23,23),(0xf44e165c43f740a1b37b86a4,23,25),(0x1cca4091404a6a8db9f9361c,24,24),(0x27658efa669cda8b1d87b58,24,46),(0x83b548f9e0e1b93652532264,24,55),(0xbc79d3657141f5febbedb872,25,40),(0x297220e8caa7603009242f56,25,43),(0x65fcec1b39e65f4d719542c0,25,48),(0xbacc00bf4e456bc3a2f167d6,26,49),(0x613f474d6972b6b12dda1dca,26,51),(0xebbc5d41fdd6bbc56576f64e,26,54),(0x24c2860e74eab4470087061e,27,55),(0x3cd2f071fdf0fe810b3f1eac,27,57),(0xc17f7d97268de3d7dc61e5e8,28,31),(0x57538b8df113130072b485ea,29,47),(0xd6167e6d72f95323fa572c5c,30,31),(0x160123f2e43aca6d4a5e1b9e,30,48),(0x1045bddfce4ad77c87f8b000,30,50),(0x1476d6a8080a51ed77f8e47c,31,31),(0x6f0c3c603066fbe7e253f8c,31,32),(0x4ef22f337db44b3f1c7df56,31,42),(0xdaa370bfda2772dc4ba37b4,31,43),(0x2d29da904b0d102bb888bde8e,32,49),(0x14e71ed3302820630e6e9a9c,32,51),(0x7a3b5d9e82883b3cde99ed9c,32,54),(0x15e6ecf408ae2898e744344,33,33),(0x14265f5f9766d544ade23c374,33,36),(0xcbbcca5b66954944ba080f64,33,44),(0x91b737fafed5f814d5889ae,33,51),(0xba763b6df05e410032d9d2f2,33,54),(0xec52bf657b6c1d61f9970a8,35,42),(0x9833f09f0cc38a129f9668c,36,43),(0x18347550dd2f0c790dae54c8,38,49),(0x16675b6bc8c2de51a5e7bda5,38,50),(0xbf338330ca3c5c4c0ef95b5,38,55),(0xc48ceed9e55862d3b337c0c,38,57),(0x81e5d3f5b6530b495920b46,39,47),(0x255e5d06e655148db1d0a7c,39,53),(0xfabf6ec4b0f989b99c13fe2,39,56),(0x252d7435d13cc23ecb7e2940,40,41),(0x59ad517221144d80c558c03,40,43),(0xacae6f9a706239a0d5a6279,41,44),(0x7cda83962f23403db7b0231,41,45),(0xd1d61ef935be8c03da2b349,41,50),(0x17169bc32652a7ff10f86ea,42,43),(0x27f9c7a9abed0f53eb4a635,42,47),(0xf766d81d6661c2293cefd91,42,57),(0x933a52619dfc8c92c6fe5,43,43),(0x3f762e8a425150af05be79c,43,47),(0x7293c76c7205c32b0228f3,43,49),(0x2e377b7dc10d57e4bf8bfa0,43,51),(0x109b9bdcbb06af7a029b9c47,43,54),(0xc0513b662b58ca3587d6e5c,43,57),(0xe72f72a868b15f937666ee3b,47,47),(0x7256440226b972d9a38178e,55,55)]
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
theorem conclusion : AffineWireTree.Solves t490 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N490

namespace W113Vega13.C04.N491
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t491
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t491.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,33758,0x2110100101100,[.raw 2 0x35df75f 8 0x133020a04013902]⟩,⟨2,0x34c16,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020136020704]⟩,⟨2,56142,0x1001200111000,[.raw 2 0x1f7f57f 15 0x131020537052d061f0215020d0a0b]⟩,⟨2,63995,0x1001210111000,[.raw 2 0x1f7757f 27 0x12e020a371e361934052f1e2d012b14241e23181f021602153717]⟩,⟨2,46200,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,0x2c162,0x2001011010011,[.raw 2 0x3f75df5 8 0x139020133020a04]⟩,⟨2,0x31aca,0x1001010111200,[.raw 2 0x1f7757f 29 0x1380203040a371e361934052f1e2d012b14241e23181f021602153717]⟩,⟨2,91676,0x1110210000111,[.raw 2 0x15f7fd5 25 0x193732334b32012b01296424141f0a0f140d32006415012f02]⟩,⟨2,8502,0x100101111200,[.raw 2 0x37dd57f 32 0x41391e3832371e353233192c012b19282823022134201e1f041901821b013202]⟩,⟨2,24102,0x110201000111,[.raw 2 0x35fdfd5 27 0xa371e361934052f1e2d012b14241e23181f021602153717012e02]⟩,⟨2,75494,0x102101111000,[.raw 2 0x37dd57f 33 0x19b37018235019b2f01260a212a20141e0a1c0a1a0a120a110a0d02cf19013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t491.length) := [(1361,0,0),(2662,0,1),(2636,0,2),(2527,0,3),(2551,0,4),(2508,0,5),(2602,0,6),(2288,0,7),(2540,0,8),(2387,0,9),(2814,0,10),(2692,0,11),(3067,0,12),(0x3aae8,0,16),(0x44e06e,0,36),(89420,0,53),(0xfbdf2,0,54),(1218,1,1),(2326,1,2),(2575,1,3),(2743,1,4),(2709,1,5),(2592,1,6),(2394,1,7),(2643,1,8),(2635,1,9),(2526,1,10),(2746,1,11),(2933,1,12),(936,2,2),(2319,2,3),(3087,2,4),(2926,2,5),(2736,2,6),(3112,2,7),(2826,2,8),(3325,2,9),(2174,2,10),(2770,2,11),(1633,2,12),(377,3,3),(2860,3,4),(2841,3,5),(2485,3,6),(2391,3,7),(2845,3,8),(2728,3,9),(0x42ddbd,3,10),(2673,3,11),(2394,3,12),(0xfe69c,3,15),(0x51cf6c,3,36),(0xb6293,3,46),(0x2dfa1,3,50),(0x2d8da7,3,51),(0xc8bb2,3,52),(0x26f19f,3,54),(1191,4,4),(2480,4,5),(2561,4,6),(2634,4,7),(2484,4,8),(2358,4,9),(2689,4,10),(2437,4,11),(2880,4,12),(0x323448,4,49),(1282,5,5),(2605,5,6),(2833,5,7),(2569,5,8),(2573,5,9),(2561,5,10),(2472,5,11),(2455,5,12),(1299,6,6),(2665,6,7),(2645,6,8),(2561,6,9),(2612,6,10),(2488,6,11),(2695,6,12),(1583,7,7),(2882,7,8),(2767,7,9),(2572,7,10),(1897,7,11),(1861,7,12),(0x91b57,7,22),(0xa6a3c,7,47),(0x4a7e89,7,49),(0x4133e1,7,50),(0x38a821,7,51),(0x4a067,7,55),(1285,8,8),(2639,8,9),(2577,8,10),(2498,8,11),(2531,8,12),(1151,9,9),(2661,9,10),(2163,9,11),(2792,9,12),(1177,10,10),(3136,10,11),(2889,10,12),(0x2cb1da,10,34),(0x1ddc58,10,35),(37661,10,43),(0x37921d,10,55),(1329,11,11),(3519,11,12),(1244,12,12),(0x1b5d2,13,50),(0x1a7be,13,51),(18567,14,35),(72211,15,35),(13057,15,50),(87875,15,51),(0x4f243,16,50),(0x4974d,20,35),(0x5ac86,22,36),(0x25c36,22,50),(0x24a7e,23,35),(1485,23,43),(0xd9ec7,26,35),(0x7b717,27,35),(0x83bc8,31,35),(0x274b26,31,36),(18666,31,43),(0x19969,31,45),(7118,31,50),(0x3a68e,31,55),(0x47642,32,36),(0xc4061,33,35),(0x164c64,34,36),(0x22bb54,34,51),(65018,35,41),(0xf0cab,35,50),(0xc820d,35,53),(0xc91d4,35,57),(27097,36,43),(0x10a350,36,44),(44088,37,55),(1313,39,55),(0x12b7c5,40,49),(22602,43,47),(30859,43,49),(7792,43,50),(72222,43,51),(26408,43,54),(0xafcae,44,49),(0x1660b5,44,54),(0x13d230,45,49),(0x318a8,46,47),(0x85c02,49,55),(0x7cc45,49,56),(0x31bb8,49,57),(0x70db6,50,50),(66846,50,53),(0x137c6d,51,55),(52735,51,57),(0x6987a,53,57),(71340,54,55),(0x5fdee,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(38363,![4,-2,-2,1,3,-1,-2,-2,-1,-1,4,4,3]),(645,![15,12,-22,0,0,-10,-3,-40,-10,-11,13,30,36]),(304,![1,-7,2,1,-8,-6,-2,25,-6,-4,-40,22,22]),(898,![7,-1,-38,-40,16,7,4,1,7,22,-13,22,-29]),(3037,![9,3,-15,40,2,-5,7,8,-5,11,3,14,-15])]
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
theorem conclusion : AffineWireTree.Solves t491 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N491

namespace W113Vega13.C04.N492
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t492
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t492.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1f11ddce7156a10deb250,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020136020704]⟩,⟨2,0xdd9ae6f45aecbfcf0c0,0x1000200110100,[.raw 2 0x1fff5df 31 0x12d02019b38733737350f32732f642e022605255c1f241b3e16400d02c019]⟩,⟨2,0x27df6f4219a183434e40,0x1000210110100,[.raw 2 0x1ff75df 30 0x12d0207047d381937323532341931192f022b02260a1d0a1b1e16019617]⟩,⟨2,0x50f2a8eddde07a84ecd0,0x2111011000011,[.raw 2 0x3575ff5 8 0x136020704012c02]⟩,⟨2,0xa2a0df0f4882a78d69f0,0x2111001000011,[.raw 2 0x357dff5 8 0x13602012c020704]⟩,⟨2,0x1343462dda19984a94890,0x110201000111,[.raw 2 0x35fdfd5 28 0x2ac3802ac3402ac2d0c2b072a02ac230a21781f3c0e04f113012e02]⟩,⟨2,0x220a206fd9e75d1c8ec0,0x1001010110120,[.raw 2 0x1f775df 26 0x4b370a2b012904260a1a3c191e181e161e0f1e0d01fa15013802]⟩,⟨2,0x267eb0d3e6fb98367a00,0x110101001021,[.raw 2 0x35ddf7d 26 0x138024b370a2b012904260a1a3c191e181e161e0f1e0d01fa15]⟩,⟨2,0x455cbf9135bcacb649f0,0x102101111000,[.raw 2 0x37dd57f 33 0x19b37018235019b2f01260a212a20141e0a1c0a1a0a120a110a0d02cf19013202]⟩,⟨2,0x480ab5a6ac9ed1dc660,0x100101111020,[.raw 2 0x37dd57f 31 0x233819371935282f0f2c022b3c243c2304200219080f0c0d1e07321b013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t492.length) := [(0xc5683791637d62a6ace0,3,13),(0x5973cad9d85ada95a270,3,39),(0x136e13ca5216db33182a0,13,13),(0x7febc48100e1d835f77a0,13,35),(0xf65ea4da817508c408,13,43),(0x135908ff09c3888136ba,14,43),(0x292823fc2e9c7b81a8a0,14,53),(0x88d89d00dd2481b399d0,14,54),(0x16fa167dfdf8a61013400,14,56),(0xa0ce58a380e0683bd1e0,15,35),(0x3143afd195332a4401e0,16,31),(0x5019520c753adacab780,16,32),(0x4b67642117b73b03aec0,16,44),(0x16c74cf3504735eadd10,18,55),(0xe693c355b5d8187b2d40,19,35),(0xabe6f4cd2ce431f65760,20,31),(0x19f2ac722952e890c4c0,20,32),(0xae76cc489d747f62cf2,20,43),(0x6a7de326e165b62b55d0,20,45),(0xd28b892f7f2e0fe99bb0,21,50),(0x155fc118ea7535c370740,22,35),(0x3288fc8549623e7bb8e0,23,47),(0x145dd30069a7fb2cb3870,23,50),(0x1a46f1ab7cc315ec30120,23,55),(0x8289ab4574e738ffcda0,24,36),(0x1d20040e973b52563af0,24,43),(0x192ef1f48a7c1e86f24c0,24,45),(0x35566c5ed5ba64c75be60,24,46),(0x1a851b5f0939c14df080,25,32),(0x72d0fb675e78ba45e420,25,33),(0x149e1ab2eac825afccdf0,25,47),(0x21b7f8606944ef35c580,25,49),(0x8059f8be983db4374df0,25,50),(0x2c36e46673674b2519070,25,56),(0x32cb17007736e87799e80,26,35),(0x31ee00530e8ca9b61d380,26,56),(0x8ff4b22faaeabc08d190,27,56),(0x945312294fdab5ef620,29,45),(0x5e6f57831a3e4520dfa0,29,47),(0x5f92de5d1f8d94e780,31,39),(0x67802974253876f6870,31,42),(0x815ea7f51d8c6a8ae850,31,55),(0x4b376e7cc04d11003c0,32,41),(0x1ebbfd15933b01d33dff0,32,46),(0x95557b71814d38a9b80,32,49),(0x17197eff067c9da64d290,32,50),(0x147ad1c5e86784c8871e0,32,55),(0x3ab6c3e20ee6516aaada0,32,56),(0x540a769ee57279fb931c0,33,35),(0x342f4816a698820cbb5a0,33,36),(0x48026299421437d0b000,33,45),(0x166cd92091c26fb90ba00,33,50),(0x29b4ce0607eb2822b4150,33,55),(0x5de4af8ec6e65869fdd50,33,56),(0x20101ad56e1f76be310,35,38),(0x5f2ee72feebd593e0bc0,35,39),(0x1f8584b7a2f906eeb0a0,35,41),(0x9fd6df3d81271ef7bed0,35,42),(0x6585d859082d80fd5c,38,43),(0x2200cb0a34601ddd4f38,38,47),(0x184e2beefbd036b136a8,38,53),(0x1e124a59165c07b0ef30,38,56),(0x23d4924851c96e7ba7,39,43),(0x3bafa7f8733f5e8da968,39,52),(0x92fde8bf355ebffee188,40,55),(0x2079fefc51d6187a1cc0,41,45),(0x26bd6c37f0d6efa0138,41,47),(0x168c5f77da35203f038,42,43),(0x6b11bf80cb36cbc6f18,42,55),(0x17500b5c623320476ec,43,43),(0x77fbbfc4ec763937750,43,48),(0x7c5979de4b021b3fa1b,43,50),(0xfb1dd91b2a13691b530,43,51),(0xed777a4cbcfa058f8e8,43,54),(0x1d73df6a5f7e69171a20,43,55),(0x1af293098cdd88e9c68c8,45,46),(0x7be8d822e37d2282ddf8,45,55),(0x49e803d9e615b75f51f0,47,47),(0x2844d1cf9f85dbb7f8a18,48,56),(0xad21046ee708f5d9c160,51,51),(0x3d5ef268a31393f4b4b0,52,56),(0x6e973ed132084a79acf8,53,53)]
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
theorem conclusion : AffineWireTree.Solves t492 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N492

namespace W113Vega13.C04.N495
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t495
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t495.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x19c5815780dcf08d9452,0x100100121100,[.raw 2 0x37df75f 10 0x138020139020a020706]⟩,⟨2,0x8a3bcbd294da080f1b6,0x100100111200,[.raw 2 0x37df57f 34 0x13802193901963732340196324b2f192d022b02261925141b14191415280e02de1b]⟩,⟨2,0x813cf99e3b0b3bfc996,0x1001001020011,[.raw 2 0x1f7dff5 10 0x139020138020a020706]⟩,⟨2,0x1ee7bfc7ad3e52acdafc,0x200100111100,[.raw 2 0x3fdf55f 8 0x138020136020704]⟩,⟨2,0x1414bf3e2e127e826602,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020136020704]⟩,⟨2,0x20e8d0d24d9ec3f6aed4,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x139020133020a020706]⟩,⟨2,0x100842f2c5b5a38c5b36,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,0x1f000f15146575a40fba,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102052d0a240a23041f041b020d0f0d]⟩,⟨2,0x18ce4292088049fa78fe,0x1110210000111,[.raw 2 0x15f7fd5 21 0x5380a330f321e240a22021f021b060d1411012f02]⟩,⟨2,0xd9085a5f71fd131e3e,0x110211000111,[.raw 2 0x35f5fd5 17 0x52d0a240a23041f041b020d0f0d013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t495.length) := [(0x7a43cbf88b336ff87824,0,16),(0x5b793ad64bf64636b46,0,41),(0x5e98b7f86b26f9878ccc,3,13),(0x893d7cd8f0f6eb5b87b4,3,15),(0x4a7dc2448f39c8de5d04,3,18),(0x102cb6e99f0288d8a61c,3,41),(0x21b6f1584be5715cbaf6,3,51),(0x2b4d648631c800f90f6c,3,53),(0x5e8f10a2cefb5edea6,7,43),(0xd02a084d893ea34ea0,13,53),(0x565a398f1c90a01dea4,13,57),(0x8821b5647adc8f76160,15,31),(0x933723b6c671cd679f08,15,34),(0x33d561ecc96d52615950,15,49),(0x6b95f1f9f02a19e03564,16,50),(0x2d4ee59e700a4eca9b58,21,34),(0x399c71f5020b5996a8a4,21,47),(0x71876699d87edceca90,22,22),(0x45f98bf614cb0637080,22,23),(0x464cc292ce1f98571dc,22,31),(0x49354b2e8484dccd197c,22,35),(0x2e8ec6f934593480ce8,22,51),(0x32d0784d75f922564c8,22,53),(0x4fa59f164f707eedfd30,23,34),(0x1f4cea6276cfdb4c8648,23,35),(0x11f57a6670a90d652444,23,36),(0x2e00afda6832035b496e,23,49),(0xfeae0d1a2393d7b000,23,55),(0x25f8430884ee908835ac,24,34),(0xa780a38de8af6b13864,24,50),(0x4d0bb664ddfe395bf98,24,51),(0xc8fd46a10886543a1ed4,25,36),(0xe3895f3be534722ea24,25,55),(0x22859d7dd284e2320bfc,26,36),(0x60221c65c975eb63680,26,50),(0x1d23236b728884541610,27,35),(0x1d8cb532e0ae8da593e,28,53),(0xa968b1d08f301817b8c,29,29),(0x101c7de1ed67c9a46258,29,35),(0xb9959f502a7237b136,30,50),(0x19efacec22e46be42f10,31,31),(0x1cd5c3284744c15ee51c,31,32),(0xc3a50294625f19bbc14,31,33),(0x27b8d69eb53918ac7fcc,31,34),(0x7c2c5fbbbb8b8b479848,31,36),(0x1f9947f920de923f386,31,43),(0xa436cc62b8b03b9d950,31,45),(0x3641fa8d3cfb05035eb6,31,56),(0xcf6fda9d51ab49188820,33,34),(0xd402e3efdd0e5064c80,33,53),(0x62e1c41f8406457f422,34,41),(0x17dab004ca63e7d2bf4,34,43),(0x578149874ceb72c7e918,35,40),(0x10e608a9c1406b4ffa66,35,43),(0x3cc22f43e1e086bf30c,36,43),(0x95c2dd17591e890968a4,36,55),(0x1e3ce10c3b5ee09e517,37,43),(0x842debf187c44453df70,37,56),(0x869086c708e6ef4f82,38,53),(0x3e997ef609d4b4357d,39,43),(0x5d130a03a60bc4b090,41,57),(0x6dcdb2235800cac6c4e,42,50),(0x88c8a514aa80de7a92c,43,47),(0x3f02376bde80122239c,43,50),(0xdc2cdc3a1346b8bef78,43,51),(0x8711f8bfb73002daedb,45,46),(0x432562df840e7703a84,45,47),(0x2d043fa6ce981d4f9bf1,45,49),(0xfc83fdabb2a1bf32292a,47,47),(0x4f4dbb5d749b48f4febc,47,51),(0x81fc22f4b623611349cd,49,51),(0xcf76c9547d783833274,49,55),(0x36b48f3f0eb56b844737,50,51),(0xa936fc01aa0fbfeb8c44,50,53),(0xe4aaa728089e54a2e3fb,51,56),(0x1c1a216ba7f05a54e6f0,53,53),(0x388896f3b239a10c8cc0,53,54),(0x750d1d735dd7bb68f589,53,55),(0x3711ddef58198726284d,53,56),(0x89debab475ee7f0072ef,53,57),(0x95559cdd92091577ed2a,54,56),(0x56a7d9813611828d5202,54,57)]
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
theorem conclusion : AffineWireTree.Solves t495 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N495

namespace W113Vega13.C04.N496
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t496.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xab12c8d4d10efa35cc4,0x100100111200,[.raw 2 0x37df57f 34 0x1380201c837323401c8327d2f322d022b022619250a1d141b1e191415460e03c21b]⟩,⟨2,0x5c2a582617e09800a10,0x200100111100,[.raw 2 0x3fdf55f 8 0x138020136020704]⟩,⟨2,0xa1aa1728e1f77e0d618,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020136020704]⟩,⟨2,0xbbf396693d290d54c4,0x110110201100,[.raw 2 0x35d7f5f 32 0x139025f3605315f2c042b02210220261c50190216021502130212020d01cd1b]⟩,⟨2,0x3bee5ae726874d919a8,0x1112010000111,[.raw 2 0x15f7fd5 23 0x5390a380535053314320a22021d040e040d1913012f02]⟩,⟨2,0x82a05dacc6691f56168,0x1110210000111,[.raw 2 0x15f7fd5 28 0x19391938323364321930012b01290196243222141f1e0d7d17012f02]⟩,⟨2,0x69828f858795a01d4d4,0x1001001210011,[.raw 2 0x1f7ddf5 32 0x5f3605315f2c042b02210220261c50190216021502130212020d01cd1b013902]⟩,⟨2,0x4cb5cdf265074180690,0x1001200111000,[.raw 2 0x1f7f57f 21 0x1310219391934192d012b012a1e1f0a190a0d4b11]⟩,⟨2,0x9681234a0b065ba18,0x2101111000,[.raw 2 0x3fdd57f 23 0x12f0205390a380535053314320a22021d040e040d1913]⟩,⟨2,0x2e5331ae2080b761ae4,0x1000210101110,[.raw 2 0x1ff7757 29 0x7d3932373235193319326431192e062b012701c824281901af17013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t496.length) := [(0x10703f57df3c0f6ce9f8,0,13),(0x10ea3ff59b3b871f7730,0,16),(0xe6123921a005b3e78b8,0,29),(0x2ca4791b89a6b8c17c,0,41),(0x68a01a7553fd21b53ab4,0,54),(0x782293600bc43777ddb0,3,13),(0x5748d8f0c19bc021ed0,3,15),(0x1235483699b5561b2d88,3,29),(0x8cf054e5ec7bac432c0,3,33),(0x266ca894f7e2d52bbbc0,13,34),(0x364a249d5e14bfcdd0,13,43),(0x2247eb13bf98b012c48,13,49),(0x8149d4ca9bd84d2f89c,13,53),(0x14ae31c60e34dc4dfac,14,43),(0x76b0f9a420474804a90,14,49),(0x536a0998c7e112a0bc0,15,49),(0xc16a923adf8ce1864,16,43),(0x534f7a8e2bd8cd835b8,17,35),(0x857bbea997df872ab80,18,35),(0x8ae9afab2cbba0f3c,18,43),(0x965270bad11bbf13c,19,43),(0x1a6b2aed18f89b68dc84,22,47),(0x1d9dfd6eee87f2c82914,22,50),(0xbe3b20260c8df4f1dd2,22,55),(0x17d3186f02c72fb07078,23,35),(0x54d8daf8fc8510de920,24,35),(0x1f68dcca6d849f50080,25,25),(0x1b36f8c7dc4ec05ba10,25,35),(0x1281e90d0fd1e5829758,25,36),(0x6c61589ebf80c73c9c,25,43),(0x183598efac972fbf9fc,25,49),(0x18ebb9c805751a3b4604,25,50),(0x1a9b80fbb99616ba458a,25,55),(0x2434a63a70a93c6e19e8,26,34),(0x563c5e9cb21b9368ef40,26,36),(0xe03373f13f02ef947f0,26,49),(0xe7703eb04a2ef4dac4,30,43),(0x24df44487080e7c648,31,43),(0x187e3abc24fe560362ac,31,44),(0xc98d7832344ac547e78,31,47),(0x11a5e37403e8b2f68b48,31,52),(0xb0d7ae4f6befad61b4a,31,55),(0x58ab4bb00d1bf709b4,32,43),(0x192ae57997b70c5b4390,33,34),(0xedd4098f5c6ca0bcc18,33,36),(0xd4655c22889f97c77cc,34,44),(0x1a2f21b478c53a1ab502,34,55),(0x4bc1bf1c6c80edd08464,34,56),(0x8dde99c90877913d0,35,39),(0x144656c273edd346f304,35,47),(0x69d921f34215a030f70,35,53),(0x97a3488e641f0b38b2d8,36,36),(0x1125864f8ca5076ffc80,36,45),(0x1053d220f4771e61a694,36,55),(0x247c1a742b0daf28ed0,39,50),(0x258567dfef6a390df2c,43,51),(0x672fd845af9d9d7edc,43,53),(0x8ab3bb947ff8f44c6c,43,54),(0x8f18949d216f46d844,43,55),(0x4125cd118fa002e6a0ba,44,53),(0x30cc58f0f99a5ca51d4c,44,57),(0x5ae75902a692225a9e86,45,49),(0x69ce5476db8d9c33541a,47,47),(0x53a2f474e8e11af8f540,47,51),(0x479633373217eee88ca,47,57),(0x222a172671aaf3b3b20,48,53),(0x49de6ca58cb635d87a9,49,55),(0x390f9f9d0cc30ae31ee4,49,56),(0x402ff6d4b55a55f811be,50,51),(0x316b0a769293f11e7a28,50,53),(0x1c11c27435f586b20a32,50,57),(0xc775ae396c4fba63ed4,51,51),(0x30f60ebda15f5d27f5c8,51,55),(0x2e3146b9b301980cc90,52,54),(0x1fc15c7385e490d55600,53,53),(0xab8684e2a77e94d158e,53,54),(0x1d95a3368ed5afae5f29,53,55),(0x2a0723daae150afbdfa4,53,56),(0x2f2e3a5b2c13ad9da0dc,54,56),(0x2eebe7b285e29ab93c66,55,57),(0x21fbf28c482b73058498,56,57),(0x429740c677acc0d908a8,57,57)]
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
theorem conclusion : AffineWireTree.Solves t496 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N496

namespace W113Vega13.C04.N498
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t498
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t498.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2032777201fa0281319a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020138020b04]⟩,⟨2,0x13e867f016715edb6f7a,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x139020133020a020706]⟩,⟨2,0x45ceceed9fa0a839bb6,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,0x28423f30a906dbd1cf8,0x2111011000011,[.raw 2 0x3575ff5 8 0x138020b04012c02]⟩,⟨2,0x13fda6e9261f13a7478,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202012f020b04]⟩,⟨2,0x88112ae6ba7701ab364,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102052d0a240a23041f041b020d0f0d]⟩,⟨2,0xf95ea718379421c580,0x1001210111000,[.raw 2 0x1f7757f 31 0x12e02643832367d34643301af2d062b012a01fa2301821f321d0a1c02c517]⟩,⟨2,0x584e002b0483599ae2c,0x1000210101110,[.raw 2 0x1ff7757 32 0x37380a37553301962e062b0196245a231a1f081e0c190816041001b419013402]⟩,⟨2,0x953dbd87b6c13562668,0x110201000111,[.raw 2 0x35fdfd5 31 0x643832367d34643301af2d062b012a01fa2301821f321d0a1c02c517012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t498.length) := [(0xe01bf15cd388240daf0,0,16),(0x49d22344bc7c5b0672d8,0,29),(0xf2e8628ff585404e640,3,13),(0x2471d90c44a3bda58f40,3,18),(0xb9066e059ffddfcec38,3,23),(0x675178f714544ef5d2c,3,38),(0x217f9202fc7456fbfca,3,39),(0x6fba163e29a23fa4518,3,41),(0x67bf40ff6c0f324eda3a,3,55),(0x1fb6a27db684c0808d0,7,43),(0x157185f34c4ee4c04016,11,50),(0x3b9ff8dc4d8c27f2916,11,51),(0x3a85bf434481bbb6e10,14,35),(0x3b98c37db19bed4179f4,15,34),(0x8d3612bc1a155222d08,18,35),(0x31bfe628ee08e2b58f4,19,35),(0x211b95dbc1db22f89cc,22,31),(0x14075c397153e6bf7dfc,22,34),(0x32b8296c1b8bbb2bf880,22,35),(0x9f084907a6a19bdfab2,23,47),(0x4e580c2fa98284f83260,24,34),(0x11b5034d8e16c077771c,24,46),(0x10c6cca5d780ef636014,24,47),(0x611935301b49b316826,24,49),(0x39127830e09b8ed6750,24,51),(0x3483e7bef1b6fe6cadd0,25,35),(0x1502961ee90cc16450f4,25,47),(0x410c898fcb6027f8e30,26,31),(0x3996f5d0d4f7433d4b94,26,34),(0x258eba7ba61493fb6f98,26,51),(0xa702a888765b036cbba,26,53),(0x3fba1f8b326d2d2c1cbe,26,56),(0x801810352320eec6d94,27,34),(0xfaa0e301b27d14c734,27,43),(0x1aafe76a79bac6c1b1c,28,35),(0x4e287c83e6ec216f9724,29,35),(0x909fb0907bb68b9cca,29,43),(0x8f6e0b1cb057215070,30,43),(0x192998f3f3a07ff476c,31,31),(0x6048d1f3b955e9af124,31,32),(0x5f1e26234549ae49fd0,31,33),(0x608c45fb92020c8b92f4,31,34),(0x1eb4b97592b826608312,31,40),(0x179e9c2c39eb5e7be3e,31,43),(0x21556fa8a5e7682f06a,31,45),(0x615ccec45d0e40441018,32,34),(0x18a2146cc913d5badd6a,32,53),(0x6f64a9d23949080ae1c,33,34),(0x4cb8ab337933c3be632,34,43),(0x40fbec6a526d20f90470,34,45),(0x4171e4183a8f1fe9a460,34,50),(0x75de9dfe506795b64bec,34,51),(0x82536347a18588dceb8e,34,52),(0x40dd4a5d4158946df64,35,41),(0x222648323a20f4d5462,35,42),(0x91024bbd9ad113766d28,35,53),(0x6599bcd9b2a4c94c9094,35,54),(0x90ce4c644edb66e27b88,36,36),(0x665b6aa3729412d0e236,36,40),(0x1f907510b6640013006,38,50),(0x820b65f89dd08ee81,38,53),(0x5e834816833de3cea6,39,50),(0xd2e9bb78b01c4cd5e3,40,56),(0x1516049e404ea2b01a,43,43),(0x52ed2120801f49dc0a9,43,47),(0x92e28a44cec4df0098a,43,51),(0x7ee50974901242927f9,43,56),(0xfd9bf2c2f18e39f8094,44,49),(0x407564ee29dde2158536,45,47),(0x3281b2d0cef9974124c6,47,47),(0x7ae4fc693b78008192bd,47,52),(0x51416ab594041f74936,47,57),(0x3385d839a64d14dda48c,49,51),(0xfa3d7317e87131482b2,50,51),(0x4aafb5afd887261192d,50,52),(0xbd127c8136000cd657d,51,51),(0x24cb5fb9b2d9e8c9c46b,51,52),(0xc25cf15a480b966fc20,51,53),(0x383b81d65b0e24eb4be7,52,54),(0x94c33680d7b50eefc68,52,56),(0x1026cdecb029b15b5c71,53,53),(0xf25976f215e6ed019a1,53,57),(0x167dc40967a8764f126b,57,57)]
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
theorem conclusion : AffineWireTree.Solves t498 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N498

namespace W113Vega13.C04.N499
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t499
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t499.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xdb14fa60203e744d48c7de0,0x2000100111100,[.raw 2 0x3fdf55f 21 0x12c020a390a380a3605350533021b0219060d1e11]⟩,⟨2,0x10ad47c9783251e59ceba80,0x2100100111100,[.raw 2 0x37df55f 8 0x12c020b04013802]⟩,⟨2,0x108ed9383c2829358325110,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04012f02]⟩,⟨2,0x5067a4c2732fba882781ca0,0x1001001210011,[.raw 2 0x1f7ddf5 32 0x5f3605315f2c042b02210220261c50190216021502130212020d01cd1b013902]⟩,⟨2,0x6a91c6cb872dd3990062650,0x1001010201110,[.raw 2 0x1f77f57 31 0x323932384b353231192e062b01270196231e180a1601af1501340224022306]⟩,⟨2,0x43ee2c83af2578ad63f470,0x110201000111,[.raw 2 0x35fdfd5 33 0x19394b3864367d344b3301c82d062b012a192801fa23018c1f321d02de19012e02]⟩,⟨2,0x1cd41bfd07b13fe86595920,0x110211000111,[.raw 2 0x35f5fd5 21 0x19391934192d012b012a1e1f0a190a0d4b11013102]⟩,⟨2,0x127cd33586363ea2c551a40,0x1110210000111,[.raw 2 0x15f7fd5 33 0x7d3901963302ac32019630062b012904a62402ac22461f0a0f6e0d03c217012f02]⟩,⟨2,0x52eacff2fe0811c3878940,0x1000210101110,[.raw 2 0x1ff7757 29 0x37391938193705352d3332312d2e042b3c24101f1c1908107819013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t499.length) := [(0xe352f37c20966dee3d85484,0,18),(0x5fb2c9f0da0dfd9f1479ffc,0,19),(0x28536658913c76d5791a720,0,33),(0x1a382c17dc0f8cdd7f8aaaa,0,41),(0x2d105c6fd2cb2d5b33f3a80,13,13),(0x4307b9353965919820a2e0,13,25),(0x16767088c82ff23ee0ab42a0,13,35),(0x6272d3980eca96a9969cea0,13,49),(0xd092e284232e65e32cfe420,13,53),(0x1cf0c2f8a2128c7ac39f90,13,56),(0xd62a78b5fe0d8348e5d1e60,14,35),(0xf4b4ae0c0056c08e822cb0,14,53),(0x2b728ed5f6e65a606407f90,14,56),(0xfcd339c6dd620dbed6d5d0,16,45),(0x44649cea062f1ee29afc980,16,50),(0x2745144110fb6ab5fa00530,18,51),(0xb05ada0698957c92c700f0,21,53),(0xbe4c2ec51c930288600c00,22,55),(0xcaa7d56a15b201689f6a120,24,34),(0x29d0ee4a1d81bebabd0713a0,24,36),(0x5d6bd4b1a152428fc077df0,24,49),(0xb706dd5317c3e2944441390,24,57),(0x1c3a95e094e66c00a1f914,25,43),(0x8787adedfea2e68867382c0,25,47),(0x1a9e7ace90c0e7b492ae650,25,48),(0x7e909f74aa8ac84cdc7cc00,25,49),(0x119d6b74e1e43e83e878000,25,52),(0xa88ce658e2a6f1e9336fce0,25,55),(0x6e1958e6960af9a868d260,25,56),(0x145f5413410f2a4d123719a0,26,34),(0x5fcf9cecbdfd7c3d93369e0,26,35),(0x26c8b1bfde3208a60f8b75c0,26,36),(0x109dd7098256b1173622950,26,49),(0xb6b00ac19d7834d95de2d10,26,53),(0x697b71061393373acaa2e10,26,54),(0x10edbfe2bc9840a9f8125880,26,56),(0x260f74ca51d2f569743c16,27,43),(0x53f2c1c9d5b1ee9b24f90d0,29,45),(0x2e702c86e846e50ed5d4a40,30,52),(0x3529b216775f999ceb3e920,31,32),(0xb67f53fa3943698b7a350,31,40),(0x649e9c3a8ea7f1379f064e0,31,45),(0xf0d04c82578bdacbb5b070,31,52),(0x78233dad45fc57be82d5c80,31,55),(0x6f2f9ef1293cc7851f14180,32,36),(0x55e5a2772226f27805d7290,32,49),(0x29373356fb2bcdcd1366bb0,32,51),(0x21adcd4ab89e398d906d0c0,32,53),(0x6cc9689961c8e9a0fd083a0,32,56),(0x5278b42b6504f95c19767e0,33,36),(0x816a262739fda854aae6100,33,51),(0x2857439e52bfa34d516bfc0,34,38),(0xad6d9cd0177387cd80b2a,34,43),(0xaf7d21ebe1e2b2acedd4c0,35,38),(0x1c5614dd09f7674cc2fa650,35,42),(0x88746b66a1e7c71728a7080,36,40),(0xc5253754dcd0ec08346dea0,36,52),(0x10c8ce7befda15fdbb9f850,38,49),(0x69a038501f630885979c38,38,53),(0x921cb63d1f5de764dc1908,38,56),(0xcd7ed3c0ded966e9fd9c30,38,57),(0x18fb9df8e1009870225d18,39,45),(0x62abf28955aea37779ce68,40,40),(0xdd5c52e44985eab0078f0,41,43),(0x6c5856e48aa7f1679b64b0,41,52),(0xf1dafb8e5552c3d30c664,42,43),(0x1f4ce4bdbbc55c76b5ad4b,43,43),(0x217a25b0bd3184b26761c93,43,46),(0xc851514ac68e46785bb458,43,47),(0x1731591b6f785ab0056a437,43,51),(0x1ba14cd8eda346ec46d0da3,43,53),(0x1ff11b35366b9bd4a3ee6da,43,56),(0x44025b6be3c996e3c49890,43,57),(0xb671ab97800891bd42a89c8,45,49),(0x15480cae616436741cd9a68,45,54),(0x147e88bd702d23a33aff44f8,47,47),(0x12d9aed9d81ae2988b95c950,47,48),(0x38f926a7a18a3f42ed93238,48,49),(0xc8e8db092c074deeab7a358,48,56),(0xfd0852dd175fe7a8c5472e0,51,51),(0x3c6527984a5f00a77625e58,54,55),(0x2deed98577912cad30ef090,55,55),(0xa0d481c8c7711998ddb288,55,56)]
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
theorem conclusion : AffineWireTree.Solves t499 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N499

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve499 : AffineWireTree.Solves t499 goal := N499.conclusion
theorem solve498 : AffineWireTree.Solves t498 goal := N498.conclusion
theorem solve497 : AffineWireTree.Solves t497 goal := AffineWireTree.combine t497 l497 goal solve498 solve499
theorem solve496 : AffineWireTree.Solves t496 goal := N496.conclusion
theorem solve495 : AffineWireTree.Solves t495 goal := N495.conclusion
theorem solve494 : AffineWireTree.Solves t494 goal := AffineWireTree.combine t494 l494 goal solve495 solve496
theorem solve493 : AffineWireTree.Solves t493 goal := AffineWireTree.combine t493 l493 goal solve494 solve497
theorem solve492 : AffineWireTree.Solves t492 goal := N492.conclusion
theorem solve491 : AffineWireTree.Solves t491 goal := N491.conclusion
theorem solve490 : AffineWireTree.Solves t490 goal := N490.conclusion
theorem solve489 : AffineWireTree.Solves t489 goal := AffineWireTree.combine t489 l489 goal solve490 solve491
theorem solve488 : AffineWireTree.Solves t488 goal := AffineWireTree.combine t488 l488 goal solve489 solve492
theorem solve487 : AffineWireTree.Solves t487 goal := AffineWireTree.combine t487 l487 goal solve488 solve493
theorem solve486 : AffineWireTree.Solves t486 goal := N486.conclusion
theorem solve485 : AffineWireTree.Solves t485 goal := N485.conclusion
theorem solve484 : AffineWireTree.Solves t484 goal := AffineWireTree.combine t484 l484 goal solve485 solve486
theorem solve483 : AffineWireTree.Solves t483 goal := AffineWireTree.combine t483 l483 goal solve484 solve487
theorem solve482 : AffineWireTree.Solves t482 goal := N482.conclusion
theorem solve481 : AffineWireTree.Solves t481 goal := N481.conclusion
theorem solve480 : AffineWireTree.Solves t480 goal := N480.conclusion
theorem solve479 : AffineWireTree.Solves t479 goal := N479.conclusion
theorem solve478 : AffineWireTree.Solves t478 goal := AffineWireTree.combine t478 l478 goal solve479 solve480
theorem solve477 : AffineWireTree.Solves t477 goal := N477.conclusion
theorem solve476 : AffineWireTree.Solves t476 goal := N476.conclusion
theorem solve475 : AffineWireTree.Solves t475 goal := AffineWireTree.combine t475 l475 goal solve476 solve477
theorem solve474 : AffineWireTree.Solves t474 goal := AffineWireTree.combine t474 l474 goal solve475 solve478
theorem solve473 : AffineWireTree.Solves t473 goal := N473.conclusion
theorem solve472 : AffineWireTree.Solves t472 goal := AffineWireTree.combine t472 l472 goal solve473 solve474
theorem solve471 : AffineWireTree.Solves t471 goal := N471.conclusion
theorem solve470 : AffineWireTree.Solves t470 goal := N470.conclusion
theorem solve469 : AffineWireTree.Solves t469 goal := AffineWireTree.combine t469 l469 goal solve470 solve471
theorem solve468 : AffineWireTree.Solves t468 goal := AffineWireTree.combine t468 l468 goal solve469 solve472
theorem solve467 : AffineWireTree.Solves t467 goal := AffineWireTree.combine t467 l467 goal solve468 solve481
theorem solve466 : AffineWireTree.Solves t466 goal := AffineWireTree.combine t466 l466 goal solve467 solve482
theorem solve465 : AffineWireTree.Solves t465 goal := AffineWireTree.combine t465 l465 goal solve466 solve483
theorem solve464 : AffineWireTree.Solves t464 goal := N464.conclusion
theorem solve463 : AffineWireTree.Solves t463 goal := N463.conclusion
theorem solve462 : AffineWireTree.Solves t462 goal := AffineWireTree.combine t462 l462 goal solve463 solve464
theorem solve461 : AffineWireTree.Solves t461 goal := N461.conclusion
theorem solve460 : AffineWireTree.Solves t460 goal := N460.conclusion
theorem solve459 : AffineWireTree.Solves t459 goal := AffineWireTree.combine t459 l459 goal solve460 solve461
theorem solve458 : AffineWireTree.Solves t458 goal := N458.conclusion
theorem solve457 : AffineWireTree.Solves t457 goal := N457.conclusion
theorem solve456 : AffineWireTree.Solves t456 goal := AffineWireTree.combine t456 l456 goal solve457 solve458
theorem solve455 : AffineWireTree.Solves t455 goal := AffineWireTree.combine t455 l455 goal solve456 solve459
theorem solve454 : AffineWireTree.Solves t454 goal := AffineWireTree.combine t454 l454 goal solve455 solve462
theorem solve453 : AffineWireTree.Solves t453 goal := N453.conclusion
theorem solve452 : AffineWireTree.Solves t452 goal := N452.conclusion
theorem solve451 : AffineWireTree.Solves t451 goal := AffineWireTree.combine t451 l451 goal solve452 solve453
theorem solve450 : AffineWireTree.Solves t450 goal := N450.conclusion
theorem solve449 : AffineWireTree.Solves t449 goal := N449.conclusion
theorem solve448 : AffineWireTree.Solves t448 goal := AffineWireTree.combine t448 l448 goal solve449 solve450
theorem solve447 : AffineWireTree.Solves t447 goal := AffineWireTree.combine t447 l447 goal solve448 solve451
theorem solve446 : AffineWireTree.Solves t446 goal := AffineWireTree.combine t446 l446 goal solve447 solve454
theorem solve445 : AffineWireTree.Solves t445 goal := AffineWireTree.combine t445 l445 goal solve446 solve465
theorem solve444 : AffineWireTree.Solves t444 goal := N444.conclusion
theorem solve443 : AffineWireTree.Solves t443 goal := N443.conclusion
theorem solve442 : AffineWireTree.Solves t442 goal := AffineWireTree.combine t442 l442 goal solve443 solve444
theorem solve441 : AffineWireTree.Solves t441 goal := N441.conclusion
theorem solve440 : AffineWireTree.Solves t440 goal := N440.conclusion
theorem solve439 : AffineWireTree.Solves t439 goal := AffineWireTree.combine t439 l439 goal solve440 solve441
theorem solve438 : AffineWireTree.Solves t438 goal := AffineWireTree.combine t438 l438 goal solve439 solve442
theorem solve437 : AffineWireTree.Solves t437 goal := N437.conclusion
theorem solve436 : AffineWireTree.Solves t436 goal := AffineWireTree.combine t436 l436 goal solve437 solve438
theorem solve435 : AffineWireTree.Solves t435 goal := N435.conclusion
theorem solve434 : AffineWireTree.Solves t434 goal := N434.conclusion
theorem solve433 : AffineWireTree.Solves t433 goal := AffineWireTree.combine t433 l433 goal solve434 solve435
theorem solve432 : AffineWireTree.Solves t432 goal := N432.conclusion
theorem solve431 : AffineWireTree.Solves t431 goal := AffineWireTree.combine t431 l431 goal solve432 solve433
theorem solve430 : AffineWireTree.Solves t430 goal := AffineWireTree.combine t430 l430 goal solve431 solve436
theorem solve429 : AffineWireTree.Solves t429 goal := N429.conclusion
theorem solve428 : AffineWireTree.Solves t428 goal := AffineWireTree.combine t428 l428 goal solve429 solve430
theorem solve427 : AffineWireTree.Solves t427 goal := N427.conclusion
theorem solve426 : AffineWireTree.Solves t426 goal := AffineWireTree.combine t426 l426 goal solve427 solve428
theorem solve425 : AffineWireTree.Solves t425 goal := N425.conclusion
theorem solve424 : AffineWireTree.Solves t424 goal := N424.conclusion
theorem solve423 : AffineWireTree.Solves t423 goal := AffineWireTree.combine t423 l423 goal solve424 solve425
theorem solve422 : AffineWireTree.Solves t422 goal := N422.conclusion
theorem solve421 : AffineWireTree.Solves t421 goal := N421.conclusion
theorem solve420 : AffineWireTree.Solves t420 goal := AffineWireTree.combine t420 l420 goal solve421 solve422
theorem solve419 : AffineWireTree.Solves t419 goal := N419.conclusion
theorem solve418 : AffineWireTree.Solves t418 goal := N418.conclusion
theorem solve417 : AffineWireTree.Solves t417 goal := N417.conclusion
theorem solve416 : AffineWireTree.Solves t416 goal := N416.conclusion
theorem solve415 : AffineWireTree.Solves t415 goal := AffineWireTree.combine t415 l415 goal solve416 solve417
theorem solve414 : AffineWireTree.Solves t414 goal := N414.conclusion
theorem solve413 : AffineWireTree.Solves t413 goal := AffineWireTree.combine t413 l413 goal solve414 solve415
theorem solve412 : AffineWireTree.Solves t412 goal := AffineWireTree.combine t412 l412 goal solve413 solve418
theorem solve411 : AffineWireTree.Solves t411 goal := N411.conclusion
theorem solve410 : AffineWireTree.Solves t410 goal := AffineWireTree.combine t410 l410 goal solve411 solve412
theorem solve409 : AffineWireTree.Solves t409 goal := AffineWireTree.combine t409 l409 goal solve410 solve419
theorem solve408 : AffineWireTree.Solves t408 goal := N408.conclusion
theorem solve407 : AffineWireTree.Solves t407 goal := AffineWireTree.combine t407 l407 goal solve408 solve409
theorem solve406 : AffineWireTree.Solves t406 goal := N406.conclusion
theorem solve405 : AffineWireTree.Solves t405 goal := N405.conclusion
theorem solve404 : AffineWireTree.Solves t404 goal := AffineWireTree.combine t404 l404 goal solve405 solve406
theorem solve403 : AffineWireTree.Solves t403 goal := AffineWireTree.combine t403 l403 goal solve404 solve407
theorem solve402 : AffineWireTree.Solves t402 goal := AffineWireTree.combine t402 l402 goal solve403 solve420
theorem solve401 : AffineWireTree.Solves t401 goal := AffineWireTree.combine t401 l401 goal solve402 solve423
theorem solve400 : AffineWireTree.Solves t400 goal := AffineWireTree.combine t400 l400 goal solve401 solve426
theorem solve399 : AffineWireTree.Solves t399 goal := AffineWireTree.combine t399 l399 goal solve400 solve445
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
    have v2 : Valid t2 x := by
      refine push_valid 38 t1 ⟨l1, false⟩ x v1 ?_
      change 0 ≤ evalLinear l1 x
      rw [e1]
      exact hpos 4404 (by decide)
    have e2 : evalLinear l2 x = signedMass w 5048 := eval_mask w 5048 l2 (by decide +kernel)
    have v3 : Valid t3 x := by
      refine push_valid 38 t2 ⟨l2, false⟩ x v2 ?_
      change 0 ≤ evalLinear l2 x
      rw [e2]
      exact hpos 5048 (by decide)
    have e3 : evalLinear l3 x = signedMass w 7303 := eval_mask w 7303 l3 (by decide +kernel)
    have v299 : Valid t299 x := by
      refine push_valid 38 t3 ⟨negLinear l3, true⟩ x v3 ?_
      change 0 < evalLinear (negLinear l3) x
      rw [evalLinear_neg, e3]
      exact neg_pos.mpr (hneg 7303 (by decide))
    have e299 : evalLinear l299 x = signedMass w 1198 := eval_mask w 1198 l299 (by decide +kernel)
    have v397 : Valid t397 x := by
      refine push_valid 38 t299 ⟨negLinear l299, true⟩ x v299 ?_
      change 0 < evalLinear (negLinear l299) x
      rw [evalLinear_neg, e299]
      exact neg_pos.mpr (hneg 1198 (by decide))
    have e397 : evalLinear l397 x = signedMass w 4920 := eval_mask w 4920 l397 (by decide +kernel)
    have v398 : Valid t398 x := by
      refine push_valid 38 t397 ⟨l397, false⟩ x v397 ?_
      change 0 ≤ evalLinear l397 x
      rw [e397]
      exact hpos 4920 (by decide)
    have e398 : evalLinear l398 x = signedMass w 5767 := eval_mask w 5767 l398 (by decide +kernel)
    have v399 : Valid t399 x := by
      refine push_valid 38 t398 ⟨l398, false⟩ x v398 ?_
      change 0 ≤ evalLinear l398 x
      rw [e398]
      exact hpos 5767 (by decide)
    exact solve399 x (fun j => hw.nonneg _) (weights_mass w hw) v399
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
