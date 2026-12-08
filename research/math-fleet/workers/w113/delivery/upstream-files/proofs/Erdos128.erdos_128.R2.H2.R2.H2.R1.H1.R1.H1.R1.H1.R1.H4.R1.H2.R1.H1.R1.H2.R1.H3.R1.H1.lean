import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
def t3091 := AffineClosure.positive t3090 l3090
def l3091 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t3092 := AffineClosure.positive t3091 l3091
def l3092 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t3744 := AffineClosure.negative t3092 l3092
def l3744 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t3768 := AffineClosure.negative t3744 l3744
def l3768 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3804 := AffineClosure.negative t3768 l3768
def l3804 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t3805 := AffineClosure.positive t3804 l3804
def l3805 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3806 := AffineClosure.positive t3805 l3805
def l3806 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3807 := AffineClosure.positive t3806 l3806
def l3807 : Linear 13 := ![-1,1,-1,1,-1,-1,1,-1,1,-1,1,1,1]
def t3808 := AffineClosure.positive t3807 l3807
def l3808 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3809 := AffineClosure.positive t3808 l3808
def t3810 := AffineClosure.negative t3808 l3808
def t3811 := AffineClosure.negative t3807 l3807
def l3811 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3812 := AffineClosure.positive t3811 l3811
def t3813 := AffineClosure.negative t3811 l3811
def t3814 := AffineClosure.negative t3806 l3806
def l3814 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3815 := AffineClosure.positive t3814 l3814
def t3816 := AffineClosure.negative t3814 l3814
def t3817 := AffineClosure.negative t3805 l3805
def l3817 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1,1]
def t3818 := AffineClosure.positive t3817 l3817
def l3818 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3819 := AffineClosure.positive t3818 l3818
def l3819 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t3820 := AffineClosure.positive t3819 l3819
def l3820 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t3821 := AffineClosure.positive t3820 l3820
def l3821 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3822 := AffineClosure.positive t3821 l3821
def l3822 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3823 := AffineClosure.positive t3822 l3822
def t3824 := AffineClosure.negative t3822 l3822
def l3824 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t3825 := AffineClosure.positive t3824 l3824
def t3826 := AffineClosure.negative t3824 l3824
def l3826 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3827 := AffineClosure.positive t3826 l3826
def l3827 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3828 := AffineClosure.positive t3827 l3827
def l3828 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,1,1,1,-1]
def t3829 := AffineClosure.positive t3828 l3828
def t3830 := AffineClosure.negative t3828 l3828
def t3831 := AffineClosure.negative t3827 l3827
def t3832 := AffineClosure.negative t3826 l3826
def t3833 := AffineClosure.negative t3821 l3821
def t3834 := AffineClosure.negative t3820 l3820
def t3835 := AffineClosure.negative t3819 l3819
def t3836 := AffineClosure.negative t3818 l3818
def l3836 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3837 := AffineClosure.positive t3836 l3836
def l3837 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3838 := AffineClosure.positive t3837 l3837
def l3838 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3839 := AffineClosure.positive t3838 l3838
def t3840 := AffineClosure.negative t3838 l3838
def t3841 := AffineClosure.negative t3837 l3837
def t3842 := AffineClosure.negative t3836 l3836
def t3843 := AffineClosure.negative t3817 l3817
def l3843 : Linear 13 := ![-1,-1,-1,1,-1,1,-1,1,1,1,-1,-1,1]
def t3844 := AffineClosure.positive t3843 l3843
def l3844 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t3845 := AffineClosure.positive t3844 l3844
def l3845 : Linear 13 := ![1,1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t3846 := AffineClosure.positive t3845 l3845
def t3847 := AffineClosure.negative t3845 l3845
def l3847 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3848 := AffineClosure.positive t3847 l3847
def t3849 := AffineClosure.negative t3847 l3847
def t3850 := AffineClosure.negative t3844 l3844
def t3851 := AffineClosure.negative t3843 l3843
def l3851 : Linear 13 := ![1,-1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3852 := AffineClosure.positive t3851 l3851
def l3852 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3853 := AffineClosure.positive t3852 l3852
def l3853 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t3854 := AffineClosure.positive t3853 l3853
def l3854 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3855 := AffineClosure.positive t3854 l3854
def t3856 := AffineClosure.negative t3854 l3854
def t3857 := AffineClosure.negative t3853 l3853
def t3858 := AffineClosure.negative t3852 l3852
def l3858 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3859 := AffineClosure.positive t3858 l3858
def t3860 := AffineClosure.negative t3858 l3858
def t3861 := AffineClosure.negative t3851 l3851
def l3861 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3862 := AffineClosure.positive t3861 l3861
def l3862 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3863 := AffineClosure.positive t3862 l3862
def l3863 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t3864 := AffineClosure.positive t3863 l3863
def t3865 := AffineClosure.negative t3863 l3863
def l3865 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3866 := AffineClosure.positive t3865 l3865
def l3866 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t3867 := AffineClosure.positive t3866 l3866
def l3867 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t3868 := AffineClosure.positive t3867 l3867
def l3868 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3869 := AffineClosure.positive t3868 l3868
def t3870 := AffineClosure.negative t3868 l3868
def t3871 := AffineClosure.negative t3867 l3867
def t3872 := AffineClosure.negative t3866 l3866
def l3872 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3873 := AffineClosure.positive t3872 l3872
def t3874 := AffineClosure.negative t3872 l3872
def t3875 := AffineClosure.negative t3865 l3865
def l3875 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t3876 := AffineClosure.positive t3875 l3875
def t3877 := AffineClosure.negative t3875 l3875
def l3877 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3878 := AffineClosure.positive t3877 l3877
def t3879 := AffineClosure.negative t3877 l3877
def t3880 := AffineClosure.negative t3862 l3862
def l3880 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3881 := AffineClosure.positive t3880 l3880
def t3882 := AffineClosure.negative t3880 l3880
def t3883 := AffineClosure.negative t3861 l3861
def l3883 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t3884 := AffineClosure.positive t3883 l3883
def t3885 := AffineClosure.negative t3883 l3883
end W113Vega13.C00

namespace W113Vega13.C00.N3809
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3809.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x52af4,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340132012c06]⟩,⟨2,70049,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340132012b06012c02]⟩,⟨2,0x444a6,0x110101012001,[.raw 2 0x35dddfd 6 0x13702012f02]⟩,⟨2,0x20111,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013702]⟩,⟨2,81157,0x1021010100110,[.raw 2 0x1f777d7 6 0x13102013702]⟩,⟨2,23711,0x210101011100,[.raw 2 0x3dddd5f 12 0x13502013401320130022208]⟩,⟨2,75343,0x2010110101100,[.raw 2 0x3dd775f 6 0x13202013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3809.length) := [(16480,0,0),(31291,0,1),(32101,0,2),(31716,0,3),(32143,0,4),(32748,0,5),(31729,0,6),(31912,0,7),(31130,0,8),(31434,0,9),(31613,0,10),(31707,0,11),(31658,0,12),(0x86243,0,13),(0x35158,0,53),(16465,1,1),(31068,1,2),(32377,1,3),(32260,1,4),(31303,1,5),(31092,1,6),(32003,1,7),(31734,1,8),(31530,1,9),(31738,1,10),(31852,1,11),(31971,1,12),(16798,2,2),(31578,2,3),(30838,2,4),(32301,2,5),(31599,2,6),(31819,2,7),(31396,2,8),(32341,2,9),(32459,2,10),(32069,2,11),(31567,2,12),(16143,3,3),(31973,3,4),(31611,3,5),(31090,3,6),(32068,3,7),(31631,3,8),(31771,3,9),(32032,3,10),(31714,3,11),(31780,3,12),(16300,4,4),(32038,4,5),(31926,4,6),(31831,4,7),(31764,4,8),(31314,4,9),(31217,4,10),(31617,4,11),(32033,4,12),(16405,5,5),(32088,5,6),(31719,5,7),(31216,5,8),(31344,5,9),(31332,5,10),(31822,5,11),(31943,5,12),(16817,6,6),(31351,6,7),(32765,6,8),(32026,6,9),(31246,6,10),(32006,6,11),(32141,6,12),(0x43ad6,6,29),(16007,7,7),(31695,7,8),(31849,7,9),(32146,7,10),(31726,7,11),(31636,7,12),(16441,8,8),(32323,8,9),(31873,8,10),(31921,8,11),(32017,8,12),(16203,9,9),(32493,9,10),(31969,9,11),(31651,9,12),(16452,10,10),(31872,10,11),(31482,10,12),(15997,11,11),(31916,11,12),(15990,12,12),(8009,13,23),(79618,13,24),(0x29512,13,36),(0x2f318,13,45),(0x2f739,13,46),(0x22622,13,47),(0x4e5fc,13,48),(95029,13,54),(0x58181,14,48),(13304,18,36),(53280,18,43),(0x59000,18,53),(0x458b6,21,36),(0x4a7a9,21,43),(0x95211,21,50),(2378,22,38),(0x5fbdf,22,43),(3695,23,38),(0x4b55c,23,43),(0x2cd1f,23,53),(0x421a6,24,24),(0x3b13b,24,25),(0x22bb0,24,29),(0x1517e0,24,34),(19968,24,41),(0x94089,24,43),(0x2851a,24,47),(0x12ab2b,24,48),(0x59778,24,49),(0xcc795,24,51),(0x12776d,24,54),(0x11c340,25,36),(24659,25,40),(53024,25,43),(0x194d6,25,46),(0x483ef,25,48),(0x2e3e2,25,55),(80797,28,36),(29927,29,45),(0x2bbb9,29,47),(0x7c542,29,48),(2848,29,53),(0xf48fd,32,36),(1065,32,43),(0x1120df,34,45),(0x3dc48,35,36),(0x209813,36,45),(0xa7b1b,36,48),(0xed6c6,36,52),(0xc9adb,36,53),(0xc358b,36,54),(0x231f1,36,55),(0x1a373a,43,43),(0x70806,43,45),(0xf361a,45,49),(0x1f96d6,46,48),(0x31688c,46,50),(0x4732b,46,51),(0x8e6f2,46,52),(0xb9f22,46,54),(0x844d3,46,55),(0x13c708,47,49),(0xbacb5,48,48),(0x1b8ece,48,51),(0x19ec34,48,53),(0x14a84c,48,54),(0xfb7e4,49,54),(0x3f1cf,50,50),(0xf7f5e,50,53),(0x103930,51,52),(0xdcb00,51,54),(0xfb7d7,52,52),(0x92000,53,54),(0xfd1b4,53,55),(0x572ec,54,54),(0x33d00,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(667,![13,-40,27,-24,-12,22,39,-11,8,8,-6,6,1]),(393,![12,-10,17,12,8,-38,15,22,-15,-14,2,3,40]),(742,![40,0,-6,2,23,37,-12,1,-36,-31,-26,-7,3]),(25,![40,-40,-37,7,22,-10,2,29,15,17,39,-31,-28]),(1,![12,-5,40,5,-24,3,-33,8,-23,9,27,1,-14])]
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
theorem conclusion : AffineWireTree.Solves t3809 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3809

namespace W113Vega13.C00.N3810
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3810
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3810.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x28d9c0636ea0c49445e64,0x110101011200,[.raw 2 0x35ddd7f 8 0x135020137020004]⟩,⟨2,0x1b112065818582839cbe4,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1370205360a2e052c142414230220041c021902171413]⟩,⟨2,0x5c1d79f60273712118e6,0x1001010100210,[.raw 2 0x1f777f7 8 0x13702012e020604]⟩,⟨2,0x1125d332a9cea9ae9493c,0x1001010100120,[.raw 2 0x1f777df 23 0x137020536053305300a2e0a240220041d041914030f13]⟩,⟨2,0x2d6d0a099b72cdbb98a68,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340132012c06]⟩,⟨2,0xbfb0a0552c02024eea3a,0x110101011021,[.raw 2 0x35ddd7d 23 0x536053305300a2e0a240220041d041914030f13013702]⟩,⟨2,0x19c8cf2b8e3e15b10b84,0x110101011201,[.raw 2 0x35ddd7d 8 0x12e020604013702]⟩,⟨2,0x3af5660d716eec0a4dba,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013202]⟩,⟨2,0x60331463a14b6847f9c2,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x134020132012c012b06]⟩,⟨2,0xb24e6fd176129b2a45ca,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1340132012c06012b02]⟩,⟨2,0x565bceaaef6375466f9c,0x101001210011,[.raw 2 0x377ddf5 25 0x5340a30052d142b1e23081d06190216021502121e15013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3810.length) := [(0x63b9bddd5f5c20b80a6c,9,29),(0x9be4d51f6ba25f13d034,13,23),(0x55c762412f64c639d5e4,13,24),(0xd95242a6c3c213e3df74,13,25),(0x450e9f068badb0d222a1e,13,46),(0x9381c3a0a07fde2d5f1f4,13,48),(0xa966bc4a23633376a4aa,13,53),(0x9a7b87162e5ae9a70f4d8,13,54),(0x282feaff7828f68751d4,14,14),(0x850fcd27fa8c5c3c9d658,14,36),(0x1c16ed839b256b9ca0f0c,14,46),(0xe52eae342c5925dd65d4,14,54),(0xb8b41f71e1ab753969c,15,46),(0x2880637f29a27dbd41856,16,46),(0x30e8d41c87465ba72d188,17,36),(0x384c69da17ba71830d0ae,18,55),(0x39b2023d0bfe02738992c,20,48),(0x2579d0653e1241c24362e,20,54),(0xb6872b36744afe1a60,21,40),(0xf3e5cfbd4bd7c527dd0,21,42),(0x20afb96611404259ba004,21,50),(0x73ef9bc38e11fd106728,22,22),(0xac19b2d7ab7b9afef8c8,22,29),(0x11ee6dae94736d73e7c48,22,34),(0x1f250a32b959715df7aa,22,40),(0x26a8add34e10f1f47cf70,22,46),(0xdad96d47c4871cc3f24a,22,50),(0x258fa4cf5d32399cd456a,22,54),(0x53393b9baf9c859b0895a,22,55),(0x27817c01345dae99eeb9c,23,29),(0x39ffc54a0b8ffd0450a,23,38),(0x4d6ee2da0724738a6788,23,40),(0x516dd2d594383265a0b56,23,43),(0x47c0d7cca30e3eb115bc8,23,46),(0x33809ccf7b2582923c30e,23,55),(0x1795cf4cb4485011a6d70,24,24),(0x2a391bfca5fe5029b5704,24,25),(0xf6f88bfb7c90b1b69320,24,26),(0x2dfc46153f6048220fb4c,24,29),(0x52a596c9d347beb09ed44,24,36),(0x2720a84ec645b798b292,24,40),(0xe6a4ab32613e4ca9f94,24,41),(0x4215ff3e31f7211279cec,24,48),(0xbe5fbdfeb469025b7e67a,24,51),(0x839547f654fcd3063f9ee,24,54),(0x14bb46dfb0c696fbc13cc,25,25),(0x309555af285adffea0d8,25,40),(0x17e4c58ea861042359476,25,48),(0x71a38f229649a349d911e,25,53),(0x6601a8d24bbaeef5300c0,26,46),(0x2992aac519db8f0a4d944,26,48),(0x170e5a8533c36656aee9e,26,54),(0xaa6572c68504eebc345c,27,48),(0x12e94ee59a71f4962284,28,29),(0x1ebf4b84a46190b051dc,29,29),(0x4adf088213a893b5a64,29,40),(0xdef02b493ca92e9c09ac,29,48),(0x3a9ed696b501cfd712198,29,53),(0x276e2fbeebd011c000598,29,54),(0x2883d6b9787c99a9bab20,31,36),(0x17e4c58ea861042359476,31,46),(0xe334b01563f989f651fc,31,55),(0x17504b1cdd17c7a406fc4,32,32),(0x66b5b303847110da9492c,32,36),(0x5d5113066ccf2ecf5ee64,33,36),(0x4a45fd8b8d4be63eb01c8,33,48),(0x46184cc61a5200f6f7786,33,54),(0x34b875656195b431b456,38,46),(0x3a150d474c8847fb1a75,38,48),(0x5c01ea47dbcab030f525,40,46),(0x16a9fcc39033ef10eee,40,52),(0xd7318017cc5d23772539,40,53),(0x175f2b48a1e5eb77d451,42,50),(0x3349d707d6a0b1aa7164,42,55),(0x96537492f48c84151d0b3,43,43),(0x3003c7ce36c020fa812f,43,45),(0x7037a4b7ecc3347dac32b,48,49),(0x9edb7840b47252c50e89,51,51),(0x30880dfed13a242ad2f13,52,52),(0xb00068441ff74a0870410,53,53),(0x37962539660a6eec5337,53,54)]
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
theorem conclusion : AffineWireTree.Solves t3810 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3810

namespace W113Vega13.C00.N3812
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3812
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3812.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3c8f2,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340132012c06]⟩,⟨2,93457,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340132012b06012c02]⟩,⟨2,0x2360a,0x2010110101100,[.raw 2 0x3dd775f 6 0x13202013402]⟩,⟨2,0x36b45,0x110101012001,[.raw 2 0x35dddfd 6 0x13702012f02]⟩,⟨2,37481,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013702]⟩,⟨2,0x1eabf,0x1021010100110,[.raw 2 0x1f777d7 6 0x13102013702]⟩,⟨2,36150,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1340132012c06012b02]⟩,⟨2,90256,0x110101001210,[.raw 2 0x35ddf77 10 0x12d0201360134013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3812.length) := [(20087,0,0),(39384,0,1),(39648,0,2),(38735,0,3),(38465,0,4),(38186,0,5),(39646,0,6),(40057,0,7),(39661,0,8),(39693,0,9),(40396,0,10),(39438,0,11),(39867,0,12),(0x1afacd,0,36),(19608,1,1),(39369,1,2),(39272,1,3),(39281,1,4),(39329,1,5),(39516,1,6),(39584,1,7),(39492,1,8),(39578,1,9),(39464,1,10),(39226,1,11),(39292,1,12),(19884,2,2),(39247,2,3),(38913,2,4),(38846,2,5),(39313,2,6),(39702,2,7),(39412,2,8),(39436,2,9),(39955,2,10),(39479,2,11),(39191,2,12),(19578,3,3),(39250,3,4),(39459,3,5),(39888,3,6),(39593,3,7),(39908,3,8),(39880,3,9),(39090,3,10),(38984,3,11),(39240,3,12),(0x35207,3,29),(19808,4,4),(39848,4,5),(40042,4,6),(39364,4,7),(39916,4,8),(39882,4,9),(38617,4,10),(38883,4,11),(39409,4,12),(20106,5,5),(39953,5,6),(39198,5,7),(39830,5,8),(39788,5,9),(38321,5,10),(38815,5,11),(39081,5,12),(19360,6,6),(38790,6,7),(38748,6,8),(38758,6,9),(39048,6,10),(39764,6,11),(39532,6,12),(0x56e44,6,34),(0x1b9acd,6,36),(19579,7,7),(38825,7,8),(38811,7,9),(39800,7,10),(39858,7,11),(39425,7,12),(19390,8,8),(38732,8,9),(39261,8,10),(39780,8,11),(39309,8,12),(19350,9,9),(39231,9,10),(39786,9,11),(39285,9,12),(20248,10,10),(39778,10,11),(39660,10,12),(19633,11,11),(39488,11,12),(0x2654ae,12,12),(0x197cf9,12,24),(0x479fe5,12,51),(0xe338e,12,53),(80100,13,23),(60438,13,48),(0x3009d,14,36),(0x73387,14,48),(0x2fea3,14,55),(84243,15,45),(0x2f61f,17,36),(0x28ef4,18,35),(15510,18,36),(0x448ac,18,43),(0x524d5,18,53),(1969,18,54),(86218,21,43),(57810,21,50),(33269,21,55),(620,22,38),(0x28a8f,22,50),(10239,23,29),(0x1d06c,24,29),(0x1c06f3,24,34),(12512,24,40),(0x9ce23,24,48),(86469,24,49),(88101,24,50),(0x31c76,24,51),(0x2f77e,25,43),(2500,25,55),(0x48371,29,45),(74286,29,47),(0x72d19,29,48),(0x65c66,29,50),(0x1f71d,29,53),(0x14d473,32,36),(21445,33,50),(0x15bc30,35,36),(0xeebb8,35,46),(0x10217e,35,54),(0xd2a1f,36,43),(0x3cd34,36,52),(0x139ee1,36,54),(0xdeec1,36,55),(26928,37,45),(20896,38,45),(47999,38,47),(19489,39,54),(26571,40,54),(0x89b42,43,45),(0x142ec0,43,47),(0x2d30a,43,52),(0x5e96e,43,54),(0xcfc72,45,49),(0x100d1e,45,50),(0xa84a8,46,48),(0xcfe56,46,51),(0xdb9f1,47,49),(0x28a92,48,48),(0x210038,48,51),(0x131e83,48,52),(0xe52ac,48,53),(0xf281b,48,55),(0x24d57,50,50),(0xc99f1,50,53),(0x4a508,50,55),(18101,51,52),(197,51,54),(0xd3aa4,52,52),(0x123e0d,53,55),(0x772dc,54,55),(0x9b9db,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(72916,![2,-3,3,-3,-2,4,2,-4,0,0,0,1,0]),(1201,![36,2,19,-11,-26,-38,-9,15,-5,-5,40,14,9]),(15800,![2,1,1,3,2,2,-4,-3,-4,-4,0,2,0]),(382,![25,10,6,27,24,18,-40,-28,-38,-38,-1,25,0]),(273,![12,-17,-25,8,11,-4,26,-1,-7,-7,20,4,-40]),(547,![28,-8,-30,-14,21,-2,14,-3,0,0,-7,-2,40])]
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
theorem conclusion : AffineWireTree.Solves t3812 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3812

namespace W113Vega13.C00.N3813
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3813
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3813.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2696d,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340132012c06]⟩,⟨2,0x389ef,0x1001010100210,[.raw 2 0x1f777f7 8 0x13702012e020604]⟩,⟨2,0x1cbab,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340132012b06012c02]⟩,⟨2,0x22273,0x110101011201,[.raw 2 0x35ddd7d 8 0x12e020604013702]⟩,⟨2,0x268db,0x2010110101100,[.raw 2 0x3dd775f 6 0x13202013402]⟩,⟨2,63113,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1340132012c06012b02]⟩,⟨2,0x20163,0x110101001210,[.raw 2 0x35ddf77 10 0x12d0201360134013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3813.length) := [(7234,0,0),(12099,0,1),(13432,0,2),(13112,0,3),(12630,0,4),(13640,0,5),(13188,0,6),(13065,0,7),(13852,0,8),(11084,0,9),(14050,0,10),(12933,0,11),(12525,0,12),(0x5f532,0,43),(0x1b1398,0,46),(0x3c35c,0,53),(6351,1,1),(13507,1,2),(13921,1,3),(12673,1,4),(12722,1,5),(12509,1,6),(13678,1,7),(13676,1,8),(12925,1,9),(14179,1,10),(12578,1,11),(12610,1,12),(6508,2,2),(11686,2,3),(13042,2,4),(13770,2,5),(14100,2,6),(11769,2,7),(12088,2,8),(14482,2,9),(11272,2,10),(13561,2,11),(13979,2,12),(6194,3,3),(14165,3,4),(11767,3,5),(13233,3,6),(13333,3,7),(11854,3,8),(14669,3,9),(12589,3,10),(13250,3,11),(14139,3,12),(0x1111f1,3,13),(0x18a5d,3,32),(16214,3,38),(0x1def1,3,40),(0x4cbe7,3,43),(0x621f7,3,52),(0x187fb1,3,55),(6623,4,4),(12597,4,5),(12100,4,6),(13767,4,7),(13466,4,8),(12415,4,9),(14224,4,10),(12733,4,11),(12527,4,12),(7602,5,5),(14248,5,6),(11008,5,7),(12810,5,8),(12677,5,9),(11861,5,10),(13426,5,11),(13216,5,12),(6429,6,6),(12381,6,7),(14008,6,8),(12142,6,9),(12928,6,10),(12961,6,11),(12059,6,12),(9177,6,40),(7278,7,7),(12964,7,8),(13749,7,9),(13719,7,10),(12768,7,11),(13204,7,12),(6349,8,8),(12826,8,9),(12105,8,10),(13211,8,11),(13416,8,12),(6504,9,9),(13504,9,10),(13034,9,11),(12839,9,12),(5715,10,10),(13477,10,11),(13561,10,12),(6531,11,11),(12950,11,12),(6242,12,12),(0x64f04,12,48),(0x47b412,12,50),(69257,13,48),(28871,13,52),(0x52a46,14,48),(0x6f378,18,36),(87529,18,43),(0x1f0c4,18,55),(5060,20,48),(55729,21,36),(11428,21,45),(51025,21,46),(0x55cf6,22,36),(0x711fd,22,50),(0x5f447,22,53),(18310,23,29),(0x664dc,23,34),(49717,23,35),(0x5ab64,23,36),(10760,23,40),(7648,23,43),(0x20617,23,45),(0x110796,24,34),(0x6f111,24,35),(39619,24,51),(0x2a3a4,24,52),(439,25,40),(0x1906a,25,52),(37449,26,48),(92652,29,46),(0x3987d,29,48),(0x9a6dd,29,50),(0x214eb,29,53),(0x254b0,33,48),(0x9d3f1,34,50),(0x2cc206,35,36),(0x1851b7,35,46),(0xf663c,35,53),(43504,36,40),(0x190eaa,36,46),(0x77dfb,36,48),(0x6fdcd5,36,53),(0x7678a,36,54),(5436,40,52),(88998,40,53),(61263,40,54),(0xcb4b6,45,50),(0x18d69c,45,53),(0xa963e,45,54),(45570,46,46),(0x84f08,46,48),(0x143ce9,46,51),(0x9ee3e,46,52),(0x32b27,46,54),(0x2272c,46,55),(0x114eca,48,49),(0x6279f,48,51),(0x3f4bf,48,52),(0x20bb3,48,55),(70295,50,50),(0x1fe9f4,50,55),(0xbed1c,51,52),(0xf5057,52,52),(0x62465,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(11597,![3,-2,4,-3,-4,4,3,-4,1,-1,-1,1,0]),(58,![30,-16,35,-31,-35,40,31,-37,13,-10,-14,7,-2]),(278,![8,2,-4,5,12,3,9,8,-18,-40,-12,8,8]),(617,![7,-9,-9,-20,3,-14,27,7,3,-4,40,-8,15]),(2017,![8,-8,4,-6,4,40,9,-27,-4,-26,-17,5,-3]),(1340,![39,-6,-27,-9,13,-14,10,20,10,-40,22,-5,-1]),(35413,![2,-2,1,3,2,0,-2,0,-4,0,0,2,3]),(315,![23,-15,14,31,15,-3,-25,2,-40,-1,3,20,25]),(1037,![21,26,-36,-37,23,-12,21,-9,-27,32,-40,10,25])]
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
theorem conclusion : AffineWireTree.Solves t3813 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3813

namespace W113Vega13.C00.N3815
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3815
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3815.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xe783e3c2a001cb396c4e,0x110100211100,[.raw 2 0x35dfd5f 12 0x1360131012b060135020604]⟩,⟨2,0x349738df4571d763fc50,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340132012c06]⟩,⟨2,0x7a9232aba033cd2d6018,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340132012b06012c02]⟩,⟨2,0xd7dec9639bd8d38e3f88,0x110101011002,[.raw 2 0x35ddd7f 8 0x136020135020204]⟩,⟨2,0x6e68dd133a86b98138c2,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013602]⟩,⟨2,0x5a34ce302006081d241c,0x110101012001,[.raw 2 0x35dddfd 6 0x13602012f02]⟩,⟨2,0x2d1da8d54c1d88283146,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x134020132012c012b06]⟩,⟨2,0x544fc139db98ae710c2,0x210110101100,[.raw 2 0x3dd775f 10 0x132012c012b06013402]⟩,⟨2,0x297e55c2707e6a09cb8a,0x1001010110021,[.raw 2 0x1f775fd 21 0xa350533052e052b021d04190218020d0f11012d02]⟩,⟨2,0x107de42c6fd7a895d3080,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1340132012c06012b02]⟩,⟨2,0xe04677349ef35e81c68,0x1011011200011,[.raw 2 0x1d75ff5 12 0x13601350131020608012b02]⟩,⟨2,0x99520e1ab82c5a1b8dae,0x1010120101100,[.raw 2 0x1ddf75f 8 0x132020130020404]⟩,⟨2,0xa6aa1fe7c81f0da58e6a,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d020a350533052e052b021d04190218020d0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3815.length) := [(0x64f965dbcca700069fd20,6,29),(0x695ff627f84f989755dc,13,22),(0x49aceaa6bfc7c07251a8,13,24),(0x356d88b06f74ed79d4d38,13,48),(0xa8921ea434f4b0dd7c1e,13,50),(0xce6f9cc9464e06dc584a,13,53),(0x4ccd0f5a0677b9fde41c,14,14),(0x50b94edff8fd94415fa0,14,20),(0x43142d024fad23c9e6e4,14,49),(0x792ad9c83d818ca18cfe,14,50),(0x1457ca7d1b1b1cb5d73dc,14,51),(0x20c783520dead54bdbe6c,14,53),(0x59fab17d740ded79eb70,15,48),(0x277fea2fd231e784110d6,16,46),(0xdf2ba93efe0fd4f672ac,16,51),(0x490b27ab28329aeb10d8,17,25),(0xf6394d8627b50da47624,18,51),(0x6827f9202d1d9b2a33e0,20,24),(0x27787b32eb5eaad9b30ee,20,45),(0x3956c040d708f7b26f0c,21,29),(0x378e7d81d2823f1fd32c,21,36),(0x1e78593b53c31ae3894,21,38),(0x9791e513b88aa89ca33e,21,48),(0x158f1ab583760b7ebcdc,22,24),(0xc287b628ded4731ffa2c,22,36),(0x438ba74c9557253d26ea,22,46),(0xeb756024e96eaa57b3ca,22,48),(0x3f3c297615e301bb97c4,24,25),(0x62c877818de643e33fc4,24,29),(0x24dd9e84bbb227678ec6,24,39),(0x1d2a7f08dd8fb6276e62,24,40),(0x7b9aeafdf90a3fb521c,24,41),(0xf9b9016a5e6087d42942,24,51),(0x216ace8098df1253b0fdc,24,52),(0x2fb7cc50673f5fee2d46c,24,53),(0x181c0fb3204b4fe401248,25,36),(0xbf3b01db9e3460d7012,25,38),(0x3f78d1f9ae215354dce10,25,53),(0x858d305b898651943acc,26,36),(0xe017757e820f34a0590e,26,43),(0x40f04a5776e662c06ec,29,29),(0xcd18a62ae822827f0a,29,38),(0xf93e19238df83db82d96,29,45),(0x21d10d8f34226b72158a6,29,48),(0x13052474b8efa6c045e78,29,50),(0x24fb64c05e7242baac7ac,29,54),(0x5ea116d777d11af7cd16,31,46),(0x1679888a78988c8e5707a,31,54),(0x556c6f4740786cd548a8,32,32),(0x4d2c3c3c57b3bb5c813c0,32,36),(0x33a8f341ce7b126fcfbf2,32,43),(0x69d5479ac27c95d9cd3a,32,48),(0x3664c1232d178dfcca4a6,32,53),(0x3880d410e48465f6246,33,40),(0x3f41e81ec6ce5fe65754,33,43),(0x10ae6f1cdf7ae1d981302,33,48),(0x626be5aeffcd7c924f44,33,52),(0x11f827496e43c2b66e2bc,36,52),(0xe0f7587f926ad600f8a,38,45),(0x1e68b9f4ed7bd26259a5,38,48),(0x4d4ac595267c311198c6,38,54),(0x23a320e3a1727a93270a,39,45),(0x25ef42c14f3204410f6b,39,46),(0x284462de3075d3892552,40,45),(0x28e1d298104cb7a04cfc,40,46),(0x7b19ca48be72d35dd5c,40,54),(0x230542fcb4415c0ebbe,41,45),(0x1e0efa4ff4275cd6d77b,42,45),(0x4c0c110a6eafbaa5eee75,43,52),(0x359ad071fdd427a477b90,46,46),(0x2ef419c2eaa5dfd4ef549,46,47),(0x192132fa020a40da7609b,46,48),(0x375cefbac7d854afe21b6,48,49),(0xa55b513675ee24c2e479,51,52),(0x636e0bddb58187aee1960,52,52),(0x2e9dc0c850a5217a88603,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xd5c49be5ab461fb9f0,![31,-39,38,-35,-13,28,40,-21,6,5,-12,-15,-9]),(0x874108be465666e46adc,![3,-1,-1,-1,3,-1,0,0,-2,0,0,0,4])]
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
theorem conclusion : AffineWireTree.Solves t3815 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3815

namespace W113Vega13.C00.N3816
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3816
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3816.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xc01b30b77776e0a070d0282642afc80,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020135020a020606]⟩,⟨2,0x604cb89c22dd47111352daae0d728c0,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340132012c06]⟩,⟨2,0x19ceca86053c9cb6693c2f3af73147d0,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340132012b06012c02]⟩,⟨2,0x10fbddca34da97497c13ce8f74501480,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040135020604]⟩,⟨2,0xeacbd57be80591a34cc49668b9f1a00,0x2010110101100,[.raw 2 0x3dd775f 6 0x13202013402]⟩,⟨2,0x64fea9bc96f9368dc4fc1ab3fded070,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013202]⟩,⟨2,0x16b9fb8f84dfac02f24ef86bdca4ba50,0x110101011201,[.raw 2 0x35ddd7d 8 0x12e020604013602]⟩,⟨2,0x271fd32b21102e16f052ce2c89e45ed0,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1340132012c06012b02]⟩,⟨2,0x13ccabce15e203d15743176c57c9f300,0x1001010100210,[.raw 2 0x1f777f7 8 0x13602012e020604]⟩,⟨2,0x2556faf3006c851135165888906e4cc0,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d020a350533052e052b021d04190218020d0f11]⟩,⟨2,0x7b941cdc3403110a7c473a1f06b7290,0x1001010110021,[.raw 2 0x1f775fd 21 0xa350533052e052b021d04190218020d0f11012d02]⟩,⟨2,0x2ef45dac73ac35bd81a8b3066e9500,0x101021010011,[.raw 2 0x377ddf5 8 0x130020404013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3816.length) := [(0x11c757c116495eadc92a9d1fcdbf4420,2,53),(0x2f455d23a0d5d7d26b20dadae2a26540,3,13),(0x1ae60a241367a71375fc6167417faf40,3,14),(0xd393fe5babe86b1d3d002799ba5a540,3,29),(0x6fa63a701d0e1aab33c9dab229133c0,3,38),(0x1ab1c7d1e9ed59f78fb1f166a6cb20388,3,54),(0x10768815bcfa58ef047f9381d81cc0f60,6,29),(0x12f7dda07f5de3d22d97f370d306ab80,6,40),(0x260308f78122f767ea19808c1b0dc0f20,6,53),(0x15b8f2d41c7ced20544b4c8880c5f158,9,51),(0x967907841a38db353e4aebcf20c3f100,10,24),(0x960b75a74b4742ad0baed5e53065c4a8,10,48),(0x2cbe04f74b28c01957101bbf74b54c90,13,48),(0x39e1b183254282ed8ebbccec1944e40,13,50),(0x2a5f7cb278c98818e59bb105e4ebb0f0,14,48),(0x31bfe0e67b47b7317461312863e34080,14,51),(0x18e0cb2d3406aeba5752e06fadb0210,14,52),(0x5935f4655d3ce5e9ca0e8a30ae5bc4f0,14,53),(0x3c60a5599d95d64a287c2fd8db5f3084,16,46),(0x137582b0481abc61b04956e5e35d18c0,18,32),(0x176386afe2c30eff24922e93366f688c,18,46),(0x2cd24048fcb5d64389d625ec311cdb38,20,45),(0x123163680579254e5c983a6e1bf2c920,21,36),(0x41609c6c1332f13ce844c97a5a718240,22,36),(0x1f6c6c053bb69f7b4b0ec26c0f95c4e0,22,45),(0x169a697ead1ff77fde16061e57673a20,22,48),(0xc55bc6ac285088790f34998ee7b740,23,32),(0x2c46be8eebfb8a0ecd8ce9d1a10fea40,23,45),(0x14b2acd587745cebb3586b4036735f0,24,39),(0x4e6648a5d06ed2c0fc112dfae1574f0,24,40),(0x659b6b24c164624ef87cc969ed6f36e8,24,45),(0x15f8e577bf66b8fa0fd25716b588398,24,51),(0x55c50d56cbe158f5d2011fcc535457d0,24,52),(0xf1e0d530a44909ad5b36c044d5712a20,24,53),(0x29e327fa95d01dbc0ebe63c164d8a98,25,40),(0xbc313a6b8e42a3585c057c53a2c3c10,25,50),(0x60968f08217cca9eb37077f46a0d620,26,52),(0xd09c849d515ad5cde117c960b13e158,27,45),(0x12bfd484c054aeb7dc6245d1377026e4,28,46),(0x148ef88e8d5d5637b4e4ea6e23d07100,29,36),(0x75fcee9927d43b40791c9204f794de00,29,48),(0x30aba8870206cf63751bf44837d774a8,29,51),(0x2f3444756ccea933486095812870374,30,46),(0x13334907affcce3103613e75ec85b018,31,45),(0x209f6e502ae08d1d4e1cf81e65e05018,31,46),(0x2c5cac0ce4f92b9ac10042b5479bc30,32,32),(0xe1584854c39e62855329618390c14860,32,36),(0x198cf8473ff1c7f876b84bf314041b4,32,46),(0x30a65e8384825b5fc0f1be2ff44a898,33,40),(0x69b29f4c78341a155fb1cb42231951ce,33,46),(0xef194d9bdb4acb83e7c7101402cd7110,36,52),(0x41d697c48b1a6b96b16e7b4f05e8a9c,38,45),(0x15f60787d79c612168a90d3ef1573b0,39,45),(0x4fbba22ee7bb53eef12b3566ed89833,39,46),(0xb2c5936557d47efb0b93a4fc68a772c,40,46),(0x15b98da2f528e2490a55fcefc21100,40,48),(0x581e1a4d510d6d84425f45b4fa15be8,40,51),(0x1894911f62dbc13b8d86ebb302da919a,43,46),(0x603ce1be0b553bc16c828984b59ae8c,44,48),(0x57480922604352d15eb0894aa18272fd,45,46),(0x3ee704e647efe17d9af3ecfd2506fb58,45,50),(0x35904d7c41cd2879b7c7f52f92ff8710,46,48),(0xb75742644551a77ac9afe5f8e92739d0,46,51),(0x96cf9aee8c62adc6e051c9c92bdf5cc,47,54),(0x1625980da311519e9a2ec457323ef00c,50,51),(0xcecb329d07eae81e9278a2ba0329bb88,50,54),(0x14b97a1781e222bfaac7c96191608338,51,52),(0xbd2c062a208f4a016041450dfd0764ec,51,53),(0x948df1ca05fc79fec8587a84c6786154,52,52),(0x560b54887ee5a5e8cadf51f127d88e98,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xb46ff27165c4fe83826220e3c201d20,![1,-1,-2,-3,0,2,2,0,3,0,2,-3,-4]),(0x52b43cb2fe18162ad21847f05bbe430,![0,2,4,-1,-4,1,-3,0,0,-1,2,-2,0]),(0x105e6198ebfdefd9676e4fd35a4a00,![27,-31,40,-23,-28,11,32,-25,17,25,-7,-14,1]),(0x161c781b4a3d6f95f9eed9403921b090,![0,1,1,0,2,3,1,-4,-2,-3,-4,1,-1]),(0x122f0a694dcea069ebdca779781670,![40,28,6,-18,-3,-36,4,-3,-29,-1,-5,22,21]),(0x4ff0688606853cc8a2fbf37eaf95d0,![35,-40,-16,-17,38,19,-36,16,-16,16,-13,-18,19]),(0xb97167453f7da1296d001f7f66e69c0,![2,0,1,-1,-2,-4,1,4,1,1,3,-1,2]),(0xfb9face12b31d97f0cf854da7f440,![9,8,40,-34,-10,-3,-13,-29,7,21,-14,-3,10]),(0x107b625a51ec6e588dbad2b748b03020,![3,1,-3,0,1,-1,2,0,-1,-2,4,-1,2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3816 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3816

namespace W113Vega13.C00.N3823
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3823
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3823.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x237dbd2d014931d770128,0x210101011000,[.raw 2 0x3dddd7f 25 0x13a020f3605310530052f052b02180215021304120a0c0f15]⟩,⟨2,0x4b09758a37c1070615414,0x110101021000,[.raw 2 0x35ddf7f 21 0x13a0205360531052e021a0419021802130a020f11]⟩,⟨2,0x2b0e58a8319819cb2713a,0x110101012000,[.raw 2 0x35dddff 8 0x13a02012f020004]⟩,⟨2,0x520e568f1f1ccc41645e8,0x120101011000,[.raw 2 0x37ddd7f 19 0x13a0205360a22021d0218021604150a0c0f0f]⟩,⟨2,0x3cce9973b55480a9902e4,0x200100111100,[.raw 2 0x3fdf55f 32 0x12b024b3a19364b331931019630012a0428281d0a191416280e02de0c029319]⟩,⟨2,0x5f90904020f56b5cb22ac,0x210010000111,[.raw 2 0x3df7fd5 23 0x13602283a05350a3105301e2f0129021310120e114b13]⟩,⟨2,0x2e437e790b037d193eea,0x1001010102111,[.raw 2 0x1f777d5 8 0x12f020004013a02]⟩,⟨2,0x38b247522db5e48a7e3c0,0x110100021101,[.raw 2 0x35dff5d 21 0x12e020a3a0a310530052d052b081902180a0c0f11]⟩,⟨2,0x2e4b0debdff290d7dfebe,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x20f15362d3abd83dce1aa,0x110101010021,[.raw 2 0x35dddfd 21 0x53a053614240a230221061d02190a0c1411012f02]⟩,⟨2,0x567d4ae9f6c4bde169ea2,0x1001010101120,[.raw 2 0x1f7775f 21 0x12f02053a053614240a230221061d02190a0c1411]⟩,⟨2,0x1f35c672c64188fc37f08,0x1110020000111,[.raw 2 0x15fffd5 25 0x136020c040a380a340530052d052b041d0219021802170f13]⟩,⟨2,0xa4c2fbb205b1852de838,0x1211011000011,[.raw 2 0x1d75ff5 32 0x4b3a19364b331931019630012a0428281d0a191416280e02de0c029319012b02]⟩,⟨2,0x1e7aa8987ff9ded60af4c,0x1001120111000,[.raw 2 0x1f5f57f 23 0x53a0a3505310530021d0418021602120f110136020604]⟩,⟨2,0x2fd63563202d07c4fee5e,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135020204]⟩,⟨2,0x59a053a806c7c16fb118,0x1010120101100,[.raw 2 0x1ddf75f 27 0x13202053a05361430052b02210220021d021a04190418040d1917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3823.length) := [(0x114194c317017693317fa,13,46),(0xf38b7783048578603f1e2,13,48),(0x76827874bf3d723c901be,13,55),(0xbe8f1fa4273c172c29dc,14,22),(0x8a1c7d254ef1c7dba410,14,54),(0xca1d90abd170fdad0f61a,15,45),(0x257c97e917db56b890428,16,22),(0x90f65ff8b70bc1635a970,16,46),(0x1023dcce22967c043d48ee,16,47),(0x5c44b46c7e345c2b00338,17,19),(0x245324c7b5836f71f88f4,17,43),(0x33e31844f746592c9aa74,18,22),(0x126cbe9ab9dce7579d44c,18,26),(0xaf807986064e31d54afc0,18,34),(0x14a9c8817a6b81a3db49b8,18,35),(0x27aa6ad9445d286588fbe,18,43),(0xdfb9a8001243b7c5bdc08,18,49),(0x2692d95483f12b0e49418,18,51),(0x188b61f9ac3cb50cf9f84,19,24),(0x5a55367d55718c7cdfccc,19,33),(0xa697dc494a7cec5d4c42,21,39),(0x6d964086eaa03e69dc4e,21,42),(0x9037141932d84f7994aca,21,48),(0xde583b067929e8e5eecc,21,58),(0x312f5c54465af2acb9c70,22,22),(0x569bff7ac80e1d9ae0d8,22,24),(0x223c5ec3e9f3a73c005ea,22,46),(0x4f803b317a910c4c98b16,22,47),(0x23db41d7f1fdb146fc710,22,54),(0x46f66821017f7d0b20b0,23,25),(0x4c9f7ad31c7931f7fd310,23,29),(0x10d9dfbac8208640739fe,23,49),(0xaeda779e4a1810fa60d4e,23,53),(0x5b565299b39da4fa7f0d8,24,25),(0x13337fcd3c3078c670604,24,28),(0x1a520ce65ee5f390ad0e8,24,29),(0x4395dcea2738b187bcb4,24,39),(0x76c7bf82f35797e5a86da,24,45),(0x5f97dfdf1c40621cf50,25,29),(0x20496337a431fa98f97dc,25,36),(0x5f0a9f29a701bdd5d4d0,25,42),(0x6c2964c0818670b9fe4ce,26,43),(0xb2888771b89e1bbaad14a,26,48),(0x1e253171a78c2189e2bd5e,26,53),(0x779f5dc4439c02f2d8af0,26,54),(0x4163dd9333d3f1cbeef40,29,29),(0x2d401325aaca9cb51e600,29,31),(0x3073b12dac75732e2904,29,39),(0x32c89b0b098d73107edd6,29,45),(0xba3282f5cb45ef77fb030,29,48),(0xb4b966d18fbefad0484ac,29,53),(0x19e35c956bf09310ebc0a,30,43),(0xe9348fafc2a5e3023a10,31,43),(0x593afeb82cde5001214ec,31,49),(0x10b7e3aecc7c50efaac542,31,54),(0x11566ec1c6d598f820330,33,33),(0x73e3faaefe2ededbac826,33,45),(0x3c7d50ecbf69b47b851d8,33,53),(0x692c4d167b723dd536fc,35,42),(0x2d0b54788755c9d4f9d46,36,38),(0x34d153ed5c8cdee4188d2,36,41),(0x9372de184f48a3564be9,38,45),(0x37587c7babfa435a64c5,38,48),(0x5051152eb2e6c61e259f,38,52),(0x11826fb85228740464a24,39,46),(0x10f1a932e3c038c1a295,39,49),(0x9a737adb8a7ad777a42,39,52),(0x1ac92d9b6b41c7954e96a,40,46),(0x3ab66eb5dddeee81390c,41,45),(0x938f03edc6f8c441a86e,41,48),(0x497f9404280488c79410,42,45),(0x27e89fcd6df065296ac6,42,52),(0x1046a5a3216e455914406,42,58),(0x690001e3e99e60ab59b36,48,49),(0x17384ff5e2c85e3651743d,52,52),(0x9c4b3ed1d69a07ac9ac2d,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3823 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3823

namespace W113Vega13.C00.N3825
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3825
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3825.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,94247,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1cf15,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x462fb,0x110101011200,[.raw 2 0x35ddd7f 6 0x13902013a02]⟩,⟨2,0x41f2a,0x110020000111,[.raw 2 0x35fffd5 26 0x1360232383235192d032702260a21141d14191418281701c815]⟩,⟨2,65244,0x1210101011001,[.raw 2 0x1dddd7d 10 0x13702013b012f012c06]⟩,⟨2,21633,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020204012c02]⟩,⟨2,0x22d80,0x1010010201110,[.raw 2 0x1df7f57 19 0x133020a3b0530021d021c0217021502120f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3825.length) := [(1445,0,0),(2772,0,1),(2758,0,2),(2797,0,3),(2849,0,4),(2784,0,5),(2835,0,6),(2720,0,7),(2774,0,8),(2809,0,9),(2784,0,10),(2759,0,11),(2740,0,12),(0xd2f16,0,59),(1372,1,1),(2709,1,2),(2724,1,3),(2837,1,4),(2833,1,5),(2763,1,6),(2841,1,7),(2718,1,8),(2809,1,9),(2704,1,10),(2711,1,11),(2853,1,12),(1346,2,2),(2768,2,3),(2643,2,4),(2888,2,5),(2786,2,6),(2906,2,7),(2787,2,8),(2945,2,9),(2772,2,10),(2700,2,11),(2846,2,12),(0x13d9cb,2,59),(1426,3,3),(2655,3,4),(2770,3,5),(2779,3,6),(2836,3,7),(2861,3,8),(2881,3,9),(2849,3,10),(2781,3,11),(2746,3,12),(0x1a69a3,3,24),(0x15c5ce,3,54),(1632,4,4),(2559,4,5),(2856,4,6),(2665,4,7),(2657,4,8),(2562,4,9),(2727,4,10),(2918,4,11),(2837,4,12),(1448,5,5),(2822,5,6),(2710,5,7),(2795,5,8),(2773,5,9),(2766,5,10),(2810,5,11),(2684,5,12),(1386,6,6),(2690,6,7),(2757,6,8),(2664,6,9),(2739,6,10),(2824,6,11),(2762,6,12),(0x3c927,6,59),(1413,7,7),(2821,7,8),(2833,7,9),(2844,7,10),(2734,7,11),(2766,7,12),(1437,8,8),(2865,8,9),(2856,8,10),(2783,8,11),(2767,8,12),(1459,9,9),(2869,9,10),(2654,9,11),(2709,9,12),(0x70656,9,36),(23685,9,52),(1432,10,10),(2767,10,11),(2800,10,12),(1424,11,11),(2828,11,12),(1368,12,12),(0x25ca36,12,47),(0x9ab60,13,45),(0x23a57,18,52),(72987,18,57),(55540,20,52),(4859,21,29),(0x79eec,22,47),(0x255d7,22,51),(0x41b6a,22,54),(68917,23,29),(0x238ad,23,52),(3167,23,57),(76397,24,29),(14539,24,48),(0x1f8ba,24,52),(0x1942d,24,53),(6195,25,39),(23866,25,40),(0x5eb7e,25,45),(0xb209a,25,53),(0x3eb76,25,56),(0x3f921,26,29),(0x241c8,26,53),(97075,27,45),(1208,29,31),(0x24f91,29,33),(98037,29,46),(0x919bf,29,48),(0x89df8,29,52),(0x4cdea,29,57),(97148,29,58),(0x84c7b,32,45),(7075,33,39),(7282,33,40),(0x764d6,33,45),(0xb1aa8,33,53),(24418,33,59),(0x2ae76,34,46),(0xa7ab7,34,47),(0x21a8d5,35,46),(9123,36,39),(0x2b471,36,45),(0x5ee37,36,59),(72481,39,46),(28774,39,52),(38131,39,58),(28527,40,46),(0xb7538,43,59),(0x1db295,45,49),(0x195cb,45,54),(0xcb35e,45,57),(0x7678e,46,47),(0x5891a,46,48),(0x91002,46,54),(0x13822e,46,55),(0xc5d40,47,48),(0x921ec,47,50),(71220,47,53),(0x8230b,47,59),(0x97fd8,48,49),(0x18ca9,48,52),(0xb4ae3,48,54),(0x110402,48,57),(0x59f26,49,53),(0xd9eb7,52,52),(0x3e4f1,52,56),(0x64627,53,54),(0xed68a,53,57),(0x22e36,53,58),(0x75815,54,54),(0xd6efc,56,57),(0x29b42,56,59),(0x5043e,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(409,![6,-9,0,-7,-14,40,16,-22,-3,-14,-19,8,-11]),(0x1dbe6,![3,2,0,3,-1,0,-4,-1,-1,-1,-1,2,1]),(487,![8,-6,11,14,-40,12,-9,11,12,32,9,-19,-9]),(66003,![4,2,-2,-4,-2,-3,3,1,-3,3,-1,3,-3])]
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
theorem conclusion : AffineWireTree.Solves t3825 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3825

namespace W113Vega13.C00.N3829
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3829
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3829.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2510eb55c9eadaf75e,0x110101011200,[.raw 2 0x35ddd7f 6 0x13902013a02]⟩,⟨2,0x5b79ef197eb33a5b4,0x110101211000,[.raw 2 0x35ddd7f 10 0x13e0224022306013a02]⟩,⟨2,0x306973a544a6fff35c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x17c8d1fade703b73f2,0x1001010200111,[.raw 2 0x1f77fd5 10 0x13a02013e0224022306]⟩,⟨2,0x12d853d85e23a1bd18,0x110201000111,[.raw 2 0x35fdfd5 21 0x13d02053e0f3505310530021d0418021602121411]⟩,⟨2,0xfb1e30b077349c2a4,0x1011011000211,[.raw 2 0x1d75ff5 8 0x13c020c04012b02]⟩,⟨2,0x2734155b15d1871e18,0x210010000111,[.raw 2 0x3df7fd5 34 0x1360201b43e018c352830192f192d032701b4232e1332124211040d01a00c03bd19]⟩,⟨2,0xe6971adc36774d822,0x110020000111,[.raw 2 0x35fffd5 24 0x13602323e19393235042701260a2128191418281701c813]⟩,⟨2,0xb0bae4b68e6559c78,0x112101011000,[.raw 2 0x35ddd7f 6 0x13e02013a02]⟩,⟨2,0x248b779f1fe7b0b69e,0x10120101100,[.raw 2 0x3ddf75f 19 0x134020a30052b022102190218040d140c0f0f]⟩,⟨2,0x7a49dca9b089b2952,0x1210101011001,[.raw 2 0x1dddd7d 10 0x1370201310130012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3829.length) := [(0x902127fe370003da04,12,22),(0x79dc628081b595fc20,12,26),(0x319320165729a03ac2,13,48),(0x42ca7cd25c59c4420,13,53),(0x48bc6d23bb4e07ec94,13,54),(0x36ace6cedef6907856,13,57),(0x763b9d65577b899fe,13,62),(0x30d286e7ad205e0ed6,14,45),(0x173b7a7df1c5b33b0,14,51),(0x368c7abbaf625c60ec,15,45),(0x4c91ab48407208b932,16,46),(0x32470c0788fc479610,17,35),(0x139d5712d1a9295370,17,45),(0xea3dc2ca904b01306,17,51),(0x6c307d788fdbf188,17,62),(0x1478fd8b4be05d246c,18,22),(0x2681691c7d80b66dc0,18,29),(0x9a53297593b907f06,18,46),(0x51578503b402976232,19,45),(0xac2abd941e0e84b8,20,22),(0xf3f982f9449eebda0,21,45),(0x459e88b746a8293c0a,21,53),(0xcb422c98a7e2a2e90,22,22),(0x1376a05cb8cc9d5920,22,29),(0x72a22badf7b7d63880,22,47),(0x2bfbcbdb072e4f424c,23,29),(0x157ce13c8e34e202d4,24,29),(0x2e8e8bac2efc3d118,24,39),(0x2a9f10a9bc34d856c,24,49),(0x999189e2ab195cbdca,24,51),(0x2c86733d282b270840,25,32),(0x2f159744e05a053d8,26,29),(0x227bcda1abe894e4e4,26,34),(0x61a6bcb99a54b8032c,26,48),(0x925291d5bc643f0756,26,53),(0x1137873baa1337038e,26,54),(0x102e2a4a4bb8d2d2bc,26,62),(0x956ab741c3099efa8,28,29),(0x11807b5bb423622ebc,29,31),(0x27673f7578135143dc,29,33),(0x4bd958b507217a1434,29,47),(0x2b6097b78e293cb260,29,48),(0x24491a124300ba342,29,52),(0x3539462d8b001fa6fe,29,60),(0x5559cd74b9f33c7d98,32,45),(0x1ec34552fa2f2dc49c,32,53),(0xbbe742c88cae685e4,33,35),(0x26941c65bd7fba61a6,33,45),(0x95fb819cc66c9bc408,33,51),(0x4107b02873b6aeb60e,33,53),(0x263e85a8b9fe5f109a,33,54),(0x8cf962182ab386659e,34,46),(0xe0a83c9c54f1b8da0,35,43),(0x8b6ce4bd7c58c75c8,35,57),(0x59462b99230b1c249,38,53),(0x2f5096a2aad409889,39,46),(0x23485c4824fca6d5c,39,60),(0x4e5c01ab78fcb028b,40,53),(0x32af9315617135d10,42,45),(0x66ef3e174d9b276c,42,47),(0x12b9409f6e12bf2161f,43,43),(0xbed8a7fbf23d7c355b,45,49),(0x92fac1627399c5431a,46,48),(0x1847e159f2c9c13e4e,46,53),(0x5988c8e85bbae23d22,46,59),(0x21d309261d78ef2fa9,48,49),(0x13da84864ce79d71f23,48,51),(0xa01acfa6ff53289982,48,60),(0x3686beaa730b2b6840,49,61),(0x1a44b26f49d645ab28,51,61),(0x1037eb1e1ec924be381,52,52),(0x217757e2defd4ce15e,52,60),(0x761e4f91b9fcf0f0a6,52,61),(0xed30fa5c43ce69195,53,60),(0x521f74cedd0debdcd8,54,54),(0xb1bdf01831478628f6,54,59),(0x3264711c7ab5ff4174,55,55),(0x54336b1c40f747e49b,55,59),(0x52588ea6c47dff9f02,55,62),(0x1ca8f7420818d0aac4,56,62),(0x15031781fa5118c5e12,57,62)]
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
theorem conclusion : AffineWireTree.Solves t3829 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3829

namespace W113Vega13.C00.N3830
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3830
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3830.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xf14b7497401940480ea6e8,0x110020000111,[.raw 2 0x35fffd5 26 0x13602193932383235042701260a21141d14191418281701c815]⟩,⟨2,0x196398235c34ac2f2c581bc,0x1001010101120,[.raw 2 0x1f7775f 21 0x12f02053e053705360535052d0220061d02190f11]⟩,⟨2,0xa88edfa49a0878ec38cca,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013c020c04]⟩,⟨2,0xd624aaa92502a292a444e8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa28ec7b248ad24e4b55964,0x1011011000211,[.raw 2 0x1d75ff5 8 0x13c020c04012b02]⟩,⟨2,0x866d776802fc5074a147ca,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x377d9e185eb0876bb8dac2,0x10120101100,[.raw 2 0x3ddf75f 19 0x134020a30052b022102190218040d140c0f0f]⟩,⟨2,0xc6705cf28bd58453c7cea4,0x110101010021,[.raw 2 0x35dddfd 21 0x53e053705360535052d0220061d02190f11012f02]⟩,⟨2,0x1875ef718fa4a9a7d8e7c0,0x111021000011,[.raw 2 0x357dff5 17 0x12c021e3e05391e3501260a210c183c0d]⟩,⟨2,0x7d3af98ea4c0391e9f5cac,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x8e263e70b01e3f6be7e640,0x1010120101100,[.raw 2 0x1ddf75f 27 0x132020a39053605351930052b0220041d041a04190218040d1e17]⟩,⟨2,0xe9439ab9ac378cd6f80750,0x110101011200,[.raw 2 0x35ddd7f 6 0x13902013a02]⟩,⟨2,0x12370c2a5a0dfc6a701b6c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x81e923daa8343a357a8aa4,0x1100100111200,[.raw 2 0x17df57f 8 0x12b020c04013c02]⟩,⟨2,0xa3e413037aa9a57830a468,0x110201000111,[.raw 2 0x35fdfd5 8 0x13d020135020904]⟩,⟨2,0x10df823f1f971b55c4934c,0x1210101011001,[.raw 2 0x1dddd7d 10 0x1370201310130012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3830.length) := [(0x1b5d0fb5d10231ade6f3f8,13,45),(0x2ae7921a5f80b92ecfa31dc,13,46),(0x404b9a9c239f73ae2898fec,13,48),(0x3311433ba562c19edce346,13,54),(0x171a18c2510e4fe429b9172,13,55),(0x8be0591d322cfefc632f8,14,22),(0xa31653ae5512570b4b721c,14,29),(0x359223d24509c9452be2158,16,46),(0xc7cdd39892784d6cbc252a,16,54),(0x52b75423000c1f5b733dd08,17,35),(0x21e7b26c76af19246598d0,18,21),(0xe799ca6765d4d7587911e8,18,22),(0x86287e6f995afa178cef4,19,62),(0xda56127df9934cdbe515fc,20,50),(0xb71061d87529164682ede2,21,50),(0x123c859628928075d78dfca,21,52),(0x8a491debdf13059f597f3a,21,53),(0x14c5f419b421942bc117e14,21,59),(0xf369fc9946e68254dc4cc,22,22),(0x61c68143919616456df8fc4,22,48),(0x168d7cbb528a4c2aa3b4f8c,22,59),(0x2df71d1bd4ac87ae9ae1032,22,62),(0xb3a9626ab9400e6837edf4,23,29),(0x29937ee69639c5225db27a,23,52),(0x10a40b2295e8a8a1ec5310,24,35),(0x8b27eef4b0422c550656e,24,39),(0x213b15c9da94a174df8c80,24,40),(0x92066e90e49d9ff6dfda62,24,51),(0xb800222f9c92255cd2433e,24,53),(0x1ee412c3342553eca4acb90,25,29),(0xc116dc3a29c057ff7bf2d4,25,53),(0x468a58bff98142d0b0cbb6,25,55),(0x260f98333db454e851768b4,26,35),(0x6087be83db176b506d9e02,26,48),(0x30f57a734afd931dee50edc,26,51),(0x206b384b495012a642165d2,26,53),(0x2407968c77533fe4e2eb58,26,54),(0xccdd087c8ec3a0b20e7660,26,55),(0x183163ca53dc5d985985ccc,26,62),(0x2389eea4930dacea8c29c98,27,29),(0x1c60486114a5d51f38836d2,28,52),(0x5d49105b621c3d103c988e,28,56),(0x1f4367447c17e2d53a990e,28,62),(0x1fdee0af3aacff73be0a58,29,38),(0x24cb23a99e6108d7687b57a,29,53),(0x438896325174d0864dc77a,29,57),(0x730f4e16d849bf91ed8ba4,29,61),(0x17771b816bb4ab15d50ac1c,31,35),(0x9d76aca4952bb889790b2c,31,51),(0x4feeb3d3d97c78ec944a90,32,32),(0x31a1de44b48004782eacbcc,33,45),(0xddb6693455360759501fcc,33,53),(0x15333d8c8110de6b546a8be,33,55),(0xe9037e6556a0a07d03184,35,38),(0x478b95cd58415256e86561,38,45),(0x3427ff1d746272e6d7222b,38,48),(0x75a08bac066b6bff512e46,38,53),(0x3e04db937caacbecd0cd6b,38,59),(0x3fe3c91cf97ac224447b2c,38,62),(0x47932c599e8c823a70b316,39,47),(0x314351940bf368ba8d6577,39,49),(0x2eead208984b38562952b4,39,60),(0x3a3b39f7f8a516e1011034,39,62),(0xcd1011b2316c796094610,40,47),(0x246695a8f832ff45a8df57,40,59),(0x18a5ea098f9a8f5b4ef68f,40,60),(0xc7b6b98a2405c2753bbae,41,45),(0x398a73f97f8e408b648146,41,57),(0x1bff0e0ce5995568995305,41,62),(0x171a2784e3363a7454ed0e,42,45),(0xa059794f347e82ea0ad06,42,62),(0x375bf50994ffaff76abc3c6,43,43),(0x22db397b46fbd01770d3ad9,46,51),(0xbf3eac9dbfc7e516f73476,48,54),(0x4639a23de3b68f7c65a8573,52,52),(0x2b122532180c1960408d479,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3830 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3830

namespace W113Vega13.C00.N3831
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3831
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3831.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x592b34217a3b2423656,0x110101011200,[.raw 2 0x35ddd7f 6 0x13902013a02]⟩,⟨2,0x67b2cf8decd7f067d1a,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b02053d0a3b05370a3605330f300a250a23061d040e280c2817]⟩,⟨2,0x4ba31412980cc9c4522,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013c020c04]⟩,⟨2,0x24464cf4a2530001f1e,0x1100100111200,[.raw 2 0x17df57f 8 0x12b020c04013c02]⟩,⟨2,0xac97f00995921ad1f14,0x210010000111,[.raw 2 0x3df7fd5 30 0x136023c3d14370f350a300f2d02270a200a1d0e1312121411020d018c19]⟩,⟨2,0x88911c78101210ff760,0x1001010100211,[.raw 2 0x1f777f5 6 0x13a02013902]⟩,⟨2,0x2f2d6d1b3b79e356cc8,0x1110020000111,[.raw 2 0x15fffd5 25 0x136020c040a380a340530052d052b041d0219021802170f13]⟩,⟨2,0x471213499fe0b3c7100,0x11011000211,[.raw 2 0x3d75ff5 8 0x13c02012b020c04]⟩,⟨2,0x6e122f009416f6fce7e,0x1001010112000,[.raw 2 0x1f775ff 8 0x13d02012d020004]⟩,⟨2,0x6fa0fa07dc047b7f606,0x10120101100,[.raw 2 0x3ddf75f 19 0x134020a30052b022102190218040d140c0f0f]⟩,⟨2,0x30588ee86837e5828d6,0x1010120101100,[.raw 2 0x1ddf75f 25 0x13202053d05361430052b04210220021d04190418040d1915]⟩,⟨2,0x8f33fce583585ed2514,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020a3d0a3a053605350533052e041d041902131413]⟩,⟨2,0x397ba4d4b0b45963aba,0x1210101011001,[.raw 2 0x1dddd7d 10 0x1370201310130012b06]⟩,⟨2,0x2bed593d9ae884fde,0x201010100110,[.raw 2 0x3f777d7 10 0x1310130012b06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3831.length) := [(0x170e93b316eb0319a570,12,18),(0xe5738be3509fc9bfc20,12,26),(0x161c20b9e29761a941dc,13,54),(0x4991006fead729a6334,14,53),(0xec31f22b088a79a891a,14,61),(0x10c2040227886fbb9b6a,15,45),(0x50db1f70201ba30f1b4,16,45),(0x179b43d329d63865413e,16,46),(0x28e478ec42d2881b7e4,17,19),(0x2c7d4c7fe13912766ec,17,29),(0x40ad3c99eac41d61b58,17,43),(0x605a649398374cc390,17,45),(0x1211874fb621d5365fe0,17,51),(0x133262b317014e93608,18,22),(0x197708f053f098a1d04,18,24),(0x657025a1c38681f644c,18,29),(0x397f8ad94d818cfb9fa,18,49),(0x2bcf02914a2daf46f72,18,58),(0x1f746207eacb8c9d3b4,19,32),(0xdd796dd8d04fac63be,19,43),(0x1c12800d2e999b55ef46,20,45),(0x231ddff6de9de1fae80,21,29),(0x56122ed9e8f8e792ed4,21,48),(0x1051d49118a3666588a0,21,53),(0x1145ad296c7532064992,22,46),(0x160b29370d47bcca0a8e,22,48),(0xd4b35df3ebaf5fd3160,22,53),(0x406faca2701273aca86,22,55),(0x1f8a20cfc9e0ba63587c,22,58),(0x4ea2a2998fbb193b60a,22,59),(0x2766c8be214dc9f7734,23,29),(0x4f813f4ba0bb4d508c0,23,50),(0xcacd64e6d77b2fb92c4,23,52),(0x4721a492ccd608f66a08,24,34),(0x8ce83e91f333cebda,24,39),(0x56169f16c7911fe0f98,25,32),(0xb5b0e9717656020473c,25,35),(0xb3eff9f22fc7f1d2460,26,29),(0x65b90335b81aaf14a8,26,34),(0x145e48d8b45bd8105870,26,54),(0x23329071c7185f0ab680,26,61),(0x9eac088387f21e1a364,27,61),(0x61ec8e389469f03c3e0,28,29),(0x6a3592518f924632300,29,31),(0x486af9c09d7c0e59f4c,29,32),(0x46a377c86f89df5c096,29,48),(0x801356dfb2fff8e2bba,29,56),(0xf3a720ca41e447b4746,29,60),(0x1189432a297ebd29cf4e,31,54),(0xae75c3736028b6d7ec0,32,43),(0x471c5ad2e084ff40b0a,32,45),(0x761ccb7c10510800c32,32,53),(0x1d6ded0acda5e8133ace,33,45),(0x767d136d609f598d9b4,33,51),(0x1657da3d3ef2967aeef8,33,53),(0x3d32dda190d2981e772,33,54),(0x490b9d485bb77105672,33,61),(0xd58e34a3e32d3dec86,36,39),(0x3abd85fde2a3e8b5246,38,45),(0x4a87b56adfbd015719,38,53),(0x23e676ca798e91d80e1,38,61),(0x11eef58ae020e83096b,39,46),(0x35c8e28625be7587e9f,39,58),(0x17db4613ddac3de299c,39,60),(0x414f41507d72f2b1fd,40,58),(0x165ceba98f57859442,40,59),(0x7942aaf5c19d626449,41,45),(0x6fe0c2452a349fff04,42,52),(0x3cb614cbffbfc71cdd5,42,60),(0xf7c14f5a82c6864ba72,43,43),(0x103545048e69a8c220c5,46,48),(0x81102f51a384d7ece0c,46,59),(0x78499242f1c7cb45314,48,54),(0x374b54f506f335d7a207,52,52),(0x41787438ff34a48a964,52,60),(0xb228eb8a92559aaaaf9,54,54),(0xd34f9e06162dfff2d0e,55,55),(0xecfd205abadc48199ca,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3831 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3831

namespace W113Vega13.C00.N3832
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3832.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x4a475e366dbb7e32bed9d82,0x110101011200,[.raw 2 0x35ddd7f 6 0x13902013a02]⟩,⟨2,0x9887d563e0eed56c61c220,0x110101021100,[.raw 2 0x35ddf5f 17 0x13902053c0536021d0419021802160a0d]⟩,⟨2,0x76bc64a14646320d8a6e16,0x110101211000,[.raw 2 0x35ddd7f 19 0xa3c053b0534052c0620021d02190f0f013a02]⟩,⟨2,0x5a20afabd3a6f2d6a973dde,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b020a3c0a3b053605300525021d0215040e020d1913]⟩,⟨2,0x1c85b75a10c7e537299804a,0x1001010200111,[.raw 2 0x1f77fd5 19 0x13a020a3c053b0534052c0620021d02190f0f]⟩,⟨2,0x63c87839aa4adecdf58bdf6,0x110101001120,[.raw 2 0x35ddf5f 17 0x12d02053c0536021d0419021802160a0d]⟩,⟨2,0x3b77987e9399aa2c2e58e2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3c2e8b85a05f408459343f2,0x210010000111,[.raw 2 0x3df7fd5 28 0x1360201e13c01e13804280b2714215a1d141a141346126e1105d515]⟩,⟨2,0x208a0d916aa6c02568f642,0x1211011000011,[.raw 2 0x1d75ff5 23 0xa3c0a3b053605300525021d0215040e020d1913012b02]⟩,⟨2,0x11a26ace65a4d0b1d33bad6,0x1100100211000,[.raw 2 0x17dfd7f 17 0x13c02053405300220021d021a04150a0d]⟩,⟨2,0x116c62d949965c0a9ffda08,0x1011011002011,[.raw 2 0x1d75ff5 6 0x13b02012b02]⟩,⟨2,0x16386b3ca6a95d6cbb22e54,0x1001120111000,[.raw 2 0x1f5f57f 34 0x283c0a3b193832350a3405311e300128181d021926180a16081401911b0136020604]⟩,⟨2,0x2326a10bc6b0ae676c7f3b0,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13402053c053a053014230221041d02190211140c0f13]⟩,⟨2,0x33d5d8ff998e6a2147c2d8,0x211010000111,[.raw 2 0x3d77fd5 12 0x1310130012e06013c020604]⟩,⟨2,0x16e06febf29226d01bbb1c2,0x110021000111,[.raw 2 0x35fdfd5 34 0x136020604283c0a3b193832350a3405311e300128181d021926180a16081401911b]⟩,⟨2,0xf7084c4dd064ce78f3efec,0x210100011101,[.raw 2 0x3ddfd5d 12 0x12e02013c01310130020608]⟩,⟨2,0xd66885043d9c889019b2be,0x1001010120011,[.raw 2 0x1f777f5 17 0x53c0536021d0419021802160a0d013902]⟩,⟨2,0x3173e7137191fcf00151d06,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020204012c02]⟩,⟨2,0x116b945f30c665f0001bdba,0x1001010110021,[.raw 2 0x1f775fd 17 0x53c0536021d0419021802160a0d012d02]⟩,⟨2,0x34549fb44809dfada077c2,0x1101021010011,[.raw 2 0x177ddf5 19 0x53c0530022102190218020e020d0a0f013402]⟩,⟨2,0x760b7207ad862eb5a44a76,0x1101001210011,[.raw 2 0x177ddf5 23 0x53c053a053014230221041d02190211140c0f13013402]⟩,⟨2,0x435cdcec7cd532edaaae70,0x100121011001,[.raw 2 0x37ddd7d 12 0x1380130012e022408013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3832.length) := [(0x1aa4623aeed7dbb9ee39f5c,2,39),(0x53f696398de3a59bb1ef3b6,13,48),(0x413cd08889185da7eaf8c42,13,54),(0xb1486cb90c02f4294908508,13,59),(0x95364f5cc932aeff09082c,14,29),(0x37b0909c224434c79b614e6,14,48),(0x445569035423c2ad2dd8b1a,14,59),(0x2398d5a66ad4ef0d0d302a6,14,60),(0x23ef079c5c5c547f1d379a,16,46),(0x4fc1fa741aadd31e08b2150,17,29),(0xa0e4d9e7bdfc53786778dd6,17,60),(0x189812feede2a3b3b2f65f8,20,24),(0x5a6215f452fd03d626294c,20,31),(0x2335f3830bf8a43c4e18404,20,33),(0x42047b316e48a998efb6252,20,45),(0xe66e7eedda9c072bb98712,20,52),(0x3a1ae1a398834359326440,21,29),(0x5aa064822dd3cbe77aaa82,21,39),(0x1cdacefc6725076226adb86,21,52),(0x4a4a1e063b0bcb2053d86c4,22,22),(0x60c42e1155fb0b5791e000c,22,24),(0x31baec1097908c33fc6220,22,27),(0x68272b1caf455515de9f5f0,22,46),(0x6cc49e54cd22f019bee97aa,22,48),(0x70ff65dbbb2aa3106695734,23,29),(0x318c72da903b8ff17b551c6,23,49),(0x73ed6091051462bf580a5b4,23,52),(0x15e469801f3015e8074a4f6,23,60),(0x24a7cfa143cf291e6a59ae0,24,26),(0x7d36f3b1f492d821bda9f4,24,32),(0xac6feebf75b86ffdacabe6,24,51),(0x3ed155ef626cdb2aae7a1c4,25,25),(0xb77462e0c9acb2e309b24,25,38),(0x61b52308928596f451792,25,41),(0x1e7dad1b45e7762fc56c3c0,26,29),(0x905db1533c5c59936bd03c,26,47),(0x6b88eb295411fcab9fd01e,26,48),(0x99690be0990bc9114ecd58e,26,54),(0x1b21dcec971a3539cf51edf2,26,60),(0x63427b1612c38b4c19b6ed8,27,45),(0x1bcd7f048786254f32480,27,47),(0x1aff572d020de49ea3cb8c,29,31),(0x44ba7e4d8e490ded3d62ea0,29,32),(0x36bf1e9b27f4d5674ab58bc,29,33),(0xb17cf7de8de1da8cacc3ca2,31,46),(0xaba7e58dfd4593ca3749d0,31,54),(0xe7f55ca7e18b57898c677c,31,59),(0x315166d79edf41aadc7fca8,32,32),(0xc921c3596b1ca50889b3198,32,53),(0x6c35769cb571cd58c9a967a,33,59),(0x10ca33bd3f8f4da67b576606,33,60),(0xe3318d4d96a493afacc89e,35,42),(0x48be2ce5dc069007b67ec8,38,45),(0x37e100874a18d0be1375da,38,56),(0x11abe025fd398215b06e658,38,60),(0x1758410ee2626abd908efaf,39,45),(0x1983d7935358931ae5b05da,39,46),(0x33234f85451c2293843423,39,52),(0xb34728e8407cb77214faa8,39,58),(0x2baf10402e0a0b50a04097,40,51),(0x20068dd386c51444dc91c9,40,53),(0xdb250f3346ce63f2e8c39f,40,57),(0x435e5091dd7eaa8fa4294f,40,60),(0x3f6d8af12ef1b2ca09deb0,42,47),(0x15879fba7a2af04ce9a272,42,58),(0x1aa967958dcc20ae75ec13,42,60),(0x55b47e84b6fa2980bbaf572,48,54),(0x8ec894b84c5dae37f091d8c,52,52),(0x5eba6027c6c51ef9137a334,54,54),(0x56f480aa93474fdc8445a95,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3832 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3832

namespace W113Vega13.C00.N3833
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3833
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3833.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1e803,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,53878,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b024b391e382837143419330f2d142c0a250820121d06191c157319]⟩,⟨2,0x1f082,0x110020000111,[.raw 2 0x35fffd5 26 0x1360232383235192d032702260a21141d14191418281701c815]⟩,⟨2,0x2914f,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040139020604]⟩,⟨2,0x23206,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020a3905350531052e052b021d021a0419020d1413]⟩,⟨2,56799,0x110101002110,[.raw 2 0x35ddfd7 10 0x12d0201390138012e06]⟩,⟨2,42402,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013902]⟩,⟨2,3056,0x110101011120,[.raw 2 0x35ddd5f 8 0x12d020404013902]⟩,⟨2,88634,0x10120101100,[.raw 2 0x3ddf75f 19 0x134020a30052b022102190218040d140c0f0f]⟩,⟨2,23681,0x1101021010011,[.raw 2 0x177ddf5 19 0xa30052b022102190218040d140c0f0f013402]⟩,⟨2,74630,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,22863,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135020204]⟩,⟨2,27699,0x1011011200011,[.raw 2 0x1d75ff5 29 0x4b391e382837143419330f2d142c0a250820121d06191c157319012b02]⟩,⟨2,12984,0x1210101011001,[.raw 2 0x1dddd7d 10 0x1370201310130012b06]⟩,⟨2,29188,0x1011020100110,[.raw 2 0x1d7f7d7 12 0x1310201350130012e020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3833.length) := [(6976,0,0),(13670,0,1),(13991,0,2),(14597,0,3),(14071,0,4),(13369,0,5),(14255,0,6),(14060,0,7),(14114,0,8),(14501,0,9),(14156,0,10),(13712,0,11),(14453,0,12),(0x9f9f0,0,29),(6907,1,1),(13953,1,2),(13979,1,3),(14233,1,4),(14113,1,5),(14197,1,6),(13712,1,7),(13942,1,8),(14099,1,9),(13434,1,10),(14056,1,11),(13925,1,12),(6976,2,2),(13994,2,3),(13992,2,4),(13943,2,5),(13996,2,6),(13956,2,7),(13881,2,8),(0xf9541,2,9),(13938,2,10),(13897,2,11),(14118,2,12),(4710,2,40),(0x702bfc,2,57),(7312,3,3),(13410,3,4),(12895,3,5),(13870,3,6),(14690,3,7),(13967,3,8),(14579,3,9),(15396,3,10),(13263,3,11),(14938,3,12),(0xcbc83,3,46),(0x5aba8,3,54),(6870,4,4),(14370,4,5),(13512,4,6),(13847,4,7),(13799,4,8),(13396,4,9),(13996,4,10),(14055,4,11),(13509,4,12),(7829,5,5),(13824,5,6),(12815,5,7),(13913,5,8),(12897,5,9),(12390,5,10),(14643,5,11),(12429,5,12),(6799,6,6),(14213,6,7),(13875,6,8),(13814,6,9),(14599,6,10),(13653,6,11),(14096,6,12),(0x7943e,6,29),(7290,7,7),(14056,7,8),(14596,7,9),(14587,7,10),(13688,7,11),(14788,7,12),(6998,8,8),(13865,8,9),(14225,8,10),(13850,8,11),(13918,8,12),(7276,9,9),(15360,9,10),(13291,9,11),(14936,9,12),(0x2c79d,9,24),(0x182792,9,54),(7421,10,10),(13362,10,11),(15442,10,12),(7206,11,11),(13293,11,12),(7653,12,12),(0x1d3085,12,46),(0x1a6fa7,12,47),(0xeebc1,12,54),(0x44db8,15,45),(42317,17,24),(0x50b7f,17,45),(9182,17,47),(0x2e063,20,45),(0x27ca6,21,45),(91769,21,52),(0x3d976,21,53),(0x46c7c,22,45),(42071,22,53),(0x255ea,24,28),(14497,24,32),(3696,24,35),(0x549a8,24,52),(0x2a071,24,55),(13409,25,40),(43445,26,45),(0x80db6,27,45),(49543,29,33),(0x2c468,29,46),(0x44066,29,48),(19651,29,52),(44197,29,53),(90118,29,54),(0x2ac1e,29,55),(0x4066b,29,56),(0x8febf,32,45),(15510,32,57),(13667,33,40),(0x45174,33,45),(59175,33,57),(43720,35,43),(0xd14a4,35,46),(0x5747b,35,48),(0xac7a3,35,53),(0x62673,36,56),(84769,39,46),(46684,40,46),(6039,42,45),(15581,43,43),(0x20cccd,43,46),(0x21953,43,47),(0x69dd1,43,56),(21194,46,46),(0x43a2a,46,51),(0x1998d4,46,54),(0x7e6ac,46,55),(0x33774,46,57),(0x20362,47,48),(0x9d90e,48,49),(0x802b7,48,51),(0x22be9,50,52),(96024,51,53),(0x2c4e7,52,52),(91861,54,55),(22499,54,57),(0x11652b,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(43578,![2,-4,1,-2,-4,2,3,-1,4,2,1,-3,0]),(825,![7,-10,-13,11,-10,-40,-1,40,8,2,21,-4,13]),(48005,![2,-2,3,-1,-1,-1,0,1,-4,1,1,3,-2]),(705,![16,-8,-12,17,-10,26,14,-17,22,3,6,-40,-19]),(896,![14,-3,4,31,-9,-39,7,20,1,32,38,-21,40]),(52766,![4,1,-3,0,0,-2,3,0,-3,0,0,2,-3]),(533,![26,26,2,-29,-33,7,-36,16,-13,-28,40,-12,-9])]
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
theorem conclusion : AffineWireTree.Solves t3833 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3833

namespace W113Vega13.C00.N3834
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3834
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3834.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x267074f2200,0x110020000111,[.raw 2 0x35fffd5 10 0x1360201350209020606]⟩,⟨2,0x48a1739986a,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370131013006]⟩,⟨2,0x3be30295c06,0x110101010021,[.raw 2 0x35dddfd 21 0x538053705360535052d0220041d04190f11012f02]⟩,⟨2,0x4b6373d51fc,0x1001010101120,[.raw 2 0x1f7775f 21 0x12f020538053705360535052d0220041d04190f11]⟩,⟨2,0xc51fbbe8e4,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1370131013006012b02]⟩,⟨2,0x389b6a3cb5c,0x110021000111,[.raw 2 0x35fdfd5 10 0x1360206040135020904]⟩,⟨2,0xa5a4fadd78,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020204012c02]⟩,⟨2,0x40a79af302,0x110201000111,[.raw 2 0x35fdfd5 10 0x1380206040135020904]⟩,⟨2,0x1632aeb7498,0x1001210111000,[.raw 2 0x1f7757f 10 0x1350209040138020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3834.length) := [(0x124160d29278,0,35),(0x65767f2a6e5c,2,12),(0xa597423329b0,2,35),(0x42271d275b1a,2,45),(0x1e3a35078536,2,48),(0x5cc5e6dec9a8,2,53),(0x107b2bfa9ebe,2,56),(0x3211d2739518,3,52),(0x2427b8245dac,3,55),(0xc221f765d7a,4,56),(0x32458406c9c,6,25),(0x2fbb43a602d8,6,35),(0x2a661bd865fc,6,45),(0x461e9db8d7e,6,53),(0x63a7acec8d0,9,52),(0x1267104ab652,10,52),(0x25c00e37feb2,10,55),(0x88a6aab13e4,12,14),(0x1082ae95bb22,12,45),(0x6167988bcfa2,12,46),(0x2699174706a4,12,47),(0x239d8a2a0706,12,51),(0x6bfdf454110,13,55),(0x390a7aef016,13,56),(0x1576ffba708,14,14),(0x5f6021bfd20,14,29),(0xb276fe81f06,14,48),(0x155b446f6ee,14,51),(0x1f6a925c46,18,51),(0x2e575426ec,21,38),(0xf1fb625c2,21,39),(0x2129113b136,21,49),(0x32ae5898ef2,21,53),(0xc1fb423e08,22,35),(0xfe9b2a906e,22,51),(0x38e8b87ad44,22,52),(0xa5aaca44bf4,23,35),(0x70ee0c74d04,24,29),(0x92cd69f9e60,24,49),(0xcb5195f99e,24,50),(0xa3406f8ac2a,24,52),(0x88bb5aeb2dc,24,53),(0x9ef505e0422,24,55),(0x4eba936af44,25,29),(0x26a2d1356c,25,32),(0x398d44cb60,25,40),(0x1b29bb9de72,25,45),(0x9f17c471ea,25,48),(0x64e96e30374,25,53),(0x4b1526b6298,25,55),(0x338a91ad580,29,29),(0x1304ba0c400,29,32),(0xb45dfcb2304,29,36),(0x1b83d127748,29,53),(0x373c400bbae,29,54),(0x88fd09f62e,29,55),(0xdc5c499524,29,56),(0x323004e92d0,32,32),(0x10471923e16c,32,56),(0x1819666f6c,33,48),(0x484d3afa40e,33,53),(0x23a7aa3497a,33,55),(0x29f965a264e8,35,35),(0x396a73a693c2,35,46),(0x574cbd8258d2,35,47),(0xabc882a414,35,52),(0x2be1148cd4,38,46),(0x24ccb1439a7,43,46),(0x96cd04dce7,45,45),(0xbbd8ee409d3,45,54),(0x4c56d6754cb,45,55),(0x879f6150efa,45,56),(0x268639a48e1e,46,48),(0xf8827ce1684,46,53),(0x17cda1f86796,46,56),(0xbbaf6feebda,47,47),(0x23c34a81c9a1,48,51),(0xe6bd8a1bd03,49,56),(0xa4f015b7fe3,50,51),(0x73dcc2e8d47,51,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3834 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3834

namespace W113Vega13.C00.N3835
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3835
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3835.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xa9f4c71109c,0x110020000111,[.raw 2 0x35fffd5 10 0x1360201350209020606]⟩,⟨2,0x203eb15f766,0x110101011201,[.raw 2 0x35ddd7d 10 0x12e0206040137020c04]⟩,⟨2,0x1201304a9aa,0x1110101011201,[.raw 2 0x15ddd7d 10 0x12e020c020606013702]⟩,⟨2,0x3d7c92b2006,0x1010100210,[.raw 2 0x3f777f7 10 0x13702012e020c020606]⟩,⟨2,0x66734884086,0x1001010100210,[.raw 2 0x1f777f7 10 0x137020c04012e020604]⟩,⟨2,0xc67c3c0aa08,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x97323cf3c4,0x10120101100,[.raw 2 0x3ddf75f 19 0x134020a30052b022102190218040d140c0f0f]⟩,⟨2,0x2912d60cdc,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020204012c02]⟩,⟨2,0x79d819f35c8,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020a370a3505300a2e0a23041d041902161e0c0f13]⟩,⟨2,0x1077b9e88a0,0x120111100,[.raw 2 0x3fdf55f 14 0x1370135012e020608012c020c04]⟩,⟨2,0x2a38cf2a1c,0x1001121111000,[.raw 2 0x1f5d57f 10 0x1350209020606013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3835.length) := [(0x23f8a514a264,3,3),(0xab33b35d4e8,3,13),(0xe33b745ca10,3,29),(0x14485bf575f0,3,53),(0x24228c32f2d0,6,29),(0xe81330635d68,6,36),(0x7f24f89c5850,6,53),(0x8f555581990,10,23),(0xae8e6a95ef0,10,24),(0x3511497613a0,10,25),(0x45dea3ec988,12,13),(0x13cd314d265c,12,14),(0x203a728046f8,12,17),(0xbacbf465f38,12,26),(0x342cb7d31c52,12,47),(0x13529f94dbf8,12,49),(0x623dd7bf227e,12,54),(0x10f9b03af60,13,13),(0x6a445246810,13,29),(0x24f0edc058c,13,45),(0xf0fd9be7088,13,48),(0xa24f83e6c88,13,51),(0xe97b0c73e8,14,29),(0x1d06ec581adc,14,45),(0x268793d4cb0,14,48),(0x2a120a0e880,14,53),(0xa1b8824e728,14,54),(0x17b0dd14ffdc,16,46),(0x98fafe9000,17,50),(0xa661bed0630,17,55),(0x1820a8ba0a0,18,21),(0x6b97e95b238,18,32),(0x784663cf554,18,55),(0x1358e4960d70,20,45),(0xd49f29bc28,21,29),(0x3e9c176c4c0,21,35),(0x1030508f9cc,21,40),(0x733635f7060,21,52),(0x4517ced54c8,22,24),(0x7ac6f711d8,22,38),(0x8a06a0a93cc,22,45),(0x2ac88e6e664,22,53),(0xe4ee021920,23,29),(0x763a63790cc,23,45),(0xc6023fb1708,24,29),(0xba879be8e8,24,40),(0x268406fd524,24,45),(0xde6941347cc,24,50),(0x55d96d58bf0,24,51),(0x4415ae54bac,24,52),(0x1114b0b74e10,24,53),(0x3d3132a000,29,29),(0xde6fad658,29,33),(0xcb07c3d03cc,29,45),(0xcb2acc30468,29,46),(0x21b34147200,32,32),(0x13706ae03998,32,35),(0x280123213b70,32,36),(0x30abe74f4e8,32,52),(0x2af7467ab8,33,40),(0xd32e3905204,33,53),(0x63665ecdab18,34,46),(0x7a7af9bf3eb8,35,46),(0x2710347b6eb4,35,55),(0xe7c4e1b380,38,45),(0x450b457950,39,46),(0x277a37f8c36,39,55),(0x595ef0db40,40,45),(0x13cc3edf0e8,40,46),(0x68abf2b5e8,43,46),(0x22377c6ce6b8,45,45),(0x54df6ca02b3e,45,46),(0x9fc3cea2f9e,45,50),(0x924efc0d52e,45,52),(0x2e42928af432,46,48),(0x174b6d1712de,46,53),(0x1980fd94d2e2,46,54),(0x7440855abfb,47,47),(0x71543098508,48,51),(0x35a022282d53,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3835 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3835

namespace W113Vega13.C00.N3839
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3839
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3839.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x14a45d7945261f9dd6cb0a,0x120101011000,[.raw 2 0x37ddd7f 8 0x139020131020004]⟩,⟨2,0x211c71b9477d4e6d8a0e4c,0x110101012000,[.raw 2 0x35dddff 8 0x13902012f020004]⟩,⟨2,0x3c40c8e4a4a3e00f284b16,0x210101011000,[.raw 2 0x3dddd7f 12 0x1390201300222020c020208]⟩,⟨2,0x3cf3b3abe78221b77213a2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5495ef5a19cf949784dac,0x110101012001,[.raw 2 0x35dddfd 8 0x139020004012f02]⟩,⟨2,0xf82eae7a4ab9e836190a,0x1021010100111,[.raw 2 0x1f777d5 8 0x131020004013902]⟩,⟨2,0xd201cca8b393955c8b150,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x59b471f7a4adb22cd9960,0x1001010102111,[.raw 2 0x1f777d5 8 0x12f020004013902]⟩,⟨2,0xdf30ed86a68d526540f2c,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020139020004]⟩,⟨2,0xa17867ce2f0282a83b84c,0x110100021101,[.raw 2 0x35dff5d 21 0x12e020a390a310530052d052b081902180a0c0f11]⟩,⟨2,0x85e715a819bc13b833870,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13702012c022404]⟩,⟨2,0x18c8f09dd3b6bd96b07e,0x1002101111000,[.raw 2 0x1fdd57f 10 0x1360201310130012e06]⟩,⟨2,0x4852c389ffeecb61f14c4,0x10120101100,[.raw 2 0x3ddf75f 19 0x134020a30052b022102190218040d140c0f0f]⟩,⟨2,0x2e7d35ac484535e8d63c4,0x102101011001,[.raw 2 0x37ddd7d 10 0x1360130012e06013102]⟩,⟨2,0x11d13b9b2f66f57ac574ec,0x1010120101100,[.raw 2 0x1ddf75f 23 0x13202053805330f30052e052b021d04190218020d0f13]⟩,⟨2,0x412ea2177d8389a515e92,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013702]⟩,⟨2,0x98be7df6b690ffa416a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0xf332b9c1fd9e8f29c0b24,0x112010000111,[.raw 2 0x35f7fd5 10 0x1310130012e06013602]⟩,⟨2,0x10a15f368c8ab757fae0ac,0x111021000011,[.raw 2 0x357dff5 8 0x12c020137022404]⟩,⟨2,0x13ad23da573ea2daff75e,0x1012010100110,[.raw 2 0x1df77d7 10 0x1310201360130012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3839.length) := [(0x535fa32fabbefcab3425e,0,41),(0xccc88e179dfec0c4933804,12,13),(0x343de75b9137f882aa7aa,12,40),(0x5c5edb4e48e0e71f76c892,13,48),(0x20046304311cdc07bb47f4,14,14),(0x58194fc2ba3bedb46a484,14,22),(0x34be3f17f135d1fefc90b8,14,45),(0xb7a1dcdca7c5b5df11498,14,51),(0x5ab87216fbaab1fc19dd68,15,48),(0x1fe330f93286b1c89efa38,16,26),(0x1015245c155b37444d577e,16,45),(0xaa6672d6a88b1c39070088,16,46),(0x6b2d339bc407b5ab954310,16,47),(0xf14c1fd68a83803b7120c,17,19),(0x22935b24d45ab93c4d46e4,17,43),(0x1269c9c78a08a1ba49b7bc,18,25),(0x568c1028ccd8a8f0087f78,18,46),(0x3d023cd0637d1fe1c3fbe4,18,49),(0xdcacf74330e1ae001f3e4,19,26),(0x135edf0c355f30ec71d6bc,19,33),(0x220a5b0a9c6f176c453bf4,19,43),(0x594a3018c66d5ba322ddea,20,47),(0x4b5b727d583ecce646816,21,42),(0x142f475969929ecfd554c8,21,43),(0x1862e7b8dfee490817fd28,21,48),(0x250c06750f0126fae80aac,22,24),(0xfaceff7d82b5694df644c,22,29),(0x886e12aed0781c16121096,22,46),(0x789f3183d1fcff6c4498c,22,48),(0x1c0060d530ff0ceffbc1b4,23,43),(0x279e9ae42aefd42b2df050,23,49),(0x11a6cf5d5c9aea6b4305d0,24,29),(0x2d18dfcf91c86d740a7374,24,35),(0x5db8578eaff1c250d678dc,24,54),(0x2e36f09b6eb7e3bc29b258,25,43),(0x146e1fb4b8f68cd92d4a76,25,53),(0xd4114b49295e7dd5f4d58,26,26),(0x3424f348059ebca0a19b8c,26,34),(0x1f0be2a38fcc8c5618d072,26,43),(0x9e0f8356759399dd25191e,26,48),(0x67898d03f30d1a09b64ff4,26,53),(0x25640f1fcb98e76177d070,29,31),(0x266c3058edd7f1da51de,29,39),(0x1d4274412ff4abdaa488a4,29,47),(0x9c59020bb3c8d0a90553f8,29,48),(0x307cfc0daca60d7e800918,30,36),(0x7362fa7dd1a3a0f001bf8,31,36),(0x2a4fd6d433adea9eef6444,31,46),(0x5e6698ca09498f7bfac8d4,32,43),(0x2bef47b85b8321e7c1c84,32,48),(0x5c0a73a43b3c236ce6a4bc,33,36),(0x2038d230506442e696d3c0,33,53),(0x92013d2442c25289bf344,35,42),(0x24bc0f1e54c23c9d44a440,36,38),(0x96456a4fa86d5d937f84,36,39),(0x1831547978afb200f12aba,36,41),(0x809faa9aeabc9fdac882a,36,42),(0xcb7994e81d765590f4a33,38,48),(0x5801af128f0afa1902350,38,57),(0x5b491ba3506077492d2a6,39,46),(0x67d47aefb05715502436a,39,49),(0x606f92da10b66d15b0956,40,46),(0x4f1528bc30dd77347d886,41,45),(0x2e1b3c6d3656854b6c9c1,41,46),(0x2897249b91d68554da027,41,47),(0x5a360761e65e52ea327eb,41,48),(0x130f966277625f627891df,41,54),(0x1724fd22cdb8e769959e7,42,43),(0x5f6c3c7ad0b8101b0e4b6,42,45),(0x92604b1e76ab1d1b1a11a,42,52),(0x11eabf5f05a39c39601eb,48,49),(0x45cfab73fe2fee9914779d,52,52)]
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
theorem conclusion : AffineWireTree.Solves t3839 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3839

namespace W113Vega13.C00.N3840
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3840
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3840.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x31565,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,52740,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,75035,0x110010002111,[.raw 2 0x35f7fd5 10 0x1330130012e06013602]⟩,⟨2,0x40d54,0x110101011200,[.raw 2 0x35ddd7f 6 0x13802013902]⟩,⟨2,16576,0x1011010200110,[.raw 2 0x1d77fd7 14 0x1310201360130012e022402230a]⟩,⟨2,0x25093,0x112010000111,[.raw 2 0x35f7fd5 10 0x1310130012e06013602]⟩,⟨2,32283,0x10120101100,[.raw 2 0x3ddf75f 19 0x134020a30052b022102190218040d140c0f0f]⟩,⟨2,85271,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390138013506012c02]⟩,⟨2,2095,0x100101211001,[.raw 2 0x37ddd7d 14 0x1360130012e022402230a013102]⟩,⟨2,0x18fa2,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13402053905360a300a2b1e230221061d0219320c1413]⟩,⟨2,14352,0x1001010100211,[.raw 2 0x1f777f5 6 0x13902013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3840.length) := [(2613,0,0),(5485,0,1),(5350,0,2),(5275,0,3),(5561,0,4),(5487,0,5),(5426,0,6),(5194,0,7),(5262,0,8),(5170,0,9),(5268,0,10),(5513,0,11),(5272,0,12),(78706,0,29),(2403,1,1),(5703,1,2),(5074,1,3),(4924,1,4),(4926,1,5),(5631,1,6),(6321,1,7),(5459,1,8),(5299,1,9),(6371,1,10),(4736,1,11),(5693,1,12),(2836,2,2),(5738,2,3),(5189,2,4),(5462,2,5),(4751,2,6),(5923,2,7),(4807,2,8),(5243,2,9),(5759,2,10),(5102,2,11),(5443,2,12),(1966,3,3),(5396,3,4),(6176,3,5),(5574,3,6),(5085,3,7),(5556,3,8),(4398,3,9),(5610,3,10),(5343,3,11),(5159,3,12),(0x126717,3,29),(0x1149a1,3,46),(2597,4,4),(4858,4,5),(5853,4,6),(5327,4,7),(6001,4,8),(5949,4,9),(5279,4,10),(5248,4,11),(5539,4,12),(0x3e1614,4,45),(2115,5,5),(5497,5,6),(6592,5,7),(5315,5,8),(5900,5,9),(6432,5,10),(4783,5,11),(5834,5,12),(2843,6,6),(4258,6,7),(5746,6,8),(5907,6,9),(4100,6,10),(6023,6,11),(5166,6,12),(2370,7,7),(4949,7,8),(4667,7,9),(4901,7,10),(5566,7,11),(4926,7,12),(2574,8,8),(5373,8,9),(4876,8,10),(5917,8,11),(5249,8,12),(2329,9,9),(5010,9,10),(5845,9,11),(5065,9,12),(2445,10,10),(5569,10,11),(5025,10,12),(2612,11,11),(5612,11,12),(2570,12,12),(40844,12,22),(0x202eba,12,47),(0x11dfa7,12,51),(0x201fb,13,46),(0x3937c,14,45),(88354,14,48),(0xf63b7,16,46),(0x1f907,17,45),(23573,18,46),(0x7306b,21,45),(0x1b450,22,46),(0x3b890,22,47),(96125,22,51),(0x4f716,24,35),(32022,25,29),(26958,25,40),(19931,25,45),(0x97c23,25,53),(34301,26,29),(0x4cb72,26,34),(0x2bf2d,26,45),(0x621c4,26,48),(33519,27,45),(0x20833,29,33),(0x3884a,29,48),(0x3f532,29,52),(0x51a64,29,53),(0x3d533,29,54),(0x3bb3e,29,56),(0x3339a,30,45),(49150,31,46),(0x27235,33,34),(76824,33,48),(0xb9d4b,33,53),(0xa5589,34,52),(0x48267b,34,57),(0x3c899,35,36),(0xf69bb,35,43),(0x9f368,35,45),(0x11dc75,35,46),(0x989d7,35,53),(0x1c0e49,35,56),(3400,36,40),(0x99ebe,36,43),(3250,36,46),(0x84c9c,36,56),(25940,40,46),(9092,40,57),(36082,42,45),(60204,43,43),(0x9d6d2,43,45),(0x94e5b,43,48),(0xa4f99,43,53),(0x19dd07,43,54),(0x92749,45,49),(0x828fa,46,46),(0x509c6,46,48),(0x6fe5b,47,50),(10417,48,48),(0x6cb34,48,49),(0x164561,48,51),(60107,48,56),(0x4c104,49,53),(0x1fe14,49,54),(0x9d6da,50,51),(0xdddfd,51,53),(0xd7503,52,52),(40303,52,53),(0x6e94f,52,54),(0x1c7454,53,54),(0xaabd0,53,55),(0x74560,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(619,![15,-2,16,-9,-32,9,-15,-14,40,23,-13,-15,1]),(828,![6,-27,-3,16,-14,-40,19,36,10,21,31,-19,17]),(760,![2,18,-8,40,0,-9,-17,-2,-8,23,-16,5,1]),(695,![4,-16,-28,-5,20,-15,40,-25,21,18,-28,18,0])]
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
theorem conclusion : AffineWireTree.Solves t3840 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3840

namespace W113Vega13.C00.N3841
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3841
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3841.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1d8a2664a99be70d2,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040138020604]⟩,⟨2,0x1d6ae3d9a92bb5148,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x132db7555e19d8e2c,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020138020a020606]⟩,⟨2,0x47b527fee7a0179ca,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x56b70162188aa6b8,0x10120101100,[.raw 2 0x3ddf75f 19 0x134020a30052b022102190218040d140c0f0f]⟩,⟨2,0x1128d89c1830bfc9c,0x10110201100,[.raw 2 0x3dd7f5f 23 0x1340205380530052b14230221041d021902111e0c0f13]⟩,⟨2,0x181e23e6c91fab1ac,0x110010002111,[.raw 2 0x35f7fd5 10 0x1330130012e06013602]⟩,⟨2,0x260baaa9869feded0,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013802]⟩,⟨2,0x2dc4688b75622482,0x1011010200110,[.raw 2 0x1d77fd7 14 0x1310201360130012e022402230a]⟩,⟨2,0xff82462915b6f9b6,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13702012c022404]⟩,⟨2,0x13932b3191ed0a6a4,0x112010000111,[.raw 2 0x35f7fd5 10 0x1310130012e06013602]⟩,⟨2,0x1b695263a2abc9756,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x88ebe129b5e7ae20,0x100101211001,[.raw 2 0x37ddd7d 14 0x1360130012e022402230a013102]⟩,⟨2,0x248c3831d8229f3d4,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13802012a012901280127012614214620141a01af11]⟩,⟨2,0x2e1e3b7781e04ab8,0x101021010011,[.raw 2 0x377ddf5 8 0x130020404013202]⟩,⟨2,0x915676e1c312774,0x102101011001,[.raw 2 0x37ddd7d 10 0x1360130012e06013102]⟩,⟨2,0x6348beae4dda41dc,0x1011011200011,[.raw 2 0x1d75ff5 10 0x138020a020606012b02]⟩,⟨2,0x15ce025edce2624f4,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020a3805350531052e052b021d021a0419020d1413]⟩,⟨2,0x12ea07d9a96150bac,0x110210000111,[.raw 2 0x35f7fd5 12 0x1310130012e022408013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3841.length) := [(0xd6da65aec56672c8,2,39),(0xdd3035f6dfbc22b88,3,13),(0x71b8878ff5489d0b0,12,26),(0x763340b3f51d41c2,12,38),(0x10baba830dfaadce4,13,46),(0x683d3ec9ec1b4af32,13,51),(0xf74024ec32bf77c0,13,55),(0x1f92e0e912141f660,14,14),(0x19742e99320635a60,14,22),(0x2f9772323a644ad80,14,48),(0xca739113a82638f5c,14,56),(0x103cd9d8ce39dd59bc,16,46),(0x15eee7abaef314fe8,16,51),(0xeead7609d60f04ae,16,55),(0x19387e6eb51cf6684,17,43),(0x1353659605b693bc,18,29),(0x22dae40e16f2a1b8c,19,43),(0x3e38dad72073a88e2,20,45),(0x17a3ff32144599304,21,45),(0x7b13370258e53af88,21,52),(0x35911c2ba38bc3478,21,56),(0x78253ff444c617df4,22,46),(0x9846f16354feb2f7a,22,48),(0x1bb25dd2f1458be90,23,29),(0x2b06913bb4bd06f66,23,45),(0x38c57a34d759a483e,24,50),(0x8100d86a6dadf5b88,24,54),(0x453ee6bf0f28cbdca,24,56),(0x4be880da21810a90,25,40),(0x86144da3bcb23ee68,25,53),(0x20c94f815c7bc2f0,25,54),(0x142922df53cff32534,25,56),(0xf48aae4882d73fb8,26,29),(0xdc3597a5676271e8a,26,45),(0x8cdec054f054ee5c8,26,46),(0xa860af6e4260e17de,26,53),(0xc129a50ffc49ec0c8,26,56),(0x7054634fee89d5bc,28,45),(0xa1afe939321b05fc,29,31),(0xafb0795a04aeb770,29,33),(0x3d381b3a0f4a9ff0,29,36),(0x5ab25c1261e8d6c7a,29,53),(0x3c835105218ebf64c,30,45),(0x3c835105218ebf64c,31,46),(0x517979d1975944528,32,54),(0x7e251e9dffccee454,32,56),(0xb2c5d9f9e829138,33,39),(0x22162282f6d202516,33,45),(0x11dfcd4306a4d9ef2,33,53),(0x3e062b98d980edc30,33,56),(0xcd9d20ab0fd3216,36,42),(0x3f200a0d13ad3dbb2,36,54),(0x9fc6dbcb4552b45f,38,45),(0x997156fbc8311c00,38,54),(0x7bf83860fb1e9b1,39,45),(0x540759cecd150463,39,46),(0x4c61b994da55ccd9,39,51),(0x2c02576f4ced21,39,55),(0xd7d8bbd8e068423e,40,46),(0x51dfab2906d9317f,40,55),(0x1b8bb5db2c4d8cb7,41,45),(0x10bc24be2aaff8a78,42,45),(0x5c73a10d81b4f5,42,56),(0x11499462cbdc7785f9,43,43),(0xe2f5ef2e67274756,43,49),(0x898ef6b66e1215e41,47,49),(0x50b39ddb6fa47143f,47,51),(0xfd64aa98c15422545,49,56),(0x8d9e7f7b3c498043d,50,52),(0xb0b10521489838f59,51,53),(0xec6d6220c540711e6,52,52),(0x36725708f51ba4c54,53,54)]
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
theorem conclusion : AffineWireTree.Solves t3841 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3841

namespace W113Vega13.C00.N3842
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3842
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3842.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xfeff8881f02321fc,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020204012c02]⟩,⟨2,0x15846269e2b037a12,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1b8885771521e79c,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b024b37193632331931192c042801270a1d28191416281501e117]⟩,⟨2,0x8dd7e5de61e34e44,0x110010002111,[.raw 2 0x35f7fd5 10 0x1330130012e06013602]⟩,⟨2,0x4839c78c6bb35f04,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013702]⟩,⟨2,0x439e7c79587f4a50,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0xa78f70aa9285de10,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020137020404]⟩,⟨2,0xbdd5529008c9ba84,0x110101010021,[.raw 2 0x35dddfd 8 0x137020404012f02]⟩,⟨2,0xd31446cfd4b98ca,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135020204]⟩,⟨2,0xfc9610b1463731f6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x96e5e4cf99680fe0,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0xa43a0e5ae7af860c,0x110101000021,[.raw 2 0x35ddffd 8 0x13702012f020404]⟩,⟨2,0x37b0105ce2c48fb8,0x1002101111000,[.raw 2 0x1fdd57f 10 0x1360201310130012e06]⟩,⟨2,0x63bf3afca7c1b0c,0x112010000111,[.raw 2 0x35f7fd5 10 0x1310130012e06013602]⟩,⟨2,0x6878b5a84d59ac4,0x100101211001,[.raw 2 0x37ddd7d 23 0x137013601350130012e012b0223020602000213013102]⟩,⟨2,0x6acd81231f2a6a,0x110100012101,[.raw 2 0x35dfddd 10 0x12e0201360133013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3842.length) := [(0x1e1b5c08bfa854c1c,2,18),(0x23c1ddc37c590930,2,39),(0x17c450f7596e8b20,2,42),(0xa8ad47db4422a6754,2,55),(0x7b0fcf9811fe35f4,3,33),(0x7fbd5fb200868b1c,6,22),(0x458c76a926d969fcc,12,26),(0xeab02f5e0d026130,13,13),(0x928a6bec5285011c,13,14),(0x19b7f5cb1d53f9850,13,53),(0x72d57e80c381e312,13,54),(0x8171985e06056ae8,14,14),(0x1285f41d431ddc678,14,22),(0x103a1718f5cd40a5a,14,45),(0x2a896da58aae40aba,14,48),(0x258a430537ceade0,14,51),(0x6358e01b5d8d55da,16,46),(0xc55dc43714235b1c,17,35),(0x2b79106db637b4b8,17,51),(0xab5b4d4d30909d00,18,45),(0x4cae4ef9dd57f76c,18,46),(0x1441714ce2f28b8ec,18,51),(0x473e5174ae6927e4,21,32),(0x13509b047837f861c,21,48),(0x142d783a1489b6e18,21,52),(0xdd407c8ceac672f4,22,32),(0x29a5a494e66dbe68e,22,48),(0x1ac2fb4fd0b63c906,22,51),(0xd18854ac6be60ab6,23,46),(0xb2da83abdb8b122e,23,48),(0xf7b1ba3a7b89c460,23,51),(0x2e8d21e35cf9b22,24,40),(0x7146cf517c323c28,24,49),(0x7104bb47f8b6e25e,24,50),(0x325dbc9f92ed1d1c,24,52),(0xcfab5abdf3591640,24,53),(0x32c869b8b04972d3c,24,55),(0x91599b3ec1453d0c,25,28),(0xa8ffc4eeb303ebb8,25,29),(0x1ed44cc456121658,25,32),(0x796b5474dc07b3a,25,38),(0xe0ebe1a0881ddf26,25,45),(0x27cb3f54209248402,25,46),(0x208573c3ac340b5b4,25,52),(0x393b9c79575934626,25,54),(0x1c34de4e51bb3ad38,25,55),(0xb422653aa5a43fbcc,26,35),(0x942ee1d48a31a354,26,46),(0xe852938dc9705e6,26,51),(0x2e0ccb06784853648,26,53),(0x18f55be65e39f3f7e,26,54),(0x5786421bb752084e,28,48),(0x9006f885e683bc3c,29,52),(0x25e23fd4baa53e8e2,29,53),(0x3464ec33732930eda,29,55),(0x6b6910e92fc87c08,31,45),(0x26d34d86d9badb1ac,31,51),(0x5509df3d95fb7a8d4,32,43),(0x1292bb49494a2b83a,32,47),(0x676120734dfd63d6,32,52),(0x5e11552091cd16604,32,55),(0x248a97b67c72b1328,33,46),(0x173ab2c386e49a596,33,55),(0x4bc9f82a2386bbd5,38,52),(0xd0fa5b0decf54913,38,54),(0x330854304d30bfd3,39,46),(0x6051bc6513155533,40,46),(0xae66b2363bcd0a3,40,51),(0xacd56ad5b54c5b3,42,49),(0x27602141e711d0132,48,48),(0x4b4c97ad4a50f43a9,48,54),(0x30adc1d6f9e832ec,50,51),(0x269da7e02747f7d54,51,51),(0x2610ebdc4da68c436,52,52),(0x2247570ea67681bf,52,54)]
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
theorem conclusion : AffineWireTree.Solves t3842 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3842

namespace W113Vega13.C00.N3846
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3846
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3846.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3e41335f534e98,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x76eee95f44ab4,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b020a370f361e242823061d0a15040d140c2311]⟩,⟨2,0x2da933ea3fec60,0x1001210111000,[.raw 2 0x1f7757f 10 0x1360204040135022404]⟩,⟨2,0x12b1fcd8983ea0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1729033c52fba4,0x1011011200011,[.raw 2 0x1d75ff5 21 0xa370f361e242823061d0a15040d140c2311012b02]⟩,⟨2,0xdad56882553ac,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xb2161b63b1774,0x10120101100,[.raw 2 0x3ddf75f 19 0x134020a30052b022102190218040d140c0f0f]⟩,⟨2,0x1d6d26c5b07f58,0x110201000111,[.raw 2 0x35fdfd5 10 0x1350224040136020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3846.length) := [(0x280fc4b9b165ac4,6,56),(0x95964885f78ba0,12,13),(0x40c69ea2173c00,12,24),(0x255a0878d34c30,13,13),(0x411986a6f3a9d0,13,24),(0x2df16148b20098,13,46),(0x2bf99544fb82dc,13,51),(0x2fc26acedce8b4,13,54),(0x64ea40c7ef5888,13,55),(0x7078b54f88c0b4,14,48),(0x74ccff5fe488a6,14,56),(0x18ae0d98d5dbf0,16,46),(0x92876144eefc4,20,51),(0x5a8c3c46120c00,21,36),(0x835ca2b0b0198,21,45),(0x2572710e01812a,21,55),(0x689f14e2144b88,22,36),(0x317ac62094934,22,51),(0xba62c27957b28,24,29),(0x130463e4c4651c0,24,35),(0x1dd5dc3f6f877c,24,49),(0x66f5f00c62f92c,24,53),(0x1848602e74b71ac,24,54),(0x3f538e4483e070,25,29),(0x10c5ed38200198,25,32),(0x3a5724081049c0,25,35),(0x6904263db91830,25,52),(0x93fbbf1a563dee,25,53),(0x79889fb7fbe894,25,54),(0x6f4182d68e2c7c,25,56),(0x392272507db310,26,51),(0x44d5003a177100,28,36),(0x1431ac4bb7ed70,29,33),(0x667a612530770,29,36),(0x3ae263f4657550,29,43),(0x5f5deee8c1e,29,46),(0x4f0ee486f3688,29,52),(0xa9c0ed23149da,29,55),(0x4405cd5fbcf4f0,31,51),(0xb80494764ca,31,56),(0x14e569125544a8,32,32),(0x94f17214673a38,32,36),(0x1bd390407bcff4,32,43),(0x7a93d714f3968,32,45),(0x2aa35ea32f1f14,32,55),(0xb56601939b9a0,32,56),(0xdf972f8ecdd0e0,33,36),(0x571266d58ec92a,33,53),(0x7ebe9ffb1c12a8,33,54),(0x52bf1b6df5cc20,33,56),(0x3150efc4de2f48,34,46),(0xd997c1bff81680,35,36),(0xf376e81cbd2f44,35,43),(0x14c05aabe9c6ad8,35,56),(0x2d2c50bc806e0,36,42),(0x4222b72ab6e8ec,36,51),(0x8c1ad0199e628c,36,52),(0xa7646565f2550e,36,55),(0xae34a7cafb53ce,36,56),(0x624ed81f5bcea,40,55),(0x1338c72c67464,41,55),(0x60c0e045822ea8,43,43),(0x51255eeb999be6,43,54),(0x4de2d5ec5119f7,43,56),(0x5af80a1d4b14c1,44,55),(0x95e03de0cdca,45,52),(0x86488b1b17f933,45,53),(0x48eb495933708f,46,46),(0x5d6db92895a982,46,48),(0x9c7e3df13e022,46,49),(0x23d06498ad0fcf,46,51),(0x8512114270d349,46,54),(0x65816a831df8a1,46,56),(0x112818b6bba96,48,50),(0x1aa166cde7bb30,48,53),(0xa6402f13b5824e,48,54),(0xb7af9e9decdd0,51,51),(0x7be89bcfafc984,51,54),(0x82df6284ee60d,51,55),(0x214ad77f10f474,51,56),(0x6e101e8b1aa658,52,52),(0x16f0e4495a41b06,52,53),(0xc73df6bf83d5fe,53,53),(0x20c570a23bcfb0,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3846 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3846

namespace W113Vega13.C00.N3848
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3848.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3bb5e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,84545,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b020a370f361e242823061d0a15040d140c2311]⟩,⟨2,0x232ca,0x110201000111,[.raw 2 0x35fdfd5 25 0x13502240405390f360533052e052b021d04190218020d0f13]⟩,⟨2,0x1afc2,0x110020001111,[.raw 2 0x35fff55 23 0x1330130012e06053805360220021d041902180a0c0a0f]⟩,⟨2,0x1e45b,0x1001210111000,[.raw 2 0x1f7757f 25 0x5390f360533052e052b021d04190218020d0f130135022404]⟩,⟨2,0x1a9d8,0x210101011100,[.raw 2 0x3dddd5f 10 0x1390201300222020c06]⟩,⟨2,6104,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,28900,0x10110201100,[.raw 2 0x3dd7f5f 27 0x1340205350a30052f0f2b28230221081d061902130212460c2317]⟩,⟨2,46396,0x1011011200011,[.raw 2 0x1d75ff5 21 0xa370f361e242823061d0a15040d140c2311012b02]⟩,⟨2,0x18de9,0x1010020101110,[.raw 2 0x1dff757 33 0x133020a39643805360196306e2e0a2b02283224201d301934181212040d01cd1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3848.length) := [(14275,0,0),(28473,0,1),(28475,0,2),(28637,0,3),(28606,0,4),(28647,0,5),(28657,0,6),(28545,0,7),(28613,0,8),(28444,0,9),(28600,0,10),(28433,0,11),(28526,0,12),(0x3f60b,0,36),(14383,1,1),(28918,1,2),(28356,1,3),(28425,1,4),(28222,1,5),(28152,1,6),(28658,1,7),(28297,1,8),(28940,1,9),(28331,1,10),(29002,1,11),(28803,1,12),(14618,2,2),(28204,2,3),(28365,2,4),(27900,2,5),(27792,2,6),(28739,2,7),(28102,2,8),(29347,2,9),(28167,2,10),(29496,2,11),(28989,2,12),(0x81c09,2,54),(14356,3,3),(28657,3,4),(28866,3,5),(28958,3,6),(28465,3,7),(28782,3,8),(28227,3,9),(28733,3,10),(28090,3,11),(0x1d4ca3,3,12),(0xc4cbe,3,48),(14303,4,4),(28749,4,5),(28789,4,6),(28519,4,7),(28694,4,8),(28331,4,9),(28706,4,10),(28273,4,11),(28408,4,12),(14555,5,5),(29296,5,6),(28432,5,7),(28927,5,8),(27876,5,9),(28876,5,10),(27693,5,11),(28167,5,12),(14731,6,6),(28394,6,7),(29043,6,8),(27696,6,9),(28985,6,10),(27468,6,11),(28092,6,12),(0xba473,6,43),(14270,7,7),(28461,7,8),(28659,7,9),(28471,7,10),(28760,7,11),(28619,7,12),(14423,8,8),(28116,8,9),(28805,8,10),(28002,8,11),(28304,8,12),(14633,9,9),(28159,9,10),(29584,9,11),(28962,9,12),(14387,10,10),(28043,10,11),(28306,10,12),(14913,11,11),(29113,11,12),(14378,12,12),(0x8cfb8,12,13),(0x59c97,12,25),(0x1ea91,12,26),(0x385d0,12,29),(0xf1112,12,33),(0x1ea6d7,12,47),(0x11e28f,12,48),(0xe89b9,12,55),(0x11dbdf,12,57),(0x1f166,13,25),(0x5b050,13,46),(0x46754,13,54),(34366,13,55),(0x50ba3,15,54),(0x588fb,16,46),(0x2e4b9,17,54),(0x1e0d1,18,43),(47027,19,48),(0x20891,21,54),(71652,22,36),(43031,23,54),(0x50078,24,29),(0x131eec,24,35),(0x85704,24,51),(0x10e353,24,54),(0x642c2,25,29),(0x124339,25,35),(0x60748,25,36),(35517,25,46),(0x1a23e,25,51),(0xdd752,25,54),(49484,26,54),(0x197cb,29,33),(0x89584,29,36),(0x3daab,29,46),(0x559a7,29,48),(0x6ca54,29,53),(0x3ef41,29,55),(0xa3a65,29,57),(10590,32,54),(76848,33,35),(0x47cf7,33,51),(0x22bf92,34,45),(0x7b443,34,47),(0x198b1f,35,36),(0x217b31,35,43),(0x175bff,35,46),(0x1fc64,35,48),(0x26cc9,35,54),(0x21f2e0,35,55),(0x20ea69,36,36),(0x107a89,36,53),(0x3fb2c,36,55),(25868,40,46),(0x12af20,43,46),(0x52ac1,43,53),(0x336a7,43,56),(0x3c36a,43,57),(45697,45,46),(16906,45,48),(0x67a30,45,56),(0xa0684,46,48),(0xd63d4,46,54),(61744,46,56),(0x83652,47,48),(0x3551b,47,53),(0xe8553,47,56),(0x1e757,48,48),(0x3f9aa,48,51),(60100,48,53),(0xcf3a4,51,53),(0x16b9f8,54,57),(0xb65a4,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(75611,![3,1,2,-3,-4,3,-2,-3,2,1,0,-2,-2]),(881,![4,-15,-30,14,9,27,34,-6,18,-31,16,-40,-17]),(0x24ca9,![3,1,-2,1,-3,-4,1,2,-1,2,4,-1,-1])]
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
theorem conclusion : AffineWireTree.Solves t3848 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3848

namespace W113Vega13.C00.N3849
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3849
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3849.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x260d3c5c53e64d6be24,0x110100211100,[.raw 2 0x35dfd5f 25 0x536053305310a2e0a2b0a220620021d020d19130139020604]⟩,⟨2,0x14013fbde6e2f894b5e,0x200100111100,[.raw 2 0x3fdf55f 31 0x12b0237390f380537053619350a330f30052e2d2d0228080e1a0d460c781b]⟩,⟨2,0x20744a802bf7a68ae20,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4bd99fbf1503a91784,0x110020001111,[.raw 2 0x35fff55 23 0x1330130012e06053805360220021d041902180a0c0a0f]⟩,⟨2,0x3d028304ad94ab6f8c4,0x1211011000011,[.raw 2 0x1d75ff5 31 0x37390f380537053619350a330f30052e2d2d0228080e1a0d460c781b012b02]⟩,⟨2,0x1aa7a2a4bad6431ed06,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013902]⟩,⟨2,0x1b85ef85c8f0e60fee0,0x1001210111000,[.raw 2 0x1f7757f 10 0x1360204040135022404]⟩,⟨2,0x33ddb65aeb4b7c63684,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d020a390533052e052b021d04190218020d0f11]⟩,⟨2,0x13b1ea44de89a15445e,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13902012a012901280127012614214620141a01af11]⟩,⟨2,0x20c06d14bc31b5c4a1c,0x1001010100021,[.raw 2 0x1f777fd 8 0x13902012d020404]⟩,⟨2,0x1a525887ef55107066,0x1001010110021,[.raw 2 0x1f775fd 21 0xa390533052e052b021d04190218020d0f11012d02]⟩,⟨2,0xb2e0d8807b4a7272a4,0x11011002011,[.raw 2 0x3d75ff5 8 0x13702012b020c04]⟩,⟨2,0x17ffb4dff666febdefe,0x10120101100,[.raw 2 0x3ddf75f 19 0x134020a30052b022102190218040d140c0f0f]⟩,⟨2,0xafd0b7cef74902c04,0x1010120101100,[.raw 2 0x1ddf75f 8 0x132020130020404]⟩,⟨2,0x160bac2a12d2c691994,0x110201000111,[.raw 2 0x35fdfd5 10 0x1350224040136020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3849.length) := [(0x9966609638962f1cae4,3,13),(0x339be46b9190aed57d8,6,29),(0x840534e43e2b577338,12,13),(0xa2e41151fa4c38e718,12,23),(0x10db7cd44e323201618,12,38),(0x47fc98499b3710a43f4,13,13),(0x157f14088aacff197ac,13,24),(0xd645889d835ef5cac0,13,26),(0x8074aff4d2c79359f66,13,46),(0x7d0b38bb2c8635a3598,13,47),(0x463942922e1189d696c,13,48),(0x7df4121a20a5fe35d0,14,14),(0x2f64ae1b6fb5e47c526,14,46),(0x37e545dfa5c9a3fa280,14,47),(0x1d1689845eaab54fea2,14,54),(0x30b49b7aa84a96ab156,15,51),(0x5c4dd146222c2cb5482,16,46),(0x17200595c867750964c,17,29),(0x9434e28d4b6b3477be,17,45),(0x430bbaa7e9a73c3984,18,46),(0x3b98e40015253db3a30,20,45),(0x119fcfe94961aef2b20,21,36),(0x87b2df0187cbcd64596,21,57),(0x23d2a4759db67fa95e,22,24),(0x2ea05ea0a88b727dba8,22,45),(0x210d54aa8745ec0ba7c,23,29),(0x189498ebb00104c2b7,24,39),(0x48dfe66efc995d22f6,24,40),(0x6a586b7727e761bcf7d,24,51),(0xb01003ac531ec41ca65,24,53),(0x8826fb0a56ad5f9d6fd,24,54),(0x5df83af2ca39f61dcee,24,57),(0x24cc608a6ec0556e61c,25,29),(0x7c89ef81e2a2bcbaf4,25,32),(0x25104aa085c2fdf54ae,25,54),(0x3fcab4a9ecb6abc6090,25,57),(0x1c30d45a2a25806284a,26,46),(0xbbb0f13144f9f6de98,26,51),(0x7ef671dcec7b8d15040,26,54),(0x10f1b1a7163b8cca66e,27,51),(0x365d68cf0e96916aa98,27,53),(0x1a70705e04d9ac71320,29,32),(0x22dcedcf3bb3ffc5994,29,33),(0x2abbea9a768d8db523c,29,48),(0x54c45b22bf8e45caa2e,29,55),(0xa60fbd9799adc624b8a,29,56),(0x5f45f6b5be7e2397cc8,31,46),(0x47dc614f33d1f800ca8,31,51),(0x4e6a6613c3919c39a02,31,53),(0x3eb3edef787637adbd8,31,54),(0x2e3a6709156748f7466,31,55),(0x1e2a5818e8f2d207b68,32,32),(0x3d8e85c4cbafe25a7de,32,43),(0x76f7cf5cb99f67654a4,33,45),(0x2745f90fce81082cd80,33,46),(0xbd214648fe78c154bae,33,54),(0xb99af5c54f5f7dfa14,36,38),(0x51f009a04cacb550ba,36,40),(0x6f9c22a40b3129a36,38,51),(0x1a3d8c916c13ada137c,38,54),(0x2e21beafbddafaaee1,39,45),(0xcb4b1262c361dccaa7,39,46),(0x15a00a3de10bc37195,39,51),(0x1b92d99e29f8587dff,39,56),(0x57ceb92c3dd5b3111c,40,55),(0x1c90c287154b9b9fa9,40,56),(0x311644fba8ce3340e7,41,51),(0x4c983211e55639e432,42,45),(0xa0d396787efdc97e3a5,43,43),(0x11b10fecbed0f94050cc,46,46),(0x9577c70191f793486dc,48,49),(0xb5bcf76ed063635cc9,48,55),(0x5684c7f912aa4be16a,49,56),(0xa53ebe4b9e5075c3788,52,56),(0x333561f6063f7502c76,54,55),(0x9411f13bae919c8d716,54,56),(0x718113e8e4bebf64940,55,56)]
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
theorem conclusion : AffineWireTree.Solves t3849 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3849

namespace W113Vega13.C00.N3850
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3850
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3850.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2c9c6,0x110201001110,[.raw 2 0x35fdf57 19 0x12d0205370a3605340a2e021d0619020e0a0f]⟩,⟨2,0x5cf36,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,22348,0x1001210111000,[.raw 2 0x1f7757f 10 0x1360204040135022404]⟩,⟨2,0x1f0fc,0x110201000111,[.raw 2 0x35fdfd5 10 0x1350224040136020404]⟩,⟨2,72580,0x1001210110001,[.raw 2 0x1f775fd 19 0x5370a3605340a2e021d0619020e0a0f012d02]⟩,⟨2,97721,0x10120101100,[.raw 2 0x3ddf75f 19 0x134020a30052b022102190218040d140c0f0f]⟩,⟨2,5068,0x10110201100,[.raw 2 0x3dd7f5f 23 0x1340205370530052f14230221041d02190212140c0f13]⟩,⟨2,42093,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,2813,0x110200011101,[.raw 2 0x35ffd5d 19 0x12e0205370a3605340a2d021d0619020e0a0f]⟩,⟨2,66697,0x210100011101,[.raw 2 0x3ddfd5d 25 0x12e0214371e36053114301e2d282302200819020e080d2315]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3850.length) := [(1990,0,0),(3480,0,1),(4077,0,2),(2847,0,3),(2651,0,4),(2954,0,5),(2935,0,6),(3882,0,7),(3756,0,8),(3738,0,9),(3210,0,10),(3547,0,11),(3492,0,12),(2326,1,1),(3197,1,2),(3451,1,3),(3567,1,4),(2800,1,5),(4047,1,6),(3448,1,7),(3220,1,8),(3676,1,9),(3982,1,10),(3429,1,11),(2210,1,12),(2173,2,2),(2720,2,3),(2340,2,4),(3014,2,5),(2664,2,6),(4013,2,7),(3927,2,8),(3745,2,9),(3017,2,10),(3557,2,11),(3795,2,12),(0x140c36,2,51),(0x325695,2,54),(2135,3,3),(4568,3,4),(4154,3,5),(4152,3,6),(2977,3,7),(3133,3,8),(3157,3,9),(3801,3,10),(3389,3,11),(3489,3,12),(0xa60a0,3,13),(0x48fbd,3,48),(2506,4,4),(4314,4,5),(4494,4,6),(2751,4,7),(2932,4,8),(3073,4,9),(3999,4,10),(3386,4,11),(3383,4,12),(0xaf5b9,4,53),(2196,5,5),(3695,5,6),(3108,5,7),(3351,5,8),(3129,5,9),(3450,5,10),(3415,5,11),(4180,5,12),(2189,6,6),(2997,6,7),(3022,6,8),(3284,6,9),(4041,6,10),(3404,6,11),(2839,6,12),(0x155f9b,6,29),(0x19f842,6,54),(1917,7,7),(3726,7,8),(3685,7,9),(3205,7,10),(3512,7,11),(3534,7,12),(1865,8,8),(3562,8,9),(3213,8,10),(3527,8,11),(3762,8,12),(1821,9,9),(3429,9,10),(3502,9,11),(3289,9,12),(1926,10,10),(3446,10,11),(2927,10,12),(0x1ba78,10,24),(0xc7845,10,25),(1760,11,11),(3528,11,12),(2410,12,12),(0x9838a,12,13),(24808,12,14),(0xd9f02,12,24),(0x1c215,12,46),(0xc0b7a,12,48),(68169,13,13),(0x202a7,13,46),(38079,13,48),(0x28114,13,53),(0x24e31,14,46),(0x39658,14,54),(0x42dcd,17,51),(0x1f9f4,20,46),(0x276ac,22,46),(0x47b79,24,29),(0x1b20b7,24,35),(0x3077f,24,36),(0x48a72,24,44),(0x1f661,24,51),(0x3d2a8,24,53),(0x142fa1,24,54),(0x4fd69,24,55),(39578,25,29),(92348,25,32),(0x18f4fd,25,35),(0x66291,25,45),(0x27060,25,52),(0x36bbb,25,54),(0x22b74,25,55),(0x2b8d5,26,48),(22928,26,52),(31782,26,55),(0x7ee59,28,46),(78255,29,32),(26821,29,33),(0x9e020,29,45),(79168,29,48),(0x10049d,32,36),(0xca212,32,43),(0x57fcd,32,53),(0x101080,32,54),(5375,32,55),(0x80976,33,35),(0x2176e,33,52),(0x893f2,33,55),(0xd5c91,35,43),(0x9a967,43,45),(0x2c1f4,43,52),(0x2442e,43,55),(0x68666,45,48),(0x29af63,45,51),(0x13b39b,45,53),(0xa4853,46,47),(22467,46,49),(0x699bf,46,51),(0x2e89e,46,54),(0x5a5c2,47,48),(0x4e5f2,47,51),(0x5ceab,47,55),(0x8b0b1,48,53),(47613,50,51),(0xa70ed,51,52),(0x9388c,51,53),(70768,51,54),(0x3d629,51,55),(0x2f490,52,52),(0x73cce,52,53),(0x8af7f,53,53),(0xb8765,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1b4fb,![0,2,2,-1,-1,4,-1,-4,0,-1,-2,-1,-2]),(783,![22,-8,30,-28,-40,-18,-29,19,15,10,-16,3,10]),(151,![6,38,-1,-8,-8,-27,12,4,-5,9,13,-1,-40])]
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
theorem conclusion : AffineWireTree.Solves t3850 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3850

namespace W113Vega13.C00.N3855
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3855
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3855.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1da21f00c4f79429afae2,0x110201000110,[.raw 2 0x35fdfd7 23 0x13802053a0539052e0a22021d0219021804170a030f13]⟩,⟨2,0xf9b6fd70fd106f62bd7a,0x1010010201110,[.raw 2 0x1df7f57 33 0x1330201a03a5a371e3519341e30552b012a01fa2301861d221924183a1201eb19]⟩,⟨2,0x118efb347c2c80b8dd32c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x15f52deb3d158532d0db2,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0xf5ef0941be893816cdc,0x1000120101100,[.raw 2 0x1fdf75f 17 0x13a02053405300220021d021a040d0a0d]⟩,⟨2,0x70ca15ecd280ed0e5c8,0x10120101100,[.raw 2 0x3ddf75f 19 0x134020a30052b022102190218040d140c0f0f]⟩,⟨2,0x963e348f185619ea6f80,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x1e5e48d5efd542a9401e,0x110001010211,[.raw 2 0x35fddf5 8 0x13602013a020904]⟩,⟨2,0x55d9dd6e82bcc913ac52,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3855.length) := [(0xf19e31deb1c14014240,3,13),(0x1c5b47f7c2a05765d6ca0,3,21),(0x2f656e52b947db1d0b370,3,33),(0xcc39c4338d553fc04296,3,38),(0xb70701b2c085b3f63440,3,40),(0x43d5147443a0fe36677e,3,41),(0x2f3be4a999c01bc98402,3,42),(0x1f2c65cfb5043bd45c7c,13,13),(0xdecf0f3803426b7e3fd2,13,48),(0x1a133ba219f0e032de77e,13,51),(0x2601fa5d5b4588cd8108,14,48),(0x647fedaf29614043b4c,14,51),(0x10e3f52ffdd001c55accc,14,57),(0x35b4053da1484adea2c44,15,58),(0x3eabaa704f9ce13a8d66e,16,54),(0x24a807c81713bc721f86,16,55),(0x20bf2c0126f72f293498,17,25),(0xdd89097ebcbba24063e8,17,43),(0x4bcddb277ece712f319c,17,46),(0x133667c388db1555b2c26,17,58),(0x9f400cbb43eb49a13540,18,18),(0x27bc71d009b369150c24,18,24),(0x1f813891096777a1a444,18,46),(0xa55fe14d83679e4bcfd6,18,54),(0xaf1acb8fcb54c7d25480,18,55),(0x1ae26bcde3cbffcf027a,19,53),(0x1d2b37638199809abefbe,20,53),(0xfb1295cb14b6edd00aca,21,43),(0xf6fa2f346387952a364c,21,48),(0x8c7dea980ceaaf7d70b0,22,24),(0x176349dae3e66eef25a4,22,33),(0x6824eaea0800105c6c58,22,52),(0x697e573362b535757104,22,55),(0x11bd9453c4ae554da5c72,22,58),(0x1dd93447e8200c91ebf0,23,28),(0xca24cf0ffcc36149bac,24,24),(0x2a13b406ea3fcb448f250,24,34),(0x1f43413ca3af9c840d44,24,40),(0x4c5bcdef5bd950ca1bac,24,46),(0xa7b26884fa837d6c8962,24,48),(0x121cad9fefeb1f13eaf04,24,57),(0x215154cf3b1205a12118,25,32),(0xdb8df2ce50e390bf1400,25,35),(0x1201e2d8627ae7933c0e,25,38),(0x19ddadaca3844d75bd3a,25,40),(0xbcc18067d74bb482fabc,26,35),(0x1eaa75c19e5a3112aaa46,26,46),(0x3b4cdc4f093156aa628d8,26,53),(0x7fa02cb38b0870f0709a,26,55),(0x3f36c954ccd5fce64708,28,32),(0x612bce34fdf38aa54e,28,46),(0x536a3f249c555e428d6e,28,52),(0x67798b35e0cf18cd9532,28,55),(0x48bbbf6923114993faf8,29,29),(0x19618685420949315bbd4,29,32),(0x151436ed0f5bdb6c24df6,29,52),(0x5327df1cdfaceceb54890,29,53),(0x5a7f648315ac13d84078,31,53),(0x23cf9c30f277461b44e90,32,34),(0x8e830460708f2b1cdb98,32,35),(0x233059b837519b32a96bc,33,35),(0x1b552107078d2fce99a0e,33,51),(0xbdcfbb1ed8424d37fd64,33,53),(0x2bf372462ec2183337a,35,41),(0x32880c24be94da2ed90c,35,42),(0x1667f8d2dc84074afe87,38,48),(0x4956990d73952ce7a93e,38,58),(0x2c3e427e15c49b78fdf7,39,51),(0x47c29ee3099fc0dd8524,40,46),(0x301739307124356d486f,40,55),(0x14ab91e531f9e2fa1bdb,41,53),(0x8db64febc35028d2850,42,43),(0x68b9e8021693ecf48af,42,46),(0x3fb83518a8194f814d6c,42,58),(0x273ae767bb3c952881af9,43,43),(0x54d71fd1deab8dc8a7b4,43,55),(0x3d8866f2d97e5fdc1c733,45,45),(0x5196dfdb8a7a8139512a8,45,57),(0x2a90c544919d0d43215b8,46,55),(0x605447d7dbe13ecc1891,48,54),(0x585c7a63489bf61b00252,51,51),(0x20395fd3a760d38d43071,52,52),(0x1795b6476bf7830bb0341,55,57)]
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
theorem conclusion : AffineWireTree.Solves t3855 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3855

namespace W113Vega13.C00.N3856
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3856
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3856.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x4b098,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f02013a022404]⟩,⟨2,0x3ac94,0x110101010021,[.raw 2 0x35dddfd 8 0x13a022404012f02]⟩,⟨2,16242,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,31571,0x20110101100,[.raw 2 0x3fd775f 8 0x13402013a020c04]⟩,⟨2,0x3aa39,0x1020110101100,[.raw 2 0x1fd775f 6 0x13202013a02]⟩,⟨2,52706,0x10120101100,[.raw 2 0x3ddf75f 19 0x134020a30052b022102190218040d140c0f0f]⟩,⟨2,0x1b235,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3856.length) := [(22608,0,0),(45359,0,1),(44981,0,2),(0x55eff,0,3),(44931,0,4),(45134,0,5),(45306,0,6),(45517,0,7),(45516,0,8),(45735,0,9),(45587,0,10),(45235,0,11),(45308,0,12),(0x3ec03,0,32),(22771,1,1),(45187,1,2),(45809,1,3),(45513,1,4),(44852,1,5),(45301,1,6),(45761,1,7),(45044,1,8),(45582,1,9),(45323,1,10),(45290,1,11),(45373,1,12),(22265,2,2),(45464,2,3),(44051,2,4),(45285,2,5),(45402,2,6),(45989,2,7),(45639,2,8),(46285,2,9),(45905,2,10),(45160,2,11),(45366,2,12),(22958,3,3),(44909,3,4),(45174,3,5),(45235,3,6),(45684,3,7),(44734,3,8),(45567,3,9),(45211,3,10),(45307,3,11),(0x6c926,3,12),(0xeb3fc,3,18),(0xc78e9,3,35),(0x93e52,3,36),(0xad30a,3,43),(0x12cc58,3,55),(22430,4,4),(43708,4,5),(45053,4,6),(46503,4,7),(46318,4,8),(46702,4,9),(46783,4,10),(44867,4,11),(45265,4,12),(23418,5,5),(45588,5,6),(44824,5,7),(45385,5,8),(45335,5,9),(45044,5,10),(45433,5,11),(45310,5,12),(22677,6,6),(45157,6,7),(45280,6,8),(45246,6,9),(45234,6,10),(45335,6,11),(45268,6,12),(22633,7,7),(44676,7,8),(44779,7,9),(44895,7,10),(45401,7,11),(45321,7,12),(22822,8,8),(44577,8,9),(45168,8,10),(45367,8,11),(45266,8,12),(22118,9,9),(44520,9,10),(45530,9,11),(45288,9,12),(22469,10,10),(45439,10,11),(45314,10,12),(22643,11,11),(45293,11,12),(22660,12,12),(0x82c08,12,18),(0xdcbeb,12,22),(0xa81c7,12,25),(0x3ee78,12,29),(0x5980a8,12,36),(11408,12,40),(0x1a71f9,12,48),(0x1673ac,12,51),(0x7bf30,12,57),(0x39f44,13,55),(0x1e429,14,55),(0x405c0,16,55),(823,17,18),(0x52774,17,36),(0x26d93,17,55),(0x4f767,18,24),(68449,18,35),(5898,18,38),(0x28279,18,43),(0xc2cba,18,47),(0x24782,18,50),(0x7db44,18,51),(0x3546c,18,55),(57076,22,55),(0x22436,23,25),(0x7279f,23,35),(1268,23,40),(0x23bd9,23,56),(0x279a9,23,58),(0x29817,24,25),(42800,24,29),(0x191bfb,24,35),(0xf74c7,24,36),(6555,24,40),(0x3894b,24,48),(0x7bc5e,24,56),(0x1e623,24,57),(43379,25,45),(0x611f4,25,46),(0x6e55b,25,48),(0x1ac37,25,50),(0x1a25f,25,53),(0x4b630,25,56),(0x5f0c4,26,55),(0x4e5a4,29,48),(0x4501c,29,56),(16785,30,55),(0x119d78,32,36),(0x3e6d8,32,53),(0x3dc02,33,55),(0x1feda5,35,36),(0x1f5348,35,47),(0x1557b9,35,48),(0x118d74,35,55),(0x13a846,36,46),(0xf7af8,36,51),(0xae967,36,53),(0x44f50,36,54),(0xb23d3,36,58),(17174,40,53),(23756,40,55),(96663,43,46),(23462,46,48),(88241,46,54),(0x68d2a,46,56),(0x4242d3,47,51),(0xa14c4,47,52),(0xbabfd,48,53),(0x3c89d,48,57),(0x49e23,48,58),(0x18fd88,51,55),(0xbbb9d,52,52),(0x9f91e,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2362,![2,12,-4,1,32,-40,-8,16,3,5,12,-5,0]),(1051,![12,2,28,3,40,8,0,-21,-17,-34,-25,7,0]),(636,![1,-26,-12,-40,18,4,2,-19,39,-10,13,-2,0])]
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
theorem conclusion : AffineWireTree.Solves t3856 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3856

namespace W113Vega13.C00.N3857
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3857
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3857.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x361d4,0x10120101100,[.raw 2 0x3ddf75f 19 0x134020a30052b022102190218040d140c0f0f]⟩,⟨2,0x2896b,0x1010120101100,[.raw 2 0x1ddf75f 23 0x13202053905330f30052e052b021d02190218040d0f13]⟩,⟨2,61583,0x10110201100,[.raw 2 0x3dd7f5f 25 0x1340205360530052f052b1423041d0219021302121e0c1415]⟩,⟨2,0x197e6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,32375,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x273e3,0x110101010201,[.raw 2 0x35dddfd 23 0xa3905380f370a2e0a22061d021902181e0c1413012f02]⟩,⟨2,0x2c840,0x1001010101210,[.raw 2 0x1f77777 23 0x12f020a3905380f370a2e0a22061d021902181e0c1413]⟩,⟨2,70642,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3857.length) := [(29713,0,0),(61228,0,1),(61943,0,2),(0x1afa15,0,3),(59556,0,4),(60384,0,5),(61072,0,6),(59924,0,7),(61022,0,8),(59868,0,9),(60298,0,10),(60975,0,11),(60531,0,12),(30195,1,1),(59798,1,2),(60432,1,3),(61141,1,4),(60617,1,5),(60386,1,6),(61029,1,7),(60140,1,8),(60902,1,9),(60676,1,10),(60341,1,11),(60585,1,12),(29595,2,2),(60284,2,3),(61218,2,4),(60946,2,5),(59905,2,6),(61105,2,7),(60273,2,8),(61665,2,9),(60820,2,10),(60240,2,11),(60607,2,12),(30317,3,3),(60903,3,4),(60544,3,5),(60557,3,6),(60743,3,7),(60449,3,8),(60581,3,9),(60658,3,10),(60510,3,11),(0x545570,3,12),(0x43bb2,3,18),(0x70ad3,3,29),(0xbb130,3,34),(0x175465,3,46),(0xa0928,3,53),(0x225cd1,3,55),(30473,4,4),(60010,4,5),(61314,4,6),(60587,4,7),(60342,4,8),(59406,4,9),(60511,4,10),(60677,4,11),(60547,4,12),(30337,5,5),(60530,5,6),(60279,5,7),(60890,5,8),(60668,5,9),(60499,5,10),(60725,5,11),(60564,5,12),(30213,6,6),(60926,6,7),(60236,6,8),(60712,6,9),(60706,6,10),(60333,6,11),(60547,6,12),(30256,7,7),(60444,7,8),(59880,7,9),(60509,7,10),(60613,7,11),(60585,7,12),(30435,8,8),(61202,8,9),(60622,8,10),(60609,8,11),(60587,8,12),(30192,9,9),(60334,9,10),(60917,9,11),(60575,9,12),(30288,10,10),(60625,10,11),(60573,10,12),(0x1a92a3,10,48),(0xac4d4,10,55),(30245,11,11),(60557,11,12),(30293,12,12),(0x2f4e4,12,13),(0x76a5e,12,14),(0x1d64d,12,25),(0x7b455,12,28),(0x23cc6,12,33),(0x92c8c5,12,35),(0x1269a8,12,54),(0x1a5bb7,12,55),(36196,13,25),(0x2dc46,13,46),(0x5f458,13,48),(18157,13,55),(0x37c8b,18,24),(0xa3a35,18,36),(0x3152e,18,43),(0x3b1bd,18,51),(0x61a53,18,57),(90941,21,57),(0x34f2c,22,24),(8319,22,43),(0x579aa,22,56),(51256,23,55),(0x22762,24,35),(0x52331,24,43),(0x695b9,24,51),(0x64593,24,56),(5226,25,40),(0x2bf90,25,46),(0x50608,25,55),(0x1f369,25,57),(16812,29,29),(0xa0096,29,46),(48948,29,55),(0xafa79,29,57),(17412,31,46),(70007,32,46),(0x3a65e,32,57),(0x26dce,33,55),(0x136b1e,34,57),(4949,35,40),(45941,35,43),(0x396e0f,35,46),(0x66b005,35,48),(0x32aa90,35,57),(0x6ad13,36,45),(0x2886cb,36,46),(0xef0aa,36,53),(0x59851,36,55),(0xaf65e,36,56),(0x26a20d,36,57),(34649,38,48),(30998,40,46),(588,40,55),(18297,40,57),(0x577e7,43,47),(5582,43,52),(0x772af,45,46),(0xbf98f,46,51),(0x17d5ce,46,55),(72305,47,47),(51210,47,50),(0x43116,47,52),(0xda38c,48,53),(35940,50,56),(0xecfea,52,52),(0x8ff76,52,56),(83290,55,55),(0xb88a2,55,57),(0x94bfe,56,56),(50398,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1128,![11,-11,9,-9,-40,19,-17,-19,25,30,-4,7,0]),(80134,![2,0,1,-3,2,4,-2,-2,-3,-3,-4,2,0]),(507,![38,-20,-40,-6,24,8,-18,16,-10,27,7,-11,0])]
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
theorem conclusion : AffineWireTree.Solves t3857 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3857

namespace W113Vega13.C00.N3859
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3859
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3859.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x24c6ade3a0a,0x1011011000211,[.raw 2 0x1d75ff5 8 0x139020604012b02]⟩,⟨2,0xb7f7e0f462,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b0219391937193564337d3004280127281d0a0e0a0d02ac0c01e117]⟩,⟨2,0x5df0a05558c,0x1011010000211,[.raw 2 0x1d77ff5 19 0x1390205370a2d0f2b0220041902170211140f]⟩,⟨2,0x71fa8ff3706,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013802]⟩,⟨2,0xf7cb299d54,0x10110201100,[.raw 2 0x3dd7f5f 25 0x1340205360530052f052b1423041d0219021302121e0c1415]⟩,⟨2,0x8176eba8e26,0x10120101100,[.raw 2 0x3ddf75f 19 0x134020a30052b022102190218040d140c0f0f]⟩,⟨2,0xa2a83fc804,0x1001010111002,[.raw 2 0x1f7757f 8 0x138020135022404]⟩,⟨2,0x39290565162,0x1211011000011,[.raw 2 0x1d75ff5 29 0x19391937193564337d3004280127281d0a0e0a0d02ac0c01e117012b02]⟩,⟨2,0xef8ab506f6,0x1010020101110,[.raw 2 0x1dff757 23 0x1330205380a370f3014240220061d08180212020d1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3859.length) := [(0x1cf50b5a00a,3,39),(0x1a3e047d582,3,40),(0x368ff4768abc,12,12),(0x11a479a6e094,12,25),(0x3c138bfc370,12,26),(0x4cd69808c9cc,12,43),(0x6ac56ba3baba,12,47),(0x327181720de2,12,48),(0x164d0e41fbd8,12,54),(0x5edff31f126,13,46),(0xe76cbb24ffe,13,48),(0x2ca59b02612,13,51),(0x9fedf2e71f0,13,54),(0x1a13309a5ae,17,48),(0x165956f2c018,18,57),(0x8b684c60020,22,48),(0x10456982a28,22,57),(0x5e33b2538e4,24,29),(0xcb524fba050,24,34),(0x1c2936a17c,24,40),(0x22a93fb53d7a,24,51),(0x99543fecd6,24,52),(0xc7d6f63c10,24,55),(0xddfa81b56da,24,57),(0x5e412a4fd94,25,29),(0x18efaae89268,25,34),(0xacf0c76afc6,25,45),(0x12e2c770852,25,53),(0x83e6752c0f8,28,45),(0x5a78c6e19ee,28,57),(0xcdf5752604,29,29),(0x1fe8db563a2c,29,45),(0x6db4df06aa2,29,52),(0x9a07eeeb8a8,29,53),(0xb0487f1a1c6,29,54),(0x120dbefe510e,29,55),(0xc954ce8147e,29,56),(0x492451ad49e,29,57),(0x661976dc6f18,34,36),(0x2e5477abc6c0,34,56),(0x1cb14259ce22,34,57),(0x19c3d08a7552,35,43),(0x28e80c2f7426,35,48),(0xf1d160bb5c,36,39),(0x30775b84bd6,36,40),(0x13179fd3eb30,36,45),(0x3d1b73c768f4,36,50),(0x9dc2f06d7ee,36,52),(0x8587a12e6338,36,53),(0x3b6bd58acb,38,46),(0x13656358eab,38,48),(0x11e42d12a4,39,45),(0x24a07e034ad,40,56),(0xedae253dd8,40,57),(0x5adefc1951,41,45),(0xbaec906959,42,45),(0x26a50362e2be,43,43),(0x29c0cc5616a,43,46),(0xf7396ccca8b,43,48),(0x49a0e55742,43,53),(0x581c749e438,43,56),(0x4552cea7ab0,45,45),(0x29128050c7ea,45,51),(0x659ac273691,45,52),(0x12a5bd544857,46,46),(0x2432be411873,46,51),(0xea1d2701a2,46,55),(0x101313101c70,46,57),(0x162b139c30c,47,48),(0x24c7a9fded7e,47,53),(0x8dd5b4716d9,48,49),(0x334c13fe0a69,48,51),(0x239f3996a6bc,48,53),(0x1a0f46eede86,48,56),(0x21e48526fde6,48,57),(0x225f394549d4,51,51),(0x50be9663cc2a,51,54),(0xe6f279b1edd,51,55),(0xfa7c3338275,52,52),(0x10ace7c37d6a,52,57),(0x1f8da597c37,55,56),(0x1efd9b9cd5e9,56,57),(0x3864aec1afbb,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3859 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3859

namespace W113Vega13.C00.N3860
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3860
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3860.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1e7ab,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,79087,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1a8d9,0x110101000112,[.raw 2 0x35ddfd7 8 0x135022404013802]⟩,⟨2,0x1b894,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013802]⟩,⟨2,0x1c580,0x10120101100,[.raw 2 0x3ddf75f 19 0x134020a30052b022102190218040d140c0f0f]⟩,⟨2,0x2de34,0x10110201100,[.raw 2 0x3dd7f5f 25 0x1340205360530052f052b1423041d0219021302121e0c1415]⟩,⟨2,89631,0x1011010200111,[.raw 2 0x1d77fd5 8 0x131020004013902]⟩,⟨2,2641,0x1010110201100,[.raw 2 0x1dd7f5f 23 0x13202053905350530052b1423041d021a021902131413]⟩,⟨2,25415,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x25437,0x1001020101110,[.raw 2 0x1f7f757 21 0x12f02053905380a3705341424041d0218040d0f11]⟩,⟨2,150,0x110121010001,[.raw 2 0x35dddfd 21 0x53905380a3705341424041d0218040d0f11012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3860.length) := [(2946,0,0),(4744,0,1),(5795,0,2),(6063,0,3),(5910,0,4),(6518,0,5),(4949,0,6),(6321,0,7),(5309,0,8),(5191,0,9),(5501,0,10),(5271,0,11),(5707,0,12),(1919,1,1),(6759,1,2),(5335,1,3),(4338,1,4),(7846,1,5),(6125,1,6),(5509,1,7),(6641,1,8),(5021,1,9),(4659,1,10),(5245,1,11),(5709,1,12),(91796,1,55),(2359,2,2),(6181,2,3),(6132,2,4),(4005,2,5),(5667,2,6),(6631,2,7),(5375,2,8),(6564,2,9),(6927,2,10),(5291,2,11),(5678,2,12),(2385,3,3),(5758,3,4),(6523,3,5),(5838,3,6),(4478,3,7),(5727,3,8),(5492,3,9),(4779,3,10),(6247,3,11),(5678,3,12),(0x1046c7,3,29),(0x344a3,3,34),(0xec94a,3,43),(0x13c24a,3,50),(0x163b51,3,55),(2792,4,4),(6793,4,5),(5235,4,6),(5736,4,7),(5956,4,8),(5178,4,9),(5277,4,10),(5325,4,11),(5694,4,12),(1328,5,5),(5137,5,6),(7199,5,7),(4635,5,8),(7257,5,9),(7769,5,10),(5169,5,11),(5681,5,12),(3140,6,6),(5670,6,7),(6378,6,8),(5733,6,9),(6131,6,10),(5689,6,11),(5710,6,12),(1951,7,7),(5126,7,8),(5209,7,9),(3911,7,10),(6791,7,11),(5694,7,12),(3030,8,8),(5579,8,9),(5929,8,10),(6447,8,11),(5678,8,12),(2382,9,9),(4459,9,10),(6091,9,11),(5693,9,12),(1802,10,10),(6848,10,11),(5680,10,12),(2292,11,11),(5701,11,12),(2838,12,12),(0x44a83,12,14),(0x3b802,12,16),(0x3877f,12,17),(11298,12,23),(0x9e3dc,12,24),(0x1043ab,12,26),(0x12f0e4,12,33),(0x173065,12,36),(0x2d6f7f,12,47),(0x49e7a,13,55),(52574,15,55),(65256,16,55),(0x18f82,20,55),(22428,22,46),(0x4caf7,24,29),(0x1ece32,24,34),(42856,24,45),(65154,24,48),(0x78182,24,51),(0xa30da,24,55),(0x79249,24,57),(78253,25,29),(0x59489,25,34),(3873,25,39),(0x5e402,25,43),(0x802a3,25,51),(0x237de,26,57),(61581,29,45),(0x66829,29,54),(0x7a187,29,55),(0x2edc1,32,36),(0x902e6,32,45),(0x2e3aa,32,48),(0x3e56c,33,50),(17930,33,51),(0x14e01a,34,46),(0x37fc8,34,56),(0xd88be,35,46),(0x1b2e31,36,45),(0x114e40,36,46),(0x3bdd13,36,53),(0x107f03,36,55),(0x153538,36,57),(0x840df,43,45),(0x4c22f,43,53),(0x18b311,45,49),(0x1a665,45,50),(0x13568d,46,50),(0x6ab1d,46,51),(0x22b5b,46,52),(0x17004a,46,53),(0x34026,46,55),(0x9a055,46,57),(0x35815,47,57),(0x20dcd4,48,53),(0x10067e,48,54),(26073,48,56),(0x96371,51,54),(0x1c91f6,51,55),(48718,52,53),(33804,52,55),(0xb3e92,55,56),(0x7b937,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(73,![6,-25,28,-24,-23,40,9,-36,16,-5,-37,9,0]),(6747,![0,2,0,1,2,0,0,0,-4,-2,-4,4,0]),(384,![4,-19,-1,-15,-23,3,4,3,40,23,40,-39,0]),(1483,![17,-12,-19,-13,40,-22,15,-34,29,-10,11,22,0]),(455,![7,1,-26,2,7,-38,5,21,17,32,40,-26,0]),(1728,![2,-38,-40,14,15,1,34,11,1,3,-29,16,0]),(583,![35,-8,-7,11,27,7,-40,20,-39,0,-3,-8,0]),(213,![24,30,-12,-24,31,-26,9,-40,-8,8,-3,32,0]),(26240,![1,4,-2,2,1,-4,-1,2,-2,2,2,-1,0]),(1675,![14,36,-16,21,5,-40,-14,24,-19,21,23,-7,0]),(68399,![0,0,1,-2,-2,1,-2,1,3,0,3,-4,0])]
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
theorem conclusion : AffineWireTree.Solves t3860 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3860

namespace W113Vega13.C00.N3864
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3864
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3864.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x5b3a95bfc3bf2e,0x10210101100,[.raw 2 0x3df775f 23 0x134020a3905370a300a2e021d0419021802121e0c0f13]⟩,⟨2,0x2534ce6ccfbe08,0x1010210101100,[.raw 2 0x1df775f 21 0x132020a3905370a300a2e021d0419021802120f11]⟩,⟨2,0x9d45465913029e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x41cadd97f043cc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x10f90f9e04659f0,0x110101000120,[.raw 2 0x35ddfdf 31 0x13902193a1e370a3414301e2e01280a23021d081a0c190416060d0a033c1b]⟩,⟨2,0x2208a3f4d8b838,0x1101021010011,[.raw 2 0x177ddf5 19 0xa30052b022102190218040d140c0f0f013402]⟩,⟨2,0xcec0545b16326,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1e55ebdfe04f7e,0x110010000121,[.raw 2 0x35f7fdd 8 0x138020137020604]⟩,⟨2,0x1ab9b2341e856,0x1000020101110,[.raw 2 0x1fff757 31 0x13a0232391938323432304b2e032802261e1d1e1914180a170a0e0a0d7d1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3864.length) := [(0xeb61139ab30858,3,3),(0x723455ca59254c0,3,13),(0x18beb1211aa61da,3,44),(0x1eca8963ccc79fa,3,48),(0x93ea383a1e6d9c,6,40),(0x59d035ea5e9b0c,6,48),(0x4a29ca50c3607d2,6,55),(0x22f1dc750a25bdc,12,24),(0x174f3a134b114dc,12,50),(0x33597fac7204a8,13,13),(0x4162d6578fad3c,15,58),(0x195a10f3f6389a,16,46),(0x3fcad0e19f0dfa,16,53),(0xb87712618fa388,17,52),(0xbdd6ac05dba3b2,17,57),(0x3016a3e6a79c68,17,58),(0x9137e88129ce48,18,18),(0x1c70c47da4eccc,18,32),(0x67fbe1871bc7dc,18,35),(0xb2ffcaf8302732,18,43),(0x545c8c168d0ec,18,46),(0x4058ba3053bc62,18,52),(0xe478737f4ca75c,18,53),(0x622cee45f7e5c8,18,57),(0xc1d29029dd3abc,18,58),(0x17214a165e3484,19,46),(0x2ca4fe59ea5e42,19,58),(0x7d2e9efe15c856,20,53),(0x10746c728e1527e,21,57),(0x188101cb4e64c6c,22,46),(0x20dc9d42857ba7c,22,58),(0x2f136a5223ce78,23,35),(0x1be96145dbc2a,23,40),(0x1aa8dfbaba176fc,23,52),(0xec62a0322a45a0,23,55),(0x35f7fa935e10ecc,24,34),(0x1e2d4adbe7ca7c,24,40),(0xa34f2babf7ae8,24,48),(0x54e5525403b02,24,49),(0x154221419ef933c,24,53),(0x82b0acbe34f708,24,55),(0x658712389f6a3c,24,56),(0x7530dd65f9725a,24,57),(0x3b5ac2a0f3f61ac,25,35),(0xdfee4b97d29e96,25,43),(0x3c19f2a7f8486a,25,57),(0x10686b93d740df4,26,53),(0x15229a0d2155c8a,26,58),(0x8a0232ac087864,27,53),(0xa8874548240190,29,32),(0xcecb56e55958c2,29,53),(0x70cc5ed9cee3e6,31,53),(0x18a2ca76294eb2c,32,34),(0x1dc2878f3ee382,32,43),(0x310c09c0040c43a,32,46),(0xd0284af4272184,32,48),(0xa856be0e9a6606,32,52),(0x16fb9125d452dc6,32,55),(0x5e570b7edbe162,32,57),(0x320db24dd1b1394,32,58),(0x2ae4d0300c9d19a,34,46),(0x4fb859f6d993120,36,57),(0x15c369a69d9dc7,38,52),(0x4e5dac3d34f11c,40,54),(0x3fd0fb0588d3a,41,46),(0x2149d69397d244,42,46),(0x1133b355678f57,42,57),(0x1ea63ce438811,42,58),(0x7cd1cc8ea7f6e4,43,53),(0x13be0bdc19c0472,43,57),(0x2577ebcec75e3cf,43,58),(0xfccf7fbe5a6260,45,52),(0x56f6bde10dc338,46,46),(0x425553383452f1,46,56),(0x49db8e3d71afd45,48,52),(0xb37687ef03b00a,48,53),(0x1559424d9d5ceae,48,54),(0xd913ea06df1ab9,50,50),(0x290fb921dcba5d2,52,52),(0x16007ddd61eb3ed,53,55),(0x10636bb98a9673f,54,55),(0x16bed35450dd93,54,56),(0x10b8c32122a85d2,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3864 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3864

namespace W113Vega13.C00.N3869
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3869
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3869.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x191b4f5f3f6aba60274ea7a4,0x110101000120,[.raw 2 0x35ddfdf 23 0x13902143e053b0a370a2e0a220a190417021604121913]⟩,⟨2,0xa8c12f0985e61d3a44feb50,0x210010001110,[.raw 2 0x3df7f57 19 0x13e02053c053a053905380219021806120a0f]⟩,⟨2,0x46eed6a42d8797736bd814,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13b02012b020604]⟩,⟨2,0x4099c9112a9691b5abd455e,0x11010000211,[.raw 2 0x3d77ff5 10 0x13d02012b020c020606]⟩,⟨2,0x77c9af5234d4cad979bf634,0x1110020001110,[.raw 2 0x15fff57 29 0x13e020c04053d143a05390f340a300f2b0a240a190218061702151e17]⟩,⟨2,0x710bfbbb4195693bc355208,0x11011000211,[.raw 2 0x3d75ff5 10 0x13d020604012b020c04]⟩,⟨2,0x9c711afd6a59aa79128fcd0,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b02053b0f3905350a3319300128021d0416060d320c2d15]⟩,⟨2,0xbd027d61afa1eb010bac2fa,0x11010000121,[.raw 2 0x3d77fdd 21 0x13d020a3e053905370a240220041904120a0c0a11]⟩,⟨2,0x299a5287d85b27c5aa232e4,0x10210101100,[.raw 2 0x3df775f 23 0x134020a3905370a300a2e021d0419021802121e0c0f13]⟩,⟨2,0x1a9b620869a3f796c9c1798,0x10110201100,[.raw 2 0x3dd7f5f 27 0x134020537053605350530052b1423021904130212020d140c1917]⟩,⟨2,0x70afdc24954e5e9b33ea2a4,0x1001010201110,[.raw 2 0x1f77f57 10 0x12f02013a0224022306]⟩,⟨2,0x8bcbe81bc785ac3a4be0a8,0x1101201010011,[.raw 2 0x177ddf5 23 0xa3905370a300a2e021d0419021802121e0c0f13013402]⟩,⟨2,0x20ecf8c1525aa8272cb1ec,0x1211011000011,[.raw 2 0x1d75ff5 25 0x53b0f3905350a3319300128021d0416060d320c2d15012b02]⟩,⟨2,0xfb512f6fd0e04bbb020748,0x1010010201110,[.raw 2 0x1df7f57 23 0x13302053d053c0a3a0539053405300a2b041906120f13]⟩,⟨2,0x3c87666fb033576269fa528,0x101021010011,[.raw 2 0x377ddf5 25 0x53e1430052e052b02210220021d06190418040d1915013202]⟩,⟨2,0x8de9534746116c35a5692c,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013b020604]⟩,⟨2,0x69fdde64528aa04f9f32c14,0x1100100111200,[.raw 2 0x17df57f 10 0x12b020c04013d020604]⟩,⟨2,0x6597cca2ea805cc020b628c,0x110010000121,[.raw 2 0x35f7fdd 8 0x138020137020604]⟩,⟨2,0x733074fee87bda6fd5b4dc,0x110010001120,[.raw 2 0x35f7f5f 19 0x13e02053b0a3905370534052e061904120a0f]⟩,⟨2,0x725c3eebceb9b2e6c34e64,0x101001210011,[.raw 2 0x377ddf5 25 0x537053605350a300a2b1423021d021c041902131915013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3869.length) := [(0x11461822ae4430086726cd60,3,40),(0xe3f267440bd0a5c701cb184,6,40),(0xc8cebb1989ca76cf103dd8,13,13),(0x2a54b99640a6e0929d90210,13,25),(0x6822f84443b3c5b46e4c660,14,55),(0x2163bf04c3ae5d5d9a7157a4,14,62),(0xcade37efd7f2338bd976820,15,51),(0x2585f473ffd58a6da04cce4,15,60),(0xed0529273a1ebf7e9160a5c,16,46),(0xe97e16ce2a9d9eae79a5b14,16,54),(0x2e7ef406f884a80570d2ee0,17,18),(0xd0d81416ed2cf7b696c5098,17,55),(0x1999254bdbdf5ca13c8ecd8,18,18),(0x1730515d13ce83bb7aa33d88,20,36),(0xbccf3b9188b619a5c19de18,21,23),(0x1312f0e1629d78ad34964360,22,25),(0x3307ec27cad4fac13f956e8,22,48),(0xd3a5f16d2279c1b2ab68260,23,29),(0x9da34c72ffa7d5a0d9b548,23,40),(0x5b9f7293d25edb78ceaeca4,23,60),(0x4df558f01719cbbc40f5de0,23,61),(0x8920f4bcc4d2e18bb47764,24,41),(0x154d9c907b1aa69aee9163ec,24,55),(0xb60d3d46801201ebb197b08,25,25),(0x1e9ffbe76af2a0d3c79d5e0,25,33),(0x331be16fb5e91419ba61c4,25,38),(0x181ead91b196c256143ba18,25,39),(0x3ff48d2776a66946c69c53c,25,55),(0x4d099555dd3acdb761e2a0,26,26),(0x2107628da7d69e62b34c9820,26,35),(0x41d81468baf487817fa8b5f0,26,62),(0x13652e0405fc475fbbca6fc,27,57),(0x54685dc79dff5368eeb4c7e,27,61),(0x233704dd2a714d554c35737c,29,48),(0xa414afa6ad52ce080292c10,29,57),(0x18a8b1b1a266024b5f2260f8,31,45),(0x2d40f6e7d2c1c3f002ec1ac,31,51),(0xbb8b35baaf78eee60fff20,31,57),(0x74038d9b2831d07c4208528,31,59),(0xc93cc5840c8a2e808dfaa32,31,61),(0x2c5546269c74bea823670c8,32,36),(0xda7d117ac6ca35b6625298,32,41),(0x1800f364e535f329a597c4a0,32,43),(0x4caf19e29a8af3158f1ae40,33,33),(0x15a2a16432e3768f51748648,33,54),(0x199b01700684a8ae188472e8,33,60),(0x9f9f2d8bbd58a27566b64e0,36,38),(0x4d8fa724964348aa61fa9c,38,48),(0x24bb2fb298c76ce205ceba0,38,55),(0x4ad7134565d40d99971aafc,38,62),(0xe142246dcdff299907fa80,39,48),(0x24c0e6d8d3ed86cea212418,39,57),(0x370b1f074aaec6f0e50e07,39,61),(0xaef3663aecfea596d10bc,40,40),(0xee1bbf5052f821603836d2,40,46),(0x30a3f68f6e89a8ea9d2904e,40,54),(0x1db499c31b3cdd191e33ae,40,59),(0x3e1c34a8429555ba4511350,40,61),(0x2b07abad8579cd5a25433a,40,62),(0x20806d0e881be71a65d80c8,41,46),(0x1e90701c4d72c57b6ea1e0,41,52),(0x326e66ff99c2862cc347ce6,41,54),(0x3dd0ad7a5dacb6c2710e08,41,57),(0xd275c9a00dbeaf851a0834,42,45),(0x64216b5b1e44053ff822d8,42,46),(0x198aee08f730cfa56a9f7a2,42,52),(0x3c7acd33a5767d583dc454a,42,55),(0x3143c7cafec254bc5f69242,42,57),(0x25d01d459610313c3abd8c0,42,59),(0xb05fb298cf9405d6887089,42,61),(0x41bdf7832a356ffeacc2924c,52,52),(0x49a27d615670cd1dab0c9cd4,54,55)]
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
theorem conclusion : AffineWireTree.Solves t3869 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3869

namespace W113Vega13.C00.N3870
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3870
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3870.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x13851c4e8c870bbdc,0x110010000112,[.raw 2 0x35f7fd7 8 0x13802013e020304]⟩,⟨2,0x80e71aca07c21bfa,0x1011011000211,[.raw 2 0x1d75ff5 8 0x13b020604012b02]⟩,⟨2,0x7120a10bde1a6f7e,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b02053b0f3905350a3319300128021d0416060d320c2d15]⟩,⟨2,0x5336a1e548d772ac,0x11011000211,[.raw 2 0x3d75ff5 10 0x13d020604012b020c04]⟩,⟨2,0x18d5bbce15c8d1d4,0x110100211100,[.raw 2 0x35dfd5f 35 0x193d323c193719354b3319314b2e01af2b042801261e201e1d01fa19013e0133013006]⟩,⟨2,0x97e98d2ad58ba586,0x1001010201110,[.raw 2 0x1f77f57 10 0x12f02013a0224022306]⟩,⟨2,0xa6ade235fc2fdab6,0x10120101100,[.raw 2 0x3ddf75f 19 0x134020a30052b022102190218040d140c0f0f]⟩,⟨2,0x3135141fae5480a6,0x1010210101100,[.raw 2 0x1df775f 25 0x13202053e0f390f371e30192e0a24061d0819021804112815]⟩,⟨2,0x11f2b9f87dda071a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2bf28c53ff08073a,0x1211011000011,[.raw 2 0x1d75ff5 25 0x53b0f3905350a3319300128021d0416060d320c2d15012b02]⟩,⟨2,0x6352ea0f3b6c0e74,0x1002010101110,[.raw 2 0x1ff7757 6 0x12f02013a02]⟩,⟨2,0x8735cb95643d7faa,0x110100011102,[.raw 2 0x35dfd5f 10 0x12e02013e0133013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3870.length) := [(0xe2b3608febec2ef4,3,13),(0x1f918d630cb3866bc,3,23),(0xbe5abcf0005defa2,3,40),(0x4a6983e830c652f3c,12,16),(0x1efc1907f8ae0a888,12,26),(0x2e4d689efc524098,12,33),(0x653ec4e1e26727f0,13,23),(0x4852bcbedda08a70,13,33),(0x100cd775cff01714,13,45),(0x768d8a0e797af6fa,13,55),(0x8cdc5ced2ae1c5b6,13,59),(0x92c2fa8f2c254854,13,61),(0x578e17e1b31e9564,14,51),(0x8428d534efae8b06,15,45),(0x155628993a68f817c,15,46),(0xf00996a77afdf3ce,16,46),(0x5c87ec25105a0482,16,57),(0x1c09033c169fa18a0,17,48),(0x1834d6d4599d822aa,17,51),(0x1bfaf470d2bfa70cc,20,36),(0x10f6a4ceac819fee,20,57),(0x1c753e063639bd9d0,22,36),(0xdc78f0a001de8e78,22,48),(0x187ae8c38431f9a02,22,57),(0xc27e5437a4a4d0,23,29),(0x9aa059332a53dcb0,23,36),(0xeb290776d76ec68,23,40),(0xcc320ea742d33f50,23,52),(0x11d4973ed29a2b538,23,61),(0x2b12e668c7bf3e30,24,36),(0x6668275d77e11c00,24,51),(0x371a38f9dd844544e,24,55),(0x2537793f4b82a62b0,24,56),(0x18ff4afe06ab59552,24,60),(0x420e6d225f078e7c,25,25),(0x13424ab22896209c,25,40),(0x612883bf7d51f1ea,25,48),(0x400bfaa577bcb25a,25,55),(0x19172fc03c6754f38,25,61),(0x4ead3e16cbeb7636,26,45),(0x2fbe038e387f9fb1e,26,51),(0x710c24cada8bb09a,27,61),(0x227d2933b35942a0,29,29),(0x19dee8ad058b2804,29,55),(0x28be1f13e5bd3248,29,59),(0x109ddeed155b0ad80,29,62),(0x3434257c7aa70010,31,51),(0x539ed70cf528f408,31,59),(0x2f2f9d310519a3f98,31,61),(0x4b202efd169b1caf4,32,36),(0x95c299c86b549324,32,48),(0x4662e66e16f51478,32,57),(0xe2f5569e33b0a47c,33,36),(0x17d2333fa411a6eb6,33,45),(0x65fa3703be77c438,33,46),(0xd559eb36a6b176bc,33,51),(0xff01e80adbe60026,33,55),(0x255ffc611107f8836,36,55),(0x1d39b123fc2b8ca6,38,45),(0x136fc3c676c92a20,38,61),(0x138d89a9e76e90c3,39,57),(0x19f0b10e95d8e441,39,61),(0x14729246bff11386,40,61),(0x26ccd7d76c936016,40,62),(0x401fe2c3b45d8d442,43,43),(0x173a491a9e0126936,43,60),(0x457cbb39942401f3,46,46),(0x10a2d68b959b08d86,48,51),(0x59e445ef4026ccfdb,48,54),(0x5b751b13b6c5a1588,48,55),(0x2dece601728919c8c,48,59),(0x14749cf26a5f74bfd,48,62),(0x1bbd37fe5c153ad3d,51,54),(0x2494aa2a21b218973,52,52),(0xe26879c79d79c910,54,56),(0x9b6e817465b3100e,55,59),(0xdda5932a3935e312,55,62),(0x2ae0934345c27c8cd,56,59),(0x9f5ef4f77db1b2d8,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3870 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3870

namespace W113Vega13.C00.N3871
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3871
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3871.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1cc2ebc7e94914788,0x210010000111,[.raw 2 0x3df7fd5 28 0x1380201fa3d01fa374b357d3002270d26141c64122811140d05d515]⟩,⟨2,0xf5f7a447fbdaf91e,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b020f3d1e3b0f390535143319300128021d0412060d2d15]⟩,⟨2,0x8423410bb902a172,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13b02012b020604]⟩,⟨2,0x1629ef9a218be940,0x1011011000211,[.raw 2 0x1d75ff5 8 0x13b020604012b02]⟩,⟨2,0x109692c69699c45ba,0x1001010201110,[.raw 2 0x1f77f57 10 0x12f02013a0224022306]⟩,⟨2,0x442e70c3cf055ae8,0x10110201100,[.raw 2 0x3dd7f5f 23 0x134020a3c0537053605350530052b02190612020d0f13]⟩,⟨2,0x684e04df4a6dc20e,0x10120101100,[.raw 2 0x3ddf75f 31 0x13402373d233b0a3805370f363730052e0621021a061910180213120d501b]⟩,⟨2,0x175ebf491ad2adbe,0x1211011000011,[.raw 2 0x1d75ff5 25 0xf3d1e3b0f390535143319300128021d0412060d2d15012b02]⟩,⟨2,0x2948ce66e33da4c0,0x210100011101,[.raw 2 0x3ddfd5d 10 0x12e02013d0131013006]⟩,⟨2,0x618a3e131f439a7a,0x110010000121,[.raw 2 0x35f7fdd 8 0x138020137020604]⟩,⟨2,0x72df3a72c58ddfd2,0x1002010101110,[.raw 2 0x1ff7757 6 0x12f02013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3871.length) := [(0x78aaaa08da1fff44,13,25),(0x125348b83f7ea2ad4,13,33),(0x10dfb3843f4375d50,13,36),(0x12de37a4b910bdee8,13,48),(0x60a69bb74327bf8,13,54),(0x748a859717cb1fe6,13,56),(0x2e7aedf82ed9beee6,13,59),(0xa50e582175305be0,14,45),(0xdf6113ff0be420,15,25),(0x8bdcdba59b2b1364,17,55),(0x196b1c482cfbfd3c0,17,57),(0x271d8289f5945532c,17,61),(0xb4f7501b8e8434,18,18),(0x2b387ac6501c4b5bc,18,55),(0x115c35007dd7dc62,19,55),(0x7abac9d7807ff29a,19,57),(0x4d54d1750dfd5728,20,25),(0x2aef95cd2cd44fa50,20,59),(0x19a83548a0b2967fc,22,36),(0x25822b24755f6793c,22,61),(0x27a9b144bad30320,23,23),(0x11d7aa0372cc5340,23,28),(0xff504f1b7c54420,23,40),(0x10f1c5704487d7e0c,24,25),(0x2cc58f107704f8cc,24,29),(0x174880805add6b704,24,33),(0x1b948bc9ccaab5f14,24,47),(0x356b2646ec18bfaba,24,51),(0xa880e0eac1006214,24,52),(0x1c46a4844e44a82,24,53),(0x9e77b53c6b1d2694,24,54),(0x18e005434ed85a54c,24,55),(0x22a6a6c58d0829bb0,24,56),(0x2029dc72d6f6452f2,24,57),(0x1dc4b7382da068944,24,60),(0xc8f5e4f18c14cb08,25,29),(0x31496a7e8b9b8108,25,30),(0x15a862a1f6e60546,25,40),(0x177dfe3bf2dc792,25,41),(0x520e1c2fd5548d60,25,44),(0x7ff131c36b4f9bfc,25,48),(0xa09f0fa0eff1fd76,25,52),(0x12876f78bbb543970,26,48),(0x1541879e56cfb9bc,26,57),(0x1d556c3b8594b7fb4,26,60),(0x100e0b94618de42ee,27,52),(0x62008550e4429268,29,29),(0x18434444b881434c2,29,46),(0xb9c2f0a115bfad1e,29,52),(0x1b1233eff7d036c36,29,57),(0x20066f0ff8d8901c,29,59),(0xa7a356abe0cea8,30,36),(0x584764da5a167018,31,36),(0x2a791abe16a31609a,31,51),(0xfeed3d077db3e72e,31,59),(0x7f92b929c2a05a02,31,60),(0xff26c07533e72e3c,32,52),(0x1258022c2336f0072,32,61),(0x4be29626c370ef67c,33,36),(0xcb6e6ad9c4469176,33,45),(0x2dd3e29336130978e,33,48),(0x2e5b780929159fad0,33,51),(0x70908eedad1eb4b6,33,60),(0x1e86400323e3945e,39,57),(0x244dff0ad4616f5c,39,59),(0x74e3600619c59950,40,46),(0xfdb0083e5eb6fa5,40,52),(0x2f7671f323b50da5,40,59),(0x9778844967ea48f,41,52),(0x238d052b29f607746,43,55),(0x17942554303fcaa32,43,57),(0x10c07a1637fd281b3,45,54),(0x9ca3841fa90c3351,48,56),(0x70b7d64b9619c397a,48,59),(0x6a42ea899cbee4dd7,51,54),(0x365a1cca947b2dce9,52,52),(0x1664c0e813619bcbf,52,56),(0x26483413992a0130a,53,61),(0x583cfce72dc805f59,55,59),(0x229bbdd60db861e0,56,56),(0x56500a5d32a2e75d,56,60)]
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
theorem conclusion : AffineWireTree.Solves t3871 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3871

namespace W113Vega13.C00.N3873
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3873
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3873.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1b04c047b562ff3617640,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b020f3b0f390535143319300128021d0412060d1e0c2d15]⟩,⟨2,0x479f1ba287664c44a410,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x32e9bbf59dcaea58db780,0x110101000210,[.raw 2 0x35ddff7 8 0x13902013d020004]⟩,⟨2,0xda0e33c62b64b1447ac2,0x1011011000211,[.raw 2 0x1d75ff5 8 0x13b020604012b02]⟩,⟨2,0x210b3405798f2089ed7ca,0x1011010000112,[.raw 2 0x1d77fd7 10 0x13b02013c0224022306]⟩,⟨2,0x2e7684e3c330566205b68,0x1001010201110,[.raw 2 0x1f77f57 10 0x12f02013a0224022306]⟩,⟨2,0x173be0ecd4f7f9cac74,0x1001010111201,[.raw 2 0x1f7757d 8 0x13d020004013902]⟩,⟨2,0x53ce231877e8bc8c29fc,0x1001010111200,[.raw 2 0x1f7757f 8 0x13d020135022404]⟩,⟨2,0x272179eab3892fa26f4c6,0x10210101100,[.raw 2 0x3df775f 23 0x134020f3c0a390a380537021d041902180213280c1413]⟩,⟨2,0x71b88049c941766a9a9e,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x132020537053605350a300a2b1423021d021c041902131915]⟩,⟨2,0x1a3a19f23b816cefd6c8,0x110101210001,[.raw 2 0x35dddfd 10 0x13a0224022306012f02]⟩,⟨2,0x8c7d97d7d1cf634ce04a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13d022404012c02]⟩,⟨2,0x1ff533bab19f2f2647960,0x110010000121,[.raw 2 0x35f7fdd 8 0x138020137020604]⟩,⟨2,0x10d8485fbef7ddd713036,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3873.length) := [(0x6e0deb35fd3762b161054,3,13),(0x2367d97f6667184b23798,12,16),(0x8ed8c8e83c6f483b18d74,12,18),(0x14e95562fcaac97f54fd2,12,42),(0x884a716a42ec122d13e8,13,13),(0x1200a465f90580b679746,13,54),(0x2962e6909d345b5dabf8,13,59),(0xd39dd40cef693397942c,13,60),(0x77443682cc422df71d8a,14,45),(0x242a915d196edf6da37e8,14,51),(0x38e809c88d6c9d0265d6,14,55),(0x1873f1a938234f9a3464,15,25),(0x1d933e0e7eb1db38cf7c4,15,46),(0x3e0c4fb6f85e7198cb14,16,25),(0x2236ba958b89d8f2ed682,16,46),(0x587c766821e83fed779bc,16,61),(0x18992ee66214e28a63614,17,36),(0x28bd95820e821dbf14774,17,55),(0xaae694625f367adbd2f4,18,18),(0xe0d29b5a20cf67393c98,18,36),(0x38dfa7088a63604e262fa,18,55),(0x15f7f96bd7c525b829250,20,25),(0xbc67d176305e8c3a7546,20,59),(0x5c1a31a982016a05537c0,21,36),(0x6a7160bd8450944f13d82,21,48),(0x24db69f6a224307405ebc,21,57),(0xcaefcf9ea968860c5f168,22,36),(0x4682b033276b803bcb52,22,48),(0x27ba130587e1d92e6a8ae,22,56),(0x6e9198bf169d4fecfd8c,23,29),(0x26096ab2ec0cd35f67ae,23,40),(0xe21f818cf130b59d7d66,23,56),(0x61cfff62734e2b969fb5c,24,34),(0x1178a911308034f6f74de,24,59),(0x1f612c118132fe5850dac,25,32),(0x16f5783d98311e8dcc04,25,39),(0x8b535fd45ce58515f9c,25,40),(0x21f37b71b82fe7379a174,25,49),(0x95c029779947f1ffbb52,25,51),(0x341382a6b89a76b7f5a40,25,52),(0x542d89445adfb6bd34c1c,25,55),(0xc109abe9ce95c8319218,26,46),(0x79d25ca3b45cd0bff1a8e,26,51),(0x1f0197a1212492a81c8c,26,56),(0x12be20324350fe2ec89fe,27,59),(0x4adcbe3171c6bafe1884,29,48),(0xd3266ca18c0cb8f94f6c,31,45),(0x445dd81f55f898c714bc0,31,51),(0xc65ceb775a402c80c60c,31,59),(0x1521a47f45a3274929b4,32,32),(0xb415e1af4fd4a320b36a8,32,36),(0x16dddcf72ec6b876d768a,32,57),(0x50b34ac2c7bbd5b378ba4,33,36),(0x305e277bab82e3b74552e,33,51),(0x406c65a26362e83b4fb2,36,38),(0xc860c7c9d64894939c16,38,51),(0x51d44f25722515ae230f,38,52),(0x4dc1977a56e3afb201f5,38,57),(0x3eaebc6c49a1a9ee19a2,39,57),(0xb709ba111f2bc90f19a,39,59),(0x5259f2ebe2ea89a8af4d,39,60),(0x73fab4dc73661132155,40,46),(0x12be32b4ae2b88f4db5ce,40,52),(0xe9a156107e55fb8b9e23,40,54),(0xfeb10daf278e9ade2ee4,40,60),(0x21a664bd5f924b14bca8,41,52),(0x4a717ae77cd19ffa8,41,59),(0x8d61a84a68ce99e60a84,41,60),(0x4829858a9c8c08e5b525,41,61),(0x8fe01498dd35ee991c8,42,50),(0x500130a050f3b3e8af0f7,43,43),(0x6709e15eb96911857acb4,45,45),(0x47552d5181dcb4ddaf7ba,45,57),(0xbdc4864a3879a182a262e,52,52),(0x8607e930b178ffe763114,55,56),(0x9827e2e131aedcbb35d7a,55,61),(0x35cf7331e9bba14da9c39,56,61),(0x3ddebc95a5756b9685bfc,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3873 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3873

namespace W113Vega13.C00.N3874
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3874
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3874.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4c42344081055e92f8,0x1211011000011,[.raw 2 0x1d75ff5 28 0x323d193b1937193532334b30042801271e0e1e0d640c01e117012b02]⟩,⟨2,0xc71e7b1becdb31bc0e,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b02323d193b1937193532334b30042801271e0e1e0d640c01e117]⟩,⟨2,0x3243aa3db8d010c3ae,0x1011011000211,[.raw 2 0x1d75ff5 8 0x13b020604012b02]⟩,⟨2,0xd3cbe54f5871c480e4,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13b02012b020604]⟩,⟨2,0x3d3eca4732b73ed5c4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013d02]⟩,⟨2,0x71343fea15377acc74,0x110101010021,[.raw 2 0x35dddfd 8 0x13d020404012f02]⟩,⟨2,0x12df92838c7bd2750c,0x1001010201110,[.raw 2 0x1f77f57 10 0x12f02013a0224022306]⟩,⟨2,0x77531124061b1727c8,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f02013d020404]⟩,⟨2,0xa646a5edb6681e376,0x110201000011,[.raw 2 0x35fdff5 22 0x13d02012a01290128012701261421141a461801af11]⟩,⟨2,0x63f20aa66d446aefce,0x110201001011,[.raw 2 0x35fdf75 25 0x13d013c013306053d053a053905380a23021908180a0c0a11]⟩,⟨2,0x1fcd64b0a1ecd8177a,0x110101000021,[.raw 2 0x35ddffd 23 0x13d020537053605330530052f0220021a0418020d0f13]⟩,⟨2,0x2546918fb0fe4e87d4,0x10210101100,[.raw 2 0x3df775f 23 0x134020f3c0a390a380537021d041902180213280c1413]⟩,⟨2,0x6b82498e479f798ad6,0x10120101100,[.raw 2 0x3ddf75f 19 0x134020a30052b022102190218040d140c0f0f]⟩,⟨2,0x10bca528a29db450fc,0x1001210110100,[.raw 2 0x1f775df 25 0x53d053a053905380a23021908180a0c0a11013d013c013306]⟩,⟨2,0x6f5fb750eb41f8df78,0x110010000121,[.raw 2 0x35f7fdd 8 0x138020137020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3874.length) := [(0x1734a600acf08724df8,3,14),(0x105c8e93ba727169c6c,3,32),(0x4e7fbd0b8e8f3ee95a,3,40),(0x25b4d3b28e2d538f498,12,17),(0x31c81ace9aebcd80c14,12,26),(0x578de29bd34c1e8146,12,42),(0x98b82b4ebcb7114c04,13,13),(0x84662ffb224d95f648,13,36),(0x8979b4d0f68b98ec88,13,46),(0x1359e66ce815abf9f92,13,59),(0x1e173fc49431a5ef214,13,60),(0x8dac0580cf66703cf8,14,45),(0x3152b03e3c746ba2ce,14,51),(0x9ecea96becf835c52e,15,51),(0x89d1801aedf71d3c20,17,48),(0x1dedc8d4c37d6ce5a,18,43),(0x128ca81ad25559be0ea,18,47),(0x6ffaac6866d6066438,18,51),(0x111102b02edf5f6c74,21,25),(0x102f4eb0b96b3a266b8,21,48),(0xb2d081ff89c8f61fa6,21,52),(0x19b48a19f7a4c78a018,22,48),(0x17f532e2e72e99c144,23,25),(0x5ed1c6f95aa40c2a0c,23,51),(0x1a652d733ed258321ac,23,59),(0x1e9f3ad705bfb7c80,24,38),(0x7acff74057df3b150,24,39),(0x1de3060d62b102d644,24,40),(0xc766612b2df6760a50,24,55),(0x15e66b66f8da83afa26,24,57),(0x3b811ee85b922859a4,25,25),(0x73c6b351abcb46a058,25,28),(0x500e9a712e312875c0,25,29),(0x1cd534cfb7ad02dd38,25,32),(0x2ae242bf320cfd7bd4,25,33),(0x14e0a460c97c76a378,25,38),(0x35a0958ae1b3f1b22,25,39),(0x46513573515e5d844,25,40),(0x69149cc01a6d10166,25,41),(0x2d14831a19fce5f0070,26,51),(0x61a84e9e161e484358,27,61),(0x1581e975529887c1080,29,36),(0x10c22a4054cb84725ce,29,52),(0x16d5f2b09cb7f9bae9a,29,61),(0x20b646290485b1d7812,31,51),(0x3ec29d6fd2dba1bca8,32,32),(0x4eca0816e1bc66901c8,32,36),(0xff7d23f00bdbc3a46a,32,43),(0x6021d8a0bc2b83030,32,45),(0x3c1a7f55acb59021c0,32,48),(0x1761f5d7e294924394a,32,51),(0x2a4026917ee23d8ef42,33,61),(0xccdbfea9381251c52,36,38),(0x1ee9bb8065750baddc,36,40),(0x41e51f932554adc11,38,45),(0x176ee5720dbb4a4b37,38,48),(0x1b0c33c1f3231c16b3,38,52),(0x33d42a5a41dfae0369,38,57),(0x257c084830adb39f64,40,46),(0x18788ea5e1c52c5a3a,40,52),(0x82b07fa5eb622b2b3,40,54),(0x167182a1568220e1e2,40,59),(0x1d73b5dbb82b0a20e8,40,60),(0x18d730345a3a2d1610,41,60),(0xfad0c4fffda153f63,42,51),(0xc344e7d5c41bd5f61,42,61),(0x133ceccf8bcba60d8e,43,55),(0xadfe4adff2b1c8420b,45,54),(0xb285857020178cfa63,46,51),(0x5484b1f5f81ecaeffd,48,55),(0x2121959ca37e14a7ad,48,58),(0x29e70cd20179cc1683c,48,59),(0x19eb6d2713512ccfe6b,52,52),(0x23d837056af1733676f,52,59),(0x111d4cea6e129ea8802,55,56),(0x34980ec65751e4b24a6,59,59),(0x2b0d7091e35b4d04b89,59,61)]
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
theorem conclusion : AffineWireTree.Solves t3874 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3874

namespace W113Vega13.C00.N3876
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3876
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3876.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2c1c0309478f2,0x210010000111,[.raw 2 0x3df7fd5 24 0x138024b3b4b37193519300428012732110a0d640c01e113]⟩,⟨2,0x1be91c1427832,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x6259b832d33a,0x1210010000111,[.raw 2 0x1df7fd5 34 0x138020c04193c02933b323a7d37019635193464300228032632230a1c321802c519]⟩,⟨2,0x2869b9776910,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13c02013b02]⟩,⟨2,0x8d9944daf42e,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5380a22021d0218021604150a0c0f0f013b02]⟩,⟨2,0x1309db05da460,0x1001010201110,[.raw 2 0x1f77f57 10 0x12f02013a0224022306]⟩,⟨2,0x15904e05335b0,0x10120101100,[.raw 2 0x3ddf75f 19 0x134020a30052b022102190218040d140c0f0f]⟩,⟨2,0x1dc268c3ef5e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x634e81b71eba,0x110101210001,[.raw 2 0x35dddfd 10 0x13a0224022306012f02]⟩,⟨2,0xb0b3a19f8f8e,0x210100011101,[.raw 2 0x3ddfd5d 12 0x12e02013b01310130020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3876.length) := [(0x15109c4a8c882a,0,55),(0x3cd9aca71d9d8,12,17),(0xd8e8a3ebb2b0,12,18),(0x9d34ed5b01ff2,12,59),(0x29f7e8fce2598,13,25),(0x258decbb6a274,13,36),(0x4bd5cb045f85c,13,46),(0x17ea73b22e07c,13,48),(0x14a9cf7963c2,13,52),(0x92990bd29362,13,56),(0x145ce77fcd96,13,57),(0xa3112bad4127a,13,60),(0x31f08d31f20e,14,57),(0x221bb54f24314,15,57),(0x1a3628b44dd0,18,55),(0x99891c9006c,20,25),(0x31a9a540852c6,20,57),(0x2ecd8cc9319a,21,57),(0x85f269db9b10,21,59),(0xa7001bf19600,23,35),(0x1da6357ce621a,23,50),(0x563034bf0637c,23,52),(0x5ae34e2fc5f6,23,55),(0x1f8138afd2608,24,25),(0x1d38dc2b8e4e2,24,43),(0x19b1a7560f5aa,24,48),(0x6a4cc6a43a670,24,51),(0x253b433c3afd6,24,52),(0x5ae3ac5763348,24,55),(0x403e9b6320170,24,56),(0xa7d67736a22c,24,57),(0x22394f7dc8852,24,59),(0x5f6b2ffbfc94,25,29),(0x8f92a1256c50,25,31),(0x28d6374a803e,25,40),(0xe5b7683be08,25,41),(0x13320e360d3c0,25,48),(0x2dc075078d92c,25,56),(0x428bbfe6107ec,26,51),(0x8f6d4b1cc26,26,55),(0x1edb740a3c140,26,57),(0xdbb940fc410a,26,59),(0xd3eb061681c,27,52),(0x9268474c31cc,27,57),(0xb9782577b80,29,29),(0x448c290aee940,29,36),(0x1a15f20169a3c,29,48),(0x1fad062be34ce,29,52),(0xdb130c75fa1c,31,51),(0x90be28588730,33,36),(0x110db46df14ba,33,50),(0x4f5a661ab886,33,51),(0x33526a0acd7d6,33,57),(0xdb4a9bab74942,35,59),(0x19c8716b8f933c,36,51),(0x3553c2cdf1694,36,56),(0x9fb89f12e29a,38,57),(0xd93eb8ff16fa,40,46),(0xe8d7c1b361ef,46,48),(0x2ae5f1be5349c,46,55),(0x51a9c301fd9cf,46,59),(0xba399b057a96,47,51),(0x12997bdab3716,48,51),(0x8ff86e3ffbded,48,54),(0x6e7b5d5a12457,48,60),(0x5ee2d03a1e419,50,53),(0x83f275d568558,50,60),(0x5b94a388c22a6,51,54),(0x2d3c5b031703f,51,60),(0x307821bffb593,52,52),(0xdb4ebb30133e2,52,56),(0x1931477cf3fc1,52,58),(0x22fb84f1aa02a,52,60),(0xb92e6ce8a05a4,53,55),(0x2865b0f27dc36,53,59),(0x4737fb13629f7,54,59),(0x46099de65a8f6,55,55),(0x72612492e1eee,56,56),(0x4d053d38cc084,56,57),(0x655522640236e,56,60),(0x34ebd458435d3,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t3876 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3876

namespace W113Vega13.C00.N3878
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3878
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3878.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3d71c,0x210010000111,[.raw 2 0x3df7fd5 26 0x138024b3b4b37193519300127042628120a110a0d640c01e115]⟩,⟨2,26004,0x210010001111,[.raw 2 0x3df7f55 33 0x13802030402933c323a643701963532314b300328022632180a1204a60c02c517]⟩,⟨2,14083,0x1210010000111,[.raw 2 0x1df7fd5 34 0x138020c04193d01e13b193a7d37019635193464300328022632230a1c321802ac19]⟩,⟨2,0x18fb1,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1d8ec,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f02013c013a0133020008]⟩,⟨2,97083,0x112101010001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,20386,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,42853,0x1002010101110,[.raw 2 0x1ff7757 6 0x12f02013a02]⟩,⟨2,55128,0x10120101100,[.raw 2 0x3ddf75f 19 0x13402053c0a300221021a0218040d140c0f0f]⟩,⟨2,54544,0x1010210101100,[.raw 2 0x1df775f 21 0x132020a3905370a300a2e021d0419021802120f11]⟩,⟨2,10201,0x100101211001,[.raw 2 0x37ddd7d 8 0x13b020004013102]⟩,⟨2,0x2219f,0x210101011100,[.raw 2 0x3dddd5f 10 0x13d0201300222020c06]⟩,⟨2,36110,0x1010120101100,[.raw 2 0x1ddf75f 23 0x13202053d053b05380a30021d021a02190218020d0f13]⟩,⟨2,28864,0x210100011101,[.raw 2 0x3ddfd5d 36 0x12e0203903c193701963301af3103a93001c82f0128092764233212460d04a60c04f119]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3878.length) := [(4491,0,0),(9645,0,1),(9328,0,2),(8406,0,3),(9712,0,4),(9180,0,5),(8217,0,6),(10640,0,7),(8508,0,8),(9320,0,9),(7574,0,10),(8242,0,11),(9089,0,12),(0xd6182,0,13),(0x1a236,0,29),(0x3b39d5,0,50),(4526,1,1),(8775,1,2),(9317,1,3),(8725,1,4),(9425,1,5),(9210,1,6),(8245,1,7),(9579,1,8),(9867,1,9),(9649,1,10),(9103,1,11),(9158,1,12),(4498,2,2),(9572,2,3),(8733,2,4),(9208,2,5),(9696,2,6),(8214,2,7),(9536,2,8),(9091,2,9),(10062,2,10),(9609,2,11),(9169,2,12),(4745,3,3),(10085,3,4),(8124,3,5),(9112,3,6),(8978,3,7),(9444,3,8),(8043,3,9),(9024,3,10),(9893,3,11),(9139,3,12),(4660,4,4),(9083,4,5),(9626,4,6),(7721,4,7),(9710,4,8),(8693,4,9),(10338,4,10),(9765,4,11),(9120,4,12),(4905,5,5),(8362,5,6),(11188,5,7),(8044,5,8),(9611,5,9),(7628,5,10),(7869,5,11),(9139,5,12),(4635,6,6),(9604,6,7),(9060,6,8),(8200,6,9),(8821,6,10),(9651,6,11),(9115,6,12),(4921,7,7),(8133,7,8),(9908,7,9),(9772,7,10),(7965,7,11),(9129,7,12),(4956,8,8),(8858,8,9),(9247,8,10),(9967,8,11),(9141,8,12),(5356,9,9),(7953,9,10),(7997,9,11),(9120,9,12),(4116,10,10),(9832,10,11),(9151,10,12),(0x580e5b,10,36),(5263,11,11),(9134,11,12),(4562,12,12),(0x1f9c2,12,18),(0xbaa1b,12,36),(35062,12,40),(0xc899b,12,45),(0x27509d,12,54),(84249,13,36),(58785,14,48),(71042,14,52),(0x1cf3b,18,55),(54720,21,50),(21097,22,24),(0x780eb,22,48),(0x875be,22,61),(71038,23,29),(1680,23,40),(0x380f2,23,50),(74270,23,56),(0xcdefc,23,60),(0xef3a6,24,36),(87440,24,47),(0xb75f3,24,51),(0x6aae6,24,55),(0x2bab8,24,56),(0x358e4,24,57),(0x186747,25,48),(59456,25,50),(0x420f5,25,51),(0x26130,25,52),(0x45255,25,55),(0x76526,25,56),(17623,25,60),(44018,26,55),(0x57e69,29,53),(17814,33,55),(0x135f28,36,46),(0x3b88c0,36,51),(0x1dcd43,36,55),(0x204fc,36,61),(48394,40,46),(21898,40,53),(19825,40,57),(0x2a0667,46,48),(0xa30b9,46,52),(0x8992c,46,55),(53134,46,57),(0x1cb2c0,46,60),(27943,47,47),(0x61c92,47,51),(0x7f1be,48,50),(0x117406,48,56),(0x19d0ed,48,57),(0x8b7b7,48,61),(0x19d92c,50,53),(0x4642b,52,52),(0x23cee,52,53),(0x11fce0,52,56),(0x1f9535,53,55),(0xf85e3,53,60),(73338,55,57),(0x93588,55,60),(0x139792,56,57),(0xf4f1d,56,61),(0xb7cc7,57,57),(0xb4e56,57,60),(0x9130c,57,61),(0x58c0e,60,60),(35053,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x19b2d,![0,0,3,0,0,4,0,-4,-2,-2,-4,2,0]),(174,![31,-19,-20,16,-26,26,20,-33,6,13,40,1,0]),(168,![0,24,1,-10,-2,-11,-20,-30,24,40,-10,-3,0]),(0x2e4e1,![4,3,3,1,-2,-3,-3,1,-4,0,3,2,0]),(1093,![30,-1,-21,19,40,3,-20,-5,3,-11,-8,-10,0]),(282,![23,0,-12,-23,-21,37,-13,37,-26,32,-21,-40,0])]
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
theorem conclusion : AffineWireTree.Solves t3878 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3878

namespace W113Vega13.C00.N3879
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3879
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3879.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x911ae71b568dcb5aa3e9a0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x75435c34ae0b24b6106b60,0x210010000111,[.raw 2 0x3df7fd5 26 0x138024b3b4b37193519300127042628120a110a0d640c01e115]⟩,⟨2,0x7b53b6bdd8ec6aaee8a18,0x210010001111,[.raw 2 0x3df7f55 29 0x138020304143d2d3c143a14370a350530012602180611040e460c4117]⟩,⟨2,0xb7f3ff99d7767b512e7f6,0x1210010000111,[.raw 2 0x1df7fd5 34 0x138020c0401fa3b323a7d37019635193464300228032632230a1c3218320302c519]⟩,⟨2,0x1d330c0ec8ec2f869e65c6,0x110100210100,[.raw 2 0x35dfddf 14 0x13c0131012e06013d0206020306]⟩,⟨2,0x225462d10f611ae87a798e,0x110100211100,[.raw 2 0x35dfd5f 29 0xa3c143819370535053405331e2e01260a231e220c204117013d020604]⟩,⟨2,0x8e7b23133e55f2eb4078e4,0x110201000110,[.raw 2 0x35fdfd7 30 0x1390202933d4b3801af3702932e04290b28281f281a6e18018c1705d515]⟩,⟨2,0x17f7d4cdcef07bb55e98de,0x110101000120,[.raw 2 0x35ddfdf 23 0x139020a3d053b05370534052e041a0219040d14031413]⟩,⟨2,0x24626b337d2a32538b1544,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d02053d05380537052e0a2206190218020d1411]⟩,⟨2,0x91acf5f88dd220f40fe22,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013d02]⟩,⟨2,0x2d0dc29f7b5585cb11fa62,0x1001010201110,[.raw 2 0x1f77f57 14 0x12f02013d013b013a013601320a]⟩,⟨2,0x34a8132613ecd9277751d4,0x110101210001,[.raw 2 0x35dddfd 14 0x13d013b013a013601320a012f02]⟩,⟨2,0x689b70523b1e17a151d82,0x10120101100,[.raw 2 0x3ddf75f 19 0x13402053c0a300221021a0218040d140c0f0f]⟩,⟨2,0x12f87f0aa8f2f094b1f138,0x1010120101100,[.raw 2 0x1ddf75f 23 0x13202053b053805360a30021d02190418020d0a030f13]⟩,⟨2,0x1e62f935cae702eb3e477a,0x1011010200111,[.raw 2 0x1d77fd5 22 0x233d3c313c2e012a01290a1a0a161815019111013b02]⟩,⟨2,0x3465e83cbe6b7ca56afab2,0x1001210111001,[.raw 2 0x1f7757d 30 0x2933d4b3801af3702932e04290b28281f281a6e18018c1705d515013902]⟩,⟨2,0x6ad2879eff9a82c098d0,0x1001210110001,[.raw 2 0x1f775fd 35 0x3c23d643c02933a643201fa2e0229032802de24641901aa181e0e0a0d04d819012d02]⟩,⟨2,0x247a7e8619219876bde7e,0x112101010001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x2b7facb47f5c50223ac9ce,0x101201010011,[.raw 2 0x377ddf5 21 0xa3905370a300a2e021d0419021802120f11013202]⟩,⟨2,0xe03265b93ddf9d938428,0x1001010111021,[.raw 2 0x1f7757d 23 0xa3d053b05370534052e041a0219040d14031413013902]⟩,⟨2,0x8b9811b15cdf040839236,0x1101021010011,[.raw 2 0x177ddf5 19 0x53c0a300221021a0218040d140c0f0f013402]⟩,⟨2,0x10cea258776d70a5b6d760,0x110010000121,[.raw 2 0x35f7fdd 8 0x138020137020604]⟩,⟨2,0xa86dd65355adcd62d0d5e,0x1010120111100,[.raw 2 0x1ddf55f 23 0xa330f320a2e0a240420021d04190618040d1913013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3879.length) := [(0x72abd4d3c860404c097c6c,6,40),(0x1ca9cfb148311bcd770066,12,39),(0x1bf61a84ca882c34e1305c,12,40),(0x27c580b410d08d03a816e4,13,13),(0x2ee933281495ca69de118c,13,14),(0x2124709313d7b5e5417fc4,13,23),(0x565f259ed8b82a08e739ec,13,31),(0x68185c216b561bbd09bac6,14,46),(0xede47a0f835f75e7a8506,14,55),(0x11a76127bf7f61e7cd24666,15,46),(0x1046e35efc9704a8b9ccfe,15,53),(0x2fba299f07b1efd0b14622,16,53),(0xc9fc3e1254da1041ceb750,16,54),(0x912fb5568bb5c1e00e28,17,18),(0x5bebbd354d59097d5813aa,17,43),(0x1290299d1550c4a8005dee4,17,55),(0x2c8632e775997830f8d886,17,60),(0x203d9185ca8a9c928758fe,18,46),(0x1d7fb547af26f0515422,20,57),(0x3a4a106b6489b1c31a9998,21,48),(0x573a387c6bcac8f301a084,21,55),(0x6e79a20edce27de2f69e3e,21,60),(0x9e5e8f82513e819ec583c,23,40),(0x5434749a2ed17fe7a8b5c,24,35),(0x10f7047895bc524020f2e4,24,39),(0x70c1c07e896b08d71d172,24,40),(0x167f3e345c82395c2332,24,42),(0x73d9268c35fdbfc11a5798,24,51),(0x3e03a5676275df688e396,24,60),(0x12e7fd015a314371d74c354,24,61),(0x880d5c09f572d64d160f8,25,29),(0x8fed392e255cd8af23624,25,48),(0x64bb05575810370c8651a,25,60),(0xc1786d0c11dcb864563f4c,25,61),(0x87567da0f637c9f775ff1c,26,56),(0x72f87fc026aa0d12bd0f9c,27,52),(0x9b586639c1bd862f0a0f0,27,56),(0xfda192399abf7d23f990,27,57),(0x242c946c42f7807cd7086a,28,46),(0x2da204484f84b1b2478f34,29,29),(0x19c5c1fc33aebbbf7cb046,29,48),(0xc720dfb399f113b0bff5ac,29,53),(0x9673c81ff674a1352a60d2,31,51),(0x736b31327661b4d16d1852,31,57),(0x29f1190247c77b44e18fde,32,43),(0xaa7c6ee8d00c0df66b029c,32,55),(0x129e7ba13952d820a07ba46,32,60),(0x6ed02466ab1097f26de6a0,33,45),(0x1f39e7e3ebdaa896777570,33,48),(0x10a7f43edb1cb168055ca1,38,46),(0x3767acea3ee6f880ef87e,38,50),(0x3e0851b92c0e457ea67ee,38,52),(0x1f460685d97273b0519666,38,61),(0x51d6fb0ce04a7efaa8e2e,39,46),(0x1199d5aed977725d592496,39,51),(0xc0ec5551686f30be297be,39,54),(0x2e585c94a35a1c027efc9b,39,57),(0x2c8682ca345c18a7157764,40,46),(0x3362317bc9ee77da928f4,40,54),(0xb8c70a7cd2203f7bd9990,40,58),(0x3c218f6376a70495acb77,41,53),(0x20df986db3c6140e64dcd,41,57),(0x135c5fe5981e045fa71407,42,46),(0x27dc5440a677e0d1ee854,42,52),(0x4ade219161b73136678007,43,43),(0x4c41367a303129903614ed,48,54),(0x1eb46d31df665b15c3805b6,52,52),(0x137ffbb0ff4c063bfb972d9,54,55),(0xd179a26c227a4fe41b794,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3879 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3879

namespace W113Vega13.C00.N3881
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3881
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3881.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x12241ab510605156,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x9a8635dadcd7be6,0x1011011000211,[.raw 2 0x1d75ff5 8 0x13a020604012b02]⟩,⟨2,0x2e1fa18ec69e5b30,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13a02012b020604]⟩,⟨2,0x1c44f1f3006daf6a,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d0205390a3805370a22021d061902180a0c1411]⟩,⟨2,0x16b8e248e938d6da,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,0x107eb8908e3e3a6c,0x1001010111002,[.raw 2 0x1f7757f 8 0x139020135022404]⟩,⟨2,0x3083eb5ee0b2d354,0x10120101100,[.raw 2 0x3ddf75f 19 0x134020a30052b022102190218040d140c0f0f]⟩,⟨2,0x98040e918f54d64,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x15f0aefa4ee263a2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xef7f064d06f5cb2,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013a020604]⟩,⟨2,0x1b779a9ed862db18,0x110010000121,[.raw 2 0x35f7fdd 8 0x138020137020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3881.length) := [(0x47d2fb10e6020aa,3,39),(0x3039bf4548a071e6,3,40),(0xb8fa272388ecbd60,12,18),(0xb3c80116e9e94f8,12,24),(0xed40dd4b899324bc,12,26),(0x47d5c607aaeec998,13,48),(0xee5d9700cba742c,13,57),(0x1f645396ad41b52,14,55),(0x111ca4fa278d7bda,16,46),(0x666a1adbcf4b280,18,24),(0xff2e01619746528,18,58),(0x27404f518fe97d38,20,58),(0x15184a661666e8a8,21,36),(0x105f4fc4218aaef4,21,48),(0x1c31257dcd0164aa,21,55),(0x6d25dd42f29acde2,22,48),(0x4564f6dd9e782810,23,29),(0x13851ca728875d0,23,50),(0x727f21c11462a0be,23,52),(0x113de6976a7b55764,24,35),(0x166f4c4939dfd398,24,50),(0x494b4a100b3c8ee,24,51),(0xb036cb7e22fde46,24,53),(0x579bbcb2aa7ebf0a,24,55),(0x38aabce0b96a1258,24,58),(0x3029617fd564478,25,29),(0xd9da80fd68e45cf0,25,35),(0x2754ecbd13a19f4,25,39),(0x4e3b0395b828f2e,25,40),(0x4638b6205f45cae,25,51),(0x418bc18266de1af8,26,51),(0x33b90e42508f1050,26,55),(0x18582e8ffb564634,28,45),(0x4a68401d268e9ff0,29,52),(0xc0c676dd6d70cb48,29,54),(0x40aa69226fa458e,29,57),(0x24531b8fd005472a,30,45),(0x3deeb9e0e52424ba,31,55),(0x69c3de229f47d650,31,58),(0x5a0396102dfa2734,32,36),(0xb960575b4575546,32,45),(0xc895bd48cf0ad6e,32,48),(0xbb61bfbc047cd38,32,55),(0x9494b047b6a7ffbc,32,56),(0x3fa43fb917d890,33,39),(0x15c562c506adcb2,33,40),(0x1cb00bb6fa4ce60c,33,45),(0x65b78de01898b40a,33,51),(0x1bcbee89bd65b2f2,33,56),(0xbe9f1d19001c50e,36,39),(0x7f725e5e9c37faa,36,40),(0x431b32d4e43dc8a,36,42),(0x69e9ccef00110b92,36,50),(0x10c39f4da2e68481a,36,53),(0x584932fbf82abbb,38,45),(0x2833a826407806d,38,48),(0x743c6fb08ebff95,39,45),(0x373ba55960bcad,39,58),(0x2e48591a9676e14,40,57),(0x112d0c78a58c5722,40,58),(0x28fd353342baa1f,41,45),(0x2ec2e8166f9830,42,45),(0x52c5426a69d5abf,42,58),(0x66c39d3a5997fd37,43,51),(0x19bac233aeb89368,43,55),(0x4df13da199a6d71a,46,46),(0x23055eddd159dbbc,46,55),(0xc7eb3f574f25e5a6,48,53),(0x14c1c2f03b018bd83,48,58),(0xbc866d16b755df6a,50,52),(0xe0e09435d20123,50,58),(0x14dd5c7403792a078,51,54),(0x23d8be9a363360c2,51,56),(0x540eac578612547a,52,52),(0xfc9b39271f2260b,52,55),(0x9b430e183d349346,53,55),(0xdc15bbf33ae39c8,54,56),(0x19e5ad9d8a7377f4,55,56),(0x12f2cf0cb810bc314,56,57),(0x1a0f52cb8a0af81a2,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3881 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3881

namespace W113Vega13.C00.N3882
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3882
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3882.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xaba3c0f,0x210010000111,[.raw 2 0x3df7fd5 26 0x138024b3a4b37193519300127042628120a110a0d640c01e115]⟩,⟨2,0xf87d877,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x391fe17,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x228f90a,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5380a22021d0218021604150a0c0f0f013a02]⟩,⟨2,0xa1cdb60,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,0x59bbb4e,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d0205390a3805370a22021d061902180a0c1411]⟩,⟨2,0x57c641e,0x10110201100,[.raw 2 0x3dd7f5f 27 0x134020537053605350530052b1423021904130212020d140c1917]⟩,⟨2,0x2d85026,0x1011010200110,[.raw 2 0x1d77fd7 8 0x13102013a020004]⟩,⟨2,0x1b4877b,0x10120101100,[.raw 2 0x3ddf75f 19 0x134020a30052b022102190218040d140c0f0f]⟩,⟨2,0x155e941,0x100101211000,[.raw 2 0x37ddd7f 19 0x13a0205380a22021d0218021604150a0c0f0f]⟩,⟨2,0x8602aa,0x100101211001,[.raw 2 0x37ddd7d 8 0x13a020004013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3882.length) := [(50539,0,0),(0x18e3e,0,1),(0x18c94,0,2),(0x18ccb,0,3),(0x18b87,0,4),(0x18d40,0,5),(0x18c08,0,6),(0x18d82,0,7),(0x18b53,0,8),(0x18bf9,0,9),(0x18b65,0,10),(0x18c08,0,11),(0x18bf7,0,12),(49949,1,1),(0x18ca6,1,2),(0x18cad,1,3),(0x18d2b,1,4),(0x18e46,1,5),(0x18b62,1,6),(0x18be2,1,7),(0x18f45,1,8),(0x18c67,1,9),(0x18e01,1,10),(0x18c02,1,11),(0x189d5,1,12),(50570,2,2),(0x18c05,2,3),(0x18cff,2,4),(0x18b7e,2,5),(0x18d8f,2,6),(0x18d60,2,7),(0x18b5e,2,8),(0x18c27,2,9),(0x18b85,2,10),(0x18d4e,2,11),(0x18e7e,2,12),(50701,3,3),(0x18cc4,3,4),(0x18b81,3,5),(0x18cde,3,6),(0x18c61,3,7),(0x18c91,3,8),(0x18cf8,3,9),(0x18d3c,3,10),(0x18c5b,3,11),(0x18cef,3,12),(0x2c0c02ca,3,49),(0x36151681,3,55),(0x7c887b11,3,56),(50719,4,4),(0x18d67,4,5),(0x18b5a,4,6),(0x18bfb,4,7),(0x18cff,4,8),(0x18d6e,4,9),(0x18dc2,4,10),(0x18a49,4,11),(0x18b0a,4,12),(50262,5,5),(0x18dbd,5,6),(0x18cc2,5,7),(0x18c05,5,8),(0x18d14,5,9),(0x18e31,5,10),(0x18ce6,5,11),(0x18e6a,5,12),(50511,6,6),(0x18db9,6,7),(0x18ce4,6,8),(0x18c6e,6,9),(0x18d4f,6,10),(0x18b00,6,11),(0x189a7,6,12),(0x3a44b0a0,6,55),(50285,7,7),(0x18d12,7,8),(0x18c6d,7,9),(0x188e5,7,10),(0x18fa4,7,11),(0x18f04,7,12),(50525,8,8),(0x18c22,8,9),(0x18c90,8,10),(0x18bc5,8,11),(0x18d07,8,12),(50588,9,9),(0x18e1c,9,10),(0x18b39,9,11),(0x18ab1,9,12),(50699,10,10),(0x18bab,10,11),(0x18dea,10,12),(50740,11,11),(0x18a76,11,12),(50070,12,12),(0x176e03f3,12,22),(0x2c78cc59,12,24),(0x2dc63902,12,33),(0xb3c34f7,13,53),(0xf02de3b,15,45),(0x5800ce4,16,45),(0x1749ffbd,17,45),(0xc48f4,22,38),(0x113f28b6,22,56),(0x4b46b5d,22,58),(0x6a48bd8b,24,34),(0xc6fd37b,24,35),(0x149ef05,24,40),(0x15879faa,24,51),(0x1188b7b5,24,53),(0xdffeaa4,24,55),(0x10b21fc9,24,56),(0xd1c70f0,25,29),(0x6c2968,25,39),(0x15f4e4,25,40),(0x11b3b4e8,25,49),(0x660f745,25,50),(0x19968362,25,56),(0x29bd045d,25,58),(0x12f023b5,27,45),(0xbbb32c,29,33),(0x20021b45,29,45),(0x727c336,29,51),(0xa628e33,29,52),(0x156ba64c,29,54),(0xa9c400a,29,57),(0x5bbafb3,32,45),(0x1007d83,32,52),(0x70ce0c,33,40),(0x9eabe4a,33,45),(0x1ebe69ab,33,50),(0x4f01c32,33,58),(0x5d6f2096,34,46),(0x8affbfc3,35,36),(0xb0a888,36,38),(0x1a21fcd5,36,49),(0x3b3e5989,36,50),(0x109f3aad,36,52),(0x13a54072,36,53),(0xea45b23,36,58),(0x50b3b90,40,46),(0x9b6c8e,40,54),(0x1cfb525a,43,45),(0x13931a1c,43,52),(0xdae1ed1,45,45),(0x1f17d1cd,45,53),(0x4623a31f,46,48),(0x7425ef,46,52),(0x279e0a9d,46,55),(0x2fa5f4a7,48,53),(0x3e6b83f,49,51),(0x13a22f7,49,57),(0x37afae28,50,53),(0x2092a5b5,51,51),(0x6cd8cfc,51,55),(0x1fa80821,51,56),(0x3068aca6,52,52),(0x20e41c1c,52,53),(0x1786b893,52,54),(0x88c715a,52,55),(0x48fa25b7,53,55),(0x29f1b6d2,53,56),(0x311df9a5,54,55),(0x74c1446c,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2474db,![7,11,-1,-20,-16,-38,-2,40,5,8,24,-13,3]),(0x3db83,![11,-8,16,-11,-31,-24,-8,40,-9,-13,-28,32,2]),(0x4b1e057,![1,1,-2,2,-1,-3,1,3,-2,2,4,-1,0]),(50843,![27,-40,-5,-3,12,-11,7,-7,17,-7,18,14,-6]),(0x145ed7,![0,14,-8,-5,-1,-30,0,40,-20,-11,10,5,-2]),(30445,![22,-18,39,-18,-40,-35,-24,10,22,39,-23,30,10]),(0xa6582,![5,21,-14,-4,12,-18,23,-22,-6,9,-10,17,40])]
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
theorem conclusion : AffineWireTree.Solves t3882 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3882

namespace W113Vega13.C00.N3884
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3884
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3884.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x7d75854bf3c820,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7c9bc6cf331d0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x316704c34a2e4,0x112010000111,[.raw 2 0x35f7fd5 10 0x1310130012e06013802]⟩,⟨2,0x1dcc9acc40afd4,0x1001010200110,[.raw 2 0x1f77fd7 29 0x139020a38053405300a2e052d012828243c230621041d021c0a002819]⟩,⟨2,0x1fb5f8c41cdf3c,0x110012000111,[.raw 2 0x35f7fd5 10 0x1360132013006013802]⟩,⟨2,0x6750a96f0e98a8,0x110010002111,[.raw 2 0x35f7fd5 10 0x1330130012e06013802]⟩,⟨2,0x28350e14ea0634,0x110101011201,[.raw 2 0x35ddd7d 8 0x12e020604013902]⟩,⟨2,0x4e50c517ff8768,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1390138012e06012c02]⟩,⟨2,0x43cc09011f7950,0x1001010100210,[.raw 2 0x1f777f7 8 0x13902012e020604]⟩,⟨2,0x1aa2f1043aedac,0x10210101100,[.raw 2 0x3df775f 27 0x134020a390f3805370a3619300f2e1424061d021802133c0c1e17]⟩,⟨2,0xc0897eb90f0,0x10120101100,[.raw 2 0x3ddf75f 19 0x134020a30052b022102190218040d140c0f0f]⟩,⟨2,0x3df7efc4385ca8,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13402053905370a360530142304130412020d0a0c1913]⟩,⟨2,0x20347d002b4dec,0x110101211001,[.raw 2 0x35ddd7d 29 0xa38053405300a2e052d012828243c230621041d021c0a002819013902]⟩,⟨2,0x3b9c5776d3a00,0x1002010100110,[.raw 2 0x1ff77d7 10 0x139020138012e012c06]⟩,⟨2,0x49f147bc1c314,0x1101021010011,[.raw 2 0x177ddf5 19 0xa30052b022102190218040d140c0f0f013402]⟩,⟨2,0x408114acb7614,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380201360132013006]⟩,⟨2,0x20a69da98984c4,0x1001101112000,[.raw 2 0x1f5d5ff 10 0x1380201330130012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3884.length) := [(0x807881065d6e8ec,0,43),(0x22c718f8400f150,3,13),(0x17d78044f820b0,3,55),(0xb06444a79e53f8,12,14),(0x1f127da9ed74590,12,45),(0x10c19e8fa0aa834,12,53),(0x1b889f52b089c0,13,25),(0x2a10a56c4d6f90,13,29),(0xa57ac907cacf24,13,46),(0x50aa59ac019158,13,48),(0xe12c7f84672d40,13,51),(0xd092825fb21c,14,50),(0x9a4e8f5a7b2a64,14,51),(0x127032bc8e2bda4,16,46),(0x1d9cb4032b9c6c,18,46),(0x5f3d354c507118,24,29),(0xa19ab20ac16288,24,36),(0xc54ff7bdde586c,24,48),(0x16bed436e5e0554,24,51),(0x2f1362f0987214,24,55),(0x3798cc88eef63c,25,25),(0x2b215ba201c0,25,29),(0xdf7ea7e6efe38,25,40),(0x1cbfd2aa5b01cc,25,46),(0x3b8732d4d199d4,25,48),(0x838017ae076bc8,25,52),(0x18f828fd388d030,26,36),(0xddf48d7d4a6838,26,51),(0xba54d6af8e7a8,29,29),(0x412929e664b940,29,33),(0x10579909a07abd4,29,48),(0x3350871ef44344,29,51),(0x379b3bcea6f2ac,30,46),(0x137da61b57f38,31,36),(0x9fbb75cb1ab0c0,31,51),(0x25ca021a7252d90,32,36),(0x86fee5dc3e5b50,32,45),(0xc4c1c81973df8,32,46),(0x43ec6992a55024,32,53),(0x354b5360d26cc8,32,54),(0x4c556d86e170e0,32,56),(0x212c6c74d9205c8,33,36),(0xbc1fdfa448d130,33,46),(0x43f17b156e36f4,33,51),(0x2aec9b7c88b9a0c,35,43),(0x3ec034a9a083bbc,35,46),(0xdbafac55962fe8,36,48),(0x2d183524fecd8f0,36,54),(0x516df6aaccc06,38,52),(0x346d2817911ba0,38,56),(0x1d4b8cb3251806,40,46),(0x3f405725d615c,40,52),(0x1326c5dd692756,40,54),(0xaff2e64cddb04,40,56),(0x857223ea19c56,41,52),(0x13872307d6c54ef,43,43),(0x1d2d5eba0c3214e,43,47),(0xd5d976d9367fe,43,53),(0x36eda5f21cc3dce,43,56),(0x1ff17e03969a91a,43,57),(0x1e599ab70db848,45,45),(0x3fba173d9cc1e4,45,49),(0x53378decbb11e2,45,50),(0x4f507823552b62,45,54),(0x25fca3e7be7a3f2,45,57),(0x53dea1cd9798f6,46,54),(0x3f7bd53eb0b124,47,55),(0xabfb1b5fe502e6,48,51),(0x2d854562e82a1a0,48,54),(0x54f62236aecfa6,50,53),(0x2b3e8a0022f3aa5,52,52),(0x8d759126b19be8,53,57),(0xb92d55bee97951,55,55),(0x18d414186d2c1fb,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3884 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3884

namespace W113Vega13.C00.N3885
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3885
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3885.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x72a50dfa8032bbca2e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2a6b820aebbe7b7d3a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1bb72cd32d27828350,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013902]⟩,⟨2,0x3b62c0efce2d6debc,0x110012000111,[.raw 2 0x35f7fd5 10 0x1360132013006013802]⟩,⟨2,0x791bd2ba375b325a46,0x110101012001,[.raw 2 0x35dddfd 6 0x13902012f02]⟩,⟨2,0x28400dc22f964d1270,0x10120101100,[.raw 2 0x3ddf75f 19 0x134020a30052b022102190218040d140c0f0f]⟩,⟨2,0x17f9c08585d1c63bb8,0x10110201100,[.raw 2 0x3dd7f5f 27 0x134020537053605350530052b1423021904130212020d140c1917]⟩,⟨2,0x136701bbe25250e878,0x112010000111,[.raw 2 0x35f7fd5 10 0x1310130012e06013802]⟩,⟨2,0xe5c9fa1c35487e1fa,0x120101011001,[.raw 2 0x37ddd7d 6 0x13902013102]⟩,⟨2,0x906c8d80f17593054,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x17d2e20b1aac4058,0x1101001210011,[.raw 2 0x177ddf5 27 0x537053605350530052b1423021904130212020d140c1917013402]⟩,⟨2,0x541d10bdb8452f3fe,0x1002101111000,[.raw 2 0x1fdd57f 10 0x1380201310130012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3885.length) := [(0x18b78ba281b2e94b700,0,32),(0x6f32cb1ee516ff0618,12,13),(0xfb84ca5e7336a1de2c,12,14),(0x77844b874a72d82a1c,12,24),(0x3b7a646e731bb678a0,13,36),(0x4da568cd44d3dac848,13,45),(0xb1a64150945f8d3f8c,13,46),(0x5460191c21b33eb44e,13,47),(0x193336ea712dd087316,13,48),(0x11d7f0caf96745ec7d4,13,51),(0x60d429bb14fdb1dd9e,14,46),(0x9dd65246ef9f9a5d2,15,47),(0x3babae338006272672,16,45),(0x8ead3a89fdb9ae676e,16,46),(0x58090875043885d5b6,16,47),(0x4919fe105425ad698,16,51),(0x94ac9fc62a20bf40b8,18,54),(0x3bd791e8aa07b63250,22,43),(0x7af685d5282c43b860,24,29),(0x25e8c90e77d16a267c,24,35),(0x6c993c4fcef0263fee,24,37),(0x14bd2d92e38b00cea,24,39),(0x77954332da78ec4dc,24,40),(0xe5031eaa980a1352c8,24,48),(0x19ca9629f6cbaa4acac,24,51),(0x85e54ded9be4ba479a,24,55),(0x2d6f55b433dd1ecd48,25,25),(0x16de0b2c0d23d2c074,25,29),(0x9e7c9c2d4bb59bb398,25,36),(0x11c7081672ccd9090aa,25,43),(0xe510dcbc249d13d034,25,57),(0x2a772c10bf325134,26,35),(0x585fc8b9fa21318548,26,36),(0x2cbc9b240e7fa6fd8e,26,48),(0x9a273e1374d19124,26,57),(0x99500418e1563cb78c,29,45),(0x13e0fd2f46bcd106cc,29,47),(0x10b94788bded0b2e8b0,29,48),(0x3821a9be6975060b8,29,53),(0x30b50296cb8d0f66e2c,32,36),(0x67b2173bf597ff4bce,32,46),(0x169655975aff1346ee,32,48),(0x5f97438fa704035d70,32,53),(0x68da1dd6d0abb7eb94,33,36),(0x2cd5195374a0672b6c,33,48),(0x214eb8d36d9223a3ba,35,43),(0xcc1865434fedfc83a,36,38),(0x43f73e9f687fee402,36,40),(0xccbedfe0be2c3535e,36,41),(0x14816abe32087a328c,38,48),(0x157bdf13924cdfcc8c,38,56),(0x4d066d24a4c09cde3,39,45),(0x28c8ba77fe18307c0,39,46),(0x7dd00f6a221670ec2,39,52),(0x11d6f00616918d6c84,40,46),(0xef83fad55e224303e,40,54),(0xa841124a63cf7957b,40,56),(0xd9dea98dcda58c772,41,56),(0x35e9192350c2d5877,42,52),(0x1966b811518469cb6,42,53),(0x743c3aa33d57be889,42,54),(0x281b110987b5fdf7ebb,43,43),(0x28326b343cf50d72a09,43,47),(0xa6bdb8d7c0b56f6687,43,52),(0x3102dbf18e8bad1950,43,53),(0x148b921693ccf3740cb,43,56),(0x9fdaf2b0fa0d33cf2c,45,45),(0x16397e236b38b614f64,45,49),(0x6044b37d4423baf05d,46,48),(0xc0fba731723bf4694,46,51),(0xa69721c47e43c31500,48,51),(0x7d4df3395da66add89,48,52),(0x6538fd8fd70f2e5cdb,48,54),(0xa1efd1ff0aa049bc6e,51,55),(0x10b685c915dde9c66e5,52,52),(0x10ee5e23f6e8d5e6ffb,52,53),(0x7b27bb70666df6255,53,53),(0x3bb37adb685983c181,54,57),(0xb7eeb079205b7e3915,55,55),(0x1e46f3fb5d0e0de85b8,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3885 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3885

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve3885 : AffineWireTree.Solves t3885 goal := N3885.conclusion
theorem solve3884 : AffineWireTree.Solves t3884 goal := N3884.conclusion
theorem solve3883 : AffineWireTree.Solves t3883 goal := AffineWireTree.combine t3883 l3883 goal solve3884 solve3885
theorem solve3882 : AffineWireTree.Solves t3882 goal := N3882.conclusion
theorem solve3881 : AffineWireTree.Solves t3881 goal := N3881.conclusion
theorem solve3880 : AffineWireTree.Solves t3880 goal := AffineWireTree.combine t3880 l3880 goal solve3881 solve3882
theorem solve3879 : AffineWireTree.Solves t3879 goal := N3879.conclusion
theorem solve3878 : AffineWireTree.Solves t3878 goal := N3878.conclusion
theorem solve3877 : AffineWireTree.Solves t3877 goal := AffineWireTree.combine t3877 l3877 goal solve3878 solve3879
theorem solve3876 : AffineWireTree.Solves t3876 goal := N3876.conclusion
theorem solve3875 : AffineWireTree.Solves t3875 goal := AffineWireTree.combine t3875 l3875 goal solve3876 solve3877
theorem solve3874 : AffineWireTree.Solves t3874 goal := N3874.conclusion
theorem solve3873 : AffineWireTree.Solves t3873 goal := N3873.conclusion
theorem solve3872 : AffineWireTree.Solves t3872 goal := AffineWireTree.combine t3872 l3872 goal solve3873 solve3874
theorem solve3871 : AffineWireTree.Solves t3871 goal := N3871.conclusion
theorem solve3870 : AffineWireTree.Solves t3870 goal := N3870.conclusion
theorem solve3869 : AffineWireTree.Solves t3869 goal := N3869.conclusion
theorem solve3868 : AffineWireTree.Solves t3868 goal := AffineWireTree.combine t3868 l3868 goal solve3869 solve3870
theorem solve3867 : AffineWireTree.Solves t3867 goal := AffineWireTree.combine t3867 l3867 goal solve3868 solve3871
theorem solve3866 : AffineWireTree.Solves t3866 goal := AffineWireTree.combine t3866 l3866 goal solve3867 solve3872
theorem solve3865 : AffineWireTree.Solves t3865 goal := AffineWireTree.combine t3865 l3865 goal solve3866 solve3875
theorem solve3864 : AffineWireTree.Solves t3864 goal := N3864.conclusion
theorem solve3863 : AffineWireTree.Solves t3863 goal := AffineWireTree.combine t3863 l3863 goal solve3864 solve3865
theorem solve3862 : AffineWireTree.Solves t3862 goal := AffineWireTree.combine t3862 l3862 goal solve3863 solve3880
theorem solve3861 : AffineWireTree.Solves t3861 goal := AffineWireTree.combine t3861 l3861 goal solve3862 solve3883
theorem solve3860 : AffineWireTree.Solves t3860 goal := N3860.conclusion
theorem solve3859 : AffineWireTree.Solves t3859 goal := N3859.conclusion
theorem solve3858 : AffineWireTree.Solves t3858 goal := AffineWireTree.combine t3858 l3858 goal solve3859 solve3860
theorem solve3857 : AffineWireTree.Solves t3857 goal := N3857.conclusion
theorem solve3856 : AffineWireTree.Solves t3856 goal := N3856.conclusion
theorem solve3855 : AffineWireTree.Solves t3855 goal := N3855.conclusion
theorem solve3854 : AffineWireTree.Solves t3854 goal := AffineWireTree.combine t3854 l3854 goal solve3855 solve3856
theorem solve3853 : AffineWireTree.Solves t3853 goal := AffineWireTree.combine t3853 l3853 goal solve3854 solve3857
theorem solve3852 : AffineWireTree.Solves t3852 goal := AffineWireTree.combine t3852 l3852 goal solve3853 solve3858
theorem solve3851 : AffineWireTree.Solves t3851 goal := AffineWireTree.combine t3851 l3851 goal solve3852 solve3861
theorem solve3850 : AffineWireTree.Solves t3850 goal := N3850.conclusion
theorem solve3849 : AffineWireTree.Solves t3849 goal := N3849.conclusion
theorem solve3848 : AffineWireTree.Solves t3848 goal := N3848.conclusion
theorem solve3847 : AffineWireTree.Solves t3847 goal := AffineWireTree.combine t3847 l3847 goal solve3848 solve3849
theorem solve3846 : AffineWireTree.Solves t3846 goal := N3846.conclusion
theorem solve3845 : AffineWireTree.Solves t3845 goal := AffineWireTree.combine t3845 l3845 goal solve3846 solve3847
theorem solve3844 : AffineWireTree.Solves t3844 goal := AffineWireTree.combine t3844 l3844 goal solve3845 solve3850
theorem solve3843 : AffineWireTree.Solves t3843 goal := AffineWireTree.combine t3843 l3843 goal solve3844 solve3851
theorem solve3842 : AffineWireTree.Solves t3842 goal := N3842.conclusion
theorem solve3841 : AffineWireTree.Solves t3841 goal := N3841.conclusion
theorem solve3840 : AffineWireTree.Solves t3840 goal := N3840.conclusion
theorem solve3839 : AffineWireTree.Solves t3839 goal := N3839.conclusion
theorem solve3838 : AffineWireTree.Solves t3838 goal := AffineWireTree.combine t3838 l3838 goal solve3839 solve3840
theorem solve3837 : AffineWireTree.Solves t3837 goal := AffineWireTree.combine t3837 l3837 goal solve3838 solve3841
theorem solve3836 : AffineWireTree.Solves t3836 goal := AffineWireTree.combine t3836 l3836 goal solve3837 solve3842
theorem solve3835 : AffineWireTree.Solves t3835 goal := N3835.conclusion
theorem solve3834 : AffineWireTree.Solves t3834 goal := N3834.conclusion
theorem solve3833 : AffineWireTree.Solves t3833 goal := N3833.conclusion
theorem solve3832 : AffineWireTree.Solves t3832 goal := N3832.conclusion
theorem solve3831 : AffineWireTree.Solves t3831 goal := N3831.conclusion
theorem solve3830 : AffineWireTree.Solves t3830 goal := N3830.conclusion
theorem solve3829 : AffineWireTree.Solves t3829 goal := N3829.conclusion
theorem solve3828 : AffineWireTree.Solves t3828 goal := AffineWireTree.combine t3828 l3828 goal solve3829 solve3830
theorem solve3827 : AffineWireTree.Solves t3827 goal := AffineWireTree.combine t3827 l3827 goal solve3828 solve3831
theorem solve3826 : AffineWireTree.Solves t3826 goal := AffineWireTree.combine t3826 l3826 goal solve3827 solve3832
theorem solve3825 : AffineWireTree.Solves t3825 goal := N3825.conclusion
theorem solve3824 : AffineWireTree.Solves t3824 goal := AffineWireTree.combine t3824 l3824 goal solve3825 solve3826
theorem solve3823 : AffineWireTree.Solves t3823 goal := N3823.conclusion
theorem solve3822 : AffineWireTree.Solves t3822 goal := AffineWireTree.combine t3822 l3822 goal solve3823 solve3824
theorem solve3821 : AffineWireTree.Solves t3821 goal := AffineWireTree.combine t3821 l3821 goal solve3822 solve3833
theorem solve3820 : AffineWireTree.Solves t3820 goal := AffineWireTree.combine t3820 l3820 goal solve3821 solve3834
theorem solve3819 : AffineWireTree.Solves t3819 goal := AffineWireTree.combine t3819 l3819 goal solve3820 solve3835
theorem solve3818 : AffineWireTree.Solves t3818 goal := AffineWireTree.combine t3818 l3818 goal solve3819 solve3836
theorem solve3817 : AffineWireTree.Solves t3817 goal := AffineWireTree.combine t3817 l3817 goal solve3818 solve3843
theorem solve3816 : AffineWireTree.Solves t3816 goal := N3816.conclusion
theorem solve3815 : AffineWireTree.Solves t3815 goal := N3815.conclusion
theorem solve3814 : AffineWireTree.Solves t3814 goal := AffineWireTree.combine t3814 l3814 goal solve3815 solve3816
theorem solve3813 : AffineWireTree.Solves t3813 goal := N3813.conclusion
theorem solve3812 : AffineWireTree.Solves t3812 goal := N3812.conclusion
theorem solve3811 : AffineWireTree.Solves t3811 goal := AffineWireTree.combine t3811 l3811 goal solve3812 solve3813
theorem solve3810 : AffineWireTree.Solves t3810 goal := N3810.conclusion
theorem solve3809 : AffineWireTree.Solves t3809 goal := N3809.conclusion
theorem solve3808 : AffineWireTree.Solves t3808 goal := AffineWireTree.combine t3808 l3808 goal solve3809 solve3810
theorem solve3807 : AffineWireTree.Solves t3807 goal := AffineWireTree.combine t3807 l3807 goal solve3808 solve3811
theorem solve3806 : AffineWireTree.Solves t3806 goal := AffineWireTree.combine t3806 l3806 goal solve3807 solve3814
theorem solve3805 : AffineWireTree.Solves t3805 goal := AffineWireTree.combine t3805 l3805 goal solve3806 solve3817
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
    have v3091 : Valid t3091 x := by
      refine push_valid 38 t3090 ⟨l3090, false⟩ x v3090 ?_
      change 0 ≤ evalLinear l3090 x
      rw [e3090]
      exact hpos 3357 (by decide)
    have e3091 : evalLinear l3091 x = signedMass w 4782 := eval_mask w 4782 l3091 (by decide +kernel)
    have v3092 : Valid t3092 x := by
      refine push_valid 38 t3091 ⟨l3091, false⟩ x v3091 ?_
      change 0 ≤ evalLinear l3091 x
      rw [e3091]
      exact hpos 4782 (by decide)
    have e3092 : evalLinear l3092 x = signedMass w 5436 := eval_mask w 5436 l3092 (by decide +kernel)
    have v3744 : Valid t3744 x := by
      refine push_valid 38 t3092 ⟨negLinear l3092, true⟩ x v3092 ?_
      change 0 < evalLinear (negLinear l3092) x
      rw [evalLinear_neg, e3092]
      exact neg_pos.mpr (hneg 5436 (by decide))
    have e3744 : evalLinear l3744 x = signedMass w 2393 := eval_mask w 2393 l3744 (by decide +kernel)
    have v3768 : Valid t3768 x := by
      refine push_valid 38 t3744 ⟨negLinear l3744, true⟩ x v3744 ?_
      change 0 < evalLinear (negLinear l3744) x
      rw [evalLinear_neg, e3744]
      exact neg_pos.mpr (hneg 2393 (by decide))
    have e3768 : evalLinear l3768 x = signedMass w 2643 := eval_mask w 2643 l3768 (by decide +kernel)
    have v3804 : Valid t3804 x := by
      refine push_valid 38 t3768 ⟨negLinear l3768, true⟩ x v3768 ?_
      change 0 < evalLinear (negLinear l3768) x
      rw [evalLinear_neg, e3768]
      exact neg_pos.mpr (hneg 2643 (by decide))
    have e3804 : evalLinear l3804 x = signedMass w 5294 := eval_mask w 5294 l3804 (by decide +kernel)
    have v3805 : Valid t3805 x := by
      refine push_valid 38 t3804 ⟨l3804, false⟩ x v3804 ?_
      change 0 ≤ evalLinear l3804 x
      rw [e3804]
      exact hpos 5294 (by decide)
    exact solve3805 x (fun j => hw.nonneg _) (weights_mass w hw) v3805
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
