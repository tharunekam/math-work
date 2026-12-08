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
def t3886 := AffineClosure.negative t3804 l3804
def l3886 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3887 := AffineClosure.positive t3886 l3886
def t3888 := AffineClosure.negative t3886 l3886
def l3888 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3889 := AffineClosure.positive t3888 l3888
def t3890 := AffineClosure.negative t3888 l3888
def l3890 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3891 := AffineClosure.positive t3890 l3890
def l3891 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t3892 := AffineClosure.positive t3891 l3891
def l3892 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3893 := AffineClosure.positive t3892 l3892
def t3894 := AffineClosure.negative t3892 l3892
def t3895 := AffineClosure.negative t3891 l3891
def l3895 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t3896 := AffineClosure.positive t3895 l3895
def t3897 := AffineClosure.negative t3895 l3895
def l3897 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t3898 := AffineClosure.positive t3897 l3897
def l3898 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,1,-1,1]
def t3899 := AffineClosure.positive t3898 l3898
def t3900 := AffineClosure.negative t3898 l3898
def t3901 := AffineClosure.negative t3897 l3897
def l3901 : Linear 13 := ![-1,-1,-1,1,1,-1,-1,1,1,-1,1,1,1]
def t3902 := AffineClosure.positive t3901 l3901
def t3903 := AffineClosure.negative t3901 l3901
def t3904 := AffineClosure.negative t3890 l3890
def l3904 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t3905 := AffineClosure.positive t3904 l3904
def l3905 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t3906 := AffineClosure.positive t3905 l3905
def l3906 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t3907 := AffineClosure.positive t3906 l3906
def t3908 := AffineClosure.negative t3906 l3906
def t3909 := AffineClosure.negative t3905 l3905
def l3909 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t3910 := AffineClosure.positive t3909 l3909
def l3910 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t3911 := AffineClosure.positive t3910 l3910
def l3911 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,1,-1,1]
def t3912 := AffineClosure.positive t3911 l3911
def t3913 := AffineClosure.negative t3911 l3911
def t3914 := AffineClosure.negative t3910 l3910
def l3914 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3915 := AffineClosure.positive t3914 l3914
def t3916 := AffineClosure.negative t3914 l3914
def t3917 := AffineClosure.negative t3909 l3909
def l3917 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3918 := AffineClosure.positive t3917 l3917
def l3918 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t3919 := AffineClosure.positive t3918 l3918
def l3919 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3920 := AffineClosure.positive t3919 l3919
def t3921 := AffineClosure.negative t3919 l3919
def t3922 := AffineClosure.negative t3918 l3918
def t3923 := AffineClosure.negative t3917 l3917
def l3923 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,1,-1,1]
def t3924 := AffineClosure.positive t3923 l3923
def t3925 := AffineClosure.negative t3923 l3923
def t3926 := AffineClosure.negative t3904 l3904
def l3926 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3927 := AffineClosure.positive t3926 l3926
def l3927 : Linear 13 := ![1,1,1,-1,1,-1,-1,-1,-1,1,1,1,-1]
def t3928 := AffineClosure.positive t3927 l3927
def l3928 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3929 := AffineClosure.positive t3928 l3928
def t3930 := AffineClosure.negative t3928 l3928
def l3930 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3931 := AffineClosure.positive t3930 l3930
def t3932 := AffineClosure.negative t3930 l3930
def t3933 := AffineClosure.negative t3927 l3927
def l3933 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3934 := AffineClosure.positive t3933 l3933
def t3935 := AffineClosure.negative t3933 l3933
def t3936 := AffineClosure.negative t3926 l3926
def l3936 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,1]
def t3937 := AffineClosure.positive t3936 l3936
def l3937 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3938 := AffineClosure.positive t3937 l3937
def t3939 := AffineClosure.negative t3937 l3937
def t3940 := AffineClosure.negative t3936 l3936
end W113Vega13.C00

namespace W113Vega13.C00.N3887
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3887
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3887.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xdc2223977decfadd81282,0x120101011000,[.raw 2 0x37ddd7f 23 0x1340205330a31052e0a240a22021904160215020e1413]⟩,⟨2,0x4f85f3aeb066fb59fd630,0x110101012001,[.raw 2 0x35dddfd 8 0x134020004012f02]⟩,⟨2,0x13818f150a9c621ac09c1a,0x210101011000,[.raw 2 0x3dddd7f 25 0x1340205330a30052f0a2b0a241e22021a0215060e140c1415]⟩,⟨2,0x185266de6e750d066ad8f4,0x112101010001,[.raw 2 0x35dddfd 25 0xf34193305320531052e0a22021d02160415020d1915012f02]⟩,⟨2,0x3c503ac6c579397c65350,0x100101211000,[.raw 2 0x37ddd7f 31 0x1340133012f022402230a05330a31052e0a240a22021904160215020e1413]⟩,⟨2,0x13d387a357d584640ee288,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x38992562dfe18c861021a,0x1001010102111,[.raw 2 0x1f777d5 8 0x12f020004013402]⟩,⟨2,0x529c57d2720ed9fc56ee8,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x37acf84efe05513f5220e,0x101201010011,[.raw 2 0x377ddf5 23 0xa3305300a2f052b0a240221061d02190a0c1413013202]⟩,⟨2,0x12f98e3a8a8e2fc080ff2,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020134020004]⟩,⟨2,0x1a189cc61635447c557be,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x12e1fb0a67d50ae27a436,0x1002010101110,[.raw 2 0x1ff7757 25 0x12f020f34193305320531052e0a22021d02160415020d1915]⟩,⟨2,0x18aef8486259eb38e885c,0x210110001110,[.raw 2 0x3dd7f57 20 0x13401310130012f012e02240c01330223020c06]⟩,⟨2,0x45dee687eb24e1317bb38,0x1001210100111,[.raw 2 0x1f777d5 23 0x19330a310f2f32240a22021a04160215020e1413013402]⟩,⟨2,0x65d359ed4f6cb6d267ac2,0x1010210101100,[.raw 2 0x1df775f 23 0x132020a3305300a2f052b0a240221061d02190a0c1413]⟩,⟨2,0x199805f479fdfddf2260c,0x1010120101100,[.raw 2 0x1ddf75f 23 0x13202053405310f30052e052b022104190218020d0f13]⟩,⟨2,0x3b59f2caee0c4ecda496,0x101021010011,[.raw 2 0x377ddf5 23 0x53405310f30052e052b022104190218020d0f13013202]⟩,⟨2,0x727c7bcdea5a3a540636,0x110121001000,[.raw 2 0x35ddf7f 25 0x134013201300605330a31052e052b0a24041a0419020e0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3887.length) := [(0x478742cf6795533768e648,12,13),(0x4bbd53ce5a4fb54308b74,12,14),(0xaa1d829f4b03ea30dae8c,12,17),(0x29e87aff3645c35bb8cab4,12,19),(0x310acf49ec8a622382604,13,18),(0xb33756cee8bfcdba81208,13,23),(0x1dcf90a7d87ab075961c0,13,31),(0x1ff491d42a55d9db8fca78,13,48),(0xcb5236ccfdb1609fe5038,14,14),(0x8b272537449ef46297bf0,14,33),(0x4df3cdc95b6d255cfd5de,14,46),(0x1d93776d6a4a83f4a70c34,15,36),(0x627e1dba3e849480f1354,16,26),(0xcf62b06f73902f1579726,16,46),(0x2e759618528b1da19d648,17,17),(0x12366581fc2e23bd12687c,17,25),(0x1fcba737a8f1c6809a0dc0,17,43),(0xb55930aa8f6fee5ba0430,18,24),(0x3a7be583bf2fbac3307f0,18,43),(0x23f9e9def82bb4889e5c22,18,46),(0xab64262afda73110c644c,19,33),(0xed19b3453ac7fbd827ebc,19,36),(0xcdae3c36a23369d65316,21,39),(0x2c2273cf20326e6da9998,21,42),(0x25dea9e72d27daa1845ba,21,48),(0x16698a6a316c6dddc05f78,21,51),(0x2c17fe6a33215ae3fc3f8,22,29),(0xa364167a9e026e1a13ca,22,40),(0x2e58f52514501662fe79e,22,44),(0x213842106d08c3aaecf4c,22,49),(0x10b79f11966bc16ca22908,23,25),(0x181fea3116e7e1bd5438a,23,43),(0x3aa08c80e071f9685ecea4,23,49),(0x8747f84928819299a0f4,24,39),(0xef07f701f2ae612d84ce,24,45),(0x17cd041ed9dd1e0b6bfa48,24,47),(0x1a90813980d5fbefa870c6,24,48),(0x1fee02c7b03e84b55d688,25,25),(0x3a3c6a7f1161ad216e5284,25,43),(0x9e33f58186c83d3fc6c34,26,26),(0x7d4ca01386de9ba29641c,26,36),(0x2cef8187a9345cfd3e592e,26,48),(0xd8495ff587d639825b34c,28,51),(0x175f7bb32284313c189a20,29,45),(0x11f3bfb4c7f8075f91d912,29,48),(0x1cc6e3b9c63d99b25a2820,29,51),(0x1c433c48596f9b06d5b256,31,46),(0x4f2daa6b142305c55ad8,32,32),(0x10bd2e6d117f69b8fd7a,32,42),(0x249d006e6429056def3ed8,32,43),(0xc207be8d40d481f5dc418,32,51),(0x59bb6299b3c53967d3d918,33,36),(0x1a62b1aea85b1e64293aac,33,43),(0x1c9e5f262f14f4606f8c26,33,48),(0x44fdfc3b4f90e20c7072e,35,40),(0x6b2d99aaaf739055a436a,35,42),(0x1554272a4df6c8b50a8fe4,36,38),(0xa5806175f6727c666a096,36,41),(0x369eb7b046c6c22483eb7,38,48),(0x15c1ef1969bbcc64681d3,38,51),(0x557616bac868f0d94409d,38,52),(0x28e52913b37bae3c19c86,39,46),(0x48ef2f82c236937dcc044,39,49),(0xd75b1a96ff4561702018,39,50),(0x361cba5db133b57f97e36,39,51),(0x6aac678c17f66c8ca895f,40,46),(0x24f3e8cec7dd26240e88e,40,52),(0x28e5f970184c1c0f82548,41,45),(0x50d91773c130981782377,41,48),(0x5eb1bf14a8fb844b9a098,41,51),(0x1af1a36c31af831b55e34,41,52),(0x21f3eacf61d06b56be45,42,46),(0x312a93eeea441aa1b553a,42,50),(0x6850ea6cd7113683fe7ee,42,52)]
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
theorem conclusion : AffineWireTree.Solves t3887 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3887

namespace W113Vega13.C00.N3889
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3889
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3889.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x8cb5b03,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5991f0a,0x112101010001,[.raw 2 0x35dddfd 8 0x133020a04012f02]⟩,⟨2,0x8128533,0x1002010101110,[.raw 2 0x1ff7757 8 0x12f020133020a04]⟩,⟨2,0x4387fbf,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f02013302240223020a08]⟩,⟨2,0xcc22e91,0x110101011200,[.raw 2 0x35ddd7f 6 0x13502013402]⟩,⟨2,0x29fcc16,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xba857c,0x101201010011,[.raw 2 0x377ddf5 23 0xa3305300a2f052b0a240221061d02190a0c1413013202]⟩,⟨2,0xdd4adb,0x110101210001,[.raw 2 0x35dddfd 12 0x13302240223020a08012f02]⟩,⟨2,0xf63dd5,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x5753752,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x9860adc,0x1010210101100,[.raw 2 0x1df775f 23 0x132020a3305300a2f052b0a240221061d02190a0c1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3889.length) := [(0xce3cf,0,0),(0x19d4ba,0,1),(0x19d4c1,0,2),(0x19c895,0,3),(0x19c73d,0,4),(0x19cb5e,0,5),(0x19cfe5,0,6),(0x19c9a1,0,7),(0x19d2aa,0,8),(0x19d28e,0,9),(0x19d1f4,0,10),(0x19ccb4,0,11),(0x19ccbf,0,12),(0xce6f4,1,1),(0x19cc40,1,2),(0x19ce26,1,3),(0x19ce17,1,4),(0x19d20e,1,5),(0x19c985,1,6),(0x19d38d,1,7),(0x19cbf6,1,8),(0x19cc11,1,9),(0x19ccd9,1,10),(0x19cd2f,1,11),(0x19d2e8,1,12),(0xce945,2,2),(0x19d6cf,2,3),(0x19d20a,2,4),(0x19d135,2,5),(0x19c92e,2,6),(0x19d07d,2,7),(0x19c6ab,2,8),(0x19c70a,2,9),(0x19cd69,2,10),(0x19d320,2,11),(0x19d22c,2,12),(0xce826,3,3),(0x19ccb6,3,4),(0x19cbe5,3,5),(0x19d012,3,6),(0x19c8d5,3,7),(0x19cd53,3,8),(0x19cd45,3,9),(0x19d7a8,3,10),(0x19d1a9,3,11),(0x4e7cedb1,3,12),(0xb8830f4,3,14),(0x1a932c1a,3,24),(0x4d5bd52,3,25),(0x76c29be3,3,43),(0x74ffe138,3,49),(0x113bb94,3,51),(0xc987883,3,52),(0xce6d2,4,4),(0x19cb3d,4,5),(0x19d3ea,4,6),(0x19c862,4,7),(0x19d162,4,8),(0x19d144,4,9),(0x19d35b,4,10),(0x19cfc1,4,11),(0x19c93a,4,12),(0xce578,5,5),(0x19d15d,5,6),(0x19cc4f,5,7),(0x19cfb8,5,8),(0x19cf9e,5,9),(0x19cf52,5,10),(0x19cfc6,5,11),(0x19d335,5,12),(0xce817,6,6),(0x19cefc,6,7),(0x19cf9c,6,8),(0x19cf9c,6,9),(0x19c9f7,6,10),(0x19cdef,6,11),(0x19c966,6,12),(0xce67f,7,7),(0x19d252,7,8),(0x19d26d,7,9),(0x19d22a,7,10),(0x19cb16,7,11),(0x19cd58,7,12),(0xce7c9,8,8),(0x19cf82,8,9),(0x19c9ef,8,10),(0x19cd66,8,11),(0x19d18d,8,12),(0xce7c3,9,9),(0x19c9da,9,10),(0x19cd48,9,11),(0x19d186,9,12),(0xce936,10,10),(0x19cebd,10,11),(0x19c9af,10,12),(0x9f05911,10,48),(0xce826,11,11),(0x19c96b,11,12),(0xce49b,12,12),(0x11eca89,12,23),(0x34d8c897,12,25),(0x6db319f4,12,46),(0x3e307b96,12,48),(0xc7229df4,12,50),(0xdd2838c,13,48),(0x13eb9ca3,14,48),(0x89212f8,14,50),(0x327b69,16,36),(0x2287dd1,16,50),(0x6205530,16,51),(0x1b791c,17,50),(0x13d75b3,18,25),(0x6a578b9,18,50),(0x9c2eeb0,20,36),(0x18de078,21,48),(0x1e323558,22,48),(0x16438082,22,50),(0xed91b41,24,36),(0x198e7af,25,40),(0x2107fcc1,25,43),(0x25f74c9b,25,45),(0xbd3bcc9,27,36),(0x2a147f1a,29,36),(0x28108f4a,29,48),(0x24649c0a,29,51),(0x37d43d45,32,36),(0x1043115,33,48),(0x802b7b2,34,46),(0x5dbadf09,34,50),(0x6a58ed8c,34,51),(0x3a060f6f,34,53),(0xc784112,35,45),(0x1d4e4324,35,46),(0x78262637,35,50),(0xa47d50ca,35,51),(0x571f6024,35,53),(0x3545cd4,36,38),(0x1dc9941c,36,46),(0x2e95fad2,36,49),(0x1b324f4e,36,51),(0x891f4a46,36,53),(0xb3e69,39,50),(0x2c8e4f5,40,46),(0x1bd056e,40,51),(0x52f52e5,40,53),(0x106c56d,42,50),(0xc1cd871,43,45),(0x6dcf19ef,45,46),(0x1388c70,45,48),(0x1111b44c,45,49),(0xf47f7ee,45,51),(0x5fea46b0,45,53),(0x213551e3,46,50),(0x4399bca,48,49),(0x848093e9,48,50),(0x2c7a0661,48,53),(0x3374aa82,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xfd2b5e,![4,-1,-1,3,1,-1,-4,2,-1,-1,0,2,1]),(0x7142b90,![1,0,2,0,-1,4,-2,-3,-1,-1,-2,1,-1]),(0x57b37,![21,35,-1,40,10,-12,-19,23,-20,-20,-34,5,36]),(0x728c8db,![0,1,3,0,-1,1,-1,-2,0,0,-4,1,1]),(0x2bfa8,![4,-12,-34,4,12,-14,7,20,1,1,40,-9,-7]),(0x7fee5,![40,19,10,-14,-23,-11,-31,3,2,2,19,-3,7]),(0x10d76b,![8,-4,-4,10,13,-15,0,7,-3,-3,-10,9,40]),(0xaf5d9,![38,-18,-21,25,24,40,-37,27,-15,-15,-35,-13,-23]),(0x3cf3e,![3,6,-36,-40,-11,6,10,11,28,28,-31,-23,12]),(0xbf400,![5,12,-11,-14,-4,-24,2,-3,14,14,40,-17,11]),(0x2a9a8,![33,-29,-34,15,26,-6,6,27,-20,-20,12,16,40]),(0xed345f,![3,-2,3,1,-1,-2,-3,-1,-1,-1,4,4,-4]),(0xf452c,![15,36,14,4,-25,7,-40,24,-13,-13,-5,-15,25])]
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
theorem conclusion : AffineWireTree.Solves t3889 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3889

namespace W113Vega13.C00.N3893
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3893
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3893.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xa1a32edd58,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0x4bf5fca8b8,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040135020604]⟩,⟨2,0xae60459128,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1b2949eef0,0x110101010021,[.raw 2 0x35dddfd 8 0x138022404012f02]⟩,⟨2,0x67b4d89e50,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020138022404]⟩,⟨2,0x51ad97270,0x1001010110021,[.raw 2 0x1f775fd 8 0x135020404012d02]⟩,⟨2,0x465d8de668,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x220f967148,0x110201010011,[.raw 2 0x35fddf5 12 0x13802240401330132012f06]⟩,⟨2,0x1c82445e08,0x1001210111001,[.raw 2 0x1f7757d 28 0x1e375f35412e052878240e1d1a1a26181c170c14021001e117013602]⟩,⟨2,0x3b45da2a8,0x112001010011,[.raw 2 0x35fddf5 10 0x1380201330132012f06]⟩,⟨2,0x14de67b68,0x1001210110001,[.raw 2 0x1f775fd 21 0xa350a330a32052e021d04190218020f0f11012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3893.length) := [(0x26728a2a6c0,2,53),(0x2c320c4458,3,38),(0x82566dba90,6,29),(0x30689e792c,6,40),(0x6d4af0f91e8,6,51),(0x979ca31f0a4,6,53),(0x13b90b77f60,12,13),(0x18bcc4f7e60,12,24),(0x15d2e2af6c0,12,26),(0x598389e8c04,12,45),(0x2c8b8ad2ec8,12,55),(0xaa22b06fa8,13,13),(0x9dc85bbfb0,13,48),(0xc1ab40e6c0,13,50),(0x1aa53d8a26c,13,51),(0x4a1750b520,14,36),(0x65b4484a44,14,45),(0xc554287570,14,46),(0x14f6dbf1d88,14,50),(0x22559582048,14,53),(0x10887c9f3c,15,55),(0xa3b11cb362,16,46),(0x9aea22874e,18,46),(0x3c09f0fb8c,19,54),(0x65c13b2190,20,50),(0x1b01ae4ba8,21,50),(0x31afd2f06,22,46),(0xae97157b60,22,48),(0x3ffd099d6c,22,50),(0x2afa452a84,23,54),(0x1f8243d83d0,24,35),(0x2010cdfa8c,24,40),(0x440865d4b0,24,43),(0xc5e627bf30,24,48),(0xbeaea09f70,24,50),(0x137b2de79f8,24,51),(0x20a72c54bfc,24,53),(0x17957a018ac,24,54),(0x37bcc24388,25,53),(0x4f745ac8f0,26,35),(0xd710f2b920,26,43),(0x37101bb664,26,50),(0x20412245b0,29,32),(0x1cd7b368ea,29,46),(0x508d1cb6e0,29,54),(0x12f888e4618,31,45),(0x35236400de,31,46),(0x7532bf091c,31,50),(0xb14d8e6a38,32,32),(0x9c4562a610,32,36),(0x7e399efbd0,32,43),(0x3a61be8c,32,51),(0x2811b696a88,32,53),(0xa9b1160a34,33,50),(0x12be2e9c64,33,54),(0x16384af6020,35,43),(0xd2a0446e48,35,47),(0x3cb97a63da,38,45),(0x1ca94ba9ea,38,50),(0x12fe9d552e,39,46),(0x113bc7dbb5,40,46),(0x15e434cf8,41,54),(0x33d102a530,43,47),(0x17d72333d94,45,45),(0x6b5fc60ba4,45,48),(0x21c480e7c87,46,46),(0xfe70dc5018,46,48),(0x838762d0ee,46,55),(0xe37fad5ad0,47,47),(0xce437c2286,48,55),(0x1bb17b80ba4,48,56),(0xfba9a608b0,50,55),(0x2c6978d2bf0,51,54),(0x6b71acea4a,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C00.N3893

namespace W113Vega13.C00.N3894
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3894
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3894.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1f3f174a18c5850b5e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x214bdf065a75bc620,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020135020a020606]⟩,⟨2,0x23adda27032544386,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040135020604]⟩,⟨2,0xbe80f70f1d3278ce,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x15bc026a9497c960a2,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13802012c020404]⟩,⟨2,0x3b40db1887bc878a8,0x210101000110,[.raw 2 0x3dddfd7 30 0x136024b384b376435192f4b2e4b2b0428012664230a180a0e280d019619]⟩,⟨2,0x4367ffd1cd9bf30a8,0x110201000110,[.raw 2 0x35fdfd7 28 0x136021e375f35412e052878240e1d1a1a26181c170c14021001e117]⟩,⟨2,0x173598b47e2c59814,0x110201011011,[.raw 2 0x35fdd75 14 0x1370224020a0601380133013106]⟩,⟨2,0x8d7685826b655195a,0x1001210100100,[.raw 2 0x1f777df 14 0x138013301310601370224020a06]⟩,⟨2,0x68fb5ed1ec4b7822c,0x100101011021,[.raw 2 0x37ddd7d 8 0x137022404013102]⟩,⟨2,0x3982fff851fcb7f0e,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f02013302240223020a08]⟩,⟨2,0xc4b20222862173e0e,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013502]⟩,⟨2,0x415fa3be3f8422ef4,0x111021010011,[.raw 2 0x357ddf5 8 0x12c020404013802]⟩,⟨2,0x94c7acb27623dee0e,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013802]⟩,⟨2,0x11f402fdbacac9f2bc,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x66fcbce1b9d4d5c42,0x1001010101021,[.raw 2 0x1f7777d 12 0x13701350132060136020404]⟩,⟨2,0x1dccb029884419ea2,0x100101211001,[.raw 2 0x37ddd7d 14 0x13701330132022402230a013102]⟩,⟨2,0xf0dd9ab2a965c0,0x110101210001,[.raw 2 0x35dddfd 12 0x13302240223020a08012f02]⟩,⟨2,0x86a406087adf50512,0x111021000011,[.raw 2 0x357dff5 8 0x12c020138020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3894.length) := [(0x1e440a1d2b5f06ac2,6,38),(0xdf1ebcf66b7cd25c,6,39),(0x8151c326b6beb4de8,6,40),(0x3d075366fa7db3058,10,39),(0x3969fc927b9e11156,10,40),(0x128115929c9e0cf71c,13,13),(0xe73dc91b04e3c3e28,13,14),(0xcb1cedd40db26436,13,40),(0x1e39c5d9a2b39bfd50,13,55),(0x1562715e5cfc5cec7a,13,56),(0x8a2d943109acf91b8,14,14),(0xaa8ee6de3e8a5b028,14,22),(0x144fd85b5c13d389dc,14,45),(0x4527bd910d32a86394,15,35),(0x1e3239ce2a0815b5dc,15,56),(0x158e09de2d4070303e,16,46),(0x1c187f05480813796,16,55),(0x2b1080aca1b73034c,18,24),(0x2dae7ac6ad0a0c31c0,18,46),(0x72c5b08d2c5e56972,19,55),(0x2b4ebb530ffc07e934,20,56),(0xce3ffe6143e9fce4,21,29),(0x6f60eb7f251178de,21,39),(0x1bc13b3bf6c3ca26c4,21,51),(0x3a192efa326edec732,21,53),(0xa71bde24f5b4e7796,21,54),(0x768ee68598dbdad3c,22,22),(0x26c717bd00bf89f9c2,23,54),(0x133d479c83c985434c,24,28),(0x13897f5b8021c319a,24,39),(0xdea455d32d7b3e4e,24,40),(0x6ba941af9449f883e,24,48),(0x22bb8d9bd7d0559e16,24,51),(0x217a9302d086987fc8,24,53),(0xc2509978ce301bca0,25,28),(0x31de36e9fb98572dc,25,32),(0x14ca994494fb4c03c,25,38),(0x15d175407c3369e16,25,40),(0xe4a390a8e6bde020c,25,51),(0x4a12daa5725cb779be,25,53),(0x20a57896d4115006ee,26,55),(0x37976bc5f2ccc67ef0,26,56),(0x12db166fa3276ca5dc,28,32),(0x1e439dd330db5bb506,31,46),(0x72c5b08d2c5e56972,31,55),(0x9d1f3a6d4a1f27ec,32,32),(0x12f8d544928ffea66,32,39),(0xc40b6c2457f94336,32,41),(0x39371c6e8edfdc4ec,32,43),(0x402369135094d07ae,33,55),(0x1300e45ede889fc492,33,56),(0xd679478cadf7bbfc,35,41),(0x990032842e091710b,38,56),(0x29fed141038375b86,39,54),(0x38a9a3f343dc71969,39,55),(0x3ad5989341234e426,40,46),(0x7ef95f36059ac06bd,41,55),(0x4d6ab13444aebc9c2,41,56),(0x1e0a45a7c94181db5,42,46),(0x4fef43e31aef7f100,42,54),(0x268b2860b674b937d1,46,48),(0x366f8e51136609ca0f,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3894 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3894

namespace W113Vega13.C00.N3896
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3896.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4a292022300f7a87c3cc,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040135020604]⟩,⟨2,0x193bbb2e859ad319c40e,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380135012b06012c02]⟩,⟨2,0x3331697d594c2ced82d6,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f02013302240223020a08]⟩,⟨2,0x31fa0fa3e9c2cc98cbd4,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380135012c06]⟩,⟨2,0x1e89299425bfd5515c,0x1002010101110,[.raw 2 0x1ff7757 8 0x12f020133020a04]⟩,⟨2,0x461bc309fef79a809fde,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0x37f03f9a3906d51081c,0x110201000110,[.raw 2 0x35fdfd7 25 0x1360219350f2e01281424061d061a0a180817021014033715]⟩,⟨2,0x1b7868b486aca6a8f234,0x110201001110,[.raw 2 0x35fdf57 34 0x12d0202933704a63502933303f42e102904286424141d01821901dc184617089a17]⟩,⟨2,0xacedacd6c57d84d0e18,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013502]⟩,⟨2,0xa47d91c246bbaf292f2,0x1010120101100,[.raw 2 0x1ddf75f 8 0x132020130020404]⟩,⟨2,0x77030a72703db46c422,0x1011011200011,[.raw 2 0x1d75ff5 10 0x135020a020606012b02]⟩,⟨2,0x9d2092ab5703e01d5a6,0x1001010110021,[.raw 2 0x1f775fd 8 0x135020404012d02]⟩,⟨2,0x184b6d4725ee740cb5b6,0x101021010011,[.raw 2 0x377ddf5 8 0x130020404013202]⟩,⟨2,0x1499f64f8ca81902d5ae,0x112101010001,[.raw 2 0x35dddfd 8 0x133020a04012f02]⟩,⟨2,0x2a76ef7c155ac20e1962,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1380135012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3896.length) := [(0x1ae0c1637ab5646dca90,3,14),(0x872265661e8791a46da,3,38),(0x2c20e8ad7ac73978d76,3,42),(0x73b6f9e23a3196fc4d20,6,29),(0x3879a8d92a3604d5e6c8,6,40),(0x117d9d1a68681658aae8,6,53),(0x3955ade92a54c2767520,12,24),(0x34fcd26defb7a6b3a14,13,24),(0xe407bb6d9ce163bc4912,13,48),(0xae467d712d11c09ebf28,14,36),(0x652f7aed3f503cb5b5d0,14,45),(0x517990b9cb008612b620,14,46),(0xce5846c6208e12dd82dc,14,53),(0x135894dcd55e88299930,16,24),(0xac980b3425e66d9606e2,16,46),(0x26bb7ba44325ab0a7f92,17,45),(0x177ed33ce746be696c4c,17,54),(0x1bc51b0ecd4e79967144,18,24),(0x1641b6320f692c938eb2,19,56),(0x46377d2d40a5cd171782,20,48),(0xc21f3e3db574d7167bdc,20,54),(0x19f1c3240204a9035f8c,20,56),(0x1f3eb7e7fee4835a94f2,21,45),(0xe72e9e6537f347b5c34,21,51),(0x4165482ff2fbd0a55b44,21,53),(0x21dcb64df79837fce1b6,22,50),(0x15e7a61f3687df579b52,22,55),(0x644e8ba7310e298d5876,23,54),(0x3dde87160347e970808,24,35),(0x1355037a3425d419dfa,24,39),(0x8373a8181343b9aa7a6,24,40),(0x9720dc5296b9648f0c,24,43),(0x164d341e96f7cd3ace648,24,53),(0xc16be1d7f0b5b5bdab8,24,54),(0x1898daffdb40e2eaf6c,25,40),(0xbfa29fb634b155d8d4fe,25,51),(0x17cef4d4bd205ddc3751a,25,53),(0x27afc1df53b934ad690c,25,56),(0x1db4759ef0d4d2957a4e,27,54),(0x418c4eaddfae6c807e82,28,46),(0x20e75fcd914b5aecd6c0,29,32),(0xdbb2081d3cab6b67dfe8,29,48),(0xd4af9845a469798e366,29,54),(0x55f0d80372f78f4bed14,29,56),(0x46023e2ef68c6ff93dc6,31,45),(0x747531b0a440f3b1f16c,31,47),(0xb7fd9f3e9733b98ad28,31,48),(0x14ae2cd350230db8e1248,32,36),(0x66bef4ae9bd571d5bdca,32,43),(0x1dc7ace37a2481973cf0,32,45),(0x2bb7c496ff96131fb1b0,32,50),(0x93f60b2c8149f926be26,32,51),(0xdfce76cc5cb269aef7da,32,53),(0x2bff8503e0aa3c6e42e2,33,43),(0x3ffbda28b869cd4777ea,33,53),(0xb691f53df5db39d6c00,39,46),(0x96f1956cb2059658e2,39,54),(0x22c91b542b13d97cc7b6,40,46),(0x9025fb89b22d79d61d4,41,56),(0x4c717f1d6dc3f28d36e,42,46),(0x2036a174cd7cec62e681,43,45),(0x5c845fbec74a599298fb,44,46),(0xf9ff0fe18a1aa1d74971,44,55),(0x32e1a6fa997b9c54e671,45,55),(0x1888103eed2768c09e737,46,46),(0xa309bc19001a4a01bf99,46,48),(0xd8bce7fb20ee4b9187e,47,47),(0x1d1ea1ce628546613fdf,47,50),(0x59c0542a83b6d68c4133,51,54),(0x2a683e7f2c4bbea5a628,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x29d919f456873d2c631c,![3,0,2,0,-4,-2,-1,1,2,1,-1,-2,0]),(0x2760c759031078df6d9c,![0,2,4,0,1,0,-2,-2,-3,-2,-4,2,2]),(0xaf9a78d21cec2ad354,![9,16,-11,0,8,-40,2,13,-5,13,18,12,28]),(0xadfd835e8844f9d3848,![2,1,3,0,-4,0,-2,0,1,0,2,-4,3])]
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
theorem conclusion : AffineWireTree.Solves t3896 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3896

namespace W113Vega13.C00.N3899
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3899
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3899.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x197b0c1acd496c,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040135020604]⟩,⟨2,0x35a840cd1c32b0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x17657f2b3550d0,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f02013302240223020a08]⟩,⟨2,0x320ff2ed88b84,0x110101210001,[.raw 2 0x35dddfd 12 0x13302240223020a08012f02]⟩,⟨2,0x29de511e24df2c,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0x76d0daaf92dc4,0x110201001110,[.raw 2 0x35fdf57 34 0x12d0202933704a63502933303f42e102904286424141d01821901dc184617089a17]⟩,⟨2,0x1628bc0970b1a6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1a9c1d0c758a22,0x101021010011,[.raw 2 0x377ddf5 8 0x130020404013202]⟩,⟨2,0x692c4c749a8d4,0x1201001011011,[.raw 2 0x1f7dd75 10 0x139020137012c012b06]⟩,⟨2,0xf3557526cdc46,0x1001210111001,[.raw 2 0x1f7757d 30 0x1e391e384135412e052878240e1d1a1a26181c170c14021001e119013602]⟩,⟨2,0x11b48c1d07e15a,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013502]⟩,⟨2,0x3027de41740ec,0x1011011020011,[.raw 2 0x1d75ff5 6 0x13a02012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3899.length) := [(0x1cc06bf09a9e4fc,2,53),(0x8edb5e56bfd550,3,32),(0x71bab940ccb0c,3,38),(0x9403a32b6e85b4,6,29),(0x10e4469d5d5484,6,40),(0x2c458a37710d666,6,51),(0x487df2a938581fc,6,53),(0x1346a098ef689e8,6,56),(0xbb2eec060a4,13,13),(0x92d9e254f19d0e,13,48),(0x69f4deb0980a10,13,57),(0x18dd56cd8d9a1c,14,24),(0x63b4b070ff48ce,14,45),(0x6740b74181e214,14,46),(0x47a0945e8bd50,14,50),(0x34e890e45353d0,14,53),(0x33db8a868bc28c,14,54),(0x11b3b8a29153fa,14,57),(0x4db12f150b386,15,57),(0x1937b46313e22e,16,46),(0x1c24ec5298dbfc,18,46),(0xcafd042e4de68,19,54),(0x11f4cf15383f70,20,46),(0x1698a795afefbc,22,24),(0x2e43c5b3a52892,22,55),(0x45d16454e73d10,23,54),(0x5b6fcd5dae87e,24,40),(0x87c52f1dcded8c,24,45),(0x12293a54d4c4e2,24,46),(0x267c0c4cd910de,24,50),(0x69fd5afe79b01a,24,51),(0xa55db53e6a493c,24,53),(0x16f8bb518b6fc,24,55),(0x4846323c174b78,24,57),(0x52945933b06d14,25,53),(0xe7f5e1d6918a2,25,54),(0x164d9330184bb6,25,57),(0xc41ca11fad34e,26,54),(0x9fb710ddb8020,26,55),(0x5e57b502ca90,27,54),(0x18e0ba83ae3eae,29,48),(0x4194b7f9e64614,29,54),(0x2c59f844d46a26,31,45),(0x61556256b43cd6,31,46),(0x2a08158acd9746,31,50),(0x312c35b2d933b8,32,32),(0x3c335e39deca68,32,36),(0x38bbf1dbeb58ea,32,43),(0x70a685ce35db7e,32,51),(0x24923a65458624,32,56),(0x1c6d64d7f18bbc,32,57),(0x35c34647fee404,33,54),(0x172b19805ffa56,33,57),(0x11d5889f99c6e8c,35,36),(0x6073cdb2f49c24,35,43),(0x1352d835e1cb66,36,38),(0x53b3dc5f0a0832,36,43),(0x88f25b2c726fb6,36,51),(0xe32181432e52e2,36,57),(0x6f744c3f34206,38,58),(0x6857882fc0dc,39,46),(0x1173135371d941,40,46),(0x48dd786616d5,40,48),(0xc68d3a98e4f66,40,58),(0x3e237bf29261,42,54),(0x788596d7613d7c,43,43),(0xef7be123cdcfec,45,45),(0x109ff52eef18e2f,45,50),(0x86f13d7ff322d7,46,46),(0x1747241247cdec,46,51),(0x176c086cccb0675,46,53),(0x64018882ded52b,46,57),(0x2dcf4e82de3c8,47,47),(0x52d20c6b128cc4,48,50),(0x63841fafacb36b,48,53),(0x591967b81827ec,50,50),(0x2a4a8f863d5af1,51,58),(0x57e8242480c8b5,55,58),(0x522a9bbb18be5a,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t3899 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3899

namespace W113Vega13.C00.N3900
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3900
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3900.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xcab480,0x110201000110,[.raw 2 0x35fdfd7 30 0x136021e391e384135412e052878240e1d1a1a26181c170c14021001e119]⟩,⟨2,0x47134362,0x110201001110,[.raw 2 0x35fdf57 34 0x12d0202933704a63502933303f42e102904286424141d01821901dc184617089a17]⟩,⟨2,0x30af47d8,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0x317f60ee,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040135020604]⟩,⟨2,0x71c44d7c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb51b4ee,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f02013302240223020a08]⟩,⟨2,0x2249f3a,0x110100201100,[.raw 2 0x35dff5f 24 0x13a020a04012a01290128012701261421141a461901af11]⟩,⟨2,0x1fa859de,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013502]⟩,⟨2,0x1434d4e2,0x1002010101110,[.raw 2 0x1ff7757 8 0x12f020133020a04]⟩,⟨2,0x14cd0816,0x1201011010011,[.raw 2 0x1f75df5 23 0x5390530052b0a2402190218020e040d0f11013a020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3900.length) := [(0x49abca4,3,31),(0x44b507fe,3,38),(0x29fa9c7ec,6,29),(0x466f7c4d8,6,36),(0x2236c6e0,6,40),(0xc9950c94,6,50),(0x36f3daba4,6,53),(0x45561af4,12,32),(0x617f1708,13,13),(0x11d0966e,13,24),(0x511b9300,13,36),(0xfb81d3ae,13,45),(0x4af8e82e,13,46),(0x445fdb80,13,48),(0x19a9f04c,13,50),(0x4ca836d4,13,51),(0x89b5f674,13,57),(0x176ceca8,14,24),(0xce108a96,14,45),(0x7a02b6ea,14,46),(0xbd273ae,14,48),(0x9da0b110,14,50),(0x687a48d4,14,51),(0xd8c68288,14,53),(0x8b25564e,14,55),(0x16d899cc,14,56),(0x4817bfe0,14,58),(0x22790578,16,24),(0x3a21ac34,16,46),(0x2f6bf600,18,24),(0x18a30e5f4,20,46),(0xf27f4944,20,54),(0x23c95b6c,22,46),(0x18f7302,24,39),(0xe256ad3,24,40),(0x1dc5258,24,41),(0x53e2d986,24,48),(0xbcfbecf,24,51),(0x92f2d94b,24,53),(0x92ec36f4,24,54),(0x58546331,24,55),(0x16c6715c,24,58),(0xd43ae56,25,57),(0x389e86a2,25,58),(0x22ab0d7a,26,57),(0x49b67d82,26,58),(0x57effdba,29,32),(0x120455148,32,34),(0x10fa83116,32,36),(0x25f47273,32,43),(0x22ed8966,32,50),(0x5d3ba36e,32,55),(0xeee747e1,32,58),(0x9da0b110,33,50),(0x15675f24,33,57),(0xff5aacf8,33,58),(0x10372575,40,46),(0x8fee3a47,45,45),(0x2fc1020d,45,48),(0xe7288768,45,50),(0xda157f9,45,55),(0x1762e8fca,46,46),(0x1f9cacda8,46,48),(0xa36dc1d2,46,50),(0x4142b404,46,53),(0x21af4017f,46,57),(0x10b8b943d,46,58),(0x201c61b1b,47,47),(0x18a11baa8,48,54),(0x7f1e98c9,54,54),(0x1dafbf08c,54,57),(0x824676c,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t3900 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3900

namespace W113Vega13.C00.N3902
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3902
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3902.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2870c6d3cc2bc,0x110101210100,[.raw 2 0x35ddddf 19 0x537052b0420021d0219020e0a0d0135020304]⟩,⟨2,0xdb5a93a1563d6,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013502]⟩,⟨2,0xa8a1719301154,0x110100211100,[.raw 2 0x35dfd5f 23 0x53a0531052e0a2b0a220620021d021619110135020604]⟩,⟨2,0x25d5126818b3dc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x9ad41413531ec,0x110101000120,[.raw 2 0x35ddfdf 19 0x13602053a0a350220021d041a021914030f0f]⟩,⟨2,0x13d21b9a832642,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d02053a0a350531052e052b021d021a06191411]⟩,⟨2,0x68ee6cfe2d524,0x110201000110,[.raw 2 0x35fdfd7 30 0x13602233a1e382835412e0129021c0c1a0e1828170c1402130a1201a519]⟩,⟨2,0x729c143faf066,0x210101000110,[.raw 2 0x3dddfd7 31 0x13602283a14350f3319300f2f192e0a2b01285a230c1a04180a12060e4b1b]⟩,⟨2,0x29aa28bc0a4f2,0x110101210001,[.raw 2 0x35dddfd 12 0x13302240223020a08012f02]⟩,⟨2,0x3a4f47fc0a8de,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0xee71ba24512fe,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f02013302240223020a08]⟩,⟨2,0x60235fcf7a5be,0x10120101100,[.raw 2 0x3ddf75f 31 0x1390203040a3a053605330f30052b0221041a06190211020e040d140c1e19]⟩,⟨2,0x4cedd61824940,0x1011010200011,[.raw 2 0x1d77ff5 10 0x135020a04012b020604]⟩,⟨2,0xa1a2f05c718ae,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3902.length) := [(0xae17677173250,3,13),(0x3601c4a5718ee0,3,15),(0x118affd050230c,3,22),(0x47480efa260c44,6,20),(0x45c6e077cdf03c,6,29),(0x27d278367d17ea,6,40),(0x4b77a157f539c4,12,14),(0x49a2dab0e89988,12,26),(0x1d4c6a70ca03c,12,33),(0x65fec69ebbbb0,13,29),(0x3a32f57053e8a,13,45),(0x2fb63eaf9f7fc6,13,48),(0x17a751062224d0,13,51),(0x55e27af549ea0,13,56),(0x4e2b2cde81930c,13,58),(0x13530b06ee6354,14,22),(0x67345f6a10f76,14,24),(0x398a346e9cf48,14,29),(0x310cf11b0a734c,14,45),(0x2cc63f302ed6b6,14,46),(0xd9faa14f13ff4,14,51),(0x92f89fc6211e4c,14,53),(0x16938e6d243b78,14,58),(0x3dd71868be05ce,17,54),(0x4cce0d018b712,18,24),(0xe027a55492534,18,32),(0x1a14407ccb28c6,18,46),(0x1e761b90ef2a32,20,45),(0x63593a4578bea,21,45),(0x62041f28149bc,21,50),(0x29d18168c273f8,21,51),(0x21e1c21e590702,21,54),(0x16633af9011b5e,21,57),(0x21b16eaa35e6e8,21,58),(0x3b42626c9fba04,22,46),(0x2e09c118ec848c,22,57),(0xab13a802c4ac2,22,58),(0x798f84357c4f,24,39),(0x6683b282ca32f,24,40),(0x33de7063246a1d,24,43),(0x6cf76f296fc2d,24,46),(0x1b58c7bb374b31,24,48),(0x9a5e818dd7f39,24,51),(0x76f80815daab5b,24,53),(0x47cf07fd45352d,24,54),(0x19cdc5e500aec8,24,55),(0x2262ad32972872,24,58),(0x7fd2edbc4e562c,25,35),(0xd9faa14f13ff4,25,51),(0x1aa72dac85a91c,25,53),(0x55a68776ce6ca2,26,47),(0x70aa5460799da,31,45),(0x30777b75cc4424,31,46),(0x470f6c29363d96,31,54),(0xf191d9658a8,32,36),(0x5cbb73672a664a,32,43),(0x58c60d26f87eea,32,53),(0x24fea62aa0ac1e,32,55),(0x325ec788305e86,32,56),(0x248a58124792e4,32,58),(0x13f63d0cb12d96,33,45),(0xd95f63bdbb544,33,58),(0xa1dc314bccb87,38,45),(0x13a97d3a87d5b,38,54),(0x5cdedf772d6e4,39,46),(0xaaf966f82bcb5,40,46),(0x132fa81225fb5,42,46),(0xac221d76549cfc,43,46),(0x15bb8842529293,45,50),(0x2bd797ee0afce2,46,46),(0xf50a4de433856,48,49),(0x66ae3640f5a3d,49,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C00.N3902

namespace W113Vega13.C00.N3903
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3903
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3903.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x6790e68387ca,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020135020a020606]⟩,⟨2,0x56391e669fda8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x39cc727e27f0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x18ba5531c7b4c,0x10120101100,[.raw 2 0x3ddf75f 21 0x1390203040a30052b022102190218040d140c0f0f]⟩,⟨2,0x18d05c272067c,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040135020604]⟩,⟨2,0x253fcf71c1f2,0x1010120101100,[.raw 2 0x1ddf75f 8 0x132020130020404]⟩,⟨2,0x10de364d3be62,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f02013302240223020a08]⟩,⟨2,0x203c7178af74e,0x110201001110,[.raw 2 0x35fdf57 34 0x12d0202933704a63502933303f42e102904286424141d01821901dc184617089a17]⟩,⟨2,0x3522a1ed56374,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0x68efeb64d11c,0x1101021010011,[.raw 2 0x177ddf5 21 0xa30052b022102190218040d140c0f0f0139020304]⟩,⟨2,0xcabdad81719a,0x1002010101110,[.raw 2 0x1ff7757 8 0x12f020133020a04]⟩,⟨2,0x18c1f80f34bc,0x10210101100,[.raw 2 0x3df775f 12 0x1390203040133020c020106]⟩,⟨2,0xffabae62109c,0x110101210001,[.raw 2 0x35dddfd 12 0x13302240223020a08012f02]⟩,⟨2,0xbf4d507c2fd8,0x1001210111001,[.raw 2 0x1f7757d 25 0x19350f2e01281424061d061a0a180817021014033715013602]⟩,⟨2,0x3870523f4094,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013502]⟩,⟨2,0x1d8b95e479888,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3903.length) := [(0xa461d47324a38,3,14),(0x1f2df28798bb6c,3,32),(0x8ee2fbe516c30,3,55),(0x1a7b4b2e88a5e0,4,43),(0x14323a52cc6d98,6,29),(0x31032ac0587ae,6,40),(0x2eb5580591ade8,6,45),(0x1b12180452fa96,6,50),(0x270d522078d33a,6,51),(0x7a33424b9a287a,6,53),(0x49f883a930e52,6,56),(0x7edf3df709db0,10,36),(0xeb797dc2cb4e4,12,14),(0x2baba12e48020,12,24),(0x10289d72b76900,12,33),(0xc35045c63cd96,12,45),(0xa372c23abcb34,12,57),(0xef98a7c352c8,13,13),(0x22e25881c5a42,13,48),(0x2eb3c1a80eea6,14,46),(0x44b264a673abc,14,53),(0x32dd0ec1ed6e,16,46),(0x33415f206d9e0,18,24),(0x1d2844daa5a00,18,46),(0x156c1f077a128,19,54),(0x176033e3d7df0,20,46),(0x43665e7aed4f4,20,54),(0x1310a0e0c8f06,22,46),(0x33d1db7da3382,22,48),(0x16a2b04e83fa6,23,54),(0x4e8b6496df0f0,24,35),(0x77b541e4a714,24,40),(0x7c9ccef70a34,24,43),(0x11fbed9074b310,24,45),(0x50251d005c520,24,46),(0x2f2c7107566a2,24,50),(0x175a638e72b1b4,24,53),(0x7dd1808a138c6,24,55),(0x474d12d1ca08,25,38),(0xf4d783ea2356,25,56),(0x4118cfa73860,26,47),(0x5956f7f7db48,26,48),(0x1e88e48b8b1d4,29,32),(0x27276576a49fa,29,54),(0x85e3cb5cdcaaa,31,46),(0x18c441173333a,31,54),(0x4b046f78de134,32,36),(0xb09becb676ada,32,43),(0x270b3fee84ed0,32,51),(0x334bd45a13990,32,57),(0x1dba95fa994ea,33,45),(0x550434118b5c10,35,36),(0x6d5c4245ef67c,36,45),(0x1d94b90e99fa4,39,46),(0x6e50dddc7c0a,39,54),(0xe865efd638f5,40,46),(0x2d27b9728f338,43,58),(0x1043cdf8bc2d65,45,45),(0x79a97bba3c1a5,45,50),(0xe757aeb0e233f,45,55),(0x1ac4ae32419410,46,46),(0x8aebff54c6a0,46,47),(0x3eef9b5e79cd9,46,48),(0x25c0f2c5cbdaa1,46,53),(0x170321a64c6d46,47,47),(0xa655ce6e3d1e2,47,48),(0x123d1af23bdbc8,48,54),(0x3b9770e5b9248,50,50),(0xb06a2b04ee102,50,57),(0x19d02fa6ae00a,51,57),(0x8dc4969a92f8,54,58),(0x179341b8e6dd0,55,58),(0xf9867d32d5702,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9238a45bcec,![7,9,17,-2,1,36,-4,-40,-12,-16,-28,-4,-8])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C00.N3903

namespace W113Vega13.C00.N3907
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3907.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xc61f36f1fdea4,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040135020604]⟩,⟨2,0xb5079a3f31196,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013502]⟩,⟨2,0xaddcbb48e11a2,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,0x1df0d149f0022,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013602]⟩,⟨2,0x17db928c0b793c,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0x16ffb0334ec362,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b025f3919375f35462c022a012801270a1f0a16260e1e0d028917]⟩,⟨2,0xea45f1fdce17e,0x1001010100012,[.raw 2 0x1f777f7 8 0x13502012e020604]⟩,⟨2,0xc8bcd901b7588,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x44aee8fbe8738,0x110201001110,[.raw 2 0x35fdf57 21 0x12d020a350a330a32052e021d04190218020f0f11]⟩,⟨2,0x50192cafa543e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x65cc46af50014,0x1001010112001,[.raw 2 0x1f775fd 6 0x13602012d02]⟩,⟨2,0x1382b9df0f5a8,0x1010210101100,[.raw 2 0x1df775f 8 0x132020133020104]⟩,⟨2,0x3f5db5c69290a,0x101021010011,[.raw 2 0x377ddf5 8 0x130020404013202]⟩,⟨2,0xea3bdc7ecda88,0x1211011000011,[.raw 2 0x1d75ff5 28 0x5f3919375f35462c022a012801270a1f0a16260e1e0d028917012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3907.length) := [(0x57b5a6d70f93e,4,55),(0x84d0a0e75c7fdc,6,29),(0x383afc161a9b6,13,46),(0x351a95bb41763e,13,48),(0x3b57a54d418130,13,57),(0x6ada289423184,14,14),(0x3a81c16e2abc0,14,24),(0x63664edd0a2d0,14,36),(0x2e03a3c440261e,14,45),(0x3dc4bc4d24ebca,14,46),(0x773b2c5ba06f6,14,49),(0x1cf7a1180e1eec,14,51),(0x191d5bcf515cb4,16,46),(0x17a0e82c169640,18,24),(0x2cb81fe2efe03e,18,46),(0x645f867a58bf0,18,49),(0x32e9d2b80bcf0,20,24),(0x4b054cf1ce8e96,20,46),(0xaad9df9433560,21,29),(0x1fea010b4ce4cc,21,48),(0x79da29fc81f90,21,49),(0x59d67d6775acd2,21,50),(0x2981af129eaa04,21,51),(0xee44f9ea9da54,21,57),(0xa66b2a3b763a0,22,45),(0x120e8c438a558a,22,46),(0xab5ec0ec0bf2e,22,48),(0xa9923b6583c0c,23,49),(0xd64b48d88b248,24,29),(0x184b9508992414,24,31),(0x13c230288b07f8,24,33),(0x1fd448830f502,24,39),(0x2824e0d22b362,24,40),(0x1304fb06390ce,24,42),(0x1c701fc713880a,24,57),(0x7ed6a0c3060f4,25,29),(0x88110d2f61bf9a,25,53),(0xdd36141076772,26,43),(0x3254075b308e6c,26,46),(0x30c6d0ada6624,26,47),(0x4c8b931428199e,26,48),(0x613a2085e2b9a4,26,49),(0x1682b8bafa3a64,27,48),(0x1063c1ed160a80,29,32),(0x8b2c2a4960e0c,29,33),(0x1d0666841c0a30,29,44),(0x194c0c4e7e2b50,29,48),(0x32510c02404462,31,45),(0x3dbdd14f92eab6,31,46),(0x13c9203ff6cd2c,31,49),(0x63d0f92000af2,31,57),(0x18b48587f5bef8,32,32),(0x3d603b8140a0c4,32,36),(0x32641c6fdcbb2c,32,43),(0x7cad831c465e0,32,50),(0x139e540bf5828a,32,51),(0x1763051fb69da8,33,45),(0x3cf52be5f52a6a,33,48),(0x16bbc7911bcaf8,33,51),(0x35a431a87e8cfa,33,53),(0xf1ec3e940e642c,33,57),(0xf3e213643feb4,36,55),(0x478497dc2117,38,50),(0xfb1374dff6f00,38,57),(0x4f0dbdd53efdb,39,45),(0x4df0a871ee950,39,49),(0x4ae403e3172b7,40,48),(0x38b9e8e059b03,41,48),(0x337994fc15fc0,42,45),(0x1a9da0cf59f4f7,43,47),(0x904a7926ea4cd,43,55),(0x15e58402c7a66a,44,44),(0x9766c5fb81a11d,44,50),(0x5bfefd66c2f740,46,46),(0x194cb6ac6db4dd,46,55),(0x16dd31d165fe0e,50,50),(0x1ff9d1b122ec8d8,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3907 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3907

namespace W113Vega13.C00.N3908
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3908
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3908.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1b3128999167104799a37f50,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040135020604]⟩,⟨2,0x3bc5232b14000b860880ba0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x217e3890c893641a2d9def0,0x1001010110021,[.raw 2 0x1f775fd 8 0x135020404012d02]⟩,⟨2,0x13700c9595c392fcb538df0,0x1010120101100,[.raw 2 0x1ddf75f 8 0x132020130020404]⟩,⟨2,0x542e082c850a5196d61090,0x1010210101100,[.raw 2 0x1df775f 8 0x132020133020104]⟩,⟨2,0xa5cd92330086f381d6121e0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1db9cbb26bc39e8aa5d440,0x1001011200011,[.raw 2 0x1f75ff5 10 0x135020604012b020a04]⟩,⟨2,0x5c78ccd805486e2ae528a20,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013502]⟩,⟨2,0x35fe56eb719ea7872097b70,0x1011011200011,[.raw 2 0x1d75ff5 10 0x135020a020606012b02]⟩,⟨2,0xa3251169f5528e9f6709cb0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xc791e2fa3c76966f5a39900,0x101021010011,[.raw 2 0x377ddf5 8 0x130020404013202]⟩,⟨2,0xc0816bd3f0f3781e544b2e6,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0xc8085d41603bb6b43a485da,0x110201001110,[.raw 2 0x35fdf57 21 0x12d020a350a330a32052e021d04190218020f0f11]⟩,⟨2,0x17d9ab4901eadae90b9b8e0,0x1002010101110,[.raw 2 0x1ff7757 8 0x12f020133020a04]⟩,⟨2,0x4965939a4a0f74af23a3540,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f02013302240223020a08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3908.length) := [(0x2ca65af5d9e3cb7ab1e930580,2,53),(0x243f4084d10b7177b5915ac0,12,24),(0x1a8a77bb3af4528425211e0,13,13),(0x1fc1e65f442255bd8f826560,13,48),(0x3141e94506a403fe09ffb20,13,54),(0x39b18ecd8ecc95fe01b4c80,14,24),(0x4c95d1fab0b2351fc54d180,14,36),(0x18fad8b59e08296a3660ebd8,14,46),(0x1b816e9a79a4ff496d63ef6e,16,46),(0xd41141c874e3a97525cd410,16,56),(0x4ece48f55e5e24ddd3417e0,18,24),(0x2f10e858fe163808ccc9f2,19,45),(0x88c3e4a806cd8f88753cf60,19,56),(0x152fd2cf1fb9c33f51bd6f8c,20,45),(0xb0f76ebe694b03c869dcef0,20,48),(0x1f2c02465d7decb81a68b20c,21,45),(0x8de7c0f5d578e60b57017b6,22,46),(0x3cd9c8e43318e92fa919e20,22,48),(0x2861268d1dd5d0be6c78970,22,50),(0x326170f35dd6c35d5a7d30a0,24,35),(0x10189197df0a64abfa5a860,24,40),(0x286054f2b151d8a5282f73a2,24,45),(0x9f6755f1c9bc0128df831c0,24,48),(0x26703be74735be9a901708c0,24,50),(0x33acc45b9b3d7427de90b890,24,51),(0x298dd81bdcdd12580893ab20,24,53),(0x238b8ed9cfb7d685a852620,25,40),(0x59e6d6a413ef71782bc666ea,25,51),(0x53d76be6224c41fdc470e14a,25,53),(0xdf950c05d55981c14cba00,25,55),(0x138861eb0123f7d0ce585a6c,26,45),(0x187a85e2881b78fc8aa51fba,27,45),(0x5073f79d2caded6a663cef0,27,48),(0xb8e3d17ae2cce62789f3320,29,32),(0x46de45c9aa6d65d0c42fe0d0,29,48),(0x2e057152a72f4e89f754aa90,29,56),(0xef404c1a837b24ed5b5dab8,30,45),(0x166e58a0ffb77ce1a0c77e8,31,46),(0x4d210d4a5f379b4fd95400,32,40),(0x21cf5017b4fc52a032986f50,32,43),(0xfeede5a30cf437eb7f48228,32,45),(0x18f19a9272de2189a1057b0,32,50),(0x2c48e2016d004bc186e69110,32,51),(0x11bed10aa18fe4da447e41a0,32,53),(0x183ee5cb99393c3c49197606,33,51),(0x59d92c9a90456a55b2a94a6,33,53),(0x9b5d8f592fe80a559b2a1d0,33,55),(0xb7eb4d056821acbe448a4880,35,36),(0x107c327dd60b8b5466525620,36,55),(0x2b2e2e0aa4f52bff37a90180,36,56),(0x92314c77c2d5ac99258f8b,38,45),(0x97b088435ea31d26ac2346,38,46),(0xd391f8261af422ddf11268,38,50),(0x7bb3dadf8ff6118539758df,39,46),(0x761f14127d48e3f429044bc,40,46),(0xada7832e7d9ebdfb16046b,41,45),(0x3dfc2ce6b61d15d87405fe6,42,45),(0x3f9844d44dfdec805a16a284,43,46),(0x15f863ab6256ed2848a37d78,43,56),(0x14e9725dc94bf51f813b4470,44,50),(0xaeee87c3a93b6515151e7929,46,46),(0x35980315892228ce25b3637c,46,48),(0x3145b3b999864bd0e736788,48,49),(0x5787ff744c735e407469160,48,57),(0xd92956987bb9091fd124970,49,50),(0x23e524a8814d90e6edcd6cc0,49,54),(0x23127a88878e43d0ff08d128,50,57),(0x1bb49b62c0e1e8718cc20860,51,57),(0x4044c29a133c54be231a05d8,53,56),(0x289f91bd677e3286493e7d68,55,56),(0x2a53764a938fe8a92ae0b438,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2cf6b4a2b5c23d381794b40,![3,-2,2,0,-4,-2,0,2,2,1,0,-2,2]),(0x63c262e426bbd39884550b0,![1,-3,-2,0,-2,-2,2,2,4,3,3,-2,-1]),(0x4f4068879b9d54c18715fd0,![0,1,2,1,-1,-4,-2,3,-1,3,-1,2,2]),(0x93ea04aa08121de943730,![20,-1,37,-4,-10,7,11,-40,-12,-7,-29,-11,20]),(0x1d99ea7f80a80d44060f40,![16,-6,8,-11,-33,4,-11,3,26,6,35,-40,4])]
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
theorem conclusion : AffineWireTree.Solves t3908 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3908

namespace W113Vega13.C00.N3912
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3912
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3912.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x716e807761d0c,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040135020604]⟩,⟨2,0xbd40087306538,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4ed72aaca7b96,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0x416626dcc2d22,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013602]⟩,⟨2,0x334ee13342054,0x1001010111002,[.raw 2 0x1f7757f 12 0x1360201390138012e020608]⟩,⟨2,0x497586b084834,0x110201001110,[.raw 2 0x35fdf57 21 0x12d020a350a330a32052e021d04190218020f0f11]⟩,⟨2,0x7879e7b0d1408,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f02013302240223020a08]⟩,⟨2,0x87273549b5dd8,0x101021010011,[.raw 2 0x377ddf5 8 0x130020404013202]⟩,⟨2,0x8c9f442140620,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x63f009e609440,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3912.length) := [(0x48d685a39185a0,2,50),(0xe4c47aca0260f4,2,56),(0x276e1b09c71d98,6,29),(0x69456d682dad0,6,40),(0x3f02f552c525e0,6,51),(0x8a9552d21dc0dc,6,53),(0xb9f48da1975238,6,56),(0x2bf75c1f0d54dc,9,59),(0x8d1e03994e74e0,12,24),(0xf16753084e3e0,12,48),(0x1581469c0d59fc,13,48),(0x8b33de32e504,13,58),(0x5f0895015b20e,14,45),(0x198bb877f5529c,14,50),(0x1e946c7ad91a7c,14,57),(0xcf3ed4611196,17,46),(0x148412d0915200,17,51),(0x3a347618f6a10,18,32),(0x12ebe68ff2ebc,18,46),(0x6ddb33dadafe6,21,45),(0x5cd125500e80,21,51),(0x10377a3a6a250,22,24),(0x19493a5f1544,22,46),(0x9ee2bc9f644c,24,40),(0xb2cc63920ada0,24,44),(0x208b39e51edb54,24,45),(0x1ed696fbc10048,24,46),(0x19b3f195ba5fb4,24,48),(0x2f2745c43f6884,24,53),(0xde1ac7c611594,24,55),(0x3dba2fe45ce84,24,57),(0x390c292050788,24,58),(0xbb07d6f18018e,25,51),(0xbda461e17e838,25,55),(0x16dc8c9a370fae,25,57),(0xa61c92fae7068,27,45),(0x1c61b2e597e5f8,29,48),(0x3f5105560168a,31,45),(0x1602f78f0b855c,31,46),(0x1aa8e153ae694,31,50),(0xbfedaa5cfb8,32,40),(0x360fff2a8ef82c,32,43),(0x24266b08fe2aa,32,46),(0x1c70f7105e33c,32,51),(0x6af3746229ac4,32,53),(0x128778495050a4,32,54),(0x2505979187cf8c,32,55),(0xee37ca79400a0,32,57),(0x2768c225ed04a,33,51),(0x34320e163b1a7a,33,57),(0x6924fd7f5338f0,35,36),(0x3f1829bd6c948,36,38),(0xe9e4a1c80d90,36,40),(0x441f8a4702f730,36,55),(0x1ff201db31e95,38,45),(0x1c3106955791a,38,59),(0x40bc3a4ce7e1,39,46),(0x75d29f18f21a,39,59),(0x3dbdcf1ee959b,40,46),(0x31ccc2059fe0,40,48),(0x12834b09bdcf6,40,58),(0x2ab4aaa11bf4e,40,59),(0x2103835b09f06,42,46),(0xd16b7224cb38,43,57),(0x28e59c5cf35807,45,45),(0x3f2a17179a5dfc,45,50),(0x729ad0f99e21e,45,59),(0x2beb8ec7338e1c,46,46),(0x22c363c6614724,46,50),(0x112368e6d1f104,48,57),(0xb89d62986b926,50,50),(0x1057fe277c2dfa,50,56),(0x1af82a532eb8b0,51,59),(0x3e2ed2ca806966,53,58),(0x89b666a2e8a,54,58),(0x584fced713ddf2,55,55),(0xc8fcde2c662f8,55,57),(0xa5f137b1a885ec,55,58),(0x11acfd37f8f21c,55,59),(0x18aea37f1462f4,57,57),(0xd681f0ac55f78,57,58),(0x2cb2c59610dcfa,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3912 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3912

namespace W113Vega13.C00.N3913
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3913
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3913.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x602e908cd098,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0xab398a04d04,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013602]⟩,⟨2,0x296b11dbcb06,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040135020604]⟩,⟨2,0x900657b28ff0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xcd3078e2b0ee,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013502]⟩,⟨2,0x735bcbe84eb4,0x110201001110,[.raw 2 0x35fdf57 21 0x12d020a350a330a32052e021d04190218020f0f11]⟩,⟨2,0x75adce7baf32,0x1010120101100,[.raw 2 0x1ddf75f 8 0x132020130020404]⟩,⟨2,0x4aeffbb9b022,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x7a07eda9522,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x4e84763defbe,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af11013b020a04]⟩,⟨2,0x31566b9353a6,0x1201011000011,[.raw 2 0x1f75ff5 10 0x130020c04012b020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3913.length) := [(0x36c28d507eba4,2,59),(0xc2983111e58b0,6,29),(0x34908ef25cee,6,40),(0x221f5201611fe,10,48),(0x250e16cbf203e,12,58),(0x2a1448f1101c,13,13),(0x170db26a5c8be,13,48),(0x1cfeb26f0cdcc,13,54),(0x272557597880,13,55),(0x18d51693865a,13,58),(0x3b170b047dac,14,20),(0x63bc545de480,14,48),(0x207a03ece2a74,14,50),(0xfb535ca5e3d4,14,51),(0x1bb9360f7398c,14,53),(0x4fb490368dca,14,57),(0x26deebefabdc,14,58),(0xda5823dd5e4,14,59),(0x154b3851dd98,17,24),(0x57feadd5d262,17,55),(0x4cd2e80736c,18,24),(0x680892f5912,18,46),(0x11e7ee2743454,20,45),(0x14d2cafdac120,20,46),(0x1c0b296f3b50,21,56),(0xeb949eea2060,22,24),(0x74b42a29293c,22,45),(0x3c608e023016,22,46),(0xf85d8671f8a4,22,48),(0x5a99e8b1620a,22,58),(0x36dfd12b547c,24,24),(0x25051689f776,24,40),(0x7dda0bc46f4,24,49),(0x53d33e3cb24c,24,51),(0x1a3cbc4ec78f6,24,57),(0x1c6a5879722ba,24,59),(0x296a71b04528,25,25),(0x67554ebe9cbc,25,36),(0x15fd907a7527e,25,54),(0x1447b9d77c5fa,25,57),(0x18ef0f93193ca,25,59),(0x4db47231ad48,26,55),(0x2af85a1f7a0c,27,46),(0x37f1a1544b34,29,32),(0xe255f17910c4,29,45),(0x680d936b05d6,31,46),(0xbc9851f1b8d6,31,50),(0x640ee62e887c,32,32),(0x2fb7dd2521874,32,36),(0x51bb3ebffa68,32,50),(0x2faac097677b4,32,53),(0xe8508bcf93a0,32,54),(0x3012ed969206,32,57),(0x25e1db059b93c,32,59),(0xe9ae3b127996,33,45),(0x1ec94f7bb56,33,50),(0x3012ed969206,33,57),(0x78f8fda805b0,33,59),(0x4df360303245,38,45),(0x1ccb2823bb2c,39,45),(0x4ac5df869fb6,39,46),(0x1119b76e7bc,39,58),(0x1c69423cce7e,40,46),(0x2761612569262,43,55),(0x2c4bf337769b,45,45),(0x7487010ac1ded,46,46),(0x121fe29920429,46,55),(0x1abd7ce217ac,46,59),(0xceaa000a2e71,47,49),(0x61f85401e862,47,58),(0xa2d864cf582f,48,49),(0xbc75161488d9,49,56),(0xceaa000a2e71,55,55),(0x190ed1d865fa5,55,57),(0x382237f7d0a7d,55,58),(0x31bf5e699ab92,57,58),(0x15a85c021aa38,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C00.N3913

namespace W113Vega13.C00.N3915
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3915
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3915.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x1d76b464028ff6bdced3ee4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xcafecc7131372a22183a20,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020135020a020606]⟩,⟨2,0x8532100654b96062228b4,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040135020604]⟩,⟨2,0xfc082ce082d1d835e2ba4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x897a06ff0d117b22303660,0x1001010100120,[.raw 2 0x1f777df 14 0x13b013901380601370224020a06]⟩,⟨2,0x7e1fc0b47ce2930eff0e28,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13b0139013806053a053905380a35052e01280a241423082104201915]⟩,⟨2,0x629332bd1458311bfd230c,0x1001010100210,[.raw 2 0x1f777f7 12 0x13b0139013806012e020604]⟩,⟨2,0x753effdc71754844b90c64,0x110101000112,[.raw 2 0x35ddfd7 12 0x1390138012e020608013602]⟩,⟨2,0xbc7ce96fb0a87f268ffa10,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013602]⟩,⟨2,0x6424aade065c5f1e5d4c54,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0x1ea40f1adcd359e19f77cc,0x110101011201,[.raw 2 0x35ddd7d 12 0x12e020604013b0139013806]⟩,⟨2,0x652cd7970b1d670e6ebd78,0x110101211001,[.raw 2 0x35ddd7d 29 0x53a053905380a35052e01280a241423082104201915013b0139013806]⟩,⟨2,0x5a18c7f78517a28f30aac8,0x2100111100,[.raw 2 0x3fdf55f 16 0x13b013a01390138012e0a012c020c04]⟩,⟨2,0x262d4fa16fb4cc7e03d7cc,0x1002100111100,[.raw 2 0x1fdf55f 14 0x13b013a01390135012e0a012c02]⟩,⟨2,0xb30fce8c137527382619c8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404012c02]⟩,⟨2,0x530f181c9034e36d8053cc,0x1001210100100,[.raw 2 0x1f777df 18 0x13b01390138013301320a01370224020a06]⟩,⟨2,0x1ac5f2f03737e54bb92bb8,0x1010210101100,[.raw 2 0x1df775f 31 0x132020f390a380f370f331430052b142406210e1d021a02190a180613461b]⟩,⟨2,0x4eb3cc525af200008ca208,0x1001010111002,[.raw 2 0x1f7757f 12 0x1360201390138012e020608]⟩,⟨2,0x48bda32335b095bd261de8,0x1001011200011,[.raw 2 0x1f75ff5 10 0x135020604012b020a04]⟩,⟨2,0x79639cd31b29616723163c,0x101021010011,[.raw 2 0x377ddf5 8 0x130020404013202]⟩,⟨2,0x6e6867443b774e3f608c90,0x101201010011,[.raw 2 0x377ddf5 31 0xf390a380f370f331430052b142406210e1d021a02190a180613461b013202]⟩,⟨2,0x3fef92bfa67fbfdc58c308,0x110210000111,[.raw 2 0x35f7fd5 14 0x1310130012e022408013a020c04]⟩,⟨2,0xcf85555da46b081ef29cc,0x1110210000111,[.raw 2 0x15f7fd5 23 0x539053805350a2e142402180210040e020d0f13013a02]⟩,⟨2,0x71d10c0c534f0700fd23e8,0x112010000111,[.raw 2 0x35f7fd5 12 0x1310130012e06013a020c04]⟩,⟨2,0x27fea45222d075a7cdb7b8,0x1011011200011,[.raw 2 0x1d75ff5 10 0x135020a020606012b02]⟩,⟨2,0x6fdf6760065d2abe7984cc,0x1001010100021,[.raw 2 0x1f777fd 8 0x13502012d020404]⟩,⟨2,0x44f1dd9f6fc66194cd1a3c,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x7797d4978360a439696f30,0x1001210110001,[.raw 2 0x1f775fd 21 0xa350a330a32052e021d04190218020f0f11012d02]⟩,⟨2,0x73a268e3e4239ade41270,0x1002101111000,[.raw 2 0x1fdd57f 12 0x13a020c0401310130012e06]⟩,⟨2,0x5de2b6f52c365e03e680a8,0x112101000011,[.raw 2 0x35ddff5 14 0x13a01390135012e012c0a013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3915.length) := [(0x32997463992165f3abd580,13,13),(0xc60b084820827ec37b24b8,13,14),(0x2b37fb3fb5108cde1efd22,13,40),(0x4fd35a037c65a641e91f37c,13,55),(0xa66f9b84cbf9d7022c9284,14,53),(0x2c66fe5e93d5f2f01eab8,16,45),(0x18505727f8b594ab66c33e8,16,46),(0x38cf5b2616f0e42fade43c0,16,59),(0x8957073aca371992076cb8,18,32),(0x56deaa9be48669031f894,18,46),(0x9ea24406390859785959a4,18,51),(0x314573275638a6cd74d2108,18,59),(0x96a410d8e2fb08aa038df0,19,57),(0x1d41dc1beaeff4310e78568,21,36),(0x1f68b5cc7c773cfbf0206d0,21,50),(0x64557880016f837a65dbfc,21,53),(0x3c510fdb21775820e3bb0e0,21,56),(0xe15cb9cbba207e5a85558,21,57),(0xb873e57e73fde69c0bd8dc,22,46),(0xf698237280bff66a2967e4,22,59),(0x1b3232006ebe3f530b81c0,23,57),(0x94d7778856d8d7c07dc88,24,35),(0x32d7e7bb36b697527e38088,24,53),(0x4651c0f00b0212f612caa2,25,40),(0x137b4993a00830296ba75c0,25,57),(0x22d9c812f3d273640b24b28,26,53),(0x2ff0d173da822fefc6a7b4,26,57),(0x8ab7f5539911339087da8,27,50),(0x20fbe94ba3df4b26bea758,28,36),(0x160923e09322a12d6670a0,31,31),(0x27597597608515a805322a4,31,45),(0x2455f90bd738f7e698b006c,31,46),(0x1286b2ab352d2c1a030418,31,50),(0xc0b5813a168eb7430f01dc,31,56),(0x1289314f8efcf650663cda,32,40),(0x3ef80a15e928b34ee0dbd8,32,51),(0x415ecad0f123b342ddca494,33,57),(0x4d14506a6ca87165c85bd4,36,40),(0x1f894c0b490ebc451c8220,36,42),(0xad3d3a4359045c2e32f01a,38,50),(0x511bed63117ef01faeff8,38,53),(0x80d9a2d1e18dc03bdb3850,38,56),(0x79c70fe7392fe673485e64,38,57),(0x3658c46d83c366d3633e02,38,58),(0x1fc002ac3fa4b38f4f94ca,39,45),(0x8e235a802622eada2bda0,39,57),(0x2784f66f53b247691f378,39,59),(0xe2d3450d68b16f7e400159,40,46),(0x28a889ec1990acd95b6ae3,40,50),(0x287d4f862443a7d61ba83f,40,51),(0x7aaddb3fcd9825fdbceb4,40,58),(0x2c59d2ab9fcd4a46f0dc31,40,59),(0x43b5e18a438d275c329fc,41,50),(0x10cb6dad168261bee2bef0,41,57),(0x3278c9323514f01c68a8b0,41,58),(0x339f88a819ec1b2b33bffc,42,46),(0x4aaa7b8cf6356215892182,42,48),(0x1bdff8f73cb40e3a192c6,42,56),(0x42ac07289854012eea0c54,42,57),(0xa48f94719c43169bbc81ee2,43,43),(0x10cd1d0bba87cbe1ec454f6,55,55),(0x74bdfc6881c7aa36d4761d8,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3915 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3915

namespace W113Vega13.C00.N3916
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3916
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3916.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x182bdb8945c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1c110a6078,0x110201001110,[.raw 2 0x35fdf57 21 0x12d020a350a330a32052e021d04190218020f0f11]⟩,⟨2,0x770cb03506,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0x35697c8356,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013602]⟩,⟨2,0x766d6123d8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x49bf5240a,0x1001010112001,[.raw 2 0x1f775fd 6 0x13602012d02]⟩,⟨2,0x2253f8e066,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x2198c84890,0x1001210110001,[.raw 2 0x1f775fd 21 0xa350a330a32052e021d04190218020f0f11012d02]⟩,⟨2,0xc25c0447e8,0x110201010011,[.raw 2 0x35fddf5 12 0x13b02040401330132012f06]⟩,⟨2,0x67dd5c542e,0x1001210101100,[.raw 2 0x1f7775f 12 0x1330132012f06013b020404]⟩,⟨2,0x4873d022b0,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013502]⟩,⟨2,0x2489fdd27e,0x1002101111000,[.raw 2 0x1fdd57f 12 0x13a020c0401310130012e06]⟩,⟨2,0x182d0e5aac,0x112010000111,[.raw 2 0x35f7fd5 12 0x1310130012e06013a020c04]⟩,⟨2,0x69940232e2,0x1001011200011,[.raw 2 0x1f75ff5 10 0x135020604012b020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3916.length) := [(0x1d9c6b1c230,3,33),(0x3981de87390,6,29),(0x6118fddba02,6,58),(0x3a0a3d98540,12,13),(0x1e6f61ec1b4,12,33),(0x2bb32196e4,13,14),(0x527c68118,13,40),(0x22365d55810,13,48),(0x1ed2149336e,13,50),(0x12d2c5db98e,13,54),(0x209fb754f20,13,55),(0x674ba459c2,13,58),(0x9a1b0a5060,14,14),(0xe3212739a0,14,24),(0x286709aef0,14,29),(0xe1a910c9fe,14,46),(0x860f33dbf6,14,48),(0xeafef111d6,14,50),(0x269eeedf4fe,14,59),(0x1617e17932e,16,46),(0x940a345900,18,24),(0xa3bcaac926,18,46),(0x25b2132e00,21,48),(0x9608770c6,22,46),(0x1c68e3426c2,22,48),(0x22f1ebb0f0e,22,50),(0x1be1321318,24,40),(0x14bb30b61de,24,47),(0x1a09a521cd2,24,48),(0x19055810966,24,50),(0xbf5e35f84,24,53),(0xad5bf4df90,24,54),(0x6e14d2aafa,24,58),(0x198b96d9e0,25,43),(0x162627c58d8,25,53),(0x27887b782a,25,56),(0xa1c727ede,25,58),(0x2e8c78a88a8,25,59),(0x4fa80528670,26,35),(0xec6875e022,26,43),(0x32279210b8,26,50),(0x18a9c7bc5a,26,57),(0x1774d0538b6,31,45),(0x8f966aec64,31,46),(0x5eab0a00dc,32,35),(0x3e7b5503138,32,43),(0x746daac15c,32,49),(0x19b982ae466,32,50),(0x1b423990d8a,32,53),(0xf9961b212e,32,56),(0x75c4254952,32,57),(0x1eb70ff647a,32,58),(0x3a76b27dc40,32,59),(0x1805e7e414c,33,35),(0x27956a86de,33,43),(0x3a081d661c,33,50),(0x229ca9a2ab8,33,54),(0x45b0e5b2e40,33,59),(0x29763269e,38,45),(0x28d82e738f,38,50),(0xf654c3214,39,45),(0x3c43078e8,39,46),(0x466b45497,40,46),(0x911f83e0e,44,50),(0xe814ec967,46,50),(0xf27008febd,46,54),(0x52f3f0b8f60,47,57),(0x1529eded9b4,48,49),(0xd54ae07fd9,48,58),(0xab72bd87f6,49,50),(0xcc38e841cb,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C00.N3916

namespace W113Vega13.C00.N3920
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3920
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3920.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1d4ebcd56ab72048,0x110100211100,[.raw 2 0x35dfd5f 23 0x53c0531052e052b0420021d0216020f14110135020604]⟩,⟨2,0x4752f5be1ddc3ff6,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013502]⟩,⟨2,0x284463e9d56c15fe,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x28e4ae23244a2f70,0x210101001110,[.raw 2 0x3dddf57 27 0x12d020f3c0a3b05360a350f3305320531052e1423060e040d1417]⟩,⟨2,0xf94aa4de0de299c,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013602]⟩,⟨2,0x6e4af07a876f41a8,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d02053c053b0a350531052e021d021a0419020d1413]⟩,⟨2,0x1a9e0d3e51de8e12,0x1001010112001,[.raw 2 0x1f775fd 6 0x13602012d02]⟩,⟨2,0x17ab8108959fbb98,0x210110101100,[.raw 2 0x3dd775f 31 0x1e13c01fa3801af3232317d2e032707263220461f1e0f460e03a917013a02]⟩,⟨2,0xcee669919fa96,0x1010120101100,[.raw 2 0x1ddf75f 8 0x132020130020404]⟩,⟨2,0x3da66f5a184063b8,0x101021010011,[.raw 2 0x377ddf5 8 0x130020404013202]⟩,⟨2,0x115fecaf79ec88a,0x1201001010011,[.raw 2 0x1f7ddf5 31 0x13a0201e13c01fa3801af3232317d2e032707263220461f1e0f460e03a917]⟩,⟨2,0x318966d14b107c2,0x1011010200111,[.raw 2 0x1d77fd5 21 0x53519341e311e2e01290a160c15550f013c020604]⟩,⟨2,0x279e3b0104ebd864,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1f192705dc656bd2,0x1211010000111,[.raw 2 0x1d77fd5 23 0x53c0a3505310a2e052d0218060e020d0f11013c020604]⟩,⟨2,0x5c9775d566e82160,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13b02012c02]⟩,⟨2,0x2ff1ef61c9b113ac,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x51109fae20b417c6,0x200100111000,[.raw 2 0x3fdf57f 22 0x13c02022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x5bff81b749a8d26,0x112101010001,[.raw 2 0x35dddfd 8 0x133020a04012f02]⟩,⟨2,0xd0b680f9b74be1c,0x1200100111000,[.raw 2 0x1fdf57f 21 0x13c020c0405390531053002210220021b040e0f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3920.length) := [(0x6a760cac1b34122f8,6,29),(0x29eda30a5a96aae,6,40),(0x19bfd9a9256dbbb90,12,33),(0x2e147e41a6bec58,13,13),(0x32e78c247b9b8360,13,14),(0x51645d4029a2433e,13,48),(0xe89c22c5fde35c18,13,54),(0x84180df15e602760,13,58),(0x3eeca2804c2ed98,14,14),(0x2bd49c6565498b64,14,31),(0x3396451b8d567842,14,47),(0x32d09474e2aa4b7a,14,48),(0x799f051494ed86ba,14,55),(0x9e37453d15e18788,15,58),(0x6234c3faf4e1452,16,59),(0xa9ff8764c788098,17,25),(0x70a11707997c2c98,18,24),(0x2fb16b4aba1d124,18,33),(0x26ef1766ffa0e8f6,18,46),(0x3f7b7813b7b6cec,20,24),(0x14ec7828bd880566c,20,46),(0x237f8929864820,21,21),(0x3ea6dd4ab50e83d8,21,25),(0x42e26ef174ab994,21,29),(0xbb390bfd0f6d905e,21,50),(0x1b779e2d4e4e5aa,21,56),(0x47384977f5f3e874,22,45),(0x8b0aada2bd8e168,22,46),(0x687ce2b78c3a8a2,22,56),(0x38d62fd568931058,22,59),(0x15ba8448a28541b8,23,32),(0x2610fb8f969d9484,24,24),(0x2b71ac86476ac58c,24,29),(0x18c881a210f0af2,24,42),(0x1cfc05612896bf8e,24,46),(0xde574576f86dda4,24,51),(0x20fcec1ed76f3ec0,25,32),(0xb7d866061e84c04,25,50),(0x156aa28199656ed96,25,60),(0x22fe5f37bef7ed76,26,47),(0x43c1dc03fb7ec558,26,50),(0xa331369ae2c9c38,26,53),(0x835d42790ec8d8f4,26,60),(0x2349c10c1606dea2,27,45),(0x145ba73eb93f3e64,29,32),(0x63e86ae77f32bb8,29,57),(0x3058e5f9242b050c,30,45),(0x11f3a1a4f7f0f71a,31,45),(0xac4de95f2b3a14ac,31,46),(0x8bb2260f3f52332c,31,50),(0x119e84405bc9bebec,32,36),(0x5e8065df45f37870,32,51),(0x63a5ac46ce4df9ca,32,53),(0x27f63803c32009bf4,32,60),(0x2d50bf43b38002e,33,39),(0x5fff973d1d2a1132,33,50),(0x5bf6b07513339240,33,51),(0x121d0fd8705218428,33,60),(0x19cc0c08571d00f3,38,45),(0x300d61912830b157,38,50),(0x1fda7c43dd4e106b,39,45),(0x18e29a39863d1af3,39,46),(0xcdde8a21d4bc400,39,57),(0x2d39ae3d37b87cf,39,59),(0xb24ee15c352400b,40,57),(0x33e41ea3428be72f,44,57),(0x33e90d87f7ea86aad,46,46),(0x18ec6afd91ce38379,46,55),(0xb8834f7888077c90,47,49),(0xa87ee4fddb5a0fab,49,56),(0x5035e6cc72844116,56,57),(0x154674d27c7b093c2,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3920 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3920

namespace W113Vega13.C00.N3921
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3921
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3921.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x13099542d61e2cf0e,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040135020604]⟩,⟨2,0x2786eb9136834cb00,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x47c70485100fa82c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xd9b199d9f17aaf62,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x18199b12acc025de,0x210110101100,[.raw 2 0x3dd775f 10 0x132012c012b06013a02]⟩,⟨2,0x269a81fa98ab27e8,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x13a020132012c012b06]⟩,⟨2,0x28ee97cac00fcc9e,0x1010210101100,[.raw 2 0x1df775f 29 0x13202143a0f380f3319300f2d052b14240a21101d02190e1808135519]⟩,⟨2,0x1ef718a6093fa6bb8,0x101021010011,[.raw 2 0x377ddf5 8 0x130020404013202]⟩,⟨2,0x182d610d12e7ed82,0x101201010011,[.raw 2 0x377ddf5 29 0x143a0f380f3319300f2d052b14240a21101d02190e1808135519013202]⟩,⟨2,0xeeafdcdaa2a4e90a,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013502]⟩,⟨2,0x2048bc64b496b20a,0x112101010001,[.raw 2 0x35dddfd 8 0x133020a04012f02]⟩,⟨2,0x1a91a0ca90e782f2,0x1002010101110,[.raw 2 0x1ff7757 8 0x12f020133020a04]⟩,⟨2,0x1bedf0e4f5fbbc748,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f02013302240223020a08]⟩,⟨2,0x1718ce5eaa6b4de,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013602]⟩,⟨2,0x295d872b61e5bb6b8,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0x1cf22d504b86787e,0x110201001110,[.raw 2 0x35fdf57 21 0x12d020a350a330a32052e021d04190218020f0f11]⟩,⟨2,0x6981a1c718de4754,0x1011010200011,[.raw 2 0x1d77ff5 10 0x135020a04012b020604]⟩,⟨2,0xf0e8f5cfc701510a,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13b02012c02]⟩,⟨2,0xbeff769728ade23e,0x1001210110001,[.raw 2 0x1f775fd 21 0xa350a330a32052e021d04190218020f0f11012d02]⟩,⟨2,0xde0c784f6b05d6ec,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13c02012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3921.length) := [(0xa097caf0545b0e8a0,6,29),(0x6381d5638a95e94b0,12,24),(0xe1058b20a7f7b464,13,13),(0xf316042ad673ba,13,38),(0x631fe2ffaf18bd0,13,40),(0x5e54cce41000b9716,13,48),(0x3d618346c44f65b5e,13,54),(0x19215ebc7933fca06,13,58),(0x43a0e8a229e45ced6,14,46),(0xd194ef75b3ca7374,14,48),(0x453c2b4f9ab073752,14,53),(0xa37eb6eebf0721be,14,54),(0x3471437f188a9203a,14,58),(0x18c63ac9e46ba7f84,15,58),(0x20796df06f3ba6a16,16,46),(0x6005d47b9d12fa2c,18,32),(0x39557e088138142c,18,46),(0xbe70043ec826546e,20,45),(0xaaded292ad018d16,21,51),(0x4249ce3424aeeb968,21,56),(0x26a3e7529d6605a20,22,36),(0x3c40286fc0d66ee0,22,48),(0xc1cd997b4846aeaa,22,51),(0x1708e42c749201298,22,60),(0x2eb9b148574acebc,23,32),(0x3af91773aa8c6aab8,23,51),(0x319ac1e390dcf530,24,40),(0x43b996289e836c5ce,24,45),(0xdb8a8740d2e8b010,24,50),(0x5de225da390be6f30,25,35),(0x6d009d57c79a63cf8,25,51),(0x318228625ce5a340,26,50),(0x2e1dc48ffcd523402,27,45),(0x4bc3a0011b733dec,27,50),(0x447d3dda84051df0c,29,51),(0xfa5975f6efb0e162,29,57),(0x47e41e1a73a67118c,31,45),(0x5ea560de912e14d18,31,46),(0x99d282971c68eb18,32,32),(0x74d14a0f684800af0,32,36),(0x2810cbae2f98a558,32,40),(0xc10b5f97f2228d4e,32,51),(0x65c1aa38ed1b9f9a8,33,50),(0x525e01a1300324d2,33,51),(0x735ce91ef2b257058,33,58),(0x15546eec5a8d58f78,36,38),(0x2ba04049c87389e4,36,39),(0x156c6984132f878a,38,57),(0x35972c18d47baa21,39,45),(0x2fbc5cc1bc47fc63,39,59),(0x76ac377437d70838,39,60),(0x6380915950b77fae,40,46),(0x2b1c8f7a3f019add,40,57),(0x23e64d72e8239e1d,40,59),(0x1ac316c8c580e44a,40,60),(0x1070c8d6c2b1066f,41,45),(0x4d42cf879c51c1a,41,57),(0x1d8a2b8062df9908,42,45),(0x10a2aca50c472b953c,43,43),(0x465e3d94ae6b9caf0,43,53),(0x40172a97a58de7c42,46,46),(0x9fa626a97d35e6690,46,50),(0x2e74da623b04d25e5,46,54),(0x122645e3425779455,46,59),(0x676faf380eadb95cb,50,57),(0x12e1d0d12d78d65e2f,50,60),(0xb72ad14281e209f56,51,60),(0x237a3e63f810c86c28,53,59),(0x1316f2be0058607948,53,60),(0xbe08117ecd511c3c,56,56),(0x5d2fb12265f2fe615,58,58),(0x669ea7b0f9e54722e,58,59)]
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
theorem conclusion : AffineWireTree.Solves t3921 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3921

namespace W113Vega13.C00.N3922
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3922
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3922.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xa1b473ee423a,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b02233b19350a320a30012801270a1f0a0e180d460c7815]⟩,⟨2,0x4632373b0b2,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040135020604]⟩,⟨2,0xa2f7a7a16de4,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0x34d8c5cbf35c,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,0x4f07df120566,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013502]⟩,⟨2,0xbb9fdb006ee,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013602]⟩,⟨2,0xcaf6bb887f4a,0x1001010110021,[.raw 2 0x1f775fd 8 0x135020404012d02]⟩,⟨2,0xda113af74ac2,0x110201000011,[.raw 2 0x35fdff5 24 0x13b022404012a01290128012701261421141a461801af11]⟩,⟨2,0x467aa07e661a,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x1376f1322660a,0x1211011000011,[.raw 2 0x1d75ff5 25 0x233b19350a320a30012801270a1f0a0e180d460c7815012b02]⟩,⟨2,0x7504892a2c02,0x210110101100,[.raw 2 0x3dd775f 31 0x193b01963801af320196307d2e192d192b0427012632203c0f02ac17013a02]⟩,⟨2,0x3c58d3802a96,0x112001000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x9653270fbb10,0x110100201100,[.raw 2 0x35dff5f 26 0x13b0132012b06012a01290128012701261421141a461901af11]⟩,⟨2,0x11bbab68711a,0x1001210101100,[.raw 2 0x1f7775f 14 0x1330132012f06013b0224020406]⟩,⟨2,0x37176eb6faf0,0x110201001110,[.raw 2 0x35fdf57 21 0x12d020a350a330a32052e021d04190218020f0f11]⟩,⟨2,0x542a86dabf8e,0x1001210110001,[.raw 2 0x1f775fd 21 0xa350a330a32052e021d04190218020f0f11012d02]⟩,⟨2,0x891a6574172,0x2110111100,[.raw 2 0x3fd755f 17 0x538052c0221022006180a0b013b020c04]⟩,⟨2,0x6931780e4a0e,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3922.length) := [(0x87a4f9bde160c,6,29),(0x4bfdb75296e8,6,40),(0x514e6d238cb7e,6,51),(0x259decb63ccec,12,13),(0x2fa443fda0180,12,14),(0x116466c8a24b4,12,33),(0x1f43db76efa0,13,13),(0x5f68b2adf2b8,13,14),(0xd12bb4a442f8,13,48),(0x2a03d206eef6a,13,50),(0x318f423adf07e,13,54),(0x46cae606e0738,13,59),(0x1099be458b6c,14,14),(0xb3b9a14a2f4,14,23),(0x1cd49428eb8d8,14,24),(0x9459d5850f08,14,31),(0x159007048cdd8,14,48),(0xfe5f3a7bd3cc,14,50),(0x3a0d9ba210808,14,53),(0x1aceb1605b392,14,59),(0x7fcecf97113e,15,45),(0x83cbe9603464,15,57),(0x12d044d7a516e,16,46),(0x6aaef84029ec,17,24),(0x7cedca1cb680,18,24),(0x83fa0be40212,18,46),(0x7a68a125effc,21,36),(0x15f70393a5868,22,36),(0x98c380bd1a32,22,46),(0x1478da2fd1e3e,22,48),(0x12fc4ffc50c3c,23,24),(0x1eb14c8f35614,24,50),(0xf3dafcf3784,24,51),(0xf1591844330c,24,54),(0x3d6eed3fb3fbe,24,59),(0x3f97aac5da4c,25,25),(0x118f79ee47406,25,50),(0x17d5cd121efa6,25,53),(0x9b83cfa7bf22,25,54),(0x180c8f30ee640,25,56),(0x7686881177a6,26,46),(0xdf8112b5df06,26,47),(0x2ceae4198e700,26,50),(0x529448164624,30,50),(0x259274a5169b4,31,45),(0x180f71592b3ee,31,46),(0x4ea47480b2d76,31,50),(0xd85e57428374,31,57),(0x3e0b14f7ebbc2,31,59),(0x15705406e8f38,32,32),(0x77c964adbad8,32,36),(0xdf1fe0199dfa,32,43),(0x28eb1c023e58,32,50),(0x2853666a18190,32,53),(0x1cb598c5d52a2,32,56),(0x63565b88fc10,32,59),(0x1ab880306cde4,33,36),(0x38d4010945404,33,58),(0x15be0f21589d6,33,59),(0x8e8c9e76e80,35,43),(0x19f796951bb3,38,45),(0x4d2c128cef07,38,50),(0x24ada8ca9ab4,39,45),(0x185c8afae395,40,46),(0x36fc2c30af7,41,57),(0x157890c3a1e,42,57),(0x17d0e16996428,43,47),(0x30fe7f664630b,46,46),(0xe2930680711e,49,50),(0x1497dc77082fa,56,57),(0x2504f10f85a7d,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3922 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3922

namespace W113Vega13.C00.N3924
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3924
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3924.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xdce4abc2389bd732c00,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040135020604]⟩,⟨2,0xe142345fa65cfcf7500,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xde549f5bb9446a4f5ee,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x283cb1273b7046aab02,0x1001010110021,[.raw 2 0x1f775fd 8 0x135020404012d02]⟩,⟨2,0xece1a821b18fa55d5e,0x1001010112001,[.raw 2 0x1f775fd 6 0x13602012d02]⟩,⟨2,0xc70fae98621f0b0f9e,0x10210101100,[.raw 2 0x3df775f 10 0x13a020133020c020106]⟩,⟨2,0x2260c3b07e22b4c34c8,0x10120101100,[.raw 2 0x3ddf75f 19 0x13a020a30052b022102190218040d140c0f0f]⟩,⟨2,0x14c3dc2cd89ebd417a8,0x101021010011,[.raw 2 0x377ddf5 8 0x130020404013202]⟩,⟨2,0x5cc499d93ae323e5ac8,0x1101021010011,[.raw 2 0x177ddf5 19 0xa30052b022102190218040d140c0f0f013a02]⟩,⟨2,0x7dcf0cb68e409059fa6,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013502]⟩,⟨2,0x2d5b3439d3b7613af2c,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f02013302240223020a08]⟩,⟨2,0x1f1975e7b64e8f26f2a,0x1011011020011,[.raw 2 0x1d75ff5 6 0x13b02012b02]⟩,⟨2,0x76934d6fa20b1448d1c,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013602]⟩,⟨2,0x1eca9b1e7cdf384567a,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0x3c1c32011a674f0fef8,0x110101210001,[.raw 2 0x35dddfd 12 0x13302240223020a08012f02]⟩,⟨2,0x3532112a4d058830b54,0x1001210110001,[.raw 2 0x1f775fd 21 0xa350a330a32052e021d04190218020f0f11012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3924.length) := [(0x15bf9e6f0f39c77d1ca,2,40),(0x2aee1800811416cfce84,2,51),(0x8053d44ae3bdf54b2352,2,53),(0x3765bb411b2a03098cec,2,54),(0x4e476770506fb015a17a,4,55),(0x41ea042fbe9554b99238,6,29),(0xe6bb959d284bafa2d4b2,6,51),(0xcf76e1f95dc37ee051c0,6,53),(0xbd40722d2ee80aa4f59c,6,56),(0x33a69882551833e9644e,6,58),(0x29d54cf81ff344397948,10,24),(0x8018ec258f05b7f3ca18,10,36),(0x49b925e67a679225f41c,11,46),(0x14a632f913f7d94bdb08,12,14),(0x798664d91ad67a7f192c,12,24),(0x28688e3325d817960318,12,33),(0x43b7c46235c65397bd0c,12,36),(0x569908fbdb74f028f3ea,12,46),(0x14c99f15ae47a9d792cc0,12,48),(0x11b9d4438e9d00c285e72,12,59),(0x16c79de763a93ac76802,13,55),(0x934c992a51e76168cde,14,45),(0xd740d7809f6ea404998,14,46),(0x12719b1f5b8c72adc2b0,14,53),(0x25cc4035271f6d32a26,16,46),(0xf6a3d5803a2a2fb4bc,20,45),(0x2662dfcd00602b0cd58e,21,45),(0x58129ee4a3589578fe4,21,58),(0x18889b36dbf01003e44,22,24),(0xb137617dbd9ce19f60,24,28),(0x152620eadf84bc18f7d8,24,35),(0x309a9cabe6236c4c6204,24,45),(0x1f6f13562ae467c7d59e,24,50),(0x3da773caa07ba05ec13c,24,51),(0x5358f8a17fb176b11cee,24,53),(0x1be5afed2f4d10ad22be,24,54),(0x2cbb2083d0a37d50a4,25,38),(0x9b64ed16897e915b38,25,40),(0x6ffd1d8a47fde60e182,25,51),(0xe2d0dee294f1071c04,25,55),(0x6bc9e253b41d1bbc5ae,25,57),(0x1f5b5f8f9504d933fcc,29,36),(0x20a9fc94f8b7bb3d483a,29,48),(0x6433d9e02faea13620,32,32),(0x2eb09dd46cbbb982abee,32,50),(0x331ba25a57915f374b4e,32,51),(0x962b01eea1764c14a26,32,54),(0x63e07531003476140f2e,33,45),(0xf62ab634dab3f65ef10,33,51),(0x3b7d0026a8ea64c913b0,35,46),(0x21313786fe27e573c32,36,40),(0x7a97664ef0ca531b1b26,36,46),(0x83a9836616647b99a982,36,49),(0x3dd650054f1c3d3d27a2,36,53),(0x2108d2e5fd5f6a130a84,36,55),(0x6da0164ccbe88fa9916,38,45),(0x6e888084671af0032fc,40,46),(0x3eff2682a26e43883c0,40,59),(0xecae5d040b7cc7cb63,42,46),(0x3614a4ef470edf0a1941,43,46),(0x3b924db0fbfce279c25d,43,55),(0x2b48a2247675e40d52d6,45,50),(0x2bf97eb95cbd8dd32dea,46,46),(0x3e55043048a95fea8d14,46,53),(0x472786616f7f9661513,47,58),(0x4380a02c59aa9630590,47,59),(0x178a0d338794b429862,48,49),(0xfffadfa989b52efc97b,48,59),(0x27a8a40393f25c69c909,51,59),(0x3e82aed7b3b170e2f04b,53,59),(0xafba77ffda6b8f49815,54,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xd7733b3fc7d243052f0,![3,1,2,-1,-4,-4,-2,4,-2,3,3,-1,0]),(0x37d79fa3a912c7ca064,![1,0,0,2,-1,-3,0,4,0,3,3,-4,-2]),(0x1d8767a030af0c3dc0,![3,-1,1,-4,6,-22,12,-5,10,6,5,5,40]),(0x13b525df039f775acc,![7,4,26,3,1,28,4,-40,-6,-7,-19,-22,1])]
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
theorem conclusion : AffineWireTree.Solves t3924 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3924

namespace W113Vega13.C00.N3925
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3925
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3925.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x190c5b3a641e0,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040135020604]⟩,⟨2,0xa54b4730d1f7e,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0x1154e5627fc1fc,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013502]⟩,⟨2,0x53f0f731f880,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013602]⟩,⟨2,0xab783c0ceb2b4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1392685282d10,0x1110101001120,[.raw 2 0x15ddf5f 10 0x12d020c040138020404]⟩,⟨2,0x8e1216a9a27f4,0x110100201100,[.raw 2 0x35dff5f 24 0x13b020a04012a01290128012701261421141a461901af11]⟩,⟨2,0x9d0e201012904,0x10120101100,[.raw 2 0x3ddf75f 19 0x13a020a30052b022102190218040d140c0f0f]⟩,⟨2,0x35dbb24a24da4,0x101021010011,[.raw 2 0x377ddf5 8 0x130020404013202]⟩,⟨2,0x3008aa3ba9d0,0x1001010112001,[.raw 2 0x1f775fd 6 0x13602012d02]⟩,⟨2,0x3d9c0e297d954,0x1001210110001,[.raw 2 0x1f775fd 21 0xa350a330a32052e021d04190218020f0f11012d02]⟩,⟨2,0xb1c17ad157d88,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x328b3277d8556,0x210101001110,[.raw 2 0x3dddf57 21 0x12d020f3b0536053305320531052e0419060d0a11]⟩,⟨2,0x11941f05d9328,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x1c119ad8e2d7c,0x1101001012011,[.raw 2 0x177ddf5 8 0x137020c04013a02]⟩,⟨2,0x56272be92ee0,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af11013b020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3925.length) := [(0x6f11895ca0ee0,2,18),(0xf6408995bd3570,6,29),(0x65038adce60a8,6,40),(0xe4ba93ada8508,10,31),(0x4ed4fb28be220,12,15),(0x74e318105e080,12,26),(0x1b65a02ca58b18,12,31),(0x74fa7801763e8,12,33),(0x4700e9fd43598,13,13),(0x7f7f293c167d8,13,48),(0x2a509cc343ef10,13,54),(0xea4ddd96996e0,13,55),(0x541f41a21d030,14,14),(0x33bed643e7bb8,14,20),(0x630dadb28a48,14,40),(0xad7e2003c4064,14,48),(0x136c4a734b12c4,14,50),(0x287c258c89460c,14,53),(0x2d66ef47ea4a0,14,59),(0x276a7d945f110,15,55),(0x12cdeb82b4998,17,24),(0xb741f869f30,17,25),(0x836bfea515fd8,18,24),(0xebf89133d88,18,25),(0xb37c6e3a2906c,18,46),(0x4a74075ff1480,20,24),(0x1b40162559908,20,33),(0xefdeea7d315a6,20,45),(0xb602ea2c28724,20,46),(0xb6e1f35144a08,21,24),(0x42316939243f8,22,24),(0x1466d84b7c2e0,22,33),(0xc74ac1139ffce,22,45),(0x1d8243030f030,24,24),(0x192b977eee588,24,40),(0x5c828b5ff7a84,24,50),(0x91b34f7641f08,25,25),(0x246793b3a0108,25,32),(0x1bf3c288b9ce40,25,35),(0x232ef52b157c4c,25,59),(0x14af70e1db53d8,26,59),(0x130e4a2523934,27,45),(0x37ebb5f5b2614,27,46),(0xfdaaa6537c30,29,32),(0x12f2f783caf70,29,33),(0x1de78cb7461c4,29,46),(0x276a7d945f110,29,58),(0xb0b5790c84b20,31,45),(0x12b3b29bd39708,31,46),(0x55df06071c62d0,32,36),(0x1894f38585914,32,51),(0x167f1c6de179e4,32,53),(0x8364b479f1dcc,32,55),(0x51d047daae2b0,32,56),(0x44eb9cb50edf1c,32,59),(0x3c466d59a0fd4,33,45),(0x67b747e4abc20,33,55),(0x9f24f8569cba4,33,59),(0x60a0fc254891c,38,45),(0x7c8e43952904,38,58),(0x2ecba42a729a1,39,45),(0x8db89b6a77320,39,46),(0x1594f07e99c3a,40,58),(0x4e10a337842a,41,45),(0x754c05ee232d,42,45),(0x40d3cb38bb546e,43,55),(0xa5d00c808be996,46,46),(0x167e687b9cec9e,46,55),(0x1e94c300ec6690,48,49),(0x1a6a6d25b1113a,49,59),(0x223f0837ceedde,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3925 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3925

namespace W113Vega13.C00.N3929
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3929
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3929.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x411b290050f3bfdd8ebe,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040135020604]⟩,⟨2,0x8677e87ad72ae5a8d880,0x110101011201,[.raw 2 0x35ddd7d 12 0x12e020604013a0135012d06]⟩,⟨2,0x4a901e7a5dc576eb92e2,0x1001010200110,[.raw 2 0x1f77fd7 20 0x13a0135012d0601360133012d02240223020a0c]⟩,⟨2,0xf8ff146922d3d63a1cc,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f02013302240223020a08]⟩,⟨2,0x12084b679d4f43e6a8d34,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380132012c06]⟩,⟨2,0x40477d8e31f32c9cbe74,0x1001010100210,[.raw 2 0x1f777f7 12 0x13a0135012d06012e020604]⟩,⟨2,0x53a288f8d8c5e632a8,0x1002010100110,[.raw 2 0x1ff77d7 16 0x13a0135012d0601360133012d020a08]⟩,⟨2,0x4763db8c20cf9af25fb0,0x1002010101110,[.raw 2 0x1ff7757 8 0x12f020133020a04]⟩,⟨2,0x2f4ddb7724feb1267538,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0x2ec00e04ddb9061040c0,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013602]⟩,⟨2,0x56e1442e55b1dbcb7a4,0x110101200110,[.raw 2 0x35ddfd7 34 0x5539413801d73702ac35413003952d552b052a01a220221d4c19081003a919013602]⟩,⟨2,0x6461674e94ea1a3a37ec,0x112101000110,[.raw 2 0x35ddfd7 10 0x1330131012d06013602]⟩,⟨2,0xe8fc5a4c47a143e520a,0x110101001210,[.raw 2 0x35ddf77 8 0x12d02013a020004]⟩,⟨2,0xfe8679c47a90237741a,0x101021010011,[.raw 2 0x377ddf5 8 0x130020404013202]⟩,⟨2,0x400358a37b911ca8c63c,0x101201010011,[.raw 2 0x377ddf5 29 0xa380f350f3314300f2d0a2b0a2408210e1d04190a1804134119013202]⟩,⟨2,0xa58d2bc6d7a41cd47034,0x1001210110001,[.raw 2 0x1f775fd 28 0x413714366e354133642e04291424041d16192c18121701e617012d02]⟩,⟨2,0xb9717a2c31f318d4620,0x1201010110001,[.raw 2 0x1f775fd 31 0x2d3a283814374b3528302d2e3c2b032828230219080f040e0c0d781b012d02]⟩,⟨2,0x251b5065a6a0ef4b1202,0x1001010100021,[.raw 2 0x1f777fd 8 0x13502012d020404]⟩,⟨2,0x29b391b4dcef0a6288c,0x1011010201011,[.raw 2 0x1d77f75 20 0x1360135012d020a08013a0133012d022402230a]⟩,⟨2,0x1c16e03d0f08097150d2,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201380132012b06]⟩,⟨2,0x1977b30ead155175adf8,0x112101010001,[.raw 2 0x35dddfd 8 0x133020a04012f02]⟩,⟨2,0x33fe830449b923ef4306,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013a0136012d022408]⟩,⟨2,0xf4786d9100c870254b8,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1380132012c06012b02]⟩,⟨2,0x37706ff4b5e34bb75606,0x1010120101100,[.raw 2 0x1ddf75f 8 0x132020130020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3929.length) := [(0x5476629852adda29c2f0,6,29),(0x2a2dd63bd6c2743937e0,13,13),(0x152d6e888ec8534a2714,13,14),(0xeb09f4f2baaa82f9d0c,13,40),(0xd674182a388f886e9000,13,48),(0xe1fd89c4f30ddbecbb06,13,56),(0x2fadf27dd69ffeaf87da8,14,36),(0x1d057bdcdaacf6246b7ca,14,46),(0x13512e5915884b276899c,14,48),(0x304f44f21be8c4cff0e2,14,53),(0x7581e7375621da89c408,14,55),(0xb3d87aaab572d09f383c,14,56),(0x824902d2d37b2dbf0690,15,46),(0x11d07495979adc3599432,15,50),(0xa20bc53d12c9f1caaa34,15,54),(0xd878fce644fb3944ceb6,15,56),(0x1cbbe012a05c318cb146,16,54),(0x4219f48a02196253991a,16,58),(0x2e2e50e9246c726dd3ca,17,43),(0x173405f053394667fae8,18,36),(0x32c23d76f35e369f9daa,18,46),(0x52301db03bd992e1af3a,18,54),(0x1001d719fa8b33d6555a4,18,58),(0x25be4133c4b8c5c002b0,19,56),(0x6f3bc4666b28740f352e,20,58),(0x48d69aa6d0821759e78,21,55),(0xfe3726e0d040ca67a494,22,48),(0x21e73107a641e287f06c,23,35),(0x16fee675240917e36c64,23,40),(0x215a357e9b3e3bf0485fa,24,53),(0x18e188e07036cd092378,25,40),(0x16d91ca75576e1a8801e2,25,51),(0xa2f37a97df6b749ccf80,25,53),(0x9e6eefc08c0c25131ac0,26,56),(0x48700981b990faef4f56,27,45),(0x2cb2e908c9c7c8ac550a,27,55),(0x4fd4c222acb9be71a056,28,51),(0xe69a49ef327f0b2cb56,29,38),(0x123d74932ce8b2ba85b4,29,48),(0xaa9305ecb045b48e61d0,29,51),(0x1e3ea68debdae4c89a92,29,55),(0x139698b465cc5e252402a,31,46),(0x2caa2a1106f389e20a46,31,53),(0x9bab95174526a79f20ac,32,32),(0x34f5676b19047b9ad50e0,32,36),(0x13346beda405c69a5f86a,32,43),(0x97f2fee55c614fff5024,32,51),(0x948e7c153c4e4effefdc,33,53),(0x10d793f9c5ef99b44e7ae,33,55),(0x21b95f70abfa95738eada,33,56),(0x6c008d08c581eaa8c8a,36,40),(0x220411e80308b2602736,38,50),(0xdd85327b98e820e5b98,38,53),(0x5c6094493ec57ae98504,39,45),(0xacd83dc8b994fc9c398,39,48),(0x38e8c4a67090cd4c3fbe,39,58),(0x2d08157cfa5e1a88333c,40,46),(0x7dc331afe21ad183a77,40,51),(0x1255cbc5d553b7b38e98,40,55),(0x1584516aef8d56d83140,40,58),(0x521eef0f4f0674a3a4f1,41,45),(0x28a2543c2bf3b93e3634,41,51),(0x216ee491c80fc045cad8,42,55),(0x1e81cf974e332ebf3e7df,43,43),(0x631904b835bd7ddfb638,44,48),(0x90a4a5beb42336a78521,50,57),(0x943a6f98d94edd380d489,53,58),(0x9da94b419a5909c8b551,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3929 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3929

namespace W113Vega13.C00.N3931
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3931
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3931.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x10e44ee72c784e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1163d7355ac36,0x110101012001,[.raw 2 0x35dddfd 6 0x13b02012f02]⟩,⟨2,0x62096ecee1da4,0x110101011002,[.raw 2 0x35ddd7f 6 0x13b02013402]⟩,⟨2,0xe567c1512ad4,0x110100211100,[.raw 2 0x35dfd5f 12 0x13b0131012b060135020604]⟩,⟨2,0x34f0f03279b6,0x120101011001,[.raw 2 0x37ddd7d 6 0x13b02013102]⟩,⟨2,0x7aa48926f15d0,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013b02]⟩,⟨2,0x6e91d20d2d052,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0x1bc16cea08d5c,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013602]⟩,⟨2,0xea8d02456828,0x1001010110021,[.raw 2 0x1f775fd 8 0x135020404012d02]⟩,⟨2,0x29628d1dc3c18,0x1001210110001,[.raw 2 0x1f775fd 28 0x413714366e354133642e04291424041d16192c18121701e617012d02]⟩,⟨2,0xcffa138e57b4,0x110201011011,[.raw 2 0x35fdd75 12 0x13b02010401370133012f06]⟩,⟨2,0x1b99dd51a5f62,0x1001011200011,[.raw 2 0x1f75ff5 12 0x135020604013b0131012b06]⟩,⟨2,0x4e128a388a1f6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x85239e7a9f9e,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3931.length) := [(0x327ee7abc60d38,6,29),(0xad163eee01108,13,13),(0x2572418dbb024,13,14),(0x8d9b40bd11374,13,24),(0xe4116640313c,13,45),(0x1f4afe24a03ca,13,47),(0x123f2db35dc78,13,48),(0xff89e627e6afe,13,53),(0x3fba63e615420,13,56),(0x1f75014cafe74a,13,58),(0x44c6cc5ef1d98,14,14),(0x809e1aebf5058,14,24),(0x23bc2e710c902,14,46),(0xd30d1b4359cba,14,48),(0x1abffa445ba70c,14,53),(0x179964955748ec,14,55),(0xd48ac0c3f0c6a,14,56),(0x1186b0991d9138,14,58),(0x4b847511174fc,16,24),(0x8bcc1d5719542,16,46),(0x2c889297b1d8,17,25),(0x12c9f17aec2f0,18,32),(0xba58a86f12374,18,46),(0x3562b095b98ba,20,45),(0x30768133e5708,21,48),(0xde73383104810,21,55),(0x8b4e3f3097f38,22,48),(0x2cf4603a882a,22,54),(0x5f5c5aded8172,22,55),(0xada25f7b85fae,22,59),(0x2d6db5f8466d8,24,35),(0x1bdc9a8690912,24,39),(0x1488bdb9eb0c4,24,40),(0xb462f55de59e,24,41),(0x2881244bfd4bc,24,48),(0x2008281f2804c8,24,53),(0x5779ffff4bc14,24,56),(0x351a0bdf2bb3a,24,58),(0x46590ad3b7a34,25,32),(0x3202015aa700,25,38),(0x6a3d12ff0bd56,25,43),(0x129e5a12b5db1a,25,51),(0x1a763b77bd5df6,25,53),(0x588b938aabea8,25,56),(0xae4f0d9481840,26,35),(0x12996a04920d5a,26,47),(0x12431123832032,26,55),(0x1604cd79358c,27,59),(0x17f3bca689760,29,45),(0x8b3cb1a56c254,31,45),(0x1837ec0c288492,31,59),(0xd72578a20feac,32,32),(0xe54c48f6b7932,32,43),(0x8e9468ce2c0c4,32,51),(0x3ab12156e89280,32,53),(0x122de692ce907e,32,55),(0xa496be89e5ece,33,43),(0xac3dbd054671a,33,55),(0xba358d58ba9ac,33,56),(0x2c310c13e80a9,38,59),(0x391d17755c4a8,39,45),(0x1005d6ad2cbf2,40,46),(0x6038078b5ea3,41,45),(0xb560d01b170be,44,55),(0x1b856c3a7e23d5,46,46),(0x60144fa9b2b48,46,54),(0x3c8e190b99941a,47,57),(0x9e3840ce092d7,48,49),(0xa6e2cdde64d4e,48,55),(0x15c439df97be0c,48,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3931 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3931

namespace W113Vega13.C00.N3932
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3932
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3932.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x35b35be1f2,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040135020604]⟩,⟨2,0x111064aea1c,0x1001010100120,[.raw 2 0x1f777df 8 0x13b02013a020404]⟩,⟨2,0xbb9c1b4560,0x110101011201,[.raw 2 0x35ddd7d 8 0x12e020604013b02]⟩,⟨2,0x232f89a449e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x94a6e28e8a,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0x77644a0552,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013602]⟩,⟨2,0xd44be8858,0x110101011021,[.raw 2 0x35ddd7d 8 0x13a020404013b02]⟩,⟨2,0xbd60396d04,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x8d2d65ce98,0x110201011011,[.raw 2 0x35fdd75 12 0x13a02040401370133012f06]⟩,⟨2,0x1bf0c159d8,0x1001010110021,[.raw 2 0x1f775fd 8 0x135020404012d02]⟩,⟨2,0x88cde13b50,0x1001010112001,[.raw 2 0x1f775fd 6 0x13602012d02]⟩,⟨2,0x1bb2657098,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3932.length) := [(0x710ed0515b8,6,29),(0x1190ae849e,6,40),(0x8ffbec65680,10,48),(0x1de919b2b04,12,13),(0x433ac866c4c,12,14),(0x1f971906d18,12,33),(0xf2ed9767d4,13,13),(0x127da24527c,13,14),(0xeff8844ed0,13,24),(0x609a78733c,13,48),(0x316a04057e,13,51),(0x4d6533bd16,13,54),(0x7bf85fa86,13,56),(0x7d1cd606638,13,58),(0xf82e09c28,14,24),(0x2173a577c56,14,46),(0x1b38b561c66,14,48),(0x5df48955b0,14,50),(0xf5839e3328,14,51),(0x1770c833900,14,55),(0x362dcec16a6,14,58),(0xd6bad3e028,15,46),(0xc472775bdc,16,24),(0x2c50c48688,16,46),(0x52e8c3b348,17,46),(0xa17f9befc6,17,59),(0x6516b67c38,18,32),(0x1958ce292a8,18,46),(0x168716615ea,20,45),(0x16303b5504c,21,48),(0x3a4e3874548,21,55),(0x1fcb50496c,22,46),(0x418ed44624,22,48),(0x17049c54850,22,54),(0x105c27726f,24,39),(0x65e8f2622d,24,40),(0x19d5136cdb6,24,44),(0x2907a429fc,24,48),(0xe7660408e1,24,53),(0x17e475d241c,24,55),(0x2c311a32e3e,24,56),(0x26d7e3aad11,24,58),(0x10c15e9f350,25,32),(0x2a90ef44f8e,25,51),(0x14c8dd535ec,25,54),(0x10c3ee1c0b2,25,55),(0x2a14b51ccfc,25,56),(0x1a49b2920e8,26,35),(0xc8201d467c,26,55),(0x689f35831c,31,46),(0xdfd97dbcc,31,55),(0x1b71b5cb9d4,32,32),(0x21425ce8fa2,32,43),(0xbfeaecd97a,32,51),(0x5509e145d22,32,53),(0x262f7996b8a,32,55),(0x1fbc6a7658e,32,58),(0x283b91388d4,33,43),(0x7ffdd61870,33,45),(0x10fc1f0ab50,33,50),(0x2b757f6be5c,33,58),(0x1b291fce3c,38,45),(0x33f2991bca,39,45),(0x4549ee67fed,43,59),(0x17a4ff8799,46,46),(0x3b22a176db4,47,55),(0x79a5ecd5a0a,47,59),(0x80eb1709dc,48,55),(0xa3e512af5a,48,57),(0x22f9fba57e,50,57),(0x5838064f86c,54,57),(0x22bd9140fa3,56,59),(0x1daabe69da3,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C00.N3932

namespace W113Vega13.C00.N3934
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3934
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3934.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x31dbf9d9ec8ff534,0x110201010011,[.raw 2 0x35fddf5 12 0x13a02240401330132012f06]⟩,⟨2,0x12e46489ed5f50fa0,0x110101011002,[.raw 2 0x35ddd7f 10 0x13a0139012e06013402]⟩,⟨2,0x1030445439d6da564,0x110101010021,[.raw 2 0x35dddfd 8 0x13a022404012f02]⟩,⟨2,0x2c24c37e5fc536256,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380132012c06]⟩,⟨2,0xb807509d53e23fc8,0x1001010102110,[.raw 2 0x1f777d7 10 0x12f02013a0139012e06]⟩,⟨2,0x6277df85c43dd2a0,0x1001210101100,[.raw 2 0x1f7775f 12 0x1330132012f06013a022404]⟩,⟨2,0x2a2e87f5c9ec08e8,0x1001210100110,[.raw 2 0x1f777d7 35 0xa382837143514340f300f2f282d0a2b0c1d06191218021302103c1b013a0139012e06]⟩,⟨2,0x19d6d2164011d2a44,0x1002110101100,[.raw 2 0x1fd775f 10 0x1330132012f06013a02]⟩,⟨2,0x4a9faa631d944642,0x112001010011,[.raw 2 0x35fddf5 10 0x13a0201330132012f06]⟩,⟨2,0x315e136a9d67a732,0x121001010011,[.raw 2 0x377ddf5 6 0x13a02013202]⟩,⟨2,0x5e8130bb0af91c0,0x1200110101100,[.raw 2 0x1fd775f 40 0x3c23902c53802de3701963502c53002ac2f04a62e02f72b0227082664235010280e05a31b013a02]⟩,⟨2,0x44c8cfd9e772793e,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0x94cb132f9b2ea732,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013602]⟩,⟨2,0x229e54fa0e93012a,0x1001210110001,[.raw 2 0x1f775fd 28 0x413714366e354133642e04291424041d16192c18121701e617012d02]⟩,⟨2,0x10eaa17c3b50e05d4,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1380132012c06012b02]⟩,⟨2,0x269d7bc4d84a3512,0x1001011200011,[.raw 2 0x1f75ff5 21 0x5390a350530052d041904150212190f012b020a04]⟩,⟨2,0x1de95379e02a2761c,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x2f1fd55369a85260,0x111020000111,[.raw 2 0x357ffd5 12 0x1310130012e060139020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3934.length) := [(0x3320a31c6e9b714e,2,42),(0x16e878cad6d316930,13,13),(0x3e0cecf20db7d054,13,45),(0x32445b71f12667146,13,48),(0x17d7128cddf0baf7a,13,54),(0x10239e8cd48c94dd0,13,57),(0xa315ccf233ee3350,14,14),(0x13306ab3d7b9ae2fc,14,16),(0x1d0b3f4b0e9b05e2c,14,22),(0x32445b71f12667146,14,56),(0x8315c9bd76bce6fc,15,26),(0x188a83595121a6896,15,46),(0xca888ce506a527a8,15,47),(0x1ecc23c61a4b0d766,15,54),(0x130da040d0a3f34ce,16,45),(0xc30204e393625e1c,16,46),(0x635386dcc14a0610,18,24),(0xcbd556496266d7c8,18,25),(0x108ab0ab32374a49c,18,46),(0xf5b887fca17d306e,20,57),(0x32445b71f12667146,21,48),(0x37d931507b927ee3c,21,55),(0xb7e6271decd8df90,22,22),(0x13f00984c3f27614,22,24),(0xad17a8e248df05d2,22,48),(0x3dcd9cc43e530462,22,54),(0x37c808e9a9834a65e,22,57),(0x168c0dd1bbfe7e18,24,28),(0x257eb808677cde2a,24,39),(0x29f76998dc36bf6e,24,40),(0x36b58a8cd51c551e,24,42),(0xf850d127e3390f28,24,48),(0x9ef7a4ff5bc02178,25,43),(0x24c0557db21dd1f92,25,51),(0x4489c397b60d04c58,25,53),(0x3045dbcf73d2c6f4,26,26),(0x10eeac7d8e6e24dbc,26,43),(0x8dae5e95fb365a20,26,46),(0x3440b32c3249ef00e,26,47),(0xb7317c86c17ad9c6,26,55),(0x1d3c80849e5445ba4,27,45),(0x2d8d59d9363b56ea,27,57),(0x6615ac5820eb8e9e,27,58),(0x2954cb47b7eebaa40,29,57),(0x36d06991c1e057e0a,29,58),(0x3a75080ebeddaa07a,31,46),(0x14a67bcf7f7c54f22,31,57),(0x3434739229d7c9bac,32,32),(0x29c4e684bc7fa0b1e,32,43),(0x2239a20aa11363404,32,51),(0x5e734ab6363a6c3d4,32,53),(0x3011efe71fc9c4804,32,55),(0xb25c82be0426600c,33,48),(0x61e70e6b2550fc34,33,53),(0x1b78520064f502900,33,55),(0x286248b07e96abbb0,33,56),(0x53d0fb73f3db458f4,33,57),(0xd41cc422b4a1dab5,38,57),(0x46da1a141da4b9f8,38,58),(0x480b7633e8a7f1f3,39,45),(0x5f50a92e054b13d8,40,46),(0x7c839b4f97a47d1,40,58),(0x22e0c449a519765f,41,45),(0x8b83e3a941f63f0,41,46),(0x52be6897f6300ea,41,57),(0x9ae348bf6cb8d0b,42,46),(0x45d69b06456e24920,44,58),(0x1fb2992d53cd41091,48,49),(0x1b0bb2635b62d8e8d,48,55),(0x2a2673336a90b8f7d,55,58)]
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
theorem conclusion : AffineWireTree.Solves t3934 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3934

namespace W113Vega13.C00.N3935
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3935
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3935.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x834eebf7e0,0x110100211100,[.raw 2 0x35dfd5f 21 0x12b020a0405390a350530052d041904150212190f]⟩,⟨2,0x3e90d7952ad0,0x1001010201110,[.raw 2 0x1f77f57 32 0x12f0241390538413737330530462e02290a2401fa23142102201e1d02197d1b]⟩,⟨2,0x567c57dcdb54,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380132012c06]⟩,⟨2,0x467d001edb2e,0x2000110101100,[.raw 2 0x3fd775f 8 0x13a020138020a04]⟩,⟨2,0x1abbb82854ae,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1380132012c06012b02]⟩,⟨2,0x40079e19858,0x1002010101110,[.raw 2 0x1ff7757 8 0x12f020133020a04]⟩,⟨2,0x1adcecfc8968,0x2111001010011,[.raw 2 0x357ddf5 8 0x138020a04013a02]⟩,⟨2,0xf7005d17962,0x1001210110001,[.raw 2 0x1f775fd 28 0x413714366e354133642e04291424041d16192c18121701e617012d02]⟩,⟨2,0x2990fe03cf38,0x111021010011,[.raw 2 0x357ddf5 8 0x12c020404013a02]⟩,⟨2,0xaef1e05a20e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a020404012c02]⟩,⟨2,0x5d6671c960b4,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013502]⟩,⟨2,0x30c4918c0d62,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x3cfba05c552,0x111020000111,[.raw 2 0x357ffd5 12 0x1310130012e060139020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3935.length) := [(0x6d196e47b3b0,2,18),(0x15809ad96a36,2,39),(0x1f86afc4d3bd4,6,29),(0x1e18f766a3a4,6,40),(0x7bbaa6c8a30c,10,14),(0x893e0d89e4e4,10,48),(0xb559e9f06a6,10,57),(0x2fb4eadd23f8,13,13),(0x803fbeb68810,13,35),(0xc7cf2143e0dc,13,45),(0x66267d014c9e,13,47),(0xdf20158436da,13,48),(0x1795748a06e18,13,54),(0xed3e50668fe2,13,56),(0x9f141799294a,13,57),(0x228ae9fe00c4,13,58),(0x1933365ad5c,14,14),(0x1011ed1f1b98,14,29),(0x2988bd8d5b2,14,44),(0x4ea54a3eaa92,14,45),(0x8c6e0ff136a0,14,46),(0x54bca6fd43ca,14,49),(0x8e98814ffeb8,14,55),(0xebcf38b76bc,17,46),(0x49bdf9d67bc,18,24),(0x49bdf9d67bc,18,32),(0x16a7f4bef3c2,18,46),(0x3026fa8482c,20,24),(0x14b2cfb4af96,20,45),(0x3f79da54877c,21,48),(0x159f2cb8b1fa,21,57),(0x2abdeef32556,22,48),(0x85aa98c9a766,22,55),(0x90e8608b7fb6,22,57),(0x4ef34555d66,23,45),(0x149f205d2464,24,28),(0x69f933769058,24,29),(0x6b4415d06e6a,24,43),(0x2565d8370966,24,45),(0x3be83c83f562,24,51),(0x92712609f568,24,53),(0x13c6ccc050df4,24,57),(0x824a52cc8282,24,58),(0xd7f464369594,25,35),(0x237bc3c20de,25,39),(0x66b5df3a844,25,40),(0xb5c00408ef1a,25,51),(0x63e4ebac3ce2,25,53),(0x11ded49662100,26,46),(0xfaae87216f20,26,47),(0x36439dfca8ac,26,56),(0x4aff895e0ad2,31,45),(0x64dec29ef1fa,31,46),(0xb85af098356,31,54),(0x2c0c89aff700,32,32),(0x87471ccfc66,32,40),(0x9fa63b2faf5e,32,43),(0x2cd66af4589a,32,53),(0x7ff5a25718a,32,54),(0x465210bc573e,32,57),(0x7301fb81492,33,39),(0x3afa6713a898,33,45),(0x560b32c1d296,33,46),(0x3ac77890bd64,33,51),(0x4aff895e0ad2,33,56),(0xbb31414c2eb6,33,58),(0x6b6bc5dccde,38,45),(0x2328e049e4b4,40,46),(0x248e55f70d2,42,45),(0x61489459c1d3,45,55),(0x913b4bfdc132,49,57),(0xf283e0578305,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3935 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3935

namespace W113Vega13.C00.N3938
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3938
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3938.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3ffaa25590,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x449c14a9f4,0x110100211100,[.raw 2 0x35dfd5f 12 0x1390138012b060135020604]⟩,⟨2,0x3fafadedc4,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f02013a022404]⟩,⟨2,0x48c6b3f9c,0x110101010021,[.raw 2 0x35dddfd 8 0x13a022404012f02]⟩,⟨2,0x2523ae9f80,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0x319bb4df20,0x110201001110,[.raw 2 0x35fdf57 28 0x12d02413714366e354133642e04291424041d16192c18121701e617]⟩,⟨2,0xa034d07c0,0x210101001110,[.raw 2 0x3dddf57 14 0x12d020139013701360130012b0a]⟩,⟨2,0xec613d4ac,0x1001210101100,[.raw 2 0x1f7775f 12 0x1330132012f06013a022404]⟩,⟨2,0x89fb4ad00,0x10120101100,[.raw 2 0x3ddf75f 19 0x138020a30052b022102190218040d140c0f0f]⟩,⟨2,0x1312a667ec,0x110201010011,[.raw 2 0x35fddf5 12 0x13a02240401330132012f06]⟩,⟨2,0xe0722c0c8,0x1001210110001,[.raw 2 0x1f775fd 28 0x413714366e354133642e04291424041d16192c18121701e617012d02]⟩,⟨2,0x3be2b3084,0x112001010011,[.raw 2 0x35fddf5 10 0x13a0201330132012f06]⟩,⟨2,0x12e84d418,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013502]⟩,⟨2,0x4443be729c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xb13594b2c,0x1011010200011,[.raw 2 0x1d77ff5 12 0x1390138013506012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3938.length) := [(0x1142f868f78,2,53),(0x263a5a2c,3,38),(0x2f486b4aa,6,40),(0x6a8bfeafe3e,6,51),(0xa014c2cd092,6,53),(0x4744065d98,12,13),(0x6d4b1bcb38,12,14),(0x22ca244e280,12,24),(0x75c14b8c00,12,26),(0x52b4496584,13,13),(0x2a316c0d90,13,14),(0xaf0c6d879a,13,45),(0x16f66679d6,13,46),(0x2179688298,13,48),(0x621c35835a,13,50),(0x8884cf06b8,13,51),(0x86f66e97ea,13,54),(0xc23ad9f9b6,14,45),(0x4fb6b415c6,14,46),(0x2470b34234,14,48),(0x1667c30faf0,14,50),(0x195d2a5debc,14,53),(0x9c24dbc480,14,54),(0x19416d3b2,15,45),(0x29e0a82dca,15,46),(0x9f6825e43e,16,46),(0xb17c59660,18,32),(0x4c4d022de6,18,46),(0x2df88ca390,19,46),(0x91a6d51b4,21,56),(0x1d12ba99e0,22,48),(0x26e8587dd4,22,56),(0x1d06859f1c,23,45),(0x9de8ba0b40,24,35),(0xe02c82556,24,40),(0xfa95b47950,24,48),(0x91bbde74be,24,51),(0x10c15b5fffa,24,53),(0xacb4bf1e0c,24,55),(0x12359eb0c8,25,35),(0x1230536f32,25,55),(0x6c527186d0,26,35),(0x514084263c,26,45),(0x80eefb328,27,55),(0x9e92f491ca,29,55),(0x8a4020b5e6,31,45),(0x2b23208ca,31,46),(0x342d7eede4,32,32),(0x6d7b9868c0,32,50),(0x1bbba81c64,32,53),(0x10cc85b588,32,55),(0x3c90ad43ba,33,45),(0x84fe2e2434,33,55),(0x1db4667e788,35,36),(0x25c6bb42084,35,43),(0x2b51a62742,36,46),(0x146cbb144b0,36,47),(0x20a593b8c0,38,45),(0x3aefc542a,38,56),(0x15456691e4a,43,47),(0x16268ff1f56,46,46),(0x141b27941f0,46,48),(0x9cc4b54f49,46,51),(0xcbaba14ed4,47,47),(0x4eba7dd48b,47,50),(0x948754459,47,54),(0x1457afa86db,48,55),(0x126aeda4d2,48,57),(0x2fa350c731c,48,58),(0xc7aae7d8a4,50,54),(0x18e29cd078b,50,56),(0x17236ce2b5c,54,54),(0x142de407a7d,54,56),(0x1425573fe4,55,58),(0x126aeda4d2,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3938 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3938

namespace W113Vega13.C00.N3939
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3939
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3939.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xc2835c95db6,0x110100211100,[.raw 2 0x35dfd5f 12 0x1390138012b060135020604]⟩,⟨2,0x3201e87499e8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1648ca74945e,0x1001010201110,[.raw 2 0x1f77f57 14 0x12f02013901380133022402230a]⟩,⟨2,0x40c5b1ab9a46,0x2000110101100,[.raw 2 0x3fd775f 6 0x13a02013902]⟩,⟨2,0xfd2666701ca,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f0201390138013306]⟩,⟨2,0x28397674df0,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0x87c2f94a62,0x210101001110,[.raw 2 0x3dddf57 14 0x12d020139013701360130012b0a]⟩,⟨2,0x2b164ce73634,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x360e5f77d0da,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013502]⟩,⟨2,0x14989838febc,0x111021010011,[.raw 2 0x357ddf5 17 0x53805300220021d021a040d0a0d013a02]⟩,⟨2,0x5f22de0a48a,0x2111001010011,[.raw 2 0x357ddf5 6 0x13902013a02]⟩,⟨2,0xf18b1fdd958,0x1001210110001,[.raw 2 0x1f775fd 28 0x413714366e354133642e04291424041d16192c18121701e617012d02]⟩,⟨2,0x56c0d34812a,0x110101210001,[.raw 2 0x35dddfd 14 0x13901380133022402230a012f02]⟩,⟨2,0x126ffbddf534,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x2a35f9a3724,0x1011010200011,[.raw 2 0x1d77ff5 23 0x1390138013506053a0530052b02210420021902110f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3939.length) := [(0xc3add2f278,2,40),(0x1290bb66af2c0,6,29),(0x1b98fd0c7db0,6,40),(0x1d5c45de2864,13,13),(0x1be353c079dc,13,14),(0x40a92be2260a,13,47),(0x2b6a050eabf6,13,48),(0x118ee69c348d2,13,54),(0xbba6494fa02,14,14),(0x25c8c0892552,14,22),(0x1ed5d01a4ef,14,44),(0x7d6b529c2832,14,45),(0x298bf3de1a4f,14,53),(0x3facc5e2d347,14,55),(0x20ea3a3361f3,14,57),(0x1c761a771a58,16,45),(0x37e30dce73f4,16,46),(0x1d448fbb40a0,18,24),(0x2764730a3b20,18,25),(0x191971357fb8,18,32),(0xae76d0eac702,18,46),(0x26fc5dea36ea,20,45),(0x10b4fd81a8b8,21,45),(0x592c5c3887f4,21,51),(0x3f219225c388,21,53),(0x3d03fc9695f0,21,56),(0x1dffc8b218c,22,25),(0xa712b419580c,22,58),(0x20cd0bcb50e,23,56),(0x54c5b105d44,24,29),(0x107db29ac5d02,24,45),(0x985fae4bd178,24,51),(0xd653cd678462,24,53),(0x61958d7bf578,24,54),(0xb7f3f5c73d04,24,58),(0x5beb6e21fb6,25,39),(0x211b89fe9b4,25,47),(0x369019c7ca1a,25,51),(0x44f334be705a,25,53),(0x247c0647670,25,57),(0x55bcea165c90,26,35),(0x16162bb28f2a,26,45),(0x5746f83d0a4,26,47),(0x363e5ba4a0c2,26,54),(0xecc09c566a4,28,56),(0x356954079ca,31,45),(0x88c4be4007c0,31,46),(0x31a99bb54210,32,32),(0x4551780b06,32,40),(0x3cc90ceed48e,32,43),(0x26a452474f6,32,51),(0x5f9f3b4468b4,32,53),(0xc1008d8bc32,32,54),(0x2a28cf4b2ea,32,56),(0x14bfa8f6f758,32,58),(0x54f1522273a4,33,45),(0x728e7b59e288,33,47),(0xd54898bfec6,33,58),(0xa0d99bba20e,38,45),(0x30231779ebf,38,56),(0x2ae21c65558,39,45),(0x63353315353,40,46),(0xc19d08f465,40,56),(0x63f42c76d80,42,45),(0xc3efdd0f181,46,46),(0xd787ef8f51c,48,49),(0x905b6e6573b8,48,57),(0xa449c613db0c,49,54),(0x8cadffcccdf8,49,58),(0x1b83d54ff050,51,56),(0x3aa5207978d6,54,55),(0x1b83d54ff050,54,56),(0x905b6e6573b8,56,56),(0x4fd980a802ce,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t3939 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3939

namespace W113Vega13.C00.N3940
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3940
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3940.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4702cd00c508,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040135020604]⟩,⟨2,0x62c696dc7154,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f02013302240223020a08]⟩,⟨2,0x15b0d7922c06e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x68776a4e7ee6,0x1002010101110,[.raw 2 0x1ff7757 8 0x12f020133020a04]⟩,⟨2,0x1a0c129f79f2c,0x120101100,[.raw 2 0x3fdf75f 22 0x13902012a01290128012701261421141a460d01af11]⟩,⟨2,0x3685df3f1806,0x110101210001,[.raw 2 0x35dddfd 12 0x13302240223020a08012f02]⟩,⟨2,0x2a7e5e72376c,0x1011010200110,[.raw 2 0x1d77fd7 14 0x1310201360133012d022402230a]⟩,⟨2,0x291ffa202e7a,0x1001010110021,[.raw 2 0x1f775fd 8 0x135020404012d02]⟩,⟨2,0x652be57d159c,0x1001210110001,[.raw 2 0x1f775fd 28 0x413714366e354133642e04291424041d16192c18121701e617012d02]⟩,⟨2,0xb512121e1be6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x7e19e454bbea,0x111021010011,[.raw 2 0x357ddf5 19 0x53805300220021d021a040d0a0d0139020c04]⟩,⟨2,0x121f6492d89b4,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013502]⟩,⟨2,0x27bb85054602,0x1011010200011,[.raw 2 0x1d77ff5 23 0x135020a0405390530052b02210420021902110a0c0f11]⟩,⟨2,0x5949a58c74d0,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3940.length) := [(0xe29deb507384,2,18),(0x22483dc9ef1fc,3,25),(0x645ff3c31ba14,6,29),(0xa4ed6900fd9c,6,40),(0x1a77124f2dd5a,6,55),(0xbd1022540530e,10,57),(0x1b6c008a470d8,12,22),(0x2aed766f950e4,12,24),(0x4ac58d0d43558,12,26),(0xc905b8d2f50c,13,13),(0x45e61d18cc74,13,14),(0x9d67c3d3acc,13,38),(0x1bcf7682f80be,13,47),(0x6bf74c0966838,13,54),(0xab24383b462c,14,14),(0x5bad2e30ba28,14,22),(0x28c4e9f98c3a4,14,45),(0xaacdd1b0961e,14,46),(0x1352d7065dc58,14,53),(0x16ea67b48a30,15,45),(0x63bfe4da3614,16,45),(0x1d79778dafe48,18,24),(0x2d52c8a9b0b4,18,25),(0xabe5b10bb194,18,32),(0x27e870a782faa,18,46),(0x655717e8d90,21,40),(0x9a6bdb4abbc2,21,45),(0x1826d6c33eaf2,21,50),(0x9c338190229c,21,51),(0x8633dbbba7ca,21,53),(0xb4e786b1aad0,21,55),(0x714ef5a839c2,21,57),(0x3318c6cbc5318,22,57),(0x22b04dcb39a4,24,24),(0x6f90030bee84,24,29),(0x45666d4894668,24,45),(0x4083abded428,24,51),(0x4bd691c430796,24,53),(0x5f26661a02426,24,57),(0x48a27e7a30b18,25,35),(0xde006910562,25,39),(0xaffbda53f2a6,25,45),(0x2ffc3cea32a2,25,47),(0x4ccadde11c63e,25,51),(0x10955785b29d0,25,53),(0xa4ab5769e428,26,35),(0xd2ce7459b706,26,47),(0x1abda8c942f6e,26,54),(0x27e870a782faa,31,46),(0xb3444b60387c,32,32),(0x5cd6b522ca0,32,40),(0x2918c9dd4f14e,32,43),(0x1b259f7d565e2,32,53),(0xeb819eb4ac6a,32,54),(0x1adbe3a9d3bf2,32,57),(0x3d7ad08c30f2e,33,45),(0x2580c54673cb0,33,47),(0x15e4c7ce0905c,33,53),(0x4fbcf9034b7a,38,45),(0x49c1d30946da,40,46),(0xe70aef4d322,42,45),(0xa08b83540cf,42,46),(0x2071a49557a4b,43,46),(0xbdfe3f5d0a6f,45,55),(0x17088b9342499,46,46),(0x15a1b95e29675,49,54),(0x1f0a7fec1eb19,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3940 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3940

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve3940 : AffineWireTree.Solves t3940 goal := N3940.conclusion
theorem solve3939 : AffineWireTree.Solves t3939 goal := N3939.conclusion
theorem solve3938 : AffineWireTree.Solves t3938 goal := N3938.conclusion
theorem solve3937 : AffineWireTree.Solves t3937 goal := AffineWireTree.combine t3937 l3937 goal solve3938 solve3939
theorem solve3936 : AffineWireTree.Solves t3936 goal := AffineWireTree.combine t3936 l3936 goal solve3937 solve3940
theorem solve3935 : AffineWireTree.Solves t3935 goal := N3935.conclusion
theorem solve3934 : AffineWireTree.Solves t3934 goal := N3934.conclusion
theorem solve3933 : AffineWireTree.Solves t3933 goal := AffineWireTree.combine t3933 l3933 goal solve3934 solve3935
theorem solve3932 : AffineWireTree.Solves t3932 goal := N3932.conclusion
theorem solve3931 : AffineWireTree.Solves t3931 goal := N3931.conclusion
theorem solve3930 : AffineWireTree.Solves t3930 goal := AffineWireTree.combine t3930 l3930 goal solve3931 solve3932
theorem solve3929 : AffineWireTree.Solves t3929 goal := N3929.conclusion
theorem solve3928 : AffineWireTree.Solves t3928 goal := AffineWireTree.combine t3928 l3928 goal solve3929 solve3930
theorem solve3927 : AffineWireTree.Solves t3927 goal := AffineWireTree.combine t3927 l3927 goal solve3928 solve3933
theorem solve3926 : AffineWireTree.Solves t3926 goal := AffineWireTree.combine t3926 l3926 goal solve3927 solve3936
theorem solve3925 : AffineWireTree.Solves t3925 goal := N3925.conclusion
theorem solve3924 : AffineWireTree.Solves t3924 goal := N3924.conclusion
theorem solve3923 : AffineWireTree.Solves t3923 goal := AffineWireTree.combine t3923 l3923 goal solve3924 solve3925
theorem solve3922 : AffineWireTree.Solves t3922 goal := N3922.conclusion
theorem solve3921 : AffineWireTree.Solves t3921 goal := N3921.conclusion
theorem solve3920 : AffineWireTree.Solves t3920 goal := N3920.conclusion
theorem solve3919 : AffineWireTree.Solves t3919 goal := AffineWireTree.combine t3919 l3919 goal solve3920 solve3921
theorem solve3918 : AffineWireTree.Solves t3918 goal := AffineWireTree.combine t3918 l3918 goal solve3919 solve3922
theorem solve3917 : AffineWireTree.Solves t3917 goal := AffineWireTree.combine t3917 l3917 goal solve3918 solve3923
theorem solve3916 : AffineWireTree.Solves t3916 goal := N3916.conclusion
theorem solve3915 : AffineWireTree.Solves t3915 goal := N3915.conclusion
theorem solve3914 : AffineWireTree.Solves t3914 goal := AffineWireTree.combine t3914 l3914 goal solve3915 solve3916
theorem solve3913 : AffineWireTree.Solves t3913 goal := N3913.conclusion
theorem solve3912 : AffineWireTree.Solves t3912 goal := N3912.conclusion
theorem solve3911 : AffineWireTree.Solves t3911 goal := AffineWireTree.combine t3911 l3911 goal solve3912 solve3913
theorem solve3910 : AffineWireTree.Solves t3910 goal := AffineWireTree.combine t3910 l3910 goal solve3911 solve3914
theorem solve3909 : AffineWireTree.Solves t3909 goal := AffineWireTree.combine t3909 l3909 goal solve3910 solve3917
theorem solve3908 : AffineWireTree.Solves t3908 goal := N3908.conclusion
theorem solve3907 : AffineWireTree.Solves t3907 goal := N3907.conclusion
theorem solve3906 : AffineWireTree.Solves t3906 goal := AffineWireTree.combine t3906 l3906 goal solve3907 solve3908
theorem solve3905 : AffineWireTree.Solves t3905 goal := AffineWireTree.combine t3905 l3905 goal solve3906 solve3909
theorem solve3904 : AffineWireTree.Solves t3904 goal := AffineWireTree.combine t3904 l3904 goal solve3905 solve3926
theorem solve3903 : AffineWireTree.Solves t3903 goal := N3903.conclusion
theorem solve3902 : AffineWireTree.Solves t3902 goal := N3902.conclusion
theorem solve3901 : AffineWireTree.Solves t3901 goal := AffineWireTree.combine t3901 l3901 goal solve3902 solve3903
theorem solve3900 : AffineWireTree.Solves t3900 goal := N3900.conclusion
theorem solve3899 : AffineWireTree.Solves t3899 goal := N3899.conclusion
theorem solve3898 : AffineWireTree.Solves t3898 goal := AffineWireTree.combine t3898 l3898 goal solve3899 solve3900
theorem solve3897 : AffineWireTree.Solves t3897 goal := AffineWireTree.combine t3897 l3897 goal solve3898 solve3901
theorem solve3896 : AffineWireTree.Solves t3896 goal := N3896.conclusion
theorem solve3895 : AffineWireTree.Solves t3895 goal := AffineWireTree.combine t3895 l3895 goal solve3896 solve3897
theorem solve3894 : AffineWireTree.Solves t3894 goal := N3894.conclusion
theorem solve3893 : AffineWireTree.Solves t3893 goal := N3893.conclusion
theorem solve3892 : AffineWireTree.Solves t3892 goal := AffineWireTree.combine t3892 l3892 goal solve3893 solve3894
theorem solve3891 : AffineWireTree.Solves t3891 goal := AffineWireTree.combine t3891 l3891 goal solve3892 solve3895
theorem solve3890 : AffineWireTree.Solves t3890 goal := AffineWireTree.combine t3890 l3890 goal solve3891 solve3904
theorem solve3889 : AffineWireTree.Solves t3889 goal := N3889.conclusion
theorem solve3888 : AffineWireTree.Solves t3888 goal := AffineWireTree.combine t3888 l3888 goal solve3889 solve3890
theorem solve3887 : AffineWireTree.Solves t3887 goal := N3887.conclusion
theorem solve3886 : AffineWireTree.Solves t3886 goal := AffineWireTree.combine t3886 l3886 goal solve3887 solve3888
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
    have v3886 : Valid t3886 x := by
      refine push_valid 38 t3804 ⟨negLinear l3804, true⟩ x v3804 ?_
      change 0 < evalLinear (negLinear l3804) x
      rw [evalLinear_neg, e3804]
      exact neg_pos.mpr (hneg 5294 (by decide))
    exact solve3886 x (fun j => hw.nonneg _) (weights_mass w hw) v3886
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
