import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
def t3941 := AffineClosure.negative t3091 l3091
def l3941 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3942 := AffineClosure.positive t3941 l3941
def l3942 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4004 := AffineClosure.negative t3942 l3942
def l4004 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4005 := AffineClosure.positive t4004 l4004
def l4005 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t4006 := AffineClosure.positive t4005 l4005
def l4006 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4007 := AffineClosure.positive t4006 l4006
def l4007 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t4008 := AffineClosure.positive t4007 l4007
def l4008 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t4009 := AffineClosure.positive t4008 l4008
def l4009 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t4010 := AffineClosure.positive t4009 l4009
def l4010 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t4011 := AffineClosure.positive t4010 l4010
def t4012 := AffineClosure.negative t4010 l4010
def l4012 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t4013 := AffineClosure.positive t4012 l4012
def t4014 := AffineClosure.negative t4012 l4012
def l4014 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t4015 := AffineClosure.positive t4014 l4014
def t4016 := AffineClosure.negative t4014 l4014
def t4017 := AffineClosure.negative t4009 l4009
def l4017 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4018 := AffineClosure.positive t4017 l4017
def t4019 := AffineClosure.negative t4017 l4017
def l4019 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,1]
def t4020 := AffineClosure.positive t4019 l4019
def l4020 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t4021 := AffineClosure.positive t4020 l4020
def t4022 := AffineClosure.negative t4020 l4020
def t4023 := AffineClosure.negative t4019 l4019
def l4023 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4024 := AffineClosure.positive t4023 l4023
def t4025 := AffineClosure.negative t4023 l4023
def t4026 := AffineClosure.negative t4008 l4008
def l4026 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t4027 := AffineClosure.positive t4026 l4026
def t4028 := AffineClosure.negative t4026 l4026
def t4029 := AffineClosure.negative t4007 l4007
def l4029 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t4030 := AffineClosure.positive t4029 l4029
def l4030 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4031 := AffineClosure.positive t4030 l4030
def t4032 := AffineClosure.negative t4030 l4030
def t4033 := AffineClosure.negative t4029 l4029
def l4033 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t4034 := AffineClosure.positive t4033 l4033
def l4034 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4035 := AffineClosure.positive t4034 l4034
def l4035 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t4036 := AffineClosure.positive t4035 l4035
def t4037 := AffineClosure.negative t4035 l4035
def t4038 := AffineClosure.negative t4034 l4034
def t4039 := AffineClosure.negative t4033 l4033
def l4039 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4040 := AffineClosure.positive t4039 l4039
def t4041 := AffineClosure.negative t4039 l4039
def t4042 := AffineClosure.negative t4006 l4006
def l4042 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t4043 := AffineClosure.positive t4042 l4042
def l4043 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4044 := AffineClosure.positive t4043 l4043
def l4044 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t4045 := AffineClosure.positive t4044 l4044
def l4045 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4046 := AffineClosure.positive t4045 l4045
def t4047 := AffineClosure.negative t4045 l4045
def l4047 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4048 := AffineClosure.positive t4047 l4047
def t4049 := AffineClosure.negative t4047 l4047
def l4049 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4050 := AffineClosure.positive t4049 l4049
def t4051 := AffineClosure.negative t4049 l4049
def t4052 := AffineClosure.negative t4044 l4044
def l4052 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4053 := AffineClosure.positive t4052 l4052
def t4054 := AffineClosure.negative t4052 l4052
def l4054 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4055 := AffineClosure.positive t4054 l4054
def l4055 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t4056 := AffineClosure.positive t4055 l4055
def t4057 := AffineClosure.negative t4055 l4055
def l4057 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t4058 := AffineClosure.positive t4057 l4057
def l4058 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t4059 := AffineClosure.positive t4058 l4058
def t4060 := AffineClosure.negative t4058 l4058
def l4060 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t4061 := AffineClosure.positive t4060 l4060
def l4061 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t4062 := AffineClosure.positive t4061 l4061
def t4063 := AffineClosure.negative t4061 l4061
def t4064 := AffineClosure.negative t4060 l4060
def t4065 := AffineClosure.negative t4057 l4057
def t4066 := AffineClosure.negative t4054 l4054
def l4066 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t4067 := AffineClosure.positive t4066 l4066
def l4067 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t4068 := AffineClosure.positive t4067 l4067
def t4069 := AffineClosure.negative t4067 l4067
def l4069 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4070 := AffineClosure.positive t4069 l4069
def t4071 := AffineClosure.negative t4069 l4069
def t4072 := AffineClosure.negative t4066 l4066
def l4072 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t4073 := AffineClosure.positive t4072 l4072
def l4073 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4074 := AffineClosure.positive t4073 l4073
def t4075 := AffineClosure.negative t4073 l4073
def t4076 := AffineClosure.negative t4072 l4072
def t4077 := AffineClosure.negative t4043 l4043
def l4077 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t4078 := AffineClosure.positive t4077 l4077
def t4079 := AffineClosure.negative t4077 l4077
def t4080 := AffineClosure.negative t4042 l4042
def l4080 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t4081 := AffineClosure.positive t4080 l4080
def l4081 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4082 := AffineClosure.positive t4081 l4081
def l4082 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4083 := AffineClosure.positive t4082 l4082
def l4083 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4084 := AffineClosure.positive t4083 l4083
def t4085 := AffineClosure.negative t4083 l4083
def t4086 := AffineClosure.negative t4082 l4082
def t4087 := AffineClosure.negative t4081 l4081
def l4087 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,1,-1,1,1]
def t4088 := AffineClosure.positive t4087 l4087
def l4088 : Linear 13 := ![-1,-1,-1,1,1,-1,1,1,1,-1,1,1,-1]
def t4089 := AffineClosure.positive t4088 l4088
def l4089 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4090 := AffineClosure.positive t4089 l4089
def t4091 := AffineClosure.negative t4089 l4089
def t4092 := AffineClosure.negative t4088 l4088
def l4092 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4093 := AffineClosure.positive t4092 l4092
def t4094 := AffineClosure.negative t4092 l4092
def t4095 := AffineClosure.negative t4087 l4087
def l4095 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t4096 := AffineClosure.positive t4095 l4095
def t4097 := AffineClosure.negative t4095 l4095
def l4097 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t4098 := AffineClosure.positive t4097 l4097
def l4098 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4099 := AffineClosure.positive t4098 l4098
def l4099 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4100 := AffineClosure.positive t4099 l4099
def t4101 := AffineClosure.negative t4099 l4099
def t4102 := AffineClosure.negative t4098 l4098
def t4103 := AffineClosure.negative t4097 l4097
def t4104 := AffineClosure.negative t4080 l4080
def l4104 : Linear 13 := ![1,1,-1,1,1,-1,-1,-1,-1,1,-1,1,1]
def t4105 := AffineClosure.positive t4104 l4104
def l4105 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4106 := AffineClosure.positive t4105 l4105
def l4106 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4107 := AffineClosure.positive t4106 l4106
def t4108 := AffineClosure.negative t4106 l4106
def t4109 := AffineClosure.negative t4105 l4105
def l4109 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4110 := AffineClosure.positive t4109 l4109
def l4110 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t4111 := AffineClosure.positive t4110 l4110
def t4112 := AffineClosure.negative t4110 l4110
def t4113 := AffineClosure.negative t4109 l4109
def t4114 := AffineClosure.negative t4104 l4104
def l4114 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t4115 := AffineClosure.positive t4114 l4114
def l4115 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4116 := AffineClosure.positive t4115 l4115
def t4117 := AffineClosure.negative t4115 l4115
def l4117 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4118 := AffineClosure.positive t4117 l4117
def t4119 := AffineClosure.negative t4117 l4117
def t4120 := AffineClosure.negative t4114 l4114
def l4120 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4121 := AffineClosure.positive t4120 l4120
def l4121 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4122 := AffineClosure.positive t4121 l4121
def l4122 : Linear 13 := ![-1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4123 := AffineClosure.positive t4122 l4122
def t4124 := AffineClosure.negative t4122 l4122
def t4125 := AffineClosure.negative t4121 l4121
def t4126 := AffineClosure.negative t4120 l4120
end W113Vega13.C00

namespace W113Vega13.C00.N4011
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4011
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4011.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x73ba4e816d3bda87bf0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x529524c1820797779ae,0x110101010002,[.raw 2 0x35dddff 8 0x12f020135020104]⟩,⟨2,0x12137aaa8d02f05abc0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xdeac3ddaaabab51c0c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1d33ecaf652d165072c,0x1001010111002,[.raw 2 0x1f7757f 8 0x138020704013202]⟩,⟨2,0x4a957b4db21285be29c,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020138020704]⟩,⟨2,0xbfe112c3b709cdaad6,0x1001010101112,[.raw 2 0x1f77757 8 0x135020104012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4011.length) := [(0x1becc7d649e290dde60,2,39),(0x4c25fb50a82057fe5a,2,42),(0x2778979c5b108d81246,4,39),(0xaab0e0e9f44bd9f592,10,39),(0x76bd22d801541e7ee3a,10,55),(0x220791be6601d471240,13,25),(0x111dbb49ee38c3e1258,13,29),(0x1139e1bad677c1fd0ac4,13,36),(0x499e63a7c2b6a1684e,13,39),(0x6bfb7fa222c562f8a4c,13,44),(0x705115a8a379594c040,13,48),(0x4483389f6d3ed27a4ae,13,54),(0xb43c95948f5cf890394,13,55),(0x324d95ffc0680820864,14,14),(0x427d22acb5260b2162c,14,20),(0x1e4a25f115c777817da,14,44),(0x33f99625c764d8d3cdc,15,36),(0x73b9797be419f810c02,15,56),(0xce84d5ed1f11e06400,16,24),(0x19921a0002caacf21b8,16,25),(0x4e83748a75371a089c,17,45),(0x2036b6855f35d920868,18,47),(0x1d1c738f1f3e6b46258,20,25),(0x96d718a8e3bb31280,20,32),(0xda031acd02f33143bec,20,35),(0x8f4211d0f52255d7c,20,38),(0x7e2aac0b22eaa992498,20,47),(0x4bc3e69b6bf2c7f5a0,21,39),(0x5d5ba4e23ae451593c0,21,43),(0x311dc46f23505dfa73c,21,56),(0x44036f75329429fd0f4,22,52),(0x14d298c2633c6cc8c14,23,47),(0x79359b083c1ccf61ac,24,39),(0xbc9745136c202cc4c8,24,40),(0x84218ad863bfa2f67e,24,41),(0x76ce49ba58f86e3a16,24,42),(0x2c4df343d4059cad54e,24,44),(0x5173a41649e89d65244,24,54),(0x3f2e9fdbbbb7c99a44,25,25),(0x1880f1edb109c115848,25,29),(0x3fa46469a0962c0e21c,25,32),(0x347a2ca1764fdacaba8,25,35),(0x19263df22c62e9bb48,25,48),(0x3bfcef3a6ca1b1ec6e0,26,34),(0x49954f69262fd10c88c,26,35),(0x842ecbc513a950279f6,26,43),(0xacacb8836e82db5e8b4,26,56),(0x204ff5508c4cd8c8764,27,47),(0x30d49a8bf1f0f20c5ca,27,52),(0x1034b6a1ac12796e3b4,27,54),(0xa883bbeea70c8676b4,28,35),(0x37f31615fbbc77aec0,29,29),(0x1480d3bde5038befa98,29,32),(0x639e3acd03df98b6852,29,47),(0x440e7dd51ca82728f0,30,32),(0x424ab924df8301e7b70,30,35),(0xcb57fb3f409ac49512,30,45),(0x1522f92527d17f63977c,32,34),(0xf92501c36ae4662e434,32,36),(0x737fc4669438d77bae,32,39),(0x74e4a24eb223b4e0e,32,42),(0x134116dff37278bdfe6,32,43),(0x56fdf2b3ed11e35b44,32,45),(0xb21435cf262b98bb11a,32,55),(0x8576d3a8f64afb5ec44,33,36),(0x424280dbeb687eab172,33,45),(0xc46a632ec72fe2592,35,42),(0x1c074aa4d0629046c82,36,38),(0xa7c0f8d74ff61fd554,38,44),(0x235c0633c6fe34a368,38,45),(0xa754cee116940051a2,38,54),(0x1e997a9597348a13ebb,38,56),(0x1e4290d083066262982,39,45),(0x3f8ab08d4e9bdf2f72,39,47),(0x1f957e690e81408117,39,52),(0xc3b529a58a1b9c60b5,40,47),(0x92db9b3826969dfc0c,40,52),(0x48ec16ec0c38fc5fd6,40,56),(0x102f8eb0886196f6e06,41,45),(0x1384ec9badf65dc3ecf,42,47),(0xe5677b3fbc48aae2d58,43,43),(0x3f5c3261d79c2fbbb25,48,48),(0x8b208d0413110ea529d,51,51),(0x666c88e454c14a4b14,53,56)]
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
theorem conclusion : AffineWireTree.Solves t4011 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4011

namespace W113Vega13.C00.N4013
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4013
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4013.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1b60d43b55e75a,0x110101010002,[.raw 2 0x35dddff 23 0x12f020a390f35052d0a24021a02190216021402101413]⟩,⟨2,0x1d202aca6d98f4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x26abac0d2dc54,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1ce0d1a6a5c7e,0x100101010012,[.raw 2 0x37dddf7 10 0x1390224040135020a04]⟩,⟨2,0x1355d60696e2a,0x101001010012,[.raw 2 0x377ddf7 10 0x1390201350224020a06]⟩,⟨2,0x171f7df08fa6c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x25c0435803170,0x1001010101112,[.raw 2 0x1f77757 23 0xa390f35052d0a24021a02190216021402101413012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4013.length) := [(0xf2376c91fece,2,39),(0x2d2ca738f63298,2,49),(0x3ec108ed8045e4,2,55),(0x48f2e9b78501ec,4,20),(0xbcb417623d0334,4,34),(0x1fdaafaf053862c,4,36),(0x1316d4f9071820,4,39),(0x51b0139e8ce76e,4,44),(0xd4e27a5835ee6,4,54),(0x22480a960382f7e,4,55),(0x2fc02edbd3d84,6,21),(0x180013c5ef858,6,22),(0x13358397b5a410,10,53),(0x84c55c9f350de,10,55),(0x192b99c972d97a,12,51),(0x21e69caad4ba8,13,22),(0x59169f6ec4400,13,24),(0x68597dd9f9704,13,25),(0x998832e44e28,13,53),(0x207f041cb99514,13,57),(0x5b3b1f3ba1e00,14,14),(0x89e40bf1a164c,14,22),(0xac64e5926a868,14,52),(0x8ff5f00b7bcc4,20,25),(0x465473ddc3000,20,32),(0xab00bab664236,20,45),(0x23752e8c2bca2,20,47),(0x2fe7cd2b29e4,20,52),(0x63c70167c8da,21,38),(0x42be5790e121a,21,44),(0x5bd2b6660e31c,21,45),(0x5e945939d16ca,21,49),(0x90ddbd0996624,21,53),(0x824e996999e2a,21,55),(0x23b9bff42ef18,22,24),(0x8ae868411e0bdc,22,35),(0x3c9a7e9f8c42,22,38),(0xab6566a18451c,22,52),(0x5d168f460e38c,24,25),(0x515ea49de65518,24,34),(0x3d80f47f6dcd60,24,35),(0x10dadac01052da,24,37),(0x147a32f36efdc,24,39),(0x4f86b4752114,24,40),(0x2be9f4fd6a08,24,41),(0x88802811ea3ca,24,44),(0x738ab1626fe8e,24,48),(0xbce3cef9ebcb2,24,53),(0x15fa0890185bc0,24,57),(0x55c656f19e41c,25,26),(0x8a4a1373e4c54,25,32),(0x25caf6ab0c7aa0,25,35),(0x8d2bfc3984ff0,25,43),(0x8892ec6248958,25,48),(0x145bf2f90e2516,25,57),(0x1164d1f8d4d92,29,45),(0x29b54cf22caf92,29,47),(0x2106eca05ecb1c,32,34),(0x60e24a08a687b4,32,36),(0xbc5ce18d65d28,32,49),(0x240838ea12bb24,32,53),(0x277145591c85e,32,55),(0x228f83b8fb6704,32,57),(0x88eb1b5422c96c,34,45),(0xaabc3d0694048a,35,43),(0x4094d0d2e24aa0,35,45),(0xa085ab8d17ba42,35,55),(0x81f4c4d0a3aeb0,36,47),(0xa90d3b75bb97e,39,45),(0xa4787d4a1d5da,39,47),(0x27ebd5a3f83e,44,47),(0x1dbe5ae95fd960,44,52),(0x4fd7ab47f07c,45,49),(0x682c62a9707876,45,53),(0x2845b6f730680f,45,57),(0x2fb64f76756ccc,46,55),(0x153976331e666a,47,47),(0x38ef298850ff8,47,55),(0x2b78a28cf730af,48,51),(0x1aefc3dee0a504,49,57),(0xa3994b47eeacd,55,57),(0xcfc30df4f09b1,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x353a722ff5a8,![0,0,0,0,4,-3,0,-1,1,1,-3,2,-4]),(0xd5dcd725e3148,![1,0,-2,2,-1,-4,1,3,1,2,0,0,3])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t4013 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4013

namespace W113Vega13.C00.N4015
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4015
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4015.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xe7a9be1bb61866,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xbf8891d494e7c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x32ed4ee3832122,0x2101001010011,[.raw 2 0x377ddf5 6 0x13002013902]⟩,⟨2,0x12bf3ec50b2014e,0x110101010002,[.raw 2 0x35dddff 8 0x12f020135020104]⟩,⟨2,0x3f2b94bfc037e4,0x2010110101100,[.raw 2 0x3dd775f 6 0x13902013002]⟩,⟨2,0xf4d9a9fa6a978,0x210110101100,[.raw 2 0x3dd775f 10 0x139012c012b06013002]⟩,⟨2,0x462ecc2eeca5ee,0x1001010101112,[.raw 2 0x1f77757 8 0x135020104012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4015.length) := [(0x1df847c7d65c73c,2,36),(0x136cdff64bf86,2,39),(0x4d6a15029e7fb4e,2,43),(0xc4008dfd812bbc,4,39),(0x6166fa818eb7016,4,54),(0x89b05f34f3e4734,4,55),(0x8c087b187ebdcda,6,53),(0x12ca1a6582b124,13,13),(0xc99984c521b8,13,25),(0x1d4e54e0a958ee,13,49),(0x16e904c9fb52264,13,53),(0x40873a3f579f5e,13,55),(0x15ee83f92b44dc,13,57),(0xf5a48b4c5d60c,14,14),(0x108d06faa0f131c,14,44),(0x2661b5c3ee971e,14,49),(0x2ee2eef88664a8,15,25),(0x4c28007e8ceae0,16,24),(0xb57818fcd4f4a2,16,45),(0x5e0dcf407d7a0,18,24),(0x3b959292f15a18,19,24),(0xea8fdf6745bf98,20,32),(0x52c5e5cbfe161c,20,35),(0x264755da864974,20,58),(0x6935a06b17d798,21,53),(0x140f6dcca9c718,24,24),(0x4d51b9a35a9668,24,25),(0x23c644c5c435c88,24,34),(0x34fe1bb86ac16,24,39),(0x8f73f5a6ab020,24,40),(0x12e5ad3d12f0e8,24,42),(0x117bb2d7355b76,24,43),(0x290f7644d3642dc,24,55),(0x761e14dd879f5c,25,25),(0x6b18960dae2834,25,26),(0xf6e49a21a2adf4,25,32),(0x21a92ad11855c9c,25,35),(0x89d06c3ff09a,25,38),(0x36e7cf4042fa62,25,45),(0x1a2b850fe0126fa,25,48),(0xaca35ac9ff7688,25,49),(0xbda81849eefb02,25,52),(0x173c26ba66b684c,25,54),(0x606243434bf340,26,45),(0x10b03a5021d3a38,29,35),(0x2ac10da9b46ad4,29,43),(0x236583ff9c3b6de,29,47),(0xe5211f60e7506e,29,55),(0x68716aa372076c,29,56),(0x1b2e9d2c6e9f98,32,34),(0x1e714eebe027ccc,32,36),(0x517b5c1c2874,32,39),(0x2d661fa8c8cfb56,32,55),(0x4ee0b3f6770c2,34,45),(0xe86972c30ec56a2,35,43),(0x985bed2686a7ec,35,45),(0x5dcb25727205522,35,50),(0x9456cff23edc7ee,35,53),(0x26f4e51888b48f6,35,55),(0xea6e924a2065c1a,36,47),(0x452ff9ed462d53,39,45),(0x3deed35ac7869d,39,47),(0x1504d867b69910,39,52),(0xe107c006be41a,39,58),(0x267b74a8bc8fc2,42,45),(0x32cdc88f075497,43,45),(0x95a2b1ee14550e,44,44),(0xe670b430270772,44,49),(0xa637ab1eaf503,44,53),(0x658ad4d046af9c,45,48),(0x2eb4613bf92f71e,45,53),(0x703d10f9204bc3,47,55),(0x20baeb9ff22e4ce,48,48),(0x1c8bbd5329ed2ce,48,51),(0x46581fee18d7554,48,55),(0x1fa3156cc9977ad,48,56),(0x13eabf20a3638f9,48,58),(0x32d684ea54055b,49,53),(0x1b92ece4990f956,51,52),(0x2127db15be276b2,52,53),(0x55916bbf0aa7b4,52,54),(0x3baf4c4a41e2c30,52,55),(0x16ce3cf5bba1d8d,52,57),(0x2fb7d7d4fe3a867,53,58)]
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
theorem conclusion : AffineWireTree.Solves t4015 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4015

namespace W113Vega13.C00.N4016
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4016
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4016.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x30081e10e0892a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x13d7e64891e2da,0x110201010001,[.raw 2 0x35fddfd 23 0x12f02053a05350530052d052b0a240219021806140f13]⟩,⟨2,0x3117254df09e06,0x110101010002,[.raw 2 0x35dddff 25 0x12f02053a0a350530052d052b0a24021a0219041602141415]⟩,⟨2,0x11f949a6531ede,0x101021010011,[.raw 2 0x377ddf5 8 0x13a020404013902]⟩,⟨2,0x12b97e5e0738ae,0x1010120101100,[.raw 2 0x1ddf75f 8 0x13902013a020404]⟩,⟨2,0x12c715f8770ec4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xb0c9892bd4c86,0x1001010101112,[.raw 2 0x1f77757 25 0x53a0a350530052d052b0a24021a0219041602141415012f02]⟩,⟨2,0x13291535161ca6,0x1001210101110,[.raw 2 0x1f77757 23 0x53a05350530052d052b0a240219021806140f13012f02]⟩,⟨2,0x38f765d381588,0x210110101100,[.raw 2 0x3dd775f 10 0x139012c012b06013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4016.length) := [(0x3573e09877b1a0,2,16),(0x16258e40c23911c,2,43),(0x85a1b17d2b3c10,2,58),(0x3fabbc4f837560,4,16),(0x190f838430307cc,4,36),(0x85b2104c395be,4,39),(0x1e1eae82a35cdf8,4,58),(0xd446c367c0f314,6,22),(0xfed167b769650,13,14),(0x1f93b113b198c0,13,24),(0x594c48df2651ce,13,45),(0x13562fbc1d619a,13,49),(0x45b2ed7d95642a,13,55),(0x7e54f108f5f1b4,13,58),(0x48ab95b62cebc,14,14),(0x100a07fc1d9ebc,14,22),(0xdcfeb7ee672c8,14,45),(0x1636b4608ed72e,14,49),(0xedd4d3a9cfab8,14,55),(0x26af155f098cc0,16,24),(0x2bc91526dcc99c,17,25),(0x18f16df5f5fb82,17,45),(0x21476fbd51fdc,20,24),(0x5fef0fcd76d3c,21,21),(0xf70ee466bbaa2,21,53),(0x26cddb37f18b8,22,24),(0x526bd89f5be60,22,25),(0x45d42af5c056e,22,38),(0x3d2ab0105ec644,22,52),(0x18e2c494d32ee,23,47),(0xd7f26aea6db94,24,26),(0xe517c50e8a450,24,29),(0x2cdd9b57a2138,24,39),(0x1e653cc364f44,24,40),(0x442660d7a26c76,24,48),(0x39ed4b311fb88e,24,49),(0x2a919824f89508,25,26),(0x1ba975323ffcc,25,28),(0x1664e449953168,25,29),(0x3743761a0db5a,25,38),(0x515f76d4162f0,25,43),(0x1899f86ee9b4c0,25,48),(0x2953e349cf77dc,25,52),(0x51c3d5dd4b19a,25,58),(0x989aa7fd6177f8,26,35),(0x21db5e948d38fe,26,45),(0x38fd3b5cfdd540,26,55),(0x1442761bf2778,27,45),(0x1f7151d112aed6,29,45),(0x396ced10fcf276,29,47),(0x2925f472c81d78,32,34),(0x4514a8cebb035c,32,36),(0x56dcaff513d390,32,43),(0x46184d56532260,32,49),(0x4c0407d5522b32,32,50),(0x2241fcd9081cba,32,53),(0xa14b6f7e475272,32,55),(0x433fcd9a2f57fc,32,58),(0x119f2db7ea5fa8e,35,43),(0x9f1d9d119b7b,38,45),(0xa29be7be5b94d,39,45),(0x17bc6a6d75e4e,39,52),(0x3ad64bf9d6e01,40,47),(0x68df0728f8021,42,45),(0x16a3b543a0039,42,47),(0x3f28debd10fff,43,45),(0x367d3181b80e0,45,56),(0x3cbe00973f39e0,46,55),(0x3dcaa1ab6bc664,46,57),(0x202c90355bdd41,47,47),(0x6bf8947dca6a9,47,49),(0x6c133c385c4934,48,48),(0xea0eab975a447f,48,51),(0x3449deddeeb7fb,48,55),(0x3f91f4ab1f3c10,49,52),(0x8e21354886f457,51,52),(0x28567116660309,52,53),(0x5bed764ed35028,52,57),(0xe7e68da6bf5dd,53,53),(0x1ad59b5c8195f1,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t4016 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4016

namespace W113Vega13.C00.N4018
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4018
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4018.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1fa5fe7be9a789d29920,0x110101021000,[.raw 2 0x35ddf7f 30 0x138024b37053528342d322830462f232b012a0a22261a20192018019119]⟩,⟨2,0x447cbc6c7237cd4efafa,0x210101011000,[.raw 2 0x3dddd7f 16 0x13802013701350130012c012b02240c]⟩,⟨2,0x7143858f2f75dd11caf0,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201370134013106]⟩,⟨2,0x5da6ab72faab7fa0c7cc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x26a1c159484bad8637b4,0x1201001010011,[.raw 2 0x1f7ddf5 16 0x13002013801370135012c012b02240c]⟩,⟨2,0xe1011b6dfdcc83c9d24,0x2101001010011,[.raw 2 0x377ddf5 12 0x13002013801370135022408]⟩,⟨2,0x3a3c1d51eaaa9612dad4,0x2010110101100,[.raw 2 0x3dd775f 12 0x13801370135022408013002]⟩,⟨2,0x278992328d0c989854c,0x2100101011001,[.raw 2 0x37ddd7d 12 0x13801350130022408013702]⟩,⟨2,0x101b8ce356476bafb60e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3d47d0986f9b52b08b8c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0xb6a2b00c2512f528db4,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xc351ab397face199f90,0x210110101100,[.raw 2 0x3dd775f 16 0x13801370135012c012b02240c013002]⟩,⟨2,0xe1cccfea2c270a5f52a,0x120010001111,[.raw 2 0x37f7f55 10 0x1340201370131012f06]⟩,⟨2,0xeb1675d3eeb85050ec2,0x1001010101112,[.raw 2 0x1f77757 8 0x135020104012f02]⟩,⟨2,0x1f96fcf1171a38df56d4,0x1001010121110,[.raw 2 0x1f77757 23 0x538053705360530052d0a23041a021904180f13012f02]⟩,⟨2,0x7b1d34c96bb03c9b11a,0x1021010101110,[.raw 2 0x1f77757 10 0x1370134013106012f02]⟩,⟨2,0x291fd8e9e8e03ff7a62,0x210111000011,[.raw 2 0x3dd5ff5 16 0x12c0224040138013701350130012b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4018.length) := [(0x4104259399c77433f076,13,53),(0x6b36beeb586705e7bf6,13,56),(0x6ba68f9e081067d49440,14,48),(0xb6aff4468cbbbc8fcb6c,15,36),(0x300d67f64ce2beb1b2c6,15,53),(0x298dff77b2c4e873904,17,25),(0x2bb8b483eaa57b7650c0,17,43),(0x50a1b2e955a18681d7f4,17,48),(0x88d5d3ed0e8d4fa0f3ec,19,43),(0xe399bf8069cd9b7745e4,22,36),(0x23f8f0bf59fca7b3eb68,22,44),(0x10a69104749d72d1d0726,22,53),(0xac958d39c9e0a7b343bc,22,54),(0x4561415ffd034800f88,23,25),(0x2830c3d905b701f2ba1c,23,52),(0x610020298aa63152f154,23,55),(0x12ba1ce74c10325be384,24,24),(0xa880f31399b8d1e1b28,24,25),(0x138f8ba16b1d05d5b08,24,29),(0x59d7d50302e349ed38,24,38),(0xee06c954f4039ffb882,24,39),(0x5fb1a7624920a1eafa4,24,41),(0x68f442b15295d216f5b0,25,25),(0x782082817cd26e1ad2a4,25,27),(0x114e2b95ec4e15dc742e,25,38),(0x717701d44408e80afc4,25,42),(0xe909151948480e86d2f0,25,43),(0x276836279e276d2093cac,26,36),(0x3d8ee3027e542de4bd8,26,39),(0xc67f3af2ce34c675cbae,26,43),(0xa8e303203056e4a7cfb8,26,44),(0xd59e33fbc17cb97cca7c,26,48),(0xd0d2e32676881f3c7df2,26,53),(0x38ba3aa26754581a37ac,27,43),(0x2e449d51349d28c36d14,27,44),(0x349df63c8995ccfd2c1c,27,56),(0x2b665d182c8cc1ceac80,29,37),(0x98f7d2ca6e3877602e2,29,38),(0x223935c998fa29445b8,29,42),(0x3e7077664f9a1eb782ae,29,47),(0xe630f7002b76005cfe8,29,54),(0x2f200b1faa0e3c410ff0,29,56),(0x54131f21d0e5ef7b6ed6,30,43),(0x21bebb3347c5de680c4e,31,44),(0x835c1e8eb13881d6c3fe,31,52),(0xa43789605989faf4e752,31,55),(0x17e90c88b5325ac784dc4,32,36),(0x11b841f9ab9a09d2d5350,32,43),(0x1598355e9cfd792fc86f2,32,53),(0x1de38748162dbfd716d7c,33,36),(0x1a0e88e45c9067600dda,33,43),(0x1070415be239a2ce386a8,33,44),(0x27ee050fa08c4253054a,36,38),(0x736687733cab6bf8c8c,36,41),(0x214fd93a7d338dd0d85c,38,45),(0x2e55287420851e8b8c95,38,53),(0x2c15f0b9bb6ed5aad1c9,38,56),(0x641d3471eef83dc2974,39,45),(0x97ce4cb497a717b5f50,39,46),(0x1f54b56570825226e4ee,39,50),(0x8c30c483aeb2efca89,39,52),(0x2071586da2badfcd569c,39,55),(0x100afb2ff14314b95cb,40,52),(0x10c6163af41c755b56a,40,56),(0x20174d1650d67d76743,41,47),(0x567b4d70777419d77d7,41,50),(0x183839b4cf7ef1618afe,41,53),(0x2106dbdb7c358b1e5a20,41,56),(0x46c174e17855cbc6343,42,43),(0x15917cdec50093a53182,42,45),(0xff8af45e9b4ae519f79,42,55),(0x20edb38fd56dc38eb8b,42,56),(0x119a331c39cbb26199642,48,48),(0x150636818259c3b54d607,48,51),(0x5ced429f4147644a1a14,53,55)]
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
theorem conclusion : AffineWireTree.Solves t4018 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4018

namespace W113Vega13.C00.N4021
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4021.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xce41f2a6fb4e212,0x100100111200,[.raw 2 0x37df57f 27 0x12b020a3a0a3905350531052d052c0220021d02190218020e1417]⟩,⟨2,0x15876c7456bf04f6,0x120101010001,[.raw 2 0x37dddfd 8 0x12f020137020304]⟩,⟨2,0x4c49cb5e992d9a2,0x110101010002,[.raw 2 0x35dddff 8 0x12f020135020104]⟩,⟨2,0xe4fb2755a27df16,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xf4c65b78ff547b2,0x110101001210,[.raw 2 0x35ddf77 21 0x12d020a3a05350a2f0a2b0a2304190418020e0f11]⟩,⟨2,0xb024e82207ac166,0x110012000111,[.raw 2 0x35f7fd5 10 0x139012c012b06013102]⟩,⟨2,0x8bb8ed1f1074930,0x110210001110,[.raw 2 0x35f7f57 10 0x1360201380131012f06]⟩,⟨2,0x2ba8c976ce0112c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x296621a5dc39d8e,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x5feef3d1daf624,0x1011011200011,[.raw 2 0x1d75ff5 12 0x1390131012c022208012b02]⟩,⟨2,0x58ca44f459cddbc,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c02013a0131012b06]⟩,⟨2,0x4edb5665d201858,0x1021010100110,[.raw 2 0x1f777d7 10 0x1370201340131012f06]⟩,⟨2,0x2293a0237a5d980,0x1001210101110,[.raw 2 0x1f77757 10 0x1380136013106012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4021.length) := [(0xa94672e000c9b68,3,39),(0x553ec2ec1324e1a,3,40),(0xf475008e8745cae2,10,53),(0x16b8b20d26c984,13,29),(0x83218c66e72232e0,13,36),(0x23d7526cd4f4004a,13,44),(0x8c1eddf26eb2e64,14,52),(0xdb6aa5971fdc08,15,34),(0x8b6a2583eea587e,15,48),(0xbee60deeef45c5e,15,52),(0x1421c2736ed564d2,16,43),(0x5087bd22ae6dbe4,17,48),(0x3c290648aedbf3f0,19,35),(0x193665825f6c030e,20,48),(0x1f907a063283dc10,22,35),(0x38adfa5093c2e88,22,43),(0x6397287e7923288,22,47),(0xab8090bf65490a5c,24,34),(0x17f77e0538dfcc88,24,36),(0x1f051745987a71c8,24,44),(0x157d876883864baa,24,48),(0x3494011e20108ce2,24,54),(0x6f4ed1c04227a64,25,34),(0x187a949ea108af90,25,45),(0x427d4d2f91fcf620,25,54),(0x6c419961cf6387ec,29,35),(0x112d6c3ea9d5dc,29,38),(0xcefea83d4d213c6,29,44),(0x364fba767fb40eac,29,47),(0x11f321f1d51eb7e6,29,48),(0x31efa29f43f7fd72,29,54),(0x4f264a424646e72,31,54),(0x730e05501538194,32,34),(0x8c3c6fe574e08bec,32,36),(0x6ccb79ab438b556,32,43),(0x22b131da80405366,32,44),(0x1ddd2f82ec396f5e,33,47),(0x9d6ad4f54a46c39c,34,35),(0x3eef3cad2dce050,34,38),(0x770f0578b788b1be,34,57),(0x8c64cdbcdc636fe8,35,35),(0x61244b92a0dc5812,35,50),(0x1f475b6783fb09a8,36,46),(0xbf800c22d65cb72e,36,55),(0xcac8a40b0d28dd86,36,58),(0x3fbc2f75e6ad9dc8,37,45),(0xbc98493fc49766f,37,49),(0x60afa2ee9041c8,38,48),(0x9c5068d154e7ec,38,52),(0xb29c7a3d7998bf4,39,45),(0x49919359a3ebef,39,49),(0xcd71c0a05bf008b,39,58),(0x3880591790d76e,40,47),(0x2d73129afa439a6,40,49),(0xa0875addf260e48,43,43),(0x89ea348286d7201f,43,45),(0x1790840fe1f538cd,43,46),(0x360cd442d6194274,43,49),(0x225e345eee7ea2c3,44,49),(0x52053c8746c585a3,44,55),(0x57e1f46f0d6ab72e,44,58),(0x282f76eba982f498,45,57),(0x3748f7a37cb33066,46,48),(0x766f0eedce67fdad,47,49),(0x2d05376ed4cdba93,47,51),(0xca64cbbba0e218d,47,52),(0x8d82f966349b0042,47,54),(0x6c0180d1d0878f2b,48,48),(0x360cd442d6194274,48,58),(0x20aa3403779e2ce8,49,53),(0x1854faa6747b1e2,51,52),(0x43196ed4c76b636,51,53),(0xafe03207be7445e5,52,52),(0x3b0970df3329e1a,52,57),(0xb90a9333241cc56,53,55),(0x4af23f756950bf3a,53,58),(0x4a66942082d499e,54,54),(0x2388f01314cb27c6,54,58)]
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
theorem conclusion : AffineWireTree.Solves t4021 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4021

namespace W113Vega13.C00.N4022
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4022
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4022.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4d32c2e3b94698204fe,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201380136013106]⟩,⟨2,0x4331731562e39e897d8,0x120101010001,[.raw 2 0x37dddfd 8 0x12f020137020304]⟩,⟨2,0x3a13736f0e7f223028e,0x110101010002,[.raw 2 0x35dddff 8 0x12f020135020104]⟩,⟨2,0x1776f398c1732ce98c4,0x110101011002,[.raw 2 0x35ddd7f 10 0x1340131012f06013802]⟩,⟨2,0x1bc50384aa63665343a,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201390131012c022208]⟩,⟨2,0x76b91901b477c92464a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2e8ec6961e471c37c80,0x100100111200,[.raw 2 0x37df57f 8 0x12b020139020904]⟩,⟨2,0x16c65b26d856f21d2a6,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x28dcdaef67d49088710,0x110012000111,[.raw 2 0x35f7fd5 10 0x139012c012b06013102]⟩,⟨2,0x9cf00e3609f4713c96,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xe2b1a3db688d1ddb7a,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x13002013a013701360135012f0a]⟩,⟨2,0x39f30a934aa715714d6,0x210110101100,[.raw 2 0x3dd775f 14 0x13a013701360135012f0a013002]⟩,⟨2,0x2f0bd92a8970a183ca,0x1001010101112,[.raw 2 0x1f77757 8 0x135020104012f02]⟩,⟨2,0x4161ba8775cd4954012,0x1001210101110,[.raw 2 0x1f77757 10 0x1380136013106012f02]⟩,⟨2,0x1de9ce084ee1e6079be,0x1021010100110,[.raw 2 0x1f777d7 10 0x1370201340131012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4022.length) := [(0x20a93c8d14492e3171c,13,29),(0x13c8e69b25e8f799c,13,31),(0xb8978ef248818f5abb0,13,36),(0x23ece69ed37b33afe34,13,45),(0x46631586b38a00aad4c,13,49),(0x13fe5769bc43cfc89518,13,53),(0x136e98ae7a5ebfab593a,13,54),(0x88738b70f2a3fb9fd00,14,45),(0x2fa2f7e9b0e56757754,15,36),(0x361c310f18493a7a980,15,53),(0x2ee183939ff71bc4ad4,15,58),(0x831256fb44557240ee0,16,24),(0xc6f8ec4385981b104e0,16,45),(0xacfe3a6b1e0cc978c4,18,24),(0x50704e817593aa8969a,18,57),(0x6c324ec7975ef1fa3c4,19,24),(0x714161559fc1de8621e,20,48),(0x656d9cdc5efc955fa4,20,55),(0xa0812b1adc381f98602,22,53),(0x7b9373958679e39abb8,24,25),(0xfa16150c04ce17b4a8,24,39),(0x6119b20064ab38d5e,24,40),(0xc01397b2757a7aefb86,24,44),(0x2d32e6801a1d44be568,24,53),(0x8f3f4db9944943dc018,24,54),(0x74770fb7f3f32994390,24,58),(0x4d5976184c449892bf4,25,25),(0x1dabbad4de87fd02c80,25,31),(0x2f06073fb83965a8db8,25,44),(0x2c0c48fc00125705726,25,52),(0x1fb08211826e8e99bfa,25,54),(0x5af60aee59291090358,26,36),(0xb402f0a63f8412c6eca,26,54),(0xde104af515053d3882,26,56),(0x1221b9ebee581b0a96c4,26,58),(0x2c3f69bab57b370fa9e,27,58),(0xa170364d110acafae8,29,29),(0x1244e62e2ee0fd4110e,29,39),(0x15cfd84194deabee9c6a,29,47),(0xe3f16314532c8183b0,29,48),(0xe7d975f87c53916b012,29,58),(0x440313ca2dc83e33b40,31,35),(0x134f450fa64a2630eff8,31,52),(0x68c3a5329e2e238f266,31,55),(0x8321533dcb9ee5f0200,31,57),(0x44bedfcfb65b3710c59c,32,36),(0xa153e4a793343571d9e,32,44),(0x1b389aca23716e8ff352,32,53),(0xad28eeafcec4e60151a,32,56),(0x1d0fa29ad8778e8a25da,32,58),(0x40a5fbaac7069ff8cc4,33,48),(0x1d98420aa704d62deae,33,58),(0x1381adf474d9b8de1f0,35,42),(0xea548e456072f9bac54,35,53),(0x2d8872cb4518044c6d,38,52),(0x43bcebb5b4d034e7b2,38,53),(0x57e8915f9e297e1cbc,38,58),(0x1fd073c78abeda75f95,39,45),(0x4b9be3ff0c23520e5,39,46),(0x11be487795f107136fa,39,49),(0xfb6708290752b53ea,39,52),(0x177aff8ba6ed725fc6b,39,55),(0xcb559fc387a0b89032,39,57),(0x18c0f5321cad1500a6b,40,49),(0x1751490b4a393c91655,40,52),(0x8607f69fd71c47ef47,40,57),(0x66f82763732c9c7104,41,45),(0xd595af267a98de4c30,42,52),(0x874b1de554250e4b39,42,57),(0x350785843b7003899f0,43,43),(0x6f17995052d79a8ed3e,45,55),(0x1e6ffb06bf6c125fbef,46,48),(0xea13f3b18fc74fee6ed,46,58),(0x2fa7a3d8d5ce8dad7197,48,48),(0x1978f598673a8f9ac05d,48,51),(0xd91af29bb4d6e13cee3,53,55),(0x1eefe02fb0f61310f9d1,55,56)]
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
theorem conclusion : AffineWireTree.Solves t4022 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4022

namespace W113Vega13.C00.N4024
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4024
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4024.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x15dc7ee4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x66ea233,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201370134013106]⟩,⟨2,0x9c6a1eb,0x110101010002,[.raw 2 0x35dddff 25 0x12f020539053805360f3505300a2d0a24021a041904161915]⟩,⟨2,0x7181c8,0x110101011002,[.raw 2 0x35ddd7f 10 0x1340131012f06013802]⟩,⟨2,0x5666aad,0x110101011200,[.raw 2 0x35ddd7f 6 0x13a02013802]⟩,⟨2,0x1623670,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x767ea22,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x519e470,0x110210001110,[.raw 2 0x35f7f57 10 0x1360201380131012f06]⟩,⟨2,0x1cd1587,0x110010001112,[.raw 2 0x35f7f57 10 0x1340201380131012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4024.length) := [(0xbd321,0,0),(0x17a8e6,0,1),(0x179fd4,0,2),(0x179ded,0,3),(0x17a766,0,4),(0x17a512,0,5),(0x17a332,0,6),(0x17a52d,0,7),(0x17a31f,0,8),(0x17a1c6,0,9),(0x179faf,0,10),(0x17a4e1,0,11),(0x17a1b5,0,12),(0xbce4e,1,1),(0x17a676,1,2),(0x17a729,1,3),(0x17a3f0,1,4),(0x17a5cc,1,5),(0x179fbe,1,6),(0x17a5b3,1,7),(0x17a433,1,8),(0x179e32,1,9),(0x17a561,1,10),(0x17a159,1,11),(0x17a64d,1,12),(0xce845a4,1,48),(0xbd19c,2,2),(0x17a38f,2,3),(0x17a26a,2,4),(0x17a360,2,5),(0x17a602,2,6),(0x17a2f1,2,7),(0x17a481,2,8),(0x17a68c,2,9),(0x17a441,2,10),(0x17a473,2,11),(0x17a109,2,12),(0xbd1c7,3,3),(0x17a2b5,3,4),(0x17a55b,3,5),(0x17a6b9,3,6),(0x17a100,3,7),(0x17a3b8,3,8),(0x17a7cd,3,9),(0x17a252,3,10),(0x17a43e,3,11),(0x17a2ec,3,12),(0x8f439e6,3,24),(0x3b368486,3,47),(0xbd2a5,4,4),(0x17a4ab,4,5),(0x17a224,4,6),(0x17a63d,4,7),(0x17a427,4,8),(0x17a081,4,9),(0x17a29d,4,10),(0x17a291,4,11),(0x17a4cd,4,12),(0xe571df93,4,36),(0x370d7cea,4,48),(0xbcdaf,5,5),(0x17a75b,5,6),(0x17a31f,5,7),(0x17a216,5,8),(0x17a99c,5,9),(0x17a278,5,10),(0x17a43e,5,11),(0x17ac39,5,12),(0xbd045,6,6),(0x17a65f,6,7),(0x17a728,6,8),(0x179f78,6,9),(0x17a4f5,6,10),(0x17a0ad,6,11),(0x17a3af,6,12),(0xbcf66,7,7),(0x179e01,7,8),(0x17a7a4,7,9),(0x17a142,7,10),(0x17a6ca,7,11),(0x17a66a,7,12),(0xbcf5c,8,8),(0x17a905,8,9),(0x17a3e1,8,10),(0x17a751,8,11),(0x17a4d1,8,12),(0xbceee,9,9),(0x17a6fd,9,10),(0x179ee1,9,11),(0x17a0f4,9,12),(0xbd26c,10,10),(0x17a692,10,11),(0x17a0f0,10,12),(0x9648b8b,10,48),(0xbd1d5,11,11),(0x17a032,11,12),(0xbcdf1,12,12),(0x88a8e2,13,48),(0x9ec107f,14,45),(0x3c43f1c,14,49),(0xb4510e,22,39),(0x5cec8b0,22,43),(0x8206377,22,47),(0x572af839,24,35),(0x19ac6ea6,24,36),(0x4807b22,24,47),(0xe0666ed,24,49),(0xebe39,24,57),(0x1f0641,25,40),(0x4183eba,25,48),(0x27fbabef,25,49),(0x13e43172,25,52),(0x186d371a,25,54),(0x1ce8217d,26,35),(0x1225322,26,39),(0x1975fb89,26,47),(0x2b4cd68c,26,52),(0x17eda6f3,26,57),(0x221441c9,29,35),(0x210258b0,29,36),(0xad76ff,29,39),(0xd51bebe,29,47),(0x8d51180,29,48),(0x3eb2119e,32,36),(0xb8da0a5,33,36),(0x9fbf0a4,33,52),(0x52fe0863,35,45),(0x1ed522d6,35,49),(0x4675402e,36,43),(0x3ae3c1dc,36,46),(0x1bc3c258,36,47),(0x35975542,36,52),(0x14df4c54,36,54),(0xa0e8680f,36,55),(0xa1d4b607,36,58),(0x2b03808,38,45),(0x3bcc196,38,49),(0x320ca27,39,45),(0x44e7c4d,39,46),(0x244e61,39,55),(0x1a89e3b5,43,45),(0x651e6a6c,43,49),(0x329a86c0,44,46),(0x22c1fe5c,44,55),(0x7dbe4f50,44,58),(0x22cbeb37,45,47),(0x10fae295,45,51),(0x18965abe,45,53),(0x190a5817,45,54),(0x45deb663,45,55),(0x787cc6c,46,47),(0x49971332,46,57),(0x1c48df18,47,48),(0x41c71b2d,47,49),(0x10efbdd,48,52),(0x18b476d1,48,54),(0x65535e1,48,55),(0x112f8397,49,58),(0x6f5cf3e1,53,55),(0x2071bf8f,53,58),(0x186242fe,55,57),(0x2c704032,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2b71e3,![4,2,-1,5,2,-40,3,13,8,17,0,1,21]),(0x82e45,![7,-4,20,-2,3,26,-15,-40,-15,-15,-22,23,4]),(0xfd647,![40,-22,4,24,3,-9,1,3,-16,-16,18,-1,-13]),(0xe6473,![7,1,1,4,-7,-27,5,3,4,4,9,-1,40]),(0x122503,![40,-15,17,26,12,7,1,-30,-26,-26,-7,13,6]),(0x3bf96,![34,28,-39,-27,34,12,5,27,-11,-11,-40,-17,18]),(0x38c774e,![2,1,-2,3,0,-4,1,3,1,1,1,-1,2]),(0x1187b6d,![2,-4,3,2,0,-1,-1,-3,-2,0,1,2,3]),(0x37ca9,![19,-40,31,21,-1,-7,-8,-34,-22,0,10,15,31]),(0x83de7,![3,-31,12,17,-12,19,-30,30,33,-40,15,-23,-7]),(0x6db50,![40,-1,-8,-28,13,-24,-15,4,-6,-24,12,30,-26])]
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
theorem conclusion : AffineWireTree.Solves t4024 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4024

namespace W113Vega13.C00.N4025
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4025
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4025.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2f24dbac5c502f05c,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02013a020a020606]⟩,⟨2,0x186a70628d0cc89e04,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xf4a4f810ed1e9c78,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b020604013a020a04]⟩,⟨2,0x23e6a6265e9288be0,0x110201000011,[.raw 2 0x35fdff5 26 0x13a012f012d06012a01290128012701261421141a461801af11]⟩,⟨2,0x6e87b318aad558fec,0x210101010001,[.raw 2 0x3ddddfd 27 0x12f027d3a01c83401c8307d2b0d270226019623141a3c1802c513]⟩,⟨2,0x6477eb311eefdfa64,0x110201010001,[.raw 2 0x35fddfd 21 0x12f02373a372d01270a1f0a1a20180a140a136911]⟩,⟨2,0x271cdad3f6af4ca8e,0x110101010002,[.raw 2 0x35dddff 24 0x12f02373a19383735372d01270a1f2a1a0a160a1201b913]⟩,⟨2,0x824d4bfae065c5524,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013a020404]⟩,⟨2,0x62aa13d26acc5a382,0x110201001110,[.raw 2 0x35fdf57 22 0x12d025a3a412f322e012a02290a192e180a17018c11]⟩,⟨2,0x2803f7626e592cb08,0x1001210110001,[.raw 2 0x1f775fd 22 0x5a3a412f322e012a02290a192e180a17018c11012d02]⟩,⟨2,0x6f46903af3f49a2e0,0x1001010110021,[.raw 2 0x1f775fd 8 0x13a020404012d02]⟩,⟨2,0x45efef3919fc2334c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x29136fe6e5fd6400c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x2f1d9335e4edce616,0x110210000111,[.raw 2 0x35f7fd5 10 0x1380136012f06013102]⟩,⟨2,0x18ae1b0136545d12,0x1001010101112,[.raw 2 0x1f77757 24 0x373a19383735372d01270a1f2a1a0a160a1201b913012f02]⟩,⟨2,0x44650d890696dd63a,0x1001210101110,[.raw 2 0x1f77757 21 0x373a372d01270a1f0a1a20180a140a136911012f02]⟩,⟨2,0xf335081aa5cf27c2,0x100101211001,[.raw 2 0x37ddd7d 16 0x13a01340131012f012b02060c013702]⟩,⟨2,0xa02d099a9a63ac48,0x120010001111,[.raw 2 0x37f7f55 10 0x1340201370131012f06]⟩,⟨2,0x36242bc3a992eade6,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13a02012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4025.length) := [(0xba4a388c8c0797bc8,13,23),(0x1aa480ece929ee478,13,31),(0x11309d4fa919f4a9e8,13,48),(0xf930d0a86a5658bce,13,54),(0x117699f303d6c340e4,13,58),(0x37a65c04dc15094a4,14,14),(0x2ea16c0083dfcf978,14,24),(0x5248ffeedb670c860,14,29),(0x590a2cd49354dbaa,14,40),(0xa443024716698754,14,48),(0xcdb67fd524819f4f0,14,51),(0x91ebc997b8d1d9e40,14,53),(0x19b133dc6e67ee9232,14,54),(0xda9020da14a97eb7a,14,58),(0x16d610e6ea9647f1c,15,24),(0x9b805277d84fae494,15,26),(0x14828eeea01c4533c,16,24),(0x66d6b824db5be9524,16,48),(0x39fd3e3c420b8242a,18,52),(0x356f45e49c08c4446,19,48),(0x35db7fc96cbb0f1e0,20,35),(0x737e8e9e52081ead6,20,52),(0x8caf5ff6422b36826,21,58),(0xf5a0912c4e095c6e,22,38),(0x5561a8844d92ef8,22,40),(0xc7993ae8add85f536,22,53),(0x10e21388f9692671e4,23,47),(0x10ebd48376374249b8,24,35),(0x548db2be61367abc8,24,39),(0x18b53dba3004fc54c,24,40),(0x4c246bd8f7866018,24,42),(0x14275084176137f7c0,24,43),(0xa2e35660a81a4a56,24,48),(0x6c5d8f95dabe60ddc,24,57),(0x3524589888ecb92764,24,58),(0x9e71ce6a71290aa8,25,38),(0x1847b91b6f925bd822,25,55),(0x38fbb0dfda2de2758,25,57),(0x171682436fa36f8ab4,25,58),(0xdeddfcb7833315cc,26,43),(0x14bc51d4bc2995141a,26,57),(0xcb4e493ab79dc00d8,26,58),(0x3ad73ab848e7d0ea,27,47),(0x12106879223305083a,28,47),(0x83b6c032a913b0ce,29,48),(0xfd73a15e776d158,30,32),(0x6573f596929b72c5c,30,55),(0xe6f7cd50838694000,32,32),(0x2655c7223cab89ac90,32,36),(0x280b478373ffae012a,32,43),(0x132ae3911e55c4d648,32,57),(0x5c53faeaccd5e742fc,32,58),(0x6a01edee389e30c40,33,54),(0x635a48ed88534471c,38,47),(0x62c93095627522276,38,49),(0x15371ab364093acd7,38,53),(0x917cdbe266ef27b6e,39,45),(0x6057d56536c99a89c,39,47),(0x2899696ab94d1e6f8,39,48),(0x41af6bb53269f182b,39,52),(0x4cbb6103fa4815a59,39,55),(0x1e90cf74dd8c0bd8f,40,45),(0x1e5484e8196163f4c,40,52),(0x8f091cd18034e26e,42,45),(0x2dbc1f41a235d01eda,46,51),(0x258549cfccca36ebcd,48,48),(0xec843e5439fab3ad7,48,57)]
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
theorem conclusion : AffineWireTree.Solves t4025 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4025

namespace W113Vega13.C00.N4027
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4027
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4027.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xc4678630ff7c0c6ac,0x110101010002,[.raw 2 0x35dddff 23 0x12f020a370f35052d0a24021a02190216021402101413]⟩,⟨2,0xad2b23a83e6bb2126,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa018b0a954bec14,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x883ee6c34de835dc0,0x110102001110,[.raw 2 0x35dff57 8 0x12d020136020704]⟩,⟨2,0x1366511e6ab3bac8c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x718aea3f0f0931c98,0x101001010012,[.raw 2 0x377ddf7 10 0x1370201350224020a06]⟩,⟨2,0x372f7e1b47d2d0f6,0x100101010012,[.raw 2 0x37dddf7 10 0x1370224040135020a04]⟩,⟨2,0x20971fb665f9fa28e,0x1001011210001,[.raw 2 0x1f75dfd 10 0x136020704012d022204]⟩,⟨2,0x9ddb14ee478c006e,0x110100201110,[.raw 2 0x35dff57 10 0x12d0222040136020704]⟩,⟨2,0x7fe38e4207fb75f8,0x1001010101112,[.raw 2 0x1f77757 23 0xa370f35052d0a24021a02190216021402101413012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4027.length) := [(0x19bd9d6b4675d78fc,4,39),(0xa5e1ba0a44880e1fa,10,39),(0x13b1ccb096c432c06,10,40),(0x6265bd8413bb97b2a,10,53),(0x5c99aadec7a8be9c,13,14),(0x40bb1db2a17c24b0,13,36),(0x362bfeafcab2afec,13,39),(0xd598c1dbc8f5089e,13,40),(0x39be5d2b1f7b6bc0e,13,44),(0x57e3bf38219a45aee,13,47),(0x150259114e243ab422,13,53),(0xd7a3be88630368,14,14),(0x5027101b4332cdf10,14,20),(0x423c7dd4bda30488,14,29),(0x1098a20e456ee7b0,14,31),(0xe864bf1cf835b807c,14,36),(0xed2abaaf79662e344,14,45),(0x65e8a8d1362a0518a,14,48),(0x21b195c54f78884,14,49),(0x198775a29be3c2fc44,15,36),(0x1d62a67bbe086596a,15,53),(0x473833951547e0c0,15,54),(0xdd47e3fd376a96b60,15,55),(0x5e6b046014cdd5fb0,16,35),(0x73be1c5ff37af7cee,16,43),(0x13cc18f63b213918e0,17,45),(0x171d999007f9ee930,18,24),(0xc4216bd551f44afb6,18,52),(0xb4e22ef46135cb89e,19,54),(0x1a741db7067691b10,20,24),(0x118b891538a45f62,20,38),(0xa3ab61251a20607a6,20,52),(0xe6117c6658c06cea,20,53),(0xcc6ef0694312e9594,20,54),(0x29cd828e7a9e0f70,21,29),(0x6350cf7efb50b0e52,21,44),(0x7331f766a3d9846cc,21,53),(0x238acc48ff05b2800,22,24),(0x49f60337acb4fa4de,22,52),(0x7da233a6d00fc4ea8,22,53),(0xb81828caf7ab7b0a4,23,47),(0x807be8a5ca49d65b2,23,54),(0x39eeb43595a146368,24,29),(0x1848b9830457fad3c,24,39),(0x22118039556968d2a,24,40),(0x598019213310fe92,24,42),(0x5b24b6756df8ab218,24,53),(0x12155694b6953176a4,25,34),(0xd032ed1fc403387c,25,39),(0x1bbea704379b0a3a36,25,55),(0xa7c49347a6df16aa8,26,43),(0x1886eb0c654800926,27,45),(0x1086b30a3ded6fb826,28,45),(0x32b086eb1c5f3d452,28,52),(0x142c84565537bdfb76,29,47),(0x80d94bd1553d9eaf2,31,47),(0x735f4dec54e8df238,31,52),(0x144470f978d1fcf6e,31,55),(0x3c1e57d79be5d5fed4,32,34),(0x1ecb9fff021c9741d4,32,36),(0x1a5ea785effa095a2,32,43),(0x2b9cd46c6f83cf17e,32,45),(0xd93c51cd9f53020da,32,49),(0x21f9ee35e6e1b3512a,32,53),(0xdb993702c6589bde8,33,47),(0x522489031a2bef98c,33,52),(0x237ce3c09367893a2,33,54),(0x7484bba8e0b009ecc,36,38),(0x43243d36880aa84f4,36,41),(0x6b0072e7acb62967,38,45),(0x30fdf2f79b8ce480e,38,55),(0x226a2d461df73feb1,39,45),(0x21ab7090edd5f684c,39,47),(0x1c15297d10723ed8c,39,52),(0x10e19831e323c9d5c,40,47),(0x8d204c70191d50af,40,52),(0x14aacabf0c1abfaf8,40,54),(0x665c2da9824caeca,41,47),(0x7a5d6b52f26f5008,41,54),(0x1381b216e348591c60,48,51),(0x124eeb3e157292c4eb,51,51)]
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
theorem conclusion : AffineWireTree.Solves t4027 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4027

namespace W113Vega13.C00.N4028
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4028
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4028.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x5da367cad12d364c,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x130020137012c012b06]⟩,⟨2,0x4c67abae02709274,0x2101001010011,[.raw 2 0x377ddf5 6 0x13002013702]⟩,⟨2,0x886798a3584363b6,0x110101010002,[.raw 2 0x35dddff 8 0x12f020135020104]⟩,⟨2,0x1138f6133c71b06c,0x210110101100,[.raw 2 0x3dd775f 10 0x137012c012b06013002]⟩,⟨2,0x32edea52d601ac,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370130012b06012c02]⟩,⟨2,0x5760bb2af9a0b8d2,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370130012c06]⟩,⟨2,0x752e1964cc5c5542,0x110102001110,[.raw 2 0x35dff57 8 0x12d020136020704]⟩,⟨2,0x54cd08cf1f042518,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702013002]⟩,⟨2,0x3105f4daa9a47428,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201370130012b06]⟩,⟨2,0x39b45b48b6da85c,0x110110201100,[.raw 2 0x35d7f5f 12 0x137012c012b060136020104]⟩,⟨2,0x1c6c5f4e302aa57e,0x1001012110001,[.raw 2 0x1f775fd 8 0x136020704012d02]⟩,⟨2,0xb718f16852bbbda,0x1001010101112,[.raw 2 0x1f77757 8 0x135020104012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4028.length) := [(0x1363315e5dbf9448,3,38),(0x8796fef96f82c1e36,4,53),(0x118c96bcf48562974,10,53),(0x29f3866b7980d260,14,24),(0x2e5c490b178b2040,14,25),(0x1e558f92d21cf5d0,14,29),(0x2cec5af10eef7ef0,14,36),(0x492cdd134c304a00,14,43),(0xa248cf6f35644cc2,14,45),(0xcc848b07e6e91a04,14,52),(0x23937a3286ad5ced0,15,36),(0x1d35bb433afe444,16,43),(0xef02231d10ebf40a,17,45),(0x37029bd36ca12ec,18,24),(0x17ba4b277c906a9ae,18,52),(0x16a8096b856d13abc,19,54),(0x28e6ff526a3b4b8,20,21),(0x196f7a932d92174c,20,24),(0x80e5a786bd9e2d1e,20,50),(0x11920795d65908000,20,54),(0x3bfc68d8dbd6c7de,20,55),(0x1aff1003972cdbd8,21,34),(0x6abf72ed0ba14e20,21,36),(0x74532836327d79b0,21,53),(0x3972eea7cb1d78c0,22,24),(0xa2568bb20e5acd38,22,45),(0xed95ab30c5c0c90,22,52),(0x189d4e274a3b81be,23,47),(0xca680788ff2e7eae,23,54),(0x84234822a2aa481c,24,29),(0xf137b019c8689ae,24,39),(0x14a1fc41601570fe,24,40),(0x3eefe72bdee08bfa,24,48),(0x4d98ab9f76c0c5e,24,49),(0xbe741316b35d82d8,24,54),(0x53d777cde265afc4,25,34),(0x2f826ddb1c0c0730,25,35),(0x5dd7558e2931146,25,38),(0x5f18dc0b92382be,25,39),(0x150be1cde09aea6,25,42),(0x2bcc1d7c74bba1420,25,43),(0x32798e6ef1e0da2f2,25,44),(0x24874fb754e450f0,25,54),(0xb35321db12e3e0ac,29,31),(0x980d7977bae3796,29,38),(0xb8f2064d2a3ec14,29,39),(0x2f7cefd12f5f8f38,29,44),(0x1be7ade5f4f1f4bbe,29,45),(0x1bac606ad07c6c1ee,29,47),(0x5a94bc2b0cae9470,29,53),(0x6f88c69b2df78aaa,29,55),(0x967a5fee540b8a20,31,35),(0x292ed5a7d908ef02c,32,36),(0x144b7548c8596dda0,32,43),(0x180a9c26981c8036a,32,44),(0xc2782cc7016dea68,32,45),(0x94c9476d69cdded6,32,49),(0xb8b0cee93e02e56c,32,53),(0x4fe3b29d5b5173b6,33,52),(0x10de1d9be6731c0,38,45),(0x67778b3ccefbacf,38,48),(0xd81fde0436242af,38,52),(0x16b86a55db0ea875,39,45),(0x2f5a6d8a53d2926b,39,52),(0xe2ff5ed4a9b15e3,39,54),(0x16663f0e43b51e79,40,47),(0x3d04bf636e9618b,40,52),(0x307c9f17640eb5506,43,43),(0xecf6b77d7eff8e61,43,45),(0x9b4835dccd11e149,43,50),(0x3fdf1fa4caeb72f3,44,44),(0x27e0bad69f1990b21,45,53),(0x97eec16e595d817,46,52),(0x431579ccb8a2f8427,48,48),(0x1ef07267cf6ccff0b,48,54),(0x1b23bacc94203109,49,54),(0x88b005311a608671,51,52),(0x180824f9abbba7305,52,52),(0x1994d7ec2e72f7fef,52,53)]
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
theorem conclusion : AffineWireTree.Solves t4028 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4028

namespace W113Vega13.C00.N4031
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4031
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4031.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x2ba1d,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x632f9,0x110101020001,[.raw 2 0x35ddffd 25 0x12f0205360a3505300a2d052c1423061a02190a1802161915]⟩,⟨2,22415,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x5fd9b,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4031.length) := [(4620,0,0),(6925,0,1),(7846,0,2),(10442,0,3),(7985,0,4),(7583,0,5),(7159,0,6),(8559,0,7),(6749,0,8),(6386,0,9),(8534,0,10),(7521,0,11),(8595,0,12),(0x3c67aa,0,35),(0x1fc64,0,54),(3707,1,1),(8789,1,2),(6950,1,3),(7049,1,4),(8489,1,5),(7813,1,6),(5901,1,7),(8374,1,8),(8526,1,9),(8664,1,10),(9377,1,11),(7547,1,12),(4180,2,2),(6378,2,3),(7135,2,4),(7241,2,5),(8352,2,6),(7486,2,7),(8444,2,8),(7629,2,9),(8477,2,10),(8658,2,11),(7262,2,12),(0x6e52fe,2,36),(0x1ddbc,2,43),(0x20a8b2,2,44),(4444,3,3),(7965,3,4),(5851,3,5),(7806,3,6),(9847,3,7),(7159,3,8),(6866,3,9),(9663,3,10),(6848,3,11),(9344,3,12),(4179,4,4),(8246,4,5),(7997,4,6),(7590,4,7),(7716,4,8),(8731,4,9),(7727,4,10),(7501,4,11),(8845,4,12),(5273,5,5),(8439,5,6),(7369,5,7),(8396,5,8),(8175,5,9),(6383,5,10),(6826,5,11),(7141,5,12),(3612,6,6),(7224,6,7),(7844,6,8),(8536,6,9),(7398,6,10),(8473,6,11),(7778,6,12),(0x60d96,6,24),(3985,7,7),(7346,7,8),(7615,7,9),(9599,7,10),(8006,7,11),(8822,7,12),(4179,8,8),(8482,8,9),(7429,8,10),(8357,8,11),(7105,8,12),(4804,9,9),(6104,9,10),(7619,9,11),(7929,9,12),(4124,10,10),(7704,10,11),(7125,10,12),(4221,11,11),(7123,11,12),(4673,12,12),(0x18f17,14,22),(48269,14,29),(0x23db6,14,45),(0x11befe,14,49),(60592,14,50),(60347,18,21),(9851,18,24),(16093,18,25),(0x72c99,18,53),(0x3de4d,18,55),(0x1b2c7,21,44),(41531,22,23),(0x1b9719,22,36),(0xe144f,22,43),(0x10d365,22,44),(0x6d545,22,52),(15901,22,54),(0x439ea,24,25),(28337,24,31),(0xe32a5,24,36),(18940,24,39),(0x39159,24,43),(0x84a6c,24,45),(0x9d418,24,49),(34807,25,31),(42072,25,45),(0x49e34,25,48),(0x6f897,25,52),(4780,26,39),(7749,26,42),(0x575ff,26,43),(0x3b9ae,26,54),(0x8478b,29,36),(0x23dc0,29,47),(0x53639,31,53),(0x9ef2e,33,44),(0x271d83,34,47),(0x251e5,34,48),(0x371c38,35,36),(88249,35,46),(0x657f8,35,48),(0x2898b6,35,49),(0x287cac,35,50),(0x125244,36,45),(0x1c7cf,36,48),(0x1b23e5,36,53),(0x16d6ef,36,55),(25771,42,45),(32742,42,46),(4939,42,48),(19396,42,53),(0x42421,43,43),(0xf11b5,43,45),(0x4604a,43,46),(0x4e84e,43,48),(0x172730,43,49),(0x391ac,43,53),(85774,44,45),(0x8ff9b,44,46),(0x58314,44,48),(0x93e95,44,50),(0x54bf9,44,53),(0x1128e3,45,47),(0x60bdc,47,47),(0xa8b6d,47,49),(0x233bc,47,55),(0x111b96,48,52),(0xbcf35,49,54),(0xa8a36,49,55),(0x2eaf81,50,54),(0x4fe8b,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(605,![16,-40,-5,3,-7,3,-20,-27,-12,12,31,21,32]),(740,![28,-22,-24,35,-6,3,-2,40,-5,-36,31,-35,-13]),(1190,![15,4,5,-11,-2,40,-8,-13,-9,-19,-11,-3,-5]),(1709,![16,19,6,12,15,-19,-40,13,-20,-6,-17,12,11]),(817,![28,8,-9,-25,10,-32,5,-22,20,-38,22,38,-40]),(662,![40,-23,-7,39,4,-31,-20,13,-27,-16,22,4,40]),(841,![22,33,8,-11,18,12,-26,29,-23,-26,-40,-6,-8]),(8031,![2,-2,-3,1,1,3,0,-2,-1,-2,2,1,-4]),(2402,![24,9,-27,-40,-3,-20,20,18,10,-1,15,-15,5]),(309,![2,30,39,-1,-33,-35,-4,0,7,-40,35,35,-38])]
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
theorem conclusion : AffineWireTree.Solves t4031 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4031

namespace W113Vega13.C00.N4032
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4032.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3edba13d70b0a68,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x5e5ce6dfe886294,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1370136012f06013102]⟩,⟨2,0x58475848254a618,0x110101011002,[.raw 2 0x35ddd7f 10 0x1340131012f06013702]⟩,⟨2,0x36969c2a7be3e4,0x201101111000,[.raw 2 0x3f5d57f 14 0x131012c012b0601370136012f06]⟩,⟨2,0x5b3983b0ece599c,0x110101020001,[.raw 2 0x35ddffd 25 0x12f0205360a3505300a2d052c1423061a02190a1802161915]⟩,⟨2,0x14d84931c5d6baa,0x1210010000111,[.raw 2 0x1df7fd5 14 0x1370136012f060131012c012b06]⟩,⟨2,0x3858809ece71dee,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x11cd5d760f9a03a,0x110010001112,[.raw 2 0x35f7f57 10 0x1340201370131012f06]⟩,⟨2,0xfffe5e57f56572,0x110101010002,[.raw 2 0x35dddff 10 0x12f0201370134013106]⟩,⟨2,0x80ac92a33d8dae,0x1001010121110,[.raw 2 0x1f77757 25 0x5360a3505300a2d052c1423061a02190a1802161915012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4032.length) := [(0x283f0ba92294d52,2,39),(0x2cf8ed0bf4748c,14,14),(0x3dd6c378b58c7c,14,47),(0x11f2e4ddb05df0bc,14,55),(0x3d0cc05e4dfefdc,18,22),(0x430568438d6e4c,18,35),(0x52c4c9417d0a132,18,46),(0x3576173b8698268,18,54),(0x30d11425e9f600,21,42),(0x5c6051569fc6af8,21,44),(0x21172b19c576199c,22,36),(0x34ee3cdb262ee,22,40),(0x2e094d5f23468aa,22,43),(0x22a16e01be0f2e30,22,44),(0xa5ab4565cb998dc,22,47),(0x85e088b032583e6,22,52),(0x7b324a1ed2f8ba4,22,54),(0x74381a03a685c8,23,25),(0x46e8d70898d245e,23,49),(0x16d000be2470566,23,52),(0x654484e44fa33b0,24,24),(0xb74700870c4cea4,24,25),(0x37f4f3b95f48088,24,31),(0x521b186e1b02a8,24,39),(0xe829e5278cdae8e,24,45),(0x2c4df8aaaa65276,24,48),(0x5acf789b9195946,24,55),(0x445cd4981db0b64,25,25),(0x641ea003873ca34,25,31),(0x145c9cd5bc480d6,25,45),(0x2385a0e2fd36c3e,25,48),(0xc3a442d245fb244,26,36),(0x96a640148bc9eb0,26,43),(0x38ee26f6da2c212,26,52),(0x148ac4691073b4fa,29,43),(0x6c8049527e1988c,29,44),(0x3ca19d36282cfea,29,55),(0xaa445bb83534d4,30,45),(0x368245b3f2f26a8,31,47),(0x1a73d6f99d0036dc,31,53),(0x705bc3c2cf5d094,31,54),(0x100aca9781336b7c,32,36),(0x4fb89066a3a8712,32,55),(0xa6019c816d5cf02,33,44),(0xd1e58154b5db22,33,54),(0x56e2d0c42362e08e,35,43),(0x15d5dbfab0070c52,35,50),(0x69f29418883b7734,35,55),(0x3693449e58d3b62a,36,46),(0x25e8d2e7ad90dbe0,36,53),(0x1b761bbf97a4269,38,45),(0x9cd8432b0baea3,39,45),(0x5e0c09e95f3446,39,46),(0x6d4c678dbc367c,39,47),(0x4da203ccc8cfac,40,45),(0x18a31089b8600f5,40,47),(0x62097f63963432,42,47),(0x171b17b6675893c,42,53),(0x17b427f1862da3fa,43,45),(0x15e16618b48a5d52,43,46),(0xbc82aa68c1331b7,43,48),(0xcbcb2574ce6333a,43,49),(0xa0adc313c6de3eb,44,45),(0x1c61c8326295d94c,44,46),(0x16ae74a1700eafdd,44,47),(0x659f0b63cf870cb,44,48),(0x506c0e3362f66e8,44,49),(0x1a54fc800575d726,46,54),(0x1342449527e76f11,48,48),(0x1be9ad874e018dc,48,52),(0x21c739fdf3d495b8,48,53),(0x8f499d6bcbf6d71,48,54),(0x10ec2d4df4f6f1f0,49,52),(0x117d5e6ea56fec2,50,53),(0xd0a5e93cc529696,50,54),(0x437dc7102c80cb3,51,52),(0x1ff485a11e86511,51,54),(0xac9352ab517736e,52,52),(0x11c344c0724c2fb,52,54),(0x1108eb0fe68e5cc4,53,55),(0x1e7a9a9f2c539d88,54,55)]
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
theorem conclusion : AffineWireTree.Solves t4032 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4032

namespace W113Vega13.C00.N4036
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4036
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4036.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x5d593090d76d2c12,0x110101020001,[.raw 2 0x35ddffd 21 0x12f02053505340530052d0a230219061802160a11]⟩,⟨2,0xa47ec532462a19e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13802013102]⟩,⟨2,0x1b954dad7d78e00e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0xb55ec4967ff0d60,0x110010001112,[.raw 2 0x35f7f57 8 0x134020136020c04]⟩,⟨2,0x9998cf2b2517870,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102013802]⟩,⟨2,0x2c07131ef3e88dde,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xcdac7d71fbed708,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13702013102]⟩,⟨2,0x140a58e5d01a03c,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13102013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4036.length) := [(0x261e4ad672e570c2,2,39),(0x50dea351be13988,13,44),(0x1b2f4a496894f53e,13,54),(0x4df7688b6db56002,13,57),(0x4f751d5aaecdeeee,14,44),(0xfc9c91d680d4d96,14,55),(0x179d21eac608b128,16,35),(0xddd1914783f9a28,19,24),(0x1a2c2f1c05b5412c,21,44),(0x263cc8826cf9aeec,22,35),(0x64a374cf1ab9a198,22,36),(0x1b9f72f9898a1adc,22,37),(0x23bfe0f2c79a0a,22,42),(0x5e777c54726185aa,22,43),(0xcb76f56602145c12,22,44),(0x941600dee72b9618,22,47),(0x61b4211475e802e0,22,55),(0x5e7b9299ed51d4a4,22,57),(0x855b1cd33d9981c,24,24),(0x6d23e0c45bad1b98,24,25),(0x14bfbd319743663f8,24,36),(0x3d2b6923b4d106c,24,39),(0x8c8029c9e04b95d4,24,43),(0x4a048ca8d11bae40,24,44),(0x21e6841f3f0ecb40,24,48),(0x2163f42e463a0604,24,52),(0x7f8de3b7e8d5eae4,24,54),(0x396564f2ea8720cc,25,25),(0xf3883d55e1d2f1e,25,44),(0xdb7fc477b1aee55e,25,45),(0x366dfbfebc3aeda4,25,48),(0x962117171ade657a,25,52),(0x1c25512f6ef7820,26,39),(0x238cde0f0263dbf8,26,43),(0x5a7eb49b767a5c7a,26,52),(0x427cb4dd0d6c60ac,29,53),(0xff32b4685d5b822,31,52),(0x1e6141a4de5227a6,31,53),(0xde39c5f7789d62c,32,36),(0x1f5b54ff4375bd10,32,57),(0x7cb72f77418a608,33,44),(0x5314fcfeb7beba52,33,52),(0x4410822567e15266c,34,35),(0x68f132af1d0213a,34,46),(0x42efb007b3e6d79e,34,48),(0x2830aef15adb2a36c,35,36),(0x2af3aca80c65bba,35,42),(0x77c8bd8214a03b26,35,43),(0xdb2f0a6d7d7b2a82,35,50),(0x39d5502dea6c87706,35,54),(0x147e6d58f9d2e287c,35,57),(0x2735bdc1e6cb453e2,36,53),(0x5502488b7becbd72,37,45),(0x19cf914a111ced,38,45),(0x1a894bd68b06442,38,47),(0xa63d85aca0216e7,39,45),(0xebb467f7d7b9695,39,46),(0x28b1aec0d8b12d4,39,49),(0xec823d4cd83788,39,53),(0x24e56c6bb24459f,40,45),(0xdd1a17c1c2d3b4,40,47),(0x7bef583031309e2,40,49),(0x22beec74a6f12f5,40,53),(0xef88dad0a1807c1,42,53),(0x10192a9c1537970f4,43,45),(0x2be858bfe2a862ea,43,46),(0x13fd08116c4b0937b,43,48),(0xca87910afecc3638,43,52),(0xcd099d36172add2c,43,53),(0x65a26999235afe7d,44,47),(0xfbe7e0e60bdd1b82,44,53),(0xb8d8de75357b659,45,56),(0x1c870fb1924a4827e,47,47),(0xb8b7e4156985cc75,47,52),(0x988f243d2a8fce48,48,48),(0x202bb7f1c6009bad,48,55),(0xf63fb542ace0ca6,49,57),(0x38c7992039976637,52,54),(0x28af602757d71e6c,52,56),(0x8aebb2c695e84c13,53,54),(0x8dbb002ce99f30d5,53,57)]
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
theorem conclusion : AffineWireTree.Solves t4036 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4036

namespace W113Vega13.C00.N4037
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4037
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4037.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x98802fe2ebd4f8552,0x120101011001,[.raw 2 0x37ddd7d 12 0x1340131012f060139020c04]⟩,⟨2,0x326c300866892a474,0x110101020001,[.raw 2 0x35ddffd 27 0x12f02053905350534053305310530052d0a23021a021906180f17]⟩,⟨2,0x4e9c6aed0faed0e21e,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201390133013106]⟩,⟨2,0xc42efb3c3768c13ca,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13702013102]⟩,⟨2,0x268336a5d1399b31de,0x110012000111,[.raw 2 0x35f7fd5 6 0x13802013102]⟩,⟨2,0x1e48e71207a9f5c182,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x3a37725fc40db790de,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x23563cb91a176c926,0x110010001112,[.raw 2 0x35f7f57 8 0x134020136020c04]⟩,⟨2,0x5ea6a9c4fea4ec074,0x1101001010021,[.raw 2 0x177ddfd 12 0x13002013901340131022408]⟩,⟨2,0x524a4330b251ebdd4,0x10110101120,[.raw 2 0x3dd775f 12 0x13901340131022408013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4037.length) := [(0x6421dc0d4f889805c,2,39),(0xb3414c0bbb5111cf02,13,47),(0x6545dda9c22171f0,14,14),(0xa2ac870fb60c1f704,14,25),(0x1c208dc8afa07dedde,14,56),(0x9612f549ffed40ff8,16,55),(0x458a6551472bd810,18,22),(0x27a81bedc8d5b2a9e0,18,35),(0x55c977f382421061e4,18,49),(0xf374f820512cb6f86,18,53),(0x2675f4fce28f699858,19,55),(0x1a338f5f309d1f59c8,20,48),(0xa74439eab796c6da0,21,44),(0x2e60cc98916c7b5a74,22,35),(0x91aa875894f089b240,22,36),(0x3f7305d129737991a,22,39),(0x3833fd4fc4c65f3dc,22,40),(0x183c205957e255b362,22,43),(0x21288bd0a45f63aa5c,22,44),(0x459f432fc6f30b452a,22,48),(0x8ed8a383b251af8718,22,52),(0x72642c982b7663ba4,22,55),(0x2084be401e9e68067c,23,25),(0x3f942c2b5869a555cc,23,53),(0xf097a4140a7409ba4,24,24),(0xa7daecb4bced3c7fc,24,25),(0x873cb60d79cc1f568,24,31),(0x123e2d9355f46d9004c,24,36),(0x2c0b2fecb48af9460,24,39),(0x8f5915832176a166a2,24,44),(0x3b0ef6464bb0768338,24,47),(0x6b8d0cb678e3df9fe,24,53),(0x60a0553c0c68220dd8,24,54),(0xb5d7ca6e41d101124,24,56),(0xbce9cf3ef1f9b8934,25,31),(0xf2b70e83450dd32758,25,52),(0x35468a28742c6c5a92,25,55),(0x9d99eb2e5c6ed759d0,26,36),(0x2c652baac6d7a388a,26,39),(0x3d8fbd0facf7fe593c,26,43),(0x32877d002b84ab96f4,31,53),(0x4381a4ba612baf0cc,31,55),(0x1818b226016b4c09f8,31,57),(0x171dfedd16d316b1e20,32,36),(0xbdb85657d4683accc4,33,44),(0x42686dc145e452a66c,33,52),(0x31897fa022c76676b8,35,36),(0x26884496f3f700e20b6,35,43),(0x4f904d327af8cd6932,35,50),(0x39102db847c7fe3c0a4,35,54),(0x323dfe41d6a4227511e,36,53),(0x3581f71b72ace1bc00,36,57),(0x4950e077b2fb86993,38,45),(0x680227be606cc3d6c,38,48),(0x167fb69a9422ff3afa,39,45),(0x92dadb655e09a796b,39,46),(0x792665d33177dd8c0,39,55),(0xf27234b8b0fe562ff,39,57),(0x6f0a77fac0af4c1bf,40,45),(0x3d087c4a7be2174f7,40,46),(0x54982403c1518aa8f,40,49),(0x832077b404bbec38,42,57),(0xd9561caeec43649f3a,43,45),(0x1545e1dcaff3443c306,43,46),(0x93a72450dd4249cc29,43,48),(0x85cf25e1b4eb7c7016,43,53),(0x11c76a02e92df43317,44,46),(0x34e053a29595eb614,44,57),(0x108b1d74c8015e55be,45,48),(0x9f9eacc3acca7179b2,45,55),(0x2fa63a818024f26cf6,46,48),(0x850fcda7254fa39827,46,52),(0x15268c67eea54963986,47,52),(0x9a30dbed2558c9080d,48,48),(0x1238db6b92efada304,48,51),(0x1699b5b3b69e118577b,48,53),(0x29352c388442613a17,49,49),(0x99c8f3c55e8bd29,52,52),(0x97e1625625e4281946,52,55),(0x1b4b58235d3d1812509,53,54),(0x7f517e9ded43b2c50,56,57)]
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
theorem conclusion : AffineWireTree.Solves t4037 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4037

namespace W113Vega13.C00.N4038
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4038
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4038.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xb2bacf9be4499220,0x110011002111,[.raw 2 0x35f5fd5 8 0x134020604013802]⟩,⟨2,0x19a02c14f323e1f08,0x110201000111,[.raw 2 0x35fdfd5 8 0x132020138020704]⟩,⟨2,0x4baaf534d8c8e8ce4,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370131012c06]⟩,⟨2,0x3fe447756904fe710,0x1001010110021,[.raw 2 0x1f775fd 19 0x538053705340a22021d061902180f0f012d02]⟩,⟨2,0xb47acc5594b2b9d0,0x1001210110001,[.raw 2 0x1f775fd 36 0x3903804bf37048d367d34322f02932c0329072803c22464225a1901e61805ee19012d02]⟩,⟨2,0x6abc6cc002ca9b70,0x1002100111100,[.raw 2 0x1fdf55f 8 0x138020204012c02]⟩,⟨2,0x373f772db1b0410dc,0x1001200111000,[.raw 2 0x1f7f57f 21 0x1380205370532052f021f021e021b021902180f11]⟩,⟨2,0x14844078404245910,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x77f74b508fe77fd3c,0x110101020001,[.raw 2 0x35ddffd 23 0x12f02053805350534052d0a23021a02190418020e0a13]⟩,⟨2,0x106f3a2b5aa9cec64,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13702013102]⟩,⟨2,0x292672ec38f5780,0x110211000011,[.raw 2 0x35f5ff5 10 0x12c0224040138020204]⟩,⟨2,0x480db71f839c74774,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020138020204]⟩,⟨2,0x732f0973863d48e8,0x110100021001,[.raw 2 0x35dff7d 23 0x1380134012f060535052d0a2304190418020e0a020a0f]⟩,⟨2,0x2d7a50372a4289530,0x110101001120,[.raw 2 0x35ddf5f 19 0x12d020538053705340a22021d061902180f0f]⟩,⟨2,0x299f09234d7f60bb4,0x110201001110,[.raw 2 0x35fdf57 36 0x12d0203903804bf37048d367d34322f02932c0329072803c22464225a1901e61805ee19]⟩,⟨2,0x373f772db1b0410dc,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13102013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4038.length) := [(0x637d2ee9bd5a4e8c,2,40),(0x17df0f6cdf50e216,2,42),(0xf4e2ff6f3b505d48,13,25),(0x695301fc881d51fe4,13,48),(0x215ae1fc00df50930,13,55),(0x23046801839f60028,14,18),(0x1379961126888738,14,39),(0x159dd6a26dd07b48,14,40),(0x837217fc25fafd16,14,42),(0x215ae1fc00df50930,14,44),(0x233713613d690c330,14,52),(0x1143d53e478714544c,15,52),(0x76f4829e1c43b237c,17,56),(0x249adbb570d573668,18,22),(0x15db0a328865637070,19,35),(0x1859b1cb704928534,19,48),(0x9b6332b7a86eb2304,19,53),(0x102bccec4c5f62138,20,25),(0x60230ef4184cbd48,21,40),(0xc702425904792480,21,43),(0xe1c4732a326fbf7a8,21,44),(0x6fd2a49fc06754458,21,47),(0x111dfebe452235374,21,54),(0x16736ddf54f54e0e0,22,23),(0x4ad154150fbdc1a00,22,25),(0x35a4d61fe70d9eda8,22,47),(0x479e59e56223df264,22,48),(0x44f35cb081a25f21c,22,52),(0xf2e271e87791f4b1c,22,55),(0x59c78f1c04a6ded9c,23,56),(0xb04e5caf9a456ca8,24,24),(0xc5f419329fef29ff0,24,25),(0xa7a9f225de4d5758,24,39),(0x2f6b3de91823e1c8,24,40),(0x20562a2e181a196d4,24,42),(0x27915f902c8bacc00,24,43),(0x1eff5019a02f5c600,25,25),(0xd578d980059536e0,25,29),(0x879ed42d92b08d5c,25,38),(0x3d94808d4ec388314,25,56),(0x40690c3b31ab3138,26,26),(0x7c85845619addd088,26,35),(0x147f56f893de3f546c,26,43),(0x44ca4c5c1164c0850,26,56),(0x78add126fbcc7468,28,47),(0x72ac0c6cf223a50c,28,53),(0x19d004e99122894c8,29,47),(0x116256cd31e9db920c,31,53),(0x117b11cb9336b3898,31,56),(0xb6e88145b50f7438,32,32),(0x3bdca057b26d95b20,32,43),(0x3e6ee1adca1b289c,32,47),(0x62ba6016df44565b0,33,52),(0x2a9658a9c7b840608,33,53),(0x215ae1fc00df50930,33,55),(0x3676d325cacbe71e4,35,41),(0x48d2243768855b6da,35,42),(0x15fdd067af8f7fc9e,38,47),(0x57f7a0481cd18928,38,52),(0x5018376bcf8ff9aa0,38,56),(0x13dc4564e12cee960,39,45),(0xf0a54915af3c4700,39,47),(0x5e35a70097abcaa2,39,52),(0x84141fef67b7a48a,40,45),(0x2077796a522b0a700,40,47),(0x1b2454f595c353a4c,40,52),(0x246e259c8fbaef382,41,47),(0x1ed0a89b72c05ecc5,42,45),(0xef6068102dee6650,42,52),(0x1e27e3958b446e607,42,53),(0x17a0bdbccc68bc8042,48,48),(0x41785304fc58b7a5a,53,54)]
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
theorem conclusion : AffineWireTree.Solves t4038 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4038

namespace W113Vega13.C00.N4040
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4040
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4040.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3b0a10fcc3769cd47cc8cdb97e0860,0x110010001112,[.raw 2 0x35f7f57 8 0x134020136020c04]⟩,⟨2,0x45a822c77b3d40503e7c292a00dad0,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x2b68f1a7e725798b0ca9cb5b32c570,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x28fbc0d93aa86b88a58192f53b73d8,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13702013302]⟩,⟨2,0x5bb3b2a31880d02b15d757a11a4058,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2c9149cb3c9114ff719a7f1df9caf0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xa43395b0bf0edc62558974060f97f8,0x110101020001,[.raw 2 0x35ddffd 21 0x12f02053505340530052d0a230219061802160a11]⟩,⟨2,0xfe17daa753192f21dc9846160d370,0x1001101110002,[.raw 2 0x1f5d5ff 8 0x136020c04013402]⟩,⟨2,0x368f0abae308d97dd1f36f2475c0,0x1101110002,[.raw 2 0x3f5d5ff 6 0x13602013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4040.length) := [(0x23cc9ab9a722aad6ff4d06523757ff0,7,22),(0x12fdbd046862ff5f9626990b2b7ad4,12,39),(0x566a852abf715663ca69f33e67060,14,22),(0x3740aa2338334a82bafed0e8d103f8,14,52),(0x612959ebe3ec818753f334a2fb0140,14,55),(0x2ab3baeefa14a8fb033be8c3a8b2d8,15,52),(0xa40ea91da81aa0a5126ced6e52310,18,24),(0x16838ebc75a573480abf6f7587d5380,18,35),(0xe62e7d3f9b53a983a76ac8e2974158,18,53),(0x3421993bb59f07b977777304920808,20,25),(0xddf6757e241d2e87b2146285e312f0,20,35),(0x50687f0aafb6308c023a342ab1bd68,20,47),(0xc3ef5c53cd7b72e59de493cd20e840,22,36),(0x13e219773e0c7519237d146bc106e00,22,43),(0xe2310176c1bb7f8e395489940fc608,22,44),(0x119ac4599815f6d3dcd15eecbf4d610,24,34),(0xc8900927dbeaeeb08ec840c593e340,24,35),(0x49637f05880775c1a11861f7fe68380,24,36),(0xa41ecfef0ced64a34ed70ed503a28,24,39),(0xbeba1d8c62d1faab50b76393772ca0,24,48),(0x13cec8413972afb4f18a4c3c9ab6eb8,24,55),(0x107476a0964c51e40b36c5466b5808,25,34),(0xbb7e4f3da70246344bd6041ad1440,25,44),(0x1a93390cdf54618b9ad24232453b5c,25,48),(0x1d7cbd0e1ff051845a668b4272d40c,25,55),(0x7ea2adbdb0edc98f0e9b0b5c5c9500,26,35),(0x28fcc5602afea5afca7c0b6d8cdeee8,26,36),(0xdf061b5acb7bf31a52d1d06377af0,26,39),(0x578e8f78279317b769bbf246781ac4,26,43),(0x175bca4e859bc1c57e44d3db5144294,26,44),(0xbb2ce170ac44b43489bccfa0703ae4,26,48),(0x5f7290176b85b94e9aa5d4dea04176,26,52),(0x4ba09a3f599f60dc9ab2570febebf0,29,35),(0xd7635f25a07834336d6d5c5e152b1c,29,47),(0x99419206083bbfc3624e8528c0880,32,34),(0x1738b43dc69f04af69fecfe7a6c60d0,32,36),(0x5e66b9d8258ca5eb02b0e9fecff3e2,33,52),(0xc5b31a6787e061ed069ad85223502c,34,47),(0xa1da5c481808e1ede56bb2583fc9bb0,35,36),(0x8d72ad1a19fbe08de146bd6b5a7c28,35,43),(0x4cc9668f10b6ed5a212cfcb07751a8,35,45),(0x2540ee6f46761e26a6fccd04158c7cc,35,46),(0x22e03a3286abc1c048c74c47e484970,35,54),(0x18dd11ee79cbc8abd0284459d4298f4,35,55),(0x14dc27e0b2accac51ae8137ff07c71c,36,46),(0xa170905fd4ee78b2a1b54b5ffde0fd8,36,53),(0x530cd47f6cbc309b40f8f311436a7,37,55),(0x145d32f7063104890ddf0e87734358,38,48),(0x1a4f500120de00876886d0df7a1418,38,55),(0x21c12028782137874adbb7b04c0c1a,39,46),(0x24914fc94b9c33b84975db55661dc,39,48),(0x3fa5ab178b82c4cc8141f205a5e850,39,56),(0x3bf702969615693bc2af035b0cdca,40,46),(0x6109dd790a3eae05f991dcab3d44c,40,47),(0xcd40ee11f67c6b06838621a0ca5fe,40,56),(0x8188dc4393f182e1440fb3fb8acde,42,53),(0xb1a265cb062262950f1f0c068b76cc,43,45),(0x1a8c9d2dc10af6cd4daaeec11502ed0,43,49),(0x60d3f6c7e8840b0380a76ea1ee7180,43,53),(0x47edd683d1469fdf73b29258a5c57,43,55),(0x8ef5d7aa896c02ae515e14b4a1ccd4,44,47),(0x13697be2aef18ae38ccc5e768ac6fdc,44,53),(0x2d601328c795bd3ae0d39c85d38320c,44,55),(0x268d8969f5824e9eace7cd1e9773054,44,56),(0x145d33ebc7a5fd32bd63793ba4bb8c,45,48),(0x9f15402005bc03fb1d68ccfe88e2d6,46,52),(0x1d5363b7a1ef63ecd6cfc03639d15a3,47,52),(0x1067cad9addb3f15dc16b2c297a65d2,47,53),(0xb1d0a8b0689a01d77c49dc8dedd6c6,48,48),(0x5f8cd8418b4ebf17b25714e27926bc,48,52),(0x1076681a9cf91d2ff5a21260d0eebfc,48,53),(0x13f619aded699e803fbb48675e7701,48,55),(0x46a62b8de4ee91818f997fb7f25b97,51,52),(0xa7cc7d7e6852365a610d929f0a547c,52,53),(0x96f606f4bedf269908c2cca248cf8f,52,56),(0x11336fcc83e17c445f36c9fd959deba,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1350a1afdf5f41105c989121e3138,![2,-5,-20,-1,-7,-29,21,40,13,21,15,-13,-1]),(0x8505560edce31b12b43177442160,![9,1,-6,-39,-17,-2,14,-17,17,-33,40,5,14]),(0xadee494c0a30fb303bc67450e1848,![2,-1,-3,-3,2,-1,1,0,-1,1,2,1,-4]),(0xcffa6f47ce063f1b33ef0bd97540,![13,-37,-19,20,-15,2,16,-10,6,-8,40,13,26]),(0x111d70d8333c4d15a43e643e57e120,![1,-1,2,1,3,1,-2,-4,-1,-2,-1,3,0]),(0xa21b352d7134ce8450a7206a7738,![40,19,2,2,-7,-9,-19,23,-37,2,0,4,31])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4040 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4040

namespace W113Vega13.C00.N4041
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4041.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1519ad8c49b502,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x14d752543a32a6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xbd1ffa266f45c,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013802]⟩,⟨2,0x11a1b09185788,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13702013302]⟩,⟨2,0x273b980204dc4a,0x110101020001,[.raw 2 0x35ddffd 21 0x12f02053505340530052d0a230219061802160a11]⟩,⟨2,0x59c7b3d01f284,0x110010001112,[.raw 2 0x35f7f57 8 0x134020136020c04]⟩,⟨2,0x51d47690d3ab8,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x138da749441ad8,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013802]⟩,⟨2,0x8c97d693ac36c,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13102013402]⟩,⟨2,0xd8a0605d45664,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13302013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4041.length) := [(0x1f28fd3c5ff0a60,2,34),(0x145c469434e6206,2,36),(0x19076475244ac4,2,39),(0xa7e93bd7feb600,2,48),(0xa99da65b97e5ca,12,51),(0xbe3d365cb9f94,14,20),(0xe061dc4dc0000,14,29),(0x41a61efb6067e,14,36),(0x25545fdac016c0,14,44),(0x608a262533bc2,14,55),(0x3db018b828d4f8,16,45),(0x327118f8657b74,18,35),(0x20c5d192deff0e,18,53),(0x3d293c67439ae0,20,35),(0x4a225e627e9212,20,47),(0x29d26cdae113e0,21,36),(0xea2ca3857d30,21,39),(0x10206d7f35a26,21,44),(0x131fd70023ef2e,21,52),(0x8f6faee5a6be,22,39),(0x2e09b115dad0a6,22,43),(0x17c2ab0effded8,22,44),(0x73d40ca26d7cba,22,47),(0x79883fc894868,24,24),(0x97a2ebb0dd9344,24,34),(0x16f605febf5ecec,24,36),(0x241df80bdafc6,24,39),(0x76f198f43d56da,24,44),(0x473308f386333e,24,48),(0x82d69eb2ce96e,24,53),(0x805619eebbfe2,24,56),(0x11a3bcf0d462fc,25,48),(0x50e4764b978d20,25,52),(0x1b71d3faeb586,26,39),(0x6d06ba43928a8,26,43),(0x13dc5aec70350,26,48),(0x63f6bacb8065c,27,52),(0x134db91d426e4a,27,53),(0x38b8020752a7ac,29,35),(0x3f40b95ac32a24,29,52),(0xea05a94338e3c,32,34),(0x2580ba6b83d6e8,32,36),(0x18e902ea081fbc,32,48),(0xc2f2fbe01ebd0,32,52),(0x257036655e20,33,39),(0x3174f6c36ec6254,34,35),(0x4efdc80e1e1e42e,35,36),(0x5de7883ccf1d90,35,45),(0x116757149460a2c,35,48),(0x1b7e8931c5e2b2,35,55),(0xcd28b0da2d7f27,36,45),(0x2ded3972d101129,36,53),(0x21f456c31e3699,37,45),(0xcb0beaad7b7b8,38,55),(0x7008d9b8306aa,39,46),(0x3470a8568a00e,39,55),(0x5dc44ea228484,40,47),(0xd86728fd1df77,43,45),(0xb40961f672824f,43,46),(0x249c7f4a640a5c,43,48),(0x184ec6e7962101,43,53),(0x9a4b4afc6b5a3,43,55),(0xaeb113b8f64092,44,45),(0x83f0a601dbab3e,44,47),(0x1e5f6e25a4c845,44,52),(0xd1125cc18a5bf4,44,53),(0x4b518982e72518,44,55),(0x182da9ae35c972,45,48),(0x1187d3689aea10e,47,47),(0x3fd7c518cb5fd0,47,51),(0x33f22e9651302,47,52),(0x4e7bbb6c3eff43,48,48),(0x8fc97d8dbe1cfc,48,53),(0x72297a5dd4a742,51,51),(0xf96d58e07eeeb,51,56),(0x8809ce5b27a1ad,52,52),(0x2ef0432d448dee,52,54),(0x3951c96e41c94b,53,54),(0x6970dd71ed1e2f,53,55),(0xa2d69163d703e3,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4041 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4041

namespace W113Vega13.C00.N4046
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4046
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4046.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xe5f27b38ebaf27edbf12,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340133012c06]⟩,⟨2,0x1417b347f87b6aa2ec55c,0x110101010002,[.raw 2 0x35dddff 21 0x12f020a3705360f35021f02190216021402101411]⟩,⟨2,0x8aaea59f823abbb0b854,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b0205380f3405330f2c14240a230219061602151413]⟩,⟨2,0xfe0e5e9e76532ab6c15c,0x110101012000,[.raw 2 0x35dddff 21 0x138020a3705360f35021f02190216021402101411]⟩,⟨2,0x196b5fec14fef61e561d2,0x101001010012,[.raw 2 0x377ddf7 21 0x1370205380f350a2f1e24041602150214020f1411]⟩,⟨2,0x6008f61832a8de210e5e,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133012b06012c02]⟩,⟨2,0x549d81f4c137ea79b138,0x100101010012,[.raw 2 0x37dddf7 10 0x1370224040135020a04]⟩,⟨2,0xeab07e72374e877b7fd4,0x110102001110,[.raw 2 0x35dff57 23 0x12d0205380a3505340a2f0a2306190218020e0a071413]⟩,⟨2,0x30d1b36ae1552f8def2e,0x1001012110001,[.raw 2 0x1f775fd 23 0x5380a3505340a2f0a2306190218020e0a071413012d02]⟩,⟨2,0x271e8379d1dadf1ce70a,0x1001011210001,[.raw 2 0x1f75dfd 25 0x5380a3505340a2f0a2306190218020e0a071413012d022204]⟩,⟨2,0x21e45f8ba7f424da7ba2,0x111011000021,[.raw 2 0x3575ffd 6 0x12c02013602]⟩,⟨2,0x23327e6c0f9b2d59bd8a,0x1010110101102,[.raw 2 0x1dd775f 21 0x5380f350a2f1e24041602150214020f1411013702]⟩,⟨2,0x2f2b05e0953dbabac34a,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13402013302]⟩,⟨2,0x501c4d306c7b4d00a0b8,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩,⟨2,0x22d670a732545713f22e,0x110100201110,[.raw 2 0x35dff57 25 0x12d02220405380a3505340a2f0a2306190218020e0a071413]⟩,⟨2,0x20d1dbc5d4335807b43c,0x1210010001111,[.raw 2 0x1df7f55 10 0x133020134012c012b06]⟩,⟨2,0x60bb4ea639c52134a568,0x1001010102111,[.raw 2 0x1f777d5 21 0xa3705360f35021f02190216021402101411013802]⟩,⟨2,0x3b6f78df563257be6288,0x1011011200011,[.raw 2 0x1d75ff5 23 0x5380f3405330f2c14240a230219061602151413012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4046.length) := [(0x1fa1107d9651aa20622b8,2,39),(0x2e1f522c5efdeef3f90,4,39),(0x7878ee29284b99cb8a3e,4,40),(0x26c5b0cd83a7f6c53a,7,39),(0x511f818c3a23a460f38,7,40),(0x10e8ce7a1eb77f14da8da,10,39),(0x33e536fb6ec24798260a,10,40),(0x720a003f84e52f82edf8,13,48),(0x1bb15f5089c20907c2564,13,53),(0x42d219cdb449c7936630,13,55),(0xd9099c9f7ebd57e6fc0,14,23),(0x324e9948feccad48548c,14,29),(0x66ef706e0a8035699e80,14,31),(0xaefb2d72cb592caa4510,15,43),(0x2f62851de011949b89264,15,53),(0x15cc34971bb2628134864,15,55),(0x30af7259dd9d97058f03e,16,43),(0x16c2827d0867e7862accc,16,51),(0x124457e47df5f41d9848c,17,54),(0x7a64adec5376c4daee6,17,55),(0x1efc68228254dbbcb094,18,24),(0x341d2bda73a901f96d5a,18,51),(0x12a19e2b900c9a544a8f4,20,21),(0x9c9b148c9945b01bb30,20,27),(0xde74a6da95a5fa17cfa4,20,44),(0x9d0beec84e4af4d38630,20,53),(0x11f36265349d511418e8,21,40),(0x3d7a43392cc2afc0cd80,21,56),(0x15b6d6d9a18a4c78c7c0,22,39),(0x1569d020fe368850ab13a,22,53),(0xbe3312a0f4751e5c5954,23,47),(0x1c710a3944031f8c6c48,24,24),(0x47330fb49e3b3fcb7454,24,29),(0x935e136b82208bf8732,24,39),(0x33f85f3cddce61d93e5c,24,40),(0x6b98d7e0b842dc4827c,25,38),(0x3ab6bdfa3866eab09a4,25,40),(0xc2a1a9bb3b62077532a,25,41),(0x11a9bce76291b5b019aa,25,42),(0xc9435c0808bd82b59cee,25,48),(0x11337f66830324fbc35c,25,55),(0x27625e0ded3f5f855b7fa,26,53),(0x8278cc115363a4450180,28,47),(0xf97218ac2b83224eeb78,29,31),(0x25644cf51afd0c6fd68f8,29,53),(0x268c60a347ca7c77e2d8,30,43),(0x8779033b851354cfa612,31,46),(0x126ae8052a8d63da1d618,32,43),(0x2897308fcc5e46952d394,32,53),(0x50650c59e5a240d41848a,33,47),(0x5993a52cd184dcdab10e,33,53),(0x5bcdf9c7e0d737203d4,33,56),(0x2014fddebb345571bbea,35,40),(0x1bb9f02de9c15bfd11934,36,38),(0xaf3cb5abb74b41093620,36,41),(0x40e3d7ffd06e0e7ee48,36,42),(0x2dfa5ad5264597bc816b,38,53),(0x74ddaec81c12866070f6,38,55),(0x365cba5489a2c9f930f2,38,56),(0x148a8f8c43bea875bf4c,39,44),(0xd648e2321829ab45594,39,46),(0xa30d85a587057c51483b,39,56),(0x22023d02a43f3ad1c686,40,47),(0x7703a80a0db1b8d1d7c,40,51),(0x3a176e109c4e89691b05,40,56),(0x3a4b6f3f07e7ce807cc,41,44),(0xa31416df85de73b63d4,41,47),(0x1a74ce7e2cb55700e938,42,47),(0x1732e00f20cef0376004,42,54),(0x3acfe1b631d37c3f911,42,56),(0x7c74b085948be7401251,43,43),(0x327ecf21ef4ddcd094d3b,43,54),(0x1d5c2487acad0b3fd6839,48,48),(0x62433136a5963dc370581,51,51)]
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
theorem conclusion : AffineWireTree.Solves t4046 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4046

namespace W113Vega13.C00.N4048
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4048
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4048.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x513337acb712f0,0x110101010002,[.raw 2 0x35dddff 21 0x12f020a3705360f35021f02190216021402101411]⟩,⟨2,0xe880f7747c986,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013802]⟩,⟨2,0x38d29f4a41f8a8,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340133012c06]⟩,⟨2,0x227ec81bf4ae0,0x211011000011,[.raw 2 0x3d75ff5 27 0x12c02233914360a350534052e192b0a24042002180c10020f3c17]⟩,⟨2,0x17d48e1093b112,0x1201010110001,[.raw 2 0x1f775fd 10 0x1390222020706012d02]⟩,⟨2,0x28d4e6d570b976,0x101001010012,[.raw 2 0x377ddf7 10 0x1370201350224020a06]⟩,⟨2,0x19c4580bb4f604,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1340133012c06012b02]⟩,⟨2,0x376c24f5696eec,0x210101001110,[.raw 2 0x3dddf57 10 0x12d0201390222020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4048.length) := [(0x79e9636a855e4,2,16),(0xd7f5bee12984e8,3,3),(0xbe6791227b28,3,13),(0x161f593b820158,3,22),(0xd38ac494bbf730,4,53),(0x29981b62151dd4,7,22),(0x35e618abae4fe0,7,55),(0x42ea54a26ca90c,10,23),(0x1ef08616e92efa,10,39),(0x5ce76499dd5cec,10,53),(0x37e5405b235d8,13,23),(0x1e1411154d7f6c,13,25),(0x1ca22edd02549a8,13,36),(0xe5001e8e4b24d0,13,44),(0x37f57bb78965e2,13,49),(0xaf9c14b7def7ac,13,53),(0x989412665eefd4,13,57),(0x11cebc5f962214,14,20),(0x91509aa8cddf3c,14,36),(0x1476907062cf1a,14,52),(0x330fba3de2c8ba,14,56),(0xb45016a50747a,15,55),(0x3098e8f0d4f984,16,24),(0x2d869e3460b6f8,16,47),(0x4b4cbad7e20ae8,16,51),(0x9b7ffbb0044a8,18,24),(0x1b0e1ec08d53f8,18,47),(0x22fe2e244bb54,20,25),(0x187d1c4bf80f00,20,47),(0x1c98f6bebed790,21,44),(0x822664e5c0876,21,52),(0x1b6ca373853524,22,35),(0x108a0e4fa8c12,22,38),(0x625ab8a1d7e670,22,44),(0x5e722a54d0ebf8,22,53),(0x3d11e280a4d948,23,24),(0x7bbed202e348b0,23,35),(0x89475c0bf0bb3e,23,47),(0x78056a98be84,24,31),(0x576dcb88ab536,24,40),(0x75c3412eb5bb4,24,41),(0x5678a415932d48,24,44),(0x5db4bed09d8c34,24,53),(0x1a8040e01e950e,24,55),(0xf237f32af3bfe,24,57),(0x22fe2e244bb54,25,25),(0x1c1f2eb08934af0,25,34),(0x58179d9ceab8c,25,39),(0x2c1a7110847ee,25,41),(0x5d05eba6bbcd22,25,55),(0x1476907062cf1a,25,57),(0x4080df9882e8b0,26,57),(0xaa7ad8f743a576,29,47),(0x27d1b3224dfc14,29,51),(0x61f1e975688f3c,31,35),(0x77219a0c118c32,31,47),(0x271fb928b83a4b8,32,34),(0x1b4a27a15a88f44,32,36),(0x30353319e121f0,32,52),(0x544b8078901a94,32,53),(0xa45b5feddfce18,32,55),(0x36a5e6ba5f8caa,33,57),(0xa526c212fa1f18,34,45),(0x1d7bc1a60b29886,34,51),(0xd4142f6c272c0,35,45),(0xb47f8b9e7eddea,35,53),(0x39b8e0cfce0c46,35,54),(0x3edbe08643d3d0,35,55),(0xf7a4226ba826fc,36,47),(0xec96c5b2c2dac,38,45),(0x3185bc1d6d485,38,55),(0x1278f22337a5eb,39,47),(0x3a58de18f550d,40,45),(0xacf0867d14b08,40,47),(0x4c97691b2d380,40,51),(0xb791543b000e,42,47),(0xe630b43cca8c91,44,45),(0x49e959eb781f45,46,53),(0x68507bb4960e31,51,51),(0x89e47f1ae7e822,51,55),(0x1af30c55d727f0,54,57)]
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
theorem conclusion : AffineWireTree.Solves t4048 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4048

namespace W113Vega13.C00.N4050
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4050
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4050.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x21659a205e65434aea,0x101001010021,[.raw 2 0x377ddfd 8 0x137020139020c04]⟩,⟨2,0x1ce2ed7564a620b1386,0x110101010002,[.raw 2 0x35dddff 21 0x12f020a3705360f35021f02190216021402101411]⟩,⟨2,0x142474aaaa3d0156cbc,0x110201010001,[.raw 2 0x35fddfd 25 0x12f020539233705361435053301273224021908180c142d15]⟩,⟨2,0x11dfc14f859dd7d7e4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2571da5f341f6454e10,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1f325e20ee1566b359e,0x101001010012,[.raw 2 0x377ddf7 12 0x1370201390135012f020c08]⟩,⟨2,0x18b2125f6a9c68af72,0x1101001010021,[.raw 2 0x177ddfd 6 0x13002013902]⟩,⟨2,0x117e2ddb6561d8388aa,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩,⟨2,0x778be914ff5e147f44,0x1110010001112,[.raw 2 0x15f7f57 14 0x133020139013701350134012f0a]⟩,⟨2,0xd0cfd5293e4d16d98,0x1001010100211,[.raw 2 0x1f777f5 6 0x13802013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4050.length) := [(0x1d9297c9d16867b1fa0,3,13),(0xcb8fdef36e7a35d72c,3,15),(0x2e0bc4597529e9d888,13,23),(0x207e16cb3b3e71e60e4,13,31),(0x65ebfcf08a676e455fc,13,53),(0x2d03ea576ee728b99c4,13,55),(0x2b40e662036851a034,14,25),(0x374cc598cb1a805916c,14,45),(0xd24224c5f5426a96b8,15,45),(0x28c9f9da4942f085a0,15,53),(0x2294fd634641b6874fa,16,47),(0x621fcc7807f69a078,17,45),(0x55e4bc8b36c472ba64,18,25),(0x271208e578e69cd933c,18,35),(0x9f71cfa4e501f53f54,18,47),(0x1e51588af22b0f813c4,18,58),(0x4b45e7ed9ace9b7ed9a,20,44),(0xc12e8105b2a8b268f4,20,52),(0x218c033569ced877dc,20,53),(0x4b0649d3c66c92077e,21,44),(0x9002afe98567cc010,21,53),(0x61df63324cbe73bd7a4,22,35),(0x3024655c6c39f2435e,22,39),(0x2490c7add2f861d96,22,40),(0x1b84bc21295d1a4fb14,22,44),(0xabf500e194adcbea06,22,47),(0x15f15cb4befe32a2cd0,22,52),(0x41c13c5d54cebcb79e0,22,53),(0x11fc93d31f523bfd710,23,24),(0x156e79727e9745ccb8,23,25),(0x8d52b8589d6722d99a,23,58),(0x6a89316023d039fbc4,24,25),(0x16426749153f97e246,24,39),(0x175a78e78ddf1ee76c8,24,49),(0x6a89316023d039fbc4,25,25),(0x11acbb232d7fa11502,25,38),(0x118f875ba4433fa6f0,25,39),(0x140a8c43f3d632e72e,25,40),(0x7ba88fb4618b80dbe,25,42),(0xfc753688eff10a2414,25,48),(0x202d263f37ccb738e6e,25,52),(0x21292b9432eed82ef28,25,55),(0x180f4985b6ca3be9b30,26,35),(0x8f5213290e1727d34f4,26,36),(0x775b19c9e365f8e586,27,52),(0x282a73892d586e2fe52,28,47),(0x27fd6561d2c057eea6c,29,36),(0x5cf18eeca9b8d229f0,29,45),(0xd0b9e0577f7b301cfa,30,57),(0x33409a6a7a5e03bdad4,31,35),(0x21b452438f3ee1284c2,31,47),(0xc17d48abe9934dee72,31,58),(0xb72c74af415c0bf2cf0,32,36),(0x1240465cb89ce7be7bc,32,43),(0x78583e57f40dbfa5f5a,32,53),(0x698fac4f00950e01688,32,55),(0x3c64453b02e16273f16,32,57),(0x198496dc8a9eb80c6a,33,45),(0x12c82bb75249ab7c3030,35,43),(0x2218a9921fdb7a80de,36,38),(0x9d9fb87fffafa9c318,36,41),(0x522bf9d2ebbf7b1eb6,36,42),(0x1d7fbb02d3d52f2a66,38,51),(0x7fc1000376e9d8d3c2,39,54),(0x3bbd547bedcb6569b8,39,57),(0xeccaa1260fc8f0cd21,39,58),(0x219122459d62bf2f79,40,47),(0x18af8195dc2ca4779c,40,51),(0x21082cfb832b184af7,40,54),(0x224fea960fa2907eba,40,55),(0x1c994b62e6abc134c3,40,57),(0x7f43a255539c410ed8,40,58),(0x31d1be9b3dbbcc3a8e,41,47),(0x3bfd9a6aaecf4305eb,42,45),(0x1780b764643179f9e8a,43,51),(0x4bb61e6c0f391c55299,43,54),(0x2f5b33cd20a02e6a813,48,51),(0x40bae779bc255cd04a9,51,51),(0x3f92c588d6cf3e8eddc,53,57),(0xc759b954519e45500,54,55)]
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
theorem conclusion : AffineWireTree.Solves t4050 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4050

namespace W113Vega13.C00.N4051
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4051
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4051.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x34b6f7da1a27bb658,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2f0950a362b3b9f4,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02013a020a020606]⟩,⟨2,0x64a470015a7eb81c,0x101001010021,[.raw 2 0x377ddfd 8 0x137020139020c04]⟩,⟨2,0x64bc4e643c534c64,0x110101010002,[.raw 2 0x35dddff 24 0x12f02373a19383735372d01270a1f2a1a0a160a1201b913]⟩,⟨2,0x521f69ba0e058f4,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013802]⟩,⟨2,0x176fd68ccd89b845c,0x210101010001,[.raw 2 0x3ddddfd 27 0x12f027d3a01c83701c8337d2b0d270226019623141a3c1802c513]⟩,⟨2,0x702c6c39f34b1a64,0x110201000011,[.raw 2 0x35fdff5 26 0x13a012f012d06012a01290128012701261421141a461801af11]⟩,⟨2,0x227951508a0ec0b4,0x110101000012,[.raw 2 0x35ddff7 23 0x13a012f012d060a35052e0220021a02190218020d0f0f]⟩,⟨2,0x54ce2b10462d4f34,0x1001210110001,[.raw 2 0x1f775fd 22 0x5a3a412f322e012a02290a192e180a17018c11012d02]⟩,⟨2,0x49ea58262b1f425c,0x101001010012,[.raw 2 0x377ddf7 12 0x1370201390135012f020c08]⟩,⟨2,0x19ff92416b4c8fbc,0x1110010001112,[.raw 2 0x15f7f57 14 0x133020139013701350134012f0a]⟩,⟨2,0x54d1b812315bba90,0x1001010101112,[.raw 2 0x1f77757 24 0x373a19383735372d01270a1f2a1a0a160a1201b913012f02]⟩,⟨2,0x43aaca10cc575824,0x1110010001121,[.raw 2 0x15f7f5d 10 0x1330201390137013406]⟩,⟨2,0x15831e7afe5709e02,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013a020404]⟩,⟨2,0xdd751f77fe81fe6e,0x110201001110,[.raw 2 0x35fdf57 22 0x12d025a3a412f322e012a02290a192e180a17018c11]⟩,⟨2,0x85b7ed1b950308,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩,⟨2,0x1b669851d54b3b10,0x1210010001111,[.raw 2 0x1df7f55 10 0x133020134012c012b06]⟩,⟨2,0x6c6d95b06b6549c0,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13a02012a012901280127012614214620141a01af11]⟩,⟨2,0x98a5bca78407bda0,0x1001011200011,[.raw 2 0x1f75ff5 10 0x13a020604012b020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4051.length) := [(0xf5c67b3abce046f4,2,39),(0x1375c4d16e362d9b0,3,38),(0x521f69ba0e058f4,3,40),(0xc0a2016e0240fab8,4,39),(0x477848241fad0d7c,4,40),(0x1b23b20520adb5b8,10,39),(0x3f44cdf9daf8ff2c,10,40),(0x4d6c1758a46ed368,13,13),(0x26e68254862fd680,13,14),(0xc32cfb7463356ee8,13,23),(0xda07cd33d5709988,13,31),(0xcc09086cb3c09c,13,40),(0xf11ad196b04f20e8,13,48),(0x1aae83b3fd713da6c,13,55),(0xdd0bc219191f2998,14,24),(0xb05e604dff1bed58,14,29),(0x12c7b77d7b6952488,14,36),(0x3ec319c2e4557d808,14,58),(0xdcc93d781a0a9df0,15,24),(0x17335ecf38a6ff490,15,55),(0x2f4936f996f5d540,16,51),(0x6a9f187fe0bea884,17,47),(0xa99c56208c5a9e68,18,24),(0x16bffc35e22167578,18,51),(0x8a15677bd40c9ca0,20,45),(0x1d8aa58470e806cc,21,39),(0x5d9b4424657ad69c,21,47),(0xdc89cce7f284f234,21,58),(0x127eeebcb3d87478,22,38),(0xf3f19b77a87e4860,22,44),(0x3447d9bbf87fdbacc,22,53),(0x30eb097742b4145bc,23,47),(0x3592f4567e74fd38,23,55),(0x32fe55c0bc5d0e130,24,35),(0x318880296e49942e,24,38),(0x614d4493d997de2a,24,39),(0x2a48d7233e1e2ae0,24,40),(0x1a0d4cc18dc926d40,24,43),(0x7f1b1fc794740f89a,24,58),(0x4c424600051cc2c,25,38),(0x16bffc35e22167578,25,52),(0xd3459599530c2948,25,55),(0x568bba320b30a1c34,25,58),(0x22188c0b01df72dc8,26,43),(0x5fa404716e720690,26,53),(0x2e98048ca3f291f8,27,47),(0x1989f2c845797dfb0,29,45),(0x1465bbe6b1bed26e0,32,32),(0x731e921c99d560234,32,43),(0x1b446e1ac6a7d8904,32,49),(0xc677f0aad8a87d2c,32,52),(0x23eb7be640659efa4,32,57),(0xd97a3cf0c403d58c4,32,58),(0x1040715236faae642,33,47),(0xf49742761b88e0ea,38,47),(0xd376ce5d32563666,39,45),(0x5b9a8ca5b09dbe61,39,47),(0x311f16440472e094,39,51),(0x540781245d928e62,40,45),(0x1a46e8277a70ccaa,40,55),(0x2267b1683d3d2067,42,45),(0x30ca509d0ec96fbf6,46,53),(0x24bf46ffa51c6946a,48,55),(0x5c25d2f60ce4f41d2,51,51),(0x9611b1e017fe385e,53,57),(0x1420af87103719142,54,55)]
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
theorem conclusion : AffineWireTree.Solves t4051 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4051

namespace W113Vega13.C00.N4053
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4053
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4053.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x6b18114e060b13567a,0x110101010002,[.raw 2 0x35dddff 8 0x12f020135020104]⟩,⟨2,0xbd554db53d986c6754,0x110101012000,[.raw 2 0x35dddff 8 0x138020135020104]⟩,⟨2,0x43d57c69e61595de36,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370130012b06012c02]⟩,⟨2,0x27c7ac7a87640f04ae,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702013002]⟩,⟨2,0x2b0feb73399fea8fd6,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370130012c06]⟩,⟨2,0x8727430a42f4c27b3e,0x110102001110,[.raw 2 0x35dff57 27 0x12d020a3805370f3505340f2f052c052b0a230c190418040e1e17]⟩,⟨2,0x7b9d088cce7b4c8fe,0x210110101100,[.raw 2 0x3dd775f 10 0x137012c012b06013002]⟩,⟨2,0x65576a0ccc4b9ba0c8,0x2101001010011,[.raw 2 0x377ddf5 6 0x13002013702]⟩,⟨2,0x3f1811e3a909f20a0e,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x130020137012c012b06]⟩,⟨2,0x167b634aefd58b2b08,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201370130012b06]⟩,⟨2,0x5e750ce22f7714ce40,0x1001010101112,[.raw 2 0x1f77757 8 0x135020104012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4053.length) := [(0x81f4a1810e6863df16,2,39),(0x25193ecebbe0e84008,3,14),(0x40933f3b56c5920878,13,25),(0x39a44f56aa1f57e2140,13,36),(0x87290cf62f49589e32,13,44),(0x1d852310df9ad1f4e08,13,48),(0x1d13a5735855ffac246,13,53),(0x114187075ad899a354,14,25),(0x4ff8a33de7ed9da16c,14,29),(0xe1a82cea9df28bb0c8,14,44),(0xebb6191c15c19d15e4,14,45),(0x2e54618997f5a783e8,14,48),(0x18d5ffff5fa59862828,14,54),(0x15af69bbf526c5c40d8,15,36),(0x6b091803cf2eec072e,15,43),(0x195f6f9287777c15a0e,15,53),(0xace8db0eca390cf37c,17,43),(0x4a1c23abd1fadae7cc,17,56),(0x20c86cf8033b56b6de,18,43),(0x42e0ca98ed61b752ac,20,20),(0x54f5043d4f0d7c6ffe,20,55),(0x1a7ca65c17da22e23e4,21,36),(0x95316951315d4a1dec,21,53),(0x5d9a20a803498bb53e,22,45),(0x1ea1b9dc1a3c2d83a66,22,53),(0x25e49bb015a7bfeca4,23,24),(0x43395e3531f033ea32,23,43),(0x807ac322ce89c18b38,23,47),(0xf5c0f7029184cb46e,23,56),(0x42363292625a783134,24,25),(0xaa98068b073f2178,24,30),(0x27c1d6461f6d4e3b5c,24,31),(0x26791488c3726d030,24,40),(0x1037cd748243b81e4,24,41),(0x48be08e4e8b690556,24,42),(0x309ec0cf614f2e95ea,24,47),(0x99077464c23cf6f8b0,25,37),(0x1a8e86dee1c320720,25,38),(0x20bc8fb0e9902f960fc,25,43),(0x1d51e6da5c594e3e592,25,44),(0x8e08f908f462c0ac66,25,52),(0x1690c1b382006dade4c,26,43),(0xcb3a8593cbbd9209ac,26,48),(0x1176401905295bb6c,26,53),(0x1d3ea2fc2c3111e888c,27,44),(0x5270d6403c9189a150,29,31),(0x4a89b3e7baaaa2ede,29,42),(0xe697938e802fe266de,29,47),(0x1e9f4a5a0f73f82f7a,29,50),(0xeec5ba15c25ecac7f4,29,52),(0x13bdd8886d3cbf87546,29,53),(0xbdd11f1a3eafa77ac2,29,55),(0x106b0729447ea381f80,29,56),(0x37ad84c0c0202eff1c,31,34),(0x6357630e5e234bce6a,31,43),(0x5db847c31df6c67c96,31,47),(0x9b595c0859cfe1bea0,31,56),(0x35ae6138f619235b670,32,36),(0x35cd9c6766d2ec6630,32,43),(0xeeb8791bc5b1b00c26,32,44),(0xface5382bf16071bfe,32,48),(0x9c5959346427656274,32,53),(0x15a7aa1e38bb5d658e8,33,43),(0x22085b8a23fc13d35c,33,56),(0x4f92f40bb1de9f8220,35,39),(0x142b19dff0f8e089be,36,38),(0x3165f0715998ef412c8,36,46),(0x1dac78ed9b4f519bf7,38,44),(0x223c771f5ca611fc95,38,56),(0x269c470a9a7502298d,39,46),(0xa276f1abc48ddc745,39,54),(0x1dcefc81375169336b,39,56),(0xcc75aee57eb4633b2,42,43),(0x10dce04820aff22bd8,42,54),(0x13aebcd02e4819b4e3b,43,43),(0x41dc55092ac47363a9,46,48),(0x18a837454e5969541d4,46,53),(0x1307c1bb29eaacfbf79,48,48),(0x21bece786adf2262cc6,52,52),(0x1a64a37fb034225498b,53,54),(0x7f967ea041c628cf7,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4053 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4053

namespace W113Vega13.C00.N4056
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4056
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4056.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x6c6ca4aad7fc5c2ae,0x110101010002,[.raw 2 0x35dddff 8 0x12f020135020104]⟩,⟨2,0x1fb32aa167a96d06a,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013802]⟩,⟨2,0x3c559839e4d01320e,0x110101000210,[.raw 2 0x35ddff7 19 0x139020a35052e0220021a02190218020d0f0f]⟩,⟨2,0x20b24802d25d2af9c,0x110102000110,[.raw 2 0x35dffd7 21 0x13902053a0a35052f052c02200619021814030f11]⟩,⟨2,0x3c22fe0a3fdbeb0a,0x110102001110,[.raw 2 0x35dff57 21 0x12d02053a05390a350a2f052c0a23061904180f11]⟩,⟨2,0xf532544d971a15f6,0x1001010111201,[.raw 2 0x1f7757d 19 0xa35052e0220021a02190218020d0f0f013902]⟩,⟨2,0x70d99da024488940,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩,⟨2,0x1f69caa002090dd28,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,0x10c8e146393677d38,0x111011000021,[.raw 2 0x3575ffd 6 0x12c02013602]⟩,⟨2,0x14235d2a135de950,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x39fcf2971c729a66,0x1001010101112,[.raw 2 0x1f77757 8 0x135020104012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4056.length) := [(0x1a27dc1c0ff81f2b0,3,38),(0x2cc97540034e443750,10,53),(0x2717d50efac0eaf9d8,13,36),(0xc65a040c4c4e368,13,39),(0x2612c4be9ba49faf0,13,43),(0x4b3b76c7598f6077c,13,44),(0xe890387d498f0771c,13,48),(0xe28539cc098f0b4f8,13,53),(0x5ae9a72ae7c9d3a50,14,34),(0x423ccc0b145c160f0,14,57),(0x2b5015376237c06dc,16,24),(0x287940ae5e623412e,16,58),(0x1a8407d92595a988c,18,24),(0x23a918fceed438c48,18,57),(0x4a86970a0ba33919a,18,58),(0x8730422e3c439aa4,19,24),(0x111fe2f84ec4aa6634,20,35),(0x1bf7979d51ca5448e,20,58),(0x13ee952a608c5d238,21,44),(0x3afde027350f18fa4,22,44),(0x7d7b74be4f745aee8,22,51),(0x306510b711d0f0520,22,53),(0x261ddf9e084dd4320,24,24),(0x477b0030bc9cd4c28,24,29),(0xc13abd7444dfb721c,24,36),(0x9f690f19d65ab8ca,24,39),(0xe5edd42ddd779a4,24,41),(0x1d57386c667803474,24,48),(0x60ef6269d96f168d6,24,52),(0x1419c7aae69ba37074,25,34),(0xa2ef40231d0da42c,25,44),(0xb3fad1e33e1ec5b0,25,48),(0x3b571cbcbcdd7f1e2,25,52),(0x10075d6347b206e8ee,26,43),(0x9e4fc824e62aeb8b6,26,48),(0x66dfbb3b31c93ac72,27,57),(0x57ed54678accdef00,29,44),(0x8514aa98b6756d9e4,29,47),(0x2d75970ca6b4b194e,29,53),(0x295e54fad0f3fa1f4,29,57),(0xf6595f5e63f084fa0,29,58),(0x609a3a7c2dbf6c464,31,58),(0x16759ff0717700c88c,32,34),(0x2c813b300186c71258,32,36),(0x9bd6055dc9c208c6c,32,44),(0x8d30c4b3d1e34bd0c,32,48),(0x2ad8b824a02760d0e,32,49),(0x3f6c3c9c3dc00618,33,43),(0x485d0ff479635452,33,44),(0x2ce7a1547b5e4289dc,34,47),(0x380ddc68ba15fceedc,34,53),(0x4db802eb91852abd8,35,36),(0x46afc108a400a5690,35,39),(0x184f51d0181b901fac,35,45),(0x3a99846dcc34319f36,35,48),(0x20cda377d94750bc3c,35,54),(0x62235026a0d756d6e,36,46),(0x2047034cc5f3c65ba4,36,47),(0x1df5bc22fbb3a39f48,36,58),(0x8c8eec6a3c06626b,38,53),(0xf13009170ea81754,39,46),(0xdf42292c9b7206a6,39,47),(0xefd34fef2d8fa15d,39,57),(0xbbba5f326ba22655,39,58),(0xc2aceb73a6fd02e9,41,44),(0xb668596931e10af1,42,57),(0x155d3d4a74857b237c,43,46),(0xfdd9fdb24f430459a,43,47),(0xda3a8104a0446344b,45,52),(0x620b062d13b056e19,45,57),(0x40110776a4197570b,45,58),(0x1bb5175bfb0f7f2f6c,47,52),(0x215a34bcbe206fae73,47,53),(0x1b3ec0177b8bae1ea,48,57),(0x2f39ce807f798f16e,52,53),(0x46ecb9663467de361,54,58)]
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
theorem conclusion : AffineWireTree.Solves t4056 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4056

namespace W113Vega13.C00.N4059
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4059
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4059.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1a92890f2dede52aa8a,0x2101001010011,[.raw 2 0x377ddf5 6 0x13002013702]⟩,⟨2,0x1e947297130b62c8fe0,0x110101010002,[.raw 2 0x35dddff 23 0x12f020a3c0a3805360f35021f02190216021402101e13]⟩,⟨2,0x17db78b951878099dc6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1a98e295d839b950d60,0x110101000210,[.raw 2 0x35ddff7 19 0x139020a35052e0220021a02190218020d0f0f]⟩,⟨2,0x99f45dcbe79a9bb7f4,0x1010210101100,[.raw 2 0x1df775f 38 0x1370201c83c01af3b01e13a0196393234029330642c322b0429012704d824781d5a1805bc1b]⟩,⟨2,0x8cadbd0b5e2de1fd28,0x1001010111201,[.raw 2 0x1f7757d 19 0xa35052e0220021a02190218020d0f0f013902]⟩,⟨2,0x406e88a3f833d44f20,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x82b899186fcefef4f4,0x1110010001112,[.raw 2 0x15f7f57 10 0x13302013a0131012f06]⟩,⟨2,0x38a15cc7ffa6034644,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩,⟨2,0x133dcc381cbdc25b62,0x1001010101112,[.raw 2 0x1f77757 23 0xa3c0a3805360f35021f02190216021402101e13012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4059.length) := [(0xeb3d0587b5d9c54fa,3,38),(0x803d16b6f01294c978,4,39),(0x955141884d74dde650,13,23),(0x12a24a2e510267e210c,13,31),(0x242999fe1e9b099f2,13,39),(0x632d46c717321bc942,13,53),(0x1ab30f028b7d365227e,13,59),(0x142a26828bde08f11e,13,60),(0x51fa20fc423863960e,14,48),(0x260ae35333ec35a0548,14,60),(0x335592e2817a3877448,15,53),(0x45704bf0807543b38c8,16,35),(0x23a4c518071223e9764,16,51),(0xd8ba10dcdefbd55ede,16,57),(0x2932c41ffedc9337ec,16,60),(0x20b2d222f661a5a684,18,35),(0x5fb1a2170ece0212da,18,46),(0x100fe4ca0576e564228,18,57),(0x175f333a83656b6b732,18,60),(0x28afc612e61b0e261cc,19,35),(0x18f095c4f6babc9b8bc,19,47),(0xaa2661185795f5db88,19,60),(0x1962b3922214d715fc0,20,53),(0x5768349fd1669c56668,20,55),(0xd24dc5946611c5b588,22,24),(0x6a043ea5d4dcb605d7e,22,44),(0x169126b30e82a568ada,22,53),(0xb72df600b6012b5b90,22,55),(0x3145ac2638a907d2460,24,34),(0x391cc9c11d19950760,24,40),(0x360b642a0c8c48bed0,24,41),(0xe6922affaf6cce890,24,42),(0x81683163b8d7c2ee3a,24,52),(0x508a2accf640c962e80,25,34),(0x4b499c96e45890df78,25,39),(0x65f08bd7f75173798,25,40),(0xc8045f86b9be6db92,25,41),(0xbb4c2bbb3e66017262,25,44),(0x2676a31068bb9de733a,25,48),(0x6411bae8d87384c67c,26,34),(0x15a6800628dc0cfad18,26,35),(0x1a6b1df33420d28670a,26,43),(0x32ab740f24dc57fdeb2,26,48),(0x2a72e80d89f71be76e2,26,53),(0x1d99da671426b09392,28,60),(0x8852adc2b2a5aa9c6a,29,47),(0x1649b3a5388818775ec,29,53),(0xf5bef0e9ad5ef5b89c,30,35),(0xd3ad318c4f66d1a4bc,30,60),(0x1ed43ae3e6395edac2a,31,47),(0x68c0a685b20deea38,31,57),(0x72611ab0f4babb9b474,32,34),(0xa11cb7ee080189ef244,32,36),(0x66f18ef03cd3ca2fa0,32,43),(0x1cae5f447c995e19d60,32,58),(0xf5bef0e9ad5ef5b89c,32,59),(0x571e81d0872bf0a74de,32,60),(0xcc7b81f89c91f61f30,33,44),(0x13f07710a3383f2b7e,35,39),(0x1c7243fd900fd75bd3c,35,58),(0x5c3b50ec084d8d2ef6,38,45),(0x1edac15b7baa78e623,38,55),(0x50e37e396fc13fd212,39,47),(0x27c56425fd8fce771,39,51),(0xc8a0d40dbb3cb0e256,39,57),(0x6c071f65da71a3a0e5,39,60),(0x17e95a1d86c673a698,40,46),(0x1dad9fac7d4f35b65d,40,47),(0x2b04909bfba4354a93,40,57),(0xaa94e1a9560abc171f,41,47),(0xfe2e84e3f724088b1,41,53),(0x4c11777c4e8bca9b7d,41,60),(0x28ffcd5f7d6c4477be,42,47),(0x593ae8fc699ca2fd71,42,57),(0x977b7962668e551601,43,46),(0xd5c409a1b8493e7c26,43,51),(0x33f0ef8029c4ea352fb,48,51),(0x20fae1101fefdb49bd1,51,51),(0x26e735d27bd87ff0d4a,53,54)]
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
theorem conclusion : AffineWireTree.Solves t4059 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4059

namespace W113Vega13.C00.N4062
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4062
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4062.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3a50dcd3a8f358066,0x1020110101100,[.raw 2 0x1fd775f 6 0x13702013e02]⟩,⟨2,0x3d0b2dc857090c6ae,0x1000110121100,[.raw 2 0x1fd775f 6 0x13d02013e02]⟩,⟨2,0x5f8aadc3cd349e810,0x121001010011,[.raw 2 0x377ddf5 6 0x13e02013702]⟩,⟨2,0x21ac11d253ab745f8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x59a01487520eec9dc,0x110101010002,[.raw 2 0x35dddff 29 0x12f02143b233a1936233519330a3001270a240a190a1602141e035f19]⟩,⟨2,0x1842f6c79be72b79a,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013802]⟩,⟨2,0x7ca1f1dd2f269ba8a,0x110101000210,[.raw 2 0x35ddff7 19 0x139020a35052e0220021a02190218020d0f0f]⟩,⟨2,0xcda474fe27d6c20e,0x1110010001112,[.raw 2 0x15f7f57 10 0x13302013a0131012f06]⟩,⟨2,0x25af7367a4b2a2ba0,0x1001010111201,[.raw 2 0x1f7757d 19 0xa35052e0220021a02190218020d0f0f013902]⟩,⟨2,0x20246d4a8192fa978,0x111021000011,[.raw 2 0x357dff5 6 0x12c02013d02]⟩,⟨2,0x131758d265186a2fc,0x1001010101112,[.raw 2 0x1f77757 29 0x143b233a1936233519330a3001270a240a190a1602141e035f19012f02]⟩,⟨2,0x383cd6aaaba829730,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩,⟨2,0x4acaa09bd3bc22d8,0x201101110000,[.raw 2 0x3f5d5ff 10 0x134012c012b06013302]⟩,⟨2,0x3a857d2e73f1dee6,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13402013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4062.length) := [(0x2eec83d462b3b3798,3,22),(0x48107b3589e0f4ee8,3,38),(0x1c79ec8738bb01b14,3,40),(0x632d00bce9d69566,3,41),(0x83e5c8cfb4e11228,13,25),(0x3c5c8eae8e641f37e,13,43),(0x197eab1a1089f56a8,13,44),(0x4b6e04554ddd18004,13,48),(0x229deb73c1439ff8c,13,51),(0x710425ccc68473246,13,58),(0x3a9e6a0edfa5d6764,14,25),(0x27be721d398c7bfc6,14,54),(0xa1168eb3cc2d6eed0,16,32),(0xbe7aa0f7db32202f8,16,35),(0x413dc5b3be5b704b0,16,51),(0x1546f1b5ffcf73b194,16,53),(0x3d2e4bdf402aa0e78,18,24),(0x4f0697e76a8804c0,18,25),(0x4a3de691e29d59ecc,18,47),(0x1512ccbe10232f162,18,57),(0x31784fb95e5fbac14,19,35),(0x5cbfffeb500ad52b6,19,47),(0x9120e6365ee3bde8c,20,53),(0x683817b559071651c,22,35),(0xd5e741bae4eea285e,22,44),(0x2c890ea8417d08d2e,22,58),(0x4577a96c599f07b4,23,24),(0x17d0e17e1a235e65c,24,24),(0x3805489a87c60c486,24,52),(0xb90d91bba719b8112,24,53),(0xde786636a4b210694,24,58),(0xc77113275a28c9a4,25,26),(0x4f0697e76a8804c0,25,27),(0x3aebad3ec3b2ee9c,25,28),(0x8009fea605a4e03c,25,29),(0x152bccde06ba6a988,25,39),(0x1c59f278f76fd1d8,25,40),(0x15347b40eb2c844,25,42),(0x1a5bd99dcfbbd43730,26,35),(0x985a148a8d7c44fe8,26,43),(0x120efe675d44ee00ac,26,48),(0xd0202dc62e52c7d2,29,62),(0x106817a8e9e7a76a2,30,53),(0x1dca5aacb818f5590,31,35),(0x6750fb6fe1fcc31fc,31,47),(0x57034581a050408aa,31,60),(0x18ca643ac4dc0399e0,32,36),(0x6131d6d68673c4858,32,48),(0x825f2bd1293bfbcbe,32,58),(0x6e81aed3949e294dc,32,59),(0x269094c592d963ac4,33,43),(0x4d2c4afb4d2cddd68,33,44),(0x11bdf81d6233b7ef6,35,39),(0x12a154f63d2e20214,35,42),(0x91abc142a9b9bb45,38,45),(0x414dad51794412f2,38,51),(0x24fc311737b96500e,39,45),(0x16420af3c06ada486,39,47),(0xf6653e00cd94e923,39,51),(0x29cba1fff9982bb5f,39,57),(0x60c99e57228cbfd,40,45),(0x55f47e7c8a73382a,40,47),(0x9a39729ae0a6a461,40,61),(0x148ce27f4a495376e,42,47),(0x241b90bdebb4ba94,42,53),(0x1ede9356659d21db0,43,46),(0x28387cc78c152fc74,44,62),(0x3726c07a0e71fe3b8,47,59),(0x22ab7c389eac941aab,51,51),(0x417d109fd89175ac5,52,57),(0x57fed4a65d224555a,53,60),(0x8f36bd0a04a422ab1,58,62),(0x417e01f1b33ba68c3a,59,62)]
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
theorem conclusion : AffineWireTree.Solves t4062 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4062

namespace W113Vega13.C00.N4063
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4063.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3ab8e49d01ad210e2,0x2000110101100,[.raw 2 0x3fd775f 8 0x13e020130020a04]⟩,⟨2,0x636c7d326275be26,0x110201010011,[.raw 2 0x35fddf5 12 0x136012f012c06013e020904]⟩,⟨2,0x453c84f57ad310aa,0x2111001010011,[.raw 2 0x357ddf5 8 0x130020a04013e02]⟩,⟨2,0x2355ed3b1c9c1b7ba,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x102bd94bb12476558,0x1001010101112,[.raw 2 0x1f77757 30 0x373e193b373a19331e30192d0127141a0a1920160a120a0301a019012f02]⟩,⟨2,0x292fe82db384ad38,0x1001210100110,[.raw 2 0x1f777d7 38 0x1fa3e193c01af3a01af3901af30032902276422281d141946183c14140d02f71b012f020304]⟩,⟨2,0xe3eb0181b00932e4,0x1001010100112,[.raw 2 0x1f777d7 8 0x13802012f020304]⟩,⟨2,0x1419f8510c1958858,0x110201010001,[.raw 2 0x35fddfd 29 0x12f021e3e193b193a1e361930142c0127041f04190a18141404105a19]⟩,⟨2,0x268d3cf27d22a8e8,0x110201011001,[.raw 2 0x35fdd7d 38 0x12f02030401fa3e193c01af3a01af3901af30032902276422281d141946183c14140d02f71b]⟩,⟨2,0x712a6fc992886fa0,0x110101010002,[.raw 2 0x35dddff 30 0x12f02373e193b373a19331e30192d0127141a0a1920160a120a0301a019]⟩,⟨2,0x716f1be59dee80ca,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013802]⟩,⟨2,0x10e315f03c74f280,0x110201000110,[.raw 2 0x35fdfd7 25 0x139020a3e053b052f0a22021d021902180216020d0a030a15]⟩,⟨2,0x146e19e1e005f5600,0x110101000210,[.raw 2 0x35ddff7 19 0x139020a35052e0220021a02190218020d0f0f]⟩,⟨2,0x6ff8ae8789461356,0x1001010101102,[.raw 2 0x1f7775f 10 0x135020136012f012c06]⟩,⟨2,0x7f573622042f5854,0x1001210111001,[.raw 2 0x1f7757d 25 0xa3e053b052f0a22021d021902180216020d0a030a15013902]⟩,⟨2,0xe04e26106fff68cc,0x111021000011,[.raw 2 0x357dff5 6 0x12c02013d02]⟩,⟨2,0x5b83ba9343778a38,0x1001210110001,[.raw 2 0x1f775fd 21 0xa3e0535052f0a22041d02190218020d0a11012d02]⟩,⟨2,0xbda41aeaba73fad8,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4063.length) := [(0x21badfb72e2d77f0a,3,38),(0x5766622a7ed02b9a,3,41),(0x24d67d6340a574c4,13,39),(0x3327bf3b8ee727896,13,44),(0x3662fe207a7a19c92,13,48),(0x4b03d2cf5ffa946ba,13,51),(0x36d03932235fda08,14,22),(0xce4bf61e16ec5438,14,35),(0x2aaa50574fa03e8c,14,48),(0x1f3688d3a42762ba6,14,51),(0x8d64416234e6bbf2,15,53),(0x26663c60b3bcff73c,16,32),(0xf4649f9743419d2,16,46),(0x5252f010ff851bdc,17,25),(0x56e042f7c82200da,18,24),(0x5e5e3ea608cf6288,18,46),(0x1870665b6ea97286e,19,24),(0xa4bf5fd91e452250,19,32),(0x5e5e3ea608cf6288,19,57),(0x14ce91a7909295184,20,24),(0x89088efd586fa114,21,44),(0x15a728385f2d21c56,21,62),(0x5b88843f18f84034,22,31),(0x48034189295229a4,22,32),(0x24656acfa8d67a4a2,22,44),(0xceabdfedbb754f50,22,51),(0x1dac784cdda8d8832,22,53),(0x507c796d6678ce60c,22,62),(0x225cb492ce8bc5ec,24,24),(0x2f450ee55d5182f02,24,34),(0x31d5509b76b94ded,24,39),(0x8762bdbd70dfa10,24,41),(0x153ea6024741fb859,24,52),(0x5a04cc7332a1f3d05,24,58),(0x911768daa7dcc36cf,24,62),(0xebb0b8ad3e778b34,25,25),(0x298bd33deb1b7804c,25,29),(0x3dc6ac259b8adda8,25,32),(0x45c52d3971f79ad0,25,38),(0x19977578e2723df6,25,52),(0x5296b9734eab51bc,26,26),(0x12d5261bbf129a3fa8,26,35),(0x1af1f87ef3496822,26,43),(0x3898a363e54a3a7ac,26,48),(0x50017c86fab13f29a,26,51),(0x18df81a264a773ea,32,39),(0x1514f77abfefd7d0c,32,48),(0x28ecfa8a4c1daf04c,32,58),(0x32bddbc62923feae0,33,35),(0x911c790e88b8b682,33,43),(0x298202343b7d57c16,33,45),(0x53b8d18f35b3ea00,33,48),(0x53b8d18f35b3ea00,33,58),(0x45246d968be479fbc,33,62),(0x86be989907926c78,35,38),(0xab967de4ad02fd62,35,39),(0x10ee4f4a25b41bac2,35,42),(0x24de907ee2d19f76,38,53),(0x723cdbca8ebc3a25,39,45),(0x6c0da94f8eab961c,40,46),(0x48af601d1798b9a8,40,47),(0xcf8e0937e305d25a,41,53),(0x954bb175bdee2a3,42,53),(0xaaad0eb3a6fbd9d7,42,57),(0x31b486f9d7b9ebe13,43,46),(0x187aa5c6526c3166a,47,59)]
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
theorem conclusion : AffineWireTree.Solves t4063 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4063

namespace W113Vega13.C00.N4064
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4064
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4064.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x225c94686a4db62,0x110101000210,[.raw 2 0x35ddff7 19 0x139020a35052e0220021a02190218020d0f0f]⟩,⟨2,0x884f13202e3e4ec,0x211001000011,[.raw 2 0x3d7dff5 37 0x13d024b3c02933301af3003db2b042803270826039024501950180a100a0e02de0704bf1b]⟩,⟨2,0x423d224eb4178ca,0x112001000011,[.raw 2 0x35fdff5 22 0x13d02012a01290128012701261421141a461801af11]⟩,⟨2,0x1245538d3bfa8726,0x110100201100,[.raw 2 0x35dff5f 26 0x13d0137012b06012a01290128012701261421141a461901af11]⟩,⟨2,0x1cc300ebf5649c92,0x110100200100,[.raw 2 0x35dffdf 21 0x13d013c012b06012801270a210a1a181946033c0d]⟩,⟨2,0x8497058767874a8,0x121001010011,[.raw 2 0x377ddf5 8 0x13d020404013702]⟩,⟨2,0x1f9dc982fae31904,0x200100111100,[.raw 2 0x3fdf55f 15 0x12b02013c013301310130022c020b]⟩,⟨2,0x1a01364068426c62,0x110201001110,[.raw 2 0x35fdf57 34 0x12d0201a53d193c193a19353c3319305f2f022801f0247822061d30196e1801aa1b]⟩,⟨2,0x18e621ffc3806cc,0x1000110111120,[.raw 2 0x1fd755f 8 0x136020704013d02]⟩,⟨2,0x115fc51271573598,0x111001000021,[.raw 2 0x357dffd 8 0x13d020136020704]⟩,⟨2,0x1566ca57faef6d4a,0x110201000011,[.raw 2 0x35fdff5 24 0x13d022404012a01290128012701261421141a461801af11]⟩,⟨2,0x66600d6e4a7719c,0x110201001011,[.raw 2 0x35fdf75 21 0x13d0224020306053c052b021d02190418020e0a0d]⟩,⟨2,0x1d75a6b69eeae854,0x110101000012,[.raw 2 0x35ddff7 21 0x13d0224040a35052e0220021a02190218020d0f0f]⟩,⟨2,0x1baac0cb71411ac,0x110201010001,[.raw 2 0x35fddfd 27 0x12f022d3d0f3b193a19361933022746240a191c18061414034b17]⟩,⟨2,0x2f9fb3452b3cb70,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013802]⟩,⟨2,0x954f6fcb1a778b6,0x1002100111100,[.raw 2 0x1fdf55f 21 0xf3d0a3605350a340533052e022008181411012c02]⟩,⟨2,0x5734b2e4fe7a10,0x1001011210011,[.raw 2 0x1f75df5 26 0x12a01290128012701261421141a461901af11013d0137012b06]⟩,⟨2,0xc565d5328974fc0,0x1110010001112,[.raw 2 0x15f7f57 10 0x13302013a0131012f06]⟩,⟨2,0xa326d3f60b0e00,0x1001010111201,[.raw 2 0x1f7757d 19 0xa35052e0220021a02190218020d0f0f013902]⟩,⟨2,0x1176a375d2c9a29c,0x1001210110001,[.raw 2 0x1f775fd 34 0x1a53d193c193a19353c3319305f2f022801f0247822061d30196e1801aa1b012d02]⟩,⟨2,0x187f5b800340f20,0x1001010101112,[.raw 2 0x1f77757 32 0x2d3d193b1e3a32365f351e330127081f101a14190a1408100a0301aa1b012f02]⟩,⟨2,0xf953feeaaa2e5a,0x1001010100112,[.raw 2 0x1f777d7 8 0x13802012f020304]⟩,⟨2,0xa7ba4657a90204,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4064.length) := [(0x753f474e778fff4,14,46),(0xdb7abaf0f5ab5c0,14,51),(0x10f0095d15bbf324,14,54),(0x129f085c53af2224,15,51),(0xa068b0412942ff8,15,53),(0x2f01d1ed266d0988,16,32),(0xe14e3abe6f38f52,16,51),(0x12166632bb3a6b60,18,51),(0x112c96e2ab78528,19,25),(0x112c96e2ab78528,20,25),(0x5659090e41fc01c,20,32),(0x3be00cdf609674a0,20,35),(0x21f0f322c2b95a4,21,31),(0x533320771061c78,22,31),(0x12166632bb3a6b60,22,51),(0x22a8fe568278ee44,23,25),(0x4db64fdda10fed6,24,39),(0x847a4c553a2fdf0,24,40),(0x351cd5c28c30c9e4,24,52),(0x302eb4d583a5ce1a,24,53),(0x1df0066fb04b3a50,24,60),(0x1eee1bec99548f9c,25,25),(0x28421ded505e660,25,39),(0x14b5149cbedc9496,25,52),(0x1df0066fb04b3a50,26,48),(0x42acce271d2bb2c,26,51),(0x2461b8b7d08080d8,26,53),(0x16cdf818f608b75e,27,61),(0x6f01b8ac8d06eb4,28,32),(0x26d1a0cd1bc36ca8,28,35),(0x22fce6067d3f9650,28,47),(0x82899430a78218,29,32),(0x23066f8fd0f65e84,31,55),(0xba2635fa74efd0a,31,60),(0x44634cccf30a5a0,32,36),(0x2b6defd9ea9a9a96,32,43),(0x327b17da055f970,32,50),(0x4c731f64d265a1ec,32,54),(0x296cafd5016f4368,32,58),(0x3e657f2a23d33568,33,47),(0x23066f8fd0f65e84,33,48),(0x10e7bf87e3c5d636,33,57),(0x1ea1c7edead2eb4,38,46),(0x186ab4c1ddc7f0,38,47),(0x355c383f10511e4,38,53),(0x2687f22011e6d80,38,61),(0x78b5fbd69016bed,39,45),(0x931d0726acdaab8,39,47),(0x3d51c299e1a8da4,39,57),(0x113c7a3c980db974,40,47),(0x1c6e8a260d153a1,40,51),(0x4a1f15b5868192d,41,47),(0x5b673dd8451f681,41,53),(0x10fe6c918b3d9fd3,41,57),(0x272ee5fdf11a595,42,47),(0x282727e99420d31,42,51),(0x44db68903a22e58,42,53),(0x1f9a7999eaefce5,42,57),(0xe6b239971858e08,44,61),(0x38e3e55681d04ba0,51,51)]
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
theorem conclusion : AffineWireTree.Solves t4064 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4064

namespace W113Vega13.C00.N4065
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4065
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4065.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xfaf8a383631039d76a,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702013002]⟩,⟨2,0x60383ccd45398948580,0x110101000210,[.raw 2 0x35ddff7 19 0x139020a35052e0220021a02190218020d0f0f]⟩,⟨2,0x53d8d8af5cd9c46e19a,0x120101010001,[.raw 2 0x37dddfd 10 0x12f02013b0209020306]⟩,⟨2,0x3c693cb234eb9a3fc6,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013802]⟩,⟨2,0x11b3ab4532aae0021e8,0x120101011001,[.raw 2 0x37ddd7d 10 0x12f020304013b020904]⟩,⟨2,0x17efb4eb82b4f647e52,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1c5845c747b79d3cbcc,0x1001010111201,[.raw 2 0x1f7757d 19 0xa35052e0220021a02190218020d0f0f013902]⟩,⟨2,0x1ef317831c348cf30fa,0x210110101100,[.raw 2 0x3dd775f 10 0x137012c012b06013002]⟩,⟨2,0xf4ee81f452417729a8,0x1210010001111,[.raw 2 0x1df7f55 10 0x133020134012c012b06]⟩,⟨2,0x2824200993d5ee8601a,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩,⟨2,0x1e44106174c6500b96e,0x1101001010012,[.raw 2 0x177ddf7 12 0x13002013a0137012f020308]⟩,⟨2,0x12ba84c35e7a5084682,0x2101001010011,[.raw 2 0x377ddf5 6 0x13002013702]⟩,⟨2,0x77e6d092665545fc36,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x130020137012c012b06]⟩,⟨2,0x1ac141a19772c870c6,0x1001010110201,[.raw 2 0x1f775fd 25 0xf3b0f3a14350f30142f052e042002190a18040d1e15012d02]⟩,⟨2,0x5b30c61c7465368c7c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x15168b4f7edb2c0c26a,0x1000100111102,[.raw 2 0x1fdf55f 10 0x1360135012f06012c02]⟩,⟨2,0x7cb7e744012dad94d4,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,0x4eb41903f9171bf87a,0x1001010100112,[.raw 2 0x1f777d7 8 0x13802012f020304]⟩,⟨2,0x185250b383c531cd198,0x1021010100110,[.raw 2 0x1f777d7 10 0x13b020904012f020304]⟩,⟨2,0xaa5d5c29e89b300f90,0x121011000011,[.raw 2 0x3775ff5 10 0x12c02013b0131012e06]⟩,⟨2,0x537b724019f79a3412,0x10110101102,[.raw 2 0x3dd775f 12 0x13a0137012f020308013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4065.length) := [(0x62e5023bf5f97dfb0ac,3,38),(0x381a4eaa00b6e1711c2,3,40),(0x15b420ce849dafc634c,3,41),(0x7206606bc4a23cef32,4,40),(0x1650b0007df230afe724,6,29),(0xa70e25a5d3f51dfb38,13,31),(0x4680976024720e6d5b6,13,47),(0x9de785f7abbaac7f510,13,51),(0x619959dc97f7b6af10,14,29),(0x5d5164de354da85f81c,16,46),(0xaf94291c6783f557228,16,53),(0xa0c58c54eb02c54358,16,59),(0x2eb26bd42c5682c3084,17,48),(0x1fadb7fcd3ff748f128,18,24),(0xaa490ea1663fc8a8c0c,18,35),(0x312f2217a44cf53ea0a,18,48),(0xd87d417563da6aaea,18,59),(0x384fead23993cd8e9ec,19,48),(0x41638891974019a7030,20,24),(0x62f05fa510fb5f2b30e,20,53),(0x1ded2af12bd18b6d47a,21,44),(0xbd9a4661f5eb293128,22,24),(0x1e7113eab798752fd2,22,53),(0x14b94f6d52853983c0c,22,59),(0x6c9a2c855db873c6ce,23,47),(0x1689b2e464b6b7c9a40,23,57),(0xa0c58c54eb02c54358,23,59),(0xd3a68610245b737694,24,28),(0xde72fb94f66fe6d8be,24,40),(0xc7ad45f536adabf86,24,41),(0x6fe34aff9a1db09d24,24,42),(0xb707fd0b27645fc636a,24,52),(0x26df5731c00a838bdbc,24,55),(0x6cb5467d2ba798aaf4,25,25),(0xc6435e3d59f765350,25,29),(0x5c71b8f589d3d3e7a6,25,39),(0x1ded2af12bd18b6d47a,25,52),(0xd957c40a5a592c3253e,26,43),(0x273e215ebcf66c6de84,26,51),(0x45df0b4471bfeaa8878,26,53),(0x8b8f28c181ec099f2fa,26,59),(0x7665068d60acc6cd238,28,44),(0x5266eda0515d5ecaae0,29,47),(0x86c2dcdd1fb5a7ecbe6,29,53),(0x26afc7e87fc21fed4ee,30,44),(0x6b5ccb17c3324461550,31,59),(0x2ce4b08af69744cb3954,32,36),(0xda6143549ef6f175d9a,32,43),(0x7fdc67bdf469a763f6,35,39),(0x162e78b2800dca1cb48,35,42),(0x2a0c57c8734df8966c6,35,58),(0x48ea30c4bcf6a19e84,38,45),(0x1c897fa1d9ca4ac9472,38,47),(0x15f708cf888ba95a1ac,38,58),(0x21042007e8c7c25a36a,39,45),(0x16e2f591138c62a2f6c,39,57),(0x13181e045d9a429088,39,58),(0x18a036e64f51e786188,39,59),(0x36d0e0474024bdd056,40,44),(0x883a721ab83306ed67,40,45),(0x2ccfe95b989cca79c2,40,46),(0xbd7dee147aae2a3d40,40,58),(0x124253730c1ad8400c3,40,59),(0x1013ab499ac02e03eb6,41,47),(0xc7136d35f91d07d912,42,59),(0x973059686016ac68559,46,51),(0x8e1af872187238c5f6d,49,57),(0x4d9b458d57566e6c4b2,53,59),(0x4a95f1ff2283156f162,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4065 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4065

namespace W113Vega13.C00.N4068
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4068
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4068.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xfbff8fd3b8b4673a,0x110101010002,[.raw 2 0x35dddff 8 0x12f020138020304]⟩,⟨2,0x18f152fcc83a7b9ce,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x6d6aa0084a0344e8,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013802]⟩,⟨2,0x19bccd1305441676,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702013002]⟩,⟨2,0x9e4039e8330871c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xcd98d3ace1d3bc38,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,0xa3c7d24c85c407ec,0x2101001010011,[.raw 2 0x377ddf5 6 0x13002013702]⟩,⟨2,0x251377bc7429cc2e,0x1001010111002,[.raw 2 0x1f7757f 6 0x13902013202]⟩,⟨2,0x63b8b9c603bc92c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13902012d02]⟩,⟨2,0x1c7fe1911f083332,0x1001010101112,[.raw 2 0x1f77757 8 0x138020304012f02]⟩,⟨2,0x20fc4f297c9c4bf6,0x1001010101102,[.raw 2 0x1f7775f 8 0x13502012f020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4068.length) := [(0xbd87aa4ec4b7b15c,2,16),(0x381b9fbd77fe1708,2,42),(0x175f15ad215fc7a7e,4,39),(0xd38dcb63e090fd0,4,42),(0x3685b8b210b22fc8,13,20),(0x1fc2e3be16fc30100,13,36),(0xc05e2d3cfe261c2c,13,44),(0x17ee2cf36fe83bbae,13,48),(0xdb69c36bc0bea6ec,13,51),(0x47440922efd636ba0,13,59),(0x2130226a7884bec0,14,16),(0x589402a445180ca8,14,29),(0xf2951d87008eaac6,14,48),(0x1ec91d27573c8a24,14,51),(0xe21a84391ab576d6,14,56),(0xb781e0dc32d44116,15,59),(0x29e19dcf8f3ed3ea,16,46),(0x1a85d824852ce954,20,24),(0x2c83a414962d6eaf6,20,47),(0xffc3f04ce56e9a10,21,44),(0xedaf899164b888f6,21,45),(0xb966ac973b61ac70,22,22),(0x110ad102410d7a250,22,24),(0x1038e0fe149434780,22,35),(0x726d60eed70b944a,22,44),(0x36e0298ab6500bf0,22,51),(0x122687df0c2ed58b6,22,58),(0x13217f3907c7395ec,23,47),(0x2034e5362a555524,24,29),(0x227288b784575098,24,40),(0x14d52bb243945e04,24,41),(0x4f175dfdb22938fc,24,52),(0x420e72c377d6afc6,24,57),(0x4886d16bb5cca530,25,25),(0x77cbf66e80461684,25,29),(0x15b687ebc9533fd16,25,43),(0xcbbf59274c2789c4,25,45),(0xffc3f04ce56e9a10,25,48),(0x2c81fe4a92ef30574,26,35),(0x2c0f32c1750053d46,26,43),(0x7df96914631a542,26,48),(0x6b6720aa1e57f880,28,45),(0x588c8c613ecfa95c,29,32),(0x150ac04d1c7ba77a,29,45),(0x199935c1f8a4e6086,29,47),(0x5bcc54f7c5d6bd40,29,58),(0x10151b8b096d8a574,29,59),(0xc0b962176071268c,30,35),(0x3af52b9e26ed68c,31,44),(0x3c2255d15b9de1cc,31,47),(0x5aa0713cf51ea412,31,58),(0x755db1a3ae1be15cc,32,34),(0x2971f362931dbadc8,32,36),(0x704647eb3417bb0a,32,45),(0x1ce85393df85663e0,32,52),(0x1e697b0bf02f86cb2,32,56),(0x38a1c0bc84036756e,32,59),(0xdb930ee16dfb150e,33,44),(0x1dcd8f787b6b5ca2e,33,59),(0x16b1260c22bdeaeb4,35,43),(0x152c216f9af20cda,38,44),(0xb568af6a563a447,38,59),(0x8947b398862f28d2,39,45),(0x6e6273da5f521b5,39,47),(0x4f8411b376ade53,40,47),(0x11e0e8c34d867e4b,41,47),(0x3cf3d0e9a092c35,42,45),(0x4ba38117916c3060d,43,59),(0x13761f11b4b31e5b0,44,44),(0x13686956f5ea5de82,46,51),(0x2014655746be1da6,46,53),(0xf3e287d36404e4da,46,55),(0xdc0541a6488dd3cd,46,59),(0xfefdb3553365a84,47,58),(0xc240823bfe15751,55,58),(0x1908b8e0c4d4cfda1,57,57),(0x1d9b0869cb6434fd,58,58),(0x8665fb5611d459fa,58,59)]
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
theorem conclusion : AffineWireTree.Solves t4068 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4068

namespace W113Vega13.C00.N4070
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4070
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4070.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xa92c57ef5bcbe7d0e5b8,0x120101010001,[.raw 2 0x37dddfd 8 0x12f02013b020304]⟩,⟨2,0x71260d3b7a5cd8567f94,0x110101010002,[.raw 2 0x35dddff 8 0x12f020138020304]⟩,⟨2,0x12f80b334d90b12e711a,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013802]⟩,⟨2,0x53b2e96fe447c7b3e606,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x456c9ca8171e1f52420,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b02053a0a340f2c14240a230219061602151411]⟩,⟨2,0x2a02e40560f2e1f268de,0x110101011200,[.raw 2 0x35ddd7f 6 0x13c02013802]⟩,⟨2,0x7c952f2b3053bf88f6ec,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,0xafa48b6edb2a35ac49e,0x1001010112001,[.raw 2 0x1f775fd 6 0x13902012d02]⟩,⟨2,0x4260d6157af21d9eec1a,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x130020137012c012b06]⟩,⟨2,0x42c2bea7fc3897b59d2a,0x1001010111002,[.raw 2 0x1f7757f 6 0x13902013202]⟩,⟨2,0x387ee444dd9e8b4b716e,0x2101001010011,[.raw 2 0x377ddf5 6 0x13002013702]⟩,⟨2,0x2a59076288450c78ca78,0x1000100111102,[.raw 2 0x1fdf55f 10 0x1360135012f06012c02]⟩,⟨2,0xa320fd3ad89c8d34924,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,0x272b81c580b5bb0d582c,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702013002]⟩,⟨2,0x36291d265b1f0e991a36,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩,⟨2,0x6d00a3a2547beceeb548,0x210110101100,[.raw 2 0x3dd775f 10 0x137012c012b06013002]⟩,⟨2,0x15f3619994cf60bd4ea4,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x29c3b7afcbb9dad71ba4,0x120101001110,[.raw 2 0x37ddf57 10 0x12d02013b0139012f06]⟩,⟨2,0x17ac7e67f996b562ddb8,0x1001010100211,[.raw 2 0x1f777f5 6 0x13802013c02]⟩,⟨2,0x2ee2f446e26f71e1f176,0x1021010110001,[.raw 2 0x1f775fd 10 0x13b0139012f06012d02]⟩,⟨2,0xfb254a7ef301c746248,0x1011011200011,[.raw 2 0x1d75ff5 21 0x53a0a340f2c14240a230219061602151411012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4070.length) := [(0xa2e7de977e0d1cbbd188,13,47),(0x18670966c546b87e14bc2,13,53),(0x115502495e7e0acba898c,14,29),(0x62829aa844c7c036ad04,14,48),(0x427aca9467af29bfc6f4,15,36),(0xddba748ecc67e07cde8,15,43),(0x7644132a538e4c600baa,15,53),(0x31656072339eb7f5bda4,18,24),(0xc2ab78d472aff0633688,18,35),(0x936cd8a48040c0e13e7c,18,43),(0x128000eb3d708d9878c92,18,60),(0x3e955050add363c265b0,19,35),(0xb8b5f407fd8f39c20c,20,52),(0x206cf2717af9ad63a00c,20,55),(0xe76340cfd424acd9d4,21,44),(0x1bdb82472c7b264faedc,21,48),(0x146e37d169066e96f0c4,22,24),(0x6919afec2dc29019c,22,39),(0x115519e90b655a41a2e16,22,53),(0x26875e00106b02b56a4c,23,35),(0x41a23f5fdcf574048be0,24,28),(0xb88a3356f120ff330dcc,24,34),(0x5b39ce65b82bb5d53510,24,35),(0x3f8cd508401eb048f1e,24,39),(0x1ad3f2784a72d762fe02e,24,47),(0xba237735f92103160906,24,52),(0xbdeafb6d55eb3ffd894,24,53),(0x27022be06d0cb918fc,25,25),(0x21685d985091d01aae90,25,29),(0x2182273c9f4e0ca857b4,25,32),(0x5a97d0dd42447ea44fc0,25,35),(0xa656b00a9108c48cb56,25,39),(0x5de2ac5f8933b9598342,25,44),(0x36b6c51b3eb62945b4f6,25,52),(0x2695b7e98ae65b36bcab0,26,43),(0xde6fcc427404f7530e30,26,47),(0x5a80ac950c1d0ab5188c,26,48),(0x34e0b1198dde78fa11ac,26,52),(0xc38b367f6f8def5087f4,26,53),(0x128e4dcd206c170bb671e,29,47),(0xc6feda475b2fe9181a1c,29,52),(0x11a9e7e7be5f0aaef850,29,55),(0xa0fd202f4acb33b18848,29,58),(0xc615ec180466844b7e20,30,44),(0xf9471b58a77da1c05550,31,44),(0x75bfb82b91eb65bcb352,31,47),(0x12555ba000f9efb7cf346,31,59),(0x5de689803a8694b656acc,32,36),(0x203357cb04455be077154,32,43),(0x28832f93043483e1036a4,32,44),(0x153d90d5ea99e496b7e4,33,36),(0x3fda2e2eddd4448f6688,33,52),(0x12b9d7fa53841a7e35228,33,58),(0x46e5cee4b51c4fe9d774,36,38),(0x6075532374d924644ea,38,45),(0x10adeef4432ef4b8ac60,38,53),(0xe772be5f868899b2105,38,57),(0xcd136ec246381afd60d,39,45),(0x431292825df16bb6f5f,39,54),(0x2dbf4a2ea9d541d27a8c,39,59),(0x2a518c554599f1da1f69,39,60),(0x29169920c88b6d3e2e04,40,57),(0x21b12c54e4c95d5e376,42,43),(0x12650d031e4a4e37d006,42,54),(0x52c2dc15a53cda5f289b,43,43),(0x3d78565fd70eb4d38c850,48,48),(0x4ecebc555196998b5feb,49,52),(0x2518073fe54b87cefabdf,51,51),(0xf17e198b700d1336cb8a,52,54),(0x3859d3a32f4a226fb955f,53,59),(0x2c69e70184b6641033ee,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4070 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4070

namespace W113Vega13.C00.N4071
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4071
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4071.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2936b36b26d3f044a2,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b02413c413a1930412c012a012801270a1f0a161a0e140d01cd17]⟩,⟨2,0x4e9f8d296bbe3c086,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013802]⟩,⟨2,0x7d0171e5b1cc404d0,0x1001210110001,[.raw 2 0x1f775fd 22 0x5a3c412f322e012a02290a192e180a17018c11012d02]⟩,⟨2,0x9d746f176ebb555b0,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013c020404]⟩,⟨2,0x3c39e2e83fdc09e72,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,0x46e479d0e6d4e8eaa,0x120101010001,[.raw 2 0x37dddfd 8 0x12f02013b020304]⟩,⟨2,0x19f6db4688b57ff56,0x110101000012,[.raw 2 0x35ddff7 23 0x13c012f012d060a35052e0220021a02190218020d0f0f]⟩,⟨2,0x1584a022aada95dd82,0x110201000011,[.raw 2 0x35fdff5 26 0x13c012f012d06012a01290128012701261421141a461801af11]⟩,⟨2,0x15537893b1270c1aa,0x1001010210011,[.raw 2 0x1f77df5 23 0x13c020404013701350134012f022d012c012b02230211]⟩,⟨2,0xa6ae95c781411b8da,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13c02012a012901280127012614214620141a01af11]⟩,⟨2,0x52fdf1dd22e6629a2,0x1001010101112,[.raw 2 0x1f77757 24 0x373c19383735372d01270a1f2a1a0a160a1201b913012f02]⟩,⟨2,0x563ded9f0d656c564,0x1001210101110,[.raw 2 0x1f77757 27 0x3c3c1936232d02270a1f051d051b0a1a1d18051405126e17012f02]⟩,⟨2,0x687678d2575ed2f2,0x1211011000011,[.raw 2 0x1d75ff5 28 0x413c413a1930412c012a012801270a1f0a161a0e140d01cd17012b02]⟩,⟨2,0x1d50fcbf9d18e9b12,0x1001011200011,[.raw 2 0x1f75ff5 10 0x13c020604012b020a04]⟩,⟨2,0x1ffb9c23d8e32366c,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,0x1ed99a316f2edc0da,0x111011000021,[.raw 2 0x3575ffd 6 0x12c02013602]⟩,⟨2,0x1306cc6683d4840e0,0x1200100111000,[.raw 2 0x1fdf57f 12 0x13c013a012b06012c020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4071.length) := [(0x7209d13f11c6cacc4,2,39),(0x4af3cb70801699988,4,39),(0x557cec619faa54f8c,13,29),(0x94991a80c87b71ae,13,40),(0x19d80e6662b1519c60,13,44),(0xc90a4259bb2cd9bf0,13,48),(0x3317453cf1833df3c4,13,58),(0x156c545641b0c934e8,13,60),(0x93a1177d8129c3a68,14,14),(0x3978c4de310083460,14,18),(0x3978c4de310083460,14,20),(0xe625dfa5299fc508,14,29),(0x94e32b3defe4e4218,14,31),(0x974d7e153fbb06ea,14,51),(0x787cc1c8ef46b13e0,14,53),(0x31f65ff09d238dd63a,14,60),(0x760e03fa8025bc8a4,15,53),(0xb167e8948af30ed02,16,45),(0x3cd2046282c0f3b48,16,58),(0x2de455b839bb7304,18,46),(0xb806c35d639c36ff8,18,47),(0x1597f9e30268605410,20,35),(0xe2539a0d3f4eb8f4,20,44),(0x45198609a14e010d0,22,31),(0xe2539a0d3f4eb8f4,22,51),(0xbae508b8e737ee2fc,22,53),(0x138138f3ecaf081c88,23,35),(0x13333ea34f609949b8,23,47),(0x446afd3352aef704,24,28),(0x2b517e447f309c99e4,24,35),(0x2388e372ce5693648,24,38),(0x3436f29859e0c6a60,24,39),(0x3f468a3024011699c,24,40),(0xbc3bdc19330813d8,24,42),(0x20a6935aca5b32ece2,24,60),(0x3c01c97c4b7055804,25,29),(0x17f173605821db456,25,52),(0xb46f4455059345f0,25,59),(0x19eaac21dad4cc5ed0,25,60),(0x22dd0d4cf320c135f0,26,43),(0x8c7293ac040818bdc,26,51),(0x24182a38b360fde564,26,58),(0x48cd7829921518f240,26,60),(0xd73ce0387a295e9e,28,47),(0x224ff99e1065a0918,29,44),(0xec58e67cf31b4c5ba,31,44),(0x69fac31188c428c0e,31,45),(0x27bed65dae3acf9f6,31,46),(0x8d36e87c5ff4b815a,31,58),(0x1db719745ef43750cc,32,32),(0x16970abb417a60a8,32,39),(0x27d6baa7d192fc9c,32,40),(0x2e81af44b1d1b40344,32,43),(0x18b26d40a278ba5fca,32,49),(0x180761c7a22a04f640,32,55),(0x6e326bda72fba924dc,32,60),(0xfcd065bf9bb9fdd52,33,44),(0x1b45cc710259a8b16,33,51),(0x230d415b00733d2602,33,58),(0x2129fafa9376ce5fa,38,57),(0x474ceb5251799fa6e,39,45),(0x1712d58844ce1a299,39,47),(0x256ae96463ba210a1,39,58),(0x1b3c152eae79b62fc,40,45),(0x20c2bc5e1bffb2eee,40,46),(0xd7d067c6d596eaea,40,47),(0x10c5b1ece1d4cdec1,40,58),(0x1ab7b6175786c988d,42,45),(0x13298b6ea4f62c4f8a,46,51),(0x1fc3bed2f831831c9e,51,53)]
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
theorem conclusion : AffineWireTree.Solves t4071 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4071

namespace W113Vega13.C00.N4074
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4074
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4074.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x16e39d317420d394e4348,0x1020110101100,[.raw 2 0x1fd775f 6 0x13702013b02]⟩,⟨2,0xd11100f597a91f3741e0,0x2101001010011,[.raw 2 0x377ddf5 6 0x13002013702]⟩,⟨2,0x52b2c5e94971ccf0ebc8,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702013002]⟩,⟨2,0x3082d717a8e187988d58,0x210110101100,[.raw 2 0x3dd775f 10 0x137012c012b06013002]⟩,⟨2,0x1de351768d01ffe4ba760,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1fbe66efaa851e582e1a8,0x110101010002,[.raw 2 0x35dddff 31 0x12f02233a14391936233505331e3001270a24081f02190a1602141e035f1b]⟩,⟨2,0x1513842cfe08611290058,0x1001010112001,[.raw 2 0x1f775fd 6 0x13902012d02]⟩,⟨2,0x182e773ea5344487beb68,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x130020137012c012b06]⟩,⟨2,0x76f45c18ced496df32e8,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013802]⟩,⟨2,0x3fcbfcfbf1d5b563aa78,0x1001010111002,[.raw 2 0x1f7757f 6 0x13902013202]⟩,⟨2,0x37a5040ad66549f67460,0x1110010001112,[.raw 2 0x15f7f57 10 0x13302013a0131012f06]⟩,⟨2,0x4003113719ccb5d66d88,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,0x19445760e4ec4d648ffa0,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,0x7c7a76f260c8ce14b210,0x1001010101112,[.raw 2 0x1f77757 31 0x233a14391936233505331e3001270a24081f02190a1602141e035f1b012f02]⟩,⟨2,0x899006322cc033c37010,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩,⟨2,0x496a9629acd17ab96f0,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13402013302]⟩,⟨2,0x3ec8d0f5ea34190e5c38,0x1011011200011,[.raw 2 0x1d75ff5 25 0x5370a34052f052d0f2c0a240a23041906160a0c1415012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4074.length) := [(0x4a47ab7b324cf0aece960,13,45),(0x2ca485359318a06bfb386,13,48),(0x574ceb93e04a673226c68,13,53),(0x10ca195d58dfed29b88c0,14,29),(0xcb5fc488689ad9574888,14,48),(0x3e15acb3ac45a0225a10,14,58),(0x2a01d3ef2ee07c77047d0,15,53),(0x2fabb5c35dacae03bad0,16,35),(0xef0898cdf5eaaf4029e8,16,45),(0xfe22a575d68fdffbc3b8,16,51),(0x24671c2b699259e70f3d8,16,55),(0x6780d0a152910cb9df80,16,60),(0x1c7cb5da0faa6bc54c5e,17,48),(0xf22cbdf42b5f0c0c26d8,17,54),(0x1e77ecbe744e3e5b5f290,18,24),(0x1389bb4cfe76cc9006f0,18,47),(0x95e792239912bb922bc0,18,54),(0x2426d02a2378efc14730,18,60),(0x98a4abe051370d9f0ad8,20,47),(0x1eded3459298af28e4688,20,52),(0x1a04a3d327ce05094e90,21,36),(0x4410278d5fb685bf0348,21,45),(0xcb5fc488689ad9574888,21,58),(0x188f559e295ef0ff83cd0,22,24),(0x24e0275135087067cde50,22,53),(0x38cf7696a2ef28a99de30,23,47),(0x2384246c6836805eb2600,23,59),(0x1034eb3387ebdee6fa450,24,35),(0x5bbdb837e7a0512978418,24,47),(0x2ff98afa0d760d1b0fc8,24,48),(0x555e6ef2944acd7e4c60,25,25),(0x5652a31aa2a6104221f8,25,39),(0x3e2a6bd9b0093a37dcef0,25,43),(0x1876607f3a18c1904b600,25,58),(0x3882da5a549a5067d1ec0,26,53),(0x9315677acf84be864b68,27,44),(0xb584a494bf0081d0a4a8,28,58),(0x4e88e1fd53c0c9b7a34e8,29,47),(0x7d051e7f7386572208,29,53),(0x304961ba65b71d86dac18,29,60),(0x41a1adb4d2d74e2436968,30,45),(0x9c37d6173a1cd64aa170,30,58),(0x6858b9fd28080cb8c0a90,31,35),(0x487b54fd3d4e9a4bd42b0,31,47),(0x11101f833155bf6603320,31,59),(0x971a8389ad20c536a2980,32,36),(0x3548c4ded082f1cdaa698,32,43),(0x2ea92f29eeb8ba9955420,32,57),(0x1173b1a59eb003df0e890,33,48),(0x4a211eb33a0b80b98248,35,39),(0x7194d4afa6dc5154da580,35,43),(0x91e139801e6f4ede08b0,36,38),(0x30c9b1c6e9f27b8bdcf4,38,44),(0x49e9fd2c0d4cd2024248,38,45),(0x2424cfdccc325d83d7fd,38,48),(0xb9ff86cd5af27a85b790,38,57),(0x520ecd8844bd49f941cc,38,58),(0x4d67cc6d21744ad7abec,39,45),(0x2d5f3430ab431c973774,39,54),(0x2e77fabf717c7de5d2f8,39,55),(0x69eb56bd945356fa93f4,39,58),(0x1485de4d8c65111262284,39,60),(0x1c5866d32a2764220b78,40,47),(0x164acb8f02060c8f4738,40,57),(0x20e37f1011ea7117b494,42,54),(0x1b231df5ff39d408d63c,42,58),(0x85ac452f87bc51c6c1c0c,43,43),(0x2070570dde9dcbbbd3ba0,44,44),(0x6d8137292dcea2a80cbc,44,58),(0x8ade1504a4a6c97506079,48,48),(0x40c580405a6671103dd98,51,51),(0x2c05176b855fb1f1f1d4c,52,52),(0x4e4b91c56d6b1fa7c1bc,52,54),(0x2b546e30df1d27c0d6094,53,54),(0x346ce8be3f263df427404,57,57)]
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
theorem conclusion : AffineWireTree.Solves t4074 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4074

namespace W113Vega13.C00.N4075
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4075
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4075.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4f9bb5e1992c30,0x121001010011,[.raw 2 0x377ddf5 6 0x13b02013702]⟩,⟨2,0x1dc43083d7fcfcc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa6c468c7c567fa,0x110201010001,[.raw 2 0x35fddfd 27 0x12f023c3c1936232d02270a1f051d051b0a1a1d18051405126e17]⟩,⟨2,0x478f9b7a21eb6,0x110101010002,[.raw 2 0x35dddff 24 0x12f02373c19383735372d01270a1f2a1a0a160a1201b913]⟩,⟨2,0x5077ffe0301a4e,0x110201000011,[.raw 2 0x35fdff5 26 0x13c012f012d06012a01290128012701261421141a461801af11]⟩,⟨2,0x12f66605f395c,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013802]⟩,⟨2,0x1664f4bd75b70a,0x1001210110001,[.raw 2 0x1f775fd 22 0x5a3c412f322e012a02290a192e180a17018c11012d02]⟩,⟨2,0x7dec049f24c30,0x1001010112001,[.raw 2 0x1f775fd 6 0x13902012d02]⟩,⟨2,0x6d6743df6209a6,0x1001010101112,[.raw 2 0x1f77757 24 0x373c19383735372d01270a1f2a1a0a160a1201b913012f02]⟩,⟨2,0x2730ba71a745c6,0x1001210101110,[.raw 2 0x1f77757 27 0x3c3c1936232d02270a1f051d051b0a1a1d18051405126e17012f02]⟩,⟨2,0x15394d3d657f42,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x34fa467c4e3e18,0x110201001110,[.raw 2 0x35fdf57 22 0x12d025a3c412f322e012a02290a192e180a17018c11]⟩,⟨2,0x6d8b3d1acc9c,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,0xfde5818551984e,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013c020404]⟩,⟨2,0x357a127f4144ca,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩,⟨2,0x35f4ba94261c58,0x1001010210011,[.raw 2 0x1f77df5 23 0x13c020404013701350134012f022d012c012b02230211]⟩,⟨2,0x339c1253e388cc,0x1001011200011,[.raw 2 0x1f75ff5 12 0x13c020604013b0137012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4075.length) := [(0xd7fd8ef935bfa2,2,39),(0x2e3883d3d721e4,4,39),(0x15667f9d9fdc54,13,13),(0x3c20b1b809260,13,14),(0x394b8866d277c4,13,23),(0x41f11e6aa254ac,13,24),(0x21a730220a9d768,13,44),(0x96087d58b841aa,13,45),(0x1b4b56ade006f22,13,48),(0x692ee9593f2f52,13,49),(0x42abf39d65d644,14,24),(0x9d7c12b1efd37c,14,29),(0x64b387c38b5c,14,31),(0x1f11488be175158,14,36),(0xe0f06b34acf97e,14,51),(0x321f0779d227dc2,14,60),(0x7ae5d9aaf83b1e,15,53),(0x38e79fde22f4a4,16,24),(0x9a6651dc68c17e,17,47),(0x8d278c80cbd6d2,18,46),(0x141c4dc87f04d6,18,51),(0xdf704a107b9a58,20,35),(0x7f642ab7ba26fe,20,51),(0x54e534f595fd08,22,31),(0x8d278c80cbd6d2,22,44),(0x1278dde5d349850,22,53),(0x37a53fc6abb7a0,23,35),(0xeef492a5f0bef2,23,47),(0x17796710bb07ad0,24,35),(0x40db14b882a2d2,24,39),(0x1c46d9f3d6071e,24,40),(0x67c36268b3a9e,24,42),(0x2aae2cd42af452,24,48),(0x1e0f2ea300d990a,24,60),(0x4b615638f2ec2,25,38),(0x52c867b42f7d8,25,39),(0xa143da494adba8,25,52),(0x2d8fe34437bc310,25,60),(0x2aa7522567870ea,26,43),(0x145ebf6c2e8ce2,26,48),(0x60448822691596,26,52),(0x11c730d80fa258,28,32),(0x78a12d2638303e,31,45),(0x1899d2c77c0d912,31,47),(0x15961e38431316,31,53),(0x141c4dc87f04d6,31,55),(0xef9c4ad811a210,32,32),(0x2f33ee7763bba9a,32,43),(0x1691df0babef7c,32,49),(0x15bf8e410c9551e,32,55),(0x7365b46e9746134,32,60),(0x2c5b8bde37726,33,38),(0x215e571ed3d6a4c,33,47),(0x78a12d2638303e,33,48),(0x37acbc0fbdd3a0,38,45),(0x3fefd9cace1615,38,47),(0x63992813851fd2,38,57),(0xa33f8da458c79d,39,45),(0x2595af3f493cbc,39,47),(0xb7664ec62a9da,39,51),(0x323a3e75680847,40,45),(0xe55c7df1eec3,40,46),(0x1de0d5750fc0d2,40,47),(0x61065302de41a,40,51),(0x9f6f5014bfcb1,41,45),(0x27562108626ff,44,57),(0x38e6b2a9810e4af,51,51),(0x54af36ebe9c3a9,51,55),(0xed07fb4a64cfe,57,57)]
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
theorem conclusion : AffineWireTree.Solves t4075 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4075

namespace W113Vega13.C00.N4076
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4076
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4076.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x32a9252a607f5824,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1a58cc3438f8d33c,0x110201010011,[.raw 2 0x35fddf5 10 0x12f020104013b020904]⟩,⟨2,0x4ad96ecc686421da,0x2000110101100,[.raw 2 0x3fd775f 8 0x13b020130020a04]⟩,⟨2,0x233a84c3579e3eb2,0x110101010002,[.raw 2 0x35dddff 24 0x12f02373b373a373001270a1f141a20160a123c0301a013]⟩,⟨2,0xfbb92648c574eb6,0x1001010101112,[.raw 2 0x1f77757 24 0x373b373a373001270a1f141a20160a123c0301a013012f02]⟩,⟨2,0x151d09cb7478bc4,0x1001210101110,[.raw 2 0x1f77757 25 0x1e3b053a053001270a1d081a021802140a030a012315012f02]⟩,⟨2,0xea4e8a966d1fb7c,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013802]⟩,⟨2,0x475de4d10c6782e,0x1001010111002,[.raw 2 0x1f7757f 6 0x13902013202]⟩,⟨2,0x4aceca2f4653698,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,0x12307a678a0bd99e,0x110201001110,[.raw 2 0x35fdf57 27 0x12d022d3b053a23391e380534232f01290a22101d0c18040d4617]⟩,⟨2,0x20a95e6326ec7b72,0x1001010101102,[.raw 2 0x1f7775f 8 0x13502012f020104]⟩,⟨2,0x16eb1400234e9600,0x1001210110001,[.raw 2 0x1f775fd 27 0x2d3b053a23391e380534232f01290a22101d0c18040d4617012d02]⟩,⟨2,0x24cfd8f01c150d0e,0x111021000011,[.raw 2 0x357dff5 8 0x12c02013b020404]⟩,⟨2,0xbb668f1ea6026d6,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4076.length) := [(0x12284cc4fb25fbd8,2,19),(0x227662d8498ce9b2,13,44),(0x21094697c88315fa,13,48),(0x7cc0c2556c6a9688,13,51),(0x90717c875086b05e,13,53),(0x1651e75f3f908ca4,13,57),(0x1168b1c1a543d57c,14,22),(0xca6bd2479586e58,14,25),(0x4a76e8254d79268,14,35),(0x3e52c6cd1d29614,14,39),(0x58896e5e7d083c,14,42),(0x2c07f8a058a696b6,14,48),(0x21ac70f2d347add8,15,53),(0x1cf4a13e8e1c7440,16,32),(0x2b050ce0a35b744c,16,45),(0x162c0979e72bcfd0,17,35),(0x1d1d614d6d8129b8,18,24),(0x2651bbc605077980,18,32),(0x1ce2e26d9a145d68,18,46),(0xeb092fd929afbaa,18,47),(0x3f2f6350f2872c,19,32),(0x86ce75ecd0fbaf8,20,45),(0x30f9aa1adad0c342,21,44),(0x996629eb90ffeec,21,58),(0x2442b53840006948,21,59),(0x76d6a0726d85dcc,22,24),(0x19bf5e13d22f87e0,22,32),(0x34b84811762014d2,22,53),(0xce5c9431e0499a2c,22,59),(0x1369d2ede8b9250,24,28),(0x39252c5e3cdba720,24,29),(0x18b36046364c8f2,24,39),(0x37f1f4c0c395ea6e,24,52),(0x56208ba27dbc0fbc,24,58),(0x142506300651bcc2a,24,59),(0x2db71a3863c52f5c,25,29),(0x2f9d62457606014,25,38),(0x1d9acdb516755e30,25,48),(0x39d82172177fc166,25,52),(0x22525ab38d3668fec,26,35),(0x3852d65215252894,26,48),(0x284d474b29fb9704,26,51),(0x4c4663450c79aa8,26,57),(0x1ab727a54fef26d8,26,59),(0xf8990b55129614,27,47),(0xb6e1225d91677c4,29,32),(0x162c0979e72bcfd0,31,35),(0x573edb6bda72d8c,31,57),(0x404901903706b5c,32,39),(0x35cf6f877f543eb0,32,58),(0x64496946dda2f450,32,59),(0x4c1570f6fa767d0c,33,35),(0x9ec897d0795a3f4,33,43),(0x2bcad4e638d450f0,33,51),(0xa8c671af21309b0,35,38),(0x157cd2e2cfe17e88,35,39),(0x7a0304fbb6fa198,35,42),(0x89fe2504aef48c5,38,45),(0xfa5ecfdeb333db8,38,57),(0x15eec8f803e2ef0,39,45),(0x4fd7bd8cc27286,40,46),(0x4a33b5152bb1157,40,47),(0x2b34cffd32a50f0,41,45),(0x2156810d2d2d941,41,53),(0x4e037ae09558e5c,42,47),(0x1cbcc32b6f281f4,43,46),(0x76ac59159dc5dcf1,46,59),(0x5ce154a6c0e5f59d,53,58),(0xc1393309f6c325d9,57,57)]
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
theorem conclusion : AffineWireTree.Solves t4076 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4076

namespace W113Vega13.C00.N4078
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4078
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4078.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xae73f5c8afa747c,0x110101010002,[.raw 2 0x35dddff 8 0x12f020135020104]⟩,⟨2,0x9bb7735b55627b8,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340133012c06]⟩,⟨2,0x70cdea84954928,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133012b06012c02]⟩,⟨2,0x68db61ac977b36c,0x110102001110,[.raw 2 0x35dff57 21 0x12d020536053505340533052f0220061902180f11]⟩,⟨2,0x1b8f3b3bc3d564,0x1001012110001,[.raw 2 0x1f775fd 21 0x536053505340533052f0220061902180f11012d02]⟩,⟨2,0x13b0db6ec71bf0,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201340133012b06]⟩,⟨2,0x3f4afc54753c34,0x1001010101112,[.raw 2 0x1f77757 8 0x135020104012f02]⟩,⟨2,0xc5fbf474772778,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1340133012c06012b02]⟩,⟨2,0x844d57162e7fcc,0x1011011200011,[.raw 2 0x1d75ff5 19 0x5360534052f052d0419041602100a0f012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4078.length) := [(0x254c6673dd4b79d0,2,34),(0x381c8fb23988d48,2,39),(0x26e98027d18318,2,42),(0x4a7ae21aa524808,2,43),(0x25746df02e3afe0,4,39),(0xb56557e809382c,10,39),(0x12f0a0a0b7ece40,10,49),(0x4ced0f88f5f47974,10,53),(0x654ad84eceec50,13,16),(0x6fc35a368241208,13,20),(0x563946afcebf23c8,13,36),(0x10e5dd9b58a86bd8,13,48),(0x14b41ebba62e7630,13,54),(0x141ca48746e9ee70,13,55),(0x2e642f122206270,14,34),(0xb4a470f0a0cbc68,14,45),(0xd88647682ce2c8,14,53),(0xc28f80c7178f78,14,55),(0x918c705f53882c0,16,24),(0x2d7c6bb9375313c,17,45),(0x753d71e265f4c0,18,24),(0x303920aa9c89bd6,18,46),(0x526b5aef6354e0,18,47),(0x36aa40b84a68f10,20,32),(0x16e887a8bba9ef8,20,35),(0x17577d60d3e9ca8,20,51),(0x20ef2c7669590e4,21,52),(0x18494ca532fad4,21,54),(0x230298c0b11bf0,22,35),(0xc761751fb1e1dec,22,45),(0x8d7a12c55857bb0,22,51),(0x5cba3957d3f587c,22,54),(0x3cd052b72812458,24,29),(0x1a15377d31e6e1b8,24,36),(0x85ad041640b338,24,40),(0x6383fc29e41bb9c,24,48),(0x405a721302e384c,24,52),(0x97a00b494eca258,24,54),(0x9c4a7caa1e91858,24,55),(0x25dae85ef966d20,25,25),(0xde96b193684648,25,29),(0x105fbd8eb940aa40,25,34),(0xf4f02b6215dac4,25,43),(0x6c4ea3869c7fe50,26,35),(0xa5170192e947aec,26,43),(0x6265554e38f9d78,26,48),(0x400b27120cffc0,29,32),(0x2a50a06803ab7f8,29,35),(0x1122fd8c75b4f914,29,47),(0xc3c79b414a2de8,29,54),(0x38864533b5588378,32,34),(0x52e181e268a19d10,32,36),(0x72dcb7f09d4ef44,32,45),(0x3d86f43b1f4f188,32,52),(0x918789f541a7a88,32,53),(0x1ce903b60f84aa70,32,55),(0x1f9a01e60e07364,33,43),(0x1cc73fce2a3d858,33,52),(0x9a9c2953ab097b8,33,54),(0x2e202b96685d5c14,36,46),(0x65cf5d760fcbea7c,36,47),(0x524a03148ff890,38,45),(0xbabbeb069f4e54,38,52),(0x120c62a9f014788,38,54),(0x16268dbc1413742,39,45),(0x264e9ccf0958464,39,47),(0x15e27af13aa76e,40,54),(0xcbe5570f2864952,45,45),(0x16a2bdda9da4e9ff,45,46),(0x6b11e44319cdf4c,45,53),(0x71fa70e46ca3894,46,48),(0xe16f240ca654c81,46,53),(0xff0441b4676dd5b,46,54),(0x4d27b2ab3c66cc9,46,55),(0xb0b02c55d90cabe,47,52),(0x152d05fdd72aaea,47,54),(0x1a403e8c8a1cba6,48,48),(0xfd8b1286d6fde64,48,51),(0x4d1c2d7cca371d0,48,55),(0x23a02dca58d5f16,49,52),(0x48ebda63ec97ce8,51,51),(0x29a29e4f3d3c4f0,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4078 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4078

namespace W113Vega13.C00.N4079
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4079
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4079.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xd16bd3e26de0416,0x110102001110,[.raw 2 0x35dff57 21 0x12d020536053505340533052f0220061902180f11]⟩,⟨2,0xe315899d4fcc7c2,0x110101010002,[.raw 2 0x35dddff 8 0x12f020135020104]⟩,⟨2,0x4dfef228ce1b804,0x1001012110001,[.raw 2 0x1f775fd 21 0x536053505340533052f0220061902180f11012d02]⟩,⟨2,0x153a5d2f183db5e,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133012b06012c02]⟩,⟨2,0x13e2710a06c4b8c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340133012c06]⟩,⟨2,0x507a3620246a904,0x2010110101100,[.raw 2 0x3dd775f 8 0x137020304013002]⟩,⟨2,0x75eb00c974a9bfa,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020137020304]⟩,⟨2,0x2521b0c45a8115a,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x130020137012c012b020308]⟩,⟨2,0x31e90dd014f8dd2,0x210110101100,[.raw 2 0x3dd775f 12 0x137012c012b020308013002]⟩,⟨2,0x78bc0a584097d9e,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201340133012b06]⟩,⟨2,0x79c3a06fe64a7ea,0x1001010101102,[.raw 2 0x1f7775f 8 0x13502012f020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4079.length) := [(0x1dfc10748af1515c,1,14),(0xd9517276450c324,1,32),(0x46d4b36dd7ae6a0,2,43),(0x111c9d21c11e99b8,3,22),(0xab91050d226128,3,38),(0x76ae1beceb9c68,4,39),(0x644135150d7cba8,10,53),(0x2fc63cfcc68858d8,13,36),(0x1bc37e26007bb8d4,13,53),(0xfe4aedfbba3b428,13,54),(0x879e4245cd8db6e,15,48),(0x48eff029d17a48a,16,51),(0x1410005faa38a80,16,55),(0x1340776a76ef208,18,24),(0x12d75a86e6f9590,18,46),(0x403343d3fe08262,19,48),(0x4c2564ce4b78aba,19,55),(0x262d70e7fb3116c,20,24),(0x38fa37f9b2ca10c,20,25),(0x27985cf0fde50f32,20,47),(0x7306d2478cc29c8,20,54),(0xf15f626eaab33d6,20,55),(0x2fccfe33ffa1e58,22,22),(0x105113f75ab549f4,22,24),(0x2957f40c63a15178,22,45),(0xddc49396a5a115e,22,51),(0xad2c52263b676dc,22,53),(0x14102fe36d1dda8,23,24),(0xd1cd1b2889627c,24,25),(0xd7eb9c774ed7070,24,29),(0x671e24e9eb2b5d0,24,30),(0xa95f9e6b5698fc4,24,31),(0xcdb9926a13a5a,24,39),(0x7268978683a97b4,24,49),(0x4b15e206bc3a3bc,25,25),(0x9bf9c0cfdfb6c40,25,29),(0x464b7e3d3b2b2068,25,34),(0x15ee58aefd8a4aae,25,44),(0x1eee34993d0bd9b2,25,48),(0xe6cf1e018297920,25,54),(0xe3e21199e46630e,25,55),(0x2685abca78263ac8,26,35),(0xa9c0661caa4d42,26,39),(0x66e5e7757a96720,26,43),(0x5e2b6556aab1388,26,54),(0x6e5fef7720d435a,27,45),(0x2c604a62f67e821a,29,45),(0xbf68fb0007898b6,29,47),(0x19b363b825ea57a,29,51),(0x310c26b939004500,29,54),(0xda0c437b5e763b4,29,55),(0xe5d506d86cdcbf2,30,54),(0x2fb7695eb58fdedc,31,35),(0xb31a6780374d49e,31,54),(0xd4060406e5bba60,32,34),(0x495b3e8362798e70,32,36),(0x1c90cf8f5eae8584,32,43),(0x20189a5788a7a64,32,44),(0x105c7a65d495bf0c,32,48),(0x17f6963e03c5e03c,32,53),(0xc7e5f099fe2af94,33,45),(0x2307c6bfb7772dc0,33,48),(0xdbc2b5e8474a360,33,54),(0x653ab23585bcd1a,35,39),(0x169e989906d2cb92,35,53),(0x8331898b1e3e0b9c,36,46),(0x32ca6ce04c0998e0,36,47),(0x17b0293a80829a50,36,55),(0x17bc2d1994c186e,40,47),(0xc37e509a6573ea,40,54),(0x211d4980035ba53f,43,48),(0x4a502b7f05dee6c2,45,45),(0xbbc23881119c952,46,51),(0x1370144c5370fb0c,46,53),(0x8e9c1a03d55dea8,47,49),(0x4593497b6c8c0217,48,48),(0x236a59b6ebd7350,48,55),(0x2133d33abe709ffb,49,52),(0x2345d389029a485,52,52)]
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
theorem conclusion : AffineWireTree.Solves t4079 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4079

namespace W113Vega13.C00.N4084
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4084
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4084.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,55910,0x110012000111,[.raw 2 0x35f7fd5 6 0x13902013102]⟩,⟨2,0x2c0f6,0x110012001111,[.raw 2 0x35f7f55 8 0x139020304013402]⟩,⟨2,0x25c69,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102013902]⟩,⟨2,85641,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩,⟨2,26404,0x110101021000,[.raw 2 0x35ddf7f 19 0x137020536052b021d021a0219021802150a0f]⟩,⟨2,0x6714a,0x120101011000,[.raw 2 0x37ddd7f 17 0x1370205360a22021d0218021604150f0d]⟩,⟨2,35957,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13102013602]⟩,⟨2,38671,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201340133012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4084.length) := [(2244,0,0),(4380,0,1),(4314,0,2),(4279,0,3),(4414,0,4),(4313,0,5),(4312,0,6),(4304,0,7),(4265,0,8),(4367,0,9),(4348,0,10),(4292,0,11),(4331,0,12),(0x9b04b,0,55),(2154,1,1),(4355,1,2),(4375,1,3),(4414,1,4),(4309,1,5),(4302,1,6),(4373,1,7),(4335,1,8),(4307,1,9),(4319,1,10),(4316,1,11),(4303,1,12),(0x2e2a9,1,18),(2056,2,2),(4375,2,3),(4073,2,4),(4777,2,5),(4434,2,6),(4129,2,7),(4351,2,8),(4325,2,9),(4399,2,10),(4373,2,11),(4376,2,12),(0x3153b,2,43),(0x722d3,2,44),(2104,3,3),(4384,3,4),(4309,3,5),(4420,3,6),(4232,3,7),(4400,3,8),(4310,3,9),(4252,3,10),(4364,3,11),(4379,3,12),(0x2f042,3,22),(0x2e0e9a,3,24),(0x69acef,3,34),(2479,3,40),(0x56464b,3,54),(0x37dcf6,3,55),(2022,4,4),(4768,4,5),(4438,4,6),(4138,4,7),(4313,4,8),(4413,4,9),(4485,4,10),(4341,4,11),(4403,4,12),(1828,5,5),(4141,5,6),(4726,5,7),(4344,5,8),(4330,5,9),(4246,5,10),(4310,5,11),(4287,5,12),(2151,6,6),(4466,6,7),(4378,6,8),(4332,6,9),(4326,6,10),(4344,6,11),(4283,6,12),(2040,7,7),(4377,7,8),(4351,7,9),(4335,7,10),(4371,7,11),(4385,7,12),(2194,8,8),(4323,8,9),(4335,8,10),(4359,8,11),(4328,8,12),(2164,9,9),(4325,9,10),(4333,9,11),(4328,9,12),(2130,10,10),(4324,10,11),(4346,10,12),(2170,11,11),(4342,11,12),(2171,12,12),(0x11e6b6,18,34),(0x9f988,20,35),(30435,21,43),(0x59fa4,21,44),(0x167ac4,22,36),(22989,22,39),(0xdb390,22,48),(80410,22,55),(57922,23,53),(90115,23,56),(0x31f2d,24,25),(0x13ed35,24,35),(0x12c0fa,24,36),(4209,24,39),(0x8bfd1,24,45),(28288,25,29),(0xe474d,25,36),(48295,25,43),(0x6684b,25,44),(0x7184d,25,48),(0x7a051,25,55),(0x7de60,25,56),(0x12d194,26,36),(0xf2923,26,43),(0xb9d35,26,44),(0x47f36,29,36),(23942,29,39),(0x45c77,29,55),(0xa996a,31,53),(56043,31,54),(0x530a7,33,43),(0x56b58,33,55),(0x2e398,34,35),(0x120cd1,34,36),(68128,34,48),(0x60d95,34,57),(28021,35,44),(0x1059c8,35,48),(0x3b6f0,35,55),(0x6ee8d,35,56),(0x3f0f3b,36,47),(95171,36,50),(0x1ca6ac,36,52),(0x55b91,36,54),(0x9fff8,36,56),(38522,39,46),(5435,39,52),(56525,39,56),(0x7d1e7,43,46),(0x102d88,43,48),(0x97d02,43,52),(0x100d5b,43,54),(0x28b794,43,55),(0x205068,43,56),(0x1d7db8,44,46),(0x57d05,44,50),(0x6e6e9,44,56),(0x11f7f8,44,57),(0x1b8f8e,45,54),(0x208c1,46,54),(0xac52d,47,48),(0x106f83,48,48),(0x1c07d1,48,52),(0x162056,48,55),(0xcb2cd,49,55),(0x29b53,51,51),(0x2d839,51,54),(0xd6a4c,52,56),(0x104fd2,55,55),(0xc370a,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2667,![0,1,-25,0,-22,40,11,-24,2,1,4,2,4]),(456,![15,13,-16,0,7,6,24,22,36,12,-34,-19,-40]),(1174,![15,-8,-8,40,-10,9,-15,24,-8,-5,16,-7,-9])]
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
theorem conclusion : AffineWireTree.Solves t4084 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4084

namespace W113Vega13.C00.N4085
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4085
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4085.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x11d5259a7f5df35d8f9fa6,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340133012c06]⟩,⟨2,0x14d486ba22d50fd11d8bae,0x110201000110,[.raw 2 0x35fdfd7 23 0x138020a390536052e0a2c0a240a22021a021806171413]⟩,⟨2,0xe16abe47bc1ffb54cf07a,0x1001200111000,[.raw 2 0x1f7f57f 21 0x1390205360532052f021f021e021b021902180f11]⟩,⟨2,0x4dd4b6edfd48ab5b71c78,0x1002100111100,[.raw 2 0x1fdf55f 8 0x139020204012c02]⟩,⟨2,0x6c64a9f134577d88ca1e,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13902012c020204]⟩,⟨2,0xc896094239240dabb938c,0x120101000110,[.raw 2 0x37ddfd7 23 0x138020539053705330a2f052c0a230219041804160a13]⟩,⟨2,0x92e8c87cdf854b96be1ce,0x1001010111021,[.raw 2 0x1f7757d 21 0xa3905370533052c0a22021f041a04190f11013802]⟩,⟨2,0x5cf93955423746e415b1a,0x2001100111000,[.raw 2 0x3f5f57f 8 0x139020136020604]⟩,⟨2,0xce86f1df899741ca12e86,0x110101021000,[.raw 2 0x35ddf7f 19 0x137020536052b021d021a0219021802150a0f]⟩,⟨2,0xca936b0ff674b4050ac0a,0x120101011000,[.raw 2 0x37ddd7f 17 0x1370205360a22021d0218021604150f0d]⟩,⟨2,0xfcf7286e7a37b145a2d4e,0x120101010001,[.raw 2 0x37dddfd 23 0x12f0205390a3805370533052c0a230219041804160a13]⟩,⟨2,0x3bb15d64f575a374cc2ea,0x201101110000,[.raw 2 0x3f5d5ff 10 0x134012c012b06013302]⟩,⟨2,0x8fbe4f5d5cc069a07bd0,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1360134012b06012c020304]⟩,⟨2,0x13eea407ed12717d1d9ce,0x110211000011,[.raw 2 0x35f5ff5 10 0x12c0224040139020204]⟩,⟨2,0x4cf83088a706d46997006,0x1001010120111,[.raw 2 0x1f777d5 19 0x536052b021d021a0219021802150a0f013702]⟩,⟨2,0x4b3f75965f63e1dd0a65e,0x1210010000111,[.raw 2 0x1df7fd5 10 0x136020131012c012b06]⟩,⟨2,0xaa4c2f593b7153a477a50,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13602013102]⟩,⟨2,0x1dec71841310e2040415a,0x1001101210000,[.raw 2 0x1f5ddff 23 0x1340205370536052c052b14231422061f021a02161413]⟩,⟨2,0x43cd5402557ff11d34486,0x1011011200011,[.raw 2 0x1d75ff5 23 0x5370f3405330f2c14240a230219061602151413012b02]⟩,⟨2,0xb492118de637f51bd70e,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201340133012b06]⟩,⟨2,0x47a7da6977471a7e36490,0x1001011120010,[.raw 2 0x1f757f7 21 0x5390a3805370533052c0a23061904180a11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4085.length) := [(0x24ef6477f63188aa9bf50,13,31),(0x3f2295598f2cc25e3bb60e,13,48),(0x1248ec7eee6b90bad24c2,14,44),(0x42b67a3a0fd0245819744,14,54),(0x1ad3b4177f9b2c503de3ec,15,31),(0xf9af425370186d90ee294,16,26),(0x27994d9b772710a9bd1620,17,34),(0x524f8bd7f9a63ca30624a,17,43),(0x1b0241db8aa615e1356828,17,54),(0x2d077fefee011dce5aab48,17,57),(0xb007a4b1e0847f3367cc0,18,26),(0x7890d958158c55ab9ec68,18,53),(0x6b63db988496f4e3ba6c6,19,43),(0x954f3c9b2d42840b44d8e,19,48),(0x2f1f6d50cb7e0ee664ba4,20,25),(0x2e12dae318e9dd5881500,21,39),(0x65c628f3b45101f8c90e,21,40),(0x25d316025c4733d7b10fd4,21,44),(0x7077ea6f61a7e16255b7e,21,57),(0x8868d33d2f0010342a9c,22,31),(0x2fa738388f84b85717f44,22,40),(0x17a6b3b378792cf03f0c26,22,51),(0x6328ab0d0678e41b95e94,23,24),(0x198f3bd5d84fac29192ba4,23,25),(0x1f6fb1b458e7e8010b0a8,24,24),(0x660509b98b46c3c632b74,24,25),(0x20dcda5a50b98b2321028,24,40),(0x34eac92aa559d8a06ab6a,24,42),(0xbd02ca0a26cef7bf535c,25,26),(0x1ce834f44f642c6a6b6c,25,28),(0xd9039766f8e43af36d754,25,29),(0x91c39d7b488ec729ccea8,25,33),(0x16b6f4b8e8ddb454fb4a2,25,38),(0x18ca2d73920059ea2b91a,25,40),(0x195d4562b0550d1cf98f9c,26,35),(0x340aae65f3b377ef4ce116,26,43),(0x9d7c6eb23f38c41cdcb2a,26,51),(0x1312c86e1df19fbbf6bb90,27,35),(0x1ca50ce3dc5955cc3898e8,27,44),(0x13f1396ad746a4b9d0ef6a,28,43),(0x10ad75204376591125d8ee,29,43),(0x6cecb246a3e054fde2f08,29,47),(0x48ff59f53b71efdb0a37e,29,48),(0x1280d48e5294fe8bd20f5c,29,56),(0x17d76ad7a02d46363d41e,31,41),(0x1ded81d6769efda22ae338,31,53),(0x183a009bb96fd368cadc14,32,43),(0x288cbf8399d2abd1f2ac74,33,55),(0x39d5397ba966701442c68,33,57),(0x1d95c83f544adefaa5e96,35,39),(0xcb6212a203cc3cbab6798,35,41),(0x1bcc8644c8c5cc4843868,35,42),(0x5ea638c9b71bffe29144e,36,38),(0x7532275616860950f4c2a,38,43),(0x6f394a4c3809978e72703,38,44),(0x3af9ae43794eccd398c3b,38,54),(0xdc0184935ec3ecb4d267c,38,57),(0x52786810f0bb40b2c9e4,39,47),(0x12b67576408b285fec9a2,39,54),(0x5994f018d9072bec8ad0,39,55),(0x4c947f3fa18a98bebd2ef,39,56),(0x4c3c007319727e9a047b8,40,46),(0x42dda5f68ee8b10b9bf00,40,47),(0x87cdf03db6116d89231d5,40,55),(0x2a64c98b789db101f13c2,41,55),(0x82da9ac3783aad3771f9,41,56),(0x11b8d0efeaab763dbc4c4,42,43),(0x1852c210af1072da51217,42,44),(0x2777acc53f8912ce0d08d,42,46),(0x31f9077429dce38a8d9c6,42,47),(0x31a57156302fba49943197,51,51)]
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
theorem conclusion : AffineWireTree.Solves t4085 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4085

namespace W113Vega13.C00.N4086
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4086
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4086.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1a4f90913da3e84646,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013802]⟩,⟨2,0x2ad3d75bcb5a5669e8,0x1001010111002,[.raw 2 0x1f7757f 6 0x13802013202]⟩,⟨2,0x11d22f81ba588f5b40,0x1001010112001,[.raw 2 0x1f775fd 6 0x13802012d02]⟩,⟨2,0x45fde1ea4b028646c6,0x120101011000,[.raw 2 0x37ddd7f 17 0x1370205360a22021d0218021604150f0d]⟩,⟨2,0x1d5895ea05e6cdc404,0x110101021000,[.raw 2 0x35ddf7f 19 0x137020536052b021d021a0219021802150a0f]⟩,⟨2,0x21863ee66b79aa22ae,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360131012b06012c02]⟩,⟨2,0x1d8bfc0d5e8903a2ec,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013802]⟩,⟨2,0x1fdbf3443f26a49ef6,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩,⟨2,0x73645b46a2873da06,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201360131012b06]⟩,⟨2,0x636398e471b271eea,0x1210010001111,[.raw 2 0x1df7f55 10 0x133020134012c012b06]⟩,⟨2,0x1ba58eae217be9ed24,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13602013102]⟩,⟨2,0x118e480520b8560764,0x1210010000111,[.raw 2 0x1df7fd5 10 0x136020131012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4086.length) := [(0x1f7a1e30b38ecbb6da,2,39),(0x14933da342faf8078,13,43),(0x1fcd979502b06adfac,14,29),(0x128f69b870f53b0388,14,36),(0x4cff609e2498d32572,16,43),(0x2181fe25aab047b50e,16,55),(0x955a4892de6fc66de4,17,34),(0x185e4e2551235ca252,17,43),(0xc12d1d91e844eebe0,18,24),(0x5bb3131b23f5270a0,18,29),(0x449be688d969c50bc4,18,34),(0x124521b149d6e19d68,18,43),(0x114683632c0447dcb8,18,53),(0x7535685a2cd48d52de,18,54),(0x44a57f1d0be43f7c28,20,35),(0xaf766244c65184c9ea,20,56),(0x19389eb49ec0324ca64,21,36),(0x714b726bba6c3bc30,21,39),(0x4b4375ead4992d6ea,22,39),(0x76f4247f961ad1152c,22,43),(0xce370ca685d0d6266c,22,44),(0x5ec055aeaf71fa4eae,22,54),(0x2583057889831517fa,22,55),(0x1bbf7017a7068c4d8e,22,56),(0x846ac824537b3e1304,23,36),(0x1b75660b9e5b4c9810,24,24),(0x16acfece71938d5f8c,24,31),(0xb331f2da70f413db62,24,45),(0xbefcfd4d720b23ddd4,24,50),(0x53fdb10e95f7f244a2,24,52),(0x576414686cd7f3544a,25,48),(0x2c11bb37431cbd891a,25,52),(0x10a681b91b3854d6648,26,34),(0x3d9ab459c1d06bd06,26,39),(0x16e6c6d33f69beb2d0,26,43),(0x615fcc66c38b10eff8,26,48),(0x90f0156efefadc4728,27,44),(0x268ca5b7b72893de16,28,55),(0x16a6c8ce93039315a8,29,31),(0x139939719fc7bc0f6,29,42),(0x5fc955dcc448f9c1ae,29,43),(0x1898c672508e79f090,29,44),(0x7868547346206741a2,29,47),(0x1b6cf183ed0dc65d20,29,50),(0x561fce7526205b9adc,30,55),(0xa3664e33bf926baf34,31,34),(0x4b22c0d640fd6b126c,31,52),(0x3bc98136649af8d386,31,53),(0x429e26a654ee358f4a,31,54),(0x839054600f428e8b8,31,55),(0xb7d979170870109088,32,34),(0x798dc82c6d3e5950cc,32,48),(0x1eb9f0488fca49646e,33,48),(0x20340e7e57bddf571e,33,54),(0x4b0b6c4a24a7343446,33,55),(0xc0dbf428ce4eaa2e,34,38),(0x3535da6b24f6042628,34,51),(0xacd28cb5301e461e36,34,56),(0x11de336bd2fff281c,35,39),(0xce02edf3d16c7d0cb2,35,53),(0x46cd3e0abee0fb09e,36,38),(0x6006a00c4f67c198ea,36,47),(0xb04898bc88feab510,38,45),(0x18a78a2adef6a9688,39,43),(0x2accad465761202df,39,46),(0x5dbb0ef3f7951551f,39,50),(0x108819be5afc5e796,41,45),(0x4e5d4d9b5bcd800f49,43,48),(0xf88f06288478ad8f5,43,51),(0xf572a418a03c0ee55f,43,55),(0x6a477a900d78ba6903,44,47),(0x2f1a8507a261e4cf4c7,45,53),(0x11e335fc3c29ecfdb05,45,54),(0x706c760b1803ef0654,48,48),(0xcdb9226d1aec29400f,48,52),(0x17e76a78eb966bbaa4d,51,54),(0x6da15bbb6c48e1cdfc,51,55),(0x108d8d996080c38c91,52,52),(0x2a1b79cc4bf545ce178,55,56),(0x18328dce45743a25cbb,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4086 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4086

namespace W113Vega13.C00.N4090
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4090
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4090.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2806afabc6499ef28f4,0x110012000111,[.raw 2 0x35f7fd5 6 0x13a02013102]⟩,⟨2,0x24833a2573b367252de,0x110101020001,[.raw 2 0x35ddffd 25 0x12f02053a05390a3805350f2d1423021a04190a1804161415]⟩,⟨2,0x5af48f7688dab0ef2e,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102013a02]⟩,⟨2,0x113b222886c7f99992e,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13402013a020304]⟩,⟨2,0x1ef147a642fdec5733e,0x110101010002,[.raw 2 0x35dddff 8 0x12f020137020304]⟩,⟨2,0x17c929ed70336b25470,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013702]⟩,⟨2,0x966c73746edfed952a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5d6580727273fff366,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13602013102]⟩,⟨2,0x2b30b0ea6076eb0b978,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩,⟨2,0xbe57b4dd3d70faaf36,0x110101211000,[.raw 2 0x35ddd7f 17 0x1390131012f012d02230222020d013702]⟩,⟨2,0x81790e2cb846bb0ea2,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13102013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4090.length) := [(0x1b3dd382f93b0c808,2,39),(0x14a72822cf87e70edd6,3,40),(0x420da40b66a1c05effc,13,43),(0x108e30b4ed2d57545d8,13,56),(0x3360bd818a07ffa63c4,14,44),(0x1e0a2853f82fea403ec,15,56),(0x302a9f181d0ddb539b8,16,56),(0x13c713e087196b945e0,17,56),(0x7c0c42329417a8cb344,18,35),(0x1d3ad661544908a5714,18,53),(0x2f53655ad39e466c0c,19,56),(0x1160adffa31ea4058e,20,47),(0x2abd2ac185f9a6a9926,21,44),(0xb0e4a3ab7837ce7c34,22,31),(0xa9d18071dec26b52574,22,35),(0xbc2871187388e1b9a7c,22,36),(0x41057d5bb076442bd8,22,39),(0x55854b244aa29a7aa2,22,40),(0x593f83889ba3ab565ba,22,43),(0x452e842556a47be8916,22,44),(0x600c3dc6b81777492a2,22,54),(0x2bb5f04b854e9c0d0ec,22,57),(0x73678dc156f101051cc,22,58),(0x12d4762acb17bc4dc52,23,57),(0x325bcba2ec5531d2ba8,24,24),(0x3ce1c94b9b2ccc7818c,24,25),(0x1d0076d7b47818ca3e0,24,31),(0x501ddbc35f424926488,24,36),(0xf4ac1b816362bfaaa,24,39),(0xfa9b11b1e7079506e4,24,43),(0x11332526511881e120b0,24,58),(0x1ffa42b09bd4d34ed08,25,25),(0x10698c3dc981c0be8a8,25,45),(0x6596d1ccce22d7180fc,25,52),(0x4769d463314dab8270e,25,53),(0xbfae2d14367a96d06,26,39),(0x55169884731eec92ffc,26,43),(0x2a65a33fac683be882e,26,56),(0xa322514879f61cd929c,27,35),(0x1097452f4c28a77e40e,29,57),(0x26e52031681f66efc4,30,56),(0x19e0e382fc72c6f9704,31,35),(0x17a5ef78acd6fb48293a,31,53),(0x23babf13dcf8f69e69c,31,57),(0xd8ca651d9061a8b465c,32,36),(0x8e394a4aaa375dd1dda,32,43),(0x6dccda2f1eeb5f74dee,32,56),(0x18c0dbaa30f9df1449c,33,35),(0x2923f8c64afae136df2,33,44),(0x3810d6660e32bc22a06,33,56),(0x899b0aca2ceef96c20,35,39),(0x2ea1c74fa08e9c5534,35,42),(0x111e143569d49ed3aae,36,46),(0x14e6ed6fd26329483cb4,36,47),(0x171ddca7a3b93c5ccb3,38,45),(0x2ee2ee1e377501e201,39,45),(0xfe4d84c841f8f15bc0,39,46),(0xc1e68e76b700742d17,39,52),(0x13476561da117decd8,40,45),(0x1133364746226f20974,40,47),(0x4f41e5d5aacf97146,42,45),(0xa57436ed753df70c4c,42,53),(0xb9b754c47893bb571a,43,52),(0xae0c8d1546ea6c8803b,43,53),(0x866f30c6359361dd29,44,45),(0xd1c55479c8fd9bdff67,44,46),(0x1997ebd41da0cc1668d,44,53),(0x31741b8abc2e798d441,44,58),(0x2d2ec55fae59cd68cc1,46,57),(0x6e11f21f239f6c695ee,48,56),(0x140abb1d71ac6f8ad43,49,49),(0x30f59d477507624b22d,50,53),(0xaf5b57263defade4f2b,52,53),(0x77655336a09ca47f4e3,53,55),(0x2f3ac277e48c977dc6f,55,58),(0x38361d2edea977fab95,56,56),(0x5549f69194c57b34038,56,58),(0x1f033155c4feeb25ffaf,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4090 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4090

namespace W113Vega13.C00.N4091
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4091
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4091.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2d8edacd895cce1374,0x110201000111,[.raw 2 0x35fdfd5 8 0x13202013a020704]⟩,⟨2,0x3df3a623468be80a5e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x273c91da4a0c1abd2a,0x1001210110001,[.raw 2 0x1f775fd 25 0xa3a0a3705360f2f0a2c0a240a220219061802171415012d02]⟩,⟨2,0x17261fe77631a19474,0x110211000011,[.raw 2 0x35f5ff5 10 0x12c022404013a020204]⟩,⟨2,0x1effa18844b70b8ec2,0x2001100111000,[.raw 2 0x3f5f57f 8 0x13a020136020604]⟩,⟨2,0x1ff9eb42041e9a8da,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13a02012c020204]⟩,⟨2,0x2244287d18bb86f26,0x1001200111000,[.raw 2 0x1f7f57f 21 0x13a0205360532052f021f021e021b021902180f11]⟩,⟨2,0x1fdcaf27c44d63b6c4,0x110201001110,[.raw 2 0x35fdf57 25 0x12d020a3a0a3705360f2f0a2c0a240a220219061802171415]⟩,⟨2,0x22c42438cc0a36882c,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013702]⟩,⟨2,0xfb94bdd20e341344e,0x110101211000,[.raw 2 0x35ddd7f 25 0x233a053919350a2f052d012846230a200a1f021e4115013702]⟩,⟨2,0xf0b70f1d875348b02,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13402013302]⟩,⟨2,0xe08e93f89269a855a,0x110101010002,[.raw 2 0x35dddff 8 0x12f020137020304]⟩,⟨2,0x61a0bef9e5a873494,0x110201010001,[.raw 2 0x35fddfd 21 0x12f020a3a0a370a2d052c021f0219041802100f11]⟩,⟨2,0x15c87884c3083166b2,0x1001010200111,[.raw 2 0x1f77fd5 25 0x13702233a053919350a2f052d012846230a200a1f021e4115]⟩,⟨2,0x163c833cb3c2319fb0,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13602013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4091.length) := [(0x1e62aba028d16d3d02,2,39),(0xd62a061bf7b43dd0,13,31),(0x43a55112dd97351d14,13,54),(0x239699969a86978ca8,13,56),(0x29f240deafa60e5b0,14,40),(0x83b56d654e32797ae8,14,44),(0x5079a056ecf65894aa,14,54),(0xe1fb4f629b8a26c4a,14,56),(0x1d01fb5e06530e6628,16,32),(0xdc076eb19ddda72f4,16,35),(0x4faaf14b78f82922fc,17,53),(0x637c279267a84f0d4,18,22),(0x2311b160d7455a3a8a,18,56),(0x317a0f1be8edbb3094,20,35),(0x23d9a8f016491420a,21,39),(0xf8b662ee0324c5a12,21,44),(0xbda08c5741f8b375a,21,58),(0x4374bbe36fbcc91c64,22,31),(0x3716b6c7fa7ecab08,22,40),(0x13864b31f7130de078,22,43),(0xd3881c79880186670,22,51),(0x252e46747b233f3a2,22,54),(0xcfdf524903df9c62,23,24),(0x65742c0a66125e6cc,23,25),(0x93b4b4c71be3b47efe,23,47),(0x5f71db3812831a0566,23,57),(0x17234537109ff0b322,23,58),(0x8915eb4cf4cb574da,24,24),(0x18345a283060c65886,24,25),(0x29819d983c7805e3b,24,39),(0x46fb173e672c6dbfe,24,40),(0x3fbde1958320ae88e,24,42),(0x28ce34c75ac8a91e68,24,43),(0x179cb313ae001beb25,24,55),(0x17cb307e565c57c1fc,25,25),(0x17df1f6a8a6fe42530,25,29),(0x6f11a4cb453b44af86,25,52),(0x4bc50c03408e9437b8,26,35),(0x93b19a05a9d97726,26,40),(0x321f2bedca850471de,26,43),(0x6ece25f7a3c9fd50e4,26,44),(0x774027739ca596c79e,26,54),(0x206f9d526424c0754e,26,56),(0x2e937ef4129402e0a0,27,35),(0x540ed51759f24953ea,27,53),(0x540ed51759f24953ea,29,47),(0x5f99a7eee6220431aa,31,47),(0x89eee58f1f9fec5868,31,53),(0x5b623acb8f6d67d778,31,57),(0x9e0472e9664063f4c,32,34),(0x6e3e63d096cc785dd6,32,43),(0x27b1ec6217197b91b8,32,44),(0x1c587f735c4e9d0258,32,53),(0x34188ae100fbaf456,32,56),(0x17c5199f28855f45554,33,35),(0xa81daa2eb3e492a7d4,33,36),(0x9d1f4ff23b61319520,33,56),(0x52321a868244ae0cc2,33,58),(0x885040cb265092468,35,38),(0xdd08b6f77c0a14738,35,39),(0x140d27469e233f6bdc,35,41),(0x7dd837c0fe574da04,35,42),(0x1e8623358225ff2c7a,38,58),(0x4ae9f979d30d6cec0,39,46),(0x5bd812e3d7be88cc8,39,47),(0x52f0c77f16ba4058c,39,53),(0x2e8b9d9ce51708377,40,46),(0x778c346fbd11909b8,40,47),(0x905345f7bd8e74055,40,56),(0x9f80740ad6eb9c6ba,40,57),(0x8e79d6d711542e556,42,47),(0x3c0c474483c803efb,42,57),(0x1d32f4143330d4018e3,45,53)]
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
theorem conclusion : AffineWireTree.Solves t4091 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4091

namespace W113Vega13.C00.N4093
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4093
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4093.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xbc82a928768ae904,0x110201000110,[.raw 2 0x35fdfd7 23 0x13a020538052f052c0a240a220418041702160a030f13]⟩,⟨2,0x2a9ca462d1fa7b58,0x112011000011,[.raw 2 0x35f5ff5 23 0x12c020539053805340531052e052d0220061802161413]⟩,⟨2,0x79172db6f967c906,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2396531c266066d0,0x1001210111001,[.raw 2 0x1f7757d 23 0x538052f052c0a240a220418041702160a030f13013a02]⟩,⟨2,0x93294f268424480,0x1002100111100,[.raw 2 0x1fdf55f 23 0x539053805340531052e052d0220061802161413012c02]⟩,⟨2,0x75285e04ceadf038,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013702]⟩,⟨2,0x23a544fb584a9e06,0x110101010002,[.raw 2 0x35dddff 8 0x12f020137020304]⟩,⟨2,0xc52d984c1520188,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13602013102]⟩,⟨2,0x4735474c63edaf9e,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩,⟨2,0x2cc8e80e8ea2ab50,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13402013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4093.length) := [(0x4b54090124b6c8bc,3,33),(0x8c315c271156f6b0,3,38),(0x826ccc9cb679b76a,3,40),(0x121c493a9c42e7c58,6,20),(0x1e8ee29bb706b9d00,10,31),(0x29d0eb7a8cf6ca74,13,31),(0x16d2c064c48aaac28,13,36),(0xb696032624555614,13,44),(0xb9698dd59c89349c,13,56),(0x275ce29ffcbfee94,14,16),(0x14dbe08ac19b6e4c,14,20),(0xddda60e8320ae810,14,34),(0xa917785d46587654,14,36),(0x342aa2565433b7a,14,40),(0xb6f3f2be9b0c0f9c,14,44),(0x159b71d9bfe5826bc,14,56),(0xf2c74af5c95eaf0,14,57),(0x103ce53697500de94,16,35),(0x2dfce8bc094b5680,16,46),(0x49e8b43b22e30d8e,18,53),(0x6ac80599dd25fe7c,19,35),(0x13a27ea4af76886e,19,53),(0x2c5ea4f2f34b3e38,20,24),(0x1fb1ac3097d7f718,20,32),(0x37a1669b5dfdac18,21,24),(0xb1ef9f8cbfe20210,21,44),(0x13bb1ef67197e168,22,35),(0xd05125995c0b0de6,22,44),(0x5caf58e501997cf8,22,51),(0x125916c411a5392fe,22,54),(0x2b9ff9688a66fb90,23,24),(0x14ae3f8dbe586c448,23,47),(0x12aa810806ed7d5c,24,24),(0x1047e08dd7b845fe,24,40),(0xcd9b77fd0c1a79e,24,42),(0x38974be92c4fa7a0,24,52),(0x454bf68987bb648,25,38),(0x26f88fe718c9526,25,39),(0x16239c851404aa604,25,52),(0x2db382ac74f9e258,25,53),(0xadc0b99563aac,25,56),(0x1640add2a2d4e0b34,26,35),(0x3f9bb13bc4848dc,26,39),(0xf572c6d6631906ea,26,43),(0x2d1f7619bbe573fa,26,56),(0x2dfce8bc094b5680,27,47),(0x103ce53697500de94,29,35),(0x920b28db33e07c28,30,35),(0x40226ddfc86d2e32,30,53),(0x24ba311e00258a18,31,46),(0xd43c0620556f408c,31,53),(0x1e1558a8047feb520,32,34),(0x245c4b3822857924c,32,36),(0x5803513f973201e,32,39),(0x122e259c1142bc926,32,44),(0x806ff01860c492d6,32,56),(0x1024cd8d336715b9c,32,57),(0x74d8b45530570314,33,53),(0x8b4e65c335c08838,33,56),(0x6edd6f611250f08,35,39),(0x3237549e00c880a,35,41),(0x119e1bc8618e7dd6,35,42),(0x19173c65dc99e711,39,46),(0x2472504a8d9b0d20,39,58),(0xdaaae2233550df5,40,46),(0x1f516f771d460ced,40,47),(0x29afa94258d3ec9,41,47),(0x3150d323b20b4e3,41,58),(0x1c9d957f43838391,42,47),(0x25b875a680fee1f27,43,46),(0x171ab5b38820e2831,43,53),(0xfa46622fa52cec69,45,49),(0x2c0e283a03ccd2a43,45,53)]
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
theorem conclusion : AffineWireTree.Solves t4093 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4093

namespace W113Vega13.C00.N4094
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4094
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4094.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2245fc1d35295d4f0,0x1001010110021,[.raw 2 0x1f775fd 10 0x13a0137013506012d02]⟩,⟨2,0x14c019aafb5bfea20,0x1001210110001,[.raw 2 0x1f775fd 36 0x1873a78390a380f36233401912f01a52c032902ac24322206196a180414028e1b012d02]⟩,⟨2,0x9d82cb901509d490,0x1001010121001,[.raw 2 0x1f7777d 8 0x13a020135020204]⟩,⟨2,0x500ddf3f4dbd18f10,0x110201001110,[.raw 2 0x35fdf57 36 0x12d0201873a78390a380f36233401912f01a52c032902ac24322206196a180414028e1b]⟩,⟨2,0x4ca5877574d8e038,0x110101020110,[.raw 2 0x35ddfd7 8 0x135020204013a02]⟩,⟨2,0x15a367157c64790c0,0x112011000011,[.raw 2 0x35f5ff5 23 0x12c020539053805340531052e052d0220061802161413]⟩,⟨2,0x4fcae2f6431eef2b8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xbb9ab1aec4837d60,0x1002100111100,[.raw 2 0x1fdf55f 23 0x539053805340531052e052d0220061802161413012c02]⟩,⟨2,0x39f8c64093a80c8bc,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013a0137012d06]⟩,⟨2,0xe42397640a8bfa70,0x110101011002,[.raw 2 0x35ddd7f 10 0x13a012f012d06013702]⟩,⟨2,0x699c71b60f9102ac,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13402013302]⟩,⟨2,0x27d4da839301682c4,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13602013102]⟩,⟨2,0x20cd9ad5700c7d34,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4094.length) := [(0x10c1430cbbe1ae092,2,39),(0x21469f5c49e2e6750,7,22),(0x1af08fdb1c1d1c3d10,10,31),(0x8acb445904e4134e8,13,36),(0xf0d06b124b1acd24,13,44),(0x39439b9f37f93c620,13,56),(0x2641c01a87f7006c4,13,57),(0x29a056c3716ff01f8,14,20),(0xfb0abec465f99fef0,14,36),(0x7ae9ee4a9028c3a,14,39),(0x8a619928cbc6f930,14,40),(0xcf332ff5e6d5e5fd0,14,44),(0x2074f0f6ad4603988,14,54),(0x984f3917cbf19fad8,14,56),(0x681cd67b217758bc8,14,57),(0x2b4123eb97e137f60,16,46),(0x33c9cba8a9c6988b4,18,47),(0x5d0b9329c4a8ac0c,18,53),(0x3e7de8f2023b48484,19,53),(0x1a26fcc16b312b5e8,20,24),(0x8123266df3deaf18,20,32),(0xcb09d7ae4a4385a0,22,25),(0x5571b9d8fa26f8168,22,44),(0x5571b9d8fa26f8168,22,54),(0xd3f9f5515496aa64,22,58),(0x4351f6eb230940760,23,24),(0x7bf6ccaeede114e20,23,47),(0x4367aa4865ba09b88,23,53),(0x13b0597202a13a920,24,28),(0x9eba9dca0e0af478,24,40),(0x81c932814e5397c0,24,42),(0x76cde44bcd53d6e58,24,57),(0x872fd4096d76b6878,25,52),(0xc36560ba8be0f2908,26,35),(0x9296738f386f4fc,26,39),(0x56f2334653b64b970,26,43),(0x46599430be6350b50,26,56),(0x6a1386e844c1e5360,26,58),(0x15c6a0b3a8fb97070,27,35),(0x940f89e5dce96228,27,47),(0x21b6f1e5304852440,27,53),(0xaba655b30ac74a88,28,35),(0x4c3030e7e1d8adfa8,29,35),(0x5d7882a6ef0049108,29,47),(0x19c1657484a554f90,29,53),(0x118e5f2a9da54411c,30,53),(0x6aa7c9f4b5062db54,31,47),(0x4f097c43392fc474,31,53),(0x1941eed9aaabca0070,32,34),(0xc1f54ddf608533a70,32,36),(0x25824f95fb54f2968,32,44),(0x17ea188d6e125e498,32,53),(0x283dbff69c46d7060,32,56),(0x89d9149ed55d897d0,32,57),(0x147eef795cb529a00,33,36),(0x50d7bfdb0a27ac4c,33,39),(0x19db4598501fbf148,33,52),(0x8212c4ffe6c1e9d20,33,56),(0x1400f9349f197e68a,35,39),(0x1aaa7f7cd65a51df0,35,41),(0x49ccff70d802a0ee,38,45),(0x375b3eeb25e9b7ef,39,45),(0x302d59f09896510a,39,46),(0xdb3c8845534599c9,39,53),(0x34b877250e5a842a,40,46),(0xa2dad745a9415732,40,47),(0x117d5b59ca58e7bc4,40,58),(0x60cc6d44e11a3572,41,47),(0x4beea84df7ee9da,42,53),(0x42cf6ed35d9e2cc90,43,46),(0x437d098afec0df3cc,46,56)]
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
theorem conclusion : AffineWireTree.Solves t4094 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4094

namespace W113Vega13.C00.N4096
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4096
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4096.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xe047f59,0x110101010002,[.raw 2 0x35dddff 8 0x12f020137020304]⟩,⟨2,0x78cf59c,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013702]⟩,⟨2,0x95ffc5e,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133012b06012c02]⟩,⟨2,0xfee754,0x201101111000,[.raw 2 0x3f5d57f 10 0x131012c012b06013602]⟩,⟨2,0x52042c8,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13102013602]⟩,⟨2,0xed3c600,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13602013102]⟩,⟨2,0x4935c2a,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩,⟨2,0x3230c67,0x1101002010011,[.raw 2 0x177fdf5 6 0x13002013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4096.length) := [(4560,0,0),(7851,0,1),(7551,0,2),(9504,0,3),(8634,0,4),(8280,0,5),(7299,0,6),(8440,0,7),(7583,0,8),(8158,0,9),(8451,0,10),(8487,0,11),(8359,0,12),(4325,1,1),(8994,1,2),(7699,1,3),(8033,1,4),(8141,1,5),(8344,1,6),(7769,1,7),(7968,1,8),(7923,1,9),(7926,1,10),(8096,1,11),(8676,1,12),(5151,2,2),(6905,2,3),(7247,2,4),(8029,2,5),(7508,2,6),(7974,2,7),(7454,2,8),(7387,2,9),(8465,2,10),(8813,2,11),(8630,2,12),(5578,3,3),(9128,3,4),(8778,3,5),(7733,3,6),(8825,3,7),(7353,3,8),(8442,3,9),(7880,3,10),(7390,3,11),(8685,3,12),(0x90e8722,3,24),(0x797f1936,3,43),(0x270e591a,3,44),(0x86d1b32f,3,47),(0x1f5c13fb,3,54),(0x5515a7f4,3,56),(0x7bdc90e3,3,57),(4969,4,4),(8199,4,5),(9368,4,6),(7147,4,7),(8239,4,8),(9098,4,9),(6432,4,10),(7088,4,11),(8951,4,12),(4232,5,5),(8108,5,6),(8395,5,7),(8136,5,8),(8034,5,9),(8294,5,10),(7776,5,11),(8322,5,12),(5517,6,6),(6897,6,7),(9397,6,8),(9501,6,9),(6034,6,10),(6460,6,11),(8655,6,12),(4919,7,7),(8100,7,8),(7915,7,9),(9660,7,10),(8954,7,11),(7328,7,12),(0x5e602c23,7,55),(4807,8,8),(8595,8,9),(7939,8,10),(7696,8,11),(7780,8,12),(4681,9,9),(7048,9,10),(7553,9,11),(7859,9,12),(5427,10,10),(9914,10,11),(7015,10,12),(5113,11,11),(7263,11,12),(4755,12,12),(0x961db68e,12,43),(0x71b3f8,18,24),(0x7ef749b,18,53),(0x1f7ce36,18,57),(0x184ae293,20,43),(0x62d61b1,22,36),(0x92c357,22,39),(0x12ba625a,22,43),(0x9e848b1,22,44),(0x20296860,22,54),(0x8b309ed,23,53),(0x11b2b9c9,24,25),(0x131e6923,24,31),(0x1233a6f6,24,35),(0x41025041,24,36),(0x168f3d4,24,39),(0x122369b,24,43),(0xf16fcc9,24,48),(0x415276,25,29),(0xc6163f2,25,45),(0x83a60d9,25,46),(0xbc275c8,25,48),(0x4bede6f,25,52),(0xde822f3,25,55),(0x10dfe90,26,43),(0x23e8432,29,35),(0x55ae53b,29,36),(0x1660f079,31,34),(0xbef754,31,39),(0x24a3d10d,31,53),(0x12792bdc,32,36),(0x4129a83,33,43),(0x57dfa15,34,56),(0x43588b6f,35,36),(0xdbe62c2,35,45),(0x9e2ad045,35,55),(0x83c5ef,36,43),(0x41059213,36,46),(0x9dc49363,36,47),(0x63a2c640,36,52),(0x2bddbb7,36,55),(0x28de29c0,36,56),(0x153bea723,36,57),(0x47373dd,39,45),(0x27f4daa,39,46),(0x60cf812,39,55),(0x5cf6f70,39,57),(0x290e9c7,40,45),(0x3c391f0,40,55),(0x44bac97e,43,43),(0xe483abd,43,45),(0x40ed784a,43,46),(0x41f89440,43,52),(0x77480220,43,57),(0xd5906fc,44,45),(0x893c9feb,44,46),(0x1ea3e2da,44,47),(0x2794b3c6,44,56),(0xc5a77e4f,44,57),(0x363d10b1,45,54),(0x16a9e04,48,56),(0x4700344a,48,57),(0x707671e,52,55),(0x149a1428,53,55),(0x4d208b,54,55),(0x908e36b5,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x72627,![5,-8,-33,-11,3,8,24,11,40,24,-19,-6,-36]),(0x190605,![40,2,-8,21,12,-4,-37,-11,-22,-34,15,17,27]),(0xe8f2a3,![1,-1,-3,4,2,2,1,1,1,1,-2,-4,1]),(0x1feebf,![7,-8,-29,40,17,15,14,7,10,6,-16,-35,14]),(0xd4011,![12,-12,-5,14,-23,2,-39,40,-6,-7,37,27,-22]),(0x31194,![16,-17,-40,12,21,-3,11,-3,9,22,-3,4,-23]),(0x2fe7a,![13,3,7,40,10,5,-8,0,-35,7,-10,-7,13]),(0x4868c,![4,-2,-11,0,24,-11,28,-5,11,26,-40,-10,7]),(0x815ac,![16,3,31,9,33,-11,-34,-19,-40,-8,-25,27,23])]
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
theorem conclusion : AffineWireTree.Solves t4096 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4096

namespace W113Vega13.C00.N4100
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4100.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x26f82,0x110101010002,[.raw 2 0x35dddff 8 0x12f020137020304]⟩,⟨2,0x1e2d6,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013702]⟩,⟨2,25240,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,71292,0x110101011200,[.raw 2 0x35ddd7f 6 0x13c02013702]⟩,⟨2,0x2c96a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1f7f7,0x110210001111,[.raw 2 0x35f7f55 8 0x13a020004013402]⟩,⟨2,0x2fd7d,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13602013102]⟩,⟨2,12361,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x13002013a0139012f022308]⟩,⟨2,81521,0x110210001110,[.raw 2 0x35f7f57 10 0x13a0201370131012f06]⟩,⟨2,18748,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13402013a020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4100.length) := [(2922,0,0),(4553,0,1),(5183,0,2),(5365,0,3),(4847,0,4),(5849,0,5),(5524,0,6),(5214,0,7),(5685,0,8),(5083,0,9),(6073,0,10),(4947,0,11),(5682,0,12),(3207,1,1),(6270,1,2),(5402,1,3),(5568,1,4),(4428,1,5),(5531,1,6),(5349,1,7),(4860,1,8),(6726,1,9),(4148,1,10),(6076,1,11),(5319,1,12),(2934,2,2),(5420,2,3),(5619,2,4),(4838,2,5),(4961,2,6),(5806,2,7),(4922,2,8),(5628,2,9),(4739,2,10),(5763,2,11),(5500,2,12),(0x461408,3,3),(5365,3,4),(5349,3,5),(5361,3,6),(5360,3,7),(5407,3,8),(5342,3,9),(5407,3,10),(5389,3,11),(5340,3,12),(0x2aa2e2,3,24),(0x464711,3,35),(0x6e584,3,44),(0x68b71,3,46),(0x41683a,3,47),(0x1adc03,3,51),(2989,4,4),(5348,4,5),(5475,4,6),(5219,4,7),(5134,4,8),(6089,4,9),(4349,4,10),(5511,4,11),(5349,4,12),(3066,5,5),(5539,5,6),(5554,5,7),(5813,5,8),(4665,5,9),(5959,5,10),(4639,5,11),(5336,5,12),(2575,6,6),(5032,6,7),(5475,6,8),(4835,6,9),(5921,6,10),(5623,6,11),(5208,6,12),(2175,7,7),(5216,7,8),(5684,7,9),(5258,7,10),(5798,7,11),(5866,7,12),(2874,8,8),(4779,8,9),(6189,8,10),(5127,8,11),(5290,8,12),(2811,9,9),(4521,9,10),(6097,9,11),(5262,9,12),(3577,10,10),(4736,10,11),(5288,10,12),(2864,11,11),(5132,11,12),(2810,12,12),(97844,18,47),(0xa3f6e,22,36),(3215,22,39),(12348,22,40),(0x871d1,22,43),(0xc42dc,22,44),(22221,22,51),(0x7ae27,22,54),(0x3d3c6,22,58),(69117,24,25),(0x1d179,24,36),(0x3b9ef,24,45),(15314,25,53),(36019,25,56),(98955,25,58),(0x47012,26,35),(24364,26,39),(0x1f82b,26,44),(65832,26,54),(0x297b9,26,58),(0x2836b,29,35),(0xf5083,31,53),(87964,31,58),(0x338e8,33,44),(0x46bef,34,43),(0x1e9198,34,47),(0x10afb0,35,36),(0x1a3d84,35,43),(0x2c149b,35,45),(0x363f0,35,48),(0x362bbe,35,55),(0x25148a,36,46),(0x109b24,36,47),(0x7b17c,36,53),(0x2230e8,36,60),(31707,38,59),(52673,39,46),(68311,39,59),(20650,40,45),(19088,40,59),(0x34688,43,43),(0x158be0,43,46),(0x2e3aa,43,48),(0x85dae,43,52),(0x1267bd,43,53),(0x2673c,44,44),(0xef2ed,44,46),(0x10b7b2,44,47),(0x82b00,44,51),(0x1f575,44,53),(0x44088,44,58),(0xc1c10,44,60),(38416,45,48),(0xed94a,46,48),(0x367a9,46,51),(27699,46,57),(0x28de1,47,48),(0x3356b,47,57),(0x98545,48,48),(0x10f69b,48,53),(0x47b71,48,54),(21079,48,59),(0x7218d,52,52),(0xc3c6a,53,57),(0x7ed10,53,59),(0x89a0e,54,59),(0xefc9d,55,58),(0xb8877,57,60),(0x65d79,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(491,![4,21,-7,0,10,13,-39,-40,-10,-26,13,28,12]),(1649,![15,21,-17,0,17,-9,-11,40,-4,-27,3,-4,-13]),(273,![21,-36,-20,0,-17,24,7,-5,19,-28,40,-21,1]),(866,![8,20,2,0,-34,-40,12,-2,2,7,38,23,-10]),(750,![22,-5,29,0,-23,-4,-24,19,-13,-1,-4,-9,40])]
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
theorem conclusion : AffineWireTree.Solves t4100 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4100

namespace W113Vega13.C00.N4101
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4101.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xbd92f3ba3a990cfa8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x204f022088458bf6,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b02233c0a380f350a310a2f142d01280a23041908160e15060d4119]⟩,⟨2,0x43fb5c69eac008b00,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13602013102]⟩,⟨2,0x8e74d010c085864,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩,⟨2,0x310b17b37eacba4,0x110210001111,[.raw 2 0x35f7f55 25 0x693c693a01822e01283e1f0a1d0a1b141a1410029d13013402]⟩,⟨2,0x2b224c737fa881d3c,0x110201001110,[.raw 2 0x35fdf57 22 0x12d025a3c412f322e012a02290a192e180a17018c11]⟩,⟨2,0x3850a741f6296e168,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d020a3c0535052e0a22021a04190218020d1411]⟩,⟨2,0x2202318b2fc88fc22,0x210101010001,[.raw 2 0x3ddddfd 12 0x12f02013a01390130022308]⟩,⟨2,0x546f2d955727357fa,0x110101010002,[.raw 2 0x35dddff 8 0x12f020137020304]⟩,⟨2,0x110911a29dcdaedec,0x110201011001,[.raw 2 0x35fdd7d 26 0x12f020304553c6e3b193a022a0a1a0a1936180a140a1301a013]⟩,⟨2,0x1f80641a640740b94,0x110201000011,[.raw 2 0x35fdff5 26 0x13c012f012d06012a01290128012701261421141a461801af11]⟩,⟨2,0x4d202b089eb98806,0x110201001011,[.raw 2 0x35fdf75 33 0x13c012f012d020308053c0a3b2d37053614351e2f01260a23021d02191c183c17]⟩,⟨2,0x6e39455d90f8284,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1915a44da7876050,0x1001010111021,[.raw 2 0x1f7757d 25 0x2d3c23350a2e01280a23161a04190418020d64034b15013b02]⟩,⟨2,0x1d42276fd64b02220,0x1001210110001,[.raw 2 0x1f775fd 22 0x5a3c412f322e012a02290a192e180a17018c11012d02]⟩,⟨2,0x37363e0658d6ec50,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x13002013a0139012f022308]⟩,⟨2,0x2e2cb01cadcc4d30e,0x1101001010012,[.raw 2 0x177ddf7 10 0x13002013c0138012e06]⟩,⟨2,0x2483f0199a1a01b6,0x1001010200111,[.raw 2 0x1f77fd5 12 0x13702013a0131012f022308]⟩,⟨2,0x32c259c1270e8d2b2,0x1001010201111,[.raw 2 0x1f77f55 14 0x13702030401390135012f022308]⟩,⟨2,0x183f996a106ad0716,0x1001010210011,[.raw 2 0x1f77df5 27 0xa3c0535052e0a22021a04190218020d14110139012f012d022308]⟩,⟨2,0xb8d0ae4cf5a64cce,0x1011010200011,[.raw 2 0x1d77ff5 10 0x13c020a04012b020604]⟩,⟨2,0x24566c3909c4f120,0x1011011200011,[.raw 2 0x1d75ff5 29 0x233c0a380f350a310a2f142d01280a23041908160e15060d4119012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4101.length) := [(0x1942cde970ea63c40,3,40),(0x13d487278dd0acce8,13,18),(0x64bf71e69670adb00,13,31),(0xf084bcf43cb9754,13,40),(0x130d28fe9449b7aa,13,44),(0xb80b9b41b60137796,13,48),(0x2f9cc9b7d804709f2,13,60),(0x1878a0a93cf305f68,14,14),(0x2cd47117cec315560,14,20),(0x302e6afd8af3fdbc,14,22),(0x10f31aaaa2c6f2224,14,29),(0x72f8d983dc8b0254,14,40),(0x2cc167ca697a944ae,14,51),(0x779a5b73229dd4fc6,14,58),(0xeef0722aaa0e50d5e,14,60),(0x79edd32a1b71644,16,24),(0x79edd32a1b71644,16,32),(0x5c28e5f5f898ed05c,16,46),(0x130d28fe9449b7aa,16,59),(0x11abf2cc64cf7f138,18,24),(0x10571e22e37a9a104,18,46),(0x56d012d4a0b3006e2,18,53),(0x1453daa4de837fbe,19,53),(0x3a4a82887be6859ac,20,35),(0x2d3a6b31cb0151c2c,20,56),(0xfc452e9c22963d84,21,56),(0x569f1fe13201384e4,22,44),(0x569f1fe13201384e4,22,51),(0x34ffd5b4aaca21122,23,47),(0x1aa3918b93b3d3e1a,23,53),(0x1b08cc4a59fea0c0c,24,25),(0xaf33bb49ec03e98c,24,39),(0xfeb1381d4ebff6e2,24,40),(0x20358eda75838e6e,24,42),(0x814d74d442ffedcd8,24,52),(0xa111fe561f5b4a7e,24,60),(0xd6b58942e9b6d0,25,38),(0x4196aa47a446313a,25,40),(0x4487c6bda01d10e10,25,52),(0xb4e9c327c8dbb550,26,39),(0xa8629369e59000306,26,43),(0x261a51fd28936f54,26,51),(0x16c995441a941a2f12,26,60),(0x45240d579311aedfe,27,47),(0xbf4da4368b4cc5962,29,47),(0x45240d579311aedfe,31,53),(0x209f5a62256fee3732,32,43),(0x89206eb1e87e7beae,32,56),(0x1a906c30d75c76933e,32,60),(0x1166d8656c3bb9c0a,33,45),(0x53bce32f0af3e940,35,42),(0x3a8e85791fdec2d1,38,47),(0x3edc25198d948e7d,39,45),(0x1ad1a04296aa7df9f,39,46),(0xfd54c30a532bfb56,39,53),(0x10303ef3ea170d579,39,56),(0x2af14fb3435b7ce85,39,59),(0xe10fbac62346a33a,40,46),(0x8451cbb8be1658a5,40,47),(0xd8977d616e0b8e21,40,56),(0x38be96c3f4cc5222,41,56),(0xa8bcc3405df58ad6,42,53),(0x1a7b00b642599574b3,46,51),(0x2d876b1d391757b6a,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4101 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4101

namespace W113Vega13.C00.N4102
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4102.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1ca2e1bea7b110f2bc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x32f13bd7feeb42240e,0x110101010002,[.raw 2 0x35dddff 8 0x12f020137020304]⟩,⟨2,0xbb43a9ec692c779e,0x110201010001,[.raw 2 0x35fddfd 8 0x12f020139020104]⟩,⟨2,0x8258145c13c84f016,0x1001010110021,[.raw 2 0x1f775fd 10 0x13b0137013506012d02]⟩,⟨2,0x18332d9d1d4f5fdca,0x1001210110001,[.raw 2 0x1f775fd 14 0x13b013a01370134012f0a012d02]⟩,⟨2,0xb99663732a0acc000,0x1001010111002,[.raw 2 0x1f7757f 6 0x13b02013202]⟩,⟨2,0x3e6cfb0d6f779f50c0,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13602013102]⟩,⟨2,0x1254660b21c9972b8e,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013b02]⟩,⟨2,0x17d185ac0563558542,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d02013b0137013506]⟩,⟨2,0x4b4583f043217aefe,0x110201001110,[.raw 2 0x35fdf57 14 0x12d02013b013a01370134012f0a]⟩,⟨2,0x70c6558962856c05e,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩,⟨2,0x9da86e3893c628d9c,0x110201000111,[.raw 2 0x35fdfd5 10 0x13202013b013a013406]⟩,⟨2,0x66704567248337340,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13402013302]⟩,⟨2,0x1024c4a5a238826904,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x13002013a0139012f022308]⟩,⟨2,0xaf262c4e1e0091c44,0x1001210111000,[.raw 2 0x1f7757f 10 0x13b013a013406013202]⟩,⟨2,0x1e385cabfe4c76dad2,0x110101211000,[.raw 2 0x35ddd7f 12 0x13a0131012f022308013702]⟩,⟨2,0xe1a0c68db37f6f2e8,0x1101002010011,[.raw 2 0x177fdf5 6 0x13002013802]⟩,⟨2,0xdc92279e5e404e84e,0x1001010200111,[.raw 2 0x1f77fd5 12 0x13702013a0131012f022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4102.length) := [(0x74a2d52077dfc5170,3,40),(0xbe68b70cc2f651b0e,13,44),(0x102e6f91bbf6bd24c2,13,48),(0xbe68b70cc2f651b0e,13,54),(0xc74cc4e14f3b67ed6,13,57),(0xb655f2e3ee45abd5bc,14,34),(0x3a5f48ed8dc091b9dc,14,36),(0x15a7f6cbd1de79958,14,39),(0x5b2fd35ac4928c3a,14,40),(0x1d2fa476c6e048dcee,14,44),(0x5b6f2ae09be8f2b426,14,48),(0x2b4776ba8fc97d682c,14,53),(0x810cc715d733fe527a,14,58),(0x5425068bc1863c933c,17,53),(0x91e51df80c0ebc4ec,18,24),(0x30f9ba36c694ae4784,18,46),(0x43188a0c06f5099be,20,56),(0x2bcd408ae90f74c3ce,21,44),(0x6f7a0c700fa30d34,22,25),(0x446aa90ce5583e394,22,31),(0x1eb69137ec5794d6d0,22,43),(0x6ef05088cfb09c366a,22,44),(0x3632cea4ff3247d002,22,48),(0x247eb302c1dd8c853c,22,51),(0x763ede10f6e28474fc,22,54),(0x1acfb3305af991c0d6,22,59),(0x4d78aa83514f298f8,24,25),(0x66f5a4fde6beadc2ae,24,52),(0x3a88ad89493d882b58,24,57),(0x96bf49580350d333b2,25,52),(0x1bd22fb83e5713223c,26,35),(0x300f885d6ab26949a,26,39),(0x3a99c66eb216a551c8,26,43),(0x497f5db0b11b82ee2c,26,59),(0x44edac617d74188986,29,47),(0x1c167442cac1175bf4,30,35),(0x45f68dfd4eb1d9d72c,31,47),(0xfe182d4536d2875d2e,31,53),(0x6e9a8136eb3ac93f10,31,59),(0x43289fd2c7d7b36618,32,34),(0x5bc1395991a05861a0,32,36),(0x2de09cacc8d02c30d0,32,44),(0x1945f6b88d3c65bc92,32,58),(0x4e1e546eca3f13b4,33,39),(0x1a69549de61092e5fc,33,57),(0x1aafd4475962fd0b6f4,34,35),(0x20f99b7c4897b04f2,35,41),(0x1db190f352e8ea6fef4,35,43),(0xef2d01531b4977e7a2,35,58),(0x11c71a2f6800302cd2,36,46),(0x2c86171234acf8969,38,48),(0x902a915ee354ae8c5,39,45),(0xfde5657c1788b9545,39,46),(0x5ac396f7160bd6c72,39,56),(0x2a1c6642cc24a04f3,40,46),(0xe14f84d1784823184,40,47),(0x30b9402f87cc695d9,40,59),(0xadd1f76392abe7e8c,42,53),(0xe659e4d3d8b23c559e,43,46),(0xe3b3d77a756f354db8,43,53),(0xb0459b1eb43b8edc54,44,56),(0x773698225f429fa4de,45,52),(0xa36ea1dc05a2254166,46,54),(0x80fc65a799290066b0,46,58),(0x98f9d29610b3c9290c,48,48),(0x42dc3a9078f7ec603f,50,53),(0x30d1c7805b0e94f7a6,56,56),(0xd3508bc9a6077e765c,56,57)]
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
theorem conclusion : AffineWireTree.Solves t4102 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4102

namespace W113Vega13.C00.N4103
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4103.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xf4b8d2e0e7ca64,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xacef17456e6ef98,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xf0df48b8b0ea344,0x110101010002,[.raw 2 0x35dddff 8 0x12f020137020304]⟩,⟨2,0xcf07a323a5a008,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013702]⟩,⟨2,0x1ba50e9a90cbb48,0x201101111000,[.raw 2 0x3f5d57f 10 0x131012c012b06013602]⟩,⟨2,0x10b6a40d51870f2c,0x110102001110,[.raw 2 0x35dff57 8 0x12d02013a020704]⟩,⟨2,0x943e134bb9996c,0x1001210101100,[.raw 2 0x1f7775f 23 0x13902053505330a2f052d0a240a220221041d04191913]⟩,⟨2,0x7ca927e6686fa30,0x110101211000,[.raw 2 0x35ddd7f 14 0x1390135012f022302030a013702]⟩,⟨2,0xd2a85c87b652484,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13602013102]⟩,⟨2,0x1f5791575dab678,0x1210010000111,[.raw 2 0x1df7fd5 10 0x136020131012c012b06]⟩,⟨2,0x19c26c667836390,0x1001012110001,[.raw 2 0x1f775fd 8 0x13a020704012d02]⟩,⟨2,0x9de78be71a47dd4,0x1101002010011,[.raw 2 0x177fdf5 6 0x13002013802]⟩,⟨2,0x1ea1229f0ec652c,0x1001010200111,[.raw 2 0x1f77fd5 14 0x1370201390135012f022302030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4103.length) := [(0x2870261fe2017384,3,46),(0x18362bc675a6bbd8,13,36),(0xa9d4ded41199d0c,13,43),(0xad7890ba61bc610,14,45),(0x1ed923029777fba0,14,53),(0x1fa84f7a2be526,15,43),(0x15381be8ed439e20,16,35),(0xf52920d4fa76a0c,16,54),(0xeb0cada6b47e8c8,16,58),(0x2797780708ac38c,18,46),(0x15345e62c02539b8,19,35),(0x66fd44656216704,20,56),(0xd338f00a624e3f4,20,58),(0xd6611c0a272b284,22,43),(0x8f3471674b63ce4,22,44),(0x11622c5d12e8fddc,22,45),(0xe2f07a08f4d71b8,22,51),(0xf72e93653a0d738,22,54),(0x4905ca1bedfc784,23,47),(0x4751648d8a5b5bc,23,58),(0xee9ff6bd10a688,24,25),(0x5b4d59c500c197e8,24,36),(0x9dfc950eb739f8,24,39),(0x229392fe5eac9a2c,24,44),(0x7657ec1aec319b8,24,48),(0xa610487b0163ddc,24,49),(0xadd56a22f6a05e4,24,52),(0x44941aa46681418,24,57),(0x52de432897f9fb8,25,25),(0x19206e50f6f999c,25,40),(0x1248cc8750f484c8,25,53),(0x7311019a41c89b8,25,58),(0x15adbf46321d40,26,39),(0x158407ea92bf4e4c,26,43),(0x287639cbef412ec,26,48),(0x999c78eae3bf004,26,54),(0x1f0898c581c55a4c,26,57),(0x135bef0fb7634be,29,43),(0x13c9c42cb5358b34,29,44),(0x44ad51fbd45ffa0,29,47),(0x1bc95273d3690158,31,35),(0x38de2c2f1e695bf0,31,53),(0x216fa78fb69cc2b8,32,34),(0x335f927d08671268,32,36),(0x1a195e4ee48de748,32,43),(0x12641f5921f8289c,32,45),(0x8b9905971d50120,32,57),(0x81ff9f39d9ae3ce,33,43),(0x10758e21980050,34,54),(0x208e7f1808144968,34,56),(0x53b1d85f71eb8d0,35,55),(0xc664813c7be6a190,36,47),(0x2990458d1bbfae8,38,45),(0x1048c2e112082f0,38,53),(0x1a7de28b3db3bbc,39,46),(0x4eef7bb106efd0a,40,46),(0x199fc46d194747e,40,47),(0xb743d580684f6,40,53),(0x1a09d069e31ce6c,42,53),(0x274517989aff0625,43,46),(0x51a13ec377a49955,43,53),(0x40cba6eaea46ef64,44,44),(0x6eb64dac09f86600,44,46),(0x15e004070c95d208,44,53),(0x8b297f39923befe8,44,56),(0x30e15ae03fee0c50,45,45),(0x4a9f638750eeb4dc,45,46),(0x16137485617761f2,46,51),(0x43ed32b79b05aba2,46,57),(0x116799b1becb3cc0,48,48),(0x269f4707d1121a0c,48,54),(0x9a06052dc0ce804,48,58),(0x1b7a8f51b373d3b6,49,58),(0x1c9da8a74a246c48,51,51),(0x2317e7640b30f1f6,53,57),(0x362128f8c0e23e82,53,58),(0xa1bdf773d965064,54,55),(0x5f73ef579200d762,56,57)]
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
theorem conclusion : AffineWireTree.Solves t4103 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4103

namespace W113Vega13.C00.N4107
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4107.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5d8bd2fb2cd74f43ef44,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340133012c06]⟩,⟨2,0x9a47fbfc67c856e2f64c,0x110201000110,[.raw 2 0x35fdfd7 21 0x138020537052f052c0a240a220418041702160f11]⟩,⟨2,0x21c2f669bb083e5bdb8c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102013902]⟩,⟨2,0x765fade1757683ec674,0x201101110000,[.raw 2 0x3f5d5ff 10 0x134012c012b06013302]⟩,⟨2,0x1092384e4fc4df0cbeb8,0x1102111000,[.raw 2 0x3f5f57f 10 0x1360201390134013306]⟩,⟨2,0x8b52e9028819348f96b2,0x110101020001,[.raw 2 0x35ddffd 21 0x12f02053905370535052d0a230219061802160a11]⟩,⟨2,0x21dd3584615655bce8c6,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201340133012b06]⟩,⟨2,0x18d70f0a1e2d8ba2aadc,0x1001210111001,[.raw 2 0x1f7757d 21 0x537052f052c0a240a220418041702160f11013802]⟩,⟨2,0x2fc054d7887daf097668,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13402013302]⟩,⟨2,0xe554605da5716636aae,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1340201390136013306]⟩,⟨2,0x1542f668640715a3d04a,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13302013602]⟩,⟨2,0x3a4ba55274eaf431a98,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1390134013306013602]⟩,⟨2,0x1d0a2aa1b43a59c8c478,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1340133012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4107.length) := [(0x19db222ee98f66bf7276,3,40),(0x433f88e7bcb54e55b26c,13,23),(0x76d9b429dd452fb740,13,25),(0x2c65a8ee83f9772bccd0,13,31),(0x94a2f3ec81ee1f805834,13,36),(0x83664b2c2a1abc826272,13,44),(0x4a983719b48df61afa92,13,47),(0x467ca9db6e0b2ee909cc,13,55),(0x2362884220def0527f70,14,22),(0xbbbaeccb16e7d4178cfa,14,44),(0x22e6741456fd315e9edc,15,55),(0x35b056c7db04a9131838,16,24),(0x848d841172b0bd9899c2,16,51),(0xe7543765af8f4b3ba340,16,56),(0xba9287c2a75e0f9f33f8,17,55),(0x88dedd57c876b9bf884,18,22),(0x46fc8925c906c7594a0a,18,53),(0x1193a5e5c59ab62f73214,19,35),(0x7990f035a9a21248be6a,19,53),(0xf3cdec41d20c17faeca,19,55),(0x32aae907f6ffb20dc754,20,25),(0xde72e56f0e6bac64ba0,20,52),(0x7d672db08375cb8c0ce4,20,57),(0x338eeb30aa99262ba2c6,21,47),(0x36b0a55f3fb9dfdea0de,21,55),(0xdff413d541d50fe4d7e,22,40),(0x299c8755023e3d84d86,22,42),(0x7dbbee91cd72643a549a,22,43),(0x4e18233e68383f08a938,22,47),(0x22e6741456fd315e9edc,22,51),(0x19e584fd148fb8f5e7f8,24,24),(0x5f1f42e2f48fda9ebfbc,24,25),(0x26a4a3f7c737e68c83e4,24,31),(0x1026c70a9eac3eb62aac,24,40),(0x1700a08ca611edbb6f8a,24,42),(0x7b5bd21de3ec36b24602,24,43),(0xa19f9b444700264da146,24,44),(0x44ec7d532db325e9fc2,25,39),(0x15a906ff851070691b6,25,40),(0x1081f3c12bfd11268ef6,25,52),(0x37510eb24e0812d58fc0,25,53),(0x6b44a22151fea5100a5e,25,55),(0x7e1c05c759027e9f5d1c,26,35),(0xad4ac7dad1ab4103fce2,26,43),(0x1e85d396649784b1fdf8,26,44),(0x7a970fadb0009e34042c,26,55),(0x146bf4c7a1e7b7881e7c,27,35),(0x64d3e83511b4f27cff74,28,35),(0x12c35796c9e3f57827a58,29,35),(0x5fb49118a8b3d1d7b734,29,47),(0x139025c7c5f37054bafb8,29,56),(0x10db2ab1718b32d7a3ad8,29,57),(0xbf4f453bd4c2aa557144,30,54),(0xeb4d745813786cc827e4,31,35),(0x5660eb74caf2805c727c,31,53),(0x269d0753a3d617e682d34,32,34),(0x276b8402d40f1384dbaa8,32,36),(0x3aa1e4f8c00d7838b148,32,43),(0x14bb7cb42a34d0827884,32,55),(0x2d2ce4cfe616edfc6766,32,56),(0x630587321fe4a07a6e,33,56),(0x2368722e1b57aadc940e,35,42),(0x1e84b91a1fe4b8e8ead,38,47),(0x16e415f82f354ab65b45,38,54),(0xac0e2f6646693e72ae5,38,55),(0xd2dbf2994ba0b7e8434,39,45),(0xe879938881a2108fdbf,39,47),(0x38f62d2bcd3d56ce16,39,49),(0x5098948dd6e55b7d2d,39,54),(0x4f61f7ebaed502cfd8,39,55),(0x3ef231d016a7a71a29a6,40,47),(0x4c9bab231f11440ce74,40,54),(0xd004325e21766bd5edbf,44,57),(0xa103c3ed1d1d9049c6dd,45,53),(0x8a95ec16188733ce4c76,49,49),(0xad5b71a466a4289eda66,52,52),(0x894480683b117e7e85ed,53,56),(0xe5f12bcbb1197b935a5c,54,54)]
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
theorem conclusion : AffineWireTree.Solves t4107 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4107

namespace W113Vega13.C00.N4108
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4108.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x90c5bfb51c9c9b8,0x110201000110,[.raw 2 0x35fdfd7 21 0x138020537052f052c0a240a220418041702160f11]⟩,⟨2,0xf6e2e2e9bbbef6,0x110201000111,[.raw 2 0x35fdfd5 8 0x132020139020704]⟩,⟨2,0x8a34db51c050ff6,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340133012c06]⟩,⟨2,0x1624c2ffb7f770e,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13902012c020204]⟩,⟨2,0x1b2feb83c1a5912,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020139020204]⟩,⟨2,0x1f84114dc4ab6a8,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13602013302]⟩,⟨2,0x14049d60e2587f8,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13402013302]⟩,⟨2,0x3e32e6d32790d94,0x1001210111001,[.raw 2 0x1f7757d 21 0x537052f052c0a240a220418041702160f11013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4108.length) := [(0x27dc2b3e19d143a,3,38),(0x354daa6119ed3da,3,40),(0x27868db24f94850,13,25),(0x34c84e437968620,13,44),(0x3bd0b510a58e95a,13,51),(0x643510770abb136,13,53),(0x4edd2d94f250c40,13,55),(0x2037990648a2dc4,14,22),(0x3bd70d94bb1c0b4,14,34),(0xc62d7e95daf8a06,14,44),(0x182861c478e8312,14,53),(0x5c4d8cb1f36e466,14,55),(0xe4c51bcdf351fea,14,57),(0x948c3228642e3e4,16,35),(0x87ef9992c83bd5a,21,44),(0x218d4fb95a3cd22,21,53),(0x487fc95f59b9830,22,24),(0x2518b730cff6fc4,22,25),(0x46e07f5cfaab118,22,32),(0x5881ad74586650e,22,47),(0x87ef9992c83bd5a,22,51),(0x6f071b9f9c64af0,22,56),(0xa2492e4d44d3d28,23,51),(0x508b3e15fd46f82,23,54),(0x506058fa3c49ac,24,24),(0x7e68ebd1919df8,24,31),(0x118bad1fdb4a4e68,24,34),(0x199709d2a200c3a,24,40),(0xc18f638e1ee410,24,42),(0x584b15032a92d02,24,44),(0x519e959d96580ac,24,57),(0xd9e67b5403d6f4,25,29),(0x2d863e40fdee18,25,38),(0x50a84b0ed1f182,25,40),(0x41c78ec51858aa0,25,45),(0x54e7cf56b99a850,25,47),(0x677870ffcfce46c,25,49),(0xd39891be80fbc38,25,57),(0x1c429162f4496b40,26,34),(0x21e0e42d7c192e,26,43),(0x107f8a919e55326,26,46),(0x21b574a19107f2,26,47),(0x15fb4cf78b08efe,26,56),(0x13ee38e8f954b06,26,57),(0x6fb071a3566c314,27,47),(0x1b16072c9bedd7a8,29,35),(0x1566096930edcb0,29,47),(0x15ecddaf3af56f58,30,35),(0xd958b990f2c296,30,54),(0x636984ab201b40a,30,56),(0x19e7cff5ba5d5bc,31,45),(0x1bc255544ba3d4,31,51),(0x1fdf22d4c6dd6e10,32,34),(0x11db9cec28e42264,32,36),(0x1e2260e8c5b0a,32,44),(0x2aa7d6ea3c65ffc,32,53),(0x144fda5a7950f34,32,54),(0x83e1608cda97b9e,32,55),(0xc09db8896a89782,32,57),(0x2e473376a579e2c,33,36),(0x3bd81309051d9e,33,51),(0x62e47062877d284,33,57),(0x7496cd3cbb87de0,34,46),(0xe3c57d5673b3d8a,34,56),(0x554deec4a3711c,35,41),(0x61d8b69117de69,38,54),(0x2f930f3079abf80,40,47),(0x9755e950bb32d1,40,51),(0xe72047751dc8b2,41,47),(0xd20a77a9aed988,42,46),(0x371b2fbe8f0c0b,42,56),(0xf82b61b96c61e62,43,56),(0x8e0ebe77aaecf95,44,47),(0x47d3fda3fa228d9d,45,53),(0x6bfc86fde0cded8,46,55),(0x1d9f7fa97a1cce5,49,54),(0x129d994c7d4cf91f,51,51),(0x60194384458f215,54,54)]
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
theorem conclusion : AffineWireTree.Solves t4108 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4108

namespace W113Vega13.C00.N4111
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4111.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x5b48ed2747e4fd76c4082,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013802]⟩,⟨2,0x40ece3457ac56eedb668c,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013802]⟩,⟨2,0xaf002c09dda21fddd5216,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x21edd26a85d1241b7f962,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x92e4a35e05a8d3f6702dc,0x110101020001,[.raw 2 0x35ddffd 21 0x12f02053a05350533052d0a230219061802160a11]⟩,⟨2,0x203b95d2725d683a1ca4e,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13602013302]⟩,⟨2,0x44a0df15b3173d1186b08,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13402013302]⟩,⟨2,0x4650ac38cf98d12ba7676,0x1001010112001,[.raw 2 0x1f775fd 6 0x13802012d02]⟩,⟨2,0xe444720988deeff1b7aa,0x1001010111002,[.raw 2 0x1f7757f 6 0x13802013202]⟩,⟨2,0x2b4734e83a64dcb1f156a,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13302013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4111.length) := [(0x2360bac3cc6e56155aa84,2,39),(0x44e4a9075f45bf6e8cda0,14,22),(0x1b56c6008fb06ed4d0de,14,39),(0x21fbbf7c7e8d4d264e42,14,42),(0x89c17f67eb9cb90d9b268,14,44),(0xda4ddc548fb27f815cd22,14,55),(0x322386b89569de054f98,15,36),(0x23245a2167adbad8891fa,15,55),(0x17570e63d84553b3ad46c,16,16),(0x22030efe1baeb741fcba8,16,43),(0x95f31bf06b4c0d73d7b4,16,45),(0x1281e2e046a7a7155904a,16,52),(0x7a259c5ccca34c043080,17,34),(0x1d276b5fae19b70adac4e,17,55),(0xb34f01323f9982a9f8710,18,53),(0x19b278c67afe07b473736,18,55),(0xc1839fc9e37c8dd65a85c,19,35),(0x1f25198a03d0804e5e2c4,19,43),(0x4bcb9e21fc03ab2c32f06,19,53),(0x2599018b0e027db0cb9e48,20,35),(0xb1f45728c874ed2c12d0e,20,47),(0x126ae92a93861e0923df80,21,36),(0x945fd29ea3747c3b7db8,22,40),(0x90be7c5f212de866a2f4,22,42),(0x1c09ea9eed7f3b2fbf591a,22,43),(0x4b8b26b2cdf851acbc146,22,44),(0x3149a2ebf3e1c17829f90,24,25),(0x1da1d2a6c181ca2e84e3e,24,39),(0x11d53a4985a5cab95011c,24,42),(0x1558168bd8ea606bc8ce38,25,36),(0xe9515451bf9ae2e39132,25,39),(0x7f03c4c8c3a2228f22f88,25,43),(0x938da5eca912a2ff13a8,25,52),(0xb607aa667c67fb2ed5836,25,54),(0xaac0b45ec753035e4671c,25,55),(0x8c78829bd4b406fd642e8,25,58),(0x119db0c227b12b070469ec,26,34),(0xb5a36f4363d540c93b1ce,26,55),(0x5080acebfd9a8d157f414,28,35),(0x5c6cbeebff7cc66f402d8,29,35),(0x997b2a1e5153765d74ca4,29,47),(0x4b1fa4fbf575f6ec1abc,31,39),(0x138a6421d398a95e32acc,31,52),(0xa48b535004830c6e076cc,31,53),(0x1068a88b0d900ef05b964c,32,34),(0x80dd4fdf9bd4289e79ef4,32,36),(0x4000cc66a1fec45be0e0,32,43),(0xe6149baa2f5979f1e080,32,47),(0x1b2d1386f15e9d9066ec6,32,53),(0x14a6edc7ede26c6db7e38,32,55),(0x45da0194f31b044866c04,33,36),(0x8b39196bd27d868233ab6,33,53),(0x600d4933acfda891fe,35,43),(0x4b7d8ea75434db8ebd960,36,38),(0x8c44f8b050b11192943c,36,39),(0x86339cef7f319db1fece,36,41),(0x8cf0d9e5f0e9813aea366,36,53),(0x1325245360e0edddd2b2e,38,44),(0x1f5f7b49b03550414f68b,38,47),(0x4086be360611a9d73d681,38,54),(0x2192b2e57168334ce6d43,38,55),(0x620311a8f36bbe9f2193,39,43),(0x221a4bb44faa7a9ab98a7,39,45),(0x12ed9ba3addc0ab72a068,39,50),(0x138f9dad3b4bb307d5ff5,39,57),(0x3af66bd74766655eeb5b,40,46),(0x5559e61706f7e8a5ca56,40,47),(0x1ac7fce41cf881b805a51,40,56),(0xe21ad873e2ef7b71c63a,40,57),(0x6347fb27ee992ef9af22,42,45),(0x3613b2036c88b0f3bb358,42,57),(0x2e1680a53e6bca76b1da,42,58),(0x378a622b6cd5cde6ca1124,43,43),(0x14fd60628b2f88de4f5f7d,44,44),(0x1affe7767ada096a9a9f43,45,53),(0xa5db46079848e2bfa558a,46,47),(0xcd8fe3ecf99aacc36e36,47,53),(0x1437ba47519aff866afd91,51,51),(0x2a6de79177a5f612d45ee,51,55),(0x5506d52d2feb6a93b09fb,52,53),(0x51c47229309b3efdfc2e7,53,53),(0x11e90be5de3fc36715de9,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4111 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4111

namespace W113Vega13.C00.N4112
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4112.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xeba0bc0260cdeafc24,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013802]⟩,⟨2,0xeef744f1a24cfa3f24,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x224665c235215fec680,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x56f13eb533d64ffea0,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b02053a0a34052f052d0f2c0a240a23041906160a0c1415]⟩,⟨2,0x1f74b5f92dbf5f91e94,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013802]⟩,⟨2,0x5965cdf15d6aeed808,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13602013302]⟩,⟨2,0xf4dd1f058051432510,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13402013302]⟩,⟨2,0xb7cac8319abd97b818,0x1001010112001,[.raw 2 0x1f775fd 6 0x13802012d02]⟩,⟨2,0xf3b41135f0a33381d0,0x1001010111002,[.raw 2 0x1f7757f 6 0x13802013202]⟩,⟨2,0x1872d6de9a29042a0d0,0x2101001010011,[.raw 2 0x377ddf5 6 0x13002013a02]⟩,⟨2,0x9c6ebb5cc8b5ee6748,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13302013602]⟩,⟨2,0x440f39678a54a2c540,0x110101020010,[.raw 2 0x35ddff7 8 0x135020138020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4112.length) := [(0x294a87e1855a40aca9c,13,47),(0x340e532e94898c3d5b8,14,44),(0x1816321c04ee90e358,14,45),(0x1fb8d54d2b16cad0794,14,53),(0x381bb218d1f60f95ca4,14,55),(0x232a24b610f9005549c,15,58),(0x4854e7c81f696974d08,16,35),(0xe022149a8eda96940,16,43),(0x2d43e6a61865ec602a8,17,36),(0x6b7211c680c3d80e4c,17,55),(0x100b0318d8bcc03172c,18,43),(0xbd9fa97d96000ae220,18,53),(0x1c9644c46161d72e7b0,20,35),(0xea8d5414bddbbd638c,20,58),(0xab3a52a5474e424244,21,53),(0xe583457e5c21267348,22,22),(0x232454b8252fdbde968,22,24),(0x2f15d368b7d18f8c0e8,22,34),(0xdfd356453bf9237ad8,22,44),(0x2a1fcfc275ddda05c80,22,57),(0x438cd20507fef8e1fc,24,42),(0x27de01c1397b17e4608,24,44),(0x6afcc2328c683fda60c,24,47),(0x10f76121d41a71ceadc,24,58),(0x279481097e76a82108,25,39),(0x217e72ded022e6d47f4,25,45),(0x18593b6ba6d52c3b25c,25,52),(0x29744b44fafc448baec,25,54),(0x3b676c901a4df5c80a8,25,55),(0x6c8c3d88be1fe4776d8,26,34),(0x5ba91a7ab04e894b0d8,26,35),(0x5d03d4b53c40f97378,26,39),(0xe7d21f050698e3fb48,26,44),(0x79bb447f5f499693ff2,26,47),(0x1698093b83a615cd898,26,52),(0x43fcac4fb9b40a3f304,26,55),(0x33299ec87e4d26226b8,26,58),(0x4c0c61bf8617c779a98,29,35),(0x1c5606e81c974787bac,29,47),(0xc6cbe8fd5efeacd358,29,52),(0x1600948ec07adbc196c,29,54),(0x34595679e460a79c924,31,44),(0x6eb861ac46e193b20c,31,45),(0x56e07f5a99b85364b98,32,34),(0x1df9b0e21464f39bde0,32,36),(0x8706ab3d4252b88b74,32,53),(0x2cdfc10648ce0ace000,32,55),(0x1ab8fdd919493b695e4,33,47),(0xc25b63129082fbd61bc,34,56),(0x2e438547eb5238f06f4,35,43),(0xed42a522845d680ed5c,35,53),(0x11309cfb7de85f44fc,36,38),(0x3c81520f740cdc26e0,36,39),(0xd1d3e7b0194d78018c,36,57),(0xfbfac1b60c027f2506,38,54),(0x5e6968af258b99ea5e,38,55),(0x72cacea86d8c260daa,39,45),(0x820153332a3e09d5e6,39,57),(0x94e5e59357ba684dad,40,47),(0xcd22b80281e2b3ccc,40,54),(0x4fb63119892c867148,42,50),(0xa9d6665762cc03fd5e,42,57),(0x732626087279f185598,43,43),(0xd8e4f99855a20b567e,43,55),(0x270802e507bbe6b7aaa,44,44),(0xdb0bddad41a03db23e,44,57),(0x127864e222239896e20e,45,53),(0x277140545eff835538e,46,58),(0xc7f50a35c1e566dee08,47,53),(0x48da2136016378729c3,47,56),(0x5a7599387da9b9424,49,53),(0x582d9f560393bbb1c92,50,50),(0x9a12cac53df1f9dfa82,51,55),(0xf24d0ee826abfcaf22,52,54),(0x83d1a3f4965e9e4cd2,53,58),(0xcf51a43e05bd3b1e12,54,54),(0xcae98d1ecda6c58c56,55,56),(0x302c8d18adee8164026,55,57),(0x2726a7a63a48909490e,56,56),(0x3da0ca6c640e4d775d6,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4112 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4112

namespace W113Vega13.C00.N4113
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4113.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x20548de422073218,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340133012c06]⟩,⟨2,0x150d67823b9d58d6,0x110101010002,[.raw 2 0x35dddff 8 0x12f020139020204]⟩,⟨2,0x5a4c0dd110ce71c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13802012d02]⟩,⟨2,0x2d7889af9b9435c,0x1001010111002,[.raw 2 0x1f7757f 6 0x13802013202]⟩,⟨2,0x10f0b07b64a8192,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩,⟨2,0xd9f9756ac83990,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13602013302]⟩,⟨2,0xd994ac21de824f4,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013802]⟩,⟨2,0x5902a2b25e182cc,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13402013302]⟩,⟨2,0x10f0b07b64a8192,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1340133012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4113.length) := [(0x5515fafb075e9bc,2,39),(0x9e0ef8f3ed4114,2,42),(0x19dc1d875609736,3,40),(0xac311595bbdd588,13,31),(0x835f7257e2884ac,13,45),(0x2584abb86d01d760,13,55),(0x135e1bb4bced8890,14,14),(0x26252a7e5d90bf4,14,20),(0x5f101c85bee81c8,14,23),(0xcb2097da6eefac,14,27),(0x1c5b0c1ad46d7a,14,39),(0x1fbd17ba215572e,14,52),(0x353af7cc282a4cb4,14,57),(0x5f6a47728e1c40,16,24),(0x12b052628a4a8c90,17,53),(0x1069de8219b36f20,18,47),(0x6e8bc0e657a0f0c,19,53),(0x3376d9bf6731b424,20,35),(0x1c455c9726bbed8,20,51),(0xa7476d21e37808,21,24),(0x92f2feed6112c7c,21,45),(0x5f5cea3be9e9de2,21,54),(0x43c2c1ed92a0648,22,31),(0x43178da4c32df0a,22,51),(0xbbff2699842a71a,23,53),(0x26edb4e2251f240,24,25),(0x4f733b214ea1dc0,24,35),(0xdacb8f2ee5741c,24,39),(0x3d6c2ba60a2dd92,24,40),(0x661338de4db4c0,24,41),(0x375dd08d4fcb968,24,42),(0x775a2c5cf830b80,24,48),(0x3275d933824360c,24,52),(0xe99291355fdfb72,24,57),(0x296f23f0e58006,25,39),(0x22bde4751b50bd88,25,53),(0x1b263b5a8e3d77f4,25,54),(0x97da59e8a70fb48,26,35),(0x454f161c6f0e076e,26,43),(0x465125a0ca17b42,26,55),(0x31eb33addbf8808e,26,57),(0x12c0822c13b5a45c,27,47),(0x7aa1b3cf1dbc5f4,28,35),(0x42dd09b1135f4fe,30,45),(0x173d8c0a1060228c,31,45),(0xe77b8a21feca0c2,31,47),(0xefc0e17e81d5a10,31,53),(0x1f41a98206e37e60,32,34),(0xc3636dbd9835738,32,36),(0x394a49f461fc1390,32,43),(0x1b4ea59d4531dc3c,32,50),(0xa9d005907a7418c,32,52),(0x4fe65b62157a4f64,32,57),(0x1e8fa94977c8a9c,33,36),(0x1347e6f563dc3a8,33,39),(0x1c3f23607b37ce68,33,47),(0x1b6b5ca52196178a,33,52),(0x4a44a2bcd27edd6,35,42),(0x4474ec92430c1c52,36,53),(0x44989f9c12b40b1,38,45),(0x1379dbcb9d4061f,38,47),(0x20cb06fc8e0a3a7,38,54),(0x1670b1f86491ea7,39,45),(0x1b853f46dc9f247,39,47),(0x4fe5f86e07ef152,39,53),(0x6795d9da3dc00f,40,46),(0xefce8c0a04a894,40,47),(0x9967f9be8c7d55,40,51),(0x2b213d2b8460e6c,40,56),(0x1690829380a905a,41,45),(0x49250bb3c5df429,41,47),(0x1c49f89c38f6224,42,47),(0x6ff83ce3e2571,42,54),(0xaa4ae3bb6c6cf88,51,51),(0x98449c4231b765,53,53)]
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
theorem conclusion : AffineWireTree.Solves t4113 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4113

namespace W113Vega13.C00.N4116
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4116.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,7341,0x1102111000,[.raw 2 0x3f5f57f 10 0x1360201370133013006]⟩,⟨2,49781,0x110210001111,[.raw 2 0x35f7f55 8 0x138020004013402]⟩,⟨2,0x40f0b,0x110101020001,[.raw 2 0x35ddffd 25 0x12f021e390a380a350a300a2d052b0a23081a061906142d15]⟩,⟨2,0x32230,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340133012c06]⟩,⟨2,4756,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133012b06012c02]⟩,⟨2,50905,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404012c02]⟩,⟨2,61657,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13602013302]⟩,⟨2,0x1cbcc,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩,⟨2,74353,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013902]⟩,⟨2,60140,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13402013302]⟩,⟨2,19525,0x1101002010011,[.raw 2 0x177fdf5 10 0x1300201370136013306]⟩,⟨2,82480,0x110210001110,[.raw 2 0x35f7f57 8 0x138020134020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4116.length) := [(5784,0,0),(11973,0,1),(11657,0,2),(11670,0,3),(11733,0,4),(11894,0,5),(11816,0,6),(12020,0,7),(11573,0,8),(11971,0,9),(11192,0,10),(11220,0,11),(11900,0,12),(0x645a71,0,35),(13714,0,47),(0x1c982c,0,53),(5492,1,1),(11654,1,2),(11855,1,3),(11692,1,4),(11266,1,5),(11595,1,6),(11079,1,7),(11877,1,8),(11386,1,9),(12591,1,10),(12299,1,11),(11687,1,12),(5983,2,2),(11879,2,3),(11166,2,4),(11666,2,5),(11253,2,6),(12103,2,7),(11909,2,8),(11126,2,9),(12341,2,10),(11699,2,11),(11657,2,12),(5742,3,3),(11617,3,4),(11853,3,5),(11582,3,6),(11620,3,7),(11674,3,8),(11513,3,9),(11624,3,10),(11898,3,11),(11342,3,12),(6124,4,4),(11847,4,5),(12239,4,6),(11535,4,7),(11460,4,8),(12508,4,9),(10881,4,10),(11339,4,11),(12027,4,12),(5667,5,5),(11600,5,6),(11281,5,7),(11836,5,8),(11470,5,9),(12221,5,10),(12090,5,11),(11699,5,12),(5948,6,6),(11204,6,7),(11537,6,8),(12051,6,9),(11460,6,10),(11998,6,11),(11446,6,12),(5404,7,7),(11976,7,8),(10739,7,9),(12906,7,10),(12996,7,11),(10972,7,12),(5895,8,8),(11451,8,9),(11712,8,10),(11635,8,11),(11552,8,12),(6103,9,9),(11445,9,10),(12221,9,11),(11421,9,12),(5591,10,10),(10784,10,11),(11842,10,12),(5111,11,11),(12630,11,12),(5361,12,12),(0x1b09d,18,53),(12906,18,55),(0x4ddb7,18,57),(0x1ebec,20,55),(0x7b9db,22,35),(11382,22,36),(6092,22,40),(0xe29d3,22,43),(0x896b4,22,44),(0x8e85a,22,47),(27438,22,55),(0x82156,24,35),(0x21103,24,54),(26390,25,48),(0x78df2,25,56),(13905,26,39),(3296,26,40),(0x1c4de,26,48),(0xd6024,34,35),(83757,34,45),(63383,34,55),(0x4e1ca,34,57),(0x2ac978,35,36),(0x5799f,35,46),(0x109929,35,48),(85744,35,50),(13527,35,56),(0x2d094,36,36),(0x6839f,36,43),(0xbb73e,36,45),(0x265bd4,36,46),(0xe7db9,36,52),(0x2f0fe5,36,53),(0x54e2d,36,55),(0x21d945,36,57),(12143,37,45),(69275,39,45),(75079,39,46),(6502,40,45),(3160,40,46),(4379,40,54),(4721,42,53),(0x10d11f,43,43),(0x9785f,43,45),(0x2432b,43,48),(0x4e83c,43,52),(0x13ba1c,43,53),(0xbad3e,43,54),(0x2461a6,44,45),(9815,44,46),(0x1552fd,44,47),(0xe716b,44,53),(0xdff58,44,57),(0x162e45,45,52),(0x27bc8,46,48),(0x129beb,46,51),(0x16e9fd,47,47),(0xcfd31,47,51),(0x23048a,47,54),(94886,48,48),(0x344fe,48,53),(0x85c77,48,57),(0x522dc,51,53),(0x7704c,51,56),(0xae36f,52,52),(93941,52,54),(0x36a98,53,56),(0xa3d96,54,55),(0x14816d,54,57),(0x3cc30,55,56),(0x160b13,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(331,![2,13,-40,22,29,-10,-32,32,-6,-2,13,-3,-19]),(692,![5,-27,-7,23,0,-22,8,2,10,4,23,-13,40]),(6778,![0,1,0,0,3,2,-3,-2,2,-4,-3,0,4]),(1728,![13,-21,-2,-2,10,-14,-7,-35,3,-14,28,40,-21]),(1254,![6,-7,-32,-6,37,-2,26,-28,-14,40,-30,1,4])]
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
theorem conclusion : AffineWireTree.Solves t4116 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4116

namespace W113Vega13.C00.N4118
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4118.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x297474e512d3aed51ad7bbe,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x1fd236b6766c590d98fc18c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x73b8c46217d20ca083c90a,0x100100211100,[.raw 2 0x37dfd5f 37 0x12b024b3a03db39019637643501963411280d2701962302841902c016018c155a0d0a9419]⟩,⟨2,0x2439de5bf57d82279253f6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x27bb91f3cb84ad7eb24227e,0x210101000011,[.raw 2 0x3dddff5 23 0x13902053a05330530052c052b14230818020e0a0b0f13]⟩,⟨2,0x5c03314563335c85d4bd92,0x201101110000,[.raw 2 0x3f5d5ff 10 0x134012c012b06013302]⟩,⟨2,0x1a549df6ce3a17c2378c24,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩,⟨2,0x90b879e03a5c51755c85e0,0x1210010001111,[.raw 2 0x1df7f55 10 0x133020134012c012b06]⟩,⟨2,0xbf3f78ec63ab5fd139536,0x1101002010011,[.raw 2 0x177fdf5 10 0x1300201370136013306]⟩,⟨2,0xa96f3dec090cb3b16d6e70,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13402013302]⟩,⟨2,0xbbe15b8ccece8cfadfc6e,0x1001201110000,[.raw 2 0x1f7d5ff 23 0x134020a3905380533052e052c0a22041f021a04181413]⟩,⟨2,0x191410b030bf67a5bd4202e,0x100200111100,[.raw 2 0x37ff55f 17 0x12b02053a0a39021904180216020e050d]⟩,⟨2,0x1aae7c3135a6f93c24cba0a,0x110201011000,[.raw 2 0x35fdd7f 17 0x13a020a39052b021904180216020e050d]⟩,⟨2,0x94a79206fc6c81bc22214,0x1101002011011,[.raw 2 0x177fd75 10 0x1360133013006013702]⟩,⟨2,0xb719d8e7b26044ededd3d0,0x1001210100111,[.raw 2 0x1f777d5 17 0xa39052b021904180216020e050d013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4118.length) := [(0x1706d040ad6880718e36ad2,2,39),(0x79a3cdd9fa142d9ce9f24e,2,40),(0x14b95be4eeb56ee987f3948,13,31),(0x24d63daf86c8c5eaf1d083e,13,48),(0x2f6e51c1fc2c57f5ad90cf2,13,51),(0x1194b30e23a101bc3a43430,14,14),(0x839c2c596dc7ebd4414100,14,18),(0x6fa421d453e78b61a5d854,14,23),(0xf7592b104bbc772fc8d2ec,14,26),(0x54aac5bc3f613b096f66dc,14,31),(0x412b4162e4e5a5336fa912,14,39),(0x10e880ac50cba73bfcc42a,14,40),(0x158f80f629326a9ed594cea,14,51),(0x116aa3cdc45d7e20dfd290,15,31),(0x31bdcdee266b82c5ae311bc,15,51),(0x35dcf340c9453e0d826ff4,16,26),(0x8d9b734285318104ee95ce,18,53),(0xbca2ba030fb6bc8f26332c,19,48),(0x8ca571d66408bb24058a20c,20,35),(0x9d82e64af7d3ccfda1dcd0,21,23),(0x542581f7391f1785d1a870,21,25),(0x23987c0ce93d411b75c8e28,21,57),(0x5d04bf3c3ecc4720db82b8,22,22),(0x5f49ab058c6b0d63fba920,22,25),(0x20b5d1b4f7ec51c5911ce6,22,39),(0x10f5877a458a56df67539e,22,40),(0x21e7ea6a30a03d9371660,22,41),(0x8e35b59104fe4cb0f3ec2,22,42),(0xa321878b76b8f375080d48,22,44),(0xd020c3a50f86bb85d96df0,22,57),(0x1bc16797bed43e06ad4c854,23,35),(0x24faba90aba8fa3456d24e4,23,53),(0x9720d15b91b1cf1c3c8c50,24,25),(0x79297d7ec732b904312e80,24,38),(0x52501927c4c10ee7838210,24,39),(0x456fe04ea234c0c920d504,24,40),(0x333a2cf0ff0700ea3c5f1a,24,55),(0xc67d16ed13004eb174e8ec,25,26),(0x15886dd7179085a8f7183c,25,28),(0x272b257febc5d46138bc40,25,29),(0x23e39f117f416b1bd4f6da,25,38),(0x267aa9181df43f535072ec,25,41),(0x32585b88a9a815928de18c0,26,35),(0x70b428cd9b6337f1ad854,26,39),(0x1d5c9e9edcf7d137e37064,26,40),(0x524ac6ab2efc6937821cfe,26,51),(0x1426100651bb679f0fb7624,27,35),(0x10f4fe21f29dfe63060580c,27,51),(0xce508fc06116f772562952,27,58),(0x39fb2db85d78d2903c01fb4,28,35),(0x3483eb2c4a269aa834f3b58,29,44),(0x38e9541f68b17cf8db78d6,29,48),(0x21ccdd72087f5ffa87df47e,32,43),(0x1150220c891ef7e57e1d144,32,54),(0x6f01e7ec6cc7cdbd28d884c,33,35),(0x3a71290114596b08456328,33,44),(0x310e31135230b92824e3614,33,57),(0x38057c90fda75f1213b4e,35,39),(0x373e6f16bd9b6e5ae8a478,35,41),(0xcabd6b334176c40186be2,38,43),(0x716863483e70a96811b66a,38,54),(0x1f30e921279925144b100,38,56),(0xcce2e0c1620340658869dd,38,57),(0x702e4bd1a8bc0556098a18,39,46),(0x6a9bc35328d11eb031177c,39,53),(0xe2925204084f34d4b0efb,39,55),(0x4ebad76819ed559b8f2294,39,58),(0x539d379f3fce965ea69b16,40,46),(0x4b6c5e5d31d2c17c4fc35,40,53),(0x5c37f26604debc1f72d8ea,40,58),(0x2f89b22c702ed0ecb1293b,41,54),(0x7edc26df39263dbfd97ed0,41,58),(0x3771f4caf7ace2681d3cb2,42,52),(0x419e2ffc2de1df4e8e0f32,42,55),(0xf58341f04e763b46b8a69,42,58),(0x189911a89f9fc09e333e011,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4118 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4118

namespace W113Vega13.C00.N4119
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4119.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x41c1bc4541a2c824,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x132c3c43ef778858,0x100100211100,[.raw 2 0x37dfd5f 35 0x12b0202c53901963719354b344b3108280727019623018c1901c81632155a0d068719]⟩,⟨2,0x227f66deb773b212,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x30e2826d621bb7a,0x110210001111,[.raw 2 0x35f7f55 25 0xa3a0a39193805330f2e052c0a22041f021a04172815013402]⟩,⟨2,0x18bc58b6f60bc0c4,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩,⟨2,0x1b28999751992972,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013a0136013306]⟩,⟨2,0xcdfce0510247802,0x110101011002,[.raw 2 0x35ddd7f 10 0x1360133012f06013a02]⟩,⟨2,0x70edd4046627106,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1370133013006013602]⟩,⟨2,0x61bfd8bb42fc14c,0x1101002010011,[.raw 2 0x177fdf5 8 0x130020137020304]⟩,⟨2,0x1bfe9d6b547aa52,0x1001201110000,[.raw 2 0x1f7d5ff 25 0x134020a3a0a39193805330f2e052c0a22041f021a04172815]⟩,⟨2,0x4c31250e37f3dd4,0x1001201111000,[.raw 2 0x1f7d57f 10 0x13102013a0138012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4119.length) := [(0x627917ed114f1f4,3,38),(0x1538eb78428cdd8,13,25),(0x1a9ffa05f00b83c6,13,44),(0xfc0268980ee90648,13,51),(0xac05e252d6600992,13,54),(0x4fe070bc475de4a,13,56),(0x137f44d1eb03f758,14,14),(0x8fa1ddcb3e75828,14,44),(0x30b7f496122a8b06,18,53),(0x9d7b17eccdaba04,20,25),(0x205132aab53b9c6,21,51),(0x313b6f45c3e9cdf4,22,35),(0x1f43e8febbcd7fd4,22,51),(0x2050c1c8bb708e18,22,54),(0x30ffb22c2e7b231a,22,55),(0x6c1939537d4c75c,23,25),(0x2f16fc450e1d1bb4,23,47),(0x12e7d492b295da94,23,51),(0x29e9ba021612d6fe,23,53),(0x42816e6c0a4fd1e,23,55),(0x4617f87d31044fd8,24,25),(0x42d73336764398e8,24,36),(0x6213175b79ee838,24,38),(0x3e4083875d13b9b0,24,43),(0x2e5aaac6bebba86a,24,48),(0x618607513886f038,24,51),(0x242ee04dfb9c66d0,24,53),(0x21ea2839261f60ba,24,54),(0x1052bb0c730db586,25,47),(0x644d0a6eeab354ba,25,53),(0x334cfeb1e04f5180,25,55),(0x20125d71eb85bd2,25,56),(0xb8ee78bad3d48fec,25,57),(0x141043e7e6d7c88bc,26,35),(0x4089c145a1b85ae,26,40),(0x1ef215edf82ed2f6,26,43),(0x355c8c3f487d78f0,26,54),(0xa41429e81fc4c68,26,56),(0x65958cb9cda4e6e2,26,57),(0x13f0123fd709f86c,31,35),(0xf83a60abb0ab82,31,51),(0x7d6ded42500343f8,32,36),(0x33b0695ec7df88f6,32,43),(0x115c4ddde7bad5b2,32,54),(0x7eeacf77b78e1d28,32,57),(0x27ff9fa00d69f57c,33,35),(0x1dd64c2ce3eefc14,33,44),(0x293f5cd0362bc624,33,51),(0xb98d7d86d8b6fc0,33,57),(0x23d6eadd904e86e38,35,43),(0x2c58e8c7fddd4a36,35,45),(0x676ae8af9164c7a0,35,57),(0x770f92048eb56ea,38,54),(0x108cdc6b192c657c,39,45),(0xf457d88815fcfde,39,46),(0x17f209870639f76,39,47),(0x619b05a13ddfb82,39,55),(0x4c1cfae7e60c4ca,40,45),(0xaa7e20997768e6d,40,46),(0x35b5e945907abc8,40,54),(0x18110d1f8a8196a,40,55),(0x4cb2383ad26fa966,43,45),(0x98cce705fe8bd6d8,43,46),(0x2b54a2d26f6614d0,43,53),(0xfe214b1d7db6e08,44,46),(0x117815a41b6bd416,44,47),(0x634b58a23b0d65cb,44,53),(0x4eca7343f98e9cfb,44,55),(0xb347ee9d6953b303,45,58),(0x1d48853e547cff97,46,54),(0xd26ce6015e15abe6,46,56),(0x1c1f7a54b68530d09,46,57),(0x7204f17df7ec10bb,48,48),(0xf7d838b55f258a0,48,53),(0x2cff47354fdbabb2,48,57),(0xb141c3add305a0db,53,56),(0xdf87ef6362851719,53,57),(0x5839cda36fce84cb,54,54),(0x324c264c5363fd0,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4119 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4119

namespace W113Vega13.C00.N4123
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4123.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x507a0c90cd84d0174da278,0x110102001110,[.raw 2 0x35dff57 8 0x12d020138020704]⟩,⟨2,0x18a3392a996edbc08095bc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x10c5028a00dede6add4d2c,0x1102111000,[.raw 2 0x3f5f57f 10 0x1360201370133013006]⟩,⟨2,0xe0aa39be1e8f98506dd7a,0x110110201110,[.raw 2 0x35d7f57 23 0x535052c052b0a22021f021e0218021602100f13013802]⟩,⟨2,0x1ad5f3a9c303aeae73774,0x110112001110,[.raw 2 0x35d7f57 21 0x53b05330a2d052c021f021e021904180f11013802]⟩,⟨2,0x19ad89f91fa09f04a73f2a,0x1020100111100,[.raw 2 0x1fdf55f 23 0xf3b0538052d052b0a24021a021806160a0c0a13012c02]⟩,⟨2,0x3eca77aa710f200ba26e4,0x120101010000,[.raw 2 0x37dddff 22 0x13b02012a01290128012701261421141a461601af11]⟩,⟨2,0x2977c21c319f6b27f24030,0x120101011000,[.raw 2 0x37ddd7f 19 0x13a02053b05320a22021902180416020e0a0f]⟩,⟨2,0x6d43e897dc42d20967d5b4,0x110101020000,[.raw 2 0x35ddfff 20 0x13b02012a012901280127012614215a1a01af0f]⟩,⟨2,0xb6647280e82de44049f4,0x1001002110001,[.raw 2 0x1f7f5fd 21 0x13802053b05330a2d052c021f021e021904180f11]⟩,⟨2,0x17ea2ce398b0eb04839b2c,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x138020535052c052b0a22021f021e0218021602100f13]⟩,⟨2,0x3c334b3397a6b96d8d8ee0,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩,⟨2,0x731f66434b694b1a62df8,0x1210010001111,[.raw 2 0x1df7f55 10 0x133020134012c012b06]⟩,⟨2,0x11bf9711fff4efd60a0534,0x1101002010011,[.raw 2 0x177fdf5 8 0x130020137020304]⟩,⟨2,0xfd1b15df34c0b0f3bc082,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13302013602]⟩,⟨2,0x2a20a6c927aeec0b2e652,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1370133013006013602]⟩,⟨2,0xf8be134caea1914362264,0x1101001020011,[.raw 2 0x177dff5 21 0x130020a3b053a05370a22021f041a021802160a11]⟩,⟨2,0x10f87cc33b7d990641a3ba,0x121011000011,[.raw 2 0x3775ff5 23 0x12c020f3b0538052d052b0a24021a021806160a0c0a13]⟩,⟨2,0x12b13f890b6c88ba7b1028,0x1001010121101,[.raw 2 0x1f7775d 21 0xa380533052e052c0a23021f021a06180f11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4123.length) := [(0x44f748eb57e1db1eefaf8,13,51),(0x4ee5ed512786f76e4b8d04,14,20),(0x11d33812d3e7ee654987bb2,14,45),(0x16e9bb5f1e043485f44560,14,48),(0xbbfafe59334da88848b938,16,43),(0x151ca86f3a9aa5a07a0f30,16,46),(0x3559229f79ff22f467f40e,16,51),(0xee4eea7b261a70734d2d4,16,59),(0x18c882a7d4661f1a740214,18,22),(0x9237889d58d7bda72ef2fe,18,46),(0x11b482fc49ebb9a0e62f6,18,56),(0x36034c862d1daded958a02,19,43),(0x34bca02a292852ee16cfb2,19,56),(0xc1b6bc92d396d0d5ea3e8,20,31),(0x3b8dd10bffaff919f1143c,20,43),(0x2bf06af4cf7ac4609cb9dc,20,55),(0x13aa03b723c9c8ff3fbcee,20,56),(0x5aa6e672d6640a4961be6,20,59),(0x33e9959b58b1f05cd22588c,21,36),(0x8ca88e563c02be5094199a,21,44),(0x14646aee7604b4dca21eac,22,24),(0x114999142cfa866699049a,22,39),(0x12a1d5a5a4c5677f0ad9e,22,40),(0x282ab34f524794f81550c,22,42),(0xaf5ccb90cc5f0cf533cca0,22,44),(0x5daf59ab83d465f6d3c68a,22,59),(0x1edde0c10a898dbd681bf4,23,24),(0x6e64be0a1885b245e3018,24,24),(0x30895cf7108202a97b3544,24,25),(0x5c1331e7300d66d83e0760,24,31),(0x84acf3bf95a3c344f2bff4,24,49),(0x1526a88c2bf1099dad3661e,25,48),(0x88617f3de8d045fa7e644,26,36),(0xb988e1ede9ee4ad5591b4,26,39),(0x2e592ec8a4832c685eba0,26,42),(0x9e52d310323287a4929f7c,26,43),(0x81d4959b4a850001b93b94,27,44),(0x6e17a9cef79db02aa3cb5e,28,44),(0x80d45813f62b044f7c2244,28,59),(0x263329483a8bdbb1cfa0a8,29,31),(0x3354c5ae6136c036ed5b54,29,43),(0x85822c7a8e50234b54e42,29,44),(0x8fd939bf815bf4b60ae7f0,29,51),(0x5311da77b3f1be1f55e6de,29,59),(0x1015ab2d80fed6bb074e86,30,59),(0x1ffb471bb504f7a3679c56,31,44),(0x7e1b88f57205b69e24ae52,31,59),(0x9a5bbfcef784c0030e6cc,32,34),(0x154b3dc4e434f48998c451c,33,43),(0x4ee10e270c5011ac93365c,33,59),(0x20c985d0412e33e85f35e,34,40),(0x1d9f175700572f9797ca72,36,40),(0x190a7707dccef4e2a6ec06,36,41),(0x27909fbc2bca66c9953f73,39,43),(0x15512bf79efe1425c38303,39,45),(0x17c4d7eaa3d8859316308,39,46),(0x3ef75eac544548d9009a4,39,50),(0x18c9e76d731296bf54e03,39,54),(0xb82137d175bcdcb26d7d7,39,56),(0x2f40653739d72c35749ea,39,57),(0x1dcfbe2c05b94233c794ce,39,59),(0x7fe2bd202aaae9ef67b26,40,54),(0xdaca010f87f0d58396cda,42,48),(0x41fe1ad5ee95ac70ff24,42,50),(0xae6ffd5aacb2718fed93c,42,54),(0x9a33f64e60b5f3a36bc216,44,44),(0x806da2174b2ebc3a10056e,44,55),(0x9b8c6bbd0f77de75c3dada,46,51),(0x184eb21b34a1b1716ae906,46,58),(0x3ae6708377391362b215e8,48,48),(0x850b91cf0c91e3b1dd86a3,48,50),(0x19f4ef6fd90ed3d51fdac0a,51,51),(0x134d305c6b8c1aab452c949,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4123 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4123

namespace W113Vega13.C00.N4124
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4124.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2605a017033f0596efe,0x110102001110,[.raw 2 0x35dff57 8 0x12d020138020704]⟩,⟨2,0x20c95d1d63aea38a448,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x7581fa81142a217bfc,0x110110201110,[.raw 2 0x35d7f57 23 0x535052c052b0a22021f021e0218021602100f13013802]⟩,⟨2,0xc108a516baf9e8b180,0x1102111000,[.raw 2 0x3f5f57f 10 0x1360201370133013006]⟩,⟨2,0x30883228b4ec1fd0a6,0x201101110000,[.raw 2 0x3f5d5ff 10 0x134012c012b06013302]⟩,⟨2,0x2ed678bde36f95ed2c8,0x110101010002,[.raw 2 0x35dddff 6 0x12f02013b02]⟩,⟨2,0x296382dab239974f66,0x110101012000,[.raw 2 0x35dddff 6 0x13a02013b02]⟩,⟨2,0x6894df4b57a6b75680,0x1210010001111,[.raw 2 0x1df7f55 10 0x133020134012c012b06]⟩,⟨2,0x16b0e0112206326a65e,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩,⟨2,0xe4140af7fcfb7e3eea,0x1101002010011,[.raw 2 0x177fdf5 8 0x130020137020304]⟩,⟨2,0x8581287260e8908b6c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4124.length) := [(0x4fee08bff6a814611d4,13,36),(0x59d3b3c78be5edeb9d0,14,45),(0x74411aa8f16b44a1da0,15,36),(0x716060605482316722e,16,43),(0x3c192431bf7679e0e2,16,51),(0x6229f2f3084cbbd688,18,43),(0x26eb928aedb308f479e,18,56),(0x49b1172d2d4273ef91c,18,58),(0xf73c93a087d6e26ed8,19,43),(0x64ca8f3356ed0d5800,20,43),(0x17e15933a57ca31c02a,20,51),(0x12b13f97625f0a09f0e,20,55),(0x3970bc10c6122beb94a,20,56),(0x81d1196732713453254,21,36),(0x86019ecab4db3996e0,22,39),(0x5372dfe01010556e3ba,22,43),(0x51e40df3f8d5b62c986,22,44),(0x4f2b7e082822cfec034,22,51),(0x3ce3db1c389003ed358,23,34),(0x5635920803758f0798,24,24),(0x14909f96c33ea9a2af4,24,25),(0x5eea888f9f58c41cfc,24,26),(0x16e1c11129d1f4e8f0c,24,31),(0x3b61f85a6bad0dbba56,24,44),(0x669eb11b0673c7ce0,24,46),(0x17d49a60c2ecb44ad44,24,54),(0xf3d08012460683a092,24,55),(0xf561116576a34184f2,24,56),(0x3320b226082521fbdae,24,58),(0x21637c86e6bcb8f286c,25,34),(0xd1a6f12f8b9a3dfbfc,25,36),(0x54620cd9a468066b940,25,48),(0xa2a873538f158221974,26,34),(0x30bdd2564ec2ed5fb4,26,39),(0x74b871f02271ba0c,26,42),(0x44fa9b42d0944de0658,26,44),(0x1ae06eb1b487e7133f0,26,51),(0x23515c65a19371e6be,27,58),(0x61e8fec8296200d6478,29,43),(0x4f3ca3e360ffe24b626,29,44),(0x1e6571fcec420ac5d16,29,47),(0x32d3a42e2f1b2562d2,29,51),(0x3486260b93f60028976,29,55),(0x6e25c2911a1e832f6a4,31,34),(0x3bc1e953e1a0e6bdddc,31,44),(0x512a652c0546bd98a06,31,58),(0x10ff8992d65b23d3460,32,36),(0x25d7cace2de63c1f6e4,32,43),(0x15be583082c8f9cb1d8e,34,56),(0x3b2c94fb7d5236951ac,34,59),(0xdae5772f605ffea1628,36,47),(0xbc37acf9e88906574be,36,55),(0xc52b82363f415fd1d56,36,56),(0x9d7e525289f229a9432,36,57),(0x1c91432d4bdd9e5d35,39,43),(0x52bd200c2e03669db1,39,45),(0x676d14c549f4e38a0e,39,46),(0x76a40fc12b92ec1dd8,39,57),(0x2a5b9acc5409995918,39,58),(0x23cd91a60222271463,40,46),(0x5802b2f6556df54f9e,42,53),(0x4021d3ffb3aea5e037a,43,43),(0xcd71ae93725ffddb032,43,45),(0xcad870fa0308a9dc113,44,44),(0x596c6252d11a3f4bc49,44,46),(0x4974a30f109b1e7c13e,44,53),(0xad3371f30b69e3d8cd6,44,55),(0x2b6d31bd4fdf778d4c2,45,57),(0x727c2e514d02b7b4166,46,46),(0x17833fb3c5930c18275,46,58),(0x3b89de0ef59c0ff56c4,48,48),(0x228c676aa8eb65b40b7,48,51),(0xa0a25716d00b2e6459,48,56),(0x888f3d552d7da44c767,48,57),(0x560c612531b2aaad503,51,51),(0x2efbd3cddd0a58aa35f,51,53),(0x6dbd298c32e213fcd56,54,55),(0x499ae4c516a8d506d97,54,58),(0xe1a1d9f4ad51cf16d43,56,59),(0x1501b64b227730147c97,57,59),(0x83b023fce6564b5c94,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4124 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4124

namespace W113Vega13.C00.N4125
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4125.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x85201caec2e5dc34a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x149ae1efc26a55c90,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13602013302]⟩,⟨2,0x5daf6b99d9c19b34,0x201101110000,[.raw 2 0x3f5d5ff 10 0x134012c012b06013302]⟩,⟨2,0x39da188be48d722ba,0x1102111000,[.raw 2 0x3f5f57f 10 0x1360201370133013006]⟩,⟨2,0x11c78d8e2517b2daf4,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013a0136013306]⟩,⟨2,0x176fb4242668ed3e6,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1370133013006013602]⟩,⟨2,0x7180cbabb29fcc916,0x1210010001111,[.raw 2 0x1df7f55 10 0x133020134012c012b06]⟩,⟨2,0x9bf94a4ba9a28f6,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩,⟨2,0xc8619eccaea61470a,0x110102001110,[.raw 2 0x35dff57 8 0x12d020138020704]⟩,⟨2,0x11136e5c88c3bf6b6,0x110110201110,[.raw 2 0x35d7f57 23 0x535052c052b0a22021f021e0218021602100f13013802]⟩,⟨2,0x2391da34646f3a284,0x110101011200,[.raw 2 0x35ddd7f 10 0x1390136013306013a02]⟩,⟨2,0x5848278144127679e,0x1101002010011,[.raw 2 0x177fdf5 8 0x130020137020304]⟩,⟨2,0xedacffa7696b4614,0x1001012110001,[.raw 2 0x1f775fd 8 0x138020704012d02]⟩,⟨2,0x74dc998562145884c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4125.length) := [(0x2964fa48c7a7f1fd70,13,36),(0x74c431e21c30b6c8,13,44),(0xbe8943818798a6b30,13,51),(0x2436fc56dbd009650,14,45),(0x7ee7a5f383d41d8f0,14,51),(0x4e723eb491da5c1c80,15,36),(0x10684001df7cdf8228,18,35),(0x9cb57e96afacf2788,18,46),(0x189bc6cb9a74b3fe84,18,53),(0x115cf30c3524761878,18,56),(0x17e430ef21e909d4,18,57),(0x9362bb6e6504f5972,20,43),(0x131b8b80da16752bc0,20,55),(0x179e6fbaeee6739d16,20,56),(0xe5af44e8e22b4fac,22,39),(0x32931436a1cc986bb4,22,43),(0x8a4cb14fdfabf813e,22,44),(0x1563eabbb2c0b502ce,22,51),(0x1a5bcab72078e977e,22,58),(0x15d8e36cfcaf450f8,24,24),(0x1d18571913fad1520,24,25),(0x1d9a790a142ca1660,24,26),(0x2a71cb45d46b8c0784,24,44),(0x9af1dcc8637cc028a,24,51),(0x10c953695be44fe26,24,57),(0x255023e810bb5c25e0,25,34),(0xc39466f51c69f190c,25,48),(0xf8ec3ce9d9405310,26,39),(0x152f0605dfd397fcd6,26,44),(0x53de05495282dceec,26,48),(0x6bf398b9f7de40758,26,51),(0xa8b8984df851d59d0,29,43),(0x198114ae3bdd9a85d2,29,44),(0x440cfb2689e4c4e6,29,51),(0x102ba1836a7a74650e,29,55),(0x268c87e2cc8ab4aef0,31,34),(0x15943a22574c227a0,31,44),(0x5735011b06278de98,31,46),(0x104f4bc6805f12ac18,31,47),(0xce1880e49610300fa,32,43),(0x891112bddc934aa9e,34,55),(0x6dc5cb5ae7d25469a6,34,56),(0x2d1d7e1910952630e,35,39),(0xd65ff1757c403780c,35,48),(0x345c8a8a548a5f1d7c,35,58),(0x48ec46bcda78a6b64e,36,47),(0x53d4a232394434d7f6,36,56),(0x818981caa192700e46,36,57),(0x22ee2da966801894c,38,54),(0x39f26b8fd06d3b1db,39,45),(0x3625aae67de7fd0e0,39,46),(0x18b6c5e2ee799d50,39,56),(0x106adcb624942a579,40,46),(0x4b0202349507aed4a2,43,43),(0x46e9a909c95802a71,43,45),(0x12155ef725f4f6af08,43,46),(0x1b1f9d40c68fc4248,43,48),(0xc562a904dfc964d9b,43,49),(0x3cc2108f57f03a5278,43,53),(0x62288bea2339be1f4c,44,44),(0x3028de4f1e4e18b5b2,44,46),(0x3cd89cb95457a501f1,44,53),(0x1b02f00e30a7c4e106,44,54),(0x4b60124949ba1f664c,44,55),(0x128106669283f585fa,45,45),(0x436630d00887472504,45,57),(0x1255e829fe9cdb2666,46,46),(0x4f75406613423d2767,47,54),(0x18fe4707119f736895,48,48),(0xb65dfb81bfdd950b8,48,51),(0x12f75f4758ff8831a1,48,56),(0x3ffda484b672d91d24,48,57),(0xae8b7261a2ccaa4dd,51,51),(0x48d1e58e10c4965565,53,58),(0x19b9ceb797c6ca4916,54,54),(0xaa3d0c66da7810448,54,57),(0x1b8c22da91a5e20cbc,56,58),(0x30a76472b445f7de94,57,58)]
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
theorem conclusion : AffineWireTree.Solves t4125 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4125

namespace W113Vega13.C00.N4126
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4126.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x147b0ba9b6001321e8d80a,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340133012c06]⟩,⟨2,0x68737db129df6164bf6f6,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b02019639193819377d35192f042801270a165a150a0d029315]⟩,⟨2,0x22c97cc601c94e5d75dfa,0x1102111000,[.raw 2 0x3f5f57f 10 0x1360201370133013006]⟩,⟨2,0x3d8f8f3e9c081656fbda,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133012b06012c02]⟩,⟨2,0x254dd7db65adb19d9701c,0x110201010001,[.raw 2 0x35fddfd 27 0x12f02283905370f3505340f320f2d0f2b021910180414080e2817]⟩,⟨2,0xd2926325a18cbe807133a,0x110101010002,[.raw 2 0x35dddff 8 0x12f020139020204]⟩,⟨2,0x9e4159e841b557968ad2,0x1210010001111,[.raw 2 0x1df7f55 10 0x133020134012c012b06]⟩,⟨2,0x43937abec11345c60fe1a,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013402]⟩,⟨2,0x2d02e800bd4c5e29e7bc2,0x1101002010011,[.raw 2 0x177fdf5 10 0x1300201370136013306]⟩,⟨2,0x590da51b9e11e023ae2d8,0x110102001110,[.raw 2 0x35dff57 8 0x12d020138020704]⟩,⟨2,0x4f87528cd8018c29885fa,0x1001012110001,[.raw 2 0x1f775fd 8 0x138020704012d02]⟩,⟨2,0xe79730522434e291c1ec,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13302013602]⟩,⟨2,0x1dd158adf097cc36da57c,0x1101001010012,[.raw 2 0x177ddf7 10 0x1300201390137012e06]⟩,⟨2,0x3cc45b84f6b7d1faa2f24,0x1001210101110,[.raw 2 0x1f77757 27 0x283905370f3505340f320f2d0f2b021910180414080e2817012f02]⟩,⟨2,0x1af828d04e9ad4b75c04a,0x1011011200011,[.raw 2 0x1d75ff5 27 0x19639193819377d35192f042801270a165a150a0d029315012b02]⟩,⟨2,0x17648ae12d086e23fb44c,0x1001010121101,[.raw 2 0x1f7775d 21 0xa380533052e052c0a23021f021a06180f11013502]⟩,⟨2,0x7ef196771dfce4484bc6,0x1001010201011,[.raw 2 0x1f77f75 23 0x139020538053705350a2b0220021d0215020f020e0f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4126.length) := [(0x20fe1feb06191ec7b8bc6,3,40),(0xd00e0070a23660be984a8,13,31),(0x154b582d452165b59d0e7e,13,48),(0x3c813e3d93db93ad59597c,13,57),(0x546640d0b8a56cd05901c,14,14),(0x1cd1d61bc959c3f2f5f8c,14,24),(0x178e848abb5c41497546,14,39),(0x1413916f9ee380f55df66c,14,45),(0x2ffe6addb01567e7c87ae,15,43),(0x6be099bb1243fd8de638e,15,47),(0x3adbb008d3fa0fcf47d34,16,24),(0x566c67cf1a4a9a1db0e1c,16,26),(0x4ae170fdae36a295197aa,16,56),(0xcf14ecbcb7b1cc386f7d8,18,46),(0xf15bdbdd087a5b94a7912,19,53),(0x1b522749a827934280ca4,19,56),(0x41c6170b7dbf1720f14d4,20,55),(0x282b70d30f924172a7228,20,56),(0x486b50b575a5cf149fcc8,22,35),(0xc513bcbdce9175b144c2a,22,55),(0x2bc308e27bc5bb6b41e5a,22,56),(0x398907a952122dd44363c,23,55),(0x742e5997f16b8a7fe1b22,23,56),(0xcf8f7e10646a5405f46a8,24,25),(0x1668af7d0f1a5b6276820,24,39),(0x1fbf3447341710bf21268,24,40),(0xb8ad80f7694478206fa6,24,41),(0x74b0aadf551ac92e2200,24,42),(0xbce407977a9446dd3d3d8,24,48),(0xa13a5ca9a11c8155e3fbe,24,51),(0x4b5fb1ab59d4547fbf40,25,25),(0xcc9729c04eedf8ce30a,25,40),(0x7edb8cfbe94526fbbc320,25,43),(0x8563012f8b1e4177cc328,25,47),(0x142e01130814527dad5970,25,52),(0x18d157df9e70d5acbf478,26,39),(0xe13c2e76b7adbeb5d4dea,26,43),(0x3ff245443486680b5bcb8,26,56),(0x29fcf05228b18852c03028,26,57),(0x41d576cd01b343d133ffc,27,53),(0x9c936e1069dc86abaf89e,28,55),(0x425da4454eabbff554b8,29,44),(0xef39a03a72289656a1f1e,30,55),(0x19f8cf4e3e4c577148e9e,30,56),(0x29718540f72b91e45b98,31,38),(0x9ecdf1efe6232d0a8dcc2,31,46),(0x61c959481a6c73df903c,31,47),(0x1a0a49e42649cce9454502,32,43),(0xf72f19bdbfe2d8f4e29fa,32,54),(0x2e4158db8e0991f5309ac2,32,57),(0x1e6474c5940071c0ad1762,33,47),(0x5412d965cb0dd43ae532,35,42),(0x3967e15f693294e04766,38,44),(0x559d700a993349cfcd61,38,47),(0x12be390bcce0b262d863a,38,53),(0x4cefb084092fc3cb93448,39,45),(0x3b7b545a5f7a423f060f2,39,46),(0x51998db12f22444ce2e8,40,44),(0xfdfe081b54a53c9d4fda,40,46),(0x11a57239ba521deb30d95,40,47),(0x3868972ad78627418fa1,40,51),(0x147a820d770e2d8e61611,40,53),(0x150ad190e5dac143ef00f,41,47),(0x666d030648672a5d1423,41,53),(0x17b315e5a2bd622d6fa3,41,55),(0x727a272284a33d71230c,42,55),(0x427d15908fb042206605,42,56),(0x3d9a10fdb232e4451d0025,43,43),(0x94d0f6b82175d1c24e44,44,44),(0x7de2c1f79c25a50c78b3,45,45),(0x19bfd45440f848b86598a2,46,51),(0x980f851006d9cac717156,54,54),(0x3337b5b5fd5dc49b24a3b,54,55),(0xf9809296dad5e83349f4b,55,57)]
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
theorem conclusion : AffineWireTree.Solves t4126 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4126

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve4126 : AffineWireTree.Solves t4126 goal := N4126.conclusion
theorem solve4125 : AffineWireTree.Solves t4125 goal := N4125.conclusion
theorem solve4124 : AffineWireTree.Solves t4124 goal := N4124.conclusion
theorem solve4123 : AffineWireTree.Solves t4123 goal := N4123.conclusion
theorem solve4122 : AffineWireTree.Solves t4122 goal := AffineWireTree.combine t4122 l4122 goal solve4123 solve4124
theorem solve4121 : AffineWireTree.Solves t4121 goal := AffineWireTree.combine t4121 l4121 goal solve4122 solve4125
theorem solve4120 : AffineWireTree.Solves t4120 goal := AffineWireTree.combine t4120 l4120 goal solve4121 solve4126
theorem solve4119 : AffineWireTree.Solves t4119 goal := N4119.conclusion
theorem solve4118 : AffineWireTree.Solves t4118 goal := N4118.conclusion
theorem solve4117 : AffineWireTree.Solves t4117 goal := AffineWireTree.combine t4117 l4117 goal solve4118 solve4119
theorem solve4116 : AffineWireTree.Solves t4116 goal := N4116.conclusion
theorem solve4115 : AffineWireTree.Solves t4115 goal := AffineWireTree.combine t4115 l4115 goal solve4116 solve4117
theorem solve4114 : AffineWireTree.Solves t4114 goal := AffineWireTree.combine t4114 l4114 goal solve4115 solve4120
theorem solve4113 : AffineWireTree.Solves t4113 goal := N4113.conclusion
theorem solve4112 : AffineWireTree.Solves t4112 goal := N4112.conclusion
theorem solve4111 : AffineWireTree.Solves t4111 goal := N4111.conclusion
theorem solve4110 : AffineWireTree.Solves t4110 goal := AffineWireTree.combine t4110 l4110 goal solve4111 solve4112
theorem solve4109 : AffineWireTree.Solves t4109 goal := AffineWireTree.combine t4109 l4109 goal solve4110 solve4113
theorem solve4108 : AffineWireTree.Solves t4108 goal := N4108.conclusion
theorem solve4107 : AffineWireTree.Solves t4107 goal := N4107.conclusion
theorem solve4106 : AffineWireTree.Solves t4106 goal := AffineWireTree.combine t4106 l4106 goal solve4107 solve4108
theorem solve4105 : AffineWireTree.Solves t4105 goal := AffineWireTree.combine t4105 l4105 goal solve4106 solve4109
theorem solve4104 : AffineWireTree.Solves t4104 goal := AffineWireTree.combine t4104 l4104 goal solve4105 solve4114
theorem solve4103 : AffineWireTree.Solves t4103 goal := N4103.conclusion
theorem solve4102 : AffineWireTree.Solves t4102 goal := N4102.conclusion
theorem solve4101 : AffineWireTree.Solves t4101 goal := N4101.conclusion
theorem solve4100 : AffineWireTree.Solves t4100 goal := N4100.conclusion
theorem solve4099 : AffineWireTree.Solves t4099 goal := AffineWireTree.combine t4099 l4099 goal solve4100 solve4101
theorem solve4098 : AffineWireTree.Solves t4098 goal := AffineWireTree.combine t4098 l4098 goal solve4099 solve4102
theorem solve4097 : AffineWireTree.Solves t4097 goal := AffineWireTree.combine t4097 l4097 goal solve4098 solve4103
theorem solve4096 : AffineWireTree.Solves t4096 goal := N4096.conclusion
theorem solve4095 : AffineWireTree.Solves t4095 goal := AffineWireTree.combine t4095 l4095 goal solve4096 solve4097
theorem solve4094 : AffineWireTree.Solves t4094 goal := N4094.conclusion
theorem solve4093 : AffineWireTree.Solves t4093 goal := N4093.conclusion
theorem solve4092 : AffineWireTree.Solves t4092 goal := AffineWireTree.combine t4092 l4092 goal solve4093 solve4094
theorem solve4091 : AffineWireTree.Solves t4091 goal := N4091.conclusion
theorem solve4090 : AffineWireTree.Solves t4090 goal := N4090.conclusion
theorem solve4089 : AffineWireTree.Solves t4089 goal := AffineWireTree.combine t4089 l4089 goal solve4090 solve4091
theorem solve4088 : AffineWireTree.Solves t4088 goal := AffineWireTree.combine t4088 l4088 goal solve4089 solve4092
theorem solve4087 : AffineWireTree.Solves t4087 goal := AffineWireTree.combine t4087 l4087 goal solve4088 solve4095
theorem solve4086 : AffineWireTree.Solves t4086 goal := N4086.conclusion
theorem solve4085 : AffineWireTree.Solves t4085 goal := N4085.conclusion
theorem solve4084 : AffineWireTree.Solves t4084 goal := N4084.conclusion
theorem solve4083 : AffineWireTree.Solves t4083 goal := AffineWireTree.combine t4083 l4083 goal solve4084 solve4085
theorem solve4082 : AffineWireTree.Solves t4082 goal := AffineWireTree.combine t4082 l4082 goal solve4083 solve4086
theorem solve4081 : AffineWireTree.Solves t4081 goal := AffineWireTree.combine t4081 l4081 goal solve4082 solve4087
theorem solve4080 : AffineWireTree.Solves t4080 goal := AffineWireTree.combine t4080 l4080 goal solve4081 solve4104
theorem solve4079 : AffineWireTree.Solves t4079 goal := N4079.conclusion
theorem solve4078 : AffineWireTree.Solves t4078 goal := N4078.conclusion
theorem solve4077 : AffineWireTree.Solves t4077 goal := AffineWireTree.combine t4077 l4077 goal solve4078 solve4079
theorem solve4076 : AffineWireTree.Solves t4076 goal := N4076.conclusion
theorem solve4075 : AffineWireTree.Solves t4075 goal := N4075.conclusion
theorem solve4074 : AffineWireTree.Solves t4074 goal := N4074.conclusion
theorem solve4073 : AffineWireTree.Solves t4073 goal := AffineWireTree.combine t4073 l4073 goal solve4074 solve4075
theorem solve4072 : AffineWireTree.Solves t4072 goal := AffineWireTree.combine t4072 l4072 goal solve4073 solve4076
theorem solve4071 : AffineWireTree.Solves t4071 goal := N4071.conclusion
theorem solve4070 : AffineWireTree.Solves t4070 goal := N4070.conclusion
theorem solve4069 : AffineWireTree.Solves t4069 goal := AffineWireTree.combine t4069 l4069 goal solve4070 solve4071
theorem solve4068 : AffineWireTree.Solves t4068 goal := N4068.conclusion
theorem solve4067 : AffineWireTree.Solves t4067 goal := AffineWireTree.combine t4067 l4067 goal solve4068 solve4069
theorem solve4066 : AffineWireTree.Solves t4066 goal := AffineWireTree.combine t4066 l4066 goal solve4067 solve4072
theorem solve4065 : AffineWireTree.Solves t4065 goal := N4065.conclusion
theorem solve4064 : AffineWireTree.Solves t4064 goal := N4064.conclusion
theorem solve4063 : AffineWireTree.Solves t4063 goal := N4063.conclusion
theorem solve4062 : AffineWireTree.Solves t4062 goal := N4062.conclusion
theorem solve4061 : AffineWireTree.Solves t4061 goal := AffineWireTree.combine t4061 l4061 goal solve4062 solve4063
theorem solve4060 : AffineWireTree.Solves t4060 goal := AffineWireTree.combine t4060 l4060 goal solve4061 solve4064
theorem solve4059 : AffineWireTree.Solves t4059 goal := N4059.conclusion
theorem solve4058 : AffineWireTree.Solves t4058 goal := AffineWireTree.combine t4058 l4058 goal solve4059 solve4060
theorem solve4057 : AffineWireTree.Solves t4057 goal := AffineWireTree.combine t4057 l4057 goal solve4058 solve4065
theorem solve4056 : AffineWireTree.Solves t4056 goal := N4056.conclusion
theorem solve4055 : AffineWireTree.Solves t4055 goal := AffineWireTree.combine t4055 l4055 goal solve4056 solve4057
theorem solve4054 : AffineWireTree.Solves t4054 goal := AffineWireTree.combine t4054 l4054 goal solve4055 solve4066
theorem solve4053 : AffineWireTree.Solves t4053 goal := N4053.conclusion
theorem solve4052 : AffineWireTree.Solves t4052 goal := AffineWireTree.combine t4052 l4052 goal solve4053 solve4054
theorem solve4051 : AffineWireTree.Solves t4051 goal := N4051.conclusion
theorem solve4050 : AffineWireTree.Solves t4050 goal := N4050.conclusion
theorem solve4049 : AffineWireTree.Solves t4049 goal := AffineWireTree.combine t4049 l4049 goal solve4050 solve4051
theorem solve4048 : AffineWireTree.Solves t4048 goal := N4048.conclusion
theorem solve4047 : AffineWireTree.Solves t4047 goal := AffineWireTree.combine t4047 l4047 goal solve4048 solve4049
theorem solve4046 : AffineWireTree.Solves t4046 goal := N4046.conclusion
theorem solve4045 : AffineWireTree.Solves t4045 goal := AffineWireTree.combine t4045 l4045 goal solve4046 solve4047
theorem solve4044 : AffineWireTree.Solves t4044 goal := AffineWireTree.combine t4044 l4044 goal solve4045 solve4052
theorem solve4043 : AffineWireTree.Solves t4043 goal := AffineWireTree.combine t4043 l4043 goal solve4044 solve4077
theorem solve4042 : AffineWireTree.Solves t4042 goal := AffineWireTree.combine t4042 l4042 goal solve4043 solve4080
theorem solve4041 : AffineWireTree.Solves t4041 goal := N4041.conclusion
theorem solve4040 : AffineWireTree.Solves t4040 goal := N4040.conclusion
theorem solve4039 : AffineWireTree.Solves t4039 goal := AffineWireTree.combine t4039 l4039 goal solve4040 solve4041
theorem solve4038 : AffineWireTree.Solves t4038 goal := N4038.conclusion
theorem solve4037 : AffineWireTree.Solves t4037 goal := N4037.conclusion
theorem solve4036 : AffineWireTree.Solves t4036 goal := N4036.conclusion
theorem solve4035 : AffineWireTree.Solves t4035 goal := AffineWireTree.combine t4035 l4035 goal solve4036 solve4037
theorem solve4034 : AffineWireTree.Solves t4034 goal := AffineWireTree.combine t4034 l4034 goal solve4035 solve4038
theorem solve4033 : AffineWireTree.Solves t4033 goal := AffineWireTree.combine t4033 l4033 goal solve4034 solve4039
theorem solve4032 : AffineWireTree.Solves t4032 goal := N4032.conclusion
theorem solve4031 : AffineWireTree.Solves t4031 goal := N4031.conclusion
theorem solve4030 : AffineWireTree.Solves t4030 goal := AffineWireTree.combine t4030 l4030 goal solve4031 solve4032
theorem solve4029 : AffineWireTree.Solves t4029 goal := AffineWireTree.combine t4029 l4029 goal solve4030 solve4033
theorem solve4028 : AffineWireTree.Solves t4028 goal := N4028.conclusion
theorem solve4027 : AffineWireTree.Solves t4027 goal := N4027.conclusion
theorem solve4026 : AffineWireTree.Solves t4026 goal := AffineWireTree.combine t4026 l4026 goal solve4027 solve4028
theorem solve4025 : AffineWireTree.Solves t4025 goal := N4025.conclusion
theorem solve4024 : AffineWireTree.Solves t4024 goal := N4024.conclusion
theorem solve4023 : AffineWireTree.Solves t4023 goal := AffineWireTree.combine t4023 l4023 goal solve4024 solve4025
theorem solve4022 : AffineWireTree.Solves t4022 goal := N4022.conclusion
theorem solve4021 : AffineWireTree.Solves t4021 goal := N4021.conclusion
theorem solve4020 : AffineWireTree.Solves t4020 goal := AffineWireTree.combine t4020 l4020 goal solve4021 solve4022
theorem solve4019 : AffineWireTree.Solves t4019 goal := AffineWireTree.combine t4019 l4019 goal solve4020 solve4023
theorem solve4018 : AffineWireTree.Solves t4018 goal := N4018.conclusion
theorem solve4017 : AffineWireTree.Solves t4017 goal := AffineWireTree.combine t4017 l4017 goal solve4018 solve4019
theorem solve4016 : AffineWireTree.Solves t4016 goal := N4016.conclusion
theorem solve4015 : AffineWireTree.Solves t4015 goal := N4015.conclusion
theorem solve4014 : AffineWireTree.Solves t4014 goal := AffineWireTree.combine t4014 l4014 goal solve4015 solve4016
theorem solve4013 : AffineWireTree.Solves t4013 goal := N4013.conclusion
theorem solve4012 : AffineWireTree.Solves t4012 goal := AffineWireTree.combine t4012 l4012 goal solve4013 solve4014
theorem solve4011 : AffineWireTree.Solves t4011 goal := N4011.conclusion
theorem solve4010 : AffineWireTree.Solves t4010 goal := AffineWireTree.combine t4010 l4010 goal solve4011 solve4012
theorem solve4009 : AffineWireTree.Solves t4009 goal := AffineWireTree.combine t4009 l4009 goal solve4010 solve4017
theorem solve4008 : AffineWireTree.Solves t4008 goal := AffineWireTree.combine t4008 l4008 goal solve4009 solve4026
theorem solve4007 : AffineWireTree.Solves t4007 goal := AffineWireTree.combine t4007 l4007 goal solve4008 solve4029
theorem solve4006 : AffineWireTree.Solves t4006 goal := AffineWireTree.combine t4006 l4006 goal solve4007 solve4042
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
    have v3941 : Valid t3941 x := by
      refine push_valid 38 t3091 ⟨negLinear l3091, true⟩ x v3091 ?_
      change 0 < evalLinear (negLinear l3091) x
      rw [evalLinear_neg, e3091]
      exact neg_pos.mpr (hneg 4782 (by decide))
    have e3941 : evalLinear l3941 x = signedMass w 6739 := eval_mask w 6739 l3941 (by decide +kernel)
    have v3942 : Valid t3942 x := by
      refine push_valid 38 t3941 ⟨l3941, false⟩ x v3941 ?_
      change 0 ≤ evalLinear l3941 x
      rw [e3941]
      exact hpos 6739 (by decide)
    have e3942 : evalLinear l3942 x = signedMass w 3207 := eval_mask w 3207 l3942 (by decide +kernel)
    have v4004 : Valid t4004 x := by
      refine push_valid 38 t3942 ⟨negLinear l3942, true⟩ x v3942 ?_
      change 0 < evalLinear (negLinear l3942) x
      rw [evalLinear_neg, e3942]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e4004 : evalLinear l4004 x = signedMass w 3399 := eval_mask w 3399 l4004 (by decide +kernel)
    have v4005 : Valid t4005 x := by
      refine push_valid 38 t4004 ⟨l4004, false⟩ x v4004 ?_
      change 0 ≤ evalLinear l4004 x
      rw [e4004]
      exact hpos 3399 (by decide)
    have e4005 : evalLinear l4005 x = signedMass w 7311 := eval_mask w 7311 l4005 (by decide +kernel)
    have v4006 : Valid t4006 x := by
      refine push_valid 38 t4005 ⟨l4005, false⟩ x v4005 ?_
      change 0 ≤ evalLinear l4005 x
      rw [e4005]
      exact hpos 7311 (by decide)
    exact solve4006 x (fun j => hw.nonneg _) (weights_mass w hw) v4006
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
