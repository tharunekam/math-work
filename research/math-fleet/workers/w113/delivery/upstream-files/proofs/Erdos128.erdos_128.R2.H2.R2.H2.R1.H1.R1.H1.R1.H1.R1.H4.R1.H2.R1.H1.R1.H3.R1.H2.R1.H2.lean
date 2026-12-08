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
def t4127 := AffineClosure.negative t4005 l4005
def l4127 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t4128 := AffineClosure.positive t4127 l4127
def l4128 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t4129 := AffineClosure.positive t4128 l4128
def l4129 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4130 := AffineClosure.positive t4129 l4129
def l4130 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4131 := AffineClosure.positive t4130 l4130
def t4132 := AffineClosure.negative t4130 l4130
def t4133 := AffineClosure.negative t4129 l4129
def t4134 := AffineClosure.negative t4128 l4128
def l4134 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t4135 := AffineClosure.positive t4134 l4134
def t4136 := AffineClosure.negative t4134 l4134
def l4136 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t4137 := AffineClosure.positive t4136 l4136
def l4137 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,1,1,1,-1,-1,1]
def t4138 := AffineClosure.positive t4137 l4137
def t4139 := AffineClosure.negative t4137 l4137
def t4140 := AffineClosure.negative t4136 l4136
def t4141 := AffineClosure.negative t4127 l4127
def l4141 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4142 := AffineClosure.positive t4141 l4141
def l4142 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t4143 := AffineClosure.positive t4142 l4142
def l4143 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t4144 := AffineClosure.positive t4143 l4143
def l4144 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t4145 := AffineClosure.positive t4144 l4144
def l4145 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4146 := AffineClosure.positive t4145 l4145
def t4147 := AffineClosure.negative t4145 l4145
def l4147 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4148 := AffineClosure.positive t4147 l4147
def t4149 := AffineClosure.negative t4147 l4147
def t4150 := AffineClosure.negative t4144 l4144
def t4151 := AffineClosure.negative t4143 l4143
def l4151 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t4152 := AffineClosure.positive t4151 l4151
def l4152 : Linear 13 := ![-1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4153 := AffineClosure.positive t4152 l4152
def t4154 := AffineClosure.negative t4152 l4152
def l4154 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4155 := AffineClosure.positive t4154 l4154
def t4156 := AffineClosure.negative t4154 l4154
def l4156 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4157 := AffineClosure.positive t4156 l4156
def l4157 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t4158 := AffineClosure.positive t4157 l4157
def t4159 := AffineClosure.negative t4157 l4157
def t4160 := AffineClosure.negative t4156 l4156
def t4161 := AffineClosure.negative t4151 l4151
def t4162 := AffineClosure.negative t4142 l4142
def l4162 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t4163 := AffineClosure.positive t4162 l4162
def t4164 := AffineClosure.negative t4162 l4162
def l4164 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t4165 := AffineClosure.positive t4164 l4164
def l4165 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4166 := AffineClosure.positive t4165 l4165
def l4166 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t4167 := AffineClosure.positive t4166 l4166
def t4168 := AffineClosure.negative t4166 l4166
def l4168 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t4169 := AffineClosure.positive t4168 l4168
def l4169 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t4170 := AffineClosure.positive t4169 l4169
def t4171 := AffineClosure.negative t4169 l4169
def t4172 := AffineClosure.negative t4168 l4168
def t4173 := AffineClosure.negative t4165 l4165
def t4174 := AffineClosure.negative t4164 l4164
def l4174 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4175 := AffineClosure.positive t4174 l4174
def l4175 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4176 := AffineClosure.positive t4175 l4175
def t4177 := AffineClosure.negative t4175 l4175
def t4178 := AffineClosure.negative t4174 l4174
def t4179 := AffineClosure.negative t4141 l4141
def l4179 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4180 := AffineClosure.positive t4179 l4179
def t4181 := AffineClosure.negative t4179 l4179
end W113Vega13.C00

namespace W113Vega13.C00.N4131
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4131.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x14dbd5b02e110ce6d880eae,0x120101011000,[.raw 2 0x37ddd7f 19 0x137020536052f0a22021902180416020e0a0f]⟩,⟨2,0x942463a75b1b53db17f35e,0x110101021000,[.raw 2 0x35ddf7f 19 0x137020536052f0a22041a02190218020e0a0f]⟩,⟨2,0x1f94af263e027f1990cc504,0x110201000110,[.raw 2 0x35fdfd7 25 0x1360205350534052f0a2c0a240a22021a0418021702160f15]⟩,⟨2,0x15691ff3852fe804c7a8854,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4e071cf952a89c305e7a58,0x1002100111100,[.raw 2 0x1fdf55f 8 0x135020204012c02]⟩,⟨2,0x5d56069abff64cfa7057b8,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b0205370a350f2c14240a230219021606150a0c1413]⟩,⟨2,0xe9ff718ccae5b63a3f8e76,0x1002100111000,[.raw 2 0x1fdf57f 23 0x1350205360533052e0a2c0a23021f021a0218040e0f13]⟩,⟨2,0xa29be9b355da6ccf2abd0c,0x110211000011,[.raw 2 0x35f5ff5 10 0x12c0224040135020204]⟩,⟨2,0x326620eb3fc4f1f0253948,0x1001210111001,[.raw 2 0x1f7757d 25 0x5350534052f0a2c0a240a22021a0418021702160f15013602]⟩,⟨2,0xbce3ecc9c724e86c459e60,0x1101210000,[.raw 2 0x3f5ddff 23 0x133020534052e052c0a241423021a02160410020e0f13]⟩,⟨2,0x4a58d214ffb735206eee2,0x110011200111,[.raw 2 0x35f5fd5 25 0x536052f052b14230a22041f02190215020e0a070f15013502]⟩,⟨2,0x32e0f9f37aa4372a64556,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020135020204]⟩,⟨2,0x31dcaa6ea68bb62f4b0c46,0x1001010120111,[.raw 2 0x1f777d5 19 0x536052f0a22041a02190218020e0a0f013702]⟩,⟨2,0x2c495c9343dc1516034534,0x1021010100111,[.raw 2 0x1f777d5 19 0x536052f0a22021902180416020e0a0f013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4131.length) := [(0x263a6bfbb213d757133370,1,33),(0x4b2260bb85529531c1e620,12,39),(0x8994030bd6be453dc9a36,13,39),(0x2039c693059cfef4959d2ea,13,44),(0xdc9ffdc374075b76e7a528,13,48),(0x2045ecd34bd5443d874c36a,13,55),(0xbaca3568a875631d8e8b60,14,14),(0x2e0225bf0315bbe70d266,14,42),(0x705e4b265abffce1e99e20,15,31),(0xcf187ff18437a1638ac0,15,39),(0x14fe001d51514c7431361d6,15,44),(0xc58400035d6c206c1b1e50,15,52),(0x39754bcc47a6370c08ff0,16,22),(0x29cf8cd0154cca9b3ff9760,16,26),(0xa8476d40ee67cda5afd9f0,16,33),(0x8812e8b9035cbc74bb4950,17,53),(0xc02127662c3378d7f589c,18,22),(0x22e45595d13275bd9925d60,18,46),(0x65b5fe3d53f9087fc0afcc,21,44),(0x770c92f87d1b6d761e93a4,22,22),(0x121579e9e0f355a0432978,22,39),(0x23e5f5f1ec011b72c9a3a6,22,40),(0x1223faa68c6333051fa6644,22,52),(0x10b298cee70e9e4cc017220,23,25),(0x117224d506aac07471bbfba,23,47),(0x223b517f98acd1e4f31338,24,31),(0x1aa1734c7cbcf058c6144c,24,39),(0x49460fe439a113bc12fa10,24,40),(0x10186525dcc5bc6e9020d4,24,42),(0xa5b31388bfb99b050ee6e2,24,52),(0x31fed617457712964fdde0,25,25),(0xd2181c85399437f90380,25,27),(0xb5a27e6fa4c0882adf506c,25,29),(0x32cb425af768d98630d120,25,33),(0x13824159abd18b69c1d7e0,25,38),(0xd4c9346cfab038e95538,25,42),(0x20cf62b26de76e17d76d9cc,25,51),(0x127890b066dd24b07b93f7a,25,54),(0x282708dad867e64f0c734e2,26,43),(0x27d24dc0ea61f805d3e9e00,26,44),(0x5c5b1db99380d7555ff94a,26,48),(0xc8cffcaa2dd1e7a8fc0920,26,52),(0x8a5c01d1b7a8a6d6f84386,27,44),(0x27c30d259f8c79dba7d6934,29,35),(0x1523817ffab636dcb29f262,30,54),(0x2054e48985ff6122d814388,31,34),(0x243ebf1c82f150a4d94150,31,41),(0x35dc28fe6223f69592985fc,31,47),(0x217eceea741a583ccfa9ec4,32,43),(0x382544abd03789d66c2f504,32,53),(0x326795cea6abe2ed007b1f8,33,34),(0x769421943eb5ede9651788,33,48),(0xa0aeb215fcef7e0b51b070,33,53),(0x19cdf8fc8201e3f58de7e10,33,54),(0x28c7e74cb1f02e19fe74132,33,55),(0xdc973755b161a3eac251bc,34,38),(0x8fd9938e8a48b1865a323c,34,42),(0x6f9b037e6b786716719574,35,39),(0xc5580d8b84b9f30b223afa,35,41),(0xdbbc439ef6883a875aeb8,35,42),(0x16e12d77ab8f3088fb4aa6,36,38),(0x1f60de36589b8aa1367405,38,44),(0x276fb367f54ffaeccb69f0,38,52),(0x51a85e4b8edb744d9e1419,38,53),(0x867e1d3938d8eed5b14f0,39,46),(0x31a7dbae3524e60ca59317,39,47),(0xa60596aaee916d1631fcea,39,54),(0x207c2fcfd0dc2bef47c435,40,47),(0x13d68736e1e905a18a4ae8,40,52),(0x421029c72856b92ed3827d,41,52),(0x2f49c0a7cfe3a7715e3d7a,41,54),(0x7b4cdd4f433eadaa15ec61,41,55),(0x2b06c8805e58ce201563a3,42,47),(0x114578b41f64b24dbd5a7c,42,51),(0xe9308ba3b8ccdda3bd2fae,43,43),(0x3de204dc371928c75cde786,48,48),(0x1646751236c0a4b6a877379,52,53),(0x544bca7074d53617ef5850e,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4131 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4131

namespace W113Vega13.C00.N4132
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4132.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1dac5fc430f06,0x110201000110,[.raw 2 0x35fdfd7 25 0x1360205350534052f0a2c0a240a22021a0418021702160f15]⟩,⟨2,0x2b4d2d7bbc0f8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x19901c9f82948,0x110101010002,[.raw 2 0x35dddff 8 0x12f020137020304]⟩,⟨2,0x104a84cb340a,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013702]⟩,⟨2,0x90683256f6ca,0x1002100111100,[.raw 2 0x1fdf55f 8 0x135020204012c02]⟩,⟨2,0x5a5b4691d0c8,0x110201001110,[.raw 2 0x35fdf57 12 0x12d0201370135012f020708]⟩,⟨2,0x6d0fb3c25b72,0x110101210000,[.raw 2 0x35dddff 16 0x1360135012f022302070a0137020304]⟩,⟨2,0x1bf40f190836,0x110101211000,[.raw 2 0x35ddd7f 14 0x135012f012d022302070a013702]⟩,⟨2,0x2b81ea5658cc,0x1001210111000,[.raw 2 0x1f7757f 8 0x135020704013202]⟩,⟨2,0x7477d17e88ea,0x1001210110001,[.raw 2 0x1f775fd 12 0x1370135012f020708012d02]⟩,⟨2,0x35f4a9d98eb8,0x110201000111,[.raw 2 0x35fdfd5 8 0x132020135020704]⟩,⟨2,0x7f231ff2661a,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020135020204]⟩,⟨2,0x402df619e7de,0x1001010200111,[.raw 2 0x1f77fd5 14 0x137020135012f012d022302070a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4132.length) := [(0x427e5c86b26d0,3,21),(0x9bbadfd217bc,3,22),(0x95c5547e01f8,3,40),(0x132eecebb6ca,3,41),(0x35f42ca19fe00,10,31),(0x880c7b7c246c,13,16),(0xd1fdf2c1255c,13,25),(0x85a59f3065266,13,44),(0x19fe2415c5052,13,45),(0x5aa95d03e8440,13,52),(0x2786839f3ceb2,13,53),(0x205cdc38e7cfc,13,54),(0x1161d8b4128e0,14,16),(0x1221df672e740,14,22),(0x2c28a422167f4,14,53),(0xca99af2ee5b8,16,24),(0x40b201de7110,16,25),(0x6466e62240a8,16,26),(0x1167005ea465c,16,32),(0x5b0ed3828580,16,33),(0x175dbb965530e,16,45),(0x27148b5fb84f4,21,35),(0x519f4aac6634,22,31),(0x178f2f1ed24b2,23,47),(0x4187c52f617c,24,34),(0x36b820fe1891c,24,36),(0x54f732df9c12,24,40),(0x1ebe5e10e83a,24,42),(0x3f142dcf60f68,24,44),(0x19ca68d217fa6,24,52),(0x469d2f982ff8e,24,53),(0x3464cd9c76112,24,55),(0x6ee309deb234,25,25),(0x97ec5ea32760,25,29),(0xbd6fa10f174c,25,30),(0x75901907cdf4,25,32),(0x737a9400a2da,25,43),(0x2839d6563e18c,25,53),(0x20112d09d72dc,26,35),(0x3ad4b94613326,26,43),(0x60a3aebbd174,26,52),(0x24feda1511ad6,29,54),(0x12d85991acd0,30,32),(0xebef5f3df168,30,35),(0x33604d6220ace,30,54),(0x14210c3d3a8c8,31,32),(0xf79765120f6c,31,46),(0xf0e0f52390c0,31,47),(0xaeff688fe94c,32,34),(0x5a609bef83d38,32,35),(0xbff38a4d24ba4,32,36),(0x40def431d049a,32,43),(0x75c0f732162a0,32,44),(0xdb17c458b19d0,32,53),(0x4dfea2fa1e340,33,35),(0x13d923af930ac,33,43),(0x1153798acbd82,33,44),(0x267495de3aaa2,33,52),(0x385af2698eaa0,33,53),(0x1ecab058fa004,33,54),(0x566c23de15e4,35,42),(0xaf72a19d27b,39,47),(0x7dd32fbbb754,40,47),(0x2b256b12a07d,42,46),(0x6b907870cbff,42,47),(0x341df35cf0a95,44,46),(0x120b272019721,46,52),(0x24cf88299c9b9,46,55),(0x120b272019721,48,54),(0x593b9bb9e6647,54,54)]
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
theorem conclusion : AffineWireTree.Solves t4132 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4132

namespace W113Vega13.C00.N4133
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4133.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x369de14438,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x15b966442c,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013602]⟩,⟨2,0x1c62693600,0x1001010112001,[.raw 2 0x1f775fd 6 0x13602012d02]⟩,⟨2,0xd2607b9c,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013602]⟩,⟨2,0x6206903b8,0x110201000111,[.raw 2 0x35fdfd5 8 0x132020135020704]⟩,⟨2,0x28e64eff2,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020135020204]⟩,⟨2,0x6a2b603e8,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13502012c020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4133.length) := [(0x289b17d52ac,1,35),(0x9238350fbe,1,45),(0x1a37dfe3be4,2,34),(0x108d8129e68,2,36),(0x35a7d5ddf6,2,51),(0x1e74beea78,3,15),(0x28d6d4e3c0,4,16),(0xe7a71dec5c,4,44),(0x27a36476cda,4,53),(0x198ff15f74,7,22),(0x48d1f70192,12,54),(0x5d196b8fc,13,13),(0x281c3ef64,13,14),(0xbeff7d640,13,22),(0x83cec2c700,13,35),(0x751807836,13,44),(0x5772492a90,13,45),(0x13c7a18242,13,47),(0x1dd7eb97a0,13,52),(0x5a24ab198,13,53),(0x494810428,14,22),(0x1323a11b08,14,44),(0x2c2e46d016,14,46),(0xb73428a64,14,48),(0x1e7a801dba,15,45),(0xdd24e680,16,25),(0x9f1e6ec4,16,33),(0x3b129ed4ee,16,45),(0x56bef44d08,16,47),(0x475dc1fe7c,20,35),(0x1dc126927c,22,24),(0x1c04b1728e,22,46),(0x8c5718fcc,24,31),(0xdc6c373ff4,24,34),(0xb7fd1a148,24,35),(0x3c1fcbda8,24,39),(0xa6a601b2,24,40),(0x1fed38fb4,24,42),(0x5653794722,24,44),(0xad7081268,24,47),(0x4a62e06e36,24,52),(0x2f28d77e02,24,53),(0x2af9c44478,25,34),(0x747f066,25,39),(0x3762e5b28c,25,45),(0x1d2193c414,25,47),(0xef0d4effa,25,53),(0x68f1c0b5d4,26,34),(0x19eb627956,26,47),(0x104b5cb510,29,35),(0x4d287f47dc,29,47),(0x9c63c79b6,31,47),(0x90a096077c,32,36),(0x359a1e220e,32,51),(0x1ba60bc324,32,53),(0x61dd76734,33,36),(0x26c7d2407c,33,53),(0xb26a64fc36,35,43),(0x23e4868dde,35,44),(0x1d91844f1a4,35,45),(0xfbea0f631a,36,45),(0x1035e144d,42,46),(0x40a594fdc3,44,46),(0x46bf94c126,44,47),(0xd2aa2ce0c0,45,45),(0x460bbb9e63,46,52),(0x1a100e8993,47,53),(0xcc0f995201,47,54),(0x1b4ffb4671,53,54),(0x34569431a0,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3e1c3f228,![2,-4,1,2,-1,-2,-2,2,0,2,1,1,2]),(0x326263155c,![1,3,-1,-2,-1,-4,2,2,0,2,0,0,2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4133 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4133

namespace W113Vega13.C00.N4135
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4135
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4135.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x26656,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,673,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,62951,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102013502]⟩,⟨2,0x4faed,0x110001020011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x2131b,0x1102110000,[.raw 2 0x3f5f5ff 10 0x133020135020c020306]⟩,⟨2,0x4a591,0x1101210000,[.raw 2 0x3f5ddff 38 0x1330202933602de3502de3402932b042a0b2802de230196226e1a01fa1601fa10460e07cf19]⟩,⟨2,4399,0x110012000111,[.raw 2 0x35f7fd5 6 0x13502013102]⟩,⟨2,7833,0x110012001111,[.raw 2 0x35f7f55 10 0x1350203040133020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4135.length) := [(2851,0,0),(6196,0,1),(4389,0,2),(0xb6975,0,3),(5066,0,4),(4142,0,5),(6059,0,6),(5834,0,7),(5124,0,8),(5150,0,9),(4960,0,10),(5736,0,11),(4073,0,12),(0x8cad2,0,24),(2808,1,1),(5323,1,2),(4491,1,3),(4999,1,4),(4142,1,5),(6082,1,6),(5218,1,7),(5275,1,8),(5290,1,9),(5312,1,10),(4665,1,11),(4265,1,12),(2574,2,2),(5744,2,3),(5072,2,4),(6078,2,5),(4187,2,6),(6075,2,7),(5423,2,8),(5475,2,9),(3083,2,10),(6070,2,11),(5544,2,12),(3006,3,3),(5214,3,4),(6484,3,5),(3657,3,6),(5225,3,7),(5772,3,8),(4576,3,9),(4259,3,10),(5640,3,11),(5634,3,12),(0x2728e,3,34),(0x43df5,3,36),(0x1306ae,3,44),(0x8925e,3,51),(2570,4,4),(5165,4,5),(5125,4,6),(4957,4,7),(4971,4,8),(5157,4,9),(5405,4,10),(5006,4,11),(5349,4,12),(0x14b835,4,52),(3282,5,5),(3662,5,6),(4865,5,7),(5510,5,8),(4950,5,9),(4412,5,10),(5051,5,11),(6130,5,12),(3283,6,6),(5344,6,7),(4840,6,8),(5010,6,9),(6138,6,10),(5289,6,11),(3970,6,12),(2602,7,7),(5746,7,8),(5218,7,9),(4506,7,10),(4649,7,11),(4591,7,12),(2533,8,8),(6003,8,9),(3535,8,10),(5199,8,11),(5652,8,12),(2028,9,9),(5428,9,10),(5521,9,11),(4045,9,12),(3637,10,10),(5155,10,11),(5679,10,12),(2021,11,11),(5385,11,12),(2679,12,12),(0x2255f,12,22),(0xb48e0,12,52),(0x22817,15,52),(0x1e30c,16,22),(40735,16,51),(82425,20,22),(0x8d9a5,20,43),(0x5cdb2,20,52),(0xd7611,20,54),(19814,21,51),(14977,22,22),(0x11de4a,22,34),(0x336fe,22,36),(0x23e4d,22,45),(0x34abd,22,54),(0x194bf,23,51),(0x245e0,24,24),(41616,24,26),(0x981b8,24,34),(0x1ad916,24,35),(0x40abe,24,43),(0xe1baf,24,44),(0x1195fb,24,52),(0x7fb54,24,53),(0x50f0a,25,51),(76871,26,44),(0x32eba,26,47),(44929,27,43),(0xc937d,29,35),(0x20ed5,29,52),(0x87c6e,29,53),(68589,30,51),(3672,31,31),(0x5c252,31,36),(0x4d27c,31,44),(0x7976e,32,51),(0x6ce32,33,52),(0x2420aa,34,34),(0x14bf72,34,35),(0x324414,34,36),(21352,34,40),(0x2711f,34,49),(0x1568f2,34,52),(0x597944,34,54),(0x240fbd,35,46),(0x2de7a9,35,48),(0x4ceaf,35,51),(0x34026f,36,36),(0x91629,36,43),(0x129eab,36,51),(0x12f89a,36,54),(10241,42,43),(0x6cd12,43,44),(73704,43,46),(0x6dae5,43,47),(0x51734,44,44),(0x8078b,44,46),(0x27a092,44,54),(0x1837d1,45,54),(0x39fb7,46,52),(0x781ad,46,53),(0x1f46d,47,48),(18551,47,52),(0xaf9f0,48,54),(0x7abfd,49,51),(69590,51,52),(0x272e5,51,54),(0x8b745,52,52),(0x1efbc5,52,54),(0x6b9f7,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(538,![20,17,19,-3,-7,-10,7,22,18,8,-40,2,-21]),(4329,![0,4,0,0,-2,2,1,-4,0,-1,-1,0,1]),(2355,![1,0,0,-4,2,1,-1,2,0,-3,-1,-3,4]),(116,![23,-18,40,9,-3,-7,5,-24,15,-7,20,-38,-8]),(2689,![25,21,-26,-34,0,-38,40,-1,-15,4,32,-4,-21]),(1253,![12,0,-4,16,-4,-3,12,0,-26,40,-14,-20,29])]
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
theorem conclusion : AffineWireTree.Solves t4135 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4135

namespace W113Vega13.C00.N4138
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4138.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xf4fd1e6d633ffc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x50b1925601b0dd8,0x110201010001,[.raw 2 0x35fddfd 8 0x12f020136020104]⟩,⟨2,0x18288cc8842ad60,0x110201010011,[.raw 2 0x35fddf5 8 0x12f020104013602]⟩,⟨2,0x79024fc598de9b0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4f6773153e25174,0x110201001110,[.raw 2 0x35fdf57 8 0x12d020138020004]⟩,⟨2,0x14165f4096d8c26,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x17af5a2921d6504,0x1001210110001,[.raw 2 0x1f775fd 8 0x138020004012d02]⟩,⟨2,0x145ad8d6c0b0b6a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102013502]⟩,⟨2,0x141f52f1e56de2,0x1001120111000,[.raw 2 0x1f5f57f 8 0x138020304013502]⟩,⟨2,0x41ebb20dd3c16c,0x1001210101110,[.raw 2 0x1f77757 8 0x136020104012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4138.length) := [(0x3bad05db3f86e58,0,47),(0xbb485bcb79ffb6e,1,55),(0x10f1ddddde3782cc,2,34),(0x304912743030ef0,3,3),(0xbb3b25d767ae802,3,55),(0x1264b80496b55cd8,4,34),(0x27311002cea1927e,10,54),(0x17390134c15d8bc,12,16),(0x64728ac678ff0,12,22),(0x3b2cf4f1f2eb668,13,36),(0xf8215c1352ca5a4,13,44),(0x18237ad56bdb56e,13,51),(0x93e99140ae38722,13,52),(0x5c276d11535ddd6,13,54),(0x1b678e82153f0f8,14,22),(0x1cae5aa9b0c218a,14,54),(0xd271a72a2fdbee4,16,45),(0x3e8a05922e1404e,16,48),(0x11f7e5110b578ea0,20,35),(0x11729118b492720,21,48),(0x8ea8b60c5c5f004,22,35),(0x3999e48c52001a,22,38),(0xea6364e0767576a,22,47),(0x1ca83add2fd40cb8,24,34),(0xa03f4f2c84702a,24,39),(0x1083f876f81d148c,24,44),(0x141a4124bb39836c,24,52),(0x1049964b27c6e348,24,54),(0x6456c336f045ec,24,56),(0x4264dde62d06674,25,43),(0x9206ce85e6bd96a,25,45),(0x41c42c21ac69668,25,47),(0x2eb947222854de8,25,48),(0x321e3d66db1a5c0,25,51),(0x8e820da3bb11a9e,25,52),(0xbb47f7f7a989d04,25,56),(0xf9b129834f6db94,26,34),(0xfb24aa491248de8,26,35),(0x1251450e47d7b74,26,47),(0x342296ce612dde4,29,35),(0x70da538d148f1c,31,35),(0x34cfdc5f4240560,31,47),(0x363ac607eecbec4c,32,34),(0x1409de41d1cee168,32,36),(0xcf0e4568315390,32,48),(0x117bbd1c69e50d42,32,51),(0x26ad1b3d0825f38,32,52),(0x34b4146d91dad94,33,34),(0x205fd4fb90cb8a,33,43),(0x13c3e1654a6a668,33,44),(0x8cb51fa75abaf0,33,51),(0xec55b4b2c3d31fe,34,46),(0x155e1c248a5c408e,34,53),(0x50b8465aeb6ce842,35,52),(0x845528854a9f89,38,52),(0x4d4828890ff80b,39,45),(0xe205e64392641,41,48),(0x31f76f3422d27af,43,45),(0x4d7a491b151b73d,43,51),(0x31289f9f66bd86d,43,53),(0x2236f49099241e87,44,46),(0xa03c431980b5586,44,47),(0x1d06c3cff48bfbef,44,51),(0x2001d8485bc313ae,44,53),(0x73ee5d10bcdb18c,44,55),(0x16349ea60b5456ba,45,45),(0x186e029a10f075c0,45,48),(0x5e9ff330dc42d70,45,53),(0x1950a6d3b8ea3ed,45,55),(0x2a00c0c454e5a039,46,52),(0x8d39f8614299378,46,54),(0xb896b36d2bcc4a2,47,50),(0x2936cfaa4a7f6c5e,47,52),(0x129a8721c860018a,47,54),(0xb140c71592f2c90,48,48),(0x9b71e496c00935,48,51),(0x3a84c96253f1949,51,52),(0x1e9ed7718bc1502,51,53),(0x78eb14dec9c618,52,52),(0x8d310da5bc210d8,52,55),(0x55985e09e0c753e,55,56)]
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
theorem conclusion : AffineWireTree.Solves t4138 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4138

namespace W113Vega13.C00.N4139
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4139.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x1b26ec9d8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1276a9ba24,0x110201010001,[.raw 2 0x35fddfd 8 0x12f020136020104]⟩,⟨2,0x4b1eb7d0c,0x110201010011,[.raw 2 0x35fddf5 8 0x12f020104013602]⟩,⟨2,0x122a6cd740,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8e4f86e0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102013502]⟩,⟨2,0x38584bb50,0x1101210000,[.raw 2 0x3f5ddff 41 0x13302643807cf35058a3402c53003a92e042a042911280bdc2303c22201d21a03861604d81010e61b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4139.length) := [(0x3012c9738,1,16),(0x211ce49c8c,1,43),(0x3c6716b37e,1,45),(0x390e1b1470,1,55),(0x414492362a,3,45),(0xde5c42be0,3,55),(0xb03fb562c,4,25),(0xee944047cc,4,44),(0x17115f8c0a0,4,52),(0x54d9a36c30,12,54),(0x186abd6c94,13,36),(0x188d575940,13,44),(0x54212a6a0,13,48),(0x6bcc53ede,13,52),(0x1b14c62fa8,13,54),(0x1b23df8174,14,56),(0x1c9d191054,15,34),(0x949c4db30,15,36),(0xda0f1f3f8,15,54),(0x13d7e67c34,16,45),(0x4712d774a,21,56),(0xba4190fa,23,51),(0x4bcf1a09c,24,25),(0xd63a1d9c8,24,34),(0x246254c94,24,39),(0x2308799520,24,44),(0xe40ae1a98,24,52),(0x17d8f8bd90,24,54),(0x13119590b0,25,36),(0xe0aa237ae,25,43),(0xa359cec1e,25,45),(0x6c13d25f8,25,46),(0x1dc791b6,25,47),(0x6df04b7ae,25,48),(0x153207db58,25,51),(0x1589e0c8da,25,55),(0x389247dec8,26,35),(0x2690d15a90,26,36),(0x20a88ea2c4,26,43),(0x7239e9484,26,51),(0x3d74783a0,28,51),(0x58026482,30,51),(0x3cf50d84,31,48),(0xa595d272c,31,51),(0x1ea33054a,31,56),(0x316f66c77c,32,34),(0x320b2e8dc0,32,36),(0x232298322c,32,51),(0x250bf69a48,32,54),(0xde5746984,32,56),(0x83d04893c,33,56),(0x1f40f4d558,34,45),(0xa9967cfa70,34,47),(0xe00469818,34,55),(0x29b1e5c790,35,36),(0x3e180a1968,35,46),(0x1d5d58faa,36,43),(0x377111f488,36,47),(0x4fcb59284a,36,53),(0x2060cccf6,39,45),(0x15e31ab50,39,48),(0x1273ec27,40,51),(0x40d459283,40,56),(0xc605e569,42,51),(0x111818b79,42,56),(0x153668db0c,43,43),(0x14dc995ad4,43,45),(0xfc6d62ebb,43,51),(0x153668db0c,43,55),(0x14d445f61c,44,45),(0x1d129e3d18,44,46),(0x24b7fa19d8,44,47),(0x2b053657e2,44,53),(0xedbeb66e6,44,55),(0x3cef8067f,45,48),(0xa008330ec,45,54),(0xbd321ce9,46,56),(0x441c38bb3d,47,52),(0x40e6441d68,47,54),(0x2b391ac061,47,56),(0xe4386c51c,48,53),(0x1384bb2b18,51,53),(0x1b240de780,53,54),(0x2209aec754,54,55),(0x15b074a7a5,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4139 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4139

namespace W113Vega13.C00.N4140
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4140
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4140.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x39c8b56cc186,0x110201010001,[.raw 2 0x35fddfd 8 0x12f020136020104]⟩,⟨2,0x1318ff8ad2ba,0x110201010011,[.raw 2 0x35fddf5 8 0x12f020104013602]⟩,⟨2,0x3914dd9b3ede,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2f1fd38b4a4,0x1001210101110,[.raw 2 0x1f77757 8 0x136020104012f02]⟩,⟨2,0x64144b24e9a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x24f2f5c2702,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2aa09572d44,0x110012000111,[.raw 2 0x35f7fd5 6 0x13502013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4140.length) := [(0xc1f851617784,3,13),(0x259c99a7b1b4,3,21),(0x72b000c4fab8,3,22),(0x3bd9b6ca1a54,3,25),(0xb643f5cc9ff8,3,32),(0x6181cd208504,3,33),(0x33a36ac1f7a,3,38),(0xb9db7f3cd308,3,46),(0x3dc449a2707e,3,47),(0x13645cd99b2a,3,53),(0xe6634d9b37e0,4,16),(0xd77929fed13c,4,25),(0xd53b7b459c3c,4,34),(0x18b071f319f2c,4,36),(0x143db301d333c,4,43),(0x34086bf60d05e,4,44),(0x1aadc3dd334aa,4,52),(0x6022207dcec,10,39),(0x402c1bae0d58,10,44),(0x10a6ba60dae90,12,12),(0x9debea94380,12,14),(0x612dc1893050,13,44),(0xbc0654b6208,13,48),(0x293b0577a5f6,13,49),(0x2b23d6d03f34,13,52),(0x67394fed72a0,13,55),(0x2d4f6d145d0,14,14),(0x11b4c98eb4e4,14,22),(0xb6c7e87ccec,14,55),(0x63f9c8e1c5d2,16,45),(0x862cf5f4094,18,51),(0x3ce042820f28,20,35),(0xe07f3f1e5128,22,35),(0x1739b2209e0,22,38),(0x5ed0b678dd6e,22,45),(0xa73e3efc157e,22,47),(0x3ccf472cd744,22,53),(0x68a281f68c4,23,35),(0x99e2ee2cfb4,24,24),(0x8b8af878950,24,39),(0x3afaa226091c,24,44),(0x1f890cf13c,25,25),(0x2e86621a00,25,33),(0xb8becccc30a,25,43),(0x27680a6df148,25,45),(0x3d7e3ecd5a6,25,47),(0x1242ff6801c4,25,48),(0xe4b269c4bca,25,51),(0x10a668c0b308,25,52),(0x82e0c7ae0e4,26,35),(0x2a24fd8e503e,26,43),(0x2dec85fc2e58,26,51),(0xc03ba73a310,26,52),(0x4a1fa13c45a,28,51),(0x2213e4942cca,29,45),(0x2485f6aaacd0,30,35),(0x1175a12cda8,30,51),(0x79b34c2d7f0c,32,34),(0x72fc26a36f48,32,36),(0x70de7cb93c8e,32,51),(0x42bc60e37a60,32,52),(0x66001332f16c,32,55),(0x39fd185d3578,33,35),(0x2875afc2e6b8,33,51),(0x15a3e34df0ac,33,52),(0xa87ca00e81f0,34,47),(0x89af0c6addcc,35,36),(0x1353b1c4968ca,35,43),(0x2ca551d84cbc,35,51),(0x7ab7a505ee70,35,55),(0x72ca2e2d27cc,36,47),(0xc6451ceabff,39,45),(0x7a32917b997,43,51),(0xb77917f6ac14,44,45),(0x9b4de5d0c626,44,47),(0x2ce265f320b3,44,53),(0x5d6a19cb47f7,45,48),(0x8b27b5c712ae,45,55),(0x6d0007f60eef,46,52),(0x273b5a46a354,46,55),(0xbe4d993b6b04,47,55),(0x37bde512ba3,48,51),(0x2bc12050ace6,53,55)]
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
theorem conclusion : AffineWireTree.Solves t4140 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4140

namespace W113Vega13.C00.N4146
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4146.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x66ae9c2f5514b17f90a80,0x100101211000,[.raw 2 0x37ddd7f 23 0x1360205340532052f0a22021902180416020e0a0c0f13]⟩,⟨2,0x5c385ecea6d4949dea3b6,0x120101010001,[.raw 2 0x37dddfd 10 0x12f020134020c020306]⟩,⟨2,0x535634407853ce31e2358,0x110101020001,[.raw 2 0x35ddffd 25 0x12f020539053805340530052d0a23041a021904180a0c0f15]⟩,⟨2,0xc0d79458a8e447fa20990,0x120101011000,[.raw 2 0x37ddd7f 23 0x1390205340532052f0a22021902180416020e0a0c0f13]⟩,⟨2,0x2daf2bbaaaf96dbb8fc92,0x100101211001,[.raw 2 0x37ddd7d 10 0x1360200040134020c04]⟩,⟨2,0x21e4bbe4fea1a73673abc,0x1102110000,[.raw 2 0x3f5f5ff 10 0x133020135020c020306]⟩,⟨2,0x25546b0d408ab64ea3e82,0x1101210000,[.raw 2 0x3f5ddff 12 0x1330201350222020c020308]⟩,⟨2,0x30fee2a47d3fdb94846f0,0x1201110000,[.raw 2 0x3f7d5ff 10 0x133020138020c020006]⟩,⟨2,0x36c562a13e534d43679a4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5c358ddb6d2c1684b1222,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x32b48e57867d4ba176c0b,0x110012001111,[.raw 2 0x35f7f55 10 0x1350203040133020c04]⟩,⟨2,0x16083327854f02d9b50c1,0x1110012001111,[.raw 2 0x15f7f55 10 0x135020c020306013302]⟩,⟨2,0x658ff825a2c7b2038fb87,0x110012000111,[.raw 2 0x35f7fd5 6 0x13502013102]⟩,⟨2,0x349c47a3be4ff5bb1ee3,0x1110012000111,[.raw 2 0x15f7fd5 10 0x135020c040133020304]⟩,⟨2,0x52563b7efef0518f2839c,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b0205390a330f2c14240a230219061602151e0c1413]⟩,⟨2,0x206541e02d29bfdfdfd66,0x1101001020011,[.raw 2 0x177dff5 25 0x1300219390a3514340f2e2824142304190a18021704161e15]⟩,⟨2,0x1c284eaab89e2d2b3502e,0x1101001010021,[.raw 2 0x177ddfd 10 0x1300201340224020306]⟩,⟨2,0x4110d4c0bb27151322d2,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x4a87d8476d82d5c141df6,0x1110010201111,[.raw 2 0x15f7f55 12 0x1350222020c020308013302]⟩,⟨2,0x4168ef0cb73ea56b647ce,0x110210001110,[.raw 2 0x35f7f57 10 0x138020133020c020006]⟩,⟨2,0x5bf07d5c5fc44e3640d2,0x1011010200110,[.raw 2 0x1d77fd7 10 0x134020c040136020004]⟩,⟨2,0x2bfd3a7240d287e4e408e,0x10110101120,[.raw 2 0x3dd775f 10 0x1340224020306013002]⟩,⟨2,0x29a375cac982bc33d618e,0x1011011200011,[.raw 2 0x1d75ff5 23 0x5390a330f2c14240a230219061602151e0c1413012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4146.length) := [(0x4ed06e2f2718d730da9e0,13,31),(0x19e1a189661b2e3396678,13,36),(0x1dcdcfa820a49361e255be,13,55),(0x3e2b8bbf05be14e190984,14,24),(0x28a9a5c0acfbe7a3a68a58,15,36),(0x9c5b06576c95912fa1794,15,55),(0x502a2da35699f239be69c,16,36),(0x172b51f472575b08ed5c96,16,45),(0x37ad29cc42bd9a5295106,17,43),(0xcb08f1eda2dc8cb43ab3c,17,48),(0x1d618d219131cb0ede930,18,22),(0x58a1dd7ddf56cdd028d64,18,35),(0xc56919dec0de0bc22dd5e,18,43),(0x5c61f12a18af3092e36d4,18,48),(0x4b602fc5afc65822b2e80,18,52),(0xe6355901e480f1dd10eae,19,48),(0xcfebe17594e479cf6268,21,36),(0x47428b464ae238f927fdc,22,22),(0x62454a24c34e88e1d00c4,22,24),(0x2dc71b748348bda4b17288,22,34),(0x172412f21a742fb2c73778,22,36),(0xcf73ff09d99b79bb7348,22,40),(0x19315be84a02396792238,22,42),(0x65108c4fff64d969270d0,23,25),(0x50dfd83f1d9ceff0c7e9c,24,25),(0x172690928d8b51d52f74d4,24,35),(0xe3bc5892948af60bbdf4,24,39),(0x22d145c4145bfd197e980,25,25),(0xe47f9b6f29d8390c47d40,25,36),(0x1c446fe56a36b9994d56ee,25,47),(0x1984b89114ae789e0cc76,25,48),(0x5fedefdeb55882037dd20,26,36),(0x104b4cb0d3bee2f86f808,26,40),(0x6000029decc0807445914,26,44),(0x36d5d27693c1ffa021eeb8,26,56),(0x1bf280f58717520bd6bade,27,53),(0x20507839739ad7c65488ae,27,57),(0x5b4a150193cc058060cc4,30,36),(0x40db64ee028c7ef87adda,31,46),(0x11f604cd8fb27ca86baa94,31,52),(0x63896e71a072204f7edac,31,53),(0x3aefe533d1097b5cf2b84,31,56),(0x2c342877135ecef5fdc88,32,47),(0xc5dd65e1b52cb21597cc2,32,48),(0xc6e52debf51102fd85ada,33,47),(0xac9544c191dae70586014,33,48),(0x16bdd291738fe76f30f68c,33,56),(0x46496b858061c9330e22c,36,38),(0x700e9575bebb9df004712,36,41),(0x1d6eaa98539b7574c8cb0,38,56),(0x200bc546b7a1461a09619,39,46),(0x3db05f7eb112d568247d4,39,51),(0x78a7a6b0e479ccd7831b,39,56),(0x872216783fef4085bd38,40,45),(0x41205dba953a9e351cdaf,40,46),(0x117e3194929a0afedf2b0,40,51),(0x87a2e8efa84204117983,40,52),(0x4307c35529bb8178c27c1,40,57),(0x25d1c17d6d5e674ea193e,42,45),(0x1e2bebc1d263a30a23d9,42,51),(0x31bb2c8f48fc8d9f688092,43,43),(0x69fc7e1a56bdb8023443b,43,45),(0x1f45eaeb32c92253fdcbc5,43,54),(0x9ff1d8ecce81689c95f90,43,55),(0x1b48ea907b730ed7805936,44,52),(0x3236af02a557f0a7f55406,46,54),(0x4954476949bdc6c3b754af,51,51),(0x81b7d136222cffe99aab4,56,56),(0xd1ed487eef02ec316bce7,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t4146 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4146

namespace W113Vega13.C00.N4148
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4148
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4148.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x8158782421a4,0x120101010001,[.raw 2 0x37dddfd 10 0x12f020134020c020306]⟩,⟨2,0x4b412fa6b444,0x110101010002,[.raw 2 0x35dddff 8 0x12f020139020304]⟩,⟨2,0x5156dfc12cd2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1accc4065592,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201390138013106]⟩,⟨2,0x69023a010792,0x110101011200,[.raw 2 0x35ddd7f 6 0x13a02013902]⟩,⟨2,0x2dba7a050dd2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5d279fbf1b46,0x100101211001,[.raw 2 0x37ddd7d 10 0x1360200040134020c04]⟩,⟨2,0x13fe1e6cf6ee,0x1100101211001,[.raw 2 0x17ddd7d 10 0x136020c020006013402]⟩,⟨2,0x2e32cfba65b5,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x50b8bf64116,0x1100101210001,[.raw 2 0x17dddfd 14 0x1390136012f020c080134020304]⟩,⟨2,0x3b930e855cb1,0x110012000111,[.raw 2 0x35f7fd5 6 0x13502013102]⟩,⟨2,0xf768b10164f,0x1110012000111,[.raw 2 0x15f7fd5 10 0x135020c040133020304]⟩,⟨2,0x9b79b6e84f0,0x1110012001111,[.raw 2 0x15f7f55 10 0x135020c020306013302]⟩,⟨2,0x33c4abd83ed6,0x1110210001111,[.raw 2 0x15f7f55 10 0x138020c020006013302]⟩,⟨2,0x40f27be92420,0x1102110000,[.raw 2 0x3f5f5ff 10 0x133020135020c020306]⟩,⟨2,0xbfa3b8c403e,0x110210001110,[.raw 2 0x35f7f57 10 0x1380201390131012f06]⟩,⟨2,0x38d59fbc6c2f,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xc503c84da74,0x1011010201110,[.raw 2 0x1d77f57 14 0x134020c02030601390136012f06]⟩,⟨2,0x2617a2b24e9c,0x10110101120,[.raw 2 0x3dd775f 10 0x1340224020306013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4148.length) := [(0x2fc9fd6ff6f2,3,40),(0x661b91c13b4,12,24),(0x242ce05091e3e,12,49),(0x7b9704d3af74,13,24),(0x9b2c9237b550,13,31),(0xc16240154d16,13,47),(0x74d935b29a34,13,51),(0xb95c12025ada,13,55),(0xedb15a25e03c,14,46),(0x10192b8a148a,14,47),(0x605cca5a4a6,14,55),(0x6e75e952b9ee,14,58),(0x4dbb53728d9cc,15,36),(0xc1ab2a82c3d6,15,55),(0x1e93de15335e0,18,35),(0xe04674544656,18,52),(0x38f94ce7797a,18,58),(0x1657c87790bc,20,56),(0x14c2310a372a,22,43),(0x27459be005d64,22,56),(0x41b09d96ee90,23,47),(0x12eb9e27d606,24,45),(0x46906cc49292,24,47),(0xa5ce6b8a4032,24,48),(0xc5ac437524ec,24,56),(0x1e76347867de0,25,36),(0xf3b1a3c33ef0,25,44),(0x192a42bb548d0,25,56),(0xf1157e5f4daa,26,54),(0x1f1fdce1d7422,31,47),(0xbfc1a802eb60,31,48),(0x22a095cf292c,31,53),(0x1204acc25e30a,31,56),(0x4766d2d8ef73c,32,36),(0x1fa7b2063b86,33,56),(0x409299dc11320,35,43),(0x2d7ce8ce27dc4,35,57),(0x4d2ddf989338,36,43),(0xab303561f87f6,36,48),(0x264eb5068310a,36,54),(0x23ed1940d3fd,39,45),(0xacab5a516fa,39,58),(0x1e511017302a,40,55),(0x3f6727880db,43,43),(0x34f3f20d0bbb7,43,45),(0x16a9dcba5036e,43,46),(0x12bc6c35ea6c1,43,55),(0xd9bbc087be54,44,47),(0x13ae3012dcf42,44,52),(0x2a7649170807e,44,58),(0x903e8a6762c8,45,45),(0x275faf0b40d17,45,51),(0x871e7ae8e665,45,56),(0x44413bf0dc71,46,48),(0xa93a33850504,46,53),(0x82de9d3430c9a,46,54),(0x74723617a2b,46,55),(0xf3b11ae0f71c,47,47),(0x1b9bce8e3a525,47,51),(0xd4af43e58e91,47,55),(0x39736d8f4bfec,48,48),(0x17c82705e5b76,48,54),(0x28072316bb289,48,55),(0x1110c057ee6b3,48,58),(0x212ba46e9af51,49,54),(0x24d672aaa3d5a,51,51),(0x2455390421a5a,51,52),(0x63a07a729f02e,51,54),(0x372f12d42ff51,51,56),(0x65dfe83a1654,52,56),(0xa2760ab886ac,53,53),(0x216c121a08ff2,53,55),(0x3a59031c073b6,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t4148 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4148

namespace W113Vega13.C00.N4149
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4149.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x1a992d5f78d51e46f4e,0x1100100211100,[.raw 2 0x17dfd5f 16 0x12b020c04013a0134012f020602030a]⟩,⟨2,0x11864b2f4f6952089cc0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7e5ec9fd3993f6199c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x8327571a5fe5c6449ee,0x110201010001,[.raw 2 0x35fddfd 21 0x12f02373a372d01270a1f0a1a20180a140a136911]⟩,⟨2,0x65fbffff83ff205b86a,0x110101010002,[.raw 2 0x35dddff 8 0x12f020139020304]⟩,⟨2,0x94ce8ef55997b881b0,0x110100210100,[.raw 2 0x35dfddf 16 0x134012f012b020c08013a0206020306]⟩,⟨2,0xf3fbcc105c61e996fe,0x120101011001,[.raw 2 0x37ddd7d 10 0x12f0203040134020c04]⟩,⟨2,0x9362427c4e82bc64752,0x110201001110,[.raw 2 0x35fdf57 22 0x12d025a3a412f322e012a02290a192e180a17018c11]⟩,⟨2,0x47ed48bdfbc4e1ae3e8,0x110201000011,[.raw 2 0x35fdff5 26 0x13a012f012d06012a01290128012701261421141a461801af11]⟩,⟨2,0x3f3e60448325ae51c10,0x1001010110021,[.raw 2 0x1f775fd 8 0x13a020404012d02]⟩,⟨2,0xa03555bf7c30aae7e4,0x1001210110001,[.raw 2 0x1f775fd 22 0x5a3a412f322e012a02290a192e180a17018c11012d02]⟩,⟨2,0x5d6b9e9d3bbc489ff0c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3f1385ab1dccaa7018,0x1110100211100,[.raw 2 0x15dfd5f 16 0x12b020c020a06013a01350133020308]⟩,⟨2,0x1c4795d74eac288c322,0x100101211000,[.raw 2 0x37ddd7f 21 0x136020a390534052f021d04160215020f0a0c1411]⟩,⟨2,0x11b39ddb005c11a660c,0x1100101211000,[.raw 2 0x17ddd7f 29 0x136020c04053a0a39053514340533052f0a2e021f021c021904161e17]⟩,⟨2,0x249148f1916313f146c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13502013102]⟩,⟨2,0xd12a60946edee006ee,0x110012001111,[.raw 2 0x35f7f55 10 0x1350203040133020c04]⟩,⟨2,0x1c8a5fcf4a6e7d207f4,0x1110012000111,[.raw 2 0x15f7fd5 10 0x135020c040133020304]⟩,⟨2,0x39423aee86aad92c808,0x1101001010021,[.raw 2 0x177ddfd 10 0x1300201340224020306]⟩,⟨2,0x5b1b74b2168e792da8,0x1110010200111,[.raw 2 0x15f7fd5 29 0xa3a0f390f35053405300f2f0a2e1e230810020f1e0c23170133020304]⟩,⟨2,0x40a3073a8bb9a4cc470,0x1001010101112,[.raw 2 0x1f77757 8 0x139020304012f02]⟩,⟨2,0x9e7a1c081de347bea2,0x21010100110,[.raw 2 0x3f777d7 10 0x13402012f020c020306]⟩,⟨2,0xa2a3430fbeb4ec2fb4,0x1011200011,[.raw 2 0x3f75ff5 16 0x13a01350133020308012b020c020a06]⟩,⟨2,0x2b5a0ca62b61a8ac09a,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13a02012a012901280127012614214620141a01af11]⟩,⟨2,0x78c64080cd928d9950,0x1001011200011,[.raw 2 0x1f75ff5 10 0x13a020604012b020a04]⟩,⟨2,0x14b93c5a48541434106,0x10110101120,[.raw 2 0x3dd775f 10 0x1340224020306013002]⟩,⟨2,0x110c0d71de05966aade,0x110011000112,[.raw 2 0x35f5fd7 10 0x13502013a0131012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4149.length) := [(0x7aac3019d0bd162ef8a,3,40),(0x11df99ea1ead125abe2,12,39),(0x5206c318441e77971e,12,42),(0x43d2c6b86fe3224ff0,13,13),(0x3abd39962f7558527c8,13,23),(0x57b255289c64f3f8760,13,24),(0x3a48bd94729686b888,13,27),(0x3aeb585e721c4992608,13,29),(0xc69810f7bf1f084e75c,13,31),(0x26496b2b1a73dd855b8a,13,48),(0xf0c005b9cd13ae8ad54,13,58),(0x52055d76dfdabbecb20,14,31),(0xa831f54b90162624602,14,56),(0x95c3c961da0e23ee724,16,24),(0x2a9c3052d048e302e7c,16,53),(0x8c2d33ef2b0776c961e,20,53),(0x856bc031553eccc2090,21,47),(0x6efd10b2f8db30750ec,22,22),(0x12ceb1902fe20632e5c,22,38),(0xcb461197793bc212020,22,53),(0x5f922e246d313ab029e,23,47),(0x109fbc5bab8532ec590c,23,52),(0x7d082484f6aef454010,24,35),(0xa6cc46e274b13ac404,24,38),(0x16792a3af1ae0445eb2,24,39),(0x238d2dc3e06c43f4be6,24,40),(0xef7596fc5cb43151f0a,24,48),(0x16f69d9f189b1d22e8a2,24,58),(0xb3515511e45506f310,25,29),(0x72a6ae51072313cc78,25,39),(0x8a53612100aa373506,25,40),(0x54866ff634de1d455d0,25,51),(0x9df006ce32c1a5efaf4,25,58),(0x100f64ebce544ce92512,26,43),(0x73bcefa46c2fa312364,26,54),(0x1ad2a506060d45cbe38c,26,58),(0x75434f5cd49dc15b782,27,47),(0x7abbb980a21756cab86,29,45),(0x4d6c7c4d0b31c32ac50,30,52),(0xccbb3f2dd4e8236e386,31,46),(0x5e9a81e3be667191d80,31,47),(0x5db11b06926aa013b6e,31,52),(0xc8220de31a5f9d29e8,31,53),(0x3434a68e1459d7f4d35e,32,43),(0x137de63f90085dc87ce0,32,54),(0x37774a9d499aa684b48c,32,58),(0x717a9ceaefab561b52,33,39),(0x1c825deecabbd659522,33,45),(0x159095f2448c7e64f64,33,47),(0x130267dafda84418c526,33,54),(0x5d38424b97bf1d5d74,38,47),(0x69c4f91ae9eb46d6a2,38,51),(0x4439a1aec85de2d4af4,39,45),(0x15485da9233d875e0e6,39,47),(0x2032b429803cd26faee,39,52),(0x4a6f0204b41d6a76899,40,47),(0x1724f7a487d1d82c50b,41,45),(0x1b33ad0707e69b3b803,41,47),(0x4e1d54ad228786378f,42,52),(0x1751b211b39ae8a399,42,53),(0xd59114ffaef4e31384b,48,48),(0x2434b21534eba4467271,51,51),(0x2e9ad7912fd564d3199,53,56)]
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
theorem conclusion : AffineWireTree.Solves t4149 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4149

namespace W113Vega13.C00.N4150
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4150
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4150.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x36a70860f526fc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5dbad75feb8a76,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x109135612e87492,0x120101010001,[.raw 2 0x37dddfd 10 0x12f020134020c020306]⟩,⟨2,0x12d25f977f48,0x1101001010021,[.raw 2 0x177ddfd 10 0x1300201340224020306]⟩,⟨2,0xce31a37c5fa766,0x110102001110,[.raw 2 0x35dff57 8 0x12d020138020704]⟩,⟨2,0x75e215591561ac,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x108b7dce4ea8e4,0x110110201110,[.raw 2 0x35d7f57 32 0x53741367834052e322b02281422301f161d141a021848100a0701f51b013802]⟩,⟨2,0x206282a37d8e18,0x120101011001,[.raw 2 0x37ddd7d 10 0x12f0203040134020c04]⟩,⟨2,0x19228356f39c34,0x110012000111,[.raw 2 0x35f7fd5 6 0x13502013102]⟩,⟨2,0x4720375649fb82,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102013502]⟩,⟨2,0x2c24e2731f71a8,0x1110012001111,[.raw 2 0x15f7f55 10 0x135020c020306013302]⟩,⟨2,0x7d775e53ba9b4,0x1101001210001,[.raw 2 0x177ddfd 12 0x138020b0401340224020306]⟩,⟨2,0x35382d7b6b3bf8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x24bfca3bd7fd8a,0x100101211000,[.raw 2 0x37ddd7f 29 0x136020538233405301e2f012a14240a220a1a02181016040e320c4619]⟩,⟨2,0x40bc2a47938ace,0x10110101120,[.raw 2 0x3dd775f 10 0x1340224020306013002]⟩,⟨2,0x1176c62c5e8aac,0x1011011200011,[.raw 2 0x1d75ff5 16 0x1380134012c0224020c02030c012b02]⟩,⟨2,0x249b2b151939ba,0x1011010201110,[.raw 2 0x1d77f57 16 0x134020c0203060138012c012b022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4150.length) := [(0x483142f110a1ec,3,39),(0x833fbe2207da38,3,40),(0x30c634582c40664,3,44),(0x1cc9df9105e2304,3,46),(0x1bf9ccbb2d01a84,12,45),(0x3231609f15b9032,12,51),(0x89011bede30c7c,12,56),(0x38bf96abaf0078c,13,36),(0x276d9d643918c52,13,44),(0x5e2eff41df13ee,13,48),(0x36a6c9b7ef84a0,13,51),(0x1649386c657819a,14,45),(0x64a2fd8fddde428,15,36),(0x1741b2a5cbcfe96,15,46),(0x74c2e69f65065e,15,48),(0x427e35764995aa,15,55),(0x187f3cbf0fbccc,16,24),(0x794b233aef15ec,16,36),(0x69d49ec4c8ac66,16,45),(0x289501e8755178,16,46),(0x30603b4fe6039d8,16,56),(0xb6166878049f18,18,52),(0x556ac01b481f3e,20,45),(0x4b361fcfea52c,22,43),(0x23ca2455b19a114,22,45),(0x37b5e0147a19b2,22,53),(0xcea5ac8471710e,23,47),(0x10127372fd5de4,24,29),(0x71176ac3b630828,24,34),(0x482f8cf781cca,24,39),(0x2edc02f933345a0,24,44),(0x949465c832bbe2,24,45),(0x15d52b8184b268,24,47),(0x8235c677bd58c6,24,48),(0xbc37bbeaf8d0,25,44),(0x39cd53fe81a368,25,47),(0xd7170343bc3b0a,25,48),(0x1fc0d44f169dae8,29,53),(0x8ddad697a428b6,31,52),(0x2d7626db3dc5034,32,36),(0x3e5c0e7e6d4d64,32,48),(0x14dc30c2aaf12d48,34,35),(0x1aa1257c68dcb3e,34,53),(0x2690a16f513dc34,34,54),(0x1938f82fd083618,35,36),(0x1e4f47b2632f704,35,46),(0x2e7b621af0c26b6,35,50),(0x3bc2dcfbde2aa5c,36,47),(0xbf3154db7b6be8a,36,52),(0x1dd8ef2b7d0b2e6,36,54),(0x22820c94a13e3f,39,45),(0x5dee2ebf3edcf,39,46),(0x464ede5626d8a,42,52),(0xa0cf84761af9715,43,45),(0x1986b14b6057218,43,48),(0x1b0996009d1c252,43,55),(0x165832e18d42ef4,43,56),(0x2f3f61486006e0,44,47),(0x7ceead3ff92e8db,44,52),(0x22baaa182afa6a8,44,53),(0x16d302201248f35,45,45),(0xc715329167ebde,45,50),(0x1834cc53531ba25,46,53),(0x12323620cf5319b,46,54),(0x26f55697bcd569e,47,47),(0x3302f3fee72416b,47,51),(0x7e812d0f0a25012,47,55),(0x2b34a31d22fc976,48,48),(0xc50ccd520f8998,48,53),(0xa7ecbce24fee4c,48,54),(0x114c01b6db0d6dd,48,56),(0x46b033fdd429070,51,51),(0x11679077ff7190f,51,54),(0x5bfde16e716417,53,55),(0x22aed15c7f96b85,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4150 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4150

namespace W113Vega13.C00.N4153
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4153
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4153.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x22ca7528ec4d79b3c65b0,0x120101010001,[.raw 2 0x37dddfd 10 0x12f020134020c020306]⟩,⟨2,0x891ba5d300ab43907d8,0x120101011001,[.raw 2 0x37ddd7d 10 0x12f0203040134020c04]⟩,⟨2,0x463c77acc0a9dfedff08,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102013502]⟩,⟨2,0x20cc929a5c7ba20cb737c,0x120101010000,[.raw 2 0x37dddff 22 0x13902012a01290128012701261421141a461601af11]⟩,⟨2,0xcbe21da002b1c5921982,0x120101011000,[.raw 2 0x37ddd7f 28 0x1390203044b374b344b304b2e032a0229141a0a193c161415029315]⟩,⟨2,0xdf0720c11b86895ed99c,0x100101211001,[.raw 2 0x37ddd7d 10 0x1360200040134020c04]⟩,⟨2,0x24a4c4b3c377d60e35d2,0x1102111000,[.raw 2 0x3f5f57f 10 0x1330203040135020c04]⟩,⟨2,0x17f03e831f5fa748e4ec0,0x1101210000,[.raw 2 0x3f5ddff 10 0x1330201380223020c06]⟩,⟨2,0x7f7fa16985944383ce00,0x1201110000,[.raw 2 0x3f7d5ff 8 0x133020138020c04]⟩,⟨2,0x1221d7b520ae01aabd020,0x110012001111,[.raw 2 0x35f7f55 15 0x13502030401370133013101300209]⟩,⟨2,0xce6a86a62bceaf42f44a,0x110101020000,[.raw 2 0x35ddfff 20 0x13902012a012901280127012614215a1a01af0f]⟩,⟨2,0x1dbb7ec8ba78086bcfef6,0x110012000111,[.raw 2 0x35f7fd5 6 0x13502013102]⟩,⟨2,0xb99df0f7b4d2b70cbb18,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x15336c45591be03deeb1a,0x110210001111,[.raw 2 0x35f7f55 13 0x1380201370133013101300209]⟩,⟨2,0x19c200cdd2a4942dbde9c,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b0205390537052d052c0419041602120a0f]⟩,⟨2,0xd397512b1b7e51e17436,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x10e0223a9b72a2311bd8,0x10112101100,[.raw 2 0x3dd775f 12 0x13701350133040308013002]⟩,⟨2,0xe80c5cc63f80a7250f42,0x101201010011,[.raw 2 0x377ddf5 12 0x13801330130060137020304]⟩,⟨2,0xf288937fb8d8984774e,0x1101001020011,[.raw 2 0x177dff5 25 0x1300223390a370f360a34052e061f0a1a0418021708161915]⟩,⟨2,0x1d1d6167ebe0adcd9c4,0x1021010101110,[.raw 2 0x1f77757 10 0x134020c020306012f02]⟩,⟨2,0x3a0049abef5495345c0c,0x100100121100,[.raw 2 0x37df75f 17 0x12b020a390530021f021902180416050d]⟩,⟨2,0x633a8b0e20a1545f922a,0x11010201110,[.raw 2 0x3d77f57 14 0x134020304013701360130020008]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4153.length) := [(0x22baf7e417c2fad0625e8,3,40),(0x95dfd4cf3f89031202b0,3,42),(0x5032d1768cee857ce43c,13,31),(0x42a1aa4e6c2b7b7ef1c98,14,57),(0x54afe9bb13ad39dc286c4,16,36),(0x21af4aa8af485c7afcdae,16,43),(0x57f9c1dfdd6a0ebf482de,16,46),(0x46440d0f6d4a9bca9dca,16,50),(0x61e04725ed84b839a42e6,17,43),(0x445a963c8495b2bdd3792,17,48),(0x1b7ca606c710d28be1620,18,22),(0x1dd88979c9d992e56bd18,18,35),(0x1c80d9044e157a4604bc0,18,48),(0x5fb0d93976ab9074ba33e,19,48),(0x7c999269ad1f2dbb41c4,19,54),(0x5ffc808b484a75414c3e,21,51),(0x5981b6758d09d45af12a,22,39),(0xf801f3dc064f891aa4a,22,40),(0x48ae55e3f9485fe46452,22,42),(0x14f3f04290b0f7a7e5f08,22,44),(0x1066a2a39f92a21bb48dc,23,25),(0x612343c9069926191b600,23,57),(0x464afc9a61e98d749838,24,24),(0x17c64a64f473b9da90cac,24,25),(0xd24a33457031ee1108c,24,30),(0xe6c8ac043153e9296ee4,24,31),(0x55e1df87cdd8dd17096fc,24,45),(0x188fa1b38274f28f23c64,24,53),(0x423de72f06c70d08a5004,25,51),(0x252b24260ae0fc5b4823c,26,31),(0x1bf52f48692d35fb873fc,26,36),(0xa003ae929628683a0627a,26,44),(0x61a13d0c638cb2ba269e,26,54),(0xc4a44b0bb12ec10a59068,26,56),(0x5405a7ef446d5de491318,27,44),(0x29f55b08c82d64dc52ac6,27,53),(0x75f708a72a4ccbbe00a8c,27,57),(0x2457593d2fe3d1edda540,28,51),(0x363baa9049a5e1aee5c78,29,44),(0x429adc381837b4b1d9fba,29,54),(0x92e99a9029940770fd48,31,31),(0x362641e8af976a897d4d0,31,53),(0xcdac33bc0ff2e6383544,31,56),(0xbaccd63f5f4f1ee91ad5c,32,36),(0xfb062039f835de75258e,32,43),(0x36d9f695d8a017f13191a,32,48),(0x1c773d2acc03ca25faf7c,33,36),(0xe61b4ffec241a7874974,33,43),(0x44b19ffb5320e67a2aaec,33,44),(0x3dbbe167fae9106c6a33a,33,48),(0x881a655730c635f32c00e,33,57),(0x245d43446af790f0340c,35,42),(0x11f7695eb789ffaa1f4c,36,38),(0x67ba948d9dba927958ea,36,39),(0x1cf8de9abaa9bb0ad12c8,36,41),(0xd0d660a03e64b1de308,38,57),(0x118c1ca6e745b91d2a59e,39,45),(0x92f6c04b849f9c135613,39,51),(0x416b66656def86ccc002,39,55),(0x1521db45bf2edb0b6a28,40,46),(0x7f48a3fca6ad55c748d3,40,57),(0x1297beeb92971f963438,41,48),(0x179a17cfbd5cb0f7865f,42,45),(0x1dd0d020a1507b0ed223,42,48),(0x1542947bb73528020405,42,52),(0x6fffc5d0942b3b068fb4,44,46),(0x11d201454ed75d34e8f440,46,54),(0x21f1c99477e523244df9c,51,51),(0xeeb9f2a59504f13360ef,51,52),(0xdc796c96bf5b73fa1f350,53,56)]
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
theorem conclusion : AffineWireTree.Solves t4153 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4153

namespace W113Vega13.C00.N4155
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4155.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2f76c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,13318,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,91144,0x120101011001,[.raw 2 0x37ddd7d 10 0x12f0203040134020c04]⟩,⟨2,0x3ef10,0x120101010001,[.raw 2 0x37dddfd 10 0x12f020134020c020306]⟩,⟨2,6500,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020a37053605310530052f052d0a2c041906160f13]⟩,⟨2,7239,0x1001010101112,[.raw 2 0x1f77757 6 0x13902012f02]⟩,⟨2,0x28f5e,0x100101211001,[.raw 2 0x37ddd7d 10 0x1360200040134020c04]⟩,⟨2,28762,0x1110210001111,[.raw 2 0x15f7f55 8 0x138020c04013302]⟩,⟨2,24444,0x110012000111,[.raw 2 0x35f7fd5 6 0x13502013102]⟩,⟨2,79611,0x110012001111,[.raw 2 0x35f7f55 15 0x13502030401370133013101300209]⟩,⟨2,43186,0x1110012001111,[.raw 2 0x15f7f55 10 0x135020c020306013302]⟩,⟨2,34969,0x1101210001,[.raw 2 0x3f5ddfd 14 0x133020004013a0222020c020308]⟩,⟨2,50833,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4155.length) := [(17795,0,0),(35590,0,1),(35564,0,2),(35534,0,3),(35551,0,4),(35583,0,5),(35571,0,6),(35584,0,7),(35561,0,8),(35544,0,9),(35580,0,10),(35606,0,11),(35593,0,12),(0x2c880,0,46),(0x289d3a,0,47),(0x89801,0,48),(17801,1,1),(35590,1,2),(35565,1,3),(35553,1,4),(35569,1,5),(35545,1,6),(35604,1,7),(35559,1,8),(35558,1,9),(35595,1,10),(35579,1,11),(35597,1,12),(17780,2,2),(35611,2,3),(35588,2,4),(35527,2,5),(35582,2,6),(35592,2,7),(35560,2,8),(35572,2,9),(35601,2,10),(35598,2,11),(35599,2,12),(17781,3,3),(35562,3,4),(35505,3,5),(35548,3,6),(35627,3,7),(35556,3,8),(35564,3,9),(35615,3,10),(35615,3,11),(35579,3,12),(0x2a459,3,18),(0x485c0,3,40),(0xac9ff,3,43),(0x24833f,3,48),(0x4fec53,3,55),(0x59c8f9,3,56),(17793,4,4),(35583,4,5),(35579,4,6),(35552,4,7),(35586,4,8),(35588,4,9),(35557,4,10),(35558,4,11),(35547,4,12),(26052,4,18),(0x45aef9,4,36),(17769,5,5),(35595,5,6),(35545,5,7),(35563,5,8),(35553,5,9),(35589,5,10),(35582,5,11),(35562,5,12),(17783,6,6),(35548,6,7),(35574,6,8),(35551,6,9),(35561,6,10),(35589,6,11),(35549,6,12),(17794,7,7),(35570,7,8),(35542,7,9),(35593,7,10),(35568,7,11),(35617,7,12),(17790,8,8),(35596,8,9),(35564,8,10),(35578,8,11),(35536,8,12),(17775,9,9),(35577,9,10),(35575,9,11),(35532,9,12),(17788,10,10),(35579,10,11),(35549,10,12),(17788,11,11),(35542,11,12),(17813,12,12),(0x31395a,12,43),(0x1481d6,12,48),(0x11e8ec,15,36),(72040,16,51),(0x1ffff,17,36),(0x19403,18,26),(0x5b84d,18,34),(89953,18,35),(0x2a75a,18,48),(0xd9a67,18,58),(0x22c8d,22,24),(0x551c0,22,43),(0x7afc7,23,48),(0x683c9,24,45),(0x5e2a3,24,47),(0x19864,24,51),(94414,24,54),(0x4360f,25,36),(83317,25,44),(0x5b939,25,47),(13948,25,56),(0x3560d,26,43),(0x70cab,26,44),(0x26d88,29,51),(0x2b822,31,34),(0x18de0,31,58),(0x6856f,33,48),(0x58569,34,57),(0x282ca7,35,36),(0x42a08,36,43),(0x40b58,36,47),(0x193885,36,48),(0x19109e,36,51),(0x1585df,36,52),(0xb1d51,36,54),(0x216571,36,55),(0x4e5df,36,58),(31731,39,51),(12745,40,48),(0x53ef8,43,43),(0xc88c0,43,46),(0x9c3e2,43,49),(0x2f082,43,57),(0x237fed,44,46),(0x21ea3d,44,51),(0x1f741,44,52),(0x13ad93,44,58),(0x845e5,45,45),(0x2507a,45,54),(0x6650e,45,55),(0x8f582,45,58),(0x77758,46,48),(0x2d840e,46,54),(0xd4f8a,47,47),(0x74cf4,47,48),(22844,47,51),(0x9f5d5,47,56),(0x316b8,48,48),(0x75b7a,48,53),(0x18b3a6,48,54),(0x2d7d08,51,54),(0x920c7,51,55),(0x330f9,55,57),(0x21e8c5,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(74509,![1,-3,2,0,-1,4,2,-3,-4,-4,0,0,3]),(0x209b6,![2,-1,0,0,2,-1,1,4,-2,-2,-2,-1,-2]),(0x2d36d,![1,-3,1,-4,1,-1,-1,0,0,1,2,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t4155 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4155

namespace W113Vega13.C00.N4158
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4158
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4158.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x12572553c79c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x10caf39303f4,0x120101010001,[.raw 2 0x37dddfd 10 0x12f020134020c020306]⟩,⟨2,0x7616954621c,0x120101011001,[.raw 2 0x37ddd7d 10 0x12f0203040134020c04]⟩,⟨2,0x582283f5738,0x110101010002,[.raw 2 0x35dddff 6 0x12f02013902]⟩,⟨2,0x351813e400c,0x210110101100,[.raw 2 0x3dd775f 12 0x137012c012b020308013002]⟩,⟨2,0x28554886fbc,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020137020304]⟩,⟨2,0x3c4769376ac,0x2010110101100,[.raw 2 0x3dd775f 8 0x137020304013002]⟩,⟨2,0x278928ee6c0,0x1020110101100,[.raw 2 0x1fd775f 14 0x13702030401340130012f020308]⟩,⟨2,0x775d785a17c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13502013102]⟩,⟨2,0x207d30e9628,0x110012001111,[.raw 2 0x35f7f55 15 0x13502030401370133013101300209]⟩,⟨2,0x64d6afa74,0x12110101100,[.raw 2 0x3dd775f 12 0x13c01370134020308013002]⟩,⟨2,0x1e588c074a0,0x1021010101110,[.raw 2 0x1f77757 10 0x134020c020306012f02]⟩,⟨2,0x78eebd9f240,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1fb81964e44,0x100101211000,[.raw 2 0x37ddd7f 23 0x13602143b053719340530052e012a02190c16080d3713]⟩,⟨2,0xf5fb57350c,0x100101211001,[.raw 2 0x37ddd7d 12 0x13b0136012c060134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4158.length) := [(0x225b71f240d8,3,14),(0x132393e5820,3,16),(0x542c0a1f5c18,3,22),(0x39b357afc0,3,40),(0x19d3773dd6a0,3,44),(0x40813bae4f78,3,46),(0x474b0c2e8184,3,47),(0x51b618f74a98,3,48),(0x4b39283d8dc4,3,56),(0x34dab340ffde0,4,36),(0xd534867a732c,4,44),(0xbebdf436c970,4,54),(0xd50290b7a0a8,4,60),(0x29b22c16ae0,13,31),(0xa136f825dfc,13,60),(0x30f98b544b8,14,22),(0x17a52e9fa28c,14,48),(0x11526336e34c,14,53),(0x589fb3c5da4,16,59),(0x2ea8ce01a2c,22,53),(0x1b671d5b6798,22,55),(0x178d073979b0,24,34),(0x283b15462c38,24,36),(0x20c93e1a7200,24,44),(0x161f43fcdcda,24,45),(0x9351c448b44,24,48),(0x109796fccfea,24,55),(0x1a79273d8064,24,57),(0x16e742064a88,24,58),(0x3b2954d0f30,25,34),(0x1888344bf2c4,25,44),(0x244d9ee1c3e,25,55),(0xb46b7dd37b4,31,52),(0x1624960436fe,34,45),(0x3b7918d926b0,34,51),(0x126f48942f018,35,36),(0x8e4b2b5a2ecc,35,43),(0x3a7dd908e954,35,51),(0x20862b031a98,35,54),(0xd3edea0c298c,35,57),(0x8ad6400e988,35,58),(0x5527525593c0,35,59),(0x2252b87e5374,35,60),(0x9c203fa62f38,36,45),(0x280284790e10,36,46),(0x2ed0eaf7e7a4,36,55),(0x60fda5cbe25,39,45),(0x7c90826704,39,51),(0x31685074b20,42,45),(0x32c2db83ce2d,43,45),(0xe0514601662,43,59),(0x1fa1ee7d6f59,44,45),(0x284959e4508c,45,48),(0x1bc5a2ddbe94,45,51),(0x13dcdda34d78,45,54),(0xd4621263a7b,45,55),(0xca3dce9de7d,45,57),(0x4d0ee254f79d,45,58),(0x386904b8d0b2,46,53),(0x19250b22bfca,46,54),(0x1c324c845a4,47,47),(0x252a56d4736c,48,48),(0x1ad0e4f129ec,48,51),(0x6d3096bfb4ca,48,59),(0x225bc70ce654,51,51),(0x1485d0826cce,51,54),(0x1085897d9055,51,55),(0x5f8a18ae4c8,51,58),(0x2d4692660034,52,53),(0x2e47507bb897,52,55),(0x3c474556c26e,52,57),(0x3264dba8de74,52,60),(0x22c5dc47f88c,53,53),(0x4fd370a9045a,54,59),(0xe253723139b,55,55),(0x340342ac2b1d,55,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4158 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4158

namespace W113Vega13.C00.N4159
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4159.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xd18717045c88c04248,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x5bdae79b05effe77794,0x1020100111100,[.raw 2 0x1fdf55f 10 0x13c0131012e06012c02]⟩,⟨2,0x8a308908b8edfeebdf2,0x1000100111102,[.raw 2 0x1fdf55f 6 0x13b02012c02]⟩,⟨2,0x66223bec7b05c751ffa,0x120101011001,[.raw 2 0x37ddd7d 10 0x12f020304013c020904]⟩,⟨2,0x7edc40bcf579d900c18,0x110101010002,[.raw 2 0x35dddff 6 0x12f02013902]⟩,⟨2,0x1950018f971b8b3a8b4,0x110101020001,[.raw 2 0x35ddffd 23 0x12f02053c053605340530052d041a0418020d0a030f13]⟩,⟨2,0xefba6f2a2688189d582,0x120101010001,[.raw 2 0x37dddfd 10 0x12f02013c0209020306]⟩,⟨2,0x7e9ec0f6184a6a8d9ae,0x110101021001,[.raw 2 0x35ddf7d 29 0x12f0203040f3c05350a340f30052d0a2b021d021a04190a18020d1e17]⟩,⟨2,0x90e35163585fc7faf1e,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020f3c05320a31052f0f2c02190217041602121413]⟩,⟨2,0x209920927e6f8a615bc,0x1001102110000,[.raw 2 0x1f5f5ff 15 0x13701330131013002090135020304]⟩,⟨2,0x1455625ac9bf5f31424,0x110210001111,[.raw 2 0x35f7f55 13 0x1380201370133013101300209]⟩,⟨2,0x277cc9b703097c93a1c,0x1101210000,[.raw 2 0x3f5ddff 10 0x1330201380223020c06]⟩,⟨2,0x3093d3e64c869ed298c,0x1110210000111,[.raw 2 0x15f7fd5 12 0x13801370130060133020304]⟩,⟨2,0x1012df217e7111b2192c,0x1102110000,[.raw 2 0x3f5f5ff 10 0x133020135020c020306]⟩,⟨2,0x4af38e6ecfba2d79d1c,0x1102111000,[.raw 2 0x3f5f57f 10 0x1330203040135020c04]⟩,⟨2,0x89faa4cb2d1d76a568a,0x1101001020011,[.raw 2 0x177dff5 23 0x130020a3c05360a340f2f052e021f021906181e030f13]⟩,⟨2,0x1118931a7881cf41fee2,0x110012000111,[.raw 2 0x35f7fd5 6 0x13502013102]⟩,⟨2,0x1b7ffcc7b0be1cf0e72,0x110012001111,[.raw 2 0x35f7f55 15 0x13502030401370133013101300209]⟩,⟨2,0x4a98716e281aa46daba,0x121001010011,[.raw 2 0x377ddf5 14 0x1340130012f0203080137020304]⟩,⟨2,0x1e1de1125f70973bd8a,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020137020304]⟩,⟨2,0x6615884170c6e712ca0,0x10110121100,[.raw 2 0x3dd775f 23 0xa3c05360a340f2f052e021f021906181e030f13013002]⟩,⟨2,0x9bc8a6a05bbb5d98452,0x1001010121110,[.raw 2 0x1f77757 23 0x53c053605340530052d041a0418020d0a030f13012f02]⟩,⟨2,0x190c34b767f0fe17482,0x1110010201111,[.raw 2 0x15f7f55 10 0x1380223020c06013302]⟩,⟨2,0x1d661320325e796e598,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x34dcb10110159e8ad26,0x110011200110,[.raw 2 0x35f5fd7 29 0x4b3c643601af354b34322b012a0427322314201419140d01fa17013a02]⟩,⟨2,0x1a763f37d6a3d51573c,0x110110001121,[.raw 2 0x35d7f5d 12 0x13802013c01330130020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4159.length) := [(0x11878baad7588d176aac,3,40),(0xbcf2d9658ccf7399cb8,3,42),(0x19aea7eda5a312c56b7c,13,31),(0xd0144b703fd2bc03420,13,36),(0x30c75881265f3cd083c,14,14),(0x2310e4791e5aad5919b2,14,46),(0x4f49e16283503773072,14,52),(0x1d2301249a3222f8740c,15,36),(0x2e13463df056f86e348,16,24),(0x1401b32e440a59f37fde,16,59),(0x322bf0920e9de20845c,17,43),(0xd0c05adc59ebf545b7e,17,48),(0x2417563825b349710304,18,60),(0x3d1c402b4b267a46b94a,19,48),(0x2a4b28dd1656406bd8c,22,22),(0x24c5840cb89c2689c24,22,58),(0x1ea5f9b2039e74f2a072,23,60),(0x750b244a71c78e96dcc,24,25),(0xf5661c9f496883f9e70,24,26),(0x22c0b7cb745014c73b70,24,31),(0x2fbada04806993be902e,24,54),(0xf2cf3419c2bfc112c74,24,57),(0x4463702b8ac8ce39b696,24,60),(0x14e038e00913dc167018,25,44),(0x18d9863d4d87db837fa,25,54),(0x8b765c74f37525cf4c,25,58),(0x19689fe2a8db288ebd26,26,43),(0xb271221e2f4ee1504ce,26,44),(0x18acf946ec2892f4f964,26,48),(0x6d55096689fc06ca0bc,29,47),(0x3aa88cbaf8d52ad7047e,29,54),(0xf9afeca4496133495b6,30,43),(0xe0a0333f290e08ba026,31,43),(0x1c827c9ac21e823d630,31,45),(0x45ef1952442fb7e2c40,31,46),(0x17280495b1c5a3bd4a90,31,52),(0x296086f6a36fb79642f0,31,53),(0x23199094d49517850b1e,31,60),(0x23414ae8399d7240909e,32,43),(0x11df40863de0e3743fe2,32,58),(0x6f62f551a72ef605a1c8,33,36),(0x2fd2efc8f0df03d137e,33,43),(0x1f584f1759b7bdf6903a,35,58),(0x6313170d3523e11190c,39,45),(0x1784cf2c29d9663c6d1,39,46),(0x146c383696f398fa98d,39,51),(0x54baa6aeb8269646b75,40,46),(0x2e1fe6f5f1e087417b0,40,47),(0x86f05371c48071985d9,40,51),(0x2aba86371c0200ba011,40,58),(0x19725d604d28913d133,40,60),(0x25e409472eaf8816628,42,43),(0x157b249fc2ca9e40165,42,46),(0x56512c12321a9620919,42,51),(0x198c44b88aee86e97c6,42,52),(0xa3a124ef644bc9adff9,42,60),(0x48e7af28796f098a64ee,43,43),(0x6f8d648875fffe19ae75,44,53),(0x22c602c59f7a37871854,45,45),(0x9076068c01bb3212e07,47,47),(0x2f8c17f6a7ab8f6e4db,49,58),(0x5ab4ef33672f7a872ec0,51,51),(0x2166ee31b3841aa9269f,52,57),(0x68820c755704947401e7,54,59),(0x180b82172397f07a7f1b,55,60),(0xd733c6bc077a5180dbb,58,60)]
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
theorem conclusion : AffineWireTree.Solves t4159 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4159

namespace W113Vega13.C00.N4160
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4160.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2967e84ed0f836,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x11e3dc86fe06104,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x6e962db043db28,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b02053b0537052f052d0419041602120a0f]⟩,⟨2,0x88947723ece01c,0x120101011001,[.raw 2 0x37ddd7d 10 0x12f0203040134020c04]⟩,⟨2,0xfb5982e2c63074,0x120101010001,[.raw 2 0x37dddfd 10 0x12f020134020c020306]⟩,⟨2,0xd4c0f60d606ee0,0x110101010002,[.raw 2 0x35dddff 6 0x12f02013902]⟩,⟨2,0xef92f9bff3d95e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13502013102]⟩,⟨2,0x13e3e61e3e2cea,0x110012001111,[.raw 2 0x35f7f55 15 0x13502030401370133013101300209]⟩,⟨2,0x34332314d9e2ac,0x110210001111,[.raw 2 0x35f7f55 13 0x1380201370133013101300209]⟩,⟨2,0x1199c7ea69db10,0x1110012000111,[.raw 2 0x15f7fd5 10 0x135020c040133020304]⟩,⟨2,0x81351f88c70126,0x1001210101110,[.raw 2 0x1f77757 27 0xf3b053a1939053705330a300a2d052b1e24061804141e17012f02]⟩,⟨2,0x40fde9b0c8a5c6,0x1001010101112,[.raw 2 0x1f77757 6 0x13902012f02]⟩,⟨2,0x9b0d0789144078,0x100101211001,[.raw 2 0x37ddd7d 10 0x1360200040134020c04]⟩,⟨2,0x9a1b3c8f6d7682,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4160.length) := [(0x2f63a94bea0808,1,24),(0x6564a581a7ce52,3,40),(0x828461b2a0b5d40,4,31),(0x335d939aa7f0088c,4,36),(0xb4c60a143b0eab8,4,57),(0x136f5c666fc82daa,4,58),(0x11f79c6defee0e,13,59),(0x23ccf881948bc0,14,26),(0xaac33abbd2be78,15,48),(0x36c7e2451c0690,16,24),(0x5877940785f442,16,48),(0xde9573f1cfbdc0,17,48),(0x145eadbe73d878c,18,35),(0x245c73222ba050,18,48),(0x37b0abbfad93de,18,55),(0x48c5e96597cd56,19,48),(0x1f8de99a1f046a,19,55),(0xad9e8f7381d018,21,55),(0x9cdcd382f8dd4,22,24),(0x6d5f679bc3f6b6,22,53),(0x10c7ef620314334,22,59),(0x1babb957f70720,23,25),(0x373215ea5dec38,23,59),(0x682ced07891a38,24,26),(0x4ee788bdd82c6c8,24,34),(0x6fffd6a7e4a21ac,24,36),(0x24dd9ec39f641dc,24,48),(0x7aa4fc47b536cc2,24,59),(0x15931b16c27eeb8,25,47),(0xd74a5137fa790e,25,51),(0x2c3de846d9794c4,25,59),(0x8992bdea8904a0,26,31),(0x164cdf9c4497b58,26,53),(0x254198d8a9ed590,26,57),(0x6640ef0300c348,26,59),(0xe214e0f53a5eda,29,48),(0x3ff7cc79639d72a,29,59),(0x16f45f9ffb95a28,30,55),(0x13c3392b1267c62,31,46),(0x212568f57f4596,31,52),(0x35e6f517575bf60,31,59),(0x19e350a9cdb0a94,32,36),(0x218e9e86281c186,32,43),(0x3376a6166d890c,32,54),(0x1a0c4ab3ffe23fa,32,58),(0x3502998209bef08,33,36),(0x42eaa0521bbb2d4,33,48),(0x36f73d496a57a98,33,54),(0xdf8e6808c4494a,33,55),(0x3476a146c8d7626,33,59),(0x15a8b3ec8c32e70,35,43),(0x21521a1806cd9c8,35,51),(0x73ded66f7dc8efe,35,54),(0x6ecc1aeec1e2d46,35,57),(0x7dcd65c4a5ff9d,39,45),(0xba8409efbf102,39,48),(0x187f0c1519aa6b,42,45),(0x1928759cd9f8f48,43,45),(0x9a87b9f7d07b80,43,46),(0x5fd8386b2cb63e8,45,55),(0x3bcc7bea225b4dd,45,57),(0x1d226f1df2cad8c,45,58),(0x3aa17071a9e73e9,46,53),(0x61a414c5961beec,46,54),(0x4609212aed331b6,47,47),(0x6c41f1dabcf7bc,47,59),(0x374a28c29fad16d,48,48),(0xcb6830dcd9e90f,48,49),(0x56e9a12b29d8fdc,48,54),(0x2c3567dcca7bca8,49,55),(0x26fbc6011eaed5a,49,58),(0xb05ecb11fecdf1,50,55),(0x204a26fb1c59cc9,51,51),(0x3b59d1b70a08a98,51,54),(0x19b70d2dd1e9c6e,51,55),(0x617adf9640d272a,53,53),(0x2b584279e5ed006,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4160 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4160

namespace W113Vega13.C00.N4161
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4161.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x113e29fa9c5c06976ced3c,0x120101010001,[.raw 2 0x37dddfd 21 0x12f0205380534052d021804160210020d0a030f11]⟩,⟨2,0x27cc2ebb07b5b31b5d390,0x120101011001,[.raw 2 0x37ddd7d 25 0x12f02030405380a370f340a30052d021804160210020d1913]⟩,⟨2,0xc29081a156f8e7838e73e,0x110102001110,[.raw 2 0x35dff57 10 0x12d0201380207020006]⟩,⟨2,0x1263bad92bc50a452bcd8,0x110112001110,[.raw 2 0x35d7f57 10 0x12d0207040138020004]⟩,⟨2,0x7d7a92a37f174694c892,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x65be086366d0fe2b6bb5c,0x110110201110,[.raw 2 0x35d7f57 32 0x28364134052e052c192b01280a221a1f0c1d0c1a021828100187190138020004]⟩,⟨2,0x8a3dfa79d83094627f918,0x1020100111100,[.raw 2 0x1fdf55f 29 0x193805370534142e052d1e24021a021602140210020d14031419012c02]⟩,⟨2,0x257d8839bf71668e9efa4,0x1102110000,[.raw 2 0x3f5f5ff 10 0x133020135020c020306]⟩,⟨2,0x2eb6f9858a9ce1a88ba72,0x1102111000,[.raw 2 0x3f5f57f 10 0x1330203040135020c04]⟩,⟨2,0x2079cb4f36115c77440,0x1001102110000,[.raw 2 0x1f5f5ff 15 0x13701330131013002090135020304]⟩,⟨2,0x2ee665275def44b3bc9ee,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102013502]⟩,⟨2,0x43db1a28d312693ef02d2,0x121001010011,[.raw 2 0x377ddf5 14 0x1340130012f0203080137020304]⟩,⟨2,0x2ebb31c35d4f994d2fe,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020137020304]⟩,⟨2,0x3163a117a27b9ba1081d0,0x1101001020011,[.raw 2 0x177dff5 16 0x1300201380134012e0224020702030c]⟩,⟨2,0x162eb78c5ad8fe995a056,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x130020137012c012b020308]⟩,⟨2,0x3184b8c6d6794cf5d3708,0x10110121100,[.raw 2 0x3dd775f 16 0x1380134012e0224020702030c013002]⟩,⟨2,0x2c2553f4f1ece25438ea,0x100101210001,[.raw 2 0x37dddfd 29 0x138012c012b022402000a05380534052d021804160210020d0a030f11]⟩,⟨2,0x405a2775c050a256128cc,0x1101001210001,[.raw 2 0x177ddfd 14 0x138020b02000601340224020306]⟩,⟨2,0x12781be457d233055da9c,0x10110201110,[.raw 2 0x3dd7f57 14 0x13402240203060138020b020006]⟩,⟨2,0xe9c0b27b2d5405c1f822,0x110102000111,[.raw 2 0x35dffd5 10 0x1320201380207020306]⟩,⟨2,0x4057d128dbf913609cd80,0x1001012111000,[.raw 2 0x1f7757f 10 0x1380207020306013202]⟩,⟨2,0x4afbeb896fbdb5e9dd378,0x110012000111,[.raw 2 0x35f7fd5 6 0x13502013102]⟩,⟨2,0x1ce7e4e7a0174cd30ef58,0x1011010201110,[.raw 2 0x1d77f57 29 0x5380534052d021804160210020d0a030f110138012c012b022402000a]⟩,⟨2,0x42457ab9be69a23ccb6d4,0x121011000011,[.raw 2 0x3775ff5 29 0x12c02193805370534142e052d1e24021a021602140210020d14031419]⟩,⟨2,0xb71ba87507e106f46cdc,0x1021010100110,[.raw 2 0x1f777d7 25 0x5380a370f340a30052d021804160210020d1913012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4161.length) := [(0xd05cc1bb85ca3e55ffd46,3,40),(0x73dc7164f1d12287512a,3,42),(0xa6318389d025646f393ba,13,48),(0x6458a042520121c16e228,14,48),(0x2da45139985344ca38758c,15,36),(0x1166195983708b2fa91058,15,43),(0x1ee1a2d84c0a140decdfe,15,48),(0xf543eb620931a7df3b5f8,16,22),(0x1767a57333215d487b840,16,26),(0x255933b90a3c8e077e0f8,17,43),(0x4ed3d1df8508a319880b8,18,26),(0x729244cce1e21b57994f6,18,56),(0x203be2b780b608f3ef082a,19,43),(0xcba0e0f4a5aea05bf8380,19,48),(0x287ee6ce9d402aa57a25b0,19,56),(0x17ef723bb09766fc08fdf8,20,56),(0x23f5ecfc0b0af96d6ef8,22,22),(0x91decfdc58ed9db13a84c,22,24),(0xa3a44b3956e8633f6324,22,39),(0x716cc21d3c57d21f06be,22,42),(0x3a990a3308e84bd2f0a62,22,55),(0xbaa8d771af085f35ebe8,23,44),(0x1aee4a43572f112b722a3c,23,47),(0x8258c2cf2aba954dd3c22,23,52),(0x59be16dd7b993559748b0,23,56),(0x3ae58b0d42e76dcaccb94,24,32),(0x5fdf8879456a252f6d908,24,35),(0x9f18245172308a4842ec,24,39),(0xbdb540ffe740ad056daa,24,40),(0x18b52d4a41eb17ec719fa,24,54),(0xe3f6d6587966986716726,24,56),(0x665d8b3ce83888fd2c992,25,44),(0x72ea9f73332b8d92fe28,26,40),(0x557cc15ce56bf7cc3c32,26,42),(0x1c5019ba05e221bb39daaa,27,44),(0x16a7f9e379cd1a878872f8,27,52),(0x9d3f38b9747e1928cd764,27,56),(0xfc4a95fe1cfe3d662342,29,44),(0xa074c4aee00d8ce5df316,29,47),(0x1145202c202113de25e632,29,53),(0x25a984669372c0a81eaa4,30,43),(0x788aab9960a675888146e,31,46),(0x7f541ce1b8cdbde606660,31,52),(0x7e5c469f4b2f52c33aeac,32,43),(0x1435e10ee30bbcfeb7325a,33,43),(0x2e364d0f40603792f53798,33,46),(0x15b16637875ac512ed349c,33,48),(0x2e43c1248a2fdc16ceab4,34,40),(0xcb82288b81b5cb6eca6d4,36,38),(0x4a2d449e36c8817a132c2,36,41),(0x1ebed69cf472986ca6394,38,44),(0x1f9484486557b25ed6b48,38,46),(0x5f121404eb1b0ebdb1448,39,45),(0x3745da0c0ddb97ae835da,39,46),(0x13b50d7ab7a5580886fb1,39,52),(0x2bb11d038c1aa44f20fc,39,56),(0x19b5ce67c38e3e7712bad,40,44),(0x128dfe8e015de86a273fb,40,46),(0x4aee75e839ceb0ea6b095,40,56),(0x472795f10d524822d92a,41,43),(0x4fa2f754e9868ec25582,41,47),(0x1180b0902892671ddebf4,42,45),(0x74829881f57aee85a7a3,42,46),(0xc00f5ad43e418798e53f,42,48),(0x74ce5f1feaef800f20ae,42,56),(0x3e20b5c353e3a63a745b4,44,51),(0x15f7839b4469fa44cb476a,51,51)]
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
theorem conclusion : AffineWireTree.Solves t4161 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4161

namespace W113Vega13.C00.N4163
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4163.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x12e44042fdb4eb90,0x120101010001,[.raw 2 0x37dddfd 10 0x12f020134020c020306]⟩,⟨2,0xf7ff862155c97e,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x185e5d118b8900a8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x22cd21b4a49e72c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x7156bae25806d3c,0x120101011001,[.raw 2 0x37ddd7d 10 0x12f0203040134020c04]⟩,⟨2,0x6a0069f13ea5df6,0x110102001110,[.raw 2 0x35dff57 8 0x12d020137020704]⟩,⟨2,0x176180ff8051c4b8,0x110101001210,[.raw 2 0x35ddf77 12 0x12d0201370136012b020708]⟩,⟨2,0xb3dc12fbe02075a,0x1001012110001,[.raw 2 0x1f775fd 8 0x137020704012d02]⟩,⟨2,0x92b884dbcae384,0x1001010110201,[.raw 2 0x1f775fd 12 0x1370136012b020708012d02]⟩,⟨2,0x2fec6c34a1f34e2,0x110110201110,[.raw 2 0x35d7f57 25 0x3734052c372b01280a24141f0a1d0a1920103c036e15013702]⟩,⟨2,0x9651a2aff453c26,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x137023734052c372b01280a24141f0a1d0a1920103c036e15]⟩,⟨2,0x184e505b3bbb500,0x1102111000,[.raw 2 0x3f5f57f 10 0x1330203040135020c04]⟩,⟨2,0x4e040717fc87be,0x2101111000,[.raw 2 0x3fdd57f 10 0x1330203040136020b04]⟩,⟨2,0xb800726057061ac,0x1101001010021,[.raw 2 0x177ddfd 10 0x1300201340224020306]⟩,⟨2,0x3a3a3e0d04553c2,0x1110012000111,[.raw 2 0x15f7fd5 10 0x135020c040133020304]⟩,⟨2,0x11c5d1ee3e6ac44,0x1112010000111,[.raw 2 0x15f7fd5 10 0x136020b040133020304]⟩,⟨2,0xdb7777a3389a8e8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13502013102]⟩,⟨2,0xdafd63d9308a64,0x1101001210001,[.raw 2 0x177ddfd 12 0x137020b0401340224020306]⟩,⟨2,0x72dce28f603d424,0x1021010101110,[.raw 2 0x1f77757 10 0x134020c020306012f02]⟩,⟨2,0x3673d9853ddaafe,0x1021010100110,[.raw 2 0x1f777d7 10 0x134020c04012f020304]⟩,⟨2,0xa498cc87d4030ec,0x10110101120,[.raw 2 0x3dd775f 10 0x1340224020306013002]⟩,⟨2,0x4a82105b7a5a0d0,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201360131012b06]⟩,⟨2,0x131efcfb32bf076e,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4163.length) := [(0x39bee61d76d4aa54,3,14),(0x509a8279208e910,3,38),(0x21fc1caf403c5c7e,3,40),(0x747647b6933865a,3,42),(0x1d23bc27eb6931e6,3,46),(0x4ee614068186ee96,3,54),(0x3856e197b409dc62,4,48),(0x8f4d19ac098e4184,12,54),(0x14d1284b539312e4,13,36),(0x3edc83b2390ce7ea,13,44),(0x2efeee8df1059074,13,47),(0x275aaf1a6e76e58,14,45),(0x44a3f5253b08e2f4,14,54),(0x76981360105c4d3c,15,34),(0x59054e2c3cf2eaf8,15,36),(0x8b219fe9d7585bc,15,48),(0x102864e60f3e3edc,15,54),(0x306a3ef98cc04d38,16,43),(0x25bc9317e4dbea36,16,54),(0x5ba14d51d30199e6,16,55),(0x164b2db0950f85f0,18,52),(0x1e882afc3329bbf6,22,43),(0x24f2a1c712faa068,23,54),(0xdbfb1765877f6b20,24,34),(0x657a4fb16dad518a,24,44),(0xda6c679005bc09a,24,47),(0x12bfae535a4c15e8,24,48),(0x1842d86e4e23ac36,24,54),(0x4ab960ff9854075c,25,34),(0x17399dd0f5574662,25,47),(0x1a337516a86cfae4,25,48),(0x240fc364cfa20636,25,54),(0x1e2c001a762f118,29,35),(0x16035ed6f379800,29,53),(0x48a433457324310e,31,47),(0x3ab1888bfca6a1e2,31,52),(0x1ef40ceedde46a10,32,43),(0x2d4207edd0273370,32,48),(0x252f48cdc32129a0,33,47),(0x1195274d03ec4869c,34,35),(0xe121952733f3ac58,34,53),(0x65b5e9a30696664,35,36),(0x730eeb3fd23d2a3c,35,50),(0x103687b7660b74f0,36,38),(0x6c98694a4d54e68,36,39),(0x5fac02493cfd4d3a,36,52),(0x7ada7367c0fc540,39,45),(0x38870964e0dea09,39,51),(0x50899f75cabe064,39,52),(0x580be6e4044c1c0,39,54),(0x3f2723741e2df02,40,51),(0x90a26f13c9c9ab,42,45),(0x9d29b0d91567972c,43,45),(0x24984774794c076,43,46),(0x7a5a98f2e7f6561,43,48),(0x3aaa8d368ee825f6,43,55),(0xa72e0dc290a76d82,44,52),(0x61e5191c8ffdf2df,44,53),(0x445afcfa24072ab4,45,45),(0x1ef81f1f3abb397b,45,53),(0x4763b691217eda97,47,47),(0x54b76297dda38539,47,48),(0x8cc566a78e76364b,48,48),(0x3b2f7e9a92ecf6b0,48,53),(0x5a95326ad87b50b,48,54),(0x749a902dd3608f6,49,51),(0x51126ebe07f9d0e3,51,51),(0xbdfb3d8731e76238,51,55),(0x7f11001e8bfb6d2,53,54)]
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
theorem conclusion : AffineWireTree.Solves t4163 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4163

namespace W113Vega13.C00.N4167
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4167.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3baade31ec6fbec,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3dd8e637cf2edb6,0x120101010001,[.raw 2 0x37dddfd 12 0x12f02013701360131022308]⟩,⟨2,0x2792e5ff77557fa,0x120101011001,[.raw 2 0x37ddd7d 10 0x12f0203040134020c04]⟩,⟨2,0x1911ba7bcec64c2,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x5e32efb6151012,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x7eb5bd85b3f8ce,0x1201110000,[.raw 2 0x3f7d5ff 10 0x133020137020c020006]⟩,⟨2,0xa90c6fc1a7b7c8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13502013102]⟩,⟨2,0x2195fbbe4ac9cdc,0x110210001110,[.raw 2 0x35f7f57 10 0x137020133020c020006]⟩,⟨2,0x243aead087d022,0x110110001120,[.raw 2 0x35d7f5f 14 0x13702013a01360131022402230a]⟩,⟨2,0x211849e85f0ed4,0x1110012000111,[.raw 2 0x15f7fd5 10 0x135020c040133020304]⟩,⟨2,0x81fe3bc5ac9152,0x1110210000111,[.raw 2 0x15f7fd5 12 0x1360224020b060133020304]⟩,⟨2,0x9e96327cc08480,0x1011011200011,[.raw 2 0x1d75ff5 14 0x1360131012c022402230a012b02]⟩,⟨2,0x236b86404db1d8,0x1101210000,[.raw 2 0x3f5ddff 12 0x1330201370223020c020008]⟩,⟨2,0xe67e0134abce4a,0x1101001010021,[.raw 2 0x177ddfd 10 0x1300201340224020306]⟩,⟨2,0x3d60efdf1de0f8,0x2101111000,[.raw 2 0x3fdd57f 10 0x1330203040136020b04]⟩,⟨2,0x7e9de809652d9c,0x1201111000,[.raw 2 0x3f7d57f 12 0x13302030401360224020b06]⟩,⟨2,0x3781c609708bea,0x1100100110200,[.raw 2 0x17df5ff 14 0x138020c04013601350133040308]⟩,⟨2,0x17fe120de61cd96,0x1100100111200,[.raw 2 0x17df57f 14 0x12b020c04013601350133020308]⟩,⟨2,0x8bed9f5f1e8db6,0x110011001211,[.raw 2 0x35f5f75 12 0x13502030401380136013106]⟩,⟨2,0x5706eef0c390ea,0x1010110101120,[.raw 2 0x1dd775f 12 0x1340224020c020308013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4167.length) := [(0x1d621c615225c5c,3,31),(0x2da879ec3edb1ca,3,38),(0x61ecebd6be3c72,3,39),(0x201dfb4228f995a,3,40),(0x2a26d4b4b51fbf4,3,41),(0x17c085631d4800ac,13,36),(0x5a92534372eb5a,14,54),(0x854b8d2cdeea9c,14,58),(0x35e373e024675d4,15,47),(0x4bbac7d2193b088,15,58),(0x12fdf35d1f164f60,16,36),(0x43653bbd56695f8,16,43),(0xdf3651dafc22a8,16,58),(0x3f2002ede9ed3bc,17,36),(0x15ab75a1b5531a8c,18,35),(0x3b05d9368d1765a,18,45),(0x70fbe481f2692ce,18,51),(0xb10a63398aab36e,18,54),(0xc3f6977da68485c,18,57),(0x36532cd024586b0,20,36),(0xb3138bb019760e0,22,35),(0x4046d93eaf3bda,23,54),(0xa453740f8cebe8,23,55),(0x877c6c77410a2ac,24,34),(0xcdf3a88f2a5504,24,36),(0x1cea079d5706358,24,47),(0x55706ec33dbc928,24,58),(0x579bea1955e0488,25,34),(0xae936d3639dd404,25,44),(0xaf137918e489592,25,47),(0xf5d229ec9139600,26,36),(0x2563b1a28981c20,29,36),(0x37155d8f397179c,31,35),(0x5d154c42c8a2b1a,31,45),(0x5c5c8d8688c5b98,31,52),(0x2395943deb903be,31,55),(0x4b1f642b2ac89d2,31,58),(0x102dec25f86a9580,32,36),(0xec70139251d0b2,32,56),(0x63ceb40ad219cd0,33,36),(0x3cad4da7ba7d2d2,33,58),(0x5e36e3f6d3e374,35,39),(0x368de36ac013b492,35,43),(0x103e4b51a340d4c,35,45),(0x22560402314d85d2,35,50),(0x1321c6708f33cb8,36,38),(0x303c69286d722a,36,39),(0x7ce02b9b553cf,38,58),(0xccc4bb0fb71aa4,39,45),(0x15a5e16d01fea7d,39,51),(0x2723c1b1af7a80e,39,54),(0x86a1dde69eca3d,40,54),(0xb0812da55f8d13,40,55),(0xf5fb94c1d6a017,40,58),(0x89655e52416b0f4,43,55),(0x20092686324459a,44,51),(0x14c74c2ea120b0eb,44,52),(0x18a817ef3c8469c2,44,57),(0x51467381c0cb9ce,45,45),(0xe2ce5dad732c887,45,56),(0x6a5ca07afb19329,46,58),(0x1407565b3884c5a1,47,47),(0x7c46fb38b855505,47,56),(0x6c3de8924bceeda,47,57),(0x41c6f80651fa26e,48,48),(0x1f4b8577aff19665,48,58),(0x6756cda5e0751cc,49,56),(0xa54bae7f4db76e4,51,51),(0xe43f1b393df1e09,51,56),(0x22c9b8d15791cd69,53,54),(0x93290dca03b4bcb,55,55),(0xd758bc9712d6eb6,55,58)]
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
theorem conclusion : AffineWireTree.Solves t4167 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4167

namespace W113Vega13.C00.N4170
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4170.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x4baa64181a44d6e718fecc,0x110012000111,[.raw 2 0x35f7fd5 6 0x13502013102]⟩,⟨2,0x814aa58f12ced7d4d7ce52,0x110011000211,[.raw 2 0x35f5ff5 10 0x1350201360131012b06]⟩,⟨2,0x833fcc95af2026b31690d0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x59486fd76927d70500dd44,0x110100001120,[.raw 2 0x35dff5f 22 0x13c02012a01290128012701261421141a461901af11]⟩,⟨2,0x1e20fce313d00a6bda74c72,0x120100001110,[.raw 2 0x37dff57 27 0x13c02193a32394b36193301c82f03280726642364194616029315]⟩,⟨2,0x101719a9a6328ea0881654c,0x110200001110,[.raw 2 0x35fff57 25 0x13c0201af2f322e0b2a0229022614216e195a186e1703f413]⟩,⟨2,0xd83087ff87a82f59147636,0x2101111000,[.raw 2 0x3fdd57f 10 0x1330203040136020b04]⟩,⟨2,0x8de2a21822f4c72d0a14,0x110210001110,[.raw 2 0x35f7f57 10 0x137020133020c020006]⟩,⟨2,0x121ba2bd3bb62cdfa12c38,0x200100110100,[.raw 2 0x3fdf5df 10 0x13802012c020c020306]⟩,⟨2,0x6d5b7ded0e232819251e16,0x100100210100,[.raw 2 0x37dfddf 29 0x13802053c0f3a0a310a2f0a2d142c0a230a19081602120a0c1e031e19]⟩,⟨2,0x23be9d882de8e75f6c56a,0x1110011000211,[.raw 2 0x15f5ff5 14 0x135020c0401360133012b020308]⟩,⟨2,0x7c0e3913fa1d2811436b42,0x110101020001,[.raw 2 0x35ddffd 25 0x12f022d3c0539012614230c1a12190818020e020d0a032d15]⟩,⟨2,0x7bf019a29a20067daf0a08,0x120101010001,[.raw 2 0x37dddfd 33 0x12f0201963c193a32361934193101270426642332190a1828160a0d640301c81b]⟩,⟨2,0x1ed75026903970ad6c9720,0x120101011001,[.raw 2 0x37ddd7d 10 0x12f0203040134020c04]⟩,⟨2,0x2d54b3eee98e71be98e1cc,0x1100100111200,[.raw 2 0x17df57f 14 0x12b020c04013601350133020308]⟩,⟨2,0x1857c53eb67be2f4324470,0x120101110000,[.raw 2 0x37dd5ff 32 0x7d3c193a1938323301962f01280227022601962332190a0f0196170136020304]⟩,⟨2,0x2d87668e54d03366ee7eac,0x2100111100,[.raw 2 0x3fdf55f 14 0x1360133012b020308012c020c04]⟩,⟨2,0x1c530a1456bfaf160025f8,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1360131012b06012c02]⟩,⟨2,0x13c062a3858d929d403dc4,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201360131012b06]⟩,⟨2,0x13ecb7ebc5366ff8fec0092,0x100200110100,[.raw 2 0x37ff5df 27 0x138020f3c053a0a360a31052f0a2c021f041904170a0c0a030f17]⟩,⟨2,0x900c95cca0ca69a364826,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x133020c020006013702]⟩,⟨2,0x754be9383bd3dd0de65f50,0x1101001020011,[.raw 2 0x177dff5 23 0x130020a3c053a053505340f2f0a230419061814030a13]⟩,⟨2,0x449be6e69a241b21b01e42,0x1101001010021,[.raw 2 0x177ddfd 23 0x130020a3c0a3a0a370a33052e0a23021f061902160f13]⟩,⟨2,0x3f1e39fc35f32d7b08059c,0x1021010000111,[.raw 2 0x1f77fd5 21 0x13602193c0a39053301280a241423042008191911]⟩,⟨2,0x68c905e9fd98626a9f401e,0x1012010000111,[.raw 2 0x1df7fd5 10 0x136020131012c012b06]⟩,⟨2,0x2d54b3eee98e71be98e1cc,0x1101002010011,[.raw 2 0x177fdf5 12 0x13002013a01350133020308]⟩,⟨2,0xb8839cb2bdceb43ca443a,0x1001001210011,[.raw 2 0x1f7ddf5 20 0x136013301300224022302030c013a012c012b06]⟩,⟨2,0x23623dc29701f58c7b62e,0x21010100110,[.raw 2 0x3f777d7 10 0x13402012f020c020306]⟩,⟨2,0xda1224ce9d3f10ca81898,0x1001010121110,[.raw 2 0x1f77757 25 0x2d3c0539012614230c1a12190818020e020d0a032d15012f02]⟩,⟨2,0x16fccf9e597c401dc07e02,0x120010100110,[.raw 2 0x37f77d7 14 0x13b02230401360131012f020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4170.length) := [(0x28d56d46f535f42956176,3,42),(0xe3e93331fd9955a8a81048,13,13),(0x19febf46c52ee9753128d0a,13,48),(0x7a5de2f52d5af81e0f4c64,14,14),(0xbc1ccdeb2fc527ae75fbcc,14,31),(0x1239d6470ec4c1d68f5b2,14,39),(0x46c47b852e03eb18f6c5c,15,16),(0xc61ce5ff5e0d2c05b095f4,15,26),(0x10374753b2b8a8abed7ea06,16,46),(0x414cec10099027316c1fac,17,17),(0x59f3e0627bb349ba2fb0de,19,48),(0x9e929444a48943d4695118,20,56),(0x1ea1ba3450b0f1f097781c,21,21),(0x167cd0fc433f1f9899c3184,21,22),(0xe34443d215694aec897f8,21,31),(0x1f4cab06ffc20f874373dc,22,31),(0x21c81f548fa5b54b04908c,22,40),(0x1282f511e571d75b87be9c,23,38),(0x2b3138765448d277539c10,23,40),(0x1015b1c8e5d8adc7c73c65e,23,51),(0xc77c35171c972b44e0a99e,23,52),(0x6a862a4bc99bf770bbdd78,24,25),(0x2524a3f1e26e022153308,24,38),(0x9d787ea0f56f1bf94e68,24,39),(0x3648cfdc12364bfe1388bc,24,40),(0x211da31e86ca96b022f11e,24,42),(0x5065308933fe4dfcc24a84,25,27),(0x20a75cef42cef135b40ea0,25,29),(0x96214d07d37bc34662fb6,25,38),(0x41ae38bd25167f2942af30,25,42),(0x75a6d2556f9973f442920c,26,56),(0x74a507c337383c28dd460,27,35),(0xedb636f75ef8d574e2f7e2,27,53),(0x620cb4026e931353010b70,28,32),(0x102a005770e453db283718e,28,47),(0x16844bfaf187f7afa961070,31,32),(0x22ca1674292efbc3aabdd0,31,40),(0xa1da6e9b8b79f2f8c9062c,31,53),(0x7fee9fb7903f2bc5ca4e,33,40),(0x1a628c3ac011abc85f4978,33,56),(0xe033ea3083759eea5ab976,35,41),(0x1dd629a0ab831f4871f8aa,35,42),(0x8ffcbd6cf3c854699ecdf8,36,38),(0x136d04a0d49e971ae70091,38,51),(0x6f82b59844c85e04db9b8d,38,60),(0x4f95a06330508751b9bf3f,39,51),(0x7355e00807532838fbc7bb,39,54),(0x38e48ad94c50863ece8d61,39,56),(0x1bde94bbe61cc74e77e1b6,39,60),(0x22307e332cb0186accd112,40,46),(0x29796b9963ced1f947f7d4,40,51),(0x300a094980b2a9e4aacc94,40,54),(0x65dd2329523149f12fc878,40,57),(0xad1c761f473c3e70483d2,40,58),(0x9b15b277b56a6a0306712,40,60),(0x8c6ce7fb29ae60e9a52fd1,41,47),(0xd928db068effa9f36ca1f,41,48),(0x24b8c38d33e487d211f6c0,42,53),(0x3cdc5beb81c485f01bbb9d,42,54),(0x5c3dc49b64a5dd26370a8e,42,57),(0x1f6245dd748034d8eb3c72,42,58),(0x78b4ab266e30599a94102e,42,60)]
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
theorem conclusion : AffineWireTree.Solves t4170 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4170

namespace W113Vega13.C00.N4171
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4171
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4171.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0xe961cdcbff2c4ee7618fc,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x56793f94abfc17af1acfc4,0x120101010001,[.raw 2 0x37dddfd 12 0x12f02013701360131022308]⟩,⟨2,0x18aaa05f6941e6777f315c,0x110102001110,[.raw 2 0x35dff57 6 0x12d02013c02]⟩,⟨2,0x2ef1048f8842d24d139852,0x110101001210,[.raw 2 0x35ddf77 10 0x12d02013c0136012b06]⟩,⟨2,0x177fb05cf33fd9037903ac,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x779f52fc8cedc3b0c3858,0x110100201110,[.raw 2 0x35dff57 8 0x12d022204013c02]⟩,⟨2,0xd3f076392a2ac2d08f5fa,0x1001012110001,[.raw 2 0x1f775fd 6 0x13c02012d02]⟩,⟨2,0x64f8263666d188128e25c,0x100100210100,[.raw 2 0x37dfddf 27 0x13802053a0a31052f052d0f2c0a240a23041906160a0c14031417]⟩,⟨2,0x16736689b2c7372f5b34a2,0x110210001110,[.raw 2 0x35f7f57 10 0x137020133020c020006]⟩,⟨2,0x724189f601a8d1058ac2c,0x110120000110,[.raw 2 0x35dffd7 8 0x13b02013c020304]⟩,⟨2,0xd49874650e0014d8689d6,0x2101111000,[.raw 2 0x3fdd57f 10 0x1330203040136020b04]⟩,⟨2,0xbfdba7f94dc45c011cfc4,0x1102111000,[.raw 2 0x3f5f57f 10 0x1330203040135020c04]⟩,⟨2,0x8737dc87515aed9af750e,0x10112101100,[.raw 2 0x3dd775f 12 0x13a01350133020308013002]⟩,⟨2,0x105e7ff42543bb09149648,0x210110101100,[.raw 2 0x3dd775f 10 0x13a012c012b06013002]⟩,⟨2,0xcc9214d8dfb666de81cd6,0x2010110101100,[.raw 2 0x3dd775f 6 0x13a02013002]⟩,⟨2,0x98904a4a37f774d744e98,0x2101001010011,[.raw 2 0x377ddf5 6 0x13002013a02]⟩,⟨2,0x18b81711e340777906e13e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13502013102]⟩,⟨2,0x1de1562fcbd34f81f9c64,0x1102001010011,[.raw 2 0x17fddf5 16 0x13002013a01360133012c012b02030c]⟩,⟨2,0x7c0dea43c02a986c288d0,0x1101001010021,[.raw 2 0x177ddfd 10 0x1300201340224020306]⟩,⟨2,0xb32131e96fc41ad0252d4,0x1112010000111,[.raw 2 0x15f7fd5 10 0x136020b040133020304]⟩,⟨2,0x84106a4f43205d061bda6,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1360131012b06013502]⟩,⟨2,0x546d063f9454e9a300ba4,0x102101110000,[.raw 2 0x37dd5ff 35 0x1fa3803a93301af3001fa2c01fa2b07280a2703261e1d1e191e1205ee170136020304]⟩,⟨2,0x1645c97d42cf07cc4a584,0x1001010110201,[.raw 2 0x1f775fd 10 0x13c0136012b06012d02]⟩,⟨2,0x1a7d36aaf787127e03ac2c,0x1100100111200,[.raw 2 0x17df57f 14 0x12b020c04013601350133020308]⟩,⟨2,0x1366fdb1c044aaeecf3f06,0x101201010011,[.raw 2 0x377ddf5 12 0x13701330130020008013a02]⟩,⟨2,0x210bc086f24afa93bfa8ce,0x100200110100,[.raw 2 0x37ff5df 14 0x1380201360131012c022402030a]⟩,⟨2,0x12fba314e03229f7a59e74,0x1001021111001,[.raw 2 0x1f7d57d 8 0x13c020304013b02]⟩,⟨2,0x2a2cda1b97bb71622c3c,0x1012010000111,[.raw 2 0x1df7fd5 10 0x136020131012c012b06]⟩,⟨2,0x6236a45c208acb9e69f54,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201360131012b06]⟩,⟨2,0x81d32c4d7406a75121488,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x19cecdb2c71237c9367c76,0x1021010100110,[.raw 2 0x1f777d7 10 0x134020c04012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4171.length) := [(0x55a5eb998bfcdc818612e,3,39),(0x3646f08a4f1f000b65a5a2,3,40),(0x4305ed12de3f13813bc1a8,13,44),(0x36eb9be6098d98e68c7f66,13,46),(0x62f2d031687d89c56ade8e,13,47),(0x68888d32288a77180a09f4,14,54),(0x59b95693f81f58bb34a96c,14,55),(0xdd5ffe2c6136d98e6230,15,46),(0x6e1c96dfc8ce2d3869d2a2,16,43),(0x32d7e3b7f6eeaf5108e95e,17,48),(0x4cab31767242f807700144,18,52),(0xfcbc19d6035e8019ef72ee,18,57),(0x2cf682bcc4ee95d7bcb258,19,48),(0x81e11389e95c2190ba7b18,20,35),(0x31c623e7b8bc600a33850,21,36),(0x1111c62a803eb1a084e07c,22,26),(0x1ef199ec1535dbe5a8e2e0,23,47),(0x186b7901e6061b0078a9fa,23,58),(0x1920d93444cd23bd0f7931c,24,34),(0x3ca8960ea22e7d8a75140,24,40),(0xe0e60a3169aa4af1ccb30,25,25),(0x453b4484c8257cbc7114e,25,40),(0x17a5a566426855e61a68c,25,42),(0x41d18e10205a58cd9aa9a0,25,47),(0x1922ab3d74b0eeee6cfecc,26,34),(0x261c5341fd2ac53a7066ac,26,35),(0x3a552bbc8b9029060cab8a,26,44),(0x131a90ad577f9e203790,28,43),(0x66632d95006e625b71292,29,43),(0x38a7f74dcbe9d5591eaeb0,29,56),(0x3331281bfe6ae6a8a3444,31,35),(0x5e1b7a500248ad322ba624,31,45),(0x748a0bee15cd03883c1a56,31,52),(0xb14333af83e27a6e346da,31,53),(0x5fd9d19a1ac8fc79b564a,31,54),(0x14419ffa86b57e47b1de3c,31,57),(0x35bd1d34596d704b25dd68,32,55),(0x98cbd8528b62f0af4a82f6,33,47),(0x4b2f86e3809bbcb0437010,33,56),(0x23ef00aa8c07588fd972e2,35,42),(0x2b74319a685293603ede78,36,38),(0xcf7e17c7bcd7941da105,38,54),(0x2cedb43dc0307e6ee5f07,38,55),(0x2349a8ddaef16fad0678d,38,59),(0x1574d5dd31c16ef976e358,39,45),(0x181516546a383fa7d0401c,39,51),(0x24070ab55bb507f6672fcf,39,54),(0x8189e805ef7faaa386801,40,47),(0x972a580e761dc6ddc771d,40,51),(0x391ac2e9a058e5d4721db,40,52),(0x73fe2037456141055c348,40,54),(0x5fedee49c81c1f3fc65f5,40,55),(0x3a39b04ce164997c6be1c,42,51),(0xb928c5bf8c08d1f2954ce,42,54),(0x20451087d44170da67e5db,44,57),(0x1f18c05ed335cdd88364ee,46,46),(0x18fe0dcf5473cfc6f0ca2e,46,55),(0x112e81b6c20714863256802,48,48),(0xd9735ca6f796faf44ad4df,51,51),(0x16781c29c63d3f05674c2b0,53,55),(0x7e8101236e68906c35bf90,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4171 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4171

namespace W113Vega13.C00.N4172
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4172.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x1d0691e46cb0c52e9228ac,0x120101010001,[.raw 2 0x37dddfd 10 0x12f020134020c020306]⟩,⟨2,0xe53e53bf2f76a7d5f89d4,0x100100111200,[.raw 2 0x37df57f 23 0x12b02053b053a05390f360533052d021f0419040e1413]⟩,⟨2,0x1616fcf34485d4a4bf3afc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x83662ea12e6bf0d75c68,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x8baad537dcc8a403144d4,0x210110101100,[.raw 2 0x3dd775f 10 0x13a012c012b06013002]⟩,⟨2,0xaa433b48bbef1d49da0d4,0x101201010011,[.raw 2 0x377ddf5 12 0x13701330130020008013a02]⟩,⟨2,0x441af89f57027badd805c,0x100100210100,[.raw 2 0x37dfddf 25 0x138020a3b053a052f052d0a2c04190216021402100a030f15]⟩,⟨2,0x2488bc49e3df0363425dd8,0x110101001210,[.raw 2 0x35ddf77 12 0x12d02013b01380136020708]⟩,⟨2,0x4e661c452188672bb5604,0x2010110101100,[.raw 2 0x3dd775f 6 0x13a02013002]⟩,⟨2,0x9076a30eb3ea7ff23ab78,0x2101001010011,[.raw 2 0x377ddf5 6 0x13002013a02]⟩,⟨2,0xf36eef727a0e560f1bc94,0x100200110100,[.raw 2 0x37ff5df 14 0x1380201360131012c022402030a]⟩,⟨2,0x616b76b99fe348daa9fcc,0x1101001010021,[.raw 2 0x177ddfd 10 0x1300201340224020306]⟩,⟨2,0x2329d24db6d1218fe4394,0x12110101100,[.raw 2 0x3dd775f 16 0x13a01360133012c012b02030c013002]⟩,⟨2,0x37a8fce626af06c1c69a0,0x1100101210001,[.raw 2 0x17dddfd 16 0x13b0138012c0224020c0a0134020304]⟩,⟨2,0xab3f83ff29c220dae95ac,0x2101111000,[.raw 2 0x3fdd57f 10 0x1330203040136020b04]⟩,⟨2,0x960b060765ece59f16ba8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13502013102]⟩,⟨2,0x1feba7d07c10b4f1148f0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1360131012b06012c02]⟩,⟨2,0x19ce47599d918271b1bd4,0x1110012000111,[.raw 2 0x15f7fd5 10 0x135020c040133020304]⟩,⟨2,0x2a2f9e09ed0ccb01dfd9c,0x1112010000111,[.raw 2 0x15f7fd5 10 0x136020b040133020304]⟩,⟨2,0xee0040cce85d3a2ed294,0x102101110000,[.raw 2 0x37dd5ff 28 0x323855332330322c322b02280227061d061906110196150136020304]⟩,⟨2,0xeceb8a81c920f308b924,0x110210001110,[.raw 2 0x35f7f57 30 0x13702693b053841364133322f022a782402191218121306120a0c01aa19]⟩,⟨2,0x16854b89eab3a673904778,0x110110001120,[.raw 2 0x35d7f5f 19 0x13702013b013601330130022402230201020f]⟩,⟨2,0x6d5174ee7203ddce6d48,0x1100100111200,[.raw 2 0x17df57f 14 0x12b020c04013601350133020308]⟩,⟨2,0x8eaa80d36c98c90dcf790,0x1001001211001,[.raw 2 0x1f7dd7d 19 0x13b021e381e34052c01290a240a1f0c103c0f]⟩,⟨2,0x322adb0d6823a05943cac,0x1101001210001,[.raw 2 0x177ddfd 16 0x13b0138012c020c0801340224020306]⟩,⟨2,0xff2ae5cc0209862431a8,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xc537bb2e922262c9ec344,0x1021010100110,[.raw 2 0x1f777d7 10 0x134020c04012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4172.length) := [(0x14131dac54d51789a75a14,3,40),(0x23c476193395889dd7d26c,13,44),(0xd40370922735ecdf1f550,13,47),(0x2c18f0579e861caea0aec,13,48),(0x2034b3a29014a350296268,14,48),(0x18f16ebc562894c78506dc,14,54),(0x30203d9f9179c10b1b8ed8,14,55),(0x1269959252f34e42feb238,16,56),(0x1d4b45adb9ff868e640c4c,16,58),(0x1a79134aa1c8744b18bb98,17,48),(0x450710772f40396e5883d4,18,57),(0x2cad76cd642be160663a74,19,56),(0x86e12064938bfe95f855c,20,59),(0x24da2726efb6fc0ce6eb0,22,22),(0x19bed59b89b5f400fcf868,22,24),(0xc7f001ce4087ccf7ae6d8,22,26),(0xc55b5d3a37a30eed6cc20,23,47),(0x4fd03ef5092f67130bac0,23,52),(0x71e846b81238c63e2137b8,24,34),(0x15d740e79e0aaa12e7e10,24,40),(0xa9e331be41148a44e4f38,24,47),(0x2e57002e50c50010b8d08,25,25),(0x3c27a63a45da4c80282ba8,25,44),(0x435089f5a1ecfc6b7bb966,25,47),(0xa5c171f2af089b0a2214,25,53),(0x31b7d655e0717f9fa49cb0,26,35),(0x12a4ae948c1a8f2bbe520,26,40),(0x112b63750fb3d2591c9d24,26,44),(0x269e3b2f03f082094da22,26,46),(0x15a62937aee89a3cfb171c,26,56),(0x8bf18d2bed224f65d37ac,27,54),(0x1623a19664c6bea584005c,29,47),(0x1968a36bebd2286a99e80,29,53),(0x4e13af19f0cdaaa49415f0,31,45),(0xd8320958527741f29ee20,31,52),(0x183572970f8c43a74d1330,32,55),(0x1d243a1dbfdf513cf31bd0,33,44),(0x316ebbc8349a7f80977e60,33,47),(0x32899a0c33c19d70231760,33,56),(0x10530f1aea13cbe5c6fe1c,35,42),(0x1838a3aebb1b9daad31718,36,38),(0x1a03ad702ea5d89a0ad10,36,39),(0x1be842746bbc867fda6b8,38,47),(0x2128bf0391698eed3159e,38,51),(0x67be028b32660b3d9ed04,38,55),(0x8b757646e4dbcd5a654e2,39,45),(0xca0bea55a21803c48a3d6,39,51),(0xe6e276a86baa8209ec37f,39,54),(0x26d987adc387265743d05,39,56),(0x2aae46e33f406f43e603e,39,59),(0x385cff3ed3f1e5d627a9e,40,46),(0x46ef500b5edece41ad15a,40,51),(0x52260da9fb51847f595fa,40,54),(0x29f2746b6964d51dfa684,40,55),(0x51ad759590cd1c746a48e,40,57),(0xd23db9f8446c77a2d0f4,41,47),(0x3ada4926ed2263e87b760,41,59),(0x3c6f14408d9990f2a56de,42,45),(0x11aa8d3f74c07b62d798c,42,51),(0x8aacec4b1185e257365a4,42,54),(0x44679a1b1d2942429e2e6,42,59),(0x5cfb9bd55db3fb3c18e0bc,44,57),(0x22abf2fda94aabe83946e8,46,46),(0x9cd1275bb5f5e6aa406fcc,48,48),(0x62d1955bd9cb68b5d3873e,51,51)]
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
theorem conclusion : AffineWireTree.Solves t4172 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4172

namespace W113Vega13.C00.N4173
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4173
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4173.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x4c62bbf3901780a39801dc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x678081891ad1289437d48,0x100100210100,[.raw 2 0x37dfddf 25 0x1380205390f360533192d01280a241423081904161e031915]⟩,⟨2,0x17f2532abbbd7befe38eda,0x120101010001,[.raw 2 0x37dddfd 10 0x12f020134020c020306]⟩,⟨2,0x1a41713b0d501f48c08d58,0x110101010002,[.raw 2 0x35dddff 10 0x12f0201390203020206]⟩,⟨2,0x3057589b3496d7a4e6f86c,0x110201001110,[.raw 2 0x35fdf57 22 0x12d025a39412f322e012a02290a192e180a17018c11]⟩,⟨2,0x176a4942154fffe04fa748,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020139020404]⟩,⟨2,0x216ae22004b074641cedd4,0x1001010110021,[.raw 2 0x1f775fd 8 0x139020404012d02]⟩,⟨2,0x807917b89e863a7aa77a8,0x110201000011,[.raw 2 0x35fdff5 26 0x139012f012d06012a01290128012701261421141a461801af11]⟩,⟨2,0x1776a27c4e585ebb7a1e68,0x100200110100,[.raw 2 0x37ff5df 14 0x1380201360131012c022402030a]⟩,⟨2,0xc55362d3c02488169be74,0x110100210100,[.raw 2 0x35dfddf 12 0x138020a0401390206020306]⟩,⟨2,0x98861e50e2f34d3ab4e2e,0x2100111100,[.raw 2 0x3fdf55f 14 0x1360133012b020308012c020c04]⟩,⟨2,0x7bf6e0a177d493b34ebd2,0x1201110000,[.raw 2 0x3f7d5ff 23 0x1330205390537053605300a2e041f02170410140c1413]⟩,⟨2,0x4c2827fd31a21ce951838,0x1100111200,[.raw 2 0x3f5f57f 14 0x1360133012b0203080135020c04]⟩,⟨2,0x176bca898f8bf186e7685e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13502013102]⟩,⟨2,0x1e13097cc8f9e7e3eb6,0x1110012000111,[.raw 2 0x15f7fd5 10 0x135020c040133020304]⟩,⟨2,0x4df70d8ea6186ca6ce92a,0x1112010000111,[.raw 2 0x15f7fd5 32 0x32394b3864377d366430322e03280127012632231416280e01e1190133020304]⟩,⟨2,0xf96540d3d9e63e5507464,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201360131012b06]⟩,⟨2,0x92c10795659ee61cfa67a,0x110110001120,[.raw 2 0x35d7f5f 16 0x137020136013301300224022302030c]⟩,⟨2,0x1f7a67ce0f7bc499aae7be,0x1001210101110,[.raw 2 0x1f77757 21 0x3739372d01270a1f0a1a20180a140a136911012f02]⟩,⟨2,0xd9cd3049b998506931cb8,0x1112011000011,[.raw 2 0x15f5ff5 14 0x12c020c0401360133012b020308]⟩,⟨2,0x15270b655ffeb250349046,0x1101001010021,[.raw 2 0x177ddfd 10 0x1300201340224020306]⟩,⟨2,0x2832969d3e5c41bafcaec,0x1012010000111,[.raw 2 0x1df7fd5 10 0x136020131012c012b06]⟩,⟨2,0x548e58923fa9d5bfdb71c,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13902012a012901280127012614214620141a01af11]⟩,⟨2,0xa2b7d4e3a82bea5e3ad1a,0x1001011200011,[.raw 2 0x1f75ff5 10 0x139020604012b020a04]⟩,⟨2,0x27e79261c4a790db01a32,0x1001011201011,[.raw 2 0x1f75f75 12 0x13902060203060138020a04]⟩,⟨2,0x304c72017f1cc95b4519a,0x1011200011,[.raw 2 0x3f75ff5 16 0x13901350133020308012b020c020a06]⟩,⟨2,0x27f0e7d7ead90c118e42c,0x10110101120,[.raw 2 0x3dd775f 10 0x1340224020306013002]⟩,⟨2,0x7d37bbd3cd606d181e404,0x11010200011,[.raw 2 0x3d77ff5 16 0x1390134012f020308012b020c020606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4173.length) := [(0x1c68ccfe69b56549a3d18,3,38),(0x31750fa3b52a75a1c50c10,3,40),(0x8f0b802b80f8a1199054a,4,39),(0x8cd53279bfd1cfc99dd8,4,40),(0x22e79b4357a309a28abf44,13,13),(0x358f0459147167ede8632a,13,48),(0x517c68f8d4b7c08d68254,14,54),(0x7589fb42b23bc131e82f10,14,55),(0x2d4936f069989ffb114a0,15,16),(0x38cc6ebabe891135ae454,15,22),(0x85547bd858c7e5ffc7cc0,15,24),(0x3053fdf437705e73f6eda8,15,43),(0x1448d33ed958c38d20ea44,16,24),(0x12696af1b105f5da478d30,16,26),(0x19b85a3c5a06fc48c184ec,17,24),(0x193c444ea717c5990f31fa,17,56),(0x4ddf41bf244c1773573748,21,57),(0x9d841fef2410638e87634,22,22),(0x2531209046a7fc06ae7548,22,24),(0x64b2ae915397371dff59b0,22,53),(0x655cf2d90b0e3b59e965c,24,39),(0x7df17b9289e275d9b870c,24,40),(0xca59735b1414829346254,25,29),(0x33d1b3004cb8d43a64fb4,25,39),(0x3033a49a5883342c3b702,25,40),(0x55e208e6feab3ada8af994,25,51),(0x53e725ce1b87fce06e1130,25,57),(0xa6c4ea209911790dfc239c,26,57),(0x27740ca709aaf3c393b2d6,29,48),(0x27653914cd25ed050df36c,30,52),(0xdd9271b8eaf4b74976428,31,46),(0x5282a22b8a0696b5ded6c0,31,47),(0xed3923c8506be85bf6a,31,52),(0x2d87b3f4672eea78013abe,31,54),(0x2b766f169cbec5b5fbd364,31,55),(0x11439e39c1528f6875f82,32,39),(0xcb709c089d8eb76010612,32,40),(0x777331015417b18a9fe2d6,32,56),(0x1037fb9aa12f297549569a,33,48),(0x8cd15ce073856d04aa20c,35,42),(0x18ede353a8b461ef45bdc,36,39),(0x1635bff35555f959f751,38,43),(0x651078c5d27cd475fb81d,38,46),(0x3e754810ca5d7185b0899,38,49),(0x3eda918e1a86e1acd37c6,38,51),(0x19f17ee1e80dbd74c14dd,38,55),(0x2c09d33232567a5371330b,38,57),(0x23ef973d677b52c41817a8,39,45),(0xc2d3e50fae2b4546503e8,39,47),(0xe3e394cb44f19f84071cf,39,54),(0x2900b84e319b3e5837a12,40,45),(0x115e71728d1c5f8368aabc,40,47),(0x273f1bee8caf88ab48ba8,40,51),(0x122ebf01fc0618125b708d,40,54),(0x298645abc48fa086a5313,40,55),(0x7e8c801d3d3e6583658e4,41,47),(0x655bffbf90476fd52c27,41,51),(0x593865017ec799859cdb2,42,45),(0x1364b01bac430e20818e2,42,47),(0x31d47addc22a7edb77ba,42,53),(0x828250bc1f70c6115f9be,42,54),(0x2423ef943f59ee9c3cd53,42,55),(0x55792e5d624cfb6665c906,48,48),(0x8abf242574a21eb9748178,51,51)]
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
theorem conclusion : AffineWireTree.Solves t4173 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4173

namespace W113Vega13.C00.N4176
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4176.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1f5ebaa89c77567bc,0x120101011001,[.raw 2 0x37ddd7d 12 0x138012f012b060134020c04]⟩,⟨2,0x3ed3bc302ef789a36,0x120101010001,[.raw 2 0x37dddfd 12 0x12f0201380134012b020c08]⟩,⟨2,0x1ccf9011319ecbd52,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x129976f8454ef47a,0x102100110100,[.raw 2 0x37df5df 17 0x33602330130012c052b0125030d013802]⟩,⟨2,0x29b5681865e5ef462,0x1100100111200,[.raw 2 0x17df57f 16 0x12b020c040138013601350133012b0a]⟩,⟨2,0x2b35d1ce50cb79b8,0x1201110000,[.raw 2 0x3f7d5ff 10 0x133020137020c020006]⟩,⟨2,0x252fa37e5d37e7f2,0x1201111000,[.raw 2 0x3f7d57f 14 0x1380133012b0601360224020b06]⟩,⟨2,0x9475ef8f506bb6b6,0x1102111000,[.raw 2 0x3f5f57f 12 0x1380133012b060135020c04]⟩,⟨2,0x9b516792f3acd72a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13502013102]⟩,⟨2,0x2129d028d5d009fc,0x110210000111,[.raw 2 0x35f7fd5 12 0x136012c012b022408013102]⟩,⟨2,0x1bf2dc9178384d4de,0x110210001110,[.raw 2 0x35f7f57 10 0x137020133020c020006]⟩,⟨2,0x86babd57c36509c0,0x110012001111,[.raw 2 0x35f7f55 12 0x1380135012b060133020c04]⟩,⟨2,0x8b41cca9a649e38c,0x1110210000111,[.raw 2 0x15f7fd5 14 0x1360224020b0601380133012b06]⟩,⟨2,0x5c7c2ab68cdf8b34,0x110110001120,[.raw 2 0x35d7f5f 18 0x137020138013601330130012b022402230e]⟩,⟨2,0xae38b064e00308cc,0x1101001010021,[.raw 2 0x177ddfd 12 0x1300201380134012b022408]⟩,⟨2,0x5652787bff917f28,0x1021010100110,[.raw 2 0x1f777d7 12 0x134020c040138012f012b06]⟩,⟨2,0x2fb8ce040894f486,0x1021010101110,[.raw 2 0x1f77757 12 0x1380134012b020c08012f02]⟩,⟨2,0xb92ac84691ab59fe,0x11011000211,[.raw 2 0x3d75ff5 16 0x138013601350133012b0a012b020c04]⟩,⟨2,0x11e71d9b047c1320,0x10110101120,[.raw 2 0x3dd775f 12 0x1380134012b022408013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4176.length) := [(0x2a1cd7eed75e4ce4c,3,40),(0x15561c733f79cc0a8,3,41),(0x27f1ca69b65e71171a,4,44),(0xdada0a8a0e2606e40,13,36),(0xd1e331829227cc948,13,43),(0x4484eb41db31f13b2,13,48),(0x23442a1e650a1d442,13,56),(0xe2e1d6d56e3075c82,14,56),(0x31d956b9b69a18fb2,16,56),(0x4d0887043123e2524,18,35),(0x106e31bf1af08eafd8,18,43),(0x50d5b96194ae23f30,18,45),(0x6d042c0ce71ed776c,18,46),(0x95f0a41386ac98ef6,18,51),(0x698094043f0822d8e,18,52),(0xbad72fcd44bafe78e,18,54),(0x905459b2f41259cde,18,56),(0x92d0439564f9e2384,18,58),(0x3fdda87f540a1c220,19,43),(0x165f0dbc7078b49ec,20,36),(0x4353da28423562c8,22,56),(0x5820523649bd325a2,23,48),(0x559ddc9a3ae627de,23,55),(0x56d7eb747ee8de08,23,56),(0x7ef1224b2880ab690,24,36),(0x4f528647afc43182e,24,47),(0xb21f06d263b5c0da,24,48),(0x156edfddbeb354eda,24,58),(0x8d0b01921b8cd2b44,25,36),(0x7dfd786eadbd0bcfc,25,47),(0x119ab62a93f251186,26,58),(0x1e31373ba31223f24,27,58),(0x296966b41ca807ae0,29,36),(0xcc684df776a5ccb50,31,35),(0x267ea354723b0bd2,31,46),(0x32d6ce586adc02022,31,52),(0x744c79648eb7ccc4c,31,55),(0x43964fe10273d0db0,31,58),(0x5e833dfbd2dad1ccc,32,36),(0x8f43e58a90d67c538,33,36),(0x60f3464407fd2fce0,33,43),(0x1815361d8ddd64ca8,35,42),(0x18a4ded0f0d81b814,36,38),(0x67a7946a45215ea6,36,41),(0x2033dd97247f4360e,36,49),(0xbdb3823e270c787a,38,43),(0x162e86e75c60ae0c7,39,51),(0xb75c59d8de104db5,39,54),(0x4c460639440dd6f,39,56),(0x74422ad9e2f55d82,39,57),(0x4c59c4cf3128e9cd,40,46),(0x6881e58ae7c65178,40,48),(0x96f6d4f7e928fb90,40,51),(0x1de4ca6da8e6031c,40,54),(0xabfe3c314c233e66,40,56),(0x837f003ac79e53c,42,51),(0xcd605826bfce9d3d,42,54),(0x56eee3467d6462d99,44,46),(0x15de3b1a8455bc76d1,44,51),(0x10dd5a10649a1c6c25,44,54),(0xf5341102e30e94b9,44,55),(0xc75f893c677202771,44,58),(0x1500982ffab1dc49f,46,48),(0x9ca4a888a907410e6,46,58),(0x17ca6891297634f901,47,47),(0x1177cba34ecb65d53f,47,48),(0x116cf298c4fb379906,48,48),(0x77d20ed7ff7594994,48,55),(0x44ce53be087fc7ee1,48,58),(0x122426b872207e8d1,51,51),(0x1091c5b1fd5bde2d54,54,58),(0x1097b712ed3b3e0bdf,55,55),(0x84a173b5525fc9be8,57,57)]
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
theorem conclusion : AffineWireTree.Solves t4176 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4176

namespace W113Vega13.C00.N4177
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4177.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x50f0194c675eca41c5cc,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x44c3a8aa5c286eb3aa64,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x77b16b443bb7940d3356,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x10ec06e44dbb91f4430b6,0x110201000110,[.raw 2 0x35fdfd7 8 0x13902013a020704]⟩,⟨2,0xc39170fa2f872a320626,0x120101010001,[.raw 2 0x37dddfd 12 0x12f0201380134012b020c08]⟩,⟨2,0x437b5bd298b562ea4fa0,0x120101011001,[.raw 2 0x37ddd7d 12 0x138012f012b060134020c04]⟩,⟨2,0x98377a41d381c97a08e,0x1011011200011,[.raw 2 0x1d75ff5 32 0x2ac38323601af3301af2f072a032902de23461932161e15461004a617012b02]⟩,⟨2,0x542a93150054ff8052e6,0x1101001010021,[.raw 2 0x177ddfd 12 0x1300201380134012b022408]⟩,⟨2,0x3c38e09d1c197e41d834,0x2101111000,[.raw 2 0x3fdd57f 12 0x1380133012b060136020b04]⟩,⟨2,0xfb4accb77909554c038,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1330201380135012b020c08]⟩,⟨2,0x1218786839a968f08dd6,0x102101111000,[.raw 2 0x37dd57f 10 0x131012c012b06013602]⟩,⟨2,0x4a98546333d198ddd23c,0x110011000211,[.raw 2 0x35f5ff5 10 0x1350201360131012b06]⟩,⟨2,0x2323f7b8f4141e1fd12,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201360131012b06]⟩,⟨2,0x676e3d72942be9cb288,0x1112010000111,[.raw 2 0x15f7fd5 12 0x136020b0401380133012b06]⟩,⟨2,0x3693e689e5409d5f5af2,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1360131012b06013502]⟩,⟨2,0x4b340fb77264a2ccd95a,0x110210001110,[.raw 2 0x35f7f57 10 0x137020133020c020006]⟩,⟨2,0x18bd38ad0058f4e6308,0x110110001120,[.raw 2 0x35d7f5f 18 0x137020138013601330130012b022402230e]⟩,⟨2,0x21287cbab76de785e9aa,0x1001210111001,[.raw 2 0x1f7757d 8 0x13a020704013902]⟩,⟨2,0x3239c4418a094c4a39fc,0x1021011001011,[.raw 2 0x1f75f75 12 0x138020134012f012b020c08]⟩,⟨2,0x517cf51b113a5b2b758,0x1021010100110,[.raw 2 0x1f777d7 12 0x134020c040138012f012b06]⟩,⟨2,0x4d62543e0696ffaaa6b0,0x10110101120,[.raw 2 0x3dd775f 12 0x1380134012b022408013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4177.length) := [(0x314a97d98cd915510532,13,44),(0x184281a9fea9f4ceaef00,13,48),(0x1be77aa04224592a9f1c,13,53),(0x14acb85c078d746d8dbc,14,54),(0x4cea70ebf27c0eb9e04a,14,55),(0x82c80547cf5f2549a778,15,43),(0xc6a9c7373164c7130bc4,16,36),(0x239606f8c4fc515986f72,16,45),(0x3b4de78c3bf345f957ba,18,54),(0x2d433a2a1a5a77680b26,19,43),(0x152ceff647c47288de7cc,20,36),(0x8fdba905ada31e3db1f0,21,55),(0x12bee79800084dcde2774,22,35),(0x4076bb610afdb3e7939a,23,47),(0x34dc480e469b7a0fe0038,24,34),(0x142e18689337296dd8d6,24,40),(0x1c86c2def60ac4f526854,24,44),(0x292a59db33fef7ed694ec,24,58),(0xe7589ff417c36211062,25,40),(0xcdd19cc3b3d2655e426e,25,44),(0x2be2e090bbb547cd49a38,25,47),(0x1571266346941f0d584,25,52),(0x88888bad7baa921e4558,25,55),(0x18dfa735d60167ac1d054,28,35),(0x6a71924518336793c5c2,29,45),(0x7176e335653bfb3ce81a,29,48),(0x4bdba20eb1d2bca767dc,29,51),(0xa67088e1e9c2443559cc,29,53),(0x1c2f8aacab03316ebac40,29,57),(0x1e7aa80633800b504ea4c,30,35),(0x42088c4114133970fcec,30,56),(0x4abc33af709f9acfd084,31,35),(0x1396760935c530c15724a,31,47),(0x1e383d69e0aea8abc818c,31,52),(0x1bc30357882d0224c31c6,31,55),(0x49d62ef0511fe330ccfc4,32,36),(0x214e244884cfa23f75f78,32,43),(0x140396d64a6c366feec60,32,44),(0x8da6283400e4fef6a990,32,48),(0x3cc67aa8f6fb9d08d764,32,51),(0xc841017a3e4948c74070,32,55),(0x21776578fd2ebe2498460,32,58),(0x1a147dfa989dea7c7f7bc,33,35),(0x17704f702931137da4c22,33,47),(0x16fcf8cca74fbfd8daaa8,33,48),(0x6ba52f7f0cbc0f3f0fa,35,41),(0x8fc5807e76c9ce40f486,35,42),(0x51add8cbad3ecbeae32,36,38),(0x31c4aa79da722289cb9a,36,39),(0x5ddb4c6e702b53bd676,38,43),(0x25d3f3a69eca34e9161,38,48),(0x47efd6a9bf80ce8cc8d,38,51),(0x2c1bf0c7cae656f13f44,38,55),(0x17e871065f838d9daf02,38,58),(0x3470f1e72d63cd5eba5,39,45),(0x3f92b2b58a13364c9030,39,51),(0x11b6393bf1320b73f45a,39,54),(0x2463e442c2b175c4f1cf,39,56),(0x37674b9333115574ddaf,40,46),(0x437dd192209794c0b03b,40,47),(0xa9e81b12d0816bd1e77,40,51),(0xa69f89fec1a6bc94f83,40,54),(0x49f49c67d0c3083abe37,40,56),(0x2c6dc6627c4bb392446e,41,43),(0x3a2fc24748ff582ad5a2,42,54),(0xf613ce94f11ba81c2c2,42,56),(0x11c45c4aabc98dd0ea592,49,57),(0x23dbfee1151d40fbbd61b,51,51),(0x17c37ea0f920109918354,52,56),(0x1d65f49b37704c41d5780,53,55),(0x345dd673bb74ca17c5272,53,58)]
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
theorem conclusion : AffineWireTree.Solves t4177 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4177

namespace W113Vega13.C00.N4178
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4178.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0xb0b333c77150306c68,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x19c8a7dfe9d1f93a87a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4e90b0e5add0ec0bc0,0x1001012110001,[.raw 2 0x1f775fd 12 0x13901350133020c08012d02]⟩,⟨2,0x51d45781829a6811dc,0x110102001110,[.raw 2 0x35dff57 12 0x12d02013901350133020c08]⟩,⟨2,0x55274db0ef38f86ea6,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013902]⟩,⟨2,0xb408b17fa5f98ab408,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,0xce4365cb683e4607c,0x112101000110,[.raw 2 0x35ddfd7 25 0x1e3619330530052f192d052c192b0127061d060e2d15013902]⟩,⟨2,0x13b0a13001c74dfa95e,0x120101010001,[.raw 2 0x37dddfd 12 0x12f0201380134012b020c08]⟩,⟨2,0x9e60e4293c4b3fe040,0x1001010110021,[.raw 2 0x1f775fd 12 0x13901340130022408012d02]⟩,⟨2,0x5e6a6f4a6a11ce5786,0x110201001110,[.raw 2 0x35fdf57 21 0x12d020339033602330130012c022b012506240311]⟩,⟨2,0x10b11219574459c27e,0x1100100111200,[.raw 2 0x17df57f 16 0x12b020c040138013601350133012b0a]⟩,⟨2,0x4bb5c26db2175030dc,0x1201110000,[.raw 2 0x3f7d5ff 25 0x13302053905370a360530052e0a24041f021204100a0c1415]⟩,⟨2,0x136546b0f09f084ce8d,0x110012000111,[.raw 2 0x35f7fd5 6 0x13502013102]⟩,⟨2,0x3163f16ce8e3296a82,0x110210001110,[.raw 2 0x35f7f57 12 0x13702013901330132020c08]⟩,⟨2,0xef97f8d020a34b741,0x1110012000111,[.raw 2 0x15f7fd5 12 0x135020c0401380133012b06]⟩,⟨2,0x175d7345a740283316,0x1112010000111,[.raw 2 0x15f7fd5 12 0x136020b0401380133012b06]⟩,⟨2,0xcf01fdd4a7e0555a6e,0x1101001010021,[.raw 2 0x177ddfd 12 0x1300201380134012b022408]⟩,⟨2,0x6ccddb63a5b6c0630c,0x102101111000,[.raw 2 0x37dd57f 10 0x131012c012b06013602]⟩,⟨2,0x4798e406d6af12ec5c,0x1201110001,[.raw 2 0x3f7d5fd 12 0x13901330132060137020c04]⟩,⟨2,0xa6d18293304db6ca8,0x1021010100110,[.raw 2 0x1f777d7 12 0x134020c040138012f012b06]⟩,⟨2,0xad1b5dd01eebd48f12,0x10110101120,[.raw 2 0x3dd775f 12 0x1380134012b022408013002]⟩,⟨2,0x1d82cef5f775f191fd,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x41b2526a940bbd0b00,0x120101001110,[.raw 2 0x37ddf57 12 0x12d0201390134012f020c08]⟩,⟨2,0x99f969ce4fb8b9f7be,0x1021010101110,[.raw 2 0x1f77757 12 0x1380134012b020c08012f02]⟩,⟨2,0x4ebca064a85e167784,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201360131012b06]⟩,⟨2,0x29fb2ad8b33b6f94a4,0x1011011200011,[.raw 2 0x1d75ff5 32 0x2ac38323601af3301af2f072a032902de23461932161e15461004a617012b02]⟩,⟨2,0x321ba6b379ffd5d43b,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4178.length) := [(0xfff4b0557a6028c170,3,39),(0x1e379ee818b3320728,13,47),(0x493454a62d7c3ca39e0,13,48),(0x2a93b1aefc027cdb3dc,14,54),(0x56ed88b8505ef83b61e,14,55),(0x7798703ff9af067c4c,16,26),(0x54507aa7efced0528a4,16,36),(0xb51ebc83d2f4b09d4e,16,43),(0xb68143e1d1a9a441e6,16,45),(0x10c36c361d47ad16bc8,18,24),(0xa476bc8b8308c7eed8,18,32),(0x39247330b116686abea,18,45),(0x77b192e37f4d14e292,18,52),(0x50b97fd0f2337fb7e8,19,35),(0x164128d61fd995e6c,20,36),(0x176a5e7bcdcb71c628,22,35),(0x25c25ad9b77975014c4,22,55),(0xe42143934246874e42,22,56),(0x23c66709422c9b49d2c,22,57),(0x287a28aad90c3ca5a86,23,47),(0x9778d2baf9eb1594fa,23,54),(0xdadd86fd11e6a0ea238,24,34),(0x7d64c33ba3f8096e8,24,42),(0x12c16c2c34c4d325fb0,24,44),(0xc554aefff8f0d25840,24,47),(0x3d2dff87e5c89eb9174,25,34),(0x208fc21cd785250c06a,25,44),(0x173717a609f64c70fd2,25,47),(0x15e9962bd12d00fa612,25,51),(0x2f3d4fb72885ed99d7c,25,54),(0x2c8c7148c0c5fcdc640,26,34),(0xe5d0315bb4fd1de890,26,35),(0x293f540f9b75dfc28c8,29,47),(0x3904076d58425c124a,29,48),(0x31965090dfadac1c24,29,53),(0x18f3af74f91b4e0b7f0,31,47),(0x1fd67d2c6a13968524c,31,52),(0x2ef091f92024405eea,31,54),(0xed904b8c8aa91e8518,31,55),(0xca0440630f4cc2a1b04,32,34),(0x282b18bf8d064e657f4,32,44),(0x17c8cbc71ca70f048f8,32,48),(0x2e7b49ef7600b33374a,32,55),(0x3f5bbf760676379b6fc,33,47),(0xd1653daef6b51cf5e6,35,42),(0xcc8f1c2161f6989540,36,38),(0x6942725ed5b99b92ba,36,39),(0x2c829b3ff460aba403,38,47),(0xb90aa4e7b464e5de0,38,51),(0x126ebe6f99f0e0dc56,38,56),(0x230966c33de80ae617,39,43),(0x8366b15046eab43291,39,45),(0xd0e951ab4fe0c3cb0a,39,51),(0xdd9238dfd1d4c617be,39,54),(0x18dc0b6f5f365f4015,40,51),(0x356a81b94d947e0e1b,40,55),(0x29155a9b9fead87a14,40,56),(0x8c1de444a64c65d828,40,57),(0x54f384dbd5928b93ea,42,54),(0x1d6610cdf0574df6a5,42,56),(0x34e7f346bc53e323132,43,48),(0x2ff3a5fcf2b258759ae,48,48),(0xd9ef208b7cd6816e3d,48,51),(0x2c71f60f720496f0df6,51,51),(0x9e1f8e2a995fd292c5b,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t4178 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4178

namespace W113Vega13.C00.N4180
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4180
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4180.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1ba1b0b39fb4f21,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x119708c0cd484b,0x1002100111100,[.raw 2 0x1fdf55f 8 0x135020204012c02]⟩,⟨2,0x1f06f533c262f6e,0x110201000110,[.raw 2 0x35fdfd7 10 0x1360201350207020006]⟩,⟨2,0xfcbb8e8933bf5a,0x120101010001,[.raw 2 0x37dddfd 10 0x12f020134020c020306]⟩,⟨2,0x8b98bed4863e74,0x120101011001,[.raw 2 0x37ddd7d 10 0x12f0203040134020c04]⟩,⟨2,0xa8fd31b977e0ac,0x1002100111000,[.raw 2 0x1fdf57f 23 0x1350205340a33052e0f2c052b0220041f041a0a0e1e13]⟩,⟨2,0x274191b76873cc,0x1001210111001,[.raw 2 0x1f7757d 10 0x1350207020006013602]⟩,⟨2,0x5b0e316967538c,0x110201000111,[.raw 2 0x35fdfd5 8 0x132020135020704]⟩,⟨2,0x81c6b92bc6f0c,0x1021010100110,[.raw 2 0x1f777d7 10 0x134020c04012f020304]⟩,⟨2,0xb05035540fad9a,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020135020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4180.length) := [(0x119a397c72aa1bde,2,43),(0xe6a17dfe8f776c,3,40),(0x922fbac83460f8,7,22),(0x650f25a8068670c,12,31),(0x84c3e9d24cc48,13,25),(0x1abf6750a2a82a8,13,31),(0x18b0146d476a7c0,13,36),(0x185adb3b855640,13,40),(0xf056654acb8571,13,44),(0x23237e85a3bb4e8,13,47),(0x42d32748cbae942,13,48),(0x7b680047adb184,14,14),(0x832b2ff3bb2a0c,14,16),(0x12dc3c96d6f8cf8,14,22),(0x9f895c7c68f4a0,14,34),(0xb71582cc25564,14,44),(0xe6cf1bf3713098,14,52),(0x34f889a00195e22,14,53),(0x72ce467992ffe4,16,25),(0x36add6de1a9d810,16,45),(0x53fdef1341f574,16,54),(0x3d6a5e77415438,19,54),(0x7178acedd5945c,21,35),(0x367b1521901c20,22,35),(0xe85efa479b8a14,24,34),(0x740f578669e7980,24,36),(0x2e728103eaa700,24,40),(0x1468f081d41c86,24,42),(0x407f043dbdb5626,24,44),(0x53576c1630dfc5c,24,53),(0x72ce467992ffe4,25,25),(0x1039a26cd7e0d0,25,40),(0x11f03b02fef7fba,25,44),(0x3d134e7a4ec037a,25,45),(0x2aca608614b1202,25,47),(0x3ba8e84d84a0e3a,25,53),(0x3672c650483ff7c,26,35),(0x1a954d55d96f8f2,26,43),(0x1658c1cc7d89a6,26,44),(0x944e5e404710ea,26,47),(0x1249693123895ee,28,35),(0x60de7b24b2cbc0,29,47),(0x1e52871c2081eb4,29,54),(0x7d6b2602709e3a,30,35),(0xd60635fbf3d582,31,46),(0x2018699744f84d0,31,47),(0x328792d40343386,31,52),(0x2c530e1d15540a0,32,34),(0x4732646cc5cd4d2,32,35),(0xeba068283b19e80,32,36),(0x5915ef24ec8e98,32,43),(0x69fe235d82c52b8,32,44),(0x4eddd2ea7921e4,32,48),(0x7fbf60677567544,32,53),(0x4c5f1cd88f2db4c,33,35),(0xd8088b1b3bd990,33,36),(0x18aba2e58efd4c8,33,43),(0x20ac51c47e22220,33,45),(0x3fc123ff46f9c8,33,47),(0x9c5deb99131648,33,48),(0x5532be549980e1,35,41),(0x6a64fd4ebff16f,35,42),(0x429500509f149c,40,46),(0x324a47ea7e91b9,40,47),(0xf37b8b4fc74da,42,46),(0x129bb21768fc659,43,47),(0x11e844d2baa1213,44,47),(0x6b0efcd06a2447b,44,54),(0x56130b7ba44383e,45,45),(0x1b181fdb03c188c,45,48),(0x59862899675f727,45,53),(0x159b78ecceb6ece,47,48),(0x3866c6691bca0f,48,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4180 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4180

namespace W113Vega13.C00.N4181
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4181.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1a313b8cf15dc2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7d4d2484263ac,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013602]⟩,⟨2,0x7f163137a6752,0x110101001120,[.raw 2 0x35ddf5f 12 0x12d02013601340130022408]⟩,⟨2,0xbcbc115993520,0x1002100111000,[.raw 2 0x1fdf57f 23 0x1350205340a33052e0f2c052b0220041f041a0a0e1e13]⟩,⟨2,0x51be5a9e856e8,0x1001010112001,[.raw 2 0x1f775fd 6 0x13602012d02]⟩,⟨2,0x396534b1c9298,0x1001010110021,[.raw 2 0x1f775fd 12 0x13601340130022408012d02]⟩,⟨2,0xe2e6b258cc788,0x120101010001,[.raw 2 0x37dddfd 12 0x12f0201360134012d020c08]⟩,⟨2,0x7e3d5a446a586,0x120101001110,[.raw 2 0x37ddf57 12 0x12d0201360134012f020c08]⟩,⟨2,0x63e0c94b70a66,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020135020204]⟩,⟨2,0x27d1d59839752,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4181.length) := [(0x7bac143894bfc8,2,43),(0x315edd8c65bea,4,42),(0x5925b5a535370,7,22),(0x1ccddbade50b64,12,13),(0x51bd47f3f6fdc0,12,31),(0x7ec3950f69396c,12,54),(0x38be81c348f148,13,36),(0x26a05323665778,13,44),(0x21a3b63d41a3b2,13,47),(0x1c44f92f9deae8,13,48),(0xcae4be2441964,13,53),(0xa6f9965999464,14,14),(0x364a263ae6458,14,16),(0x74e90dbecdf24,14,22),(0x2499851ce1c44,14,44),(0x641a05a1feb26,14,48),(0xe7db4d1c72c54,14,52),(0x11c3dc5a87de2e,14,53),(0x1954bd3e87b068,15,54),(0xaf3b0896d6e1c,16,25),(0x6d6b8dd3f9104,16,26),(0x239c4d4b20975e,16,45),(0xbf10504ccf154,18,46),(0x38fd64bcf0774,19,35),(0xa2c8a72a67574,19,45),(0x7f3ae6fb7159c,22,24),(0x1c47a92267be0,22,54),(0x1c2323f9ab1164,24,34),(0x30f7c102f7c9c,24,35),(0x5d608ca02d5c04,24,36),(0x298d2ba42c1fc,24,42),(0x6441762c0ac8bc,24,44),(0x6693d6d91b4a18,24,53),(0x3215e5008c33e,25,43),(0x459b7ad3fd384,25,45),(0x10b82db4da2d34,25,47),(0x121fdb244d5f72,25,48),(0x1e8297a79a5684,25,51),(0x950346f89315c,25,52),(0x18697e67e7cac2,25,53),(0x3f8a2eff7d3a14,26,35),(0x176a293b96adc6,26,43),(0x201749e8c6dea0,26,47),(0xb2eb30157d1e8,27,47),(0x33fb74eed77c78,29,35),(0x185f8bcc8a145a,29,47),(0x21e6d9f3298b16,30,47),(0x9ee1ecfb42c7a,31,46),(0x7e9c550dd8bf8,31,47),(0x28dea3f9fb7ee0,31,52),(0x13cb7800f87184,32,34),(0x3446d6cfea15ac,32,35),(0x961bf1e7710788,32,36),(0x176a293b96adc6,32,43),(0x1dc8804225b6c6,32,44),(0x4b663e42169bee,32,53),(0x47280a155f62,33,43),(0xcf2f293ee43ac,33,44),(0x8c542d3cf7824,33,48),(0x15add6fd9de2ec,33,53),(0x31a9b43bfc794,35,41),(0x5f98e19228d0a,35,42),(0x7524010cb68c20,35,52),(0x11e4c2b661846,38,47),(0x179ebb73d554,38,54),(0x3057bb4744b4e,39,45),(0x43874ca18adbe,40,45),(0x9456df518cc1,40,46),(0x15eec9b03ec36,40,47),(0x84b92cf6eecd,41,45),(0x36747f340f23,42,46),(0xca7fc3159d9fe,44,47),(0x1270b8ed03f9c5,46,54),(0x5a68d1a8dcf540,54,54)]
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
theorem conclusion : AffineWireTree.Solves t4181 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4181

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve4181 : AffineWireTree.Solves t4181 goal := N4181.conclusion
theorem solve4180 : AffineWireTree.Solves t4180 goal := N4180.conclusion
theorem solve4179 : AffineWireTree.Solves t4179 goal := AffineWireTree.combine t4179 l4179 goal solve4180 solve4181
theorem solve4178 : AffineWireTree.Solves t4178 goal := N4178.conclusion
theorem solve4177 : AffineWireTree.Solves t4177 goal := N4177.conclusion
theorem solve4176 : AffineWireTree.Solves t4176 goal := N4176.conclusion
theorem solve4175 : AffineWireTree.Solves t4175 goal := AffineWireTree.combine t4175 l4175 goal solve4176 solve4177
theorem solve4174 : AffineWireTree.Solves t4174 goal := AffineWireTree.combine t4174 l4174 goal solve4175 solve4178
theorem solve4173 : AffineWireTree.Solves t4173 goal := N4173.conclusion
theorem solve4172 : AffineWireTree.Solves t4172 goal := N4172.conclusion
theorem solve4171 : AffineWireTree.Solves t4171 goal := N4171.conclusion
theorem solve4170 : AffineWireTree.Solves t4170 goal := N4170.conclusion
theorem solve4169 : AffineWireTree.Solves t4169 goal := AffineWireTree.combine t4169 l4169 goal solve4170 solve4171
theorem solve4168 : AffineWireTree.Solves t4168 goal := AffineWireTree.combine t4168 l4168 goal solve4169 solve4172
theorem solve4167 : AffineWireTree.Solves t4167 goal := N4167.conclusion
theorem solve4166 : AffineWireTree.Solves t4166 goal := AffineWireTree.combine t4166 l4166 goal solve4167 solve4168
theorem solve4165 : AffineWireTree.Solves t4165 goal := AffineWireTree.combine t4165 l4165 goal solve4166 solve4173
theorem solve4164 : AffineWireTree.Solves t4164 goal := AffineWireTree.combine t4164 l4164 goal solve4165 solve4174
theorem solve4163 : AffineWireTree.Solves t4163 goal := N4163.conclusion
theorem solve4162 : AffineWireTree.Solves t4162 goal := AffineWireTree.combine t4162 l4162 goal solve4163 solve4164
theorem solve4161 : AffineWireTree.Solves t4161 goal := N4161.conclusion
theorem solve4160 : AffineWireTree.Solves t4160 goal := N4160.conclusion
theorem solve4159 : AffineWireTree.Solves t4159 goal := N4159.conclusion
theorem solve4158 : AffineWireTree.Solves t4158 goal := N4158.conclusion
theorem solve4157 : AffineWireTree.Solves t4157 goal := AffineWireTree.combine t4157 l4157 goal solve4158 solve4159
theorem solve4156 : AffineWireTree.Solves t4156 goal := AffineWireTree.combine t4156 l4156 goal solve4157 solve4160
theorem solve4155 : AffineWireTree.Solves t4155 goal := N4155.conclusion
theorem solve4154 : AffineWireTree.Solves t4154 goal := AffineWireTree.combine t4154 l4154 goal solve4155 solve4156
theorem solve4153 : AffineWireTree.Solves t4153 goal := N4153.conclusion
theorem solve4152 : AffineWireTree.Solves t4152 goal := AffineWireTree.combine t4152 l4152 goal solve4153 solve4154
theorem solve4151 : AffineWireTree.Solves t4151 goal := AffineWireTree.combine t4151 l4151 goal solve4152 solve4161
theorem solve4150 : AffineWireTree.Solves t4150 goal := N4150.conclusion
theorem solve4149 : AffineWireTree.Solves t4149 goal := N4149.conclusion
theorem solve4148 : AffineWireTree.Solves t4148 goal := N4148.conclusion
theorem solve4147 : AffineWireTree.Solves t4147 goal := AffineWireTree.combine t4147 l4147 goal solve4148 solve4149
theorem solve4146 : AffineWireTree.Solves t4146 goal := N4146.conclusion
theorem solve4145 : AffineWireTree.Solves t4145 goal := AffineWireTree.combine t4145 l4145 goal solve4146 solve4147
theorem solve4144 : AffineWireTree.Solves t4144 goal := AffineWireTree.combine t4144 l4144 goal solve4145 solve4150
theorem solve4143 : AffineWireTree.Solves t4143 goal := AffineWireTree.combine t4143 l4143 goal solve4144 solve4151
theorem solve4142 : AffineWireTree.Solves t4142 goal := AffineWireTree.combine t4142 l4142 goal solve4143 solve4162
theorem solve4141 : AffineWireTree.Solves t4141 goal := AffineWireTree.combine t4141 l4141 goal solve4142 solve4179
theorem solve4140 : AffineWireTree.Solves t4140 goal := N4140.conclusion
theorem solve4139 : AffineWireTree.Solves t4139 goal := N4139.conclusion
theorem solve4138 : AffineWireTree.Solves t4138 goal := N4138.conclusion
theorem solve4137 : AffineWireTree.Solves t4137 goal := AffineWireTree.combine t4137 l4137 goal solve4138 solve4139
theorem solve4136 : AffineWireTree.Solves t4136 goal := AffineWireTree.combine t4136 l4136 goal solve4137 solve4140
theorem solve4135 : AffineWireTree.Solves t4135 goal := N4135.conclusion
theorem solve4134 : AffineWireTree.Solves t4134 goal := AffineWireTree.combine t4134 l4134 goal solve4135 solve4136
theorem solve4133 : AffineWireTree.Solves t4133 goal := N4133.conclusion
theorem solve4132 : AffineWireTree.Solves t4132 goal := N4132.conclusion
theorem solve4131 : AffineWireTree.Solves t4131 goal := N4131.conclusion
theorem solve4130 : AffineWireTree.Solves t4130 goal := AffineWireTree.combine t4130 l4130 goal solve4131 solve4132
theorem solve4129 : AffineWireTree.Solves t4129 goal := AffineWireTree.combine t4129 l4129 goal solve4130 solve4133
theorem solve4128 : AffineWireTree.Solves t4128 goal := AffineWireTree.combine t4128 l4128 goal solve4129 solve4134
theorem solve4127 : AffineWireTree.Solves t4127 goal := AffineWireTree.combine t4127 l4127 goal solve4128 solve4141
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
    have v4127 : Valid t4127 x := by
      refine push_valid 38 t4005 ⟨negLinear l4005, true⟩ x v4005 ?_
      change 0 < evalLinear (negLinear l4005) x
      rw [evalLinear_neg, e4005]
      exact neg_pos.mpr (hneg 7311 (by decide))
    exact solve4127 x (fun j => hw.nonneg _) (weights_mass w hw) v4127
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
