import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
def t4452 := AffineClosure.positive t4451 l4451
def l4452 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t4800 := AffineClosure.negative t4452 l4452
def l4800 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,1,-1,1]
def t4801 := AffineClosure.positive t4800 l4800
def l4801 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t4802 := AffineClosure.positive t4801 l4801
def l4802 : Linear 13 := ![1,-1,-1,-1,1,1,1,1,-1,1,-1,-1,-1]
def t4803 := AffineClosure.positive t4802 l4802
def l4803 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t4804 := AffineClosure.positive t4803 l4803
def l4804 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t4805 := AffineClosure.positive t4804 l4804
def l4805 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4806 := AffineClosure.positive t4805 l4805
def t4807 := AffineClosure.negative t4805 l4805
def t4808 := AffineClosure.negative t4804 l4804
def l4808 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t4809 := AffineClosure.positive t4808 l4808
def l4809 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,-1,1,-1,-1,1]
def t4810 := AffineClosure.positive t4809 l4809
def l4810 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4811 := AffineClosure.positive t4810 l4810
def t4812 := AffineClosure.negative t4810 l4810
def t4813 := AffineClosure.negative t4809 l4809
def l4813 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t4814 := AffineClosure.positive t4813 l4813
def t4815 := AffineClosure.negative t4813 l4813
def t4816 := AffineClosure.negative t4808 l4808
def l4816 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4817 := AffineClosure.positive t4816 l4816
def l4817 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4818 := AffineClosure.positive t4817 l4817
def t4819 := AffineClosure.negative t4817 l4817
def t4820 := AffineClosure.negative t4816 l4816
def t4821 := AffineClosure.negative t4803 l4803
def l4821 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t4822 := AffineClosure.positive t4821 l4821
def l4822 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t4823 := AffineClosure.positive t4822 l4822
def l4823 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4824 := AffineClosure.positive t4823 l4823
def l4824 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t4825 := AffineClosure.positive t4824 l4824
def t4826 := AffineClosure.negative t4824 l4824
def t4827 := AffineClosure.negative t4823 l4823
def l4827 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t4828 := AffineClosure.positive t4827 l4827
def l4828 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4829 := AffineClosure.positive t4828 l4828
def l4829 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t4830 := AffineClosure.positive t4829 l4829
def t4831 := AffineClosure.negative t4829 l4829
def t4832 := AffineClosure.negative t4828 l4828
def t4833 := AffineClosure.negative t4827 l4827
def t4834 := AffineClosure.negative t4822 l4822
def l4834 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t4835 := AffineClosure.positive t4834 l4834
def l4835 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t4836 := AffineClosure.positive t4835 l4835
def l4836 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t4837 := AffineClosure.positive t4836 l4836
def t4838 := AffineClosure.negative t4836 l4836
def l4838 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t4839 := AffineClosure.positive t4838 l4838
def t4840 := AffineClosure.negative t4838 l4838
def t4841 := AffineClosure.negative t4835 l4835
def t4842 := AffineClosure.negative t4834 l4834
def t4843 := AffineClosure.negative t4821 l4821
def t4844 := AffineClosure.negative t4802 l4802
def l4844 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4845 := AffineClosure.positive t4844 l4844
def l4845 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t4846 := AffineClosure.positive t4845 l4845
def t4847 := AffineClosure.negative t4845 l4845
def t4848 := AffineClosure.negative t4844 l4844
def l4848 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4849 := AffineClosure.positive t4848 l4848
def l4849 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4850 := AffineClosure.positive t4849 l4849
def t4851 := AffineClosure.negative t4849 l4849
def t4852 := AffineClosure.negative t4848 l4848
def l4852 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4853 := AffineClosure.positive t4852 l4852
def t4854 := AffineClosure.negative t4852 l4852
end W113Vega13.C00

namespace W113Vega13.C00.N4806
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4806
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4806.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1c9c82d,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x13dab43,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1350131012f06012c02]⟩,⟨2,0x48efd7,0x110101010021,[.raw 2 0x35dddfd 16 0x136012f012c0224080131020c020306]⟩,⟨2,0xcba6013,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x80e952,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02012f012e012c020008]⟩,⟨2,0x71e17b,0x110101011201,[.raw 2 0x35ddd7d 10 0x1370200040131020c04]⟩,⟨2,0xa91092c,0x1001010100120,[.raw 2 0x1f777df 14 0x131020c040133012f012c022408]⟩,⟨2,0x43cd901,0x1100101211001,[.raw 2 0x17ddd7d 14 0x13502240223060131012f012c06]⟩,⟨2,0xa5d20c,0x1001010101120,[.raw 2 0x1f7775f 16 0x131020c0203060136012f012c022408]⟩,⟨2,0x149d561,0x110102000110,[.raw 2 0x35dffd7 10 0x130020134020c020306]⟩,⟨2,0x4a5ac0,0x1001210111001,[.raw 2 0x1f7757d 14 0x13501320131022402030a013002]⟩,⟨2,0x819a924,0x110201000110,[.raw 2 0x35fdfd7 14 0x13002013501320131022402030a]⟩,⟨2,0x4621097,0x110101000120,[.raw 2 0x35ddfdf 16 0x130020133013201310224020c02030c]⟩,⟨2,0x1cb3b4e,0x101001010021,[.raw 2 0x377ddfd 25 0x1360205310a2f052e1424021f021602140210020d0a031415]⟩,⟨2,0x1269b8,0x1101001010021,[.raw 2 0x177ddfd 16 0x136020c040131012f012c022402030a]⟩,⟨2,0x501f5e4,0x101001020011,[.raw 2 0x377dff5 8 0x13602012f020704]⟩,⟨2,0x1d03bba,0x1102101011001,[.raw 2 0x17ddd7d 10 0x135020131012f012c06]⟩,⟨2,0x24a8894,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x21f3e89,0x1101201011001,[.raw 2 0x177dd7d 12 0x135020131012f012c022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4806.length) := [(0x60762,0,0),(0xc112c,0,1),(0xc0d71,0,2),(0xc0ea4,0,3),(0xc0e49,0,4),(0xc0c36,0,5),(0xc1201,0,6),(0xc124e,0,7),(0xc1341,0,8),(0xc1222,0,9),(0xc10eb,0,10),(0xc0e2e,0,11),(0x33d840f7,0,12),(0x14e1f567,0,36),(0x24764a1,0,40),(0x2e16ef4e,0,46),(0x60770,1,1),(0xc1167,1,2),(0xc0fb8,1,3),(0xc10d9,1,4),(0xc1110,1,5),(0xc0e1f,1,6),(0xc0f84,1,7),(0xc0fb8,1,8),(0xc0f59,1,9),(0xc0e15,1,10),(0xc10bc,1,11),(0xc0fbb,1,12),(0x605a0,2,2),(0xc103a,2,3),(0xc0f83,2,4),(0xc0e4b,2,5),(0xc12ed,2,6),(0xc115f,2,7),(0xc11f4,2,8),(0xc12d4,2,9),(0xc1168,2,10),(0xc0c6a,2,11),(0xc0cc8,2,12),(0x16813db,2,40),(0x6080b,3,3),(0xc1056,3,4),(0xc120f,3,5),(0xc0ee7,3,6),(0xc0ef5,3,7),(0xc0f3a,3,8),(0xc101c,3,9),(0xc0e88,3,10),(0xc0f7a,3,11),(0xfebe935e,3,12),(0x160420e9,3,14),(0x6abf349,3,15),(0x278bf41,3,38),(0x9392c587,3,43),(0x607e6,4,4),(0xc10fd,4,5),(0xc0f34,4,6),(0xc0fa0,4,7),(0xc0f36,4,8),(0xc105e,4,9),(0xc0f6c,4,10),(0xc0ef8,4,11),(0xc0f93,4,12),(0x60961,5,5),(0xc1035,5,6),(0xc0e22,5,7),(0xc0d31,5,8),(0xc0fb2,5,9),(0xc1065,5,10),(0xc0ef1,5,11),(0xc132f,5,12),(0x60766,6,6),(0xc0f8e,6,7),(0xc106f,6,8),(0xc0ee5,6,9),(0xc0f3c,6,10),(0xc10c7,6,11),(0xc10d3,6,12),(0x60841,7,7),(0xc1077,7,8),(0xc0f0d,7,9),(0xc0fe5,7,10),(0xc11ad,7,11),(0xc0f5b,7,12),(0x6077f,8,8),(0xc0e1b,8,9),(0xc11ef,8,10),(0xc1289,8,11),(0xc12a2,8,12),(0x606a1,9,9),(0xc105a,9,10),(0xc12ea,9,11),(0xc1342,9,12),(0x6070b,10,10),(0xc0fa7,10,11),(0xc0dea,10,12),(0x60690,11,11),(0xc0afa,11,12),(0x60562,12,12),(0xab28a10,12,22),(0x978ae0,12,40),(0xe434e62,12,51),(0x1554975,14,34),(0x46e60ef9,14,36),(0xb7ebb37,14,44),(0xb0f5c6d,14,51),(0x142033f,22,24),(0x14a9e4ac,22,43),(0x194e520,22,46),(0x46308f1,22,49),(0x7f35a34,24,35),(0x20d166d,24,40),(0x10581303,24,48),(0x3a8073,26,40),(0x23699e3,31,54),(0x1bc2c128,34,46),(0x54966c03,34,52),(0x1bb1841,34,53),(0xcaa75c90,34,55),(0xb21eaf88,35,36),(0x1bb2fdbe,35,43),(0x46da1e6a,35,49),(0x17bdfb83,35,53),(0x49cd09e,36,40),(0xeef1d38a,36,43),(0xae31d913,36,48),(0x72e7c3a8,36,49),(0x45f544a9,36,52),(0x663a86de,36,53),(0xa829e63d,36,55),(0x6f7790,40,47),(0x2c3fdd4,40,52),(0x1f3bdf1,40,54),(0x33dff96,40,55),(0xf74c886,43,46),(0x5396b3e,44,53),(0x23358d5a,44,55),(0xe8573b1,45,49),(0x2345a206,45,55),(0x2c28c88,46,49),(0x19eb281f,46,50),(0x18f717cf,46,54),(0x182b5aa7,47,49),(0xa223e4f,48,49),(0x1dde03d,48,51),(0x748619d,48,52),(0x22e0b224,49,49),(0x7ab4c80,50,53),(0x11da6a49,51,54),(0x5a0a8e4,51,55),(0x669003d,53,54),(0x20f62265,54,54),(0x4c03802f,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2ac85,![24,0,27,4,10,-4,-12,-8,-29,-29,4,37,40]),(0x332b698,![2,2,-3,1,0,-4,2,2,0,0,3,0,1]),(0x13e742,![16,22,-33,8,-3,-40,23,20,-3,1,35,4,11]),(0x109fdb,![40,-10,17,-4,-1,5,-22,1,-1,-9,-8,11,21]),(0x955ca,![26,2,-3,-13,-14,-40,16,20,20,4,20,3,-15]),(0x91566,![40,22,-7,4,13,-29,-20,17,-21,-16,-1,40,3]),(0x3d2dfe3,![2,-3,3,0,0,3,-4,0,-2,-1,3,-1,4]),(0x8c9f7,![7,-14,-15,6,26,27,-10,-7,0,-6,-40,4,-1])]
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
theorem conclusion : AffineWireTree.Solves t4806 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4806

namespace W113Vega13.C00.N4807
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4807
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4807.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x56f185e93249b78aca88,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1350131012f06012c02]⟩,⟨2,0x92cc28095eb11e2a90f4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x43264f8b7592240e82cc,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b020137012f012c020608]⟩,⟨2,0x754a5c26f2060878727c,0x1001010100120,[.raw 2 0x1f777df 14 0x131020c040133012f012c022408]⟩,⟨2,0x2a4a12b45841df9c3024,0x101001010021,[.raw 2 0x377ddfd 25 0x13602053705310f2f052e0a24041f02140210020d0a031415]⟩,⟨2,0x36f98c1d8f9819edde4,0x101001011021,[.raw 2 0x377dd7d 29 0x133020a370f3219310f301e2f0a2e5024021f04140410060e040d3719]⟩,⟨2,0x73d3242a73d6080f2f20,0x110201000110,[.raw 2 0x35fdfd7 27 0x1300219370f3305320a2f012814240221041f021d0e1814002817]⟩,⟨2,0x4680eb0ad10ef43c4d8,0x110102001110,[.raw 2 0x35dff57 8 0x12d020134020c04]⟩,⟨2,0x38f1d8ccffd0ef90bee8,0x1001010110021,[.raw 2 0x1f775fd 31 0x19370a360a330a320a310a2f1e24021d041a04190218040f040d2d1b012d02]⟩,⟨2,0x2c534f5d271036faf688,0x1001210110001,[.raw 2 0x1f775fd 12 0x13501320131022408012d02]⟩,⟨2,0xfd157b89b8fbb15c1c4,0x1001010111021,[.raw 2 0x1f7757d 29 0xa370f330a320531052f1424021a021902180210020d1e031919013002]⟩,⟨2,0x4586ee531571e7bd618c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x31f249d37a74d05fb238,0x110101011021,[.raw 2 0x35ddd7d 14 0x133012f012c0224080131020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4807.length) := [(0x2ba92e49c39f109795298,0,24),(0xf12b7f518ea4326e6a88,3,18),(0x2e1412e8240d8bd3a6e0,3,19),(0xd47b6d6509b190051b8,3,39),(0x16b9d560f2061a6f74148,12,13),(0xef47d24e0af98344720,12,14),(0x799d15a1f7fc8fb974c,13,13),(0x140dacad7624a0e29c60,13,40),(0x2a9b0595e25c85cb460,13,44),(0x5b989fdf6ef85787e740,13,51),(0xc6be0a6285d6755d4d14,13,53),(0xc09c807f71358e9e628,14,15),(0x202d1f19b9dca304ca58,14,31),(0x5be47dfee8c330490f68,14,36),(0x1e0b7ff9e7052b0d4d4,14,40),(0x32abdac557853017b8874,14,55),(0x19d1efc94a25c714789c,15,15),(0x1f62d92ee863afc6bbc0,15,22),(0x14af6ab54f19854b76bc,15,50),(0x29abcb9d06dc3efb3ab0,15,55),(0x875f6dd2a6ff11056c28,17,47),(0x5269eabc8d240c18f8a0,18,24),(0x6100c7f1776e2a613688,18,46),(0x19a4451f7ce3a995ffc64,18,47),(0x4c6a7bf7073e58c7c604,18,52),(0x6e0705e0a384b673c50,22,24),(0x249a9e5c5eb2737e8e28,22,31),(0xdab79f72c8759ada7dc,23,47),(0x8918a123eab533bd7b8c,23,48),(0x2047b8cc3f385a4a4138,24,40),(0xc275764cf81de76aa060,24,45),(0x2b5b10c31c1470633c9c,24,53),(0x2ce43f6539003ee2404ec,24,55),(0xa20a0584818508c7e1fc,25,55),(0x9daa21e99f0e0dd1e29c,26,47),(0x21690083e100fb3d0964,26,55),(0x14b20ba91523f4d2dfb08,28,36),(0x26ecd9fe23b58fe22120,28,52),(0x3cf7591cf7796ef76fa0,29,36),(0x3a99d1e23175ca830c8,30,47),(0x283ec5466291cfc4518,31,40),(0x779b0c7713b1bea61160,31,48),(0xc49b2b5c053abcc03a58,31,53),(0x8077d680d80f42a3c4,32,40),(0x4060ef646bbadb37f5e0,32,43),(0x3087ad82ff06c2273624,32,49),(0x1bf1584bca017d23e34c8,32,55),(0x1efa0091622c6aaee0,33,40),(0x3342565c21c1da28aec,35,46),(0x5df3f17979d65897bf34,35,55),(0xc368d21eb92b734b4108,36,43),(0x181680d3f521e65718cf4,36,51),(0x32f82aed0eeb005fd808,36,53),(0x2c35e8c4f0f342a26ca6,38,45),(0x45abc2c5a4645467972,38,48),(0x1a4ffe032dce3e88b990,39,47),(0x8418e019629208f24f2,40,51),(0x42a9bffae73d8f937334,40,52),(0x1f068c34cfcf22598312,40,54),(0x2d827ef5e305df42c84bd,43,43),(0xedb18a239753949a6de4,43,46),(0xabfa97e2bc4c218372e6,43,47),(0x1426e091e97c8ad37226,45,46),(0x3777484dad4d7d7d57c8,46,48),(0x33caee0104bbf7b7abd26,46,49),(0x13fc9a6682ba9837eb5fa,46,54),(0xb4781c5a4bff9effd718,47,49),(0x412c189cbce566a91fa34,47,52),(0xf88d7c2a2ede891ee5d8,48,48),(0xe34c1b209f58eec2e9ce,48,52),(0x1cba3fa8f01b07ec83ea,49,49),(0x28311ed4b8bd69906fbf0,49,52),(0xa63630ae229d447ef166,51,51),(0x3d84f7404e53ac8c669c,51,53),(0x7927b0178fea60d84ee0,52,53),(0x1838dc863b5c64742ae4e,52,55),(0x327978fdd96e5999362fb,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xc7d3a8009ef3c65738,![8,-24,40,0,-23,14,-8,3,0,-1,-33,23,2])]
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
theorem conclusion : AffineWireTree.Solves t4807 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4807

namespace W113Vega13.C00.N4811
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4811
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4811.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x42ef0feca31dfd5dbb8dc14ef94,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602013902]⟩,⟨2,0xb60cfdd3578cdabe94b8ea5c88,0x101201010011,[.raw 2 0x377ddf5 21 0xa3905350a31052b0a24021f061d02171411013602]⟩,⟨2,0x4213f7b68970ccc8eb4e91f4b24,0x121001010011,[.raw 2 0x377ddf5 10 0x1330132013006013602]⟩,⟨2,0xb5534d3ae6e9969c2f3a7162b9c,0x2101001010011,[.raw 2 0x377ddf5 6 0x13902013602]⟩,⟨2,0x962cbf7c7cb3ddfbfc83b3de006,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1350131012f06012c02]⟩,⟨2,0xf945b9bccf90814409fb9d3ae0,0x110101011021,[.raw 2 0x35ddd7d 14 0x133012f012c0224080131020c04]⟩,⟨2,0x1a4814af7102dfb799260889206c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x16aba7b233fc1d5d93353339a0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1fb2ed33edbc87825641f9dba11a,0x1001010100120,[.raw 2 0x1f777df 14 0x131020c040133012f012c022408]⟩,⟨2,0x8cf1f8b789edc6a41e56b8addca,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201350131012f06]⟩,⟨2,0x60573a99c4c11aec42ff42e9620,0x1101001010021,[.raw 2 0x177ddfd 16 0x13902013601330131012f012c02240c]⟩,⟨2,0x6b77bb3a485c77387fdf75a0968,0x110201000110,[.raw 2 0x35fdfd7 16 0x130020136013501330132013102240c]⟩,⟨2,0x970e94a48b2e16ec865572c8712,0x110102000110,[.raw 2 0x35dffd7 8 0x130020138020704]⟩,⟨2,0xcd3c1810faa17e2e091e66c406,0x1001010111021,[.raw 2 0x1f7757d 16 0x1360233013201310224020c0c013002]⟩,⟨2,0x7fd413179f23fff96425e0433ce,0x1001210111001,[.raw 2 0x1f7757d 16 0x136013501330132013102240c013002]⟩,⟨2,0x38b24a4e28605414c627a9e0896,0x110101211001,[.raw 2 0x35ddd7d 16 0x138012f022c012b02240a0131020c04]⟩,⟨2,0x374da0ae6d48d378d81dab37a5a,0x1001001211001,[.raw 2 0x1f7dd7d 23 0x138021e321e311e30052c1e2b01290a240a1f0c103c13]⟩,⟨2,0x2f7907e0156d1d8d02d5c11de56,0x1001002111001,[.raw 2 0x1f7f57d 8 0x138020130020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4811.length) := [(0x597fdf30eb096b0d39d187b9d9d8,0,48),(0xae9b73b873691371a7d9d0d779d4,12,51),(0xd808f640f02a73edc86678554ba,13,44),(0x1dc57fef77600cbf13e8f12cdaec,13,53),(0x475f62d5ef18122ab477589d414c,14,34),(0x9977302ec47f10314dfe96136690,14,36),(0x183b660bc11849663376186cc126,14,46),(0x4125ef831d7e9f809b66c4a00ee,14,51),(0xbc07b3145e0241dadff2f6f19ba,14,55),(0x1ea696ca7844b630a3214444391e,14,57),(0x1b78ba0c864ee338bdf4239ef176,16,43),(0xd9ae88f0e564b1f55b95a7c1bec,16,56),(0xf6697490a43aff2c1bdf32781de,18,47),(0xb0462d9d779d0188ca367873e86,22,46),(0x1b32103764eb447e0078edbfe128,22,54),(0x88add2048b797874ac23d750694,23,49),(0xeb894d2791a3c6ff7a3f92236888,24,34),(0x73e9e5cb6b6c296c22e220fc2ac8,24,36),(0xc05dd19158ed19a6c47b19a0a6,24,40),(0x1e113d7d23cbc6d53d5266bf5bf6,24,53),(0x200e1c4f462b5ca88bebc9a47e9a,24,55),(0x2b3a583fd568b06dfaf7a6c24f82,24,56),(0x8143d29f7eaaf3008e101f4a44,25,49),(0x2e70039b77857bc3e6c206f786da,25,56),(0x526f93e5a49e86b06f51811f5d4,26,43),(0x29997d9afb80ecc4d9da23b71656,26,54),(0xbd9aa376429836d2b2bfc7282a4,28,36),(0x34c2dd98b1d220d85d53bf8ff60,28,48),(0x70a9a0c1f940b79338f43e0354e,30,49),(0x8b3f18cf34b7c168aaaf20f6692,31,48),(0x8933ef510a838eb48c5507f25dc,31,49),(0xe9fdde0ecfe74b95067a408272a,32,49),(0x5add6fb47d48fdb93ae07295dd2,32,56),(0x8baec101cbd9bd8e92adb9b770,33,40),(0x8ff72451e324ae96eb5161efb878,34,52),(0x48b31a908a33949d032b1a3f56e,36,38),(0xf2d5c6c8a028db307849b641ee5c,36,43),(0x7258385242f8098a7dc223b3ed86,36,47),(0x78c2e7aa9e74b6fadfa7be422434,36,53),(0x63eef6c02ba16df53c40d317e8,38,55),(0x248e29743bbfcb12c626f3a8403,40,47),(0xee50698adf7a4dae66a9038c45,40,51),(0x480ea5ff09d97b4424a4648ced0,40,52),(0x1df50a308687149192db265f143,40,55),(0x2a32b3f1a0f6eb92b9f7a191a85,40,57),(0x51407a4dac120449a34e4c3e7b93,43,43),(0x3fc12117ccd263877bb922cb96c3,43,46),(0x8cb051682d093cdcb6486fdf03e0,43,48),(0x2a393ceb58c7ec557773d4397d73,43,49),(0xb67eb57399b62bd7f56ecd47ca87,43,56),(0x6e900f1472011341bb19c8ae21ee,44,47),(0x4080d46f70e16c31b2af1630a2dd,44,52),(0x1f969cc7da3c26ae169ca8611609,45,54),(0x3e39e79cf8a501a396d253e55a37,46,47),(0x7e2943d60114c7d7a260224fc6f3,46,49),(0x2668360b3cefb47e0f0528c26cb,46,51),(0x462014ee3d8ecede5084f5ccb87c,47,53),(0x43713b25bbac9bd284c1491a1235,47,54),(0x353790b1fe36b857c41b66dbe64e,47,56),(0x10fbfc10ac5cfc7d45e552fe532a,48,48),(0x3a6735af9025d88c444c80027373,48,56),(0x2777d9a5ebb6b522ee9321ac0026,49,52),(0x25b0ee7a08dc3c89be267227d64d,49,56),(0xab8ace9ec435ae947e6aa4df2587,51,57),(0xb355d9185e75f45e4909b257dc90,52,53),(0x321741cf1b2de3986c9ba2200ea3,53,55),(0x2a0383c4413c994b8591000dcf43,54,57),(0x1bd3aa442314e4dd779af8bbd4c3,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xbe7fe13fb2c4c54671cad2e28dc,![0,1,0,4,0,-2,1,-2,1,-1,1,2,0]),(0xc24b377b983150b565ce60788,![4,-1,3,1,-1,-1,1,0,3,-2,-1,-2,-1]),(0x2b3958a574a6034525582cded4,![16,12,-28,28,3,-40,15,16,4,-4,22,30,-13]),(0x239ebe1029a65448a38a7ad778,![40,0,25,3,0,11,-25,6,-29,-16,1,27,17]),(0x1200e7e295d808cc01cec55590,![21,8,40,18,-18,-14,4,-19,28,-5,-15,-32,4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4811 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4811

namespace W113Vega13.C00.N4812
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4812
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4812.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xe9a109730b2f09fc8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x54cbc472e39cc0f92,0x20110101100,[.raw 2 0x3fd775f 12 0x13902013301320130020c08]⟩,⟨2,0x36a83b7bce9af0480,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13902053805330530052b0a230a2202190413020e020d0a0c1417]⟩,⟨2,0x63c3225ce62ddd9ae,0x10210101100,[.raw 2 0x3df775f 23 0x139020a3505330a31052b1424061d0219020e280c1413]⟩,⟨2,0x9193a2accdbfbbc48,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1350131012f06012c02]⟩,⟨2,0x17d44f0e8ceed5f7c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x33d1d3f1e74bf78b0,0x110101011021,[.raw 2 0x35ddd7d 14 0x133012f012c0224080131020c04]⟩,⟨2,0xc7683a012aaa86af2,0x1001010100120,[.raw 2 0x1f777df 14 0x131020c040133012f012c022408]⟩,⟨2,0x7c9d1a381c5455866,0x1121001010011,[.raw 2 0x177ddf5 12 0x13301320130020c08013902]⟩,⟨2,0x25f10716109f05360,0x1101001210011,[.raw 2 0x177ddf5 27 0x53805330530052b0a230a2202190413020e020d0a0c1417013902]⟩,⟨2,0xc28f0536df9200166,0x110201000110,[.raw 2 0x35fdfd7 16 0x130020136013501330132013102240c]⟩,⟨2,0x26e4caba9fdebcf34,0x110102000110,[.raw 2 0x35dffd7 8 0x130020138020704]⟩,⟨2,0x538d2d0d7147fcff6,0x1001210111001,[.raw 2 0x1f7757d 16 0x136013501330132013102240c013002]⟩,⟨2,0x960d089774c1d5d2,0x1001012110001,[.raw 2 0x1f775fd 8 0x134020c04012d02]⟩,⟨2,0x745ec40a507a04876,0x1011011200011,[.raw 2 0x1d75ff5 29 0x5390f380a3705320a300a2e0a2c012914240a23061606153219012b02]⟩,⟨2,0x52887b84cdeda8e60,0x110101211001,[.raw 2 0x35ddd7d 33 0xa390a3805330a30052b02283c2446230a220e21041d061c0a00461b0131020c04]⟩,⟨2,0x9a496b4d4bc18bc4,0x1001010110021,[.raw 2 0x1f775fd 14 0x133013201310224020c0a012d02]⟩,⟨2,0x1d6b9726c4e0f1028,0x1001002111001,[.raw 2 0x1f7f57d 8 0x138020130020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4812.length) := [(0xfa5912a30dcf48814,0,14),(0x453a9d5cada3ff09e,0,52),(0x13eaeb059aadf15298,12,15),(0x1442e9996c9caa2e58,12,26),(0x79884489a9577490,13,40),(0x2a71eee8326dfa892c,13,44),(0xc55c4e9f994f987ee,13,51),(0x1e74c73408043e6828,13,53),(0x21d6e0f2129861f046,13,55),(0x1412b2558cbd86b5b8,14,22),(0x32a778a349623dcd08,14,34),(0x54173b45f0b8e08414,14,36),(0x9d5b10a8162247ace,14,49),(0x1e151c3701a4fc8506,16,43),(0x1f25af352ab82d9af4,17,36),(0x80c106af97bd64bd0,18,24),(0x484b695a418967698,18,48),(0x59df3239a71107442,18,52),(0x17c217ed6da829a456,18,56),(0xa37e1e38f95f13eb2,19,56),(0x33f30938bf61ea9a,20,48),(0x4aa81e3059d083a02,20,56),(0x4d7212839e859c8f64,22,36),(0xa5d6d4c957c05b2a88,24,34),(0x23fba9110ce577d00,24,48),(0x2de0f3b35f3e512b80,24,53),(0x1154c9e92e1951fbc,24,55),(0xe2f879136e0bac99a,24,56),(0x9a32dd9ad152a7198,26,35),(0x4810b2cf84603169a,26,56),(0x14c751c3de3f7b174,28,36),(0x2e0b49ae20a0d51fc8,29,36),(0x30193a113e85974f16,29,48),(0x3a646bdae6dad54c,29,51),(0x1a303e0872841cac1e,29,56),(0x172dbf8bd784b2d40,31,35),(0x48bf51b8f5e541a94,31,49),(0x45e5c7ddd1d725fc2c,32,36),(0xc838325fe61dba9c8,32,51),(0x10eed5ad48aa828a82,32,57),(0x2480978614986f44c8,33,34),(0xe1dfb53973f59f64,33,51),(0x193edd1d868ba288c0,33,53),(0x69609d74e9f36bb66,33,56),(0x1a99218326797f0c90,34,52),(0x81fc6852b45d0ea65a,35,43),(0xedb2667253038f88,36,38),(0x631894720fd65e6,36,42),(0x1efbb0bfce56cb6b1,39,51),(0x19e65504ee08cb6fa,40,51),(0x368faf2b69bcb04fc,40,52),(0x69c758668da69659,40,57),(0x1e9f3a67fe3d3ba97,42,56),(0x14ecebaeb20468f68,43,46),(0x16f7364bb8716f4d34,44,52),(0x253e7adab0070fe103,45,45),(0x1c07d057d0792dc680,45,46),(0x31c6f773ca6a122792,46,47),(0x69400474c396483353,46,49),(0x14b38c5dabd54d1db7,46,54),(0xb88443b4a71f5f6b2,46,57),(0xae304fc5e4185c00d,47,51),(0x214c928e980ad42ffc,47,53),(0x51b52971f7c15593a2,47,55),(0x3f5db9799299f2ae2b,48,49),(0x208d1a9950800ea920,48,53),(0x1522d1d2ee2b1b86a4,49,49),(0x51380bd0c1621432ad,49,56),(0x7f0a8609306a3544,51,51),(0x1b00e0fea02b85a063,51,55),(0x218ae88b8971bb56f,52,53),(0x1e50a21b091fe252e4,55,55),(0x79ed67a091aad8c8d5,57,57)]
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
theorem conclusion : AffineWireTree.Solves t4812 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4812

namespace W113Vega13.C00.N4814
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4814
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4814.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,10033,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,94725,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1350131012f06012c02]⟩,⟨2,71059,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,66897,0x100100121100,[.raw 2 0x37df75f 29 0x12b021e390a3819370f340532053105301e2f0221041d02150c0d4119]⟩,⟨2,18072,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,97076,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x21604,0x110201000110,[.raw 2 0x35fdfd7 16 0x130020136013501330132013102240c]⟩,⟨2,45000,0x110102000110,[.raw 2 0x35dffd7 17 0x13002013902360135013401330223020d]⟩,⟨2,12855,0x1001210111001,[.raw 2 0x1f7757d 16 0x136013501330132013102240c013002]⟩,⟨2,30713,0x1011011200011,[.raw 2 0x1d75ff5 32 0x1af37323201af2e022a0329052802de2402de23461d3216641504d817012b02]⟩,⟨2,0x3d502,0x1001010100120,[.raw 2 0x1f777df 14 0x131020c040133012f012c022408]⟩,⟨2,12730,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201390136012b06]⟩,⟨2,52041,0x1010210101100,[.raw 2 0x1df775f 29 0x1360214390f382d350a34193328310f300f2b3224161d08131e006919]⟩,⟨2,46980,0x101201010011,[.raw 2 0x377ddf5 29 0x14390f382d350a34193328310f300f2b3224161d08131e006919013602]⟩,⟨2,23325,0x1001021111001,[.raw 2 0x1f7d57d 17 0x13902360135013401330223020d013802]⟩,⟨2,30645,0x1100101211001,[.raw 2 0x17ddd7d 14 0x13502240223060131012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4814.length) := [(1089,0,0),(2370,0,1),(2812,0,2),(1425,0,3),(2703,0,4),(3318,0,5),(2693,0,6),(2845,0,7),(3253,0,8),(2467,0,9),(2358,0,10),(2714,0,11),(1339,0,12),(0x62429,0,54),(1281,1,1),(2954,1,2),(3873,1,3),(2759,1,4),(2522,1,5),(2571,1,6),(2467,1,7),(3789,1,8),(2141,1,9),(2774,1,10),(2766,1,11),(2365,1,12),(520,2,2),(3513,2,3),(2529,2,4),(1165,2,5),(3447,2,6),(3691,2,7),(4245,2,8),(2676,2,9),(3994,2,10),(2472,2,11),(1633,2,12),(356,3,3),(2798,3,4),(3058,3,5),(1880,3,6),(2454,3,7),(2299,3,8),(1730,3,9),(3371,3,10),(3403,3,11),(812,3,12),(0x41edc,3,47),(1154,4,4),(3264,4,5),(3480,4,6),(2586,4,7),(2251,4,8),(3214,4,9),(2697,4,10),(2257,4,11),(2766,4,12),(712,5,5),(2833,5,6),(3532,5,7),(2969,5,8),(2942,5,9),(4086,5,10),(3420,5,11),(3352,5,12),(718,6,6),(2714,6,7),(2310,6,8),(2358,6,9),(2489,6,10),(3657,6,11),(3436,6,12),(1197,7,7),(2584,7,8),(2689,7,9),(1731,7,10),(2551,7,11),(2764,7,12),(699,8,8),(2864,8,9),(2031,8,10),(2637,8,11),(3410,8,12),(1279,9,9),(2813,9,10),(3447,9,11),(2609,9,12),(796,10,10),(2102,10,11),(3339,10,12),(644,11,11),(2703,11,12),(185,12,12),(0x1b643c,12,49),(0x15f1e8,12,51),(0x809a9,13,55),(0x131d62,14,34),(0x1f7c33,14,36),(87928,14,46),(0x617d5,14,55),(53807,18,54),(0x33018,22,43),(48635,22,46),(0x13493a,24,34),(71291,24,35),(0x2e815,24,36),(2878,24,40),(0x20bea,24,55),(0x24656,29,51),(13278,32,34),(18340,34,38),(0x44615,34,48),(0x1f9f7,34,51),(0x235e0e,34,52),(0x2ee21,34,57),(0xfc2d0,35,49),(0x6d9e9,35,53),(0x85cd1,35,54),(0x169fbc,36,43),(0x3c868b,36,47),(0x1277b4,36,49),(0x12cac1,36,51),(30317,36,53),(22,38,55),(3931,40,47),(5998,40,48),(788,40,49),(4659,40,52),(45811,40,57),(0x37034,43,55),(0x58a66,44,57),(0x97fe9,46,47),(0xb99b9,46,49),(36463,46,50),(0x791e8,46,53),(0x78898,47,51),(3793,47,55),(0x4b418,48,49),(0xb8fc0,48,51),(0x25833,48,53),(0x514ea,48,55),(97964,48,56),(0x3b6e8,49,51),(0x8ed39,49,55),(17601,49,56),(0x758a4,50,55),(0x21254,51,51),(0x4fc90,51,53),(0x6e8ca,51,55),(0x4477a,51,56),(0xb67fa,52,53),(0x1e8b3,53,53),(0xd0aca,54,54),(0x1892b,55,56),(0x70639,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(12,![5,-9,13,3,-40,24,39,-32,29,22,-19,-39,-24]),(108,![28,-16,-16,-30,-4,-14,4,40,20,-1,-4,2,-30]),(1055,![10,4,26,3,-1,-5,-20,-1,-29,-6,6,40,36]),(656,![5,-7,-30,-14,14,-39,-10,24,24,-14,40,34,-15]),(3087,![4,-21,-5,40,10,-4,-3,-4,24,-2,-7,-1,20]),(481,![4,-30,-40,-16,19,20,12,7,-26,28,5,0,25]),(952,![14,9,30,7,8,0,-23,-10,-24,-1,-12,9,40]),(20,![2,-9,36,31,-39,24,40,-30,9,-1,-12,-6,-5]),(670,![18,-14,2,-40,-8,-5,15,5,11,23,-28,-1,13]),(380,![18,16,16,-3,-9,-40,0,-5,33,-23,13,14,-2]),(317,![31,6,-35,40,-11,-26,28,18,-10,27,16,-19,33])]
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
theorem conclusion : AffineWireTree.Solves t4814 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4814

namespace W113Vega13.C00.N4815
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4815
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4815.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3214c3845a6d5a96,0x110201000110,[.raw 2 0x35fdfd7 16 0x130020136013501330132013102240c]⟩,⟨2,0x9a5a0151c21a43e4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1c50bd18282a95e0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1350131012f06012c02]⟩,⟨2,0x1f9ae2a8c4428eee,0x110102000110,[.raw 2 0x35dffd7 12 0x13002013601340133020c08]⟩,⟨2,0x2e83a22e700e6d1e,0x110101011021,[.raw 2 0x35ddd7d 34 0xf390f382337463314320f2f0196241423062108200a1d0210040d5a1b0131020c04]⟩,⟨2,0x2706a8c53838c3c,0x1110101011021,[.raw 2 0x15ddd7d 23 0xa390a370f330a2f282402210213060d140c1913013102]⟩,⟨2,0x2e02c0d020642322,0x1001210111001,[.raw 2 0x1f7757d 16 0x136013501330132013102240c013002]⟩,⟨2,0x3d370db48800e43c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x46dd8e3859c1e26,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x411619bf1ce08b66,0x1001010100120,[.raw 2 0x1f777df 34 0x131020c040f390f382337463314320f2f0196241423062108200a1d0210040d5a1b]⟩,⟨2,0x123169c15edb9d5a,0x101201010011,[.raw 2 0x377ddf5 25 0x5380f3505330a310530052b0a24061d04190a001915013602]⟩,⟨2,0x241656f913c516be,0x110201010011,[.raw 2 0x35fddf5 16 0x1330132013002240801360135013106]⟩,⟨2,0x11a83ccd026d106,0x110120001110,[.raw 2 0x35dff57 12 0x13801360133060134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4815.length) := [(0x162c5fdbd0eb2d3cc,0,14),(0x455ae5460b99fb3e,2,46),(0x163ea76194b03b298,12,14),(0x8b19a106fbc13340,12,22),(0x6d41dc41e7588bbc,12,31),(0x4a53ec3d530507e,12,40),(0x1d96bc1834be960e,12,42),(0x616b8ef798854ca,13,40),(0xa83959c070504e04,13,51),(0xf122dd8770715bee,13,53),(0x13d8e0baa3770e0e0,13,55),(0x70cc80f2a3826dde,13,56),(0x3aa802e8afa300e8,14,34),(0x12ef6fc2f219a7a68,14,49),(0x304f589774fb000c,14,50),(0x288e85ecd8a493fc,14,53),(0x69b04795e37eb212,14,57),(0x5c285f18f8326852,15,50),(0x94b0c0af0f75d36,16,43),(0x57cb4963b6b8084,17,51),(0x39c1b3b70e3ddf64,18,24),(0x68e0343e2595ee86,18,47),(0x7be762845764fd56,18,52),(0x24d26ca35e653802,19,51),(0xbfb7b707b5caa83c,22,36),(0x3802aebbdd2496c2,22,52),(0x3490e8d07ce982ca,22,54),(0x3d11b2c9af16ac7c,23,52),(0xe7fd75559edd29e,24,40),(0x38156864d87b8bc4,24,46),(0x5b98ca78f5d7190a,24,53),(0x775f520f0f648ae2,24,55),(0x1ad65ddca67f19d4c,24,57),(0x11ecdeb964fa09880,25,43),(0xb589ed90ec89ab02,25,47),(0x43581fdf1f505492,25,51),(0x3d91e76261d622a0,25,52),(0x21422264de1cd400,26,35),(0xf58244d67a368a4,26,36),(0x4f7f88bc08624276,26,43),(0x15b9646d4a5d3780,29,47),(0x3df4acf33acddaea,29,48),(0x291a05ee4ef83cae,29,51),(0xf9799fc6e861778c,29,52),(0x1655d56ec4c7704e,29,55),(0x7b27b0654db474c6,31,50),(0x36ee9de53ebb7574,31,55),(0x37290c80fb848b48,32,34),(0x10206391b1b6af54,32,36),(0x4d79b1c8b28395d4,32,46),(0x4bab1c205bdd2a28,32,49),(0x4feb658083b48e68,32,51),(0x1f2734a6fb67fca88,32,57),(0x38f7cb047919766dc,33,36),(0xc234d16b4c88ae3e,33,51),(0x2b8297baf6e88284,33,53),(0x2ae2212abaf62760,33,55),(0x13154441577029e9e,33,57),(0xd88a07cb639dc08a,34,43),(0x64a8d87fc0096816,36,38),(0xad0faf05378b276,36,40),(0x12c180c05a6ba63d,38,55),(0x16fc04bef8bc671c,39,51),(0x1730b3b54e6ef6a87,46,47),(0xf7e3a8ca5b1dc4eb,46,48),(0x187d21227b2685131,46,49),(0xc6e0d3d3184274e6,46,52),(0x5ee949cfc3f0b728,47,47),(0xb234ff8fe816b633,47,51),(0xca81d48ab5e2a9c6,48,48),(0x1fff651982c40e21,48,57),(0x25f25de911fac22c,49,49),(0x68707f64b39716c8,49,52),(0x1d11f9ac14b7bf76b,49,54),(0x9fa96fae8b2a481d,50,52),(0x10ad910d01718d71,51,51),(0x5b9e8e3547d9b1a1,55,55),(0x23537005a513c72,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4815 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4815

namespace W113Vega13.C00.N4818
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4818
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4818.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x328d1,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,34331,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1350131012f06012c02]⟩,⟨2,21125,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404012c02]⟩,⟨2,4243,0x110101011201,[.raw 2 0x35ddd7d 10 0x1390200040131020c04]⟩,⟨2,0x3473e,0x1001010100120,[.raw 2 0x1f777df 14 0x131020c040133012f012c022408]⟩,⟨2,62436,0x1100101211001,[.raw 2 0x17ddd7d 14 0x13502240223060131012f012c06]⟩,⟨2,6589,0x1001012111001,[.raw 2 0x1f7757d 12 0x13601340133020c08013002]⟩,⟨2,11218,0x1001210111001,[.raw 2 0x1f7757d 16 0x136013501330132013102240c013002]⟩,⟨2,0x26bfa,0x110201000110,[.raw 2 0x35fdfd7 16 0x130020136013501330132013102240c]⟩,⟨2,55021,0x110102000110,[.raw 2 0x35dffd7 12 0x13002013601340133020c08]⟩,⟨2,7695,0x110101000120,[.raw 2 0x35ddfdf 16 0x1300201360233013201310224020c0c]⟩,⟨2,25380,0x1020110101100,[.raw 2 0x1fd775f 10 0x1360201330132013006]⟩,⟨2,52307,0x101201010011,[.raw 2 0x377ddf5 31 0xf372d351433283105303c24041f161d021a06190213020e020d551b013602]⟩,⟨2,54852,0x121001010011,[.raw 2 0x377ddf5 10 0x1330132013006013602]⟩,⟨2,46184,0x1102101011001,[.raw 2 0x17ddd7d 10 0x135020131012f012c06]⟩,⟨2,38005,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4818.length) := [(3799,0,0),(6858,0,1),(6547,0,2),(6903,0,3),(7020,0,4),(7000,0,5),(7164,0,6),(7451,0,7),(7036,0,8),(7090,0,9),(7121,0,10),(6785,0,11),(7091,0,12),(10729,0,40),(0xeae18,0,49),(0xf939d,0,53),(0x7ed42,0,55),(3783,1,1),(7471,1,2),(7259,1,3),(6612,1,4),(6968,1,5),(6920,1,6),(7199,1,7),(7008,1,8),(6698,1,9),(7019,1,10),(7007,1,11),(6293,1,12),(3825,2,2),(7214,2,3),(6741,2,4),(7031,2,5),(6841,2,6),(6866,2,7),(7025,2,8),(6731,2,9),(6922,2,10),(7162,2,11),(6544,2,12),(3644,3,3),(6855,3,4),(7013,3,5),(6985,3,6),(7072,3,7),(7100,3,8),(6720,3,9),(7068,3,10),(7114,3,11),(0x23c22c,3,12),(0x1760eb,3,54),(3689,4,4),(7084,4,5),(7068,4,6),(6773,4,7),(7005,4,8),(7347,4,9),(6953,4,10),(7097,4,11),(7641,4,12),(3580,5,5),(6980,5,6),(6989,5,7),(7028,5,8),(7026,5,9),(6893,5,10),(6947,5,11),(7083,5,12),(3547,6,6),(7055,6,7),(7040,6,8),(7094,6,9),(7079,6,10),(7013,6,11),(7071,6,12),(3747,7,7),(7023,7,8),(6835,7,9),(7154,7,10),(6756,7,11),(6712,7,12),(3555,8,8),(6922,8,9),(7045,8,10),(7023,8,11),(6855,8,12),(3706,9,9),(6957,9,10),(6979,9,11),(7673,9,12),(3614,10,10),(7030,10,11),(6928,10,12),(3647,11,11),(7052,11,12),(0xa5e01,12,12),(0x5261a,12,35),(0x2b206d,12,44),(0x48a7e1,12,54),(0x98424,13,51),(0x127633,14,36),(3662,14,40),(0x1aa94,14,44),(0x283da,16,51),(0x1bf2e,22,54),(0x4de7e,22,55),(23652,24,35),(18142,24,40),(0x1ad47,26,46),(48385,28,55),(0x1747ec,34,52),(0x276db,34,53),(0x1208a1,34,56),(0x21e182,34,57),(0xa0f05,35,36),(0xb2c15,35,49),(0xc1578,35,53),(0x125f93,35,54),(0x26cba,35,55),(0x1b371,36,40),(12661,36,43),(0x114f62,36,45),(0x9689c,36,46),(0x629aa,36,49),(0x1c6291,36,53),(0x13530f,36,54),(0x2a6211,36,55),(0x345079,36,57),(32423,40,49),(47250,40,52),(22910,40,53),(6450,40,55),(16163,40,56),(58698,40,57),(0xd518b,43,54),(0x37814,44,51),(0xc067c,45,49),(0x2ad69,45,51),(0x25d2f,46,47),(0x46484,46,49),(0x47713,46,50),(0x2797d,46,51),(0x207a6,46,52),(0x2aa9c,46,55),(24759,46,56),(0x19590,46,57),(15671,47,55),(0x5c80f,48,49),(0x2584c,48,51),(0x20c19,48,52),(0x4213b,48,56),(0xa0a81,48,57),(0x1b142,49,52),(0x32545,49,54),(98262,50,53),(0x16d6a3,51,53),(0x79bf2,51,54),(0x11ef0b,51,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(14169,![2,0,1,0,1,-1,-2,3,-2,-3,-1,4,2]),(510,![40,-15,-34,-9,0,5,8,31,3,6,4,-23,5]),(953,![40,4,30,4,3,2,-20,0,-24,-26,-3,25,25]),(0x3e1c2,![1,0,-1,0,-1,-3,1,2,0,0,4,0,1]),(1350,![13,1,-14,0,-6,-28,8,20,-3,4,40,3,8]),(1114,![1,24,14,15,-20,-2,-2,13,4,-22,4,-2,-40])]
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
theorem conclusion : AffineWireTree.Solves t4818 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4818

namespace W113Vega13.C00.N4819
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4819
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4819.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x7694f51b65f0445f13cd4,0x1001010111200,[.raw 2 0x1f7757f 8 0x138020130020004]⟩,⟨2,0x5203da362e478665f5702c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404012c02]⟩,⟨2,0x40a35388901a6e4cb1f70e,0x100100210100,[.raw 2 0x37dfddf 16 0x13702013901360133012f012c02060c]⟩,⟨2,0x102cbd2ef59e3f2697e0808,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xbb27d27b731b5f61741776,0x1001010100120,[.raw 2 0x1f777df 14 0x131020c040133012f012c022408]⟩,⟨2,0x2312c02c7ebba3beaee1ba,0x1001210101100,[.raw 2 0x1f7775f 16 0x1360135013106013301320130022408]⟩,⟨2,0x1ea48846f5041f09c76984,0x101001210011,[.raw 2 0x377ddf5 35 0xf39018c3701fa332831052a01290386231021061e281d161c3819161303bd1b013602]⟩,⟨2,0x84544c2a6510eb7b5bc76,0x121001010011,[.raw 2 0x377ddf5 10 0x1330132013006013602]⟩,⟨2,0x8d97741e374b11e5cc3324,0x110201000110,[.raw 2 0x35fdfd7 25 0x130020f390f330532012828240221021d0e18041614002815]⟩,⟨2,0xe3f269beabf8db1bf7c7a,0x110201001110,[.raw 2 0x35fdf57 23 0x12d020f3905370a3505340f321e24021d021b06181e13]⟩,⟨2,0x51b621907d9b48ad01c0d4,0x110102000110,[.raw 2 0x35dffd7 12 0x13002013601340133020c08]⟩,⟨2,0x4796a9a45a87c6e6aa5238,0x1001010110021,[.raw 2 0x1f775fd 29 0x19390a330a320a310a2f0a2b1e24021d041a04190218080d2d19012d02]⟩,⟨2,0x4e0d468b6df5c11bca8ec,0x1001210110001,[.raw 2 0x1f775fd 23 0xf3905370a3505340f321e24021d021b06181e13012d02]⟩,⟨2,0x4b46965d56b4a92c0fe798,0x1001010111201,[.raw 2 0x1f7757d 8 0x138020004013002]⟩,⟨2,0x2d4958ea37cb03625aa132,0x110101010021,[.raw 2 0x35dddfd 16 0x1330132013002240801390138012d06]⟩,⟨2,0x3694621ca370acfa296878,0x110101011021,[.raw 2 0x35ddd7d 14 0x133012f012c0224080131020c04]⟩,⟨2,0xf432e4380bd64b5e8c490,0x1011011200011,[.raw 2 0x1d75ff5 12 0x139012f012c020608012b02]⟩,⟨2,0x146dba1f0610c29c0d2cc8,0x1110101210001,[.raw 2 0x15dddfd 18 0x13501320130022402230a01360133013106]⟩,⟨2,0xd7c314ce4ab2cf76e8f00,0x1010200110,[.raw 2 0x3f77fd7 33 0x131023c393c30412f0a2801822401fa234c2102151c120210020d01f00c01ff19]⟩,⟨2,0x4534c872d20a528bbc2afe,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4819.length) := [(0x1cd09a2d89e136f445f92,3,38),(0x2bac845471522b66e5b8d8,13,13),(0x1529e40b8767a8b43019c8,13,40),(0x1d22b0919bbabc18a03efa6,13,51),(0x12462d8dee82417ccaa1858,13,53),(0x681a0b8d13df70ee022f20,14,14),(0x54cdce0af3171ed21564e4,14,16),(0x5e2093ec06706c7fc45dcc,14,31),(0x28957c1007f000b387fae06,14,57),(0x6a229f2c429b16e2e1f6de,15,43),(0x57d032bd4c90b2cadda3a2,15,54),(0x3d83c8ac78b59d91b45076,16,47),(0x5115a969c2ecfe63f26d6e,17,57),(0x4916690c1a76dea4c05088,18,24),(0x416a572cc34c5a0d49ea20,18,47),(0xd65fdda3296910633cb2ee,18,55),(0xaccc084c8730d4c6c069d2,18,56),(0x84fc224ede3ebb49b695a4,21,55),(0x6caf7f765201c31ee62336,21,57),(0x9637936e5cda33ea5f0aa8,22,36),(0xe839204ab2d8aab4ef444a,22,54),(0xd6c8ca820d9d1f6aad6e36,23,48),(0xb002ca103b79347892aea2,23,51),(0xc09d74973968b16e098900,24,35),(0x2be919fd982839dd15f7e2,24,40),(0x12e8f739aa7d84fffb8d3a4,24,57),(0x208c14d65e9b0e3f6e4ae50,25,47),(0x481cb9ad96ad7fb1b03772,25,51),(0x1ea185e89f0cdcbfce2a18,25,57),(0xe37db4a6255efe110ae4c0,26,43),(0xb75643374c0f1de553e2f6,26,47),(0x1253599554bbe4b282d6582,27,54),(0x289bb69ac84766cf6222c,28,36),(0x2a5c60c23c6d9698390a76,28,46),(0x99ab1e6dfb0f6073605c2a,28,52),(0x2323e2e8e212570e672232,28,54),(0xaec58fea09451c66f5c8,29,40),(0x711593f3d25e195dd5c374,29,46),(0xace59f85cd2b6f441f98c,29,48),(0x43f997e883527633a9f6d6,29,52),(0x375d3cda6ea5831ddb2814,29,53),(0x7ee1f4b3b2e92158fcd04,31,31),(0x553da568d740c743316aaa,31,53),(0xff122662e6f6ff74e03f98,32,43),(0xd099b515f4a793e85e91a8,32,46),(0xa3ed285e52e2d2209b3436,32,47),(0xfcce25eb807240c669c7ca,32,49),(0xe6e662f4b48633b5ba87c,33,40),(0x50da9c8ff40a54bae78fa,33,51),(0xbb518aa5af5739773242b4,33,53),(0xbf78a5a464b8b35f4d8de,36,38),(0x25b8ed6b51b1469717c78b,38,45),(0x301566fd5ae5a1a3bb782e,38,54),(0x1a0136fd34f7de9bb4d2eb,38,57),(0x202f41d797527c9c3ba04,39,47),(0x4a305f02d832116f08f0e,39,48),(0x1369e79cbb15d02b0d7ea1,39,51),(0x30e41eec6c4aee92871f0b,40,47),(0xb0ae1232394d35f7ef059,40,48),(0x7ac9d7156eb6afa230ba8,40,50),(0x45bdd14e8fdec6abe38c0e,40,52),(0x26d54408cc047cff5edebe,40,53),(0x27ebb08053623d056f941,41,53),(0x2ba48cd2468436b197ad1,42,53),(0x96be8e6384784f4146e04,42,55),(0x12c4e39b423b4d9b89ae042,43,43),(0x1e4f373533afcc7a7cb8bc,43,54),(0x112463447ed7e68ef46d7e3,46,46),(0x2642a21b7b2ed8704e12b4e,46,49),(0x4a5c4fdc6a207ff07d38b12,52,57),(0x1eb4cb051466fa5f9bffe01,55,55),(0x70a290156ed07802be1aa7d,56,57)]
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
theorem conclusion : AffineWireTree.Solves t4819 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4819

namespace W113Vega13.C00.N4820
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4820
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4820.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x77a28744ea524d35e10,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3047c142bd886e49518,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1350131012f06012c02]⟩,⟨2,0x144a0e6de929e6ec3b4,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x1d381990c3a116c18e8,0x110101010021,[.raw 2 0x35dddfd 14 0x138020404013601330131020c08]⟩,⟨2,0xe1d9b6c6b3d85d3520,0x110101011021,[.raw 2 0x35ddd7d 29 0xf38143605341e3305310a2f14240221021d020f040d19170131020c04]⟩,⟨2,0x41efffaa7636fb99f0,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201350131012f06]⟩,⟨2,0x1594dd7af0dc82cc8d8,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2005f7c92757ecf9ba8,0x110201000110,[.raw 2 0x35fdfd7 16 0x130020136013501330132013102240c]⟩,⟨2,0x2c245d6733c59dc81a8,0x110102000110,[.raw 2 0x35dffd7 12 0x13002013601340133020c08]⟩,⟨2,0x19b1c37373854780de4,0x1001210111001,[.raw 2 0x1f7757d 16 0x136013501330132013102240c013002]⟩,⟨2,0x1da5cc426a9053b695c,0x1001010110021,[.raw 2 0x1f775fd 14 0x133013201310224020c0a012d02]⟩,⟨2,0xe5f0d09c02665cb7e4,0x1001010100120,[.raw 2 0x1f777df 29 0x131020c040f38143605341e3305310a2f14240221021d020f040d1917]⟩,⟨2,0x110164f6859cac60cc,0x1001200111100,[.raw 2 0x1f7f55f 12 0x1350131012f060138020704]⟩,⟨2,0x12b25a70600178513d8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x17eaa1948c68b3c0040,0x121001010011,[.raw 2 0x377ddf5 10 0x1330132013006013602]⟩,⟨2,0x13241fd9331c5f3693c,0x110101211001,[.raw 2 0x35ddd7d 29 0x3238053605340533052f052b02280a2302211020101a37170131020c04]⟩,⟨2,0x84db2802b815fe26dc,0x112001010011,[.raw 2 0x35fddf5 14 0x133013201300601360135013106]⟩,⟨2,0x443e4d048c64c98924,0x1010100120,[.raw 2 0x3f777df 27 0x131020a380a3605350f330a2f0a24022102190210040d0a0c1417]⟩,⟨2,0x8550dac7bf28dfaa24,0x11011200011,[.raw 2 0x3d75ff5 25 0x14381934053305310a2e021e06160214280a2313012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4820.length) := [(0x8762e09ecf81a4b98c,3,38),(0xf4bec2db59b6a07a9c4,6,49),(0x478a05ff59d908aa958,12,22),(0x9d5b2276da3cd3dbf20,12,26),(0x19739660e3b715ba7a0,13,13),(0xe39608ecb6ed122974,13,40),(0x1c51ac3c2c5af30f818,13,50),(0xd286fc1c8c30c5ac388,13,51),(0x8437e8a9e4ce029a55c,13,56),(0x1b1bf45f812b6ae41f0,14,14),(0x1516f0743ae389b1e80,14,22),(0x78fe7363fe8167b931c,14,53),(0x1efb583475a4ada5244,14,54),(0xb5720663ae52875824,14,55),(0xc52ea2f21899fe75884,14,56),(0x4730cd641d790735ac4,15,54),(0x2e3d458c1c4655d5c74,17,51),(0x384f6d5ae19c5be19a0,18,24),(0x1f20f9637e715f3f638,18,32),(0x95c4a9c968463762d28,18,47),(0x6ded3b5008faa28122c,18,52),(0x1c6f8c518f53123d3ac,18,55),(0x3ed67afe8a1a509bfa4,20,52),(0x25427b145c2b6c28290,22,31),(0x1bdc14fdebd0b035350,22,32),(0x7cdaf26b57694504bbc,22,54),(0x218fd7d5b1a419fa370,23,47),(0x25bd395cc58eb3db508,24,28),(0xadd66be910933ba40,24,39),(0x430e29f3fc685f6d5c,24,40),(0x717794d558db972dcd4,24,48),(0x3efadf1e34dcf881844,24,53),(0x9442c372519699ecf0c,24,56),(0x7b77bd343f014bffca6,25,47),(0x62588d41e8be6164ae0,25,51),(0xa51bdb80024549209b0,26,35),(0xaf9ee223cbc1a17cff0,26,43),(0x2d2496e58921aad0cf0,27,54),(0x69a075619d09e6809f8,29,52),(0x3f6b8eddd4791cf0f9c,30,47),(0x77784838e0d1b92e04,31,54),(0x1a9604bce6267f7b6f8,31,55),(0x11f3b9efd78b7f19c940,32,43),(0x60b50aad49cf06f91cc,32,46),(0x81f283d85d15986882c,32,47),(0xf02f29db0764e02320,32,49),(0x1c5489ea4dbb455a6e7c,32,56),(0x2749086cf10b59bb18,33,40),(0x710ef74b09a00703d40,33,51),(0x1e21cc6654bae07ee98,33,53),(0x109c50ae4aea83cee514,33,56),(0x425c177e2208e29cbf8,36,40),(0x19ea496dfe497716d08,38,54),(0x1dd7f1edc8aa8d5fb1,39,47),(0x4b3cb218390178f76c,39,48),(0x1213098082f77df6800,39,51),(0x44522d4e509042dcfc,40,47),(0x1db2e9fa9cfb7b2b192,40,51),(0x181ed7c4316a4a6b7d4,40,52),(0xddd11c7c14be67b72,42,55),(0x221997378fb5fb6180,43,43),(0x15f19073a52c8b14ede,46,46),(0x1212089959a7b03c65,46,47),(0x72088ceb6f15e19116e,46,48),(0x94023cef856c3eb6d1c,46,49),(0x667631cb5daa9b2f5e4,47,51),(0x3bccd70049e8897f17a,48,49),(0x391d00647d5064f7eb2,48,56),(0x15600385c80189dcec12,49,52),(0x78a87063c18cc0dac60,50,52),(0x1a3d8c2408938cf0f66,52,56),(0x50140104ef3003f1e64,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4820 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4820

namespace W113Vega13.C00.N4825
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4825
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4825.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x88f5b50f0fbfe0cfa64ec,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8eca466e81bb08c1a7afc,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,0x7d39a3238a16e87e4544,0x1001010111201,[.raw 2 0x1f7757d 10 0x1380137013406013002]⟩,⟨2,0x1769c62d2e8b1cd349d7c,0x111021000011,[.raw 2 0x357dff5 6 0x12c02013602]⟩,⟨2,0xb06623b2310597669d3d4,0x110201000110,[.raw 2 0x35fdfd7 10 0x1300201390136012c06]⟩,⟨2,0xccf8184999af0f368ba0,0x1001010200110,[.raw 2 0x1f77fd7 21 0x131020c040538143505330530012806210612140f]⟩,⟨2,0x2e520d5bf445db9109c3c,0x1001010100120,[.raw 2 0x1f777df 14 0x131020c040133012f012c022408]⟩,⟨2,0x2351ec013d14d18f094ec,0x1001010101120,[.raw 2 0x1f7775f 21 0x13801370131012e0203020b013301320130022408]⟩,⟨2,0x901589321a98eecd4c880,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1ac134c147a9061c5b7b8,0x110101211001,[.raw 2 0x35ddd7d 21 0x538143505330530012806210612140f0131020c04]⟩,⟨2,0x61a1ffcb16f44b0173fc,0x1010110100120,[.raw 2 0x1dd77df 31 0x323801e1353230032a022902ac240a1d1e183214140d02de0c02de17013302]⟩,⟨2,0x18a4767361e8248fa33b4,0x1001010110021,[.raw 2 0x1f775fd 14 0x133013201310224020c0a012d02]⟩,⟨2,0x1ec5c18eeee85200b6e28,0x1002100111001,[.raw 2 0x1fdf57d 10 0x1390201370134013006]⟩,⟨2,0x281183bfe0b9d7ae85a3c,0x1001200111001,[.raw 2 0x1f7f57d 10 0x1390201360130012c06]⟩,⟨2,0x35ea39073a2cfcbb229a0,0x101001021011,[.raw 2 0x377df75 10 0x1330201360132013006]⟩,⟨2,0x200c17d33934f4bb6cf4,0x1021110001,[.raw 2 0x3f7d5fd 8 0x134020137022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4825.length) := [(0x32a415615e9cd1c7926d0,3,15),(0xde7644f23702d3cd73070,3,16),(0x7fbca033c0130072655e4,3,40),(0x44b5d802d24bd22ff7b710,12,13),(0x3b33f2f7421eb5a779024,12,38),(0xcc6bb042ed85ef60f044,13,40),(0x13007cff246ab98064307c,13,51),(0x669d3f31781fa042a7690,14,14),(0x25ba2959e881b93b760b8,14,31),(0x1620298c9f6cd7c6a92e4,14,40),(0x178e304799033ccabaf87c,14,49),(0x25b092364200381fc25b4,14,55),(0x8c4e99c6e80954117d7e8,14,57),(0x4cc805c8cc69a6848bc60,16,47),(0x13411493101d3c4db1cda0,16,56),(0xb7b9d07c3529e649a6228,17,46),(0x30d4f57fe99a8143b43fc,17,48),(0x868a9bfd23a0f1ee509c,18,47),(0x93851438435ec93cffb60,19,51),(0x3ffb5db18d319415863b4,22,56),(0x104e2c52322c5d0a97e918,23,48),(0x553f391880d60af1bd90,24,35),(0xa9923035dbc46fd11fa8,24,40),(0x2cf6c9cc838a416b34354,24,44),(0x4a8450abe7de7f3b5e028,24,46),(0x2a338ca379fcc9ec80484,24,53),(0x1715ea8437d4a68665e378,24,57),(0x78ddcf136a40f729c06b6,25,48),(0xbe61869c1c6fce4dee698,25,53),(0xd7d028afe668a7b6bcb64,25,57),(0x17b581d8bfed6cb9bc654c,28,48),(0x21fe09b9af046a9c741bf0,29,36),(0x47c061589ce5e9e4381e0,29,46),(0x6f5cf454c46fd0d78c18,29,48),(0x106ec50ee8551cd4efeb48,30,53),(0x7dcc57c8dad32c1e543cc,31,55),(0x1355025b817d7be29cca0c,32,43),(0x30145361b61fd5005fbf0,32,48),(0xe2d45dd91824b44bf0ae8,32,51),(0x524adad96ac4d4d8e2814,32,53),(0x145d8d7be0bbf28bb9e48,33,57),(0x4a0b48bf26059c45b731ac,34,56),(0x748ee1ad35b6a28c74dd0,36,38),(0x27ea37c686881eb75d5378,36,47),(0x22895d6aaaf5be8aa746,38,40),(0x7d881041fc40e9c3dc2c,38,46),(0x5a0de657f7a44b512494e,38,53),(0x5b97404eca4315f84d25e,38,57),(0xd4d3989867305ce49963,39,48),(0xbef5a04c96f9d63551ca,39,51),(0x1bd50f134615a5f2ea0e,40,47),(0xb53a3d269bd0e817a216,40,51),(0x38d0a3ea6c193fe45b77a,40,52),(0x5ce1e7878ab00c0a1d2,40,54),(0x3cff80aeee9d20c1b534,41,51),(0x16f6faafc76e1a1c4ec90,41,53),(0x11dc99fae2c42f4ece7a,42,48),(0xc144c467caef5d779170,42,56),(0xf6debd3146efc643faf00,43,43),(0x10707bcb29c06165632ec8,43,45),(0xe98b2478a26981c475224,46,47),(0xa507d15100d517aa3a603,46,48),(0x26125ef904daa8c5565972,46,49),(0x2a7813dafe52e7800ee8a0,46,51),(0x193d3da3e227653b6c54c6,46,55),(0x2ed3dfbdd917d7b6fda420,47,51),(0x1953298c56b471ccbea08,47,57),(0x578bacc5397bb303c1f8c,48,52),(0x48e9c22730da008db513a,49,49),(0x4abbf89355214cf127316,51,51),(0x7f8965faf1bec5f52c454,52,53),(0x4c7f3d6add190ff5cb112c,52,57),(0x4fdc3bebda9096ef75720,53,53),(0xb5fe8fa9e037eca5377b0,55,55),(0x3ba140fa1b18dc3aae94,55,56),(0x2e4d7c53e1be8911068caa,56,57)]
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
theorem conclusion : AffineWireTree.Solves t4825 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4825

namespace W113Vega13.C00.N4826
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4826
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4826.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x20551,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,50059,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,94471,0x110101000120,[.raw 2 0x35ddfdf 21 0x1300201380137023302320131012e042402030211]⟩,⟨2,87104,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201380137013406]⟩,⟨2,5659,0x1010110100120,[.raw 2 0x1dd77df 31 0x323801e1353230032a022902ac240a1d1e183214140d02de0c02de17013302]⟩,⟨2,40206,0x1010110120100,[.raw 2 0x1dd77df 10 0x1360132013006013302]⟩,⟨2,46907,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,7468,0x111021000011,[.raw 2 0x357dff5 6 0x12c02013602]⟩,⟨2,56321,0x110101211001,[.raw 2 0x35ddd7d 21 0x538143505330530012806210612140f0131020c04]⟩,⟨2,19611,0x1000110121100,[.raw 2 0x1fd775f 10 0x1360201330132013006]⟩,⟨2,0x208f5,0x1001010100120,[.raw 2 0x1f777df 14 0x131020c040133012f012c022408]⟩,⟨2,70463,0x1001010101120,[.raw 2 0x1f7775f 21 0x13801370131012e0203020b013301320130022408]⟩,⟨2,30818,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,85554,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,1328,0x111001020011,[.raw 2 0x357dff5 10 0x1330132013006013602]⟩,⟨2,25651,0x101101211000,[.raw 2 0x375dd7f 29 0x5380f330a310f30052f052e052b012802180f1301380135012c020c08]⟩,⟨2,14040,0x101101011021,[.raw 2 0x375dd7d 21 0xa330a24011d011b0118011401120a0f0135020c04]⟩,⟨2,68709,0x101101211001,[.raw 2 0x375dd7d 32 0xf341e3319312d2b0a1f021e1e1c081b021a0c1706131e1201a5190135020c04]⟩,⟨2,20068,0x1010010200111,[.raw 2 0x1df7fd5 29 0x1380135012c020c0805380f330a310f30052f052e052b012802180f13]⟩,⟨2,9770,0x1110120001110,[.raw 2 0x15dff57 8 0x137022404013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4826.length) := [(337,0,0),(1998,0,1),(1712,0,2),(1517,0,3),(1977,0,4),(2774,0,5),(1649,0,6),(1385,0,7),(1576,0,8),(2340,0,9),(1499,0,10),(1780,0,11),(1112,0,12),(766,1,1),(1018,1,2),(1081,1,3),(1741,1,4),(2350,1,5),(1103,1,6),(3177,1,7),(1436,1,8),(2214,1,9),(2969,1,10),(1388,1,11),(1158,1,12),(643,2,2),(2721,2,3),(1956,2,4),(2114,2,5),(2816,2,6),(1371,2,7),(2283,2,8),(2230,2,9),(1169,2,10),(2699,2,11),(2253,2,12),(1420,3,3),(2163,3,4),(1936,3,5),(1428,3,6),(1286,3,7),(3301,3,8),(498,3,9),(2350,3,10),(1838,3,11),(0x6d1e2,3,12),(0x41987,3,34),(0x19ae48,3,43),(0x39367,3,49),(0x8cb08,3,50),(0x8d33d,3,55),(1065,4,4),(1666,4,5),(545,4,6),(2631,4,7),(2152,4,8),(1417,4,9),(3628,4,10),(1132,4,11),(2287,4,12),(519,5,5),(3030,5,6),(1559,5,7),(1556,5,8),(2001,5,9),(759,5,10),(2447,5,11),(2337,5,12),(1118,6,6),(1937,6,7),(1852,6,8),(1496,6,9),(1792,6,10),(2017,6,11),(2138,6,12),(646,7,7),(1194,7,8),(2657,7,9),(710,7,10),(1800,7,11),(750,7,12),(1255,8,8),(1616,8,9),(2305,8,10),(2227,8,11),(3040,8,12),(672,9,9),(2065,9,10),(1237,9,11),(1027,9,12),(31611,9,40),(491,10,10),(2063,10,11),(993,10,12),(813,11,11),(2495,11,12),(662,12,12),(0x97545,12,24),(0x292e89,12,51),(0x50181,12,52),(0x1f7a97,12,56),(0x366ad,14,36),(21587,14,40),(58176,18,56),(0x73a05,18,57),(67341,22,24),(0x55ca7,22,57),(0x91c08,24,34),(20626,24,40),(72581,24,44),(0x4074a,24,46),(0x1f4a2,24,48),(48964,24,51),(0x4976f,24,53),(2921,28,40),(11451,29,40),(0x1f463,29,51),(0x2cc18,29,57),(30866,31,48),(1253,32,40),(0xaf96f,34,52),(0x46feb7,34,56),(0x1afe39,34,57),(0x27cd8,36,38),(0x1be171,36,47),(0x555c4,36,48),(0x124692,36,51),(0x54b26,36,52),(0x203fe2,36,57),(24919,40,43),(24662,40,47),(372,40,48),(53396,40,51),(14318,40,56),(0x40e60,43,45),(0x7bffa,43,56),(0x3ac04,44,57),(38249,46,47),(0x8248a,46,50),(0x6d715,46,55),(0x8fb24,46,56),(0x2d035,48,56),(0x85f54,48,57),(0xcc21d,53,55),(71593,55,56),(0x2bbca,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(29,![12,20,-19,6,36,-36,-36,17,6,-4,40,-22,0]),(260,![40,-11,18,13,-24,-13,6,17,11,-16,11,11,-15]),(597,![37,13,-6,-2,15,-40,2,14,8,-15,10,-8,11]),(1549,![8,-12,1,-19,-13,-1,22,-11,40,-7,5,-6,-40]),(269,![5,20,-23,-38,5,11,15,-3,-14,26,-20,-40,4]),(62731,![0,1,-1,1,2,-2,2,-2,0,1,-4,3,-2]),(406,![1,13,-10,11,22,-18,17,-24,-4,8,-40,32,-15]),(919,![7,-27,-40,8,4,4,13,18,-3,20,15,15,-1]),(68760,![4,1,0,3,1,-4,-3,4,-1,-2,3,1,-1]),(706,![10,-9,21,-1,-20,9,-11,16,-16,6,3,-1,40]),(611,![9,27,-21,-38,-7,-1,1,24,-40,32,-4,-11,-21]),(1400,![34,6,0,-13,6,-40,13,-8,21,-11,19,15,-10]),(480,![18,21,-5,8,-8,-21,-6,20,-40,30,23,-4,38]),(490,![8,-26,19,-8,-19,16,-27,29,10,-30,40,-8,8]),(533,![17,2,40,35,5,-4,-10,-28,10,-17,-20,-4,36])]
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
theorem conclusion : AffineWireTree.Solves t4826 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4826

namespace W113Vega13.C00.N4830
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4830
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4830.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3c773156d0c843661aa,0x110102000110,[.raw 2 0x35dffd7 10 0x130020134020c020306]⟩,⟨2,0x8ec93169aaea57829ae,0x110101000120,[.raw 2 0x35ddfdf 25 0x130020a3b233314320531052f0f2e32240a22061804161e15]⟩,⟨2,0x2feaa1b4d8ac76a7a0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x577b3ff57fc4cce0848,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x18ae6207712c3a48eb4,0x110101211001,[.raw 2 0x35ddd7d 29 0x5350a330530052f012828241e2304210220061c140028170131020c04]⟩,⟨2,0x347432c2083f2ab110,0x1001010101120,[.raw 2 0x1f7775f 16 0x131020c020306013301320130022408]⟩,⟨2,0x24605a3257773cbefc2,0x110101011021,[.raw 2 0x35ddd7d 14 0x133012f012c0224080131020c04]⟩,⟨2,0x2db0ac1afc63c07332,0x1110101211001,[.raw 2 0x15ddd7d 33 0x413b19336430642f07286e240182231021041d1a1904162212320001b91b013102]⟩,⟨2,0x679291682b747a1da72,0x1001010200110,[.raw 2 0x1f77fd7 29 0x131020c0405350a330530052f012828241e2304210220061c14002817]⟩,⟨2,0x1710f36bee10ceac7de,0x1001010200111,[.raw 2 0x1f77fd5 27 0x131020c0200060a350f330a300a2f052e052b01280a2402201413]⟩,⟨2,0x18715aa241d522d4f6c,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02012f012e012c020008]⟩,⟨2,0x1cb702ad845c0703188,0x1010200110,[.raw 2 0x3f77fd7 33 0x13102413b19336430642f07286e240182231021041d1a1904162212320001b91b]⟩,⟨2,0x1f1ad24723df74b7022,0x111001020011,[.raw 2 0x357dff5 10 0x1330132013006013602]⟩,⟨2,0x1ca24afaec903a34024,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x7b0bf6bb7dde5711e6,0x1000110121100,[.raw 2 0x1fd775f 10 0x1360201330132013006]⟩,⟨2,0xf984eaa6cb2997a58,0x1110120001110,[.raw 2 0x15dff57 8 0x137022404013402]⟩,⟨2,0x106f20c22cf382209fc,0x111021000011,[.raw 2 0x357dff5 6 0x12c02013602]⟩,⟨2,0x136858cc984c5619514,0x1101101210001,[.raw 2 0x175ddfd 27 0x534053205310530052b0a24021d0612020e140c0f150135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4830.length) := [(0x928d55529c4316cb2a6,0,40),(0x1c1df4f6455df7cfc7a8,3,47),(0x33e6550660dd9ff6a934,3,55),(0x18232ae963d5d6e0d238,3,56),(0x212b740ea736a6b6e4c,12,25),(0x2019a2962e8e97de69a,12,40),(0x2606e5b45a35d4467e56,12,46),(0x35be045359c994405dbe,12,51),(0x98461c2f9168a9515d6,13,51),(0x728227b0012d86d8d8e,13,59),(0x4ae8c01613b818826c,14,18),(0x65f39187dfacaa6d488,14,29),(0x991d40adc276192cb04,14,34),(0x4009f96d03bea5600e60,14,36),(0x989b85569002d2a8,14,40),(0xbfec465a195c5d37f6c,14,59),(0x27cdf9537199cf2c3e4,18,24),(0xb957c30b4271532704c,18,43),(0x1f2b3442c339fe5688a,18,47),(0x9e59d328504301f946,18,52),(0x13c4fe825342f944532,18,58),(0x1b5f4f3634353e48916,22,43),(0x3b6e4e0399232bf2692,22,48),(0x39ffc6faa898bfabda0,22,53),(0x250336f12c1b9ac1a4,23,29),(0x4aed94cb9ed8d319fe,23,40),(0xec3f38b076cdaaa9e6c,23,56),(0x42b5c29056bdbd9ab9c,24,34),(0x17693fbf9e8781ed88d0,24,36),(0x3bd575bcaa3c83c06c2,24,46),(0x83ed0a251d2fa47adbe,24,48),(0x445d3c4ff20949ea2d2,24,53),(0xdc39c39b0d0d77bb876,24,56),(0xa9d891d466fd9631680,26,59),(0x3d012d5c14bdbf5c57c,29,52),(0xa87ec7579c626da4d82,29,58),(0x2065ad02ce7cf1f7ffe,29,59),(0x3f8bd996668c0d83bc2,31,48),(0x68c30bfa762413ce72c,32,59),(0x3d1da5e92cada1bfef9a,34,52),(0x49112145f5f257b007f6,34,58),(0x8ba84157bc5295c172,36,38),(0x39d2699152c00fe0f67c,36,43),(0x56fd0df029c4b2f4b30,36,50),(0x23f70c909f815a20e59e,36,52),(0x73fc2aa23130bb5196cc,36,58),(0x1a78edd96b9babe878,38,59),(0x123c6dcdd962d49c8f,40,40),(0x15b5234c252398ad258,40,47),(0x2723a16ed5784a7ca1a,40,48),(0x18c299b2512f92318,40,50),(0x100031f09aef94c6c6d,40,52),(0x3c57c478833cd7d5b89,40,58),(0xb96b2d41d108f44b4b,42,48),(0xf963ace6401e259d52a,43,43),(0x6a6eddcf6e9bd9b60f7,43,47),(0xe164bca12df5b912fb7,43,53),(0x125b5e2cb12b19ae3d3a,43,59),(0x664107a43b4b0430fb,45,47),(0x26ae6a81c1c2df2f0ad8,46,50),(0x12ab7de3655151feb9f7,46,51),(0x4961a90296bbec787bd,47,53),(0x4d23a5499ef62089223,47,59),(0x2ecb8901a145fe42c7cc,48,48),(0x98ce84d05a0f42cf829,49,59),(0x51f092387337401da6d,50,51),(0x9f773e329d2bd6b7b2a,50,59),(0xb11f89497e8e10f1fb6,51,51),(0x1232bc9d945a2fc43274,51,52),(0xe94fa34a96681db163c,51,56),(0xfee4e3f4c9e40492611,51,58),(0x19f8fa6efd186fd2c2a5,56,56),(0x1078b89f96e7108cbf7b,57,59),(0x444c82192915947d619,58,59)]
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
theorem conclusion : AffineWireTree.Solves t4830 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4830

namespace W113Vega13.C00.N4831
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4831
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4831.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,43863,0x110101011201,[.raw 2 0x35ddd7d 10 0x13a0200040131020c04]⟩,⟨2,60956,0x110101000120,[.raw 2 0x35ddfdf 16 0x130020133013201310224020c02030c]⟩,⟨2,57709,0x110102000110,[.raw 2 0x35dffd7 10 0x130020134020c020306]⟩,⟨2,0x20be8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,49847,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,38145,0x110101011021,[.raw 2 0x35ddd7d 14 0x133012f012c0224080131020c04]⟩,⟨2,5340,0x1110210001111,[.raw 2 0x15f7f55 10 0x1390224020306013b02]⟩,⟨2,0x22154,0x1001010100120,[.raw 2 0x1f777df 14 0x131020c040133012f012c022408]⟩,⟨2,34773,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,79943,0x1201110000,[.raw 2 0x3f7d5ff 10 0x13b0201390224020306]⟩,⟨2,57555,0x111001020011,[.raw 2 0x357dff5 10 0x1330132013006013602]⟩,⟨2,94752,0x1101210000,[.raw 2 0x3f5ddff 12 0x13b02013902240223020308]⟩,⟨2,13130,0x1112010001111,[.raw 2 0x15f7f55 8 0x139020304013b02]⟩,⟨2,42860,0x1000110121100,[.raw 2 0x1fd775f 10 0x1360201330132013006]⟩,⟨2,60539,0x1001010101120,[.raw 2 0x1f7775f 16 0x131020c020306013301320130022408]⟩,⟨2,76157,0x1112010000111,[.raw 2 0x15f7fd5 8 0x13902013b020304]⟩,⟨2,10708,0x111021000011,[.raw 2 0x357dff5 6 0x12c02013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4831.length) := [(1588,0,0),(3175,0,1),(3133,0,2),(0x58662,0,3),(3270,0,4),(3479,0,5),(3275,0,6),(3246,0,7),(3265,0,8),(3282,0,9),(2960,0,10),(3010,0,11),(0x49c322,0,12),(0x10cb59,0,36),(78964,0,40),(0x1b570,0,43),(0xe9fe0,0,55),(0x126879,0,57),(1578,1,1),(3212,1,2),(3281,1,3),(3273,1,4),(3270,1,5),(3236,1,6),(3331,1,7),(3261,1,8),(3272,1,9),(3201,1,10),(3165,1,11),(3285,1,12),(1752,2,2),(3341,2,3),(3161,2,4),(3462,2,5),(3056,2,6),(3353,2,7),(3241,2,8),(3174,2,9),(2963,2,10),(3047,2,11),(3300,2,12),(0x29b909,2,36),(0xfc4dc,3,3),(3167,3,4),(3561,3,5),(2942,3,6),(3500,3,7),(3108,3,8),(3122,3,9),(2966,3,10),(2999,3,11),(0x1147c5,3,12),(0x457e8,3,24),(0x39e41,3,50),(0x10599d,3,54),(0xfa1c3,3,55),(1646,4,4),(3076,4,5),(3356,4,6),(3162,4,7),(3256,4,8),(3253,4,9),(3358,4,10),(3339,4,11),(3183,4,12),(1724,5,5),(2833,5,6),(3539,5,7),(3029,5,8),(3063,5,9),(3265,5,10),(3308,5,11),(3379,5,12),(1760,6,6),(2993,6,7),(3349,6,8),(3319,6,9),(3691,6,10),(3601,6,11),(3084,6,12),(1725,7,7),(3120,7,8),(3133,7,9),(2924,7,10),(2978,7,11),(3367,7,12),(1631,8,8),(3257,8,9),(3453,8,10),(3430,8,11),(3155,8,12),(1625,9,9),(3466,9,10),(3430,9,11),(3180,9,12),(1460,10,10),(2972,10,11),(3126,10,12),(1506,11,11),(3178,11,12),(0x49da38,12,12),(0x4762e,12,22),(0x45b67,12,24),(0x11a767,12,34),(0x30e704,12,43),(0x81daa,12,50),(0x1a774a,12,51),(0x14190a,12,57),(0x3bdfb,13,36),(9511,14,22),(0x5bc95,14,55),(5603,14,57),(0x42cf4,18,53),(0x819a0,22,43),(0x661ab,22,53),(0x91a00,24,35),(29592,24,36),(24407,24,40),(0x4e8fa,24,46),(52289,24,53),(38661,26,36),(6699,29,40),(0x26d38,29,51),(0x742ec,33,36),(4147,33,40),(0x36be8,34,43),(0xa089f,34,53),(0x49a32,34,54),(90496,34,58),(0xf43b2,35,57),(0x88bff,36,43),(0x54bb9,36,51),(0x110976,36,52),(0x15df00,36,54),(0x274985,36,57),(0x3de32a,36,58),(29248,40,47),(25811,40,51),(20930,40,52),(6492,40,53),(1871,40,59),(0x1071ca,43,43),(98133,43,47),(0x9cf46,43,49),(0x30123,46,47),(50722,46,50),(66081,47,51),(0xdbe00,50,51),(0xd1f2c,51,51),(0x34ea4,51,55),(0x38d4a,51,57),(0x59e8f,51,58),(78675,53,55),(0x102408,53,57),(0x5d081,55,58),(0x3a468,56,58),(0x589ec,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(305,![9,-37,40,-27,-25,36,-4,-28,6,6,-7,25,-5]),(1484,![22,2,9,8,-4,-18,-18,11,-10,-10,40,34,1]),(359,![14,-3,14,38,-11,38,-40,36,-15,-15,-22,-18,21])]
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
theorem conclusion : AffineWireTree.Solves t4831 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4831

namespace W113Vega13.C00.N4832
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4832.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x402e1f4aa355cd6b9b82,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02012f012e012c020008]⟩,⟨2,0x172753b90ca1061b2ddd8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x25082686afc776512198,0x1001010100120,[.raw 2 0x1f777df 14 0x131020c040133012f012c022408]⟩,⟨2,0x51ff8ac649bc67fcbad8,0x1001010200110,[.raw 2 0x1f77fd7 29 0x131020c0405350a330530052f012828241e2304210220061c14002817]⟩,⟨2,0x21a235ef225db3d8007cc,0x110201000110,[.raw 2 0x35fdfd7 27 0x13002193a0f3305320a2f012814240221041f021d0e1814002817]⟩,⟨2,0x57ebefb27dadd6190b80,0x1001010111021,[.raw 2 0x1f7757d 29 0x323a23360f3537330532142f01280421021f041a0614060d4119013002]⟩,⟨2,0x2cc466a3ffa93d048e18,0x1001010101120,[.raw 2 0x1f7775f 16 0x131020c020306013301320130022408]⟩,⟨2,0xb737e8283a0d8b580336,0x1001010200111,[.raw 2 0x1f77fd5 25 0x13a0202040a350f330a300a2f052e052b01280a2402201413]⟩,⟨2,0x95f473e36ce4364cb526,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,0x3404c1c82c6e69a0dd38,0x1000110121100,[.raw 2 0x1fd775f 10 0x1360201330132013006]⟩,⟨2,0x83dd6f36e8de4751b31c,0x1001010110021,[.raw 2 0x1f775fd 27 0x1e3a0f36053505330532052f0a2b061d041a0419060d2d17012d02]⟩,⟨2,0x9d76055cdb0098ab502e,0x110101011021,[.raw 2 0x35ddd7d 14 0x133012f012c0224080131020c04]⟩,⟨2,0x4d02ed0efce776307f2c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xc80029a7fe184e953180,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4832.length) := [(0x15fd2f5437ca9a3e9de60,0,24),(0x1c9865c228e70ea52f7c4,3,22),(0x47c67b9494a24ca7710e,3,40),(0x4c1668382e4d66650aaec,12,13),(0xf61c2b9e0a5d047469c,13,40),(0x6be1cec7cdef7dbb3f22,13,47),(0x30964627997e63589a80a,13,51),(0x7e7389d02f5e9cb5a9d4,14,29),(0x59114b4d06004b7af9dfc,14,36),(0x12e6541730941d9a3954,14,40),(0x8407c52be3943224808e,14,47),(0x3df9ea89744f0f8e9fd96,14,55),(0x987dfd4b1bbd577d9cf4c,14,58),(0x216e539a245fcfc5cdbcc,16,47),(0xe1d9b60f5b4e98cffe4a,16,51),(0xad3f757ee01836283510,17,43),(0x136304c83b4f409ccbac,17,53),(0x20d2dee14a9bd6482f022,17,58),(0x87c8cb8543c0f3c8082c,18,24),(0xe611624f07d82624d1dc,18,51),(0xb2ec01329bae47ef8ee,18,53),(0x97128529d0c6bf1a004,22,31),(0x6b56383a6dac6bf02800,22,53),(0x194e070d184f2854fb806,22,54),(0x36b3c52e4bee31d87748,23,29),(0x1a459662a91decbfe950e,23,48),(0x1a05d11f0fa0b252fcfc,23,55),(0x4c42ca2bacf6bd800698,24,31),(0x48ac9fb94fd8b1b140a4,24,40),(0x321361f4b5b68fcbf01a0,24,58),(0x4875b8179182a538a6e94,25,47),(0x92f90e333474fe430b0a,25,48),(0x5f6f851cfe7647439964,26,58),(0x1012a55c60461d308b55c,27,48),(0xc6d82aaa55d72c431ffc,29,36),(0xd8323b31fbfde270be90,29,51),(0x43de4b0fe8a28b0b3b6c,31,31),(0xd626a47583b303cb0ba,31,40),(0x42e5a096b947d6ea2ad6,31,45),(0x272d97af561a0e2084fa,31,47),(0x187ef96fe8226fdf13592,31,55),(0x18e8b7cb5bf0f435700d0,31,57),(0x100ed18ad96c86b072176,32,43),(0x7812737426bd68bf127e,32,45),(0x2189f9b62ba400c844b08,32,58),(0x12a9f26bbecb10db4020,33,40),(0x637387e43280d904842,33,55),(0x64b233be94d3512fbd2ee,35,43),(0x1c1bd9f8da86bd0c8d92,36,38),(0x1236a0544009f51d3c9,38,40),(0x5013fb90255f8688ce30,38,45),(0x228fb8b971c4a85dc36d,38,47),(0x128cd600571b5bfcb32,38,48),(0xb9eac637037e50acf2f,39,45),(0x214969e3e8e2608ab40a,39,47),(0x80bebdf950bd715b191,39,53),(0x2a897f797236dee590d,40,40),(0x4b7d08ef1fa031e8a1ff,40,47),(0x9ff426c792c8de9750b5,40,52),(0x16044b2f9aa3e8f48fba,40,56),(0x3634f11f2a0c24590904f,43,43),(0x4f143c6be008055a30243,43,47),(0x2ce8e57d4e8d040fbd152,43,54),(0x96c2de8088f49ca80822,45,51),(0x11cc573cda4ff28908ec2,45,52),(0x28c73c58da000323a962,45,56),(0xed91aeeb6460426ca1cb,46,48),(0x3008264df5bcb6fb75c3b,46,49),(0x58fbfef59ef95855a5dfe,46,51),(0x42e76938123f0b06793c3,46,56),(0x65e7945bfc147247e88c,47,56),(0x2dfb9cc46ec6c793a793e,48,48),(0x591c75de0e8d3c67bffa,48,52),(0x32ebd39cebb4452b6a2c1,49,53),(0x7e8c8eb93827d3e7a3c37,52,58),(0x1ba669fdbed412c181d68,53,58),(0x4a70331ed8f8019c14412,54,58)]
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
theorem conclusion : AffineWireTree.Solves t4832 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4832

namespace W113Vega13.C00.N4833
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4833
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4833.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3205a3a8e75c1899b4e,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,0x2381401dca582896ee0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x15a01ab4f96d53b4f48,0x110101000120,[.raw 2 0x35ddfdf 16 0x130020133013201310224020c02030c]⟩,⟨2,0xd714e7f2358cb24174,0x110102000110,[.raw 2 0x35dffd7 10 0x130020134020c020306]⟩,⟨2,0x26078554bc647f5f5d0,0x110101011021,[.raw 2 0x35ddd7d 14 0x133012f012c0224080131020c04]⟩,⟨2,0x90636e3adfb22008a3,0x1001010200110,[.raw 2 0x1f77fd7 25 0x131020c0405390a35053001280a230a22082104120a001913]⟩,⟨2,0x5bc7c76844f1b2bcb1,0x1001010200111,[.raw 2 0x1f77fd5 34 0x131020c0200067839413569335a30412f192b0a2850232c20161d2610100d02c019]⟩,⟨2,0x2ab79bda3a0019487a,0x1001010100120,[.raw 2 0x1f777df 14 0x131020c040133012f012c022408]⟩,⟨2,0x1767f2be01bf2019d14,0x1001010101120,[.raw 2 0x1f7775f 16 0x131020c020306013301320130022408]⟩,⟨2,0xc35ff1ec88e4e1d3bc,0x111021000011,[.raw 2 0x357dff5 6 0x12c02013602]⟩,⟨2,0x62f1da379d4cae6e74,0x1000110121100,[.raw 2 0x1fd775f 10 0x1360201330132013006]⟩,⟨2,0x11d35ffb3d2daae3454,0x111001020011,[.raw 2 0x357dff5 10 0x1330132013006013602]⟩,⟨2,0x3d83097f37979cd50c,0x1011010200111,[.raw 2 0x1d77fd5 29 0xa350a3205310a2f012a041d061a0816040e0a0c0a0032170139020b04]⟩,⟨2,0xca73159bfeb9a27c2,0x111012000111,[.raw 2 0x3577fd5 27 0x5370a3405310a2c052b04210220041b0216080e23150139020c04]⟩,⟨2,0x92195f6d04ab08d608,0x1111010002110,[.raw 2 0x1577fd7 8 0x137020139020004]⟩,⟨2,0x140f988e2d44319edd,0x1111010200110,[.raw 2 0x1577fd7 38 0x233802ed3701d73501b9322830282e01962b082a6e2348131c110e0f160e03fe1b0139020004]⟩,⟨2,0x44414033e1cf078c1c,0x1111010002111,[.raw 2 0x1577fd5 8 0x137020004013902]⟩,⟨2,0xa176619c228d68789f,0x1111010200111,[.raw 2 0x1577fd5 17 0x192b012a0a220a16020e0a0d1e0d013902]⟩,⟨2,0x4f17b4bcf5be0c98a6,0x1101211001,[.raw 2 0x3f5dd7d 14 0x13902090200060135020c020b06]⟩,⟨2,0x6b45af8ea3abe8808,0x1000110101120,[.raw 2 0x1fd775f 16 0x1310224020c02030801330132013006]⟩,⟨2,0x100468b9d7842889372,0x101101211000,[.raw 2 0x375dd7f 40 0x1c83901e13301c83101c82b1028082701260a1e501d0a1c0a180a135011058a1b0135020c020006]⟩,⟨2,0xdd4cc1c2a111dad6d8,0x1101101210001,[.raw 2 0x175ddfd 27 0x534053205310530052b0a24021d0612020e140c0f150135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4833.length) := [(0x539396738d4f9d4e0dc,12,13),(0x8f477678767fffd661c,12,24),(0xdfe59ea9926b9b84d08,12,26),(0x600171e0cc0645789a8,12,47),(0x135410ff0fd180fdffec,12,51),(0x61e5fd7d27bfd766dd8,13,51),(0x553150e139fa0018410,14,18),(0x15ab8b76e0e57461c58,14,22),(0x5f72922fac9454900a0,14,34),(0xe4a9fbe80d0d2375a20,14,36),(0x32c06a020d51745e1c,14,40),(0x3c03b093968b1a2cd0,14,42),(0x16f8072e5c2d459d6e4,14,48),(0x345d5b9d37c62133960,14,49),(0x2fe76fd990231a8a1a0,14,56),(0x5eac5f5ff801f519fb4,16,43),(0x65924569715cc4b610,16,47),(0xf5dca197a5acc32acc,16,51),(0x5cdc67a273169064ca,17,57),(0x760d8d6f45938339800,18,43),(0x446779eb9a508218596,18,50),(0xce2f8f3e0addb5e1b4,18,52),(0x21b2f485afcf4cfca02,18,53),(0x210dd745bf604396178,18,57),(0x83b383b82e9c62779c,22,22),(0x2a7c41a23cedd4c3242,22,43),(0x6f87983c657f3542c8a,22,53),(0x17c5bebd76bc7e9a442,22,55),(0x573650b3ca5c7ce9acc,24,34),(0xac3b3edd882c8d2a828,24,36),(0x183df8fef91a351694,24,40),(0x689577ccc9b8315780,24,49),(0xb609b1b7d502b1a02,24,50),(0xec625ac3bdecfa8ecfc,24,57),(0xe1391254ad7f22ca50,29,51),(0x575a3a2d9264e1fce44,29,57),(0x18feedbbaffbaa3d1a,31,40),(0x371fb06fee6b71575a2,31,43),(0x55cfd2c901da97bfdc6,31,55),(0x23719945ad80db0f820,32,36),(0xc51306033a7af01b8,33,34),(0x219fd0c8ef8960b08f68,33,36),(0x56dceb8d3a8c9d70e2,33,40),(0x45e34dbc17813a67a7e,34,43),(0x15e445347266496c402c,34,47),(0x3cc6bb37eec0cc2a9c8,34,51),(0xae1501f7bbe3f79c58c,34,52),(0x1b379b3122994a33f5c,36,38),(0x128f100cd89472584790,36,43),(0x5e0f9dcc92d2bd9f236,36,47),(0x259f67fedf99b2166366,36,50),(0x2dfc908f332420a99cc,36,51),(0x91f418d8cc7c9cf9d5,39,57),(0x8311782183efb03ca8,40,50),(0x39bf0debb7dca3ae31,40,51),(0x3074d8c4fdcd5a9d4,40,53),(0x3ead1438ff578772bc,40,55),(0x15d9cf1941d826f4269,40,57),(0x59e80c9432bb04af21,42,57),(0x611cf166397088d1657,43,43),(0x4485f8622ce9a6d8f86,43,51),(0xb91ae2d73a3b09e3bdb,43,57),(0xc42be7cdf626f3abc3c,47,51),(0x529adbb96de6544c3f3,47,55),(0xcd6f103a4ef42613e98,48,48),(0x4e58b74da125d29596c,49,49),(0x9097ec3106719a6a15a,50,55),(0xbbc42c73bac35a21bcb,51,51),(0x750022467395c22f095,55,55),(0x9fd1482de468d09b23,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t4833 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4833

namespace W113Vega13.C00.N4837
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4837
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4837.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x605848ab9a8c1104f2cd92,0x111021000011,[.raw 2 0x357dff5 6 0x12c02013602]⟩,⟨2,0x193ef61f9eb7b11c643f7a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x19662645ebd29098b0896b0,0x101001010021,[.raw 2 0x377ddfd 23 0x13902053a0535052f052d0a2402190217021404101413]⟩,⟨2,0x6059f0a038cae3cab70456,0x1101001010021,[.raw 2 0x177ddfd 31 0x139020c040f374b3523330a2f0f2b01283c24101f021d06181c141e036919]⟩,⟨2,0x154211b18efe58222cb43e,0x101001020011,[.raw 2 0x377dff5 19 0x1390205350a2f021f02180217020f020d0f0f]⟩,⟨2,0x4fedcfcf02cb4e526fc02a,0x100100111200,[.raw 2 0x37df57f 25 0x12b023c3a053823371930052e052d012608190c0e020d3c15]⟩,⟨2,0x6425f9594bfba9b62c2fe8,0x1100100111200,[.raw 2 0x17df57f 12 0x12b020c04013a0134013006]⟩,⟨2,0x13e2a77f3175eaa26a67410,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x11aa787ad540f74e22a50a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x27b5dd667907b087a7f2ae,0x110201000110,[.raw 2 0x35fdfd7 31 0x13002283a1e390a3705330531052e022850243222021a101804170212411b]⟩,⟨2,0xae5fb5f071339b2b7d2420,0x110102000110,[.raw 2 0x35dffd7 38 0x1300201c83a01e13803a93701c83601c83301af2e0e28012601c823640e1e0d089a0304d819]⟩,⟨2,0x2b04605d9f13b4a0caa54,0x110101000120,[.raw 2 0x35ddfdf 19 0x13002013a013602330132012e02240222020f]⟩,⟨2,0x5d887237ae9a77f9483baa,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,0x1b5083bacca854d81349c0,0x101001011021,[.raw 2 0x377dd7d 31 0x13302323a4b3801af353230192f022a032903902432140a1301fa0c02de17]⟩,⟨2,0x81722a07937fd2bfae0cf2,0x102001010011,[.raw 2 0x37fddf5 25 0x139024b3a193732313230192f192b042801270a18320c4b15]⟩,⟨2,0x731471fb7fecae8b051dd8,0x1001010100120,[.raw 2 0x1f777df 31 0x131020c040a3a233541330f2f0f2d02286e240a210a1d0216020d280c5019]⟩,⟨2,0x65076d8befc9e3b44c5db2,0x1001010101120,[.raw 2 0x1f7775f 29 0x13a012e012b06053a1e3914350530052f012832240621061d1e0c2815]⟩,⟨2,0x2b16a91d6a42846c59d13e,0x1011010001211,[.raw 2 0x1d77f75 29 0x13a02053905384137053637300a2e732b022602201019180e020d7819]⟩,⟨2,0xbf2f926cd40ddbc23e7934,0x1111010001211,[.raw 2 0x1577f75 12 0x13a020b0401380137012d06]⟩,⟨2,0x86187d594119459114b6d4,0x1012010001111,[.raw 2 0x1df7f55 37 0x13a0202c5394b384b370293310390307d2f01962e01e12b18280126281d32183c1204bf1b]⟩,⟨2,0x70beafe39984594468704e,0x1000110121100,[.raw 2 0x1fd775f 23 0x13602053a233914350a33142f052d0128061d060e2813]⟩,⟨2,0x1fb9441cd605d81b375574,0x1011010001121,[.raw 2 0x1d77f5d 29 0x13a020a39143705350533052f1e2e0a2d232b1424061d0610080d2819]⟩,⟨2,0x2b9232ff544a262c3d36ec,0x1001010121100,[.raw 2 0x1f7775f 27 0x138020304053a1e3914350530052f012832240621061d1e0c2815]⟩,⟨2,0x7097cb8d1c80f5869a838,0x1010200110,[.raw 2 0x3f77fd7 31 0x131020f3919370a300f2f052d032832231221041604120a10640c0a004b1b]⟩,⟨2,0x2d269d31801200177858fe,0x1012111001,[.raw 2 0x3f7757d 10 0x1340203040130020c04]⟩,⟨2,0x2db55da01d2cb5dea5fc6c,0x11011200011,[.raw 2 0x3d75ff5 33 0xf371e35143405331e2e0a2d0a2c0128061f0c1d041c101604154b1b012b020c04]⟩,⟨2,0x62e8b914becc00f5074af0,0x100101110200,[.raw 2 0x37dd5ff 29 0x53905384137053637300a2e732b022602201019180e020d7819013a02]⟩,⟨2,0x1073cc5dfff3c713279fb48,0x1101210001,[.raw 2 0x3f5ddfd 14 0x1370209040135020c020b020308]⟩,⟨2,0x137a8e380d22ef52f3a82,0x110110001121,[.raw 2 0x35d7f5d 16 0x13a012c012b0224080139012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4837.length) := [(0x61d972c1b25c380af9f20c,13,18),(0x2da2204f709726361ee5bc,13,40),(0x34e6444690140c3f0b9cc48,13,57),(0x8677194f5f578de28aa72c,14,29),(0x2f4607f1352bfcbaec3dcc,14,31),(0x373dd2d202231ebd1ca8020,14,36),(0x1395f43211c39bd2218b04a,14,58),(0x1ab235b704eacbfc14946bc,15,36),(0x4957c3b71523f19e6dba9e4,15,43),(0xcc9f507aa9c646ed549094,16,43),(0x1b5188c80d4cb6edf2139e4,16,53),(0x168a45caf9cff099e1dbd58,17,46),(0xad9e31d39ea6439ab35398,17,51),(0x1c8a341ba4d3fdd19102a74,18,54),(0x1855714533f60ca513d1336,20,58),(0x3a72c9439c9fd757b057a0,21,49),(0x15920e0508799009cb7f854,22,24),(0x22461c906c7a59c565ca8ca,22,53),(0x1b2e909d713305caabeb162,22,58),(0xa69f2594920862816f9c0c,23,55),(0x1d663a43c1074b50cc6306,23,58),(0x5f36ca884c0deea34196e4,24,24),(0x3099927faa3b350b1f1c4a,24,40),(0x41a271acf4deb3e3a7c2276,24,46),(0x31380aad40eecc594254d68,24,55),(0x12102ce9403f10ccd548a98,26,58),(0xf4a28d9fdd5b3b609dd49e,27,55),(0x118da94bde6ab952a0a1a98,28,46),(0x4fcf09f6d20338d9b0ea29c,28,55),(0x794c3ffc8c2a7acc27880,29,31),(0xfd7b4c1c84ea33fdd336,29,51),(0x559de1879e2c80d36a3544,31,31),(0x2751f1788e272f8796524,31,40),(0x103bb62e5d65a8d862d3da2,31,48),(0x1741c030b872bdfb0f1fa12,31,58),(0x113468cca7c7262ee7c74b8,32,36),(0x6560bd7549c5dbace8d4c,33,40),(0x1549b4bb4fb25a195277b0,33,51),(0xced3fa14a7b918fcd9df46,36,38),(0x975951de472457380418f4,36,42),(0x258bf1b992c9695c97bf3,38,40),(0x326ca6793d4e6d9f4ea9c4,38,45),(0x20231044c7597e0595c081,38,46),(0x76a495e95a136649034ff,38,51),(0x25387630849d9cbce3b983,39,45),(0x16110861b6323250165d4f,39,48),(0x2b86bf54e808f615d8c5fd,39,49),(0x30bca1189886ade2faf531,39,53),(0x4fc9453e05addd4e51cbbc,39,55),(0x53b68d1d061ffc08ad35bb,39,58),(0x54758132346935a05c516,40,40),(0x47c2b8bec68bfea5c2de36,40,45),(0x6cd9470b42d007bf98004a,40,51),(0x9f95f1acab5410f41e03bf,40,53),(0x2f578ec66f501fb73a4aa9,40,54),(0xdc5fa9449d4dc4bdf5581a,40,58),(0x562de841a79e697b291e4e,41,55),(0x53be94b99981f96ad78653,41,57),(0x353651b5c20573a11d1aa6,42,46),(0xdb7a759b372d3e29040be,42,53),(0x268299744e33ee1ea79e01,42,55),(0x7e1e90be18330045ff8d00,42,58),(0x235add1e5cdef152f9eb3f0,49,53)]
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
theorem conclusion : AffineWireTree.Solves t4837 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4837

namespace W113Vega13.C00.N4839
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4839
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4839.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x12cf8bd7181e9e8002680,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xde38586e9a9ce3bfadda,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,0x73087dc36d50105f8a18,0x110101010021,[.raw 2 0x35dddfd 16 0x133013201300224080131020c020306]⟩,⟨2,0x38bd9414a2b0452dd200,0x1001010110200,[.raw 2 0x1f775ff 8 0x13802012d020004]⟩,⟨2,0x3a76fc2363db3e0b5c36,0x111021000011,[.raw 2 0x357dff5 6 0x12c02013602]⟩,⟨2,0x49c254e55f786bca4dcc,0x110101000120,[.raw 2 0x35ddfdf 16 0x130020133013201310224020c02030c]⟩,⟨2,0x3f059f3eb65b6ba6166c,0x110101001210,[.raw 2 0x35ddf77 8 0x12d020138020004]⟩,⟨2,0x10bb85e6ff569506c664,0x1001010110201,[.raw 2 0x1f775fd 8 0x138020004012d02]⟩,⟨2,0xd2424115c8b78a8e00a,0x1001012110001,[.raw 2 0x1f775fd 8 0x134020c04012d02]⟩,⟨2,0x13d1c94554b4c9e271da,0x1001010111201,[.raw 2 0x1f7757d 10 0x1380203020006013002]⟩,⟨2,0x25e0f5c4316d98aaea90,0x110102000110,[.raw 2 0x35dffd7 10 0x130020134020c020306]⟩,⟨2,0xac1cb5211dc5b5676e6a,0x101001010021,[.raw 2 0x377ddfd 29 0x13902053605350a2f0a2e1e240221021f041606140410020d0a032819]⟩,⟨2,0x2a2a64d3597c2800e6d4,0x101001020011,[.raw 2 0x377dff5 19 0x1390205350a2f021f02180217020f020d0f0f]⟩,⟨2,0x24c493b201cc3b91671a,0x1001010100120,[.raw 2 0x1f777df 14 0x131020c040133012f012c022408]⟩,⟨2,0x81dbc0a57fb68c30346,0x1001010121100,[.raw 2 0x1f7775f 14 0x138020304013301320130022408]⟩,⟨2,0x16049c41664c10baf7ba,0x101101210001,[.raw 2 0x375ddfd 36 0x323919383237019634193101c82b082a0228461d0a1c0a1b501203c2190135020c020306]⟩,⟨2,0x28200b3eec419f23ed58,0x1101210001,[.raw 2 0x3f5ddfd 14 0x1370209040135020c020b020308]⟩,⟨2,0x3117e5c1cf368c29f180,0x1101211001,[.raw 2 0x3f5dd7d 14 0x13702090203060135020c020b06]⟩,⟨2,0x3fac1decc50193b7df9a,0x100101210000,[.raw 2 0x37dddff 22 0x13a02012a01290128012701261421141a461601af11]⟩,⟨2,0x4360a2906fde10c0d3b8,0x110101210001,[.raw 2 0x35dddfd 27 0xa3a0f370a320f3001280a231e220821040e23130131020c020306]⟩,⟨2,0x1afb7f4795ff71bf2564,0x11010200111,[.raw 2 0x3d77fd5 31 0xa3905380a3714350a3205310a2b021d021c0a1b10163217013a020c020306]⟩,⟨2,0x442f1a2ec80cdbb5a92,0x11010201111,[.raw 2 0x3d77f55 25 0x535053305320a310221041f041c021808161913013a020c04]⟩,⟨2,0x4365c9780ea2496a3ac6,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4839.length) := [(0x44b27d412d2dcb6bd9c,3,16),(0x10ff3188259012445098,3,19),(0x221268fd6814ddd195274,3,28),(0x43b06e61e6624de9ec4c,3,41),(0x3504b3c6ef4154ee57288,12,13),(0xeee99218c9a09245800,12,26),(0x19e98a610d0df1fda613c,12,33),(0x1b272efca0afa1b1c5ac,13,40),(0x2cd53cab336f30c6b5666,13,57),(0x13c9f99b801a0859a9d08,13,59),(0xd1f2f725130f59edb4c8,14,31),(0x22ebe6b0722609ac2e0,14,40),(0x1250e2fa808ecf59b23ae,14,48),(0x27a54e6ae417d77093e8,15,36),(0x1d305fc0ae3dd15298cba,16,43),(0x14123c98f7e01728bf28,16,47),(0x153bdfa132a223687c11e,17,55),(0x5259934ff6ab2711bcc0,20,24),(0xb4958b4a8d4f75a62df0,22,22),(0xbdae57bc24bc4cd7e6c,22,24),(0x889d9b3b89353e274558,22,47),(0x77c4de2553395907556e,22,53),(0x1895f2b4bb99323e330d4,22,56),(0x1260215db917172295e2,24,40),(0x1a915f3889602e629bc4a,24,46),(0x90b9a7285d70d566ff22,24,48),(0x1352964439fac59e732f2,24,55),(0x101ee80930632fe924d8e,26,55),(0x26354448933456699668,27,55),(0x8df89444081f775cac1c,28,55),(0x11ca37b8e8d7e0fa55cfe,29,47),(0x225ecbfd40bc3b5b29418,29,55),(0x1cf722b132d547ae11e8,31,40),(0x9f9eac09003c517d21d0,31,43),(0x16c568ed5c79038524104,31,47),(0x476e6fbc31e2798af5ce,31,48),(0x280352d0ecdb22b6cc5e8,32,36),(0x152f0c05a99f97d949182,32,55),(0x1cfd54143be6d3ab086e6,32,59),(0x33914991b5f88ce70ace0,33,36),(0x281229ecad7b3f17bc8,33,40),(0x8b215b2d4a4ce12c9bc6,35,43),(0x35c00cbdf06dc4cafe8,36,38),(0x34142ec6522afa174f832,36,56),(0x24509d580ee497ced5,38,40),(0x23d1b6c374d48ff07e98,38,55),(0x289fbf293520cc0da4d5,39,45),(0x2d2c816157d0ca1ec42f,39,48),(0x123b432f1144cd0dd99f,40,44),(0x1f4d587cc1710f989fdf,40,45),(0x1e50c3350a2210658d9b,40,47),(0x461fe7b69534ef4d74d,40,51),(0x11124adbf2781eb2ffe8,40,56),(0x1d59dcc21a152b48c2c0,41,55),(0xb5dce2c8eb17e69d8abe,43,43),(0x21d2f76948232cc8c10dd,43,55),(0x1fd391583bdf3d63c5ef2,45,49),(0x14735aba4b6daae9067e,46,49),(0x6faed98d62bb071d6221,47,51),(0x2831b86b79b493d5d7775,47,59),(0xb835a85c4a4bad7e06f9,49,49),(0x43f114583537ea1b5618,49,53),(0x8427196722b20b83db9e,49,55),(0x21b55ac91715c798a2cdd,51,51),(0x2288aca4d62a949ffd3b4,51,59),(0x132fee23984d04e5407da,52,55),(0xf9621aa581bb7d6ce04,53,53),(0x485053a8ec93f48ad8777,54,59),(0x736940d8ad73ff9aaad0f,56,59)]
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
theorem conclusion : AffineWireTree.Solves t4839 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4839

namespace W113Vega13.C00.N4840
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4840
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4840.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x430896597822c28,0x111021000011,[.raw 2 0x357dff5 6 0x12c02013602]⟩,⟨2,0x101a67520473ebe4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xce65faca101be4a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x109d299eebd9e324,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,0x78c9df63cd469e6,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xcba8f154fe19c52,0x1010110101120,[.raw 2 0x1dd775f 19 0x53b052f0a240219041404100a03140f013902]⟩,⟨2,0x1425f1556d91fcea,0x110101010021,[.raw 2 0x35dddfd 16 0x133013201300224080131020c020306]⟩,⟨2,0xca2ec56222a6a74,0x101001010021,[.raw 2 0x377ddfd 19 0x13902053b052f0a240219041404100a03140f]⟩,⟨2,0x266fff284112b56,0x101101010021,[.raw 2 0x375ddfd 23 0xa390a24011d011b0118011401120a0f0135020c020306]⟩,⟨2,0x1aa12e1312172f8,0x101101210001,[.raw 2 0x375ddfd 36 0x323919383237019634193101c82b082a0228461d0a1c0a1b501203c2190135020c020306]⟩,⟨2,0xc2a09fcc4daf21c,0x101101211001,[.raw 2 0x375dd7d 32 0xf341e3319312d2b0a1f021e1e1c081b021a0c1706131e1201a5190135020c04]⟩,⟨2,0xa2faecf1a61262a,0x111001020011,[.raw 2 0x357dff5 10 0x1330132013006013602]⟩,⟨2,0x711b8f5b8216e50,0x111001021011,[.raw 2 0x357df75 12 0x133012f012c060138022404]⟩,⟨2,0x37b32f7fc8ae940,0x1010110100120,[.raw 2 0x1dd77df 29 0x19384b350a2f012a01aa24061d18140413040e040d6e0c018717013302]⟩,⟨2,0x98e12291ed7eaa,0x101001011021,[.raw 2 0x377dd7d 29 0x1330219384b350a2f012a01aa24061d18140413040e040d6e0c018717]⟩,⟨2,0x326422b2d92c79c,0x1001010101120,[.raw 2 0x1f7775f 16 0x131020c020306013301320130022408]⟩,⟨2,0xc6b55b2d971be26,0x1011010200111,[.raw 2 0x1d77fd5 33 0xa38053714350f320f2f022a0a240a220a1d0c1a16160a0e0a0c691b013a020304]⟩,⟨2,0x4212095c032f474,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013a02]⟩,⟨2,0x2814380d0368866,0x11012001111,[.raw 2 0x3d77f55 12 0x13b0209020306013a020c04]⟩,⟨2,0x48f9bf6ae0990f0,0x1011012000111,[.raw 2 0x1d77fd5 12 0x13b020c020906013a020304]⟩,⟨2,0x1e6eb4075da07dd6,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201380203020006]⟩,⟨2,0x2f9e6930c19305c,0x11010200111,[.raw 2 0x3d77fd5 36 0x1e3b053905371e35143423322331372b012a141d021c0e1b2e1601961b013a020c020306]⟩,⟨2,0x830fa23616a2e08,0x101101210000,[.raw 2 0x375ddff 31 0xf3a0a3914310a30052f0128041d0218021204112315013b0222020c020308]⟩,⟨2,0x17b1960b46a9994,0x1101210001,[.raw 2 0x3f5ddfd 14 0x1370209040135020c020b020308]⟩,⟨2,0x95bd625042be118,0x1101211001,[.raw 2 0x3f5dd7d 14 0x13702090203060135020c020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4840.length) := [(0x2ddc8ec458c21784,0,15),(0x4f1b65dc6234d5e6,0,43),(0x1610dfdc591e56c4,3,40),(0x44004c6e69f8164c,9,46),(0x24b843075391b02,9,55),(0x3400388df26c0e0c,11,13),(0x852e1b428baea78,11,40),(0x180da27f1114e9c66,11,51),(0x1070943823c5b9cf4,12,14),(0x1831db1c87454070,12,22),(0x119699bcecf4a7a,12,40),(0x2e1bbe162d0b9d48,12,43),(0x2f062071b11b323f0,12,51),(0x4f4b8c908fce238,13,34),(0x152775ce84632b3a,13,43),(0xcc8b36588d239384,14,36),(0x6442e3f80056968,14,57),(0x691f2e9eff0a258,15,34),(0x38dc4ab659d05e5c,15,36),(0x12afecbbf1da4efc,15,43),(0x2039c76bb11dc534,16,43),(0xa20ff797d4fd36,18,40),(0x42c013174b3016,18,46),(0x5504ab37ce6c952a,18,55),(0x432b531827d39220,18,56),(0x4bfdd0f0d048e6fe,18,58),(0x30e58724ba3daece,18,59),(0x12ce0f47ff5152fc,20,55),(0x2603c6e41b117a48,22,22),(0x1194a07efda182a,22,49),(0x319392175c675be,22,53),(0x585e0c5b85c690a,22,59),(0x43a19bacbb77b50,24,40),(0xd88e7618c2d266e,24,44),(0x1ee045bbc97ae670,24,46),(0x2c33736ab48b7364,24,48),(0x14bc57ea760c043e,24,49),(0x54312c1e416ce6b4,24,55),(0xfb35d3f908022d6,27,59),(0x60c78a1660d42a8,29,40),(0x26a73dbacee2815c,29,47),(0x2b1401c3605ce11c,29,51),(0x5c354a4fd7c6cfc,29,55),(0x833a349fa94f9878,29,57),(0x9f32e486a7d63668,29,59),(0x2f6fb937cdc3c0dc,31,43),(0x55c0fed2b7f3c74,31,59),(0x55b5112d73b9d464,32,36),(0x41c4cb8ce323c098,33,36),(0x42e59e6485f095e6,34,47),(0x1748026930cfd348,34,53),(0x1168b02771648bb6,36,40),(0x6d4eba6deb422500,36,43),(0x1bb3335f1b5224ba2,36,47),(0xf270d966784cab00,36,50),(0x2a302b5a84b7f02,39,45),(0xce99acabca95210,39,48),(0x5b7e6b8e2ac7d4b,40,44),(0x3d9823fb0e37565,40,45),(0x63e1510871e65d1,44,56),(0x164846f29fb3a661d,44,59),(0x64888d3466b55256,45,45),(0x1de1c752df928012,45,55),(0x1033cdfef73b0d834,48,55)]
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
theorem conclusion : AffineWireTree.Solves t4840 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4840

namespace W113Vega13.C00.N4841
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4841
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4841.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x1770d533b1c4bacc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x40a6fde1bbfef9e,0x1020110101100,[.raw 2 0x1fd775f 10 0x1390201330132013006]⟩,⟨2,0xe18011a2f7e30b4,0x1010110201100,[.raw 2 0x1dd7f5f 31 0x1390205373c353c347d330531052c412b012a01c8231a1d34130e0e028419]⟩,⟨2,0xd0fd6e9547762c8,0x1000110121100,[.raw 2 0x1fd775f 10 0x1360201330132013006]⟩,⟨2,0x359aeb141882992,0x111001020011,[.raw 2 0x357dff5 10 0x1330132013006013602]⟩,⟨2,0x19297fb2303163c,0x101001210011,[.raw 2 0x377ddf5 31 0x5373c353c347d330531052c412b012a01c8231a1d34130e0e028419013902]⟩,⟨2,0x170658e45f37cae4,0x121001010011,[.raw 2 0x377ddf5 10 0x1330132013006013902]⟩,⟨2,0x207b60043714453c,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,0x69d423e810231fa,0x111021001011,[.raw 2 0x357df75 12 0x1390133012c060138022404]⟩,⟨2,0xd39a87be35c83c8,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xbcd88362a10a11e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x192f3ce019f7a7e,0x1001010100120,[.raw 2 0x1f777df 14 0x131020c040133012f012c022408]⟩,⟨2,0x19ce9e13ce2265d0,0x1001010101120,[.raw 2 0x1f7775f 18 0x13901330131020c08013301320130022408]⟩,⟨2,0x11f2a797e621346,0x1101001011021,[.raw 2 0x177dd7d 23 0x133020c0405370f350a24021d021b0218021402101411]⟩,⟨2,0x17d19a16365cb5c,0x110102000110,[.raw 2 0x35dffd7 12 0x13002013901340133020c08]⟩,⟨2,0x7d28ac5e783378a,0x110101000120,[.raw 2 0x35ddfdf 16 0x1300201390233013201310224020c0c]⟩,⟨2,0xac89c845059130a,0x110101000210,[.raw 2 0x35ddff7 12 0x13002013901380133020008]⟩,⟨2,0x344308343f51644,0x110101010021,[.raw 2 0x35dddfd 18 0x13301320130022408013901330131020c08]⟩,⟨2,0xad7d075e628206c,0x101101211000,[.raw 2 0x375dd7f 41 0x7d3703a93301e13101fa3001962f4b2e01c82b17280727141d3c180a12141104a61b0135020c020006]⟩,⟨2,0x10eab42a8362ae40,0x101101210001,[.raw 2 0x375ddfd 30 0x1937643419317d2b042a0128321d32120a0e01fa13013901350133020c08]⟩,⟨2,0x30bf060ea680d22,0x110101210001,[.raw 2 0x35dddfd 33 0x28370a3223300a2b022814233c220a210220060e060d4117013901330131020c08]⟩,⟨2,0x6b926a8e9a1342,0x110101211001,[.raw 2 0x35ddd7d 23 0xa37052d012814230a220821021c02101e110131020c04]⟩,⟨2,0x2f49e081aba80b6,0x1111010200110,[.raw 2 0x1577fd7 18 0x131012f012c020c020b0a01390137013306]⟩,⟨2,0x13a2cb94a2ab520,0x1111010201110,[.raw 2 0x1577f57 18 0x13901330131012f012c020c020b0e013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4841.length) := [(0xd05a69607bbb858,0,14),(0x2ab97c45ee0a7a00,0,31),(0x18f92ef04aae272c,3,18),(0x5f35e481c69e99c4,3,22),(0x9299f288d2f0fa8,12,16),(0xc52ede398d840b68,12,18),(0x8bda445dffc84bfc,12,22),(0x89b1b1fa9e38bce8,12,43),(0x2fe94ca0208e3234,14,18),(0x27f9c6d26fd8160c,14,22),(0x4ee2f11f74dd27c,14,29),(0x1429c2ae086d3dd00,14,36),(0x1c34a9721eb8bb92,14,44),(0x101b3ebb248c3c34,14,48),(0x1646a45d3463a7ee,14,49),(0x2cb8995ce3929e92,15,51),(0x1cae5b6a359578e,16,43),(0x69b79fa3e3e4dd68,16,51),(0x9cbcc7d4169a78cc,16,57),(0x39c4d0c686ce894,17,51),(0x25d74ee3e5ffc066,18,43),(0x8d820187b97b4506,18,45),(0xa0b021d8d7258276,18,51),(0x4a372004091a8ed0,18,53),(0xd155e79ad3ed2619,18,55),(0x97b34af3fd3db83c,18,56),(0x12edd7ef5966f654,19,51),(0x221bc481c304ef29,20,55),(0x11e6392b07f3f480,22,24),(0x2f85b8fbb49f7fc2,22,43),(0x61d4e10364a5678c,22,49),(0x2e66cb4b4f5bb5bc,22,55),(0x5836c17057ebdb0c,22,57),(0x3e7bf45971f84124,24,46),(0x2035cde7be075de,24,48),(0x43443ee7a5d4f1ef,24,55),(0x16f944c9565077be,26,51),(0x162c9eb82b07c1db,27,55),(0x4c563b1a4af4c9c2,28,51),(0x3bc132550a893b34,28,57),(0x18838190abbd7ec4,29,51),(0x944d92e63b4a7a3b,29,55),(0xf11836d5a20c766,31,55),(0x5b64a071609b75a8,32,36),(0x13210da37542a68a,34,55),(0xc2d11c463004ae9e,34,56),(0x5c68370d2026bc8,36,40),(0x2972255dcbb95500c,36,43),(0x1795ff3cd1e89257e,36,47),(0x3d3737fc169091b,42,51),(0x85b3638daf58b595,43,43),(0x4e4894f86f4a405,43,45),(0x9036168c421667a4,43,55),(0xd15567b766bc868d,43,57),(0x2d87838f908af4e1,44,56),(0xabb178d36d39eb0,45,45),(0xd5716e46522df0b1,45,49),(0x1f87c41e662e90c4,46,49),(0x1494c848b4358289,47,49),(0x435d28a1d06ab09f,47,57),(0xafded54b39f0d037,48,48),(0x9e578e3f4b93954,48,49),(0x505c291bf73f621b,49,49),(0xb73ee176368f3f93,49,55),(0x12dab8de13f36b761,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1792dd99707544,![31,-3,17,0,-10,21,-11,9,-23,-40,-23,35,1]),(0x132a660f10ce79e0,![1,-2,0,0,-4,-1,4,1,1,0,3,2,-2])]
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
theorem conclusion : AffineWireTree.Solves t4841 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4841

namespace W113Vega13.C00.N4842
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4842
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4842.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xb31c2eaaad73b6a5f2fb4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x43aecf2696bbc4f7cd5e0,0x111021000011,[.raw 2 0x357dff5 6 0x12c02013602]⟩,⟨2,0x3454a3afb29218322192e,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,0xf061e3002f73fa2712f2,0x100100211100,[.raw 2 0x37dfd5f 30 0x12b02503819350532192f502e022904280a1d14191e163e150a0d029d19]⟩,⟨2,0x40faccfc7ecd978fe313e,0x111001020011,[.raw 2 0x357dff5 10 0x1330132013006013602]⟩,⟨2,0x620ea5bea8d7c8997870,0x101001011021,[.raw 2 0x377dd7d 27 0x133024b350a2f012a7824061d0a180e140413040e040d6e0c6e17]⟩,⟨2,0x1766d0d35af0f1ff97982,0x1000110121100,[.raw 2 0x1fd775f 10 0x1360201330132013006]⟩,⟨2,0x3906c989e0c9f2deacf44,0x110102000110,[.raw 2 0x35dffd7 10 0x130020134020c020306]⟩,⟨2,0xa2c621391648e2c4c0d4,0x1001010201110,[.raw 2 0x1f77f57 38 0x131020c02030602f7380390370390324b3003902b0d2a022832230182200a0e018c0d068717]⟩,⟨2,0x8f2db2d7b63e7c81f7d2,0x110101000120,[.raw 2 0x35ddfdf 16 0x1300201380136013301320131020c0c]⟩,⟨2,0x2a0f7c0b9b8adc0665daa,0x110101210001,[.raw 2 0x35dddfd 38 0x2f7380390370390324b3003902b0d2a022832230182200a0e018c0d0687170131020c020306]⟩,⟨2,0x1488b666e5eb48c22982e,0x1010110100120,[.raw 2 0x1dd77df 27 0x4b350a2f012a7824061d0a180e140413040e040d6e0c6e17013302]⟩,⟨2,0x16af1125d48f52994f58c,0x110101010021,[.raw 2 0x35dddfd 27 0x53805370535052b0a240221041d040d0a0c14130131020c020306]⟩,⟨2,0x479810ff0dcd2cf52387e,0x110101011021,[.raw 2 0x35ddd7d 33 0x1d73805376e3637356e33372f022828212a1d1219140f180d02c0190131020c04]⟩,⟨2,0x317acf20c96ce7f908300,0x1011011200011,[.raw 2 0x1d75ff5 30 0x503819350532192f502e022904280a1d14191e163e150a0d029d19012b02]⟩,⟨2,0x68ea461ba0067b20266,0x1010111021,[.raw 2 0x3f7757d 16 0x13801360133013201310a0130020c04]⟩,⟨2,0x14fdf7f3c789251875990,0x1111010201110,[.raw 2 0x1577f57 14 0x131020c020b020a02030a013702]⟩,⟨2,0x1958a02e07f41cb162ca0,0x1021010111001,[.raw 2 0x1f7757d 8 0x132020304013002]⟩,⟨2,0xcaaef1e7507194acef0a,0x101210001,[.raw 2 0x3fdddfd 14 0x137020131020c020b020a02030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4842.length) := [(0x2604a9be3c697ffd373a6,3,41),(0x1269f84c61a6f6a8a7748,3,42),(0x1fb8dc8b54f97dcec74e0,12,13),(0x79fad80eb83851be3e0c4,12,26),(0x469353e35df593289ffa4,12,33),(0x5c9dc6a32fae27f134c78,13,13),(0xf2aab10c14e58b372a8c,13,40),(0x12a9d7073f678265c9eae0,13,56),(0x6281e9b39dc9af1bb0118,14,14),(0xb034e73e2f56a43b4c34,14,16),(0xb49c7729bbcd011f580c,14,18),(0xf6dc958bab169ed9af8,14,40),(0xfee27e219950bad4c340,14,42),(0x1aee9f767f26d5bc377dc6,15,43),(0x7387ba74573ca942ee1c,15,56),(0x1e39a86b2045949ce4cee,16,43),(0x1141865212d7d58f7c36,16,47),(0x1141865212d7d58f7c36,16,51),(0x5e4439712d61f5e92d0d0,17,24),(0x548d7417d35841bd19c56,17,43),(0x1271a39df442136b0a01c,18,43),(0x1642caabb790e9fb6e670,18,47),(0x3933f4109308bcde4838e,18,51),(0x1642caabb790e9fb6e670,18,53),(0x62187aa6e59dfa10fde42,19,51),(0x7bddfcf1f3dd47e50d9e8,22,35),(0x3abf65011749c7696e13a,22,45),(0x1d074fce50a770e62365e,22,51),(0x89c6014c7d7cfecef52b6,22,53),(0xab8710a7e034f03de7b0c,22,56),(0x5a4c544c72116b934404c,23,24),(0x7757c662f221169dffae0,23,50),(0x2cd00244af4d63ccdeda8,24,27),(0x181ed271915148dcd306,24,38),(0x994f251712c132966ef0,24,39),(0x3b43bea0347b076b6eee,24,40),(0x68249a5cb2f4508660156,24,55),(0x93e5cd7f314c608362b56,25,47),(0x470c87adc0750e8be80,25,50),(0xba9e12caaf91a5a5b1068,25,51),(0x6693adc029c65ec422c88,27,48),(0xfab9c4e46a71a3a11584,27,56),(0xb3afb5ca5481cd72d4b3a,28,55),(0x5fafc9bf07b08a52a640,29,31),(0x7c5ed638a14233445f826,29,46),(0x49ea21dd57d8fbbd19420,29,55),(0x2766f77790f20a74a25a4,31,34),(0x29e8928447310cadb0d4,31,40),(0x677b810703ca7632c239e,31,50),(0x205e7f980cb26817b0fe8,31,56),(0xa0b806aadbbaf86e52d70,32,55),(0x5d12db8d2c86b68c6b90,33,40),(0x2cf7793bc714fb141bbef2,33,56),(0x18dd6479aacd98e708,38,40),(0x5dff0801bedc724249b9,38,48),(0x4586cd58f26487f88407,38,55),(0x57d94b874ae2ebdccb44f,38,56),(0x6e233830e867abbd89c7,39,49),(0xd7479a87db067393fbf2,39,53),(0xc4fb664b959593d29895,40,47),(0x6b9ae61a7d645b7bd303,40,53),(0xb54b59b49e0936e4e7cd,41,47),(0xad0e7a81d9558d630712,41,51),(0xc401882b48687b6304cf,41,55),(0xe1894d3bf197ac083999,42,45),(0xe9cbab68ebb48aef9c65,42,47),(0xc74627cf73fc328b4465,42,53),(0x2732cb85d8a783cc99dbf,42,55),(0x33d6a3b21bba3437e2d55,45,49),(0x549d6f89e94a4e181eaac,49,55),(0x25154fe8112e7082ea886f,50,54),(0x4a31cf46412fa1ff5e314,52,55),(0x8b034b6d7f4c1cd5d796,53,56)]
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
theorem conclusion : AffineWireTree.Solves t4842 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4842

namespace W113Vega13.C00.N4843
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4843
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4843.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3d3c2a2b6c44daaa486a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xcf2719d2ad4dbb479d0,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b027d360a355f2f692e032905283c24221f2e192a162e150414040d02cf1b]⟩,⟨2,0x98561d0e2b19a04eff6,0x110101000120,[.raw 2 0x35ddfdf 16 0x130020133013201310224020c02030c]⟩,⟨2,0x11e64d6a9135a5c25ace,0x1210111100,[.raw 2 0x3f7755f 27 0xf3505340a33052b041f021d041c021b1218231301360224020c06]⟩,⟨2,0x65ca1a354261a9c7caa,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110136022404]⟩,⟨2,0x1fb597f3de06125b2738,0x110101001120,[.raw 2 0x35ddf5f 14 0x12d020133013201310224020c0a]⟩,⟨2,0x2c9fbbe0ca0a8725b8ac,0x112001000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x3c15164d89c74b7d760,0x1001012110001,[.raw 2 0x1f775fd 8 0x134020c04012d02]⟩,⟨2,0x11da6c76e33d9aed5bb8,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x10d38252a2ce721ba08c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x21592d2ecafdd26fbb24,0x110102000110,[.raw 2 0x35dffd7 10 0x130020134020c020306]⟩,⟨2,0x13e2ab8f95ce7b5136d0,0x1010110021,[.raw 2 0x3f775fd 14 0x13301320131022408012d020c04]⟩,⟨2,0xa0bdc5baa2ad5b4616a,0x1001010100120,[.raw 2 0x1f777df 31 0x131020c0405360f353233192f0a2d01285a240221041f061d0416060d3c19]⟩,⟨2,0x1025987810166e0ea9e,0x1010200110,[.raw 2 0x3f77fd7 31 0x1310237365a2f082801dc2401dc233a210e1924120e100e0e01960c01ff17]⟩,⟨2,0x92ddee68b3a068316ee,0x1001010200110,[.raw 2 0x1f77fd7 31 0x131020c040a362835053405330a2f052b022814240a231021021f10123719]⟩,⟨2,0x12a71ef22a4a4610b2,0x1001010101120,[.raw 2 0x1f7775f 31 0x131020c02030614360535053405330a2f0a2b46240421061d0219080d2d17]⟩,⟨2,0x9ff37811523ff8ca92c,0x1011210001,[.raw 2 0x3f75dfd 31 0x13402283605330531192f052e0f2d232b1e240816021404131010500c461b]⟩,⟨2,0x19079cc46d2d3686036a,0x110101010021,[.raw 2 0x35dddfd 31 0x14360535053405330a2f0a2b46240421061d0219080d2d170131020c020306]⟩,⟨2,0x169b1cd4c84d0937f308,0x110201000011,[.raw 2 0x35fdff5 24 0x136022404012a01290128012701261421141a461801af11]⟩,⟨2,0xbbd02b31cc8c96cb5c,0x110101210001,[.raw 2 0x35dddfd 37 0x1a53623340182325f2b012a01280390240a21342018190e120e0e01e1190131020c020306]⟩,⟨2,0xa12a19ba7f3a7e9e336,0x11011200011,[.raw 2 0x3d75ff5 33 0x733601a535193401280227141f141d141c1e192e1714160a1501f019012b020c04]⟩,⟨2,0xf64e8c268f1e707382c,0x1010200111,[.raw 2 0x3f77fd5 27 0x1310200040a350f330a300a2f052e052b01280a240220280c1415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4843.length) := [(0x11202aa70bf6522db444,3,22),(0x3380cde636173cc8c6ca,3,38),(0xf2635cf130a027ff7ec,3,40),(0x1503c2325730e58fc2c8,13,13),(0x28416369a68d8a9b984,13,36),(0x469a2812d092c66e4f8,13,40),(0x410e069abc597df06094,13,51),(0xb3b61e14e8b4360784e,13,54),(0x12668beeafb4c4f2501c,14,14),(0x27438bc312391f352990,14,16),(0x9363edf84aad6d09018,14,22),(0x14ea665fd6a6d0bab1a4,14,24),(0x7373f196c1da7faf5240,14,36),(0x1e927cec7e38a69fb7c,15,15),(0x8b2803b60870d82e2c,15,40),(0x48733243f967eecc318,15,50),(0x6c910ca9cdc73c45b5c,16,51),(0x188f6f6df839248bf0bc,18,47),(0x12db7ca12c7c69ddae46,19,52),(0x2e88a75870b4a1ed0294,22,31),(0x56cceb72016a4b86d3e0,22,51),(0x45084f8b42169870bffc,22,53),(0x1ddbb661bc3157b7b4c8,23,24),(0x23e2f2dc63a66e38a74a,23,47),(0x4c05e44edf4289fbb8f2,23,52),(0x4000b3b0b2392c4ed1f0,24,31),(0xba9b1d58eea635f5ee4,24,38),(0x7ba3f553d92ce883e29c,24,46),(0x5a2e2f1deced6c1a5344,25,47),(0x44ee243162b199aed9aa,25,51),(0xa4101e925d38fe9d266,25,53),(0xa2509158aef7f7c13498,25,54),(0x85d8b682f7051126318,26,35),(0x14326f6d65e56a6303e8,26,43),(0x1d050d9b6891fc694936,26,51),(0x63f3644a31b2e5f05abc,26,53),(0x1db4e9d9a3deff242df0,27,54),(0x34fd5509af84e372562,28,53),(0x1f2100fdeccadacc330c,29,52),(0x1ea7e628ea8b85709794,31,31),(0x635b4bf4e620c3c7762,31,50),(0x91e059649d12e6d7ffd4,31,54),(0x80ad6d9ee58069a5d7c8,32,43),(0x25c772ff7432cf214776,32,46),(0x442ca8b30d88f9b16dd4,32,47),(0x4fcd4e7e01d4446c2862,32,53),(0x295c62a1a9e4286097bbc,33,36),(0x4784ec1c13911280a66,33,40),(0x826453f5e961a53e26c,33,51),(0x13e527e25bf2110d89d7c,33,54),(0x8f3b428e58170c7a46,35,43),(0x54f2053a428a9cc1e11c,36,38),(0x38199357916992435b68,38,54),(0x28e89a192ee1f64078b,39,52),(0x1311049b84ebf92913b,39,54),(0x5948fba769494a8ff7e,40,47),(0x210aa1285bd141f933b,40,51),(0xb320ed1684c53ffb446,40,52),(0x4b0b2185546227d439a,40,53),(0x72c99ddcd212694ca4,41,51),(0xb1ed662ee37d9a47c2c,41,52),(0x3767ef688011b54b669,41,53),(0xcf2d05269c9d8555ec12,43,43),(0x222ae475311b6af7943e,46,47),(0x61fabdff7d50c2070b7f,46,48),(0x388ad5ba6fa68382f3b,46,52),(0x6dbf9a683061ffcb1ad0,48,54),(0xb140841236126c7b2eb9,49,52),(0x7a97358336be9b94c8fb,51,51),(0x3fcd51f0424e6765e14e,53,53)]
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
theorem conclusion : AffineWireTree.Solves t4843 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4843

namespace W113Vega13.C00.N4846
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4846
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4846.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,31614,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x28731,0x110101000120,[.raw 2 0x35ddfdf 23 0x1300201360134023302320131012e0224020302000213]⟩,⟨2,85735,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b020132012e012d020008]⟩,⟨2,0x41ec2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x21025,0x110101001120,[.raw 2 0x35ddf5f 14 0x12d020133013201310224020c0a]⟩,⟨2,41223,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,0x273f2,0x1001010100120,[.raw 2 0x1f777df 14 0x131020c0401330132012d022408]⟩,⟨2,11447,0x1000110121100,[.raw 2 0x1fd775f 10 0x1360201330132013006]⟩,⟨2,46922,0x110101011201,[.raw 2 0x35ddd7d 8 0x135020131020c04]⟩,⟨2,5043,0x1001010111021,[.raw 2 0x1f7757d 23 0x1360134023302320131012e0224020302000213013002]⟩,⟨2,25093,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,21266,0x111001020011,[.raw 2 0x357dff5 10 0x1330132013006013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4846.length) := [(13710,0,0),(28028,0,1),(28542,0,2),(26967,0,3),(26393,0,4),(26841,0,5),(26159,0,6),(27303,0,7),(27706,0,8),(26723,0,9),(26933,0,10),(28505,0,11),(28467,0,12),(0x28d45,0,14),(0xef755,0,32),(27025,0,38),(0x16cb3b,0,54),(12743,1,1),(26168,1,2),(27756,1,3),(28652,1,4),(28694,1,5),(28421,1,6),(28001,1,7),(26999,1,8),(28145,1,9),(27163,1,10),(26725,1,11),(26475,1,12),(13669,2,2),(27009,2,3),(28028,2,4),(27807,2,5),(27583,2,6),(28432,2,7),(27049,2,8),(27756,2,9),(26123,2,10),(27637,2,11),(26980,2,12),(13776,3,3),(27427,3,4),(27011,3,5),(27820,3,6),(27194,3,7),(27555,3,8),(27590,3,9),(28014,3,10),(27020,3,11),(27240,3,12),(0x1d9d7f,3,35),(0x68913,3,43),(0x2721c,3,48),(0x352bd,3,49),(0x155f07,3,50),(0xd7aab,3,52),(13229,4,4),(26529,4,5),(26905,4,6),(26734,4,7),(27929,4,8),(27010,4,9),(28085,4,10),(27591,4,11),(28056,4,12),(12800,5,5),(27284,5,6),(27462,5,7),(28088,5,8),(27422,5,9),(27790,5,10),(27794,5,11),(27946,5,12),(13593,6,6),(26435,6,7),(27586,6,8),(26989,6,9),(28508,6,10),(27016,6,11),(27703,6,12),(13516,7,7),(27307,7,8),(26794,7,9),(27033,7,10),(27827,7,11),(27870,7,12),(13486,8,8),(27379,8,9),(27274,8,10),(27066,8,11),(26959,8,12),(13480,9,9),(27829,9,10),(27277,9,11),(27656,9,12),(14235,10,10),(26318,10,11),(26645,10,12),(13996,11,11),(27403,11,12),(13427,12,12),(432,13,40),(0x1f96d,13,51),(0xab736,14,36),(16729,14,40),(0x1a0b7,14,44),(0x648b4,14,49),(19145,14,50),(0xa2a1f,14,52),(0x3cc41,18,47),(0x320ec,18,49),(0x22b84,22,54),(0x2bdc3,23,48),(0x1013bc,24,35),(0x1306ae,24,36),(25855,24,40),(73561,24,46),(0xb663c,24,49),(4863,24,51),(0xc2cb6,24,52),(13533,28,32),(28868,28,48),(28887,29,32),(0x37291,31,49),(0x39f69,31,51),(0x10fc38,32,36),(0x241ac,32,47),(0x102a0a,32,49),(0x19249,32,52),(0x154de0,35,47),(0xa4c75,35,49),(57096,36,38),(0x42ee5,36,45),(0x6e5f5,36,47),(0x189c65,36,48),(0x26b601,36,53),(3247,38,40),(32937,38,51),(47251,40,47),(78317,40,48),(321,40,49),(83056,40,51),(98996,40,53),(75983,40,54),(0x4a3ec,43,47),(0x2ee32,43,49),(0x40f97,43,51),(0x24e1f,43,52),(0x2aebe,45,47),(0x156f00,45,52),(0x51510,46,50),(0x2020a,46,53),(0x471ff,47,48),(0x122133,49,52),(0x5f5e9,49,53),(0x2b576,49,54),(0x5132d,51,51),(0x39f72,51,52),(0xbd60d,51,53),(90312,51,54),(0x1ff6b3,52,53),(0x5fab6,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(249,![2,-29,30,-8,-40,15,11,-29,28,40,-1,-7,-16]),(17766,![3,-1,3,-1,-1,1,-3,1,-1,-2,-4,3,1]),(218,![28,-10,30,-15,-8,13,-32,9,-9,-15,-40,28,13]),(27693,![2,0,0,0,-2,-3,0,4,0,1,2,1,0]),(89456,![1,-2,4,0,-4,1,1,1,3,1,0,-1,-4]),(1308,![8,-9,22,2,-1,40,-28,-12,-17,-20,-19,6,5]),(0x2a4fe,![4,0,1,0,-1,-1,-1,2,-2,1,3,-1,1]),(204,![29,-40,-30,3,33,25,25,16,-14,16,-13,-12,-26])]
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
theorem conclusion : AffineWireTree.Solves t4846 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4846

namespace W113Vega13.C00.N4847
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4847
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4847.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5db9b54ccaf37b427e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x208e664a4d5ad96924,0x110101001120,[.raw 2 0x35ddf5f 14 0x12d020133013201310224020c0a]⟩,⟨2,0x1d8bf5e47c866d4576,0x110101000120,[.raw 2 0x35ddfdf 16 0x130020133013201310224020c02030c]⟩,⟨2,0x12131a74d1429526ea,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b0202c536323202932f02c52e09290b2864246e1f6e196e166e1506eb17]⟩,⟨2,0x1502e8647746d923fe,0x110201000011,[.raw 2 0x35fdff5 24 0x136022404012a01290128012701261421141a461801af11]⟩,⟨2,0x1dc298257de4d46c46,0x110101011201,[.raw 2 0x35ddd7d 8 0x135020131020c04]⟩,⟨2,0xff5d23bea9203e1c6,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110136022404]⟩,⟨2,0x7e59beebdba38ca08,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x477498f894cfb94a4,0x1110100001120,[.raw 2 0x15dff5f 23 0x134020a330a320f310a240420041f021d081902171913]⟩,⟨2,0x5571de1ddfdab3042,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1e685d62e606d56c30,0x1001010200110,[.raw 2 0x1f77fd7 31 0x131020c040a3605330532052b01283c24282308210420061c021702163219]⟩,⟨2,0xb79a7770699fbf2,0x1001010101120,[.raw 2 0x1f7775f 16 0x131020c020306013301320130022408]⟩,⟨2,0x1f0e5d209257c62642,0x1001010110021,[.raw 2 0x1f775fd 14 0x133013201310224020c0a012d02]⟩,⟨2,0x2c20a0de313706f250,0x112001000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4847.length) := [(0xd9af9a536f74d537ba,0,53),(0x65266ea0ea026de78c,3,15),(0x38321e55d611363b64,3,22),(0x13998e35532b0bb898,3,38),(0x831a0088ca7a54430c,12,13),(0x9daa672e2062586a0,13,13),(0x84d774f1ae89d494,13,25),(0x48cf2befa739e02bd0,13,36),(0x82b4136c02398bff0,13,40),(0x808615c4f0ba1b6c78,13,51),(0x8c1bb118fb952d5bce,13,54),(0x132c709e4948c310ec,14,14),(0x1102da9143e0f121e4,14,31),(0x11d384bf69cda445e98,14,36),(0x34f1476765bfcf234a,14,49),(0x831da049cb172a0824,14,52),(0x3e17d706ef25e40f0,14,54),(0x19a934c49b8e6eb24e,16,47),(0xe763351eb1b82c4a8,17,36),(0x8b6f3d68a64513aec,17,49),(0xe8876184cea09b544,18,24),(0x2ac9ff6fe008fca8d6,18,53),(0x1cace9f4c9e7ccad90,21,49),(0x2a806c3635417d9b3c,22,53),(0x23430aede92f605ec4,23,24),(0x2468bbcd3678436484,23,32),(0x8dc56508f182f85748,23,48),(0x2527f2c812bc30ef18,24,31),(0x393095b9be6b269fe,24,39),(0x474c6a10e20f3bb6c,24,40),(0x5d42850157f9241f90,24,46),(0x57d3e2dfb74fdb19c0,24,52),(0x4aded60711f18c6c52,24,54),(0x96997b2a0c0af0de8,25,25),(0xc95ae3195a6728c8cc,25,36),(0x23d2f721117394bff4,25,43),(0x54902fa8102a732728,25,47),(0x2ea3fb313826d3ba78,25,50),(0x3e7701cdbc82f5710c,25,51),(0x82a5533db9ff7ba42c,26,35),(0xfbe027b3e69017fe6,26,47),(0x5b9222345497fdba8,28,47),(0x5074bd08198b547e30,29,46),(0x1d156756a9b42bfb44,31,31),(0x188282d8693b00c716,31,52),(0x62d7e8b376b88376fa,31,54),(0x46c28fec37e44ce5a4,32,34),(0x206fe6a9dc4eaad09d0,32,36),(0xb064a4b7ea8c12a,32,40),(0x42f563beb93c0d125e,32,43),(0x52b36639f7a50e9244,32,47),(0x34dbec49f51a04e574,32,49),(0x115cf539e85d980e0a8,32,54),(0xf00db753e97d30acd0,33,36),(0x8da843be0705c6298,33,51),(0x388c4c0381b1570bd8,33,52),(0x22949a30b234ccb632,33,54),(0xd3b7914e19118c7518,35,35),(0xc0a6ff9b6648a2c04,35,50),(0x16dc42388d3f9dac30,36,38),(0x389ba656931d0a515,38,46),(0x24d4c47b15742ec8f,38,49),(0x6352279c33312fa66,39,49),(0xf575817cb3e5589cd,40,46),(0x930e10cf77c08d7f2,40,47),(0x757f9f2911d4ec19b,40,49),(0x53aa2f57e93de8d81,40,51),(0x282faacde886fc6bb7,40,53),(0x38824c0eea51e8764,42,53),(0x100aa406a76acf62f65,43,43),(0x510459ef7d93c4a1ee,43,47),(0x129fca50114bfe00e56,45,52),(0x2120dbd02b628263e4,47,51),(0xde5fea3d8da17af5ef,48,54),(0x5369c0096a09993cda,51,51),(0x16af5a452bba61431,51,52),(0x93beea60669989ef7f,53,54)]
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
theorem conclusion : AffineWireTree.Solves t4847 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4847

namespace W113Vega13.C00.N4850
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4850
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4850.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x4c37e69e094e9086a6,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x17ff837e683678640c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x11e63a666d5a2f9a8a,0x1001010121100,[.raw 2 0x1f7775f 12 0x13702013301320130022408]⟩,⟨2,0x5d0ab178c542c63e20,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc47020d8523ba3a14,0x1001010111200,[.raw 2 0x1f7757f 10 0x1370201360130012c06]⟩,⟨2,0xb35efb071837e8e7c,0x1001010111201,[.raw 2 0x1f7757d 10 0x1370136012c06013002]⟩,⟨2,0x5a6ec895c46707e88,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b020136012f012e022c08]⟩,⟨2,0x12d39f5e293de8950,0x1001010101120,[.raw 2 0x1f7775f 35 0x37371e362d350f34193314310f2e0f2d01270a1f0a16020e6919013301320130022408]⟩,⟨2,0x53e27db4a537994d4c,0x110201000110,[.raw 2 0x35fdfd7 23 0x13002233623350a330a3202280e1f0a1d061a0e183c13]⟩,⟨2,0x14926fe6e800f30cb0,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201370136012c06]⟩,⟨2,0x4d9fe12e764b06860,0x1000110121100,[.raw 2 0x1fd775f 12 0x13702240401330132013006]⟩,⟨2,0x3b388df8ed9aa1482a,0x1001010100120,[.raw 2 0x1f777df 33 0xa370f36283514311430041a021802150211020f080e41170133012f012c022408]⟩,⟨2,0x22fae5a19a579ec1cc,0x110101211101,[.raw 2 0x35ddd5d 43 0x5bc3602de3202de2b1a2a132802de2302ca2104e22002981f02981c01be1a018c1901d20e11b11b013502]⟩,⟨2,0x48ac0acf43b3731b56,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1eb14451fb4e5f9178,0x1001010110021,[.raw 2 0x1f775fd 23 0x5360a350532052b021f021d021a0219020d0f13012d02]⟩,⟨2,0x13239d29918fa36614,0x111001020011,[.raw 2 0x357dff5 12 0x13301320130060137022404]⟩,⟨2,0xa26ec131955da248,0x110101011021,[.raw 2 0x35ddd7d 33 0x133012f012c0224080a370f36283514311430041a021802150211020f080e4117]⟩,⟨2,0x313b463aae5fc0538c,0x1001010200011,[.raw 2 0x1f77ff5 26 0x1360135012c06012a012901280127012614214620141a01af11]⟩,⟨2,0x124a2d2c945cf6367c,0x110101010021,[.raw 2 0x35dddfd 35 0x1330132013002240837371e362d350f34193314310f2e0f2d01270a1f0a16020e6919]⟩,⟨2,0x37413a4352e8cf22,0x111021000011,[.raw 2 0x357dff5 8 0x12c020137022404]⟩,⟨2,0x51e79091cb0002ed2,0x1010200111,[.raw 2 0x3f77fd5 35 0x1360131012c06053605350a340a3305300a2f0a2e012814240a230820040d0a0c1e1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4850.length) := [(0xb442f5e7ec1aab956,3,38),(0x9dd00d49d575c83fb,6,40),(0x1983c510662c5efd44,13,13),(0x683d0c3e91eb15279,13,40),(0x241f6feec01f2df4c,13,47),(0xfbd38dac16ab55acb4,13,51),(0x8b0b6a0755fed539e4,13,52),(0x3c2927153cea5c03b4,14,14),(0x393efc3076c485b300,14,22),(0x32ffcde707a0e2b0dc,14,31),(0x149f87213e24f25aa4,14,40),(0x33c71d75495d766536,14,52),(0x77fd9178091059f43c,15,54),(0x50936a01381c3ac642,16,55),(0x2bed09aae8f859b74,17,51),(0x3435fc8ed4b427bd88,17,54),(0x2e098eb62b87c6d82c,18,55),(0x8242698b2d00c67b4,19,51),(0xdf2d41114504c666c,20,32),(0x7a9c52551e7a357526,21,53),(0x62c9cb3069d42f6ca8,22,31),(0x18fba8efc8ac3a15f2,22,43),(0x6e7cb5f24dcc5bb0a,22,49),(0x86d8a23e33821d0592,22,55),(0x167ac6dd59986788c,23,23),(0x4a7c2cee23c3ab6f58,23,29),(0x5a699c285ac931142,23,40),(0x55194ce4593aa7d04a,23,51),(0xaf39172e5cc7fe810,24,28),(0x541eb75e54059a7a4,24,32),(0x17ebcc188863a47b59,24,40),(0xdd61d870b42ebc50,25,29),(0x15cf9aa6da274b1ab,25,40),(0x8192aad2f1746cea74,25,47),(0x2faf18779e26db29cc,25,51),(0x119be0cefd4c784028,25,52),(0x1bf437e4759b9f105e,25,53),(0x1498f7e4ac200c43988,26,53),(0xf1c3e122a4c8764b62,26,54),(0x1d71090270d40695f8,27,31),(0x22e112149387ce0ed8,28,32),(0x8fa29b978f3b5f20,28,38),(0x72c8b92d096589c34,29,32),(0x29ffb3bfa0bc7b74,29,38),(0x77c842eb071319e492,29,46),(0x3f97008eadb52567a,29,48),(0x55932de0e3cc002b0,31,31),(0x7e1db3acd1e74a44e,31,38),(0x27a7db77331d59872,31,39),(0x555b0cf67984f6faa,31,40),(0x133200c8094dbe46f0,31,52),(0x523388096fce34a878,32,32),(0xd5082f04af2162799,32,40),(0x588005d738b61e480e,32,43),(0xaedd324f6d3ccc547,33,40),(0xcc92e0951d98011afe,33,52),(0xcdcf7d14cc713dd84,36,38),(0x4da29cfaee141481d,38,45),(0x44dcf0381bdbe3e6ad,38,53),(0x1b4010a9a17672af5b,38,54),(0x19f57d69941ce8a41c,39,48),(0x6b87c6a88c9c70aef,39,51),(0x123bbb1954a0ec5f88,39,55),(0x1899c09800d6a16166,40,50),(0x20d8c0f08ebbe2762,40,55),(0x61ba8ffc1aca8a600,41,47),(0xdd8cc3c3203fa07e8,42,49),(0x1087f74fdc57d6ebd9,42,54),(0x355b0cd027c1f8556,42,55),(0x69e4490c03b0225c9d,43,43),(0x73f7735cd57bb7b948,43,54)]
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
theorem conclusion : AffineWireTree.Solves t4850 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4850

namespace W113Vega13.C00.N4851
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4851.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x68b9596182b6a8,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b023237323519341933042801270a1f0a190a16320e1e0d01e117]⟩,⟨2,0x30d7a825137290,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x34f637afe6b54c,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d0205360a350532052b021f021d021a0219020d0f13]⟩,⟨2,0x192e0705560e48,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x8ce25ea2f490,0x1001010110021,[.raw 2 0x1f775fd 23 0x5360a350532052b021f021d021a0219020d0f13012d02]⟩,⟨2,0xeff19561c6b3c,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013502]⟩,⟨2,0x24f61cdbb3ef58,0x1211011000011,[.raw 2 0x1d75ff5 28 0x3237323519341933042801270a1f0a190a16320e1e0d01e117012b02]⟩,⟨2,0x228c33cec6dc9c,0x1001010200011,[.raw 2 0x1f77ff5 26 0x1360135012c06012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4851.length) := [(0x1106dfd58d776f0,3,15),(0x10466999f9781f6,3,32),(0xbc024f84021a60,6,29),(0xddb139f0d39dac,6,55),(0x4a56cb2f8eff58,7,50),(0x2fd5d3142a88b0,12,14),(0x6fc9255e4c128,13,40),(0x3431686b5c0100,13,50),(0x86e84eb8218fec,13,51),(0xd407d8e5183dd8,13,53),(0x2f6bc71e789198,14,14),(0x4577855152a308,14,24),(0x36b4bf32d46b60,14,31),(0x649453e94af48,14,36),(0x4d0dad41ccb70,14,40),(0x4b5da166a2a480,14,52),(0x937907f4468774,14,53),(0x6a416b7119e1f4,15,47),(0x1329626a263c58,15,51),(0x986984a1d65ec,17,54),(0x20a4364b7edccc,18,54),(0x92e6d6f5b1058,22,24),(0x27de7642764440,22,31),(0x4e2813b25f708,22,49),(0x2323dbbccd5a80,22,54),(0x12e375fc37b668,23,32),(0x875de6cf06a0,24,38),(0x6c2664d4a1550,24,39),(0x111b599a6636e8,24,40),(0x425c5478fae75c,24,45),(0x6e64aff0122d84,24,46),(0x1305a19d70fe20,24,51),(0x40345b30338164,24,52),(0x2c5b46eedda10,25,29),(0x593a43e5d546e0,25,47),(0x29ef92b997ff30,25,50),(0x2e425ef590abcc,25,51),(0x517812fc9daad4,25,55),(0x1bdde9bdb9f64,26,47),(0x236504c615e48,28,31),(0xa447bf27fe272,28,32),(0x258929a0c8dcc8,30,49),(0x9e077aa0a4338,31,31),(0x2e552d08ed662,31,32),(0xbb2cc2c78a1c,31,40),(0x1291a7a18fdc60,31,43),(0x14e766edaa909c,31,44),(0x2a22f13f285d48,31,52),(0xad640035865a0,31,55),(0x3ad97fd6142430,32,32),(0x518c0215e4d0f,32,40),(0x54e777a9dc9a44,32,43),(0x89a3bf43264b27,32,49),(0xa49844f6b4c765,32,53),(0xf399fab28911cf,32,55),(0xb320aef5ab98c,33,40),(0x477fc176d6d964,33,51),(0xa1c8c81d1cc550,33,52),(0x1aea5cc848b370,33,53),(0x7c08447a9fc188,33,55),(0x7b6355b7b62614,34,49),(0x120236aed5948d0,35,54),(0x8b5590b4a1cf4,36,51),(0x1fe4fbe6231c2,40,49),(0x78d80b312584,42,54),(0x45aac85a50e7a,43,47),(0x20835ee4703a96,43,49),(0xc70bf890474b98,43,54),(0x3216ed5c87ea5a,49,49),(0xb97c2c547340e,49,50),(0xf4b191412f3b4e,49,53),(0x101feebff8a5d8a,49,54),(0x45aac85a50e7a,51,51),(0x9d417ee5eaad6,51,52),(0xc613e6b4a3c85a,51,53),(0x96cd7610020810,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4851 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4851

namespace W113Vega13.C00.N4853
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4853
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4853.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3241552cc6a20c8efc866,0x110201000110,[.raw 2 0x35fdfd7 27 0x13002233532330f320328018c24081d021a2a180e16018c007d15]⟩,⟨2,0x615c9ff3f5d121e97732,0x1001010111200,[.raw 2 0x1f7757f 8 0x137020130020004]⟩,⟨2,0x17a726ae23250b204f5b8,0x1001210111000,[.raw 2 0x1f7757f 27 0x5361935143305320f2f01281e24041f021d10182d150130020004]⟩,⟨2,0x29e4e22abf9f62f7ed740,0x1001010111201,[.raw 2 0x1f7757d 8 0x137020004013002]⟩,⟨2,0x8a0e58a87314da91ee196,0x110201000111,[.raw 2 0x35fdfd5 27 0x13002000405361935143305320f2f01281e24041f021d10182d15]⟩,⟨2,0x15660c626dfb2767172b4,0x1001010111021,[.raw 2 0x1f7757d 23 0x1e350a330532052f01280a240821021f0c1a2313013002]⟩,⟨2,0xb97b16222d47e4af1a1a,0x110101001121,[.raw 2 0x35ddf5d 10 0x12d0200040135020404]⟩,⟨2,0x45d7fe7d1f09ee9a09d8a,0x1001010100121,[.raw 2 0x1f777dd 16 0x131020c02000601360133012f022408]⟩,⟨2,0x2b9edb9b5089e58d87670,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02012f012e012c020008]⟩,⟨2,0x9002638dd483b754effd2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x37aca7404a87fcf0fba82,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110135020004]⟩,⟨2,0x8196ea96f07b343cc708,0x1001010101120,[.raw 2 0x1f7775f 23 0x13701340131012e02030200020d013301320130022408]⟩,⟨2,0x256da8e74781ea11ffea0,0x1001010110021,[.raw 2 0x1f775fd 23 0xa350532052b0a24021d041a0219020d0a001413012d02]⟩,⟨2,0xd59e391996790f32d986,0x110101011021,[.raw 2 0x35ddd7d 14 0x133012f012c0224080135020204]⟩,⟨2,0x3d82b59c98ea96ce17b24,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x3f13d2b4dea43ecb10664,0x1001010200010,[.raw 2 0x1f77ff7 17 0x13502192b01280a2102200a150a001e0d]⟩,⟨2,0x581b5c0697b2020ca90a,0x1001010200011,[.raw 2 0x1f77ff5 24 0x135020004012a012901280127012614214620141a01af11]⟩,⟨2,0x44e81791be34bd1bb878,0x110101010021,[.raw 2 0x35dddfd 23 0x13301320130022408013701340131012e02030200020d]⟩,⟨2,0x23209218340926f1e08a6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x338066239865381b62546,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x3c79266cc2438724e926,0x111021000011,[.raw 2 0x357dff5 8 0x12c020137022404]⟩,⟨2,0xc004be62cff004f7de4c,0x1010200111,[.raw 2 0x3f77fd5 33 0x13102000405350a340a3305300a2f052e012814240a2308200219020d140c1e1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4853.length) := [(0x18122802b46916267e604,0,42),(0xaeac207535800c98f794,3,38),(0xc8ea24bdec3e01b443348,6,29),(0x4c063d2209b1a4dfa244,13,14),(0x29920fddb074f093c060,13,23),(0x15e01df7adcc7ffa170bd8,13,51),(0x261b54059b776bbe46a28,14,29),(0x5e531c62fdcf57ed8c940,14,31),(0x9cf1c2618361308303ae,14,40),(0x9794cec29878afed50994,14,44),(0x6caeae6bc52aa9aed4a3a,14,50),(0x15d3fde426cfabd006ac5a,14,52),(0x10ae8e2fae63fbee67baaa,14,53),(0x64500c5d933cddab42e7e,15,47),(0x1f2682c31ea8d55f51c52,15,52),(0xaea26a6d1fe1daf4358a,16,47),(0x4e3fb8fed99d85288416a,16,55),(0x9d35c6ab776e48096a870,17,36),(0x6e9645160c9ecec94704c,17,43),(0x21d7c459ce5ded3c6373c,18,25),(0x10017d37ad4cef54bb5b8,18,47),(0xc1633ce0edde0503627fc,18,55),(0x2049a6f95c0d999210c4e,19,47),(0x1ab92892158aa07df357e,21,50),(0x62764bd13b03e15411b10,21,53),(0x4269e68f5b8ff283cfa0c,22,31),(0x11082118fe8d1f50941d00,22,36),(0x3bf3b5070bac24d11987c,22,43),(0x65af584397dd2eb81ce8c,22,49),(0x215ee53118613cffd10a,22,50),(0x15530d0007cc386167b604,22,55),(0x47532985b68157eb2cd84,23,29),(0xae9e7597b4903d34d43e,23,40),(0xb4856d3f29e81f789d4b4,23,54),(0x19b7460fb9bfbe9f68620,24,32),(0x554098716e8c8f4f1d62,24,38),(0x92477174b6250a6bc0e,24,39),(0xfde2d947eed03622b134,24,40),(0xdae0c45b78e0d8c8dbf2,24,43),(0xf8f1e88f48431b7a6c1c2,24,53),(0x15ce0fd3c367fede4c3b44,25,47),(0xa81a12722685c12ac21d0,25,51),(0x8856f4e25d53a5ca1a630,25,53),(0x2b78f4d60fced508f3b6c,26,53),(0x1b170de34b0e9ecddd3cc,28,32),(0x36d67b6af4c3ff77635a6,30,47),(0x1f7127bbe4afa801e21b0,31,31),(0x56546b95d1a612238094,31,40),(0x4094beb2bb2e16be204d6,31,45),(0x465129abb3962345b9fc2,31,54),(0x41e61a35b5cc255d0f6c8,32,32),(0x2f224f4a081889d42ab4,32,40),(0x3cf37ab2ee3bba749bd32,32,45),(0x1ab119dc44c5729eb79bc,32,47),(0x1add57732f27efd729822,33,40),(0x1f09e9d760e807cde7c59a,33,52),(0xda484058d6eeac6d643b6,33,53),(0x2e114d86d91cd326fd5e,36,38),(0x1b558d332ac0b0d2637e,38,40),(0xa50f876352448803fa57,38,52),(0x30303af299b3b564de941,38,53),(0x22c2814796172234df3d4,39,48),(0xed9fc2b72714b5c1cddb,39,55),(0x161bc500fa208dc19dc0e,40,50),(0x1912dccee7d7998d1e6dc,40,55),(0x319a7e219cc949ca4a1b,42,49),(0x39762765dfc611d13140,42,55),(0x1d361722da2159ffad01ab,43,43),(0x11fd3364a2737b385b110a,49,49),(0x1818e1a27dbb2eaa87efdf,52,55)]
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
theorem conclusion : AffineWireTree.Solves t4853 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4853

namespace W113Vega13.C00.N4854
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4854
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4854.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3ab14c0cc,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b023237323519341933042801270a1f0a190a16320e1e0d01e117]⟩,⟨2,0x1c9849c78,0x110201000111,[.raw 2 0x35fdfd5 29 0x1300200040537053619350f3305320a2f012814240421021f10182817]⟩,⟨2,0x11d482f3d,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013502]⟩,⟨2,0xa1fa2fd9,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x7b523dfe,0x1001210111000,[.raw 2 0x1f7757f 29 0x537053619350f3305320a2f012814240421021f101828170130020004]⟩,⟨2,0xde050e5e,0x1001010200011,[.raw 2 0x1f77ff5 24 0x135020004012a012901280127012614214620141a01af11]⟩,⟨2,0xe2fa22f0,0x1001010200111,[.raw 2 0x1f77fd5 31 0x131020c0200060537053619350f3305320a2f0128142404211020021f2817]⟩,⟨2,0x170cf18c9,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0xab23619d,0x1211011000011,[.raw 2 0x1d75ff5 28 0x3237323519341933042801270a1f0a190a16320e1e0d01e117012b02]⟩,⟨2,0xd2ba5013,0x1001010110021,[.raw 2 0x1f775fd 21 0xa3705350532052b041a02190218020d0f11012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4854.length) := [(0x53515fba,2,18),(0xeeaca37a,2,22),(0x6fcad4d66,2,43),(0x47e132d92,2,49),(0x24e9183072,2,53),(0x6da7448e4,3,13),(0x467be4860,3,31),(0x2bf68f972,3,32),(0x3c4ce294,3,33),(0x727252aaa,4,55),(0x12e87afd,6,38),(0x2d6a7784d,6,50),(0x24f96c26e,13,14),(0x13de8b082,13,23),(0x5230b6df,13,40),(0x396c7a4ef,13,47),(0x59268ec31,13,51),(0x68eb7004,13,52),(0x773af6cf,13,54),(0x28219e630,13,55),(0x7005d9ec,14,22),(0x4b57a8d2,14,23),(0x2b932224,14,24),(0x2061f69ba,14,31),(0x58472af81,14,52),(0x3f5915971,14,53),(0x2150cfcfd,14,54),(0x1e1a2e756,14,55),(0x831a63e0,15,47),(0x30dc6f15,15,51),(0xc84099e4,18,33),(0x121d5ce7a,22,31),(0x7f6ca41a,23,32),(0x2ed294538,24,32),(0x638e75e1,24,38),(0x87330830,24,40),(0x4ac7eb55c,24,46),(0xa4912298,24,51),(0x7704650ec,24,52),(0x1a88b7811,24,54),(0xfa3ca901,25,47),(0x8687f57e,25,49),(0x23fd440ea,25,50),(0x37927a6c9,25,51),(0x24aa0fd15,25,53),(0x3cb506292,25,55),(0xa47be996,26,35),(0x190b07363,26,43),(0x151aeef87,26,47),(0x44994b04,31,31),(0x9c198b2d,31,47),(0xf65b05d,31,50),(0x2864d7aa,31,51),(0xf65b05d,31,52),(0x73b4b383,31,55),(0x1d20ca098,32,32),(0x5180c874,32,40),(0x5ca18202,32,43),(0x46aa6afc2,32,45),(0x1924d4507,32,49),(0x73b4b383,32,51),(0x3c883ea75,32,53),(0x7139427a2,32,55),(0x18d04883,33,40),(0x1b5629524,33,43),(0x4f24d472e,33,52),(0x488f91005,33,55),(0x11798085b0,35,43),(0x1119525105,35,47),(0x19b35c7f7,36,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4854 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4854

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve4854 : AffineWireTree.Solves t4854 goal := N4854.conclusion
theorem solve4853 : AffineWireTree.Solves t4853 goal := N4853.conclusion
theorem solve4852 : AffineWireTree.Solves t4852 goal := AffineWireTree.combine t4852 l4852 goal solve4853 solve4854
theorem solve4851 : AffineWireTree.Solves t4851 goal := N4851.conclusion
theorem solve4850 : AffineWireTree.Solves t4850 goal := N4850.conclusion
theorem solve4849 : AffineWireTree.Solves t4849 goal := AffineWireTree.combine t4849 l4849 goal solve4850 solve4851
theorem solve4848 : AffineWireTree.Solves t4848 goal := AffineWireTree.combine t4848 l4848 goal solve4849 solve4852
theorem solve4847 : AffineWireTree.Solves t4847 goal := N4847.conclusion
theorem solve4846 : AffineWireTree.Solves t4846 goal := N4846.conclusion
theorem solve4845 : AffineWireTree.Solves t4845 goal := AffineWireTree.combine t4845 l4845 goal solve4846 solve4847
theorem solve4844 : AffineWireTree.Solves t4844 goal := AffineWireTree.combine t4844 l4844 goal solve4845 solve4848
theorem solve4843 : AffineWireTree.Solves t4843 goal := N4843.conclusion
theorem solve4842 : AffineWireTree.Solves t4842 goal := N4842.conclusion
theorem solve4841 : AffineWireTree.Solves t4841 goal := N4841.conclusion
theorem solve4840 : AffineWireTree.Solves t4840 goal := N4840.conclusion
theorem solve4839 : AffineWireTree.Solves t4839 goal := N4839.conclusion
theorem solve4838 : AffineWireTree.Solves t4838 goal := AffineWireTree.combine t4838 l4838 goal solve4839 solve4840
theorem solve4837 : AffineWireTree.Solves t4837 goal := N4837.conclusion
theorem solve4836 : AffineWireTree.Solves t4836 goal := AffineWireTree.combine t4836 l4836 goal solve4837 solve4838
theorem solve4835 : AffineWireTree.Solves t4835 goal := AffineWireTree.combine t4835 l4835 goal solve4836 solve4841
theorem solve4834 : AffineWireTree.Solves t4834 goal := AffineWireTree.combine t4834 l4834 goal solve4835 solve4842
theorem solve4833 : AffineWireTree.Solves t4833 goal := N4833.conclusion
theorem solve4832 : AffineWireTree.Solves t4832 goal := N4832.conclusion
theorem solve4831 : AffineWireTree.Solves t4831 goal := N4831.conclusion
theorem solve4830 : AffineWireTree.Solves t4830 goal := N4830.conclusion
theorem solve4829 : AffineWireTree.Solves t4829 goal := AffineWireTree.combine t4829 l4829 goal solve4830 solve4831
theorem solve4828 : AffineWireTree.Solves t4828 goal := AffineWireTree.combine t4828 l4828 goal solve4829 solve4832
theorem solve4827 : AffineWireTree.Solves t4827 goal := AffineWireTree.combine t4827 l4827 goal solve4828 solve4833
theorem solve4826 : AffineWireTree.Solves t4826 goal := N4826.conclusion
theorem solve4825 : AffineWireTree.Solves t4825 goal := N4825.conclusion
theorem solve4824 : AffineWireTree.Solves t4824 goal := AffineWireTree.combine t4824 l4824 goal solve4825 solve4826
theorem solve4823 : AffineWireTree.Solves t4823 goal := AffineWireTree.combine t4823 l4823 goal solve4824 solve4827
theorem solve4822 : AffineWireTree.Solves t4822 goal := AffineWireTree.combine t4822 l4822 goal solve4823 solve4834
theorem solve4821 : AffineWireTree.Solves t4821 goal := AffineWireTree.combine t4821 l4821 goal solve4822 solve4843
theorem solve4820 : AffineWireTree.Solves t4820 goal := N4820.conclusion
theorem solve4819 : AffineWireTree.Solves t4819 goal := N4819.conclusion
theorem solve4818 : AffineWireTree.Solves t4818 goal := N4818.conclusion
theorem solve4817 : AffineWireTree.Solves t4817 goal := AffineWireTree.combine t4817 l4817 goal solve4818 solve4819
theorem solve4816 : AffineWireTree.Solves t4816 goal := AffineWireTree.combine t4816 l4816 goal solve4817 solve4820
theorem solve4815 : AffineWireTree.Solves t4815 goal := N4815.conclusion
theorem solve4814 : AffineWireTree.Solves t4814 goal := N4814.conclusion
theorem solve4813 : AffineWireTree.Solves t4813 goal := AffineWireTree.combine t4813 l4813 goal solve4814 solve4815
theorem solve4812 : AffineWireTree.Solves t4812 goal := N4812.conclusion
theorem solve4811 : AffineWireTree.Solves t4811 goal := N4811.conclusion
theorem solve4810 : AffineWireTree.Solves t4810 goal := AffineWireTree.combine t4810 l4810 goal solve4811 solve4812
theorem solve4809 : AffineWireTree.Solves t4809 goal := AffineWireTree.combine t4809 l4809 goal solve4810 solve4813
theorem solve4808 : AffineWireTree.Solves t4808 goal := AffineWireTree.combine t4808 l4808 goal solve4809 solve4816
theorem solve4807 : AffineWireTree.Solves t4807 goal := N4807.conclusion
theorem solve4806 : AffineWireTree.Solves t4806 goal := N4806.conclusion
theorem solve4805 : AffineWireTree.Solves t4805 goal := AffineWireTree.combine t4805 l4805 goal solve4806 solve4807
theorem solve4804 : AffineWireTree.Solves t4804 goal := AffineWireTree.combine t4804 l4804 goal solve4805 solve4808
theorem solve4803 : AffineWireTree.Solves t4803 goal := AffineWireTree.combine t4803 l4803 goal solve4804 solve4821
theorem solve4802 : AffineWireTree.Solves t4802 goal := AffineWireTree.combine t4802 l4802 goal solve4803 solve4844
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
    have v4452 : Valid t4452 x := by
      refine push_valid 38 t4451 ⟨l4451, false⟩ x v4451 ?_
      change 0 ≤ evalLinear l4451 x
      rw [e4451]
      exact hpos 3398 (by decide)
    have e4452 : evalLinear l4452 x = signedMass w 7513 := eval_mask w 7513 l4452 (by decide +kernel)
    have v4800 : Valid t4800 x := by
      refine push_valid 38 t4452 ⟨negLinear l4452, true⟩ x v4452 ?_
      change 0 < evalLinear (negLinear l4452) x
      rw [evalLinear_neg, e4452]
      exact neg_pos.mpr (hneg 7513 (by decide))
    have e4800 : evalLinear l4800 x = signedMass w 5809 := eval_mask w 5809 l4800 (by decide +kernel)
    have v4801 : Valid t4801 x := by
      refine push_valid 38 t4800 ⟨l4800, false⟩ x v4800 ?_
      change 0 ≤ evalLinear l4800 x
      rw [e4800]
      exact hpos 5809 (by decide)
    have e4801 : evalLinear l4801 x = signedMass w 2651 := eval_mask w 2651 l4801 (by decide +kernel)
    have v4802 : Valid t4802 x := by
      refine push_valid 38 t4801 ⟨l4801, false⟩ x v4801 ?_
      change 0 ≤ evalLinear l4801 x
      rw [e4801]
      exact hpos 2651 (by decide)
    exact solve4802 x (fun j => hw.nonneg _) (weights_mass w hw) v4802
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
