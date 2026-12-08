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
def t4855 := AffineClosure.negative t4801 l4801
def l4855 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1]
def t4856 := AffineClosure.positive t4855 l4855
def l4856 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t4857 := AffineClosure.positive t4856 l4856
def l4857 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4858 := AffineClosure.positive t4857 l4857
def l4858 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4859 := AffineClosure.positive t4858 l4858
def l4859 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4860 := AffineClosure.positive t4859 l4859
def l4860 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t4861 := AffineClosure.positive t4860 l4860
def l4861 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4862 := AffineClosure.positive t4861 l4861
def l4862 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t4863 := AffineClosure.positive t4862 l4862
def t4864 := AffineClosure.negative t4862 l4862
def t4865 := AffineClosure.negative t4861 l4861
def l4865 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4866 := AffineClosure.positive t4865 l4865
def t4867 := AffineClosure.negative t4865 l4865
def t4868 := AffineClosure.negative t4860 l4860
def t4869 := AffineClosure.negative t4859 l4859
def l4869 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t4870 := AffineClosure.positive t4869 l4869
def t4871 := AffineClosure.negative t4869 l4869
def t4872 := AffineClosure.negative t4858 l4858
def t4873 := AffineClosure.negative t4857 l4857
def l4873 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t4874 := AffineClosure.positive t4873 l4873
def l4874 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t4875 := AffineClosure.positive t4874 l4874
def l4875 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t4876 := AffineClosure.positive t4875 l4875
def l4876 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t4877 := AffineClosure.positive t4876 l4876
def l4877 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t4878 := AffineClosure.positive t4877 l4877
def t4879 := AffineClosure.negative t4877 l4877
def t4880 := AffineClosure.negative t4876 l4876
def l4880 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4881 := AffineClosure.positive t4880 l4880
def l4881 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t4882 := AffineClosure.positive t4881 l4881
def t4883 := AffineClosure.negative t4881 l4881
def l4883 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4884 := AffineClosure.positive t4883 l4883
def t4885 := AffineClosure.negative t4883 l4883
def t4886 := AffineClosure.negative t4880 l4880
def t4887 := AffineClosure.negative t4875 l4875
def l4887 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4888 := AffineClosure.positive t4887 l4887
def l4888 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4889 := AffineClosure.positive t4888 l4888
def t4890 := AffineClosure.negative t4888 l4888
def t4891 := AffineClosure.negative t4887 l4887
def l4891 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4892 := AffineClosure.positive t4891 l4891
def t4893 := AffineClosure.negative t4891 l4891
def t4894 := AffineClosure.negative t4874 l4874
def l4894 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4895 := AffineClosure.positive t4894 l4894
def l4895 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4896 := AffineClosure.positive t4895 l4895
def t4897 := AffineClosure.negative t4895 l4895
def t4898 := AffineClosure.negative t4894 l4894
def l4898 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4899 := AffineClosure.positive t4898 l4898
def t4900 := AffineClosure.negative t4898 l4898
def t4901 := AffineClosure.negative t4873 l4873
def l4901 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4902 := AffineClosure.positive t4901 l4901
def t4903 := AffineClosure.negative t4901 l4901
def l4903 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4904 := AffineClosure.positive t4903 l4903
def t4905 := AffineClosure.negative t4903 l4903
def l4905 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4906 := AffineClosure.positive t4905 l4905
def t4907 := AffineClosure.negative t4905 l4905
def t4908 := AffineClosure.negative t4856 l4856
def l4908 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4909 := AffineClosure.positive t4908 l4908
def l4909 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,-1,1,1,-1,1,1]
def t4910 := AffineClosure.positive t4909 l4909
def l4910 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t4911 := AffineClosure.positive t4910 l4910
def t4912 := AffineClosure.negative t4910 l4910
def l4912 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4913 := AffineClosure.positive t4912 l4912
def t4914 := AffineClosure.negative t4912 l4912
def l4914 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t4915 := AffineClosure.positive t4914 l4914
def l4915 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4916 := AffineClosure.positive t4915 l4915
def l4916 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t4917 := AffineClosure.positive t4916 l4916
def t4918 := AffineClosure.negative t4916 l4916
def t4919 := AffineClosure.negative t4915 l4915
def t4920 := AffineClosure.negative t4914 l4914
def t4921 := AffineClosure.negative t4909 l4909
def l4921 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t4922 := AffineClosure.positive t4921 l4921
def l4922 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t4923 := AffineClosure.positive t4922 l4922
def l4923 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4924 := AffineClosure.positive t4923 l4923
def t4925 := AffineClosure.negative t4923 l4923
def l4925 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t4926 := AffineClosure.positive t4925 l4925
def t4927 := AffineClosure.negative t4925 l4925
def t4928 := AffineClosure.negative t4922 l4922
def t4929 := AffineClosure.negative t4921 l4921
def l4929 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t4930 := AffineClosure.positive t4929 l4929
def l4930 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t4931 := AffineClosure.positive t4930 l4930
def l4931 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t4932 := AffineClosure.positive t4931 l4931
def t4933 := AffineClosure.negative t4931 l4931
def t4934 := AffineClosure.negative t4930 l4930
def t4935 := AffineClosure.negative t4929 l4929
def l4935 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4936 := AffineClosure.positive t4935 l4935
def t4937 := AffineClosure.negative t4935 l4935
def t4938 := AffineClosure.negative t4908 l4908
def l4938 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4939 := AffineClosure.positive t4938 l4938
def l4939 : Linear 13 := ![1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t4940 := AffineClosure.positive t4939 l4939
def l4940 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t4941 := AffineClosure.positive t4940 l4940
def l4941 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4942 := AffineClosure.positive t4941 l4941
def t4943 := AffineClosure.negative t4941 l4941
def l4943 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,1]
def t4944 := AffineClosure.positive t4943 l4943
def l4944 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,1]
def t4945 := AffineClosure.positive t4944 l4944
def t4946 := AffineClosure.negative t4944 l4944
def t4947 := AffineClosure.negative t4943 l4943
def t4948 := AffineClosure.negative t4940 l4940
def t4949 := AffineClosure.negative t4939 l4939
def l4949 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4950 := AffineClosure.positive t4949 l4949
def t4951 := AffineClosure.negative t4949 l4949
def t4952 := AffineClosure.negative t4938 l4938
def l4952 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4953 := AffineClosure.positive t4952 l4952
def t4954 := AffineClosure.negative t4952 l4952
end W113Vega13.C00

namespace W113Vega13.C00.N4863
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4863
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4863.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4cadc,0x110010000121,[.raw 2 0x35f7fdd 23 0x13a020536052f142e052b0221061d02180a0c1e030f13]⟩,⟨2,537,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,59489,0x1011011000211,[.raw 2 0x1d75ff5 8 0x13b020604012b02]⟩,⟨2,63184,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2900c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x22d11,0x1010010200110,[.raw 2 0x1df7fd7 26 0x1390134012f012e02090531052c052b0221021c021704120f0f]⟩,⟨2,19430,0x120101000110,[.raw 2 0x37ddfd7 8 0x130020132020304]⟩,⟨2,0x1f571,0x120101001110,[.raw 2 0x37ddf57 6 0x12d02013202]⟩,⟨2,0x197a6,0x1010200110,[.raw 2 0x3f77fd7 29 0x1310205360a350a300a2f052e01280a2414230421021d021904121919]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4863.length) := [(6944,0,0),(13753,0,1),(13729,0,2),(13799,0,3),(13850,0,4),(13891,0,5),(13887,0,6),(13856,0,7),(13795,0,8),(13861,0,9),(13820,0,10),(13800,0,11),(13846,0,12),(6906,1,1),(13888,1,2),(13829,1,3),(13767,1,4),(13852,1,5),(13766,1,6),(13765,1,7),(13806,1,8),(13724,1,9),(13905,1,10),(13887,1,11),(13715,1,12),(6861,2,2),(13856,2,3),(13743,2,4),(14345,2,5),(13869,2,6),(13529,2,7),(13443,2,8),(13185,2,9),(14051,2,10),(14073,2,11),(13292,2,12),(6919,3,3),(13828,3,4),(13822,3,5),(13817,3,6),(13836,3,7),(13822,3,8),(13816,3,9),(13804,3,10),(13810,3,11),(13845,3,12),(0x9a48a,3,13),(0x84cf5,3,23),(0x10046b,3,24),(11134,3,38),(0x43b75,3,49),(83102,3,50),(0x3b5a61,3,55),(0xadd98,3,59),(6928,4,4),(13848,4,5),(13855,4,6),(13873,4,7),(13838,4,8),(13859,4,9),(13816,4,10),(13804,4,11),(13871,4,12),(6268,5,5),(13580,5,6),(14289,5,7),(14669,5,8),(14934,5,9),(13527,5,10),(13503,5,11),(14819,5,12),(6903,6,6),(13971,6,7),(14004,6,8),(14133,6,9),(13727,6,10),(13699,6,11),(14093,6,12),(0x155067,6,29),(0x7cb7a,6,36),(0x1e3e4e,6,52),(6831,7,7),(13550,7,8),(13456,7,9),(13950,7,10),(14022,7,11),(13462,7,12),(6635,8,8),(13132,8,9),(13978,8,10),(14010,8,11),(13227,8,12),(6473,9,9),(14100,9,10),(14126,9,11),(13010,9,12),(6835,10,10),(13658,10,11),(14073,10,12),(6814,11,11),(14119,11,12),(6545,12,12),(7503,12,25),(0x7ca06,12,48),(0x236ac6,12,54),(0x260e3,13,29),(0x23079,13,46),(0x2ba29,13,47),(0x45bdd,13,52),(0x1a933,13,54),(0xa6b18,13,59),(0x694bc,14,46),(0x31dc4,17,46),(39229,18,59),(28670,23,29),(29572,23,40),(76752,23,50),(0x44390,23,52),(95546,23,59),(29039,24,24),(62156,24,25),(0x2c5ba,24,29),(0x21b3f,24,33),(0x43b0d,24,36),(0xbb60f,24,46),(0x7afd3,24,47),(49047,24,52),(0x373ab,24,54),(0x10cdb0,24,59),(39186,25,29),(0x25614,25,34),(0x3e26d,25,36),(7890,25,40),(0x502f1,25,46),(0x20079,25,53),(94500,26,46),(10122,29,33),(0x21d46,29,47),(93927,29,54),(0x8953c,29,55),(46120,29,56),(0x56f15,29,59),(0x6a0ba,32,36),(0x4e2c3,32,47),(0x18929,33,34),(0x5e1f0,33,46),(5342,33,47),(0x2ade9,33,50),(0x2191c,33,52),(98301,33,53),(4113,33,56),(0x39f92,36,49),(0x32c346,36,59),(11957,40,54),(16763,40,59),(0x10e60a,44,59),(0x55d14,45,47),(0x1d14a,45,50),(37321,46,54),(0x2266fa,46,59),(0x7cbdc,47,49),(35965,47,52),(0x2fbb0,47,55),(0xe1a35,47,56),(0x114b6e,47,58),(94559,48,57),(0x1e4c2,50,54),(0x127de5,52,52),(0x9292e,53,59),(0x16cb2f,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(49096,![1,-3,-2,0,-2,0,2,3,3,0,3,-4,-2]),(31412,![1,-2,1,0,-4,1,1,-3,0,2,-1,1,1]),(29,![1,2,19,0,0,-40,-9,14,26,34,-10,-11,30])]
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
theorem conclusion : AffineWireTree.Solves t4863 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4863

namespace W113Vega13.C00.N4864
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4864
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4864.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4052e,0x210010000111,[.raw 2 0x3df7fd5 10 0x13a02013b020c020906]⟩,⟨2,0x251de,0x110020000111,[.raw 2 0x35fffd5 39 0x13a0202c53b7d347d2f02f72e02f72d02280826321d01fa1802e8171e1401b40d01fa0309fb1b]⟩,⟨2,44118,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x467c0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,13524,0x110010001121,[.raw 2 0x35f7f5d 23 0x13802053b05360530052f0f2e061d021a02180a0c0f13]⟩,⟨2,26424,0x1001010200110,[.raw 2 0x1f77fd7 31 0x131020c040a3b05380a3605340a3001280a230421021d021c021902161919]⟩,⟨2,0x1ae71,0x1001010201110,[.raw 2 0x1f77f57 18 0x131020c020306013b013601320130012c0a]⟩,⟨2,21730,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,79808,0x110101211001,[.raw 2 0x35ddd7d 31 0xa3b05380a3605340a3001280a230421021d021c0219021619190131020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4864.length) := [(14562,0,0),(27927,0,1),(27586,0,2),(27853,0,3),(28711,0,4),(28334,0,5),(26366,0,6),(27802,0,7),(27075,0,8),(28235,0,9),(27407,0,10),(27648,0,11),(28345,0,12),(13784,1,1),(27841,1,2),(27833,1,3),(27358,1,4),(27699,1,5),(28061,1,6),(28129,1,7),(28408,1,8),(28568,1,9),(27542,1,10),(27843,1,11),(27068,1,12),(13887,2,2),(27854,2,3),(27818,2,4),(27593,2,5),(28486,2,6),(27997,2,7),(28116,2,8),(27277,2,9),(28443,2,10),(27740,2,11),(28006,2,12),(13921,3,3),(27856,3,4),(27879,3,5),(27849,3,6),(27863,3,7),(27856,3,8),(27848,3,9),(27848,3,10),(27847,3,11),(27880,3,12),(0x2fbe7,3,23),(0x1c065,3,24),(72247,3,25),(0x10d6f0,3,26),(0x64560,3,32),(0x29422c,3,33),(31851,3,41),(0x55286,3,50),(0x1b51d9,3,51),(0x2fc9f,3,55),(13898,4,4),(28188,4,5),(27166,4,6),(28207,4,7),(28048,4,8),(28072,4,9),(27828,4,10),(27314,4,11),(27698,4,12),(13802,5,5),(28164,5,6),(28126,5,7),(28148,5,8),(26829,5,9),(28919,5,10),(27342,5,11),(28449,5,12),(14091,6,6),(27241,6,7),(27623,6,8),(28156,6,9),(27205,6,10),(28614,6,11),(27446,6,12),(13039,7,7),(27100,7,8),(28408,7,9),(27149,7,10),(29645,7,11),(27573,7,12),(13501,8,8),(28055,8,9),(27186,8,10),(28639,8,11),(28055,8,12),(14803,9,9),(26732,9,10),(27998,9,11),(27183,9,12),(14143,10,10),(28019,10,11),(28496,10,12),(13151,11,11),(27746,11,12),(13940,12,12),(80342,12,33),(0x1d97f6,12,47),(0x2c6a11,12,49),(0x211b9d,12,54),(35145,13,22),(0x1aaaf,13,54),(0x7adb3,14,36),(91337,14,46),(12819,14,47),(0x3fd33,14,52),(0x215e0,14,59),(0x1959f,17,47),(0xe4e10,18,47),(0x21eb9,22,24),(36725,22,58),(0x205a2,23,29),(0x2d2d3,24,29),(53262,24,45),(0x399df,24,46),(0x36169,24,47),(0x2c76c,24,49),(0xec626,24,52),(0x4f0a6,24,53),(0x5e446,24,54),(52345,29,29),(98972,29,32),(0x9655d,29,33),(0x8f57b,29,49),(0x671d9,29,50),(15533,29,54),(0x316bc,29,56),(0x4b4b1,29,59),(0x4543c,32,45),(27075,32,59),(0x1fef9,33,36),(0xbc56a,33,46),(0x14bc67,33,51),(0xdae05,33,53),(0x84d1b,33,59),(0x129dae,35,47),(0x33d4b9,36,49),(0x23b96e,36,50),(0x307e2,36,54),(0x529f3,43,45),(0x2b571,43,48),(0x7646b,45,49),(88439,45,50),(0xa8d62,46,47),(0x13d25f,46,49),(0x5f026,46,50),(0x9fa0f,46,54),(0xb61f8,47,49),(0x100a0b,47,51),(0x237e0,47,53),(0xb5bd8,49,52),(0x9ab4a,49,59),(27415,50,53),(0x19350,50,56),(0x1f17c,51,56),(0xb37f2,52,54),(0x90f7b,52,56),(0x2383d,53,54),(0x2d7b23,54,59),(0xa38c6,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(556,![17,-21,-6,0,-19,-11,16,40,37,1,17,-37,-16]),(30068,![1,-4,1,0,-3,2,0,-2,0,2,1,3,-2]),(355,![19,-24,-40,0,26,26,11,7,-35,-35,37,-1,5]),(0x2fd34,![0,3,1,0,0,-1,0,-3,-1,1,-1,1,4]),(662,![2,-23,14,0,-15,26,-22,-40,-1,11,-12,34,-25]),(1798,![40,-1,-13,0,19,0,-27,5,-6,17,-9,-7,2]),(1287,![9,-15,5,0,6,21,-14,-9,-8,-40,29,-8,21]),(36,![29,3,-26,0,23,-40,31,-35,22,-11,32,39,-9])]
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
theorem conclusion : AffineWireTree.Solves t4864 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4864

namespace W113Vega13.C00.N4866
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4866
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4866.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x46b08,0x110012000111,[.raw 2 0x35f7fd5 6 0x13702013a02]⟩,⟨2,34275,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13902013a02]⟩,⟨2,7887,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13902013a012c012b06]⟩,⟨2,22468,0x110010001121,[.raw 2 0x35f7f5d 27 0x13802053a05360530052f0f2e052b061d021902180a0c0a011417]⟩,⟨2,86495,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3cd04,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404012c02]⟩,⟨2,31719,0x1001010111200,[.raw 2 0x1f7757f 10 0x13b0201360130012c06]⟩,⟨2,15537,0x1110101211001,[.raw 2 0x15ddd7d 29 0x5360a350a300a2f052e01280a2414230421021d021904121919013102]⟩,⟨2,0x23ee5,0x1010010200110,[.raw 2 0x1df7fd7 26 0x1390134012f012e02090531052c052b0221021c021704120f0f]⟩,⟨2,67883,0x1010200110,[.raw 2 0x3f77fd7 29 0x1310205360a350a300a2f052e01280a2414230421021d021904121919]⟩,⟨2,5947,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,41980,0x101101211001,[.raw 2 0x375dd7d 26 0x531052c052b0221021c021704120f0f01390134012f012e0209]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4866.length) := [(20048,0,0),(41023,0,1),(41653,0,2),(41882,0,3),(41693,0,4),(40947,0,5),(40589,0,6),(40665,0,7),(41661,0,8),(41546,0,9),(40796,0,10),(41210,0,11),(39998,0,12),(20574,1,1),(41044,1,2),(41067,1,3),(41110,1,4),(40982,1,5),(41056,1,6),(41214,1,7),(41170,1,8),(41057,1,9),(41005,1,10),(40905,1,11),(41091,1,12),(20338,2,2),(40563,2,3),(40690,2,4),(41209,2,5),(41392,2,6),(41233,2,7),(40619,2,8),(40851,2,9),(41242,2,10),(41058,2,11),(41716,2,12),(20212,3,3),(40575,3,4),(41144,3,5),(41483,3,6),(41410,3,7),(40586,3,8),(40666,3,9),(41323,3,10),(41007,3,11),(41935,3,12),(20374,4,4),(41070,4,5),(41404,4,6),(41388,4,7),(40798,4,8),(40765,4,9),(41225,4,10),(40947,4,11),(41729,4,12),(0x456f2f,4,58),(20611,5,5),(40988,5,6),(40780,5,7),(40939,5,8),(41197,5,9),(41112,5,10),(41328,5,11),(40879,5,12),(20419,6,6),(40868,6,7),(41406,6,8),(41297,6,9),(40923,6,10),(41147,6,11),(40515,6,12),(20616,7,7),(41591,7,8),(41143,7,9),(40888,7,10),(40766,7,11),(40679,7,12),(0xe1784,7,56),(20478,8,8),(40709,8,9),(41177,8,10),(40761,8,11),(41748,8,12),(20427,9,9),(41222,9,10),(41096,9,11),(41562,9,12),(20497,10,10),(41158,10,11),(40811,10,12),(20689,11,11),(41183,11,12),(19934,12,12),(77526,13,49),(0x6a30c,13,52),(11671,13,56),(0x68978,14,46),(77376,14,48),(0x4496e,14,51),(0x1d04e,15,56),(3726,16,33),(0x29609,17,48),(0x2647f,18,48),(0x9537d,21,56),(0x191b8,22,52),(0x1f66b,23,52),(24094,24,29),(61196,24,47),(0x65e68,24,49),(0xdc31c,24,52),(0x5f3b4,24,54),(0x7d736,24,56),(0x3e070,24,58),(18533,25,29),(32060,27,56),(67446,29,33),(0xe7fc2,29,36),(92571,29,43),(0x97068,29,52),(0x58161,29,54),(90748,29,58),(0x34306,29,59),(94654,32,45),(76622,33,34),(0x4df04,33,36),(46441,33,43),(0x95990,33,51),(0x3e48e,33,53),(0xb7ee2,33,56),(0x294d8,33,57),(0x1427d8,34,59),(0xe7717,36,47),(0x1c7297,36,52),(0x247acd,36,54),(0x665f4,36,56),(0x1c06e2,36,59),(11201,40,49),(71179,40,54),(354,40,58),(6882,43,43),(0x46e01,43,45),(0x73b8b,43,48),(0x20bfc8,43,54),(0xa4638,45,46),(0x52bb8,45,48),(0x7e9cf,45,49),(29801,45,51),(45178,46,49),(0x16e8ac,46,52),(0x2ceabf,46,54),(0x65f35,47,47),(0xccb3f,48,49),(0x80868,48,51),(57895,48,54),(0x25cca,48,55),(0x8a105,48,56),(0xf460f,51,52),(0x58c83,51,59),(0x77d21,52,52),(0x1250c8,52,56),(0x5cc22,52,58),(0xd31f3,53,59),(0x95c15,54,57),(0x3e54d,56,57),(0xee687,57,59),(0xf6b6f,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(46814,![0,2,-1,0,1,-3,0,4,3,-1,-1,-4,0]),(364,![0,18,-9,1,10,-31,1,40,33,-11,-8,-37,3]),(0x2a04f,![1,-4,-1,0,-2,1,1,2,2,0,0,0,-3]),(188,![37,0,-23,-30,-22,5,19,14,-22,-17,10,-4,40])]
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
theorem conclusion : AffineWireTree.Solves t4866 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4866

namespace W113Vega13.C00.N4867
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4867
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4867.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x99b876769bbca077a898,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x10253bca0a27ec504bc4,0x1001010101120,[.raw 2 0x1f7775f 12 0x13a0135013106013b020404]⟩,⟨2,0x126359cc6b0dbf27db7e,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13902013a012c012b06]⟩,⟨2,0x1e755ca9ad5c3667e218,0x110012000111,[.raw 2 0x35f7fd5 6 0x13702013a02]⟩,⟨2,0x26fab05505bac46666c8,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13902013a02]⟩,⟨2,0x2e2028f713033d8356aa,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c04013b0204020306]⟩,⟨2,0x1d211d2c6b68958c0eb0,0x1001210110100,[.raw 2 0x1f775df 19 0x533052b021d02190418020e0a0d013b020304]⟩,⟨2,0x2201b22251ac224d41ea,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2a433db568d24c634b28,0x110201000110,[.raw 2 0x35fdfd7 19 0x130020a3b053805320219061802120a030a0f]⟩,⟨2,0x39fd441e1b8e196723f0,0x110201001011,[.raw 2 0x35fdf75 19 0x13b0203040533052b021d02190418020e0a0d]⟩,⟨2,0x33b99de1573a126f7074,0x110101010021,[.raw 2 0x35dddfd 12 0x13b020404013a0135013106]⟩,⟨2,0x7a7f9759e64cdf6165e,0x110101011021,[.raw 2 0x35ddd7d 12 0x13b02040203060131020c04]⟩,⟨2,0x24e9b40b66ba69ffc8d4,0x1001210111001,[.raw 2 0x1f7757d 19 0xa3b053805320219061802120a030a0f013002]⟩,⟨2,0x1320fafba07bbf6a2f4c,0x1011010200011,[.raw 2 0x1d77ff5 16 0x13b013a0135013201310a012b020604]⟩,⟨2,0x45185ac4ec8c75a913a,0x101011200011,[.raw 2 0x3775ff5 39 0x2933b02f73802f73705ee3102932e02f72c02932b04290b28281e01961902d41208e519012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4867.length) := [(0x229657603f8137306494,3,38),(0xcc42ed6211fc6922ae8,13,13),(0x30f899132ba0ad84054,13,14),(0x33193c3148433d2cbdc0,13,24),(0x51c52fe8c53ace663980,13,29),(0x34f07560e161e82b6390,13,33),(0x73fefa56b44ef4715938,13,56),(0x532ebef4099b10f7b234,14,24),(0x2d607072a794e3b61f8,14,31),(0x2d98fa1d902ced0d152,14,39),(0x9622998c8e2eb71e5d2,14,40),(0xc42b69f2f009c9759c60,14,46),(0x6e40251b533e555ac6e,14,51),(0x43a65cbe712d288b44fa,14,53),(0x107f0c13337f5fa2ca266,14,57),(0x279c440089424e7c9e04,15,47),(0xef65e993fd5ba233710,16,47),(0x16dcd24ff14e3a45f530,16,50),(0x255e1e644e2cb3277462,16,54),(0x5763bcaf8e7e88c9afc4,17,35),(0x2de4058c016874dd7652,17,43),(0x13fb7dfa88e66cf56dc,17,54),(0x261e3c2f92d062e5633c,17,58),(0x45a4c9135942f88a1d5c,18,35),(0x3b60c8b29b50188c833e,21,52),(0x18d757bf9172d5ea29ec,22,43),(0x339f1bec4e759b8131f4,22,46),(0x29f3805607b3ca7299e8,22,52),(0x77a68615519d46131c14,22,56),(0xbcfdd5abdf30d8cbbc,23,40),(0x4877ba4522e12af9f7de,23,50),(0x32d7365545574e64092,24,38),(0x321d35c314ae6e47f54,24,39),(0x144ca4e318efb95e2682,24,40),(0x13cb42f73d1108499660,24,46),(0x5901f5ae969b4044ec08,24,51),(0x384721da0a8bfd92d088,24,52),(0x1f8fa734cdd2adec2dd0,25,29),(0x376789030962ba650fb2,25,47),(0x87c68c78033ad9441384,25,58),(0x34a3cd519d71852c0444,26,35),(0x1657800ee76b10b16cc8,26,43),(0x2695755477d8e69ecd4a,26,53),(0x156ee3053dfbb05f9f32,29,43),(0x7cfc26daaf5b91fb2c84,29,59),(0x2e4beaae83372a986ee2,30,47),(0x235f89703039f8bd7836,31,50),(0x4a9f46fceb0e19a67332,31,52),(0x5e76eca25a3ee21a506,31,56),(0xc2d84cbc6a13441f9cec,32,43),(0x29d0a560f6d5b7d34076,32,47),(0x11a5599a18204593fc632,32,49),(0x2eb6e565b447af76e43c,32,52),(0x4435f30938da273d1494,32,54),(0x8e8e9e8182740015404e,32,59),(0x2c068ee263efec14cf6,33,39),(0xc4ddad0340d90049378,33,40),(0x39ee3a091265c826dd46,33,45),(0x57a8ed9c078adda1f956,33,46),(0xa2eed57e1f56ba768c28,33,53),(0x1bf6e609e3813877c5668,33,59),(0x11ead09c354c6801f3792,35,43),(0x124af4293486a40f0c1a,38,45),(0x8ec7b992832ec8b46cd,38,58),(0x234f7dafb0feb54f471e,38,59),(0x93f1f08dee73510ddbf,39,49),(0x5682cbce38757384c12,39,54),(0x44c15ed239187ba5e66,39,56),(0x1bca6229a885e502948e,40,50),(0xc19b4f2261314168c6b,40,55),(0xa2c1b7f9aebebe57151,42,49),(0x4944b26db11ccaa0df48,43,43),(0xd0547127a425d4861d82,43,47),(0x23b81efea36b0aa110ff,43,54),(0x753b63761785ebfb7b98,51,55),(0x7a349dd87271d9a29ce7,52,52),(0x4a888a8d0e6ead34f4b2,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4867 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4867

namespace W113Vega13.C00.N4868
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4868
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4868.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x7bbd38777471478,0x110012000111,[.raw 2 0x35f7fd5 8 0x137020139020c04]⟩,⟨2,0x55f55ad8dc1fafc,0x110010002111,[.raw 2 0x35f7fd5 8 0x138020139020c04]⟩,⟨2,0x5caa28cfc0a9c9c,0x110010001121,[.raw 2 0x35f7f5d 21 0x138020536052f142e052b0221061d02180a0c0f11]⟩,⟨2,0x17403cdbb191fe58,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8c4f0e7fff16610,0x1001010200110,[.raw 2 0x1f77fd7 29 0x131020c040539053805360a34053001280a2414230621021d04121917]⟩,⟨2,0x2e8c8d074407880,0x110101211001,[.raw 2 0x35ddd7d 29 0x539053805360a34053001280a2414230621021d041219170131020c04]⟩,⟨2,0xa15cc1d5923d88,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4868.length) := [(0xb7e58c61bea4790,13,29),(0x22da113dc0ddf070,13,36),(0x303acbba15ab8,13,40),(0x12935608c336a688,13,46),(0x1c5dfe3947345730,13,51),(0x503dd013b50bc3a0,13,53),(0x2e6828fecde28e80,14,36),(0xd5a96560af83e0,14,40),(0x2e940c294153838,15,29),(0x173e4ddc8e57ec80,15,57),(0x3114371bae41b38,16,29),(0x223e2048768aae28,16,54),(0xe18277df9665b10,17,47),(0x498244cd2217c00,18,47),(0x1148b8f022501520,18,48),(0x10b7473f0d1d200,20,24),(0x1dd2fa6a4fadeb4e,20,56),(0x352db6793a8c948,21,56),(0x24ccbf2ee6b73c0,22,24),(0x8a9982e5e4a5908,22,43),(0x224b2d4bf2ef938,22,47),(0xa31613b8be13b70,22,48),(0x575125b3d564e18,23,56),(0x9fff6ee34c6cd0,24,24),(0x1b2f1e76436099b8,24,29),(0x33698ca432e2d330,24,36),(0x59276843dd9a0498,24,46),(0x86f2dc15cd48448,24,47),(0x1a6340684513310,24,50),(0x21f585d8dcec96e8,24,51),(0x3cd41fec837379e0,24,53),(0xd9367d43e851bd0,24,56),(0x39c1b7660e069d30,24,57),(0x7bf640cf7ec98f8,25,29),(0xb72f996bda69ae8,25,52),(0xefa54bd24ab6050,25,57),(0x796d13e38383b60,26,53),(0x75facff7904fc4,27,57),(0x3db808093576874,29,29),(0x55ef7ce2290a648,29,33),(0x122a3cdc770c5a2c,29,36),(0x9f963ca49a2ed4,29,41),(0x372a32085b246f2,29,43),(0x7e463449ab62fa,29,48),(0xcd389e2b63f22a,29,52),(0xdb665c96fcae240,31,56),(0xa413d44a542eca4,32,57),(0xf2394e45645360,33,36),(0x20a139bd414e7998,33,46),(0x7402cd46432fad0,33,51),(0x30f1f2fd5d3a35b6,33,56),(0xae6aef7771baf30,34,48),(0x14effc728b03d6b8,34,54),(0x221b1a27b7ad97e8,35,43),(0x2a12861cb7ac6b60,36,50),(0x6a4eadc54f012e50,36,52),(0x8bdf5b00b99be3f0,36,54),(0x5de11e9b58194898,36,55),(0x25e4f91bf87e136,38,56),(0x1df97e3907afa18,39,47),(0x41e88918afc2760,39,48),(0x2c75984de0ba4e0,40,47),(0xdfb6bf5b334a08,40,50),(0x31e1f4bde69e870,40,54),(0x4995fb124ed8ed3,40,56),(0x3ff36ea1fc76918,40,57),(0x38f20e16c375748,41,57),(0x2a9dc13592ad18e8,43,43),(0x1b9e707501524888,43,47),(0x48b023c8e853bc4,43,49),(0x259c88c4c4bcc144,43,54),(0x18c231969137768c,45,48),(0x9e9cf3b588b634c,46,49),(0xdcf52cc6187f494,47,49),(0x32c9320b832f6d60,49,49),(0x61b2e36fc1485d90,49,53),(0x19856b87d98e728e,50,57),(0x7c74c5d9b172d48,51,51),(0x31643a040de9e130,51,55),(0xfe2810a10eeab41,51,56),(0x1cccc1530847788,51,57),(0x283e5dbcde260b88,52,52),(0x35ac1d5a537fd29c,52,54),(0x6da5a7eacc5f6aa,52,57),(0x2e45dbb599022e40,55,57)]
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
theorem conclusion : AffineWireTree.Solves t4868 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4868

namespace W113Vega13.C00.N4870
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4870
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4870.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3dd09f9367a58022c,0x110012000111,[.raw 2 0x35f7fd5 8 0x137020138020304]⟩,⟨2,0x28bd5de5eb5063288,0x2110010001111,[.raw 2 0x35f7f55 6 0x13502013802]⟩,⟨2,0x9076bfbbd3e458e4,0x1210010001111,[.raw 2 0x1df7f55 10 0x135020138012c012b06]⟩,⟨2,0x34ec425f2fdd3f708,0x1001010100120,[.raw 2 0x1f777df 10 0x131020c040139022404]⟩,⟨2,0x702902f37cfeb5e30,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8f6b56841f87aaf0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x20bcd8e430377a3fc,0x1020110100100,[.raw 2 0x1fd77df 6 0x13302013902]⟩,⟨2,0x4a15d5088ddd884c,0x120101000110,[.raw 2 0x37ddfd7 8 0x130020132020304]⟩,⟨2,0x1009475107cf3ba8c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304013702]⟩,⟨2,0xfcd181b2fb52900,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3ed4ff40869cea80,0x110101011021,[.raw 2 0x35ddd7d 10 0x1390224040131020c04]⟩,⟨2,0x1da6d8602ed0e2334,0x121001011011,[.raw 2 0x377dd75 6 0x13902013302]⟩,⟨2,0x2f5f0ff2fc77b594,0x1021010111001,[.raw 2 0x1f7757d 8 0x132020304013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4870.length) := [(0x2f9c53ca24da6f020,3,38),(0x7a56ee89f3a6de9c0,14,36),(0x21acb156bad04c78c,14,46),(0x3363dd6e679c7ca60,14,48),(0x233cde62550170c0,14,49),(0x3717098df7e88db38,14,51),(0xb7ab97fe9983854,14,52),(0xf3eaa3adfcc4c8bbc,14,53),(0x84dedd93ce888d50,15,52),(0x645446455b24a6d24,16,54),(0x82300af874c97e68c,18,48),(0x1de0b2c99585af768,18,54),(0x42a182b44cf4dd584,18,56),(0x3e22e651167228660,19,49),(0x5d24233780cf91592,19,54),(0x139dd4541dc4311b8,22,24),(0xc3f10d857a4b665e0,22,43),(0x201219a3b1fa186c8,22,51),(0x93e09bd3a7ffe6ec,22,52),(0x5648437445e1f578,23,23),(0x4121f01df516e3da8,23,29),(0x139a81c398acb5a4e0,24,36),(0x3043428490f6d834,24,40),(0x157c7980fe0caa2f80,24,44),(0x92ec1abbfde4a7da4,24,46),(0x83b1644dfe5ac944c,24,52),(0x72bcc445685b441a4,24,53),(0x6795ad26a9b597876,24,54),(0xaa382ae2921fcea44,24,57),(0x5b241140b945812d4,26,52),(0x27257634a88117914,27,52),(0x1020a222a46e65984,28,43),(0x1ff2779c3392b09c8,29,29),(0xc4747d638ba8c1c8,29,31),(0x6111d1c9a42cb1178,29,44),(0x4ebb225cf3f16a1bc,29,53),(0xb8deb09ab4df066b8,29,57),(0xb93ca6832f47657c,31,50),(0x3d26d94993238801c,31,51),(0x6cac637c971199024,31,52),(0x25e2482e7fd46f7c0,32,43),(0x4357149280ee128d0,32,49),(0x1393e81187a0dfd68,32,51),(0x142f868506d2c13518,33,36),(0x422082a3403dd1e88,33,53),(0xb51d11a4e33ebb58,35,49),(0x1728c6f3dea6d07008,36,50),(0x5cfd09648fbdf226e,36,54),(0x14501bc825edcbd0bc,36,55),(0x3a92cebdbe5d9952,38,52),(0x3742678d2c648a0,39,47),(0x42d3f3245cd4d750,39,48),(0x5f3672db0a366998,40,47),(0x93f461b324b16800,40,52),(0x1807e90a9ecec8787,40,54),(0x4fb943af01bc7b02,40,57),(0x9cf90ab97ba7096a,42,49),(0x8549f2c1cdf89a06,42,52),(0x15d821b81ef7ded248,43,43),(0x9cc3d4c9234258c96,43,47),(0xcb27a48cb52ae82fc,43,48),(0x107aa9a57ddf025d00,43,54),(0x1eee5df70911342624,44,55),(0x830fe19ae82206e7c,45,51),(0xb8b463fe88d16b344,46,47),(0x175c3bab79b70a8f85,46,54),(0x17315a87212ad9722,46,56),(0x31c38b09ba24ed57c,47,53),(0xdad9110dd2f3866e8,48,48),(0x600513f1cb3a9f8ce,48,49),(0xeaa4902170f4af04,48,51),(0x4857b8212d3a03274,49,52),(0xd564688d097741bda,49,54),(0x149337593ad050e68a,49,56),(0x16e8d3b4633c0f7bb7,51,54),(0xc1d402a2964fb26bc,52,52),(0xcb27a48cb52ae82fc,53,57),(0x4b89421dab3214561,54,56),(0x66d765578177cd00c,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4870 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4870

namespace W113Vega13.C00.N4871
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4871
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4871.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xd23baf1ade54de,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x623dc8efeb12b8,0x110012000111,[.raw 2 0x35f7fd5 8 0x137020138020304]⟩,⟨2,0x2f351b323e3bf2,0x2110010001111,[.raw 2 0x35f7f55 6 0x13502013802]⟩,⟨2,0x7ebcbb464e2f52,0x1210010001111,[.raw 2 0x1df7f55 10 0x135020138012c012b06]⟩,⟨2,0x933492cf55ebf0,0x1000120110100,[.raw 2 0x1fdf5df 10 0x139020404012c020304]⟩,⟨2,0x9c032d94b80076,0x1000210101100,[.raw 2 0x1ff775f 24 0x139020304012a01290128012701261421461d141a01af11]⟩,⟨2,0xa7707beef10a6,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13802013502]⟩,⟨2,0x1941b39fa126,0x1021010111001,[.raw 2 0x1f7757d 8 0x132020304013002]⟩,⟨2,0x16fbfbc560098,0x111021010011,[.raw 2 0x357ddf5 10 0x12c0204040139020304]⟩,⟨2,0x1ae1abd3c9ccd6,0x111201010011,[.raw 2 0x357ddf5 24 0x12a01290128012701261421461d141a01af110139020304]⟩,⟨2,0x12e3afa21e6e84,0x111021011011,[.raw 2 0x357dd75 10 0x12c0204020306013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4871.length) := [(0x36cb08de33c5e74,3,14),(0x8da7a602ad2d74,3,26),(0x40597703faf9c4,3,27),(0x5a5521aef563e50,3,33),(0xd60c01127e7122,3,38),(0x28ca7a19d7f922,3,40),(0x19c2fb0603a048,13,13),(0xea1668850ad0,13,25),(0x57ddc39c669618,13,53),(0x3c0546d2bfd988,14,14),(0x1ceb3be10a3f00,14,44),(0x1bf0188965d9e50,14,45),(0xf39088effe4514,14,53),(0x147aeb0a20cfa86,14,57),(0x80891f51aa8546,15,52),(0x65c7151924efe,16,49),(0x147697b8db663bc,16,54),(0x8f43c8179449b8,18,33),(0x8389b6f4581bec,18,47),(0x2cfe19d5ae2e0a4,18,49),(0x2259510cfbc56a,19,49),(0x124b3d9f03a644,22,24),(0x2b2f1528a522bc,22,32),(0x147557a6054732e,22,49),(0x25fac3d3237cf8,22,50),(0x5d5e4450b52c6e,22,55),(0x2e6f564b18c790,23,54),(0x2cf41e12c2df6d8,24,52),(0x1ae51f079d8e6c,24,53),(0xafecbc58a44370,24,54),(0x209d3a5ffbfd784,24,57),(0x36afc6e6d5cd24,25,25),(0xef3693f7aa7574,25,47),(0x979d41b853ece0,25,52),(0x776e619dabea2,25,56),(0x4af48126ad0c5a,26,52),(0x6076dd5ae3472,27,52),(0x2d26bd6059cb98,28,28),(0x2acc4e0c6204d0,28,32),(0x10f7613c013dd5c,29,29),(0x15cd68aba09ee10,29,32),(0xc4e5f9b1ad95b8,29,33),(0x2d463d55395b2b8,29,49),(0x209ab6a7a298c36,29,54),(0x9acf4919144dcc,30,54),(0x22c1d9655a214bc,31,52),(0x1ccccc6d5806e66,32,45),(0xb347f15d15e0ba,32,48),(0x81800127491e0,32,52),(0x7bd53f48a1065c,32,54),(0x7edeeee487259a,32,57),(0x25408128ec0d54c,33,34),(0x51a763558ba0e0,33,36),(0x163a0e8f92f61f0,33,46),(0x1408b86b4a3b170,33,53),(0x2bdf70e61d1f084,33,57),(0x1b1e7b3d44b634c,35,35),(0x60e00918559aae4,35,43),(0x137ca9ec75c3050,35,56),(0x20929be588cde8,39,49),(0x7610cc8515675,40,52),(0x22858794724d03,40,54),(0x1f33a4717cfe13,41,54),(0x876b22313c7229,43,43),(0x27ee8e1d4f32db4,43,47),(0x72e8c586be8aa0,43,49),(0x135df5b227d8abe,43,52),(0xe3349c795fdcd1,43,54),(0x1e1f5e530bbe50b,44,50),(0x16784faf736715a,44,55),(0x11434e0900de3cc,45,50),(0x17b507b3f996092,46,47),(0x165194a96733515,47,53),(0x4b417493c51a180,48,49),(0x1b679dc1e5d6228,50,52),(0x557aaf18989945,50,57),(0x260c89e7ada7183,52,52),(0xfb72598cbc6098,52,55),(0xe108b8321eac8d,53,53),(0x222a913ab678b67,54,56),(0x142af80d97fe011,55,57)]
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
theorem conclusion : AffineWireTree.Solves t4871 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4871

namespace W113Vega13.C00.N4872
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4872
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4872.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3cc832b82d439396782,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x16a752cd8a58c064614,0x1002100111100,[.raw 2 0x1fdf55f 19 0xf3705360531022102200218040e0f0f012c02]⟩,⟨2,0x17220724cc87058e810,0x1001210111000,[.raw 2 0x1f7757f 12 0x13702070401360130012c06]⟩,⟨2,0xe3ca19e60e34d89cb2,0x112011000111,[.raw 2 0x35f5fd5 19 0x53605310f2c022102200218040e0f0f013702]⟩,⟨2,0x17acd9ff65fc2ad0334,0x1002100111000,[.raw 2 0x1fdf57f 19 0x13702053605310f2c022102200218040e0f0f]⟩,⟨2,0x23470b53c63f64c0728,0x110201000111,[.raw 2 0x35fdfd5 12 0x1360130012c060137020704]⟩,⟨2,0x1482856d7263c0fb8b8,0x110101000120,[.raw 2 0x35ddfdf 23 0x130020f370a3505340a2c052b0221021a041902170f13]⟩,⟨2,0x3fed762da22e0a1f8,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b020136012f012e022c08]⟩,⟨2,0x14bd8e8b802a448fd38,0x1001010110021,[.raw 2 0x1f775fd 27 0xa3705360a3505320a31052c052b0a24021d0619020d1417012d02]⟩,⟨2,0x12edf65f3e2def56336,0x112011000011,[.raw 2 0x35f5ff5 19 0x12c020f3705360531022102200218040e0f0f]⟩,⟨2,0x50f972ae55cb547d2e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x90d1c84943e7eb3c88,0x1001011100020,[.raw 2 0x1f757ff 27 0x12e020a37053614350534053205310a2b0821021f081d02181e17]⟩,⟨2,0xa328a62e4f758c458c,0x1011010200011,[.raw 2 0x1d77ff5 23 0x23702360135013401320130012e032c0211012b020604]⟩,⟨2,0x4358e323280420e1f2,0x1110010001121,[.raw 2 0x15f7f5d 27 0x135020f3705340a310a300a2e052b04210220061d041904171917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4872.length) := [(0xa68b2bf9fef9042194,3,39),(0x110217dcf65d19de9f8,13,13),(0xb974dfb09770ffe6c,13,14),(0x5f26050bb4ec1506e4,13,18),(0x988e2d305e55cdca0c,13,22),(0x65b7eee6f1baf9140ac,13,35),(0xab0a392f5c76135d47c,13,44),(0x255d32d68b1c98507be,13,55),(0x1785bb6228e1c5ff070,14,14),(0x3c089a2b6106f985e6a,14,43),(0x1cc38d03e4051a1337a,14,46),(0x799da25188c5468ae4,14,53),(0x7a779a468a568554d24,14,55),(0x8da95aa881969fcd4a,16,32),(0x46cc10073d3be663cc,16,33),(0x21c4ded2ab2a4f5276c,16,54),(0x2c93a0fe6265011370e,17,43),(0x17b980b06fe8b722aee,18,32),(0x37c76add3a407f85f84,18,33),(0x9200d9683129b316f2,19,32),(0xba4e82919c78187040,22,25),(0x777cd5fca2769f7218,22,33),(0x167f387ddf273892e16,22,43),(0x3101e52437c8cd5898,23,40),(0x1769dbc96696528c4ae,23,52),(0x1096ec7077781c8c27a,23,55),(0x3d84a061056ebe52f8,24,40),(0x3b082bb580990fc1df2,24,46),(0x9a52295ce038f6d50c,24,49),(0x10e6f7c65c561521002,24,51),(0x28e24ebbe710e829fea,24,52),(0x1302c8cf1417d8e55766,24,55),(0x8d9818579594a4cd78,25,29),(0xeceff3c3603436ed60c,25,35),(0x309c8786617cf5fee8,25,50),(0x12759d770521c50f62ce,25,55),(0x3c762c27a924e9215a8,26,52),(0x7a58becf544928fdb7a,26,53),(0x183c4aac1617a5263cc,26,54),(0x309846e1ca9f78752c8,27,52),(0x35399e1df971360488c,28,43),(0x13fa34ee42ae6329d8,28,52),(0x10068ad4518d517215a,28,54),(0x37be1e102ff097bc3b4,29,33),(0x16aa51fe655bebcdd6c,29,50),(0x26085568c1ebdf5b44a,29,54),(0x4e889b74a2dbd85670,30,54),(0x4b5892039d2f9416af4,31,47),(0x787170394d361ad8aa,31,50),(0x35a18bd5cefbbd63db0,32,34),(0x274eac915fe5661eaaa,32,36),(0x1669ec8121a1ff610d,32,40),(0x5e4a67ca940c22962,32,42),(0x831288f437b3f5fd59,32,43),(0x9e4e9355fa3068397dd,32,52),(0xe96eb779681d3265031,32,55),(0x4c2bb2f84b423049364,33,36),(0xe2022f4435f4dbc1c,33,40),(0x698be46740940e406,33,42),(0x65e786c735319e240e0,33,46),(0x5eb42c1359be92c8f94,33,52),(0xf3b5f7b007908f5888,33,53),(0x58964ec3ad9554202e,36,50),(0x68310ec2a0122d4269,38,53),(0xc88b5730dddb02afe,40,50),(0x3dc1813153a090b2c6,40,52),(0x4287d853f79f9c3af5,41,50),(0x157fa553025303e8e,42,43),(0x970a06b1b88a9bbedb,42,49),(0x79ae8f09b00074ee3d2,43,49),(0x2cb18d7b0d27c1c7e93,43,54),(0x61c019d4eb20dff88fd,44,51),(0xbbdc9a5c3416349ebbb,47,53),(0x4f26141ec7da9ee1486,49,49),(0x79a8a9614675ff52c54,49,51),(0x4b63d4d820649fd3786,50,52),(0x31f18453a6b3f7e89c,53,53)]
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
theorem conclusion : AffineWireTree.Solves t4872 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4872

namespace W113Vega13.C00.N4878
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4878
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4878.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x86d9ba1fa8ec2e,0x1210010000110,[.raw 2 0x1df7fd7 19 0x139020531052c052b0221021c021704120f0f]⟩,⟨2,0x1d99195465baf8,0x110101001210,[.raw 2 0x35ddf77 8 0x12d02013b020004]⟩,⟨2,0x20f818cd3056fe,0x1001010110201,[.raw 2 0x1f775fd 8 0x13b020004012d02]⟩,⟨2,0x2a10a8b6530072,0x1001010110200,[.raw 2 0x1f775ff 8 0x13b02012d020004]⟩,⟨2,0x9b2e5c32614fc,0x120101000110,[.raw 2 0x37ddfd7 8 0x130020132020304]⟩,⟨2,0x1e6012c65f57fe,0x120101001110,[.raw 2 0x37ddf57 6 0x12d02013202]⟩,⟨2,0x29961a8abd39c4,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b020a3805341430052f0f2e01280a23021d061904161e001e17]⟩,⟨2,0x2e8b18ee8779ec,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13a02012b020604]⟩,⟨2,0x32967c807baee,0x1011011000211,[.raw 2 0x1d75ff5 8 0x13a020604012b02]⟩,⟨2,0x8ff691bda9df2,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013a020604]⟩,⟨2,0x161ad4abc9dce0,0x1010200110,[.raw 2 0x3f77fd7 29 0x13102053505300a2f052e012814241e230621021d0412140c0a001e19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4878.length) := [(0xc5b782e78c8128,0,29),(0x3d412bdd888d8,0,40),(0x54388c71008edc,3,28),(0x15803b84f68bdc,3,32),(0x215ea2af89bf22,3,38),(0x36240cd319884,3,40),(0x998ca20569240,3,41),(0x11e1b17784e2e50,14,36),(0xadf4dc2689850,17,57),(0x81c76afb9817aa,18,43),(0x432acd3f16e264,18,59),(0xbfbafdba3b60,22,31),(0x145861344d80bac,22,49),(0x2c8ecc51c73d8,23,40),(0x785e5e8107d92c,23,47),(0x159944c2a2bf3a8,23,58),(0x13e4360de41b8,24,25),(0x1da8cdb4310dc4,24,46),(0x35f55c1603c5ee,24,50),(0x7f4208a107b636,24,57),(0x6654058e4ac100,24,59),(0x1eac4fb740747c,25,25),(0xaffc804aada84,25,26),(0xa0ece64a0b00c2,25,46),(0x87e15e27ebca3c,25,47),(0x217aa7df0667c4,25,56),(0x9207098da42f74,25,57),(0x9db9b5d50db14,25,58),(0xa5f2e8ee4728c,26,56),(0x449405d876f672,26,57),(0xacf74458552e4,28,28),(0x28d5b68441d7e4,28,29),(0x2805a4a03804f6,28,44),(0x2eb6ecdb21e8a8,29,33),(0x7eb3b67498391c,29,35),(0x57f20944e3e1f2,29,44),(0x8cfed464321db4,29,49),(0x7223c15f118b48,29,50),(0xe48e0fa8d91162,29,59),(0x2f85f5a7b19318,31,45),(0x74d16b8d059512,31,46),(0x3b9b07e4fcb026,31,47),(0x19ae7b09a463f6,31,48),(0x883211bcb90306,31,51),(0xb6df7dab3240a,31,52),(0x57535015158528,31,57),(0x5282d3b0600410,32,36),(0xceef55b0145a7c,32,52),(0x1451adf4ec149ac,33,34),(0x4f03fadf1f7d68,33,35),(0x55199def86d278,33,52),(0x178b17414ff7ae,33,57),(0x44e891b028069a4,34,59),(0x3d905478b8f3e,35,43),(0x812cbc56fb2f5a,36,46),(0x9bf25acd00905e,36,48),(0x9800d6378abbae,36,51),(0x130ce4c984d1b3a,36,57),(0x3870f0b125477,40,49),(0x1e5e583aa5a654,40,52),(0x46ba4b6074d22,40,56),(0xd743451f8738ca,43,47),(0xd0376373d8ddb,44,56),(0x156b6ed8b06c26e,46,48),(0x78db7edc7882dc,46,57),(0x159566f8f343ded,46,59),(0xd54e425aee2bc,47,52),(0x35608d571df60d,47,59),(0x1a43dbf9da6bfc7,48,57),(0x1a2124e6287391,49,50),(0xac7b228b133a0,49,54),(0x80c7b432e8fd21,50,56),(0x7afdda16b58d62,52,52),(0x918a93017ae274,52,56),(0x2368e02adfa368,53,53),(0xa0f315ea1e780c,53,55),(0x3f0615939803b7,53,56),(0x2574a0a383f4720,55,56),(0x7c8fe45711051,55,58),(0xfee5cbc1c476cf,57,57),(0x2ac2933366c8d56,57,59)]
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
theorem conclusion : AffineWireTree.Solves t4878 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4878

namespace W113Vega13.C00.N4879
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4879
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4879.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xd7fd5dc7035f316aa2,0x1210010000110,[.raw 2 0x1df7fd7 19 0x139020531052c052b0221021c021704120f0f]⟩,⟨2,0x317110622a862800512,0x1001010100120,[.raw 2 0x1f777df 10 0x131020c04013b020404]⟩,⟨2,0xa3d20d7a90f315cda4,0x1001010200110,[.raw 2 0x1f77fd7 27 0x131020c040a3b14340532052b012808210420021908120a002315]⟩,⟨2,0x4b733671790350a022,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x18c39ad04f7ae82a28e,0x1001210110100,[.raw 2 0x1f775df 17 0x533052b021d02190418020e0a0d013b02]⟩,⟨2,0x1729780940b70a512c0,0x110201001011,[.raw 2 0x35fdf75 17 0x13b020533052b021d02190418020e0a0d]⟩,⟨2,0x22fd1e0ff932beab490,0x110100001121,[.raw 2 0x35dff5d 25 0x13b013a012b060536052f0a2e052b022104190218020d0f11]⟩,⟨2,0xaeccee9b3e4d779ade,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13a02012b020604]⟩,⟨2,0x19fff0a7c6b92c177ba,0x1211011000011,[.raw 2 0x1d75ff5 28 0x4b3b193a32384b374b364b2e022a03281e121e0e320d02de17012b02]⟩,⟨2,0x11cbfcec4a8912a2f06,0x1011011200011,[.raw 2 0x1d75ff5 30 0x503b19340532192f502e022904280a1d14191e163e150a0d029d19012b02]⟩,⟨2,0xddd2094a744df11e20,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013a020604]⟩,⟨2,0x1ce950711642b96762c,0x1110010000120,[.raw 2 0x15f7fdf 23 0x13902053b0a31052f0221021d0219021702120a030a13]⟩,⟨2,0x374c61f0ca7c0819c6,0x100101111020,[.raw 2 0x37dd57f 23 0xf3b0536052f0a2e142b022104190218020d0f13013a02]⟩,⟨2,0x102216d70b110120ac,0x1101111021,[.raw 2 0x3f5d57d 23 0x53b0a31052f0221021d0219021702120a030a13013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4879.length) := [(0x3ae1bbc67ba811f4b4,6,42),(0xa4d6be9ad3d2062888,13,26),(0xa09cb42285d3b1c3cc,13,29),(0x71ad195589783823ce,13,50),(0x1d2f4eab28a1ea387ac,13,56),(0x1b6ec967b3f80381bcc,14,25),(0x9e0f4ba2f0a49163c,14,36),(0x9f9bdf068c91643aae0,14,46),(0xaf782527cd2e00fc74,14,47),(0x435036e5e94c5cd6762,14,51),(0x2910debbcdac1fcf928,14,55),(0x317fc89b0a351b5a6da,14,59),(0x54e76d60a8266a1f408,16,58),(0x19599871a03d9046754,17,25),(0x27ee93b45f339d0acf6,17,43),(0x1d605201ee987c542c,20,24),(0x4e5f3aa916301d5088,21,25),(0x342eb7240f9a504000a,22,49),(0x101f8e315f077d61ff8,23,28),(0xbed72e03ffc8afdff8,23,29),(0x2c3007f40ccb5f6cba,23,40),(0x5ace10f5687bf23430e,23,47),(0x26b67ba43ff02a92f98,23,51),(0x1b0baa9abbc4a4e5296,23,54),(0xff80311be4e2e7c702,23,58),(0x212a67e8f44e86150f8,24,24),(0x1ee89c674a9d870a2a,24,40),(0x5cb0ddb5507221a0ef4,24,46),(0x1dc25d58fc54fb08ba,24,47),(0x4e536009aaa7729572,24,54),(0x746e2492916b77682,24,56),(0x9d32e99f245bf1ea07c,24,57),(0x42be450ce09f159b0cc,24,59),(0x1bff32abed42add58c8,25,25),(0x48b8b11c08ed059aa3c,25,35),(0x1e0001b67d154dd0204,25,47),(0x3cc2df4f6fe2452859e,25,48),(0x1b240cf97d5532151ea,25,50),(0x6137fb4f7df189459c,25,57),(0x69645059195c136bdaa,25,58),(0x1accb1a864577872a72,26,57),(0xff797fd587008da10c,26,58),(0x12a9380c99b0ce1fc3e,27,52),(0x1c8f120ea391fd78c4,29,33),(0x571d98c8965e50d302,29,50),(0x4e409dd776f08a0ac62,29,54),(0x823799bcaa6aa52e34,29,56),(0x189607a584edafa3a34,31,32),(0x4b13e590294c8f16,31,40),(0x31c1d3dd24ff45c674c,31,47),(0xa0ada7f61c1ad8d8742,31,58),(0x312953b78478ba90520,31,59),(0x13ec534d24abc574730,32,32),(0x2bf89b172a3f67699c2,32,51),(0x37456a1dc48080a8f74,32,52),(0x1f25a85c0cc8b34f598,32,55),(0x707dacee327129ed16a,33,54),(0xf160a8e23505c40212,33,57),(0x3cff20c17f0d33d46ba,33,59),(0x2d4a39ee1161da49ce,38,43),(0xa5fc1001aabc73f35,38,52),(0x4107a3c36136d5f812,39,43),(0x2c10aefc9544ffa9ee,39,49),(0x6d4c44803def3a8544,40,44),(0x11971b4c2641ab63bfa,40,49),(0x1b3d363faa15085f6a,40,50),(0x5c9fed100c1584187a,40,54),(0x7b843b3d5952f6f93b,40,56),(0x25f47c6dc0bb2870f,40,58),(0x54dfbba517aa5f92462,43,47),(0x150b377a0daf6e09d56,44,59),(0xd021d0090c54e158f3a,46,49),(0x3278ebd44feb53feef8,50,50),(0x88af881202cec21dd4c,52,52),(0x34e1ca575c06fccd3ce,54,56),(0x200e693177d39c7d79d,55,55),(0x1458b0057aa0a9cf382,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4879 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4879

namespace W113Vega13.C00.N4882
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4882
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4882.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xe6013b8,0x1210010000111,[.raw 2 0x1df7fd5 25 0x13702053c143a0a360a310221021d041c0418061202112315]⟩,⟨2,0x4ecc386,0x1110020000110,[.raw 2 0x15fffd7 15 0x13902053b05310220021d06170a0b]⟩,⟨2,0x45d84ce,0x1211010000111,[.raw 2 0x1d77fd5 33 0x7d3c323802c53719327d317d2b012a0428501d1e1814163212500e03c21b013a02]⟩,⟨2,0x35fd407,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xa07b3bd,0x1001010200110,[.raw 2 0x1f77fd7 29 0x131020c040f3a0a340530052f01280a230621021d021602121e001e17]⟩,⟨2,0x108268e,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13802013a02]⟩,⟨2,0x831f3b3,0x1021010111001,[.raw 2 0x1f7757d 10 0x13a0138013206013002]⟩,⟨2,0x6068222,0x110101211001,[.raw 2 0x35ddd7d 29 0xf3a0a340530052f01280a230621021d021602121e001e170131020c04]⟩,⟨2,0x602dea9,0x110100011120,[.raw 2 0x35dfd5f 27 0xf3c053b053a0539052f0f2b0a240221061d02191415012e020004]⟩,⟨2,0x1456b25,0x120101000110,[.raw 2 0x37ddfd7 10 0x13002013a0138013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4882.length) := [(0x96a7b,0,0),(0x12d379,0,1),(0x12d2ab,0,2),(0x12d366,0,3),(0x12d53a,0,4),(0x12d71a,0,5),(0x12d3eb,0,6),(0x12d6bf,0,7),(0x12d1d8,0,8),(0x12d3aa,0,9),(0x12d40f,0,10),(0x12d36f,0,11),(0x12d711,0,12),(0x18ab335a,0,13),(0x2518f0bf,0,25),(0xeed3b92,0,29),(0xb3727a41,0,50),(0x42a416e4,0,54),(0x327a4047,0,57),(0x41124f7,0,60),(0x96a18,1,1),(0x12d4c6,1,2),(0x12d4a1,1,3),(0x12d448,1,4),(0x12d549,1,5),(0x12d330,1,6),(0x12d414,1,7),(0x12d4a1,1,8),(0x12d57b,1,9),(0x12d441,1,10),(0x12d46d,1,11),(0x12d2e8,1,12),(0x96b23,2,2),(0x12d594,2,3),(0x12d37f,2,4),(0x12d3d4,2,5),(0x12d441,2,6),(0x12d276,2,7),(0x12d69d,2,8),(0x12d575,2,9),(0x12d479,2,10),(0x12d505,2,11),(0x12d115,2,12),(0x1b7db8e9f,2,36),(0x2eaec31e,2,58),(0x2a08b5e0,2,60),(0x967c7,3,3),(0x12d123,3,4),(0x12d2a7,3,5),(0x12d65e,3,6),(0x12d5df,3,7),(0x12d68a,3,8),(0x12d311,3,9),(0x12d4de,3,10),(0x12d5ac,3,11),(0x12d5c2,3,12),(0x2d37eba8,3,50),(0x969d7,4,4),(0x12d3c6,4,5),(0x12d4e2,4,6),(0x12d694,4,7),(0x12d45f,4,8),(0x12d3a1,4,9),(0x12d479,4,10),(0x12d4f7,4,11),(0x12d75b,4,12),(0x96814,5,5),(0x12d6d4,5,6),(0x12d4cd,5,7),(0x12d5e6,5,8),(0x12d46a,5,9),(0x12d633,5,10),(0x12d602,5,11),(0x12d6f1,5,12),(0x969a2,6,6),(0x12d38d,6,7),(0x12d348,6,8),(0x12d5ba,6,9),(0x12d5a4,6,10),(0x12d3ea,6,11),(0x12d1ed,6,12),(0xeeac223,6,50),(0x96a43,7,7),(0x12d2a4,7,8),(0x12d5d5,7,9),(0x12d588,7,10),(0x12d451,7,11),(0x12d542,7,12),(0x96abb,8,8),(0x12d490,8,9),(0x12d33c,8,10),(0x12d44e,8,11),(0x12d0d7,8,12),(0x96903,9,9),(0x12d27c,9,10),(0x12d409,9,11),(0x12d6d1,9,12),(0x969d3,10,10),(0x12d364,10,11),(0x12d62c,10,12),(0x969df,11,11),(0x12d3a7,11,12),(0x96a84,12,12),(0x15c0c0d,13,43),(0xc2ea84,14,29),(0x653ce0b,14,47),(0xd91e7d,14,52),(0x10d29e9d,14,59),(0xd0b36f9,18,24),(0x2f16517,18,33),(0x4bbbcdd,18,50),(0x53d9f25,18,59),(0x87c10b,22,24),(0x45a7e25,23,49),(0x78fa934,23,50),(0x4acc593,23,52),(0x1492f436,23,56),(0xace0092,24,25),(0x8f79df7,24,29),(0x3973d62e,24,34),(0x18654f2,24,46),(0x25e16795,24,47),(0x1e564252,24,55),(0x54feefb,24,56),(0x1e4744d3,24,60),(0x2d487a1,25,26),(0x1ea640f,25,29),(0x12d37c17,25,43),(0x13498e87,25,49),(0x2dcf5bca,25,55),(0x31ba2d48,25,56),(0x183fd0e3,26,60),(0x614ef69,29,29),(0x1753a95,29,33),(0x7ceb26c,29,49),(0x195f941e,29,56),(0x1881f46a,29,59),(0x1a6d317b,31,60),(0x2b13627,32,59),(0xcf09b8,33,40),(0x42b1596a,33,58),(0xda36543,33,60),(0x4542e7c,36,49),(0xa7dce62,36,50),(0x1f7cd919,36,60),(0x36ca5c3,40,59),(0x1646f08f,43,58),(0x58c5dbd2,43,59),(0x1d3b3e99,43,60),(0x20cf155b,44,50),(0xe4c2347,45,50),(0x4c408a2,46,50),(0x249e38c0,47,59),(0x8b1e3d15,48,59),(0xcfd6a3b,49,54),(0x274d1112,49,57),(0x4b667ba1,49,58),(0x3b1a35e7,49,60),(0x5c581079,50,58),(0x5cff195,51,52),(0x3926c7dd,51,59),(0x3aa0855,52,57),(0xce25551,55,57),(0x77bbb16b,56,57),(0x6ff0fca3,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x56755e7,![0,2,0,2,2,1,-2,-3,-4,0,-4,3,3]),(0x1740b6,![1,-17,-10,18,9,20,-27,-16,-11,34,23,0,-40]),(0x636ad,![34,6,-14,12,13,-40,9,-10,10,16,20,14,9]),(0x8f138,![1,26,1,-10,19,-21,-29,4,14,0,-40,10,13]),(0x9a305,![1,-1,1,-40,-24,-19,9,10,13,1,12,12,9]),(0xe6d0d,![33,-8,-34,-6,20,3,-1,21,-27,2,10,-4,40]),(0x9341597,![3,0,2,3,-1,-2,-2,1,0,-4,2,3,-1])]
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
theorem conclusion : AffineWireTree.Solves t4882 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4882

namespace W113Vega13.C00.N4884
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4884
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4884.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3e09fdc53044fa31702a,0x110020000111,[.raw 2 0x35fffd5 28 0x13d02373a1e361e2f372e1e2d01260a21221838170a14160d01c317]⟩,⟨2,0x22b48bdb105dd16090d2,0x210010000111,[.raw 2 0x3df7fd5 29 0x13d020f3a053905380536052f052e021d0218021408120411020d1e19]⟩,⟨2,0xcc7506a6519228c346a,0x1210010001110,[.raw 2 0x1df7f57 23 0x13a01390138060a3c0531021d021c02180212020e0f0f]⟩,⟨2,0x264d2206bf49a3a38ac,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13802013a02]⟩,⟨2,0x206dce9b396aff9464c0,0x1001010200110,[.raw 2 0x1f77fd7 29 0x131020c040f3c0a3a05380534052f052d01280a230621021d04161e17]⟩,⟨2,0x12428c2cc3b37453494c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5357ad57d48f2322a88,0x1011020001111,[.raw 2 0x1d7ff55 21 0x138020f3c053a0a390a3605340221041804170f11]⟩,⟨2,0x98f2d9c6a51eecf0f3c,0x1010010201110,[.raw 2 0x1df7f57 30 0x13a013801350134012f012e020d0a3c0531021d021c02180212020e0f0f]⟩,⟨2,0xd71bbf2183fcb16bc1e,0x110101211001,[.raw 2 0x35ddd7d 29 0xf3c0a3a05380534052f052d01280a230621021d04161e170131020c04]⟩,⟨2,0x2fe6087bf2356aec1d6,0x110100211100,[.raw 2 0x35dfd5f 32 0x193b19391934322f5f2b01260820121d141c0816080f01a517013c0138012e06]⟩,⟨2,0xe968d522696700cb208,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3591f6c78bc0ff47028,0x110101211000,[.raw 2 0x35ddd7f 33 0x233a05360f34142f0f2d01280a230221021d041c040d3717013c01380131020c08]⟩,⟨2,0x1cb124a081bdc445efe8,0x1021010111001,[.raw 2 0x1f7757d 10 0x13a0138013206013002]⟩,⟨2,0x14227f5e6c3e38cc963c,0x120101000110,[.raw 2 0x37ddfd7 10 0x13002013a0138013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4884.length) := [(0x2b59eb1e5e2d1ac092a,0,40),(0x27be47ab478e89449e8,13,29),(0xb5e03dde451cfa1b67be,13,56),(0x4dc9cbea598453192914,13,60),(0x6cb926d9c1f837d0008,14,29),(0x95d941a834abfbd7e38c,14,36),(0x379e4e9b50d909268aca,14,57),(0xc2643e7e8c9d41d17794,14,58),(0x1d39049007aef7eb0a58,15,47),(0x1b68611889631020af22,16,61),(0x16db35f9b3217582367c,17,29),(0xff2173e09158d8efb40,17,47),(0x120d6fbccef10b5be4e4,17,57),(0xa7adeb31d3396b3f60c,18,18),(0x19f94246b1d3a6d86a68,18,26),(0x3adf5cf28a1259a5537a,18,43),(0x13af7d8043f7ba0c37d8,18,47),(0xf9ce6facafe899e6f02,18,50),(0x47136f7c77f3f9e60c52,21,54),(0x9a33673ef12bfc05d4c,21,57),(0x1591ad431398bd74c1be,21,58),(0xbceec6db13dd0a4c9d4,22,25),(0x4249d478c75015bff0bc,23,23),(0x14e097b0cd0997074b34,23,29),(0x6cef56aa6d8567db4c34,23,47),(0x46dd0892ae817510716,23,48),(0x1f579a3194735b9a37e2,23,52),(0x6d4b7746c672b1809c4,23,56),(0x3e7a08319ba97c21d604,24,36),(0x12d1b758c66ad4c794f4,24,45),(0x95ab26f66a950096d968,24,46),(0x6cff484058198200d8a2,24,52),(0x2ca936d8b6234faf7c2,24,58),(0xea62ce6f97b73290cc4,25,29),(0x5fefd3cf2dc35915128c,25,46),(0x190270e75bca438f7e10,25,47),(0x2fcdceacd276c526b34e,25,56),(0x31c1d4b57c6fafacae40,26,26),(0x2f0fd65e5e1781ec5594,26,29),(0x252133f1c57efda2dc78,26,35),(0x620362fb481de6a42850,26,47),(0x90c56556b240396b2702,26,57),(0x6d91dbd9d44533938f8,27,29),(0x418b10b4ceee58315a0e,28,50),(0x24d862b87c2e3aad14,29,31),(0x1c9ed3744651ace8c2e,29,38),(0x462bf3a17b721f688c,29,40),(0x118cc329e8a3e4c2ed4e,29,44),(0x117691f8162442003226,29,60),(0x21634b7d197bbd609768,30,47),(0x808963eede1f5c8dac,31,48),(0x58d3eeb7872c63af9a44,31,52),(0x6aca96ecbcf918758046,31,56),(0x2879193dc18629aa2eae,32,47),(0x27a692d4fca7e137922,32,52),(0xcd903c25e6f34850be68,32,58),(0xafa01bd90696d16720d8,33,36),(0x23106ba8714d89ec4d4,33,40),(0xf95d9a1145a1bd4c110,33,46),(0x1745defeefb6de6427fa,33,52),(0x4a9934fdf92fe3812324,33,54),(0x19788334e17ddfd39c02,33,57),(0x183d84a6f37a2ae70c2,36,38),(0x13eb07fb84d2610ae3c,38,47),(0x4772060e8b3a806a1ad,38,52),(0x171aaccd3dee252b1004,38,56),(0x775077227d451476943,39,56),(0x19ba7bbc38f5c341c82,40,50),(0x43eb961917442ddf121,40,60),(0x8c16d6727f9295ba205,40,61),(0x5fd1836e1644d2027a6,41,56),(0x467803be274b9c2cddc,41,61),(0x295e67f370030c0a471,42,57),(0x37524fd97db18ec4048f,43,43),(0x3019810ed17d12e557b0,50,58),(0x519ef9912236c3ef78af,52,52),(0xa22c774af1f00631a280,54,60),(0x3b045ed3e100b49950e5,61,61)]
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
theorem conclusion : AffineWireTree.Solves t4884 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4884

namespace W113Vega13.C00.N4885
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4885
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4885.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x189b5d213d379f8,0x210010001111,[.raw 2 0x3df7f55 29 0x13b020f3d0f3c14390536053305320531052e061d0218061206112319]⟩,⟨2,0xbef84ea0fc7f9c,0x110020001111,[.raw 2 0x35fff55 23 0x13b02053d053c053605330530021904180217020d0f13]⟩,⟨2,0x18aa32ec4fdaf66,0x110010002111,[.raw 2 0x35f7fd5 6 0x13b02013d02]⟩,⟨2,0x1d8e3cca5d39fe4,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13702013d02]⟩,⟨2,0x677df2beec0144,0x1210010000110,[.raw 2 0x1df7fd7 19 0x139020531052c052b0221021c021704120f0f]⟩,⟨2,0x1dd1978d6e7e720,0x1001010200110,[.raw 2 0x1f77fd7 31 0x13d01370131060f3c0a3a05380534052f052d01280a230621021d04161e17]⟩,⟨2,0x3303e4fd151f12,0x1011010201110,[.raw 2 0x1d77f57 28 0xa3d053a0a395a360531552f052d0327201a02182a1601b917013c02]⟩,⟨2,0x1db404de3189fda,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013d0137012c06]⟩,⟨2,0x5abf17318f0dc2,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13d0137012c06012b02]⟩,⟨2,0xd744984330c196,0x110101211001,[.raw 2 0x35ddd7d 31 0xf3c0a3a05380534052f052d01280a230621021d04161e17013d0137013106]⟩,⟨2,0x1ede12e2d4928b4,0x1021010111001,[.raw 2 0x1f7757d 10 0x13a0138013206013002]⟩,⟨2,0x44d5520cc82cea,0x120101000110,[.raw 2 0x37ddfd7 10 0x13002013a0138013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4885.length) := [(0x2b4c3c37136bab4,0,13),(0x1dc05d1ab248c800,2,58),(0xf96a3c87652c0,13,29),(0x136a8e2a3be3f46,13,47),(0xc9abf084e3b9e46,13,56),(0x3f7ffee35eedec,14,29),(0x9af8d2adc098178,14,36),(0x2ee6d531cf4d26,14,47),(0x2e946e2acbf0ec0,14,52),(0x1f216038b42a7c8,14,57),(0xb3eff972c70456,14,58),(0x68f288b1f787f54,14,61),(0x77dcda301acfa48,15,56),(0x2034183b783348a,18,43),(0x4421b85d3a6597c,18,50),(0x2302f2049534286,18,57),(0x8b7eca0b09f404,21,59),(0x18a0228a395937c,22,24),(0x1afe938e84dcaa4,22,49),(0x31af9c7471623a0,22,50),(0x391dd315918ed8e,22,57),(0xd82cf05d567cbc,23,23),(0x5bd7cdba3c56c8c,23,52),(0x52c938f2dd1d0cc,23,60),(0x13a4d39106e6674,24,29),(0x10d9d009a1989918,24,36),(0x3664a23a2e10a36,24,46),(0x698a4b07a9d38ac,24,52),(0x43c0084cda9f4ce,24,56),(0xde391536df05738,24,61),(0x29e729704408db0,25,25),(0x3ab4d97abf6cb08,25,47),(0x11f5089f5b33acc,25,49),(0xa2840e1321c576,25,50),(0x74d747da9cba512,25,56),(0x9ddc7dbd957e6c,26,26),(0x2969ff9cfe78a88,26,29),(0x1adc5ff7716d438,26,35),(0x7dbb9aef432c8d8,26,43),(0x57a98be774b0b88,26,57),(0x421c87e60f6b43c,27,56),(0x174f0c04cd9cb5a,27,59),(0x27343da760f367e,28,50),(0x11c13bf42a6875c,29,29),(0x84adf878d096f8,29,33),(0x1784211dc88028,29,43),(0x65d17f5448bad9e,29,49),(0x7c775025339d0c0,29,55),(0x9724c3ff5986230,29,60),(0x31205b3eb1c6f88,31,52),(0x375148e0ff9bbd4,31,56),(0x1f131bf05160a56,32,54),(0x2d33f0208c0c564,32,58),(0x44edab1fe9eb7d0,33,36),(0x922edce797566a,33,40),(0x44e54888cb60592,33,45),(0x1c8140dcf2d0aea,33,46),(0x737b9eefc9e80c,33,47),(0x159fcfbc9daf616,33,48),(0x4aff4f63f8838c4,33,52),(0x3dfaf4cd2e2c212,33,57),(0x1be1a5d6e5ad4814,35,43),(0x582f22bdc5acb2a,36,60),(0x845d631b0c25a,38,56),(0x8ad88859e97ec0,40,50),(0x253ed14c10ecd1,40,60),(0x99286e806660af1,43,47),(0x286b8af195cb656,43,57),(0x1a58e899d5ca448,46,49),(0x2028ba6447e4c24,47,57),(0x4b15ff0fc1b96ff,49,56),(0xa2a6584793320fb,49,57),(0x5bf6c71fee8a700,50,58),(0x350edcf5e7ba2e,51,51),(0x78c4d1f13a39e0a,51,52),(0x95164995a7561da,51,59),(0x7e7f89f6bebe167,52,52),(0x24a09bec257fbc1,55,55),(0x750d4d2131db890,55,57),(0xfc7b629b7a52e68,57,60)]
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
theorem conclusion : AffineWireTree.Solves t4885 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4885

namespace W113Vega13.C00.N4886
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4886
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4886.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6223d6ac117960b7f586a85a4,0x2110010000110,[.raw 2 0x35f7fd7 10 0x13902013b0203020006]⟩,⟨2,0x7b1f4dd71573f65ac1efd104e,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13702013b020304]⟩,⟨2,0x71fe653bcdc7692595c3a8f10,0x110210001111,[.raw 2 0x35f7f55 12 0x138012c012b022408013b02]⟩,⟨2,0x17a73a0448441f86fdb8beb3a4,0x2110010001111,[.raw 2 0x35f7f55 6 0x13502013b02]⟩,⟨2,0x8424680a650a301d629cba9a6,0x1210010000110,[.raw 2 0x1df7fd7 19 0x139020531052c052b0221021c021704120f0f]⟩,⟨2,0x9da7ca4d36262d3a5c2edb1f4,0x1210010000111,[.raw 2 0x1df7fd5 23 0x137020a3a05360531021d021c0218021202110a031413]⟩,⟨2,0x29e6a1c180122c0a32d0141e0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x248ae84d44ec296e5e8df74c58,0x1001010200110,[.raw 2 0x1f77fd7 29 0x131020c040f3a0a340530052f01280a230621021d021602121e001e17]⟩,⟨2,0x8c631d5e6a33b24afa456f50,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1d6b01f9880fb2dc0531bcbd48,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0138012b06012c02]⟩,⟨2,0xb6fb04322fe82a374ecf30718,0x110101211001,[.raw 2 0x35ddd7d 29 0xf3a0a340530052f01280a230621021d021602121e001e170131020c04]⟩,⟨2,0x2d01c6456ba6a813dcb821708,0x110101211000,[.raw 2 0x35ddd7f 31 0x233a05360f34142f0f2d01280a230221021d041c040d37170131020c020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4886.length) := [(0x2111037e34f217324531b2d500,0,29),(0x7eafacb63e6f13d4fd660e2280,0,47),(0x2d599eb452703fa38ba8a448244,0,50),(0x3810d8aac1d7dcc7ea8e6472d20,2,36),(0x1c2b12577f0374060f68689618,2,47),(0x436080fdb169b7a91e435261da8,2,58),(0xbed6efdb3993cebef19eb175a0,3,24),(0x13ed1eb8f60bc909834a923568,13,52),(0x26eeba6a245ef8bd446d333c0,14,25),(0x86d37c31735c3966eb7ae42e0,14,29),(0x827cca566722cfa6248a7e6c0,14,47),(0x427eb1dcc48df4dc20ed3d1f68,14,52),(0x33d2acec1f9e971eb817330ee,14,56),(0x474dc8aea2184ceb8fa209161e,14,57),(0x3248063b8eccec687be392b14,14,58),(0x36271035290410f0e5caffa27c,17,56),(0x18f99b4ac28b8a0af48a7f8b68,18,43),(0x1116415212052a4163decfe1f6,21,56),(0x2911dbdc4b43dbad356090718,22,43),(0x5aa0b3f9cde54a0b6c62f1da3a,22,57),(0x5b24350323eb73028f1e0cb20,24,25),(0x1acfdd7829a68a5eb5be31d40,24,29),(0x40e39138a1088ed1ea385a2bf0,24,36),(0x6243471683237ff7f6adfb5250,24,47),(0x6bff2ad242f92e6b6f2c5dabe0,24,52),(0x57e446b4624ff9410119062dde,24,56),(0x49165bddcecea7bc26656dfad0,24,59),(0x17d696111a70ff7f2d81da1158,25,33),(0x2c0003bd5af2adaa85449e1004,25,49),(0x340de7c3c3f699ed17206be66,25,55),(0x4433d58a53104fc6689bd3f91e,25,56),(0x3d4441c8322b449e411fb5c15c,25,59),(0x1babdb5e8d8c45b98b1fb6a3cc,26,48),(0x36985184c4d85346f8a7408af4,26,56),(0x2d808900c23c97ced2604ed1a6,26,57),(0x3b098ae69e3b7fa92593bb8480,27,56),(0x110137df0cf5a3aba6e1744f20,29,33),(0x5cfa8da1e79436c7668fd936a8,29,49),(0x1f2fd62998a0e9fe9b69934336,29,55),(0x10e1d029ca911aed971625fdc0,31,50),(0x379cca1bbfe93f7fef88dec818,31,52),(0x1264813b9d9a1d9a39f2b41302,32,56),(0x38ccece525e7ca8e27f1ce40d0,33,36),(0x852b4c36fe1d0d18a0f53ce9c,33,40),(0x1771a3a90ac7b4bbf2b13adb28,33,45),(0x2681a1b444bc92fb88a9c6676c,33,46),(0x3ca50d04a72dc61c9f62842608,33,47),(0x67be6d322d32bc13fbf64a5be0,33,48),(0x3c5715b5391ee013576bbb4b0,33,52),(0x487d9c8c3fa93e62d257310004,33,53),(0x24e53c107d59cbd6ec02f6389e,33,56),(0x1b7b7575fdb31f9d98f8d7f5c4,33,57),(0x205f77aba192f1792032452a88,36,43),(0x141758350baee3e968086d30778,36,49),(0x11e324fdcc195bd27be3a2785,38,56),(0xea57d58706f77f8ecbebe6234c,43,45),(0xbe5c2afc513541c8d1aa03526,43,46),(0xade229b0cbc3005d469aca886,43,58),(0x77b58d7b947bef20ed939fc554,44,50),(0x2c0c3ae885250dbc18f3929191,45,57),(0x509b33b71b4bec45991ba2477e,46,49),(0x1c2ddef0a3ca57034d3d25778d,46,57),(0xbc69cb3d0736f81f3e6fb1058a,47,49),(0x5bc3568a547e0f458929d9c51d,47,55),(0x4055efd4c722e99557125f5ea6,49,52),(0x264b1fae4aac89932d75d82d72,49,56),(0x4f351532eb0f7ba720bc92dfbc,50,52),(0x9e83cbec0e90b75f202a6d35cd,50,53),(0x15aa938b73fa9ac74d9136f3079,50,58),(0xc4577b8037b911ebdddb640b3,52,55),(0x5cc504967d237c132c540ecfa5,53,57),(0x16967c75863b4a7f4d454f40d6,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x91156cee4f0219d2a54e4488,![0,3,-1,0,0,-2,-2,1,0,3,-4,3,-4]),(0x1081ff18f7a664062c489458,![5,23,-40,-32,2,-28,38,21,6,6,7,-21,6]),(0x3579499e7d4d9b9735a103ff78,![0,2,2,0,1,0,-1,0,0,0,-4,0,0]),(0x1caa08f3a076132f9ae13690,![0,3,-10,-10,15,0,-33,-18,-28,40,14,30,-34]),(0x1c357cd0d65dac2c03f23b00,![0,1,-40,0,20,-14,-30,26,11,2,24,2,-24]),(0x94a981d1a55ee27e424d128,![0,36,4,1,-1,3,-23,-9,-23,21,-40,22,-35]),(0x11802300bd6bdf5ff37f76df50,![0,1,-2,-3,3,-1,0,2,0,1,-3,-2,4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4886 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4886

namespace W113Vega13.C00.N4889
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4889
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4889.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x7b33b83efccc15f80c,0x1110020000111,[.raw 2 0x15fffd5 12 0x13702013b01390136022408]⟩,⟨2,0x1afe893d9ddfd154cf8,0x1210010000111,[.raw 2 0x1df7fd5 23 0x1370205390a36052e0a2b0220021d021804120a031413]⟩,⟨2,0x102253557619d0ddb30,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13702013902]⟩,⟨2,0x1f94281ee5ee823a844,0x110101000210,[.raw 2 0x35ddff7 10 0x13002013b0139013706]⟩,⟨2,0xac691b3b13deec6fb4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x68cb73441ecca5c62a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x18dc393a6fa850ddc50,0x1001010200110,[.raw 2 0x1f77fd7 29 0x131020c040a3a0a390530052f01281e24282304210220041d02122317]⟩,⟨2,0x16488f5abc67402ede,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b020f390a380f3705341430052f0f2e01280a23021d061904161e19]⟩,⟨2,0x12b02abb04dc15d41f0,0x1001010111201,[.raw 2 0x1f7757d 10 0x13b0139013706013002]⟩,⟨2,0x562c5e6b6cc13c9e28,0x1001010111200,[.raw 2 0x1f7757f 10 0x13b0201390137013006]⟩,⟨2,0x17712d5067771a0842,0x1110010200110,[.raw 2 0x15f7fd7 35 0x4f13701c83601af3401e12f01e12e01fa2b082902270390233c113c1006a017013902]⟩,⟨2,0x59d5909ce5fabfaba0,0x1011011200011,[.raw 2 0x1d75ff5 29 0xf390a380f3705341430052f0f2e01280a23021d061904161e19012b02]⟩,⟨2,0x773ca7ffb84d825f9a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404012c02]⟩,⟨2,0x7bbb5ed0ead7313f5e,0x110101211001,[.raw 2 0x35ddd7d 29 0xa3a0a390530052f01281e24282304210220041d021223170131020c04]⟩,⟨2,0x26a63bc5d0889d107e,0x1101111002,[.raw 2 0x3f5d57f 6 0x13902013702]⟩,⟨2,0x89f2f349278055f538,0x1010010200110,[.raw 2 0x1df7fd7 32 0x1370134012f012e02090a390536052c0f2b021f041c021b021a021908122315]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4889.length) := [(0x3a3f7898f9934687808,3,33),(0xbd53a2be549106911dc,12,25),(0x4512fa9d9113a9916de,13,56),(0xd94150a5d71ba82e340,14,36),(0x283dfd5d05af5c9c55a,14,53),(0x4ccf3c5bffdd3da19cc,14,54),(0x14185417eb215024b9a,16,49),(0x1379e03c78e2264aa58,16,56),(0x2cd1a21a9a38d115b12,16,59),(0x2655f2ca3a28c0e662,17,43),(0x35724e569b9059f002e,18,43),(0x2121ed851a1d5550cb6,18,48),(0x19e42ccf1560fe9e23c,18,55),(0xbf7e4795f831cf4bea,18,59),(0x81c5f1f6d012d32224,20,52),(0x519f081198a8a38266,21,54),(0x178eee237424960e8bc,22,58),(0x62794ee7a26ab167540,23,36),(0x280bff1f778f900f930,23,47),(0xc3d4b9932b36838d6c,24,25),(0x1abfb334f0bb446d724,24,47),(0x1b44978b476e7fd8eb6,24,53),(0x5ba4c670255491095a0,24,56),(0x33aa09967d6dae5e00,25,26),(0x11bd084df8fc71aee48,25,29),(0x2e0e5f673c701fa2980,25,46),(0x358987c9d93932afe06,25,47),(0x21e86a39a821e42c7de,25,56),(0x1b8dbfef008a181a1c,26,26),(0x4cf634ca84fa7ac670,26,55),(0x36b0be23a7f42c0514,29,32),(0x241f6fc97074b712020,29,35),(0x277764fc561b737010e,29,43),(0x119955b280f606e8a1e,29,49),(0x43b16d534b2c9c156f2,29,50),(0x753d85657e8c800d6a,29,52),(0x53f466faf4b995256a,29,54),(0x39b2bf5f881f9fd0bc2,29,57),(0x1dd61e14b2e411fa810,29,58),(0x179cc7763c3cb94722e,29,59),(0x22ebf14e7aa090046b0,31,36),(0x25c0a7de538536fc898,31,47),(0x244425eefedb15c8da4,31,52),(0x59d392d8ea64ee83dc,32,43),(0x2802b0d5e8512131bda,32,47),(0x2e1cedecccb0ee1ba80,32,54),(0x7aeed72ca64fc27000,33,34),(0x38abfc2d54dc5118322,33,46),(0x28035becac801225cee,33,47),(0x54db038c4f323a95d28,33,53),(0x1bf964aa4e1126ca112,33,54),(0xf95476474efdc43648,34,49),(0x2309bd092aa2a0b1931e,34,59),(0x15ad1b8a9ba7142247,39,48),(0xb0c67f605f27fca506,40,48),(0x590ccf4e24e312f571,40,50),(0x26ee17e09c29e95b2e,40,51),(0x3a9beac850ca2c854,40,56),(0x13ffa8dfbf7f88beb28,40,57),(0xb46cd6bafd01a2f8f8,40,58),(0x1dfa2d4658259c75021,43,43),(0x99f595f67620b3aaff3,43,47),(0xe64ef79b35f2ba07647,45,48),(0x8a76d307e427e404dfe,45,52),(0x33dccdbcd32b30269e8,46,48),(0x14fbda3217e40e49adf,46,49),(0x4381cfa08b6c4144a39,46,56),(0x6da326a8c711446ac8c,46,59),(0x7ee09077f47b1d21fd,47,57),(0x5a8e6ef4929dc0d4b79,50,58),(0x4a32aa2a239ecbe3e98,51,51),(0x5543f5f9e992ee62fdb,52,52),(0x22eb2d1b0033ac88226,53,56),(0x5240e9a2264621094,54,54),(0x908bf07197ed405b3ad,54,57),(0x390a40890df321d7715,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4889 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4889

namespace W113Vega13.C00.N4890
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4890
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4890.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xe93981beba07f86ff06c6,0x1210010000111,[.raw 2 0x1df7fd5 23 0x1370205390a36052e0a2b0220021d021804120a031413]⟩,⟨2,0x21da08ea0939183b24fca,0x1120010000111,[.raw 2 0x17f7fd5 10 0x1370201390136012f06]⟩,⟨2,0x972a304ca4f969b957ada,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13702013902]⟩,⟨2,0x164557f35fbc7afa04e5e2,0x1211011000011,[.raw 2 0x1d75ff5 28 0x4b3b4b384b3719364b2e322c032802271e121e0e320d02de17012b02]⟩,⟨2,0x1f5bded35fc1d15f6282,0x110210000110,[.raw 2 0x35f7fd7 27 0xa3b053a0a370a3605340530052b0a24021d081814150139020c04]⟩,⟨2,0x26fd2fadef95ade1e96ac2,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b024b3b4b384b3719364b2e322c032802271e121e0e320d02de17]⟩,⟨2,0xd8377146def355139d794,0x110201000110,[.raw 2 0x35fdfd7 19 0x130020a3b053a05320219061802120a030a0f]⟩,⟨2,0x3ec62669a8a10924db766,0x1011011200011,[.raw 2 0x1d75ff5 30 0x2d3b0f340f2f232e032801270621061d161918161815060d019619012b02]⟩,⟨2,0x441b50f48a47e8485388e,0x110100001121,[.raw 2 0x35dff5d 25 0x13b0138012b060536052f0a2e052b022104190218020d0f11]⟩,⟨2,0xefd00e7f95678270c6dac,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c04013b0204020306]⟩,⟨2,0x1959b0e46326b62e89a000,0x110201001011,[.raw 2 0x35fdf75 19 0x13b0203040533052b021d02190418020e0a0d]⟩,⟨2,0x2072c85f85cc988bcc5b6,0x110101001021,[.raw 2 0x35ddf7d 25 0x13b0203040a310530052f052b021a02190218040d0a0c0f13]⟩,⟨2,0xfb6a3676a628e53b5120e,0x1001010101120,[.raw 2 0x1f7775f 12 0x138012e012b06013b020404]⟩,⟨2,0xa105662cc74def67ae92,0x1210111100,[.raw 2 0x3f7755f 19 0x53a05310220021d041802170a0d013b020c04]⟩,⟨2,0x2dc9af5b332c37506044e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x38525e3a53db111bff6c6,0x110100211100,[.raw 2 0x35dfd5f 34 0x193a1937193619344b2f782b01260820121d141c0816080f01be1901390137012e06]⟩,⟨2,0xa0f4001607a191ee62c44,0x110101011021,[.raw 2 0x35ddd7d 12 0x13b02040203060131020c04]⟩,⟨2,0x97ad5831d19207f0a7546,0x1011010200011,[.raw 2 0x1d77ff5 17 0x13b01380132012e0222020b012b020604]⟩,⟨2,0xdb61892dc710fb2d5cfcc,0x1001210111001,[.raw 2 0x1f7757d 19 0xa3b053a05320219061802120a030a0f013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4890.length) := [(0xf981018c77e9984f2178,12,26),(0xf55eb9c918f713093fabc,13,13),(0x1284b0401b8d3dca0bb124,13,23),(0x61010b86e8b7bfda62b04,13,29),(0xab9800c865232230de1ec,13,33),(0x32e3055506e9443274715c,13,56),(0xbd4407a56e8cf462b691c,13,59),(0x80fc96462cb1d3dbb58,14,18),(0x19fe305fc5deb4d826f7e4,14,23),(0xe239b38b33c102a9bd8c,14,40),(0x3cc8834e73651009bf061c,14,46),(0x46b04ebd5bc4a2d1d3590e,14,55),(0x2b7794a069ef7b15502a6e,14,59),(0x3de10c9ca7696011af8300,15,56),(0x1474bb1070fe3e1d86404c,16,58),(0x78581805df1a9a4a1f960,17,17),(0x1c0da0f0499dcd9210368a,17,43),(0x6b492efbb893f3ffee8d0,18,25),(0x148d47cd187c8db944dd28,21,46),(0x3c5b2925824af11d6c375e,21,49),(0x718c21b0233f102e0b46c,22,25),(0x8b4da280693962b5febd0,22,49),(0x2ee1c6c616bff05965a0,22,52),(0xed9bc41c72661641f002e,22,58),(0xe47ac4ea017a0e68d2252,23,50),(0x10fdf50c3877f74b026612,23,51),(0x1f1d0f8ef35773d9a492c4,23,55),(0x138da554cc79786ee43136,23,59),(0x10eb6aaa4facaa88e9f04,24,38),(0xf1af5bac0c648f093156,24,39),(0x697b3608e089f65a37e64,24,40),(0x43edde5112704c4a662e5a,24,46),(0x8e53ab923e2ee5d2ff5ec,24,47),(0x24a8a7a33355ba2813640,24,51),(0x2336e22e9931e9270ff0dc,24,53),(0xecbdbdde40179390febd8,25,29),(0x260f9b93695f883ebf0b3c,25,47),(0x124472daf32032a49c67b8,25,59),(0x15d3e026c5bfc378a7d062,26,46),(0xb1e903ff2f3773dc079fe,26,47),(0x1ac3699db86ea200bb5414,26,53),(0x125f97f87dada45dd3d18a,27,59),(0x174e995f325ebf3a1944,28,32),(0x10043ce041fba0651bc870,28,52),(0x31ef411e2f57d6c302ca,29,40),(0x33b5c5138a9ef1f901922c,29,54),(0x496861ca71f52cfcd76784,31,47),(0x844e0e49a9d2173506c1e,31,50),(0x30824fb6cf958f3f87726e,31,54),(0x3797749236fdfcf72cc118,31,56),(0x12068cbca61b2673115fa,32,39),(0x6ba1991a2ae3f77ed44e92,32,43),(0x158019af513268155f2094,32,46),(0x4461ac48c81125f5a65a6,32,47),(0x4a4c772015b4b9bb65bdf6,32,52),(0x26769a265884971243f4c,33,40),(0x1693627de7838e2a5fef30,33,47),(0x13e28c6d4b9250570166e6,33,54),(0x8d2a17f8791f2db36ecec2,33,59),(0x9a81f5959ba0e882d30,38,54),(0x64eaaa2ec471cc5884a3e,38,59),(0x86671778d67c4d352429,39,49),(0x8d5fe6cadfb4b4c8f7d4,39,52),(0x4e337a3ca56ae3124a842,40,50),(0x1e2d442c6ae3d6df0b0b1,40,52),(0x16b2b50e6e002d97b7cb8,40,54),(0xa33b31878f11d9b18f59d,40,57),(0x416a7618b3c3dbdfbf7b2,40,58),(0x761f2ca67df8a670129f3,43,47),(0x20b0f9daa03cbeb6c717bf,51,51),(0x18a183ad4cb0eafe0be399,52,52),(0xdc22616186c90f8dceb72,53,58),(0x368ca1458d7c0790edbafc,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4890 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4890

namespace W113Vega13.C00.N4892
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4892
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4892.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,16244,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13702013a020304]⟩,⟨2,0x384a2,0x2110010001111,[.raw 2 0x35f7f55 6 0x13502013a02]⟩,⟨2,26667,0x1210010001111,[.raw 2 0x1df7f55 10 0x13502013a012c012b06]⟩,⟨2,0x35f94,0x110012000111,[.raw 2 0x35f7fd5 8 0x13b02013a020304]⟩,⟨2,0x3551c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,25678,0x110210001111,[.raw 2 0x35f7f55 12 0x138012c012b022408013a02]⟩,⟨2,83533,0x110210001110,[.raw 2 0x35f7f57 16 0x1380136012b022408013a0139013706]⟩,⟨2,10712,0x100100111200,[.raw 2 0x37df57f 10 0x12b02013b013a013806]⟩,⟨2,23580,0x1010200110,[.raw 2 0x3f77fd7 31 0x1310205390537053505300a2f052e012814241e230621021d0412140c1e1b]⟩,⟨2,80810,0x1021010111001,[.raw 2 0x1f7757d 8 0x132020304013002]⟩,⟨2,6784,0x1010010201110,[.raw 2 0x1df7f57 23 0x1350134012f012e0203020b013a01390137012c012b0a]⟩,⟨2,55959,0x120101000110,[.raw 2 0x37ddfd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4892.length) := [(6116,0,0),(12530,0,1),(13056,0,2),(12648,0,3),(11977,0,4),(12290,0,5),(13097,0,6),(12894,0,7),(13406,0,8),(12349,0,9),(12270,0,10),(12363,0,11),(13110,0,12),(0xc79b6,0,47),(0x3ab4d,0,55),(6301,1,1),(12686,1,2),(12754,1,3),(12819,1,4),(12974,1,5),(12753,1,6),(12560,1,7),(12578,1,8),(12259,1,9),(12592,1,10),(12357,1,11),(13492,1,12),(6093,2,2),(0x5388e1,2,3),(13367,2,4),(13131,2,5),(12203,2,6),(12427,2,7),(11844,2,8),(12839,2,9),(13172,2,10),(12951,2,11),(12385,2,12),(0xc5ea3,2,29),(0x64ff6,2,53),(6297,3,3),(12517,3,4),(12492,3,5),(12687,3,6),(12678,3,7),(12756,3,8),(12751,3,9),(12556,3,10),(12685,3,11),(12446,3,12),(0x3fd758,3,50),(0x105897,3,59),(5845,4,4),(12029,4,5),(13286,4,6),(12913,4,7),(13709,4,8),(12320,4,9),(11887,4,10),(12214,4,11),(13117,4,12),(6009,5,5),(12994,5,6),(12761,5,7),(13355,5,8),(12755,5,9),(12092,5,10),(12613,5,11),(12363,5,12),(6126,6,6),(12424,6,7),(11955,6,8),(12927,6,9),(13009,6,10),(12932,6,11),(12262,6,12),(6312,7,7),(12327,7,8),(12864,7,9),(13004,7,10),(12867,7,11),(12242,7,12),(5699,8,8),(13040,8,9),(13464,8,10),(13125,8,11),(12115,8,12),(6052,9,9),(12563,9,10),(12196,9,11),(13498,9,12),(6154,10,10),(12531,10,11),(12652,10,12),(6159,11,11),(13333,11,12),(0x31c3e,11,43),(5573,12,12),(0x6a170,13,56),(13507,14,52),(0x81b6c,15,56),(0x52d41,16,43),(0x75b19,16,56),(0x506a9,17,43),(0x3dc6c,17,56),(78444,18,47),(0x956ca,23,52),(31734,24,49),(0x78e62,24,52),(0x455f6,24,56),(0x5e45a,24,57),(0x1a0ce,25,47),(0x34841,25,50),(0x21310,25,52),(0x207af,25,58),(0x2fe49,26,58),(8912,27,56),(0x9c18c,29,35),(0x42e46,29,43),(0x512ea,29,49),(0x64b6d,29,50),(96913,29,51),(0x114305,29,55),(0xa2113,29,57),(0x1f870,29,58),(33532,30,52),(14246,31,56),(0x98449,33,34),(0x1d1763,33,36),(0x22933,33,47),(0x17c970,33,54),(0x2fcae5,35,43),(91803,35,47),(0x1ccf3,36,49),(0x22fb24,36,50),(96928,36,56),(0x9002f,36,59),(0x287f9,37,52),(55840,38,52),(22224,43,43),(0x2e42e,43,45),(0x102130,43,47),(0xe875f,43,48),(0xce784,43,53),(0x3381e,43,54),(0x1fd01,47,49),(0x14d03d,47,53),(0x4eec8,47,57),(0x2396b,48,48),(0x1f9c7,48,54),(71059,48,55),(23116,48,56),(0x143ca3,49,52),(0x1a9638,49,55),(0xc963c,50,53),(28732,50,57),(0x35f4d,51,52),(0x94956,52,52),(0x129c3d,52,59),(0x20e31,53,57),(0x1ddad2,53,59),(0x13edda,54,56),(0x300b3,54,57),(0x950ec,55,55),(0xe7c6e,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(872,![5,-40,-5,3,-16,-5,-3,22,11,5,24,8,-18]),(54024,![4,0,-1,-1,3,0,-2,3,3,-2,-2,-3,-1]),(891,![25,5,-25,2,35,18,-23,-13,-40,17,23,19,-26]),(615,![0,23,8,-8,-10,-25,1,-2,10,22,-14,14,-40])]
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
theorem conclusion : AffineWireTree.Solves t4892 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4892

namespace W113Vega13.C00.N4893
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4893
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4893.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1a3a9e043940d35d9f82,0x1001010110021,[.raw 2 0x1f775fd 27 0x233b193705340a320531192c0f2b1e24041d0a1a10193c17012d02]⟩,⟨2,0x9eaba94e5af3690ccc,0x1001210111001,[.raw 2 0x1f7757d 25 0x193b0f370a320531052c0a2b061f021d021a0a171e15013002]⟩,⟨2,0x799c9da20c7f903c4d72,0x1001210111000,[.raw 2 0x1f7757f 12 0x13b02070401390137013006]⟩,⟨2,0xa26e0cc9cebea41bc128,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13b020204012c02]⟩,⟨2,0x701ae8235c00754a1808,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xd32da4295d8de4f1f114,0x112011000111,[.raw 2 0x35f5fd5 25 0x53905320a310f2c052b04210220021f02180a0e1e15013b02]⟩,⟨2,0x4db5936b4fdab5f10b08,0x1002100111000,[.raw 2 0x1fdf57f 25 0x13b02053905320a310f2c052b04210220021f02180a0e1e15]⟩,⟨2,0x2436782077bd3d29c704,0x2110010001111,[.raw 2 0x35f7f55 6 0x13502013a02]⟩,⟨2,0x5ae4f82a1a02ae02a814,0x1210010000111,[.raw 2 0x1df7fd5 29 0x13702193b1e394136322b04210220041e021c041904170c1208116419]⟩,⟨2,0x3654ffb88c37d463019c,0x1110010000121,[.raw 2 0x15f7fdd 21 0x137020f3b053905360531052e0621021e02190f11]⟩,⟨2,0x5389b9481d9da89952cc,0x110201000110,[.raw 2 0x35fdfd7 25 0x13002193b0f370a320531052c0a2b061f021d021a0a171e15]⟩,⟨2,0xdc0dde13e5b56451274c,0x110101001120,[.raw 2 0x35ddf5f 27 0x12d02233b193705340a320531192c0f2b1e24041d0a1a10193c17]⟩,⟨2,0xabc98a2f920f67a49be6,0x1001010110020,[.raw 2 0x1f775ff 25 0xf3b0a370a360534052b0221061902180f1101390135013006]⟩,⟨2,0x6b6d2c6bd6d72d981ce,0x1001010111020,[.raw 2 0x1f7757f 27 0xf3b0a360a350534052b0221061902180a030f1301390137013006]⟩,⟨2,0x4c0b1eb1f512a6db2ec0,0x110210001110,[.raw 2 0x35f7f57 25 0xf3b0a370a360534052b0221061f02180f11013a0139013706]⟩,⟨2,0x35afcbaddcab291da050,0x1012010001111,[.raw 2 0x1df7f55 10 0x13802013a012c012b06]⟩,⟨2,0x96ef2f9ae80d3d838334,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x721250a7d25cd48f0f90,0x21101111000,[.raw 2 0x3f5d57f 10 0x1390136012f06013702]⟩,⟨2,0x675af927ae4d58f3b3a8,0x100200111100,[.raw 2 0x37ff55f 12 0x12b02013a0138012c022408]⟩,⟨2,0xb2ac13eecdbfc5c6002,0x1001011100020,[.raw 2 0x1f757ff 27 0x12e020f3b05380a370535053405320f2b0821041f061d021a1e17]⟩,⟨2,0x74ea7b672c7a34b91bc2,0x1001011200011,[.raw 2 0x1f75ff5 29 0x1390137012e0605380537053605340a2f142b0220021d041c020f1e15]⟩,⟨2,0x40f6e571bf43837d3fe2,0x1011010200011,[.raw 2 0x1d77ff5 31 0x233b23390a383c371e340530192e052c01280a23081d04163219012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4893.length) := [(0xabfd06f61d93e1cb6e64,13,13),(0xa53a1bc2765c254ac8f0,13,14),(0xf088008f6ead57dbfbc4,13,22),(0xb267279f0be3e95624ee,13,50),(0x4d9e2c7fc9dc1469bfc0,14,14),(0x6eade5ec186d923431d4,14,18),(0x6a4ee7a8bec570deec00,14,46),(0x4f9756cdb88a5f7701b6,14,55),(0x34117920fb3d36f05b79a,14,59),(0x13b1e9ba726b5e595c324,15,52),(0xd96ba4494bf4005e4656,15,56),(0x94e972e347f6716d77c8,16,33),(0x467eae3db75b04c26718,16,56),(0x11301c3396e3f1ab1fd9e,17,43),(0x820c867a9582348acefc,21,25),(0x281c1f8348a822629c62e,21,49),(0xb0e9b6c2494ec3f72140,22,24),(0x21c7ba46b229f63463d8,22,25),(0xe7322874260664084c1e,22,55),(0x10976c8bc40065cf0f3e,23,40),(0x3f86318c7dc06b3287384,23,59),(0x13d420fd80a443ba4fa,24,40),(0x191b99f2bdefa04f1dfa2,24,52),(0xd4ccdda71e6be63c5036,24,53),(0x5cf151c6dacf734be43c0,24,59),(0xb0356094b2ecaf3af690,25,25),(0x16a0b0d4435479498bee8,25,29),(0xaec7e96ae1bc4b8e7678,25,56),(0x309bfefac601aeae847fc,25,59),(0x229bfc0c39eb912e7e83c,26,35),(0x2f7bb1e2ebb939a41fdf2,26,52),(0x27bce9fd2d894c8b68876,26,55),(0x31bbceb04122ef317b49e,26,59),(0x94675da933638d605294,27,52),(0x6b99a3295a6cfcc2834c,28,32),(0x310b2e57cad98e12e3ec,28,33),(0xf7324d714529365b800,28,43),(0xf605f5ee55ddc92b4e94,29,32),(0xa740d5567b748ba4d7f8,29,33),(0xa438014c2b2c78b00942,29,44),(0x2a33c40a7bc300f526fb4,29,49),(0x19c4898ad3f6d9864fb6,29,57),(0x39335ee0df103ed53ce6,31,47),(0x31e27326c43bd7d86611c,31,51),(0x44dce39bdd820f9028d84,31,56),(0x79c8a27653385316f3e8,32,43),(0x289cb9db341d934f9da6,32,49),(0x1ce5cda4fa937fed696a2,32,52),(0x44afc2efc3ba319e4dd7e,32,59),(0x5b61fd44fc6f5d3c020,33,39),(0x209288c5e50c7bf145e4,33,40),(0x157c8a40747bde1ea9aee,33,45),(0xef55500cfc3c1c7762a2,33,59),(0x61b88ab7e5d7bc2a25c,35,38),(0x4a47e549229fce99d20b,38,49),(0x161e3c02df011de95537,38,53),(0x19d6921a56332673f6e9,38,55),(0x3f8c1029e65082f8b06a,40,50),(0x46e3a9e826a03f0e845a,40,52),(0x2c696bb578604b1c37b8,40,57),(0x6ca8aada9225e89fab1,41,50),(0x32af5af26872045552e,41,52),(0x6dbda8f24f03aa70a8f,42,49),(0x3984cfd6be8f731cf432,49,49),(0x829b0b16a3803c97da6b,50,52),(0xd39f49c21ff8ba712dff,50,54),(0x2990432e4e6096e3b1dfb,52,52),(0x3ed30bbcffcc45ef482c,53,56),(0x1558041ac77c9f92a8da2,54,57)]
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
theorem conclusion : AffineWireTree.Solves t4893 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4893

namespace W113Vega13.C00.N4896
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4896.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x315841805276defba2,0x110101011201,[.raw 2 0x35ddd7d 8 0x13a020131020c04]⟩,⟨2,0x1d1f7f0db435703674,0x210010001111,[.raw 2 0x3df7f55 25 0x1390214380a36053305320a31061d0218061206113c0c2815]⟩,⟨2,0x35b595ce463ccaa0ae,0x110020001111,[.raw 2 0x35fff55 29 0x139020a38053605330530052f052e021d021906180617020e020d1919]⟩,⟨2,0x1473da182ae4806946,0x1210010000111,[.raw 2 0x1df7fd5 23 0x137020a3805360531021d021c0218021202111e031413]⟩,⟨2,0x571af46c5e70409e3e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x27b83074761dfcc34,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3830ce0600517959ee,0x120101000110,[.raw 2 0x37ddfd7 8 0x130020132020304]⟩,⟨2,0x424e4c9350651ee1ca,0x1001010200110,[.raw 2 0x1f77fd7 31 0x131020c040a380534052f052d012814241e230621021d041c14031e002819]⟩,⟨2,0xce20778f13a1ec22,0x1011010200111,[.raw 2 0x1d77fd5 29 0x53705340a3205310a2f012a041d061a08160215020e32170138020304]⟩,⟨2,0x63cb4c8d95175a1e4,0x110101211001,[.raw 2 0x35ddd7d 31 0xa380534052f052d012814241e230621021d041c14031e0028190131020c04]⟩,⟨2,0x947e786cf1fabcd38,0x1021010111001,[.raw 2 0x1f7757d 8 0x132020304013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4896.length) := [(0x16c843d2330bd2c642,0,40),(0x10e9c096c3578ff7da4,0,54),(0x10f6bcfa44b26a466e8,3,13),(0x9e9cfd9dfdbdc34c44,3,14),(0x832c94b3ee60b27d88,3,24),(0x8d957ebc1436ea710,3,33),(0x4e20998c117855f2e4,3,38),(0x15e033b015c8d52ae8,12,13),(0x2f326fa8d6e3ceb9d4,12,14),(0x2fdb01ba0d003130c,13,25),(0x6d04d5e24ab96a864,13,26),(0x320dd89efff57de838,13,29),(0x912174324751bdeb78,13,36),(0x1ecb5a6931a1dfa626,13,53),(0x3e991c99fe43a3d598,14,29),(0x6ff1c0ed7113ae8dac,14,36),(0x9f79d22226d9e13cb0,14,53),(0x91d16dfc18845432a,15,47),(0x3a62aa12c44861c22,16,47),(0x43669c6c6a81db5260,16,49),(0x127f3342a965614930,17,43),(0x82efccc5071a79ca4,17,47),(0x167cdfacf3ef25f7f8,18,29),(0x1f85df770e5c8dba4c,18,35),(0x9aeb30e67b0c6d4,18,43),(0x79dc25806c03eaa50e,18,47),(0x84e40874c365d9f3a,18,50),(0x1ff948cd0435d0abac,20,24),(0xc7697b93cb5801917c,22,43),(0x315d5deab45f560276,22,47),(0x4a47ae624a6a5f6f84,22,51),(0x86db66b58df0166a64,22,54),(0x2248160ae5f001febc,22,56),(0x709c5515ae19003d10,23,50),(0x286af5f34e13a5c4f8,23,52),(0xaae8fd715dd465434,24,24),(0x1c9b143edda63b9c94,24,29),(0x10498015167fb7f0820,24,36),(0x198a8fab7a8ea15526,24,45),(0x10043ca24edea419798,24,46),(0x30a82cb6fa8e1898f0,24,47),(0xb3fe10c84e9190f680,24,53),(0x35b43931dd275002e0,24,54),(0x15013149e6c3f15e38,25,25),(0xc9b0d51deef892a504,25,36),(0x4d8f7e7ce49200786,25,56),(0x2cd2d73dc764e249d4,26,29),(0x4a7760a4ca96821978,26,47),(0x337f55b7da3ce1cfd6,26,53),(0x1bb9a8c03b8d4c2a,26,55),(0xbb8f24ad20a89679a,26,56),(0x48d6985610695b9a82,26,57),(0x5fd05aaf8b2ef9ae4,28,50),(0x3eae4adff7472a1d6,29,38),(0x1a9195068cbf7e23e,29,40),(0xe01955dcbd5973742,29,43),(0x27eb648e7a2c36da9c,29,49),(0xad08f531c0475f11a,29,50),(0x2e0f0a92a7569021e4,30,47),(0x1f6bdae514666df658,31,47),(0x54b646c6f5d404466e,31,54),(0x12a6bf94a4659686e4,33,54),(0x128b34ccae2c0e0212,33,57),(0x50b4d9a81c7712a29e,35,43),(0x4e9804c5fcf0f063ae4,36,58),(0x37a7b760afdc6d703,39,48),(0x50e054218e78bc72f,40,49),(0x288ca2e1dcbd2a5e99,40,58),(0x4640de356198fd6f3,42,47),(0x18881d2467f4d348c12,43,43),(0xac93879d6ed23b4c4,43,49),(0x75c8b30a7b578d9dc9,45,55),(0x8b59871a5e3a656dc2,46,55),(0xa9a7a72576f51866f6,48,48),(0x3fcf2d2cb274bf46ec,49,51),(0x645d0fc5e29e1f733c,51,51),(0x27f8f241c26f16d4c0,51,52),(0x33e151006083eb097a,52,52),(0xce7516f303d659fc8b,52,58),(0x11eee11586a9c712d51,53,55),(0xfa62faf97f31689185,56,58)]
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
theorem conclusion : AffineWireTree.Solves t4896 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4896

namespace W113Vega13.C00.N4897
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4897
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4897.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xf4e09ab4d849c,0x110020001111,[.raw 2 0x35fff55 29 0x139020a38053605330530052f052e021d021906180617020e020d1919]⟩,⟨2,0x1f466ef45c0816,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1ec7a205596a5c,0x110201000110,[.raw 2 0x35fdfd7 25 0x130020a3a0f390532052f0a24041d0618061704120a001915]⟩,⟨2,0x1ad83a4114daa,0x1210010000111,[.raw 2 0x1df7fd5 23 0x137020a3805360531021d021c0218021202111e031413]⟩,⟨2,0xdf7a8f6cc03f8,0x1001210111001,[.raw 2 0x1f7757d 25 0xa3a0f390532052f0a24041d0618061704120a001915013002]⟩,⟨2,0x95573309a93bc,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013a02]⟩,⟨2,0x3a9f46bb5b46c,0x1211010000111,[.raw 2 0x1d77fd5 10 0x1370209040138020304]⟩,⟨2,0x6d0430afe1c72,0x1001010100020,[.raw 2 0x1f777ff 20 0x13a02012a01290128012701265a21141a01af0f]⟩,⟨2,0x21294fa937d8,0x1001010101020,[.raw 2 0x1f7777f 19 0x13a020304053805330421021d021a020e0a0d]⟩,⟨2,0xa3832e082a7ae,0x1001010200111,[.raw 2 0x1f77fd5 33 0x131020c0200060a3a0f38053605340a2f052d01280a2306210420021d1e032319]⟩,⟨2,0x6ae8668dd3072,0x1011010200111,[.raw 2 0x1d77fd5 29 0x53705340a3205310a2f012a041d061a08160215020e32170138020304]⟩,⟨2,0x32d31bd6433ae,0x201101111000,[.raw 2 0x3f5d57f 23 0xa3805360531021d021c0218021202111e031413013702]⟩,⟨2,0xb7880fec6644e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4897.length) := [(0x89f1857d476ac,0,24),(0x93214914a877aa,0,50),(0x5c2e38fb8271ca,2,53),(0xb667d7797bc270,2,58),(0x889a07a6f65ac4,3,13),(0x1102f3ad156242,3,38),(0x10a89ca138166be,3,56),(0x1bf29e3da94838,12,33),(0x11a2cbc741f94,14,22),(0xc4aeca3b189f0,14,23),(0x1190d2e5336ce4,14,24),(0x3a19314c921e88,14,29),(0x6afc66659123c,14,31),(0x3de4f17c630980,14,36),(0x84aa79ddf50e3e,14,53),(0x40bbf3f2e0280,14,57),(0xa0fc4726b65bb0,14,58),(0x10f3d27ce570e4,18,24),(0x6238e45f805be,18,49),(0x12250908ea7a0c,21,54),(0x20e145e19ced9c,22,24),(0x9244cc34148d4,22,48),(0xf044fd53cc066,22,52),(0xad491e250e95e,22,57),(0x8697afd360e94,23,23),(0x218083aba7a5aa,23,50),(0x114e2591e23edc,23,51),(0x1ded9d56efba92,23,54),(0x2f1e36540fd94,24,24),(0x17ff25b9173778,24,29),(0x14fe046c9209f4,24,31),(0x1d08ab8fcb68c,24,40),(0xe926dc96c7118,24,45),(0x13316935727a12,24,47),(0x1d2b5211ad6a3c,24,51),(0x158a8527006760,24,53),(0x1371539dd4302c,25,29),(0x1426e3bb49ef88,25,47),(0x8e7a6cd46c508,26,26),(0x2eebe28f24afe,26,47),(0x3c48a6f6660d8,28,32),(0x148955f44628f4,28,57),(0xafd9259291e98,29,32),(0x2e191271c6cea0,29,33),(0x1e61522d74a0c8,29,50),(0xcd76993131718,29,56),(0xdd5e5447358d6,30,47),(0x19422bd95c3e0,31,47),(0x1d505b32ce1e5e,32,45),(0x2f14838feba130,32,48),(0x18a9a48e0cc9b2,32,49),(0x8eb63371d77e6,32,57),(0x1d29380585654,33,40),(0x57998dd9d1c7b8,33,45),(0x26012ae0c15318,33,51),(0x37f591481cd2c8,33,53),(0xe2e0ad4d9e94e,33,55),(0x5c3e6670af20aa,33,58),(0x5d20c46d5d956c,35,43),(0xb544a921b10c,40,49),(0x3573bee388dfb,40,50),(0x485f8b534d1774,43,43),(0xa1d6cc34d38410,43,47),(0x2f290db4b284e,45,49),(0x4085f6af04e01d,45,52),(0x86c9a00a2be247,46,47),(0x399989762e1fdf,47,52),(0x23dec6f0c3bf9a,47,55),(0x4ffb4638e7f6c0,48,49),(0x18cf1451791132,49,54),(0x54aea7163c31ea,49,56),(0xb5392020d38d51,49,58),(0x37a7d282fa4f72,50,51),(0x38d2938021b,50,56),(0x1161d3b7f5ea76,50,57),(0x1e47a9dfd1e36,51,52),(0x17744aae373429,51,57),(0x144fbffd4dddc2,52,52),(0x425cacdb6a070d,57,57)]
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
theorem conclusion : AffineWireTree.Solves t4897 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4897

namespace W113Vega13.C00.N4899
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4899
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4899.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2dd48,0x110101000210,[.raw 2 0x35ddff7 8 0x13002013a020004]⟩,⟨2,0x29fe0,0x1001010200110,[.raw 2 0x1f77fd7 31 0x131020c040a380534052f052d012814241e230621021d041c14031e002819]⟩,⟨2,45643,0x1210010001111,[.raw 2 0x1df7f55 25 0x1350205390a3805360531052b021d021c02180212020e1415]⟩,⟨2,32024,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1f9ea,0x2110010000111,[.raw 2 0x35f7fd5 8 0x137020139020304]⟩,⟨2,0x1941b,0x1210010000111,[.raw 2 0x1df7fd5 25 0x13702053a0a3805360531052d021d021c0218041214031415]⟩,⟨2,50989,0x1001010111201,[.raw 2 0x1f7757d 8 0x13a020004013002]⟩,⟨2,44376,0x1001010111200,[.raw 2 0x1f7757f 8 0x13a020130020004]⟩,⟨2,38045,0x2001101111000,[.raw 2 0x3f5d57f 8 0x139020304013702]⟩,⟨2,22136,0x201101111000,[.raw 2 0x3f5d57f 25 0x53a0a3805360531052d021d021c0218041214031415013702]⟩,⟨2,0x190d5,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404012c02]⟩,⟨2,71491,0x110101211001,[.raw 2 0x35ddd7d 31 0xa380534052f052d012814241e230621021d041c14031e0028190131020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4899.length) := [(10660,0,0),(23488,0,1),(23901,0,2),(23442,0,3),(22766,0,4),(24429,0,5),(23762,0,6),(23306,0,7),(23508,0,8),(23128,0,9),(23981,0,10),(22538,0,11),(22891,0,12),(0x3d9cc0,0,36),(0x25a97,0,40),(0x2833d9,0,47),(0x2bbd08,0,54),(0x29d72c,0,56),(0x1eb2f,0,57),(11588,1,1),(23813,1,2),(23386,1,3),(23572,1,4),(23503,1,5),(23046,1,6),(23622,1,7),(23714,1,8),(23042,1,9),(23369,1,10),(23190,1,11),(23739,1,12),(11276,2,2),(0x3c4b42,2,3),(23322,2,4),(22817,2,5),(24072,2,6),(23723,2,7),(23247,2,8),(24119,2,9),(23526,2,10),(23782,2,11),(22960,2,12),(0x720b2,2,36),(11731,3,3),(23451,3,4),(23468,3,5),(23396,3,6),(23444,3,7),(23467,3,8),(23411,3,9),(23454,3,10),(23442,3,11),(23452,3,12),(0xb9782,3,24),(0x675ec,3,28),(0xc5de1,3,31),(0x83e3b,3,32),(0x35f900,3,52),(0x12cf55,3,58),(11237,4,4),(23277,4,5),(24736,4,6),(23019,4,7),(24004,4,8),(23116,4,9),(24088,4,10),(23403,4,11),(23696,4,12),(11292,5,5),(24093,5,6),(23526,5,7),(23798,5,8),(23601,5,9),(23542,5,10),(23895,5,11),(23757,5,12),(10729,6,6),(23847,6,7),(22854,6,8),(23540,6,9),(22596,6,10),(23183,6,11),(23162,6,12),(11371,7,7),(23372,7,8),(23134,7,9),(23621,7,10),(23789,7,11),(23987,7,12),(11219,8,8),(24208,8,9),(22994,8,10),(23735,8,11),(22711,8,12),(11231,9,9),(23671,9,10),(23142,9,11),(24329,9,12),(11489,10,10),(23598,10,11),(23332,10,12),(11326,11,11),(23148,11,12),(11100,12,12),(0xb5fa9,12,49),(0x164653,12,55),(0x4ba321,12,58),(48493,13,22),(71969,13,47),(0x11a570,14,36),(0x542de,14,52),(0x60f26,14,54),(97226,18,33),(29753,22,25),(0x35285,22,29),(70429,22,53),(0x76a86,22,55),(0x5fc5f,23,47),(53880,24,49),(0x3f3fd,24,52),(0x51208,24,57),(18964,25,49),(0x2fddb,26,49),(32984,26,57),(0x29192,29,32),(0x5986d,29,35),(2381,29,40),(0x4f11f,29,58),(0x5608e,31,47),(0x232a2,31,51),(91668,32,51),(0x51d2b,32,54),(29622,33,47),(0x1b89d,33,51),(0x5d86f,33,53),(0x3322a,33,54),(0x55697,33,55),(0x3822d,33,56),(0x45e54,33,57),(0x240f2e,34,58),(0x2a711,35,55),(0xb44c5,36,58),(3434,40,47),(87516,43,43),(0x12112f,43,47),(0x33d86,43,52),(17918,43,56),(0x37ca9,45,52),(57462,45,55),(0x6b78c,45,58),(0x5c26f,46,49),(58052,47,55),(0x60b34,47,56),(44635,47,58),(0x4a12e,48,48),(0x1dd69,48,54),(23706,48,55),(0xfb712,48,56),(75618,49,53),(0x2b58b,50,50),(0x96448,51,52),(0x9fefe,53,55),(0x9dc35,53,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x24336,![1,-4,0,0,-2,2,-1,0,0,0,2,3,-3]),(691,![6,-14,-14,0,5,-17,-1,40,29,-2,5,-26,-12]),(0x230c4,![2,0,0,0,3,1,-4,1,-2,2,-2,0,-2]),(13,![16,-1,0,0,31,8,-40,13,-24,18,-21,2,-17]),(151,![26,-19,25,0,11,-3,-22,-6,20,-31,-8,3,40]),(2970,![40,8,-22,0,0,-28,16,-1,-2,13,-3,24,7])]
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
theorem conclusion : AffineWireTree.Solves t4899 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4899

namespace W113Vega13.C00.N4900
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4900
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4900.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x28b0b3c1e5f3a28,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b020f3a0f360a350532052e0218021702160412060e040d0a0c2819]⟩,⟨2,0x2bf24c9370a4d8,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c04013a0204020306]⟩,⟨2,0x1778554f4ad8b20,0x1001010101120,[.raw 2 0x1f7775f 12 0x131020c020306013a020404]⟩,⟨2,0xeef181d0684e5c,0x2110010000111,[.raw 2 0x35f7fd5 8 0x137020139020304]⟩,⟨2,0x1cfd8e299fe5a8,0x2110010001111,[.raw 2 0x35f7f55 6 0x13502013902]⟩,⟨2,0xe892bebf7c0250,0x1210010000111,[.raw 2 0x1df7fd5 23 0x137020a3805360531021d021c0218021202111e031413]⟩,⟨2,0xd4b7eeb5801ca,0x1210010001111,[.raw 2 0x1df7f55 25 0x1350205390a3805360531052b021d021c02180212020e1415]⟩,⟨2,0x11f9f4888aa768a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x126f9d8013c4cc2,0x110101010021,[.raw 2 0x35dddfd 12 0x13a0204040131020c020306]⟩,⟨2,0x589bbaae29dbc0,0x110101011021,[.raw 2 0x35ddd7d 12 0x13a02040203060131020c04]⟩,⟨2,0xeeed72ef69dde2,0x1001210110100,[.raw 2 0x1f775df 19 0x5380533021d021a0418020e0a0d013a020304]⟩,⟨2,0x6310c5dfa66f26,0x2001101111000,[.raw 2 0x3f5d57f 8 0x139020304013702]⟩,⟨2,0x16c9051514b83cc,0x1211011000011,[.raw 2 0x1d75ff5 29 0xf3a0f360a350532052e0218021702160412060e040d0a0c2819012b02]⟩,⟨2,0x85bee296465006,0x1001010110120,[.raw 2 0x1f775df 29 0x539053805370f310a300a2f052e052b081a0418080d1e17013a020304]⟩,⟨2,0x1bdd07c3d7a0b86,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0xce2d6e6597a4ee,0x110201001011,[.raw 2 0x35fdf75 19 0x13a02030405380533021d021a0418020e0a0d]⟩,⟨2,0x4bb6e22f453a80,0x110101211000,[.raw 2 0x35ddd7f 40 0x373a02b63801c836373401ff2f08286e233a210e20241c0e190e1004ec0304a11b0131020c020006]⟩,⟨2,0x3050a0aba1a7e4,0x110210000111,[.raw 2 0x35f7fd5 23 0xa3a0a3705320531052b041f021d04180f110139020304]⟩,⟨2,0x1e74005980b9b6,0x100101210000,[.raw 2 0x37dddff 22 0x13802012a01290128012701261421141a461601af11]⟩,⟨2,0xc03f169495f678,0x100101211000,[.raw 2 0x37ddd7f 29 0x138020304053705340a3205310a2f012a041d061a08160215020e3217]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4900.length) := [(0x37d328c9910a44,0,39),(0xa2bf7f9029eec,0,40),(0x643908ec737aaac,0,46),(0x203dbed82c2cc1a,0,54),(0x96374fb2ee548d0,2,46),(0xa6350239f506b8c,3,26),(0x12da8e0fddc3e84,3,40),(0x46accfd68762cfc,12,33),(0x5e49fbfff62db0,13,13),(0x2bf375a3eff797c,13,29),(0x1aba2cd2c0cf5f0,13,50),(0x335de743be6b9c,14,14),(0x633febe2118e30,14,23),(0x12a3741c78a8534,14,24),(0x373b8bc89ebb2,14,38),(0x1c99e43150300e,14,40),(0x7d8e106401a96d8,14,46),(0x2f289d98457b0b6,14,51),(0x56e0ea20cd3009c,14,53),(0x2eb05a15e86f360,18,35),(0x1e19408e135503c,18,43),(0x924f1467000bef2,22,52),(0x3a1b90520a73d6,22,56),(0x2b4afa690d225b0,23,47),(0x18e8c0f5b64612c,23,50),(0xd23319af03e80e,23,57),(0x1c68fe14d60d5c,24,32),(0x1e9e2e97a93ab4,24,38),(0x4fc9850e6a48e4,24,40),(0x5e44e0c8c4e023e,24,46),(0x5aacd37db4e68fe,24,47),(0x319955c4b3f346a,24,51),(0x18110bd40dbf1b0,24,53),(0x527b8d10ea1637c,24,54),(0x1399892351d6e98,24,55),(0x1c065a9495bd302,25,47),(0x36a34d1891a0b6,25,50),(0x29411c3fbdf68a0,25,57),(0x4f6678dd0e60bc0,26,35),(0x5d015c6b325d4,28,56),(0x1b573a87ce6943a,29,56),(0x1194e3fe9945cdc,31,32),(0x32beb32d3d25ee,31,47),(0x1fa30081ac67cd2,31,51),(0xa11749ab623e8e,31,54),(0x19a736233848cf4,32,32),(0x1ff14b18b4c18da,32,45),(0x2b18e94a58b4b48,32,49),(0x16cbe5bf7a0001c,32,51),(0x4d8d842139f71ca,32,58),(0x391682d7c98ca0,33,40),(0x1c2ad25d3d45552,33,46),(0x42569560d406a64,33,53),(0x2f268c7e40a6d6a,33,56),(0xcbdb98b06a79774,33,58),(0x159a5043f65d4410,35,43),(0x4e7cda3c436fc,40,44),(0x6fa0fb5b6b6d5b,40,49),(0x81a87f015c2da8,40,50),(0xc5ae71fb81a696f,43,47),(0x5262adc21878aef,44,58),(0x295883be18b856b,47,55),(0x3c4629f25b700ae,47,56),(0x14812602607f512,49,52),(0x6262a705c5a695f,49,56),(0x72a0b759b6ff80e,49,58),(0x4e84c5888075598,50,53),(0x90cc416b143656,50,54),(0xba0a51ddceff49d,50,58),(0x96bd1c6f5ceadda,53,53),(0x6ce210d4b1f696,56,57)]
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
theorem conclusion : AffineWireTree.Solves t4900 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4900

namespace W113Vega13.C00.N4902
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4902
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4902.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1d62a,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13502013702]⟩,⟨2,52081,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1380135012e06013702]⟩,⟨2,0x311f6,0x1110010001121,[.raw 2 0x15f7f5d 25 0x135020a3705310530052f0a2e052b0a24061d021a02191415]⟩,⟨2,0x29ff6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2a0f7,0x110101011201,[.raw 2 0x35ddd7d 12 0x13801370135060131020c04]⟩,⟨2,10017,0x110101010201,[.raw 2 0x35dddfd 12 0x13802013701350131020c08]⟩,⟨2,74823,0x1001010100210,[.raw 2 0x1f777f7 12 0x131020c0401380137013506]⟩,⟨2,0x2eb51,0x120101000110,[.raw 2 0x37ddfd7 10 0x1300201370135013206]⟩,⟨2,5897,0x1010010200110,[.raw 2 0x1df7fd7 31 0x134020c0405380a370a310f2c142b061f021d081c041a0219021710123c19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4902.length) := [(11982,0,0),(25195,0,1),(25746,0,2),(24886,0,3),(24985,0,4),(24796,0,5),(24507,0,6),(24704,0,7),(25476,0,8),(24520,0,9),(24107,0,10),(24675,0,11),(25491,0,12),(0xb317e,0,13),(23698,0,47),(0x36b0bb,0,50),(94378,0,52),(0x148ff5,0,54),(12036,1,1),(25097,1,2),(24899,1,3),(23908,1,4),(25769,1,5),(25370,1,6),(24201,1,7),(24543,1,8),(24745,1,9),(25878,1,10),(25020,1,11),(24542,1,12),(11801,2,2),(24930,2,3),(25887,2,4),(24618,2,5),(25329,2,6),(25559,2,7),(24218,2,8),(24754,2,9),(25188,2,10),(24812,2,11),(24362,2,12),(0x125fb0,2,47),(12441,3,3),(24879,3,4),(24846,3,5),(24871,3,6),(24891,3,7),(24878,3,8),(24882,3,9),(24886,3,10),(24912,3,11),(24888,3,12),(0x1f6c23,3,47),(0x1ec43b,3,50),(0xbb5bf,3,51),(0x3a5e1,3,52),(0x6d9c69,3,54),(0x68a95,3,56),(11604,4,4),(25881,4,5),(24842,4,6),(23433,4,7),(24856,4,8),(25638,4,9),(25510,4,10),(25608,4,11),(24804,4,12),(12085,5,5),(24477,5,6),(25357,5,7),(24917,5,8),(25053,5,9),(23998,5,10),(24916,5,11),(25100,5,12),(11989,6,6),(24659,6,7),(25328,6,8),(26084,6,9),(23902,6,10),(25362,6,11),(25306,6,12),(12090,7,7),(25248,7,8),(25740,7,9),(25330,7,10),(25270,7,11),(24889,7,12),(12287,8,8),(24898,8,9),(25569,8,10),(24840,8,11),(24479,8,12),(11065,9,9),(25541,9,10),(23532,9,11),(24883,9,12),(11748,10,10),(24874,10,11),(25505,10,12),(12146,11,11),(25029,11,12),(12246,12,12),(0x882e6,12,24),(0x6ed1f,12,56),(45548,13,55),(37420,14,29),(0x4080a,14,36),(20093,14,43),(0x4a0a9,14,52),(0x6bbb2,15,55),(0x36ff2,17,47),(1035,21,53),(0x1bfc6,22,24),(88995,22,36),(0xd9e6a,22,43),(38703,22,53),(0x56027,22,54),(0x38bd6,23,47),(80314,23,50),(0x5a87b,24,54),(47669,24,55),(13099,25,29),(0x5c422,25,36),(0x2db2e,26,36),(86376,29,33),(0xbd81d,29,35),(0x40908,29,49),(0x59315,29,52),(0x86010,29,54),(0x1b992,29,55),(0xbbffa,29,56),(29788,31,47),(0x76a32,31,53),(23837,33,40),(0x25f3a,33,43),(0x997d3,33,53),(28543,34,56),(0x6f389,35,36),(0x443c0,35,56),(0x5f5fa,36,47),(0xe68f1,36,50),(0x2d544a,36,55),(0x48ad66,36,56),(30789,40,52),(46934,40,55),(38066,40,56),(0x112a0b,43,43),(73818,43,47),(0x661e8,43,48),(97542,43,49),(0x9192f,43,55),(0x998bf,43,56),(0x55c00,46,47),(0x112a39,47,49),(0x30e58,47,51),(0xdce0c,47,53),(0x588f3,48,49),(80019,49,49),(0xc19e7,49,51),(0x1c917b,49,54),(0xc8fc8,51,52),(23927,51,53),(0x9c382,52,53),(0xeca71,54,55),(0x1d47eb,54,56),(0x117be6,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(768,![2,-17,19,0,-40,15,-12,-30,3,38,7,22,-1]),(67778,![1,1,1,0,3,2,0,-4,-3,-2,-2,2,1]),(254,![12,12,11,0,27,19,2,-40,-30,-16,-19,21,5]),(42702,![2,-3,-1,0,-1,2,3,0,-2,-3,4,-1,-2]),(175,![18,-26,-10,0,-14,22,30,-4,-16,-27,40,-7,-16]),(341,![36,5,-40,0,15,-12,-2,12,-21,38,5,18,-17])]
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
theorem conclusion : AffineWireTree.Solves t4902 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4902

namespace W113Vega13.C00.N4904
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4904
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4904.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xdb8e09aa7fc6fd0b6e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa2055437039ed08f40,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x238998fcfb3355287a6,0x110101000120,[.raw 2 0x35ddfdf 23 0x130020a3805350532052b0221021d021a021902170f13]⟩,⟨2,0x164386a4dd3349809a0,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13502013702]⟩,⟨2,0x15370d5f082f75e042,0x1120010001111,[.raw 2 0x17f7f55 10 0x1350201370132013006]⟩,⟨2,0x49cc0f46955e82ff88,0x1001010111021,[.raw 2 0x1f7757d 23 0xa3805350532052b0221021d021a021902170f13013002]⟩,⟨2,0x862fb294aa5dc3213e,0x110101011201,[.raw 2 0x35ddd7d 8 0x139020131020c04]⟩,⟨2,0xb73d4aabcc6a72d35a,0x1010200110,[.raw 2 0x3f77fd7 31 0x1310205380a351430142f02281e2432230a21021d041908121e0c1400371b]⟩,⟨2,0x68cf7c49990c2b730,0x1001010101020,[.raw 2 0x1f7777f 17 0x138020533052b0421021d0219020e0a0d]⟩,⟨2,0x15d424f5d7bd717f1a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x403d325d116fc70110,0x1011011200011,[.raw 2 0x1d75ff5 12 0x12f012e012c020008012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4904.length) := [(0x8030a70624484de0e8,0,13),(0x896f25601333acdcc0,0,38),(0x3fcd93ed4cb7283058,13,25),(0x933a5e26c1912ea48c,13,33),(0x31ac80f6521e65f4134,13,55),(0x13682778f59ece74d8c,13,56),(0x70b4273e712d50e9e0,14,24),(0x2c3b936a960720b9d20,14,29),(0x3969aa463a7bf61adac,14,36),(0x143371f971be3176ee4,14,43),(0x412dd18e3b4216719b4,14,53),(0x1b81b2bf8766f34eb74,14,56),(0x20cf1d331661ff28d4,15,57),(0x2a9fbf6391f681f0bbc,16,57),(0x16a61223c026cb5f114,17,43),(0x16923a2e3bea60cc8b6,18,47),(0x7ce8414b4af1668f7c,21,53),(0xcabf965ef63196a94,22,24),(0x1aadc00048093a4babe,22,43),(0x890e1a1380044d9cfe,22,48),(0x1f9e10f1a6d1e14d886,22,49),(0x1d150a55a82bd04e210,22,51),(0x2179c750b5436b2cf8a,22,54),(0x4b5167da57ab86d10c,23,47),(0x199a43d3ab62bdf7bc,24,32),(0x2ee7aa6055da5beda,24,40),(0x2a37830b233e79df64a,24,48),(0x27768c7aca767f698a6,24,51),(0x24495da2bc723db9ee0,24,54),(0x1a5a9816bdc043d3650,24,55),(0x1ebfc3f59623794e8c0,25,50),(0x5efc86348be38741d4,25,56),(0x1030de322cdace6b130,26,47),(0x2228085873045eb12ee,26,50),(0x63bad8f161bfe1c58dc,26,53),(0xf7f223535c2369fede,26,56),(0x238768175e7854007c6,27,48),(0x12770f2b674c1d836a0,27,51),(0x333a81121660a10f90,29,31),(0x3978d70d2b409fbe8ec,29,43),(0x18440f29068202c175e,29,44),(0x344025e7c282c22cea,29,48),(0x13354b99564b55ef42e,29,49),(0x3ee9c190c13c1c5b4c,29,52),(0x3ec18b5a65c7c3fd1c,29,53),(0x20091e2e88c6c32dc3e,29,54),(0x3876b9a317c49bf4c80,29,57),(0xa54d7f5c29ef86a0f0,31,47),(0x1aed22ea593c4da1c64,31,54),(0x38ed7caeaedfe5c6a0,31,57),(0xd2ee387f2642bf406e,32,43),(0x20d624d7069b4c78a10,32,56),(0xabb16325de6e5f5d9c,33,33),(0x3f870816b9ff9449506,33,52),(0x6b4bec00802b2e0280,33,53),(0x52fcabd78df2f5f062,38,55),(0x5aa638f19fed0e764f,38,56),(0xf38dcec4d62abe139,40,49),(0x291fe541d42e49bb1a,40,50),(0x5a8d808abc4b03186c,40,52),(0xe47042d90d20b74ea,40,55),(0xfca276371ba47172dc,40,57),(0x9f0f08a90f05c32c5,42,43),(0x45b4198c79550b7f3fe,43,43),(0x6016f3fe9a267b5680b,43,47),(0x7cfac6c7b4bea851e1,43,48),(0x7a9472624edbaff7b08,43,49),(0x85d7376d0fc5823b11,47,49),(0xa1e0dd921a9f7bb63b4,48,51),(0x1a2f3d7eb023af63ad7,49,53),(0xaf73a33c4a3d366f2,49,54),(0x244a8f25d52d5af95fd,49,56),(0x20b77b4db7918b992d5,50,52),(0x380a64544c99c081b4,50,56),(0x11d2900496cdbf9f6b3,51,51),(0x21751f728d5bcba12c0,51,57),(0x13d4c8bd4d23f6a3095,52,52),(0x1fe45adeae4a3b5700,52,53),(0x1083140a340ef02f7c1,52,54),(0x17b90972bbcb748e21d,52,56),(0x1a638ee34b746c747f9,54,55)]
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
theorem conclusion : AffineWireTree.Solves t4904 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4904

namespace W113Vega13.C00.N4906
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4906
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4906.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x686237f7fe022d9a260,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x52f6bc6b71816763e0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x54567a4e84f9e6deba0,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13502013702]⟩,⟨2,0x15705f63bbbdbb51680,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02012f012e012c020008]⟩,⟨2,0x1f05f46ebbcd91f8800,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404012c02]⟩,⟨2,0x115413326784b1f2a00,0x110101211101,[.raw 2 0x35ddd5d 17 0x12a01280a2118200a1a46003c0d013902]⟩,⟨2,0x2f159e6281e8fc12c00,0x110101000210,[.raw 2 0x35ddff7 8 0x13002013a020004]⟩,⟨2,0x45105efe0a5e46448d2,0x1001010111200,[.raw 2 0x1f7757f 8 0x13a020130020004]⟩,⟨2,0x3b57dda461aea038640,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d020f390a350a320a2b0a24061d041a081902180a002315]⟩,⟨2,0xb18ba1b88eec0613ce,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13a02012c022404]⟩,⟨2,0x778c3655f6194a9e0,0x1110210000111,[.raw 2 0x15f7fd5 23 0x5390a350533052b1424041d0218040e0a000f13013702]⟩,⟨2,0x13509047a68c055ce80,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13702013502]⟩,⟨2,0x68b0d13c2f7609bba0,0x110101000211,[.raw 2 0x35ddff5 8 0x130020004013a02]⟩,⟨2,0x1e2c6b7d6472bd16400,0x1001010200010,[.raw 2 0x1f77ff7 17 0x13902012a01280a2118200a1a46003c0d]⟩,⟨2,0x22478651e53d69b1ce0,0x1001010101020,[.raw 2 0x1f7777f 17 0x138020533052b0421021d0219020e0a0d]⟩,⟨2,0x4b70ea29d812247d20,0x1001010100020,[.raw 2 0x1f777ff 20 0x13902012a01290128012701265a21141a01af0f]⟩,⟨2,0x10d775009d988ac2a0,0x111021000010,[.raw 2 0x357dff7 10 0x13602013a0224020006]⟩,⟨2,0x2b01508c53a5294ad00,0x111021000011,[.raw 2 0x357dff5 8 0x12c02013a022404]⟩,⟨2,0xe15a25c3f4af303200,0x1010200110,[.raw 2 0x3f77fd7 29 0x13102053905350a300a2f01280a2414230621021904120a0c0a001919]⟩,⟨2,0x508d891e8796b4540,0x1011010200011,[.raw 2 0x1d77ff5 14 0x139012f012c020008012b020604]⟩,⟨2,0x7726cece0e81484000,0x21101110000,[.raw 2 0x3f5d5ff 10 0x1370132013006013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4906.length) := [(0x24f827e3a21d26cf320,0,40),(0x11992308cd1d27590a0,0,41),(0xa4486649dcd52957c0,0,42),(0x2295537a88a194b3c20,3,40),(0x2c6200169ab783555c0,13,29),(0x1b1883a2cccb1df8740,13,33),(0x157a864e4923fc781e0,13,53),(0xdc2955028ec86aea0,13,56),(0xfe8d9ac9a2a0481440,14,14),(0x2e2611f55046cb8f340,14,18),(0x8dc21bba042c325400,14,22),(0x22d69681a3f5687f780,14,27),(0x81ab50e8512caefa80,14,29),(0x337280e13fa742daa80,14,53),(0x6795ec43355a03c0e80,14,56),(0x6c4bc4db16e47224340,15,47),(0x19c8453746dbfb4cf00,17,24),(0x7a4fab98c53b89c060,17,43),(0x49024c6a8a8512ea820,17,51),(0x3251d5355ebf36be40,18,24),(0x294dbcb078d6378b2c0,18,33),(0x4514e40c04ad1dacbc0,18,43),(0x733b772bed862543e0,18,52),(0xcd362d2d6f85709b00,18,53),(0x26b22eb81e0cb8c04c0,22,31),(0x14af5c06c56be39839c0,22,43),(0xb928ae6d39056a870e0,22,51),(0x4aee5c26ab557008d40,22,52),(0x47374b5e9db38380780,22,58),(0x12a4d89f81d6a21a780,24,24),(0x84b213747fea72d7000,24,47),(0x30e889c0c8b4c0b1de0,24,51),(0x3a65548b252f0285c00,25,29),(0xc5d906737edd9f76a60,25,47),(0x2709ebbadfee14012c0,25,56),(0x69e5bf958a098180c00,25,57),(0x75cc14de378d3e7e120,26,50),(0xd16cb260aab56c5c440,26,53),(0x964486facf91f9d8a60,26,57),(0x4ffca646a9287bf1a0,26,58),(0x44bf30224f101c0ff60,28,43),(0x38140cdf6a0314f4240,28,52),(0x434b78e67a780718580,29,32),(0xf2830842b2090117cfa,29,58),(0x4352537e261c512760,31,40),(0xc064b4a4ca8f29257e0,31,45),(0x1089cefdd6015b5b5060,31,51),(0x64e9a905f113cc52020,32,43),(0x33d101abf11926789a0,32,47),(0x583ce46a85397632a0,33,40),(0x19438619c900ba809a0,33,47),(0x11bebcd158608550a720,33,53),(0x10d119601620af2db040,33,56),(0xf13efe748b2090590,38,47),(0x25f290ab7b7faab5bc0,38,55),(0x22ab0e379749b0ff00,39,48),(0x74fc9da967026ddb0,40,44),(0xdf49c00458442e2f70,40,50),(0x17b545b12018439f30,40,52),(0x6044dd6e78338fddb0,40,55),(0xe87f162495f7be5529,40,58),(0x5f1c31741658236750,41,55),(0x1e908859566dafd3ce,41,58),(0x99ad6e7d2f58e432f0,42,48),(0x1c9ceb4e913427c0ffa0,43,43),(0x3034907505765a4c8c0,49,49),(0x1114c21ad6843d048e0,52,56),(0x339cfef539576c72ee0,53,53),(0x229d7d5dc853b44c160,54,54),(0x21b97bcd101681cee8ef,56,58),(0x26ac3f6d90a358ad6112,57,58)]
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
theorem conclusion : AffineWireTree.Solves t4906 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4906

namespace W113Vega13.C00.N4907
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4907.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1707c0d2ecd343734,0x200100111100,[.raw 2 0x3fdf55f 30 0x12b0203a93a03a938042911280427281f2816281202fc0e01fa0d0ca715]⟩,⟨2,0x32afa2f73df9d198,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013902]⟩,⟨2,0x557d7f9b71490dc2,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110139020004]⟩,⟨2,0x38221c12f4bf4d5c,0x100100211100,[.raw 2 0x37dfd5f 30 0x12b022d3a0f340f2f232e032801270621061d161918161815060d019619]⟩,⟨2,0xabd5f4ea9dd3e7d6,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13502013702]⟩,⟨2,0x501cd6f181b33d3a,0x110201000110,[.raw 2 0x35fdfd7 23 0x13002053a053805350532052b021d041804170a000f13]⟩,⟨2,0x76d56ed651e2044,0x1001210110100,[.raw 2 0x1f775df 21 0x533052b021d02190418020e0a0d013a0137013506]⟩,⟨2,0x9ee62e4c003fecd8,0x1001010101120,[.raw 2 0x1f7775f 10 0x138020204013a020404]⟩,⟨2,0x29d816049ee6c3e0,0x1001010100120,[.raw 2 0x1f777df 25 0x131020c040a3a05380f370a350532052b0a240621040d1413]⟩,⟨2,0x54659797010b978c,0x1001210111001,[.raw 2 0x1f7757d 23 0x53a053805350532052b021d041804170a000f13013002]⟩,⟨2,0x2217deaad1c65e,0x110101011021,[.raw 2 0x35ddd7d 25 0xa3a05380f370a350532052b0a240621040d14130131020c04]⟩,⟨2,0x44e9075eaee7830c,0x1001010110021,[.raw 2 0x1f775fd 23 0x53a053905350532052b021d021a041902180f13012d02]⟩,⟨2,0x422b2abf0dcfdc8,0x110101211001,[.raw 2 0x35ddd7d 31 0x373a0a340a2f2d2b04283c231a210a20041c0a1908170a1678190131020c04]⟩,⟨2,0xb242b1ade452c90,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13702013502]⟩,⟨2,0x48246216911c130a,0x100101211100,[.raw 2 0x37ddd5f 17 0x12b0206041e3a1e391e3201291616550b]⟩,⟨2,0x84ff8a6046fd7c7a,0x1211011000011,[.raw 2 0x1d75ff5 30 0x3a93a03a938042911280427281f2816281202fc0e01fa0d0ca715012b02]⟩,⟨2,0x129bf05ce56c4cb56,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x3fe9d246338647ee,0x110201001011,[.raw 2 0x35fdf75 21 0x13a01370135060533052b021d02190418020e0a0d]⟩,⟨2,0x144d3f2de7debf74,0x1001010200011,[.raw 2 0x1f77ff5 24 0x139020004012a012901280127012614214620141a01af11]⟩,⟨2,0xe1f2034448429f0,0x1001010100020,[.raw 2 0x1f777ff 20 0x13902012a01290128012701265a21141a01af0f]⟩,⟨2,0x22adb8c454ff6a58,0x1011010200011,[.raw 2 0x1d77ff5 17 0x1e3a1e391e3201291616550b012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4907.length) := [(0x393ba3aa48b3e0ec,3,38),(0x16652840697ba230,3,40),(0xad3efc05ad565400,13,13),(0x65e1699330ceb764,13,29),(0xaa3ad36add6b3be4,13,33),(0x201ee991c9e0a894e,13,55),(0x39737cf44082b2d0,14,14),(0x2a7e2043cbdbead4,14,20),(0x13ddb63bbfe0c91c,14,23),(0x160196fb22274ba30,14,24),(0x539d699e1656c638,14,31),(0x14f1092bae671c0c,14,39),(0xc677f7ff8513504,14,40),(0xbea64933bcbe95e4,14,53),(0x42e7b5315700cb72e,14,58),(0xa2ff56f33d61f0d8,17,43),(0x1a5a87cb10243bdc,18,25),(0x10239361cac5c6a8,18,50),(0x194355da41c65138,20,52),(0xf7b4b4e8d5650ac,22,25),(0x14d8faf9827e60422,22,43),(0x1f0d0e61955b9b37a,22,52),(0x11ed435ef99ef1fde,22,53),(0x454b2ff0f940a24,23,40),(0x6c2687bd6581910,23,50),(0x5809c968ba85296c,23,53),(0xee30d81a5b84430,24,39),(0x40b00f4b3117fa1e,24,40),(0x269626f2dfa8c36b4,24,45),(0x56f33bbf6b968be6,24,46),(0x1844db4b2622d9b54,24,47),(0xab7d57e9077d3392,24,51),(0xd43b652c91478a6e,24,56),(0x9de373405d5f7b9c,24,58),(0x16e4b01240358858,25,29),(0x18034b08b01b24632,25,47),(0x6c9118b74cb27b26,25,57),(0x144593ee87221e8d6,26,53),(0xa780002c37dc7112,28,52),(0x10d0b079de67851a,29,52),(0xe3fc75a54ff733c,31,40),(0x1bcec59b3888f5030,31,47),(0x257216258de32f96,31,50),(0x2eaf31c16bf27736,31,51),(0x172130e7f0af8d6bc,31,54),(0x36b7f7a3b8c370a48,32,43),(0x2d42d81a7ef43a5fe,32,45),(0x8a445b8d43cb962a,32,47),(0x320bbfde5c337a42,32,48),(0x5c6f1accb0abba18,32,49),(0x1d3b42f0d14812dcc,32,55),(0x29eea7d95c4f423c,33,40),(0x3c0f493ec2f3bb4f2,33,53),(0x9aa35503849aeaaa,33,54),(0x26dbf17405b00956a,33,57),(0x772347f2a78b94112,33,58),(0x420501605893665a,35,43),(0x2459d96ba147fd0b,38,55),(0x4df1c16fc1ff3098,40,50),(0xf67883a31184722,40,55),(0x25abb52a8bb1060ca,43,43),(0xe9072ce3fd2ff725,43,47),(0x8ad1623dcec44ee5,47,53),(0xf48190099c33d9fa,50,58),(0x281a88505024ee220,51,52),(0x1c9d8e607d9581ca7,51,55),(0xbb1f3c0339f82fa2,52,52),(0x159e2a18ec3b70576,52,55),(0x12ed0a2684b5c18e4,52,58),(0x1ca4b9e99e4f47aca,53,53)]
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
theorem conclusion : AffineWireTree.Solves t4907 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4907

namespace W113Vega13.C00.N4911
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4911
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4911.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x4b1e644b30c6326402500,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x17827797f3ef55ced045a,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x29a8a0722721eeafb1c1c,0x1000210101100,[.raw 2 0x1ff775f 24 0x138020304012a01290128012701261421461d141a01af11]⟩,⟨2,0x50c65dcabd00df55e389a,0x1000120101100,[.raw 2 0x1fdf75f 23 0x138020304053605340a2c052b021d021a0217040d0f11]⟩,⟨2,0x1795056aeb974772dee5e,0x1000210100100,[.raw 2 0x1ff77df 15 0x13802192d01280c1d0a1a0a031e0b]⟩,⟨2,0x167dc19d35d7c289b140c,0x1001010100210,[.raw 2 0x1f777f7 10 0x131020c040136020004]⟩,⟨2,0xe7e0622ad1cc6f1b6924,0x1000120110100,[.raw 2 0x1fdf5df 10 0x138020404012c020304]⟩,⟨2,0x117eb76823f50be14faf0,0x1101211000,[.raw 2 0x3f5dd7f 14 0x1350203040134020c020b020008]⟩,⟨2,0x3917b0bdfb8ed245822c8,0x110101011200,[.raw 2 0x35ddd7f 10 0x136020131020c020006]⟩,⟨2,0x1f35a2477bef48e5598dc,0x110101011201,[.raw 2 0x35ddd7d 10 0x1360200040131020c04]⟩,⟨2,0x1561bba3465b59ee08a6,0x120101000110,[.raw 2 0x37ddfd7 8 0x130020132020304]⟩,⟨2,0x83a52605ba7bc26d760e,0x110102011100,[.raw 2 0x35dfd5f 8 0x13602012e020004]⟩,⟨2,0x18008ee7ff14b2f2b9056,0x1010010200110,[.raw 2 0x1df7fd7 21 0x134020c040531052c052b0221021c021704120f0f]⟩,⟨2,0x24196d9c6c5a3e4d4842,0x1110010200110,[.raw 2 0x15f7fd7 14 0x134020c020b0601350203020006]⟩,⟨2,0x1fbd0f6c69bed9e4b806e,0x1110010200111,[.raw 2 0x15f7fd5 14 0x134020c020b0200080135020304]⟩,⟨2,0x12ddfa08848de9d8421c8,0x1001010100211,[.raw 2 0x1f777f5 10 0x131020c020006013602]⟩,⟨2,0x15870cb981b6d021a603e,0x1021010110001,[.raw 2 0x1f775fd 6 0x13202012d02]⟩,⟨2,0x411bbd08f2b463003234,0x111021001011,[.raw 2 0x357df75 10 0x12c0203040138020404]⟩,⟨2,0x1011e81220a1e3bc4b37e,0x101101211000,[.raw 2 0x375dd7f 36 0x193702ac35192e192d01af2c02ac2b042701263c12320d058a0303db170134020c020006]⟩,⟨2,0xf6f60cab25d08a647bca,0x1001012100011,[.raw 2 0x1f777f5 8 0x12e020004013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4911.length) := [(0x8d85b663331f7c421fa70,0,28),(0x1faf956e989fa8acca28c,0,31),(0x129428c142a3d7f7dec10,0,40),(0xec1fd297e3e433d4316e,0,42),(0xe19c9f910bd4c95dc62bc,3,13),(0x19f739ec3d86dafa48ddf4,3,24),(0x2f5a5e442b0293f040aac8,3,26),(0xb1bef7a1e3192b4bd94c,3,38),(0x3c1bf4928fbc26edfe050,3,41),(0x3b15be68f69631a4bdbbc,13,25),(0x74bce6d01fa5297387330,13,35),(0x1c6f9816e5e4c1210d2a0,14,14),(0x4862ad2e3dc9bd501e532,14,44),(0x5a6fd4c23f4946d1367ac,14,55),(0x2432898044ee2141af596,15,43),(0x3d0ab3804b64559b88664,16,43),(0x852bd93c8be3f47676c8,18,29),(0xa4e9b8e6d3f00acfe7ec4,18,54),(0x2cab60477d7c6ed9a1d44,19,43),(0x4e29c046b8243d8e9408,20,43),(0xbe3aa5740a7bbfeb5a21e,20,56),(0x7a122b664eca51aa2c32,21,56),(0x66327af1c623d9db71108,22,22),(0x2a2f3b3c6772ca33d4004,22,29),(0xaea23590b864c05844410,22,44),(0xbc0f19df321d0338c6dd2,22,45),(0x67bad61f897b8613b4d82,22,49),(0x4ba9db01b54712b9b9fce,22,55),(0x5e0fa9a7df6799333373e,22,56),(0xbcd895ea4c22f1bef5872,23,56),(0x16f7f871a7f1281454cc18,24,35),(0x14bb545181932758d174,24,56),(0x1c674eecb06aafc208060,25,50),(0x5d66ffd3064cdde2ee2a0,26,36),(0x346a1b038b8b691adf72,26,40),(0x8edabb9eac8fe1de84aba,26,55),(0x896737a3f845eee7461b4,26,56),(0x413bb97a033739ce68194,28,43),(0x36f92aae35077c60ef412,29,45),(0x3a03a9224821d3c0bb88a,29,49),(0x26130f825fe27f4f0c4f0,30,56),(0x55b82dd01191070f93ca,31,47),(0xd26e310890b2248ab6,31,50),(0x1f860d5f2970391eecaf6,31,52),(0x160f00892df475df1074,31,53),(0x5f3527fe6113b34c3e88a,31,54),(0x36601f51a8cfcd83d0ddc,33,33),(0x2a909c8f6abd460f3f96,33,40),(0xf194c4f795ddf742277e,33,43),(0x11bb5193c6550b63ca7d8,33,52),(0xf00bff0bff095d6fa6cc,35,40),(0xfa2374e571e18383b6a3a,35,50),(0x13a4f51ebcac3e31b49a48,36,47),(0xcdc88f6918ad5704c174,36,50),(0x12a7160c54f7760910f1,38,56),(0xbf2854a93118ccad28b,39,49),(0x5970ac2b1d274bd8452c,39,56),(0x486b80f53f341fa747ae,40,52),(0x91a36c4d5e7bebf0320a,40,53),(0x1cd3dbc9774d9083e3d37,40,54),(0x9d1b8f0aa994c0034e8a,42,43),(0xcf3cfd9e8569d3a47e88,42,56),(0xa61d9fc5ec89610ec1ebc,43,43),(0x154384ea023b752d846f91,45,49),(0x2815091f4185895e013dcb,45,54),(0x12ef907a8ce86e4263be,46,50),(0x1bbc0becf6ba14c070c85c,46,54),(0x91099916efcac27bfff6c,49,55),(0x40a9d6aa277e1f5096eee,52,52),(0x10e5f730374188e6cbc9e1,52,54),(0x20151c97fd054a1c096878,53,53),(0xef568276372bd7888690,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4911 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4911

namespace W113Vega13.C00.N4913
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4913
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4913.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,28749,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x65e95,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,52417,0x110101011201,[.raw 2 0x35ddd7d 12 0x1390136012c060131020c04]⟩,⟨2,0x1a83c,0x1020110100100,[.raw 2 0x1fd77df 6 0x13302013802]⟩,⟨2,0x226a2,0x1101210000,[.raw 2 0x3f5ddff 16 0x1350201390134012c020c020b02030c]⟩,⟨2,74935,0x120101000110,[.raw 2 0x37ddfd7 8 0x130020132020304]⟩,⟨2,0x1c046,0x1001010100120,[.raw 2 0x1f777df 10 0x131020c040138022404]⟩,⟨2,8328,0x110101011021,[.raw 2 0x35ddd7d 10 0x1380224040131020c04]⟩,⟨2,46168,0x1110010201111,[.raw 2 0x15f7f55 16 0x1390134012c020c020b02030c013502]⟩,⟨2,7650,0x101001211011,[.raw 2 0x377dd75 14 0x1390138012e012c012b0a013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4913.length) := [(1945,0,0),(5003,0,1),(5375,0,2),(5092,0,3),(4611,0,4),(5700,0,5),(6224,0,6),(4673,0,7),(5043,0,8),(5286,0,9),(4497,0,10),(5233,0,11),(6530,0,12),(0x5e42ba,0,36),(2613,1,1),(5206,1,2),(5225,1,3),(5232,1,4),(5201,1,5),(5101,1,6),(5196,1,7),(5092,1,8),(5263,1,9),(5030,1,10),(5362,1,11),(5675,1,12),(1481,2,2),(5337,2,3),(6596,2,4),(5151,2,5),(5593,2,6),(5620,2,7),(5741,2,8),(5152,2,9),(5510,2,10),(4152,2,11),(4141,2,12),(2574,3,3),(5047,3,4),(5245,3,5),(5319,3,6),(5097,3,7),(5140,3,8),(5224,3,9),(5100,3,10),(5211,3,11),(5362,3,12),(53358,3,13),(0x2224f7,3,14),(0xa6ea1,3,15),(97155,3,22),(0x1d9ead,3,24),(0x77bf0,3,26),(0x46948,3,29),(0x18c434,3,33),(0xd7653,3,43),(0x12c421,3,47),(0x1c52b8,3,52),(0x8875c,3,55),(0x325591,3,57),(2087,4,4),(5331,4,5),(5271,4,6),(4716,4,7),(4792,4,8),(5281,4,9),(4744,4,10),(5844,4,11),(6351,4,12),(2487,5,5),(5144,5,6),(5251,5,7),(5426,5,8),(5113,5,9),(5429,5,10),(5071,5,11),(4434,5,12),(1861,6,6),(5793,6,7),(5057,6,8),(5060,6,9),(5819,6,10),(5391,6,11),(4444,6,12),(2406,7,7),(5171,7,8),(5226,7,9),(4836,7,10),(5322,7,11),(5671,7,12),(0x10ac63,7,55),(2514,8,8),(5141,8,9),(5107,8,10),(5317,8,11),(5442,8,12),(2603,9,9),(5264,9,10),(5212,9,11),(5133,9,12),(2441,10,10),(5222,10,11),(5805,10,12),(2432,11,11),(5019,11,12),(0xc1ab2,11,57),(1950,12,12),(0xdbc1f,12,51),(0x37649a,12,52),(0x46d9e2,12,57),(90980,14,51),(0x1e0a7,14,52),(0x264a5,14,55),(0x69fb4,18,24),(64006,18,43),(0x191d2,18,52),(0xaf095,22,43),(0x39b1d,22,52),(20223,24,40),(0x68b0c,24,44),(0x56b27,24,46),(0x103745,24,52),(0x49ed9,25,36),(2923,29,40),(57690,29,43),(0x5be16,31,52),(93610,31,55),(0x558f5,33,36),(13167,33,40),(0x10e9c6,35,36),(0x5dbb6,35,51),(0x2c14e,35,55),(0x251c9e,35,57),(0x1e6b62,36,43),(0x25c16b,36,49),(0x556d9f,36,54),(0x3cfa4,36,56),(0x2a071,36,57),(20154,40,48),(18040,40,49),(22600,40,54),(0x687c9,43,45),(0x40cfc,43,46),(0x96eda,43,53),(0xe99eb,43,55),(0x61c60,43,57),(0x52674,44,54),(0x58e04,45,52),(0x7879e,45,57),(0x562f4,46,51),(0x34a6f,46,53),(0x4e033,46,54),(0x5affa,46,55),(0x198270,46,57),(0xfa391,48,49),(23754,48,51),(0xbd6c7,49,52),(13096,49,53),(0xd006d,51,52),(0x1ed161,51,57),(0x10f8c0,52,55),(22889,52,57),(0x105008,54,55),(0x17b3c8,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(445,![40,-14,15,0,-10,-10,-28,11,5,3,22,29,-14]),(790,![5,-20,-8,0,-6,12,20,5,19,-7,8,-21,-40]),(635,![30,-37,35,0,35,40,-39,-33,36,-36,-38,-34,32]),(502,![40,34,-37,0,28,-4,-35,28,-4,-15,-13,18,-1]),(3573,![28,4,17,0,-4,-26,9,-7,15,-1,8,-1,-40]),(1983,![8,3,40,0,-17,0,-31,2,-13,-1,1,18,11]),(780,![36,6,-33,5,32,-8,-30,23,6,-5,20,-11,-40]),(93067,![0,1,2,0,-3,-2,1,1,0,0,2,2,-4])]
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
theorem conclusion : AffineWireTree.Solves t4913 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4913

namespace W113Vega13.C00.N4917
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4917
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4917.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1e6d3,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x28744,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,89707,0x110101011200,[.raw 2 0x35ddd7f 10 0x136020131020c020006]⟩,⟨2,432,0x110101011201,[.raw 2 0x35ddd7d 10 0x1360200040131020c04]⟩,⟨2,0x193ed,0x110101011021,[.raw 2 0x35ddd7d 10 0x1380224040131020c04]⟩,⟨2,0x1b569,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b02503c2334232e05280e1f041e121d0e1c321932163215029d17]⟩,⟨2,18497,0x1110210001110,[.raw 2 0x15f7f57 12 0x13a02240203060135020004]⟩,⟨2,59438,0x1110210000110,[.raw 2 0x15f7fd7 12 0x13a02240401350203020006]⟩,⟨2,7912,0x1110210000111,[.raw 2 0x15f7fd5 12 0x13a02240200060135020304]⟩,⟨2,0x2a6a0,0x1001010100120,[.raw 2 0x1f777df 10 0x131020c040138022404]⟩,⟨2,0x1ad1c,0x120101000110,[.raw 2 0x37ddfd7 8 0x130020132020304]⟩,⟨2,13429,0x1101211000,[.raw 2 0x3f5dd7f 14 0x135020304013a02240223020008]⟩,⟨2,21297,0x1112010000111,[.raw 2 0x15f7fd5 10 0x13a0200040135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4917.length) := [(8178,0,0),(16473,0,1),(16418,0,2),(16367,0,3),(16353,0,4),(16353,0,5),(16281,0,6),(16431,0,7),(16340,0,8),(16397,0,9),(16350,0,10),(16419,0,11),(0xb8660,0,12),(0x1d30b,0,14),(0x28bb5,0,24),(0x7aaf1,0,31),(0x3b47ca,0,43),(0x44f7f,0,46),(0x50541e,0,51),(8356,1,1),(16576,1,2),(16376,1,3),(16321,1,4),(16163,1,5),(15918,1,6),(16657,1,7),(16114,1,8),(16633,1,9),(16421,1,10),(16888,1,11),(15997,1,12),(8109,2,2),(16380,2,3),(15850,2,4),(16802,2,5),(16688,2,6),(16149,2,7),(16933,2,8),(16359,2,9),(15935,2,10),(15598,2,11),(16058,2,12),(0x19b41e,2,43),(8218,3,3),(16409,3,4),(16374,3,5),(16354,3,6),(16386,3,7),(16390,3,8),(16369,3,9),(16368,3,10),(16369,3,11),(16390,3,12),(0x12757d,3,15),(0x9fd2a,3,16),(0x121f87,3,24),(0xa0d0c,3,29),(68473,3,31),(0x7d07f,3,33),(45504,3,42),(0xaf548,3,50),(0xccc0b,3,51),(0xf73bf,3,58),(0x463a6,3,59),(8569,4,4),(16052,4,5),(16241,4,6),(16848,4,7),(16312,4,8),(16532,4,9),(16432,4,10),(16661,4,11),(16054,4,12),(8305,5,5),(16321,5,6),(16152,5,7),(16034,5,8),(16266,5,9),(16718,5,10),(16557,5,11),(16756,5,12),(8301,6,6),(16355,6,7),(16275,6,8),(16450,6,9),(16915,6,10),(16354,6,11),(16113,6,12),(8258,7,7),(16539,7,8),(16024,7,9),(15952,7,10),(16369,7,11),(16884,7,12),(8053,8,8),(16494,8,9),(16941,8,10),(16836,8,11),(16221,8,12),(8006,9,9),(15928,9,10),(16421,9,11),(17507,9,12),(7894,10,10),(15493,10,11),(16934,10,12),(7968,11,11),(16437,11,12),(7121,12,12),(0x187b57,12,36),(0x1051f9,12,43),(0x73c4b,12,49),(0x398521,12,51),(0x10faae,12,60),(0x7c870,13,36),(75828,14,36),(10679,14,52),(36401,14,60),(10958,18,43),(17508,18,52),(0x262dd,23,36),(89484,23,50),(0x136d2a,24,35),(0x8564b,24,36),(30381,24,40),(0x23425,24,46),(0x6f6b6,24,60),(0x3f331,26,60),(54009,29,31),(11656,29,40),(16907,31,33),(55171,31,36),(18387,31,47),(0x21163,31,52),(72298,31,54),(0x439d8,31,58),(14529,33,40),(0x659c8,35,43),(23063,36,40),(0x3f6f3a,36,54),(23787,40,47),(11880,40,53),(11252,40,54),(74829,40,59),(0xddc6d,43,43),(0x67a29,43,47),(0x10db34,43,49),(0x506ff,43,51),(0xb66a0,43,53),(0x59a73,43,60),(0x318ee,47,49),(0x2a5130,49,51),(0x215c1,49,58),(0xc917e,49,59),(0x5c058,51,51),(22765,51,52),(76420,51,60),(0x24cbd,52,53),(0x26b05,52,59),(0x9310b,52,60),(0x1c4245,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(887,![0,15,-15,0,40,-27,-12,36,2,-10,-10,9,-9]),(496,![0,11,-17,0,11,7,11,-15,14,-22,-28,-19,40]),(997,![0,7,31,0,-2,-16,-15,-3,-20,-13,9,32,40]),(1397,![0,2,2,0,-18,40,-3,-5,-18,-34,2,-19,25]),(11703,![0,3,3,0,-2,-1,-4,0,-2,0,-1,4,2]),(365,![3,35,30,0,-15,-13,-38,5,-20,4,-11,40,24]),(895,![2,6,-40,0,33,5,-7,-4,-7,0,-16,12,22])]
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
theorem conclusion : AffineWireTree.Solves t4917 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4917

namespace W113Vega13.C00.N4918
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4918
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4918.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xb240843,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x56568f5,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xcf495b5,0x110101000210,[.raw 2 0x35ddff7 8 0x13002013c020c04]⟩,⟨2,0x1576bb4,0x110101010201,[.raw 2 0x35dddfd 12 0x13b0200040131020c020306]⟩,⟨2,0x4752b1b,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13502013a0203020006]⟩,⟨2,0x1c9d929,0x110101010200,[.raw 2 0x35dddff 12 0x13b020131020c0203020008]⟩,⟨2,0x5b4b63,0x110101011200,[.raw 2 0x35ddd7f 10 0x136020131020c020006]⟩,⟨2,0x3a3925,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13502013a02240203020008]⟩,⟨2,0x9a5b8b2,0x1001010100120,[.raw 2 0x1f777df 10 0x131020c040138022404]⟩,⟨2,0x2b4ea7a,0x2101111000,[.raw 2 0x3fdd57f 10 0x135020304013a020004]⟩,⟨2,0xd28906,0x110101011021,[.raw 2 0x35ddd7d 10 0x1380224040131020c04]⟩,⟨2,0x4a5ef1b,0x1020110100100,[.raw 2 0x1fd77df 6 0x13302013802]⟩,⟨2,0x16a2146,0x1101210000,[.raw 2 0x3f5ddff 14 0x13502013a02240223020302000a]⟩,⟨2,0x81df8c,0x1101211000,[.raw 2 0x3f5dd7f 14 0x135020304013a02240223020008]⟩,⟨2,0x1696d4a,0x1112010000111,[.raw 2 0x15f7fd5 10 0x13a0200040135020304]⟩,⟨2,0xc8452d,0x1112010001111,[.raw 2 0x15f7f55 10 0x13a0203020006013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4918.length) := [(0x53965,0,0),(0xa740f,0,1),(0xa7297,0,2),(0xa73aa,0,3),(0xa7411,0,4),(0xa753c,0,5),(0xa7351,0,6),(0xa73e5,0,7),(0xa7422,0,8),(0xa736d,0,9),(0xa730c,0,10),(0xa71a5,0,11),(0xa73ed,0,12),(0x5a7aa48f,0,50),(0x45114f0b,0,52),(0x3d25a47,0,54),(0x44048c29,0,58),(0x53a61,1,1),(0xa73a4,1,2),(0xa73a7,1,3),(0xa74ea,1,4),(0xa7361,1,5),(0xa7276,1,6),(0xa746a,1,7),(0xa7315,1,8),(0xa72fc,1,9),(0xa741b,1,10),(0xa73b0,1,11),(0xa73d2,1,12),(0x538b5,2,2),(0xa739f,2,3),(0xa72be,2,4),(0xa7467,2,5),(0xa76a2,2,6),(0xa72da,2,7),(0xa754d,2,8),(0xa74d2,2,9),(0xa72ad,2,10),(0xa721a,2,11),(0xa71ac,2,12),(0x539f2,3,3),(0xa73e5,3,4),(0xa73dd,3,5),(0xa73a8,3,6),(0xa73ba,3,7),(0xa73e7,3,8),(0xa73a3,3,9),(0xa73af,3,10),(0xa73ae,3,11),(0xa73bc,3,12),(0x16621c55,3,26),(0x1eef497,3,27),(0x29351a1d,3,31),(0x2de7fcbf,3,33),(0x872ddd70,3,58),(0x4d5ac03d,3,60),(0x53c05,4,4),(0xa7241,4,5),(0xa7118,4,6),(0xa74f0,4,7),(0xa727f,4,8),(0xa7230,4,9),(0xa7521,4,10),(0xa749e,4,11),(0xa74fa,4,12),(0x5383e,5,5),(0xa7691,5,6),(0xa73c7,5,7),(0xa73ec,5,8),(0xa762d,5,9),(0xa73c0,5,10),(0xa76f5,5,11),(0xa701f,5,12),(0x53954,6,6),(0xa72b6,6,7),(0xa741a,6,8),(0xa72f1,6,9),(0xa7359,6,10),(0xa72aa,6,11),(0xa7708,6,12),(0xb3416a01,6,36),(0x53a78,7,7),(0xa7329,7,8),(0xa738c,7,9),(0xa73b7,7,10),(0xa7312,7,11),(0xa7360,7,12),(0x539ed,8,8),(0xa73b7,8,9),(0xa73f4,8,10),(0xa74bd,8,11),(0xa7451,8,12),(0x539a8,9,9),(0xa7341,9,10),(0xa7266,9,11),(0xa759e,9,12),(0x539f2,10,10),(0xa730d,10,11),(0xa7401,10,12),(0x53808,11,11),(0xa75d8,11,12),(0x194c3b8ee,12,12),(0xbb7b3d84,12,43),(0x192f8662,12,57),(0x26c2a705,12,58),(0x8118a91,13,57),(0x141b1e83,14,52),(0x10a631e2,17,36),(0x2bde4056,18,36),(0x1ae77783,18,43),(0x53c346a,18,51),(0x223f785e,22,43),(0x10f94ac8,22,51),(0xcc70912,22,60),(0x640906a,23,36),(0x2f5a9e4a,24,35),(0x1e0a2ba,24,40),(0xb7b5ff3,24,45),(0x15c43e52,24,52),(0x63ec965,24,55),(0x55f9228,25,58),(0xae0b0a,29,40),(0x60d91b6,29,54),(0xdf0a53e,31,36),(0x98f2f46,31,50),(0xa5829f8,31,52),(0x4cddde,33,40),(0x521da6a1,35,58),(0x3b1fe7,36,40),(0x5e171eb6,36,43),(0x20e29c1c,36,46),(0xf33d329,36,51),(0xd8de6c15,36,59),(0xacf7106f,36,60),(0x16ededb,40,47),(0x1e00d6,40,58),(0x8c75527,43,43),(0x2f6d04a,43,46),(0x1481c245,43,47),(0xda66ce2,43,48),(0xd28cf15,43,49),(0x488ff7d2,43,52),(0x1ae2d08c,43,55),(0x1e5da73f,44,54),(0x184cc5a9,44,59),(0x2824506,44,60),(0x30ca3316,45,59),(0x1ffedded,46,47),(0x19556d73,46,48),(0x300b4ff,46,51),(0x1e69a226,46,55),(0x359aac1,46,58),(0x20e8a267,48,51),(0xf03433c,49,51),(0x25250c4,49,52),(0x1ce113e,51,51),(0x2139b1e,51,52),(0x22809cd0,55,59),(0x629e4240,55,60),(0x3d1a35b,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x134c56,![1,14,-16,0,40,-14,-22,13,-11,-12,10,2,3]),(0x3479014,![2,0,4,0,-1,-1,-2,0,-2,-1,1,3,2]),(0xebba8,![20,-2,40,0,-12,-11,-18,5,-17,-5,12,31,16]),(0x31c2fc,![11,4,-7,0,3,-40,28,1,0,20,3,29,-39]),(0x5f2ed,![20,19,3,0,-19,13,-20,40,-18,10,-19,-20,-32])]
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
theorem conclusion : AffineWireTree.Solves t4918 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4918

namespace W113Vega13.C00.N4919
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4919
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4919.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xd3262e2eb738b20d694,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3b689200735eba502620,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x51de9c248c1dbf94a12,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201380133012e020008]⟩,⟨2,0x40a5d1cc804b1ca0e024,0x110101000120,[.raw 2 0x35ddfdf 8 0x13002013b020404]⟩,⟨2,0x4a682c1d5df4b2ae692,0x110101011201,[.raw 2 0x35ddd7d 10 0x1360200040131020c04]⟩,⟨2,0x4d95d1db0ab6396b438,0x1001010111021,[.raw 2 0x1f7757d 8 0x13b020404013002]⟩,⟨2,0x35f7a10201f6bd02282e,0x1001010100120,[.raw 2 0x1f777df 10 0x131020c040138022404]⟩,⟨2,0x86659cb1a8d2b4fb3e,0x1112010001111,[.raw 2 0x15f7f55 10 0x13a0203020006013502]⟩,⟨2,0x8356c98065a5c710108,0x110101011021,[.raw 2 0x35ddd7d 10 0x1380224040131020c04]⟩,⟨2,0x4b316088af1d85e543e,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13502013a0203020006]⟩,⟨2,0x1efd26f46fa44e0522e,0x2101111000,[.raw 2 0x3fdd57f 10 0x135020304013a020004]⟩,⟨2,0x454e6f2950582a38ef6,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13502013a02240203020008]⟩,⟨2,0x3cf5c6b966af9394076,0x1110010201110,[.raw 2 0x15f7f57 14 0x134020c020b0203080135020004]⟩,⟨2,0x1a5ff807c3dfb6b70a2,0x1110010201111,[.raw 2 0x15f7f55 14 0x134020c020b020302000a013502]⟩,⟨2,0xdbe9ffaa880f6b24dd8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x75d9ee184d3dd75460,0x101001211011,[.raw 2 0x377dd75 23 0x53b0f38053105300a2b0a23021f041904121413013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4919.length) := [(0x5d8667ec9ff0c472ee20,0,14),(0xee927c424251a5a6a48,0,40),(0x1dd682ad469a9df5c48,0,42),(0x43299eca8fd95e414680,12,24),(0x8ed51e2e600a71525508,12,33),(0x27ed241a70ad8c674780,13,13),(0x13d2fd273f4a3fc870dc,13,24),(0x85eeb9dc17400e3d14e8,13,54),(0x54ee9ed35845cd97e4e4,13,59),(0xb37781591c232317b04,14,29),(0x55732898058abec4e38,14,31),(0x5003f24ac9e61f962778,14,36),(0x13d3739d2969afc30944,14,51),(0x313da126106fad4023c,14,55),(0x2bc50ad0b08aee168ac8,14,58),(0x676738d9ecbae44caa00,14,59),(0x4e0038eaf931628b1416,16,54),(0x164c8188e8e49dd0cadc,17,55),(0x30717849acd94a16f4ac,18,48),(0xa3d46da8b143a70b6aa,18,55),(0x4f5d0112ada18d68bc2,18,58),(0x2697043ae1e0a39b7a32,20,54),(0x6ec39191b88c0327fa54,21,43),(0x31c59f12e9116f51d28c,21,51),(0x1e71e119fcd041513b70,21,59),(0x2e5f746f3b98679890f2,22,43),(0x1827611c9dd21a6a279a,22,51),(0xf7c2869d0fadc6ece8e,22,52),(0xfcdd70a3eca1794aac8,23,54),(0x529f9b6d1479591f7958,24,35),(0x3df91a8a47482483a858,24,36),(0xa809f3f28c96146cbb4,24,40),(0xdbc554c83bd96e01cdf8,24,48),(0x4cc2a19e03ed20325c84,24,52),(0xe8a262d540337557d44,25,47),(0x1d745ea2527e651e8f5c,25,50),(0x107c271b627d0373f97c,25,55),(0x24619303bf5f8c4f3d6a,25,59),(0x272d718a51ba3fc46a4,26,40),(0x459aa54427d5e19bc1c2,26,43),(0x21c76fc0c2c6410fc952,26,47),(0xba928bab3c93498a42fe,26,59),(0x1ce2b8fa90fde489b5a4,27,48),(0x26d0678e894c376e95c8,29,31),(0xc141df06c25cb0598a,29,40),(0x2e1b9c7ed0b36c6f55ea,29,57),(0xd60dc047550595aac8c,31,31),(0x14b8aee1dba9faab288,31,48),(0x9e41043819cd3d18070,31,51),(0x30a59ec39cc0dd5c7772,31,54),(0xd60b7065a1557dd3d3e,31,58),(0x4ee49655241a393eef4,32,47),(0x8e07a950631bf662f48,32,51),(0xc84c5b45e1e7ead956,33,40),(0x12f41cd93c29f24ce0a,33,51),(0x227878d7afdc64ebb244,33,54),(0x1941de298ed79532e9d0,35,43),(0x14de02d108f87853243e,35,50),(0xa578b8fc25a01ad74fca,35,52),(0x180956263abcf1a0ba5a,38,59),(0xa18f17937dec215f7,40,49),(0x5219f1c0d8654314051,40,53),(0xe6c94c526bd54d00ad8,40,54),(0x6398c716f2ad60824fb,41,54),(0x9725c1ee6bcd6a2bd93,42,51),(0x166dd7b474a13ea03c555,43,43),(0x14784b483df2d5ad6a26,43,47),(0xa8a540d37ace339fa9a,43,50),(0xacc93fc0b01abac2b234,43,51),(0x35dd991bf785c5bf9d92,48,48),(0x3aa84aaafd6ddae8f96d,48,51),(0x29da675fda43b28b0ce,51,51),(0x3269835633a0d0fea460,52,59),(0x65386d39be8461d7eda6,53,53),(0x335bda6218c41c8c95f,53,55),(0x4e708871f76a9134b,56,59)]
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
theorem conclusion : AffineWireTree.Solves t4919 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4919

namespace W113Vega13.C00.N4920
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4920
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4920.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4b2a9,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x20729,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,3675,0x110101211001,[.raw 2 0x35ddd7d 30 0x7d3a4b30012a0e2801fa2301c82264210a200a1d0a1002f7150131020c04]⟩,⟨2,96479,0x1101210000,[.raw 2 0x3f5ddff 14 0x135020134020c020b020302000a]⟩,⟨2,0x289cc,0x110101011021,[.raw 2 0x35ddd7d 10 0x1380224040131020c04]⟩,⟨2,4126,0x1020110100100,[.raw 2 0x1fd77df 6 0x13302013802]⟩,⟨2,0x1d854,0x120101000110,[.raw 2 0x37ddfd7 8 0x130020132020304]⟩,⟨2,0x2243b,0x1001010100120,[.raw 2 0x1f777df 10 0x131020c040138022404]⟩,⟨2,16518,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,10805,0x121001011011,[.raw 2 0x377dd75 6 0x13802013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4920.length) := [(0x2ded1c,0,0),(23990,0,1),(23940,0,2),(24005,0,3),(24086,0,4),(24057,0,5),(23994,0,6),(24025,0,7),(23932,0,8),(24022,0,9),(23961,0,10),(24004,0,11),(24030,0,12),(0x86763,0,13),(0x20296,0,26),(0x88ae2,0,31),(0xf4c73,0,36),(0x208ba0,0,43),(0x1b929f,0,52),(11997,1,1),(23947,1,2),(24008,1,3),(24060,1,4),(24008,1,5),(23940,1,6),(24109,1,7),(24013,1,8),(24000,1,9),(23981,1,10),(23984,1,11),(24010,1,12),(12048,2,2),(23992,2,3),(23907,2,4),(24147,2,5),(24053,2,6),(23884,2,7),(23929,2,8),(24112,2,9),(23910,2,10),(23891,2,11),(24113,2,12),(0x69cf66,3,3),(24029,3,4),(23968,3,5),(24016,3,6),(23963,3,7),(24033,3,8),(23987,3,9),(24031,3,10),(24036,3,11),(23980,3,12),(0xfe89e,3,13),(0x193bb1,3,24),(0x2dfd0,3,29),(0x1f3be1,3,33),(0x1aaa85,3,36),(0x2e717b,3,43),(0x86ca2,3,47),(0x2bbf4d,3,50),(0x14dd38,3,52),(0x18811e,3,54),(12086,4,4),(23806,4,5),(23944,4,6),(24161,4,7),(24120,4,8),(23831,4,9),(24079,4,10),(24130,4,11),(23876,4,12),(0x17f617,4,58),(11923,5,5),(24164,5,6),(23881,5,7),(24111,5,8),(23958,5,9),(24187,5,10),(24084,5,11),(23920,5,12),(12020,6,6),(23883,6,7),(23944,6,8),(24089,6,9),(23951,6,10),(23968,6,11),(24108,6,12),(12106,7,7),(24007,7,8),(23918,7,9),(24040,7,10),(24047,7,11),(23903,7,12),(11948,8,8),(24087,8,9),(23872,8,10),(23950,8,11),(24093,8,12),(11993,9,9),(24095,9,10),(24035,9,11),(23966,9,12),(11920,10,10),(23923,10,11),(24115,10,12),(11997,11,11),(24054,11,12),(0x346a0,11,24),(0x11ef55,12,12),(0x597f6,12,22),(0x13802a,12,24),(0x2b6b00,12,43),(0xf01ca,12,47),(0x2d5684,12,51),(0x123412,12,55),(0x10a66a,13,36),(0x539d4,13,55),(94162,15,58),(0x4156f,18,36),(54617,18,43),(55299,18,52),(0x1c29c,19,58),(0x804b8,22,43),(0x5f4c9,22,51),(0x80096,24,35),(0x461c0,24,36),(15397,24,40),(0xe9254,24,44),(0x44c5e,24,45),(0x35b5c,24,51),(0x2ed63,24,55),(0x5f6c2,24,57),(0x9182f,24,58),(0x2980f,25,58),(0x86fc5,26,55),(0x30b4f,29,36),(20817,29,40),(0x4650c,29,57),(1760,31,31),(2098,33,40),(0x220a5,33,57),(0x4e3081,36,54),(0x238bd,36,55),(0x9952c,36,58),(13530,40,54),(0x88408,43,43),(0xd38f7,43,45),(0x166560,43,49),(0x1ddf29,43,51),(0x166b23,43,55),(0x168615,43,58),(0x143c26,44,54),(0x629cd,45,52),(0xa220d,47,58),(0x2105e,48,51),(0x234a9,48,58),(0x13da08,49,51),(0x5d103,49,52),(0x5d751,49,58),(30228,50,55),(0x95559,51,51),(0xe4b54,51,58),(0x5fbf0,52,55),(0xa69d3,53,58),(0x1a5e67,54,55),(0x1dc3c,54,57),(0x6d79e,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(794,![5,13,-30,0,39,-19,-24,40,2,-18,0,10,-14]),(751,![15,-4,12,0,-15,-36,19,-8,35,-21,40,22,-24])]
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
theorem conclusion : AffineWireTree.Solves t4920 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4920

namespace W113Vega13.C00.N4924
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4924
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4924.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1464ddd3,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x6227e19,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13a0138013506012c02]⟩,⟨2,0x2209e95,0x1001010200110,[.raw 2 0x1f77fd7 29 0x131020c04053a05370a34052d052b01280a2414230421041d04121917]⟩,⟨2,0x7152107,0x1110210001111,[.raw 2 0x15f7f55 10 0x1380224020006013502]⟩,⟨2,0x8aa5799,0x1001010100210,[.raw 2 0x1f777f7 10 0x131020c040136020004]⟩,⟨2,0x7ff5a0,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x135020c040137020b04]⟩,⟨2,0x98db58,0x1010010201110,[.raw 2 0x1df7f57 27 0x134020c0203060a3505330a2c0f2b021d02190412020e14001413]⟩,⟨2,0x4ee42e,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x7679e13,0x101101210001,[.raw 2 0x375ddfd 27 0xa3505330a2c0f2b021d02190412020e140014130134020c020306]⟩,⟨2,0x66403a6,0x1110012001111,[.raw 2 0x15f7f55 10 0x137020c020b06013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4924.length) := [(0x82b3d,0,0),(0x105e64,0,1),(0x105850,0,2),(0x1058a5,0,3),(0x1056bb,0,4),(0x1057a2,0,5),(0x10585a,0,6),(0x1060db,0,7),(0x105973,0,8),(0x105bfd,0,9),(0x105e4c,0,10),(0x105a38,0,11),(0x10577c,0,12),(0x828bd,1,1),(0x10533c,1,2),(0x1058b7,1,3),(0x1064e9,1,4),(0x10604e,1,5),(0x105bec,1,6),(0x10531b,1,7),(0x105b85,1,8),(0x105611,1,9),(0x1058aa,1,10),(0x105c52,1,11),(0x1058e6,1,12),(0x82a8f,2,2),(0x10594d,2,3),(0x105bf1,2,4),(0x105bea,2,5),(0x106044,2,6),(0x1057b7,2,7),(0x105efa,2,8),(0x105bae,2,9),(0x10592a,2,10),(0x105720,2,11),(0x105746,2,12),(0x82c9e,3,3),(0x1059ef,3,4),(0x105a1f,3,5),(0x105b1b,3,6),(0x105a1b,3,7),(0x105b9b,3,8),(0x105a76,3,9),(0x105be7,3,10),(0x1059c9,3,11),(0x105610,3,12),(0x5b31a1fb,3,13),(0x72dbcc7f,3,24),(0x27f29baf,3,43),(0x8cc5566c,3,51),(0x107d7a17d,3,54),(0xf60282a4,3,58),(0x82923,4,4),(0x1053f9,4,5),(0x105749,4,6),(0x1064a0,4,7),(0x105552,4,8),(0x105d68,4,9),(0x105d0b,4,10),(0x105a3f,4,11),(0x106057,4,12),(0x82a8b,5,5),(0x105b30,5,6),(0x106001,5,7),(0x1057e1,5,8),(0x105d31,5,9),(0x105af6,5,10),(0x10589c,5,11),(0x105f9a,5,12),(0x82b7f,6,6),(0x105839,6,7),(0x1059a9,6,8),(0x105a25,6,9),(0x1059ee,6,10),(0x105884,6,11),(0x105786,6,12),(0x828be,7,7),(0x105aea,7,8),(0x105468,7,9),(0x10588d,7,10),(0x105e55,7,11),(0x1056f9,7,12),(0x82d13,8,8),(0x105b6a,8,9),(0x105ae6,8,10),(0x1059a6,8,11),(0x105743,8,12),(0x82be2,9,9),(0x105880,9,10),(0x105a7c,9,11),(0x10581b,9,12),(0x82ad8,10,10),(0x105b9c,10,11),(0x105e4c,10,12),(0x82e13,11,11),(0x1059ce,11,12),(0x82c1c,12,12),(0x55525934,12,24),(0x1be558a13,12,43),(0x63916e,12,54),(0x66e7e0ec,12,55),(0x904a7aa,12,56),(0x1682a5e7f,12,58),(0x4509e197,13,36),(0x56b8f5,13,40),(0x2d7b836a,14,36),(0x2bc0022,20,52),(0x26355b5,22,56),(0x3b70b992,24,34),(0x5d1dcb,24,40),(0xf0161b1,24,45),(0x11ebbf10,24,52),(0x27987f0,24,57),(0x6bfa0ef,25,36),(0x19a9930d,29,36),(0x625254,29,40),(0x1712eb74,29,43),(0xf940c06,29,52),(0xc31d93a,29,56),(0x1710ee43,33,36),(0x30def1b4,34,43),(0x81a67c70,34,54),(0x4907827a,34,58),(0xb2f7f5d,35,36),(0x87d4235,36,43),(0x43cf2d04,36,49),(0xb0550a6,36,50),(0x6cdbaa67,36,52),(0x7e81c8bf,36,54),(0x8f60b800,36,55),(0xa36a0451,36,58),(0x22639d2,40,43),(0x103f1f8,40,54),(0x22063b2,40,55),(0x3ccd438,40,58),(0x6a232c7f,43,45),(0x652ea8d2,43,57),(0x9562a3e,44,54),(0x2fc8e20f,44,55),(0x18652b85,45,54),(0x27cc8c2,45,56),(0x1f664bc0,45,58),(0x38034510,46,47),(0x3147fa3,46,54),(0x3807fb54,46,56),(0x44c2516f,46,58),(0x2321f88b,47,52),(0x7baa325,48,55),(0x4a8b13,48,56),(0x518b375,49,52),(0x378eca1,51,52),(0x6e85513,52,53),(0x5b04b077,52,56),(0x2826628a,52,57),(0x64cd7216,52,58),(0x58cf2b28,55,56),(0x131acbe9,55,57),(0x23eb5b8,57,57),(0x99f08bf,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(84064,![19,-17,-40,0,13,-15,36,11,2,12,-6,1,35]),(0xf1dda,![8,-32,40,4,-6,12,11,-36,-9,-9,-5,-1,-18]),(0x93259,![22,31,37,0,-22,-40,9,-1,-16,-16,7,17,38]),(0x33ea9,![24,20,-37,-7,40,3,-26,14,-23,-14,12,29,26]),(0xb1b77,![12,9,-30,-17,-12,-7,21,40,2,-1,13,-35,-13]),(0xc3874,![25,-3,1,17,-7,-15,-14,13,17,-6,2,27,-40]),(0xd6c53,![8,40,31,18,-37,-26,-17,28,-17,11,-9,2,33]),(0x6ad74,![28,-5,-8,-1,40,16,-25,-25,-15,-17,15,22,-14]),(0x365bfe,![10,12,-3,12,1,-9,-10,13,-28,13,13,6,40]),(0x155d1a,![40,18,-20,-7,14,-18,-15,11,0,1,11,15,-24]),(0x11acd21,![4,-3,0,2,4,2,0,-4,1,-2,-4,1,2]),(0x3044c,![39,-30,-3,15,39,22,-2,-39,14,-23,-40,13,19]),(0x421a79,![19,10,10,7,-9,-13,-2,12,-12,0,-1,-1,40])]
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
theorem conclusion : AffineWireTree.Solves t4924 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4924

namespace W113Vega13.C00.N4926
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4926
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4926.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x48e191cb9b0aa163265ae,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc37fd66166b99d26e5c54,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x2710f2c971f847cfa637a,0x110101011200,[.raw 2 0x35ddd7f 10 0x136020131020c020006]⟩,⟨2,0x25fbd7da884bb022fad0a,0x110101011201,[.raw 2 0x35ddd7d 10 0x1360200040131020c04]⟩,⟨2,0x236e0772c6fa1132713d2,0x1001010200110,[.raw 2 0x1f77fd7 31 0x131020c040a37052f052d0a2b01281e2428230221061d021c02120a002319]⟩,⟨2,0x7c438b156c17f5bacac72,0x1000120101100,[.raw 2 0x1fdf75f 19 0x13b0205371931052b01280821021d0c0d1e0f]⟩,⟨2,0x4737660fd5be10ed86f0a,0x120101000110,[.raw 2 0x37ddfd7 8 0x130020132020304]⟩,⟨2,0x9cb577254a27163fd3e90,0x100200111100,[.raw 2 0x37ff55f 25 0x12b02193b053a0a370532052e0e1d02170216020e1e0c1415]⟩,⟨2,0x66fa8722bfe19e7727609,0x1010010201110,[.raw 2 0x1df7f57 27 0x134020c0203060a3505330a2c0f2b021d02190412020e14001413]⟩,⟨2,0x27020cfc18bceeb2f881b,0x1010010201111,[.raw 2 0x1df7f55 27 0x1370222020c060a3a14350533052c142b02130412020e020d1e13]⟩,⟨2,0x55db6960ca790a461e49a,0x110101211001,[.raw 2 0x35ddd7d 31 0xa37052f052d0a2b01281e2428230221061d021c02120a0023190131020c04]⟩,⟨2,0x428292b81803f895ccc9,0x1110010201110,[.raw 2 0x15f7f57 12 0x13802240223060135020004]⟩,⟨2,0x227ac40a0f9a2c720fcb7,0x1110010201111,[.raw 2 0x15f7f55 12 0x1370222020c020b08013502]⟩,⟨2,0x1674285fb77cd566ad2a4,0x1112010001111,[.raw 2 0x15f7f55 8 0x138020004013502]⟩,⟨2,0x758ff503c6c12ffafbce8,0x1102110000,[.raw 2 0x3f5f5ff 10 0x135020137020c020b06]⟩,⟨2,0x329e3cffdab583633177c,0x1001010100210,[.raw 2 0x1f777f7 10 0x131020c040136020004]⟩,⟨2,0x1bf14f72fa994c9e1fa8,0x1001010100211,[.raw 2 0x1f777f5 10 0x131020c020006013602]⟩,⟨2,0x11d84e94285a2204d1164,0x2101110000,[.raw 2 0x3fdd5ff 8 0x135020138020004]⟩,⟨2,0x2447cff9faf533753bf88,0x11211000011,[.raw 2 0x3d75ff5 31 0x503b0f3a233705350f3205310a2e0a2c2c1d06170616040e4119012b020c04]⟩,⟨2,0x173c4fbd076666b512edc,0x1011211000011,[.raw 2 0x1d75ff5 25 0x193b053a0a370532052e0e1d02170216020e1e0c1415012b02]⟩,⟨2,0x1cafa125423039629ecf8,0x1201110000,[.raw 2 0x3f7d5ff 10 0x1350201380224020006]⟩,⟨2,0x7113675de991780a6d624,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13b0205340a31322304210420081d061c04160613080d2d15]⟩,⟨2,0x2cc844a20d9c1d831a374,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013b02]⟩,⟨2,0x3c98502e40aaafb57aa6a,0x1101211000,[.raw 2 0x3f5dd7f 14 0x1350203040134020c020b020008]⟩,⟨2,0xa4dd7f4578c9c3ce18a6,0x111021010011,[.raw 2 0x357ddf5 19 0x5371931052b01280821021d0c0d1e0f013b02]⟩,⟨2,0xac8bab2072d9f1119e7e,0x1000120101101,[.raw 2 0x1fdf75d 21 0x139020a3a05350534052b02210218060d0a030f11]⟩,⟨2,0x61325167e2ddb510c062,0x101101211000,[.raw 2 0x375dd7f 27 0x3c3a3c353c2b012801270a210a1a1812460378130134020c020006]⟩,⟨2,0x7da41e358e91d67487e,0x1021010111001,[.raw 2 0x1f7757d 8 0x132020304013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4926.length) := [(0x27087c8cb3d02b3888852c,3,13),(0x52c64d5866ae368247824,3,38),(0x1a2fb0fefc140802edc74,12,25),(0xcc52bc9324df9fd510e98,13,13),(0x4e5859d1c6c2c534e6cf4,13,18),(0x1561d5c4a81c0554208616,13,55),(0x7fb21c8d8a86b7420d554,14,18),(0x120395514d7cbad3654ea2,14,44),(0x52f4ecf3ce80c2cfb9d3e,14,45),(0xd113d8b705be12194b028,15,43),(0x9e3d35338940656ec4220,15,55),(0x114c29a408f8fcf13a2cf6,16,47),(0x2285b4286fa79bb202bb8,16,50),(0x7eeb746f70e703243a9f0,18,18),(0x1c6ac6c4e6ff48d90bfd4,18,24),(0x39ce2316368219d2326a0,18,29),(0x5a5e20290df87335d4fb6,18,47),(0x194194dbdba2f576586fa0,18,50),(0xfeef5f548b8c92639819c,18,54),(0x78d4392094309c803bbe,20,55),(0x358776bc246f706f00404,22,22),(0x7eee5d1f8d7e9551f4f60,22,29),(0x82c582f9bf0665a19bfc,22,31),(0x23281eeec8e70889368e8c,22,52),(0xd5978d85ed1a21b7b7ac8,22,55),(0x1d861084c94002f7aa23a,22,57),(0x4a1152157ce2e1b456b4b4,24,35),(0x1b9573cb2744bdf4916a,24,45),(0x1cbf3182ffb191cd402220,24,46),(0x12f07c80e91f32244a408e,24,59),(0x274cd9cd8c5c929b63420,25,47),(0x4ba6ff03cafdb0ae115f0,26,26),(0xd4dd894dc8cf778eb3c40,26,56),(0xa349229b292fd0135b9aa,27,43),(0x61286fdb2d46fd0b5712e,27,55),(0xa68d7bf76107d0b3767e4,28,29),(0x92f7a766f0d9d89fdee40,29,32),(0x1226237a1b15720f0520bc,29,35),(0x18bbb71a95dfde4aefbf52,29,49),(0x4aa267b50ad46f6839362,29,55),(0x300c992a1adb84c460aa6,30,47),(0x1287573c28de9ed904bc1a,31,47),(0x3859058b0be0c9da41c98,33,33),(0x11e9e6a0b9c25487ba3daa,33,43),(0x1d6e06f0ad43904b91c22a,33,55),(0x50acc7566fdb2f604e02,35,40),(0x9e05f9e78b18c31ddfca,38,43),(0x128c2e6862320f28dd23f,38,55),(0x1ef8994188707b678b551,38,59),(0xed31f1ae21ce00d6af9c,39,54),(0x76af50b59c31cf27c671,39,55),(0x60bcfbb188005d3fbf40a,40,43),(0xb54d41becde30058a07,40,47),(0x2cf3c12ed868b39ff4b83,40,50),(0x609a494328f68633c7ec2,40,55),(0x9c17eb2fd98ac0d464ab,41,43),(0x1e48c9e8e40c8f5d955c6,41,55),(0x31aa078667ed0774ad9,42,49),(0x10d5c07226cea86341357,42,55),(0x661373e82969ce0a1e14,42,57),(0x531ab66a3051691fa5521,47,57),(0x3bd99747338bab627979b0,53,53),(0x1b45e6ad043c35fd4d652b,56,56),(0x34b6c841512434c7c02ae,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t4926 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4926

namespace W113Vega13.C00.N4927
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4927
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4927.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x121a7ea173442ddf56c450,0x110101011200,[.raw 2 0x35ddd7f 10 0x136020131020c020006]⟩,⟨2,0x483bdcf6d9919b2921b4df0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x9478655bb94e32af31ef60,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b02193b3237323419333230322e012a0428141d1e1928161412640c01af1b]⟩,⟨2,0x165d7ae03bf5753f159b100,0x1001210101100,[.raw 2 0x1f7775f 12 0x1390138013506013b022404]⟩,⟨2,0x1e7207f6b73903bf2de8fc0,0x1002110101100,[.raw 2 0x1fd775f 10 0x1390138013506013b02]⟩,⟨2,0x1a4aeae4645b1ffa8b26fe0,0x1020110101100,[.raw 2 0x1fd775f 8 0x133020304013b02]⟩,⟨2,0x1c901c059f61ef72f8f6440,0x1001010101120,[.raw 2 0x1f7775f 12 0x131020c020306013b022404]⟩,⟨2,0x329aa76fc15f3f3069c370,0x200110101100,[.raw 2 0x3fd775f 12 0x13a0139012b06013b020c04]⟩,⟨2,0x6317a5c4386be5cb79a090,0x110101011021,[.raw 2 0x35ddd7d 12 0x13b02240203060131020c04]⟩,⟨2,0xef8263f1a29f89dad63c20,0x110101211001,[.raw 2 0x35ddd7d 31 0xf3b0a37052f052d0a2b01283c2428230221081c02120a0032190131020c04]⟩,⟨2,0xf5f0a53933bd724350ff50,0x120101000110,[.raw 2 0x37ddfd7 8 0x130020132020304]⟩,⟨2,0x12be90b96dd800b6e089dc0,0x1110010201111,[.raw 2 0x15f7f55 12 0x1370222020c020b08013502]⟩,⟨2,0xf1729a6892fd1d1545e8b0,0x1020110100100,[.raw 2 0x1fd77df 8 0x13302013b020304]⟩,⟨2,0x1179d20c10f53aee9862230,0x1201110000,[.raw 2 0x3f7d5ff 10 0x1350201380224020006]⟩,⟨2,0x94778e8c62abf46d57a530,0x1101210000,[.raw 2 0x3f5ddff 12 0x1350201370222020c020b08]⟩,⟨2,0xdb0bd4a3924cdb46bbc7a0,0x1102110000,[.raw 2 0x3f5f5ff 10 0x135020137020c020b06]⟩,⟨2,0x7d2e19abe0b2a05032c130,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x135020c040137020b04]⟩,⟨2,0x17b4460aa485412572b06c0,0x121001010011,[.raw 2 0x377ddf5 8 0x13b020133020304]⟩,⟨2,0xdd1fc10f2d8bfb1aa88a0,0x10010201110,[.raw 2 0x3df7f57 19 0x1340203040533052b021d02190412020e0a0d]⟩,⟨2,0xbe114678bb8e05f76bb030,0x1010010201110,[.raw 2 0x1df7f57 27 0x134020c0203060a3505330a2c0f2b021d02190412020e14001413]⟩,⟨2,0x4a7b94711da1a5e8d02d90,0x1001010100210,[.raw 2 0x1f777f7 10 0x131020c040136020004]⟩,⟨2,0x19e1ed33cd93c1f6f39ef0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x5d929c6dd381a5ead98500,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xd165a7c9d1de70c8b40550,0x110101010021,[.raw 2 0x35dddfd 12 0x13b0224040131020c020306]⟩,⟨2,0xa34225f24ed9ba8f4d9a10,0x1011011200011,[.raw 2 0x1d75ff5 32 0x193b3237323419333230322e012a0428141d1e1928161412640c01af1b012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4927.length) := [(0x7306ba37714a3ef8539afe0,3,26),(0x30ffc6c19e8d53036c48a60,3,38),(0x9965faf0275afe0a80aaa0,12,39),(0x33898f9e1955ec2858be500,13,13),(0x34f4c2c47d426aa8127ee0,13,18),(0x571c7a14f0a870dfd07440,13,26),(0x5f0e7bfeb666e73e8df560,13,55),(0x1059352628b069a87d27330,13,59),(0x4eb3182cee96ebd7be7ae0,14,18),(0x1e4b0e5fce7a02dbf3b6340,14,46),(0x3e0ef5f2516ccaeea9f68f0,14,58),(0x36542f08b51600a79dedd00,15,43),(0x7f98d1af48b26042d81298e,15,57),(0x3541334642afb88b46df7c0,16,43),(0x3e8617f876d8fca30b21190,16,47),(0x31833f094963c6b1e7f4970,16,55),(0x38fdd0bf6d25a58c1cd942,16,57),(0x1262894022b1e34ce3f1e20,17,46),(0x8016c099f5ff303caa36472,17,57),(0x20e92cde075b7672503fe80,18,24),(0x6d7f87ec5e4aeab33b6aa0,18,25),(0x31e19588e48b7b8573ea68,18,57),(0x2023e02d9e8eacc25369550,20,52),(0x1a60637807c1b63b55231c0,21,57),(0x475954a14c7ffc4d9589020,22,46),(0x55ae8878a0ddd7fe5ba9320,22,52),(0x5dce0f7a955526963f6c844,22,57),(0x23a83b3beb31c9e49dd3490,22,58),(0x139b580460efc59cf0ecb0e0,24,35),(0x86a83d0c1f3cc90cfbdf480,24,46),(0x483ac9b6c55a47e438f6400,24,58),(0xc52e3cbb24caddcddfcec0,26,43),(0x33742747d2984abd953d9a4,26,57),(0x5eb6b64e62dffeb58d9b570,28,43),(0x1db7fb9e1c4573188ce30b0,28,52),(0x81f87b0fc245323a2086e0,29,29),(0x4ad15d1c60cc7c43a7fcd0,29,40),(0x14d9b4d067eb4c4e57b5c30,29,50),(0x9bf5da21124d0b4a3d93b0,29,54),(0x1e80980ce440ed7d75e5490,29,55),(0x27bd524e897870a8706a5c0,29,59),(0x228a1da60a3440001e32200,30,43),(0x1fe98949b9b28580031fd00,31,47),(0x5788c6537168bbd34791000,31,55),(0x1474928844a62773096dc90,32,48),(0x22063123424666aa2ae6a60,33,55),(0x211c774512dd1df137bd378,33,57),(0xc0f61b3db8137c2ad5c00,40,47),(0x5414d51c5568e2925f4f78,40,50),(0xbdb60b87b2db3fee0f320,40,53),(0x486ea68e3f2c3a4436f3f0,40,54),(0xc11570966d48f387a7f200,40,55),(0x1182ee273cb24f7ac8348e8,41,43),(0x86d0093cbfd91d65099c10,41,55),(0x48e0c35a4b7ce6c96ce30,42,55),(0x816e057196dfe4a53f5b1c,42,57),(0x6c454330e8102fe33751708,43,43),(0x88508ab4844fd7a67aff20,45,47),(0x19cb0e29d1c3855079bada0,45,51),(0x4c479bcec816407c824a198,46,47),(0xcdb6eebaa0aeedf9561ac37,47,57),(0xa3f524685c03010f60243b0,48,48),(0x127f3f95c3f1de553d80d08,49,52),(0x73c00fddb60360f0214a950,51,53),(0x1405cfa58f7985243396c0e8,53,53),(0x14059f886ce430d34dfc678,56,56),(0x79b876744a1024b0a43561,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4927 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4927

namespace W113Vega13.C00.N4928
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4928.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,22568,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1dfe3,0x1020110101100,[.raw 2 0x1fd775f 10 0x1330203040139020004]⟩,⟨2,0x2a447,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,24086,0x1110010201111,[.raw 2 0x15f7f55 12 0x1370222020c020b08013502]⟩,⟨2,99674,0x1001010100120,[.raw 2 0x1f777df 14 0x131020c04013902240203020008]⟩,⟨2,76109,0x1001010101120,[.raw 2 0x1f7775f 14 0x131020c02030601390224020006]⟩,⟨2,0x19dd3,0x110101011021,[.raw 2 0x35ddd7d 14 0x139022402030200080131020c04]⟩,⟨2,43506,0x120101000110,[.raw 2 0x37ddfd7 8 0x130020132020304]⟩,⟨2,28382,0x1110210001110,[.raw 2 0x15f7f57 10 0x1380224040135020004]⟩,⟨2,0x2c114,0x1102110000,[.raw 2 0x3f5f5ff 10 0x135020137020c020b06]⟩,⟨2,20396,0x100100211100,[.raw 2 0x37dfd5f 30 0x12b023237323419324b30322e012a0428141d1e1928161412640c01af19]⟩,⟨2,1420,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,94965,0x110012001111,[.raw 2 0x35f7f55 10 0x137020b040135020c04]⟩,⟨2,2727,0x1110012001111,[.raw 2 0x15f7f55 10 0x137020c020b06013502]⟩,⟨2,3750,0x1112010001111,[.raw 2 0x15f7f55 8 0x138020004013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4928.length) := [(2136,0,0),(3811,0,1),(4288,0,2),(2916,0,3),(3232,0,4),(3744,0,5),(2972,0,6),(3700,0,7),(3550,0,8),(3187,0,9),(3288,0,10),(3866,0,11),(3928,0,12),(0x9f02f,0,13),(82803,0,40),(0x263cad,0,52),(0xc707a,0,55),(0x86022,0,57),(1936,1,1),(4124,1,2),(3414,1,3),(3083,1,4),(3626,1,5),(3237,1,6),(3589,1,7),(3386,1,8),(3386,1,9),(3513,1,10),(3839,1,11),(4069,1,12),(2311,2,2),(3166,2,3),(3165,2,4),(3358,2,5),(2576,2,6),(3971,2,7),(3436,2,8),(3057,2,9),(3319,2,10),(4357,2,11),(4679,2,12),(2058,3,3),(3688,3,4),(3450,3,5),(3970,3,6),(3342,3,7),(3588,3,8),(3802,3,9),(3725,3,10),(3443,3,11),(0x251dd8,3,12),(0x51757,3,13),(0x5fdfa,3,14),(0xabd05,3,24),(22074,3,40),(0x24b827,3,43),(0x1a6cab,3,50),(0x4018a,3,51),(1491,4,4),(4299,4,5),(4429,4,6),(2796,4,7),(3633,4,8),(3926,4,9),(3722,4,10),(2960,4,11),(3038,4,12),(1555,5,5),(3316,5,6),(4035,5,7),(3608,5,8),(3455,5,9),(3525,5,10),(3629,5,11),(3251,5,12),(2064,6,6),(3597,6,7),(3652,6,8),(3926,6,9),(3780,6,10),(3020,6,11),(2621,6,12),(1576,7,7),(3539,7,8),(3520,7,9),(3478,7,10),(3586,7,11),(3836,7,12),(1827,8,8),(3585,8,9),(3581,8,10),(3535,8,11),(3461,8,12),(1902,9,9),(3667,9,10),(3253,9,11),(3082,9,12),(1806,10,10),(3402,10,11),(3320,10,12),(2138,11,11),(4700,11,12),(0xa32ff,12,12),(0x16f082,12,36),(0x13a3d9,12,49),(0x5d365,12,51),(20016,13,55),(92189,13,56),(0x4c0c2,14,36),(0x1ca78,18,24),(0x36ac6,18,43),(79300,18,51),(0x4f6e2,18,52),(2849,22,40),(0x4ed18,22,43),(0x289df,22,51),(0x688f7,24,34),(0x1bfc57,24,35),(0x157831,24,36),(14517,24,40),(0x3b832,24,44),(0x1d0fc,24,45),(0x4b0cd,28,43),(11442,29,40),(0x4d2e7,29,44),(0x2551f,29,57),(0x27d60,31,43),(0xf0d5e,33,36),(0x5845b,34,43),(0x54a68,34,51),(0x49925,35,49),(0x15bfc8,36,47),(0x1d8c7,36,48),(0x2fff3,36,52),(0x1d5fbc,36,54),(0x1889bc,36,55),(53430,36,56),(0x56d91,36,57),(6979,39,43),(29994,40,47),(18787,40,55),(1598,40,56),(0x4e3b3,43,44),(0xd4e01,43,45),(0x1c877,43,49),(0x8772f,43,52),(81703,43,53),(0xadd83,44,55),(0x6f4be,45,50),(0x74e6d,46,51),(0x82809,47,49),(0x11e848,49,52),(7236,51,51),(0x971f5,51,52),(0x4f250,52,53),(59442,54,55),(0x90adb,54,56),(0x963d0,55,55),(0x1dca0a,55,56),(0xaf6b1,56,56),(98535,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1279,![3,7,-9,2,40,-30,-17,29,1,-5,-1,8,-4]),(1104,![21,14,35,-12,-18,-2,-29,8,-2,-16,-9,28,40]),(9066,![0,2,-1,2,1,2,0,1,-1,-1,-4,-3,2]),(403,![36,-1,6,-40,4,17,-10,6,4,-10,-10,-17,-36])]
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
theorem conclusion : AffineWireTree.Solves t4928 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4928

namespace W113Vega13.C00.N4932
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4932
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4932.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x1fa34db7f1f282b62f18d4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x35a1c5047001dcc2d3840,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2aed9ef690d190e1993d10,0x1000120101100,[.raw 2 0x1fdf75f 19 0x13b0205371931052b01280821021d0c0d1e0f]⟩,⟨2,0x1d11566e1f97b7f3599c48,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x1338175599db459bd64cfe,0x1001010201110,[.raw 2 0x1f77f57 36 0x131020c020306413a7d380f342d300f2f1e2b05286e230e210820121d0c10080d01a01b]⟩,⟨2,0x7cb9e6f403d6f71feb5e2,0x1010010201110,[.raw 2 0x1df7f57 42 0x134020c020306048d38323203db3106872b042a152801e61d3c1c501b641901fa12141101d20e0af81b]⟩,⟨2,0x8d0b983639607cd85377a,0x1010010200110,[.raw 2 0x1df7fd7 21 0x134020c040531052c052b0221021c021704120f0f]⟩,⟨2,0x1c541ca5099ae199d5b15c,0x110101010201,[.raw 2 0x35dddfd 14 0x13a01380136060131020c020306]⟩,⟨2,0x7c0be2439dbd093d74b64,0x120101000110,[.raw 2 0x37ddfd7 8 0x130020132020304]⟩,⟨2,0x1dd0b15b7fd07caaa342b0,0x100200111100,[.raw 2 0x37ff55f 21 0x12b020f3b05370535052c061d0216020d140c0a11]⟩,⟨2,0x940f9d04e9ee618c448ea,0x1101211000,[.raw 2 0x3f5dd7f 12 0x135020304013a0224022306]⟩,⟨2,0x629206042fecc052a8a1e,0x1010010201111,[.raw 2 0x1df7f55 12 0x1370222020c060135020b04]⟩,⟨2,0x1023a0da2d83ad45c05090,0x1102110000,[.raw 2 0x3f5f5ff 10 0x135020137020c020b06]⟩,⟨2,0x222bd3c1f259afbce7e44,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x135020c040137020b04]⟩,⟨2,0x5b5a5328bf2064418e172,0x110101011200,[.raw 2 0x35ddd7f 10 0x136020131020c020006]⟩,⟨2,0x37fe35c38e56b82395d54,0x1001010101210,[.raw 2 0x1f77777 14 0x131020c020306013a0138013606]⟩,⟨2,0xa10da108e69f5ed064fa4,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13b0205340a31322304210420081d061c04160613080d2d15]⟩,⟨2,0x471ff09a8c45ae15b64e8,0x1112010000111,[.raw 2 0x15f7fd5 8 0x13a020135020304]⟩,⟨2,0x46e4b4d16244421e2eb64,0x1111010001211,[.raw 2 0x1577f75 14 0x13a020304013801360131020c08]⟩,⟨2,0xb6783b0714789f4bef43c,0x111021000011,[.raw 2 0x357dff5 21 0x12c020a3b0537052f0a2b0a2402190418040d1411]⟩,⟨2,0x16011cbe3b97944967566,0x11211000011,[.raw 2 0x3d75ff5 21 0xf3b05370535052c061d0216020d0a0f012b020c04]⟩,⟨2,0x57a0b52d8eef0cf50ed7e,0x1001010100211,[.raw 2 0x1f777f5 10 0x131020c020006013602]⟩,⟨2,0x1fe28a55275a959fdf6b2,0x1011211000011,[.raw 2 0x1d75ff5 21 0xf3b05370535052c061d0216020d140c0a11012b02]⟩,⟨2,0x100a307a5338afe4513f68,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013b02]⟩,⟨2,0x58a22771fb6b6492055ac,0x101101211000,[.raw 2 0x375dd7f 21 0x135020b020306013a0138013701340222040c020d]⟩,⟨2,0x4b847bf2d008a1fa966e4,0x1111012000110,[.raw 2 0x1577fd7 12 0x13a0136012e060138020304]⟩,⟨2,0x984e0217af6ff034f62e6,0x102111001,[.raw 2 0x3fdf57d 12 0x138020304013a0136012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4932.length) := [(0x1522fdba97c6fffd31714c,3,38),(0x3ff52d295464648b600bc,3,41),(0x2959ef17d359ca622081f4,13,13),(0x206bae5131992dcf4f1628,13,18),(0x110153ab64f0f141038ae2,13,55),(0x1c94d46e880b5fe46c85e4,14,14),(0x190f0955b7ffbed9f54dfe,14,44),(0x9913a2cdd9e1bd09d2d6c,14,45),(0x27bdb67e5f081c8da66672,15,43),(0x9b39005c179fd79556964,15,55),(0x1aedbbec76ec8aacc7455c,16,24),(0x399fb026d6ec700b7f2940,16,47),(0x7e453af9e158f5ba71b64,17,56),(0xc1039d1191a75e6a1c468,18,18),(0x1675072cfefe5a084abb48,18,24),(0x1339d75d552acde2591f4c,18,29),(0x1360c7f51bd123edec52aa,20,49),(0x2385a49ced731980671a1c,20,52),(0x408e3e1709c96d84529ac,20,59),(0x176da20c393d08f9ebfa68,22,22),(0xfe156f83eeaba084a77ac,22,29),(0x6fcff623b8b630ac52fac,22,31),(0x114dbbabe55f0913408a9a,22,52),(0x7f5dccf38c92d6ddefee28,24,35),(0x702a3c064ca97239d6e948,24,46),(0x81eac1cf311291c953e34,24,56),(0x3deb9b37e9a529b02c43bc,24,59),(0x157c6c4c839ec30bd76b68,26,34),(0xb0e0b8b13adfebaf0780,26,40),(0xbfbb22e8ca77327407304,27,43),(0xcd79505ab14f98d4fe24,28,29),(0x4f8a12c447a64db86df930,28,56),(0x495729f70b2db5a9160950,29,35),(0x491170883e5456db4adaae,29,49),(0x4a5ab4114822963890cace,29,53),(0x1bf9f6cb700c25740b20a,31,43),(0x1d216cf2de4f90c0b2fada,31,47),(0x2dbbc00d9bb467717c234e,31,54),(0x2149752190e9643ef96b68,31,55),(0x181c1299ed2a31a425a33c,31,58),(0x1b378a1b1deb8f2562dc88,32,56),(0x1c0707e23cf19bcffff1d4,33,33),(0xd28c7a5f4405e5e812678,33,43),(0x1e42942f5ad4debee8eae,35,40),(0x6bd69b0c2d997f6448f09,38,56),(0x3519cfd647e3875cb8a74,38,59),(0x9782ace4dfd86f58eec42,39,48),(0x1c0f6065a2e6ee6c7240,39,59),(0x7c89d6a2e84ee83c012b9,40,43),(0xef65ac1b4080f574dd3e,40,49),(0x4e46bd5666e0444f677fe,40,50),(0x8db06d5dcd306a2e78529,40,54),(0x79ffbba92bbca2d678685,40,55),(0x3deaee9cb06a6f8f97968,41,43),(0xb3b3126b4e92c447e1f99,41,55),(0x287fbadac56b292ac86d7,42,43),(0x26371803be1ee4377302a,42,47),(0x39ce3568ca48e08f3723f,42,56),(0x24e544259ff8e78612069a,46,47),(0x33cb6544faa8c949032c5d,47,56),(0x2363e6eee0174b057a13eb,47,57),(0x2e6bb31eb4cc1f96c9264,48,48),(0x19b1894019cb6bc50a99cf,51,59),(0x2c381c73970da1454acdc2,53,53),(0x33ebaa037367bd3e76b65c,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4932 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4932

namespace W113Vega13.C00.N4933
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4933
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4933.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x163a8d1eca7e808d37b416,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5b499c43a262542768738,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x135020c040137020b04]⟩,⟨2,0xce94e409466ec56c78980,0x1020110101100,[.raw 2 0x1fd775f 8 0x133020304013b02]⟩,⟨2,0x56354f938d56cb75adf90,0x100100211100,[.raw 2 0x37dfd5f 24 0x12b024b3819304b2e322d022903283c1614151e0d01c813]⟩,⟨2,0x8b357e092e544ac89671f,0x1000110101120,[.raw 2 0x1fd775f 12 0x1310224020c020308013b02]⟩,⟨2,0x63ba7147fb30670e6c556,0x1102110000,[.raw 2 0x3f5f5ff 10 0x135020137020c020b06]⟩,⟨2,0x5f4ab1391875d4f1517e2,0x110101211001,[.raw 2 0x35ddd7d 23 0xa38052d012814230a220821021c02101e110131020c04]⟩,⟨2,0x69033e5807b7f5842e747,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c04013b0224020306]⟩,⟨2,0x185c1f4d0f0771f9c5d0e,0x1101211000,[.raw 2 0x3f5dd7f 12 0x135020304013a0224022306]⟩,⟨2,0x785a79d9f5c597b4021a8,0x110101010021,[.raw 2 0x35dddfd 12 0x13b0224040131020c020306]⟩,⟨2,0x72f17325fc48285713b3f,0x1001010101120,[.raw 2 0x1f7775f 12 0x131020c020306013b022404]⟩,⟨2,0x5eb33acafdbbd25125d78,0x1110010201111,[.raw 2 0x15f7f55 12 0x1370222020c020b08013502]⟩,⟨2,0x1a955d703a42885dfa9d8,0x1112010000111,[.raw 2 0x15f7fd5 8 0x13a020135020304]⟩,⟨2,0x19089df64cdc696ce9784,0x120101000110,[.raw 2 0x37ddfd7 8 0x130020132020304]⟩,⟨2,0x182d4a9f339380857b3eb,0x1000110100120,[.raw 2 0x1fd77df 12 0x1310224020c06013b020304]⟩,⟨2,0x33f65de650989ab92634c,0x120101001110,[.raw 2 0x37ddf57 6 0x12d02013202]⟩,⟨2,0x135c02f3ae4e6013fd8da,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x43e7f2f353201a450c388,0x1011011200011,[.raw 2 0x1d75ff5 24 0x4b3819304b2e322d022903283c1614151e0d01c813012b02]⟩,⟨2,0xd73bdd689c7aef6eadd6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xd05976977f6b2ac6f750,0x1021010110001,[.raw 2 0x1f775fd 6 0x13202012d02]⟩,⟨2,0x7d2faece9450de545c4a2,0x121001010011,[.raw 2 0x377ddf5 8 0x13b020133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4933.length) := [(0xe784dbe6a4136d1e07c34,3,24),(0x1d59a5fa8979e5873feee0,3,26),(0xe35705d566cb8751c3412,3,38),(0x147730e7c08615be679210,13,13),(0x7139486536a6e6b73fab4,13,29),(0x19146f5ae87a0a585eb87c,13,55),(0x12d9ce0cc7d9d51f22bd22,13,57),(0x6f1b0265a444f21e4b244,13,58),(0x2ee7b7e8dfd7e654687e9c,15,43),(0x195278cfdec20eb8fe590,16,24),(0x25055b8de401a08db6ee6,16,43),(0x50fbc8f071424caf96d74,16,47),(0xb22bbfc04ff458218eaa,16,54),(0x7adeecdbfa05894402518,16,55),(0x21974944fae40be30a598c,16,57),(0x18dda0aee574b3a645b92,17,45),(0x10c9f4118b7b31df55b778,17,46),(0xc95a5f8d7906314c3e844,18,24),(0x17519a5a267e4e493e31f6,19,57),(0x890b79abe5a1a26092272,20,52),(0x11ad4769b69353679e395e,21,57),(0xa652157de20e5ddbc1aa6,22,46),(0x17961fcd2e3c719c081c46,22,52),(0x1d92587e4705ef14e8f626,22,57),(0x2b2177690729a7e0d1bc54,24,34),(0x387b0998d2e6f6e197a4cc,24,35),(0x989425751b8230e6ec86,24,40),(0x10c92ba2a23515e139461e,24,44),(0x27540e0ae329002b6f8b52,24,46),(0x25e8508cd6138cf37a759c,24,56),(0x279cad6f593c785063062,24,59),(0x3a07de98fd6ef01c0c670,26,43),(0x114a698548dcd6b5a88288,28,43),(0x2709d9e82b9a686f0022c,28,49),(0x7c8138f280c23d40865c4,29,29),(0x48dc56f1aeaf3b38f254,29,40),(0x150fbd86279615be0bcc2e,29,44),(0x359c7132e71d4fae8e0a6c,29,54),(0x597028f5f79df8eef0c5c,29,55),(0x54f938add81e601bc61fa,29,56),(0x199db2ef02aecd2f4d7072,31,55),(0x49a41aed92fe1bc9a45b2,31,58),(0x1e0ed152bea70a0a4a20ac,32,48),(0x34fbf33e28080c5008e15e,32,57),(0x834de3ec52b09b8508384,33,57),(0xf641759bb35fe38f7f88,35,49),(0x7da92b9046dac9a10bc1,39,45),(0x2ae98c10378f0117850f,39,47),(0x1424a25c809bb399d285c,39,49),(0x1dc4304e2b311740c01c9,40,47),(0x1ff1e0b07a0868622e10e,40,50),(0x1b83c187376c348fda8a0,40,54),(0x37002ccc860ce9aaeb918,40,55),(0x144b7cbc4bc1a82802cfe,40,56),(0x2754e6167073c81223b72,41,43),(0xb09ce12ade7ddebb9de9,41,56),(0x6785ae8594d5de9af31a,42,56),(0x149dc50085b9baf3055220,43,43),(0xef0e676c62bbc1f134f0a,44,55),(0xcc0a475692a157a71c59b,45,47),(0x2dcc60a7941de3671d273f,45,51),(0x47a8b471ff02e9177548f1,46,47),(0x2c42c0c703b4e58de98316,46,53),(0x39824858e1e7147b959b9b,47,57),(0x7763e96ea294fb912c8ba,49,52),(0xcca4001b82c2e35fb5a49,51,51),(0x69dbc7351fe9cebb5ad77,51,52),(0x412ef95eeaab06e10823ca,52,53),(0x43a9b215c68cf4a3eb9704,53,56),(0xc7b66bb6f7ea861defefd,55,58),(0xa476d27fa315b24507afd,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4933 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4933

namespace W113Vega13.C00.N4934
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4934
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4934.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1b47f,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,94909,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3a489,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53a0539053705340a2b0a240618040d140c1413012c02]⟩,⟨2,28077,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x135020c040137020b04]⟩,⟨2,15618,0x1102110000,[.raw 2 0x3f5f5ff 10 0x135020137020c020b06]⟩,⟨2,61378,0x110101011201,[.raw 2 0x35ddd7d 10 0x1360200040131020c04]⟩,⟨2,0x40df3,0x1001010200110,[.raw 2 0x1f77fd7 23 0x131020c040a38052d012814230a220821021c02101e11]⟩,⟨2,93767,0x101101210001,[.raw 2 0x375ddfd 42 0x48d38323203db3106872b042a1328022601e61d3c1c501b6419028e1201d20e0af81b0134020c020306]⟩,⟨2,54249,0x111021000011,[.raw 2 0x357dff5 23 0x12c02053a0539053705340a2b0a240618040d140c1413]⟩,⟨2,8217,0x110012001111,[.raw 2 0x35f7f55 10 0x137020b040135020c04]⟩,⟨2,27598,0x1110010201111,[.raw 2 0x15f7f55 12 0x1370222020c020b08013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4934.length) := [(10493,0,0),(19122,0,1),(19954,0,2),(20298,0,3),(19862,0,4),(20153,0,5),(20673,0,6),(20044,0,7),(19820,0,8),(20433,0,9),(20155,0,10),(20674,0,11),(19805,0,12),(0x1ad11,0,40),(0x459ffa,0,43),(10905,1,1),(19934,1,2),(19932,1,3),(20762,1,4),(19543,1,5),(19443,1,6),(20748,1,7),(20666,1,8),(19667,1,9),(19871,1,10),(19240,1,11),(20245,1,12),(10243,2,2),(19999,2,3),(19599,2,4),(20580,2,5),(20187,2,6),(19608,2,7),(19957,2,8),(20329,2,9),(20360,2,10),(19823,2,11),(20074,2,12),(0x50da0b,3,3),(20335,3,4),(19969,3,5),(20097,3,6),(20242,3,7),(20094,3,8),(20079,3,9),(20008,3,10),(20437,3,11),(20092,3,12),(0xcdb69,3,13),(0x22a0be,3,24),(0x6beea,3,49),(0x6e9aa,3,50),(0x193077,3,52),(0xfb3d8,3,54),(10678,4,4),(19311,4,5),(19476,4,6),(21165,4,7),(20374,4,8),(19849,4,9),(19593,4,10),(20394,4,11),(20172,4,12),(10400,5,5),(20358,5,6),(19354,5,7),(19815,5,8),(20347,5,9),(20509,5,10),(20082,5,11),(20258,5,12),(10346,6,6),(19749,6,7),(19882,6,8),(20419,6,9),(20338,6,10),(20211,6,11),(19878,6,12),(10429,7,7),(20497,7,8),(19643,7,9),(19622,7,10),(20411,7,11),(20197,7,12),(10153,8,8),(19995,8,9),(20011,8,10),(19808,8,11),(20113,8,12),(10009,9,9),(20172,9,10),(20419,9,11),(20222,9,12),(10178,10,10),(19995,10,11),(20175,10,12),(10412,11,11),(19906,11,12),(0xd6cca,12,12),(0x115137,12,13),(0x1d3160,12,24),(0x156bea,12,26),(0xefd8c,12,33),(0xcf2d0,12,43),(0x13051a,12,47),(0x144932,12,48),(0x1c746,12,54),(0xa925b,12,56),(0x21b888,12,58),(0x2d5c6,13,29),(0x47900,13,57),(70247,13,58),(20152,14,29),(0x433f8,14,45),(36190,14,48),(0x7fcc5,14,57),(0x4ec97,14,58),(47768,18,18),(5999,18,40),(0x1ee16,22,51),(17707,24,29),(0x1a4a6f,24,34),(0x1b969a,24,36),(95664,24,45),(0x98bd6,24,49),(16461,24,52),(0xadd40,24,58),(0x1892b,26,29),(0x35b18,26,58),(0x1b9ef,29,36),(0x2fc40,29,43),(0x24939,29,49),(0x699ad,29,55),(0x46eda,29,57),(0x9d41f,29,58),(0x3c5d9,33,48),(0x12b25e,34,47),(0x13fdcc,35,57),(0x274ae8,36,43),(0x2111af,36,47),(0x11932c,36,49),(38,40,40),(0x1b70d,40,54),(57583,40,56),(0x48a69,43,44),(0x1641a0,43,45),(99743,43,46),(0xe78f9,43,56),(0x73433,43,57),(0x5aba7,43,58),(0x6e419,45,49),(0x54038,45,55),(29023,47,51),(0xc1486,47,58),(0x754b1,48,48),(0x5b7b0,48,57),(0x3254f,48,58),(0xaa8f1,49,58),(77630,51,55),(0x1a4d5,54,57),(0x9713a,54,58),(0x14bc49,55,57),(0x6fe8e,56,57),(0x9b680,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(469,![20,-40,14,-1,-34,25,22,-30,-15,14,14,8,-4]),(230,![10,11,18,-9,5,-8,9,-29,11,-40,-10,25,18]),(273,![33,-31,-19,16,27,-19,6,22,-6,3,-15,40,-10]),(27306,![3,2,-2,-1,-2,-3,4,1,2,-1,0,-2,-2]),(725,![31,19,-16,-9,-24,-30,40,7,17,-6,3,-25,-23])]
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
theorem conclusion : AffineWireTree.Solves t4934 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4934

namespace W113Vega13.C00.N4936
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4936
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4936.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x72bd9a2e9dd8446e21570,0x1020110101100,[.raw 2 0x1fd775f 10 0x1330203040139020004]⟩,⟨2,0x2faaf0f4b9677deb6a2ac,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x63c9454dddb4cc99bf038,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x57b2a61b9aa09dbc0a460,0x1102110000,[.raw 2 0x3f5f5ff 10 0x135020137020c020b06]⟩,⟨2,0x22a0d15118067c806884,0x100100211100,[.raw 2 0x37dfd5f 24 0x12b024b3819304b2e322d022903283c1614151e0d01c813]⟩,⟨2,0x20e45201e5cd77e0c582c,0x110101010021,[.raw 2 0x35dddfd 14 0x13902240200060131020c020306]⟩,⟨2,0x25cd925cc9a032c5fc154,0x110101011021,[.raw 2 0x35ddd7d 14 0x139022402030200080131020c04]⟩,⟨2,0x20d3cbabf7a681397d6ac,0x1001010100120,[.raw 2 0x1f777df 14 0x131020c04013902240203020008]⟩,⟨2,0x204cb3a738d736701c070,0x1001010101120,[.raw 2 0x1f7775f 14 0x131020c02030601390224020006]⟩,⟨2,0x17cc9a6bdecb5add465a0,0x120101000110,[.raw 2 0x37ddfd7 8 0x130020132020304]⟩,⟨2,0x2a2f9b784078667257c94,0x101101210000,[.raw 2 0x375ddff 12 0x135020b0401370222020c06]⟩,⟨2,0x269b66729d7e684df0f2c,0x110012001111,[.raw 2 0x35f7f55 10 0x137020b040135020c04]⟩,⟨2,0x2529e7c04e6b53bc8845c,0x121001010011,[.raw 2 0x377ddf5 10 0x1390200040133020304]⟩,⟨2,0x3cbd49afc116572342b64,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x106a946ba7a0df69e64d8,0x1101211000,[.raw 2 0x3f5dd7f 14 0x1350203040134020c020b020008]⟩,⟨2,0xa206aaa1f9b036c63250,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0xd817dcd4f7c3788d72f8,0x1110010200111,[.raw 2 0x15f7fd5 14 0x134020c020b0200080135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4936.length) := [(0x165afb9456fd6509db7d60,3,15),(0x9e089de148590c20ccf08,3,22),(0xb987f845e853dd3e4ddf0,3,26),(0x3c357ce3e296046673c48,3,27),(0xf356f4ed4d533cf22a790,3,31),(0x4306bfd559cac8ed57418,3,38),(0xcb5496c0baad17e9f1550,12,14),(0x2e9a980a2e6c980fb7a68,12,39),(0x7eb9cd12c6d24a15638,16,16),(0x3449a26c7860a54ba8a38,16,43),(0x2f9ae66d5e663e973c7b8,16,51),(0x1a965f4ed3693022510f84,16,58),(0x6fdac574ee5a33c1e87b8,18,24),(0x143c9ff12a616df62e76c,18,43),(0x568bb5a3050c84d34a674,18,46),(0x1a2d0cd772990d55ad90,18,50),(0xd74322c2d33fdcb6de624,18,52),(0x14e4aba6de8fdb22f4d9c4,18,56),(0x14567f32946a0cf4541db8,18,57),(0xbf383d79e813c1551c6bc,18,58),(0x569818866727658fce970,22,24),(0x2687698b143194d7a06a0,22,36),(0x6160ae359354751da800,22,40),(0x783f7614fe775d38f87ac,22,49),(0x52bf7e00893b8f839c2e4,22,51),(0x777c4007723c7ee4909b4,22,55),(0x100807eac38731352bb90,22,58),(0x20792a68ab09ac6d0a2ad0,24,35),(0x2472a3d8811d0496b860,24,40),(0x1925cb06590b572efaf95c,24,44),(0x875da3c9ebbb6f0e92d98,24,45),(0x243a46bf0b1f44d7e29c8,24,46),(0x43410a18b672c0389dd3c,24,55),(0x1ecb7c5fd24ce3849cb0b0,24,56),(0x110318f08b9977f99fa3cc,24,57),(0x35decff0e3d4cd1333f2c,25,58),(0x8d00a600585da33760648,28,43),(0x12c76d7531ff2301ee090,28,49),(0x1af08d62c2c4a2155f7c8,29,31),(0xa43abe430b1c8057f97b0,29,43),(0x26bbd86bd275d6f73cc7dc,29,44),(0x70d3ba97bf2068c656f4,29,48),(0x2d31f72d8f1ad760ebd88,29,54),(0xe95be64812105a2d99e94,29,55),(0x167ed0aec413a819012798,29,56),(0x9caa81facd930d99a3310,29,57),(0xd9c48e62c42bf80dbbe0,31,31),(0x68c8192c4b8b01d48eabc,31,44),(0x1a2a1c553a126cd8db12c,31,55),(0x32fa79e7462092aa6ddf08,32,36),(0xc711b0a55dc9f0b7fbe10,34,49),(0x294653a024f730182b530,34,56),(0x566040731b233ca7bfea0,35,58),(0xc600f408bc1ad699c84,36,39),(0x2ae03666aa9b2e00573dcc,36,47),(0x97cba88157aeb6efe1598,36,57),(0xf6f9916be167df273776,39,43),(0x10928654073f35c3c5cc6,39,49),(0x3a7de9cfa6e00da987aa,40,51),(0xe16bfa867c62aea9b6fc,42,43),(0x2a2c1e34537bf0949e6fe0,44,55),(0x98f357fb8b346ae3cc86,46,49),(0x9c9178ab0530c0c134904,46,51),(0xb638607b9b8efb9056424,46,58),(0x7ad6b01a4ebc8cb28cec2,48,48),(0x20b12460bd9f573dd3c00,49,49),(0x210512229ccffc4151c2aa,49,52),(0xe91036c308ac6259cfa8a,49,56),(0x2efae48e8ccbccd772481,51,51),(0x174a4110cb95e2f50bd596,51,52),(0x16142dced0ce45d1dec614,51,56),(0x1e57e8439a8fb4cafee6bf,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x417272897b87e2a7fdbb4,![2,1,-1,0,4,-3,-3,4,1,-1,0,1,-1]),(0x1a1dc7a8adc07dfe85b78,![3,-2,4,0,-1,-1,1,1,-2,0,-1,3,2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4936 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4936

namespace W113Vega13.C00.N4937
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4937
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4937.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x79ade1e06d4e8336dff9a0,0x1102110000,[.raw 2 0x3f5f5ff 10 0x135020137020c020b06]⟩,⟨2,0x7a6b19f1d10aef04084742,0x1020110101100,[.raw 2 0x1fd775f 10 0x1330203040139020004]⟩,⟨2,0x2d0e18dc5b3b2922cfccea,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3fb1f53f4341ff4a5c535e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x8438b510170817cddfd66,0x1001010100120,[.raw 2 0x1f777df 14 0x131020c04013902240203020008]⟩,⟨2,0xf391278cac21afdeefcbf,0x110101010020,[.raw 2 0x35dddff 14 0x1390224040131020c0203020008]⟩,⟨2,0x2bcfd23e9b85c9eceb32f1,0x110101010021,[.raw 2 0x35dddfd 14 0x13902240200060131020c020306]⟩,⟨2,0x2ca39a4ebb00b2c51703b0,0x110101011021,[.raw 2 0x35ddd7d 14 0x139022402030200080131020c04]⟩,⟨2,0x13f5fa54f6505c90b71144,0x101101210000,[.raw 2 0x375ddff 34 0x323a053850350a330531552b0129021d021314120e0e040d01821901370222020c06]⟩,⟨2,0x3433b2b314d7afa67fea30,0x1001010101120,[.raw 2 0x1f7775f 14 0x131020c02030601390224020006]⟩,⟨2,0x33036bd1c2904847d07a66,0x120101000110,[.raw 2 0x37ddfd7 8 0x130020132020304]⟩,⟨2,0x19c9f5255e83ec1877aee1,0x101101211000,[.raw 2 0x375dd7f 32 0x503a19393735192d692b01270a1c0a1a141720123c0301b9170134020c020006]⟩,⟨2,0xfd275716ee2028adfcfd3,0x101101211001,[.raw 2 0x375dd7d 21 0x531052c052b0221021c021704120f0f0134020c04]⟩,⟨2,0x55156388af8769f38b0868,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1587fbc821c7031be5326e,0x121001010011,[.raw 2 0x377ddf5 10 0x1390200040133020304]⟩,⟨2,0x5afb0a1ae24a1d62311d8,0x110101211000,[.raw 2 0x35ddd7f 33 0x23391e380a370a2f052e0f2d142b02280a2304200a101e0341190131020c020006]⟩,⟨2,0x1c61fa4dd6789cf4d91d15,0x110012001110,[.raw 2 0x35f7f57 27 0x13a0137012b020c080a380535021d021802160212020e140c0f11]⟩,⟨2,0xb756a57811b25db283bc7,0x110012001111,[.raw 2 0x35f7f55 10 0x137020b040135020c04]⟩,⟨2,0x1926b06433535166831bd0,0x111012000110,[.raw 2 0x3577fd7 21 0x1e3a05361e3101260a210c0e3c0d0138020c020306]⟩,⟨2,0x3e878d9529aacbbba0786,0x1011011200011,[.raw 2 0x1d75ff5 24 0x4b3819304b2e322d022903283c1614151e0d01c813012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4937.length) := [(0x5d58a2c56fe9dde2ec6a84,0,13),(0x27d28c93b4118e92270be,0,38),(0x896817741e7b75e55afd67,0,58),(0x33fa82b658a64d0d11cf3c4,3,15),(0x1659627349d992dbef85658,3,26),(0x26554e9bd2aba016e96a5c,3,40),(0x2882d25c755a54f983e83c,3,50),(0x1a6fce308a4fe13d17b9d50,12,18),(0x4c739c36dd9e5cebff6ca,12,39),(0x7f74170773442bf1fe0b90,13,29),(0x217932fdaf969a5aee1e8,14,14),(0xfc248faf6ba875c79cc8c,14,29),(0x22d1ac8e6f35dc00c32e08,14,58),(0xa31083f4f291d416876ff4,16,43),(0x236271ab9865f775ec5b54,16,51),(0x2b56d7c3545a2fb82e652c,17,43),(0x28e59eac520cb1ddd2c328,18,24),(0xd653a8c637e2e13c192cca,18,43),(0x40126e47d87c27ceb72d54,18,47),(0x593eb56d33cd28988ce8ea,18,52),(0x195d89743ba772cfbb6cf5c,18,56),(0xe290288c0f89f5841323e8,18,57),(0x7515b9c598ddd4769a2f6,20,56),(0x33f28ed8b6e019312cd4dc,22,22),(0x71182fb300896a4217d6e4,22,24),(0x7328e3c0e1ea0425e478bc,22,43),(0xe951863f14e4b15a54b7c,22,51),(0x3620aaf02f4c484c895ecdc,24,35),(0x12dae636c9a175ef3df1a,24,40),(0xcd530a0bbb1e1b1a006a41,24,44),(0x4d3ab5fefcd7634e411bfe,24,45),(0x61c49ae0005899c237d42,24,55),(0x1ed356dfdf2a7b44b4e2684,24,56),(0xb6034553f3c147f77e1b9c,24,57),(0x11103cc3303338894523d21,24,58),(0x1355d99ded63df38248a14,29,29),(0x18ed98479de2f088edf1dc,29,31),(0x10a58e2e0acaa805e6069b0,29,43),(0xce950361ead45d9620031a,29,44),(0x56e04db3a7ca4067cdca10,29,54),(0x10593aa7a014dbd33f8ac84,29,55),(0x2091884a64242500185d1b6,29,56),(0x14ace3cd7f624ea01c1d6dc,29,58),(0x108a85ff09f17f49d6f680,31,54),(0x413e5d21ce5c30f2103b04,31,55),(0x1fc8f63666e6deddccca1c0,32,36),(0xe1b629b8878fea757ac28,32,43),(0xa3dcc66fb60a90eb070f1e,33,43),(0x21607f3dd0633e6acd29598,34,49),(0xee4d514044afa84bef3318,34,51),(0x52189386183abe9318966c2,34,56),(0x79a73d81dcd4399ced828c0,36,47),(0x148d8ea3d0355b0e088e990,36,53),(0xbf98446dddd6cbdde624aa,36,54),(0x1eef06d16799eb980c104,39,43),(0x5514a9b6f6c0a97479109,40,51),(0x9b59000d805c2b7ad0542,42,43),(0x6f3cc4c8bfe366f5715bdb,43,48),(0x36913009e5a395bc02ed0e7,44,55),(0x3c7aba17c27c0365bb079e,46,49),(0x2a92e567acae4e3c8d6f4a,46,51),(0x4fc3fdf8f690d6fa746329,49,50),(0xdbc51c27051f9883770e32,49,52),(0xbf1aac7bc5d12c2563640c,49,56),(0x1702983985df2d9658399c4,51,52),(0xb8dfc28f4d0a2967495dd6,51,56),(0x532b729911b1a746aed4f0,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x707b03f42be8520e0e1e8,![1,-1,4,0,-1,-2,2,0,-1,-1,-1,3,2]),(0x4a0cd33646d1cc10b3d044,![2,0,0,0,4,-4,-2,4,1,-1,0,2,-1]),(0x52a3e154f02359d651020,![1,0,2,0,0,0,-1,0,1,-2,0,-1,4]),(0x16b5ced77caaea0feb10c,![8,-4,18,0,0,3,-10,4,6,-19,-4,-10,40])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t4937 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4937

namespace W113Vega13.C00.N4942
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4942
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4942.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5832dcd6daa5413fec4a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x796d942f21431cfb7182,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13a0133012b06012c020304]⟩,⟨2,0xa07becbbd69bce2e33ca,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x5acdc45504e3c864c946,0x1001010200110,[.raw 2 0x1f77fd7 27 0x131020c040a3a053705350f340a2d052b012802210a0314000f15]⟩,⟨2,0x19b80e1b51c01abe12a2,0x110101000120,[.raw 2 0x35ddfdf 10 0x1300201360204020306]⟩,⟨2,0x404a47066eb8b04215fe,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020136020404]⟩,⟨2,0x607b3d0b89bedfbb1914,0x1001010110021,[.raw 2 0x1f775fd 8 0x136020404012d02]⟩,⟨2,0x5fb9d9527ce5d001adf0,0x2101001010011,[.raw 2 0x377ddf5 8 0x13a020133020304]⟩,⟨2,0x1d073da8e3104d0b4f2c,0x2101001011011,[.raw 2 0x377dd75 8 0x13a020304013302]⟩,⟨2,0x1f735c1c5c619d9e06e,0x1110010201111,[.raw 2 0x15f7f55 10 0x1390222020306013502]⟩,⟨2,0x1b4d5ae350cb228c839c,0x1011011200011,[.raw 2 0x1d75ff5 12 0x12f012e012c020008012b02]⟩,⟨2,0x3dec8e3b754ae4fce174,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x75e4d4860fb7af539070,0x1110012000111,[.raw 2 0x15f7fd5 8 0x139020135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4942.length) := [(0x619f998faf041d81ebe,3,38),(0x4eb2542b5a4c9592a146,3,41),(0xfe67946597e1a09fb5e,3,42),(0x59a6c94c2e1fb3f657068,12,52),(0x13442a373fe641de9196ce,12,55),(0x12ff5c7e5c982279cad14,13,50),(0x359ec1fdd7cd4fa0aab30,14,36),(0x1d6f346bae50e57bb67ec,14,45),(0x3cf648023c0a2e8de022,14,52),(0x1d20d17494e88d2704c26,14,54),(0x37870f3d05cf17dd7a84,16,24),(0x49b31ac57fd4357bc594,16,55),(0x133e809b75242827c9a12,18,52),(0xc37c966cfe90e8dd1c20,22,24),(0x217e4db2ec661dfcad9c,22,33),(0x959100477fa4f9969ad8,22,52),(0x6a81e1639dab464d78ec,24,35),(0x247ca0299032fb907c4e,24,40),(0x298dc15efd5ec346da92,24,45),(0x631a6007e7081b0fb622,24,47),(0x269a2244a71d9182783e8,24,48),(0x1024fc7a62f9f0f7a9664,24,52),(0x47ad28a9d38a1af7d33ba,24,54),(0x63081fdec651e0158ab2,24,58),(0x164e7a47b18581e259440,29,31),(0x31b9ee9de945b383cf28,29,32),(0x138f961a944a2697dd48,29,33),(0x20fae754ab4093d59a1d0,29,53),(0x522a871b5a96ebda4822,31,43),(0xda0934ae9408f3233c30,31,50),(0x8ee0fec1887a95fd823e,32,43),(0xb132049e7936777a666c,32,45),(0x165239f22dcb666dbb06,32,47),(0x124c4dabc7836c181e8,33,40),(0xdfffe16e668dba8dcbd6,33,43),(0xb68d59b40e7f4f47aef8,33,50),(0x700cd43caa8ede3aa840,33,51),(0x34423af355bd08bc754f0,33,54),(0x38f49d873d1343d26b8ec,35,56),(0x6effccf752eac3cedd844,35,58),(0x131f39e7e0ab19ff68d,39,49),(0xfd7fba24ce4e1935d38,39,55),(0x7efd8d831b26662c10,39,56),(0x39e9acb9423cb0c72f0,40,49),(0x1e5d395b4448580e7749,40,53),(0x54fb0f5ceba613d9d2e1,40,56),(0x1914876a11d3fe51a027c,43,43),(0x10c68b4fd8bab2f5c35df,43,45),(0x1297e31309b4866491eee,43,46),(0x1683b51bb40510be1d50e,43,52),(0x164405ce2653054cc0a19,43,53),(0x1eda7091fce3bdaac409c,43,55),(0x414eb13d6acb10c4c9c14,43,56),(0x1d72b25f02efbb259da16,44,44),(0xfa5ede95b7e728a80201,44,50),(0x200faf6833a674997cfbd,45,52),(0x84f30c623887da4c5f87,46,49),(0x54f2c017b8a53ad754a8,46,55),(0xe4a01a20dca3014255e5,46,56),(0x641879b746c896e36798,46,58),(0x40d97951dc2ad5a058bd5,47,53),(0x1a8ec0834ccd18f916972,47,55),(0x24693a28add6f5f07949a,47,58),(0x1e9eaace130a3720ed2d3,49,51),(0x3d9acb4ca82ab5e2f579d,49,58),(0x1644fb008aa017fc1d7f0,50,50),(0xb8a5f9974c5e01ce4955b,51,52),(0x30a0992dce124153e7015,51,55),(0xb0cf47cf9ce0c661f1bcf,51,58),(0x586644555e14c4436cec6,52,54),(0x1490109e7cadf8b03c222,52,55),(0x1c188d5a6a88206896932,53,53),(0x3e79b1e8b21c399c1382a,53,54),(0x1c75609064508a9714f97,54,56),(0x2fc67a9e2a4ac73e7ba91,54,58),(0x9200c379020d6efdff45b,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xcbb6342e87e84b46c8,![4,21,5,0,-20,18,11,-25,1,-1,-23,-16,-40]),(0x2a38a224cf33cc2f154,![12,7,40,0,-27,-30,5,12,17,-2,3,-1,12])]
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
theorem conclusion : AffineWireTree.Solves t4942 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4942

namespace W113Vega13.C00.N4945
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4945
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4945.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x204e7ed9e4c712f48,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2e8c71c7aef5414c4,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13c0136012b06012c020304]⟩,⟨2,0xf310219f4f86b59e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xbc0bea65ed30e226,0x100100211100,[.raw 2 0x37dfd5f 24 0x12b02323b3234192e04280127141d1e191416281501c813]⟩,⟨2,0x2e90fd2a863f32276,0x110101000120,[.raw 2 0x35ddfdf 23 0x1300205370a360534052b021d02190218040d28030f13]⟩,⟨2,0x93e5adbcdaf3ba4e,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020136020404]⟩,⟨2,0x147f01cdbbb174ee,0x1102110000,[.raw 2 0x3f5f5ff 8 0x135020139020304]⟩,⟨2,0x32c3e9d1eda09f42,0x1110012001111,[.raw 2 0x15f7f55 8 0x139020304013502]⟩,⟨2,0x3233658492ee10146,0x1001010200110,[.raw 2 0x1f77fd7 31 0x131020c041e3b0f38053614351e341e2b042846231c21061f0a1c04196e19]⟩,⟨2,0x1f2e7ba3dd0f935f8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1310b24afcdad312,0x1011011200011,[.raw 2 0x1d75ff5 24 0x323b3234192e04280127141d1e191416281501c813012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4945.length) := [(0x771b67113f9329788,3,16),(0x6488e339565661678,3,20),(0x1900b86d0ed94bb78,3,33),(0x1a48ba2b71dc8836,3,41),(0x3cf5f363e6e0a6080,13,13),(0x287ea0d744f712744,13,24),(0xd14dc9fa7010a24e,13,53),(0xa092008b44e1f008,14,24),(0x1ef981147ce45e348,14,31),(0x1025521bf03896480,14,36),(0x1e08b3a0b7b5ab36e,14,48),(0x1c43c65b4a715e2ee,14,54),(0x10fb9327e593ea34a,14,56),(0x6b5e35e81f704abd8,14,58),(0x57bff111c8e211dda,14,59),(0xce22c93e281113f6,15,43),(0xd3cfc7125a60b2d0,16,24),(0x45e6074b3443550a,16,49),(0x13d37d1970b15a65a,16,60),(0x43e896a0427f5f30a,17,56),(0x1482973dc8f95fdc4,20,60),(0x12b1f3ddff27b33a0,22,24),(0x27b2fa021b3983c8,22,31),(0xf38740ac1d7d2b7c,22,55),(0x60e3817dc583b700,24,29),(0x6a5c14dd98cb1424,24,35),(0x3158d7b399f55418,24,39),(0x4ab706914088f061a,24,44),(0x41a3db91dd0de938a,24,45),(0x26fd9910bc5cdee40,24,52),(0x70d07c821ebc7009c,25,47),(0xbe60868f99b1a350e,26,54),(0x51e2b9b46bdc70688,29,31),(0x79657b3dcdd7962c,29,43),(0x3d1b92f6a644d8cee,29,44),(0x3c0ed117a69fc357c,29,53),(0x1623dc4454a36bcc2,29,58),(0x31d6d8e931410b2ce,29,60),(0x7edd788346b816a74,31,58),(0x321c286306a6095ac,32,36),(0x539c4a8fc2305985a,32,43),(0x2ee3f25d63828840,33,40),(0x4676cfb5f2b344168,33,43),(0x3799cb0eff09971f4,33,54),(0x45085d8eeafa46054,33,58),(0x49bcf5d9f581e110c,33,59),(0x22c48a5ea8fa76c0,35,36),(0xb2e0be15b1171abfa,35,56),(0x1c7cb47dd798644e12,36,49),(0x9a9c8f7398c75d08,36,53),(0x5e1dc9bc478509a5,38,43),(0x10925be798a32222,38,56),(0x14e946f25d254ba5,39,56),(0xb4941d9589aa1114,40,53),(0x4b8f9d267bbf54c0,40,56),(0x1125e23f45c039f22,40,58),(0x15e643fc06d82e89,42,43),(0x83f2e6b35efaea8a2,43,47),(0x106a9571ebe5cf4dd,43,51),(0x107934e55c91cf9b58,43,56),(0x191b4592ffad02de1,43,60),(0x1d8011079e2746435,46,52),(0x12772d7113f85f77f4,47,52),(0x803b793b1751fb855,47,53),(0x50165688b00e91eed,47,60),(0x1e6f98c9e1c49674b3,48,49),(0x21841bc7dc13979a,48,60),(0xfad9f1dcd1a8d749c,49,54),(0x984ca492c70545914,49,59),(0x140fd73b31d0f3dda0,51,56),(0xeb8ff7e4233e7ec7,52,52),(0x11c9ff324b3de3563,52,60),(0x8198eaf880967a755,53,53),(0x5c03e0569ba8cae42,53,54),(0x4e81a2bf3b53f677d,53,59),(0xb3ece0c7035270f,54,56),(0x1460904bbd8424910d,54,60),(0xb92b1a929a68b5457,55,59),(0x1d6600ce86f2e38c6e,59,60)]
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
theorem conclusion : AffineWireTree.Solves t4945 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4945

namespace W113Vega13.C00.N4946
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4946
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4946.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1c321df927b9eb3dfe74c4c3b62c7f70,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xd72eb130c03880209a8ae1226a07ce0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x169ef58185bf4317c76459aed2d6b0e,0x1001010200110,[.raw 2 0x1f77fd7 40 0x131020c0402de3c01fa3b02ac384b347d2c4b2b0629222802de2301d2210284201e1d1e1908b31b]⟩,⟨2,0x7bcaa4fa8b15e5c7a9feea3cc8a6bd8,0x1110012000111,[.raw 2 0x15f7fd5 8 0x139020135020304]⟩,⟨2,0x6cf4b744859aa87641766f39e5525ce,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xe23abdb9c850a667b00a706f39e7bbe,0x110101000120,[.raw 2 0x35ddfdf 21 0x130020a3c053b052f052b021a02190218040d0f11]⟩,⟨2,0x3b07f508c58aa664ef3ec6b80e16702,0x1001010110021,[.raw 2 0x1f775fd 29 0xa3c0538193605340a2f0f2b0a24041d041a061904180c0d3219012d02]⟩,⟨2,0x37d35d32d3e08cb5383690a1fb00750,0x1001010111021,[.raw 2 0x1f7757d 21 0xa3c053b052f052b021a02190218040d0f11013002]⟩,⟨2,0x17f3c80dbff14404f832819d61cbcb0,0x1001210111001,[.raw 2 0x1f7757d 36 0x7b63c01e13b09973702933610293128642401b41f01c81d05f81802a20d12e017013002]⟩,⟨2,0x567d7716dbd2afce222c2541cb003da,0x1011011200011,[.raw 2 0x1d75ff5 24 0x323b3234192e04280127141d1e191416281501c813012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4946.length) := [(0x12ad1ad1104269ac3562ecf77359fb88,3,16),(0x2ad0d80909bbb86591f8b9f4da44ee6,3,41),(0x9c029884c4b21711a5f73e818c59a5c,6,29),(0x37c31b3c09681c176e49de8f774bd66c,6,47),(0x326b07b72d281c18db326e091c364bc4,9,33),(0xc185e02cbcdfde0a00091d3f8965564,13,13),(0x3b80b71c87e531fd27ebbf907f8749c,13,50),(0x2b6e3449905042399fb163a4a49dd94e,13,60),(0x1813734b40da152ed4d91e124b0918ca,14,24),(0x680b9c9d844e9e9a2a0e7d5b1ec0400,14,31),(0x11c65edbb3b1c935a8707db34241fd2c,14,36),(0x2bc49e325add222a5e2c8f2442db4e6,14,45),(0x3da2b794853315619d58b3a37b89eab2,14,48),(0x47e3d4762e8a4ebe5384fe0bb44482c,14,58),(0x1aa81e38635681396f589b31cda127ec,14,60),(0xc321a7ed941bd0d83023932050363ec,16,24),(0x90f9000d271e04c279abb8fd04cf1d8,16,55),(0x7a6bbf9685014b1d6984fe31a7a2694,18,24),(0x21ce99ee5896ff5907c58a20d7b5ecc,18,52),(0x8787cae9b14d5bca177ac2bbacc435e,22,24),(0x9cee36f258a132b2e29ed421a2f6e14,24,29),(0x1f972a8b1438b1017dadfd77018dec3c,24,34),(0x2e71366e0d4cb18185ea83cd616774c6,24,35),(0x431d3f77afb745388e2720820feacf,24,40),(0x3e596893522df8e9cd27e57a1c3de2,24,42),(0x8d1c0c11fedef16bdb0d098ffde653d,24,50),(0x10519f008030cd21bff6c56474f2b87c,24,54),(0x2918a0df3e635d2891dbf7597a86a2c8,24,59),(0x3e0c3d94ab5009c9972b166f7a069f16,25,47),(0x274ac97dbe876a546c09fad38eedd2e,25,50),(0x130540aee61b8d014fd4f49950ac55d6,25,60),(0x2f16f27fa49568f7a94fa1d15bcd27f0,26,60),(0x6493559c24ed3f0cf8d3a8efecafbd0,29,33),(0x1a4d343fca6015d081e702cc09aa5cf8,29,52),(0x152301cc95ae83dbc9f035dc5579b1fe,29,53),(0x2102241a563bbdcd2a81bbb3c918c226,29,57),(0xd3a0b04c8d81b10dc632296cc0d6edc,31,49),(0x133e2c7c7ab00c2f450bc868a834032,31,50),(0x6e4f211e0051505a7b0161f18c6a874,31,58),(0x4a913b24046c26d2dca8df5202f475a,32,43),(0x2fd3463e0b8d7225cf6e90a357d4cc5a,32,47),(0x11b3d4f1c73f8cf0f7b07a02636f11be,32,59),(0x48b206b46ab1af331af030dc660470a8,32,60),(0x1f401091a6256e0681f2ebfd655c29a,33,40),(0x20cdff8821a7701b01779c61428befb0,33,43),(0xe3da27e716fe7ccaf2334232915d786,33,44),(0x11f5e6a799bebfd1f7e877cf911220c6,33,50),(0x106b21e42f310e317147f722169bb32e,33,51),(0x17af304c48561d9930609d7938d4b840,33,54),(0x5a4ef9d8bc0d08f05ba4676290635d9c,33,59),(0x850a3aa6d523ea62c2706833efe93ac,36,50),(0x1173b9ca62760027e5024bab011ac27,38,56),(0x22b12b6567deb634a86dd00f7143b97,39,55),(0x68238ef536f510d5f3804495e342ae8d,43,43),(0x1033008a115330a3654d5881dd70650,43,45),(0x61807332039f600636e164ad0898b918,43,47),(0x43f9d2588242b0cd7ed95003572245f3,43,52),(0x96795171dbaf1b74d745d3a48962350b,43,53),(0x4aab766a2f354d6d6b8169d9c6587cc,47,53),(0x1fd5048616f48e6bf5753dc0e094fbff,47,57),(0x421120422d301ddc513e1015f8a8c41e,48,49),(0x28c014bfe57f5b7e66284c88130e7933,48,58),(0x195d845b89b549be73ef3349ba539511,49,58),(0x310a92b058198033fba60c52700a6170,49,59),(0xc8fc29b36aaa477ff881a8787807a34,49,60),(0x4806250c318a8ddb6b23037c244490e,51,56),(0x1f62d24de8438c741ade71b4ab9848f8,52,55),(0x3a26727a21511f849a983ca651dae06,52,56),(0x2e3d03ecf17c5c7c421950371815957b,52,58),(0x1911fb815640719466da4179d04deb8d,52,59),(0x49b75e6655812a91e817c61c2bdad78c,53,53),(0x210a228cdd867548c21392e618829ccd,53,59),(0x37b45475b6e45fd8734323fa22f9aa3a,53,60),(0x2f9e47d25b4f99805e30cfe3a862efcf,54,55),(0x1cdae4f36fac81e4e3ceacfb26eb4d48,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1ed08d5ed28d6f17cce033eb2d9b94,![11,10,-18,0,-4,-27,40,-31,15,-1,7,34,-36]),(0x297e2d63c7299d9f750215e70fb88,![16,-22,-32,0,37,-8,-24,30,18,2,40,4,-22]),(0x3c3781774c80ec1a70d1f56eb6238,![40,-27,-25,0,-3,33,-8,-22,0,-18,-11,-13,30]),(0x1a935e3cf9aecd45b0ca38265cd1d0,![5,22,34,0,-13,11,-10,-13,-40,-20,-19,13,40]),(0xfabfb2c1b322bdf98a4584465b9f8,![33,-16,39,-1,-40,-23,-19,8,24,11,-1,18,2]),(0xaaf0dfb8b2c5df0bf965dfe81fb0c,![25,-22,-8,-20,9,21,-11,-12,-6,-21,-9,4,40])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t4946 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4946

namespace W113Vega13.C00.N4947
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4947
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4947.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x7646b7deb3c625e178f2ce,0x1000120110100,[.raw 2 0x1fdf5df 12 0x13b0224020c06012c020304]⟩,⟨2,0x46f45a5483a53fcdb6b71c,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13b0224020c020308012c02]⟩,⟨2,0xb6c873bd48d9d85bb9a45e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5c1f935f5edfa95eb362bc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x30639506c4557c91c2e5f0,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b020136012f012c020608]⟩,⟨2,0x5978e0b21233b1d3e69940,0x1001010110200,[.raw 2 0x1f775ff 12 0x13b020c040137012d012c06]⟩,⟨2,0xfc65c7e9cc212f6cefd2e,0x1102111000,[.raw 2 0x3f5f57f 8 0x135020304013902]⟩,⟨2,0x49cc355a347f0ffeb90854,0x1010200110,[.raw 2 0x3f77fd7 29 0x1310205390f360a30142f052d02281e2432230e210812020d1e0c3719]⟩,⟨2,0x1c99b7e645de17e5d65d74,0x110201000110,[.raw 2 0x35fdfd7 27 0x13002053b0a37193601280a240421021f041d0a18020d1e032317]⟩,⟨2,0x1744606e87c8d57caa385a,0x110201001110,[.raw 2 0x35fdf57 34 0x12d0201fa3b04a6380687360329202803c224781f01d21d0a1a02ca18640d0ac617]⟩,⟨2,0x51381b7f6c2c9b4c846f62,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d02053b0f36052f052b0a24021d021a0219040d0a031415]⟩,⟨2,0x296351b14badacab78132,0x1001010110021,[.raw 2 0x1f775fd 25 0x53b0f36052f052b0a24021d021a0219040d0a031415012d02]⟩,⟨2,0x47dfe0d6e184c4ca2bcde6,0x1001010110201,[.raw 2 0x1f775fd 21 0x233b14380f3705360128081a0c0e020d3c11012d02]⟩,⟨2,0x4adbeca15bafc207344246,0x1010201110,[.raw 2 0x3f77f57 39 0x131020304193903db3801e13605bc3001fa2f0229262803c22407b6236421641201b40d07cf19]⟩,⟨2,0x3b6ab171a5534bf84ef2f4,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x21ec0baa83e178e6133278,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013b0224020c020308]⟩,⟨2,0x1dbbe498b60abf3dca9ac2,0x111021001011,[.raw 2 0x357df75 12 0x12c020304013b0224020c06]⟩,⟨2,0x33e271e24d8b88ad145446,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1390222040135020304]⟩,⟨2,0x3890f274bb759eddde86c6,0x1011011200011,[.raw 2 0x1d75ff5 12 0x136012f012c020608012b02]⟩,⟨2,0x36a0db5b6a08bc78cea350,0x1110012000111,[.raw 2 0x15f7fd5 8 0x139020135020304]⟩,⟨2,0xfeb49c012695db376b6a0,0x1110012001111,[.raw 2 0x15f7f55 8 0x139020304013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4947.length) := [(0x8b9f149b6f82ceb7618d36,0,40),(0x40583c91c6b355fcc1040c,3,40),(0x40f36ebf81d72764f702a0,13,13),(0x6d04754edd678b917ef60c,13,29),(0x6c562512ee18da6c5ac09c,14,14),(0x686f76eb1ba91db35134b4,14,31),(0x84118a5db7601c52246,14,40),(0x2025c949de1f4fc3ea8c164,14,54),(0x94f64abb9ee54ec9273d5e,14,55),(0x18766cfe74670348a7ce112,15,47),(0xb7f3d4b78be1f1743ef470,16,55),(0x5356ef6f5e06131a62d7bc,16,56),(0xd98f21fbd6fcf49c74a55e,16,59),(0x1c1b17bd94b254dbbc46ec,17,54),(0x47d6b807b36e1d06c3ff32,18,56),(0x5b587248f1134368f0917c,19,43),(0x3e0a229fd96194d0e86e26,20,43),(0x96691a7a3e82d156f37546,20,52),(0x23da84097e12fcea902ab4,21,58),(0x1de03f22eb5050a0e4309f0,22,36),(0x4a60a95abd6b2b64a63940,24,24),(0x92e3626bb1fcb02a795e28,24,36),(0xc0befca5ee08d353d43c54,24,47),(0x727519785fa0a0c238725a,24,52),(0x19da28922604ed64236a6,24,53),(0x16a054bbe9f214c0bb2770c,24,54),(0x3cf0ac63471a95c7102074,25,29),(0x33631b92911a40f8e6ebe6e,25,47),(0x21e394737cd57f012ca3f64,25,54),(0x1dff02dc501251d564cbd6,26,47),(0x13135a92f0357a24c730c1a,26,48),(0x2372196bee777513a4e2524,26,54),(0x12db8c873acf315818104de,27,54),(0x91ff1f8854cb2cd04c0f62,27,58),(0x2a72a43d5f5781e5e27484,28,58),(0x4b4ef0c29afe345296f8828,29,36),(0xacc0bbbfc24fcf5e209c6,29,52),(0x1e5eb7e7f834607a4e30d28,29,59),(0xfb57e81e78a2b719b2d8b0,31,45),(0x56938ed0d9873ddf528ae2,31,48),(0xcfd664c5788b3bcd8bb860,31,51),(0x23f34b9a4ae456cbff51e2,31,54),(0x1186fa04c837a034966d14e,31,58),(0xbf6868b3b8795faaaf5fe8,32,45),(0xb6deee9db7f02953d192c2,32,47),(0x770392c0c00b2255d7680,33,40),(0x79444bfb25e2b98a63998e,33,47),(0x2e4c59d12d0555fcfbdefd2,33,54),(0x27e8dd4f2f3d2591ae4ecf,38,54),(0xc4edfa100cf0f32a076f1,39,43),(0x43cb5d574957e0446b98,40,40),(0x12441b8c219bc4ed77834c,40,50),(0xc993ded45a605b9a93b04,40,53),(0x15c853d72011ed2fad6941,40,55),(0x31a405be87a2768b711437,40,59),(0x36c8d18d1365da99405f56,42,45),(0x2018335f74d95565427ec,42,48),(0x49b2a2eee495b92b20fa2,42,58),(0x36384df2c6e383e136f14ab,43,43),(0xaabaf1c4a0fb6bd59b5745,43,45),(0x162628912ddbbfb4d2ba4c8,43,47),(0x178b06f59ae193f1885752,43,55),(0xfd608c7bb484eee03e4918,43,56),(0x3112ca318af2479abeefb2,47,47),(0x618e800c1a1b24b2ca160,48,49),(0x1b1e1cd2adbe22f3987f8ee,51,55),(0xd2cea9cc8f499472820706,52,52),(0x358ad6689b3dcbcb7acb9,52,53),(0x444fa4de81882c55370d7a3,53,53),(0x575d4e9cf6a5d5811229a63,54,59),(0x184b13c8f3d00dde13308ab,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4947 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4947

namespace W113Vega13.C00.N4948
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4948
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4948.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xfeef4264ac820098ace6,0x2100111100,[.raw 2 0x3fdf55f 21 0xf3905370531022102200218040e0f0f012c020c04]⟩,⟨2,0x5a1b89e4bb81b1eaab5f0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4449aab1caa391cb97da,0x1002100110100,[.raw 2 0x1fdf5df 25 0xf390a380534053002180211040e020d0a0c0f13012c020304]⟩,⟨2,0x4a3cc392830a06eb512,0x1001200111000,[.raw 2 0x1f7f57f 35 0x139020c046438323419334b304b2b022a01290128012601821f321b1e19320d03901b]⟩,⟨2,0x4ca38879d410683ef6306,0x2100111000,[.raw 2 0x3fdf57f 22 0x13902022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x2ec282c72d0d62b703e0,0x1210111000,[.raw 2 0x3f7757f 14 0x13902070401370130012c020c08]⟩,⟨2,0x43b05f8e98bf9dbd7432,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b020136012f012c020608]⟩,⟨2,0x7df63dd93edffff6f5a,0x1100211000,[.raw 2 0x3f5fd7f 31 0x139023c3819300a2e022801aa230a210a20181f1a191e10280e040d018719]⟩,⟨2,0x53f80a8a3b58c4827600,0x110201000110,[.raw 2 0x35fdfd7 28 0x130024139553755360528221f101d101a2a18081708101a0d01d217]⟩,⟨2,0x15ab61e8c82864fbf077e,0x110201000111,[.raw 2 0x35fdfd5 14 0x1370130012c060139020c020706]⟩,⟨2,0x4602ccc2478a07fbf30,0x110101000120,[.raw 2 0x35ddfdf 21 0x1300205390a360221021a0219020f020d14030f11]⟩,⟨2,0x1d3cad45748149ee2a524,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d021e390f382d360f340f2b01291e24161a0619180d7315]⟩,⟨2,0x6e681ef9b270f2431aa2,0x110101010120,[.raw 2 0x35ddddf 25 0x53505341930052f0a2b062102190418080d1e130136020304]⟩,⟨2,0x2db0a4b6846e140fa13c,0x1110201000111,[.raw 2 0x15fdfd5 14 0x1370130012c020c080139020704]⟩,⟨2,0x1cd640438e54316f8c09c,0x1001010100021,[.raw 2 0x1f777fd 25 0x1360205390534052f0a2e192d0a2b0c21022006180a0d2815]⟩,⟨2,0x764d4e04ae1b908f6748,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1659c69f710b0806afe82,0x1112011000011,[.raw 2 0x15f5ff5 21 0x12c020c040f3905370531022102200218040e0f0f]⟩,⟨2,0x20fab791d7c81962fc28,0x110211000111,[.raw 2 0x35f5fd5 35 0x6438323419334b304b2b022a01290128012601821f321b1e19320d03901b0139020c04]⟩,⟨2,0x2a3667755c7c261db6536,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13602012a012901280127012614214620141a01af11]⟩,⟨2,0x16fc792e37e3149f54ea,0x1011010200011,[.raw 2 0x1d77ff5 12 0x136012f012c06012b020604]⟩,⟨2,0x5220a3a3b83a6cc180b8,0x1110011200111,[.raw 2 0x15f5fd5 31 0x3c3819300a2e022801aa230a210a20181f1a191e10280e040d018719013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4948.length) := [(0x3ce29ea1a480b39796ee,6,39),(0xa69ecddcd489bfd5e1b2,6,40),(0x63d6d790043cf1a50a58,6,41),(0x41901967a61253348112c,13,13),(0xf93c352c912e7fddac58,13,16),(0x1da88f205cc4dc1d6d70,13,18),(0x8f7a5122ee6452fd8dec,13,25),(0x30fb031771475473e8,13,30),(0xbcaaacadfcc1d6971f9c,13,31),(0x14c35c40870a68b93aed0,13,33),(0x6c51116ae9fead265c6c,13,40),(0x5690b25717424a1350008,14,14),(0x1b64093c32b7e531caec,15,32),(0x1edec89cca073c7e69e8,15,55),(0x37d93569d77485f33d688,16,24),(0x1d1d13f298576506b49d8,16,32),(0x331c4f72a79045a2c82f4,16,33),(0x3a803d263eca83424e934,17,43),(0x499a0cf29d90db95dc0,17,56),(0x19256c7c8d155a653bdc4,17,57),(0x1daf49849db3252e0e1d4,18,56),(0x43ac878d658e4462b71c,19,25),(0x377a40c0fb01425741ed0,22,43),(0x5270a492415d6c6822a2,22,52),(0x14ebdbc2123eb3aa3e3a8,23,36),(0x1f926ec7674ecb00ba64e,23,47),(0x9046396b72695c2634a92,23,57),(0x62bdc5498ab6ce9744e,24,39),(0x4fdd16c79359ad2cba5e,24,40),(0x206dfd3c4ab0d803126f8,24,45),(0x177cb09912023d941d83a,24,46),(0x2810a8c637546454c0a6c,24,51),(0x27d86f131280c49670d8,25,25),(0x15413ebc01ee926c27598,25,29),(0x1248c5ba8c3df15a0e308,25,47),(0x41b041db14f7fe059a5d2,26,52),(0x87ba50f0edbf0971ebf90,26,54),(0x1cfee291e33e3480fb87c,26,55),(0x173be8cda0bdf5378203e,26,57),(0x81ded8e3e03c68a8a8de,27,57),(0x1427afecc541e7a5bb816,28,43),(0xf5438d7c2068c0153646,28,52),(0x46efdfe32a1359daa3dc,29,31),(0xa89944e3ad136d0727d4,30,52),(0x961988741c71d1b1f894,31,31),(0x132b0b557fd49c00da928,31,33),(0x4e55e96e7ee8319e0dc4,31,40),(0x2f64c275796dbeb1aa19a,31,47),(0x380e0aa869ec907b9b860,31,57),(0x4c2904dcd442d0d29ac2,32,40),(0x200f14f2ffae9d63ee256,32,43),(0x3260db3cc1666d3b05a84,32,46),(0x46905dc33bb444630f34,32,52),(0x39fb708d01491457b01d8,33,36),(0x1f0e4a0c9feca08af9660,33,45),(0xa41677bf423b04e7307ae,33,57),(0xad54251ab88fb2e54944,35,38),(0x4a9e866c2ac421bec48b,38,52),(0x1cd43a2892dc081a4990,38,56),(0x18d007acd828d771c45a9,38,57),(0x118850797b672709552f,39,53),(0x2589ef4cdbf55220bd31,39,56),(0x5ec73a7f9612ed5ea3dc,40,52),(0x5ff2d5d5d007948c8745,40,55),(0x473a9111a2189fe3bb37,42,43),(0x8fc40f661f7aad7aec23,42,52),(0x43a6e7394906f48e1af3,42,56),(0x9cb165a23f27c8bd75c4,49,49),(0x3266789f7f51601c9814f,52,52),(0x25513f43f41b66713eb2b,53,53)]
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
theorem conclusion : AffineWireTree.Solves t4948 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4948

namespace W113Vega13.C00.N4950
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4950
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4950.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x36926c5380ae153d5b55e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404012c02]⟩,⟨2,0x51d10420cb176ccf998fc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2389b0a644d616bea2668,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2798c21ee37efec65862e,0x1001010111200,[.raw 2 0x1f7757f 10 0x1390201370130012c06]⟩,⟨2,0x1a6194b063fdb0d1bbde2,0x1001010111201,[.raw 2 0x1f7757d 10 0x1390137012c06013002]⟩,⟨2,0x126bf364fc0f33307429e,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b020136012f012c020608]⟩,⟨2,0x172b41e614179389c280,0x1101210000,[.raw 2 0x3f5ddff 16 0x13502013802370134012c020c020b0c]⟩,⟨2,0x244ef79126de9a6a5f180,0x110101000120,[.raw 2 0x35ddfdf 23 0x13002143819370a360534052b021d02190218040d0f13]⟩,⟨2,0x261a193f2bbd6cfe4de3a,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d0205380a370a360534052b021d02190218040d0f13]⟩,⟨2,0x1d81db0eebed1729761e0,0x1110010201111,[.raw 2 0x15f7f55 16 0x13802370134012c020c020b0c013502]⟩,⟨2,0x1b16cd04e36eb1cbb52c,0x1011011200011,[.raw 2 0x1d75ff5 12 0x136012f012c020608012b02]⟩,⟨2,0xced5b0cdb76ca383f78,0x101101211001,[.raw 2 0x375dd7d 21 0x531052c052b0221021c021704120f0f0134020c04]⟩,⟨2,0x3e6bd1a86d9ec5fe8cde4,0x1010200110,[.raw 2 0x3f77fd7 32 0x13102053723362830232f06283c24018c232c2102190e120210018c0c019119]⟩,⟨2,0x39fcf26ae877d78e3f0c,0x1010201110,[.raw 2 0x3f77f57 33 0x1380137013106503719360a3505345f30052f0a2b042814245023021d1a0d5019]⟩,⟨2,0x25fdd2e97b172fa7d63c8,0x111021000011,[.raw 2 0x357dff5 8 0x12c020139022404]⟩,⟨2,0xbc243dc734c5b308fc76,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4950.length) := [(0x128e8a1b02b077d733e80,0,40),(0x2dd4b51f90715712021290,3,33),(0x64d8145f75050c907e604,3,38),(0xb2a4209300386f5e5ea4,13,13),(0x966a13da39d1ac84ec4c,13,29),(0x5eeb920db87c739b313d4,13,47),(0x20357eb1421750e226b3a,13,50),(0x4c6963ed84f9d1125d46c,13,54),(0x692b88bde095e36dfb37c,13,56),(0xd448d7892afc41f41384,14,14),(0x5c53fc3fd2396eabd6c0,14,40),(0x2168db73182cc6a1f80fe,14,45),(0x9bcb0c259e9e66970c052,14,48),(0x3142cbdd9c77e897abcd2,14,51),(0xae6b426efe0876b1bdc8c,14,54),(0x3ce196be86ffe483756b8,15,43),(0x4e2f6469cacc42a79e5da,15,55),(0x5b4cb6b42e680a3d4768,16,43),(0x90dc7b836d7d743735dec,20,43),(0x481af3216cc59c810e73c,22,31),(0xb783f56ccb49d1d483d5c,22,36),(0x160ee9be6b9f5f88b20c4,23,53),(0x13e9737a724c8d85d65d0,24,24),(0x2606365668d4065ca4a08,24,53),(0x25a0acd3cc8c296002a20,24,56),(0x79600eade8d0e7b6f170,25,29),(0xcccb2d9858e9bf0d1436c,25,47),(0x7d478e8d54182606ae64,25,54),(0x974759b4ded091d8463e6,25,56),(0x1e3c608598757ba111dda,26,56),(0x2a37843e89b9abcb6b5a6,27,56),(0x1b63fdb5e3c2f668ad88,28,36),(0x1c966ef809f561996aa72,28,51),(0x683cf6f25bd3a7b19cc4,29,31),(0x12ecef78899851396fd178,29,36),(0x3560007ec717b833436a0,29,52),(0x89efc09e11f3710b11b8e,29,56),(0x5e577bfb98f1fb0f895d6,29,57),(0x33f83bd1030d65600808,31,40),(0xb00552974312823098f1a,31,45),(0xe5f34ebf548e8b30a62c6,31,51),(0xefd0945d48a39042008e0,32,43),(0x8f5fe0b881cc22e71d958,33,43),(0x1a93590cf0f68140df9eec,33,54),(0x1f1933e17843d23fb2e38,33,56),(0x16f7fe575471bf28702756,36,53),(0x220c21f9aab07c8419a,38,43),(0x11767328490a2e461292c,38,56),(0x1dd10470cd25121d9b48,39,48),(0x357c2a17960ebbdbc15,39,51),(0x1aa1d32d5c499190dc99,39,55),(0x7a1979905f5493ee7b47,40,49),(0xeb6cfd025d4911291313,40,50),(0xefa99f600544dd92a3e,40,52),(0x5a8035d607acdae40e10,40,53),(0x98bd2a2431472c075b45,40,55),(0x10b8038a3ea3ca99741c,40,57),(0x111364839beb559a1d677,41,55),(0x239183649983dc5bf51d,42,43),(0xf8efa2b37507db8c518a,42,55),(0x3dace94fc9bfb59f08fd2,43,52),(0x18536c8297fbff5a38447c,45,49),(0x19a30cc0ab5a219fb7982d,45,51),(0x3cfcdbd253be0b5cfa63e,46,53),(0x176bb561969a40ce271aa3,47,47),(0xb702ca5467b812497f3dd,47,52),(0x297c7a7af6f088cec3a96d,47,57),(0xafa26a005794fd56b299c,49,51),(0x2e6b7ff85ab41da0ff0963,49,54),(0x7f9e9f66b5fe81bde1ed9,51,51),(0xf83e9be74549f32fc797c,51,53),(0xcfc1af90b3874cef3e4ab,52,54),(0x92f5c9bd0237f4396f32f,52,56),(0x163c616b98ba61079c5c95,53,53),(0x42023cd33deab5703d05c,53,54),(0x671caf1e9ec7b7f15c6b04,54,57)]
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
theorem conclusion : AffineWireTree.Solves t4950 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4950

namespace W113Vega13.C00.N4951
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4951
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4951.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x39dba102105f2112e,0x200100111100,[.raw 2 0x3fdf55f 34 0x12b0203a93902c53803a93611280827281f2816281202d40e02a20d058a0c0eec17]⟩,⟨2,0x1ce4caeae73850b0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x9badc9305552b06e,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b020196394b384b2f322e03290628012746193c165a1503c215]⟩,⟨2,0x262dbfb4c37cc302,0x110201000110,[.raw 2 0x35fdfd7 25 0x130020a390a380f3705360532052c052b06180217020d0f15]⟩,⟨2,0x1709346cc53bdd0ba,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d0205380a370a360534052b021d02190218040d0f13]⟩,⟨2,0xd4d322be5cfd4e6e,0x1001010100120,[.raw 2 0x1f777df 27 0x131020c040a3919381e3705350534052b0a240221021d060d1415]⟩,⟨2,0x6cd2849d3e984690,0x1001010101120,[.raw 2 0x1f7775f 31 0x13801370131020c080a3905380a3705350534052b0a240221021d060d1415]⟩,⟨2,0x262a8892f6c47176,0x1001210111001,[.raw 2 0x1f7757d 25 0xa390a380f3705360532052c052b06180217020d0f15013002]⟩,⟨2,0xbddee1b645f9fc84,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0xfae4b5022b59741a,0x1211011000011,[.raw 2 0x1d75ff5 34 0x3a93902c53803a93611280827281f2816281202d40e02a20d058a0c0eec17012b02]⟩,⟨2,0xfbd3ce52fda292cc,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x3e2650ed469f859c,0x110201001011,[.raw 2 0x35fdf75 21 0x13901380137060533052b021d02190418020e0a0d]⟩,⟨2,0x324b3a895c7ef480,0x1011010200011,[.raw 2 0x1d77ff5 34 0x1e1393238048d367d3402933201af2f03280727321d7816320d06eb17012b020604]⟩,⟨2,0x46fdb376dbc558c4,0x1110010200111,[.raw 2 0x15f7fd5 27 0xa39053714360534052b14230421080f080e191301380137013506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4951.length) := [(0x2824be7282d77df64,3,26),(0x297fa306daf2f84ec,3,38),(0x1c937c3d88c5fbd44,6,22),(0xacac8c0edc3c4cce0,12,33),(0x1790d3fe7bd8c7d5c,13,13),(0x24a4e1934fe887f48,13,47),(0x1a0c2083033ebbc8c,13,50),(0x15605ea4159f27fec,13,54),(0x2f60a205e224d2058,13,56),(0xc44a86cf70391ef0,14,14),(0x12b169504a11c8cc0,14,18),(0x245090c3b4f04ff38,14,24),(0xf77d19bdee7c46ac,14,31),(0x11121ee130d7d662,14,39),(0x24c6d17f03f7bdd8,14,46),(0x36252827093ab354a,14,51),(0x23f93f615a6fa8a16,14,54),(0x4b63a6a16bc372c42,14,57),(0x75368420ec310cbc,16,24),(0xed5953416403648,20,43),(0x78de5df4950a7c44,20,52),(0xba514704d701f174,20,56),(0x1d98179932266c2a,21,55),(0x1403a78ddfb878d18,21,56),(0x150369e366078acf0,22,31),(0x10462d9eb468e443c,22,43),(0x3996860ffd42740d6,22,52),(0x34ee0c4be431b1ebe,22,55),(0x140aa77cc61a1784,22,56),(0x1d8d0308d504cbeaa,23,50),(0x71cd430acce7cabc,24,32),(0x44c1769b3fe1d74,24,38),(0x3d79d58b303182f4,24,39),(0x56198afdd05067c4,24,40),(0x61dcfa3e902ce130,24,43),(0x11bf7082e3ce88f88,24,47),(0x300346d394bd5cfae,24,51),(0x6d5b3570634ff16b4,24,57),(0x3c6fa741429d43b60,25,47),(0x217d37b6f85c38bee,25,53),(0x4a39bee74263c92aa,26,43),(0x2a208d13a7ced1d2e,26,55),(0x16ee7a8c5164d00b8,28,52),(0x3a74056ad809c62a,28,55),(0x27e825ffc6107ce,30,55),(0x1e37d3a0a14ea1db0,31,57),(0x8b0c339b8f87d332e,32,43),(0xab1c28bcc53534d8,32,47),(0x2a1a3eec9d5f8b3c8,32,49),(0x42c25c7c1f2e4b34a,32,51),(0xf163d8cbdb244ffc,32,52),(0x1ee5633d2b4fb1836,32,53),(0x44dd9852c5f2e31a,32,54),(0x526169295033a522a,32,55),(0x9982074e3893932be,32,57),(0x1abbeb5515fd3328c,33,36),(0x324931f84f2c730c,33,40),(0x1fb567f4ce8aa39a,33,47),(0xb104778f3e0ef66e,33,51),(0x2b9f4f7b03bc058c0,33,54),(0x1a3c40be1a804a93a,33,55),(0x8a254ab3651c5cb96,33,56),(0x9e28174ba25f74c54,33,57),(0x19f31f27b7633458,38,49),(0x4fec98c0c98cb301,38,56),(0x1069de2052979b61,39,43),(0x597c54560e3be06e,39,55),(0x55684be624eaf83,40,50),(0x89e310139c72c68,40,52),(0x3ecc9bdd9d34d29a,40,53),(0x7cb86f0c6f0f959,42,55),(0xcc82b5922e26a7ad,43,43),(0x69adc2f06711fc21d,46,49),(0x30dfe35fd82c48d70,46,53),(0x2a8d018110359db0,47,52),(0x199f52fe9516821cb,52,52),(0x1fb4df60366586001,53,53)]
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
theorem conclusion : AffineWireTree.Solves t4951 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4951

namespace W113Vega13.C00.N4953
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4953
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4953.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xb00ae9605b619212,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2203ec71416ba686e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xe8cc2e696fdbe482,0x1001010111200,[.raw 2 0x1f7757f 8 0x138020130020004]⟩,⟨2,0xf0b2f14be6e3aaf8,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020136020a020606]⟩,⟨2,0x246534f0f3248c52c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404012c02]⟩,⟨2,0x15845458b713ac81c,0x1001010111201,[.raw 2 0x1f7757d 8 0x138020004013002]⟩,⟨2,0xa246e8afb61f09d2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x9d5944a05324f1ba,0x110101000120,[.raw 2 0x35ddfdf 10 0x1300201360204020306]⟩,⟨2,0x1c688ffcdb93e0aac,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020136020404]⟩,⟨2,0xc6b4ad37680b67c4,0x111021000011,[.raw 2 0x357dff5 8 0x12c020138022404]⟩,⟨2,0xf7ab7a27614c8ce6,0x1110010201111,[.raw 2 0x15f7f55 14 0x134020c020b020302000a013502]⟩,⟨2,0x22b72c506dbce03e6,0x1010200110,[.raw 2 0x3f77fd7 33 0x131023c363c30412f0a2801822401fa234c2102151c120210020d01f00c01ff19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4953.length) := [(0x28fdec534d284d964,0,14),(0x1e5139bd65bdf77e0,0,40),(0x37c79b3f4a3b5c5be8,0,51),(0x631a03c472db3bd06,0,54),(0xee7de2defb423f54,3,20),(0x621305066d0a57308,3,24),(0xa607a553f82c74fec,3,27),(0x41eba63641c9a6044,3,29),(0x29ade027b8e14bba80,3,33),(0x41ec98738a5877aac,3,38),(0x15819b135fe65f8292,3,52),(0x364ebdae1d2ba89d8,9,31),(0xb25a5ce536215e7a8,9,36),(0x7d4b82288322e600,12,24),(0xfa6ba1b3bd763bd4,12,53),(0xc46553aa43b607964,12,56),(0xe07d93f3fdce641c,13,29),(0x39822d3559cc13486,13,47),(0x207aedb1d22ac008,13,50),(0xe9a54cd975a9c19c,14,14),(0x28f98c3e23749ebc2,14,45),(0xeb872474a7e12a40,14,48),(0x9ec638d72037b87a,14,51),(0x4a4f4bf1d2ab56b3a,14,54),(0x89ecbfe3cf29af24,16,43),(0x1e1d5d3ff5da1d99a,17,43),(0xc2af42db167d4ac4,22,31),(0x5583086be4129d5ec,22,36),(0x273d8772e47bc76aa,22,43),(0x83a045e93d1fe36c,24,24),(0x216971858aae88224,24,43),(0x265816c27a3fee0,24,45),(0xf96370800879b778,24,51),(0x1b958f34c72b01b6e,24,53),(0x69e2f52af56f600dc,25,47),(0x111ee5547042584b4,25,54),(0x13b8c328ec7dd0cc4,25,55),(0x23dbb42413a8eb206,26,54),(0x7be2d811721947e4,29,35),(0x3f0ed187a771744b8,29,36),(0xcd2dd6b5a6b670aa,29,52),(0x2a6d35cc085faa144,29,56),(0x451984f719cf49b24,31,48),(0x277eb8bd2f6d55b14,31,51),(0x1003923d97781bf10,31,54),(0x2bcccbd35f4b6d1ea,32,43),(0x7563e6179d4f176a6,33,43),(0xac7deed827fd00e8,33,47),(0xe68304881a5bd1e0e,33,54),(0x82581b477e20a38,33,55),(0xaca61d420abc99cc2,36,47),(0x9d024ffec108a5e1c,36,53),(0x1c4649d4e31e7d,40,40),(0x116255ad34a05064,40,50),(0x1300f5f730ba977c,40,53),(0x8f35005a9991595c,40,56),(0x33866bb8e8c642a8,42,43),(0x7ee4e165e3fb04f26,43,43),(0x9bd63199436327e82,43,47),(0x1b6a436683eb96327,43,48),(0x568eb3586421b51b9,43,51),(0x244813473cab80945,43,52),(0x78fdb9b917817409,45,48),(0x8f960c0eb92471700,45,49),(0x1bdbe657194e0781da,45,51),(0x253d9a747eeff6290,46,53),(0x6b086579e38c6dcf0,47,47),(0x389b8fc21a5eb0bff,47,52),(0x16d542eb9d8582eb54,47,56),(0x4d99ac27da7b338b3,49,51),(0x1324d5ebd1d0f6b9b3,49,54),(0x3634beba5d72ef6bf,50,50),(0x90cb98df45cd50c70,51,51),(0x8986d50c0b9d43e14,51,53),(0x1a0bc32745f78e24,52,54),(0x571bb09b7e367d0f0,52,55),(0xc3da4a1c151c2d2c7,53,53),(0x1c6552a0c6eea6ae8,53,55),(0x338a3a59e76194fcd3,54,56),(0xb9bfcbc33fdf64631,55,56)]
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
theorem conclusion : AffineWireTree.Solves t4953 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4953

namespace W113Vega13.C00.N4954
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4954
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4954.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1817655c20ec820,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b02053805371936142d01280c0e0a0d0a0c0a033c13]⟩,⟨2,0x2fdf4bd24f8a4e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x6d40625a875e62,0x1001210110100,[.raw 2 0x1f775df 19 0x533052b021d02190418020e0a0d0138020304]⟩,⟨2,0x8f7a97f5d9ac2c,0x100100211100,[.raw 2 0x37dfd5f 36 0x12b0203a93801af37193401c82f13280b270a210a1d028e1901b41601b4150a0d08e519]⟩,⟨2,0x6a646f289250ec,0x110201000110,[.raw 2 0x35fdfd7 23 0x130020a3805360532052b06180217020d14030a000f13]⟩,⟨2,0x7b91a78c67b876,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020136020404]⟩,⟨2,0x3cadbb3ebb1d7c,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c0401380204020306]⟩,⟨2,0x3ae7011dbe5b4a,0x110101011021,[.raw 2 0x35ddd7d 12 0x13802040203060131020c04]⟩,⟨2,0xbb3e6ee35fb304,0x1211011000011,[.raw 2 0x1d75ff5 23 0x53805371936142d01280c0e0a0d0a0c0a033c13012b02]⟩,⟨2,0x5edb720fccea6a,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x2a9996c36863b4,0x110201001011,[.raw 2 0x35fdf75 19 0x1380203040533052b021d02190418020e0a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4954.length) := [(0x3db82f57b5ad48,0,14),(0x58d78ffda885de8,0,35),(0x1e8c8b0323aac06,0,43),(0x63b026d0df3dc8a,2,51),(0x2795be49d01668a,2,54),(0x1e4972ebd390d64,3,13),(0x44a3488a6e86af0,3,14),(0x7757a5d9454518,3,24),(0x6a96aa73da93a40,3,32),(0xc762a6eba60d940,3,33),(0x533f9b0c43829c4,3,50),(0x4d1abfe9f32bc0,3,51),(0x58b8153a401e834,6,22),(0x144f5e940ec9504,6,29),(0x1999a754d2c0126,6,47),(0x42f8aafc90863bc,6,53),(0x33f6e9632b73e2c,6,55),(0x87ece55661ef828,6,56),(0x1e6062fbeb14a28,12,14),(0x21c119a81d14264,12,24),(0x54f3e48497f8004,12,33),(0x3a944f025cd4874,12,50),(0x97cd26bb9ed5d4,13,13),(0x210367002d154,13,40),(0x11dc4d46f04589a,13,55),(0x4ba63d4b9b0fa8,14,14),(0x1b2bd0c6d6d700,14,22),(0x1121af13e852f48,14,24),(0x8de99b50da4ac4,14,31),(0x739a8fdcfdc79c,14,51),(0x89c14d3238440e,14,54),(0x20af09a4b0bf468,14,56),(0x877f2d89402810,18,24),(0x12b3cd692c47b8,18,33),(0x6ba0d5a40de3bc,22,24),(0x1fd029aaa9a313e,22,52),(0xe790cc15fcd870,23,35),(0x504ef57e53220e,23,43),(0x16c9eb8a7d9d69c,23,50),(0xd4ec0121b24484,23,55),(0x4aed51594d4f1e,24,40),(0x63d30e23c8770d4,24,45),(0x5f14966effaf28,24,51),(0xaab52205fa549c,24,56),(0x1c5f955b485f366,25,47),(0x26bb7d3d3f79b4,25,50),(0x22a219b52e4ead6,25,53),(0x125b64603c6cc,26,35),(0x2351c8861188dd6,26,43),(0x67a827d4e687f8,26,47),(0x28f0040a2c2b0e,26,51),(0xd8cdce9e737594,31,47),(0xb9d5768d91cfa6,31,49),(0x58086f6bed64e,31,55),(0x476f61284957722,32,43),(0xb62e63dffc41a8,32,47),(0x6d2f63f52bfca0,32,49),(0x52214337485ac4,32,52),(0xd80349b1abfe56,32,53),(0x57874875ab2d26a,32,56),(0x21c148ecaf0a830,33,35),(0x1de18213331cbe,33,40),(0x1bca2880a54cc82,33,54),(0x153f9918efa3f48,33,55),(0x711571f2b20cd26,33,56),(0x18cbacc4473d6c0,35,47),(0x1d9aff21fd153d4,43,47),(0x24bcab6940196fa,43,52),(0x44b904ce41b6aa,43,53),(0xd953d0e650bff1,45,52),(0xbaee02d84fdb41,47,52),(0x79c18f24e98173,51,52),(0x3f286b3b0501cd,52,52),(0x1745b1cbe9063c4,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x338f87cebe9cf4,![4,3,0,0,0,-3,1,-3,0,-3,2,4,-3]),(0x41fe251a077108,![3,-3,2,0,-4,2,0,1,2,-1,1,-1,-1]),(0x17fd6e13df4bc,![2,15,30,0,-18,3,9,-9,-14,9,-40,14,9])]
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
theorem conclusion : AffineWireTree.Solves t4954 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4954

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve4954 : AffineWireTree.Solves t4954 goal := N4954.conclusion
theorem solve4953 : AffineWireTree.Solves t4953 goal := N4953.conclusion
theorem solve4952 : AffineWireTree.Solves t4952 goal := AffineWireTree.combine t4952 l4952 goal solve4953 solve4954
theorem solve4951 : AffineWireTree.Solves t4951 goal := N4951.conclusion
theorem solve4950 : AffineWireTree.Solves t4950 goal := N4950.conclusion
theorem solve4949 : AffineWireTree.Solves t4949 goal := AffineWireTree.combine t4949 l4949 goal solve4950 solve4951
theorem solve4948 : AffineWireTree.Solves t4948 goal := N4948.conclusion
theorem solve4947 : AffineWireTree.Solves t4947 goal := N4947.conclusion
theorem solve4946 : AffineWireTree.Solves t4946 goal := N4946.conclusion
theorem solve4945 : AffineWireTree.Solves t4945 goal := N4945.conclusion
theorem solve4944 : AffineWireTree.Solves t4944 goal := AffineWireTree.combine t4944 l4944 goal solve4945 solve4946
theorem solve4943 : AffineWireTree.Solves t4943 goal := AffineWireTree.combine t4943 l4943 goal solve4944 solve4947
theorem solve4942 : AffineWireTree.Solves t4942 goal := N4942.conclusion
theorem solve4941 : AffineWireTree.Solves t4941 goal := AffineWireTree.combine t4941 l4941 goal solve4942 solve4943
theorem solve4940 : AffineWireTree.Solves t4940 goal := AffineWireTree.combine t4940 l4940 goal solve4941 solve4948
theorem solve4939 : AffineWireTree.Solves t4939 goal := AffineWireTree.combine t4939 l4939 goal solve4940 solve4949
theorem solve4938 : AffineWireTree.Solves t4938 goal := AffineWireTree.combine t4938 l4938 goal solve4939 solve4952
theorem solve4937 : AffineWireTree.Solves t4937 goal := N4937.conclusion
theorem solve4936 : AffineWireTree.Solves t4936 goal := N4936.conclusion
theorem solve4935 : AffineWireTree.Solves t4935 goal := AffineWireTree.combine t4935 l4935 goal solve4936 solve4937
theorem solve4934 : AffineWireTree.Solves t4934 goal := N4934.conclusion
theorem solve4933 : AffineWireTree.Solves t4933 goal := N4933.conclusion
theorem solve4932 : AffineWireTree.Solves t4932 goal := N4932.conclusion
theorem solve4931 : AffineWireTree.Solves t4931 goal := AffineWireTree.combine t4931 l4931 goal solve4932 solve4933
theorem solve4930 : AffineWireTree.Solves t4930 goal := AffineWireTree.combine t4930 l4930 goal solve4931 solve4934
theorem solve4929 : AffineWireTree.Solves t4929 goal := AffineWireTree.combine t4929 l4929 goal solve4930 solve4935
theorem solve4928 : AffineWireTree.Solves t4928 goal := N4928.conclusion
theorem solve4927 : AffineWireTree.Solves t4927 goal := N4927.conclusion
theorem solve4926 : AffineWireTree.Solves t4926 goal := N4926.conclusion
theorem solve4925 : AffineWireTree.Solves t4925 goal := AffineWireTree.combine t4925 l4925 goal solve4926 solve4927
theorem solve4924 : AffineWireTree.Solves t4924 goal := N4924.conclusion
theorem solve4923 : AffineWireTree.Solves t4923 goal := AffineWireTree.combine t4923 l4923 goal solve4924 solve4925
theorem solve4922 : AffineWireTree.Solves t4922 goal := AffineWireTree.combine t4922 l4922 goal solve4923 solve4928
theorem solve4921 : AffineWireTree.Solves t4921 goal := AffineWireTree.combine t4921 l4921 goal solve4922 solve4929
theorem solve4920 : AffineWireTree.Solves t4920 goal := N4920.conclusion
theorem solve4919 : AffineWireTree.Solves t4919 goal := N4919.conclusion
theorem solve4918 : AffineWireTree.Solves t4918 goal := N4918.conclusion
theorem solve4917 : AffineWireTree.Solves t4917 goal := N4917.conclusion
theorem solve4916 : AffineWireTree.Solves t4916 goal := AffineWireTree.combine t4916 l4916 goal solve4917 solve4918
theorem solve4915 : AffineWireTree.Solves t4915 goal := AffineWireTree.combine t4915 l4915 goal solve4916 solve4919
theorem solve4914 : AffineWireTree.Solves t4914 goal := AffineWireTree.combine t4914 l4914 goal solve4915 solve4920
theorem solve4913 : AffineWireTree.Solves t4913 goal := N4913.conclusion
theorem solve4912 : AffineWireTree.Solves t4912 goal := AffineWireTree.combine t4912 l4912 goal solve4913 solve4914
theorem solve4911 : AffineWireTree.Solves t4911 goal := N4911.conclusion
theorem solve4910 : AffineWireTree.Solves t4910 goal := AffineWireTree.combine t4910 l4910 goal solve4911 solve4912
theorem solve4909 : AffineWireTree.Solves t4909 goal := AffineWireTree.combine t4909 l4909 goal solve4910 solve4921
theorem solve4908 : AffineWireTree.Solves t4908 goal := AffineWireTree.combine t4908 l4908 goal solve4909 solve4938
theorem solve4907 : AffineWireTree.Solves t4907 goal := N4907.conclusion
theorem solve4906 : AffineWireTree.Solves t4906 goal := N4906.conclusion
theorem solve4905 : AffineWireTree.Solves t4905 goal := AffineWireTree.combine t4905 l4905 goal solve4906 solve4907
theorem solve4904 : AffineWireTree.Solves t4904 goal := N4904.conclusion
theorem solve4903 : AffineWireTree.Solves t4903 goal := AffineWireTree.combine t4903 l4903 goal solve4904 solve4905
theorem solve4902 : AffineWireTree.Solves t4902 goal := N4902.conclusion
theorem solve4901 : AffineWireTree.Solves t4901 goal := AffineWireTree.combine t4901 l4901 goal solve4902 solve4903
theorem solve4900 : AffineWireTree.Solves t4900 goal := N4900.conclusion
theorem solve4899 : AffineWireTree.Solves t4899 goal := N4899.conclusion
theorem solve4898 : AffineWireTree.Solves t4898 goal := AffineWireTree.combine t4898 l4898 goal solve4899 solve4900
theorem solve4897 : AffineWireTree.Solves t4897 goal := N4897.conclusion
theorem solve4896 : AffineWireTree.Solves t4896 goal := N4896.conclusion
theorem solve4895 : AffineWireTree.Solves t4895 goal := AffineWireTree.combine t4895 l4895 goal solve4896 solve4897
theorem solve4894 : AffineWireTree.Solves t4894 goal := AffineWireTree.combine t4894 l4894 goal solve4895 solve4898
theorem solve4893 : AffineWireTree.Solves t4893 goal := N4893.conclusion
theorem solve4892 : AffineWireTree.Solves t4892 goal := N4892.conclusion
theorem solve4891 : AffineWireTree.Solves t4891 goal := AffineWireTree.combine t4891 l4891 goal solve4892 solve4893
theorem solve4890 : AffineWireTree.Solves t4890 goal := N4890.conclusion
theorem solve4889 : AffineWireTree.Solves t4889 goal := N4889.conclusion
theorem solve4888 : AffineWireTree.Solves t4888 goal := AffineWireTree.combine t4888 l4888 goal solve4889 solve4890
theorem solve4887 : AffineWireTree.Solves t4887 goal := AffineWireTree.combine t4887 l4887 goal solve4888 solve4891
theorem solve4886 : AffineWireTree.Solves t4886 goal := N4886.conclusion
theorem solve4885 : AffineWireTree.Solves t4885 goal := N4885.conclusion
theorem solve4884 : AffineWireTree.Solves t4884 goal := N4884.conclusion
theorem solve4883 : AffineWireTree.Solves t4883 goal := AffineWireTree.combine t4883 l4883 goal solve4884 solve4885
theorem solve4882 : AffineWireTree.Solves t4882 goal := N4882.conclusion
theorem solve4881 : AffineWireTree.Solves t4881 goal := AffineWireTree.combine t4881 l4881 goal solve4882 solve4883
theorem solve4880 : AffineWireTree.Solves t4880 goal := AffineWireTree.combine t4880 l4880 goal solve4881 solve4886
theorem solve4879 : AffineWireTree.Solves t4879 goal := N4879.conclusion
theorem solve4878 : AffineWireTree.Solves t4878 goal := N4878.conclusion
theorem solve4877 : AffineWireTree.Solves t4877 goal := AffineWireTree.combine t4877 l4877 goal solve4878 solve4879
theorem solve4876 : AffineWireTree.Solves t4876 goal := AffineWireTree.combine t4876 l4876 goal solve4877 solve4880
theorem solve4875 : AffineWireTree.Solves t4875 goal := AffineWireTree.combine t4875 l4875 goal solve4876 solve4887
theorem solve4874 : AffineWireTree.Solves t4874 goal := AffineWireTree.combine t4874 l4874 goal solve4875 solve4894
theorem solve4873 : AffineWireTree.Solves t4873 goal := AffineWireTree.combine t4873 l4873 goal solve4874 solve4901
theorem solve4872 : AffineWireTree.Solves t4872 goal := N4872.conclusion
theorem solve4871 : AffineWireTree.Solves t4871 goal := N4871.conclusion
theorem solve4870 : AffineWireTree.Solves t4870 goal := N4870.conclusion
theorem solve4869 : AffineWireTree.Solves t4869 goal := AffineWireTree.combine t4869 l4869 goal solve4870 solve4871
theorem solve4868 : AffineWireTree.Solves t4868 goal := N4868.conclusion
theorem solve4867 : AffineWireTree.Solves t4867 goal := N4867.conclusion
theorem solve4866 : AffineWireTree.Solves t4866 goal := N4866.conclusion
theorem solve4865 : AffineWireTree.Solves t4865 goal := AffineWireTree.combine t4865 l4865 goal solve4866 solve4867
theorem solve4864 : AffineWireTree.Solves t4864 goal := N4864.conclusion
theorem solve4863 : AffineWireTree.Solves t4863 goal := N4863.conclusion
theorem solve4862 : AffineWireTree.Solves t4862 goal := AffineWireTree.combine t4862 l4862 goal solve4863 solve4864
theorem solve4861 : AffineWireTree.Solves t4861 goal := AffineWireTree.combine t4861 l4861 goal solve4862 solve4865
theorem solve4860 : AffineWireTree.Solves t4860 goal := AffineWireTree.combine t4860 l4860 goal solve4861 solve4868
theorem solve4859 : AffineWireTree.Solves t4859 goal := AffineWireTree.combine t4859 l4859 goal solve4860 solve4869
theorem solve4858 : AffineWireTree.Solves t4858 goal := AffineWireTree.combine t4858 l4858 goal solve4859 solve4872
theorem solve4857 : AffineWireTree.Solves t4857 goal := AffineWireTree.combine t4857 l4857 goal solve4858 solve4873
theorem solve4856 : AffineWireTree.Solves t4856 goal := AffineWireTree.combine t4856 l4856 goal solve4857 solve4908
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
    have v4855 : Valid t4855 x := by
      refine push_valid 38 t4801 ⟨negLinear l4801, true⟩ x v4801 ?_
      change 0 < evalLinear (negLinear l4801) x
      rw [evalLinear_neg, e4801]
      exact neg_pos.mpr (hneg 2651 (by decide))
    have e4855 : evalLinear l4855 x = signedMass w 1190 := eval_mask w 1190 l4855 (by decide +kernel)
    have v4856 : Valid t4856 x := by
      refine push_valid 38 t4855 ⟨l4855, false⟩ x v4855 ?_
      change 0 ≤ evalLinear l4855 x
      rw [e4855]
      exact hpos 1190 (by decide)
    exact solve4856 x (fun j => hw.nonneg _) (weights_mass w hw) v4856
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
