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
def t4955 := AffineClosure.negative t4855 l4855
def l4955 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t4956 := AffineClosure.positive t4955 l4955
def l4956 : Linear 13 := ![1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t4957 := AffineClosure.positive t4956 l4956
def l4957 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4958 := AffineClosure.positive t4957 l4957
def t4959 := AffineClosure.negative t4957 l4957
def t4960 := AffineClosure.negative t4956 l4956
def l4960 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4961 := AffineClosure.positive t4960 l4960
def l4961 : Linear 13 := ![1,1,1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t4962 := AffineClosure.positive t4961 l4961
def l4962 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t4963 := AffineClosure.positive t4962 l4962
def l4963 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t4964 := AffineClosure.positive t4963 l4963
def t4965 := AffineClosure.negative t4963 l4963
def t4966 := AffineClosure.negative t4962 l4962
def l4966 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4967 := AffineClosure.positive t4966 l4966
def t4968 := AffineClosure.negative t4966 l4966
def t4969 := AffineClosure.negative t4961 l4961
def t4970 := AffineClosure.negative t4960 l4960
def l4970 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t4971 := AffineClosure.positive t4970 l4970
def l4971 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t4972 := AffineClosure.positive t4971 l4971
def l4972 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4973 := AffineClosure.positive t4972 l4972
def t4974 := AffineClosure.negative t4972 l4972
def t4975 := AffineClosure.negative t4971 l4971
def l4975 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t4976 := AffineClosure.positive t4975 l4975
def l4976 : Linear 13 := ![-1,-1,1,1,1,1,1,1,-1,1,-1,-1,1]
def t4977 := AffineClosure.positive t4976 l4976
def t4978 := AffineClosure.negative t4976 l4976
def t4979 := AffineClosure.negative t4975 l4975
def t4980 := AffineClosure.negative t4970 l4970
def l4980 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4981 := AffineClosure.positive t4980 l4980
def t4982 := AffineClosure.negative t4980 l4980
def l4982 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t4983 := AffineClosure.positive t4982 l4982
def t4984 := AffineClosure.negative t4982 l4982
def l4984 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4985 := AffineClosure.positive t4984 l4984
def t4986 := AffineClosure.negative t4984 l4984
def t4987 := AffineClosure.negative t4955 l4955
def l4987 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t4988 := AffineClosure.positive t4987 l4987
def l4988 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4989 := AffineClosure.positive t4988 l4988
def t4990 := AffineClosure.negative t4988 l4988
def t4991 := AffineClosure.negative t4987 l4987
end W113Vega13.C00

namespace W113Vega13.C00.N4958
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4958
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4958.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2821dbaf18fa6eebd90,0x1020110101100,[.raw 2 0x1fd775f 8 0x133020304013502]⟩,⟨2,0x7bc39b15449376d1960,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x29b8084edf1259d5a4,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1340131012f06012c02]⟩,⟨2,0x10ead3ae4ab152045f8,0x110101010021,[.raw 2 0x35dddfd 12 0x1350224040131020c020306]⟩,⟨2,0xfaa81dffe396a38f58,0x110101011021,[.raw 2 0x35ddd7d 12 0x13502240203060131020c04]⟩,⟨2,0x887e10b7d20bcd21c0c,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c0401350224020306]⟩,⟨2,0x37356dbb7cf101ee34,0x1001010101120,[.raw 2 0x1f7775f 12 0x131020c0203060135022404]⟩,⟨2,0x55b26eb97e66fe1df78,0x110201000110,[.raw 2 0x35fdfd7 14 0x13002013401320131022402030a]⟩,⟨2,0x17b143401233f384044,0x1001210111001,[.raw 2 0x1f7757d 14 0x13401320131022402030a013002]⟩,⟨2,0x81da9b9bf27b3eda10,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x8534e40c19b97239a0,0x101201010011,[.raw 2 0x377ddf5 14 0x135013401310224080133020304]⟩,⟨2,0x11cd432a67d2fc736e4,0x121001010011,[.raw 2 0x377ddf5 8 0x135020133020304]⟩,⟨2,0x6622f103c2a680ecc8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x6b47f6a71fc88e428c,0x101001210011,[.raw 2 0x377ddf5 27 0x5360a3505310530052c0a2b0a23021d0419041214150133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4958.length) := [(0x3998f33d479cf26b88,0,40),(0x1613227c3e7fc3547420,3,13),(0xfd14da3d6b9972ec08,3,39),(0x15356b14f7df3ce92b8,3,45),(0x1db588fc9e47f91d1cc,3,46),(0x208f551c6f3e03bbbd0,11,13),(0x3b2ff07589a2c66cc0,12,13),(0xed82683212f3fe7700,13,13),(0xe059a57a706da868e94,13,44),(0xa8c5758cbe480c3bd70,13,52),(0x2771a223016d0ee0098,14,16),(0xdfbf0e1ddb89cacfb98,14,36),(0xe27b8798740ef987fa0,14,54),(0x306f0455a7f60410694,15,54),(0x62cc6151e2102ce9a4c,16,55),(0x4d90ff607db4b8635b4,17,46),(0x150e5298eeefef41458,18,18),(0xadfefd7a436ddbebf1c,18,43),(0xab0e717aea9460e97d4,18,49),(0xa8a0048b848931f61fe,18,51),(0xf2df47a04f6699ffd98,18,54),(0x1cc5adc7e48023b8238,19,43),(0x113f950bbc775637f98,22,36),(0x28b3a5a922aeadd210,22,40),(0x7d24a87b5bc36210e7c,22,54),(0x74a5ef4256d8fb7038,23,40),(0x587524ccff377ddaf70,24,34),(0x9220b67bdfb0e64df10,24,35),(0xc0c90f007a4a02a5fc,24,40),(0xcc71a799f936ad51844,24,48),(0xccaeceb5a2feef9f8ee,24,54),(0x3d10d34781008647354,25,43),(0xb6ad19352e23085bac,26,43),(0x17b4ea5560bbbafa810,27,36),(0x88c0f8b2e7d2cf80474,28,49),(0x3c0a20938c1c9edd234,29,49),(0x38232ad9e686f0d171e,29,51),(0xbe3aecfda7c31669888,29,52),(0x2e1eb6de3086d5c858c,29,55),(0x1ecf428550dd67c7b0,33,52),(0x35bc4d45bffd840de410,34,49),(0x3767d4383f02361f77b4,34,51),(0x5c7b55bc464f6924d5cc,34,55),(0x19a398655f9f899cfd04,35,43),(0xcadb018217fc2927364,35,46),(0x2dda5332feccaa73c22a,35,51),(0x40422bd85b7884d1b404,36,55),(0x71235f5a3051e174d2,38,54),(0x7767705361f612944,39,46),(0xcd30f840c5e033d62c,40,47),(0x22d27089827fac510e8,40,49),(0x12decc7db23d62ca19c,40,50),(0x5e28f52751412fad1b,40,51),(0x35ebcc2c2120ccf6c02,40,52),(0x81075cdd1036857ed1,40,54),(0x24acf92506ebbdd3dfc,40,55),(0x1231bb647367c9b019,42,51),(0x3bff8b534f710d1ada0,43,43),(0x75820f679d6fcbfbd3c,43,47),(0x1966ec02d38fe59d3a20,43,54),(0x35808bb9d3307a31ab4,44,44),(0xd31561ec52ee9a21e40,45,45),(0x27e1a812f693822c99a,45,46),(0x543341159aadff03f36,45,52),(0xe86f97e8a37d9074a6a,45,55),(0x5caa84df731042972b2,46,46),(0xd64e263b4066df52b90,46,47),(0xd5ad534d795401a434c,46,49),(0x421c56c64f2aa0ff588,46,51),(0x11159f242d7d66e92d20,47,52),(0x1db4aacd2fcda5cf59d,48,51),(0x46a2e30c9f80bb45a60,49,49),(0x8ed178e82f52533c73f,49,51),(0xc5b60fac4f3f106717,50,54),(0xc5b78a0548d2430cf15,51,51),(0xc9a26d5ba29ab5dd310,51,54),(0x10622f63cb7b44753f92,52,53),(0x69edf6201843730b891,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4958 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4958

namespace W113Vega13.C00.N4959
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4959
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4959.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3ce03abf9f274824d1de9b0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x232bd812cdbad52f0523af28,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1340131012f06012c02]⟩,⟨2,0x14acbe79b8651604e4dbfc34,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x12b4643b08d89b1b9f4cd180,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c0401350224020306]⟩,⟨2,0xfef09c61ce3203bcb9dadbc,0x1001010101120,[.raw 2 0x1f7775f 12 0x131020c0203060135022404]⟩,⟨2,0x7f184f1a96c52391d68efac,0x110201000110,[.raw 2 0x35fdfd7 25 0x130020a3705340a32052b0a24021f021d0418021714031415]⟩,⟨2,0x13756b72315eb616d3c5b820,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020137020404]⟩,⟨2,0x163b507010ff76218f325c80,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x9c68acb366b0b776f52d828,0x1001010110021,[.raw 2 0x1f775fd 8 0x137020404012d02]⟩,⟨2,0x14b0ce0277f0275ea39a2dc,0x1001210110001,[.raw 2 0x1f775fd 12 0x13401320131022408012d02]⟩,⟨2,0x43fe2eefa81e51d3774bac,0x1001010111021,[.raw 2 0x1f7757d 10 0x1370204020306013002]⟩,⟨2,0x66d62f492dcbd9dd4cf9d8c,0x1011011200011,[.raw 2 0x1d75ff5 12 0x137012f012c020608012b02]⟩,⟨2,0x62b01069b8e11f13e946c14,0x110101011021,[.raw 2 0x35ddd7d 12 0x13502240203060131020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4959.length) := [(0x5357d8124e1f3aae7a856ab8,2,36),(0x148888bbc7e733baefdb54c,2,40),(0x5b7049b2f97f41d2fc385ac0,3,13),(0xfc81b10424a783f10bf1768,3,38),(0xa2a090a249832c7f81dba54,3,48),(0xa2982672ef4c51bcb30d4a40,3,51),(0x5904ba72cddcb197f4c5738,6,18),(0x449e5563a9ffd76dc355688,6,28),(0x581c8eccb74d8f8a8a9eb28,6,40),(0x1043c16e4bab76092c77bb9c,6,45),(0xbb044e7f42096daf95589400,6,47),(0x78f5e514d7603de85248af80,6,48),(0xf531c466adad876a6bbbc60,13,13),(0x21528bd895b476966298bc3c,13,50),(0x19a36bc4cf13454e2c26a950,13,53),(0x4fc89c936b18f19976d1074,13,55),(0x1652a9550615edb58d3d7008,14,36),(0x16e178b9e698309ca8ec434,14,40),(0x8e7c8e5b9654fdc79b06360,14,45),(0x12faa3929dd9b7593b5b1f38,14,46),(0x49edb11f14f336ae23b67340,14,51),(0xa159f55002edc11588c853d0,14,55),(0x1e9101d5d7a1f13f2bdf9988,18,24),(0xc97526a5fbaeb30ce5ff390,18,32),(0x4bb5c0308765d48a584a0bdc,22,54),(0x8a3eddfd0ead25b5b47cfd4,23,51),(0x441fd51ed2045a880b94b64,24,40),(0x30ba23a8515691b4aaf5c3c4,24,43),(0x483e5a50b3a9ee6c78fa2794,24,45),(0x1184e0323954ed6fb46ce650,24,46),(0x6b3e081258f2ee78f8535df8,24,47),(0x2f3dc08f4ca1dc4c0883bb94,24,48),(0x5273c006bfec754a7a04768,24,51),(0xa5e1ca460de10855f9c58bc,24,52),(0x30d320e3f1df6a3b8ed14cd8,24,54),(0xb65d6bc5f2e37a840ded7e48,24,55),(0x1b12fb5d990ab3c05b20b8,25,40),(0x3303694f9f64ae52a1fe534,25,43),(0x10a0ed47723c7df6085ccea0,25,50),(0x51326289abef539a575e9d4,25,52),(0x1cb88b5f8912d286c6c21700,25,53),(0x5afb108972e31e2c8aff2718,25,55),(0x3178993e422192c492bae7c,26,43),(0x73a2d05c2edc5b7bda7a3f0,28,32),(0xfd842ee9cf7bdec1d7c51bc,31,45),(0x157775ecf0c5d069ab753fd8,31,47),(0xa39870858ac97f250a27828,31,52),(0x5a7e48051a19743064162f8,32,36),(0x38e55a1d90dc562d6760d6bc,32,43),(0x32c205127f15acbe57b25800,32,47),(0x1c29d31b60ae50057ccbe3cc,32,48),(0x13f4e3455fdb53a088038b42,32,49),(0x2469fcf51ea8449cb5a3892c,32,51),(0x849076e89ec849d960e4a430,32,55),(0x737ebd8e5d0abcced48e714,33,43),(0x2c0fbaf9eafd37131242ec00,33,45),(0x6b4297d0ee12bb3a0de2544,33,48),(0x435fa1f6162175c5ebc46000,33,51),(0x4728a60a92e34cdc9ffb53d8,33,52),(0x2888c1f64f58e66312651dce,36,49),(0x7bf400fcc9a94fff736112d4,36,50),(0x1dfc08a48337a9439109414c,36,53),(0x290f9e060fdfe9fbb68382,38,54),(0x1ff8d17381e795f4529df55,40,49),(0x3ac4416f496eba43bb087fc,40,50),(0x2e0281a0c7da7cc2414f1643,43,49),(0x423a42360fdfdc2aec22653c,43,50),(0x8195d124c3d2382414172852,43,54),(0x353a68faa8665473a214e28a,45,54),(0x4051cb8d6bfed3d966dfc59b,46,49),(0x516a66d230c732a4d07f4f74,46,53),(0x760fc7df771562e91b622804,47,54),(0x7ad25862bd4c4cbddde32f61,49,51),(0x20adb4cb99eeb47a4b7ee590,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x19233f656aeb3ed3b7a658,![10,16,2,8,7,-40,-26,34,4,-12,36,6,10]),(0x2332678ea39c4c9097f460,![13,21,24,11,-20,-8,-1,-17,-38,-4,-21,35,40]),(0x72c0ba0ac884486465d9628,![1,0,-2,-2,0,3,-1,1,-4,0,2,-1,1]),(0xf9258f8d33b7fddcc2860,![5,-12,33,-11,-11,21,-40,4,14,-26,-11,-5,-4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4959 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4959

namespace W113Vega13.C00.N4964
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4964
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4964.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x13039102,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x78fffd1,0x110201000110,[.raw 2 0x35fdfd7 8 0x13002013a020704]⟩,⟨2,0x47de867,0x1001210111001,[.raw 2 0x1f7757d 8 0x13a020704013002]⟩,⟨2,0xb6bc029,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c0401350224020306]⟩,⟨2,0x2415ab5,0x1020110101100,[.raw 2 0x1fd775f 8 0x133020304013502]⟩,⟨2,0x19fffa8,0x1001101210000,[.raw 2 0x1f5ddff 16 0x1370136012e060139012c012b020008]⟩,⟨2,0x18d76c0,0x110110201100,[.raw 2 0x35d7f5f 16 0x133012c012b02030801370135012e06]⟩,⟨2,0x2b21b3d,0x1001200111001,[.raw 2 0x1f7f57d 8 0x13a020130020704]⟩,⟨2,0x334672c,0x121001010011,[.raw 2 0x377ddf5 8 0x135020133020304]⟩,⟨2,0x57d8c43,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201340131012f06]⟩,⟨2,0x4ab0d2,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x1370135012e060133012c012b020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4964.length) := [(0xe257a,0,0),(0x1c4071,0,1),(0x1c4699,0,2),(0x1c431e,0,3),(0x1c411c,0,4),(0x1c42df,0,5),(0x1c3d81,0,6),(0x1c48ee,0,7),(0x1c420d,0,8),(0x1c41b5,0,9),(0x1c42d1,0,10),(0x1c44e5,0,11),(0x1c4a19,0,12),(0xe2307,1,1),(0x1c3e22,1,2),(0x1c43ed,1,3),(0x1c4701,1,4),(0x1c3ec8,1,5),(0x1c4700,1,6),(0x1c426f,1,7),(0x1c4188,1,8),(0x1c42a6,1,9),(0x1c4716,1,10),(0x1c4640,1,11),(0x1c4498,1,12),(0xe2193,2,2),(0x1c433e,2,3),(0x1c457b,2,4),(0x1c43f7,2,5),(0x1c3e5e,2,6),(0x1c458d,2,7),(0x1c420a,2,8),(0x1c4a6f,2,9),(0x1c3d9c,2,10),(0x1c44d8,2,11),(0x1c41f4,2,12),(0xe2173,3,3),(0x1c42f6,3,4),(0x1c42c9,3,5),(0x1c4417,3,6),(0x1c4224,3,7),(0x1c4388,3,8),(0x1c4374,3,9),(0x1c429f,3,10),(0x1c42fb,3,11),(0x1c428d,3,12),(0x2ce5f0bf,3,13),(0x1248e670,3,14),(0x8b10d9a,3,31),(0x818d2c4d,3,36),(0xe5a6b5,3,38),(0x75c54239,3,43),(0x725f2f85,3,46),(0xa970ec09,3,51),(0x736f691e,3,56),(0xe2031,4,4),(0x1c42e0,4,5),(0x1c4615,4,6),(0x1c412e,4,7),(0x1c44e2,4,8),(0x1c3da3,4,9),(0x1c4555,4,10),(0x1c41c5,4,11),(0x1c449f,4,12),(0xe2457,5,5),(0x1c412a,5,6),(0x1c4122,5,7),(0x1c446e,5,8),(0x1c4971,5,9),(0x1c3dee,5,10),(0x1c3ea8,5,11),(0x1c3b65,5,12),(0xe2402,6,6),(0x1c4125,6,7),(0x1c4170,6,8),(0x1c40e6,6,9),(0x1c48f4,6,10),(0x1c43d2,6,11),(0x1c428e,6,12),(0x116094df,6,57),(0x56cf7172,6,58),(0xe2320,7,7),(0x1c43e3,7,8),(0x1c41fa,7,9),(0x1c41d3,7,10),(0x1c45ff,7,11),(0x1c47e5,7,12),(0xe20fd,8,8),(0x1c4636,8,9),(0x1c429a,8,10),(0x1c4304,8,11),(0x1c408e,8,12),(0xe1fc5,9,9),(0x1c40cc,9,10),(0x1c3d84,9,11),(0x1c4195,9,12),(0xe24bb,10,10),(0x1c453a,10,11),(0x1c4474,10,12),(0xe2478,11,11),(0x1c4bba,11,12),(0xe26fe,12,12),(0x2204cc61,14,36),(0xf543f73,14,57),(0x1d75ed,23,40),(0x2590d49,23,58),(0x24b659ad,24,35),(0x21d6edad,24,36),(0xbcd82e,24,40),(0x317794ef,24,44),(0xfb04158,24,46),(0x8f2af5a,24,57),(0x3fe0bf96,24,58),(0x31c1dd9,25,58),(0x1e1d017,31,43),(0x159b23d4,31,57),(0x18a13762,32,36),(0x1abdfd5a,32,43),(0xa616fc,32,45),(0x6fafcd7,32,46),(0x3d8baa4,32,48),(0x2dcfbeb,34,55),(0x8b47657,35,43),(0x2350e004,35,46),(0x7cbc4113,35,49),(0x5245d072,35,51),(0x22f5ea76,35,52),(0x3913ea1a,35,54),(0x176a489b,35,55),(0x6f09438,36,43),(0x2d51f6e0,36,49),(0x39730122,36,51),(0x884bb44a,36,54),(0x1041c496,36,55),(0x31ef2352,36,56),(0x7deb2,40,49),(0xd72e05,40,55),(0x98c863,40,56),(0x147c96be,43,45),(0x26ec2a4,43,46),(0x3c3814f5,43,49),(0x80675de,43,51),(0x5671e65e,43,55),(0x27fef9dc,43,57),(0x78176d0,44,52),(0x23b37a87,44,54),(0x3215af9c,44,56),(0x29d856fe,46,49),(0x1bd3072e,46,54),(0x43c5a85b,46,55),(0x16f9b752,46,56),(0x17f0cb8e,48,49),(0x2a2eef11,49,51),(0x9a35e39,49,57),(0xb46e01f,49,58),(0xad54cd9,51,51),(0x2215cb61,51,55),(0xc3542c4,55,57),(0x140cce3a,55,58),(0x1532ab5c,56,57),(0x462a4535,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(96459,![9,-7,8,0,2,-12,-20,28,-7,-4,-9,40,33]),(0x15910f1,![1,-4,-2,-1,1,0,-3,3,1,3,2,0,-3]),(0x66220fc,![4,1,0,-1,2,-4,1,-3,0,0,1,4,-3]),(0x7f0a5,![39,-1,24,0,-10,-14,-14,8,-2,1,-24,9,40]),(0x4af68,![0,24,-31,1,19,-39,22,8,-17,-20,40,30,34]),(0x9119c,![11,-40,-18,0,22,35,-11,0,-32,16,16,-1,22]),(0x5be5d,![26,-7,-26,-9,14,-24,16,-13,6,40,-19,10,-21]),(0x1808ad,![40,-18,7,-5,-9,2,-23,23,0,2,1,-3,13]),(0x5124e,![7,11,40,-6,-39,15,9,-21,31,-25,-17,-32,-6]),(0x22c1c,![26,11,-9,-15,-3,-40,13,-6,22,0,22,9,-29])]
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
theorem conclusion : AffineWireTree.Solves t4964 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4964

namespace W113Vega13.C00.N4965
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4965
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4965.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x15d571fad9c0382ff3c4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4adc19e376705bf70c8,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02012f012e012c020008]⟩,⟨2,0x442ffa5b73fd6520c80,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1340131012f06012c02]⟩,⟨2,0x5137c8fa2ba37193c7c,0x1020110101100,[.raw 2 0x1fd775f 8 0x133020304013502]⟩,⟨2,0x3ca0f3e43f8fd05f2a0,0x1010210101100,[.raw 2 0x1df775f 14 0x133020304013501340131022408]⟩,⟨2,0x10ffdaaad7245386b44,0x1001010200110,[.raw 2 0x1f77fd7 16 0x131020c04013602240223020302000a]⟩,⟨2,0xc2e72bbaa20e0be8d24,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c0401350224020306]⟩,⟨2,0x9b870c1c8f6e202fabc,0x1001010101120,[.raw 2 0x1f7775f 12 0x13901340131060135022404]⟩,⟨2,0x2903127786cf97c98d0,0x110101000210,[.raw 2 0x35ddff7 16 0x13002013a013701340132013102030c]⟩,⟨2,0x18577c23ca43af4b7d70,0x110201000110,[.raw 2 0x35fdfd7 14 0x13002013401320131022402030a]⟩,⟨2,0x1a6f9aab0d6a954a7e0,0x110201001110,[.raw 2 0x35fdf57 12 0x12d02013401320131022408]⟩,⟨2,0x95670ea739e75f4d10,0x110101210001,[.raw 2 0x35dddfd 16 0x1360224022302000801390134013106]⟩,⟨2,0x5ec4cc48e9a6fe63c04,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x1370136012e06013a0203020006]⟩,⟨2,0x5cfb39e0ab4f63f45f4,0x1010010201110,[.raw 2 0x1df7f57 23 0x13902053a14360f31052b14240a230219081232001913]⟩,⟨2,0x23f9e788ac3922fa7f4,0x101101210001,[.raw 2 0x375ddfd 23 0x53a14360f31052b14240a230219081232001913013902]⟩,⟨2,0x12982a78202a3acdd28,0x110110200100,[.raw 2 0x35d7fdf 16 0x133012c012b0601370135012e020308]⟩,⟨2,0x6eac7e46549f5030b68,0x112101010001,[.raw 2 0x35dddfd 12 0x13602000401390134013106]⟩,⟨2,0x58e198d5995391ebcb4,0x101201010011,[.raw 2 0x377ddf5 14 0x135013401310224080133020304]⟩,⟨2,0x4163cfe271dfbe5fd78,0x121101010001,[.raw 2 0x375ddfd 8 0x136020004013902]⟩,⟨2,0x38df9a16030c1d2ad30,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201340131012f06]⟩,⟨2,0x1ee79301c6d1b8a5d64,0x101101210000,[.raw 2 0x375ddff 23 0x53a14360f31052b14240a230219081219110139020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4965.length) := [(0x13e2aa452c02920443f8,3,32),(0xd98f7420210f45c5994,3,38),(0xa059e20dacf61c35c4,3,39),(0x85cda2c5d333db29a18,3,40),(0x42ccf52963cfa52e3f0,13,13),(0x7d2c05f29578bad7838,13,44),(0x2e10384826cf863eed34,13,52),(0x1796d0d23fa4b2acb2cc,13,58),(0x3299eeae4798f9a5c268,14,36),(0x408dcdaefb30f7bbe6e4,16,55),(0x3aa24db86649ce3d0700,16,58),(0x3a8680484fce94be76c,17,43),(0x1fe899e169b46fe2113c,18,43),(0x11eb1c92f8d84d832e74,18,46),(0x2887403182bfecebedf8,18,55),(0xcab3e8998401302c11c,19,43),(0x2a2b910c145d5d2000,20,35),(0x138fbc7874a07f47b938,23,36),(0x119cc37ffdae9d2d8918,24,34),(0x449707f698ccb7c09c88,24,35),(0x4d01771403dae22de5e8,24,36),(0x125e416dc3a1b8e12fe,24,40),(0x2312a4f61e0d4be43058,29,54),(0x1051b34ab9f0721df4e4,29,58),(0x320da8a03bfabe9c7e8,31,36),(0x1db0cb1994f4031dbc0,31,44),(0x529398d35e00ae8bffb0,32,36),(0x601600a80f171630aec,32,49),(0x1903f177a8f420db1a8,34,38),(0x95c1b73c50af8a30ae64,34,54),(0xfd489a4efbdeb9ce5964,34,55),(0x179d3798c0d871ca6061c,34,58),(0xc3ecba6be834bf0d7380,35,49),(0x7b54769b30059ada495c,35,52),(0x52d49f64930e9f01333c,36,52),(0xdfe7ce056c0b86abf060,36,54),(0x5d84eba3d786376e0a44,36,56),(0xd14ec8d0560cf28697c8,36,58),(0x3e13aff0925bf0b394,39,43),(0x5986494bc2b915cce3,40,40),(0xaaa63acfb5b15eeafee,40,49),(0x3fa4ce6505c3754d56b,40,50),(0x1667c7c9a7548cbe6fd,40,51),(0x3abaca3a629d47be096,40,52),(0x41f975c2bb8c750e2a5,40,54),(0xc83187c3ccd09a73500,40,55),(0x64605270cb279182fbc,40,58),(0x85b7aa8e317a3954aa,42,43),(0x3b5956239bef5f91e8,43,46),(0x164f13e7560d39b1d508,43,49),(0xe5feb9dde0f2bddeae0,43,51),(0x11c7e8d4d80b0b6a994e,43,54),(0x9d8f55f41f1fca3dc5e,44,50),(0x12819cf440f4838bbca2,44,54),(0x4ede49b961fba0f1f594,44,56),(0xe8c331ea2409c94140,45,45),(0x112b179f9e30edcf088c,45,46),(0x493e2ebdb144b5296020,46,46),(0x2e64ca4270152488f178,46,47),(0x1613ba9132714a524320,46,49),(0x963897d9766b9b4b290,46,51),(0x45a07a6acd47c153763a,46,54),(0x1a20b6b9ed5ce5e4271e,46,55),(0x3a0cce5d215e6af1000c,49,49),(0x1b7502f9df93ca9ecd6e,49,51),(0x6e17a2314892fd15fd56,49,55),(0x100d4824a10bd337e164,51,51),(0xb08ba97a215a63bb44c,51,57),(0x39f010b380b316bcf394,52,58),(0x4e0ee3e8d84c2ed566c4,55,55),(0x3213a8f82dd06d75b3c0,57,57)]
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
theorem conclusion : AffineWireTree.Solves t4965 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4965

namespace W113Vega13.C00.N4967
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4967
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4967.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,49233,0x1020110100100,[.raw 2 0x1fd77df 8 0x133020135020304]⟩,⟨2,86993,0x1020110101100,[.raw 2 0x1fd775f 8 0x133020304013502]⟩,⟨2,9065,0x110101211001,[.raw 2 0x35ddd7d 18 0x139012f012c0224022302030c0131020c04]⟩,⟨2,17462,0x110101210001,[.raw 2 0x35dddfd 18 0x139012f012c022402230a0131020c020306]⟩,⟨2,0x444b3,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,17781,0x1001210111001,[.raw 2 0x1f7757d 14 0x13401320131022402030a013002]⟩,⟨2,30091,0x110201000110,[.raw 2 0x35fdfd7 14 0x13002013401320131022402030a]⟩,⟨2,0x2a400,0x110201001110,[.raw 2 0x35fdf57 12 0x12d02013401320131022408]⟩,⟨2,75478,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c0401350224020306]⟩,⟨2,30054,0x101201010011,[.raw 2 0x377ddf5 10 0x1390201040133020304]⟩,⟨2,70887,0x121001010011,[.raw 2 0x377ddf5 8 0x135020133020304]⟩,⟨2,56698,0x1001010101120,[.raw 2 0x1f7775f 12 0x131020c0203060135022404]⟩,⟨2,23072,0x1002010101110,[.raw 2 0x1ff7757 14 0x131020c0203060139012f012c06]⟩,⟨2,14490,0x102101010001,[.raw 2 0x37dddfd 25 0x1390205360a31052f052e052d0616020f020d0a0c14031415]⟩,⟨2,20556,0x101201011001,[.raw 2 0x377dd7d 10 0x1390203040133020104]⟩,⟨2,6561,0x1011011200011,[.raw 2 0x1d75ff5 12 0x12f012e012c020008012b02]⟩,⟨2,38791,0x100101210001,[.raw 2 0x37dddfd 29 0x139022402230605360a31052f052e052d0616020f020d0a0c14031415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4967.length) := [(2826,0,0),(5934,0,1),(5626,0,2),(6121,0,3),(6209,0,4),(6304,0,5),(6311,0,6),(6146,0,7),(6186,0,8),(6177,0,9),(6426,0,10),(5720,0,11),(5965,0,12),(2661,1,1),(5756,1,2),(6045,1,3),(5923,1,4),(6974,1,5),(5951,1,6),(6750,1,7),(6268,1,8),(6249,1,9),(5756,1,10),(5908,1,11),(5857,1,12),(2461,2,2),(6049,2,3),(6449,2,4),(6386,2,5),(6537,2,6),(6678,2,7),(5966,2,8),(5947,2,9),(6710,2,10),(6084,2,11),(6293,2,12),(3068,3,3),(6128,3,4),(6143,3,5),(6131,3,6),(6118,3,7),(6101,3,8),(6133,3,9),(6112,3,10),(6100,3,11),(6130,3,12),(0x4424f,3,24),(62117,3,32),(21987,3,40),(0x62be4,3,43),(0x1324f5,3,50),(0x209637,3,57),(2951,4,4),(6301,4,5),(5878,4,6),(6063,4,7),(6282,4,8),(6261,4,9),(5795,4,10),(5959,4,11),(5910,4,12),(2612,5,5),(6297,5,6),(5529,5,7),(5822,5,8),(5861,5,9),(6512,5,10),(6394,5,11),(6425,5,12),(2899,6,6),(6201,6,7),(6196,6,8),(6231,6,9),(5605,6,10),(6171,6,11),(6024,6,12),(2545,7,7),(6235,7,8),(6199,7,9),(6426,7,10),(5634,7,11),(5849,7,12),(0x188b79,7,35),(54423,7,40),(2966,8,8),(5928,8,9),(6202,8,10),(6489,8,11),(6404,8,12),(2952,9,9),(6243,9,10),(6512,9,11),(6373,9,12),(2631,10,10),(6302,10,11),(5997,10,12),(2540,11,11),(5545,11,12),(2824,12,12),(0x3401b,12,14),(0xcae37,12,31),(0x4d8a8,12,46),(0xe166e,12,55),(46858,12,58),(0x1aeed,13,45),(12324,13,48),(4143,13,57),(0x8249e,14,36),(90683,22,36),(0x5f084,24,35),(7368,24,40),(0x44e37,25,44),(0x9e967,25,57),(0x208ac,31,44),(0x307a25,34,49),(0x72f00,34,51),(0x12b70b,34,55),(0x48f2c6,34,58),(0x3ba08c,35,36),(36193,35,40),(0x3db8b,35,43),(0x187b4f,35,49),(36022,35,52),(0x174478,35,55),(53846,35,57),(0x3d1f9,36,43),(0x23effa,36,45),(0xc4c6b,36,48),(0x1a50d8,36,49),(0x8dc9a,36,51),(0x186af4,36,55),(0x2410c0,36,57),(0x2250bf,36,58),(32660,40,43),(13362,40,49),(35840,40,51),(62731,40,55),(11468,40,58),(0x9753b,43,45),(0x120320,43,46),(0x193d27,43,55),(0x34419,43,57),(0x6370c,44,57),(0xcafd6,44,58),(0xdc9aa,45,49),(0x34e45,45,54),(0xac32f,45,58),(0xad62a,46,46),(0xf709b,46,47),(39343,46,48),(0x63e60,46,49),(0xba935,46,51),(0x768ea,46,55),(0x22129,46,58),(0x287c6,48,49),(7727,49,57),(0x29781,50,51),(0x83f8b,50,57),(0xe414f,51,55),(0x54d42,53,57),(0x152542,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(823,![19,-2,9,0,-1,-1,-11,25,-11,-11,-23,40,18]),(1787,![14,-2,40,0,-19,8,-19,-16,12,12,-27,-13,-18]),(36548,![1,4,2,0,0,-4,1,-3,-1,-1,1,1,1]),(195,![12,40,21,0,5,-40,5,-31,-9,-9,14,10,11])]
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
theorem conclusion : AffineWireTree.Solves t4967 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4967

namespace W113Vega13.C00.N4968
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4968
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4968.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x14e040f50e037a0f99a14,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x197f8b76fe0efd09a218,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2c603ee5cbc311263080,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1340131012f06012c02]⟩,⟨2,0x136b300db5da40147ee0,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02012f012e012c020008]⟩,⟨2,0x2353326df1435b27f5f0,0x1001010110021,[.raw 2 0x1f775fd 8 0x13a020404012d02]⟩,⟨2,0x7e23a4fe1bb1e8445bb0,0x1001210110001,[.raw 2 0x1f775fd 22 0x3c3a3c3919373c32022946240a1f2218019111012d02]⟩,⟨2,0x3e1c4e42ab094409ad60,0x110201001110,[.raw 2 0x35fdf57 22 0x12d023c3a3c3919373c32022946240a1f2218019111]⟩,⟨2,0x64832892e2ff0cc501c,0x110101000120,[.raw 2 0x35ddfdf 10 0x13002013a0204020306]⟩,⟨2,0x77d92cfd65b4d9a6484c,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013a020404]⟩,⟨2,0x306d406181dccc7af78c,0x110101011201,[.raw 2 0x35ddd7d 14 0x139013801330203080131020c04]⟩,⟨2,0x6b4dacd2a7f3c123fd94,0x121001010011,[.raw 2 0x377ddf5 8 0x135020133020304]⟩,⟨2,0x17ef23b731d71a364d68,0x110101010021,[.raw 2 0x35dddfd 12 0x1350224040131020c020306]⟩,⟨2,0x607c8f933fc23805c474,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c0401350224020306]⟩,⟨2,0x4a5f2251bffa8b882e04,0x1001010101120,[.raw 2 0x1f7775f 12 0x131020c0203060135022404]⟩,⟨2,0xe1f6d108b31683c0224,0x1001010100210,[.raw 2 0x1f777f7 14 0x131020c04013901380133020308]⟩,⟨2,0xfa5f22c1d5d264babf8,0x112001010011,[.raw 2 0x35fddf5 12 0x13502013401330131020308]⟩,⟨2,0x106335de5b780ee009ac,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13a02012a012901280127012614214620141a01af11]⟩,⟨2,0x68c904d4baeedacd070,0x101001010211,[.raw 2 0x377ddf5 14 0x13901380131020c080133020304]⟩,⟨2,0x16f350f2c7d7b8296ecc,0x1001200110001,[.raw 2 0x1f7f5fd 12 0x13a0139012f06012d020704]⟩,⟨2,0x20bbe1383c1897afee98,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x30f3c13cf4eab5aa4634,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201340131012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4968.length) := [(0x67ec68b6ef6c11b10cc0,3,38),(0x2048d7249314235b758c,3,40),(0x24f8cb1d62affe0e24c,7,40),(0x4d54ef7c0a903afa7bd8,12,14),(0x70ec4554a16928b7d610,13,13),(0x1f0aee939c6d2eb5fd68,13,14),(0x1c0d622ded48a1c12a63c,13,52),(0xaf92829eec26d20f700,14,14),(0x240e4d61e2af7870e66c,14,58),(0x1195ee2fa4c59e14230,15,43),(0x172c9d2e290476385c68,16,43),(0xa2344749b8b5ba81dc48,16,56),(0x6117f0448d4340667a60,17,43),(0x6055c644d4ce25c76f80,17,55),(0xb807eeab5c684f039d50,18,24),(0x162fbe1ba92ce15fde40,18,56),(0x43b18acc2219669bb8f4,21,55),(0x2dea72f943b5831048b0,22,24),(0x4016e16637639fcfef1c,22,49),(0x64832892e2ff0cc501c,23,23),(0x150240ae587d813fe19f0,23,54),(0x173aaa24b47f11633c0,24,28),(0x99bfcb19e9f149e49f40,24,32),(0x1fde7357018d1cb01bc4,24,40),(0x1475b53e0ad1b3a6a1f00,24,45),(0x329cc6c8a2168c5a12e8c,24,58),(0x1d83c8016fe8d0868d8,25,32),(0x1283cb53b0e7ca6ca4658,25,35),(0x60598ea0490ac75780c4,25,47),(0x16e031407429959d0aa44,25,54),(0xea1608f844379a3156d8,25,57),(0x24655cae4b4109a532044,25,58),(0x6954ad7c71fb72a50fd8,26,35),(0x369599dc0ff42a35ecf4,26,43),(0xb4ebcd7df3c461354ac0,26,55),(0xc988b0005e71166688a0,26,58),(0x2d0a1f20fa51d6212278,28,49),(0x9304fbba8cf1f983e0fc,29,46),(0x100fb46771b880e62dfb0,29,56),(0x750118f00d692f154440,29,57),(0xe46a40feb2c20c8270c,31,31),(0x3d6937913d3a785d918,31,40),(0x14a61f0449f5588b28c34,31,51),(0x6fc6d11e21a0a551a440,31,52),(0x1371c192eb1e9a1fa4a0,32,32),(0x31115471692fdc37e5254,32,43),(0x290a05149f593df9dc7a4,32,46),(0x17140331614534802375c,32,47),(0x6872a9ae676e9783d9c0,32,54),(0x951d8c3fe697b32b5254,33,57),(0x2d3089a7bb62cc61e0a8,36,38),(0x18c2807aead33aaea140,36,39),(0x19305b63efdb385f6e9e,38,51),(0x778858f1f1478f561a7c,38,58),(0xd21a8ed7032e83c75da,39,49),(0xc412a91af1bd789705a,40,50),(0x2f21fd3a4994f1d63bb8,40,51),(0x22d834bdea32713e9ba,40,54),(0x6b563b495e7ca2847ed4,40,56),(0x25ecd379a6f432a849cc,40,57),(0xb07aa7c1091cffc3e42,41,57),(0x470be742102d8e91350,42,49),(0xf0da42e7f65d388fd90,42,51),(0x10718251bc96efc38aa0,42,55),(0x3b25c4e45a5fdf6275a84,45,45),(0x8ec9a6a7283277c330c5,46,46),(0x1bc8708964ac38cf08f2e,46,47),(0x5bc26b2247dcb48a33d1,48,48),(0xc86a03570bdc248e97ae,49,49),(0x30dc9624e4ddb0c2d959b,54,54),(0x16292d98ee02226664b49,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4968 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4968

namespace W113Vega13.C00.N4969
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4969
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4969.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x52c9ebaf396,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x30dec5a2038,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c0401350224020306]⟩,⟨2,0x14aa8d7b99c,0x1001210110000,[.raw 2 0x1f775ff 12 0x1380204040137012d012c06]⟩,⟨2,0x5b6b6064c8,0x1001210111000,[.raw 2 0x1f7757f 14 0x138020402030601370130012c06]⟩,⟨2,0x277b93841a,0x1001011200011,[.raw 2 0x1f75ff5 12 0x137012e012c06012b020a04]⟩,⟨2,0x1644ac43520,0x110201001111,[.raw 2 0x35fdf55 12 0x137012d012c060138020404]⟩,⟨2,0x715f70a3c2,0x110201010011,[.raw 2 0x35fddf5 29 0x13502240419380a3705340a31052d0420021f06180216060e28032317]⟩,⟨2,0x8d68d94074,0x110201011011,[.raw 2 0x35fdd75 25 0x13502240203061e380f370a3105300420021b0618080e2811]⟩,⟨2,0xbcf1c176d0,0x112001010011,[.raw 2 0x35fddf5 27 0x1350219380a3705340a31052d0420021f06180216060e28032317]⟩,⟨2,0xbe4f217276,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x311d68cb62,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201340131012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4969.length) := [(0x17442314b8dc,3,13),(0x18df05110394,3,24),(0x695a0ce98e8,3,32),(0x62a38cbc2e0,3,33),(0x650d35ac10,4,40),(0xf0cdd3f608,6,47),(0x8382067cf4,12,14),(0x18f36153148,12,26),(0x23cd6088c30,13,13),(0x20e90b6bf74,13,24),(0x3cd5a5b2d7e,13,52),(0x2237243d72a,13,56),(0xd7ff90f6a4,14,16),(0x6b0c37cd60,14,35),(0xa260318e894,14,36),(0x32df287aaf0,14,46),(0x13465baedb2,14,51),(0xf5faa1daf6,16,49),(0x10cdf46e08c,16,55),(0x1343aa8e90,18,25),(0x13465baedb2,18,49),(0x29ca62ddee,19,55),(0x1175859292c,22,31),(0x10bf08498fe,22,55),(0x10072989614,23,33),(0x17823799ba80,24,35),(0x5087c2ca66c,24,36),(0x115490dac8,24,40),(0x63110df2d6,24,43),(0x3e06f66a9a6,24,45),(0x131142e72a,24,53),(0x1851834f7d28,24,56),(0x1644cce0b50,25,29),(0xec98f8884,25,32),(0xc569e19482,25,46),(0x48b66f8660,25,53),(0x17ee8f7c2aa,25,54),(0x544bd231f34,25,55),(0x3bd5b410dae,25,56),(0x202fbaebe88,26,35),(0x1017dd75f44,26,43),(0x97329499fc,28,32),(0xdc9c0f7ec4,29,32),(0x24347f68db2,30,55),(0x3a6ab44c1c,31,33),(0x1d91c827ce6,31,49),(0x1f2c1d44e4a,31,51),(0x1f2c1d44e4a,31,53),(0xea3323f5c80,32,35),(0x81f6b7dd6c8,32,36),(0x381bf433ade,32,43),(0x28d792e4394,32,46),(0x11bb2868980,32,47),(0x1c65edbd956,32,55),(0x80bce8922fe,32,56),(0x3be44215b8c,33,36),(0x5102fc1280e,33,43),(0x54256818196,33,45),(0x4a2b8703da2,33,56),(0x27362a9e7208,35,49),(0x5077534dc54,35,51),(0x14e731fbe4d8,35,55),(0x7ba5935bebe,36,49),(0x1f8ebc3e39,40,49),(0x5385da7a5e5,43,55),(0x3850aa28559,45,49),(0x489ab923635,45,55),(0x71a17111e3e,46,49),(0xd4f9477c59,46,55),(0x314f0621391,48,49),(0x2d34caa3b4d,49,55),(0x6773da88cb5,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4969 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4969

namespace W113Vega13.C00.N4973
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4973
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4973.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x37707,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,26944,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02012f012e012c020008]⟩,⟨2,36024,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,5717,0x1001210111001,[.raw 2 0x1f7757d 14 0x13401320131022402030a013002]⟩,⟨2,0x3850c,0x110201000110,[.raw 2 0x35fdfd7 14 0x13002013401320131022402030a]⟩,⟨2,16836,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1340131012f06012c02]⟩,⟨2,78129,0x112101011001,[.raw 2 0x35ddd7d 12 0x13602030200060131020c04]⟩,⟨2,7619,0x110101211000,[.raw 2 0x35ddd7f 16 0x136022402230203080131020c020006]⟩,⟨2,0x1d1df,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c0401350224020306]⟩,⟨2,0x1875a,0x1001010101120,[.raw 2 0x1f7775f 12 0x13801340131060135022404]⟩,⟨2,25593,0x1020110101100,[.raw 2 0x1fd775f 8 0x133020304013502]⟩,⟨2,35924,0x1002010100110,[.raw 2 0x1ff77d7 12 0x131020c0401360203020006]⟩,⟨2,28767,0x121001010011,[.raw 2 0x377ddf5 8 0x135020133020304]⟩,⟨2,46152,0x101101210000,[.raw 2 0x375ddff 14 0x136012e012b0200080138020004]⟩,⟨2,15098,0x1100101211001,[.raw 2 0x17ddd7d 29 0x134022402230605380537053605330532143102210220021d04161915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4973.length) := [(0x16fe6f,0,0),(4441,0,1),(4190,0,2),(4089,0,3),(4739,0,4),(3592,0,5),(3933,0,6),(4862,0,7),(3920,0,8),(3781,0,9),(4326,0,10),(5114,0,11),(0x125845,0,12),(0x375d0,0,14),(0x28442f,0,36),(32910,0,40),(0x214cb8,0,43),(97732,0,51),(1884,1,1),(4623,1,2),(4856,1,3),(4082,1,4),(4331,1,5),(3560,1,6),(4735,1,7),(3960,1,8),(4523,1,9),(4495,1,10),(4223,1,11),(4494,1,12),(1988,2,2),(3522,2,3),(4467,2,4),(3520,2,5),(4223,2,6),(4720,2,7),(4218,2,8),(4039,2,9),(4200,2,10),(4906,2,11),(3725,2,12),(1468,3,3),(4325,3,4),(3598,3,5),(4856,3,6),(4272,3,7),(4738,3,8),(3971,3,9),(3871,3,10),(4809,3,11),(0x2d6ebf,3,12),(0x21fa9,3,24),(0x23ff52,3,43),(52564,3,46),(0x61b21,3,47),(0x1491fa,3,49),(0x4b683,3,54),(0x42ab5,3,55),(0x2034ae,3,58),(2045,4,4),(4045,4,5),(3622,4,6),(4983,4,7),(4283,4,8),(4328,4,9),(3875,4,10),(4677,4,11),(4183,4,12),(2174,5,5),(5345,5,6),(3226,5,7),(4705,5,8),(4448,5,9),(4572,5,10),(3636,5,11),(3396,5,12),(2322,6,6),(3227,6,7),(4570,6,8),(4899,6,9),(4467,6,10),(2865,6,11),(4316,6,12),(2759,7,7),(3477,7,8),(3354,7,9),(3948,7,10),(5740,7,11),(4931,7,12),(2075,8,8),(4288,8,9),(4591,8,10),(3575,8,11),(4624,8,12),(2047,9,9),(4252,9,10),(3740,9,11),(4194,9,12),(1765,10,10),(3986,10,11),(4081,10,12),(2725,11,11),(5099,11,12),(1632,12,12),(0x58171,12,31),(0x71b71,12,52),(0x58882,13,52),(0x42998,13,55),(0xd4562,14,36),(0x2af7e,14,56),(302,18,24),(0x53790,18,43),(0x218d5,18,51),(0x26ca0,18,57),(0x19aec,22,36),(4225,22,40),(23996,23,40),(66557,23,55),(0xda1bc,24,35),(0xef239,24,36),(8744,24,40),(5257,25,40),(41928,25,55),(31017,31,55),(0x423d3,31,56),(0x2e2e3,33,36),(0x5760d,33,55),(0x97f19,34,51),(0xa3d3e,34,57),(0x46dfd1,34,58),(0x162766,35,43),(0x3e183,35,47),(0x8a8a6,35,51),(0x45ab1,36,43),(0xcb27a,36,47),(0x1e71d,36,51),(0x8afc4,36,52),(0x5f4abb,36,58),(16069,40,49),(6671,40,52),(0x68b1e,43,46),(0xaa18f,43,49),(0x75885,43,51),(76088,43,52),(40312,45,58),(0x50e1c,46,46),(0x9027c,46,47),(0x8a85e,46,49),(0x1f0e1,47,51),(62640,48,57),(0xa136b,49,51),(54429,50,51),(0x3ae79,50,52),(0x1a705,51,51),(40053,52,52),(39453,52,54),(0x81b1c,52,55),(0x1acaf0,52,58),(0x17c87b,55,58),(0x273b5,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(343,![19,7,11,1,14,-25,-29,40,-14,-15,-7,39,11]),(313,![24,-25,2,-1,-40,10,-21,31,29,36,-19,-4,-32]),(1615,![7,22,12,-11,-5,14,-2,-7,3,-9,-40,-7,12]),(2034,![7,-18,23,40,-3,20,-20,-2,-14,6,6,-17,31])]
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
theorem conclusion : AffineWireTree.Solves t4973 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4973

namespace W113Vega13.C00.N4974
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4974
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4974.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xa080441ca05d4bc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x560dc78885a4f8,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02012f012e012c020008]⟩,⟨2,0xba547edc186b8a6,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1340131012f06012c02]⟩,⟨2,0x75ccc5c7ded2bb0,0x1001210110001,[.raw 2 0x1f775fd 12 0x13a01390136020008012d02]⟩,⟨2,0x5f9ad0c85348c84,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c0401350224020306]⟩,⟨2,0x4739fc7ce34e7a0,0x1001010101120,[.raw 2 0x1f7775f 12 0x13801340131060135022404]⟩,⟨2,0xc2b300c6cdf7f0,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013a02]⟩,⟨2,0x2eb1d801b4c07fc,0x1001010110021,[.raw 2 0x1f775fd 8 0x13a020404012d02]⟩,⟨2,0x270a456d1f94afa,0x1001210110000,[.raw 2 0x1f775ff 12 0x13a0139013606012d020004]⟩,⟨2,0x7719d17947d25e4,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013a020404]⟩,⟨2,0x461c1fc63165c86,0x110201000111,[.raw 2 0x35fdfd5 14 0x130020004013a01390136020308]⟩,⟨2,0x17cc499262ed452,0x110201001111,[.raw 2 0x35fdf55 12 0x12d020004013a0139013606]⟩,⟨2,0x6d480378a8928e6,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13a02012a012901280127012614214620141a01af11]⟩,⟨2,0x17fe4e9acaec39e,0x110101211000,[.raw 2 0x35ddd7f 14 0x13602240223020308013a020204]⟩,⟨2,0x1b986bdcdeccd76,0x110101010021,[.raw 2 0x35dddfd 12 0x13502240401380134013106]⟩,⟨2,0x2c6375811e3e2ba,0x110101011021,[.raw 2 0x35ddd7d 12 0x13502240203060131020c04]⟩,⟨2,0x185524e11aa8646,0x1000110121100,[.raw 2 0x1fd775f 6 0x13902013502]⟩,⟨2,0x1cee97fc9256e2,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13902012c02]⟩,⟨2,0xdeaec61bb47fe9e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4974.length) := [(0xf7418dc284fa074,3,31),(0x2a57a14f229e73e,3,39),(0x1b31dac1fda94750,3,56),(0x25b5c790a60aae04,12,14),(0x154992e16e48e090,12,26),(0x9e8f59b7d8fe97c,13,13),(0x76fa2f3513af65c,13,50),(0x94b3cc26ec9e444,13,52),(0x7acae698be96fc,14,40),(0x8d89a91f90094aa,14,51),(0x607e7fce48effd6,14,52),(0xbd26e6306f68244,14,56),(0x4f9c3f45a6209a06,14,58),(0x1eb9bbd42733a38,17,43),(0x30a6b76e30baac0,18,24),(0x7ca5db5e2148608,18,32),(0x85f92121b5a1cbc,18,57),(0x7c3b85d61c23e94,22,55),(0x1c6529b4ff46f2b2,22,57),(0x1e6ec69e978f717a,23,54),(0xeebe2c68c8af66,24,40),(0x8879e312ae3ddd2,24,43),(0x5f554b8689eea6a,24,45),(0x8879e312ae3ddd2,24,46),(0x1468f58e53906fec,24,51),(0x2127f12869c89e18,24,52),(0x137cd2ab9ca12570,24,56),(0x39cb3b3ab6de44ce,24,58),(0x8a3ca536928ee6,25,46),(0x462cb784c271ae0,25,47),(0x238818ae12ec7be,25,52),(0x227982239ccb349a,25,54),(0x4744e2ce530431ee,25,58),(0x3d56d797d70160,26,43),(0x59d5e0c0a99889e,26,52),(0x2408ab165ed0006,26,56),(0x25e65ec1ce1d2284,26,58),(0x1f76c9e4de01e00,31,47),(0x45122c1b0811192,31,50),(0x17eabec0144c38e0,31,51),(0x612d091e3f1a1cc,31,54),(0x1ea675da88ae638c,32,43),(0x21c5a8ce460fd3dc,32,46),(0x231dde1bc08ca0f0,32,47),(0x16adf31e16062566,32,49),(0x405a933736f3c1e,32,51),(0x135ea467cec8fcd4,32,58),(0x1b225f8dedac42c,33,33),(0x1968825439818f1c,33,36),(0x2ec9313157432d6,33,47),(0xd1d9b460ee83ebe,33,52),(0x1807d0419a9c39e,35,43),(0x2493dc51a1f294,38,52),(0x3723a5de84ce3e3,40,50),(0x127b3caf5f75ec6,40,55),(0xf30f0484c00aea,40,57),(0x2da14a1221828dd,43,43),(0x7838ef0a0b016e3,43,47),(0xafc30d7d2eeff39,43,49),(0xf2fdd15fd758d55,46,49),(0xaf3965e154c6db6,46,54),(0xc765f1f42b6c531,47,49),(0x2300a6978de04bd,47,55),(0x2c378746eb117a02,47,57),(0x3622d40847494aef,48,54),(0x358e5d6ff40e0ff3,49,51),(0x3d745615ab6e8ed,51,54),(0x1658db8586bf4e5,51,55),(0x410213482fe6a96,52,52),(0x4e33d497ff5251a,52,57),(0xdb93aeb7c6d9359,54,55),(0xf80d7dffb46aa58,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4974 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4974

namespace W113Vega13.C00.N4977
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4977
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4977.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3a10a694e72f38259100,0x110201000110,[.raw 2 0x35fdfd7 14 0x13002013401320131022402030a]⟩,⟨2,0x6c180b059435dc20d16a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2721b3e15d51fa473bf8,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b023c393738053302290219161714156e0f]⟩,⟨2,0x1649a3f609d8bac5e00e,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201340131012f06]⟩,⟨2,0x435ddcf6180d9395fe2e,0x110201000011,[.raw 2 0x35fdff5 24 0x139022404012a01290128012701261421141a461801af11]⟩,⟨2,0xbae04173b5ca8a032fe,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1340131012f06012c02]⟩,⟨2,0xca20a2dc0c10788cc48,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x18faf8c08df1eb9b056,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110139022404]⟩,⟨2,0x57de9d016b9ddf963ac,0x110101001021,[.raw 2 0x35ddf7d 27 0x13902240203060a310530052f052b021a02190218040d0a0c0f13]⟩,⟨2,0x71c12fdc264a7cd649c,0x1001011110021,[.raw 2 0x1f755fd 22 0x12a01290128012701261421141a461901af11013a02]⟩,⟨2,0xf548b630204e6591afe,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c0401350224020306]⟩,⟨2,0x17345b370f6f902fecd6,0x1001010200111,[.raw 2 0x1f77fd5 16 0x131020c020006013602240223020308]⟩,⟨2,0x8cffdffb1e21ca8a84c,0x110100001121,[.raw 2 0x35dff5d 19 0x13a020004053a052e022004190218020d0a0d]⟩,⟨2,0x1ee164e4b75afaf94f14,0x1001010101120,[.raw 2 0x1f7775f 12 0x13801340131060135022404]⟩,⟨2,0xc69bd5fdfe2bfb4e010,0x1001211110000,[.raw 2 0x1f755ff 38 0x390364b3401963302932e4b2b022a0d26058a241e1b01f019018218501707e819013a020004]⟩,⟨2,0x1107db07b0c3326cfb34,0x1001210111001,[.raw 2 0x1f7757d 14 0x13401320131022402030a013002]⟩,⟨2,0x29c9843091592a98fd8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3f30428b366571dcb4a,0x1021010111001,[.raw 2 0x1f7757d 8 0x132020304013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4977.length) := [(0x10a386adc2275791081a,3,38),(0x3e3198f4556e0b96a5ac,13,13),(0x11ffa5418f9062a378a0,13,52),(0x18168e90b8af132c4ce6,13,57),(0x5664c5afa339733d9cdc,13,58),(0x113090f35fe5d395ee74,14,22),(0xc357e210e538441c580,14,26),(0x160c7e1696723ba192f4,14,31),(0x4f74e9aebc3c15d31944,14,36),(0x4b77159f563d16300df6,14,52),(0x5de926a15c5144c786b0,14,58),(0xfea0dd896ac062bdf12,15,43),(0x1809467b6d30f0dc4666,16,43),(0x171c94c4f5e2c458e9de,16,59),(0x15fd923b14c893498580,18,33),(0x6e5152ca3f6e58a12ce0,18,43),(0x13c0ff99fb2fda549246,18,51),(0x5c1fa6beb05bab722bc4,18,59),(0xc5f012fd6e60c09a816,20,59),(0xbcbdaaf298664d14a2c,22,31),(0x255b1fe8011321341490,22,43),(0x5ef878bedb7ffb004f16,22,51),(0xb0992d45d4cd3ba8ada,22,59),(0x11a869481dc176c0358,23,33),(0x18cd447621fc62707990,23,50),(0x11665fafcf4e610752f0,23,54),(0x220f01c26c68c0c99408,23,59),(0x35787fc657a1634d6b74,24,35),(0xa575f1a4cc5acf8fb50,24,40),(0x27eefe084b31181e4ae,24,46),(0x2d26754b5a3e786b4304,24,51),(0x196021373d876575c2f8,25,33),(0x79963a354f8dd02d09ce,25,47),(0x26584b3fbf351259259e,25,53),(0x51408a4a408bfd840ea6,25,54),(0x84d734afdad859dd31bc,25,57),(0x45328eedbac418b77128,26,35),(0x1f9d6e7f3b52c1b230,26,43),(0x45e89dabd31f88487ed2,26,56),(0x8ea861c6601c5cb7ec,31,31),(0x3084b605e31c0910440,31,40),(0x13f10507830db8eaa8ee,31,50),(0x1eb2af6358012911b546,31,57),(0x11819eac2d0aef9f2b8,32,32),(0x5ab529b2f4185cd5fafc,32,43),(0x9413157c1a14017345c0,32,47),(0x77a9c2393b1ac2c95f38,32,49),(0x44f5d5e166a98dcecbc6,32,58),(0x1d35bb5a9c67921e16ea0,33,36),(0x69c1ad11a8ada38649e,33,40),(0x4855f578979d772885ee,33,46),(0x9bfe4d3d881ec8068224,33,56),(0x11595d9cabbe86dff4f3a,33,57),(0x8c021f1625fd4f92fd7a,33,58),(0x13f2134a4a6160036be0,36,38),(0x1502607d466e740ea43e,38,58),(0x28d250ac45b5795960,39,51),(0x1e8994dc3feb02d4c1,40,43),(0x1374db2df8d042ff9677,40,50),(0xa1ded995f9551ff4ffc,40,54),(0x128ecff2a8a22701c6bc,40,59),(0x3b8cb070e3986b29fb7,42,51),(0x67334a1ac53fbd4c7a0e,43,43),(0xd081e380a16aff1d3d97,46,47),(0xbc64c5658789b7eee2a5,46,49),(0x80e69c70c29ced191eca,46,54),(0x102b39b1a97499a7fec79,46,59),(0x6dfc1fa96051017e7c83,49,49),(0x582a5c0a271fe818fa5c,49,51),(0xf7fd0547c949eefdebe,52,52),(0x6b25c8c1bb8d384c569d,54,54),(0x1cf1f2daf4ae8c7c20c0,55,55),(0x2f75194270eace3f985d,56,58),(0x866052ac5701d0024d15,56,59)]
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
theorem conclusion : AffineWireTree.Solves t4977 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4977

namespace W113Vega13.C00.N4978
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4978
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4978.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xbc8ca89b98c,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1340131012f06012c02]⟩,⟨2,0x14cab5ab348b,0x110201000111,[.raw 2 0x35fdfd5 29 0x1300200041e3b0a380f360f2e0a2b01280a240a191c18040d50034117]⟩,⟨2,0x2e71e2c70542,0x200100111100,[.raw 2 0x3fdf55f 33 0x12b02553b413914380a374b34018c2e06281a1f041a161616105a0e4e0d03ef1b]⟩,⟨2,0x7b86808fe99,0x110101001120,[.raw 2 0x35ddf5f 24 0x12d023c3b1e321e2e1e2b0129221a18190c180c0d019113]⟩,⟨2,0xa6e9aa5820b,0x110100211100,[.raw 2 0x35dfd5f 21 0x53a05320a2b0420021d0216020f140f012e020004]⟩,⟨2,0x5fbcba462db,0x1001210110100,[.raw 2 0x1f775df 21 0x533052b021d02190418020e0a0d013b0206020306]⟩,⟨2,0x109f46d25357,0x1001210111000,[.raw 2 0x1f7757f 29 0x1e3b0a380f360f2e0a2b01280a240a191c18040d500341170130020004]⟩,⟨2,0x1c5ee392320,0x1001011110021,[.raw 2 0x1f755fd 22 0x12a01290128012701261421141a461901af11013a02]⟩,⟨2,0x1af9b070e86e,0x1001010110021,[.raw 2 0x1f775fd 24 0x3c3b1e321e2e1e2b0129221a18190c180c0d019113012d02]⟩,⟨2,0x97f5ad8dd75,0x110201000011,[.raw 2 0x35fdff5 24 0x13b020604012a01290128012701261421141a461801af11]⟩,⟨2,0xdd8b4d468a5,0x110201001011,[.raw 2 0x35fdf75 21 0x13b02060203060533052b021d02190418020e0a0d]⟩,⟨2,0x6d09e2b1bf3,0x110100201100,[.raw 2 0x35dff5f 28 0x1390133012b020308012a01290128012701261421141a461901af11]⟩,⟨2,0x1949c054d9e,0x110101201100,[.raw 2 0x35ddf5f 32 0x1390133012b020602030a3c3b1e321e2e1e2b0129221a18190c180c0d019113]⟩,⟨2,0x1b2a6f780c3,0x110100001120,[.raw 2 0x35dff5f 22 0x13a02012a01290128012701261421141a461901af11]⟩,⟨2,0x18b622d20e88,0x1211011000011,[.raw 2 0x1d75ff5 33 0x553b413914380a374b34018c2e06281a1f041a161616105a0e4e0d03ef1b012b02]⟩,⟨2,0x14f02f5e180,0x112001000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0xa6a545aea5b,0x112001000111,[.raw 2 0x35fdfd5 29 0x1390202041e3b0a380f360f2e0a2b01280a240a191c18040d50034117]⟩,⟨2,0xde529052479,0x110101211000,[.raw 2 0x35ddd7f 33 0x143b053a0a380f360a2e0a2b01280a2414200a19020d3c0337190131020c020006]⟩,⟨2,0x9640dcaf56a,0x1001010100120,[.raw 2 0x1f777df 27 0x131020c040a3b193a053601280a240e2102200e19020d28032d15]⟩,⟨2,0x28bb70258c4,0x1001011200011,[.raw 2 0x1f75ff5 21 0x12e020004053a05320a2b0420021d0216020f140f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4978.length) := [(0x8b59bdf1260e,3,13),(0xb7f69768c04,3,23),(0x9b3b867b72,7,40),(0x99b4ad92864,7,50),(0xcb3e943d132,13,13),(0x4968a3a5b40,13,40),(0x78574a7334c,13,47),(0xb286a26f8f7,13,50),(0x469d15bbbd38,13,52),(0x33ef36ed90f5,13,56),(0x38561a1d5094,13,57),(0x47706a6a3f7,13,59),(0x10091f3e8f5e,14,14),(0x37b04eae58e,14,26),(0x158dcc41a04,14,31),(0x2ac7b772fa48,14,46),(0x63d22eee75a,14,49),(0x6544a30172da,14,58),(0x11d8f1e25ccb,14,59),(0x1060ace4de6a,17,24),(0xdb4a64ec1a0,18,32),(0x877ba8b4766,21,25),(0x14602b5fe886,22,31),(0x4087d0cc99,24,38),(0x118cbe3ead4,24,39),(0x8e545617528,24,40),(0xc8b791fdc836,24,46),(0x100e68af6b9f,24,47),(0x18e3478cc06a,24,51),(0x2c1041b39fb6,24,57),(0x3b282f6ed59c,25,25),(0x4ad97419eea,25,32),(0x152b525c327f,25,43),(0x9126e843b41c,25,57),(0x30edc776443c,25,59),(0x124acb2e3dd0,26,35),(0x8e0856cc406f,26,43),(0x796387be9583,26,47),(0xee51a5264ea,26,51),(0x5bfb4bb4602,26,56),(0xef413b1bcb2,28,32),(0x17aae61c8452,31,31),(0x43533fb5ba,31,40),(0x3b2b3f474acd,31,47),(0xb87269e3078,31,56),(0x46b265e57b45,31,57),(0x48def445b4c6,32,32),(0x1ee4e4820e,32,40),(0x5069e00d352d,32,46),(0x22439fc4e410,32,47),(0xb93669873ea9,32,59),(0x1f73677de3f4,33,35),(0x5777a225e1f,33,43),(0x67ed0574dca9,33,46),(0x742b5832e275,33,52),(0x31e917773ad,33,57),(0xd0a0213da80,33,58),(0x67148e59a82b,33,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t4978 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4978

namespace W113Vega13.C00.N4979
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4979
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4979.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x6360066fe9b00664da,0x110201000110,[.raw 2 0x35fdfd7 14 0x13002013401320131022402030a]⟩,⟨2,0xdf624fdbbb5181bcee,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1d0eca415e6e1a7978,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1340131012f06012c02]⟩,⟨2,0x3a4c0dc96a539eece,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110139022404]⟩,⟨2,0x3fce3a218e089593c0,0x110201000011,[.raw 2 0x35fdff5 24 0x139022404012a01290128012701261421141a461801af11]⟩,⟨2,0x6af89ba6854ae1ae88,0x110201001011,[.raw 2 0x35fdf75 21 0x13902240203060533052b021d02190418020e0a0d]⟩,⟨2,0x6cab24cff147e1c52,0x110101001021,[.raw 2 0x35ddf7d 27 0x13902240203060a310530052f052b021a02190218040d0a0c0f13]⟩,⟨2,0x24e553a7f6f3edcc0e,0x1001210111001,[.raw 2 0x1f7757d 14 0x13401320131022402030a013002]⟩,⟨2,0x4a8f237d24c936db06,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x46c260e39e02355752,0x1001012110001,[.raw 2 0x1f775fd 6 0x13a02012d02]⟩,⟨2,0x1012e1894d8b5b6d36,0x110102000110,[.raw 2 0x35dffd7 8 0x13002013a020304]⟩,⟨2,0x22b5a5dc756d2bfb62,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c0401350224020306]⟩,⟨2,0x47bcdb78e08d652c96,0x1001010101120,[.raw 2 0x1f7775f 12 0x13801340131060135022404]⟩,⟨2,0x34348f66bb5943721e,0x112001000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x3303d494c649ae936a,0x121001010011,[.raw 2 0x377ddf5 8 0x135020133020304]⟩,⟨2,0x15e20eeaa049e4670a,0x1001010200111,[.raw 2 0x1f77fd5 16 0x131020c020006013602240223020308]⟩,⟨2,0x2577990b499ccc966,0x1001011210001,[.raw 2 0x1f75dfd 8 0x13a02012d022204]⟩,⟨2,0x23941254992d9b6fae,0x1011011200011,[.raw 2 0x1d75ff5 19 0x3c393738053302290219161714156e0f012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4979.length) := [(0x10b505c410a6a34f364,3,33),(0x5d3e69bae40a2bc79a,3,38),(0xda7151697cf7c99340,12,26),(0x9589d60b4c7f2bbe58,13,13),(0xa1b7f7c58cd40505f0,13,52),(0x2bdb573eceac52c322,13,56),(0x8f1b8db7af363f8d58,13,57),(0x23073ea8de468f10e8,14,14),(0x5a50b17c5d3ebcca4,14,16),(0x73a6050fc863789638,14,22),(0x13f0e90bffbfcde920,14,31),(0x33bfc7cd516bdbe70c4,14,36),(0x596408ce03bd4211c,14,46),(0x9daa253856223b9a5c,14,49),(0xf49148d97da09b785c,14,52),(0xdf638fbfc40bdfb58,15,43),(0x3718ba429be4a8f0b2,15,56),(0x2c16a3395be6f51c82,17,43),(0x29aa7f70c2ac32e0b4,17,49),(0x549902bc2b9ff98a0e,18,43),(0x19f124e68629472f32,18,56),(0x81120ef3a71c8a40a4,19,58),(0x2537078ec23eb282a0,20,58),(0xf197390a36be906de,22,55),(0x34d200347879b834ae,22,58),(0x14875f4e0a7cdf07c0,23,24),(0x335bfd7c2b17cf176e,23,54),(0x119f500823e5580ae6,24,40),(0x127a5d8d15f80f2bdba,24,46),(0x1ba8c586d6a685f434,24,51),(0x7ad322e2ac1a5f88da,24,52),(0x12f20f0d2aacc0914e8,24,58),(0x35ef9a95f95505f53c,25,25),(0x448bd9e2144307929c,25,32),(0xe4ac0a6710b2b5ab06,25,47),(0x29fbe336da2d12b1c3e,25,57),(0x5a166054465f8aa5a,25,58),(0x4a4274a4cf2a972b0c,26,43),(0x6ba94241877c85844,26,52),(0xb5da7bfba58a6ec26e,26,56),(0x18ed06ad969f878bca,28,58),(0x321839a27178f5ca52,30,56),(0x1fda5703b68abd09e4,31,31),(0x1299b8a0196e571454e,31,50),(0xa201db95adca11872,31,56),(0x5ac46cba0833f3786c,31,57),(0x16f2d902bc313eeb526,32,43),(0x9582bd21b7fdd5320,32,46),(0x195bf76c79406f15bce,32,47),(0x17954c765294730c5f2,32,49),(0x63c01bce8779f2031a4,33,36),(0xf02d5dc82319d72a,33,40),(0xe89a7ea0f0c83547f4,33,46),(0x6294e54a315ed5dade,33,52),(0x69c0fa582106646384,33,56),(0x4445e1fd0e7e9ee1e94,33,57),(0x605fb471c7ef6ad98c,36,38),(0x2e61032ff696ba3db8,38,57),(0x31759b5ddeb260ccb,40,50),(0x126d54626e8c7e19b9,40,56),(0x2d770a457a9adab195,40,58),(0xf68bbc48d00d26bb1,41,58),(0x57ebc105d44868ee86,43,43),(0x14a5e4796e675b7bb3,46,47),(0x18a64e45b459aedc587,46,48),(0x23e551f6259370cf65a,46,49),(0x5eea613d4e349e4c0f,47,55),(0xcf79aab73a43bf4d7e,48,57),(0xc4ca6721cafba7ebba,49,51),(0x12f4e5940de519b21a,49,58),(0xc96ff2dbab2228e4e,50,51),(0x575be248685568ccc0,51,51),(0x162ba9f2970b7f2fa80,54,54),(0x15d90568a69004a4979,55,57)]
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
theorem conclusion : AffineWireTree.Solves t4979 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4979

namespace W113Vega13.C00.N4981
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4981
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4981.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3c406,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c0401350224020306]⟩,⟨2,7769,0x1001010101120,[.raw 2 0x1f7775f 12 0x131020c0203060135022404]⟩,⟨2,0x37d71,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,7432,0x110101210001,[.raw 2 0x35dddfd 18 0x138012f012c022402230a0131020c020306]⟩,⟨2,46419,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02012f012e012c020008]⟩,⟨2,22749,0x110101210000,[.raw 2 0x35dddff 16 0x13602240223060131020c0203020008]⟩,⟨2,27167,0x1001210111001,[.raw 2 0x1f7757d 14 0x13401320131022402030a013002]⟩,⟨2,84874,0x110201000110,[.raw 2 0x35fdfd7 14 0x13002013401320131022402030a]⟩,⟨2,0x23bab,0x110101000210,[.raw 2 0x35ddff7 8 0x130020139020004]⟩,⟨2,231,0x1020110100100,[.raw 2 0x1fd77df 8 0x133020135020304]⟩,⟨2,40812,0x1010210100100,[.raw 2 0x1df77df 10 0x1330201380203020106]⟩,⟨2,9986,0x1010210101100,[.raw 2 0x1df775f 10 0x1330203040138020104]⟩,⟨2,3889,0x100101210001,[.raw 2 0x37dddfd 31 0x13802240223060539283705340531282f052e052d01270c1a121602105017]⟩,⟨2,63291,0x100101211001,[.raw 2 0x37ddd7d 35 0x138022402230203080a36053319310530142f0a2e0a2208160210040e060d0a0c2d19]⟩,⟨2,49206,0x101201010011,[.raw 2 0x377ddf5 10 0x1380201040133020304]⟩,⟨2,14318,0x121001010011,[.raw 2 0x377ddf5 8 0x135020133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4981.length) := [(0x1cd86d,0,0),(4402,0,1),(4941,0,2),(4519,0,3),(4760,0,4),(4330,0,5),(4273,0,6),(4684,0,7),(4316,0,8),(4229,0,9),(4449,0,10),(5062,0,11),(4955,0,12),(0x34464b,0,36),(0x1f7d0,0,43),(2360,1,1),(4343,1,2),(4478,1,3),(4602,1,4),(4348,1,5),(4543,1,6),(4448,1,7),(4554,1,8),(4593,1,9),(4839,1,10),(4344,1,11),(4473,1,12),(2811,2,2),(4510,2,3),(4309,2,4),(4849,2,5),(4568,2,6),(4305,2,7),(4239,2,8),(4222,2,9),(3790,2,10),(5139,2,11),(4734,2,12),(0x1639fa,2,36),(2291,3,3),(4528,3,4),(4529,3,5),(4510,3,6),(4515,3,7),(4541,3,8),(4533,3,9),(4488,3,10),(4510,3,11),(4500,3,12),(0x125f05,3,15),(41769,3,20),(0x69346,3,21),(6309,3,38),(8329,3,41),(0x17b739,3,49),(0x551ab,3,51),(2489,4,4),(4026,4,5),(4219,4,6),(4688,4,7),(4483,4,8),(4392,4,9),(5029,4,10),(4672,4,11),(4917,4,12),(2650,5,5),(4933,5,6),(3830,5,7),(4539,5,8),(4632,5,9),(4059,5,10),(4376,5,11),(4318,5,12),(2399,6,6),(4083,6,7),(4604,6,8),(4613,6,9),(4408,6,10),(4309,6,11),(0xe51eb,6,12),(1056,6,40),(0xf1138,6,55),(3252,7,7),(4520,7,8),(4533,7,9),(4011,7,10),(4860,7,11),(4239,7,12),(2327,8,8),(4663,8,9),(4659,8,10),(4267,8,11),(4339,8,12),(2350,9,9),(4552,9,10),(4202,9,11),(4241,9,12),(2851,10,10),(4195,10,11),(4859,10,12),(2610,11,11),(4922,11,12),(2583,12,12),(0xbe33b,12,13),(22570,12,14),(0xd36ff,12,31),(0x3180b,12,32),(0x6a303,12,57),(0x2c3cd,13,55),(0x888ad,14,36),(2172,14,40),(53697,18,36),(0x27893,18,56),(0x56a06,18,57),(0x28761,22,43),(37530,22,57),(1952,23,36),(0x42b2e,23,55),(0x22dc9,25,56),(91048,28,56),(53750,30,56),(0x2d931,31,36),(5256,31,40),(0x3293b,31,55),(0x12abfc,32,36),(86705,32,52),(5816,33,40),(0x3cd1f,33,55),(0xa3d81,34,51),(0x216543,34,56),(0x48ce02,34,57),(0x1ba96c,35,36),(0x1b92a5,35,43),(0x1bad0,35,47),(0x1e7405,35,49),(0x114b48,35,51),(0x33222,35,56),(0x1450c6,36,43),(0x1a7966,36,51),(0x1a5c5f,36,52),(0x11fb25,36,56),(0x1bed56,36,57),(44710,40,47),(9625,40,51),(60586,40,56),(55284,40,57),(0x3becc,43,45),(0x6f9c7,43,46),(0xf44c8,43,48),(10433,43,56),(0x86b7e,46,46),(0xa6c69,46,47),(0x5a0e9,46,51),(0x20de5,46,56),(74188,47,55),(0xcb93b,49,51),(0x24839,49,56),(0xca3ec,51,51),(0x8c939,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(67500,![2,-1,1,0,1,-2,-2,4,-1,-1,-1,3,1]),(41,![20,-6,13,0,10,-19,-15,40,-8,-10,-14,26,10]),(409,![5,-12,39,0,-23,31,13,-16,-7,-5,-40,14,-5]),(322,![21,-3,13,0,18,-2,-5,-40,-9,-14,24,17,36]),(7246,![3,-1,-3,0,2,4,0,1,-2,-1,-1,-2,1])]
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
theorem conclusion : AffineWireTree.Solves t4981 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4981

namespace W113Vega13.C00.N4983
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4983
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4983.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1744729ec480860f176a7c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x80d988094625ce6f65582,0x110201000110,[.raw 2 0x35fdfd7 14 0x13002013401320131022402030a]⟩,⟨2,0x5032fc04f07c0668c1658,0x110101010021,[.raw 2 0x35dddfd 12 0x1390204040131020c020306]⟩,⟨2,0x3a811b1d07842530ee1b8,0x110101211001,[.raw 2 0x35ddd7d 29 0x143905320f2b01280a23062106200419021704160a0323170131020c04]⟩,⟨2,0xae7203d2399318bd7c980,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x4fc646fef0041325d7ca4,0x110101001021,[.raw 2 0x35ddf7d 25 0x1390203040a310530052f052b021a02190218040d0a0c0f13]⟩,⟨2,0x60cdda2193d3ed4b05db8,0x110102000110,[.raw 2 0x35dffd7 8 0x13002013a020004]⟩,⟨2,0xc08aaebff9f02b9dc41c0,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c0401390204020306]⟩,⟨2,0xa3dc12e33e03ac3b27484,0x1001010101120,[.raw 2 0x1f7775f 12 0x131020c0203060139020404]⟩,⟨2,0xa6c93f4323a4302a25b4a,0x2100111100,[.raw 2 0x3fdf55f 14 0x1380131012f020308012c020c04]⟩,⟨2,0x1305b33a1f920ab862eb4,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1340131012f06012c02]⟩,⟨2,0x46ac46591a564b3fc45b4,0x110101210000,[.raw 2 0x35dddff 35 0xa3a193905370a360a330532052f142b0a2304200419020d1e190131020c0203020008]⟩,⟨2,0x26ac806d81c657bf32686,0x110101211000,[.raw 2 0x35ddd7f 31 0x3c3a41391e3705321e2f232b012832220a210c200a035a170131020c020006]⟩,⟨2,0xfd7e4fa8a0c14217eb02,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x8908b585e40ba3c593cc2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xaad6fed98439ceef67e8,0x112001010011,[.raw 2 0x35fddf5 12 0x13502013401330131020308]⟩,⟨2,0x4267ad0bfecab9d793cde,0x1001210110001,[.raw 2 0x1f775fd 12 0x13401320131022408012d02]⟩,⟨2,0x102e925fffc65e3e45140,0x1001010200111,[.raw 2 0x1f77fd5 31 0x131020c0200063c3a41391e3705321e2f232b012832220a210c200a035a17]⟩,⟨2,0x655c9d57986d7238a7294,0x121001010011,[.raw 2 0x377ddf5 8 0x135020133020304]⟩,⟨2,0x2c1fb9c68e009c0d19ca4,0x1011011200011,[.raw 2 0x1d75ff5 27 0x32391437142f0228012702201e19141614150214020d7d17012b02]⟩,⟨2,0x44ded6373c96c96613600,0x100101211000,[.raw 2 0x37ddd7f 29 0x13a0139012b0605391435143305320531052f012a0a1a0a16020e3715]⟩,⟨2,0x1dc4dbcb474c786f3904a,0x1021010111001,[.raw 2 0x1f7757d 8 0x132020304013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4983.length) := [(0x103e09c29287b4dee5ea1c,3,15),(0x16029cfb0a79777dff5360,3,31),(0x7840eb73cc98749e7e0d2,3,38),(0x2df55329dbcdf0e8df5d4,12,26),(0x17e97c9ce0a89cb508ecac,13,13),(0x318521c70cec87b178384,13,31),(0x1c20dad85537cf3b00c95e,13,52),(0x6d1368f03d63ecdf063e6,13,57),(0x10fbd6ab04ffd8a12eef8,14,23),(0x9d526fa1868192a56b8dc,14,36),(0x1af524026163812853b8,14,40),(0x2e07e40fc1a29c8493fcc,14,52),(0x27b7e4298f7ed61b43fafc,14,57),(0x866d891970232c98cc7c8,15,31),(0x98c3c44f7fbe8cd14b188,15,43),(0x19e6412a88e81abc076b66,17,43),(0xc099c5500541b8723912,17,58),(0x19be00b012f8b759a4728,18,43),(0xb89d3ce0496c19a2145b6,18,58),(0x1cb76758cd505367bcfd6,19,56),(0x87f2c49291d05c2fb11f6,21,49),(0x568ad0ae16ddac14b7e98,21,51),(0x6842d2ff0f49fa22873e8,22,31),(0xe52307e355c98a9d7246c,23,35),(0xee46332efd0b4d4af79c2,23,56),(0x189606630634ad7de8ec2,24,40),(0x6b62422344920c5951684,25,35),(0x3a4657fbd6f7e6c6e4174,25,46),(0xb1909ca4bc21cda46fbd4,25,47),(0x2909c1770418b2b8b81fa8,26,35),(0x7543fdbaa4bc040518fac,26,43),(0x15fd7d0858d6c4b604b08,26,52),(0xc51ae3fbf8ab11a9932a,28,49),(0xce562502930fb76748590,28,51),(0x1326bad34a65de8bb11804,28,58),(0x8a9dc47e95c61e2121dd4,29,49),(0x17bca75ddc070a0ebcfaa0,29,56),(0x3144f477799b5069068e88,29,58),(0x96fcd2dede8b910c01b60,30,47),(0x334951442da2654e33cc,31,40),(0x1f6e7c3d98e5f14effb76,31,52),(0x6d3bdb1dfa8f9c4c26330,32,32),(0x2127325530573e7b11b19a,32,43),(0x1e9c601da1a8db8039c90,32,47),(0x10c8f572f8639d2e1c926a,32,49),(0x1e396c5034ac9439fbc08,32,56),(0x151162f047ec1c75a64c0,33,40),(0x548e6e625e1974ac62b28,33,43),(0x105c98ce32edae0140bca,33,52),(0x827883a851ee48ecd4fdae,33,57),(0x8cb8a275eaddb7127022,35,42),(0xa4e28445f133abbb3ddd2,36,38),(0xa081d1ceb692cb1cc35c,38,56),(0x3bb08c1d72efef0240bc5,38,57),(0x26365f75b4fa71140a658,38,58),(0x1a3f5bac3daeb40d1077a,39,47),(0x25838def1a36e9d567523,39,58),(0x3cabbffe1a2c3084854f2,40,50),(0x6f05830606a8c1dfb0af,40,51),(0x4076e57f70b2d988f880,40,56),(0x2cce20c2c1b0baf07208f,41,56),(0x5c6371a5deaa6ac6ae01,42,47),(0x15ffa28f3753b3abf8ec7,42,49),(0x2882200c7d0fbda4405fa,42,51),(0x3b45dc37ece7ccc52c07,42,58),(0x17f34b75963f7da74c68c,43,43),(0x14f8323b40b55ff84a27de,46,49),(0x1a150ff445d457b0952de7,49,57),(0x4e131b972f20c109fb0d50,54,57),(0x28e16f402e832c186332b0,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4983 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4983

namespace W113Vega13.C00.N4985
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4985
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4985.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x29e621ef63d72ca126cae4,0x110101011200,[.raw 2 0x35ddd7f 10 0x13b020131020c020006]⟩,⟨2,0x13e0250d0e49b6c808ffee2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x13cb074662540f4a7ea23e,0x110101010021,[.raw 2 0x35dddfd 12 0x1350224040131020c020306]⟩,⟨2,0x3785cd001240a2f710f37a,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b0232391437142f0228012702201e19141614150214020d7d17]⟩,⟨2,0x1ac5aa8043db63d0551f00,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x1e0ac9482dd66a6c91b562,0x110101000021,[.raw 2 0x35ddffd 21 0x139020537052f052e052d052b061a0218020d0f11]⟩,⟨2,0x58117dff2ec3a3675571aa,0x110101001021,[.raw 2 0x35ddf7d 25 0x1390203040a310530052f052b021a02190218040d0a0c0f13]⟩,⟨2,0x5aa6637c34aacf2c1590c6,0x110101210001,[.raw 2 0x35dddfd 33 0x2d3a1e390a3805330f320a2b02280a231c201819020f140055190131020c020306]⟩,⟨2,0xa9a5f131fea7188f2d4bb2,0x110201000110,[.raw 2 0x35fdfd7 14 0x13002013401320131022402030a]⟩,⟨2,0x4f8f32448c8d86183617f4,0x110102011100,[.raw 2 0x35dfd5f 8 0x13b02012e020004]⟩,⟨2,0x94e0663c22c6168651304,0x110210000111,[.raw 2 0x35f7fd5 14 0x13a0207040138012f012e020308]⟩,⟨2,0x3782dccf475779646d1554,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201340131012f06]⟩,⟨2,0x2ade0382d659c3435cfd3a,0x2100111100,[.raw 2 0x3fdf55f 14 0x1380131012f020308012c020c04]⟩,⟨2,0x134bcd44bf32d621038964,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2114a3a146c68f29c47b0c,0x1001010100120,[.raw 2 0x1f777df 12 0x131020c0401350224020306]⟩,⟨2,0x8532f7722aed284d07b03e,0x1001010101120,[.raw 2 0x1f7775f 12 0x131020c0203060135022404]⟩,⟨2,0x3171ca805c93aff42d7382,0x1001010200111,[.raw 2 0x1f77fd5 16 0x131020c020006013602240223020308]⟩,⟨2,0x2a766da44ea141cb625994,0x121001010011,[.raw 2 0x377ddf5 8 0x135020133020304]⟩,⟨2,0x2699d9c56e969df4daf06,0x1112011000011,[.raw 2 0x15f5ff5 14 0x12c020c0401380131012f020308]⟩,⟨2,0x23a2e2f6c594f17d53804a,0x1001201110000,[.raw 2 0x1f7d5ff 14 0x138012f012e06013a0207020306]⟩,⟨2,0x29272219294aea1d895812,0x1001210110001,[.raw 2 0x1f775fd 12 0x13401320131022408012d02]⟩,⟨2,0x2321fa7c9cc07620cbc99c,0x101201010011,[.raw 2 0x377ddf5 10 0x1380201040133020304]⟩,⟨2,0xd552dd548106d856db734,0x1011011200011,[.raw 2 0x1d75ff5 27 0x32391437142f0228012702201e19141614150214020d7d17012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4985.length) := [(0x6fbc9dc3d2d5a67d9b32b4,0,40),(0x261c7fd5eacef4863b44f54,3,31),(0xa8c6ed9507c82e348d8568,3,38),(0xfa6a99e11ce9e2c681b024,13,13),(0x448fee3f892e6748f69aa0,13,31),(0x12a551b379fdbd53b5bc106,13,52),(0x606da5de72037c14382874,13,57),(0x926e8e45223ec7f567c6c,14,26),(0x2ee13906f7548a87bf7ac2,14,52),(0x12c7ffadfa53bbd62bc149c,14,58),(0x5a4a6666c9593e42d83d0c,15,31),(0xe89a320b12691ac41f2fdc,15,43),(0x55b707dbf802e0e768cc76,16,59),(0x92f89ea94683538b09bae2,17,43),(0xd5f738b8ca6b73c38e464,18,25),(0x8f3ff1459a3c5860ee5f58,18,47),(0x83224218462b31188d1bf6,19,43),(0x678075b2405e9222f5f38a,20,46),(0x35b9dc1de45b5dcb423306,20,55),(0x506e8098d166dc3391b71e,21,51),(0x133147733357d50af8c078,22,22),(0x137487760553f80b01b170,22,31),(0x15999571bb5547d3952c70,22,51),(0x9efefbeb55748ead3fdc44,23,35),(0x62d0bb6d07ab46b946d30,23,40),(0x1b58641ab5ee613543346a,23,50),(0xe4c2217713c70a377912e,24,40),(0xa24bf1e56640bac356c602,24,46),(0x40a67c5b5022bac20408e,24,55),(0x6facb41fb12c37aa5a258a,25,46),(0x316054684a74df5d48e94c,25,54),(0x96537417ceb4caf3f10c04,25,57),(0x10c8016ab1d832522ecfe28,26,35),(0x9c2d4f2ea6c36e23551ce,26,40),(0x1967cbbbe431dc06eee97ec,26,43),(0x44f0bf1ff225174d11c322,28,49),(0x21bd16d2bc03994be6c7d6e,29,46),(0x1b68d64613b4d474f89114,29,55),(0x1478be9640444ace928deac,29,56),(0xc4bfb309dfa3536fd1a786,29,59),(0x39f765a039b4d9a0bceaf4,31,55),(0x128808ff01a63fddc0d6de4,31,58),(0x13983a18e66e6900b59e936,32,43),(0x7f96d208d44dd9d95d51ee,32,47),(0x838bdb0cf2851fd8388602,32,49),(0x124f79d931263e17bc256c,33,43),(0x15175b9539caaec36d4000,33,55),(0x3bb546b48408821d89b2858,33,57),(0x119b9fd3f50e3420976f1c,35,42),(0x57bdc8a0c17c72168d48da,36,38),(0x10d26d56fade4cef1060b9,38,43),(0x2b064be490bc822d161c4c,38,46),(0x4b4d7698fe37de1f2bd15e,38,57),(0x17100d50b42d02a3b185c6,39,47),(0x1a3e5b842f1fb9abc1a98,39,49),(0x158f5a6d18162d2a7af034,39,59),(0x152befa2d8c00a70a0cee0,40,49),(0x2eca9eea0a3deddec0aedb,40,50),(0xf69c62bd4eb2801ef7d1b,40,51),(0x1c98ceec54eb77e58b9279,40,56),(0x6e878dc18859992a67cc4a,40,59),(0x32ebdb44313edf00cfe49,41,46),(0x12746a188e811dcdcfaea5,41,56),(0x7d248b1866596c7776af5,41,57),(0x2f6311cd22b4632d5a3a1,42,49),(0x193a25bc472af54337d33d,42,51),(0x71749578d3e18fb5e892e5,49,49),(0x9485b30aaa1c91d7163eee,52,52),(0x25f24904e712e243045b20,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4985 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4985

namespace W113Vega13.C00.N4986
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4986
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4986.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x162e60d4,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013b020404]⟩,⟨2,0x83a4eeb,0x110101011120,[.raw 2 0x35ddd5f 21 0x537052f052e052d052b06210218020d0f11013b02]⟩,⟨2,0x6b6223e,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013b02]⟩,⟨2,0x563a5e2,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1340131012f06012c02]⟩,⟨2,0x1419d77c,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b020f3b19390f370a340a2e012804160410140e0e0d0a0c1e036419]⟩,⟨2,0x35eb2,0x110101011021,[.raw 2 0x35ddd7d 12 0x13502240203060131020c04]⟩,⟨2,0x42e3080,0x2100111100,[.raw 2 0x3fdf55f 35 0x1380131012f0203080f3b19390f370a340a2e012804160410140e0e0d0a0c1e036419]⟩,⟨2,0x26ce188,0x1001210110100,[.raw 2 0x1f775df 23 0x1e3a05360533052b01260e191018020e28110139020304]⟩,⟨2,0x472988b,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x37e1dad,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201340131012f06]⟩,⟨2,0x290a68,0x110210001111,[.raw 2 0x35f7f55 14 0x13a02070203060138012f012e06]⟩,⟨2,0x8edae8f,0x1001010110021,[.raw 2 0x1f775fd 8 0x13b020404012d02]⟩,⟨2,0x16674071,0x1211011000011,[.raw 2 0x1d75ff5 29 0xf3b19390f370a340a2e012804160410140e0e0d0a0c1e036419012b02]⟩,⟨2,0x5270b3b,0x110200000111,[.raw 2 0x35fffd5 25 0x13a020536232e01280a240a2102200e180417020d14032d15]⟩,⟨2,0x1a5c5e6,0x1001201110000,[.raw 2 0x1f7d5ff 14 0x138012f012e06013a0207020306]⟩,⟨2,0x3a7f10,0x112001010011,[.raw 2 0x35fddf5 12 0x13502013401330131020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4986.length) := [(0x570d1d29,2,51),(0x164629390,2,59),(0x5bd02694,3,13),(0x55287896,3,14),(0xa913c5a,3,15),(0xbd5539e,3,24),(0x5a01615c,3,31),(0x7bc5f000,3,32),(0xf552adb4,3,33),(0x184668f89,6,54),(0x631c21a,6,56),(0x57cb1a90,6,58),(0x3f9fc394,7,47),(0x6cd21b32,7,50),(0x59472d64,7,54),(0x5217b90,12,13),(0x173fc6ba,12,33),(0x10721e84,13,13),(0x15fcb902,13,50),(0x3568c5b,13,52),(0x5446d56,14,14),(0x2bf97204,14,45),(0x116905d5,14,52),(0x19672ad7,14,57),(0x1d7a046e,14,58),(0x22f9e206,14,59),(0x3bf59c8,18,24),(0x1988efae,22,24),(0x1271153a,22,31),(0x870e82,24,40),(0x5932a3df,24,45),(0x361f63b,24,47),(0x16fa8ce4,24,51),(0x4166b1e7,24,52),(0x99b2432,24,54),(0x11c0d0c1,24,57),(0x9960d04,25,25),(0x29484350,25,35),(0x4bd06dd,25,43),(0x9c52ceb,25,47),(0x508260e,25,49),(0x2a47e3cd,25,54),(0x3caff3c,25,56),(0xce79cb5,25,57),(0x1ab145d,25,58),(0x2062decb,25,59),(0x3b6bf19e,26,35),(0x2be699f4,26,43),(0x1db5f8cf,26,51),(0x31b028ff,31,51),(0x16cb0e65,31,54),(0x15c39f0a,31,55),(0xcb98d84,31,58),(0x21f3acd,32,40),(0x4420307f,32,43),(0x43af6ade,32,47),(0x42cc9989,32,49),(0xc82b4b2,32,56),(0x8a90ede2,32,57),(0x3bd69de1,33,43),(0x14867838,33,52),(0x6d257886,33,57),(0x17c5eccc,33,59),(0x46f325b9,35,47)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t4986 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4986

namespace W113Vega13.C00.N4989
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4989
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4989.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x15e962634daacf6ec0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x22dab1178c03ffa10,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02012f012e012c020008]⟩,⟨2,0x402029bd24c2e1630,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xd532800a91af2ff10,0x1001010100210,[.raw 2 0x1f777f7 10 0x131020c040137020004]⟩,⟨2,0x1c29dbef05880e0dde,0x1000210101100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,0x1028b03eab9774a52,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13502012c020404]⟩,⟨2,0x5a5af7f23e72ec3d0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1340131012f06012c02]⟩,⟨2,0xe151e2d702ce8ed0,0x1010200110,[.raw 2 0x3f77fd7 29 0x1310205300a2f052d0228322446230c21041d02160612460c0a003c19]⟩,⟨2,0x40531b46ca9e17b80,0x110201000110,[.raw 2 0x35fdfd7 23 0x13002143505340a32052c052b061d021a021914030f13]⟩,⟨2,0xd6c8d23545b0b6580,0x2010101110,[.raw 2 0x3ff7757 12 0x13102030401340132013006]⟩,⟨2,0x17527ca8253e86eb0,0x1000120110100,[.raw 2 0x1fdf5df 10 0x136022404012c020304]⟩,⟨2,0xd3fea611cc4b7ffe0,0x1001010110201,[.raw 2 0x1f775fd 8 0x136020004012d02]⟩,⟨2,0xcd0dffdcf1744550,0x110101001210,[.raw 2 0x35ddf77 8 0x12d020136020004]⟩,⟨2,0xb73e60309a5f80950,0x110101011200,[.raw 2 0x35ddd7f 10 0x137020131020c020006]⟩,⟨2,0xbd63d507d7e0ce4a,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013502]⟩,⟨2,0xcad2c7ef78a34b90,0x10210100110,[.raw 2 0x3df77d7 12 0x131012f012c022408013402]⟩,⟨2,0x2d4abc09e8535380,0x1112101010001,[.raw 2 0x15dddfd 12 0x13401320130060131020304]⟩,⟨2,0x4120d8ec787f2596,0x111001210011,[.raw 2 0x357ddf5 25 0x322c012902842328203e1d141a141614130a0d01cd13013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4989.length) := [(0x3e2678e05bd6a470a0,0,28),(0x627c865ac85d902a0,0,33),(0x1e8ed5c2b1466446e0,3,13),(0xa85dfd53751860b00,3,15),(0x1e8327341657042940,3,26),(0x15ad2de0a836999800,3,30),(0x722bcbb7cf3917000,3,31),(0x9f52bccc9ec77c1f0,3,38),(0xb6aeb3b09d3b68e0,3,41),(0x28b68a6d2c7a7ed8d0,13,52),(0x1fd9fd88f73c166a0,14,14),(0x9edc8d2e0110746e0,14,22),(0x242e58f86ed4eae20,14,34),(0x28d749a6cb95743190,14,44),(0x183ad3f87fe1adf40,16,22),(0x5ebbff1962f601ef0,16,52),(0x19c0f8a1d33bf19310,16,55),(0x128fb4d7e4e15fadbc,17,53),(0x1dd7859f5cb1fcc740,18,43),(0x1641d1f8c7688753a0,18,47),(0x1b60c1add94b9c9860,18,49),(0x1d77fbbea457b7d40,18,50),(0x14e9aa73a846455aa0,18,54),(0x3849c7c15c124e9c0,19,47),(0xc00e2e88c1a426390,19,52),(0xed7e133e5c4261b20,22,22),(0x26b2ade46795b6720,22,31),(0x33562d58dfc776b400,22,43),(0x27566646217c5f25cc,22,53),(0x4e48f1570d57a5e60,23,28),(0x198ebf58b1c79c750,23,53),(0xc1d840385a1ec5400,24,35),(0x320942a72c520fa20,24,49),(0x66477f7b1333b8e00,25,28),(0x2994289b6bce1200,25,40),(0xb32204cb3b33e3800,25,50),(0x5713bc87102f408e98,26,53),(0x27a75a4b6e2b9aba0,28,28),(0x2d2c923eac644c5820,28,29),(0xc989fff45afadded0,28,43),(0x86853741da2f0ca10,28,47),(0x3cc8728ee13465790,28,49),(0x5cd00cb9d741cad80,29,35),(0x168c81beec2c0a58b0,29,47),(0x3a7e5e65506808c0c0,29,49),(0x1e240a0b269859e50,29,50),(0x3ea0a3c4934adb9f0,29,54),(0x1c464492842adb2ee,30,53),(0x1ab6d74ab4299d80c0,31,43),(0x2791ea12c61e3296ce,31,53),(0x72a9b860e08d06700,32,32),(0x3033f0595d2c41c74c,32,53),(0x5ae9a3632e69928960,33,35),(0x1375876870698a3020,33,43),(0x1310c1bde8a4835ac40,34,54),(0xc5394922f02466780,35,38),(0x60525703fece3bd10,35,40),(0xbe25ef82b4b5dfbc20,36,55),(0x3e86b4b348a4f9f10,38,53),(0x29cdc3444392232d8,39,49),(0x122515cdebc88b988,40,50),(0x78c20e0316acbafeb,40,53),(0x16e63b3be3b860008,40,54),(0x3c390ade4c7552a60,40,55),(0x9819f61e7a7c0600,41,52),(0x7987dde8660d79503,42,53),(0x1b3ada5a65631fb5c8,43,43),(0x1468ed8120f34ce9d8,46,47),(0x33bac1dc5378f89820,46,54),(0x6bbd3c4d5253f09d28,46,55),(0x202f60d39e0031ee18,47,48),(0x497e140aa3ead08ad0,48,48),(0x220004280e2f6c3078,49,49),(0x1389f552d8d46277c,53,53)]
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
theorem conclusion : AffineWireTree.Solves t4989 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4989

namespace W113Vega13.C00.N4990
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4990
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4990.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1c873ad49d8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x70f56b4e90,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2a1e163094,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020404012c02]⟩,⟨2,0x144c8117100,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1340131012f06012c02]⟩,⟨2,0x2d03602864,0x1001010110200,[.raw 2 0x1f775ff 8 0x13602012d020004]⟩,⟨2,0xd13d4172a8,0x1000210101100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,0x2ec7368b44,0x1011011200011,[.raw 2 0x1d75ff5 12 0x137012f012c020608012b02]⟩,⟨2,0xe88ac11000,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020137020404]⟩,⟨2,0x7d23698998,0x1001010110201,[.raw 2 0x1f775fd 8 0x136020004012d02]⟩,⟨2,0x8d3e750ed4,0x1001010111201,[.raw 2 0x1f7757d 10 0x1360203020006013002]⟩,⟨2,0x40b557f820,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013502]⟩,⟨2,0xc2f2b17888,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x862c773b0,0x2010100110,[.raw 2 0x3ff77d7 10 0x131020134012f012c06]⟩,⟨2,0xd57f743f1c,0x2010101110,[.raw 2 0x3ff7757 12 0x13102030401340132013006]⟩,⟨2,0x88cbedafb8,0x1010200110,[.raw 2 0x3f77fd7 33 0x131023c373c30412f0a2801822401fa234c2102151c120210020d01f00c01ff19]⟩,⟨2,0x1e7c1cbc34,0x1001010100021,[.raw 2 0x1f777fd 8 0x13702012d020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4990.length) := [(0x88245c5bafa,0,43),(0x8c77215b804,0,52),(0x92c46e71898,3,13),(0x37ecd8ae8d8,3,15),(0x202a61011c0,3,17),(0x275469ce4c0,3,24),(0x1a482dd3fb0,3,26),(0xa4801926244,3,43),(0x41b47291f38,3,54),(0x668ef28a056,12,54),(0x6dd5b1ddb8,14,14),(0x5903120d20,17,47),(0x14d12dd6a48,17,53),(0x1fc870b812a,18,49),(0xdfebdb1518,22,22),(0xf08baae0b8,22,33),(0x6aeb8f4c4b0,22,53),(0x117f184b9d0,23,28),(0x4b901d3140,23,29),(0x1673ea44b0,23,47),(0x7cfbf2a1a2,23,49),(0x4f00c6597c,23,55),(0x19ed56065b0,24,47),(0xd137022c64,24,53),(0x1b1d4860a8,25,40),(0x4b452e54010,25,47),(0x1c8be0d3a6c,25,49),(0x232e006c40c,25,52),(0x3364aed42d8,27,53),(0x1223c5a58c8,28,29),(0x9399e8f4b8,28,32),(0x1605fb213e0,28,33),(0x193ea60ec10,28,43),(0x2fa39746e8c,28,49),(0x1bf632fd1e4,28,53),(0x76f8e12930,29,29),(0x329c085fb0,29,47),(0x12a15df482e,29,49),(0x2934874e58,32,32),(0x1be5a1267a8,32,35),(0x16e4f37d67e,32,43),(0x4296dbf05f0,32,47),(0x13959208364,32,48),(0xafdea5f1fc,32,49),(0x36f04f9f51c,32,53),(0x643f1263dc,33,43),(0x1c9e9502f94,33,47),(0x1c05f10cf54,33,48),(0x2afe18a2df0,33,49),(0x210f0d5e5a0,33,53),(0x78cb6d0ac4c,33,55),(0x5925b80a244,35,52),(0x484255891,39,54),(0x2b108a98e2,40,50),(0x21ae8bcca9,40,54),(0x23ca79d7f98,43,43),(0x6d1b74b6fa1,43,47),(0x6e1b6e2853,43,52),(0x52939bb5c3f,43,53),(0x52939bb5c3f,43,54),(0x2a7ea2391c0,44,50),(0xb3d1e80dc0,45,47),(0x7b3d072f4ee,45,53),(0x1143c5252e1,45,54),(0xc128c4d3a,46,46),(0x48bfd5e77e7,46,49),(0x15c307f26c7,47,49),(0x45713a6cd86,47,52),(0x33bd97c991d,48,49),(0x3e1667b0070,49,49),(0x36d4b99ee16,50,50),(0x2c07c0a50f2,52,52),(0xaa0db71120,52,53),(0xbe9991852c,52,55),(0x8eb8497a112,53,53),(0x1f7b10d62662,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4990 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4990

namespace W113Vega13.C00.N4991
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4991
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4991.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x184d5f877c112,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020404012c02]⟩,⟨2,0x45035cfed8532,0x1001010100120,[.raw 2 0x1f777df 10 0x131020c040136020404]⟩,⟨2,0x54a86280b2bce,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x32294fd340d8a,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1340131012f06012c02]⟩,⟨2,0xc3cc41f0d686,0x110100211100,[.raw 2 0x35dfd5f 12 0x132012d012b06012e020004]⟩,⟨2,0x1fe12280f9e0e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,0x3602e04bb81d8,0x110101011021,[.raw 2 0x35ddd7d 10 0x1360204040131020c04]⟩,⟨2,0xad93328fdea,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013502]⟩,⟨2,0x13aa1b597d544,0x1001210110100,[.raw 2 0x1f775df 17 0x533052b021d02190418020e0a0d013602]⟩,⟨2,0x2d0698ab0a2a0,0x110201000110,[.raw 2 0x35fdfd7 27 0x130020a360a3505340a320531052b021d021a02180217020d0f17]⟩,⟨2,0x5dc403d7a5cc,0x110201001011,[.raw 2 0x35fdf75 17 0x136020533052b021d02190418020e0a0d]⟩,⟨2,0x42f7f42c807ee,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xc52d1aa7f352,0x1001210111001,[.raw 2 0x1f7757d 27 0xa360a3505340a320531052b021d021a02180217020d0f17013002]⟩,⟨2,0x75a20ec539a2,0x110201011011,[.raw 2 0x35fdd75 12 0x13602040401340133013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4991.length) := [(0x9129ab15e6d68,0,14),(0x8603335bcf720,2,18),(0x690f8ad3f7f90,2,19),(0x34ac34caf14c00,3,13),(0x96ee04432d790,3,20),(0x6eee9c682886,3,39),(0x4b14912ddfb4,3,40),(0xccb36b60d2c84,6,29),(0xc8965351f310c,12,14),(0x887955e85955c,12,26),(0xe58fccc6e548,12,33),(0x3bdca4796e12c,13,13),(0x1657ae2fabadc,14,14),(0x2517e8e9ea9cc,14,22),(0x6f8ff56c6ae94,14,35),(0x6bb1d5b639ce8,14,51),(0xf7f89ccb2b36e,14,53),(0x2778e0a4fc95c,14,54),(0x35c0e7707d674,18,32),(0x73b419685e00,18,33),(0x11c98db3b65a0,18,49),(0x8b8dff6c151c,21,25),(0xe275aa3533ae4,21,35),(0x81ef6a47cd14a,21,49),(0x13b0d2592fdec,21,53),(0x13f8c49b01b28,22,53),(0x7cd4b53cb81a8,23,50),(0x228d97258c554,24,24),(0x22dad1c16e0ac,24,29),(0x9c0a83a89886,24,40),(0x49d930683a19a,24,46),(0x4f97bd9f09436,24,47),(0x2e9de5639eb0,24,52),(0x89edd1eb86ea4,24,53),(0x1bb33599da01ea,24,54),(0xfc0a847597f0,25,25),(0x197b85d7b0ba4,25,29),(0x257f762a77640,25,32),(0x62aa34a82942a,25,47),(0x84e7517155ee,25,48),(0x67138e940f2ec,25,49),(0x138b730780d22,25,50),(0xbfddf2e8de7c8,25,52),(0x112fc23037fa86,26,43),(0x68835691096fe,26,47),(0x89c9808bf5dc,26,50),(0x1ad5a2d279b8e,26,52),(0x1136c2a01639d8,26,53),(0x50e8ab3105ab0,29,32),(0x1e4f237f1d44c,31,47),(0x4e67d4b1f0e38,31,50),(0xb3fd63a76eb0,32,32),(0x11fda23793739c,32,43),(0xaa90759842218,32,47),(0x9009478a4791c,32,49),(0x398cde7874226,32,51),(0x18cf80165e648c,32,53),(0x1329f89ce9b4bc,32,54),(0x27e232989c3cc,33,35),(0x85c256a39ab4,33,46),(0x4ffc2c9e147a,33,47),(0x2d05a763f318c,33,50),(0x302b7d76523a6,33,51),(0x19ffb2250c4310,33,54),(0x231cebaf97a6,40,49),(0x8e4c6d9db2d0,40,50),(0x51f4aada870c,42,49),(0x89707b2d6d4,42,53),(0x2c77e24147e10,43,47),(0x89fa9e8db99cd,43,50),(0x63551283a4d46,46,49),(0x783dbaff110ce,47,53),(0x3e34c5cff070f,50,50),(0x6970d551f3bb9,51,53),(0x783dbaff110ce,52,52),(0xb5494ef335115,53,53)]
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
theorem conclusion : AffineWireTree.Solves t4991 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4991

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve4991 : AffineWireTree.Solves t4991 goal := N4991.conclusion
theorem solve4990 : AffineWireTree.Solves t4990 goal := N4990.conclusion
theorem solve4989 : AffineWireTree.Solves t4989 goal := N4989.conclusion
theorem solve4988 : AffineWireTree.Solves t4988 goal := AffineWireTree.combine t4988 l4988 goal solve4989 solve4990
theorem solve4987 : AffineWireTree.Solves t4987 goal := AffineWireTree.combine t4987 l4987 goal solve4988 solve4991
theorem solve4986 : AffineWireTree.Solves t4986 goal := N4986.conclusion
theorem solve4985 : AffineWireTree.Solves t4985 goal := N4985.conclusion
theorem solve4984 : AffineWireTree.Solves t4984 goal := AffineWireTree.combine t4984 l4984 goal solve4985 solve4986
theorem solve4983 : AffineWireTree.Solves t4983 goal := N4983.conclusion
theorem solve4982 : AffineWireTree.Solves t4982 goal := AffineWireTree.combine t4982 l4982 goal solve4983 solve4984
theorem solve4981 : AffineWireTree.Solves t4981 goal := N4981.conclusion
theorem solve4980 : AffineWireTree.Solves t4980 goal := AffineWireTree.combine t4980 l4980 goal solve4981 solve4982
theorem solve4979 : AffineWireTree.Solves t4979 goal := N4979.conclusion
theorem solve4978 : AffineWireTree.Solves t4978 goal := N4978.conclusion
theorem solve4977 : AffineWireTree.Solves t4977 goal := N4977.conclusion
theorem solve4976 : AffineWireTree.Solves t4976 goal := AffineWireTree.combine t4976 l4976 goal solve4977 solve4978
theorem solve4975 : AffineWireTree.Solves t4975 goal := AffineWireTree.combine t4975 l4975 goal solve4976 solve4979
theorem solve4974 : AffineWireTree.Solves t4974 goal := N4974.conclusion
theorem solve4973 : AffineWireTree.Solves t4973 goal := N4973.conclusion
theorem solve4972 : AffineWireTree.Solves t4972 goal := AffineWireTree.combine t4972 l4972 goal solve4973 solve4974
theorem solve4971 : AffineWireTree.Solves t4971 goal := AffineWireTree.combine t4971 l4971 goal solve4972 solve4975
theorem solve4970 : AffineWireTree.Solves t4970 goal := AffineWireTree.combine t4970 l4970 goal solve4971 solve4980
theorem solve4969 : AffineWireTree.Solves t4969 goal := N4969.conclusion
theorem solve4968 : AffineWireTree.Solves t4968 goal := N4968.conclusion
theorem solve4967 : AffineWireTree.Solves t4967 goal := N4967.conclusion
theorem solve4966 : AffineWireTree.Solves t4966 goal := AffineWireTree.combine t4966 l4966 goal solve4967 solve4968
theorem solve4965 : AffineWireTree.Solves t4965 goal := N4965.conclusion
theorem solve4964 : AffineWireTree.Solves t4964 goal := N4964.conclusion
theorem solve4963 : AffineWireTree.Solves t4963 goal := AffineWireTree.combine t4963 l4963 goal solve4964 solve4965
theorem solve4962 : AffineWireTree.Solves t4962 goal := AffineWireTree.combine t4962 l4962 goal solve4963 solve4966
theorem solve4961 : AffineWireTree.Solves t4961 goal := AffineWireTree.combine t4961 l4961 goal solve4962 solve4969
theorem solve4960 : AffineWireTree.Solves t4960 goal := AffineWireTree.combine t4960 l4960 goal solve4961 solve4970
theorem solve4959 : AffineWireTree.Solves t4959 goal := N4959.conclusion
theorem solve4958 : AffineWireTree.Solves t4958 goal := N4958.conclusion
theorem solve4957 : AffineWireTree.Solves t4957 goal := AffineWireTree.combine t4957 l4957 goal solve4958 solve4959
theorem solve4956 : AffineWireTree.Solves t4956 goal := AffineWireTree.combine t4956 l4956 goal solve4957 solve4960
theorem solve4955 : AffineWireTree.Solves t4955 goal := AffineWireTree.combine t4955 l4955 goal solve4956 solve4987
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
    have v4955 : Valid t4955 x := by
      refine push_valid 38 t4855 ⟨negLinear l4855, true⟩ x v4855 ?_
      change 0 < evalLinear (negLinear l4855) x
      rw [evalLinear_neg, e4855]
      exact neg_pos.mpr (hneg 1190 (by decide))
    exact solve4955 x (fun j => hw.nonneg _) (weights_mass w hw) v4955
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := W113Vega13.PhysicalCase.solution
