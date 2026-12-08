import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
def t5985 := AffineClosure.negative t3089 l3089
def l5985 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5986 := AffineClosure.positive t5985 l5985
def l5986 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5987 := AffineClosure.positive t5986 l5986
def l5987 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5988 := AffineClosure.positive t5987 l5987
def l5988 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t5989 := AffineClosure.positive t5988 l5988
def l5989 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t6055 := AffineClosure.negative t5989 l5989
def l6055 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t6056 := AffineClosure.positive t6055 l6055
def l6056 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t6057 := AffineClosure.positive t6056 l6056
def l6057 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,-1,1,1,1,1,1]
def t6058 := AffineClosure.positive t6057 l6057
def l6058 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t6059 := AffineClosure.positive t6058 l6058
def l6059 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t6060 := AffineClosure.positive t6059 l6059
def l6060 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6061 := AffineClosure.positive t6060 l6060
def l6061 : Linear 13 := ![1,-1,-1,-1,-1,1,1,1,-1,1,-1,-1,1]
def t6062 := AffineClosure.positive t6061 l6061
def t6063 := AffineClosure.negative t6061 l6061
def l6063 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6064 := AffineClosure.positive t6063 l6063
def l6064 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t6065 := AffineClosure.positive t6064 l6064
def t6066 := AffineClosure.negative t6064 l6064
def t6067 := AffineClosure.negative t6063 l6063
def t6068 := AffineClosure.negative t6060 l6060
def t6069 := AffineClosure.negative t6059 l6059
def l6069 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t6070 := AffineClosure.positive t6069 l6069
def t6071 := AffineClosure.negative t6069 l6069
def t6072 := AffineClosure.negative t6058 l6058
def l6072 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t6073 := AffineClosure.positive t6072 l6072
def l6073 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6074 := AffineClosure.positive t6073 l6073
def t6075 := AffineClosure.negative t6073 l6073
def t6076 := AffineClosure.negative t6072 l6072
def l6076 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t6077 := AffineClosure.positive t6076 l6076
def t6078 := AffineClosure.negative t6076 l6076
def t6079 := AffineClosure.negative t6057 l6057
def l6079 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6080 := AffineClosure.positive t6079 l6079
def l6080 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t6081 := AffineClosure.positive t6080 l6080
def t6082 := AffineClosure.negative t6080 l6080
def t6083 := AffineClosure.negative t6079 l6079
def l6083 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t6084 := AffineClosure.positive t6083 l6083
def t6085 := AffineClosure.negative t6083 l6083
def t6086 := AffineClosure.negative t6056 l6056
def l6086 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t6087 := AffineClosure.positive t6086 l6086
def l6087 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t6088 := AffineClosure.positive t6087 l6087
def t6089 := AffineClosure.negative t6087 l6087
def l6089 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6090 := AffineClosure.positive t6089 l6089
def l6090 : Linear 13 := ![-1,1,-1,1,-1,-1,1,1,1,-1,1,1,-1]
def t6091 := AffineClosure.positive t6090 l6090
def l6091 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t6092 := AffineClosure.positive t6091 l6091
def l6092 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t6093 := AffineClosure.positive t6092 l6092
def l6093 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t6094 := AffineClosure.positive t6093 l6093
def t6095 := AffineClosure.negative t6093 l6093
def t6096 := AffineClosure.negative t6092 l6092
def l6096 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t6097 := AffineClosure.positive t6096 l6096
def t6098 := AffineClosure.negative t6096 l6096
def l6098 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t6099 := AffineClosure.positive t6098 l6098
def t6100 := AffineClosure.negative t6098 l6098
def l6100 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,1]
def t6101 := AffineClosure.positive t6100 l6100
def t6102 := AffineClosure.negative t6100 l6100
def l6102 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6103 := AffineClosure.positive t6102 l6102
def t6104 := AffineClosure.negative t6102 l6102
def t6105 := AffineClosure.negative t6091 l6091
def t6106 := AffineClosure.negative t6090 l6090
def l6106 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t6107 := AffineClosure.positive t6106 l6106
def t6108 := AffineClosure.negative t6106 l6106
def l6108 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t6109 := AffineClosure.positive t6108 l6108
def l6109 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t6110 := AffineClosure.positive t6109 l6109
def t6111 := AffineClosure.negative t6109 l6109
def l6111 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6112 := AffineClosure.positive t6111 l6111
def t6113 := AffineClosure.negative t6111 l6111
def t6114 := AffineClosure.negative t6108 l6108
def l6114 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t6115 := AffineClosure.positive t6114 l6114
def t6116 := AffineClosure.negative t6114 l6114
def l6116 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,1]
def t6117 := AffineClosure.positive t6116 l6116
def l6117 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t6118 := AffineClosure.positive t6117 l6117
def t6119 := AffineClosure.negative t6117 l6117
def l6119 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t6120 := AffineClosure.positive t6119 l6119
def t6121 := AffineClosure.negative t6119 l6119
def t6122 := AffineClosure.negative t6116 l6116
def l6122 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t6123 := AffineClosure.positive t6122 l6122
def t6124 := AffineClosure.negative t6122 l6122
def l6124 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6125 := AffineClosure.positive t6124 l6124
def t6126 := AffineClosure.negative t6124 l6124
def t6127 := AffineClosure.negative t6089 l6089
def l6127 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t6128 := AffineClosure.positive t6127 l6127
def l6128 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t6129 := AffineClosure.positive t6128 l6128
def l6129 : Linear 13 := ![1,1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1]
def t6130 := AffineClosure.positive t6129 l6129
def t6131 := AffineClosure.negative t6129 l6129
def l6131 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t6132 := AffineClosure.positive t6131 l6131
def t6133 := AffineClosure.negative t6131 l6131
def t6134 := AffineClosure.negative t6128 l6128
def l6134 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t6135 := AffineClosure.positive t6134 l6134
def t6136 := AffineClosure.negative t6134 l6134
def t6137 := AffineClosure.negative t6127 l6127
def l6137 : Linear 13 := ![1,-1,1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t6138 := AffineClosure.positive t6137 l6137
def t6139 := AffineClosure.negative t6137 l6137
def t6140 := AffineClosure.negative t6086 l6086
def l6140 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6141 := AffineClosure.positive t6140 l6140
def l6141 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t6142 := AffineClosure.positive t6141 l6141
def l6142 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6143 := AffineClosure.positive t6142 l6142
def t6144 := AffineClosure.negative t6142 l6142
def t6145 := AffineClosure.negative t6141 l6141
def t6146 := AffineClosure.negative t6140 l6140
def l6146 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t6147 := AffineClosure.positive t6146 l6146
def l6147 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,1]
def t6148 := AffineClosure.positive t6147 l6147
def t6149 := AffineClosure.negative t6147 l6147
def l6149 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6150 := AffineClosure.positive t6149 l6149
def t6151 := AffineClosure.negative t6149 l6149
def l6151 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,1,1,-1]
def t6152 := AffineClosure.positive t6151 l6151
def t6153 := AffineClosure.negative t6151 l6151
def l6153 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t6154 := AffineClosure.positive t6153 l6153
def t6155 := AffineClosure.negative t6153 l6153
def t6156 := AffineClosure.negative t6146 l6146
def l6156 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6157 := AffineClosure.positive t6156 l6156
def t6158 := AffineClosure.negative t6156 l6156
def l6158 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t6159 := AffineClosure.positive t6158 l6158
def t6160 := AffineClosure.negative t6158 l6158
end W113Vega13.C00

namespace W113Vega13.C00.N6062
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6062
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6062.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x10f4c9e027c5e7b47ae,0x102001010011,[.raw 2 0x37fddf5 21 0x133020539053505300220041804140a0a0a030f11]⟩,⟨2,0x20ab3c388b9e48fca62,0x201001010011,[.raw 2 0x3f7ddf5 21 0x13302053905350530022002180410020f0a030f11]⟩,⟨2,0xfece8a87d4a9a7a628,0x1011011200011,[.raw 2 0x1d75ff5 25 0xf3905380a37052c0220021e021d0419041606141915012b02]⟩,⟨2,0x1994b377fa19e085a28,0x100201010011,[.raw 2 0x37fddf5 23 0x1330224040539053505300220041804140a0a0a030f11]⟩,⟨2,0x5d9bb669c32ce0d42c,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b020a3905370f350a340a30052f0a2e192c0127061604100c0d4b19]⟩,⟨2,0xac1af434e144bce492,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040139020104]⟩,⟨2,0x4db6a031dc4e1d34de,0x1211011000011,[.raw 2 0x1d75ff5 29 0xa3905370f350a340a30052f0a2e192c0127061604100c0d4b19012b02]⟩,⟨2,0x3bfbfc6f86a347b16a,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x8af54cb79bb140f43e,0x110100211110,[.raw 2 0x35dfd57 29 0xa37053605310530142b02210420021d0219081402100a011919013902]⟩,⟨2,0x59cd08272963efca34,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020304013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6062.length) := [(0x448cdce80e520b73b0c,3,13),(0x13290600b4a4f63e1b0,3,20),(0x10da4ad9f4c789dc50,3,38),(0x9d04c75132d7d82740,3,41),(0x1d0cf616ac640b2420,6,22),(0x1d45499e3fda7319be,13,48),(0x49b5bbab737887278b0,15,48),(0xa7b28391c28ebc636a,15,52),(0x163df5fcf870e4d8420,15,55),(0x415286bb376b05f3f5c,16,36),(0xaf6dae3dc2b2cdbd8c,16,52),(0xfb07e1a19b1625b6a0,19,36),(0x91da090f73edc4c19c,20,33),(0x25dd6d6c0a99b28b8,20,39),(0x5b565c88545467a30f6,20,57),(0x670d19116cb5fbc9ba,21,57),(0x3a1f3ba7bae8050b78,22,31),(0x5e66d5fa6f58647c50,22,32),(0x164817e01f101d3746c,22,33),(0x8ae7fa490d665b3338,22,36),(0x91881f8651c6e984a,22,51),(0x10b75f46f04063bdc9c,24,24),(0x14e7e92c46cc3d96dc0,24,32),(0x21bd3fc02ad9d4060c,24,38),(0xe3b1390974497e2c38,24,46),(0x1f8de3f8cef4a57c69e,24,54),(0x3e3b81afc58f1db83e,24,55),(0x26b6175ec04f0a17130,24,56),(0x230679c3fd2df2abd36,24,57),(0x18ee7a8311ccbebcaa6,25,48),(0x57a45b3f26d8979b1e0,25,57),(0x2dea59c753a236c32fc,26,51),(0x2169beb4380a72cf212,26,52),(0xa3a0e6b7b317421636,26,57),(0x11e01c099fbb25a7950,29,33),(0x2dcc0aff31937c9304,29,57),(0x1adec5af8dcbcea2be4,31,33),(0x15d05817cf7af17d99c,31,46),(0x44ac3b773c39d5f246,31,51),(0x1c719b3cd359c408780,31,55),(0x12c51beeb65f95e443c,32,32),(0x35c4bd47c5cfdf8c,32,38),(0x39b17f971c256a82a7a,32,53),(0x3d3df0d01a684c88cec,32,54),(0x4260fae36062b2428a,32,55),(0xf9d49b022dccf78b52,32,56),(0xc46326435f67299184,33,33),(0x374a106d54d74c8098,33,39),(0x1735125c85844aecfc2,33,46),(0x1a9e2b889e3dd0ca490,33,51),(0x9e3a1648c97d5ddf30,33,53),(0x8c17c247bcd37b698f2,33,57),(0x5e3ece6b123799a1ec,36,39),(0x376f2c7a15a8e3f9e2,36,42),(0x101a15dafa6e05a3952,36,53),(0x1b08ffb35bbadccbb,38,46),(0x2f89dfce7484184ab5,38,56),(0x23fcd4987ea0c3f497,39,51),(0x1c3c06e46fd46212e,40,48),(0x84df9cd697b1539bcf,42,51),(0x2b61693cb35f248f98,42,57),(0x2bc210a3b2c1681bc46,43,43),(0x53e9d8b1bf1434edd3,43,48),(0x62f363bdab952e631a,43,51),(0xcb8568c8f883cfd308a,43,52),(0x10172fadd7e9a8ebb45,43,55),(0x227de807f1c7e3a49d9,45,48),(0x4abd1188321355cb1a6,45,52),(0xe152523f1e1b20272d,46,46),(0x11ce41b778d45faad5db,46,53),(0xa39944d34e3cc5142da,46,54),(0x15d928b290e8fc779bc,48,48),(0x74b37cd1aa82f20d9d,48,52),(0x1f4ea12fecc70b857c,48,55),(0x9efa5c52591c41bc9c2,51,51),(0x2895191f6ce8e90dc39,52,54),(0x5151155f01bcdbff3a6,52,55),(0x11c7010604181a854b0,54,54),(0x504e96f5f2668e5abaf,54,56),(0x10956ebbdffd9c374f7,54,57),(0x30580091a88bee5138c,55,56),(0x7d14ede794d263f4d2b,56,56)]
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
theorem conclusion : AffineWireTree.Solves t6062 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6062

namespace W113Vega13.C00.N6065
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6065
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6065.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x72f6e56a53d5aadecc8,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b0205370a350a340a30052e052d0f2c012702190416060d2d17]⟩,⟨2,0x11b344c5548b3dda7c8,0x110101021110,[.raw 2 0x35ddf57 8 0x13a020104012d02]⟩,⟨2,0x5ddcb6a789b3251860,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d02013a020104]⟩,⟨2,0x6863c15a09dd144dea8,0x100101011002,[.raw 2 0x37ddd7f 29 0x13b022339053505320f30052f232d012a142202180e16161504145f19]⟩,⟨2,0x11cbce2d503e8665cc8,0x210010000111,[.raw 2 0x3df7fd5 29 0x130020f3b0f37053605350a33053201270a230a220220081802141419]⟩,⟨2,0xbb2ac1583697a27240,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1b334bda3ee93bffa78,0x1001011020011,[.raw 2 0x1f75ff5 27 0x12e02143905360a350530052d052b1e220e2002180216020f3217]⟩,⟨2,0xb86c9c443f68ec7928,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6065.length) := [(0x1ec5b09ce74ca6570d8,3,45),(0x93c282a43858dbe530,13,20),(0x2546e4da1c35ade4b68,13,46),(0x2125d0b8f2993e93658,13,53),(0x2627c5d312f1a970a78,13,55),(0x5327ac8c8e89e51fc00,13,59),(0x8b8a43a8bb7c9e0b558,14,48),(0x19dd99235df45135000,14,53),(0xd876a6be5767fcbde0,16,24),(0xadf8e6b5d3acede14e0,16,57),(0x51cf970e6aef796a8c0,19,51),(0x11ff4c684a24445b590,20,24),(0x6b2a6115be859480a0,20,38),(0x3af1292e7353edb478,20,41),(0x7058f77b4f3715bfe78,20,51),(0x4fa80ea1ea4ae609d30,20,55),(0x4ae29a4e635f17ade18,20,57),(0xa62bfae28126887f528,20,59),(0xcc494e26dbeb0cf47a0,21,36),(0x204fd49ea48f41a94e0,21,43),(0x57866fd966ef20d2490,21,51),(0x2249835b86563853f6,22,39),(0x6dfb9defab05ae11e30,22,45),(0x3c464f6f0bc168f0458,22,51),(0x26e5b5134b1449f5190,22,53),(0x2cb3d0312ceb2d9b538,22,57),(0x6b77e0430e461eeaf50,23,36),(0x37f9379844fb85e0620,24,36),(0x128df740c0737699d2e,24,39),(0x52b1e49ed3bee32bd60,24,54),(0xbc3f2f9eb566367f780,24,55),(0x5fac4469c7b0c2fbd70,24,59),(0x2b2f614807a4f592ef0,25,29),(0xe269f4928c7d2856ad0,25,36),(0x1dcaaaff6e36ebcf80,29,29),(0x234991dfb3dbf58a54,29,39),(0x3dc78dc8e85ea0d6a90,29,46),(0xf79b68c4d337756e28,29,56),(0xf34a176df6f81abee48,29,58),(0x271db8e7801ca9cd868,29,59),(0xb87558648be8d4a300,30,56),(0xecd33a6520fdb6c50,31,56),(0xc662a95f80b50f06230,32,34),(0x12696c082c27fca80120,32,35),(0x73ab8250885e59aaa00,32,36),(0x5f20c30b0604b2897f0,32,50),(0x4c1352afbe66604768,32,51),(0x9afcb2c0a73112df12,33,39),(0x12610e957871f074ad0,33,51),(0x85e81d9395f6bf2eb60,35,43),(0x7467012d9661c58b0c,38,53),(0xeb79eff9fecd92448,39,45),(0x7e99a46c117d869793,39,46),(0x70b0c5842a558fec61,39,48),(0x95a2e45393b6d63ba6,39,51),(0x3e8fb1c6e40e987c9d,39,53),(0x133c0a3ef95343d318,39,54),(0x490228f3a61e31a8ae,39,57),(0x26ec2f5955196c5548,39,58),(0x18b6365f7dc37c92cad,39,59),(0x1b334a4a315778aad0,40,46),(0x736636015554839928,40,59),(0x1642689554e8fad0640,43,43),(0x19fd1bbb88b1626e3d88,43,50),(0x13136f5de165d41d3be8,44,46),(0x1b0ed9558bf615a6ea74,45,46),(0x2f570404a85fe2288b0,45,52),(0x1b1df9c7780423f82ac0,45,54),(0x2611f408666418fd6530,45,59),(0x211f3922a7b99136644,46,46),(0x4750e529acae9d64fc4,46,56),(0x6a72c542c37c58902f4,47,55),(0x9e9a4765098b2f0121c,48,58),(0x6496cc698a96c51104,50,50),(0x5258c0fe52c2c89f4dc,52,53),(0x9a2f173fa222a3d7d60,52,57),(0x2701c8fa83327694fd0,53,55),(0x58cb8f418e6836f484,54,56),(0x24647441104d7e807784,54,57),(0x86963c41239902cc340,55,55),(0xcbb8630556821ad480c,55,57),(0x2e2e1db333e1b18cb24,56,56),(0x380751c45dffd54fe7b8,57,59),(0x397ca6d72e2c9ddd0f64,59,59)]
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
theorem conclusion : AffineWireTree.Solves t6065 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6065

namespace W113Vega13.C00.N6066
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6066
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6066.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x92e351afe6018695393c,0x110101021110,[.raw 2 0x35ddf57 8 0x13a020104012d02]⟩,⟨2,0x60b5ac8b04e903990a0d10,0x120101010001,[.raw 2 0x37dddfd 8 0x13802013b020304]⟩,⟨2,0x15e3d48f01ba9722cac8da,0x100101211001,[.raw 2 0x37ddd7d 21 0x13601350133012b04240223020602030211013b02]⟩,⟨2,0x198b7497a0e09d7e08bf3a,0x120101011001,[.raw 2 0x37ddd7d 8 0x138020304013b02]⟩,⟨2,0x649bc5f8b495f5bbd2194,0x2100101011001,[.raw 2 0x37ddd7d 6 0x13402013b02]⟩,⟨2,0x2d23a12b7b2921b535841c,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b0205370a350a340a30052e052d0f2c012702190416060d2d17]⟩,⟨2,0x27c8ef4e872b5550cc0c78,0x101001020011,[.raw 2 0x377dff5 14 0x13302013b013a01360224020c0a]⟩,⟨2,0x33c4f7cbfb9c4f3e23514,0x101001010021,[.raw 2 0x377ddfd 10 0x13302013b0224020306]⟩,⟨2,0x235ce4a43da47639394ed8,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d02013a020104]⟩,⟨2,0xc1a06cbebf836280a784c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x95a9a188aa0ccfca776ae,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x1dd65437bcbafd0efa940e,0x1211011000011,[.raw 2 0x1d75ff5 27 0x5370a350a340a30052e052d0f2c012702190416060d2d17012b02]⟩,⟨2,0xa54a82425a3ea038f8482,0x110100021110,[.raw 2 0x35dff57 8 0x13902012d020604]⟩,⟨2,0x1c7534f6c20e1626060f30,0x110101020110,[.raw 2 0x35ddfd7 14 0x13b013a01330224080136020c04]⟩,⟨2,0x753f535c5daa608b1315c,0x1001010121110,[.raw 2 0x1f77757 12 0x13b012e012b020308013802]⟩,⟨2,0x7b86a82792a0d7f4d7984,0x1001011020011,[.raw 2 0x1f75ff5 27 0x12e02143905360a350530052d052b1e220e2002180216020f3217]⟩,⟨2,0x564a6375ddb7842aa4bec,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0xb0c51d6f4c462c3590cc6,0x1021010100110,[.raw 2 0x1f777d7 8 0x13b020138020304]⟩,⟨2,0x19537575396a5abf014f2c,0x1001010120011,[.raw 2 0x1f777f5 21 0x5390a330f2d0a2404190216021402101411013a02]⟩,⟨2,0xb9f23a09a86d9085a94ea,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020304013002]⟩,⟨2,0xd0dde7072ac0e8bb5b4a,0x1001010120110,[.raw 2 0x1f777d7 12 0x13b012e012b060138020304]⟩,⟨2,0x1e1765cc474872f0ba0914,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6066.length) := [(0x8706548d093a9b56eb7540,13,52),(0x5dd74a45a84bb8cfc934c,13,53),(0x901d3e0261e6a1b55ede8,14,14),(0xb87b7a2d94970153b2ab4,14,22),(0x1995717789c211b1b0f1c0,14,46),(0x5cdb503d6f9570b3cc0a62,14,48),(0x2db0bd918f9ca7914f7bf2,15,52),(0x11c147983bf6d2327890b2,16,43),(0xed1646a0c3c6736e4dd8a,16,52),(0x51309d18d4e2588e6cc06,17,39),(0x6896aa2dc507e518d3676e,17,43),(0x154ea8a3cdd16a139f3036,17,48),(0x6cc7ce5e73d885fff5e5a,17,51),(0x48456dc25df6a7a1328e3e,17,52),(0x42da227026c56ea6fc6ace,18,55),(0xf0f6eccc0956812d10c06,20,39),(0x483bd17ed2b14748ac2dc,20,44),(0x3b0d71faf1f6096818ee4,21,39),(0x15c189e5a7f28e80602238,21,48),(0x2db0fd6270f82b8d43da4,22,38),(0x8fd58b68e0d0abad65c4,22,39),(0x416fe3a72814cd9991b286,22,48),(0x1496312b87b48d238dbca,23,39),(0x4b9028536c13d38bf10fa0,23,54),(0x4e13f70e0bcc2debc0e3a8,24,25),(0x595de182122f7a318dd8,24,39),(0x34c072b2dd142859d331b8,24,48),(0x81da19ad79a8ddcb851544,25,51),(0x18b783090ae487a6f4e358,25,54),(0x3d9d1a62aebad92a08080,26,39),(0x3aea65dfc5e218ece299f2,26,48),(0xc02301ff1e18578ef582e,26,51),(0x825443480ca004dc2e66ee,26,52),(0x26ff7dcb468ffc268b7d8,27,39),(0x153e3c9718471010e9c5fe,27,46),(0x226c4bb8c7118a019c1584,29,32),(0x24924e22dc12642b633ea,29,39),(0xb2213d044900cc2dd80d26,29,46),(0x572fc202cbf7d2e88c3a64,29,58),(0x2709feffb9adb81dc8bb46,30,53),(0x358c2abda04199d1688d22,31,48),(0x47d0f15101a57f1ffb4136,31,55),(0x2919ebd2af32b39d7039c2,31,57),(0x4a07f71c63a68e69ada7c0,32,32),(0x62ea292ab4e3972a3301e4,32,36),(0x5ac2cdbd5d67594b3e5db6,32,43),(0xf015e0d9f0f091cd21fbe,32,52),(0x27e79e2d9f1f906bbc8bd6,32,53),(0x37e321344b5b629752b8,33,39),(0xca671ecf7307be9f46fd22,33,51),(0x51a6368a1430b4b7a35ac,33,58),(0x10c1bc6a59aa86bdaba4c8,35,42),(0x40321e3dcc0a4e61698378,36,38),(0x182626475570c501788916,36,41),(0x1600c61fb8b2fe58ae80bc,38,53),(0x1753c33cc3d78b78b92aa8,38,54),(0x6d7bebf77eb023f47c038,39,46),(0x225ca96bb979a98267b4a,39,50),(0xa110a58dcacf5d1f4ab3b,39,51),(0x123323819c17db4474b919,40,46),(0x621996f6da666200c81ca,40,54),(0xc126c1be9ef113e4109cd,41,51),(0x2dda45cfccb88ea706c01,41,54),(0x110ce5d89cc4a6595aa20c,42,46),(0xd4909181179637760626,42,54),(0x8bafc805ade73bea3da8,42,57),(0xfda2a4b20af030d05d3c9,42,58),(0x8ec501052447867af53e5,42,59),(0xa00a5c18df556c2c2ebcf,43,43),(0x9341672b7deec6fdfc63cf,53,57)]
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
theorem conclusion : AffineWireTree.Solves t6066 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6066

namespace W113Vega13.C00.N6067
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6067
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6067.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2ccbcee46442df9a536ac,0x110101010002,[.raw 2 0x35dddff 10 0x13802013a0203020206]⟩,⟨2,0x189598f7b483abcfec44,0x110100211100,[.raw 2 0x35dfd5f 29 0x143905360a3505300a2d0a2b14220e2002160214020f3217013a020604]⟩,⟨2,0xdd464b59b951daff3ddc,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02013a020a020606]⟩,⟨2,0x374d1bc7c6b16f1e3fe4,0x110101011120,[.raw 2 0x35ddd5f 8 0x139020604013a02]⟩,⟨2,0xfd3f950daa1d09693038,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013a02]⟩,⟨2,0xf6520e5cfd3c107109a0,0x110101011002,[.raw 2 0x35ddd7f 10 0x138020304013a020204]⟩,⟨2,0x7448a44d1eee1c2069d0,0x200100111100,[.raw 2 0x3fdf55f 32 0x12b021e3a1937193519341430142e322c01280327021f0a160c0e180d01b91b]⟩,⟨2,0xf4d1db36f441637c7aa0,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020139020604]⟩,⟨2,0x791aebd930e4214e8650,0x110101021110,[.raw 2 0x35ddf57 8 0x139020604012d02]⟩,⟨2,0x9b73b4018fea22f349fc,0x1001010101112,[.raw 2 0x1f77757 10 0x13a0203020206013802]⟩,⟨2,0x1f5c530a3babf27ffde8,0x1001010100112,[.raw 2 0x1f777d7 10 0x13a0202040138020304]⟩,⟨2,0x1b8f4c2637a6b17e218c4,0x1211011000011,[.raw 2 0x1d75ff5 32 0x1e3a1937193519341430142e322c01280327021f0a160c0e180d01b91b012b02]⟩,⟨2,0x4b254f4e5feb39115ea8,0x1001011020011,[.raw 2 0x1f75ff5 27 0x12e02143905360a3505300a2d0a2b14220e2002160214020f3217]⟩,⟨2,0xfabf0f82d5757fe39ccc,0x210010000111,[.raw 2 0x3df7fd5 29 0x13002373a3237233614353734373304272420061d2218081404126419]⟩,⟨2,0x682ddc949511c0c5d118,0x1001010101012,[.raw 2 0x1f77777 10 0x13a0203040138020204]⟩,⟨2,0x2afb090960b5d270017c,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6067.length) := [(0x3c53a89a7305e0dbfc28,3,18),(0x86d542b8f2f0e20391098,3,22),(0xdddd179aa52eec9208a0,3,28),(0xf7a0fd8379ab37e8b0cc,3,40),(0x113e5504604d0a49a574,3,42),(0x213932810b2a7942fafd8,13,24),(0x1eb274167842ed9eb7e60,13,31),(0x8d70ec5ee77d158c89d0,13,51),(0x2277a40f751fd5a0b8a08,13,52),(0x1cd55e9789126275c3504,13,58),(0xef2c7a2d0cacb52fd12,14,39),(0x1524fe54b4b92a90d3b34,14,48),(0x1e9b097a3454452333878,15,52),(0x4f410edf88133e6a5470,16,24),(0x23c710d0a587fcd55d0b8,17,51),(0x216edc56518e3a8b766c0,17,55),(0xd7b196b6024d3adbc490,20,31),(0xdaf385e5d2f3de215108,20,46),(0x63a2a36ad499373beac6,21,39),(0x4b1896b22267c975b548,22,22),(0x7cae5a4e91ee6a3098c8,22,35),(0x195d7578aae8e43e19de,22,39),(0x5780affb99d237f194890,22,48),(0x15f8abe3f3f1f5f6abe58,22,52),(0x1a3a4f5132267d9557c78,22,55),(0x47dd6a068a6163dde1d8,24,30),(0x2e3e9ddb043be7d9fe58,24,38),(0x31671867daa11c0e452e,24,39),(0xe02e7b906564b15abcc,24,40),(0x185ea11c9998d59c38364,24,55),(0x5a6a415c6ab24d95b3d0,25,58),(0x5409f35fed7d4394b89e0,26,51),(0x1556a45407e52e7e9b138,26,58),(0x3d0c49dae0562294b38c,27,46),(0x16406c4c0067a629cac88,29,36),(0x2e0544aaf7fff8b242a4,29,39),(0x48d9467ff27ecf6c789d4,29,46),(0x9520ebeb8eac2fabaf5fc,29,56),(0x41217e02de3dc4359498,31,38),(0x59b780a728a97ecf7cc0,31,45),(0x3cc91e10f3389f0af424,31,53),(0x4217c129f8a29f27791c,31,54),(0x1a7c49e179a0ceac0d6b8,31,55),(0x33c820b76ff247f379010,31,56),(0x23f895f449977b306f710,31,57),(0x12b22c378f640c1685b18,32,32),(0x4cc9d214d77259303aae,32,39),(0x2ee3cb236ac41363e7bd4,32,43),(0x82022ca38221ed6695dc,32,50),(0x1a56738aebcbc64a57594,32,51),(0xb2434dd474211016abbc,32,53),(0x23ce2f68e376c805065c,36,41),(0x23d877f5a74604f8970a,38,51),(0x21c237d919e18f46a9b8,38,52),(0x4b722514617cdb7d20ac,38,53),(0x11ee4f3a3a734101e0262,38,58),(0x2007cf1efde26f3f9c3c,39,48),(0x8d7ca0effb8a3405ed94,39,49),(0x546b694ef4635faa44c8,39,53),(0x7ec3b04812c2f2513e81,39,56),(0x1169eaa7250405fa2ffbd,39,57),(0x386facaba59160d74b04,41,46),(0x12e263e4ffc21840746a,42,46),(0x291f4758b2d8ed6ebf76e,43,43),(0x8b6776478dd91c5506c32,43,57),(0x4050750ecdce0b0a57a60,46,48),(0x62f1b7d35db4830149b3a,46,58),(0x43e60c58148769c9f32de,47,47),(0x4bdd81ce2aead2986a550,48,48),(0x31d85f852e5ad9bec8ec8,51,55),(0x308c1ce1ba29b66d9ef76,51,57),(0x20c9af25469db53974202,52,53),(0xb793c739189ffcdd69da0,52,57),(0x1254f32ac09bc9b05946,54,54),(0x1349b0b6af004e6fcf89c,55,58),(0x8ae37ecc31f20fb8969ec,56,56)]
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
theorem conclusion : AffineWireTree.Solves t6067 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6067

namespace W113Vega13.C00.N6068
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6068
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6068.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2c05743ec432065e0,0x110101010021,[.raw 2 0x35dddfd 23 0xf3705360530282402210220021e0c1d02192d13013802]⟩,⟨2,0x2818466351b6d48f4,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b0205370a350a340a30052e052d0f2c012702190416060d2d17]⟩,⟨2,0x1aaf54b569b0ca8a8,0x101001010021,[.raw 2 0x377ddfd 10 0x1330201380224020a06]⟩,⟨2,0x1d8115e27a30c4798,0x1001010101120,[.raw 2 0x1f7775f 23 0x138020f3705360530282402210220021e0c1d02192d13]⟩,⟨2,0x34ea37a8ac077dc0,0x110101210001,[.raw 2 0x35dddfd 32 0x19375a365a354b326430032902982401b4234c201a1d041c0a19028919013802]⟩,⟨2,0x17f19fed9b342ccf4,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0xdc1dcad1ec83f47c,0x1211011000011,[.raw 2 0x1d75ff5 27 0x5370a350a340a30052e052d0f2c012702190416060d2d17012b02]⟩,⟨2,0x7c2b47fae447ab50,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020304013002]⟩,⟨2,0xc9a932d7e0bd9b18,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6068.length) := [(0x7901e93f0394d1e30,6,20),(0xa3322d4bcd46ccf58,6,22),(0x6c5cfc515d0e93b48,6,33),(0x4696d3509692d7238,13,53),(0x320b131b128861f5c,14,48),(0x13f6b216fe392dd74,14,52),(0x1a71593847afef59c,15,53),(0x1eb82fa5bf5b1c04a,15,54),(0x5e7b5c74e1925b3a0,20,53),(0x24d28e2f2d7f7a42,20,54),(0x129952dec240f4b98,21,36),(0x1cb82afae6ef5f8b8,21,48),(0x31118993138d26c28,21,56),(0xd9e734952f0add468,22,35),(0x1b44c21d3f54d818,22,39),(0xe213525c1c294864,22,48),(0x16133972b0d2acb7c,22,52),(0x622943aa3f6f6248,22,53),(0x2aa8be9968737b4e2,22,54),(0x219d55b396bc08ee0,24,25),(0x9b89f065d0c4762d0,24,36),(0x596de20d77cd94a74,24,44),(0x2bc4f635e3870a1f4,24,45),(0x24dbc98abd55fb0ba,24,54),(0x66ba735c2c684529c,24,55),(0x40fcd463a0d61270,25,33),(0xdd3513c7e62659b0,25,36),(0x16722121ecef17794,25,50),(0x2aed18c8a68120ba4,25,51),(0x181e323ac0a85fa08,25,52),(0x25ceb7dc2b80dfaf0,26,36),(0x55aec3c0729abf2f8,26,52),(0x9789def9f48d09f20,29,36),(0x7d24494a2813c470,29,45),(0x796e5b7d269785bb4,29,46),(0x2ed96ed97b676b19c,29,51),(0x3da1d66aaa6cc605c,29,53),(0x305a7dff714a93a8,29,54),(0x10f141cc0e4a1c1b0,31,32),(0x1afce8e7f9c19418,31,46),(0x85fc9848089e3020,31,55),(0x1fb368a4b255d2198,32,32),(0x10a6f7c3c7978ca38,32,36),(0x11c24ce1522070b4,32,39),(0x3076d0a5452b36bf4,32,43),(0x6dfff098c1a5e63e4,32,50),(0xc99dab02109849878,32,51),(0x41b4073b7179b5234,32,53),(0x17590e351b6737e66,32,54),(0xa94b30d51b5e06918,33,36),(0x1e9820c717bf1e9c,33,39),(0x23a09d4224674f75c,33,44),(0x25781cfe79510db64,33,45),(0x32ad3e7bc25ab33ec,33,48),(0x1c6336b96de775278,33,53),(0x1b3c9684835d0ca5a,33,54),(0x167d258314a36ecf0,36,38),(0x71c467b178ef37d4,36,41),(0x651fed4781efc7a30,36,55),(0x1db1fb92d6c8cde4,38,52),(0x1ecb3909664efcf4,38,53),(0x221c08cf910dd578,38,54),(0x207d44c4ccc5f756,39,46),(0x19628e0129f2fbc4,40,54),(0x9de0928330959ec,41,46),(0x268fb5329f15b30,41,54),(0xb4fbdae6e2d770bc,43,45),(0x1b40c32f823e8c3cc8,44,46),(0x440d2692715ec6122,45,50),(0x94a5182244c70c74e,45,51),(0x2fa8427c6cb5f830,46,46),(0x4297c308851737644,46,51),(0xdedad4ad856ac1b2,46,52),(0xcb49476aa3554aaa,48,48),(0x1c610bdbe3dfacaa8,48,53),(0xaa3f3bcc767e71b60,48,55),(0x99aa348493cadce5,50,54),(0x7d7aafe1c9d833334,51,55),(0x37300f9eba0eafcb6,52,52),(0xb4dd5d5a68521f0f4,52,55),(0x5063b733ab3395862,52,56),(0x13979eb3e7a29fd17,54,55),(0xbf2e28afbe6d71e16,56,56)]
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
theorem conclusion : AffineWireTree.Solves t6068 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6068

namespace W113Vega13.C00.N6070
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6070
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6070.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xe41d474db7944c7469f3e,0x102001010011,[.raw 2 0x37fddf5 10 0x133020137020c020a06]⟩,⟨2,0x6e76dd1f6256e47b7ea86,0x110201010011,[.raw 2 0x35fddf5 10 0x1310224040137020c04]⟩,⟨2,0x6b340933f711182f54994,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x52de8eed2de473e29903c,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0xead233d49117be9921306,0x100101011002,[.raw 2 0x37ddd7f 21 0x138020530052d052b021d0216041502140a0c0f11]⟩,⟨2,0x25d142b6d7ea2a4b7b96c,0x1001210101100,[.raw 2 0x1f7775f 10 0x137020c040131022404]⟩,⟨2,0x245080f345edbce238f98,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1081029cad53989b5f4,0x1011010100112,[.raw 2 0x1d777d7 21 0x530052d052b021d0216041502140a0c0f11013802]⟩,⟨2,0x4ec2be7631250c9b27ff8,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0xa512629f5a9b7068757a,0x110100121100,[.raw 2 0x35df75f 8 0x12b020a04012e02]⟩,⟨2,0x11f26281124fb0d524548,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6070.length) := [(0x944142eb01a8504277ca,3,40),(0x3046c74e759411eefe5c4,10,40),(0x11992c32f5d8ddf42ca88,13,22),(0xd96a87ef84809debbf6fe,13,48),(0x20010db146c7e2e1c8944,13,56),(0xd2a582850705ebf3beed0,14,47),(0x12800977aec296bd3bbaa4,14,48),(0x38699ff8c89e56d7cbd02,14,51),(0x41332d115a2cb4d695f50,15,22),(0xa970984c52d1174bb4d4,15,52),(0x158e30b8414515c51af44e,15,56),(0x1fbfd08682eefff41440,16,33),(0x7a1570f577b507120682e,16,48),(0xbf847e63d60ff4349ef40,16,52),(0x227e9b088266f60d5e1330,16,56),(0x6f4c0b34c14d8c27f4a16,18,47),(0x7f76bcf5fa0e222a7b130,18,51),(0x60e8a115bef4a7a57b754,19,35),(0xd57ddb5375de8f11542b4,19,48),(0x1d9873c00ceb902dc8484,20,20),(0x914160340367d21cb9abc,20,21),(0x1bf4c8d94906a56440b6a,20,39),(0xef07532fb03f20e1d4484,20,46),(0xb0d6e4fe4ae713f07ddec,20,53),(0xf715160a1410717172a4,21,21),(0x1ef72110f44d681a9895c,21,24),(0x75124e79c3f1613c781de,21,43),(0x1f047c577165902d04e4ea,21,48),(0x13bfbeee7c7bf7a29c875a,21,50),(0x2ff56df0ae19b4c5559a4,22,29),(0x8e911973b134b6cb1bb24,22,32),(0x10e959242ff3462f5d8f44,22,36),(0x4011229f870050e0b5a2e,22,48),(0x105ca0bc26bb33b25dc0a,24,38),(0x68807ac1aa5d0756725da,24,45),(0x9fd91594d441826fbcb9e,24,52),(0x5e2d4498252ad23582072,24,55),(0x1e51a945ffec5ca7dad316,24,56),(0x493e1faeb5ef7cc1b6574,25,33),(0x1cf9bd4455d7a188b4112,25,43),(0xa5a725e65d8af29ff19b8,25,50),(0xff461b5730b63b88ade90,25,51),(0x14e01094af0458a600557c,26,35),(0x4cf3d50d7e3639a908b28,26,48),(0x9ae782986eb83ec27416a,26,52),(0x1f09f447d54f510a7e7ea,27,46),(0x127b8134725040bca31bc,28,32),(0x7c0555e5bdc2effe382,29,39),(0x705f9b633fae917fa49ac,29,52),(0x265f5468d7227c913f0c10,29,56),(0x1aa91822aa4860943f4fe,30,51),(0x1389f024e23093cd1f7ec8,31,51),(0x779954e47b6c292c261d8,32,32),(0x23a22ad04d7d9fd280108,32,42),(0xf3cbd5a127b9ff3ff2de4,32,43),(0xd2079285361876a8a1176,32,50),(0xf20ea776eccab5b6402a2,32,53),(0xf04d4e9df788e058d8aac,33,35),(0x76089044280e44312de2,33,39),(0x9955c1ff8fbc6cc6a476,33,44),(0x6a3c3eb0f4b04db9d5a6,33,48),(0x29e6911aa01ca1c172cf14,33,56),(0xd819e8115b414d86aa12a,35,43),(0x433ab66904d54778cee5a,36,39),(0x1b5407f9b870673565e88,36,42),(0x349c0302fb15cf4a888,39,39),(0x17e45bd94e8ec4430d672,39,46),(0xd7f63ebfd987217835e4,39,48),(0x272ba3a3b4beeefc9830c,39,51),(0x141ef3409371920578bb0,39,56),(0x50fdcb60829bb20554d58,40,46),(0x5d30e5173aa9b83ee375,40,49),(0x5dcf976c817aae43683c,40,56),(0x34c4a78b15954c16cd30f,42,46),(0x105882bd731e008fb6b47,42,47),(0xa7af0baa54b58dc5aa9f,42,51),(0x39685c1d3a6b8c084227a,43,52),(0x8277246d13d0f8b7e3e8e,46,55),(0x1dfd2579a284ea9afb4f8f,47,47),(0xe0331760b1327f1842791,51,56),(0x2547156a7a267b3860ad98,56,56)]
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
theorem conclusion : AffineWireTree.Solves t6070 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6070

namespace W113Vega13.C00.N6071
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6071
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6071.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1ad5642,0x101001010021,[.raw 2 0x377ddfd 10 0x1330201380224020306]⟩,⟨2,0x3a822be,0x102001010011,[.raw 2 0x37fddf5 12 0x13302013801370134020a08]⟩,⟨2,0xec47ded,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380134012c06]⟩,⟨2,0xa6d51a3,0x110201010011,[.raw 2 0x35fddf5 12 0x13102240401380137013406]⟩,⟨2,0xc488e5a,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x2d02c0d,0x100101011021,[.raw 2 0x37ddd7d 10 0x1330224020306013802]⟩,⟨2,0x196f3c1,0x1001210101100,[.raw 2 0x1f7775f 12 0x13801370134060131022404]⟩,⟨2,0x799ab1,0x1012010100110,[.raw 2 0x1df77d7 10 0x1380201370134013106]⟩,⟨2,0x94ad38,0x1011010101120,[.raw 2 0x1d7775f 10 0x1380203040133022404]⟩,⟨2,0x8e1dc5c,0x100101211001,[.raw 2 0x37ddd7d 25 0xa3705360f340f33322428230220021f041c02122315013802]⟩,⟨2,0x16392f0,0x1010110101120,[.raw 2 0x1dd775f 10 0x1380224020306013302]⟩,⟨2,0x1101c13,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020304013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6071.length) := [(86557,0,0),(0x2a592,0,1),(0x2a71e,0,2),(0x2a7f0,0,3),(0x2a894,0,4),(0x2a931,0,5),(0x2a4f5,0,6),(0x2a5b1,0,7),(0x2a63c,0,8),(0x2aaf4,0,9),(0x2a7bb,0,10),(0x2abda,0,11),(0x2aa9b,0,12),(86405,1,1),(0x2aa20,1,2),(0x2a8aa,1,3),(0x2a744,1,4),(0x2a845,1,5),(0x2a5ab,1,6),(0x2a40f,1,7),(0x2a570,1,8),(0x2aac0,1,9),(0x2aa43,1,10),(0x2ae8e,1,11),(0x2a7a3,1,12),(86619,2,2),(0x2a85c,2,3),(0x2aa19,2,4),(0x2a94a,2,5),(0x2a7ca,2,6),(0x2a9bb,2,7),(0x2a808,2,8),(0x2a972,2,9),(0x2a65b,2,10),(0x2a51b,2,11),(0x2ab55,2,12),(86780,3,3),(0x2a9e1,3,4),(0x2aa52,3,5),(0x2a890,3,6),(0x2a933,3,7),(0x2a89e,3,8),(0x2a652,3,9),(0x2a527,3,10),(0x2a5eb,3,11),(0x2a903,3,12),(0x1aaf0fb8,3,36),(86732,4,4),(0x2a671,4,5),(0x2a8fa,4,6),(0x2a59d,4,7),(0x2a8fe,4,8),(0x2a899,4,9),(0x2ac7a,4,10),(0x2ab72,4,11),(0x2a4bf,4,12),(87060,5,5),(0x2aa53,5,6),(0x2a5ae,5,7),(0x2aa01,5,8),(0x2a7cd,5,9),(0x2ac28,5,10),(0x2a918,5,11),(0x2a48e,5,12),(86887,6,6),(0x2a4ae,6,7),(0x2a6a8,6,8),(0x2aa29,6,9),(0x2a903,6,10),(0x2aaca,6,11),(0x2a88e,6,12),(0x1999b2d9,6,22),(0x2bfd357e,6,24),(0x10149a9c,6,29),(0x5707754,6,33),(0x1c20584a1,6,36),(0x4f6f5a18,6,48),(86738,7,7),(0x2a641,7,8),(0x2ab5f,7,9),(0x2aa56,7,10),(0x2af61,7,11),(0x2a84e,7,12),(86783,8,8),(0x2a9df,8,9),(0x2a872,8,10),(0x2aa0f,8,11),(0x2a917,8,12),(86629,9,9),(0x2a5af,9,10),(0x2a479,9,11),(0x2a783,9,12),(86404,10,10),(0x2a2a2,10,11),(0x2aa9a,10,12),(85746,11,11),(0x2aaf3,11,12),(0x5c0e0366,11,52),(86679,12,12),(0x2ceb35c9,12,55),(0xaf3b6f8,13,52),(0xbf835d2,13,55),(0xa5edfd7,14,51),(0x16ae96a2,15,52),(0x46ad980,15,54),(0x2684c01,16,55),(0x1299da0,17,52),(0x99f3651,18,52),(0x60a406f,20,55),(0x19cb9d1,21,48),(0x12c89b9,22,32),(0x9ffc093,22,36),(0x7b1d2fe,22,44),(0x5e1d3d2,23,51),(0x2564a905,24,35),(0x12b28e5,24,52),(0x11a6db0f,24,53),(0x125771ae,24,55),(0x220ba886,25,51),(0x16994d0b,25,52),(0xd648732,25,55),(0xe93f572,26,52),(0xd098ae,27,51),(0x37db301,27,52),(0x323038d,28,51),(0x1717396a,29,52),(0x629f1f3,29,53),(0x67e77ad,29,55),(0x2999cca9,31,51),(0x1acf17ce,32,51),(0x20af8f09,32,52),(0x29ae359a,32,53),(0x254eb20,32,54),(0x3e421c4c,32,55),(0x4ee27301,33,35),(0x2392ff18,33,36),(0x193abf72,33,44),(0x165fa198,33,52),(0x7e86b77,33,53),(0x23448a0e,35,46),(0x1518b10d,35,48),(0x7a4988d,35,54),(0x25789c61,36,48),(0x471febfc,36,54),(0xe9dcb3,38,54),(0x1526018,39,55),(0x718fe4,40,51),(0x21735a6e,43,52),(0x16112c00,43,54),(0x3f16cf95,44,46),(0x9ee68a3,45,51),(0x268f4d9e,45,54),(0x3082714f,46,53),(0xa7c340f,46,54),(0x1315c4d0,46,55),(0x2b868cc,48,48),(0x2565338a,48,53),(0x68e0a33,48,54),(0x25245188,51,51),(0x64f0b61,51,53),(0x4f089b7,53,53),(0x29d38cf,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xba0bf,![20,-10,23,28,-23,-15,3,-18,-6,-5,40,30,-37]),(0x11fb97,![0,22,-15,10,-8,-40,-2,32,11,18,-1,-14,18]),(0x25a01e,![17,8,-5,0,-23,-40,-19,37,-4,13,-12,5,25]),(20344,![3,20,-16,-13,26,21,4,21,0,-16,-33,-40,18]),(0x7d240,![2,31,13,-11,-18,-16,14,1,40,-24,-3,-2,-22]),(0x3de31,![29,-7,31,-20,4,12,14,7,0,-40,-10,-8,-27]),(24967,![27,39,-15,13,-11,-33,20,39,22,1,5,-40,5]),(0x41330,![20,-24,28,-21,11,16,-13,4,-19,-40,-14,16,-24])]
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
theorem conclusion : AffineWireTree.Solves t6071 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6071

namespace W113Vega13.C00.N6074
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6074
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6074.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x312ddceb7ca544114c5e2,0x110101010002,[.raw 2 0x35dddff 8 0x138020137020104]⟩,⟨2,0xff6e75362a857dc5c014,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x12698fa00f430da4fac3a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1003bccbf0fddd7864ba,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x4e3ff3397ce84564c1ec,0x1001010101112,[.raw 2 0x1f77757 8 0x137020104013802]⟩,⟨2,0x1d181c3c18e1cec6cc62e,0x101001010012,[.raw 2 0x377ddf7 10 0x1330201370224020a06]⟩,⟨2,0x18004fe8cc58aa9ad74,0x100101010012,[.raw 2 0x37dddf7 10 0x1330224040137020a04]⟩,⟨2,0x576b470ef9ecc6141598,0x2001010110001,[.raw 2 0x3f775fd 8 0x12d020136020304]⟩,⟨2,0x4939ed1ae61468bf3fd6,0x2001010111001,[.raw 2 0x3f7757d 8 0x12d020304013602]⟩,⟨2,0x1fd0fb272d7e2619da18,0x211011001011,[.raw 2 0x3d75f75 12 0x12c0203040136012d012b06]⟩,⟨2,0xd82466417b5eb659b0c,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x7d25d94c8b2312e09992,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x71515cf7676b03c8b6c,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,0x18087058eb08fda4c506,0x2110101001110,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6074.length) := [(0x2e6a2df7f851bb80ebfc,3,33),(0x61568bd42806f0e90444,3,42),(0x4c61ee3457fbe4ab1eb4,6,22),(0xba9fe2673de3ccd67f76,10,39),(0x1a5676a2891f38623af80,10,53),(0x2d1a214d15806033b4ed6,13,52),(0x72869528f04b0bea2f114,13,55),(0xbbc9db834838304b991c,14,48),(0x1153e9e3fba2ae40e017c,15,51),(0x7bfcf53633c245c01b26,15,52),(0x206e75a514f68eda6e640,16,52),(0x10f34175e383aa7ecc7e,16,54),(0x67c27c76b79020a43000,18,46),(0x78c8329c016a6fa5f600,18,54),(0x193c75b06b98688341224,19,54),(0x7cf1f56aef00c5d94ac0,20,21),(0x4283f753327e990b3528,20,25),(0x4dca0f1002215f22f750,20,39),(0x970e8bf27469705f6ece,20,44),(0x1a3e918cd708683a3f496,20,53),(0x1a4b939d0b3fb13411f28,20,55),(0x2a6dbce4076df8464f244,20,56),(0x2ea74d8699aa82aa53a0,21,22),(0x1aa18807c7a95c81ca112,21,48),(0xf38261ed2b562055b56,21,51),(0x46138f6744b6f2312070,22,32),(0x50e3a8167fa6d6c2fdf4,22,35),(0x863fb2fc053a7f197ba,22,39),(0x14db451414e017fe9b8f8,22,51),(0x121d062e7d7585abce9dc,22,55),(0x1aa18807c7a95c81ca112,23,46),(0xf4c2b2a84048d60d968,24,24),(0x67e9986ca440263b6468,24,29),(0x159e241cf79bb0bd2ff44,24,45),(0x4af9bb7b1dda215e49d2,24,51),(0x53cd38b598a1dd980ff4,24,53),(0x3a077237f836c1f8f7f06,25,51),(0x58e24c2a9d7d04c2352bc,26,35),(0x1ad7324dc4d8877e69996,26,46),(0x1dee4fb07b1df42cab0c,26,51),(0xdcd91141b1d96e887a54,26,52),(0x1ef30ddcd635a15270dc2,26,55),(0x190c4fed2dc65cef461e8,27,46),(0x805021e1800142b02790,28,32),(0x15a15b071fe6f6c4502,28,54),(0xae20a9baacff75cbee8,29,39),(0x523f4502f902845678500,29,46),(0x79c46e1cc05479ee8cbcc,29,56),(0x2c16bc5cc2704799624c,30,36),(0x29b75456d43b5c97d39c,31,32),(0xbabbe63d5642c27aac4c,31,33),(0x103738310059e77224590,31,35),(0x59cb289a20056ea7d4bc,31,46),(0xff33401158f2c0415056,31,48),(0x62418e78c51b118cde34,32,39),(0x3a72bbc194cf6d983856a,32,43),(0x4719200dc545f5f923306,32,50),(0x1b98a16a01e1176871d14,32,51),(0x14315eaa19a15b5075f4e,32,53),(0x5d2f625854ca5b7d39a50,32,55),(0x1ab6d616de2febbe10a9c,33,35),(0x74547a7e133499e56bc,33,39),(0x1777fc3dbb8f2fb4a51ca,33,52),(0x167d301fe4575acc0343a,36,38),(0xa02eecddc85b8d12d086,36,41),(0x22cf1743500ab03f0627,38,51),(0x72963dbbadaa6f60cab,38,53),(0xdd38c138a2b1194f6555,39,46),(0x3aa540cda09d477597f7,39,48),(0x7424a9fcfc635c1a753d,39,49),(0x43e2cfd5a6816a976f4,40,46),(0x350d4fb68cba359a460,40,56),(0x1c2672832f1eb04a50647,43,54),(0x60fb2bed8791070013705,48,54),(0x30abbb4e3ca8eb28e8b0,49,54),(0x7cf2dc8ba33cb0cf1d05,49,55),(0x1fabd29e91cfc12a0c3a3,51,54),(0x19e39cb1a71ad6c007487,56,56)]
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
theorem conclusion : AffineWireTree.Solves t6074 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6074

namespace W113Vega13.C00.N6075
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6075
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6075.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x129d1326ccdfbaf7d0,0x101001010021,[.raw 2 0x377ddfd 10 0x1330201380224020a06]⟩,⟨2,0x5a6c6bc66e1c0a9636,0x110101010021,[.raw 2 0x35dddfd 8 0x131022404013802]⟩,⟨2,0xf07e7cf730a53e12a,0x110101210001,[.raw 2 0x35dddfd 23 0x5350530052d14240a230420021d021c02190f13013802]⟩,⟨2,0xd3256e2fa975ee83a,0x1001010201110,[.raw 2 0x1f77f57 23 0x1380205350530052d14240a230420021d021c02190f13]⟩,⟨2,0x28228664b4f35dc41e,0x1001010101120,[.raw 2 0x1f7775f 8 0x138020131022404]⟩,⟨2,0x49dbe9982f0b48cf1a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x14769f8e6f7cafe8e0,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x4c26a73b1c62335ff8,0x2001010110001,[.raw 2 0x3f775fd 8 0x12d020136020304]⟩,⟨2,0x3d7a6a2c3620744434,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x33010596b1ccb6ef60,0x101001010012,[.raw 2 0x377ddf7 10 0x1330201370224020a06]⟩,⟨2,0x1696e7f9b7407e12c,0x2110101001110,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,0x12133e73284ef364d2,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6075.length) := [(0xb9fecddad7d4b73668,3,21),(0xf5a1370924b197ba0,3,39),(0x150162ed41031cd522,3,40),(0x1751499ff4918521464,6,20),(0x6be20f335d2eb86c64,6,22),(0x8fcbc11e37973f9508,10,31),(0x37b39dd1ed866efd4c,10,53),(0x25c502e3805721de02,13,48),(0xd83b23200330e8983a,13,53),(0x63a3913f5eaa59fd18,13,55),(0x195a09d31eb6ecc9b0,14,48),(0x247d1ca4aff22fa012,15,52),(0x41351512d5a43868c4,15,53),(0x32e3266f96625d66ec,18,46),(0x1239e6574629bd586e,19,54),(0x1c2e4c1339392aa7f8,20,44),(0x6e12195d3142dceb54,20,53),(0x2a89857a98bca8bd4,21,31),(0x528db72dcbe6d8a122,21,48),(0x6125f17cef148eb842,21,56),(0x1db076dd2b07feb98,22,38),(0x3ba534bb6c7bb4064,22,39),(0x4c943de9d14852036,22,44),(0x283a0b6510e37e1f8c,22,48),(0xc6cfaae9365e82e5a,22,52),(0x3f4240bcd5672478b6,22,55),(0x10fc61b7b3faf7450c,24,25),(0xed15e4e79800e794c,24,29),(0xeef239172458bf571c,24,35),(0xa0b8dfcb60a6e8cd60,24,36),(0x3039f428e1a87b29e,24,40),(0x257041ad184baa0cf2,24,45),(0x8578d05e672a9ca87e,24,53),(0x4e61cb2b4fe2d15bfe,25,46),(0x20eac62aa0151b0eb6,25,51),(0x4ead50ca56034c5df4,25,54),(0x33cc22ac8a82e49cc,25,56),(0xd2dcd81de848bc305a,26,52),(0x3ad96c5391507168fc,28,32),(0x611e3855066f2eb422,28,46),(0x85ff4db85c3a1ef60,29,29),(0x6fd5fa0223bf0bdcc,29,32),(0x1b0271369e691682fa4,29,36),(0x40f095b2d2231d1e,29,38),(0x12255cda1996218e3ca,29,46),(0xcfcc0c1147dfa2aeaa,29,53),(0x241d802fe7e9e90abc,30,54),(0x2061f43050bcced32c,31,31),(0x12c13272a4033dd77a,31,44),(0x81326e68902646e272,31,46),(0x3a2a23edb56c106c3c,31,54),(0x54a07122007e77ab08,32,32),(0x33e32b8730c379b22a,32,43),(0x818675c64a6ee3cb9e,32,50),(0x1183cbb186d759425e4,32,51),(0xeb7677187f44540b54,32,53),(0x8e351eccf5a186c64e,32,55),(0xa6e8d6d4b092a0b990,33,35),(0x4d357c33df9220de0c,33,36),(0x42098885ab2d678824,33,48),(0x10ebfac50896f29a08,33,52),(0x4cce6d7281e57ed3fa,33,53),(0x4ad8889d793dfa8692,35,55),(0x51e75e9f35a84f0208,36,38),(0xa47ec5cfe56e41ad04,36,54),(0xc08409f3ab2f424ba,38,51),(0x80090384b81291bc8,39,56),(0x121cef3a0382f16d4,42,46),(0x6e3a2171c6b3e7c36c,43,54),(0xe2c2dcf5a84906d39d,44,46),(0xebbc48bd83b750fac0,46,51),(0x49ce204421ffe6a5d5,47,52),(0xa6dce06360a122cda,48,48),(0x13b902e079dbc29b051,48,52),(0x51724fc7f00b9a5ff7,48,53),(0x3cbf3dbc34923bf558,48,54),(0xd50d1ce4c01574acfc,52,52),(0x47f1bd2338039498cd,52,54),(0x1d62195cb9816cf6fd,54,54),(0xa7300009f0934bc52a,56,56)]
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
theorem conclusion : AffineWireTree.Solves t6075 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6075

namespace W113Vega13.C00.N6077
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6077
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6077.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2e842bc11639fe0567bba8,0x110101010021,[.raw 2 0x35dddfd 25 0xf37053405320a300a240221021d021c021902161915013802]⟩,⟨2,0x17520a2d5831245c762d16,0x110101210001,[.raw 2 0x35dddfd 25 0x537053505320a30052d14240a230420041c02191415013802]⟩,⟨2,0x102a537b1976f6f61e1ae6,0x110101021110,[.raw 2 0x35ddf57 19 0x5380a37042102200218020e0a030f0f012d02]⟩,⟨2,0x38d91ab09585a4f6e3c54a,0x1001010120001,[.raw 2 0x1f777fd 19 0x12d0205380a37042102200218020e0a030f0f]⟩,⟨2,0xcb3adb6d03709192e7734,0x1001010201110,[.raw 2 0x1f77f57 25 0x138020537053505320a30052d14240a230420041c02191415]⟩,⟨2,0x338b1e453e525914afe1c6,0x1001010101120,[.raw 2 0x1f7775f 25 0x138020f37053405320a300a240221021d021c021902161915]⟩,⟨2,0x410c6a005f671a9eee9fda,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b020a37193519341930142e0a2d192c0227142302190a160c0d5a19]⟩,⟨2,0x2d650889630e974cff4a0,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x1b9d07c9c634aaeee2afcc,0x101001010021,[.raw 2 0x377ddfd 10 0x1330201380224020a06]⟩,⟨2,0x108a1bbced93e88beedbc2,0x210010000111,[.raw 2 0x3df7fd5 31 0x130020196387d37193519341933192d01280127032614200a18501201fa19]⟩,⟨2,0x3cb5bcb73f74dbad2bebe,0x2001010110001,[.raw 2 0x3f775fd 8 0x12d020136020304]⟩,⟨2,0xb27dd21422d87b09f4678,0x1211011000011,[.raw 2 0x1d75ff5 29 0xa37193519341930142e0a2d192c0227142302190a160c0d5a19012b02]⟩,⟨2,0x1be7658733bf9ad270eae,0x110101020010,[.raw 2 0x35ddff7 21 0x13702053405330530052d0220041804160a060a11]⟩,⟨2,0xb02d32c33befad356ab08,0x110101011020,[.raw 2 0x35ddd7f 12 0x13702030401380132013006]⟩,⟨2,0x136d451d7ea7df31d06c58,0x110010000121,[.raw 2 0x35f7fdd 12 0x13002013801370132020308]⟩,⟨2,0x18310e1a1803e57730dd8,0x1001010100121,[.raw 2 0x1f777dd 12 0x13801320130060137020304]⟩,⟨2,0x54739dd4ecab378ff7262,0x2110101001110,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6077.length) := [(0x198ed8366b7ae4480552c0,3,40),(0xaaefc0dc85a3e4d27a3f8c,10,31),(0x50a2ba9e4a0f4d46527b12,13,51),(0x3b615c78ea093280a4d176,13,52),(0x3f36cee8771e3d1fe38414,13,53),(0x198bf66100f98ff114003c,14,22),(0x252bf1aedd0b8341db3ffa,15,51),(0x24e829d888b4caa0de8804,16,52),(0x101ffe1ff79f77c55b64a0,17,35),(0x13df8e79f00315b3e9159e,17,54),(0x129864efcb029f73163a48,17,55),(0x6108401076e01aec65df2,17,56),(0x69a28b597058c011c7f84,18,32),(0x1b99d9d11ebf1538afb7bc,19,32),(0x1dd6c61335ec77b3c17760,19,54),(0x17832571003c81aba83960,20,53),(0x22acae7ba79d44771de9cc,21,31),(0xfe1ec296e6aae41f536fe,21,44),(0x2f8e97b2a2f1f9475967c,22,31),(0x18b57173339b86620e364,22,38),(0x98a29a6fc0d7619565dd8,22,39),(0x365517d7e073cf5415d4,22,52),(0x81402f217cc2fd80493c,23,44),(0x156b9632e0cfaee77f5388,23,45),(0x288f81695c5803c6dfda24,24,25),(0xb0770fe3aede41b4a6650,24,28),(0x1646af4b2e628fd623cb04,24,30),(0x2f6435fc0f10e9581c160,24,39),(0x919a9172d0ddcbcfc7360,24,40),(0x2b743f5146f771a1afd44,24,42),(0xb96e34c11a470ec8054be,24,44),(0x44c0ec3aeece8d2ba5f2ec,24,51),(0x4a141b8765c04de2b9c7fe,25,51),(0x259f95136a1e7aa6223104,26,35),(0x714ab94e04376e688b184,26,51),(0x3d2967c0ea11fbd435ac90,26,52),(0xf2e8d0b4561fa7904b8de,27,46),(0xcc6a64ef877bb3ab860cc,27,53),(0x8f898d48a9f415a9fc9f1c,27,55),(0x4b84e5913234df3a4c7eb8,28,32),(0x11079cc07d9ed6c114bbf6,28,45),(0x368a90d6e3ecbdda86b438,29,46),(0xf1fc96aeff231e6f74f1a,29,52),(0x673a1a63fb8bb2cb20bb2c,29,53),(0x61138cfafc18d3c6d5234c,29,55),(0x12a03959976aaccd2fb0a,31,40),(0x1fcf8224bc294e4c978540,31,45),(0x5bf31889670b43d2dd3dde,31,48),(0x4b850ba5b9885c6fcc841a,31,53),(0x707d4a6290766ef9cb638,32,32),(0x6d5d779e2dd5ccd9b0240,32,39),(0x16b8972d99c03b58cec0e4,32,43),(0x324626e2f6581062693096,33,48),(0xb51caa9f096e974c52ea1e,33,52),(0x292e12818aa05fad1b5648,33,54),(0x1e1970d3dae8e229cf6bf6,33,55),(0x142c18ba1c1bf1118a58ac,35,38),(0x461538a7adf16ba2eb44be,36,38),(0x68d8ba89117af96dc7515,38,51),(0xbb181125084c1c00b7668,38,53),(0x4b921d7022dcb9b61b0a0,39,54),(0x65b546048e372384929a0,39,56),(0x576a56d695ffd00db9048,40,45),(0x11f7defbcb7602dced3bdb,40,46),(0xd6c8d8c464f9097f71547,40,48),(0xe19b16e55ba1dca64395a,40,53),(0x80eebce20c462ebb36024,42,46),(0x337a978e327208c756a89,42,48),(0x127e75c7c9f4ac280512a,42,55),(0x78449157c39f81ea24fec6,44,46),(0x87d4bb9bb12186523692,47,51),(0x6e5a71713267c9a0c3330e,50,55),(0x22db1bc1cb8fc099406a6a,51,54),(0x495406e4f6460aed227c12,54,54)]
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
theorem conclusion : AffineWireTree.Solves t6077 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6077

namespace W113Vega13.C00.N6078
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6078
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6078.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1184f4fda65f2e4c194d4,0x110101020001,[.raw 2 0x35ddffd 25 0x138020537053605330530052e1423021a0618021414030f15]⟩,⟨2,0x5ef2a447d1f622f1d8d0,0x110101021001,[.raw 2 0x35ddf7d 23 0x13802030405370536053305300a230219061802160a11]⟩,⟨2,0x1cce6c063ce37c56c170,0x110101021110,[.raw 2 0x35ddf57 25 0x537053605330530052e022104200218021414030f15012d02]⟩,⟨2,0xc8e588ade58022111918,0x110101020110,[.raw 2 0x35ddfd7 23 0xa3705360533053002210220041802150f11012d020304]⟩,⟨2,0x5a854868e504cc8a4f48,0x1001010121001,[.raw 2 0x1f7777d 23 0x12d0203040a3705360533053002210220041802150f11]⟩,⟨2,0xcc2b448e5e404b9bf5f0,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b020a37193519341930142e0a2d192c0227142302190a160c0d5a19]⟩,⟨2,0x1913ccd220a07ad0587a,0x1211011000011,[.raw 2 0x1d75ff5 29 0xa37193519341930142e0a2d192c0227142302190a160c0d5a19012b02]⟩,⟨2,0x154a2498b910254751e30,0x210010000111,[.raw 2 0x3df7fd5 29 0x130026437193519341933192f0427012601962332183c12640301e117]⟩,⟨2,0x2d5ae402eacaeb280252,0x110101020010,[.raw 2 0x35ddff7 21 0x13702053405330530052d0220041804160a060a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6078.length) := [(0x467f35d4dacbc537517c,2,39),(0x299a31f81e04485b0100,3,15),(0xe8bc081abad7e2a32cfc,3,18),(0x172dc11e69a307d09b240,3,19),(0x996018775a8c1d3a614,3,40),(0x6f6a967c0c004643a0a,3,42),(0x3270530519c11de11714,14,20),(0xd02283eaebb9b5119146,14,48),(0xece49661ef30f45383d6,15,51),(0x2a7a69f4a6d912d14157a,17,51),(0xcb10ee48af06b6046bb6,18,55),(0x16f3d9e4a8c891f004cd8,19,35),(0x9585d6362b5aedc664a2,19,54),(0x6ba9d4f068262f4b01c,20,21),(0xea041b0ec35da45a4d20,20,32),(0x17fa3ddb5295e480ca418,20,51),(0x22650b9f1e244db1c17a0,20,54),(0x2e660fc75297401d696,21,39),(0xa5d464573af5e01e62a6,21,55),(0x1133f7157cec8faf3ad3c,22,31),(0x1b8e2328be898ff49b98,22,32),(0x91acf88b6b98cd402ac,22,38),(0x381186f187e4bc2ea868,22,39),(0xf025990d6177313df2a,22,42),(0xfcd0c7a26d1e51e153ba,22,43),(0xf64bba9956f1eb5f60f2,22,48),(0x2d420ba5f1c747f936a2c,22,52),(0x144049febf82370dfe3d0,22,53),(0x123db0cc57200c0a012f2,22,56),(0x344bcb3161029a27a8a6,23,45),(0x64eb1c1b85fe91eb6e94,24,24),(0x816391388d84b62873ec,24,26),(0x1622d837594ec3a8b9f8,24,31),(0x308d23e10a1a36511b72,24,39),(0x64cfc30107ecbd0c7bc,24,42),(0x19071c23b64a9a6d8a3aa,24,43),(0x126f1a1395d41c32c4e66,24,48),(0x233fec529bec21ebe52e,24,51),(0xa35974a451c74d728b8a,24,52),(0x4299ff7d5af0454b4e40,25,25),(0xfd26b88b20071fbbf36a,26,51),(0x1cb40bb87c95351af33e,28,55),(0xab7d11b564081df8e6c4,30,35),(0x177cb4ce3624565ec7e6,31,38),(0x6e46f3c18091340d7d42,31,46),(0x2be2ce5673a97df62b312,31,48),(0x2dd2add1da9878582bf48,31,55),(0x6cfd733ce09b4308a35c,32,32),(0x17f36f301bf50c4055b9c,32,34),(0x12d1b9f9e91b980f76a2,32,39),(0xbae35abc6ed781b907b2,32,43),(0x1622c6f854f5e1f6e9e88,32,53),(0xe8d35f87f5d8386ba38c,32,55),(0x357c81dd698232491a144,33,35),(0xd5635a5c8ad83c56ce4,33,39),(0x3b0be342cd1311bf9e8e,33,51),(0x2c57d87bfbea85ff4b48,33,54),(0x354c7462c01b33ea7e7f0,33,55),(0x7682988be406f46976ece,35,43),(0xd5884e07651ee353041a,36,38),(0x16972005e0bfefc9c873,38,51),(0x4eab54561a9f085b6880,38,53),(0x2655943d14c5b53bf47,38,56),(0x24eae11d61bd9dcff9bb,39,46),(0x29e0d2ab39337879737d,39,51),(0x1de3a7caf67ea98d7c8b,39,54),(0xc951f0b39d74b14ab45,40,46),(0x1d0d612abc88494ad9b5,42,55),(0x132bebb3955bfa5ebd6b4,43,43),(0x45b82777509ac001faad4,43,54),(0xd1cf7f3d9bdb9e228f48,44,48),(0x1910476e5dd2971097ca0,44,56),(0x367f68c2ab8fa63ad148c,46,48),(0x24dfb062bddd56c22690f,47,51),(0x1283c9ead0ec2979be14,47,52),(0x94f55421eadd0caa94c8,48,48),(0x1a7787b217d0e5d4aeec5,49,53),(0x39dfb3eede7aeda71b166,51,54),(0x2e908fe90c03fa90ff4c4,52,52),(0xe92e6e1a00700d47e0f5,53,53),(0x2ac3b017d1d979680e1df,53,55),(0x2b8b932c936b89b50b1b2,53,56),(0x3052db851fd6994328639,54,54)]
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
theorem conclusion : AffineWireTree.Solves t6078 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6078

namespace W113Vega13.C00.N6081
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6081
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6081.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x292d05b386bc2a1ef56c8,0x100101011002,[.raw 2 0x37ddd7f 21 0x1370205320a30052f052d02200216021504140f11]⟩,⟨2,0x443ad8b1cbcca703e343a,0x110101020001,[.raw 2 0x35ddffd 19 0x136021e351e2f0126081a021802160a14370f]⟩,⟨2,0x2cdd6d4dc9ab482dccd26,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x467464485a91b44e194a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x7a6c40520c70b4d8df9c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xb6e89b52b5a925f191a6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x46c3f49dc3881c159f14,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x32de73e2905bc3687dd0,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6081.length) := [(0x73adc9971ae599641768,2,39),(0xa4f42cc983199f56333c,3,16),(0xe699e9ccc6b3115f98cc,3,40),(0xa9bb1880d6d39f73e397a,3,55),(0x58ac5e0e801f6c83e1cc,10,40),(0x11ef3647c77c315a5c00,10,41),(0x11fd99ad1bba4c551c19c,12,42),(0x54d7d9f51e9dd32de4d0,13,20),(0xf1b25cf401738da9b80,13,29),(0x42e1cecfdb2a42317c22c,13,46),(0x284c3d5e0cd01e183af34,13,48),(0x23c10bf5d40c935566652,13,54),(0x191f5c249493aa5a7b76,13,55),(0x13f6a533c2f6bdbcc9060,14,14),(0x217fbf84364cc50a4a7a,14,39),(0x1549aaca244cb024f5d5c,14,45),(0x29c0504c50c8aa1c03884,15,55),(0x10dd73a5e6c9296c917ec,16,47),(0x224b8bfcc57a3d6f4b018,16,52),(0x2ce84ab0e7d92f24aafa8,16,53),(0x21833c05e505a56aa18c,17,43),(0x89890181271495b04a972,18,47),(0x7aa0aab9d77ce8f2a140,18,53),(0x789a1e408471c8ebd3600,19,53),(0x2bcbdf4c85ecd9a35fb0,20,25),(0x2ec4e575b40617416830,20,38),(0x112ba4a7932bda069340,20,39),(0x180d60bf82f5be0d9e74,20,40),(0x1880a9122902782c247c,20,41),(0x6ea7a720068785d69cb40,20,52),(0x3d015ae5a8313fab8cbc0,20,53),(0x347749e954bcdc36ccd96,20,55),(0xe81149d426d6466f3b04,21,21),(0x627fb300621879363b1e0,21,35),(0x159dc6dd6a9b261a27acc,22,24),(0x1b97bd8391b602bcdbc0,22,38),(0x26bf9f34cae88c67cf218,22,43),(0x64f66af28b5426512f66a,22,48),(0x22a8bb7e462fb099d4fde,23,51),(0x8f87360f45c9013bcb8c,24,24),(0x2e82e748d4bebdcb68db4,24,25),(0xd7f0d4666259cd8d740a,24,39),(0x3f8f26c52ba6cfc436508,24,45),(0x339cf610895ba562a0e6,24,47),(0x44c4023ad54d3b44482e6,24,51),(0x21df3eb6e04e79213630c,24,53),(0x597a570cb8a405fcda638,26,51),(0xa002d9f52b8d97132dca,26,53),(0x20308f0546728cfd64fb4,26,55),(0x4617217e61b6ead2b68,27,39),(0xa4665e718720e35b331a,29,39),(0x3757c2d33a2d3581db7a2,29,46),(0x7f54e7d1fc54ef5d8f9a4,29,54),(0x371016b12ccf54957ad24,31,51),(0x1906b367c04f3f39fdde6,31,53),(0x17251e100f6610d824004,32,32),(0x908ac750b27967cc8c364,32,34),(0x2f364927fb90ec581df4,32,35),(0x3b798547a39ce769b6ca,32,42),(0x244fce40a564b0d75fcfc,32,50),(0x39b91dd6964852cf11e2,33,39),(0xcb96e0075ff7d2259684,33,45),(0x387026bab6ab5b533ff6c,33,55),(0x35897d68eebfffa2fd16,35,42),(0x1189ede4da1661659ce08,36,38),(0x444552a41f34af4cca1f,38,45),(0x5a9d2cf8eccfd9bbdec5,38,48),(0x1409af0cb853b46693b93,38,55),(0x67d5ed5556a21d261f8,39,39),(0x3ad79e62433467bbc587,39,46),(0x48dced5986691e832ea1,39,48),(0xed8ff9f3ffb36b1794b,40,49),(0x5ca25b4397ff32939f1,40,52),(0x5c2d13e80f9d0bf79af3,40,54),(0x4a6fd32d036458b1191,41,46),(0x1742bf7ce7cf8a72d44,42,47),(0x267c9e2c4bb03403042e,42,49),(0x11c32cb8be941e7bf1c6a,43,53),(0x14507c8ca200470603ef,44,46),(0x5aa6c0d6df2bb383730d9,46,48),(0x122fbed88053546cc82b8,48,49),(0x55896b46cddbecf396332,49,55),(0x40f2a2a0b2c8489036eff,52,52),(0xc4b93910c96cbf8cf169a,53,55)]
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
theorem conclusion : AffineWireTree.Solves t6081 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6081

namespace W113Vega13.C00.N6082
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6082
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6082.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x239bcb16d892a204aa,0x120101011001,[.raw 2 0x37ddd7d 8 0x136020304013702]⟩,⟨2,0x48728fb2dc11636f8,0x2100101011001,[.raw 2 0x37ddd7d 6 0x13402013702]⟩,⟨2,0x42810ac8e3db1729ae,0x120101010001,[.raw 2 0x37dddfd 8 0x136020137020304]⟩,⟨2,0x227eafe9fa73475fa4,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370134012c06]⟩,⟨2,0x65e87021395c0f75e,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201370134012b06]⟩,⟨2,0xaca1f906857478464,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1370134012c06012b02]⟩,⟨2,0xe9c24b57ca496dd00,0x1001010121110,[.raw 2 0x1f77757 19 0x1e351e2f0126081a021802160a14370f013602]⟩,⟨2,0x14cd26e5cfeafac7e0,0x1021010101110,[.raw 2 0x1f77757 8 0x137020304013602]⟩,⟨2,0x19b855afffff92cd8,0x1001010120110,[.raw 2 0x1f777d7 12 0x137012e012b060136020304]⟩,⟨2,0x19327878db7b3d3556,0x1100101021001,[.raw 2 0x17ddf7d 23 0x134020f370a360a350533052c0220021d041802160f13]⟩,⟨2,0x29215689c97a1e2494,0x101001010021,[.raw 2 0x377ddfd 10 0x1330201370224020306]⟩,⟨2,0x31132d3ddeee24571c,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6082.length) := [(0x283266adb17b040894,2,39),(0x27c776209c7cf7e16e,3,39),(0x1e5283d455c839b4f8,3,40),(0x265d5e4136428f6f56,3,54),(0x7040b45bc86380e944,6,29),(0x11255662ae8e3a96da,13,51),(0x165f566024006a4348,13,52),(0x792c33b5233f41307a,14,48),(0x89b1158d36ddc58e0,14,52),(0x2bea6b53676c6b50,15,51),(0x13f3715d5c39134a82,15,52),(0xc111c18591b1df5a4,16,52),(0x5c5bbc9efee7cf197c,17,35),(0x1237ed9731861f7404,18,52),(0x350058aaeb1bf97812,18,53),(0x10d6e8168f7bfb95c8,19,52),(0x98ba90157b72c11cc,20,24),(0xe8b7b21a6dd85cfbe,20,39),(0x16ce6ec1cb82734d40,20,45),(0x4b41bfb6fd37b3e2e,20,54),(0xd80ed7bc27d67ad040,21,35),(0x2812d314be6e5808,21,39),(0x5af92a872d2c93a8fa,21,48),(0xc6b08c5dc3cabf6f4,21,51),(0x5af4db7882ff4e03ec,22,35),(0xc61729b34ac7893a,22,39),(0x8b29843f4883d2fca0,22,45),(0x25cd1c196e256bf31c,22,48),(0x1051e89c201797356a,22,53),(0x259259779ec46e4,23,24),(0x1542e88802afe55d8,23,29),(0x1f2022dacbf540400c,23,32),(0x5af92a872d2c93a8fa,23,46),(0x2bc8310966b7ab508,23,53),(0x1271354f6546fc85ee8,23,54),(0x2ac3e57d58e584c044,23,55),(0x3db730c763341c9c18,24,25),(0x10da494c1337c971a4,24,29),(0xae4e42747d3348be,24,40),(0x45001e353ac30aaa28,24,44),(0x19fbc30be22c805992,24,53),(0x19f0d35558c1bcff6e,25,51),(0x84b532afdd3a9199a,25,52),(0x5cec634b3763d0ce82,26,52),(0x38d44e354202f08190,27,46),(0x2da79e5174cb584468,27,53),(0x1c27afc680990544ba,28,53),(0x6ca838b742b814710c,29,54),(0xcbd401f8c936cba80,31,32),(0x36253624eab0c7040,31,39),(0x48a25c70a047344884,31,46),(0x669982027ddee0062e,31,53),(0x1177f47a3b3db540364,31,55),(0x1c592213fc910207a,32,42),(0x89716b62c61b1136b8,32,43),(0x2e2494c9e7f69cdc6a,32,44),(0x9d9e5d46345bc28912,32,48),(0x48e8f5c4e62157af96,32,52),(0x80b7d1aba09cc5590c,32,54),(0x156f3ec7ce5ee761f4,33,45),(0x58c9282f31ce668be4,33,48),(0x808df1f474507bfbb0,33,51),(0x4441cf1cc320e08a80,33,52),(0x25a3c4b6852e1a9080,33,54),(0x11c40d97c23d7cabdaa,35,50),(0x139dc999896f7a800c,36,38),(0x7dbdab5b7e815fb28,38,50),(0x7da9cda861966f3f3,38,51),(0x12cab6395a3185a485,39,50),(0x8d8cf5338c6b810b1,39,54),(0x115e42d562a249a216,41,51),(0x1d7c83918dd29615b,42,51),(0x100e3c0b076e16c9e5a,43,53),(0x6ec1621ef726a07f2,44,46),(0x533c841f5118eca8af,46,51),(0x5ae2ae6bbea10d9465,47,50),(0xc0fb8be0a3b2d06784,48,52),(0x6a0a9b2ae359323f8,48,53),(0x96b13dfcc9bcc4e38a,50,53),(0xe85263ff7b4e7ff66c,50,55)]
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
theorem conclusion : AffineWireTree.Solves t6082 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6082

namespace W113Vega13.C00.N6084
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6084
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6084.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xb0e8331,0x110101010021,[.raw 2 0x35dddfd 8 0x131022404013602]⟩,⟨2,0x8e4f81b,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x9776e27,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1b19f62,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0xd7c74d5,0x1001010101120,[.raw 2 0x1f7775f 8 0x136020131022404]⟩,⟨2,0x17262c8,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x7463c54,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x464e506,0x101001010021,[.raw 2 0x377ddfd 10 0x1330201360224020a06]⟩,⟨2,0x1e44835,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020304013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6084.length) := [(0x1a903,0,0),(0x34e02,0,1),(0x34856,0,2),(0x34323,0,3),(0x34bab,0,4),(0x3444d,0,5),(0x3460a,0,6),(0x34dc8,0,7),(0x346f8,0,8),(0x346de,0,9),(0x34a98,0,10),(0x349b3,0,11),(0x34a98,0,12),(0x1a581,1,1),(0x347d4,1,2),(0x34887,1,3),(0x34b2b,1,4),(0x34575,1,5),(0x34754,1,6),(0x34c34,1,7),(0x34acb,1,8),(0x34ac1,1,9),(0x34b28,1,10),(0x3494b,1,11),(0x3487e,1,12),(0x1a47b,2,2),(0x349b1,2,3),(0x34aaa,2,4),(0x347b1,2,5),(0x3474a,2,6),(0x3479e,2,7),(0x34d9c,2,8),(0x34db1,2,9),(0x34a22,2,10),(0x34d4a,2,11),(0x34482,2,12),(0x1a5fa,3,3),(0x349e5,3,4),(0x34a4e,3,5),(0x34d3f,3,6),(0x34a4d,3,7),(0x34dbb,3,8),(0x34dda,3,9),(0x347ef,3,10),(0x34b3d,3,11),(0x347fb,3,12),(0x2e5bb38,3,32),(0x860e02cf,3,45),(0x1a59a,4,4),(0x34a2f,4,5),(0x34bb1,4,6),(0x34c0d,4,7),(0x347e1,4,8),(0x347e7,4,9),(0x34aee,4,10),(0x3479e,4,11),(0x34c4f,4,12),(0x1a99a,5,5),(0x3476f,5,6),(0x345bf,5,7),(0x34ecc,5,8),(0x34edf,5,9),(0x3450d,5,10),(0x34897,5,11),(0x34cdb,5,12),(0x1a5cc,6,6),(0x34b7d,6,7),(0x34e5f,6,8),(0x34e65,6,9),(0x34d51,6,10),(0x34a11,6,11),(0x343cb,6,12),(0x5481d1b,6,29),(0xeec990d,6,43),(0x328bf834,6,48),(0x1a8c6,7,7),(0x348aa,7,8),(0x348a8,7,9),(0x34ad6,7,10),(0x3459d,7,11),(0x34ad0,7,12),(0x1a410,8,8),(0x34825,8,9),(0x3491a,8,10),(0x34908,8,11),(0x34e3f,8,12),(0x1a41c,9,9),(0x3490d,9,10),(0x348ea,9,11),(0x34e3f,9,12),(0x1a76d,10,10),(0x34d2c,10,11),(0x345e2,10,12),(0xb85563b,10,50),(0x382533c3,10,51),(0x1a82c,11,11),(0x34521,11,12),(0x1a613,12,12),(0x10400bc61,12,52),(0x2e0fef5,15,36),(0x325ce9f,20,36),(0x8c42524,20,52),(0x1535fa3d,21,36),(0x7c5722,21,53),(0x13f308d,22,32),(0x8341c2f2,24,35),(0x4c277c92,24,36),(0x3ad47b,24,39),(0xa0020a,24,40),(0x7b6c895,24,44),(0x334f99f,24,52),(0x254f372,25,52),(0x5aacc1c,26,36),(0x24737927,27,36),(0x25d5134,28,32),(0x32ca40,28,46),(0x38d78370,29,36),(0x14d8f5,29,38),(0x447d3e,29,40),(0x86181b9,29,44),(0x12cef831,29,45),(0x157bdabc,29,46),(0x1f2d3248,29,52),(0x21d0b010,32,34),(0x1d1f41fa,32,35),(0x51620d11,32,36),(0x12ac419,32,39),(0x317994ce,32,44),(0x4616329,32,48),(0x2482a5da,32,52),(0x81b0b46,33,36),(0x6c24099,35,43),(0x11bf57fa,35,50),(0xc6a6d924,35,54),(0x2936c118,35,55),(0x52a95b9,36,38),(0x920973f,36,53),(0x652f0984,36,54),(0x16a34ac2,36,55),(0xee24af,38,50),(0x12f227a,39,50),(0x1237ba,39,52),(0x77af8b,39,53),(0x6786c08,39,55),(0x6e534b,40,46),(0x136395a,40,50),(0xc71050,40,51),(0x4bc8b9,40,52),(0x1451f5,40,53),(0x14d5ab5,40,55),(0xf8d6d,42,53),(0x45771272,44,46),(0x15e92e05,44,55),(0x2c9d634b,45,52),(0x1605f37b,45,55),(0xace2ea8,46,48),(0x383c6ae,46,50),(0x1e7cc0a0,48,55),(0x297626fe,50,53),(0x130d32d0,52,52),(0x4a5d3b1f,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2c543,![5,-17,-26,21,19,-15,6,40,9,9,21,-26,-22]),(0x1afee5,![21,-8,17,40,-12,25,-2,7,-26,-26,6,-18,18]),(0x481e7fc,![4,1,0,-3,1,-3,-1,1,-2,-2,2,1,-1]),(0xae1f8,![40,15,4,-25,7,-31,-12,8,-23,-23,16,8,-7]),(0x963b0,![13,-6,26,-2,-26,40,-9,-31,-29,-29,-6,25,21]),(0x5a2c60f,![0,1,1,4,-2,-1,-1,3,-1,-1,-2,-1,2]),(0xc381d,![1,-10,-10,-40,17,8,6,-29,7,7,19,14,-20]),(0x1aaeb7,![12,22,15,-3,-18,-40,12,4,-13,-13,11,31,-22]),(0x5f926,![40,13,-13,-24,5,-10,-24,8,-7,-7,6,-15,22]),(0x29f6b,![3,26,40,-16,-26,17,20,-27,-34,-34,-12,27,36]),(0x2bac2,![7,17,-18,-40,7,-19,11,-10,5,5,26,10,1]),(0x4c571,![40,14,-21,-18,5,6,-27,25,-8,-8,-21,-36,40])]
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
theorem conclusion : AffineWireTree.Solves t6084 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6084

namespace W113Vega13.C00.N6085
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6085
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6085.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x96f155d26de8ddc,0x110101010021,[.raw 2 0x35dddfd 8 0x131022404013602]⟩,⟨2,0xc1ff8d14916d20,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2f2662ed7a4e7d0,0x1001010101120,[.raw 2 0x1f7775f 8 0x136020131022404]⟩,⟨2,0x1391da9b15dbd14,0x1001010201110,[.raw 2 0x1f77f57 27 0x136020a3705340530052d0a240220021d021c021602150a0a0f17]⟩,⟨2,0xd43419c86fd278,0x1011010201110,[.raw 2 0x1d77f57 10 0x136020a040137020004]⟩,⟨2,0x3324be55baa01ec,0x101001010021,[.raw 2 0x377ddfd 10 0x1330201360224020a06]⟩,⟨2,0x5a226c8172e47c8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1687856d024828c,0x110101211000,[.raw 2 0x35ddd7f 14 0x137020a02030601360132013006]⟩,⟨2,0x1de21dc17951d30,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xf55f03b7e82f64,0x210010000111,[.raw 2 0x3df7fd5 14 0x13002013701360134020a02090a]⟩,⟨2,0xc291d66001e3e4,0x1200101011001,[.raw 2 0x1fddd7d 14 0x13402013701360130020a02090a]⟩,⟨2,0x3588385475abf8,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x2beb4b53205424c,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020304013002]⟩,⟨2,0x455d502ec8cf3c,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x11b9be5b9633420,0x1211010000111,[.raw 2 0x1d77fd5 12 0x130020c0209060137020304]⟩,⟨2,0x831a50af655e80,0x1001010200111,[.raw 2 0x1f77fd5 14 0x13601320130060137020a020306]⟩,⟨2,0x16afa84082a865c,0x1011010200111,[.raw 2 0x1d77fd5 23 0x5320a30052f052d02200216021504140f110137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6085.length) := [(0x33d276f410b8ac0,0,32),(0x75fea456be69360,3,23),(0x11a0eca8f34138c8,3,24),(0xa14a2e86ac3dc00,10,23),(0x178a4a22ee7eec60,10,24),(0x2b44e2ed2cec5470,10,27),(0x142d67ab6d99f7e8,10,29),(0x1bb113f1305e55e0,10,31),(0x6f54fe8dbe0dc0,10,40),(0xa90f1678fdd40f4,13,52),(0x27289cda9b1ca40,14,46),(0xac82a2a4fa95f94,15,52),(0x239056bb80192e4,17,55),(0x2d8a2a9575d81e8,21,53),(0xa3a4888cfd3261c,21,54),(0x1659b953d46b2c8,22,22),(0x92c425087bd46c0,22,32),(0x24a18aa4b6a1aa8,22,35),(0x433dfa6596eea1c,22,45),(0x11f74e7462cb880,22,53),(0x68c14567b911824,22,54),(0x1a30c63515c9878,23,32),(0x1d3d75c93daf218,23,53),(0x311fd7a34ab1b50,24,25),(0x14debdbc6c483d0,24,35),(0x1d27e996be22b090,24,36),(0xa37e8df50bf7c,24,39),(0xde487be9b9d1218,24,44),(0x1ef954170e3a0ad4,24,55),(0x7a86816447e4ace,25,52),(0x1128fb22a18796ac,26,52),(0x5e9781a5ce55550,27,36),(0x14cf5b7922040ad0,27,46),(0x7549275738957ac,27,55),(0x3c9abab5c3e938,28,32),(0x1288d3a81fb9a10,28,53),(0x21552f0c06eff08,29,29),(0x13a643013520bc68,29,36),(0x3bb73cf89a7c10,29,38),(0x38385c7597c728,29,40),(0x2148f87f32f878c,29,44),(0x11705cf634b5fdc0,29,46),(0xa540e458afe2518,29,55),(0x2d62826f28af150,31,32),(0x3762e7b0439b1c,31,38),(0x34ce1f87d9d984,31,48),(0xc9a3120119e4518,32,36),(0x100b8acf6a46de0,32,43),(0x439165754118f4c,32,48),(0x27addcbecdc16b8,32,51),(0xbf4b3d687e3e1a,32,52),(0xdee0815cee9fd8,32,53),(0x1ac704436c8b9e04,32,55),(0xa128cbbf4a9e9cc,33,48),(0x6eb3b5997856cc2,33,52),(0xfb3e2c16ca1a15c,33,55),(0x8b58ed041b87c6c,35,45),(0x947d77a259b8bc,36,38),(0x562b88c2338df9,38,52),(0x151eae4d294c2fe,39,48),(0x4499a7296e42046,44,46),(0x1a71cc6e778fa168,45,45),(0x10e8c07910e50144,45,49),(0x11e5c3efed19905e,45,53),(0x2f3a6da8bfab704,46,46),(0x1f6ea346ff2a59f0,46,48),(0x77df72fda0b426d,46,52),(0x1c7afc6c732fa2ec,48,48),(0x20d8c94072c8026,48,53),(0x184f45a1f4fdc8,50,53),(0xa4e12e4a7965ee6,50,55),(0x5bfac9f4de50f16,51,51),(0xa48d7876a6e5110,51,53),(0xaa9a6e376656044,51,55),(0x18a9c04c40a0cd78,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t6085 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6085

namespace W113Vega13.C00.N6088
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6088.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1b5178659326ef3ea3ca,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x45d9bd4f48b420c7c6e6,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x189952504d49fe205c26,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,0x1bb3ea5eac729813a34c,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201340224020306]⟩,⟨2,0x216918f60a699f4e36ce,0x1211011000011,[.raw 2 0x1d75ff5 13 0x136012f012c01250209012b02]⟩,⟨2,0xbcf6b4bd17b289232fc,0x1101001011021,[.raw 2 0x177dd7d 10 0x12f0203040134022404]⟩,⟨2,0x99fd8b36a08c97e69f6,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x194039fce182ca68acf4,0x200100111100,[.raw 2 0x3fdf55f 13 0x12b020136012f012c01250209]⟩,⟨2,0x3262a30a07a434c43516,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x5dd1ecbc82929a6434c,0x1100101011021,[.raw 2 0x17ddd7d 10 0x12f0224020306013402]⟩,⟨2,0x66fccc9eb722eb8daba,0x101001020011,[.raw 2 0x377dff5 19 0x133020536052d0a24042002180214020d0a0f]⟩,⟨2,0xce4e439d83a8603dfa6,0x10110101120,[.raw 2 0x3dd775f 10 0x1340224020306012f02]⟩,⟨2,0x40d79dc38f10e6e32966,0x1010010001112,[.raw 2 0x1df7f57 10 0x136020132012c012b06]⟩,⟨2,0x53dcad21cd4cdc8ee9a,0x1010110121100,[.raw 2 0x1dd775f 19 0x536052d0a24042002180214020d0a0f013302]⟩,⟨2,0x4a64dd890bc69043dd20,0x201001010011,[.raw 2 0x3f7ddf5 10 0x133020136012b012506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6088.length) := [(0x31626c6bd20960452c0,6,39),(0x18b2e763a016dc7cb6d0c,12,43),(0x1278d3ea8bf9009e347c,14,24),(0x1190f0959dc15e6ff2da0,14,51),(0x2926a044da26e0c32dc6,14,54),(0x3eda3c4b7f0afca63a20,15,36),(0x936b79ab1333acefb124,15,54),(0xd57cee917cd33ff2d728,16,50),(0x2602e0e0a2a944c8094,17,39),(0x61107ddfb52efee1e3c4,20,51),(0x54a05ac76d1261258c2,21,39),(0xd20b24627ec6a8cdfda,21,51),(0xb3f65140dc71d21f4480,21,52),(0x17cc848f661577b99c64,23,23),(0x547720cb9876e67e204,23,25),(0x5d9e6b728ef01b529e04,23,29),(0x95a82409d2eb1bc1be6,23,40),(0x16c975d6ad83a12572a0,23,46),(0x100e9217e45d9db960f2,23,51),(0x97c19e67ad66dcf08e9e,23,52),(0x112a4ca30c550394d920,24,25),(0x55de42722ac12a021b6,24,39),(0x749bc1deadccbf648a,24,42),(0x3b09cef3767a9e053b1a,24,44),(0xb6335eebef8feb0d17a,24,46),(0x170c98a1ec5510d04620,25,28),(0x7601903480475f79a884,25,50),(0xa5f069be343b2f7e67e4,26,36),(0x10c52075344e86f036c8a,26,54),(0x697b554b70ff4ca057c,27,29),(0x68b3e9c287787746772,27,46),(0x694e28346eb87ed28a8e,27,52),(0x3e0c98f5993d1334c98,28,32),(0xb87e70d60c82353bf640,28,36),(0x14ec5d722cfb2688056c,29,29),(0x2871afa2e380c816a80,29,31),(0x1ac8a137999c51afc024,29,32),(0x25b40ff2f152449d97c,29,40),(0xf7ddf71da55729c80bac,29,44),(0x32979295fd24884f758,29,45),(0x1d4c0b5e5734d4851d2,29,46),(0x9441006d5a111c17848,30,32),(0x307a1a4479958f33b4c,30,50),(0x9b59717abe92d19ebac,30,54),(0x46707dd115204aebbde4,31,32),(0x1d1ec9db258dcf047d0,31,38),(0x8a53f157a86d55b71c2,31,39),(0x2250d36bb8a38659e3b0,31,52),(0x168d8b6b51effda40c1ba,31,54),(0x72acb0cec4528311614,32,32),(0x1bec1d9ba01183e5cd6,32,39),(0xdf9edbd236dd6aa887e,32,40),(0x10341f482a4b1cb1b6118,32,43),(0x5f19268e798c7383d26c,32,48),(0x63e555f146cf2e12a6fe,32,52),(0x4beb18b7b6326bcc6cf2,33,51),(0xa743a3bfd1fe84adae,36,38),(0x54c759c736f53c2d97fe,36,42),(0x3cffc9c4c7d1b92c0a1,38,51),(0x15dda5a98bf75ad245cc,38,54),(0xc3d3f4796e88d813da,39,43),(0x102499664abf4870e4b,39,50),(0x6c940e8f8c5b0c9e92f,39,52),(0xfd1d2cc048ab278e125,39,54),(0x15004f3775ab4fe7c01e,40,46),(0x8eca84ba5a07057e532,40,50),(0x14979b5a8a7a913f6f5,40,51),(0x73534ed7738bb16c339,40,52),(0x17133aeeb247e6c55740,40,54),(0x394eedfd88a4d14840,41,51),(0xa899513db128525ad28,42,43),(0x132448b7a38a59f133e9,42,51),(0x8490f26f6241b854820,42,52),(0x112d7f5781d9da0dab51,42,54),(0xb65a9419779dd4290d3,43,47),(0x86833b4531746b0f86ec,48,54),(0x905d5548427b0c279057,50,51)]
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
theorem conclusion : AffineWireTree.Solves t6088 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6088

namespace W113Vega13.C00.N6094
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6094
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6094.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,45871,0x1011011000211,[.raw 2 0x1d75ff5 8 0x137020604012b02]⟩,⟨2,4392,0x1011011200011,[.raw 2 0x1d75ff5 12 0x13801370132022308012b02]⟩,⟨2,0x19a11,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,72534,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,16084,0x11011000211,[.raw 2 0x3d75ff5 10 0x13a020604012b020c04]⟩,⟨2,44950,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,435,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013801370132022308]⟩,⟨2,0x2daca,0x1001010101120,[.raw 2 0x1f7775f 8 0x13b020131022404]⟩,⟨2,59077,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,39879,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x2ce3f,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020136020c020306]⟩,⟨2,18954,0x11010000211,[.raw 2 0x3d77ff5 10 0x13a02012b020c020606]⟩,⟨2,29972,0x1012010000111,[.raw 2 0x1df7fd5 8 0x137020136020304]⟩,⟨2,0x25b9b,0x110101010021,[.raw 2 0x35dddfd 8 0x131022404013b02]⟩,⟨2,37399,0x1100101011021,[.raw 2 0x17ddd7d 10 0x12f0224020306013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6094.length) := [(1841,0,0),(3903,0,1),(3773,0,2),(4097,0,3),(3734,0,4),(3647,0,5),(4068,0,6),(3865,0,7),(3884,0,8),(3849,0,9),(3939,0,10),(4033,0,11),(4018,0,12),(1677,1,1),(3888,1,2),(3314,1,3),(4101,1,4),(4254,1,5),(3145,1,6),(3922,1,7),(3979,1,8),(3926,1,9),(3745,1,10),(3576,1,11),(3705,1,12),(1765,2,2),(3916,2,3),(4009,2,4),(3269,2,5),(3456,2,6),(3793,2,7),(4011,2,8),(3990,2,9),(3986,2,10),(4412,2,11),(3861,2,12),(93334,2,56),(1358,3,3),(4325,3,4),(4384,3,5),(2954,3,6),(3799,3,7),(3959,3,8),(3955,3,9),(3645,3,10),(3316,3,11),(3489,3,12),(0x60163b,3,35),(0x1da481,3,36),(10779,3,39),(27857,3,40),(0x179b03,3,45),(0xeeb7a,3,59),(1759,4,4),(3830,4,5),(4544,4,6),(3795,4,7),(3732,4,8),(3722,4,9),(3837,4,10),(3734,4,11),(3925,4,12),(0x40bcd1,4,36),(1321,5,5),(3962,5,6),(3747,5,7),(3979,5,8),(4029,5,9),(4184,5,10),(4985,5,11),(4079,5,12),(1177,6,6),(3923,6,7),(4159,6,8),(4203,6,9),(3650,6,10),(3958,6,11),(0x29474e,6,12),(0x25d8a7,6,34),(0x13c198,6,55),(0xb5bd4,6,56),(1910,7,7),(3837,7,8),(3880,7,9),(3912,7,10),(3856,7,11),(3864,7,12),(1792,8,8),(3594,8,9),(3790,8,10),(3701,8,11),(3847,8,12),(1816,9,9),(3823,9,10),(3730,9,11),(3900,9,12),(1839,10,10),(3474,10,11),(3720,10,12),(0x45c50,10,14),(0xbc805,10,18),(0x18f73,10,40),(0x6c259,10,48),(1282,11,11),(3571,11,12),(1851,12,12),(0x18b4f,12,24),(0x1c9318,12,36),(0x2e8c5,12,43),(0xa775e,12,51),(0x138f8b,12,58),(0x2e74ad,12,59),(0x10d388,13,36),(0x247ff,14,52),(0x5bb9e,14,58),(0xa0ce8,15,36),(0x1fed0,18,46),(226,20,50),(35241,22,24),(57236,22,59),(0xd2224,24,35),(0x66b7c,24,36),(0x3796a,24,56),(67199,29,32),(0x81a17,29,36),(1838,29,38),(0x5a6e2,29,46),(0x62086,29,51),(0x38c66,31,56),(0x2b7d3,32,34),(0x4b133,32,36),(0x28b42,32,48),(0x36b7a,32,56),(50591,33,36),(26043,35,39),(0x1b5d8b,35,58),(0xe78fc,35,59),(31267,36,38),(0x7615c,36,47),(0x159c2b,36,53),(0x13d77a,36,56),(30847,38,51),(58427,40,46),(0xc3a1c,43,56),(0x189e3,45,45),(0xce477,45,51),(0x13537f,45,53),(0x6aa4e,45,56),(0x5bd56,45,58),(0x9ecc8,46,48),(0xaf974,46,51),(0x3254a,46,56),(92802,46,58),(0x79369,48,53),(4441,48,55),(40300,48,58),(31294,50,52),(0x9b857,50,56),(0x2b2e3,51,55),(89167,51,56),(0xc0a30,55,58),(0x373328,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1317,![0,11,23,13,-21,26,40,0,-14,-14,-5,-32,0]),(1059,![12,2,6,4,11,8,-14,15,-40,-40,-3,23,1]),(331,![4,2,-5,40,-13,7,-28,15,7,7,-24,-9,2]),(2896,![12,-24,10,-40,14,37,-32,3,2,2,-13,-35,-14])]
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
theorem conclusion : AffineWireTree.Solves t6094 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6094

namespace W113Vega13.C00.N6095
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6095
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6095.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3424536b9705a058b4,0x110101021001,[.raw 2 0x35ddf7d 14 0x13b0203040134012e012b020c08]⟩,⟨2,0x34b7f45b3d03d4b348,0x110101011002,[.raw 2 0x35ddd7f 8 0x13b020304013902]⟩,⟨2,0x9650c427a511cedbfe,0x120101010001,[.raw 2 0x37dddfd 10 0x13b020134020c020306]⟩,⟨2,0xba68e2482a87125ace,0x110101010002,[.raw 2 0x35dddff 8 0x13b020139020304]⟩,⟨2,0xb107df9acbef855c30,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4ac4c3b4ac24b62b8e,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x9098016a2604451108,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020138020204]⟩,⟨2,0x16381f1dbbea1ade84,0x1001010100112,[.raw 2 0x1f777d7 8 0x13902013b020304]⟩,⟨2,0x69d226e078c0fd6644,0x1100100111200,[.raw 2 0x17df57f 10 0x12b020c04013a020604]⟩,⟨2,0xbf06ad89d550fe7f2,0x1001010101112,[.raw 2 0x1f77757 8 0x139020304013b02]⟩,⟨2,0x1cdbf8b53cd65dcac4,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0xa99cc3f3e21c18fcc,0x11010000211,[.raw 2 0x3d77ff5 10 0x13a02012b020c020606]⟩,⟨2,0x1133769f69197f80e9e,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020136020c020306]⟩,⟨2,0x15951601c6c4e6190a,0x210010001111,[.raw 2 0x3df7f55 10 0x1300203040136020c04]⟩,⟨2,0x1ba3a9f959d6accd6a,0x1012010000111,[.raw 2 0x1df7fd5 8 0x137020136020304]⟩,⟨2,0x9c438c78dfc2c3f31e,0x1021010100110,[.raw 2 0x1f777d7 10 0x134020c04013b020304]⟩,⟨2,0x49861558c508c35914,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201340224020306]⟩,⟨2,0x69f3db46d9bda4f944,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x3c0e98bb446dac64a4,0x110121001110,[.raw 2 0x35ddf57 8 0x138020204012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6095.length) := [(0x119d8ac1b1fa614a138,3,40),(0x73c6d88a6080c2488,10,23),(0x3c83efad6159f007338,12,18),(0x20530918d1f5a3d6f38,12,22),(0x1541a7456b857ea8284,12,23),(0x672d63aa140a6bad58,12,26),(0x6a0a7a6dc633f2c3fc,12,31),(0x2a274dd2ae93fc75818,13,36),(0x9d371e058b8cd4fcf0,14,52),(0x3ca37d2a5a89bfcbea,14,53),(0xda2773f8ec94bb7dc2,14,56),(0xe67b594476729bbe94,15,36),(0x3f4c42a34bae75146a,17,51),(0x92ccb47bf3f07fc1f4,18,20),(0x14e6b9fd2aa0603a5c4,18,32),(0x1176e4993111da7bbec,18,46),(0x2d8459b4a972af1d0d4,18,47),(0x14da6d0508ecab2de7c,18,52),(0xb2e8cc5d672bc1aedc,18,56),(0xc1f2853e676f9f8dce,19,46),(0xa3a9634f82593faf2,20,39),(0x2c6c4ff3ea57e86a8e0,22,46),(0x1f08630efe4d9fead60,23,52),(0xe5c9ed4d7604bee406,23,56),(0x585464299d6eddb404,24,36),(0x78db320a363e41da20,24,45),(0x24fb3c63bfc12c5862a,24,47),(0x42d7c1f7215b25466c,24,59),(0x7e3df1bb47a3704802,25,46),(0x1e4e295653532d2d05e,25,55),(0x7864cf4c6dd83f7ba6,25,58),(0x8b3cea90ea058dfa08,26,47),(0xb9335a70c9f9d49c36,27,56),(0x1534f6eb293ba25900,29,36),(0xb403508fe9130eaf1c,29,46),(0x11ebc591add1b875d82,29,51),(0xe9bd724d6cb0055b34,29,56),(0x11a2db889ec08dd43d2,31,47),(0x984e561928015ca22c,31,52),(0x14f573f597db73e457a,31,56),(0x238b903df78f0a76af8,32,35),(0x2ab002f7a1d2517d62,32,39),(0x3295b82c0464629d9c8,32,57),(0x2daac6888622a5f7394,33,36),(0x4f50097f3f695564b6,33,56),(0x2c2bbbd996c05db4f04,35,48),(0xe21f95a1997290fe2a,36,38),(0x2be631d2b38d5541cc,36,41),(0x3ba6a9a38bf586b43f,38,51),(0xa7a97e2e542ba38a2,38,58),(0xbba100458670e079,39,39),(0x73ff14075fb70c57a,39,47),(0x7dcaa7299b1af508e,39,51),(0x2178d0fbfcb4de99f2,39,52),(0x99c7cce20add2bdf11,39,55),(0x5852675989eef49038,40,58),(0x1a292efc9e513d3444,41,46),(0x20a96aaa4542d646c1,42,52),(0x10e8b39b42a80555711,43,43),(0x3eb6501ea25f897ced1,45,45),(0x3562845753ce40211d,45,58),(0x185819e71d87bda9389,46,47),(0x5d88a1b4b71ba0bb06c,46,48),(0x35b78f511a3a8b81283,47,47),(0x38e64054314211da556,48,48),(0x8883498106e6419f9ca,48,53),(0xcf33a14be95fd79621,50,56),(0x58af2db627274e7d27,51,51),(0x18d83ba0d2dcb0e8fc6,52,57),(0xdfe66b23f1e7feb814,53,53),(0x1e839cd802a78c80a91,56,58),(0x18be70105565b0f2856,56,59),(0x690363586186678e496,59,59)]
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
theorem conclusion : AffineWireTree.Solves t6095 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6095

namespace W113Vega13.C00.N6097
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6097
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6097.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,64878,0x210010000111,[.raw 2 0x3df7fd5 8 0x13002013a020904]⟩,⟨2,0x1ec3d,0x1012010000111,[.raw 2 0x1df7fd5 8 0x137020136020304]⟩,⟨2,0x2387b,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012b020604]⟩,⟨2,58616,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13702013a02]⟩,⟨2,23227,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,65321,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,1754,0x210010001111,[.raw 2 0x3df7f55 10 0x1300203040136020c04]⟩,⟨2,32517,0x1011011000211,[.raw 2 0x1d75ff5 8 0x137020604012b02]⟩,⟨2,13302,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,0x1b096,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,0x1fe0e,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020138020204]⟩,⟨2,52313,0x110120001110,[.raw 2 0x35dff57 12 0x1380137012b06012d020604]⟩,⟨2,13334,0x110121001110,[.raw 2 0x35ddf57 8 0x138020204012d02]⟩,⟨2,5962,0x100101011021,[.raw 2 0x37ddd7d 12 0x13302240203060134020c04]⟩,⟨2,0x251ef,0x101001020011,[.raw 2 0x377dff5 23 0x13302053b0535052e052d142404200418020f140a1413]⟩,⟨2,3869,0x101001010021,[.raw 2 0x377ddfd 23 0x13302193b322404210219021702150e140410020f4113]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6097.length) := [(9697,0,0),(20008,0,1),(19686,0,2),(19271,0,3),(19256,0,4),(19885,0,5),(19965,0,6),(19696,0,7),(19924,0,8),(20026,0,9),(19319,0,10),(19551,0,11),(19773,0,12),(0xb21d9,0,56),(0x58c1d,0,59),(9674,1,1),(19750,1,2),(19923,1,3),(20182,1,4),(19371,1,5),(19629,1,6),(19648,1,7),(19362,1,8),(19374,1,9),(20017,1,10),(19883,1,11),(19779,1,12),(9655,2,2),(19481,2,3),(19748,2,4),(20074,2,5),(19645,2,6),(19844,2,7),(19814,2,8),(19757,2,9),(19957,2,10),(19227,2,11),(19085,2,12),(0xd7bef,2,58),(0xa6c63,2,59),(9527,3,3),(19367,3,4),(20251,3,5),(20026,3,6),(19829,3,7),(19941,3,8),(19928,3,9),(19816,3,10),(19134,3,11),(19210,3,12),(37186,3,40),(0x1733be,3,47),(0x1f8768,3,56),(9480,4,4),(19944,4,5),(19809,4,6),(19666,4,7),(20083,4,8),(20162,4,9),(19041,4,10),(19613,4,11),(19817,4,12),(9527,5,5),(19558,5,6),(19514,5,7),(19418,5,8),(19353,5,9),(19666,5,10),(20372,5,11),(20303,5,12),(9711,6,6),(19665,6,7),(19581,6,8),(19637,6,9),(19742,6,10),(19784,6,11),(0x472b6,6,12),(0x527b4,6,59),(9799,7,7),(19702,7,8),(19667,7,9),(19499,7,10),(19911,7,11),(19937,7,12),(9657,8,8),(19353,8,9),(20069,8,10),(19855,8,11),(19834,8,12),(9684,9,9),(20041,9,10),(19851,9,11),(19803,9,12),(9422,10,10),(20060,10,11),(20162,10,12),(9437,11,11),(18876,11,12),(0x15d8f5,11,51),(9384,12,12),(0x21502b,12,36),(0x12dda4,12,43),(0x2b9dbb,12,51),(0x206593,12,53),(0x12be7e,12,57),(0x2067d,13,51),(1784,15,51),(0x623be,17,59),(32444,21,29),(0x1d8d4,22,29),(0x675e3,22,56),(57365,23,55),(67381,24,35),(0x21cef,24,48),(0x1c74a,24,55),(5405,26,55),(0x1fe05,27,59),(0x9c7c1,29,36),(0x6e188,29,48),(0x7adc4,29,50),(0x52836,29,51),(76659,29,52),(0x69f93,29,57),(0x134bde,31,55),(0x702e0,31,56),(1233,32,39),(0x3e483,32,48),(0x406f9,32,56),(0x7fa35,32,59),(0xbf7f0,35,46),(85033,36,38),(91332,36,40),(0x47e36,36,43),(0xf6bd6,36,47),(0x243836,36,48),(0xed35e,36,54),(0x23d8f9,36,58),(28841,39,46),(17413,40,53),(9952,43,48),(30072,43,56),(0x7baf0,45,45),(0x2bfda,45,46),(0xebe0a,45,50),(0x4226c,45,51),(0x1b28ea,45,53),(0x47b66,45,59),(0xbb1eb,46,50),(0x66a92,46,52),(82134,46,55),(0x7f596,47,51),(0x4ec2f,48,51),(0x1c829c,48,59),(0xda403,50,56),(0x6d082,50,59),(0xac344,51,56),(40193,52,52),(61564,53,56),(0xc29fd,55,55),(0x63289,57,58),(0x17f5d4,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(36043,![2,-2,-1,0,3,0,-1,1,-2,-2,4,-1,-2]),(1162,![21,-18,-14,3,33,0,-7,9,-18,-18,40,-15,-23]),(327,![24,11,-19,31,-6,4,-40,3,11,11,-18,-2,-14]),(236,![15,-19,23,35,17,-38,-10,-10,-19,-19,-4,40,38])]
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
theorem conclusion : AffineWireTree.Solves t6097 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6097

namespace W113Vega13.C00.N6099
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6099
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6099.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x24325,0x1211011000011,[.raw 2 0x1d75ff5 13 0x13c0130012f01250209012b02]⟩,⟨2,6292,0x1011011200011,[.raw 2 0x1d75ff5 21 0x33c023402320130012f0125042404230411012b02]⟩,⟨2,74557,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,36172,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x2285e,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020138020204]⟩,⟨2,2698,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012b020604]⟩,⟨2,67271,0x210010000111,[.raw 2 0x3df7fd5 8 0x13002013a020904]⟩,⟨2,36777,0x210010001111,[.raw 2 0x3df7f55 12 0x13c0130012b060136020c04]⟩,⟨2,0x1d84e,0x101001010021,[.raw 2 0x377ddfd 12 0x13302013a01350134022408]⟩,⟨2,65443,0x110020000111,[.raw 2 0x35fffd5 30 0x13002643c4b3a643819361932022703261e20141d3c1964183217039019]⟩,⟨2,86846,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13702013c0136012b06]⟩,⟨2,54967,0x100101011021,[.raw 2 0x37ddd7d 14 0x13c0133012b0224080134020c04]⟩,⟨2,91472,0x1011010200110,[.raw 2 0x1d77fd7 16 0x134020c04013c013b012b022402230a]⟩,⟨2,66928,0x100101211001,[.raw 2 0x37ddd7d 16 0x13c013b012b022402230a0134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6099.length) := [(2856,0,0),(5741,0,1),(5724,0,2),(5660,0,3),(5745,0,4),(5733,0,5),(5687,0,6),(5701,0,7),(5738,0,8),(5715,0,9),(5680,0,10),(5753,0,11),(5700,0,12),(2855,1,1),(5703,1,2),(5681,1,3),(5742,1,4),(5712,1,5),(5734,1,6),(5688,1,7),(5721,1,8),(5714,1,9),(5669,1,10),(5772,1,11),(5679,1,12),(2849,2,2),(5728,2,3),(5712,2,4),(5731,2,5),(5759,2,6),(5719,2,7),(5690,2,8),(5761,2,9),(5736,2,10),(5701,2,11),(5722,2,12),(2889,3,3),(5706,3,4),(5681,3,5),(5669,3,6),(5771,3,7),(5750,3,8),(5713,3,9),(5672,3,10),(5773,3,11),(5734,3,12),(0x13880c,3,45),(2871,4,4),(5729,4,5),(5770,4,6),(5675,4,7),(5718,4,8),(5685,4,9),(5775,4,10),(5678,4,11),(5672,4,12),(2880,5,5),(5768,5,6),(5696,5,7),(5699,5,8),(5706,5,9),(5793,5,10),(5660,5,11),(5711,5,12),(2897,6,6),(5674,6,7),(5705,6,8),(5702,6,9),(5847,6,10),(5634,6,11),(5683,6,12),(2890,7,7),(5721,7,8),(5756,7,9),(5671,7,10),(5734,7,11),(5775,7,12),(2869,8,8),(5696,8,9),(5717,8,10),(5732,8,11),(5714,8,12),(2877,9,9),(5718,9,10),(5681,9,11),(5757,9,12),(2908,10,10),(5673,10,11),(5702,10,12),(0x68082,10,35),(0x283b55,10,48),(2893,11,11),(5719,11,12),(0x5ffac,11,36),(2887,12,12),(0x2af815,12,57),(0x4085c,13,51),(0x3181e,13,60),(0x1ab63,14,51),(0x8c8f7,15,36),(69156,15,51),(0x2d474,15,60),(0x47d28,16,55),(0x18c59,17,51),(89849,21,56),(10273,22,45),(0x23a48,22,46),(0x34c85,23,60),(41387,24,29),(68445,24,55),(38682,24,59),(0x44b9c,24,60),(41718,25,55),(49063,27,60),(0x1d63c,29,35),(0x395b9,29,43),(0x38421,29,45),(0x211de,29,52),(0x8a2c5,29,60),(0x1b3a4,32,36),(0x3a64c,32,45),(0x217a4,32,51),(58570,32,52),(37008,32,59),(0x38bfe,33,36),(13598,33,45),(89977,33,48),(0x492dc,33,51),(0x26d73f,34,46),(0x700cd,35,56),(0x14c533,36,37),(45905,36,38),(32276,36,40),(0x877d4,36,43),(0x1a759d,36,49),(0x15a3d0,36,56),(0x6be98,36,58),(0x22c427,36,59),(11764,38,51),(12214,38,60),(40868,40,51),(15754,40,60),(41465,43,47),(0x116d3f,43,58),(0xda120,45,45),(0x1f926,46,47),(0xad05a,46,50),(0xb3a2e,46,51),(0x1c2275,46,55),(0x34655,46,59),(0x7df39,48,48),(80357,48,49),(0x57268,48,53),(0x2e21a,48,56),(0x29460,50,56),(0xf28a1,51,58),(0xfaa16,51,59),(0x90c4e,52,52),(0x3d165,52,59),(0x7cde2,53,58),(0x3d5fe,54,60),(0x8c589,55,56),(0x934ea,55,57),(0x492c6,55,58),(0xddc74,56,57),(0x132e6f,56,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(74408,![3,-4,-1,0,3,-2,-2,2,-2,-2,2,1,-1]),(706,![4,1,-8,23,-17,-20,-34,17,7,7,-40,29,12])]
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
theorem conclusion : AffineWireTree.Solves t6099 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6099

namespace W113Vega13.C00.N6101
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6101.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,80393,0x210010000111,[.raw 2 0x3df7fd5 10 0x13002013a0136013506]⟩,⟨2,60182,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,36453,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013a0137012c06]⟩,⟨2,0x1e0c5,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020138020204]⟩,⟨2,92577,0x100101211001,[.raw 2 0x37ddd7d 16 0x13b02240223020308013a0137013406]⟩,⟨2,0x1f80a,0x1012010000111,[.raw 2 0x1df7fd5 8 0x137020136020304]⟩,⟨2,41835,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13a0137012c06012b02]⟩,⟨2,20067,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13702013a02]⟩,⟨2,0x1ab47,0x101001010021,[.raw 2 0x377ddfd 12 0x13302013a01350134022408]⟩,⟨2,0x19443,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012b020604]⟩,⟨2,5741,0x1011010200110,[.raw 2 0x1d77fd7 16 0x13a0137013406013b02240223020308]⟩,⟨2,41148,0x101001020011,[.raw 2 0x377dff5 25 0x133020a3d053a0a38143705340f2d1e240a20081802161915]⟩,⟨2,65975,0x100101010021,[.raw 2 0x37dddfd 12 0x133022404013a0135013406]⟩,⟨2,451,0x100101011021,[.raw 2 0x37ddd7d 14 0x1330224020306013a0137013406]⟩,⟨2,12018,0x110120001110,[.raw 2 0x35dff57 12 0x1380137012b06012d020604]⟩,⟨2,64545,0x110121001110,[.raw 2 0x35ddf57 8 0x138020204012d02]⟩,⟨2,13629,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6101.length) := [(10580,0,0),(21619,0,1),(21589,0,2),(21626,0,3),(21474,0,4),(21652,0,5),(21335,0,6),(20722,0,7),(21142,0,8),(21594,0,9),(20368,0,10),(21424,0,11),(22948,0,12),(0x15e080,0,61),(10324,1,1),(21220,1,2),(21563,1,3),(20703,1,4),(20353,1,5),(22122,1,6),(21827,1,7),(22127,1,8),(21737,1,9),(22835,1,10),(21481,1,11),(19843,1,12),(10920,2,2),(20905,2,3),(21335,2,4),(20764,2,5),(21634,2,6),(21759,2,7),(21190,2,8),(20073,2,9),(22805,2,10),(21889,2,11),(19953,2,12),(10681,3,3),(22402,3,4),(22387,3,5),(20375,3,6),(21152,3,7),(20533,3,8),(21250,3,9),(20388,3,10),(20716,3,11),(0x50b672,3,12),(0x64bde,3,29),(0x215e72,3,45),(0x110dc7,3,47),(0x1f1d29,3,56),(0xa56c2,3,58),(0x1c94b,3,59),(0x764bf,3,61),(10552,4,4),(20691,4,5),(21771,4,6),(20818,4,7),(21617,4,8),(22510,4,9),(20626,4,10),(21720,4,11),(23202,4,12),(10263,5,5),(22460,5,6),(21106,5,7),(22488,5,8),(23404,5,9),(21803,5,10),(20939,5,11),(21744,5,12),(11059,6,6),(20651,6,7),(21120,6,8),(20437,6,9),(22741,6,10),(20385,6,11),(20681,6,12),(0x2adc6c,6,56),(0x123d18,6,60),(0xc82ad,6,61),(10990,7,7),(21350,7,8),(20972,7,9),(20182,7,10),(22298,7,11),(21110,7,12),(10580,8,8),(21064,8,9),(21415,8,10),(20489,8,11),(20711,8,12),(11199,9,9),(20424,9,10),(19286,9,11),(22043,9,12),(10790,10,10),(21648,10,11),(21816,10,12),(11235,11,11),(20174,11,12),(11234,12,12),(66842,12,33),(0xc427b,12,36),(0x206f61,12,46),(0x29fae,22,56),(24071,24,47),(39137,24,48),(0x30d95,24,51),(28637,24,58),(0x2a0a0,29,46),(92899,29,48),(0x3bb4e,29,51),(27773,29,57),(0xb655d,31,55),(0x63439,31,56),(26393,32,35),(0x6ee21,32,48),(0x19bb5,32,58),(0x4cdb7,33,58),(62895,33,60),(0x2ed943,35,46),(0x9469d,35,60),(0xd1c86,36,37),(75714,36,38),(13778,36,39),(62466,36,40),(0xb8563,36,47),(0xfa86e,36,48),(0xf1ec1,36,56),(0x1e8522,36,59),(0x1b6a42,36,60),(0x329bc,36,61),(39692,40,51),(0x2ea52,43,61),(0x2b77e,45,45),(0x1b5d1,45,46),(0xaf754,45,53),(0x2f54e,45,59),(0x8fdb5,46,50),(0x124e42,46,55),(0x13a39b,46,59),(0x99fec,46,60),(0x24ce9,46,61),(0x4df53,48,55),(0xde45b,48,61),(0x39c57,50,56),(0xbe047,51,56),(0x61af6,51,59),(0x7f0c5,51,60),(0x4bfa9,51,61),(0x68495,52,55),(0x2a76b,53,56),(0x3611a,53,60),(0x685cf,55,55),(0x6a38e,55,57),(0xbd24e,56,57),(0x4a33b,57,61),(0x8546b,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1080,![29,-27,-26,2,27,0,-15,19,-7,-8,40,-19,-40]),(580,![5,-14,-1,13,7,-21,-40,27,-16,-15,-31,33,6]),(59,![20,-13,19,9,24,-12,20,-28,-23,-33,28,15,40]),(92,![15,-16,-28,22,21,17,-12,-11,-3,38,-21,-29,40]),(542,![6,-28,-2,25,-23,-40,22,5,23,30,13,16,0])]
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
theorem conclusion : AffineWireTree.Solves t6101 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6101

namespace W113Vega13.C00.N6103
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6103.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x65321880a802ca0dd72,0x120101011001,[.raw 2 0x37ddd7d 8 0x13e020134020c04]⟩,⟨2,0x33c8267625276aaa234c,0x110101011002,[.raw 2 0x35ddd7f 6 0x13e02013902]⟩,⟨2,0xcd40aaed2d69dff5456,0x1021010100110,[.raw 2 0x1f777d7 8 0x134020c04013e02]⟩,⟨2,0x2e12536296cfd18fe4e,0x1001010120110,[.raw 2 0x1f777d7 14 0x13c013a01350134012e0a013e02]⟩,⟨2,0x6918dacd1dfeafb719a,0x1010100112,[.raw 2 0x3f777d7 16 0x13d01350133022402230a013e020c04]⟩,⟨2,0x38f08a9fb9e8489915c,0x21010100110,[.raw 2 0x3f777d7 8 0x13402013e020c04]⟩,⟨2,0x16dce9fd51e446eb4518,0x1011010200110,[.raw 2 0x1d77fd7 23 0x134020c04023e013d013a013901330224022302030211]⟩,⟨2,0x1512169299067495ac1e,0x100101211001,[.raw 2 0x37ddd7d 23 0x23e013d013a0139013302240223020302110134020c04]⟩,⟨2,0x3ce4e452700d56dbe2c4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc38760a770a45ccbd54,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x133669b9d92d858b23ca,0x100100110200,[.raw 2 0x37df5ff 8 0x13c020135020604]⟩,⟨2,0x1447faa0543061a73b5c,0x1001210100110,[.raw 2 0x1f777d7 10 0x13d020c020106013e02]⟩,⟨2,0x45ae141e19ed32c8d32,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x135f95d79ba511c042c0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x50c701d9a6edcc67dbc,0x1011011200011,[.raw 2 0x1d75ff5 12 0x13801370132022308012b02]⟩,⟨2,0x16da13ccd238a3b757ce,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020138020204]⟩,⟨2,0x2789204b0b001abf3fee,0x110020000111,[.raw 2 0x35fffd5 16 0x13002013e013d023a01350134012e0c]⟩,⟨2,0x6c2dc79cc44d5908832,0x201001010011,[.raw 2 0x3f7ddf5 14 0x13302013d023a01350130020a0a]⟩,⟨2,0x305bc1e19b5b2ee91f8c,0x210010000111,[.raw 2 0x3df7fd5 10 0x13002013a0136013506]⟩,⟨2,0xdd278a53e0b23f55c74,0x102001010011,[.raw 2 0x37fddf5 12 0x13302013d013a0135020a08]⟩,⟨2,0x4cff4ca9650935b1f88,0x101001010012,[.raw 2 0x377ddf7 16 0x13302013e013d013502240223020c0c]⟩,⟨2,0x143d217fc734ca922584,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201340224020306]⟩,⟨2,0xa83b4b1939d3ca16d0c,0x100201010011,[.raw 2 0x37fddf5 14 0x133022404013d013a0135020a08]⟩,⟨2,0x1303f7e872ad89b182a,0x102101110000,[.raw 2 0x37dd5ff 6 0x13602013502]⟩,⟨2,0x1519a3948c6751ce9afa,0x100101010012,[.raw 2 0x37dddf7 16 0x133022404013e013d01350223020c0a]⟩,⟨2,0x18b0ccbe4c3b873546e,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x13202013c0138013506]⟩,⟨2,0x1e689409dd6d7a3963c,0x112001010011,[.raw 2 0x35fddf5 10 0x13102013d013a013506]⟩,⟨2,0x64fc5a73587bdb79c64,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6103.length) := [(0x7a25713273947228422,3,38),(0x913b013ebfb81b05f6,3,40),(0x1091dff5a97953262d32,3,41),(0x3d7cbb7be7d39a1923c2,13,51),(0x54c4bcfb92f923b5a4e2,13,53),(0x38b35b3b672357cf12f0,14,48),(0x1f3eb5e2aeae6757abd8,14,51),(0x56dde1163536856ca2ce,16,53),(0x380e9a06a45c8b5ecbda,17,47),(0x368c4b0e86dc642125da,17,51),(0x3251fdaa8204b4e5eae0,18,51),(0x7b2acd364713a0e50c,20,39),(0x82119b0de65097c3ae0,20,61),(0x2097fa8d02b24094e2b0,21,32),(0x317110e20c5fa6f972c8,21,35),(0x9a0c4637da8897f4258,21,52),(0x1d3e0d493710ed865428,22,24),(0x1d528669ae0af6700ce4,22,32),(0x33419b2911b9d4a74eae,23,46),(0x5b980d2a2ba15b64bf42,23,52),(0x2b0621c450c6590f5d98,23,56),(0xadd534c4c04e71108ae,24,45),(0xac13a096339e24f4cd6e,25,55),(0x2f6770b3f3db9a90c93a,25,61),(0x13ad4a1cf13ae00affe4,26,45),(0x1c987a77bc3ffc20a0fe,26,46),(0xbbad3776b36cb44b82,26,47),(0x15a0a5dcd83aa736d182,26,48),(0x2fa7b937f9ad9b117d3e,26,58),(0x1af2da5a835b888a454,29,51),(0x2a84dc69872178012d70,29,56),(0xe68dce2c2fad3cf741c0,32,35),(0x4a26bd7f1db4a89019c,32,42),(0x37ba9996bdd8c6a89fc4,32,58),(0xe92c6e546ee040946d2c,32,61),(0x24cbdbaed17f188e043e,33,48),(0x2fc47a43aa0549e65eba,33,51),(0x6f129053ae4ce8e7ffe2,33,56),(0xa58455189b459794f97a,33,58),(0x34ccd9436f2de8af8c7c,36,38),(0x26dbc308bd0b7d8fe056,36,42),(0x2b95a8a5d6481c25e43,38,51),(0x87c623c03452fdcc56,39,39),(0x5b4a7d176267bfd0c00,39,52),(0xb1c29f73fa54121c27,39,53),(0x1f3829b7dc14d82552c3,39,55),(0x495c8dc9085b930c55f,40,46),(0x463a79954ea730b7f06,40,62),(0x9afed264f47f0a864d2,41,46),(0x11c9540b1bf7bf2d0082,42,46),(0x7a1e6fe730e695b6f7d,42,51),(0xe399c8641875e5af0e9c,43,58),(0xb51453b61008bc0a3937,45,45),(0x2059b16d5d535b4281d3,45,46),(0x1f9042b51c876a15a599,46,59),(0x1ad298935679a82657e1a,48,48),(0x84569d8d47aa61ed4eec,49,61),(0x5ac3bfbc3a415b2c7ec,50,56),(0x2ee3204b5aaa86b03aa2,52,61),(0x540ec675c833c587d1aa,53,56),(0xf6e73c3ece46f71b6b4,56,59),(0x43b0289aac3b4be0a035,56,61),(0xe0d23aa63d6e2f95e380,58,60),(0x1a49d1482c8f695cf67df,62,62)]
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
theorem conclusion : AffineWireTree.Solves t6103 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6103

namespace W113Vega13.C00.N6104
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6104.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x15f8a6a3bb5741f64ee,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13e02013b02240223020a02030a]⟩,⟨2,0x254ffca6c6babb9c3542,0x1001010100120,[.raw 2 0x1f777df 10 0x13e0201310224020306]⟩,⟨2,0xab2c60695d065c59946,0x1001010101120,[.raw 2 0x1f7775f 10 0x13e0203040131022404]⟩,⟨2,0x106643b863bda4acbe3e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x77fb8b35b104f224e1e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x271f47a48f8b2f1dd9a,0x11010200110,[.raw 2 0x3d77fd7 8 0x13402013a020004]⟩,⟨2,0x4dce7d90ab59f0554ea,0x1011010200110,[.raw 2 0x1d77fd7 14 0x134020c04013b02240223020308]⟩,⟨2,0x4c178b5be847aad2d5a,0x110101010021,[.raw 2 0x35dddfd 10 0x131022404013e020304]⟩,⟨2,0x6b90e634d3b0d538880,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x77778618d11c65fd6ac,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,0xee708f85d9250a81da8,0x1001020110001,[.raw 2 0x1f7f5fd 19 0x12d02053e0a3802210220021f0218020e0f0f]⟩,⟨2,0x1248fc46a87cc393089c,0x210010000111,[.raw 2 0x3df7fd5 10 0x13002013a0136013506]⟩,⟨2,0xcc591800ba823e340a8,0x110020000111,[.raw 2 0x35fffd5 14 0x13002013d013a012e020a02030a]⟩,⟨2,0x11b279d9e638c43198ea,0x1012010000111,[.raw 2 0x1df7fd5 8 0x137020136020304]⟩,⟨2,0x9d3486566b087cd3b0,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012b020604]⟩,⟨2,0x4d01d5420b5e9e29d88,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0xe365fcf045859c0ec9c,0x110121001110,[.raw 2 0x35ddf57 19 0x53e0a3802210220021f0218020e0f0f012d02]⟩,⟨2,0x10f9b22ecbf7eda41b8,0x12010101110,[.raw 2 0x3df7757 10 0x134020304013b020c04]⟩,⟨2,0xb456f51a78b6c9ee2a,0x100101210001,[.raw 2 0x37dddfd 14 0x13b0224022306013a0135013406]⟩,⟨2,0x9946df0d0086e53bc34,0x100101211001,[.raw 2 0x37ddd7d 14 0x13b022402230203080134020c04]⟩,⟨2,0xeb3dd4eff87c21a738,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013702]⟩,⟨2,0x21dc7c914f86e6f1162,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0xf21fe3b2f286c2ee7ac,0x110201010011,[.raw 2 0x35fddf5 12 0x131022404013d013a013506]⟩,⟨2,0x7a5fc2268c96fb34e90,0x112001010011,[.raw 2 0x35fddf5 10 0x13102013d013a013506]⟩,⟨2,0x31d2f6f09c7eb24b8b6,0x11210000111,[.raw 2 0x3d77fd5 23 0xf3d05370f350534052d14240221021f061d1913013a02]⟩,⟨2,0x6e827b4a455bf2432d4,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201340224020306]⟩,⟨2,0x29481039b1e8cd80bec,0x1200101111000,[.raw 2 0x1fdd57f 31 0x13a02193d193c193b32354b33019630012802270226141d0a181e1601af19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6104.length) := [(0x9ba02d0702c75fcd746,3,40),(0x718eb02a0465625022f0,12,31),(0x21f34fbc811f2e6e3d50,13,53),(0x1c22474f22ded0cae1c,13,59),(0xc95e5805a5340b17e2a,14,48),(0x8d336f364fcd47850aa,15,48),(0x295fae1d15ad90667518,16,53),(0x1104836b70116619de26,17,56),(0x3c605c95f240baf1ac4e,17,58),(0x55b8226deb14240c3ed0,21,36),(0x1d8e26ad6b9f71ba6bf6,21,52),(0x106358000e6c61696048,21,62),(0xc450e82074e59247620,22,24),(0xba71fb016bf371c7200,22,32),(0xc85fd84c87ca439eea2,22,46),(0x19c257d868929e775934,22,62),(0x1896859e8d4a2f4fd9c,23,56),(0x1342bcbe9d184217908,24,36),(0x17a2fa71811779d54c64,24,45),(0x708740bf11c10e76b8c,24,58),(0x2875d2fe9b193b0819c,25,25),(0x887fdaf630d256787e8,25,36),(0x6f0b1a85e053cb27f32,25,55),(0x616d1d22dbbe47e2474,26,36),(0xf560c909daca66c60e,26,48),(0xa87b927497f6dd4585c,26,58),(0x54e75fec809f0ff85b62,27,56),(0x1ee2faa425ab43ae455c,28,56),(0x708382f491ee64690a,29,40),(0x1946464b804dd85634e2,29,46),(0x4165964a8c9bf80ed83e,29,59),(0x17899c7c1cae16bea9ca,31,46),(0x393261c208bc8e8a632,31,58),(0x7d113875d583bc3c6,32,40),(0x23700dab802066dda4e,32,42),(0x2c2e67aa685718f75c8,32,44),(0x411a144055a812929ea,32,45),(0x1c95c6671e29510488a,32,52),(0x271ae5c324b7d9867388,32,61),(0x1586e0ce08623f50ed40,33,36),(0x2c5c53481ec8239645b4,33,46),(0x8514adabe76a3c3ccd7e,33,48),(0x5da0abb869b9382ad808,33,55),(0x11406660a838f67f022,33,56),(0x810f15f92bbee9d866ca,33,58),(0xbf9d21666651e5cc592,35,38),(0x1c6cda60c129ed0b6c14,36,38),(0x40b6a655cbb2af04724,36,42),(0x52f3ea0a307543a80c4,39,55),(0x2ff12fd4adc75441723,39,62),(0x3b0999c329a3afe2518,40,46),(0x21727adc98084718ab,40,49),(0x50654bb7739a2fd37b6,40,51),(0x6d29d188ac2b3ddbf73,40,53),(0x1eb2ba4125c4f5d7229,41,46),(0x5f3652f5aef7849dba3,41,55),(0x181904890bb60cc9824,42,46),(0xb9eb1c94a70b294cd849,45,45),(0x6480eafa48cddb97b70d,47,47),(0x79c78af4a0a7d25cb47c,48,48),(0x16baaa0a006ccdf4dc5,52,61),(0x1ce52fbdf6b0c9b1a1e2,53,56),(0x3b836a6f950478240d6a,56,59),(0x9b8073d2a913afbf5b84,58,60),(0x74d00c15365f17d650ca,62,62)]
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
theorem conclusion : AffineWireTree.Solves t6104 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6104

namespace W113Vega13.C00.N6105
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6105.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x168d511885a75363ca15ca,0x210010000111,[.raw 2 0x3df7fd5 32 0x1300203a93901af2f0328112702de221e1a461946181e13018c12641106d217]⟩,⟨2,0x5a09db9cee9e23d708a20,0x110020000111,[.raw 2 0x35fffd5 25 0x1300201e13902290b2702261421141a5a195a186e1703f413]⟩,⟨2,0x2c287da620c1adb94fdf0,0x110101021000,[.raw 2 0x35ddf7f 19 0x13902053705300220021a0219021802130a0f]⟩,⟨2,0x1a0ad60863aa607e62f3fa,0x120101011000,[.raw 2 0x37ddd7f 21 0x139023c37012a012946220a200a1a0a160e157811]⟩,⟨2,0x8ceb7f2760e75e5afa92c,0x110101020001,[.raw 2 0x35ddffd 18 0x13901320130060134012e012b020c02030a]⟩,⟨2,0x295f0a76f6c50aff0900a4,0x120101010001,[.raw 2 0x37dddfd 14 0x13901320130060134020c020306]⟩,⟨2,0x1512b3937e9cdbe2b3561c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc5042d041f507c1205782,0x100100121100,[.raw 2 0x37df75f 24 0x12b02693969370128142134190a180a150a14140d019b13]⟩,⟨2,0x3038a5b6e745190ac44e5a,0x1001020110001,[.raw 2 0x1f7f5fd 31 0x12d02193905350a340f301e2e0f2b02271424022104200e1f021a02183c1b]⟩,⟨2,0x7578bb91359851e5d69e4,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x1320201380137012b06]⟩,⟨2,0xfe2f929bf1f846fbb3004,0x1012010000111,[.raw 2 0x1df7fd5 8 0x137020136020304]⟩,⟨2,0x6a5123101296534317d94,0x1012010001111,[.raw 2 0x1df7f55 6 0x13502013602]⟩,⟨2,0x51aef5fb839598b2cd69e,0x102101110000,[.raw 2 0x37dd5ff 6 0x13602013502]⟩,⟨2,0x43270c41c3cc2d69e9686,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012b020604]⟩,⟨2,0x77d1658dbec3233ee0f68,0x110101020010,[.raw 2 0x35ddff7 18 0x1390134012f0224080135012d012b020608]⟩,⟨2,0x95e936ac101327db149a0,0x110101020110,[.raw 2 0x35ddfd7 16 0x1390134012f022402020a012d020304]⟩,⟨2,0xcb1f1df4319f5f49de92e,0x1001010121110,[.raw 2 0x1f77757 18 0x134012e012b020c02030a01390132013006]⟩,⟨2,0x2f6cfba45b847d820861c,0x110120001110,[.raw 2 0x35dff57 12 0x1380137012b06012d020604]⟩,⟨2,0x1b0d3a63872f3488a0eef0,0x120010000111,[.raw 2 0x37f7fd5 21 0x13002143905340a3202190416021402110a0c0f11]⟩,⟨2,0x4947a2178053a1b3f7238,0x110210001110,[.raw 2 0x35f7f57 10 0x1380137012b06013202]⟩,⟨2,0x33b21c8f5ac6cd9710d7a,0x101001010021,[.raw 2 0x377ddfd 12 0x1330201340224020c020308]⟩,⟨2,0xf57ced908a2a08447ee4,0x1110100021100,[.raw 2 0x15dff5f 33 0x1390137012b020c0805390f340f330530052b0a240220021f0819061702161917]⟩,⟨2,0xd19cbef8a60791b183eca,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201340224020306]⟩,⟨2,0x5b9c871eefad7195297d8,0x110010201110,[.raw 2 0x35f7f57 19 0x238013501340130022b0423020c030f013202]⟩,⟨2,0x276ca32cc667d2b5f8524,0x1010121110,[.raw 2 0x3f77757 18 0x134012e012b020308013901320130020c08]⟩,⟨2,0x8021eb3a13909176b8d9e,0x1100100121100,[.raw 2 0x17df75f 23 0x12b020c040f390a370a34053305300221041904170f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6105.length) := [(0x118fe3cabcf3b115be16c8,14,14),(0x1f482f024a0f52ca008fc,14,33),(0x192365cb0635b7591f46e,14,47),(0x3be39209f04bb54193812a,14,53),(0x4ed946598ccfa56bf0a48,16,17),(0x10a7548bf829dcca3ec608,16,22),(0x1d5232cb64379a51f5c4c8,16,33),(0x18d8aca2e67ffc47eec2a4,16,43),(0x33a79a79759d7555177ce,16,53),(0x9b798ecaa5df69a1f1fa0,17,17),(0x5dbfd0e7f558270a7f2d8,17,19),(0xe55beb770ff411f50b432,17,43),(0x16336befa111447e16ed64,18,24),(0x2a3d26737a7ec17a21114c,18,47),(0x2aab098586cc9eb71c2164,19,47),(0x90ca9236843303059bcb0,20,31),(0x1872fae3a1199e07d9386,20,42),(0x4ddf7cdddbb47ae0179d0,21,39),(0xf14bfa73a6c389c6390a6,21,56),(0x105ba87fd2fe2cb7313de8,22,23),(0x1c3db13e922d2e03cc1e,22,39),(0x3453e4534432a8a4dedf4,22,40),(0x3c9389b4807e188e409ae,22,42),(0x28b8ae0d0cd66f6daac38,23,23),(0x1f87b20744702d84cb8c4,23,24),(0x10269bdd409fd016f38948,23,25),(0x1027a8eccc5e203f354362,23,52),(0x16336befa111447e16ed64,24,25),(0x1262414f774dc603d08fc,24,26),(0x1dd4cb322049117381a32,24,39),(0xd033300e220cae3921db0,25,27),(0x119ef0eba83ed75bbcd2c,25,42),(0x6d093546bc4454aaa705a2,28,57),(0x40cc75e72f55e701bdb0,29,32),(0x2495d86d6ddc597190268,31,39),(0x171cfa02e1ef6f16cdc7c4,31,55),(0x3cd77ed06992c01fb17256,31,56),(0x16aacaebccb73c23b003a,32,57),(0x5160b00083e63da765af52,33,47),(0xd0e89f22c8c4ad3a3cde8,33,48),(0x1974efc62c4daee420714,33,57),(0x2cd81b706efcff11d3588,35,42),(0x21ed3e63f7fd322fda1134,36,38),(0xb5f740e40a91002329932,36,39),(0xa15ae7c6743bad3045d16,36,41),(0x9beeef11dc2631fc61cbc,36,42),(0x6bbc8580f00577df6ec8c,38,43),(0x80a6158397a42310f5d69,38,50),(0x70af69ff7d8161c97ae0f,38,51),(0x96f400554ba8a47532c0,39,39),(0x101fb8917fe7c4a046a479,39,43),(0x20488ae94266fca5c0daa,39,51),(0x77db2511d79f33344eada,39,52),(0xef02c1e341d155173a653,39,55),(0x2e9c26ebdd3cabf164f11,40,45),(0x3e00d1bef16339ca72074,40,46),(0xaa7f752a555dbf7acaab,40,50),(0xf98afab04265fa1f629c,40,51),(0x9e1a6e6684527be3ff569,40,53),(0xa6c66c3b9ad3c57bb4428,40,57),(0x6d3807151b9ec3512a027,41,50),(0xda488959bfd352277123d,41,51),(0x1ca9840464b89cc59574a,41,57),(0x72c002c5428ec6f5f6963,42,52),(0x11c62a629028ac81d8d9a2,42,57)]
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
theorem conclusion : AffineWireTree.Solves t6105 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6105

namespace W113Vega13.C00.N6107
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6107.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3de6423b443f5cadc9c5be,0x101001010021,[.raw 2 0x377ddfd 12 0x1330201340224020c020308]⟩,⟨2,0x1e0c0b32a6de73782677e8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8f28b5faa61ff7d2a8680,0x1001010111002,[.raw 2 0x1f7757f 14 0x12d020304013901370136022408]⟩,⟨2,0x1488529d596cd674112e50,0x1001010210001,[.raw 2 0x1f77dfd 30 0x12d026e391936192b0327642432221820041e0a1d141918140413019119]⟩,⟨2,0x1e5ebfeca11288aa34d36,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0xa327f3c822c7fef0e8344,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x3adb4f4506604c212764a,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201340224020306]⟩,⟨2,0x7430a1f9c4c8b1d32bfc2,0x110101000112,[.raw 2 0x35ddfd7 14 0x13901370136022408012d020304]⟩,⟨2,0x137d076940ed40b61ed086,0x110101001112,[.raw 2 0x35ddf57 19 0xa390a24011d011b0118011401120a0f012d02]⟩,⟨2,0x7db46c04376b9266e79bc,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xf2192cde87297c3c31ff8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x4c1d5c801e5b05b87a6f2,0x1011010200110,[.raw 2 0x1d77fd7 16 0x134020c0401390136012d022402030a]⟩,⟨2,0x11a949f5ada886448bc2aa,0x1011010201110,[.raw 2 0x1d77f57 16 0x134020c02030601390136012d022408]⟩,⟨2,0x25bade1447264d68a4380,0x10110101120,[.raw 2 0x3dd775f 10 0x1340224020306012f02]⟩,⟨2,0x14fb8a922725d3bbb2f9e0,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0xa30093eb09b0970ffc7f0,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,0xc4c29faa787d5f6bb95a4,0x100101011021,[.raw 2 0x37ddd7d 12 0x13302240203060134020c04]⟩,⟨2,0x19486b47fd6b9f2a632d0,0x1100101011021,[.raw 2 0x17ddd7d 10 0x12f0224020306013402]⟩,⟨2,0x1e576e5d2869e5f5ff844,0x100101010021,[.raw 2 0x37dddfd 12 0x1330224040134020c020306]⟩,⟨2,0x9bb81eb8a2117b9cfe5a,0x110001001211,[.raw 2 0x35fdf75 39 0x1390201e13832377d3601e13401963001962f01962e052a03290c2606a024141d028e1806871b]⟩,⟨2,0xe174b277a1bd823095186,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020136020c020306]⟩,⟨2,0x366d2ebc7699755bb6142,0x100101211001,[.raw 2 0x37ddd7d 16 0x1390136012d022402030a0134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6107.length) := [(0x257f775936fe8cb09e9354,3,40),(0xf4be9a625adf980ce970c,6,39),(0x5784f94b07d8ce469b33c,10,40),(0xd41290725224c7c313880,12,15),(0xe8d5db39833d4a9f4768d6,12,43),(0x16024076ab9a99b5c21e88,13,36),(0x2a032b49c5981c241f69d2,13,55),(0xd2470ee1990ca2adaaef6,13,57),(0x2d934654130a45143dc2c4,14,36),(0x51dcf975d25e5aabaad82,14,46),(0x7c62eecaa532732946804,15,48),(0x89dd1bea6187241250dc1e,15,57),(0x80b0939a95b46883ee77f4,16,36),(0x2679f115fdc8010d1f0f06,16,56),(0x182e6996132d3f46aedace,16,57),(0xc3df09d43720f3173d3e78,17,36),(0x3a027feb8fb04da39e0088,18,46),(0xbbd040ef34a5ca906c6a,20,38),(0x4e455a86750a0baf8a13e,20,39),(0x10456d2311a3440e57dc0c,21,51),(0x318ec86faec8e6f15e6bc0,21,52),(0x13c86351cca23223e6e60,22,24),(0x17b54f5e22772a5b900580,22,46),(0x158dac208d0065b9721f48,23,29),(0x788b3fa4eed6329a01bba,23,52),(0xa0ea63caacdb6994f9a5c,24,29),(0x133725ff4ff8f7aba64cc,24,39),(0xd969330585860ff7e4578,24,47),(0x37f167a195b145f04e7352,24,57),(0x4c7ad0df87bc03d503316e,25,45),(0x7ef324ab767da435dac04,25,56),(0x8801a5c43c8a57d7bde5cc,27,36),(0xe8688edd4115fab2fcaf0,29,29),(0x7a0c0a85d42fff1d965a0,29,31),(0x15bd992535e40f745cb4c4,29,32),(0x13a4736dc4cb49b96708a,29,38),(0x73f8eb9e0e028a2d7248a4,29,46),(0x7e9e777c47a546cb5a4e6,29,55),(0x2bf721b635edb7e5530cda,30,57),(0x1adb33353f8deb846a005e,31,55),(0x380234926e061ef07ed4dc,32,34),(0xec4b69ec38c19ea8d348,32,39),(0x3b456aa42a20abc74f108,32,40),(0x1228611be5342f59536e6c,32,43),(0xaa850f880bc091ba11ad16,32,51),(0x4088c0ba3bee38cd358ecc,32,54),(0x28b20121b548e2406d9c82,33,48),(0x53cbfb198e957d48c29b60,33,57),(0xaadae93092c5709b9a2b4,36,38),(0xbaa3d6f409551b0129488,36,39),(0x15792ffe05b57898e0ffd2,36,40),(0x76e0d660cece032c556d0,36,42),(0x12319d06098713544d0a,39,39),(0x3782d0c17aefc015d4f85,39,46),(0x499dd4e6e12239f131de0,39,52),(0x699c866c54a4ddb99b2ce,39,55),(0x7c5a7f4398aca06bbfbdb,39,57),(0xb48f6a07e4292d2cbd3,40,40),(0x811541322a60f27b0fbe7,40,45),(0x6939ec88795d79d3f54f6,40,46),(0x1b56eeb184b9efa5a89fc7,43,56),(0xbe0d3ead0c94a0c8acbf18,44,46),(0xd060a5944453de677e9a61,44,55),(0x1e849a28c7660806caab0b,46,48),(0x16ad526732d2d78f692393,46,53),(0x1e1ecb438e8c2506cac3df,46,55),(0x10742faf7a411f20e01c5b8,47,47),(0xb1524d91d96260857a701,48,48),(0x19f3e36fb8134b88fc2c86,48,55),(0x136a6119e895ed33bc2ec8,50,51)]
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
theorem conclusion : AffineWireTree.Solves t6107 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6107

namespace W113Vega13.C00.N6110
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6110.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2cc56,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020136020c020306]⟩,⟨2,0x1a23c,0x110020000111,[.raw 2 0x35fffd5 21 0x130021e3a143901270a240821021d02180a173711]⟩,⟨2,71731,0x1012010000111,[.raw 2 0x1df7fd5 8 0x137020136020304]⟩,⟨2,0x1a404,0x1001010121100,[.raw 2 0x1f7775f 12 0x13a0137012b060131022404]⟩,⟨2,21894,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,45104,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,32712,0x1011011000211,[.raw 2 0x1d75ff5 8 0x137020604012b02]⟩,⟨2,31769,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,42923,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020304013002]⟩,⟨2,0x20b91,0x101001010021,[.raw 2 0x377ddfd 23 0x13302193b322404210219021702150e140410020f4113]⟩,⟨2,76074,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1390203040130020604]⟩,⟨2,47394,0x1010010201110,[.raw 2 0x1df7f57 25 0x13b020538143605330a320a300a22041f021c021702121e15]⟩,⟨2,98390,0x1010010101120,[.raw 2 0x1df775f 19 0x13b020a330a24011d011b0118011401120a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6110.length) := [(27214,0,0),(56155,0,1),(55926,0,2),(55643,0,3),(54361,0,4),(55140,0,5),(55602,0,6),(55583,0,7),(56107,0,8),(55714,0,9),(55833,0,10),(55432,0,11),(55428,0,12),(27740,1,1),(55341,1,2),(55282,1,3),(55578,1,4),(54881,1,5),(54931,1,6),(54758,1,7),(55468,1,8),(55031,1,9),(55916,1,10),(55741,1,11),(55661,1,12),(27590,2,2),(55283,2,3),(55603,2,4),(55234,2,5),(55142,2,6),(55055,2,7),(55346,2,8),(55205,2,9),(55545,2,10),(55464,2,11),(55434,2,12),(27650,3,3),(55653,3,4),(55267,3,5),(55316,3,6),(55333,3,7),(55298,3,8),(55320,3,9),(0x47cbb1,3,10),(55308,3,11),(0x745746,3,12),(0x5f1c7,3,29),(0x27169,3,32),(0x6eadd2,3,36),(50357,3,40),(0x344dcf,3,45),(0x1d805,3,56),(26960,4,4),(56253,4,5),(56017,4,6),(55924,4,7),(55556,4,8),(55771,4,9),(54816,4,10),(55591,4,11),(55555,4,12),(27770,5,5),(55440,5,6),(55703,5,7),(54811,5,8),(55424,5,9),(55045,5,10),(55066,5,11),(55130,5,12),(27624,6,6),(55283,6,7),(54937,6,8),(55206,6,9),(55485,6,10),(55422,6,11),(55458,6,12),(24735,6,39),(80154,6,57),(27665,7,7),(54786,7,8),(55147,7,9),(55194,7,10),(55521,7,11),(55535,7,12),(27757,8,8),(54964,8,9),(56009,8,10),(55758,8,11),(55688,8,12),(27552,9,9),(55452,9,10),(55635,9,11),(55591,9,12),(27571,10,10),(55381,10,11),(55267,10,12),(27394,11,11),(54812,11,12),(27437,12,12),(0xe2245,12,36),(0x23ae55,12,51),(0x192977,12,56),(0x1c46d,16,59),(1648,17,59),(0x4523e,18,51),(0x26135,19,59),(0x89fe6,20,36),(7871,21,58),(0x63686,22,58),(1880,23,58),(78371,24,52),(9047,25,36),(33635,25,55),(46486,29,29),(53201,29,50),(0x371c7,29,51),(0x21d18,29,52),(0x4468b,31,58),(0x7fb8f,31,59),(33465,32,43),(68532,32,51),(79332,33,59),(74030,36,39),(66274,36,40),(0x1d4ce6,36,44),(0xb02c6,36,45),(0xfc657,36,47),(0x15dead,36,50),(0x10aa1d,36,53),(0x3017d8,36,57),(7552,38,52),(575,39,39),(527,39,52),(16271,39,55),(33548,39,56),(18194,39,59),(23821,40,45),(33027,40,51),(795,40,56),(26266,42,59),(88966,43,51),(0x19b0ec,43,59),(0x1d7770,44,55),(96790,45,53),(0xa07e0,47,51),(0x63ccf,47,56),(0xa05ad,47,59),(0xd2ae5,48,48),(0x1d27f,48,56),(38275,50,55),(71989,51,54),(0xa4a10,51,57),(0x8dd57,52,55),(0x33c7f,52,57),(0x113215,52,58),(0xf31de,53,59),(0x41216,55,55),(0x4038c,55,57),(0xb0d28,55,58),(0x183596,56,57),(0x96786,56,59),(0x8be17,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(829,![32,3,-40,0,-8,34,-4,-3,3,1,27,-26,-23]),(134,![21,-35,-15,0,29,1,-26,-28,-35,-33,34,40,38]),(453,![15,-1,-3,0,-40,21,9,-6,-1,-4,-24,23,15]),(506,![2,-1,-1,0,-1,-2,0,4,-1,0,0,1,-1]),(140,![25,38,14,0,-25,-40,-14,-26,38,-8,33,9,5])]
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
theorem conclusion : AffineWireTree.Solves t6110 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6110

namespace W113Vega13.C00.N6112
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6112.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1346ae71f4926a025e362,0x120101011001,[.raw 2 0x37ddd7d 8 0x13c020134020c04]⟩,⟨2,0x1b7efba8fd9baaa564f34,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x17fe92bcdb2c1afe8ae80,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,0x1ea773bf3ac671f07dda6,0x1021010100110,[.raw 2 0x1f777d7 8 0x134020c04013c02]⟩,⟨2,0xe40d52ecddeaf5326646,0x1001010120110,[.raw 2 0x1f777d7 12 0x134012e012b020c08013c02]⟩,⟨2,0x55ac7f98c8c1001fad72,0x101001010021,[.raw 2 0x377ddfd 12 0x1330201340224020c020308]⟩,⟨2,0x107ffa504c41dde4565b4,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201340224020306]⟩,⟨2,0x13a565959a7bfae61df52,0x102101010001,[.raw 2 0x37dddfd 10 0x13b020134020c020306]⟩,⟨2,0x4609ba7c192787724176,0x100101211001,[.raw 2 0x37ddd7d 14 0x13b022402230203080134020c04]⟩,⟨2,0x9b4d02b577570730f1b8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x8e673a410d83b2033282,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x931301cbfabac1c3f91e,0x101001020011,[.raw 2 0x377dff5 14 0x13302013a0137012b0224020a0a]⟩,⟨2,0xae7ac868472e598be38a,0x110101020011,[.raw 2 0x35ddff5 12 0x131022404013a0137012b06]⟩,⟨2,0x100c57ec56ed9478f194e,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020136020c020306]⟩,⟨2,0x196ca6437bee4717ac6f8,0x110020000111,[.raw 2 0x35fffd5 21 0x130021e3a143901270a240821021d02180a173711]⟩,⟨2,0x15adf3ca73ba92ab5f2,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x9f45653eed365902014,0x1001121110000,[.raw 2 0x1f5d5ff 10 0x1390206040130020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6112.length) := [(0xc50807c4d450418e0954,3,13),(0xb42fbcb5060dcee4436e4,3,16),(0x1a5265b97d12421949590,6,39),(0x8b5851331c95943ead88,12,26),(0x1d793af56231be5b59afa,13,48),(0x329b2443fbb65aa9d836a,13,51),(0x186514ebd9307b8aabeae,13,53),(0xaeca3b39d9eeb6df9ad6,14,48),(0x3045194a7462c88681278,15,36),(0xe8aad403bdaa16899984,15,48),(0x2794b068df78536e6a1a,15,56),(0x844a396f299a3d475842,16,56),(0x3dcec38a5e24e103d6c88,17,36),(0x3e6ab57f7d93231a6ca30,18,36),(0x7a0d307694d733d5e80a,18,46),(0x126fc38023a1e3225b00a,18,58),(0x305e25c5969b7beba830,21,52),(0x14b2acdbb1c90c985eb90,22,46),(0xc2626f0a8a967cfbb12,22,52),(0x31c994efeac9b8f41a036,22,55),(0x52ab6eeba42d37df8ac,22,58),(0x2aa34f7913e9f3e4f27f8,23,46),(0x8bc5b337a26a2667ef624,23,52),(0x153f21549df14ab302510,24,35),(0x5c976c55e4249bb5aabc6,24,47),(0x2321114c2d0041468296e,24,58),(0x523cb03ffadf1eba27736,25,55),(0xb256ab4be86900984ff2,25,56),(0x7d6a57d62d4a277fb9058,26,36),(0x3b1f4ad5b71c37b647c2,26,47),(0x4f97e2590f0715747220,26,48),(0x2e301e76653851e03e496,26,58),(0x46540051c0e92cb4fdf80,28,58),(0x10f42eb551008e88e3e26,29,60),(0x76d3776a8ec23f2a51f4,31,32),(0x75b97eb561d188634ce50,31,35),(0x1dc10e787108211c23246,31,46),(0x2e8ed805b45e1b6289afa,31,47),(0xcb442575ad67c11bc638,31,48),(0x37bf9d83091a5e60ff60,31,51),(0x15e865a838e12dbd85a8c,31,58),(0x9d4fbb2cb62cbd5eee7cc,32,35),(0xe09cacbceca84b0c89b6,32,43),(0x1e3d6eb4e1ae974c1901c,32,59),(0x942494c3347e496a3ab48,33,36),(0x1c6c1412994af56ce1d6,33,39),(0x155ebe8540675d03dbf14,33,48),(0x50e9eda372e742593c502,33,51),(0x21f040ccb1e0447870b4ee,35,56),(0x241dd6cc588567a05bf9e,36,38),(0x4a2f5c2591bc50418e90,36,41),(0x1760bfe97cbf2faa73332,36,42),(0x14aadffde5763c0b5e7,39,39),(0x2e7e392d8f26dea0a534,39,51),(0xc7be16d2e2ac4bee1205,39,52),(0xe6e08b145abbbfdf317,39,53),(0x133305bf2b50daad64d1e,39,55),(0x79bd9904402a1e529ebb,39,56),(0x594a475671204321b145,40,46),(0x1f2f63f84fdf1105f29a,40,48),(0x3ba6c0bb11692ae61e94,40,55),(0x67614d9ce8f633274ce9,41,51),(0x240e1f1840b39408967d,42,58),(0xe77ff8768dca44268cb1,43,47),(0x111919cdec2fe6bebe57d,44,52),(0x131bee792bb3ccc552f23,45,45),(0x3e17c0d67694112d6d958,45,56),(0x6e1c87dc4fe9817e0aa2d,45,60),(0xad79e8ff52630cc7df068,47,47),(0xb6a209edd84c2abea6460,48,48),(0x21d12c17d4e381ab9fac6,52,59),(0xd4cb1233623fce0e7116,55,55),(0x17485a05da1c92ff08d48,56,56),(0x14d748472163b64a63235,57,60),(0xf9de84f6c3046a58c5452,60,60)]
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
theorem conclusion : AffineWireTree.Solves t6112 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6112

namespace W113Vega13.C00.N6113
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6113.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x1b4c4c7f98fe6b6d47ce,0x1001010100120,[.raw 2 0x1f777df 10 0x13c0201310224020306]⟩,⟨2,0xaa39b6c172e10de88e0,0x1001010101120,[.raw 2 0x1f7775f 10 0x13c0203040131022404]⟩,⟨2,0x3e60661f2a6a7f2fff2,0x1002010101110,[.raw 2 0x1ff7757 10 0x13c020304013b020a04]⟩,⟨2,0x55f792c07b38b344e5c,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13c02013b02240223020a02030a]⟩,⟨2,0xe83dd551275b877c120,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x30887210b8fadc826ec,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1cb73e51309c01ba560,0x1011011000211,[.raw 2 0x1d75ff5 8 0x137020604012b02]⟩,⟨2,0x952f471fe96b99d0d4a,0x101001010021,[.raw 2 0x377ddfd 12 0x13302013c0224020a020308]⟩,⟨2,0x8c1ab2cf52899072896,0x110101010021,[.raw 2 0x35dddfd 10 0x131022404013c020304]⟩,⟨2,0x33b89f5bd8bb48ea744,0x102101010001,[.raw 2 0x37dddfd 10 0x13b02013c020a020306]⟩,⟨2,0x72580207d9a2e74da82,0x101201010001,[.raw 2 0x377ddfd 12 0x13b02013c0224020a020308]⟩,⟨2,0x6af10654a764910234a,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,0x75fe583080a5dcdeffe,0x1001010121100,[.raw 2 0x1f7775f 12 0x13a0137012b060131022404]⟩,⟨2,0x96cb594c9c91cb9f950,0x101001020011,[.raw 2 0x377dff5 14 0x13302013a0137012b0224020a0a]⟩,⟨2,0x13ea4a174581431478da,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020136020c020306]⟩,⟨2,0x53e742792fa35806eb0,0x210010001111,[.raw 2 0x3df7f55 10 0x1300203040136020c04]⟩,⟨2,0x2ff155417181cd795c0,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020304013002]⟩,⟨2,0x2d6ae59592e76de3ea2,0x1011010000112,[.raw 2 0x1d77fd7 12 0x13702013b02240223020308]⟩,⟨2,0x349b83aa5bee8546cc2,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x6097d0d1d11b76f17b0,0x1001121111000,[.raw 2 0x1f5d57f 21 0x1e3a143901270a240821021d02180a173711013002]⟩,⟨2,0x1240cc2375106dc437e,0x100101211001,[.raw 2 0x37ddd7d 14 0x13b02240223020308013c020a04]⟩,⟨2,0x1b6b7ae7be4e1f71506,0x110101211001,[.raw 2 0x35ddd7d 14 0x13b02240223020a02030a013c02]⟩,⟨2,0x7f197cd44d11d0f694,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013702]⟩,⟨2,0x23396fee7f10cf1b65c,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6113.length) := [(0x426c683a1846735bbd00,3,13),(0x16e140f7594c751037b8,3,16),(0x3099553014425202990,3,40),(0x493c8df3877458e34b2,6,39),(0x79df2151f8c73dcfb74,10,40),(0xbd44a0604fd0a19b2eb2,10,59),(0x51147f6fd9279c5d2b44,12,15),(0xc4d908fe5c57e16bb47c,12,33),(0x3a22d67b64e4cfe1f5e2,12,47),(0x4fa4adfa3f92cca4002,13,53),(0x14b1ebc566e1a3b24b76,13,58),(0x57ba50d619aaf45eee98,17,36),(0x6a0c63f56c00febf9a6,20,55),(0xf24b5044323af5474f2,21,52),(0x755b43605dd1264840e4,24,35),(0x147610c275b171adc8ac,24,36),(0xef26b8878decfbd6eb2,25,55),(0x5c957dba0543bf575f08,26,36),(0x2c2a008b2b908682392a,26,58),(0xccc43824ea8177526364,27,36),(0x3674258e3cf5f86fe116,27,58),(0x1bf5b04addc5831df9ec,28,36),(0x2f1d1eb4599ab82c2ccc,28,58),(0x1621754eb6ab89cce898,29,29),(0x2904e10d865a51ef2808,29,36),(0x7877b61873a6e8e774a,29,55),(0x1d0cb151df6128dc6532,29,58),(0x29cfb3e485cc307846c8,29,59),(0x3330d8d3e0b6f6e626a4,31,35),(0x1c4bef95992e620fcb36,31,48),(0x2e7cb723a02582c04202,31,58),(0x1df4a6ccb17869239c4,32,32),(0xda8530e8ef0df37e2c,32,39),(0xd573fa003a202fc937e,32,43),(0xc12de39fcccfab3f6a,32,48),(0xd1e272af0b3c74c6f10,32,58),(0x276192eb8afd9887963c,33,36),(0x47cfbceb6807f47a4,33,40),(0x52614207ec43b49a66d6,33,48),(0x194deea0d1aacaf799a4,33,58),(0x383a817d69d3bd69fd8,35,38),(0xcda639392000e05fb04,35,39),(0x19e204c161f0a100a8a74,35,56),(0x94750d8755bfd7ac004,35,59),(0x10732e2f2be79c6fece0,36,38),(0x21c6416864f7ea9b176,36,40),(0x6d3121cc3c9654b49dd6,36,56),(0x55b6ce49e9baee03c7,38,51),(0x20f231d21adaba57de3,38,58),(0x66b12a5370848e5f4a2,39,55),(0x2707db96f89529d60e0,39,56),(0x13768976acd4d403405,39,60),(0x1a09790bb4471ee5f62,40,48),(0x1ba4767221776f2c64,40,49),(0x1c3fc603f72a48773a4,40,53),(0x2950121f75e34ed2d18,40,56),(0x8cd602c0c927d9af20b2,44,55),(0x6be1a2aba89d62677197,45,45),(0x4c171e481a60e7368abd,47,47),(0x9df286bc53d197fe0381,48,48),(0x2dd6e89cff0e769a340,48,53),(0x3c0cc2e8fa7a41b7c839,48,58),(0x6aacdc663e424351f441,49,59),(0xfb9bc3f348c82a66212,51,58),(0x128efbf682f2833e2f8d,52,52),(0x395dc3fea2aef03f0c,53,53),(0x1decb2b8ab93c28bde5,56,57),(0x1fc2191c6506e45eaa30,60,60)]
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
theorem conclusion : AffineWireTree.Solves t6113 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6113

namespace W113Vega13.C00.N6115
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6115.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x135b4dda1531cfa279a1c,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020136020c020306]⟩,⟨2,0x31beb3fc0486797b4170,0x1011011000211,[.raw 2 0x1d75ff5 8 0x137020604012b02]⟩,⟨2,0xa9f3e52eecfc54e20dfe,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012b020604]⟩,⟨2,0x3d5b52ca111a45d80080,0x1012010000111,[.raw 2 0x1df7fd5 8 0x137020136020304]⟩,⟨2,0x837bec3e3403e6f02192,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d02013a0206020306]⟩,⟨2,0x74e7d8bf543df17aa34a,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d020304013a020604]⟩,⟨2,0x22f6861311ff78603e50,0x210010001111,[.raw 2 0x3df7f55 10 0x1300203040136020c04]⟩,⟨2,0xa67d6123d823e65894fc,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x53db4167c5ab8cea86fe,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,0x1227d49e8c8cc903027ba,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3a7b8c4daeac3d8d3e9a,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,0x395b7ca32e6598dd3638,0x110101000112,[.raw 2 0x35ddfd7 10 0x13a020604012d020304]⟩,⟨2,0x85c7d1f0045a7dfed7ec,0x110101001112,[.raw 2 0x35ddf57 10 0x13a0206020306012d02]⟩,⟨2,0xd0211fe80c1e4076fb14,0x101001020011,[.raw 2 0x377dff5 21 0x13302053b0a390f35052e052d14240820020f1411]⟩,⟨2,0xbdc7c0f0c6a2cd0043ce,0x101001010021,[.raw 2 0x377ddfd 23 0x13302193b322404210219021702150e140410020f4113]⟩,⟨2,0x118c9d9de400f97fc685e,0x1001210111000,[.raw 2 0x1f7757f 10 0x139020304013a020604]⟩,⟨2,0x1ecbb91be1309cb3c0d8,0x1001120110000,[.raw 2 0x1f5f5ff 10 0x1390201300206020306]⟩,⟨2,0x12f39ae02246b53641ede,0x1010010201110,[.raw 2 0x1df7f57 23 0x13b02053a05380f360530021f021c0219021702121413]⟩,⟨2,0x15f6adce856a1bea33aa,0x11010101120,[.raw 2 0x3d7775f 10 0x134020304012f022404]⟩,⟨2,0x19231e7363bbd53fcde4,0x1011010100120,[.raw 2 0x1d777df 12 0x134020c0401330224020306]⟩,⟨2,0x84d23aafe8b3a2e9f80,0x1011010101120,[.raw 2 0x1d7775f 30 0x7d3b193819351934643301280127032614162814320301e1170133022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6115.length) := [(0x245828d9a8721077ce650,3,13),(0xeb11a9ee35c517e11b86,3,38),(0x1b4bc04ade436f2f49d92,3,40),(0x96d7bae960beb1995f1d6,3,56),(0xbd95b559d61848f696e2,6,39),(0x363cf3c7140b6f3bab70,12,33),(0xd2bfec44e5e7e8e7abc4,12,43),(0x1466a663c08ddcf1225b4,13,59),(0xf8e1d72670adf5f98e62,14,59),(0x250a18edd3e69e541e4a,15,58),(0x1b5ddfade50bcaede8bca,17,47),(0xd3484a15564e9b2846d0,17,58),(0x202b0854bb24eb0eb0dd4,17,59),(0x17009a023ba9e5f000568,18,36),(0x6e36477042829da16ed6,18,56),(0x3346435b6c7902403b84,19,59),(0x2f3c05d4b5b8fb4a2ff4,21,44),(0x5a0764bdd2fd745e2158,21,46),(0x9a787e446d2a1ba3fce0,21,57),(0x1c66e1e5501f53d03e04,23,40),(0xdf1136ddb8d4e7fc038a,23,45),(0x6ad824354788d9e0dd82,23,50),(0x3c64181b9b7cee50df82,24,39),(0x59bcbe4d5000fa1893bb8,26,59),(0x20288dd37296865010610,28,36),(0x10ee33ef021b9dbfc93a0,28,59),(0x30ef5f2821ba096c5140,29,29),(0xc431cb9b7fbfc5d3b1c4,29,32),(0x2dcc04841f3eaddb5f4d8,29,46),(0xf23955adc0ae758bfbfa,29,53),(0xa1d1ba31e6f7fc04b588,29,55),(0x32500ecc31d1920029548,31,36),(0x1088c7b87a92342ed48e,31,44),(0x2b9e592ce86f8eef5ce06,31,55),(0x69442e740d329d2d4e02,31,58),(0x1281369b2c2656e6d5ce0,32,32),(0x1a8ed10fa9369701f74,32,40),(0x45dfb55b41ea22408448,32,59),(0x4a0303d0c8dedc2e113e,33,47),(0x2309cdf9381b5d3768b6a,33,58),(0x1e6573fd467b640bffc50,33,59),(0xba3a5d144835ca37ec2a,36,39),(0x6b7d9b2884426a6443bc,36,40),(0x1d121bebd35f99553f28,36,42),(0x2cc0b426ea3b64bdec86,38,58),(0x159e52218f0a0f35d9b,39,39),(0x3596738f4a13ed6d0eb3,39,46),(0xf464449c04b738d6802,39,48),(0xab6b17206467d5d9ce0,39,55),(0x1f31b631cf2b7fd5a9ed,39,56),(0xa60cdeee9cf271eec67,39,58),(0x4086a7e4a111bfc80f62,40,45),(0x217c646c038b00ef946f,40,46),(0xd46a02e38b3f2718cd0,40,51),(0x31ac7a68995577f040fc,40,52),(0xcccce129afc96d2fd31,40,56),(0x244c0be2b5ae7560f783,42,59),(0x7670a174fdc738004a439,43,47),(0xe280d164fdfffb5bdf9,43,56),(0x2507b51be4809f14e91e,43,58),(0x3e6bddc26cb1b5e1de981,44,46),(0xf433c73be73efd5c85c9,44,52),(0x64b8954213dc8df07c3e5,44,55),(0x3ef4782b0d4043112af1c,46,53),(0x718724ca20da8ba404f57,47,47),(0xbfed0ba5e43a588778edf,50,51),(0x55c349d138206544c004f,50,57),(0x41d85978ca66b258ff28,51,59),(0x3442fb15f58701e503633,52,52),(0x18bb0d09627fbdff3375f,53,55),(0xcda66c4a260be0dd11de9,56,57)]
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
theorem conclusion : AffineWireTree.Solves t6115 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6115

namespace W113Vega13.C00.N6118
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6118.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,7376,0x1012010000111,[.raw 2 0x1df7fd5 8 0x137020136020304]⟩,⟨2,0x2c3fa,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d02013a0206020306]⟩,⟨2,30,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d020304013a020604]⟩,⟨2,79281,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013c0137012c06]⟩,⟨2,36858,0x1011011000211,[.raw 2 0x1d75ff5 8 0x137020604012b02]⟩,⟨2,37179,0x210010000111,[.raw 2 0x3df7fd5 24 0x13002193d4b3c64331932012704261e141e12320301c813]⟩,⟨2,12410,0x110020000111,[.raw 2 0x35fffd5 10 0x1300201390206020306]⟩,⟨2,1846,0x110020001111,[.raw 2 0x35fff55 10 0x1300203040139020604]⟩,⟨2,51588,0x110021000111,[.raw 2 0x35fdfd5 10 0x1300206040139020304]⟩,⟨2,0x25f86,0x101001010021,[.raw 2 0x377ddfd 12 0x13302013c01350134022408]⟩,⟨2,582,0x210010001111,[.raw 2 0x3df7f55 12 0x130020304013c0137013606]⟩,⟨2,0x29964,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,49126,0x100101010021,[.raw 2 0x37dddfd 12 0x133022404013c0135013406]⟩,⟨2,1076,0x100101011021,[.raw 2 0x37ddd7d 14 0x1330224020306013c0137013406]⟩,⟨2,79795,0x1011010200110,[.raw 2 0x1d77fd7 16 0x13c0137013406013b02240223020308]⟩,⟨2,82383,0x110201000111,[.raw 2 0x35fdfd5 10 0x13a0206040139020304]⟩,⟨2,7720,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,6766,0x1012010100110,[.raw 2 0x1df77d7 12 0x13c0137013406013b020304]⟩,⟨2,9238,0x1012010101110,[.raw 2 0x1df7757 10 0x13c0135013406013b02]⟩,⟨2,29641,0x1011010101120,[.raw 2 0x1d7775f 12 0x13c01350134060133022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6118.length) := [(9248,0,0),(17956,0,1),(17523,0,2),(17140,0,3),(16247,0,4),(15778,0,5),(16871,0,6),(18018,0,7),(16200,0,8),(17713,0,9),(17829,0,10),(17333,0,11),(17563,0,12),(8956,1,1),(17833,1,2),(17149,1,3),(16785,1,4),(16306,1,5),(16569,1,6),(17498,1,7),(16196,1,8),(18185,1,9),(17899,1,10),(16665,1,11),(17095,1,12),(8718,2,2),(17191,2,3),(16861,2,4),(16912,2,5),(17144,2,6),(17763,2,7),(16216,2,8),(18474,2,9),(17128,2,10),(16250,2,11),(17621,2,12),(8616,3,3),(17144,3,4),(17218,3,5),(17153,3,6),(17201,3,7),(17169,3,8),(17168,3,9),(17216,3,10),(17169,3,11),(17208,3,12),(0xf533d,3,13),(0x58c0c,3,14),(0x3dd95,3,18),(5701,3,40),(0xefccb,3,53),(0x2f7cbc,3,60),(79764,3,61),(8350,4,4),(17758,4,5),(17802,4,6),(17294,4,7),(18666,4,8),(16089,4,9),(16696,4,10),(17628,4,11),(17585,4,12),(9733,5,5),(17731,5,6),(17053,5,7),(17602,5,8),(16422,5,9),(16201,5,10),(16491,5,11),(17309,5,12),(8486,6,6),(16451,6,7),(17543,6,8),(16210,6,9),(17324,6,10),(17660,6,11),(16514,6,12),(65087,6,39),(27860,6,48),(0x61e49,6,55),(0xb8e26,6,58),(8628,7,7),(15711,7,8),(17849,7,9),(17799,7,10),(16567,7,11),(16808,7,12),(9391,8,8),(16756,8,9),(16489,8,10),(17783,8,11),(16436,8,12),(9312,9,9),(18378,9,10),(15678,9,11),(17092,9,12),(8581,10,10),(16874,10,11),(17710,10,12),(0xe9835,10,59),(9667,11,11),(17080,11,12),(8290,12,12),(0xee60f,14,36),(807,20,39),(6041,22,46),(4330,24,35),(0x2e8a2,24,61),(4663,29,31),(12376,29,32),(0x23b19,29,36),(0x1cb46,29,48),(59109,29,51),(71527,29,59),(65224,31,55),(65204,32,35),(0xf2c18,32,36),(89561,32,44),(0x2b4a8,32,49),(0xa241c,32,51),(41600,32,58),(0x6bcba,32,61),(25845,33,51),(304,33,58),(22284,35,38),(0x17d25a,35,46),(0x2285ac,35,55),(51743,36,39),(0x94e88,36,44),(0x70db6,36,51),(0x2efad5,36,53),(0x14e597,36,59),(0x42ecd7,36,61),(8037,38,50),(3837,39,46),(11318,39,52),(25230,39,53),(43099,39,55),(13784,39,56),(0x1112f4,44,46),(89022,44,55),(0x24087,44,56),(0x2dcab,45,61),(0x162db6,46,50),(0x63fd6,46,51),(0x1ae667,46,58),(0x7034e,46,59),(0xbaaa3,46,61),(0x1b6e9,48,60),(0x1252e6,51,55),(0xcb61b,51,61),(0x49695,52,60),(0xe13d3,52,61),(0x79b16,55,58),(0x15d74a,56,61),(0x65df8,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2233,![8,-24,-8,0,4,37,0,10,5,8,0,-40,-10]),(1846,![24,1,-13,0,-3,-37,1,-3,1,-13,7,40,-1]),(653,![10,-4,2,0,-4,23,4,16,-40,-27,-5,10,11]),(707,![14,-13,7,0,40,6,-26,-33,-24,1,15,-2,-36]),(1817,![9,1,-37,0,33,-8,27,-5,-24,40,-40,-2,16]),(1283,![32,29,24,0,-23,-29,-19,23,-38,40,23,-27,6])]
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
theorem conclusion : AffineWireTree.Solves t6118 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6118

namespace W113Vega13.C00.N6120
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6120.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x1bb6cebf9e8e81f606f24bc4,0x210010000111,[.raw 2 0x3df7fd5 26 0x13002193e4b3c193819331931012804270a1d1e181412019615]⟩,⟨2,0x1bfb77fb830e502f43c6f870,0x110020000111,[.raw 2 0x35fffd5 12 0x13002013d013c0139020308]⟩,⟨2,0x24b19889dac95f331648525c,0x101001010021,[.raw 2 0x377ddfd 12 0x13302013c01350134022408]⟩,⟨2,0xfafbc47ec518ab764af1ee4,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201340224020306]⟩,⟨2,0x6da7c57fe25b4e9cc5e65e8,0x110021000111,[.raw 2 0x35fdfd5 12 0x13d013c0130060139020304]⟩,⟨2,0x19300feb9de3cc1a93e68418,0x110101001112,[.raw 2 0x35ddf57 12 0x13d013c013a020308012d02]⟩,⟨2,0x858bdd86c85fd2e69eea0c4,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x3f99a075d7de07f62914ad8,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,0x3d4f933e78b12af7f84ea04,0x1001010110002,[.raw 2 0x1f775ff 12 0x12d02013d013c013a020308]⟩,⟨2,0x7d4d78d5cee8fa502b24058,0x1001010111002,[.raw 2 0x1f7757f 12 0x12d020304013d013c013a06]⟩,⟨2,0x2715022c234d0821771da33c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x14ac70bebb15d56583863768,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013d020c04]⟩,⟨2,0x3dd7e4e0c513789c0565d38,0x110201000111,[.raw 2 0x35fdfd5 12 0x13d013c013a060139020304]⟩,⟨2,0x64b57e7f6114dd988c68e3a,0x110001021011,[.raw 2 0x35fdf75 17 0x13e02053a0539022002190418020e0a0d]⟩,⟨2,0x3558b86a9b395e4f8a9fd68,0x102101010001,[.raw 2 0x37dddfd 10 0x13b02013c0135013406]⟩,⟨2,0x9dc4ea590a7a490342ef344,0x102101011001,[.raw 2 0x37ddd7d 10 0x13b0203040134020c04]⟩,⟨2,0x489473287e50a8550d17fb4,0x101201010001,[.raw 2 0x377ddfd 12 0x13b02013c01350134022408]⟩,⟨2,0x1755a30f778d68e55e58400,0x1100101010021,[.raw 2 0x17dddfd 12 0x13c013a012e060134020304]⟩,⟨2,0x8551d319301711e6357def0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x118e7106dad99fe7a6ab51cc,0x1011010200110,[.raw 2 0x1d77fd7 14 0x134020c04013b02240223020308]⟩,⟨2,0xc9a293a26466ee6dedbc61c,0x1012010000111,[.raw 2 0x1df7fd5 8 0x137020136020304]⟩,⟨2,0x345504f9174a21a9a1a7d50,0x100101211001,[.raw 2 0x37ddd7d 14 0x13b022402230203080134020c04]⟩,⟨2,0x50d7fa414656801419fb604,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x5c79b277f93bcd65935f2c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x93e9effec5f47fabf2b24f4,0x1001120110000,[.raw 2 0x1f5f5ff 12 0x13902013d013c0130020308]⟩,⟨2,0x20a47e0b977f71f15c1fe8,0x1001120111000,[.raw 2 0x1f5f57f 12 0x139020304013d013c013006]⟩,⟨2,0x28f51837e88482fcdb4b9fc,0x1001210111000,[.raw 2 0x1f7757f 12 0x139020304013d013c013a06]⟩,⟨2,0xd717e7fc71252911bb7d4be,0x210001011011,[.raw 2 0x3dfdd75 30 0x13e0201963c01af3b4b3a643801fa3001af2d022a122732245a1802c515]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6120.length) := [(0x6fa79cc9281acdb60baa36c,3,40),(0x56de633fa5b1761c5b55ae84,14,46),(0x4a591d12ecbbf21d06c504a4,14,48),(0x43f4f4ec419761204ed8988,14,62),(0x3216cd5818246891f7bc8f08,15,58),(0x380fdc1e75ea6969986e66f4,15,62),(0x14deb0621e70e6a7e2173800,16,62),(0x46385e8459bdfa9eba8460e4,17,58),(0x63b99f56a10e67783d37acf0,17,60),(0x12e4e2e1d04c38b85a565dd2,18,62),(0xe174875815ac6f2177f6c84,19,51),(0x5ac25e6330cbd5f2740078d8,21,52),(0xf02aaf02d3e4b5089a40ff0,21,57),(0x5f5e2c6d3d9116a5c850938,23,29),(0x31cf200e3277a05056258d0,23,40),(0x1f4188e7adf0b8691aad8fbc,23,52),(0x4022b8b996c64575ad9b2388,23,57),(0xad6a97df774d70fbbc8aca0,24,32),(0x2c31c7b4859ec4f89100490,24,39),(0x2b610f4d6f218bb46dbb0a7c,25,50),(0x2404b647b27b2aca0a38a22c,25,52),(0x5e4732f423c187a829bf9e0,25,54),(0x8c674c8f89ae7fdc848a848,25,56),(0x7b72f0e371605d41697b5c4,26,58),(0x171ecdf46fe0b537ffd42a08,26,60),(0x5899b69f58adaa8135fe7068,27,36),(0x5dbbe7e255f5c9ad036fadc,27,46),(0x3789ef436b83906d966ffa00,29,46),(0x366e276609620559fbcc6170,29,59),(0x3636a9de29753a192401aff8,29,61),(0x6dee2d8dce4f07845b9f1e8,31,36),(0xafc9a76b0d828e87698b420,31,48),(0x1e63896a7a6ccdcd7c4e6aaa,31,62),(0x2be596bd7cf57eb4a6761e8,32,39),(0x1f8fa8ba7d673c9197a36180,32,43),(0x246b5e17bf11e88d07f69214,32,51),(0x18fa4fa9d1d1047b5eb062c8,32,54),(0x1aba0d3216917b1beca5b58,33,39),(0x1b849aaa9c00478012ba0f80,33,58),(0x39de78b2b315bcabd9dd2c66,33,62),(0x1c255bdc44db29618b807b54,36,39),(0xffb668a08ee98ff55a73e84,36,40),(0x269092ba30bb5434284bdc28,36,42),(0x72d3971e30d80aeadc99da,38,51),(0x3388593042d8e2c2eb58574,38,58),(0x9cc27cf5c210b3b27a32c0,39,39),(0x6abccc5ad156459a0693a60,39,53),(0x8e233961f2f8f4f1eea8ea4,39,55),(0x799a1b08d89325d82f8e9c4,39,56),(0x689d051554069d3979b2d2a,39,58),(0x1325c74652c8f6646011f31a,39,61),(0x131e6d7ec6cb577e415cdc0,40,45),(0x814fb7dd0f503a998e8228,40,46),(0xe3f4d9f8aff31d0b535d8c,40,53),(0x6aa14adea3111323857df64,40,61),(0x66427e956dbd3da3ba72c9e,40,62),(0xf3404fbc7ec17fb836de14,41,51),(0x733a1c5cb9a51c0f60c4fc0,41,56),(0x67be5a279f9d8d41f984541,41,62),(0xb2c26a4edfe1eaede644999,42,62),(0x4fa9a8cc238dc2cd479f9a1a,47,47),(0x741bb42a1404079ed18c21ae,48,48),(0x15f7e83098cad4deaa1598a6,50,52),(0x36dbfe788d18447532dd64fc,53,53)]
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
theorem conclusion : AffineWireTree.Solves t6120 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6120

namespace W113Vega13.C00.N6121
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6121.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x217ff,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013d020c04]⟩,⟨2,42085,0x1001010110002,[.raw 2 0x1f775ff 12 0x12d02013d013c013a020308]⟩,⟨2,82088,0x1001010111002,[.raw 2 0x1f7757f 12 0x12d020304013d013c013a06]⟩,⟨2,0x19d99,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,68645,0x101001010021,[.raw 2 0x377ddfd 12 0x13302013c01350134022408]⟩,⟨2,9913,0x101001011021,[.raw 2 0x377dd7d 12 0x13302030401340224020c06]⟩,⟨2,56616,0x102001010011,[.raw 2 0x37fddf5 10 0x13302013e020a020306]⟩,⟨2,15041,0x1001210100100,[.raw 2 0x1f777df 10 0x13e0201310224020306]⟩,⟨2,0x1c87c,0x1011010200110,[.raw 2 0x1d77fd7 14 0x134020c04013b02240223020308]⟩,⟨2,28436,0x201001010011,[.raw 2 0x3f7ddf5 14 0x13302013e013c0130020a02030a]⟩,⟨2,11258,0x201001011011,[.raw 2 0x3f7dd75 14 0x133020304013e013c0130020a08]⟩,⟨2,27123,0x210010000111,[.raw 2 0x3df7fd5 26 0x13002643c193819333231012804270a1d1e181412320301af15]⟩,⟨2,0x1a457,0x110020000111,[.raw 2 0x35fffd5 12 0x13002013d013c0139020308]⟩,⟨2,78786,0x110101001112,[.raw 2 0x35ddf57 12 0x13d013c013a020308012d02]⟩,⟨2,22049,0x1011011000211,[.raw 2 0x1d75ff5 8 0x13d020c04012b02]⟩,⟨2,36786,0x1012010100110,[.raw 2 0x1df77d7 10 0x134020c04013b020304]⟩,⟨2,3423,0x1011010101120,[.raw 2 0x1d7775f 12 0x13c01350134060133022404]⟩,⟨2,10012,0x112001010011,[.raw 2 0x35fddf5 8 0x13102013e020304]⟩,⟨2,39650,0x110201011011,[.raw 2 0x35fdd75 10 0x1310224020306013e02]⟩,⟨2,526,0x112001011011,[.raw 2 0x35fdd75 8 0x131020304013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6121.length) := [(3082,0,0),(7397,0,1),(7678,0,2),(6968,0,3),(6677,0,4),(7188,0,5),(6680,0,6),(6711,0,7),(6618,0,8),(6592,0,9),(6796,0,10),(7292,0,11),(6976,0,12),(3041,1,1),(6755,1,2),(6958,1,3),(7438,1,4),(7957,1,5),(6329,1,6),(6818,1,7),(6605,1,8),(6527,1,9),(7763,1,10),(6487,1,11),(6389,1,12),(2968,2,2),(6959,2,3),(6955,2,4),(6532,2,5),(7804,2,6),(7581,2,7),(7392,2,8),(7356,2,9),(6822,2,10),(6414,2,11),(6978,2,12),(3440,3,3),(6952,3,4),(6930,3,5),(6938,3,6),(6938,3,7),(6920,3,8),(6940,3,9),(6901,3,10),(6893,3,11),(6946,3,12),(0x3695e,3,14),(0x8efbe,3,15),(0x56dbb,3,16),(81795,3,31),(37691,3,40),(0x421d9,3,46),(0x9e247,3,53),(0x36a7a,3,60),(3259,4,4),(6515,4,5),(7347,4,6),(7340,4,7),(7140,4,8),(7096,4,9),(6405,4,10),(6963,4,11),(7589,4,12),(2801,5,5),(7626,5,6),(7481,5,7),(6223,5,8),(6251,5,9),(6916,5,10),(8580,5,11),(7723,5,12),(2717,6,6),(5815,6,7),(6894,6,8),(6874,6,9),(7336,6,10),(6900,6,11),(6596,6,12),(85778,6,60),(3105,7,7),(5873,7,8),(5855,7,9),(7869,7,10),(7999,7,11),(6505,7,12),(4078,8,8),(8065,8,9),(6616,8,10),(6748,8,11),(5979,8,12),(4035,9,9),(6784,9,10),(6942,9,11),(5988,9,12),(3071,10,10),(6682,10,11),(8196,10,12),(0x28ee6,10,56),(0x490be,10,61),(0x30151,10,62),(2488,11,11),(7518,11,12),(2745,12,12),(0x1eb647,12,35),(0x678810,12,36),(0x89d3c,12,61),(46193,13,56),(0x31b35,14,36),(0x57188,24,35),(0x31011,24,60),(89630,25,60),(32233,29,61),(0x1062da,32,36),(5414,32,39),(0x32cbb,32,44),(0x3872d,32,58),(0x23a1c,32,60),(14827,35,38),(0x66e0c,35,46),(0x7479c,35,55),(0x198bd,36,39),(51190,36,40),(0x1ae49f,36,53),(33816,36,56),(0xa1868,36,58),(0x12b251,36,59),(0x9753b,36,61),(0xd9bea,36,62),(13822,38,58),(90121,39,55),(119,39,56),(54976,39,61),(23270,40,46),(17800,40,51),(0xce0a7,43,60),(0x127d96,44,46),(0x227c7,44,56),(0x34a79,46,50),(60550,46,53),(0x80eff,46,56),(0x16eb13,46,58),(0x17afbe,48,58),(19129,50,57),(0x9f9d5,51,55),(0x1f49d,51,59),(0x108697,51,60),(10164,52,60),(11333,55,58),(20890,56,57),(0x286d7,57,61),(82088,60,61),(0x76042,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(29,![19,-31,-16,0,13,36,-2,12,1,1,15,-40,-11]),(495,![40,-17,-32,0,14,-33,4,-8,3,-2,26,30,-14]),(213,![7,10,-5,0,-2,17,-6,20,-40,-38,14,17,20]),(217,![34,-23,-13,0,9,-26,-3,26,-25,-31,0,40,0]),(0x1ffda,![1,-3,-1,0,1,4,-1,3,-1,-1,0,-4,-1]),(425,![9,7,2,0,-5,-2,-18,4,1,1,-13,-6,40]),(573,![8,11,-25,0,-7,-15,40,26,10,13,-16,-14,3]),(1772,![0,14,1,0,-5,-25,15,4,-17,-18,8,40,2]),(424,![40,-8,-18,0,14,-34,1,-18,20,17,-15,6,-10]),(1135,![6,12,-10,0,-17,-9,11,25,6,8,-20,-10,40])]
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
theorem conclusion : AffineWireTree.Solves t6121 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6121

namespace W113Vega13.C00.N6123
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6123.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x1ce2ebe1ef06704acb4a12a,0x110020000111,[.raw 2 0x35fffd5 10 0x1300201390206020306]⟩,⟨2,0x1e307c81c0169b0bccc29c0,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020136020c020306]⟩,⟨2,0x11c03f28e20a131cfc0ba16,0x110101001112,[.raw 2 0x35ddf57 10 0x13a0206020306012d02]⟩,⟨2,0x13c84e87b36bc9a7b441d6,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x201ce6fa75b60e75ec19d06,0x101001010021,[.raw 2 0x377ddfd 12 0x1330201340224020c020308]⟩,⟨2,0x109544bf16036d129c9ab58,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201340224020306]⟩,⟨2,0x515bee9496d36721b300ec,0x110201000111,[.raw 2 0x35fdfd5 10 0x13a0206040139020304]⟩,⟨2,0x5fb80e219e77f084252fb0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xb59fb768a99e3b10023c4a,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d02013a0206020306]⟩,⟨2,0x2b2f890c7fc9706f0697c6,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d020304013a020604]⟩,⟨2,0xc59fcb74e4a0c3fa143a22,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,0x81212e3a260a02905b595a,0x101201010001,[.raw 2 0x377ddfd 12 0x13b0201340224020c020308]⟩,⟨2,0x7a42bbc5263fedfbd55b0,0x110200000111,[.raw 2 0x35fffd5 10 0x13a0201390206020306]⟩,⟨2,0x33fb1f80c961656ee75b26,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012b020604]⟩,⟨2,0x84654491e263f9b64e6126,0x11010000112,[.raw 2 0x3d77fd7 14 0x13c02013b02240223020c02030a]⟩,⟨2,0xd7eace0bba7429595b36fc,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,0x70e49419f9431cfc2f00ae,0x1100100111200,[.raw 2 0x17df57f 10 0x12b020c04013c020604]⟩,⟨2,0x1fbcaa8c9a2791251324f42,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x82c9d7fca850fa86aa76a2,0x100101211001,[.raw 2 0x37ddd7d 14 0x13b022402230203080134020c04]⟩,⟨2,0x10a390d50e85cf129540e1e,0x1011010200110,[.raw 2 0x1d77fd7 14 0x134020c04013b02240223020308]⟩,⟨2,0x44fb22d7be2cac12c43400,0x1001120110000,[.raw 2 0x1f5f5ff 10 0x1390201300206020306]⟩,⟨2,0x2190ca59c359c2ca12f6f8,0x1012010100110,[.raw 2 0x1df77d7 10 0x134020c04013b020304]⟩,⟨2,0x570ae8547783efb571374a,0x11011020011,[.raw 2 0x3d75ff5 14 0x13d013c0139020608012b020c04]⟩,⟨2,0xea207e44771defa53abbbc,0x210001011011,[.raw 2 0x3dfdd75 23 0x13d020a3b05380a300a2d052b01270a2402180a0c0f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6123.length) := [(0x96220d570c4103648b3d42,3,38),(0x75bb647f16971d42c5a7b6,3,41),(0x14e17144f6ac1c54b1f7938,6,39),(0x1b1bb6d067105d83d58840,6,40),(0x20373b4c8c9b270bd93cf2e,14,46),(0x2da5761be0317e7e80468fe,14,48),(0x19b468803f58ebba14bb4be,14,61),(0x122c52926006334a1c0da70,15,58),(0x31b46460b85237c5cbff090,15,61),(0x11afbb57c6ed3fd11533e6,16,56),(0x2e02298ed3de7f1ac4160a,16,58),(0x29c3d686ec25c93c86d634,17,39),(0x1f96d1c8c2495b595e1a904,17,47),(0x176172364d763105ff0c1f0,17,58),(0x342977846a01fb6f50f86e4,21,52),(0x4d8844eb56553f1fb4b2010,21,57),(0x1867bf56c08a5d9e42b2eca,21,60),(0x31254682b78b10ca112194,23,40),(0x5a4c248d810edeffc49f7a,23,52),(0x1cf80251ba8430cb9a1b0c4,23,60),(0x6785464da21a11703fa20,24,39),(0x1664c8a269f2e50174f9e50,24,58),(0x32a47f35aac1178c167022c,25,50),(0x274be40e992d79ae6c4c692,25,52),(0x308483488cef0b9c66e5dd4,26,36),(0x4d75f502394ed0c441193c,26,61),(0x562af46b1815887be30a3d4,27,36),(0x156c2e6d2d2071404be6228,27,46),(0x21e8f5e5c26b95b9e7155b8,27,60),(0x567e0102f4edc1c535013c,28,50),(0x3a8984ee6be51014ba2bf4a,29,46),(0x2103df8339d9b61a4638fe8,29,59),(0x16b19bc923ba483b491743a,29,60),(0xf04ee1b1f6967601c2ac0,31,39),(0xaf20c97a2e5609a323a4c,31,46),(0x1831704e12234311959238e,31,60),(0x222d39bc6ef559e7808b5b8,31,61),(0x36ad15b4038e6b047d53e8,32,39),(0x32b0260e472cffcfb0fc93a,32,43),(0xb9f488f6c59d4a323b97ba,32,51),(0x3417f0f3edbd3cff3a0c1fa,32,54),(0xb8102ed521c2d4049d4aa,33,39),(0xfb58c4984865b80dd6c660,33,58),(0x4610209774e686a195cb076,33,61),(0xd5c99983f0b80b8fc59a62,36,38),(0x28fdffea75c8ed126c45c02,36,39),(0xbc72bf31a14197508f8aaa,36,40),(0x2784375e76dc6253990e568,36,42),(0xf2929421a2c14ae652e3d,38,51),(0xf439da11c3b71e5bbf059,38,61),(0xba4961cafa2078356c608,39,39),(0x8703cbaf2b456d5f2c3ca9,39,53),(0x55318250ba07c3bb88349e,39,55),(0xb0f890cf6f212c3e8695f7,39,56),(0x1a7ffe53d271ff8970b2feb,39,60),(0x15b4a53c9ab9dd7da980bb,40,46),(0x1c40f162c78360799fd5b4,40,50),(0x7465bf65c4611c230d4d7d,40,60),(0x6033b4180d83d3b0bce326,40,61),(0x2552f2aa622658632d8526,41,51),(0x415c9c2af4d4dcd1a0ba3b,41,56),(0x16e83b3ef617a4086ec444,42,51),(0xf757f8b722908463c60cab,42,61),(0x1feade67dfc20227ce9f340,43,43),(0x56a8c80c8987ddfcb041189,47,47),(0x95ef432de0017a8b71a0cae,48,48),(0x4564ff182fc14b9ce5338e9,50,54),(0xf6c2aae7da4f06f42ccc13,53,53)]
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
theorem conclusion : AffineWireTree.Solves t6123 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6123

namespace W113Vega13.C00.N6125
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6125.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x1403756fe46252fca1ced4,0x102001010011,[.raw 2 0x37fddf5 10 0x13302013d020a020306]⟩,⟨2,0x5b05f6cc3eb99b88c480c,0x101001010021,[.raw 2 0x377ddfd 12 0x1330201340224020c020308]⟩,⟨2,0x727b153fda611c7c4b9e7c,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201340224020306]⟩,⟨2,0x3444d40b30b0ff5cedf0e,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x3ba4ac957c915e36d098ae,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,0x275d7ea94050997f5466b2,0x110101011002,[.raw 2 0x35ddd7f 16 0x13e020304013d01350133022402230a]⟩,⟨2,0x104cb3e197aa0ace65abd70,0x120101010001,[.raw 2 0x37dddfd 10 0x13e020134020c020306]⟩,⟨2,0x980ae8d6320e96c2298c8,0x120101011001,[.raw 2 0x37ddd7d 10 0x13e0203040134020c04]⟩,⟨2,0x226212ece8229ef9b52f12,0x1101001210001,[.raw 2 0x177ddfd 14 0x13b0223020c0601340224020306]⟩,⟨2,0x3bba51302edeba97479f6a,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d02013a0206020306]⟩,⟨2,0x6c6295d7ea02289e711d18,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d020304013a020604]⟩,⟨2,0x31a3b78941a89af0b55a28,0x1001210100110,[.raw 2 0x1f777d7 10 0x13d020104013e020304]⟩,⟨2,0xb64428b6112adf509c726,0x101001210001,[.raw 2 0x377ddfd 14 0x13b02230401340224020c020308]⟩,⟨2,0x5d56d8100283d3308858bc,0x100101210001,[.raw 2 0x37dddfd 14 0x13b02240223060134020c020306]⟩,⟨2,0xe2ea3bd665af292f12891c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x45e74de9e4faacd3e5ab90,0x101001010012,[.raw 2 0x377ddf7 16 0x13302013e013d01350224022302030c]⟩,⟨2,0x1062b092abfe410b5e624c,0x101001011012,[.raw 2 0x377dd77 16 0x133020304013e013d0135022402230a]⟩,⟨2,0xb9564c4db72f575bd4eca,0x1012110100100,[.raw 2 0x1dd77df 10 0x13d020a040133020304]⟩,⟨2,0x1661679218dee64bba7d28,0x101201011001,[.raw 2 0x377dd7d 12 0x13b02030401340224020c06]⟩,⟨2,0x2f9adce6c528a0487ecf34,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x5eb88e95fc8fb8c6fb6d22,0x1001010120110,[.raw 2 0x1f777d7 14 0x134012e012b020c08013e020304]⟩,⟨2,0x7ea042296103198872d4,0x10210100110,[.raw 2 0x3df77d7 12 0x134022404013b020c020306]⟩,⟨2,0x136dc42cd0d71a9c070e7e,0x110101000112,[.raw 2 0x35ddfd7 10 0x13a020604012d020304]⟩,⟨2,0x97875147350da66c943fba,0x110101001112,[.raw 2 0x35ddf57 10 0x13a0206020306012d02]⟩,⟨2,0x850675a504c4883fd7b446,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020136020c020306]⟩,⟨2,0x2219a26b370e757941637e,0x110020000111,[.raw 2 0x35fffd5 10 0x1300201390206020306]⟩,⟨2,0x434e38de996c4398bd03dc,0x110020001111,[.raw 2 0x35fff55 10 0x1300203040139020604]⟩,⟨2,0x7b8747aad2cacb07fce8d2,0x1100100111200,[.raw 2 0x17df57f 10 0x12b020c04013c020604]⟩,⟨2,0x25edad8b32081f21733b26,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x39ff2c5cd4de53ec59ecae,0x11011020011,[.raw 2 0x3d75ff5 14 0x13e0134012e020308012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6125.length) := [(0x8e3d613920e686303f6776,3,38),(0xd575355257498c5e71dece,3,40),(0x1d9d03e57f011fe8618222,13,53),(0x8d77e936681bbfc00a244e,16,56),(0x2a9c2f908b9266118433c2,17,47),(0x31c3e65608fa3f9996c2de,17,51),(0x133aa8ae9d02676d14dbe0c,18,32),(0x87005f6045c7a8e1d15478,18,46),(0x45b7d2726d7962a7bbe8,20,39),(0x49fa06d0c4dc51ac869ac4,21,35),(0xb5864148e4572c39bbf5e6,21,52),(0x1c41212fe7ad5095a1d553c,23,52),(0x2315dde8ccf139b20f3d8c,24,39),(0x18e8a55fdfc8886a728947c,24,47),(0x324386cbab95bb6dafbe28,25,25),(0xb6d9b3762aeacfd781aa70,25,45),(0xa977d5bcb66e8fb9ee1e76,25,52),(0xf450ab0d3ad31e977a0898,26,36),(0x140e88263042326b6851470,27,62),(0x184557850b940d283e5ddca,29,46),(0x123206124ead3baa716fc5c,29,62),(0x1a1ad2235f3060d3003c648,31,47),(0x1522b6a25d69696b13390be,31,48),(0xffaf5785df40c4f410d31a,31,51),(0x31953a3be9ee91c8c08338,32,32),(0x1d7545823cca2adabbcbf8,32,35),(0x17d49d298c579ec53a59b4,32,39),(0xaaf21bfe8feb64d80645a8,32,50),(0x142a0984b611993a82aafc0,32,54),(0x60979335ac07389ffec71a,32,56),(0x201729725e78acb01fdbc38,32,58),(0x44de055c36d12745b402690,33,36),(0x181cf8feee0c307f60832a,33,39),(0xc279e2389e3e41e736daa0,33,51),(0x3406247d5ed071bc35fd66,35,38),(0x2f871904353ff8e11f23e0,35,40),(0xf33bdcfd28f2230ecddc40,36,38),(0xeb93eddeca800a3915d47c,36,39),(0x2db8de54d03391da87b2d2,38,51),(0xe333c540cd3b12a48d3e2,38,58),(0x1daa4c701a8e33b6f5348c,38,62),(0x6e62d10c97cc5f0b886c6,39,39),(0x2017fd37b80bfba9ebd478,39,46),(0x155716b7a7d9d95a8fe2de,39,53),(0x13be987dcd5f5b6d71320b,39,56),(0xec1719afa1fa98722bdd00,39,60),(0x348a1cc31e80a0518bc42b,40,46),(0x76d4e1b336b340d975aaa,40,53),(0x3510fba997ee04e41a4749,40,62),(0x50c1a96941df9045eab07a,42,46),(0x1716fd963c7ff9e7c1abd2b,43,43),(0xa444300d5c621d2553f319,43,51),(0x126b51f634595a80b3375f0,45,45),(0x263f869e4cc65bb9f08a07c,46,58),(0x599c10de584f7509a6ae5d6,47,47),(0x4abf4bb22c1fc53164f8abc,48,48),(0x8f82b777371a93b7e674da,50,52),(0x1419a885e1881c2dd73ea08,50,57),(0x117c18ea236e23eb29b1c74,51,51),(0x1b38ccc35a8bdf135b2a0cc,52,61),(0x190fd849fd83fe19e96bd1e,53,53),(0x1e460be90f938470b677f8b,60,62)]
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
theorem conclusion : AffineWireTree.Solves t6125 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6125

namespace W113Vega13.C00.N6126
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6126.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,53566,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d02013a0206020306]⟩,⟨2,0x2e9f0,0x1001010101120,[.raw 2 0x1f7775f 8 0x13e020131022404]⟩,⟨2,9085,0x1002010101110,[.raw 2 0x1ff7757 8 0x13e02013b020a04]⟩,⟨2,81460,0x101001010021,[.raw 2 0x377ddfd 10 0x13302013e0224020a06]⟩,⟨2,5404,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201340224020306]⟩,⟨2,8287,0x1001010201110,[.raw 2 0x1f77f57 12 0x13e02013b02240223020a08]⟩,⟨2,78233,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,76421,0x110101001112,[.raw 2 0x35ddf57 10 0x13a0206020306012d02]⟩,⟨2,6784,0x1002110101100,[.raw 2 0x1fd775f 8 0x13d020304013102]⟩,⟨2,0x1c71c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,12643,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,80510,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020136020c020306]⟩,⟨2,54363,0x1210010000111,[.raw 2 0x1df7fd5 10 0x130020c040136020304]⟩,⟨2,0x1bd26,0x102001010011,[.raw 2 0x37fddf5 10 0x13302013d020a020306]⟩,⟨2,74047,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,33396,0x11011000211,[.raw 2 0x3d75ff5 10 0x13c020604012b020c04]⟩,⟨2,4377,0x110101210001,[.raw 2 0x35dddfd 12 0x13b02240223020a08013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6126.length) := [(5363,0,0),(10318,0,1),(10060,0,2),(10338,0,3),(10865,0,4),(10144,0,5),(10177,0,6),(10339,0,7),(10489,0,8),(10415,0,9),(10905,0,10),(10611,0,11),(10389,0,12),(5411,1,1),(11166,1,2),(10576,1,3),(9855,1,4),(10896,1,5),(0x1872d,1,6),(10847,1,7),(9917,1,8),(9985,1,9),(9805,1,10),(10147,1,11),(10492,1,12),(5909,2,2),(10743,2,3),(9397,2,4),(11116,2,5),(11657,2,6),(11099,2,7),(9303,2,8),(9371,2,9),(9257,2,10),(10519,2,11),(10524,2,12),(0x369e1e,3,3),(10376,3,4),(10685,3,5),(0xce4fe,3,6),(10577,3,7),(10056,3,8),(10037,3,9),(10024,3,10),(10552,3,11),(21543,3,12),(0xc9f22,3,31),(56935,3,32),(0x538df6,3,35),(60804,3,38),(0xafd31,3,48),(0x71b32,3,53),(0x35bd91,3,61),(0xa849a,3,62),(5630,4,4),(10081,4,5),(9548,4,6),(10122,4,7),(11080,4,8),(11000,4,9),(11514,4,10),(10416,4,11),(10434,4,12),(5029,5,5),(11136,5,6),(10524,5,7),(9825,5,8),(9826,5,9),(10112,5,10),(11430,5,11),(10482,5,12),(5750,6,6),(11020,6,7),(9505,6,8),(9468,6,9),(9670,6,10),(10420,6,11),(10466,6,12),(0x26fc6,6,16),(0x735fa,6,29),(96438,6,39),(77699,6,47),(0x63481,6,62),(5318,7,7),(9797,7,8),(9792,7,9),(10018,7,10),(10750,7,11),(10374,7,12),(5867,8,8),(11725,8,9),(11045,8,10),(10381,8,11),(10437,8,12),(5866,9,9),(11030,9,10),(10386,9,11),(10438,9,12),(5573,10,10),(10366,10,11),(10425,10,12),(36564,10,40),(48465,10,50),(0x13a1db,10,59),(0x69038,10,61),(4688,11,11),(10459,11,12),(5208,12,12),(40255,12,23),(0x85e4a,12,25),(0x57ede,12,31),(0x590ba,12,46),(0xb842a,12,51),(0x16dc23,12,53),(0x742be,12,62),(0x309c2,14,36),(0xd10d8,17,36),(0x463c5,24,35),(0x1db6c,27,36),(13464,28,36),(4108,29,32),(3567,29,40),(0x957c4,31,36),(17415,32,32),(0x4df09,32,35),(0x2292a,32,36),(12993,32,39),(8055,32,40),(0x25eff,32,51),(0x24722,32,58),(36804,35,38),(0xcb71f,35,53),(0x11396b,35,61),(0x13abd2,35,62),(81436,36,38),(61318,36,39),(3433,36,42),(0x197287,36,48),(0x2b02b7,36,53),(0xad7a0,36,58),(0x138747,36,61),(8485,38,58),(12160,39,53),(50715,39,55),(17178,39,56),(24774,39,60),(57565,40,46),(0x108e69,44,46),(0x122de3,44,60),(99438,45,46),(0xefc27,46,58),(0x5ef3f,48,48),(93705,48,56),(0x3feb4,49,59),(0x36ee9,50,57),(0x77705,52,61),(29132,55,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3892,![4,-10,0,2,-1,33,-7,9,3,3,-2,-40,0]),(260,![9,-20,-40,-11,28,-18,-35,-18,34,34,28,-4,0]),(647,![34,-12,-13,7,38,6,-5,10,-40,-40,31,7,0]),(1323,![2,2,20,40,-25,-9,-16,6,4,4,37,-2,0])]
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
theorem conclusion : AffineWireTree.Solves t6126 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6126

namespace W113Vega13.C00.N6130
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6130.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x30b16,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,89225,0x110101000112,[.raw 2 0x35ddfd7 12 0x13a02060401370135012d06]⟩,⟨2,50656,0x110101001112,[.raw 2 0x35ddf57 12 0x13a01370135020608012d02]⟩,⟨2,28222,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x29dde,0x101001010021,[.raw 2 0x377ddfd 14 0x133020137013501340224020c0a]⟩,⟨2,0x1c482,0x1011010200110,[.raw 2 0x1d77fd7 10 0x134020c040137020004]⟩,⟨2,79566,0x100101011201,[.raw 2 0x37ddd7d 8 0x138020134020c04]⟩,⟨2,26273,0x1001010111002,[.raw 2 0x1f7757f 12 0x1370135012d06013a020604]⟩,⟨2,39664,0x1001010110002,[.raw 2 0x1f775ff 12 0x12d02013a01370135020608]⟩,⟨2,24711,0x1011010101120,[.raw 2 0x1d7775f 14 0x13701350134020c080133022404]⟩,⟨2,0x24685,0x210010000111,[.raw 2 0x3df7fd5 12 0x13002013701360135020c08]⟩,⟨2,9470,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,6319,0x1211010000111,[.raw 2 0x1d77fd5 30 0x4b3a19354b304b2f192d012802270226141814160a0e0a0d019619013702]⟩,⟨2,9995,0x110010000112,[.raw 2 0x35f7fd7 10 0x1300201370135013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6130.length) := [(6441,0,0),(12892,0,1),(12645,0,2),(12815,0,3),(13110,0,4),(13018,0,5),(12337,0,6),(12304,0,7),(12150,0,8),(12566,0,9),(12484,0,10),(12964,0,11),(13239,0,12),(6210,1,1),(12455,1,2),(12845,1,3),(13090,1,4),(12366,1,5),(13009,1,6),(12850,1,7),(12634,1,8),(12834,1,9),(13108,1,10),(12844,1,11),(12817,1,12),(6316,2,2),(12712,2,3),(12531,2,4),(12581,2,5),(12966,2,6),(13142,2,7),(13068,2,8),(12708,2,9),(13168,2,10),(12635,2,11),(12447,2,12),(6532,3,3),(13029,3,4),(12385,3,5),(12934,3,6),(12472,3,7),(12223,3,8),(12987,3,9),(12446,3,10),(13115,3,11),(0xd4529,3,12),(1651,3,40),(0x77884,3,53),(0x540aa,3,55),(6924,4,4),(12898,4,5),(12146,4,6),(11460,4,7),(11362,4,8),(12651,4,9),(12232,4,10),(13399,4,11),(14055,4,12),(6610,5,5),(11911,5,6),(12635,5,7),(12764,5,8),(11586,5,9),(14189,5,10),(12814,5,11),(12836,5,12),(6999,6,6),(13205,6,7),(13316,6,8),(14090,6,9),(11383,6,10),(12369,6,11),(12018,6,12),(0x15ae4d,6,36),(0xba5f2,6,48),(6902,7,7),(13762,7,8),(13016,7,9),(12305,7,10),(12130,7,11),(11455,7,12),(7222,8,8),(13127,8,9),(12541,8,10),(11706,8,11),(11493,8,12),(7093,9,9),(11617,9,10),(12502,9,11),(12395,9,12),(6466,10,10),(12712,10,11),(13014,10,12),(56855,10,51),(0x147344,10,53),(6676,11,11),(13347,11,12),(7080,12,12),(0x504e2,12,55),(0x17cd48,12,56),(0x2ef51,12,58),(38324,13,51),(0x933c3,14,36),(0x1d11a,14,48),(98431,17,57),(0x35db0,18,55),(5507,20,57),(0x1a4ac,21,24),(0x1967d,22,24),(69585,24,44),(0x35cbf,24,55),(0x35144,24,57),(34933,24,58),(82110,25,57),(0x1c56d,26,57),(78905,27,57),(25020,29,29),(637,29,32),(40937,29,46),(0x1d26d,29,56),(38533,30,57),(0x2ede5,32,36),(6299,32,39),(0x6b95e,32,44),(13069,32,46),(0x15c03e,32,55),(0x4e2b0,32,58),(0x37bad,34,53),(0xb3ac7,35,45),(0x70c42,35,53),(92705,36,39),(0x12edc2,36,44),(0x10a265,36,48),(0x115192,36,56),(0x8681d,36,58),(36595,38,58),(8026,39,52),(21691,39,53),(22408,39,57),(71957,40,46),(2719,40,51),(33148,40,53),(8411,40,56),(0x2e05f,44,46),(0x2e8353,45,55),(0x69553,45,58),(0x8f625,46,48),(0x285a7,46,49),(0xf7b19,46,51),(0x4045b,48,48),(0x1245eb,48,53),(0x3bc20,48,58),(0x517b7,49,51),(0x379d2,49,53),(0x96d54,51,57),(0x52195,52,52),(0x3e30f,52,57),(0x14a116,53,55),(0x98e56,55,56),(0x75a1e,55,58),(0x5ed12,56,58),(0x72108,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(314,![14,2,-7,6,34,15,-31,-34,-40,-24,16,22,38]),(19639,![1,-2,-2,0,2,-3,2,1,1,0,4,0,0]),(684,![14,-24,-18,0,19,-26,15,12,6,-1,40,4,-4]),(297,![3,6,-6,19,23,-34,32,-13,-20,40,-36,12,14]),(525,![5,6,10,25,-14,-8,-2,30,-40,-19,-2,34,-37])]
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
theorem conclusion : AffineWireTree.Solves t6130 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6130

namespace W113Vega13.C00.N6132
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6132.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,45230,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2b4bd,0x1001010101120,[.raw 2 0x1f7775f 8 0x13b020131022404]⟩,⟨2,52937,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,83860,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,38037,0x1011010200110,[.raw 2 0x1d77fd7 10 0x134020c040137020004]⟩,⟨2,78829,0x110101010021,[.raw 2 0x35dddfd 8 0x131022404013b02]⟩,⟨2,13595,0x100101011021,[.raw 2 0x37ddd7d 12 0x13302240203060134020c04]⟩,⟨2,60494,0x101001010021,[.raw 2 0x377ddfd 17 0x13302013a01390135013404240222020d]⟩,⟨2,40610,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,60175,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d02373905385a3732340f320f30012a0a21021f021d12165517]⟩,⟨2,2865,0x110101201110,[.raw 2 0x35ddf57 27 0x373905385a3732340f320f30012a0a21021f021d12165517012d02]⟩,⟨2,25946,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020136020c020306]⟩,⟨2,0x2b4c5,0x110020000111,[.raw 2 0x35fffd5 26 0x13002323a6437642e0127042632240a1d0a1832172814029315]⟩,⟨2,35420,0x1210010000111,[.raw 2 0x1df7fd5 10 0x130020c040136020304]⟩,⟨2,9466,0x100101011201,[.raw 2 0x37ddd7d 8 0x138020134020c04]⟩,⟨2,89171,0x100101211001,[.raw 2 0x37ddd7d 10 0x1370200040134020c04]⟩,⟨2,4529,0x1011010200111,[.raw 2 0x1d77fd5 21 0x5340a320a30052f041602150214020f1411013702]⟩,⟨2,4146,0x1211010000111,[.raw 2 0x1d77fd5 10 0x130020c020906013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6132.length) := [(11387,0,0),(21738,0,1),(21449,0,2),(21546,0,3),(22463,0,4),(21278,0,5),(22355,0,6),(21860,0,7),(21788,0,8),(21875,0,9),(21975,0,10),(22680,0,11),(22370,0,12),(11231,1,1),(22183,1,2),(22072,1,3),(22047,1,4),(21930,1,5),(22299,1,6),(22324,1,7),(21650,1,8),(21681,1,9),(21147,1,10),(21788,1,11),(21892,1,12),(11123,2,2),(21939,2,3),(21852,2,4),(22300,2,5),(22062,2,6),(22025,2,7),(21913,2,8),(21947,2,9),(21768,2,10),(21869,2,11),(21509,2,12),(0x9ae6c,2,57),(10785,3,3),(22201,3,4),(22013,3,5),(22617,3,6),(21912,3,7),(21712,3,8),(21670,3,9),(21501,3,10),(22542,3,11),(21450,3,12),(0x5e498,3,48),(0x553c0,3,58),(10971,4,4),(21674,4,5),(21778,4,6),(22123,4,7),(22103,4,8),(22163,4,9),(22124,4,10),(21825,4,11),(22539,4,12),(11291,5,5),(21789,5,6),(21885,5,7),(22190,5,8),(22144,5,9),(22343,5,10),(21696,5,11),(21381,5,12),(10783,6,6),(22357,6,7),(22245,6,8),(22182,6,9),(21942,6,10),(21267,6,11),(22677,6,12),(11052,7,7),(21708,7,8),(21604,7,9),(21241,7,10),(22058,7,11),(21862,7,12),(10944,8,8),(21891,8,9),(22104,8,10),(22564,8,11),(21724,8,12),(10893,9,9),(22079,9,10),(22525,9,11),(21636,9,12),(11454,10,10),(22853,10,11),(21617,10,12),(25697,10,39),(0x21458,10,56),(10721,11,11),(22774,11,12),(10991,12,12),(0x28e88d,12,51),(0xfd730,12,52),(0x199020,12,53),(0xbe8a5,12,56),(0xb917d,14,36),(0x88893,15,36),(21483,15,57),(0x2b16b,21,36),(23785,21,58),(0x7de99,22,58),(3576,24,29),(0xd5bff,24,35),(0x80346,24,36),(0x2d742,24,57),(0x227ca,26,57),(0x26680,27,36),(0x22bc0,29,29),(1236,29,38),(0x577ba,29,46),(3478,30,57),(5623,32,39),(3470,32,40),(22512,32,44),(0x5392a,32,55),(62552,32,57),(0x46c0a,33,36),(0x55d5a,33,45),(0x20b2a,33,57),(0xb1aff,35,48),(62509,35,58),(63200,36,38),(0xd139e,36,46),(0x8772b,36,48),(0xd343d,36,50),(0x255b7,36,52),(17809,38,51),(1289,39,52),(42719,39,53),(43379,40,46),(33429,40,48),(35,40,51),(2868,44,46),(46385,45,51),(0x9a4f6,45,53),(0x1b86c,46,46),(0x3de85,46,51),(3111,46,56),(0x305eb,46,57),(0x5b64b,48,48),(0x8c5cf,48,49),(0x9e0bf,48,51),(0x1d3ab5,48,53),(0xae888,48,56),(0x96469,48,57),(0x98960,49,56),(13109,50,52),(0x10035e,50,58),(0x75b50,52,52),(0x65ed9,52,57),(0x154362,53,55),(0xcad8d,53,58),(0x11e1c4,55,56),(0x22266,56,58),(0xa68e8,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(694,![19,-4,11,14,-11,40,-27,-27,-26,-26,-25,21,31]),(797,![40,-22,-24,-11,15,-25,-2,-14,6,6,27,26,23]),(347,![17,24,-7,7,10,-30,18,22,-11,-11,-40,-6,23]),(1215,![15,6,6,30,-14,-2,-33,13,18,18,17,-40,28])]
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
theorem conclusion : AffineWireTree.Solves t6132 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6132

namespace W113Vega13.C00.N6133
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6133.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x3a3bf90c44da6bf434b48,0x120101011001,[.raw 2 0x37ddd7d 10 0x13b0203040134020c04]⟩,⟨2,0xb94a7688e2e23bdb70578,0x120101010001,[.raw 2 0x37dddfd 15 0x13b02013a0139013501340222020b]⟩,⟨2,0x1369806ba1989d6b56b0c,0x100101211001,[.raw 2 0x37ddd7d 27 0x53b05381937053305320a300a2402170616021219150134020c04]⟩,⟨2,0x1a528899f321787924f0a,0x1100101011021,[.raw 2 0x17ddd7d 10 0x12f0224020306013402]⟩,⟨2,0x3aeb9b9c86c6f71f2c246,0x101001020011,[.raw 2 0x377dff5 18 0x13302013b013a01350134012b0224020c0e]⟩,⟨2,0x3f10a723c4005aac60a96,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201340224020306]⟩,⟨2,0x20f223478271610cb14fc,0x110101021110,[.raw 2 0x35ddf57 16 0x13b01390134012e012b02030c012d02]⟩,⟨2,0x3447371d329a73e41df2,0x1001010121001,[.raw 2 0x1f7777d 16 0x12d020304013b01390134012e012b0a]⟩,⟨2,0x9d262f0166e673afe6c08,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xabf8a53d0505d31ee9ec,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0xe3202f09e7ba6cce622e,0x110101020110,[.raw 2 0x35ddfd7 16 0x13b01390134012e012b0a012d020304]⟩,⟨2,0x1820902d867c102577b7c,0x1001010120001,[.raw 2 0x1f777fd 16 0x12d02013b01390134012e012b02030c]⟩,⟨2,0xc6a7d7cdf3b7d9f93b04,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d02053b233905383c3723340533012a0a2408210e163c15]⟩,⟨2,0x3ab4bb633c152a8e4651a,0x2001010110001,[.raw 2 0x3f775fd 6 0x12d02013902]⟩,⟨2,0x70b8e645e2e83c6c1206,0x1021010101110,[.raw 2 0x1f77757 15 0x13a0139013501340222020b013b02]⟩,⟨2,0x6b5b64862afbfde5231c,0x1021010100110,[.raw 2 0x1f777d7 10 0x134020c04013b020304]⟩,⟨2,0xe443817fadb3ec56f3e8,0x1110101001210,[.raw 2 0x15ddf77 10 0x1390201380134012d06]⟩,⟨2,0x37cb60183ab4eec00807e,0x1001010121110,[.raw 2 0x1f77757 19 0x13a01350134012e022b020c0201020f013b02]⟩,⟨2,0x379dc416006c1e8f1e0e0,0x1011010200110,[.raw 2 0x1d77fd7 27 0x134020c04053b05381937053305320a300a240217061602121915]⟩,⟨2,0x907d3b524045bcdf2adc4,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020136020c020306]⟩,⟨2,0x104099a79b731071d4d38,0x110020000111,[.raw 2 0x35fffd5 24 0x13002193b193a7d377d2e012704260a1832173214029313]⟩,⟨2,0x217ed8ad983d45d2cf152,0x1100100121100,[.raw 2 0x17df75f 14 0x12b020c04013b0134012e020308]⟩,⟨2,0xa7d06a87ca06d48850d0,0x100101121000,[.raw 2 0x37dd77f 16 0x13702013b01350134012e012b020c0c]⟩,⟨2,0x25e84befb71d1ea129512,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13502013702]⟩,⟨2,0x18b8e6c66007db03a8f56,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x69cf56eb2477123bd7aa,0x1001101210001,[.raw 2 0x1f5ddfd 19 0x13202013a013901370134023002220203020f]⟩,⟨2,0x719a57447200605a8f50,0x1110101001120,[.raw 2 0x15ddf5f 14 0x1390201340133012d022402030a]⟩,⟨2,0x100cfc6a3f50eb2646d1e,0x1010110201,[.raw 2 0x3f775fd 10 0x1380134012d06013902]⟩,⟨2,0x1b523eba17b77afc616fa,0x110120000111,[.raw 2 0x35dffd5 19 0xa300a24011d011b0118011401120a0f013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6133.length) := [(0x31e89ee30e0b9795a202,3,38),(0x19eca6068afaa38314118,13,51),(0x14d9e77340018e5408874e,13,53),(0x10b28bf806f23f4d26e07c,13,56),(0x1d2058159e397c3357616,14,48),(0x49c9e7114cebf8bad83e0,15,22),(0x44f1385bfe066dbcd4dd4,16,48),(0x13c23cae804d75ade2f0a2,16,56),(0xaaabc21dc6dadd04134e8,17,43),(0x4143974a015604e540478,17,55),(0x166ef3045fcffb8f682cc,17,57),(0x3b475c613729410471314,18,24),(0x1c866984764c069021072,19,47),(0x990b6dfe756b85e242cfc,19,57),(0x1c0286ae7fcdcbf83a290,22,24),(0x83d24b368c0af164e4b0,22,38),(0x547891720b8f90e8166e0,23,51),(0xb5fdccb5fd33811cedd78,23,58),(0x176cb485b5446131dcb4e,24,39),(0x41bafbeb8b763e210116,24,42),(0x472f0aab645fd76e4a070,26,48),(0xa9bd5c15856f65efc0f3a,27,46),(0xba8f6d0f3868a9c5342c,27,58),(0x7a18cae81d2a3936d63ce,28,55),(0x22bd9f962f844bd3b2758,28,59),(0x2e634e977353e9f71febc,29,29),(0x23b7566763bd312a6db40,29,57),(0x455ea85a8f4348823c462,29,58),(0x83b025782f3f04ff94fe0,29,59),(0x18e53aea4411dafba3d7ee,31,48),(0x96f1bd3c91cb534f9ae2,31,52),(0x10884afb4defa96c9abb4,32,32),(0x2eb7bcea72efe414da802,32,43),(0x834c9cf043db54e8f29fe,32,55),(0x8f091647f88262689ac0e,33,51),(0x5e275c802edbd0015dcd0,33,55),(0xb39571ee76ccbae103fc8,33,57),(0xab6533330211e6ab428ca,36,38),(0x11ffff8f5a478dd7e589c,36,39),(0x500575ee2c71a45ce8302,36,41),(0x14a0a6b9eb521ab0caee0,36,42),(0x229355bed2106cb3d0f3f,38,51),(0x2cdfb23953d1fcf709d69,38,55),(0x2c7fc1d0d1aa6822a5722,38,59),(0x51a6d9d6e650bd25fa524,39,52),(0x4512d67750bb5ad9d6881,39,53),(0x33f74d9fb03b07dad92ac,39,57),(0x175287af06693643872c9,39,59),(0xfd514ca3ed2036f3a380,40,45),(0x115f35b9d17f889732386,40,52),(0x23b5a8d017ebe2d8dc7fb,40,53),(0x600205e829cc2f4aa4a5,40,58),(0x19e7ef5db2508af75b0d0,40,59),(0x3ae43197a0a9025930038,41,51),(0xf6b0dbee51a6bc63f1d3,41,53),(0x585a42b49d5f0ecc1c35,41,59),(0x15fc4cb7e1b41eb34a78,42,43),(0xe212d314ac26931bd22e,42,48),(0x432c27ff5f1186b241aa6,42,52),(0x1a091f7f6fcacad709a8a,42,55),(0x21660c17fdebbbb806749,42,57),(0x2b6e33441fa259dd0d9da,42,58),(0x114b47105cd02e88b0fc79,47,47)]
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
theorem conclusion : AffineWireTree.Solves t6133 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6133

namespace W113Vega13.C00.N6135
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6135
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6135.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,76011,0x1001010100120,[.raw 2 0x1f777df 12 0x13a02013701350131022408]⟩,⟨2,14244,0x1001010100210,[.raw 2 0x1f777f7 8 0x13a020138020a04]⟩,⟨2,18052,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x1d593,0x1001010101120,[.raw 2 0x1f7775f 12 0x13a01370135060131022404]⟩,⟨2,47104,0x1011010200110,[.raw 2 0x1d77fd7 10 0x134020c040137020004]⟩,⟨2,0x20b71,0x110101011201,[.raw 2 0x35ddd7d 8 0x138020a04013a02]⟩,⟨2,0x356e0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1a70c,0x101001010021,[.raw 2 0x377ddfd 14 0x133020137013501340224020c0a]⟩,⟨2,32422,0x1101001010021,[.raw 2 0x177ddfd 12 0x12f02013701350134022408]⟩,⟨2,3580,0x100101211001,[.raw 2 0x37ddd7d 10 0x1370200040134020c04]⟩,⟨2,4048,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,89182,0x210010000111,[.raw 2 0x3df7fd5 12 0x13002013701360135020c08]⟩,⟨2,9584,0x210010001111,[.raw 2 0x3df7f55 12 0x13701350130060136020c04]⟩,⟨2,0x18790,0x1210010000111,[.raw 2 0x1df7fd5 12 0x130020c0401370136013506]⟩,⟨2,24172,0x110010000112,[.raw 2 0x35f7fd7 10 0x1300201370135013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6135.length) := [(2237,0,0),(3347,0,1),(3492,0,2),(4455,0,3),(4271,0,4),(3991,0,5),(4189,0,6),(4468,0,7),(3986,0,8),(4057,0,9),(4336,0,10),(4073,0,11),(3871,0,12),(2110,1,1),(4309,1,2),(4112,1,3),(3840,1,4),(4132,1,5),(4124,1,6),(3765,1,7),(4193,1,8),(4142,1,9),(4166,1,10),(4030,1,11),(3750,1,12),(2325,2,2),(3481,2,3),(4055,2,4),(3745,2,5),(5023,2,6),(4328,2,7),(3994,2,8),(3993,2,9),(4063,2,10),(3375,2,11),(3770,2,12),(1242,3,3),(4226,3,4),(3920,3,5),(4144,3,6),(4681,3,7),(4413,3,8),(4398,3,9),(4165,3,10),(2894,3,11),(0x27481b,3,12),(2044,4,4),(3820,4,5),(4233,4,6),(4354,4,7),(3613,4,8),(3679,4,9),(4120,4,10),(4387,4,11),(3976,4,12),(2302,5,5),(3290,5,6),(3407,5,7),(4639,5,8),(4610,5,9),(3881,5,10),(3374,5,11),(4201,5,12),(2560,6,6),(4412,6,7),(2747,6,8),(2732,6,9),(3652,6,10),(4960,6,11),(4028,6,12),(0x46034,6,43),(0x52319,6,48),(1894,7,7),(3343,7,8),(3327,7,9),(3954,7,10),(5054,7,11),(4013,7,12),(1942,8,8),(3902,8,9),(3455,8,10),(4696,8,11),(4507,8,12),(1941,9,9),(3459,9,10),(4663,9,11),(4500,9,12),(1514,10,10),(4725,10,11),(4716,10,12),(0x663d8,10,18),(24427,10,23),(1296,10,39),(4271,10,40),(0xa0425,10,44),(0x71f43,10,53),(0x2f19ac,10,56),(1407,11,11),(3540,11,12),(0x94d88,11,36),(1785,12,12),(0x50945,12,32),(8264,12,33),(80912,12,36),(0x97288,12,47),(0x1f715d,12,56),(0x1cc127,12,58),(0x682e4,14,36),(0x700e1,15,36),(28726,21,32),(0x2a491,22,24),(76879,22,32),(1424,24,25),(0xb049e,24,35),(15211,24,36),(87765,24,44),(0x630ef,26,36),(0x5a0c4,29,46),(0x983a0,31,36),(0xbb4da,32,44),(0x675ba,32,55),(7255,35,39),(0x113d56,35,53),(0x20ce0,36,38),(7249,36,39),(50674,36,42),(0x198ac1,36,46),(0x178633,36,53),(3834,36,57),(5334,38,53),(32420,39,52),(39985,39,53),(9941,39,58),(80575,40,46),(28771,40,49),(58061,40,53),(0x1a505a,43,55),(0x237bc,44,46),(0x35fe9,44,48),(0x6c966,45,55),(0xb5f40,46,48),(0xffbfa,46,51),(0x14259e,46,53),(0x57622,46,56),(0x1b294,47,48),(0x7228c,48,48),(36505,48,51),(0x17135a,48,53),(0x304ae,48,56),(0xbc784,50,55),(0xf18a3,53,53),(0x22a43d,53,55),(0x102663,53,58),(0x14c627,55,56),(0x64040,55,57),(0xa3843,55,58),(0x24eae,57,57),(0x2038d,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(675,![8,-21,24,-1,-10,40,5,11,-24,-24,-6,-19,0]),(548,![20,0,12,-4,19,-40,37,17,-30,-30,-4,26,0]),(285,![40,-26,-30,4,9,5,-23,3,-2,-2,12,11,0]),(499,![10,4,-10,-40,6,-5,8,18,7,7,3,-28,0]),(1692,![1,15,-7,0,16,-40,18,-10,12,12,0,7,1]),(221,![26,4,12,0,7,-13,-7,-6,-36,-36,-28,40,20]),(21779,![3,-2,-1,0,1,0,-1,-2,0,0,4,1,-2]),(334,![31,-19,-6,0,7,-3,-9,-15,-3,-3,40,12,-24])]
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
theorem conclusion : AffineWireTree.Solves t6135 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6135

namespace W113Vega13.C00.N6136
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6136.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2fc2197857818,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x47aaebf659bb2,0x101001010021,[.raw 2 0x377ddfd 14 0x133020137013501340224020c0a]⟩,⟨2,0x19741080424f0,0x120101011001,[.raw 2 0x37ddd7d 8 0x13a020134020c04]⟩,⟨2,0xfc553963b4fc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x14892afa6d9bc,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x5d8ccea4154c,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x3ed0254fcf2e6,0x100101211001,[.raw 2 0x37ddd7d 31 0xa3a05390a38323705330f3214301424021f02190a16061237190134020c04]⟩,⟨2,0x42038947d852,0x1101001010021,[.raw 2 0x177ddfd 12 0x12f02013701350134022408]⟩,⟨2,0x134f8a4eb0280,0x1100101010021,[.raw 2 0x17dddfd 12 0x12f02240401370135013406]⟩,⟨2,0x1b5917d9c3ab8,0x1021010100110,[.raw 2 0x1f777d7 8 0x134020c04013a02]⟩,⟨2,0x4713a91ef4070,0x210010000111,[.raw 2 0x3df7fd5 12 0x13002013701360135020c08]⟩,⟨2,0x131991165785e,0x1001010120110,[.raw 2 0x1f777d7 12 0x134012e012b020c08013a02]⟩,⟨2,0x114e2d7b15678,0x1011010200111,[.raw 2 0x1d77fd5 21 0x5340a320a30052f041602150214020f1411013702]⟩,⟨2,0x98bd6bf63c4c,0x1211010000111,[.raw 2 0x1d77fd5 12 0x13601350130020c08013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6136.length) := [(0xbe726dc7920d4,6,32),(0x8c89393cd1bf6,6,48),(0xfe04f24a4986e,10,57),(0x40f4ab4cd9f76,12,51),(0x133263294ece20,12,55),(0x3434a52977ed86,12,56),(0xa7f202d423728,13,36),(0xba7a873fb2c18,13,53),(0x2fcc0edfb03d0,13,58),(0x34c5d26b0e3fc,14,32),(0xd95725c171ee0,14,36),(0x1b10e367a02b4,15,55),(0x7f01d976a9e04,16,53),(0x471640579fee4,17,55),(0x3762891f91798,18,36),(0x2beddf522df0,18,46),(0x94075aac9002c,19,36),(0x4cb7a591ed2ac,20,51),(0x17f9c329dc48a,20,53),(0xf5842a16b954,21,51),(0x13ab5aa514730,24,35),(0xc948b47ad188,24,46),(0x3690afc8480f0,24,53),(0x244a16920188a,24,55),(0xb45f07d5ad20,24,58),(0x35bc914bae294,25,36),(0x2d6ec70ddb108,26,36),(0xfdfe9aa980868,27,46),(0x46671696cb89a,29,46),(0x6476172e0879e,29,55),(0xbebe2f0e113e,29,58),(0x83c25bdbe7ce8,30,36),(0x1f02b143e4b18,31,36),(0x1934829fe2e86,31,48),(0x154ff77bbbefe,31,52),(0x2afd44626c4a,32,39),(0x3f31ab8064a40,32,50),(0x3a449031e0a48,32,51),(0x1e63104c23ef0,32,55),(0x29a7775ed0a2e,32,57),(0x8e3acc3bf68,33,39),(0x6b4c409eac3e6,33,55),(0x1f64277245c3f2,35,45),(0x6d69061ef747c,35,48),(0xf4814e944804a,35,56),(0x177f5dca33bfda,35,57),(0x3047b4f12afa8,36,38),(0x9e90d7591206,36,39),(0x90d152537a96,36,42),(0xe23f05d8591f,38,51),(0x143257bc43bde,39,52),(0xfbdba01c916b,39,53),(0x28dde256e4a4,39,56),(0x66e9562d7697,40,46),(0x52e54e33d990e,43,55),(0x1d6414346706e6,45,46),(0x69d84dcd9d3bb,46,47),(0x14ffd4d982f4e8,46,48),(0x12ae46644ba32d,46,51),(0x930e72cea1913,46,53),(0x1618279220b407,47,47),(0x11169557750ae9,47,53),(0x1b0a17ab607c54,47,55),(0x49d70d30e72fd,47,56),(0x19641ea36982e3,48,48),(0x119ade66f4e2d2,48,55),(0x165ad42df81d9a,48,56),(0x14d3f9b21cc822,48,58),(0x747c2471f9df4,50,51),(0x14142841332f7,50,52),(0x18b7bd329dcc8,51,53),(0x132f04c491f086,51,58),(0x74db5fb1e4fb9,52,56),(0x207a55a66cfbb,52,57),(0x21b2ceb3400fbe,55,56),(0x130d838e9c81eb,57,58),(0x1bf6b2cf1c88a8,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6136 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6136

namespace W113Vega13.C00.N6138
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6138.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,99976,0x210010000111,[.raw 2 0x3df7fd5 31 0x1300219380196371935642f042801270a1d0a181e140a123211320c029319]⟩,⟨2,0x2a8fb,0x110020000111,[.raw 2 0x35fffd5 28 0x13002323864373235642e03270226322414200a1d1e18321701e117]⟩,⟨2,0x41db4,0x1011010200111,[.raw 2 0x1d77fd5 19 0x3739053805323c30022916161614730f013702]⟩,⟨2,0x35dd0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,516,0x101001010021,[.raw 2 0x377ddfd 29 0x1330205391e380a372d3505340a2e0f2b012778240a230820041a3719]⟩,⟨2,51502,0x1011011200011,[.raw 2 0x1d75ff5 10 0x1380206020006012b02]⟩,⟨2,30882,0x101001020011,[.raw 2 0x377dff5 21 0x1330205380a35052e052d142406200218020f0f11]⟩,⟨2,0x24d8b,0x100101010021,[.raw 2 0x37dddfd 31 0x13302240405391e380a372d3505340a2e0f2b01270a240a230820041a3719]⟩,⟨2,1499,0x100101011021,[.raw 2 0x37ddd7d 14 0x137013501330224080134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6138.length) := [(2311,0,0),(5842,0,1),(7538,0,2),(5770,0,3),(5907,0,4),(4774,0,5),(7162,0,6),(5715,0,7),(5601,0,8),(5585,0,9),(5339,0,10),(6010,0,11),(6046,0,12),(0x1cc725,0,53),(0x178612,0,56),(2975,1,1),(4086,1,2),(5376,1,3),(5345,1,4),(6064,1,5),(5036,1,6),(6039,1,7),(6129,1,8),(6035,1,9),(6199,1,10),(5486,1,11),(5366,1,12),(3145,2,2),(6777,2,3),(6695,2,4),(6023,2,5),(5539,2,6),(5289,2,7),(4848,2,8),(4819,2,9),(5491,2,10),(6139,2,11),(5860,2,12),(2944,3,3),(6100,3,4),(5477,3,5),(6542,3,6),(5784,3,7),(5649,3,8),(5622,3,9),(5694,3,10),(5354,3,11),(5329,3,12),(3005,4,4),(5523,4,5),(6166,4,6),(5577,4,7),(5377,4,8),(5409,4,9),(5350,4,10),(5914,4,11),(5928,4,12),(2581,5,5),(6450,5,6),(6043,5,7),(5945,5,8),(5962,5,9),(5854,5,10),(5697,5,11),(5748,5,12),(1935,6,6),(4453,6,7),(4820,6,8),(4842,6,9),(4980,6,10),(7008,6,11),(7050,6,12),(2468,7,7),(5490,7,8),(5517,7,9),(5324,7,10),(6584,7,11),(6753,7,12),(2866,8,8),(5753,8,9),(5630,8,10),(6170,8,11),(6275,8,12),(2876,9,9),(5649,9,10),(6211,9,11),(6290,9,12),(2571,10,10),(6488,10,11),(6589,10,12),(1977,11,11),(3795,11,12),(1827,12,12),(0xb0806,12,51),(0x9b775,12,52),(0x4ac32,12,53),(0x3ffab,13,48),(81734,15,48),(31912,16,51),(6446,18,51),(0x1a490,18,53),(0x52027,19,51),(82723,21,32),(14703,21,33),(0x1bbc1,21,46),(0x55e7f,22,53),(0x29397,23,46),(64403,24,48),(0x53130,24,55),(0x2bbc5,24,56),(26861,25,32),(0x679bb,25,53),(0x3aced,26,36),(3322,26,48),(0x61eda,27,36),(0x1b8b6,28,36),(28598,28,56),(0x68ce7,29,46),(93158,29,48),(0x52ea8,29,51),(0x23ad5,29,53),(0x516c7,29,55),(0x348a3,29,56),(0x2de3a,31,32),(0x22da1,31,46),(0xcd6ec,31,53),(0x768b4,31,56),(6981,32,39),(0x2c7da,32,55),(18407,32,57),(0x6edff,33,36),(0x1c9fa,33,46),(0x564b6,33,48),(0x20b73,33,56),(0x20a6a,33,57),(83356,36,38),(54902,36,40),(0x38130,36,41),(0x83ac6,36,45),(0x879e6,36,57),(0x8a25a,37,51),(3307,39,43),(12496,40,45),(73245,40,51),(12926,40,53),(76833,41,53),(0x2caf9,43,47),(0x1a214,43,57),(0x413a3,45,45),(10469,45,51),(0x132855,45,55),(0x9c8ac,45,56),(0x3c208,46,46),(0x23b9f,46,52),(0x50db6,46,53),(0x78f22,46,57),(0xd946a,47,53),(0xaa315,48,48),(0x7f67f,48,49),(0x486b3,48,52),(0x97116,48,56),(0x27b28,48,57),(0xd7ab0,52,55),(0x12a34f,52,56),(0x13b612,53,56),(0xd7c31,55,57),(0x1d573e,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1665,![25,-25,-28,3,19,0,-4,3,1,1,40,-15,-19]),(388,![22,-9,-25,14,0,13,-40,-16,-14,-14,-12,31,31]),(476,![21,-26,40,18,21,-4,17,-8,-16,-16,-9,3,0]),(299,![34,-17,-17,0,4,17,4,19,5,5,12,-35,-40]),(901,![1,-3,-3,0,-4,-2,-4,0,4,4,-1,3,-1]),(149,![22,5,5,0,7,27,-40,-34,-5,-5,-9,-1,4])]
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
theorem conclusion : AffineWireTree.Solves t6138 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6138

namespace W113Vega13.C00.N6139
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6139.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3cdfb,0x1011010200111,[.raw 2 0x1d77fd5 21 0x5340a320a30052f041602150214020f1411013702]⟩,⟨2,12025,0x1211010000111,[.raw 2 0x1d77fd5 23 0x53805350f30021d021802120211020e0a0c0f13013702]⟩,⟨2,27907,0x110020000111,[.raw 2 0x35fffd5 30 0x13002193919386437193519327d2e02270326142014183217141401fa19]⟩,⟨2,63008,0x210010000111,[.raw 2 0x3df7fd5 23 0x13002053905381e3705350532192f012808140e113c13]⟩,⟨2,0x2d7b4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,40452,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,42417,0x1001120111000,[.raw 2 0x1f5f57f 32 0x32392d3837371e351e32142f052e192d01280821301806170191190130020604]⟩,⟨2,0x1d1f5,0x110021000111,[.raw 2 0x35fdfd5 32 0x13002060432392d3837371e351e32142f052e192d0128082130180617019119]⟩,⟨2,87868,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12d0201390206020206]⟩,⟨2,30554,0x100101211101,[.raw 2 0x37ddd5d 10 0x12b0206020006013802]⟩,⟨2,10460,0x100101211001,[.raw 2 0x37ddd7d 10 0x1370200040134020c04]⟩,⟨2,12623,0x100101010121,[.raw 2 0x37ddddd 14 0x133022402020601380137013506]⟩,⟨2,7946,0x100101011121,[.raw 2 0x37ddd5d 14 0x1350133012b022402060a013802]⟩,⟨2,80369,0x100101010021,[.raw 2 0x37dddfd 14 0x13302240401380135012b020608]⟩,⟨2,3275,0x1100101010021,[.raw 2 0x17dddfd 12 0x12f02240401370135013406]⟩,⟨2,26180,0x11010101120,[.raw 2 0x3d7775f 12 0x1370135013406012f022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6139.length) := [(13516,0,0),(27984,0,1),(27910,0,2),(27294,0,3),(27005,0,4),(27423,0,5),(27275,0,6),(27416,0,7),(27428,0,8),(27507,0,9),(26549,0,10),(27535,0,11),(27637,0,12),(0x421bea,0,53),(13372,1,1),(26832,1,2),(27282,1,3),(27705,1,4),(27211,1,5),(27623,1,6),(27536,1,7),(27200,1,8),(27267,1,9),(28381,1,10),(27241,1,11),(27257,1,12),(13323,2,2),(27468,2,3),(28010,2,4),(27362,2,5),(27212,2,6),(27344,2,7),(27376,2,8),(27361,2,9),(28381,2,10),(27023,2,11),(26983,2,12),(0xbeffb,2,47),(0xe27bc,2,56),(13639,3,3),(27212,3,4),(27358,3,5),(27696,3,6),(27436,3,7),(27383,3,8),(27290,3,9),(27335,3,10),(27587,3,11),(27497,3,12),(13362,4,4),(27274,4,5),(27838,4,6),(27539,4,7),(27277,4,8),(27241,4,9),(26709,4,10),(27855,4,11),(27746,4,12),(13653,5,5),(27638,5,6),(27457,5,7),(27310,5,8),(27276,5,9),(27569,5,10),(27493,5,11),(27452,5,12),(13292,6,6),(27085,6,7),(27623,6,8),(27653,6,9),(27297,6,10),(26931,6,11),(27026,6,12),(0x64a03,6,48),(13655,7,7),(27466,7,8),(27517,7,9),(27319,7,10),(27217,7,11),(27309,7,12),(13650,8,8),(27289,8,9),(27565,8,10),(27483,8,11),(27461,8,12),(13667,9,9),(27558,9,10),(27474,9,11),(27516,9,12),(12896,10,10),(27734,10,11),(27814,10,12),(13500,11,11),(27072,11,12),(13561,12,12),(15315,12,39),(0x272b6e,12,43),(0x1e51f,12,46),(0x1a8ebe,12,51),(0x27bb4,12,52),(0x410428,12,53),(0x156636,13,36),(0x5e743,13,51),(38895,14,36),(30891,14,48),(0x4fec6,14,51),(76083,14,53),(0x7f807,15,36),(25114,15,51),(56308,17,51),(0x1a821,18,46),(53679,18,51),(222,18,53),(0x7df32,21,36),(30863,21,51),(0x69bee,21,56),(0x43f82,22,32),(0x43575,22,46),(0x27e1d,22,53),(0x278c2,23,53),(15906,24,33),(0x6a704,24,36),(0x6edb6,24,55),(0x7eb28,24,56),(98537,25,32),(18908,25,53),(62352,26,56),(97814,29,36),(0x59449,29,46),(0x33d7b,29,55),(0x29487,31,57),(97383,32,36),(3286,32,39),(0x2e797,33,36),(0x18a55,33,45),(0xcb13d,33,48),(0x1abc8,33,56),(12326,35,47),(67610,36,38),(0x4c28b,36,45),(0x43baf9,36,50),(17306,39,48),(59710,40,51),(19934,41,53),(29236,42,53),(0x132073,45,45),(98495,45,51),(0x575b0,45,53),(0x2c429,45,57),(99956,46,47),(0x34019,46,50),(0x1a9a64,46,53),(0x3715e,46,56),(0x56930,48,48),(0x196610,48,56),(0xc161a,48,57),(0x142089,50,51),(0xcd8ef,50,56),(0x115a5f,50,57),(0x5f84e,51,56),(0x3c987,52,57),(0x12a8ce,53,56),(0x1440f1,53,57),(0x1b27f,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1570,![21,-23,-27,3,21,-2,-5,0,-2,-2,40,-13,-14]),(1779,![7,-19,5,-13,-20,-13,40,16,-13,-14,15,19,17])]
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
theorem conclusion : AffineWireTree.Solves t6139 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6139

namespace W113Vega13.C00.N6143
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6143.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x411e6a72d49d1e78,0x120101011001,[.raw 2 0x37ddd7d 8 0x138020134020c04]⟩,⟨2,0x68cf1dd4710f9d9a,0x110101021001,[.raw 2 0x35ddf7d 12 0x138020134012e012b020c08]⟩,⟨2,0x6bb6ab3566574802,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x28529755fde81a6,0x1200101111000,[.raw 2 0x1fdd57f 12 0x135020c0203060130020904]⟩,⟨2,0xa11f7d30ed9dbe90,0x110101020011,[.raw 2 0x35ddff5 10 0x1310224040136020204]⟩,⟨2,0x35b7535ebb2d158c,0x100101211001,[.raw 2 0x37ddd7d 12 0x13502030200060134020c04]⟩,⟨2,0x830d88a7c8ffa7b8,0x1011010200110,[.raw 2 0x1d77fd7 12 0x134020c0401350203020006]⟩,⟨2,0x11386d229e53852dc,0x100101010021,[.raw 2 0x37dddfd 12 0x1330224040134020c020306]⟩,⟨2,0x3359b819feb4caee,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x13f3a162692c791c0,0x1001020111000,[.raw 2 0x1f7f57f 34 0x1360201e13501fa3001e12e092a012603f4245a2101b41f01b41b5a15500f08fe17]⟩,⟨2,0x4b6615dd9f6742ba,0x1001010121000,[.raw 2 0x1f7777f 21 0x136020530052f0a2402210220021d021802150a11]⟩,⟨2,0x26b7bc16784335f8,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020304013002]⟩,⟨2,0x77f8904de1a82108,0x1001120111000,[.raw 2 0x1f5f57f 21 0xa360a24011d011b0118011401120a0f0130020604]⟩,⟨2,0xe536981a138a0fb0,0x100101211000,[.raw 2 0x37ddd7f 23 0x13502030405340a320a30052f041602150214020f1411]⟩,⟨2,0x2ba6462c0b90dd4,0x1100101211000,[.raw 2 0x17ddd7f 31 0x135020c0203060a373c34053332322d30052b0221081f041c021a0e165517]⟩,⟨2,0x9ac4aec902aea4a6,0x1021010100110,[.raw 2 0x1f777d7 8 0x134020c04013802]⟩,⟨2,0x3bbee3685e95c3ac,0x11010200111,[.raw 2 0x3d77fd5 31 0xa373c34053332322d30052b0221081f041c021a0e1655170135020c020306]⟩,⟨2,0x23f5b3204a7c96aa,0x210010001111,[.raw 2 0x3df7f55 12 0x1300203040135020c020906]⟩,⟨2,0x40446cd1fdb7a72c,0x1001010120110,[.raw 2 0x1f777d7 12 0x134012e012b020c08013802]⟩,⟨2,0x40ac55942dc81a80,0x110101020111,[.raw 2 0x35ddfd5 21 0x530052f0a2402210220021d021802150a11013602]⟩,⟨2,0x4f71d141239e8060,0x1200101110000,[.raw 2 0x1fdd5ff 12 0x135020c0401300209020306]⟩,⟨2,0xf087868890dd46dc,0x210010000111,[.raw 2 0x3df7fd5 23 0x13002193819360535052f01270214081302120a113713]⟩,⟨2,0x2aeffa6606d941b0,0x110020000111,[.raw 2 0x35fffd5 29 0x1300232387d367d3501af2e072703261e21142014186417321403a917]⟩,⟨2,0x1767dbd0b83a81a,0x101001020011,[.raw 2 0x377dff5 23 0x133020a360530142402210220041802150a0c140a0f13]⟩,⟨2,0x328ef5a96b95cb38,0x110021000111,[.raw 2 0x35fdfd5 21 0x1300206040a360a24011d011b0118011401120a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6143.length) := [(0x9f007281333841a6,2,39),(0x1090206f3cf885164,12,17),(0x429488c6e027e3ffc,12,18),(0x246cd6b9ab6814fc0,12,22),(0x565f148b519077998,12,26),(0x4b8dd843ca30a090c,12,33),(0x9667812e8b8bb814,13,51),(0x170660d5a7425a752,13,56),(0x34553a3bc6436076,14,39),(0x1aba9cbead426fa2,14,47),(0x240410256cdf67878,14,48),(0x159b354c3f66193c,15,51),(0xd8f01aedd6987ee,15,56),(0x3875b8dd193af208,16,33),(0x92c0f485a62f5dfe,17,43),(0x7142ea0abb5ec0b8,17,47),(0x2c2d0fe6685bd603e,17,53),(0x49a7dc703c3cd3ec,18,32),(0x1a7af4fa005418fb4,18,53),(0x33f067036ecdcc8ec,18,54),(0x10724b1b03c4ea4ac,20,20),(0x7bba3a1eff20ed0,20,39),(0x1183bfdcd2fa28902,21,50),(0x6b0cfb89dadbbdac,22,25),(0xc57c3b9f36e62e6c,22,32),(0xb51fbf5880d6a82c,22,35),(0x24e1a14ebbe47ecc,22,45),(0x599ecda230bb22b2e,22,48),(0xe179855045d8303a,22,53),(0x3c1878767e3c3843e,22,54),(0x253a58113a9c7d9ac,23,48),(0xcd879ca9db85f6,24,39),(0x1230bd86dbdaacba6,24,46),(0xe51276b2a5eedf6a,24,47),(0x343a30f286cb87116,24,53),(0x5352bcdaa93fc2ea4,24,54),(0xc929d815945abf98,25,56),(0x1d473217079cc0b74,26,47),(0xeda1d350080ab976,27,46),(0x12828ef601925f142,27,53),(0x87d248b288f5dad4,29,29),(0xc0904f345c4bcf0,29,39),(0x97db5b2e2fb6f4b4,31,36),(0x62306d161272829c,31,46),(0xc8e9beabae951df4,31,48),(0xec5acbcaaba560b6,31,53),(0x17c2ee5889b0f7264,31,55),(0xd1360bb2f65750e6,32,43),(0x232db8ae591a7bf54,33,36),(0x1899afe98bde3b6a4,33,43),(0xb269360c312799e6,33,47),(0xd0db980bdc8a53b8,36,38),(0x407dea39a6c2e66e,36,39),(0x22b6862aa814229d,38,51),(0xbc6b66369544acf,41,50),(0x28f9685a4c11ec07,41,51),(0x206dabf481299f820,43,43),(0x36f9874fc437c9344,47,47),(0x2cc07f5c2eac95995,48,54),(0x2b1321088174d9ed3,48,55),(0x32664c2e3745f06a1,50,50),(0x50d44d59780bbcec2,50,52),(0x5208aa0c2cf12602d,50,54),(0xe5b0fccc321940b4,51,55),(0x22111e0318d27672f,53,56),(0x5bfdf57afd67f8c9e,56,56)]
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
theorem conclusion : AffineWireTree.Solves t6143 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6143

namespace W113Vega13.C00.N6144
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6144.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x5ca756806,0x1001010100120,[.raw 2 0x1f777df 10 0x1380201310224020306]⟩,⟨2,0x3fb50f69e,0x1001010101120,[.raw 2 0x1f7775f 10 0x1380203040131022404]⟩,⟨2,0x1ded8a4a0,0x1011010200111,[.raw 2 0x1d77fd5 21 0x53805320530021d04160215020f0f0f0135020304]⟩,⟨2,0x14dbed588,0x211010000111,[.raw 2 0x3d77fd5 12 0x1300209040135020c020306]⟩,⟨2,0xf3a0625e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x261734f6a,0x1211010000111,[.raw 2 0x1d77fd5 12 0x130020c0209060135020304]⟩,⟨2,0x707516500,0x200101111000,[.raw 2 0x3fdd57f 12 0x1350203040130020c020906]⟩,⟨2,0x1c42cc2a2,0x1200101111000,[.raw 2 0x1fdd57f 12 0x135020c0203060130020904]⟩,⟨2,0x1e416a54e,0x100101211000,[.raw 2 0x37ddd7f 21 0x135020304053805320530021d04160215020f0f0f]⟩,⟨2,0x2077c89a4,0x1100101211000,[.raw 2 0x17ddd7f 31 0x135020c0203060a373c34053332322d30052b0221081f041c021a0e165517]⟩,⟨2,0x154ef47b0,0x1011010200110,[.raw 2 0x1d77fd7 12 0x138020a0401350203020006]⟩,⟨2,0x4c57fa402,0x1001010121100,[.raw 2 0x1f7775f 10 0x1360202040131022404]⟩,⟨2,0x120d6b71e,0x1001121111000,[.raw 2 0x1f5d57f 30 0x4b3619354b2e0427012632240a2114200a1d0a1832170a1401c819013002]⟩,⟨2,0x1275eb9d8,0x110101010021,[.raw 2 0x35dddfd 10 0x1310224040138020304]⟩,⟨2,0x1c1cf421a,0x1001010121000,[.raw 2 0x1f7777f 25 0x136020a380a320a30052e0a2408210420041d020f020e1915]⟩,⟨2,0x1e2acbb74,0x110101020011,[.raw 2 0x35ddff5 10 0x1310224040136020204]⟩,⟨2,0x7f35b684e,0x1001120111000,[.raw 2 0x1f5f57f 21 0xa360a24011d011b0118011401120a0f0130020604]⟩,⟨2,0x80c87b96,0x210010001111,[.raw 2 0x3df7f55 12 0x1300203040135020c020906]⟩,⟨2,0x2e864b676,0x110101020111,[.raw 2 0x35ddfd5 25 0xa380a320a30052e0a2408210420041d020f020e1915013602]⟩,⟨2,0x1ed069106,0x210010000111,[.raw 2 0x3df7fd5 31 0x1300201af364b357d2f0727032664241e211420141d1e146412141103a919]⟩,⟨2,0x22ac9c06e,0x110021000111,[.raw 2 0x35fdfd5 21 0x1300206040a360a24011d011b0118011401120a0f]⟩,⟨2,0x2a2d97aec,0x111001020011,[.raw 2 0x357dff5 10 0x1310201360224020206]⟩,⟨2,0x500a5cdf2,0x100101010021,[.raw 2 0x37dddfd 12 0x1330224040138020a020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6144.length) := [(0xa5a9985e,0,40),(0x6c2d97007e,0,54),(0x1af9a42e,2,39),(0x2cba871e64,3,33),(0x1019a48ac,3,40),(0x1689e7ed9e,3,45),(0xb3519cbb52,3,48),(0x74249fef0,12,17),(0x4648bda4,12,18),(0x22e5b1bacc,12,22),(0x808dcf52c,12,24),(0x8e347125b0,12,33),(0x4ef02152f2,12,47),(0xa7b4eef3c,14,14),(0x1bbd992428,14,36),(0x18c505a40,14,46),(0x3a21a9c58,14,48),(0x1b0c0cfd24,14,54),(0x41fe73696,14,55),(0x2d501908c,14,56),(0x88292188,17,32),(0x16265d43dc,17,36),(0x176f53fb5c,17,53),(0x9139ccfe0,17,56),(0x1cd8a2b8c,18,33),(0x8f078710e,18,47),(0x46c1947de,18,48),(0x32b85f0790,18,54),(0x151e94fb0,20,22),(0x599714b4,21,24),(0x7f7e5db9c,22,22),(0xc40a2fae8,22,34),(0x868814c76,22,45),(0x189fff88b0,22,53),(0xdbdbdf6a8,22,54),(0x8f078710e,22,56),(0x5227130a78,24,36),(0x82313dc62,24,46),(0x3dafbe66c,24,48),(0x675068936,24,52),(0xd18251f96,24,53),(0x33c9eda4c0,24,54),(0xcd6494ac,24,56),(0x351842ca00,28,36),(0xcc70fa938,29,29),(0x39f0dd412,29,45),(0x8f078710e,29,46),(0x9e1f88924,29,50),(0xd7d8af86,29,54),(0x9f41436c6,29,55),(0x1466c9584,31,32),(0x477ad162a,31,48),(0x7bf35fc0c,32,43),(0x34788e5e2,32,50),(0x309c6bb8,33,33),(0x903f65f0c,33,36),(0x9216b4552,33,43),(0x27de68654,33,48),(0x3e0ff4ef,40,50),(0xb9b23cccd,43,43),(0x51ba1cc12,47,48),(0x60f8eeb57,48,54),(0x27f58242a,50,50),(0x180f5cdfb5,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t6144 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6144

namespace W113Vega13.C00.N6145
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6145.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1b873c6a19c2cf9214,0x1001010121100,[.raw 2 0x1f7775f 10 0x1360202040131022404]⟩,⟨2,0x483fdba3ca9c2f08f2,0x1011010200111,[.raw 2 0x1d77fd5 26 0x37373734372d012a0a1d0a1a20160a150a0f01a0130135020304]⟩,⟨2,0x127807e827a7b611b0,0x1211010000111,[.raw 2 0x1d77fd5 14 0x137013601300209080135020304]⟩,⟨2,0x249c425e2f9bcd7c16,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370136012c06]⟩,⟨2,0x2b79ad89d58a65b894,0x110101020011,[.raw 2 0x35ddff5 10 0x1310224040136020204]⟩,⟨2,0x8bcf54ac3fb31bda4,0x200101111000,[.raw 2 0x3fdd57f 14 0x135020304013701360130020908]⟩,⟨2,0x507394a2676fdb56c8,0x110101020111,[.raw 2 0x35ddfd5 19 0x537053002210220021d021902180a0f013602]⟩,⟨2,0x2940ff1329b15dfda8,0x1001120111000,[.raw 2 0x1f5f57f 21 0xa360a24011d011b0118011401120a0f0130020604]⟩,⟨2,0x90b029d79c7295626,0x1001121111000,[.raw 2 0x1f5d57f 30 0x4b3619354b2e0427012632240a2114200a1d0a1832170a1401c819013002]⟩,⟨2,0x491de35246f21f15f8,0x1201101111000,[.raw 2 0x1f5d57f 36 0x3a9364b354b3201af2f1127032601c8243c212820461d01aa1246111e1006d21b013002]⟩,⟨2,0x8718204c9d7284723a,0x100101211000,[.raw 2 0x37ddd7f 26 0x13502030437373734372d012a0a1d0a1a20160a150a0f01a013]⟩,⟨2,0x34454fee7a4346e8d2,0x110020000111,[.raw 2 0x35fffd5 30 0x130024b3619354b2e0427012632240a2114200a1d0a1832170a1401c819]⟩,⟨2,0x585506ae42a4344248,0x210010000111,[.raw 2 0x3df7fd5 36 0x1300203a9364b354b3201af2f1127032601c8243c212820461d01aa1246111e1006d21b]⟩,⟨2,0xa22c0fc14adb16549a,0x100101010021,[.raw 2 0x37dddfd 14 0x133022404013701360134020308]⟩,⟨2,0x6b1d1c047fab73b364,0x1001010121000,[.raw 2 0x1f7777f 19 0x136020537053002210220021d021902180a0f]⟩,⟨2,0x34f37a57acf448993a,0x1001020111000,[.raw 2 0x1f7f57f 29 0x136020537413541303c2e022a0182241621321f341b1a15180f02bb17]⟩,⟨2,0x29b3b147f96cd1584e,0x1011010200110,[.raw 2 0x1d77fd7 14 0x137013601340601350203020006]⟩,⟨2,0x12b759f6845796016,0x1010110121100,[.raw 2 0x1dd775f 23 0x5370f36053014240221022004180215140a0f13013302]⟩,⟨2,0x3532364f3222cdc314,0x1011010100120,[.raw 2 0x1d777df 14 0x137013601340601330224020306]⟩,⟨2,0x67edb6860b509ea20,0x1011010101120,[.raw 2 0x1d7775f 14 0x137013601340203080133022404]⟩,⟨2,0x1fb64d2edadb8d7682,0x1011010121100,[.raw 2 0x1d7775f 12 0x136020a0202060133022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6145.length) := [(0x431a21c013c7c4c59c,0,48),(0x1aa63ae2ea5542b41a44,0,54),(0x14ddafd523c232505f2,2,54),(0x12699c740471289ad38,3,12),(0x9c2e2e32b29ca78a08,3,15),(0x263960098ba38cdc814,3,33),(0x9a6ee8271557d73c50c,3,36),(0x22e1ae1a12544d4d564,3,43),(0x71e597db5657e47b8d8,3,47),(0x9acfcf37d9830412390,3,48),(0x9c934dd054dd6989280,3,53),(0xcc80ce4a2d77aa3f3a8,3,54),(0x6ddb46f04b370313f46,9,53),(0xd1ef2071f715c0cd5c,10,22),(0xa69ddbb6102f4b6368,10,33),(0x136ae4087e3f5b5636e,12,43),(0x6fbca21e37eba6318ce,12,51),(0x1dcfccb255296e2a900,14,36),(0xe8b70466ca738648a,14,39),(0xca23fd45126437567a,14,46),(0x233c43172f83f3b06,17,39),(0xef70c5872a9f80010c,17,53),(0x155afff3208caf7278,18,46),(0xbd550a2c75f31eb11e,18,47),(0x2d7afd21795e9fe55e,18,51),(0x6eab027c9cbe175b94,20,55),(0xbba48dd192b30b77bc,22,22),(0x27bf3738e11237351c,22,52),(0x76b7a70546ceccb588,22,54),(0x5cd75d0f6ecf9b04c2,22,55),(0x4ae7ce911c26379608,24,36),(0x924b4b90c548fe2a4,24,39),(0x36d16396f3356e3388,24,48),(0x2a81419932f3373ec9a,24,53),(0x4e8a97a82d2930b9880,24,54),(0x1b982d3ce7002443552,24,55),(0xa240245765263d0cfe,26,55),(0x22006dd3e94e0241da0,28,36),(0x170aa845689ccfe6e0,29,32),(0x2e96e03221d8c460d4,29,33),(0x3f8963d6d03b517520,29,35),(0xa3c28747cdef6960ac,29,48),(0x1072e13c7fee3b7d894,29,50),(0x1c829dc198ebc4f4f14,29,51),(0xe61f822de3117fddc,29,53),(0x405458c8e820c0c9bc,32,33),(0x7c7bfb46ce764f82a4,32,36),(0x4f2f2098859d521c14,32,43),(0x203787ad0bef0c9d56,32,51),(0x86fb1fcdda0d319690,32,53),(0x7b511ecdc1b3913150,33,36),(0x2ba70ed6f7566482e,33,40),(0x1451c36bd00067f8760,33,48),(0x1451ae1eb2836679f76,33,54),(0x29790444026a50e3fba,33,55),(0x3fef09c77bec9043b4a,36,50),(0x134e68833fb3318ae,40,48),(0x414e18ed08f74b538,40,51),(0x24d9be8b29183cd1a95,43,55),(0x142009d2a8edb423202,47,55),(0x15220ec96abe1f9365f,48,48),(0x196d3d86eb3149f3312,49,50),(0x2b926c7db3a5deab74,50,51),(0x104fc3a428f05f870dd,50,53),(0x3f50ecccefa4b74a688,51,54),(0x13f228409f265810531,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xc634bdd3d9ca7400,![20,-27,-40,5,-10,-11,14,27,1,-7,22,17,-1]),(0x3acb3c9c83519782a0,![0,1,0,-3,0,-2,0,2,2,2,3,-4,-2]),(0x13ee7f015b1646bec,![14,9,-12,-40,-6,11,-2,-1,-38,22,-6,8,12]),(0x4736e8bfc2d4228fa4,![1,-1,-1,0,1,1,1,-1,2,1,-1,-2,4])]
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
theorem conclusion : AffineWireTree.Solves t6145 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6145

namespace W113Vega13.C00.N6148
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6148
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6148.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x18a39,0x1011010200110,[.raw 2 0x1d77fd7 12 0x134020c0401350203020006]⟩,⟨2,54869,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013602]⟩,⟨2,31412,0x100101010021,[.raw 2 0x37dddfd 12 0x1330224040134020c020306]⟩,⟨2,0x18e10,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,16779,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13702012b02]⟩,⟨2,18137,0x100101210001,[.raw 2 0x37dddfd 12 0x1350200040134020c020306]⟩,⟨2,82650,0x100101211001,[.raw 2 0x37ddd7d 12 0x13502030200060134020c04]⟩,⟨2,0x1f97b,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020136020304]⟩,⟨2,90022,0x110101000112,[.raw 2 0x35ddfd7 8 0x13602012d020304]⟩,⟨2,96549,0x210010000111,[.raw 2 0x3df7fd5 27 0x13002193864357d2f0228032714201e181e141e1201c80301e115]⟩,⟨2,16252,0x210010001111,[.raw 2 0x3df7f55 27 0x1300203047d3801af35322f012a0427321814141e130a12029313]⟩,⟨2,6147,0x1211010000111,[.raw 2 0x1d77fd5 21 0x5380f30052f021804140212020e0f0f0135020304]⟩,⟨2,17066,0x1120101010001,[.raw 2 0x17dddfd 10 0x1380224040134020304]⟩,⟨2,42095,0x1120101011001,[.raw 2 0x17ddd7d 10 0x1380224020306013402]⟩,⟨2,14702,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x29a83,0x101001010021,[.raw 2 0x377ddfd 12 0x1330201340224020c020308]⟩,⟨2,9955,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020304013002]⟩,⟨2,508,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6148.length) := [(3246,0,0),(4696,0,1),(4005,0,2),(5114,0,3),(6111,0,4),(3614,0,5),(5913,0,6),(4816,0,7),(4924,0,8),(5499,0,9),(4937,0,10),(5637,0,11),(4550,0,12),(0x7436f,0,48),(0x2b40f8,0,53),(0x11baf0,0,56),(3056,1,1),(5725,1,2),(5034,1,3),(5353,1,4),(5144,1,5),(4767,1,6),(3700,1,7),(4804,1,8),(5125,1,9),(4635,1,10),(5291,1,11),(5714,1,12),(3439,2,2),(0x108060,2,3),(4385,2,4),(5604,2,5),(3951,2,6),(4276,2,7),(5490,2,8),(4311,2,9),(5189,2,10),(5237,2,11),(6122,2,12),(2508,3,3),(5087,3,4),(5047,3,5),(5072,3,6),(5035,3,7),(5052,3,8),(5075,3,9),(5049,3,10),(5051,3,11),(5041,3,12),(0x2f3d3,3,15),(0x123d24,3,18),(0x2eb83,3,33),(0x290168,3,43),(0x149110,3,45),(0x1b1f57,3,48),(0x97873,3,56),(3227,4,4),(3971,4,5),(5598,4,6),(3766,4,7),(4558,4,8),(5930,4,9),(4652,4,10),(5490,4,11),(5046,4,12),(3086,5,5),(4616,5,6),(5720,5,7),(5501,5,8),(5442,5,9),(5244,5,10),(4320,5,11),(5026,5,12),(2917,6,6),(5428,6,7),(4768,6,8),(5209,6,9),(5072,6,10),(4954,6,11),(4450,6,12),(3971,7,7),(5610,7,8),(4499,7,9),(5788,7,10),(4306,7,11),(3852,7,12),(2667,8,8),(4196,8,9),(5520,8,10),(4764,8,11),(5171,8,12),(2884,9,9),(4887,9,10),(4795,9,11),(4838,9,12),(2852,10,10),(4646,10,11),(4520,10,12),(2967,11,11),(5618,11,12),(3418,12,12),(0x287ee,12,51),(0x21d10,14,36),(6286,15,51),(0x5b2a6,17,36),(0x8e0b4,18,46),(45937,18,53),(0x33efa,22,24),(0x62568,22,46),(58475,22,48),(25741,23,48),(45607,24,35),(0x491d0,24,36),(0x212ca,24,47),(33384,24,51),(0x99e49,24,53),(0x5ae68,24,54),(54394,25,48),(24777,29,32),(43962,29,46),(0x37c59,29,55),(0x643ed,31,36),(0x26cc1,31,48),(0x943cd,32,36),(655,32,39),(67022,32,44),(0x6e41c,32,51),(12158,33,39),(0x6971f,33,56),(17057,35,40),(3157,36,39),(0xaeef6,36,48),(0x1f92d1,36,51),(0x20ca5,36,54),(0x9f4f3,36,56),(17510,38,54),(576,39,46),(2792,39,52),(3312,39,55),(0x11f87b,43,53),(0x68cb9,43,56),(0x293fa,44,46),(0x8276e,45,56),(0x93d37,46,48),(0x1047ea,46,51),(0x24c69,46,54),(0x22f29,46,56),(0x9415c,48,51),(0x114813,48,54),(0xc60c4,50,53),(72044,50,56),(0x78c48,51,53),(0x488ed,51,56),(0x7567d,53,54),(0xa2623,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(219,![22,-40,-24,0,3,-4,13,39,10,7,31,-20,-37]),(38590,![2,-2,-1,0,1,4,-3,1,-4,-4,0,0,1]),(151,![22,-15,-6,0,9,36,-26,8,-40,-36,-1,3,12]),(796,![34,0,0,0,16,-40,5,-15,-5,-17,-1,35,-12]),(815,![8,-15,-33,0,-8,2,19,40,-5,-1,-3,-5,-27]),(656,![22,-27,-7,0,4,1,-14,13,-16,-20,-14,22,40]),(1448,![6,4,2,0,-6,-40,32,5,36,-16,5,5,17]),(1142,![27,7,-30,0,40,-22,21,-32,-19,32,-15,6,-1])]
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
theorem conclusion : AffineWireTree.Solves t6148 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6148

namespace W113Vega13.C00.N6150
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6150
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6150.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x199b80a8d894de34fa,0x100101211001,[.raw 2 0x37ddd7d 12 0x13502030200060134020c04]⟩,⟨2,0x1ef6fb82ddc4c4cb20,0x110101021001,[.raw 2 0x35ddf7d 12 0x139020134012e012b020c08]⟩,⟨2,0x147567feb939807bf6,0x120101011001,[.raw 2 0x37ddd7d 8 0x139020134020c04]⟩,⟨2,0x2f6960de86e4c27f18,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020136020304]⟩,⟨2,0x165b50a196b9eadbbe,0x100101210001,[.raw 2 0x37dddfd 12 0x1350200040134020c020306]⟩,⟨2,0x16419df104366eb9e6,0x1001010120110,[.raw 2 0x1f777d7 12 0x134012e012b020c08013902]⟩,⟨2,0x4466a468f1f0184e1a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5d95f7fd3cc763782,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x13b7e0287962a16502,0x1021010100110,[.raw 2 0x1f777d7 8 0x134020c04013902]⟩,⟨2,0xdc54957f48f098efa,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13702012b02]⟩,⟨2,0x1d9c83b04f2ed654fe,0x1011010200110,[.raw 2 0x1d77fd7 12 0x134020c0401350203020006]⟩,⟨2,0xdbcadb948ae8d034a,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013702]⟩,⟨2,0x2ce2a60ed2bd7ad26e,0x110101000112,[.raw 2 0x35ddfd7 8 0x13602012d020304]⟩,⟨2,0x1535d661e7871159d6,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,0x3c7ee6aab748412d26,0x210010000111,[.raw 2 0x3df7fd5 12 0x130020135020c0209020308]⟩,⟨2,0x10c2b3d2e4ce1e8284,0x210010001111,[.raw 2 0x3df7f55 12 0x1300203040135020c020906]⟩,⟨2,0x17315e5208f010772a,0x1101001010021,[.raw 2 0x177ddfd 8 0x12f020138020a04]⟩,⟨2,0x46d5790350323ba78,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x231eed794b3daa8306,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0xeef3e9a07a3a68490,0x1100101010021,[.raw 2 0x17dddfd 10 0x12f0224040134020304]⟩,⟨2,0x458054d01bf58a06dc,0x101001010021,[.raw 2 0x377ddfd 10 0x133020138020c020a06]⟩,⟨2,0x4eed8d6da4d65a124,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6150.length) := [(0x119a48dd9544f649c8,3,15),(0x2c701fb9ab6bdd85ec,3,29),(0x1c1591d68ff5354c00,3,47),(0x9afc4ad700ea293f34,12,14),(0x66c326a0581c0373c4,12,16),(0x53b4e9b41186e11e6c,12,17),(0xead37a6be0f596b60,12,22),(0xb70229fb2ab3efe770,12,24),(0xd304236d19bd2ac4a4,12,26),(0x3ad4f7703d228399fc,12,31),(0x9d466ebf47c3583f28,13,57),(0x2b9e90615078ad621b0,14,36),(0x4ece149aa8e09e9ea4,14,48),(0xc3c4f74020192db3c,15,48),(0x2afab5fa80d6f99374,18,32),(0x58ac4cd61a079b40e,20,39),(0x3dc291d90cd2909968,21,52),(0x474d759a539dcf73c,22,24),(0x3b83feb1bfa54d7ca,22,38),(0x7b7657b6ff8ccb0cf0,22,46),(0x15fdbbbfe6d714950e,22,52),(0x1164b2fc3d8ad15366,22,53),(0x23d04619701daa5452,23,52),(0x142ad47337e87726764,24,36),(0x94ef6fab015a63088,24,39),(0x799ab536a23a620b24,24,47),(0x4019cc8d25135db3bc,24,53),(0x52409d950c7c3d2f68,25,48),(0x6648a4994283cc8b36,29,46),(0xddb7244e6f12f5ee00,29,55),(0x332de9a243dd65d2e6,29,56),(0x6b00ffa2434eadddde,29,57),(0xd30f23c933a429d270,31,48),(0xec6a9ede92ae3d49e,31,53),(0x2ad6fc569a978ef950,32,48),(0x27dd6772e16584b464,32,51),(0x4019cc8d25135db3bc,32,53),(0x9ebddba9eb1def2550,32,54),(0x96a3500aa6ceefd4e,32,57),(0x2c2616e6c8414c846,33,39),(0x655d43946e6f36a3a8,33,47),(0x435b444afad6cc4a30a,35,45),(0x51401a023003a48e82,35,48),(0xf0f5cc5032f3160cb8,36,54),(0x1318e658357507dd9c,38,51),(0x48eaab5836adda782,38,54),(0xe258311a8c50ca7df,38,56),(0x7f90918b20450a3de,38,57),(0xe4d4b2429294b9c1e,39,52),(0xf88b1ced183564617,39,54),(0xf1befcfd2dac1981d,39,55),(0x74923e08e7b86efc,39,56),(0x11cec27bba783d97e7,40,57),(0xd18ada6ad0dd8897d,42,46),(0x3679bede4810101161,43,43),(0x133047c79e538fe0564,43,47),(0x154292070cb7187e839,43,53),(0x2440d633692861316cb,44,46),(0x6912552f258a883911,45,45),(0xb817560b0f9768eb74,45,46),(0xaef51c9a5465dc4811,46,50),(0xc800ac59a88ae62079,46,51),(0x218e4713d69cece4993,47,47),(0x77383ac415e4b04ce6,47,56),(0x75bdfca56eb8b4f431,48,48),(0x1f5d6275a01c829f284,50,53),(0x4436f1c4fcea5f0f5,52,55),(0xe07683db3e9e4bfe6d,53,54),(0xe6d34bd08b0cbda731,53,57),(0x47db8dc3057532c456,57,57)]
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
theorem conclusion : AffineWireTree.Solves t6150 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6150

namespace W113Vega13.C00.N6152
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6152.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3af0c84d0b8ffd217771db86,0x1001010100120,[.raw 2 0x1f777df 10 0x1390201310224020306]⟩,⟨2,0x1fa0909e9b09a32acc32ca48,0x1001010101120,[.raw 2 0x1f7775f 12 0x139020304013a0136012e06]⟩,⟨2,0x514b97aa5d292cf5afab6f1c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1f5d2abe1eb4bd54bf8011a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x188039070c552d5eb894f47a,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013602]⟩,⟨2,0xeb3818d79c33e06eb2f420a,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13702012b02]⟩,⟨2,0x242f568d40df709dfd914688,0x110101010021,[.raw 2 0x35dddfd 12 0x13a0136012e060139020304]⟩,⟨2,0xda1b30bfcb78984d6f729a0,0x110101011021,[.raw 2 0x35ddd7d 10 0x1310224020306013902]⟩,⟨2,0xa053a79f24a0dd4a065acac,0x1011010200110,[.raw 2 0x1d77fd7 12 0x134020c0401350203020006]⟩,⟨2,0x17ba6ea041111355f1cc960a,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,0xe26beef02890f15fe224476,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020136020304]⟩,⟨2,0x196d18996741632daf2ad3d6,0x210010000111,[.raw 2 0x3df7fd5 28 0x130024b3a19351932642f042701260a1814170a121411640301c817]⟩,⟨2,0x14662bd4b4b7baa9a30d34a2,0x100101211000,[.raw 2 0x37ddd7f 21 0x13502030405390536052d021d04160215020f0f0f]⟩,⟨2,0x64f47ebbbc1bed5dc64ffec,0x110101211001,[.raw 2 0x35ddd7d 10 0x13a0206020006013902]⟩,⟨2,0x7289b905e3564428be086e,0x1101001010021,[.raw 2 0x177ddfd 8 0x12f020138020a04]⟩,⟨2,0x135058bf855dbfc6bec7a3b4,0x101001010021,[.raw 2 0x377ddfd 10 0x133020138020c020a06]⟩,⟨2,0x2cba3c055719e7d2fc6635dc,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6152.length) := [(0x19f0a0cd63be4dd071f545acc,0,46),(0x91ca62f1ec2e0fa3f70fd810,3,24),(0xa4158d8a63b9e36e7845b50,3,26),(0xb4e810b2b1814809a6729350,3,33),(0x1296a1b9e41a474e5062463c,3,38),(0xd8242bd68c32919187a8bb6,3,40),(0x133ce518d11d750ab6d6eea0e,3,45),(0x2bdaac6f3b0619c06d9a9dd6,3,47),(0x4c861ab6c0a251c08c6c9ff8,6,24),(0x26db64a8c89f48191f2f89cc,12,14),(0xd7ccdbae55d62c60c42934dc,12,18),(0x2ad1c60b73fbed62cc470ab8,12,22),(0xe2618c3b608c8b719e5eec98,12,24),(0x782e75de12486224d91b4120,12,26),(0x9a2be630bed324a9a1d0049c,12,31),(0x1120b10f3ce22067b940fecbc,12,33),(0x13311c12de7c6e7c4cd8f43d4,14,36),(0x20975c42cdc6132341533100,14,46),(0x2b44ac9485bc9124b7adabdc,18,46),(0xc363c177b4044311cf90523a,18,58),(0x7885619fe05d4dc11350b72,22,38),(0xb9a061415fb9d87d1d52394a,22,57),(0x1a12773b45b45cc8c19c01ad4,24,35),(0x23db46d5029c9eb4a88e1365c,24,36),(0x6c5c52f2903686aca95a344,24,39),(0x1c8302590db12fc941b0bc,24,40),(0x588154656468164bb0a60384,24,44),(0xd6d31f42776878be7d5593ee,24,53),(0x80007c64ecbfdc3cd90f1094,24,58),(0xa9bdd455bd0e6dd6f64a27a,28,46),(0x2463e893dac2ce78395f9ce6,28,58),(0xc342f88b9de42a53cf4e34dc,29,36),(0x1aff22a40d0dfa6e141c778,29,46),(0x3697285f3c5062414a2d0c88,29,48),(0x56e737b548fcd77e220bc1a4,29,55),(0x1e459a985829632d06e4d5014,32,36),(0x1cc523c04b0b16feb84f956,32,39),(0xd2838ca1fc49ecf263379a,32,40),(0x60e54fac509960a479ff59f6,32,44),(0x132cafcc4766eccb18506830,32,47),(0x4004ddaa42e2ab4d9b50c3b0,32,51),(0x4e3db496e128c3092461595a,32,53),(0x2b917e7553947d1efd18bf8c,32,58),(0x68a7f5f6a89a624fa8b4caf4,33,48),(0x14e991351e84f888cb30c8ca,33,58),(0x122ae7e9267e17bbcbe801c54,36,48),(0x9d17e90fda67c0e79673b688,36,55),(0x1a6c73f87b0d9a172b72657,38,50),(0xb99af593b11672344938e42,38,54),(0x2c081a19d5f8943dbd0eb76,39,50),(0x277a1cfd95fc7c814496d3f,39,54),(0xb045cf8a474d9fccf67a39e,39,55),(0x7a13ba0887ea812a8fecd0d,40,47),(0x380d0c71dd9bb589398098f,40,51),(0xb9443530b19fa1f8647e190,40,55),(0x18a7738e836be2f838985264,43,58),(0x197ec6aaf5904ffb6bc7aec,45,46),(0x39fcd713dc74e07814a7949d,45,58),(0x19c151129cb1a43cd0261752,46,48),(0x10e8aa2397cfab67372a7d661,46,50),(0xeff72eda9ed2583e24023f4c,46,51),(0x6ae092035cd3bf057275e11,47,55),(0x114fdceb873a401a7ed2ead67,48,55),(0x274da90be420f142beedd926,50,57),(0x402fafa0124224cbcca11582,50,58),(0x56c7320953e21ac25b7e7ec7,51,58),(0x739d9e418cad030951bdeac4,53,54),(0xede70ebafcf831dc6f2737d5,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x379250237a469dca0e898bd0,![0,1,-1,0,1,-4,0,1,1,0,1,2,0]),(0xcc78fdeec5bac56ae690c44,![4,-2,-3,0,2,0,-1,2,2,-1,2,-3,0]),(0x8b47f4dbc6eea19fa40b24,![10,6,-15,-1,10,-40,20,-1,40,8,21,0,0]),(0x649d9984b8ccf5c0ff99288c,![1,1,2,4,-2,-1,-1,2,0,-1,2,-1,0]),(0xbafe7add8dcecb7fa763f4,![4,-22,7,6,-9,40,-31,26,-13,-2,-3,-35,0]),(0x39b2edfc6284e1d9e4d54b1c,![1,-1,-4,-1,2,-1,1,1,1,4,0,-2,0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6152 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6152

namespace W113Vega13.C00.N6154
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6154
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6154.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xb1705214ccc070a9c,0x1001010101120,[.raw 2 0x1f7775f 10 0x1390203040131022404]⟩,⟨2,0xeab4a4df744cb87c4,0x110101010021,[.raw 2 0x35dddfd 10 0x1310224040139020304]⟩,⟨2,0x1e16d19b38a9d61b8,0x110101011021,[.raw 2 0x35ddd7d 10 0x1310224020306013902]⟩,⟨2,0xf2b7fd1ce3c6e3106,0x1001010200110,[.raw 2 0x1f77fd7 12 0x139020135020a0203020008]⟩,⟨2,0xb58b8624bd209de26,0x210010000111,[.raw 2 0x3df7fd5 12 0x130020135020c0209020308]⟩,⟨2,0x1588a383dc21f8ada,0x1210010000111,[.raw 2 0x1df7fd5 12 0x130020c0401350209020306]⟩,⟨2,0x4c1b18fc697ea547e,0x210010001111,[.raw 2 0x3df7f55 12 0x1300203040135020c020906]⟩,⟨2,0x300e2aa2d84313480,0x110101000112,[.raw 2 0x35ddfd7 8 0x13602012d020304]⟩,⟨2,0x77af9a2405cd2110c,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,0x5cf64bb336f8ce64a,0x1010010201110,[.raw 2 0x1df7f57 29 0x13b02053a053819351e331432192d1e2b012a101c0a1b021704125f19]⟩,⟨2,0x1730bc1fe171a4e996,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x53266bbb059ec9dda,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x11283c911af894696,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13702012b02]⟩,⟨2,0x2907a3ef4cb0b0f3e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x157dcc4caefab6586e,0x101001020011,[.raw 2 0x377dff5 25 0x13302053b0530052e052d1424042006180a0c1e0a0a031415]⟩,⟨2,0x6f7f71e3ae8a7e112,0x101001010021,[.raw 2 0x377ddfd 23 0x13302193b322404210219021702150e140410020f4113]⟩,⟨2,0x8d76dac64d95c43e6,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013602]⟩,⟨2,0x6a3d6f827a8b13822,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020136020304]⟩,⟨2,0x3febc8a07b92b6c0e,0x1011010200111,[.raw 2 0x1d77fd5 21 0x53905320530021d04160215020f0f0f0135020304]⟩,⟨2,0x3b77fdad3880dda9c,0x1011012000111,[.raw 2 0x1d77fd5 8 0x137020135020304]⟩,⟨2,0x34e1c4aae3a13228e,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013502]⟩,⟨2,0xb77f17b730d2d1da4,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0xa933be22d553dc50,0x1101001010021,[.raw 2 0x177ddfd 8 0x12f020138020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6154.length) := [(0x73d506ddc66a78e52,3,38),(0x1930af3cf062fb125a,3,40),(0x19ea16aa0c56daf904,10,40),(0x10d82dfe7acba81dd4,12,15),(0x2b2ab4dc2534f0024,12,17),(0x9b57c1fcdb3c61110,12,18),(0x571881a7082839b4bc,12,33),(0x1ab163a5458eb87b14,13,48),(0x30896e071b5e4c8102,13,58),(0xdded0d483d7b2b9a24,14,36),(0x4348069d6d3fd114ca,14,59),(0x2d5f0b9d07b4bda222,15,54),(0xeb7cf78a3f7e5f48,16,32),(0x17f5fe0a30bc70d02,16,54),(0x146f08baa80e2e069c,17,47),(0x447399322e366b69c,17,53),(0x2557d89ede19df9300,17,59),(0x54bf78114d5c2f2dc,18,18),(0x4a084d1e4aeb4fee,18,43),(0x6a73fa98353d54dec,18,45),(0x65e4273c85f08a920,20,29),(0xbcf6eef1de1f8c2de,20,58),(0x1c1b762ec1c6cd9f92,22,51),(0xebf11cf346ef3f65a,22,53),(0x2107e4d285c824af8,22,56),(0x1179a31e0d0c926958,22,57),(0x2c239514de2915c1f0,22,58),(0x600558d3459c9fa876,22,59),(0xb9cea69672afa3948,24,36),(0xe581746411e0a836,24,39),(0x3ce79f65f68665eac,24,40),(0x15c1a876cdb4968f48,24,50),(0x22a0b9cc73cb98bd8a,24,53),(0x2d2641991fd1e42aa4,24,54),(0x49db1e305b7c3b5e0c,24,59),(0xff836a2c49c388866,25,45),(0x26398e034ea548d0c,25,51),(0x12e27742f1f8efd316,28,53),(0x123b638a68cfb6a5da,28,59),(0x1c20e0f62d6be0fb30,29,29),(0xf401d1d56b92dda54,29,36),(0xa305236155b677e,29,39),(0x4505cd031b9e4e78a,29,46),(0xffeca4969b7002d4e,29,55),(0x38314ca342afad913e,29,58),(0x6592864f53ac801c4,31,33),(0x9ea06dd51c67a7e08,31,48),(0x14ad54885de06aaaa4,31,55),(0xc5819ba1c9af4b520,32,43),(0x163dff73e8cc8c00ce,32,53),(0x32c0f1b185489fcb1c,33,36),(0x2ada6ce348df50f8c,33,40),(0x1bccbe5377acb9ec7c,33,48),(0x593f6c052cb2bc924,38,54),(0xa1587b3c01bf01e1,39,50),(0x46490e1b2df99b6bf,39,58),(0x873b73fae64d95401,40,45),(0x90bf6b3d2e7b0e81,40,50),(0x200eb2fab3489b5528,43,47),(0x2580974614d06070ad,43,53),(0x76c80252236c19302a,43,59),(0x55cf8cdde08d36de8d,44,55),(0x3069c505eb2bdd21a3,45,45),(0x805d1dfefea9c42cda,47,47),(0xd676f515d1233f253,48,48),(0x47ff79378527cbd690,50,53),(0x326e5658e293765ae1,51,59),(0x39c58e6c0f892c6d1,55,56)]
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
theorem conclusion : AffineWireTree.Solves t6154 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6154

namespace W113Vega13.C00.N6155
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6155.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x26bbb,0x110101010021,[.raw 2 0x35dddfd 10 0x1310224040139020304]⟩,⟨2,11492,0x110101011021,[.raw 2 0x35ddd7d 10 0x1310224020306013902]⟩,⟨2,0x21525,0x1001010100120,[.raw 2 0x1f777df 10 0x1390201310224020306]⟩,⟨2,91659,0x1001010101120,[.raw 2 0x1f7775f 10 0x1390203040131022404]⟩,⟨2,30478,0x110101211001,[.raw 2 0x35ddd7d 12 0x135020a0203020008013902]⟩,⟨2,31634,0x101001010021,[.raw 2 0x377ddfd 10 0x133020138020c020a06]⟩,⟨2,36276,0x1101001010021,[.raw 2 0x177ddfd 8 0x12f020138020a04]⟩,⟨2,0x34a98,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,1609,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013702]⟩,⟨2,18930,0x1100101211001,[.raw 2 0x17ddd7d 12 0x135020c0203020008013402]⟩,⟨2,68187,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013602]⟩,⟨2,6679,0x110101000112,[.raw 2 0x35ddfd7 8 0x13602012d020304]⟩,⟨2,7234,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,33802,0x210010000111,[.raw 2 0x3df7fd5 12 0x130020135020c0209020308]⟩,⟨2,22757,0x1210010000111,[.raw 2 0x1df7fd5 12 0x130020c0401350209020306]⟩,⟨2,7486,0x110101201110,[.raw 2 0x35ddf57 14 0x13601350134020c04030a012d02]⟩,⟨2,18607,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020304013002]⟩,⟨2,35297,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13702012b02]⟩,⟨2,67032,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6155.length) := [(7294,0,0),(14207,0,1),(13293,0,2),(13687,0,3),(13772,0,4),(13595,0,5),(13683,0,6),(14928,0,7),(13053,0,8),(14098,0,9),(14104,0,10),(12751,0,11),(13695,0,12),(7286,1,1),(14500,1,2),(13792,1,3),(12879,1,4),(12944,1,5),(13740,1,6),(14785,1,7),(13516,1,8),(13271,1,9),(14735,1,10),(13698,1,11),(13816,1,12),(7586,2,2),(13860,2,3),(12615,2,4),(12704,2,5),(14166,2,6),(13587,2,7),(14373,2,8),(12640,2,9),(14575,2,10),(14842,2,11),(13820,2,12),(0xf62c0,3,3),(13723,3,4),(13733,3,5),(13765,3,6),(13756,3,7),(13738,3,8),(13749,3,9),(13786,3,10),(13741,3,11),(13713,3,12),(0x205be,3,22),(0x6a233,3,26),(0x6e25c,3,32),(0xe810d,3,33),(67238,3,38),(74687,3,40),(0x1e60e8,3,45),(0x2cbd7,3,48),(7389,4,4),(15017,4,5),(13683,4,6),(13400,4,7),(13560,4,8),(14403,4,9),(12726,4,10),(12907,4,11),(13731,4,12),(6677,5,5),(13924,5,6),(12785,5,7),(14284,5,8),(14533,5,9),(13029,5,10),(14436,5,11),(13733,5,12),(6969,6,6),(13219,6,7),(13754,6,8),(12981,6,9),(13595,6,10),(14210,6,11),(13812,6,12),(0x738cd,6,48),(7796,7,7),(12709,7,8),(14384,7,9),(14768,7,10),(12849,7,11),(13766,7,12),(7043,8,8),(13060,8,9),(13374,8,10),(14500,8,11),(13753,8,12),(7547,9,9),(13365,9,10),(12731,9,11),(13775,9,12),(0x28745f,10,10),(13673,10,11),(13763,10,12),(16758,10,32),(0x46f12b,10,36),(16136,10,39),(14014,10,40),(0xaf3a2,10,53),(0x2680b,10,54),(0x5ad8ba,10,59),(7109,11,11),(13780,11,12),(6885,12,12),(13462,12,15),(0x4c876,12,23),(0x6a2e2,12,32),(0x9a8cb,12,33),(0x9fea7,12,36),(27820,12,38),(41599,12,41),(0x180925,12,43),(0x2f067,12,50),(0x4d1b8,12,53),(2070,22,24),(27967,22,38),(0x1e8a3,22,45),(0xa5cb8,24,35),(0xee103,24,36),(1900,24,39),(8559,24,40),(0x2c4b6,24,44),(0xcd196,24,53),(4106,29,36),(0x59fa0,29,46),(0x59ec2,32,36),(0x7dd8f,32,44),(0x637a1,32,53),(0x5d545,33,36),(1586,33,40),(0x6f25f,33,53),(0x537bc,35,45),(62501,36,38),(0xc5376,36,46),(0x1b5611,36,48),(0x85725,36,49),(0xa612e,36,59),(22470,38,54),(54333,40,46),(6021,40,52),(9971,40,57),(0x6d455,46,47),(0x1cc25,46,48),(0x39d84,46,54),(0x8b324,46,58),(0x94fd7,46,59),(1960,47,48),(0x2d1e8,48,49),(0x81960,48,55),(0xd5a68,48,59),(30670,53,55),(0x1f875c,53,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1104,![2,9,-3,0,11,-40,-1,-9,3,3,3,31,0]),(37,![39,-8,-21,0,40,3,17,-2,-22,-21,-20,-7,0]),(3973,![16,-3,-20,0,15,-40,15,-6,18,12,7,16,0]),(811,![39,-7,-1,0,26,3,-18,-9,-40,-33,-8,29,0]),(155,![26,10,-21,0,4,-5,-17,40,-25,29,10,-34,0]),(1329,![11,40,39,0,-39,-36,6,24,-7,-31,37,11,0])]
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
theorem conclusion : AffineWireTree.Solves t6155 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6155

namespace W113Vega13.C00.N6157
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6157.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x120fde81da22b98a974,0x120101011001,[.raw 2 0x37ddd7d 8 0x138020134020c04]⟩,⟨2,0x30fad3bfb1b0e764c2c,0x110101021001,[.raw 2 0x35ddf7d 12 0x138020134012e012b020c08]⟩,⟨2,0x48242a07bf1889f2dda,0x100101211001,[.raw 2 0x37ddd7d 12 0x13702060200060134020c04]⟩,⟨2,0x6980946dbd1149cf714,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2baa934bbe3f15ff406,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013602]⟩,⟨2,0x1a0927cf4135982736a,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,0x182ef114043ee1d9cba,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020136020304]⟩,⟨2,0xcc6b7cd0857e0f1d58,0x100100211000,[.raw 2 0x37dfd7f 22 0x13702012a01290128012701261421141a461501af11]⟩,⟨2,0x41d618107770a79f446,0x210010000111,[.raw 2 0x3df7fd5 25 0x1300219370a32282f01270126062006170614061214034115]⟩,⟨2,0x101aec472b8f5c31318,0x100101010021,[.raw 2 0x37dddfd 14 0x1370136012e060134020c020306]⟩,⟨2,0xeefb4c85acb2606b76,0x11010200111,[.raw 2 0x3d77fd5 27 0x5380f36193405330f2d052b021f021706161e130137020c020606]⟩,⟨2,0x5cd4407c86f780848c,0x1011010200110,[.raw 2 0x1d77fd7 12 0x134020c0401370206020006]⟩,⟨2,0x7c5d3a0a0f3bca2d4c,0x1021010100110,[.raw 2 0x1f777d7 8 0x134020c04013802]⟩,⟨2,0x116f7c5449748def106,0x1001010120110,[.raw 2 0x1f777d7 12 0x134012e012b020c08013802]⟩,⟨2,0x6906a45ba666a3172e,0x11011200111,[.raw 2 0x3d75fd5 25 0x5360f340a33052d0420041f04170216061519130137020c04]⟩,⟨2,0x1b9c23ca19f65015fb0,0x211011000111,[.raw 2 0x3d75fd5 27 0x5340a33052d052c0420041f021b02180216060e19150137020c04]⟩,⟨2,0x71aaa044f214c2fd9a,0x1211011000111,[.raw 2 0x1d75fd5 22 0x12a01290128012701261421141a460e01af11013702]⟩,⟨2,0x7442c6099e7b6452b2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1b83dbbcd380af405ea,0x1001010110020,[.raw 2 0x1f775ff 14 0x1370134012e020c080136020304]⟩,⟨2,0x38ac3e39e77d47cc8e0,0x101001010021,[.raw 2 0x377ddfd 12 0x1330201340224020c020308]⟩,⟨2,0xc1be1e4be8e42c8eca,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0xb3701bc2ba8ae881c8,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201340224020306]⟩,⟨2,0x5b4256b1d0b9148184,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6157.length) := [(0x1b22a527e3e87a5b556c,3,13),(0x9e7d127ad893010c6b4,3,20),(0x248aec3964e3709f000,3,38),(0x67de3e67c93d783742c,12,14),(0xa96e5c260935023770,12,15),(0x11df870a19b30544d14,12,17),(0x472596050a96c6d90e8,12,18),(0xe0abd869e58662353ac,12,26),(0x1014a80651019de06c90,14,36),(0x50fdbeb374e4386459e,14,46),(0x165eef46c9aaf72cc10,14,47),(0x19e92a0ffc05eb119c,14,48),(0x5e87c90b14b1cf11224,17,36),(0x4e482438e9e7a9d16c8,17,47),(0x917716968bea63f1e7a,17,55),(0xbac53a09a867ecb97d8,18,46),(0x6c2045c742d43637582,18,55),(0x32ce2915420d73231f4,20,20),(0x2745da9072b1239632,20,39),(0x1b60f98068742309fac,21,32),(0x5569e540f2290b6e9ea,21,46),(0x39894f75e2f44fec546,21,52),(0xb0a7608f5f54e0864,22,22),(0x188dc4003e9f1cc9888,22,32),(0x2d9e93537d0b9a554b2,22,46),(0x42e18f792042dc192,22,52),(0xb49c51cdb8e6c41cb4,23,46),(0x92778a62b11162d1cb0,23,52),(0x539497b0c8a04172298,24,25),(0x13f4c153848935d44ec,24,39),(0x165ba86a668006b2446,24,47),(0x844eca707c90a48d30,24,55),(0x4d4a0c994c620603524,25,45),(0x44b7909c2a7ac729f46,25,51),(0x41530376fe1618bbdc4,26,35),(0x2cb14fe9a3db7e92abc,26,46),(0x7fe87106393fff0b06,26,47),(0x11bd040d18ec3d2563a0,26,55),(0x444fa09c011621553b2,27,46),(0xabd51ccd4bd5435ee,27,53),(0x5a8edae826dcf2868,29,31),(0xa0de8c76137f22d68,29,39),(0x12861219bdba189f3266,29,46),(0x2baeb2a7984aa6f20ae,29,51),(0x3de74e10d802038853e,29,54),(0x55da8a645194d8d356c,29,56),(0xff5deb1aa1bb053fbfe,31,48),(0xdc839f2050d2ba3c82c,32,50),(0x154d541a4c981cecf6b8,32,55),(0xa4f7c065d62096392,33,39),(0x8dafdea72e137801482,33,47),(0x1722935c45ef895ec120,35,45),(0x3dd4527765d8899be3,38,51),(0x20799335f1a9d0f4898,38,54),(0x2a5d00bb3f3be16d8e,38,56),(0x317b7151e93e00a74,39,46),(0x4a0b85c04c7de623e,39,52),(0x17dfaee78731f341a1b,39,54),(0x22ed9eaa650ef3185d,40,48),(0x1648ac6387cb7e3513a,40,56),(0x86491f5334c482a906,41,56),(0x135ab486348dbd6b380,42,46),(0x7bb97353d54c8501c,42,48),(0x12c7295fcf8bcb92c343,45,45),(0xc5fadedc2b3003b1fa5,50,53),(0xdeae61884f142389519,52,52),(0x2367b0b17d7d43980e1,53,53),(0xe19b76ff42aa7c6ed81,53,54),(0x2dbf01bd244ac04155c,54,54)]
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
theorem conclusion : AffineWireTree.Solves t6157 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6157

namespace W113Vega13.C00.N6159
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6159.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x9380b8e7fdcf0,0x1211011000111,[.raw 2 0x1d75fd5 22 0x22a0128012701261421141a3c0e0a0d01af11013702]⟩,⟨2,0x354f479bacf3c,0x1001010101120,[.raw 2 0x1f7775f 10 0x1380203040131022404]⟩,⟨2,0x2f5d1b0fe41c8,0x1011010200111,[.raw 2 0x1d77fd5 21 0x53805320530021d04160215020f0f0f0137020604]⟩,⟨2,0x91f02acbfe595,0x110101000112,[.raw 2 0x35ddfd7 8 0x13602012d020304]⟩,⟨2,0x6d7c5a8300944,0x1001010200111,[.raw 2 0x1f77fd5 12 0x1380200040137020a020606]⟩,⟨2,0x1de4c3bc647148,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2a996c4045a15,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,0x8e085662d8c72,0x1011010200110,[.raw 2 0x1d77fd7 12 0x134020c0401370206020006]⟩,⟨2,0x3e913d4deeda4,0x211011000111,[.raw 2 0x3d75fd5 29 0x5340a330530052c0420021f021b021802170216060e19170137020c04]⟩,⟨2,0x22277a43f7582b,0x110101010021,[.raw 2 0x35dddfd 10 0x1310224040138020304]⟩,⟨2,0x906b44da91989,0x110101011021,[.raw 2 0x35ddd7d 25 0xa390a370532052e0621021d02140a0c0a0a14031415013802]⟩,⟨2,0x87c02177bce94,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013901340132020c02030a]⟩,⟨2,0x3699e8a7a3796,0x1100100211100,[.raw 2 0x17dfd5f 14 0x12b020c04013901340132020308]⟩,⟨2,0x1ea4d4a5f415d2,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x8b34ea7b6d09c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x221089f7de9ee,0x100101211001,[.raw 2 0x37ddd7d 12 0x13702060200060134020c04]⟩,⟨2,0x11a67a1d6e8002,0x210010000111,[.raw 2 0x3df7fd5 29 0x130027d37323201c82f0328052702261e201e171e141e11640302c517]⟩,⟨2,0x1a7ee2823899a6,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020136020304]⟩,⟨2,0x197ca99f0c786,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013602]⟩,⟨2,0x1d99f5fdfeaf0,0x100101010021,[.raw 2 0x37dddfd 14 0x1370136012e060134020c020306]⟩,⟨2,0xededabf841a84,0x101001010021,[.raw 2 0x377ddfd 12 0x1330201340224020c020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6159.length) := [(0x69bfb1741f4984,3,33),(0x1291d803e24328,3,40),(0x5448be1eecc196,3,48),(0x734f59736e2258,10,23),(0x14623738467e3c,10,24),(0x27336171c74278,10,27),(0x8a689b249673c,10,31),(0xd22f4f5297344,10,40),(0x8de2913f8d3934,12,14),(0x5401f2255b4574,12,18),(0x388c9ef033a1a4,12,22),(0xdcb3dac92e8288,12,24),(0x6179b155b940c4,12,26),(0xef2261780fc530,12,33),(0xcd1d9912915730,12,47),(0x2cbd42098e8e8,12,48),(0x4e361c3210fe28,12,54),(0x9c6d36919d856,13,50),(0x21e547d8a89270,14,36),(0x60d9ae3f9f1b2c,14,57),(0x477b1a90b64758,17,55),(0x13f209e191c2e2,17,56),(0x28a0a4a47096b4,18,46),(0x16b5a90bb81e8a,18,55),(0xc87a3153812ac,20,24),(0xe3dcfff717a9c,20,32),(0x1c556ac0fd400,22,22),(0x4c51b70c11718,22,32),(0x6f44e83fcbacd8,22,35),(0x4a385a19fc94c8,22,56),(0x4969bdd79f430c,22,57),(0xff16e44f5db30,24,29),(0x83b2d5dc80d9d0,24,36),(0x1d41a094d4c4c,24,39),(0x339652b91fcc5c,24,50),(0xc28484c6fd1b4,24,55),(0x6e0db3814d0606,24,57),(0x5c7295aed429a8,28,46),(0x1dca39a5c8c25c,29,29),(0x6dd859ec368364,29,36),(0x3ca980e9582f0,29,46),(0x35fe4fea42856,29,50),(0xf95feca76c3ac,31,48),(0x20a0c7ef088c6,32,39),(0x822f46b81341fa,32,50),(0x47f51e5f193254,32,54),(0xbcd911f16f560a,32,55),(0x110e0a3aad8db4,33,33),(0x208b71a2d1b324,33,36),(0x24dbd6cc963a8,33,40),(0xae9574b5fa1fe,33,48),(0x78f5d7402dbc94,33,55),(0x3b396648c27c2,33,57),(0x3c20327bedd3c0,36,48),(0x11f164264371860,36,54),(0x8c63d0c6131e6,38,54),(0x36caa162425c2,40,45),(0x5fc403474ded1,43,55),(0xdd464aa5d2915,45,45),(0x175aff8c2af6d6,45,46),(0x836a32e0ba8cee,45,50),(0x1e02170e6136848,45,55),(0x92e98067f22641,46,50),(0x51afa98e03baa9,46,51),(0x46c2fd64e1007b,47,47),(0x2ee4e73bcfc142,48,57),(0x34aedc45793b5,49,50),(0x5d47c46dc01e45,50,52),(0x42f68b3e3b805,50,55),(0x1aaa268ebfe7c0,51,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t6159 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6159

namespace W113Vega13.C00.N6160
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6160.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,74064,0x1001010100120,[.raw 2 0x1f777df 10 0x1380201310224020306]⟩,⟨2,72337,0x1001010101120,[.raw 2 0x1f7775f 10 0x1380203040131022404]⟩,⟨2,0x27d7a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,43936,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,89288,0x110101010021,[.raw 2 0x35dddfd 10 0x1310224040138020304]⟩,⟨2,0x1f3ec,0x110101011021,[.raw 2 0x35ddd7d 10 0x1310224020306013802]⟩,⟨2,72,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020304013002]⟩,⟨2,0x19251,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13902012c02]⟩,⟨2,84983,0x1001100111200,[.raw 2 0x1f5f57f 8 0x139020130020604]⟩,⟨2,63327,0x1211011000111,[.raw 2 0x1d75fd5 22 0x22a0128012701261421141a3c0e0a0d01af11013702]⟩,⟨2,80536,0x210010000111,[.raw 2 0x3df7fd5 26 0x130024b394b377d2f042806270a2114200a1914170a1101e115]⟩,⟨2,33745,0x200100111000,[.raw 2 0x3fdf57f 22 0x13702022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,23722,0x1011010200110,[.raw 2 0x1d77fd7 12 0x134020c0401370206020006]⟩,⟨2,1328,0x110101201110,[.raw 2 0x35ddf57 16 0x13701360134020c020602030c012d02]⟩,⟨2,38495,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6160.length) := [(10637,0,0),(21399,0,1),(21468,0,2),(21099,0,3),(20967,0,4),(20967,0,5),(21486,0,6),(21396,0,7),(21829,0,8),(21045,0,9),(0x1e4326,0,10),(20984,0,11),(0x11a9f6,0,12),(10617,1,1),(21591,1,2),(20990,1,3),(20682,1,4),(21322,1,5),(21531,1,6),(21571,1,7),(21650,1,8),(20900,1,9),(21713,1,10),(20857,1,11),(21439,1,12),(10594,2,2),(21526,2,3),(21528,2,4),(20838,2,5),(21157,2,6),(21407,2,7),(21395,2,8),(20775,2,9),(20785,2,10),(21017,2,11),(0x377649,2,12),(10991,3,3),(20640,3,4),(21358,3,5),(21125,3,6),(21096,3,7),(20909,3,8),(21850,3,9),(22163,3,10),(21401,3,11),(0xae8364,3,12),(0x1915c9,3,32),(0x8974b,3,45),(0x1c8258,3,46),(0x247cc1,3,48),(0x118b40,3,55),(0x41394a,3,57),(10257,4,4),(21700,4,5),(21383,4,6),(21088,4,7),(21027,4,8),(21592,4,9),(22188,4,10),(21583,4,11),(19690,4,12),(10423,5,5),(20968,5,6),(20725,5,7),(20974,5,8),(21680,5,9),(20940,5,10),(21778,5,11),(20863,5,12),(10650,6,6),(21429,6,7),(21504,6,8),(20770,6,9),(20896,6,10),(20990,6,11),(22261,6,12),(0x2eb2c,6,32),(0xd60d0,6,48),(0xe738e,6,57),(10689,7,7),(21705,7,8),(20969,7,9),(21491,7,10),(21047,7,11),(21658,7,12),(10801,8,8),(20209,8,9),(21143,8,10),(20922,8,11),(22497,8,12),(10828,9,9),(20609,9,10),(21732,9,11),(20503,9,12),(9901,10,10),(20844,10,11),(23065,10,12),(19624,10,23),(0x2581f,10,24),(0x322ed,10,29),(0x1052b4,10,31),(0x2416d,10,40),(0x14df2f,10,51),(0x618e2,10,54),(0x240221,10,57),(10450,11,11),(20937,11,12),(10636,12,12),(0x30ffc,12,14),(0x6f640,12,22),(0x23fd6,12,32),(0x2699a,12,33),(0x326f0,12,45),(0xca52c,12,48),(0xeff8a,12,51),(0x1cb47e,12,57),(15460,21,24),(0x1d40f,21,56),(91332,22,24),(85924,22,32),(82845,22,56),(0xa0aa3,23,55),(91077,24,35),(0x87cd5,24,36),(483,24,39),(0x210be,24,55),(37553,29,32),(7154,29,40),(0x588b7,29,46),(3329,29,53),(0x4b5ec,29,55),(0x1eed0,31,36),(0xe59ef,32,36),(9447,32,39),(0x51b80,32,44),(0x35181,32,50),(0x240bc,32,54),(0x5d03d,32,55),(0xeae5b,33,36),(0x1c9b7,33,46),(0xb3188,33,55),(0x67f17,35,45),(0x1acb2,35,48),(0x1105f3,35,56),(0x1b3ce,36,38),(0x108b8d,36,46),(0x1ac32e,36,48),(0x9fc90,36,52),(0x8461a,36,54),(1907,38,50),(98684,40,46),(0x108c36,45,55),(0x11dd9b,46,46),(0x1c7da,46,50),(0x10d0af,46,54),(14177,51,55),(0x62ab5,53,54),(0x1e0da5,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1780,![9,-17,7,0,-8,40,0,15,-13,-13,-7,-25,0]),(965,![11,4,-1,0,-16,-2,0,9,-29,-29,-3,40,0]),(130,![4,8,-16,24,30,-4,-12,0,-8,-7,-40,-4,38]),(2460,![10,10,10,40,-9,-10,-2,10,5,-6,11,-10,-10]),(402,![14,14,12,-24,-12,-14,16,14,28,-28,11,-14,40])]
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
theorem conclusion : AffineWireTree.Solves t6160 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6160

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve6160 : AffineWireTree.Solves t6160 goal := N6160.conclusion
theorem solve6159 : AffineWireTree.Solves t6159 goal := N6159.conclusion
theorem solve6158 : AffineWireTree.Solves t6158 goal := AffineWireTree.combine t6158 l6158 goal solve6159 solve6160
theorem solve6157 : AffineWireTree.Solves t6157 goal := N6157.conclusion
theorem solve6156 : AffineWireTree.Solves t6156 goal := AffineWireTree.combine t6156 l6156 goal solve6157 solve6158
theorem solve6155 : AffineWireTree.Solves t6155 goal := N6155.conclusion
theorem solve6154 : AffineWireTree.Solves t6154 goal := N6154.conclusion
theorem solve6153 : AffineWireTree.Solves t6153 goal := AffineWireTree.combine t6153 l6153 goal solve6154 solve6155
theorem solve6152 : AffineWireTree.Solves t6152 goal := N6152.conclusion
theorem solve6151 : AffineWireTree.Solves t6151 goal := AffineWireTree.combine t6151 l6151 goal solve6152 solve6153
theorem solve6150 : AffineWireTree.Solves t6150 goal := N6150.conclusion
theorem solve6149 : AffineWireTree.Solves t6149 goal := AffineWireTree.combine t6149 l6149 goal solve6150 solve6151
theorem solve6148 : AffineWireTree.Solves t6148 goal := N6148.conclusion
theorem solve6147 : AffineWireTree.Solves t6147 goal := AffineWireTree.combine t6147 l6147 goal solve6148 solve6149
theorem solve6146 : AffineWireTree.Solves t6146 goal := AffineWireTree.combine t6146 l6146 goal solve6147 solve6156
theorem solve6145 : AffineWireTree.Solves t6145 goal := N6145.conclusion
theorem solve6144 : AffineWireTree.Solves t6144 goal := N6144.conclusion
theorem solve6143 : AffineWireTree.Solves t6143 goal := N6143.conclusion
theorem solve6142 : AffineWireTree.Solves t6142 goal := AffineWireTree.combine t6142 l6142 goal solve6143 solve6144
theorem solve6141 : AffineWireTree.Solves t6141 goal := AffineWireTree.combine t6141 l6141 goal solve6142 solve6145
theorem solve6140 : AffineWireTree.Solves t6140 goal := AffineWireTree.combine t6140 l6140 goal solve6141 solve6146
theorem solve6139 : AffineWireTree.Solves t6139 goal := N6139.conclusion
theorem solve6138 : AffineWireTree.Solves t6138 goal := N6138.conclusion
theorem solve6137 : AffineWireTree.Solves t6137 goal := AffineWireTree.combine t6137 l6137 goal solve6138 solve6139
theorem solve6136 : AffineWireTree.Solves t6136 goal := N6136.conclusion
theorem solve6135 : AffineWireTree.Solves t6135 goal := N6135.conclusion
theorem solve6134 : AffineWireTree.Solves t6134 goal := AffineWireTree.combine t6134 l6134 goal solve6135 solve6136
theorem solve6133 : AffineWireTree.Solves t6133 goal := N6133.conclusion
theorem solve6132 : AffineWireTree.Solves t6132 goal := N6132.conclusion
theorem solve6131 : AffineWireTree.Solves t6131 goal := AffineWireTree.combine t6131 l6131 goal solve6132 solve6133
theorem solve6130 : AffineWireTree.Solves t6130 goal := N6130.conclusion
theorem solve6129 : AffineWireTree.Solves t6129 goal := AffineWireTree.combine t6129 l6129 goal solve6130 solve6131
theorem solve6128 : AffineWireTree.Solves t6128 goal := AffineWireTree.combine t6128 l6128 goal solve6129 solve6134
theorem solve6127 : AffineWireTree.Solves t6127 goal := AffineWireTree.combine t6127 l6127 goal solve6128 solve6137
theorem solve6126 : AffineWireTree.Solves t6126 goal := N6126.conclusion
theorem solve6125 : AffineWireTree.Solves t6125 goal := N6125.conclusion
theorem solve6124 : AffineWireTree.Solves t6124 goal := AffineWireTree.combine t6124 l6124 goal solve6125 solve6126
theorem solve6123 : AffineWireTree.Solves t6123 goal := N6123.conclusion
theorem solve6122 : AffineWireTree.Solves t6122 goal := AffineWireTree.combine t6122 l6122 goal solve6123 solve6124
theorem solve6121 : AffineWireTree.Solves t6121 goal := N6121.conclusion
theorem solve6120 : AffineWireTree.Solves t6120 goal := N6120.conclusion
theorem solve6119 : AffineWireTree.Solves t6119 goal := AffineWireTree.combine t6119 l6119 goal solve6120 solve6121
theorem solve6118 : AffineWireTree.Solves t6118 goal := N6118.conclusion
theorem solve6117 : AffineWireTree.Solves t6117 goal := AffineWireTree.combine t6117 l6117 goal solve6118 solve6119
theorem solve6116 : AffineWireTree.Solves t6116 goal := AffineWireTree.combine t6116 l6116 goal solve6117 solve6122
theorem solve6115 : AffineWireTree.Solves t6115 goal := N6115.conclusion
theorem solve6114 : AffineWireTree.Solves t6114 goal := AffineWireTree.combine t6114 l6114 goal solve6115 solve6116
theorem solve6113 : AffineWireTree.Solves t6113 goal := N6113.conclusion
theorem solve6112 : AffineWireTree.Solves t6112 goal := N6112.conclusion
theorem solve6111 : AffineWireTree.Solves t6111 goal := AffineWireTree.combine t6111 l6111 goal solve6112 solve6113
theorem solve6110 : AffineWireTree.Solves t6110 goal := N6110.conclusion
theorem solve6109 : AffineWireTree.Solves t6109 goal := AffineWireTree.combine t6109 l6109 goal solve6110 solve6111
theorem solve6108 : AffineWireTree.Solves t6108 goal := AffineWireTree.combine t6108 l6108 goal solve6109 solve6114
theorem solve6107 : AffineWireTree.Solves t6107 goal := N6107.conclusion
theorem solve6106 : AffineWireTree.Solves t6106 goal := AffineWireTree.combine t6106 l6106 goal solve6107 solve6108
theorem solve6105 : AffineWireTree.Solves t6105 goal := N6105.conclusion
theorem solve6104 : AffineWireTree.Solves t6104 goal := N6104.conclusion
theorem solve6103 : AffineWireTree.Solves t6103 goal := N6103.conclusion
theorem solve6102 : AffineWireTree.Solves t6102 goal := AffineWireTree.combine t6102 l6102 goal solve6103 solve6104
theorem solve6101 : AffineWireTree.Solves t6101 goal := N6101.conclusion
theorem solve6100 : AffineWireTree.Solves t6100 goal := AffineWireTree.combine t6100 l6100 goal solve6101 solve6102
theorem solve6099 : AffineWireTree.Solves t6099 goal := N6099.conclusion
theorem solve6098 : AffineWireTree.Solves t6098 goal := AffineWireTree.combine t6098 l6098 goal solve6099 solve6100
theorem solve6097 : AffineWireTree.Solves t6097 goal := N6097.conclusion
theorem solve6096 : AffineWireTree.Solves t6096 goal := AffineWireTree.combine t6096 l6096 goal solve6097 solve6098
theorem solve6095 : AffineWireTree.Solves t6095 goal := N6095.conclusion
theorem solve6094 : AffineWireTree.Solves t6094 goal := N6094.conclusion
theorem solve6093 : AffineWireTree.Solves t6093 goal := AffineWireTree.combine t6093 l6093 goal solve6094 solve6095
theorem solve6092 : AffineWireTree.Solves t6092 goal := AffineWireTree.combine t6092 l6092 goal solve6093 solve6096
theorem solve6091 : AffineWireTree.Solves t6091 goal := AffineWireTree.combine t6091 l6091 goal solve6092 solve6105
theorem solve6090 : AffineWireTree.Solves t6090 goal := AffineWireTree.combine t6090 l6090 goal solve6091 solve6106
theorem solve6089 : AffineWireTree.Solves t6089 goal := AffineWireTree.combine t6089 l6089 goal solve6090 solve6127
theorem solve6088 : AffineWireTree.Solves t6088 goal := N6088.conclusion
theorem solve6087 : AffineWireTree.Solves t6087 goal := AffineWireTree.combine t6087 l6087 goal solve6088 solve6089
theorem solve6086 : AffineWireTree.Solves t6086 goal := AffineWireTree.combine t6086 l6086 goal solve6087 solve6140
theorem solve6085 : AffineWireTree.Solves t6085 goal := N6085.conclusion
theorem solve6084 : AffineWireTree.Solves t6084 goal := N6084.conclusion
theorem solve6083 : AffineWireTree.Solves t6083 goal := AffineWireTree.combine t6083 l6083 goal solve6084 solve6085
theorem solve6082 : AffineWireTree.Solves t6082 goal := N6082.conclusion
theorem solve6081 : AffineWireTree.Solves t6081 goal := N6081.conclusion
theorem solve6080 : AffineWireTree.Solves t6080 goal := AffineWireTree.combine t6080 l6080 goal solve6081 solve6082
theorem solve6079 : AffineWireTree.Solves t6079 goal := AffineWireTree.combine t6079 l6079 goal solve6080 solve6083
theorem solve6078 : AffineWireTree.Solves t6078 goal := N6078.conclusion
theorem solve6077 : AffineWireTree.Solves t6077 goal := N6077.conclusion
theorem solve6076 : AffineWireTree.Solves t6076 goal := AffineWireTree.combine t6076 l6076 goal solve6077 solve6078
theorem solve6075 : AffineWireTree.Solves t6075 goal := N6075.conclusion
theorem solve6074 : AffineWireTree.Solves t6074 goal := N6074.conclusion
theorem solve6073 : AffineWireTree.Solves t6073 goal := AffineWireTree.combine t6073 l6073 goal solve6074 solve6075
theorem solve6072 : AffineWireTree.Solves t6072 goal := AffineWireTree.combine t6072 l6072 goal solve6073 solve6076
theorem solve6071 : AffineWireTree.Solves t6071 goal := N6071.conclusion
theorem solve6070 : AffineWireTree.Solves t6070 goal := N6070.conclusion
theorem solve6069 : AffineWireTree.Solves t6069 goal := AffineWireTree.combine t6069 l6069 goal solve6070 solve6071
theorem solve6068 : AffineWireTree.Solves t6068 goal := N6068.conclusion
theorem solve6067 : AffineWireTree.Solves t6067 goal := N6067.conclusion
theorem solve6066 : AffineWireTree.Solves t6066 goal := N6066.conclusion
theorem solve6065 : AffineWireTree.Solves t6065 goal := N6065.conclusion
theorem solve6064 : AffineWireTree.Solves t6064 goal := AffineWireTree.combine t6064 l6064 goal solve6065 solve6066
theorem solve6063 : AffineWireTree.Solves t6063 goal := AffineWireTree.combine t6063 l6063 goal solve6064 solve6067
theorem solve6062 : AffineWireTree.Solves t6062 goal := N6062.conclusion
theorem solve6061 : AffineWireTree.Solves t6061 goal := AffineWireTree.combine t6061 l6061 goal solve6062 solve6063
theorem solve6060 : AffineWireTree.Solves t6060 goal := AffineWireTree.combine t6060 l6060 goal solve6061 solve6068
theorem solve6059 : AffineWireTree.Solves t6059 goal := AffineWireTree.combine t6059 l6059 goal solve6060 solve6069
theorem solve6058 : AffineWireTree.Solves t6058 goal := AffineWireTree.combine t6058 l6058 goal solve6059 solve6072
theorem solve6057 : AffineWireTree.Solves t6057 goal := AffineWireTree.combine t6057 l6057 goal solve6058 solve6079
theorem solve6056 : AffineWireTree.Solves t6056 goal := AffineWireTree.combine t6056 l6056 goal solve6057 solve6086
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
    have v5985 : Valid t5985 x := by
      refine push_valid 38 t3089 ⟨negLinear l3089, true⟩ x v3089 ?_
      change 0 < evalLinear (negLinear l3089) x
      rw [evalLinear_neg, e3089]
      exact neg_pos.mpr (hneg 3406 (by decide))
    have e5985 : evalLinear l5985 x = signedMass w 4819 := eval_mask w 4819 l5985 (by decide +kernel)
    have v5986 : Valid t5986 x := by
      refine push_valid 38 t5985 ⟨l5985, false⟩ x v5985 ?_
      change 0 ≤ evalLinear l5985 x
      rw [e5985]
      exact hpos 4819 (by decide)
    have e5986 : evalLinear l5986 x = signedMass w 6739 := eval_mask w 6739 l5986 (by decide +kernel)
    have v5987 : Valid t5987 x := by
      refine push_valid 38 t5986 ⟨l5986, false⟩ x v5986 ?_
      change 0 ≤ evalLinear l5986 x
      rw [e5986]
      exact hpos 6739 (by decide)
    have e5987 : evalLinear l5987 x = signedMass w 3207 := eval_mask w 3207 l5987 (by decide +kernel)
    have v5988 : Valid t5988 x := by
      refine push_valid 38 t5987 ⟨l5987, false⟩ x v5987 ?_
      change 0 ≤ evalLinear l5987 x
      rw [e5987]
      exact hpos 3207 (by decide)
    have e5988 : evalLinear l5988 x = signedMass w 3667 := eval_mask w 3667 l5988 (by decide +kernel)
    have v5989 : Valid t5989 x := by
      refine push_valid 38 t5988 ⟨l5988, false⟩ x v5988 ?_
      change 0 ≤ evalLinear l5988 x
      rw [e5988]
      exact hpos 3667 (by decide)
    have e5989 : evalLinear l5989 x = signedMass w 3214 := eval_mask w 3214 l5989 (by decide +kernel)
    have v6055 : Valid t6055 x := by
      refine push_valid 38 t5989 ⟨negLinear l5989, true⟩ x v5989 ?_
      change 0 < evalLinear (negLinear l5989) x
      rw [evalLinear_neg, e5989]
      exact neg_pos.mpr (hneg 3214 (by decide))
    have e6055 : evalLinear l6055 x = signedMass w 2643 := eval_mask w 2643 l6055 (by decide +kernel)
    have v6056 : Valid t6056 x := by
      refine push_valid 38 t6055 ⟨l6055, false⟩ x v6055 ?_
      change 0 ≤ evalLinear l6055 x
      rw [e6055]
      exact hpos 2643 (by decide)
    exact solve6056 x (fun j => hw.nonneg _) (weights_mass w hw) v6056
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
